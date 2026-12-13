"""Finite open-chain arrival and expected detections. Units: vertical intracell hopping = 1."""
import csv
import json
from pathlib import Path

import numpy as np
from scipy import linalg, sparse
from scipy.integrate import quad, simpson
from scipy.optimize import brentq
from scipy.sparse.linalg import expm_multiply
from scipy.special import gammaln
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    from contextlib import contextmanager

    @contextmanager
    def threadpool_limits(limits=None):
        yield


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / 'outputs'
J = 1/40
END_RATE = 1/16
DELTA = 5/16


def ssh_corner(n):
    # T^T T has diagonal 5 and off-diagonal 2. The first A component is b_l(0)/s_l.
    s2, b = linalg.eigh_tridiagonal(np.full(n-1,5.),np.full(n-2,2.))
    weights = b[0]**2/s2
    p = .75/(1-.25**n)
    omega = np.sqrt(s2-DELTA**2)
    sin_coeff = DELTA/omega
    cos_coeff = -(DELTA/omega)**2
    return p,weights,omega,sin_coeff,cos_coeff


def vertical_bulk(t, basis):
    _, weight, omega, cs, cc = basis
    return np.exp(-2*DELTA*t)*(weight@(1-cc+cs*np.sin(2*omega*t)+cc*np.cos(2*omega*t)))


def bulk_and_derivative(t, basis):
    _, w, omega, cs, cc = basis
    sin = np.sin(2*omega*t)
    cos = np.cos(2*omega*t)
    terms = 1-cc+cs*sin+cc*cos
    envelope = np.exp(-2*DELTA*t)
    value = envelope*(w@terms)
    derivative = envelope*(w@(2*omega*(cs*cos-cc*sin)-2*DELTA*terms))
    return value,derivative


def finite_rate_matrix(n, loss):
    alpha = np.arccosh(loss/(2*J))
    a = J*np.exp(alpha)
    b = J*np.exp(-alpha)
    q = sparse.diags((np.full(n-1,b),np.full(n,-loss),np.full(n-1,a)),(-1,0,1),format='csr')
    return q,alpha,a,a-b


def laplace_corner(z, n, d, alpha, loss):
    # Exact finite resolvent element at the terminal site. The denominator encodes both ends.
    theta = np.arccosh((loss+z)/(2*J))
    infinite = np.exp(-(d+1)*(theta-alpha))/(J*np.exp(alpha))
    return infinite*(-np.expm1(-2*(n-d)*theta))/(-np.expm1(-2*(n+1)*theta))


def finite_lyapunov(q, basis, d):
    # F(z) = integral exp(-zt) [exp(Qt)_{0d}]^2 dt.
    # Solve (Q^T-zI)X + XQ = -|0><0| and read X_dd.
    # A complex Schur factorization shared by all frequency arguments separates the solves.
    n = q.shape[0]
    t,z = linalg.schur(q.toarray(),output='complex')
    e0 = z.conj().T[:,0]
    rhs = -np.outer(e0,e0.conj())
    ed = z.conj().T[:,d]
    trsyl = linalg.get_lapack_funcs('trsyl',(t,))

    def diagonal_element(shift):
        y,scale,info = trsyl(t-np.conj(shift)*np.eye(n),t,rhs,trana='C',tranb='N')
        if info < 0:
            raise ValueError(f'Sylvester solver returned {info}')
        return np.vdot(ed,(y/scale)@ed)

    p,w,om,cs,cc = basis
    f0 = diagonal_element(0.).real
    fast_dc = diagonal_element(2*DELTA).real
    fast_harmonic = np.array([diagonal_element(2*DELTA-2j*v) for v in om])
    fast = w@((1-cc)*fast_dc+cs*fast_harmonic.imag+cc*fast_harmonic.real)
    return END_RATE*(p*f0+fast), END_RATE*p*f0, END_RATE*fast


def full_two_dimensional_count(n, d, loss, staggered=0.):
    """Physical-site Lyapunov integral with the entire filled column as source."""
    transfer = np.eye(n,n-1)+2*np.eye(n,n-1,k=-1)
    vertical = np.block([[np.zeros((n,n)),-1j*transfer],
                         [-1j*transfer.T,-2*DELTA*np.eye(n-1)]])
    physical_x = -loss*np.eye(n)+np.diag(np.full(n-1,2*J),1)+np.diag(np.full(n-1,J/2),-1)
    physical_x = physical_x - 1j*np.diag(staggered*(-1.)**np.arange(n))
    ny = 2*n-1
    k = np.kron(physical_x,np.eye(ny))+np.kron(np.eye(n),vertical)
    source = np.zeros(k.shape, dtype=complex)
    column = np.arange(d*ny,(d+1)*ny)
    source[column,column] = 1
    cov_integral = linalg.solve_continuous_lyapunov(k,-source)
    residual = k@cov_integral+cov_integral@k.conj().T+source
    return END_RATE*cov_integral[0,0].real,linalg.norm(residual,'fro')/np.sqrt(ny)


def staggered_comparisons():
    # Even and odd sources and terminations have different onsite phases.
    times = np.arange(0.,2000.5,.5)
    for n,d in [(9,3),(9,6),(12,4),(12,9)]:
        basis = ssh_corner(n)
        vertical = np.array([basis[0]+vertical_bulk(t,basis) for t in times])
        for w in [.005,.02]:
            x,_,_,_ = finite_rate_matrix(n,END_RATE)
            x = x-1j*sparse.diags(w*(-1.)**np.arange(n))
            peak_row = expm_multiply(x.conj().T,np.eye(n)[0],start=0.,stop=times[-1],
                                     num=len(times),traceA=x.diagonal().sum().conjugate())
            time_count = END_RATE*simpson(abs(peak_row[:,d])**2*vertical,x=times)
            reduced,_,_ = finite_lyapunov(x,basis,d)
            full,residual = full_two_dimensional_count(n,d,END_RATE,staggered=w)
            yield dict(N=n,d=d,W=w,full_2D_count=full,horizontal_Sylvester_count=reduced,
                       time_integral=time_count,full_2D_relative_residual=residual,
                       full_minus_time=full-time_count,full_minus_reduced=full-reduced)


def resolved_bulk_count(n,d,loss,alpha,basis):
    """Integral of q(t)^2 times the positive vertical bulk density.

    Absorb exp(-Delta*t) in each amplitude into a new walk with loss+Delta.
    If c_j is its probability after j discrete steps, pairing paths j, k
    integrates the Poisson factors exactly (including cos and sin) with
    weight binom(j+k,j)/2**(j+k). Keep the overall attenuation as a log.
    """
    shifted = loss + DELTA
    theta = np.arccosh(shifted/(2*J))
    left = J*np.exp(theta)/shifted
    right = J*np.exp(-theta)/shifted
    rho = 2*J/shifted
    # c_j <= exp(theta*d)*rho**j from the reciprocal walk norm.
    stop = int(np.ceil((theta*d + 56)/(-np.log(rho))))
    c = np.zeros(stop+1)
    vector = np.eye(1,n,k=d).ravel()
    for j in range(stop+1):
        c[j] = vector[0]
        nxt = np.zeros(n)
        nxt[1:] = right*vector[:-1]
        nxt[:-1] += left*vector[1:]
        vector = nxt
    ids = np.arange(d,stop+1,2)
    total = ids[:,None]+ids[None,:]
    logfac = gammaln(ids+1)
    coeff = np.exp(gammaln(total+1)-logfac[:,None]-logfac[None,:]-total*np.log(2))
    coeff *= c[ids,None]*c[None,ids]
    pairs = np.bincount(total.ravel(),weights=coeff.ravel())
    _,weights,omega,cs,cc = basis
    z = shifted/(shifted-1j*omega)
    harmonics = z*np.polynomial.polynomial.polyval(z,pairs)
    mean = weights @ ((1-cc)*sum(pairs)+cs*harmonics.imag+cc*harmonics.real)
    assert mean > 0
    log_count = np.log(END_RATE*mean/(2*shifted))-2*(theta-alpha)*d
    return np.exp(log_count), log_count


def evaluate(n,d,loss,perform_lyapunov):
    q,alpha,a,v = finite_rate_matrix(n,loss)
    basis = ssh_corner(n)
    p = basis[0]
    e = np.zeros(n)
    e[d] = 1.
    center = d/v
    width = np.sqrt(loss*d/v**3)
    end = max(110., (d+1)/v+10*np.sqrt(loss*(d+1)/v**3))
    # Uniformization: the number of horizontal hops before time t is Poisson(Lt).
    # A sparse one-step walk gives its exact finite-chain terminal probabilities.
    transition = sparse.eye(n,format='csr') + q/loss
    max_mean = loss*end
    limit = int(np.ceil(max_mean+16*np.sqrt(max_mean)+50))
    coeff = np.empty(limit+2)
    prob = e
    for step in range(len(coeff)):
        coeff[step] = prob[0]
        prob = transition@prob
    powers = np.arange(limit+1)
    log_factorial = gammaln(powers+1)
    derivative_coeff = loss*np.diff(coeff)

    def density_amplitude(time):
        if time == 0:
            return coeff[0],derivative_coeff[0]
        mean = loss*time
        poisson = np.exp(-mean+powers*np.log(mean)-log_factorial)
        return poisson@coeff[:-1],poisson@derivative_coeff

    def intensity(time):
        x,_ = density_amplitude(time)
        return x*x*(p+vertical_bulk(time,basis))

    def peak_equation(time):
        x,xdot = density_amplitude(time)
        y,ydot = bulk_and_derivative(time,basis)
        return 2*xdot*(p+y)+x*ydot

    # At small d the vertical transient can oscillate. Inspect all resolved peaks.
    regular = np.linspace(0.,end,401)
    early = np.arange(0.,min(36.,end),.18)
    grid = np.unique(np.r_[regular,early])
    # Scan vectors individually to keep peak finding at large N memory-light.
    values = np.array([intensity(t) for t in grid])
    best_idx = np.flatnonzero((values[1:-1]>values[:-2])&(values[1:-1]>=values[2:]))+1
    t_peaks = [brentq(peak_equation,grid[i-1],grid[i+1],xtol=1e-11) for i in best_idx
               if values[i]>.2*values.max()]
    t_peak = max(t_peaks,key=intensity)
    peak = intensity(t_peak)
    fwhm = brentq(lambda t:intensity(t)-peak/2,t_peak,end)-brentq(lambda t:intensity(t)-peak/2,0.,t_peak)

    # Quadrature of the finite transfer function gives the boundary part exactly.
    # The vertical transient is integrated in real time. Its tail is bounded by
    # kappa^2 (1-p) int_T^infty exp(-2 Delta t) dt because q_0d <= 1.
    frequency_scale = 1/np.sqrt(loss*(d+1)/v**3)
    freq = lambda y:abs(laplace_corner(1j*y*frequency_scale,n,d,alpha,loss))**2*frequency_scale
    slow = END_RATE*p*quad(freq,0.,np.inf,epsabs=1e-13,epsrel=2e-12)[0]/np.pi
    t_cut = 100.
    fast_t100 = END_RATE*quad(lambda t:density_amplitude(t)[0]**2*vertical_bulk(t,basis),
                          0.,t_cut,epsabs=5e-17,epsrel=1e-10,limit=250)[0]
    fast_tail = END_RATE*(21/11)*(1-p)*np.exp(-2*DELTA*t_cut)/(2*DELTA)
    fast, log_fast = resolved_bulk_count(n,d,loss,alpha,basis)
    counts = slow+fast
    p_hit_right = np.exp(-2*alpha*(n-d))*(-np.expm1(-2*alpha*(d+1)))/(-np.expm1(-2*alpha*(n+1)))
    density_coeff = p*(v/a)**2*v/(2*np.pi*loss)
    count_coeff = END_RATE*p*v**1.5/(2*a**2*np.sqrt(np.pi*loss))
    shift = 1/v-(3*loss**2-v**2)/(2*loss*v**2)
    attenuation = -2*d*(alpha+np.log(.5))
    row = dict(N=n,d=d,L=loss,alpha=alpha,tilted_left_rate=a,speed=v,
               log_intensity_factor=attenuation,t_peak_finite=t_peak,t_peak_minus_d_over_v=t_peak-center,
               peak_asymptotic_shift=shift,scaled_peak=d*peak,asymptotic_peak_coeff=density_coeff,
               fwhm_finite=fwhm,gaussian_width=width,scaled_fwhm=fwhm/(2*np.sqrt(np.log(2))*width),
               log_n_peak_finite=np.log(peak)+attenuation,
               log_end_count_finite=np.log(counts)+attenuation,
               scaled_end_count=np.sqrt(d)*counts,asymptotic_end_coeff=count_coeff,
               tilted_boundary_count=slow,tilted_vertical_bulk_count=fast,
               log_tilted_vertical_bulk_count=log_fast,
               tilted_bulk_quadrature_to_t100_raw=fast_t100,
               tilted_bulk_quadrature_tail_bound=fast_tail,tilted_right_escape_probability=p_hit_right,
               tilted_count_right_end_error_bound=2*END_RATE/a*p_hit_right)
    if perform_lyapunov:
        exact, slow_l, fast_l = finite_lyapunov(q,basis,d)
        row.update(tilted_count_lyapunov=exact,tilted_boundary_count_lyapunov=slow_l,
                   tilted_bulk_count_lyapunov_raw=fast_l,
                   lyapunov_vs_frequency_time=abs(exact-counts))
    else:
        row.update(tilted_count_lyapunov='',tilted_boundary_count_lyapunov='',
                   tilted_bulk_count_lyapunov_raw='',lyapunov_vs_frequency_time='')
    return row


def main():
    OUTPUT.mkdir(exist_ok=True)
    data = HERE.parent/'data'
    with (data/'arrival.csv').open() as f:
        arrival = {(int(v['d']),float(v['L'])):v for v in csv.DictReader(f) if float(v['r'])==.5}
    with (data/'terminal_jumps.csv').open() as f:
        counts = {(int(v['d']),float(v['L'])):v for v in csv.DictReader(f)}
    rows = []
    with threadpool_limits(limits=1):
        for loss in [END_RATE,END_RATE+.0025,END_RATE+.01,END_RATE+.5]:
            for d in [1,2,4,8,16,32,64,128,256]:
                n = 2*d+8
                row = evaluate(n,d,loss,perform_lyapunov=(d<=32))
                if d<=8 and loss<=END_RATE+.0025:
                    physical, residual = full_two_dimensional_count(n,d,loss)
                    row['full_2D_end_count_lyapunov'] = physical
                    row['full_2D_absolute_difference'] = abs(physical-np.exp(row['log_end_count_finite']))
                    row['full_2D_lyapunov_relative_residual'] = residual
                else:
                    row.update(full_2D_end_count_lyapunov='',full_2D_absolute_difference='',
                               full_2D_lyapunov_relative_residual='')
                ref = arrival.get((d,loss))
                row['finite_minus_half_peak_time'] = row['t_peak_finite']-float(ref['t_half_peak']) if ref else ''
                row['finite_minus_half_peak_logdensity'] = row['log_n_peak_finite']-float(ref['log_n_half']) if ref else ''
                ref = counts.get((d,loss))
                row['finite_minus_half_log_terminal_count'] = row['log_end_count_finite']-float(ref['log_expected_end_jumps']) if ref else ''
                rows.append(row)
    with (OUTPUT/'terminal_finite.csv').open('w',newline='') as f:
        writer = csv.DictWriter(f,fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    summary = {field:max(abs(row[field]) for row in rows if row[field]!='') for field in
               ['lyapunov_vs_frequency_time','full_2D_absolute_difference','full_2D_lyapunov_relative_residual','finite_minus_half_peak_time',
                'finite_minus_half_peak_logdensity','finite_minus_half_log_terminal_count']}
    summary.update(finite_systems=len(rows),full_2D_lyapunov=len([r for r in rows if r['full_2D_end_count_lyapunov']!='']),finite_lyapunov=len([r for r in rows if r['tilted_count_lyapunov']!='']))
    (OUTPUT/'terminal_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    with threadpool_limits(limits=1):
        staggered_rows = list(staggered_comparisons())
    with (OUTPUT/'staggered_finite.csv').open('w',newline='') as f:
        writer = csv.DictWriter(f,fieldnames=staggered_rows[0])
        writer.writeheader()
        writer.writerows(staggered_rows)
    print(summary)


if __name__=='__main__':
    main()

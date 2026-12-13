"""Recompute all clean observables and finite-size results into ../data."""
from pathlib import Path
import csv
import json
import numpy as np
from scipy import linalg
from scipy.optimize import brentq, minimize_scalar
from scipy.integrate import quad
from clean import (J, G, DELTA, resolved_vertical, resolved_column, ssh_blocks, vertical, vertical_matrix, column_x,
                   horizontal, local_uniform, column_observables, modal_ratio,
                   halfline_log_amplitude, tilted_finite_log_amplitude, gap_rates)

DATA = Path(__file__).resolve().parents[1] / 'data'


def save(name, rows):
    with (DATA / (name+'.csv')).open('w', newline='') as out:
        table = csv.DictWriter(out, fieldnames=list(rows[0]))
        table.writeheader()
        table.writerows(rows)


def spectra_and_density():
    n = 16
    angles = np.pi*np.arange(1, n+1)/(n+1)
    s, _, _ = ssh_blocks(n)
    mu = 2*J*np.cos(angles)
    rows = []
    for i, x in enumerate(mu, 1):
        rows.append(dict(k=i, l=0, sign=0, re=x-G, im=0.))
        for j, w in enumerate(np.sqrt(s*s-DELTA**2), 1):
            for sign in [-1, 1]:
                rows.append(dict(k=i, l=j, sign=sign, re=x-G-DELTA, im=sign*w))
    save('drift_spectrum', rows)
    rows = []
    for n in [8, 16, 32, 64, 128, 256]:
        for t in np.linspace(0, 24, 97):
            density, slow, fraction = local_uniform(n, t)
            rows.append(dict(N=n, t=t, density=density, slow=slow,
                             bulk_to_slow=vertical(n,t)[1]/ssh_blocks(n)[2], branch_fraction=fraction,
                             original_density=density*np.exp(-t)))
    save('uniform', rows)
    rows = []
    for t in np.arange(0, 122, 2):
        for r in [.5, 1., 2.]:
            observables, density = column_observables(32, 4, t, r)
            rows.append(dict(N=32, d=4, t=t, r=r, **observables))
            if t in (0, 8, 40, 80):
                np.savez_compressed(DATA / f'map_t{t:03d}_r{r:g}.npz', density=density)
    save('column', rows)


def time_scales():
    """10% contamination thresholds. Global odds are trapped in two monotone envelopes."""
    rows = []
    for n in [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 512, 1024, 2048]:
        smin = ssh_blocks(n)[0].min()
        t_lower = np.log(20*(n-1))/(2*DELTA)
        t_upper = t_lower + np.log1p(2*DELTA**2/(smin**2-DELTA**2))/(2*DELTA)
        t_global = brentq(lambda t: vertical(n,t)[2]-.1, t_lower-1e-8,t_upper+1e-8)
        # monotone total vertical survival after removing common loss: generator is passive
        t_local_bound = np.log((7/11)/.1)/(2*DELTA)
        tau = brentq(lambda z: modal_ratio(n, z)**2-1.1, .03, 4.)
        t_mode = tau*(n+1)**2/(J*np.pi**2)
        p, extra, _ = vertical(n, t_mode)
        theta = np.pi/(n+1)
        prefactor = 2*np.sin(theta)**2/(n+1)
        log_n = np.log10(p+extra) + 2*(np.log(prefactor*modal_ratio(n,tau))
                                      -(G-2*J*np.cos(theta))*t_mode)/np.log(10)
        rows.append(dict(N=n, local_sufficient=t_local_bound, global_lower=t_lower,
                         global_threshold=t_global, global_upper=t_upper, tau_mode=tau,
                         t_mode=t_mode, log10_corner_at_t_mode=log_n))
    save('scales', rows)
    rows = []
    for n in [8, 16, 32, 64, 128, 512]:
        for tau in np.geomspace(.18, 3.3, 85):
            rows.append(dict(N=n, tau=tau, density_excess=modal_ratio(n,tau)**2-1))
    save('mode_collapse', rows)


def arrival():
    rows = []
    for d in [4,8,12,16,24,32,48,64,96,128,192,256]:
        n = 2*d+8
        for r, L in [(.5,G), (1.,G), (2.,G), (.5,G+.0025), (.5,G+.01), (.5,G+.5)]:
            alpha = np.arccosh(L/(2*J))
            speed = np.sqrt(L*L-(2*J)**2)
            slope = -2*(alpha+np.log(r))
            p = ssh_blocks(n)[2]
            prefactor = p*(1-np.exp(-2*alpha))**2*speed/(2*np.pi*L)
            def log_density(t):
                boundary, bulk, _ = vertical(n,t)
                return np.log(boundary+bulk) + 2*halfline_log_amplitude(d,t,r,L)
            peak = minimize_scalar(lambda t: -log_density(t), method='bounded',
                                   bounds=(.35*d/speed, 1.8*(d+1)/speed),
                                   options={'xatol':1e-7})
            t = peak.x
            # Evaluate the actual finite OBC system at the half-line optimum.
            ell = tilted_finite_log_amplitude(n, d, t, r, L)
            p, bulk, _ = vertical(n,t)
            actual = 2*ell+np.log(p+bulk)
            rows.append(dict(N=n, d=d, r=r, L=L, t_half_peak=t, velocity=speed,
                             log_n_finite=actual, log_n_half=-peak.fun,
                             density_exponent=slope, peak_prefactor=prefactor,
                             scaled_prefactor=np.exp(np.log(d)+actual-slope*d),
                             boundary_purity=p/(p+bulk)))
    save('arrival', rows)


def detector():
    """Peak profile and time-integrated loss into the actual end jump of the target site."""
    profiles, counts = [], []
    for d in [4, 8, 16, 32, 64, 128, 256, 512, 1024]:
        n = 2*d+8
        for L in [G, G+.0025]:
            alpha = np.arccosh(L/(2*J))
            speed = np.sqrt(L**2-(2*J)**2)
            shift = 2*d*(-np.log(.5)-alpha)
            center = d/speed
            width = np.sqrt(L*d/speed**3)
            p = ssh_blocks(n)[2]
            coeff = p*(1-np.exp(-2*alpha))**2*speed/(2*np.pi*L)
            def tilted_density(t):
                if t <= 0:
                    return 0.
                p, local, _ = vertical(n,t)
                with np.errstate(divide='ignore'):
                    return (p+local)*np.exp(2*halfline_log_amplitude(d,t,np.exp(-alpha),L))
            for z in np.linspace(-3.5,3.5,85):
                t = center+width*z
                if t>0:
                    profiles.append(dict(d=d,N=n,L=L,t=t,z=z,
                        scaled_density=d*tilted_density(t)/coeff))
            # Integrate in units of the peak width. The second integral includes the full late tail.
            integrand = lambda z: tilted_density(center+width*z)*width
            left = quad(integrand, -center/width, 0., epsabs=1e-12)[0]
            right = quad(integrand, 0., np.inf, epsabs=1e-12)[0]
            constant = G*coeff*np.sqrt(np.pi*L/speed**3)
            integral = G*(left+right)
            counts.append(dict(d=d, N=n, L=L, end_jump_rate=G,
                log_expected_end_jumps=np.log(integral)+shift,
                scaled_count=np.sqrt(d)*integral, asymptotic_constant=constant))
    save('pulse_profiles', profiles)
    save('terminal_jumps', counts)


def physical_controls():
    controls = []
    n = 32
    for u, v, delta in [(1.,2.,DELTA),(1.,2.,.08),(1.,2.,0.),(2.,1.,DELTA),
                        (1.,1.,DELTA),(1.,2.,2.),(1.,2.,6.)]:
        for t in [0., 4., 8., 16., 28., 40.]:
            p, local, total = vertical(n,t,delta,u,v)
            factor = (column_x(n,0,t,r=2.)**2).sum()
            q, pop, cov = gap_rates(n,delta,u,v)
            controls.append(dict(N=n,t=t,u=u,v=v,delta=delta,gap_pop=pop,
                            gap_cov=cov,global_fraction=1/(1+total),target_p=p,
                            target_density=factor*(p+local),target_purity=p/(p+local)))
    save('controls',controls)


def contrast():
    rows = []
    for n in [8, 32, 128]:
        for delta in np.unique(np.r_[np.geomspace(.015, 12., 190), DELTA, 1.]):
            q, pop, cov = gap_rates(n,delta)
            p, local, total = vertical(n,8.,delta)
            factor = (column_x(n,0,8.,r=2.)**2).sum() # transpose of r=.5
            rows.append(dict(N=n, delta=delta, q=q, gap_pop=pop, gap_cov=cov,
                             density=factor*(p+local), local_purity=p/(p+local),
                             global_purity=1/(1+total)))
    save('loss_contrast', rows)


def source_controls():
    rows = []
    for n,d in [(16,4),(32,4),(64,16)]:
        for t in [2.,8.,40.,80.,d/.0375]:
            p = ssh_blocks(n)[2]
            ux = resolved_column(n,d,t)[0]
            U = resolved_vertical(n,t)
            for source, factor, projected in [
                    ('whole_column',np.vdot(U[0],U[0]).real, p),
                    ('one_at_A0',abs(U[0,0])**2,p*p),
                    ('one_at_B0',abs(U[0,n])**2,0.),
                    ('one_uniform_mixture',np.vdot(U[0],U[0]).real/(2*n-1),p/(2*n-1))]:
                rows.append(dict(N=n,d=d,t=t,source=source,n_corner=ux**2*factor,
                                 boundary_only=ux**2*projected))
    save('source_controls',rows)


def crosscheck():
    from scipy.sparse.linalg import expm_multiply
    from scipy.sparse import kronsum, csr_matrix
    errors = {'full_generator_density':[], 'local_uniform':[], 'critical_block':[],
              'column_determinant':[], 'finite_tilt_vs_physical':[], 'halfline_vs_finite':[]}
    for n in [4, 7]:
        basis = np.eye(2*n-1)
        x0 = n//2
        for r in [.5, 1., 2.]:
            for t in [.5, 4., 17.]:
                k = kronsum(csr_matrix(vertical_matrix(n)),horizontal(n,r))
                state = np.zeros((n*(2*n-1),2*n-1),complex)
                state[x0*(2*n-1):(x0+1)*(2*n-1)] = basis
                cols = expm_multiply(k*t,state)
                exact = cols@cols.conj().T
                obs, approx = column_observables(n,x0,t,r,size=2)
                errors['full_generator_density'].append(np.max(abs(exact.diagonal()-approx.ravel())))
                sel = [x*(2*n-1)+j for x in range(2) for j in [0,1,n,n+1]]
                block = exact[np.ix_(sel,sel)]
                errors['column_determinant'].append(abs(obs['prob_R']-(1-linalg.det(np.eye(len(sel))-block))))
                if r==.5:
                    row = expm_multiply(k.conj().T*t,np.eye(1,k.shape[0]).ravel())
                    errors['local_uniform'].append(abs(np.vdot(row,row)-local_uniform(n,t)[0]))
                obs_log = np.log(column_x(n,x0,t,r)[0])
                alt_log = tilted_finite_log_amplitude(n,x0,t,r,G)
                errors['finite_tilt_vs_physical'].append(abs(obs_log-alt_log))
        for delta in [ssh_blocks(n)[0][-1], 1.4, 6.]:
            U = linalg.expm(vertical_matrix(n,delta)*8.)
            p, local, bulk = vertical(n,8.,delta)
            errors['critical_block'].append(max(abs(p+local-sum(abs(U[0])**2)),
                                                abs(1+bulk-np.vdot(U,U))))
    for d in [4,16,64]:
        for t in [d/0.0375, d/0.045]:
            finite = tilted_finite_log_amplitude(4*d+16,d,t,.5,G)
            errors['halfline_vs_finite'].append(abs(finite-halfline_log_amplitude(d,t,.5,G)))
    (DATA/'clean_comparison.json').write_text(json.dumps(
        {k:dict(count=len(v), max_abs=float(max(v))) for k,v in errors.items()},indent=2)+'\n')


if __name__ == '__main__':
    DATA.mkdir(exist_ok=True)
    spectra_and_density()
    time_scales()
    arrival()
    contrast()
    physical_controls()
    detector()
    source_controls()
    crosscheck()

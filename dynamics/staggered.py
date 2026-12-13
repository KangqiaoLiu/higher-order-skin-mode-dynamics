"""Terminal signal with a column-staggered Hamiltonian detuning at minimum loss."""
import csv
from pathlib import Path
import numpy as np
from scipy import sparse
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    from contextlib import contextmanager

    @contextmanager
    def threadpool_limits(limits=None):
        yield
from scipy.integrate import simpson
from scipy.optimize import minimize_scalar
from scipy.sparse.linalg import expm_multiply
from clean import J, G, vertical, horizontal, source_vector

DATA = Path(__file__).resolve().parents[1]/'data'


def scaled_traces(adjoint, times, distances, vertical_weight):
    """Fixed-step Taylor propagation, preserving pre-arrival tails in log units.

    For this data set dt=1. Tilt adjoint amplitudes by exp(1.5*x) to resolve
    d=128 even at t=1, and restore physical units before any comparison.
    The one-step kernel is kept through d_max+20 terms. A tolerance based
    only on the total state norm could instead erase distant entries.
    """
    assert np.all(np.diff(times)==1)
    n = adjoint.shape[0]
    scale = 1.5*np.arange(n)
    factor = np.exp(scale)
    z = sparse.diags(factor) @ adjoint @ sparse.diags(1/factor)
    term = np.eye(n, dtype=complex)
    kernel = term.copy()
    for j in range(1, int(max(distances))+21):
        term = (z @ term)/j
        kernel += term
    out = np.zeros((len(times),n),complex)
    out[0,0] = 1.
    with threadpool_limits(limits=1):
        for i in range(1,len(times)):
            out[i] = kernel @ out[i-1]
    log_density = np.full((len(times),len(distances)),-np.inf)
    log_density[1:] = (2*(np.log(abs(out[1:,distances]))-scale[distances])
                       + np.log(vertical_weight[1:,None]))
    return out/factor, log_density


def main():
    n = 264
    distances = np.array([4, 8, 12, 16, 24, 32, 48, 64, 96, 128])
    r = .5
    h = -np.log(r)
    # Bound the tail by the reciprocal clean operator norm, including both open ends.
    delta_x = G-2*J
    stop = 2*int(np.ceil((h*distances.max()+50)/(2*delta_x)))
    times = np.arange(stop+1,dtype=float)
    y = np.array([sum(vertical(n,t)[:2]) for t in times])
    summary, curves, logs = [], [], []
    strengths = np.array([0.,.0025,.005,.01,.02])
    for w in strengths:
        detuning = w*(-1.)**np.arange(n)
        drift = horizontal(n,r)-1j*sparse.diags(detuning)
        adjoint = drift.conj().T.tocsr()
        trace = adjoint.diagonal().sum()
        evolution, log_density = scaled_traces(adjoint, times, distances, y)
        density = np.exp(log_density)
        logs.append(log_density)
        curves.append(density)
        end = G*simpson(density,x=times,axis=0)
        coarse = G*simpson(density[::2],x=times[::2],axis=0)
        theta_max = np.arccosh(np.sqrt((G**2+G*np.sqrt(G**2+4*w*w))/2)/(2*J))
        for i,d in enumerate(distances):
            k = int(np.argmax(density[:,i]))
            # Propagate over the two adjacent time steps to resolve the continuous peak.
            left = times[k-1]
            def relative_density(elapsed):
                row = expm_multiply(elapsed*adjoint,evolution[k-1],traceA=elapsed*trace)
                return abs(row[d])**2*sum(vertical(n,left+elapsed)[:2])/density[k,i]

            optimum = minimize_scalar(lambda dt:-relative_density(dt),bounds=(0.,2.),
                                      method='bounded',options={'xatol':1e-8})
            peak = -optimum.fun*density[k,i]
            summary.append(dict(N=n,d=d,W=w,L=G,t_peak=left+optimum.x,n_peak=peak,
                                grid_peak=density[k,i],expected_end_jumps=end[i],
                                quadrature_difference=abs(end[i]-coarse[i]),
                                t_stop=stop,tail_upper=G*np.exp(2*h*d-2*delta_x*stop)/(2*delta_x),
                                atten_exponent_supremum_bound=2*(theta_max-h)))
    np.savez_compressed(DATA/'staggered_traces.npz',time=times,distances=distances,
                        W=strengths,density=np.array(curves),log_density=np.array(logs))
    clean_at_d = {row['d']:row for row in summary if row['W']==0.}
    speed = np.sqrt(G**2-4*J**2)
    for row in summary:
        clean = clean_at_d[row['d']]
        chi = row['W']**2*row['d']/(G*speed)
        row.update(chi=chi,peak_ratio=row['n_peak']/clean['n_peak'],
                   count_ratio=row['expected_end_jumps']/clean['expected_end_jumps'],
                   weak_detuning_limit=np.exp(-chi))
    with (DATA/'staggered_distances.csv').open('w',newline='') as handle:
        writer=csv.DictWriter(handle,fieldnames=summary[0])
        writer.writeheader()
        writer.writerows(summary)


if __name__=='__main__':
    main()

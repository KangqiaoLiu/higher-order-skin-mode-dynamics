"""Finite-chain frequency-domain check of the staggered-detuning distance crossover.

The CSV reports horizontal |A(0,d;t)|^2 and its integral. Multiplication by the
vertical boundary weight p, and by (a+b) for integrated clicks, gives the slow
branch of the filled-column signal. Both factors cancel from detuned/clean ratios.
The last two columns bound the omitted vertical bulk relative to the slow signal.
All integrations use the full real frequency axis. No archived curves are inputs.
"""
import csv
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import roots_legendre


OUTPUT = Path(__file__).resolve().parent / 'outputs' / 'staggered_frequency.csv'
A, B = 1/20, 1/80
J, L, SPEED = np.sqrt(A*B), A+B, A-B
H, DELTA = np.log(A/B)/2, 5/16
CHI_VALUES = (0.3413333333333333, 2.0)
DISTANCES = (32, 33, 128, 129, 512, 513, 2048, 2049)
NODE_COUNTS = (256, 512)


def frequency_rule(nodes, width):
    # omega = tan(pi u/2)/width takes Gauss-Legendre nodes to the entire real axis.
    u, weights = roots_legendre(nodes)
    angle = np.pi*u/2
    omega = np.tan(angle)/width
    weights = weights/(4*width*np.cos(angle)**2)  # Includes inverse Fourier factor 1/(2 pi).
    return omega, weights


def finite_resolvent(n, d, detuning, frequency):
    """(i omega - K_x)^(-1)[0,d], using right-to-left tridiagonal elimination."""
    diagonal = L + 1j*frequency
    pivot = np.full_like(diagonal, np.inf)
    log_product = np.zeros_like(diagonal)
    for x in range(n-1, -1, -1):
        pivot = diagonal + 1j*detuning*(-1 if x%2 else 1) - J**2/pivot
        if x <= d:
            log_product += np.log(A/pivot)
    return np.exp(log_product)/A


def exterior_power_bound(d, time):
    # A unit-modulus onsite phase and absorbing ends both reduce |A| relative to
    # the unrestricted clean transition probability. Chernoff's bound for the
    # tilted walk decreases away from t=d/v on either side of this interval.
    cost = d*(np.arcsinh(d/(2*J*time))-H) + L*time - np.hypot(d,2*J*time)
    return np.exp(-2*cost)


def pulse(n, d, detuning, omega, weights):
    transfer = finite_resolvent(n,d,detuning,omega)
    integral = weights @ abs(transfer)**2  # Parseval.
    weighted = weights*transfer
    def power(time):
        amplitude = weighted @ np.exp(1j*omega*time)
        return abs(amplitude)**2

    center = d/SPEED
    width = np.sqrt(L*d/SPEED**3)
    left = max(0.05*center,center-7*width)
    right = center+7*width
    times = np.linspace(left,right,161)
    grid = np.array([power(t) for t in times])
    maxima = np.flatnonzero((grid[1:-1]>=grid[:-2]) & (grid[1:-1]>grid[2:]))+1
    candidates = [minimize_scalar(lambda t:-power(t),bounds=(times[i-1],times[i+1]),
                                  method='bounded',options={'xatol':1e-9})
                  for i in maxima if grid[i]>.001*grid.max()]
    best = min(candidates,key=lambda p:p.fun)
    outside = max(exterior_power_bound(d,left),exterior_power_bound(d,right))
    return dict(center=power(center),peak=-best.fun,t_peak=best.x,integral=integral,
                outside_peak_bound=outside,search_left=left,search_right=right)


def comparison(n,d,chi,nodes):
    w = np.sqrt(chi*L*SPEED/d)
    omega,weights = frequency_rule(nodes,np.sqrt(L*d/SPEED**3))
    pure = pulse(n,d,0.,omega,weights)
    shifted = pulse(n,d,w,omega,weights)
    return pure,shifted,{key:shifted[key]/pure[key] for key in ('center','peak','integral')}


def main():
    rows = []
    for d in DISTANCES:
        # Both source parity and the parity of the remote termination are represented.
        n = 2*d+8 + d%2
        for chi in CHI_VALUES:
            low,high = NODE_COUNTS
            _,_,coarse = comparison(n,d,chi,low)
            clean,detuned,fine = comparison(n,d,chi,high)
            p = .75/(1-.25**n)
            bulk_to_edge = (21/11)*(1-p)/p
            # 0 <= B_y(t) <= kappa^2(1-p)e^(-2 Delta t).
            # For the integral, |A_W|^2 <= q_clean and int e^(-s t) q_clean dt
            # is bounded by the half-line zero-detuning resolvent at s=2 Delta.
            theta = np.arccosh((L+2*DELTA)/(2*J))
            log_bulk_count_bound = (np.log(bulk_to_edge/(A*detuned['integral']))
                                    -(d+1)*(theta-H))/np.log(10)
            row = dict(N=n,d=d,W=np.sqrt(chi*L*SPEED/d),chi=chi,limit=np.exp(-chi),
                       nodes_coarse=low,nodes_fine=high,
                       t_peak_clean=clean['t_peak'],t_peak_detuned=detuned['t_peak'],
                       horizontal_peak_clean=clean['peak'],horizontal_peak_detuned=detuned['peak'],
                       horizontal_integral_clean=clean['integral'],horizontal_integral_detuned=detuned['integral'],
                       horizontal_center_ratio=fine['center'],horizontal_peak_ratio=fine['peak'],
                       horizontal_integral_ratio=fine['integral'],
                       nodes_doubled_center_ratio_abs_difference=abs(fine['center']-coarse['center']),
                       nodes_doubled_peak_ratio_abs_difference=abs(fine['peak']-coarse['peak']),
                       nodes_doubled_integral_ratio_abs_difference=abs(fine['integral']-coarse['integral']),
                       t_search_min=detuned['search_left'],t_search_max=detuned['search_right'],
                       exterior_horizontal_peak_upper_bound=detuned['outside_peak_bound'],
                       vertical_edge_weight=p,
                       log10_bulk_to_edge_bound_at_detuned_horizontal_peak=(
                           np.log(bulk_to_edge)-2*DELTA*detuned['t_peak'])/np.log(10),
                       log10_integrated_bulk_to_detuned_edge_upper_bound=log_bulk_count_bound)
            rows.append(row)
    OUTPUT.parent.mkdir(exist_ok=True)
    with OUTPUT.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    print(f'{len(rows)} finite chains, {low} and {high} frequency nodes.')


if __name__=='__main__':
    main()

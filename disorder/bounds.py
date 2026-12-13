"""Evaluate the analytical clean, onsite, and vertical-bond disorder bounds on the size-strength grid."""
from disorder import OUT, J, G, GB, GA, write_rows
import numpy as np
from scipy.optimize import brentq

D, DELTA = 1., (GB-GA)/2.
OMEGA = np.sqrt(D**2 - DELTA**2)
KAPPA = np.sqrt((D+DELTA)/(D-DELTA))


def bounds(size, width):
    finite = size != "uniform"
    cos_1 = np.cos(np.pi/(size+1)) if finite else 1.
    h = 2*J*cos_1
    probability = .75/(1.-.25**size) if finite else .75
    zeta = 4*probability*(1-probability)*width**2/(D-DELTA-2*width)
    bulk_shift = DELTA*width/(OMEGA-KAPPA*width)
    time = 8.
    eta = G+GA-G*cos_1
    clean_slow_lower = probability*np.exp(-2*(G+GA)*time)
    density_error = (width*time)**2*np.exp(-2*eta*time)
    radius = D/2
    m0 = KAPPA/(radius-G)
    m = m0/(1-m0*width)
    theta = radius*m*m0*width
    projector_norm = 1.+theta
    slow_error = ((radius*m*m+projector_norm*time)**2 +
                  projector_norm*(2*radius*m**3+2*radius*m*m*time+projector_norm*time*time))
    slow_error *= width**2*np.exp(-2*eta*time)
    ratio = KAPPA**2*(1-probability)/probability*np.exp(-2*DELTA*time)
    relative = ((ratio*clean_slow_lower + density_error + slow_error)/(clean_slow_lower-slow_error)
                if slow_error < clean_slow_lower else np.nan)
    return dict(N=size, W=width, onsite_pop_lower=2*(DELTA-2*h-zeta-bulk_shift),
                onsite_cov_lower=DELTA-4*h-2*zeta-bulk_shift, self_energy_upper=zeta,
                finite_n8_lower=max(0., clean_slow_lower-density_error),
                projector_shift_upper=theta, slow_density_error_upper=slow_error,
                projected_relative_error_upper=relative, bond_pop_lower=2*DELTA-4*h,
                bond_cov_lower=DELTA-4*h, vertical_bond_W_sufficient_below=D-DELTA-2*h)


if __name__ == "__main__":
    grid = (bounds(size, width) for size in (8, 12, 16, 20, "uniform")
            for width in (0., .001, .005, .01, .04, .08, .1, .12, .16))
    write_rows(OUT/"bounds.csv", grid)
    critical = brentq(lambda width: bounds("uniform", width)["onsite_cov_lower"], .12, .16)
    print(f"Uniform positive covariance-gap certificate for onsite disorder W < {critical:.10f}")

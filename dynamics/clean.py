"""Clean loss-only lattice. Rates use vertical intracell hopping and hbar as units."""
import numpy as np
from scipy import linalg, sparse
from scipy.sparse.linalg import expm_multiply
from scipy.special import ive

J = 1 / 40
G = 1 / 16
DELTA = 5 / 16


def ssh_blocks(n, u=1., v=2.):
    angle = np.pi * np.arange(1, n) / n
    s = np.sqrt((v-u)**2 + 4*u*v*np.cos(angle/2)**2)
    a0sq = (2/n) * (u*np.sin(angle)/s)**2
    z = np.sum((u/v)**(2*np.arange(n)))
    return s, a0sq, 1/z


def vertical(n, time, delta=DELTA, u=1., v=2.):
    """Corner diagonal and trace of the bulk covariance in boundary decay units."""
    s, a0sq, p = ssh_blocks(n, u, v)
    t = float(time)
    omega2 = s*s - delta**2
    under = omega2 >= 0
    w = np.sqrt(omega2[under])
    c, f = np.empty_like(s), np.empty_like(s)
    c[under] = np.exp(-delta*t)*np.cos(w*t)
    f[under] = np.exp(-delta*t)*t*np.sinc(w*t/np.pi)
    beta = np.sqrt(-omega2[~under])
    slow = np.exp(-(s[~under]**2/(delta + beta))*t)
    c[~under] = slow*(1+np.exp(-2*beta*t))/2
    f[~under] = slow*(-np.expm1(-2*beta*t))/(2*beta)
    local = np.dot(a0sq, (c + delta*f)**2 + (s*f)**2)
    total = 2*np.sum(c**2 + (delta**2 + s*s)*f*f)
    return p, local, total


def horizontal(n, r=.5, amplitude_loss=G):
    return sparse.diags([np.full(n-1, J*r), np.full(n, -amplitude_loss),
                         np.full(n-1, J/r)], [-1, 0, 1], format='csr')


def source_vector(n, d):
    e = np.zeros(n)
    e[d] = 1
    return e


def column_x(n, d, time, r=.5, amplitude_loss=G):
    return expm_multiply(time*horizontal(n, r, amplitude_loss), source_vector(n, d))


def local_uniform(n, time):
    p, local, total = vertical(n, time)
    row = expm_multiply(time*horizontal(n).T, source_vector(n, 0))
    norm = row @ row
    return norm*(p+local), norm*p, 1/(1+total)


def vertical_matrix(n, delta=DELTA, u=1., v=2.):
    """Vertical generator after removing the common slow-branch amplitude loss."""
    T = np.eye(n, n-1)*u + np.eye(n, n-1, -1)*v
    return np.block([[np.zeros((n,n)), -1j*T],
                     [-1j*T.T, -2*delta*np.eye(n-1)]])


def resolved_column(n, d, t, r=.5):
    """Positive finite-path walk for all entries of the saved N=32,64 controls.

    Keep at least n steps, including paths to sites still far ahead of the
    pulse. The residual rate G-J*(r+1/r) is a diagonal killing rate.
    """
    if t == 0:
        return source_vector(n, d)
    step = J*(r+1/r)
    weights = source_vector(n, d)
    prob = np.exp(-G*t)
    state = prob*weights
    for k in range(1, n+int(np.ceil(step*t+20*np.sqrt(step*t)))+40):
        nxt = np.zeros_like(weights)
        nxt[1:] = (J*r/step)*weights[:-1]
        nxt[:-1] += (J/r/step)*weights[1:]
        weights = nxt
        prob *= step*t/k
        state += prob*weights
    return state


def resolved_vertical(n, t):
    """Reconstruct the reference propagator with no dark-state weight on B."""
    if t == 0:
        return np.eye(2*n-1, dtype=complex)
    s, _, p = ssh_blocks(n)
    angle = np.pi*np.arange(1, n)/n
    vb = np.sqrt(2/n)*np.sin(np.outer(np.arange(1, n), angle))
    va = (np.pad(vb, ((0,1), (0,0)))+2*np.pad(vb, ((1,0), (0,0))))/s
    q = (-.5)**np.arange(n)*np.sqrt(p)
    omega = np.sqrt(s*s-DELTA**2)
    c = np.exp(-DELTA*t)*np.cos(omega*t)
    f = np.exp(-DELTA*t)*np.sin(omega*t)/omega
    aa = np.outer(q,q)+(va*(c+DELTA*f))@va.T
    bb = (vb*(c-DELTA*f))@vb.T
    ab = -1j*(va*(s*f))@vb.T
    return np.block([[aa,ab],[ab.T,bb]])


def column_observables(n, d, t, r=.5, size=4):
    x = resolved_column(n, d, t, r)
    U = resolved_vertical(n,t)
    cut = np.r_[np.arange(min(size,n)), n+np.arange(min(size,n-1))]
    norm = x[:size] @ x[:size]
    restricted = U[cut, :] @ U[cut, :].conj().T
    occupations = np.clip(norm*linalg.eigvalsh(restricted), 0., 1.)
    # Region covariance has at most len(cut) nonzero eigenvalues for one source column.
    no_count = np.prod(1-occupations)
    density = (x*x)[:, None]*np.sum(abs(U)**2, axis=1)[None, :]
    return dict(corner=density[0,0], total=density.sum(), mean_R=occupations.sum(),
                fraction_R=occupations.sum()/density.sum(), prob_R=1-no_count,
                variance_R=np.sum(occupations*(1-occupations))), density


def halfline_log_amplitude(d, t, r, amplitude_loss):
    """Log of absorbing half-line propagator from d to zero, by Bessel recurrence."""
    z = 2*J*t
    return (-d*np.log(r) + (2*J-amplitude_loss)*t
            + np.log(2*(d+1)/z) + np.log(ive(d+1, z)))


def tilted_finite_log_amplitude(n, d, t, r, amplitude_loss):
    """Exact finite-chain similarity followed by a conservative, biased walk."""
    alpha = np.arccosh(amplitude_loss/(2*J))
    tilted = column_x(n, d, t, np.exp(-alpha), amplitude_loss)[0]
    return (-np.log(r)-alpha)*d + np.log(tilted)


def modal_ratio(n, tau):
    """Corner-to-corner amplitude / its k=1 term, after horizontal damping cancels."""
    angles = np.pi*np.arange(1, n+1)/(n+1)
    relative = 2*(np.cos(angles)-np.cos(angles[0]))*(n+1)**2/np.pi**2
    return np.sum((np.sin(angles)/np.sin(angles[0]))**2*np.exp(tau*relative))


def gap_rates(n, delta, u=1., v=2.):
    # Rationalized slow vertical rate also works in the Zeno regime.
    smin = np.hypot(v-u, 2*np.sqrt(u*v)*np.sin(np.pi/(2*n)))
    q = delta if delta <= smin else smin**2/(delta+np.sqrt(delta**2-smin**2))
    width = 8*J*np.cos(np.pi/(n+1))
    return q, 2*q-width, q-width

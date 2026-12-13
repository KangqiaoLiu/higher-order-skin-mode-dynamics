"""Compare the exact compression onto the clean vertical edge orbital to full 2D results."""
import csv
from disorder import OUT, G, GA, J, R0, matrices, write_rows
import numpy as np
from scipy import linalg as la
from scipy.optimize import linear_sum_assignment


def reduction(row):
    n, width, seed = int(row["N"]), float(row["W"]), int(row["seed"])
    rng = np.random.default_rng(np.random.SeedSequence([2620, n, seed]))
    v = rng.uniform(-width, width, (n, 2*n-1))
    q = np.r_[(-0.5)**np.arange(n), np.zeros(n-1)]
    q /= la.norm(q)
    potentials = v @ abs(q)**2
    compressed = (np.diag(-(G+GA) - 1j*potentials) + J*np.diag(np.ones(n-1), 1)
                  + J*np.diag(np.ones(n-1), -1))
    val, modes = la.eig(compressed)
    physical = R0**np.arange(n)[:, None]*modes
    mass = abs(physical)**2
    mass /= mass.sum(axis=0)
    region = np.min(mass[:4].sum(axis=0))*np.sum(abs(q[:4])**2)
    difference = region-float(row["corner_mass_min"])
    spectral_error = np.nan
    if seed < 4:
        a, _, _ = matrices(n, width, "onsite", seed)
        exact = la.eigvals(a.toarray())
        exact = exact[abs(exact.imag) < .5]
        distance = abs(exact[:,None]-val[None,:])
        first, second = linear_sum_assignment(distance)
        spectral_error = distance[first, second].max()
    return dict(N=n, W=width, seed=seed, potential_rms=np.sqrt(np.mean(potentials**2)),
                full_corner_min=float(row["corner_mass_min"]), compression_corner_min=region,
                corner_difference=difference, matched_spectrum_max_error=spectral_error)


if __name__ == "__main__":
    with (OUT/"samples.csv").open() as handle:
        rows = (reduction(row) for row in csv.DictReader(handle) if row["kind"]=="onsite")
        write_rows(OUT/"edge_model.csv", rows)

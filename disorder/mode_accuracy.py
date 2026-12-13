"""Recompute the smallest onsite-disorder corner weights using sparse inverse iteration."""
import csv
import itertools
import numpy as np
from scipy import linalg as la
from scipy import sparse as sp
from scipy.sparse.linalg import splu
from disorder import OUT, CUT, coordinates, matrices, write_rows


def inverse_mode(a, eigenvalue):
    shift = eigenvalue + (1+1j)*1.e-7
    lu = splu((a-shift*sp.eye(a.shape[0])).tocsc())
    rng = np.random.default_rng(81620)
    v = rng.normal(size=a.shape[0]) + 1j*rng.normal(size=a.shape[0])
    for _ in range(7):
        v = lu.solve(v)
        v /= la.norm(v)
    return v


def case(row):
    n, width, seed = int(row["N"]), float(row["W"]), int(row["seed"])
    a, k, d = matrices(n, width, "onsite", seed)
    x, y, _ = coordinates(n)
    region = (x < 4) & (y < 4)
    values, right = la.eig(a.toarray())
    selected = values.real > CUT
    rp = d[:, None]*right[:, selected]
    rp /= la.norm(rp, axis=0)
    weights = np.sum(abs(rp[region])**2, axis=0)
    which = np.argmin(weights)
    lam = values[selected][which]
    iterated_gauge = d*inverse_mode(a, lam)
    iterated_gauge /= la.norm(iterated_gauge)
    iterated_site = inverse_mode(k, lam)
    from_gauge = la.norm(iterated_gauge[region])**2
    from_site = la.norm(iterated_site[region])**2
    return dict(N=n, W=width, seed=seed, corner_dense=weights[which], corner_inverse_gauge=from_gauge,
                corner_inverse_site=from_site, dense_site_absolute=abs(weights[which]-from_site),
                dense_site_relative=abs(weights[which]-from_site)/from_site,
                inverse_site_res=la.norm(k@iterated_site-lam*iterated_site))


if __name__ == "__main__":
    with (OUT/"samples.csv").open() as handle:
        rows = [row for row in csv.DictReader(handle) if row["kind"]=="onsite"]
    samples = sorted(rows, key=lambda row: (int(row["N"]),float(row["W"])))
    worst = (min(group, key=lambda row:float(row["corner_mass_min"])) for _,group in
             itertools.groupby(samples,key=lambda row:(int(row["N"]), float(row["W"]))))
    write_rows(OUT/"mode_accuracy.csv", (case(row) for row in worst))

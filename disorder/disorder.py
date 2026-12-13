"""Spectral separation and particle densities in disordered loss-only lattices.

Run from any directory: python disorder.py --workers 3
The paired random fields are regenerated from the integer seed printed in each row.
"""
import argparse
import csv
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy import linalg as la
from scipy import sparse as sp
from scipy.sparse.linalg import expm_multiply

OUT = Path(__file__).resolve().parent
J, G, GA, GB = 0.025, 0.0625, 0., 0.625
R0, X0, CUT = 0.5, 4, -0.21875


def coordinates(n):
    ny = 2*n - 1
    x = np.repeat(np.arange(n), ny)
    y = np.tile(np.r_[np.arange(n), np.arange(n-1)], n)
    is_a = np.tile(np.arange(ny) < n, n)
    return x, y, is_a


def matrices(n, width, kind, seed, r=R0):
    """Return the drift in the equal-horizontal-hopping basis and in site coordinates."""
    ny = 2*n - 1
    x, y, is_a = coordinates(n)
    field = np.random.default_rng(np.random.SeedSequence([2620, n, seed]))
    i = np.arange(n-1)
    t = sp.coo_matrix((np.r_[np.ones(n-1), 2*np.ones(n-1)],
                       (np.r_[i, i+1], np.r_[i, i])), shape=(n, n-1)).tocsr()
    vertical = sp.bmat([[-(G+GA)*sp.eye(n), -1j*t],
                        [-1j*t.T, -(G+GB)*sp.eye(n-1)]], format="csr")
    path = sp.diags([np.ones(n-1), np.ones(n-1)], [-1, 1], shape=(n, n), format="csr")
    a = J*sp.kron(path, sp.eye(ny), format="csr") + sp.kron(sp.eye(n), vertical, format="csr")
    scale = r**x
    if kind == "onsite":
        a += sp.diags(-1j*field.uniform(-width, width, len(x)))
    if kind == "loss":
        a += sp.diags(-field.uniform(0., width, len(x)))
    if kind in ("bond", "random_bond"):
        sites = np.flatnonzero(is_a & (y < n-1))
        modulation = (np.cos(2*np.pi*x[sites]/5 + 0.7*y[sites]) if kind == "bond"
                      else field.uniform(-1., 1., len(sites)))
        delta = sp.coo_matrix((-1j*width*modulation, (sites, sites+n)), shape=a.shape).tocsr()
        a += delta + delta.T
    if kind == "cross_bond":
        # Distinct physical A(x,y)-B(x+1,y) pairs, x even. Their gauged couplings differ.
        sites = np.flatnonzero(is_a & (y < n-1) & (x % 2 == 0) & (x < n-1))
        targets = sites + ny + n
        hop = -1j*width*np.cos(0.7*y[sites] + x[sites])
        delta = sp.coo_matrix((np.r_[r*hop, hop/r],
                               (np.r_[sites, targets], np.r_[targets, sites])), shape=a.shape)
        a += delta.tocsr()
    k = sp.diags(scale) @ a @ sp.diags(1/scale)
    return a.tocsr(), k.tocsr(), scale


def diagonalize(a, kind):
    if kind == "cross_bond":
        values, left, right = la.eig(a.toarray(), left=True)
    else:
        values, right = la.eig(a.toarray())
        # For a complex symmetric matrix, conjugated right vectors are left vectors.
        left = right.conj()
    mask = values.real > CUT
    u = la.qr(right[:, mask], mode="economic")[0]
    w = la.qr(left[:, mask], mode="economic")[0]
    overlap = w.conj().T @ u
    dual = la.solve(overlap, w.conj().T)
    # Spectral projector in these coordinates is u @ dual.
    return values, right, mask, u, dual, np.linalg.cond(overlap)


def propagate(matrix, t, initial):
    return expm_multiply(t*matrix, initial, traceA=t*matrix.diagonal().sum())


def column_signals(a, k, n, kind):
    x, y, _ = coordinates(n)
    region = (x < X0) & (y < 4)
    cols = np.flatnonzero(x == X0)
    initial = np.zeros((len(x), len(cols)))
    initial[cols, np.arange(len(cols))] = 1.
    amplitudes = propagate(k if kind == "cross_bond" else a, 40., initial)
    base = np.sum(abs(amplitudes)**2, axis=1)
    result = {}
    for r, suffix in ((.5, ""), (1., "_r1"), (2., "_r2")):
        if kind == "cross_bond" and suffix:
            result["column_region40"+suffix] = np.nan
            result["column_fraction40"+suffix] = np.nan
            continue
        density = base if kind == "cross_bond" else base*r**(2*(x-X0))
        count = density[region].sum()
        result["column_region40"+suffix] = float(count)
        result["column_fraction40"+suffix] = float(count/density.sum())
    return result


def measure(task):
    n, width, kind, seed = task
    a, k, scale = matrices(*task)
    x, y, is_a = coordinates(n)
    val, right, slow, u, dual, cond_overlap = diagonalize(a, kind)
    sr, br = val[slow].real, val[~slow].real
    gauged = right[:, slow]
    physical = scale[:, None]*gauged
    physical /= la.norm(physical, axis=0)
    w_phys = abs(physical)**2
    corner = w_phys[(x < 4) & (y < 4)].sum(axis=0)
    worst = np.argmin(corner)
    edge = np.r_[(-.5)**np.arange(n), np.zeros(n-1)]
    edge /= la.norm(edge)
    slow_edge = np.einsum("y,xyk->xk", edge, physical.reshape(n, 2*n-1, -1))
    corner_site = np.zeros(len(x))
    corner_site[0] = 1.
    back = propagate(k.conj().T, 8., corner_site)
    projected = (dual.conj().T @ (u.conj().T @ (scale*back)))/scale
    complement = back - projected
    n8 = float(np.vdot(back, back).real)
    n8_slow = float(np.vdot(projected, projected).real)
    n8_fast = float(np.vdot(complement, complement).real)
    invariance = a @ u
    gauged_right_residual = la.norm(invariance - u @ (u.conj().T @ invariance), ord="fro")
    gauged_right_residual /= la.norm(invariance, ord="fro")
    bulk = right[:, ~slow]
    bulk_imbalance = abs(np.sum(abs(bulk[is_a])**2, axis=0) - np.sum(abs(bulk[~is_a])**2, axis=0))
    row = dict(N=n, W=width, kind=kind, seed=seed, nslow=int(slow.sum()),
               gap_pop=float(2*(sr.min()-br.max())), gap_cov=float(2*sr.min()-sr.max()-br.max()),
               slow_imag_max=float(np.max(abs(val[slow].imag))),
               bulk_imag_min=float(np.min(abs(val[~slow].imag))),
               bulk_imbalance_max=float(bulk_imbalance.max()),
               corner_mass_min=float(corner[worst]), corner_mass_median=float(np.median(corner)),
               edge_overlap_min=float(np.sum(abs(slow_edge)**2, axis=0).min()),
               worst_x_physical=float(x @ w_phys[:, worst]),
               worst_x_gauged=float(x @ (abs(gauged[:, worst])**2)),
               worst_y_strip=float(w_phys[y < 4, worst].sum()),
               n8=n8, n8_slow=n8_slow, n8_fast=n8_fast,
               n8_interference=float(2*np.vdot(complement, projected).real),
               rel8=abs(n8-n8_slow)/n8_slow, projector_overlap_cond=float(cond_overlap),
               projector_duality_res=float(la.norm(dual @ u-np.eye(len(sr)), ord="fro")),
               projector_invariance_rel=float(gauged_right_residual))
    row.update(column_signals(a, k, n, kind))
    return row


def cases():
    for n in (8, 12, 16, 20):
        yield n, 0., "clean", 0
        for width in (.01, .04, .08, .16):
            for seed in range(24 if n <= 16 else 12):
                yield n, width, "onsite", seed
        for width in (.04, .16, .4):
            yield n, width, "bond", 0
            for seed in range(6):
                yield n, width, "random_bond", seed
        for width in (.01, .08):
            for seed in range(6):
                yield n, width, "loss", seed
            yield n, width, "cross_bond", 0


def write_rows(path, rows):
    with path.open("w", newline="") as output:
        writer = None
        for row in rows:
            if writer is None:
                writer = csv.DictWriter(output, fieldnames=list(row))
                writer.writeheader()
            writer.writerow(row)


def summarize(rows):
    import itertools
    rows = sorted(rows, key=lambda s: (s["N"], s["kind"], s["W"]))
    for (n, kind, width), partial in itertools.groupby(rows, lambda s: (s["N"], s["kind"], s["W"])):
        sample = list(partial)
        for metric in sample[0]:
            if metric in ("N", "kind", "W", "seed"):
                continue
            data = np.array([row[metric] for row in sample])
            if np.isnan(data).all():
                continue
            low, quartile1, median, quartile3, high = np.quantile(data, [0, .25, .5, .75, 1.])
            sem = data.std(ddof=1)/np.sqrt(len(data)) if len(data) > 1 else np.nan
            yield dict(N=n, W=width, kind=kind, metric=metric, samples=len(data),
                       min=low, q25=quartile1, median=median, q75=quartile3, max=high,
                       mean=data.mean(), sem=sem)


def run(workers):
    with ProcessPoolExecutor(max_workers=workers) as executor:
        rows = list(executor.map(measure, cases(), chunksize=1))
    write_rows(OUT/"samples.csv", rows)
    write_rows(OUT/"summary.csv", summarize(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    run(parser.parse_args().workers)

"""Independent checks of the physical density, Riesz projector and disorder symmetries."""
from disorder import (OUT, R0, X0, CUT, G, GA, matrices, diagonalize, coordinates,
                      propagate, write_rows)
import numpy as np
from scipy import linalg as la
from scipy import sparse as sp
from scipy.sparse.linalg import spsolve


def contour_action(k, vector, points):
    center, radius = -G-GA, 0.5
    identity = sp.eye(k.shape[0], format="csc")
    adjoint = k.conj().T.tocsc()
    result = np.zeros_like(vector, dtype=complex)
    for phase in np.exp(2j*np.pi*np.arange(points)/points):
        offset = radius*phase
        result += offset*spsolve((center+offset)*identity-adjoint, vector)/points
    return result


def verify(task):
    n, width, kind, seed = task
    a, k, scale = matrices(*task)
    val, _, slow, u, dual, _ = diagonalize(a, kind)
    x, y, _ = coordinates(n)
    site = np.zeros(len(x))
    site[0] = 1
    z = propagate(k.conj().T, 8., site)
    row_exp = la.expm(8*k.toarray())[0, :].conj()
    r_eig = (dual.conj().T @ (u.conj().T @ (scale*z)))/scale
    r48 = contour_action(k, z, 48)
    r96 = contour_action(k, z, 96)
    # Ordered Schur form does not use the slow eigenvectors of diagonalize().
    schur, basis, num = la.schur(a.toarray(), output="complex", sort=lambda lam: lam.real > CUT)
    x12 = la.solve_sylvester(schur[:num, :num], -schur[num:, num:], schur[:num, num:])
    coeff = basis[:, :num].conj().T @ (scale*z)
    r_schur = (basis[:, :num] @ coeff + basis[:, num:] @ (x12.conj().T @ coeff))/scale
    row = dict(N=n, W=width, kind=kind, seed=seed, nslow=num,
               inside_max=float(abs(val[slow]+G+GA).max()), outside_min=float(abs(val[~slow]+G+GA).min()),
               density_exp_abs=float(abs(np.vdot(z,z)-np.vdot(row_exp,row_exp))),
               row_exponential_rel=float(la.norm(z-row_exp)/la.norm(row_exp)),
               proj_48_96_rel=float(la.norm(r48-r96)/la.norm(r96)),
               proj_eig_96_rel=float(la.norm(r_eig-r96)/la.norm(r96)),
               proj_schur_96_rel=float(la.norm(r_schur-r96)/la.norm(r96)),
               nslow_eig_96_abs=float(abs(np.vdot(r_eig,r_eig)-np.vdot(r96,r96))))
    if kind != "cross_bond":
        r = 2.
        _, reversed_k, _ = matrices(*task, r=r)
        cols = np.flatnonzero(x == X0)
        column = np.eye(len(x))[:, cols]
        direct = np.sum(abs(propagate(reversed_k, 40., column))**2, axis=1)
        base = np.sum(abs(propagate(k, 40., column))**2, axis=1)
        predicted = base*(r/R0)**(2*(x-X0))
        row["r2_profile_rel"] = la.norm(direct-predicted)/la.norm(direct)
        row["r2_region_abs"] = abs((direct-predicted)[(x < X0) & (y < 4)].sum())
    else:
        row["r2_profile_rel"] = row["r2_region_abs"] = np.nan
    return row


def density_at_signed_field(n, delta, kind, seed):
    if kind == "onsite" and delta < 0:
        # Keep the field direction fixed when reversing the sign.
        _, clean, _ = matrices(n, 0., "clean", seed)
        _, positive, _ = matrices(n, -delta, kind, seed)
        k = 2*clean - positive
    else:
        _, k, _ = matrices(n, delta, kind, seed)
    e = np.zeros(k.shape[0])
    e[0] = 1.
    z = propagate(k.conj().T, 8., e)
    return np.vdot(z,z).real


def signed_response():
    for n in (8, 16, 24):
        for kind in ("onsite", "bond"):
            seed = 2
            clean = density_at_signed_field(n, 0., kind, seed)
            for w in (.005, .01, .02, .04):
                plus = density_at_signed_field(n, w, kind, seed)
                minus = density_at_signed_field(n, -w, kind, seed)
                yield dict(N=n, W=w, kind=kind, seed=seed, n0=clean, nplus=plus, nminus=minus,
                           central_linear=(plus-minus)/(2*w), central_quadratic=(plus+minus-2*clean)/(2*w*w))


if __name__ == "__main__":
    task_list = [(n, w, kind, 2) for n in (8, 16, 20) for w, kind in
                 ((.16, "onsite"), (.4,"random_bond"), (.08,"loss"), (.08,"cross_bond"))]
    write_rows(OUT/"projector_validation.csv", (verify(task) for task in task_list))
    write_rows(OUT/"signed_response.csv", signed_response())

"""Standalone full Fock-space Liouvillian verification (N = 2, M = 6, dim = 4096).

Verifies directly from microscopic Jordan-Wigner operators, with no external
archive inputs:
  1. All 4096 Liouvillian eigenvalues matched against the theoretical exterior
     sums for both low-background (gamma_A = 0) and high-background
     (gamma_A = 1/2) loss lattices.
  2. The recycling similarity identity L exp(-R) = exp(-R) L_0 and commutators
     [L_0, R] = J_G, [R, J_G] = 0.
  3. The particle-number selection rule entrywise on all 924 number-conserving
     normal-ordered monomials (k = 0, ..., 6).
  4. Exact one-body covariance closure C(t) = exp(Kt) C(0) exp(K^dagger t) on
     full filling, single corner excitation, and the superposition
     (|vac> + |filled>)/sqrt(2).
  5. Exact equal-time regional Bernoulli counting statistics against
     det[I + (exp(i xi) - 1) C_R(t)] for a filled-column Slater determinant.

Outputs are written to `verification/outputs/full_fock.json`.
"""
from itertools import combinations, product
import json
from pathlib import Path
import platform

import numpy as np
import scipy
from scipy import linalg, sparse
from scipy.optimize import linear_sum_assignment
from scipy.sparse.linalg import expm_multiply
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    from contextlib import contextmanager

    @contextmanager
    def threadpool_limits(limits=None):
        yield


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "outputs" / "full_fock.json"
J = 1 / 40
GAMMA_X = 1 / 16
DELTA = 5 / 16


def maxabs(mat):
    if sparse.issparse(mat):
        return float(abs(mat.data).max()) if mat.nnz else 0.0
    return float(np.abs(mat).max()) if mat.size else 0.0


def build_jordan_wigner(count):
    eye = sparse.eye(2, format="csr")
    z = sparse.diags([1.0, -1.0], format="csr")
    lower = sparse.csr_matrix([[0.0, 1.0], [0.0, 0.0]])
    modes = []
    for i in range(count):
        prod = sparse.csr_matrix([[1.0]])
        for j in range(count):
            factor = z if j < i else lower if j == i else eye
            prod = sparse.kron(prod, factor, format="csr")
        modes.append(prod)
    return modes


def verify_monomial_selection(modes, similarity, count):
    """Check exp(-R)^dagger on all 924 number-conserving normal-ordered monomials."""
    dim = 1 << count
    ident = sparse.eye(dim, format="csr")
    total = np.array([b.bit_count() for b in range(dim)])
    # Basis ordering matches modes[0]..modes[count-1] (MSB = orbital 0).
    wedge = [tuple(j for j in range(count) if (b >> (count - 1 - j)) & 1) for b in range(dim)]
    annihilators = []
    for occ in wedge:
        op = ident
        for j in occ:
            op = modes[j] @ op
        annihilators.append(op)

    counts_by_k = [0] * (count + 1)
    max_err = 0.0
    for i, j in product(range(dim), repeat=2):
        if total[i] != total[j]:
            continue
        k = int(total[i])
        obs = (annihilators[i].conj().T @ annihilators[j]).toarray()
        only_k = (total[:, None] == k) & (total[None, :] == k)
        transformed = (similarity.conj().T @ obs.ravel(order="F")).reshape((dim, dim), order="F")
        err = float(np.abs(transformed - obs * only_k).max())
        if err > max_err:
            max_err = err
        counts_by_k[k] += 1
    return counts_by_k, max_err


def direct_fock(common_onsite_population_loss):
    """Run all N = 2, M = 6 Fock checks for common_onsite_population_loss = 2 * gamma_A."""
    n = 2
    sites = [(x, y, label) for x in range(n) for label in ("A", "B") for y in range(n - (label == "B"))]
    count = len(sites)
    dim = 1 << count

    h = np.zeros((count, count), dtype=complex)
    jumps = []
    for i, (x, y, label) in enumerate(sites):
        if x + 1 < n:
            j = sites.index((x + 1, y, label))
            h[i, j], h[j, i] = 3j / 160, -3j / 160
        if label == "B":
            for offset, energy in [(0, 1), (1, 2)]:
                j = sites.index((x, y + offset, "A"))
                h[i, j] = h[j, i] = energy
        ell = np.zeros(count, dtype=complex)
        ell[i] = np.sqrt(common_onsite_population_loss + (1.25 if label == "B" else 0.0))
        if ell[i]:
            jumps.append(ell)
    for x in range(-1, n):
        for y, label in [(0, "A"), (1, "A"), (0, "B")]:
            ell = np.zeros(count, dtype=complex)
            for anchor, sign in [(x, 1), (x + 1, -1)]:
                if 0 <= anchor < n:
                    ell[sites.index((anchor, y, label))] = sign / 4
            jumps.append(ell)

    modes = build_jordan_wigner(count)
    op = [[f.conj().T @ g for g in modes] for f in modes]
    many_h = sum(h[i, j] * op[i][j] for i, j in zip(*h.nonzero()))
    ident = sparse.eye(dim, format="csr")
    liouvillian = -1j * (sparse.kron(ident, many_h) - sparse.kron(many_h.T, ident))
    recycling = sparse.csr_matrix((dim * dim, dim * dim), dtype=complex)
    for ell in jumps:
        annihilator = sum(ell[i] * modes[i] for i in ell.nonzero()[0])
        gram = annihilator.conj().T @ annihilator
        jump_term = sparse.kron(annihilator.conj(), annihilator, format="csr")
        recycling += jump_term
        liouvillian += jump_term - (sparse.kron(ident, gram) + sparse.kron(gram.T, ident)) / 2
    liouvillian = liouvillian.tocsr()

    # Column vectorization |ket><bra|; charge difference labels invariant blocks.
    total = np.array([j.bit_count() for j in range(dim)])
    diff = (total[:, None] - total[None, :]).ravel(order="F")
    mu = 2 * J * np.cos(np.arange(1, n + 1) * np.pi / (n + 1))
    vertical_eigs = -common_onsite_population_loss / 2 + np.array([
        0.0,
        -DELTA + 1j * np.sqrt(5 - DELTA**2),
        -DELTA - 1j * np.sqrt(5 - DELTA**2),
    ])
    lam = (mu[:, None] + vertical_eigs - GAMMA_X).ravel()
    sums = [
        np.array([sum(lam[list(idx)]) for idx in combinations(range(count), p)])
        for p in range(count + 1)
    ]

    # Exact recycling similarity exp(-R).
    r_op = sum(sparse.kron(f.conj(), f, format="csr") for f in modes)
    l0 = liouvillian - recycling
    similarity = term = sparse.eye(dim * dim, format="csr")
    for order in range(1, count + 1):
        term = -(r_op @ term) / order
        similarity += term

    monomial_counts, monomial_max_err = verify_monomial_selection(modes, similarity, count)
    similarity_check = dict(
        commutator_generates_recycling=maxabs(l0 @ r_op - r_op @ l0 - recycling),
        commuting_recycling=maxabs(r_op @ recycling - recycling @ r_op),
        full_intertwining_error=maxabs(liouvillian @ similarity - similarity @ l0),
        monomial_counts_by_k=monomial_counts,
        total_normal_ordered_monomials_checked=int(sum(monomial_counts)),
        all_monomials_selection_max_error=monomial_max_err,
    )

    charge_blocks = []
    for delta_n in range(-count, count + 1):
        indices = np.flatnonzero(diff == delta_n)
        found = linalg.eigvals(liouvillian[indices][:, indices].toarray())
        expected = np.concatenate([
            (sums[p][:, None] + sums[p - delta_n].conj()).ravel()
            for p in range(count + 1)
            if 0 <= p - delta_n <= count
        ])
        distance = np.abs(found[:, None] - expected[None, :])
        row_ind, col_ind = linear_sum_assignment(distance)
        charge_blocks.append(dict(
            charge_difference=delta_n,
            dimension=len(found),
            max_matched_eigenvalue_error=float(distance[row_ind, col_ind].max()),
        ))

    ell_mat = np.asarray(jumps)
    drift_k = -1j * h - ell_mat.conj().T @ ell_mat / 2
    states = {
        "filled": np.eye(dim)[-1],
        "corner_particle": np.eye(dim)[1 << (count - 1)],
        "even_cat": (np.eye(dim)[0] + np.eye(dim)[-1]) / np.sqrt(2.0),
    }
    states_data = []
    for label, psi in states.items():
        rho0 = np.outer(psi, psi)
        c0 = np.array([[psi @ (op[j][i] @ psi) for j in range(count)] for i in range(count)])
        for t in (0.7, 4.0, 8.0):
            rho = expm_multiply(t * liouvillian, rho0.ravel(order="F")).reshape((dim, dim), order="F")
            observed = np.array([[np.trace(op[j][i] @ rho) for j in range(count)] for i in range(count)])
            prop = linalg.expm(drift_k * t)
            predicted = prop @ c0 @ prop.conj().T
            states_data.append(dict(
                initial=label,
                t=t,
                n_corner=float(observed[0, 0].real),
                mean_number=float(observed.trace().real),
                vacuum_probability=float(rho[0, 0].real),
                max_covariance_error=float(np.abs(predicted - observed).max()),
                trace_error=float(abs(rho.trace() - 1.0)),
            ))

    # Regional Bernoulli counting statistics: fill right column (orbitals 3, 4, 5),
    # measure number distribution on left column R = {0, 1, 2}.
    # In MSB-first Fock indexing, right column occupied corresponds to basis index 0b000111 = 7.
    psi_col1 = np.eye(dim)[7]
    rho0_col1 = np.outer(psi_col1, psi_col1)
    c0_col1 = np.diag([0.0, 0.0, 0.0, 1.0, 1.0, 1.0])
    regional_checks = []
    max_prob_err = 0.0
    for t in (0.4, 4.0, 13.0):
        rho = expm_multiply(t * liouvillian, rho0_col1.ravel(order="F")).reshape((dim, dim), order="F")
        left_counts = np.array([(b >> 3).bit_count() for b in range(dim)])
        pmf_exact = np.bincount(left_counts, weights=rho.diagonal().real, minlength=4)
        prop = linalg.expm(drift_k * t)
        c_t = prop @ c0_col1 @ prop.conj().T
        c_r = c_t[:3, :3]
        nu = np.clip(linalg.eigvalsh((c_r + c_r.conj().T) / 2), 0.0, 1.0)
        pmf_bernoulli = np.array([1.0])
        for val in nu:
            pmf_bernoulli = np.convolve(pmf_bernoulli, [1.0 - val, val])
        err = float(np.abs(pmf_exact - pmf_bernoulli).max())
        if err > max_prob_err:
            max_prob_err = err
        regional_checks.append(dict(
            t=t,
            exact_pmf=[float(x) for x in pmf_exact],
            bernoulli_pmf=[float(x) for x in pmf_bernoulli],
            max_abs_probability_error=err,
        ))

    return dict(
        N=n,
        orbitals=count,
        common_onsite_population_loss=common_onsite_population_loss,
        gamma_A=common_onsite_population_loss / 2.0,
        full_operator_dimension=dim * dim,
        charge_blocks=charge_blocks,
        max_eigenvalue_error=max(b["max_matched_eigenvalue_error"] for b in charge_blocks),
        recycling_similarity=similarity_check,
        density_matrices=states_data,
        max_covariance_error=max(s["max_covariance_error"] for s in states_data),
        regional_bernoulli=dict(
            max_abs_probability_error=max_prob_err,
            times=regional_checks,
        ),
    )


def main():
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with threadpool_limits(limits=1):
        results = [direct_fock(loss) for loss in (0.0, 1.0)]
    payload = dict(
        environment=dict(
            python=platform.python_version(),
            numpy=np.__version__,
            scipy=scipy.__version__,
        ),
        runs=results,
    )
    OUTPUT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(
        f"Max Fock eigenvalue error: {max(r['max_eigenvalue_error'] for r in results):.3e}\n"
        f"Max intertwining error: {max(r['recycling_similarity']['full_intertwining_error'] for r in results):.3e}\n"
        f"Max 924-monomial selection error: {max(r['recycling_similarity']['all_monomials_selection_max_error'] for r in results):.3e}\n"
        f"Max covariance error: {max(r['max_covariance_error'] for r in results):.3e}\n"
        f"Max regional Bernoulli error: {max(r['regional_bernoulli']['max_abs_probability_error'] for r in results):.3e}"
    )


if __name__ == "__main__":
    main()

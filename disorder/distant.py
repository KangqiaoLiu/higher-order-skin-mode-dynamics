"""Finite-distance corner pulses and counts in a spatially disordered Lindblad lattice.

Run python distant.py --workers 4. All local potentials are physical, bounded,
and paired across strengths, source distances and nested lattice sizes.
"""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from itertools import groupby

from disorder import G, J, R0, OUT, matrices, write_rows
import numpy as np
from scipy import sparse as sp
from scipy.integrate import simpson
from scipy.interpolate import CubicSpline
from scipy.sparse.linalg import expm_multiply

DISTANCES = np.array([4, 8, 12, 16, 24, 32])
STEP, CHUNK, STOP = 2, 128, 3072
CHECK_TIME = 2048
END_RATE = J*(R0 + 1/R0)


def site_field(n, seed):
    """Matching x, y and sublattice in two sizes receives the same random number."""
    columns = []
    for x in range(n):
        parts = []
        for sublattice, length in ((0,n), (1,n-1)):
            sequence = np.random.SeedSequence([2620, 413, seed, x, sublattice])
            parts.append(np.random.default_rng(sequence).uniform(-1., 1., length))
        columns.append(np.concatenate(parts))
    return np.concatenate(columns)


def pulse_peak(times, density):
    curve = CubicSpline(times, density)
    extremal_times = curve.derivative().roots(extrapolate=False)
    candidates = np.r_[times[0], extremal_times, times[-1]]
    heights = curve(candidates)
    best = heights.argmax()
    return float(candidates[best]), float(heights[best])


def initial_columns(adjoint, start, n):
    """Resolve the first four exported bins, including the very weak d=32 signal.

    A normwise stopping test on the whole vector need not resolve 32 hops at t=2.
    For the released grid ||adjoint + (3/8) I||_infty <= 3 + 1/16 + 5/16
    + .08 < 3.46. A fixed degree of 96 makes the omitted series in a unit
    step smaller than 1e-96 in norm, before any rounding in the arithmetic.
    """
    shift = 3/8
    b = adjoint + shift*sp.eye(adjoint.shape[0], format="csr")
    vector = start.copy()
    rows = []
    for t in range(1, 9):
        term = vector
        result = vector.copy()
        for order in range(1, 97):
            term = (b @ term)/order
            result += term
        vector = np.exp(-shift)*result
        if t % STEP == 0:
            parts = vector.reshape(n, 2*n-1)[DISTANCES, :]
            rows.append(np.sum(abs(parts)**2, axis=1))
    return np.array(rows)


def evaluate(task):
    n, width, seed = task
    _, clean, scale = matrices(n, 0., "clean", 0)
    k = clean - 1j*sp.diags(width*site_field(n, seed))
    adjoint = k.conj().T.tocsr()
    trace = adjoint.diagonal().sum()
    times = np.arange(0, STOP+STEP, STEP, dtype=float)
    curves = np.zeros((len(times), len(DISTANCES)))
    vector = np.zeros(adjoint.shape[0], dtype=complex)
    vector[0] = 1.
    for start in range(0, STOP, CHUNK):
        values = expm_multiply(adjoint, vector, start=0., stop=CHUNK, num=CHUNK//STEP+1, traceA=trace)
        if start == 0:
            uniform_n8 = float(np.vdot(values[8//STEP], values[8//STEP]).real)
        window = values.reshape(len(values), n, 2*n-1)[:, DISTANCES, :]
        first = start//STEP
        curves[first:first+len(values), :] = np.sum(abs(window)**2, axis=2)
        if start == 0:
            prefix = initial_columns(adjoint, vector, n)
            curves[1:1+len(prefix), :] = prefix
        vector = values[-1].copy()
    cosine = np.cos(np.pi/(n+1))
    beta, eta = G-2*J*cosine, G-END_RATE*cosine
    physical_norm_sq = np.vdot(vector,vector).real
    gauged_norm_sq = np.vdot(scale*vector,scale*vector).real
    rows = []
    for distance, density in zip(DISTANCES, curves.T):
        peak_time, peak = pulse_peak(times, density)
        _, coarse_peak = pulse_peak(times[::2], density[::2])
        count = END_RATE*simpson(density, x=times)
        coarse_count = END_RATE*simpson(density[::2], x=times[::2])
        cut = CHECK_TIME//STEP
        last_count = END_RATE*simpson(density[cut:], x=times[cut:])
        gauged_bound = R0**(-2*distance)*gauged_norm_sq
        remaining = END_RATE*min(physical_norm_sq/(2*eta), gauged_bound/(2*beta))
        rows.append(dict(N=n, W=width, seed=seed, d=int(distance), t_peak=peak_time,
                         peak=peak, end_count=count, uniform_n8=uniform_n8, t_stop=STOP, tail_count_bound=remaining,
                         after_t2048_count=last_count, tail_peak_bound=min(physical_norm_sq,gauged_bound),
                         peak_dt2_dt4_rel=abs(peak-coarse_peak)/peak,
                         count_dt2_dt4_rel=abs(count-coarse_count)/count))
    return rows, curves


def task_grid():
    for n, seeds in ((64,12), (40,6), (80,6)):
        yield n, 0., 0
        for seed in range(seeds):
            for width in (.01, .04, .08):
                yield n, width, seed


def summarize(samples):
    order = lambda r: (r["N"], r["W"], r["d"])
    for (n, width, distance), group in groupby(sorted(samples,key=order),key=order):
        rows = list(group)
        row = dict(N=n, W=width, d=distance, nseed=len(rows))
        for name in ("peak","end_count","t_peak","uniform_n8"):
            data = np.array([r[name] for r in rows])
            for label, q in (("q25",.25), ("median",.5), ("q75",.75)):
                row[name+"_"+label] = np.quantile(data,q)
            row[name+"_mean"] = data.mean()
        row["tail_count_bound_max_fraction"] = max(r["tail_count_bound"]/r["end_count"] for r in rows)
        row["t2048_to_stop_max_fraction"] = max(r["after_t2048_count"]/r["end_count"] for r in rows)
        yield row


def size_comparisons(samples):
    largest = {(r["W"],r["d"],r["seed"]):r for r in samples if r["N"]==80}
    for n in (40,64):
        reduced = [r for r in samples if r["N"]==n and (r["W"],r["d"],r["seed"]) in largest]
        for (width,distance), members in groupby(sorted(reduced,key=lambda r:(r["W"],r["d"])),
                                                  key=lambda r:(r["W"],r["d"])):
            group = list(members)
            row = dict(N=n, N_ref=80, W=width, d=distance, nseed=len(group))
            for name in ("peak","end_count","uniform_n8"):
                error = [abs(r[name]/largest[width,distance,r["seed"]][name]-1.) for r in group]
                row[name+"_max_relative_difference"] = max(error)
            yield row


def forward_check(samples):
    # Forward amplitudes from four distinct source orbitals and one adjoint detector.
    for width in (.04,.08):
        n, seed, distance = 64, 0, 32
        sample = next(r for r in samples if (r["N"],r["W"],r["d"],r["seed"])==(n,width,distance,seed))
        elapsed = sample["t_peak"]
        _, clean, _ = matrices(n, 0., "clean", 0)
        k = clean - 1j*sp.diags(width*site_field(n,seed))
        detector = np.zeros(k.shape[0])
        detector[0] = 1.
        source = distance*(2*n-1) + np.array([0,1,n,n+1])
        inputs = np.zeros((k.shape[0],len(source)))
        inputs[source,np.arange(len(source))] = 1.
        trace = k.diagonal().sum()
        from_source = expm_multiply(elapsed*k,inputs,traceA=elapsed*trace)[0]
        from_detector = expm_multiply(elapsed*k.conj().T,detector,traceA=elapsed*trace.conjugate())
        full = np.sum(abs(from_detector.reshape(n,2*n-1)[distance])**2)
        for idx, orbital in enumerate(("A0","A1","B0","B1")):
            fwd, adj = from_source[idx], from_detector[source[idx]].conjugate()
            yield dict(N=n, W=width, seed=seed, d=distance, orbital=orbital, time=elapsed,
                       forward_density=abs(fwd)**2, adjoint_density=abs(adj)**2,
                       amplitude_abs_error=abs(fwd-adj), amplitude_rel_error=abs(fwd-adj)/abs(fwd),
                       full_peak_interpolated=sample["peak"], full_peak_direct=full,
                       full_peak_rel_error=abs(sample["peak"]/full-1.))


def run(workers):
    samples = []
    with ProcessPoolExecutor(max_workers=workers) as executor, (OUT/"distant_curves.csv").open("w",newline="") as trace:
        writer = csv.writer(trace)
        writer.writerow(["N","W","seed","t",*["n_d"+str(d) for d in DISTANCES]])
        for rows, curves in executor.map(evaluate,task_grid()):
            samples.extend(rows)
            n, width, seed = (rows[0][key] for key in ("N","W","seed"))
            for time, curve in zip(range(0,STOP+1,STEP), curves):
                writer.writerow([n,width,seed,time,*[format(a,".12g") for a in curve]])
            if n==64 and width==.08 and seed in (3,11):
                print(f"Completed the paired N=64 data through seed {seed}.",flush=True)

    write_rows(OUT/"distant_samples.csv", samples)
    write_rows(OUT/"distant_summary.csv", summarize(samples))
    write_rows(OUT/"distant_sizes.csv", size_comparisons(samples))
    write_rows(OUT/"distant_validation.csv", forward_check(samples))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    run(parser.parse_args().workers)

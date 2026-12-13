"""Reproduce numerical datasets, verification checks, and Figs. 1-7.

Usage examples:
    python reproduce.py --figures-only     # Regenerate Figs. 1-7 from included CSV/NPZ data (~10 s)
    python reproduce.py --fast             # Clean dynamics, bounds, Fock verification, maps, and figures (~1 min)
    python reproduce.py --all --workers 4  # Full regeneration of all datasets, checks, and figures
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def run_step(rel_path, extra_args=None, env=None):
    cmd = [sys.executable, str(ROOT / rel_path)]
    if extra_args:
        cmd.extend(extra_args)
    print(f"==> Running: {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description="Reproduce code, checks, and figures.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--figures-only", action="store_true",
                      help="Regenerate Figs. 1-7 directly from included data/ and disorder/ tables.")
    mode.add_argument("--fast", action="store_true",
                      help="Run fast calculations (clean dynamics, bounds, maps, Fock verification) and plot Figs. 1-7.")
    mode.add_argument("--all", action="store_true",
                      help="Regenerate all clean, staggered, disorder, distant-disorder, verification, and figure outputs.")
    parser.add_argument("--workers", type=int, default=4,
                        help="Number of worker processes for parallel disorder scripts (default: 4).")
    args = parser.parse_args()

    env = os.environ.copy()
    env.update(
        OPENBLAS_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        MPLBACKEND="Agg",
    )

    if args.figures_only:
        run_step("plotting/plot_prb_figures.py", env=env)
        return

    if args.fast:
        for script in [
            "dynamics/calculate.py",
            "disorder/bounds.py",
            "perturbation_maps.py",
            "verification/fock_verification.py",
            "plotting/plot_prb_figures.py",
        ]:
            run_step(script, env=env)
        return

    # Full end-to-end reproduction
    w = str(max(1, args.workers))
    steps = [
        ("dynamics/calculate.py", []),
        ("dynamics/staggered.py", []),
        ("verification/fock_verification.py", []),
        ("verification/terminal.py", []),
        ("verification/staggered_frequency.py", []),
        ("disorder/disorder.py", ["--workers", w]),
        ("disorder/validation.py", []),
        ("disorder/mode_accuracy.py", []),
        ("disorder/edge_reduction.py", []),
        ("disorder/bounds.py", []),
        ("disorder/distant.py", ["--workers", w]),
        ("perturbation_maps.py", []),
        ("plotting/plot_prb_figures.py", []),
    ]
    for script, extra in steps:
        run_step(script, extra_args=extra, env=env)


if __name__ == "__main__":
    main()

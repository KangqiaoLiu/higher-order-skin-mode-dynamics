# Local survival and remote particle collection in an open quantum lattice with higher-order skin modes

Kangqiao Liu

Code and data accompanying the manuscript.

## Installation

Python 3.12

```bash
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

## Reproduction

Run from the repository root:

```bash
python reproduce.py --figures-only   # Generate Figs. 1–7 from saved data
python reproduce.py --fast          # Run a subset of numerical checks and generate figures
python reproduce.py --all --workers 4  # Recompute all numerical results and figures
```

## Repository structure

| Path | Contents |
| --- | --- |
| `dynamics/` | Clean-lattice and periodic-detuning calculations |
| `disorder/` | Disorder calculations and datasets ([details](disorder/README.md)) |
| `data/` | Numerical datasets |
| `verification/` | Numerical verification scripts and outputs |
| `plotting/` | Figure-generation code |
| `figures/` | Figures in PDF and PNG formats |
| `formal_witness/` | Lean 4 proof for the original PC-2620 model ([scope](formal_witness/README.md)) |
| `perturbation_maps.py` | Spectrum and mode maps |

"""Save representative spectra and physical mode maps for the nonseparable-coupling figure."""
from pathlib import Path
import sys
import numpy as np
from scipy import linalg

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'disorder'))
from disorder import matrices, coordinates, CUT


def snapshot(n, w, kind, seed):
    a, _, scale = matrices(n, w, kind, seed)
    val, modes = linalg.eig(a.toarray())
    mask = val.real>CUT
    physical = scale[:,None]*modes[:,mask]
    mass = abs(physical)**2
    mass /= mass.sum(axis=0)
    x,y,_ = coordinates(n)
    worst = np.argmin(mass[(x<4)&(y<4)].sum(axis=0))
    site = mass[:,worst].reshape(n,2*n-1)
    cell = site[:,:n].copy()
    cell[:,:n-1] += site[:,n:]
    np.savez_compressed(ROOT/'data'/f'coupled_{kind}.npz', N=n, W=w, seed=seed,
                        real=val.real, imag=val.imag, slow=mask, mass=cell,
                        selected_weight=cell[:4,:4].sum())


if __name__ == '__main__':
    snapshot(16,.4,'random_bond',0)
    snapshot(16,.16,'onsite',0)

"""Rebuild both tables for one parameter row of spherical-covering-uniform63.txt."""
from check import *
from pathlib import Path
import pickle

if __name__=='__main__':
    print('preparing',*sys.argv[1:],flush=True)
    with Pool(2) as pool:
        coeff=fit(pool)
    approx_bound(coeff)
    keep=run(coeff,2)
    path=Path(__file__).with_name(f'band{klo}.bin')
    with path.open('wb') as stream:
        pickle.dump((sys.argv[1:],encode(coeff),keep),stream)
    print('interpolation PASS',klo,khi,flush=True)

"""uv run --no-project -p 3.13 --with python-flint==0.9.0 python -B uniform62/verify.py"""
from multiprocessing import Pool
from fit import fit
from check import approx_bound, run
from centers import center_test
from tails import tails
from middle import middle

if __name__=='__main__':
    with Pool(2) as pool:
        coeff=fit(pool)
    approx_bound(coeff)
    center_test(coeff)
    tails(coeff)
    middle(run(coeff,2),2)
    print('PASS 1/599 <= t <= 1/46, 6 <= K <= 7')

"""Replay components of the last interpolation table (generated locally by verify.py)."""
from verify import *
from centers import center_test
from coupled import check_wide
from tails import tails

if __name__=='__main__':
    mode=sys.argv[-1]
    print('checking',*sys.argv[1:],flush=True)
    with Path(__file__).with_name('band18.bin').open('rb') as stream:
        spec,packed,keep=pickle.load(stream)
    assert spec==sys.argv[1:-1] and wide
    if mode=='interior':
        check_wide(keep,2)
    else:
        assert mode=='endpoints'
        coeff=tensor(packed)
        center_test(coeff)
        tails(coeff)
    print('PASS',nlo,nhi,klo,khi,mode,flush=True)

"""Read the just-computed interpolation table. Never load untrusted pickle files."""
from verify import *
from centers import center_test
from tails import tails
from middle import middle

if __name__=='__main__':
    print('checking',*sys.argv[1:],flush=True)
    with Path(__file__).with_name(f'band{klo}.bin').open('rb') as stream:
        spec,packed,keep=pickle.load(stream)
    assert spec==sys.argv[1:]
    coeff=tensor(packed)
    middle(keep,2)
    center_test(coeff)
    tails(coeff)
    print('PASS',nlo,nhi,klo,khi,flush=True)

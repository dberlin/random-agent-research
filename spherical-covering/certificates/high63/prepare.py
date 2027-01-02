"""Compute shared Schlaefli seeds for the a-mesh, not price or concentration data."""
from jet import charts
from pathlib import Path
import json,sys

def build(top):
    out=Path(__file__).resolve().parent/'seeds';out.mkdir(exist_ok=True)
    mesh=range(12,86)
    for n,b,res in charts([top],{top:[1000+4*i*(top-1) for i in mesh]}):
        i=(b-1000)//(4*(n-1))
        with (out/f'{n%2}-{i}.json').open('w') as f:
            json.dump([[z.str(60) for z in row] for row in res],f)
        print('seed',top,i,'accuracy',min(z.rel_accuracy_bits() for row in res for z in row))
    print('PASS seeds',top)
if __name__=='__main__':build(int(sys.argv[1]))

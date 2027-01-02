"""Evaluate the first post-join row using the finite41 outward interval rules."""
from fractions import Fraction as F
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent / 'finite41' / 'extended'
sys.path.insert(0, str(HERE / 'solver'))
sys.argv.append('--prec=480')
from verify_ext import (ALL, Expansion, FamP, cond_ranges, cv, joint_bound,
                        lead_lb, minor, quartic_cond, quartic_K)
from pattern_interp import make

N = 41
LO = F(2401, 400)
HI = F(6057, 1000)
CHI = F(641, 100000)


def expand():
    pairs = minor.make_pairs([F(j, 16) for j in range(97)])
    with TemporaryDirectory() as temp:
        shutil.copytree(HERE / 'pat', temp, dirs_exist_ok=True)
        make([N], temp)
        # This row uses only the first majorant. The last nondegenerate
        # node has correlation below .74 (the terminal node is rank one).
        fam = FamP(N, F(0), F(74, 100), 340)
        return Expansion(N, fam, temp, 8, pairs)


def evaluate(expansion, lo, hi, chi):
    cell = expansion.cell(1 - hi/N, 1 - lo/N)
    kn = expansion.group_numer(1 - lo/N, LO/N)
    qs = quartic_K(cell, kn)
    weights = [qs[j] for j in ALL]
    blocks = cond_ranges(N, 0, chi, cubic=True)
    q4 = quartic_cond(weights, [q for q, _ in blocks])
    print('u', lo, hi, 'chi', chi, 'F0 lower', cell.F0.flo(), 'quartic', q4.fhi())
    for radius in (F('1.04'), F('1.18'), F('1.3'), F('1.5')):
        best_cube = best_tensor = None
        for i, (p, q) in enumerate(expansion.pairs):
            a, b = cell.alpha(i)
            lead = lead_lb(a, b, cv(0), cv(chi**2))
            loss = joint_bound(weights, cell.cubic(i), cv(radius), blocks)
            d, e, f, g = cell.theta(i)
            cube = d + e*3*chi + f*3*(chi**2) + g*(chi**3)
            value = lead - cube*radius - q4*radius**2
            graph = ((lead-loss).flo(), i, lead.flo(), loss.fhi())
            tensor = (value.flo(), i, lead.flo(), cube.fhi(), q4.fhi())
            if best_cube is None or graph > best_cube:
                best_cube = graph
            if best_tensor is None or tensor > best_tensor:
                best_tensor = tensor
        print('R', radius, 'graph', best_cube, 'tensor', best_tensor)
    return cell, weights, blocks


if __name__ == '__main__':
    evaluate(expand(), LO, HI, CHI)

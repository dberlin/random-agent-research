"""Same enclosure, tighter Schlaefli propagation on long paths."""
import sys
import price
price.ctx.prec = 704
price.pi = price.A.pi()


def advance(c, r, u, initial):
    poly, bounds = price.step(c, r, 420, initial)
    h = abs(u)
    assert h < price.A('.35')
    tail = h**421/(1-h)
    return [p(u)+price.A(0,m*tail) for p,m in zip(poly,bounds)]


price.advance = advance
from band import check
check(*map(int, sys.argv[2:5]))

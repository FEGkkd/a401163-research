"""Rational margins for genuine-prefix averaging and the height-shell bounds."""
from fractions import Fraction as F

alpha = F(".7659")
delta = F(".00201")
vmax = [F(".00085"), F(".00087"), F(".00089")]
bounds = [((1-alpha)*v-alpha*min(v,F(".00087")))/2 for v in vmax]
assert max(bounds) < F("-.000225")
assert F(".00202") - 2*F(".00113") == F("-.00024")
s = F(".998")


def left(beta):
    return beta-1+((1-alpha)*s+delta+(s+delta)*3*beta/(1+beta))/2


assert left(F(".4306")) < 0
assert 0 < left(F(".43075")) < F(".000175")
assert left(F(".43075")) - F(".00022") < F("-.000045")
r = F(".144")
assert (s+delta)*3*r/(2-3*r)-r-(F(".2227")*s-F(".09")) < F("-.00074")
assert 3*r/(2-3*r) > F(".2227")
print("prefix curvature and both density margins verified by rational arithmetic")


"""Exact coefficient checks for the gap estimate and clock integral."""

from fractions import Fraction as Q

from ouropen_emit import Emitter


def main():
    out = Emitter()
    p = [1, Q(1, 2), -Q(1, 8), Q(1, 2**4)]
    square = [sum(x*y for i, x in enumerate(p) for j, y in enumerate(p)
                  if i+j == n) for n in range(2*len(p)-1)]
    residual = [v * 2**8 for v in square[2:]]
    out.check('cubic', square[:2] == [1, 1] and
              residual == [0, 0, 4*5, -4, 1])
    # After multiplication by (1+eta), the normalized integral is
    # 2(1-eta) - (1-eta)^2. Compare all three coefficients.
    linear = [1, -1]
    coeff = [sum(a*b for i, a in enumerate(linear)
                 for j, b in enumerate(linear) if i+j == n)
             for n in range(3)]
    out.check('clock', [2*x-y for x, y in zip(linear+[0], coeff)]
              == [1, 0, -1])
    out.emit('degree', len(square)-1, note='Degree of the squared cubic')
    out.save()


if __name__ == '__main__':
    main()

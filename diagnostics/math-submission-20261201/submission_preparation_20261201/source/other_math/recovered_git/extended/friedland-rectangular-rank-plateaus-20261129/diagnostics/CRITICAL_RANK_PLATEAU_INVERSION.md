# Closed-form inversion of Friedland rank plateaus

For each admissible pair `3≤a≤b`, let
`B=(a−1)(b−1)`, `s=a+b−2`, and choose
`b≤c≤B`. The predicted rank is
$$
r_0(a,b,c)=\left\lceil\frac{abc}{c+s}\right\rceil.
$$
The exact identity `ab=B+s+1` implies
$$
abc=(B+1)(c+s)-s(B+1-c).
$$
Consequently, writing `k=B+1-r_0(a,b,c)`,
$$
k=\left\lfloor\frac{s(B+1-c)}{c+s}\right\rfloor.
$$

## Explicit endpoints for *every* rank plateau

For an integer `k≥0`, the condition
`k=floor(s(B+1-c)/(c+s))` is equivalent to

$$
\boxed{
  \frac{s(B-k)}{s+k+1}<c\le\frac{s(B+1-k)}{s+k}
}.
$$

**Proof:** `k≤q<k+1` with `q=s(B+1-c)/(c+s)`
is equivalent to the two inequalities

$$
k(c+s)\le s(B+1-c),\qquad
s(B+1-c)<(k+1)(c+s).
$$

Rearranging and collecting the terms with `c`
gives `(s+k)c≤s(B+1-k)` and
`s(B-k)<(s+k+1)c`, respectively. Each operation
is reversible since `c+s>0`.

It follows that the exact **integer** interval for a nonempty
`k`-plateau is

$$
\boxed{\begin{aligned}
c_{\min}(k)&=
\max\!\left(b,\left\lfloor\frac{s(B-k)}{s+k+1}\right\rfloor+1\right),\\
c_{\max}(k)&=
\min\!\left(B,\left\lfloor\frac{s(B+1-k)}{s+k}\right\rfloor\right).
\end{aligned}}
$$

An empty interval is skipped: adjacent critical widths can jump
by more than one predicted rank (for example `a=5,b=6` skips
`r=13`). Formula-based induction should therefore target actual
nonempty rank intervals, not assume every natural `k` occurs.

## Proof strategy consequence

The already-constructed tangent coordinate truncation lemma shows:
**one full-rank certificate at `c_max(k)` suffices for every
`c_min(k)≤c≤c_max(k)`**. This can reduce finitely many
third-axis widths for each fixed `a,b` to the set of rank-jump
anchors, explicitly described above.

However `a,b` themselves are unbounded; the formula does not
reduce Friedland's *entire* conjecture to finitely many cases.
It isolates the still-open geometric task of constructing a
rank-sharp certificate at every actual anchor uniformly in `a,b,k`.

The reproducible standard-library program
[`plateau_anchors_by_formula.py`](./plateau_anchors_by_formula.py)
computes these endpoints without scanning the third-axis domain.
It independently audits a large finite range of `a,b,c` against
the original dimension-count ceiling, but the universal identity
is justified by the algebra above, not by finite sampling.

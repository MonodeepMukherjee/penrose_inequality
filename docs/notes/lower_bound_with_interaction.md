> Working note, written and then checked by separate AI agents. Theorem 1 is in Lean (`InteractionBound`, `Sandwich`); Theorems 2 and 3 are on paper.
> Time-symmetric data ($K = 0$), where Bray's theorem (2001) already gives the sharp inequality.
> No claim of novelty. "Area" is the least area enclosing the punctures, not the horizon area.

## Distance-dependent lower bound for the least enclosing area - PROVED

```text
Setting: K=0, psi = 1+sum a_i/r_i, r_i=|x-c_i|, d_ij=|c_i-c_j|, m_i=2a_i, M=sum m_i. This is a LOWER bound on A,
i.e. the opposite direction to Penrose (A <= 16 pi M^2, Bray). It is not a proof of any Penrose inequality.

## Theorem 1 (any N, any masses, any positions) - PROVED, now in Lean

  A >= 64 pi sum_i b_i,   b_i = a_i^2 + sum_{j!=i} 2 a_i^2 a_j/(a_i+a_j+d_ij).   Equivalently
  A >= 16 pi [ sum m_i^2 + sum_{i<j} 2 m_i m_j * mu_ij/(mu_ij+d_ij) ],   mu_ij=(m_i+m_j)/2,
  16 pi M^2 - A <= 16 pi sum_{i<j} 2 m_i m_j d_ij/(mu_ij+d_ij).
Two equal holes, total M, distance d:  **A >= 16 pi M^2 (M+d)/(M+2d)**.
d->0 gives 16 pi M^2; d->infinity gives 16 pi sum m_i^2, always strictly better than that old bound (N>=2).

Proof. X = 16 sum b_i x_i/r_i^3 (x_i=x-c_i) is divergence free off the punctures, flux 64 pi sum b_i. Need |X|<=psi^4.
Put s_i=a_i/r_i, u=sum s_i, D=(1+u)^4/16-u^2=(u-1)^2(1+6u+u^2)/16 >= 0. Since |X|<=16 sum b_i/r_i^2, it suffices that
  (*) sum s_i^2 + sum_{i<j} 2(s_i^2 a_j+s_j^2 a_i)/(a_i+a_j+d_ij) <= u^2 + D.
Pair step: let s=s_i, t=s_j, a=a_i, b=a_j, d=d_ij, ordered so r_i<=r_j. Then W:=b s-a t>=0 and r_j-r_i=W/(st)<=d.
The left side of (*) decreases in d, and with d0=W/(st):
  s t(a+b+d0) - (s^2 b+t^2 a) = (1+t-s) W   (expand).
So (s^2 b+t^2 a)/(a+b+d) <= st + (s-t-1)_+ W/(a+b+d0) <= st[1+(s-t-1)_+], as W/(a+b+d0)<=W/d0=st (trivial if W=0).
Sum over pairs: LHS(*) <= u^2 + E, E=sum_{i<j} 2 s_i s_j (|s_i-s_j|-1)_+. With m=max s_i: if m<=1, E=0. If m>1,
  E <= (m-1) sum_{i<j}2s_i s_j = (m-1)(u^2-sum s_i^2) <= (m-1)(u-m)(u+m) <= ((u-1)^2/4)(2u) = u(u-1)^2/2 <= D
by AM-GM and 1+6u+u^2>=8u. This is (*).
Calibration: let E contain neighbourhoods of the punctures and be bounded. Multiply X by a smooth 0<=eta<=1 that vanishes
near the punctures and far away, equals 1 in between, with the inner transition shells inside E and the outer one outside.
Then |eta X|<=psi^4, eta X is smooth and compactly supported, and int_E div(eta X) = sum_i 4pi*16 b_i. So every enclosing
E has weighted perimeter >= 64 pi sum b_i; take the infimum. QED

## Theorem 2 (sharp at first order as d_ij->infinity, a_i fixed) - PROVED

  A = 64 pi sum_i a_i^2 (1 + 2 sum_{j!=i} a_j/d_ij) + O(d^-2)   (d=min d_ij).
Lower: Theorem 1. Upper: take the union of balls B(c_i,a_i). On the i-th sphere psi=2+h, h=sum_{j!=i} a_j/|x-c_j|, whose
mean is exactly sum a_j/d_ij, and psi^4=16+32h+O(h^2); so its area is 64 pi a_i^2(1+2 sum a_j/d_ij)+O(d^-2). QED
(The leading interaction term in A is therefore exact: 16 pi sum_{i<j} m_i m_j (m_i+m_j)/d_ij.)

## Theorem 3 (two equal holes: the best constant this family can give) - PROVED

Let a_1=a_2=a=M/4, delta=d/a. Over all X=16 sum b_i x_i/r_i^3 with |X|<=psi^4, the maximal flux is 128 pi a^2 beta*,
  beta* = min_{u>0} (1+u)^4 (1+2/R)/(16u^2),  R=sqrt(4+delta^2 u^2).
Parametrically in R>=2: v=(R-2)/R^2 (in [0,1/8]), u=(1+v)/(1-v), delta=sqrt(R^2-4)/u, beta*=(1+2/R)/(1-v^2)^2.
Proof. With s=a/r1, t=a/r2, p=st: the triangle inequality is u^2-4p<=delta^2 p^2, i.e. p>=u^2/(2+R), so
s^2+t^2=u^2-2p<=u^2 R/(2+R), giving |X|<=psi^4 for b_i=a^2 beta*. Equality in both steps holds on the axis behind a hole,
where every u>0 occurs. Conversely, for any (b1,b2), average the axis conditions behind hole 1 and behind hole 2 at mirror
points: this gives (b1+b2)/(2a^2)<=beta*. The function of u blows up at 0 and infinity, so its min is at a critical
point, where (u-1)/(u+1)=(R-2)/R^2. QED
Corollary (closed form, better for small d). R>=2 gives u<=9/7 at the minimiser, and (1+u)^4>=16u^2, so
  **A >= 8 pi M^2 [1 + M/sqrt(M^2+(18d/7)^2)]**;  hence A >= 16 pi M^2 (1-O(d^2/M^2)) as d->0.
It beats (M+d)/(M+2d) for d < 1.53 M, and is worse beyond.

## Numerical check (scratch script, not kept)

- sympy confirms both identities. 6000 random configurations (N=2..7, masses over 3 decades, a third collinear), 3000
  points each: max |X|/psi^4 = 0.99999992, no violation. beta* by grid and by the parametric formula agree to 7 digits.
- Two equal holes, A/(16 pi M^2). Upper = min(1, (1+a/d)^2/2): both entries quote the Riemannian Penrose inequality
  (the second applied at the two inner ends, area of each end's outermost minimal surface <= 16 pi (2a(1+a/d))^2).
  d/M      0.125   0.25    0.5     0.707   1       1.531   2       5       25
  Thm 1    0.90000 0.83333 0.75000 0.70711 0.66667 0.62309 0.60000 0.54545 0.50980
  Cor      0.97601 0.92059 0.80697 0.74095 0.68122 0.62310 0.59543 0.53877 0.50778
  beta*/2  0.98463 0.94228 0.83271 0.76466 0.70290 0.64183 0.61195 0.54771 0.50990
  upper    1       1       1       0.91605 0.78125 0.67662 0.63281 0.55125 0.51005

## Limits, failures, not checked

- FAILED: b_i=a_i^2(1+a_j/d)^2 (squared individual masses) cannot calibrate for two equal holes: beta* is smaller. The
  tempting beta=1+2/sqrt(4+delta^2) also fails: it is the u=1 value, and the true minimiser has u>1 slightly.
- Theorem 3's optimality is only within central fields; the true A can be larger (general divergence-free X). A itself was
  not computed. No optimal analogue of Theorem 3 for unequal masses or N>=3. Novelty against the literature not checked.
- Theorem 1 has since been proved in Lean.
```

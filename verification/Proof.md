# Proof guide

This guide follows [the checked Lean file](Encounter539.lean). The argument uses a scalar differential inequality for the squared separation. It avoids constructing a variational solution for each perturbed orbit.

## 1. The extremal question

Use length unit $R>0$ and time unit $\sqrt{R^3/\mu}$. Let $A$ denote the semimajor-axis cap in these units and put $\alpha=1/A$. Assume $1\le A\le 3/2$, sample spacing $2h$ with $0<h\le0.04$, and a pass within distance $0\le m\le0.01$. The two orbits are independent and may lie in different planes.

Let $E(t)$ solve
$$
E-(1-\alpha)\sin E=\alpha^{3/2}t.
$$
Set
$$
X(t)=\frac{\cos E(t)-(1-\alpha)}{\alpha},
\qquad
Y(t)=\sqrt{\frac{2-\alpha}{\alpha}}\sin E(t).
$$
The greatest possible value of the **smaller squared distance** at the two sample times is
$$F(h)=m^2 X(h)^2+4Y(h)^2.$$
In the early Lean comparison lemmas the variable `m` is already squared. Starting with the statement in section 15, `m` is a distance as in this guide.

## 2. Why equality is possible

Let $d=m/2$ and $c=\sqrt{1-d^2}$. Put the two trajectories in three dimensions,
$$
x_1(t)=(cX(t),Y(t),dX(t)),\qquad x_2(t)=(cX(t),-Y(t),-dX(t)).
$$
They are isometric images of the ellipse with semimajor axis $A$ and unit periapsis. Their squared separation is $F(t)$. At the midpoint the positions are $m$ apart and the transverse velocities are opposite. At $-h$ and $h$ the distances agree. For the permitted interval Lean proves $F(t)\ge m^2+3t^2$. Thus the minimum is exactly $m$.

Sections 13 and 14 of the source construct the inverse of Kepler's equation and differentiate it. They verify the Cartesian dynamics, energy and angular momentum of the witnesses. The witness is needed to establish optimality, since an upper bound alone could be too large.

## 3. What is being assumed about a trajectory?

Section 12 models each coordinate as a function on real time with its actual first and second derivatives. For a reciprocal semimajor axis $b=1/a\in[\alpha,1]$ the data satisfy
$$r=|x|>0,\qquad x''=-x/r^3,\qquad |x'|^2=2/r-b,\qquad |x\times x'|^2\ge2-b.$$
At the smaller turning radius $q$ the squared angular momentum is $q(2-bq)$. For $bq\le1$, compare this with $2-b$ by factoring their difference as $(q-1)(2-bq-b)$. Section 21 proves the resulting equivalence to $q\ge1$.

For $y=r^2$ these invariants imply
$$
1\le r\le2,\quad y''=2/r-2b,\quad
(y')^2\le\tfrac43(y-1).
$$
All three consequences are proved in the Cartesian part of the file. They apply to prograde and retrograde orbits alike.

## 4. Center time at the true encounter

Take a minimum of the continuous squared separation $Q=|x_1-x_2|^2$ over the closed gap. An endpoint minimum is immediate. Otherwise translate it to zero, so $Q'(0)=0$. First use $m^2=Q(0)$, then increase it to the specified threshold if necessary. By reversing time we can write the sample times as $a,-b_*$ with $0<a\le h\le b_*$ and $a+b_*=2h$.

Write $r_i=|x_i|$, $y_i=r_i^2$, $f_i=1/r_i^3$ and $v_i=x_i'$. The exact identity is
$$
Q''=8/r_1+8/r_2-4(b_1+b_2)
+(y_1-y_2)(f_2-f_1)-(f_1+f_2)Q-2|v_1+v_2|^2.
$$
Here $b_i$ are reciprocal semimajor axes. The positive radial correction cannot simply be dropped. Section 12 derives a coarse upper bound
$$
Q''\le 8(2-\alpha)-2\sum_i(2-2/r_i).
$$
If either $y_i(0)>1.07$, the radial equation and derivative bound imply $2-2/r_i\ge0.01$ throughout the nearer segment. Integrating twice gives the desired conclusion using $F(h)\ge m^2+(4(2-\alpha)-0.01)h^2$. Section 20 uses a slightly stronger version for strictness.

## 5. A comparison that is exact on the attaining trajectories

For the remaining case let $l^2=X^2+Y^2$ and $L=X'/X$ on the short interval. Define $W=Q-F$. Expand
$$
|v_1+v_2-L(x_1+x_2)|^2\ge0.
$$
The square vanishes for the attaining pair because their sum is $(2cX,0,0)$. This choice removes the unknown velocity sum without losing equality at the desired solution.

Write $\delta_i=y_i-l^2$, $C=f_1+f_2+2L^2$, and $k=4/l^3-1.5F/l^5-4L^2$. Sections 3–6 and 12 prove
$$
W''\le2LW'-CW+R_1+R_2,\qquad
R_i=-k\delta_i-4(b_i-\alpha)-4L\delta_i'+6\delta_i^2 .
$$
The quadratic allowance comes from bounding the inverse-radius remainder and the radial correction in the identity for $Q''$. No assumption about alignment of the orbital planes appears in this comparison.

To see why a single time direction is insufficient, put $p_i^2=y_i(0)-1+b_i-\alpha$ and $P=p_1+p_2$, taking nonnegative roots. For $|t|\le0.08$ the individual radial error can be of order $p_i$. The first-order part changes sign on reversing time. Section 5 estimates the sum of the two radial errors by adding their equations before bounding the remainders. Section 6 obtains
$$R_i(t)\le0.85p_i,\qquad R_i(t)+R_i(-t)\le-5.5p_i^2.$$

## 6. From reflected times to unequal endpoints

Sections 7–9 use the positive weight $B=1-2t^2$, the quotient $U=W/B$, and
$$J=\frac{W'B+4tW}{X^2}.$$
Differentiation removes the first derivative term in the inequality for $W$. A comparison on the short interval bounds $U$ by its maximum and closes the estimate. For $0\le s\le t\le0.08$ in either direction,
$$
U(\pm t)\le0.004P,\qquad U(\pm t)-U(\pm s)\le0.55P(t^2-s^2).
$$
For the reflected sum the stronger bound is
$$U(t)+U(-t)\le-1.2P^2t^2.$$

If the nearer sample exceeds $F(h)$, then $3(h^2-a^2)<B(a)U(a)\le0.55Pa^2$. Thus the displacement $h-a$ is small compared with $Pa$. Section 10 combines this restriction with the last two inequalities to obtain
$$W(a)+W(-b_*)\le-12(h-a)^2.$$
But $F''\le12$ implies $F(a)+F(b_*)\le2F(h)+12(h-a)^2$. Hence the two samples cannot both exceed $F(h)$. The proof accommodates a stationary minimum arbitrarily near one sample.

## 7. The strict cap and the Earth value

For $\alpha<1$, use the attaining ellipses at successively smaller axis caps. Section 16 proves convergence by continuity of the inverse Kepler equation. Section 20 proves strict inequality when an axis is below the cap. The limit for a strict cap is therefore approached but never reached.

With the constants in [the verification record](README.md),
$$\alpha=6371/9000,\quad h=30\sqrt{398600.4418/6371^3},\quad m=1.5/6371.$$
Sections 17 and 18 enclose the dimensionless eccentric anomaly strictly between 0.031335162943318 and 0.031335162943319 radians. The proof uses exact rational arithmetic, monotonicity, and upper and lower Taylor inequalities obtained by differentiation. It gives the stated kilometre enclosure for $G=6371\sqrt{F(h)}$. Sections 19 and 21 transfer these statements to observations 60 seconds apart with times and distances in physical units.


# Zeta Mechanics

*A proof summary of Levent Alpöge’s Riemann hypothesis formalization*

The proof bounds a smoothed prime sum from above on arbitrarily late
windows. A zero too far to the right would give that sum’s Mellin
transform a pole. The pole would force the sum to exceed the bound
somewhere in every sufficiently late window. This excludes zeros to the
right of the critical line. Functional equations exclude their
reflections to the left. The difficult input is the window bound, built
from iterated theta lifts, a lattice slope inequality, character
averaging and cohomological estimates. [Alpöge’s announcement][remark] ·
[Bartosz Naskręcki’s architecture guide, sections 1–7][guide] ·
[Formal endpoints][main]

## 1. The target and the order of choices

Write $s=\sigma+i\tau$. The Riemann hypothesis says that every
nontrivial zero of the Riemann zeta function $\zeta(s)$ satisfies
$\sigma=1/2$. The proof also covers the zeros in the open critical
strip of Dirichlet $L(s,\chi)$, where $\chi$ is a multiplicative
character on the units modulo an integer, extended by zero on
nonunits. Its right-half-plane result ranges over all positive moduli,
with the principal pole at $s=1$ excepted. [Formal statements][statements]

The analytic implication uses a real statistic $G_F$ made from a
finite, positively weighted family $F$ of such characters. For
$0<\theta<1$ and $\delta>0$, its window hypothesis is

$$
\exists C\ \forall Y_0\ \exists Y\ge Y_0\
\forall y\in[Y,Y^{1+\delta}]\colon G_F(y)\le C y^\theta.
$$

This implies that every member of $F$ is zero-free for
$\Re s>\theta$. The arithmetic argument supplies windows with
$\delta=1/2$. For a zero of real part $\beta>1/2$, choose
$1/2<\theta<\min(\beta,1)$, then choose $\varepsilon>0$ small
enough that $1/2+9\varepsilon\le\theta$. The arithmetic supplies a
window after any given lower cutoff for those choices. This order is
why a family of near-square-root bounds suffices.
[Window implication][window-criterion] · [Choice of exponent][topwin]

## 2. The prime sum and its poles

The von Mangoldt weight $\Lambda(n)$ equals $\log q$ when
$n=q^j$ for a prime $q$ and $j\ge1$, and is zero otherwise.
At scale $y$, the ramp $(y/n-1)_+=\max(y/n-1,0)$ weights each
prime power below $y$, tapering to zero at the cutoff. For the trivial
character modulo one and for a nonprincipal character, respectively,
the centered sums are

$$
\begin{aligned}
G(y)&=\sum_{n\ge1}\Lambda(n)(y/n-1)_+
       -y\log y+(1+\gamma)y,\\
g_\chi(y)&=\sum_{n\ge1}\Lambda(n)\chi(n)(y/n-1)_+
       +y\frac{L'}{L}(1,\chi).
\end{aligned}
$$

Here $\gamma$ is Euler’s constant. Write $g_1=G$ for the admitted
trivial character. The proof uses $G_F=\sum_{\chi\in F} a_\chi\Re g_\chi$, with $a_\chi>0$. [Definitions][family]

For $\Re s>1$, the substitution $y=nv$ reduces the ramp’s
Mellin transform to the difference of two power integrals.

$$
\int_1^\infty (y/n-1)_+y^{-s-1}\,dy
=n^{-s}\left(\frac1{s-1}-\frac1s\right)
=\frac{n^{-s}}{s(s-1)}.
$$

The Euler product gives
$-L'/L(s,\chi)=\sum_n\Lambda(n)\chi(n)n^{-s}$ in that half-plane.
Thus the transform of $g_\chi$ for nonprincipal $\chi$ is

$$
\frac{-L'/L(s,\chi)+s\,L'/L(1,\chi)}{s(s-1)}.
$$

The centering removes the singularity at $s=1$. For the trivial
character, the Laurent expansion
$-\zeta'/\zeta(s)=1/(s-1)-\gamma+O(s-1)$ shows that division by
$s(s-1)$ gives polar terms $(s-1)^{-2}-(1+\gamma)(s-1)^{-1}$.
These are the Mellin transform of $y\log y-(1+\gamma)y$.
A zero $\rho$ of multiplicity
$m_\chi(\rho)$ in the open strip gives $L'/L$ the local form
$m_\chi(\rho)/(s-\rho)$ plus an analytic function. Its contribution
to the centered transform therefore has residue
$-m_\chi(\rho)/[\rho(\rho-1)]$. [Mellin ramp][mellin] ·
[Pole data][poles]

Taking real parts on the $y$-axis corresponds to averaging the
transforms for $\chi$ and $\bar\chi$. At any zero of a family
member the residue of the combined transform is

$$
-\frac{S(\rho)}{\rho(\rho-1)},\qquad
S(\rho)=\frac12\sum_{\chi\in F}a_\chi
\bigl(m_\chi(\rho)+m_{\bar\chi}(\rho)\bigr)>0.
$$

All multiplicities are nonnegative. A member that vanishes contributes
strictly to $S(\rho)$, so the pole survives the average. For a real
zero $0<\rho<1$, the residue itself is positive. The real-pole
case of the analytic argument uses this sign. [Family pole data][poles]

## 3. Localized Landau and a forced window violation

Let $u=\log y$, $g(u)=G_F(e^u)$, and let $\Phi$ denote the
Laplace transform of $g$, initially on a half-plane of absolute
convergence. The normalized derivative at $z=\sigma+i\tau$ is

$$
A_k(z)=\frac{(-1)^k}{k!}\Phi^{(k)}(z)
=\int_0^\infty g(u)\frac{u^k}{k!}e^{-zu}\,du.
$$

The nonnegative envelope has its peak at $u=k/\sigma$ for
$k>0$, with relative width of order $k^{-1/2}$. The formal tail
lemma chooses a fixed sufficiently large $\sigma>2$ and, for each
window $[U,(1+\delta)U]$, an order $k\ge U$. With the global
growth bound $|g(u)|\le C_0e^{2u}$, the contribution from outside
that window is bounded by a constant times $\sigma^{-k}$.
The tail estimate follows by exponential tilting and the exact
integral of $u^ke^{-au}/k!$, which is $a^{-k-1}$ for $a>0$.
[Tail estimate][tails] · [Window inequality][window-ineq]

Only an upper estimate for $g$ is needed inside the window. By the
triangle inequality, $|A_k(\sigma+i\tau)|+A_k(\sigma)$ is bounded
by the integral with integrand $|g|+g=2\max(g,0)$ against the
nonnegative envelope. An upper bound by $C y^\theta$ supplies a
nonnegative majorant $|C|y^\theta$, whose weighted Mellin integral
on the window is $|C|\delta\log Y$. This is at most $Y^\eta$
for any fixed $\eta>0$ once $Y$ is large. Combining the window
and tail estimates gives a bound of the form

$$
|A_k(\sigma+i\tau)|+A_k(\sigma)
\le C_1 e^{\eta U}(\sigma-\theta)^{-k},
\qquad U=\log Y.
$$

[Majorant construction][majorant] · [Normalized derivative bound][landau]

A simple pole with residue $c$ contributes exactly
$c/(z-\rho)^{k+1}$ to $A_k(z)$. The proof isolates a relevant
pole at distance $d<\sigma-\theta$ from its chosen center. Cauchy
estimates bound the analytic remainder using a larger radius than $d$.
In the nonreal case the proof also bounds the real-center term using
a pole-free disk. In the real case the nearest real pole contributes
with positive sign. The pole’s size is therefore bounded below at a
rate proportional to $d^{-k}$, up to terms growing at smaller
rates. Since $k\ge U$, one can choose $\eta>0$ small enough that
the ratio $((\sigma-\theta)/d)^k$ outgrows $e^{\eta U}$. The
two estimates contradict one another on sufficiently late windows.
Equivalently, a zero to the right of $\theta$ forces a violation of
the proposed upper bound in *every* sufficiently late window of the
specified shape. [Pole isolation and contradiction][landau] ·
[Passage from the statistic to nonvanishing][lemma-l]

## 4. How iterated theta lifts supply the estimate

Fix a primitive Dirichlet character $\psi$ and a large scale $x$.
The arithmetic construction works in auxiliary number fields, rebuilt
at appropriate scales. It uses a chain of theta lifts between
successive totally definite unitary groups. A theta kernel defines each
map on forms, and its integral structure allows one to measure how
divisible the image is at finite primes. Local divisibility of minors
feeds into the estimate for the composite of the maps. This is the
role played by high-order multiplicity in the Stepanov analogy.
[Architecture guide, section 4][guide] · [Local minor divisibility][minor]

On the finite side, a divisibility gain contributes the logarithm of
the prime times its valuation. The resulting quantity, called
$\mathrm{ASK}(a)$ at height $a$, has terms of the form

$$
\Lambda(n)(1-\chi_{-d}(n))\bigl(a/n-w_n\bigr)_+ .
$$

Here $K=\mathbb Q(\sqrt{-d})$, $\chi_{-d}$ is its quadratic
character, and $w_n$ depends on the Frobenius data and the chosen
weights. The character factor selects odd powers at inert primes
and includes the ramified contribution. On the infinite side, norm
and lattice covolume estimates give $\mathrm{MAIN}(a)$. Stirling
growth and the CM period formula account for the centering in the
prime sums. Bost’s slope inequality is the comparison between the two
sides. For equal $w_n=w$, the centered difference simplifies in the
guide’s notation to $w[G(a/w)-g_{\chi_{-d}}(a/w)]$.
[Architecture guide, section 4][guide] · [Slope inequality][slope] ·
[Character balance identity][balance]

The source guide expresses the error after the common weight $b$
is divided out and the chain is averaged over its $m$ lifts by

$$
\frac{\mathrm{ASK}(a)-\mathrm{MAIN}(a)}{b}
\ \le\ x^{O(\varepsilon)}\left(\frac{x}{m}+m+\sqrt{x}\right).
$$

Sharing the chain’s aggregate error produces $x/m$, while the
length-dependent cost contributes $m$. The balance is at the square
root scale. The archive allows an $\varepsilon$-dependent adjustment
to the chain length, and the loss is absorbed in the final exponent.
In Lean, `TopG` packages the production of compatible chain data
from admissible hosts on windows and their cohomological bounds.
`shapeWin` is a construction of this input from the geometric and
arithmetic data supplied to it. [Architecture guide, section 4][guide] ·
[Definition of TopG][topg] · [Construction of the TopG input][shape]

## 5. How averaging produces the positive character family

Let $o$ be the order of $\psi$. The finite character calculation
in the auxiliary abelian Galois group writes the centered difference as
a Fourier sum. Averaging translates over the subgroup fixing the
field of $\psi$ annihilates characters nontrivial on that subgroup.
The surviving terms consist of powers of $\psi$ and their twists by
the two auxiliary quadratic characters and their product.
[Character balance identity][balance] · [Architecture guide, section 5][guide]

In the cyclic quotient of order $o$, the coefficient calculation
uses weight $4/(3o+1)$ for the identity coset and $3/(3o+1)$ for
each other coset. The trivial Fourier coefficient is $1$. For a
nontrivial character $\xi$ of this quotient,
$\sum_{a\ne 1}\xi(a)=-1$, so its coefficient is
$(4-3)/(3o+1)=1/(3o+1)>0$. These are the weights that preserve
the poles in section 2. Errors from realizing the weights by finite
sets enter the arithmetic estimate. The family takes the primitive
characters inducing the powers of $\psi$.
[Architecture guide, section 5][guide] ·
[Final bound for the family][core]

The auxiliary primes are chosen using a mean-square estimate so
that the unwanted twists have small centered sums throughout the
relevant window. A Behrend-type thick set, constructed from digit
vectors on a sphere, restricts short linear relations and limits
how often a Frobenius orbit can encounter selected weights. The
arithmetic comparison `core_gm` has exponent
$1/2+(e_D+e_L+7)\varepsilon$. The window construction supplies
$e_D=2$ and $e_L=0$. For the family of $\psi$, the
resulting estimate on arbitrarily late windows is

$$
G_{F_\psi}(x)\le x^{1/2+9\varepsilon}
\qquad (Y\le x\le Y^{3/2}).
$$

[Choice of auxiliary primes][pair] · [Thick-set construction][thick] ·
[Family estimate][core] · [Window construction and constants][shape] ·
[Use of the exponent][topwin]

## 6. How the arithmetic gets a whole window

The divisibility of a theta chain comes with cohomological loss.
The terms in the loss are lengths of Galois cohomology classes that
become trivial locally above the coefficient prime $\ell$. In
`VWinAt ψ 401` the archive bounds the sum of these lengths, weighted
by $\log\ell$, for twists below the cutoff of order $x^{401}$.
The bound is $\exp(x^\varepsilon/2)$ for every $x$ in a common
window $[Y,Y^2]$. The formal statement bounds sums over arbitrary
finite sets of coefficient primes. [Cohomological window definition][vwin]

The proof of the window estimate uses the cyclotomic tower to
control the twists that can make the lengths large. The guide
describes these by finitely many $\ell$-adic centers, using
finite generation from Ferrero–Washington. A twist very close to a
center can spoil a range of scales. In logarithmic coordinates
the forbidden ranges have the form $[a,Ba)$ with $B\ge1$.

The interval lemma `window1` gives an explicit way to exhaust
these obstructions. Start with an upper endpoint $U>0$.
If no forbidden left endpoint lies in $(U/(2B),U]$, then
$[U/2,U]$ is clear. Otherwise, select such an endpoint, lower
the upper endpoint to $U/(2B)$, and remove that obstacle from the
list because it now starts beyond the search range. Induction on
the number $R$ of obstacles gives a clear interval $[v,2v]$,
with $v\ge U/(2^{R+2}B^R)$ and $2v\le U$. Exponentiating with
$U=\log X$ and $Y=e^v$ places $[Y,Y^2]$ inside
$[X^{1/(2^{R+2}B^R)},X]$. `supplyChi` uses the
cohomological window to obtain admissible hosts for the
ratio-$3/2$ prime-sum argument.
[Architecture guide, section 6][guide] · [Interval lemma][window1] ·
[Host supply][supply]

## 7. Automorphic input and the conclusion

The geometric foundation supplies Galois representations attached to
the required regular algebraic polarized cuspidal automorphic
representations over CM fields. Their local Frobenius and Langlands
compatibilities supply inputs to both the estimates for theta lifts
and the cohomological bound. At the final assembly the archive
combines the Galois representation row, local Langlands parameters
and the cohomological window with the unitary-group and local theta
packages, agreement of theta integrals, local matching and the
covolume estimate. [Architecture guide, section 7][guide] ·
[Galois representation input][galois] · [Final assembly][final]

For any primitive $\psi$ with a proposed zero to the right of
$1/2$, its family contains $\psi$. The arithmetic windows in
section 5 and the choice of $\theta$ and $\varepsilon$ in
section 1 contradict the forced violation from section 3. An
imprimitive character differs from its inducing primitive character
by finitely many Euler factors. Each factor $1-\psi(q)q^{-s}$
is nonzero for $\Re s>0$, since $|\psi(q)q^{-s}|<1$. This
passes the exclusion to imprimitive characters, with the principal
pole excepted.
[Arithmetic-to-analytic assembly][topg] · [Imprimitive descent][imprimitive]

In the open critical strip the completed functional equation takes a
zero for primitive $\psi$ at $s$ to a zero for
$\bar\psi$ at $1-s$. The gamma factors are nonzero and
regular there. A zero to the left would give one to the right, already
excluded. The zeta theorem uses the analogous reflection for the
completed zeta function and accounts for the trivial zeros and the
pole convention in the Mathlib statement. This gives RH for zeta and
the critical-line statement for Dirichlet $L$-functions.
[Conductor and reflection proofs][strip] · [Formal endpoints][main]

## Formal verification

Alpöge released the formalization on 20 November 2026 and credits
Claude in the announcement. The pinned mirror uses Lean 4.33.1
and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
Andrew Sutherland’s verification record reports compilation and
kernel replay of all 175,187 modules, independent checking of the
exported proof, and comparison of all five endpoint statements
against a separately prepared challenge. The endpoint axiom
audit lists `propext`, `Classical.choice` and `Quot.sound`.
The Lean and Mathlib communities issued a joint statement
confirming the RH statement and proof.
[Original release note][remark] · [Verification files][mit] ·
[Lean and Mathlib statement][lean]

[remark]: https://alpo.ge/remark.pdf
[guide]: https://nasqret.github.io/riemann-rev/guide/proof-guide.pdf
[mit]: https://math.mit.edu/~drew/grh/
[lean]: https://leanprover-community.github.io/blog/posts/riemann-hypothesis/
[main]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Main.lean
[statements]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Statements.lean
[window-criterion]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ZeroFreeOfRpowWindow.lean#L11-L14
[topwin]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean#L68-L81
[family]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/CharFamily.lean#L10-L45
[mellin]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/MellinRamp.lean#L10-L32
[poles]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/poleData.lean#L248
[tails]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/landauTails.lean
[window-ineq]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/landauWindowIneq.lean
[majorant]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/WindowHypOfRpow.lean
[landau]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/landauWindow.lean
[lemma-l]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/lemmaL.lean
[minor]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L132-L155
[slope]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LatticeSlopes/LatticeSlopesProofs/SlopeInequality.lean#L111-L125
[balance]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChBalance.lean#L200-L222
[topg]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean
[shape]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ShapeWin.lean
[pair]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/MeanSquareBounds/pairEx.lean#L112-L169
[thick]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean#L181-L187
[core]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean#L12-L74
[vwin]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean#L39-L49
[window1]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Window1.lean#L6-L58
[supply]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/SupplyChi.lean#L8-L16
[galois]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/RowSrc.lean#L6
[final]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean#L810-L813
[imprimitive]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/Imprimitive.lean
[strip]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ClaimStrip.lean

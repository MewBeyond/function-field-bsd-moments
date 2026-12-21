# Mixed leading terms and rank tails in towers of quadratic twists

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Article](main.pdf) · [LaTeX source](main.tex) · [Formal verification](../lean/README.md) · [Notices](../THIRD_PARTY_NOTICES.md)

AI-collaborative preprint. This work has not been peer reviewed.

## Scope

Fix an odd prime power $`q`$, a smooth projective geometrically connected curve $`B`$ over $`\mathbb F_q`$, and $`m\ge1`$ positive-dimensional abelian varieties $`A_i`$ over $`K=\mathbb F_q(B)`$ of dimensions $`g_i`$, allowing repetitions, constant and isotrivial varieties. For all sufficiently large even $`d`$, count once and uniformly each quadratic character of $`K`$ with ramification divisor of degree exactly $`d`$. Use the same twist by $`[-1]`$ at all levels $`K_a=\mathbb F_{q^a}(B)`$, $`a\ge1`$. For mixed moments fix a nonempty finite set of pairs $`(i,a)`$ with $`1\le i\le m`$ and $`a\ge1`$, real powers $`k_{ia}>0`$ and real rank weights $`u_{ia}`$. Tower tails hold for each $`i`$ and all real $`R\ge2`$. Analytic bounds and algebraic rank upper bounds are unconditional. The identification of the full arithmetic leading terms assumes P4, Theorem 1.2, for the indicated twists and levels.

## The mixed observable

Write $`r_{ia}`$ for the order of vanishing at one and $`D_{ia}`$ for the leading coefficient in the variable $`(s-1)a\log q`$. The same character is used across the tower, including when distinct characters yield isomorphic twists. Put

```math
W=\exp\left(\sum_{(i,a)\in\mathcal I} u_{ia}r_{ia}\right)
\prod_{(i,a)\in\mathcal I} \left(\frac{D_{ia}}{d^{r_{ia}}}\right)^{k_{ia}}.
```

Theorem 1 gives $`\mathbb E_d W\ll d^{\mathcal E}`$ without an additional power loss. The first sum below runs over ordered pairs in $`\mathcal I`$.

```math
\begin{aligned}
2\mathcal E&=\sum_{(i,a),(j,b)} k_{ia}k_{jb}\gcd(a,b)c_{ij}(\mathrm{lcm}(a,b))\\
&\quad+\sum_{(i,a)}k_{ia}\gcd(a,2)s_i(a/\gcd(a,2)).
\end{aligned}
```

Use the first cohomology sheaves $`V_i`$ on a common good open. In the geometric coinvariants of $`(V_i\otimes V_j)(1)`$, $`c_{ij}(e)`$ is the algebraic multiplicity of one for the $`e`$-th power of geometric Frobenius. The analogous multiplicity for the normalized symmetric square minus the one for the normalized exterior square is $`s_i(e)`$. The formula gives the exact logarithmic coefficient of the independent calculation. We do not claim a matching lower bound for the average over twists.

At level two a standard symplectic factor gives $`k(k-1)`$. A constant ordinary elliptic curve gives $`2k^2`$ there. Repeated copies at the same level add their weights.

For positive integral powers, attach to each level $`a`$ the permutation representation of one Frobenius cycle of length $`a`$. Tensor each sheaf with its cycle and take the direct sum with multiplicities $`k_{ia}`$. The exponent is the multiplicity of one on the geometric coinvariants of the Tate-twisted symmetric square of this sum. For positive real powers the exponent is convex and can be negative.

## Weighted full tower

Set $`T_i=\sup_{a\ge1}r_{ia}/a`$. Theorem 2 includes the unweighted choice $`W=1`$, $`\mathcal E=0`$, and also controls the weighted mass for any one of the fixed varieties, even a variety absent from the moment.

```math
\mathbb E_d[W\mathbf 1_{\{T_i\ge R\}}]
\ll d^{\mathcal E}\exp\left[-\frac{R}{4g_i}
(\log R+\log\log R-C)\right].
```

The event can use algebraic ranks unconditionally. In particular, for $`0<\varepsilon<1/(4g_i)`$ the probability is bounded by a constant times $`\exp(-(1/(4g_i)-\varepsilon)R\log R)`$. For $`Y=\max(2,T_i)`$ and any fixed $`\eta<1`$, Corollary 1 allows an additional weight $`\exp(Y(\log Y+\eta\log\log Y)/(4g_i))`$ in Theorem 1. At $`\eta=1`$ one may subtract a fixed constant $`\delta`$ inside the parentheses.

Section 8 gives a constant variety of any dimension $`g`$ over $`\mathbb F_3(t)`$. For either rank, a uniform bound $`\ll e^{-cR\log R}`$ with any positive level denominator $`f(a)`$ and $`c>0`$ requires $`\liminf_{n\to\infty}f(2n)/(2n)\ge cg`$. This excludes every positive sublinear denominator. For $`f(a)=a`$ it leaves a gap between the proved leading coefficient $`1/(4g)`$ and the obstruction $`1/g`$. At the latter coefficient a bound $`\ll\exp[-(R/g)(\log R+\log\log R-\delta)]`$ would require $`\delta\ge\log(g\log 3)`$.

## Arithmetic reading

Under [P4, Theorem 1.2 and (1.1)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex#L237-L283), use the Mordell–Weil rank and replace $`D_{ia}`$ by

```math
\mathcal B_{ia}=
\frac{\#\mathrm{Sha}(A_{ia}/K_a)\,\mathrm{Reg}(A_{ia}/K_a)\,
(q^a)^{\chi(B_a,\mathrm{Lie}\mathcal A_{ia})}\prod_v c_v}{
\# A_{ia}(K_a)_{\mathrm{tors}}\,\# A_{ia}^t(K_a)_{\mathrm{tors}}\,(a\log q)^{r_{ia}}}.
```

Use all local factors, geometric Frobenius on inertia invariants, natural logarithms for the bilinear Poincaré heights, and the empty determinant one. Here $`\mathcal A_{ia}`$ is the Néron model on the base-changed curve and each $`c_v`$ counts the residue-field points of its component group. The entire Tate–Shafarevich group occurs, including its characteristic-primary part. The estimate concerns the full quotient and gives no separate bound for the group order.

## Rebuild

Copy the source into an empty directory with the same Tectonic 0.17.0 bundle and fonts cached. In PowerShell run

```powershell
[System.Environment]::SetEnvironmentVariable('SOURCE_DATE_EPOCH','1797724800')
tectonic -C --keep-logs --color never main.tex
```

# Mixed leading terms and rank tails in towers of quadratic twists

**Lean 4.24.0 · Mathlib v4.24.0**

[Article](../paper/main.pdf) · [Conventions](Conventions.lean) · [Transcript](verify.log) · [SHA-256](files.sha256) · [Notices](../THIRD_PARTY_NOTICES.md)

This development accompanies an AI-collaborative preprint by GPT-6.3 Astra and Gemini 4 Neon, December 2026. It has not been peer reviewed.

## Scope

Fix an odd prime power $`q`$, a smooth projective geometrically connected curve $`B`$ over $`\mathbb F_q`$, and $`m\ge1`$ positive-dimensional abelian varieties $`A_i`$ over $`K=\mathbb F_q(B)`$ of dimensions $`g_i`$, allowing repetitions, constant and isotrivial varieties. For all sufficiently large even $`d`$, count once and uniformly each quadratic character of $`K`$ with ramification divisor of degree exactly $`d`$. Use the same twist by $`[-1]`$ at all levels $`K_a=\mathbb F_{q^a}(B)`$, $`a\ge1`$. For mixed moments fix a nonempty finite set of pairs $`(i,a)`$ with $`1\le i\le m`$ and $`a\ge1`$, real powers $`k_{ia}>0`$ and real rank weights $`u_{ia}`$. Tower tails hold for each $`i`$ and all real $`R\ge2`$. Analytic bounds and algebraic rank upper bounds are unconditional. The identification of the full arithmetic leading terms assumes P4, Theorem 1.2, for the indicated twists and levels.

## Statements

The namespace is `Moments`. [Conventions.lean](Conventions.lean) imports all the proof modules and gives the arithmetic dictionary. `Article.analytic` and `Article.arithmetic` treat the mixed moment. `Article.analytic_tower` and `Article.arithmetic_tower` give the corresponding tail bounds. Write $`r_{ia}`$ for the analytic order, $`D_{ia}`$ for the leading coefficient in $`(s-1)a\log q`$, and $`T_i`$ for the supremum of rank divided by level. The theorem uses the unnormalized weighted mass on the event.

```math
\begin{aligned}
W &= \exp\left(\sum_{(i,a)} u_{ia}r_{ia}\right)
\prod_{(i,a)}(D_{ia}/d^{r_{ia}})^{k_{ia}},\\
\mathbb E_d W &\ll d^{\mathcal E},\\
\mathbb E_d[W\mathbf 1_{\{T_i\ge R\}}] &\ll
d^{\mathcal E}\exp\left[-\frac{R}{4g_i}(\log R+\log\log R-C)\right].
\end{aligned}
```

The ordered double sum in [Legs.exponent](Moments/Legs.lean) includes repeated varieties. Its linear term is the signed difference of the symmetric and exterior square multiplicities. All multiplicities count eigenvalues algebraically after taking geometric coinvariants and powering Frobenius.

```math
2\mathcal E=\sum_{(i,a),(j,b)}
 k_{ia}k_{jb}\gcd(a,b)c_{ij}(\mathrm{lcm}(a,b))
 +\sum_{(i,a)}k_{ia}\gcd(a,2)s_i(a/\gcd(a,2)).
```

[MainResults](Moments/MainResults.lean) allows either rank interpretation in the event. The monitored variety may be absent from the moment. With $`Y=\max(2,T_i)`$, `Article.critical` allows an additional weight $`\exp(Y(\log Y+\eta\log\log Y)/(4g_i))`$ for any fixed $`\eta<1`$. At $`\eta=1`$, `Article.critical_endpoint` subtracts a fixed nonnegative constant inside the parentheses.

[SingleVariety](Moments/SingleVariety.lean) removes the weights and the tensor data. `Article.sharp_rank` uses the same exponential rate. `Article.epsilon_rank` includes the bound with $`(1/(4g_i)-\varepsilon)R\log R`$ in the negative exponential for $`0<\varepsilon<1/(4g_i)`$. The threshold and constants are chosen before the degree, sample and tail parameter.

## What enters the proofs

The formal statements are implications from finite models. The geometric construction and the application of the cited geometric theorems are mathematical arguments in the article.

* [Covers](Moments/Covers.lean) takes the fields, spaces of sections, additive evaluations, first jets, Riemann–Roch data and classification of covers by scalar orbits. The Picard count is used in the interpretation. Character multiplicities, the uniform sieve, independence in the degree range and the transfer for nonnegative polynomials are proved. [UniformDensity](Moments/UniformDensity.lean) also gives the Euler product limit for compatible closed-point windows.
* [Geometry](Moments/Geometry.lean) takes the point count, normalized Frobenius lists, conductor identity, all-place Euler trace and the compactly supported cohomology traces. The [packets](Moments/Weights.lean) record lower weights and missing Euler factors. The estimates on degree sums and higher prime powers are proved from these data. [Families](Moments/Families.lean) allows arbitrary selectors of varieties at fixed levels.
* [Triangular](Moments/Triangular.lean) takes independent fixed Kummer classes for the algebraic interpretation. The inequality between fixed dimension and the multiplicity counted by `Spectrum.rank` is proved without a rank-equality hypothesis.
* [AllPlaces](Moments/AllPlaces.lean) is the arithmetic input from [P4, Theorem 1.2, (1.1)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex#L237-L283). The coefficient in $`s-1`$ includes the entire Tate–Shafarevich group, both torsion groups, the positive regulator with natural logarithm heights, the Lie bundle term and all component factors. [ComplexLimit](Moments/ComplexLimit.lean) and [Conjugate](Moments/Conjugate.lean) compute the normalized positive coefficient. Its nonvanishing gives the order equality by uniqueness. Only the finite moment coordinates use P4.

## Proof guide

| Part | Entry points |
| --- | --- |
| Exact radial remainder and root filter | [RadialIntegral](Moments/RadialIntegral.lean), [RootBound](Moments/RootBound.lean), [RadialTrace](Moments/RadialTrace.lean) |
| Euler expansion and logarithmic coefficient | [Envelope](Moments/Envelope.lean), [SquareTrace](Moments/SquareTrace.lean), [Covariance](Moments/Covariance.lean), [Correlation](Moments/Correlation.lean) |
| Independent log moment and positivity of the covariance form | [Independent](Moments/Independent.lean), [CovarianceForm](Moments/CovarianceForm.lean) |
| Cycle counts, real powers, equality cases, merging duplicates | [Expanded](Moments/Expanded.lean), [ExponentRange](Moments/ExponentRange.lean), [Examples](Moments/Examples.lean), [Repetitions](Moments/Repetitions.lean) |
| Comparison with an overlapping linear statistic | [Degree](Moments/Degree.lean), [GoodTilt](Moments/GoodTilt.lean), [Rollback](Moments/Rollback.lean), [FirstBad](Moments/FirstBad.lean), [ComparisonTheorem](Moments/ComparisonTheorem.lean) |
| Full tower and critical weights | [Fejer](Moments/Fejer.lean), [Detect](Moments/Detect.lean), [OrderBounds](Moments/OrderBounds.lean), [RowRate](Moments/RowRate.lean), [FullTower](Moments/FullTower.lean), [CriticalMean](Moments/CriticalMean.lean) |
| Obstruction over the rational base | [TraceZeroLine](Moments/TraceZeroLine.lean), [Extremal](Moments/Extremal.lean), [Necessity](Moments/Necessity.lean), [EventProbability](Moments/EventProbability.lean) |

The independent model has a two-sided logarithmic estimate. The mixed moment over twists has an upper bound only. The separate cycle calculation uses the flip and the symmetric/exterior decomposition. The obstruction takes the individual trace and conductor of the exhibited twist, and proves the analytic rank and the limits on possible tail estimates. The identification by isogenies for that example is in the article.

## Reproduction

Use Lean 4.24.0 and a compiled Mathlib v4.24.0 with its dependencies on `LEAN_PATH`. Keep compiled project modules off that path. The compiler and the library search path can also be supplied as `-Lean` and `-MathlibPath`. From this directory use PowerShell 7 or Windows PowerShell 5.1.

```powershell
.\verify.ps1 -HashesOnly
.\verify.ps1 -Jobs 4
```

The second command builds 138 modules including `Conventions` with `--trust=0 -DwarningAsError=true`. Each run uses an empty directory under the sibling `work` directory. The driver checks the path before cleanup. Use `-Jobs 1` for serial compilation. The transcript follows dependency order independently of job scheduling.

[Check.lean](Check.lean) prints 268 definitions and types and checks the signatures and individual foundations of 632 named results. The verifier compares the names against the source files. [Kernel.lean](Kernel.lean) replays the 2,055 distinct project declarations in a fresh library environment at trust level zero. The 1,335 theorem entries include seven exact repeats. Matching names require identical universe parameters, types and proofs. The combined foundations are `propext`, `Classical.choice` and `Quot.sound`.

The default mode verifies the complete transcript and relative SHA-256 inventory byte for byte. For intentional source revisions, `-Refresh` regenerates the two files only after a successful check.

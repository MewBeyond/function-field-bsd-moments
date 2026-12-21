import Moments.AllPlaces
import Moments.CovarianceForm
import Moments.EventProbability
import Moments.Examples
import Moments.Expanded
import Moments.Independent
import Moments.MainResults
import Moments.Repetitions
import Moments.SingleVariety

/-!
# Arithmetic specialization

Fix an odd prime power $q$, a smooth projective geometrically connected curve $B$ over $\mathbb F_q$, and $m\ge1$ positive-dimensional abelian varieties $A_i$ over $K=\mathbb F_q(B)$ of dimensions $g_i$, allowing repetitions, constant and isotrivial varieties. For all sufficiently large even $d$, count once and uniformly each quadratic character of $K$ with ramification divisor of degree exactly $d$. Use the same twist by $[-1]$ at all levels $K_a=\mathbb F_{q^a}(B)$, $a\ge1$. For mixed moments fix a nonempty finite set of pairs $(i,a)$ with $1\le i\le m$ and $a\ge1$, real powers $k_{ia}>0$ and real rank weights $u_{ia}$. Tower tails hold for each $i$ and all real $R\ge2$. Analytic bounds and algebraic rank upper bounds are unconditional. The identification of the full arithmetic leading terms assumes P4, Theorem 1.2, for the indicated twists and levels.

## Dictionary and boundary

We prove implications about finite data. The curve, Néron models, étale
cohomology and the theorems that supply the data are interpreted in the
article. In particular, a proof here does not establish P4.

* The index type A labels varieties, I labels the moment coordinates,
  σ forgets the level, p.a is the level, p.k the positive power and p.u
  the real rank weight. A fixed h contains the normalized geometric
  coinvariant spectra, with multiplicity. G is the genus, g gives the
  dimensions, C is one fixed geometric size budget. Constants and degree
  thresholds precede the choice of the finite sample. The proofs work in
  every degree with these data. Geometric specialization uses large even
  degrees only. Empty I is useful for removing all weights.
* Family uses Γ for the characters and V for all closed points of degree
  at most d. The sign field Y is zero at ramification. Sites.r is the
  inverse square root of q. The constants field and residue fields have
  the stated sizes. In Covers, L is a system of representatives of the
  rational Picard torsor. After choices of bases each section space is Ω.
  E and J are the additive point and first jet evaluations. The Kummer
  classification gives the relation rel and the scalar action act. The
  geometric input includes surjectivity in the Riemann--Roch range, the
  dimension bounds, the description of the reduced locus and the local
  sign rule. No sample is assigned to a discarded section.
* Geometry supplies the normalized projective point count, local and
  global unit spectra, the conductor identity, and trace identities
  through d. In the local list f a missing place has the empty spectrum.
  EulerData.missing restores all missing Euler factors as signed packets.
  TraceData.lower uses degrees zero and one of compactly supported
  cohomology. A packet specifies eigenvalues and the weight bound before
  the sums over primes. The tensor traces use real local power traces.
  The joint moments need no semisimplicity of the Frobenius operators.
* Spectrum.rank a counts roots with a-th power one. The analytic quantity
  D is Spectrum.leading a. Reality supplies a conjugation permutation.
  The complex limit uses t = s - 1 and the parameter b = a log q.
  AllPlaces records the nonzero full leading term in t. The integer
  shaOrder includes the characteristic-primary part. The regulator is the
  absolute determinant with the natural logarithm pairing, components is
  the product of the residue-field component counts, eulerChar the Euler
  characteristic of the Lie bundle. Both torsion denominators are used.
  The one-sided version BSD includes the order equality. The complex
  specialization below derives it from the leading term.
* A RankChoice is analytic or given by Kummer classes. For the latter
  supply independent Frobenius-fixed classes at each positive level in
  one triangular realization of the normalized cohomology. The level
  zero in tower contributes zero. Weighted masses average over all Γ.
  Under P4 the finite moment coordinates suffice, even for an event
  using algebraic ranks throughout the tower.
* Cyclic.Split is the flip and symmetric/exterior decomposition on the
  untwisted tensor spectra. It is used for the additional exponent
  identities. The rank at one of a diagonal tensor is positive by the
  polarization. Obstruction.Test takes the rational base, its Picard
  count, the distinguished cover and its individual point trace formula.
  The family construction and the isogeny argument for algebraic equality
  in that example are in the article.
-/

noncomputable section
open Filter Topology
namespace Moments.Article

variable {I A : Type} [Fintype I] (p : Legs I) (σ : I → A)
    (q G : ℕ) {C : ℝ} (hC : 0 ≤ C) (h : Shapes A) (g : A → ℕ)

theorem coefficient (s : Spectrum) (z : Spectrum.Reality s)
    (a : ℕ) (hq : 1 < q) (ha : 0 < a) :
    0 < s.leading a ∧
      Tendsto (fun t : ℂ => s.polynomial a ((a*Real.log q:ℝ):ℂ) t /
        (t * ((a*Real.log q:ℝ):ℂ))^s.rank a)
          (𝓝[≠] 0) (𝓝 (s.leading a:ℂ)) := by
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  exact ⟨s.leading_pos a,Spectrum.determinant_limit z a
    (Complex.ofReal_ne_zero.mpr (by positivity))⟩

include hC

theorem analytic :
    ∃ (M : ℝ) (n : ℕ), ∀ d ≥ n, ∀ D : Family q G d C h g,
      av (D.analytic p σ) ≤ M * (d:ℝ)^p.exponent (h.along σ) := by
  obtain ⟨M,n,ht⟩ := mixed p σ q G hC h g
  exact ⟨M,n,fun d hd D => ht d hd D _ (D.analytic_formula p σ)⟩

theorem arithmetic :
    ∃ (M : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g) (a : D.Γ → I → Arithmetic),
      (∀ x i, Spectrum.Reality (D.u x (σ i))) →
      (∀ x i, (a x i).AllPlaces q (p.a i) (D.u x (σ i))) →
      av (fun x => p.arithWeight q d (a x)) ≤ M * (d:ℝ)^p.exponent (h.along σ) := by
  obtain ⟨M,n,ht⟩ := mixed p σ q G hC h g
  exact ⟨M,n,fun d hd D a z hp => ht d hd D _ (D.from_complex p σ a z hp)⟩

variable (j : A) (hg : 1 ≤ (g j:ℝ))

include hg

theorem analytic_tower :
    ∃ (M K : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g) (R : ℝ), 2 ≤ R →
      weighted (D.analytic p σ) (fun x => (D.u x j).rank) R ≤
        M * (d:ℝ)^p.exponent (h.along σ) * decay (g j) K R := by
  obtain ⟨M,K,n,ht⟩ := tower_tail p σ q G hC h g j hg
  exact ⟨M,K,n,fun d hd D => ht d hd D _ _ (D.analytic_formula p σ) (Or.inl rfl)⟩

theorem arithmetic_tower :
    ∃ (M K : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g)
      (a : D.Γ → I → Arithmetic) (r : D.Γ → ℕ → ℕ),
      (∀ x i, Spectrum.Reality (D.u x (σ i))) →
      (∀ x i, (a x i).AllPlaces q (p.a i) (D.u x (σ i))) →
      (∀ x, Kummer (D.u x j) (r x)) → ∀ R : ℝ, 2 ≤ R →
      weighted (fun x => p.arithWeight q d (a x)) r R ≤
        M * (d:ℝ)^p.exponent (h.along σ) * decay (g j) K R := by
  obtain ⟨M,K,n,ht⟩ := tower_tail p σ q G hC h g j hg
  exact ⟨M,K,n,fun d hd D a r z hp k =>
    ht d hd D _ r (D.from_complex p σ a z hp) (Or.inr ⟨k⟩)⟩

end Moments.Article

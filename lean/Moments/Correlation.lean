import Moments.Covariance

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)
variable [Fintype V] {C : ℝ} {M : ℕ} {h : Shapes I}

variable [Fintype I]

def logCost (C : ℝ) (h : Shapes I) :=
  ((∑ i, ∑ j, p.crossCost C h i j) + ∑ i, p.biasCost C h i) / 2

lemma totalCost (hM : 0 < M) :
    (p.coeff s f M).cost =
      ((∑ i, ∑ j, ∑ v ∈ s.below M, p.first s f M i v * p.first s f M j v) +
        ∑ i, ∑ v ∈ s.below M, p.second s f M i v) / 2 := by
  have he : (p.coeff s f M).cost = ∑ v ∈ s.below M,
      ((p.coeff s f M).quad v + (p.coeff s f M).lin v^2/2) := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    have hn : M ≤ s.deg v := le_of_not_ge (fun h => hv (s.in_below.mpr h))
    obtain ⟨h1,h2⟩ := p.cutoff s f hM hn
    simp [h1,h2]
  rw [he, sum_add_distrib]
  have heq : ∀ v, (p.coeff s f M).lin v ^ 2 =
      ∑ i, ∑ j, p.first s f M i v * p.first s f M j v := by
    intro v
    simp only [coeff,sq,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [heq]
  have ht : (∑ v ∈ s.below M, (p.coeff s f M).quad v) =
      (∑ i, ∑ v ∈ s.below M, p.second s f M i v) / 2 := by
    simp only [coeff,← sum_div]
    rw [sum_comm]
  rw [ht, ← sum_div, sum_comm (s:=s.below M)]
  simp_rw [sum_comm (s:=s.below M) (t:=(univ : Finset I))]
  ring

theorem logarithmic_coefficient (hc : s.Count C) (hC : 0 ≤ C) (ht : joint s f C M h)
    (hM : 0 < M) :
    |(p.coeff s f M).cost - p.exponent h * log M| ≤ p.logCost C h := by
  rw [p.totalCost s f hM, exponent, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    add_mul, add_sub_add_comm, logCost]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  simp_rw [sum_mul, ← sum_sub_distrib]
  apply add_le_add
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => p.covariance s f hc hC ht hM i j)))
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ => p.prime_square s f hc hC ht hM i))

end Moments.Legs

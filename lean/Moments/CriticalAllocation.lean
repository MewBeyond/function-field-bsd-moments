import Moments.CriticalWeight

noncomputable section
open Finset
namespace Moments

open Real
variable {g K η δ Z x v : ℝ}

def bump (g η δ x : ℝ) := exp (score g η δ (max 2 x))

def item (g K x v : ℝ) (n : ℕ) := exp (majorScore g K n) * tail n x v

lemma item_pos (hv : 0 ≤ v) (g K x : ℝ) (n : ℕ) : 0 ≤ item g K x v n :=
  mul_nonneg (exp_pos _).le (tail_nn hv ..)

def bins (Z : ℝ) (N : ℕ) := (range (N+1)).filter (fun n : ℕ => Z ≤ (n:ℝ))

lemma allocation (h : Credit g K η δ Z) (hg : 0 < g) (hv : 0 ≤ v)
    {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    v * bump g η δ x ≤ boundedScore g η δ Z * v + ∑ n ∈ bins Z N, item g K x v n := by
  have hz := h.start
  by_cases ht : x ≤ Z+1
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun n _ => item_pos hv ..)
    rw [mul_comm,bump]
    exact mul_le_mul_of_nonneg_right (h.bounded hg (le_max_left ..)
      (max_le (by linarith) ht)) hv
  have hp : 0 ≤ x := by linarith
  have hl := Nat.lt_floor_add_one x
  have hu : Z ≤ (⌊x⌋₊:ℝ) := by linarith
  have he := Nat.floor_le hp
  have hn : ⌊x⌋₊ ∈ bins Z N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hN),hu⟩
  have h0 : 0 < boundedScore g η δ Z := exp_pos _
  apply le_add_of_nonneg_of_le (mul_nonneg h0.le hv)
  apply le_trans _ (single_le_sum (fun n _ => item_pos hv g K x n) hn)
  rw [item,tail,if_pos he,bump,max_eq_right (by linarith : 2 ≤ x),mul_comm v]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h.compare hg hu he hl.le)) hv

lemma exp_series (Z : ℝ) (N : ℕ) : ∑ n ∈ bins Z N, exp (-(n:ℝ)) ≤ 4 := by
  have he : exp (-1) ≤ 3/4 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 1]
  have hx (n : ℕ) : exp (-(n:ℝ)) = exp (-1)^n := by rw [← exp_nat_mul]; ring_nf
  simp_rw [hx]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun n _ _ => pow_nonneg (exp_pos _).le n)).trans (geom_le_four (exp_pos _).le he _)

end Moments

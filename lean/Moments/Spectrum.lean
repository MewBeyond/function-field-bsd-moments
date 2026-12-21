import Moments.RadialTrace

noncomputable section
open Finset
namespace Moments

open Real

/-- Unit spectrum with repetitions. No diagonalizability information. -/
structure Spectrum where
  size : ℕ
  root : Fin size → ℂ
  unit : ∀ i, ‖root i‖ = 1

namespace Spectrum

variable (s : Spectrum)

def tr (n : ℕ) : ℝ := ∑ i, (s.root i ^ n).re
def rank (a : ℕ) : ℕ := #{i | s.root i ^ a = 1}
def factor (u : ℂ) : ℝ := if u = 1 then 1 else ‖1-u‖
def leading (a : ℕ) : ℝ := ∏ i, factor (s.root i ^ a)

lemma factor_pos (u : ℂ) : 0 < factor u := by
  unfold factor
  split_ifs with h
  · norm_num
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))

lemma leading_pos (a : ℕ) : 0 < s.leading a :=
  prod_pos (fun _ _ => factor_pos _)

lemma rank_le (a : ℕ) : s.rank a ≤ s.size := by
  apply le_trans (card_le_univ _)
  simp

lemma rank_sum (a : ℕ) : (s.rank a:ℝ) = ∑ i, if s.root i ^ a = 1 then (1:ℝ) else 0 := by
  rw [sum_boole, rank]

lemma tr_abs (n : ℕ) : |s.tr n| ≤ s.size := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin s.size, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      exact (Complex.abs_re_le_norm _).trans (by simp [norm_pow, s.unit])
    _ = _ := by simp

def logWeight (a : ℕ) (d k u : ℝ) : ℝ :=
  u*s.rank a + k*(log (s.leading a)-s.rank a*log d)

lemma weight_eq (a : ℕ) {d : ℝ} (hd : 0 < d) (k u : ℝ) :
    exp (s.logWeight a d k u) = exp (u*s.rank a) * (s.leading a / d^s.rank a)^k := by
  have hp := s.leading_pos a
  rw [logWeight, exp_add, rpow_def_of_pos (by positivity), log_div hp.ne'
    (pow_pos hd _).ne', log_pow, mul_comm k]

lemma logWeight_eq (a : ℕ) (d : ℝ) {k : ℝ} (hk : 0 < k) (u : ℝ) :
    s.logWeight a d k u = k * ∑ i, Radial.score d (u/k) (s.root i^a) := by
  rw [logWeight, leading, log_prod _ _ (fun _ _ => (factor_pos _).ne'), rank_sum,
    sum_mul, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold Radial.score factor
  split_ifs with h
  · rw [log_one]
    field_simp
    ring
  · ring

theorem logWeight_le {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hdvd : a ∣ M)
    {d k u : ℝ} (hd : 0 < d) (hk : 0 < k) (hc : exp (u/k) * M ≤ 3/4*d) :
    s.logWeight a d k u ≤ k *
      ((∑ l ∈ Icc 1 M, Radial.filterWeight a M l * (-s.tr l)) + s.size*(2*a/M)) := by
  rw [s.logWeight_eq _ d hk]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum
    (fun i _ => Radial.root_filter ha hM hdvd (s.unit i) hd hc)).trans_eq ?_) hk.le
  rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  simp_rw [tr, ← sum_neg_distrib, mul_sum]

end Spectrum

end Moments

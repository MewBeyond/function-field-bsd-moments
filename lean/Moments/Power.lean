import Moments.Pass

noncomputable section
open Finset
namespace Moments

open Real

def powerCost (k : ℕ) (t : ℝ) := (2*(k:ℝ)/t)^(2*k)

lemma powerCost_nonneg (k : ℕ) (t : ℝ) : 0 ≤ powerCost k t := by
  unfold powerCost
  rw [mul_comm 2 k, pow_mul]
  exact sq_nonneg _

lemma even_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x^(2*k) := by rw [pow_mul]; positivity

lemma even_abs (x : ℝ) (k : ℕ) : |x|^(2*k) = x^(2*k) := by rw [pow_mul,pow_mul,sq_abs]

lemma exp_symm (t : ℝ) (x : ℝ) :
    exp (t*|x|) ≤ exp (t*x) + exp (-t*x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem power_exp (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x^(2*k) ≤ powerCost k t * (exp (t*x) + exp (-t*x)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_symm t x) (powerCost_nonneg _ _))
  by_cases hk : k = 0
  · simp only [powerCost,hk,mul_zero,pow_zero,one_mul]
    exact one_le_exp_iff.mpr (by positivity)
  have hp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hu : |x| ≤ (2*k/t)*exp (t*|x|/(2*k)) := by
    rw [← div_le_iff₀' (by positivity)]
    rw [show |x|/(2*k/t) = t*|x|/(2*k) by field_simp]
    linarith [add_one_le_exp (t*|x|/(2*k))]
  rw [← even_abs]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) hu (2*k)) ?_
  rw [mul_pow,← exp_nat_mul,powerCost,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel₀ _ (show 2*(k:ℝ)≠0 by positivity)]

end Moments

import Moments.RadialIntegral

noncomputable section
open Finset
namespace Moments.Radial

open Real

def rho (m : ℕ) := exp (-3 / m)

lemma rho_pos (m : ℕ) : 0 < rho m := exp_pos _

lemma rho_lt {m : ℕ} (hm : 0 < m) : rho m < 1 := by
  apply exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma rho_power {m : ℕ} (hm : 0 < m) : rho m ^ m = exp (-3) := by
  unfold rho
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]

lemma radial_gap {m : ℕ} (hm : 0 < m) : 3/4 ≤ (m : ℝ)*(1-rho m) := by
  have h : 0 < (m : ℝ) := by positivity
  have h' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : rho m ≤ 1/(3/(m:ℝ)+1) := by
    rw [rho, neg_div, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (add_one_le_exp (3 / (m:ℝ)))
  have hx : (3:ℝ)/4 ≤ (m : ℝ)*(1-1/(3/(m:ℝ)+1)) := by
    field_simp
    linarith
  exact hx.trans (mul_le_mul_of_nonneg_left (by linarith) h.le)

lemma absorb {m : ℕ} (hm : 0 < m) :
    8 * rho m ^ (m+1) ≤ (m+1 : ℝ)*(1-rho m ^ 2) := by
  have hx : 13 ≤ exp 3 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 4)
    norm_num [sum_range_succ, Nat.factorial]
  have hu : 8 * exp (-3) ≤ 3/4 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  have hl := rho_pos m
  have hr := rho_lt hm
  rw [pow_succ, rho_power hm]
  nlinarith [radial_gap hm, mul_le_of_le_one_right (exp_pos (-3)).le hr.le,
    mul_le_of_le_one_right hl.le hr.le, mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hl.le hr.le) (Nat.cast_nonneg (α := ℝ) m)]

end Moments.Radial

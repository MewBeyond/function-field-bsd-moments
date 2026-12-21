import Moments.Degree
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Finset
namespace Moments.Poly

open Real Filter

def trunc (h : ℕ) (x : ℝ) := ∑ j ∈ range (h+1), (x/2)^j / (j.factorial:ℝ)

def square (h : ℕ) (x : ℝ) := (trunc h x)^2

lemma nn (h : ℕ) (x : ℝ) : 0 ≤ square h x := sq_nonneg _

lemma series (x : ℝ) : HasSum (fun j : ℕ => x^j/(j.factorial:ℝ)) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

lemma abs_finite (s : Finset ℕ) (x : ℝ) (h : ℕ) (h0 : ∀ j ∈ s, h ≤ j) :
    |∑ j ∈ s, (x/2)^j / (j.factorial:ℝ)| ≤ (2:ℝ)⁻¹^h * exp |x| := by
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_hasSum s (fun j _ => by positivity) (series |x|)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  simp only [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ _),abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ = (2:ℝ)⁻¹^j * (|x|^j / (j.factorial:ℝ)) := by rw [div_pow,inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (h0 j hj)) (by positivity)

lemma remainder (h : ℕ) (x : ℝ) :
    |exp (x/2) - trunc h x| ≤ (2:ℝ)⁻¹^h * exp |x| := by
  apply le_of_tendsto (((series (x/2)).tendsto_sum_nat.sub_const (trunc h x)).abs)
  filter_upwards [eventually_ge_atTop (h+1)] with n hn
  simp only [trunc]
  rw [← sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
  exact abs_finite _ _ _ fun _ hj => le_trans h.le_succ (mem_Ico.mp hj).1

lemma twice_abs (x : ℝ) : exp (2*|x|) ≤ exp (2*x) + exp (-2*x) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_neg (lt_of_not_ge h),mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

lemma error (h : ℕ) (x : ℝ) :
    |square h x - exp x| ≤ 3 * (2:ℝ)⁻¹^h * (exp (2*x) + exp (-2*x)) := by
  have h1 : |trunc h x| ≤ exp |x| := by
    simpa [trunc] using abs_finite (range (h+1)) x 0 (by simp)
  have h2 : |exp (x/2)| ≤ exp |x| := by
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    linarith [le_abs_self x,abs_nonneg x]
  have hs : |trunc h x + exp (x/2)| ≤ 3 * exp |x| :=
    (abs_add_le ..).trans (by linarith [exp_pos |x|])
  have he : exp x = exp (x/2)^2 := by rw [sq, ← exp_add]; ring_nf
  rw [square, he, sq_sub_sq, abs_mul]
  calc
    _ ≤ (3 * exp |x|) * ((2:ℝ)⁻¹^h * exp |x|) := by
      apply mul_le_mul hs _ (abs_nonneg _) (by positivity)
      rw [abs_sub_comm]
      exact remainder _ _
    _ = 3 * (2:ℝ)⁻¹^h * exp (2*|x|) := by rw [two_mul,exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (twice_abs x) (by positivity)

end Moments.Poly

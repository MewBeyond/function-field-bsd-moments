import Moments.LocalLaw

noncomputable section
open Finset
namespace Moments

open Real

lemma cosh_lower (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have he := hasSum_cosh x
  rw [← he.tsum_eq]
  have hn (i : ℕ) (_ : i ∉ range 2) : 0 ≤ x^(2*i)/((2*i).factorial:ℝ) := by
    rw [pow_mul]
    positivity
  refine le_trans ?_ (he.summable.sum_le_tsum (range 2) hn)
  simp [sum_range_succ,Nat.factorial]

lemma log_lower {t : ℝ} (ht : 0 ≤ t) : t-t^2 ≤ log (1+t) := by
  have h1 : 0 < 1+t := by positivity
  have he := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at he
  have hh : (1+t)⁻¹ ≤ 1-t+t^2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    linarith [show 0 ≤ t^3 by positivity]
  linarith

lemma log_cosh_lower (x : ℝ) : x^2/2 - (x^2/2)^2 ≤ log (cosh x) :=
  (log_lower (by positivity)).trans (log_le_log (by positivity) (cosh_lower _))

lemma interpolate_exp {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (x y : ℝ) :
    exp (r*x + (1-r)*y) ≤ r*exp x+(1-r)*exp y := by
  set a := r*x + (1-r)*y
  have h (b : ℝ) : (b-a+1)*exp a ≤ exp b := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rwa [← exp_add, sub_add_cancel] at he
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h x) hr)
    (mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr hu)))
  unfold a
  exact le_of_eq (by ring)

lemma mixture_floor {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (A b : ℝ) :
    exp (w^2*(-b) + (1-w^2)*log (cosh A)) ≤ mixture w 1 A b 0 := by
  have he := interpolate_exp (sq_nonneg w) (pow_le_one₀ hw hu) (-b) (log (cosh A))
  simpa only [mixture,neg_mul,one_mul,add_zero,exp_log (cosh_pos A)] using he

def logFee (C : ℝ) := C*exp C + C + C^2/2 + C^4/4

theorem local_log {C w A b : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (hu : w ≤ 1)
    (ha : |A| ≤ C*w) (hb : |b| ≤ C*w^2) :
    |log (mixture w 1 A b 0) - A^2/2| ≤ logFee C * (w^2)^2 := by
  have hg := mixture_floor hw hu A b
  have hp := lt_of_lt_of_le (exp_pos _) hg
  have h0 : 0 ≤ C*exp C*(w^2)^2 := by positivity
  have h1 : 0 ≤ (C+C^2/2+C^4/4)*(w^2)^2 := by positivity
  have h2 : A^2 ≤ (C*w)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [abs_le]
  constructor
  · have he := (le_log_iff_exp_le hp).mpr hg
    have hx := mul_le_mul_of_nonneg_left (log_cosh_lower A)
      (sub_nonneg.mpr (pow_le_one₀ hw hu (n:=2)))
    have hb' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (sq_nonneg w)
    have h3 := pow_le_pow_left₀ (sq_nonneg A) h2 2
    unfold logFee
    linarith [show 0 ≤ w^2 * (A^2/2)^2 by positivity,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg w)]
  · have he := (log_le_iff_le_exp hp).mpr (mixture_sharp hC hw hu ha hb 0)
    simp only [levy,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,unitFee] at he
    unfold logFee
    linarith

end Moments

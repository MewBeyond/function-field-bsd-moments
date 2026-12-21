import Moments.Power
import Moments.Coefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
open Finset
namespace Moments

open Real

def levy (C w y : ℝ) := C*w*|y|+y^2

def unitFee (C w A : ℝ) := A^2/2 + C*exp C*(w^2)^2

def mixture (w u A b y : ℝ) :=
  w^2 * exp (-u*b) + (1-w^2) * cosh (u*A+y)

lemma levy_nonneg {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (y : ℝ) :
    0 ≤ levy C w y := by unfold levy; positivity

lemma fee_nonneg {C : ℝ} (hC : 0 ≤ C) (w A : ℝ) :
    0 ≤ unitFee C w A := by unfold unitFee; positivity

lemma shift_bound {C w b : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (hu : w ≤ 1)
    (hb : |b| ≤ C*w^2) : exp (-b) ≤ 1 + C * exp C * w^2 := by
  have h1 : |b| ≤ C := hb.trans (mul_le_of_le_one_right hC (pow_le_one₀ hw hu))
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-|b|)) (exp_pos |b|).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h2
  have h3 := mul_le_mul hb (exp_le_exp.mpr h1) (exp_pos _).le (by positivity)
  linarith [exp_le_exp.mpr (neg_le_abs b)]

lemma mixture_sharp {C w A b : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (hu : w ≤ 1)
    (ha : |A| ≤ C*w) (hb : |b| ≤ C*w^2) (y : ℝ) :
    mixture w 1 A b y ≤ exp (unitFee C w A + levy C w y) := by
  let L := A^2/2 + levy C w y
  let B := C*exp C*(w^2)^2
  have hL : 1 ≤ exp L := one_le_exp_iff.mpr (by unfold L levy; positivity)
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : cosh (A+y) ≤ exp L := by
    apply (cosh_le_exp_half_sq _).trans
    rw [exp_le_exp]
    have he : A*y ≤ C*w*|y| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg y)
    unfold L levy
    nlinarith [sq_nonneg y]
  unfold mixture
  rw [neg_mul,one_mul,one_mul]
  calc
    _ ≤ w^2 * (1 + C * exp C * w^2) + (1-w^2)*exp L := by
      exact add_le_add (mul_le_mul_of_nonneg_left (shift_bound hC hw hu hb) (sq_nonneg w))
        (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (pow_le_one₀ hw hu)))
    _ ≤ exp L + B := by unfold B; nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg w)]
    _ ≤ exp L * (B+1) := by nlinarith
    _ ≤ exp L * exp B := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; unfold L B unitFee; ring_nf

lemma mixture_coarse {C w A b : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (hu : w ≤ 1)
    (ha : |A| ≤ C*w) (hb : |b| ≤ C*w^2) (u y : ℝ) :
    mixture w u A b y ≤ exp ((u^2*C^2 + |u| *C)*w^2 + levy C w y) := by
  let R := (u^2*C^2 + |u| *C)*w^2 + levy C w y
  have h1 : exp (-u*b) ≤ exp R := by
    rw [exp_le_exp]
    have hb1 : -u*b ≤ |u| *(C*w^2) := by
      rw [neg_mul]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      gcongr
    unfold R
    linarith [levy_nonneg hC hw y, sq_nonneg (u*C*w)]
  have h2 : cosh (u*A+y) ≤ exp R := by
    refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    have hy : y^2 ≤ levy C w y := le_add_of_nonneg_left (by positivity)
    have he := pow_le_pow_left₀ (abs_nonneg A) ha 2
    rw [sq_abs] at he
    unfold R
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg u),sq_nonneg (u*A-y),
      show 0 ≤ |u| *C*w^2 by positivity]
  calc
    _ ≤ w^2*exp R + (1-w^2)*exp R :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg w))
        (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (pow_le_one₀ hw hu)))
    _ = exp R := by ring

end Moments

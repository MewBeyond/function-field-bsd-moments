import Moments.Taper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Finset
namespace Moments.Radial

variable {z : ℂ} {t : ℝ}

lemma line_norm (ht : 0 ≤ t) (z : ℂ) :
    ‖(t : ℂ)*z‖ = t*‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

lemma inside (hz : ‖z‖ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(t : ℂ) * z‖ < 1 := by
  rw [line_norm ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz

lemma denominator (hz : ‖z‖ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1-z‖ ≤ 2*‖1-(t : ℂ)*z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ)*z)
  rw [norm_one, line_norm ht.1] at h
  calc
    _ = ‖(1-(t : ℂ)*z) - ↑(1-t)*z‖ := by push_cast; ring_nf
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by
      rw [line_norm (sub_nonneg.mpr ht.2)]
      nlinarith [ht.1]

def kernel (m : ℕ) (z : ℂ) (t : ℝ) : ℝ :=
  (z^(m+1)*(t : ℂ)^m/(1-(t : ℂ)*z)^2).re

lemma kernel_int (m : ℕ) (hz : ‖z‖ < 1) :
    IntervalIntegrable (kernel m z) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  unfold kernel
  apply Complex.continuous_re.comp_continuousOn
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun t ht => pow_ne_zero _ (Complex.slitPlane_ne_zero (slit (inside hz ht))))

lemma integral_rest (m : ℕ) (hz : ‖z‖ < 1) :
    ∫ t in (0 : ℝ)..1, kernel m z t = -(rest m z).re := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -(rest m (u*z)).re) (kernel m z t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have h := (rest_deriv m (inside hz ht)).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).mul_const z)
    convert h.real_of_complex.neg using 1
    simp only [kernel, ← Complex.neg_re]
    congr 1
    rw [mul_pow, pow_succ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (kernel_int m hz)]
  have h : rest m 0 = 0 := by simp [rest, poly]
  simp [h]

lemma kernel_bound (m : ℕ) (hz : ‖z‖ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    kernel m z t ≤ (4*‖z‖^(m+1)/‖1-z‖^2)*t^m := by
  have hp := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit hz))
  have hpt := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit (inside hz ht)))
  have hd := pow_le_pow_left₀ (norm_nonneg _) (denominator hz ht) 2
  unfold kernel
  apply (Complex.re_le_norm _).trans
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  have ht0 := ht.1
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ‖z‖^(m+1)*t^m by positivity)]

lemma rest_bound (m : ℕ) (hz : ‖z‖ < 1) :
    -(rest m z).re ≤ (4*‖z‖^(m+1)/‖1-z‖^2)/(m+1) := by
  rw [← integral_rest m hz]
  have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (kernel_int m hz) (g := fun t => (4*‖z‖^(m+1)/‖1-z‖^2)*t^m)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ ht => kernel_bound m hz ht)
  simpa [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv] using h

end Moments.Radial

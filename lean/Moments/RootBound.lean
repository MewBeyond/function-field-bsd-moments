import Moments.Radius

noncomputable section
open Finset
namespace Moments.Radial

open Real

lemma rational_re {z : ℂ} (hz : ‖z‖ < 1) :
    (z/(1-z)).re = (1-‖z‖^2)/(2*‖1-z‖^2)-1/2 := by
  have hp : 0 < Complex.normSq (1-z) := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit hz))
    positivity
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  field_simp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

theorem tapered {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = rho m) :
    Real.log ‖1-z‖ ≤ (poly m z).re / m + 1 / (2*m) := by
  have h := hz.trans_lt (rho_lt hm)
  have hr := rest_bound m h
  have hden := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit h))
  have ha : (4*‖z‖^(m+1)/‖1-z‖^2)/(m+1) ≤ (1-‖z‖^2)/(2*‖1-z‖^2) := by
    field_simp
    rw [hz]
    nlinarith [absorb hm]
  simp only [rest, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.log_re, rational_re h] at hr
  field_simp
  linarith

lemma shifted_norm {r : ℝ} (u : ℂ) (hu : ‖u‖ = 1) :
    r * ‖1-u‖^2 ≤ ‖1-(r:ℂ)*u‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq u, hu]
  simp
  nlinarith [sq_nonneg (1-r)]

lemma shifted {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : ‖u‖ = 1) (hne : u ≠ 1) :
    Real.log ‖1-u‖ ≤ (poly m (rho m * u)).re / m + 2 / m := by
  have hz : ‖(rho m:ℂ)*u‖ = rho m := by rw [line_norm (rho_pos _).le, hu, mul_one]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hq := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit (hz.trans_lt (rho_lt hm))))
  have hρ := rho_pos m
  have hl := Real.log_le_log (show 0 < rho m * ‖1-u‖^2 by positivity) (shifted_norm u hu)
  rw [log_mul hρ.ne' (by positivity), log_pow, log_pow, show Real.log (rho m) = -3/m from log_exp _] at hl
  have he : (2:ℝ) / m = 1/(2*m) + (3/m)/2 := by ring
  rw [he]
  rw [neg_div] at hl
  push_cast at hl
  linarith [tapered hm hz]

/-- A log contribution before raising to the moment power. -/
def score (d c : ℝ) (u : ℂ) : ℝ :=
  if u = 1 then c - log d else log ‖1-u‖

theorem root_score {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : ‖u‖ = 1)
    {d c : ℝ} (hd : 0 < d) (hc : exp c * m ≤ 3/4*d) :
    score d c u ≤ (poly m (rho m * u)).re / m + 2 / m := by
  unfold score
  split_ifs with h
  · subst u
    have hz : ‖(rho m:ℂ)*1‖ = rho m := by rw [line_norm (rho_pos _).le, norm_one, mul_one]
    have hn : ‖1-(rho m:ℂ)*1‖ = 1-rho m := by
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (rho_lt hm))]
    have h1 : exp c / d ≤ 1-rho m := by
      rw [div_le_iff₀ hd]
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<m by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (radial_gap hm) hd.le]
    have hl := log_le_log (by positivity) h1
    rw [log_div (exp_pos _).ne' hd.ne', log_exp] at hl
    have hr := tapered hm hz
    rw [hn] at hr
    apply hl.trans (hr.trans (add_le_add le_rfl ?_))
    field_simp
    norm_num
  · exact shifted hm hu h

end Moments.Radial

import Moments.OrderBounds

noncomputable section
open Finset
namespace Moments

open Real

def tiltTime (R M : ℝ) (H a j : ℕ) :=
  √(R * capacity H a) / (M*((j:ℝ)+2)^2)

lemma tilt_pos {R M : ℝ} {a : ℕ} (hr : 0 < R) (hm : 0 < M) (ha : 0 < a)
    (H j : ℕ) : 0 < tiltTime R M H a j := by
  have hp := capacity_pos ha H
  unfold tiltTime
  positivity

lemma tilt_mild {R : ℝ} {H a : ℕ} (ha : 0 < a) (h1 : 1 ≤ R) (hu : (H:ℝ) ≤ R) :
    √(R*capacity H a) ≤ R*a := by
  have hr : 0 ≤ R := zero_le_one.trans h1
  have h0 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hx : capacity H a ≤ R*(a:ℝ)^2 := by
    rw [capacity,max_le_iff]
    constructor <;> nlinarith [one_le_pow₀ h0 (n:=2)]
  rw [sqrt_le_iff]
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left hx hr]⟩

namespace Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)

include w

lemma tilt_variance {a : ℕ} (ha : 0 < a) (j : ℕ) :
    tiltTime R M H a j ^ 2 *
      (((j:ℝ)+2)^2*p.B^3*densityCost p.r*M^2/capacity H a) ≤
      p.B^3*densityCost p.r*R := by
  have hu := capacity_pos ha H
  have hr := w.level.rp
  have hm := w.lens.mp
  have hB := p.hB
  have hd := zero_le_one.trans (densityCost_ge p.r)
  rw [tiltTime,div_pow,sq_sqrt (by positivity)]
  have he : 1 ≤ ((j:ℝ)+2)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ p.B^3*densityCost p.r*R by positivity)]

lemma tilt_bias {a : ℕ} (ha : 0 < a) (j : ℕ) :
    tiltTime R M H a j * (((j:ℝ)+2)*p.B^2*M/a) ≤ p.B^2 * R := by
  have hu := capacity_pos ha H
  have hr := w.level.rp
  have hm := w.lens.mp
  have hs := tilt_mild ha (w.level.high.trans w.level.hR) w.level.hR
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs
    (show 0 ≤ M*((j:ℝ)+2)^2 by positivity)) (by positivity)) ?_
  field_simp
  nlinarith [show 0 ≤ p.B^2*R*(j:ℝ) by positivity]

end Focus

end Moments

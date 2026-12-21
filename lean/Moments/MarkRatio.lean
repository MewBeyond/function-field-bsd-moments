import Moments.TiltTime

noncomputable section
open Finset
namespace Moments

open Real

def penaltyBase (R : ℝ) (H a j : ℕ) :=
  (32:ℝ)^2 * ((j:ℝ)+2)^8/(R * capacity H a)

namespace Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)

include w

lemma ratio {a : ℕ} (ha : 0 < a) (hj : j < H) :
    (2*(p.orderAt d H j M:ℝ)/tiltTime R M H a j)/barrier (p.span d) j ≤
      32*((j:ℝ)+2)^4/√(R*capacity H a) := by
  have hu := capacity_pos ha H
  have hr := w.level.rp
  have hm := w.lens.mp
  have hd := w.lens.positive
  unfold tiltTime barrier
  have hb := (mul_le_mul_of_nonneg_left (w.order_simple hj) hm.le).trans w.lens.upper
  have hq : ((j:ℝ)+1)^2 ≤ (j+2)^2 := by gcongr; norm_num
  field_simp
  nlinarith [mul_le_mul hb hq (sq_nonneg _) (by positivity)]

lemma power_ratio {a : ℕ} (ha : 0 < a) (hj : j < H) :
    powerCost (p.orderAt d H j M) (tiltTime R M H a j) /
      (barrier (p.span d) j)^(2*p.orderAt d H j M) ≤
    penaltyBase R H a j ^ p.orderAt d H j M := by
  have hb := barrier_pos w.lens.positive j
  have ht := tilt_pos w.level.rp w.lens.mp ha H j
  have hu := capacity_pos ha H
  have hr := w.level.rp
  rw [powerCost,← div_pow,pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  apply le_trans (pow_le_pow_left₀ (by positivity) (w.ratio ha hj) 2)
  rw [div_pow,sq_sqrt (by positivity),penaltyBase,mul_pow,← pow_mul]

end Focus

end Moments

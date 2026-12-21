import Moments.LargeLevels

noncomputable section
open Finset
namespace Moments.Level

open Real
variable {p : Params} {R : ℝ} {H L : ℕ} (b : Level p R H L)

include b

lemma hp : 0 < (H:ℝ) := by linarith [b.high]
lemma lp : 0 < log (L:ℝ) := by linarith [b.margin,b.high]
lemma hR : (H:ℝ) ≤ R := by
  have he : 1 ≤ p.load := by linarith [p.load_ge,p.slope_ge]
  exact (le_mul_of_one_le_left b.hp.le he).trans b.room

lemma rp : 0 < R := b.hp.trans_le b.hR

lemma huge : 8*p.g*p.defect ≤ H := (le_max_right ..).trans b.steps

lemma many : 16*p.g ≤ R := by
  have he := mul_le_mul_of_nonneg_left p.defect_ge p.gp.le
  linarith [b.huge,b.hR,p.gp]

lemma roll_le : p.roll ≤ H := by
  have he := mul_le_mul_of_nonneg_right p.hg (show 0 ≤ p.defect by linarith [p.defect_ge])
  have ht := b.huge
  unfold Params.defect at he ht
  linarith [p.roll_ge]

lemma mass : 0 ≤ 1-p.roll/H :=
  sub_nonneg.mpr ((div_le_one b.hp).mpr b.roll_le)

lemma grid_scale {d : ℕ} (hd : 0 < d) (hr : R ≤ p.span d) :
    1024*(p.m:ℝ)*L^4 ≤ d := by
  have he := b.grid.trans (hr.trans (p.span_le hd))
  apply (mul_le_mul_iff_right₀ p.slope_pos).mp
  unfold Params.scaleCost at he
  linarith

lemma base_cost {d : ℕ} (hd : 0 < d) (hr : R ≤ p.span d) :
    (p.B + 2*p.genus)*H ≤ d := by
  apply (mul_le_mul_iff_right₀ p.slope_pos).mp
  have he := (mul_le_mul_of_nonneg_right p.load_size b.hp.le).trans
    (b.room.trans (hr.trans (p.span_le hd)))
  linarith

lemma fourth : (L:ℝ)^4 ≤ R :=
  (le_mul_of_one_le_left (by positivity) p.scale_ge).trans b.grid

lemma span_control {d : ℕ} (hd : 0 < d) (hr : R ≤ p.span d) :
    p.span d ≤ 2*p.g*d*(1+1/(H:ℝ)) := by
  have ht := b.base_cost hd hr
  have hp := b.hp
  have hu : p.B * H ≤ (d:ℝ) := by
    linarith [show (0:ℝ) ≤ p.genus*(H:ℝ) by positivity]
  unfold Params.span
  field_simp
  linarith [mul_le_mul_of_nonneg_right p.hg (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) d]

end Moments.Level

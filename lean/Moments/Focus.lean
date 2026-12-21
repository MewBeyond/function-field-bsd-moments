import Moments.LevelBounds

noncomputable section
open Finset
namespace Moments

open Real

structure Focus (p : Params) (d : ℕ) (R M : ℝ) (H L : ℕ) : Prop where
  level : Level p R H L
  active : R ≤ p.span d
  positive : 0 < d
  lens : Lens R (p.span d) p.B M H
  supported : M ≤ d

theorem focus_at {p : Params} {d : ℕ} {R : ℝ} {H L : ℕ}
    (b : Level p R H L) (hd : 0 < d) (hr : R ≤ p.span d) :
    ∃ M, Focus p d R M H L := by
  let M := p.span d*(1+1/H)/R
  have hrp := b.rp
  have hu := p.span_pos hd
  have hm : 1 ≤ M := by
    unfold M
    apply (one_le_div hrp).mpr
    exact hr.trans (le_mul_of_one_le_right hu.le (le_add_of_nonneg_right (by positivity)))
  have hl : Lens R (p.span d) p.B M H := by
    refine ⟨(div_mul_cancel₀ _ hrp.ne').symm,hm,b.high,hu,hrp,b.under,p.hB,?_,
      (le_max_left ..).trans b.steps⟩
    exact (mul_le_mul_of_nonneg_right p.load_cost b.hp.le).trans b.room
  refine ⟨M,b,hr,hd,hl,?_⟩
  apply (mul_le_mul_iff_left₀ hrp).mp
  have he := p.load_ge.trans ((le_mul_of_one_le_right p.load_pos.le b.high).trans b.room)
  linarith [hl.upper, p.span_le hd, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d)]

namespace Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)
include w

lemma initial : 1024*(p.m:ℝ)*L^4 ≤ d := w.level.grid_scale w.positive w.active

lemma lost_length :
    2*(p.genus:ℝ) + reserve p.C p.E * (d/log L) ≤
      p.roll * (d/(H:ℝ)) := by
  have hp := w.level.hp
  have hl := w.level.lp
  have hc := w.level.base_cost w.positive w.active
  have hu : 2*(p.genus:ℝ) ≤ d/(H:ℝ) := (le_div_iff₀ hp).mpr
    (by linarith [mul_nonneg p.hB hp.le])
  have hh : (d:ℝ)/log L ≤ 8 * (d/(H:ℝ)) := by
    field_simp
    nlinarith [w.level.margin]
  have he : 0 ≤ reserve p.C p.E := by unfold reserve; linarith [allowance_ge p.cp.le p.E]
  unfold Params.roll
  linarith [mul_le_mul_of_nonneg_left hh he]

end Focus

end Moments

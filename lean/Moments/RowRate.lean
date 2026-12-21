import Moments.RowLog
import Moments.CellMoment

noncomputable section
open Finset
namespace Moments

open Real

def toll (H a : ℕ) := (H/capacity H a)^2

variable {H a j : ℕ} {R : ℝ}

lemma toll_nonneg (H a : ℕ) : 0 ≤ toll H a := sq_nonneg _

lemma penalty_split (ha : 0 < a) (hp : 0 < (H:ℝ)) (j : ℕ) (R : ℝ) :
    penaltyBase R H a j = rowBase R H j * (H/capacity H a) := by
  have hd := capacity_pos ha H
  unfold penaltyBase rowBase
  by_cases hr : R = 0
  · simp [hr]
  field_simp

namespace Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)

include w

lemma log_cost (hj : j < H) :
    (p.orderAt d H j M:ℝ)*(2*log 32+8*log ((j:ℝ)+2)) ≤
      R/(4*p.g)*(4*log 32+(j:ℝ)+16*log 16) := by
  have hh := w.level.hp
  have hr := w.level.rp
  have hg := p.gp
  have hu := (w.order_upper j).trans
    (mul_le_mul_of_nonneg_left (speed_le hj) (by positivity))
  have hn : 0 ≤ 2*log 32+8*log ((j:ℝ)+2) := by
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 32),
      log_nonneg (show (1:ℝ) ≤ j+2 by linarith [Nat.cast_nonneg (α:=ℝ) j])]
  refine (mul_le_mul_of_nonneg_right hu hn).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [lane_log j]) (by positivity)

theorem row_rate (hj : j < H) :
    rowBase R H j ^ p.orderAt d H j M ≤
      exp (p.rowFee*R - R/(4*p.g)*rateLog R) := by
  have hr := w.level.rp
  have hh := w.level.hp
  have hg := p.gp
  have hb : 0 < rowBase R H j := by unfold rowBase; positivity
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,w.level.row_identity]
  have hx := mul_le_mul_of_nonneg_left w.level.logs.2.2 (show 0 ≤ R/(4*p.g) by positivity)
  have h1 := w.log_cost hj
  have h2 := w.log_saving hj
  unfold Params.rowFee
  simp only [div_eq_mul_inv] at h1 h2 hx ⊢
  linarith

theorem penalty_rate (ha : 0 < a) (hj : j < H) :
    penaltyBase R H a j ^ p.orderAt d H j M ≤
      exp (p.rowFee*R - R/(4*p.g)*rateLog R) * toll H a := by
  rw [penalty_split ha w.level.hp, mul_pow]
  apply mul_le_mul (w.row_rate hj) _ (by unfold capacity; positivity) (exp_pos _).le
  apply pow_le_pow_of_le_one (div_nonneg (by positivity) (capacity_pos ha _).le) _ (w.order_two hj)
  exact (div_le_one (capacity_pos ha _)).mpr (le_max_right ..)

end Focus

end Moments

import Moments.OrderBounds

noncomputable section
open Finset
namespace Moments

open Real

def rowBase (R : ℝ) (H j : ℕ) :=
  (32:ℝ)^2 * ((j:ℝ)+2)^8/(R*(H:ℝ))

def rateLog (R : ℝ) := log R + log (log R)

def Params.rowFee (p : Params) :=
  3*p.defect + (4*log 32+16*log 16+log 2)/(4*p.g)

lemma lane_log (j : ℕ) :
    16 * log ((j:ℝ)+2) ≤ j + 16*log 16 := by
  have he := log_le_sub_one_of_pos (by positivity : 0 < ((j:ℝ)+2)/16)
  rw [log_div (by positivity) (by norm_num)] at he
  linarith

namespace Level

variable {p : Params} {R : ℝ} {H L : ℕ} (b : Level p R H L)
include b

lemma logs :
    (H:ℝ) ≤ log R + log H ∧ log R + log H ≤ 3*H ∧
    rateLog R ≤ log R + log H + log 2 := by
  have hp := b.hp
  have hu := b.over
  have hr := b.under
  have h0 := b.high
  have hl := log_nonneg h0
  refine ⟨by linarith, by linarith [log_le_sub_one_of_pos hp],?_⟩
  have he := log_le_log (show 0 < log R by linarith) (show log R ≤ (H:ℝ)*2 by linarith)
  rw [log_mul hp.ne' (by norm_num)] at he
  unfold rateLog
  linarith

lemma row_identity (j : ℕ) :
    log (rowBase R H j) =
      2*log 32+8*log ((j:ℝ)+2) - (log R + log H) := by
  have hr := b.rp
  have hh := b.hp
  rw [rowBase, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul hr.ne' hh.ne',log_pow,log_pow]
  norm_num

end Level

namespace Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)

include w

lemma log_saving (hj : j < H) :
    R/(4*p.g) * (log R + log H + j) - 3*p.defect*R ≤
      (p.orderAt d H j M:ℝ)*(log R + log H) := by
  have hg := p.gp
  have hr := w.level.rp
  have hh := w.level.hp
  obtain ⟨hl,hu,_⟩ := w.level.logs
  have h₁ := mul_le_mul_of_nonneg_right (w.order_lower hj) (hh.le.trans hl)
  have he : (j:ℝ)/H*(log R + log H) ≥ j := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (show 0 ≤ (j:ℝ)/H by positivity))
    rw [div_mul_cancel₀ _ hh.ne']
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ R/(4*p.g) by positivity)
  have ht : 0 ≤ p.defect := by linarith [p.defect_ge]
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ p.defect*(R/H) by positivity)
  rw [show p.defect*(R/H)*(3*H) = 3*p.defect*R by field_simp] at h₃
  unfold speed at h₁
  linarith

end Focus

end Moments

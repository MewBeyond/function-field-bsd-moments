import Moments.GridBudget
import Moments.FailControl

noncomputable section
open Finset
namespace Moments

open Real

def extra (A : ℝ) (L x : ℕ) := ⌊A*(x:ℝ)^4/log L⌋₊

lemma fourth_dom {x : ℝ} (h : 1 ≤ x) : x ≤ x^4 := le_self_pow₀ h (by decide)

variable {A B C : ℝ} {m d L J i : ℕ} (h : Grid m d L J)
variable (hA : 2 ≤ A)

include h hA

lemma Grid.extra_bounds (i : ℕ) :
    0 < extra A L (width L J i) ∧
    (extra A L (width L J i):ℝ) ≤ A*(width L J i:ℝ)^4/log L ∧
    A*(width L J i:ℝ)^4/2 ≤ (extra A L (width L J i):ℝ)*log L := by
  let x := width L J i
  have hl : 0 < log (L:ℝ) := by linarith [h.grow]
  have hL : 0 < (L:ℝ) := by linarith [h.large]
  have hx : 1 ≤ (x:ℝ) := by unfold x; linarith [h.min_width i]
  have he : log L ≤ (x:ℝ)^4 :=
    (log_le_sub_one_of_pos hL).trans (by
      linarith [show (L:ℝ) ≤ x by exact_mod_cast width_ge L J i,fourth_dom hx])
  have h2 : 2 ≤ A*(x:ℝ)^4/log L := by
    rw [le_div_iff₀ hl]
    nlinarith
  have hb := Nat.lt_floor_add_one (A*(x:ℝ)^4/log L)
  have hp : (0:ℝ) < extra A L x := by unfold extra; linarith
  refine ⟨by exact_mod_cast hp,Nat.floor_le (by linarith),?_⟩
  rw [← div_le_iff₀ hl,div_right_comm]
  change A*(x:ℝ)^4/log L/2 ≤ (extra A L x:ℝ)
  unfold extra
  linarith

lemma Grid.extra_cost (hi : i ≤ J) :
    2*(extra A L (width L J i):ℝ)*cut m i ≤ A*((d:ℝ)/log L) := by
  have hu := (h.extra_bounds hA i).2.1
  have hl : 0 < log (L:ℝ) := by linarith [h.grow]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg (cut m i))) ?_
  have he := h.small hi
  have h2 : 2*(width L J i:ℝ)^4*cut m i ≤ d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  field_simp
  nlinarith

lemma Grid.penalty (hf : failTax C B * A ≤ L) (i : ℕ) :
    (failTax C B * (extra A L (width L J i):ℝ)/(width L J i:ℝ)^6)^
      (extra A L (width L J i)) ≤ exp (-(A*(width L J i:ℝ)^4/2)) := by
  let x := width L J i
  let p := extra A L x
  have hL : 0 < (L:ℝ) := by linarith [h.large]
  have hx : (L:ℝ) ≤ x := by exact_mod_cast width_ge L J i
  have h0 := hL.trans_le hx
  have ht := failTax_pos C B
  have hu : (p:ℝ) ≤ A*(x:ℝ)^4 := (h.extra_bounds hA i).2.1.trans
    (div_le_self (mul_nonneg (by linarith) (by positivity)) h.grow)
  have hb : failTax C B * p/(x:ℝ)^6 ≤ (x:ℝ)⁻¹ := by
    have hr := mul_le_mul_of_nonneg_right (hf.trans hx) (pow_nonneg h0.le 4)
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ failTax C B*(A*(x:ℝ)^4) := by gcongr
      _ ≤ x*(x:ℝ)^4 := by linarith
      _ = _ := by field_simp
  refine le_trans (pow_le_pow_left₀ (by positivity) hb p) ?_
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_exp]
  have he := mul_le_mul_of_nonneg_left (log_le_log hL hx) (Nat.cast_nonneg (α:=ℝ) p)
  have hh : A*(x:ℝ)^4/2 ≤ (p:ℝ)*log L := (h.extra_bounds hA i).2.2
  change (p:ℝ)* -log x ≤ -(A*(x:ℝ)^4/2)
  linarith

end Moments

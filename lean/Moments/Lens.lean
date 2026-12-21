import Moments.MarkerSize

noncomputable section
open Finset
namespace Moments

open Real

/-- Conditions for the deterministic implication from a high rank to a large cell. -/
structure Lens (R D C M : ℝ) (H : ℕ) : Prop where
  peak : D*(1+1/H) = M*R
  start : 1 ≤ M
  height : 1 ≤ (H:ℝ)
  positive : 0 < D
  level : 0 < R
  range : (H:ℝ) ≤ log R
  nonneg : 0 ≤ C
  cost : 8*(Sites.eulerCost C+C^2)*H ≤ R
  cellSize : 128*C^2 ≤ H

def excess (R D M : ℝ) (a : ℕ) := (Fejer.order M a:ℝ)*a*R/D-1

namespace Lens

variable {R D C M : ℝ} {H a : ℕ} (h : Lens R D C M H)

include h

lemma hp : (0:ℝ) < H := zero_lt_one.trans_le h.height
lemma mp : 0 < M := zero_lt_one.trans_le h.start
lemma upper : M*R ≤ 2*D := by
  have he : 1/(H:ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one h.height
    |>.trans_eq (one_div_one)
  rw [← h.peak]
  nlinarith [h.positive]

lemma boost_ge (ha : 0 < a) : 1/(H:ℝ) ≤ excess R D M a := by
  have he := mul_le_mul_of_nonneg_right (Fejer.scale_ge ha M) h.level.le
  rw [excess,le_sub_iff_add_le,le_div_iff₀ h.positive]
  linarith [h.peak]

lemma excess_pos (ha : 0 < a) : 0 < excess R D M a :=
  (one_div_pos.mpr h.hp).trans_le (h.boost_ge ha)

lemma spare : Sites.eulerCost C+C^2*M ≤ D/(4*H) := by
  have hm := h.start
  have hp := h.hp
  have he := mul_le_mul_of_nonneg_right h.cost h.mp.le
  rw [le_div_iff₀ (by positivity)]
  have hu : 0 ≤ Sites.eulerCost C := by
    unfold Sites.eulerCost
    nlinarith [h.nonneg]
  linarith [h.upper,mul_nonneg (mul_nonneg hu hp.le) (sub_nonneg.mpr hm)]

lemma short_absorb : 8*C^2*H ≤ exp ((H:ℝ)/2) := by
  have hx : (0:ℝ) < H := h.hp
  have he : (H:ℝ)/4 ≤ exp ((H:ℝ)/4) := by linarith [add_one_le_exp ((H:ℝ)/4)]
  rw [show (H:ℝ)/2 = H/4+H/4 by ring,exp_add]
  nlinarith [mul_le_mul_of_nonneg_right h.cellSize hx.le,
    pow_le_pow_left₀ (by positivity) he 2]

end Lens

end Moments

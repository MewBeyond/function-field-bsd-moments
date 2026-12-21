import Moments.CellCounts

noncomputable section
open Finset
namespace Moments

variable {R D C M : ℝ} {H a j n : ℕ}

def scaled (R D M : ℝ) (H a j n : ℕ) :=
  if lane H M n = j then Fejer.mask M a n / excess R D M a else 0

lemma scaled_zero (hn : 0 < n) (he : n ∉ cells H M a j) :
    scaled R D M H a j n = 0 := by
  unfold scaled Fejer.mask
  split_ifs with h1 h2
  · exact (he (in_cell.mpr ⟨hn,h2.1,h2.2,h1⟩)).elim
  all_goals simp

namespace Lens

variable (h : Lens R D C M H)

include h

lemma stretch (ha : 0 < a) :
    (a:ℝ)*Fejer.order M a - M ≤ excess R D M a * M := by
  let Q := (a:ℝ)*Fejer.order M a
  have he : excess R D M a * D = Q*R-D := by
    unfold Q excess
    rw [sub_mul,div_mul_cancel₀ _ h.positive.ne']
    ring
  have ht : D ≤ M*R := by
    rw [← h.peak]
    exact le_mul_of_one_le_right h.positive.le (le_add_of_nonneg_right (by positivity))
  apply (mul_le_mul_iff_left₀ h.level).mp
  change (Q-M)*R ≤ _
  have hu := mul_le_mul_of_nonneg_left ht (h.excess_pos ha).le
  linarith

lemma normalized (ha : 0 < a) (hn : (n:ℝ) < M) :
    1-(n:ℝ)/(a*Fejer.order M a) ≤ 1-(n:ℝ)/M + excess R D M a := by
  let Q := (a:ℝ)*Fejer.order M a
  have hq : M ≤ Q := Fejer.scale_ge ha M
  have hm := h.mp
  have h0 := hm.trans_le hq
  have ht : Q - M ≤ excess R D M a * Q :=
    (h.stretch ha).trans (mul_le_mul_of_nonneg_left hq (h.excess_pos ha).le)
  change 1-(n:ℝ)/Q ≤ _
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hm.le,
    mul_le_mul_of_nonneg_right hn.le (sub_nonneg.mpr hq)]

theorem slope_bound (ha : 0 < a) (hcell : n ∈ cells H M a j) :
    |scaled R D M H a j n| ≤ j+2 := by
  obtain ⟨_,hd,hn,hj⟩ := in_cell.mp hcell
  have he := h.excess_pos ha
  have hm := h.mp
  have hu := h.normalized ha hn
  have hl := (lane_edges hcell).2
  have hp := h.hp
  rw [scaled,if_pos hj,Fejer.mask,if_pos ⟨hd,hn⟩,abs_div,abs_of_pos he,
    div_le_iff₀ he,abs_of_nonneg (sub_nonneg.mpr
      ((div_le_one (hm.trans_le (Fejer.scale_ge ha M))).mpr (hn.le.trans (Fejer.scale_ge ha M))))]
  have h1 : 1-(n:ℝ)/M ≤ (j+1)*(1/(H:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀' hp]
    exact hl.le
  linarith [mul_le_mul_of_nonneg_left (h.boost_ge ha) (show 0 ≤ (j:ℝ)+1 by positivity)]

lemma split (M' : ℕ) (hn : 0 < M') :
    ∑ j ∈ Finset.range H, scaled R D M H a j M' = Fejer.mask M a M' / excess R D M a := by
  by_cases h1 : (M':ℝ) < M
  · unfold scaled
    rw [sum_ite_eq,if_pos (mem_range.mpr (lane_lt h.hp hn h1))]
  · simp [scaled,Fejer.mask,h1]

end Lens

end Moments

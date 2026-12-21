import Moments.Signed

noncomputable section
open Finset
namespace Moments

open Real

structure Run {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    (s : Sites V) (X : Ω → V → ℝ) (Y : Γ → V → ℝ) (c : ℕ → Coeff V) (W : Γ → ℝ)
    (C E D U : ℝ) (m d L J : ℕ) : Prop where
  cmp : Comparison s D U Y X
  source : Input s C E m d Y W c
  grid : Grid m d L J
  size : threshold m C E s.r ≤ L

structure Budget {V : Type} (s : Sites V) (z : V → ℝ) (P t D C E : ℝ) (k d L : ℕ) : Prop where
  signal : Supported s z P
  height : 0 ≤ P
  positive : 0 < t
  space : 2*k*P ≤ D - reserve C E*((d:ℝ)/log L)

namespace Run

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L J i j : ℕ} (h : Run s X Y c W C E D U m d L J)

include h

lemma nonneg : 0 ≤ C := zero_le_one.trans h.source.large

lemma cut_info (hi : i ≤ J) : AtCut s C E d (cut m i) Y W (c (cut m i)) := by
  apply h.source.cuts _ (cut_pos h.source.base _) (dvd_mul_left m _) (h.grid.length hi)
  have he := (threshold_parts h.nonneg h.size).2.1
  have hx := h.grid.min_width i
  have hh := fourth_dom (show 1 ≤ (width L J i:ℝ) by linarith)
  refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (h.grid.small hi)
  linarith [show (L:ℝ) ≤ width L J i by exact_mod_cast width_ge L J i]

lemma initial_pass (a : Γ) (hj : j ≤ J) :
    (c (cut m j)).Passes s m L J 0 (Y a) := by
  apply (Coeff.initial (h.cut_info hj).bounds h.nonneg h.source.count m (h.cmp.bounded a)).trans
  have hx := h.grid.min_width 0
  exact (threshold_parts h.nonneg h.size).2.2.1.trans
    ((show (L:ℝ) ≤ width L J 0 by exact_mod_cast width_ge L J 0).trans (cube_dom (by linarith)))

lemma exponent_bound (hj : j ≤ J) :
    anchor (c (cut m j)) C d (cut m j) + account s (c (cut m j)) C m (cut m j) ≤
      E*log d + cushion m C + (C + |E|)*(d/(cut m j)) :=
  Coeff.signed h.source.count h.nonneg (cut_pos h.source.base _)
    (h.grid.length hj) (h.cut_info hj).cost

lemma final_exp :
    anchor (c (cut m J)) C d (cut m J) + account s (c (cut m J)) C m (cut m J) ≤
      E*log d + cushion m C + coefficient C E * L^4 := by
  refine h.exponent_bound le_rfl |>.trans ?_
  have he := h.grid.ratio (le_refl J)
  rw [width_end] at he
  unfold coefficient
  linarith [mul_le_mul_of_nonneg_left he (add_nonneg h.nonneg (abs_nonneg E))]

lemma fail_exp_bound (hi : i+1 ≤ J) :
    anchor (c (cut m i)) C d (cut m i) + account s (c (cut m i)) C m (cut m i) -
      allowance C E * (width L J (i+1):ℝ)^4/2 ≤
      E*log d + cushion m C - 2*(width L J (i+1):ℝ)^4 := by
  unfold allowance
  linarith [h.exponent_bound (Nat.le_of_succ_le hi),
    mul_le_mul_of_nonneg_left (h.grid.rollback hi) (add_nonneg h.nonneg (abs_nonneg E))]

end Run

end Moments

import Moments.Rollback

noncomputable section
open Finset
namespace Moments.Run

open Real

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L J i j : ℕ} (h : Run s X Y c W C E D U m d L J)
variable [Nonempty Ω] {P t : ℝ} {k : ℕ} {z : V → ℝ} (b : Budget s z P t D C E k d L)

include h

lemma prefix_ok (hi : i ≤ J) :
    Control s X C (s.below (cut m i)) ((c (cut m i)).prefixPoly s m L J i)
      ((d:ℝ)/log L) (account s (c (cut m i)) C m (cut m i)) :=
  Coeff.prefix_control h.cmp.prod h.grid h.nonneg h.source.count (h.cut_info hi).bounds hi

lemma failed_ok {l : ℕ} (hi : i+1 ≤ J) (hl : l ≤ J) :
    Control s X C (s.below (cut m (i+1))) (failedPoly s c C E m L J i l)
      (reserve C E * ((d:ℝ)/log L))
      (account s (c (cut m i)) C m (cut m i) -
        allowance C E * (width L J (i+1):ℝ)^4/2) := by
  have ha := allowance_ge h.nonneg E
  have hx : 0 < (width L J (i+1):ℝ) := by linarith [h.grid.min_width (i+1)]
  have he := fail_control h.cmp.prod h.nonneg (h.cut_info hl).bounds
    (s.block_mass m h.source.count h.nonneg (i+1)) (s.slice_deg m (i+1))
    (h.grid.extra_bounds ha (i+1)).1 hx
    (h.grid.penalty ha (threshold_parts h.nonneg h.size).2.2.2 (i+1))
  have ht := (h.prefix_ok (Nat.le_of_succ_le hi)).join he h.cmp.prod (s.separate m i)
  rw [s.combine] at ht
  exact ht.monotone (by unfold reserve; linarith [h.grid.extra_cost ha hi]) (by linarith)

include b

omit [Nonempty Ω] in
lemma pay_charge :
    (d:ℝ)/log L + 2*k*P ≤ D := by
  have hp := h.grid.grow
  have hn : 0 ≤ (d:ℝ)/log L := div_nonneg (by positivity) (by linarith)
  have he := b.space
  unfold reserve at he
  linarith [mul_le_mul_of_nonneg_right (allowance_ge h.nonneg E) hn]

theorem value {f : (V → ℝ) → ℝ} {a B Q H : ℝ} {S : Finset V}
    (hf : Control s X C S f Q B) (hq : Q + 2*k*P ≤ D)
    (he : a+B ≤ H) :
    av (fun x => (exp a * f (Y x)) * dot univ z (Y x)^(2*k)) ≤
      markedCost U k t * exp (H + boost s C z t) := by
  simp only [mul_assoc (exp a)]
  rw [av.mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (hf.marked h.nonneg h.cmp b.signal b.height b.positive hq) (exp_pos _).le) ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (markedCost_nn h.cmp.nonneg ..)

end Moments.Run

import Moments.CellNorm

noncomputable section
open Finset
namespace Moments

lemma telescope_two (n : ℕ) :
    ∑ j ∈ range n, 1/((j:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply le_trans (add_le_add_right ih _)
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma two_sum (n : ℕ) : ∑ j ∈ range n, 1/((j:ℝ)+1)^2 < 2 :=
  (telescope_two n).trans_lt (sub_lt_self _ (by positivity))

def barrier (D : ℝ) (j : ℕ) := D / (8*((j:ℝ)+1)^2)

lemma barrier_pos {D : ℝ} (h : 0 < D) (j : ℕ) : 0 < barrier D j := by
  unfold barrier; positivity

lemma detect_cell {D : ℝ} {H : ℕ} (h : 0 < D) (f : ℕ → ℝ)
    (hf : D/4 ≤ |∑ j ∈ range H, f j|) :
    ∃ j ∈ range H, barrier D j ≤ |f j| := by
  by_contra! he
  have hh := (hf.trans (abs_sum_le_sum_abs ..)).trans (sum_le_sum fun j hj => (he j hj).le)
  unfold barrier at hh
  simp_rw [show ∀ j : ℕ, D/(8*((j:ℝ)+1)^2) = D/8 * (1/((j:ℝ)+1)^2) by intro j; field_simp] at hh
  rw [← mul_sum] at hh
  linarith [mul_lt_mul_of_pos_left (two_sum H) h]

open Real

namespace Lens

variable {R D C M : ℝ} {H a : ℕ} (h : Lens R D C M H)
variable {V : Type} [Fintype V] {s : Sites V} {d : ℕ} {X : V → ℝ} {u : Spectrum}
    {f : V → Spectrum}

include h

theorem detect (ha : 0 < a)
    (hc : s.Count C) (he : s.Euler f X u C d) (hx : ∀ v, |X v| ≤ 1)
    (hd : M ≤ d) (hs : (u.size:ℝ) ≤ D) (hr : a*R ≤ u.rank a) :
    (H:ℝ) ≤ 2*|log s.r| * M ∧
      ∃ j ∈ Finset.range H, barrier D j ≤ |dot univ (s.signal f R D M H a j) X| := by
  have ht := h.trigger ha hc he hx hd hs hr
  have hu := s.marker_size f hc h.nonneg he.1 hx ha h.mp
  refine ⟨h.min_length (ht.trans hu) ha,detect_cell h.positive _ ?_⟩
  rw [s.signal_sum f h,abs_div,abs_of_pos (h.excess_pos ha),le_div_iff₀ (h.excess_pos ha)]
  linarith

end Lens

end Moments

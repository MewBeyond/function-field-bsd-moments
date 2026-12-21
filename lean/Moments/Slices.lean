import Moments.GridBudget
import Moments.SiteBounds

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} [Fintype V] (s : Sites V) (m : ℕ)

def slice : ℕ → Finset V
  | 0 => s.below m
  | i+1 => (s.below (cut m (i+1))).filter (fun v => cut m i < s.deg v)

lemma slice_deg (i : ℕ) (v : V) (hv : v ∈ s.slice m i) : s.deg v ≤ cut m i := by
  cases i with
  | zero => simpa [slice] using hv
  | succ i => exact s.in_below.mp (mem_filter.mp hv).1

lemma separate (i : ℕ) : Disjoint (s.below (cut m i)) (s.slice m (i+1)) := by
  apply disjoint_left.mpr
  intro v hv hh
  exact (not_lt_of_ge (s.in_below.mp hv)) (mem_filter.mp hh).2

lemma combine [DecidableEq V] (i : ℕ) :
    s.below (cut m i) ∪ s.slice m (i+1) = s.below (cut m (i+1)) := by
  ext v
  simp only [mem_union,in_below,slice,mem_filter]
  have he : cut m i ≤ cut m (i+1) := cut_mono m (Nat.le_succ i)
  omega

lemma partition {F : Type} [AddCommMonoid F] (i : ℕ) (f : V → F) :
    ∑ j ∈ range (i+1), ∑ v ∈ s.slice m j, f v = ∑ v ∈ s.below (cut m i), f v := by
  classical
  induction i with
  | zero => simp [slice]
  | succ i ih => rw [sum_range_succ,ih,← sum_union (s.separate m i),s.combine]

def mass (C : ℝ) (m : ℕ) := (m+16)*C

lemma mass_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ mass C m := by unfold mass; positivity

lemma block_mass {C : ℝ} (hc : s.Count C) (hC : 0 ≤ C) (i : ℕ) :
    ∑ v ∈ s.slice m i, s.w v^2 ≤ mass C m := by
  unfold mass
  cases i with
  | zero =>
    rw [slice]
    exact (s.low_sum hc m).trans (by linarith)
  | succ i =>
    rw [slice,cut_step]
    refine (s.block_sum hc hC (cut m i) (16*cut m i) le_rfl).trans ?_
    nlinarith

end Moments.Sites

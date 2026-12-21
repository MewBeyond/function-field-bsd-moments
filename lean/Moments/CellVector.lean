import Moments.CellWeight

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} (s : Sites V) (f : V → Spectrum)
    {C M R D : ℝ} {a H j n : ℕ}

def signal (R D M : ℝ) (H a j : ℕ) (v : V) :=
  scaled R D M H a j (s.deg v)*s.linearTerm f v

lemma vanish (v : V) (h : s.deg v ∉ cells H M a j) : s.signal f R D M H a j v = 0 := by
  rw [signal,scaled_zero (s.pos v) h,zero_mul]

lemma supported (h : Lens R D C M H) (a j : ℕ) :
    Supported s (s.signal f R D M H a j) (M/speed H j) := by
  exact fun v hv => s.vanish f v fun he => not_lt_of_ge (lane_cut he h.hp) hv

lemma site_bound (h : Lens R D C M H) (ha : 0 < a)
    (hf : ∀ v, ((f v).size:ℝ) ≤ C) (v : V) (hv : s.deg v ∈ cells H M a j) :
    |s.signal f R D M H a j v| ≤ (j+2)*(s.deg v*s.w v*C) := by
  rw [signal,abs_mul]
  exact mul_le_mul (h.slope_bound ha hv) (s.linear_abs f hf v) (abs_nonneg _) (by positivity)

variable [Fintype V]

lemma collect (t : Finset ℕ) (F : V → ℝ) (hu : ∀ v, s.deg v ∉ t → F v = 0) :
    ∑ v, F v = ∑ n ∈ t, ∑ v ∈ s.layer n, F v := by
  simp only [layer,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hu v h

theorem signal_sum (h : Lens R D C M H) (a : ℕ) (X : V → ℝ) :
    ∑ j ∈ range H, dot univ (s.signal f R D M H a j) X =
      dot univ (s.marker f M a) X / excess R D M a := by
  unfold dot
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro v _
  unfold signal marker
  rw [← sum_mul,← sum_mul,h.split _ (s.pos v)]
  ring

end Moments.Sites

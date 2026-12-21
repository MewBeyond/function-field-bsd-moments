import Moments.Trigger

noncomputable section
open Finset
namespace Moments

def lane (H : ℕ) (M : ℝ) (n : ℕ) := ⌊(H:ℝ)*(1-(n:ℝ)/M)⌋₊

def cells (H : ℕ) (M : ℝ) (a j : ℕ) :=
  (Icc 1 ⌊M⌋₊).filter (fun n => a ∣ n ∧ (n:ℝ) < M ∧ lane H M n = j)

def speed (H j : ℕ) := 1 + (j:ℝ)/H

def capacity (H a : ℕ) := max (a:ℝ) H

variable {M : ℝ} {H a j n : ℕ}

lemma speed_ge (H j : ℕ) : 1 ≤ speed H j := le_add_of_nonneg_right (by positivity)

lemma speed_pos (H j : ℕ) : 0 < speed H j := zero_lt_one.trans_le (speed_ge ..)

lemma speed_le (hj : j < H) : speed H j ≤ 2 := by
  have hH : 0 < H := by omega
  have he : (j:ℝ)/H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj.le)
  unfold speed; linarith

lemma capacity_pos (ha : 0 < a) (H : ℕ) : 0 < capacity H a :=
  lt_of_lt_of_le (by exact_mod_cast ha : (0:ℝ) < a) (le_max_left ..)

lemma in_cell {H a j n : ℕ} {M : ℝ} :
    n ∈ cells H M a j ↔ 0 < n ∧ a ∣ n ∧ (n:ℝ) < M ∧ lane H M n = j := by
  rw [cells,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.le_floor h.2.2.1.le⟩,h.2⟩⟩

lemma lane_edges (h : n ∈ cells H M a j) :
    (j:ℝ) ≤ H*(1-(n:ℝ)/M) ∧ H*(1-(n:ℝ)/M) < j+1 := by
  have hn := (in_cell.mp h).2.2.1
  have hm : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg _) hn
  rw [← (in_cell.mp h).2.2.2,lane]
  exact ⟨Nat.floor_le (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one hm).mpr hn.le))),Nat.lt_floor_add_one _⟩

lemma lane_lt (hH : 0 < (H:ℝ)) (hn : 0 < n) (hm : (n:ℝ) < M) :
    lane H M n < H := by
  have h0 : 0 < M := lt_trans (by positivity) hm
  have h1 := (div_lt_one h0).mpr hm
  rw [lane,Nat.floor_lt (mul_nonneg hH.le (sub_nonneg.mpr h1.le))]
  nlinarith [show 0 < (n:ℝ)/M by positivity]

lemma lane_cut (h : n ∈ cells H M a j) (hH : 0 < (H:ℝ)) :
    (n:ℝ) ≤ M/speed H j := by
  have he := (lane_edges h).1
  have hm := (in_cell.mp h).2.2.1
  have hp : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  have hu := (div_le_iff₀' hH).mpr he
  have ht := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)
  rw [le_div_iff₀ (speed_pos ..),speed]
  have hv : (n:ℝ)*(1+(1-n/M)) ≤ M := by
    field_simp
    nlinarith [sq_nonneg (M-n)]
  linarith

end Moments

import Moments.Cells

noncomputable section
open Finset
namespace Moments

variable {M : ℝ} {H a j n n₀ : ℕ}

lemma quot_cast (hd : a ∣ n) : (a:ℝ) * ((n/a:ℕ):ℝ) = n := by
  exact_mod_cast Nat.mul_div_cancel' hd

lemma cell_inj : Set.InjOn (fun n => n/a) (cells H M a j : Set ℕ) := by
  intro n hn b hb he
  have hh : a * (n/a) = a * (b/a) := congrArg (a*·) he
  rw [Nat.mul_div_cancel' (in_cell.mp hn).2.1,Nat.mul_div_cancel' (in_cell.mp hb).2.1] at hh
  exact hh

lemma cell_total (ha : 0 < a) (hm : 0 < M) :
    ((cells H M a j).card:ℝ) ≤ M/a := by
  have he : (cells H M a j).card ≤ (Icc 1 ⌊M/a⌋₊).card := by
    apply card_le_card_of_injOn _ _ cell_inj
    intro n hn
    obtain ⟨hp,hd,ht,_⟩ := in_cell.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) ha,
      Nat.le_floor ((le_div_iff₀' (by positivity)).mpr ((quot_cast hd).trans_le ht.le))⟩
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact le_trans (by exact_mod_cast he) (Nat.floor_le (by positivity))

lemma cell_gap (ha : 0 < a) (hH : 0 < (H:ℝ)) (h : n ∈ cells H M a j)
    (h₀ : n₀ ∈ cells H M a j) :
    ((n/a:ℕ):ℝ) ≤ (n₀/a:ℕ) + M/(a*H) := by
  have hn := in_cell.mp h
  have hm : 0 < M := (Nat.cast_nonneg n).trans_lt hn.2.2.1
  have he : (↑n:ℝ)*H ≤ (n₀:ℝ)*H+M := by
    have hu := (lane_edges h).1
    have ht := (lane_edges h₀).2
    field_simp at hu ht
    linarith
  rw [← quot_cast hn.2.1,← quot_cast (in_cell.mp h₀).2.1] at he
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

lemma cell_short (ha : 0 < a) (hH : 0 < (H:ℝ)) (hm : 0 < M) :
    ((cells H M a j).card:ℝ) ≤ 1 + M/(a*H) := by
  by_cases hn : (cells H M a j).Nonempty
  · let b := (cells H M a j).min' hn
    have hb : b ∈ cells H M a j := min'_mem _ _
    have he : (cells H M a j).card ≤
        (Icc (b/a) (b/a+⌊M/(a*H)⌋₊)).card := by
      apply card_le_card_of_injOn _ _ cell_inj
      intro n nh
      have ht : b ≤ n := min'_le _ _ nh
      rw [mem_coe,mem_Icc]
      refine ⟨Nat.div_le_div_right ht,?_⟩
      have hu := cell_gap ha hH nh hb
      have hd : n/a - b/a ≤ ⌊M/(a*H)⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub (Nat.div_le_div_right ht)]
        linarith
      change n/a ≤ _
      omega
    rw [Nat.card_Icc] at he
    have hx : (cells H M a j).card ≤ 1 + ⌊M/(a*H)⌋₊ := by omega
    exact (show ((cells H M a j).card:ℝ) ≤ 1 + (⌊M/(a*H)⌋₊:ℝ) by exact_mod_cast hx).trans
      (by gcongr; exact Nat.floor_le (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

open Real

def densityCost (r : ℝ) := 1 + 2*|log r|

lemma densityCost_ge (r : ℝ) : 1 ≤ densityCost r :=
  le_add_of_nonneg_right (by positivity)

theorem cell_capacity {r : ℝ} (ha : 0 < a) (hH : 0 < (H:ℝ)) (hm : 0 < M)
    (hh : (H:ℝ) ≤ 2*|log r| * M) :
    ((cells H M a j).card:ℝ) ≤ densityCost r*M/capacity H a := by
  unfold capacity
  rcases le_total (H:ℝ) (a:ℝ) with h|h
  · rw [max_eq_left h]
    apply (cell_total ha hm).trans
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hm.le
      (densityCost_ge r)) (by positivity)
  · rw [max_eq_right h]
    apply (cell_short ha hH hm).trans
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have he : M/(a*H) ≤ M/H := by
      apply div_le_div_of_nonneg_left hm.le hH
      exact le_mul_of_one_le_left hH.le h1
    rw [densityCost]
    apply le_trans (add_le_add_left he 1)
    field_simp
    linarith

end Moments

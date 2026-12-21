import Moments.Sites

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} [Fintype V] (s : Sites V) {C : ℝ}

lemma cubic (hc : s.Count C) (hC : 0 ≤ C) (M : ℕ) :
    ∑ v ∈ s.below M, (s.deg v : ℝ) * s.w v ^ 3 ≤ 4*C := by
  rw [s.by_degree]
  calc
    _ ≤ ∑ n ∈ Icc 1 M, s.r^n * C := by
      apply sum_le_sum
      intro n _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc n) (pow_nonneg s.rp.le _))
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro v hv
      rw [s.in_layer.mp hv, s.degree_le (s.in_layer.mp hv)]
      exact le_of_eq (by ring)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (geom_icc s.rp.le s.small M) hC

lemma fourth (hc : s.Count C) (hC : 0 ≤ C) : ∑ v, (s.w v ^ 2)^2 ≤ 4*C := by
  let M := univ.sup s.deg
  have h : s.below M = univ := by
    ext v
    simp only [in_below, mem_univ, iff_true]
    exact le_sup (f:=s.deg) (mem_univ v)
  have he := s.cubic hc hC M
  rw [h] at he
  refine le_trans (sum_le_sum ?_) he
  intro v _
  have h1 : (1:ℝ) ≤ s.deg v := by exact_mod_cast s.pos v
  have hw := s.wp v
  rw [← pow_mul, show 2*2 = 3+1 by rfl, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right ((s.w1 v).trans h1) (by positivity)

lemma block_sum (hc : s.Count C) (hC : 0 ≤ C) (a b : ℕ) (hb : b ≤ 16*a) :
    ∑ v ∈ (s.below b).filter (fun v => a < s.deg v), s.w v^2 ≤ 16*C := by
  rw [sum_filter, s.by_degree]
  calc
    _ ≤ ∑ _ ∈ Icc 1 b, C/((a:ℝ)+1) := by
      apply sum_le_sum
      intro n hn
      by_cases h : a < n
      · refine le_trans (sum_le_sum ?_) ((s.layer_le hc (mem_Icc.mp hn).1).trans ?_)
        · intro v hv
          rw [if_pos (by rwa [s.in_layer.mp hv])]
        · have h' : (a : ℝ)+1 ≤ n := by exact_mod_cast h
          gcongr
      · rw [sum_eq_zero (fun v hv => if_neg (by rwa [s.in_layer.mp hv]))]
        positivity
    _ ≤ _ := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hu : (b:ℝ) ≤ 16*a := by exact_mod_cast hb
      field_simp
      nlinarith

lemma low_sum (hc : s.Count C) (n : ℕ) :
    ∑ v ∈ s.below n, s.w v ^ 2 ≤ n*C := by
  rw [s.by_degree]
  apply le_trans (sum_le_sum (fun j hj => s.layer_total hc (mem_Icc.mp hj).1))
  simp [Nat.card_Icc]

end Moments.Sites

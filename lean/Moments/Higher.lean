import Moments.Euler

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} (s : Sites V) (f : V → Spectrum) (X : V → ℝ)
variable {M D : ℕ} {A C : ℝ} {G : ℕ → ℝ} {u : Spectrum}

lemma term_le (hx : ∀ v, |X v| ≤ 1) (hF : ∀ v, ((f v).size:ℝ) ≤ C) (v : V) (j : ℕ) :
    |s.term f X v j| ≤ s.deg v * s.w v^j * C := by
  have hw := s.wp v
  rw [term, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (s.deg v:ℝ)*s.w v^j)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (hx v))) (((f v).tr_abs j).trans (hF v)) (abs_nonneg _) (by positivity)

lemma higher (hx : ∀ v, |X v| ≤ 1) (hF : ∀ v, ((f v).size:ℝ) ≤ C)
    (ht : Test G A M) (ha : 0 ≤ A) (hc : 0 ≤ C) (v : V) :
    |(∑ j ∈ Icc 1 (M+2), G (s.deg v*j)*s.term f X v j) -
      (G (s.deg v)*s.term f X v 1 + G (2*s.deg v)*s.term f X v 2)| ≤
      (4*A*C)*((s.deg v:ℝ)*s.w v^3) := by
  rw [sum_1_n, show M+2=M+1+1 by rfl,sum_range_succ',sum_range_succ']
  simp only [zero_add,one_add_one_eq_two,mul_one,show s.deg v * 2 = 2*s.deg v by ring]
  rw [show ∀ x y z : ℝ, x + y + z - (z+y) = x by intros; ring]
  have hw := s.wp v
  refine (abs_sum_le_sum_abs ..).trans
    (le_trans (b:= ∑ j ∈ range M, s.w v^j*(A*C*((s.deg v:ℝ)*s.w v^3))) (sum_le_sum ?_) ?_)
  · intro j _
    rw [abs_mul]
    refine (mul_le_mul (ht.2 _ (Nat.mul_pos (s.pos v) (by omega)))
      (s.term_le f X hx hF v _) (abs_nonneg _) ha).trans_eq ?_
    ring
  · rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (geom_le_four hw.le (s.wu v) M)
      (by positivity : 0 ≤ A*C*((s.deg v:ℝ)*s.w v^3))).trans_eq (by ring)

variable [Fintype V]

def eulerCost (C : ℝ) : ℝ := 4*C+16*C^2

theorem two_powers (ht : Test G A M) (ha : 0 ≤ A) (hc : 0 ≤ C) (hcnt : s.Count C)
    (hd : M ≤ D) (he : s.Euler f X u C D) (hx : ∀ v, |X v| ≤ 1) :
    |(∑ l ∈ Icc 1 M, G l * (-u.tr l)) -
      ∑ v, (G (s.deg v)*s.term f X v 1 + G (2*s.deg v)*s.term f X v 2)| ≤
      A*eulerCost C := by
  refine (abs_sub_le ..).trans (le_trans (add_le_add (s.all_powers f X ht ha hc hd he)
    (show |_ - _| ≤ (4*A*C)*(4*C) from ?_)) (le_of_eq (by unfold eulerCost; ring)))
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hz := s.cubic hcnt hc (univ.sup s.deg)
  have hb : s.below (univ.sup s.deg) = univ := by
    ext v
    simp only [in_below, mem_univ, iff_true]
    exact le_sup (f:=s.deg) (mem_univ v)
  rw [hb] at hz
  exact (sum_le_sum fun v _ => s.higher f X hx he.1 ht ha hc v).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hz (by positivity))

end Moments.Sites

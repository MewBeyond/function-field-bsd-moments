import Moments.Correlation

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} [Fintype V] (s : Sites V) (f : V → Spectrum) (X : V → ℝ)

/-- Coefficients of the logarithmic derivative at a good place. -/
def term (v : V) (j : ℕ) : ℝ :=
  s.deg v * s.w v^j * X v^j * (f v).tr j

/-- The bad places contribute an exponentially decaying trace. -/
def Euler (u : Spectrum) (C : ℝ) (D : ℕ) : Prop :=
  (∀ v, ((f v).size : ℝ) ≤ C) ∧
  ∀ l ∈ Icc 1 D,
    |-u.tr l - ∑ v, if s.deg v ∣ l then s.term f X v (l/s.deg v) else 0| ≤ C*s.r^l

/-- Degree test with closed support and an absolute bound. -/
def Test (G : ℕ → ℝ) (A : ℝ) (M : ℕ) : Prop :=
  (∀ n, M < n → G n = 0) ∧ ∀ n, 0 < n → |G n| ≤ A

variable {M D : ℕ} {A C : ℝ} {G : ℕ → ℝ} {u : Spectrum}

omit [Fintype V] in
lemma single_place (v : V) (ht : Test G A M) {K : ℕ} (hK : M ≤ K) :
    (∑ l ∈ Icc 1 M, G l * (if s.deg v ∣ l then s.term f X v (l/s.deg v) else 0)) =
      ∑ j ∈ Icc 1 K, G (s.deg v*j) * s.term f X v j := by
  have hp := s.pos v
  have h := sum_mult hp (fun l => G l * s.term f X v (l/s.deg v)) M
  simp_rw [mul_ite, mul_zero, ← h, Nat.mul_div_cancel_left _ hp]
  apply sum_subset
  · exact Icc_subset_Icc le_rfl ((Nat.div_le_self M _).trans hK)
  · intro j hj hno
    have hj' : M < s.deg v*j := by
      rw [mul_comm]
      exact lt_of_not_ge fun hu => hno (mem_Icc.mpr
        ⟨(mem_Icc.mp hj).1,(Nat.le_div_iff_mul_le hp).mpr hu⟩)
    rw [ht.1 _ hj', zero_mul]

lemma all_powers (ht : Test G A M) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hd : M ≤ D) (he : s.Euler f X u C D) :
    |(∑ l ∈ Icc 1 M, G l * (-u.tr l)) -
      ∑ v, ∑ j ∈ Icc 1 (M+2), G (s.deg v*j)*s.term f X v j| ≤ A*C*4 := by
  simp_rw [← s.single_place f X _ ht (by omega : M ≤ M+2)]
  rw [sum_comm (s:=univ), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans
    (b:= ∑ l ∈ Icc 1 M, (A*C)*s.r^l) (sum_le_sum ?_) ?_)
  · intro l hl
    obtain ⟨hp,hq⟩ := mem_Icc.mp hl
    rw [← mul_sum, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (ht.2 l hp) (he.2 l (mem_Icc.mpr ⟨hp,hq.trans hd⟩)) (abs_nonneg _) ha
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_icc s.rp.le s.small M) (mul_nonneg ha hc)

end Moments.Sites

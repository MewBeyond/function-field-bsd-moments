import Moments.Base

noncomputable section
open Finset
namespace Moments

open Real

def weight (M n : ℕ) : ℝ :=
  max (1 - (n : ℝ)/M) 0 * exp (-3*((n:ℝ)/M))

lemma weight_nonneg (M n : ℕ) : 0 ≤ weight M n :=
  mul_nonneg (le_max_right ..) (exp_pos _).le

lemma weight_le (M n : ℕ) : weight M n ≤ 1 := by
  unfold weight
  apply mul_le_one₀
  · apply max_le
    · exact sub_le_self _ (by positivity)
    · norm_num
  · exact (exp_pos _).le
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

lemma weight_zero {M n : ℕ} (hM : 0 < M) (hn : M ≤ n) : weight M n = 0 := by
  have h : (1:ℝ) ≤ n/(M:ℝ) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hn
  simp [weight, max_eq_right (sub_nonpos.mpr h)]

lemma weight_loss (M n : ℕ) : 1-weight M n ≤ 4*((n:ℝ)/M) := by
  set t := (n:ℝ)/M
  have ht : 0 ≤ t := by positivity
  have he : exp (-3*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h := one_sub_le_exp_neg (3*t)
  rw [← neg_mul] at h
  change 1-max (1-t) 0 * exp (-3*t) ≤ 4*t
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1-t) 0) (exp_pos (-3*t)).le]

lemma w_loss_sq (M n : ℕ) : 1-weight M n ^ 2 ≤ 8*((n:ℝ)/M) := by
  nlinarith [weight_loss M n, sq_nonneg (1-weight M n)]

lemma w_loss_two (M n : ℕ) : 1-weight M (2*n) ≤ 8*((n:ℝ)/M) := by
  apply (weight_loss M (2*n)).trans
  push_cast
  exact le_of_eq (by ring)

lemma sum_1_n {F : Type} [AddCommMonoid F] (g : ℕ → F) (n : ℕ) :
    ∑ k ∈ Icc 1 n, g k = ∑ k ∈ range n, g (k+1) := by
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, show Order.succ n - 1 = n by rfl]
  simp_rw [Nat.add_comm 1]

lemma sum_mult {a : ℕ} (ha : 0 < a) {F : Type} [AddCommMonoid F] (g : ℕ → F) (M : ℕ) :
    ∑ j ∈ Icc 1 (M/a), g (a*j) = ∑ n ∈ Icc 1 M, if a ∣ n then g n else 0 := by
  rw [← sum_filter]
  apply sum_nbij' (a*·) (·/a)
  · intro j hj
    obtain ⟨h,k⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha h, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp k⟩,
      dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨h,k⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h he) ha, Nat.div_le_div_right k⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ ha
  · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  · exact fun _ _ => rfl

end Moments

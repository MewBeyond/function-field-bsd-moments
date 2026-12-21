import Moments.SiteBounds
import Moments.Spectrum

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} [Fintype V] (s : Sites V)

/-- Contribution of all rational points of an extension to a weight-zero trace. -/
def pointSum (F : V → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ v, if s.deg v ∣ n then (s.deg v:ℝ)*(s.r^n)^2*F v (n/s.deg v) else 0

/-- Raw rational-point trace formula with its cohomological error. -/
def Trace (C : ℝ) (M : ℕ) (F : V → ℕ → ℝ) (H : Spectrum) : Prop :=
  (∀ v k, 0 < k → |F v k| ≤ C) ∧
  ∀ n ∈ Icc 1 M, |s.pointSum F n - H.tr n| ≤ C*s.r^n

lemma divisor_twice {e n : ℕ} (hd : e ∣ n) (hlt : e < n) : e+e ≤ n := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : 2 ≤ k
  · simpa [mul_two] using Nat.mul_le_mul_left e hk
  have h : k=0 ∨ k=1 := by omega
  rcases h with rfl | rfl <;> simp_all

lemma shorter_places {C : ℝ} (hc : s.Count C) (hC : 0 ≤ C)
    {F : V → ℕ → ℝ} (hF : ∀ v k, 0 < k → |F v k| ≤ C) {n : ℕ} (hn : 0 < n) :
    |s.pointSum F n - n*(∑ v ∈ s.layer n, s.w v ^ 2 * F v 1)|
      ≤ n*(C^2*s.r^n) := by
  let f := fun v => if s.deg v ∣ n then
      (s.deg v:ℝ)*(s.r^n)^2*F v (n/s.deg v) else 0
  have hex : s.pointSum F n = ∑ v ∈ s.below n, f v := by
    unfold pointSum below
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases h : s.deg v ∣ n
    · simp [f,h,Nat.le_of_dvd hn h]
    · simp [f,h]
  have ht : (n:ℝ)*(∑ v ∈ s.layer n, s.w v ^ 2 * F v 1) =
      ∑ v ∈ s.below n, if s.deg v = n then f v else 0 := by
    unfold below layer
    rw [sum_filter, sum_filter, mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases h : s.deg v = n
    · simp [f,h,w,Nat.div_self hn,mul_assoc]
    · simp [h]
  rw [hex,ht,← sum_sub_distrib,s.by_degree]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b :=
    ∑ _ ∈ Icc 1 n, C^2*s.r^n) (sum_le_sum ?_) ?_)
  · intro e he
    have he0 := (mem_Icc.mp he).1
    have hr := s.rp
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hec := mul_le_mul_of_nonneg_right (hc e) (show 0 ≤ C*s.r^n by positivity)
    rw [mul_sum,sum_mul] at hec
    refine le_trans (sum_le_sum ?_) (hec.trans_eq (by ring))
    intro v hv
    have hd := s.in_layer.mp hv
    have hw := s.wp v
    by_cases h : e = n
    · rw [if_pos (hd.trans h),sub_self,abs_zero]
      positivity
    rw [if_neg (fun g => h (hd.symm.trans g)), sub_zero]
    unfold f
    by_cases hdv : s.deg v ∣ n
    · have hlt : e < n := lt_of_le_of_ne (mem_Icc.mp he).2 h
      have hp := divisor_twice hdv (hd.trans_lt hlt)
      have hrn : (s.r^n)^2 ≤ s.w v^2*s.r^n := by
        rw [w, sq, sq, ← pow_add _ (s.deg v) (s.deg v)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le s.r1 hp) (by positivity)
      rw [if_pos hdv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.deg v:ℝ)*(s.r^n)^2)]
      calc
        _ ≤ (e:ℝ)*(s.w v^2*s.r^n)*C := by
          have ht := hF v _ (Nat.div_pos (Nat.le_of_dvd hn hdv) (s.pos v))
          rw [hd] at ht ⊢
          gcongr
        _ = _ := by ring
    · rw [if_neg hdv,abs_zero]
      positivity
  · simp [Nat.card_Icc]

end Moments.Sites

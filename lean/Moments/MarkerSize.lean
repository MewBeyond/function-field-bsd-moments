import Moments.PrimeTest

noncomputable section
open Finset
namespace Moments.Sites

open Real
variable {V : Type} [Fintype V] (s : Sites V) (f : V → Spectrum)
    {C M : ℝ} {X : V → ℝ} {a : ℕ}

omit [Fintype V] in
lemma linear_abs (h : ∀ v, ((f v).size:ℝ) ≤ C) (v : V) :
    |s.linearTerm f v| ≤ s.deg v * s.w v * C := by
  have hw := s.wp v
  rw [linearTerm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s.deg v:ℝ)*s.w v)]
  exact mul_le_mul_of_nonneg_left (((f v).tr_abs _).trans (h v)) (by positivity)

lemma marker_short (hc : s.Count C) (hC : 0 ≤ C) (h : ∀ v, ((f v).size:ℝ) ≤ C)
    (hx : ∀ v, |X v| ≤ 1) (ha : 0 < a) (hm : 0 < M) :
    |dot univ (s.marker f M a) X| * s.r^⌊M⌋₊ ≤ C^2*M := by
  have ht := Fejer.test ha hm
  have he : dot univ (s.marker f M a) X = dot (s.below ⌊M⌋₊) (s.marker f M a) X := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hn
    simp only [in_below,not_le] at hn
    simp [marker,ht.1 _ hn]
  rw [he,dot]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg s.rp.le _))
  rw [sum_mul]
  have hu := mul_le_mul_of_nonneg_right (s.degree_budget hc ⌊M⌋₊) hC
  rw [sum_mul] at hu
  refine le_trans (sum_le_sum ?_) (hu.trans (by nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le hm.le) (sq_nonneg C)]))
  intro v hv
  have hl : s.r^⌊M⌋₊ ≤ s.w v := pow_le_pow_of_le_one s.rp.le s.r1 (s.in_below.mp hv)
  have hw := s.wp v
  have hr := s.rp
  rw [marker,abs_mul,abs_mul]
  calc
    _ ≤ 1 * ((s.deg v:ℝ)*s.w v*C) * 1 * s.w v := by
      gcongr
      · exact ht.2 _ (s.pos v)
      · exact s.linear_abs f h v
      · exact hx v
    _ = _ := by ring

theorem marker_size (hc : s.Count C) (hC : 0 ≤ C) (h : ∀ v, ((f v).size:ℝ) ≤ C)
    (hx : ∀ v, |X v| ≤ 1) (ha : 0 < a) (hm : 0 < M) :
    |dot univ (s.marker f M a) X| ≤ C^2*M*exp (M*|log s.r|) := by
  have he := s.marker_short f hc hC h hx ha hm
  have hr := s.rp
  calc
    _ ≤ C^2*M*(s.r^⌊M⌋₊)⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]; exact he
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← log_le_log_iff (by positivity) (by positivity),log_inv,log_pow,log_exp]
      rw [← mul_neg]
      exact mul_le_mul (Nat.floor_le hm.le) (neg_le_abs _) (by
        rw [neg_nonneg]
        exact log_nonpos hr.le s.r1) hm.le

end Moments.Sites

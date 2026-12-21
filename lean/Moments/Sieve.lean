import Moments.SiteBounds
import Moments.Comparison

noncomputable section
open Finset
namespace Moments.Sites

open Real
variable {V : Type} [Fintype V] (s : Sites V) {C : ℝ}

omit [Fintype V] in
lemma keep_one (v : V) : exp (-(2 * (s.w v^2)^2)) ≤ 1 - (s.w v^2)^2 := by
  set x := (s.w v^2)^2
  have hx : x ≤ 1/2 := by
    have hp := s.wp v
    have he : x ≤ ((3/4:ℝ)^2)^2 := by unfold x; gcongr; exact s.wu v
    norm_num at he
    linarith
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith [show 0 ≤ x from sq_nonneg _]

theorem product_density (hc : s.Count C) (hC : 0 ≤ C) (b : ℕ) :
    exp (-(8*C)) ≤ ∏ v ∈ s.below b, (1 - (s.w v^2)^2) := by
  refine le_trans ?_ (prod_le_prod (fun v _ => (exp_pos _).le) (fun v _ => s.keep_one v))
  rw [← exp_sum, sum_neg_distrib, ← mul_sum, exp_le_exp]
  have he := (sum_le_sum_of_subset_of_nonneg (subset_univ (s.below b))
    (fun v _ _ => sq_nonneg (s.w v^2))).trans (s.fourth hc hC)
  linarith

lemma sieve_tail (hc : s.Count C) (hC : 0 ≤ C) (b n : ℕ) :
    ∑ v ∈ (s.below n).filter (fun v => b < s.deg v), (s.w v^2)^2 ≤ s.r^b * (4*C) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.cubic hc hC n) (pow_nonneg s.rp.le b))
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro v _
  have hw := s.wp v
  split_ifs with h
  · have h1 : (1:ℝ) ≤ s.deg v := by exact_mod_cast s.pos v
    have hl : s.w v ≤ s.r^b := pow_le_pow_of_le_one s.rp.le s.r1 h.le
    calc
      _ = s.w v*(1*s.w v^3) := by ring
      _ ≤ _ := by gcongr; exact pow_nonneg s.rp.le _
  · exact mul_nonneg (pow_nonneg s.rp.le _) (by positivity)

lemma small_length (hc : s.Count C) (b : ℕ) :
    ∑ v ∈ s.below b, (s.deg v:ℝ) ≤ b*C / (s.r^b)^2 := by
  rw [le_div_iff₀ (pow_pos (pow_pos s.rp _) _),sum_mul]
  refine le_trans (sum_le_sum (g:=fun v => (s.deg v:ℝ)*s.w v^2) ?_) ?_
  ·
    exact fun v hv => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg s.rp.le b)
      (show s.r^b ≤ s.w v from pow_le_pow_of_le_one s.rp.le s.r1 (s.in_below.mp hv)) 2)
      (Nat.cast_nonneg _)
  rw [s.by_degree]
  calc
    _ ≤ ∑ _ ∈ Icc 1 b, C := by
      apply sum_le_sum
      intro n _
      refine le_trans ?_ (hc n)
      rw [mul_sum]
      exact sum_le_sum (fun v hv => by rw [s.in_layer.mp hv])
    _ = _ := by simp [Nat.card_Icc]

end Moments.Sites

import Moments.Package

noncomputable section
open Finset
namespace Moments

open Real

lemma signed_error (E : ℝ) {M d : ℕ} (hM : 0 < M) (hd : M ≤ d) :
    E*log M ≤ E*log d + |E| *(d/M) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have he : (M:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := hm.trans_le he
  have hu := log_le_sub_one_of_pos (div_pos hp hm)
  rw [log_div hp.ne' hm.ne'] at hu
  have hb := mul_le_mul_of_nonneg_left (show log (d:ℝ) - log M ≤ d/M by linarith) (abs_nonneg E)
  have hc := mul_le_mul_of_nonneg_right (neg_le_abs E) (sub_nonneg.mpr (log_le_log hm he))
  linarith

namespace Coeff

variable {V : Type} [Fintype V] {c : Coeff V} {s : Sites V} {C : ℝ}

lemma pay (hc : s.Count C) (hC : 0 ≤ C) (M : ℕ) :
    c.center + c.bill s C (s.below M) ≤ c.cost + C*exp C*(4*C) := by
  have he : c.bill s C (s.below M) ≤ c.bill s C univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => fee_nonneg hC _ _)
  refine (add_le_add_left he _).trans ?_
  unfold center bill unitFee cost
  simp only [sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (s.fourth hc hC) (show 0 ≤ C*exp C by positivity)]

theorem signed {E : ℝ} {m d M : ℕ} (hc : s.Count C) (hC : 0 ≤ C)
    (hM : 0 < M) (hd : M ≤ d) (he : c.cost ≤ E*log M+C) :
    anchor c C d M + account s c C m M ≤
      E*log d + cushion m C + (C + |E|)*(d/M) := by
  unfold anchor account cushion
  linarith [signed_error E hM hd,pay (c:=c) hc hC M]

end Coeff

end Moments

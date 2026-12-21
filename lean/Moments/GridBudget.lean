import Moments.Grid

noncomputable section
open Finset
namespace Moments.Grid

open Real
variable {m d L J i : ℕ} (h : Grid m d L J)

include h

lemma min_width (i : ℕ) : 6 ≤ (width L J i:ℝ) :=
  h.large.trans (by exact_mod_cast width_ge L J i)

lemma grow : 1 ≤ log (L:ℝ) := by
  have hp : (0:ℝ) < L := by linarith [h.large]
  have he := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at he
  have ht : log (2^2:ℝ) ≤ log L := log_le_log (by norm_num) (by linarith [h.large])
  rw [log_pow] at ht
  norm_num at he ht
  linarith

lemma small (hi : i ≤ J) :
    1024*(width L J i:ℝ)^4 * (cut m i:ℝ) ≤ d := by
  linarith [width_identity m L hi,h.lower]

lemma length (hi : i ≤ J) : cut m i ≤ d := by
  have he : (1:ℝ) ≤ (width L J i:ℝ)^4 := one_le_pow₀ (by linarith [h.min_width i])
  have hu := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (cut m i)) he
  exact_mod_cast (show (cut m i:ℝ) ≤ d by
    linarith [h.small hi,Nat.cast_nonneg (α:=ℝ) (cut m i)])

lemma large_d : 0 < d := h.base.trans_le (by simpa using h.length (Nat.zero_le J))

lemma ratio (hi : i ≤ J) :
    (d:ℝ)/(cut m i) ≤ 16384*(width L J i:ℝ)^4 := by
  rw [div_le_iff₀ (by exact_mod_cast cut_pos h.base i)]
  have hu := h.upper
  rw [pow_succ (16:ℝ) J] at hu
  linarith [width_identity m L hi]

lemma rollback (hi : i+1 ≤ J) :
    (d:ℝ)/(cut m i) ≤ 262144*(width L J (i+1):ℝ)^4 := by
  have he := h.ratio (show i ≤ J by omega)
  rw [width_step L hi,Nat.cast_mul,Nat.cast_ofNat] at he
  linarith

omit h in
lemma savings (L : ℕ) (hi : i ≤ J) :
    ∑ j ∈ range (i+1), 1/(width L J j:ℝ) ≤ 2/(width L J i:ℝ) := by
  induction i with
  | zero =>
    simp only [zero_add,sum_range_one]
    gcongr; norm_num
  | succ i ih =>
    rw [sum_range_succ]
    specialize ih (by omega)
    rw [width_step L hi, Nat.cast_mul,Nat.cast_ofNat] at ih
    refine (add_le_add_right ih _).trans ?_
    exact le_of_eq (by ring)

lemma total (hi : i ≤ J) :
    ∑ j ∈ range (i+1), 1/(width L J j:ℝ) ≤ 2/(L:ℝ) := by
  have hp : (0:ℝ) < L := by linarith [h.large]
  exact (savings L hi).trans (by gcongr; exact width_ge ..)

lemma total_two (hi : i ≤ J) :
    ∑ j ∈ range (i+1), 1/(width L J j:ℝ) ≤ 2 :=
  (h.total hi).trans (div_le_self (by norm_num) (by linarith [h.large]))

lemma truncation (hi : i ≤ J) :
    ∑ j ∈ range (i+1), 20*(width L J j:ℝ)^3*cut m j ≤
      40*(d:ℝ)/(1024*L) := by
  calc
    _ ≤ ∑ j ∈ range (i+1), (20*(d:ℝ)/1024)*(1/(width L J j:ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have hx : 0 < (width L J j:ℝ) := by linarith [h.min_width j]
      have he := h.small (show j ≤ J from (Nat.le_of_lt_succ (mem_range.mp hj)).trans hi)
      field_simp
      linarith
    _ ≤ (20*(d:ℝ)/1024)*(2/L) := by rw [← mul_sum]; gcongr; exact h.total hi
    _ = _ := by ring

lemma reserve (hi : i ≤ J) :
    ∑ j ∈ range (i+1), 20*(width L J j:ℝ)^3*cut m j ≤ (d:ℝ)/log L := by
  have hp : 0 < log (L:ℝ) := by linarith [h.grow]
  have hl : 0 < (L:ℝ) := by linarith [h.large]
  refine (h.truncation hi).trans ?_
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hl) (Nat.cast_nonneg (α:=ℝ) d)]

end Moments.Grid

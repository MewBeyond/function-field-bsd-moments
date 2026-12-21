import Moments.Spectrum

noncomputable section
open Finset
namespace Moments.Fejer

open Complex

lemma retreat {z : ℂ} (hz : ‖z‖ = 1) {i J : ℕ} (hi : i ≤ J) :
    z^J * starRingEnd ℂ (z^i) = z^(J-i) := by
  have hu : z^i * starRingEnd ℂ (z^i) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,norm_pow,hz,one_pow,one_pow,ofReal_one]
  calc
    _ = z^(J-i)*z^i * starRingEnd ℂ (z^i) := by rw [← pow_add, Nat.sub_add_cancel hi]
    _ = _ := by rw [mul_assoc,hu,mul_one]

lemma side {z : ℂ} (hz : ‖z‖ = 1) (J : ℕ) :
    (z^J * starRingEnd ℂ (∑ i ∈ range J, z^i)).re =
      ∑ j ∈ Icc 1 J, (z^j).re := by
  rw [map_sum,mul_sum,re_sum,sum_1_n,← sum_range_reflect (fun j => (z^(j+1)).re) J]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [retreat hz h.le,show J-1-i+1=J-i by omega]

theorem kernel {z : ℂ} (hz : ‖z‖ = 1) (J : ℕ) :
    normSq (∑ i ∈ range J, z^i) =
      J + 2 * ∑ j ∈ Icc 1 J, ((J:ℝ)-j)*(z^j).re := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hb : normSq (z^J) = 1 := by rw [normSq_eq_norm_sq,norm_pow,hz,one_pow,one_pow]
    rw [sum_range_succ,add_comm _ (z^J),normSq_add,side hz,ih,hb,
      sum_Icc_succ_top (Nat.succ_pos J)]
    simp only [Nat.cast_succ,sub_self,zero_mul,add_zero]
    have he (j : ℕ) : ((J:ℝ)+1-j)*(z^j).re = ((J:ℝ)-j)*(z^j).re + (z^j).re := by ring
    simp_rw [he,sum_add_distrib]
    ring

def slope (J j : ℕ) := 1-(j:ℝ)/J

theorem lower {z : ℂ} (hz : ‖z‖ = 1) {J : ℕ} (hj : 0 < J) :
    (if z = 1 then (J:ℝ) else 0) ≤
      1 + 2 * ∑ j ∈ Icc 1 J, slope J j*(z^j).re := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  have he : (J:ℝ)*(1 + 2*∑ j ∈ Icc 1 J, slope J j*(z^j).re) =
      normSq (∑ i ∈ range J, z^i) := by
    rw [kernel hz,mul_add,mul_one,mul_left_comm (J:ℝ) 2,mul_sum]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    unfold slope
    field_simp
  rw [← mul_le_mul_iff_right₀ hp,he]
  split_ifs with h
  · simp [h,normSq_natCast]
  · rw [mul_zero]; exact normSq_nonneg _

end Moments.Fejer

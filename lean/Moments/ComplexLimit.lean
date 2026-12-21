import Moments.Conjugate

noncomputable section
open Finset
namespace Moments.Spectrum

open Filter Topology

def polynomial (s : Spectrum) (a : ℕ) (b t : ℂ) :=
  ∏ i, (1 - Complex.exp (-b*t) * s.root i^a)

lemma center_complex {b : ℂ} (hb : b ≠ 0) :
    Tendsto (fun t : ℂ => (1 - Complex.exp (-b*t))/(t*b)) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℂ => 1 - Complex.exp (-b*t)) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul (-b)).cexp.const_sub 1)
  have hu := hd.tendsto_slope_zero.div_const b
  simp only [zero_add,mul_zero,Complex.exp_zero,sub_self,sub_zero,smul_eq_mul,div_self hb] at hu
  apply hu.congr'
  exact Eventually.of_forall fun t => by simp only [div_eq_mul_inv,mul_inv]; ring

lemma factor_complex {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    Tendsto (fun t : ℂ => (1-Complex.exp (-b*t)*z)/(if z = 1 then t*b else 1))
      (𝓝[≠] 0) (𝓝 (omitRoot z)) := by
  by_cases hz : z = 1
  · simpa [hz,omitRoot] using center_complex hb
  have hc : Continuous (fun t : ℂ => 1-Complex.exp (-b*t)*z) := by fun_prop
  simpa [hz,omitRoot] using (hc.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto

theorem determinant_limit {s : Spectrum} (z : Reality s) (a : ℕ) {b : ℂ} (hb : b ≠ 0) :
    Tendsto (fun t : ℂ => s.polynomial a b t / (t*b)^s.rank a)
      (𝓝[≠] 0) (𝓝 (s.leading a : ℂ)) := by
  have ht := tendsto_finset_prod univ (fun i _ => factor_complex hb (s.root i^a))
  have he (t : ℂ) : (∏ i, if s.root i^a = 1 then t*b else 1) = (t*b)^s.rank a := by
    rw [← prod_filter,prod_const,rank]
  simp_rw [prod_div_distrib,he,real_leading z a] at ht
  exact ht

theorem leading_term {s : Spectrum} (z : Reality s) (a : ℕ) {b : ℂ} (hb : b ≠ 0) :
    Tendsto (fun t : ℂ => s.polynomial a b t / t^s.rank a)
      (𝓝[≠] 0) (𝓝 (s.leading a * b^s.rank a)) := by
  apply ((determinant_limit z a hb).mul_const (b ^ s.rank a)).congr'
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [mul_pow]
    field_simp

lemma smaller_order {f : ℂ → ℂ} {r m : ℕ} {x : ℂ}
    (h : Tendsto (fun t : ℂ => f t / t^r) (𝓝[≠] 0) (𝓝 x)) (hm : m < r) :
    Tendsto (fun t : ℂ => f t / t^m) (𝓝[≠] 0) (𝓝 0) := by
  have hz : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := h.mul (hz.pow (r-m))
  rw [zero_pow (by omega : r-m ≠ 0),mul_zero] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have he : t^r = t^m * t^(r-m) := by rw [← pow_add,Nat.add_sub_of_le hm.le]
  rw [he]
  field_simp

theorem order_unique {f : ℂ → ℂ} {r m : ℕ} {x y : ℂ}
    (h : Tendsto (fun t : ℂ => f t / t^r) (𝓝[≠] 0) (𝓝 x))
    (k : Tendsto (fun t : ℂ => f t / t^m) (𝓝[≠] 0) (𝓝 y))
    (hx : x ≠ 0) (hy : y ≠ 0) : r = m :=
  le_antisymm
    (le_of_not_gt (fun h1 => hy (tendsto_nhds_unique k (smaller_order h h1))))
    (le_of_not_gt (fun h1 => hx (tendsto_nhds_unique h (smaller_order k h1))))

end Moments.Spectrum

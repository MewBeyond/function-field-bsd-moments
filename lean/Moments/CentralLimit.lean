import Moments.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Finset
namespace Moments.Spectrum

open Filter Topology Real

def single (z : ℂ) (b t : ℝ) := ‖1 - (exp (-b*t) : ℂ) * z‖

lemma one_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => single 1 b t / t) (𝓝[>] 0) (𝓝 b) := by
  have h : HasDerivAt (fun t : ℝ => 1 - exp (-b*t)) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-b)).exp.const_sub 1)
  have hv := h.tendsto_slope_zero_right.norm
  simp only [Real.norm_eq_abs,abs_of_pos hb, zero_add, mul_zero, exp_zero,
    sub_self, sub_zero,smul_eq_mul,abs_mul,abs_inv] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [single,mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht',div_eq_mul_inv,mul_comm]

lemma single_limit (z : ℂ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => single z b t / (if z=1 then t else 1))
     (𝓝[>] 0) (𝓝 (factor z * (if z=1 then b else 1))) := by
  by_cases h : z=1
  · simpa [h,factor] using one_limit hb
  have hc : Continuous (single z b) := by unfold single; fun_prop
  have hh : single z b 0 = ‖1-z‖ := by simp [single]
  simpa [factor,h,hh] using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto

def eulerValue (s : Spectrum) (a : ℕ) (b t : ℝ) :=
  ∏ i, single (s.root i ^ a) b t

lemma central_prod (s : Spectrum) (a : ℕ) (t : ℝ) :
    (∏ i, if s.root i ^ a = 1 then t else 1) = t ^ s.rank a := by
  rw [← prod_filter, prod_const, rank]

theorem leading_limit (s : Spectrum) (a : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => s.eulerValue a b t / t ^ s.rank a)
      (𝓝[>] 0) (𝓝 (s.leading a * b ^ s.rank a)) := by
  have h := tendsto_finset_prod univ (fun i _ => single_limit (s.root i^a) hb)
  simp_rw [prod_div_distrib, prod_mul_distrib, s.central_prod a] at h
  exact h

end Moments.Spectrum

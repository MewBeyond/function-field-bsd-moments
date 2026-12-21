import Moments.Frequency
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset
namespace Moments.Period

open Real

lemma geometric_sum {z : ℂ} (hu : ‖z‖ = 1) (hne : z ≠ 1) (m : ℕ) :
    |∑ i ∈ range m, (z^(i+1)).re| ≤ 2 / ‖1-z‖ := by
  rw [← Complex.re_sum]
  apply (Complex.abs_re_le_norm _).trans
  simp_rw [pow_succ]
  rw [← sum_mul, norm_mul, hu, mul_one, le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))), ← norm_mul, geom_sum_mul_neg]
  apply (norm_sub_le _ _).trans
  norm_num [norm_pow, hu]

lemma by_parts {u : ℕ → ℝ} {K : ℝ} (h : ∀ n, |∑ i ∈ range n, u i| ≤ K) (n : ℕ) :
    |∑ i ∈ range n, (1/((i:ℝ)+1))*u i| ≤ K := by
  let f : ℕ → ℝ := fun i => 1/((i:ℝ)+1)
  have mf : Antitone f := by
    intro i j hij
    unfold f
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have he := sum_range_by_parts f u n
  simp only [smul_eq_mul] at he
  rw [show (fun i : ℕ => (1/((i:ℝ)+1))*u i) = (fun i => f i*u i) by rfl, he]
  apply (abs_sub _ _).trans
  have b : ∀ j, 0 ≤ f j := fun j => by unfold f; positivity
  calc
    _ ≤ f (n-1) * K + ∑ i ∈ range (n-1), (f i - f (i+1)) * K := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (b _)]
        exact mul_le_mul_of_nonneg_left (h _) (b _)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro i _
        have hi := mf (Nat.le_succ i)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi), neg_sub]
        exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hi)
    _ = K := by
      rw [← sum_mul, sum_range_sub' f]
      have : f 0 = 1 := by simp [f]
      rw [this]
      ring

lemma harmonic (n : ℕ) :
    (∑ i ∈ Icc 1 n, (1:ℝ)/i) = (↑(_root_.harmonic n):ℝ) := by
  simp [harmonic_eq_sum_Icc]

lemma harmonic_scale {e M : ℕ} (he : 0 < e) (hM : 0 < M) :
    |(∑ i ∈ Icc 1 (M/e), (1:ℝ)/i) - log M| ≤ 1 + log e := by
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [harmonic, abs_le]
  constructor
  · have h1 : (M:ℝ) ≤ e * ((M/e+1 : ℕ) : ℝ) :=
      by exact_mod_cast (Nat.lt_mul_div_succ M he).le
    have h := log_le_log (by positivity) h1
    rw [log_mul (by positivity) (by positivity)] at h
    linarith [log_add_one_le_harmonic (M/e)]
  · have h1 : log ((M/e:ℕ):ℝ) ≤ log M := by
      by_cases hx : M / e = 0
      · rw [hx, Nat.cast_zero, log_zero]
        exact log_nonneg hM'
      exact log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self M e)
    linarith [log_nonneg he', harmonic_le_one_add_log (M/e)]

def unitCost (e : ℕ) (z : ℂ) : ℝ :=
  (1+log e+2/‖1-z^e‖)/e

theorem phase {z : ℂ} (hu : ‖z‖ = 1) {e M : ℕ} (he : 0 < e) (hM : 0 < M) :
    |(∑ n ∈ Icc 1 M, if e ∣ n then (z^n).re / (n:ℝ) else 0)
      - (if z^e = 1 then (1:ℝ) else 0) * log M / e| ≤ unitCost e z := by
  rw [← sum_mult he (fun n => (z^n).re / (n:ℝ))]
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hsum : (∑ j ∈ Icc 1 (M/e), (z^(e*j)).re/(↑(e*j):ℝ)) =
      (∑ j ∈ Icc 1 (M/e), (1/(j:ℝ))*((z^e)^j).re) / e := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_mul, pow_mul]
    ring
  rw [hsum, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ)<e)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : z^e = 1
  · simp only [h, one_pow, Complex.one_re, mul_one, if_true, one_mul]
    exact (harmonic_scale he hM).trans (le_add_of_nonneg_right (by positivity))
  · rw [if_neg h, zero_mul, sub_zero, sum_1_n]
    simp only [Nat.cast_add, Nat.cast_one]
    exact (by_parts (geometric_sum (show ‖z^e‖=1 by simp [norm_pow,hu]) h) _).trans
      (le_add_of_nonneg_left (by linarith [log_nonneg he']))

end Moments.Period

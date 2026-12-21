import Moments.RootBound
import Moments.Frequency

noncomputable section
open Finset
namespace Moments.Radial

open Real

lemma real_part (j m : ℕ) (u : ℂ) :
    ((((m : ℂ)-j)/j)*((rho m : ℂ)*u)^j).re =
      ((m:ℝ)-j) / j * rho m^j * (u^j).re := by
  rw [mul_pow, ← mul_assoc, ← Complex.re_ofReal_mul]
  push_cast
  rfl

lemma poly_trace {m : ℕ} (hm : 0 < m) (u : ℂ) :
    (poly m (rho m * u)).re / m =
    ∑ j ∈ Icc 1 m, weight m j / (j:ℝ) * (-(u^j).re) := by
  rw [poly, Complex.neg_re, Complex.re_sum, neg_div, sum_div,
    ← sum_neg_distrib, sum_1_n]
  apply sum_congr rfl
  intro j hj
  rw [← show (↑(j+1:ℕ):ℂ) = j+1 by push_cast; rfl, real_part]
  have h : (j+1:ℕ) ≤ m := mem_range.mp hj
  have he : (↑(j+1:ℕ):ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  rw [weight, max_eq_left (sub_nonneg.mpr he), rho, ← exp_nat_mul,
    show (-3:ℝ)*(↑(j+1:ℕ)/m) = ↑(j+1:ℕ)*(-3/(m:ℝ)) by ring]
  field_simp

def filterWeight (a M n : ℕ) : ℝ :=
  if a ∣ n then weight M n * a / n else 0

lemma weight_scale {a : ℕ} (ha : 0 < a) (m j : ℕ) :
    weight (a*m) (a*j) = weight m j := by
  unfold weight
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

lemma selected {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hdvd : a ∣ M) (u : ℂ) :
    (poly (M/a) (rho (M/a) * u^a)).re / (↑(M/a : ℕ) : ℝ) =
    ∑ l ∈ Icc 1 M, filterWeight a M l * (-(u^l).re) := by
  have hm := Nat.div_pos (Nat.le_of_dvd hM hdvd) ha
  rw [poly_trace hm]
  have hs := sum_mult ha (fun l => weight M l * a / l * (-(u^l).re)) M
  unfold filterWeight
  simp_rw [ite_mul, zero_mul]
  rw [← hs]
  apply sum_congr rfl
  intro j _
  rw [← pow_mul, Nat.cast_mul, show weight M (a*j) = weight (M/a) j by
    rw [← weight_scale ha (M/a), Nat.mul_div_cancel' hdvd]]
  have h : (a : ℝ) ≠ 0 := by positivity
  field_simp

lemma root_filter {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hdvd : a ∣ M)
    {u : ℂ} (hu : ‖u‖ = 1) {d c : ℝ} (hd : 0 < d) (hc : exp c * M ≤ 3/4*d) :
    score d c (u^a) ≤
      (∑ l ∈ Icc 1 M, filterWeight a M l * (-(u^l).re)) + 2 * a / M := by
  have hm := Nat.div_pos (Nat.le_of_dvd hM hdvd) ha
  have hx : exp c * (↑(M/a : ℕ) : ℝ) ≤ 3/4*d :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self M a)) (exp_pos _).le).trans hc
  have h := root_score hm (show ‖u^a‖ = 1 by simp [norm_pow, hu]) hd hx
  rw [selected ha hM hdvd] at h
  have hh : (2 : ℝ) / ↑(M/a : ℕ) = 2*a/M := by
    have hq : (↑(M/a : ℕ):ℝ)*a = M := by exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp
    linarith
  rwa [hh] at h

end Moments.Radial

import Moments.GeometricMean
import Moments.Spectrum

noncomputable section
open Finset
namespace Moments.Period

open Real

/-- The determinant counts algebraic multiplicities. -/
def cost (s : Spectrum) (e : ℕ) := ∑ i, unitCost e (s.root i)

theorem trace (s : Spectrum) {e M : ℕ} (he : 0 < e) (hM : 0 < M) :
    |(∑ n ∈ Icc 1 M, if e ∣ n then s.tr n/n else 0) -
      s.rank e * log M / (e:ℝ)| ≤ cost s e := by
  have h : ∀ n, (if e ∣ n then s.tr n/n else 0)
      = ∑ i, if e ∣ n then (s.root i^n).re/(n:ℝ) else 0 := by
    intro n
    by_cases h : e ∣ n <;> simp [h, Spectrum.tr, sum_div]
  simp_rw [h]
  rw [sum_comm, s.rank_sum, sum_mul, sum_div, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => phase (s.unit i) he hM))

end Moments.Period

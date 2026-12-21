import Moments.PrimeTrace

noncomputable section
open Finset
namespace Moments.Spectrum

/-- Real traces on the unordered pairs with and without the diagonal. -/
def symTrace (s : Spectrum) (j : ℕ) : ℝ :=
  ∑ i, ∑ b, if i ≤ b then ((s.root i * s.root b)^j).re else 0

def altTrace (s : Spectrum) (j : ℕ) : ℝ :=
  ∑ i, ∑ b, if i < b then ((s.root i * s.root b)^j).re else 0

theorem square_trace (s : Spectrum) (j : ℕ) :
    s.symTrace j - s.altTrace j = s.tr (2*j) := by
  rw [symTrace,altTrace,tr,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp [pow_mul, sq]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h|h
    · simp [h.not_ge,h.asymm]
    · simp [h,h.le]
  · simp

lemma square_component (s : Spectrum) : s.symTrace 1 - s.altTrace 1 = s.tr 2 := by
  simpa using s.square_trace 1

end Moments.Spectrum

import Moments.Arithmetic

noncomputable section
open Finset
namespace Moments

open Real Filter Topology

/-- All-place determinant in the local parameter t = s - 1. -/
def Spectrum.determinantAt (s : Spectrum) (q a : ℕ) (t : ℝ) :=
  ∏ i, (1 - (exp (-(a*log q)*t) : ℂ)*s.root i^a)

namespace Arithmetic

variable (x : Arithmetic) {q a : ℕ} {s : Spectrum}

lemma raw_nonneg (q a : ℕ) (hreg : 0 ≤ x.reg) : 0 ≤ x.raw q a := by
  unfold raw
  positivity

/-- Complex leading term, restricted to approach from the right on the real axis.
All finite group counts, the regulator and the Euler characteristic are those
of the arithmetic formula. -/
structure BSD (q a : ℕ) (s : Spectrum) : Prop where
  regulator : 0 ≤ x.reg
  order : x.rank = s.rank a
  limit : Tendsto (fun t : ℝ => s.determinantAt q a t / (t:ℂ)^x.rank)
    (𝓝[>] 0) (𝓝 (x.raw q a : ℂ))

theorem absolute (h : x.BSD q a s) : x.P4 q a s := by
  refine ⟨h.order,?_⟩
  have ht := h.limit.norm
  rw [Complex.norm_real,Real.norm_of_nonneg (x.raw_nonneg _ _ h.regulator)] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht'.le,
    Spectrum.determinantAt,norm_prod]
  rfl

theorem normalized_determinant (hq : 1 < q) (ha : 0 < a) (h : x.BSD q a s) :
    x.normalized q a = s.leading a ∧ 0 < x.normalized q a := by
  rw [x.identify hq ha (x.absolute h)]
  exact ⟨rfl,s.leading_pos _⟩

end Arithmetic

end Moments

import Moments.Base
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Finset
namespace Moments.Radial

def poly (m : ℕ) (z : ℂ) : ℂ :=
  -∑ j ∈ range m, ((m : ℂ) - (j+1)) / (j+1) * z^(j+1)

def slope (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range m, ((m : ℂ) - (j+1)) * z^j

lemma slope_succ (m : ℕ) (z : ℂ) :
    slope (m+1) z = slope m z + ∑ j ∈ range m, z^j := by
  unfold slope
  rw [sum_range_succ, ← sum_add_distrib]
  push_cast
  simp only [sub_self, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  ring

lemma slope_identity (m : ℕ) (z : ℂ) :
    slope m z * (1-z)^2 = m*(1-z) - 1 + z^m := by
  induction m with
  | zero => simp [slope]
  | succ m ih =>
    rw [slope_succ, add_mul, ih, sq, ← mul_assoc (∑ j ∈ range m, z^j), geom_sum_mul_neg]
    push_cast
    ring

lemma poly_deriv (m : ℕ) (z : ℂ) :
    HasDerivAt (poly m) (-slope m z) z := by
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro i _
  have hn : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (i : ℕ)+1 ≠ 0 by omega)
  convert (hasDerivAt_pow (i+1) z).const_mul (((m : ℂ) - (i+1)) / (i+1)) using 1
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

def rest (m : ℕ) (z : ℂ) : ℂ :=
  poly m z - m * Complex.log (1-z) - z/(1-z)

lemma slit {z : ℂ} (hz : ‖z‖ < 1) : 1-z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
  simpa using sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)

lemma rest_deriv (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (rest m) (-z^m/(1-z)^2) z := by
  have hn := Complex.slitPlane_ne_zero (slit hz)
  have hid := hasDerivAt_id' z
  have hd := hid.const_sub 1
  have hl := (Complex.hasDerivAt_log (slit hz)).comp z hd
  convert ((poly_deriv m z).sub (hl.const_mul (m : ℂ))).sub (hid.div hd hn) using 1
  change -(z^m)/(1-z)^2 = -slope m z - m*((1-z)⁻¹ * -1) -
    (1*(1-z)-z*(-1))/(1-z)^2
  field_simp
  linear_combination slope_identity m z

end Moments.Radial

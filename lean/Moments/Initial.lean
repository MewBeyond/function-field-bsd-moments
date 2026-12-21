import Moments.Slices
import Moments.Sieve

noncomputable section
open Finset
namespace Moments.Coeff

variable {V : Type} [Fintype V] {s : Sites V} {c : Coeff V} {C : ℝ}

/-- An explicit sufficient bound for the initial block on the character space. -/
def startCost (m : ℕ) (C r : ℝ) := 2*C*((m:ℝ)*C/(r^m)^2)

omit [Fintype V] in
lemma delta_abs (hc : c.Sized s C) (hC : 0 ≤ C) (v : V) {x : ℝ} (hx : |x| ≤ 1) :
    |c.delta v x| ≤ 2*C := by
  have ht : |x^2-1| ≤ 1 := by
    rw [abs_le]
    have hh := pow_le_one₀ (abs_nonneg x) hx (n:=2)
    rw [sq_abs] at hh
    constructor <;> nlinarith
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hA := (hc.linear v).trans (mul_le_of_le_one_right hC (s.w1 v))
  have hB := (hc.square v).trans (mul_le_of_le_one_right hC (pow_le_one₀ (s.wp v).le (s.w1 v)))
  rw [two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans hA)
    ((mul_le_of_le_one_right (abs_nonneg _) ht).trans hB)

lemma initial (hc : c.Sized s C) (hC : 0 ≤ C) (hs : s.Count C) (m : ℕ)
    {x : V → ℝ} (hx : ∀ v, |x v| ≤ 1) :
    |c.block (s.slice m 0) x| ≤ startCost m C s.r := by
  rw [Sites.slice,block]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.small_length hs m) (show 0 ≤ 2*C by positivity))
  rw [mul_sum]
  refine sum_le_sum fun v _ => (delta_abs hc hC v (hx v)).trans ?_
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast s.pos v)

end Moments.Coeff

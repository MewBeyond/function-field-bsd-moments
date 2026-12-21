import Moments.Control

noncomputable section
open Finset
namespace Moments

open Real

def goodTax (C B : ℝ) := 6 * exp ((4*C^2 + 2*C)*B)

lemma goodTax_pos (C B : ℝ) : 0 < goodTax C B := by unfold goodTax; positivity

namespace ProductLaw

variable {V Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V} {X : Ω → V → ℝ}
    (hp : ProductLaw s X) {C B : ℝ} {c : Coeff V} {U : Finset V}
    (hC : 0 ≤ C) (hc : c.Sized s C) (hm : ∑ v ∈ U, s.w v^2 ≤ B)

include hp hC hc hm

lemma two_tilt (u : ℝ) (hu : |u| = 2) (y : V → ℝ) :
    av (fun x => exp (u*c.block U (X x) + dot U y (X x))) ≤
      exp ((4*C^2 + 2*C)*B) * exp (c.bill s C U + charge s C U y) := by
  refine (hp.coarse U hC hc u y).trans ?_
  rw [← exp_add, exp_le_exp,← sq_abs u,hu]
  have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*C^2+2*C by positivity)
  linarith [c.bill_pos U s hC]

theorem taylor_exp (h : ℕ) (y : V → ℝ) :
    av (fun x => Poly.square h (c.block U (X x)) * exp (dot U y (X x))) ≤
      (1 + goodTax C B * (2:ℝ)⁻¹^h) * exp (c.bill s C U + charge s C U y) := by
  let F := fun u : ℝ => fun x : Ω => exp (u*c.block U (X x) + dot U y (X x))
  let G := fun x : Ω => exp (c.block U (X x) + dot U y (X x))
  have he (x : Ω) : Poly.square h (c.block U (X x)) * exp (dot U y (X x)) ≤
      G x + 3 * (2:ℝ)⁻¹^h * (F 2 x + F (-2) x) := by
    have hu := mul_le_mul_of_nonneg_right (abs_le.mp (Poly.error h (c.block U (X x)))).2
      (exp_pos (dot U y (X x))).le
    unfold G F
    simp only [exp_add]
    linarith
  refine le_trans (av.mono he) ?_
  rw [av.add,av.mul,av.add]
  have h1 := add_le_add (hp.two_tilt hC hc hm 2 (by norm_num) y)
    (hp.two_tilt hC hc hm (-2) (by norm_num) y)
  refine (add_le_add (hp.sharp U hC hc y)
    (mul_le_mul_of_nonneg_left h1 (by positivity))).trans ?_
  unfold goodTax
  exact le_of_eq (by ring)

end ProductLaw

end Moments

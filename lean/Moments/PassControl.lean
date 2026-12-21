import Moments.GoodTilt

noncomputable section
open Finset
namespace Moments

open Real

def depth (x : ℕ) := 10*x^3

lemma cube_dom {x : ℝ} (hx : 1 ≤ x) : x ≤ x^3 :=
  le_self_pow₀ hx (by decide)

lemma depth_cost (x : ℕ) : (depth x:ℝ) = 10 * (x:ℝ)^3 := by simp [depth]

lemma depth_saving {x : ℕ} (hx : 1 ≤ (x:ℝ)) :
    (2:ℝ)⁻¹^(depth x) ≤ (x:ℝ)⁻¹ := by
  refine (Poly.two_inv (depth x)).trans ?_
  rw [depth_cost,neg_div,exp_neg]
  rw [← one_div,← one_div (x:ℝ)]
  apply one_div_le_one_div_of_le (by linarith)
  linarith [add_one_le_exp (10*(x:ℝ)^3/2),cube_dom hx]

variable {V Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V} {X : Ω → V → ℝ}
    {C B : ℝ} {c : Coeff V} {U : Finset V} {x M : ℕ}

theorem pass_control (hp : ProductLaw s X) (hC : 0 ≤ C) (hc : c.Sized s C)
    (hm : ∑ v ∈ U, s.w v^2 ≤ B) (hd : ∀ v ∈ U, s.deg v ≤ M) (hx : 1 ≤ (x:ℝ)) :
    Control s X C U (fun a => Poly.square (depth x) (c.block U a))
      (20*x^3*(M:ℝ)) (c.bill s C U + goodTax C B / x) where
  depends := fun a b h => congrArg _ (c.uses U a b h)
  pos _ := Poly.nn ..
  cost := by
    have he := Poly.price (depth x) (Nat.cast_nonneg _) (c.price U s hd)
    rw [depth_cost,show 2*(10*(x:ℝ)^3)*M = 20*x^3*(M:ℝ) by ring] at he
    exact he
  tilt y := by
    refine (hp.taylor_exp hC hc hm (depth x) y).trans ?_
    rw [show c.bill s C U + goodTax C B / x + charge s C U y =
        goodTax C B / x + (c.bill s C U + charge s C U y) by ring,exp_add (goodTax C B / x)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [add_comm,div_eq_mul_inv]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (depth_saving hx)
      (goodTax_pos _ _).le) 1).trans (add_one_le_exp _)

end Moments

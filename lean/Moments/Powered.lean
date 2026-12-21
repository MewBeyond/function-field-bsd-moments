import Moments.Control

noncomputable section
open Finset
namespace Moments

open Real

lemma with_power {Ω : Type} [Fintype Ω] (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {t A : ℝ} (ht : 0 < t)
    (h : ∀ u, |u| = t → av (fun x => w x * exp (u*f x)) ≤ A) (k : ℕ) :
    av (fun x => w x * f x^(2*k)) ≤ 2 * powerCost k t * A := by
  have he (x : Ω) : w x * f x^(2*k) ≤ powerCost k t *
      (w x * exp (t*f x) + w x * exp (-t*f x)) := by
    apply (mul_le_mul_of_nonneg_left (power_exp k ht _) (hw x)).trans
    exact le_of_eq (by ring)
  refine (av.mono he).trans ?_
  rw [av.mul,av.add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (h t (abs_of_pos ht))
    (h (-t) (by rw [abs_neg,abs_of_pos ht]))) (powerCost_nonneg _ _)) ?_
  exact le_of_eq (by ring)

variable {V Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V} {X : Ω → V → ℝ}
    {C B : ℝ} {c : Coeff V} {U : Finset V} {p : ℕ}

lemma gaussian_cost (hp : 0 < p) : powerCost p (√(p:ℝ)) = (4*(p:ℝ))^p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [powerCost,pow_mul,div_pow,Real.sq_sqrt h.le]
  congr 1
  field_simp
  ring

def failTax (C B : ℝ) := 8 * exp ((C^2+C)*B)

lemma failTax_pos (C B : ℝ) : 0 < failTax C B := by unfold failTax; positivity

theorem fail_exp (law : ProductLaw s X) (hC : 0 ≤ C) (hc : c.Sized s C)
    (hm : ∑ v ∈ U, s.w v^2 ≤ B) (hp : 0 < p) (y : V → ℝ) :
    av (fun a => exp (dot U y (X a)) * c.block U (X a)^(2*p)) ≤
      (failTax C B * p)^p * exp (charge s C U y) := by
  have hn : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  let F := (C^2+C)*B
  let A := exp (p*F + charge s C U y)
  refine le_trans (with_power _ (fun x => c.block U (X x)) (fun x => (exp_pos _).le)
    (t:=√(p:ℝ)) (A:=A) (by positivity) ?_ p) ?_
  · intro u hu
    simp only [← exp_add]
    simp_rw [add_comm (dot _ _ _)]
    refine (law.coarse U hC hc u y).trans ?_
    unfold A F
    rw [exp_le_exp,← sq_abs u,hu,sq_sqrt h0.le]
    have hs : √(p:ℝ) ≤ p := by nlinarith [sq_sqrt h0.le,sqrt_nonneg (p:ℝ)]
    have hm0 : 0 ≤ ∑ v ∈ U, s.w v^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have he := mul_le_mul
      (show (p:ℝ)*C^2 + √(p:ℝ)*C ≤ p*(C^2+C) by nlinarith) hm hm0 (by positivity)
    linarith
  · rw [gaussian_cost hp]
    unfold A
    rw [exp_add,exp_nat_mul]
    have he : (failTax C B * p)^p = 2^p * (4*(p:ℝ))^p * exp F ^ p := by
      rw [← mul_pow,← mul_pow]; unfold failTax F; congr 1; ring
    rw [he]
    have h2 : (2:ℝ) ≤ 2^p := le_self_pow₀ (by norm_num) hp.ne'
    simp only [mul_assoc]
    gcongr

end Moments

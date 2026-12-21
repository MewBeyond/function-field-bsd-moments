import Moments.Block

noncomputable section
open Finset
namespace Moments.ProductLaw

open Real
variable {V Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V} {X : Ω → V → ℝ}
    (hp : ProductLaw s X) {C : ℝ} {c : Coeff V} (U : Finset V)

include hp

lemma bounded_exp (u : ℝ) (y F : V → ℝ)
    (h : ∀ v, mixture (s.w v) u (c.lin v) (c.quad v) (y v) ≤ exp (F v)) :
    av (fun x => exp (u*c.block U (X x) + dot U y (X x))) ≤ exp (∑ v ∈ U, F v) := by
  simp only [Coeff.block,dot,mul_sum,← sum_add_distrib,exp_sum]
  rw [hp.factors U (fun v a => exp (u*c.delta v a + y v*a))]
  refine prod_le_prod (fun v _ => av.nonneg fun _ => (exp_pos _).le) ?_
  intro v _
  rw [hp.local_mgf]
  exact h v

variable (hC : 0 ≤ C) (hc : c.Sized s C)
include hC hc

theorem sharp (y : V → ℝ) :
    av (fun x => exp (c.block U (X x) + dot U y (X x))) ≤
      exp (c.bill s C U + charge s C U y) := by
  simpa only [one_mul,Coeff.bill,charge,sum_add_distrib] using
    hp.bounded_exp (c:=c) U 1 y
      (fun v => unitFee C (s.w v) (c.lin v) + levy C (s.w v) (y v))
      (fun v => mixture_sharp hC (s.wp v).le (s.w1 v) (hc.linear v) (hc.square v) (y v))

theorem coarse (u : ℝ) (y : V → ℝ) :
    av (fun x => exp (u*c.block U (X x) + dot U y (X x))) ≤
      exp ((u^2*C^2 + |u| * C)*(∑ v ∈ U, s.w v^2) + charge s C U y) := by
  unfold charge
  rw [mul_sum,← sum_add_distrib]
  exact hp.bounded_exp (c:=c) U u y _
    (fun v => mixture_coarse hC (s.wp v).le (s.w1 v) (hc.linear v) (hc.square v) u (y v))

omit hc in
theorem outside (y : V → ℝ) :
    av (fun x => exp (dot U y (X x))) ≤ exp (charge s C U y) := by
  let c : Coeff V := ⟨fun _ => 0,fun _ => 0⟩
  have hc : c.Sized s C :=
    ⟨fun v => by simp only [c,abs_zero]; exact mul_nonneg hC (s.wp v).le,
     fun v => by simp only [c,abs_zero]; exact mul_nonneg hC (sq_nonneg _)⟩
  simpa using hp.coarse U hC hc 0 y

end Moments.ProductLaw

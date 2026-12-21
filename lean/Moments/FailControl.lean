import Moments.Powered

noncomputable section
open Finset
namespace Moments

open Real
variable {V Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V} {X : Ω → V → ℝ}
    {C B : ℝ} {c : Coeff V} {U : Finset V} {p M : ℕ}

def failure (c : Coeff V) (U : Finset V) (x : ℝ) (p : ℕ) (a : V → ℝ) :=
  (c.block U a / x^3)^(2*p)

lemma failure_ge {a : V → ℝ} {x : ℝ} (hx : 0 < x) (he : x^3 < |c.block U a|) :
    1 ≤ failure c U x p a := by
  rw [failure,← even_abs]
  apply one_le_pow₀
  rw [abs_div,abs_of_pos (pow_pos hx _),le_div_iff₀ (by positivity),one_mul]
  exact he.le

theorem fail_control (law : ProductLaw s X) (hC : 0 ≤ C) (hc : c.Sized s C)
    (hm : ∑ v ∈ U, s.w v^2 ≤ B) (hd : ∀ v ∈ U, s.deg v ≤ M) (hp : 0 < p)
    {x b : ℝ} (hx : 0 < x) (ht : (failTax C B * p / x^6)^p ≤ exp b) :
    Control s X C U (failure c U x p) (2*p*(M:ℝ)) b where
  depends a b he := by unfold failure; rw [c.uses U a b he]
  pos a := even_nonneg ..
  cost := by
    have ht' := ((c.price U s hd).right ((x^3)⁻¹)).power (2*p)
    simpa only [failure,div_eq_mul_inv,Nat.cast_mul,Nat.cast_ofNat] using ht'
  tilt y := by
    have he (a : Ω) : failure c U x p (X a) * exp (dot U y (X a)) =
        ((x^6)^p)⁻¹ * (exp (dot U y (X a))*c.block U (X a)^(2*p)) := by
      rw [failure,div_pow,← pow_mul,show 3*(2*p)=6*p by omega,pow_mul x 6 p]
      ring
    simp_rw [he]
    rw [av.mul,exp_add]
    apply le_trans (mul_le_mul_of_nonneg_left (fail_exp law hC hc hm hp y) (by positivity))
    rw [← mul_assoc,mul_comm _ ((failTax C B * p)^p),← div_eq_mul_inv,← div_pow]
    exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

end Moments

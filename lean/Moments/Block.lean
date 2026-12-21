import Moments.LocalLaw
import Moments.ProductLaw

noncomputable section
open Finset
namespace Moments

variable {V : Type}

def dot (U : Finset V) (y x : V → ℝ) := ∑ v ∈ U, y v * x v

def charge (s : Sites V) (C : ℝ) (U : Finset V) (y : V → ℝ) :=
  ∑ v ∈ U, levy C (s.w v) (y v)

namespace Coeff

def delta (c : Coeff V) (v : V) (x : ℝ) := c.lin v*x + c.quad v*(x^2-1)

def block (c : Coeff V) (U : Finset V) (x : V → ℝ) :=
  ∑ v ∈ U, c.delta v (x v)

def bill (c : Coeff V) (s : Sites V) (C : ℝ) (U : Finset V) :=
  ∑ v ∈ U, unitFee C (s.w v) (c.lin v)

structure Sized (c : Coeff V) (s : Sites V) (C : ℝ) : Prop where
  linear : ∀ v, |c.lin v| ≤ C*s.w v
  square : ∀ v, |c.quad v| ≤ C*s.w v^2

variable (c : Coeff V) (U : Finset V)

lemma bill_pos (s : Sites V) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ c.bill s C U :=
  sum_nonneg (fun _ _ => fee_nonneg hC _ _)

lemma uses : Uses (R:=fun _ => ℝ) U (c.block U) :=
  fun _ _ h => sum_congr rfl (fun v hv => congrArg (c.delta v) (h v hv))

lemma price (s : Sites V) {M : ℕ} (hm : ∀ v ∈ U, s.deg v ≤ M) :
    Price s M (c.block U) :=
  Price.local_sum _ c.delta (Nat.cast_nonneg _) (fun v hv => by exact_mod_cast hm v hv)

end Coeff

namespace ProductLaw

open Real
variable {Ω : Type} [Fintype Ω] {s : Sites V} {X : Ω → V → ℝ} (hp : ProductLaw s X)

include hp

lemma local_mgf (c : Coeff V) (v : V) (u y : ℝ) :
    av (fun x => exp (u*c.delta v (X x v) + y*X x v)) =
    mixture (s.w v) u (c.lin v) (c.quad v) y := by
  rw [hp.marginal v (fun a => exp (u*c.delta v a + y*a))]
  unfold mixture Coeff.delta
  rw [cosh_eq]
  ring_nf

lemma factors [Nonempty Ω] (U : Finset V) (f : V → ℝ → ℝ) :
    av (fun x => ∏ v ∈ U, f v (X x v)) = ∏ v ∈ U, av (fun x => f v (X x v)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [av.const]
  | @insert v t hv ih =>
    simp only [prod_insert hv]
    rw [← ih]
    exact hp.split (a:={v}) (b:=t) (f:=fun x => f v (x v))
      (g:=fun x => ∏ i ∈ t, f i (x i))
      (fun _ _ h => congrArg (f v) (h _ (mem_singleton_self _)))
      (fun _ _ h => prod_congr rfl (fun i hi => congrArg (f i) (h i hi)))
      (disjoint_singleton_left.mpr hv)

end ProductLaw

end Moments

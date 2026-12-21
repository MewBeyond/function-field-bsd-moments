import Moments.Evaluate

noncomputable section
open Finset
namespace Moments

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [AddCommGroup Ω]
  {R : V → Type} [∀ v, Fintype (R v)] [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]

def values (E : ∀ v, Ω →+ R v) (x : Ω) : V → ℝ := signs (fun v => E v x)

theorem section_exact {s : Sites V} {D : ℝ} (E : ∀ v, Ω →+ R v)
    (h : ∀ t, ∑ v ∈ t, (s.deg v:ℝ) ≤ D → Onto E t)
    {f : (V → ℝ) → ℝ} (hp : Price s D f) :
    av (fun x => f (values E x)) = av (fun y => f (signs (R:=R) y)) := by
  induction hp with
  | atom f t hf ht =>
    exact evaluation E t (h t ht) (hf.comp (fun v => @chi (R v) _ _ _))
  | add _ _ ih jh => rw [av.add,av.add,ih,jh]

/-- Transfer on nonnegative tests. Only distinct sites are charged in each summand. -/
structure Comparison {Γ Ξ : Type} [Fintype Γ] [Fintype Ξ]
    (s : Sites V) (D U : ℝ) (Y : Γ → V → ℝ) (X : Ξ → V → ℝ) : Prop where
  nonneg : 0 ≤ U
  bounded : ∀ x v, |Y x v| ≤ 1
  prod : ProductLaw s X
  transfer : ∀ {f}, Price s D f → (∀ y, 0 ≤ f y) →
    av (fun x => f (Y x)) ≤ U * av (fun x => f (X x))

end Moments

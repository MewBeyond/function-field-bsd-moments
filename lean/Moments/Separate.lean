import Moments.Average

noncomputable section
open Finset
namespace Moments

/-- Functions determined by the coordinates in a specified set. -/
def Uses {V : Type} {R : V → Type} (t : Finset V) (f : ((v : V) → R v) → ℝ) : Prop :=
  ∀ x y, (∀ v ∈ t, x v = y v) → f x = f y

namespace Uses

variable {V : Type} {R : V → Type} {s t : Finset V}
  {f g : ((v : V) → R v) → ℝ}

lemma expand (hf : Uses s f) (hst : s ⊆ t) : Uses t f :=
  fun x y h => hf x y (fun v hv => h v (hst hv))

lemma mul [DecidableEq V] (hf : Uses s f) (hg : Uses t g) :
    Uses (s ∪ t) (fun x => f x * g x) :=
  fun x y h => congrArg₂ (·*·)
    (hf x y fun v hv => h v (mem_union_left _ hv))
    (hg x y fun v hv => h v (mem_union_right _ hv))

lemma comp {A : V → Type} (hf : Uses s f) (X : ∀ v, A v → R v) :
    Uses s (fun x : (v : V) → A v => f (fun v => X v (x v))) :=
  fun _ _ h => hf _ _ fun v hv => congrArg (X v) (h v hv)

variable [DecidableEq V]

def exchange (s : Finset V) (x : ((v : V) → R v) × ((v : V) → R v)) :=
  ((fun v => if v ∈ s then x.2 v else x.1 v), fun v => if v ∈ s then x.1 v else x.2 v)

def transposition (R : V → Type) (s : Finset V) :
    Equiv.Perm (((v : V) → R v) × ((v : V) → R v)) :=
  let h : Function.Involutive (exchange (R:=R) s) := by
    intro x
    apply Prod.ext <;> funext v <;> by_cases hv : v ∈ s <;> simp [exchange,hv]
  h.toPerm

lemma split [Fintype V] [∀ v, Fintype (R v)] [∀ v, Nonempty (R v)]
    (hf : Uses s f) (hg : Uses t g) (hd : Disjoint s t) :
    av (fun x => f x * g x) = av f * av g := by
  let U := (v : V) → R v
  have he : av (fun x : U × U => f x.1 * g x.1) =
      av (fun x : U × U => f x.2 * g x.1) := by
    apply av.change (transposition R s)
    intro x
    change f x.1 * g x.1 = f (exchange s x).2 * g (exchange s x).1
    refine congrArg₂ (·*·) (hf _ _ ?_) (hg _ _ ?_)
    · intro v hv
      simp [exchange,hv]
    · intro v hv
      have h : v ∉ s := fun hh => disjoint_left.mp hd hh hv
      simp [exchange,h]
  simp only [av.product, av.const, av.mul_right,av.mul] at he
  exact he

end Uses

end Moments

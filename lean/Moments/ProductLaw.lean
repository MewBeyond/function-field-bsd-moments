import Moments.Degree
import Moments.Sign

noncomputable section
open Finset
namespace Moments

variable {V Ω : Type} [Fintype Ω]

/-- A finite sign array with given marginals and independence on disjoint supports. -/
structure ProductLaw (s : Sites V) (X : Ω → V → ℝ) : Prop where
  marginal : ∀ v (g : ℝ → ℝ), av (fun y => g (X y v)) =
    s.w v^2*g 0 + (1-s.w v^2)*((g 1+g (-1))/2)
  split : ∀ {a b : Finset V} {f g : (V → ℝ) → ℝ}, Uses (R:=fun _ => ℝ) a f →
    Uses (R:=fun _ => ℝ) b g → Disjoint a b →
    av (fun y => f (X y) * g (X y)) = av (fun y => f (X y)) * av (fun y => g (X y))

variable [Fintype V] [DecidableEq V] {R : V → Type} [∀ v, Fintype (R v)]

lemma coordinate_av [∀ v, Nonempty (R v)] (v : V) (f : R v → ℝ) :
    av (fun y : ∀ v, R v => f (y v)) = av f := by
  let g : ∀ i, R i → ℝ := fun i a => if h : i = v then f (h ▸ a) else 1
  have hx (y : ∀ v, R v) : (∏ i, g i (y i)) = f (y v) := by
    rw [prod_eq_single v]
    · simp [g]
    · intro b _ hb; simp [g,hb]
    · simp
  have hg : (∏ i, av (g i)) = av f := by
    rw [prod_eq_single v]
    · simp [g]
    · intro b _ hb; simp [g,hb,av.const]
    · simp
  simpa only [hx,hg] using av.pi_prod g

def signs [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]
    (x : ∀ v, R v) : V → ℝ := fun v => chi (x v)

theorem reference [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]
    (s : Sites V) (ho : ∀ v, ringChar (R v) ≠ 2)
    (hw : ∀ v, (Fintype.card (R v):ℝ)⁻¹ = s.w v^2) :
    ProductLaw s (signs (R:=R)) where
  marginal v g := by
    unfold signs
    rw [coordinate_av (R:=R) v (fun x => g (chi x)),sign_formula (ho v), hw]
  split := fun {a b f g} hf hg hd => Uses.split
    (hf.comp (fun v => @chi (R v) _ _ _)) (hg.comp (fun v => @chi (R v) _ _ _)) hd

end Moments

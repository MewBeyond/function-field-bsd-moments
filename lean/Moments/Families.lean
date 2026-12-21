import Moments.Geometry
import Moments.FullBSD
import Moments.Triangular

noncomputable section
open Finset
namespace Moments

variable {A I : Type}

/-- A finite model at a single degree, with the joint data before the choice
of levels. The dimensions and the cohomology of the untwisted tensors are fixed. -/
structure Family (q G d : ℕ) (C : ℝ) (h : Shapes A) (g : A → ℕ) where
  V : Type
  [vt : Fintype V]
  [vd : DecidableEq V]
  Γ : Type
  [gt : Fintype Γ]
  s : Sites V
  Y : Γ → V → ℝ
  covers : Covers s q d G Y
  f : A → V → Spectrum
  u : Γ → A → Spectrum
  geometry : Geometry s Y f u h G d C
  dims : ∀ i, (geometry.twists i).dim = g i

attribute [instance] Family.vt Family.vd Family.gt

/-- A choice of analytic orders or classes on a free Mordell--Weil basis. -/
def RankChoice {Γ : Type} (u : Γ → Spectrum) (r : Γ → ℕ → ℕ) : Prop :=
  r = (fun x => (u x).rank) ∨ Nonempty (∀ x, Kummer (u x) (r x))

theorem RankChoice.order {Γ : Type} {u : Γ → Spectrum} {r : Γ → ℕ → ℕ}
    (z : RankChoice u r) : ∀ x, Below (r x) (u x) := by
  rcases z with rfl | hk
  · exact fun x => analytic_below (u x)
  · exact fun x => ((Classical.choice hk) x).rank_order

lemma Covers.field_size {V Γ : Type} [Fintype V] [DecidableEq V] {s : Sites V}
    {Y : Γ → V → ℝ} {q d G : ℕ} (c : Covers s q d G Y) : 1 < q :=
  (Fintype.one_lt_card (α:=c.K)).trans_eq c.constants

namespace Family

variable {q G d : ℕ} {C : ℝ} {h : Shapes A} {g : A → ℕ}
    (D : Family q G d C h g) [Fintype I] (p : Legs I) (π : I → A)

def analytic (x : D.Γ) := p.moment d fun i => D.u x (π i)

/-- The two possible readings of the leading coefficient, with the same twists.
Only the second branch requires the complex arithmetic formula. -/
def Formula (W : D.Γ → ℝ) : Prop :=
  W = D.analytic p π ∨ ∃ a : D.Γ → I → Arithmetic,
    (∀ x i, (a x i).BSD q (p.a i) (D.u x (π i))) ∧ W = (fun x => p.arithWeight q d (a x))

theorem analytic_formula : D.Formula p π (D.analytic p π) := Or.inl rfl

theorem arithmetic_formula (a : D.Γ → I → Arithmetic)
    (hp : ∀ x i, (a x i).BSD q (p.a i) (D.u x (π i))) :
    D.Formula p π (fun x => p.arithWeight q d (a x)) := Or.inr ⟨a,hp,rfl⟩

theorem identify {W : D.Γ → ℝ} (z : D.Formula p π W) : W = D.analytic p π := by
  rcases z with he|⟨a,hp,rfl⟩
  · exact he
  · exact funext fun x => p.arith_eq D.covers.field_size d (fun i => (a x i).absolute (hp x i))

theorem monitor (j : A) :
    Monitor D.s D.Y (D.f j) (fun x => D.u x j) (g j) C d := by
  rw [← D.dims j]
  exact (D.geometry.twists j).monitor D.geometry.curve

end Family

end Moments

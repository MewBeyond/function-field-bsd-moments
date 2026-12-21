import Moments.Density
import Moments.Orbit

noncomputable section
open Finset
namespace Moments

/-- Geometric data on a fixed window. The common section space is obtained
by a choice of bases in the Riemann--Roch range. -/
structure Covers {V Γ : Type} [Fintype V] [DecidableEq V]
    (s : Sites V) (q d g : ℕ) (Y : Γ → V → ℝ) where
  K : Type
  [kf : Field K]
  [kt : Fintype K]
  [kd : DecidableEq K]
  L : Type
  [lt : Fintype L]
  [ln : Nonempty L]
  Ω : Type
  [og : AddCommGroup Ω]
  [ot : Fintype Ω]
  R : V → Type
  [rt : ∀ v, Fintype (R v)]
  [rf : ∀ v, Field (R v)]
  [rd : ∀ v, DecidableEq (R v)]
  constants : Fintype.card K = q
  hr : Residue s R q
  E : L → ∀ v, Ω →+ R v
  J : L → ∀ v, Ω →+ R v × R v
  spaces : ∀ l, RiemannRoch s q d g (E l) (J l)
  act : K → L × Ω → L × Ω
  rel : L × Ω → Γ → Prop
  kummer : Orbits act rel
  locus : ∀ z : L × Ω, (∀ v ∈ s.below (d/2), J z.1 v z.2 ≠ 0) ↔ ∃ y, rel z y
  symbol : ∀ z y, rel z y → values (E z.1) z.2 = Y y

attribute [instance] Covers.kf Covers.kt Covers.kd Covers.lt Covers.ln Covers.og Covers.ot
  Covers.rt Covers.rf Covers.rd

namespace Covers

variable {V Γ : Type} [Fintype V] [DecidableEq V]
    {s : Sites V} {q d g : ℕ} {Y : Γ → V → ℝ} (c : Covers s q d g Y)

def clean (z : c.L × c.Ω) : ℝ := passes (c.J z.1) (s.below (d/2)) z.2

lemma binary (z : c.L × c.Ω) : c.clean z = 0 ∨ c.clean z = 1 := by
  unfold clean passes
  split <;> simp

lemma classification (z : c.L × c.Ω) : c.clean z = 1 ↔ ∃ y, c.rel z y := by
  simp [clean, passes,← c.locus]

include c in
lemma bounded (y : Γ) (v : V) : |Y y v| ≤ 1 := by
  obtain ⟨z,hz⟩ := c.kummer.onto y
  rw [← c.symbol z y hz]
  exact chi_abs _

lemma volume {C : ℝ} (hc : s.Count C) (hC : 0 ≤ C) (hs : SieveSize q g C d) :
    baseMass C ≤ av c.clean := by
  rw [av.product,← av.const (Ω:=c.L) (baseMass C)]
  apply av.mono
  intro l
  have hv := positive_density (R:=c.R) (Ω:=c.Ω) (E:=c.E l) (J:=c.J l) c.hr (c.spaces l) hc hC hs
  exact hv

end Covers

end Moments

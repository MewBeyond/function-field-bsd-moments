import Moments.Families
import Moments.Critical

noncomputable section
open Finset
namespace Moments.Article


variable {I A : Type} [Fintype I] (p : Legs I) (π : I → A)
    (q G : ℕ) {C : ℝ} (hC : 0 ≤ C) (h : Shapes A) (g : A → ℕ)
    (j : A) (hg : 1 ≤ (g j : ℝ))

include hC

/-- One constant and threshold work for every finite model with these
geometric budgets, including both choices of leading terms. -/
theorem mixed :
    ∃ (M : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g) (W : D.Γ → ℝ),
      D.Formula p π W → av W ≤ M * (d:ℝ)^p.exponent (h.along π) := by
  obtain ⟨L,n,hn⟩ := p.admissible q G hC (h.along π)
  refine ⟨p.mixedCost C (h.along π) L,n,?_⟩
  intro d hd D W hw
  rw [D.identify p π hw]
  exact p.analytic_mixed D.covers (D.geometry.spectral (hn d hd).1.1 π) (hn d hd)

include hg

theorem tower_tail :
    ∃ (M K : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g)
      (W : D.Γ → ℝ) (r : D.Γ → ℕ → ℕ), D.Formula p π W →
      RankChoice (fun x => D.u x j) r → ∀ R : ℝ, 2 ≤ R →
      weighted W r R ≤ M * (d:ℝ)^p.exponent (h.along π) * decay (g j) K R := by
  obtain ⟨L,n,hn⟩ := p.admissible q G hC (h.along π)
  let P := p.parameters q G C (h.along π) hg hC
  refine ⟨P.factor (baseMass C)⁻¹ L,P.fee,n,?_⟩
  intro d hd D W r hw hr R hR
  rw [D.identify p π hw]
  exact p.weighted_tower D.covers (D.geometry.spectral (hn d hd).1.1 π) (hn d hd)
    (D.monitor j) hg hC r hr.order hR

theorem critical (η : ℝ) (hη : η < 1) :
    ∃ (M : ℝ) (n : ℕ), ∀ d ≥ n, ∀ (D : Family q G d C h g)
      (W : D.Γ → ℝ) (r : D.Γ → ℕ → ℕ), D.Formula p π W →
      RankChoice (fun x => D.u x j) r →
      momentTower W r (g j) η 0 ≤ M * (d:ℝ)^p.exponent (h.along π) := by
  obtain ⟨L,n,hn⟩ := p.admissible q G hC (h.along π)
  let P := p.parameters q G C (h.along π) hg hC
  refine ⟨Legs.criticalCost P C η 0 (thresholdScore (g j) P.fee η) L,n,?_⟩
  intro d hd D W r hw hr
  rw [D.identify p π hw]
  exact p.critical D.covers (D.geometry.spectral (hn d hd).1.1 π) (hn d hd)
    (D.monitor j) hg hC r hr.order hη

theorem critical_endpoint :
    ∃ (δ M : ℝ) (n : ℕ), 0 ≤ δ ∧ ∀ d ≥ n, ∀ (D : Family q G d C h g)
      (W : D.Γ → ℝ) (r : D.Γ → ℕ → ℕ), D.Formula p π W →
      RankChoice (fun x => D.u x j) r →
      momentTower W r (g j) 1 δ ≤ M * (d:ℝ)^p.exponent (h.along π) := by
  obtain ⟨L,n,hn⟩ := p.admissible q G hC (h.along π)
  let P := p.parameters q G C (h.along π) hg hC
  refine ⟨discount (g j) P.fee,Legs.criticalCost P C 1 (discount (g j) P.fee) (Real.exp 1) L,n,
    le_max_left ..,?_⟩
  intro d hd D W r hw hr
  rw [D.identify p π hw]
  exact p.endpoint_moment D.covers (D.geometry.spectral (hn d hd).1.1 π) (hn d hd)
    (D.monitor j) hg hC r hr.order

end Moments.Article

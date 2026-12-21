import Moments.Families
import Moments.RankTail

noncomputable section
open Finset
namespace Moments.Article

variable (q G g : ℕ) {C : ℝ} (hC : 0 ≤ C) (hg : 1 ≤ (g:ℝ))

/-- A single variety. There are no tensor data or other varieties
among the parameters of either constant. -/
def UniformTail (q G g : ℕ) (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (M : ℝ) (n : ℕ), ∀ d ≥ n, ∀ {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {Y : Γ → V → ℝ} {F : V → Spectrum} {u : Γ → Spectrum},
    Covers s q d G Y → s.PointData C d → ∀ (t : TwistData s Y F u G d C), t.dim = g →
    ∀ r, RankChoice u r → ∀ R : ℝ, 2 ≤ R → probability r R ≤ M * f R

include hg hC

theorem sharp_rank : ∃ K, UniformTail q G g C (decay g K) := by
  obtain ⟨L,n,hn⟩ := noWeights.admissible q G hC noShapes
  let P := singleParams q G hg hC
  refine ⟨P.fee,P.factor (baseMass C)⁻¹ L,n,?_⟩
  intro d hd V Γ _ _ _ s Y F u c z t he r hr R hR
  have hm := t.monitor z
  rw [he] at hm
  exact full_probability c hm (hn d hd) hg hC r hr.order hR

theorem epsilon_rank (ε : ℝ) (he : 0 < ε) : UniformTail q G g C (fine g ε) := by
  obtain ⟨L,n,hn⟩ := noWeights.admissible q G hC noShapes
  let P := singleParams q G hg hC
  refine ⟨P.factor (baseMass C)⁻¹ L * relax g P.fee ε,n,?_⟩
  intro d hd V Γ _ _ _ s Y F u c z t hdim r hr R hR
  have hm := t.monitor z
  rw [hdim] at hm
  exact rank_tail c hm (hn d hd) hg hC r hr.order hR he

end Moments.Article

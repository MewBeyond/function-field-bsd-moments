import Moments.Necessity
import Moments.RankTail

noncomputable section
open Finset
namespace Moments.Obstruction

theorem Test.chance_eq {g n : ℕ} (D : Test g n) {R : ℝ} (hr : 0 < R) :
    D.chance (fun a => a) R = probability (fun x => (D.u x).rank) R := by
  classical
  unfold chance probability
  congr 3
  ext x
  simp only [mem_filter,mem_univ,true_and]
  have h := analytic_below (D.u x)
  constructor
  · rintro ⟨a,ha,hl⟩
    exact ((le_div_iff₀ (by positivity : (0:ℝ) < a)).mpr hl).trans (h.le_tower a)
  · intro hl
    obtain ⟨a,ha,he⟩ := h.witness hr le_rfl hl
    exact ⟨a,(mem_Icc.mp ha).1,by rwa [mul_comm]⟩

theorem second_order_probability {g : ℕ} (D : Sequence g) (hg : 0 < g)
    {M δ : ℝ} (hM : 0 < M)
    (h : ∀ᶠ n : ℕ in Filter.atTop, ∀ (hn : 0 < n) (R : ℝ), 2 ≤ R →
      probability (fun x => ((D n hn).u x).rank) R ≤
        M*Real.exp (-(R/g*(rateLog R-δ)))) :
    Real.log (g*Real.log 3) ≤ δ := by
  refine second_limit D hg hM ?_
  filter_upwards [h] with n hu hn R hR
  rw [Test.chance_eq _ (by linarith)]
  exact hu hn R hR

end Moments.Obstruction

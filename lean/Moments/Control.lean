import Moments.MGF

noncomputable section
open Finset
namespace Moments

open Real

/-- A nonnegative factor with a degree account and a uniform estimate under linear tilts. -/
structure Control {V Ω : Type} [Fintype Ω] (s : Sites V) (X : Ω → V → ℝ)
    (C : ℝ) (U : Finset V) (f : (V → ℝ) → ℝ) (P b : ℝ) : Prop where
  depends : Uses (R:=fun _ => ℝ) U f
  pos : ∀ x, 0 ≤ f x
  cost : Price s P f
  tilt : ∀ y, av (fun x => f (X x) * exp (dot U y (X x))) ≤ exp (b + charge s C U y)

namespace Control

variable {V Ω : Type} [Fintype Ω] {s : Sites V} {X : Ω → V → ℝ}
  {C P b Q e : ℝ} {U T : Finset V} {f g : (V → ℝ) → ℝ}

lemma monotone (h : Control s X C U f P b) (hp : P ≤ Q) (hb : b ≤ e) :
    Control s X C U f Q e :=
  ⟨h.depends,h.pos,h.cost.weaken hp,fun y => (h.tilt y).trans (exp_le_exp.mpr (by linarith))⟩

lemma with_tilt (h : Control s X C U f P b) (y : V → ℝ) :
    Uses (R:=fun _ => ℝ) U (fun x => f x * exp (dot U y x)) := by
  intro x z he
  apply congrArg₂ (·*·) (h.depends x z he)
  exact congrArg exp (sum_congr rfl (fun v hv => congrArg (y v * ·) (he v hv)))

variable [DecidableEq V]

theorem join (hf : Control s X C U f P b) (hg : Control s X C T g Q e)
    (hp : ProductLaw s X) (hd : Disjoint U T) :
    Control s X C (U ∪ T) (fun x => f x*g x) (P+Q) (b+e) where
  depends := hf.depends.mul hg.depends
  pos x := mul_nonneg (hf.pos x) (hg.pos x)
  cost := hf.cost.multiply hg.cost
  tilt y := by
    have hs (x : Ω) : f (X x)*g (X x) * exp (dot (U ∪ T) y (X x)) =
        (f (X x)*exp (dot U y (X x))) * (g (X x)*exp (dot T y (X x))) := by
      unfold dot
      rw [sum_union hd,exp_add]; ring
    simp_rw [hs]
    rw [hp.split (hf.with_tilt y) (hg.with_tilt y) hd]
    refine (mul_le_mul (hf.tilt y) (hg.tilt y)
      (av.nonneg fun x => mul_nonneg (hg.pos _) (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    unfold charge
    rw [sum_union hd]
    linarith

theorem complete [Nonempty Ω] [Fintype V] (hf : Control s X C U f P b)
    (hp : ProductLaw s X) (hC : 0 ≤ C) : Control s X C univ f P b := by
  have hc : Control s X C Uᶜ (fun _ => 1) 0 0 := by
    refine ⟨fun _ _ _ => rfl,fun _ => zero_le_one,Price.const _ _ le_rfl,fun y => ?_⟩
    simpa only [one_mul,zero_add] using hp.outside Uᶜ hC y
  simpa using hf.join hc hp disjoint_compl_right

end Control

end Moments

import Moments.CoshBounds
import Moments.Geometry

noncomputable section
open Finset
namespace Moments

open Real

variable {V Ω : Type} [Fintype Ω]
    {s : Sites V} {X : Ω → V → ℝ} (hp : ProductLaw s X)

include hp

lemma ProductLaw.local_factor (c : Coeff V) (v : V) :
    av (fun x => exp (c.atSign v (X x v))) =
      exp (c.quad v) * mixture (s.w v) 1 (c.lin v) (c.quad v) 0 := by
  rw [← hp.local_mgf c v 1 0,← av.mul]
  apply av.congr
  intro x
  rw [← exp_add,Coeff.atSign,Coeff.delta]
  ring_nf

variable [Fintype V] [Nonempty Ω] {C B : ℝ}

theorem ProductLaw.log_size (hc : s.Count C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (c : Coeff V) (hs : c.Sized s B) :
    |log (av (fun x => exp (∑ v, c.atSign v (X x v)))) - c.cost| ≤ logFee B * (4*C) := by
  have hg (v : V) := (s.wu v).trans (show (3:ℝ)/4 ≤ 1 by norm_num)
  have hpos (v : V) : 0 < mixture (s.w v) 1 (c.lin v) (c.quad v) 0 :=
    (exp_pos _).trans_le (mixture_floor (s.wp v).le (hg v) _ _)
  simp_rw [exp_sum]
  rw [hp.factors univ (fun v t => exp (c.atSign v t))]
  simp_rw [hp.local_factor c]
  rw [log_prod _ _ (fun v _ => mul_ne_zero (exp_pos _).ne' (hpos v).ne'),
    Coeff.cost, ← sum_sub_distrib]
  have hlo : 0 ≤ logFee B := by unfold logFee; positivity
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (s.fourth hc hC) hlo))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [log_mul (exp_pos _).ne' (hpos v).ne', log_exp, add_sub_add_left_eq_sub]
  exact local_log hB (s.wp v).le (hg v) (hs.linear v) (hs.square v)

theorem independent_exponent {A I Γ : Type} [Fintype I] (p : Legs I) (σ : I → A)
    {Y : Γ → V → ℝ} {f : A → V → Spectrum} {u : Γ → A → Spectrum}
    {h : Shapes A} {G d M : ℕ} (z : Geometry s Y f u h G d C)
    (hm : 0 < M) (hd : M ≤ d) :
    |log (av (fun x => exp (∑ v, (p.coeff s (fun i => f (σ i)) M).atSign v (X x v)))) -
      p.exponent (h.along σ) * log M| ≤
        logFee (p.amount*C) * (4*C) + p.logCost C (h.along σ) := by
  let F := fun i => f (σ i)
  have hf : ∀ i v, ((F i v).size:ℝ) ≤ C := fun i => (z.twists (σ i)).localDim
  have ht := z.traces σ
  have hM : Legs.joint s F C M (h.along σ) :=
    ⟨fun i j => s.trace_mono (ht.1 i j) hd,fun i => s.trace_mono (ht.2.1 i) hd,
      fun i => s.trace_mono (ht.2.2 i) hd⟩
  have h1 := hp.log_size z.curve.count z.nonneg (mul_nonneg p.amount_nonneg z.nonneg)
    (p.coeff s F M) ⟨p.line_size s F hf M,p.quad_size s F hf M⟩
  have h2 := p.logarithmic_coefficient s F z.curve.count z.nonneg hM hm
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end Moments

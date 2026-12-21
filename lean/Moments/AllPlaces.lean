import Moments.ComplexLimit
import Moments.Families

noncomputable section
open Finset
namespace Moments

open Filter Topology Real

lemma positive_axis :
    Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'

namespace Arithmetic

/-- P4 in the variable t = s - 1. The nonzero numerical leading term
and the complex formula suffice even without a separate order equality. -/
structure AllPlaces (x : Arithmetic) (q a : ℕ) (s : Spectrum) : Prop where
  regPos : 0 < x.reg
  sha : 0 < x.shaOrder
  components : 0 < x.components
  tors : 0 < x.tors
  dual : 0 < x.dualTors
  leading : Tendsto (fun t : ℂ => s.polynomial a ((a * log q:ℝ):ℂ) t / t^x.rank)
    (𝓝[≠] 0) (𝓝 (x.raw q a:ℂ))

variable {x : Arithmetic} {q a : ℕ} {s : Spectrum} (H : x.AllPlaces q a s)
include H

theorem AllPlaces.positive (hq : 0 < q) : 0 < x.raw q a := by
  have hs := H.sha
  have hr := H.regPos
  have hc := H.components
  have ht := H.tors
  have hd := H.dual
  unfold raw
  positivity

theorem AllPlaces.order (hq : 1 < q) (ha : 0 < a) (z : Spectrum.Reality s) :
    x.rank = s.rank a := by
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have hb : ((a * log q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact Spectrum.order_unique H.leading (Spectrum.leading_term z a hb)
    (Complex.ofReal_ne_zero.mpr (H.positive (by omega)).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (s.leading_pos _).ne') (pow_ne_zero _ hb))

theorem AllPlaces.bsd (hq : 1 < q) (ha : 0 < a) (z : Spectrum.Reality s) :
    x.BSD q a s := by
  refine ⟨H.regPos.le,H.order hq ha z,?_⟩
  apply (H.leading.comp positive_axis).congr'
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply,Spectrum.polynomial,Spectrum.determinantAt,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.ofReal_neg]

end Arithmetic

namespace Family

variable {q G d : ℕ} {C : ℝ} {I A : Type} {h : Shapes A} {g : A → ℕ}
    (D : Family q G d C h g) [Fintype I] (p : Legs I) (σ : I → A)

theorem from_complex (a : D.Γ → I → Arithmetic)
    (z : ∀ x i, Spectrum.Reality (D.u x (σ i)))
    (hp : ∀ x i, (a x i).AllPlaces q (p.a i) (D.u x (σ i))) :
    D.Formula p σ (fun x => p.arithWeight q d (a x)) :=
  D.arithmetic_formula p σ a (fun x i =>
    (hp x i).bsd D.covers.field_size (p.ha i) (z x i))

end Family

end Moments

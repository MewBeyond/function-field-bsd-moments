import Moments.CriticalMean
import Moments.WeightedTower

noncomputable section
open Finset
namespace Moments.Legs

variable {I : Type} [Fintype I] (p : Legs I)
    {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {q d G L : ℕ} {Y : Γ → V → ℝ}
    {f : I → V → Spectrum} {b : Γ → I → Spectrum} {h : Shapes I}
    {F : V → Spectrum} {u : Γ → Spectrum} {C B g η δ Z : ℝ}

def criticalCost (P : Params) (C η δ Z : ℝ) (L : ℕ) :=
  (boundedScore P.g η δ Z + 4) * P.factor (baseMass C)⁻¹ L

theorem with_credit (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x))
    (hw : Credit g (p.parameters q G C h hg hB).fee η δ Z) :
    momentTower (fun x => p.moment d (b x)) r g η δ ≤
      criticalCost (p.parameters q G C h hg hB) C η δ Z L * (d:ℝ)^p.exponent h := by
  haveI := c.inhabited hs.count hs.nonneg hd.1.2
  rw [criticalCost,mul_assoc]
  exact (p.to_frame c hs hd.1 hm hg hB).critical hw hd.2.1 hd.2.2 hd.1.1 r hsub

theorem critical (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) (he : η < 1) :
    momentTower (fun x => p.moment d (b x)) r g η 0 ≤
      criticalCost (p.parameters q G C h hg hB) C η 0
        (thresholdScore g (p.parameters q G C h hg hB).fee η) L * (d:ℝ)^p.exponent h :=
  p.with_credit c hs hd hm hg hB r hsub (subcritical _ _ he)

theorem endpoint_moment (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) :
    momentTower (fun x => p.moment d (b x)) r g 1 (discount g (p.parameters q G C h hg hB).fee) ≤
      criticalCost (p.parameters q G C h hg hB) C 1
        (discount g (p.parameters q G C h hg hB).fee) (Real.exp 1) L * (d:ℝ)^p.exponent h :=
  p.with_credit c hs hd hm hg hB r hsub (endpoint ..)

theorem complete_credit (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x))
    (hw : Credit g (p.parameters q G C h hg hB).fee η δ Z)
    (hq : 1 < q) (a : Γ → I → Arithmetic) (hp : ∀ x i, (a x i).P4 q (p.a i) (b x i)) :
    momentTower (fun x => p.arithWeight q d (a x)) r g η δ ≤
      criticalCost (p.parameters q G C h hg hB) C η δ Z L * (d:ℝ)^p.exponent h := by
  simp_rw [fun x => p.arith_eq hq d (hp x)]
  exact p.with_credit c hs hd hm hg hB r hsub hw

end Moments.Legs

import Moments.FullTower

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I : Type} [Fintype I] (p : Legs I)

def parameters (q G : ℕ) (C : ℝ) (h : Shapes I)
    {g B : ℝ} (hg : 1 ≤ g) (hB : 0 ≤ B) : Params where
  g := g
  B := B
  genus := G
  m := p.base
  C := p.slack C h
  E := p.exponent h
  r := rate q
  hg := hg
  hB := hB
  hm := p.base_pos
  hC := (p.slack_bounds C h).1

variable {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {q d G L : ℕ} {Y : Γ → V → ℝ}
    {f : I → V → Spectrum} {b : Γ → I → Spectrum} {h : Shapes I}
    {F : V → Spectrum} {u : Γ → Spectrum} {C B g R : ℝ}

theorem to_frame (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : Ready q G C d) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B) :
    Frame (p.parameters q G C h hg hB) s Y (signs (R:=c.R)) (p.coeff s f)
      (fun x => p.moment d (b x)) F u (baseMass C)⁻¹ d :=
  ⟨c.rate_eq,c.comparison hs.count hs.nonneg hd.2,p.derive hd.1 hs c.bounded,hm⟩

theorem weighted_tower (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) (hr : 2 ≤ R) :
    weighted (fun x => p.moment d (b x)) r R ≤
      (p.parameters q G C h hg hB).factor (baseMass C)⁻¹ L *
      (d:ℝ)^p.exponent h * decay g (p.parameters q G C h hg hB).fee R := by
  haveI := c.inhabited hs.count hs.nonneg hd.1.2
  exact (p.to_frame c hs hd.1 hm hg hB).full_tower hd.2.1 hd.2.2 hd.1.1 r hsub hr

theorem complete_tower (c : Covers s q d G Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q G C h d L) (hm : Monitor s Y F u g B d) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) (hr : 2 ≤ R)
    (hq : 1 < q) (a : Γ → I → Arithmetic) (hp : ∀ x i, (a x i).P4 q (p.a i) (b x i)) :
    weighted (fun x => p.arithWeight q d (a x)) r R ≤
      (p.parameters q G C h hg hB).factor (baseMass C)⁻¹ L *
      (d:ℝ)^p.exponent h * decay g (p.parameters q G C h hg hB).fee R := by
  simp_rw [fun x => p.arith_eq hq d (hp x)]
  exact p.weighted_tower c hs hd hm hg hB r hsub hr

end Moments.Legs

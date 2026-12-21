import Moments.Covers

noncomputable section
open Finset
namespace Moments.Covers

variable {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {q d g : ℕ} {Y : Γ → V → ℝ} (c : Covers s q d g Y)
    {C : ℝ} (hc : s.Count C) (hC : 0 ≤ C) (hs : SieveSize q g C d)

theorem count :
    (q-1:ℕ) * (Fintype.card Γ : ℝ) =
      2*av c.clean*(Fintype.card c.L:ℝ)*Fintype.card c.Ω := by
  have hn : (Fintype.card (c.L × c.Ω):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : q-1 = 2*(scaling c.K).card := by
    have he := (scaling_card c.kummer.odd).trans c.constants
    omega
  rw [hk, Nat.cast_mul,Nat.cast_ofNat]
  have he := c.kummer.mass c.binary c.classification
  rw [eq_div_iff hn,Fintype.card_prod,Nat.cast_mul] at he
  linarith

omit [Fintype Γ] in
theorem test_average {f : (V → ℝ) → ℝ}
    (hp : Price s ((d:ℝ)+1-2*g) f) :
    av (fun z : c.L × c.Ω => f (values (c.E z.1) z.2)) =
      av (fun y => f (signs (R:=c.R) y)) := by
  rw [av.product]
  symm
  conv => lhs; rw [← av.const (Ω:=c.L) (av _)]
  apply av.congr
  intro l
  exact (section_exact (c.E l) (c.spaces l).point hp).symm

include c hc hC hs

theorem inhabited : Nonempty Γ :=
  c.kummer.exists_character c.binary c.classification ((baseMass_pos _).trans_le (c.volume hc hC hs))

/-- Nonnegative polynomial comparison from the classification and evaluation data. -/
theorem comparison :
    Comparison s ((d:ℝ)+1-2*g) (baseMass C)⁻¹ Y (signs (R:=c.R)) where
  nonneg := inv_nonneg.mpr (baseMass_pos _).le
  bounded := c.bounded
  prod := reference s c.hr.odd c.hr.weight
  transfer := by
    intro f hp hf
    rw [← c.test_average hp, le_inv_mul_iff₀ (baseMass_pos C)]
    refine le_trans (mul_le_mul_of_nonneg_right (c.volume hc hC hs)
      (av.nonneg (fun y => hf (Y y)))) ?_
    exact c.kummer.compare c.binary c.classification
      ((baseMass_pos C).trans_le (c.volume hc hC hs))
      (fun z => f (values (c.E z.1) z.2)) (fun y => f (Y y))
      (fun z y h => congrArg f (c.symbol z y h)) (fun _ => hf _)

end Moments.Covers

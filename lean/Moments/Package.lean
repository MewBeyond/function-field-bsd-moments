import Moments.PassProduct
import Moments.Penalty
import Moments.Mark

noncomputable section
open Finset
namespace Moments

open Real

variable {V Γ : Type} [Fintype V]

/-- Local information available at every permitted cutoff. -/
structure AtCut (s : Sites V) (C E : ℝ) (d M : ℕ) (Y : Γ → V → ℝ)
    (W : Γ → ℝ) (c : Coeff V) : Prop where
  bounds : c.Sized s C
  support : ∀ v, M < s.deg v → c.lin v = 0 ∧ c.quad v = 0
  cost : c.cost ≤ E*log M + C
  envelope : ∀ a, W a ≤ exp ((∑ v, c.atSign v (Y a v)) + C*(d/M))

/-- This interface is constructed from the spectra before applying the comparison. -/
structure Input (s : Sites V) (C E : ℝ) (m d : ℕ) (Y : Γ → V → ℝ)
    (W : Γ → ℝ) (c : ℕ → Coeff V) : Prop where
  large : 1 ≤ C
  base : 0 < m
  count : s.Count C
  weight : ∀ a, 0 ≤ W a
  cuts : ∀ M, 0 < M → m ∣ M → M ≤ d → C*M ≤ d → AtCut s C E d M Y W (c M)

def allowance (C E : ℝ) := 2 * (262144*(C + |E|) + 2)

def cushion (m : ℕ) (C : ℝ) :=
  12 + C + C*exp C*(4*C) + 2*goodTax C (Sites.mass C m)

def coefficient (C E : ℝ) := 16384 * (C + |E|)

def threshold (m : ℕ) (C E r : ℝ) :=
  6 + C + Coeff.startCost m C r + failTax C (Sites.mass C m) * allowance C E

def reserve (C E : ℝ) := 1 + allowance C E

lemma allowance_ge {C : ℝ} (hC : 0 ≤ C) (E : ℝ) : 2 ≤ allowance C E := by
  unfold allowance; linarith [abs_nonneg E]

lemma coefficient_nonneg {C : ℝ} (hC : 0 ≤ C) (E : ℝ) : 0 ≤ coefficient C E := by
  unfold coefficient; positivity

lemma threshold_parts {m L : ℕ} {C E r : ℝ} (hC : 0 ≤ C)
    (hL : threshold m C E r ≤ L) :
    6 ≤ (L:ℝ) ∧ C ≤ L ∧ Coeff.startCost m C r ≤ L ∧
    failTax C (Sites.mass C m) * allowance C E ≤ L := by
  have hs : 0 ≤ Coeff.startCost m C r := by unfold Coeff.startCost; positivity
  have ht := mul_nonneg (failTax_pos C (Sites.mass C m)).le
    (show 0 ≤ allowance C E by linarith [allowance_ge hC E])
  unfold threshold at hL
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def anchor (c : Coeff V) (C : ℝ) (d M : ℕ) := c.center + C*(d/M) + 12

def account (s : Sites V) (c : Coeff V) (C : ℝ) (m M : ℕ) :=
  c.bill s C (s.below M) + 2*goodTax C (Sites.mass C m)

end Moments

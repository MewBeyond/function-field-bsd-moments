import Moments.Average
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

noncomputable section
open Finset
namespace Moments

def chi {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℝ :=
  (quadraticChar K x : ℤ)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma chi_vals {x : K} (h : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  unfold chi
  rcases quadraticChar_dichotomy h with a|a
  · left; simp [a]
  · right; simp [a]

lemma chi_abs (x : K) : |chi x| ≤ 1 := by
  by_cases h : x = 0
  · simp [h,chi]
  rcases chi_vals h with h|h <;> simp [h]

lemma sign_formula (hK : ringChar K ≠ 2) (g : ℝ → ℝ) :
    av (fun x : K => g (chi x)) =
    (Fintype.card K:ℝ)⁻¹*g 0 + (1-(Fintype.card K:ℝ)⁻¹)*((g 1 + g (-1))/2) := by
  let c := (g 1 + g (-1))/2
  let b := (g 1 - g (-1))/2
  have he (x : K) : g (chi x) = c + chi x*b + if x=0 then g 0-c else 0 := by
    by_cases h : x=0
    · simp [h,chi]
    rw [if_neg h]
    rcases chi_vals h with hx|hx <;> rw [hx] <;> unfold b c <;> ring
  have hs : ∑ x : K, chi x = 0 := by
    unfold chi
    exact_mod_cast quadraticChar_sum_zero hK
  unfold av
  simp_rw [he,sum_add_distrib, ← sum_mul,hs,sum_const,nsmul_eq_mul,card_univ]
  rw [sum_ite_eq' univ 0,if_pos (mem_univ _)]
  change _ = (Fintype.card K:ℝ)⁻¹*g 0 + (1-(Fintype.card K:ℝ)⁻¹)*c
  have hn : (Fintype.card K:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

def scaling (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  univ.filter fun x => quadraticChar K x = 1

lemma scaling_mem {x : K} : x ∈ scaling K ↔ x ≠ 0 ∧ IsSquare x := by
  simp only [scaling,mem_filter,mem_univ,true_and]
  by_cases h : x=0
  · simp [h]
  rw [quadraticChar_one_iff_isSquare h, and_iff_right h]

lemma scaling_card (hK : ringChar K ≠ 2) :
    2*(scaling K).card + 1 = Fintype.card K := by
  have hz := sign_formula hK (fun r => if r=1 then 1 else 0)
  have hk : (Fintype.card K:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp (x : K) : chi x = 1 ↔ quadraticChar K x = 1 := by
    simp [chi]
  simp only [hp, av.indicator] at hz
  norm_num at hz
  field_simp at hz
  unfold scaling
  exact_mod_cast (show (2:ℝ) * (#{x : K | quadraticChar K x = 1}:ℝ) + 1 = Fintype.card K by
    norm_num
    linarith)

end Moments

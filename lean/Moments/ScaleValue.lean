import Moments.Dominants

noncomputable section
open Finset
namespace Moments

open Real

def mainTerm {V : Type} [Fintype V] (s : Sites V) (z : V → ℝ)
    (C E U t : ℝ) (m d L k : ℕ) :=
  markedCost U k t * exp (E*log d + cushion m C + coefficient C E * L^4 + boost s C z t)

lemma mainTerm_nn {V : Type} [Fintype V] (s : Sites V) (z : V → ℝ)
    (C E : ℝ) {U : ℝ} (hu : 0 ≤ U) (t : ℝ) (m d L k : ℕ) :
    0 ≤ mainTerm s z C E U t m d L k :=
  mul_nonneg (markedCost_nn hu ..) (exp_pos _).le

lemma exp_spare {x : ℝ} (hx : 1 ≤ x) : exp (-(2*x^4)) ≤ 1/x^2 := by
  rw [exp_neg,← one_div]
  have h1 := one_le_pow₀ hx (n:=2)
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith [add_one_le_exp (2*x^4),sq_nonneg (x^2-1)]

namespace Run

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L J i j : ℕ} (h : Run s X Y c W C E D U m d L J)
variable [Nonempty Ω] {P t : ℝ} {k : ℕ} {z : V → ℝ} (b : Budget s z P t D C E k d L)

include h b

theorem final_value :
    av (fun x => passMajor s c C m d L J J (Y x) * dot univ z (Y x)^(2*k)) ≤
      mainTerm s z C E U t m d L k :=
  h.value b (h.prefix_ok le_rfl) (h.pay_charge b) h.final_exp

theorem failed_value {l : ℕ} (hi : i+1 ≤ J) (hl : l ≤ J) :
    av (fun x => failMajor s c C E m d L J i l (Y x) * dot univ z (Y x)^(2*k)) ≤
      mainTerm s z C E U t m d L k * (1/(width L J (i+1):ℝ)^2) := by
  have he₀ := h.fail_exp_bound hi
  rw [add_sub_assoc] at he₀
  refine (h.value b (h.failed_ok hi hl) (by linarith [b.space]) he₀).trans ?_
  have hx := h.grid.min_width (i+1)
  have hu := h.cmp.nonneg
  let x := (width L J (i+1):ℝ)
  have he : E*log d+cushion m C - 2*x^4 + boost s C z t ≤
      E*log d+cushion m C + coefficient C E*L^4 + boost s C z t + -(2*x^4) := by
    linarith [mul_nonneg (coefficient_nonneg h.nonneg E) (show 0 ≤ (L:ℝ)^4 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (markedCost_nn hu ..)) ?_
  rw [exp_add _ (-(2*x^4)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_spare (by linarith))
    (mainTerm_nn s z C E hu t m d L k)

end Run

end Moments

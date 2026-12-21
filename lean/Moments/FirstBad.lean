import Moments.ScaleValue

noncomputable section
open Finset
namespace Moments.Run

open Real

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L J i j : ℕ} (h : Run s X Y c W C E D U m d L J)
variable [Nonempty Ω] {P t : ℝ} {k : ℕ} {z : V → ℝ} (b : Budget s z P t D C E k d L)

include h b

lemma sum_cutoffs (hi : i ∈ range J) :
    ∑ l ∈ Icc (i+1) J, av (fun x =>
        failMajor s c C E m d L J i l (Y x) * dot univ z (Y x)^(2*k)) ≤
      mainTerm s z C E U t m d L k * (1/(width L J (i+1):ℝ)) := by
  have hm := mainTerm_nn s z C E h.cmp.nonneg t m d L k
  have hw : 0 < (width L J (i+1):ℝ) := by linarith [h.grid.min_width (i+1)]
  have hL : 0 < L := by exact_mod_cast (show (0:ℝ)<L by linarith [h.grid.large])
  have hx : i+1 ≤ J := mem_range.mp hi
  refine (sum_le_sum (fun l hl => h.failed_value b hx (mem_Icc.mp hl).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ((Icc (i+1) J).card:ℝ) ≤ width L J (i+1) by exact_mod_cast width_card hL hx)
    (by positivity))
  exact le_of_eq (by field_simp)

lemma sum_blocks :
    ∑ i ∈ range J, ∑ l ∈ Icc (i+1) J, av (fun x =>
        failMajor s c C E m d L J i l (Y x) * dot univ z (Y x)^(2*k)) ≤
      mainTerm s z C E U t m d L k * 2 := by
  refine (sum_le_sum (fun i hi => h.sum_cutoffs b hi)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mainTerm_nn s z C E h.cmp.nonneg t m d L k)
  have hg := h.grid.total_two (le_refl J)
  rw [sum_range_succ'] at hg
  exact le_trans (le_add_of_nonneg_right (by positivity)) hg

theorem integrated :
    av (fun x => W x * dot univ z (Y x)^(2*k)) ≤ 3 * mainTerm s z C E U t m d L k := by
  let R := fun x => dot univ z (Y x)^(2*k)
  let A := fun x => passMajor s c C m d L J J (Y x) * R x
  let B := fun i l x => failMajor s c C E m d L J i l (Y x) * R x
  have hp (x : Γ) : 0 ≤ R x := even_nonneg ..
  have hB (i l : ℕ) (x : Γ) : 0 ≤ B i l x := mul_nonneg (failMajor_nn ..) (hp x)
  have hv (x : Γ) : W x * R x ≤ A x + ∑ i ∈ range J, ∑ l ∈ Icc (i+1) J, B i l x := by
    rcases h.first_failure x with hu|⟨i,hi,l,hl,hu⟩
    · apply (mul_le_mul_of_nonneg_right hu (hp x)).trans
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sum_nonneg fun _ _ => hB ..))
    · apply le_add_of_nonneg_of_le (mul_nonneg (passMajor_nn ..) (hp x))
      apply (mul_le_mul_of_nonneg_right hu (hp x)).trans
      apply le_trans _ (single_le_sum (fun j _ => sum_nonneg fun r _ => hB j r x) hi)
      exact single_le_sum (fun r _ => hB i r x) hl
  refine (av.mono hv).trans ?_
  rw [av.add,av.sum _ (fun i x => ∑ l ∈ Icc (i+1) J, B i l x)]
  simp_rw [av.sum _ (B _)]
  apply (add_le_add (h.final_value b) (h.sum_blocks b)).trans
  exact le_of_eq (by ring)

end Moments.Run

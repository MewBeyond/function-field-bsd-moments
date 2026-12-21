import Moments.FirstBad

noncomputable section
open Finset
namespace Moments

open Real

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L k : ℕ} {P t : ℝ} {z : V → ℝ}

def front (m : ℕ) (C U : ℝ) := 6 * U * exp (cushion m C)

lemma front_nn (m : ℕ) (C : ℝ) {U : ℝ} (hU : 0 ≤ U) : 0 ≤ front m C U := by
  unfold front; positivity

/-- A reusable multiscale comparison with an overlapping linear statistic.
The exponent may have either sign. -/
theorem comparison_theorem (src : Input s C E m d Y W c)
    (cmp : Comparison s D U Y X) (b : Budget s z P t D C E k d L)
    (hl : threshold m C E s.r ≤ L) (hd : 1024*(m:ℝ)*L^4 ≤ d) :
    av (fun x => W x * dot univ z (Y x)^(2*k)) ≤
      front m C U * (d:ℝ)^E * powerCost k t *
        exp (coefficient C E * L^4 + boost s C z t) := by
  obtain ⟨J,hg⟩ := choose_grid src.base
    (threshold_parts (zero_le_one.trans src.large) hl).1 hd
  have h : Run s X Y c W C E D U m d L J := ⟨cmp,src,hg,hl⟩
  have hp : 0 < (d:ℝ) := by exact_mod_cast hg.large_d
  apply (h.integrated b).trans
  rw [front,mainTerm,markedCost,rpow_def_of_pos hp,mul_comm (log (d:ℝ)) E]
  simp only [exp_add]
  exact le_of_eq (by ring)

def FixedScale (m g : ℕ) (C E r : ℝ) (L : ℕ) : Prop :=
  threshold m C E r ≤ L ∧ 1 ≤ log (L:ℝ) ∧ 2*reserve C E ≤ log (L:ℝ) ∧ 4*g ≤ L

lemma fixed_scale (m g : ℕ) (C E r : ℝ) : ∃ L, FixedScale m g C E r L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (threshold m C E r) (max (exp (max 1 (2*reserve C E))) (4*g)))
  rw [max_lt_iff,max_lt_iff] at hL
  have he := log_lt_log (exp_pos _) hL.2.1
  rw [log_exp,max_lt_iff] at he
  exact ⟨L,hL.1.le,he.1.le,he.2.le,by exact_mod_cast hL.2.2.le⟩

def ordinaryCost (m L : ℕ) (C E U : ℝ) := front m C U * exp (coefficient C E * L^4)

theorem ordinary (src : Input s C E m d Y W c) {g : ℕ}
    (cmp : Comparison s ((d:ℝ)+1-2*g) U Y X)
    (hl : FixedScale m g C E s.r L) (hd : 1024*(m:ℝ)*L^4 ≤ d) :
    av W ≤ ordinaryCost m L C E U * (d:ℝ)^E := by
  have hL := (threshold_parts (zero_le_one.trans src.large) hl.1).1
  have he : 4*g ≤ d := by
    have hn := fourth_dom (show 1 ≤ (L:ℝ) by linarith)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast src.base
    apply hl.2.2.2.trans
    exact_mod_cast (show (L:ℝ) ≤ d by nlinarith)
  have hb : Budget s (fun _ => 0) 0 1 ((d:ℝ)+1-2*g) C E 0 d L := by
    refine ⟨fun _ _ => rfl,le_rfl,zero_lt_one,?_⟩
    have hh : reserve C E*((d:ℝ)/log L) ≤ (d:ℝ)/2 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by linarith [hl.2.1]) (by norm_num)]
      nlinarith [hl.2.2.1]
    have hh' : 4*(g:ℝ) ≤ d := by exact_mod_cast he
    norm_num
    linarith
  have hf := comparison_theorem src cmp hb hl.1 hd
  simp [powerCost,boost,overlap,energy] at hf
  refine hf.trans ?_
  unfold ordinaryCost
  exact le_of_eq (by ring)

end Moments

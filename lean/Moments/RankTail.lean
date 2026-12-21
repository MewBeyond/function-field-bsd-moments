import Moments.Loss
import Moments.WeightedTower

noncomputable section
open Finset
namespace Moments

open Real

def noWeights : Legs Empty :=
  ⟨Empty.elim,fun i => i.elim,Empty.elim,fun i => i.elim,Empty.elim⟩

def noShapes : Shapes Empty :=
  ⟨Empty.elim,Empty.elim,Empty.elim⟩

lemma no_exponent : noWeights.exponent noShapes = 0 := by simp [Legs.exponent]

def probability {Γ : Type} [Fintype Γ] (r : Γ → ℕ → ℕ) (R : ℝ) :=
  (#{x | R ≤ tower (r x)}:ℝ) / Fintype.card Γ

lemma unweighted {Γ : Type} [Fintype Γ] (r : Γ → ℕ → ℕ) (R : ℝ) (d : ℕ) :
    weighted (fun _ => noWeights.moment d Empty.elim) r R = probability r R := by
  simp only [weighted,Legs.moment,sum_of_isEmpty,prod_of_isEmpty,exp_zero,mul_one,tail]
  exact av.indicator _

variable {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {q d G L : ℕ} {Y : Γ → V → ℝ}
    {F : V → Spectrum} {u : Γ → Spectrum} {B g R ε : ℝ}

def singleParams (q G : ℕ) (hg : 1 ≤ g) (hB : 0 ≤ B) :=
  noWeights.parameters q G B noShapes hg hB

theorem full_probability (c : Covers s q d G Y) (hm : Monitor s Y F u g B d)
    (hd : noWeights.Conditions q G B noShapes d L) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) (hr : 2 ≤ R) :
    probability r R ≤ (singleParams q G hg hB).factor (baseMass B)⁻¹ L *
      decay g (singleParams q G hg hB).fee R := by
  have hs : Spectral s Y (fun i : Empty => i.elim) (fun _ => Empty.elim) noShapes B d :=
    ⟨hB,hm.count,fun _ i => i.elim,fun i => i.elim,fun _ i => i.elim,
      fun i => i.elim,fun i => i.elim,fun i => i.elim⟩
  have hv := noWeights.weighted_tower c hs hd hm hg hB r hsub hr
  rw [unweighted,no_exponent,rpow_zero,mul_one] at hv
  exact hv

theorem rank_tail (c : Covers s q d G Y) (hm : Monitor s Y F u g B d)
    (hd : noWeights.Conditions q G B noShapes d L) (hg : 1 ≤ g) (hB : 0 ≤ B)
    (r : Γ → ℕ → ℕ) (hsub : ∀ x, Below (r x) (u x)) (hr : 2 ≤ R)
    (he : 0 < ε) :
    probability r R ≤ (singleParams q G hg hB).factor (baseMass B)⁻¹ L *
      relax g (singleParams q G hg hB).fee ε * fine g ε R := by
  apply (full_probability c hm hd hg hB r hsub hr).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_relax (zero_lt_one.trans_le hg) _ he hr)
    (Params.factor_nn _ (inv_nonneg.mpr (baseMass_pos B).le) _)

end Moments

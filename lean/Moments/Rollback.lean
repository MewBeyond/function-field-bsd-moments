import Moments.Run

noncomputable section
open Finset
namespace Moments

open Real
variable {V : Type} [Fintype V]

def passMajor (s : Sites V) (c : ℕ → Coeff V) (C : ℝ) (m d L J j : ℕ)
    (x : V → ℝ) :=
  exp (anchor (c (cut m j)) C d (cut m j)) * (c (cut m j)).prefixPoly s m L J j x

def failedPoly (s : Sites V) (c : ℕ → Coeff V) (C E : ℝ) (m L J i l : ℕ)
    (x : V → ℝ) :=
  (c (cut m i)).prefixPoly s m L J i x *
    failure (c (cut m l)) (s.slice m (i+1)) (width L J (i+1))
      (extra (allowance C E) L (width L J (i+1))) x

def failMajor (s : Sites V) (c : ℕ → Coeff V) (C E : ℝ) (m d L J i l : ℕ)
    (x : V → ℝ) :=
  exp (anchor (c (cut m i)) C d (cut m i)) * failedPoly s c C E m L J i l x

lemma passMajor_nn (s : Sites V) (c : ℕ → Coeff V) (C : ℝ) (m d L J j : ℕ)
    (x : V → ℝ) : 0 ≤ passMajor s c C m d L J j x :=
  mul_nonneg (exp_pos _).le (Coeff.prefix_nn ..)

lemma failMajor_nn (s : Sites V) (c : ℕ → Coeff V) (C E : ℝ) (m d L J i l : ℕ)
    (x : V → ℝ) : 0 ≤ failMajor s c C E m d L J i l x :=
  mul_nonneg (exp_pos _).le (mul_nonneg (Coeff.prefix_nn ..) (even_nonneg ..))

namespace Run

variable {V Ω Γ : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Γ]
    {s : Sites V} {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {c : ℕ → Coeff V} {W : Γ → ℝ}
    {C E D U : ℝ} {m d L J i j : ℕ} (h : Run s X Y c W C E D U m d L J)

include h

lemma pass_at (a : Γ) (hj : j ≤ J)
    (hp : ∀ i ≤ j, (c (cut m j)).Passes s m L J i (Y a)) :
    W a ≤ passMajor s c C m d L J j (Y a) := by
  have hd := h.cut_info hj
  refine (hd.envelope a).trans ?_
  rw [Coeff.separate_constant _ s _ hd.support]
  unfold passMajor anchor
  rw [show ∀ u v w : ℝ, u + v + w = (u+w) + v by intros; ring,
    exp_add,exp_add _ 12,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Coeff.pass_product h.grid hj hp) (exp_pos _).le

theorem first_failure (a : Γ) :
    W a ≤ passMajor s c C m d L J J (Y a) ∨
      ∃ i ∈ range J, ∃ l ∈ Icc (i+1) J, W a ≤ failMajor s c C E m d L J i l (Y a) := by
  classical
  let bad := fun i => ∃ l ∈ Icc i J, ¬(c (cut m l)).Passes s m L J i (Y a)
  by_cases hb : ∃ i, bad i
  · right
    obtain ⟨l,hl,hf⟩ := Nat.find_spec hb
    have hz : Nat.find hb ≠ 0 := by
      intro he
      rw [he] at hf
      exact hf (h.initial_pass a (mem_Icc.mp hl).2)
    let n := Nat.find hb - 1
    have he : Nat.find hb = n+1 := by unfold n; omega
    rw [he] at hl hf
    have hi : n < J := (mem_Icc.mp hl).1.trans (mem_Icc.mp hl).2
    refine ⟨n,mem_range.mpr hi,l,hl,?_⟩
    have hp : ∀ i ≤ n, (c (cut m n)).Passes s m L J i (Y a) := by
      intro i h₁
      by_contra h₂
      exact Nat.find_min hb (show i < Nat.find hb by omega) ⟨n,mem_Icc.mpr ⟨h₁,hi.le⟩,h₂⟩
    refine (h.pass_at a hi.le hp).trans ?_
    unfold failMajor failedPoly passMajor
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (passMajor_nn ..)
      (failure_ge (by linarith [h.grid.min_width (n+1)]) (lt_of_not_ge hf))
  · left
    exact h.pass_at a le_rfl fun i hi => Classical.byContradiction fun hf => hb ⟨i,J,mem_Icc.mpr ⟨hi,le_rfl⟩,hf⟩

end Run

end Moments

import Moments.PhaseMultiplicity

noncomputable section
open Finset
namespace Moments.Cyclic

variable {B : Type} [Fintype B]

def upper (f : B → B → ℕ) (i j : B) :=
  if Fintype.equivFin B i < Fintype.equivFin B j then f i j else 0

def symmetric (f : B → B → ℕ) (s : B → ℕ) :=
  (∑ i, s i) + ∑ i, ∑ j, upper f i j

lemma upper_split (f : B → B → ℕ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, upper f i j) + ∑ i, f i i := by
  classical
  have he (i j : B) :
      f i j = upper f i j + upper f j i + if i = j then f i i else 0 := by
    rcases lt_trichotomy (Fintype.equivFin B i) (Fintype.equivFin B j) with h | h | h
    · have hn : i ≠ j := fun h1 => h.ne (congrArg _ h1)
      simp [upper,h,h.asymm,hn]
    · have ht := (Fintype.equivFin B).injective h
      subst j
      simp [upper]
    · have hn : i ≠ j := fun h1 => h.ne (congrArg _ h1.symm)
      simp [upper,h,h.asymm,hn,hf i j]
  conv => lhs; arg 2; ext i; arg 2; ext j; rw [he]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,two_mul]
  rw [sum_comm (f:=fun i j => upper f j i)]

theorem symmetric_square (f : B → B → ℕ) (s t : B → ℕ)
    (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = s i + t i) :
    (symmetric f s : ℝ) = ((∑ i, ∑ j, (f i j:ℝ)) + ∑ i, ((s i:ℝ)-t i))/2 := by
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (upper_split f hf)
  simp_rw [hd] at he
  push_cast at he
  unfold symmetric
  push_cast
  rw [sum_add_distrib] at he
  rw [he, sum_sub_distrib]
  ring

end Moments.Cyclic

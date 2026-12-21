import Moments.Sign
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open Finset
namespace Moments.Obstruction

open Polynomial

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] {n : ℕ}

def fixed (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset K :=
  {x : K | x^(3^n) = x}

omit [CharP K 3] in
lemma fixed_le (hn : 0 < n) : #(fixed K n) ≤ 3^n := by
  have he := Nat.one_lt_pow hn.ne' (show 1 < 3 by norm_num)
  refine (card_le_degree_of_subset_roots (p:=(X^(3^n)-X : K[X])) ?_).trans_eq
    (FiniteField.X_pow_card_sub_X_natDegree_eq K he)
  intro x hx
  rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K he),IsRoot.def,eval_sub,eval_pow,eval_X]
  exact sub_eq_zero.mpr (mem_filter.mp hx).2

omit [DecidableEq K] [CharP K 3] in
lemma frob2 (hK : Fintype.card K = (3^n)^2) (x : K) : (x^(3^n))^(3^n) = x := by
  rw [← pow_mul,← sq,← hK,FiniteField.pow_card]

omit [DecidableEq K] in
lemma flip (hK : Fintype.card K = (3^n)^2) (x : K) :
    (x^(3^n)-x)^(3^n) = -(x^(3^n)-x) := by
  rw [sub_pow_char_pow _ _ n, frob2 hK,neg_sub]

omit [DecidableEq K] in
lemma trace_fixed (hK : Fintype.card K = (3^n)^2) (x : K) :
    (x^(3^n)+x)^(3^n) = x^(3^n)+x := by
  rw [add_pow_char_pow _ _ 3 n,frob2 hK,add_comm]

lemma fixed_card (hn : 0 < n) (hK : Fintype.card K = (3^n)^2) :
    #(fixed K n) = 3^n := by
  have hl : #(fixed K n) ≤ 3^n := fixed_le hn
  have he : 1 < 3^n := Nat.one_lt_pow hn.ne' (by norm_num)
  have hu : ∃ u : K, u^(3^n) ≠ u := by
    by_contra! h
    have hz : fixed K n = univ := by ext x; simp [fixed,h]
    rw [hz,card_univ,hK] at hl
    nlinarith
  obtain ⟨u,hu⟩ := hu
  let z := u^(3^n)-u
  have hz : z ≠ 0 := sub_ne_zero.mpr hu
  let f := fun x : K => (x^(3^n)+x,(x^(3^n)-x)/z)
  have hm : Set.MapsTo f (↑(univ:Finset K)) ↑(fixed K n ×ˢ fixed K n) := by
    intro x _
    change f x ∈ fixed K n ×ˢ fixed K n
    have hv : ((x^(3^n)-x)/z)^(3^n) = (x^(3^n)-x)/z := by
      unfold z
      rw [div_pow,flip hK x,flip hK u,neg_div_neg_eq]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,trace_fixed hK x⟩,
      mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    have h₁ : x^(3^n)+x = y^(3^n)+y := congrArg Prod.fst h
    have h₂ : x^(3^n)-x = y^(3^n)-y := (div_left_inj' hz).mp (congrArg Prod.snd h)
    have h2 : (2:K) ≠ 0 := by
      haveI : Fact (2 < 3) := ⟨by norm_num⟩
      have h3 : (-1:K) ≠ 1 := CharP.neg_one_ne_one K 3
      exact fun he => h3 (by linear_combination -he)
    apply mul_left_cancel₀ h2
    linear_combination h₁ - h₂
  have h0 := card_le_card_of_injOn f hm hi.injOn
  rw [card_univ,hK,card_product] at h0
  nlinarith

end Moments.Obstruction

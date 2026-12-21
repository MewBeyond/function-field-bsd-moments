import Moments.FrobeniusFixed

noncomputable section
open Finset
namespace Moments.Obstruction

lemma sign_flip {R : Type} [CommRing R] (n : ℕ) :
    (-1:R)^((3^n+1)/2) = -((-1)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ho : Odd (3^n) := (by decide : Odd 3).pow
    have he : (3^(n+1)+1)/2 = (3^n+1)/2 + 3^n := by
      rw [pow_succ]
      omega
    rw [he,pow_add,ho.neg_one_pow,ih,pow_succ]
    ring

lemma half_order {q : ℕ} (ho : Odd q) :
    q^2/2 = (q-1)*((q+1)/2) := by
  obtain ⟨k,rfl⟩ := ho
  rw [Nat.add_sub_cancel,show (2*k+1+1)/2 = k+1 by omega]
  rw [show (2*k+1)^2 = 2*(2*k*(k+1))+1 by ring]
  omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] {n : ℕ}

omit [DecidableEq K] in
lemma line_power (hK : Fintype.card K = (3^n)^2) {x : K} (hx : x^(3^n) ≠ x) :
    (x^(3^n)-x)^(Fintype.card K/2) = -((-1:K)^n) := by
  have hq : 0 < 3^n := by positivity
  have he : (x^(3^n)-x)^(3^n-1) = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    rw [← pow_succ,Nat.sub_add_cancel hq,flip hK,neg_one_mul]
  rw [hK,half_order (show Odd (3^n) from (by decide : Odd 3).pow),pow_mul,he,sign_flip]

theorem value (hK : Fintype.card K = (3^n)^2) (x : K) :
    chi (x^(3^n)-x) = if x^(3^n) = x then 0 else -((-1:ℝ)^n) := by
  by_cases hx : x^(3^n) = x
  · simp [hx,chi]
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  haveI : Fact (2 < 3) := ⟨by norm_num⟩
  have h3 : (-1:K) ≠ 1 := CharP.neg_one_ne_one K 3
  rw [if_neg hx,chi,quadraticChar_eq_pow_of_char_ne_two hc (sub_ne_zero.mpr hx),
    line_power hK hx]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow,h3]
  · simp [h.neg_one_pow]

theorem character_sum (hn : 0 < n) (hK : Fintype.card K = (3^n)^2) :
    ∑ x : K, chi (x^(3^n)-x) = -((-1:ℝ)^n) * (3^n) * (3^n-1) := by
  have h1 (x : K) : chi (x^(3^n)-x) =
      -((-1:ℝ)^n) * (1 - if x^(3^n) = x then (1:ℝ) else 0) := by
    rw [value hK]
    split <;> ring
  simp_rw [h1]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hK,sum_boole,
    show #{x : K | x^(3^n) = x} = 3^n from fixed_card hn hK]
  push_cast
  ring

theorem cover_points (hn : 0 < n) (hK : Fintype.card K = (3^n)^2) :
    1 + (∑ x : K, (#{y : K | y^2 = x^(3^n)-x}:ℝ)) =
      (3^n:ℝ)^2 + 1 - (-1)^n * (3^n) * (3^n-1) := by
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have he (x : K) : (#{y : K | y^2 = x^(3^n)-x}:ℝ) = 1+chi (x^(3^n)-x) := by
    unfold chi
    have hh := quadraticChar_card_sqrts hc (x^(3^n)-x)
    rw [add_comm]
    norm_cast
    simpa using hh
  simp_rw [he]
  rw [sum_add_distrib,character_sum hn hK,sum_const,nsmul_eq_mul,card_univ,hK]
  push_cast
  ring

end Moments.Obstruction

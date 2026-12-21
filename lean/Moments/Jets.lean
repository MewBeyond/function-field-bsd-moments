import Moments.Sieve

noncomputable section
open Finset
namespace Moments

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [AddCommGroup Ω]
  {R : V → Type} [∀ v, Fintype (R v)] [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]
  {s : Sites V} {q d g : ℕ}

structure Residue (s : Sites V) (R : V → Type) [∀ v, Fintype (R v)] [∀ v, Field (R v)]
    (q : ℕ) : Prop where
  odd : ∀ v, ringChar (R v) ≠ 2
  size : ∀ v, Fintype.card (R v) = q ^ s.deg v
  rate : (q:ℝ)*s.r^2 = 1

omit [Fintype V] [DecidableEq V] [∀ v, DecidableEq (R v)] in
lemma Residue.weight (h : Residue s R q) (v : V) :
    (Fintype.card (R v):ℝ)⁻¹ = s.w v^2 := by
  rw [h.size, Nat.cast_pow, Sites.w, ← pow_mul, mul_comm (s.deg v), pow_mul, ← inv_pow]
  exact congrArg (· ^ s.deg v) (inv_eq_of_mul_eq_one_right h.rate)

/-- The dimensions and surjections used for a single space of sections. -/
structure RiemannRoch (s : Sites V) (q d g : ℕ)
    (E : ∀ v, Ω →+ R v) (J : ∀ v, Ω →+ R v × R v) : Prop where
  sections : Fintype.card Ω = q^(d+1-g)
  zeros : ∀ v, 2*s.deg v ≤ d →
    #{x | J v x = 0} ≤ q^(d+1-2*s.deg v)
  point : ∀ t, ∑ v ∈ t, (s.deg v:ℝ) ≤ (d:ℝ)+1-2*g → Onto E t
  jet : ∀ t, 2*∑ v ∈ t, (s.deg v:ℝ) ≤ (d:ℝ)+1-2*g → Onto J t

variable {E : ∀ v, Ω →+ R v} {J : ∀ v, Ω →+ R v × R v}

def passes (J : ∀ v, Ω →+ R v × R v) (t : Finset V) (x : Ω) : ℝ :=
  if ∀ v ∈ t, J v x ≠ 0 then 1 else 0

lemma small_exact (hr : Residue s R q) (t : Finset V) (h : Onto J t) :
    av (passes J t) = ∏ v ∈ t, (1-(s.w v^2)^2) := by
  let f : ∀ v, R v × R v → ℝ := fun _ x => if x ≠ 0 then 1 else 0
  have he (v : V) : av (f v) = 1 - (s.w v^2)^2 := by
    have h1 (x : R v × R v) : f v x = 1 - (if x=0 then 1 else 0) := by
      by_cases h : x=0 <;> simp [f,h]
    rw [show f v = _ from funext h1]
    rw [av.sub, av.const]
    simp [av,Fintype.card_prod,← hr.weight, sq]
  simp_rw [← he]
  rw [← joint_counts J t h f]
  exact av.congr fun x => by simp only [passes,f,prod_boole]; split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma jet_loss (hr : Residue s R q) (h : RiemannRoch s q d g E J)
    (hg : g ≤ d+1) (v : V) (hv : 2*s.deg v ≤ d) :
    av (fun x => if J v x = 0 then 1 else 0) ≤ q^g*(s.w v^2)^2 := by
  rw [av.indicator,← hr.weight, inv_pow, ← div_eq_mul_inv]
  have hn : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < (Fintype.card (R v):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hn (by positivity)]
  exact_mod_cast (show #{x | J v x = 0} * (Fintype.card (R v))^2 ≤
      q^g * Fintype.card Ω from calc
    _ ≤ _ := Nat.mul_le_mul_right _ (h.zeros v hv)
    _ = _ := by
      rw [hr.size,h.sections,← pow_mul, Nat.mul_comm (s.deg v),Nat.pow_sub_mul_pow _ (by omega),
        ← pow_add,Nat.add_sub_of_le hg])

end Moments

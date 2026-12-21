import Moments.Cyclotomic

noncomputable section
open Finset
namespace Moments.Cyclic

open Polynomial

variable {a b : ℕ} {α : ℂ}

def pairCount (a b : ℕ) (α : ℂ) :=
  #{z ∈ phases a ×ˢ phases b | α*(z.1*z.2) = 1}

def fixedCount (a : ℕ) (α : ℂ) :=
  #{x ∈ phases a | α*x^2 = 1}

lemma pair_fibre (ha : 0 < a) (hb : 0 < b) (hα : α ≠ 0) :
    pairCount a b α = #(fibre a b ((α⁻¹)^b)) := by
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hz
    simp only [mem_filter,mem_product] at hz
    have hy := (mem_nthRootsFinset hb (1:ℂ)).mp hz.1.2
    exact mem_filter.mpr ⟨hz.1.1,by rw [inv_eq_of_mul_eq_one_right hz.2,mul_pow,hy,mul_one]⟩
  · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' h
    change x = x' at h
    subst x'
    simp only [mem_filter,mem_product] at hz hz'
    have hx : x ≠ 0 := by
      have he := (mem_nthRootsFinset ha (1:ℂ)).mp hz.1.1
      exact fun h0 => by simp [h0,zero_pow ha.ne'] at he
    have he : x*y = x*y' :=
      (eq_inv_of_mul_eq_one_right hz.2).trans (inv_eq_of_mul_eq_one_right hz'.2)
    rw [mul_left_cancel₀ hx he]
  · intro x hx
    rw [fibre,mem_filter] at hx
    have hx0 : x ≠ 0 := by
      have he := (mem_nthRootsFinset ha (1:ℂ)).mp hx.1
      exact fun h0 => by simp [h0,zero_pow ha.ne'] at he
    refine ⟨(x,α⁻¹/x),?_,rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx.1,?_⟩,?_⟩
    · rw [phases,mem_nthRootsFinset hb,div_pow,← hx.2,div_self (pow_ne_zero _ hx0)]
    · exact (mul_eq_one_iff_inv_eq₀ hα).mpr (mul_div_cancel₀ _ hx0).symm

theorem pair_count (ha : 0 < a) (hb : 0 < b) (hα : α ≠ 0) :
    pairCount a b α = if α^(a.lcm b) = 1 then a.gcd b else 0 := by
  have he : b * (a/a.gcd b) = a.lcm b := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left a b),mul_comm b a,
      ← Nat.gcd_mul_lcm, Nat.mul_div_right _ (Nat.gcd_pos_of_pos_left b ha)]
  rw [pair_fibre ha hb hα,power_fibre ha hb,← pow_mul,he,inv_pow]
  simp only [inv_eq_one]

theorem fixed_count (ha : 0 < a) (hα : α ≠ 0) :
    fixedCount a α = if α^(step a) = 1 then a.gcd 2 else 0 := by
  have he : fixedCount a α = #(fibre a 2 α⁻¹) := by
    unfold fixedCount fibre
    congr 1
    ext x
    rw [mem_filter,mem_filter,mul_eq_one_iff_inv_eq₀ hα,eq_comm (a:=α⁻¹)]
  rw [he,power_fibre ha (by norm_num),inv_pow,step]
  simp only [inv_eq_one]

end Moments.Cyclic

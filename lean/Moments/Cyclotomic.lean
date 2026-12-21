import Moments.Legs
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Finset
namespace Moments.Cyclic

open Polynomial

def phases (n : ℕ) := nthRootsFinset n (1:ℂ)

lemma phases_card {n : ℕ} (hn : 0 < n) : #(phases n) = n :=
  (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

lemma roots_card {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    #(nthRootsFinset n w) = n := by
  let u := Complex.exp (Complex.log w / n)
  have hu : u^n = w := by
    unfold u
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hn.ne'),Complex.exp_log hw]
  have h0 : u ≠ 0 := Complex.exp_ne_zero _
  refine Eq.trans ?_ (phases_card hn)
  apply card_bij (fun z _ => z/u)
  · intro z hz
    rw [phases,mem_nthRootsFinset hn,div_pow,hu,(mem_nthRootsFinset hn w).mp hz,div_self hw]
  · intro y _ z _ he
    exact (div_left_inj' h0).mp he
  · intro z hz
    refine ⟨z*u,?_,mul_div_cancel_right₀ z h0⟩
    rw [mem_nthRootsFinset hn,mul_pow,(mem_nthRootsFinset hn (1:ℂ)).mp hz,one_mul,hu]

lemma inverse_index {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (h : Nat.Coprime s r) :
    ∃ v t : ℕ, s*v = 1+r*t := by
  by_cases h1 : r = 1
  · subst r
    exact ⟨1,s-1,by rw [mul_one,one_mul]; omega⟩
  obtain ⟨v,hv⟩ := Nat.exists_mul_emod_eq_one_of_coprime h (show 1 < r by omega)
  exact ⟨v,s*v/r, by rw [← hv]; exact (Nat.mod_add_div ..).symm⟩

def fibre (a b : ℕ) (w : ℂ) := (phases a).filter fun ζ => ζ^b = w

lemma reduced_fibre {g r s : ℕ} (hg : 0 < g) (hr : 0 < r) (hs : 0 < s)
    (h : s.Coprime r) (w : ℂ) :
    #(fibre (g*r) (g*s) w) = if w^r = 1 then g else 0 := by
  have ha := Nat.mul_pos hg hr
  by_cases he : w^r = 1
  · obtain ⟨v,t,hv⟩ := inverse_index hr hs h
    have hw : w ≠ 0 := fun h0 => by simp [h0,zero_pow hr.ne'] at he
    have hu (z : ℂ) (hz : z^r = 1) : (z^s)^v = z := by
      rw [← pow_mul,hv,pow_add,pow_one,pow_mul,hz,one_pow,mul_one]
    have hf : fibre (g*r) (g*s) w = nthRootsFinset g (w^v) := by
      ext z
      rw [fibre,mem_filter,phases,mem_nthRootsFinset ha,mem_nthRootsFinset hg,
        pow_mul,pow_mul]
      constructor
      · rintro ⟨h1,h2⟩
        exact (hu _ h1).symm.trans (congrArg (· ^ v) h2)
      · intro hz
        rw [hz,← pow_mul,mul_comm v r,pow_mul,he,one_pow,← pow_mul,mul_comm v s,pow_mul,hu w he]
        exact ⟨rfl,rfl⟩
    rw [hf,if_pos he,roots_card hg (pow_ne_zero _ hw)]
  · rw [if_neg he,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    rw [fibre,mem_filter,phases,mem_nthRootsFinset ha,pow_mul,pow_mul] at hz
    exact he (by rw [← hz.2,← pow_mul,mul_comm s r,pow_mul,hz.1,one_pow])

theorem power_fibre {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    #(fibre a b w) = if w^(a/a.gcd b) = 1 then a.gcd b else 0 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have he := reduced_fibre hg
    (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg)
    (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg)
    (Nat.coprime_div_gcd_div_gcd hg).symm w
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)] at he
  exact he

end Moments.Cyclic

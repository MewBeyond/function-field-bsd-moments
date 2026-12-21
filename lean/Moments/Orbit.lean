import Moments.Sign

noncomputable section
open Finset
namespace Moments

/-- Kummer classification before counting. The relation is defined only for good sections. -/
structure Orbits {T Γ K : Type} [Field K] [Fintype K] [DecidableEq K]
    (act : K → T → T) (rel : T → Γ → Prop) : Prop where
  odd : ringChar K ≠ 2
  onto : ∀ y, ∃ t, rel t y
  unique : ∀ t y z, rel t y → rel t z → y = z
  free : ∀ t y, rel t y → Function.Injective (fun a : K => act a t)
  same : ∀ t y, rel t y → ∀ z, (rel z y ↔ ∃ a, (a ≠ 0 ∧ IsSquare a) ∧ act a t = z)

namespace Orbits

variable {T Γ K : Type} [Fintype T] [Fintype Γ] [Field K] [Fintype K] [DecidableEq K]
    {act : K → T → T} {rel : T → Γ → Prop} (h : Orbits act rel)

include h

omit [Fintype Γ] in
theorem multiplicity [∀ t y, Decidable (rel t y)] (y : Γ) :
    #{t | rel t y} = (scaling K).card ∧
    2*#{t | rel t y} + 1 = Fintype.card K := by
  classical
  obtain ⟨t,ht⟩ := h.onto y
  have he : ({z | rel z y} : Finset T) = (scaling K).image (fun a => act a t) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_image,scaling_mem,h.same t y ht]
  rw [he,card_image_of_injective _ (h.free t y ht)]
  exact ⟨rfl,scaling_card h.odd⟩

theorem sum_formula (G : T → ℝ) (hG : ∀ t, G t = 0 ∨ G t = 1)
    (hR : ∀ t, G t = 1 ↔ ∃ y, rel t y)
    (f : T → ℝ) (g : Γ → ℝ) (hc : ∀ t y, rel t y → f t = g y) :
    ∑ t, G t * f t = (scaling K).card * ∑ y, g y := by
  classical
  have he (t : T) : G t * f t = ∑ y, if rel t y then g y else 0 := by
    by_cases hm : G t = 1
    · obtain ⟨z,hz⟩ := (hR t).mp hm
      rw [sum_eq_single z,if_pos hz,hm,one_mul,hc t z hz]
      · intro y _ hy
        exact if_neg fun h' => hy (h.unique t y z h' hz)
      · simp
    · have hn := mt (hR t).mpr hm
      push Not at hn
      simp [hn,(hG t).resolve_right hm]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,nsmul_eq_mul,(h.multiplicity y).1]

end Orbits

namespace Orbits

variable {T Γ K : Type} [Fintype T] [Fintype Γ] [Field K] [Fintype K] [DecidableEq K]
    {act : K → T → T} {rel : T → Γ → Prop} (h : Orbits act rel)
    {G : T → ℝ} (hG : ∀ t, G t = 0 ∨ G t = 1) (hR : ∀ t, G t = 1 ↔ ∃ y, rel t y)

include h hG hR

theorem mass :
    av G = (scaling K).card * (Fintype.card Γ:ℝ) / Fintype.card T := by
  simpa [av] using congrArg (· / (Fintype.card T:ℝ))
    (h.sum_formula G hG hR (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl))

theorem exists_character (hpos : 0 < av G) : Nonempty Γ := by
  rw [h.mass hG hR] at hpos
  rw [← Fintype.card_pos_iff]
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at hpos

theorem compare (hpos : 0 < av G)
    (f : T → ℝ) (g : Γ → ℝ) (hc : ∀ t y, rel t y → f t = g y) (hp : ∀ t, 0 ≤ f t) :
    av G * av g ≤ av f := by
  haveI := h.exists_character hG hR hpos
  have hn : 0 < (Fintype.card Γ:ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ = av (fun t => G t * f t) := by
      rw [h.mass hG hR,av,av,h.sum_formula G hG hR f g hc]
      rw [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ hn.ne']
    _ ≤ _ := av.mono fun t => mul_le_of_le_one_left (hp t)
      (by rcases hG t with ht|ht <;> simp [ht])

end Orbits

end Moments

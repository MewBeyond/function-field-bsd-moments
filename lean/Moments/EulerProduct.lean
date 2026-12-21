import Moments.Transfer

noncomputable section
open Finset
namespace Moments.Sites

open Real Filter Topology

variable {V : Type} [Fintype V]

def jetProduct (s : Sites V) (b : ℕ) : ℝ :=
  ∏ v ∈ s.below b, (1 - (s.w v^2)^2)

lemma jet_antitone (s : Sites V) : Antitone s.jetProduct := by
  classical
  intro b a hb
  have ht : s.below b ⊆ s.below a :=
    fun _ hv => s.in_below.mpr ((s.in_below.mp hv).trans hb)
  have hp (v : V) : 0 ≤ 1 - (s.w v^2)^2 := (exp_pos _).le.trans (s.keep_one v)
  unfold jetProduct
  rw [← prod_sdiff ht]
  exact mul_le_of_le_one_left (prod_nonneg (fun v _ => hp v))
    (prod_le_one (fun v _ => hp v) fun v _ => sub_le_self _ (sq_nonneg _))

/-- Compatibility of finite lists of closed points of one curve, ordered by degree. -/
def Profile (C : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ a : ℕ, ∃ (V : Type) (_ : Fintype V) (s : Sites V),
    s.Count C ∧ ∀ b ≤ a, s.jetProduct b = ρ b

variable {C : ℝ} {ρ : ℕ → ℝ}

theorem product_limit (h : Profile C ρ) (hC : 0 ≤ C) :
    Tendsto ρ atTop (𝓝 (⨅ b, ρ b)) ∧ exp (-(8*C)) ≤ ⨅ b, ρ b := by
  have h1 (b : ℕ) : exp (-(8*C)) ≤ ρ b := by
    obtain ⟨V',ft,s,hc,he⟩ := h b
    rw [← he b le_rfl]
    exact s.product_density hc hC b
  refine ⟨tendsto_atTop_ciInf ?_ ⟨exp (-(8*C)),?_⟩,le_ciInf h1⟩
  · intro a b hab
    obtain ⟨V',ft,s,_,he⟩ := h b
    rw [← he a hab,← he b le_rfl]
    exact s.jet_antitone hab
  · rintro _ ⟨x,rfl⟩
    exact h1 x

end Moments.Sites

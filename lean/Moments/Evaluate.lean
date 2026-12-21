import Moments.ProductLaw

noncomputable section
open Finset
namespace Moments

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω] [AddCommGroup Ω]
  {R : V → Type} [∀ v, Fintype (R v)] [∀ v, AddCommGroup (R v)]

/-- Surjectivity on the indicated subscheme. -/
def Onto (E : ∀ v, Ω →+ R v) (t : Finset V) :=
  ∀ y : ∀ v, R v, ∃ x, ∀ v ∈ t, E v x = y v

/-- Translation in the source followed by translation in the target. -/
theorem evaluation (E : ∀ v, Ω →+ R v) (t : Finset V) (h : Onto E t)
    {f : ((v : V) → R v) → ℝ} (hf : Uses t f) :
    av (fun x => f (fun v => E v x)) = av f := by
  let F := fun (y : ∀ v, R v) (x : Ω) => f (fun v => y v + E v x)
  have h1 (y : ∀ v, R v) : av (F y) = av (fun x => f (fun v => E v x)) := by
    obtain ⟨z,hz⟩ := h y
    apply av.change (Equiv.addLeft z)
    intro x
    exact hf _ _ (fun v hv => by simp [map_add, hz v hv])
  have h2 (x : Ω) : av (fun y => F y x) = av f := by
    exact av.change (Equiv.addRight (fun v => E v x)) _ f (fun _ => rfl)
  have ht := av.swap F
  simp_rw [h1,h2,av.const] at ht
  exact ht

lemma pi_patch (t : Finset V) (f : ∀ v, R v → ℝ) :
    av (fun y : ∀ v, R v => ∏ i ∈ t, f i (y i)) = ∏ i ∈ t, av (f i) := by
  let g : ∀ v, R v → ℝ := fun v x => if v ∈ t then f v x else 1
  have hx (y : ∀ v, R v) : (∏ i, g i (y i)) = ∏ i ∈ t, f i (y i) := by
    unfold g
    rw [← prod_filter]
    simp
  have hm (i : V) : av (g i) = if i ∈ t then av (f i) else 1 := by
    by_cases h : i ∈ t <;> simp [g,h,av.const]
  have he := av.pi_prod g
  simp_rw [hx,hm] at he
  rw [← prod_filter] at he
  simpa using he

theorem joint_counts (E : ∀ v, Ω →+ R v) (t : Finset V) (h : Onto E t)
    (f : ∀ v, R v → ℝ) :
    av (fun x => ∏ v ∈ t, f v (E v x)) = ∏ v ∈ t, av (f v) := by
  rw [← pi_patch]
  exact evaluation E t h (f:=fun y => ∏ i ∈ t, f i (y i))
    (fun x y he => prod_congr rfl (fun v hv => congrArg (f v) (he v hv)))

theorem equal_fibers [∀ v, DecidableEq (R v)] (E : ∀ v, Ω →+ R v)
    (t : Finset V) (h : Onto E t) (y : ∀ v, R v) :
    av (fun x => if ∀ v ∈ t, E v x = y v then 1 else 0) =
      ∏ v ∈ t, (Fintype.card (R v) : ℝ)⁻¹ := by
  let g : ∀ v, R v → ℝ := fun v a => if a = y v then 1 else 0
  have hg (v : V) : av (g v) = (Fintype.card (R v) : ℝ)⁻¹ := by simp [av,g]
  simp_rw [← hg]
  rw [← joint_counts E t h]
  apply av.congr
  intro x
  split_ifs with hh
  · exact (prod_eq_one (fun v hv => if_pos (hh v hv))).symm
  push Not at hh
  obtain ⟨v,hv,hn⟩ := hh
  exact (prod_eq_zero hv (if_neg hn)).symm

end Moments

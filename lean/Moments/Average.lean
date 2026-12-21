import Moments.Base
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
open Finset
namespace Moments

/-- Uniform average on a finite type, always used with positive size. -/
def av {Ω : Type} [Fintype Ω] (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω

namespace av

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

lemma congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

lemma mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

lemma const [Nonempty Ω] (c : ℝ) : av (fun _ : Ω => c) = c := by
  have h : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [av, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀ _ h.ne']

lemma add (f g : Ω → ℝ) :
    av (fun x => f x + g x) = av f + av g := by simp only [av,sum_add_distrib,add_div]

lemma sub (f g : Ω → ℝ) :
    av (fun x => f x - g x) = av f - av g := by simp only [av,sum_sub_distrib,sub_div]

lemma mul (c : ℝ) (f : Ω → ℝ) : av (fun x => c * f x) = c * av f := by
  simp only [av, ← mul_sum,mul_div_assoc]

lemma mul_right (f : Ω → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c := by
  simp only [av, ← sum_mul,div_mul_eq_mul_div]

lemma sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  unfold av
  rw [sum_comm, sum_div]

lemma swap (f : Ω → Γ → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  simp only [← sum_div]
  rw [sum_comm, div_right_comm]

lemma product (f : Ω × Γ → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  unfold av
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul, ← sum_div]
  ring

lemma change (e : Ω ≃ Γ) (f : Ω → ℝ) (g : Γ → ℝ) (h : ∀ x, f x = g (e x)) :
    av f = av g := by rw [av,av,Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma indicator (p : Ω → Prop) [DecidablePred p] :
    av (fun x => if p x then 1 else 0) = (#{x | p x}:ℝ) / Fintype.card Ω := by
  rw [av,sum_boole]

lemma pi_prod {I : Type} [Fintype I] [DecidableEq I] {R : I → Type} [∀ i, Fintype (R i)]
    (f : ∀ i, R i → ℝ) :
    av (fun x : (i : I) → R i => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  unfold av
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]

end av

end Moments

import Moments.Separate
import Moments.Sites

noncomputable section
open Finset
namespace Moments

/-- Each summand uses at most this much evaluation length. -/
inductive Price {V : Type} (s : Sites V) (P : ℝ) : ((V → ℝ) → ℝ) → Prop
  | atom (f : (V → ℝ) → ℝ) (t : Finset V)
      (h : Uses (R:=fun _ => ℝ) t f) (c : ∑ v ∈ t, (s.deg v:ℝ) ≤ P) : Price s P f
  | add {f g} (hf : Price s P f) (hg : Price s P g) : Price s P (fun x => f x + g x)

namespace Price

variable {V : Type} {s : Sites V} {P Q : ℝ} {f g : (V → ℝ) → ℝ}

lemma const (s : Sites V) (b : ℝ) {P : ℝ} (hc : 0 ≤ P) :
    Price s P (fun _ => b) := by
  exact atom _ ∅ (fun _ _ _ => rfl) (by simpa)

lemma weaken (hf : Price s P f) (h : P ≤ Q) : Price s Q f := by
  induction hf with
  | atom _ t hf ht => exact atom _ t hf (ht.trans h)
  | add _ _ h1 h2 => exact add h1 h2

lemma left (hf : Price s P f) (b : ℝ) : Price s P (fun x => b * f x) := by
  induction hf with
  | atom f t hf ht => exact atom _ t (fun x y h => congrArg (b*·) (hf x y h)) ht
  | add _ _ h1 h2 => simp only [mul_add]; exact add h1 h2

lemma right (hf : Price s P f) (b : ℝ) : Price s P (fun x => f x * b) := by
  simpa only [mul_comm b] using hf.left b

lemma multiply (hf : Price s P f) (hg : Price s Q g) :
    Price s (P+Q) (fun x => f x * g x) := by
  classical
  induction hf with
  | atom f t hf ht =>
    induction hg with
    | atom g u hg hu =>
      apply atom _ (t ∪ u) (hf.mul hg)
      have h := sum_union_inter (s₁:=t) (s₂:=u) (f:=fun v => (s.deg v:ℝ))
      linarith [sum_nonneg (s:= t ∩ u) (f:=fun v => (s.deg v:ℝ)) (fun v _ => Nat.cast_nonneg _)]
    | add _ _ h1 h2 => simp only [mul_add]; exact add h1 h2
  | add _ _ h1 h2 => simp only [add_mul]; exact add h1 h2

lemma power (hf : Price s P f) (k : ℕ) : Price s (k*P) (fun x => f x^k) := by
  induction k with
  | zero => simpa using (const s 1 (le_refl (0:ℝ)))
  | succ k ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact multiply ih hf

lemma sum {I : Type} (a : Finset I) (q : I → (V → ℝ) → ℝ) (hp : 0 ≤ P)
    (h : ∀ i ∈ a, Price s P (q i)) : Price s P (fun x => ∑ i ∈ a, q i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using const s 0 hp
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma product {I : Type} (a : Finset I) (q : I → (V → ℝ) → ℝ) (b : I → ℝ)
    (h : ∀ i ∈ a, Price s (b i) (q i)) :
    Price s (∑ i ∈ a, b i) (fun x => ∏ i ∈ a, q i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using const s 1 (le_refl (0:ℝ))
  | @insert i t hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact multiply (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma local_sum (t : Finset V) (q : V → ℝ → ℝ) (hp : 0 ≤ P)
    (h : ∀ v ∈ t, (s.deg v:ℝ) ≤ P) :
    Price s P (fun x => ∑ v ∈ t, q v (x v)) := by
  classical
  apply Price.sum _ (fun v x => q v (x v)) hp
  intro v hv
  exact atom _ {v} (fun x y hh => congrArg (q v) (hh v (mem_singleton_self _))) (by simpa using h v hv)

end Price

end Moments

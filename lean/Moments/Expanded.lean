import Moments.OrbitSum

noncomputable section
open Finset
namespace Moments.Cyclic

variable {I : Type} (p : Legs I) (k : I → ℕ)

abbrev Slot := Σ i, Fin (k i) × ↥(phases (p.a i))

variable (h : Shapes I)

/-- Each copy of the base sheaf at level a splits into a summands
with the scalar Frobenius phases from the regular cycle. -/
def joint (x y : Slot p k) : ℕ :=
  multiplicity (h.tensor x.1 y.1) (x.2.2.val * y.2.2.val)

def square (H : I → Spectrum) (x : Slot p k) : ℕ :=
  multiplicity (H x.1) (x.2.2.val * x.2.2.val)

variable [Fintype I]

def symmetricMultiplicity : ℕ := symmetric (joint p k h) (square p k h.sym)

theorem slots (f : I → ℂ → ℝ) :
    (∑ x : Slot p k, f x.1 x.2.2.val) =
      ∑ i, (k i:ℝ) * ∑ z ∈ phases (p.a i), f i z := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← sum_attach (phases (p.a i)) (f i)]
  rfl

lemma split_bias (hk : ∀ i, p.k i = k i) :
    (∑ x : Slot p k, ((square p k h.sym x:ℝ) - square p k h.alt x)) =
      ∑ i, p.bias h i := by
  unfold square
  rw [slots p k (fun i z =>
    (multiplicity (h.sym i) (z*z):ℝ) - multiplicity (h.alt i) (z*z))]
  apply sum_congr rfl
  intro i _
  rw [sum_sub_distrib, ← Nat.cast_sum,← Nat.cast_sum,sum_fixed (p.ha i),sum_fixed (p.ha i),
    Legs.bias,hk]
  push_cast
  ring

lemma double_slots (f : I → I → ℂ → ℂ → ℝ) :
    (∑ x : Slot p k, ∑ y : Slot p k, f x.1 y.1 x.2.2.val y.2.2.val) =
      ∑ i, ∑ j, ((k i:ℝ) * k j) *
        (∑ z ∈ phases (p.a i), ∑ w ∈ phases (p.a j), f i j z w) := by
  rw [slots p k (fun i z => ∑ y : Slot p k, f i y.1 z y.2.2.val)]
  apply sum_congr rfl
  intro i _
  simp_rw [fun z => slots p k (fun j w => f i j z w)]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,mul_assoc]

lemma split_variance (hk : ∀ i, p.k i = k i) :
    (∑ x : Slot p k, ∑ y : Slot p k, (joint p k h x y:ℝ)) =
      ∑ i, ∑ j, p.variance h i j := by
  unfold joint
  rw [double_slots p k (fun i j z w => multiplicity (h.tensor i j) (z*w))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ)
    (sum_counts (p.ha i) (p.ha j) (h.tensor i j))
  push_cast at he
  rw [he,Legs.variance,hk,hk, ← mul_assoc]

theorem integral_exponent (hs : Split h) (hk : ∀ i, p.k i = k i) :
    p.exponent h = (symmetricMultiplicity p k h : ℝ) := by
  have hf (i j : Slot p k) : joint p k h i j = joint p k h j i := by
    rw [joint,joint,mul_comm,hs.flip]
  have hd (i : Slot p k) : joint p k h i i =
      square p k h.sym i + square p k h.alt i := hs.halves ..
  rw [symmetricMultiplicity,symmetric_square _ _ _ hf hd,split_variance _ _ _ hk,
    split_bias _ _ _ hk,Legs.exponent]

end Moments.Cyclic

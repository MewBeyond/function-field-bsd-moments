import Moments.Diagonal

noncomputable section
open Finset
namespace Moments.Legs

variable {I : Type} (p : Legs I) (h : Shapes I)

def separated : Prop :=
  ∀ i j, i ≠ j → (h.tensor i j).rank ((p.a i).lcm (p.a j)) = 0

lemma variance_nn (i j : I) : 0 ≤ p.variance h i j := by
  have hi := p.hk i
  have hj := p.hk j
  unfold variance
  positivity

lemma variance_zero (i j : I) :
    p.variance h i j = 0 ↔ (h.tensor i j).rank ((p.a i).lcm (p.a j)) = 0 := by
  have hp : 0 < p.k i * p.k j * (p.a i).gcd (p.a j) :=
    mul_pos (mul_pos (p.hk i) (p.hk j)) (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (p.ha i))
  rw [variance,mul_eq_zero,or_iff_right hp.ne',Nat.cast_eq_zero]

variable [Fintype I]

theorem off_diagonal (u : I → ℝ) (hu : ∀ i, 0 ≤ p.diagonal h i + u i) :
    0 ≤ 2*p.exponent h + ∑ i, u i ∧
      (2*p.exponent h + ∑ i, u i = 0 ↔ (∀ i, p.diagonal h i + u i = 0) ∧ p.separated h) := by
  classical
  let t := fun i => ∑ j ∈ univ.erase i, p.variance h i j
  have ht (i : I) : 0 ≤ t i := sum_nonneg (fun j _ => p.variance_nn h i j)
  have he : 2*p.exponent h + ∑ i, u i =
      (∑ i, (p.diagonal h i + u i)) + ∑ i, t i := by
    rw [exponent,mul_div_cancel₀ _ (by norm_num),← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi : t i + p.variance h i i = ∑ j, p.variance h i j :=
      sum_erase_add _ _ (mem_univ _)
    rw [← hi,diagonal]
    ring
  rw [he]
  have hx := sum_nonneg (s:=univ) (fun i _ => hu i)
  have hy := sum_nonneg (s:=univ) (fun i _ => ht i)
  refine ⟨add_nonneg hx hy,?_⟩
  rw [add_eq_zero_iff_of_nonneg hx hy,sum_eq_zero_iff_of_nonneg (fun i _ => hu i),
    sum_eq_zero_iff_of_nonneg (fun i _ => ht i)]
  simp only [mem_univ,forall_const]
  apply and_congr_right
  intro _
  unfold t separated
  simp only [sum_eq_zero_iff_of_nonneg (fun j _ => p.variance_nn h _ j),mem_erase,
    mem_univ, and_true, p.variance_zero,ne_comm]

def floorExponent : ℝ := -(∑ i, p.negativeCost h i)/2

theorem lower_exponent (hs : Cyclic.Split h) :
    p.floorExponent h ≤ p.exponent h := by
  have hu := (p.off_diagonal h _ (fun i => p.diagonal_bound h i hs)).1
  unfold floorExponent
  linarith

theorem exponent_minimum (hs : Cyclic.Split h) (hp : ∀ i, 0 < (h.tensor i i).rank 1) :
    p.exponent h = p.floorExponent h ↔ (∀ i, p.ExactAt h i (1/2)) ∧ p.separated h := by
  have hu := (p.off_diagonal h _ (fun i => p.diagonal_bound h i hs)).2
  simp_rw [fun i => p.diagonal_min h i hs (hp i)] at hu
  rw [← hu, floorExponent]
  constructor <;> intro he <;> linarith

theorem exponent_nonnegative (hs : Cyclic.Split h)
    (hk : ∀ i, 1 ≤ p.k i * step (p.a i)) : 0 ≤ p.exponent h := by
  have hu := (p.off_diagonal h (fun _ => 0)
    (fun i => by simpa only [add_zero] using p.diagonal_nonneg h i hs (hk i))).1
  rw [sum_const_zero,add_zero] at hu
  linarith

theorem exponent_zero (hs : Cyclic.Split h) (hp : ∀ i, 0 < (h.tensor i i).rank 1)
    (hk : ∀ i, 1 ≤ p.k i * step (p.a i)) :
    p.exponent h = 0 ↔ (∀ i, p.ExactAt h i 1) ∧ p.separated h := by
  have hu := (p.off_diagonal h (fun _ => 0)
    (fun i => by simpa only [add_zero] using p.diagonal_nonneg h i hs (hk i))).2
  simpa only [sum_const_zero,add_zero,fun i => p.diagonal_zero h i hs (hk i) (hp i),
    mul_eq_zero,OfNat.ofNat_ne_zero, false_or] using hu

end Moments.Legs

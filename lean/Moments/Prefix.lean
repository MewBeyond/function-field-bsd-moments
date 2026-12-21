import Moments.Initial

noncomputable section
open Finset
namespace Moments.Coeff

open Real
variable {V : Type} [Fintype V]

def piece (c : Coeff V) (s : Sites V) (m L J i : ℕ) (x : V → ℝ) :=
  Poly.square (depth (width L J i)) (c.block (s.slice m i) x)

def prefixPoly (c : Coeff V) (s : Sites V) (m L J j : ℕ) (x : V → ℝ) :=
  ∏ i ∈ range (j+1), c.piece s m L J i x

lemma prefix_nn (c : Coeff V) (s : Sites V) (m L J j : ℕ) (x : V → ℝ) :
    0 ≤ c.prefixPoly s m L J j x := prod_nonneg (fun _ _ => Poly.nn ..)

variable [DecidableEq V] {Ω : Type} [Fintype Ω] [Nonempty Ω] {s : Sites V}
  {c : Coeff V} {X : Ω → V → ℝ} {C : ℝ} {m d L J j : ℕ}
  (law : ProductLaw s X) (h : Grid m d L J) (hC : 0 ≤ C) (hs : s.Count C) (hc : c.Sized s C)

include law h hC hs hc

lemma prefix_raw :
    Control s X C (s.below (cut m j)) (c.prefixPoly s m L J j)
      (∑ i ∈ range (j+1), 20*(width L J i:ℝ)^3*cut m i)
      (∑ i ∈ range (j+1), (c.bill s C (s.slice m i) +
        goodTax C (Sites.mass C m) / width L J i)) := by
  have h1 (i : ℕ) := pass_control law hC hc (s.block_mass m hs hC i)
    (s.slice_deg m i) (x:=width L J i) (by linarith [h.min_width i])
  induction j with
  | zero =>
    unfold prefixPoly piece
    have he : s.slice m 0 = s.below m := rfl
    simpa [he,prefixPoly,piece] using h1 0
  | succ j ih =>
    have he := ih.join (h1 (j+1)) law (s.separate m j)
    rw [s.combine] at he
    unfold prefixPoly piece
    simp only [prod_range_succ _ (j+1),sum_range_succ _ (j+1)]
    exact he

lemma prefix_control (hj : j ≤ J) :
    Control s X C (s.below (cut m j)) (c.prefixPoly s m L J j)
      ((d:ℝ)/log L) (c.bill s C (s.below (cut m j)) + 2*goodTax C (Sites.mass C m)) := by
  apply (prefix_raw law h hC hs hc).monotone (h.reserve hj)
  unfold bill
  rw [sum_add_distrib,s.partition]
  apply add_le_add le_rfl
  have he := mul_le_mul_of_nonneg_right (h.total_two hj) (goodTax_pos C (Sites.mass C m)).le
  rw [sum_mul] at he
  simpa only [one_mul,div_eq_mul_inv,mul_comm (goodTax C (Sites.mass C m))] using he

end Moments.Coeff

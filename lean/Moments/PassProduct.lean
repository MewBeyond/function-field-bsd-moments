import Moments.Prefix

noncomputable section
open Finset
namespace Moments.Coeff

open Real
variable {V : Type} [Fintype V] {s : Sites V} {c : Coeff V}
  {m d L J j : ℕ} {x : V → ℝ}

def Passes (c : Coeff V) (s : Sites V) (m L J i : ℕ) (x : V → ℝ) : Prop :=
  |c.block (s.slice m i) x| ≤ (width L J i:ℝ)^3

lemma pass_one (h : Grid m d L J) (i : ℕ) (hp : c.Passes s m L J i x) :
    exp (c.block (s.slice m i) x) ≤ exp (6*(1/(width L J i:ℝ))) * c.piece s m L J i x := by
  have he := h.min_width i
  have hc := cube_dom (show 1 ≤ (width L J i:ℝ) by linarith)
  have hd := Poly.success (h:=depth (width L J i)) (he.trans hc) hp (depth_cost _).ge
  apply hd.trans
  unfold piece
  apply mul_le_mul_of_nonneg_right _ (Poly.nn ..)
  rw [exp_le_exp,← mul_div_assoc,mul_one]
  gcongr

theorem pass_product (h : Grid m d L J) (hj : j ≤ J)
    (hp : ∀ i ≤ j, c.Passes s m L J i x) :
    exp (c.block (s.below (cut m j)) x) ≤ exp 12 * c.prefixPoly s m L J j x := by
  rw [block,← s.partition,exp_sum]
  refine (prod_le_prod (fun i _ => (exp_pos _).le) (fun i hi =>
    pass_one h i (hp i (Nat.le_of_lt_succ (mem_range.mp hi))))).trans ?_
  rw [prod_mul_distrib,← exp_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [h.total_two hj])) (prefix_nn ..)

def center (c : Coeff V) := ∑ v, c.quad v

lemma separate_constant (c : Coeff V) (s : Sites V) (M : ℕ)
    (hv : ∀ v, M < s.deg v → c.lin v = 0 ∧ c.quad v = 0) (x : V → ℝ) :
    ∑ v, c.atSign v (x v) = c.center + c.block (s.below M) x := by
  have he : c.block (s.below M) x = c.block univ x := by
    refine sum_subset (subset_univ _) fun v _ hk => ?_
    have h1 := hv v (lt_of_not_ge (fun hh => hk (s.in_below.mpr hh)))
    simp [delta,h1.1,h1.2]
  rw [he,center,block,← sum_add_distrib]
  exact sum_congr rfl (fun v _ => by unfold atSign delta; ring)

end Moments.Coeff

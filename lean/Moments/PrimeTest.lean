import Moments.Peak
import Moments.Higher
import Moments.Mark

noncomputable section
open Finset
namespace Moments.Sites

variable {V : Type} [Fintype V] (s : Sites V) (f : V → Spectrum)
    {C M : ℝ} {d a : ℕ} {X : V → ℝ} {u : Spectrum}

lemma degree_budget (hc : s.Count C) (m : ℕ) :
    ∑ v ∈ s.below m, (s.deg v:ℝ)*s.w v^2 ≤ m*C := by
  rw [s.by_degree]
  calc
    _ ≤ ∑ _ ∈ Icc 1 m, C := by
      refine sum_le_sum fun n _ => le_trans ?_ (hc n)
      rw [mul_sum]
      exact sum_le_sum fun v hv => by rw [s.in_layer.mp hv]
    _ = _ := by simp [Nat.card_Icc]

lemma square_budget {m : ℕ} {G : ℕ → ℝ} (hc : s.Count C) (hC : 0 ≤ C)
    (hF : ∀ v, ((f v).size:ℝ) ≤ C) (hx : ∀ v, |X v| ≤ 1)
    (ht : Test G 1 m) :
    |∑ v, G (2*s.deg v)*s.term f X v 2| ≤ C^2*m := by
  rw [← sum_subset (subset_univ (s.below m)) (f:=fun v => G (2*s.deg v)*s.term f X v 2)
    (by
      intro v _ hn
      rw [s.in_below] at hn
      simp only [ht.1 (2*s.deg v) (by omega),zero_mul])]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he := mul_le_mul_of_nonneg_right (s.degree_budget hc m) hC
  rw [sum_mul] at he
  refine le_trans (sum_le_sum ?_) (he.trans_eq (by ring))
  intro v _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ht.2 _ (Nat.mul_pos (by decide) (s.pos v)))).trans
    (s.term_le f X hx hF v 2)

def linearTerm (v : V) := (s.deg v:ℝ)*s.w v*(f v).tr 1

def marker (M : ℝ) (a : ℕ) (v : V) :=
  Fejer.mask M a (s.deg v) * s.linearTerm f v

lemma marker_dot (M : ℝ) (a : ℕ) (X : V → ℝ) :
    dot univ (s.marker f M a) X =
      ∑ v, Fejer.mask M a (s.deg v)*s.term f X v 1 := by
  refine sum_congr rfl fun v _ => ?_
  unfold marker linearTerm term
  ring

theorem prime_estimate (hc : s.Count C) (hC : 0 ≤ C)
    (he : s.Euler f X u C d) (hx : ∀ v, |X v| ≤ 1)
    (ha : 0 < a) (hm : 0 < M) (hd : M ≤ d) :
    |(∑ l ∈ Icc 1 ⌊M⌋₊, Fejer.mask M a l * u.tr l) + dot univ (s.marker f M a) X| ≤
      eulerCost C + C^2*M := by
  have ht := Fejer.test ha hm
  have ht' : ⌊M⌋₊ ≤ d := by exact_mod_cast (Nat.floor_le hm.le).trans hd
  have hr := s.two_powers f X ht zero_le_one hC hc ht' he hx
  simp only [mul_neg,sum_neg_distrib,sum_add_distrib,one_mul] at hr
  have hb := s.square_budget f hc hC he.1 hx ht
  rw [s.marker_dot]
  have hu := mul_le_mul_of_nonneg_left (Nat.floor_le hm.le) (sq_nonneg C)
  rw [abs_le] at hr hb ⊢
  constructor <;> linarith

end Moments.Sites

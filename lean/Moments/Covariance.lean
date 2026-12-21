import Moments.Coefficients

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)
variable [Fintype V] {C : ℝ} {M : ℕ} {h : Shapes I}

def crossCost (C : ℝ) (h : Shapes I) (i j : I) : ℝ :=
  p.scale i * p.scale j * Sites.traceCost C (h.tensor i j) ((p.a i).lcm (p.a j))

def biasCost (C : ℝ) (h : Shapes I) (i : I) : ℝ :=
  p.scale i * (Sites.traceCost C (h.sym i) (step (p.a i)) +
    Sites.traceCost C (h.alt i) (step (p.a i)))

theorem covariance (hc : s.Count C) (hC : 0 ≤ C) (ht : joint s f C M h)
    (hM : 0 < M) (i j : I) :
    |(∑ v ∈ s.below M, p.first s f M i v * p.first s f M j v) -
       p.variance h i j * log M| ≤ p.crossCost C h i j := by
  have hp := Nat.lcm_pos (p.ha i) (p.ha j)
  have te := s.weight_trace hc hC (ht.1 i j) hp hM (Sites.square_taper M)
  have hg : (↑(p.a i):ℝ)*p.a j =
      ((p.a i).gcd (p.a j) : ℝ) * (p.a i).lcm (p.a j) := by
    exact_mod_cast (Nat.gcd_mul_lcm (p.a i) (p.a j)).symm
  have hb : p.variance h i j * log M =
      p.scale i * p.scale j * (((h.tensor i j).rank ((p.a i).lcm (p.a j)):ℝ) *
        log M / ((p.a i).lcm (p.a j):ℝ)) := by
    unfold variance scale
    have hn : 0 < ((p.a i).lcm (p.a j):ℝ) := by exact_mod_cast hp
    field_simp
    linear_combination - p.k i * p.k j * ((h.tensor i j).rank ((p.a i).lcm (p.a j)):ℝ) * log M * hg
  simp_rw [p.first_pair]
  rw [← mul_sum, hb, ← mul_sub, abs_mul, abs_of_pos (mul_pos (p.scale_pos i) (p.scale_pos j))]
  exact mul_le_mul_of_nonneg_left te (mul_pos (p.scale_pos i) (p.scale_pos j)).le

theorem prime_square (hc : s.Count C) (hC : 0 ≤ C) (ht : joint s f C M h)
    (hM : 0 < M) (i : I) :
    |(∑ v ∈ s.below M, p.second s f M i v) -
       p.bias h i * log M| ≤ p.biasCost C h i := by
  have hp := step_pos (p.ha i)
  have ts := s.weight_trace hc hC (ht.2.1 i) hp hM (Sites.second_taper M)
  have ta := s.weight_trace hc hC (ht.2.2 i) hp hM (Sites.second_taper M)
  let e := step (p.a i)
  have hb : p.bias h i * log M =
      p.scale i * (((h.sym i).rank e:ℝ) * log M / e - ((h.alt i).rank e:ℝ)*log M/e) := by
    have hg : (p.a i:ℝ) = (e:ℝ)*(p.a i).gcd 2 := by exact_mod_cast (step_mul (p.a i)).symm
    change p.k i * (p.a i).gcd 2 * (((h.sym i).rank e:ℝ)-(h.alt i).rank e)*log M =
      p.k i * (p.a i:ℝ) * _
    have hn : 0 < (e:ℝ) := by exact_mod_cast hp
    rw [hg]
    field_simp
  simp_rw [p.second_pair]
  rw [← mul_sum, sum_sub_distrib, hb, ← mul_sub, abs_mul, abs_of_pos (p.scale_pos i),
    sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ts ta)) (p.scale_pos i).le

end Moments.Legs

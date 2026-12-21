import Moments.SquareTrace

noncomputable section
open Finset
namespace Moments

/-- A finite set of moment coordinates. Equal curve data are permitted. -/
structure Legs (I : Type) where
  a : I → ℕ
  ha : ∀ i, 0 < a i
  k : I → ℝ
  hk : ∀ i, 0 < k i
  u : I → ℝ

structure Shapes (I : Type) where
  tensor : I → I → Spectrum
  sym : I → Spectrum
  alt : I → Spectrum

def step (a : ℕ) := a / a.gcd 2

lemma step_pos {a : ℕ} (ha : 0 < a) : 0 < step a :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a 2)) (Nat.gcd_pos_of_pos_left _ ha)

lemma step_dvd {a : ℕ} (ha : 0 < a) (n : ℕ) :
    step a ∣ n ↔ a ∣ 2*n := by
  have hg := Nat.gcd_pos_of_pos_left 2 ha
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have ht : step a ∣ (2 / a.gcd 2)*n ↔ a ∣ 2*n := by
    rw [step, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  rw [← ht]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, hc.dvd_of_dvd_mul_left⟩

lemma step_mul (a : ℕ) : step a * a.gcd 2 = a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

namespace Legs

variable {I : Type} (p : Legs I)

def scale (i : I) : ℝ := p.k i * p.a i

lemma scale_pos (i : I) : 0 < p.scale i := mul_pos (p.hk i) (by exact_mod_cast p.ha i)

def beta (i : I) (n : ℕ) := if p.a i ∣ n then p.scale i else 0

lemma beta_abs (i : I) (n : ℕ) : |p.beta i n| ≤ p.scale i := by
  unfold beta
  split_ifs
  · exact le_of_eq (abs_of_pos (p.scale_pos i))
  · rw [abs_zero]
    exact (p.scale_pos i).le

def variance (h : Shapes I) (i j : I) : ℝ :=
  p.k i*p.k j * (p.a i).gcd (p.a j) * (h.tensor i j).rank ((p.a i).lcm (p.a j))

def bias (h : Shapes I) (i : I) : ℝ :=
  p.k i * (p.a i).gcd 2 *
    (((h.sym i).rank (step (p.a i)) : ℝ) - (h.alt i).rank (step (p.a i)))

variable [Fintype I]

def exponent (h : Shapes I) : ℝ :=
  ((∑ i, ∑ j, p.variance h i j) + ∑ i, p.bias h i) / 2

def base : ℕ := ∏ i, p.a i

lemma base_pos : 0 < p.base := prod_pos fun i _ => p.ha i

lemma base_multiple (i : I) : p.a i ∣ p.base := dvd_prod_of_mem _ (mem_univ i)

def logMoment (d : ℝ) (s : I → Spectrum) : ℝ :=
  ∑ i, (s i).logWeight (p.a i) d (p.k i) (p.u i)

def moment (d : ℝ) (s : I → Spectrum) : ℝ :=
  Real.exp (∑ i, p.u i * (s i).rank (p.a i)) *
    ∏ i, ((s i).leading (p.a i) / d^(s i).rank (p.a i)) ^ p.k i

lemma exp_moment {d : ℝ} (hd : 0 < d) (s : I → Spectrum) :
    Real.exp (p.logMoment d s) = p.moment d s := by
  unfold logMoment moment
  simp_rw [Real.exp_sum, Spectrum.weight_eq _ _ hd, prod_mul_distrib]

end Legs

end Moments

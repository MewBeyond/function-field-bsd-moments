import Moments.Families

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I : Type} [Fintype I] (p : Legs I) (h : Shapes I) (x : I → ℝ)

def form := ∑ i, ∑ j, x i*x j*p.variance h i j

def formCost (C : ℝ) := ∑ i, ∑ j, |x i*x j| * p.crossCost C h i j

variable {V : Type} [Fintype V] {s : Sites V} {f : I → V → Spectrum}
    {C : ℝ} {M : ℕ}

theorem form_bound (hc : s.Count C) (hC : 0 ≤ C) (ht : joint s f C M h)
    (hM : 0 < M) :
    0 ≤ p.form h x * log M + p.formCost h x C := by
  let L := fun v => ∑ i, x i * p.first s f M i v
  have he : ∑ v ∈ s.below M, L v^2 =
      ∑ i, ∑ j, x i*x j *
        (∑ v ∈ s.below M, p.first s f M i v * p.first s f M j v) := by
    have hx (v : V) : L v^2 =
        ∑ i, ∑ j, x i*x j * (p.first s f M i v * p.first s f M j v) := by
      unfold L
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [hx]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [mul_sum]
  have h0 := sum_nonneg (s:=s.below M) (fun i _ => sq_nonneg (L i))
  rw [he] at h0
  apply h0.trans
  simp only [form,formCost,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_left (p.covariance s f hc hC ht hM i j) (abs_nonneg (x i*x j))
  rw [← abs_mul] at hh
  linarith [(le_abs_self _).trans hh]

/-- All real test vectors are allowed. The same-weight covariance is
a limit of finite prime Gram forms. -/
theorem form_nonnegative {A : Type} {H : Shapes A} {g : A → ℕ} {q G : ℕ}
    (σ : I → A) (windows : ∀ m, ∃ d ≥ m, Nonempty (Family q G d C H g)) :
    0 ≤ p.form (H.along σ) x := by
  by_contra! ht
  have hn := neg_pos.mpr ht
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (p.formCost (H.along σ) x C / -p.form (H.along σ) x))
  obtain ⟨d,hd,⟨D⟩⟩ := windows m
  have hu := hm.trans_le (show (m:ℝ) ≤ d by exact_mod_cast hd)
  have h0 := (exp_pos _).trans hu
  rw [← lt_log_iff_exp_lt h0,div_lt_iff₀ hn] at hu
  have he := p.form_bound _ x D.geometry.curve.count D.geometry.nonneg
    (D.geometry.traces σ) (by exact_mod_cast h0)
  linarith

def covarianceForm (y : I → ℝ) :=
  ∑ i, ∑ j, y i * y j * (p.a i).gcd (p.a j) *
    (h.tensor i j).rank ((p.a i).lcm (p.a j))

theorem covariance_positive {A : Type} {H : Shapes A} {g : A → ℕ} {q G : ℕ}
    (σ : I → A) (windows : ∀ m, ∃ d ≥ m, Nonempty (Family q G d C H g)) :
    0 ≤ p.covarianceForm (H.along σ) x := by
  refine (p.form_nonnegative (fun i => x i / p.k i) σ windows).trans_eq ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hi := p.hk i
  have hj := p.hk j
  unfold variance
  field_simp

end Moments.Legs

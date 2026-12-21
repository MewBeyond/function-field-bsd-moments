import Moments.TraceZeroLine
import Moments.Spectrum

noncomputable section
open Finset
namespace Moments.Obstruction

lemma unit_eq_one {z : ℂ} (hu : ‖z‖ = 1) (he : z.re = 1) : z = 1 := by
  have hz := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,he,hu] at hz
  apply Complex.ext
  · exact he
  · rw [Complex.one_im]; nlinarith

theorem extremal_rank {s : Spectrum} {a : ℕ} (he : s.tr a = s.size) : s.rank a = s.size := by
  have h1 (i : Fin s.size) : ‖s.root i ^ a‖ = 1 := by simp [norm_pow,s.unit]
  have ht : ∑ i, (s.root i ^ a).re = ∑ _ : Fin s.size, (1:ℝ) := by
    simpa [Spectrum.tr] using he
  have hm := (sum_eq_sum_iff_of_le (fun i _ =>
    (le_abs_self (s.root i ^ a).re).trans
      ((Complex.abs_re_le_norm _).trans_eq (h1 i)))).mp ht
  rw [Spectrum.rank,filter_eq_self.mpr (fun i hi => unit_eq_one (h1 i) (hm i hi)),
    card_univ,Fintype.card_fin]

lemma elliptic (f : Spectrum) (z : ∀ i, f.root i ^ 2 = -1) (n : ℕ) :
    f.tr (2*n) = f.size * (-1:ℝ)^n := by
  have he : (((-1:ℂ)^n).re) = (-1:ℝ)^n := by
    exact (congrArg Complex.re (show (-1:ℂ)^n = Complex.ofReal ((-1:ℝ)^n) by simp)).trans (Complex.ofReal_re _)
  unfold Spectrum.tr
  simp_rw [pow_mul,z,he]
  simp

/-- Pointwise trace of the twist and the conductor degree on the rational
base. The constant factor has normalized eigenvalues of square -1. -/
structure ExampleTrace (K : Type) [Field K] [Fintype K] [DecidableEq K] (g n : ℕ)
    (u : Spectrum) where
  card : Fintype.card K = (3^n)^2
  constantPart : Spectrum
  size : constantPart.size = 2*g
  square : ∀ i, constantPart.root i ^ 2 = -1
  conductor : u.size = 2*g*(3^n-1)
  formula : -u.tr (2*n) =
    ∑ x : K, chi (x^(3^n)-x) * constantPart.tr (2*n) / (3:ℝ)^n

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] {g n : ℕ} {u : Spectrum}

theorem ExampleTrace.peak (z : ExampleTrace K g n u) (hn : 0 < n) :
    u.rank (2*n) = 2*g*(3^n-1) := by
  apply Eq.trans _ z.conductor
  apply extremal_rank
  have he := z.formula
  rw [← sum_div,← sum_mul,character_sum hn z.card,elliptic _ z.square,z.size] at he
  have hx : 1 ≤ 3^n := by exact Nat.one_le_pow n _ (by norm_num)
  rw [z.conductor,Nat.cast_mul,Nat.cast_sub hx]
  push_cast at he ⊢
  have h1 : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
  field_simp at he
  linear_combination -he + 2*g*(3^n-1)*h1

end Moments.Obstruction

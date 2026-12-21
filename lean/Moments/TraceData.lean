import Moments.Weights
import Moments.SpectralInput

noncomputable section
open Finset
namespace Moments

namespace Spectrum

lemma pairs_abs (s : Spectrum) (k : ℕ) (P : Fin s.size → Fin s.size → Prop)
    [∀ i j, Decidable (P i j)] :
    |∑ i, ∑ j, if P i j then ((s.root i*s.root j)^k).re else 0| ≤ (s.size:ℝ)^2 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he (i j : Fin s.size) : |if P i j then ((s.root i*s.root j)^k).re else 0| ≤ 1 := by
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow,norm_mul,s.unit,s.unit,one_mul,one_pow])
    · simp
  refine (sum_le_sum (fun i _ => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun j _ => he i j))).trans ?_
  simp [sq]

lemma sym_abs (s : Spectrum) (k : ℕ) : |s.symTrace k| ≤ (s.size:ℝ)^2 :=
  s.pairs_abs k (· ≤ ·)

lemma alt_abs (s : Spectrum) (k : ℕ) : |s.altTrace k| ≤ (s.size:ℝ)^2 :=
  s.pairs_abs k (· < ·)

end Spectrum

variable {V : Type} [Fintype V]

structure TraceData (s : Sites V) (C : ℝ) (d : ℕ) (F : V → ℕ → ℝ) (H : Spectrum) where
  lower : Packet
  pure : lower.Pure s.r C
  pointwise : ∀ n ∈ Icc 1 d, s.pointSum F n = H.tr n + lower.value n

structure EulerData (s : Sites V) (C : ℝ) (d : ℕ)
    (f : V → Spectrum) (X : V → ℝ) (u : Spectrum) where
  missing : Packet
  pure : missing.Pure s.r C
  identity : ∀ n ∈ Icc 1 d, -u.tr n =
    (∑ v, if s.deg v ∣ n then s.term f X v (n/s.deg v) else 0) + missing.value n

variable {s : Sites V} {C : ℝ} {d : ℕ}

lemma TraceData.trace {F : V → ℕ → ℝ} {H : Spectrum} (h : TraceData s C d F H)
    (hb : ∀ v k, 0 < k → |F v k| ≤ C) : s.Trace C d F H := by
  refine ⟨hb,fun n hn => ?_⟩
  rw [h.pointwise n hn,add_sub_cancel_left]
  exact h.lower.estimate s.rp h.pure n

lemma EulerData.euler {f : V → Spectrum} {X : V → ℝ} {u : Spectrum}
    (h : EulerData s C d f X u) (hb : ∀ v, ((f v).size:ℝ) ≤ C) : s.Euler f X u C d := by
  refine ⟨hb,fun n hn => ?_⟩
  rw [h.identity n hn,add_sub_cancel_left]
  exact h.missing.estimate s.rp h.pure n

end Moments

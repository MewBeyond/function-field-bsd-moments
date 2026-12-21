import Moments.TraceData
import Moments.Frame

noncomputable section
open Finset
namespace Moments

/-- The conductor identity with the full bad contribution. The common
bound C also covers 2g times the base term, the tame drop and local sizes. -/
structure Conductor (g C : ℝ) (G d N : ℕ) where
  fixedPart : ℕ
  oldBranch : ℕ
  budget : 2*g*(2*G+1)+fixedPart ≤ C
  equality : (N:ℝ) = 2*g*(2*(G:ℝ)-2) + 2*g*((d:ℝ)-oldBranch)+fixedPart

namespace Conductor

variable {g C : ℝ} {G d N : ℕ} (h : Conductor g C G d N)
include h

lemma span (hg : 0 ≤ g) : (N:ℝ) ≤ 2*g*d + (C-2*g) := by
  linarith [h.budget,h.equality,mul_nonneg hg (Nat.cast_nonneg (α:=ℝ) h.oldBranch)]

lemma coarse (hg : 0 ≤ g) (hd : 0 < d) : (N:ℝ) ≤ C*d := by
  have h1 : 0 ≤ C-2*g := by
    linarith [h.budget,mul_nonneg hg (Nat.cast_nonneg (α:=ℝ) G),
      Nat.cast_nonneg (α:=ℝ) h.fixedPart]
  have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h.span hg]

end Conductor

variable {V Γ : Type} [Fintype V]

structure TwistData (s : Sites V) (Y : Γ → V → ℝ) (f : V → Spectrum)
    (u : Γ → Spectrum) (G d : ℕ) (C : ℝ) where
  dim : ℕ
  pos : 0 < dim
  localDim : ∀ v, ((f v).size:ℝ) ≤ C
  conductor : ∀ x, Conductor dim C G d (u x).size
  euler : ∀ x, EulerData s C d f (Y x) (u x)

namespace TwistData

variable {s : Sites V} {Y : Γ → V → ℝ} {C : ℝ} {G d : ℕ}
    {f : V → Spectrum} {u : Γ → Spectrum} (t : TwistData s Y f u G d C)

lemma dim_ge : 1 ≤ (t.dim:ℝ) := by exact_mod_cast t.pos

theorem monitor (z : s.PointData C d) : Monitor s Y f u t.dim C d where
  count := z.count
  size x := ((t.conductor x).span (Nat.cast_nonneg _)).trans (by
    linarith [Nat.cast_nonneg (α:=ℝ) t.dim])
  euler x := (t.euler x).euler t.localDim

end TwistData

end Moments

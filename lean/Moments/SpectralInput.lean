import Moments.ComparisonTheorem
import Moments.Sizes

noncomputable section
open Finset
namespace Moments

open Real

variable {I V Γ : Type} [Fintype V]

/-- Upstream finite-window data for the weighted coordinates. The point sums
include all proper divisors and the Euler formula includes all powers. -/
structure Spectral (s : Sites V) (Y : Γ → V → ℝ)
    (f : I → V → Spectrum) (b : Γ → I → Spectrum) (h : Shapes I) (C : ℝ) (d : ℕ) : Prop where
  nonneg : 0 ≤ C
  count : s.Count C
  size : ∀ x i, ((b x i).size:ℝ) ≤ C*d
  localSize : ∀ i v, ((f i v).size:ℝ) ≤ C
  euler : ∀ x i, s.Euler (f i) (Y x) (b x i) C d
  tensor : Legs.joint s f C d h

lemma Sites.trace_mono {s : Sites V} {C : ℝ} {d M : ℕ}
    {F : V → ℕ → ℝ} {H : Spectrum} (h : s.Trace C d F H) (hle : M ≤ d) :
    s.Trace C M F H :=
  ⟨h.1,fun n hn => h.2 n (Icc_subset_Icc le_rfl hle hn)⟩

namespace Legs

variable [Fintype I] (p : Legs I)

def slack (C : ℝ) (h : Shapes I) :=
  max (max 1 C) (max (max (p.amount*C) (p.logCost C h))
    (max (p.rootCost C) (2*p.margin)))

lemma slack_bounds (C : ℝ) (h : Shapes I) :
    1 ≤ p.slack C h ∧ C ≤ p.slack C h ∧ p.amount*C ≤ p.slack C h ∧
    p.logCost C h ≤ p.slack C h ∧ p.rootCost C ≤ p.slack C h ∧ 2*p.margin ≤ p.slack C h := by
  unfold slack
  simp only [le_max_iff,le_refl,true_or,or_true,and_self]

variable {s : Sites V} {Y : Γ → V → ℝ} {f : I → V → Spectrum}
    {b : Γ → I → Spectrum} {h : Shapes I} {C : ℝ} {d : ℕ}

theorem derive (hd : 0 < d) (hs : Spectral s Y f b h C d) (hy : ∀ x v, |Y x v| ≤ 1) :
    Input s (p.slack C h) (p.exponent h) p.base d Y
      (fun x => p.moment d (b x)) (p.coeff s f) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := p.slack_bounds C h
  refine ⟨h0,p.base_pos,fun n => (hs.count n).trans h1,?_,?_⟩
  · intro x
    rw [← p.exp_moment (by exact_mod_cast hd)]; exact (exp_pos _).le
  intro M hm hp hl ha
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro v
    exact (p.line_size s f hs.localSize M v).trans (mul_le_mul_of_nonneg_right h2 (s.wp v).le)
  · intro v
    exact (p.quad_size s f hs.localSize M v).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  · intro v hv
    exact p.cutoff s f hm hv.le
  · have he : joint s f C M h :=
      ⟨fun i j => s.trace_mono (hs.tensor.1 i j) hl,
       fun i => s.trace_mono (hs.tensor.2.1 i) hl,
       fun i => s.trace_mono (hs.tensor.2.2 i) hl⟩
    linarith [(abs_le.mp (p.logarithmic_coefficient s f hs.count hs.nonneg he hm)).2]
  · intro x
    have h6 := (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) M)).trans ha
    refine (p.envelope s f hm hp hl h6 hs.count hs.nonneg (Y x) (hy x)
      (b x) (hs.size x) (hs.euler x)).trans ?_
    exact exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 (by positivity)))

end Legs

end Moments

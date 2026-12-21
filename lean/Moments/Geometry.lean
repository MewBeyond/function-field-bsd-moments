import Moments.Conductor
import Moments.WeightedTower

noncomputable section
open Finset
namespace Moments

variable {A I V Γ : Type} [Fintype V]

/-- Joint Frobenius data before the choice of moment coordinates. -/
structure Geometry (s : Sites V) (Y : Γ → V → ℝ) (f : A → V → Spectrum)
    (u : Γ → A → Spectrum) (h : Shapes A) (G d : ℕ) (C : ℝ) where
  curve : s.PointData C d
  twists : ∀ a, TwistData s Y (f a) (fun x => u x a) G d C
  localPairs : ∀ i j v, ((f i v).size:ℝ)*(f j v).size ≤ C
  tensor : ∀ i j, TraceData s C d (fun v k => (f i v).tr k * (f j v).tr k) (h.tensor i j)
  sym : ∀ i, TraceData s C d (fun v => (f i v).symTrace) (h.sym i)
  alt : ∀ i, TraceData s C d (fun v => (f i v).altTrace) (h.alt i)

def Shapes.along (h : Shapes A) (π : I → A) : Shapes I where
  tensor i j := h.tensor (π i) (π j)
  sym i := h.sym (π i)
  alt i := h.alt (π i)

namespace Geometry

variable {s : Sites V} {Y : Γ → V → ℝ} {f : A → V → Spectrum}
    {u : Γ → A → Spectrum} {h : Shapes A} {G d : ℕ} {C : ℝ}
    (z : Geometry s Y f u h G d C)

include z

lemma nonneg : 0 ≤ C := by
  linarith [z.curve.size,Nat.cast_nonneg (α:=ℝ) z.curve.zeta.size]

theorem traces (π : I → A) : Legs.joint s (fun i => f (π i)) C d (h.along π) := by
  refine ⟨fun i j => (z.tensor (π i) (π j)).trace ?_,
    fun i => (z.sym (π i)).trace ?_, fun i => (z.alt (π i)).trace ?_⟩
  · intro v k _
    rw [abs_mul]
    exact (mul_le_mul ((f _ v).tr_abs k) ((f _ v).tr_abs k)
      (abs_nonneg _) (by positivity)).trans (z.localPairs _ _ v)
  · intro v k _
    exact ((f _ v).sym_abs k).trans (by rw [sq]; exact z.localPairs ..)
  · intro v k _
    exact ((f _ v).alt_abs k).trans (by rw [sq]; exact z.localPairs ..)

theorem spectral (hd : 0 < d) (π : I → A) :
    Spectral s Y (fun i => f (π i)) (fun x i => u x (π i)) (h.along π) C d where
  nonneg := z.nonneg
  count := z.curve.count
  size x i := ((z.twists (π i)).conductor x).coarse (Nat.cast_nonneg _) hd
  localSize i := (z.twists (π i)).localDim
  euler x i := ((z.twists (π i)).euler x).euler (z.twists (π i)).localDim
  tensor := z.traces π

end Geometry

end Moments

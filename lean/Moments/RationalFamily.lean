import Moments.Extremal
import Moments.UniformDensity

noncomputable section
open Finset
namespace Moments.Obstruction

open Real

/-- A member of the rational-base sequence, with the geometric witnesses
specified before applying the point and character counts. -/
structure Test (g n : ℕ) where
  V : Type
  [vt : Fintype V]
  [vd : DecidableEq V]
  Γ : Type
  [gt : Fintype Γ]
  s : Sites V
  Y : Γ → V → ℝ
  c : Covers s 3 (3^n+1) 0 Y
  pic : Fintype.card c.L = 1
  K : Type
  [kf : Field K]
  [kt : Fintype K]
  [kd : DecidableEq K]
  [kc : CharP K 3]
  u : Γ → Spectrum
  x : Γ
  datum : ExampleTrace K g n (u x)

attribute [instance] Test.vt Test.vd Test.gt Test.kf Test.kt Test.kd Test.kc

namespace Test

variable {g n : ℕ} (D : Test g n)

lemma count_upper :
    (Fintype.card D.Γ : ℝ) ≤ (3:ℝ)^(3^n+2) := by
  have hu : av D.c.clean ≤ 1 := by
    apply le_trans _ (av.const (Ω:=D.c.L × D.c.Ω) 1).le
    exact av.mono (fun z => by rcases D.c.binary z with hz|hz <;> simp [hz])
  let l : D.c.L := Classical.choice D.c.ln
  have he := D.c.count
  rw [D.pic,(D.c.spaces l).sections] at he
  norm_num at he
  have ht := mul_le_of_le_one_left (pow_pos (by norm_num : (0:ℝ)<3) (3^n+2)).le hu
  linarith

open scoped Classical in
/-- The witnessed event is contained in the corresponding supremum event. -/
def chance (f : ℕ → ℝ) (R : ℝ) :=
  (#{z : D.Γ | ∃ a : ℕ, 0 < a ∧ R * f a ≤ ((D.u z).rank a:ℝ)}:ℝ) / Fintype.card D.Γ

theorem mass (hn : 0 < n) {f : ℕ → ℝ} {R : ℝ}
    (h : R * f (2*n) ≤ 2*(g:ℝ)*(3^n-1)) :
    exp (-(((3:ℝ)^n+2)*log 3)) ≤ D.chance f R := by
  classical
  have hp : 0 < (Fintype.card D.Γ:ℝ) := by
    letI := Nonempty.intro D.x
    exact_mod_cast Fintype.card_pos
  have he : R * f (2*n) ≤ ((D.u D.x).rank (2*n):ℝ) := by
    rw [D.datum.peak hn,Nat.cast_mul,Nat.cast_sub (show 1 ≤ 3^n by exact Nat.one_le_pow n _ (by norm_num))]
    push_cast
    exact h
  have hz : 0 < #{z : D.Γ | ∃ a : ℕ, 0 < a ∧ R * f a ≤ ((D.u z).rank a:ℝ)} :=
    card_pos.mpr ⟨D.x,mem_filter.mpr ⟨mem_univ _,2*n,by omega,he⟩⟩
  have h1 : exp (((3:ℝ)^n+2)*log 3) = (3:ℝ)^(3^n+2) := by
    conv => rhs; rw [← exp_log (by positivity : (0:ℝ)<3^(3^n+2)), log_pow]
    push_cast
    rfl
  rw [exp_neg,h1,← one_div,chance]
  exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_iff.mpr hz) hp D.count_upper

end Test

end Moments.Obstruction

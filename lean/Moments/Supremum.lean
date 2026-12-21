import Moments.Spectrum

noncomputable section
open Finset
namespace Moments

/-- The extra index zero contributes zero, so this is the supremum over positive levels. -/
def tower (r : ℕ → ℕ) := ⨆ a, (r a:ℝ)/(a:ℝ)

def Below (r : ℕ → ℕ) (s : Spectrum) := ∀ a, 0 < a → r a ≤ s.rank a

lemma analytic_below (s : Spectrum) : Below s.rank s := fun _ _ => le_rfl

namespace Below

variable {u : Spectrum} {r : ℕ → ℕ} (h : Below r u)

include h

lemma level_le {a : ℕ} (ha : 0 < a) : r a ≤ u.size := (h a ha).trans (u.rank_le a)

lemma all_le (a : ℕ) : (r a:ℝ)/(a:ℝ) ≤ u.size := by
  by_cases ha : a = 0
  · simp [ha]
  have hp := Nat.pos_of_ne_zero ha
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp)).trans
    (by exact_mod_cast h.level_le hp)

lemma le_tower (a : ℕ) : (r a:ℝ)/(a:ℝ) ≤ tower r :=
  le_ciSup (f:=fun a => (r a:ℝ)/(a:ℝ)) ⟨u.size,by
    rintro x ⟨b,rfl⟩
    exact h.all_le b⟩ a

lemma tower_le : tower r ≤ u.size := ciSup_le h.all_le

theorem witness {R D : ℝ} (hr : 0 < R) (hd : (u.size:ℝ) ≤ D)
    (hx : R ≤ tower r) : ∃ a ∈ Icc 1 ⌊D/R⌋₊, a*R ≤ r a := by
  let F := fun a => (r a:ℝ)/(a:ℝ)
  have h0 : 0 ≤ D := (Nat.cast_nonneg _).trans hd
  let A := range (⌊2*D/R⌋₊+1)
  obtain ⟨a,_,ha⟩ := exists_max_image A F (by unfold A; exact nonempty_range_iff.mpr (by omega))
  have hB : tower r ≤ max (F a) (R/2) := by
    apply ciSup_le
    intro b
    by_cases hb : b ∈ A
    · exact (ha b hb).trans (le_max_left ..)
    · apply le_trans _ (le_max_right ..)
      have ht : ⌊2*D/R⌋₊ < b := lt_of_not_ge (fun hh => hb (mem_range.mpr (Nat.lt_succ_of_le hh)))
      have hp : 0 < b := by omega
      rw [Nat.floor_lt (by positivity),div_lt_iff₀ hr] at ht
      rw [div_le_iff₀ (by positivity)]
      linarith [show (r b:ℝ) ≤ u.size by exact_mod_cast h.level_le hp]
  have he : R ≤ (r a:ℝ)/(a:ℝ) :=
    (le_max_iff.mp (hx.trans hB)).resolve_right (by linarith)
  have hp : 0 < a := Nat.pos_of_ne_zero fun hh => by
    rw [hh,Nat.cast_zero,div_zero] at he
    exact not_le.mpr hr he
  rw [le_div_iff₀' (by positivity)] at he
  exact ⟨a,mem_Icc.mpr ⟨hp,Nat.le_floor ((le_div_iff₀ hr).mpr
    (he.trans ((show (r a:ℝ) ≤ u.size by exact_mod_cast h.level_le hp).trans hd)))⟩,he⟩

end Below

end Moments

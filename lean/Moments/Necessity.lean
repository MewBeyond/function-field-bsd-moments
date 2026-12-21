import Moments.SecondOrder
import Moments.RationalFamily

noncomputable section
open Finset
namespace Moments.Obstruction

open Real Filter Topology

variable {g : ℕ} {c b M : ℝ} {f : ℕ → ℝ}

/-- The family includes a witnessed member for every positive n. -/
abbrev Sequence (g : ℕ) := ∀ n : ℕ, 0 < n → Test g n

def Upper (D : Sequence g) (f : ℕ → ℝ) (c M : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (R : ℝ), 2 ≤ R →
    (D n hn).chance f R ≤ M*exp (-(c * R * log R))

lemma peak_frequency {n : ℕ} (hn : 0 < n) (hg : 0 < g) (hb : 0 < b)
    (hf : f (2*n) ≤ b*((2*n:ℕ):ℝ)) :
    height (g/b) n * f (2*n) ≤ 2*(g:ℝ)*(3^n-1) := by
  rw [height_eq]
  have hu : 0 < (3:ℝ)^n-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  push_cast
  field_simp

lemma exp_comparison {a z : ℝ} (hM : 0 < M) (h : exp (-a) ≤ M*exp (-z)) :
    z ≤ a + log M := by
  conv at h => rhs; lhs; rw [← exp_log hM]
  rw [← exp_add,exp_le_exp] at h
  linarith

theorem necessary (D : Sequence g) (hg : 0 < g) (hb : 0 < b) (hM : 0 < M)
    (h : Upper D f c M) (hbc : b < c*g) :
    ∀ᶠ n : ℕ in atTop, b*((2*n:ℕ):ℝ) < f (2*n) := by
  have hw : 0 < (g:ℝ)/b := by positivity
  have hz : 1 < c*((g:ℝ)/b) := by
    rw [← mul_div_assoc,lt_div_iff₀ hb,one_mul]
    exact hbc
  filter_upwards [h,eventually_gt_atTop 0,(threshold hw).eventually_ge_atTop 2,
    threshold_gap hw c (log M) hz] with n h1 hn h2 h3
  by_contra! hf
  have he := ((D n hn).mass hn (peak_frequency hn hg hb hf)).trans (h1 hn _ h2)
  exact h3.not_ge (exp_comparison hM he)

theorem no_sublinear (D : Sequence g) (hg : 0 < g) (hc : 0 < c) (hM : 0 < M)
    (hf : Tendsto (fun a : ℕ => f a / a) atTop (𝓝 0)) : ¬ Upper D f c M := by
  intro h
  have h0 : 0 < c*g := by positivity
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by change n ≤ _; omega) tendsto_id
  obtain ⟨n,⟨hn,hn'⟩,hne⟩ := ((necessary D hg (half_pos h0) hM h (half_lt_self h0)).and
    (eventually_gt_atTop 0)).and ((hf.comp ht).eventually_lt_const (half_pos h0)) |>.exists
  change f (2*n) / ((2*n:ℕ):ℝ) < _ at hne
  exact (lt_asymm hn ((div_lt_iff₀ (by positivity)).mp hne))

theorem leading_limit (D : Sequence g) (hg : 0 < g) (hM : 0 < M)
    (h : Upper D (fun a => a) c M) : c ≤ 1/g := by
  by_contra! hh
  rw [div_lt_iff₀ (by positivity)] at hh
  obtain ⟨n,hn⟩ := (necessary D hg zero_lt_one hM h hh).exists
  exact lt_irrefl _ (by simpa only [one_mul] using hn)

theorem second_limit (D : Sequence g) (hg : 0 < g) (hM : 0 < M) {δ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (R : ℝ), 2 ≤ R →
      (D n hn).chance (fun a => a) R ≤ M*exp (-(R/g*(rateLog R-δ)))) :
    log (g*log 3) ≤ δ := by
  have hw : 0 < (g:ℝ) := by positivity
  apply le_of_tendsto (second_order hw (log M))
  filter_upwards [h,eventually_gt_atTop 0,(threshold hw).eventually_ge_atTop 2]
    with n h1 hn h2
  have hm := (D n hn).mass (f:=fun a => a) hn
    (peak_frequency (f:=fun a => a) hn hg zero_lt_one (by simp))
  rw [div_one] at hm
  have he := exp_comparison hM (hm.trans (h1 hn _ h2))
  have hr : 0 < height g n := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hw] at he
  rw [remainder,sub_le_comm,le_div_iff₀ hr]
  linarith

end Moments.Obstruction

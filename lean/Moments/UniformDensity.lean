import Moments.EulerProduct

noncomputable section
open Finset
namespace Moments

open Real Filter Topology
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [AddCommGroup Ω]
  {R : V → Type} [∀ v, Fintype (R v)] [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]
  {s : Sites V} {q d g b : ℕ} {C : ℝ}
  {E : ∀ v, Ω →+ R v} {J : ∀ v, Ω →+ R v × R v}

theorem two_sided_sieve (hr : Residue s R q) (h : RiemannRoch s q d g E J)
    (hc : s.Count C) (hC : 0 ≤ C) (hg : g ≤ d+1) (hd : 2*b ≤ d)
    (hb : 2*((b:ℝ)*C*q^b) ≤ (d:ℝ)+1-2*g) :
    av (passes J (s.below (d/2))) ∈ Set.Icc
      (s.jetProduct b - q^g * ((3/4:ℝ)^b * (4*C))) (s.jetProduct b) := by
  have hrb : (s.r^b)^2 = ((q:ℝ)^b)⁻¹ := by
    rw [← pow_mul, mul_comm b, pow_mul, ← inv_pow, inv_eq_of_mul_eq_one_right hr.rate]
  rw [← div_inv_eq_mul ((b:ℝ)*C),← hrb] at hb
  refine ⟨le_trans (sub_le_sub_left ?_ _) (sieve_error hr h hc hC hg hb),?_⟩
  · gcongr
    · exact s.rp.le
    · exact s.small
  have hj := h.jet (s.below b) ((mul_le_mul_of_nonneg_left (s.small_length hc b)
    (show (0:ℝ) ≤ 2 by norm_num)).trans hb)
  unfold Sites.jetProduct
  rw [← small_exact hr _ hj]
  apply av.mono
  intro x
  unfold passes
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact False.elim (h2 fun v hv => h1 v (s.in_below.mpr ((s.in_below.mp hv).trans
      (show b ≤ d/2 by omega))))
  · norm_num
  · exact le_rfl

/-- One threshold works for all line bundles and choices of bases, even if
the section and residue space types change with the degree. -/
theorem uniform_density {ρ : ℕ → ℝ} (q g : ℕ) (h : Sites.Profile C ρ) (hC : 0 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ d ≥ n, ∀ {V Γ : Type} [Fintype V] [DecidableEq V]
      {s : Sites V} {Y : Γ → V → ℝ} (c : Covers s q d g Y),
      s.Count C → (∀ b ≤ d, s.jetProduct b = ρ b) →
      ∀ l : c.L, |av (passes (c.J l) (s.below (d/2))) - ⨅ b, ρ b| < ε := by
  obtain ⟨u,hu⟩ := Metric.tendsto_atTop.mp (Sites.product_limit h hC).1 (ε/2) (by positivity)
  have hx : Tendsto (fun k : ℕ => (q:ℝ)^g * ((3/4:ℝ)^k * (4*C))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
      (by norm_num)).mul_const (4*C)).const_mul ((q:ℝ)^g))
  obtain ⟨v,hv⟩ := Metric.tendsto_atTop.mp hx (ε/2) (by positivity)
  let b := max u v
  have he := hu b (le_max_left _ _)
  have ht := hv b (le_max_right _ _)
  rw [Real.dist_eq,abs_lt] at he
  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  obtain ⟨n,hn⟩ := exists_nat_gt (2*((b:ℝ)*C*q^b) + 2*g)
  refine ⟨n+g+2*b,?_⟩
  intro d hd V' Γ _ _ s' Y c hc hs l
  have hb : 2*((b:ℝ)*C*q^b) ≤ (d:ℝ)+1-2*g := by
    linarith [show (n:ℝ) ≤ d by exact_mod_cast (show n ≤ d by omega)]
  have hz := two_sided_sieve (R:=c.R) (E:=c.E l) (J:=c.J l) c.hr (c.spaces l) hc hC
    (by omega) (by omega) hb
  rw [hs b (by omega),Set.mem_Icc] at hz
  rw [abs_lt]
  constructor <;> linarith

variable {Γ : Type} [Fintype Γ] {Y : Γ → V → ℝ}

/-- Character count relative to the unfiltered section mass. -/
def normalizedCount (c : Covers s q d g Y) : ℝ :=
  ((q-1:ℕ):ℝ)*Fintype.card Γ/(2*Fintype.card c.L*(q:ℝ)^(d+1-g))

theorem count_exact (c : Covers s q d g Y) : normalizedCount c = av c.clean := by
  let l : c.L := Classical.choice c.ln
  have h1 : 0 < (Fintype.card c.Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : 0 < (Fintype.card c.L:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold normalizedCount
  rw [← Nat.cast_pow,← (c.spaces l).sections,div_eq_iff (by positivity),c.count]
  ring

theorem character_asymptotic {ρ : ℕ → ℝ} (q g : ℕ) (h : Sites.Profile C ρ)
    (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ d ≥ n, ∀ {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
      {s : Sites V} {Y : Γ → V → ℝ} (c : Covers s q d g Y),
      s.Count C → (∀ b ≤ d, s.jetProduct b = ρ b) →
      |normalizedCount c - ⨅ b, ρ b| < ε := by
  obtain ⟨n,hn⟩ := uniform_density q g h hC (ε/2) (by positivity)
  refine ⟨n,?_⟩
  intro d hd V' Γ' _ _ _ s' Y' c hc hs
  have he := hn d hd c hc hs
  rw [count_exact,av.product,abs_lt]
  have hl := av.mono (f:=fun _ : c.L => (⨅ b, ρ b) - ε/2)
    (g:=fun l => av fun x => c.clean (l,x))
    (fun l => sub_le_iff_le_add'.mpr (by
      change (⨅ b, ρ b) ≤ _ + av (passes (c.J l) (s'.below (d/2)))
      linarith [(abs_lt.mp (he l)).1]))
  have hu := av.mono (g:=fun _ : c.L => (⨅ b, ρ b) + ε/2)
    (f:=fun l => av fun x => c.clean (l,x))
    (fun l => by
      change av (passes (c.J l) (s'.below (d/2))) ≤ _
      linarith [(abs_lt.mp (he l)).2])
  rw [av.const] at hl hu
  constructor <;> linarith

end Moments

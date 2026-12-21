import Moments.Jets

noncomputable section
open Finset
namespace Moments

open Real
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [AddCommGroup Ω]
  {R : V → Type} [∀ v, Fintype (R v)] [∀ v, Field (R v)] [∀ v, DecidableEq (R v)]
  {s : Sites V} {q d g b : ℕ} {C : ℝ}
  {E : ∀ v, Ω →+ R v} {J : ∀ v, Ω →+ R v × R v}

omit [Fintype Ω] [∀ v, Fintype (R v)] in
lemma sieve_union (s : Sites V) (d b : ℕ) (J : ∀ v, Ω →+ R v × R v) (x : Ω) :
    passes J (s.below b) x -
      (∑ v ∈ (s.below (d/2)).filter (fun v => b < s.deg v), if J v x = 0 then (1:ℝ) else 0)
      ≤ passes J (s.below (d/2)) x := by
  let t := (s.below (d/2)).filter (fun v => b < s.deg v)
  let f : V → ℝ := fun v => if J v x = 0 then 1 else 0
  have hf (v : V) : 0 ≤ f v := by unfold f; split <;> simp
  have hz : 0 ≤ ∑ v ∈ t, f v := sum_nonneg (fun _ _ => hf _)
  change passes J (s.below b) x - (∑ v ∈ t, f v) ≤ _
  unfold passes
  split_ifs with h1 h2 h3
  · linarith
  · push Not at h2
    obtain ⟨v,hv,he⟩ := h2
    have h : b < s.deg v := lt_of_not_ge (fun hc => h1 v (s.in_below.mpr hc) he)
    have hw := single_le_sum (f:=f) (fun i _ => hf i) (show v ∈ t from mem_filter.mpr ⟨hv,h⟩)
    rw [show f v = 1 from if_pos he] at hw
    linarith
  · linarith
  · linarith

theorem sieve_error (hr : Residue s R q) (h : RiemannRoch s q d g E J)
    (hc : s.Count C) (hC : 0 ≤ C) (hg : g ≤ d+1)
    (hb : 2*((b:ℝ)*C / (s.r^b)^2) ≤ (d:ℝ)+1-2*g) :
    (∏ v ∈ s.below b, (1-(s.w v^2)^2)) - q^g * (s.r^b*(4*C)) ≤
      av (passes J (s.below (d/2))) := by
  have hj := h.jet (s.below b) ((mul_le_mul_of_nonneg_left (s.small_length hc b)
    (show (0:ℝ) ≤ 2 by norm_num)).trans hb)
  rw [← small_exact hr _ hj]
  have he := av.mono (sieve_union s d b J)
  rw [av.sub, av.sum _ (fun v x => if J v x = 0 then 1 else 0)] at he
  refine le_trans (sub_le_sub_left ?_ _) he
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.sieve_tail hc hC b (d/2)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have h1 := s.in_below.mp (mem_filter.mp hv).1
  exact jet_loss hr h hg v (by omega)

def baseMass (C : ℝ) : ℝ := exp (-(8*C)) / 2

lemma baseMass_pos (C : ℝ) : 0 < baseMass C := by unfold baseMass; positivity

structure SieveSize (q g : ℕ) (C : ℝ) (d : ℕ) : Prop where
  enough : g ≤ d+1
  cut : ∃ b : ℕ, 2*((b:ℝ)*C*q^b) ≤ (d:ℝ)+1-2*g ∧
    q^g * ((3/4:ℝ)^b * (4*C)) ≤ baseMass C

theorem sieve_eventually (q g : ℕ) (hC : 0 ≤ C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, SieveSize q g C d := by
  have hx : 0 < baseMass C / ((q:ℝ)^g * (4*C) + 1) :=
    div_pos (baseMass_pos C) (by positivity)
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hx (show (3/4:ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hb
  obtain ⟨n,hn⟩ := exists_nat_gt (2*((b:ℝ)*C*q^b) + 2*g)
  refine ⟨n+g,fun d hd => ⟨by omega,b,?_,?_⟩⟩
  · linarith [show (n:ℝ) ≤ d by exact_mod_cast (show n ≤ d by omega)]
  · linarith [show 0 < (3/4:ℝ)^b by positivity]

theorem positive_density (hr : Residue s R q) (h : RiemannRoch s q d g E J)
    (hc : s.Count C) (hC : 0 ≤ C) (hs : SieveSize q g C d) :
    baseMass C ≤ av (passes J (s.below (d/2))) := by
  obtain ⟨b,hb,ht⟩ := hs.cut
  have hrb : (s.r^b)^2 = ((q:ℝ)^b)⁻¹ := by
    rw [← pow_mul, mul_comm b, pow_mul, ← inv_pow, inv_eq_of_mul_eq_one_right hr.rate]
  rw [← div_inv_eq_mul ((b:ℝ)*C),← hrb] at hb
  refine le_trans ?_ (sieve_error hr h hc hC hs.enough hb)
  have he := s.product_density hc hC b
  have hp := pow_le_pow_left₀ s.rp.le s.small b
  have hw : q^g * (s.r^b * (4*C)) ≤ baseMass C := by
    refine le_trans ?_ ht
    gcongr
  unfold baseMass at *
  linarith

end Moments

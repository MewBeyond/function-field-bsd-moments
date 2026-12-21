import Moments.Fejer
import Moments.Euler

noncomputable section
open Finset
namespace Moments.Fejer

variable {a J : ℕ} {R M D : ℝ}

def order (M : ℝ) (a : ℕ) := ⌈M/a⌉₊

def mask (M : ℝ) (a n : ℕ) : ℝ :=
  if a ∣ n ∧ (n:ℝ) < M then 1-(n:ℝ)/(a*order M a) else 0

lemma order_lt (ha : 0 < a) (j : ℕ) : j < order M a ↔ (a:ℝ)*j < M := by
  rw [order,Nat.lt_ceil,lt_div_iff₀ (by positivity),mul_comm]

lemma order_pos (ha : 0 < a) (hm : 0 < M) : 0 < order M a :=
  (order_lt ha 0).mpr (by simpa)

lemma scale_ge (ha : 0 < a) (M : ℝ) : M ≤ (a:ℝ)*order M a := by
  rw [← div_le_iff₀' (by positivity)]
  exact Nat.le_ceil _

lemma test (ha : 0 < a) (hM : 0 < M) : Sites.Test (mask M a) 1 ⌊M⌋₊ := by
  constructor
  · intro n hn
    exact if_neg (fun h => (not_lt_of_ge (Nat.le_floor h.2.le)) hn)
  intro n _
  have he := (scale_ge ha M)
  unfold mask
  split_ifs with h
  · have h0 : 0 ≤ (n:ℝ)/(a*order M a) := by positivity
    have h1 : (n:ℝ)/(a*order M a) ≤ 1 :=
      (div_le_one (hM.trans_le he)).mpr (h.2.le.trans he)
    rw [abs_le]
    constructor <;> linarith
  · simp

lemma mask_mul (ha : 0 < a) (hM : 0 < M) {j : ℕ} (hj : j ≤ order M a) :
    mask M a (a*j) = slope (order M a) j := by
  have h0 := order_pos ha hM
  unfold mask slope
  rcases lt_or_eq_of_le hj with h|h
  · rw [if_pos ⟨dvd_mul_right ..,by rw [Nat.cast_mul]; exact (order_lt ha j).mp h⟩,Nat.cast_mul]
    field_simp
  · rw [h,if_neg (by push Not; intro _; rw [Nat.cast_mul]; exact scale_ge ha _),
      div_self (by positivity),sub_self]

theorem peak (s : Spectrum) (a : ℕ) (hj : 0 < J) :
    (J:ℝ)*s.rank a ≤ s.size + 2*∑ j ∈ Icc 1 J, slope J j * s.tr (a*j) := by
  have ht (i : Fin s.size) := lower (show ‖s.root i ^ a‖ = 1 by rw [norm_pow,s.unit,one_pow]) hj
  have hu := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=univ),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  simp only [← mul_sum] at hu
  rw [s.rank_sum,mul_sum]
  simp only [mul_ite,mul_one,mul_zero,Spectrum.tr,pow_mul]
  exact hu

lemma filter_identity (s : Spectrum) (ha : 0 < a) (hM : 0 < M) :
    (∑ l ∈ Icc 1 ⌊M⌋₊, mask M a l * s.tr l) =
      ∑ j ∈ Icc 1 (order M a), slope (order M a) j * s.tr (a*j) := by
  have hf := sum_mult ha (fun l => mask M a l * s.tr l) ⌊M⌋₊
  have he (l : ℕ) : (if a ∣ l then mask M a l * s.tr l else 0) = mask M a l * s.tr l := by
    by_cases h : a ∣ l <;> simp [mask,h]
  simp_rw [he] at hf
  rw [← hf]
  have ht : ⌊M⌋₊ / a ≤ order M a := by
    have h1 := Nat.div_mul_le_self ⌊M⌋₊ a
    have h2 : ((⌊M⌋₊ / a:ℕ):ℝ)*a ≤ M :=
      (show ((⌊M⌋₊ / a:ℕ):ℝ)*a ≤ ⌊M⌋₊ by exact_mod_cast h1).trans (Nat.floor_le hM.le)
    have h3 := (le_div_iff₀ (show (0:ℝ)<a by positivity)).mpr h2
    exact_mod_cast h3.trans (Nat.le_ceil (M/a))
  refine Eq.trans ?_ (sum_subset (Icc_subset_Icc le_rfl ht) ?_)
  · exact sum_congr rfl fun j hj => by rw [mask_mul ha hM ((mem_Icc.mp hj).2.trans ht)]
  intro j hj hj'
  have hu : j = order M a := by
    refine (mem_Icc.mp hj).2.eq_or_lt.resolve_right fun hh => hj' ?_
    refine mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(Nat.le_div_iff_mul_le ha).mpr ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_mul,mul_comm]
    exact ((order_lt ha j).mp hh).le
  have h0 := order_pos ha hM
  rw [hu,slope,div_self (by positivity),sub_self,zero_mul]

lemma peak_bound (s : Spectrum) (ha : 0 < a) (hM : 0 < M)
    (hs : (s.size:ℝ) ≤ D) (hr : a*R ≤ s.rank a) :
    ((order M a:ℝ)*a*R-D)/2 ≤ ∑ l ∈ Icc 1 ⌊M⌋₊, mask M a l * s.tr l := by
  rw [filter_identity s ha hM]
  linarith [peak s a (order_pos ha hM),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (order M a))]

end Moments.Fejer

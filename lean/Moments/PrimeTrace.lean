import Moments.PointTrace
import Moments.Period

noncomputable section
open Finset
namespace Moments.Sites

open Real

variable {V : Type} [Fintype V] (s : Sites V) {C : ℝ} {M e : ℕ}
    {F : V → ℕ → ℝ} {H : Spectrum}

lemma closed_trace (hc : s.Count C) (hC : 0 ≤ C) (ht : s.Trace C M F H)
    {n : ℕ} (hn : n ∈ Icc 1 M) :
    |(∑ v ∈ s.layer n, s.w v ^ 2 * F v 1) - H.tr n / n| ≤ (C^2+C)*s.r^n := by
  have hp : 0 < n := (mem_Icc.mp hn).1
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hr := s.rp
  have hb := s.shorter_places hc hC ht.1 hp
  rw [abs_sub_comm] at hb
  have hz := (abs_sub_le _ (s.pointSum F n) (H.tr n)).trans (add_le_add hb (ht.2 n hn))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  conv_lhs => lhs; rw [← abs_of_pos (by positivity : (0:ℝ)<n)]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith [le_mul_of_one_le_left (by positivity : 0 ≤ C*s.r^n) hm]

def Taper (M : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 M, 0 ≤ f n ∧ f n ≤ 1 ∧ 1-f n ≤ 8*((n:ℝ)/M)

lemma square_taper (M : ℕ) : Taper M (fun n => weight M n ^ 2) :=
  fun n _ => ⟨sq_nonneg _, pow_le_one₀ (weight_nonneg _ _) (weight_le _ _), w_loss_sq M n⟩

lemma second_taper (M : ℕ) : Taper M (fun n => weight M (2*n)) :=
  fun n _ => ⟨weight_nonneg _ _, weight_le _ _, w_loss_two M n⟩

lemma taper_trace (hc : s.Count C) (hC : 0 ≤ C) (ht : s.Trace C M F H)
    {f : ℕ → ℝ} (hw : Taper M f) {n : ℕ} (hn : n ∈ Icc 1 M) :
    |f n * (∑ v ∈ s.layer n, s.w v ^ 2 * F v 1) - H.tr n/n| ≤
       (C^2+C)*s.r^n + 8*(H.size:ℝ)/M := by
  have hp : 0 < n := (mem_Icc.mp hn).1
  obtain ⟨h1,h2,h3⟩ := hw n hn
  refine (abs_sub_le _ (f n * (H.tr n/n)) _).trans (add_le_add ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (s.closed_trace hc hC ht hn)
  · rw [abs_sub_comm, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2), abs_div,
      abs_of_pos (by positivity : (0:ℝ)<n)]
    calc
      _ ≤ 8*((n:ℝ)/M) * (H.size/(n:ℝ)) := by gcongr; exact H.tr_abs n
      _ = _ := by field_simp

def traceCost (C : ℝ) (H : Spectrum) (e : ℕ) : ℝ :=
  (C^2+C)*4 + 8*H.size + Period.cost H e

def weighted (F : V → ℕ → ℝ) (e M : ℕ) (f : ℕ → ℝ) :=
  ∑ v ∈ s.below M, if e ∣ s.deg v then f (s.deg v) * (s.w v^2 * F v 1) else 0

theorem weight_trace (hc : s.Count C) (hC : 0 ≤ C) (ht : s.Trace C M F H)
    (he : 0 < e) (hM : 0 < M) {f : ℕ → ℝ} (hw : Taper M f) :
    |s.weighted F e M f - (H.rank e:ℝ)*log M/e| ≤ traceCost C H e := by
  have h : s.weighted F e M f =
      ∑ n ∈ Icc 1 M, if e ∣ n then f n * ∑ v ∈ s.layer n, s.w v^2 * F v 1 else 0 := by
    rw [weighted, s.by_degree]
    apply sum_congr rfl
    intro n _
    split_ifs with hd
    · rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [s.in_layer.mp hv, if_pos hd]
    · exact sum_eq_zero (fun v hv => if_neg (by rwa [s.in_layer.mp hv]))
  rw [h]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (Period.trace H he hM))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans
    (le_trans (b := ∑ n ∈ Icc 1 M, ((C^2+C)*s.r^n + 8*(H.size:ℝ)/M)) (sum_le_sum ?_) ?_)
  · intro n hn
    split_ifs
    · exact s.taper_trace hc hC ht hw hn
    · have := s.rp
      rw [sub_zero,abs_zero]
      positivity
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
      mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
    gcongr
    exact geom_icc s.rp.le s.small _

end Moments.Sites

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

namespace GowersPop4

open Finset Real Complex

noncomputable def eChar (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

lemma eChar_norm (q : ℕ) (t : ZMod q) : ‖eChar q t‖ = 1 := by
  unfold eChar
  rw [show 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma fourier_sq_le_sq_card (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (r : ZMod q) :
    ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
  have h1 : ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ≤ (q : ℝ) := by
    calc ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖
        ≤ ∑ x : ZMod q, ‖(g x : ℂ) * eChar q (x * r)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
          exact hg x
      _ = (q : ℝ) := by simp [ZMod.card]
  nlinarith [norm_nonneg (∑ x : ZMod q, (g x : ℂ) * eChar q (x * r))]

lemma popular_extract {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ℝ) {M η : ℝ}
    (hM : 0 < M) (hFM : ∀ i, F i ≤ M) (hη : 0 ≤ η)
    (hsum : (Fintype.card ι : ℝ) * M * η ≤ ∑ i : ι, F i) :
    ∃ H : Finset ι,
      (Fintype.card ι : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
      ∀ i ∈ H, M * η / 2 ≤ F i := by
  classical
  let H : Finset ι := Finset.univ.filter (fun i => M * η / 2 ≤ F i)
  refine ⟨H, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hH_le : ∑ i ∈ H, F i ≤ (H.card : ℝ) * M := by
    calc ∑ i ∈ H, F i ≤ ∑ _i ∈ H, M := Finset.sum_le_sum fun i _ => hFM i
      _ = (H.card : ℝ) * M := by simp
  have hHc_le : ∑ i ∈ Finset.univ \ H, F i ≤ (Fintype.card ι : ℝ) * (M * η / 2) := by
    calc ∑ i ∈ Finset.univ \ H, F i
        ≤ ∑ _i ∈ Finset.univ \ H, (M * η / 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have : ¬ (M * η / 2 ≤ F i) := fun hge =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
          linarith
      _ = ((Finset.univ \ H).card : ℝ) * (M * η / 2) := by simp
      _ ≤ (Fintype.card ι : ℝ) * (M * η / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_univ)
  have htot : (Fintype.card ι : ℝ) * M * η ≤ (H.card : ℝ) * M + (Fintype.card ι : ℝ) * (M * η / 2) := by
    linarith [hsum, Finset.sum_sdiff (f := F) (Finset.subset_univ H), hH_le, hHc_le]
  exact le_of_mul_le_mul_right (by linarith) hM

end GowersPop4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro q _ f ξ η hf hη hsum
  have hM : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos q))
  let F : ZMod q × ZMod q → ℝ := fun p =>
    ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
      GowersPop4.eChar q (x * ξ p.1 p.2)‖ ^ 2
  have hFM : ∀ p : ZMod q × ZMod q, F p ≤ (q : ℝ) ^ 2 := fun p => by
    refine GowersPop4.fourier_sq_le_sq_card q
      (fun x => f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2)) (fun x => ?_) (ξ p.1 p.2)
    simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + p.1)))
      (abs_nonneg _) (hf (x + p.2))) (abs_nonneg _) (hf (x + p.1 + p.2))
  have hsum' : (Fintype.card (ZMod q × ZMod q) : ℝ) * (q : ℝ) ^ 2 * η ≤ ∑ p : ZMod q × ZMod q, F p := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Fintype.sum_prod_type,
      show (q : ℝ) * (q : ℝ) * (q : ℝ) ^ 2 * η = (q : ℝ) ^ 4 * η by ring]
    exact hsum
  obtain ⟨H, hHcard, hHpt⟩ := GowersPop4.popular_extract F hM hFM hη hsum'
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at hHcard
  exact ⟨H, hHcard, hHpt⟩

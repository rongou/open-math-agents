import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

namespace GowersPop3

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

end GowersPop3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro q _ f ξ η hf hη hsum
  have hM : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos q))
  let F : ZMod q → ℝ := fun h =>
    ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * GowersPop3.eChar q (x * ξ h)‖ ^ 2
  have hFM : ∀ h : ZMod q, F h ≤ (q : ℝ) ^ 2 := fun h => by
    refine GowersPop3.fourier_sq_le_sq_card q (fun x => f x * f (x + h)) (fun x => ?_) (ξ h)
    simpa [abs_mul] using mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) zero_le_one
  have hsum' : (q : ℝ) * (q : ℝ) ^ 2 * η ≤ ∑ h : ZMod q, F h := by
    rw [show (q : ℝ) * (q : ℝ) ^ 2 * η = (q : ℝ) ^ 3 * η by ring]
    exact hsum
  classical
  let H : Finset (ZMod q) := Finset.univ.filter (fun h => (q : ℝ) ^ 2 * η / 2 ≤ F h)
  refine ⟨H, ?_, fun h hh => (Finset.mem_filter.mp hh).2⟩
  have hH_le : ∑ h ∈ H, F h ≤ (H.card : ℝ) * (q : ℝ) ^ 2 := by
    calc ∑ h ∈ H, F h ≤ ∑ _h ∈ H, (q : ℝ) ^ 2 := Finset.sum_le_sum fun h _ => hFM h
      _ = (H.card : ℝ) * (q : ℝ) ^ 2 := by simp
  have hHc_le : ∑ h ∈ Finset.univ \ H, F h ≤ (q : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by
    calc ∑ h ∈ Finset.univ \ H, F h
        ≤ ∑ _h ∈ Finset.univ \ H, ((q : ℝ) ^ 2 * η / 2) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have : ¬ ((q : ℝ) ^ 2 * η / 2 ≤ F h) := fun hge =>
            (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hge⟩)
          linarith
      _ = ((Finset.univ \ H).card : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by simp
      _ ≤ (q : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.subset_univ (Finset.univ \ H))).trans_eq
            ((Finset.card_univ (α := ZMod q)).trans (ZMod.card q))
  have htot : (q : ℝ) * (q : ℝ) ^ 2 * η ≤ (H.card : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) * ((q : ℝ) ^ 2 * η / 2) := by
    linarith [hsum', Finset.sum_sdiff (f := F) (Finset.subset_univ H), hH_le, hHc_le]
  exact le_of_mul_le_mul_right (by linarith) hM

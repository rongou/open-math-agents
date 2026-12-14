import OMAStatements.S_mo_233369
import Mathlib

/-!
# Preventing escape of normalized row differences

On a finite time interval, suppose a single finite set captures three quarters
of the variation of the difference of two rows, even as that variation becomes
small. Short transitions should separate any two distributions satisfying
this concentration bound. Propagate equality backwards along a finite mesh.
-/

namespace OMA.R_mo_233369_R1

open OMA.S_mo_233369

/-- Fixed finite core. Near zero the diagonal is uniformly close to one
on K, so off-diagonal leakage should be too small for cancellation. -/
def H1 : Prop :=
  ∀ (S : Type) [Countable S] (P : ℝ → S → S → ℝ), IsTransitionFunction P →
    ∀ K : Finset S, ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      ∀ u v : S → ℝ, Summable u → Summable v →
        3 * (∑' k, |u k - v k|) ≤ 4 * (∑ k ∈ K, |u k - v k|) →
        (∀ l, (∑' k, u k * P h k l) = ∑' k, v k * P h k l) → u = v

/-- Uniform concentration relative to total variation, including near a
possible first collision. Ordinary tightness alone does not give this. -/
def H2 : Prop :=
  ∀ (S : Type) [Countable S] (P : ℝ → S → S → ℝ), IsTransitionFunction P →
    ∀ i j : S, i ≠ j → ∀ T : ℝ, 0 ≤ T → ∃ K : Finset S, ∀ s : ℝ, 0 ≤ s → s ≤ T →
      3 * (∑' k, |P s i k - P s j k|) ≤ 4 * (∑ k ∈ K, |P s i k - P s j k|)

theorem main : H1 → H2 → type_of% @OMA.S_mo_233369.main := by
  classical
  intro localSep tight S _ P hP T hT i j hij
  obtain ⟨K, core⟩ := tight S P hP i j hij T hT
  obtain ⟨δ, pos, sep⟩ := localSep S P hP K
  have start : P 0 i ≠ P 0 j := by
    intro eq
    have h := congrFun eq i
    rw [hP.initial, hP.initial] at h
    simp [Ne.symm hij] at h
  have distinct (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      t ≤ (n : ℝ) * δ → P t i ≠ P t j := by
    induction n with
    | zero =>
      intro t ht _ bound
      simp only [Nat.cast_zero, zero_mul] at bound
      rw [le_antisymm bound ht]
      exact start
    | succ n ih =>
      intro t ht hT' bound eq
      rcases ht.eq_or_lt with zero | positive
      · rw [← zero] at eq
        exact start eq
      rw [Nat.cast_succ, add_mul, one_mul] at bound
      let h := min t δ
      have hpos : 0 < h := lt_min positive pos
      have ht' : h ≤ t := min_le_left _ _
      have hd : h ≤ δ := min_le_right _ _
      have hs : 0 ≤ t - h := sub_nonneg.mpr ht'
      have hsT : t - h ≤ T := by linarith
      have hsn : t - h ≤ (n : ℝ) * δ := by
        unfold h
        rcases le_total t δ with hle | hle
        · rw [min_eq_left hle, sub_self]
          positivity
        · rw [min_eq_right hle]
          linarith
      apply ih (t - h) hs hsT hsn
      apply sep h hpos hd _ _ (hP.summable _ hs i) (hP.summable _ hs j) (core _ hs hsT)
      intro l
      rw [← hP.chapman_kolmogorov _ _ hs hpos.le i l,
          ← hP.chapman_kolmogorov _ _ hs hpos.le j l, sub_add_cancel]
      exact congrFun eq l
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  exact distinct n T hT le_rfl ((div_lt_iff₀ pos).mp hn).le

end OMA.R_mo_233369_R1

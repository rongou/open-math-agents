import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1
import Mathlib

/-!
# Replacing the exceptional product by a reciprocal sum

Separate small repeated prime divisors from a sparsity estimate.
The union bound for the losses (k+3)/(z+1) controls the reciprocal
of the full product and ensures every denominator is positive.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1

/-- For each fixed small prime, bound the repeated support in its presence. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    q < 128 → q ∈ S → S.card ≤ K

/-- With only large repeated primes, require sparsity beyond some size. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q) → K < S.card →
    ∑ q ∈ S, (((S.card : ℚ) + 3) / ((q : ℚ) + 1)) ≤ 4 / 2101

section Helpers

private lemma loss (x : ℕ → ℚ) (s : Finset ℕ)
    (hs : ∀ z ∈ s, 0 ≤ x z ∧ x z ≤ 1) :
    1 - ∑ z ∈ s, x z ≤ ∏ z ∈ s, (1 - x z) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hx := hs a (Finset.mem_insert_self _ _)
    have h : ∀ z ∈ s, 0 ≤ x z ∧ x z ≤ 1 :=
      fun z hz => hs z (Finset.mem_insert_of_mem hz)
    have hsum : 0 ≤ ∑ z ∈ s, x z := Finset.sum_nonneg fun z hz => (h z hz).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 - x a) * (1 - ∑ z ∈ s, x z) := by
        nlinarith only [mul_nonneg hx.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hx.2)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1.H2 := by
  intro h₁ h₂ _ _
  unfold H1 at h₁
  choose B hb using h₁
  obtain ⟨K, hk⟩ := h₂
  refine ⟨max K ((Finset.range 128).sup B), ?_⟩
  intro n hn he hd hsq S hs bad
  by_contra! big
  have large : ∀ z ∈ S, 128 ≤ z := by
    intro z hz
    by_contra! small
    have le := hb z n hn he hd hsq S hs small hz
    exact (not_le_of_gt big) (le.trans ((Finset.le_sup (f := B)
      (Finset.mem_range.mpr small)).trans (le_max_right _ _)))
  let x := fun z : ℕ => ((S.card : ℚ) + 3) / ((z : ℚ) + 1)
  have hx : ∀ z : ℕ, 0 ≤ x z := by intro z; dsimp [x]; positivity
  have sum : ∑ z ∈ S, x z ≤ 4 / 2101 :=
    hk n hn he hd hsq S hs large (lt_of_le_of_lt (le_max_left _ _) big)
  have lt : ∀ z ∈ S, x z < 1 := by
    intro z hz
    exact lt_of_le_of_lt ((Finset.single_le_sum (f := x) (fun i _ => hx i) hz).trans sum)
      (by norm_num)
  have pos : ∀ z ∈ S, (S.card : ℚ) + 3 < (z : ℚ) + 1 := by
    intro z hz
    simpa only [one_mul] using
      (div_lt_iff₀ (by positivity : (0 : ℚ) < z + 1)).mp (lt z hz)
  apply bad
  refine ⟨fun z hz => ⟨large z hz, ?_⟩, ?_⟩
  · have h : S.card + 3 < z + 1 := by exact_mod_cast pos z hz
    omega
  · let f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
    have hf : ∀ z ∈ S, 0 < (z : ℚ) - 2 - S.card := by
      intro z hz
      linarith [pos z hz]
    have hp : 0 ≤ ∏ z ∈ S, f z :=
      Finset.prod_nonneg fun z hz => div_nonneg (by positivity) (hf z hz).le
    have iden : (∏ z ∈ S, f z) * (∏ z ∈ S, (1 - x z)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro z hz
      have den := (hf z hz).ne'
      have num : (z : ℚ) + 1 ≠ 0 := by positivity
      dsimp [f, x]
      field_simp
      <;> ring
    have lo : (2097 : ℚ) / 2101 ≤ ∏ z ∈ S, (1 - x z) :=
      le_trans (by linarith) (loss x S fun z hz => ⟨hx z, (lt z hz).le⟩)
    have h := mul_le_mul_of_nonneg_left lo hp
    rw [iden] at h
    change (∏ z ∈ S, f z) ≤ 2101 / 2097
    linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1

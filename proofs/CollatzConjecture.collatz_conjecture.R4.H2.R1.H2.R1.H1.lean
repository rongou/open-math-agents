-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1

/-! Bound the harmonic mass by summing dyadic fibers over odd and Syracuse representatives. -/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1

open scoped Classical

private def good (r : ℕ) : Prop := r % 6 = 1 ∨ r % 6 = 5

private def weight (n : ℕ) : ℚ := 1 / n

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma sum_weight_mono {s t : Finset ℕ} (h : s ⊆ t) :
    ∑ n ∈ s, weight n ≤ ∑ n ∈ t, weight n :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun n _ _ => weight_nonneg n)

/-- Removing the dyadic factor preserves membership in a set closed under halving. -/
private lemma odd_part {S : ℕ → Prop}
    (half : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) {n : ℕ} (hn : 0 < n) (hS : S n) :
    ∃ k r : ℕ, n = 2 ^ k * r ∧ 0 < r ∧ Odd r ∧ S r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : Odd n
    · exact ⟨0, n, by simp, hn, ho, hS⟩
    · have he : n % 2 = 0 := by
        rw [Nat.odd_iff] at ho
        omega
      have hn' : n = 2 * (n / 2) := by omega
      obtain ⟨k, r, heq, hr, hro, hSr⟩ :=
        ih (n / 2) (by omega) (by omega) (half _ (by omega) (hn' ▸ hS))
      have hfactor : n = 2 ^ (k + 1) * r := by
        calc
          n = 2 * (n / 2) := hn'
          _ = 2 ^ (k + 1) * r := by rw [heq, pow_succ', mul_assoc]
      exact ⟨k + 1, r, hfactor, hr, hro, hSr⟩

private lemma dyadic_weight (k r : ℕ) :
    weight (2 ^ k * r) = (1 / 2 : ℚ) ^ k / r := by
  rw [weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_div]

private lemma geom_bound (K : ℕ) : ∑ k ∈ Finset.range K, (1 / 2 : ℚ) ^ k ≤ 2 := by
  have h := geom_sum_mul_neg (1 / 2 : ℚ) K
  have hp : 0 ≤ (1 / 2 : ℚ) ^ K := by positivity
  linarith

/-- Each source can be charged to a distinct pair consisting of a target and a dyadic exponent. -/
private lemma charge {s t : Finset ℕ} {K : ℕ} {f : ℕ → ℕ × ℕ} {C : ℚ}
    (hC : 0 ≤ C) (hmem : ∀ n ∈ s, f n ∈ t ×ˢ Finset.range K)
    (hinj : Set.InjOn f (↑s : Set ℕ))
    (hle : ∀ n ∈ s, weight n ≤ C * weight (f n).1 * (1 / 2 : ℚ) ^ (f n).2) :
    ∑ n ∈ s, weight n ≤ (2 * C) * ∑ r ∈ t, weight r := by
  let w : ℕ × ℕ → ℚ := fun p => C * weight p.1 * (1 / 2 : ℚ) ^ p.2
  calc
    _ ≤ ∑ n ∈ s, w (f n) := Finset.sum_le_sum hle
    _ = ∑ p ∈ s.image f, w p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ t ×ˢ Finset.range K, w p :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
          exact hmem n hn)
        (fun p _ _ => by
          dsimp [w]
          exact mul_nonneg (mul_nonneg hC (weight_nonneg _)) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      change ∑ k ∈ Finset.range K, C * weight r * (1 / 2 : ℚ) ^ k ≤ _
      rw [← Finset.mul_sum]
      calc
        _ ≤ C * weight r * 2 :=
          mul_le_mul_of_nonneg_left (geom_bound K) (mul_nonneg hC (weight_nonneg _))
        _ = _ := by ring

private lemma halve_bound {S : ℕ → Prop} (X : ℕ)
    (half : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) :
    ∑ n ∈ (Finset.Ico 1 X).filter S, weight n ≤
      2 * ∑ r ∈ (Finset.Ico 1 X).filter (fun r => Odd r ∧ S r), weight r := by
  let s := (Finset.Ico 1 X).filter S
  let t := (Finset.Ico 1 X).filter (fun r => Odd r ∧ S r)
  have hpair : ∀ n ∈ s, ∃ p : ℕ × ℕ,
      p ∈ t ×ˢ Finset.range X ∧ n = 2 ^ p.2 * p.1 := by
    intro n hn
    obtain ⟨hnI, hSn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnX⟩ := Finset.mem_Ico.mp hnI
    obtain ⟨k, r, heq, hr, ho, hSr⟩ := odd_part half hnpos hSn
    have hrn : r ≤ n := by
      rw [heq, mul_comm]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hkn : k < n := by
      rw [heq]
      exact (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).trans_le
        (Nat.le_mul_of_pos_right _ hr)
    exact ⟨(r, k), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr, hrn.trans_lt hnX⟩, ho, hSr⟩,
        Finset.mem_range.mpr (hkn.trans hnX)⟩, heq⟩
  choose! f hf using hpair
  have h := charge (s := s) (t := t) (K := X) (f := f) (C := 1) (by norm_num)
    (fun n hn => (hf n hn).1)
    (by
      intro n hn m hm hf_eq
      exact (hf n hn).2.trans
        ((congrArg (fun p : ℕ × ℕ => 2 ^ p.2 * p.1) hf_eq).trans (hf m hm).2.symm))
    (by
      intro n hn
      apply le_of_eq
      calc
        weight n = weight (2 ^ (f n).2 * (f n).1) := congrArg weight (hf n hn).2
        _ = _ := by rw [dyadic_weight, one_mul, weight]; ring)
  simpa only [mul_one] using h

private lemma syracuse_pair {S : ℕ → Prop} {X u : ℕ}
    (half : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (step : ∀ u : ℕ, 3 ≤ u → Odd u → S u → S (3 * u + 1))
    (hu : 3 ≤ u) (huX : u < X) (ho : Odd u) (hSu : S u) :
    ∃ p : ℕ × ℕ, p ∈ ((Finset.Ico 1 (2 * X)).filter (fun r => good r ∧ S r)) ×ˢ
        Finset.range (3 * X) ∧ 3 * u + 1 = 2 ^ (p.2 + 1) * p.1 := by
  obtain ⟨k, r, heq, hr, hro, hSr⟩ :=
    odd_part half (show 0 < 3 * u + 1 by omega) (step u hu ho hSu)
  have hk : k ≠ 0 := by
    intro hz
    have huo := Nat.odd_iff.mp ho
    have hrr := Nat.odd_iff.mp hro
    simp [hz] at heq
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hrX : r < 2 * X := by
    have hmul : 2 * r ≤ 3 * u + 1 := by
      rw [heq, pow_succ]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (Nat.le_mul_of_pos_right (2 * r) (show 0 < (2 : ℕ) ^ j by positivity))
    omega
  have hgood : good r := by
    have hn3 : ¬ 3 ∣ r := by
      intro hd
      have : 3 ∣ 3 * u + 1 := by
        rw [heq]
        exact dvd_mul_of_dvd_right hd _
      omega
    have hr2 := Nat.odd_iff.mp hro
    unfold good
    omega
  have hjX : j < 3 * X := by
    have hj : j + 1 < 3 * u + 1 := by
      rw [heq]
      exact (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).trans_le
        (Nat.le_mul_of_pos_right _ hr)
    omega
  exact ⟨(r, j), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr, hrX⟩, hgood, hSr⟩,
      Finset.mem_range.mpr hjX⟩, heq⟩

private lemma syracuse_weight {u k r : ℕ} (hu : 3 ≤ u)
    (heq : 3 * u + 1 = 2 ^ (k + 1) * r) :
    weight u ≤ 2 * weight r * (1 / 2 : ℚ) ^ k := by
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  have hp : (0 : ℚ) < u := by linarith
  have hcast : ((3 * u + 1 : ℕ) : ℚ) = 3 * (u : ℚ) + 1 := by push_cast; ring
  calc
    weight u ≤ 4 * weight (3 * u + 1) := by
      unfold weight
      rw [hcast, mul_one_div, div_le_div_iff₀ hp (by positivity)]
      linarith
    _ = _ := by
      rw [heq, dyadic_weight, pow_succ]
      unfold weight
      ring

private lemma odd_bound {S : ℕ → Prop} (X : ℕ)
    (half : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (step : ∀ u : ℕ, 3 ≤ u → Odd u → S u → S (3 * u + 1)) :
    ∑ u ∈ (Finset.Ico 1 X).filter (fun u => Odd u ∧ S u), weight u ≤
      5 * ∑ r ∈ (Finset.Ico 1 (2 * X)).filter (fun r => good r ∧ S r), weight r := by
  let odds := (Finset.Ico 1 X).filter (fun u => Odd u ∧ S u)
  let targets := (Finset.Ico 1 (2 * X)).filter (fun r => good r ∧ S r)
  have hgood : ∑ u ∈ odds.filter good, weight u ≤ ∑ r ∈ targets, weight r := by
    apply sum_weight_mono
    intro u hu
    obtain ⟨huo, hug⟩ := Finset.mem_filter.mp hu
    obtain ⟨huI, _, hSu⟩ := Finset.mem_filter.mp huo
    obtain ⟨hu1, huX⟩ := Finset.mem_Ico.mp huI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, by omega⟩, hug, hSu⟩
  let bad := odds.filter (fun u => ¬ good u)
  have hdata : ∀ u ∈ bad, 3 ≤ u ∧ u < X ∧ Odd u ∧ S u := by
    intro u hu
    obtain ⟨huo, hng⟩ := Finset.mem_filter.mp hu
    obtain ⟨huI, ho, hSu⟩ := Finset.mem_filter.mp huo
    obtain ⟨hu1, huX⟩ := Finset.mem_Ico.mp huI
    have hmod := Nat.odd_iff.mp ho
    unfold good at hng
    exact ⟨by omega, huX, ho, hSu⟩
  have hpair : ∀ u ∈ bad, ∃ p : ℕ × ℕ,
      p ∈ targets ×ˢ Finset.range (3 * X) ∧ 3 * u + 1 = 2 ^ (p.2 + 1) * p.1 := by
    intro u hu
    obtain ⟨hu3, huX, ho, hSu⟩ := hdata u hu
    exact syracuse_pair half step hu3 huX ho hSu
  choose! f hf using hpair
  have hbad := charge (f := f) (C := 2) (by norm_num)
    (fun u hu => (hf u hu).1)
    (by
      intro u hu v hv heq
      have hu' := (hf u hu).2
      rw [heq, ← (hf v hv).2] at hu'
      omega)
    (fun u hu => syracuse_weight (hdata u hu).1 (hf u hu).2)
  have hsplit := Finset.sum_filter_add_sum_filter_not odds good weight
  change _ + (∑ u ∈ bad, weight u) = _ at hsplit
  change ∑ u ∈ odds, weight u ≤ 5 * ∑ r ∈ targets, weight r
  linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1.H1 := by
  intro S X _ half step
  have h := (halve_bound X half).trans
    (mul_le_mul_of_nonneg_left (odd_bound X half step) (by norm_num : (0 : ℚ) ≤ 2))
  simp only [← mul_assoc, show (2 : ℚ) * 5 = 10 by norm_num, weight] at h
  convert h using 4
  · rfl
  · exact Iff.rfl

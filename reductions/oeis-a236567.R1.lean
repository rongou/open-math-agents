import OMAStatements.S_oeis_a236567

-- Reduction oeis-a236567.R1 of A236567.
-- Credit: @EN1AK
-- Even arguments and even witnesses support an exact fourfold scaling construction.

namespace OMA.R_oeis_a236567_R1

open OMA.S_oeis_a236567

def H1 : Prop :=
  (∀ n : ℕ, Even n → 672 < n → ∃ k : ℕ, 0 < k ∧ Even k ∧ k < n - 2 ∧
    IsSquare (k + Nat.totient (n - k) / 2)) ∧
  (∀ n : ℕ, Even n → 672 < n → ∃ k : ℕ, 0 < k ∧ Even k ∧ k < n - 2 ∧
    IsSquare (Nat.totient k + Nat.totient (n - k) / 2)) ∧
  ∀ n : ℕ, Even n → 672 < n → ∃ k : ℕ, 0 < k ∧ Even k ∧ k < n ∧
    IsSquare (Nat.totient k + Nat.totient (n - k))

def H2 : Prop :=
  (∀ n : ℕ, 5 < n → (n ≤ 2688 ∨ ¬ 8 ∣ n) → ∃ k : ℕ, 0 < k ∧ k < n - 2 ∧
    IsSquare (k + Nat.totient (n - k) / 2)) ∧
  (∀ n : ℕ, 31 < n → (n ≤ 2688 ∨ ¬ 8 ∣ n) → ∃ k : ℕ, 0 < k ∧ k < n - 2 ∧
    IsSquare (Nat.totient k + Nat.totient (n - k) / 2)) ∧
  ∀ n : ℕ, 70 < n → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) → ∃ k : ℕ, 0 < k ∧ k < n ∧
    IsSquare (Nat.totient k + Nat.totient (n - k))

def H3 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k : ℕ, 0 < k ∧ k < n - 2 ∧ ∃ t : ℕ,
    2 * (Nat.totient k + Nat.totient (n - k) / 2) = t * (t + 1)) ∧
  ∀ n : ℕ, 20 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    Even (Nat.totient k + Nat.totient (n - k)) ∧ ∃ t : ℕ,
      Nat.totient k + Nat.totient (n - k) = t * (t + 1)

lemma totient_four_mul_of_even {m : ℕ} (hm : Even m) :
    Nat.totient (4 * m) = 4 * Nat.totient m := by
  rw [show 4 * m = 2 * (2 * m) by ring, Nat.totient_two_mul_of_even (even_two_mul m),
    Nat.totient_two_mul_of_even hm]
  ring

lemma isSquare_four_mul {x : ℕ} (hx : IsSquare x) : IsSquare (4 * x) := by
  obtain ⟨r, hr⟩ := hx
  refine ⟨2 * r, ?_⟩
  rw [hr]
  ring

lemma totient_residual_four_mul {n k : ℕ} (hn : Even n) (hk : Even k) :
    Nat.totient (4 * (n - k)) = 4 * Nat.totient (n - k) := by
  apply totient_four_mul_of_even
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hk
  refine ⟨a - b, ?_⟩
  omega

lemma scale_part_i {n k : ℕ} (hn : Even n) (hk : Even k) (h : 2 < n - k) :
    4 * k + Nat.totient (4 * n - 4 * k) / 2 =
      4 * (k + Nat.totient (n - k) / 2) := by
  have he : Nat.totient (4 * n - 4 * k) = 4 * Nat.totient (n - k) := by
    rw [show 4 * n - 4 * k = 4 * (n - k) by omega, totient_residual_four_mul hn hk]
  have hp := Nat.totient_even h
  obtain ⟨q, hq⟩ := hp
  rw [he, hq]
  omega

lemma scale_part_ii {n k : ℕ} (hn : Even n) (hk : Even k) (h : 2 < n - k) :
    Nat.totient (4 * k) + Nat.totient (4 * n - 4 * k) / 2 =
      4 * (Nat.totient k + Nat.totient (n - k) / 2) := by
  have he : Nat.totient (4 * n - 4 * k) = 4 * Nat.totient (n - k) := by
    rw [show 4 * n - 4 * k = 4 * (n - k) by omega, totient_residual_four_mul hn hk]
  have hp := Nat.totient_even h
  obtain ⟨q, hq⟩ := hp
  rw [totient_four_mul_of_even hk, he, hq]
  omega

lemma scale_symmetric {n k : ℕ} (hn : Even n) (hk : Even k) :
    Nat.totient (4 * k) + Nat.totient (4 * n - 4 * k) =
      4 * (Nat.totient k + Nat.totient (n - k)) := by
  rw [show 4 * n - 4 * k = 4 * (n - k) by omega, totient_four_mul_of_even hk,
    totient_residual_four_mul hn hk]
  ring

lemma lift_part_i {n k : ℕ} (hn : Even n) (hk0 : 0 < k) (hke : Even k)
    (hkl : k < n - 2) (hs : IsSquare (k + Nat.totient (n - k) / 2)) :
    ∃ j : ℕ, 0 < j ∧ j < 4 * n - 2 ∧
      IsSquare (j + Nat.totient (4 * n - j) / 2) := by
  refine ⟨4 * k, by omega, by omega, ?_⟩
  rw [scale_part_i hn hke (by omega)]
  exact isSquare_four_mul hs

lemma lift_part_ii {n k : ℕ} (hn : Even n) (hk0 : 0 < k) (hke : Even k)
    (hkl : k < n - 2) (hs : IsSquare (Nat.totient k + Nat.totient (n - k) / 2)) :
    ∃ j : ℕ, 0 < j ∧ j < 4 * n - 2 ∧
      IsSquare (Nat.totient j + Nat.totient (4 * n - j) / 2) := by
  refine ⟨4 * k, by omega, by omega, ?_⟩
  rw [scale_part_ii hn hke (by omega)]
  exact isSquare_four_mul hs

lemma lift_symmetric {n k : ℕ} (hn : Even n) (hk0 : 0 < k) (hke : Even k)
    (hkl : k < n) (hs : IsSquare (Nat.totient k + Nat.totient (n - k))) :
    ∃ j : ℕ, 0 < j ∧ j < 4 * n ∧
      IsSquare (Nat.totient j + Nat.totient (4 * n - j)) := by
  refine ⟨4 * k, by omega, by omega, ?_⟩
  rw [scale_symmetric hn hke]
  exact isSquare_four_mul hs

lemma pos_a_of_witness {n k : ℕ} (hk0 : 0 < k) (hkl : k < n - 2)
    (hs : IsSquare (k + Nat.totient (n - k) / 2)) : 0 < a n := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨k, ?_⟩
  simp [hk0, hkl, hs]

lemma triangular_of_two_mul_eq_pronic {x t : ℕ} (h : 2 * x = t * (t + 1)) :
    x = t * (t + 1) / 2 := by
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236567.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    by_cases hs : 2688 < n ∧ 8 ∣ n
    · rcases hs with ⟨hgt, q, rfl⟩
      have hq : 672 < 2 * q := by omega
      obtain ⟨k, hk0, hke, hkl, hsq⟩ := h1.1 (2 * q) (even_two_mul q) hq
      have hw : ∃ j : ℕ, 0 < j ∧ j < 8 * q - 2 ∧
          IsSquare (j + Nat.totient (8 * q - j) / 2) := by
        simpa only [show 8 * q = 4 * (2 * q) by ring] using
          lift_part_i (even_two_mul q) hk0 hke hkl hsq
      obtain ⟨j, hj0, hjl, hjs⟩ := hw
      exact pos_a_of_witness hj0 hjl hjs
    · have hw := h2.1 n hn (by
        by_cases hd : 8 ∣ n
        · exact Or.inl (by omega)
        · exact Or.inr hd)
      obtain ⟨k, hk0, hkl, hsq⟩ := hw
      exact pos_a_of_witness hk0 hkl hsq
  · intro n hn
    by_cases hs : 2688 < n ∧ 8 ∣ n
    · rcases hs with ⟨hgt, q, rfl⟩
      have hq : 672 < 2 * q := by omega
      obtain ⟨k, hk0, hke, hkl, hsq⟩ := h1.2.1 (2 * q) (even_two_mul q) hq
      simpa only [show 8 * q = 4 * (2 * q) by ring] using
        lift_part_ii (even_two_mul q) hk0 hke hkl hsq
    · apply h2.2.1 n hn
      by_cases hd : 8 ∣ n
      · exact Or.inl (by omega)
      · exact Or.inr hd
  · intro n hn hne
    by_cases hs : 2688 < n ∧ 8 ∣ n
    · rcases hs with ⟨hgt, q, rfl⟩
      have hq : 672 < 2 * q := by omega
      obtain ⟨k, hk0, hke, hkl, hsq⟩ := h1.2.2 (2 * q) (even_two_mul q) hq
      simpa only [show 8 * q = 4 * (2 * q) by ring] using
        lift_symmetric (even_two_mul q) hk0 hke hkl hsq
    · apply h2.2.2 n hn hne
      by_cases hd : 8 ∣ n
      · exact Or.inl (by omega)
      · exact Or.inr hd
  · intro n hn
    obtain ⟨k, hk0, hkl, t, ht⟩ := h3.1 n hn
    exact ⟨k, hk0, hkl, t, triangular_of_two_mul_eq_pronic ht⟩
  · intro n hn
    obtain ⟨k, hk0, hkl, he, t, ht⟩ := h3.2 n hn
    exact ⟨k, hk0, hkl, he, t, by rw [ht]⟩

end OMA.R_oeis_a236567_R1

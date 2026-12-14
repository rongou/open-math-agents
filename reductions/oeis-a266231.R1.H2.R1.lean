import OMAReductions.R_oeis_a266231_R1

/-!
Two polynomial identities give positive solutions of x² = n + y³ + z³
for all positive multiples of 72 and for all n congruent to 37 modulo 42.
For the remaining inputs, write s = y + z and d = |y - z|.
For each fixed s the resulting equation is quadratic in x and d.
The strict inequality d < s ensures that both cubes have positive bases.
-/

namespace OMA.R_oeis_a266231_R1_H2_R1

/-- Even inputs left after removing the multiples of 72 and the parent progression. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n % 2 = 0 → n % 72 ≠ 0 →
    (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) → (¬ ∃ t : ℕ, n = 192 * t + 464) →
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧
      4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

/-- Odd inputs left after removing the class 37 modulo 42. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n → n % 2 = 1 → n % 42 ≠ 37 →
    (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) →
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧
      4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

lemma residue37 (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 2 = (42 * t + 37) + y ^ 3 + z ^ 3 := by
  refine ⟨t ^ 3 + 6 * t ^ 2 + 18 * t + 24,
    t ^ 2 + 4 * t + 8, 2 * t + 3, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma multiples72 (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 2 = 72 * (t + 1) + y ^ 3 + z ^ 3 := by
  refine ⟨3 * t ^ 3 + 6 * t ^ 2 + 12 * t + 12,
    2 * t ^ 2 + 2 * t + 2, (t + 2) ^ 2, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma representation_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3) ↔
      ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧
        4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  constructor
  · rintro ⟨x, y, z, _, hy, hz, h⟩
    have build (a b : ℕ) (ha : 0 < a) (he : x ^ 2 = n + a ^ 3 + (a + b) ^ 3) :
        ∃ u s d : ℕ, d < s ∧ s % 2 = d % 2 ∧
          4 * u ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
      refine ⟨x, 2 * a + b, b, by omega, by omega, ?_⟩
      rw [he]
      ring
    rcases le_total y z with hle | hle
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact build y b hy h
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
      apply build z b hz
      omega
  · rintro ⟨x, s, d, hd, hp, he⟩
    let z := (s - d) / 2
    have hs : s = 2 * z + d := by dsimp [z]; omega
    have hz : 0 < z := by omega
    have hx : 0 < x := by
      by_contra! h
      have hx0 : x = 0 := by omega
      simp [hx0] at he
      omega
    refine ⟨x, z, z + d, hx, hz, by omega, ?_⟩
    have scaled : 4 * x ^ 2 = 4 * (n + z ^ 3 + (z + d) ^ 3) := by
      rw [he, hs]
      ring
    omega

theorem main : H1 → H2 → OMA.R_oeis_a266231_R1.H2 := by
  intro evenCase oddCase n hn hfree hparent
  by_cases he : n % 2 = 0
  · by_cases h72 : n % 72 = 0
    · have eq : n = 72 * (n / 72 - 1 + 1) := by omega
      exact eq ▸ multiples72 (n / 72 - 1)
    · exact (representation_iff n (by omega)).mpr (evenCase n hn he h72 hfree hparent)
  · by_cases h42 : n % 42 = 37
    · have eq : n = 42 * (n / 42) + 37 := by omega
      exact eq ▸ residue37 (n / 42)
    · exact (representation_iff n (by omega)).mpr (oddCase n hn (by omega) h42 hfree)

end OMA.R_oeis_a266231_R1_H2_R1

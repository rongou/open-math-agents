import OMAStatements.S_oeis_a299924

-- Reduction oeis-a299924.R1 of A299924: Number of ways to write n^2 as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such that x + 2*y + 3*z is a power of 4 (in
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A299924: scaling, finite exceptions and the open two-solution core

Following titoreinaldo's notes #439517, #457488 and #457558:

* `H1` (provable, a mod-8 argument): if `8 ∣ n` then `a n = a (n / 4)`. Reducing `n^2` modulo `8`
  twice forces all four coordinates to be divisible by `4`, and `x + 2y + 3z` is a power of `4`
  iff it is after scaling.
* `H2` (finite): `a n = 1` for the 13 base exceptions
  `1, 2, 3, 4, 7, 11, 13, 14, 17, 44, 49, 61, 68`.
* `H3` (open core): `a n ≥ 2` for every other `n > 0` with `8 ∤ n`.

`main` runs a strong induction on `n`. If `8 ∣ n`, scaling transfers positivity and the
equivalence, because `n` is in the family `4^k m` (`m ∈ {1, 2, 11, 14, 17}`) iff `n / 4` is, and
no multiple of `8` is `4` times one of `3, 7, 13, 49, 61`. If `8 ∤ n`, the base exceptions are
exactly the members of the family and listed values that are not multiples of `8`.
-/

namespace OMA.R_oeis_a299924_R1

open OMA.S_oeis_a299924

/-- Scaling: multiples of `8` have the same count as their quarter. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 8 ∣ n → a n = a (n / 4)

/-- The base exceptions have exactly one representation. -/
def H2 : Prop := ∀ n ∈ ({1, 2, 3, 4, 7, 11, 13, 14, 17, 44, 49, 61, 68} : Finset ℕ), a n = 1

/-- Open core: every other `n > 0` with `8 ∤ n` has at least two representations. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → ¬ 8 ∣ n →
    n ∉ ({1, 2, 3, 4, 7, 11, 13, 14, 17, 44, 49, 61, 68} : Finset ℕ) → 2 ≤ a n

lemma fam_eight (n : ℕ) (h8 : 8 ∣ n) :
    (n ∈ ({3, 7, 13, 49, 61} : Finset ℕ) ∨
        ∃ k : ℕ, ∃ m ∈ ({1, 2, 11, 14, 17} : Finset ℕ), n = 4 ^ k * m) ↔
      (n / 4 ∈ ({3, 7, 13, 49, 61} : Finset ℕ) ∨
        ∃ k : ℕ, ∃ m ∈ ({1, 2, 11, 14, 17} : Finset ℕ), n / 4 = 4 ^ k * m) := by
  obtain ⟨t, rfl⟩ := h8
  have h4 : 8 * t / 4 = 2 * t := by omega
  rw [h4]
  constructor
  · rintro (h | ⟨k, m, hm, he⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    · rcases k with _ | k
      · simp only [pow_zero, one_mul] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · refine Or.inr ⟨k, m, hm, ?_⟩
        have e : 4 ^ (k + 1) * m = 4 * (4 ^ k * m) := by ring
        rw [e] at he
        omega
  · rintro (h | ⟨k, m, hm, he⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    · refine Or.inr ⟨k + 1, m, hm, ?_⟩
      have e : 4 ^ (k + 1) * m = 4 * (4 ^ k * m) := by ring
      rw [e]
      omega

lemma fam_not_eight (n : ℕ) (h8 : ¬ 8 ∣ n) :
    (n ∈ ({3, 7, 13, 49, 61} : Finset ℕ) ∨
        ∃ k : ℕ, ∃ m ∈ ({1, 2, 11, 14, 17} : Finset ℕ), n = 4 ^ k * m) ↔
      n ∈ ({1, 2, 3, 4, 7, 11, 13, 14, 17, 44, 49, 61, 68} : Finset ℕ) := by
  constructor
  · rintro (h | ⟨k, m, hm, rfl⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases k with _ | _ | k
      · simp only [pow_zero, one_mul]
        omega
      · simp only [zero_add, pow_one]
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · omega
        · exact absurd (by norm_num : 8 ∣ 4 * 2) h8
        · omega
        · exact absurd (by norm_num : 8 ∣ 4 * 14) h8
        · omega
      · exfalso
        apply h8
        exact Dvd.dvd.mul_right ⟨2 * 4 ^ k, by ring⟩ m
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, 1, by decide, by norm_num⟩
    · exact Or.inr ⟨0, 2, by decide, by norm_num⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨1, 1, by decide, by norm_num⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, 11, by decide, by norm_num⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, 14, by decide, by norm_num⟩
    · exact Or.inr ⟨0, 17, by decide, by norm_num⟩
    · exact Or.inr ⟨1, 11, by decide, by norm_num⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨1, 17, by decide, by norm_num⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a299924.main := by
  intro h1 h2 h3
  have key : ∀ n : ℕ, 0 < n → 0 < a n ∧ (a n = 1 ↔ n ∈ ({3, 7, 13, 49, 61} : Finset ℕ) ∨
      ∃ k : ℕ, ∃ m ∈ ({1, 2, 11, 14, 17} : Finset ℕ), n = 4 ^ k * m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h8 : 8 ∣ n
      · have hlt : n / 4 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : 0 < n / 4 := by
          obtain ⟨t, rfl⟩ := h8
          omega
        obtain ⟨ihp, ihi⟩ := ih (n / 4) hlt hpos
        rw [h1 n hn h8]
        exact ⟨ihp, ihi.trans (fam_eight n h8).symm⟩
      · rw [fam_not_eight n h8]
        by_cases hE : n ∈ ({1, 2, 3, 4, 7, 11, 13, 14, 17, 44, 49, 61, 68} : Finset ℕ)
        · rw [h2 n hE]
          exact ⟨by norm_num, fun _ => hE, fun _ => rfl⟩
        · have h2n := h3 n hn h8 hE
          exact ⟨by omega, fun h => by omega, fun h => absurd h hE⟩
  exact ⟨fun n hn => (key n hn).1, fun n hn => (key n hn).2⟩

end OMA.R_oeis_a299924_R1

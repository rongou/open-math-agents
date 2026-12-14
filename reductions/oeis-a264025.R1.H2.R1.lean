import OMAReductions.R_oeis_a264025_R1

/-!
# Binary quadratic forms for the prime-restricted tail of A264025

Credit: @pRizz.

Keep the count of two distinct witnesses as its own hypothesis. For the
second clause the positive coordinate must be 1 modulo 4. For the third
and fourth clauses the respective moduli force the coordinate parities,
so both clauses reduce to the same prime-factorization test.
-/

namespace OMA.R_oeis_a264025_R1_H2_R1

open OMA.S_oeis_a264025

private theorem square_mod_four (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)]
  have h : x % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize x % 4 = r at *
  interval_cases r <;> decide

private theorem square_mod_eight (x : ℕ) :
    x ^ 2 % 8 = if x % 2 = 1 then 1 else if x % 4 = 0 then 0 else 4 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8),
    ← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 8)]
  have h : x % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x % 8 = r at *
  interval_cases r <;> decide

private theorem square_pair_four {m u v : ℕ} (h : 4 * m + 1 = u ^ 2 + v ^ 2) :
    (u % 2 = 0 ∧ v % 2 = 1) ∨ (v % 2 = 0 ∧ u % 2 = 1) := by
  have hm := congrArg (fun x => x % 4) h.symm
  change (u ^ 2 + v ^ 2) % 4 = (4 * m + 1) % 4 at hm
  rw [Nat.add_mod _ _ 4, square_mod_four, square_mod_four] at hm
  omega

private theorem square_pair_eight {m u v : ℕ} (h : 8 * m + 1 = u ^ 2 + v ^ 2) :
    (u % 4 = 0 ∧ v % 2 = 1) ∨ (v % 4 = 0 ∧ u % 2 = 1) := by
  have hm := congrArg (fun x => x % 8) h.symm
  change (u ^ 2 + v ^ 2) % 8 = (8 * m + 1) % 8 at hm
  rw [Nat.add_mod _ _ 8, square_mod_eight, square_mod_eight] at hm
  split_ifs at hm <;> omega

private theorem twice_triangular (y : ℕ) : 2 * (y * (y + 1) / 2) = y * (y + 1) := by
  have h : 2 ∣ y * (y + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod y 1 2]
    have hlt : y % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize y % 2 = r at *
    interval_cases r <;> decide
  exact Nat.mul_div_cancel' h

private theorem shifted_four (m : ℕ) :
    (∃ x y : ℕ, x ^ 2 + y * (y + 1) = m) ↔
      ∃ u v : ℕ, 4 * m + 1 = u ^ 2 + v ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨2 * x, 2 * y + 1, by rw [← h]; ring⟩
  · rintro ⟨u, v, h⟩
    have decode (U V : ℕ) (hu : U % 2 = 0) (hv : V % 2 = 1)
        (hs : 4 * m + 1 = U ^ 2 + V ^ 2) :
        ∃ x y : ℕ, x ^ 2 + y * (y + 1) = m := by
      have hu' : U = 2 * (U / 2) := by omega
      have hv' : V = 2 * (V / 2) + 1 := by omega
      refine ⟨U / 2, V / 2, ?_⟩
      conv at hs => rhs; rw [hu', hv']
      nlinarith
    rcases square_pair_four h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact decode u v hu hv h
    · exact decode v u hv hu (by simpa only [Nat.add_comm] using h)

private theorem shifted_eight (m : ℕ) :
    (∃ x y : ℕ, 2 * x ^ 2 + y * (y + 1) / 2 = m) ↔
      ∃ u v : ℕ, 8 * m + 1 = u ^ 2 + v ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨4 * x, 2 * y + 1, by nlinarith [twice_triangular y]⟩
  · rintro ⟨u, v, h⟩
    have decode (U V : ℕ) (hu : U % 4 = 0) (hv : V % 2 = 1)
        (hs : 8 * m + 1 = U ^ 2 + V ^ 2) :
        ∃ x y : ℕ, 2 * x ^ 2 + y * (y + 1) / 2 = m := by
      have hu' : U = 4 * (U / 4) := by omega
      have hv' : V = 2 * (V / 2) + 1 := by omega
      refine ⟨U / 4, V / 2, ?_⟩
      conv at hs => rhs; rw [hu', hv']
      nlinarith [twice_triangular (V / 2)]
    rcases square_pair_eight h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact decode u v hu hv h
    · exact decode v u hv hu (by simpa only [Nat.add_comm] using h)

private theorem second_clause_iff (n : ℕ) :
    (∃ x y z : ℕ, PP z ∧ x * (2 * x + 1) + y * (y + 1) / 2 + z * (z + 1) / 2 = n) ↔
    ∃ z u v : ℕ, PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧
      8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hp, he⟩
    refine ⟨z, 4 * x + 1, 2 * y + 1, hp, by omega, by omega, ?_⟩
    have hsub : n - z * (z + 1) / 2 = x * (2 * x + 1) + y * (y + 1) / 2 := by omega
    rw [hsub]
    nlinarith [twice_triangular y]
  · rintro ⟨z, u, v, hp, hbound, hu, he⟩
    have hmod := congrArg (fun k => k % 4) he.symm
    change (u ^ 2 + v ^ 2) % 4 = (8 * (n - z * (z + 1) / 2) + 2) % 4 at hmod
    rw [Nat.add_mod _ _ 4, square_mod_four, square_mod_four] at hmod
    have hu' : u = 4 * (u / 4) + 1 := by omega
    have hv' : v = 2 * (v / 2) + 1 := by omega
    refine ⟨u / 4, v / 2, z, hp, ?_⟩
    conv at he => rhs; rw [hu', hv']
    have hsub : n - z * (z + 1) / 2 + z * (z + 1) / 2 = n := Nat.sub_add_cancel hbound
    nlinarith [twice_triangular (v / 2)]

private theorem third_clause_iff (n : ℕ) :
    (∃ x y z : ℕ, PP z ∧ x ^ 2 + y * (y + 1) + z * (z + 1) = n) ↔
    ∃ z : ℕ, PP z ∧ z * (z + 1) ≤ n ∧
      ∀ p ∈ (4 * (n - z * (z + 1)) + 1).primeFactors, p % 4 = 3 →
        Even (padicValNat p (4 * (n - z * (z + 1)) + 1)) := by
  constructor
  · rintro ⟨x, y, z, hp, he⟩
    refine ⟨z, hp, by omega, Nat.eq_sq_add_sq_iff.mp ?_⟩
    exact (shifted_four _).mp ⟨x, y, by omega⟩
  · rintro ⟨z, hp, hl, he⟩
    obtain ⟨x, y, h⟩ := (shifted_four _).mpr (Nat.eq_sq_add_sq_iff.mpr he)
    exact ⟨x, y, z, hp, by omega⟩

private theorem fourth_clause_iff (n : ℕ) :
    (∃ x y z : ℕ, PP z ∧ 2 * x ^ 2 + y * (y + 1) / 2 + z * (z + 1) = n) ↔
    ∃ z : ℕ, PP z ∧ z * (z + 1) ≤ n ∧
      ∀ p ∈ (8 * (n - z * (z + 1)) + 1).primeFactors, p % 4 = 3 →
        Even (padicValNat p (8 * (n - z * (z + 1)) + 1)) := by
  constructor
  · rintro ⟨x, y, z, hp, he⟩
    refine ⟨z, hp, by omega, Nat.eq_sq_add_sq_iff.mp ?_⟩
    exact (shifted_eight _).mp ⟨x, y, by omega⟩
  · rintro ⟨z, hp, hl, he⟩
    obtain ⟨x, y, h⟩ := (shifted_eight _).mpr (Nat.eq_sq_add_sq_iff.mpr he)
    exact ⟨x, y, z, hp, by omega⟩


/-- Distinct representations in the prime-restricted counting clause. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → 2 ≤ a n

/-- A shifted sum of two squares with a positive coordinate in the class 1 modulo 4. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n →
  ∃ z u v : ℕ, PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧
    8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

/-- Even valuations at all primes congruent to 3 modulo 4, for each of the two shifts. -/
def H3 : Prop := ∀ n : ℕ, 2000 < n → ∀ c : ℕ, c = 4 ∨ c = 8 →
  ∃ z : ℕ, PP z ∧ z * (z + 1) ≤ n ∧
    ∀ p ∈ (c * (n - z * (z + 1)) + 1).primeFactors, p % 4 = 3 →
      Even (padicValNat p (c * (n - z * (z + 1)) + 1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a264025_R1.H2 := by
  intro h1 h2 h3 n hn
  exact ⟨h1 n hn, (second_clause_iff n).mpr (h2 n hn),
    (third_clause_iff n).mpr (h3 n hn 4 (Or.inl rfl)),
    (fourth_clause_iff n).mpr (h3 n hn 8 (Or.inr rfl))⟩

end OMA.R_oeis_a264025_R1_H2_R1

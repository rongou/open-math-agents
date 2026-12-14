import OMAStatements.S_oeis_a342100

/-!
The finite record scan identifies 7254 and counts the records through that point.
The other hypotheses bound the abundant-number density on three disjoint ranges.
The last range is unbounded, so its estimate must be uniform in the cutoff.
-/

namespace OMA.R_oeis_a342100_R2

open OMA.S_oeis_a342100

/-- The record scan through 10,000. -/
def H1 : Prop :=
  7254 ∈ records ∧ (records ∩ Set.Icc 1 7254).ncard = 115 ∧
    ∀ n : ℕ, 7254 < n → n ≤ 10000 → rho n ≤ rho 7254

/-- The density bound for the smaller cutoffs above the record scan. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → n ≤ 10000000 → rho n ≤ rho 7254

/-- The density bound up to the start of the uniform tail estimate. -/
def H3 : Prop := ∀ n : ℕ, 10000000 < n → n ≤ 1000000000000 → rho n ≤ rho 7254

/-- The uniform density bound for arbitrarily large cutoffs. -/
def H4 : Prop := ∀ n : ℕ, 1000000000000 < n → rho n ≤ rho 7254

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a342100.main := by
  rintro ⟨hlast, hfinite, hscan⟩ hsmall hlarge htail
  have hmax : ∀ n ∈ records, n ≤ 7254 := by
    intro n hn
    by_contra! hgt
    have hstrict : rho 7254 < rho n := hn.2 7254 (by decide) hgt
    have hbound : rho n ≤ rho 7254 := by
      by_cases h₁ : n ≤ 10000
      · exact hscan n hgt h₁
      by_cases h₂ : n ≤ 10000000
      · exact hsmall n (by omega) h₂
      by_cases h₃ : n ≤ 1000000000000
      · exact hlarge n (by omega) h₃
      · exact htail n (by omega)
    exact (not_lt_of_ge hbound) hstrict
  have hset : records ∩ Set.Icc 1 7254 = records := by
    apply Set.inter_eq_left.mpr
    intro n hn
    refine ⟨?_, hmax n hn⟩
    by_contra! hzero
    have : n = 0 := by omega
    subst n
    simpa [IsAbundant] using hn.1
  rw [hset] at hfinite
  exact ⟨hlast, hmax, hfinite⟩

end OMA.R_oeis_a342100_R2

import OMAReductions.R_Andrica_andrica_conjecture_R1

-- Credit: @Oceanswave

/-!
# Andrica / First Half of Oppermann: Base Cases `x ≤ 9`, `Nat.sub` Elimination, and Linear Mod-6 Sieve

`Andrica.andrica_conjecture.R1.H1` asks that for every `x ≥ 2`, there exists a prime strictly
between `x * (x - 1)` and `x ^ 2`.

This reduction:
1. Explicitly discharges all base cases `2 ≤ x ≤ 9` with concrete primes `3, 7, 13, 23, 31, 43, 59, 73`.
2. Eliminates `Nat.sub` by reparameterizing `x = k + 1` (`9 ≤ k`), turning `(x * (x - 1), x ^ 2)`
   into `(k * (k + 1), (k + 1) ^ 2)`.
3. Replaces `p.Prime` on `(k * (k + 1), (k + 1) ^ 2)` by the linear Eratosthenes sieve with a
   mod-6 wheel: any `p ∈ (k * (k + 1), (k + 1) ^ 2)` with `p % 6 ∈ {1, 5}` having no prime
   divisor `q` in `[5, k]` is automatically prime (since a composite `p < (k + 1)^2` has a
   prime factor `q ≤ √p ≤ k`).

* `H1`: Bridge proving base cases `2 ≤ x ≤ 9` and the linear mod-6 Eratosthenes primality
  criterion on `(k * (k + 1), (k + 1) ^ 2)` for `9 ≤ k`.
* `H2`: Purely linear mod-6 Eratosthenes sieve existence on `(k * (k + 1), (k + 1) ^ 2)` for
  every `k ≥ 9`.
-/

namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R1

/-- Bridge: explicit witness primes for `2 ≤ x ≤ 9` plus the linear mod-6 Eratosthenes primality
criterion on `(k * (k + 1), (k + 1) ^ 2)` for `9 ≤ k`. -/
def H1 : Prop :=
  (∀ x : ℕ, 2 ≤ x → x ≤ 9 → ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧
  (∀ k p : ℕ, 9 ≤ k → k * (k + 1) < p → p < (k + 1) ^ 2 →
    (p % 6 = 1 ∨ p % 6 = 5) → (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p) → p.Prime)

/-- Linear mod-6 Eratosthenes sieve formulation for `k ≥ 9`: every interval
`(k * (k + 1), (k + 1) ^ 2)` contains an integer `p ≡ ±1 (mod 6)` avoiding all prime moduli
`q ∈ [5, k]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k →
    ∃ p : ℕ, k * (k + 1) < p ∧ p < (k + 1) ^ 2 ∧
      (p % 6 = 1 ∨ p % 6 = 5) ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1.H1 := by
  intro h1 h2 x hx
  rcases le_or_gt x 9 with hx9 | hx10
  · exact h1.1 x hx hx9
  · let k : ℕ := x - 1
    have hk9 : 9 ≤ k := by omega
    have hkx : x = k + 1 := by omega
    obtain ⟨p, hlo, hhi, hmod6, hsieve⟩ := h2 k hk9
    refine ⟨p, Finset.mem_Ioo.mpr ?_, h1.2 k p hk9 hlo hhi hmod6 hsieve⟩
    rw [hkx, Nat.add_sub_cancel, Nat.mul_comm]
    exact ⟨hlo, hhi⟩

end OMA.R_Andrica_andrica_conjecture_R1_H1_R1

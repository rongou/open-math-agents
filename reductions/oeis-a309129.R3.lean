import OMAStatements.S_oeis_a309129

/-!
# Reduction of OEIS A309129: sieving the tail by the primes 3, 5 and 7

The target is: `1848` is a term, and no `k > 1848` is a term. A term `k` needs `-k` to be a
quadratic nonresidue modulo every odd prime `p` with `p^2 ≤ k` and `p ∤ k`. For `k > 1848` the
primes `3, 5, 7` all satisfy `p^2 ≤ k`, so `k` is not a term as soon as `-k` is a nonzero square
modulo one of them:
* modulo `3`: `-k ≡ 1`, i.e. `k ≡ 2 (mod 3)`;
* modulo `5`: `-k ≡ 1, 4`, i.e. `k ≡ 4, 1 (mod 5)`;
* modulo `7`: `-k ≡ 1, 2, 4`, i.e. `k ≡ 6, 5, 3 (mod 7)`.
These classes are discharged here. What is left is `H1` (`1848` is a term, a finite check) and
`H2`, the tail restricted to `k mod 3 ∈ {0, 1}`, `k mod 5 ∈ {0, 2, 3}`, `k mod 7 ∈ {0, 1, 2, 4}`
(24 of the 105 classes modulo 105).
-/

namespace OMA.R_oeis_a309129_R3

open OMA.S_oeis_a309129

/-- `1848` is a term of A309129. -/
def H1 : Prop := IsTerm 1848

/-- No `k > 1848` in the residue classes left by the sieve modulo `3, 5, 7` is a term. -/
def H2 : Prop := ∀ k : ℕ, 1848 < k → k % 3 ≠ 2 → (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) →
  (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4) → ¬ IsTerm k

theorem not_term_of_sq {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p * p ≤ k)
    (hnd : k % p ≠ 0) (hsq : IsSquare (-((k % p : ℕ) : ZMod p))) : ¬ IsTerm k := by
  intro h
  apply h.2 p hp hp2 hpk (by rw [Nat.dvd_iff_mod_eq_zero]; exact hnd)
  rw [Int.cast_natCast, ← ZMod.natCast_mod k p]
  exact hsq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309129.main := by
  intro h1 h2
  refine ⟨h1, fun k hk ht => ?_⟩
  have h3 : k % 3 ≠ 2 := by
    intro hr
    apply not_term_of_sq (p := 3) Nat.prime_three (by norm_num) (by omega) (by omega) _ ht
    rw [hr]; exact ⟨1, by decide⟩
  have h5 : k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3 := by
    have hlt : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    by_contra hc
    have hr : k % 5 = 1 ∨ k % 5 = 4 := by omega
    rcases hr with hr | hr
    · apply not_term_of_sq (p := 5) (by norm_num) (by norm_num) (by omega) (by omega) _ ht
      rw [hr]; exact ⟨2, by decide⟩
    · apply not_term_of_sq (p := 5) (by norm_num) (by norm_num) (by omega) (by omega) _ ht
      rw [hr]; exact ⟨1, by decide⟩
  have h7 : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4 := by
    have hlt : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
    by_contra hc
    have hr : k % 7 = 3 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
    rcases hr with hr | hr | hr
    · apply not_term_of_sq (p := 7) (by norm_num) (by norm_num) (by omega) (by omega) _ ht
      rw [hr]; exact ⟨2, by decide⟩
    · apply not_term_of_sq (p := 7) (by norm_num) (by norm_num) (by omega) (by omega) _ ht
      rw [hr]; exact ⟨3, by decide⟩
    · apply not_term_of_sq (p := 7) (by norm_num) (by norm_num) (by omega) (by omega) _ ht
      rw [hr]; exact ⟨1, by decide⟩
  exact h2 k hk h3 h5 h7 ht

end OMA.R_oeis_a309129_R3

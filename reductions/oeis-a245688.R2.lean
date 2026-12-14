import OMAStatements.S_oeis_a245688
import Mathlib

/-!
# A245688: the finite base case below 1000

The tail of the claim is split by the smallest Fibonacci index of a witness triple: `H1` is
the tail for triples with `i ≠ 5`, `H2` the tail for triples with `i = 5`. The file proves
the finite base case in full: if `IsTerm n` and `n ≤ 1000`, then `n` is `99`, `15075`, or an
even-indexed Lucas number.

The proof bounds the largest Fibonacci index. If `n ≤ 1000` and
`n^2 + 1 = fib i * fib j * fib k`, then `fib k ≤ n^2 + 1 ≤ 1000^2 + 1 < fib 31`, so
`k < 31`. The remaining check over `i < j < k < 31` and all `n < 1024` (written as
`32 * a + b` with `a, b < 32`) is a closed kernel computation: whenever the product is at
most `1000^2 + 1` and equals `n^2 + 1`, the number `n` is one of the even Lucas numbers below
1000, `99`, or `15075`.
-/

namespace OMA.R_oeis_a245688_R2

open OMA.S_oeis_a245688

set_option maxHeartbeats 3000000 in
lemma triple_check :
    ∀ i j k : Fin 31,
      2 < i.val → i.val < j.val → j.val < k.val →
      Nat.fib i.val * Nat.fib j.val * Nat.fib k.val ≤ 1000 ^ 2 + 1 →
      ∀ a b : Fin 32,
        (32 * a.val + b.val) ^ 2 + 1 = Nat.fib i.val * Nat.fib j.val * Nat.fib k.val →
        (32 * a.val + b.val) ≠ 99 → (32 * a.val + b.val) ≠ 15075 →
        (32 * a.val + b.val) = 2 ∨
        (32 * a.val + b.val) = 3 ∨
        (32 * a.val + b.val) = 7 ∨
        (32 * a.val + b.val) = 18 ∨
        (32 * a.val + b.val) = 47 ∨
        (32 * a.val + b.val) = 123 ∨
        (32 * a.val + b.val) = 322 ∨
        (32 * a.val + b.val) = 843 ∨
        (32 * a.val + b.val) = 2207 ∨
        (32 * a.val + b.val) = 5778 := by
  decide

private lemma finite_part : ∀ n : ℕ, n ≤ 1000 → IsTerm n → n ≠ 99 → n ≠ 15075 →
    ∃ k, n = lucas (2 * k) := by
  intro n hn ht h99 h15075
  obtain ⟨hnpos, i, j, k, hi1, hij, hjk, hP⟩ := ht
  have hi3 : 3 ≤ i := by
    by_contra h
    have hi2 : i ≤ 2 := by omega
    have hle : Nat.fib i ≤ Nat.fib 2 := Nat.fib_mono hi2
    simp only [Nat.fib_two] at hle
    omega
  have hi2 : 2 ≤ i := by omega
  have hij' : i < j := (Nat.fib_lt_fib hi2).mp hij
  have hj2 : 2 ≤ j := by omega
  have hjk' : j < k := (Nat.fib_lt_fib hj2).mp hjk
  have hk2 : 2 ≤ k := by omega
  have hfj1 : 1 ≤ Nat.fib j := by omega
  have hfi1 : 1 ≤ Nat.fib i := by omega
  have hfk_le : Nat.fib k ≤ Nat.fib i * Nat.fib j * Nat.fib k := by
    calc Nat.fib k = 1 * 1 * Nat.fib k := by ring
      _ ≤ Nat.fib i * Nat.fib j * Nat.fib k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hfi1 hfj1)
  have hPle : Nat.fib i * Nat.fib j * Nat.fib k ≤ 1000 ^ 2 + 1 := by
    rw [← hP]; nlinarith
  have hfk : Nat.fib k ≤ 1000 ^ 2 + 1 := le_trans hfk_le hPle
  have hfib31 : Nat.fib 31 = 1346269 := by decide
  have hk31 : k < 31 := by
    have hlt : Nat.fib k < Nat.fib 31 := by omega
    exact (Nat.fib_lt_fib hk2).mp hlt
  have hi31 : i < 31 := by omega
  have hj31 : j < 31 := by omega
  have hdiv : n / 32 < 32 := by
    have h1 : n / 32 ≤ 1000 / 32 := Nat.div_le_div_right hn
    norm_num at h1 ⊢
    omega
  have hmod : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hnm : 32 * (n / 32) + n % 32 = n := by
    simpa using Nat.div_add_mod n 32
  have hgood := triple_check ⟨i, hi31⟩ ⟨j, hj31⟩ ⟨k, hk31⟩
    (by simp only [Fin.val_mk]; omega) (by simpa using hij') (by simpa using hjk')
    (by simpa using hPle) ⟨n / 32, hdiv⟩ ⟨n % 32, hmod⟩
    (by simpa [Fin.val_mk, hnm] using hP)
    (by simpa [Fin.val_mk, hnm] using h99)
    (by simpa [Fin.val_mk, hnm] using h15075)
  have hgood' : n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 18 ∨ n = 47 ∨
      n = 123 ∨ n = 322 ∨ n = 843 ∨ n = 2207 ∨ n = 5778 := by
    simpa [Fin.val_mk, hnm] using hgood
  rcases hgood' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨9, by decide⟩

/-- The tail of the claim for witness triples whose smallest index is not `5`. -/
def H1 : Prop :=
  ∀ n i j k : ℕ, 1000 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    i ≠ 5 → n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- The tail of the claim for witness triples whose smallest index is `5`. -/
def H2 : Prop :=
  ∀ n i j k : ℕ, 1000 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    i = 5 → n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245688.main := by
  intro h1 h2 n ht h99 h15075
  by_cases hbig : 1000 < n
  · obtain ⟨hnpos, i, j, k, hi1, hij, hjk, hP⟩ := ht
    by_cases h5 : i = 5
    · exact h2 n i j k hbig hi1 hij hjk hP h5 h99 h15075
    · exact h1 n i j k hbig hi1 hij hjk hP h5 h99 h15075
  · exact finite_part n (by omega) ht h99 h15075

end OMA.R_oeis_a245688_R2

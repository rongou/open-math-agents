import OMAStatements.S_oeis_a327593

/-!
# Reduction of OEIS A327593: both conjectures reduce to even solutions of `2^k ≡ 1 (mod (k+1)^2)`

The target is the conjunction of
1. every Wieferich prime `p` gives a term `p - 1`, and
2. every `k ≥ 1` with `2^k ≡ 1 (mod (k+1)^2)` (A240719) is a term.

Part 1 is a special case of part 2: for a Wieferich prime `p`, `k = p - 1 ≥ 1` and `(k+1)^2 = p^2`.
So only part 2 carries content. In part 2, `k` is always even (`H2`): for odd `k`, `4 ∣ (k+1)^2`,
while `2^k` is `2` or `0` modulo `4`, never `1`. What is left (`H1`) is the base-`2^e` repdigit
property for even `k ≥ 2` with `2^k ≡ 1 (mod (k+1)^2)`, i.e. for `k + 1` odd.
-/

namespace OMA.R_oeis_a327593_R1

open OMA.S_oeis_a327593

/-- The core: every even `k ≥ 2` with `2^k ≡ 1 (mod (k+1)^2)` is a base-`2^e` repdigit
(`e ≥ 2`, `2^e < k`). -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → Even k → 2 ^ k ≡ 1 [MOD (k + 1) ^ 2] → InSeq k

/-- Parity: every `k ≥ 1` with `2^k ≡ 1 (mod (k+1)^2)` is even. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → 2 ^ k ≡ 1 [MOD (k + 1) ^ 2] → Even k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327593.main := by
  intro h1 h2
  have hA : ∀ k : ℕ, 1 ≤ k → 2 ^ k ≡ 1 [MOD (k + 1) ^ 2] → InSeq k := by
    intro k hk hm
    have he := h2 k hk hm
    have h2k : 2 ≤ k := by obtain ⟨r, hr⟩ := he; omega
    exact h1 k h2k he hm
  refine ⟨fun p hp hw => ?_, hA⟩
  have hp2 := hp.two_le
  apply hA (p - 1) (by omega)
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1]; exact hw

end OMA.R_oeis_a327593_R1

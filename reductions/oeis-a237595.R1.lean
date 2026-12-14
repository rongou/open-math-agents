import OMAStatements.S_oeis_a237595

-- Reduction oeis-a237595.R1 of A237595: a(n) = |{1 <= k <= n: n + pi(k^2) is prime}|, where pi(.) is given by A000720.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the A237595 conjectures (i)-(iii)

For prime `n` parts (i) and (ii) hold with `k = 1`, since `pi(1) = pi(0) = 0`.
What is left:
* H1: part (i) for composite `n > 4`, with `k ≥ 2`;
* H2: part (ii) for composite `n > 1`, with `k ≥ 2`;
* H3: part (iii), which is a statement about `pi` along `n + T_k`.

Numerics (C sieve up to 2^32): all three parts hold for every n up to 4e8;
the least admissible k stays below 400 there (records: (i) k=323, (ii) k=378, (iii) k=298).
-/

namespace OMA.R_oeis_a237595_R1

/-- Part (i) for composite `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → ¬ n.Prime →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k ^ 2)).Prime

/-- Part (ii) for composite `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime

/-- Part (iii). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ 2 * k ≤ n + 1 ∧
    (Nat.primeCounting (n + k * (k + 1) / 2)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237595.main := by
  intro h1 h2 h3
  have pc0 : Nat.primeCounting 0 = 0 := by decide
  have pc1 : Nat.primeCounting 1 = 0 := by decide
  refine ⟨?_, ?_, h3⟩
  · intro n hn
    unfold OMA.S_oeis_a237595.a
    rw [Finset.card_pos]
    by_cases hp : n.Prime
    · refine ⟨1, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_refl 1, by omega⟩, ?_⟩
      simpa [pc1] using hp
    · obtain ⟨k, hk2, hkn, hpr⟩ := h1 n hn hp
      refine ⟨k, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hkn⟩, hpr⟩
  · intro n hn
    by_cases hp : n.Prime
    · refine ⟨1, le_refl 1, by omega, ?_⟩
      simpa [pc0] using hp
    · obtain ⟨k, hk2, hkn, hpr⟩ := h2 n hn hp
      exact ⟨k, by omega, hkn, hpr⟩

end OMA.R_oeis_a237595_R1

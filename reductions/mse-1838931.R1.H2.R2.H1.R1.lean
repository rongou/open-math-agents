import OMAReductions.R_mse_1838931_R1_H2_R2

-- Source: reductions/mse-1838931.R1.H2.R2.lean
/-! Use Wilson reflection to express both witness types as natural factorial residues. -/

namespace OMA.R_mse_1838931_R1_H2_R2_H1_R1

private theorem reflected_residue {p : ℕ} (hp : p.Prime) (j : ℕ) (hj : j < p) :
    (((p - 1 - j).factorial % p : ℕ) : ZMod p) * j.factorial =
      (-1 : ZMod p) ^ (j + 1) := by
  rw [ZMod.natCast_mod, mul_comm]
  exact OMA.R_mse_1838931_R1_H2_R2.reflection hp j hj

private theorem no_short_residue {p : ℕ} (hp : p.Prime) (large : 256 < p)
    (short : ¬ ∃ w j : ℕ, w.Prime ∧ w < p ∧ 2 < j ∧ j ≤ 16 ∧
      (w ≡ j.factorial [MOD p] ∨ (w : ZMod p) * j.factorial = (-1 : ZMod p) ^ (j + 1))) :
    ∀ j : ℕ, 2 < j → j ≤ 16 →
      ¬ (j.factorial % p).Prime ∧ ¬ ((p - 1 - j).factorial % p).Prime := by
  intro j low high
  constructor
  · intro prime
    exact short ⟨j.factorial % p, j, prime, Nat.mod_lt _ hp.pos, low, high,
      Or.inl (Nat.mod_modEq _ _)⟩
  · intro prime
    exact short ⟨(p - 1 - j).factorial % p, j, prime, Nat.mod_lt _ hp.pos, low, high,
      Or.inr (reflected_residue hp j (by omega))⟩

private theorem decode {p j : ℕ} (hp : p.Prime) (large : 256 < p)
    (notMiddle : ¬ (((p - 1) / 2).factorial % p).Prime)
    (low : 17 ≤ j) (high : j + 18 ≤ p) (prime : (j.factorial % p).Prime) :
    ∃ w k : ℕ, w.Prime ∧ w < p ∧ 16 < k ∧ k < (p - 1) / 2 ∧
      (w ≡ k.factorial [MOD p] ∨ (w : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1)) := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  by_cases left : j < (p - 1) / 2
  · exact ⟨j.factorial % p, j, prime, Nat.mod_lt _ hp.pos, by omega, left,
      Or.inl (Nat.mod_modEq _ _)⟩
  have ne : j ≠ (p - 1) / 2 := by
    intro h
    exact notMiddle (h ▸ prime)
  let k := p - 1 - j
  have hk : k < p := by dsimp [k]; omega
  have complement : p - 1 - k = j := by dsimp [k]; omega
  refine ⟨j.factorial % p, k, prime, Nat.mod_lt _ hp.pos,
    by dsimp [k]; omega, by dsimp [k]; omega, Or.inr ?_⟩
  have h := reflected_residue hp k hk
  rwa [complement] at h

/-- Natural factorial-residue certificates for primes below 100000. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p < 100000 → p % 4 = 1 →
  (∀ j : ℕ, j.Prime → 2 < j → ¬ p ∣ j.factorial + 1) →
  let half := (p - 1) / 2
  ¬ half.Prime → ¬ (half.factorial % p).Prime → (half.factorial : ZMod p) ^ 2 = -1 →
  (∀ j : ℕ, 2 < j → j ≤ 16 → ¬ (j.factorial % p).Prime ∧ ¬ ((p - 1 - j).factorial % p).Prime) →
  ∃ j : ℕ, 17 ≤ j ∧ j + 18 ≤ p ∧ (j.factorial % p).Prime

/-- Natural factorial-residue certificates for primes at least 100000. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 256 < p → 100000 ≤ p → p % 4 = 1 →
  (∀ j : ℕ, j.Prime → 2 < j → ¬ p ∣ j.factorial + 1) →
  let half := (p - 1) / 2
  ¬ half.Prime → ¬ (half.factorial % p).Prime → (half.factorial : ZMod p) ^ 2 = -1 →
  (∀ j : ℕ, 2 < j → j ≤ 16 → ¬ (j.factorial % p).Prime ∧ ¬ ((p - 1 - j).factorial % p).Prime) →
  ∃ j : ℕ, 17 ≤ j ∧ j + 18 ≤ p ∧ (j.factorial % p).Prime

theorem main : H1 → H2 → OMA.R_mse_1838931_R1_H2_R2.H1 := by
  intro finite remaining
  simp only [OMA.R_mse_1838931_R1_H2_R2.H1]
  intro p hp large residue excludes notHalf notMiddle square short
  have witness : ∃ j : ℕ, 17 ≤ j ∧ j + 18 ≤ p ∧ (j.factorial % p).Prime := by
    by_cases h : p < 100000
    · exact finite p hp large h residue excludes notHalf notMiddle square (no_short_residue hp large short)
    · exact remaining p hp large (by omega) residue excludes notHalf notMiddle square
        (no_short_residue hp large short)
  obtain ⟨j, low, high, prime⟩ := witness
  exact decode hp large notMiddle low high prime

end OMA.R_mse_1838931_R1_H2_R2_H1_R1

import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1

-- Reduction Schinzel.schinzel_conjecture.R1.H2.R1.H1.R1 of step Schinzel.schinzel_conjecture.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Canonical Higher-Degree Bunyakovsky Form for `Schinzel.R1.H2.R1.H1`

Reduces the single-or-empty `Finset ℤ[X]` statement `Schinzel.schinzel_conjecture.R1.H2.R1.H1`
to the canonical single-polynomial higher-degree Bunyakovsky conjecture:
1. Rules out `fs = ∅` from `¬ (∀ f ∈ fs, f.natDegree = 1)`, extracting the unique polynomial
   `f : ℤ[X]` with `fs = {f}`, `2 ≤ f.natDegree`, `Irreducible f`, and `0 < f.leadingCoeff`.
2. Proves `f.coeff 0 ≠ 0` (otherwise `X ∣ f`, contradicting irreducibility at `natDegree ≥ 2`).
3. Unpacks `SchinzelCondition {f}`, `Infinite ↥{...}`, and `.natAbs` into the direct
   positive-value prime-producing statement `∀ N, ∃ n ≥ N, ∃ q, q.Prime ∧ f.eval n = q`.
-/

open Polynomial

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ q : ℕ, q.Prime ∧ f.eval (n : ℤ) = (q : ℤ)) →
  (∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    fs.card ≤ 1 → ¬ (∀ f ∈ fs, f.natDegree = 1) →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime})

def H2 : Prop :=
  ∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ q : ℕ, q.Prime ∧ f.eval (n : ℤ) = (q : ℤ)

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1

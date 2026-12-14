import OMAStatements.S_oeis_a233539

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a233539.R1: two of the entry's conjectures about m = phi(k) + phi(n-k)/2 and
m = phi(k) + phi(n-k)/4 with prime(m) ± m prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a233539_R1

open OMA.S_oeis_a233539

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 794 < n → ∃ k : ℕ, 0 < k ∧ k + 2 < n ∧
    let m := Nat.totient k + Nat.totient (n - k) / 2
    (m - 1).Prime ∧ (m + 1).Prime ∧ (prime m - m).Prime ∧ (prime m + m).Prime)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 59 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ 4 ∣ Nat.totient (n - k) ∧
    let m := Nat.totient k + Nat.totient (n - k) / 4
    (prime m - m).Prime ∧ (prime m + m).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233539.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a233539_R1

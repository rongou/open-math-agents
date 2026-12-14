import OMAStatements.S_mo_347914

/-!
# mo-347914, reduction R2: split by the number of terms `m`

Credit: @bigdegenenergy (reduction); problem from MathOverflow 347914 (@JeremyDevs).

* `H1` is the classical case `m ≤ 2`, which can be proved now.
  - For `m = 1`, take `A = (1)`. Any prime `p ∤ q₁` divides no `q₁ ^ n`.
  - For `m = 2`, take `A = (1, -ℓ)` with `ℓ` an odd prime, `ℓ ∤ q₁ q₂`. A prime `p ∤ q₁ q₂`
    divides `q₁ ^ n - ℓ q₂ ^ n` only if `ℓ ≡ (q₁ / q₂) ^ n (mod p)`. Dirichlet's theorem with CRT
    gives infinitely many primes `p` with `p ≡ 1 (mod 8)`, `p ≡ 1 (mod r)` for each odd prime
    `r ∣ q₁ q₂`, and `p` a non-residue mod `ℓ`. Quadratic reciprocity then makes `q₁ q₂`
    (hence `q₁ / q₂ = q₁ q₂ / q₂²` and all its powers) a square mod `p`, while `ℓ` is not one.
* `H2` is the open remainder `m ≥ 3`.

Combination: split on `m ≤ 2` versus `3 ≤ m`.
-/

namespace OMA.R_mo_347914_R2

/-- The proven special case: at most two terms. -/
def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ 2 → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

/-- The open remainder: at least three terms. -/
def H2 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_347914.main := by
  intro h1 h2 m hm q hq h2q
  rcases Nat.lt_or_ge 2 m with h | h
  · exact h2 m h q hq h2q
  · exact h1 m hm h q hq h2q

end OMA.R_mo_347914_R2

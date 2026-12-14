import Mathlib

namespace OMA.S_mo_198959

/-- The staircase Young diagram `Δ_n = (n-1, n-2, ..., 1)` as a finite set of `(row, col)` cells. -/
def staircase (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 + 1 < n)

/-- The skew staircase Young diagram `Δ_{2n} \ (n)^n` obtained by removing the `n × n` square. -/
def skewStaircase (n : ℕ) : Finset (ℕ × ℕ) :=
  (staircase (2 * n)).filter (fun p => ¬ (p.1 < n ∧ p.2 < n))

/-- Standard Young tableaux of shape `S`: bijections `S ≃ Fin S.card` that are strictly increasing
along rows and along columns. -/
abbrev SYT (S : Finset (ℕ × ℕ)) : Type :=
  { e : S ≃ Fin S.card //
      (∀ p q : S, p.1.1 = q.1.1 → p.1.2 < q.1.2 → e p < e q) ∧
      (∀ p q : S, p.1.2 = q.1.2 → p.1.1 < q.1.1 → e p < e q) }

/-- The number of standard Young tableaux of skew shape `Δ_{2n} \ (n)^n` equals
`C(2 * C(n, 2), C(n, 2)) * (f^{Δ_n})^2`. -/
theorem main :
    ∀ n : ℕ,
      Fintype.card (SYT (skewStaircase n)) =
        Nat.choose (2 * Nat.choose n 2) (Nat.choose n 2) *
          (Fintype.card (SYT (staircase n))) ^ 2 := by
  sorry

end OMA.S_mo_198959

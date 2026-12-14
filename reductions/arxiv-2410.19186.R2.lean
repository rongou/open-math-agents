import OMAStatements.S_arxiv_2410_19186

/-!
Reduction for arXiv:2410.19186 (Cooper, Huber, Opoku), Conjecture 5.1.
Credit: @bigdegenenergy.

H1 (provable special case): the one-factor case `b = c = 0`. The integrand
`(1 - k^2)^a / k^(a+1)` has a rational primitive exactly when `a = 2m+1` or
`a = -2m-2` (m ≥ 0). For odd `a ≥ 1` there is an explicit primitive. For even
`a ≥ 0` the residue at `0` is a nonzero central binomial coefficient. For odd
`a < 0` the residues at `k = ±1` are nonzero.
H2 (open remainder): the same equivalence for every triple with `(b, c) ≠ (0, 0)`.

Combination: split on whether `b = c = 0`. When `b = c = 0` the integrand
simplifies to the H1 form. Of the twelve listed triples and the four families,
the only ones with `b = c = 0` are `(1,0,0)`, `(-2,0,0)`, `(2m+1,0,0)` and
`(-2m-2,0,0)`, so the list membership simplifies to H1's condition.
-/

namespace OMA.R_arxiv_2410_19186_R2

/-- H1: the one-factor case `b = c = 0`. -/
def H1 : Prop :=
  ∀ a : ℤ,
    (∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
        ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a / (RatFunc.X : RatFunc ℂ) ^ (a + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)) ↔
    ∃ m : ℕ, a = 2 * (m : ℤ) + 1 ∨ a = -2 * (m : ℤ) - 2

/-- H2: the remaining triples with `(b, c) ≠ (0, 0)`. -/
def H2 : Prop :=
  ∀ a b c : ℤ, (b ≠ 0 ∨ c ≠ 0) →
    ((∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
        ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a *
            (1 + (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ b *
            (1 - 4 * (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ c /
            (RatFunc.X : RatFunc ℂ) ^ (a + b + c + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)) ↔
    ((a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
      (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        (a, b, c) = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
        (a, b, c) = (2 * (m : ℤ) + 1, 0, 0) ∨
        (a, b, c) = (-2 * (m : ℤ) - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_19186.main := by
  intro h1 h2 a b c
  by_cases hbc : b ≠ 0 ∨ c ≠ 0
  · exact h2 a b c hbc
  · push_neg at hbc
    obtain ⟨rfl, rfl⟩ := hbc
    have hI : ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a *
            (1 + (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ (0 : ℤ) *
            (1 - 4 * (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ (0 : ℤ) /
            (RatFunc.X : RatFunc ℂ) ^ (a + 0 + 0 + 1)) =
        (1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a / (RatFunc.X : RatFunc ℂ) ^ (a + 1) := by
      simp
    have hL : ((a, (0 : ℤ), (0 : ℤ)) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
      (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        (a, (0 : ℤ), (0 : ℤ)) = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (2 * (m : ℤ) + 1, 0, 0) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (-2 * (m : ℤ) - 2, 0, 0) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2)) ↔
        ∃ m : ℕ, a = 2 * (m : ℤ) + 1 ∨ a = -2 * (m : ℤ) - 2 := by
      constructor
      · rintro (hmem | ⟨m, h | h | h | h⟩)
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
          all_goals first
            | exact absurd h (by omega)
            | exact ⟨0, by omega⟩
            | (exfalso; omega)
        · simp only [Prod.mk.injEq] at h; omega
        · simp only [Prod.mk.injEq] at h; exact ⟨m, Or.inl h.1⟩
        · simp only [Prod.mk.injEq] at h; exact ⟨m, Or.inr h.1⟩
        · simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨m, h | h⟩
        · exact Or.inr ⟨m, Or.inr (Or.inl (by rw [h]))⟩
        · exact Or.inr ⟨m, Or.inr (Or.inr (Or.inl (by rw [h])))⟩
    show (∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
        ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a *
            (1 + (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ (0 : ℤ) *
            (1 - 4 * (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ (0 : ℤ) /
            (RatFunc.X : RatFunc ℂ) ^ (a + 0 + 0 + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)) ↔
    ((a, (0 : ℤ), (0 : ℤ)) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
      (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        (a, (0 : ℤ), (0 : ℤ)) = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (2 * (m : ℤ) + 1, 0, 0) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (-2 * (m : ℤ) - 2, 0, 0) ∨
        (a, (0 : ℤ), (0 : ℤ)) = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2))
    rw [hI, hL]
    exact h1 a

end OMA.R_arxiv_2410_19186_R2

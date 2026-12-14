import OMAStatements.S_mo_478556

/-!
Credit: @bigdegenenergy

Fixing the two pair sums at 1 and -2 gives the quadruple
`(n, 1 - n, m - 1, -m - 1)` and an indefinite quadratic form in `n, m`.
The Pell unit `3 + 2√2` acts on `(2*n - 1, 2*m)` and gives the recurrence
used to make the first coordinate arbitrarily large. For all other values,
it suffices to improve the first coordinate of any given representation.
-/

namespace OMA.R_mo_478556_R2

open scoped BigOperators

/-- For the pair sums 1 and -2, each value attained in the indicated cone
is attained with arbitrarily large first coordinate in the same cone. -/
def H1 : Prop :=
  ∀ n m : ℤ, 1 ≤ n → 0 ≤ m → ∀ B : ℤ,
    ∃ a b : ℤ, B < a ∧ 1 ≤ a ∧ 0 ≤ b ∧
      3 * a * (a - 1) - 6 * b ^ 2 - 1 = 3 * n * (n - 1) - 6 * m ^ 2 - 1

/-- Outside that family, improve a given representation in its first coordinate. -/
def H2 : Prop :=
  ∀ k : ℤ, (¬ ∃ n m : ℤ, 1 ≤ n ∧ 0 ≤ m ∧ k = 3 * n * (n - 1) - 6 * m ^ 2 - 1) →
    ∀ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k →
      ∃ y : Fin 4 → ℤ, x 0 < y 0 ∧ (∑ i, y i ^ 3) = k

/-- Iterating the integral Pell move preserves the value and grows the first coordinate. -/
theorem pellFamily : H1 := by
  intro n m hn hm B
  have growing : ∀ t : ℕ, ∃ a b : ℤ, (t : ℤ) + 1 ≤ a ∧ 0 ≤ b ∧
      3 * a * (a - 1) - 6 * b ^ 2 - 1 = 3 * n * (n - 1) - 6 * m ^ 2 - 1 := by
    intro t
    induction t with
    | zero => exact ⟨n, m, by simpa using hn, hm, rfl⟩
    | succ t ih =>
        obtain ⟨a, b, ha, hb, hval⟩ := ih
        refine ⟨3*a + 4*b - 1, 2*a + 3*b - 1, by omega, by omega, ?_⟩
        calc
          _ = 3 * a * (a - 1) - 6 * b ^ 2 - 1 := by ring
          _ = _ := hval
  obtain ⟨a, b, ha, hb, hval⟩ := growing B.toNat
  exact ⟨a, b, by omega, by omega, hb, hval⟩

private theorem pair_sum_identity (a b : ℤ) :
    (∑ i : Fin 4, (![a, 1-a, b-1, -b-1] i) ^ 3) =
      3 * a * (a - 1) - 6 * b ^ 2 - 1 := by
  rw [Fin.sum_univ_four]
  change a^3 + (1-a)^3 + (b-1)^3 + (-b-1)^3 = _
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_478556.main := by
  intro h1 h2 k ⟨x, hx⟩
  let S : Set (Fin 4 → ℤ) := {w | (∑ i, w i ^ 3) = k}
  change S.Infinite
  intro hfin
  -- A finite nonempty set of representations has a largest first coordinate.
  obtain ⟨z, hz⟩ :=
    Set.Finite.exists_maximalFor (fun w : Fin 4 → ℤ => w 0) S hfin ⟨x, hx⟩
  by_cases h : ∃ n m : ℤ, 1 ≤ n ∧ 0 ≤ m ∧ k = 3 * n * (n - 1) - 6 * m ^ 2 - 1
  · obtain ⟨n, m, hn, hm, hk⟩ := h
    obtain ⟨a, b, hab, _, _, hv⟩ := h1 n m hn hm (z 0)
    have hy : ![a, 1-a, b-1, -b-1] ∈ S := (pair_sum_identity a b).trans (hv.trans hk.symm)
    exact hz.not_gt hy hab
  · obtain ⟨y, hygt, hy⟩ := h2 k h z hz.prop
    exact hz.not_gt hy hygt

end OMA.R_mo_478556_R2

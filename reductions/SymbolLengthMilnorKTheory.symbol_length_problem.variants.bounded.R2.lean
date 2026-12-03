import FormalConjectures.Other.SymbolLengthMilnorKTheory

/-! Coordinate tame residues reduce the boundedness question to high degrees. -/

-- Reduction SymbolLengthMilnorKTheory.symbol_length_problem.variants.bounded.R2 of The symbol length of $K^M_n(\mathbb{C}(x_1, \dots, x_m))/p$ — bounded
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2

open MilnorK (symbolLengthBounds)

/-- Descending along a coordinate valuation transfers a symbol bound from
one higher degree over a field with one more variable. -/
def H1 : Prop :=
  ∀ m n p B : ℕ, 0 < n → p.Prime →
    B ∈ symbolLengthBounds (MvRatFunc (Fin (m + 1)) ℂ) p (n + 1) →
    (n + 1) * B ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

/-- It suffices to bound the symbol length in degrees at least half the
number of variables. -/
def H2 : Prop :=
  ∀ m n p : ℕ, 0 < n → p.Prime → m ≤ 2 * n →
    (symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n).Nonempty

lemma descend_iterated (descent : H1) {m n p : ℕ} (positive : 0 < n) (prime : p.Prime)
    (shift : ℕ) :
    (symbolLengthBounds (MvRatFunc (Fin (m + shift)) ℂ) p (n + shift)).Nonempty →
    (symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n).Nonempty := by
  induction shift with
  | zero => simp
  | succ shift ih =>
    rintro ⟨B, bound⟩
    apply ih
    refine ⟨(n + shift + 1) * B, descent (m + shift) (n + shift) p B (by omega) prime ?_⟩
    have fieldIndex : m + shift + 1 = m + shift.succ := by omega
    have degreeIndex : n + shift + 1 = n + shift.succ := by omega
    have membership := congrArg₂ (fun vars deg : ℕ =>
      B ∈ symbolLengthBounds (MvRatFunc (Fin vars) ℂ) p deg) fieldIndex degreeIndex
    exact Eq.mpr membership bound

theorem main : H1 → H2 → type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.bounded := by
  intro descent highDegree m n p prime
  by_cases zero : n = 0
  · subst n
    exact ⟨p - 1, MilnorK.sub_one_mem_symbolLengthBounds_zero _ _ prime.pos⟩
  exact descend_iterated descent (by omega) prime m
    (highDegree (m + m) (n + m) p (by omega) prime (by omega))

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2

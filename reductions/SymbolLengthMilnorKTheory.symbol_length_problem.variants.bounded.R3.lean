import FormalConjectures.Other.SymbolLengthMilnorKTheory

-- Credit: @bigdegenenergy

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3

open MilnorK

/-- In one variable, the Milnor K-groups mod a prime vanish in degrees at least two. -/
def H1 : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → grade (MvRatFunc (Fin 1) ℂ) p n = ⊥

/-- The remaining higher-degree boundedness problem, outside the one-variable case. -/
def H2 : Prop :=
  ∀ m n p : ℕ, m ≠ 1 → 2 ≤ n → p.Prime →
    (symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n).Nonempty

theorem main : H1 → H2 →
    type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.bounded := by
  intro h1 h2 m n p hp
  rcases n with _ | _ | n
  · exact ⟨p - 1, sub_one_mem_symbolLengthBounds_zero _ p hp.pos⟩
  · exact ⟨1, one_mem_symbolLengthBounds_one _ p⟩
  · have hn : 2 ≤ n + 2 := by omega
    by_cases hm : m = 1
    · subst m
      exact ⟨0, (zero_mem_symbolLengthBounds_iff _ p).2 (h1 _ p hn hp)⟩
    · exact h2 _ _ p hm hn hp

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3

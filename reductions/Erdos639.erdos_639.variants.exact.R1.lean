import FormalConjectures.ErdosProblems.«639»

/-!
# Reduction of the exact value in Erdős Problem 639

`Erdos639.erdos_639.variants.exact` says that the maximum of `uncoveredEdges C` over all
two-colourings of the edges of the complete graph on `Fin n` is `n.choose 2` for `n ≤ 5`, `10`
for `n = 6`, and `n ^ 2 / 4` otherwise, expressed as `IsGreatest` of the range. A greatest
element of a range has two halves: a colouring that attains the value, and the statement that no
colouring exceeds it. The first is a construction, the second is the extremal argument, and
neither implies the other.
-/

namespace OMA.R_Erdos639_erdos_639_variants_exact_R1

open Erdos639

/-- Attainment: some colouring leaves exactly the recorded number of uncovered edges. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) ∈
      Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard

/-- The extremal bound: no colouring leaves more uncovered edges. -/
def H2 : Prop :=
  ∀ (n : ℕ) (C : Sym2 (Fin n) → Fin 2),
    (uncoveredEdges C).ncard ≤ (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4)

theorem main : H1 → H2 → type_of% @Erdos639.erdos_639.variants.exact := by
  intro h1 h2 n
  refine ⟨?_, ?_⟩
  · exact h1 n
  · rintro w ⟨C, rfl⟩
    exact h2 n C

end OMA.R_Erdos639_erdos_639_variants_exact_R1

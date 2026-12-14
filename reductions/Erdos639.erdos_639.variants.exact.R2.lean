import FormalConjectures.ErdosProblems.«639»

/-!
# Second decomposition of the exact value in Erdős Problem 639

`Erdos639.erdos_639.variants.exact` gives the maximum of `uncoveredEdges` over all
two-colourings as a three-branch expression: `n.choose 2` for `n ≤ 5`, `10` for `n = 6`, and
`n ^ 2 / 4` for larger `n`. The first reduction splits each `IsGreatest` into attainment and the
extremal bound; this one splits by the branch of the formula. The three regimes have different
extremal structure, so they are proved separately, and the case `n = 6`, where the general
formula fails, is a single finite statement.
-/

namespace OMA.R_Erdos639_erdos_639_variants_exact_R2

open Erdos639

/-- The small regime: for `n ≤ 5` the maximum is `n.choose 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5 →
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard) (n.choose 2)

/-- The exceptional case `n = 6`, where the maximum is `10`. -/
def H2 : Prop :=
  IsGreatest (Set.range fun C : Sym2 (Fin 6) → Fin 2 => (uncoveredEdges C).ncard) 10

/-- The general regime: for `7 ≤ n` the maximum is `n ^ 2 / 4`. -/
def H3 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard) (n ^ 2 / 4)

theorem main : H1 → H2 → H3 → type_of% @Erdos639.erdos_639.variants.exact := by
  intro h1 h2 h3 n
  by_cases h5 : n ≤ 5
  · have hval : (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) = n.choose 2 :=
      if_pos h5
    rw [hval]
    exact h1 n h5
  · by_cases h6 : n = 6
    · subst h6
      have hval : (if 6 ≤ 5 then Nat.choose 6 2 else if 6 = 6 then 10 else 6 ^ 2 / 4) = 10 := by
        norm_num
      rw [hval]
      exact h2
    · have h7 : 7 ≤ n := by omega
      have hval : (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) = n ^ 2 / 4 := by
        rw [if_neg h5, if_neg h6]
      rw [hval]
      exact h3 n h7

end OMA.R_Erdos639_erdos_639_variants_exact_R2

import FormalConjectures.ErdosProblems.«1022»

/-!
# Reduction of the Lovász bound (Erdős Problem 1022, variant lovasz)

`Erdos1022.erdos_1022.variants.lovasz` says that `1` is the greatest real `c` such that sparse
graphs satisfy property B up to the constant `c`, stated as `IsGreatest {c : ℝ |
SparseImpliesPropertyB 2 c} 1`. A greatest element of such a set of reals has two halves: `1`
itself is admissible, and no larger constant is. The first is a statement that the property holds
at the threshold; the second is the sharpness statement that it fails just above it. Neither
implies the other.
-/

namespace OMA.R_Erdos1022_erdos_1022_variants_lovasz_R1

open Erdos1022

/-- Attainment: the constant `1` is admissible. -/
def H1 : Prop := (1 : ℝ) ∈ {c : ℝ | SparseImpliesPropertyB 2 c}

/-- Sharpness: no larger constant is admissible. -/
def H2 : Prop := ∀ c : ℝ, c ∈ {c : ℝ | SparseImpliesPropertyB 2 c} → c ≤ 1

theorem main : H1 → H2 → type_of% @Erdos1022.erdos_1022.variants.lovasz := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos1022_erdos_1022_variants_lovasz_R1

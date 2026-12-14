import FormalConjectures.ErdosProblems.«1130»

/-!
# Reduction of the canonical-node characterisation (Erdős Problem 1130)

`Erdos1130.erdos_1130.variants.canonical` states an equality of two sets of node sets: those
that maximise the smallest interior gap, and those whose interior local maxima are all equal
(the equioscillating ones). An equality of sets is two inclusions, and each inclusion carries a
different piece of mathematics. One asks whether maximality forces equioscillation; the other
whether equioscillation gives maximality. Neither direction implies the other.
-/

namespace OMA.R_Erdos1130_erdos_1130_variants_canonical_R1

open Erdos1130 Erdos1129

/-- Maximality of the smallest interior gap forces equioscillation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), IsCanonical x →
    (∀ y : Fin n → ℝ, IsCanonical y → minInteriorGapMax y ≤ minInteriorGapMax x) →
    Equioscillates x

/-- Equioscillation gives maximality of the smallest interior gap. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), IsCanonical x → Equioscillates x →
    ∀ y : Fin n → ℝ, IsCanonical y → minInteriorGapMax y ≤ minInteriorGapMax x

theorem main : H1 → H2 → type_of% @Erdos1130.erdos_1130.variants.canonical := by
  intro h1 h2 n
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, h1 n x hx hmax⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, h2 n x hx heq⟩

end OMA.R_Erdos1130_erdos_1130_variants_canonical_R1

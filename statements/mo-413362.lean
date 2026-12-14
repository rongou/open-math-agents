import Mathlib

namespace OMA.S_mo_413362

/-- In the free group `F₂ = ⟨a, b⟩` with peripheral subgroup `P = ⟨a⟩`, there exists a finite
symmetric generating set `Y` such that for every `n : ℕ` there is a geodesic word `w` of length
`n` over `Y` with no nonempty subword evaluating into `P` (so its electrification is `w` itself),
yet its endpoint has word length at most `3` in `Y ∪ P`. Thus the electrification of geodesics
need not be uniformly quasigeodesic in the electrified Cayley graph. -/
theorem main :
    ∃ Y : Finset (FreeGroup (Fin 2)),
      (∀ y ∈ Y, y⁻¹ ∈ Y) ∧
      Subgroup.closure (Y : Set (FreeGroup (Fin 2))) = ⊤ ∧
      ∀ n : ℕ, ∃ w : List (FreeGroup (Fin 2)),
        w.length = n ∧
        (∀ x ∈ w, x ∈ Y) ∧
        (∀ w' : List (FreeGroup (Fin 2)), (∀ x ∈ w', x ∈ Y) → w'.prod = w.prod → w.length ≤ w'.length) ∧
        (∀ u v t : List (FreeGroup (Fin 2)), w = u ++ v ++ t → v ≠ [] →
          v.prod ∉ Subgroup.zpowers (FreeGroup.of (0 : Fin 2))) ∧
        (∃ e : List (FreeGroup (Fin 2)), e.length ≤ 3 ∧
          (∀ x ∈ e, x ∈ (Y : Set (FreeGroup (Fin 2))) ∪
            (Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) : Set (FreeGroup (Fin 2)))) ∧
          e.prod = w.prod) := by
  sorry

end OMA.S_mo_413362

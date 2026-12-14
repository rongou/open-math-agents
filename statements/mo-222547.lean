import Mathlib

namespace OMA.S_mo_222547

/-- For a degree-2 extension `L / F` of function fields over `K` (corresponding to a finite
degree-2 morphism of smooth projective curves `C → C'`), let `gon(E)` be the minimum positive
index `[E : K(t)]` over `t ∈ E`. If `F` has finite gonality `k > 0`, then `L` has finite
gonality `≤ 2k`; moreover, if every `t ∈ L` with `0 < [L : K(t)] < 2k` lies in `F`
(i.e. every map `C → ℙ¹` of degree `< 2k` factors through `C → C'`), then `gon(L) = 2k`. -/
theorem main :
    ∀ (K : Type) [Field K] (F : Type) [Field F] (L : Type) [Field L]
      [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
      (k : ℕ), 0 < k → Module.finrank F L = 2 →
      (∃ t : F, Module.finrank (IntermediateField.adjoin K ({t} : Set F)) F = k) →
      (∀ t : F, 0 < Module.finrank (IntermediateField.adjoin K ({t} : Set F)) F →
        k ≤ Module.finrank (IntermediateField.adjoin K ({t} : Set F)) F) →
      (∃ t : L, Module.finrank (IntermediateField.adjoin K ({t} : Set L)) L = 2 * k) ∧
      ((∀ t : L, 0 < Module.finrank (IntermediateField.adjoin K ({t} : Set L)) L →
          Module.finrank (IntermediateField.adjoin K ({t} : Set L)) L < 2 * k →
          ∃ s : F, algebraMap F L s = t) →
        ∀ t : L, 0 < Module.finrank (IntermediateField.adjoin K ({t} : Set L)) L →
          2 * k ≤ Module.finrank (IntermediateField.adjoin K ({t} : Set L)) L) := by
  sorry

end OMA.S_mo_222547

import OMAStatements.S_mo_79528
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Proof of `OMA.S_mo_79528.main`: an injective `AddMonoidHom` `(Fin m → ℤ) →+ (Fin n → ℤ)` is
`ℤ`-linear (`AddMonoidHom.toIntLinearMap`), so `LinearMap.finrank_le_finrank_of_injective` over
the commutative ring `ℤ` yields `m ≤ n`, contradicting `n < m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_79528.main := by
  intro m n hnm ⟨f, hf⟩
  have hle : Module.finrank ℤ (Fin m → ℤ) ≤ Module.finrank ℤ (Fin n → ℤ) :=
    LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_238110

/--
MathOverflow 238110: Dimension of a sheaf cohomology group on a curve `C` of genus
`g > 1` in the universal curve `C → M_{g,1} → M_g`.

In the cohomology long exact sequence of the normal bundle short exact sequence
`0 → T_C → T M_{g,1}|_C → N_C → 0`:
`0 → H⁰(T_C) → H⁰(T M_{g,1}|_C) → H⁰(N_C) --δ--> H¹(T_C) → H¹(T M_{g,1}|_C) → H¹(N_C) → 0`,
given `H⁰(T_C) = 0`, `dim_ℂ H¹(T_C) = 3g - 3` (`g > 1`), and that the Kodaira-Spencer
connecting map `δ : H⁰(N_C) →ₗ[ℂ] H¹(T_C)` is bijective:
1. `H⁰(T M_{g,1}|_C) = 0` (`Subsingleton` and `Module.finrank ℂ = 0`).
2. `δ ≠ 0` and `f₁ : H⁰(T M_{g,1}|_C) →ₗ[ℂ] H⁰(N_C)` admits no linear right inverse
   (hence the normal bundle short exact sequence cannot split).
3. `f₂ : H¹(T_C) →ₗ[ℂ] H¹(T M_{g,1}|_C)` vanishes identically and
   `f₃ : H¹(T M_{g,1}|_C) →ₗ[ℂ] H¹(N_C)` is bijective.

Credit: @yhay81
-/
theorem main :
    ∀ (g : ℕ), 1 < g →
      ∀ (H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC : Type*)
        [AddCommGroup H0_TC] [Module ℂ H0_TC]
        [AddCommGroup H0_TM] [Module ℂ H0_TM]
        [AddCommGroup H0_NC] [Module ℂ H0_NC]
        [AddCommGroup H1_TC] [Module ℂ H1_TC]
        [AddCommGroup H1_TM] [Module ℂ H1_TM]
        [AddCommGroup H1_NC] [Module ℂ H1_NC]
        (f0 : H0_TC →ₗ[ℂ] H0_TM)
        (f1 : H0_TM →ₗ[ℂ] H0_NC)
        (δ : H0_NC →ₗ[ℂ] H1_TC)
        (f2 : H1_TC →ₗ[ℂ] H1_TM)
        (f3 : H1_TM →ₗ[ℂ] H1_NC),
        Subsingleton H0_TC →
        Module.finrank ℂ H1_TC = 3 * g - 3 →
        LinearMap.ker f1 = LinearMap.range f0 →
        LinearMap.ker δ = LinearMap.range f1 →
        LinearMap.ker f2 = LinearMap.range δ →
        LinearMap.ker f3 = LinearMap.range f2 →
        Function.Surjective f3 →
        Function.Bijective δ →
        Subsingleton H0_TM ∧
        Module.finrank ℂ H0_TM = 0 ∧
        δ ≠ 0 ∧
        (¬ ∃ s : H0_NC →ₗ[ℂ] H0_TM, f1.comp s = LinearMap.id) ∧
        f2 = 0 ∧
        Function.Bijective f3 := by
  sorry

end OMA.S_mo_238110

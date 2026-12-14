import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs

/-! # Dixmier–Douady exponential connecting map equals the integral Bockstein W₃ = β(w₂)
Source: https://mathoverflow.net/questions/289577
Credit: @yhay81

For a smooth manifold `M`, the third integral Stiefel–Whitney class
`W₃(M) = β(w₂(M)) ∈ H³(M; ℤ)` is the image of `w₂(M) ∈ H²(M; ℤ/2)` under the
Bockstein connecting homomorphism of `0 → ℤ --(×2)--> ℤ → ℤ/2 → 0`, whereas
the Dixmier–Douady class `δ(Cl(TM)) ∈ H³(M; ℤ)` is the image of the
`U(1) ≅ ℝ/ℤ` gerbe class `ι_*(w₂(M)) ∈ H²(M; ℝ/ℤ)` under the exponential
connecting homomorphism of `0 → ℤ → ℝ → ℝ/ℤ → 0` (where `ι : ℤ/2 → ℝ/ℤ`
sends `1 ↦ 1/2 mod ℤ`).

We formalize this identification directly at the Čech cochain level for any
open cover index set `I` and any Čech 2-cocycle `c : I → I → I → ZMod 2`
(`cech2 c = 0`):
1. For any integral lift `c̃ : I → I → I → ℤ` of `c`, `2` divides `cech2 c̃`,
   defining the Bockstein 3-cocycle `β = (cech2 c̃) / 2` with `cech3 β = 0`.
2. For any real lift `r : I → I → I → ℝ` of `ι ∘ c` (i.e.,
   `r i j k - (c i j k).val / 2 ∈ ℤ`), the Čech coboundary `cech2 r` takes
   integer values, defining the exponential / Dixmier–Douady 3-cocycle `d`
   with `cech3 d = 0`.
3. Regardless of the choices of lifts `c̃` and `r`, the 3-cocycles `d` and `β`
   differ by an integral Čech 3-coboundary `cech2 b` (`b : I → I → I → ℤ`),
   proving `[δ_exp(ι ∘ c)] = [β(c)]` in `H³(I; ℤ)`.
-/

namespace OMA.S_mo_289577

/-- Čech coboundary `δ₂` on 2-cochains `f : I → I → I → G`. -/
def cech2 {I G : Type*} [AddCommGroup G] (f : I → I → I → G) (i j k l : I) : G :=
  f j k l - f i k l + f i j l - f i j k

/-- Čech coboundary `δ₃` on 3-cochains `h : I → I → I → I → G`. -/
def cech3 {I G : Type*} [AddCommGroup G] (h : I → I → I → I → G) (i₀ i₁ i₂ i₃ i₄ : I) : G :=
  h i₁ i₂ i₃ i₄ - h i₀ i₂ i₃ i₄ + h i₀ i₁ i₃ i₄ - h i₀ i₁ i₂ i₄ + h i₀ i₁ i₂ i₃

theorem main :
    ∀ {I : Type*} (c : I → I → I → ZMod 2)
      (cLift : I → I → I → ℤ) (rLift : I → I → I → ℝ),
      (∀ i j k l : I, cech2 c i j k l = 0) →
      (∀ i j k : I, (cLift i j k : ZMod 2) = c i j k) →
      (∀ i j k : I, ∃ m : ℤ, rLift i j k - ((c i j k).val : ℝ) / 2 = (m : ℝ)) →
      ∃ (β d : I → I → I → I → ℤ),
        (∀ i j k l : I, 2 * β i j k l = cech2 cLift i j k l) ∧
        (∀ i₀ i₁ i₂ i₃ i₄ : I, cech3 β i₀ i₁ i₂ i₃ i₄ = 0) ∧
        (∀ i j k l : I, (d i j k l : ℝ) = cech2 rLift i j k l) ∧
        (∀ i₀ i₁ i₂ i₃ i₄ : I, cech3 d i₀ i₁ i₂ i₃ i₄ = 0) ∧
        ∃ b : I → I → I → ℤ,
          ∀ i j k l : I, d i j k l - β i j k l = cech2 b i j k l := by
  sorry

end OMA.S_mo_289577

import Mathlib

/-!
# Factorisation through Hilbert space

Asked by A beginner mathmatician on MathOverflow.
https://mathoverflow.net/questions/488192
Credit @evnsnclr.

Does every bounded linear map from L¹(𝕋) modulo H₀¹(𝕋) to H∞(𝕋) factor
through a Hilbert space?

The Hardy-space notation H¹(𝕋) and H∞(𝕋) uses complex scalars and the
unit circle with normalized Haar measure. We use Mathlib's additive
circle ℝ/ℤ, with t corresponding to exp(2πit). We read H∞(𝕋) as the
subspace of L∞(𝕋) with vanishing negative Fourier coefficients, with
the essential supremum norm.

The sentence defining H₀¹(𝕋) as the closed span of polynomials with
constant coefficient zero gives the L¹-norm closure of the complex
span of the monomials of degrees 1, 2, and so on. The domain in the
question carries the quotient norm.

The final sentence asks for a factorization by two bounded complex
linear maps whose composition is the given map. A Hilbert space is
a complete complex inner product space. The intermediate space can
be taken in Type by restricting it to the closed span of the first
map's range, which is separable because the domain is separable.

Not stated here: the reverse-direction factorization and approximation
property questions are separate follow-ups in the comments.

Numerical control on 64 equally spaced circle points compared the
coefficients of zᵈ for d from −2 to 2 and modes −3 through 3 with the
Kronecker delta. It also checked the negative and constant coefficients
of 2z + (3 − i)z² against zero and the constant coefficient of 1
against one. The maximum absolute error across the 40 comparisons was
5.34 × 10⁻¹⁶.
-/

namespace OMA.S_mo_488192

open MeasureTheory
open scoped ENNReal

noncomputable section

instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev circleMeasure : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

abbrev CircleL1 := Lp ℂ 1 circleMeasure
abbrev CircleLInf := Lp ℂ ∞ circleMeasure

def hardyOneZero : Submodule ℂ CircleL1 :=
  (Submodule.span ℂ (Set.range fun n : ℕ => fourierLp 1 ((n : ℤ) + 1))).topologicalClosure

instance : IsClosed (hardyOneZero : Set CircleL1) :=
  Submodule.isClosed_topologicalClosure _

def boundaryFourierCoeff (k : ℤ) : CircleLInf →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff (⇑f) k
  map_add' f g := by
    rw [show fourierCoeff (⇑(f + g)) = fourierCoeff (⇑f + ⇑g) from
      fourierCoeff_congr_ae (Lp.coeFn_add f g)]
    rw [fourierCoeff.add ((Lp.memLp f).integrable (by simp))
      ((Lp.memLp g).integrable (by simp))]
    rfl
  map_smul' c f := by
    rw [show fourierCoeff (⇑(c • f)) = fourierCoeff (c • ⇑f) from
      fourierCoeff_congr_ae (Lp.coeFn_smul c f)]
    exact fourierCoeff.const_smul (⇑f) c k

def hardyInfinity : Submodule ℂ CircleLInf :=
  ⨅ n : ℕ, (boundaryFourierCoeff (-((n : ℤ) + 1))).ker

theorem main :
    ∀ T : (CircleL1 ⧸ hardyOneZero) →L[ℂ] hardyInfinity,
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (A : (CircleL1 ⧸ hardyOneZero) →L[ℂ] H)
        (B : H →L[ℂ] hardyInfinity), B.comp A = T := by
  sorry

end

end OMA.S_mo_488192


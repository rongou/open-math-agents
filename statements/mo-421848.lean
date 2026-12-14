import Mathlib

/-!
# Primes of supersingular reduction for non-CM elliptic curves

Source: https://mathoverflow.net/questions/421848
Credit: @Eloitor

Q1 asks about natural density among the finite primes of the number field.
For Q2, see Denis Charles, *Complex Multiplication Tests for Elliptic Curves*,
Corollary 6.2 (https://arxiv.org/abs/math/0409501), which counts by absolute norm.
Q3 asks separately about natural density among rational primes. A prime of
residue degree greater than one can contribute to Q3 even when its norm
exceeds the counting bound in Q1.
-/

namespace OMA.S_mo_421848

open Filter IsDedekindDomain NumberField
open scoped Classical Topology

/-- Over a number field, geometric CM is equivalent to the complex j-invariant
being a singular modulus, i.e. j(τ) for an imaginary quadratic τ.
Here j = E₄³ / Δ with the normalized Eisenstein series and Δ = η²⁴. -/
def HasCM {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic] :
    Prop :=
  ∃ (σ : F →+* ℂ) (τ : UpperHalfPlane),
    (minpoly ℚ (τ : ℂ)).natDegree = 2 ∧
      σ E.j = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

/-- A smooth special fibre is supersingular if its geometric points have
trivial p-torsion, where p is the residue characteristic. -/
def IsSupersingular {k : Type*} [Field k] (C : WeierstrassCurve k) : Prop :=
  C.IsElliptic ∧
    ∀ P : (C.baseChange (AlgebraicClosure k)).toAffine.Point, ringChar k • P = 0 → P = 0

/-- Take a minimal equation over the completion at v before reducing. -/
def SupersingularAt {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F)
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  let W := E.baseChange (v.adicCompletion F)
  IsSupersingular ((W.minimal (v.adicCompletionIntegers F)).reduction
    (v.adicCompletionIntegers F))

/-- Count each rational prime once if at least one place above it qualifies. -/
def LiesBelowSupersingular {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F)
    (p : ℕ) : Prop :=
  p.Prime ∧ ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧ SupersingularAt E v

theorem main :
    ∀ (F : Type*) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic],
      ¬ HasCM E →
        Tendsto (fun X : ℕ =>
          ({v : HeightOneSpectrum (𝓞 F) |
            Ideal.absNorm v.asIdeal ≤ X ∧ SupersingularAt E v}.ncard : ℝ) /
          ({v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ X}.ncard : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun X : ℕ =>
          ({p : ℕ | p ≤ X ∧ LiesBelowSupersingular E p}.ncard : ℝ) /
          (Nat.primeCounting X : ℝ))
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_421848


import Mathlib

/-! # What is the definition of an invariant of elliptic curve?
Source: https://mathoverflow.net/questions/60979 -/

namespace OMA.S_mo_60979

/-- Nonsingular Weierstrass equations over the base field. -/
abbrev Model (K : Type*) [Field K] := {W : WeierstrassCurve K // W.IsElliptic}

/-- Orbits under admissible Weierstrass substitutions, with nonzero scaling. -/
def modelSetoid (K : Type*) [Field K] : Setoid (Model K) where
  r W V := ∃ C : WeierstrassCurve.VariableChange K, C • W.val = V.val
  iseqv := by
    constructor
    · intro W
      exact ⟨1, one_smul _ _⟩
    · rintro W V ⟨C, h⟩
      exact ⟨C⁻¹, by rw [← h, ← mul_smul, inv_mul_cancel, one_smul]⟩
    · rintro W V U ⟨C, h⟩ ⟨D, k⟩
      exact ⟨D * C, by rw [mul_smul, h, k]⟩

abbrev Classes (K : Type*) [Field K] := Quotient (modelSetoid K)

def classOf {K : Type*} [Field K] (W : Model K) : Classes K := Quotient.mk _ W

noncomputable def jValue {K : Type*} [Field K] (W : Model K) : K :=
  letI : W.val.IsElliptic := W.property
  W.val.j

/-- Scalar invariants are precisely functions constant under admissible changes of
Weierstrass variables, hence precisely functions on the orbit quotient; the
usual j-value is an example. -/
theorem main : ∀ (K : Type*) [Field K],
    (∀ f : Model K → K,
      (∀ (W V : Model K) (C : WeierstrassCurve.VariableChange K),
        C • W.val = V.val → f W = f V) ↔
      ∃! g : Classes K → K, ∀ W, g (classOf W) = f W) ∧
    (∃! j : Classes K → K, ∀ W, j (classOf W) = jValue W) := by sorry

end OMA.S_mo_60979

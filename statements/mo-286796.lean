import Mathlib

/-!
# Additive reduction obstructs quasi-finiteness for the 3-torsion of J₀(27)

Source: https://mathoverflow.net/questions/286796
Credit: MathOverflow question; the model of J₀(27) is given in Diamond and Im,
  Modular forms and modular curves, Example 10.2.6.
See https://wstein.org/msri06/refs/Diamond-Im-Modular_forms_and_modular_curves.pdf.

The question asks in part whether squarefree gcd(m, N) ensures that the
m-torsion of the Néron model of J₀(N) is quasi-finite. Take N = 27 and
m = 3, so gcd(m, N) = 3. The identity component of the special fiber at 3
is the nonsingular group of the reduced minimal Weierstrass cubic
y² + y = x³ - 7. This group is additive, so its entire geometric fiber
is killed by 3. The statement below gives this obstruction on points over
every field of characteristic 3, including an algebraic closure.
-/

namespace OMA.S_mo_286796

def model (F : Type) [Field F] : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  a₄ := 0
  a₆ := -7

theorem main :
    Squarefree (Nat.gcd 3 27) ∧
    ∀ (F : Type) [Field F] [DecidableEq F] [CharP F 3],
      Nonempty ((model F).toAffine.Point ≃+ F) ∧
        ∀ P : (model F).toAffine.Point, (3 : ℕ) • P = 0 := by
  sorry

end OMA.S_mo_286796

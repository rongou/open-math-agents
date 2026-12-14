import Mathlib

/-! # When the image under a real morphism is constructible?
https://mathoverflow.net/questions/349780 -/

namespace OMA.S_mo_349780

abbrev Aff (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

inductive Constructible (m : ℕ) : Set (Aff m) → Prop
  | zero (p : Poly m) : Constructible m {y | MvPolynomial.eval y p = 0}
  | compl {s} : Constructible m s → Constructible m sᶜ
  | inter {s t} : Constructible m s → Constructible m t → Constructible m (s ∩ t)
  | union {s t} : Constructible m s → Constructible m t → Constructible m (s ∪ t)

/-- A sufficient fiber criterion: the image is constructible if the real fibers on the
closed subvariety can be described by finite affine-linear systems in the source
coordinates, with coefficients polynomial in the target coordinates. -/
theorem main :
    ∀ (n m : ℕ) (F : Fin m → Poly n) (E : Set (Poly n))
      (k : ℕ) (A : Fin k → Fin n → Poly m) (b : Fin k → Poly m),
      (∀ (y : Aff m) (x : Aff n),
        ((∀ p ∈ E, MvPolynomial.eval x p = 0) ∧
          (∀ j, MvPolynomial.eval x (F j) = y j)) ↔
        (∀ i, (∑ j, MvPolynomial.eval y (A i j) * x j) = MvPolynomial.eval y (b i))) →
      Constructible m ((fun x : Aff n => fun j => MvPolynomial.eval x (F j)) ''
        {x | ∀ p ∈ E, MvPolynomial.eval x p = 0}) := by sorry

end OMA.S_mo_349780

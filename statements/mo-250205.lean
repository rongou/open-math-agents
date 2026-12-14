import Mathlib

/-! # Complications barring differential rings with an infinite number of derivations
https://mathoverflow.net/questions/250205
-/

namespace OMA.S_mo_250205

/-- The prime differential ideal ascending chain condition can fail in the
ordinary polynomial presentation of the partial differential polynomial ring
in one differential indeterminate over the characteristic-zero field `ℚ`.
The variables are its jets, and the derivations act trivially on `ℚ`. -/
theorem main :
    let J := ℕ →₀ ℕ
    let A := MvPolynomial J ℚ
    ∃ D : ℕ → Derivation ℚ A A,
      (∀ i j p, D i (D j p) = D j (D i p)) ∧
      (∀ i α, D i (MvPolynomial.X α) = MvPolynomial.X (α + Finsupp.single i 1)) ∧
      ∃ I : ℕ → Ideal A,
        StrictMono I ∧ (∀ n, (I n).IsPrime) ∧
        (∀ n i p, p ∈ I n → D i p ∈ I n) := by sorry

end OMA.S_mo_250205

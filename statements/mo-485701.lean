import Mathlib
/-! # Equivalent definitions of the simple ℓ-roots of quantum affine algebras
https://mathoverflow.net/questions/485701 -/
namespace OMA.S_mo_485701
noncomputable def Y (r a z : ℂ) : ℂ := r * (1-a*z/r)/(1-a*z*r)
/-- Component j of the Hernandez–Jimbo monomial, with c the entry Cji. -/
noncomputable def hj (diag : Prop) [Decidable diag] (c : ℤ) (r q a z : ℂ) : ℂ :=
  if diag then Y r (a*r) z * Y r (a/r) z else
  if c = -1 then (Y r a z)⁻¹ else
  if c = -2 then (Y r (a*q) z * Y r (a/q) z)⁻¹ else
  if c = -3 then (Y r (a*q^2) z * Y r a z * Y r (a/q^2) z)⁻¹ else 1
/-- Equality on the common regular domain, at the same spectral parameter. -/
theorem main : ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    (C : Matrix I I ℤ) (d : I → ℕ), (∀ i, 0 < d i) → (∀ i, C i i = 2) →
    (∀ i j, i ≠ j → C j i ∈ ({0,-1,-2,-3} : Finset ℤ)) →
    (∀ i j, C j i ≤ -2 → d j = 1) →
    (∀ i j, (d i : ℤ)*C i j = (d j : ℤ)*C j i) →
    ∀ (q a z : ℂ), q ≠ 0 → (∀ n : ℕ, 0 < n → q^n ≠ 1) → a ≠ 0 →
    (∀ k : ℤ, 1-a*z*q^k ≠ 0) → ∀ i j,
    hj (j=i) (C j i) (q^(d j)) q a z =
    let b := (d i : ℤ)*C i j
    q^b * (1-a*z/q^b)/(1-a*z*q^b) := by sorry
end OMA.S_mo_485701

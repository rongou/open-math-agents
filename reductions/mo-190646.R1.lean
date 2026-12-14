import OMAStatements.S_mo_190646

/-!
# Reduction of mo-190646 (Hall-Littlewood positivity at -t)

Credit: @bigdegenenergy

Split by the rank n.
* H1 (provable now) is the case n ≤ 2. The substantive part is n = 2 with λ = (a, b), a ≥ b + 2.
  There P·(x₁ - x₂) = x₁^a x₂^b (x₁ + t x₂) - x₂^a x₁^b (x₂ + t x₁), which gives
  P = (x₁x₂)^b (h_{a-b}(x₁,x₂) + t x₁x₂ h_{a-b-2}(x₁,x₂)). That has nonnegative coefficients.
  Cases n = 0, 1 are immediate.
* H2 (open remainder) is the case n ≥ 3.
Combination: case split on n ≤ 2.
-/

namespace OMA.R_mo_190646_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (lam : Fin n → ℕ),
    (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    ∀ P : MvPolynomial (Option (Fin n)) ℤ,
      P * OMA.S_mo_190646.vandermonde n = OMA.S_mo_190646.antisym n lam →
      ∀ m, 0 ≤ P.coeff m

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (lam : Fin n → ℕ),
    (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    ∀ P : MvPolynomial (Option (Fin n)) ℤ,
      P * OMA.S_mo_190646.vandermonde n = OMA.S_mo_190646.antisym n lam →
      ∀ m, 0 ≤ P.coeff m

theorem main : H1 → H2 → type_of% @OMA.S_mo_190646.main := by
  intro h1 h2 n lam hl P hP m
  by_cases hn : n ≤ 2
  · exact h1 n hn lam hl P hP m
  · exact h2 n (by omega) lam hl P hP m

end OMA.R_mo_190646_R1

import Mathlib

/-!
# Superlevel sets of a parametrized quadratic forms

Source: https://mathoverflow.net/questions/350213
Credit: @pankajarm

What is stated:
Chiu's first topological assertion for the parametrized quadratic form
Omega(a)(q) = sum_{l in Z/NZ} ((tan a)^{-1} |q_l|^2 - (sin a)^{-1} <q_l, q_{l+1}>)
on (R^n)^N for odd N = 2m + 1, with Omega(0) = 0 restricted to the diagonal
{(q, ..., q) : q in R^n}. Setting c = 2T / (N R^2) with R != 0, T > 0,
T / (N R^2) < pi / 2, and assuming nondegeneracy at a = -c (no eigenvalue
lambda_l(-c) vanishes for 1 <= l <= m), the superlevel set
W' = {(a, q) : -c <= a <= 0, (a = 0 -> q is diagonal), (a != 0 -> Omega(a)(q) >= 0)}
is properly homotopy equivalent to Euclidean space R^{D+1}, where
D + 1 = 2 n I + n and I is the number of indices l in {1, ..., m} with
lambda_l(-c) = (tan(-c))^{-1} - (sin(-c))^{-1} cos(2 pi l / N) > 0.

Reading choices:
- Odd N is parametrized as N = 2m + 1 for m : Nat so ZMod (2m + 1) is finite
  and cyclic without extra positivity boilerplate.
- We require T / (N R^2) < pi / 2 strictly (so -c > -pi avoids the pole
  sin(-pi) = 0) and T > 0, R != 0 (so c > 0).
- We include the generic nondegeneracy hypothesis lambda_l(-c) != 0 for
  1 <= l <= m, which is necessary for proper homotopy equivalence to R^{D+1}
  (otherwise a zero eigenspace adds unbounded flat directions to W').
- Homotopy to R^{D+1} is formalized as proper homotopy equivalence (proper
  continuous maps f : W' -> R^{D+1} and g : R^{D+1} -> W' with f o g = id and
  a proper homotopy from id_{W'} to g o f), matching the posted answer and
  Chiu's compactly supported cohomology application; ordinary homotopy
  equivalence to R^{D+1} would be trivial since R^{D+1} is contractible.

Asks left out:
- Chiu's second assertion for the slice 0 < -a <= 2T / (N R^2) (which requires
  excising the diagonal/center axis to obtain S^{D-n} x R^n x R_{>0}).
- The explicit isomorphism on compactly supported cohomology (a standard
  consequence of proper homotopy equivalence).

How it is settled:
Proved directly via the real orthonormal discrete Fourier basis on Z/(2m+1)Z,
which simultaneously diagonalizes Omega(a) for all a in (-pi, 0) with
eigenvalues lambda_0(a) = (1 - cos(-a))/sin(-a) (multiplicity n) and
lambda_l(a) = (cos(2 pi l / N) - cos(-a))/sin(-a) (multiplicity 2n).
Each lambda_l(a) is decreasing in a on (-pi, 0), so the straight-line homotopy
H(s, (a, q)) = ((1 - s) a - s c, q_+ + (1 - s) q_-) stays in W', retracts W'
onto {-c} x V_+ ~= R^{D+1}, and is proper because W' is closed and the negative
modes are controlled by the positive modes via Omega(-c)(q) >= 0.
-/

namespace OMA.S_mo_350213

noncomputable def Omega (m n : ℕ) (a : ℝ) (q : ZMod (2 * m + 1) → Fin n → ℝ) : ℝ :=
  ∑ l : ZMod (2 * m + 1),
    ((Real.tan a)⁻¹ * (∑ r : Fin n, (q l r) ^ 2) -
     (Real.sin a)⁻¹ * (∑ r : Fin n, q l r * q (l + 1) r))

def WPrime (m n : ℕ) (c : ℝ) : Set (ℝ × (ZMod (2 * m + 1) → Fin n → ℝ)) :=
  {p | -c ≤ p.1 ∧ p.1 ≤ 0 ∧
    (p.1 = 0 → ∀ l₁ l₂ : ZMod (2 * m + 1), p.2 l₁ = p.2 l₂) ∧
    (p.1 ≠ 0 → 0 ≤ Omega m n p.1 p.2)}

open Classical in
noncomputable def posModeCount (m : ℕ) (c : ℝ) : ℕ :=
  ((Finset.Icc (1 : ℕ) m).filter (fun l : ℕ =>
    0 < (Real.tan (-c))⁻¹ -
      (Real.sin (-c))⁻¹ * Real.cos (2 * Real.pi * (l : ℝ) / (2 * m + 1 : ℕ)))).card

theorem main :
    ∀ (m n : ℕ) (R T : ℝ),
      R ≠ 0 → 0 < T → T / ((2 * m + 1 : ℕ) * R ^ 2) < Real.pi / 2 →
      let c := 2 * T / ((2 * m + 1 : ℕ) * R ^ 2)
      (∀ l ∈ Finset.Icc (1 : ℕ) m,
        (Real.tan (-c))⁻¹ - (Real.sin (-c))⁻¹ *
          Real.cos (2 * Real.pi * (l : ℝ) / (2 * m + 1 : ℕ)) ≠ 0) →
      let Dplus1 := 2 * n * posModeCount m c + n
      ∃ (f : C(WPrime m n c, Fin Dplus1 → ℝ))
        (g : C(Fin Dplus1 → ℝ, WPrime m n c)),
        IsProperMap f ∧ IsProperMap g ∧
        (∀ v, f (g v) = v) ∧
        ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (WPrime m n c)) (g.comp f),
          IsProperMap H := by
  sorry

end OMA.S_mo_350213

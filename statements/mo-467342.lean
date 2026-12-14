import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Surface Terms in the Calculus of Variations on Jet Bundles

This file formalizes the variational bicomplex algebra behind the first variation formula
`\delta L = E(L) - d_H \Theta` and the structure/ambiguity of surface terms `\Theta` on jet
bundles `J^\infty(\pi)`:

1. **Abstract first variation formula (arbitrary order `r : N`)**:
   Over any differential commutative ring `(A, D)` (modeling functions on `J^\infty(\pi)` with
   total horizontal derivative `D`), any contact 1-form `\omega = \sum_{k=0}^r \omega_k \theta_k`
   of order `<= r` decomposes into the Euler-Lagrange source form `E_r(\omega) \theta_0` plus
   the horizontal differential `d_H(\Theta_r(\omega))`, where the canonical boundary current
   `\Theta_r(\omega)` is strictly `\pi^\infty_{r-1}`-horizontal (`(\Theta_r(\omega))_j = 0` for
   all `j >= r`).
2. **Semi-concrete first variation formula (contraction with vertical contact vector fields)**:
   For any evolutionary vector field `X_Q` with characteristic `Q in A` (`X_Q(\theta_k) = D^k Q`),
   contracting `\omega` with `X_Q` yields
   `\langle X_Q, \omega \rangle_r = E_r(\omega) * Q + D(\langle X_Q, \Theta_r(\omega) \rangle_{r-1})`.
3. **Exactness of the variational sequence (`E o d_H = 0`)**:
   Every horizontal differential `d_H \eta` of a contact 1-form `\eta` of order `<= r` has
   vanishing Euler-Lagrange form `E_{r+1}(d_H \eta) = 0`.
4. **Uniqueness of `E` and 1D uniqueness of `\Theta`**:
   Over a 1-dimensional base (`m = 1`), if `E_1 \theta_0 + d_H \Theta_1 = E_2 \theta_0 + d_H \Theta_2`
   with `\Theta_1, \Theta_2` finitely supported, then `E_1 = E_2` and `\Theta_1 = \Theta_2`.
5. **Non-uniqueness of surface terms `\Theta` for `m >= 2` (superpotential ambiguity)**:
   For two commuting horizontal derivations `D_1, D_2`, shifting a current `(\Theta^{(1)}, \Theta^{(2)})`
   by `(d_{H,2} \Lambda, -d_{H,1} \Lambda)` for any contact 1-form `\Lambda` leaves the horizontal
   divergence `d_{H,1} \Theta^{(1)} + d_{H,2} \Theta^{(2)}` invariant, and an explicit bivariate
   polynomial witness shows this shift is genuinely nonzero.
-/

namespace OMA.S_mo_467342

/-- A differential commutative ring `(A, D)` (algebra of functions on `J^\infty(\pi)` with
horizontal total derivative `D`). -/
structure DiffRing where
  carrier : Type
  commRing : CommRing carrier
  D : carrier → carrier
  D_add : ∀ a b, D (a + b) = D a + D b
  D_mul : ∀ a b, D (a * b) = D a * b + a * D b

instance (R : DiffRing) : CommRing R.carrier := R.commRing

/-- Iterated horizontal derivative `D^k : A -> A`. -/
def iterD (R : DiffRing) : ℕ → R.carrier → R.carrier
  | 0, a => a
  | k + 1, a => R.D (iterD R k a)

/-- A contact 1-form `\omega = \sum_{k} \omega_k \theta_k` has order `<= r` if `\omega_k = 0`
for all `k > r`. -/
def HasOrderLe (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) : Prop :=
  ∀ k : ℕ, r < k → ω k = 0

/-- Source 1-form `e \theta_0` concentrated in contact order `0`. -/
def sourceForm (R : DiffRing) (e : R.carrier) : ℕ → R.carrier
  | 0 => e
  | _ + 1 => 0

/-- Horizontal differential `d_H` on contact 1-forms, defined by `d_H(f \theta_k) = (D f) \theta_k + f \theta_{k+1}`. -/
def horizDiff (R : DiffRing) (η : ℕ → R.carrier) : ℕ → R.carrier
  | 0 => R.D (η 0)
  | k + 1 => R.D (η (k + 1)) + η k

/-- Euler-Lagrange operator `E_r(\omega) = \sum_{k=0}^r (-1)^k D^k(\omega_k)`. -/
def eulerLagrange (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) : R.carrier :=
  ∑ k ∈ Finset.range (r + 1), (-1 : R.carrier) ^ k * iterD R k (ω k)

/-- Canonical `\pi^\infty_{r-1}`-horizontal boundary current `\Theta_r(\omega)` of order `< r`:
`(\Theta_r(\omega))_j = \sum_{m=0}^{r - 1 - j} (-1)^m D^m(\omega_{j + 1 + m})` for `j < r`,
and `0` for `j >= r`. -/
def boundaryCurrent (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) : R.carrier :=
  if j < r then
    ∑ m ∈ Finset.range (r - j), (-1 : R.carrier) ^ m * iterD R m (ω (j + 1 + m))
  else
    0

/-- Contraction `\langle X_Q, \omega \rangle_r = \sum_{k=0}^r \omega_k * D^k Q` of a contact
1-form with the vertical contact (evolutionary) vector field `X_Q`. -/
def contractEvol (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier) : R.carrier :=
  ∑ k ∈ Finset.range (r + 1), ω k * iterD R k Q

/-- A commutative ring equipped with two commuting horizontal derivations `D_1, D_2` (modeling
a 2-dimensional base manifold `M`, `m = 2`). -/
structure DiffRing2 where
  carrier : Type
  commRing : CommRing carrier
  D₁ : carrier → carrier
  D₂ : carrier → carrier
  D₁_add : ∀ a b, D₁ (a + b) = D₁ a + D₁ b
  D₁_mul : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b
  D₂_add : ∀ a b, D₂ (a + b) = D₂ a + D₂ b
  D₂_mul : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b
  D_comm : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)

instance (R : DiffRing2) : CommRing R.carrier := R.commRing

/-- First horizontal differential `d_{H,1}` on contact 1-forms over a 2D base. -/
def horizDiff1 (R : DiffRing2) (η : ℕ → R.carrier) : ℕ → R.carrier
  | 0 => R.D₁ (η 0)
  | k + 1 => R.D₁ (η (k + 1)) + η k

/-- Second horizontal differential `d_{H,2}` on contact 1-forms over a 2D base. -/
def horizDiff2 (R : DiffRing2) (η : ℕ → R.carrier) : ℕ → R.carrier
  | 0 => R.D₂ (η 0)
  | k + 1 => R.D₂ (η (k + 1)) + η k

/-- Main theorem establishing the abstract and semi-concrete first variation formulas,
exactness `E o d_H = 0`, uniqueness of `(E, \Theta)` in base dimension `m = 1`, and
superpotential non-uniqueness of `\Theta` in base dimension `m >= 2` with a concrete witness. -/
theorem main :
    (∀ (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier),
      HasOrderLe R r ω →
      (∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0) ∧
      (∀ j : ℕ, ω j = sourceForm R (eulerLagrange R r ω) j +
        horizDiff R (boundaryCurrent R r ω) j)) ∧
    (∀ (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier),
      HasOrderLe R r ω →
      contractEvol R r Q ω =
        eulerLagrange R r ω * Q + R.D (contractEvol R r Q (boundaryCurrent R r ω))) ∧
    (∀ (R : DiffRing) (r : ℕ) (η : ℕ → R.carrier),
      HasOrderLe R r η →
      eulerLagrange R (r + 1) (horizDiff R η) = 0) ∧
    (∀ (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier),
      HasOrderLe R r Θ₁ → HasOrderLe R r Θ₂ →
      (∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j =
        sourceForm R e₂ j + horizDiff R Θ₂ j) →
      e₁ = e₂ ∧ Θ₁ = Θ₂) ∧
    (∀ (R : DiffRing2) (Θ₁ Θ₂ Λ : ℕ → R.carrier) (j : ℕ),
      horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j +
        horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
      horizDiff1 R Θ₁ j + horizDiff2 R Θ₂ j) ∧
    (∃ (R : DiffRing2) (Λ : ℕ → R.carrier),
      (∃ j : ℕ, horizDiff2 R Λ j ≠ 0) ∧
      (∀ j : ℕ, horizDiff1 R (horizDiff2 R Λ) j - horizDiff2 R (horizDiff1 R Λ) j = 0)) := by
  sorry

end OMA.S_mo_467342

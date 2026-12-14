import Mathlib

/-!
# A finite criterion for a parabolic Kazhdan–Lusztig polynomial to be a monic power

Source: https://mathoverflow.net/questions/339939

The criterion applies to the type-q polynomials for arbitrary Coxeter systems
and subsets of the simple generators. For a comparable pair, use the parabolic
Bruhat interval, the Coxeter lengths and the type-q parabolic R-polynomials.
The latter are specified by the right-descent rules in Brenti, Theorem 2.2,
with the type-q last branch equal to minus the smaller R-polynomial.
The defining identities for the P-polynomials are those of Theorem 2.3.
Reference: https://msp.org/pjm/2002/207-2/pjm-v207-n2-p01-s.pdf

The integers in the test are signed sums over increasing Bruhat chains. At a
strict step from u to z, a choice of a+b=i contributes minus the coefficient
of degree a in R_{u,z}, and the remaining chain starts at z in degree b.
A chain is cut off whenever its degree at a nondiagonal vertex reaches half
the distance to the top. At the top, only degree zero contributes. The length
difference bounds the chain length. Compute a score at the bottom by charging
one for a chain sum equal to one, two for any other nonzero chain sum, and
zero for a vanishing chain sum. The required condition is that the score is one.
The diagonal is always a monic power and an incomparable pair never is.
-/

namespace OMA.S_mo_339939

open Polynomial
open scoped BigOperators

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (C : CoxeterSystem M W)

abbrev ZPoly := Polynomial ℤ

/-- Strong Bruhat order, in the all-reduced-expressions form of the subword criterion. -/
def BruhatLE (u v : W) : Prop :=
  ∀ l : List S, C.IsReduced l → C.wordProd l = v →
    ∃ k : List S, k.Sublist l ∧ C.IsReduced k ∧ C.wordProd k = u

/-- Minimal representatives of the cosets of the form W_I w. -/
def Parabolic (I : Set S) (w : W) : Prop :=
  ∀ s ∈ I, C.length w < C.length (C.simple s * w)

/-- The strict upper portion of the parabolic interval with endpoints u and w. -/
noncomputable def upper (I : Set S) (u w : W) : Finset W := by
  classical
  let l := Classical.choose (C.exists_isReduced w)
  exact (l.sublists.toFinset.image C.wordProd).filter
    (fun z => Parabolic C I z ∧ BruhatLE C u z ∧ u ≠ z ∧ BruhatLE C z w)

open Classical in
/-- Deodhar's type-q R-polynomial data, using right descents on the chosen representatives. -/
structure IsRFamily (I : Set S) (R : W → W → ZPoly) : Prop where
  offOrder : ∀ u v, Parabolic C I u → Parabolic C I v → ¬ BruhatLE C u v → R u v = 0
  diagonal : ∀ u, Parabolic C I u → R u u = 1
  descent : ∀ u v, Parabolic C I u → Parabolic C I v → BruhatLE C u v → u ≠ v →
    ∀ s, C.length (v * C.simple s) < C.length v →
      R u v =
        if C.length (u * C.simple s) < C.length u then
          R (u * C.simple s) (v * C.simple s)
        else if Parabolic C I (u * C.simple s) then
          (X - 1) * R u (v * C.simple s) + X * R (u * C.simple s) (v * C.simple s)
        else
          -R u (v * C.simple s)

/-- The defining identities for the column with upper endpoint w. The inversion
identity is stated coefficientwise, with its diagonal summand written separately. -/
structure IsKLColumn (I : Set S) (R : W → W → ZPoly) (w : W) (P : W → ZPoly) : Prop where
  offOrder : ∀ u, Parabolic C I u → ¬ BruhatLE C u w → P u = 0
  diagonal : P w = 1
  degreeBound : ∀ u, Parabolic C I u → BruhatLE C u w → u ≠ w →
    ∀ i, ¬ 2 * i < C.length w - C.length u → (P u).coeff i = 0
  inversion : ∀ u, Parabolic C I u → BruhatLE C u w → u ≠ w →
    ∀ i, (if i ≤ C.length w - C.length u then
        (P u).coeff (C.length w - C.length u - i) else 0) =
      (P u).coeff i + (∑ z ∈ upper C I u w, R u z * P z).coeff i

/-- Signed chain sum with a bound on the number of strict steps. -/
noncomputable def chainSum (I : Set S) (R : W → W → ZPoly) (w : W) :
    ℕ → W → ℕ → ℤ
  | 0, u, i => by classical exact if u = w ∧ i = 0 then 1 else 0
  | n + 1, u, i => by
      classical
      exact if u = w then (if i = 0 then 1 else 0)
      else if 2 * i < C.length w - C.length u then
        -∑ z ∈ upper C I u w, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
          (R u z).coeff ab.1 * chainSum I R w n z ab.2
      else 0

/-- The contribution of one signed chain sum to the score. -/
def charge (a : ℤ) : ℕ :=
  if a = 0 then 0 else if a = 1 then 1 else 2

/-- The criterion uses only the length, interval and R-polynomial data. -/
noncomputable def monicPowerTest (I : Set S) (R : W → W → ZPoly) (u w : W) : Prop := by
  classical
  let d := C.length w - C.length u
  exact u = w ∨ (BruhatLE C u w ∧
    (∑ i ∈ Finset.range ((d + 1) / 2), charge (chainSum C I R w d u i)) = 1)

/-- The finite R-polynomial test is necessary and sufficient for all parabolic pairs. -/
theorem main : ∀ (I : Set S) (R : {R : W → W → ZPoly // IsRFamily C I R})
    (u w : W) (P : W → ZPoly),
    Parabolic C I u → Parabolic C I w → IsKLColumn C I R.val w P →
      ((∃ r : ℕ, P u = X ^ r) ↔ monicPowerTest C I R.val u w) := by
  sorry

end OMA.S_mo_339939

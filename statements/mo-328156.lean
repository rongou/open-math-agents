import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Div

/-!
# Regularity of the Modular Curves Y(N), Y_1(N) (MO 328156 / Katz-Mazur Ch. 5)

In Chapter 5 of Katz-Mazur (*Arithmetic Moduli of Elliptic Curves*), regularity and finite
flatness of the moduli problems `[Gamma(N)]`, `[Gamma_1(N)]`, and `[bal. Gamma_1(N)]` over
`(Ell)` rest on comparing regularity of 2-dimensional local rings over `W(k)[[t]]` against
relative smoothness (etaleness), finite flatness of monic extensions, etaleness after
inverting `p`, and Zariski openness of the regular locus (Stacks Tag 07R2).

We formalize:
1. **1-Jet Regularity vs. Etaleness over a 2D Regular Local Base**: In the 1-jet ring
   `R / n^2 = k + k*p + k*t + k*x`, relative etaleness (`cx != 0`) implies regularity
   (`cp != 0 or ct != 0 or cx != 0`), while the converse fails over `Z` for Eisenstein
   (`x^n - p`) and branched (`x^n - t`) models.
2. **Finite Free / Flatness of Monic Extensions**: For any commutative ring `A` and any monic
   polynomial `f != 1` in `A[X]`, every `g : A[X]` has a unique Euclidean decomposition
   `g = r + f * q` with `r = 0` or `r.natDegree < f.natDegree`, realizing `A[X]/(f)` as a
   free (hence finite flat) `A`-module of rank `f.natDegree`.
3. **Etaleness after Inverting `p` (Katz-Mazur Reg. 2)**: For `f(X) = X^n - p` (`n >= 1`),
   whenever `n` and `p` are units in `R` (in particular for `n = p` over any `Z[1/p]`-algebra),
   the explicit Bezout identity `U * f' + V * f = 1` holds in `R[X]`, showing `f'` is a unit
   in `R[X]/(f)` so the extension is standard finite etale away from `p`.
4. **Jacobian Regular Locus vs. Etale Locus**: For `F_n(t, x) = x^n - t` (`n >= 2`) over any
   field `K`, the Jacobian regular locus `D(dF/dt) union D(dF/dx)` is the entire affine plane,
   whereas the etale locus `D(dF/dx)` omits `x = 0` (and is empty when `char K | n`).
-/

namespace OMA.S_mo_328156

/-- The 1-jet ring `R / (p, t, x)^2` of a 3-dimensional regular local ring `W(k)[[t]][x]`. -/
structure Jet1_3 (K : Type*) where
  c0 : K
  cp : K
  ct : K
  cx : K

/-- Relative etaleness (smoothness) of `A -> A[x]/(f)` at `(p, t, x)`: `f in n` and `df/dx != 0`. -/
def jet1IsEtale {K : Type*} [CommRing K] (f : Jet1_3 K) : Prop :=
  f.c0 = 0 ∧ f.cx ≠ 0

/-- Regularity of the 2D local ring `A[x]/(f)` at `(p, t, x)`: `f in n \ n^2`. -/
def jet1IsRegular {K : Type*} [CommRing K] (f : Jet1_3 K) : Prop :=
  f.c0 = 0 ∧ (f.cp ≠ 0 ∨ f.ct ≠ 0 ∨ f.cx ≠ 0)

/-- The 1-jet at `(p, t, x)` of an Eisenstein/Drinfeld equation `x^n - p` (`n >= 2`). -/
def eisensteinJet {K : Type*} [CommRing K] : Jet1_3 K :=
  ⟨0, -1, 0, 0⟩

/-- The 1-jet at `(p, t, x)` of a branched equation `x^n - t` (`n >= 2`). -/
def branchJet {K : Type*} [CommRing K] : Jet1_3 K :=
  ⟨0, 0, -1, 0⟩

/-- The Eisenstein polynomial `X^n - C p` in `R[X]`. -/
noncomputable def eisensteinPoly {R : Type*} [CommRing R] (n : ℕ) (p : R) : Polynomial R :=
  Polynomial.X ^ n - Polynomial.C p

/-- Formal derivative `C n * X^(n - 1)` of `X^n - C p` in `R[X]`. -/
noncomputable def eisensteinDerivPoly {R : Type*} [CommRing R] (n : ℕ) : Polynomial R :=
  Polynomial.C (n : R) * Polynomial.X ^ (n - 1)

/-- Jacobian partial derivatives `(dF/dt, dF/dx) = (-1, n * x^(n - 1))` of `F_n(t, x) = x^n - t`. -/
def branchJacobian {K : Type*} [CommRing K] (n : ℕ) (x : K) : K × K :=
  (-1, (n : K) * x ^ (n - 1))

theorem main :
    -- 1. Etaleness implies regularity, but regularity does NOT imply etaleness over Z.
    ((∀ {K : Type*} [CommRing K] (f : Jet1_3 K), jet1IsEtale f → jet1IsRegular f) ∧
     (∀ {K : Type*} [CommRing K] [Nontrivial K],
        jet1IsRegular (eisensteinJet : Jet1_3 K) ∧ ¬ jet1IsEtale (eisensteinJet : Jet1_3 K) ∧
        jet1IsRegular (branchJet : Jet1_3 K) ∧ ¬ jet1IsEtale (branchJet : Jet1_3 K))) ∧
    -- 2. Finite freeness (flatness) of monic polynomial quotients A[X]/(f): unique Euclidean
    --    remainder representation with degree < deg(f).
    (∀ {A : Type*} [CommRing A] [Nontrivial A] (f : Polynomial A),
      f.Monic → f ≠ 1 → ∀ g : Polynomial A,
        ∃! rq : Polynomial A × Polynomial A,
          g = rq.1 + f * rq.2 ∧ rq.1.degree < f.degree) ∧
    -- 3. Katz-Mazur Reg. 2: X^n - p is standard finite etale whenever n and p are units
    --    (explicit Bezout identity U * f' + V * f = 1 in R[X]).
    (∀ {R : Type*} [CommRing R] (n : ℕ), 1 ≤ n →
      ∀ (p nInv pInv : R), nInv * (n : R) = 1 → pInv * p = 1 →
        ∃ U V : Polynomial R,
          U * eisensteinDerivPoly n + V * eisensteinPoly n p = 1) ∧
    -- 4. Jacobian regular locus vs. etale locus for F_n(t, x) = x^n - t (n >= 2).
    (∀ {K : Type*} [Field K] (n : ℕ), 2 ≤ n →
      (∀ x : K, (branchJacobian n x).1 ≠ 0 ∨ (branchJacobian n x).2 ≠ 0) ∧
      (branchJacobian n (0 : K)).2 = 0 ∧
      ((n : K) = 0 → ∀ x : K, (branchJacobian n x).2 = 0)) := by
  sorry

end OMA.S_mo_328156

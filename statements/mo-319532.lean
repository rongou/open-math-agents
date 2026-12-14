import Mathlib.Algebra.Group.Defs

/-!
# Existence and Classification of Prequantization Spaces (MathOverflow 319532)

Formalization of the Weil-Kostant-Souriau existence and classification theory
for prequantization principal `S^1`-bundles `(V, alpha) -> (M, omega)` (and
equivalently Hermitian line bundles with unitary connection `(L, h, nabla)`)
over a closed symplectic manifold `(M, omega)` (MathOverflow 319532):

1. **Integrality / Existence Criterion**: A closed 2-form `omega` admits a
   prequantization `x in Hhat^2(M, Z)` (`curv x = omega`) if and only if its
   de Rham class `[omega] = deRham omega` lies in the image of the natural map
   `realMap : H^2(M, Z) -> H^2(M, R)`.
2. **Non-Injectivity of `H^2(M, Z) -> H^2(M, R)` and Torsion Ambiguity**:
   `realMap` is injective if and only if the Bockstein map
   `H^1(M, S^1) -> H^2(M, Z)` vanishes identically (i.e. `H^2(M, Z)` is
   torsion-free). In general, the integral Chern classes `c1(x)` realizing a
   prequantizable form `omega` form a coset of `ker(realMap) = im(bockstein)`.
3. **Kostant Classification Torsor and Fixed-Bundle Gauge Torus**:
   For any prequantization `x_0` of `omega`:
   - `f |-> x_0 + inclFlat f` gives a bijection between flat `S^1`-bundles
     `H^1(M, S^1)` and all isomorphism classes of prequantizations of `omega`;
   - `t |-> x_0 + inclFlat (inclTorus t)` gives a bijection between the gauge
     torus `H^1(M, R) / H^1(M, Z)` and all prequantizations of `omega` having
     the same underlying bundle (`c1(x) = c1(x_0)`).
4. **Explicit Concrete Witness with 2-Torsion and Non-Integral Form**:
   Concrete `PrequantDiagram` realizing `H^2(M, Z) = Z x Z/2Z` and
   `H^1(M, S^1) = Z/2Z` where `realMap` is NOT injective, an odd form `omega_bad`
   admits NO prequantization, and an even integral form `omega_good` admits two
   distinct prequantizations with distinct integral Chern classes.
-/

namespace OMA.S_mo_319532

/-- An additive group homomorphism `A -> B`. -/
structure AddHom' (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y

/-- The Cheeger-Simons / Weil-Kostant prequantization diagram of a closed
    manifold `M`, relating differential characters `Hhat^2(M, Z)` (isomorphism
    classes of `S^1`-bundles with connection, equivalently Hermitian line
    bundles with unitary connection), closed 2-forms `Omega^2_cl(M)`,
    cohomology `H^2(M, Z) -> H^2(M, R)`, flat `S^1`-bundles `H^1(M, S^1)`,
    and the gauge torus `H^1(M, R) / H^1(M, Z)`. -/
structure PrequantDiagram
    (H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type)
    [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
    [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus] where
  realMap : AddHom' H2Z H2R
  deRham : AddHom' Ω2cl H2R
  curv : AddHom' Hhat2 Ω2cl
  c1 : AddHom' Hhat2 H2Z
  inclFlat : AddHom' Flat Hhat2
  bockstein : AddHom' Flat H2Z
  inclTorus : AddHom' GaugeTorus Flat
  /-- Chern-Weil compatibility: `[curv(x)]_dR = realMap(c_1(x))`. -/
  chern_weil : ∀ x : Hhat2, deRham.toFun (curv.toFun x) = realMap.toFun (c1.toFun x)
  /-- Weil-Kostant existence: every integral lift `c` of `[omega]` is realized
      by a prequantization `x` with `curv x = omega` and `c1 x = c`. -/
  weil_kostant : ∀ (ω : Ω2cl) (c : H2Z),
    deRham.toFun ω = realMap.toFun c →
    ∃ x : Hhat2, curv.toFun x = ω ∧ c1.toFun x = c
  /-- Compatibility `c_1 ∘ inclFlat = bockstein`. -/
  c1_inclFlat : ∀ f : Flat, c1.toFun (inclFlat.toFun f) = bockstein.toFun f
  /-- Exactness of `0 -> Flat -> Hhat^2 -> Omega^2_cl`: `inclFlat` is injective
      with image equal to `ker(curv)`. -/
  inclFlat_inj : ∀ f₁ f₂ : Flat, inclFlat.toFun f₁ = inclFlat.toFun f₂ → f₁ = f₂
  exact_flat_curv : ∀ x : Hhat2, curv.toFun x = 0 ↔ ∃ f : Flat, inclFlat.toFun f = x
  /-- Exactness of `0 -> GaugeTorus -> Flat -> ker(realMap) -> 0`. -/
  inclTorus_inj : ∀ t₁ t₂ : GaugeTorus, inclTorus.toFun t₁ = inclTorus.toFun t₂ → t₁ = t₂
  exact_torus_bock : ∀ f : Flat, bockstein.toFun f = 0 ↔ ∃ t : GaugeTorus, inclTorus.toFun t = f
  exact_bock_real : ∀ c : H2Z, realMap.toFun c = 0 ↔ ∃ f : Flat, bockstein.toFun f = c

/-- Main theorem (MathOverflow 319532):
    1. Exact Weil-Kostant integrality criterion for existence of a prequantization.
    2. Injectivity of `H^2(M, Z) -> H^2(M, R)` iff the Bockstein vanishes, plus
       exact characterization of the integral Chern-class fiber of `omega`.
    3. Kostant classification: prequantizations of `omega` form a torsor over
       `H^1(M, S^1)`, and those with fixed Chern class form a torsor over
       `H^1(M, R) / H^1(M, Z)`.
    4. Concrete 2-torsion witness exhibiting non-injective `realMap`, a
       non-prequantizable form, and two distinct prequantizations of the same
       integral form with distinct Chern classes. -/
theorem main :
    -- Part 1: Weil-Kostant existence / integrality criterion
    (∀ {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
      [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
      [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
      (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus) (ω : Ω2cl),
      (∃ x : Hhat2, D.curv.toFun x = ω) ↔
      (∃ c : H2Z, D.realMap.toFun c = D.deRham.toFun ω)) ∧
    -- Part 2: Non-injectivity of H^2(M, Z) -> H^2(M, R) and Chern-class fiber
    (∀ {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
      [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
      [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
      (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus),
      ((∀ c₁ c₂ : H2Z, D.realMap.toFun c₁ = D.realMap.toFun c₂ → c₁ = c₂) ↔
        (∀ f : Flat, D.bockstein.toFun f = 0)) ∧
      (∀ (x₀ : Hhat2) (c : H2Z),
        (∃ x : Hhat2, D.curv.toFun x = D.curv.toFun x₀ ∧ D.c1.toFun x = c) ↔
        D.realMap.toFun c = D.deRham.toFun (D.curv.toFun x₀))) ∧
    -- Part 3: Kostant classification torsor over Flat and fixed-bundle torsor over GaugeTorus
    (∀ {H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type}
      [AddCommGroup H2Z] [AddCommGroup H2R] [AddCommGroup Ω2cl]
      [AddCommGroup Hhat2] [AddCommGroup Flat] [AddCommGroup GaugeTorus]
      (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus) (x₀ : Hhat2),
      (∀ f₁ f₂ : Flat,
        x₀ + D.inclFlat.toFun f₁ = x₀ + D.inclFlat.toFun f₂ → f₁ = f₂) ∧
      (∀ x : Hhat2, D.curv.toFun x = D.curv.toFun x₀ ↔
        ∃ f : Flat, x = x₀ + D.inclFlat.toFun f) ∧
      (∀ t₁ t₂ : GaugeTorus,
        x₀ + D.inclFlat.toFun (D.inclTorus.toFun t₁) =
        x₀ + D.inclFlat.toFun (D.inclTorus.toFun t₂) → t₁ = t₂) ∧
      (∀ x : Hhat2,
        (D.curv.toFun x = D.curv.toFun x₀ ∧ D.c1.toFun x = D.c1.toFun x₀) ↔
        ∃ t : GaugeTorus, x = x₀ + D.inclFlat.toFun (D.inclTorus.toFun t))) ∧
    -- Part 4: Concrete witness with 2-torsion in H^2(M, Z) and non-integral form
    (∃ (H2Z H2R Ω2cl Hhat2 Flat GaugeTorus : Type)
      (_ : AddCommGroup H2Z) (_ : AddCommGroup H2R) (_ : AddCommGroup Ω2cl)
      (_ : AddCommGroup Hhat2) (_ : AddCommGroup Flat) (_ : AddCommGroup GaugeTorus)
      (D : PrequantDiagram H2Z H2R Ω2cl Hhat2 Flat GaugeTorus)
      (ω_bad ω_good : Ω2cl) (x₁ x₂ : Hhat2),
      ¬ (∀ c₁ c₂ : H2Z, D.realMap.toFun c₁ = D.realMap.toFun c₂ → c₁ = c₂) ∧
      (¬ ∃ x : Hhat2, D.curv.toFun x = ω_bad) ∧
      D.curv.toFun x₁ = ω_good ∧
      D.curv.toFun x₂ = ω_good ∧
      x₁ ≠ x₂ ∧
      D.c1.toFun x₁ ≠ D.c1.toFun x₂) := by
  sorry

end OMA.S_mo_319532

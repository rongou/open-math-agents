import Mathlib

namespace OMA.S_mo_495466

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

universe u

/-- A line bundle is a sheaf of modules that is trivial on an affine neighborhood of each point. -/
def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ X) (hj : IsOpenImmersion j),
    letI : IsOpenImmersion j := hj
    x ∈ Set.range j ∧ Nonempty (L.restrict j ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

/-- Restrict a global section to an affine open and take its coefficient in the chosen frame. -/
noncomputable def sectionCoefficient {X : Scheme.{u}} (L : X.Modules) (F : Γ(L, ⊤))
    {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (frame : L.restrict j ≅ SheafOfModules.unit (Spec R).ringCatSheaf) : R :=
  (Scheme.ΓSpecIso R).hom (frame.hom.app ⊤ ((L.restrictAppIso j ⊤).inv
    (L.presheaf.map (homOfLE le_top).op F)))

/-- A power series for a regular function in local analytic coordinates on affine rational points. -/
def HasLocalExpansion {K R : Type u} [NontriviallyNormedField K] [CommRing R] [Algebra K R]
    (g : ℕ) (e : R →ₐ[K] K) (f : R) : Prop :=
  ∃ (n : ℕ) (generators : Fin n → R) (coordinates : Fin g → R),
    Algebra.adjoin K (Set.range generators) = ⊤ ∧
    let embed (x : R →ₐ[K] K) (i : Fin n) := x (generators i)
    let coord (x : R →ₐ[K] K) (i : Fin g) := x (coordinates i) - e (coordinates i)
    ∃ (O : Set (Fin n → K)) (V : Set (Fin g → K)),
      IsOpen O ∧ embed e ∈ O ∧ IsOpen V ∧ 0 ∈ V ∧
      Set.BijOn coord (embed ⁻¹' O) V ∧
      ∃ (chartInv : (Fin g → K) → (Fin n → K)) (value : (Fin g → K) → K)
        (series : FormalMultilinearSeries K (Fin g → K) K),
        AnalyticAt K chartInv 0 ∧ HasFPowerSeriesAt value series 0 ∧
        ∀ x : R →ₐ[K] K, embed x ∈ O →
          chartInv (coord x) = embed x ∧ value (coord x) = x f

/--
Source: https://mathoverflow.net/questions/495466
Asker: NumDio
Credit: @evnsnclr

Every algebraic global section of a line bundle on an abelian variety over a
non-archimedean local field has a convergent power series expansion near the identity.

The first sentence ranges over non-archimedean local fields, with the p-adic
numbers as an example. We use locally compact, nontrivially normed ultrametric fields,
including those of positive characteristic. An abelian variety of dimension `g`
is a proper, geometrically connected commutative group scheme smooth of relative
dimension `g`. The line bundle and its global section in the first paragraph
are a locally free sheaf of rank one and an element of its sections over the top open.

In the question about expansion near the identity, the identity is the group unit
as a rational point. We choose a frame on an affine open through that point and expand
the coefficient of the section in that frame. Evaluation on algebra generators gives
the local field topology on the affine rational points. The chart uses regular functions
centered at the identity, with an analytic inverse in the affine embedding. The series
is expressed as a convergent sum of homogeneous terms using Mathlib multilinear series.

Numerical control over `ℚ₃` used the elliptic curve `Y²Z = X³ - XZ²` at
`[0 : 1 : 0]`. With `t = X/Y` and `z = Z/Y`, we compared the truncated
formal solution of `z = t³ - tz²` with successive lifts modulo `3^k`.
For the section `1` of the trivial bundle in the frame `1 - t`, we compared
the geometric series with the modular inverse of `1 - t`. Both comparisons
passed for `t = 0, 3, -3, 6` and `1 ≤ k ≤ 10`.
-/
theorem main :
    ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
      [LocallyCompactSpace K] (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
      (g : ℕ) [IsProper A.hom] [GeometricallyConnected A.hom] [SmoothOfRelativeDimension g A.hom]
      (L : A.left.Modules) (_ : IsLineBundle L) (F : Γ(L, ⊤)),
    ∃ (R : CommRingCat.{u}) (a : K →+* R),
      letI : Algebra K R := a.toAlgebra
      ∃ (j : Spec R ⟶ A.left) (hj : IsOpenImmersion j),
        letI : IsOpenImmersion j := hj
        j ≫ A.hom = Spec.map (CommRingCat.ofHom a) ∧
        ∃ (e : R →ₐ[K] K) (frame : L.restrict j ≅ SheafOfModules.unit (Spec R).ringCatSheaf),
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j = η[A].left ∧
          HasLocalExpansion g e (sectionCoefficient L F j frame) := by
  sorry

end OMA.S_mo_495466

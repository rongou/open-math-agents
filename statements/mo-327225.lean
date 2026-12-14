import Mathlib

namespace OMA.S_mo_327225

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

/-- On a reduced irreducible scheme, a point has one geometric branch if
the normalization of its local domain has a one-point geometric closed fiber. -/
def GeometricallyUnibranch (Y : Scheme.{u}) : Prop :=
  ∀ y : Y,
    let R := Y.presheaf.stalk y
    let K := AlgebraicClosure (Y.residueField y)
    letI : Algebra R K := ((algebraMap (Y.residueField y) K).comp (Y.residue y).hom).toAlgebra
    ∃! _p : PrimeSpectrum (integralClosure R (FractionRing R) ⊗[R] K), True

/-- Restriction of a regular function to a smaller open. -/
def restrictSection {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    (s : Γ(X, V)) : Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op) s

/-- Transition units of an invertible sheaf, with a trivializing open at each point. -/
structure LineBundle (X : Scheme.{u}) where
  trivializingOpen : X → X.Opens
  mem_trivializingOpen : ∀ x, x ∈ trivializingOpen x
  transition : ∀ i j, Γ(X, trivializingOpen i ⊓ trivializingOpen j)ˣ
  cocycle : ∀ i j k,
    restrictSection (U := (trivializingOpen i ⊓ trivializingOpen j) ⊓ trivializingOpen k)
        inf_le_left (transition i j).val *
      restrictSection (inf_le_inf inf_le_right le_rfl) (transition j k).val =
    restrictSection (inf_le_inf inf_le_left le_rfl) (transition i k).val

/-- Local coefficients for a section of the n-th tensor power over W. -/
structure PowerSection {X : Scheme.{u}} (L : LineBundle X) (W : X.Opens) (n : ℕ) where
  coeff : ∀ i, Γ(X, W ⊓ L.trivializingOpen i)
  compatible : ∀ i j,
    restrictSection (U := W ⊓ (L.trivializingOpen i ⊓ L.trivializingOpen j))
        (inf_le_inf le_rfl inf_le_left) (coeff i) =
      (restrictSection inf_le_right (L.transition i j).val) ^ n *
        restrictSection (inf_le_inf le_rfl inf_le_right) (coeff j)

/-- Relative ampleness via affine nonvanishing opens of sections of positive powers. -/
def RelativelyAmple {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle X) : Prop :=
  ∀ V : Y.Opens, IsAffineOpen V → ∀ x : X, x ∈ f ⁻¹ᵁ V →
    ∃ (n : ℕ) (_ : 0 < n) (s : PowerSection L (f ⁻¹ᵁ V) n) (U : X.Opens),
      IsAffineOpen U ∧ x ∈ U ∧
        (U : Set X) = ⋃ i : X, (X.basicOpen (s.coeff i) : Set X)

/-- Projectivity in the EGA sense on the Noetherian bases of this question. -/
def ProjectiveMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  IsProper f ∧ ∃ L : LineBundle X, RelativelyAmple f L

/--
MathOverflow 327225, asked by user137767.
https://mathoverflow.net/questions/327225

For a proper morphism between irreducible Noetherian schemes, does smoothness
and projectivity of every scheme-theoretic fiber imply projectivity of the
morphism, under the edit requiring the target to be reduced and geometrically
unibranch?

The opening sentence uses Mathlib's irreducibility and Noetherianity of schemes.
The fiber sentence uses the pullback to the spectrum of the residue field at
every point. Projective in that sentence and in the conclusion has the EGA
meaning, expressed by properness and a relatively ample invertible sheaf over
the Noetherian target or residue-field spectrum (Stacks Project, Lemma 29.44.13).
An invertible sheaf is presented by transition units. Relative ampleness is
tested over each affine open of the base (Tags 01VG and 01PR).
For the edit, the target's local rings are domains by reducedness and
irreducibility. Geometric unibranchness is expressed by one prime in the
geometric closed fiber of each local normalization (Tag 06DT).

The definitions were compared with the one-point fiber of the identity over a
field and the normalization of a normal local domain, whose geometric closed
fiber is the spectrum of an algebraically closed field.

The nonprojective small resolution in the Stacks Project, Tag 08J0,
has a normal projective target. Its fibers are points away from the two nodes
and projective lines over the nodes. At a node with equation `tb = zw`, the
incidence equations `tv = wu` and `bu = zv` cut out the small resolution
with homogeneous coordinates `[u:v]`. Setting all four base coordinates
to zero leaves the full projective line. As a numerical check over the fields
of sizes 2, 3, and 5, enumeration gave 3, 4, and 6 points at the node,
respectively, and one point per fiber at every other rational base point.
https://stacks.math.columbia.edu/tag/08J0
-/
theorem main :
    ∀ (X Y : Scheme.{u}) [IrreducibleSpace X] [IrreducibleSpace Y]
      [IsNoetherian X] [IsNoetherian Y] [IsReduced Y],
      GeometricallyUnibranch Y → ∀ (f : X ⟶ Y) [IsProper f],
      (∀ y : Y, Smooth (f.fiberToSpecResidueField y) ∧
        ProjectiveMorphism (f.fiberToSpecResidueField y)) →
      ProjectiveMorphism f := by
  sorry

end OMA.S_mo_327225

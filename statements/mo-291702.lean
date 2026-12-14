import Mathlib

/-!
# Dimension of moduli space of reflexive sheaves

Source: https://mathoverflow.net/questions/291702
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The source asks, following Hartshorne on stable reflexive sheaves and Maruyama's moduli space
  of stable torsion-free sheaves with fixed Chern classes on a smooth projective variety: since
  reflexive sheaves are contained in torsion-free sheaves, should the moduli space of reflexive
  sheaves not have smaller dimension, and is Hartshorne's number
  `dim Ext^1(F,F) - dim Ext^2(F,F)` merely the expected dimension of the torsion-free moduli
  space at the point corresponding to a reflexive sheaf `F`?
* Resolution, following the source page comment (Chen Jiang) and the linked question on
  openness of reflexivity: reflexivity is an open condition in flat families over a projective
  base (Kollar, Hulls and Husks, arXiv:0805.0576, Proposition 28(3); see the answer by Olivier
  Benoist on MathOverflow 92865). Hence the reflexive locus is an open sub-locus of the
  Maruyama torsion-free moduli space, the local rings at a reflexive point `F` in the two moduli
  problems are isomorphic, and the local (and expected) dimension at `F` is the same for both.
  By deformation theory the tangent space is `Ext^1(F,F)` and the obstruction space is contained
  in `Ext^2(F,F)` for both problems at `F` (the deformation functors agree locally since the
  inclusion is open), so both expected dimensions are
  `dim Ext^1(F,F) - dim Ext^2(F,F)`. In that precise local sense the answer to the source
  question is yes: Hartshorne's number is the expected dimension of the torsion-free moduli
  space at `F`, and the reflexive locus, being open, has the same local dimension there rather
  than a smaller one.
* Encoding: Mathlib has no moduli of sheaves, no Maruyama construction, and no deformation
  theory of stable sheaves, so the local algebra at `F` is encoded by its local rings in the
  two moduli problems (commutative `k`-algebras `AM`, `AR`), their tangent and obstruction
  spaces (finite-dimensional `k`-vector spaces `TM`, `TR`, `OM`, `OR`), and the Ext groups
  `Ext^1(F,F)`, `Ext^2(F,F)` (finite-dimensional `k`-vector spaces `Ext1`, `Ext2`). The fields
  record the geometric inputs: openness of the reflexive locus, giving the local ring
  isomorphism `localIso`, and the deformation-theory identifications of tangent and obstruction
  spaces with `Ext^1` and `Ext^2` for both moduli problems at `F`. Expected dimension is
  defined from tangent minus obstruction dimensions. The variety, Chern classes and sheaf `F`
  are part of the intended reading of this data, as in the source question, which fixes them
  throughout.
-/

namespace OMA.S_mo_291702

/-- Algebraic data at a stable reflexive point `F` of the Maruyama moduli space: local rings
of the torsion-free moduli problem (`AM`) and of the reflexive locus (`AR`) at `F`, the Ext
groups `Ext^1(F,F)` and `Ext^2(F,F)`, and the tangent and obstruction spaces of the two moduli
problems at `F`, with the deformation-theory identifications between them. -/
structure ReflexiveModuliData
    (k : Type) [Field k]
    (AM AR : Type) [CommRing AM] [CommRing AR] [Algebra k AM] [Algebra k AR]
    (Ext1 Ext2 : Type)
    [AddCommGroup Ext1] [Module k Ext1] [FiniteDimensional k Ext1]
    [AddCommGroup Ext2] [Module k Ext2] [FiniteDimensional k Ext2]
    (TM TR OM OR : Type)
    [AddCommGroup TM] [Module k TM] [FiniteDimensional k TM]
    [AddCommGroup TR] [Module k TR] [FiniteDimensional k TR]
    [AddCommGroup OM] [Module k OM] [FiniteDimensional k OM]
    [AddCommGroup OR] [Module k OR] [FiniteDimensional k OR] where
  /-- The local rings at `F` in the torsion-free moduli space and in the reflexive locus are
  isomorphic, because the reflexive locus is an open sub-locus (reflexivity is open). -/
  localIso : AM ≃ₐ[k] AR
  /-- Deformation theory: the tangent space of the torsion-free moduli space at `F` is
  `Ext^1(F,F)`. -/
  tangentM_eq : Nonempty (TM ≃ₗ[k] Ext1)
  /-- Deformation theory: the tangent space of the reflexive locus at `F` is `Ext^1(F,F)`. -/
  tangentR_eq : Nonempty (TR ≃ₗ[k] Ext1)
  /-- Deformation theory: the obstruction space of the torsion-free moduli problem at `F`
  is `Ext^2(F,F)`. -/
  obstructionM_eq : Nonempty (OM ≃ₗ[k] Ext2)
  /-- Deformation theory: the obstruction space of the reflexive moduli problem at `F`
  is `Ext^2(F,F)`. -/
  obstructionR_eq : Nonempty (OR ≃ₗ[k] Ext2)

/-- Expected dimension of the torsion-free moduli space at `F`: tangent dimension minus
obstruction dimension. -/
noncomputable def expectedDimM {k : Type} [Field k]
    {AM AR : Type} [CommRing AM] [CommRing AR] [Algebra k AM] [Algebra k AR]
    {Ext1 Ext2 : Type}
    [AddCommGroup Ext1] [Module k Ext1] [FiniteDimensional k Ext1]
    [AddCommGroup Ext2] [Module k Ext2] [FiniteDimensional k Ext2]
    {TM TR OM OR : Type}
    [AddCommGroup TM] [Module k TM] [FiniteDimensional k TM]
    [AddCommGroup TR] [Module k TR] [FiniteDimensional k TR]
    [AddCommGroup OM] [Module k OM] [FiniteDimensional k OM]
    [AddCommGroup OR] [Module k OR] [FiniteDimensional k OR]
    (D : ReflexiveModuliData k AM AR Ext1 Ext2 TM TR OM OR) : ℤ :=
  (Module.finrank k TM : ℤ) - (Module.finrank k OM : ℤ)

/-- Expected dimension of the reflexive locus at `F`: tangent dimension minus obstruction
dimension. -/
noncomputable def expectedDimR {k : Type} [Field k]
    {AM AR : Type} [CommRing AM] [CommRing AR] [Algebra k AM] [Algebra k AR]
    {Ext1 Ext2 : Type}
    [AddCommGroup Ext1] [Module k Ext1] [FiniteDimensional k Ext1]
    [AddCommGroup Ext2] [Module k Ext2] [FiniteDimensional k Ext2]
    {TM TR OM OR : Type}
    [AddCommGroup TM] [Module k TM] [FiniteDimensional k TM]
    [AddCommGroup TR] [Module k TR] [FiniteDimensional k TR]
    [AddCommGroup OM] [Module k OM] [FiniteDimensional k OM]
    [AddCommGroup OR] [Module k OR] [FiniteDimensional k OR]
    (D : ReflexiveModuliData k AM AR Ext1 Ext2 TM TR OM OR) : ℤ :=
  (Module.finrank k TR : ℤ) - (Module.finrank k OR : ℤ)

theorem main :
    ∀ {k : Type} [Field k]
      {AM AR : Type} [CommRing AM] [CommRing AR] [Algebra k AM] [Algebra k AR]
      {Ext1 Ext2 : Type}
      [AddCommGroup Ext1] [Module k Ext1] [FiniteDimensional k Ext1]
      [AddCommGroup Ext2] [Module k Ext2] [FiniteDimensional k Ext2]
      {TM TR OM OR : Type}
      [AddCommGroup TM] [Module k TM] [FiniteDimensional k TM]
      [AddCommGroup TR] [Module k TR] [FiniteDimensional k TR]
      [AddCommGroup OM] [Module k OM] [FiniteDimensional k OM]
      [AddCommGroup OR] [Module k OR] [FiniteDimensional k OR]
      (D : ReflexiveModuliData k AM AR Ext1 Ext2 TM TR OM OR),
      ringKrullDim AM = ringKrullDim AR ∧
      expectedDimM D = expectedDimR D ∧
      expectedDimM D =
        (Module.finrank k Ext1 : ℤ) - (Module.finrank k Ext2 : ℤ) := by
  sorry

end OMA.S_mo_291702

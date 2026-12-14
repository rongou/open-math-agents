import Mathlib

namespace OMA.S_mo_492494

open CategoryTheory Opposite
open scoped TensorProduct MonoidalCategory

universe u

abbrev TopologyOfTests := coherentTopology CompHaus.{u}

abbrev Integers := ULift.{u + 1} ℤ

abbrev AbelianPresheaf := CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} Integers.{u}

abbrev pureTensor {X Y : Type (u + 1)} [AddCommGroup X] [AddCommGroup Y]
    (p : X × Y) : X ⊗[Integers.{u}] Y :=
  p.1 ⊗ₜ[Integers.{u}] p.2

def projectiveTopology (X Y : Type (u + 1))
    [AddCommGroup X] [AddCommGroup Y] [TopologicalSpace X] [TopologicalSpace Y] :
    AddGroupTopology (X ⊗[Integers.{u}] Y) :=
  AddGroupTopology.coinduced (pureTensor (X := X) (Y := Y))

def continuousSections (X : Type (u + 1)) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] : AbelianPresheaf.{u} where
  obj S := ModuleCat.of Integers.{u} C(S.unop, X)
  map f := ModuleCat.ofHom
    { toFun := fun g ↦ g.comp f.unop.hom.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id S := by
    ext g s
    rfl
  map_comp f g := by
    ext h s
    rfl

noncomputable def condensation (X : Type (u + 1)) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] : Sheaf TopologyOfTests.{u} (ModuleCat.{u + 1} Integers.{u}) where
  obj := continuousSections X
  property := by
    exact (Presheaf.isSheaf_iff_isSheaf_comp TopologyOfTests.{u} (continuousSections X)
      (CategoryTheory.forget (ModuleCat.{u + 1} Integers.{u}))).2
      (TopCat.of X).toCondensedSet.property

noncomputable def presheafTensor (F G : AbelianPresheaf.{u}) : AbelianPresheaf.{u} :=
  F ⊗ G

section

variable (X Y : Type (u + 1)) [AddCommGroup X] [AddCommGroup Y]
  [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]

noncomputable def projectiveCondensation :
    Sheaf TopologyOfTests.{u} (ModuleCat.{u + 1} Integers.{u}) :=
  letI := (projectiveTopology X Y).toTopologicalSpace
  letI := (projectiveTopology X Y).toIsTopologicalAddGroup
  condensation (X ⊗[Integers.{u}] Y)

noncomputable def sectionPairing (S : CompHaus.{u}) :
    letI := (projectiveTopology X Y).toTopologicalSpace
    letI := (projectiveTopology X Y).toIsTopologicalAddGroup
    C(S, X) →ₗ[Integers.{u}] C(S, Y) →ₗ[Integers.{u}] C(S, X ⊗[Integers.{u}] Y) := by
  letI := (projectiveTopology X Y).toTopologicalSpace
  letI := (projectiveTopology X Y).toIsTopologicalAddGroup
  refine LinearMap.mk₂ Integers.{u}
    (fun x y ↦ ⟨fun s ↦ x s ⊗ₜ[Integers.{u}] y s,
      (AddGroupTopology.coinduced_continuous pureTensor).comp
        (x.continuous.prodMk y.continuous)⟩) ?_ ?_ ?_ ?_
  · intro x z y
    exact ContinuousMap.ext fun s ↦ TensorProduct.add_tmul (x s) (z s) (y s)
  · intro a x y
    exact ContinuousMap.ext fun s ↦ (TensorProduct.smul_tmul' a (x s) (y s)).symm
  · intro x y z
    exact ContinuousMap.ext fun s ↦ TensorProduct.tmul_add (x s) (y s) (z s)
  · intro a x y
    exact ContinuousMap.ext fun s ↦ TensorProduct.tmul_smul a (x s) (y s)

noncomputable def presheafComparison :
    presheafTensor (continuousSections X) (continuousSections Y) ⟶
      (projectiveCondensation X Y).obj where
  app S := by
    letI := (projectiveTopology X Y).toTopologicalSpace
    letI := (projectiveTopology X Y).toIsTopologicalAddGroup
    exact ModuleCat.ofHom (TensorProduct.lift (sectionPairing X Y S.unop))
  naturality S T f := by
    let := (projectiveTopology X Y).toTopologicalSpace
    let := (projectiveTopology X Y).toIsTopologicalAddGroup
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    apply ContinuousMap.ext
    intro s
    rfl

noncomputable def comparison :
    (presheafToSheaf TopologyOfTests.{u} (ModuleCat.{u + 1} Integers.{u})).obj
      (presheafTensor (continuousSections X) (continuousSections Y)) ⟶
        projectiveCondensation X Y :=
  ((sheafificationAdjunction _ _).homEquiv _ _).symm (presheafComparison X Y)

end

/--
Projective tensor product vs Condensed tensor product, asked by yingdi qin.
https://mathoverflow.net/questions/492494

For compactly generated topological abelian groups X and Y, does the canonical
comparison from the tensor product of their condensations to the condensation of
their uncompleted projective tensor product give an isomorphism?

The first sentence describes the uncompleted projective product by joint
continuity. We use the algebraic tensor product over ℤ with the finest additive
group topology making the pure tensor map from the ordinary product continuous.
The question paragraph expressly allows assuming the ordinary product is
compactly generated. Compact generation is in the sense of spaces tested by
compact Hausdorff spaces. As in the second paragraph, condensation takes
continuous maps out of test spaces and the condensed product sheafifies the
sectionwise tensor product. We use the coherent site of compact Hausdorff spaces
and represent abelian groups by modules over the universe lift of ℤ. The
comparison is induced by pointwise pure tensors.

For finite discrete tests with two or three points, we enumerated sectionwise
tensor matrices for pairs of discrete cyclic groups of orders (2, 2),
(2, 4), and (3, 6). The diagonal entries record the restrictions to points.
They match the pointwise sections of the algebraic tensor with discrete
topology, and the comparison sends every pure tensor to its pointwise product.
-/
theorem main :
    ∀ (X Y : Type (u + 1)) [AddCommGroup X] [AddCommGroup Y]
      [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
      [IsTopologicalAddGroup Y] [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]
      [CompactlyGeneratedSpace (X × Y)], IsIso (comparison X Y) := by
  sorry

end OMA.S_mo_492494

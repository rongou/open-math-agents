import Mathlib

namespace OMA.S_mo_373527

open scoped TensorProduct DirectSum

universe u₁ u₂ v₁ v₂

noncomputable def koszulSign (k : Type*) [Field k] (n : ℤ) : k := by
  classical
  exact if Even n then 1 else -1

structure GradedSpace (k : Type*) [Field k] where
  total : ModuleCat.{v₁} k
  grade : ℤ → Submodule k total
  directSum : DirectSum.IsInternal grade

structure DGCategory (k : Type*) [Field k] where
  Obj : Type u₁
  Hom : Obj → Obj → GradedSpace.{v₁} k
  id : (X : Obj) → (Hom X X).total
  comp : {X Y Z : Obj} → (Hom Y Z).total →ₗ[k] (Hom X Y).total →ₗ[k] (Hom X Z).total
  d : {X Y : Obj} → (Hom X Y).total →ₗ[k] (Hom X Y).total
  id_grade : ∀ X, id X ∈ (Hom X X).grade 0
  comp_grade : ∀ {X Y Z : Obj} {p q : ℤ}
    {g : (Hom Y Z).total} {f : (Hom X Y).total},
    g ∈ (Hom Y Z).grade p → f ∈ (Hom X Y).grade q → comp g f ∈ (Hom X Z).grade (p + q)
  id_comp : ∀ {X Y : Obj} (f : (Hom X Y).total), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : (Hom X Y).total), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : (Hom Y Z).total) (g : (Hom X Y).total) (f : (Hom W X).total),
    comp (comp h g) f = comp h (comp g f)
  d_grade : ∀ {X Y : Obj} {p : ℤ} {f : (Hom X Y).total},
    f ∈ (Hom X Y).grade p → d f ∈ (Hom X Y).grade (p + 1)
  d_squared : ∀ {X Y : Obj} (f : (Hom X Y).total), d (d f) = 0
  d_id : ∀ X, d (id X) = 0
  leibniz : ∀ {X Y Z : Obj} {p : ℤ} {g : (Hom Y Z).total} (f : (Hom X Y).total),
    g ∈ (Hom Y Z).grade p → d (comp g f) = comp (d g) f + koszulSign k p • comp g (d f)

section

variable {k : Type*} [Field k]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

noncomputable def GradedSpace.oddProjection (M : GradedSpace k) : M.total →ₗ[k] M.total := by
  classical
  exact (DirectSum.toModule k ℤ M.total
    (fun n => if Even n then 0 else (M.grade n).subtype)).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grade) M.directSum).symm.toLinearMap

/-- The odd projection supplies the sign on the second summand of the differential. -/
noncomputable def tensorDiff {M : GradedSpace.{v₁} k} {N : GradedSpace.{v₂} k}
    (dM : M.total →ₗ[k] M.total) (dN : N.total →ₗ[k] N.total) :
    (M.total ⊗[k] N.total) →ₗ[k] (M.total ⊗[k] N.total) :=
  TensorProduct.map dM LinearMap.id +
    TensorProduct.map (LinearMap.id - (2 : k) • M.oddProjection) dN

/-- Switching the two middle factors changes the sign on their odd-odd summand. -/
noncomputable def tensorComp {M₁ M₂ M₃ : GradedSpace.{v₁} k}
    {N₁ N₂ N₃ : GradedSpace.{v₂} k}
    (compM : M₂.total →ₗ[k] M₁.total →ₗ[k] M₃.total)
    (compN : N₂.total →ₗ[k] N₁.total →ₗ[k] N₃.total) :
    (M₂.total ⊗[k] N₂.total) →ₗ[k] (M₁.total ⊗[k] N₁.total) →ₗ[k]
      (M₃.total ⊗[k] N₃.total) :=
  TensorProduct.curry <|
    (TensorProduct.map (TensorProduct.lift compM) (TensorProduct.lift compN)).comp <|
      (TensorProduct.tensorTensorTensorComm k M₂.total N₂.total M₁.total N₁.total).toLinearMap.comp
        (LinearMap.id - (2 : k) • TensorProduct.map
          (TensorProduct.map LinearMap.id N₂.oddProjection)
          (TensorProduct.map M₁.oddProjection LinearMap.id))

def tensorGrade (M : ℤ → Submodule k V) (N : ℤ → Submodule k W) (n : ℤ) :
    Submodule k (V ⊗[k] W) :=
  Submodule.span k {t | ∃ (p q : ℤ) (x : V) (y : W),
    p + q = n ∧ x ∈ M p ∧ y ∈ N q ∧ t = x ⊗ₜ[k] y}

/-- Boundaries as a submodule of cycles, by restricting the range along the inclusion. -/
abbrev Cohomology (d : V →ₗ[k] V) :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

def cycleClass (d : V →ₗ[k] V) : LinearMap.ker d →ₗ[k] Cohomology d :=
  Submodule.mkQ _

def Represents (d : V →ₗ[k] V) (x : V) (a : Cohomology d) : Prop :=
  ∃ hx : d x = 0, cycleClass d ⟨x, hx⟩ = a

def cohomologyGrade (d : V →ₗ[k] V) (P : Submodule k V) : Submodule k (Cohomology d) :=
  (P.comap (LinearMap.ker d).subtype).map (cycleClass d)

variable {A : DGCategory.{u₁, v₁} k} {B : DGCategory.{u₂, v₂} k}

abbrev comparisonSource (X Y : A.Obj × B.Obj) :=
  Cohomology (A.d (X := X.1) (Y := Y.1)) ⊗[k] Cohomology (B.d (X := X.2) (Y := Y.2))

abbrev comparisonTarget (X Y : A.Obj × B.Obj) :=
  Cohomology (tensorDiff (A.d (X := X.1) (Y := Y.1)) (B.d (X := X.2) (Y := Y.2)))

def DGCategory.compClass {C : DGCategory k} {X Y Z : C.Obj} {p : ℤ}
    (g : LinearMap.ker (C.d (X := Y) (Y := Z)))
    (f : LinearMap.ker (C.d (X := X) (Y := Y)))
    (hg : g.val ∈ (C.Hom Y Z).grade p) : Cohomology (C.d (X := X) (Y := Z)) :=
  cycleClass C.d ⟨C.comp g.val f.val, by
    change C.d (C.comp g.val f.val) = 0
    rw [C.leibniz f.val hg, LinearMap.mem_ker.mp g.property, LinearMap.mem_ker.mp f.property]
    simp⟩

def PreservesComposition (e : ∀ X Y : A.Obj × B.Obj,
    comparisonSource X Y ≃ₗ[k] comparisonTarget X Y) : Prop :=
  ∀ (X Y Z : A.Obj × B.Obj) (p q r s : ℤ)
    (g : LinearMap.ker (A.d (X := Y.1) (Y := Z.1)))
    (h : LinearMap.ker (B.d (X := Y.2) (Y := Z.2)))
    (f : LinearMap.ker (A.d (X := X.1) (Y := Y.1)))
    (j : LinearMap.ker (B.d (X := X.2) (Y := Y.2)))
    (hg : g.val ∈ (A.Hom Y.1 Z.1).grade p)
    (hh : h.val ∈ (B.Hom Y.2 Z.2).grade q),
    f.val ∈ (A.Hom X.1 Y.1).grade r → j.val ∈ (B.Hom X.2 Y.2).grade s →
    Represents (tensorDiff A.d B.d)
      (tensorComp A.comp B.comp (g.val ⊗ₜ[k] h.val) (f.val ⊗ₜ[k] j.val))
      (e X Z (koszulSign k (q * r) • (A.compClass g f hg ⊗ₜ[k] B.compClass h j hh)))

end

/--
Source https://mathoverflow.net/questions/373527, asked by user142700.

Over a field of characteristic zero the canonical comparison from the tensor product
of the full cohomology categories to the cohomology category of the tensor product
is an equivalence of graded linear categories. The comparison is the identity on the
common object pairs and sends a tensor of classes to the class of the tensor of cycles.

The opening sets the field and the object pairs and refers to Keller §2.3 for the
tensor product. Accordingly the differential raises degree by one and the tensor product
uses the direct-sum total grading and the Koszul rule for its differential and composition.
For composition the later morphism comes first. The edit specifies integer grading and
full cohomology. The quotient of total cycles by boundaries carries the images of the
homogeneous cycles as its grading. The comparison gives a graded linear bijection on
each Hom. Identity preservation is the case of the two identity cycles, and composition
preservation is tested on homogeneous pure tensors, which linearly generate each Hom.
Keller's conventions appear at https://arxiv.org/abs/math/0601185.

Not stated here: the degree-zero comparison and its faithfulness and failure to be an
equivalence, and the conditional faithfulness question, because the edit identifies
the full graded comparison as the claim.

Controls over the rationals compared the degreewise cohomology dimensions of the
tensor complex with the convolution of the factors. Two degree-zero factors gave
dimension one in degree zero. Graded dual numbers with generators in degrees minus
one and one gave dimensions one, two, and one in degrees minus one, zero, and one,
and the product crossing the two odd generators had sign minus one. For two
three-dimensional Hom complexes with rank-one differentials, the tensor differential
squared to zero and the tensor of the surviving cycles generated degree-one
cohomology, the only nonzero degree. Lean also checked the defining tensor differential
and composition formulas on homogeneous pure tensors.
-/
theorem main :
    ∀ (k : Type*) [Field k] [CharZero k] (A : DGCategory.{u₁, v₁} k)
      (B : DGCategory.{u₂, v₂} k),
    ∃ e : ∀ X Y : A.Obj × B.Obj,
        comparisonSource X Y ≃ₗ[k] comparisonTarget X Y,
      (∀ (X Y : A.Obj × B.Obj)
        (f : LinearMap.ker (A.d (X := X.1) (Y := Y.1)))
        (g : LinearMap.ker (B.d (X := X.2) (Y := Y.2))),
        Represents (tensorDiff A.d B.d) (f.val ⊗ₜ[k] g.val)
          (e X Y (cycleClass A.d f ⊗ₜ[k] cycleClass B.d g))) ∧
      (∀ (X Y : A.Obj × B.Obj) (n : ℤ),
        (tensorGrade
          (fun p => cohomologyGrade A.d ((A.Hom X.1 Y.1).grade p))
          (fun q => cohomologyGrade B.d ((B.Hom X.2 Y.2).grade q)) n).map (e X Y).toLinearMap =
        cohomologyGrade (tensorDiff A.d B.d)
          (tensorGrade (A.Hom X.1 Y.1).grade (B.Hom X.2 Y.2).grade n)) ∧
      PreservesComposition e := by
  sorry

end OMA.S_mo_373527

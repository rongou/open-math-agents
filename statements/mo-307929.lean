import Mathlib

namespace OMA.S_mo_307929

open scoped DirectSum

universe u v

variable {k : Type u} [Field k]

abbrev sign (i : ℤ) : k := if Even i then 1 else -1

structure GradedSpace (k : Type u) [Field k] where
  X : ModuleCat.{u} k
  part : ℤ → Submodule k X
  internal : DirectSum.IsInternal part

structure DGSpace (k : Type u) [Field k] extends GradedSpace k where
  d : X →ₗ[k] X
  sq : d.comp d = 0
  d_mem : ∀ i, ∀ x ∈ part i, d x ∈ part (i + 1)

structure DGAlgebra (k : Type u) [Field k] where
  A : Type u
  [ring : Ring A]
  [alg : Algebra k A]
  part : ℤ → Submodule k A
  internal : DirectSum.IsInternal part
  one_mem : 1 ∈ part 0
  mul_mem : ∀ i j, ∀ a ∈ part i, ∀ b ∈ part j, a * b ∈ part (i + j)
  d : A →ₗ[k] A
  sq : d.comp d = 0
  d_mem : ∀ i, ∀ a ∈ part i, d a ∈ part (i + 1)
  leibniz : ∀ i, ∀ a ∈ part i, ∀ b, d (a * b) = d a * b + sign (k := k) i • (a * d b)

instance (A : DGAlgebra k) : Ring A.A := A.ring
instance (A : DGAlgebra k) : Algebra k A.A := A.alg

variable {A : DGAlgebra k}

structure GradedBimodule (A : DGAlgebra k) extends GradedSpace k where
  left : A.A →ₗ[k] X →ₗ[k] X
  right : A.A →ₗ[k] X →ₗ[k] X
  left_one : ∀ x, left 1 x = x
  right_one : ∀ x, right 1 x = x
  left_mul : ∀ a b x, left (a * b) x = left a (left b x)
  right_mul : ∀ a b x, right (a * b) x = right b (right a x)
  commute : ∀ a b x, left a (right b x) = right b (left a x)
  left_mem : ∀ i j, ∀ a ∈ A.part i, ∀ x ∈ part j, left a x ∈ part (i + j)
  right_mem : ∀ i j, ∀ x ∈ part i, ∀ a ∈ A.part j, right a x ∈ part (i + j)

structure DGBimodule (A : DGAlgebra k) extends GradedBimodule A where
  d : X →ₗ[k] X
  sq : d.comp d = 0
  d_mem : ∀ i, ∀ x ∈ part i, d x ∈ part (i + 1)
  d_left : ∀ i, ∀ a ∈ A.part i, ∀ x,
    d (left a x) = left (A.d a) x + sign (k := k) i • left a (d x)
  d_right : ∀ i, ∀ x ∈ part i, ∀ a,
    d (right a x) = right a (d x) + sign (k := k) i • right (A.d a) x

def DGBimodule.complex (M : DGBimodule A) : DGSpace k :=
  ⟨M.toGradedBimodule.toGradedSpace, M.d, M.sq, M.d_mem⟩

def diagonal (A : DGAlgebra k) : DGBimodule A where
  X := ModuleCat.of k A.A
  part := A.part
  internal := A.internal
  left := LinearMap.mul k A.A
  right := (LinearMap.mul k A.A).flip
  left_one := one_mul
  right_one := mul_one
  left_mul := mul_assoc
  right_mul := fun a b x => (mul_assoc x a b).symm
  commute := fun a b x => (mul_assoc a x b).symm
  left_mem := A.mul_mem
  right_mem := A.mul_mem
  d := A.d
  sq := A.sq
  d_mem := A.d_mem
  d_left := A.leibniz
  d_right := A.leibniz

def DGSpace.cycles (M : DGSpace k) (i : ℤ) : Submodule k M.X :=
  M.part i ⊓ LinearMap.ker M.d

def DGSpace.boundaries (M : DGSpace k) (i : ℤ) : Submodule k M.X :=
  (M.part (i - 1)).map M.d

abbrev DGSpace.cohomology (M : DGSpace k) (i : ℤ) :=
  M.cycles i ⧸ (M.boundaries i).comap (M.cycles i).subtype

def IsQuasiIso (M N : DGSpace k) (f : M.X →ₗ[k] N.X) : Prop :=
  (∀ i, ∀ x ∈ M.part i, f x ∈ N.part i) ∧
  f.comp M.d = N.d.comp f ∧
  ∀ i,
    (∀ x ∈ M.cycles i, f x ∈ N.boundaries i → x ∈ M.boundaries i) ∧
    (∀ y ∈ N.cycles i, ∃ x ∈ M.cycles i, y - f x ∈ N.boundaries i)

def IsBimoduleMap (M N : GradedBimodule A) (i : ℤ) (f : M.X →ₗ[k] N.X) : Prop :=
  (∀ j, ∀ x ∈ M.part j, f x ∈ N.part (j + i)) ∧
  (∀ j, ∀ a ∈ A.part j, ∀ x, f (M.left a x) = sign (k := k) (i * j) • N.left a (f x)) ∧
  (∀ a x, f (M.right a x) = N.right a (f x))

def IsChainBimoduleMap (M N : DGBimodule A) (f : M.X →ₗ[k] N.X) : Prop :=
  IsBimoduleMap M.toGradedBimodule N.toGradedBimodule 0 f ∧ f.comp M.d = N.d.comp f

def SemifreeBasis (M : DGBimodule A) (ι : Type v) : Prop :=
  ∃ (deg : ι → ℤ) (stage : ι → ℕ) (e : ι → M.X),
    (∀ t, e t ∈ M.part (deg t)) ∧
    (∀ (N : GradedBimodule A) (x : ι → N.X), (∀ t, x t ∈ N.part (deg t)) →
      ∃! f : M.X →ₗ[k] N.X,
        IsBimoduleMap M.toGradedBimodule N 0 f ∧ ∀ t, f (e t) = x t) ∧
    ∀ t, M.d (e t) ∈ Submodule.span k
      {z | ∃ s, stage s < stage t ∧ ∃ a b, z = M.left a (M.right b (e s))}

structure DiagonalResolution (A : DGAlgebra k) where
  P : DGBimodule A
  basis_exists : ∃ ι : Type u, SemifreeBasis P ι
  augmentation : P.X →ₗ[k] (diagonal A).X
  bimodule_map : IsChainBimoduleMap P (diagonal A) augmentation
  quasi_iso : IsQuasiIso P.complex (diagonal A).complex augmentation

def HomotopyRetract (P F : DGBimodule A) : Prop :=
  ∃ (s : P.X →ₗ[k] F.X) (r : F.X →ₗ[k] P.X) (h : P.X →ₗ[k] P.X),
    IsChainBimoduleMap P F s ∧ IsChainBimoduleMap F P r ∧
    IsBimoduleMap P.toGradedBimodule P.toGradedBimodule (-1) h ∧
    r.comp s - LinearMap.id = P.d.comp h + h.comp P.d

def Smooth (R : DiagonalResolution A) : Prop :=
  ∃ (F : DGBimodule A) (n : ℕ), SemifreeBasis F (Fin n) ∧ HomotopyRetract R.P F

def Compact (A : DGAlgebra k) : Prop :=
  Module.Finite k (⨁ i : ℤ, (diagonal A).complex.cohomology i)

def ShiftedDuality (R : DiagonalResolution A) (w : ℤ) : Prop :=
  ∃ b : R.P.X →ₗ[k] A.A →ₗ[k] k,
    (∀ i j, i + j ≠ w → ∀ x ∈ R.P.part i, ∀ y ∈ A.part j, b x y = 0) ∧
    (∀ i j l, ∀ a ∈ A.part i, ∀ x ∈ R.P.part j, ∀ y ∈ A.part l,
      b (R.P.left a x) y = sign (k := k) (i * (j + l)) * b x (y * a)) ∧
    (∀ a x y, b (R.P.right a x) y = b x (a * y)) ∧
    (∀ i, ∀ x ∈ R.P.part i, ∀ y, b (R.P.d x) y = -(sign (k := k) i * b x (A.d y))) ∧
    ∀ i,
      (∀ x ∈ R.P.complex.cycles i,
        (∀ y ∈ (diagonal A).complex.cycles (w - i), b x y = 0) →
          x ∈ R.P.complex.boundaries i) ∧
      (∀ f : (diagonal A).complex.cohomology (w - i) →ₗ[k] k,
        ∃ x ∈ R.P.complex.cycles i, ∀ y : (diagonal A).complex.cycles (w - i),
          b x y.val = f (Submodule.Quotient.mk y))

def DGBimodule.commutators (P : DGBimodule A) : Submodule k P.X :=
  Submodule.span k {z | ∃ i j, ∃ a ∈ A.part i, ∃ x ∈ P.part j,
    z = P.left a x - sign (k := k) (i * j) • P.right a x}

def HochschildCycles (P : DGBimodule A) (n : ℤ) : Submodule k P.X :=
  P.part (-n) ⊓ P.commutators.comap P.d

abbrev HochschildHomology (R : DiagonalResolution A) (n : ℤ) :=
  HochschildCycles R.P n ⧸
    ((R.P.part (-n - 1)).map R.P.d ⊔ R.P.commutators).comap (HochschildCycles R.P n).subtype

def BimoduleMaps (M N : GradedBimodule A) (i : ℤ) : Submodule k (M.X →ₗ[k] N.X) where
  carrier := {f | IsBimoduleMap M N i f}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx
      exact (N.part _).zero_mem
    · intros
      simp
    · intros
      simp
  add_mem' := by
    rintro f g ⟨hf, fl, fr⟩ ⟨hg, gl, gr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx
      exact (N.part _).add_mem (hf j x hx) (hg j x hx)
    · intro j a ha x
      simp only [LinearMap.add_apply, map_add, smul_add, fl j a ha x, gl j a ha x]
    · intro a x
      simp only [LinearMap.add_apply, map_add, fr a x, gr a x]
  smul_mem' := by
    rintro c f ⟨hf, fl, fr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx
      exact (N.part _).smul_mem c (hf j x hx)
    · intro j a ha x
      simp only [LinearMap.smul_apply, map_smul, fl j a ha x]
      exact smul_comm c (sign (k := k) (i * j)) _
    · intro a x
      simp only [LinearMap.smul_apply, map_smul, fr a x]

def homDifferential (M N : DGBimodule A) (i : ℤ) :
    (M.X →ₗ[k] N.X) →ₗ[k] (M.X →ₗ[k] N.X) where
  toFun f := N.d.comp f - sign (k := k) i • f.comp M.d
  map_add' f g := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_sub, smul_comm (sign (k := k) i) c]

def HochschildCocycles (R : DiagonalResolution A) (i : ℤ) :
    Submodule k (R.P.X →ₗ[k] (diagonal A).X) :=
  BimoduleMaps R.P.toGradedBimodule (diagonal A).toGradedBimodule i ⊓
    LinearMap.ker (homDifferential R.P (diagonal A) i)

abbrev HochschildCohomology (R : DiagonalResolution A) (i : ℤ) :=
  HochschildCocycles R i ⧸
    ((BimoduleMaps R.P.toGradedBimodule (diagonal A).toGradedBimodule (i - 1)).map
      (homDifferential R.P (diagonal A) (i - 1))).comap (HochschildCocycles R i).subtype

/--
Mykola Pochekai, https://mathoverflow.net/questions/307929

For a smooth compact Calabi–Yau dg algebra of dimension w the Hochschild homology
in degree i and Hochschild cohomology in degree w + i are isomorphic as vector spaces.

The opening sentence gives the smoothness and compactness hypotheses. Smoothness is
perfection of the diagonal bimodule, expressed as a homotopy retract of a finite
semifree bimodule for a semifree representative. Compactness means finite total
cohomology over the base field k. The hypothesis ShiftedDuality is the derived
bimodule isomorphism A ≅ A*[-w] granted in the question via Takahashi Proposition 2.4.
The shift uses H^j(C[s]) = H^(j+s)(C), as in the asker's final comment. On a semifree
resolution the isomorphism is represented by a quasi-isomorphism to the shifted
dual, written as a pairing that induces an isomorphism to the dual on cohomology.

The displayed derived tensor and derived Hom are computed from the same semifree
diagonal resolution by graded coinvariants and the bimodule Hom complex respectively.
The comments fix homological degree i as cohomological degree -i. The last sentence
of the question asks about the displayed unstarred formula, so the conclusion
uses existence of a linear isomorphism in every integer degree.

Not stated here: the intermediate derived-complex isomorphisms and the question
in the comments about dropping smoothness. The target is the unstarred consequence
in the smooth compact setting of the opening sentence. Smoothness and compactness
ensure finite-dimensional Hochschild homology in that setting.

Controls: computed the ranks of the Hochschild bar differentials and coboundaries
over the field of three elements for the base field and for two-by-two matrices,
both concentrated in degree zero with w = 0. Homology and cohomology both had
dimensions 1, 0, 0 in degrees 0, 1, 2 in each control.
-/
theorem main :
    ∀ (A : DGAlgebra k) (w : ℤ) (R : DiagonalResolution A),
    Smooth R → Compact A → ShiftedDuality R w → ∀ i : ℤ,
    Nonempty (HochschildHomology R i ≃ₗ[k] HochschildCohomology R (w + i)) := by
  sorry

end OMA.S_mo_307929

import OMAStatements.S_mo_298140

/- Crux: For every field k, rank n, finitely generated submonoid S of
the character lattice M = Multiplicative (Fin n → ℤ), commutative k-algebra B,
k-algebra map A = k[S] → B making B formally smooth over A, and M-grading
of B extending the monomial grading of A, let I be the ideal of A spanned
by the monomials whose exponent has no inverse in S. For every graded
A-algebra map B → A/I there exists a graded A-algebra map B → A whose
composition with A → A/I is the given map. -/

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
open OMA.S_mo_298140 hiding main

universe u

private theorem pair_comp
    {k A D R Q : Type u} [CommRing k] [CommRing A] [CommRing D]
    [CommRing R] [CommRing Q] [Algebra k A] [Algebra k D]
    [Algebra k R] [Algebra k Q]
    (f : R →ₐ[k] Q) (x : A →ₐ[k] R) (y : D →ₐ[k] R) :
    f.comp (pairPoints x y) = pairPoints (f.comp x) (f.comp y) := by
  apply Algebra.TensorProduct.ext
  · ext z
    simp [pairPoints]
  · ext z
    simp [pairPoints]

section Product

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}
variable {C B : Type u} [CommRing C] [CommRing B] [Algebra k B] [HopfAlgebra k C]
variable [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]
variable (a : BundleActions (k := k) (n := n) (B := B) (C := C))

private theorem left_comp
    {R Q : Type u} [CommRing R] [CommRing Q] [Algebra k R] [Algebra k Q]
    (f : R →ₐ[k] Q) (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) :
    f.comp (a.left t p) = a.left (f.comp t) (f.comp p) := by
  unfold BundleActions.left
  rw [← AlgHom.comp_assoc, pair_comp]

private theorem right_comp
    {R Q : Type u} [CommRing R] [CommRing Q] [Algebra k R] [Algebra k Q]
    (f : R →ₐ[k] Q) (p : B →ₐ[k] R) (g : C →ₐ[k] R) :
    f.comp (a.right p g) = a.right (f.comp p) (f.comp g) := by
  unfold BundleActions.right
  rw [← AlgHom.comp_assoc, pair_comp]

private theorem productOfSection
    (hp : a.IsToricPrincipal (S := S))
    (φ : BialgHom k C (TorusRing k n))
    (s : B →ₐ[k] (MonoidAlgebra k S)) (hs : s.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = AlgHom.id k (MonoidAlgebra k S))
    (heq : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (t : TorusRing k n →ₐ[k] R) (x : (MonoidAlgebra k S) →ₐ[k] R),
      a.left t (x.comp s) = a.right ((toricAction t x).comp s) (t.comp φ.toAlgHom)) :
    ∃ e : ((MonoidAlgebra k S) ⊗[k] C) ≃ₐ[k] B,
      e.toAlgHom.comp includeLeft = (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R]
        (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) (g : C →ₐ[k] R),
        let x := bundleProjection (S := S) p
        let h := (p.comp e.toAlgHom).comp includeRight
        (a.left t p).comp e.toAlgHom =
          pairPoints (toricAction t x) (pointMul (t.comp φ.toAlgHom) h) ∧
        (a.right p g).comp e.toAlgHom =
          pairPoints x (pointMul h g) := by
  classical
  have proj_section {R : Type u} [CommRing R] [Algebra k R] (x : (MonoidAlgebra k S) →ₐ[k] R) :
      (x.comp s).comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = x := by rw [AlgHom.comp_assoc, hs, AlgHom.comp_id]
  have proj_right {R : Type u} [CommRing R] [Algebra k R]
      (p : B →ₐ[k] R) (g : C →ₐ[k] R) :
      (a.right p g).comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) :=
    (hp.2.2 R pointOne pointOne p p g g).2.2.2.2.2.2.1
  have transport {R : Type u} [CommRing R] [Algebra k R]
      (p : B →ₐ[k] R) :
      ∃! h : C →ₐ[k] R, a.right ((p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)).comp s) h = p :=
    (hp.2.2 R pointOne pointOne ((p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)).comp s) p pointOne pointOne).2.2.2.2.2.2.2
      (proj_section (p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)))
  obtain ⟨h₀, h₀_spec, _⟩ := transport (AlgHom.id k B)
  rw [AlgHom.id_comp] at h₀_spec
  let f : B →ₐ[k] (MonoidAlgebra k S) ⊗[k] C := a.right (includeLeft.comp s) includeRight
  let j : (MonoidAlgebra k S) ⊗[k] C →ₐ[k] B := pairPoints (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) h₀
  have j₁ : j.comp includeLeft = (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) := by
    ext z
    simp [j, pairPoints]
  have j₂ : j.comp includeRight = h₀ := by
    ext z
    simp [j, pairPoints]
  have f₁ : f.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = includeLeft := (proj_right _ _).trans (proj_section _)
  have jf : j.comp f = AlgHom.id k B := by
    dsimp [f]
    rw [right_comp, ← AlgHom.comp_assoc, j₁, j₂, h₀_spec]
  have eqn {R : Type u} [CommRing R] [Algebra k R] (p : B →ₐ[k] R) :
      a.right ((p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)).comp s) (p.comp h₀) = p := by
    have h := congrArg (fun q : B →ₐ[k] B => p.comp q) h₀_spec
    rwa [right_comp, ← AlgHom.comp_assoc, AlgHom.comp_id] at h
  have fj : f.comp j = AlgHom.id k ((MonoidAlgebra k S) ⊗[k] C) := by
    have hf₂ : f.comp h₀ = includeRight := by
      obtain ⟨v, _, hv⟩ := transport f
      apply (hv _ (eqn f)).trans
      symm
      apply hv
      rw [f₁]
    dsimp [j]
    rw [pair_comp, f₁, hf₂]
    apply Algebra.TensorProduct.ext
    · ext z
      simp [pairPoints]
    · ext z
      simp [pairPoints]
  let e : ((MonoidAlgebra k S) ⊗[k] C) ≃ₐ[k] B := AlgEquiv.ofAlgHom j f jf fj
  refine ⟨e, j₁, ?_⟩
  intro R _ _ t p g
  change (a.left t p).comp j =
      pairPoints (toricAction t (p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B))) (pointMul (t.comp φ.toAlgHom)
        ((p.comp j).comp includeRight)) ∧
    (a.right p g).comp j = pairPoints (p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)) (pointMul ((p.comp j).comp includeRight) g)
  rw [AlgHom.comp_assoc, j₂]
  have coord (q : B →ₐ[k] R) (x : (MonoidAlgebra k S) →ₐ[k] R) (h : C →ₐ[k] R)
      (hq : a.right (x.comp s) h = q) : q.comp j = pairPoints x h := by
    have hbase : q.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = x := by rw [← hq, proj_right, proj_section]
    obtain ⟨v, _, hv⟩ := transport q
    have hcoord : q.comp h₀ = h := by
      refine (hv _ (eqn q)).trans (hv _ ?_).symm
      rwa [hbase]
    dsimp [j]
    rw [pair_comp, hbase, hcoord]
  constructor
  · apply coord
    rw [(hp.2.2 R t t ((toricAction t (p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B))).comp s) p
      (t.comp φ.toAlgHom) (p.comp h₀)).2.2.2.1, ← heq R t (p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B))]
    rw [← (hp.2.2 R t t ((p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)).comp s) p (p.comp h₀) g).2.2.2.2.1, eqn p]
  · apply coord
    rw [(hp.2.2 R t t ((p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)).comp s) p (p.comp h₀) g).2.2.2.1, eqn p]

end Product

section Orbit

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}

private theorem monomial_ext {M : Type*} [Monoid M] {R : Type u}
    [CommRing R] [Algebra k R] {f g : MonoidAlgebra k M →ₐ[k] R}
    (h : ∀ m, f (MonoidAlgebra.of k M m) = g (MonoidAlgebra.of k M m)) : f = g := by
  apply MonoidAlgebra.algHom_ext h
  ext x

private noncomputable def unitProjection {M R : Type*} [CommMonoid M] [CommSemiring R]
    (f : M →* R) : M →* R := by
  classical
  refine { toFun := fun m => if IsUnit m then f m else 0
           map_one' := by simp
           map_mul' := ?_ }
  intro x y
  by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;>
    simp [(Commute.all x y).isUnit_mul_iff, hx, hy]

private noncomputable def orbitRetract (k : Type u) [Field k]
    {n : ℕ} (S : Submonoid (CharacterLattice n)) : MonoidAlgebra k S →ₐ[k] MonoidAlgebra k S :=
  MonoidAlgebra.lift k _ S (unitProjection (MonoidAlgebra.of k S))

private noncomputable def origin (k : Type u) [Field k]
    {n : ℕ} (S : Submonoid (CharacterLattice n)) : MonoidAlgebra k S →ₐ[k] k :=
  MonoidAlgebra.lift k _ S (unitProjection 1)

private theorem toric_monomial {R : Type u} [CommRing R] [Algebra k R]
    (t : TorusRing k n →ₐ[k] R) (x : MonoidAlgebra k S →ₐ[k] R) (m : S) :
    toricAction t x (MonoidAlgebra.of k S m) =
      t (MonoidAlgebra.of k (CharacterLattice n) m.val) * x (MonoidAlgebra.of k S m) := by
  simp [toricAction, MonoidAlgebra.lift_of]

private theorem torus_mul_monomial {R : Type u} [CommRing R] [Algebra k R]
    (t t' : TorusRing k n →ₐ[k] R) (m : CharacterLattice n) :
    pointMul t t' (MonoidAlgebra.of k _ m) =
      t (MonoidAlgebra.of k _ m) * t' (MonoidAlgebra.of k _ m) := by
  simp [pointMul, pairPoints, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single]

private theorem torus_one_monomial {R : Type u} [CommRing R] [Algebra k R]
    (m : CharacterLattice n) :
    (pointOne : TorusRing k n →ₐ[k] R) (MonoidAlgebra.of k _ m) = 1 := by
  simp [pointOne, MonoidAlgebra.of_apply]

private theorem orbit_comp
    {A R Q : Type u} [CommRing A] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q] [Bialgebra k A]
    (f : R →ₐ[k] Q) (g h : A →ₐ[k] R) :
    f.comp (pointMul g h) = pointMul (f.comp g) (f.comp h) := by
  unfold pointMul
  rw [← AlgHom.comp_assoc, pair_comp]

private theorem units_split (hS : IsToricMonoid S) :
    ∃ r : CharacterLattice n →* S, (∀ m, IsUnit (r m)) ∧
      ∀ s : S, IsUnit s → r s.val = s := by
  let G : Subgroup (CharacterLattice n) :=
    { carrier := {a | a ∈ S ∧ a⁻¹ ∈ S}
      one_mem' := ⟨S.one_mem, by simpa using S.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨S.mul_mem ha hb, ?_⟩
        show (a * b)⁻¹ ∈ S
        rw [mul_inv_rev]
        exact S.mul_mem hb' ha'
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨ha', by simpa using ha⟩ }
  let U : Submodule ℤ (Fin n → ℤ) := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup G)
  have sat {a : Fin n → ℤ} {j : ℕ} (hj : j ≠ 0) (h : j • a ∈ U) : a ∈ U := by
    change (Multiplicative.ofAdd a ^ j ∈ S ∧ (Multiplicative.ofAdd a ^ j)⁻¹ ∈ S) at h
    have hh : (Multiplicative.ofAdd a)⁻¹ ^ j ∈ S := by simpa only [inv_pow] using h.2
    change Multiplicative.ofAdd a ∈ S ∧ (Multiplicative.ofAdd a)⁻¹ ∈ S
    exact ⟨hS.2.2 _ _ (Nat.pos_of_ne_zero hj) h.1, hS.2.2 _ _ (Nat.pos_of_ne_zero hj) hh⟩
  letI : IsAddTorsionFree ((Fin n → ℤ) ⧸ U) := ⟨by
    intro j hj x y hxy
    change j • x = j • y at hxy
    obtain ⟨a, ha⟩ := U.mkQ_surjective (x - y)
    apply sub_eq_zero.mp
    rw [← ha]
    apply (Submodule.Quotient.mk_eq_zero U).2
    apply sat hj
    apply (Submodule.Quotient.mk_eq_zero U).1
    change U.mkQ (j • a) = 0
    rw [map_nsmul, ha, nsmul_sub, hxy, sub_self]⟩
  obtain ⟨f, hf⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let r₀ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.id - f.comp U.mkQ
  have hr₀ (a : Fin n → ℤ) : r₀ a ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).1
    change U.mkQ (a - f (U.mkQ a)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hf (U.mkQ a)).symm
  let g : CharacterLattice n →* CharacterLattice n := r₀.toAddMonoidHom.toMultiplicative
  refine ⟨g.codRestrict S (fun m => (hr₀ m.toAdd).1), ?_, ?_⟩
  · intro m
    exact Submonoid.isUnit_iff.mpr (hr₀ m.toAdd).2
  · intro s hs
    have hu : s.val.toAdd ∈ U := ⟨s.property, Submonoid.isUnit_iff.mp hs⟩
    have hq : U.mkQ s.val.toAdd = 0 := (Submodule.Quotient.mk_eq_zero U).2 hu
    apply Subtype.ext
    change Multiplicative.ofAdd (s.val.toAdd - f (U.mkQ s.val.toAdd)) = s.val
    rw [hq, map_zero, sub_zero]
    rfl

private theorem fiberPoint
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsAlgClosed k] [Algebra.FiniteType k B]
    [Module.FaithfullyFlat A B] (x : A →ₐ[k] k) :
    ∃ p : B →ₐ[k] k, p.comp (IsScalarTower.toAlgHom k A B) = x := by
  let I := RingHom.ker x.toRingHom
  have hI : I ≠ ⊤ := RingHom.ker_ne_top x.toRingHom
  have hJ : I.map (algebraMap A B) ≠ ⊤ := by
    intro h
    apply hI
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I, h, Ideal.comap_top]
  obtain ⟨J, hJmax, hIJ⟩ := (I.map (algebraMap A B)).exists_le_maximal hJ
  letI : J.IsMaximal := hJmax
  letI : Field (B ⧸ J) := Ideal.Quotient.field J
  let q := Ideal.Quotient.mkₐ k J
  letI : Algebra.FiniteType k (B ⧸ J) :=
    Algebra.FiniteType.of_surjective q Ideal.Quotient.mk_surjective
  letI : Module.Finite k (B ⧸ J) := finite_of_finite_type_of_isJacobsonRing k _
  let qk : (B ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  let p : B →ₐ[k] k := qk.comp q
  refine ⟨p, AlgHom.ext fun z => ?_⟩
  have hm : z - algebraMap k A (x z) ∈ I := by
    change x (z - algebraMap k A (x z)) = 0
    simp
  have hm' : algebraMap A B (z - algebraMap k A (x z)) ∈ J :=
    hIJ (Ideal.mem_map_of_mem (algebraMap A B) hm)
  have hq : q (algebraMap A B (z - algebraMap k A (x z))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm'
  have hp : p (algebraMap A B (z - algebraMap k A (x z))) = 0 := by
    change qk (q (algebraMap A B (z - algebraMap k A (x z)))) = 0
    rw [hq, map_zero]
  change p (algebraMap A B z) = x z
  rw [map_sub, ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at hp
  exact sub_eq_zero.mp hp

end Orbit

section ClosedOrbit

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
variable {S : Submonoid (CharacterLattice n)}
variable {C B : Type u} [CommRing C] [CommRing B] [Algebra k B] [HopfAlgebra k C]
variable [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]
variable (a : BundleActions (k := k) (n := n) (B := B) (C := C))

private theorem orbitSection (hS : IsToricMonoid S) (hp : a.IsToricPrincipal (S := S)) :
    ∃ (φ : BialgHom k C (TorusRing k n)) (s₀ : B →ₐ[k] MonoidAlgebra k S),
      s₀.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = orbitRetract k S ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R]
        (t : TorusRing k n →ₐ[k] R) (x : MonoidAlgebra k S →ₐ[k] R),
        a.left t (x.comp s₀) =
          a.right ((toricAction t x).comp s₀) (t.comp φ.toAlgHom) := by
  classical
  let α := IsScalarTower.toAlgHom k (MonoidAlgebra k S) B
  letI : Algebra.Smooth (MonoidAlgebra k S) B := hp.1
  letI : Module.FaithfullyFlat (MonoidAlgebra k S) B := hp.2.1
  letI : Monoid.FG S := (Monoid.fg_iff_submonoid_fg _).mpr hS.1
  letI : Algebra.FiniteType k B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k (MonoidAlgebra k S)) inferInstance
  obtain ⟨p₀, hp₀⟩ := fiberPoint (B := B) (origin k S)
  obtain ⟨r, hr, hrs⟩ := units_split hS
  let d : CharacterLattice n →* CharacterLattice n :=
    { toFun := fun m => m / (r m).val
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_div_mul_comm] }
  let fU : TorusRing k n →ₐ[k] MonoidAlgebra k S := MonoidAlgebra.mapDomainAlgHom k k r
  let fH : TorusRing k n →ₐ[k] TorusRing k n := MonoidAlgebra.mapDomainAlgHom k k d
  have evalU (m : CharacterLattice n) :
      fU (MonoidAlgebra.of k _ m) = MonoidAlgebra.of k S (r m) := by
    simp [fU, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply]
  have evalH (m : CharacterLattice n) :
      fH (MonoidAlgebra.of k _ m) = MonoidAlgebra.of k _ (d m) := by
    simp [fH, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply]
  have dunit (m : S) (hm : IsUnit m) : d m.val = 1 := by simp [d, hrs m hm]
  have projL {R : Type u} [CommRing R] [Algebra k R]
      (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) :
      (a.left t p).comp α = toricAction t (p.comp α) :=
    (hp.2.2 R t t p p pointOne pointOne).2.2.2.2.2.1
  have mulL {R : Type u} [CommRing R] [Algebra k R]
      (t t' : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) :
      a.left (pointMul t t') p = a.left t (a.left t' p) :=
    (hp.2.2 R t t' p p pointOne pointOne).2.1
  have commuteL {R : Type u} [CommRing R] [Algebra k R]
      (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) (g : C →ₐ[k] R) :
      a.left t (a.right p g) = a.right (a.left t p) g :=
    (hp.2.2 R t t p p g g).2.2.2.2.1
  have fixed {R : Type u} [CommRing R] [Algebra k R] (t : TorusRing k n →ₐ[k] R) :
      (a.left (t.comp fH) ((Algebra.ofId k R).comp p₀)).comp α =
        ((Algebra.ofId k R).comp p₀).comp α := by
    rw [projL, AlgHom.comp_assoc, hp₀]
    apply monomial_ext
    intro m
    rw [toric_monomial]
    by_cases hm : IsUnit m
    · simp only [AlgHom.comp_apply, evalH, dunit m hm, map_one, one_mul]
    · simp [origin, MonoidAlgebra.lift_of, unitProjection, hm]
  obtain ⟨h, hh, _⟩ := (hp.2.2 (TorusRing k n) pointOne pointOne
    ((Algebra.ofId k _).comp p₀) (a.left ((AlgHom.id k _).comp fH)
      ((Algebra.ofId k _).comp p₀)) pointOne pointOne).2.2.2.2.2.2.2
        (fixed (AlgHom.id k _)).symm
  have h_spec {R : Type u} [CommRing R] [Algebra k R] (t : TorusRing k n →ₐ[k] R) :
      a.right ((Algebra.ofId k R).comp p₀) (t.comp h) =
        a.left (t.comp fH) ((Algebra.ofId k R).comp p₀) := by
    have hw := congrArg (fun q : B →ₐ[k] TorusRing k n => t.comp q) hh
    rw [AlgHom.id_comp, right_comp, left_comp, ← AlgHom.comp_assoc t (Algebra.ofId k _) p₀,
      Algebra.comp_ofId] at hw
    exact hw
  have only_h {R : Type u} [CommRing R] [Algebra k R] (t : TorusRing k n →ₐ[k] R)
      (g : C →ₐ[k] R) (hg : a.right ((Algebra.ofId k R).comp p₀) g =
        a.left (t.comp fH) ((Algebra.ofId k R).comp p₀)) : t.comp h = g := by
    obtain ⟨v, _, hv⟩ := (hp.2.2 R t t ((Algebra.ofId k R).comp p₀)
      (a.left (t.comp fH) ((Algebra.ofId k R).comp p₀)) g g).2.2.2.2.2.2.2
        (fixed t).symm
    exact (hv _ (h_spec t)).trans (hv _ hg).symm
  have hH_one {R : Type u} [CommRing R] [Algebra k R] :
      (pointOne : TorusRing k n →ₐ[k] R).comp fH = pointOne := by
    apply monomial_ext
    intro m
    simp only [AlgHom.comp_apply, evalH, torus_one_monomial]
  have hH_mul {R : Type u} [CommRing R] [Algebra k R] (t t' : TorusRing k n →ₐ[k] R) :
      (pointMul t t').comp fH = pointMul (t.comp fH) (t'.comp fH) := by
    apply monomial_ext
    intro m
    simp only [AlgHom.comp_apply, evalH, torus_mul_monomial]
  have hh_one : (pointOne : TorusRing k n →ₐ[k] k).comp h = pointOne := by
    apply only_h
    rw [hH_one, (hp.2.2 k pointOne pointOne ((Algebra.ofId k k).comp p₀)
      ((Algebra.ofId k k).comp p₀) pointOne pointOne).1,
      (hp.2.2 k pointOne pointOne ((Algebra.ofId k k).comp p₀)
        ((Algebra.ofId k k).comp p₀) pointOne pointOne).2.2.1]
  have hh_mul {R : Type u} [CommRing R] [Algebra k R] (t t' : TorusRing k n →ₐ[k] R) :
      (pointMul t t').comp h = pointMul (t.comp h) (t'.comp h) := by
    apply only_h
    let p : B →ₐ[k] R := (Algebra.ofId k R).comp p₀
    change a.right p (pointMul (t.comp h) (t'.comp h)) = a.left ((pointMul t t').comp fH) p
    rw [(hp.2.2 R t t' p p (t.comp h) (t'.comp h)).2.2.2.1, hH_mul, mulL]
    rw [h_spec t, ← commuteL, h_spec t']
  have hpair :
      pairPoints ((includeLeft : TorusRing k n →ₐ[k] TorusRing k n ⊗[k] TorusRing k n).comp h)
          (includeRight.comp h) = Algebra.TensorProduct.map h h := by
    apply Algebra.TensorProduct.ext
    · ext z
      simp [pairPoints]
    · ext z
      simp [pairPoints]
  have eT : pairPoints includeLeft includeRight =
      AlgHom.id k (TorusRing k n ⊗[k] TorusRing k n) := by
    apply Algebra.TensorProduct.ext
    · ext z
      simp [pairPoints]
    · ext z
      simp [pairPoints]
  let φ : BialgHom k C (TorusRing k n) := BialgHom.ofAlgHom h
    (by simpa [pointOne] using hh_one)
    (by
      have hh' := hh_mul (includeLeft : TorusRing k n →ₐ[k] TorusRing k n ⊗[k] TorusRing k n)
        (includeRight : TorusRing k n →ₐ[k] TorusRing k n ⊗[k] TorusRing k n)
      simpa [pointMul, eT, hpair] using hh'.symm)
  let s₀ : B →ₐ[k] MonoidAlgebra k S := a.left fU ((Algebra.ofId k _).comp p₀)
  refine ⟨φ, s₀, ?_, ?_⟩
  · dsimp only [s₀]
    rw [projL, AlgHom.comp_assoc, hp₀]
    apply monomial_ext
    intro m
    rw [toric_monomial]
    by_cases hm : IsUnit m <;>
      simp only [orbitRetract, origin, MonoidAlgebra.lift_of, unitProjection, MonoidHom.coe_mk,
        OneHom.coe_mk, hm, if_true, if_false, AlgHom.comp_apply, evalU, hrs, MonoidHom.one_apply,
        map_one, mul_one, map_zero, mul_zero, not_false_eq_true]
  · intro R _ _ t x
    have factor :
        pointMul t (x.comp fU) =
          pointMul ((toricAction t x).comp fU) (t.comp fH) := by
      apply monomial_ext
      intro m
      simp only [torus_mul_monomial, AlgHom.comp_apply, evalU, evalH, toric_monomial]
      rw [mul_right_comm, ← map_mul, ← map_mul]
      simp [d, mul_div_cancel]
    change a.left t (x.comp s₀) =
      a.right ((toricAction t x).comp s₀) (t.comp h)
    simp only [s₀, left_comp, ← AlgHom.comp_assoc, Algebra.comp_ofId]
    rw [← mulL, factor, mulL, ← h_spec t, commuteL]

end ClosedOrbit

section Weights

variable {k : Type u} [Field k] {M : Type} [CommGroup M]
variable {D E F : Type u} [CommRing D] [CommRing E] [CommRing F]
variable [Algebra k D] [Algebra k E] [Algebra k F]

private structure Weights (k : Type u) [Field k] (M : Type) [CommGroup M]
    (D : Type u) [CommRing D] [Algebra k D] where
  coact : D →ₐ[k] MonoidAlgebra D M
  sum_parts : ∀ b, (coact b).coeff.sum (fun _ z => z) = b
  part_pure : ∀ b m, coact ((coact b).coeff m) = MonoidAlgebra.single m ((coact b).coeff m)

private def Weights.Pure (W : Weights k M D) (m : M) (b : D) : Prop :=
  W.coact b = MonoidAlgebra.single m b

private noncomputable def Weights.part (W : Weights k M D) (m : M) : D →ₗ[k] D :=
  (Finsupp.lapply m).comp ((MonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp W.coact.toLinearMap)

private theorem Weights.part_apply (W : Weights k M D) (m : M) (b : D) :
    W.part m b = (W.coact b).coeff m := rfl

private theorem Weights.part_isPure (W : Weights k M D) (m : M) (b : D) :
    W.Pure m (W.part m b) := W.part_pure b m

private theorem Weights.part_eq (W : Weights k M D) {m : M} {b : D} (hb : W.Pure m b) :
    W.part m b = b := by
  simp [Weights.part_apply, Weights.Pure] at *
  rw [hb]
  simp

private theorem Weights.one_pure (W : Weights k M D) : W.Pure 1 1 := by
  simp [Weights.Pure, MonoidAlgebra.one_def]

private theorem Weights.scalar_pure (W : Weights k M D) (r : k) :
    W.Pure 1 (algebraMap k D r) := by
  rw [Weights.Pure, AlgHom.commutes]
  rfl

private theorem Weights.mul_pure (W : Weights k M D) {m l : M} {x y : D}
    (hx : W.Pure m x) (hy : W.Pure l y) : W.Pure (m * l) (x * y) := by
  unfold Weights.Pure at *
  rw [map_mul, hx, hy, MonoidAlgebra.single_mul_single]

private theorem Weights.part_mul (W : Weights k M D) {m l : M} {x : D} (hx : W.Pure m x) (y : D) :
    W.part (m * l) (x * y) = x * W.part l y := by
  simp [Weights.part_apply, Weights.Pure] at *
  rw [hx]
  simp

private theorem Weights.induction (W : Weights k M D) {P : D → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hw : ∀ m b, W.Pure m b → P b) (b : D) : P b := by
  classical
  have hsum : ∀ s : Finset M, P (∑ m ∈ s, W.part m b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact ha _ _ (hw m _ (W.part_isPure m b)) ih
  rw [← W.sum_parts b]
  exact hsum (W.coact b).coeff.support

private def Weights.Respects (W : Weights k M D) (V : Weights k M E) (f : D →ₐ[k] E) : Prop :=
  ∀ m b, W.Pure m b → V.Pure m (f b)

private theorem Weights.respects_coact (W : Weights k M D) (V : Weights k M E)
    (f : D →ₐ[k] E) (hf : W.Respects V f) :
    V.coact.comp f = (MonoidAlgebra.mapAlgHom M f).comp W.coact := by
  apply AlgHom.ext
  intro b
  apply W.induction (b := b)
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro m x hx
    change V.coact (f x) = MonoidAlgebra.mapAlgHom M f (W.coact x)
    rw [hx, MonoidAlgebra.mapAlgHom_single]
    exact hf m x hx

private theorem Weights.respects_part (W : Weights k M D) (V : Weights k M E)
    (f : D →ₐ[k] E) (hf : W.Respects V f) (m : M) (b : D) :
    V.part m (f b) = f (W.part m b) := by
  have h := DFunLike.congr_fun (W.respects_coact V f hf) b
  simp only [AlgHom.comp_apply] at h
  rw [Weights.part_apply, h, Weights.part_apply]
  simp [MonoidAlgebra.mapAlgHom_apply, MonoidAlgebra.coeff_map]

private noncomputable def Weights.average (W : Weights k M D) (V : Weights k M E)
    (f : D →ₐ[k] E) : D →ₗ[k] E :=
  (Finsupp.lsum k (fun m : M => (V.part m).comp f.toLinearMap)).comp
    ((MonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp W.coact.toLinearMap)

private theorem Weights.average_apply (W : Weights k M D) (V : Weights k M E)
    (f : D →ₐ[k] E) {m : M} {x : D} (hx : W.Pure m x) :
    W.average V f x = V.part m (f x) := by
  change Finsupp.lsum k _ (W.coact x).coeff = _
  rw [hx]
  simp [Finsupp.lsum_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]

private theorem Weights.average_lift (W : Weights k M D) (V : Weights k M E) (U : Weights k M F)
    (π : E →ₐ[k] F) (hπ : V.Respects U π)
    (f : D →ₐ[k] E) (hf : W.Respects U (π.comp f))
    (hker : ∀ x y, π x = 0 → π y = 0 → x * y = 0) :
    ∃ g : D →ₐ[k] E, W.Respects V g ∧ π.comp g = π.comp f ∧
      ∀ m b, W.Pure m b → g b = V.part m (f b) := by
  let l := W.average V f
  have lpure {m : M} {x : D} (hx : W.Pure m x) : l x = V.part m (f x) :=
    W.average_apply V f hx
  have compatible (x : D) : π (l x) = π (f x) := by
    apply W.induction (b := x)
    · simp
    · intro x y hx hy
      simp [hx, hy]
    · intro m y hy
      rw [lpure hy, ← V.respects_part U π hπ]
      exact U.part_eq (hf m y hy)
  have mul_pure {m j : M} {x y : D} (hx : W.Pure m x) (hy : W.Pure j y) :
      l (x * y) = l x * l y := by
    have h1 : V.Pure m (l x) := lpure hx ▸ (V.part_isPure m (f x))
    have h2 : V.Pure j (l y) := lpure hy ▸ (V.part_isPure j (f y))
    have hz := hker (f x - l x) (f y - l y) (by simp [compatible]) (by simp [compatible])
    have hh : f x * f y = l x * f y + l y * f x - l x * l y := by
      linear_combination hz
    rw [lpure (W.mul_pure hx hy), map_mul, hh, map_sub, map_add,
      V.part_mul h1, mul_comm m j, V.part_mul h2, mul_comm j m,
      V.part_eq (V.mul_pure h1 h2), ← lpure hy, ← lpure hx]
    ring
  have ml : ∀ x y : D, l (x * y) = l x * l y := by
    intro x y
    apply W.induction (b := x)
    · simp
    · intro x' x'' hx' hx''
      simp [add_mul, hx', hx'']
    · intro m x' hx'
      apply W.induction (b := y)
      · simp
      · intro y' y'' hy' hy''
        simp [mul_add, hy', hy'']
      · intro j y' hy'
        exact mul_pure hx' hy'
  let g : D →ₐ[k] E :=
    { toFun := fun b => l b
      map_add' := map_add l
      map_zero' := map_zero l
      map_one' := by rw [lpure W.one_pure, map_one, V.part_eq V.one_pure]
      map_mul' := ml
      commutes' := fun r => by
        rw [lpure (W.scalar_pure r), AlgHom.commutes, V.part_eq (V.scalar_pure r)] }
  exact ⟨g, fun m b hb => (lpure hb).symm ▸ V.part_isPure m (f b),
    AlgHom.ext compatible, fun _ _ hb => lpure hb⟩

end Weights

section Actions

variable {k : Type u} [Field k] {n : ℕ}
variable {D E R Q : Type u} [CommRing D] [CommRing E] [CommRing R] [CommRing Q]
variable [Algebra k D] [Algebra k E] [Algebra k R] [Algebra k Q]

private structure TorusOperation (k : Type u) [Field k] (n : ℕ)
    (D : Type u) [CommRing D] [Algebra k D] where
  act : ∀ {R : Type u} [CommRing R] [Algebra k R],
    (TorusRing k n →ₐ[k] R) → (D →ₐ[k] R) → (D →ₐ[k] R)
  natural : ∀ {R Q : Type u} [CommRing R] [CommRing Q] [Algebra k R] [Algebra k Q]
    (f : R →ₐ[k] Q) (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R),
      f.comp (act t p) = act (f.comp t) (f.comp p)
  unit : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : D →ₐ[k] R), act pointOne p = p
  mul : ∀ {R : Type u} [CommRing R] [Algebra k R]
    (t t' : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R),
      act (pointMul t t') p = act t (act t' p)

private noncomputable def torusIn :
    TorusRing k n →ₐ[k] MonoidAlgebra R (CharacterLattice n) :=
  MonoidAlgebra.lift k _ _ (MonoidAlgebra.of R (CharacterLattice n))

private noncomputable def pointEval (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R) :
    MonoidAlgebra D (CharacterLattice n) →ₐ[k] R :=
  MonoidAlgebra.liftNCAlgHom p (t.toMonoidHom.comp (MonoidAlgebra.of k _)) (fun _ _ => Commute.all _ _)

private theorem eval_single (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R)
    (m : CharacterLattice n) (x : D) :
    pointEval t p (MonoidAlgebra.single m x) = p x * t (MonoidAlgebra.of k _ m) := by
  simp [pointEval]

private theorem eval_torus (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R) :
    (pointEval t p).comp torusIn = t := by
  apply monomial_ext
  intro m
  simp [torusIn, MonoidAlgebra.of_apply, eval_single]

private theorem eval_base (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R) :
    (pointEval t p).comp MonoidAlgebra.singleOneAlgHom = p := by
  apply AlgHom.ext
  intro x
  change pointEval t p (MonoidAlgebra.single 1 x) = p x
  rw [eval_single, map_one, map_one, mul_one]

private theorem mapAlgHom_coeff (f : D →ₐ[k] E) (z : MonoidAlgebra D (CharacterLattice n))
    (m : CharacterLattice n) :
    (MonoidAlgebra.mapAlgHom _ f z).coeff m = f (z.coeff m) := by
  simp [MonoidAlgebra.coeff_mapAlgHom]

private theorem mapAlgHom_torus (f : D →ₐ[k] E) :
    (MonoidAlgebra.mapAlgHom (CharacterLattice n) f).comp torusIn = torusIn := by
  apply monomial_ext
  intro m
  simp [torusIn, MonoidAlgebra.of_apply, MonoidAlgebra.mapAlgHom_single]

private theorem mapAlgHom_base {M : Type} [CommMonoid M] (f : D →ₐ[k] E) :
    (MonoidAlgebra.mapAlgHom M f).comp MonoidAlgebra.singleOneAlgHom =
      MonoidAlgebra.singleOneAlgHom.comp f := by
  apply AlgHom.ext
  intro x
  exact MonoidAlgebra.mapAlgHom_single f 1 x

private noncomputable def TorusOperation.coact (L : TorusOperation k n D) :
    D →ₐ[k] MonoidAlgebra D (CharacterLattice n) :=
  L.act torusIn MonoidAlgebra.singleOneAlgHom

private theorem TorusOperation.eval_coact (L : TorusOperation k n D)
    (t : TorusRing k n →ₐ[k] R) (p : D →ₐ[k] R) :
    (pointEval t p).comp L.coact = L.act t p := by
  rw [TorusOperation.coact, L.natural, eval_torus, eval_base]

private noncomputable def TorusOperation.weights (L : TorusOperation k n D) :
    Weights k (CharacterLattice n) D where
  coact := L.coact
  sum_parts := by
    intro b
    have h := DFunLike.congr_fun (L.eval_coact pointOne (AlgHom.id k D)) b
    rw [L.unit] at h
    change pointEval pointOne (AlgHom.id k D) (L.coact b) = b at h
    convert h using 1
    simp only [pointEval, MonoidAlgebra.liftNCAlgHom, MonoidAlgebra.liftNC]
    apply Finsupp.sum_congr
    intro m hm
    change _ = (L.coact b).coeff m * pointOne (MonoidAlgebra.of k _ m)
    rw [torus_one_monomial, mul_one]
  part_pure := by
    intro b m
    let V := MonoidAlgebra D (CharacterLattice n)
    let const : V →ₐ[k] MonoidAlgebra V (CharacterLattice n) :=
      MonoidAlgebra.singleOneAlgHom
    let t' : TorusRing k n →ₐ[k] MonoidAlgebra V (CharacterLattice n) :=
      const.comp torusIn
    let p : D →ₐ[k] MonoidAlgebra V (CharacterLattice n) :=
      const.comp MonoidAlgebra.singleOneAlgHom
    have hact : (MonoidAlgebra.mapAlgHom _ L.coact).comp L.coact =
        (pointEval (pointMul torusIn t') p).comp L.coact := by
      rw [L.eval_coact, L.mul]
      conv_lhs => rw [TorusOperation.coact, L.natural, mapAlgHom_torus, mapAlgHom_base]
      congr 1
      exact L.natural const torusIn MonoidAlgebra.singleOneAlgHom
    have hdiag (z : V) :
        (pointEval (pointMul torusIn t') p z).coeff m =
          MonoidAlgebra.single m (z.coeff m) := by
      classical
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy, MonoidAlgebra.single_add]
      | single j x =>
        simp only [eval_single, torus_mul_monomial, torusIn, MonoidAlgebra.lift_of, t', p, const,
          AlgHom.comp_apply]
        change (MonoidAlgebra.single 1 (MonoidAlgebra.single 1 x) *
          (MonoidAlgebra.single j 1 * MonoidAlgebra.single 1 (MonoidAlgebra.single j 1))).coeff m = _
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        by_cases hj : j = m
        · subst j
          simp [MonoidAlgebra.single_mul_single]
        · simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
            hj, Ne.symm hj]
    have h := congrArg (fun z : MonoidAlgebra V (CharacterLattice n) => z.coeff m)
      (DFunLike.congr_fun hact b)
    simpa only [AlgHom.comp_apply, mapAlgHom_coeff, hdiag] using h

private theorem coact_equivariant (L : TorusOperation k n D) (L' : TorusOperation k n E)
    (f : D →ₐ[k] E)
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (t : TorusRing k n →ₐ[k] R) (p : E →ₐ[k] R), L.act t (p.comp f) = (L'.act t p).comp f) :
    L.weights.Respects L'.weights f := by
  intro m b hb
  have hh : (MonoidAlgebra.mapAlgHom (CharacterLattice n) f).comp L.coact = L'.coact.comp f := by
    rw [TorusOperation.coact, L.natural, mapAlgHom_torus, mapAlgHom_base]
    exact hf _ torusIn MonoidAlgebra.singleOneAlgHom
  have h := DFunLike.congr_fun hh b
  change L.coact b = MonoidAlgebra.single m b at hb
  change (MonoidAlgebra.mapAlgHom _ f) (L.coact b) = L'.coact (f b) at h
  rw [hb, MonoidAlgebra.mapAlgHom_single] at h
  exact h.symm

private theorem equivariant_of_coact (L : TorusOperation k n D) (L' : TorusOperation k n E)
    (f : D →ₐ[k] E) (hf : L.weights.Respects L'.weights f)
    (t : TorusRing k n →ₐ[k] R) (p : E →ₐ[k] R) :
    L.act t (p.comp f) = (L'.act t p).comp f := by
  have he : pointEval t (p.comp f) =
      (pointEval t p).comp (MonoidAlgebra.mapAlgHom (CharacterLattice n) f) := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      simp [eval_single, MonoidAlgebra.mapAlgHom_single]
    · rw [AlgHom.comp_assoc, mapAlgHom_base, ← AlgHom.comp_assoc, eval_base, eval_base]
  have h := L.weights.respects_coact L'.weights f hf
  change L'.coact.comp f = (MonoidAlgebra.mapAlgHom _ f).comp L.coact at h
  rw [← L.eval_coact, ← L'.eval_coact, he, AlgHom.comp_assoc, ← h, ← AlgHom.comp_assoc]

end Actions
section GradedQuotients

variable {k : Type u} [Field k] {M : Type} [CommGroup M]
variable {D : Type u} [CommRing D] [Algebra k D]

private def Weights.stable (W : Weights k M D) (I : Ideal D) : Prop :=
  I.map W.coact.toRingHom ≤ I.map (algebraMap D (MonoidAlgebra D M))

private theorem Weights.stable_pow (W : Weights k M D) {I : Ideal D}
    (h : W.stable I) (j : ℕ) : W.stable (I ^ j) := by
  unfold Weights.stable at *
  rw [Ideal.map_pow, Ideal.map_pow]
  exact pow_le_pow_left' h j

private noncomputable def Weights.descendMap (W : Weights k M D) (I : Ideal D)
    (h : W.stable I) : D ⧸ I →ₐ[k] MonoidAlgebra (D ⧸ I) M :=
  Ideal.Quotient.liftₐ I ((MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ k I)).comp W.coact) (by
    intro x hx
    let q := Ideal.Quotient.mkₐ k I
    have hh : I.map (algebraMap D (MonoidAlgebra D M)) ≤
        RingHom.ker (MonoidAlgebra.mapAlgHom M q).toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      have hz' : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      change (MonoidAlgebra.mapAlgHom M q) (MonoidAlgebra.single 1 z) = 0
      rw [MonoidAlgebra.mapAlgHom_single, hz', MonoidAlgebra.single_zero]
    exact hh (h (Ideal.mem_map_of_mem W.coact.toRingHom hx)))

private theorem Weights.descendMap_mk (W : Weights k M D) (I : Ideal D) (h : W.stable I) (b : D) :
    W.descendMap I h (Ideal.Quotient.mkₐ k I b) =
      MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ k I) (W.coact b) := rfl

private noncomputable def Weights.quotient (W : Weights k M D) (I : Ideal D) (h : W.stable I) :
    Weights k M (D ⧸ I) where
  coact := W.descendMap I h
  sum_parts := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    change ((W.descendMap I h (Ideal.Quotient.mkₐ k I b)).coeff.sum fun _ z => z) =
      Ideal.Quotient.mkₐ k I b
    rw [W.descendMap_mk]
    change (Finsupp.mapRange (Ideal.Quotient.mkₐ k I) (map_zero _) (W.coact b).coeff).sum
      (fun _ z => z) = Ideal.Quotient.mkₐ k I b
    rw [Finsupp.sum_mapRange_index (fun _ => rfl), ← map_finsuppSum, W.sum_parts]
  part_pure := by
    intro x m
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    let q := Ideal.Quotient.mkₐ k I
    change W.descendMap I h ((W.descendMap I h (q b)).coeff m) =
      MonoidAlgebra.single m ((W.descendMap I h (q b)).coeff m)
    rw [W.descendMap_mk, MonoidAlgebra.coeff_mapAlgHom,
      W.descendMap_mk, W.part_pure, MonoidAlgebra.mapAlgHom_single]

private theorem Weights.respects_mk (W : Weights k M D) (I : Ideal D) (h : W.stable I) :
    W.Respects (W.quotient I h) (Ideal.Quotient.mkₐ k I) := by
  intro m b hb
  change W.descendMap I h (Ideal.Quotient.mkₐ k I b) =
    MonoidAlgebra.single m (Ideal.Quotient.mkₐ k I b)
  rw [W.descendMap_mk, hb, MonoidAlgebra.mapAlgHom_single]

private theorem Weights.respects_factor (W : Weights k M D) {I J : Ideal D}
    (hi : W.stable I) (hj : W.stable J) (hIJ : I ≤ J) :
    (W.quotient I hi).Respects (W.quotient J hj) (Ideal.Quotient.factorₐ k hIJ) := by
  intro m x hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  let q := Ideal.Quotient.mkₐ k I
  let q' := Ideal.Quotient.mkₐ k J
  let f := Ideal.Quotient.factorₐ k hIJ
  change W.descendMap I hi (q b) = MonoidAlgebra.single m (q b) at hx
  change W.descendMap J hj (q' b) = MonoidAlgebra.single m (q' b)
  have hc : MonoidAlgebra.mapAlgHom M f (W.descendMap I hi (q b)) =
      W.descendMap J hj (q' b) := by
    rw [W.descendMap_mk, W.descendMap_mk]
    ext m
    simp only [MonoidAlgebra.coeff_mapAlgHom]
    rfl
  rw [← hc, hx, MonoidAlgebra.mapAlgHom_single]
  rfl

end GradedQuotients

section ToricBase

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}

private noncomputable def baseOperation :
    TorusOperation k n (MonoidAlgebra k S) where
  act := toricAction
  natural := by
    intro R Q _ _ _ _ f t p
    apply monomial_ext
    intro m
    change f (toricAction t p (MonoidAlgebra.of k S m)) = _
    rw [toric_monomial, toric_monomial, map_mul]
    rfl
  unit := by
    intro R _ _ p
    apply monomial_ext
    intro m
    rw [toric_monomial, torus_one_monomial, one_mul]
  mul := by
    intro R _ _ t t' p
    apply monomial_ext
    intro m
    rw [toric_monomial, torus_mul_monomial, toric_monomial, toric_monomial, mul_assoc]

private theorem basePart_monomial (s : S) :
    (baseOperation (k := k) (S := S)).weights.Pure s.val (MonoidAlgebra.of k S s) := by
  change toricAction torusIn MonoidAlgebra.singleOneAlgHom (MonoidAlgebra.of k S s) =
    MonoidAlgebra.single s.val (MonoidAlgebra.of k S s)
  rw [toric_monomial]
  simp [torusIn, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

private noncomputable def orbitIdeal (k : Type u) [Field k]
    {n : ℕ} (S : Submonoid (CharacterLattice n)) : Ideal (MonoidAlgebra k S) :=
  Ideal.span (MonoidAlgebra.of k S '' {m : S | ¬ IsUnit m})

private theorem orbitIdeal_proper (k : Type u) [Field k]
    {n : ℕ} (S : Submonoid (CharacterLattice n)) : orbitIdeal k S ≠ ⊤ := by
  have h : orbitIdeal k S ≤ RingHom.ker (origin k S).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    change ¬ IsUnit m at hm
    change origin k S (MonoidAlgebra.of k S m) = 0
    simp [origin, unitProjection, hm]
  intro hh
  exact RingHom.ker_ne_top (origin k S).toRingHom (top_le_iff.mp (hh ▸ h))

private theorem orbitIdeal_stable :
    (baseOperation (k := k) (S := S)).weights.stable (orbitIdeal k S) := by
  unfold Weights.stable
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  let W := (baseOperation (k := k) (S := S)).weights
  change W.coact (MonoidAlgebra.of k S s) ∈
    (orbitIdeal k S).map (algebraMap (MonoidAlgebra k S) (MonoidAlgebra (MonoidAlgebra k S) (CharacterLattice n)))
  rw [show W.coact (MonoidAlgebra.of k S s) =
      MonoidAlgebra.single s.val (MonoidAlgebra.of k S s) from basePart_monomial s]
  rw [show MonoidAlgebra.single s.val (MonoidAlgebra.of k S s) =
      MonoidAlgebra.of (MonoidAlgebra k S) (CharacterLattice n) s.val *
      algebraMap (MonoidAlgebra k S) _ (MonoidAlgebra.of k S s) from by
    change _ = MonoidAlgebra.single s.val 1 * MonoidAlgebra.single 1 _
    simp [MonoidAlgebra.single_mul_single]]
  apply Ideal.mul_mem_left
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨s, hs, rfl⟩)

private theorem orbitIdeal_retract :
    (Ideal.Quotient.mkₐ k (orbitIdeal k S)).comp (orbitRetract k S) =
      Ideal.Quotient.mkₐ k (orbitIdeal k S) := by
  classical
  apply monomial_ext
  intro m
  by_cases hm : IsUnit m
  · simp [orbitRetract, unitProjection, hm]
  · have hz : Ideal.Quotient.mkₐ k (orbitIdeal k S) (MonoidAlgebra.of k S m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨m, hm, rfl⟩)
    rw [AlgHom.comp_apply, hz]
    simp [orbitRetract, unitProjection, hm]

end ToricBase
section Twist

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}
variable {C B R : Type u} [CommRing C] [CommRing B] [CommRing R]
variable [HopfAlgebra k C] [Algebra k B] [Algebra k R]
variable [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]
variable (a : BundleActions (k := k) (n := n) (B := B) (C := C))

private noncomputable def torusInverse : TorusRing k n →ₐ[k] TorusRing k n :=
  MonoidAlgebra.mapDomainAlgHom k k
    { toFun := Inv.inv, map_one' := inv_one, map_mul' := fun _ _ => mul_inv _ _ }

private theorem torusInverse_monomial (m : CharacterLattice n) :
    torusInverse (MonoidAlgebra.of k _ m) = MonoidAlgebra.of k _ m⁻¹ := by
  simp [torusInverse, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply]

private theorem torusInverse_one : (pointOne : TorusRing k n →ₐ[k] R).comp torusInverse =
    pointOne := by
  apply monomial_ext
  intro m
  simp only [AlgHom.comp_apply, torusInverse_monomial, torus_one_monomial]

private theorem torusInverse_mul (t t' : TorusRing k n →ₐ[k] R) :
    (pointMul t t').comp torusInverse =
      pointMul (t'.comp torusInverse) (t.comp torusInverse) := by
  apply monomial_ext
  intro m
  simp only [AlgHom.comp_apply, torusInverse_monomial, torus_mul_monomial]
  exact mul_comm _ _

private theorem torus_cancel (t : TorusRing k n →ₐ[k] R) :
    pointMul (t.comp torusInverse) t = pointOne ∧
      pointMul t (t.comp torusInverse) = pointOne := by
  constructor <;> apply monomial_ext <;> intro m <;>
    simp only [torus_mul_monomial, AlgHom.comp_apply, torusInverse_monomial, torus_one_monomial,
      ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one]

private theorem pointOne_bialg (φ : BialgHom k C (TorusRing k n)) :
    (pointOne : TorusRing k n →ₐ[k] R).comp φ.toAlgHom = pointOne := by
  unfold pointOne
  rw [AlgHom.comp_assoc, BialgHom.counitAlgHom_comp]

private theorem pointMul_bialg (φ : BialgHom k C (TorusRing k n))
    (t t' : TorusRing k n →ₐ[k] R) :
    (pointMul t t').comp φ.toAlgHom = pointMul (t.comp φ.toAlgHom) (t'.comp φ.toAlgHom) := by
  have hp : (pairPoints t t').comp (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom) =
      pairPoints (t.comp φ.toAlgHom) (t'.comp φ.toAlgHom) := by
    apply Algebra.TensorProduct.ext
    · ext z
      simp [pairPoints]
    · ext z
      simp [pairPoints]
  unfold pointMul
  rw [AlgHom.comp_assoc, ← BialgHom.map_comp_comulAlgHom, ← AlgHom.comp_assoc, hp]

-- Compensating the left action by right multiplication makes the orbit section equivariant.
private noncomputable def twistedOperation (hp : a.IsToricPrincipal (S := S))
    (φ : BialgHom k C (TorusRing k n)) : TorusOperation k n B where
  act := fun t p => a.right (a.left t p) ((t.comp torusInverse).comp φ.toAlgHom)
  natural := by
    intro R Q _ _ _ _ f t p
    rw [right_comp, left_comp, ← AlgHom.comp_assoc f (t.comp torusInverse),
      ← AlgHom.comp_assoc f t]
  unit := by
    intro R _ _ p
    obtain ⟨hl, _, hr, _⟩ := hp.2.2 R pointOne pointOne p p pointOne pointOne
    rw [hl, torusInverse_one, pointOne_bialg, hr]
  mul := by
    intro R _ _ t t' p
    let g := (t.comp torusInverse).comp φ.toAlgHom
    let g' := (t'.comp torusInverse).comp φ.toAlgHom
    have hl := (hp.2.2 R t t' p p g g').2.1
    have hr := (hp.2.2 R t t' (a.left t (a.left t' p)) p g' g).2.2.2.1
    have hc := (hp.2.2 R t t' (a.left t' p) p g' g).2.2.2.2.1
    rw [hl, torusInverse_mul, pointMul_bialg, hr, hc]

private theorem twisted_iff (hp : a.IsToricPrincipal (S := S))
    (φ : BialgHom k C (TorusRing k n)) (t : TorusRing k n →ₐ[k] R) (p q : B →ₐ[k] R) :
    (twistedOperation a hp φ).act t p = q ↔
      a.left t p = a.right q (t.comp φ.toAlgHom) := by
  let g := t.comp φ.toAlgHom
  let gi := (t.comp torusInverse).comp φ.toAlgHom
  have hg : pointMul gi g = pointOne := by
    rw [← pointMul_bialg, (torus_cancel t).1, pointOne_bialg]
  have hgi : pointMul g gi = pointOne := by
    rw [← pointMul_bialg, (torus_cancel t).2, pointOne_bialg]
  have cancel (r : B →ₐ[k] R) (x y : C →ₐ[k] R) (h : pointMul x y = pointOne) :
      a.right (a.right r x) y = r := by
    obtain ⟨_, _, hr, hm, _⟩ := hp.2.2 R t t r r x y
    rw [← hm, h, hr]
  change a.right (a.left t p) gi = q ↔ a.left t p = a.right q g
  constructor
  · intro h
    rw [← h, cancel _ _ _ hg]
  · intro h
    rw [h, cancel _ _ _ hgi]

private theorem twisted_proj (hp : a.IsToricPrincipal (S := S))
    (φ : BialgHom k C (TorusRing k n)) (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) :
    bundleProjection (S := S) ((twistedOperation a hp φ).act t p) =
      toricAction t (bundleProjection (S := S) p) := by
  let g := (t.comp torusInverse).comp φ.toAlgHom
  change bundleProjection (S := S) (a.right (a.left t p) g) = _
  rw [(hp.2.2 R t t (a.left t p) p g g).2.2.2.2.2.2.1,
    (hp.2.2 R t t p p g g).2.2.2.2.2.1]

end Twist
section Tower

variable {k : Type u} [Field k] {M : Type} [CommGroup M]
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable [Algebra A B] [IsScalarTower k A B]

private theorem Weights.lift_tower (W : Weights k M A) (V : Weights k M B)
    [Algebra.FormallySmooth A B] (hα : W.Respects V (IsScalarTower.toAlgHom k A B))
    (I : Ideal A) (hI : W.stable I)
    (f₀ : B →ₐ[A] A ⧸ I ^ (0 + 1))
    (hf₀ : V.Respects (W.quotient _ (W.stable_pow hI _)) (f₀.restrictScalars k)) :
    ∃ f : ∀ j : ℕ, B →ₐ[A] A ⧸ I ^ (j + 1),
      f 0 = f₀ ∧
      (∀ j, V.Respects (W.quotient _ (W.stable_pow hI _)) ((f j).restrictScalars k)) ∧
      ∀ j, (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ j.le_succ))).comp
        (f (j + 1)) = f j := by
  let J (j : ℕ) := I ^ (j + 1)
  let U (j : ℕ) := W.quotient (J j) (W.stable_pow hI _)
  let q (j : ℕ) := Ideal.Quotient.mkₐ k (J j)
  have hle (j : ℕ) : J (j + 1) ≤ J j :=
    Ideal.pow_le_pow_right (Nat.succ_le_succ j.le_succ)
  let π (j : ℕ) : A ⧸ J (j + 1) →ₐ[A] A ⧸ J j := Ideal.Quotient.factorₐ A (hle j)
  have hπ (j : ℕ) : (U (j + 1)).Respects (U j) ((π j).restrictScalars k) :=
    W.respects_factor (W.stable_pow hI _) (W.stable_pow hI _) (hle j)
  have hker (j : ℕ) (x y : A ⧸ J (j + 1)) (hx : π j x = 0) (hy : π j y = 0) : x * y = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx' : x ∈ J j := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hy' : y ∈ J j := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show J j * J j ≤ J (j + 1) from by
      unfold J
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega))
    exact Ideal.mul_mem_mul hx' hy'
  have hnil (j : ℕ) : IsNilpotent (RingHom.ker (π j).toRingHom) := by
    use 2
    rw [pow_two]
    apply le_bot_iff.mp
    exact Ideal.mul_le.mpr (fun x hx y hy => by
      rw [Ideal.mem_bot]
      exact hker j x y hx hy)
  let F (j : ℕ) := {f : B →ₐ[A] A ⧸ J j // V.Respects (U j) (f.restrictScalars k)}
  have step (j : ℕ) (p : F j) : ∃ z : F (j + 1), (π j).comp z.val = p.val := by
    -- Formal smoothness gives a lift. Projection onto the matching weights preserves
    -- multiplication because products of errors in the kernel vanish.
    let f := Algebra.FormallySmooth.liftOfSurjective p.val (π j)
      (Ideal.Quotient.factor_surjective (hle j)) (hnil j)
    have hf : (π j).comp f = p.val := Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
    have hf' : ((π j).restrictScalars k).comp (f.restrictScalars k) = p.val.restrictScalars k :=
      congrArg (AlgHom.restrictScalars k) hf
    obtain ⟨g, hg, hcomp, hpure⟩ := V.average_lift _ _ _ (hπ j)
      (f.restrictScalars k) (hf'.symm ▸ p.property) (hker j)
    have hbase (x : A) : g (IsScalarTower.toAlgHom k A B x) = q (j + 1) x := by
      apply W.induction (b := x)
      · simp
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro m x hx
        rw [hpure m _ (hα m x hx)]
        change (U (j + 1)).part m (f (algebraMap A B x)) = q (j + 1) x
        rw [f.commutes]
        exact (U (j + 1)).part_eq (W.respects_mk _ (W.stable_pow hI _) m x hx)
    let gA : B →ₐ[A] A ⧸ J (j + 1) := { g.toRingHom with commutes' := hbase }
    refine ⟨⟨gA, hg⟩, ?_⟩
    ext b
    exact DFunLike.congr_fun (hcomp.trans hf') b
  let f : ∀ j, F j := fun j => Nat.rec ⟨f₀, hf₀⟩ (fun i p => (step i p).choose) j
  refine ⟨fun j => (f j).val, rfl, fun j => (f j).property, ?_⟩
  intro j
  exact (step j (f j)).choose_spec

private theorem Weights.algebraize_tower (W : Weights k M A) (V : Weights k M B)
    (I : Ideal A) (hI : W.stable I)
    (f : ∀ j : ℕ, B →ₐ[A] A ⧸ I ^ (j + 1))
    (hf : ∀ j, V.Respects (W.quotient _ (W.stable_pow hI _)) ((f j).restrictScalars k))
    (hc : ∀ j, (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ j.le_succ))).comp
      (f (j + 1)) = f j)
    (hsep : ∀ x y : A, (∀ j : ℕ, Ideal.Quotient.mk (I ^ (j + 1)) x =
      Ideal.Quotient.mk (I ^ (j + 1)) y) → x = y)
    (hWt : ∀ m, ∃ N : ℕ, ∀ x y, W.Pure m x → W.Pure m y →
      Ideal.Quotient.mk (I ^ (N + 1)) x = Ideal.Quotient.mk (I ^ (N + 1)) y → x = y) :
    ∃ s : B →ₐ[A] A, V.Respects W (s.restrictScalars k) ∧
      ∀ b j, Ideal.Quotient.mk (I ^ (j + 1)) (s b) = f j b := by
  let J (j : ℕ) := I ^ (j + 1)
  let U (j : ℕ) := W.quotient (J j) (W.stable_pow hI _)
  let q (j : ℕ) := Ideal.Quotient.mkₐ k (J j)
  have hle : Antitone J := fun i j hij => Ideal.pow_le_pow_right (Nat.succ_le_succ hij)
  have hcompat (b : B) {i j : ℕ} (hij : i ≤ j) :
      f i b = Ideal.Quotient.factor (hle hij) (f j b) :=
    Ideal.Quotient.eq_factor_of_eq_factor_succ hle (fun j => f j b)
      (fun j => (DFunLike.congr_fun (hc j) b).symm) hij
  have hPure (m : M) (b : B) (hb : V.Pure m b) :
      ∃ x : A, W.Pure m x ∧ ∀ j, q j x = f j b := by
    have rep (j : ℕ) : ∃ x : A, W.Pure m x ∧ q j x = f j b := by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f j b)
      refine ⟨W.part m x, W.part_isPure m x, ?_⟩
      rw [← W.respects_part (U j) (q j) (W.respects_mk _ (W.stable_pow hI _))]
      change (U j).part m (Ideal.Quotient.mk (J j) x) = _
      rw [hx]
      exact (U j).part_eq (hf j m b hb)
    obtain ⟨N, hN⟩ := hWt m
    obtain ⟨x, hx, hq⟩ := rep N
    -- The quotient at stage N already distinguishes all elements of weight m.
    refine ⟨x, hx, fun j => ?_⟩
    rcases le_total j N with h | h
    · rw [hcompat b h, ← hq]
      rfl
    · obtain ⟨y, hy, hqy⟩ := rep j
      have he : x = y := hN _ _ hx hy (by
        change q N x = q N y
        rw [hq, hcompat b h, ← hqy]
        rfl)
      exact he.symm ▸ hqy
  have hex (b : B) : ∃ x : A, ∀ j, q j x = f j b := by
    -- Every element is a finite sum of its weight components.
    apply V.induction (b := b)
    · exact ⟨0, by simp⟩
    · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, fun j => by simp only [map_add, ha, hb]⟩
    · intro m b hb
      obtain ⟨x, _, hx⟩ := hPure m b hb
      exact ⟨x, hx⟩
  let s (b : B) := (hex b).choose
  have hs (b : B) (j : ℕ) : q j (s b) = f j b := (hex b).choose_spec j
  let sA : B →ₐ[A] A :=
    { toFun := s
      map_one' := hsep _ _ (fun j => by change q j (s 1) = q j 1; simp [hs])
      map_zero' := hsep _ _ (fun j => by change q j (s 0) = q j 0; simp [hs])
      map_add' := fun x y => hsep _ _ (fun j => by
        change q j (s (x + y)) = q j (s x + s y)
        simp only [hs, map_add])
      map_mul' := fun x y => hsep _ _ (fun j => by
        change q j (s (x * y)) = q j (s x * s y)
        simp only [hs, map_mul])
      commutes' := fun x => hsep _ _ (fun j => by
        change q j (s (algebraMap A B x)) = q j x
        rw [hs, (f j).commutes]
        rfl) }
  refine ⟨sA, ?_, hs⟩
  intro m b hb
  obtain ⟨x, hx, hq⟩ := hPure m b hb
  change W.Pure m (s b)
  rwa [hsep (s b) x (fun j => (hs b j).trans (hq j).symm)]

end Tower
section ToricLift

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}

private theorem toric_part_coeff (m : CharacterLattice n) (s : S) (x : MonoidAlgebra k S) :
    (((baseOperation (k := k) (S := S)).weights.part m) x).coeff s =
      if s.val = m then x.coeff s else 0 := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    by_cases h : s.val = m <;> simp [h, hx, hy]
  | single t r =>
    let W := (baseOperation (k := k) (S := S)).weights
    have ht := basePart_monomial (k := k) t
    have hs : MonoidAlgebra.single t r = r • MonoidAlgebra.of k S t := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
    change (W.part m (MonoidAlgebra.single t r)).coeff s = _
    rw [hs, map_smul, W.part_apply, ht]
    by_cases hst : s = t
    · subst s
      by_cases htm : t.val = m <;>
        simp [htm, Ne.symm, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    · by_cases htm : t.val = m <;>
        simp [htm, Ne.symm, hst, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]

private theorem toric_separated (hS : IsToricMonoid S) (x y : MonoidAlgebra k S)
    (h : ∀ j : ℕ, Ideal.Quotient.mk (orbitIdeal k S ^ (j + 1)) x =
      Ideal.Quotient.mk (orbitIdeal k S ^ (j + 1)) y) : x = y := by
  letI : Monoid.FG S := (Monoid.fg_iff_submonoid_fg S).mpr hS.1
  letI : IsNoetherianRing (MonoidAlgebra k S) := Algebra.FiniteType.isNoetherianRing k _
  letI : UniqueSums (Fin n → ℤ) := UniqueSums.instForall _
  letI : UniqueProds S := UniqueProds.of_injective_mulHom S.subtype.toMulHom
    Subtype.val_injective (inferInstance : UniqueProds (CharacterLattice n))
  have hh := Ideal.iInf_pow_eq_bot_of_isDomain (orbitIdeal k S) (orbitIdeal_proper k S)
  have hz : x - y ∈ ⨅ j : ℕ, orbitIdeal k S ^ j := by
    apply Ideal.mem_iInf.mpr
    intro j
    cases j with
    | zero => simp
    | succ j => exact Ideal.Quotient.eq.mp (h j)
  rwa [hh, Ideal.mem_bot, sub_eq_zero] at hz

private theorem toric_weight_separated (hS : IsToricMonoid S) (m : CharacterLattice n) :
    ∃ N : ℕ, ∀ x y : MonoidAlgebra k S,
      (baseOperation (k := k) (S := S)).weights.Pure m x →
      (baseOperation (k := k) (S := S)).weights.Pure m y →
      Ideal.Quotient.mk (orbitIdeal k S ^ (N + 1)) x =
        Ideal.Quotient.mk (orbitIdeal k S ^ (N + 1)) y → x = y := by
  classical
  let W := (baseOperation (k := k) (S := S)).weights
  have hxCoeff (x : MonoidAlgebra k S) (hx : W.Pure m x) (s : S) (hs : s.val ≠ m) :
      x.coeff s = 0 := by
    rw [← W.part_eq hx]
    rw [toric_part_coeff, if_neg hs]
  by_cases hm : m ∈ S
  · let t : S := ⟨m, hm⟩
    let v := MonoidAlgebra.of k S t
    have hv : v ≠ 0 := by simp [v, MonoidAlgebra.of_apply]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, Ideal.Quotient.mk (orbitIdeal k S ^ (N + 1)) v ≠ 0 := by
      by_contra! h
      exact hv (toric_separated hS v 0 (fun j => by rw [map_zero, h j]))
    have hmuls (x : MonoidAlgebra k S) (hx : W.Pure m x) : x = x.coeff t • v := by
      ext s
      by_cases hs : s.val = m
      · have he : s = t := Subtype.ext hs
        subst s
        simp [v, MonoidAlgebra.of_apply]
      · have he : t ≠ s := fun h => hs (congrArg Subtype.val h.symm)
        simp [hxCoeff x hx s hs, v, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, he]
    refine ⟨N, fun x y hx hy hxy => ?_⟩
    let q := Ideal.Quotient.mkₐ k (orbitIdeal k S ^ (N + 1))
    have hq : q x = q y := hxy
    have h₁ : q x = x.coeff t • q v := by
      conv_lhs => rw [hmuls x hx]
      exact map_smul q _ _
    have h₂ : q y = y.coeff t • q v := by
      conv_lhs => rw [hmuls y hy]
      exact map_smul q _ _
    have he : x.coeff t = y.coeff t := smul_left_injective k hN (h₁.symm.trans (hq.trans h₂))
    rw [hmuls x hx, he]
    exact (hmuls y hy).symm
  · refine ⟨0, fun x y hx hy _ => ?_⟩
    ext s
    have hs : s.val ≠ m := fun h => hm (h ▸ s.property)
    rw [hxCoeff x hx s hs, hxCoeff y hy s hs]

variable {C B : Type u} [CommRing C] [CommRing B] [HopfAlgebra k C] [Algebra k B]
variable [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]
variable (a : BundleActions (k := k) (n := n) (B := B) (C := C))

private theorem lift_toric_section (hS : IsToricMonoid S) (hp : a.IsToricPrincipal (S := S))
    (φ : BialgHom k C (TorusRing k n)) (s₀ : B →ₐ[k] MonoidAlgebra k S)
    (hs₀ : s₀.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) = orbitRetract k S)
    (heq₀ : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (t : TorusRing k n →ₐ[k] R) (x : MonoidAlgebra k S →ₐ[k] R),
      a.left t (x.comp s₀) = a.right ((toricAction t x).comp s₀) (t.comp φ.toAlgHom)) :
    ∃ s : B →ₐ[k] MonoidAlgebra k S,
      s.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B) =
        AlgHom.id k (MonoidAlgebra k S) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R]
        (t : TorusRing k n →ₐ[k] R) (x : MonoidAlgebra k S →ₐ[k] R),
        a.left t (x.comp s) = a.right ((toricAction t x).comp s) (t.comp φ.toAlgHom) := by
  let A := MonoidAlgebra k S
  let α := IsScalarTower.toAlgHom k A B
  let L := baseOperation (k := k) (S := S)
  let L' := twistedOperation a hp φ
  let W := L.weights
  let V := L'.weights
  let I := orbitIdeal k S
  have hI : W.stable I := orbitIdeal_stable
  letI : Algebra.Smooth A B := hp.1
  have hα : W.Respects V α := coact_equivariant L L' α (fun R _ _ t p =>
    (twisted_proj a hp φ t p).symm)
  have h₀ : V.Respects W s₀ := coact_equivariant L' L s₀ (fun R _ _ t x =>
    (twisted_iff a hp φ t (x.comp s₀) ((toricAction t x).comp s₀)).mpr (heq₀ R t x))
  have hpow : I ^ ((0 : ℕ) + 1) = I := pow_one I
  let q := Ideal.Quotient.mkₐ k (I ^ ((0 : ℕ) + 1))
  have hq : q.comp (orbitRetract k S) = q := by
    unfold q
    rw [hpow]
    exact orbitIdeal_retract
  let f₀ : B →ₐ[A] A ⧸ I ^ ((0 : ℕ) + 1) :=
    { (q.comp s₀).toRingHom with
      commutes' := fun x => by
        change ((q.comp s₀).comp α) x = q x
        rw [AlgHom.comp_assoc, hs₀, hq] }
  have hf₀ : V.Respects (W.quotient _ (W.stable_pow hI _)) (f₀.restrictScalars k) :=
    fun m b hb => W.respects_mk _ (W.stable_pow hI _) m _ (h₀ m b hb)
  obtain ⟨f, _, hf, hc⟩ := W.lift_tower V hα I hI f₀ hf₀
  obtain ⟨s, hgs, _⟩ := W.algebraize_tower V I hI f hf hc (toric_separated hS)
    (toric_weight_separated hS)
  refine ⟨s.restrictScalars k, AlgHom.ext s.commutes, ?_⟩
  intro R _ _ t x
  exact (twisted_iff a hp φ t (x.comp (s.restrictScalars k))
    ((toricAction t x).comp (s.restrictScalars k))).mp
      (equivariant_of_coact L' L (s.restrictScalars k) hgs t x)

end ToricLift

theorem OMA.solution : type_of% @OMA.S_mo_298140.main := by
  intro k _ _ _ n S C B _ _ _ _ _ _ _ a hS hp
  obtain ⟨φ, s₀, hs₀, heq₀⟩ := orbitSection a hS hp
  obtain ⟨s, hs, heq⟩ := lift_toric_section a hS hp φ s₀ hs₀ heq₀
  obtain ⟨e, he, hactions⟩ := productOfSection a hp φ s hs heq
  exact ⟨φ, e, he, hactions⟩

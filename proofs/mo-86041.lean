import OMAStatements.S_mo_86041

-- The crux is that for every field k of characteristic two, every k-scheme
-- b : B ⟶ Spec k, and every f : B ⟶ A¹_k over Spec k, the square-root cover of f
-- is a torsor under the pullback along b of the kernel of squaring on the
-- additive line. For every Z over B and every two Z-points of the cover, a
-- unique Z-point of this kernel acts from the first point to the second.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped Polynomial MonObj

namespace Counter86041
universe u
noncomputable section

variable {k : Type u} [Field k]

abbrev S (k : Type u) [Field k] := Spec (CommRingCat.of k)
abbrev A (k : Type u) [Field k] := Spec (CommRingCat.of k[X])

def ar : A k ⟶ S k := Spec.map (CommRingCat.ofHom Polynomial.C)

def globalMap {T : Scheme.{u}} {R : CommRingCat.{u}} (f : T ⟶ Spec R) :
    R ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

lemma globalMap_inj {T : Scheme.{u}} {R : CommRingCat.{u}} {f g : T ⟶ Spec R}
    (h : globalMap f = globalMap g) : f = g := by
  obtain ⟨φ, rfl⟩ := (ΓSpec.adjunction.homEquiv T (Opposite.op R)).surjective f
  obtain ⟨ψ, rfl⟩ := (ΓSpec.adjunction.homEquiv T (Opposite.op R)).surjective g
  have hφ : globalMap ((ΓSpec.adjunction.homEquiv T (Opposite.op R)) φ) = φ.unop :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ.unop
  have hψ : globalMap ((ΓSpec.adjunction.homEquiv T (Opposite.op R)) ψ) = ψ.unop :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv ψ.unop
  rw [hφ, hψ] at h
  exact congrArg _ (Quiver.Hom.unop_inj h)

@[simp] lemma globalMap_ofMap {T : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(T, ⊤)) :
    globalMap ((ΓSpec.adjunction.homEquiv T (Opposite.op R)) φ.op) = φ :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ

@[simp] lemma globalMap_map {R R' : CommRingCat.{u}} (f : R ⟶ R') :
    globalMap (Spec.map f) = f ≫ (Scheme.ΓSpecIso R').inv := by
  exact (Scheme.ΓSpecIso_inv_naturality f).symm

lemma globalMap_precomp {T U : Scheme.{u}} {R : CommRingCat.{u}}
    (f : T ⟶ U) (g : U ⟶ Spec R) :
    globalMap (f ≫ g) = globalMap g ≫ f.appTop := by
  simp [globalMap, Scheme.Hom.comp_appTop, Category.assoc]

lemma globalMap_postcomp {T : Scheme.{u}} {R R' : CommRingCat.{u}}
    (f : T ⟶ Spec R') (g : R ⟶ R') :
    globalMap (f ≫ Spec.map g) = g ≫ globalMap f := by
  rw [globalMap_precomp, globalMap_map, Category.assoc]
  rfl

def point {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) : T ⟶ A k :=
  (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of k[X])))
    (CommRingCat.ofHom (Polynomial.eval₂RingHom (globalMap b).hom x)).op

def coord {T : Scheme.{u}} (f : T ⟶ A k) : Γ(T, ⊤) :=
  globalMap f Polynomial.X

@[simp] lemma point_over {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) :
    point b x ≫ ar = b := by
  apply globalMap_inj
  rw [ar, globalMap_postcomp, point, globalMap_ofMap]
  ext a
  exact Polynomial.eval₂_C _ _

@[simp] lemma coord_point {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) :
    coord (point b x) = x := by
  rw [coord, point, globalMap_ofMap]
  exact Polynomial.eval₂_X _ _

lemma coord_precomp {T U : Scheme.{u}} (f : T ⟶ U) (g : U ⟶ A k) :
    coord (f ≫ g) = f.appTop (coord g) := by
  rw [coord, globalMap_precomp]
  rfl

lemma point_ext {T : Scheme.{u}} {f g : T ⟶ A k}
    (h : f ≫ ar = g ≫ ar) (hx : coord f = coord g) : f = g := by
  apply globalMap_inj
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · have H := congrArg globalMap h
    rw [ar, globalMap_postcomp, globalMap_postcomp] at H
    intro a
    exact congrArg (fun φ : CommRingCat.of k ⟶ Γ(T, ⊤) => φ a) H
  · exact hx

def expandHom (k : Type u) [Field k] : CommRingCat.of k[X] ⟶ CommRingCat.of k[X] :=
  CommRingCat.ofHom (Polynomial.expand k 2).toRingHom

def sq : A k ⟶ A k := Spec.map (expandHom k)

@[simp] lemma sq_over : sq (k := k) ≫ ar = ar := by
  rw [sq, ar, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext1 a
  exact Polynomial.expand_C (R := k) 2 a

@[simp] lemma coord_sq {T : Scheme.{u}} (f : T ⟶ A k) :
    coord (f ≫ sq) = coord f ^ 2 := by
  unfold coord sq
  rw [globalMap_postcomp]
  change (globalMap f) (Polynomial.expand k 2 Polynomial.X) = _
  rw [Polynomial.expand_X, map_pow]

lemma comp_point {T U : Scheme.{u}} (f : T ⟶ U) (b : U ⟶ S k) (x : Γ(U, ⊤)) :
    f ≫ point b x = point (f ≫ b) (f.appTop x) := by
  apply point_ext
  · simp
  · simp [coord_precomp]

@[simp] lemma coord_id (k : Type u) [Field k] :
    coord (𝟙 (A k)) = (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv Polynomial.X := by
  simp [coord, globalMap]

lemma line_smooth : Smooth (ar (k := k)) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap k k[X]).Smooth
  apply RingHom.smooth_algebraMap.mpr
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

lemma no_square_coord (z : Γ(A k, ⊤)) : z ^ 2 ≠ coord (𝟙 (A k)) := by
  intro h
  have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of k[X])).hom h
  have ht : ((Scheme.ΓSpecIso (CommRingCat.of k[X])).hom z : k[X]) ^ 2 =
       Polynomial.X := by simpa using h'
  have hd := congrArg Polynomial.natDegree ht
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
  omega

lemma square_add {T : Scheme.{u}} [CharP k 2] (b : T ⟶ S k) (x y : Γ(T, ⊤)) :
    (x + y)^2 = x^2 + y^2 := by
  have h : (2 : Γ(T, ⊤)) = 0 := by
    have h' : (2 : k) = 0 := CharP.cast_eq_zero k 2
    change (2 : Γ(T, ⊤)) = 0
    rw [← map_ofNat (globalMap b).hom 2, h', map_zero]
  calc
    (x + y)^2 = x^2 + y^2 + 2 * x * y := by ring
    _ = _ := by rw [h]; simp

open OMA.S_mo_86041
open MonoidalLeftAction

-- The points of this pullback are the square roots of the pulled-back coordinate.
section Roots

variable {B : Scheme.{u}} (f : B ⟶ A k)

abbrev roots : Over B := Over.mk (pullback.snd sq f)

def rootVal {Z : Over B} (v : Z ⟶ roots f) : Γ(Z.left, ⊤) :=
  coord (v.left ≫ pullback.fst sq f)

lemma rootVal_comp {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ roots f) :
    rootVal f (v ≫ w) = v.left.appTop (rootVal f w) := by
  simp only [rootVal, Over.comp_left, Category.assoc, coord_precomp]

lemma rootVal_sq {Z : Over B} (v : Z ⟶ roots f) :
    rootVal f v ^ 2 = coord (Z.hom ≫ f) := by
  rw [rootVal, ← coord_sq, Category.assoc, pullback.condition, ← Category.assoc]
  rw [show v.left ≫ pullback.snd sq f = Z.hom from v.w]

lemma rootOver {Z : Over B} (v : Z ⟶ roots f) :
    (v.left ≫ pullback.fst sq f) ≫ ar = Z.hom ≫ f ≫ ar := by
  calc
    _ = v.left ≫ pullback.fst sq f ≫ sq ≫ ar := by simp
    _ = v.left ≫ pullback.snd sq f ≫ f ≫ ar := by rw [pullback.condition_assoc]
    _ = _ := by
      rw [← Category.assoc, show v.left ≫ pullback.snd sq f = Z.hom from v.w]

lemma rootExt {Z : Over B} {v w : Z ⟶ roots f}
    (h : rootVal f v = rootVal f w) : v = w := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext _ (v.w.trans w.w.symm)
  exact point_ext ((rootOver f v).trans (rootOver f w).symm) h

def rootLift {Z : Over B} (x : Γ(Z.left, ⊤))
    (hx : x ^ 2 = coord (Z.hom ≫ f)) : Z ⟶ roots f :=
  Over.homMk (pullback.lift (point (Z.hom ≫ f ≫ ar) x) Z.hom (by
    apply point_ext
    · simp
    · simpa only [coord_sq, coord_point] using hx)) (pullback.lift_snd _ _ _)

@[simp] lemma rootVal_rootLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx) :
    rootVal f (rootLift f x hx : Z ⟶ _) = x := by
  unfold rootVal rootLift
  change coord (pullback.lift _ _ _ ≫ _) = x
  rw [pullback.lift_fst, coord_point]

@[simp] lemma rootVal_comp_rootLift {Z W : Over B} (v : Z ⟶ W)
    (x : Γ(W.left, ⊤)) (hx) :
    rootVal f (v ≫ rootLift f x hx) = v.left.appTop x := by
  rw [rootVal_comp, rootVal_rootLift]

end Roots

abbrev zeroPoint (k : Type u) [Field k] : S k ⟶ A k := point (𝟙 _) 0

lemma coord_comp_zero {T : Scheme.{u}} (b : T ⟶ S k) : coord (b ≫ zeroPoint k) = 0 := by
  rw [coord_precomp, coord_point, map_zero]

abbrev K (k : Type u) [Field k] := roots (zeroPoint k)

def kOne : 𝟙_ (Over (S k)) ⟶ K k :=
  rootLift _ 0 (by simp [coord_comp_zero])

def kMul [CharP k 2] : K k ⊗ K k ⟶ K k :=
  rootLift _ (rootVal _ (fst _ _) + rootVal _ (snd _ _)) (by
    rw [square_add ((K k ⊗ K k).hom), rootVal_sq, rootVal_sq, coord_comp_zero]
    simp)

lemma kOne_val {Z : Over (S k)} (v : Z ⟶ 𝟙_ _) :
    rootVal (zeroPoint k) (v ≫ kOne) = 0 := by
  rw [kOne, rootVal_comp_rootLift, map_zero]

lemma kMul_val [CharP k 2] {Z : Over (S k)} (v : Z ⟶ K k ⊗ K k) :
    rootVal (zeroPoint k) (v ≫ kMul) =
      rootVal _ (v ≫ fst _ _) + rootVal _ (v ≫ snd _ _) := by
  simp [kMul, rootVal_comp]

lemma kMul_val_assoc [CharP k 2] {Z W : Over (S k)} (v : Z ⟶ W) (w : W ⟶ K k ⊗ K k) :
    rootVal (zeroPoint k) (v ≫ w ≫ kMul) =
      rootVal _ (v ≫ w ≫ fst _ _) + rootVal _ (v ≫ w ≫ snd _ _) := by
  simpa only [Category.assoc] using kMul_val (v ≫ w)

def kInv : K k ⟶ K k :=
  rootLift _ (-rootVal _ (𝟙 _)) (by rw [even_two.neg_pow, rootVal_sq])

lemma kInv_val {Z : Over (S k)} (v : Z ⟶ K k) :
    rootVal (zeroPoint k) (v ≫ kInv) = -rootVal _ v := by
  rw [kInv, rootVal_comp_rootLift, map_neg, ← rootVal_comp, Category.comp_id]

abbrev kernel (k : Type u) [Field k] [CharP k 2] : Grp (Over (S k)) where
  X := K k
  grp := {
    one := kOne
    mul := kMul
    inv := kInv
    one_mul := by
      apply rootExt (zeroPoint k)
      rw [kMul_val]
      simp [kOne_val, leftUnitor_hom]
    mul_one := by
      apply rootExt (zeroPoint k)
      rw [kMul_val]
      simp [kOne_val, rightUnitor_hom]
    mul_assoc := by
      apply rootExt (zeroPoint k)
      simp [kMul_val, kMul_val_assoc, Category.assoc, add_assoc]
    left_inv := by
      apply rootExt (zeroPoint k)
      rw [kMul_val]
      have h := kInv_val (𝟙 (K k))
      simp only [Category.id_comp] at h
      simp only [lift_fst, lift_snd, h, neg_add_cancel, kOne_val]
    right_inv := by
      apply rootExt (zeroPoint k)
      rw [kMul_val]
      have h := kInv_val (𝟙 (K k))
      simp only [Category.id_comp] at h
      simp only [lift_fst, lift_snd, h, add_neg_cancel, kOne_val] }

section Base

variable {B : Scheme.{u}} (b : B ⟶ S k)

abbrev rebase (Z : Over B) := (Over.map b).obj Z

def proj {Z : Over B} {U : Over (S k)} (v : Z ⟶ (Over.pullback b).obj U) :
    rebase b Z ⟶ U :=
  ((Over.mapPullbackAdj b).homEquiv Z U).symm v

lemma proj_left {Z : Over B} {U : Over (S k)} (v : Z ⟶ (Over.pullback b).obj U) :
    (proj b v).left = v.left ≫ pullback.fst U.hom b := rfl

lemma proj_map {Z : Over B} {U V : Over (S k)} (v : Z ⟶ (Over.pullback b).obj U)
    (h : U ⟶ V) : proj b (v ≫ (Over.pullback b).map h) = proj b v ≫ h := by
  apply Over.OverMorphism.ext
  simp only [proj_left, Over.comp_left, Over.pullback_map_left, Category.assoc]
  rw [pullback.lift_fst]

lemma proj_tensor {Z : Over B} {U V : Over (S k)}
    (v : Z ⟶ (Over.pullback b).obj U ⊗ (Over.pullback b).obj V) :
    proj b (v ≫ Functor.LaxMonoidal.μ (Over.pullback b) U V) =
      lift (proj b (v ≫ fst _ _)) (proj b (v ≫ snd _ _)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, lift_fst, proj_left, Over.fst_left, Category.assoc]
    rw [Over.μ_pullback_left_fst_fst]
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, lift_snd, proj_left, Over.fst_left, Over.snd_left, Category.assoc]
    rw [Over.μ_pullback_left_fst_snd]

variable [CharP k 2]

abbrev H := (baseGroup (kernel k) b).X

def baseVal {Z : Over B} (v : Z ⟶ H b) : Γ(Z.left, ⊤) :=
  rootVal (zeroPoint k) (proj b (U := K k) v)

lemma baseVal_sq {Z : Over B} (v : Z ⟶ H b) : baseVal b v ^ 2 = 0 := by
  rw [baseVal, rootVal_sq, coord_comp_zero]

lemma baseExt {Z : Over B} {v w : Z ⟶ H b} (h : baseVal b v = baseVal b w) :
    v = w :=
  ((Over.mapPullbackAdj b).homEquiv Z (K k)).symm.injective (rootExt (zeroPoint k) h)

def baseLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx : x ^ 2 = 0) : Z ⟶ H b :=
  ((Over.mapPullbackAdj b).homEquiv Z (K k))
    (rootLift (zeroPoint k) x (hx.trans (coord_comp_zero _).symm))

@[simp] lemma baseVal_baseLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx) :
    baseVal b (baseLift b x hx : Z ⟶ H b) = x := by
  simp [baseVal, baseLift, proj]

lemma baseVal_comp {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ H b) :
    baseVal b (v ≫ w) = v.left.appTop (baseVal b w) := by
  unfold baseVal rootVal
  erw [proj_left, proj_left, Over.comp_left]
  simp only [Category.assoc]
  exact coord_precomp v.left _

lemma baseOne_val {Z : Over B} (v : Z ⟶ 𝟙_ _) : baseVal b (v ≫ η[H b]) = 0 := by
  change rootVal (zeroPoint k) (proj b (v ≫
    (Functor.LaxMonoidal.ε (Over.pullback b) ≫ (Over.pullback b).map kOne))) = 0
  rw [← Category.assoc, proj_map, kOne_val]

lemma baseMul_val {Z : Over B} (v : Z ⟶ H b ⊗ H b) :
    baseVal b (v ≫ μ[H b]) = baseVal b (v ≫ fst _ _) + baseVal b (v ≫ snd _ _) := by
  change rootVal (zeroPoint k) (proj b (v ≫
    (Functor.LaxMonoidal.μ (Over.pullback b) (K k) (K k) ≫ (Over.pullback b).map kMul))) = _
  erw [← Category.assoc, proj_map, proj_tensor, kMul_val]
  erw [lift_fst, lift_snd]
  rfl

variable (f : B ⟶ A k)

def actionMap : H b ⊗ roots f ⟶ roots f :=
  rootLift f (baseVal b (fst _ _) + rootVal f (snd _ _)) (by
    rw [square_add ((H b ⊗ roots f).hom ≫ b), baseVal_sq, rootVal_sq, zero_add])

lemma action_val {Z : Over B} (v : Z ⟶ H b ⊗ roots f) :
    rootVal f (v ≫ actionMap b f) =
      baseVal b (v ≫ fst _ _) + rootVal f (v ≫ snd _ _) := by
  simp [actionMap, baseVal_comp, rootVal_comp]

lemma action_val_assoc {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ H b ⊗ roots f) :
    rootVal f (v ≫ w ≫ actionMap b f) =
      baseVal b (v ≫ w ≫ fst _ _) + rootVal f (v ≫ w ≫ snd _ _) := by
  simpa only [Category.assoc] using action_val b f (v ≫ w)

def action : ModObj (H b) (roots f) where
  smul := actionMap b f
  one_smul := by
    apply rootExt f
    rw [action_val]
    simp [baseOne_val, leftUnitor_hom]
  mul_smul := by
    apply rootExt f
    simp [action_val, action_val_assoc, baseMul_val, Category.assoc, add_assoc]

lemma actionST : letI := action b f
    IsIso (ModObj.leftSMul (H b) (roots f)) := by
  letI := action b f
  rw [ModObj.isIso_leftSMul_iff]
  intro Z x y
  have hd : (rootVal f y - rootVal f x) ^ 2 = 0 := by
    have htwo : (2 : Γ(Z.left, ⊤)) = 0 := by
      change (2 : Γ(Z.left, ⊤)) = 0
      have hz : (2 : k) = 0 := CharP.cast_eq_zero k 2
      rw [← map_ofNat (globalMap (Z.hom ≫ b)).hom 2, hz, map_zero]
    rw [sub_eq_add_neg, square_add (Z.hom ≫ b), even_two.neg_pow,
      rootVal_sq, rootVal_sq, ← two_mul, htwo, zero_mul]
  use baseLift b (rootVal f y - rootVal f x) hd
  constructor
  · apply rootExt f
    change rootVal f (lift _ _ ≫ actionMap b f) = _
    rw [action_val]
    simp
  · intro m hm
    apply baseExt b
    have he := congrArg (rootVal f) hm
    change rootVal f (lift _ _ ≫ actionMap b f) = _ at he
    rw [action_val] at he
    simp only [lift_fst, lift_snd, baseVal_baseLift]
    simp only [lift_fst, lift_snd] at he
    exact eq_sub_of_add_eq he

end Base

-- The polynomial ring is generated by 1 and X over its subring of even powers.
instance sqFinite : IsFinite (sq (k := k)) := by
  apply (IsFinite.SpecMap_iff (expandHom k)).mpr
  letI a : Algebra k[X] k[X] := (Polynomial.expand k 2).toRingHom.toAlgebra
  letI : Module k[X] k[X] := @Algebra.toModule _ _ _ _ a
  change Module.Finite k[X] k[X]
  classical
  let gens : Finset k[X] := {1, Polynomial.X}
  let M : Submodule k[X] k[X] := Submodule.span _ (gens : Set k[X])
  have h1 : (1 : k[X]) ∈ M := Submodule.subset_span (by simp [gens])
  have hX : (Polynomial.X : k[X]) ∈ M := Submodule.subset_span (by simp [gens])
  have hp : ∀ n : ℕ, (Polynomial.X : k[X]) ^ n ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using h1
      | succ n =>
        cases n with
        | zero => simpa using hX
        | succ n =>
          have h := M.smul_mem (Polynomial.X : k[X]) (ih n (by omega))
          change Polynomial.expand k 2 Polynomial.X * Polynomial.X ^ n ∈ M at h
          rw [Polynomial.expand_X, ← pow_add, Nat.add_comm] at h
          exact h
  have hmem : ∀ p : k[X], p ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact M.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have h := M.smul_mem (Polynomial.C a) (hp n)
      change Polynomial.expand k 2 (Polynomial.C a) * Polynomial.X ^ n ∈ M at h
      rwa [Polynomial.expand_C] at h
  exact ⟨⟨gens, eq_top_iff.mpr (fun p _ => hmem p)⟩⟩

lemma expand_inj : Function.Injective (Polynomial.expand k 2) :=
  Polynomial.expand_injective (by decide)

instance sqFlat : Flat (sq (k := k)) := by
  apply (Flat.SpecMap_iff (f := expandHom k)).mpr
  letI a : Algebra k[X] k[X] := (Polynomial.expand k 2).toRingHom.toAlgebra
  letI : Module k[X] k[X] := @Algebra.toModule _ _ _ _ a
  change Module.Flat k[X] k[X]
  letI : Module.IsTorsionFree k[X] k[X] :=
    Module.IsTorsionFree.of_smul_eq_zero fun r z h => by
      change Polynomial.expand k 2 r * z = 0 at h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (expand_inj (h.trans (map_zero _).symm))
      · exact Or.inr h
  infer_instance

instance sqSurj : Surjective (sq (k := k)) := by
  have hfinite := (IsFinite.SpecMap_iff (expandHom k)).mp (sqFinite (k := k))
  letI a : Algebra k[X] k[X] := (Polynomial.expand k 2).toRingHom.toAlgebra
  letI : Module k[X] k[X] := @Algebra.toModule _ _ _ _ a
  letI : Module.Finite k[X] k[X] := hfinite
  letI : Module.Flat k[X] k[X] := (Flat.SpecMap_iff (f := expandHom k)).mp (sqFlat (k := k))
  constructor
  exact PrimeSpectrum.comap_surjective_iff_injective_of_finite.mpr (expand_inj (k := k))

instance sqFpres : LocallyOfFinitePresentation (sq (k := k)) := by
  apply (LocallyOfFinitePresentation.SpecMap_iff (expandHom k)).mpr
  have hfinite := (IsFinite.SpecMap_iff (expandHom k)).mp (sqFinite (k := k))
  exact RingHom.FinitePresentation.of_finiteType.mp hfinite.finiteType

def counterTorsor {B : Scheme.{u}} [CharP k 2] (b : B ⟶ S k) (f : B ⟶ A k) :
    Torsor (baseGroup (kernel k) b) where
  obj := { X := roots f, mod := action b f }
  flat := by change Flat (pullback.snd sq f); infer_instance
  surjective := by change Surjective (pullback.snd sq f); infer_instance
  locallyOfFinitePresentation := by change LocallyOfFinitePresentation (pullback.snd sq f); infer_instance
  simplyTransitive := actionST b f

abbrev line (k : Type u) [Field k] : Over (S k) := Over.mk ar

def sectionAt (r : Γ(S k, ⊤)) : Over.mk (𝟙 (S k)) ⟶ line k :=
  Over.homMk (point (𝟙 _) r) (point_over _ _)

abbrev plane (k : Type u) [Field k] := pullback (line k).hom (line k).hom

def planeOver : plane k ⟶ S k := pullback.snd (line k).hom (line k).hom ≫ (line k).hom

def xy : plane k ⟶ A k :=
  point planeOver (coord (pullback.fst (line k).hom (line k).hom) *
    coord (pullback.snd (line k).hom (line k).hom))

lemma fiber_fst (r : Γ(S k, ⊤)) :
    fiberInclusion (line k) (line k) (sectionAt r) ≫ pullback.fst (line k).hom (line k).hom =
      ar ≫ point (𝟙 _) r :=
  pullback.lift_fst _ _ _

lemma fiber_snd (r : Γ(S k, ⊤)) :
    fiberInclusion (line k) (line k) (sectionAt r) ≫ pullback.snd (line k).hom (line k).hom =
      𝟙 (A k) :=
  pullback.lift_snd _ _ _

lemma xy_fiber (r : Γ(S k, ⊤)) :
    coord (fiberInclusion (line k) (line k) (sectionAt r) ≫ xy) =
      ar.appTop r * coord (𝟙 (A k)) := by
  rw [coord_precomp, xy, coord_point, map_mul, ← coord_precomp, ← coord_precomp,
    fiber_fst, fiber_snd, coord_precomp, coord_point]

-- A section of the first fiber would give a section of the second under an isomorphism.
lemma fibers_differ {B : Scheme.{u}} (f : B ⟶ A k) (i j : A k ⟶ B)
    (hi : coord (i ≫ f) = 0) (hj : coord (j ≫ f) = coord (𝟙 (A k)))
    (e : (Over.pullback i).obj (roots f) ≅ (Over.pullback j).obj (roots f)) : False := by
  let Q : Over (A k) := Over.mk (𝟙 (A k))
  let u : (Over.map i).obj Q ⟶ roots f := rootLift f 0 (by
    change (0 : Γ(A k, ⊤)) ^ 2 = coord ((𝟙 (A k) ≫ i) ≫ f)
    simp [hi])
  let a := (Over.mapPullbackAdj i).homEquiv Q (roots f) u
  let v := ((Over.mapPullbackAdj j).homEquiv Q (roots f)).symm (a ≫ e.hom)
  have hv := rootVal_sq f v
  change _ ^ 2 = coord ((𝟙 (A k) ≫ j) ≫ f) at hv
  rw [Category.id_comp, hj] at hv
  exact no_square_coord _ hv

end
end Counter86041

open Counter86041 OMA.S_mo_86041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86041.main) := by
  intro h
  let k := AlgebraicClosure (ULift (ZMod 2))
  have hs : Smooth (line k).hom := line_smooth
  have hc : ConnectedSpace (line k).left := by
    change ConnectedSpace (PrimeSpectrum k[X])
    exact @IrreducibleSpace.connectedSpace (PrimeSpectrum k[X]) _
      (PrimeSpectrum.irreducibleSpace (R := k[X]))
  have hk : IsFinite (kernel k).X.hom := by
    change IsFinite (pullback.snd sq (zeroPoint k))
    infer_instance
  obtain ⟨e, _, _⟩ := h k (line k) (line k) hs hs hc hc (kernel k) hk (sectionAt 0) (sectionAt 1)
  let P := counterTorsor (planeOver (k := k)) xy
  apply fibers_differ xy (fiberInclusion (line k) (line k) (sectionAt 0))
    (fiberInclusion (line k) (line k) (sectionAt 1))
  · rw [xy_fiber]
    simp
  · rw [xy_fiber]
    simp
  · exact e P

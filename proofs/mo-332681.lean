import OMAStatements.S_mo_332681
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/- The algebraic crux of Kanda's counterexample is idempotent_branch.
Let T be the subring of two by two matrices over ℚ[X] whose upper left
entries agree at 0 and 1 and whose upper right entries vanish at 0 and 1.
Let branchZero and branchOne be the ring homomorphisms T →+* ℚ that
evaluate the lower right entry at 0 and 1, respectively. Then

  ∀ {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n T),
    IsIdempotentElem E →
    (∀ i j : n, branchZero (E i j) = 0) →
    ∀ i j : n, branchOne (E i j) = 0

Kanda, arXiv:2607.23520v1, Theorem 1.2, constructs a Gabriel quotient using a
nodal curve. Here we use its polynomial version, with branches at 0 and 1.
The trace of a polynomial idempotent is a constant integer. Subtracting the
common upper-left trace gives equality of the lower-right traces, and an
idempotent rational matrix with trace zero vanishes.
-/

section

open Polynomial LinearMap

noncomputable section

private lemma trace_matrix_idempotent {K : Type*} [CommRing K] [IsDomain K]
    [IsPrincipalIdealRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hP : IsIdempotentElem P) :
    ∃ k : ℕ, P.trace = k := by
  have h : IsIdempotentElem P.toLin' := by
    change IsIdempotentElem (Matrix.toLinAlgEquiv' P)
    exact hP.map Matrix.toLinAlgEquiv'
  exact ⟨_, by simpa only [Matrix.trace_toLin'_eq] using h.isProj_range.trace⟩

private lemma idempotent_matrix_zero_of_trace_zero {n : Type*}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℚ) (hP : IsIdempotentElem P)
    (ht : P.trace = 0) : P = 0 := by
  have h : IsIdempotentElem P.toLin' := hP.map Matrix.toLinAlgEquiv'
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  exact h.eq_zero_of_trace_eq_zero (by simpa only [Matrix.trace_toLin'_eq])

private def evalMatrix {n : Type*} [Fintype n] [DecidableEq n] (r : ℚ) :
    Matrix n n ℚ[X] →+* Matrix n n ℚ := (evalRingHom r).mapMatrix

private lemma trace_evalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℚ) (P : Matrix n n ℚ[X]) :
    (evalMatrix r P).trace = P.trace.eval r := by
  exact (map_sum (evalRingHom r) (fun i ↦ P i i) Finset.univ).symm

private lemma matrix_branch_obstruction {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix (n ⊕ n) (n ⊕ n) ℚ[X]) (hP : IsIdempotentElem P)
    (h₁₁ : (evalMatrix 0 P).toBlocks₁₁ = (evalMatrix 1 P).toBlocks₁₁)
    (h₁₁₂ : (evalMatrix 1 P).toBlocks₁₂ = 0)
    (h₀₂₂ : (evalMatrix 0 P).toBlocks₂₂ = 0) :
    (evalMatrix 1 P).toBlocks₂₂ = 0 := by
  have ht : (evalMatrix 0 P).trace = (evalMatrix 1 P).trace := by
    obtain ⟨k, hk⟩ := trace_matrix_idempotent P hP
    simp [trace_evalMatrix, hk, eval_natCast]
  have trace_split (A : Matrix (n ⊕ n) (n ⊕ n) ℚ) :
      A.trace = A.toBlocks₁₁.trace + A.toBlocks₂₂.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
      Matrix.submatrix]
  rw [trace_split, trace_split, h₁₁, h₀₂₂, Matrix.trace_zero, add_zero, eq_comm,
    add_eq_left] at ht
  apply idempotent_matrix_zero_of_trace_zero _ _ ht
  have h : IsIdempotentElem (evalMatrix 1 P) := hP.map (evalMatrix 1)
  have hm := congrArg Matrix.toBlocks₂₂ h.eq
  conv at hm =>
    lhs
    rw [← Matrix.fromBlocks_toBlocks (evalMatrix 1 P), Matrix.fromBlocks_multiply]
  change _ * _ = _
  simpa [h₁₁₂] using hm


private def nodeRing : Subring (Matrix Bool Bool ℚ[X]) where
  carrier := {M | (M false false).eval 0 = (M false false).eval 1 ∧
    (M false true).eval 0 = 0 ∧ (M false true).eval 1 = 0}
  zero_mem' := by simp
  one_mem' := by simp [Matrix.one_apply]
  add_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA₁, hA₂, hA₃⟩
    rcases hB with ⟨hB₁, hB₂, hB₃⟩
    exact ⟨by simp [hA₁, hB₁], by simp [hA₂, hB₂], by simp [hA₃, hB₃]⟩
  neg_mem' := by
    intro A hA
    rcases hA with ⟨hA₁, hA₂, hA₃⟩
    exact ⟨by simp [hA₁], by simp [hA₂], by simp [hA₃]⟩
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA₁, hA₂, hA₃⟩
    rcases hB with ⟨hB₁, hB₂, hB₃⟩
    exact ⟨by simp [Matrix.mul_apply, Fintype.sum_bool, hA₁, hB₁, hA₂, hA₃],
      by simp [Matrix.mul_apply, Fintype.sum_bool, hA₂, hB₂],
      by simp [Matrix.mul_apply, Fintype.sum_bool, hA₃, hB₃]⟩

private abbrev T := ↥nodeRing

private def corner (r : ℚ) (hr : r = 0 ∨ r = 1) : T →+* ℚ where
  toFun A := (A.val true true).eval r
  map_zero' := eval_zero
  map_one' := by simp [Matrix.one_apply]
  map_add' A B := eval_add
  map_mul' A B := by
    change ((A.val * B.val) true true).eval r = _
    have hB : (B.val false true).eval r = 0 := hr.elim (· ▸ B.property.2.1) (· ▸ B.property.2.2)
    simp [Matrix.mul_apply, Fintype.sum_bool, hB]

private abbrev branchZero : T →+* ℚ := corner 0 (Or.inl rfl)
private abbrev branchOne : T →+* ℚ := corner 1 (Or.inr rfl)

private def matrix₂ (a b c d : ℚ[X]) : Matrix Bool Bool ℚ[X] :=
  Matrix.of fun i j ↦ if i then if j then d else c else if j then b else a

private def nodeConductor : ℚ[X] := X * (X - 1)

private def testElt : T :=
  ⟨matrix₂ 0 0 0 X, by change _ = _ ∧ _ = _ ∧ _ = _; simp [matrix₂]⟩

private lemma testElt_zero : branchZero testElt = 0 := by change (X : ℚ[X]).eval _ = _; simp
private lemma testElt_one : branchOne testElt = 1 := by change (X : ℚ[X]).eval _ = _; simp

private def sumBool (n : Type*) : n ⊕ n ≃ n × Bool where
  toFun := Sum.elim (·, false) (·, true)
  invFun := fun (i, b) ↦ if b then Sum.inr i else Sum.inl i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, b⟩; cases b <;> rfl

private def flatMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n T →+* Matrix (n ⊕ n) (n ⊕ n) ℚ[X] :=
  (Matrix.reindexRingEquiv ℚ[X] (sumBool n).symm).toRingHom.comp
    ((Matrix.compRingEquiv n Bool ℚ[X]).toRingHom.comp nodeRing.subtype.mapMatrix)

private abbrev I : Ideal T := RingHom.ker branchZero

private def upperUnit : T :=
  ⟨matrix₂ 1 0 0 0, by change _ = _ ∧ _ = _ ∧ _ = _; simp [matrix₂]⟩

private def lowerLeft (p : ℚ[X]) : T :=
  ⟨matrix₂ 0 0 p 0, by change _ = _ ∧ _ = _ ∧ _ = _; simp [matrix₂]⟩

private def lowerRight (p : ℚ[X]) : T :=
  ⟨matrix₂ 0 0 0 p, by change _ = _ ∧ _ = _ ∧ _ = _; simp [matrix₂]⟩

private def upperRight (p : ℚ[X]) : T :=
  ⟨matrix₂ 0 (nodeConductor * p) 0 0, by
    change _ = _ ∧ _ = _ ∧ _ = _
    simp [matrix₂, nodeConductor]⟩

private lemma branchIdeal_idempotent : IsIdempotentElem I := by
  change I * I = I
  apply le_antisymm
  · exact Ideal.mul_le.mpr (fun r hr s hs ↦ by
      rw [RingHom.mem_ker, map_mul, RingHom.mem_ker.mp hr, zero_mul])
  intro A hA
  have hp : (A.val true true).eval 0 = 0 := RingHom.mem_ker.mp hA
  have hp' : X ∣ A.val true true := by
    simpa [Polynomial.IsRoot] using (dvd_iff_isRoot (a := (0 : ℚ))).2 hp
  obtain ⟨q, hq⟩ := hp'
  have hE : upperUnit ∈ I := by change (0 : ℚ[X]).eval 0 = 0; simp
  have hL (p : ℚ[X]) : lowerLeft p ∈ I := by change (0 : ℚ[X]).eval 0 = 0; simp
  have hU (p : ℚ[X]) : upperRight p ∈ I := by change (0 : ℚ[X]).eval 0 = 0; simp
  have hX : lowerRight X ∈ I := by change (X : ℚ[X]).eval 0 = 0; simp
  have hD : lowerRight (A.val true true) ∈ I := hp
  have decompose : A = upperUnit * A + lowerLeft (A.val true false) * upperUnit +
      lowerRight X * lowerRight (A.val true true) - lowerLeft 1 * upperRight q := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · simp [matrix₂, upperUnit, lowerLeft, lowerRight, upperRight, Matrix.mul_apply,
        Fintype.sum_bool]
    · simp [matrix₂, upperUnit, lowerLeft, lowerRight, upperRight, Matrix.mul_apply,
        Fintype.sum_bool]
    · simp [matrix₂, upperUnit, lowerLeft, lowerRight, upperRight, Matrix.mul_apply,
        Fintype.sum_bool]
    · simp [matrix₂, upperUnit, lowerLeft, lowerRight, upperRight, Matrix.mul_apply,
        Fintype.sum_bool, nodeConductor, hq]
      ring
  rw [decompose]
  exact (I * I).sub_mem ((I * I).add_mem ((I * I).add_mem (Ideal.mul_mem_mul hE hA)
    (Ideal.mul_mem_mul (hL _) hE)) (Ideal.mul_mem_mul hX hD)) (Ideal.mul_mem_mul (hL _) (hU _))


private lemma idempotent_branch {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n T) (hE : IsIdempotentElem E)
    (h0 : ∀ i j, branchZero (E i j) = 0) : ∀ i j, branchOne (E i j) = 0 := by
  have h := matrix_branch_obstruction (flatMatrix E) (hE.map flatMatrix) ?_ ?_ ?_
  · intro i j
    exact congrFun (congrFun h i) j
  · apply Matrix.ext
    intro i j
    exact (E i j).property.1
  · apply Matrix.ext
    intro i j
    exact (E i j).property.2.2
  · apply Matrix.ext
    intro i j
    exact h0 i j

private def centerMap : ℚ[X] →+* T :=
  ((Matrix.scalar Bool).comp (compRingHom nodeConductor)).codRestrict nodeRing (by
    intro p
    change _ = _ ∧ _ = _ ∧ _ = _
    simp [Matrix.scalar, Matrix.diagonal, nodeConductor])

private def NodeScalar := ℚ[X]

private instance : Ring NodeScalar := inferInstanceAs (Ring ℚ[X])

private def scalarPoly : NodeScalar ≃+* ℚ[X] := RingEquiv.refl ℚ[X]

private theorem nodeRing_noetherian : IsNoetherianRing T := by
  let twist : NodeScalar →+* ℚ[X] := (compRingHom nodeConductor).comp scalarPoly.toRingHom
  letI : IsNoetherianRing NodeScalar := isNoetherianRing_of_ringEquiv ℚ[X] scalarPoly.symm
  letI : Module NodeScalar ℚ[X] := Module.compHom ℚ[X] twist
  have twist_smul (p : NodeScalar) (q : ℚ[X]) : p • q = (scalarPoly p).comp nodeConductor * q := rfl
  let W := Submodule.span NodeScalar ({1, X} : Set ℚ[X])
  have h1 : (1 : ℚ[X]) ∈ W := Submodule.subset_span (by simp)
  have hX : (X : ℚ[X]) ∈ W := Submodule.subset_span (by simp)
  have decomp (p : ℚ[X]) : ∃ a b : ℚ[X], p = a.comp nodeConductor + b.comp nodeConductor * X := by
    have powers (n : ℕ) : ∃ a b : ℚ[X], X ^ n = a.comp nodeConductor + b.comp nodeConductor * X := by
      induction n with
      | zero => exact ⟨1, 0, by simp⟩
      | succ n ih =>
        obtain ⟨a, b, hab⟩ := ih
        refine ⟨b * X, a + b, ?_⟩
        rw [pow_succ, hab]
        simp [nodeConductor]
        ring
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, b, hab⟩ := hp
      obtain ⟨c, d, hcd⟩ := hq
      refine ⟨a + c, b + d, ?_⟩
      rw [hab, hcd]
      simp
      ring
    | monomial n k =>
      obtain ⟨a, b, hab⟩ := powers n
      refine ⟨C k * a, C k * b, ?_⟩
      rw [← C_mul_X_pow_eq_monomial, hab]
      simp
      ring
  letI hfin : Module.Finite NodeScalar ℚ[X] := by
    apply Module.finite_def.mpr
    refine ⟨{1, X}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    change W = ⊤
    apply top_unique
    intro p _
    obtain ⟨a, b, hab⟩ := decomp p
    have hm := W.add_mem (W.smul_mem (scalarPoly.symm a) h1) (W.smul_mem (scalarPoly.symm b) hX)
    rwa [twist_smul, twist_smul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      mul_one, ← hab] at hm
  letI : Module NodeScalar T := Module.compHom T (centerMap.comp scalarPoly.toRingHom)
  letI : IsScalarTower NodeScalar T T := ⟨fun r a b ↦ mul_assoc (centerMap (scalarPoly r)) a b⟩
  let j : T →ₗ[NodeScalar] (Bool → Bool → ℚ[X]) :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r a
        funext i j
        change (((centerMap (scalarPoly r)).val * a.val) i j) = r • a.val i j
        simp [centerMap, Matrix.scalar, Matrix.diagonal_mul, twist_smul] }
  exact isNoetherian_of_tower NodeScalar (isNoetherian_of_injective j Subtype.val_injective)

open CategoryTheory

private abbrev branchModule (b : T →+* ℚ) : ModuleCat.{0} T :=
  (ModuleCat.restrictScalars b).obj (ModuleCat.of ℚ ℚ)

private abbrev freeModule (n : Type) : ModuleCat.{0} T := ModuleCat.of T (n → T)

private def evalCoordinate {n : Type} (b : T →+* ℚ) (j : n) :
    freeModule n ⟶ branchModule b :=
  ModuleCat.ofHom (X := freeModule n) (Y := branchModule b)
    { toFun := fun v ↦ b (v j)
      map_add' := fun _ _ ↦ map_add b _ _
      map_smul' := fun _ _ ↦ map_mul b _ _ }

private theorem branch_one_vanishes_on_summand
    {P : ModuleCat.{0} T} {n : Type} [Fintype n] [DecidableEq n]
    (s : P ⟶ freeModule n) (r : freeModule n ⟶ P) (hs : s ≫ r = 𝟙 P)
    (h₀ : ∀ f : P ⟶ branchModule branchZero, f = 0)
    (f : P ⟶ branchModule branchOne) : f = 0 := by
  let e := r ≫ s
  have he : e ≫ e = e := by simp [e, Category.assoc, reassoc_of% hs]
  let E : Matrix n n T := e.hom.toMatrixRight'
  have hE : IsIdempotentElem E := by
    change E * E = E
    rw [← LinearMap.toMatrixRight'_comp]
    exact congrArg (fun k : freeModule n ⟶ freeModule n ↦ k.hom.toMatrixRight') he
  have h₀' (i j : n) : branchZero (E i j) = 0 := by
    have hk := congrArg (fun k : P ⟶ branchModule branchZero ↦
      (show ℚ from k.hom (r.hom (LinearMap.single T (fun _ : n ↦ T) i 1))))
      (h₀ (s ≫ evalCoordinate branchZero j))
    rw [ModuleCat.hom_zero, LinearMap.zero_apply] at hk
    exact hk
  have h₁ := idempotent_branch E hE h₀'
  have hp : e ≫ r ≫ f = r ≫ f := by simp [e, Category.assoc, reassoc_of% hs]
  have hk : r ≫ f = 0 := by
    ext : 1
    apply (Pi.basisFun T n).ext
    intro i
    have hb : (r ≫ f).hom ((Pi.basisFun T n) i) = (r ≫ f).hom (e ((Pi.basisFun T n) i)) :=
      (congrArg (fun k : freeModule n ⟶ branchModule branchOne ↦ k ((Pi.basisFun T n) i)) hp).symm
    rw [hb, ModuleCat.hom_zero, LinearMap.zero_apply]
    have decompose (x : n → T) : x = ∑ j, x j • (Pi.basisFun T n) j := by
      funext j
      simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, mul_ite]
    rw [decompose (e ((Pi.basisFun T n) i)), map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    have hj : branchOne (e ((Pi.basisFun T n) i) j) = 0 := by
      rw [Pi.basisFun_apply]
      exact h₁ i j
    change branchOne (e ((Pi.basisFun T n) i) j) * (show ℚ from _ ) = (0 : ℚ)
    rw [hj, zero_mul]
  calc
    f = s ≫ r ≫ f := by rw [← Category.assoc, hs, Category.id_comp]
    _ = 0 := by rw [hk, Limits.comp_zero]

end

open CategoryTheory CategoryTheory.Limits OMA.S_mo_332681 ZeroObject

section

universe u v

variable {R : Type u} [Ring R]

private def Annihilated (J : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ ∀ r ∈ J, ∀ x : M, r • x = 0

private theorem annihilated_serre (J : Ideal R) (hJ : IsIdempotentElem J) :
    (Annihilated.{u,v} J).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun _ _ _ ↦
    (ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)).elim _ _⟩
  prop_of_mono := by
    intro M N f hf hN r hr x
    apply (ModuleCat.mono_iff_injective f).mp hf
    change f.hom (r • x) = f.hom 0
    rw [map_smul, map_zero, hN r hr]
  prop_of_epi := by
    intro M N f hf hM r hr x
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp hf x
    change r • f.hom y = 0
    rw [← map_smul, hM r hr, map_zero]
  prop_X₂_of_shortExact := by
    intro S hS h₁ h₃ r hr x
    have hm : r ∈ J * J := hJ.eq.symm ▸ hr
    apply Submodule.mul_induction_on (C := fun a : R ↦ a • x = 0) hm
    · intro a ha b hb
      have hkernel : S.g.hom (b • x) = 0 := by rw [map_smul, h₃ b hb]
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
      obtain ⟨y, hy⟩ := (hex (b • x)).mp hkernel
      change (a * b) • x = 0
      rw [mul_smul, ← hy]
      change a • S.f.hom y = 0
      rw [← map_smul, h₁ a ha, map_zero]
    · intro a b ha hb
      rw [add_smul, ha, hb, add_zero]

end

section

universe u v u' v' w

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (W : MorphismProperty C) [W.IsStableUnderBaseChange] [HasPullbacks C]
variable {ι : Type w} [HasProductsOfShape ι C]
variable (hw : ∀ {X Y : ι → C} (f : ∀ i, X i ⟶ Y i),
  (∀ i, W (f i)) → W (Limits.Pi.map f))

include hw

private lemma common_denominator {Z : C} {X : ι → C} (s : ∀ i, X i ⟶ Z)
    (hs : ∀ i, W (s i)) :
    ∃ (Y : C) (d : Y ⟶ Z) (_ : W d) (q : ∀ i, Y ⟶ X i), ∀ i, q i ≫ s i = d := by
  let a : ∏ᶜ X ⟶ ∏ᶜ (fun _ : ι ↦ Z) := Limits.Pi.map s
  let b : Z ⟶ ∏ᶜ (fun _ : ι ↦ Z) := Pi.lift fun _ ↦ 𝟙 Z
  have ha : W a := hw s hs
  refine ⟨pullback a b, pullback.snd a b,
    W.of_isPullback (IsPullback.of_hasPullback a b) ha,
    fun i ↦ pullback.fst a b ≫ Pi.π X i, fun i ↦ ?_⟩
  calc
    (pullback.fst a b ≫ Pi.π X i) ≫ s i = pullback.fst a b ≫ a ≫ Pi.π _ i := by
      simp [a, Category.assoc]
    _ = pullback.snd a b := by simp [pullback.condition_assoc, b]

private theorem localization_preserves_product
    [Preadditive C] [Preadditive D] (L : C ⥤ D) [L.Additive] [L.IsLocalization W] [W.HasRightCalculusOfFractions]
    (F : ι → C) : PreservesLimit (Discrete.functor F) L := by
  haveI := Localization.essSurj L W
  apply preservesLimit_of_preserves_limit_cone (productIsProduct F)
  refine (isLimitMapConeFanMkEquiv L F (Pi.π F)).symm ?_
  let t : Fan (fun i ↦ L.obj (F i)) := Fan.mk (L.obj (∏ᶜ F)) fun i ↦ L.map (Pi.π F i)
  change IsLimit t
  have existence (s : Fan (fun i ↦ L.obj (F i))) :
      ∃ k : s.pt ⟶ t.pt, ∀ i, k ≫ t.proj i = s.proj i := by
    let e := L.objObjPreimageIso s.pt
    choose φ hφ using fun i ↦ Localization.exists_rightFraction L W (e.hom ≫ s.proj i)
    obtain ⟨Y, d, hd, q, hq⟩ := common_denominator W hw (fun i ↦ (φ i).s) (fun i ↦ (φ i).hs)
    haveI := Localization.inverts L W _ hd
    refine ⟨e.inv ≫ inv (L.map d) ≫ L.map (Pi.lift fun i ↦ q i ≫ (φ i).f), fun i ↦ ?_⟩
    change _ ≫ L.map (Pi.π F i) = _
    rw [← cancel_epi e.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (L.map d)]
    simp only [IsIso.hom_inv_id_assoc, ← L.map_comp, Pi.lift_π]
    calc
      L.map (q i ≫ (φ i).f) = L.map (q i) ≫ L.map (φ i).s ≫ e.hom ≫ s.proj i := by
        rw [hφ i, MorphismProperty.RightFraction.map_s_comp_map, L.map_comp]
      _ = L.map d ≫ e.hom ≫ s.proj i := by rw [← L.map_comp_assoc, hq i]
  have zero_of_proj {Z : D} (f : Z ⟶ t.pt)
      (h : ∀ i, f ≫ t.proj i = 0) : f = 0 := by
    let e := L.objObjPreimageIso Z
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W (e.hom ≫ f)
    haveI := Localization.inverts L W _ φ.hs
    have hφ' : L.map φ.s ≫ e.hom ≫ f = L.map φ.f := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    have eqπ (i : ι) : L.map (φ.f ≫ Pi.π F i) = L.map 0 := by
      rw [L.map_comp, L.map_zero, ← hφ']
      have hi : f ≫ L.map (Pi.π F i) = 0 := h i
      simp [Category.assoc, hi]
    choose X s hs he using fun i ↦ (MorphismProperty.map_eq_iff_precomp L W _ _).mp (eqπ i)
    obtain ⟨Y, d, hd, q, hq⟩ := common_denominator W hw s hs
    have hzero : d ≫ φ.f = 0 := by
      apply Pi.hom_ext
      intro i
      simp only [Limits.comp_zero] at he
      rw [Limits.zero_comp, Category.assoc, ← hq i, Category.assoc, he i, Limits.comp_zero]
    haveI := Localization.inverts L W _ hd
    rw [← cancel_epi e.hom, Limits.comp_zero, ← cancel_epi (L.map φ.s), Limits.comp_zero, hφ',
      ← cancel_epi (L.map d), Limits.comp_zero, ← L.map_comp, hzero, L.map_zero]
  have uniqueness {Z : D} (f g : Z ⟶ t.pt)
      (h : ∀ i, f ≫ t.proj i = g ≫ t.proj i) : f = g := by
    apply sub_eq_zero.mp
    apply zero_of_proj
    intro i
    rw [Preadditive.sub_comp, h i, sub_self]
  exact Fan.IsLimit.mk t (fun s ↦ (existence s).choose)
    (fun s ↦ (existence s).choose_spec)
    (fun s m hm ↦ uniqueness m _ (fun i ↦ (hm i).trans ((existence s).choose_spec i).symm))

end

section

universe r s
variable {R : Type r} [Ring R]

private theorem annihilated_isoModSerre_iff (J : Ideal R)
    [(Annihilated.{r,s} J).IsSerreClass] {M N : ModuleCat.{s} R} (f : M ⟶ N) :
    (Annihilated J).isoModSerre f ↔
      (∀ r ∈ J, ∀ x : M, f x = 0 → r • x = 0) ∧
      (∀ r ∈ J, ∀ y : N, ∃ x : M, f x = r • y) := by
  rw [ObjectProperty.isoModSerre_iff]
  constructor
  · rintro ⟨hK, hQ⟩
    have hK' := (Annihilated J).prop_of_iso (ModuleCat.kernelIsoKer f) hK
    have hQ' := (Annihilated J).prop_of_iso (ModuleCat.cokernelIsoRangeQuotient f) hQ
    refine ⟨fun r hr x hx ↦ ?_, fun r hr y ↦ ?_⟩
    · exact congrArg Subtype.val (hK' r hr ⟨x, hx⟩)
    · have hy := hQ' r hr (Submodule.Quotient.mk y)
      change Submodule.Quotient.mk (r • y) = (0 : N ⧸ f.hom.range) at hy
      exact (Submodule.Quotient.mk_eq_zero f.hom.range).mp hy
  · rintro ⟨hK, hQ⟩
    constructor
    · apply (Annihilated J).prop_of_iso (ModuleCat.kernelIsoKer f).symm
      intro r hr x
      apply Subtype.ext
      exact hK r hr x.val x.property
    · apply (Annihilated J).prop_of_iso (ModuleCat.cokernelIsoRangeQuotient f).symm
      intro r hr y
      obtain ⟨z, rfl⟩ := f.hom.range.mkQ_surjective y
      change Submodule.Quotient.mk (r • z) = (0 : N ⧸ f.hom.range)
      exact (Submodule.Quotient.mk_eq_zero f.hom.range).mpr (hQ r hr z)



open scoped Pointwise

noncomputable section

private def generatedByIdeal (J : Ideal R) (M : ModuleCat.{s} R) : Submodule R M :=
  J • ⊤

private def annihilatedSubmodule (J : Ideal R) [J.IsTwoSided] (M : ModuleCat.{s} R) : Submodule R M where
  carrier := {x | ∀ r ∈ J, r • x = 0}
  zero_mem' := fun _ _ ↦ smul_zero _
  add_mem' := fun hx hy r hr ↦ by rw [smul_add, hx r hr, hy r hr, add_zero]
  smul_mem' := fun a _ hx r hr ↦ by rw [← mul_smul, hx _ (J.mul_mem_right a hr)]

private abbrev idealInclusion (J : Ideal R) (M : ModuleCat.{s} R) :
    ModuleCat.of R (generatedByIdeal J M) ⟶ M :=
  ModuleCat.ofHom (generatedByIdeal J M).subtype

private abbrev idealProjection (J : Ideal R) [J.IsTwoSided] (M : ModuleCat.{s} R) :
    M ⟶ ModuleCat.of R (M ⧸ annihilatedSubmodule J M) :=
  ModuleCat.ofHom (annihilatedSubmodule J M).mkQ

private lemma idealInclusion_mem (J : Ideal R) [(Annihilated.{r,s} J).IsSerreClass]
    (M : ModuleCat.{s} R) : (Annihilated J).isoModSerre (idealInclusion J M) := by
  apply (annihilated_isoModSerre_iff J _).mpr
  refine ⟨fun r _ x hx ↦ ?_, fun r hr y ↦ ?_⟩
  · have hzero : x = 0 := Subtype.ext hx
    rw [hzero, smul_zero]
  · exact ⟨⟨r • y, Submodule.smul_mem_smul hr Submodule.mem_top⟩, rfl⟩

private lemma idealProjection_mem (J : Ideal R) [J.IsTwoSided] [(Annihilated.{r,s} J).IsSerreClass]
    (M : ModuleCat.{s} R) : (Annihilated J).isoModSerre (idealProjection J M) := by
  apply (annihilated_isoModSerre_iff J _).mpr
  refine ⟨fun r hr x hx ↦ ?_, fun r _ y ↦ ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero (annihilatedSubmodule J M)).mp hx r hr
  · obtain ⟨z, rfl⟩ := (annihilatedSubmodule J M).mkQ_surjective y
    exact ⟨r • z, map_smul _ _ _⟩

/- A morphism in the quotient can be represented by a map from JM to N modulo its J-annihilator. -/
private lemma factor_between_ideal_modules (J : Ideal R) [J.IsTwoSided]
    [(Annihilated.{r,s} J).IsSerreClass] {A M N : ModuleCat.{s} R}
    (s : A ⟶ M) (f : A ⟶ N) (hs : (Annihilated J).isoModSerre s) :
    ∃ k : ModuleCat.of R (generatedByIdeal J M) ⟶
        ModuleCat.of R (N ⧸ annihilatedSubmodule J N),
      pullback.fst s (idealInclusion J M) ≫ f ≫ idealProjection J N =
        pullback.snd s (idealInclusion J M) ≫ k := by
  have h := (annihilated_isoModSerre_iff J s).mp hs
  have hrange : generatedByIdeal J M ≤ s.hom.range := by
    apply Submodule.smul_le.mpr
    intro r hr x _
    exact h.2 r hr x
  let p := (idealProjection J N).hom.comp f.hom
  have hker : s.hom.ker ≤ p.ker := by
    intro x hx
    change Submodule.Quotient.mk (f x) = (0 : N ⧸ annihilatedSubmodule J N)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    intro r hr
    change r • f.hom x = 0
    rw [← map_smul, h.1 r hr x hx, map_zero]
  let k := (s.hom.ker.liftQ p hker).comp
    (s.hom.quotKerEquivRange.symm.toLinearMap.comp (Submodule.inclusion hrange))
  refine ⟨ModuleCat.ofHom k, ?_⟩
  ext x
  let a := pullback.fst s (idealInclusion J M) x
  let b := pullback.snd s (idealInclusion J M) x
  have hab : s a = b.val :=
    congrArg (fun g : pullback s (idealInclusion J M) ⟶ M ↦ g x) pullback.condition
  change p a = k b
  change p a = s.hom.ker.liftQ p hker (s.hom.quotKerEquivRange.symm ⟨b.val, hrange b.property⟩)
  have he : (⟨b.val, hrange b.property⟩ : s.hom.range) = ⟨s a, ⟨a, rfl⟩⟩ := Subtype.ext hab.symm
  rw [he]
  exact (congrArg (s.hom.ker.liftQ p hker)
    (s.hom.quotKerEquivRange_symm_apply_image a ⟨a, rfl⟩)).symm

private theorem annihilated_quotient_locallySmall (J : Ideal R) [J.IsTwoSided]
    [(Annihilated.{r,s} J).IsSerreClass] {D : Type*} [Category D]
    (Q : ModuleCat.{s} R ⥤ D) [Q.IsLocalization (Annihilated J).isoModSerre] :
    LocallySmall.{s} D where
  hom_small X Y := by
    let W := (Annihilated J).isoModSerre
    haveI := Localization.essSurj Q W
    let M := Q.objPreimage X
    let N := Q.objPreimage Y
    let eX := Q.objObjPreimageIso X
    let eY := Q.objObjPreimageIso Y
    let i := idealInclusion J M
    let q := idealProjection J N
    haveI : IsIso (Q.map i) := Localization.inverts Q W _ (idealInclusion_mem J M)
    haveI : IsIso (Q.map q) := Localization.inverts Q W _ (idealProjection_mem J N)
    let repr (k : ModuleCat.of R (generatedByIdeal J M) ⟶
      ModuleCat.of R (N ⧸ annihilatedSubmodule J N)) : X ⟶ Y :=
      eX.inv ≫ inv (Q.map i) ≫ Q.map k ≫ inv (Q.map q) ≫ eY.hom
    apply small_of_surjective.{s} (f := repr)
    intro g
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q W (eX.hom ≫ g ≫ eY.inv)
    obtain ⟨k, hk⟩ := factor_between_ideal_modules J φ.s φ.f φ.hs
    refine ⟨k, ?_⟩
    let a := pullback.fst φ.s i
    let b := pullback.snd φ.s i
    haveI : IsIso (Q.map φ.s) := Localization.inverts Q W _ φ.hs
    haveI : IsIso (Q.map a) := Localization.inverts Q W _
      (W.of_isPullback (IsPullback.of_hasPullback φ.s i).flip (idealInclusion_mem J M))
    have hdiag : Q.map a ≫ Q.map φ.s = Q.map b ≫ Q.map i := by
      rw [← Q.map_comp, ← Q.map_comp, pullback.condition]
    have hmap : Q.map a ≫ Q.map φ.f ≫ Q.map q = Q.map b ≫ Q.map k := by
      simp only [← Q.map_comp]
      exact congrArg Q.map hk
    have hφ' : Q.map φ.s ≫ eX.hom ≫ g ≫ eY.inv = Q.map φ.f := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    rw [← cancel_epi eX.hom, ← cancel_mono eY.inv]
    simp only [repr, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_epi (Q.map φ.s), ← cancel_epi (Q.map a), ← cancel_mono (Q.map q)]
    simp only [← Category.assoc (Q.map a) (Q.map φ.s), hdiag, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (Q.map b) (Q.map i), ← hdiag, Category.assoc,
      reassoc_of% hφ']
    exact hmap.symm

end

noncomputable section
private lemma module_product_coord {ι : Type s} (F : ι → ModuleCat.{s} R)
    (x : ↥(∏ᶜ F)) (i : ι) : (ModuleCat.piIsoPi F).hom x i = Pi.π F i x := by
  exact congrArg (fun f : ∏ᶜ F ⟶ F i ↦ f x) (ModuleCat.piIsoPi_hom_ker_subtype F i)

private lemma module_product_ext {ι : Type s} (F : ι → ModuleCat.{s} R)
    {x y : ↥(∏ᶜ F)} (h : ∀ i, Pi.π F i x = Pi.π F i y) : x = y := by
  have he : (ModuleCat.piIsoPi F).hom x = (ModuleCat.piIsoPi F).hom y := by
    funext i
    rw [module_product_coord, module_product_coord, h]
  have hi := congrArg (fun z : ∀ i, F i ↦ (ModuleCat.piIsoPi F).inv z) he
  exact (ModuleCat.inv_hom_apply (ModuleCat.piIsoPi F) x).symm.trans
    (hi.trans (ModuleCat.inv_hom_apply (ModuleCat.piIsoPi F) y))

private theorem annihilated_isoModSerre_product (J : Ideal R) [(Annihilated.{r,s} J).IsSerreClass]
    {ι : Type s} {F G : ι → ModuleCat.{s} R} (f : ∀ i, F i ⟶ G i)
    (hf : ∀ i, (Annihilated J).isoModSerre (f i)) :
    (Annihilated J).isoModSerre (Limits.Pi.map f) := by
  apply (annihilated_isoModSerre_iff J _).mpr
  have hf' := fun i ↦ (annihilated_isoModSerre_iff J (f i)).mp (hf i)
  have app (x : ↥(∏ᶜ F)) (i : ι) : Pi.π G i (Limits.Pi.map f x) = f i (Pi.π F i x) := by
    exact congrArg (fun h : ∏ᶜ F ⟶ G i ↦ h x) (Limits.Pi.map_π f i)
  constructor
  · intro r hr x hx
    apply module_product_ext
    intro i
    have hxi : f i (Pi.π F i x) = 0 := by
      rw [← app, hx]
      exact map_zero (Pi.π G i).hom
    change (Pi.π F i).hom (r • x) = (Pi.π F i).hom 0
    rw [map_smul, map_zero]
    exact (hf' i).1 r hr _ hxi
  · intro r hr y
    classical
    choose x hx using fun i ↦ (hf' i).2 r hr (Pi.π G i y)
    refine ⟨(ModuleCat.piIsoPi F).inv x, ?_⟩
    apply module_product_ext
    intro i
    rw [app, ← module_product_coord]
    have eq : (ModuleCat.piIsoPi F).hom ((ModuleCat.piIsoPi F).inv x) = x := by
      simpa using (ModuleCat.inv_hom_apply (ModuleCat.piIsoPi F).symm x)
    rw [eq, hx]
    exact ((Pi.π G i).hom.map_smul r y).symm

open DirectSum

private theorem annihilated_isoModSerre_coproduct (J : Ideal R) [(Annihilated.{r,s} J).IsSerreClass]
    {ι : Type s} {F G : ι → ModuleCat.{s} R} (f : ∀ i, F i ⟶ G i)
    (hf : ∀ i, (Annihilated J).isoModSerre (f i)) :
    (Annihilated J).isoModSerre (Limits.Sigma.map f) := by
  classical
  let eF := ModuleCat.coprodIsoDirectSum F
  let eG := ModuleCat.coprodIsoDirectSum G
  let k : ModuleCat.of R (⨁ i, F i) ⟶ ModuleCat.of R (⨁ i, G i) :=
    ModuleCat.ofHom (DirectSum.lmap (fun i ↦ (f i).hom))
  have he : Limits.Sigma.map f ≫ eG.hom = eF.hom ≫ k := by
    apply Limits.Sigma.hom_ext
    intro i
    dsimp only [eF, eG]
    rw [Limits.Sigma.ι_map_assoc, ModuleCat.ι_coprodIsoDirectSum_hom,
      ← Category.assoc (Limits.Sigma.ι F i), ModuleCat.ι_coprodIsoDirectSum_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (DirectSum.lmap_lof (fun j ↦ (f j).hom) i x).symm
  have hk : (Annihilated J).isoModSerre k := by
    apply (annihilated_isoModSerre_iff J _).mpr
    have hd := fun i ↦ (annihilated_isoModSerre_iff J (f i)).mp (hf i)
    constructor
    · intro r hr x hx
      ext i
      change r • x i = 0
      apply (hd i).1 r hr
      exact DFunLike.congr_fun hx i
    · intro r hr y
      induction y using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | of i y =>
        obtain ⟨x, hx⟩ := (hd i).2 r hr y
        refine ⟨DirectSum.lof R ι (fun i ↦ F i) i x, ?_⟩
        change DirectSum.lmap (fun i ↦ (f i).hom) _ = _
        rw [DirectSum.lmap_lof, hx]
        exact (DirectSum.lof R ι (fun i ↦ G i) i).map_smul r y
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        refine ⟨a + b, ?_⟩
        change k.hom (a + b) = r • (x + y)
        rw [map_add, ha, hb, smul_add]
  have hs : (Annihilated J).isoModSerre (Limits.Sigma.map f ≫ eG.hom) := by
    rw [he]
    exact (Annihilated J).isoModSerre.comp_mem _ _
      ((Annihilated J).isoModSerre.of_isIso eF.hom) hk
  rw [← Category.comp_id (Limits.Sigma.map f), ← eG.hom_inv_id, ← Category.assoc]
  exact (Annihilated J).isoModSerre.comp_mem _ _ hs
    ((Annihilated J).isoModSerre.of_isIso eG.inv)

open Opposite

private lemma quotient_preserves_products (J : Ideal R) [(Annihilated.{r,s} J).IsSerreClass]
    {D : Type*} [Category D] [Preadditive D] (Q : ModuleCat.{s} R ⥤ D) [Q.Additive]
    [Q.IsLocalization (Annihilated J).isoModSerre] (ι : Type s) :
    PreservesLimitsOfShape (Discrete ι) Q := by
  constructor
  intro K
  let F : ι → ModuleCat.{s} R := fun i ↦ K.obj ⟨i⟩
  letI : PreservesLimit (Discrete.functor F) Q := localization_preserves_product
    (Annihilated J).isoModSerre (annihilated_isoModSerre_product J) Q F
  exact preservesLimit_of_iso_diagram Q (show Discrete.functor F ≅ K from
    Discrete.natIso fun _ ↦ Iso.refl _)

private lemma quotient_preserves_coproducts (J : Ideal R) [(Annihilated.{r,s} J).IsSerreClass]
    {D : Type*} [Category D] [Preadditive D] (Q : ModuleCat.{s} R ⥤ D) [Q.Additive]
    [Q.IsLocalization (Annihilated J).isoModSerre] (ι : Type s) :
    PreservesColimitsOfShape (Discrete ι) Q := by
  let W := (Annihilated J).isoModSerre
  have hw {F G : ι → (ModuleCat.{s} R)ᵒᵖ} (f : ∀ i, F i ⟶ G i)
      (hf : ∀ i, W.op (f i)) : W.op (Limits.Pi.map f) := by
    let eF := opCoproductIsoProduct (fun i ↦ (F i).unop)
    let eG := opCoproductIsoProduct (fun i ↦ (G i).unop)
    let a := (Limits.Sigma.map (fun i ↦ (f i).unop)).op
    have ha : W.op a := annihilated_isoModSerre_coproduct J (fun i ↦ (f i).unop) hf
    have h : Limits.Pi.map f = eF.inv ≫ a ≫ eG.hom := by
      apply Pi.hom_ext
      intro i
      rw [Limits.Pi.map_π, Category.assoc, Category.assoc, opCoproductIsoProduct_hom_comp_π]
      change _ = eF.inv ≫ (Limits.Sigma.map (fun i ↦ (f i).unop)).op ≫ _
      rw [← op_comp, Limits.Sigma.ι_map, op_comp, ← Category.assoc,
        opCoproductIsoProduct_inv_comp_ι]
      rfl
    rw [h]
    exact W.op.comp_mem _ _ (W.op.of_isIso _) (W.op.comp_mem _ _ ha (W.op.of_isIso _))
  haveI : PreservesLimitsOfShape (Discrete ι) Q.op := by
    constructor
    intro K
    let F : ι → (ModuleCat.{s} R)ᵒᵖ := fun i ↦ K.obj ⟨i⟩
    letI : PreservesLimit (Discrete.functor F) Q.op :=
      localization_preserves_product W.op hw Q.op F
    exact preservesLimit_of_iso_diagram Q.op (show Discrete.functor F ≅ K from
      Discrete.natIso fun _ ↦ Iso.refl _)
  letI : PreservesLimitsOfShape (Discrete ι)ᵒᵖ Q.op :=
    preservesLimitsOfShape_of_equiv (Discrete.opposite ι).symm Q.op
  exact preservesColimitsOfShape_of_op (Discrete ι) Q

end
end

noncomputable section

open CategoryTheory.Functor Opposite
open ObjectProperty.SerreClassLocalization

private lemma localization_counit_isIso
    {A B : Type*} [Category A] [Category B]
    (W : MorphismProperty A) {L : A ⥤ B} [L.IsLocalization W]
    {S : B ⥤ A} (a : L ⊣ S) : IsIso a.counit := by
  let Wf := Localization.fullyFaithfulWhiskeringLeft L W B
  let t : L ⋙ 𝟭 B ⟶ L ⋙ (S ⋙ L) :=
    L.rightUnitor.hom ≫ whiskerRight a.unit L ≫ (Functor.associator _ _ _).hom
  let δ : 𝟭 B ⟶ S ⋙ L := Wf.preimage t
  have hδ (X : A) : δ.app (L.obj X) = L.map (a.unit.app X) := by
    have h := congr_app (Wf.map_preimage t) X
    change δ.app (L.obj X) = t.app X at h
    simpa [t] using h
  have h₁ : δ ≫ a.counit = 𝟙 _ := by
    apply Localization.natTrans_ext L W
    intro X
    rw [NatTrans.comp_app, hδ]
    exact a.left_triangle_components X
  have h₂ : a.counit ≫ δ = 𝟙 _ := by
    ext Y
    change a.counit.app Y ≫ δ.app Y = 𝟙 _
    have hd := δ.naturality (a.counit.app Y)
    change a.counit.app Y ≫ δ.app Y = _ at hd
    rw [hd]
    change δ.app (L.obj (S.obj Y)) ≫ L.map (S.map (a.counit.app Y)) = 𝟙 _
    rw [hδ]
    rw [← L.map_comp, a.right_triangle_components]
    exact L.map_id _
  exact ⟨⟨δ, h₂, h₁⟩⟩

private lemma localization_adj_unit_isIso
    {A B : Type*} [Category A] [Category B]
    (W : MorphismProperty A) {L : A ⥤ B} [L.IsLocalization W]
    {U : B ⥤ A} (a : U ⊣ L) : IsIso a.unit := by
  haveI : IsIso a.op.counit := localization_counit_isIso W.op a.op
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  haveI : IsIso (a.unit.app X).op := inferInstanceAs (IsIso (a.op.counit.app (op X)))
  exact isIso_of_op _

private abbrev RightBranchClass := Annihilated.{0,0} I

private instance : RightBranchClass.IsSerreClass := annihilated_serre I branchIdeal_idempotent

private abbrev WBranch := RightBranchClass.isoModSerre
private abbrev RawQuotient := WBranch.Localization

private instance : LocallySmall.{0} RawQuotient :=
  annihilated_quotient_locallySmall I WBranch.Q

private abbrev BranchQuotient := ShrinkHoms RawQuotient

private def QBranch : ModuleCat.{0} T ⥤ BranchQuotient :=
  WBranch.Q ⋙ ShrinkHoms.functor RawQuotient

private instance : QBranch.IsLocalization WBranch := by
  exact Functor.IsLocalization.of_equivalence_target WBranch.Q WBranch _
    (ShrinkHoms.equivalence RawQuotient) (Iso.refl _)

private instance : Preadditive BranchQuotient := Localization.preadditive QBranch WBranch

private instance : QBranch.Additive := Localization.functor_additive QBranch WBranch

private instance : Abelian BranchQuotient := abelian QBranch RightBranchClass

private instance : PreservesFiniteLimits QBranch := preservesFiniteLimits QBranch RightBranchClass

private instance : PreservesFiniteColimits QBranch := preservesFiniteColimits QBranch RightBranchClass

private instance : QBranch.PreservesEpimorphisms := preservesEpimorphisms QBranch RightBranchClass

private instance : QBranch.PreservesMonomorphisms := preservesMonomorphisms QBranch RightBranchClass

private instance : QBranch.EssSurj := Localization.essSurj QBranch WBranch

private instance : PreservesLimits QBranch := by
  letI (ι : Type) := quotient_preserves_products I QBranch ι
  exact preservesLimits_of_preservesEqualizers_and_products QBranch

private instance : PreservesColimits QBranch := by
  letI (ι : Type) := quotient_preserves_coproducts I QBranch ι
  exact preservesColimits_of_preservesCoequalizers_and_coproducts QBranch

private instance : QBranch.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_isCoseparating
    (isCoseparator_coseparator (ModuleCat.{0} T)) QBranch

private instance : QBranch.IsLeftAdjoint :=
  isLeftAdjoint_of_preservesColimits_of_isSeparating
    (isSeparator_separator (ModuleCat.{0} T)) QBranch

private def UBranch := QBranch.leftAdjoint
private def SBranch := QBranch.rightAdjoint

private def UAdj : UBranch ⊣ QBranch := Adjunction.ofIsRightAdjoint QBranch
private def SAdj : QBranch ⊣ SBranch := Adjunction.ofIsLeftAdjoint QBranch

private instance : UBranch.Additive := UAdj.left_adjoint_additive

private instance : IsIso UAdj.unit := localization_adj_unit_isIso WBranch UAdj
private instance : IsIso SAdj.counit := localization_counit_isIso WBranch SAdj

private instance : UBranch.Full := UAdj.fullyFaithfulLOfIsIsoUnit.full
private instance : UBranch.Faithful := UAdj.fullyFaithfulLOfIsIsoUnit.faithful
private instance : SBranch.Full := SAdj.fullyFaithfulROfIsIsoCounit.full
private instance : SBranch.Faithful := SAdj.fullyFaithfulROfIsIsoCounit.faithful

private instance : Coreflective UBranch where
  R := QBranch
  adj := UAdj

private instance : Reflective SBranch where
  L := QBranch
  adj := SAdj

private instance : HasLimits BranchQuotient := hasLimits_of_coreflective UBranch

private instance : HasColimits BranchQuotient := hasColimits_of_reflective SBranch

private instance : AB4StarOfSize.{0} BranchQuotient where
  ofShape α := UAdj.hasExactLimitsOfShape (Discrete α)

private lemma branch_regular_separator : IsSeparator (ModuleCat.of T T) := by
  rw [isSeparator_def]
  intro X Y f g h
  ext x
  have he := congrArg (fun k : ModuleCat.of T T ⟶ Y ↦ k.hom 1)
    (h (ModuleCat.ofHom (LinearMap.toSpanSingleton T X x)))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply_one] using he

private lemma quotient_regular_separator : IsSeparator (QBranch.obj (ModuleCat.of T T)) := by
  rw [isSeparator_def]
  intro X Y f g h
  apply SBranch.map_injective
  apply branch_regular_separator.def
  intro k
  apply (SAdj.homEquiv (ModuleCat.of T T) Y).symm.injective
  simpa only [Adjunction.homEquiv_naturality_right_symm] using
    h ((SAdj.homEquiv (ModuleCat.of T T) X).symm k)

private instance : HasSeparator BranchQuotient :=
  ⟨⟨_, quotient_regular_separator⟩⟩

private instance : IsGrothendieckAbelian.{0} BranchQuotient where
  ab5OfSize := ⟨fun J _ _ ↦ SAdj.hasExactColimitsOfShape J⟩

end

noncomputable section

open OMA.S_mo_332681

/- Pulling back along the adjunction unit lifts subobjects of the quotient object. -/
private lemma quotient_noetherian {A : ModuleCat.{0} T} [IsNoetherianObject A] :
    IsNoetherianObject (QBranch.obj A) := by
  let u : A ⟶ SBranch.obj (QBranch.obj A) := SAdj.unit.app A
  have hu : IsIso (QBranch.map u) := by
    haveI : IsIso (QBranch.map u ≫ SAdj.counit.app (QBranch.obj A)) := by
      rw [show QBranch.map u ≫ SAdj.counit.app (QBranch.obj A) = 𝟙 _ from
        SAdj.left_triangle_components A]
      infer_instance
    exact IsIso.of_isIso_comp_right (QBranch.map u) (SAdj.counit.app (QBranch.obj A))
  let k (p : Subobject (QBranch.obj A)) := pullback.snd (SBranch.map p.arrow) u
  have hk (p : Subobject (QBranch.obj A)) : Mono (k p) := inferInstance
  let liftSub (p : Subobject (QBranch.obj A)) := Subobject.mk (k p)
  have hmono : Monotone liftSub := by
    intro p q hpq
    apply Subobject.mk_le_mk_of_comm
      (pullback.lift (pullback.fst (SBranch.map p.arrow) u ≫ SBranch.map (Subobject.ofLE p q hpq))
        (k p) ?_)
    · apply pullback.lift_snd
    · rw [Category.assoc, ← SBranch.map_comp, Subobject.ofLE_arrow, pullback.condition]
  have hfst (p : Subobject (QBranch.obj A)) :
      IsIso (QBranch.map (pullback.fst (SBranch.map p.arrow) u)) :=
    ((IsPullback.of_hasPullback (SBranch.map p.arrow) u).map QBranch).isIso_fst_of_isIso
  let e (p : Subobject (QBranch.obj A)) :=
    asIso (QBranch.map (pullback.fst (SBranch.map p.arrow) u)) ≪≫
      asIso (SAdj.counit.app (p : BranchQuotient))
  have he (p : Subobject (QBranch.obj A)) : (e p).hom ≫ p.arrow = QBranch.map (k p) := by
    change (QBranch.map (pullback.fst (SBranch.map p.arrow) u) ≫
      SAdj.counit.app (p : BranchQuotient)) ≫ p.arrow = _
    rw [Category.assoc]
    erw [← SAdj.counit.naturality p.arrow]
    change QBranch.map (pullback.fst (SBranch.map p.arrow) u) ≫
      QBranch.map (SBranch.map p.arrow) ≫ SAdj.counit.app (QBranch.obj A) = _
    rw [← QBranch.map_comp_assoc, pullback.condition, QBranch.map_comp, Category.assoc]
    change QBranch.map (k p) ≫ QBranch.map (SAdj.unit.app A) ≫
      SAdj.counit.app (QBranch.obj A) = _
    rw [show QBranch.map (SAdj.unit.app A) ≫ SAdj.counit.app (QBranch.obj A) = 𝟙 _ from
      SAdj.left_triangle_components A]
    exact Category.comp_id _
  have hreflect {p q : Subobject (QBranch.obj A)} (h : liftSub p ≤ liftSub q) : p ≤ q := by
    let f := Subobject.ofMkLEMk (k p) (k q) h
    have hf : f ≫ k q = k p := Subobject.ofMkLEMk_comp h
    rw [← Subobject.mk_arrow p, ← Subobject.mk_arrow q]
    apply Subobject.mk_le_mk_of_comm ((e p).inv ≫ QBranch.map f ≫ (e q).hom)
    rw [Category.assoc, Category.assoc, he q, ← QBranch.map_comp, hf, ← he p,
      Iso.inv_hom_id_assoc]
  refine (isNoetherianObject_iff_not_strictMono _).2 fun f hf ↦
    not_strictMono_of_isNoetherianObject (liftSub ∘ f) ?_
  intro i j hij
  exact lt_of_le_not_ge (hmono (hf hij).le) (fun h ↦ (hf hij).not_ge (hreflect h))

private lemma quotient_noetherian_generator :
    HasGeneratingFamily.{0} (fun X : BranchQuotient ↦ IsNoetherianObject X) := by
  haveI : IsNoetherianRing T := nodeRing_noetherian
  haveI : IsNoetherianObject (ModuleCat.of T T) := by
    refine (isNoetherianObject_iff_not_strictMono _).2 fun f hf ↦
      not_strictMono_of_wellFoundedGT ((ModuleCat.subobjectModule (ModuleCat.of T T)) ∘ f)
        ((ModuleCat.subobjectModule (ModuleCat.of T T)).strictMono.comp hf)
  refine ⟨PUnit, fun _ ↦ QBranch.obj (ModuleCat.of T T), fun _ ↦ quotient_noetherian, ?_⟩
  intro X Y f g h
  apply quotient_regular_separator.def
  intro k
  exact h _ ⟨PUnit.unit⟩ k

end

noncomputable section

open OMA.S_mo_332681 Opposite
open scoped BigOperators

private def freeCofan {R : Type} [Ring R] (ι : Type) :
    Cofan (fun _ : ι ↦ ModuleCat.of R R) :=
  Cofan.mk (ModuleCat.of R (ι →₀ R)) fun i ↦ ModuleCat.ofHom (Finsupp.lsingle i)

private def freeCofanIsColimit {R : Type} [Ring R] (ι : Type) :
    IsColimit (freeCofan (R := R) ι) := by
  let d (s : Cofan fun _ : ι ↦ ModuleCat.of R R) : ModuleCat.of R (ι →₀ R) ⟶ s.pt :=
    ModuleCat.ofHom (Finsupp.linearCombination R (fun i ↦ (s.ι.app ⟨i⟩).hom (1 : R)))
  have hd (s : Cofan fun _ : ι ↦ ModuleCat.of R R) (i : ι) :
      (freeCofan (R := R) ι).ι.app ⟨i⟩ ≫ d s = s.ι.app ⟨i⟩ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change Finsupp.linearCombination R _ (Finsupp.single i r) = (s.ι.app ⟨i⟩).hom r
    rw [Finsupp.linearCombination_single, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  refine ⟨d, fun s ⟨i⟩ ↦ hd s i, fun s f hf ↦ ?_⟩
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  exact congrArg ModuleCat.Hom.hom ((hf ⟨i⟩).trans (hd s i).symm)

private lemma small_projective_retract {R : Type} [Ring R] (P : ModuleCat.{0} R)
    (hP : IsSmallProjective.{0} P) :
    ∃ (n : Type) (_ : Fintype n) (s : P ⟶ ModuleCat.of R (n → R))
      (r : ModuleCat.of R (n → R) ⟶ P), s ≫ r = 𝟙 P := by
  classical
  let A := ModuleCat.of R R
  let B := ModuleCat.of R (P →₀ R)
  let e : B ⟶ P := ModuleCat.ofHom (Finsupp.linearCombination R id)
  haveI : Epi e := (ModuleCat.epi_iff_surjective e).2 (Finsupp.linearCombination_id_surjective R P)
  letI : Projective P := hP.1
  let s : P ⟶ B := Projective.factorThru (𝟙 P) e
  have hs : s ≫ e = 𝟙 P := Projective.factorThru_comp (𝟙 P) e
  let H := preadditiveCoyoneda.obj (op P)
  letI : PreservesColimitsOfShape (Discrete (↑P)) H := hP.2 P
  let inj (i : P) : A ⟶ B := ModuleCat.ofHom (Finsupp.lsingle i)
  have hH : IsColimit (Cofan.mk (H.obj B) (fun i ↦ H.map (inj i))) :=
    isColimitCofanMkObjOfIsColimit H (fun _ : P ↦ A) inj (freeCofanIsColimit (R := R) P)
  let G := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat
  let j (i : P) :
      AddCommGrpCat.of (P ⟶ A) ⟶ AddCommGrpCat.of ((↑P) →₀ (P ⟶ A)) :=
    G.map (ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) i))
  have hG : IsColimit (Cofan.mk (AddCommGrpCat.of ((↑P) →₀ (P ⟶ A))) j) :=
    isColimitCofanMkObjOfIsColimit G (fun _ : P ↦ ModuleCat.of ℤ (P ⟶ A))
      (fun i ↦ ModuleCat.ofHom (Finsupp.lsingle i)) (ModuleCat.finsuppCoconeIsColimit ℤ (P ⟶ A) P)
  -- Apply the preserved coproduct isomorphism to the section of the free cover.
  let g : AddCommGrpCat.of ((↑P) →₀ (P ⟶ A)) ≅ H.obj B :=
    hG.coconePointUniqueUpToIso hH
  let t : (↑P) →₀ (P ⟶ A) := g.inv s
  have hgs : g.hom t = s := by
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom g.inv_hom_id) s
  have hg (i : P) (f : P ⟶ A) : g.hom (Finsupp.single i f) = f ≫ inj i := by
    have he := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (hG.comp_coconePointUniqueUpToIso_hom hH ⟨i⟩)) f
    exact he
  let gmap : ((↑P) →₀ (P ⟶ A)) →+ (P ⟶ B) := g.hom.hom
  have hsum : (∑ i ∈ t.support, t i ≫ inj i) = s := by
    calc
      _ = ∑ i ∈ t.support, gmap (Finsupp.single i (t i)) :=
        Finset.sum_congr rfl (fun i _ ↦ (hg i (t i)).symm)
      _ = gmap (∑ i ∈ t.support, Finsupp.single i (t i)) := (map_sum gmap _ _).symm
      _ = gmap t := congrArg gmap (Finsupp.sum_single t)
      _ = s := hgs
  let n := ↑t.support
  let a : P ⟶ ModuleCat.of R (n → R) :=
    ModuleCat.ofHom (LinearMap.pi fun i : n ↦ (t i.val).hom)
  let b : ModuleCat.of R (n → R) ⟶ P :=
    ∑ i : n, ModuleCat.ofHom ((LinearMap.toSpanSingleton R P i.val).comp (LinearMap.proj i))
  refine ⟨n, inferInstance, a, b, ?_⟩
  have hei (i : P) : inj i ≫ e = ModuleCat.ofHom (LinearMap.toSpanSingleton R P i) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact Finsupp.linearCombination_single _ _ _
  have hab : a ≫ b = ∑ i ∈ t.support, t i ≫ inj i ≫ e := by
    rw [show b = ∑ i : n, ModuleCat.ofHom ((LinearMap.toSpanSingleton R P i.val).comp
      (LinearMap.proj i)) from rfl, Preadditive.comp_sum, ← Finset.sum_attach t.support]
    apply Finset.sum_congr rfl
    intro i _
    rw [hei]
    rfl
  calc
    a ≫ b = (∑ i ∈ t.support, t i ≫ inj i) ≫ e := by
      rw [hab, Preadditive.sum_comp]
      simp only [Category.assoc]
    _ = 𝟙 P := by rw [hsum, hs]

private lemma quotient_small_projective_lift (P : BranchQuotient)
    (hP : IsSmallProjective.{0} P) : IsSmallProjective.{0} (UBranch.obj P) := by
  refine ⟨UAdj.map_projective P hP.1, fun ι ↦ ?_⟩
  let F := preadditiveCoyoneda.obj (op P)
  let G := preadditiveCoyoneda.obj (op (UBranch.obj P))
  letI : PreservesColimitsOfShape (Discrete ι) F := hP.2 ι
  have iso : G ≅ QBranch ⋙ F := by
    refine NatIso.ofComponents (fun X ↦ (UAdj.homAddEquiv P X).toAddCommGrpIso) ?_
    intro X Y f
    ext g
    exact UAdj.homEquiv_naturality_right g f
  exact preservesColimitsOfShape_of_natIso iso.symm

end

noncomputable section

open OMA.S_mo_332681 ObjectProperty.SerreClassLocalization

private lemma quotient_branch_zero : IsZero (QBranch.obj (branchModule branchZero)) := by
  apply (isZero_obj_iff QBranch RightBranchClass _).2
  intro r hr x
  change branchZero r * (show ℚ from x) = 0
  rw [RingHom.mem_ker.mp hr, zero_mul]

private lemma quotient_branch_one_nonzero : ¬ IsZero (QBranch.obj (branchModule branchOne)) := by
  intro h
  have hm := (isZero_obj_iff QBranch RightBranchClass _).1 h
  have hz := hm testElt (RingHom.mem_ker.mpr testElt_zero) (1 : ℚ)
  change branchOne testElt * (1 : ℚ) = 0 at hz
  rw [testElt_one, mul_one] at hz
  exact one_ne_zero hz

private lemma quotient_branch_one_orthogonal (P : BranchQuotient) (hP : IsSmallProjective.{0} P)
    (f : P ⟶ QBranch.obj (branchModule branchOne)) : f = 0 := by
  classical
  have h0 (g : UBranch.obj P ⟶ branchModule branchZero) : g = 0 := by
    apply (UAdj.homEquiv P (branchModule branchZero)).injective
    exact quotient_branch_zero.eq_of_tgt _ _
  obtain ⟨n, hn, s, r, hs⟩ := small_projective_retract _ (quotient_small_projective_lift P hP)
  let g := (UAdj.homEquiv P (branchModule branchOne)).symm f
  have hg : g = 0 := branch_one_vanishes_on_summand s r hs h0 g
  rw [← (UAdj.homEquiv P (branchModule branchOne)).apply_symm_apply f]
  change UAdj.homEquiv P (branchModule branchOne) g = 0
  rw [hg, UAdj.homAddEquiv_zero]

private lemma quotient_no_small_projective_generators :
    ¬ HasGeneratingFamily.{0} (fun X : BranchQuotient ↦ IsSmallProjective.{0} X) := by
  rintro ⟨ι, G, hG, hSep⟩
  apply quotient_branch_one_nonzero
  rw [IsZero.iff_id_eq_zero]
  apply hSep
  rintro _ ⟨i⟩ f
  simp only [quotient_branch_one_orthogonal (G i) (hG i) f, Limits.zero_comp]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332681.main) := by
  intro h
  exact quotient_no_small_projective_generators (h BranchQuotient quotient_noetherian_generator)

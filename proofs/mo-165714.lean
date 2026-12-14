import OMAStatements.S_mo_165714

/-
Crux. For every universe u, put R = ULift of ZMod 4 at level u.
Let A be the integer-graded complex with the regular right R-module in
every degree and every adjacent differential multiplication by 2.
Let C be the integer-graded complex with ULift of ZMod 2 in every degree,
regarded as a left R-module via reduction modulo 2, and all differentials zero.
Then ¬ IsZero ((tensorComplex A C).homology (0 : ℤ)).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct
open OMA.S_mo_165714

universe u
noncomputable section

private abbrev regular (R : Type u) [Ring R] : ModuleCat.{u} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ

private def actionPair {R : Type u} [Ring R] (N : ModuleCat.{u} R) :
    Rᵐᵒᵖ →ₗ[ℤ] N →ₗ[ℤ] N :=
  LinearMap.mk₂ ℤ (fun m n => m.unop • n)
    (fun a b n => add_smul a.unop b.unop n)
    (fun z a n => by
      change (z • a.unop) • n = z • (a.unop • n)
      exact smul_assoc z a.unop n)
    (fun a x y => smul_add a.unop x y)
    (fun z a n => smul_comm a.unop z n)

private def regularEval {R : Type u} [Ring R] (N : ModuleCat.{u} R) :
    balancedTensor (regular R) N →ₗ[ℤ] N :=
  (balancing (regular R) N).liftQ (TensorProduct.lift (actionPair N)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, m, n, rfl⟩
    change TensorProduct.lift (actionPair N)
      (((MulOpposite.op a * m) ⊗ₜ[ℤ] n) - m ⊗ₜ[ℤ] (a • n)) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, sub_eq_zero]
    change (m.unop * a) • n = m.unop • (a • n)
    exact mul_smul _ _ _)

private def regularInsert {R : Type u} [Ring R] (N : ModuleCat.{u} R) :
    N →ₗ[ℤ] balancedTensor (regular R) N :=
  (balancing (regular R) N).mkQ.comp (TensorProduct.mk ℤ Rᵐᵒᵖ N 1)

private lemma regularEval_insert {R : Type u} [Ring R] (N : ModuleCat.{u} R) (n : N) :
    regularEval N (regularInsert N n) = n :=
  one_smul R n

private lemma regularEval_injective {R : Type u} [Ring R] (N : ModuleCat.{u} R) :
    Function.Injective (regularEval N) := by
  have h : (regularInsert N).comp (regularEval N) = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change (balancing (regular R) N).mkQ (1 ⊗ₜ[ℤ] (m.unop • n)) =
      (balancing (regular R) N).mkQ (m ⊗ₜ[ℤ] n)
    symm
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨m.unop, 1, n, by simp⟩
  have hinv : Function.LeftInverse (regularInsert N) (regularEval N) :=
    fun x => LinearMap.congr_fun h x
  exact hinv.injective

private lemma regular_flat (R : Type u) [Ring R] : RightFlat (regular R) := by
  intro N N' g hg x y hxy
  have h : (regularEval N').comp (balancedMap (𝟙 (regular R)) g) =
      (g.hom.restrictScalars ℤ).comp (regularEval N) := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change m.unop • g.hom n = g.hom (m.unop • n)
    exact (g.hom.map_smul m.unop n).symm
  apply regularEval_injective N
  apply hg
  exact (LinearMap.congr_fun h x).symm.trans
    ((congrArg (regularEval N') hxy).trans (LinearMap.congr_fun h y))

private abbrev R4 := ULift.{u} (ZMod 4)
private abbrev N2 := ULift.{u} (ZMod 2)

private def reduceModTwo : R4.{u} →+* N2.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).comp ULift.ringEquiv.toRingHom)

local instance : Module R4.{u} N2.{u} := Module.compHom _ reduceModTwo

private abbrev modTwo : ModuleCat.{u} R4.{u} := ModuleCat.of R4.{u} N2.{u}

private def twice : regular R4.{u} ⟶ regular R4.{u} :=
  ModuleCat.ofHom
    { toFun := fun x => x * 2
      map_add' := fun x y => add_mul x y 2
      map_smul' := fun a x => mul_assoc a x 2 }

private lemma twice_twice : twice.{u} ≫ twice.{u} = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * 2) * 2 = 0
  rw [mul_assoc, show (2 : R4.{u}ᵐᵒᵖ) * 2 = 0 by rfl, mul_zero]

private abbrev A : ChainComplex (ModuleCat.{u} R4.{u}ᵐᵒᵖ) ℤ :=
  ChainComplex.of (fun _ => regular R4.{u}) (fun _ => twice.{u}) (fun _ => twice_twice.{u})

private abbrev C : ChainComplex (ModuleCat.{u} R4.{u}) ℤ where
  X _ := modTwo.{u}
  d _ _ := 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

private lemma A_d_succ (j : ℤ) : A.{u}.d (j + 1) j = twice.{u} :=
  ChainComplex.of_d (fun _ : ℤ => regular R4.{u}) (fun _ => twice.{u}) j

private lemma A_d_pred (j : ℤ) : A.{u}.d j (j - 1) = twice.{u} := by
  have he : j = (j - 1) + 1 := by omega
  let d : ℤ → (regular R4.{u} ⟶ regular R4.{u}) := fun i => A.{u}.d i (j - 1)
  exact (congrArg d he).trans (A_d_succ (j - 1))

private lemma A_acyclic (j : ℤ) : IsZero (A.{u}.homology j) := by
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  apply (A.{u}.exactAt_iff' (i := j + 1) (j := j) (k := j - 1)
    ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' (by change j - 1 + 1 = j; omega))).mpr
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (A.{u}.d (j + 1) j).hom =
    LinearMap.ker (A.{u}.d j (j - 1)).hom
  rw [A_d_succ, A_d_pred]
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    change (y * 2) * 2 = 0
    rw [mul_assoc, show (2 : R4.{u}ᵐᵒᵖ) * 2 = 0 by rfl, mul_zero]
  · intro hx
    have h : ∀ a : ZMod 4, 2 * a = 0 → ∃ b : ZMod 4, 2 * b = a := by decide
    obtain ⟨y, hy⟩ := h x.unop.down (congrArg (fun a : R4.{u}ᵐᵒᵖ => a.unop.down) hx)
    exact ⟨MulOpposite.op (ULift.up y), congrArg (fun a : ZMod 4 => MulOpposite.op (ULift.up a)) hy⟩

private abbrev T := tensorComplex A.{u} C.{u}

private lemma twice_tensor :
    ((balancedTensorFunctor (R := R4.{u})).map twice.{u}).app modTwo.{u} = 0 := by
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply TensorProduct.ext'
  intro m n
  apply regularEval_injective modTwo.{u}
  change ((m * 2).unop : R4.{u}) • n = regularEval modTwo.{u} 0
  rw [map_zero]
  change reduceModTwo ((m * 2).unop : R4.{u}) * n = 0
  change reduceModTwo (2 * m.unop : R4.{u}) * n = 0
  rw [map_mul, show reduceModTwo (2 : R4.{u}) = 0 by rfl, zero_mul, zero_mul]

private lemma tensor_d_zero (i j : ℤ) : T.{u}.d i j = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro s t h
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq' A.{u} C.{u} balancedTensorFunctor
      (ComplexShape.down ℤ) (i₁ := s) (i₁' := s - 1) (by change s - 1 + 1 = s; omega) t j,
    HomologicalComplex.mapBifunctor.d₂_eq' A.{u} C.{u} balancedTensorFunctor
      (ComplexShape.down ℤ) s (i₂ := t) (i₂' := t - 1) (by change t - 1 + 1 = t; omega) j,
    A_d_pred, twice_tensor]
  have ht : C.{u}.d t (t - 1) = 0 := rfl
  simp [ht]

private def tensorTest : T.{u}.X 0 ⟶ ModuleCat.of ℤ N2.{u} :=
  HomologicalComplex.mapBifunctorDesc (K₁ := A.{u}) (K₂ := C.{u})
    (F := balancedTensorFunctor) (c := ComplexShape.down ℤ)
    (fun _ _ _ => ModuleCat.ofHom (regularEval modTwo.{u}))

private lemma tensorTerm_nonzero : ¬ IsZero (T.{u}.X 0) := by
  intro hz
  let ι := HomologicalComplex.ιMapBifunctor A.{u} C.{u} balancedTensorFunctor
    (ComplexShape.down ℤ) 0 0 0 (by rfl)
  have hcomp : ι ≫ tensorTest.{u} = ModuleCat.ofHom (regularEval modTwo.{u}) :=
    HomologicalComplex.ι_mapBifunctorDesc (K₁ := A.{u}) (K₂ := C.{u})
      (F := balancedTensorFunctor) (c := ComplexShape.down ℤ)
      (fun _ _ _ => ModuleCat.ofHom (regularEval modTwo.{u})) 0 0 (by rfl)
  have hzero : tensorTest.{u} = 0 := hz.eq_of_src _ _
  have hcompZero : ι ≫ tensorTest.{u} = 0 := by
    rw [hzero] <;> exact comp_zero
  have h : ModuleCat.ofHom (regularEval modTwo.{u}) = 0 :=
    hcomp.symm.trans hcompZero
  have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h)
    (regularInsert modTwo.{u} (1 : N2.{u}))
  change regularEval modTwo.{u} (regularInsert modTwo.{u} (1 : N2.{u})) = 0 at h'
  rw [regularEval_insert] at h'
  exact one_ne_zero h'

private lemma tensorHomology_nonzero : ¬ IsZero (T.{u}.homology 0) := by
  intro hz
  have he := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hz
  have he' := (T.{u}.exactAt_iff' (i := 1) (j := 0) (k := -1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl))
    ((ComplexShape.down ℤ).next_eq' (by rfl))).mp he
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at he'
  change LinearMap.range (T.{u}.d 1 0).hom = LinearMap.ker (T.{u}.d 0 (-1)).hom at he'
  rw [tensor_d_zero, tensor_d_zero, ModuleCat.hom_zero, ModuleCat.hom_zero,
    LinearMap.range_zero, LinearMap.ker_zero] at he'
  refine tensorTerm_nonzero (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩)
  have h (z : T.{u}.X 0) : z = 0 :=
    (Submodule.mem_bot ℤ).mp (he' ▸ (Submodule.mem_top : z ∈ ⊤))
  exact (h x).trans (h y).symm

private lemma tensorZero {R : Type u} [Ring R] {M : ModuleCat.{u} Rᵐᵒᵖ}
    (hM : IsZero M) (N : ModuleCat.{u} R) :
    IsZero ((balancedTensorRight M).obj N) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h := congrArg (fun (f : M ⟶ M) =>
    ((balancedTensorFunctor (R := R)).map f).app N) (hM.eq_of_src (𝟙 M) 0)
  change 𝟙 (((balancedTensorFunctor (R := R)).obj M).obj N) = 0
  simpa using h

private lemma torZero {R : Type u} [Ring R] {M : ModuleCat.{u} Rᵐᵒᵖ}
    (hM : IsZero M) (N : ModuleCat.{u} R) (p : ℕ) :
    IsZero (tor p M N) := by
  let P := projectiveResolution N
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (balancedTensorRight M) p)
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  exact tensorZero hM _

private lemma diagonalZero (p : ℕ) (q : ℤ) : IsZero (torDiagonal A.{u} C.{u} p q) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sigma.hom_ext
  intro i
  exact (torZero (A_acyclic i.val.1) (C.homology i.val.2) p).eq_of_src _ _

private lemma filtrationZero (E : HomologySpectralSequence.{u}) (H : ℤ → ModuleCat.{u} ℤ)
    (hE : ∀ b, IsZero ((E.page 2).X b)) (h : ConvergesTo E H) :
    IsZero (H 0) := by
  obtain ⟨P, F, hmono, hbounded, hgr⟩ := h
  have hlim (b : Bidegree) : IsZero (P.limit b) := by
    letI : Subsingleton ((E.page 2).X b) := ModuleCat.isZero_iff_subsingleton.mp (hE b)
    exact ModuleCat.isZero_iff_subsingleton.mpr (by
      change Subsingleton (_ ⧸ _)
      infer_instance)
  have hstep (p : ℤ) : F 0 (p + 1) ≤ F 0 p := by
    obtain ⟨e⟩ := hgr (p + 1) (-(p + 1))
    have hz := (hlim _).of_iso e.symm
    have hs : IsZero (subquotient (F 0 (p + 1)) (F 0 p)) := by
      have hsum : (p + 1 : ℤ) + -(p + 1) = 0 := by omega
      have hpred : (p + 1 : ℤ) - 1 = p := by omega
      exact Eq.mp (congrArg₂ (fun n k => IsZero (subquotient (F n (p + 1)) (F n k)))
        hsum hpred) hz
    intro x hx
    letI : Module ℤ (F 0 (p + 1)) := (F 0 (p + 1)).module
    haveI := ModuleCat.isZero_iff_subsingleton.mp hs
    have hq : (Submodule.Quotient.mk (⟨x, hx⟩ : F 0 (p + 1)) :
        (F 0 (p + 1)) ⧸ (F 0 p).comap (F 0 (p + 1)).subtype) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero ((F 0 p).comap (F 0 (p + 1)).subtype)).mp hq
  have ha := antitone_int_of_succ_le hstep
  obtain ⟨l, v, hl, hv⟩ := hbounded 0
  have he : F 0 l = F 0 v := by
    rcases le_total l v with h | h
    · exact le_antisymm (hmono 0 h) (ha h)
    · exact le_antisymm (ha h) (hmono 0 h)
  have hb : (⊤ : Submodule ℤ (H 0)) = ⊥ := hv.symm.trans (he.symm.trans hl)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y => ((Submodule.mem_bot ℤ).mp (hb ▸ (Submodule.mem_top : x ∈ ⊤))).trans
      ((Submodule.mem_bot ℤ).mp (hb ▸ (Submodule.mem_top : y ∈ ⊤))).symm⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165714.main) := by
  intro h
  obtain ⟨E, hneg, hdiag, hconv⟩ := h R4 A C (fun _ => regular_flat R4)
  apply tensorHomology_nonzero
  refine filtrationZero E (fun n => T.homology n) ?_ hconv
  rintro ⟨p, q⟩
  by_cases hp : p < 0
  · exact hneg 2 le_rfl p q hp
  · obtain ⟨e⟩ := hdiag p.toNat q
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ p)] at e
    exact (diagonalZero p.toNat q).of_iso e

import OMAStatements.S_mo_166127

noncomputable section
open Set Topology InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace OMA.S_mo_166127

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem mem_preann (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) (e : E) :
    e ∈ preann D M ↔ ∀ T : M, D T.val e=0 := by
  constructor
  · intro h T; exact congrArg (fun f : StrongDual ℂ (WeakBilin (pairing D M)) => f T) h
  · intro h; apply ContinuousLinearMap.ext; exact h

theorem ann_closed (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) :
    IsClosed ((preann D M : Submodule ℂ E) : Set E) := by
  have eq : (preann D M : Set E) = ⋂ T : M, {x | D T.val x=0} := by
    ext e; simp [mem_preann]
  rw [eq]; exact isClosed_iInter fun T => isClosed_eq (D T.val).continuous continuous_const

def quotEval (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) (T : M) :
    StrongDual ℂ (E ⧸ preann D M) :=
  (preann D M).liftQL (D T.val) (fun e h => (mem_preann D M e).1 h T)

theorem eval_mk (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) (T : M) (e : E) :
    quotEval D M T ((preann D M).mkQ e) = D T.val e := rfl

theorem pull_norm {S : Submodule ℂ E} (L : StrongDual ℂ (E ⧸ S)) :
    ‖L.comp S.mkQL‖ = ‖L‖ := by
  apply le_antisymm
  · apply (L.comp S.mkQL).opNorm_le_bound (norm_nonneg L); intro e
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le _ _) (norm_nonneg _))
  · apply L.opNorm_le_bound (norm_nonneg (L.comp S.mkQL)); intro q
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨e,he,he'⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε (by positivity : 0 < ‖L.comp S.mkQL‖+1))
    have h : ‖L q‖ ≤ ‖L.comp S.mkQL‖ * ‖e‖ := by
      rw [←he]; exact (L.comp S.mkQL).le_opNorm e
    have hb := mul_le_mul_of_nonneg_left he'.le (norm_nonneg (L.comp S.mkQL))
    have hε' : ‖L.comp S.mkQL‖ * (ε/(‖L.comp S.mkQL‖+1)) ≤ ε := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
    linarith [mul_add ‖L.comp S.mkQL‖ ‖q‖ (ε/(‖L.comp S.mkQL‖+1))]

theorem quot_norm (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) (T : M) :
    ‖quotEval D M T‖ = ‖T.val‖ := by
  rw [←pull_norm (quotEval D M T),←D.norm_map T.val]; rfl

theorem representation (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) :
    Function.Surjective (WeakBilin.eval (pairing D M)) := LinearMap.dualEmbedding_surjective _

theorem quotient_representation {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (onto : Function.Surjective f) :
    ∃ i : (V ⧸ LinearMap.ker f) ≃ₗ[ℂ] W, ∀ v, i ((LinearMap.ker f).mkQ v)=f v :=
  ⟨f.quotKerEquivOfSurjective onto,f.quotKerEquivOfSurjective_apply_mk onto⟩

theorem double_ann (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D)
    (M : VonNeumannAlgebra H) (T : Op H) :
    (∀ e ∈ preann D M, D T e=0) ↔ T ∈ M := by
  constructor
  · intro h
    change T ∈ (M : Set (Op H))
    rw [←M.centralizer_centralizer]
    intro C hc
    ext y
    apply ext_inner_left ℂ; intro x
    obtain ⟨a,ha⟩ := hv x (C y)
    obtain ⟨b,hb⟩ := hv (ContinuousLinearMap.adjoint C x) y
    have hx : a-b ∈ preann D M := by
      apply (mem_preann ..).2; intro A
      rw [map_sub,ha,hb,ContinuousLinearMap.adjoint_inner_left]
      have eq := congrArg (fun S : Op H => S y) (hc A.val A.property)
      change A.val (C y)=C (A.val y) at eq
      rw [eq,sub_self]
    have zero := h (a-b) hx
    rw [map_sub,ha,hb,ContinuousLinearMap.adjoint_inner_left,sub_eq_zero] at zero
    exact zero.symm
  · intro h e he; exact (mem_preann D M e).1 he ⟨T,h⟩

theorem onto_quot (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D)
    (M : VonNeumannAlgebra H) : Function.Surjective (quotEval D M) := by
  intro f
  let T := D.symm (f.comp (preann D M).mkQL)
  have ht : D T=f.comp (preann D M).mkQL := D.apply_symm_apply _
  have hT : T ∈ M := by
    apply (double_ann D hv M T).1
    intro e he; rw [ht]
    change f ((preann D M).mkQ e)=0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).2 he,map_zero]
  refine ⟨⟨T,hT⟩,?_⟩; ext q
  obtain ⟨e,rfl⟩ := (preann D M).mkQ_surjective q
  rw [eval_mk]; exact congrArg (fun L : StrongDual ℂ E => L e) ht

def operatorIso (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D) (M : VonNeumannAlgebra H) :
    AlgebraSpace M ≃ₗᵢ[ℂ] StrongDual ℂ (E ⧸ preann D M) := by
  let L : AlgebraSpace M →ₗ[ℂ] StrongDual ℂ (E ⧸ preann D M) := {
    toFun := quotEval D M
    map_add' := by
      intro a b; ext q; obtain ⟨e,rfl⟩ := (preann D M).mkQ_surjective q
      change D (a.val+b.val) e = D a.val e+D b.val e; rw [map_add]; rfl
    map_smul' := by
      intro c a; ext q; obtain ⟨e,rfl⟩ := (preann D M).mkQ_surjective q
      change D (c • a.val) e = c • D a.val e; rw [map_smul]; rfl }
  let f : AlgebraSpace M →ₗᵢ[ℂ] StrongDual ℂ (E ⧸ preann D M) := ⟨L,quot_norm D M⟩
  exact LinearIsometryEquiv.ofSurjective f (onto_quot D hv M)

theorem iso_mk (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D)
    (M : VonNeumannAlgebra H) (T : M) (e : E) :
    operatorIso D hv M T ((preann D M).mkQ e)=D T.val e := rfl

theorem predual_norm (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D)
    (M : VonNeumannAlgebra H) (e : E) :
    ‖restrictTest D M e‖=‖(preann D M).mkQ e‖ := by
  let S := preann D M
  have : IsClosed (S : Set E) := ann_closed D M
  let q := S.mkQ e
  apply le_antisymm
  · apply (restrictTest D M e).opNorm_le_bound (norm_nonneg q); intro T
    have h := (quotEval D M T).le_opNorm q
    rw [quot_norm,mul_comm] at h; exact h
  · obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℂ q
    obtain ⟨T,hT⟩ := onto_quot D hv M f
    have hn : ‖T.val‖ ≤ 1 := by rw [←quot_norm D M T,hT]; exact hf
    have hval : restrictTest D M e T=(‖q‖:ℂ) := (congrArg (fun L : StrongDual ℂ (E ⧸ S) => L q) hT).trans he
    have h := (restrictTest D M e).le_opNorm T
    rw [hval,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg q)] at h
    apply h.trans
    change ‖restrictTest D M e‖ * ‖T.val‖ ≤ ‖restrictTest D M e‖
    simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg (restrictTest D M e))

theorem same_topology {B : Type*} [TopologicalSpace B] (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E)
    (M : VonNeumannAlgebra H) (g : B → WeakBilin (pairing D M)) :
    Continuous g ↔ ∀ q : E ⧸ preann D M, Continuous (fun x => quotEval D M (g x) q) := by
  constructor
  · intro h q
    obtain ⟨e,rfl⟩ := (preann D M).mkQ_surjective q
    exact (WeakBilin.eval_continuous (pairing D M) e).comp h
  · intro h
    exact WeakBilin.continuous_of_continuous_eval _ fun e => h ((preann D M).mkQ e)

def atom (x y : H) : traceForms H :=
  ⟨matrixForm x y,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (x,y)))⟩

theorem atom_bound (x y : H) : ‖atom x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖matrixForm x y‖ ≤ _
  apply (matrixForm x y).opNorm_le_bound (by positivity)
  intro T; change ‖inner ℂ x (T y)‖ ≤ _
  calc
    _ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖*‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring

def pairingForm (f : normDual (traceForms H)) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y => f (atom x y)
    map_add' := by
      intro a b; rw [←map_add]
      apply congrArg f; ext T; change inner ℂ x (T (a+b)) = inner ℂ x (T a)+inner ℂ x (T b)
      rw [map_add,inner_add_right]
    map_smul' := by
      intro c a; change f (atom x (c • a)) = c • f (atom x a)
      rw [←map_smul]; apply congrArg f; ext T
      change inner ℂ x (T (c • a))=c*inner ℂ x (T a); rw [map_smul,inner_smul_right] }
  map_add' := by
    intro a b; ext y
    change f (atom (a+b) y)=f (atom a y)+f (atom b y)
    rw [←map_add]; apply congrArg f; ext T; exact inner_add_left _ _ _
  map_smul' := by
    intro c a; ext y
    change f (atom (c • a) y)=conj c • f (atom a y)
    rw [←map_smul]; apply congrArg f; ext T; exact inner_smul_left _ _ _

def operatorOf (f : normDual (traceForms H)) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint <| continuousLinearMapOfBilin <|
    (pairingForm f).mkContinuous₂ ‖f‖ (fun x y =>
      (f.le_opNorm (atom x y)).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (atom_bound x y) (norm_nonneg f))

theorem matrix_operator (f : normDual (traceForms H)) (x y : H) :
    inner ℂ x (operatorOf f y) = f (atom x y) := by
  rw [operatorOf,ContinuousLinearMap.adjoint_inner_right,continuousLinearMapOfBilin_apply]; rfl

def evalTrace (T : H →L[ℂ] H) : normDual (traceForms H) :=
  (ContinuousLinearMap.apply ℂ ℂ T).comp (traceForms H).subtypeL

theorem eval_operator (f : normDual (traceForms H)) : evalTrace (operatorOf f)=f := by
  let A := evalTrace (operatorOf f)
  have h (x y : H) : A (atom x y)=f (atom x y) := matrix_operator f x y
  let F := A-f
  have hF : IsClosed ((LinearMap.ker F.toLinearMap : Submodule ℂ (traceForms H)) : Set (traceForms H)) := F.isClosed_ker
  have Hcl : IsClosed ((traceForms H).subtype '' (LinearMap.ker F.toLinearMap : Set (traceForms H))) :=
    (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _ hF
  let N := (LinearMap.ker F.toLinearMap).map (traceForms H).subtype
  have sub : traceForms H ≤ N := by
    refine Submodule.topologicalClosure_minimal _ ?_ Hcl
    apply Submodule.span_le.2
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨atom x y,?_,rfl⟩
    change A (atom x y)-f (atom x y)=0
    exact sub_eq_zero.mpr (h x y)
  ext e
  obtain ⟨w,hw,he⟩ := sub e.property
  have : w=e := Subtype.ext he
  subst w; exact sub_eq_zero.mp (show A e - f e=0 from hw)

theorem eval_norm (T : H →L[ℂ] H) : ‖evalTrace T‖=‖T‖ := by
  apply le_antisymm
  · apply (evalTrace T).opNorm_le_bound (norm_nonneg T)
    intro e; exact (e.val.le_opNorm T).trans_eq (mul_comm _ _)
  · apply T.opNorm_le_bound (norm_nonneg (evalTrace T)); intro y
    have he := (evalTrace T).le_opNorm (atom (T y) y)
    change ‖inner ℂ (T y) (T y)‖ ≤ _ at he
    rw [inner_self_eq_norm_sq_to_K,norm_pow] at he
    have hb := mul_le_mul_of_nonneg_left (atom_bound (T y) y) (norm_nonneg (evalTrace T))
    have h2 : ‖T y‖^2 ≤ ‖evalTrace T‖*(‖T y‖*‖y‖) := by simpa using he.trans hb
    rcases (norm_nonneg (T y)).eq_or_lt with h|h
    · rw [←h]; positivity
    · apply (le_of_mul_le_mul_left · h)
      nlinarith

def traceDual (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] normDual (traceForms H) := by
  let L : (H →L[ℂ] H) →ₗ[ℂ] normDual (traceForms H) := {
    toFun := evalTrace
    map_add' := by intro a b; ext e; exact e.val.map_add a b
    map_smul' := by intro c a; ext e; exact e.val.map_smul c a }
  let F : (H →L[ℂ] H) →ₗᵢ[ℂ] normDual (traceForms H) := ⟨L,eval_norm⟩
  exact LinearIsometryEquiv.ofSurjective F fun f => ⟨operatorOf f,eval_operator f⟩

theorem concrete_vectors : vectorsNormal (traceDual H) :=
  fun x y => ⟨atom x y, fun _ => rfl⟩

theorem finite_trace {ι κ : Type*} (b : HilbertBasis ι ℂ H) (x y : κ → H) (s : Finset κ)
    (T : Op H) :
    HasSum (fun i => inner ℂ (b i) ((∑ k ∈ s, rankOne ℂ (y k) (x k)) (T (b i))))
      (∑ k ∈ s, matrixForm (x k) (y k) T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have one := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint T (x k)) (y k)
    simp_rw [ContinuousLinearMap.adjoint_inner_left] at one
    have h := one.add ih
    simp only [Finset.sum_insert hk,add_apply,inner_add_right,rankOne_apply,inner_smul_right]
    exact h

theorem nuclear_test {ι : Type*} (x y : ι → H) (hs : Summable fun i => ‖x i‖*‖y i‖) :
    ∃ e : traceForms H, ∀ T : Op H, HasSum (fun i => inner ℂ (x i) (T (y i))) (e.val T) := by
  let F : ι → traceForms H := fun i => atom (x i) (y i)
  have bound (i : ι) : ‖F i‖ ≤ ‖x i‖*‖y i‖ := atom_bound (x i) (y i)
  have h := Summable.of_norm_bounded (E:=traceForms H) (f:=F) hs bound
  refine ⟨∑' i, atom (x i) (y i),?_⟩
  intro T
  change HasSum (fun i => evalTrace T (atom (x i) (y i))) (evalTrace T (∑' i, atom (x i) (y i)))
  exact (evalTrace T).hasSum h.hasSum

theorem all_ambient_models {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D) :
    ∃ R : E ≃ₗᵢ[ℂ] traceForms H, ∀ e T, (R e).val T=D T e := by
  let J : E →ₗ[ℂ] StrongDual ℂ (Op H) := {
    toFun := fun e => (ContinuousLinearMap.apply ℂ ℂ e).comp D.toContinuousLinearEquiv.toContinuousLinearMap
    map_add' := by intro a b; ext T; exact (D T).map_add a b
    map_smul' := by intro c a; ext T; exact (D T).map_smul c a }
  have hnorm (e : E) : ‖J e‖=‖e‖ := by
    apply le_antisymm
    · apply (J e).opNorm_le_bound (norm_nonneg e); intro T
      exact ((D T).le_opNorm e).trans_eq (by rw [D.norm_map,mul_comm])
    · obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℂ e
      let T := D.symm f
      have ht : ‖T‖ ≤ 1 := (D.symm.norm_map f).trans_le hf
      have h : J e T=(‖e‖:ℂ) := by change D (D.symm f) e = _; rw [D.apply_symm_apply]; exact he
      have hb := (J e).le_opNorm T
      rw [h,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg e)] at hb
      exact hb.trans (by simpa using mul_le_mul_of_nonneg_left ht (norm_nonneg (J e)))
  let I : E →ₗᵢ[ℂ] StrongDual ℂ (Op H) := ⟨J,hnorm⟩
  have hv' (x y : H) : matrixForm x y ∈ J.range := by
    obtain ⟨e,he⟩ := hv x y
    exact ⟨e,ContinuousLinearMap.ext (he ·)⟩
  have hsub : traceForms H ≤ J.range := by
    apply Submodule.topologicalClosure_minimal _ _ I.isometry.isClosedEmbedding.isClosed_range
    exact Submodule.span_le.2 fun _ ⟨p,h⟩ => h ▸ hv' p.1 p.2
  let K := (traceForms H).comap J
  have hK : IsClosed (K : Set E) := (Submodule.isClosed_topologicalClosure _).preimage I.continuous
  have heq : K=⊤ := by
    by_contra h
    obtain ⟨e,he⟩ : ∃ e, e ∉ K := by
      by_contra! hh; exact h (eq_top_iff.2 fun v _ => hh v)
    haveI : IsClosed (K : Set E) := hK
    have ne : K.mkQ e ≠ 0 := fun hh => he ((Submodule.Quotient.mk_eq_zero K).1 hh)
    obtain ⟨f,_,hval⟩ := exists_dual_vector ℂ (K.mkQ e) (norm_ne_zero_iff.mpr ne)
    let T := D.symm (f.comp K.mkQL)
    have ht : D T=f.comp K.mkQL := D.apply_symm_apply _
    have zero : T=0 := by
      ext y; apply ext_inner_left ℂ; intro x
      obtain ⟨a,ha⟩ := hv x y
      have haK : a ∈ K := by
        change J a ∈ traceForms H
        have eq : J a=matrixForm x y := ContinuousLinearMap.ext (ha ·)
        rw [eq]; exact (atom x y).property
      change inner ℂ x (T y)=inner ℂ x 0
      rw [←ha T,ht,inner_zero_right]
      change f (K.mkQ a)=0
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero K).2 haK,map_zero]
    have z : f (K.mkQ e)=0 := by
      change (f.comp K.mkQL) e=0; rw [←ht,zero,map_zero]; rfl
    have hn : (‖K.mkQ e‖ : ℂ)=0 := hval.symm.trans z
    exact ne (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hn))
  have existsAll (e : E) : J e ∈ traceForms H := by
    change e ∈ K; rw [heq]; trivial
  let R : E →ₗᵢ[ℂ] traceForms H := ⟨J.codRestrict _ existsAll,hnorm⟩
  have onto : Function.Surjective R := by
    intro e; obtain ⟨a,ha⟩ := hsub e.property; exact ⟨a,Subtype.ext ha⟩
  exact ⟨LinearIsometryEquiv.ofSurjective R onto,fun _ _ => rfl⟩

theorem describe [CompleteSpace E] (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (hv : vectorsNormal D)
    (M : VonNeumannAlgebra H) : describes D M := by
  refine ⟨ann_closed D M,inferInstance,?_,predual_norm D hv M,representation D M,
    LinearMap.weakBilin_withSeminorms (pairing D M),fun _ _ => rfl,operatorIso D hv M,iso_mk D hv M,?_⟩
  · intro t u
    change Submodule.Quotient.mk t=Submodule.Quotient.mk u ↔ _
    rw [Submodule.Quotient.eq,mem_preann]
    simp only [map_sub,sub_eq_zero]
  · intro B _ g
    exact same_topology D M g

theorem full : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H),
    (∃ D : Op H ≃ₗᵢ[ℂ] normDual (traceForms H), (∀ T e, D T e=e.val T) ∧ describes D M) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E), vectorsNormal D →
      (∃ R : E ≃ₗᵢ[ℂ] traceForms H, ∀ e T, (R e).val T = D T e) ∧ describes D M) ∧
    (∀ (ι κ : Type*) (b : HilbertBasis ι ℂ H) (x y : κ → H) (s : Finset κ) (T : Op H),
      HasSum (fun i => inner ℂ (b i) ((∑ k ∈ s, rankOne ℂ (y k) (x k)) (T (b i))))
        (∑ k ∈ s, matrixForm (x k) (y k) T)) ∧
    (∀ (ι : Type*) (x y : ι → H), (Summable fun i => ‖x i‖*‖y i‖) →
      ∃ e : traceForms H, ∀ T : Op H, HasSum (fun i => inner ℂ (x i) (T (y i))) (e.val T)) := by
  intro H _ _ _ M
  refine ⟨⟨traceDual H,fun _ _ => rfl,describe (traceDual H) concrete_vectors M⟩,?_,
    fun _ _ => finite_trace,fun _ => nuclear_test⟩
  intro E _ _ _ D hv
  exact ⟨all_ambient_models D hv,describe D hv M⟩

end OMA.S_mo_166127

theorem OMA.solution : type_of% @OMA.S_mo_166127.main := by
  exact OMA.S_mo_166127.full

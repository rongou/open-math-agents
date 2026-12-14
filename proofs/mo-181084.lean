import OMAStatements.S_mo_181084
import Mathlib

-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.S_mo_181084.Pf

open OMA.S_mo_181084

section P1

variable (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ) [CharZero k]

lemma average_mul_sym (t : Tensor k A n) (s : symmetric k A n) :
    average k A n (t * (s : Tensor k A n)) = average k A n t * (s : Tensor k A n) := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    map_mul, s.2 _, Finset.sum_mul, smul_mul_assoc]

lemma average_sym (s : symmetric k A n) :
    average k A n (s : Tensor k A n) = (s : Tensor k A n) := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    s.2 _, Finset.sum_const, Finset.card_univ, weight]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast (Fintype.card_pos).ne'

lemma project_coe (t : Tensor k A n) : (project k A n t : Tensor k A n) = average k A n t := rfl

lemma part1 (I : Ideal (symmetric k A n)) (hI : I.IsMaximal) :
    ∃ J : Ideal (Tensor k A n), J.IsMaximal ∧
      J.comap (symmetric k A n).val.toRingHom = I := by
  set J0 : Ideal (Tensor k A n) := Ideal.span ((symmetric k A n).val '' (I : Set _)) with hJ0
  have key : ∀ x ∈ J0, ∀ t : Tensor k A n, project k A n (t * x) ∈ I := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro t
      have : project k A n (t * (symmetric k A n).val s) = project k A n t * s := by
        apply Subtype.ext
        rw [project_coe, Subalgebra.coe_mul, project_coe]
        exact average_mul_sym k A n t s
      rw [this]
      exact I.mul_mem_left _ hs
    | zero => intro t; simp
    | add x y _ _ hx hy => intro t; rw [mul_add, map_add]; exact I.add_mem (hx t) (hy t)
    | smul a x _ hx => intro t; rw [smul_eq_mul, ← mul_assoc]; exact hx (t * a)
  have hne : J0 ≠ ⊤ := by
    intro h
    have h1 : (1 : Tensor k A n) ∈ J0 := h ▸ Submodule.mem_top
    have := key 1 h1 1
    rw [mul_one] at this
    have e : project k A n 1 = 1 := by
      apply Subtype.ext
      rw [project_coe]
      exact average_sym k A n 1
    rw [e] at this
    exact hI.ne_top ((Ideal.eq_top_iff_one I).2 this)
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal J0 hne
  refine ⟨J, hJ, ?_⟩
  have hIJ : I ≤ J.comap (symmetric k A n).val.toRingHom := by
    intro s hs
    exact hle (Ideal.subset_span ⟨s, hs, rfl⟩)
  have hJt : J.comap (symmetric k A n).val.toRingHom ≠ ⊤ := by
    intro h
    apply hJ.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : symmetric k A n) ∈ J.comap (symmetric k A n).val.toRingHom := h ▸ Submodule.mem_top
    simpa using this
  exact (hI.eq_of_le hJt hIJ).symm

end P1

end OMA.S_mo_181084.Pf

namespace OMA.S_mo_181084.Pf

open OMA.S_mo_181084

lemma permute_tprod (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → A) :
    permute k A n σ (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (fun i => f (σ.symm i)) := by
  simp only [permute, AlgHom.ofLinearMap_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]

/-- Algebra map from a tensor power to a commutative algebra, one map per position. -/
noncomputable def tensorHom {A F : Type*} [CommRing A] [Algebra ℚ A] [CommRing F] [Algebra ℚ F]
    (n : ℕ) (g : Fin n → (A →ₐ[ℚ] F)) : Tensor ℚ A n →ₐ[ℚ] F :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℚ (Fin n) F).compLinearMap (fun i => (g i).toLinearMap))
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

lemma tensorHom_tprod {A F : Type*} [CommRing A] [Algebra ℚ A] [CommRing F] [Algebra ℚ F]
    (n : ℕ) (g : Fin n → (A →ₐ[ℚ] F)) (f : Fin n → A) :
    tensorHom n g (PiTensorProduct.tprod ℚ f) = ∏ i, g i (f i) := by
  show PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ f) = _
  rw [PiTensorProduct.lift.tprod]
  simp

lemma hunit0 : ∀ y : atZero.primeCompl, IsUnit ((Polynomial.aeval (0 : ℚ)) (y : Polynomial ℚ)) := by
  intro y
  rw [isUnit_iff_ne_zero]
  intro h
  exact y.2 h

/-- Evaluation at zero. -/
noncomputable def q0 : LocalPolynomial →ₐ[ℚ] ℚ :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl) hunit0

lemma q0_alg (p : Polynomial ℚ) :
    q0 (algebraMap (Polynomial ℚ) LocalPolynomial p) = Polynomial.aeval (0 : ℚ) p := by
  simp [q0]

lemma q0_surj : Function.Surjective q0 := fun r => ⟨algebraMap ℚ LocalPolynomial r, by simp⟩

lemma ker_q0_max : (RingHom.ker q0).IsMaximal := RingHom.ker_isMaximal_of_surjective _ q0_surj

end OMA.S_mo_181084.Pf

namespace OMA.S_mo_181084.Pf

open OMA.S_mo_181084

lemma simple_iff (V : Type*) [AddCommGroup V] [Module ℚ V] [Module LocalPolynomial V]
    [IsScalarTower ℚ LocalPolynomial V] :
    IsSimpleModule LocalPolynomial V ↔
      ∃ e : V ≃ₗ[ℚ] ℚ, ∀ (a : LocalPolynomial) (v : V), e (a • v) = q0 a * e v := by
  constructor
  · intro h
    obtain ⟨I, hI, ⟨φ⟩⟩ := isSimpleModule_iff_quot_maximal.mp h
    have hIk : I = RingHom.ker (q0 : LocalPolynomial →+* ℚ) := by
      rw [IsLocalRing.eq_maximalIdeal hI]
      exact (IsLocalRing.eq_maximalIdeal ker_q0_max).symm
    subst hIk
    let ψ := RingHom.quotientKerEquivOfSurjective (f := (q0 : LocalPolynomial →+* ℚ)) q0_surj
    have hψ : ∀ (a : LocalPolynomial) (x : LocalPolynomial ⧸ RingHom.ker (q0 : LocalPolynomial →+* ℚ)),
        ψ (a • x) = q0 a * ψ x := by
      intro a x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      simp only [ψ, RingHom.quotientKerEquivOfSurjective_apply_mk, map_mul]
      rfl
    have key : ∀ (a : LocalPolynomial) (v : V), ψ (φ (a • v)) = q0 a * ψ (φ v) := by
      intro a v
      rw [map_smul, hψ]
    let e : V ≃ₗ[ℚ] ℚ :=
      { toFun := fun v => ψ (φ v)
        invFun := fun r => φ.symm (ψ.symm r)
        map_add' := by intro x y; simp
        map_smul' := by
          intro r v
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← algebraMap_smul LocalPolynomial r v, key, AlgHom.commutes]
          rfl
        left_inv := by intro v; simp
        right_inv := by intro r; simp }
    exact ⟨e, key⟩
  · rintro ⟨e, he⟩
    have : Nontrivial V := e.toEquiv.nontrivial
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun x hx w => ?_⟩
    have hex : e x ≠ 0 := by
      intro h0; apply hx; exact e.injective (by rw [h0, map_zero])
    refine ⟨algebraMap ℚ LocalPolynomial (e w / e x), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, algebraMap_smul]
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hex]

end OMA.S_mo_181084.Pf

namespace OMA.S_mo_181084.Pf

open OMA.S_mo_181084

lemma unique_max : ∃! I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal := by
  let e := PiTensorProduct.constantBaseRingEquiv (Fin 2) ℚ
  have hT : ∀ x : Tensor ℚ ℚ 2, x = algebraMap ℚ _ (e x) := by
    intro x
    rw [← PiTensorProduct.constantBaseRingEquiv_symm]
    exact (e.symm_apply_apply x).symm
  have hS : ∀ s : symmetric ℚ ℚ 2, s = algebraMap ℚ _ (e s) := by
    intro s
    apply Subtype.ext
    exact hT s
  have hbot : ∀ I : Ideal (symmetric ℚ ℚ 2), I.IsMaximal → I = ⊥ := by
    intro I hI
    rw [eq_bot_iff]
    intro s hs
    rw [Ideal.mem_bot]
    by_contra hne
    have he : e s ≠ 0 := by
      intro h0; apply hne; rw [hS s, h0, map_zero]
    apply hI.ne_top
    apply Ideal.eq_top_of_isUnit_mem I hs
    rw [hS s]
    exact (IsUnit.mk0 _ he).map (algebraMap ℚ (symmetric ℚ ℚ 2))
  have : Nontrivial (Tensor ℚ ℚ 2) := e.toEquiv.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (symmetric ℚ ℚ 2)
  exact ⟨M, hM, fun J hJ => (hbot J hJ).trans (hbot M hM).symm⟩

lemma fin2perm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide

end OMA.S_mo_181084.Pf

namespace OMA.S_mo_181084.Pf

open OMA.S_mo_181084

lemma primeCompl_ne_zero (y : atZero.primeCompl) : Polynomial.eval 0 (y : Polynomial ℚ) ≠ 0 := by
  intro h
  apply y.2
  change (y : Polynomial ℚ) ∈ RingHom.ker (Polynomial.aeval (0 : ℚ)).toRingHom
  rw [RingHom.mem_ker]
  simpa [Polynomial.aeval_def] using h

/-- The identity embedding into rational functions. -/
noncomputable def g0 : LocalPolynomial →ₐ[ℚ] RatFunc ℚ :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl)
    (f := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ)) (by
      intro y
      rw [isUnit_iff_ne_zero]
      intro h
      have hy : (y : Polynomial ℚ) ≠ 0 := by
        intro h0; apply primeCompl_ne_zero y; rw [h0]; simp
      apply hy
      simpa using h)

/-- The embedding into rational functions substituting one minus the variable. -/
noncomputable def g1 : LocalPolynomial →ₐ[ℚ] RatFunc ℚ :=
  IsLocalization.liftAlgHom (M := atZero.primeCompl)
    (f := (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.aeval (R := ℚ) (1 - Polynomial.X : Polynomial ℚ))) (by
      intro y
      rw [isUnit_iff_ne_zero]
      intro h
      have hy : Polynomial.aeval (R := ℚ) (1 - Polynomial.X : Polynomial ℚ) (y : Polynomial ℚ) ≠ 0 := by
        intro h0
        apply primeCompl_ne_zero y
        have := congrArg (Polynomial.eval (1 : ℚ)) h0
        rw [← Polynomial.comp_eq_aeval, Polynomial.eval_comp] at this
        simpa using this
      apply hy
      simpa using h)

/-- The variable. -/
noncomputable def xL : LocalPolynomial := algebraMap (Polynomial ℚ) LocalPolynomial Polynomial.X

lemma g0_x : g0 xL = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := by
  simp [g0, xL]

lemma g1_x : g1 xL = algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - Polynomial.X) := by
  simp [g1, xL]

lemma q0_x : q0 xL = 0 := by
  simp [q0, xL]

/-- First positional tensor. -/
noncomputable def f1 : Fin 2 → LocalPolynomial := fun i => if i = 0 then xL else 1
/-- Second positional tensor. -/
noncomputable def f2 : Fin 2 → LocalPolynomial := fun i => if i = 0 then 1 else xL

/-- The symmetric element detecting the extra maximal ideal. -/
noncomputable def vT : Tensor ℚ LocalPolynomial 2 :=
  PiTensorProduct.tprod ℚ f1 + PiTensorProduct.tprod ℚ f2 - 1

lemma vT_mem : vT ∈ symmetric ℚ LocalPolynomial 2 := by
  intro σ
  rcases fin2perm σ with rfl | rfl
  · simp only [vT, map_sub, map_add, map_one, permute_tprod]
    rfl
  · have h1 : (fun i => f1 ((Equiv.swap (0 : Fin 2) 1).symm i)) = f2 := by
      funext i; fin_cases i <;> simp [f1, f2]
    have h2 : (fun i => f2 ((Equiv.swap (0 : Fin 2) 1).symm i)) = f1 := by
      funext i; fin_cases i <;> simp [f1, f2]
    simp only [vT, map_sub, map_add, map_one, permute_tprod, h1, h2]
    abel

lemma E_vT : tensorHom 2 (fun _ => q0) vT = -1 := by
  simp [vT, tensorHom_tprod, Fin.prod_univ_two, f1, f2, q0_x]

/-- The two embeddings. -/
noncomputable def gg : Fin 2 → (LocalPolynomial →ₐ[ℚ] RatFunc ℚ) := fun i => if i = 0 then g0 else g1

lemma Phi_vT : tensorHom 2 gg vT = 0 := by
  simp [vT, tensorHom_tprod, Fin.prod_univ_two, f1, f2, gg, g0_x, g1_x]

lemma two_max : ∃ I J : Ideal (symmetric ℚ LocalPolynomial 2),
    I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  set Sy := symmetric ℚ LocalPolynomial 2
  let ES := (tensorHom 2 (fun _ => q0)).comp Sy.val
  let PS := (tensorHom 2 gg).comp Sy.val
  have hI : (RingHom.ker ES).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨algebraMap ℚ Sy r, by simp⟩)
  have hJ0 : Ideal.span {(⟨vT, vT_mem⟩ : Sy)} ≠ ⊤ := by
    intro h
    have hle : Ideal.span {(⟨vT, vT_mem⟩ : Sy)} ≤ RingHom.ker PS := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change PS ⟨vT, vT_mem⟩ = 0
      exact Phi_vT
    rw [h, top_le_iff] at hle
    exact RingHom.ker_ne_top _ hle
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hJ0
  refine ⟨RingHom.ker ES, J, hI, hJ, fun hIJ => ?_⟩
  have hv : (⟨vT, vT_mem⟩ : Sy) ∈ RingHom.ker ES := by
    rw [hIJ]; exact hle (Ideal.subset_span rfl)
  rw [RingHom.mem_ker] at hv
  have : ES ⟨vT, vT_mem⟩ = -1 := E_vT
  rw [this] at hv
  norm_num at hv

end OMA.S_mo_181084.Pf

open OMA.S_mo_181084 OMA.S_mo_181084.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_181084.main := by
  intro k A _ _ _ n _
  exact ⟨part1 k A n, q0, q0_surj, fun V _ _ _ _ => simple_iff V, two_max, unique_max⟩

import OMAStatements.S_mo_187495

open LieAlgebra.SpecialLinear
open scoped TensorProduct

private abbrev q0 := sl (Fin 2) ℂ
private noncomputable def q1 : q0 := single 0 1 (by decide) 1
private noncomputable def q2 : q0 := single 1 0 (by decide) 1
private noncomputable def q3 : q0 := singleSubSingle 0 1 1

private lemma q4 (x : q0) :
    x = (x.val 0 0) • q3 + (x.val 0 1) • q1 + (x.val 1 0) • q2 := by
  ext i j
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    simpa [Matrix.trace] using LinearMap.mem_ker.mp x.2
  have hx11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
  fin_cases i <;> fin_cases j <;> simp [q3, q1, q2, hx11]

private lemma q5 : ⁅q3, q1⁆ = (2 : ℂ) • q1 := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [q3, q1, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma q6 : ⁅q3, q2⁆ = -(2 : ℂ) • q2 := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [q3, q2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma q7 : ⁅q1, q2⁆ = q3 := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q3, q1, q2]

private lemma q8 : LieAlgebra.IsSimple ℂ q0 := by
  refine ⟨?_, sl_non_abelian (Fin 2) ℂ (by decide)⟩
  intro I
  by_cases hI : I = ⊥
  · exact .inl hI
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra! hall
      apply hI
      ext y
      simp
      exact ⟨fun hy => hall y hy, fun hy => hy ▸ I.zero_mem⟩
    have hx_eq := q4 x
    have hy1 : ⁅q3, x⁆ ∈ I := I.lie_mem hxI
    have hy2 : ⁅q3, ⁅q3, x⁆⁆ ∈ I := I.lie_mem hy1
    have hy1_eq : ⁅q3, x⁆ = (2 * x.val 0 1) • q1 - (2 * x.val 1 0) • q2 := by
      conv_lhs => rw [hx_eq]
      simp [q5, q6, smul_smul]
      module
    have hy2_eq : ⁅q3, ⁅q3, x⁆⁆ = (4 * x.val 0 1) • q1 + (4 * x.val 1 0) • q2 := by
      rw [hy1_eq, lie_sub, lie_smul, lie_smul, q5, q6, neg_smul, smul_neg,
        smul_smul, smul_smul, sub_neg_eq_add]
      module
    have he_mem_scaled : (8 * x.val 0 1) • q1 ∈ I := by
      have hsum : ⁅q3, ⁅q3, x⁆⁆ + (2 : ℂ) • ⁅q3, x⁆ ∈ I := I.add_mem hy2 (I.smul_mem 2 hy1)
      rwa [hy2_eq, hy1_eq, smul_sub, smul_smul, smul_smul,
        show (4 * x.val 0 1) • q1 + (4 * x.val 1 0) • q2 +
          ((2 * (2 * x.val 0 1)) • q1 - (2 * (2 * x.val 1 0)) • q2) =
          (8 * x.val 0 1) • q1 by module] at hsum
    have hf_mem_scaled : (8 * x.val 1 0) • q2 ∈ I := by
      have hdiff : ⁅q3, ⁅q3, x⁆⁆ - (2 : ℂ) • ⁅q3, x⁆ ∈ I := I.sub_mem hy2 (I.smul_mem 2 hy1)
      rwa [hy2_eq, hy1_eq, smul_sub, smul_smul, smul_smul,
        show (4 * x.val 0 1) • q1 + (4 * x.val 1 0) • q2 -
          ((2 * (2 * x.val 0 1)) • q1 - (2 * (2 * x.val 1 0)) • q2) =
          (8 * x.val 1 0) • q2 by module] at hdiff
    have mk_e_of_h : q3 ∈ I → q1 ∈ I := fun hhI => by
      have m1 : ⁅q1, q3⁆ ∈ I := I.lie_mem hhI
      rw [← lie_skew, q5] at m1
      simpa using I.neg_mem m1
    have mk_f_of_h : q3 ∈ I → q2 ∈ I := fun hhI => by
      have m1 : ⁅q2, q3⁆ ∈ I := I.lie_mem hhI
      rw [← lie_skew, q6, neg_smul, neg_neg] at m1
      have m2 : (2 : ℂ)⁻¹ • ((2 : ℂ) • q2) ∈ I := I.smul_mem _ m1
      rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at m2
    have h_all : q1 ∈ I ∧ q2 ∈ I ∧ q3 ∈ I := by
      by_cases hb : x.val 0 1 ≠ 0
      · have heI : q1 ∈ I := by
          have m := I.smul_mem (8 * x.val 0 1)⁻¹ he_mem_scaled
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hb), one_smul] at m
        have hhI : q3 ∈ I := by
          have m : ⁅q2, q1⁆ ∈ I := I.lie_mem heI
          rw [← lie_skew, q7] at m
          simpa using I.neg_mem m
        exact ⟨heI, mk_f_of_h hhI, hhI⟩
      · by_cases hc : x.val 1 0 ≠ 0
        · have hfI : q2 ∈ I := by
            have m := I.smul_mem (8 * x.val 1 0)⁻¹ hf_mem_scaled
            rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul] at m
          have hhI : q3 ∈ I := by
            have m : ⁅q1, q2⁆ ∈ I := I.lie_mem hfI
            rwa [q7] at m
          exact ⟨mk_e_of_h hhI, hfI, hhI⟩
        · push Not at hb hc
          have ha : x.val 0 0 ≠ 0 := fun ha0 => hx0 (by rw [hx_eq, ha0, hb, hc]; simp)
          have haI : (x.val 0 0) • q3 ∈ I := by
            rwa [hx_eq, hb, hc, zero_smul, zero_smul, add_zero, add_zero] at hxI
          have hhI : q3 ∈ I := by
            have m := I.smul_mem (x.val 0 0)⁻¹ haI
            rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at m
          exact ⟨mk_e_of_h hhI, mk_f_of_h hhI, hhI⟩
    intro y _
    rw [q4 y]
    exact I.add_mem (I.add_mem (I.smul_mem _ h_all.2.2) (I.smul_mem _ h_all.1))
      (I.smul_mem _ h_all.2.1)

private lemma q9 {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (S : LieSubmodule ℂ L M) (y : S)
    (hy : ∀ x : L, ⁅x, (y : M)⁆ = 0) (x : L) : ⁅x, y⁆ = 0 :=
  Subtype.ext (by rw [LieSubmodule.coe_bracket]; exact hy x)

private noncomputable def q10 : q0 ⊗[ℂ] q0 :=
  q3 ⊗ₜ[ℂ] q3 + (2 : ℂ) • (q1 ⊗ₜ[ℂ] q2) + (2 : ℂ) • (q2 ⊗ₜ[ℂ] q1)

private lemma q11 (x : q0) : ⁅x, q10⁆ = 0 := by
  have hC_h : ⁅q3, q10⁆ = 0 := by
    simp only [q10, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, q5, q6,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, neg_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  have hC_e : ⁅q1, q10⁆ = 0 := by
    have he_h : ⁅q1, q3⁆ = -(2 : ℂ) • q1 := by rw [← lie_skew, q5, neg_smul]
    simp only [q10, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, he_h, q7,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, neg_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  have hC_f : ⁅q2, q10⁆ = 0 := by
    have hf_h : ⁅q2, q3⁆ = (2 : ℂ) • q2 := by rw [← lie_skew, q6, neg_smul, neg_neg]
    have hf_e : ⁅q2, q1⁆ = -q3 := by rw [← lie_skew, q7]
    simp only [q10, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, hf_h, hf_e,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  rw [q4 x, add_lie, add_lie, smul_lie, smul_lie, smul_lie, hC_h, hC_e, hC_f]
  simp

private noncomputable def q12 : q0 →ₗ⁅ℂ,q0⁆ q0 × q0 :=
  { LinearMap.inl ℂ q0 q0 with map_lie' := fun {x _y} => Prod.ext rfl (lie_zero x).symm }

private noncomputable def q13 : q0 →ₗ⁅ℂ,q0⁆ q0 × q0 :=
  { LinearMap.inr ℂ q0 q0 with map_lie' := fun {x _y} => Prod.ext (lie_zero x).symm rfl }

private noncomputable def q14 : (q0 × q0) ⊗[ℂ] (q0 × q0) :=
  TensorProduct.LieModule.map q12 q13 q10 -
    TensorProduct.LieModule.map q13 q12 q10

private lemma q15 (x : q0) : ⁅x, q14⁆ = 0 := by
  simp [q14, ← LieModuleHom.map_lie, q11 x]

private lemma q16 : q14 ∈ OMA.S_mo_187495.skewSubmodule ℂ q0 q0 := by
  dsimp only [OMA.S_mo_187495.skewSubmodule]
  refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_left ⟨q10, ?_⟩)
    (Submodule.mem_sup_right ⟨q10, ?_⟩), ?_⟩
  · simp [q12, q13]
  · simp [q12, q13]
  · show ((TensorProduct.comm ℂ (q0 × q0) (q0 × q0) : _ →ₗ[ℂ] _) q14 + q14) = 0
    simp [q14, q10]
    abel

private lemma q17 : q14 ≠ 0 := by
  intro h0
  let l : q0 →ₗ[ℂ] ℂ :=
    { toFun := fun z => z.val 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l₁ : q0 × q0 →ₗ[ℂ] ℂ := l.comp (LinearMap.fst ℂ q0 q0)
  let l₂ : q0 × q0 →ₗ[ℂ] ℂ := l.comp (LinearMap.snd ℂ q0 q0)
  let evalAll : (q0 × q0) ⊗[ℂ] (q0 × q0) →ₗ[ℂ] ℂ := TensorProduct.lift (l₁.smulRight l₂)
  have heval_ir : ∀ a b : q0, evalAll (q12 a ⊗ₜ[ℂ] q13 b) = a.val 0 0 * b.val 0 0 := by
    intro a b
    simp [evalAll, l₁, l₂]
    rfl
  have heval_ri : ∀ a b : q0, evalAll (q13 a ⊗ₜ[ℂ] q12 b) = 0 := by
    intro a b
    simp [evalAll, l₁, l₂, l, q12, q13]
  have hevalω : evalAll q14 = 1 := by
    simp [q14, q10, heval_ir, heval_ri]
    simp [q3, q1, q2]
  rw [h0, map_zero] at hevalω
  norm_num at hevalω

private lemma q18 {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (v : M) (hv : v ≠ 0) (hinv : ∀ x : L, ⁅x, v⁆ = 0) :
    ∃ N : LieSubmodule ℂ L M, Module.finrank ℂ N = 1 := by
  refine ⟨{ Submodule.span ℂ {v} with
    lie_mem := fun {x y} hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, hinv x, smul_zero]
      exact Submodule.zero_mem _ }, ?_⟩
  change Module.finrank ℂ (Submodule.span ℂ {v}) = 1
  exact finrank_span_singleton hv

private lemma q19 :
    ∃ M : LieSubmodule ℂ q0 (OMA.S_mo_187495.skewSubmodule ℂ q0 q0),
      Module.finrank ℂ M = 1 :=
  q18 ⟨q14, q16⟩
    (fun h0 => q17 (congrArg Subtype.val h0))
    (q9 (OMA.S_mo_187495.skewSubmodule ℂ q0 q0) ⟨q14, q16⟩ q15)

theorem OMA.solution : type_of% @OMA.S_mo_187495.main := by
  have he_ne : q1 ≠ 0 := by
    intro h0
    have := congrArg (fun z : q0 => z.val 0 1) h0
    simp [q1] at this
  have hSimple : LieAlgebra.IsSimple ℂ q0 := q8
  have hNontriv : Nontrivial q0 := ⟨⟨q1, 0, he_ne⟩⟩
  have hIrred : LieModule.IsIrreducible ℂ q0 q0 :=
    LieModule.IsIrreducible.mk fun N hN => (hSimple.eq_bot_or_eq_top N).resolve_left hN
  obtain ⟨M, hM_rank⟩ := q19
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance,
    q0, inferInstance, inferInstance, inferInstance, hSimple,
    q0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hIrred,
    M, hM_rank⟩

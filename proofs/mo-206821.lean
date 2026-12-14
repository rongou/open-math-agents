import OMAStatements.S_mo_206821

open Matrix

private lemma strictUpper_pow_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j : Fin n, j ≤ i → M i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih i l hl, zero_mul]
    · have hjl : j ≤ l := by
        change j.val ≤ l.val
        omega
      rw [hM l j hjl, mul_zero]

private lemma isNilpotent_sq {R : Type*} [Semiring R] {x : R} (hx : IsNilpotent x) :
    IsNilpotent (x ^ 2) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow (by norm_num)]

private lemma toLin'_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix.toLin' (M ^ k) = (Matrix.toLin' M) ^ k := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ]
    rfl

private lemma trace_eq_zero_of_isNilpotent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsNilpotent M) : M.trace = 0 := by
  have hlin : IsNilpotent (Matrix.toLin' M) := by
    obtain ⟨k, hk⟩ := hM
    refine ⟨k, ?_⟩
    rw [← toLin'_pow, hk, map_zero]
  have htr : LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLin' M) = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
    congr 1
    ext i j
    simp [Matrix.toLin'_apply]
  rw [← htr]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hlin).eq_zero

theorem OMA.solution : type_of% @OMA.S_mo_206821.main := by
  intro n
  constructor
  · let V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      { carrier := {M | ∀ i j : Fin n, j ≤ i → M i j = 0}
        add_mem' := fun ha hb i j hij => by simp [ha i j hij, hb i j hij]
        zero_mem' := fun i j _ => rfl
        smul_mem' := fun c _ ha i j hij => by simp [ha i j hij] }
    refine ⟨V, ?_, ?_⟩
    · intro M hM
      constructor
      · refine ⟨n, ?_⟩
        ext i j
        exact strictUpper_pow_eq_zero M hM n i j (by omega)
      · rw [Matrix.trace]
        apply Finset.sum_eq_zero
        intro i _
        exact hM i i le_rfl
    · let e : V ≃ₗ[ℂ] ({p : Fin n × Fin n // p.1 < p.2} → ℂ) :=
        { toFun := fun M p => M.1 p.1.1 p.1.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun f =>
            ⟨Matrix.of (fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0),
              fun i j hij => by
                have hnot : ¬ i < j := not_lt.mpr hij
                simp [hnot]⟩
          left_inv := fun M => by
            ext i j
            by_cases h : i < j
            · simp [h]
            · simp [h, M.2 i j (not_lt.mp h)]
          right_inv := fun f => by
            ext p
            simp [p.2] }
      rw [e.finrank_eq, Module.finrank_pi]
      have hcard : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
        rw [Fintype.card_subtype]
        have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
          refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
              rw [← heq]; simp
            have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
              rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) (ne_of_lt hp₁.2)
            · exact Prod.ext h1 h2
            · exfalso
              have : p₂.2 < p₂.1 := h1 ▸ h2 ▸ hp₁.2
              exact lt_asymm hp₂.2 this
            · exact absurd (h1.trans h2.symm) (ne_of_lt hp₁.2)
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact hcard
  · intro V hV
    have hiso : ∀ A ∈ V, ∀ B ∈ V, (A * B).trace = 0 := by
      intro A hA B hB
      have hA2 : (A * A).trace = 0 := by
        rw [← sq]
        exact trace_eq_zero_of_isNilpotent (A ^ 2) (isNilpotent_sq (hV A hA))
      have hB2 : (B * B).trace = 0 := by
        rw [← sq]
        exact trace_eq_zero_of_isNilpotent (B ^ 2) (isNilpotent_sq (hV B hB))
      have hAB2 : ((A + B) * (A + B)).trace = 0 := by
        rw [← sq]
        exact trace_eq_zero_of_isNilpotent ((A + B) ^ 2) (isNilpotent_sq (hV (A + B) (V.add_mem hA hB)))
      have hexp : ((A + B) * (A + B)).trace =
          (A * A).trace + (A * B).trace + (B * A).trace + (B * B).trace := by
        rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
        ring
      rw [hAB2, hA2, hB2, Matrix.trace_mul_comm B A] at hexp
      have h2 : (2 : ℂ) * (A * B).trace = 0 := by
        linear_combination -hexp
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    refine ⟨hiso, ?_⟩
    let B : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      { toFun := fun M =>
          { toFun := fun N => (M * N).trace
            map_add' := fun N₁ N₂ => by rw [mul_add, Matrix.trace_add]
            map_smul' := fun c N => by simp [Matrix.trace_smul] }
        map_add' := fun M₁ M₂ => by
          ext N
          simp [add_mul, Matrix.trace_add]
        map_smul' := fun c M => by
          ext N
          simp [Matrix.trace_smul] }
    have hBinj : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro M hM
      ext i j
      have h := LinearMap.congr_fun hM (Matrix.single j i (1 : ℂ))
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h
      have htr : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and]
      rw [htr] at h
      exact h
    have hBsurj : Function.Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq.symm)).mp hBinj
    let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.Dual ℂ V :=
      (Submodule.subtype V).dualMap.comp B
    have hres_surj : Function.Surjective (Submodule.subtype V).dualMap := by
      intro f
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
      refine ⟨f.comp (V.projectionOnto W hW), ?_⟩
      ext ⟨x, hx⟩
      change f (V.projectionOnto W hW (⟨x, hx⟩ : V)) = f ⟨x, hx⟩
      rw [Submodule.projectionOnto_apply_left]
    have hΦsurj : Function.Surjective Φ :=
      hres_surj.comp hBsurj
    have hVle : V ≤ LinearMap.ker Φ := by
      intro A hA
      rw [LinearMap.mem_ker]
      ext ⟨N, hN⟩
      exact hiso A hA N hN
    have h1 : Module.finrank ℂ V ≤ Module.finrank ℂ (LinearMap.ker Φ) :=
      Submodule.finrank_mono hVle
    have h2 : Module.finrank ℂ (LinearMap.range Φ) = Module.finrank ℂ V := by
      rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Subspace.dual_finrank_eq]
    have h3 : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ (LinearMap.ker Φ) =
        Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      LinearMap.finrank_range_add_finrank_ker Φ
    have h4 : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n ^ 2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, sq, Module.finrank_self, mul_one]
    omega

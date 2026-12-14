import OMAStatements.S_mo_191724

section
open Classical

private abbrev HilbertCube := ℕ → Set.Icc (0 : ℝ) 1
private noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

private lemma hilbertCube_infinite_dim (n : ℕ) :
    ∃ e : (Fin n → Set.Icc (0 : ℝ) 1) → HilbertCube, Continuous e ∧ Function.Injective e := by
  refine ⟨fun x k => if h : k < n then x ⟨k, h⟩ else ⟨0, by norm_num⟩, ?_, ?_⟩
  · apply continuous_pi
    intro k
    by_cases h : k < n
    · simp only [dif_pos h]
      exact continuous_apply (⟨k, h⟩ : Fin n)
    · simp only [dif_neg h]
      exact continuous_const
  · intro x y hxy
    ext i
    have hi := congr_fun hxy i.val
    simp only [dif_pos i.isLt] at hi
    exact congr_arg Subtype.val hi

private noncomputable def diagMul (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ k, ‖g k‖ ≤ C) : L2 →L[ℂ] L2 :=
  have hmem_mul : ∀ ψ : L2, Memℓp (fun k => g k * ψ k) 2 := fun ψ =>
    (ψ.2.norm.const_smul C).mono' (fun k => by
      simp only [norm_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hC, abs_norm]
      exact mul_le_mul_of_nonneg_right (hg k) (norm_nonneg (ψ k)))
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun k => g k * ψ k, hmem_mul ψ⟩
      map_add' := fun ψ φ => by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        ext k
        simp [mul_left_comm] }
    C
    (fun ψ => by
      have hle : ‖(⟨fun k => g k * ψ k, hmem_mul ψ⟩ : L2)‖ ≤ ‖(C : ℝ) • ψ‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        apply Real.rpow_le_rpow (tsum_nonneg fun k => by positivity) _ (by positivity)
        apply Summable.tsum_le_tsum _ ((hmem_mul ψ).summable (by norm_num))
          (((C : ℝ) • ψ).2.summable (by norm_num))
        intro k
        apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
        simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hC, norm_mul]
        exact mul_le_mul_of_nonneg_right (hg k) (norm_nonneg (ψ k))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] at hle
      exact hle)

private lemma continuous_bounded (f : C(HilbertCube, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : HilbertCube, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_norm.comp f.continuous)).isBounded.subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx : ‖f x‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, Set.mem_univ x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hx
  exact le_trans hx (le_max_left _ _)

private noncomputable def rep (s : ℕ → HilbertCube) :
    C(HilbertCube, ℂ) →ₐ[ℂ] (L2 →L[ℂ] L2) where
  toFun f :=
    let h := continuous_bounded f
    diagMul (fun k => f (s k)) h.choose h.choose_spec.1 (fun k => h.choose_spec.2 (s k))
  map_one' := by
    ext ψ k
    simp [diagMul]
  map_mul' f g := by
    ext ψ k
    simp [diagMul, mul_assoc]
  map_zero' := by
    ext ψ k
    simp [diagMul]
  map_add' f g := by
    ext ψ k
    simp [diagMul, add_mul]
    rfl
  commutes' c := by
    ext ψ k
    simp [diagMul, Algebra.algebraMap_eq_smul_one]

private lemma rep_injective (s : ℕ → HilbertCube) (hs : DenseRange s) :
    Function.Injective (rep s) := by
  intro f g hfg
  apply ContinuousMap.ext
  have heq : ∀ k : ℕ, f (s k) = g (s k) := by
    intro k
    let e_k : L2 := lp.single 2 k (1 : ℂ)
    have h1 := congr_arg (fun T : L2 →L[ℂ] L2 => (T e_k) k) hfg
    simpa [rep, diagMul, e_k, lp.single_apply] using h1
  exact fun x => congr_fun (hs.equalizer f.continuous g.continuous (funext heq)) x

end

theorem OMA.solution : type_of% @OMA.S_mo_191724.main := by
  refine ⟨HilbertCube, inferInstance, inferInstance, inferInstance, hilbertCube_infinite_dim, ?_⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq HilbertCube
  refine ⟨rep s, fun k => (k : ℝ), rep_injective s hs, ?_, ?_⟩
  · have h : (fun k : ℕ => |(k : ℝ)|) = (fun k : ℕ => (k : ℝ)) :=
      funext (fun k => abs_of_nonneg (Nat.cast_nonneg k))
    rw [h]
    exact tendsto_natCast_atTop_atTop
  · intro f ψ φ hφ
    refine ⟨rep s f φ, ?_, rfl⟩
    intro k
    simp only [rep, diagMul, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hφ k]
    ring

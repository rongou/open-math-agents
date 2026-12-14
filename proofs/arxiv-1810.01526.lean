import OMAStatements.S_arxiv_1810_01526

open OMA.S_arxiv_1810_01526

namespace OMA.P_arxiv_1810_01526

theorem f2_eq_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  revert a; decide

end OMA.P_arxiv_1810_01526

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_01526.main := by
  intro V _ _ C _ h v hh vv comm hGrade vGrade x hx hne
  intro S
  -- projection onto C (1,1)
  let π : V →ₗ[F₂] C (1, 1) :=
    (DirectSum.component F₂ (ℤ × ℤ) (fun i => C i) (1, 1)).comp
      (DirectSum.decomposeLinearEquiv C).toLinearMap
  have hπ : ∀ w, (π w : V) = (DirectSum.decompose C w (1, 1) : V) := fun w => rfl
  have hvx : h (v x) ∈ C (1, 1) := by
    have := hGrade (0, 1) (v x) (vGrade (0, 0) x hx)
    simpa using this
  have hπne : π (h (v x)) ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun y : C (1, 1) => (y : V)) h0
    simp only [hπ, ZeroMemClass.coe_zero] at this
    rw [DirectSum.decompose_of_mem_same C hvx] at this
    exact this
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual F₂ (C (1, 1)), ψ (π (h (v x))) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hπne ((Module.forall_dual_apply_eq_zero_iff F₂ _).mp hcon)
  let φ : V →ₗ[F₂] F₂ := ψ.comp π
  have hφ1 : φ (h (v x)) = 1 := OMA.P_arxiv_1810_01526.f2_eq_one _ hψ
  have hφ0 : ∀ j w, w ∈ C j → j ≠ (1, 1) → φ w = 0 := by
    intro j w hw hj
    have : π w = 0 := by
      apply Subtype.ext
      rw [hπ, DirectSum.decompose_of_mem_ne C hw hj]
      rfl
    show ψ (π w) = 0
    rw [this, map_zero]
  have hx0 : φ x = 0 := hφ0 _ _ hx (by decide)
  have hhx : h x ∈ C (1, 0) := by simpa using hGrade (0, 0) x hx
  have hvx' : v x ∈ C (0, 1) := by simpa using vGrade (0, 0) x hx
  have hhx0 : φ (h x) = 0 := hφ0 _ _ hhx (by decide)
  have hvx0 : φ (v x) = 0 := hφ0 _ _ hvx' (by decide)
  let p : V →ₗ[F₂] V :=
    (φ.comp (h.comp v)).smulRight x + (φ.comp v).smulRight (h x) +
      (φ.comp h).smulRight (v x) + φ.smulRight (h (v x))
  have hp : ∀ w, p w = φ (h (v w)) • x + φ (v w) • h x + φ (h w) • v x + φ w • h (v x) :=
    fun w => rfl
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hp]
    have h1 : x ∈ S := Submodule.subset_span (by simp)
    have h2 : h x ∈ S := Submodule.subset_span (by simp)
    have h3 : v x ∈ S := Submodule.subset_span (by simp)
    have h4 : h (v x) ∈ S := Submodule.subset_span (by simp)
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2))
      (S.smul_mem _ h3)) (S.smul_mem _ h4)
  · intro w hw
    have key : Set.EqOn p (LinearMap.id : V →ₗ[F₂] V) ({x, h x, v x, h (v x)} : Set V) := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [hp, ← comm, hh, vv, map_zero, hφ1, hvx0, hhx0, hx0, zero_smul, one_smul,
          add_zero, zero_add, LinearMap.id_apply]
    have := LinearMap.eqOn_span' key hw
    simpa using this
  · intro w
    rw [hp, hp]
    simp only [map_add, map_smul, ← comm, hh, vv, map_zero, smul_zero, zero_smul,
      zero_add, add_zero]
  · intro w
    rw [hp, hp]
    simp only [map_add, map_smul, ← comm, hh, vv, map_zero, smul_zero, zero_smul,
      zero_add, add_zero]
  · intro i w hw
    rw [hp]
    have hvw := vGrade i w hw
    have hhw := hGrade i w hw
    have hhvw := hGrade _ _ hvw
    obtain ⟨a, b⟩ := i
    refine (C (a, b)).add_mem ((C (a, b)).add_mem ((C (a, b)).add_mem ?_ ?_) ?_) ?_
    · by_cases hab : (a, b) = ((0 : ℤ), (0 : ℤ))
      · rw [hab]; exact (C _).smul_mem _ hx
      · rw [hφ0 _ _ hhvw (by
          intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢; omega), zero_smul]
        exact (C _).zero_mem
    · by_cases hab : (a, b) = ((1 : ℤ), (0 : ℤ))
      · rw [hab]; exact (C _).smul_mem _ hhx
      · rw [hφ0 _ _ hvw (by
          intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢; omega), zero_smul]
        exact (C _).zero_mem
    · by_cases hab : (a, b) = ((0 : ℤ), (1 : ℤ))
      · rw [hab]; exact (C _).smul_mem _ hvx'
      · rw [hφ0 _ _ hhw (by
          intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢; omega), zero_smul]
        exact (C _).zero_mem
    · by_cases hab : (a, b) = ((1 : ℤ), (1 : ℤ))
      · rw [hab]; exact (C _).smul_mem _ hvx
      · rw [hφ0 _ _ hw hab, zero_smul]
        exact (C _).zero_mem

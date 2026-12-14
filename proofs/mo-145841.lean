import OMAStatements.S_mo_145841

open OMA.S_mo_145841

lemma mo145841_id_limit {X : Type*} (f : X → ℝ) (x : X) :
    Filter.Tendsto (fun n : ℕ => birkhoffAverage ℝ id f n x)
      Filter.atTop (nhds (f x)) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [birkhoffAverage, birkhoffSum, hn']

lemma mo145841_level {X : Type*} (f : X → ℝ) (a : ℝ) :
    level id f a = {x | f x = a} := by
  ext x
  constructor
  · intro hx
    exact tendsto_nhds_unique (mo145841_id_limit f x) hx
  · intro hx
    change f x = a at hx
    rw [← hx]
    exact mo145841_id_limit f x

lemma mo145841_dim {X : Type*} [EMetricSpace X] {f : X → ℝ}
    (hf : Function.Injective f) (a : ℝ) :
    dimH (level id f a) = 0 := by
  classical
  by_cases h : (level id f a).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hs : level id f a = {x} := by
      ext y
      rw [Set.mem_singleton_iff]
      constructor
      · intro hy
        rw [mo145841_level] at hx hy
        exact hf (hy.trans hx.symm)
      · rintro rfl
        exact hx
    simp [hs]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

lemma mo145841_union {X : Type*} (f : X → ℝ) (hf : ∀ x, 0 < f x) :
    (⋃ (a : ℝ) (_ : 0 < a), level id f a) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨f x, Set.mem_iUnion.mpr ⟨hf x, mo145841_id_limit f x⟩⟩

lemma mo145841_equiv : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  apply Cardinal.eq.mp
  simpa only [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id] using
    Cardinal.continuum_mul_self

lemma mo145841_real : dimH (Set.univ : Set ℝ) = 1 := Real.dimH_univ

lemma mo145841_plane : dimH (Set.univ : Set (ℝ × ℝ)) = 2 := by
  have h : dimH (Set.univ : Set (ℝ × ℝ)) = (Module.finrank ℝ (ℝ × ℝ) : ENNReal) := by
    exact?
  rw [h, Module.finrank_prod]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  obtain ⟨e⟩ := mo145841_equiv
  refine ⟨Real.exp, Real.exp ∘ e, ?_, ?_, ?_⟩
  · intro a
    refine ⟨mo145841_dim Real.exp_injective a,
      mo145841_dim (Real.exp_injective.comp e.injective) a, ?_⟩
    rw [mo145841_level, mo145841_level]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e.symm x, by simpa [Function.comp_def] using hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨e x, hx⟩
  · rw [mo145841_union Real.exp Real.exp_pos]
    exact mo145841_real
  · rw [mo145841_union (Real.exp ∘ e) (fun x => Real.exp_pos (e x))]
    exact mo145841_plane

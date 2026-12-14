import OMAStatements.S_arxiv_1910_03305

open MvPolynomial OMA.S_arxiv_1910_03305

theorem OMA.S_arxiv_1910_03305.kernel_iff_maximal_minors_zero {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) :
    (∃ v : Fin k → ℂ, v ≠ 0 ∧ A.mulVec v = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (A.submatrix rows id).det = 0 := by
  classical
  constructor
  · rintro ⟨v, hv, hAv⟩ rows
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨v, hv, funext fun i => congrFun hAv (rows i)⟩
  · intro hminors
    by_contra hkernel
    have hinj : Function.Injective A.mulVecLin :=
      LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr
        fun v hv => Classical.byContradiction fun h => hkernel ⟨v, h, hv⟩)
    have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) = k := by
      rw [← A.rank_eq_finrank_span_row, Matrix.rank,
        LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hexists := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.row)
    rw [hspan] at hexists
    obtain ⟨f, hf, -, hindep⟩ := hexists
    choose r hr using hf
    let rows : Fin k ↪ Fin m :=
      ⟨r, fun i j hij => hindep.injective
        ((hr i).symm.trans ((congrArg A.row hij).trans (hr j)))⟩
    have hrows : (A.submatrix rows id).row = f := funext hr
    have hunit : IsUnit (A.submatrix rows id) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hrows ▸ hindep)
    have hdet : IsUnit (A.submatrix rows id).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    exact (isUnit_iff_ne_zero.mp hdet) (hminors rows)

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hfit : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
    ext x
    rw [minorIdeal, zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, AlgHom.map_det]
    exact kernel_iff_maximal_minors_zero ((monomialMatrix a).map (aeval x))
  rw [hfit]
  exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _))
    (zeroLocus_vanishingIdeal_le _)

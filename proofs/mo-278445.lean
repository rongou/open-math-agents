import OMAStatements.S_mo_278445

open Polynomial Filter Topology

namespace OMA.Aux

lemma taylor_ne {K : Type} [Field K] [CharZero K] (f : K[X]) (hf : 0 < f.natDegree)
    (a : K) (ha : a ≠ 0) : f.comp (X + C a) ≠ f := by
  intro h
  have hk : ∀ k : ℕ, f.eval ((k : K) * a) = f.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := congrArg (Polynomial.eval ((k : K) * a)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at this
      rw [← ih, ← this]
      push_cast; ring_nf
  have h0 : f - C (f.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : K) * a)
    · intro x y hxy
      simpa [ha] using hxy
    · intro k
      simp [hk k]
  have : f = C (f.eval 0) := sub_eq_zero.mp h0
  rw [this, natDegree_C] at hf
  exact lt_irrefl _ hf

lemma isSF {K : Type} [Field K] (f : K[X]) (a : K) :
    IsSplittingField K f.SplittingField (f.comp (X + C a)) := by
  set L := f.SplittingField
  constructor
  · rw [Polynomial.map_comp]
    simp only [Polynomial.map_add, map_X, map_C]
    exact (SplittingField.splits f).comp_X_add_C _
  · rw [eq_top_iff, ← SplittingField.adjoin_rootSet f, Algebra.adjoin_le_iff]
    intro r hr
    rw [mem_rootSet] at hr
    have hg0 : f.comp (X + C a) ≠ 0 := by
      rw [← taylor_apply]; intro h0
      exact hr.1 (taylor_injective a (by rw [h0, map_zero]))
    have hmem : r - algebraMap K L a ∈ (f.comp (X + C a)).rootSet L := by
      rw [mem_rootSet]
      refine ⟨hg0, ?_⟩
      simp [aeval_comp]
      convert hr.2 using 3
      exact sub_add_cancel (G := f.SplittingField) _ _
    have h1 := Algebra.subset_adjoin (R := K) hmem
    have h2 : algebraMap K L a ∈ Algebra.adjoin K ((f.comp (X + C a)).rootSet L) :=
      Subalgebra.algebraMap_mem _ a
    have := Subalgebra.add_mem _ h1 h2
    simpa using this

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_278445.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ emb f hf ε hε
    have hcast : Continuous (fun q : ℚ => (q : ℂ)) := by
      have := Complex.continuous_ofReal.comp Rat.continuous_coe_real
      convert this using 1
      funext q; simp
    have key : ∀ i, Tendsto (fun q : ℚ => emb ((f.comp (X + C (q : K))).coeff i)) (𝓝 0)
        (𝓝 (emb (f.coeff i))) := by
      intro i
      have e : ∀ q : ℚ, emb ((f.comp (X + C (q : K))).coeff i)
          = ((hasseDeriv i f).map emb).eval ((q : ℂ)) := by
        intro q
        rw [← taylor_apply, taylor_coeff, eval_map, ← map_ratCast emb q, eval₂_at_apply]
      have e0 : emb (f.coeff i) = ((hasseDeriv i f).map emb).eval (((0 : ℚ) : ℂ)) := by
        rw [← e]; simp
      have hc : Continuous (fun q : ℚ => ((hasseDeriv i f).map emb).eval (q : ℂ)) :=
        (Polynomial.continuous _).comp hcast
      rw [e0]
      convert hc.tendsto 0 using 1
      funext q; exact e q
    have hev : ∀ᶠ (q : ℚ) in 𝓝[≠] (0 : ℚ), q ≠ 0 ∧ ∀ i ∈ Finset.range (f.natDegree + 1),
        ‖emb ((f.comp (X + C (q : K))).coeff i) - emb (f.coeff i)‖ < ε := by
      refine (eventually_mem_nhdsWithin).and ?_
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      rw [eventually_all_finset]
      intro i _
      exact (Metric.tendsto_nhds.mp (key i) ε hε).mono fun q hq => by rwa [dist_eq_norm] at hq
    obtain ⟨a, ha0, hacl⟩ := hev.exists
    have hak : (a : K) ≠ 0 := by exact_mod_cast ha0
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have hg0 : f.comp (X + C (a : K)) ≠ 0 := by
      rw [← taylor_apply]; intro h0
      exact hf0 (taylor_injective (a : K) (by rw [h0, map_zero]))
    refine ⟨a, ha0, ?_⟩
    dsimp only
    refine ⟨OMA.Aux.taylor_ne f hf _ hak, ?_, ?_, ?_, ?_⟩
    · rw [← taylor_apply, natDegree_taylor]
    · rw [← taylor_apply, leadingCoeff_taylor]
    · intro i
      by_cases hi : i ≤ f.natDegree
      · exact hacl i (Finset.mem_range.mpr (by omega))
      · have h1 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (f.comp (X + C (a : K))).coeff i = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [← taylor_apply, natDegree_taylor]; omega
        simp [h1, h2, hε]
    · haveI := OMA.Aux.isSF f (a : K)
      refine ⟨IsSplittingField.algEquiv f.SplittingField _, ?_⟩
      intro r
      rw [mem_rootSet, mem_rootSet]
      simp only [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel, ne_eq, hf0, hg0,
        not_false_eq_true, true_and]
      rw [← AlgEquiv.coe_algHom, aeval_algHom_apply]; simp
  · intro f g hfg
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ g.coeff i := by
      by_contra h
      push_neg at h
      exact hfg (Polynomial.ext h)
    exact ⟨i, Int.one_le_abs (sub_ne_zero.mpr hi)⟩

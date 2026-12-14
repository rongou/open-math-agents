import OMAStatements.S_mo_227358
open OMA.S_mo_227358

theorem OMA.solution : type_of% @OMA.S_mo_227358.main := by
  intro K Γ₀ _ _ v hsc a hdesc _
  refine subsingleton_of_forall_eq 0 fun q => ?_
  induction q using QuotientAddGroup.induction_on with | H b => ?_
  have hm {n} {t : v.integer} : t ∈ Ideal.span {a n} ↔ v t ≤ v (a n) :=
    Set.ext_iff.1 (Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe ..) t
  let c n := ∑ k ∈ Finset.range n, (b k : K)
  obtain ⟨y, hy⟩ := hsc c (fun n => v (a n)) fun n y h => by
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [show y - c n = y - c (n + 1) + b n by simp [c, Finset.sum_range_succ]; ring]
    exact (v.map_add_le_max' _ _).trans (max_le (h.trans (hm.1 (hdesc n (Ideal.subset_span rfl)))) (hm.1 (b n).2))
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun n => ⟨⟨y - c n, (hy n).trans ((v.mem_integer_iff _).1 (a n).2)⟩, hm.2 (hy n)⟩, ?_⟩
  ext n
  simp [c, Finset.sum_range_succ, invLimDelta]

import OMAStatements.S_mo_16856

open OMA.S_mo_16856

namespace OMA.Helpers

noncomputable def reg16856_d : Data 4 := (fun t => (t.val : ℝ), fun t => (t.val : ℝ))

theorem reg16856_fits (a c : ℕ) (h1 : a + 3 ≤ c) (h2 : c ≤ 4) : Fits reg16856_d (a, c) :=
  ⟨h1, h2, 1, 0, fun t _ _ => by simp [reg16856_d]⟩

theorem reg16856_evidence (I : Interval) (e : Data 4) :
    evidence (PMF.pure (reg16856_d, I)) e = if e = reg16856_d then 1 else 0 := by
  unfold evidence
  by_cases he : e = reg16856_d
  · subst he
    rw [tsum_eq_single I]
    · simp [PMF.pure_apply]
    · intro K hK; simp [PMF.pure_apply, hK]
  · simp [PMF.pure_apply, he]

theorem reg16856_post (I K : Interval) (hK : K ≠ I) :
    posterior (PMF.pure (reg16856_d, I)) reg16856_d K <
      posterior (PMF.pure (reg16856_d, I)) reg16856_d I := by
  unfold posterior
  rw [reg16856_evidence]
  simp [PMF.pure_apply, hK]

theorem reg16856_supp (I : Interval) (hI : Fits reg16856_d I) (e : Data 4) (K : Interval)
    (h : PMF.pure (reg16856_d, I) (e, K) ≠ 0) : Fits e K := by
  rw [PMF.pure_apply] at h
  by_cases hh : (e, K) = (reg16856_d, I)
  · simp only [Prod.mk.injEq] at hh
    rw [hh.1, hh.2]; exact hI
  · simp [hh] at h

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  have hI := OMA.Helpers.reg16856_fits 0 3 (by norm_num) (by norm_num)
  have hJ := OMA.Helpers.reg16856_fits 1 4 (by norm_num) (by norm_num)
  refine ⟨4, OMA.Helpers.reg16856_d, (0, 3), (1, 4), PMF.pure (OMA.Helpers.reg16856_d, (0, 3)),
    PMF.pure (OMA.Helpers.reg16856_d, (1, 4)), ?_, by decide, hI, hJ,
    OMA.Helpers.reg16856_supp _ hI, OMA.Helpers.reg16856_supp _ hJ, ?_, ?_,
    fun K hK => OMA.Helpers.reg16856_post _ K hK, fun K hK => OMA.Helpers.reg16856_post _ K hK⟩
  · intro a b h
    simpa [OMA.Helpers.reg16856_d, Fin.ext_iff] using h
  · intro e
    rw [OMA.Helpers.reg16856_evidence, OMA.Helpers.reg16856_evidence]
  · rw [OMA.Helpers.reg16856_evidence]; simp

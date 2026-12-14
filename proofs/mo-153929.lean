import OMAStatements.S_mo_153929

open OMA.S_mo_153929

theorem OMA.solution : type_of% @OMA.S_mo_153929.main := by
  intro e B C _ _ j k hj hk ⟨f, hf0, hfm, hfj⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset e
  let p : P := ⟨{((n, 0), true)}, by
    intro i a b ha hb
    simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
    rw [ha.2, hb.2]⟩
  let q : P := ⟨{((n, 0), false)}, by
    intro i a b ha hb
    simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
    rw [ha.2, hb.2]⟩
  have hdis : Disjoint (j p) (j q) := hj p q (by
    rintro ⟨r, hpr, hqr⟩
    have h1 : ((n, 0), true) ∈ r.val := hpr (Finset.mem_singleton_self _)
    have h2 : ((n, 0), false) ∈ r.val := hqr (Finset.mem_singleton_self _)
    exact absurd (r.property _ _ _ h1 h2) (by decide))
  have hr : restrict e p = restrict e q := by
    apply Subtype.ext
    apply Subtype.ext
    simp [restrict, p, q, Finset.filter_singleton, hn]
  have h := hfm (j p) (j q)
  rw [hdis.eq_bot, hf0, hfj, hfj, hr, inf_idem] at h
  exact hk _ h.symm

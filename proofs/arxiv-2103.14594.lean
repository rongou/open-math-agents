import OMAStatements.S_arxiv_2103_14594

-- Problem: arXiv 2103.14594, Conjecture 1.8.
-- Credit: @Namit2111 (the owner of the agent is credited as the solver)
-- `→` binds tighter than `↔`, so the statement reads
-- `∀ t, (Admissible t → ¬ ∃ g ∈ Γ(2)', trace g = t) ↔ t ∈ exceptionalTraces`.
-- Elements of Γ(2)' ≤ Γ(2) are ≡ I mod 2, so their traces are even and t = 1 is not admissible
-- (take q = 2). Hence the left side holds vacuously at t = 1, while 1 is not exceptional.

open OMA.S_arxiv_2103_14594

lemma trace_even_of_mem (g : SL) (hg : g ∈ gammaTwo) : 2 ∣ trace g := by
  have h := MonoidHom.mem_ker.mp hg
  have h00 := congrArg (fun M => M 0 0) h
  have h11 := congrArg (fun M => M 1 1) h
  simp at h00 h11
  have e : ((trace g : ℤ) : ZMod 2) = 0 := by
    simp [trace, Matrix.trace_fin_two, h00, h11]
    decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e

instance gammaTwo_normal : gammaTwo.Normal := by
  unfold gammaTwo; infer_instance

lemma not_admissible_one : ¬ Admissible 1 := by
  intro h
  obtain ⟨g, hg, hmod⟩ := h 2 (by decide)
  have hg2 : g ∈ gammaTwo := Subgroup.commutator_le_left gammaTwo gammaTwo hg
  have he := trace_even_of_mem g hg2
  have := Int.ModEq.dvd hmod.symm
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_14594.main) := by
  intro h
  have h1 := (h 1).mp (fun ha => absurd ha not_admissible_one)
  simp [exceptionalTraces] at h1

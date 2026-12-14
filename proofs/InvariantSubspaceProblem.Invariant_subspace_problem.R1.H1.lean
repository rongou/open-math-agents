import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1

/-!
Original proof and first solve: caa1982, PR 7445.
Shortening: ANaka. A nonzero scalar shift supplies its kernel or closed range
as the invariant subspace. A scalar operator preserves a coordinate hyperplane.
-/

open scoped lp

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1.H1 := by
  intro T z h
  let S := T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)
  by_cases hS : S = 0
  · have hT : T = z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) := sub_eq_zero.mp hS
    let P := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0
    refine ⟨⟨P.ker, ?_, ?_, P.isClosed_ker, ?_⟩⟩
    · intro hb
      have hm : lp.single 2 1 (1 : ℂ) ∈ P.ker := by
        simp [P, lp.evalCLM, LinearMap.mem_ker]
      rw [hb, Submodule.mem_bot] at hm
      have := congrArg (fun v : ℓ²(ℕ, ℂ) => v 1) hm
      simpa using this
    · intro ht
      have hm : lp.single 2 0 (1 : ℂ) ∈ P.ker := ht ▸ Submodule.mem_top
      simpa [P, lp.evalCLM, LinearMap.mem_ker] using hm
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      change P (T v) = 0
      simp [hT, show P v = 0 from hv]
  have hc (v) : S (T v) = T (S v) := by simp [S, map_sub, map_smul]
  rcases h with hi | hd
  · refine ⟨⟨S.ker, ?_, ?_, S.isClosed_ker, ?_⟩⟩
    · exact fun hb => hi (LinearMap.ker_eq_bot.mp hb)
    · intro ht
      apply hS
      apply ContinuousLinearMap.ext
      intro v
      exact LinearMap.congr_fun (LinearMap.ker_eq_top.mp ht) v
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      change S (T v) = 0
      rw [hc, show S v = 0 from hv, map_zero]
  · refine ⟨⟨(LinearMap.range S.toLinearMap).topologicalClosure, ?_, ?_, isClosed_closure, ?_⟩⟩
    · intro hb
      apply hS
      apply ContinuousLinearMap.ext
      intro v
      have hv := Submodule.le_topologicalClosure (LinearMap.range S.toLinearMap) ⟨v, rfl⟩
      simpa [hb] using hv
    · exact fun ht => hd (Submodule.dense_iff_topologicalClosure_eq_top.mpr ht)
    · refine (Submodule.topologicalClosure_map T _).trans (Submodule.topologicalClosure_mono ?_)
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨T v, hc v⟩

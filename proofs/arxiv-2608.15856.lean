import OMAStatements.S_arxiv_2608_15856

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  classical
  intro k A _ _ _ 𝒜 _ _ hzero
  let positive : Set A := {x | ∃ i : ℕ, 0 < i ∧ x ∈ 𝒜 i}
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) positive).mp
    (IsNoetherian.noetherian (Submodule.span A positive))
  have hgen (x : s) : ∃ i : ℕ, 0 < i ∧ (x : A) ∈ 𝒜 i := hs x.property
  choose degree hdegree using hgen
  let B := Algebra.adjoin k (s : Set A)
  have hgraded (n : ℕ) : (𝒜 n ≤ B.toSubmodule) ∧ FiniteDimensional k (𝒜 n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        have hrange : 𝒜 0 = LinearMap.range (Algebra.linearMap k A) := by
          ext x
          exact Set.ext_iff.mp hzero x
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨r, rfl⟩ := Set.ext_iff.mp hzero x |>.mp hx
          exact B.algebraMap_mem r
        · rw [hrange]
          infer_instance
      · have hlt (x : s) : n - degree x < n :=
          Nat.sub_lt (Nat.pos_of_ne_zero hn) (hdegree x).1
        let V (x : s) := (𝒜 (n - degree x)).map (LinearMap.mulRight k (x : A))
        have hle : 𝒜 n ≤ ⨆ x : s, V x := by
          intro a ha
          have hmem : a ∈ Submodule.span A (s : Set A) := hspan ▸
            Submodule.subset_span (show a ∈ positive from ⟨n, Nat.pos_of_ne_zero hn, ha⟩)
          obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hmem
          change ∑ x : s, c x * (x : A) = a at hc
          have hproj : (∑ x : s, GradedRing.proj 𝒜 n (c x * (x : A))) = a := by
            rw [← map_sum, hc, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
          rw [← hproj]
          apply Submodule.sum_mem
          intro x _
          apply le_iSup V x
          rw [GradedRing.proj_apply,
            DirectSum.coe_decompose_mul_of_right_mem 𝒜 n (hdegree x).2]
          split_ifs
          · exact Submodule.mem_map_of_mem (DirectSum.decompose 𝒜 (c x) (n - degree x)).property
          · exact (V x).zero_mem
        refine ⟨hle.trans (iSup_le fun x => ?_), ?_⟩
        · intro a ha
          obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp ha
          exact B.mul_mem ((ih _ (hlt x)).1 hb) (Algebra.subset_adjoin x.property)
        · let (x : s) : FiniteDimensional k (𝒜 (n - degree x)) := (ih _ (hlt x)).2
          let (x : s) : FiniteDimensional k (V x) := by
            dsimp [V]
            infer_instance
          exact Submodule.finiteDimensional_of_le hle
  refine ⟨⟨⟨s, eq_top_iff.mpr fun a _ => ?_⟩⟩, fun n => (hgraded n).2⟩
  change a ∈ B
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  apply B.sum_mem
  intro i _
  exact (hgraded i).1 (DirectSum.decompose 𝒜 a i).property

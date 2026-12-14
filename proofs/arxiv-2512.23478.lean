import OMAStatements.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hNested α _ hα hcover
  let selected : Set (Submodule ℂ V) := {P | P ∈ S ∧ α ∈ P}
  have hchain : IsChain (· ≤ ·) selected := by
    intro P hP Q hQ hne
    by_contra hcomp
    obtain ⟨hnotPQ, hnotQP⟩ := not_or.mp hcomp
    have hsubset : ({P, Q} : Finset (Submodule ℂ V)) ⊆ S := by
      intro R hR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact hP.1
      · exact hQ.1
    have hindependent := (hNested {P, Q} hsubset (by
      intro R hR U hU hRU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR hU
      rcases hR with rfl | rfl <;> rcases hU with rfl | rfl
      · exact (hRU rfl).elim
      · exact ⟨hnotPQ, hnotQP⟩
      · exact ⟨hnotQP, hnotPQ⟩
      · exact (hRU rfl).elim)).1
    have hdisjoint : Disjoint P Q := (Finset.supIndep_pair hne).mp hindependent
    exact hα (Submodule.disjoint_def.mp hdisjoint α hP.2 hQ.2)
  have hfinite : selected.Finite := S.finite_toSet.subset (fun _ hP => hP.1)
  obtain ⟨P, hminimal⟩ := hfinite.exists_minimal (show selected.Nonempty from hcover)
  have hleast : IsLeast selected P := by
    refine ⟨hminimal.1, ?_⟩
    intro Q hQ
    rcases hchain.total hminimal.1 hQ with hPQ | hQP
    · exact hPQ
    · exact hminimal.2 hQ hQP
  exact ⟨hchain, P, hleast, fun Q hQ => hQ.unique hleast⟩

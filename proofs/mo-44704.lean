import OMAStatements.S_mo_44704

open OMA.S_mo_44704

theorem OMA.solution : type_of% @OMA.S_mo_44704.main := by
  rintro ⟨n, g, overArc, positive, hrel, huniv⟩
  have hstep : ∀ i : Fin n, g i.succ = g i.castSucc := by
    intro i
    have h := hrel.1 i
    split at h <;> exact h.symm
  have hall : ∀ i : Fin (n + 1), g i = g 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [hstep i, ih]
  obtain ⟨f, _, huniq⟩ := huniv Bool g hrel
  have h1 := huniq id ⟨fun _ _ => rfl, fun _ => rfl⟩
  have h2 := huniq (fun _ => g 0) ⟨fun _ _ => rfl, fun i => (hall i).symm⟩
  have h3 := congrFun (h1.trans h2.symm) (!(g 0))
  generalize g 0 = b at h3
  cases b <;> simp at h3

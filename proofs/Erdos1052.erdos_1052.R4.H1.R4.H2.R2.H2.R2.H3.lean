import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2

/-! Bound the length of a chain by counting its marks and bounding its unmarked runs. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2.H3 := by
  intro r mark S A bound l
  have runs (xs front : List ℕ) (free : ∀ p ∈ front, mark p = false)
      (mem : ∀ p ∈ front ++ xs, p ∈ S) (chain : (front ++ xs).IsChain r) :
      front.length + xs.length ≤ ((xs.filter mark).length + 1) * (A + 1) := by
    induction xs generalizing front with
    | nil =>
      have h := bound front (by simpa using mem) (by simpa using chain) free
      simpa using h.trans (Nat.le_succ A)
    | cons x xs ih =>
      cases hx : mark x with
      | false =>
        have h := ih (front ++ [x]) (by simp [List.mem_append]; aesop)
          (by simpa [List.append_assoc] using mem)
          (by simpa [List.append_assoc] using chain)
        simpa [List.filter_cons, hx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      | true =>
        have hfront := bound front (fun p hp => mem p (List.mem_append_left _ hp))
          chain.left_of_append free
        have htail := ih [] (by simp)
          (by intro p hp; exact mem p (List.mem_append_right _ (List.mem_cons_of_mem x hp)))
          (by simpa using chain.right_of_append.tail)
        simp only [List.length_nil, Nat.zero_add] at htail
        simp [hx, Nat.add_mul] at *
        omega
  intro mem chain
  simpa using runs l [] (by simp) (by simpa using mem) (by simpa using chain)

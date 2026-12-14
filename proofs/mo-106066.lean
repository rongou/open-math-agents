import OMAStatements.S_mo_106066

-- At q = 0 the two left sides are 3 and 4. Symmetry makes their right sides equal.
open OMA.S_mo_106066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106066.main) := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (0 : ℝ) < 1 := by norm_num
  have a := hp 2 1 1 h2 h1 h1
  have b := hp 1 2 2 h1 h2 h2
  rw [show qprod p 2 1 = qprod p 1 2 by simp [qprod, add_comm], ← b] at a
  norm_num [qprod] at a

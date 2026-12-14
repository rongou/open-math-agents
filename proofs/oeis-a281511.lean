import OMAStatements.S_oeis_a281511

-- Problem: oeis-a281511
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a281511.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A281511

open OMA.S_oeis_a281511

theorem pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

theorem getD_boundary (l : List ℕ) (x : ℕ) (t : List ℕ) :
    (l ++ (x :: t)).getD l.length 0 = x := by
  simp [List.getD_append]

theorem pre_last_two (n : ℕ) :
    (pre (n + 2)).getD n 0 = a n ∧
    (pre (n + 2)).getD (n + 1) 0 = a (n + 1) := by
  constructor
  · simpa only [pre, a, List.append_assoc, List.singleton_append, pre_length] using
      getD_boundary (pre n) (a n) [a (n + 1)]
  · change (pre (n + 1) ++ [a (n + 1)]).getD (n + 1) 0 = a (n + 1)
    simpa only [pre_length] using getD_boundary (pre (n + 1)) (a (n + 1)) []

theorem mem_of_sInf_eq_one {s : Set ℕ} (h : sInf s = 1) : 1 ∈ s := by
  by_cases hs : s.Nonempty
  · rw [← h]
    exact Nat.sInf_mem hs
  · rw [Set.not_nonempty_iff_eq_empty.mp hs] at h
    simp at h

theorem no_three_ones (n : ℕ) (h₀ : a n = 1) (h₁ : a (n + 1) = 1) :
    a (n + 2) ≠ 1 := by
  intro h₂
  unfold a OMA.S_oeis_a281511.next at h₂
  obtain ⟨_, havoid⟩ := mem_of_sInf_eq_one h₂
  obtain ⟨hp, hp₁⟩ := pre_last_two n
  exact havoid ⟨n, 1, 1, le_rfl, le_rfl, (pre_length (n + 2)).symm,
    hp.trans h₀, hp₁.trans h₁, hp₁.trans h₁⟩

end A281511

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281511.main) := by
  intro h
  obtain ⟨n, h₀, h₁, h₂⟩ := h 1 1 2 (by omega) (by omega) (by omega)
  exact A281511.no_three_ones n h₀ h₁ h₂


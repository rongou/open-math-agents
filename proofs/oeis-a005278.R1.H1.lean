import OMAReductions.R_oeis_a005278_R1

private def a : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,103,127,139,157,173]

private def b (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all fun d => n % d != 0

private theorem c (n : ℕ) (h : b n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [b, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne] at h
  refine ⟨h.1, fun d hd hs hdiv => ?_⟩
  exact h.2 d (List.mem_range'_1.mpr (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

private def d (j : ℕ) : Bool :=
  a.any fun p => decide (p < 2 * j - p) &&
    b p && b (2 * j - p)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem e (q : Fin 51) :
    (List.range' (q.val * 100) 100).all (fun j => decide (j < 4 ∨ 5000 < j) || d j) = true := by
  fin_cases q <;> decide +kernel

private theorem f (j : ℕ) (g : 4 ≤ j) (i : j ≤ 5000) :
    ∃ p ∈ a, p < 2 * j - p ∧ p.Prime ∧ (2 * j - p).Prime := by
  have h := List.all_eq_true.mp (e ⟨j / 100, by omega⟩) j
    (List.mem_range'_1.mpr (by dsimp; omega))
  have k : ¬ (j < 4 ∨ 5000 < j) := by omega
  obtain ⟨p, m, l⟩ := List.any_eq_true.mp (show d j = true by simpa [k] using h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at l
  exact ⟨p, m, l.1.1, c _ l.1.2, c _ l.2⟩

theorem OMA.solution : OMA.R_oeis_a005278_R1.H1 := by
  intro k s u v w
  have q : 7 ≤ k := by
    by_contra! h
    obtain ⟨r, t⟩ := s
    rcases (show k = 3 ∨ k = 5 by omega) with rfl | rfl <;> exact v (by decide)
  obtain ⟨j, x⟩ : ∃ j, k + 1 = 2 * j := by
    obtain ⟨r, t⟩ := s
    exact ⟨r + 1, by omega⟩
  obtain ⟨p, _, n, m, z⟩ := f j (by omega) (by omega)
  exact ⟨p, 2 * j - p, m, z, n, by omega⟩


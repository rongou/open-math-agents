import OMAReductions.R_oeis_a370740_R1

-- Credit: @JohannesDav
open OMA.S_oeis_a370740

private lemma length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_step (n : ℕ) : a (n + 2) = next (terms n) := by
  simp [a, terms, List.getD_eq_getElem?_getD, length_terms]

private lemma prefixes {n m : ℕ} (h : n ≤ m) : terms n ⊆ terms m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => List.mem_append_left _ (ih h)

private def candidates (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}}

private lemma chosen {L : List ℕ} (h : 0 < next L) : next L ∈ candidates L := by
  have hn : (candidates L).Nonempty := by
    by_contra! he
    change 0 < sInf (candidates L) at h
    simp [he, Nat.sInf_empty] at h
  exact Nat.sInf_mem hn

theorem OMA.solution : OMA.R_oeis_a370740_R1.H2 := by
  intro i j hi hij hpi hpj
  have positive {x : ℕ} (h : IsPrimorial x) : 0 < x := by
    obtain ⟨m, rfl⟩ := h
    exact primorial_pos m
  obtain _ | _ | j := j <;> try omega
  rw [at_step] at hpj ⊢
  have last := chosen (positive hpj)
  obtain _ | _ | i := i
  · omega
  · have fresh := last.2.1
    have mem : 1 ∈ terms j := prefixes (Nat.zero_le j) (show 1 ∈ terms 0 by decide)
    change 1 < next (terms j)
    have := positive hpj
    by_contra! h
    exact fresh (by simpa [show next (terms j) = 1 by omega] using mem)
  rw [at_step] at hpi ⊢
  have first := chosen (positive hpi)
  let L := terms i
  let T : Set ℕ := {q | IsPrimorial q ∧ q ∉ L}
  have latemem : next (terms j) ∈ T :=
    ⟨hpj, fun h => last.2.1 (prefixes (by omega : i ≤ j) h)⟩
  have target := Nat.sInf_mem (Set.nonempty_of_mem latemem)
  have equation : rad (next L * L.getLastD 1) = sInf T := first.2.2
  have nonzero : L.getLastD 1 ≠ 0 := by
    intro zero
    have one : sInf T = 1 := by rw [← equation, zero, Nat.mul_zero]; simp [rad]
    exact target.2 (one ▸ prefixes (Nat.zero_le i) (show 1 ∈ terms 0 by decide))
  have hq := positive hpi
  obtain ⟨m, hm⟩ := hpi
  have sq : Squarefree (next L) := hm ▸ squarefree_primorial m
  have divides : next L ∣ rad (next L * L.getLastD 1) := by
    have sub : (next L).primeFactors ⊆ (next L * L.getLastD 1).primeFactors := by
      rw [Nat.primeFactors_mul (Nat.ne_of_gt hq) nonzero]
      exact Finset.subset_union_left
    simpa [rad, Nat.prod_primeFactors_of_squarefree sq] using
      Finset.prod_dvd_prod_of_subset _ _ id sub
  have low := Nat.le_of_dvd (positive target.1) (equation ▸ divides)
  apply lt_of_le_of_ne (low.trans (Nat.sInf_le latemem))
  intro eq
  apply last.2.1
  exact prefixes (by omega : i+1 ≤ j) (show next (terms j) ∈ terms (i+1) by simp [terms, ← eq, L])

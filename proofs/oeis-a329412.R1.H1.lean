import OMAReductions.R_oeis_a329412_R1

-- Step oeis-a329412.R1.H1: hypothesis H1 of reduction oeis-a329412.R1
-- Credit: @sashaMSU

open OMA.S_oeis_a329412 OMA.R_oeis_a329412_R1

private def countPrimes (terms : List ℕ) : ℕ :=
  (terms.filter (fun s => decide s.Prime)).length

private lemma count_split (x y z m : ℕ) :
    primeSums x y z m = countPrimes [x + y, x + z, y + z] + countPrimes [m + x, m + y, m + z] := by
  have h : ([x + y, x + z, x + m, y + z, y + m, z + m] : List ℕ).Perm
      ([x + y, x + z, y + z] ++ [x + m, y + m, z + m]) :=
    List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
  change countPrimes [x + y, x + z, x + m, y + z, y + m, z + m] = _
  calc
    _ = countPrimes ([x + y, x + z, y + z] ++ [x + m, y + m, z + m]) := (h.filter _).length_eq
    _ = _ := by simp only [countPrimes, List.filter_append, List.length_append, Nat.add_comm m]

private lemma fresh_inf (l : List ℕ) {S : Set ℕ} (hS : ∀ m ∈ S, m ∉ l)
    (h : 0 < sInf S) : sInf S ∉ l := by
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at h
    simp at h
  exact hS _ (Nat.sInf_mem hne)

private lemma next_fresh_if_pos (l : List ℕ) (h : 0 < next l) : next l ∉ l := by
  unfold next at h ⊢
  by_cases hs : l.length < 3
  · rw [if_pos hs] at h ⊢
    exact fresh_inf l (fun _ hm => hm.2) h
  · rw [if_neg hs] at h ⊢
    exact fresh_inf l (fun _ hm => hm.2.1) h

private lemma later_not_small {i : ℕ} (hi : 3 ≤ i) : a i ≠ 1 ∧ a i ≠ 2 := by
  have hs : a i = next (tab (i - 1)) := by
    have h := a_succ (i - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  have hfresh (k : ℕ) (hk : k ∈ tab 2) (hkpos : 0 < k) : a i ≠ k := by
    intro he
    have hp : 0 < next (tab (i - 1)) := by omega
    apply next_fresh_if_pos (tab (i - 1)) hp
    rw [← hs, he]
    exact tab_subset (by omega) k hk
  exact ⟨hfresh 1 (by rw [tab_two]; simp) (by decide), hfresh 2 (by rw [tab_two]; simp) (by decide)⟩

private lemma same_parity_not_prime {x y : ℕ} (h : x % 2 = y % 2) (h2 : x + y ≠ 2) :
    ¬ (x + y).Prime := by
  intro hp
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  omega

/-- Make the sum with the minority-parity term prime. -/
private lemma extend_with_prime (x y z B : ℕ) (hyz : y % 2 = z % 2) (hxy : x % 2 ≠ y % 2) :
    ∃ m > B, (m + x).Prime ∧ ¬ (m + y).Prime ∧ ¬ (m + z).Prime := by
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes (B + x + 3)
  let m := p - x
  have hm : m + x = p := Nat.sub_add_cancel (by omega)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hmy : m % 2 = y % 2 := by omega
  exact ⟨m, by dsimp [m]; omega, hm.symm ▸ hp,
    same_parity_not_prime hmy (by omega), same_parity_not_prime (hmy.trans hyz) (by omega)⟩

private lemma one_new_prime (x y z B : ℕ) (hmix : ¬ (x % 2 = y % 2 ∧ x % 2 = z % 2)) :
    ∃ m > B, countPrimes [m + x, m + y, m + z] = 1 := by
  by_cases hxy : x % 2 = y % 2
  · have hzx : z % 2 ≠ x % 2 := fun h => hmix ⟨hxy, h.symm⟩
    obtain ⟨m, hm, hz, hx, hy⟩ := extend_with_prime z x y B hxy hzx
    exact ⟨m, hm, by simp [countPrimes, hx, hy, hz]⟩
  · by_cases hxz : x % 2 = z % 2
    · obtain ⟨m, hm, hy, hx, hz⟩ := extend_with_prime y x z B hxz (Ne.symm hxy)
      exact ⟨m, hm, by simp [countPrimes, hx, hy, hz]⟩
    · have hyz : y % 2 = z % 2 := by omega
      obtain ⟨m, hm, hx, hy, hz⟩ := extend_with_prime x y z B hyz hxy
      exact ⟨m, hm, by simp [countPrimes, hx, hy, hz]⟩

theorem OMA.solution : OMA.R_oeis_a329412_R1.H1 := by
  intro N hN hcount
  by_cases hsmall : N ≤ 4
  · interval_cases N
    · exact ((by decide : (2 : ℕ) ≠ 1) (primeSums3_base.symm.trans hcount)).elim
    · refine ⟨5, ?_⟩
      change 1 ≤ 5 ∧ 5 ∉ tab 4 ∧ primeSums (a 2) (a 3) (a 4) 5 = 2
      rw [tab_four, a_two, a_three, a_four]
      decide
  · let x := a (N - 2)
    let y := a (N - 1)
    let z := a N
    change countPrimes [x + y, x + z, y + z] = 1 at hcount
    have hx : x ≠ 1 ∧ x ≠ 2 := later_not_small (by omega)
    have hy : y ≠ 1 ∧ y ≠ 2 := later_not_small (by omega)
    have hz : z ≠ 1 ∧ z ≠ 2 := later_not_small (by omega)
    have hmix : ¬ (x % 2 = y % 2 ∧ x % 2 = z % 2) := by
      rintro ⟨hxy, hxz⟩
      have hxy' := same_parity_not_prime hxy (by omega)
      have hxz' := same_parity_not_prime hxz (by omega)
      have hyz' := same_parity_not_prime (hxy.symm.trans hxz) (by omega)
      simp [countPrimes, hxy', hxz', hyz'] at hcount
    obtain ⟨m, hm, hp⟩ := one_new_prime x y z (tab N).sum hmix
    have hfresh : m ∉ tab N := fun h => (not_le_of_gt hm) (List.le_sum_of_mem h)
    refine ⟨m, ?_⟩
    change 1 ≤ m ∧ m ∉ tab N ∧ primeSums x y z m = 2
    exact ⟨by omega, hfresh, by rw [count_split, hcount, hp]⟩


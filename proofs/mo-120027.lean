import OMAStatements.S_mo_120027

-- Credit: @pmcao
open OMA.S_mo_120027 Finset

private lemma upper {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hf : FeasibleOutdegree n m d) : d ≤ n / 2 := by
  classical
  obtain ⟨adj, _, hclosed, hdeg⟩ := hf
  by_contra! h
  let ins (v : Fin n) := univ.filter fun u => adj u v
  have total : (∑ v, outdegree adj v) = ∑ v, (ins v).card := by
    simp only [outdegree, ins, card_filter]
    rw [sum_comm]
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩
    (total ▸ sum_le_sum fun v _ => hdeg v : (∑ _ : Fin n, d) ≤ ∑ v, (ins v).card)
  have two (u : Fin n) : Walk adj u v 2 := by
    have := hdeg u; unfold outdegree at this
    obtain ⟨w, hw⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ (univ.filter (adj u))) (subset_univ (ins v)) (by simp; omega)
    exact .step (mem_filter.mp (mem_inter.mp hw).1).2
      (.step (mem_filter.mp (mem_inter.mp hw).2).2 (.nil v))
  have paths (k : ℕ) (u : Fin n) : Walk adj u v (2+k) := by
    induction k generalizing u with
    | zero => exact two u
    | succ k ih =>
      cases two u with
      | step he _ => exact .step he (ih _)
  exact hclosed v (by simpa [Nat.add_sub_of_le hm] using paths (m-2) v)

private lemma bipartite_feasible (n m : ℕ) (hm : Odd m) : FeasibleOutdegree n m (n / 2) := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := n/2) (by simp; omega)
  let adj (u v : Fin n) := ¬ (u ∈ s ↔ v ∈ s)
  refine ⟨adj, by simp [adj], ?_, ?_⟩
  · have parity {u v : Fin n} {k : ℕ} (p : Walk adj u v k) :
        k % 2 = if (u ∈ s ↔ v ∈ s) then 0 else 1 := by
      induction p with
      | nil => simp
      | @step u v w k huv _ ih =>
        change ¬ (u ∈ s ↔ v ∈ s) at huv
        by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;>
          simp_all <;> omega
    intro v p
    have := parity p
    obtain ⟨j, hj⟩ := hm
    simp at this
    omega
  · intro v
    have he : outdegree adj v = (if v ∈ s then sᶜ else s).card := by
      unfold outdegree
      congr 1
      ext u
      by_cases hv : v ∈ s <;> simp [adj, hv]
    rw [he]
    split <;> simp [card_compl, Fintype.card_fin, hs] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_120027.main := by
  classical
  constructor
  · intro n m d hn hm hf
    by_cases hone : m = 1
    · subst m
      obtain ⟨a, hloop, _, hd⟩ := hf
      let v : Fin n := ⟨0, hn⟩
      have ht := (card_lt_iff_ne_univ (univ.filter (a v))).2 (by
        intro h
        exact hloop v (mem_filter.mp (h.symm ▸ mem_univ v)).2)
      simpa [outdegree] using (hd v).trans_lt ht
    · have hb := upper hn (by omega : 2 ≤ m) hf
      by_cases hd : d = 0
      · subst d
        simpa using Nat.mul_pos hm hn
      · calc
          d * (2*m-1) < d * (2*m) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hd)
          _ = m * (2*d) := by ring
          _ ≤ m * n := Nat.mul_le_mul_left _ (by omega)
  · intro n m hn hm hodd
    exact ⟨bipartite_feasible n m hodd, fun _ hd => upper hn (by omega) hd⟩

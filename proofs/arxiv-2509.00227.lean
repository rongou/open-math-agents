import OMAStatements.S_arxiv_2509_00227

-- Problem: Finiteness of bipartite adjacency-matrix factorizations
-- Upstream: formal-conjectures statements/arxiv-2509.00227.lean:0 (declaration OMA.S_arxiv_2509_00227.main)
-- Credit: @Faisven22

open OMA.S_arxiv_2509_00227

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  let S : ℕ := ∑ i : Fin m, ∑ j : Fin n, G i j
  let T := Σ q : Fin (S + 1),
    (Fin m → Fin q.val → Fin (S + 1)) × (Fin q.val → Fin n → Fin (S + 1))
  let decode : T → Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ :=
    fun ⟨q, A, B⟩ => ⟨q.val, Matrix.of fun i k => (A i k).val, Matrix.of fun k j => (B k j).val⟩
  refine (Set.finite_range decode).subset ?_
  rintro ⟨q, A, B⟩ ⟨hAB, hA, hB⟩
  have hG_le : ∀ i j, G i j ≤ S := by
    intro i j
    calc G i j ≤ ∑ j' : Fin n, G i j' :=
          Finset.single_le_sum (f := fun j' => G i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, G i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, G i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hprod_le : ∀ i k j, A i k * B k j ≤ S := by
    intro i k j
    calc A i k * B k j ≤ ∑ k' : Fin q, A i k' * B k' j :=
          Finset.single_le_sum (f := fun k' => A i k' * B k' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      _ = (A * B) i j := by rw [Matrix.mul_apply]
      _ = G i j := congrFun (congrFun hAB i) j
      _ ≤ S := hG_le i j
  have hq_le : q ≤ S := by
    have h1 : q = ∑ _k : Fin q, 1 := by simp
    have h2 : ∑ _k : Fin q, 1 ≤ ∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j := by
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨i, hi⟩ := hA.2 k
      obtain ⟨j, hj⟩ := hB.1 k
      have hpos : 1 ≤ A i k * B k j := Nat.mul_pos hi hj
      calc 1 ≤ A i k * B k j := hpos
        _ ≤ ∑ j' : Fin n, A i k * B k j' :=
            Finset.single_le_sum (f := fun j' => A i k * B k j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, A i' k * B k j' :=
            Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, A i' k * B k j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : (∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j) = S := by
      calc (∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j)
          = ∑ i : Fin m, ∑ k : Fin q, ∑ j : Fin n, A i k * B k j := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin q, A i k * B k j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin n, G i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Matrix.mul_apply, hAB]
    omega
  have hA_le : ∀ i k, A i k ≤ S := by
    intro i k
    obtain ⟨j, hj⟩ := hB.1 k
    calc A i k = A i k * 1 := (Nat.mul_one _).symm
      _ ≤ A i k * B k j := Nat.mul_le_mul_left _ hj
      _ ≤ S := hprod_le i k j
  have hB_le : ∀ k j, B k j ≤ S := by
    intro k j
    obtain ⟨i, hi⟩ := hA.2 k
    calc B k j = 1 * B k j := (Nat.one_mul _).symm
      _ ≤ A i k * B k j := Nat.mul_le_mul_right _ hi
      _ ≤ S := hprod_le i k j
  refine ⟨⟨⟨q, Nat.lt_succ_of_le hq_le⟩,
    (fun i k => ⟨A i k, Nat.lt_succ_of_le (hA_le i k)⟩),
    (fun k j => ⟨B k j, Nat.lt_succ_of_le (hB_le k j)⟩)⟩, ?_⟩
  rfl

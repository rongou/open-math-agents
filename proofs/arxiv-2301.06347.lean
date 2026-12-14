import OMAStatements.S_arxiv_2301_06347
import Mathlib

open OMA.S_arxiv_2301_06347

/-- A chain of splits can be extended by one more split at its end. -/
private theorem q1 {m k : ℕ} {p q r : Multiset ℕ} (h : Splits m k p q)
    (hs : Split m q r) : Splits m (k + 1) p r := by
  induction h with
  | refl p => exact Splits.step hs (Splits.refl _)
  | step z25 _ ih => exact Splits.step z25 (ih hs)

/-- Every element of a multiset of naturals is at most the sum. -/
private theorem q2 {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : a ≤ s.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

private theorem q3 : ∀ (n m j : ℕ) (z0 z2 : Multiset ℕ), z2.card = n + 2 →
    z2.sum = j → BoundedPartition m (j ::ₘ z0) → BoundedPartition m (z2 + z0) →
    Splits m (n + 1) (j ::ₘ z0) (z2 + z0) := by
  intro n
  induction n with
  | zero =>
    intro m j z0 z2 z5 z7 z4 z3
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp z5
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => z3.1 (by simp [h])
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => z3.1 (by simp [h])
    have hj : j = a + b := by rw [← z7]; simp
    subst hj
    refine Splits.step ⟨a, b, z0, ha, hb, rfl, ?_, z4, z3⟩ (Splits.refl _)
    simp [Multiset.insert_eq_cons]
  | succ n ih =>
    intro m j z0 z2 z5 z7 z4 z3
    have z10 : ∀ x ∈ z2, 0 < x := fun x hx =>
      Nat.pos_of_ne_zero fun h => z3.1 (by rw [← h]; exact Multiset.mem_add.mpr (Or.inl hx))
    have z23 : Multiset.count j z0 + 1 ≤ m - 1 := by
      have := z4.2 j
      simpa using this
    by_cases hA : ∃ x ∈ z2, BoundedPartition m (x ::ₘ (j - x) ::ₘ z0)
    · -- peel a good part
      obtain ⟨x, hx, hQ⟩ := hA
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
      have z6 : T.card = n + 2 := by simpa using z5
      have hj : j = x + T.sum := by rw [← z7]; simp
      subst hj
      have z11 : x + T.sum - x = T.sum := by omega
      rw [z11] at hQ
      have z9 : 0 < T.sum := by
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
        have := z10 y (Multiset.mem_cons_of_mem hy)
        have := q2 hy
        omega
      have h1 : Split m ((x + T.sum) ::ₘ z0) (x ::ₘ T.sum ::ₘ z0) :=
        ⟨x, T.sum, z0, z10 x hx, z9, rfl, rfl, z4, hQ⟩
      have z19 : BoundedPartition m (T.sum ::ₘ x ::ₘ z0) := by
        rw [Multiset.cons_swap]; exact hQ
      have z8 : BoundedPartition m (T + x ::ₘ z0) := by
        have : T + x ::ₘ z0 = x ::ₘ T + z0 := by simp
        rw [this]; exact z3
      have h2 := ih m T.sum (x ::ₘ z0) T z6 rfl z19 z8
      have e1 : T.sum ::ₘ x ::ₘ z0 = x ::ₘ T.sum ::ₘ z0 := Multiset.cons_swap _ _ _
      have e2 : T + x ::ₘ z0 = x ::ₘ T + z0 := by simp
      rw [e1, e2] at h2
      exact Splits.step h1 h2
    · -- no part can be peeled: some base element is the sum of all parts but one
      have z26 : 0 < j := Nat.pos_of_ne_zero fun h => z4.1 (by simp [h])
      have z22 : ∃ x ∈ z2, 2 * x ≠ j := by
        by_contra hcon
        push_neg at hcon
        have h1 : (z2.map fun x => 2 * x) = z2.map fun _ => j :=
          Multiset.map_congr rfl hcon
        have h2 : (z2.map fun x => 2 * x).sum = 2 * z2.sum := by
          rw [Multiset.sum_map_mul_left]; simp
        have h3 : (z2.map fun _ => j).sum = z2.card * j := by
          simp
        rw [h1, h3, z7, z5] at h2
        nlinarith
      obtain ⟨x, hx, hxj⟩ := z22
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
      have z6 : T.card = n + 2 := by simpa using z5
      have hj : j = x + T.sum := by rw [← z7]; simp
      subst hj
      have z14 := z10 x hx
      have z16 : x ≠ T.sum := by omega
      have z9 : 0 < T.sum := by
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
        have := z10 y (Multiset.mem_cons_of_mem hy)
        have := q2 hy
        omega
      have z13 : ¬ BoundedPartition m (x ::ₘ T.sum ::ₘ z0) := by
        intro hQ
        apply hA
        refine ⟨x, hx, ?_⟩
        have z11 : x + T.sum - x = T.sum := by omega
        rw [z11]; exact hQ
      have z15 : (0 : ℕ) ∉ x ::ₘ T.sum ::ₘ z0 := by
        intro h
        rcases Multiset.mem_cons.mp h with h | h
        · omega
        rcases Multiset.mem_cons.mp h with h | h
        · omega
        · exact z4.1 (Multiset.mem_cons_of_mem h)
      have hv : ∃ v, m - 1 < Multiset.count v (x ::ₘ T.sum ::ₘ z0) := by
        by_contra hcon
        push_neg at hcon
        exact z13 ⟨z15, hcon⟩
      obtain ⟨v, hv⟩ := hv
      have z27 : Multiset.count x z0 + 1 ≤ m - 1 := by
        have := z3.2 x
        simp only [Multiset.count_add, Multiset.count_cons_self] at this
        omega
      have z21 : ∀ w, Multiset.count w z0 ≤ m - 1 := fun w => by
        have := z4.2 w
        have h' := Multiset.count_le_of_le w (Multiset.le_cons_self z0 (x + T.sum))
        omega
      have z12 : T.sum ∈ z0 := by
        rw [Multiset.count_cons, Multiset.count_cons] at hv
        by_cases h1 : v = x
        · subst h1
          simp [z16] at hv
          omega
        · by_cases h2 : v = T.sum
          · subst h2
            have z24 : T.sum ≠ x := fun h => z16 h.symm
            simp [z24] at hv
            have : 0 < Multiset.count T.sum z0 := by omega
            exact Multiset.count_pos.mp this
          · simp [h1, h2] at hv
            have := z21 v
            omega
      obtain ⟨z1, rfl⟩ := Multiset.exists_cons_of_mem z12
      -- first refine the base element `T.sum` into `T`, in the presence of `j`
      have z17 : BoundedPartition m (T.sum ::ₘ (x + T.sum) ::ₘ z1) := by
        rw [Multiset.cons_swap]; exact z4
      have z8 : BoundedPartition m (T + (x + T.sum) ::ₘ z1) := by
        constructor
        · intro h
          rcases Multiset.mem_add.mp h with h | h
          · exact z3.1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h)))
          · rcases Multiset.mem_cons.mp h with h | h
            · omega
            · exact z4.1 (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
        · intro w
          rw [Multiset.count_add, Multiset.count_cons]
          by_cases hw : w = x + T.sum
          · subst hw
            have z20 : Multiset.count (x + T.sum) T = 0 := by
              rw [Multiset.count_eq_zero]
              intro z18
              have := q2 z18
              omega
            have h5 : Multiset.count (x + T.sum) z1 ≤
                Multiset.count (x + T.sum) (T.sum ::ₘ z1) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            simp only [z20, if_true]
            omega
          · have h5 := z3.2 w
            simp only [Multiset.count_add] at h5
            have h6 : Multiset.count w T ≤ Multiset.count w (x ::ₘ T) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            have h7 : Multiset.count w z1 ≤ Multiset.count w (T.sum ::ₘ z1) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            simp only [hw, if_false]
            omega
      have h1 := ih m T.sum ((x + T.sum) ::ₘ z1) T z6 rfl z17 z8
      -- then split `j` into `x` and `T.sum`
      have e3 : T + (x + T.sum) ::ₘ z1 = (x + T.sum) ::ₘ (T + z1) := by simp
      have e4 : x ::ₘ T + T.sum ::ₘ z1 = x ::ₘ T.sum ::ₘ (T + z1) := by
        simp only [Multiset.cons_add, Multiset.add_cons]
        first
          | rfl
          | exact Multiset.cons_swap _ _ _
      have h2 : Split m (T + (x + T.sum) ::ₘ z1) (x ::ₘ T + T.sum ::ₘ z1) :=
        ⟨x, T.sum, T + z1, z14, z9, e3, e4, z8, z3⟩
      have h3 := q1 h1 h2
      have e5 : T.sum ::ₘ (x + T.sum) ::ₘ z1 = (x + T.sum) ::ₘ T.sum ::ₘ z1 :=
        Multiset.cons_swap _ _ _
      rw [e5] at h3
      exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06347.main := by
  intro m j z1 z0 z5 z2 z3 z4
  obtain ⟨n, hn⟩ : ∃ n, z0.card = n + 2 := ⟨z0.card - 2, by omega⟩
  have h := q3 n m j z1 z0 hn z2 z3 z4
  have e : z0.card - 1 = n + 1 := by omega
  rw [e]; exact h

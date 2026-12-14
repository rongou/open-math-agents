import OMAStatements.S_oeis_a173239

open OMA.S_oeis_a173239 Finset

lemma oma_weight {n k a : ℕ} (q : Nat.Partition n) (h : a ≤ q.parts.count k) : a * k ≤ n := by
  have hs := congrArg Multiset.sum (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp h))
  simp [q.parts_sum] at hs
  omega

def oma_addParts (n k a : ℕ) (hk : 0 < k) (ha : a * k ≤ n) :
    Nat.Partition (n - a * k) ≃ {q : Nat.Partition n // a ≤ q.parts.count k} where
  toFun q := ⟨⟨q.parts + Multiset.replicate a k, by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact q.parts_pos hx
      · have := (Multiset.mem_replicate.mp hx).2
        grind,
      by simp [q.parts_sum, Nat.sub_add_cancel ha]⟩, by simp⟩
  invFun q := ⟨q.val.parts - Multiset.replicate a k,
    fun {_} hx => q.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hx), by
      have he := Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp q.property)
      have hs := congrArg Multiset.sum he
      simp [q.val.parts_sum] at hs
      omega⟩
  left_inv q := by
    apply Nat.Partition.ext
    simp
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp q.property)

lemma oma_entry (k n j : ℕ) (hk : 1 ≤ k) (hj : j ≤ n / k) :
    T k n j = ∑ q : Nat.Partition (n + k), if j + 1 ≤ q.parts.count k then 1 else 0 := by
  have hmul : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hj
  have h : (j + 1) * k ≤ n + k := by rwa [Nat.add_mul, one_mul, Nat.add_le_add_iff_right]
  rw [T, p, show n - k * j = n + k - (j + 1) * k by rw [Nat.mul_comm k j, Nat.add_mul, one_mul]; omega,
    Fintype.card_congr (oma_addParts _ _ _ hk h)]
  rw [← sum_filter]
  simp [Fintype.card_subtype]

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  intro k n hk
  unfold rowSum numParts
  calc
    _ = ∑ j ∈ range (n / k + 1), ∑ q : Nat.Partition (n + k),
        if j + 1 ≤ q.parts.count k then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      exact oma_entry k n j hk (by have := mem_range.mp hj; omega)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have hb : q.parts.count k ≤ n / k + 1 := by
        by_contra! h
        have hw := oma_weight q (le_refl (q.parts.count k))
        have hm := Nat.mul_le_mul_right k (show n / k + 2 ≤ q.parts.count k by omega)
        have hn : n < (n / k + 1) * k := by
          by_contra! hn
          have := (Nat.le_div_iff_mul_le hk).mpr hn
          omega
        rw [show n / k + 2 = n / k + 1 + 1 by omega, Nat.add_mul, one_mul] at hm
        omega
      rw [← sum_filter]
      have hf : (range (n / k + 1)).filter (fun j => j + 1 ≤ q.parts.count k) = range (q.parts.count k) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [hf]
      simp
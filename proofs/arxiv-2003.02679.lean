import OMAStatements.S_arxiv_2003_02679

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_02679.main := by
  intro k n c hc hn
  classical
  split_ifs with h
  swap
  · have : IsEmpty {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} :=
      ⟨fun a => h (a.2.2 ▸ Finset.sum_le_sum fun i _ => a.2.1 i)⟩
    exact Nat.card_of_isEmpty
  let free := (∑ i, c i) - n
  have hfree (i : Fin (k + 1)) : free ≤ c i := by
    simp [free, Fin.sum_univ_castSucc]
    have := hc (Fin.le_last i)
    omega
  have hsum (a : Fin (k + 1) → ℕ) (ha : ∀ i, a i ≤ c i) :
      (∑ i, (c i - a i)) + (∑ i, a i) = ∑ i, c i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (ha i))
  have hle (a : {a : Fin (k + 1) → ℕ // ∑ i, a i = free}) (i : Fin (k + 1)) : a.val i ≤ c i :=
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j))
      (Finset.mem_univ i)).trans_eq a.prop).trans (hfree i)
  let e : {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} ≃
      {a : Fin (k + 1) → ℕ // ∑ i, a i = free} :=
    { toFun := fun a => ⟨fun i => c i - a.val i, by
        have he := hsum a.val a.prop.1
        rw [a.prop.2] at he
        dsimp [free]
        omega⟩
      invFun := fun a => by
        refine ⟨fun i => c i - a.val i, ⟨fun i => Nat.sub_le _ _, ?_⟩⟩
        have he := hsum a.val (hle a)
        rw [a.prop] at he
        dsimp [free] at he
        change (∑ i, (c i - a.val i)) = n
        omega
      left_inv := fun a => by
        apply Subtype.ext
        funext i
        exact Nat.sub_sub_self (a.prop.1 i)
      right_inv := fun a => by
        apply Subtype.ext
        funext i
        apply Nat.sub_sub_self
        exact hle a i }
  let e' : {a : Fin (k + 1) → ℕ // ∑ i, a i = free} ≃
      (Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag free :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show k + 1 + free - 1 = k + free by omega]
  exact Nat.choose_symm_add.symm


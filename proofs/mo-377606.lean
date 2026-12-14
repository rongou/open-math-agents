import OMAStatements.S_mo_377606

-- Problem: irredundant bases of S_n (MathOverflow 377606, answer on IBIS groups)
-- Upstream: statements/mo-377606.lean (declaration OMA.S_mo_377606.main)
-- Irredundance makes the entries distinct; a base misses at most one point (else a
-- transposition of two missed points fixes the base); and an irredundant list cannot cover
-- all n points, since a permutation fixing n - 1 points fixes the last one too.

namespace OMA.P377606

lemma get_mem_take {α : Type*} (l : List α) (a b : Fin l.length) (h : a.val < b.val) :
    l.get a ∈ l.take b := by
  have hlen : a.val < (l.take b).length := by simp; omega
  have : (l.take b)[a.val]'hlen = l.get a := by simp [List.getElem_take]
  rw [← this]
  exact List.getElem_mem _

end OMA.P377606

open OMA.P377606 in
theorem OMA.solution : type_of% @OMA.S_mo_377606.main := by
  intro n l hbase hirr
  have key : ∀ a b : Fin l.length, a.val < b.val → l.get a ≠ l.get b := by
    intro a b hlt heq
    obtain ⟨g, hg, hgb⟩ := hirr b
    apply hgb
    rw [← heq]
    exact hg _ (get_mem_take l a b hlt)
  have hnd : l.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact key a b h hab
    · exact key b a h hab.symm
  have hle : l.length ≤ n := by
    simpa using hnd.length_le_card
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have hcompl : ∀ a b : Fin n, a ∉ l → b ∉ l → a = b := by
    intro a b ha hb
    by_contra hab
    have hs := hbase (Equiv.swap a b) (fun x hx => Equiv.swap_apply_of_ne_of_ne
      (by rintro rfl; exact ha hx) (by rintro rfl; exact hb hx))
    have h2 := congrArg (fun g : Equiv.Perm (Fin n) => g a) hs
    simp at h2
    exact hab h2.symm
  have hc1 : l.toFinsetᶜ.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_compl, List.mem_toFinset] at ha hb
    exact hcompl a b ha hb
  rw [Finset.card_compl, Fintype.card_fin, hcard] at hc1
  -- upper bound: the list cannot have length n
  by_contra hne
  have hfull : l.length = n := by omega
  have hn : 0 < n := by omega
  have hall : ∀ y : Fin n, y ∈ l := by
    intro y
    have : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard, hfull, Fintype.card_fin]
    have hy : y ∈ l.toFinset := by rw [this]; exact Finset.mem_univ y
    simpa using hy
  let last : Fin l.length := ⟨n - 1, by omega⟩
  obtain ⟨g, hg, hgx⟩ := hirr last
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hall (g (l.get last)))
  by_cases hjl : j.val < last.val
  · have hfix : g (l.get j) = l.get j := hg _ (get_mem_take l j last hjl)
    rw [hj] at hfix
    exact hgx (g.injective hfix)
  · have hjeq : j = last := by
      apply Fin.ext
      have := j.isLt
      simp only [last] at hjl ⊢
      omega
    rw [hjeq] at hj
    exact hgx hj.symm

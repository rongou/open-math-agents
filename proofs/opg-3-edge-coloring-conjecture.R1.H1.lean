import OMAReductions.R_opg_3_edge_coloring_conjecture_R1

/-!
The original digon reduction proof is due to @nnkostov (#26340).
Label every incidence at a vertex by its signed flow, positive for an outgoing arc.
The three labels sum to zero, so the absolute value of the sum of either two equals
the absolute value of the third. This handles every orientation of the third edge.
-/

open Finset OMA.S_opg_3_edge_coloring_conjecture

private lemma pair_bound {I : Type} [DecidableEq I] (A : Finset I) (w : I → ℤ)
    (hA : A.card = 3) (hz : ∑ i ∈ A, w i = 0) (hw : ∀ i, 0 < |w i| ∧ |w i| < 4)
    {p q : I} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    0 < |w p + w q| ∧ |w p + w q| < 4 := by
  have hq' : q ∈ A.erase p := mem_erase.mpr ⟨hne.symm, hq⟩
  obtain ⟨r, hr⟩ := card_eq_one.mp (by simp [card_erase_of_mem hq', card_erase_of_mem hp, hA] :
    #((A.erase p).erase q) = 1)
  rw [← add_sum_erase _ w hp, ← add_sum_erase _ w hq', hr, sum_singleton] at hz
  convert hw r using 2 <;> rw [← abs_neg (w r)] <;> congr 1 <;> omega

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R1.H1 := by
  classical
  intro V E _ _ _ src tgt deg ⟨a, b, hab, loop, ends⟩ ⟨f, bound, cons⟩
  let S := univ.filter (fun e => src e = src a)
  let T := univ.filter (fun e => tgt e = src a)
  let w : E ⊕ E → ℤ := Sum.elim f (fun e => -f e)
  have hc : (S.disjSum T).card = 3 := by rw [card_disjSum]; exact deg _
  have hz : ∑ i ∈ S.disjSum T, w i = 0 := by
    simp only [sum_disjSum, w, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, S, T]
    rw [cons (src a), add_neg_cancel]
  have hw (i) : 0 < |w i| ∧ |w i| < 4 := by cases i <;> simpa [w] using bound _
  have ha : Sum.inl a ∈ S.disjSum T := by simp [S]
  let z := if src b = src a then f a else -f a
  let addFlow (e : E) := (if e = a then -f a else 0) + (if e = b then z else 0)
  refine ⟨a, fun e => f e + addFlow e, by simp [addFlow, hab], ?_, ?_⟩
  · intro e he
    by_cases eb : e = b
    · subst e
      rcases ends with ⟨hs, _⟩ | ⟨hs, ht⟩
      · simpa [addFlow, z, he, hs, w, add_comm] using
          pair_bound _ w hc hz hw ha (by simp [S, hs] : Sum.inl b ∈ S.disjSum T)
            (by simpa using hab)
      · simpa [addFlow, z, he, hs, loop.symm, w, ← sub_eq_add_neg, abs_sub_comm] using
          pair_bound _ w hc hz hw ha (by simp [T, ht] : Sum.inr b ∈ S.disjSum T) (by simp)
    · simpa [addFlow, he, eb] using bound e
  · intro v
    simp only [addFlow, sum_add_distrib, sum_ite_eq', cons v, mem_filter,
      mem_univ, true_and]
    rcases ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [z, hs, ht, loop.symm] <;> split_ifs <;> omega


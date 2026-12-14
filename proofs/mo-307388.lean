import OMAStatements.S_mo_307388

open OMA.S_mo_307388
open scoped BigOperators Classical

private theorem mask_aux {N : ℕ} [NeZero N] (l : List (Event N)) (a : Array ℝ)
    (ha : a.size = N) (n : ZMod N) :
    (l.foldl (fun mask event => match event with
      | .inl j => mask.setIfInBounds j.val 1
      | .inr _ => mask) a)[n.val]! =
      if Sum.inl n ∈ l then 1 else a[n.val]! := by
  classical
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    cases e with
    | inl j =>
      rw [List.foldl_cons, ih _ (by simpa)]
      have hn : n.val < a.size := ha.symm ▸ n.val_lt
      have hn' : n.val < (a.setIfInBounds j.val 1).size := by simpa
      rw [getElem!_pos (a.setIfInBounds j.val 1) n.val hn', Array.getElem_setIfInBounds hn, getElem!_pos a n.val hn]
      by_cases h : Sum.inl n ∈ l <;> by_cases h' : j = n <;>
        simp [h, h', Ne.symm, (ZMod.val_injective N).eq_iff, eq_comm]
    | inr i => simpa using ih a ha

private theorem mask_eq {N : ℕ} [NeZero N] (a : Array (Event N)) (r : ℕ) (n : ZMod N) :
    (maskPrefix a r)[n.val]! = if Sum.inl n ∈ a.toList.take r then 1 else 0 := by
  classical
  unfold maskPrefix
  rw [← Array.foldl_toList]
  erw [mask_aux (a.extract 0 r).toList (Array.replicate N 0) (by simp) n]
  simp [getElem!_pos, n.val_lt]

private theorem scan_eq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (m : ZMod N)
    (l : List (Event N)) (hl : l.Nodup) (x : ℝ) :
    l.foldl (fun total e => match e with
      | .inl n => total + f (n + m)
      | .inr _ => total) x =
      x + ∑ n : ZMod N, if Sum.inl n ∈ l then f (n + m) else 0 := by
  classical
  induction l generalizing x with
  | nil => simp
  | cons e l ih =>
    have hn := List.nodup_cons.mp hl
    cases e with
    | inr i => simpa using ih hn.2 x
    | inl j =>
      rw [List.foldl_cons, ih hn.2]
      have he : (∑ n : ZMod N, if Sum.inl n ∈ Sum.inl j :: l then f (n + m) else 0) =
          (∑ n : ZMod N, ((if n = j then f (n + m) else 0) +
            (if Sum.inl n ∈ l then f (n + m) else 0))) := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : n = j
        · subst n; simp [hn.1]
        · simp [h]
      rw [he, Finset.sum_add_distrib]
      simp [add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_307388.main := by
  classical
  intro N inst f ρ δ m
  dsimp only
  let a := eventOrder ρ δ
  let w := blockWidth N
  let L := logBudget N
  let t := prefixTables f a
  have hp : a.toList.Perm (Finset.univ.toList : List (Event N)) :=
    List.mergeSort_perm _ _
  have ha : a.size = 2 * N := by
    simpa [Fintype.card_sum, two_mul] using hp.length_eq
  have hd : a.toList.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
  have hm (e : Event N) : e ∈ a.toList := hp.mem_iff.mpr (by simp)
  have hs : a.toList.Pairwise (fun e e' => eventKey ρ δ e' ≤ eventKey ρ δ e) := by
    have h := List.pairwise_mergeSort
      (le := fun e e' => decide (eventKey ρ δ e' ≤ eventKey ρ δ e))
      (by intro x y z; simp; exact fun h₁ h₂ => le_trans h₂ h₁)
      (by intro x y; simp; exact le_total _ _)
      (Finset.univ.toList : List (Event N))
    simpa [a, eventOrder] using h
  have hw : 0 < w := by simp [w, blockWidth]
  have hww : 2*N < w*w := Nat.lt_succ_sqrt (2*N)
  have hL : 1 ≤ L := by simp [L, logBudget]
  have ht : t.size = w := by simp [t, prefixTables, w]
  have hb (k : Fin a.size) : k.val / w < w := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    omega
  have hr (k : Fin a.size) : (residualEvents a k.val).size < w := by
    have h := Nat.mod_lt k.val hw
    have h' := Nat.mod_add_div k.val w
    simp [residualEvents, ← show w = blockWidth N from rfl, Nat.min_eq_left k.isLt.le]
    rw [Nat.mul_comm (k.val / w) w]
    omega
  have hmem (k : Fin a.size) (i : Fin N) (hk : a[k] = Sum.inr i) (n : ZMod N) :
      Sum.inl n ∈ a.toList.take k.val ↔ (δ i).val ≤ (ρ n).val := by
    rw [List.mem_take_iff_getElem]
    have hk' : a.toList[k.val]'(by simpa using k.isLt) = Sum.inr i := by simpa using hk
    constructor
    · rintro ⟨j,hj,he⟩
      have h := List.pairwise_iff_getElem.mp hs j k.val (by omega) (by simpa using k.isLt) (by omega)
      rw [he, hk'] at h
      exact (Prod.Lex.toLex_le_toLex'.mp h).1
    · intro h
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hm (Sum.inl n))
      have hjk : j < k.val := by
        by_contra! h'
        rcases eq_or_lt_of_le h' with hh | hh
        · subst j; rw [hk'] at he; simp at he
        · have hh' := List.pairwise_iff_getElem.mp hs k.val j (by simpa using k.isLt) hj hh
          rw [hk', he] at hh'
          have hbad := Prod.Lex.toLex_le_toLex.mp hh'
          rcases hbad with hbad | ⟨_, hbad⟩
          · exact (not_lt_of_ge h) hbad
          · omega
      exact ⟨j, by omega, he⟩
  have hv : (runQueries f ρ δ m).value = Array.ofFn (fun k : Fin a.size => (queryOp f a t m k).value) := rfl
  have hq (k : Fin a.size) (i : Fin N) (hk : a[k] = Sum.inr i) :
      (queryOp f a t m k).value = some (i, levelSum f ρ (δ i) (m i)) := by
    unfold queryOp
    rw [hk]
    simp only
    have b : k.val / w * w ≤ k.val := Nat.div_mul_le_self _ _
    have hh : (k.val / w) < t.size := ht ▸ hb k
    rw [getElem!_pos t (k.val / w) hh]
    simp only [t, prefixTables, Array.getElem_ofFn]
    rw [getElem!_pos (cyclicTable f (maskPrefix a (k.val / w * w))) (m i).val (by simpa [cyclicTable] using (m i).val_lt)]
    simp only [cyclicTable, Array.getElem_ofFn, ZMod.natCast_zmod_val]
    simp_rw [mask_eq, ite_mul, one_mul, zero_mul]
    rw [← Array.foldl_toList]
    have hsplit : a.toList.take (k.val / w * w) ++ (residualEvents a k.val).toList = a.toList.take k.val := by
      change a.toList.take (k.val / w * w) ++ (a.extract (k.val / w * w) k.val).toList = _
      rw [Array.toList_extract, List.extract_eq_drop_take']
      have he : (a.toList.take k.val).take (k.val / w * w) = a.toList.take (k.val / w * w) := by
        simp [List.take_take, Nat.min_eq_left b, Nat.min_eq_right b]
      rw [← he, List.take_append_drop]
    have hn := hd.sublist (List.take_sublist k.val a.toList)
    rw [← hsplit, List.nodup_append] at hn
    erw [scan_eq f (m i) _ hn.2.1 0]
    simp only [zero_add, ← Finset.sum_add_distrib, levelSum]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    apply Finset.sum_congr rfl
    intro n _
    have he := hmem k i hk n
    rw [← hsplit, List.mem_append] at he
    by_cases h₁ : Sum.inl n ∈ a.toList.take (k.val / w * w) <;>
      by_cases h₂ : Sum.inl n ∈ (residualEvents a k.val).toList
    · exact (hn.2.2 _ h₁ _ h₂ rfl).elim
    all_goals simp_all
  have hc : (runQueries f ρ δ m).cost ≤ 200 * w * (N+1) * L := by
    have htab : (∑ b : Fin w, (N+1 + 6*(a.extract 0 (b.val*w)).size +
        100*(N+1)*L)) ≤ w * (114*(N+1)*L) := by
      calc
        _ ≤ ∑ _b : Fin w, 114*(N+1)*L := by
          apply Finset.sum_le_sum
          intro b _
          have h := Array.size_extract_le' (as := a) (i := 0) (j := b.val*w)
          have h' : (a.extract 0 (b.val*w)).size ≤ 2*N := by omega
          nlinarith [Nat.mul_le_mul_left (N+1) hL]
        _ = _ := by simp
    have hquery : (∑ k : Fin a.size, (queryOp f a t m k).cost) ≤ a.size * (12+8*w) := by
      calc
        _ ≤ ∑ _k : Fin a.size, (12+8*w) := by
          apply Finset.sum_le_sum
          intro k _
          unfold queryOp
          split <;> simp <;> have := hr k <;> omega
        _ = _ := by simp
    change 8*(2*N+1)*L + (w + (∑ b : Fin w, (N+1 + 6*(a.extract 0 (b.val*w)).size + 100*(N+1)*L)) +
      (a.size + ∑ k : Fin a.size, (queryOp f a t m k).cost)) ≤ _
    nlinarith [Nat.mul_le_mul_left w hL, Nat.mul_le_mul_left N hL,
      Nat.mul_le_mul_left (w*N) hL, Nat.mul_le_mul_left L (show 1 ≤ w by omega)]
  refine ⟨ha, ht, fun k => ⟨ht ▸ hb k, hr k⟩, hc, ?_, ?_, ?_⟩
  · rw [hv, Array.size_ofFn]
  · intro i
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hm (Sum.inr i))
    let k : Fin a.size := ⟨j, by simpa using hj⟩
    refine ⟨⟨j, by simpa [hv] using (show j < a.size from k.isLt)⟩, ?_⟩
    simpa [hv] using hq k i (by simpa using he)
  · intro k i y hy
    let j : Fin a.size := ⟨k.val, by simpa [hv] using k.isLt⟩
    have he : (queryOp f a t m j).value = some (i,y) := by simpa [hv] using hy
    cases hh : a[j] with
    | inl n => simp [queryOp, hh] at he
    | inr i' =>
      rw [hq j i' hh] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, hval⟩
      exact hval.symm

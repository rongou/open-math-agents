import OMAReductions.R_oeis_a288424_R1_H2_R1

/- The prefix argument follows @ssseeesss83. Use the integer sum inequality
on the column image, once by itself and once enlarged by a missing value.
The row indexing also follows @vadimloginov's proof of the parent H1. -/

open Finset OMA.S_oeis_a288424

private abbrev start (n : ℕ) := n * (n+1) / 2

private lemma step (n : ℕ) : start (n+1) = start n + n + 1 := by
  unfold start
  rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
  omega

private lemma position (n : ℕ) : ∀ j ≤ n, pos (start n+j) = (n,j) := by
  induction n with
  | zero =>
    intro j h
    obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    intro j
    induction j with
    | zero =>
      intro _
      rw [add_zero,step,pos,ih n le_rfl]
      simp [nextPos]
    | succ j hj =>
      intro h
      rw [← add_assoc,pos,hj (by omega)]
      simp [nextPos,show j < n+1 by omega]

private lemma distinct {i j : ℕ} (h : i < j) : lead i ≠ lead j := by
  have mono : StrictMono start := strictMono_nat_of_lt_succ fun k => by rw [step]; omega
  let L := st (start j)
  let p := pos (start j)
  have seen (t : ℕ) (ht : start i < t) :
      ((pos (start i)).1,(pos (start i)).2,val (start i)) ∈ st t := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [st]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt)
  obtain ⟨m,hm⟩ := (L.toFinset.image fun e => e.2.2).exists_notMem
  have avail : {v : ℕ | ∀ e ∈ L, onLine (e.1,e.2.1) p → e.2.2 ≠ v}.Nonempty :=
    ⟨m,fun e he _ eq => hm (mem_image.mpr ⟨e,List.mem_toFinset.mpr he,eq⟩)⟩
  apply Nat.sInf_mem avail _ (seen _ (mono h))
  apply Or.inr
  apply Or.inl
  exact (congrArg Prod.snd (position i 0 (by omega))).trans
    (congrArg Prod.snd (position j 0 (by omega))).symm

theorem OMA.solution : OMA.R_oeis_a288424_R1_H2_R1.H1 := by
  intro n
  let f (i : ℕ) := (lead i : ℤ)
  have inj : Function.Injective f := by
    intro i j e
    have eq : lead i = lead j := Int.ofNat.inj e
    exact le_antisymm (le_of_not_gt fun h => distinct h eq.symm)
      (le_of_not_gt fun h => distinct h eq)
  have nn (N : ℕ) : ∀ x ∈ (range N).image f, 0 ≤ x := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Int.natCast_nonneg _
  unfold a b
  constructor
  · have h := sum_range_le_sum (nn n)
    rw [card_image_of_injective _ inj,card_range,sum_image inj.injOn] at h
    simp only [zero_add,f] at h
    rw [sum_range_succ,sum_sub_distrib]
    omega
  · intro m hm
    have absent : (m:ℤ) ∉ (range (n+1)).image f := by
      intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact hm i (Nat.le_of_lt_succ (mem_range.mp hi)) (Int.ofNat.inj eq)
    have h := sum_range_le_sum (c:=0) (s:=insert (m:ℤ) ((range (n+1)).image f))
      (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hmem
        · exact Int.natCast_nonneg _
        · exact nn _ _ hmem)
    rw [card_insert_of_notMem absent, sum_insert absent, card_image_of_injective _ inj,
      card_range, sum_image inj.injOn, sum_range_succ] at h
    simp only [zero_add,f,Nat.cast_add,Nat.cast_one] at h
    rw [sum_sub_distrib]
    omega

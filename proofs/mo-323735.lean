import OMAStatements.S_mo_323735

open OMA.S_mo_323735

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  classical
  intro m n k d p h select pick cap hc hj hu hcap
  have stage : ∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i := by
    intro f
    constructor
    · rintro ⟨hi, ht, ha⟩ i
      exact ⟨ht i, fun j hj' eq => (ne_of_lt hj') (hi eq),
        fun j _ key => ⟨ha j i key, ha i j key⟩⟩
    · intro hs
      refine ⟨?_, fun i => (hs i).1, ?_⟩
      · intro i j heq
        rcases lt_trichotomy i j with hij | hij | hij
        · exact False.elim ((hs j).2.1 i hij heq)
        · exact hij
        · exact False.elim ((hs i).2.1 j hij heq.symm)
      · intro i j key
        rcases le_total i j with hij | hij
        · exact ((hs j).2.2 i hij key).1
        · exact ((hs i).2.2 j hij key).2
  have hmember : ∀ f, f ∈ embeddings p h → ∀ i, f i ∈ pool p h f i (select f i) := by
    intro f hf i
    have he : Embeds p h f := by
      simpa [embeddings] using hf
    have hj' := hj f i
    simp only [pool, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he.2.1 i, ?_⟩
    cases hs : select f i with
    | tagOnly => trivial
    | loopAt key =>
      rw [hs] at hj'
      exact lt_of_lt_of_le hj' (he.2.2 i i key)
    | fromEarlier j key =>
      rw [hs] at hj'
      exact lt_of_lt_of_le hj'.2 (he.2.2 j i key)
    | toEarlier j key =>
      rw [hs] at hj'
      exact lt_of_lt_of_le hj'.2 (he.2.2 i j key)
  have hcount : ∀ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m := by
    intro f hf
    rw [traces, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ _i : Fin m, d := by
        apply Finset.prod_congr rfl
        intro i _
        exact hu f i (f i) (hmember f hf i)
      _ = d^m := by simp
  have hsum : (∑ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
        (embeddings p h).card * d^m := Finset.sum_const_nat hcount
  have hd : ((embeddings p h : Finset (Fin m → Fin n)) : Set (Fin m → Fin n)).PairwiseDisjoint (traces pick) := by
    intro f _ g _ hfg
    change Disjoint (traces pick f) (traces pick g)
    rw [Finset.disjoint_left]
    intro z hz hz'
    have ht : ∀ i, pick f i (z i) = some (f i) := by
      intro i
      have hi := Fintype.mem_piFinset.mp hz i
      exact (Finset.mem_filter.mp hi).2
    have ht' : ∀ i, pick g i (z i) = some (g i) := by
      intro i
      have hi := Fintype.mem_piFinset.mp hz' i
      exact (Finset.mem_filter.mp hi).2
    apply hfg
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have heq := hc f g i ih (z i)
      rw [ht, ht'] at heq
      exact Option.some.inj heq
  refine ⟨stage, hcount, hsum, ?_⟩
  rw [← hsum, Finset.card_biUnion hd, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hcap f i)

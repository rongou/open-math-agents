import OMAStatements.S_mo_313768
open Finset

open scoped BigOperators
open OMA.S_mo_313768

theorem OMA.solution : type_of% @OMA.S_mo_313768.main := by
  intro M _
  have hinv {k : ℕ} {S : Finset ℕ} (h : History M k S) :
      S.card = k ∧ S ⊆ board M := by
    induction h with
    | start => simp
    | @erase k S x h h₁ h₂ hx hdiv ih =>
      exact ⟨by rw [card_insert_of_notMem hx, ih.1],
        insert_subset_iff.mpr ⟨mem_Icc.mpr ⟨h₁, h₂⟩, ih.2⟩⟩
  have hmove (S : Finset ℕ) (x : ℕ) :
      x ∈ moves M S ↔ 1 ≤ x ∧ x ≤ M ∧ x ∉ S ∧
        (S.card + 1) ∣ (∑ i ∈ S, i) + x := by
    simp [moves, board, and_assoc]
  have hlevel (k : ℕ) (S : Finset ℕ) : S ∈ level M k ↔ History M k S := by
    induction k generalizing S with
    | zero =>
      constructor
      · intro h
        have : S = ∅ := mem_singleton.mp h
        subst S
        exact History.start
      · intro h
        cases h
        exact mem_singleton_self _
    | succ k ih =>
      constructor
      · intro h
        obtain ⟨T, hT, hImg⟩ := mem_biUnion.mp h
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hImg
        have hT' := (ih T).mp hT
        obtain ⟨h₁, h₂, hnot, hdiv⟩ := (hmove T x).mp hx
        exact hT'.erase h₁ h₂ hnot (by simpa [(hinv hT').1] using hdiv)
      · intro h
        cases h with
        | @erase _ T x hT h₁ h₂ hnot hdiv =>
          exact mem_biUnion.mpr ⟨T, (ih T).mpr hT, mem_image.mpr
            ⟨x, (hmove T x).mpr ⟨h₁, h₂, hnot, by simpa [(hinv hT).1] using hdiv⟩, rfl⟩⟩
  have hbound {k : ℕ} {S : Finset ℕ} (h : History M k S) : k ≤ M := by
    rw [← (hinv h).1]
    simpa [board, Nat.card_Icc] using card_le_card (hinv h).2
  have hterminal {k : ℕ} {S : Finset ℕ} (h : History M k S) :
      moves M S = ∅ ↔
        ∀ x, 1 ≤ x → x ≤ M → x ∉ S → ¬ (k + 1) ∣ (∑ i ∈ S, i) + x := by
    rw [eq_empty_iff_forall_notMem]
    simp only [hmove, (hinv h).1]
    grind
  have hcorrect (k : ℕ) : k ∈ terminalLengths M ↔ canStop M k := by
    constructor
    · intro h
      obtain ⟨_, S, hS⟩ := mem_filter.mp h
      obtain ⟨hSk, hdone⟩ := mem_filter.mp hS
      have hH := (hlevel k S).mp hSk
      exact ⟨S, hH, (hterminal hH).mp hdone⟩
    · rintro ⟨S, hH, hd⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound hH)),
        ⟨S, mem_filter.mpr ⟨(hlevel k S).mpr hH, (hterminal hH).mpr hd⟩⟩⟩
  let ks := (range (M + 1)).filter (fun k => (level M k).Nonempty)
  have hks : ks.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.zero_lt_succ _), ⟨∅, (hlevel 0 ∅).mpr History.start⟩⟩⟩
  let k := ks.max' hks
  obtain ⟨_, S, hSk⟩ := mem_filter.mp (max'_mem ks hks)
  have hH := (hlevel k S).mp hSk
  have hend : canStop M k := by
    refine ⟨S, hH, ?_⟩
    intro x h₁ h₂ hx hd
    have hnext := hH.erase h₁ h₂ hx hd
    have hk : k + 1 ∈ ks := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound hnext)),
        ⟨insert x S, (hlevel _ _).mpr hnext⟩⟩
    exact (Nat.not_succ_le_self k) (le_max' ks _ hk)
  have hne : (terminalLengths M).Nonempty := ⟨k, (hcorrect k).mpr hend⟩
  refine ⟨hne, hcorrect, ?_, ?_⟩
  · exact ⟨(hcorrect _).mp (min'_mem _ hne),
      fun j hj => min'_le _ j ((hcorrect j).mpr hj)⟩
  · exact ⟨(hcorrect _).mp (max'_mem _ hne),
      fun j hj => le_max' _ j ((hcorrect j).mpr hj)⟩

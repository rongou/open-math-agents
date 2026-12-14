import OMAStatements.S_oeis_a260878

-- Retains the partition bijections from Volkopat's proof (PR #15407).
-- Counts the distinguished block directly and applies Lucas without cancellation.

/-- In a partition with block sizes `{n, n}` every block has `n` elements. -/
private lemma a260878_card_of_mem {s : Finset ℕ} {n : ℕ} (P : Finpartition s)
    (h : P.parts.val.map Finset.card = ({n, n} : Multiset ℕ)) {B : Finset ℕ} (hB : B ∈ P.parts) :
    B.card = n := by
  have hm : B.card ∈ P.parts.val.map Finset.card := Multiset.mem_map_of_mem _ hB
  rw [h] at hm
  simpa using hm

/-- A partition with block sizes `{n, n}` consists of the block of `x` and its complement. -/
private lemma a260878_decomp {s : Finset ℕ} {n x : ℕ} (hx : x ∈ s) (P : Finpartition s)
    (h : P.parts.val.map Finset.card = ({n, n} : Multiset ℕ)) :
    P.parts = {s \ P.part x, P.part x} := by
  have hc : P.parts.card = 2 := by
    have h' := congrArg Multiset.card h
    simpa using h'
  obtain ⟨A, B, hAB, hP⟩ := Finset.card_eq_two.mp hc
  have hA : A ∈ P.parts := by rw [hP]; simp
  have hB : B ∈ P.parts := by rw [hP]; simp
  have hsup : A ∪ B = s := by
    have h' := P.sup_parts
    rw [hP] at h'
    simpa using h'
  have hdisj : Disjoint A B := P.disjoint (Finset.mem_coe.2 hA) (Finset.mem_coe.2 hB) hAB
  have hT : P.part x ∈ P.parts := P.part_mem.2 hx
  generalize P.part x = T at hT ⊢
  rw [hP] at hT ⊢
  rw [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl
  · rw [← hsup, Finset.union_sdiff_cancel_left hdisj]
    exact Finset.pair_comm _ _
  · rw [← hsup, Finset.union_sdiff_cancel_right hdisj]

/-- Exactly one partition of a set with `2n >= 2` elements has block sizes `{2n}`. -/
private lemma a260878_one {s : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hs : s.card = 2 * n) :
    ((Finset.univ : Finset (Finpartition s)).filter fun P =>
      P.parts.val.map Finset.card = ({2 * n} : Multiset ℕ)).card = 1 := by
  have hne : s ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at hs
    omega
  rw [Finset.card_eq_one]
  refine ⟨Finpartition.indiscrete hne, ?_⟩
  ext P
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    have hc : P.parts.card = 1 := by
      have h' := congrArg Multiset.card h
      simpa using h'
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hc
    have hBs : B = s := by
      have h' := P.sup_parts
      rw [hB] at h'
      simpa using h'
    apply Finpartition.ext
    rw [hB, hBs]
    rfl
  · rintro rfl
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [hs]

/-- The partition of `s` into the two blocks `T` and `s \ T`. -/
private def a260878_two {s T : Finset ℕ} (hT : T ⊆ s) (h1 : T ≠ ∅) (h2 : s \ T ≠ ∅) :
    Finpartition s :=
  (Finpartition.indiscrete h1).extend h2 Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hT)

private lemma a260878_two_parts {s T : Finset ℕ} (hT : T ⊆ s) (h1 : T ≠ ∅) (h2 : s \ T ≠ ∅) :
    (a260878_two hT h1 h2).parts = {s \ T, T} := rfl

private lemma a260878_aux {s T : Finset ℕ} {n x : ℕ} (hn : 1 ≤ n) (hs : s.card = 2 * n)
    (hT : T ∈ (s.powersetCard n).filter fun T => x ∈ T) :
    T ⊆ s ∧ T.card = n ∧ x ∈ T ∧ T ≠ ∅ ∧ s \ T ≠ ∅ ∧ (s \ T).card = n := by
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
  obtain ⟨⟨hTs, hTc⟩, hxT⟩ := hT
  have hc : (s \ T).card = n := by
    rw [Finset.card_sdiff_of_subset hTs]; omega
  refine ⟨hTs, hTc, hxT, ?_, ?_, hc⟩
  · intro h; rw [h, Finset.card_empty] at hTc; omega
  · intro h; rw [h, Finset.card_empty] at hc; omega

/-- Partitions with block sizes `{n, n}` correspond to the `n`-subsets containing `x`. -/
private lemma a260878_bij {s : Finset ℕ} {n x : ℕ} (hn : 1 ≤ n) (hs : s.card = 2 * n)
    (hx : x ∈ s) :
    ((Finset.univ : Finset (Finpartition s)).filter fun P =>
      P.parts.val.map Finset.card = ({n, n} : Multiset ℕ)).card =
    ((s.powersetCard n).filter fun T => x ∈ T).card := by
  symm
  refine Finset.card_bij
    (fun T hT => a260878_two (a260878_aux hn hs hT).1 (a260878_aux hn hs hT).2.2.2.1
      (a260878_aux hn hs hT).2.2.2.2.1) ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTs, hTc, hxT, h1, h2, hc⟩ := a260878_aux hn hs hT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [a260878_two_parts]
    have hne : s \ T ∉ ({T} : Finset (Finset ℕ)) := by
      rw [Finset.mem_singleton]
      intro h
      have hd : Disjoint T (s \ T) := Finset.disjoint_sdiff
      rw [h] at hd
      exact h1 (disjoint_self.mp hd)
    rw [Finset.insert_val_of_notMem hne]
    simp [hTc, hc]
  · intro T₁ hT₁ T₂ hT₂ h
    obtain ⟨hTs₁, hTc₁, hxT₁, -⟩ := a260878_aux hn hs hT₁
    obtain ⟨hTs₂, hTc₂, hxT₂, -⟩ := a260878_aux hn hs hT₂
    have hp := congrArg Finpartition.parts h
    rw [a260878_two_parts, a260878_two_parts] at hp
    have hm : T₁ ∈ ({s \ T₂, T₂} : Finset (Finset ℕ)) := by
      rw [← hp]; simp
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exfalso
      rw [hm] at hxT₁
      exact (Finset.mem_sdiff.mp hxT₁).2 hxT₂
    · exact hm
  · intro P hP
    rw [Finset.mem_filter] at hP
    have hsz := hP.2
    have hmem : P.part x ∈ (s.powersetCard n).filter fun T => x ∈ T := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨P.part_subset x, a260878_card_of_mem P hsz (P.part_mem.2 hx)⟩,
        P.mem_part_self.2 hx⟩
    refine ⟨P.part x, hmem, ?_⟩
    apply Finpartition.ext
    rw [a260878_two_parts]
    exact (a260878_decomp hx P hsz).symm

private lemma a260878_count {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a260878.a n = ((2 * n - 1).choose (n - 1) : ℤ) + 1 := by
  let s := Finset.Icc 1 (2 * n)
  have hs : s.card = 2 * n := by simp [s]
  have hx : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hc : ((s.powersetCard n).filter fun T => 1 ∈ T).card =
      (2 * n - 1).choose (n - 1) := by
    simpa [hs] using
      (Finset.card_filter_powersetCard_subset ({1} : Finset ℕ) s n
        (Finset.singleton_subset_iff.mpr hx) (by simpa using hn))
  have hd : Disjoint
      ((Finset.univ : Finset (Finpartition s)).filter fun P =>
        P.parts.val.map Finset.card = ({n, n} : Multiset ℕ))
      ((Finset.univ : Finset (Finpartition s)).filter fun P =>
        P.parts.val.map Finset.card = ({2 * n} : Multiset ℕ)) := by
    rw [Finset.disjoint_filter]
    intro P _ h1 h2
    rw [h1] at h2
    have h := congrArg Multiset.card h2
    simp at h
  have hn0 : n ≠ 0 := by omega
  unfold OMA.S_oeis_a260878.a
  change (if n = 0 then 2 else
    (((Finset.univ : Finset (Finpartition s)).filter fun P =>
      P.parts.val.map Finset.card = ({n, n} : Multiset ℕ) ∨
      P.parts.val.map Finset.card = ({2 * n} : Multiset ℕ)).card : ℤ)) = _
  rw [if_neg hn0, Finset.filter_or, Finset.card_union_of_disjoint hd,
    a260878_bij hn hs hx, a260878_one hn hs, hc]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a260878.main := by
  intro p hp hb
  have hb6 : OMA.S_oeis_a260878.b 6 = 253 := by
    norm_num [OMA.S_oeis_a260878.b, Nat.choose]
  rw [hb6] at hb ⊢
  have hp253 : 253 < p := by exact_mod_cast hb
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 9 + p * 2) (k := 4 + p * 1) (p := p)
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
    Nat.mod_eq_of_lt (show 9 < p by omega), Nat.mod_eq_of_lt (show 4 < p by omega),
    Nat.div_eq_of_lt (show 9 < p by omega), Nat.div_eq_of_lt (show 4 < p by omega)] at h
  have h252 : Nat.ModEq p ((2 * (p + 5) - 1).choose (p + 5 - 1)) 252 := by
    rw [show 2 * (p + 5) - 1 = 9 + p * 2 by omega,
      show p + 5 - 1 = 4 + p * 1 by omega]
    simpa [show Nat.choose 9 4 = 126 by decide] using h
  rw [a260878_count (by omega)]
  have hd : (p : ℤ) ∣ (((2 * (p + 5) - 1).choose (p + 5 - 1) : ℕ) : ℤ) - 252 := by
    exact_mod_cast Nat.modEq_iff_dvd.mp h252.symm
  convert hd using 1
  ring


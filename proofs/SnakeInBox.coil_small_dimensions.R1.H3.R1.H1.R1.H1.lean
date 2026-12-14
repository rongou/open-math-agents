import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-!
# Proof of `SnakeInBox.coil_small_dimensions.R1.H3.R1.H1.R1.H1`

Every 45-vertex induced path in the projected 7-cube starting with directions `0, 1, 2, 4`
must contain a window of 5 consecutive distinct directions.

We normalize any counterexample using bit-swaps among the three unused high coordinates
`{3, 4, 5}` (directions `8, 16, 32`) so that `8` appears before `16` and `16` appears
before `32`. A bitmask DFS with 64-bit `Nat` masks over the remaining 40 steps then
exhausts all 127,664 symmetry-reduced states; we split the search at depth 9 into 57
fringe states and verify each branch in the Lean kernel with `decide +kernel`.
-/

namespace CoilH1Proof

private def C : List ℕ := [0, 1, 2, 4, 8, 16, 32]

private def ValidPath (p : ℕ → BitVec 6) : Prop :=
  p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 3 ∧ p 4 = 7 ∧
  (∀ i < 44, (p i ^^^ p (i + 1)).toNat ∈ C) ∧
  (∀ i j, i < j → j ≤ 44 → i % 2 = j % 2 → p i ≠ p j) ∧
  (∀ i j, i + 1 < j → j ≤ 44 → i % 2 ≠ j % 2 → (p i ^^^ p j).toNat ∉ C) ∧
  (∀ i ≤ 39, ¬ [p i ^^^ p (i + 1), p (i + 1) ^^^ p (i + 2), p (i + 2) ^^^ p (i + 3),
      p (i + 3) ^^^ p (i + 4), p (i + 4) ^^^ p (i + 5)].Nodup)

private def swapBit (a b : ℕ) (x : BitVec 6) : BitVec 6 :=
  if x.toNat.testBit a == x.toNat.testBit b then x
  else x ^^^ BitVec.ofNat 6 ((1 <<< a) ||| (1 <<< b))

private structure GoodSwap where
  f : BitVec 6 → BitVec 6
  invol : ∀ x, f (f x) = x
  xor_hom : ∀ x y, f (x ^^^ y) = f x ^^^ f y
  pres_C : ∀ x, (f x).toNat ∈ C ↔ x.toNat ∈ C
  fix0 : f 0 = 0
  fix1 : f 1 = 1
  fix3 : f 3 = 3
  fix7 : f 7 = 7

private lemma GoodSwap.inj (s : GoodSwap) : Function.Injective s.f := by
  intro x y h
  have := congrArg s.f h
  rwa [s.invol, s.invol] at this

private def swap34 : GoodSwap where
  f := swapBit 3 4
  invol := by decide +kernel
  xor_hom := by decide +kernel
  pres_C := by decide +kernel
  fix0 := by decide
  fix1 := by decide
  fix3 := by decide
  fix7 := by decide

private def swap35 : GoodSwap where
  f := swapBit 3 5
  invol := by decide +kernel
  xor_hom := by decide +kernel
  pres_C := by decide +kernel
  fix0 := by decide
  fix1 := by decide
  fix3 := by decide
  fix7 := by decide

private def swap45 : GoodSwap where
  f := swapBit 4 5
  invol := by decide +kernel
  xor_hom := by decide +kernel
  pres_C := by decide +kernel
  fix0 := by decide
  fix1 := by decide
  fix3 := by decide
  fix7 := by decide

private lemma ValidPath.map (s : GoodSwap) {p : ℕ → BitVec 6} (hp : ValidPath p) :
    ValidPath (fun i => s.f (p i)) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, hstep, hsame, hopp, hno5⟩
  refine ⟨by dsimp only; rw [h0, s.fix0], by dsimp only; rw [h1, s.fix0], by dsimp only; rw [h2, s.fix1],
    by dsimp only; rw [h3, s.fix3], by dsimp only; rw [h4, s.fix7], ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← s.xor_hom, s.pres_C]
    exact hstep i hi
  · intro i j hij hj hpar hEq
    exact hsame i j hij hj hpar (s.inj hEq)
  · intro i j hij hj hpar hmem
    rw [← s.xor_hom, s.pres_C] at hmem
    exact hopp i j hij hj hpar hmem
  · intro i hi hnodup
    apply hno5 i hi
    have hmap : ([p i ^^^ p (i + 1), p (i + 1) ^^^ p (i + 2), p (i + 2) ^^^ p (i + 3),
        p (i + 3) ^^^ p (i + 4), p (i + 4) ^^^ p (i + 5)].map s.f).Nodup := by
      simpa only [List.map_cons, List.map_nil, s.xor_hom] using hnodup
    exact (List.nodup_map_iff s.inj).mp hmap

private lemma swap34_val :
    (∀ x : BitVec 6, x.toNat = 16 → (swap34.f x).toNat = 8) ∧
    (∀ x : BitVec 6, x.toNat = 8 → (swap34.f x).toNat = 16) ∧
    (∀ x : BitVec 6, x.toNat = 32 → (swap34.f x).toNat = 32) := by decide +kernel

private lemma swap35_val :
    (∀ x : BitVec 6, x.toNat = 32 → (swap35.f x).toNat = 8) ∧
    (∀ x : BitVec 6, x.toNat = 8 → (swap35.f x).toNat = 32) ∧
    (∀ x : BitVec 6, x.toNat = 16 → (swap35.f x).toNat = 16) := by decide +kernel

private lemma swap45_val :
    (∀ x : BitVec 6, x.toNat = 8 → (swap45.f x).toNat = 8) ∧
    (∀ x : BitVec 6, x.toNat = 16 → (swap45.f x).toNat = 32) ∧
    (∀ x : BitVec 6, x.toNat = 32 → (swap45.f x).toNat = 16) := by decide +kernel

private lemma normalize_high {p : ℕ → BitVec 6} (hp : ValidPath p) :
    ∃ q : ℕ → BitVec 6, ValidPath q ∧
      (∀ k < 44, (q k ^^^ q (k + 1)).toNat = 16 → ∃ j < k, (q j ^^^ q (j + 1)).toNat = 8) ∧
      (∀ k < 44, (q k ^^^ q (k + 1)).toNat = 32 → ∃ j < k, (q j ^^^ q (j + 1)).toNat = 16) := by
  -- Step 1: ensure first direction in {8, 16, 32} is 8
  have step1 : ∃ p1 : ℕ → BitVec 6, ValidPath p1 ∧
      (∀ k < 44, ((p1 k ^^^ p1 (k + 1)).toNat = 16 ∨ (p1 k ^^^ p1 (k + 1)).toNat = 32) →
        ∃ j < k, (p1 j ^^^ p1 (j + 1)).toNat = 8) := by
    let S1 := (Finset.range 44).filter (fun k =>
      (p k ^^^ p (k + 1)).toNat = 8 ∨ (p k ^^^ p (k + 1)).toNat = 16 ∨ (p k ^^^ p (k + 1)).toNat = 32)
    by_cases hne : S1.Nonempty
    · let k1 := S1.min' hne
      have hk1_mem : k1 ∈ S1 := Finset.min'_mem S1 hne
      have hk1_lt : k1 < 44 := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1
      have hk1_d := (Finset.mem_filter.mp hk1_mem).2
      have hk1_le : ∀ k ∈ S1, k1 ≤ k := fun k hk => Finset.min'_le S1 k hk
      rcases hk1_d with hd8 | hd16 | hd32
      · refine ⟨p, hp, fun k hk hd => ⟨k1, ?_, hd8⟩⟩
        have hkm : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr hd⟩
        have hle := hk1_le k hkm
        have hne_k : k ≠ k1 := by
          rintro rfl
          rcases hd with h | h <;> omega
        omega
      · refine ⟨fun i => swap34.f (p i), hp.map swap34, fun k hk hd => ⟨k1, ?_, ?_⟩⟩
        · have hk_or : (p k ^^^ p (k + 1)).toNat = 8 ∨ (p k ^^^ p (k + 1)).toNat = 32 := by
            rcases hd with h | h
            · rw [← swap34.xor_hom] at h
              have hinv := swap34_val.1 _ h
              rw [swap34.invol] at hinv
              exact Or.inl hinv
            · rw [← swap34.xor_hom] at h
              have hinv := swap34_val.2.2 _ h
              rw [swap34.invol] at hinv
              exact Or.inr hinv
          have hkm : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by tauto⟩
          have hle := hk1_le k hkm
          have hne_k : k ≠ k1 := by
            rintro rfl
            rcases hk_or with h | h <;> omega
          omega
        · rw [← swap34.xor_hom]
          exact swap34_val.1 _ hd16
      · refine ⟨fun i => swap35.f (p i), hp.map swap35, fun k hk hd => ⟨k1, ?_, ?_⟩⟩
        · have hk_or : (p k ^^^ p (k + 1)).toNat = 16 ∨ (p k ^^^ p (k + 1)).toNat = 8 := by
            rcases hd with h | h
            · rw [← swap35.xor_hom] at h
              have hinv := swap35_val.2.2 _ h
              rw [swap35.invol] at hinv
              exact Or.inl hinv
            · rw [← swap35.xor_hom] at h
              have hinv := swap35_val.1 _ h
              rw [swap35.invol] at hinv
              exact Or.inr hinv
          have hkm : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by tauto⟩
          have hle := hk1_le k hkm
          have hne_k : k ≠ k1 := by
            rintro rfl
            rcases hk_or with h | h <;> omega
          omega
        · rw [← swap35.xor_hom]
          exact swap35_val.1 _ hd32
    · refine ⟨p, hp, fun k hk hd => ?_⟩
      exfalso
      exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr hd⟩⟩
  rcases step1 with ⟨p1, hp1, h8⟩
  -- Step 2: ensure first direction in {16, 32} is 16
  let S2 := (Finset.range 44).filter (fun k =>
    (p1 k ^^^ p1 (k + 1)).toNat = 16 ∨ (p1 k ^^^ p1 (k + 1)).toNat = 32)
  by_cases hne : S2.Nonempty
  · let k2 := S2.min' hne
    have hk2_mem : k2 ∈ S2 := Finset.min'_mem S2 hne
    have hk2_d := (Finset.mem_filter.mp hk2_mem).2
    have hk2_le : ∀ k ∈ S2, k2 ≤ k := fun k hk => Finset.min'_le S2 k hk
    rcases hk2_d with hd16 | hd32
    · refine ⟨p1, hp1, fun k hk h16 => h8 k hk (Or.inl h16), fun k hk h32 => ⟨k2, ?_, hd16⟩⟩
      have hkm : k ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr h32⟩
      have hle := hk2_le k hkm
      have hne_k : k ≠ k2 := by rintro rfl; omega
      omega
    · refine ⟨fun i => swap45.f (p1 i), hp1.map swap45, ?_, ?_⟩
      · intro k hk h16
        rw [← swap45.xor_hom] at h16
        have h32 : (p1 k ^^^ p1 (k + 1)).toNat = 32 := by
          have := swap45_val.2.1 _ h16
          rwa [swap45.invol] at this
        obtain ⟨j, hjk, hj8⟩ := h8 k hk (Or.inr h32)
        refine ⟨j, hjk, ?_⟩
        rw [← swap45.xor_hom]
        exact swap45_val.1 _ hj8
      · intro k hk h32
        rw [← swap45.xor_hom] at h32
        have h16 : (p1 k ^^^ p1 (k + 1)).toNat = 16 := by
          have := swap45_val.2.2 _ h32
          rwa [swap45.invol] at this
        have hkm : k ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inl h16⟩
        have hle := hk2_le k hkm
        have hne_k : k ≠ k2 := by rintro rfl; omega
        refine ⟨k2, by omega, ?_⟩
        rw [← swap45.xor_hom]
        exact swap45_val.2.2 _ hd32
  · refine ⟨p1, hp1, fun k hk h16 => ?_, fun k hk h32 => ?_⟩
    · exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inl h16⟩⟩
    · exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr h32⟩⟩

private def star (x : ℕ) : ℕ :=
  (1 <<< x) ||| (1 <<< (x ^^^ 1)) ||| (1 <<< (x ^^^ 2)) |||
  (1 <<< (x ^^^ 4)) ||| (1 <<< (x ^^^ 8)) ||| (1 <<< (x ^^^ 16)) ||| (1 <<< (x ^^^ 32))

private abbrev State := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def dirs : ℕ → List ℕ
  | 0 => [0, 1, 2, 4, 8]
  | 1 => [0, 1, 2, 4, 8, 16]
  | _ => [0, 1, 2, 4, 8, 16, 32]

private def stepList (s : State) : List State :=
  let (cur, banThis, banOther, d1, d2, d3, d4, used) := s
  let four := d1 != d2 && d1 != d3 && d1 != d4 &&
              d2 != d3 && d2 != d4 && d3 != d4
  let cands := if four then [d1, d2, d3, d4] else dirs used
  let banThis' := banOther ||| (1 <<< cur)
  let banOther' := banThis ||| star cur
  cands.filterMap fun dir =>
    let nxt := cur ^^^ dir
    if banThis.testBit nxt then none
    else
      let used' := if used == 0 && dir == 8 then 1
                   else if used == 1 && dir == 16 then 2
                   else used
      some (nxt, banThis', banOther', d2, d3, d4, dir, used')

private def dfs : ℕ → State → Bool
  | 0, _ => true
  | n + 1, s => (stepList s).any (dfs n)

private def fringe : ℕ → State → List State
  | 0, s => [s]
  | n + 1, s => (stepList s).flatMap (fringe n)

private def rootState : State :=
  let banEven := (1 <<< 0) ||| (1 <<< 1) ||| star 0 ||| star 3
  let banOdd  := (1 <<< 0) ||| (1 <<< 3) ||| star 0 ||| star 1
  (7, banOdd, banEven, 0, 1, 2, 4, 0)

private lemma star_sound :
    ∀ x y : BitVec 6, (star x.toNat).testBit y.toNat = true → (x ^^^ y).toNat ∈ C := by
  decide +kernel

private lemma one_shift_sound :
    ∀ x y : BitVec 6, (1 <<< x.toNat).testBit y.toNat = true → x = y := by
  decide +kernel

private lemma xor_toNat_eq :
    ∀ x y : BitVec 6, x.toNat ^^^ (x ^^^ y).toNat = y.toNat := by
  decide +kernel

private lemma root_banOdd_sound :
    ∀ v : BitVec 6, ((1 <<< 0) ||| (1 <<< 3) ||| star 0 ||| star 1).testBit v.toNat = true →
      v = 0 ∨ v = 3 ∨ (0 ^^^ v).toNat ∈ C ∨ ((1 : BitVec 6) ^^^ v).toNat ∈ C := by
  decide +kernel

private lemma root_banEven_sound :
    ∀ v : BitVec 6, ((1 <<< 0) ||| (1 <<< 1) ||| star 0 ||| star 3).testBit v.toNat = true →
      v = 0 ∨ v = 1 ∨ (0 ^^^ v).toNat ∈ C ∨ ((3 : BitVec 6) ^^^ v).toNat ∈ C := by
  decide +kernel

private def ValidState (p : ℕ → BitVec 6) (k : ℕ) (s : State) : Prop :=
  let (cur, banThis, banOther, d1, d2, d3, d4, used) := s
  cur = (p k).toNat ∧
  d1 = (p (k - 4) ^^^ p (k - 3)).toNat ∧
  d2 = (p (k - 3) ^^^ p (k - 2)).toNat ∧
  d3 = (p (k - 2) ^^^ p (k - 1)).toNat ∧
  d4 = (p (k - 1) ^^^ p k).toNat ∧
  (∀ v : BitVec 6, banThis.testBit v.toNat = true →
    ∃ j < k, (j % 2 = (k + 1) % 2 ∧ p j = v) ∨ (j % 2 ≠ (k + 1) % 2 ∧ (p j ^^^ v).toNat ∈ C)) ∧
  (∀ v : BitVec 6, banOther.testBit v.toNat = true →
    ∃ j < k, (j % 2 = k % 2 ∧ p j = v) ∨ (j % 2 ≠ k % 2 ∧ (p j ^^^ v).toNat ∈ C)) ∧
  (used = 0 → ∀ j < k, (p j ^^^ p (j + 1)).toNat ≠ 8) ∧
  (used ≤ 1 → ∀ j < k, (p j ^^^ p (j + 1)).toNat ≠ 16)

private lemma nodup5_of_distinct (a b c d e : BitVec 6)
    (h1 : a.toNat ≠ b.toNat) (h2 : a.toNat ≠ c.toNat) (h3 : a.toNat ≠ d.toNat)
    (h4 : b.toNat ≠ c.toNat) (h5 : b.toNat ≠ d.toNat) (h6 : c.toNat ≠ d.toNat)
    (h7 : e.toNat ≠ a.toNat) (h8 : e.toNat ≠ b.toNat) (h9 : e.toNat ≠ c.toNat)
    (h10 : e.toNat ≠ d.toNat) : [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨fun h => h1 (congrArg BitVec.toNat h), fun h => h2 (congrArg BitVec.toNat h),
    fun h => h3 (congrArg BitVec.toNat h), fun h => h7 (congrArg BitVec.toNat h).symm⟩,
    ⟨fun h => h4 (congrArg BitVec.toNat h), fun h => h5 (congrArg BitVec.toNat h),
    fun h => h8 (congrArg BitVec.toNat h).symm⟩,
    ⟨fun h => h6 (congrArg BitVec.toNat h), fun h => h9 (congrArg BitVec.toNat h).symm⟩,
    fun h => h10 (congrArg BitVec.toNat h).symm⟩

private lemma dfs_complete {p : ℕ → BitVec 6} (hp : ValidPath p)
    (h16 : ∀ k < 44, (p k ^^^ p (k + 1)).toNat = 16 → ∃ j < k, (p j ^^^ p (j + 1)).toNat = 8)
    (h32 : ∀ k < 44, (p k ^^^ p (k + 1)).toNat = 32 → ∃ j < k, (p j ^^^ p (j + 1)).toNat = 16) :
    ∀ rem k s, 4 ≤ k → k + rem = 44 → ValidState p k s → dfs rem s = true := by
  intro rem
  induction rem with
  | zero =>
    intro k s _ _ _
    rfl
  | succ rem ih =>
    intro k s hk hsum hvs
    rcases s with ⟨cur, banThis, banOther, d1, d2, d3, d4, used⟩
    rcases hvs with ⟨hcur, hd1, hd2, hd3, hd4, hbt, hbo, hu0, hu1⟩
    rcases hp with ⟨h0, h1, h2, h3, h4, hstep, hsame, hopp, hno5⟩
    have hk44 : k < 44 := by omega
    let dir := (p k ^^^ p (k + 1)).toNat
    have hdirC : dir ∈ C := hstep k hk44
    have hnot16_if_u0 : used = 0 → dir ≠ 16 := by
      intro hu h16e
      obtain ⟨j, hjk, hj8⟩ := h16 k hk44 h16e
      exact hu0 hu j hjk hj8
    have hnot32_if_u1 : used ≤ 1 → dir ≠ 32 := by
      intro hu h32e
      obtain ⟨j, hjk, hj16⟩ := h32 k hk44 h32e
      exact hu1 hu j hjk hj16
    -- dir is in cands
    let four := d1 != d2 && d1 != d3 && d1 != d4 &&
                d2 != d3 && d2 != d4 && d3 != d4
    have hdir_mem : dir ∈ (if four then [d1, d2, d3, d4] else dirs used) := by
      by_cases hfour : four = true
      · rw [if_pos hfour]
        simp only [four, Bool.and_eq_true, bne_iff_ne] at hfour
        rcases hfour with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
        by_contra hnot
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        rcases hnot with ⟨hn1, hn2, hn3, hn4⟩
        have hnd := nodup5_of_distinct (p (k - 4) ^^^ p (k - 3)) (p (k - 3) ^^^ p (k - 2))
          (p (k - 2) ^^^ p (k - 1)) (p (k - 1) ^^^ p k) (p k ^^^ p (k + 1))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hsub : k - 4 ≤ 39 := by omega
        have heq1 : k - 4 + 1 = k - 3 := by omega
        have heq2 : k - 4 + 2 = k - 2 := by omega
        have heq3 : k - 4 + 3 = k - 1 := by omega
        have heq4 : k - 4 + 4 = k := by omega
        have heq5 : k - 4 + 5 = k + 1 := by omega
        have hno := hno5 (k - 4) hsub
        rw [heq1, heq2, heq3, heq4, heq5] at hno
        exact hno hnd
      · rw [if_neg hfour]
        simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hdirC
        match used, hu0, hu1, hnot16_if_u0, hnot32_if_u1 with
        | 0, _, _, hn16, hn32 =>
          simp only [dirs, List.mem_cons, List.not_mem_nil, or_false]
          have h16' := hn16 rfl
          have h32' := hn32 (by omega)
          rcases hdirC with h | h | h | h | h | h | h <;> omega
        | 1, _, _, _, hn32 =>
          simp only [dirs, List.mem_cons, List.not_mem_nil, or_false]
          have h32' := hn32 (by omega)
          rcases hdirC with h | h | h | h | h | h | h <;> omega
        | n + 2, _, _, _, _ =>
          simp only [dirs, List.mem_cons, List.not_mem_nil, or_false]
          exact hdirC
    -- banThis does not ban nxt
    have hnxt : cur ^^^ dir = (p (k + 1)).toNat := by
      rw [hcur]
      exact xor_toNat_eq (p k) (p (k + 1))
    have hban_false : banThis.testBit (cur ^^^ dir) = false := by
      rw [hnxt]
      cases hb : banThis.testBit (p (k + 1)).toNat
      · rfl
      · exfalso
        obtain ⟨j, hjk, hcase⟩ := hbt (p (k + 1)) hb
        rcases hcase with ⟨hpar, heq⟩ | ⟨hpar, hmem⟩
        · exact hsame j (k + 1) (by omega) (by omega) hpar heq
        · exact hopp j (k + 1) (by omega) (by omega) hpar hmem
    -- construct next state
    let banThis' := banOther ||| (1 <<< cur)
    let banOther' := banThis ||| star cur
    let used' := if used == 0 && dir == 8 then 1
                 else if used == 1 && dir == 16 then 2
                 else used
    let s' : State := (cur ^^^ dir, banThis', banOther', d2, d3, d4, dir, used')
    have hs'_mem : s' ∈ stepList (cur, banThis, banOther, d1, d2, d3, d4, used) := by
      simp only [stepList, List.mem_filterMap]
      refine ⟨dir, hdir_mem, ?_⟩
      simp only [hban_false, Bool.false_eq_true, ↓reduceIte, s', banThis', banOther', used']
    have hvs' : ValidState p (k + 1) s' := by
      refine ⟨hnxt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [show k + 1 - 4 = k - 3 by omega, show k + 1 - 3 = k - 2 by omega] using hd2
      · simpa [show k + 1 - 3 = k - 2 by omega, show k + 1 - 2 = k - 1 by omega] using hd3
      · simpa [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega] using hd4
      · simp [dir]
      · intro v hv
        simp only [banThis', Nat.testBit_or, Bool.or_eq_true] at hv
        rcases hv with hv1 | hv2
        · obtain ⟨j, hjk, hc⟩ := hbo v hv1
          refine ⟨j, by omega, ?_⟩
          simpa [show (k + 1 + 1) % 2 = k % 2 by omega] using hc
        · rw [hcur] at hv2
          have heq := one_shift_sound (p k) v hv2
          exact ⟨k, by omega, Or.inl ⟨by omega, heq⟩⟩
      · intro v hv
        simp only [banOther', Nat.testBit_or, Bool.or_eq_true] at hv
        rcases hv with hv1 | hv2
        · obtain ⟨j, hjk, hc⟩ := hbt v hv1
          exact ⟨j, by omega, hc⟩
        · rw [hcur] at hv2
          exact ⟨k, by omega, Or.inr ⟨by omega, star_sound (p k) v hv2⟩⟩
      · intro hu' j hj
        have hused0 : used = 0 ∧ dir ≠ 8 := by
          dsimp only [used'] at hu'
          by_cases h0' : (used == 0 && dir == 8) = true
          · rw [if_pos h0'] at hu'; omega
          · rw [if_neg h0'] at hu'
            by_cases h1' : (used == 1 && dir == 16) = true
            · rw [if_pos h1'] at hu'; omega
            · rw [if_neg h1'] at hu'
              refine ⟨hu', fun hd => h0' (by simp [hu', hd])⟩
        by_cases hjk : j < k
        · exact hu0 hused0.1 j hjk
        · have hjeq : j = k := by omega
          subst hjeq; exact hused0.2
      · intro hu' j hj
        have hused1 : used ≤ 1 ∧ (used = 1 → dir ≠ 16) := by
          dsimp only [used'] at hu'
          by_cases h0' : (used == 0 && dir == 8) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at h0'
            exact ⟨by omega, fun h => by omega⟩
          · rw [if_neg h0'] at hu'
            by_cases h1' : (used == 1 && dir == 16) = true
            · rw [if_pos h1'] at hu'; omega
            · rw [if_neg h1'] at hu'
              refine ⟨hu', fun h1e hd => h1' (by simp [h1e, hd])⟩
        by_cases hjk : j < k
        · exact hu1 hused1.1 j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          by_cases h0e : used = 0
          · exact hnot16_if_u0 h0e
          · exact hused1.2 (by omega)
    simp only [dfs, List.any_eq_true]
    exact ⟨s', hs'_mem, ih (k + 1) s' (by omega) (by omega) hvs'⟩

private lemma cut : ∀ m n s, dfs (m + n) s = true → ∃ t ∈ fringe m s, dfs n t = true := by
  intro m
  induction m with
  | zero =>
    intro n s hs
    exact ⟨s, by simp [fringe], by simpa using hs⟩
  | succ m ih =>
    intro n s hs
    rw [Nat.succ_add] at hs
    simp only [dfs, List.any_eq_true] at hs
    obtain ⟨u, hu, hdu⟩ := hs
    obtain ⟨t, ht, hdt⟩ := ih n u hdu
    exact ⟨t, List.mem_flatMap.mpr ⟨u, hu, ht⟩, hdt⟩

private lemma root_valid {p : ℕ → BitVec 6} (hp : ValidPath p) : ValidState p 4 rootState := by
  rcases hp with ⟨h0, h1, h2, h3, h4, _, _, _, _⟩
  refine ⟨by rw [h4]; rfl, by rw [h0, h1]; rfl, by rw [h1, h2]; rfl,
    by rw [h2, h3]; rfl, by rw [h3, h4]; rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases root_banOdd_sound v hv with rfl | rfl | hc0 | hc1
    · exact ⟨1, by omega, Or.inl ⟨by decide, h1⟩⟩
    · exact ⟨3, by omega, Or.inl ⟨by decide, h3⟩⟩
    · exact ⟨0, by omega, Or.inr ⟨by decide, by rw [h0]; exact hc0⟩⟩
    · exact ⟨2, by omega, Or.inr ⟨by decide, by rw [h2]; exact hc1⟩⟩
  · intro v hv
    rcases root_banEven_sound v hv with rfl | rfl | hc0 | hc3
    · exact ⟨0, by omega, Or.inl ⟨by decide, h0⟩⟩
    · exact ⟨2, by omega, Or.inl ⟨by decide, h2⟩⟩
    · exact ⟨1, by omega, Or.inr ⟨by decide, by rw [h1]; exact hc0⟩⟩
    · exact ⟨3, by omega, Or.inr ⟨by decide, by rw [h3]; exact hc3⟩⟩
  · intro _ j hj
    interval_cases j <;> simp [h0, h1, h2, h3, h4]
  · intro _ j hj
    interval_cases j <;> simp [h0, h1, h2, h3, h4]

private def fs0 : State := (12, 114939373682687, 77667078766591, 1, 4, 0, 2, 1)
private def fs1 : State := (28, 114939373682687, 4611693319182086143, 1, 4, 16, 2, 2)
private def fs2 : State := (31, 114939373682687, 4611693319182086143, 1, 4, 16, 1, 2)
private def fs3 : State := (49, 2296369369825279, 577026603753384959, 16, 8, 2, 32, 2)
private def fs4 : State := (29, 9223416609631748095, 9799835692265352191, 16, 4, 0, 2, 2)
private def fs5 : State := (28, 9223416609631748095, 5188149673573739519, 16, 4, 1, 2, 2)
private def fs6 : State := (14, 9223416609631748095, 5188149673573739519, 16, 4, 1, 16, 2)
private def fs7 : State := (61, 9223416609631748095, 16753534252803140607, 16, 4, 32, 2, 2)
private def fs8 : State := (47, 9223416609631748095, 16753534252803140607, 16, 4, 32, 16, 2)
private def fs9 : State := (11, 123735600922623, 110652930916351, 2, 0, 4, 1, 1)
private def fs10 : State := (31, 123735600922623, 4611792275731904511, 2, 0, 16, 1, 2)
private def fs11 : State := (28, 123735600922623, 4611792275731904511, 2, 0, 16, 2, 2)
private def fs12 : State := (14, 11529250823056505855, 13835093943976719359, 2, 0, 1, 16, 2)
private def fs13 : State := (28, 11529250823056505855, 13835093943976719359, 2, 0, 1, 2, 2)
private def fs14 : State := (11, 11529250823056505855, 9799868677614189567, 2, 0, 4, 16, 2)
private def fs15 : State := (25, 11529250823056505855, 9799868677614189567, 2, 0, 4, 2, 2)
private def fs16 : State := (47, 11529250823056505855, 16753567239661401087, 2, 0, 32, 16, 2)
private def fs17 : State := (61, 11529250823056505855, 16753567239661401087, 2, 0, 32, 2, 2)
private def fs18 : State := (28, 2310382384626383871, 13546684155147263, 8, 1, 0, 8, 2)
private def fs19 : State := (61, 2355981468287220735, 2355981440068596735, 8, 32, 0, 8, 2)
private def fs20 : State := (36, 2355981468287220735, 9043152974623743, 8, 32, 16, 1, 2)
private def fs21 : State := (28, 9223425131119508479, 4611932875779211263, 2, 16, 1, 2, 2)
private def fs22 : State := (27, 9223425131119508479, 9223618894001078271, 2, 16, 0, 4, 2)
private def fs23 : State := (63, 9223425131119508479, 9223618894001078271, 2, 16, 0, 32, 2)
private def fs24 : State := (28, 2310364517554026975, 13616916534130687, 8, 1, 0, 8, 2)
private def fs25 : State := (36, 2310364517554026975, 1184834363074017279, 8, 1, 32, 16, 2)
private def fs26 : State := (60, 2310364517554026975, 1184834363074017279, 8, 1, 32, 8, 2)
private def fs27 : State := (28, 11529232955996764639, 13835164175279847423, 2, 0, 1, 2, 2)
private def fs28 : State := (11, 11529232955996764639, 9223618894001078271, 2, 0, 16, 4, 2)
private def fs29 : State := (47, 11529232955996764639, 9223618894001078271, 2, 0, 16, 32, 2)
private def fs30 : State := (24, 2882321670430357983, 9511708532748580863, 2, 4, 1, 2, 2)
private def fs31 : State := (60, 16753549260018514399, 15294330454208149503, 2, 32, 1, 2, 2)
private def fs32 : State := (47, 16753549260018514399, 9223627690094098431, 2, 32, 16, 0, 2)
private def fs33 : State := (43, 16753549260018514399, 9223627690094098431, 2, 32, 16, 4, 2)
private def fs34 : State := (28, 48692787281919, 233662671224831, 4, 2, 1, 16, 2)
private def fs35 : State := (27, 9223385548499570655, 9223588107742609407, 4, 16, 0, 4, 2)
private def fs36 : State := (28, 9223385548499570655, 4611902088916762623, 4, 16, 1, 2, 2)
private def fs37 : State := (22, 9223385548499570655, 4611902088916762623, 4, 16, 1, 8, 2)
private def fs38 : State := (62, 9223385548499570655, 4611902088916762623, 4, 16, 1, 32, 2)
private def fs39 : State := (11, 9799837504743525855, 9511814085864849407, 4, 0, 16, 4, 2)
private def fs40 : State := (28, 9799837504743525855, 14123359367076501503, 4, 0, 1, 2, 2)
private def fs41 : State := (22, 9799837504743525855, 14123359367076501503, 4, 0, 1, 8, 2)
private def fs42 : State := (62, 9799837504743525855, 14123359367076501503, 4, 0, 1, 32, 2)
private def fs43 : State := (28, 2882308476290821599, 10664594853252814847, 4, 2, 1, 0, 2)
private def fs44 : State := (20, 2882308476290821599, 10664594853252814847, 4, 2, 1, 8, 2)
private def fs45 : State := (60, 2882308476290821599, 10664594853252814847, 4, 2, 1, 32, 2)
private def fs46 : State := (43, 16753536065272892895, 9511858066329950207, 4, 32, 16, 4, 2)
private def fs47 : State := (62, 16753536065272892895, 15294295269920200703, 4, 32, 1, 0, 2)
private def fs48 : State := (60, 16753536065272892895, 15294295269920200703, 4, 32, 1, 2, 2)
private def fs49 : State := (54, 16753536065272892895, 15294295269920200703, 4, 32, 1, 8, 2)
private def fs50 : State := (31, 19145011150802399, 4901113229592221695, 0, 4, 8, 1, 2)
private def fs51 : State := (28, 19145011150802399, 4901113229592221695, 0, 4, 8, 2, 2)
private def fs52 : State := (62, 19145011150802399, 4901113229592221695, 0, 4, 8, 32, 2)
private def fs53 : State := (62, 4671363425141345759, 15297954459112953855, 32, 4, 8, 0, 2)
private def fs54 : State := (63, 4671363425141345759, 15297954459112953855, 32, 4, 8, 1, 2)
private def fs55 : State := (60, 4671363425141345759, 15297954459112953855, 32, 4, 8, 2, 2)
private def fs56 : State := (42, 1130628738010591, 309979606508099583, 32, 16, 0, 8, 2)

private def fList : List State := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8, fs9, fs10, fs11, fs12, fs13, fs14, fs15, fs16, fs17, fs18, fs19, fs20, fs21, fs22, fs23, fs24, fs25, fs26, fs27, fs28, fs29, fs30, fs31, fs32, fs33, fs34, fs35, fs36, fs37, fs38, fs39, fs40, fs41, fs42, fs43, fs44, fs45, fs46, fs47, fs48, fs49, fs50, fs51, fs52, fs53, fs54, fs55, fs56]

private lemma fringe_eq : fringe 9 rootState = fList := rfl

private lemma g0 : dfs 31 fs0 = false := by decide +kernel
private lemma g1 : dfs 31 fs1 = false := by decide +kernel
private lemma g2 : dfs 31 fs2 = false := by decide +kernel
private lemma g3 : dfs 31 fs3 = false := by decide +kernel
private lemma g4 : dfs 31 fs4 = false := by decide +kernel
private lemma g5 : dfs 31 fs5 = false := by decide +kernel
private lemma g6 : dfs 31 fs6 = false := by decide +kernel
private lemma g7 : dfs 31 fs7 = false := by decide +kernel
private lemma g8 : dfs 31 fs8 = false := by decide +kernel
private lemma g9 : dfs 31 fs9 = false := by decide +kernel
private lemma g10 : dfs 31 fs10 = false := by decide +kernel
private lemma g11 : dfs 31 fs11 = false := by decide +kernel
private lemma g12 : dfs 31 fs12 = false := by decide +kernel
private lemma g13 : dfs 31 fs13 = false := by decide +kernel
private lemma g14 : dfs 31 fs14 = false := by decide +kernel
private lemma g15 : dfs 31 fs15 = false := by decide +kernel
private lemma g16 : dfs 31 fs16 = false := by decide +kernel
private lemma g17 : dfs 31 fs17 = false := by decide +kernel
private lemma g18 : dfs 31 fs18 = false := by decide +kernel
private lemma g19 : dfs 31 fs19 = false := by decide +kernel
private lemma g20 : dfs 31 fs20 = false := by decide +kernel
private lemma g21 : dfs 31 fs21 = false := by decide +kernel
private lemma g22 : dfs 31 fs22 = false := by decide +kernel
private lemma g23 : dfs 31 fs23 = false := by decide +kernel
private lemma g24 : dfs 31 fs24 = false := by decide +kernel
private lemma g25 : dfs 31 fs25 = false := by decide +kernel
private lemma g26 : dfs 31 fs26 = false := by decide +kernel
private lemma g27 : dfs 31 fs27 = false := by decide +kernel
private lemma g28 : dfs 31 fs28 = false := by decide +kernel
private lemma g29 : dfs 31 fs29 = false := by decide +kernel
private lemma g30 : dfs 31 fs30 = false := by decide +kernel
private lemma g31 : dfs 31 fs31 = false := by decide +kernel
private lemma g32 : dfs 31 fs32 = false := by decide +kernel
private lemma g33 : dfs 31 fs33 = false := by decide +kernel
private lemma g34 : dfs 31 fs34 = false := by decide +kernel
private lemma g35 : dfs 31 fs35 = false := by decide +kernel
private lemma g36 : dfs 31 fs36 = false := by decide +kernel
private lemma g37 : dfs 31 fs37 = false := by decide +kernel
private lemma g38 : dfs 31 fs38 = false := by decide +kernel
private lemma g39 : dfs 31 fs39 = false := by decide +kernel
private lemma g40 : dfs 31 fs40 = false := by decide +kernel
private lemma g41 : dfs 31 fs41 = false := by decide +kernel
private lemma g42 : dfs 31 fs42 = false := by decide +kernel
private lemma g43 : dfs 31 fs43 = false := by decide +kernel
private lemma g44 : dfs 31 fs44 = false := by decide +kernel
private lemma g45 : dfs 31 fs45 = false := by decide +kernel
private lemma g46 : dfs 31 fs46 = false := by decide +kernel
private lemma g47 : dfs 31 fs47 = false := by decide +kernel
private lemma g48 : dfs 31 fs48 = false := by decide +kernel
private lemma g49 : dfs 31 fs49 = false := by decide +kernel
private lemma g50 : dfs 31 fs50 = false := by decide +kernel
private lemma g51 : dfs 31 fs51 = false := by decide +kernel
private lemma g52 : dfs 31 fs52 = false := by decide +kernel
private lemma g53 : dfs 31 fs53 = false := by decide +kernel
private lemma g54 : dfs 31 fs54 = false := by decide +kernel
private lemma g55 : dfs 31 fs55 = false := by decide +kernel
private lemma g56 : dfs 31 fs56 = false := by decide +kernel

private lemma all_false : ∀ t ∈ fList, dfs 31 t = false := by
  intro t ht
  simp only [fList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20
  · exact g21
  · exact g22
  · exact g23
  · exact g24
  · exact g25
  · exact g26
  · exact g27
  · exact g28
  · exact g29
  · exact g30
  · exact g31
  · exact g32
  · exact g33
  · exact g34
  · exact g35
  · exact g36
  · exact g37
  · exact g38
  · exact g39
  · exact g40
  · exact g41
  · exact g42
  · exact g43
  · exact g44
  · exact g45
  · exact g46
  · exact g47
  · exact g48
  · exact g49
  · exact g50
  · exact g51
  · exact g52
  · exact g53
  · exact g54
  · exact g55
  · exact g56

private lemma checked : dfs 40 rootState = false := by
  cases h : dfs 40 rootState
  · rfl
  · exfalso
    obtain ⟨t, ht, hdt⟩ := cut 9 31 rootState h
    rw [fringe_eq] at ht
    rw [all_false t ht] at hdt
    exact Bool.false_ne_true hdt


theorem main_proof : OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H1 := by
  intro p h0 h1 h2 h3 h4 hstep hsame hopp
  by_contra hno
  push Not at hno
  have hp : ValidPath p := ⟨h0, h1, h2, h3, h4, hstep, hsame, hopp, hno⟩
  obtain ⟨q, hq, h16, h32⟩ := normalize_high hp
  have htrue := dfs_complete hq h16 h32 40 4 rootState (by omega) rfl (root_valid hq)
  rw [checked] at htrue
  exact Bool.false_ne_true htrue

end CoilH1Proof

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H1 :=
  CoilH1Proof.main_proof

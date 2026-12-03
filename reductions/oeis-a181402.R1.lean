import OMAStatements.S_oeis_a181402

namespace OMA.R_oeis_a181402_R1

open OMA.S_oeis_a181402

private theorem min_le_iff (m k : ℕ) :
    minCubes m ≤ k ↔ ∃ j ≤ k, ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m := by
  let S := {j : ℕ | ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ ∑ i, f i ^ 3 = m}
  have hm : m ∈ S := ⟨fun _ => 1, by simp, by simp⟩
  exact ⟨fun h => ⟨minCubes m, h, Nat.sInf_mem ⟨m, hm⟩⟩,
    fun ⟨_, hj, hf⟩ => (Nat.sInf_le hf).trans hj⟩

private theorem pad (m j k : ℕ) (hjk : j ≤ k)
    (f : Fin j → ℕ) (hf : ∑ i, f i ^ 3 = m) :
    ∃ g : Fin k → ℕ, ∑ i, g i ^ 3 = m := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨f, hf⟩
  | succ k ih =>
    by_cases h : j ≤ k
    · obtain ⟨g, hg⟩ := ih h
      refine ⟨Fin.cons 0 g, ?_⟩
      simpa [Fin.sum_univ_succ] using hg
    · obtain rfl : j = k + 1 := by omega
      exact ⟨f, hf⟩

private theorem remove_zeros (m k : ℕ) (f : Fin k → ℕ)
    (hf : ∑ i, f i ^ 3 = m) : minCubes m ≤ k := by
  induction k generalizing m with
  | zero =>
    simp at hf
    exact (min_le_iff m 0).mpr ⟨0, le_rfl, Fin.elim0, fun i => Fin.elim0 i, by simpa using hf⟩
  | succ k ih =>
    have hsum : f 0 ^ 3 + (∑ i : Fin k, f i.succ ^ 3) = m := by
      simpa only [Fin.sum_univ_succ] using hf
    have hr := (min_le_iff _ _).mp (ih _ (fun i => f i.succ) rfl)
    obtain ⟨j, hj, g, hg, hgs⟩ := hr
    apply (min_le_iff m _).mpr
    by_cases h0 : f 0 = 0
    · exact ⟨j, by omega, g, hg, by simpa [h0, ← hgs] using hsum⟩
    · refine ⟨j + 1, by omega, Fin.cons (f 0) g, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using Nat.pos_of_ne_zero h0
        · simpa using hg j
      · simpa [Fin.sum_univ_succ, hgs] using hsum

private theorem cube_bound (i m : ℕ) (hm : m < 10000) (hi : i ^ 3 ≤ m) : i < 22 := by
  by_contra! h
  have := Nat.pow_le_pow_left h 3
  omega

private theorem shift_union (L : List ℕ) (s m : ℕ) :
    (L.foldr (fun i w => w ||| (s <<< (i ^ 3))) 0).testBit m = true ↔
       ∃ i ∈ L, i ^ 3 ≤ m ∧ s.testBit (m - i ^ 3) = true := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨j, hj, hr⟩ | hi)
      · exact ⟨j, Or.inr hj, hr⟩
      · exact ⟨i, Or.inl rfl, hi⟩
    · rintro ⟨j, rfl | hj, hr⟩
      · exact Or.inr hr
      · exact Or.inl ⟨j, hj, hr⟩

private theorem mask_spec (k m : ℕ) (hm : m < 10000) :
    (((fun s => (List.range 22).foldr (fun i w => w ||| (s <<< (i ^ 3))) 0)^[k]) 1).testBit m =
      true ↔ ∃ f : Fin k → ℕ, ∑ i, f i ^ 3 = m := by
  induction k generalizing m with
  | zero =>
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact eq_comm
  | succ k ih =>
    rw [Function.iterate_succ_apply', shift_union]
    constructor
    · rintro ⟨i, hi, him, hr⟩
      obtain ⟨g, hg⟩ := (ih _ (by omega)).mp hr
      refine ⟨Fin.cons i g, ?_⟩
      simp [Fin.sum_univ_succ, hg, Nat.add_sub_of_le him]
    · rintro ⟨f, hf⟩
      have hsum : f 0 ^ 3 + (∑ i : Fin k, f i.succ ^ 3) = m := by
        simpa only [Fin.sum_univ_succ] using hf
      have hle : f 0 ^ 3 ≤ m := by omega
      refine ⟨f 0, List.mem_range.mpr (cube_bound _ _ hm hle), hle, ?_⟩
      apply (ih _ (by omega)).mpr
      refine ⟨fun i => f i.succ, ?_⟩
      change (∑ i : Fin k, f i.succ ^ 3) = m - f 0 ^ 3
      omega

private theorem mask_min (k m : ℕ) (hm : m < 10000) :
    (((fun s => (List.range 22).foldr (fun i w => w ||| (s <<< (i ^ 3))) 0)^[k]) 1).testBit m =
      true ↔ minCubes m ≤ k := by
  rw [mask_spec k m hm]
  refine ⟨fun ⟨f, hf⟩ => remove_zeros _ _ f hf, fun h => ?_⟩
  obtain ⟨j, hj, f, _, hf⟩ := (min_le_iff m k).mp h
  exact pad m j k hj f hf

private theorem positions (L : List ℕ) (m : ℕ) :
    (L.foldr (fun i w => w ||| (1 <<< i)) 0).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, List.mem_cons]
    constructor
    · rintro (h | ⟨hle, hsub⟩)
      · exact Or.inr h
      · exact Or.inl (by omega)
    · rintro (rfl | h)
      · exact Or.inr ⟨le_rfl, Nat.sub_self _⟩
      · exact Or.inl h

set_option maxRecDepth 2048 in
theorem finite_counts :
    a 1 = 1 ∧ a 2 = 10 ∧ a 3 = 73 ∧ a 4 = 121 ∧
      minCubes 8042 = 7 ∧ (∀ m, 8042 < m → m < 10000 → minCubes m ≠ 7) := by
  let extend := fun s => (List.range 22).foldr (fun i w => w ||| (s <<< (i ^ 3))) 0
  let L : List ℕ := [7, 14, 21, 42, 47, 49, 61, 77, 85, 87, 103, 106, 111, 112, 113, 122, 140, 148, 159, 166, 174, 178, 185, 204, 211, 223, 229, 230, 237, 276, 292, 295, 300, 302, 311, 327, 329, 337, 340, 356, 363, 390, 393, 401, 412, 419, 427, 438, 446, 453, 465, 491, 510, 518, 553, 616, 634, 635, 644, 670, 671, 679, 735, 787, 806, 833, 850, 852, 894, 913, 950, 958, 976, 1021, 1122, 1148, 1174, 1175, 1210, 1236, 1239, 1300, 1337, 1452, 1453, 1454, 1489, 1580, 1634, 1671, 1679, 1697, 1912, 1938, 1957, 1965, 2039, 2110, 2166, 2183, 2299, 2426, 2660, 3020, 3172, 3452, 3659, 3685, 3964, 4306, 4369, 4388, 4703, 4775, 4882, 4982, 5279, 5305, 5306, 5818, 8042]
  have hmask : ((extend^[7]) 1 ^^^ (extend^[6]) 1) % 2^10000 =
      L.foldr (fun i w => w ||| (1 <<< i)) 0 := by
    dsimp only [extend, L]
    decide +kernel
  have mem_list (m : ℕ) (hm : m < 10000) : m ∈ L ↔ minCubes m = 7 := by
    rw [← positions, ← hmask, Nat.testBit_mod_two_pow, Nat.testBit_xor]
    have h6 := mask_min 6 m hm
    have h7 := mask_min 7 m hm
    change ((extend^[6]) 1).testBit m = true ↔ minCubes m ≤ 6 at h6
    change ((extend^[7]) 1).testBit m = true ↔ minCubes m ≤ 7 at h7
    simp only [hm, decide_true, Bool.true_and]
    clear hmask hm
    generalize ((extend^[6]) 1).testBit m = b at h6 ⊢
    generalize ((extend^[7]) 1).testBit m = c at h7 ⊢
    cases b <;> cases c <;> simp at h6 h7 ⊢ <;> omega
  have compute (n : ℕ) (hn : 10^n ≤ 10000) :
      a n = ((L.filter fun m => decide (0 < m ∧ m < 10^n))).length := by
    classical
    let B := L.filter fun m => decide (0 < m ∧ m < 10^n)
    have hL : L.Nodup := by
      dsimp only [L]
      decide
    have hEq : {m : ℕ | 0 < m ∧ m < 10^n ∧ minCubes m = 7} =
        (B.toFinset : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, B, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hp, hlt, hm⟩
        exact ⟨(mem_list _ (hlt.trans_le hn)).mpr hm, hp, hlt⟩
      · rintro ⟨hh, hp, hlt⟩
        exact ⟨hp, hlt, (mem_list _ (hlt.trans_le hn)).mp hh⟩
    unfold a
    rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hL.filter _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [compute 1 (by decide)]; rfl
  · rw [compute 2 (by decide)]; rfl
  · rw [compute 3 (by decide)]; rfl
  · rw [compute 4 (by decide)]; rfl
  · exact (mem_list 8042 (by decide)).mp (by decide +kernel)
  · intro m hlo hhi hc
    have hmax : L.all (fun x => decide (x ≤ 8042)) = true := by
      dsimp only [L]
      decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp hmax _ ((mem_list _ hhi).mpr hc))
    omega

/-- No new odd integer requires exactly seven positive cubes beyond the checked prefix. -/
def H1 : Prop := ∀ m : ℕ, 10000 ≤ m → Odd m → minCubes m ≠ 7

/-- No new even integer requires exactly seven positive cubes beyond the checked prefix. -/
def H2 : Prop := ∀ m : ℕ, 10000 ≤ m → Even m → minCubes m ≠ 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181402.main := by
  intro hOdd hEven n hn
  obtain ⟨h1, h2, h3, h4, _, _⟩ := finite_counts
  by_cases h₁ : n = 1
  · simpa [h₁] using h1
  by_cases h₂ : n = 2
  · simpa [h₂] using h2
  by_cases h₃ : n = 3
  · simpa [h₃] using h3
  simp only [if_neg h₁, if_neg h₂, if_neg h₃]
  have hn4 : 4 ≤ n := by omega
  have hb : 10000 ≤ 10^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn4
  have hset : {m : ℕ | 0 < m ∧ m < 10^n ∧ minCubes m = 7} =
      {m : ℕ | 0 < m ∧ m < 10^4 ∧ minCubes m = 7} := by
    ext m
    constructor
    · rintro ⟨hp, hm, hc⟩
      refine ⟨hp, ?_, hc⟩
      by_contra! h
      rcases Nat.even_or_odd m with he | ho
      · exact hEven m h he hc
      · exact hOdd m h ho hc
    · rintro ⟨hp, hm, hc⟩
      exact ⟨hp, hm.trans_le hb, hc⟩
  unfold a at h4 ⊢
  rwa [hset]


/-- The finite counts also make the reduction necessary. -/
theorem converse (h : type_of% @OMA.S_oeis_a181402.main) : H1 ∧ H2 := by
  have tail (m : ℕ) (hm : 10000 ≤ m) : minCubes m ≠ 7 := by
    intro hc
    let A : Set ℕ := {i | 0 < i ∧ i < 10^4 ∧ minCubes i = 7}
    let B : Set ℕ := {i | 0 < i ∧ i < 10^(m + 4) ∧ minCubes i = 7}
    have hpow : 10^4 ≤ 10^(m + 4) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmB : m ∈ B := by
      refine ⟨by omega, ?_, hc⟩
      have h0 : m + 4 < 10^(m + 4) := Nat.lt_pow_self (by decide)
      omega
    have hsub : A ⊆ B := fun _ ⟨hp, hi, hv⟩ => ⟨hp, hi.trans_le hpow, hv⟩
    have hss : A ⊂ B := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro he
      have hlt : m < 10^4 := (show m ∈ A from he.symm ▸ hmB).2.1
      omega
    have ha : A.ncard = 121 := finite_counts.2.2.2.1
    have hb : B.ncard = 121 := by
      change a (m + 4) = 121
      simpa [show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
        show m + 4 ≠ 3 by omega] using h (m + 4) (by omega)
    have hf : B.Finite := (Set.finite_lt_nat _).subset fun _ hi => hi.2.1
    have hlt := Set.ncard_lt_ncard hss hf
    omega
  exact ⟨fun m hm _ => tail m hm, fun m hm _ => tail m hm⟩

end OMA.R_oeis_a181402_R1

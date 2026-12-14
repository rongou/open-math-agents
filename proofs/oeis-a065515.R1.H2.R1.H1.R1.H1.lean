import OMAReductions.R_oeis_a065515_R1_H2_R1_H1_R1

-- Credit: @sashaMSU

open Finset OMA.S_oeis_a065515

namespace OMA.NonSquarePowerCount

private def powers (e lo hi : ℕ) : Finset ℕ :=
  (Icc lo hi).image (fun b => b ^ e)

private theorem count_powers (e lo hi : ℕ) : (powers e lo hi).card ≤ hi + 1 - lo := by
  simpa [powers, Nat.card_Icc] using
    (Finset.card_image_le (s := Icc lo hi) (f := fun b : ℕ => b ^ e))

private theorem count_powers_upper (e hi : ℕ) : (powers e 2 hi).card ≤ hi := by
  have h := count_powers e 2 hi
  omega

private theorem mem_powers {e lo hi b : ℕ} (hl : lo ≤ b) (hh : b ≤ hi) :
    b ^ e ∈ powers e lo hi := mem_image.mpr ⟨b, mem_Icc.mpr ⟨hl, hh⟩, rfl⟩

/-- A nonsquare perfect power has a representation with an odd prime exponent. -/
private theorem prime_exponent {m : ℕ} (hm : IsPerfectPower m) (hns : ¬ IsSquare m) :
    ∃ b e : ℕ, 2 ≤ b ∧ e.Prime ∧ 3 ≤ e ∧ m = b ^ e := by
  rcases hm with rfl | ⟨a, k, ha, hk, rfl⟩
  · exact (hns ⟨1, by decide⟩).elim
  obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hdpos : 0 < d := by
    by_contra! hz
    simp [show d = 0 by omega] at hd
    omega
  have heq : a ^ k = (a ^ d) ^ p := by rw [hd, mul_comm p d, pow_mul]
  have hbase : 2 ≤ a ^ d := ha.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ d by omega))
  have hnot : p ≠ 2 := by
    intro h
    exact hns ⟨a ^ d, by simpa [h, pow_two] using heq⟩
  exact ⟨a ^ d, p, hbase, hp, by have := hp.two_le; omega, heq⟩

private theorem exponent_lt {b e u : ℕ} (hb : 2 ≤ b) (h : b ^ e < 2 ^ u) :
    e < u := by
  by_contra! he
  exact (not_le_of_gt h)
    ((Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_le_pow_left hb _))

private theorem base_lt {b e u v : ℕ} (h : b ^ e < 2 ^ u) (he : u ≤ v * e) :
    b < 2 ^ v := by
  by_contra! hb
  apply (not_le_of_gt h)
  calc
    2 ^ u ≤ 2 ^ (v * e) := Nat.pow_le_pow_right (by decide) he
    _ = (2 ^ v) ^ e := pow_mul ..
    _ ≤ b ^ e := Nat.pow_le_pow_left hb e

private def boundedList (cap last first : ℕ) (preferCubes : Bool) : List ℕ :=
  ((List.range (last + 1)).filter fun e => decide (first ≤ e ∧ e.Prime)).flatMap fun e =>
    (((List.range (Nat.nthRoot e (cap - 1) + 1)).filter fun b =>
      decide (2 ≤ b ∧ ¬ IsSquare b ∧
        (e = 3 ∨ preferCubes = false ∨ (Nat.nthRoot 3 b) ^ 3 ≠ b))).map (fun b => b ^ e))

private theorem mem_boundedList {cap last first b e : ℕ} {preferCubes : Bool}
    (hb : 2 ≤ b) (he : e.Prime) (hef : first ≤ e) (hel : e ≤ last) (hlt : b ^ e < cap)
    (hns : ¬ IsSquare (b ^ e))
    (hcu : e = 3 ∨ preferCubes = false ∨ (Nat.nthRoot 3 b) ^ 3 ≠ b) :
    b ^ e ∈ boundedList cap last first preferCubes := by
  have hroot : b ≤ Nat.nthRoot e (cap - 1) :=
    (Nat.le_nthRoot_iff he.ne_zero).mpr (by omega)
  have hnsb : ¬ IsSquare b := by
    rintro ⟨x, rfl⟩
    exact hns ⟨x ^ e, mul_pow x x e⟩
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hef, he]⟩, ?_⟩
  apply List.mem_map.mpr
  exact ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hb,hnsb,hcu]⟩, rfl⟩

private theorem prime_exponent_prefer_cubes {m : ℕ} (hm : IsPerfectPower m) (hns : ¬ IsSquare m) :
    ∃ b e : ℕ, 2 ≤ b ∧ e.Prime ∧ 3 ≤ e ∧ m = b ^ e ∧
      (e = 3 ∨ (Nat.nthRoot 3 b) ^ 3 ≠ b) := by
  obtain ⟨b,e,hb,he,h3,rfl⟩ := prime_exponent hm hns
  by_cases h : (Nat.nthRoot 3 b) ^ 3 = b
  · let u := Nat.nthRoot 3 b
    have hu : 2 ≤ u := by
      by_contra! hs
      change u ^ 3 = b at h
      have hsmall : b ≤ 1 := by
        rw [← h]
        exact Nat.pow_le_pow_left (by omega : u ≤ 1) 3
      omega
    have hu' : 2 ≤ u ^ e := hu.trans (by
      simpa using Nat.pow_le_pow_right (by omega : 0 < u) (show 1 ≤ e by omega))
    refine ⟨u ^ e, 3, hu', by decide, le_rfl, ?_, Or.inl rfl⟩
    change u ^ 3 = b at h
    rw [← h, ← pow_mul, ← pow_mul, mul_comm 3 e]
  · exact ⟨b,e,hb,he,h3,rfl,Or.inr h⟩

private def smallBlocks : List (ℕ × ℕ) :=
  [(3,4), (5,5), (6,6), (7,7), (8,10), (11,11), (12,13), (14,14),
   (15,16), (17,18), (19,19), (20,21), (22,23), (24,26), (27,29),
   (30,33), (34,39), (40,45), (46,52), (53,59), (60,67), (68,76),
   (77,86), (87,96), (97,110), (111,125), (126,144), (145,166),
   (167,192), (193,223), (224,255)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small_blocks_cover :
    ∀ c : Fin 256, 3 ≤ c.val →
      smallBlocks.any (fun t => decide (t.1 ≤ c.val ∧ c.val ≤ t.2)) = true := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small_blocks_certificate :
    ∀ t ∈ smallBlocks, (boundedList ((t.2 + 1) ^ 3) 24 3 true).length ≤ t.1 + t.1 / 4 := by
  decide +kernel

private def smallSet (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m ∧ ¬ IsSquare m}

private theorem small_bound {n c : ℕ} (hc : 3 ≤ c) (hlt : c < 256)
    (hn : n < (c + 1) ^ 3) : (smallSet n).ncard ≤ c + c / 4 := by
  obtain ⟨t, ht, hcover⟩ := List.any_eq_true.mp (small_blocks_cover ⟨c,hlt⟩ hc)
  have hbounds : t.1 ≤ c ∧ c ≤ t.2 := of_decide_eq_true hcover
  obtain ⟨hl, hh⟩ := hbounds
  let L := boundedList ((t.2 + 1) ^ 3) 24 3 true
  let S := L.toFinset
  have hsub : smallSet n ⊆ (S : Set ℕ) := by
    rintro m ⟨_, hmn, hm, hns⟩
    obtain ⟨b, e, hb, hep, he, rfl, hcu⟩ := prime_exponent_prefer_cubes hm hns
    have hu : b ^ e < (t.2 + 1) ^ 3 := (hmn.trans_lt hn).trans_le
      (Nat.pow_le_pow_left (by omega) _)
    have he24 : e ≤ 24 := by
      have hu' : b ^ e < 2 ^ 24 := (hmn.trans_lt hn).trans_le
        (by norm_num; exact Nat.pow_le_pow_left (by omega : c + 1 ≤ 256) 3)
      exact (exponent_lt hb hu').le
    exact List.mem_toFinset.mpr (mem_boundedList hb hep he he24 hu hns (hcu.imp_right Or.inr))
  calc
    (smallSet n).ncard ≤ S.card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub S.finite_toSet
    _ ≤ L.length := List.toFinset_card_le L
    _ ≤ t.1 + t.1 / 4 := small_blocks_certificate t ht
    _ ≤ c + c / 4 := by omega

private def middleList (k : ℕ) : List ℕ :=
  boundedList (2 ^ (3 * (k + 1))) (3 * (k + 1)) 5 false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem middle_certificate :
    ∀ j : Fin 8, (middleList (j.val + 8)).length ≤ 2 ^ (j.val + 6) := by
  decide +kernel

private theorem cube_or_tail {n c : ℕ} {T : Finset ℕ}
    (hn : n < (c + 1) ^ 3)
    (hT : ∀ b e : ℕ, 2 ≤ b → e.Prime → 5 ≤ e → b ^ e ≤ n →
      ¬ IsSquare (b ^ e) → b ^ e ∈ T) :
    (smallSet n).ncard ≤ c + T.card := by
  let S := powers 3 2 c ∪ T
  have hsub : smallSet n ⊆ (S : Set ℕ) := by
    rintro m ⟨_, hmn, hp, hns⟩
    obtain ⟨b, e, hb, hep, he, rfl⟩ := prime_exponent hp hns
    change b ^ e ∈ powers 3 2 c ∪ T
    rcases eq_or_lt_of_le he with rfl | he'
    · apply mem_union_left
      apply mem_powers hb
      by_contra! hz
      exact (not_le_of_gt (hmn.trans_lt hn))
        (Nat.pow_le_pow_left (by omega : c + 1 ≤ b) 3)
    · apply mem_union_right
      apply hT b e hb hep _ hmn hns
      by_contra! hk
      have h4 : e = 4 := by omega
      norm_num [h4] at hep
  calc
    (smallSet n).ncard ≤ S.card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub S.finite_toSet
    _ ≤ (powers 3 2 c).card + T.card := Finset.card_union_le _ _
    _ ≤ c + T.card := Nat.add_le_add_right (count_powers_upper 3 c) _

private theorem dyadic_cap {n c k : ℕ} (hn : n < (c + 1) ^ 3) (hc : c < 2 ^ (k + 1)) :
    n < 2 ^ (3 * (k + 1)) := by
  rw [mul_comm 3, pow_mul]
  exact hn.trans_le (Nat.pow_le_pow_left (by omega) _)

private theorem quarter {c k : ℕ} (hk : 2 ≤ k) (hc : 2 ^ k ≤ c) :
    2 ^ (k - 2) ≤ c / 4 := by
  have h : 2 ^ k = 2 ^ (k - 2) * 4 := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    rfl
  omega

private theorem middle_bound {n c k : ℕ} (hn : n < (c + 1) ^ 3)
    (hk : 8 ≤ k) (hk' : k < 16) (hc : 2 ^ k ≤ c) (hc' : c < 2 ^ (k + 1)) :
    (smallSet n).ncard ≤ c + c / 4 := by
  have hcap := dyadic_cap hn hc'
  have htail : (middleList k).length ≤ 2 ^ (k - 2) := by
    let j : Fin 8 := ⟨k - 8, by omega⟩
    have h1 : j.val + 8 = k := by dsimp [j]; omega
    have h2 : j.val + 6 = k - 2 := by dsimp [j]; omega
    simpa only [h1, h2] using middle_certificate j
  refine (cube_or_tail (T := (middleList k).toFinset) hn ?_).trans (by
    exact Nat.add_le_add_left ((List.toFinset_card_le _).trans (htail.trans (quarter (by omega) hc))) c)
  intro b e hb hep he hbn hns
  have hlt := hbn.trans_lt hcap
  exact List.mem_toFinset.mpr (mem_boundedList hb hep he (exponent_lt hb hlt).le hlt hns
    (Or.inr (Or.inl rfl)))

/-- The number of possible large exponents stays below a power of two. -/
private theorem exponent_budget (k : ℕ) (hk : 16 ≤ k) :
    3 * (k + 1) ≤ 2 ^ (k / 2 - 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 18
    · interval_cases k <;> decide
    · have hprev := ih (k - 2) (by omega) (by omega)
      have he : k / 2 - 2 = ((k - 2) / 2 - 2) + 1 := by omega
      rw [he, pow_succ]
      omega

private theorem large_bound {n c k : ℕ} (hn : n < (c + 1) ^ 3)
    (hk : 16 ≤ k) (hc : 2 ^ k ≤ c) (hc' : c < 2 ^ (k + 1)) :
    (smallSet n).ncard ≤ c + c / 4 := by
  let U := powers 5 2 (2 ^ (k - 4))
  let V := powers 7 2 (2 ^ (k - 5))
  let W := (Icc 11 (3 * (k + 1))).biUnion (fun e => powers e 2 (2 ^ (k / 3 + 1)))
  have hW : W.card ≤ 2 ^ (k - 3) := by
    calc
      W.card ≤ ∑ e ∈ Icc 11 (3 * (k + 1)), (powers e 2 (2 ^ (k / 3 + 1))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Icc 11 (3 * (k + 1)), 2 ^ (k / 3 + 1) := by
        apply sum_le_sum
        intro e _
        exact count_powers_upper e _
      _ ≤ (3 * (k + 1)) * 2 ^ (k / 3 + 1) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (k / 2 - 2) * 2 ^ (k / 3 + 1) :=
        Nat.mul_le_mul_right _ (exponent_budget k hk)
      _ ≤ 2 ^ (k - 3) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcU : U.card ≤ 2 ^ (k - 4) := count_powers_upper 5 _
  have hcV : V.card ≤ 2 ^ (k - 5) := count_powers_upper 7 _
  let T := U ∪ V ∪ W
  have htail : T.card ≤ 2 ^ (k - 2) := by
    have h1 := card_union_le U V
    have h2 := card_union_le (U ∪ V) W
    change (U ∪ V ∪ W).card ≤ _
    have he4 : 2 ^ (k - 4) = 2 ^ (k - 5) * 2 := by
      rw [show k - 4 = k - 5 + 1 by omega, pow_succ]
    have he3 : 2 ^ (k - 3) = 2 ^ (k - 5) * 4 := by
      rw [show k - 3 = k - 5 + 2 by omega, pow_add]
      rfl
    have he2 : 2 ^ (k - 2) = 2 ^ (k - 5) * 8 := by
      rw [show k - 2 = k - 5 + 3 by omega, pow_add]
      rfl
    omega
  refine (cube_or_tail (T := T) hn ?_).trans (by
    exact Nat.add_le_add_left (htail.trans (quarter (by omega) hc)) c)
  intro b e hb hep he hbn _
  have hlt := hbn.trans_lt (dyadic_cap hn hc')
  have hecases : e = 5 ∨ e = 7 ∨ 11 ≤ e := by
    by_cases h5 : e = 5
    · exact Or.inl h5
    by_cases h7 : e = 7
    · exact Or.inr (Or.inl h7)
    by_cases h11 : 11 ≤ e
    · exact Or.inr (Or.inr h11)
    have hu : e ≤ 10 := by omega
    interval_cases e <;>
      first | exact False.elim ((by decide : ¬ Nat.Prime _) hep) | contradiction
  change b ^ e ∈ U ∪ V ∪ W
  rcases hecases with rfl | rfl | hel
  · exact mem_union_left _ (mem_union_left _ (mem_powers hb (base_lt hlt (by omega)).le))
  · exact mem_union_left _ (mem_union_right _ (mem_powers hb (base_lt hlt (by omega)).le))
  · apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨e, mem_Icc.mpr ⟨hel, (exponent_lt hb hlt).le⟩, mem_powers hb ?_⟩
    have hmul := Nat.mul_le_mul_left (k / 3 + 1) hel
    exact (base_lt hlt (by omega)).le

end OMA.NonSquarePowerCount

open OMA.NonSquarePowerCount in
theorem OMA.solution : OMA.R_oeis_a065515_R1_H2_R1_H1_R1.H1 := by
  intro n c hn _ hcn
  change (smallSet n).ncard ≤ c + c / 4
  have hc : 3 ≤ c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show c + 1 ≤ 3 by omega) 3
    norm_num at hle
    omega
  by_cases hs : c < 256
  · exact small_bound hc hs hcn
  · let k := Nat.log 2 c
    have hlow : 2 ^ k ≤ c := Nat.pow_log_le_self _ (by omega)
    have hhigh : c < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) c
    have hk : 8 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    by_cases hmed : k < 16
    · exact middle_bound hcn hk hmed hlow hhigh
    · exact large_bound hcn (by omega) hlow hhigh


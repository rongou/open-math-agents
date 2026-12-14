import OMAReductions.R_oeis_a372078_R1

/- Based on the A373390 list model in statements/oeis-a372078.lean and
   reductions/oeis-a372078.R1.lean (Apache-2.0). -/

open OMA.S_oeis_a372078

private def eligible (v : ℕ) (tail : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ v :: tail ∧ x.Coprime v ∧ ∃ y ∈ tail, ¬ x.Coprime y

private theorem next_of_least {v : ℕ} {tail : List ℕ} {x : ℕ}
    (hx : eligible v tail x) (hm : ∀ z < x, ¬ eligible v tail z) :
    next (v :: tail) = x := by
  let s := {z | eligible v tail z}
  change sInf s = x
  apply Nat.le_antisymm (Nat.sInf_le (s := s) hx)
  exact le_of_not_gt fun h => hm _ h (Nat.sInf_mem (s := s) ⟨x, hx⟩)

-- Within the certificate's range, the pool contains exactly the unused values.
private def valid (l pool : List ℕ) (common : ℕ) : Prop :=
  pool.Pairwise (· < ·) ∧
    (∀ z, 0 < z → z < 512 → (z ∈ pool ↔ z ∉ l)) ∧ ∀ y ∈ l, y ∣ common

private theorem valid_cons {l pool : List ℕ} {common : ℕ} (h : valid l pool common) (x : ℕ) :
    valid (x :: l) (pool.erase x) (common.lcm x) := by
  refine ⟨List.Pairwise.erase x h.1, ?_, ?_⟩
  · intro z hp hz
    have nd : pool.Nodup := h.1.imp Nat.ne_of_lt
    rw [nd.mem_erase_iff, h.2.1 z hp hz, List.mem_cons, not_or]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.dvd_lcm_right _ _
    · exact (h.2.2 _ hy).trans (Nat.dvd_lcm_left _ _)

-- Check only the as-yet unused candidates preceding x in the sorted pool.
private def scan (v common x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if y = x then true else
      (!decide (y.Coprime v) || decide (y.Coprime common)) && scan v common x ys

private theorem scan_sound {v common x : ℕ} {pool : List ℕ}
    (hs : pool.Pairwise (· < ·)) (ok : scan v common x pool) :
    x ∈ pool ∧ ∀ z ∈ pool, z < x → ¬ z.Coprime v ∨ z.Coprime common := by
  induction pool with
  | nil => simp [scan] at ok
  | cons y ys ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases he : y = x
    · subst y
      refine ⟨List.mem_cons_self, ?_⟩
      intro z hz hzx
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact False.elim (Nat.lt_asymm hzx (hhead _ hz))
    · rw [scan, if_neg he] at ok
      obtain ⟨hr, hrest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx, hm⟩ := ih htail hrest
      refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
      intro z hz hzx
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa using hr
      · exact hm _ hz hzx

private def stepOK (v : ℕ) (tail pool : List ℕ) (common x : ℕ) : Bool :=
  decide (0 < x ∧ x < 512) && decide (x.Coprime v) &&
    tail.any (fun y => !decide (x.Coprime y)) && scan v common x pool

private theorem step_sound {v common x : ℕ} {tail pool : List ℕ}
    (h : valid (v :: tail) pool common) (ok : stepOK v tail pool common x) :
    next (v :: tail) = x := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨hp, hb⟩, hc⟩, hw⟩, hm⟩ := ok
  obtain ⟨hx, hmin⟩ := scan_sound h.1 hm
  apply next_of_least ⟨hp, (h.2.1 _ hp hb).mp hx, hc, hw⟩
  rintro z hz ⟨hzp, fresh, cp, y, hy, hnon⟩
  rcases hmin z ((h.2.1 _ hzp (hz.trans hb)).mpr fresh) hz with hn | hcop
  · exact hn cp
  · exact hnon (hcop.of_dvd_right (h.2.2 y (List.mem_cons_of_mem _ hy)))

private def verify (v : ℕ) (tail pool : List ℕ) (common : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => stepOK v tail pool common x &&
      verify x (v :: tail) (pool.erase x) (common.lcm x) xs

private theorem verify_sound {xs : List ℕ} {k v common : ℕ} {tail pool : List ℕ}
    (hs : L k = v :: tail) (hv : valid (v :: tail) pool common)
    (ok : verify v tail pool common xs) :
    L (k + xs.length) = xs.reverse ++ (v :: tail) := by
  induction xs generalizing k v pool common tail with
  | nil => simpa using hs
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.mp ok
    have hs' : L (k+1) = x :: v :: tail := by
      change next (L k) :: L k = _
      rw [hs, step_sound hv hx]
    have he := ih hs' (valid_cons hv x) hxs
    rw [List.length_cons, List.reverse_cons, List.append_assoc]
    rw [show k + (xs.length + 1) = k+1+xs.length by omega]
    exact he

private def seedPool := List.range' 4 508

private theorem seed_valid : valid [3,2,1] seedPool 6 := by
  refine ⟨List.pairwise_lt_range' 1, ?_, ?_⟩
  · intro z hp hz
    simp only [seedPool, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp

private theorem length_L (k : ℕ) : (L k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L k).length + 1 = _
    omega

private theorem prefix_L {i k : ℕ} (h : i ≤ k) : (L i).reverse <+: (L k).reverse := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih =>
    change (L i).reverse <+: (next (L k) :: L k).reverse
    simpa using (List.prefix_append_of_prefix (l₃ := [next (L k)]) ih)

private def entries : List ℕ := [
  4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24,
  55, 26, 33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95,
  46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68,
  105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129,
  88, 43, 84, 143, 86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100,
  147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59,
  61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134,
  195, 142, 207, 71, 138, 209, 140, 213, 146, 217, 73, 144, 221, 148, 219, 152, 225, 154,
  235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170,
  249, 172, 255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273,
  188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101, 198, 301, 200,
  303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325,
  218, 321, 109, 220, 327, 224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232,
  345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377,
  250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264,
  403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139,
  280, 417, 284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298,
  445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471, 316, 157, 306]

private def firstIndex : ℕ → ℕ
  | 5 => 7
  | 7 => 8
  | 11 => 22
  | 13 => 23
  | 17 => 33
  | 19 => 34
  | 23 => 49
  | 29 => 59
  | 31 => 60
  | 37 => 71
  | 41 => 83
  | 43 => 89
  | 47 => 97
  | 53 => 112
  | 59 => 124
  | 61 => 125
  | 67 => 137
  | 71 => 146
  | 73 => 153
  | 79 => 166
  | 83 => 175
  | 89 => 186
  | 97 => 202
  | 101 => 211
  | 103 => 218
  | 107 => 227
  | 109 => 234
  | 113 => 241
  | 127 => 270
  | 131 => 279
  | 137 => 292
  | 139 => 299
  | 149 => 318
  | 151 => 325
  | 157 => 333
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_entries : verify 3 [2,1] seedPool 6 entries := by decide +kernel

private def terms := [1,2,3] ++ entries

private theorem terms_match {i : ℕ} (hi : i ≤ 333) : a i = terms.getD (i-1) 0 := by
  have allTerms := verify_sound (k := 0) (xs := entries) (v := 3) (tail := [2,1])
    rfl seed_valid checked_entries
  rw [show 0 + entries.length = 333 by decide +kernel] at allTerms
  have hprefix := prefix_L hi
  rw [allTerms] at hprefix
  simp only [List.reverse_append, List.reverse_reverse] at hprefix
  change (L i).reverse <+: terms at hprefix
  have hlen : i-1 < (L i).reverse.length := by rw [List.length_reverse, length_L]; omega
  rw [a, List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ (hlen.trans_le hprefix.length_le)]
  exact hprefix.getElem hlen

private def listed : Finset ℕ := {5,13,17,29,41,43,47,59,67,97,157}

private def value (i : ℕ) := terms.getD (i-1) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem first_facts : ∀ j : Fin 158, j.val.Prime → 3 < j.val →
    let n := firstIndex j.val
    1 < n ∧ n ≤ 333 ∧ j.val ∣ value n ∧
    ((terms.take (n-1)).all (fun y => !decide (j.val ∣ y)) = true) ∧
    ((2 ∣ value (n-1) ∧ ¬ 3 ∣ value (n-1)) ↔ j.val ∈ listed) := by decide +kernel

private theorem listed_prime : ∀ j : Fin 158, j.val ∈ listed → j.val.Prime ∧ 3 < j.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a372078_R1.H1 := by
  intro p hp
  change (p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ a n ∧
    (∀ i, 0 < i → i < n → ¬ p ∣ a i) ∧ 2 ∣ a (n-1) ∧ ¬ 3 ∣ a (n-1)) ↔ p ∈ listed
  let j : Fin 158 := ⟨p, by omega⟩
  have classify (hp' : p.Prime) (hp3 : 3 < p) :
      ∃ n, 0 < n ∧ p ∣ a n ∧ (∀ i, 0 < i → i < n → ¬ p ∣ a i) ∧
        ((2 ∣ a (n-1) ∧ ¬ 3 ∣ a (n-1)) ↔ p ∈ listed) := by
    obtain ⟨hn, hb, hd, hf, hc⟩ := first_facts j hp' hp3
    let n := firstIndex p
    change 1 < n at hn
    change n ≤ 333 at hb
    refine ⟨n, by omega, ?_, ?_, ?_⟩
    · rw [terms_match hb]
      exact hd
    · intro i hi hin
      rw [terms_match (by omega : i ≤ 333)]
      have hlen : terms.length = 336 := by decide +kernel
      have ht : i-1 < (terms.take (n-1)).length := by
        rw [List.length_take, hlen]
        omega
      have hm := List.getElem_mem (l := terms.take (n-1)) (n := i-1) ht
      rw [List.getElem_take] at hm
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using List.all_eq_true.mp hf _ hm
    · rw [terms_match (by omega : n-1 ≤ 333)]
      exact hc
  constructor
  · rintro ⟨hp', hp3, k, hk, hd, hf, hc⟩
    obtain ⟨n, hn, hd', hf', hc'⟩ := classify hp' hp3
    have he : k = n := by
      rcases lt_trichotomy k n with h | h | h
      · exact False.elim (hf' k hk h hd)
      · exact h
      · exact False.elim (hf n hn h hd')
    exact hc'.mp (he ▸ hc)
  · intro hl
    obtain ⟨hp', hp3⟩ := listed_prime j hl
    obtain ⟨n, hn, hd, hf, hc⟩ := classify hp' hp3
    exact ⟨hp', hp3, n, hn, hd, hf, hc.mpr hl⟩

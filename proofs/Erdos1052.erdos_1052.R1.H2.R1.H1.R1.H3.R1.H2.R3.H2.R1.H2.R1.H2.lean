import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-! Exact rational path-weight and character-tail refutation of four repeated odd primes
when 3 divides n exactly once, 5 does not divide n, and v_2(n) is odd.
The argument follows the merged proof (blob c34848414f65). Its decision trees
are reconstructed here from prime cutoffs and terminal smooth products. -/

namespace NoFiveFour

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le
   one_add_le_B B_step B_anti prod_eq_two_mul one_add_pow_dvd_of_odd_mul three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)

private def smallDivs : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def prime400Divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrime400 (p : ℕ) : Bool :=
  decide (7 ≤ p) && prime400Divs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem isPrime400_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : isPrime400 p = true := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h7, fun d hd => ?_⟩
  have hd1 : 1 < d := by
    simp only [prime400Divs, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  by_cases h : p = d
  · exact Or.inl h
  · right
    intro h0
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

private theorem list_contains_true {l : List ℕ} {a : ℕ} : l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x t ih =>
    change (match a == x with | true => true | false => t.contains a) = true ↔ a ∈ x :: t
    cases h : (a == x)
    · simp only [ih, List.mem_cons, beq_eq_false_iff_ne.mp h, false_or]
    · simp [beq_iff_eq.mp h]

private theorem list_contains_false {l : List ℕ} {a : ℕ} : l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, list_contains_true]

private def pseudoElig (forbP : List ℕ) (ban7 ban13 : Bool) (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
  !(forbP.contains p) &&
  (!ban7 || decide (p = 13 ∨ p % 7 ≠ 6)) &&
  (!ban13 || decide (p = 103 ∨ p % 13 ≠ 12)) &&
  smallDivs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem pseudoElig_of_prime {forbP : List ℕ} {ban7 ban13 : Bool} {p : ℕ}
    (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (hforb : p ∉ forbP)
    (hb7 : ban7 = true → p = 13 ∨ p % 7 ≠ 6)
    (hb13 : ban13 = true → p = 103 ∨ p % 13 ≠ 12) :
    pseudoElig forbP ban7 ban13 p = true := by
  simp only [pseudoElig, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, list_contains_false]
  refine ⟨⟨⟨⟨⟨h7, h6, h5⟩, hforb⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ban7 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb7 rfl)
  · cases ban13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb13 rfl)
  · intro d hd
    have hd1 : 1 < d := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases h : p = d
    · exact Or.inl h
    · right
      intro h0
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega

private def eMin (e11 e19 : Bool) (r : ℕ) : ℕ :=
  if e11 && r == 11 then 4
  else if e19 && r == 19 then 4
  else if r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 4
  else if r % 3 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 3
  else 2

private def cM (M : ℕ) : ℚ := if M % 3 = 1 then 4 / 3 else 2 / 3

private def chi (M : ℕ) : ℚ := if M % 3 = 1 then 1 else -1

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if r ≤ 1 then m else if m % r = 0 then stripFactor r k (m / r) else m

private def isSmooth (fixed : List ℕ) (M : ℕ) : Bool :=
  decide (0 < M) && (fixed.foldl (fun m r => stripFactor r 6 m) M == 1)

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictAsc (b :: t)

private def prodM (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (fixed forbL : List ℕ) (M : ℕ) : ℚ :=
  let ib := if M == 1 then 16 else 10
  ((List.range ib).map fun i =>
    let p := 2 ^ (i + 1) * M - 1
    if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1).prod

private def checkLeaf (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL : List ℕ) (e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  decide (7 ≤ lo ∧ fixed.length ≤ 4) &&
  isStrictAsc em &&
  em.all (isSmooth fixed) &&
  let kL := 4 - fixed.length
  let base : ℚ := (4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
    (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod *
    (1 + 1 / (lo : ℚ) ^ 2) ^ kL
  let pr : ℚ := (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod
  let tIn : ℚ := (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum
  let sumEm : ℚ := (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum
  let sp : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod
  let sm : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod
  let tailM : ℚ := (sp + (1 / 3 : ℚ) * sm) * ((lo : ℚ) / ((lo : ℚ) - 1)) ^ kL - sumEm
  let tail : ℚ := tailM + tIn
  decide (tail < 1 ∧ base * pr < 2 * (1 - tail))

private inductive CaseTree where
  | leaf (em : List ℕ) : CaseTree
  | branch (p : ℕ) (withP : CaseTree) (geNext : CaseTree) : CaseTree

private def checkTree (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL skip : List ℕ) (e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) : CaseTree → Bool
  | .leaf em => checkLeaf forbP ban7 ban13 w forbL e11 e19 fixed lo em
  | .branch p withP geNext =>
    decide (lo ≤ p ∧ p < 400) &&
    ((List.range p).all fun q =>
      if q < lo ∨ !isPrime400 q then true
      else fixed.contains q || skip.contains q) &&
    checkTree forbP ban7 ban13 w forbL skip e11 e19 (p :: fixed) (p + 1) withP &&
    checkTree forbP ban7 ban13 w forbL skip e11 e19 fixed (p + 1) geNext

private def checkTable (forbP : List ℕ) (ban7 ban13 leaf61 : Bool) (Pmax : ℕ)
    (keys : List ℕ) (w : ℕ → ℚ) : Bool :=
  keys.all fun c =>
    if leaf61 && c == 61 then
      decide (1 + 1 / (61 : ℚ) ≤ w 61 ∧ w 61 ≤ (62 : ℚ) / 60)
    else
      decide (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
              (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c) &&
      (List.range (Pmax / (6 * c) + 2)).all fun t =>
        let u := 6 * t + 2
        let p := u * c - 1
        if u % c = 0 ∨ Pmax < p ∨ !pseudoElig forbP ban7 ban13 p then true
        else decide ((1 + 1 / (c : ℚ)) * w p ≤ w c)


/-- The fallback bound applies outside the finite table for each case. -/
private def defaultWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weightOn (keys : List ℕ) (table : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p ∈ keys then table p else defaultWeight p

private theorem weightOn_default (keys : List ℕ) (table : ℕ → ℚ) (p : ℕ)
    (h : p ∉ keys) : weightOn keys table p = defaultWeight p := by
  simp [weightOn, h]

/-- Shared bounds, with case-specific entries supplied below. -/
private def commonWeight : ℕ → ℚ
  | 7 => 3111 / 2500
  | 13 => 21777 / 20000
  | 31 => 64 / 61
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 62 / 61
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 97 => 101687 / 100000
  | 103 => 260351 / 257500
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 7929467 / 7850000
  | 163 => 656 / 651
  | 181 => 25173 / 25000
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 100373 / 100000
  | 331 => 166 / 165
  | 367 => 100423 / 100000
  | 373 => 100289 / 100000
  | 397 => 2587 / 2580
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 25043 / 25000
  | 733 => 2003 / 2000
  | 823 => 20027 / 20000
  | 967 => 484 / 483
  | 1087 => 2040272 / 2038125
  | 1291 => 100091 / 100000
  | 1471 => 2760368 / 2758125
  | 2143 => 4020536 / 4018125
  | 2503 => 4695626 / 4693125
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | 7873 => 100021 / 100000
  | p => defaultWeight p

private def keys_1 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193]

private def table_1 : ℕ → ℚ
  | 7 => 4983 / 4000
  | 13 => 109003 / 100000
  | 31 => 102058 / 96875
  | 37 => 1929811 / 1850000
  | 43 => 102667 / 100000
  | 61 => 51029 / 50000
  | 67 => 119 / 117
  | 73 => 101569 / 100000
  | 103 => 101217 / 100000
  | 127 => 100901 / 100000
  | 151 => 50379 / 50000
  | 157 => 79 / 78
  | p => commonWeight p

private def w_1 := weightOn keys_1 table_1

private abbrev w_1_default := weightOn_default keys_1 table_1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_1 : checkTable [] false false false 3000 keys_1 w_1 = true := by
  decide +kernel

private def keys_2 : List ℕ := (keys_1.erase 13)

private def table_2 : ℕ → ℚ
  | 7 => 128 / 111
  | p => table_1 p

private def w_2 := weightOn keys_2 table_2

private abbrev w_2_default := weightOn_default keys_2 table_2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_2 : checkTable [13] false false false 3000 keys_2 w_2 = true := by
  decide +kernel

private def keys_b : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277]

private def table_b : ℕ → ℚ
  | 31 => 26287 / 25000
  | 61 => 50931 / 50000
  | p => commonWeight p

private def w_b := weightOn keys_b table_b

private abbrev w_b_default := weightOn_default keys_b table_b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b : checkTable [] true false false 15000 keys_b w_b = true := by
  decide +kernel

private def keys_b_no61 : List ℕ := (keys_b.erase 61)

private def table_b_no61 : ℕ → ℚ
  | 31 => 512 / 495
  | p => commonWeight p

private def w_b_no61 := weightOn keys_b_no61 table_b_no61

private abbrev w_b_no61_default := weightOn_default keys_b_no61 table_b_no61

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b_no61 : checkTable [61] true false false 15000 keys_b_no61 w_b_no61 = true := by
  decide +kernel

private def keys_b_61 : List ℕ := keys_b

private def w_b_61 := weightOn keys_b_61 commonWeight

private abbrev w_b_61_default := weightOn_default keys_b_61 commonWeight

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b_61 : checkTable [] true false true 15000 keys_b_61 w_b_61 = true := by
  decide +kernel

private def keys_3 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 127, 151, 157, 163, 193, 211, 241, 271, 313, 367, 373, 421, 487, 541, 577, 631]

private def table_3 : ℕ → ℚ
  | 7 => 123509 / 100000
  | 13 => 308 / 285
  | 157 => 19829 / 19625
  | 313 => 251 / 250
  | 367 => 184 / 183
  | p => table_b p

private def w_3 := weightOn keys_3 table_3

private abbrev w_3_default := weightOn_default keys_3 table_3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_3 : checkTable [103] true false false 15000 keys_3 w_3 = true := by
  decide +kernel

private def keys_3_61 : List ℕ := keys_3

private def table_3_61 : ℕ → ℚ
  | 31 => 64 / 61
  | 61 => 62 / 61
  | p => table_3 p

private def w_3_61 := weightOn keys_3_61 table_3_61

private abbrev w_3_61_default := weightOn_default keys_3_61 table_3_61

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_3_61 : checkTable [103] true false true 15000 keys_3_61 w_3_61 = true := by
  decide +kernel

private def keys_4 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277, 7873]

private def table_4 : ℕ → ℚ
  | 7 => 80104 / 64375
  | 13 => 70091 / 64375
  | 31 => 105147 / 100000
  | 43 => 10239 / 10000
  | 61 => 7936 / 7791
  | 67 => 340187 / 335000
  | 103 => 130169 / 128750
  | 127 => 100809 / 100000
  | 157 => 792923 / 785000
  | 211 => 9328 / 9261
  | 313 => 10037 / 10000
  | 367 => 2300184 / 2290625
  | 373 => 3553 / 3543
  | 397 => 25067 / 25000
  | 421 => 9284 / 9261
  | 487 => 7808 / 7791
  | 631 => 100167 / 100000
  | 733 => 4587867 / 4581250
  | 823 => 10013 / 10000
  | 1087 => 3400272 / 3396875
  | 1291 => 4037823 / 4034375
  | 1471 => 25019 / 25000
  | 2143 => 20011 / 20000
  | 2503 => 2001 / 2000
  | p => commonWeight p

private def w_4 := weightOn keys_4 table_4

private abbrev w_4_default := weightOn_default keys_4 table_4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_4 : checkTable [] true true false 25000 keys_4 w_4 = true := by
  decide +kernel

private def keys_4_61 : List ℕ := keys_4

private def table_4_61 : ℕ → ℚ
  | 31 => 64 / 61
  | 61 => 62 / 61
  | p => table_4 p

private def w_4_61 := weightOn keys_4_61 table_4_61

private abbrev w_4_61_default := weightOn_default keys_4_61 table_4_61

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_4_61 : checkTable [] true true true 25000 keys_4_61 w_4_61 = true := by
  decide +kernel


-- Section 3: Smoothness, odd-E geometric character sum, and tail bounds.

private theorem nodup_of_isStrictAsc : ∀ l : List ℕ, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := nodup_of_isStrictAsc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) iht
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons iht hxt)

private theorem stripFactor_spec {r : ℕ} (hr : r.Prime) : ∀ (k m : ℕ),
    ∀ q : ℕ, q.Prime → q ∣ m → q ≠ r → q ∣ stripFactor r k m
  | 0, m, q, _, hqm, _ => hqm
  | k + 1, m, q, hqp, hqm, hqr => by
    simp only [stripFactor]
    have hnot1 : ¬ r ≤ 1 := by have := hr.two_le; omega
    rw [if_neg hnot1]
    split_ifs with hdiv
    · apply stripFactor_spec hr k (m / r) q hqp _ hqr
      have hrd : r ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hmul : m = r * (m / r) := (Nat.mul_div_cancel' hrd).symm
      rw [hmul] at hqm
      rcases hqp.dvd_mul.mp hqm with hqr' | hqdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hr).mp hqr') hqr
      · exact hqdiv
    · exact hqm

private theorem primeFactors_of_isSmooth {fixed : List ℕ} (hf : ∀ r ∈ fixed, r.Prime) {M : ℕ}
    (hs : isSmooth fixed M = true) : 0 < M ∧ M.primeFactors ⊆ fixed.toFinset := by
  simp only [isSmooth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  refine ⟨hs.1, fun q hq => ?_⟩
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hnot
  have hnotl : q ∉ fixed := by simpa [List.mem_toFinset] using hnot
  have hfold : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, r.Prime) → q ∉ l → q ∣ m →
      q ∣ l.foldl (fun x r => stripFactor r 6 x) m := by
    intro l
    induction l with
    | nil => intro m _ _ hd; exact hd
    | cons r t ih =>
      intro m hpr hqnt hd
      simp only [List.foldl_cons]
      have hqr : q ≠ r := fun h => hqnt (h ▸ List.mem_cons_self ..)
      have hqt : q ∉ t := fun h => hqnt (List.mem_cons_of_mem _ h)
      exact ih _ (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hqt
        (stripFactor_spec (hpr r (List.mem_cons_self ..)) 6 m q hqp hd hqr)
  have hd1 := hfold fixed M hf hnotl hqd
  rw [hs.2] at hd1
  exact hqp.not_dvd_one hd1

private theorem geom_sum_odd_pos (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), x ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), x ^ k ≤ 1 / (1 - x) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg hx0 k, ?_⟩
  have hgs := geom_sum_mul x (2 * m + 2)
  have hpos : 0 < 1 - x := by linarith
  have hpow : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  rw [le_div_iff₀ hpos]
  nlinarith

private theorem geom_sum_odd_neg (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ≤ 1 / (1 + x) := by
  have hgs := geom_sum_mul (-x) (2 * m + 2)
  have heven : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  rw [heven] at hgs
  have hpos : 0 < 1 + x := by linarith
  have hpow0 : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  have hpow1 : x ^ (2 * m + 2) ≤ 1 := pow_le_one₀ hx0 hx1
  constructor
  · nlinarith
  · rw [le_div_iff₀ hpos]
    nlinarith

private theorem geom_sum_quarter (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) →
      ∑ i ∈ s, (1 / 4 : ℚ) ^ i ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ a := by
  induction n with
  | zero =>
    intro s a hc _
    rw [Finset.card_eq_zero.mp hc]
    simp only [Finset.sum_empty]
    positivity
  | succ n ih =>
    intro s a hc ha
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hm := s.min'_mem hne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, hc]; rfl) (by
      intro i hi
      have hl := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne' := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    have hpow : (1 / 4 : ℚ) ^ m ≤ (1 / 4 : ℚ) ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) ham
    have hsucc : (1 / 4 : ℚ) ^ (m + 1) = (1 / 4 : ℚ) ^ m * (1 / 4 : ℚ) := pow_succ _ _
    linarith

private theorem sum_parity_tail {M ib : ℕ} (hM : 0 < M) (hM3 : M % 3 ≠ 0) (hib : ib % 2 = 0)
    (I : Finset ℕ) (hI : ∀ i ∈ I, ib ≤ i ∧ (2 ^ (i + 1) * M) % 3 = 2) :
    ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) ≤ cM M / ((2 : ℚ) ^ ib * (M : ℚ)) := by
  classical
  have hMpos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  obtain ⟨h, rfl⟩ : ∃ h, ib = 2 * h := ⟨ib / 2, by omega⟩
  have h2pow : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
  rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
  · -- Only even i = 2*k work
    have heven : ∀ i ∈ I, i % 2 = 0 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hodd
      have hi1 : i = 2 * (i / 2) + 1 := by omega
      rw [hi1, show 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) by ring, Nat.mul_mod, h2pow, h1] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (M : ℚ)) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ex := heven x hx
        have ey := heven y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ex := heven i hi
      have hi2 : i = 2 * (i / 2) := by omega
      nth_rw 1 [hi2]
      rw [pow_succ, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (M : ℚ))
    refine hstep.trans (le_of_eq ?_)
    simp only [cM, h1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
  · -- Only odd i = 2*k + 1 work
    have hodd : ∀ i ∈ I, i % 2 = 1 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hev
      have hi2 : i = 2 * (i / 2) := by omega
      rw [hi2, pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * (i / 2))), h2pow, h2] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (2 * (M : ℚ))) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ox := hodd x hx
        have oy := hodd y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ox := hodd i hi
      have hi2 : i = 2 * (i / 2) + 1 := by omega
      nth_rw 1 [hi2]
      rw [show 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 by ring, pow_add, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
      ring
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (2 * (M : ℚ)))
    refine hstep.trans (le_of_eq ?_)
    have hne1 : M % 3 ≠ 1 := by omega
    simp only [cM, hne1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
    ring

private def smoothBox (E : ℕ) : List ℕ → Finset ℕ
  | [] => {1}
  | r :: l => ((Finset.range (E + 1)) ×ˢ smoothBox E l).image (fun p => r ^ p.1 * p.2)

private theorem smoothBox_props (E : ℕ) : ∀ (l : List ℕ), (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M ∈ smoothBox E l, 0 < M ∧ M.primeFactors ⊆ l.toFinset ∧ M % 3 ≠ 0
  | [], _, M, hM => by
    rw [smoothBox, Finset.mem_singleton] at hM
    subst hM
    exact ⟨by decide, by simp, by decide⟩
  | r :: l, hl, M, hM => by
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hM
    obtain ⟨⟨k, m⟩, ⟨_, hm⟩, rfl⟩ := hM
    have hr := hl r (List.mem_cons_self ..)
    have ih := smoothBox_props E l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
    have hpos : 0 < r ^ k * m := Nat.mul_pos (pow_pos hr.1.pos k) ih.1
    refine ⟨hpos, fun q hq => ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqd with hqr | hqm
      · have heq := (Nat.prime_dvd_prime_iff_eq hqp hr.1).mp (hqp.dvd_of_dvd_pow hqr)
        simp [heq]
      · have hmem := ih.2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqm, ih.1.ne'⟩)
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr hmem
    · intro h0
      have h3d := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp h3d with h3r | h3m
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.prime_three.dvd_of_dvd_pow h3r)
        omega
      · exact ih.2.2 (Nat.mod_eq_zero_of_dvd h3m)

private theorem mem_smoothBox (E : ℕ) : ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M : ℕ, 0 < M → M.primeFactors ⊆ l.toFinset → (∀ r ∈ l, M.factorization r ≤ E) →
      M ∈ smoothBox E l
  | [], _, _, M, hpos, hsub, _ => by
    simp only [List.toFinset_nil, Finset.subset_empty] at hsub
    have hM1 : M = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hpos.ne'
      rw [hsub, Finset.prod_empty] at this
      exact this
    simp [smoothBox, hM1]
  | r :: l, hnd, hl, M, hpos, hsub, hexp => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    let k := M.factorization r
    let m := ordCompl[r] M
    have hfac : r ^ k * m = M := Nat.ordProj_mul_ordCompl_eq_self M r
    have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hfac; omega)
    have hndvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr.1 hpos.ne'
    have hmdvd : m ∣ M := ⟨r ^ k, by rw [mul_comm, hfac]⟩
    have hmsub : m.primeFactors ⊆ l.toFinset := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hmdvd, hpos.ne'⟩
      have hqr : q ≠ r := fun he => hndvd (he ▸ hqd)
      have hmem := hsub hqM
      simp only [List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hqr
    have hmexp : ∀ x ∈ l, m.factorization x ≤ E := by
      intro x hx
      have hle : m.factorization x ≤ M.factorization x :=
        (Nat.factorization_le_iff_dvd hmpos.ne' hpos.ne').mpr hmdvd x
      exact hle.trans (hexp x (List.mem_cons_of_mem _ hx))
    have hm_in := mem_smoothBox E l hndl (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hmpos hmsub hmexp
    have hk_lt : k < E + 1 := Nat.lt_succ_of_le (hexp r (List.mem_cons_self ..))
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(k, m), ⟨hk_lt, hm_in⟩, hfac⟩

private theorem sum_smoothBox_mult (E : ℕ) (f : ℕ → ℚ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, 0 < a → 0 < b → a % 3 ≠ 0 → b % 3 ≠ 0 → f (a * b) = f a * f b) :
    ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
      ∑ M ∈ smoothBox E l, f M =
        (l.map fun r => ∑ k ∈ Finset.range (E + 1), (f r) ^ k).prod
  | [], _, _ => by simp [smoothBox, hf1]
  | r :: l, hnd, hl => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x.Prime ∧ 7 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hnotdvd : ∀ m ∈ smoothBox E l, ¬ r ∣ m := by
      intro m hm hd
      have hm_p := smoothBox_props E l hl' m hm
      have hmem := hm_p.2.1 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hm_p.1.ne'⟩)
      exact hrnl (List.mem_toFinset.mp hmem)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => r ^ p.1 * p.2)
        (((Finset.range (E + 1)) ×ˢ smoothBox E l : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      have hm1 := smoothBox_props E l hl' m1 h1.2
      have hm2 := smoothBox_props E l hl' m2 h2.2
      have hnd1 := hnotdvd m1 h1.2
      have hnd2 := hnotdvd m2 h2.2
      have hv1 : (r ^ k1 * m1).factorization r = k1 := by
        rw [Nat.factorization_mul (pow_ne_zero k1 hr.1.ne_zero) hm1.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hv2 : (r ^ k2 * m2).factorization r = k2 := by
        rw [Nat.factorization_mul (pow_ne_zero k2 hr.1.ne_zero) hm2.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      dsimp only at heq
      have hk : k1 = k2 := by rw [← hv1, heq, hv2]
      subst hk
      have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.1.pos k1) heq
      exact Prod.ext rfl hm
    have hpowf : ∀ k : ℕ, f (r ^ k) = (f r) ^ k := by
      intro k
      induction k with
      | zero => simp [hf1]
      | succ k ih =>
        have hrk3 : r ^ k % 3 ≠ 0 := by
          intro h0
          exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
        rw [pow_succ, hfmul (r ^ k) r (pow_pos hr.1.pos k) hr.1.pos hrk3 hr3, ih, pow_succ]
    simp only [smoothBox, List.map_cons, List.prod_cons]
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ k ∈ Finset.range (E + 1),
        ∑ m ∈ smoothBox E l, f (r ^ k * m) = (f r) ^ k * ∑ m ∈ smoothBox E l, f m := by
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_p := smoothBox_props E l hl' m hm
      have hrk3 : r ^ k % 3 ≠ 0 := by
        intro h0
        exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
      rw [hfmul (r ^ k) m (pow_pos hr.1.pos k) hm_p.1 hrk3 hm_p.2.2, hpowf k]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_smoothBox_mult E f hf1 hfmul l hndl hl']

private theorem smooth_char_bound (l : List ℕ) (hnd : l.Nodup) (hl : ∀ r ∈ l, r.Prime ∧ 7 ≤ r)
    (F : Finset ℕ) (hF : ∀ M ∈ F, 0 < M ∧ M.primeFactors ⊆ l.toFinset) :
    ∑ M ∈ F, cM M / (M : ℚ) ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
  classical
  let K := F.sup fun M => l.toFinset.sup fun r => M.factorization r
  let E := 2 * K + 1
  have hsub : F ⊆ smoothBox E l := by
    intro M hM
    refine mem_smoothBox E l hnd hl M (hF M hM).1 (hF M hM).2 (fun r hr => ?_)
    have h1 : M.factorization r ≤ l.toFinset.sup fun x => M.factorization x :=
      Finset.le_sup (f := fun x => M.factorization x) (List.mem_toFinset.mpr hr)
    have h2 : (l.toFinset.sup fun x => M.factorization x) ≤ K :=
      Finset.le_sup (f := fun M => l.toFinset.sup fun x => M.factorization x) hM
    omega
  have hle_box : ∑ M ∈ F, cM M / (M : ℚ) ≤ ∑ M ∈ smoothBox E l, cM M / (M : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro M _ _
    dsimp only [cM]
    split_ifs <;> positivity
  have hsplit : ∑ M ∈ smoothBox E l, cM M / (M : ℚ) =
      (∑ M ∈ smoothBox E l, 1 / (M : ℚ)) + (1 / 3 : ℚ) * ∑ M ∈ smoothBox E l, chi M / (M : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M hM
    have hM3 := (smoothBox_props E l hl M hM).2.2
    rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
    · simp only [cM, chi, h1, ↓reduceIte]; ring
    · have hne : M % 3 ≠ 1 := by omega
      simp only [cM, chi, hne, ↓reduceIte]; ring
  have hsum1 : ∑ M ∈ smoothBox E l, (1 / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod :=
    sum_smoothBox_mult E (fun M => 1 / (M : ℚ)) (by norm_num)
      (fun a b _ _ _ _ => by push_cast; ring) l hnd hl
  have hsum2 : ∑ M ∈ smoothBox E l, (chi M / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod := by
    apply sum_smoothBox_mult E (fun M => chi M / (M : ℚ)) (by simp [chi])
    · intro a b _ _ ha3 hb3
      have hchi : chi (a * b) = chi a * chi b := by
        rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;>
          rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb | hb <;>
          simp [chi, Nat.mul_mod, ha, hb]
      rw [hchi]; push_cast; ring
    · exact hnd
    · exact hl
  have hlist_le : ∀ (L : List ℕ) (g h : ℕ → ℚ),
      (∀ r ∈ L, 0 ≤ g r ∧ g r ≤ h r) → (L.map g).prod ≤ (L.map h).prod := by
    intro L g h hgh
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hrt := hgh r (List.mem_cons_self ..)
      have iht := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
      have hnn : 0 ≤ (t.map g).prod :=
        List.prod_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hgh x (List.mem_cons_of_mem _ hx)).1)
      have hnn2 : 0 ≤ h r := hrt.1.trans hrt.2
      exact mul_le_mul hrt.2 iht hnn hnn2
  have hprod1 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
    field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
  have hprod2 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hl r hr).1).mp (Nat.dvd_of_mod_eq_zero h0)
      have := (hl r hr).2; omega
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
    · simp only [chi, h1, ↓reduceIte]
      have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
    · have hne : r % 3 ≠ 1 := by omega
      simp only [chi, hne, ↓reduceIte]
      have hneg : ∀ k : ℕ, ((-1 : ℚ) / (r : ℚ)) ^ k = (-(1 / (r : ℚ))) ^ k := fun k => by ring
      simp only [hneg]
      have hg := geom_sum_odd_neg (1 / (r : ℚ)) (by positivity) (by rw [div_le_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r + 1 by linarith).ne']
  linarith

private theorem loss_product_inv {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ t ∈ T, 0 ≤ f t) (hf1 : ∀ t ∈ T, f t ≤ 1) :
    1 - ∑ t ∈ T, f t ≤ ∏ t ∈ T, (1 - f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self _ _)
    have ha1 := hf1 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun t ht => hf0 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hf1 t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ s, f t := Finset.sum_nonneg fun t ht => hf0 t (Finset.mem_insert_of_mem ht)
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hsum]

-- Section 4: Unitary perfect setup, path_roots4, and checkLeaf / checkTree soundness.

private theorem list_prod_le_pow {l : List ℕ} {f : ℕ → ℚ} {B : ℚ}
    (hf0 : ∀ r ∈ l, 0 ≤ f r) (hfB : ∀ r ∈ l, f r ≤ B) (hB : 0 ≤ B) :
    (l.map f).prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha0 := hf0 a (List.mem_cons_self ..)
    have haB := hfB a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfB x (List.mem_cons_of_mem _ hx))
    have hnn : 0 ≤ (t.map f).prod := List.prod_nonneg (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf0 x (List.mem_cons_of_mem _ hx))
    exact mul_le_mul haB iht hnn hB

private theorem checkLeaf_refutes
    {n : ℕ} {S : Finset ℕ} {forbP forbL : List ℕ} {ban7 ban13 e11 e19 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 4)
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (hleaf : checkLeaf forbP ban7 ban13 w forbL e11 e19 fixed lo em = true) : False := by
  classical
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hleaf
  obtain ⟨⟨⟨⟨hlo7, hflen⟩, hasc⟩, hsmooth⟩, htail_lt, hstrict⟩ := hleaf
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub (List.mem_toFinset.mpr hr))
  have hrest_p : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hrest_sub hr)
  have hrcard : rest.card = 4 - fixed.length := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd_fix] at hcu
    omega
  -- 1. Bound ∏ r ∈ S, (1 + 1 / r ^ e_r)
  have hS_prod : ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod *
      (1 + 1 / (lo : ℚ) ^ 2) ^ (4 - fixed.length) := by
    rw [← hunion, Finset.prod_union hdisj]
    have h1 : ∏ r ∈ fixed.toFinset, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod := by
      rw [← List.prod_toFinset _ hnd_fix]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      have hrS := hfix_sub hr
      have hge : (1 : ℚ) ≤ r := by exact_mod_cast (by have := (hS7 r hrS).2; omega : 1 ≤ r)
      have he := hexp r hrS
      gcongr
    have h2 : ∏ r ∈ rest, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (1 + 1 / (lo : ℚ) ^ 2) ^ (4 - fixed.length) := by
      rw [← hrcard, ← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      have hrS := hrest_sub hr
      have h2le : 2 ≤ n.factorization r := by
        obtain ⟨rp, _, rsq⟩ := (hS r).mp hrS
        exact (rp.pow_dvd_iff_le_factorization hn.2.ne').mp rsq
      have hlo_r : (lo : ℚ) ≤ r := by exact_mod_cast hlo r hr
      have hlo1 : (1 : ℚ) ≤ lo := by exact_mod_cast (by omega : 1 ≤ lo)
      have hr1 : (1 : ℚ) ≤ r := by linarith
      have hpow1 : (lo : ℚ) ^ 2 ≤ (r : ℚ) ^ 2 := by gcongr
      have hpow2 : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ n.factorization r := pow_le_pow_right₀ hr1 h2le
      have hpos : (0 : ℚ) < (lo : ℚ) ^ 2 := by positivity
      have : 1 / (r : ℚ) ^ n.factorization r ≤ 1 / (lo : ℚ) ^ 2 :=
        one_div_le_one_div_of_le hpos (hpow1.trans hpow2)
      linarith
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity)
      (List.prod_nonneg fun y hy => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy; positivity)
  -- 2. Split L by g(p) = ((p+1).factorization 2 - 1, ordCompl[2] (p+1))
  let g : ℕ → ℕ × ℕ := fun p => ((p + 1).factorization 2 - 1, ordCompl[2] (p + 1))
  let valM : ℕ × ℕ → ℕ := fun t => 2 ^ (t.1 + 1) * t.2
  have hg_eq : ∀ p ∈ L, valM (g p) = p + 1 ∧ 0 < (g p).2 ∧ (g p).2 % 3 ≠ 0 ∧ (valM (g p)) % 3 = 2 := by
    intro p hp
    obtain ⟨hpr, hp7, hp6, _, _, _, _, hsubS⟩ := hL_mem p hp
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hv1 : 1 ≤ (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hfac : 2 ^ ((p + 1).factorization 2) * ordCompl[2] (p + 1) = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hveq : valM (g p) = p + 1 := by
      dsimp only [valM, g]
      rw [Nat.sub_add_cancel hv1, hfac]
    have hMpos : 0 < (g p).2 := Nat.pos_of_ne_zero (fun h0 => by
      dsimp only [g] at h0; dsimp only [valM, g] at hveq; rw [h0, mul_zero] at hveq; omega)
    have hM3 : (g p).2 % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact ⟨hveq, hMpos, hM3, by rw [hveq]; omega⟩
  let T := L.image g
  have hbij : ∏ p ∈ L, w p = ∏ t ∈ T, w (valM t - 1) := by
    dsimp only [T]
    rw [Finset.prod_image (by
      intro p hp q hq heq
      have ep := (hg_eq p hp).1
      have eq' := (hg_eq q hq).1
      rw [heq] at ep
      omega)]
    apply Finset.prod_congr rfl
    intro p hp
    have ep := (hg_eq p hp).1
    have : valM (g p) - 1 = p := by omega
    rw [this]
  have hem_pw := nodup_of_isStrictAsc em hasc
  have hem_nd : em.Nodup := hem_pw.imp (fun h => ne_of_lt h)
  let emFin : Finset ℕ := em.toFinset
  let ibFn : ℕ → ℕ := fun M => if M == 1 then 16 else 10
  let T_in := T.filter fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2
  let T_out := T.filter fun t => ¬ (t.2 ∈ emFin ∧ t.1 < ibFn t.2)
  -- 2a. Inside bound
  have hprod_in : ∏ t ∈ T_in, w (valM t - 1) ≤
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
    let capT : ℕ × ℕ → ℚ := fun t =>
      let p := valM t - 1
      if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1
    have hcap1 : ∀ t : ℕ × ℕ, 1 ≤ capT t := by
      intro t
      dsimp only [capT]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        exact hw_elig _ hc.2
      · exact le_rfl
    have hTin_le : ∀ t ∈ T_in, w (valM t - 1) ≤ capT t := by
      intro t ht
      obtain ⟨htT, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp htT
      have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      obtain ⟨_, _, _, _, hpS, hpFL, hpel, _⟩ := hL_mem p hpL
      have hpfix : p ∉ fixed := fun hm => hpS (hfix_sub (List.mem_toFinset.mpr hm))
      have hcond : (!(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_false]
        exact ⟨⟨hpfix, hpFL⟩, hpel⟩
      dsimp only [capT]
      rw [hpeq, if_pos hcond]
    let Bbox : Finset (ℕ × ℕ) := emFin.biUnion fun M => (Finset.range (ibFn M)).image fun i => (i, M)
    have hsubB : T_in ⊆ Bbox := by
      intro t ht
      obtain ⟨_, hMem, hlt⟩ := Finset.mem_filter.mp ht
      simp only [Bbox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨t.2, hMem, t.1, hlt, Prod.eta t⟩
    have hstep1 : ∏ t ∈ T_in, w (valM t - 1) ≤ ∏ t ∈ T_in, capT t :=
      Finset.prod_le_prod (fun t ht => by
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
        rw [hpeq]; exact zero_le_one.trans (hw_bnd p hpL).1) hTin_le
    have hstep2 : ∏ t ∈ T_in, capT t ≤ ∏ t ∈ Bbox, capT t := by
      rw [← Finset.prod_sdiff hsubB]
      have h1 : 1 ≤ ∏ t ∈ Bbox \ T_in, capT t := by
        induction (Bbox \ T_in) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have := hcap1 a
          nlinarith
      have h2 : 0 ≤ ∏ t ∈ T_in, capT t := Finset.prod_nonneg fun t _ => zero_le_one.trans (hcap1 t)
      nlinarith
    have hBbox_eq : ∏ t ∈ Bbox, capT t = (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
      rw [← List.prod_toFinset _ hem_nd]
      dsimp only [Bbox]
      rw [Finset.prod_biUnion (by
        intro M1 _ M2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (congrArg Prod.snd heq).symm)]
      apply Finset.prod_congr rfl
      intro M _
      rw [Finset.prod_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
      dsimp only [prodM, ibFn, capT, valM]
      rw [← List.prod_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range]
    exact (hstep1.trans hstep2).trans (le_of_eq hBbox_eq)
  -- 2b. Outside bound via loss_product_inv
  have hout_term : ∀ t ∈ T_out, (0 : ℚ) < valM t ∧ 2 ≤ (valM t : ℚ) ∧
      w (valM t - 1) ≤ (1 - 2 / (valM t : ℚ))⁻¹ := by
    intro t ht
    obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    have hpeq := (hg_eq p hpL).1
    have hp7 := (hL_mem p hpL).2.1
    have hMpos : (0 : ℚ) < (valM (g p) : ℚ) := by exact_mod_cast (by omega : 0 < valM (g p))
    have hMge : (8 : ℚ) ≤ (valM (g p) : ℚ) := by exact_mod_cast (by omega : 8 ≤ valM (g p))
    refine ⟨hMpos, by linarith, ?_⟩
    have hsub1 : valM (g p) - 1 = p := by omega
    rw [hsub1]
    have hwb := (hw_bnd p hpL).2
    refine hwb.trans ?_
    have hpc : (p : ℚ) = (valM (g p) : ℚ) - 1 := by
      have : (p : ℚ) + 1 = (valM (g p) : ℚ) := by exact_mod_cast hpeq.symm
      linarith
    rw [hpc]
    have hne : (valM (g p) : ℚ) ≠ 0 := hMpos.ne'
    have hsub2 : (1 : ℚ) - 2 / (valM (g p) : ℚ) = ((valM (g p) : ℚ) - 2) / (valM (g p) : ℚ) := by
      field_simp [hne]
    rw [hsub2, inv_div]
    apply le_of_eq
    congr 1 <;> ring
  have hprod_out_le : ∏ t ∈ T_out, w (valM t - 1) ≤ (∏ t ∈ T_out, (1 - 2 / (valM t : ℚ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro t ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    · intro t ht; exact (hout_term t ht).2.2
  -- Bound ∑ t ∈ T_out, 2 / valM t
  let T_out1 := T_out.filter fun t => t.2 ∈ emFin
  let T_out2 := T_out.filter fun t => t.2 ∉ emFin
  have hsum_out1 : ∑ t ∈ T_out1, 2 / (valM t : ℚ) ≤
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum := by
    rw [← List.sum_toFinset _ hem_nd]
    have hfiber : ∑ t ∈ T_out1, 2 / (valM t : ℚ) =
        ∑ M ∈ emFin, ∑ t ∈ T_out1.filter (fun t => t.2 = M), 2 / (valM t : ℚ) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun t ht => (Finset.mem_filter.mp ht).2)]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro M hMem
    let fm := T_out1.filter (fun t => t.2 = M)
    change ∑ t ∈ fm, 2 / (valM t : ℚ) ≤ _
    by_cases hne : fm.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hM_eq : (g p0).2 = M := (Finset.mem_filter.mp ht0).2
      have hMpos : 0 < M := hM_eq ▸ (hg_eq p0 hp0L).2.1
      have hM3 : M % 3 ≠ 0 := hM_eq ▸ (hg_eq p0 hp0L).2.2.1
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          have ex := (Finset.mem_filter.mp hx).2
          have ey := (Finset.mem_filter.mp hy).2
          exact Prod.ext heq (ex.trans ey.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        have hM' := (Finset.mem_filter.mp ht).2
        dsimp only [valM]; rw [hM']; push_cast; rfl
      rw [hrew]
      apply sum_parity_tail hMpos hM3 (by split_ifs <;> decide) I
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have hM' := (Finset.mem_filter.mp ht).2
      have ht_o1 := (Finset.mem_filter.mp ht).1
      have ht_o := (Finset.mem_filter.mp ht_o1).1
      have hnot_in := (Finset.mem_filter.mp ht_o).2
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht_o).1
      have hge : ibFn M ≤ (g p).1 := by
        have hMem' : (g p).2 ∈ emFin := hM'.symm ▸ hMem
        have : ¬ (g p).1 < ibFn (g p).2 := fun hlt => hnot_in ⟨hMem', hlt⟩
        rw [← hM']; omega
      have hmod := (hg_eq p hpL).2.2.2
      dsimp only [valM] at hmod
      rw [hM'] at hmod
      exact ⟨hge, hmod⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      dsimp only [cM]
      split_ifs <;> positivity
  have hsum_out2 : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (4 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
    let Ms := T_out2.image Prod.snd
    have hdisj_M : Disjoint Ms emFin := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
      exact (Finset.mem_filter.mp ht).2 hM2
    have hfiber : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤ ∑ M ∈ Ms, cM M / (M : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun t ht => Finset.mem_image_of_mem _ ht)]
      apply Finset.sum_le_sum
      intro M hM
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hM
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hMpos := (hg_eq p0 hp0L).2.1
      have hM3 := (hg_eq p0 hp0L).2.2.1
      let fm := T_out2.filter fun t => t.2 = (g p0).2
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * ((g p0).2 : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          exact Prod.ext heq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [valM]; rw [(Finset.mem_filter.mp ht).2]; push_cast; rfl
      rw [hrew]
      have h0 := sum_parity_tail (ib := 0) hMpos hM3 (by decide) I (by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        have hM' := (Finset.mem_filter.mp ht).2
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
        have hmod := (hg_eq p hpL).2.2.2
        dsimp only [valM] at hmod
        rw [hM'] at hmod
        exact ⟨Nat.zero_le _, hmod⟩)
      simpa using h0
    -- Apply smooth_char_bound to F = Ms ∪ emFin with S_list = fixed ++ rest.toList!
    let rList := rest.toList
    have hrnd : rList.Nodup := Finset.nodup_toList rest
    have hrlen : rList.length = 4 - fixed.length := by
      rw [Finset.length_toList, hrcard]
    let allL := fixed ++ rList
    have hall_nd : allL.Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_fix, hrnd, fun a haf b hbr hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr haf) (Finset.mem_toList.mp hbr)
    have hall_p : ∀ r ∈ allL, r.Prime ∧ 7 ≤ r := by
      intro r hr
      rcases List.mem_append.mp hr with hf | hrl
      · exact hfix_p r hf
      · exact hrest_p r (Finset.mem_toList.mp hrl)
    have hall_fin : allL.toFinset = S := by
      rw [List.toFinset_append, Finset.toList_toFinset, hunion]
    have hF_prop : ∀ M ∈ Ms ∪ emFin, 0 < M ∧ M.primeFactors ⊆ allL.toFinset := by
      intro M hM
      rw [hall_fin]
      rcases Finset.mem_union.mp hM with hM1 | hM2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        exact ⟨(hg_eq p hpL).2.1, (hL_mem p hpL).2.2.2.2.2.2.2⟩
      · have hsm := primeFactors_of_isSmooth (fun r hr => (hfix_p r hr).1) (hsmooth M (List.mem_toFinset.mp hM2))
        exact ⟨hsm.1, hsm.2.trans hfix_sub⟩
    have hchar := smooth_char_bound allL hall_nd hall_p (Ms ∪ emFin) hF_prop
    rw [Finset.sum_union hdisj_M, List.sum_toFinset _ hem_nd] at hchar
    -- Split products on allL = fixed ++ rList
    simp only [allL, List.map_append, List.prod_append] at hchar
    have hlo_q : (7 : ℚ) ≤ lo := by exact_mod_cast hlo7
    have hC_pos : (0 : ℚ) ≤ (lo : ℚ) / ((lo : ℚ) - 1) := by
      exact div_nonneg (by linarith) (by linarith)
    have hr_sp : (rList.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod ≤
        ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (4 - fixed.length) := by
      rw [← hrlen]
      apply list_prod_le_pow
      · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
        exact div_nonneg (by linarith) (by linarith)
      · intro r hr
        have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · exact hC_pos
    have hr_sm : (rList.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod ≤
        ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (4 - fixed.length) := by
      rw [← hrlen]
      apply list_prod_le_pow
      · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
      · intro r hr
        have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
        split_ifs
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · exact hC_pos
    have hfix_sp_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod :=
      List.prod_nonneg fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
        exact div_nonneg (by linarith) (by linarith)
    have hfix_sm_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod :=
      List.prod_nonneg fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    have hm1 := mul_le_mul_of_nonneg_left hr_sp hfix_sp_nn
    have hm2 := mul_le_mul_of_nonneg_left hr_sm hfix_sm_nn
    linarith
  have hsum_out : ∑ t ∈ T_out, 2 / (valM t : ℚ) ≤
      (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
        (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (4 - fixed.length) -
       (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum := by
    have hsp := (Finset.sum_filter_add_sum_filter_not T_out (fun t => t.2 ∈ emFin) (fun t => 2 / (valM t : ℚ))).symm
    change ∑ t ∈ T_out, 2 / (valM t : ℚ) = (∑ t ∈ T_out1, 2 / (valM t : ℚ)) + ∑ t ∈ T_out2, 2 / (valM t : ℚ) at hsp
    linarith
  set tailVal : ℚ := (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
     ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (4 - fixed.length) -
     (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
    (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum
  have hloss := loss_product_inv T_out (fun t => 2 / (valM t : ℚ))
    (fun t ht => div_nonneg (by norm_num) (hout_term t ht).1.le)
    (fun t ht => (div_le_one (hout_term t ht).1).mpr (hout_term t ht).2.1)
  have hpos1 : 0 < 1 - tailVal := by linarith
  have hprod_out : ∏ t ∈ T_out, w (valM t - 1) ≤ (1 - tailVal)⁻¹ :=
    hprod_out_le.trans (inv_anti₀ hpos1 (by linarith))
  have hL_le : ∏ p ∈ L, w p ≤ (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    rw [hbij, ← Finset.prod_filter_mul_prod_filter_not T (fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2) (fun t => w (valM t - 1))]
    have hnn1 : 0 ≤ ∏ t ∈ T_in, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    have hnn2 : 0 ≤ ∏ t ∈ T_out, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    exact mul_le_mul hprod_in hprod_out hnn2 (hnn1.trans hprod_in)
  -- Combine with hprod_lb!
  have hbase_nn : 0 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) := by positivity
  have hS_nn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hL_nn : 0 ≤ ∏ p ∈ L, w p := Finset.prod_nonneg fun p hp => zero_le_one.trans (hw_bnd p hp).1
  have hcomb : (2 : ℚ) ≤
      ((4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
        (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod *
        (1 + 1 / (lo : ℚ) ^ 2) ^ (4 - fixed.length)) *
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hS_prod hbase_nn
    have h2 := mul_le_mul h1 hL_le hL_nn (mul_nonneg hbase_nn (hS_nn.trans hS_prod))
    calc (2 : ℚ) ≤ _ := hprod_lb
      _ ≤ _ := h2
      _ = _ := by ring
  have hmul_pos := mul_le_mul_of_nonneg_right hcomb hpos1.le
  rw [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one] at hmul_pos
  linarith

private theorem checkTree_refutes
    {n : ℕ} {S : Finset ℕ} {forbP forbL skip : List ℕ} {ban7 ban13 e11 e19 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 4)
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (hskip : ∀ r ∈ S, r ∉ skip)
    (t : CaseTree) :
    ∀ (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ),
      fixed.Nodup → Disjoint fixed.toFinset rest → fixed.toFinset ∪ rest = S →
      (∀ r ∈ rest, lo ≤ r) →
      checkTree forbP ban7 ban13 w forbL skip e11 e19 fixed lo t = true → False := by
  induction t with
  | leaf em =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    exact checkLeaf_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_bnd hw_elig hprod_lb
      fixed rest lo em hnd hdisj hunion hlo hchk
  | branch p withP geNext ihP ihNext =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hchk
    obtain ⟨⟨⟨⟨hlop, hp400⟩, hgap⟩, hchkP⟩, hchkN⟩ := hchk
    have hno_lt : ∀ r ∈ rest, p ≤ r := by
      intro r hr
      by_contra hlt
      have hrl : r < p := by omega
      have h1 := hgap r hrl
      have hge := hlo r hr
      have hrS : r ∈ S := hunion ▸ Finset.mem_union_right _ hr
      have hrp := hS7 r hrS
      have hp400r := isPrime400_of_prime hrp.1 hrp.2
      have hcond : ¬ (r < lo ∨ (!isPrime400 r) = true) := by simp [hp400r]; omega
      rw [if_neg hcond] at h1
      simp only [Bool.or_eq_true, list_contains_true] at h1
      rcases h1 with hfix | hsk
      · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hfix) hr
      · exact hskip r hrS hsk
    by_cases hpR : p ∈ rest
    · have hp_nfix : p ∉ fixed := fun hm =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) hpR
      have hnd' : (p :: fixed).Nodup := List.nodup_cons.mpr ⟨hp_nfix, hnd⟩
      have hdisj' : Disjoint (p :: fixed).toFinset (rest.erase p) := by
        rw [List.toFinset_cons, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p rest, Disjoint.mono_right (Finset.erase_subset p rest) hdisj⟩
      have hunion' : (p :: fixed).toFinset ∪ rest.erase p = S := by
        rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hpR, hunion]
      have hlo' : ∀ r ∈ rest.erase p, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r (Finset.mem_of_mem_erase hr)
        have hne := Finset.ne_of_mem_erase hr
        omega
      exact ihP (p :: fixed) (rest.erase p) (p + 1) hnd' hdisj' hunion' hlo' hchkP
    · have hlo' : ∀ r ∈ rest, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r hr
        have hne : r ≠ p := fun h => hpR (h ▸ hr)
        omega
      exact ihNext fixed rest (p + 1) hnd hdisj hunion hlo' hchkN

-- Section 5: Master refutation theorem connecting unitary perfect n to checkTable + checkTree.

private theorem refute_with_cert
    {n : ℕ} {S : Finset ℕ} {Pmax : ℕ} {keys forbP forbL skip : List ℕ}
    {ban7 ban13 leaf61 e11 e19 : Bool} {w : ℕ → ℚ}
    (hPmax : 7 ≤ Pmax)
    (hdef : ∀ p, p ∉ keys → w p = ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htab : checkTable forbP ban7 ban13 leaf61 Pmax keys w = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 4)
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL)
    (hskip : ∀ r ∈ S, r ∉ skip)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (t : CaseTree)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (htree : checkTree forbP ban7 ban13 w forbL skip e11 e19 fixed lo t = true) : False := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have hn0 := hn.2.ne'
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    have hmem := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem hmem)
  have hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    have ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := hsimp p hm h2 pe
    have h3ne : p ≠ 3 := fun h => ho (h ▸ Finset.mem_insert_self 3 S)
    have hmod : p % 3 ≠ 0 := fun h0 =>
      h3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have h5ne : p ≠ 5 := fun h => hn5 (h ▸ pn)
    have pf : p % 5 ≠ 4 := by
      intro m
      apply hn5
      exact Erdos1052H2R3.factor_dvd_n (d := 1) hn pp pn (by decide) (by decide)
        (by simp [pe]) (by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega)
    exact ⟨pp, by omega, by omega, pf, fun h => ho (Finset.mem_insert_of_mem h)⟩
  have hPel : ∀ p ∈ P, pseudoElig forbP ban7 ban13 p = true := fun p hp => by
    obtain ⟨pp, h7, h6, h5, _⟩ := hP p hp
    exact pseudoElig_of_prime pp h7 h6 h5 (hforbP p hp) (fun hb => hban7 hb p hp) (fun hb => hban13 hb p hp)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  -- Extract table specs
  have hkey_spec : ∀ c ∈ keys,
      (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1)) ∧
      (¬ (leaf61 = true ∧ c = 61) →
        (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c ∧
        ∀ t < Pmax / (6 * c) + 2,
          let u := 6 * t + 2
          let p := u * c - 1
          u % c ≠ 0 → p ≤ Pmax → pseudoElig forbP ban7 ban13 p = true →
          (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
    intro c hc
    have h1 := List.all_eq_true.mp htab c hc
    by_cases h61 : leaf61 = true ∧ c = 61
    · rcases h61 with ⟨hl61, rfl⟩
      have hc61 : (leaf61 && 61 == 61) = true := by simp [hl61]
      rw [if_pos hc61] at h1
      have h2 := of_decide_eq_true h1
      refine ⟨⟨h2.1, by norm_num at h2 ⊢; linarith [h2.2]⟩, fun h => (h ⟨hl61, rfl⟩).elim⟩
    · have hnc61 : ¬ (leaf61 && c == 61) = true := by simp [h61]
      rw [if_neg hnc61] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
      refine ⟨⟨h1.1.1, h1.1.2.1⟩, fun _ => ⟨h1.1.2.2, fun t ht huc hple hpel => ?_⟩⟩
      have h2 := h1.2 t ht
      split_ifs at h2 with hcond
      · exfalso
        rcases hcond with h | h | h
        · exact huc h
        · omega
        · simp [hpel] at h
      · exact of_decide_eq_true h2
  have hw_elig_bnd : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp7 : 7 ≤ p := by
      simp only [pseudoElig, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1
    by_cases hk : p ∈ keys
    · exact (hkey_spec p hk).1
    · rw [hdef p hk]
      exact ⟨one_add_le_B (by omega), le_rfl⟩
  have hw_elig1 : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p := fun p hp => by
    have h1 := (hw_elig_bnd p hp).1
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hw_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hcd
    obtain ⟨pp, pb, pm, pf, _⟩ := hP p hp
    obtain ⟨cp, cb, cm, cf, _⟩ := hP c hc
    have hle := two_mul_le cp (by omega) pp (by omega) hcd
    by_cases hck : c ∈ keys
    · by_cases h61 : leaf61 = true ∧ c = 61
      · exfalso; exact hleaf61 h61.1 p hp (h61.2 ▸ hcd)
      · have hspec := (hkey_spec c hck).2 h61
        by_cases hbig : Pmax < p
        · have hwp := (hw_elig_bnd p (hPel p hp)).2
          have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by
            have h1 := B_anti (a := Pmax + 1) (b := p) (by omega) (by omega)
            have h2 : (((Pmax + 1 : ℕ) : ℚ) + 1) / (((Pmax + 1 : ℕ) : ℚ) - 1) =
                ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by push_cast; ring
            rwa [h2] at h1
          exact (mul_le_mul_of_nonneg_left (hwp.trans hanti) (by positivity)).trans hspec.1
        · obtain ⟨u, hu⟩ := hcd
          have um : u % 6 = 2 := by
            have eq := congrArg (fun x : ℕ => x % 6) hu
            change (p + 1) % 6 = (c * u) % 6 at eq
            rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
            simpa using eq.symm
          have hnsq : ¬ c * c ∣ p + 1 :=
            hf.2.2.2.2.2.1 c cp (by omega) (Finset.mem_filter.mp hc).2 p hp
          have huc : u % c ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            exact hnsq ⟨k, by rw [hu, hk]; ring⟩
          let t := u / 6
          have hut : 6 * t + 2 = u := by dsimp only [t]; omega
          have hpeq : (6 * t + 2) * c - 1 = p := by rw [hut, mul_comm, ← hu]; omega
          have htlt : t < Pmax / (6 * c) + 2 := by
            have hcpos : 0 < 6 * c := by omega
            have hle1 : t * (6 * c) ≤ Pmax + 1 := by nlinarith
            have hle2 : t ≤ (Pmax + 1) / (6 * c) := (Nat.le_div_iff_mul_le hcpos).mpr hle1
            have hle3 : (Pmax + 1) / (6 * c) ≤ Pmax / (6 * c) + 1 := by
              apply Nat.div_le_of_le_mul
              nlinarith [Nat.div_add_mod Pmax (6 * c), Nat.mod_lt Pmax hcpos]
            omega
          have hcall := hspec.2 t htlt (by rw [hut]; exact huc) (by omega) (hpeq.symm ▸ hPel p hp)
          rwa [hpeq] at hcall
    · rw [hdef c hck]
      have hwp := (hw_elig_bnd p (hPel p hp)).2
      exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans (B_step (by omega) hle)
  -- Apply path_bound on P
  obtain ⟨g, hg⟩ := exists_child N
  let L := P.filter fun q => g q ∉ P
  have ge : ∀ {p}, p ∈ P → g p ≠ 1 → g p ∈ P := fun hp hn1 => by
    obtain ⟨hgp, hg2, hgN⟩ := (hg _).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN _ hp (hg _).1
  have hpbound : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, w q :=
    path_bound g w P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega)
      (fun p hp hgp => by
        have le := two_mul_le (hP _ hgp).1 (by have := (hP _ hgp).2.1; omega)
          (hP _ hp).1 (by have := (hP _ hp).2.1; omega) (hg p).1
        have := (hP _ hgp).1.two_le; omega)
      (fun p hp q hq hgp heq => by
        have cp := (hP _ hgp).1
        obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cp.ne_one
        exact hf.2.2.1 _ cp h2 hN p hp q hq (hg p).1 (heq.symm ▸ (hg q).1))
      (fun p hp => (hw_elig_bnd p (hPel p hp)).1)
      (fun p hp hgp => hw_step p hp (g p) hgp (hg p).1)
  have hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S := by
    intro p hpL
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hpL
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hpP
    have hg1 : g p = 1 := by by_contra hne; exact hnot (ge hpP hne)
    have hall := (hg p).2.1 hg1
    refine ⟨pp, h7, h6, h5, hpS, hforbL p hpP hall, hPel p hpP, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqd)
    have hqN := hall q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2))
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ p + 1 := hqd.trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact (Finset.mem_insert.mp hqN).resolve_left hq3
  -- Abundance inequality for S and P
  have habund : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p) := by
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).erase 3
    let f : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
    have hST : S ⊆ T := fun r hr => by
      obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
      have r3 : r ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
        omega
      exact Finset.mem_erase.mpr ⟨r3, Finset.mem_erase.mpr ⟨r2,
        Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩⟩⟩
    have hTsdiff : T \ S = P := by
      ext p
      simp only [T, P, N, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_insert, not_or]
      tauto
    have hff : ∀ q : ℕ, 1 < q → f q = 1 + 1 / (q : ℚ) ^ n.factorization q := fun q hq => by
      have pq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      dsimp only [f]; field_simp; ring
    have hsameP : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
      obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
      have pe := simp_exp p hm h2 ho
      rw [hff p (Nat.prime_of_mem_primeFactors hm).one_lt, pe, pow_one]
    have hsameS : ∏ r ∈ S, f r = ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_congr rfl fun r hr => hff r (hS7 r hr).1.one_lt
    have hsplitT : ∏ p ∈ T, f p = (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hST, hTsdiff, hsameP, hsameS, mul_comm]
    have hexact : (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := by
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3,
          ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p)
      rw [Erdos1052H2R3.weight_R_eq hn h3]
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * (3 * 2 ^ (a - 1) / (1 + 2 ^ a))
      have ha1 : a = (a - 1) + 1 := by dsimp only [a]; omega
      have hpwr : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ, mul_comm]
      rw [hpwr]
      have hpos : (0 : ℚ) < 2 ^ (a - 1) := by positivity
      field_simp; ring
    have h2a : 1 + (1 : ℚ) / 2 ^ a ≤ 1 + (1 : ℚ) / 2 ^ 23 := by
      have : 23 ≤ a := ha23
      gcongr <;> norm_num
    have hSnn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := hexact
      _ = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
            (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
            (∏ p ∈ P, (1 + 1 / (p : ℚ))) := by rw [hsplitT]; ring
      _ ≤ _ := by gcongr
  have hw_L : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    ⟨hw_elig1 p (hL_mem p hp).2.2.2.2.2.2.1, (hw_elig_bnd p (hL_mem p hp).2.2.2.2.2.2.1).2⟩
  exact checkTree_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_L hw_elig1 habund hskip
    t fixed rest lo hnd hdisj hunion hlo htree



/-- Most terminal bounds use 1, the fixed primes, and their pairwise products,
including squares. Sort the distinct products because the checker requires them
in strictly increasing order. -/
private def insertProduct (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | a :: t =>
    if n < a then n :: a :: t
    else if n = a then a :: t
    else a :: insertProduct n t

private def pairProducts (fixed : List ℕ) : List ℕ :=
  let pairs := fixed.flatMap fun p => fixed.map fun q => p * q
  (fixed ++ pairs).foldr insertProduct [1]

/-- One terminal support needs extra smooth numbers for the rational bound. -/
private def exceptionalProducts : List ℕ :=
  [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501,
   2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 14641,
   14773, 16511]

private def terminalCase (extended : Bool) (fixed : List ℕ) : CaseTree :=
  .leaf (if extended && fixed == [79, 19, 17, 11] then exceptionalProducts else pairProducts fixed)

/-- At each support, branch up to the recorded cutoff. A positive branch
adds the candidate prime to the support. Both branches advance to the next
prime. The existing checkTree theorem verifies every reconstructed leaf and
the gaps between candidate primes. -/
private def buildCases (cutoff : List ℕ → ℕ) (extended : Bool)
    (fixed : List ℕ) : List ℕ → CaseTree
  | [] => terminalCase extended fixed
  | p :: ps =>
    if p ≤ cutoff fixed then
      .branch p (buildCases cutoff extended (p :: fixed) ps)
        (buildCases cutoff extended fixed ps)
    else terminalCase extended fixed

private def tree_t1_cutoff : List ℕ → ℕ
  | [13, 7] => 17
  | [11, 7]
  | [17, 7] => 23
  | [7]
  | [19, 7] => 29
  | _ => 0

private def tree_t1 : CaseTree :=
  buildCases tree_t1_cutoff false [7]
    [11, 13, 17, 19, 23, 29]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t1 :
    checkTree [] false false w_1 [] [] false false [7] 11 tree_t1 = true := by
  decide +kernel

private def tree_t2_cutoff : List ℕ → ℕ
  | [17, 13, 11]
  | [17, 13]
  | [19, 17, 13] => 23
  | [13, 11]
  | [19, 13, 11]
  | [17, 11]
  | [19, 17, 11]
  | [13]
  | [19, 13]
  | [17]
  | [19, 17]
  | [23, 19]
  | [23] => 29
  | [11] => 31
  | []
  | [19, 11]
  | [19] => 37
  | _ => 0

private def tree_t2 : CaseTree :=
  buildCases tree_t2_cutoff false []
    [11, 13, 17, 19, 23, 29, 31, 37]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t2 :
    checkTree [13] false false w_2 [] [] false false [] 11 tree_t2 = true := by
  decide +kernel

private def tree_tb_no43_cutoff : List ℕ → ℕ
  | [23, 11]
  | [29, 11] => 31
  | [23, 19, 11]
  | [29, 19, 11] => 37
  | [17, 11] => 41
  | [11] => 43
  | [19, 11] => 59
  | [19, 17, 11] => 71
  | _ => 0

private def tree_tb_no43 : CaseTree :=
  buildCases tree_tb_no43_cutoff false [11]
    [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_no43 :
    checkTree [] true false w_b [43] [13] false false [11] 17 tree_tb_no43 = true := by
  decide +kernel

private def tree_tb_no61_cutoff : List ℕ → ℕ
  | [23, 17, 11] => 29
  | [23, 11]
  | [29, 11] => 37
  | [23, 19, 11]
  | [29, 19, 11] => 41
  | [17, 11]
  | [41, 19, 11] => 43
  | [11] => 47
  | [19, 11] => 67
  | [19, 17, 11] => 107
  | _ => 0

private def tree_tb_no61 : CaseTree :=
  buildCases tree_tb_no61_cutoff false [11]
    [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_no61 :
    checkTree [61] true false w_b_no61 [] [13] false false [11] 17 tree_tb_no61 = true := by
  decide +kernel

private def tree_tb_181a_cutoff : List ℕ → ℕ
  | [23, 19, 181] => 29
  | [17, 19, 181] => 37
  | [19, 181]
  | [11, 19, 181] => 43
  | _ => 0

private def tree_tb_181a : CaseTree :=
  buildCases tree_tb_181a_cutoff false [19, 181]
    [11, 17, 23, 29, 31, 37, 41, 43]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_181a :
    checkTree [] true false w_b [] [13] true false [19, 181] 11 tree_tb_181a = true := by
  decide +kernel

private def tree_tb_181b_cutoff : List ℕ → ℕ
  | [11, 19, 181] => 41
  | _ => 0

private def tree_tb_181b : CaseTree :=
  buildCases tree_tb_181b_cutoff false [11, 19, 181]
    [17, 23, 29, 31, 37, 41]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_181b :
    checkTree [] true false w_b_61 [241, 967] [13] false false [11, 19, 181] 17 tree_tb_181b = true := by
  decide +kernel

private def tree_t3a_cutoff : List ℕ → ℕ
  | [23, 17, 11] => 29
  | [29, 17] => 31
  | [23, 11]
  | [29, 11]
  | [23, 19, 17]
  | [29, 19, 17]
  | [23, 17]
  | [23]
  | [29] => 37
  | [23, 19, 11]
  | [29, 19, 11]
  | [29, 19]
  | [37] => 41
  | [17]
  | [23, 19] => 43
  | []
  | [11]
  | [17, 11] => 47
  | [19, 17]
  | [19] => 59
  | [19, 11] => 67
  | [19, 17, 11] => 103
  | _ => 0

private def tree_t3a : CaseTree :=
  buildCases tree_t3a_cutoff false []
    [11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t3a :
    checkTree [103] true false w_3 [] [13] true true [] 11 tree_t3a = true := by
  decide +kernel

private def tree_t3b_cutoff : List ℕ → ℕ
  | [23, 17, 11] => 29
  | [23, 11]
  | [29, 11] => 37
  | [23, 19, 11]
  | [29, 19, 11] => 41
  | [11]
  | [17, 11] => 47
  | [19, 11] => 67
  | [19, 17, 11] => 101
  | _ => 0

private def tree_t3b : CaseTree :=
  buildCases tree_t3b_cutoff false [11]
    [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t3b :
    checkTree [103] true false w_3_61 [241, 967] [13] false true [11] 17 tree_t3b = true := by
  decide +kernel

private def tree_t4a_cutoff : List ℕ → ℕ
  | [23, 17, 11] => 29
  | [23, 11]
  | [29, 11]
  | [23, 17]
  | [29, 17]
  | [29] => 37
  | [37, 11]
  | [23, 19, 17]
  | [29, 19, 17]
  | [23]
  | [37] => 41
  | []
  | [11]
  | [17, 11]
  | [23, 19, 11]
  | [29, 19, 11]
  | [41, 19, 11]
  | [17]
  | [23, 19]
  | [29, 19]
  | [41, 19] => 47
  | [19] => 61
  | [19, 17] => 67
  | [19, 11] => 71
  | [19, 17, 11] => 137
  | _ => 0

private def tree_t4a : CaseTree :=
  buildCases tree_t4a_cutoff true []
    [11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127, 131, 137]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t4a :
    checkTree [] true true w_4 [] [13, 103] true true [] 11 tree_t4a = true := by
  decide +kernel

private def tree_t4b_cutoff : List ℕ → ℕ
  | [23, 17, 11] => 29
  | [23, 11]
  | [29, 11] => 37
  | [37, 11] => 41
  | [11]
  | [17, 11]
  | [23, 19, 11]
  | [29, 19, 11]
  | [41, 19, 11] => 47
  | [19, 11] => 71
  | [19, 17, 11] => 131
  | _ => 0

private def tree_t4b : CaseTree :=
  buildCases tree_t4b_cutoff true [11]
    [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127, 131]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ok_tree_t4b :
    checkTree [] true true w_4_61 [241, 967] [13, 103] false true [11] 17 tree_t4b = true := by
  decide +kernel


-- Section 7: Top-level case split for S.card ≠ 4.

theorem exclude_four (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hn5 : ¬ 5 ∣ n) (haodd : padicValNat 2 n % 2 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) : S.card ≠ 4 := by
  classical
  intro hcard
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  -- Prove 3 ∤ a
  have ha3 : padicValNat 2 n % 3 ≠ 0 := by
    intro h0
    have hmod : n.factorization 2 % (2 * 3) = 3 := by omega
    have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      simpa using one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h9n : 9 ∣ 2 * n := h9.trans (hprod ▸ Finset.dvd_prod_of_mem _ h2pf)
    have h9n' : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n'
    omega
  -- Prove 3 ∣ 1 + 2^a and no other factor is divisible by 3
  have h3_2a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2, add_comm]
    exact three_dvd_two_pow_add_one haodd
  have hnot3 : ∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hpf hp2 h3p
    have hp_e2 : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpf⟩
    have hprod2 : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2pf,
          ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ hp_e2, ← mul_assoc]
      exact dvd_mul_right _ _
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3_2a h3p).trans hprod2
    have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    omega
  have hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2 := by
    intro q hq hq2 he hm
    apply hnot3 q hq hq2
    rw [he, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have ha23 : 23 ≤ padicValNat 2 n :=
    Erdos1052H2R3.a_ge_23_of_not_five hn hS (by omega) h3 haodd ha3 hsimp hn5
  have hnot5 : ∀ p ∈ n.primeFactors, ¬ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hpf h5p
    have h5_2n : 5 ∣ 2 * n := h5p.trans (hprod ▸ Finset.dvd_prod_of_mem _ hpf)
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n)
  have hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
    have r3 : r ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
      omega
    have r5 : r ≠ 5 := by
      rintro rfl
      exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans rsq)
    refine ⟨rp, ?_⟩
    by_contra hlt
    interval_cases r <;> first | omega | norm_num at rp
  have hS_pf : ∀ r ∈ S, r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := fun r hr => by
    obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩,
      (rp.pow_dvd_iff_le_factorization hn0).mp rsq⟩
  have hS_even : ∀ r ∈ S, (r % 3 = 2 ∨ r % 5 = 4) → n.factorization r % 2 = 0 := by
    intro r hr hmod
    have ⟨rpf, _⟩ := hS_pf r hr
    have hr7 := (hS7 r hr).2
    by_contra hodd
    have h1 : n.factorization r % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := r) h1
    rcases hmod with hm3 | hm5
    · exact hnot3 r rpf (by omega) ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 3 ∣ 1 + r ^ 1).trans hd)
    · exact hnot5 r rpf ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 5 ∣ 1 + r ^ 1).trans hd)
  have hS_eMin : ∀ r ∈ S, eMin false false r ≤ n.factorization r := by
    intro r hr
    have ⟨rpf, h2le⟩ := hS_pf r hr
    have hnot5_2 : (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := by
      intro h5m hmod
      have hd := one_add_pow_dvd_of_odd_mul (z := r) (e0 := 2) (by omega : n.factorization r % (2 * 2) = 2)
      have h5d : 5 ∣ 1 + r ^ 2 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
        rcases h5m with h | h <;> rw [h] <;> decide
      exact hnot5 r rpf (h5d.trans hd)
    dsimp only [eMin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · have hev := hS_even r hr (Or.inl h1.1)
      have hn4 := hnot5_2 h1.2
      omega
    · have hn4 := hnot5_2 h2.2
      omega
    · exact h2le
  -- Setup P and kernel_balance facts
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    exact hout (Finset.mem_insert_of_mem ((hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩))
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hbase : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    exact ((Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)).symm ▸ hvn
  have E := kernel_balance hn h2n simp_exp
  have hf := facts hP_prime hbase E
  -- Helper: if r ∈ S and r ≠ 7, r ≠ 13, etc.
  have hprime_ge : ∀ {r : ℕ}, r ∈ S → 7 ≤ r := fun hr => (hS7 _ hr).2
  -- Case 1: 7 ∈ S
  by_cases h7S : 7 ∈ S
  · exact refute_with_cert (by decide) w_1_default ok_tab_1 hn h3 hn5 ha23 hsimp hS hS7 hcard
      hS_eMin (fun _ _ => by simp) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun h => Bool.noConfusion h) (fun _ _ _ => by simp) (fun _ _ => by simp)
      [7] (S.erase 7) 11 tree_t1 (List.nodup_singleton 7)
      (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 7 S, Finset.disjoint_empty_left _⟩)
      (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h7S)
      (fun r hr => by
        have h7 := (hS7 r (Finset.mem_of_mem_erase hr)).2
        have hpr := (hS7 r (Finset.mem_of_mem_erase hr)).1
        have hne := Finset.ne_of_mem_erase hr
        by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
      ok_tree_t1
  -- Now 7 ∉ S, so every r ∈ S has 11 ≤ r!
  have hS11 : ∀ r ∈ S, 11 ≤ r := by
    intro r hr
    have h7 := (hS7 r hr).2
    have hpr := (hS7 r hr).1
    have hne : r ≠ 7 := fun h => h7S (h ▸ hr)
    by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
  -- Case 2: 13 ∉ P
  by_cases h13P : 13 ∈ P
  · -- Now 7 ∉ S and 13 ∈ P!
    have h7N : 7 ∉ N := by simp [N, h7S]
    have h13S : 13 ∉ S := fun h => (Finset.mem_filter.mp h13P).2 (Finset.mem_insert_of_mem h)
    have hban7_P : ∀ p ∈ P, p = 13 ∨ p % 7 ≠ 6 := by
      intro p hp
      by_cases h13 : p = 13
      · exact Or.inl h13
      · right
        intro hm
        have h7d : 7 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
        have heq := hf.2.2.1 7 (by decide) (by decide) h7N p hp 13 h13P h7d (by decide)
        exact h13 heq
    -- Helper: if q ∈ S, e_q % 4 = 2, r.Prime, r ≠ 2, r ∣ 1 + q^2 → r ∣ n
    have hsrc_mod4 : ∀ {q r : ℕ}, q ∈ S → n.factorization q % 4 = 2 →
        r.Prime → r ≠ 2 → r ∣ 1 + q ^ 2 → r ∈ n.primeFactors := by
      intro q r hqS hmod hr hr2 hrd
      have ⟨hqpf, _⟩ := hS_pf q hqS
      have hrn := Erdos1052H2R3.factor_dvd_n (d := 2) hn (hS7 q hqS).1
        (Nat.dvd_of_mem_primeFactors hqpf) hr hr2 hmod hrd
      exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    -- Helper: if 11 ∈ S and 61 ∈ S, refute via tb_no61!
    have hnot_11_61 : ¬ (11 ∈ S ∧ 61 ∈ S) := by
      rintro ⟨h11S, h61S⟩
      have h61nP : ∀ p ∈ P, p ∉ ([61] : List ℕ) := fun p hp hm =>
        (Finset.mem_filter.mp hp).2 (Finset.mem_insert_of_mem (List.mem_singleton.mp hm ▸ h61S))
      exact refute_with_cert (by decide) w_b_no61_default ok_tab_b_no61 hn h3 hn5 ha23 hsimp hS hS7 hcard
        hS_eMin h61nP (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        (fun _ _ _ => by simp) (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
        [11] (S.erase 11) 17 tree_tb_no61 (List.nodup_singleton 11)
        (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
        (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11S)
        (fun r hr => by
          have h11 := hS11 r (Finset.mem_of_mem_erase hr)
          have hpr := (hS7 r (Finset.mem_of_mem_erase hr)).1
          have hne11 := Finset.ne_of_mem_erase hr
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ Finset.mem_of_mem_erase hr)
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
        ok_tree_tb_no61
    -- Helper: if 11 ∈ S and 43 ∉ L (root), refute via tb_no43!
    have h43_of_11 : 11 ∈ S → 43 ∈ P := by
      intro h11S
      by_contra h43nP
      exact refute_with_cert (by decide) w_b_default ok_tab_b hn h3 hn5 ha23 hsimp hS hS7 hcard
        hS_eMin (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        (fun p hp _ (hm : p ∈ ([43] : List ℕ)) => h43nP (List.mem_singleton.mp hm ▸ hp))
        (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
        [11] (S.erase 11) 17 tree_tb_no43 (List.nodup_singleton 11)
        (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
        (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11S)
        (fun r hr => by
          have h11 := hS11 r (Finset.mem_of_mem_erase hr)
          have hpr := (hS7 r (Finset.mem_of_mem_erase hr)).1
          have hne11 := Finset.ne_of_mem_erase hr
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ Finset.mem_of_mem_erase hr)
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
        ok_tree_tb_no43
    -- Helper: if 11 ∈ S and n.factorization 11 = 2, then leaf61 AND 241, 967 ∉ P!
    have h11_eq2_facts : 11 ∈ S → n.factorization 11 = 2 →
        (∀ p ∈ P, ¬ 61 ∣ p + 1) ∧ (∀ p ∈ P, p ∉ ([241, 967] : List ℕ)) := by
      intro h11S he11
      have h61nS : 61 ∉ S := fun h => hnot_11_61 ⟨h11S, h⟩
      have h61nN : 61 ∉ N := by simp [N, h61nS]
      have h11_in : 11 ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, (hS_pf 11 h11S).1⟩,
          Finset.mem_insert_of_mem h11S⟩
      have h61K' : 61 ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
        (by rw [he11]; decide : 61 ∣ 1 + 11 ^ n.factorization 11).trans (Finset.dvd_prod_of_mem _ h11_in)
      have hleaf61 := hf.2.2.2.2.2.2.2 61 (by decide) (by decide) h61nN h61K'
      have h43P := h43_of_11 h11S
      have hno121 : ∀ p ∈ P, p ∉ ([241, 967] : List ℕ) := by
        intro p hpP hm
        have h121 : 121 ∣ p + 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have hne43 : p ≠ 43 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have h43pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
        have hppf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1
        have he43 : n.factorization 43 = 1 :=
          simp_exp 43 h43pf (by decide) (Finset.mem_filter.mp h43P).2
        have hep : n.factorization p = 1 :=
          simp_exp p hppf (hP_prime p hpP).2 (Finset.mem_filter.mp hpP).2
        have hpair : (1 + 43 ^ n.factorization 43) * (1 + p ^ n.factorization p) ∣ 2 * n := by
          rw [← hprod, ← Finset.mul_prod_erase _ _ h43pf,
              ← Finset.mul_prod_erase (n.primeFactors.erase 43) _ (Finset.mem_erase.mpr ⟨hne43, hppf⟩),
              ← mul_assoc]
          exact dvd_mul_right _ _
        have h11_3 : 11 ^ 3 ∣ 2 * n := by
          have hd1 : 11 ∣ 1 + 43 ^ n.factorization 43 := by rw [he43]; decide
          have hd2 : 121 ∣ 1 + p ^ n.factorization p := by rw [hep, pow_one, add_comm]; exact h121
          exact (mul_dvd_mul hd1 hd2).trans hpair
        have h11_3n : 11 ^ 3 ∣ n := (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3
        have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp h11_3n
        omega
      exact ⟨hleaf61, hno121⟩
    -- Helper: if 19 ∈ S and 181 ∈ S, refute via tb_181a / tb_181b!
    have hnot_19_181 : ¬ (19 ∈ S ∧ 181 ∈ S) := by
      rintro ⟨h19S, h181S⟩
      by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
      · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
        have hsub3 : ({11, 19, 181} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h11_2.1
          · exact h19S
          · exact h181S
        have hto3 : ([11, 19, 181] : List ℕ).toFinset = {11, 19, 181} := by decide
        exact refute_with_cert (by decide) w_b_61_default ok_tab_b_61 hn h3 hn5 ha23 hsimp hS hS7 hcard
          hS_eMin (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61)
          (fun p hp _ => hno121 p hp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [11, 19, 181] (S \ {11, 19, 181}) 17 tree_tb_181b (by decide)
          (by rw [hto3]; exact Finset.disjoint_sdiff)
          (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
          (fun r hr => by
            obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
            have h11 := hS11 r hrS
            have hpr := (hS7 r hrS).1
            have hne11 : r ≠ 11 := fun h => hnot3 (by simp [h])
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
          ok_tree_tb_181b
      · have hexp11 : ∀ r ∈ S, eMin true false r ≤ n.factorization r := by
          intro r hr
          by_cases hr11 : r = 11
          · subst r
            have hev := hS_even 11 hr (Or.inl (by decide))
            have h2le := (hS_pf 11 hr).2
            have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
            change 4 ≤ n.factorization 11; omega
          · have h1 := hS_eMin r hr
            dsimp only [eMin] at h1 ⊢
            simp [hr11] at h1 ⊢; exact h1
        have hsub2 : ({19, 181} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hto2 : ([19, 181] : List ℕ).toFinset = {19, 181} := by decide
        exact refute_with_cert (by decide) w_b_default ok_tab_b hn h3 hn5 ha23 hsimp hS hS7 hcard
          hexp11 (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [19, 181] (S \ {19, 181}) 11 tree_tb_181a (by decide)
          (by rw [hto2]; exact Finset.disjoint_sdiff)
          (by rw [hto2]; exact Finset.union_sdiff_of_subset hsub2)
          (fun r hr => hS11 r (Finset.mem_sdiff.mp hr).1)
          ok_tree_tb_181a
    -- Therefore if 19 ∈ S, then 4 ≤ n.factorization 19!
    have h19_ge4 : 19 ∈ S → 4 ≤ n.factorization 19 := by
      intro h19S
      have hev := hS_even 19 h19S (Or.inr (by decide))
      have h2le := (hS_pf 19 h19S).2
      by_contra hlt
      have he19 : n.factorization 19 = 2 := by omega
      have h181pf := hsrc_mod4 h19S (by omega) (by norm_num : Nat.Prime 181) (by decide) (by decide)
      have h181S : 181 ∈ S := by
        by_contra h181nS
        have h181P : 181 ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨by decide, h181pf⟩, by simp [N, h181nS]⟩
        rcases hban7_P 181 h181P with h | h <;> norm_num at h
      exact hnot_19_181 ⟨h19S, h181S⟩
    have hexp19 : ∀ r ∈ S, eMin false true r ≤ n.factorization r := by
      intro r hr
      by_cases hr19 : r = 19
      · subst r; change 4 ≤ n.factorization 19; exact h19_ge4 hr
      · have h1 := hS_eMin r hr
        dsimp only [eMin] at h1 ⊢; simp [hr19] at h1 ⊢; exact h1
    -- Case 3 vs Case 4: split on 103 ∈ P!
    by_cases h103P : 103 ∈ P
    · -- Case 4: 103 ∈ P (so 103 ∉ S, and ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12!)
      have h103S : 103 ∉ S := fun h => (Finset.mem_filter.mp h103P).2 (Finset.mem_insert_of_mem h)
      have h13nN : 13 ∉ N := by simp [N, h13S]
      have hban13_P : ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12 := by
        intro p hp
        by_cases h103 : p = 103
        · exact Or.inl h103
        · right
          intro hm
          have h13d : 13 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
          have heq := hf.2.2.1 13 (by decide) (by decide) h13nN p hp 103 h103P h13d (by decide)
          exact h103 heq
      have hskip4 : ∀ r ∈ S, r ∉ ([13, 103] : List ℕ) := fun r hr hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact h13S hr
        · exact h103S hr
      by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
      · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
        exact refute_with_cert (by decide) w_4_61_default ok_tab_4_61 hn h3 hn5 ha23 hsimp hS hS7 hcard
          hexp19 (fun _ _ => by simp) (fun _ => hban7_P) (fun _ => hban13_P) (fun _ => hleaf61)
          (fun p hp _ => hno121 p hp) hskip4
          [11] (S.erase 11) 17 tree_t4b (List.nodup_singleton 11)
          (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
          (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11_2.1)
          (fun r hr => by
            have h11 := hS11 r (Finset.mem_of_mem_erase hr)
            have hpr := (hS7 r (Finset.mem_of_mem_erase hr)).1
            have hne11 := Finset.ne_of_mem_erase hr
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ Finset.mem_of_mem_erase hr)
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
          ok_tree_t4b
      · have hexp11_19 : ∀ r ∈ S, eMin true true r ≤ n.factorization r := by
          intro r hr
          by_cases hr11 : r = 11
          · subst r
            have hev := hS_even 11 hr (Or.inl (by decide))
            have h2le := (hS_pf 11 hr).2
            have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
            change 4 ≤ n.factorization 11; omega
          · have h1 := hexp19 r hr
            dsimp only [eMin] at h1 ⊢; simp [hr11] at h1 ⊢; exact h1
        exact refute_with_cert (by decide) w_4_default ok_tab_4 hn h3 hn5 ha23 hsimp hS hS7 hcard
          hexp11_19 (fun _ _ => by simp) (fun _ => hban7_P) (fun _ => hban13_P) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp) hskip4
          [] S 11 tree_t4a List.nodup_nil
          (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
          (by rw [List.toFinset_nil, Finset.empty_union])
          hS11 ok_tree_t4a
    · -- Case 3: 103 ∉ P
      have h103nP : ∀ p ∈ P, p ∉ ([103] : List ℕ) := fun p hp hm =>
        h103P (List.mem_singleton.mp hm ▸ hp)
      have hskip3 : ∀ r ∈ S, r ∉ ([13] : List ℕ) := fun r hr hm =>
        h13S (List.mem_singleton.mp hm ▸ hr)
      by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
      · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
        exact refute_with_cert (by decide) w_3_61_default ok_tab_3_61 hn h3 hn5 ha23 hsimp hS hS7 hcard
          hexp19 h103nP (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61)
          (fun p hp _ => hno121 p hp) hskip3
          [11] (S.erase 11) 17 tree_t3b (List.nodup_singleton 11)
          (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
          (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11_2.1)
          (fun r hr => by
            have h11 := hS11 r (Finset.mem_of_mem_erase hr)
            have hpr := (hS7 r (Finset.mem_of_mem_erase hr)).1
            have hne11 := Finset.ne_of_mem_erase hr
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ Finset.mem_of_mem_erase hr)
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
          ok_tree_t3b
      · have hexp11_19 : ∀ r ∈ S, eMin true true r ≤ n.factorization r := by
          intro r hr
          by_cases hr11 : r = 11
          · subst r
            have hev := hS_even 11 hr (Or.inl (by decide))
            have h2le := (hS_pf 11 hr).2
            have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
            change 4 ≤ n.factorization 11; omega
          · have h1 := hexp19 r hr
            dsimp only [eMin] at h1 ⊢; simp [hr11] at h1 ⊢; exact h1
        exact refute_with_cert (by decide) w_3_default ok_tab_3 hn h3 hn5 ha23 hsimp hS hS7 hcard
          hexp11_19 h103nP (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp) hskip3
          [] S 11 tree_t3a List.nodup_nil
          (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
          (by rw [List.toFinset_nil, Finset.empty_union])
          hS11 ok_tree_t3a
  · -- Case 2: 7 ∉ S and 13 ∉ P
    have h13nP : ∀ p ∈ P, p ∉ ([13] : List ℕ) := fun p hp hm =>
      h13P (List.mem_singleton.mp hm ▸ hp)
    exact refute_with_cert (by decide) w_2_default ok_tab_2 hn h3 hn5 ha23 hsimp hS hS7 hcard
      hS_eMin h13nP (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun _ _ _ => by simp) (fun _ _ => by simp)
      [] S 11 tree_t2 List.nodup_nil
      (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
      (by rw [List.toFinset_nil, Finset.empty_union])
      hS11 ok_tree_t2

end NoFiveFour

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H2 :=
  NoFiveFour.exclude_four


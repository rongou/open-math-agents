import OMAStatements.S_oeis_a026367

-- Problem: OEIS A026367, Kimberling: -1 < n*q6 - a(n) < 2 for n >= 1, q6 = (1 + sqrt 3)/2, where
-- a(n) is the least k with s(k) = n and s = A026366.
-- Statement: statements/oeis-a026367.lean (declaration OMA.S_oeis_a026367.main)
-- The proof follows the proof held for the analogous entry A026363 (A026362, morphism
-- 1 -> 101, 0 -> 11), with the morphism and the bounds changed.

/-!
A026366 is read off the fixed point x of the morphism 1 -> 110, 0 -> 11 (starting with 1),
as noted in OEIS A026367 (positions of the ones of A285431) and A026368 (positions of the
zeros): the c-th one of x (0-based position q41 c) and the c-th zero of x (position q42 c) both
carry the value c + 1, and q42 c = 2 * q41 c + c + 2, because the c-th zero is the last letter of
the q0 of the c-th one. Running the defining rule of A026366 (n = s(m) + 2m) against this
description shows s(k) = q51(k - 1), so A026367(n) = q41 (n - 1) + 1.

For the bound, give each zero q13 1 + sqrt(3) and each one q13 -1. Substitution
multiplies the q13 of a full q2 by 1 - sqrt(3). The q13 z of the prefix in front of a
one stays in [-7/2, 33/10], and in front of a zero in [-9/2, 3/5] (these intervals are mapped
into themselves by the letters of the images). With k = q41 (n - 1) and D = n*q6 - a(n) one has
(1 + sqrt 3) * D = 1 - z, which gives -1 < D < 2.
-/

namespace A026367Proof

open OMA.S_oeis_a026367

private def q0 (b : Bool) : List Bool :=
  if b then [true, true, false] else [true, true]

private def q1 (w : List Bool) : List Bool := w.flatMap q0

private def q2 (m : ℕ) : List Bool := (q1^[m]) [true]

private def q3 (k : ℕ) : Bool := (q2 (k + 1)).getD k true

private theorem q4 (b : Bool) (w : List Bool) :
    q1 (b :: w) = q0 b ++ q1 w := rfl

private theorem q5 (u v : List Bool) :
    q1 (u ++ v) = q1 u ++ q1 v := by
  simp [q1, List.flatMap_append]

private noncomputable def q6 : ℝ := Real.sqrt 3

private noncomputable def q7 : ℝ := 1 - q6

private theorem q8 : q6 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem q9 : 173 / 100 < q6 := by
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem q10 : q6 < 17325 / 10000 := by
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem q11 : 1 < q6 := by
  have := q9
  linarith

private theorem q12 : q7 ≤ 0 := by
  have := q11
  unfold q7
  linarith

private noncomputable def q13 (b : Bool) : ℝ := if b then -1 else 1 + q6

private noncomputable def q14 (w : List Bool) : ℝ := (w.map q13).sum

private theorem q15 (u v : List Bool) : q14 (u ++ v) = q14 u + q14 v := by
  simp [q14]

private theorem q16 (b : Bool) : q14 (q0 b) = q7 * q13 b := by
  cases b <;> simp [q0, q14, q13, q7] <;> nlinarith [q8]

private theorem q17 (w : List Bool) : q14 (q1 w) = q7 * q14 w := by
  induction w with
  | nil => simp [q1, q14]
  | cons b w ih =>
      rw [q4, q15, q16, ih]
      change q7 * q13 b + q7 * q14 w = q7 * (q13 b + q14 w)
      rw [mul_add]

private def q18 : Bool → ℝ → Prop
  | true, z => -(7 / 2) ≤ z ∧ z ≤ 33 / 10
  | false, z => -(9 / 2) ≤ z ∧ z ≤ 3 / 5

private theorem q19 (c b : Bool) (u v : List Bool) (h : q0 c = u ++ b :: v) :
    (b = true ∧ q14 u = 0) ∨
    (b = true ∧ q14 u = -1) ∨
    (c = true ∧ b = false ∧ q14 u = -2) := by
  rcases u with _ | ⟨a, _ | ⟨d, _ | ⟨e, u⟩⟩⟩ <;>
    cases c <;> cases b <;> simp_all [q0, q14, q13]
  norm_num

private theorem q20 (c b : Bool) (u v : List Bool) (h : q0 c = u ++ b :: v)
    {z : ℝ} (hb : q18 c z) : q18 b (q7 * z + q14 u) := by
  have e3 : q7 = 1 - q6 := rfl
  have hr₁ := q9
  have hr₂ := q10
  have hd := q12
  rcases q19 c b u v h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, rfl, hs⟩
  · rw [hs]
    cases c <;> simp only [q18] at hb ⊢
    all_goals
      have l1 := mul_le_mul_of_nonpos_left hb.2 hd
      have l2 := mul_le_mul_of_nonpos_left hb.1 hd
      constructor <;> linarith
  · rw [hs]
    cases c <;> simp only [q18] at hb ⊢
    all_goals
      have l1 := mul_le_mul_of_nonpos_left hb.2 hd
      have l2 := mul_le_mul_of_nonpos_left hb.1 hd
      constructor <;> linarith
  · rw [hs]
    simp only [q18] at hb ⊢
    have l1 := mul_le_mul_of_nonpos_left hb.2 hd
    have l2 := mul_le_mul_of_nonpos_left hb.1 hd
    constructor <;> linarith

/-- Locate a letter of the substituted q2 in the q0 of one source letter. -/
private theorem q21 (w u v : List Bool) (b : Bool)
    (h : q1 w = u ++ b :: v) :
    ∃ p c s q t, w = p ++ c :: s ∧ q0 c = q ++ b :: t ∧ u = q1 p ++ q := by
  induction w generalizing u v with
  | nil => simp [q1] at h
  | cons c w ih =>
      rw [q4] at h
      rcases List.append_eq_append_iff.mp h with ⟨rem, hu, hw⟩ | ⟨rem, hc, hr⟩
      · obtain ⟨p, d, s, q, t, hp, hd, hq⟩ := ih rem v hw
        refine ⟨c :: p, d, s, q, t, ?_, hd, ?_⟩
        · exact congrArg (List.cons c) hp
        · rw [hu, hq, q4, List.append_assoc]
      · cases rem with
        | nil =>
            obtain ⟨p, d, s, q, t, hp, hd, hq⟩ := ih [] v (by simpa using hr.symm)
            refine ⟨c :: p, d, s, q, t, congrArg (List.cons c) hp, hd, ?_⟩
            rw [q4, List.append_assoc, ← hq]
            simpa using hc.symm
        | cons e rem =>
            have he : b = e := (List.cons.inj hr).1
            subst e
            exact ⟨[], c, w, u, rem, rfl, hc, rfl⟩

private theorem q22 (m : ℕ) : q2 (m + 1) = q1 (q2 m) :=
  Function.iterate_succ_apply' _ _ _

private theorem q23 (m : ℕ) (u v : List Bool) (b : Bool)
    (h : q2 m = u ++ b :: v) : q18 b (q14 u) := by
  induction m generalizing u v b with
  | zero =>
      change [true] = u ++ b :: v at h
      have hl := congrArg List.length h
      have hu : u = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
      subst u
      have hb : b = true := (List.cons.inj h).1.symm
      subst b
      simp only [q18, q14, List.map_nil, List.sum_nil]
      norm_num
  | succ m ih =>
      rw [q22] at h
      obtain ⟨p, c, s, q, t, hp, hc, hq⟩ := q21 (q2 m) u v b h
      rw [hq, q15, q17]
      exact q20 c b q t hc (ih p s c hp)

private theorem q24 {u v : List Bool} (h : u <+: v) :
    q1 u <+: q1 v := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨q1 w, (q5 _ _).symm⟩

private theorem q25 (m : ℕ) : q2 m <+: q2 (m + 1) := by
  induction m with
  | zero => exact ⟨[true, false], rfl⟩
  | succ m ih =>
      rw [q22 (m + 1), q22 m]
      exact q24 (by simpa only [q22 m] using ih)

private theorem q26 {m n : ℕ} (h : m ≤ n) : q2 m <+: q2 n := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih => exact ih.trans (q25 _)

private theorem q27 (v : List Bool) : 2 * v.length ≤ (q1 v).length := by
  induction v with
  | nil => simp [q1]
  | cons b v ih =>
      rw [q4, List.length_append]
      cases b <;> simp [q0] <;> omega

private theorem q28 (m : ℕ) : m + 1 ≤ (q2 m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
      have h := q27 (q2 m)
      rw [q22]
      omega

private theorem q29 {u v : List Bool} (hp : u <+: v) {k : ℕ}
    (hk : k < u.length) : u.getD k true = v.getD k true := by
  simpa only [List.getElem_eq_getD true] using hp.getElem hk

private theorem q30 (m k : ℕ) (hk : k < (q2 m).length) :
    (q2 m).getD k true = q3 k := by
  change (q2 m).getD k true = (q2 (k + 1)).getD k true
  rcases le_total m (k + 1) with h | h
  · exact q29 (q26 h) hk
  · exact (q29 (q26 h) (by have := q28 (k + 1); omega)).symm

private theorem q31 (m : ℕ) :
    ∃ u t, q2 (m + 1) = u ++ true :: t ∧ t.length ≤ 1 := by
  rcases List.eq_nil_or_concat (q2 m) with h | ⟨p, b, hp⟩
  · have := q28 m
    rw [h] at this
    simp at this
  · rw [q22, hp, List.concat_eq_append, q5]
    cases b
    · exact ⟨q1 p ++ [true], [], by simp [q1, q0], by simp⟩
    · exact ⟨q1 p ++ [true], [false], by simp [q1, q0], by simp⟩

private abbrev q32 (k : ℕ) : Prop := q3 k = false

private abbrev q33 (k : ℕ) : Prop := q3 k = true

private theorem q34 : (Set.ofPred q32).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨u, t, hu, ht⟩ := q31 (n + 1)
  have hw : q2 (n + 1 + 1 + 1) = q1 u ++ true :: true :: false :: q1 t := by
    rw [q22, hu, q5, q4]
    rfl
  have hu2 : 2 * u.length ≤ (q1 u).length := q27 u
  have hlu := q28 (n + 1 + 1)
  have hl : (q2 (n + 1 + 1)).length = u.length + 1 + t.length := by
    rw [hu]
    simp
    omega
  have hlen : (q1 u).length + 2 < (q2 (n + 1 + 1 + 1)).length := by
    rw [hw]
    simp
  have hget : (q2 (n + 1 + 1 + 1)).getD ((q1 u).length + 2) true = false := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  exact ⟨(q1 u).length + 2, (q30 _ _ hlen).symm.trans hget, by omega⟩

private theorem q35 : (Set.ofPred q33).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨u, t, hu, ht⟩ := q31 (n + 1)
  have hlarge := q28 (n + 1 + 1)
  have hl : (q2 (n + 1 + 1)).length = u.length + 1 + t.length := by
    rw [hu]
    simp
    omega
  have hget : (q2 (n + 1 + 1)).getD u.length true = true := by
    rw [hu]
    simp
  exact ⟨u.length, (q30 _ _ (by omega)).symm.trans hget, by omega⟩

private theorem q36 (m k : ℕ) (hk : k ≤ (q2 m).length) :
    q14 ((q2 m).take k) = (Nat.count q32 k : ℝ) * (2 + q6) - (k : ℝ) := by
  induction k with
  | zero => simp [q14]
  | succ k ih =>
      have hlt : k < (q2 m).length := by omega
      have hget : (q2 m)[k] = q3 k :=
        (List.getElem_eq_getD true).trans (q30 m k hlt)
      rw [List.take_succ_eq_append_getElem hlt, q15, ih (by omega),
        hget, Nat.count_succ]
      by_cases h : q32 k
      · rw [if_pos h, show q3 k = false from h]
        simp [q14, q13, Nat.cast_add]
        ring
      · have ht : q3 k = true := by
          cases he : q3 k
          · exact (h he).elim
          · rfl
        rw [if_neg h, ht]
        simp [q14, q13, Nat.cast_add]
        ring

private theorem q37 (m k : ℕ) (b : Bool) (hk : k ≤ (q2 m).length) :
    ((q2 m).take k).count b = Nat.count (fun i => q3 i = b) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hlt : k < (q2 m).length := by omega
      have hget : (q2 m)[k] = q3 k :=
        (List.getElem_eq_getD true).trans (q30 m k hlt)
      rw [List.take_succ_eq_append_getElem hlt, List.count_append, ih (by omega),
        hget, Nat.count_succ]
      by_cases h : q3 k = b
      · simp [h]
      · simp [h]

private theorem q38 (k : ℕ) : Nat.count q32 k + Nat.count q33 k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases h : q3 k = true <;> simp [q32, q33, h] <;> omega

private theorem q39 (u : List Bool) :
    (q1 u).length = 2 * u.length + u.count true := by
  induction u with
  | nil => simp [q1]
  | cons b u ih =>
      rw [q4, List.length_append, ih]
      cases b <;> simp [q0] <;> omega

private theorem q40 (u : List Bool) :
    (q1 u).count false = u.count true := by
  induction u with
  | nil => simp [q1]
  | cons b u ih =>
      rw [q4, List.count_append, ih]
      cases b <;> simp [q0] <;> omega

/-- Position of the `c`-th one (0-based count and position). -/
private noncomputable def q41 (c : ℕ) : ℕ := Nat.nth q33 c

/-- Position of the `c`-th zero (0-based count and position). -/
private noncomputable def q42 (c : ℕ) : ℕ := Nat.nth q32 c

private theorem q43 (c : ℕ) : q3 (q41 c) = true :=
  Nat.nth_mem_of_infinite q35 c

private theorem q44 (c : ℕ) : q3 (q42 c) = false :=
  Nat.nth_mem_of_infinite q34 c

private theorem q45 (c : ℕ) : Nat.count q33 (q41 c) = c :=
  Nat.count_nth_of_infinite q35 c

private theorem q46 (c : ℕ) : Nat.count q32 (q42 c) = c :=
  Nat.count_nth_of_infinite q34 c

private theorem q47 {c d : ℕ} (h : q42 c = q42 d) : c = d :=
  (Nat.nth_strictMono q34).injective h

private theorem q48 : StrictMono q41 := Nat.nth_strictMono q35

/-- The `c`-th zero is the last letter of the q0 of the `c`-th one. -/
private theorem q49 (c : ℕ) : q42 c = 2 * q41 c + c + 2 := by
  set j := q41 c with hj
  have hjt : q3 j = true := q43 c
  have hjc : Nat.count q33 j = c := q45 c
  have hlen : j < (q2 (j + 1)).length := by
    have := q28 (j + 1)
    omega
  set rest := (q2 (j + 1)).drop (j + 1) with hrest
  set u := (q2 (j + 1)).take j with hu
  have hget : (q2 (j + 1))[j] = true :=
    (List.getElem_eq_getD true).trans ((q30 _ j hlen).trans hjt)
  have hsplit : q2 (j + 1) = u ++ true :: rest := by
    have h := (List.take_append_drop j (q2 (j + 1))).symm
    rwa [List.drop_eq_getElem_cons hlen, hget] at h
  have hu_len : u.length = j := by
    rw [hu, List.length_take]
    omega
  have hu_cnt : u.count true = c := by
    rw [hu, q37 _ _ _ hlen.le]
    exact hjc
  have hw : q2 (j + 2) = q1 u ++ true :: true :: false :: q1 rest := by
    rw [show j + 2 = (j + 1) + 1 from rfl, q22, hsplit, q5, q4]
    rfl
  have hmlen : (q1 u).length = 2 * j + c := by
    rw [q39, hu_len, hu_cnt]
  have hp_lt : (q1 u).length + 2 < (q2 (j + 2)).length := by
    rw [hw, List.length_append]
    simp
  have hpget : (q2 (j + 2)).getD ((q1 u).length + 2) true = false := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  have hpz : q3 ((q1 u).length + 2) = false :=
    (q30 _ _ hp_lt).symm.trans hpget
  have htake : (q2 (j + 2)).take ((q1 u).length + 2) = q1 u ++ [true, true] := by
    rw [hw, List.take_append]
    simp
  have hpc : Nat.count q32 ((q1 u).length + 2) = c := by
    have h := q37 (j + 2) ((q1 u).length + 2) false hp_lt.le
    rw [htake, List.count_append, q40, hu_cnt] at h
    simp at h
    exact h.symm
  have hn : q42 c = (q1 u).length + 2 := by
    change Nat.nth q32 c = _
    rw [← hpc]
    exact Nat.nth_count hpz
  rw [hn, hmlen]

private theorem q50 (c : ℕ) : q41 c < q42 c := by
  rw [q49]
  omega

/-- The value carried by position `k`: one more than the number of earlier equal letters. -/
private noncomputable def q51 (k : ℕ) : ℕ :=
  (if q3 k = true then Nat.count q33 k else Nat.count q32 k) + 1

private theorem q52 (c : ℕ) : q51 (q41 c) = c + 1 := by
  unfold q51
  rw [if_pos (q43 c), q45]

private theorem q53 (c : ℕ) : q51 (q42 c) = c + 1 := by
  unfold q51
  rw [if_neg (by rw [q44 c]; decide), q46]

private theorem q54 (k : ℕ) :
    ∃ c, q51 k = c + 1 ∧ ((k = q41 c ∧ q3 k = true) ∨ (k = q42 c ∧ q3 k = false)) := by
  cases h : q3 k
  · refine ⟨Nat.count q32 k, ?_, Or.inr ⟨(Nat.nth_count (p := q32) h).symm, rfl⟩⟩
    unfold q51
    rw [if_neg (by rw [h]; decide)]
  · refine ⟨Nat.count q33 k, ?_, Or.inl ⟨(Nat.nth_count (p := q33) h).symm, rfl⟩⟩
    unfold q51
    rw [if_pos h]

private theorem q55 (k c : ℕ) : q51 k = c + 1 ↔ k = q41 c ∨ k = q42 c := by
  constructor
  · intro h
    obtain ⟨d, hd, hk⟩ := q54 k
    have hcd : d = c := by omega
    subst hcd
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · rw [h, q52]
    · rw [h, q53]

private noncomputable def q56 (n : ℕ) : List ℕ := (List.range n).map q51

private theorem q57 (n : ℕ) : q56 (n + 1) = q56 n ++ [q51 n] := by
  simp [q56, List.range_succ]

private theorem q58 (n : ℕ) : (q56 n).length = n := by
  simp [q56]

private theorem q59 {n i : ℕ} (hi : i < n) : (q56 n).getD i 0 = q51 i := by
  simp [q56, List.getD_eq_getElem?_getD, hi]

private theorem q60 (n c : ℕ) :
    (q56 n).count (c + 1) = (if q41 c < n then 1 else 0) + (if q42 c < n then 1 else 0) := by
  induction n with
  | zero => simp [q56]
  | succ n ih =>
      rw [q57, List.count_append, ih]
      have hFG := q50 c
      have hiff := q55 n c
      by_cases h1 : n = q41 c
      · have ht : q51 n = c + 1 := hiff.2 (Or.inl h1)
        simp only [ht, List.count_singleton_self]
        split_ifs <;> omega
      · by_cases h2 : n = q42 c
        · have ht : q51 n = c + 1 := hiff.2 (Or.inr h2)
          simp only [ht, List.count_singleton_self]
          split_ifs <;> omega
        · have ht : q51 n ≠ c + 1 := fun h => (hiff.1 h).elim h1 h2
          rw [List.count_singleton]
          simp only [beq_iff_eq, ht, if_false]
          split_ifs <;> omega

/-- The only way the first branch of the rule can fire at index `n + 1`. -/
private theorem q61 {n m : ℕ}
    (h : 1 ≤ m ∧ m ≤ (q56 n).length ∧ (q56 n).count ((q56 n).getD (m - 1) 0) = 1 ∧
      (q56 n).length + 1 = (q56 n).getD (m - 1) 0 + 2 * m) :
    ∃ c, m - 1 = q41 c ∧ n = q42 c ∧ q51 (m - 1) = c + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [q58] at h2 h4
  rw [q59 (by omega)] at h3 h4
  obtain ⟨c, hc, hk⟩ := q54 (m - 1)
  rw [hc, q60] at h3
  rw [hc] at h4
  have hFG := q50 c
  rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
  · refine ⟨c, hk, ?_, hc⟩
    rw [q49, ← hk]
    omega
  · exfalso
    split_ifs at h3 <;> omega

private theorem q62 (n : ℕ) : nextTerm (q56 n) = q51 n := by
  classical
  obtain ⟨c, hc, hk⟩ := q54 n
  have hFG := q50 c
  rcases hk with ⟨hk, hkt⟩ | ⟨hk, hkf⟩
  · -- a one: the second branch, the least positive value not seen yet
    have hno : ¬ ∃ m, 1 ≤ m ∧ m ≤ (q56 n).length ∧ (q56 n).count ((q56 n).getD (m - 1) 0) = 1 ∧
        (q56 n).length + 1 = (q56 n).getD (m - 1) 0 + 2 * m := by
      rintro ⟨m, hm⟩
      obtain ⟨d, _, hd, _⟩ := q61 hm
      have := q44 d
      rw [← hd, hkt] at this
      exact Bool.noConfusion this
    have hnot : c + 1 ∉ q56 n := by
      rw [← List.count_eq_zero, q60]
      split_ifs <;> omega
    have hex : ∃ x, 0 < x ∧ x ∉ q56 n := ⟨c + 1, by omega, hnot⟩
    unfold nextTerm
    rw [dif_neg hno, dif_pos hex, hc]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, hnot⟩, ?_⟩
    rintro x hx ⟨hx0, hxn⟩
    apply hxn
    obtain ⟨d, rfl⟩ : ∃ d, x = d + 1 := ⟨x - 1, by omega⟩
    rw [← List.count_pos_iff, q60]
    have hlt : q41 d < q41 c := q48 (by omega)
    split_ifs <;> omega
  · -- a zero: the first branch, repeating the value of the matching one
    have hyes : ∃ m, 1 ≤ m ∧ m ≤ (q56 n).length ∧ (q56 n).count ((q56 n).getD (m - 1) 0) = 1 ∧
        (q56 n).length + 1 = (q56 n).getD (m - 1) 0 + 2 * m := by
      refine ⟨q41 c + 1, by omega, ?_, ?_, ?_⟩
      · rw [q58]
        omega
      · rw [Nat.add_sub_cancel, q59 (by omega), q52, q60]
        split_ifs <;> omega
      · rw [Nat.add_sub_cancel, q59 (by omega), q52, q58, hk, q49]
        omega
    unfold nextTerm
    rw [dif_pos hyes]
    obtain ⟨d, hd1, hd2, hd3⟩ := q61 (Nat.find_spec hyes)
    have hdc : d = c := q47 (hd2.symm.trans hk)
    subst hdc
    have hlt : Nat.find hyes - 1 < n := by
      have h2 := (Nat.find_spec hyes).2.1
      have h3 : (q56 n).length = n := q58 n
      omega
    rw [q59 hlt, hd3, hc]

private theorem q63 (n : ℕ) : terms n = q56 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [terms, ih, q62, q57]

private theorem q64 {k : ℕ} (hk : 1 ≤ k) : s k = q51 (k - 1) := by
  unfold s
  rw [q63, q59 (by omega)]

private theorem q65 {n : ℕ} (hn : 1 ≤ n) : a n = q41 (n - 1) + 1 := by
  have hmem : q41 (n - 1) + 1 ∈ {k : ℕ | 1 ≤ k ∧ s k = n} := by
    refine ⟨by omega, ?_⟩
    rw [q64 (by omega), Nat.add_sub_cancel, q52]
    omega
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hk1, hk2⟩
  rw [q64 hk1] at hk2
  have h := (q55 (k - 1) (n - 1)).1 (by omega)
  have hFG := q50 (n - 1)
  rcases h with h | h <;> omega

end A026367Proof

open A026367Proof OMA.S_oeis_a026367 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026367.main := by
  intro n hn
  set k := q41 (n - 1) with hkdef
  have hkt : q3 k = true := q43 (n - 1)
  have hko : Nat.count q33 k = n - 1 := q45 (n - 1)
  have hsplit_cnt := q38 k
  have hk : k < (q2 (k + 1)).length := by
    have h := q28 (k + 1)
    omega
  have hget : (q2 (k + 1))[k] = true := by
    exact (List.getElem_eq_getD true).trans ((q30 _ k hk).trans hkt)
  have hsplit : q2 (k + 1) = (q2 (k + 1)).take k ++ true :: (q2 (k + 1)).drop (k + 1) := by
    have h := (List.take_append_drop k (q2 (k + 1))).symm
    rwa [List.drop_eq_getElem_cons hk, hget] at h
  have hb := q23 (k + 1) _ _ true hsplit
  simp only [q18] at hb
  rw [q36 (k + 1) k hk.le] at hb
  have hz : (Nat.count q32 k : ℝ) + (n : ℝ) - 1 = (k : ℝ) := by
    have h : Nat.count q32 k + n = k + 1 := by omega
    have h' : ((Nat.count q32 k + n : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  rw [q65 hn]
  push_cast
  have hr1 := q11
  have hr2 := q8
  change -1 < (n : ℝ) * ((1 + q6) / 2) - ((k : ℝ) + 1) ∧
    (n : ℝ) * ((1 + q6) / 2) - ((k : ℝ) + 1) < 2
  set z : ℝ := (Nat.count q32 k : ℝ)
  set D : ℝ := (n : ℝ) * ((1 + q6) / 2) - ((k : ℝ) + 1) with hD
  have hkey : (1 + q6) * D = 1 - (z * (2 + q6) - k) := by
    rw [hD]
    linear_combination ((n : ℝ) / 2) * hr2 + (2 + q6) * hz
  have hr3 := q9
  have hpos : (0 : ℝ) ≤ 1 + q6 := by linarith
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 + q6) * D ≤ (1 + q6) * (-1) := mul_le_mul_of_nonneg_left hc hpos
    linarith [hb.1, hb.2]
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 + q6) * 2 ≤ (1 + q6) * D := mul_le_mul_of_nonneg_left hc hpos
    linarith [hb.1, hb.2]

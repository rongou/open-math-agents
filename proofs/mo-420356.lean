import OMAStatements.S_mo_420356
import Mathlib

namespace OMA.P_mo_420356

open OMA.S_mo_420356
open OMA.S_mo_420356.RecursiveRunoff

/-! ### Part 2: Eventual periodicity and universal bound `B n` -/

private def ValidTable {n : ℕ} (f : Table n) : Prop :=
  ∀ S : Menu n, S.Nonempty → ∃ i ∈ S, f S = some i

private lemma find?_finRange_mem {n : ℕ} {p : Fin n → Bool} {i : Fin n}
    (h : (List.finRange n).find? p = some i) : p i = true :=
  (List.find?_eq_some_iff_append.mp h).1

private lemma extreme_mem {n : ℕ} {α : Type*} [LinearOrder α] (largest : Bool)
    (score : Scores n α) (S : Menu n) {i : Fin n}
    (h : extreme largest score S = some i) : i ∈ S := by
  have hp := find?_finRange_mem h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1

private lemma uniqueExtrema_valid {n : ℕ} {p : Ranking n → ℝ} (hu : UniqueExtrema p) :
    ValidTable (initial (profileScores p)).1 ∧ ValidTable (initial (profileScores p)).2 := by
  constructor
  · intro S hS
    have hsome := (hu S hS).1
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨i, extreme_mem true (profileScores p) S hi, hi⟩
  · intro S hS
    have hsome := (hu S hS).2
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨i, extreme_mem false (profileScores p) S hi, hi⟩

private lemma find?_mem_of_nonempty {n : ℕ} {S : Menu n} (hS : S.Nonempty) :
    ∃ i ∈ S, (List.finRange n).find? (fun i => decide (i ∈ S)) = some i := by
  obtain ⟨a, ha⟩ := hS
  have hex : ∃ i ∈ List.finRange n, decide (i ∈ S) = true :=
    ⟨a, List.mem_finRange a, decide_eq_true ha⟩
  have hsome : ((List.finRange n).find? (fun i => decide (i ∈ S))).isSome = true :=
    List.find?_isSome.mpr hex
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, decide_eq_true_eq.mp (find?_finRange_mem hi), hi⟩

private lemma survivorAux_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ∀ (k : ℕ) (S : Menu n), S.Nonempty → S.card ≤ k + 1 →
      ∃ i ∈ S, survivorAux f k S = some i := by
  intro k
  induction k with
  | zero =>
    intro S hS hcard
    have h1 : S.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hS)
    simp only [survivorAux, h1, ↓reduceIte]
    exact find?_mem_of_nonempty hS
  | succ k ih =>
    intro S hS hcard
    simp only [survivorAux]
    by_cases h1 : S.card = 1
    · rw [if_pos h1]
      exact find?_mem_of_nonempty hS
    · rw [if_neg h1]
      obtain ⟨j, hjS, hfj⟩ := hf S hS
      rw [hfj]
      dsimp only
      rw [if_pos hjS]
      have hcard_ge2 : 2 ≤ S.card := by
        have := Finset.one_le_card.mpr hS
        omega
      have herase_card : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
      have herase_ne : (S.erase j).Nonempty := Finset.card_pos.mp (by omega)
      have herase_le : (S.erase j).card ≤ k + 1 := by omega
      obtain ⟨i, hi, hres⟩ := ih (S.erase j) herase_ne herase_le
      exact ⟨i, Finset.mem_of_mem_erase hi, hres⟩

private lemma survivor_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ValidTable (survivor f) := by
  intro S hS
  apply survivorAux_valid hf n S hS
  have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
  simp only [Fintype.card_fin] at hle
  omega

private lemma evolve_valid {n : ℕ} {x : State n} (hx : ValidTable x.1 ∧ ValidTable x.2) :
    ∀ k : ℕ, ValidTable (evolve x k).1 ∧ ValidTable (evolve x k).2 := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    simp only [evolve, step]
    exact ⟨survivor_valid ih.2, survivor_valid ih.1⟩

private lemma evolve_periodic {n : ℕ} (x : State n) {a d : ℕ}
    (h : evolve x (a + d) = evolve x a) :
    ∀ k : ℕ, evolve x (a + k + d) = evolve x (a + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 : a + (k + 1) + d = (a + k + d) + 1 := by omega
    have h2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, h2, evolve, evolve, ih]

private lemma clause2_proof :
    ∃ B : ℕ → ℕ, ∀ (n : ℕ), 0 < n →
      ∀ p : Ranking n → ℝ, Simplex p → UniqueExtrema p →
        (∀ k, (result p k).isSome = true) ∧
        ∃ a d : ℕ, 0 < d ∧ a + d ≤ B n ∧ ∀ k, result p (a + k + d) = result p (a + k) := by
  refine ⟨fun n => Fintype.card (State n), fun n hn p _ hu => ?_⟩
  set x := initial (profileScores p)
  have hval := evolve_valid (uniqueExtrema_valid hu)
  constructor
  · intro k
    have huniv : (Finset.univ : Menu n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := (hval k).1 Finset.univ huniv
    change ((evolve x k).1 Finset.univ).isSome = true
    rw [hi]; rfl
  · let f : Fin (Fintype.card (State n) + 1) → State n := fun k => evolve x k.val
    have hlt : Fintype.card (State n) < Fintype.card (Fin (Fintype.card (State n) + 1)) := by
      simp
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt_uv | hlt_vu
    · refine ⟨u.val, v.val - u.val, by omega, by dsimp only; have := v.isLt; omega, fun k => ?_⟩
      have hper := evolve_periodic x (a := u.val) (d := v.val - u.val)
        (by rw [show u.val + (v.val - u.val) = v.val by omega]; exact heq.symm) k
      simp only [result, winner, x, hper]
    · refine ⟨v.val, u.val - v.val, by omega, by dsimp only; have := u.isLt; omega, fun k => ?_⟩
      have hper := evolve_periodic x (a := v.val) (d := u.val - v.val)
        (by rw [show v.val + (u.val - v.val) = u.val by omega]; exact heq) k
      simp only [result, winner, x, hper]

/-! ### Part 1: Explicit 5-candidate FourPhases profile avoiding countable hyperplanes -/

private def b0 : List (Fin 5) := [3, 0, 2, 1, 4]
private def b1 : List (Fin 5) := [1, 2, 4, 3, 0]
private def b2 : List (Fin 5) := [0, 4, 3, 1, 2]
private def b3 : List (Fin 5) := [3, 1, 2, 0, 4]
private def b4 : List (Fin 5) := [0, 1, 4, 3, 2]
private def b5 : List (Fin 5) := [2, 1, 3, 4, 0]
private def b6 : List (Fin 5) := [4, 2, 1, 3, 0]
private def b7 : List (Fin 5) := [4, 2, 0, 1, 3]
private def b8 : List (Fin 5) := [0, 3, 1, 4, 2]

private def ballotList : List (List (Fin 5) × ℕ) :=
  [(b0, 388), (b1, 154), (b2, 209), (b3, 33), (b4, 134),
   (b5, 266), (b6, 179), (b7, 379), (b8, 237)]

private def w0 (l : List (Fin 5)) : ℕ :=
  if l = b0 then 388
  else if l = b1 then 154
  else if l = b2 then 209
  else if l = b3 then 33
  else if l = b4 then 134
  else if l = b5 then 266
  else if l = b6 then 179
  else if l = b7 then 379
  else if l = b8 then 237
  else 0

private def intScore : Scores 5 ℕ :=
  fun S i =>
    (ballotList.map (fun bw => if firstOn bw.1 S = some i then bw.2 else 0)).sum

private lemma mem_perms5 {l : List (Fin 5)}
    (h : ∀ a : Fin 5, l.count a = (List.finRange 5).count a) :
    l ∈ (List.finRange 5).permutations.toFinset :=
  List.mem_toFinset.mpr (List.mem_permutations.mpr (List.perm_iff_count.mpr h))

private lemma b0_mem : b0 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b1_mem : b1 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b2_mem : b2 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b3_mem : b3 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b4_mem : b4 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b5_mem : b5 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b6_mem : b6 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b7_mem : b7 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)
private lemma b8_mem : b8 ∈ (List.finRange 5).permutations.toFinset := mem_perms5 (by decide)

private def r0 : Ranking 5 := ⟨b0, b0_mem⟩
private def r1 : Ranking 5 := ⟨b1, b1_mem⟩
private def r2 : Ranking 5 := ⟨b2, b2_mem⟩
private def r3 : Ranking 5 := ⟨b3, b3_mem⟩
private def r4 : Ranking 5 := ⟨b4, b4_mem⟩
private def r5 : Ranking 5 := ⟨b5, b5_mem⟩
private def r6 : Ranking 5 := ⟨b6, b6_mem⟩
private def r7 : Ranking 5 := ⟨b7, b7_mem⟩
private def r8 : Ranking 5 := ⟨b8, b8_mem⟩

private lemma sum_w0_eq (g : List (Fin 5) → ℝ) :
    (∑ r : Ranking 5, g r.val * (w0 r.val : ℝ)) =
      (ballotList.map (fun bw => g bw.1 * (bw.2 : ℝ))).sum := by
  let S9 : Finset (Ranking 5) := {r0, r1, r2, r3, r4, r5, r6, r7, r8}
  have hsub : (∑ r : Ranking 5, g r.val * (w0 r.val : ℝ)) =
      ∑ r ∈ S9, g r.val * (w0 r.val : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S9) ?_
    intro r _ hr
    have hne : r.val ≠ b0 ∧ r.val ≠ b1 ∧ r.val ≠ b2 ∧ r.val ≠ b3 ∧ r.val ≠ b4 ∧
        r.val ≠ b5 ∧ r.val ≠ b6 ∧ r.val ≠ b7 ∧ r.val ≠ b8 := by
      simp only [S9, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨fun h => hr.1 (Subtype.ext h),
             fun h => hr.2.1 (Subtype.ext h),
             fun h => hr.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.2.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.2.2.2.2.1 (Subtype.ext h),
             fun h => hr.2.2.2.2.2.2.2.2 (Subtype.ext h)⟩
    have hw : w0 r.val = 0 := by
      simp [w0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2]
    rw [hw, Nat.cast_zero, mul_zero]
  rw [hsub]
  have h0 : r0 ∉ ({r1, r2, r3, r4, r5, r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h1 : r1 ∉ ({r2, r3, r4, r5, r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h2 : r2 ∉ ({r3, r4, r5, r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h3 : r3 ∉ ({r4, r5, r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h4 : r4 ∉ ({r5, r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h5 : r5 ∉ ({r6, r7, r8} : Finset (Ranking 5)) := by decide
  have h6 : r6 ∉ ({r7, r8} : Finset (Ranking 5)) := by decide
  have h7 : r7 ∉ ({r8} : Finset (Ranking 5)) := by decide
  have hw0 : w0 b0 = 388 := by decide
  have hw1 : w0 b1 = 154 := by decide
  have hw2 : w0 b2 = 209 := by decide
  have hw3 : w0 b3 = 33 := by decide
  have hw4 : w0 b4 = 134 := by decide
  have hw5 : w0 b5 = 266 := by decide
  have hw6 : w0 b6 = 179 := by decide
  have hw7 : w0 b7 = 379 := by decide
  have hw8 : w0 b8 = 237 := by decide
  dsimp only [S9]
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_insert h5,
    Finset.sum_insert h6, Finset.sum_insert h7, Finset.sum_singleton]
  change g b0 * (w0 b0 : ℝ) + (g b1 * (w0 b1 : ℝ) + (g b2 * (w0 b2 : ℝ) +
    (g b3 * (w0 b3 : ℝ) + (g b4 * (w0 b4 : ℝ) + (g b5 * (w0 b5 : ℝ) +
    (g b6 * (w0 b6 : ℝ) + (g b7 * (w0 b7 : ℝ) + g b8 * (w0 b8 : ℝ)))))))) = _
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
  simp only [ballotList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma intScore_eq_sum (S : Menu 5) (i : Fin 5) :
    (intScore S i : ℝ) =
      ∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * (w0 r.val : ℝ) := by
  rw [sum_w0_eq (fun l => if firstOn l S = some i then (1 : ℝ) else 0)]
  have hterm : ∀ (l : List (Fin 5)) (w : ℕ),
      ((if firstOn l S = some i then w else 0 : ℕ) : ℝ) =
        (if firstOn l S = some i then (1 : ℝ) else 0) * (w : ℝ) := by
    intro l w; split_ifs <;> simp
  simp only [intScore, ballotList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_add, Nat.cast_zero, add_zero, hterm]

private def toMask (S : Menu 5) : ℕ :=
  (if (0 : Fin 5) ∈ S then 1 else 0) +
  (if (1 : Fin 5) ∈ S then 2 else 0) +
  (if (2 : Fin 5) ∈ S then 4 else 0) +
  (if (3 : Fin 5) ∈ S then 8 else 0) +
  (if (4 : Fin 5) ∈ S then 16 else 0)

private def entry (v : ℕ) : Option (Fin 5) :=
  match v with
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | _ => none

private def ofNat (m : ℕ) : Table 5 :=
  fun S => entry ((m >>> (3 * toMask S)) &&& 7)

private def tabA0 : ℕ := 0x34d36d34d28d71c2a42db288
private def tabB0 : ℕ := 0x4db48c49b56d4a390c48b488
private def tabA1 : ℕ := 0xb6db6d34d28d71c2a46db288
private def tabB1 : ℕ := 0x49b90c49bb6d88b90c48b488
private def tabA2 : ℕ := 0xb6d2ad34d28d7242a46db288
private def tabB2 : ℕ := 0x88b90c49bb6d88b90c48b488
private def tabA3 : ℕ := 0x36d2ad34d28d7242a46db288
private def tabB3 : ℕ := 0x88b90c49bb6d88b90c48b488
private def tabA4 : ℕ := 0x36d2ad34d28d7242a46db288
private def tabB4 : ℕ := 0x48b90c49bb6d88b90c48b488
private def tabA5 : ℕ := 0xb6d2ad34d28d7242a46db288
private def tabB5 : ℕ := 0x48b90c49bb6d88b90c48b488
private def tabA6 : ℕ := 0xb6d2ad34d28d7242a46db288
private def tabB6 : ℕ := 0x88b90c49bb6d88b90c48b488

private lemma init_A0 : extreme true intScore = ofNat tabA0 := by
  funext S; revert S; decide
private lemma init_B0 : extreme false intScore = ofNat tabB0 := by
  funext S; revert S; decide
private lemma step_A1 : survivor (ofNat tabB0) = ofNat tabA1 := by
  funext S; revert S; decide
private lemma step_B1 : survivor (ofNat tabA0) = ofNat tabB1 := by
  funext S; revert S; decide
private lemma step_A2 : survivor (ofNat tabB1) = ofNat tabA2 := by
  funext S; revert S; decide
private lemma step_B2 : survivor (ofNat tabA1) = ofNat tabB2 := by
  funext S; revert S; decide
private lemma step_A3 : survivor (ofNat tabB2) = ofNat tabA3 := by
  funext S; revert S; decide
private lemma step_B3 : survivor (ofNat tabA2) = ofNat tabB3 := by
  funext S; revert S; decide
private lemma step_A4 : survivor (ofNat tabB3) = ofNat tabA4 := by
  funext S; revert S; decide
private lemma step_B4 : survivor (ofNat tabA3) = ofNat tabB4 := by
  funext S; revert S; decide
private lemma step_A5 : survivor (ofNat tabB4) = ofNat tabA5 := by
  funext S; revert S; decide
private lemma step_B5 : survivor (ofNat tabA4) = ofNat tabB5 := by
  funext S; revert S; decide
private lemma step_A6 : survivor (ofNat tabB5) = ofNat tabA6 := by
  funext S; revert S; decide
private lemma step_B6 : survivor (ofNat tabA5) = ofNat tabB6 := by
  funext S; revert S; decide
private lemma step_A7 : survivor (ofNat tabB6) = ofNat tabA3 := by
  funext S; revert S; decide
private lemma step_B7 : survivor (ofNat tabA6) = ofNat tabB3 := by
  funext S; revert S; decide

private lemma intScore_unique :
    ∀ S : Menu 5, S.Nonempty →
      ((initial intScore).1 S).isSome = true ∧ ((initial intScore).2 S).isSome = true := by
  intro S hS
  rw [initial, init_A0, init_B0]
  revert S hS; decide

private lemma evolve_intScore_3 :
    evolve (initial intScore) 3 = (ofNat tabA3, ofNat tabB3) := by
  simp only [evolve, step, initial, init_A0, init_B0, step_A1, step_B1, step_A2, step_B2,
    step_A3, step_B3]

private lemma evolve_intScore_7 :
    evolve (initial intScore) 7 = evolve (initial intScore) 3 := by
  change step (step (step (step (evolve (initial intScore) 3)))) = evolve (initial intScore) 3
  simp only [evolve_intScore_3, step, step_A4, step_B4, step_A5, step_B5,
    step_A6, step_B6, step_A7, step_B7]

private lemma evolve_intScore_period (k : ℕ) :
    evolve (initial intScore) (3 + 4 * k) = evolve (initial intScore) 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 + 4 * (k + 1) = 3 + 4 * k + 4 := by omega
    rw [h1]
    have := evolve_periodic (initial intScore) (a := 3) (d := 4) evolve_intScore_7 (4 * k)
    rw [this, ih]

private lemma winner_intScore_phases (k : ℕ) :
    winner (initial intScore) (3 + 4 * k) = some 0 ∧
    winner (initial intScore) (3 + 4 * k + 1) = some 0 ∧
    winner (initial intScore) (3 + 4 * k + 2) = some 4 ∧
    winner (initial intScore) (3 + 4 * k + 3) = some 4 := by
  have hbase : evolve (initial intScore) (3 + 4 * k) = (ofNat tabA3, ofNat tabB3) := by
    rw [evolve_intScore_period, evolve_intScore_3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [winner, hbase]; decide
  · simp only [winner, evolve, hbase, step, step_A4]; decide
  · simp only [winner, evolve, hbase, step, step_A4, step_B4, step_A5]; decide
  · simp only [winner, evolve, hbase, step, step_A4, step_B4, step_A5, step_B5, step_A6]; decide

/-! ### Stability of `initial` under positive scaling and small perturbations -/

private lemma extreme_scale {n : ℕ} (largest : Bool) (s : Scores n ℝ) {α : ℝ} (hα : 0 < α) :
    extreme largest (fun S i => s S i / α) = extreme largest s := by
  funext S
  unfold extreme
  congr 1; funext i
  congr 1; congr 1; funext j
  cases largest <;> simp [div_lt_div_iff_of_pos_right hα]

private lemma initial_scale {n : ℕ} (s : Scores n ℝ) {α : ℝ} (hα : 0 < α) :
    initial (fun S i => s S i / α) = initial s := by
  unfold initial
  rw [extreme_scale true s hα, extreme_scale false s hα]

private lemma extreme_eq_of_approx {n : ℕ} (largest : Bool) (s₁ : Scores n ℕ) (s₂ : Scores n ℝ)
    (happrox : ∀ S i, (s₁ S i : ℝ) ≤ s₂ S i ∧ s₂ S i < (s₁ S i : ℝ) + 1)
    (huniq : ∀ S : Menu n, S.Nonempty → (extreme largest s₁ S).isSome = true) :
    extreme largest s₂ = extreme largest s₁ := by
  funext S
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp (huniq S hS)
    have hp1 := find?_finRange_mem hi₀
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left, Bool.or_eq_true] at hp1
    have hi₀_mem : i₀ ∈ S := hp1.1
    have hstrict2 : ∀ j ∈ S, i₀ ≠ j →
        if largest then s₂ S j < s₂ S i₀ else s₂ S i₀ < s₂ S j := by
      intro j hj hne
      have h1 := hp1.2 j
      have hnot : ¬ (j ∉ S ∨ i₀ = j) := by push Not; exact ⟨hj, hne⟩
      have hcmp := h1.resolve_left hnot
      cases largest
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp ⊢
        have hnat : (s₁ S i₀ : ℝ) + 1 ≤ (s₁ S j : ℝ) := by exact_mod_cast hcmp
        linarith [(happrox S i₀).2, (happrox S j).1]
      · simp only [↓reduceIte, decide_eq_true_eq] at hcmp ⊢
        have hnat : (s₁ S j : ℝ) + 1 ≤ (s₁ S i₀ : ℝ) := by exact_mod_cast hcmp
        linarith [(happrox S j).2, (happrox S i₀).1]
    have hpred_iff : ∀ i : Fin n,
        (decide (i ∈ S) && (List.finRange n).all (fun j =>
          decide (j ∉ S ∨ i = j) || if largest then decide (s₂ S j < s₂ S i)
            else decide (s₂ S i < s₂ S j))) =
        (decide (i ∈ S) && (List.finRange n).all (fun j =>
          decide (j ∉ S ∨ i = j) || if largest then decide (s₁ S j < s₁ S i)
            else decide (s₁ S i < s₁ S j))) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        forall_true_left, Bool.or_eq_true]
      constructor
      · rintro ⟨hiS, hall⟩
        by_cases heq : i = i₀
        · subst heq; exact hp1
        · exfalso
          have h1 := hall i₀
          have hnot : ¬ (i₀ ∉ S ∨ i = i₀) := by push Not; exact ⟨hi₀_mem, heq⟩
          have hcmp := h1.resolve_left hnot
          have hrev := hstrict2 i hiS (Ne.symm heq)
          cases largest
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp hrev
            linarith
          · simp only [↓reduceIte, decide_eq_true_eq] at hcmp hrev
            linarith
      · rintro ⟨hiS, hall⟩
        by_cases heq : i = i₀
        · rw [heq]
          refine ⟨hi₀_mem, fun j => ?_⟩
          by_cases hcond : j ∉ S ∨ i₀ = j
          · exact Or.inl hcond
          · push Not at hcond
            right
            have := hstrict2 j hcond.1 hcond.2
            cases largest <;> simpa using this
        · exfalso
          have h1 := hall i₀
          have hnot : ¬ (i₀ ∉ S ∨ i = i₀) := by push Not; exact ⟨hi₀_mem, heq⟩
          have hcmp := h1.resolve_left hnot
          have hrev := hp1.2 i
          have hnot2 : ¬ (i ∉ S ∨ i₀ = i) := by push Not; exact ⟨hiS, Ne.symm heq⟩
          have hcmp2 := hrev.resolve_left hnot2
          cases largest
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp hcmp2
            omega
          · simp only [↓reduceIte, decide_eq_true_eq] at hcmp hcmp2
            omega
    unfold extreme
    simp only [hpred_iff]
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hemp
    unfold extreme
    simp

/-! ### Moment curve avoiding countably many proper hyperplanes -/

private lemma clause1_proof :
    ∀ (c : ℕ → Ranking 5 → ℝ) (b : ℕ → ℝ),
      (∀ j, ∃ r, c j r ≠ b j) →
      ∃ p : Ranking 5 → ℝ, Simplex p ∧
        (∀ j, ∑ r, c j r * p r ≠ b j) ∧
        UniqueExtrema p ∧ FourPhases p ∧ ¬ Stabilizes p := by
  intro c b hproper
  let e : Ranking 5 ≃ Fin (Fintype.card (Ranking 5)) := Fintype.equivFin (Ranking 5)
  let δ : ℝ := 1 / ((Fintype.card (Ranking 5) : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    simp only [δ]
    rw [div_lt_one (by positivity)]
    have hpos : (0 : ℝ) < Fintype.card (Ranking 5) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨r0⟩
    linarith
  let P : ℕ → Polynomial ℝ := fun j =>
    Polynomial.C (∑ r : Ranking 5, (c j r - b j) * (w0 r.val : ℝ)) +
      ∑ r : Ranking 5, Polynomial.C (c j r - b j) * Polynomial.X ^ ((e r).val + 1)
  have hP_ne : ∀ j, P j ≠ 0 := by
    intro j
    obtain ⟨r₀, hr₀⟩ := hproper j
    intro hzero
    have hcoeff := congrArg (fun f => Polynomial.coeff f ((e r₀).val + 1)) hzero
    simp only [P, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single r₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact hr₀ (sub_eq_zero.mp hcoeff)
    · intro r _ hne
      have hval_ne : (e r₀).val + 1 ≠ (e r).val + 1 := by
        intro heq
        exact hne (e.injective (Fin.ext (Nat.succ.inj heq.symm)))
      rw [if_neg hval_ne]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  have hbad_ctbl : (⋃ j : ℕ, {t : ℝ | (P j).IsRoot t}).Countable :=
    Set.countable_iUnion (fun j => (Polynomial.finite_setOfPred_isRoot (hP_ne j)).countable)
  have hIoo_unctbl : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro hct
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) δ) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hct
    rw [Cardinal.mk_Ioo_real hδ_pos] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hne_diff : (Set.Ioo (0 : ℝ) δ \ ⋃ j : ℕ, {t : ℝ | (P j).IsRoot t}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hIoo_unctbl (hbad_ctbl.mono hemp)
  obtain ⟨t, ht_Ioo, ht_good⟩ := hne_diff
  have ht0 : 0 < t := ht_Ioo.1
  have htδ : t < δ := ht_Ioo.2
  have ht1 : t < 1 := lt_trans htδ hδ_lt1
  let q : Ranking 5 → ℝ := fun r => (w0 r.val : ℝ) + t ^ ((e r).val + 1)
  have hq_pos : ∀ r, 0 < q r := fun r => by
    have h1 : (0 : ℝ) ≤ (w0 r.val : ℝ) := Nat.cast_nonneg _
    have h2 : 0 < t ^ ((e r).val + 1) := pow_pos ht0 _
    linarith
  let Z : ℝ := ∑ r : Ranking 5, q r
  have hZ_pos : 0 < Z := Finset.sum_pos (fun r _ => hq_pos r) ⟨r0, Finset.mem_univ r0⟩
  let p : Ranking 5 → ℝ := fun r => q r / Z
  have hp_simplex : Simplex p := by
    refine ⟨fun r => div_nonneg (hq_pos r).le hZ_pos.le, ?_⟩
    simp only [p, ← Finset.sum_div, Z, div_self hZ_pos.ne']
  have hp_scores : profileScores p = fun S i => profileScores q S i / Z := by
    funext S i
    simp only [profileScores, p, ← mul_div_assoc, ← Finset.sum_div]
  have happrox : ∀ S i, (intScore S i : ℝ) ≤ profileScores q S i ∧
      profileScores q S i < (intScore S i : ℝ) + 1 := by
    intro S i
    have hdiff : profileScores q S i = (intScore S i : ℝ) +
        ∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) := by
      rw [intScore_eq_sum]
      simp only [profileScores, q, mul_add, Finset.sum_add_distrib]
    rw [hdiff]
    have hsum_nn : 0 ≤ ∑ r : Ranking 5,
        (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) := by
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg ht0.le _))
    have hsum_lt1 : (∑ r : Ranking 5,
        (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1)) < 1 := by
      have hterm : ∀ r : Ranking 5,
          (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) ≤ t := by
        intro r
        have hpow : t ^ ((e r).val + 1) ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1.le (Nat.succ_le_succ (Nat.zero_le _))
        rw [pow_one] at hpow
        split_ifs
        · simpa using hpow
        · linarith
      calc (∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1))
          ≤ ∑ _r : Ranking 5, t := Finset.sum_le_sum (fun r _ => hterm r)
        _ = (Fintype.card (Ranking 5) : ℝ) * t := by simp
        _ < (Fintype.card (Ranking 5) : ℝ) * δ := by
            have hpos : (0 : ℝ) < Fintype.card (Ranking 5) :=
              Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r0⟩)
            exact mul_lt_mul_of_pos_left htδ hpos
        _ ≤ 1 := by
            simp only [δ]
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
    exact ⟨by linarith, by linarith⟩
  have hinit_eq : initial (profileScores p) = initial intScore := by
    rw [hp_scores, initial_scale (profileScores q) hZ_pos]
    unfold initial
    rw [extreme_eq_of_approx true intScore (profileScores q) happrox (fun S hS => (intScore_unique S hS).1),
        extreme_eq_of_approx false intScore (profileScores q) happrox (fun S hS => (intScore_unique S hS).2)]
  refine ⟨p, hp_simplex, ?_, ?_, ?_, ?_⟩
  · -- Avoid all hyperplanes
    intro j heq
    have hnot_root : ¬ (P j).IsRoot t := by
      intro hr
      exact ht_good (Set.mem_iUnion.mpr ⟨j, hr⟩)
    apply hnot_root
    rw [Polynomial.IsRoot.def]
    have heval : (P j).eval t = ∑ r : Ranking 5, (c j r - b j) * q r := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, q, mul_add,
        Finset.sum_add_distrib]
    rw [heval]
    have hmul : ∑ r : Ranking 5, (c j r - b j) * q r = Z * ((∑ r, c j r * p r) - b j) := by
      have h1 : Z * (∑ r, c j r * p r) = ∑ r, c j r * q r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [p]; field_simp [hZ_pos.ne']
      have h2 : ∑ r : Ranking 5, b j * q r = Z * b j := by
        rw [← Finset.mul_sum, mul_comm]
      calc ∑ r : Ranking 5, (c j r - b j) * q r
          = (∑ r, c j r * q r) - (∑ r, b j * q r) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
        _ = Z * (∑ r, c j r * p r) - Z * b j := by rw [h1, h2]
        _ = Z * ((∑ r, c j r * p r) - b j) := by ring
    rw [hmul, heq, sub_self, mul_zero]
  · -- UniqueExtrema p
    intro S hS
    rw [hinit_eq]
    exact intScore_unique S hS
  · -- FourPhases p
    intro k
    simp only [result, hinit_eq]
    exact winner_intScore_phases k
  · -- ¬ Stabilizes p
    rintro ⟨i, K, hK⟩
    have h0 := hK (3 + 4 * K) (by omega)
    have h4 := hK (3 + 4 * K + 2) (by omega)
    have hp0 := (winner_intScore_phases K).1
    have hp4 := (winner_intScore_phases K).2.2.1
    simp only [result, hinit_eq] at h0 h4
    rw [hp0] at h0
    rw [hp4] at h4
    have : (some (0 : Fin 5)) = some (4 : Fin 5) := h0.trans h4.symm
    exact absurd this (by decide)

end OMA.P_mo_420356

theorem OMA.solution : type_of% @OMA.S_mo_420356.main :=
  ⟨OMA.P_mo_420356.clause1_proof, OMA.P_mo_420356.clause2_proof⟩

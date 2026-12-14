/-
SPDX-License-Identifier: Apache-2.0
Formal statement by brian (upstream commit 67edd5a750082255ce81f8c5c6b82b93bb0b99df).
Proof from @TeranUpchurch (PR #189440, commit 4d3fb264f9856f5cc185fbe946cf356f0953a4ef).
Source: https://github.com/lefttosolve2/open-math-agents/blob/4d3fb264f9856f5cc185fbe946cf356f0953a4ef/proofs/mo-145887.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_145887

-- Problem: Coin Toss Probabilities like Penney's Game
-- Upstream: formal-conjectures statements/mo-145887.lean:0 (declaration OMA.S_mo_145887.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators

namespace OMA.S_mo_145887_Proof

open OMA.S_mo_145887

/-! ### Basic properties of binaryValue -/

private lemma binaryValue_nil : binaryValue [] = 0 := rfl

private lemma binaryValue_append_singleton (xs : List Bool) (b : Bool) :
    binaryValue (xs ++ [b]) = 2 * binaryValue xs + if b then 1 else 0 := by
  simp [binaryValue, List.foldl_append]

private lemma binaryValue_append (xs ys : List Bool) :
    binaryValue (xs ++ ys) = binaryValue xs * 2 ^ ys.length + binaryValue ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton ys b ih =>
    rw [← List.append_assoc, binaryValue_append_singleton, binaryValue_append_singleton, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

private lemma binaryValue_lt (xs : List Bool) : binaryValue xs < 2 ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton xs b ih =>
    rw [binaryValue_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private lemma binaryValue_eq_zero_iff (xs : List Bool) :
    binaryValue xs = 0 ↔ ∀ b ∈ xs, b = false := by
  induction xs using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton xs b ih =>
    rw [binaryValue_append_singleton]
    cases b <;> simp [ih]

/-! ### Basic properties of endsWith, firstHit, and noHit -/

private def noHit (w xs : List Bool) : Bool :=
  (List.range (xs.length + 1)).all fun j => !(endsWith (xs.take j) w)

private lemma endsWith_iff (xs w : List Bool) :
    endsWith xs w = true ↔ w.length ≤ xs.length ∧ xs.drop (xs.length - w.length) = w := by
  simp [endsWith]

private lemma endsWith_of_append (u w : List Bool) : endsWith (u ++ w) w = true := by
  rw [endsWith_iff]
  refine ⟨by simp, ?_⟩
  simp

private lemma firstHit_iff (w xs : List Bool) :
    firstHit w xs = true ↔
      endsWith xs w = true ∧ ∀ j < xs.length, endsWith (xs.take j) w = false := by
  simp [firstHit, List.all_eq_true, List.mem_range]

private lemma noHit_iff (w xs : List Bool) :
    noHit w xs = true ↔ ∀ j ≤ xs.length, endsWith (xs.take j) w = false := by
  simp [noHit, List.all_eq_true, List.mem_range]

private lemma noHit_nil {w : List Bool} (hw : w ≠ []) : noHit w [] = true := by
  rw [noHit_iff]
  intro j _
  rw [Bool.eq_false_iff]
  intro h
  rw [endsWith_iff] at h
  have h1 : w.length ≤ 0 := by simpa using h.1
  exact hw (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1))

private lemma firstHit_nil {w : List Bool} (hw : w ≠ []) : firstHit w [] = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [firstHit_iff, endsWith_iff] at h
  have h1 : w.length ≤ 0 := by simpa using h.1.1
  exact hw (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1))

private lemma firstHit_len_ge {w xs : List Bool} (h : firstHit w xs = true) :
    w.length ≤ xs.length := by
  rw [firstHit_iff, endsWith_iff] at h
  exact h.1.1

private lemma firstHit_self (w : List Bool) : firstHit w w = true := by
  rw [firstHit_iff]
  refine ⟨by rw [endsWith_iff]; simp, ?_⟩
  intro j hj
  rw [Bool.eq_false_iff]
  intro h
  rw [endsWith_iff] at h
  have hlen : (w.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  omega

private lemma noHit_and_firstHit_false (w xs : List Bool) :
    ¬ (noHit w xs = true ∧ firstHit w xs = true) := by
  rintro ⟨hno, hhit⟩
  rw [noHit_iff] at hno
  rw [firstHit_iff] at hhit
  have h1 := hno xs.length (le_refl _)
  rw [List.take_length] at h1
  rw [h1] at hhit
  exact Bool.false_ne_true hhit.1

private lemma noHit_or_firstHit_append_singleton (w xs : List Bool) (c : Bool) :
    (noHit w (xs ++ [c]) = true ∨ firstHit w (xs ++ [c]) = true) ↔ noHit w xs = true := by
  constructor
  · intro h
    rw [noHit_iff]
    intro j hj
    have htake : (xs ++ [c]).take j = xs.take j := List.take_append_of_le_length hj
    rcases h with hno | hhit
    · rw [noHit_iff] at hno
      have hj' : j ≤ (xs ++ [c]).length := by simp; omega
      simpa [htake] using hno j hj'
    · rw [firstHit_iff] at hhit
      have hj' : j < (xs ++ [c]).length := by simp; omega
      simpa [htake] using hhit.2 j hj'
  · intro hno
    rw [noHit_iff] at hno
    have hlt : ∀ j < (xs ++ [c]).length, endsWith ((xs ++ [c]).take j) w = false := by
      intro j hj
      have hj' : j ≤ xs.length := by simp at hj; omega
      rw [List.take_append_of_le_length hj']
      exact hno j hj'
    cases hend : endsWith (xs ++ [c]) w with
    | true =>
      right
      rw [firstHit_iff]
      exact ⟨hend, hlt⟩
    | false =>
      left
      rw [noHit_iff]
      intro j hj
      rcases lt_or_eq_of_le hj with hjlt | rfl
      · exact hlt j hjlt
      · rw [List.take_length]
        exact hend

/-! ### Converting between Fin n → Bool and List Bool -/

private def listToFn {n : ℕ} (xs : List Bool) (h : xs.length = n) : Fin n → Bool :=
  fun i => xs[i.1]'(by omega)

private lemma ofFn_listToFn {n : ℕ} (xs : List Bool) (h : xs.length = n) :
    List.ofFn (listToFn xs h) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp [listToFn]

private lemma listToFn_ofFn {n : ℕ} (f : Fin n → Bool) :
    listToFn (List.ofFn f) (List.length_ofFn) = f := by
  funext i
  simp [listToFn]

/-! ### Modular arithmetic in Fin (h + 1) -/

private lemma inv2_mul_two (h : ℕ) (hh : Odd (h + 1)) :
    Fin.ofNat (h + 1) ((h + 2) / 2) * (2 : Fin (h + 1)) = 1 := by
  rcases hh with ⟨k, hk⟩
  have h2 : 2 * ((h + 2) / 2) = (h + 1) + 1 := by omega
  apply Fin.ext
  change (((h + 2) / 2 % (h + 1)) * (2 % (h + 1))) % (h + 1) = 1 % (h + 1)
  rw [← Nat.mul_mod, Nat.mul_comm, h2, Nat.add_mod_left]

private lemma inv2_pow_mul_two_pow (h : ℕ) (hh : Odd (h + 1)) (b : ℕ) :
    Fin.ofNat (h + 1) (((h + 2) / 2) ^ b) * (2 : Fin (h + 1)) ^ b = 1 := by
  have hpow : Fin.ofNat (h + 1) (((h + 2) / 2) ^ b) = (Fin.ofNat (h + 1) ((h + 2) / 2)) ^ b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [pow_succ, pow_succ, ← ih]
      apply Fin.ext
      change (((h + 2) / 2) ^ b * ((h + 2) / 2)) % (h + 1) =
        (((h + 2) / 2) ^ b % (h + 1) * ((h + 2) / 2 % (h + 1))) % (h + 1)
      rw [Nat.mul_mod]
  rw [hpow, ← mul_pow, inv2_mul_two h hh, one_pow]

private lemma two_pow_mul_inv2_pow (h : ℕ) (hh : Odd (h + 1)) (b : ℕ) :
    (2 : Fin (h + 1)) ^ b * Fin.ofNat (h + 1) (((h + 2) / 2) ^ b) = 1 := by
  rw [mul_comm]
  exact inv2_pow_mul_two_pow h hh b

private def forwardResidue (h : ℕ) (w : List Bool) (b : ℕ) (t : Fin (h + 1)) : Fin (h + 1) :=
  (2 : Fin (h + 1)) ^ b * t + Fin.ofNat (h + 1) (binaryValue (w.take b))

private lemma previousResidue_forwardResidue (h : ℕ) (hh : Odd (h + 1))
    (w : List Bool) (b : ℕ) (t : Fin (h + 1)) :
    previousResidue h w b (forwardResidue h w b t) = t := by
  unfold previousResidue forwardResidue
  rw [add_sub_cancel_right, ← mul_assoc, inv2_pow_mul_two_pow h hh b, one_mul]

private lemma forwardResidue_previousResidue (h : ℕ) (hh : Odd (h + 1))
    (w : List Bool) (b : ℕ) (r : Fin (h + 1)) :
    forwardResidue h w b (previousResidue h w b r) = r := by
  unfold previousResidue forwardResidue
  rw [← mul_assoc, two_pow_mul_inv2_pow h hh b, one_mul, sub_add_cancel]

private lemma previousResidue_eq_iff (h : ℕ) (hh : Odd (h + 1))
    (w : List Bool) (b : ℕ) (r t : Fin (h + 1)) :
    previousResidue h w b r = t ↔ r = forwardResidue h w b t := by
  constructor
  · intro h1
    rw [← h1, forwardResidue_previousResidue h hh w b r]
  · intro h1
    rw [h1, previousResidue_forwardResidue h hh w b t]

private lemma fin_ofNat_add (h a b : ℕ) :
    Fin.ofNat (h + 1) (a + b) = Fin.ofNat (h + 1) a + Fin.ofNat (h + 1) b := by
  apply Fin.ext
  change (a + b) % (h + 1) = (a % (h + 1) + b % (h + 1)) % (h + 1)
  rw [Nat.add_mod]

private lemma fin_ofNat_mul (h a b : ℕ) :
    Fin.ofNat (h + 1) (a * b) = Fin.ofNat (h + 1) a * Fin.ofNat (h + 1) b := by
  apply Fin.ext
  change (a * b) % (h + 1) = (a % (h + 1) * (b % (h + 1))) % (h + 1)
  rw [Nat.mul_mod]

private lemma fin_ofNat_pow (h a b : ℕ) :
    Fin.ofNat (h + 1) (a ^ b) = (Fin.ofNat (h + 1) a) ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ, pow_succ, fin_ofNat_mul, ih]

private lemma fin_ofNat_two (h : ℕ) : Fin.ofNat (h + 1) 2 = (2 : Fin (h + 1)) := by
  rfl

private def wordResidue (h : ℕ) (r0 : Fin (h + 1)) (xs : List Bool) : Fin (h + 1) :=
  (2 : Fin (h + 1)) ^ xs.length * r0 + Fin.ofNat (h + 1) (binaryValue xs)

private lemma wordResidue_nil (h : ℕ) (r0 : Fin (h + 1)) : wordResidue h r0 [] = r0 := by
  simp [wordResidue, binaryValue]

private lemma wordResidue_append_singleton (h : ℕ) (r0 : Fin (h + 1))
    (xs : List Bool) (c : Bool) :
    wordResidue h r0 (xs ++ [c]) =
      2 * wordResidue h r0 xs + if c then 1 else 0 := by
  unfold wordResidue
  rw [List.length_append, List.length_singleton, pow_succ', binaryValue_append_singleton,
    fin_ofNat_add, fin_ofNat_mul, fin_ofNat_two]
  have hc : Fin.ofNat (h + 1) (if c then 1 else 0) = if c then (1 : Fin (h + 1)) else 0 := by
    cases c <;> rfl
  rw [hc, mul_add, ← mul_assoc, ← add_assoc]

private lemma wordResidue_append_take (h : ℕ) (r0 : Fin (h + 1))
    (u w : List Bool) {b : ℕ} (hb : b ≤ w.length) :
    wordResidue h r0 (u ++ w.take b) = forwardResidue h w b (wordResidue h r0 u) := by
  unfold wordResidue forwardResidue
  have hlen : (w.take b).length = b := List.length_take_of_le hb
  rw [List.length_append, hlen, pow_add, binaryValue_append, hlen,
    fin_ofNat_add, fin_ofNat_mul, fin_ofNat_pow, fin_ofNat_two]
  rw [mul_add, ← add_assoc, ← mul_assoc, mul_comm ((2 : Fin (h + 1)) ^ b) ((2 : Fin (h + 1)) ^ u.length),
    mul_comm ((2 : Fin (h + 1)) ^ b) (Fin.ofNat (h + 1) (binaryValue u))]

private lemma wordResidue_zero_eq_zero_iff (h : ℕ) (xs : List Bool) :
    wordResidue h 0 xs = 0 ↔ (h + 1) ∣ binaryValue xs := by
  unfold wordResidue
  rw [mul_zero, zero_add, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h0
    have hv := congrArg Fin.val h0
    simpa [Fin.ofNat] using hv
  · intro hm
    apply Fin.ext
    simpa [Fin.ofNat] using hm

/-! ### Hit and avoid sets and masses -/

private def avoidSet (h : ℕ) (w : List Bool) (r0 t : Fin (h + 1)) (n : ℕ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun f =>
    noHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = t

private def hitSet (h : ℕ) (w : List Bool) (r0 r : Fin (h + 1)) (n : ℕ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun f =>
    firstHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = r

private noncomputable def avoidMass (h : ℕ) (w : List Bool) (r0 t : Fin (h + 1)) (n : ℕ) : ℝ :=
  ((avoidSet h w r0 t n).card : ℝ) / 2 ^ n

private noncomputable def hitMass (h : ℕ) (w : List Bool) (r0 r : Fin (h + 1)) (n : ℕ) : ℝ :=
  ((hitSet h w r0 r n).card : ℝ) / 2 ^ n

private lemma hitMass_zero_zero (h : ℕ) (w : List Bool) (n : ℕ) :
    hitMass h w 0 0 n = firstHitMass w (h + 1) n := by
  unfold hitMass hitSet firstHitMass
  congr 3
  ext f
  simp [wordResidue_zero_eq_zero_iff]

private lemma hitMass_of_lt_length (h : ℕ) (w : List Bool) (r0 r : Fin (h + 1))
    {n : ℕ} (hn : n < w.length) : hitMass h w r0 r n = 0 := by
  unfold hitMass hitSet
  have hempty : (Finset.univ.filter fun f : Fin n → Bool =>
      firstHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _ hpair
    have hge := firstHit_len_ge hpair.1
    rw [List.length_ofFn] at hge
    omega
  rw [hempty]
  simp

private lemma avoidMass_zero (h : ℕ) {w : List Bool} (hw : w ≠ []) (r0 j : Fin (h + 1)) :
    avoidMass h w r0 j 0 = if r0 = j then 1 else 0 := by
  unfold avoidMass avoidSet
  have hcard : (Finset.univ.filter fun f : Fin 0 → Bool =>
      noHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = j).card =
      if r0 = j then 1 else 0 := by
    have hfn : ∀ f : Fin 0 → Bool, List.ofFn f = [] := fun f => by
      simp [List.ofFn_zero]
    by_cases hEq : r0 = j
    · subst hEq
      have hall : (Finset.univ.filter fun f : Fin 0 → Bool =>
          noHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = r0) = Finset.univ := by
        ext f
        simp [noHit_nil hw, wordResidue_nil]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, if_pos rfl]
    · have hempty : (Finset.univ.filter fun f : Fin 0 → Bool =>
          noHit w (List.ofFn f) = true ∧ wordResidue h r0 (List.ofFn f) = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f _ hf
        rw [hfn f, wordResidue_nil] at hf
        exact hEq hf.2
      rw [hempty, Finset.card_empty, if_neg hEq]
  rw [hcard]
  split_ifs <;> simp

/-! ### Geometric decay and summability -/

private def avoidCount (w : List Bool) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Bool => noHit w (List.ofFn f) = true).card

private noncomputable def avoidTotMass (w : List Bool) (n : ℕ) : ℝ :=
  (avoidCount w n : ℝ) / 2 ^ n

private lemma avoidTotMass_nonneg (w : List Bool) (n : ℕ) : 0 ≤ avoidTotMass w n := by
  unfold avoidTotMass
  positivity

private lemma avoidTotMass_le_one (w : List Bool) (n : ℕ) : avoidTotMass w n ≤ 1 := by
  unfold avoidTotMass avoidCount
  have hle : (Finset.univ.filter fun f : Fin n → Bool => noHit w (List.ofFn f) = true).card ≤
      (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_bool]
  rw [hcard] at hle
  rw [div_le_one (by positivity)]
  exact_mod_cast hle

private lemma avoidCount_add_length_le (w : List Bool) (n : ℕ) :
    avoidCount w (n + w.length) ≤ avoidCount w n * (2 ^ w.length - 1) := by
  unfold avoidCount
  set S := Finset.univ.filter fun g : Fin (n + w.length) → Bool => noHit w (List.ofFn g) = true
  set A := Finset.univ.filter fun f : Fin n → Bool => noHit w (List.ofFn f) = true
  set B := (Finset.univ : Finset (Fin w.length → Bool)).erase (listToFn w rfl)
  have hB : B.card = 2 ^ w.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [← hB, ← Finset.card_product]
  let split : (Fin (n + w.length) → Bool) → (Fin n → Bool) × (Fin w.length → Bool) :=
    fun g => (fun i => g (Fin.castAdd w.length i), fun j => g (Fin.natAdd n j))
  have hsplit_ofFn : ∀ g : Fin (n + w.length) → Bool,
      List.ofFn g = List.ofFn (split g).1 ++ List.ofFn (split g).2 := by
    intro g
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn]
        rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_ofFn, split]
        congr 1
        ext
        simp only [Fin.val_natAdd]
        omega
  have hinj : Set.InjOn split S := by
    intro g1 _ g2 _ hEq
    have h1 : List.ofFn g1 = List.ofFn g2 := by
      rw [hsplit_ofFn g1, hsplit_ofFn g2, hEq]
    funext i
    have hi : i.1 < (List.ofFn g1).length := by simp
    have hget : (List.ofFn g1)[i.1]'hi = (List.ofFn g2)[i.1]'(by simp) := by
      simp [h1]
    simpa using hget
  have hmaps : Set.MapsTo split (S : Set _) ((A ×ˢ B : Finset _) : Set _) := by
    intro g hg
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [Finset.mem_coe, Finset.mem_product]
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [hsplit_ofFn g] at hg
    rw [noHit_iff] at hg
    refine ⟨?_, ?_⟩
    · rw [noHit_iff]
      intro j hj
      have hj' : j ≤ (List.ofFn (split g).1 ++ List.ofFn (split g).2).length := by
        simp at hj ⊢; omega
      have htake : (List.ofFn (split g).1 ++ List.ofFn (split g).2).take j =
          (List.ofFn (split g).1).take j := List.take_append_of_le_length hj
      simpa [htake] using hg j hj'
    · intro hEq
      have hof : List.ofFn (split g).2 = w := by
        rw [hEq, ofFn_listToFn]
      have hfull := hg (List.ofFn (split g).1 ++ List.ofFn (split g).2).length (le_refl _)
      rw [List.take_length, hof, endsWith_of_append] at hfull
      exact Bool.false_ne_true hfull.symm
  exact Finset.card_le_card_of_injOn split hmaps hinj

private lemma avoidTotMass_add_length_le (w : List Bool) (n : ℕ) :
    avoidTotMass w (n + w.length) ≤ (1 - 1 / (2 : ℝ) ^ w.length) * avoidTotMass w n := by
  unfold avoidTotMass
  have hle := avoidCount_add_length_le w n
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ w.length := by positivity
  have h1le : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by norm_num)
  have hcast : ((2 ^ w.length - 1 : ℕ) : ℝ) = (2 : ℝ) ^ w.length - 1 := by
    rw [Nat.cast_sub h1le]
    simp
  have hleR : (avoidCount w (n + w.length) : ℝ) ≤
      (avoidCount w n : ℝ) * ((2 : ℝ) ^ w.length - 1) := by
    rw [← hcast]
    exact_mod_cast hle
  rw [pow_add]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    (avoidCount w (n + w.length) : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ w.length)
        ≤ ((avoidCount w n : ℝ) * ((2 : ℝ) ^ w.length - 1)) /
          ((2 : ℝ) ^ n * (2 : ℝ) ^ w.length) := by
          exact div_le_div_of_nonneg_right hleR (by positivity)
    _ = (1 - 1 / (2 : ℝ) ^ w.length) * ((avoidCount w n : ℝ) / (2 : ℝ) ^ n) := by
          field_simp

private lemma avoidTotMass_mul_add_le (w : List Bool) (k r : ℕ) :
    avoidTotMass w (k * w.length + r) ≤ (1 - 1 / (2 : ℝ) ^ w.length) ^ k := by
  induction k with
  | zero =>
    simpa using avoidTotMass_le_one w r
  | succ k ih =>
    have hq0 : 0 ≤ (1 - 1 / (2 : ℝ) ^ w.length) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ w.length := by
        exact_mod_cast Nat.one_le_pow w.length 2 (by norm_num)
      have : 1 / (2 : ℝ) ^ w.length ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact this
      linarith
    have hidx : (k + 1) * w.length + r = (k * w.length + r) + w.length := by ring
    rw [hidx, pow_succ']
    calc
      avoidTotMass w ((k * w.length + r) + w.length)
          ≤ (1 - 1 / (2 : ℝ) ^ w.length) * avoidTotMass w (k * w.length + r) :=
            avoidTotMass_add_length_le w _
      _ ≤ (1 - 1 / (2 : ℝ) ^ w.length) * (1 - 1 / (2 : ℝ) ^ w.length) ^ k :=
            mul_le_mul_of_nonneg_left ih hq0

private lemma summable_avoidTotMass {w : List Bool} (hw : w ≠ []) :
    Summable (avoidTotMass w) := by
  set L := w.length
  have hL : 0 < L := List.length_pos_of_ne_nil hw
  set q : ℝ := 1 - 1 / (2 : ℝ) ^ L
  have hq0 : 0 ≤ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.one_le_pow L 2 (by norm_num)
    have : 1 / (2 : ℝ) ^ L ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    linarith
  have hq1 : q < 1 := by
    have : 0 < 1 / (2 : ℝ) ^ L := by positivity
    linarith
  apply summable_of_sum_range_le (c := (L : ℝ) * (1 - q)⁻¹) (avoidTotMass_nonneg w)
  intro N
  have hsub : Finset.range N ⊆ Finset.range (N * L) := by
    intro n hn
    rw [Finset.mem_range] at hn ⊢
    exact lt_of_lt_of_le hn (Nat.le_mul_of_pos_right N hL)
  have h1 : ∑ n ∈ Finset.range N, avoidTotMass w n ≤
      ∑ n ∈ Finset.range (N * L), avoidTotMass w n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => avoidTotMass_nonneg w i)
  have h2_all : ∀ M, ∑ n ∈ Finset.range (M * L), avoidTotMass w n =
      ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range L, avoidTotMass w (k * L + r) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have h2 := h2_all N
  have h3 : ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range L, avoidTotMass w (k * L + r) ≤
      ∑ k ∈ Finset.range N, ∑ _r ∈ Finset.range L, q ^ k := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r _
    exact avoidTotMass_mul_add_le w k r
  have h4 : ∑ k ∈ Finset.range N, ∑ _r ∈ Finset.range L, q ^ k =
      (L : ℝ) * ∑ k ∈ Finset.range N, q ^ k := by
    simp [Finset.mul_sum]
  have h5 : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hq1)]
    have h1q : 0 < 1 - q := by linarith
    have hq1' : q - 1 ≠ 0 := by linarith
    have h1q' : 1 - q ≠ 0 := by linarith
    have hqn : 0 ≤ q ^ N := pow_nonneg hq0 N
    have : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
      field_simp
      ring
    rw [this, div_eq_mul_inv]
    calc
      (1 - q ^ N) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 - q)⁻¹ := one_mul _
  calc
    ∑ n ∈ Finset.range N, avoidTotMass w n
        ≤ ∑ n ∈ Finset.range (N * L), avoidTotMass w n := h1
    _ = ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range L, avoidTotMass w (k * L + r) := h2
    _ ≤ ∑ k ∈ Finset.range N, ∑ _r ∈ Finset.range L, q ^ k := h3
    _ = (L : ℝ) * ∑ k ∈ Finset.range N, q ^ k := h4
    _ ≤ (L : ℝ) * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)

private lemma summable_avoidMass (h : ℕ) {w : List Bool} (hw : w ≠ []) (r0 t : Fin (h + 1)) :
    Summable (avoidMass h w r0 t) := by
  apply Summable.of_nonneg_of_le (fun n => by unfold avoidMass; positivity) _ (summable_avoidTotMass hw)
  intro n
  unfold avoidMass avoidTotMass avoidCount avoidSet
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun f hf => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.1)

private lemma hitMass_succ_le_avoidTotMass (h : ℕ) (w : List Bool) (r0 r : Fin (h + 1)) (n : ℕ) :
    hitMass h w r0 r (n + 1) ≤ avoidTotMass w n := by
  unfold hitMass hitSet avoidTotMass avoidCount
  set S := Finset.univ.filter fun g : Fin (n + 1) → Bool =>
    firstHit w (List.ofFn g) = true ∧ wordResidue h r0 (List.ofFn g) = r
  set A := Finset.univ.filter fun f : Fin n → Bool => noHit w (List.ofFn f) = true
  let split : (Fin (n + 1) → Bool) → (Fin n → Bool) × Bool :=
    fun g => (fun i => g (Fin.castSucc i), g (Fin.last n))
  have hofFn : ∀ g : Fin (n + 1) → Bool,
      List.ofFn g = List.ofFn (split g).1 ++ [(split g).2] := by
    intro g
    rw [List.ofFn_succ', List.concat_eq_append]
  have hcard : S.card ≤ (A ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn split
    · intro g hg
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [Finset.mem_coe, Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      rw [hofFn g] at hg
      exact (noHit_or_firstHit_append_singleton w (List.ofFn (split g).1) (split g).2).mp
        (Or.inr hg.1)
    · intro g1 _ g2 _ hEq
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact congrArg Prod.snd hEq
      · intro j
        exact congrFun (congrArg Prod.fst hEq) j
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
  have hcardR : (S.card : ℝ) ≤ (A.card : ℝ) * 2 := by exact_mod_cast hcard
  rw [pow_succ]
  calc
    (S.card : ℝ) / ((2 : ℝ) ^ n * 2) ≤ ((A.card : ℝ) * 2) / ((2 : ℝ) ^ n * 2) :=
      div_le_div_of_nonneg_right hcardR (by positivity)
    _ = (A.card : ℝ) / (2 : ℝ) ^ n := by
      have : (2 : ℝ) ≠ 0 := by norm_num
      field_simp

private lemma summable_hitMass (h : ℕ) {w : List Bool} (hw : w ≠ []) (r0 r : Fin (h + 1)) :
    Summable (hitMass h w r0 r) := by
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun n => by unfold hitMass; positivity) _
    (summable_avoidTotMass hw)
  intro n
  exact hitMass_succ_le_avoidTotMass h w r0 r n

/-! ### Identity 1: One-step extension recurrence -/

private lemma one_step_card (h : ℕ) (w : List Bool) (r0 j : Fin (h + 1)) (n : ℕ) :
    (avoidSet h w r0 j (n + 1)).card + (hitSet h w r0 j (n + 1)).card =
      ∑ t : Fin (h + 1), (avoidSet h w r0 t n).card *
        ((if j = 2 * t then 1 else 0) + (if j = 2 * t + 1 then 1 else 0)) := by
  have hdisj : Disjoint (avoidSet h w r0 j (n + 1)) (hitSet h w r0 j (n + 1)) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [avoidSet, hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    exact noHit_and_firstHit_false w (List.ofFn g) ⟨hg1.1, hg2.1⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  -- Biject the union with {(f, c) | noHit f ∧ (2 * res f + c = j)}
  let S := Finset.univ.filter fun p : (Fin n → Bool) × Bool =>
    noHit w (List.ofFn p.1) = true ∧
      2 * wordResidue h r0 (List.ofFn p.1) + (if p.2 then 1 else 0) = j
  let split : (Fin (n + 1) → Bool) → (Fin n → Bool) × Bool :=
    fun g => (fun i => g (Fin.castSucc i), g (Fin.last n))
  have hofFn : ∀ g : Fin (n + 1) → Bool,
      List.ofFn g = List.ofFn (split g).1 ++ [(split g).2] := by
    intro g
    rw [List.ofFn_succ', List.concat_eq_append]
  have hbij : (avoidSet h w r0 j (n + 1) ∪ hitSet h w r0 j (n + 1)).card = S.card := by
    apply Finset.card_bij (fun g _ => split g)
    · intro g hg
      simp only [Finset.mem_union, avoidSet, hitSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hres : wordResidue h r0 (List.ofFn g) = j := by rcases hg with h1 | h1 <;> exact h1.2
      rw [hofFn g, wordResidue_append_singleton] at hres
      refine ⟨?_, hres⟩
      apply (noHit_or_firstHit_append_singleton w (List.ofFn (split g).1) (split g).2).mp
      rw [← hofFn g]
      rcases hg with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1.1
    · intro g1 _ g2 _ hEq
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact congrArg Prod.snd hEq
      · intro k
        exact congrFun (congrArg Prod.fst hEq) k
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let g : Fin (n + 1) → Bool := Fin.snoc p.1 p.2
      refine ⟨g, ?_, ?_⟩
      · have hsg : split g = p := by
          ext i
          · simp [split, g]
          · simp [split, g]
        have hof : List.ofFn g = List.ofFn p.1 ++ [p.2] := by
          rw [hofFn g, hsg]
        have hres : wordResidue h r0 (List.ofFn g) = j := by
          rw [hof, wordResidue_append_singleton]
          exact hp.2
        have hor := (noHit_or_firstHit_append_singleton w (List.ofFn p.1) p.2).mpr hp.1
        rw [← hof] at hor
        simp only [Finset.mem_union, avoidSet, hitSet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rcases hor with hno | hhit
        · exact Or.inl ⟨hno, hres⟩
        · exact Or.inr ⟨hhit, hres⟩
      · ext i
        · simp [split, g]
        · simp [split, g]
  rw [hbij]
  -- Partition S by t = wordResidue h r0 (List.ofFn p.1)
  have hpart : S.card = ∑ t : Fin (h + 1),
      (S.filter fun p => wordResidue h r0 (List.ofFn p.1) = t).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  rw [hpart]
  apply Finset.sum_congr rfl
  intro t _
  have hprod : S.filter (fun p => wordResidue h r0 (List.ofFn p.1) = t) =
      (avoidSet h w r0 t n) ×ˢ
        (Finset.univ.filter fun c : Bool => j = 2 * t + if c then 1 else 0) := by
    ext ⟨f, c⟩
    simp only [S, avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨hno, hres⟩, ht⟩
      refine ⟨⟨hno, ht⟩, ?_⟩
      rw [ht] at hres
      exact hres.symm
    · rintro ⟨⟨hno, ht⟩, hres⟩
      refine ⟨⟨hno, ?_⟩, ht⟩
      rw [ht]
      exact hres.symm
  rw [hprod, Finset.card_product]
  congr 1
  have hbool : (Finset.univ.filter fun c : Bool => j = 2 * t + if c then 1 else 0).card =
      (if j = 2 * t then 1 else 0) + (if j = 2 * t + 1 then 1 else 0) := by
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp
  exact hbool

private lemma one_step_mass (h : ℕ) (w : List Bool) (r0 j : Fin (h + 1)) (n : ℕ) :
    avoidMass h w r0 j (n + 1) + hitMass h w r0 j (n + 1) =
      ∑ t : Fin (h + 1), avoidMass h w r0 t n *
        ((if j = 2 * t then (1 / 2 : ℝ) else 0) + (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) := by
  unfold avoidMass hitMass
  rw [← add_div]
  have hcard : ((avoidSet h w r0 j (n + 1)).card : ℝ) + ((hitSet h w r0 j (n + 1)).card : ℝ) =
      ∑ t : Fin (h + 1), ((avoidSet h w r0 t n).card : ℝ) *
        ((if j = 2 * t then (1 : ℝ) else 0) + (if j = 2 * t + 1 then (1 : ℝ) else 0)) := by
    have hnat := one_step_card h w r0 j n
    have hcast : (((avoidSet h w r0 j (n + 1)).card + (hitSet h w r0 j (n + 1)).card : ℕ) : ℝ) =
        ((∑ t : Fin (h + 1), (avoidSet h w r0 t n).card *
          ((if j = 2 * t then 1 else 0) + (if j = 2 * t + 1 then 1 else 0)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  rw [hcard, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_succ]
  split_ifs <;> ring

/-! ### Identity 2: Border bijection -/

private lemma border_bijection_card (h : ℕ) (hh : Odd (h + 1)) (w : List Bool)
    (r0 t : Fin (h + 1)) (n : ℕ) :
    (avoidSet h w r0 t n).card =
      ∑ b ∈ borders w, (hitSet h w r0 (forwardResidue h w b t) (n + b)).card := by
  rw [← Finset.card_sigma]
  have hexists : ∀ f : Fin n → Bool, ∃ k, endsWith ((List.ofFn f ++ w).take k) w = true := by
    intro f
    refine ⟨(List.ofFn f ++ w).length, ?_⟩
    rw [List.take_length]
    exact endsWith_of_append _ _
  classical
  let firstLen : (Fin n → Bool) → ℕ := fun f => Nat.find (hexists f)
  have hfirst_spec : ∀ f, endsWith ((List.ofFn f ++ w).take (firstLen f)) w = true :=
    fun f => Nat.find_spec (hexists f)
  have hfirst_min : ∀ f j, j < firstLen f →
      endsWith ((List.ofFn f ++ w).take j) w = false := by
    intro f j hj
    rw [Bool.eq_false_iff]
    exact Nat.find_min (hexists f) hj
  have hfirst_le : ∀ f, firstLen f ≤ n + w.length := by
    intro f
    have h1 : firstLen f ≤ (List.ofFn f ++ w).length := by
      apply Nat.find_min'
      rw [List.take_length]
      exact endsWith_of_append _ _
    simpa using h1
  have hfirst_gt : ∀ f, noHit w (List.ofFn f) = true → n < firstLen f := by
    intro f hno
    by_contra hle
    push Not at hle
    have htake : (List.ofFn f ++ w).take (firstLen f) = (List.ofFn f).take (firstLen f) :=
      List.take_append_of_le_length (by simpa using hle)
    have h1 := hfirst_spec f
    rw [htake] at h1
    have hno' := (noHit_iff w (List.ofFn f)).mp hno
    have h2 := hno' (firstLen f) (by simpa using hle)
    rw [h2] at h1
    exact Bool.false_ne_true h1
  have hb_mem : ∀ f, noHit w (List.ofFn f) = true → firstLen f - n ∈ borders w := by
    intro f hno
    set k := firstLen f
    set b := k - n
    have hk_gt := hfirst_gt f hno
    have hk_le := hfirst_le f
    have hb1 : 1 ≤ b := by omega
    have hbw : b ≤ w.length := by omega
    have hkb : k = n + b := by omega
    simp only [borders, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hb1, hbw⟩, ?_⟩
    set x := (List.ofFn f ++ w).take k
    have hx_eq : x = List.ofFn f ++ w.take b := by
      simp only [x, hkb]
      rw [List.take_append, List.length_ofFn, Nat.add_sub_cancel_left]
      have h1 : (List.ofFn f).take (n + b) = List.ofFn f :=
        List.take_of_length_le (by simp)
      rw [h1]
    have hx_len : x.length = n + b := by
      rw [hx_eq, List.length_append, List.length_ofFn, List.length_take_of_le hbw]
    have hend : w.length ≤ x.length ∧ x.drop (x.length - w.length) = w :=
      (endsWith_iff x w).mp (hfirst_spec f)
    have hwx : w.length ≤ x.length := hend.1
    have hdrop1 : x.drop (x.length - w.length) = w := hend.2
    have hdrop2 := congrArg (fun l => l.drop (w.length - b)) hdrop1
    simp only [List.drop_drop] at hdrop2
    have hidx : x.length - w.length + (w.length - b) = n := by omega
    rw [hidx, hx_eq, List.drop_append_of_le_length (by simp),
      List.drop_of_length_le (by simp), List.nil_append] at hdrop2
    exact hdrop2
  let fwd : (f : Fin n → Bool) → Σ b : ℕ, Fin (n + b) → Bool := fun f =>
    let b := firstLen f - n
    have hbw : b ≤ w.length := by have := hfirst_le f; omega
    have hxlen : (List.ofFn f ++ w.take b).length = n + b := by
      rw [List.length_append, List.length_ofFn, List.length_take_of_le hbw]
    ⟨b, listToFn (List.ofFn f ++ w.take b) hxlen⟩
  refine Finset.card_bij (fun f _ => fwd f) ?_ ?_ ?_
  · -- MapsTo
    intro f hf
    simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨hno, hres⟩
    set b := firstLen f - n
    have hb := hb_mem f hno
    have hbw : b ≤ w.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have hk_gt := hfirst_gt f hno
    have hkb : firstLen f = n + b := by omega
    have hxlen : (List.ofFn f ++ w.take b).length = n + b := by
      rw [List.length_append, List.length_ofFn, List.length_take_of_le hbw]
    have hx_take : (List.ofFn f ++ w).take (firstLen f) = List.ofFn f ++ w.take b := by
      rw [hkb, List.take_append, List.length_ofFn, Nat.add_sub_cancel_left,
        List.take_of_length_le (by simp)]
    simp only [fwd, Finset.mem_sigma, hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hb, ?_, ?_⟩
    · rw [ofFn_listToFn, firstHit_iff]
      refine ⟨?_, ?_⟩
      · rw [← hx_take]
        exact hfirst_spec f
      · intro j hj
        change j < (List.ofFn f ++ w.take b).length at hj
        rw [← hx_take, List.take_take]
        have hj' : j < firstLen f := by omega
        rw [min_eq_left (Nat.le_of_lt hj')]
        exact hfirst_min f j hj'
    · rw [ofFn_listToFn, wordResidue_append_take h r0 (List.ofFn f) w hbw, hres]
  · -- InjOn
    intro f1 _ f2 _ hEq
    have hfst : (fwd f1).1 = (fwd f2).1 := congrArg Sigma.fst hEq
    have hlist_eq : List.ofFn f1 ++ w.take (fwd f1).1 = List.ofFn f2 ++ w.take (fwd f2).1 := by
      have hof : ∀ (a1 a2 : Σ b : ℕ, Fin (n + b) → Bool), a1 = a2 →
          List.ofFn a1.2 = List.ofFn a2.2 := by
        rintro _ _ rfl; rfl
      have h1 := hof (fwd f1) (fwd f2) hEq
      simpa [fwd, ofFn_listToFn] using h1
    have htake : (List.ofFn f1 ++ w.take (fwd f1).1).take n =
        (List.ofFn f2 ++ w.take (fwd f2).1).take n :=
      congrArg (fun l => l.take n) hlist_eq
    have hf_eq : List.ofFn f1 = List.ofFn f2 := by
      simpa [List.take_append_of_le_length] using htake
    funext i
    have hi : i.1 < (List.ofFn f1).length := by simp
    have hget : (List.ofFn f1)[i.1]'hi = (List.ofFn f2)[i.1]'(by simp) := by
      simp [hf_eq]
    simpa using hget
  · -- SurjOn
    intro p hp
    rcases p with ⟨b, g⟩
    simp only [Finset.mem_sigma, hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hb, hhit, hres⟩
    have hb_icc := (Finset.mem_filter.mp hb).1
    have hb_eq_drop : w.take b = w.drop (w.length - b) := (Finset.mem_filter.mp hb).2
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_icc).1
    have hbw : b ≤ w.length := (Finset.mem_Icc.mp hb_icc).2
    let x := List.ofFn g
    have hxlen : x.length = n + b := List.length_ofFn
    let u := x.take n
    have hulen : u.length = n := List.length_take_of_le (by omega)
    let f : Fin n → Bool := listToFn u hulen
    have hof_f : List.ofFn f = u := ofFn_listToFn u hulen
    have hx_split : x = u ++ w.take b := by
      have h1 : x = x.take n ++ x.drop n := (List.take_append_drop n x).symm
      rw [h1]
      congr 1
      have hend := (firstHit_iff w x).mp hhit
      have hend2 := (endsWith_iff x w).mp hend.1
      have hdrop_eq := congrArg (fun l => l.drop (w.length - b)) hend2.2
      simp only [List.drop_drop] at hdrop_eq
      have hidx : x.length - w.length + (w.length - b) = n := by omega
      rw [hidx] at hdrop_eq
      rw [hdrop_eq, ← hb_eq_drop]
    have hno_f : noHit w (List.ofFn f) = true := by
      rw [hof_f, noHit_iff]
      intro j hj
      have hj_lt : j < x.length := by omega
      have htake : u.take j = x.take j := by
        simp only [u, List.take_take]
        rw [min_eq_left (by omega)]
      rw [htake]
      exact ((firstHit_iff w x).mp hhit).2 j hj_lt
    have hres_f : wordResidue h r0 (List.ofFn f) = t := by
      rw [hof_f]
      have h1 : wordResidue h r0 x = forwardResidue h w b (wordResidue h r0 u) := by
        rw [hx_split, wordResidue_append_take h r0 u w hbw]
      have h2 : forwardResidue h w b (wordResidue h r0 u) = forwardResidue h w b t := by
        rw [← h1]
        exact hres
      have h3 := congrArg (previousResidue h w b) h2
      rw [previousResidue_forwardResidue h hh, previousResidue_forwardResidue h hh] at h3
      exact h3
    have hf_mem : f ∈ avoidSet h w r0 t n := by
      simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hno_f, hres_f⟩
    have htake_eq : (List.ofFn f ++ w).take (n + b) = x := by
      rw [hof_f, List.take_append, hulen, Nat.add_sub_cancel_left,
        List.take_of_length_le (by omega), hx_split]
    have hfirst_eq : firstLen f = n + b := by
      apply le_antisymm
      · apply Nat.find_min'
        rw [htake_eq]
        exact ((firstHit_iff w x).mp hhit).1
      · by_contra hlt
        push Not at hlt
        have h1 := hfirst_spec f
        have h2 : (List.ofFn f ++ w).take (firstLen f) = x.take (firstLen f) := by
          rw [← htake_eq, List.take_take, min_eq_left (Nat.le_of_lt hlt)]
        rw [h2] at h1
        have h3 := ((firstHit_iff w x).mp hhit).2 (firstLen f) (by omega)
        rw [h3] at h1
        exact Bool.false_ne_true h1
    refine ⟨f, hf_mem, ?_⟩
    have hb_eq' : firstLen f - n = b := by omega
    have hsigma_eq : ∀ (b1 b2 : ℕ) (g1 : Fin (n + b1) → Bool) (g2 : Fin (n + b2) → Bool),
        b1 = b2 → List.ofFn g1 = List.ofFn g2 → (⟨b1, g1⟩ : Σ b : ℕ, Fin (n + b) → Bool) = ⟨b2, g2⟩ := by
      rintro b1 _ g1 g2 rfl hof
      congr 1
      funext i
      have hi1 : i.1 < (List.ofFn g1).length := by simp
      have hi2 : i.1 < (List.ofFn g2).length := by simp
      have hget : (List.ofFn g1)[i.1]'hi1 = (List.ofFn g2)[i.1]'hi2 := by simp [hof]
      simpa using hget
    refine hsigma_eq (fwd f).1 b (fwd f).2 g hb_eq' ?_
    have hfwd_ofFn : List.ofFn (fwd f).2 = List.ofFn f ++ w.take (firstLen f - n) := by
      simp only [fwd, ofFn_listToFn]
    rw [hfwd_ofFn, hb_eq', hof_f]
    exact hx_split.symm

private lemma border_bijection_mass (h : ℕ) (hh : Odd (h + 1)) (w : List Bool)
    (r0 t : Fin (h + 1)) (n : ℕ) :
    avoidMass h w r0 t n =
      ∑ b ∈ borders w, (2 : ℝ) ^ b * hitMass h w r0 (forwardResidue h w b t) (n + b) := by
  unfold avoidMass hitMass
  have hcard := border_bijection_card h hh w r0 t n
  have hcast : ((avoidSet h w r0 t n).card : ℝ) =
      ∑ b ∈ borders w, ((hitSet h w r0 (forwardResidue h w b t) (n + b)).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_add]
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  field_simp

/-! ### Summing the two identities and matrix equation P * D = 1 -/

private noncomputable def hitProb (h : ℕ) (w : List Bool) (r0 r : Fin (h + 1)) : ℝ :=
  ∑' n, hitMass h w r0 r n

private noncomputable def avoidSum (h : ℕ) (w : List Bool) (r0 t : Fin (h + 1)) : ℝ :=
  ∑' n, avoidMass h w r0 t n

private lemma tsum_hitMass_shift (h : ℕ) {w : List Bool} (hw : w ≠ [])
    (r0 r : Fin (h + 1)) {b : ℕ} (hb : b ≤ w.length) :
    (∑' n, hitMass h w r0 r (n + b)) = hitProb h w r0 r := by
  unfold hitProb
  have hs := summable_hitMass h hw r0 r
  have hsplit := hs.sum_add_tsum_nat_add b
  have hzero : ∑ i ∈ Finset.range b, hitMass h w r0 r i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    exact hitMass_of_lt_length h w r0 r (lt_of_lt_of_le hi hb)
  rw [hzero, zero_add] at hsplit
  exact hsplit

private lemma avoidSum_eq_sum_borders (h : ℕ) (hh : Odd (h + 1)) {w : List Bool} (hw : w ≠ [])
    (r0 t : Fin (h + 1)) :
    avoidSum h w r0 t =
      ∑ b ∈ borders w, (2 : ℝ) ^ b * hitProb h w r0 (forwardResidue h w b t) := by
  unfold avoidSum
  have hfn : avoidMass h w r0 t = fun n =>
      ∑ b ∈ borders w, (2 : ℝ) ^ b * hitMass h w r0 (forwardResidue h w b t) (n + b) := by
    funext n
    exact border_bijection_mass h hh w r0 t n
  rw [hfn, Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro b hb
    rw [tsum_mul_left]
    have hbw : b ≤ w.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    rw [tsum_hitMass_shift h hw r0 (forwardResidue h w b t) hbw]
  · intro b _
    apply Summable.mul_left
    exact (summable_nat_add_iff b).mpr (summable_hitMass h hw r0 (forwardResidue h w b t))

private lemma one_step_tsum (h : ℕ) {w : List Bool} (hw : w ≠ []) (r0 j : Fin (h + 1)) :
    hitProb h w r0 j +
      ∑ t : Fin (h + 1), avoidSum h w r0 t *
        ((if j = t then (1 : ℝ) else 0) -
         (if j = 2 * t then (1 / 2 : ℝ) else 0) -
         (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) =
      if r0 = j then 1 else 0 := by
  have hsA : ∀ t, Summable (avoidMass h w r0 t) := fun t => summable_avoidMass h hw r0 t
  have hsH : Summable (hitMass h w r0 j) := summable_hitMass h hw r0 j
  have h1 : (∑' n, (avoidMass h w r0 j (n + 1) + hitMass h w r0 j (n + 1))) =
      ∑' n, ∑ t : Fin (h + 1), avoidMass h w r0 t n *
        ((if j = 2 * t then (1 / 2 : ℝ) else 0) + (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) := by
    congr 1
    funext n
    exact one_step_mass h w r0 j n
  rw [Summable.tsum_add ((summable_nat_add_iff 1).mpr (hsA j))
        ((summable_nat_add_iff 1).mpr hsH)] at h1
  rw [Summable.tsum_finsetSum (fun t _ => (hsA t).mul_right _)] at h1
  have hA0 := (hsA j).tsum_eq_zero_add
  have hH0 := hsH.tsum_eq_zero_add
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [hitMass_of_lt_length h w r0 j hlen, zero_add] at hH0
  rw [avoidMass_zero h hw r0 j] at hA0
  have hshiftA : (∑' n, avoidMass h w r0 j (n + 1)) =
      avoidSum h w r0 j - (if r0 = j then 1 else 0) := by
    unfold avoidSum
    linarith
  have hshiftH : (∑' n, hitMass h w r0 j (n + 1)) = hitProb h w r0 j := by
    unfold hitProb
    exact hH0.symm
  rw [hshiftA, hshiftH] at h1
  have hrhs : (∑ t : Fin (h + 1), ∑' n, avoidMass h w r0 t n *
        ((if j = 2 * t then (1 / 2 : ℝ) else 0) + (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0))) =
      ∑ t : Fin (h + 1), avoidSum h w r0 t *
        ((if j = 2 * t then (1 / 2 : ℝ) else 0) + (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [tsum_mul_right]
    rfl
  rw [hrhs] at h1
  have hAj : avoidSum h w r0 j =
      ∑ t : Fin (h + 1), avoidSum h w r0 t * (if j = t then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsub : avoidSum h w r0 j -
      ∑ t : Fin (h + 1), avoidSum h w r0 t *
        ((if j = 2 * t then (1 / 2 : ℝ) else 0) + (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) =
      ∑ t : Fin (h + 1), avoidSum h w r0 t *
        ((if j = t then (1 : ℝ) else 0) -
         (if j = 2 * t then (1 / 2 : ℝ) else 0) -
         (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)) := by
    conv_lhs => rw [hAj]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  linarith

private noncomputable def hitMatrix (h : ℕ) (w : List Bool) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  fun r0 r => hitProb h w r0 r

private lemma hitMatrix_mul_borderMatrix (h : ℕ) (hh : Odd (h + 1))
    {w : List Bool} (hw : w ≠ []) :
    hitMatrix h w * (borderMatrix h w).map (Int.cast : ℤ → ℝ) = 1 := by
  ext r0 j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hone := one_step_tsum h hw r0 j
  -- Rewrite avoidSum using border bijection
  have hA_rewrite : ∀ t : Fin (h + 1),
      avoidSum h w r0 t =
        ∑ r : Fin (h + 1), ∑ b ∈ borders w,
          if t = previousResidue h w b r then (2 : ℝ) ^ b * hitProb h w r0 r else 0 := by
    intro t
    rw [avoidSum_eq_sum_borders h hh hw r0 t, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (forwardResidue h w b t)]
    · rw [previousResidue_forwardResidue h hh]
      simp
    · intro r _ hr
      have hne : t ≠ previousResidue h w b r := by
        intro hEq
        exact hr ((previousResidue_eq_iff h hh w b r t).mp hEq.symm)
      rw [if_neg hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  let coeff (t : Fin (h + 1)) : ℝ :=
    (if j = t then (1 : ℝ) else 0) -
    (if j = 2 * t then (1 / 2 : ℝ) else 0) -
    (if j = 2 * t + 1 then (1 / 2 : ℝ) else 0)
  have hsum_eq :
      (∑ t : Fin (h + 1), avoidSum h w r0 t * coeff t) =
        ∑ r : Fin (h + 1), hitProb h w r0 r *
          ∑ b ∈ borders w, (2 : ℝ) ^ b * coeff (previousResidue h w b r) := by
    calc
      (∑ t : Fin (h + 1), avoidSum h w r0 t * coeff t)
          = ∑ t : Fin (h + 1), (∑ r : Fin (h + 1), ∑ b ∈ borders w,
              (if t = previousResidue h w b r then (2 : ℝ) ^ b * hitProb h w r0 r else 0) *
                coeff t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hA_rewrite t, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
      _ = ∑ r : Fin (h + 1), ∑ t : Fin (h + 1), ∑ b ∈ borders w,
            (if t = previousResidue h w b r then (2 : ℝ) ^ b * hitProb h w r0 r else 0) *
              coeff t := Finset.sum_comm
      _ = ∑ r : Fin (h + 1), ∑ b ∈ borders w, ∑ t : Fin (h + 1),
            (if t = previousResidue h w b r then (2 : ℝ) ^ b * hitProb h w r0 r else 0) *
              coeff t := by
            apply Finset.sum_congr rfl
            intro r _
            exact Finset.sum_comm
      _ = ∑ r : Fin (h + 1), hitProb h w r0 r *
            ∑ b ∈ borders w, (2 : ℝ) ^ b * coeff (previousResidue h w b r) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_eq_single (previousResidue h w b r)]
            · simp only [ite_true]
              ring
            · intro t _ ht
              simp [ht]
            · intro hm
              exact absurd (Finset.mem_univ _) hm
  have hP_diag : hitProb h w r0 j =
      ∑ r : Fin (h + 1), hitProb h w r0 r * (if r = j then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hLHS : ∑ r : Fin (h + 1), hitMatrix h w r0 r *
        ((borderMatrix h w).map (Int.cast : ℤ → ℝ)) r j =
      hitProb h w r0 j + ∑ t : Fin (h + 1), avoidSum h w r0 t * coeff t := by
    rw [hsum_eq, hP_diag, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [hitMatrix, Matrix.map_apply, borderMatrix]
    rw [← mul_add]
    congr 1
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hpow : (2 : ℝ) ^ b * (1 / 2 : ℝ) = (2 : ℝ) ^ (b - 1) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    simp only [coeff]
    split_ifs <;> linarith
  rw [hLHS]
  exact hone

/-! ### Determinant nonvanishing and (0, 0) entry of adjugate -/

private lemma adjugate_zero_zero {R : Type*} [CommRing R] {h : ℕ}
    (A : Matrix (Fin (h + 1)) (Fin (h + 1)) R) :
    A.adjugate 0 0 = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (h + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same,
      Fin.succAbove_zero]
    exact congrArg Matrix.det (by
      ext i j
      simp [Matrix.submatrix_apply])
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma borderMatrix_det_ne_zero_and_oddProb (h : ℕ) (hh : Odd (h + 1))
    {w : List Bool} (hw : w ≠ []) :
    (borderMatrix h w).det ≠ 0 ∧
      HasSum (firstHitMass w (h + 1)) (oddProbability h w : ℝ) := by
  set D := borderMatrix h w
  set DR : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ := D.map (Int.cast : ℤ → ℝ)
  set P := hitMatrix h w
  have hPD : P * DR = 1 := hitMatrix_mul_borderMatrix h hh hw
  have hdet_map : DR.det = (D.det : ℝ) := by
    simpa [DR] using ((Int.castRingHom ℝ).map_det D).symm
  have hdet_mul : P.det * DR.det = 1 := by
    rw [← Matrix.det_mul, hPD, Matrix.det_one]
  have hdetR_ne : DR.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
  have hdet_ne : D.det ≠ 0 := by
    intro h0
    apply hdetR_ne
    rw [hdet_map, h0]
    simp
  refine ⟨hdet_ne, ?_⟩
  -- Multiply P * DR = 1 on the right by DR.adjugate
  have hadj : DR.det • P = DR.adjugate := by
    calc
      DR.det • P = P * (DR.det • (1 : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ)) := by
        simp
      _ = P * (DR * DR.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (P * DR) * DR.adjugate := by rw [Matrix.mul_assoc]
      _ = DR.adjugate := by rw [hPD, Matrix.one_mul]
  have h00 : DR.det * P 0 0 = (DR.submatrix Fin.succ Fin.succ).det := by
    have h1 := congrFun (congrFun hadj 0) 0
    simpa [Matrix.smul_apply, smul_eq_mul, adjugate_zero_zero DR] using h1
  have hsub_map : (DR.submatrix Fin.succ Fin.succ).det =
      ((D.submatrix Fin.succ Fin.succ).det : ℝ) := by
    have hsub : DR.submatrix Fin.succ Fin.succ =
        (D.submatrix Fin.succ Fin.succ).map (Int.cast : ℤ → ℝ) := by
      ext i j
      rfl
    rw [hsub]
    simpa using ((Int.castRingHom ℝ).map_det (D.submatrix Fin.succ Fin.succ)).symm
  have hP00 : P 0 0 = (oddProbability h w : ℝ) := by
    simp only [oddProbability, Rat.cast_div, Rat.cast_intCast]
    change P 0 0 = ((D.submatrix Fin.succ Fin.succ).det : ℝ) / (D.det : ℝ)
    rw [eq_div_iff (by exact_mod_cast hdet_ne), mul_comm, ← hdet_map, ← hsub_map]
    exact h00
  have hsum : HasSum (hitMass h w 0 0) (P 0 0) :=
    (summable_hitMass h hw 0 0).hasSum
  have hfn : hitMass h w 0 0 = firstHitMass w (h + 1) := by
    funext n
    exact hitMass_zero_zero h w n
  rw [hfn, hP00] at hsum
  exact hsum

/-! ### Reduction from general modulus 2^v * (h + 1) to odd modulus -/

private lemma firstHit_split_suffix {w xs : List Bool} (h : firstHit w xs = true) :
    xs = xs.take (xs.length - w.length) ++ w := by
  have hend := (endsWith_iff xs w).mp ((firstHit_iff w xs).mp h).1
  conv_lhs => rw [← List.take_append_drop (xs.length - w.length) xs]
  rw [hend.2]

private lemma firstHitMass_eq_zero_of_no_dvd {w : List Bool} {k : ℕ}
    (hnone : ∀ xs : List Bool, firstHit w xs = true → ¬ k ∣ binaryValue xs) :
    firstHitMass w k = fun _ => 0 := by
  funext n
  unfold firstHitMass
  have hempty : (Finset.univ.filter fun f : Fin n → Bool =>
      firstHit w (List.ofFn f) = true ∧ k ∣ binaryValue (List.ofFn f)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _ hf
    exact hnone (List.ofFn f) hf.1 hf.2
  rw [hempty]
  simp

private lemma firstHit_all_false_len_eq {w xs : List Bool}
    (hzero : binaryValue w = 0) (hhit : firstHit w xs = true)
    {v : ℕ} (hv : w.length < v) (hdvd : 2 ^ v ∣ binaryValue xs) :
    xs.length = w.length := by
  have hge := firstHit_len_ge hhit
  by_contra hne
  have hgt : w.length < xs.length := lt_of_le_of_ne hge (Ne.symm hne)
  have hsplit := firstHit_split_suffix hhit
  set m := xs.length - w.length
  have hm : 1 ≤ m := by omega
  set u := xs.take m
  have hulen : u.length = m := List.length_take_of_le (by omega)
  have hu_ne : u ≠ [] := by
    intro h0
    rw [h0] at hulen
    simp at hulen
    omega
  -- Split off the last bit of u
  have hrev_ne : u.reverse ≠ [] := by simp [hu_ne]
  rcases List.exists_cons_of_ne_nil hrev_ne with ⟨c, pr, hpr⟩
  set p := pr.reverse
  have hpc : p ++ [c] = u := by
    have := congrArg List.reverse hpr
    simpa [p] using this.symm
  have hxs : xs = p ++ [c] ++ w := by
    rw [hsplit, ← hpc]
  have hwall : w = List.replicate w.length false := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, ?_⟩
    exact (binaryValue_eq_zero_iff w).mp hzero
  have hc_true : c = true := by
    by_contra hcf
    have hc : c = false := by
      cases c with
      | false => rfl
      | true => exact absurd rfl hcf
    subst hc
    have hshift : [false] ++ w = w ++ [false] := by
      rw [hwall]
      change false :: List.replicate w.length false = List.replicate w.length false ++ [false]
      rw [← List.replicate_succ, List.replicate_succ']
    have hxs2 : xs = (p ++ w) ++ [false] := by
      rw [hxs, List.append_assoc, hshift, ← List.append_assoc]
    have htake : xs.take (xs.length - 1) = p ++ w := by
      rw [hxs2, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.take_left]
    have hj : xs.length - 1 < xs.length := by omega
    have hfalse := ((firstHit_iff w xs).mp hhit).2 (xs.length - 1) hj
    rw [htake, endsWith_of_append] at hfalse
    exact Bool.false_ne_true hfalse.symm
  subst hc_true
  have hval : binaryValue xs = binaryValue p * 2 ^ (w.length + 1) + 2 ^ w.length := by
    rw [hxs, binaryValue_append, hzero, add_zero, binaryValue_append_singleton]
    simp only [ite_true]
    rw [pow_succ]
    ring
  have hpow_dvd : 2 ^ (w.length + 1) ∣ 2 ^ v := Nat.pow_dvd_pow 2 hv
  have hdvd1 : 2 ^ (w.length + 1) ∣ binaryValue xs := dvd_trans hpow_dvd hdvd
  rw [hval] at hdvd1
  have hdvd2 : 2 ^ (w.length + 1) ∣ 2 ^ w.length :=
    (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd1
  have hle := Nat.le_of_dvd (by positivity) hdvd2
  have hlt : 2 ^ w.length < 2 ^ (w.length + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ w.length := by positivity
    omega
  omega

private theorem main_proof : ∀ (w : List Bool) (v h : ℕ), w ≠ [] → Odd (h + 1) →
    (borderMatrix h w).det ≠ 0 ∧
    HasSum (firstHitMass w (2 ^ v * (h + 1))) (probabilityRule v h w : ℝ) := by
  intro w v h hw hh
  rcases borderMatrix_det_ne_zero_and_oddProb h hh hw with ⟨hdet, hodd⟩
  refine ⟨hdet, ?_⟩
  unfold probabilityRule
  split_ifs with hv hdvd hzero
  · -- Case v ≤ w.length and 2^v ∣ binaryValue w
    have hcop : Nat.Coprime (2 ^ v) (h + 1) :=
      (Nat.coprime_two_left.mpr hh).pow_left v
    have hfn : firstHitMass w (2 ^ v * (h + 1)) = firstHitMass w (h + 1) := by
      funext n
      unfold firstHitMass
      congr 3
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hhit, hd⟩
        exact ⟨hhit, dvd_of_mul_left_dvd hd⟩
      · rintro ⟨hhit, hd⟩
        refine ⟨hhit, hcop.mul_dvd_of_dvd_of_dvd ?_ hd⟩
        rw [firstHit_split_suffix hhit, binaryValue_append]
        exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hv) _) hdvd
    rw [hfn]
    exact hodd
  · -- Case v ≤ w.length and ¬ (2^v ∣ binaryValue w)
    have hzero_fn : firstHitMass w (2 ^ v * (h + 1)) = fun _ => 0 := by
      apply firstHitMass_eq_zero_of_no_dvd
      intro xs hhit hd
      have hd2 : 2 ^ v ∣ binaryValue xs := dvd_of_mul_right_dvd hd
      rw [firstHit_split_suffix hhit, binaryValue_append] at hd2
      have hterm : 2 ^ v ∣ binaryValue (xs.take (xs.length - w.length)) * 2 ^ w.length :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hv) _
      exact hdvd ((Nat.dvd_add_right hterm).mp hd2)
    rw [hzero_fn]
    simp [hasSum_zero]
  · -- Case w.length < v and binaryValue w = 0
    have hvlt : w.length < v := lt_of_not_ge hv
    have hfn : firstHitMass w (2 ^ v * (h + 1)) =
        fun n => if n = w.length then 1 / (2 : ℝ) ^ w.length else 0 := by
      funext n
      by_cases hn : n = w.length
      · subst hn
        rw [if_pos rfl]
        unfold firstHitMass
        have hsing : (Finset.univ.filter fun f : Fin w.length → Bool =>
            firstHit w (List.ofFn f) = true ∧
              2 ^ v * (h + 1) ∣ binaryValue (List.ofFn f)) = {listToFn w rfl} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hhit, _⟩
            have hend := (endsWith_iff (List.ofFn f) w).mp ((firstHit_iff w _).mp hhit).1
            have hof : List.ofFn f = w := by
              simpa [List.length_ofFn] using hend.2
            have : listToFn (List.ofFn f) (List.length_ofFn) = listToFn w rfl := by
              funext i
              have hi1 : i.1 < (List.ofFn f).length := by simp
              have hi2 : i.1 < w.length := i.2
              have hget : (List.ofFn f)[i.1]'hi1 = w[i.1]'hi2 := by simp [hof]
              simpa [listToFn] using hget
            rwa [listToFn_ofFn] at this
          · rintro rfl
            rw [ofFn_listToFn, hzero]
            exact ⟨firstHit_self w, dvd_zero _⟩
        rw [hsing, Finset.card_singleton]
        simp
      · rw [if_neg hn]
        unfold firstHitMass
        have hempty : (Finset.univ.filter fun f : Fin n → Bool =>
            firstHit w (List.ofFn f) = true ∧
              2 ^ v * (h + 1) ∣ binaryValue (List.ofFn f)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f _ hf
          have hlen := firstHit_all_false_len_eq hzero hf.1 hvlt (dvd_of_mul_right_dvd hf.2)
          rw [List.length_ofFn] at hlen
          exact hn hlen
        rw [hempty]
        simp
    rw [hfn]
    simpa using hasSum_ite_eq w.length (1 / (2 : ℝ) ^ w.length)
  · -- Case w.length < v and binaryValue w ≠ 0
    have hvlt : w.length < v := lt_of_not_ge hv
    have hzero_fn : firstHitMass w (2 ^ v * (h + 1)) = fun _ => 0 := by
      apply firstHitMass_eq_zero_of_no_dvd
      intro xs hhit hd
      have hd2 : 2 ^ w.length ∣ binaryValue xs :=
        dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hvlt)) (dvd_of_mul_right_dvd hd)
      rw [firstHit_split_suffix hhit, binaryValue_append] at hd2
      have hd_w : 2 ^ w.length ∣ binaryValue w :=
        (Nat.dvd_add_right (dvd_mul_left _ _)).mp hd2
      have hpos : 0 < binaryValue w := Nat.pos_of_ne_zero hzero
      have hle := Nat.le_of_dvd hpos hd_w
      have hlt := binaryValue_lt w
      omega
    rw [hzero_fn]
    simp [hasSum_zero]

end OMA.S_mo_145887_Proof

theorem OMA.solution : type_of% @OMA.S_mo_145887.main :=
  OMA.S_mo_145887_Proof.main_proof


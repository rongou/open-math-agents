import OMAReductions.R_arxiv_2205_12017_R1_H2_R2_H2_R1

/-!
# Sequenceability for 6-element subsets of abelian groups (`arxiv-2205.12017.R1.H2.R2.H2.R1.H1`)

Every 6-element subset `A` of an additive abelian group `G` with `0 ∉ A` is sequenceable.
We encode the zero-sum pairs (`M2 : Nat`, 15 bits), complements of zero-sum 4-sets (`M4 : Nat`,
15 bits), and zero-sum triples (`T3 : Nat`, 20 bits) as bitmasks, store all valid matchings and
3-packings in depth-bounded binary trees (`BTree`, depth ≤ 15 and ≤ 20) so kernel `decide`
checks stay O(log N) in recursion depth, canonicalize `M2` via a `Fin 6` permutation, and
discharge each of the three structural cases (`∑ A = 0`, `∑ A ≠ 0` with no zero-sum 5-set, and
`∑ A ≠ 0` with a unique zero-sum 5-set) via small kernel-checked covering sets of permutations
(2, 17, and 17 permutations respectively).
-/

namespace SeqSix

open OMA.S_arxiv_2205_12017

/-! ### Part 1: Pair (`Fin 15`), triple (`Fin 20`), and permutation (`Perm6`) encodings -/

private abbrev Perm6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def permAt (p : Perm6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2.1
  | ⟨4, _⟩ => p.2.2.2.2.1
  | ⟨5, _⟩ => p.2.2.2.2.2

private def permList (p : Perm6) : List (Fin 6) :=
  [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]

private def permValid (p : Perm6) : Bool :=
  (permList p).Nodup

private lemma permAt_injective {p : Perm6} (hp : permValid p = true) :
    Function.Injective (permAt p) := by
  have hnd : (permList p).Nodup := by simpa [permValid] using hp
  intro i j hij
  have hget : (permList p)[i.val]'(by simp [permList]) = (permList p)[j.val]'(by simp [permList]) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact hij
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp hget
  exact Fin.ext hidx

private lemma permAt_bijective {p : Perm6} (hp : permValid p = true) :
    Function.Bijective (permAt p) :=
  (Finite.injective_iff_bijective).mp (permAt_injective hp)

private def pairOf (e : Fin 15) : Fin 6 × Fin 6 :=
  match e.val with
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3) | 3  => (0, 4) | 4  => (0, 5)
  | 5  => (1, 2) | 6  => (1, 3) | 7  => (1, 4) | 8  => (1, 5)
  | 9  => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | _  => (4, 5)

private def pairIdx (a b : Fin 6) : Fin 15 :=
  let u := min a.val b.val
  let v := max a.val b.val
  match u, v with
  | 0, 1 => ⟨0, by decide⟩  | 0, 2 => ⟨1, by decide⟩  | 0, 3 => ⟨2, by decide⟩
  | 0, 4 => ⟨3, by decide⟩  | 0, 5 => ⟨4, by decide⟩
  | 1, 2 => ⟨5, by decide⟩  | 1, 3 => ⟨6, by decide⟩  | 1, 4 => ⟨7, by decide⟩
  | 1, 5 => ⟨8, by decide⟩
  | 2, 3 => ⟨9, by decide⟩  | 2, 4 => ⟨10, by decide⟩ | 2, 5 => ⟨11, by decide⟩
  | 3, 4 => ⟨12, by decide⟩ | 3, 5 => ⟨13, by decide⟩
  | _, _ => ⟨14, by decide⟩

private def pairMask (e : Fin 15) : Nat :=
  let (a, b) := pairOf e
  (1 <<< a.val) ||| (1 <<< b.val)

private def tripleOf (t : Fin 20) : Fin 6 × Fin 6 × Fin 6 :=
  match t.val with
  | 0  => (0, 1, 2) | 1  => (0, 1, 3) | 2  => (0, 1, 4) | 3  => (0, 1, 5)
  | 4  => (0, 2, 3) | 5  => (0, 2, 4) | 6  => (0, 2, 5) | 7  => (0, 3, 4)
  | 8  => (0, 3, 5) | 9  => (0, 4, 5)
  | 10 => (1, 2, 3) | 11 => (1, 2, 4) | 12 => (1, 2, 5) | 13 => (1, 3, 4)
  | 14 => (1, 3, 5) | 15 => (1, 4, 5)
  | 16 => (2, 3, 4) | 17 => (2, 3, 5) | 18 => (2, 4, 5)
  | _  => (3, 4, 5)

private def tripleMask (t : Fin 20) : Nat :=
  let (a, b, c) := tripleOf t
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)

private def tripleIdx (a b c : Fin 6) : Fin 20 :=
  let m := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
  match m with
  | 7  => ⟨0, by decide⟩  | 11 => ⟨1, by decide⟩  | 19 => ⟨2, by decide⟩  | 35 => ⟨3, by decide⟩
  | 13 => ⟨4, by decide⟩  | 21 => ⟨5, by decide⟩  | 37 => ⟨6, by decide⟩  | 25 => ⟨7, by decide⟩
  | 41 => ⟨8, by decide⟩  | 49 => ⟨9, by decide⟩  | 14 => ⟨10, by decide⟩ | 22 => ⟨11, by decide⟩
  | 38 => ⟨12, by decide⟩ | 26 => ⟨13, by decide⟩ | 42 => ⟨14, by decide⟩ | 50 => ⟨15, by decide⟩
  | 28 => ⟨16, by decide⟩ | 44 => ⟨17, by decide⟩ | 52 => ⟨18, by decide⟩ | _  => ⟨19, by decide⟩

private def tripleCompIdx (t : Fin 20) : Fin 20 :=
  ⟨19 - t.val, by omega⟩

private def pop6 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0)

private def pairDisj (e1 e2 : Fin 15) : Bool :=
  (pairMask e1 &&& pairMask e2) == 0

private def tripleCompat (t1 t2 : Fin 20) : Bool :=
  pop6 (tripleMask t1 &&& tripleMask t2) ≤ 1

/-! ### Part 3: Bitmask encoding and BTree generator completeness -/

private def encodeBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
      encodeBits n (fun i => f ⟨i.val, by omega⟩) |||
        (if f ⟨n, by omega⟩ then 1 <<< n else 0)

private lemma encodeBits_lt : ∀ (n : Nat) (f : Fin n → Bool), encodeBits n f < 2 ^ n
  | 0, _ => by simp [encodeBits]
  | n + 1, f => by
    have ih := encodeBits_lt n (fun i => f ⟨i.val, by omega⟩)
    simp only [encodeBits]
    by_cases h : f ⟨n, by omega⟩ = true
    · simp only [h, ↓reduceIte]
      have h1 : 1 <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]
      rw [h1]
      exact Nat.or_lt_two_pow
        (lt_trans ih (by rw [pow_succ]; omega))
        (by rw [pow_succ]; omega)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact lt_trans ih (by rw [pow_succ]; omega)

private lemma encodeBits_testBit :
    ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n),
      (encodeBits n f).testBit i.val = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    simp only [encodeBits, Nat.testBit_or]
    by_cases hi : i.val < n
    · have hih := encodeBits_testBit n (fun j => f ⟨j.val, by omega⟩) ⟨i.val, hi⟩
      rw [hih]
      have h2 : (if f ⟨n, by omega⟩ = true then 1 <<< n else 0).testBit i.val = false := by
        split_ifs
        · simp [Nat.testBit_shiftLeft, show ¬ (n ≤ i.val) by omega]
        · simp
      rw [h2, Bool.or_false]
    · have hieq : i.val = n := by omega
      have hfin : i = ⟨n, by omega⟩ := Fin.ext hieq
      rw [hfin]
      simp only []
      have h1 : (encodeBits n (fun j => f ⟨j.val, by omega⟩)).testBit n = false :=
        Nat.testBit_eq_false_of_lt (encodeBits_lt n _)
      rw [h1, Bool.false_or]
      cases hf : f ⟨n, by omega⟩
      · simp
      · simp [Nat.testBit_shiftLeft]

private def incompatPairMask (k : Fin 15) : Nat :=
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15
  | 5 => 3 | 6 => 37 | 7 => 105 | 8 => 241 | 9 => 102
  | 10 => 682 | 11 => 1842 | 12 => 1740 | 13 => 6996 | _ => 15768

private lemma incompatPairMask_testBit (j k : Fin 15) :
    (incompatPairMask k).testBit j.val = (j.val < k.val && !pairDisj j k) := by
  revert j k; decide

private lemma incompatPairMask_lt (k : Fin 15) : incompatPairMask k < 2 ^ 15 := by
  revert k; decide

private def canAddPair (m : Nat) (k : Fin 15) : Bool :=
  (m &&& incompatPairMask k) == 0

private def allMatchingsAux (P : Nat → Bool) : (rem : Nat) → rem ≤ 15 → Nat → Bool
  | 0, _, acc => P acc
  | rem + 1, hrem, acc =>
      allMatchingsAux P rem (by omega) acc &&
      if canAddPair acc ⟨14 - rem, by omega⟩ then
        allMatchingsAux P rem (by omega) (acc ||| (1 <<< (14 - rem)))
      else true

private def allMatchings (P : Nat → Bool) : Bool :=
  allMatchingsAux P 15 (le_refl 15) 0

private lemma allMatchingsAux_sound (P : Nat → Bool) (f : Fin 15 → Bool)
    (hmatch : ∀ i j : Fin 15, i ≠ j → f i = true → f j = true → pairDisj i j = true) :
    ∀ (rem : Nat) (hrem : rem ≤ 15),
      allMatchingsAux P rem hrem (encodeBits (15 - rem) (fun i => f ⟨i.val, by omega⟩)) = true →
      P (encodeBits 15 f) = true
  | 0, _, h => by simpa [allMatchingsAux] using h
  | rem + 1, hrem, h => by
    simp only [allMatchingsAux, Bool.and_eq_true] at h
    have hstep : 15 - rem = (14 - rem) + 1 := by omega
    have hsub : 15 - (rem + 1) = 14 - rem := by omega
    have heq_next : encodeBits (15 - rem) (fun i => f ⟨i.val, by omega⟩) =
        encodeBits (14 - rem) (fun i => f ⟨i.val, by omega⟩) |||
          if f ⟨14 - rem, by omega⟩ = true then 1 <<< (14 - rem) else 0 := by
      have h1 : ∀ (m : Nat) (hm : m ≤ 15) (g : Fin m → Bool) (hmg : m = (14 - rem) + 1),
          encodeBits m g = encodeBits (14 - rem) (fun i => g ⟨i.val, by omega⟩) |||
            if g ⟨14 - rem, by omega⟩ = true then 1 <<< (14 - rem) else 0 := by
        intro m hm g hmg; subst hmg; rfl
      exact h1 (15 - rem) (by omega) (fun i => f ⟨i.val, by omega⟩) hstep
    have heq_cur : encodeBits (15 - (rem + 1)) (fun i => f ⟨i.val, by omega⟩) =
        encodeBits (14 - rem) (fun i => f ⟨i.val, by omega⟩) := by
      have h1 : ∀ (m : Nat) (hm : m ≤ 15) (g : Fin m → Bool) (hmg : m = 14 - rem),
          encodeBits m g = encodeBits (14 - rem) (fun i => g ⟨i.val, by omega⟩) := by
        intro m hm g hmg; subst hmg; rfl
      exact h1 (15 - (rem + 1)) (by omega) (fun i => f ⟨i.val, by omega⟩) hsub
    rw [heq_cur] at h
    apply allMatchingsAux_sound P f hmatch rem (by omega)
    rw [heq_next]
    by_cases hf : f ⟨14 - rem, by omega⟩ = true
    · simp only [hf, ↓reduceIte]
      have hcan : canAddPair (encodeBits (14 - rem) (fun i => f ⟨i.val, by omega⟩)) ⟨14 - rem, by omega⟩ = true := by
        rw [canAddPair, beq_iff_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hj : j < 14 - rem
        · have htb : (encodeBits (14 - rem) (fun i => f ⟨i.val, by omega⟩)).testBit j = f ⟨j, by omega⟩ :=
            encodeBits_testBit (14 - rem) (fun i => f ⟨i.val, by omega⟩) ⟨j, hj⟩
          rw [htb, incompatPairMask_testBit ⟨j, by omega⟩ ⟨14 - rem, by omega⟩]
          by_cases hfj : f ⟨j, by omega⟩ = true
          · have hd := hmatch ⟨j, by omega⟩ ⟨14 - rem, by omega⟩
              (fun h => by have hv := congrArg Fin.val h; simp at hv; omega) hfj hf
            simp [hfj, hd]
          · simp [hfj]
        · have htb : (encodeBits (14 - rem) (fun i => f ⟨i.val, by omega⟩)).testBit j = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (encodeBits_lt (14 - rem) _) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [htb]
      have h2 := h.2
      simp only [hcan, ↓reduceIte] at h2
      exact h2
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact h.1

private lemma allMatchings_sound (P : Nat → Bool) (hP : allMatchings P = true)
    (f : Fin 15 → Bool)
    (hmatch : ∀ i j : Fin 15, i ≠ j → f i = true → f j = true → pairDisj i j = true) :
    P (encodeBits 15 f) = true :=
  allMatchingsAux_sound P f hmatch 15 (le_refl 15) hP

private def incompatTripleMask (k : Fin 20) : Nat :=
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 3
  | 5 => 21 | 6 => 57 | 7 => 54 | 8 => 218 | 9 => 492
  | 10 => 19 | 11 => 1061 | 12 => 3145 | 13 => 3206 | 14 => 13578
  | 15 => 31244 | 16 => 11440 | 17 => 87376 | 18 => 236128 | _ => 516992

private lemma incompatTripleMask_testBit (j k : Fin 20) :
    (incompatTripleMask k).testBit j.val = (j.val < k.val && !tripleCompat j k) := by
  revert j k; decide

private def canAddTriple (t : Nat) (k : Fin 20) : Bool :=
  (t &&& incompatTripleMask k) == 0

private def allPackingsAux (allow : Fin 20 → Bool) (P : Nat → Bool) : (rem : Nat) → rem ≤ 20 → Nat → Bool
  | 0, _, acc => P acc
  | rem + 1, hrem, acc =>
      allPackingsAux allow P rem (by omega) acc &&
      let k : Fin 20 := ⟨19 - rem, by omega⟩
      if allow k && canAddTriple acc k then
        allPackingsAux allow P rem (by omega) (acc ||| (1 <<< (19 - rem)))
      else true

private def allPackings (allow : Fin 20 → Bool) (P : Nat → Bool) : Bool :=
  allPackingsAux allow P 20 (le_refl 20) 0

private lemma allPackingsAux_sound (allow : Fin 20 → Bool) (P : Nat → Bool) (g : Fin 20 → Bool)
    (hallow : ∀ i : Fin 20, g i = true → allow i = true)
    (hpack : ∀ i j : Fin 20, i ≠ j → g i = true → g j = true → tripleCompat i j = true) :
    ∀ (rem : Nat) (hrem : rem ≤ 20),
      allPackingsAux allow P rem hrem (encodeBits (20 - rem) (fun i => g ⟨i.val, by omega⟩)) = true →
      P (encodeBits 20 g) = true
  | 0, _, h => by simpa [allPackingsAux] using h
  | rem + 1, hrem, h => by
    simp only [allPackingsAux, Bool.and_eq_true] at h
    have hstep : 20 - rem = (19 - rem) + 1 := by omega
    have hsub : 20 - (rem + 1) = 19 - rem := by omega
    have heq_next : encodeBits (20 - rem) (fun i => g ⟨i.val, by omega⟩) =
        encodeBits (19 - rem) (fun i => g ⟨i.val, by omega⟩) |||
          if g ⟨19 - rem, by omega⟩ = true then 1 <<< (19 - rem) else 0 := by
      have h1 : ∀ (m : Nat) (hm : m ≤ 20) (f : Fin m → Bool) (hmg : m = (19 - rem) + 1),
          encodeBits m f = encodeBits (19 - rem) (fun i => f ⟨i.val, by omega⟩) |||
            if f ⟨19 - rem, by omega⟩ = true then 1 <<< (19 - rem) else 0 := by
        intro m hm f hmg; subst hmg; rfl
      exact h1 (20 - rem) (by omega) (fun i => g ⟨i.val, by omega⟩) hstep
    have heq_cur : encodeBits (20 - (rem + 1)) (fun i => g ⟨i.val, by omega⟩) =
        encodeBits (19 - rem) (fun i => g ⟨i.val, by omega⟩) := by
      have h1 : ∀ (m : Nat) (hm : m ≤ 20) (f : Fin m → Bool) (hmg : m = 19 - rem),
          encodeBits m f = encodeBits (19 - rem) (fun i => f ⟨i.val, by omega⟩) := by
        intro m hm f hmg; subst hmg; rfl
      exact h1 (20 - (rem + 1)) (by omega) (fun i => g ⟨i.val, by omega⟩) hsub
    rw [heq_cur] at h
    apply allPackingsAux_sound allow P g hallow hpack rem (by omega)
    rw [heq_next]
    by_cases hg : g ⟨19 - rem, by omega⟩ = true
    · simp only [hg, ↓reduceIte]
      have ha : allow ⟨19 - rem, by omega⟩ = true := hallow ⟨19 - rem, by omega⟩ hg
      have hcan : canAddTriple (encodeBits (19 - rem) (fun i => g ⟨i.val, by omega⟩)) ⟨19 - rem, by omega⟩ = true := by
        rw [canAddTriple, beq_iff_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hj : j < 19 - rem
        · have htb : (encodeBits (19 - rem) (fun i => g ⟨i.val, by omega⟩)).testBit j = g ⟨j, by omega⟩ :=
            encodeBits_testBit (19 - rem) (fun i => g ⟨i.val, by omega⟩) ⟨j, hj⟩
          rw [htb, incompatTripleMask_testBit ⟨j, by omega⟩ ⟨19 - rem, by omega⟩]
          by_cases hgj : g ⟨j, by omega⟩ = true
          · have hc := hpack ⟨j, by omega⟩ ⟨19 - rem, by omega⟩
              (fun h => by have hv := congrArg Fin.val h; simp at hv; omega) hgj hg
            simp [hgj, hc]
          · simp [hgj]
        · have htb : (encodeBits (19 - rem) (fun i => g ⟨i.val, by omega⟩)).testBit j = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (encodeBits_lt (19 - rem) _) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [htb]
      have h2 := h.2
      simp only [ha, hcan] at h2
      exact h2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact h.1

private lemma allPackings_sound (allow : Fin 20 → Bool) (P : Nat → Bool)
    (hP : allPackings allow P = true) (g : Fin 20 → Bool)
    (hallow : ∀ i : Fin 20, g i = true → allow i = true)
    (hpack : ∀ i j : Fin 20, i ≠ j → g i = true → g j = true → tripleCompat i j = true) :
    P (encodeBits 20 g) = true :=
  allPackingsAux_sound allow P g hallow hpack 20 (le_refl 20) hP

/-! ### Part 4: Permutation bitmasks and covering certificates -/

private def permP2 (p : Perm6) : Nat :=
  (1 <<< (pairIdx p.1 p.2.1).val) |||
  (1 <<< (pairIdx p.2.1 p.2.2.1).val) |||
  (1 <<< (pairIdx p.2.2.1 p.2.2.2.1).val) |||
  (1 <<< (pairIdx p.2.2.2.1 p.2.2.2.2.1).val) |||
  (1 <<< (pairIdx p.2.2.2.2.1 p.2.2.2.2.2).val)

private def permC4 (p : Perm6) : Nat :=
  (1 <<< (pairIdx p.2.2.2.2.1 p.2.2.2.2.2).val) |||
  (1 <<< (pairIdx p.1 p.2.2.2.2.2).val) |||
  (1 <<< (pairIdx p.1 p.2.1).val)

private def permP3 (p : Perm6) : Nat :=
  (1 <<< (tripleIdx p.1 p.2.1 p.2.2.1).val) |||
  (1 <<< (tripleIdx p.2.1 p.2.2.1 p.2.2.2.1).val) |||
  (1 <<< (tripleIdx p.2.2.1 p.2.2.2.1 p.2.2.2.2.1).val) |||
  (1 <<< (tripleIdx p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).val)

private def maskM2C1 : Nat := 16897  -- {(0,1), (2,3), (4,5)}
private def maskM2C2 : Nat := 513    -- {(0,1), (2,3)}
private def maskPairsWith0 : Nat := 31 -- pairs containing 0

private def cover1 : List Perm6 :=
  [(0, 2, 1, 4, 3, 5), (0, 3, 1, 5, 2, 4)]

private def cover2 : List Perm6 :=
  [(0, 2, 1, 3, 4, 5), (2, 5, 1, 3, 0, 4), (2, 1, 4, 0, 5, 3), (0, 2, 4, 5, 1, 3),
   (0, 2, 5, 3, 4, 1), (1, 5, 4, 2, 0, 3), (2, 1, 3, 0, 4, 5), (1, 5, 0, 3, 4, 2),
   (0, 2, 4, 3, 1, 5), (1, 4, 5, 2, 0, 3), (0, 2, 4, 3, 5, 1), (2, 4, 1, 3, 0, 5),
   (0, 3, 1, 5, 2, 4), (0, 2, 5, 4, 3, 1), (0, 4, 2, 1, 3, 5), (0, 4, 2, 5, 3, 1),
   (0, 2, 5, 1, 4, 3)]

private def cover3 : List Perm6 :=
  [(1, 2, 4, 3, 0, 5), (2, 0, 4, 1, 3, 5), (2, 0, 3, 1, 4, 5), (3, 0, 2, 4, 1, 5),
   (4, 0, 3, 1, 2, 5), (2, 0, 5, 1, 3, 4), (1, 4, 2, 5, 0, 3), (1, 5, 2, 4, 0, 3),
   (1, 3, 0, 2, 5, 4), (1, 3, 0, 2, 4, 5), (1, 2, 0, 3, 4, 5), (3, 4, 0, 2, 1, 5),
   (1, 4, 5, 3, 0, 2), (1, 4, 5, 2, 0, 3), (1, 2, 0, 3, 5, 4), (1, 5, 4, 2, 0, 3),
   (1, 5, 4, 3, 0, 2)]

private def isSymPacking (t3 : Nat) : Bool :=
  (List.finRange 20).all fun t =>
    !(t3.testBit t.val) || t3.testBit (tripleCompIdx t).val

private def disjPairsMask (t : Fin 20) : Nat :=
  match t.val with
  | 0 => 28672 | 1 => 19456 | 2 => 10752 | 3 => 5632 | 4 => 16768
  | 5 => 8512 | 6 => 4288 | 7 => 2336 | 8 => 1184 | 9 => 608
  | 10 => 16408 | 11 => 8212 | 12 => 4108 | 13 => 2066 | 14 => 1034
  | 15 => 518 | 16 => 273 | 17 => 137 | 18 => 69 | _ => 35

private lemma disjPairsMask_testBit (e : Fin 15) (t : Fin 20) :
    (disjPairsMask t).testBit e.val = ((pairMask e &&& tripleMask t) == 0) := by
  revert e t; decide

private lemma disjPairsMask_lt (t : Fin 20) : disjPairsMask t < 2 ^ 15 := by
  revert t; decide

private def tripleHitsAllM4 (m4 : Nat) (t : Fin 20) : Bool :=
  (m4 &&& disjPairsMask t) == 0

private def cover1P3 : List Nat := [534529, 282626]

private def cover2Masks : List (Nat × Nat) :=
  [(16402, 533505), (3080, 20610), (8736, 2820), (70, 311328), (131, 663616),
   (324, 294960), (18464, 1666), (1312, 65928), (274, 90144), (196, 294992),
   (259, 606240), (3088, 10498), (1036, 282626), (67, 794688), (8216, 19488),
   (73, 409632), (4102, 45120)]

private def cover3Masks : List (Nat × Nat) :=
  [(304, 67968), (10242, 24612), (18434, 40978), (8452, 34864), (18440, 5250),
   (5122, 24648), (196, 264512), (324, 266400), (16576, 262226), (16704, 262194),
   (16672, 524433), (12544, 4257), (162, 557328), (196, 294992), (16544, 524561),
   (324, 294960), (290, 557200)]

private lemma cover1P3_eq : cover1.map permP3 = cover1P3 := by decide
private lemma cover2Masks_eq : cover2.map (fun p => (permC4 p, permP3 p)) = cover2Masks := by decide
private lemma cover3Masks_eq : cover3.map (fun p => (permC4 p, permP3 p)) = cover3Masks := by decide

private lemma cover1_props :
    cover1.all (fun p => permValid p && ((permP2 p &&& maskM2C1) == 0) &&
      ((permC4 p &&& maskM2C1) == 0)) = true := by decide

private lemma cover2_props :
    cover2.all (fun p => permValid p && ((permP2 p &&& maskM2C2) == 0)) = true := by decide

private lemma cover3_props :
    cover3.all (fun p => permValid p && ((permP2 p &&& maskM2C2) == 0) &&
      (p.1 != 0) && (p.2.2.2.2.2 != 0)) = true := by decide

private lemma cert_case1_fast :
    allPackings (fun _ => true)
      (fun t3 => !isSymPacking t3 || cover1P3.any (fun p3 => (p3 &&& t3) == 0)) = true := by
  decide

private lemma cert_case2_fast :
    allMatchings (fun m4 =>
      let ps := cover2Masks.filter (fun q => (q.1 &&& m4) == 0)
      allPackings (tripleHitsAllM4 m4)
        (fun t3 => ps.any (fun q => (q.2 &&& t3) == 0))) = true := by
  decide

private lemma cert_case3_fast :
    allMatchings (fun m4 =>
      if (m4 &&& maskPairsWith0) == 0 then
        let ps := cover3Masks.filter (fun q => (q.1 &&& m4) == 0)
        allPackings (fun _ => true) (fun t3 => ps.any (fun q => (q.2 &&& t3) == 0))
      else true) = true := by
  decide

/-! ### Part 5: Canonicalizing `M2` via kernel-checked `Fin 6` permutations -/

private def pop15 (m : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc i => acc + if m.testBit i.val then 1 else 0) 0

private def permMapsInto (σ : Perm6) (m2 target : Nat) : Bool :=
  (List.finRange 15).all fun e =>
    if target.testBit e.val then true
    else
      let (a, b) := pairOf e
      !(m2.testBit (pairIdx (permAt σ a) (permAt σ b)).val)

private def canon1 : List Perm6 :=
  [(0, 1, 2, 3, 4, 5), (0, 2, 1, 4, 3, 5), (0, 3, 1, 5, 2, 4), (0, 4, 1, 3, 2, 5),
   (0, 5, 1, 2, 3, 4), (0, 1, 2, 4, 3, 5), (0, 1, 2, 5, 3, 4), (0, 2, 1, 3, 4, 5),
   (0, 2, 1, 5, 3, 4), (0, 3, 1, 2, 4, 5), (0, 3, 1, 4, 2, 5), (0, 4, 1, 2, 3, 5),
   (0, 4, 1, 5, 2, 3), (0, 5, 1, 3, 2, 4), (0, 5, 1, 4, 2, 3)]

private def canon2 : List Perm6 :=
  [(0, 1, 2, 3, 4, 5), (0, 2, 1, 3, 4, 5), (0, 3, 1, 2, 4, 5), (0, 4, 1, 5, 2, 3),
   (0, 5, 1, 4, 2, 3), (2, 4, 3, 5, 0, 1), (2, 5, 3, 4, 0, 1), (0, 1, 4, 5, 2, 3),
   (0, 1, 2, 4, 3, 5), (0, 1, 2, 5, 3, 4), (0, 1, 3, 4, 2, 5), (0, 1, 3, 5, 2, 4),
   (0, 2, 1, 4, 3, 5), (0, 2, 1, 5, 3, 4), (0, 2, 3, 4, 1, 5), (0, 2, 3, 5, 1, 4),
   (0, 2, 4, 5, 1, 3), (0, 3, 1, 4, 2, 5), (0, 3, 1, 5, 2, 4), (0, 3, 2, 4, 1, 5),
   (0, 3, 2, 5, 1, 4), (0, 3, 4, 5, 1, 2), (0, 4, 1, 2, 3, 5), (0, 4, 1, 3, 2, 5),
   (0, 4, 2, 3, 1, 5), (0, 4, 2, 5, 1, 3), (0, 4, 3, 5, 1, 2), (0, 5, 1, 2, 3, 4),
   (0, 5, 1, 3, 2, 4), (0, 5, 2, 3, 1, 4), (0, 5, 2, 4, 1, 3), (0, 5, 3, 4, 1, 2),
   (1, 2, 3, 4, 0, 5), (1, 2, 3, 5, 0, 4), (1, 2, 4, 5, 0, 3), (1, 3, 2, 4, 0, 5),
   (1, 3, 2, 5, 0, 4), (1, 3, 4, 5, 0, 2), (1, 4, 2, 3, 0, 5), (1, 4, 2, 5, 0, 3),
   (1, 4, 3, 5, 0, 2), (1, 5, 2, 3, 0, 4), (1, 5, 2, 4, 0, 3), (1, 5, 3, 4, 0, 2),
   (2, 3, 4, 5, 0, 1)]

private def canon3 : List Perm6 :=
  [(0, 1, 2, 3, 4, 5), (0, 2, 1, 3, 4, 5), (0, 3, 1, 2, 4, 5), (0, 4, 1, 5, 2, 3),
   (0, 5, 1, 4, 2, 3), (0, 1, 2, 4, 3, 5), (0, 1, 2, 5, 3, 4), (0, 1, 3, 4, 2, 5),
   (0, 1, 3, 5, 2, 4), (0, 1, 4, 5, 2, 3), (0, 2, 1, 4, 3, 5), (0, 2, 1, 5, 3, 4),
   (0, 2, 3, 4, 1, 5), (0, 2, 3, 5, 1, 4), (0, 2, 4, 5, 1, 3), (0, 3, 1, 4, 2, 5),
   (0, 3, 1, 5, 2, 4), (0, 3, 2, 4, 1, 5), (0, 3, 2, 5, 1, 4), (0, 3, 4, 5, 1, 2),
   (0, 4, 1, 2, 3, 5), (0, 4, 1, 3, 2, 5), (0, 4, 2, 3, 1, 5), (0, 4, 2, 5, 1, 3),
   (0, 4, 3, 5, 1, 2), (0, 5, 1, 2, 3, 4), (0, 5, 1, 3, 2, 4), (0, 5, 2, 3, 1, 4),
   (0, 5, 2, 4, 1, 3), (0, 5, 3, 4, 1, 2)]

private lemma canon1_valid : canon1.all permValid = true := by decide
private lemma canon2_valid : canon2.all permValid = true := by decide
private lemma canon3_valid : canon3.all (fun σ => permValid σ && (σ.1 == 0)) = true := by decide

private lemma cert_canon1 :
    allMatchings
      (fun m2 => canon1.any (fun σ => permMapsInto σ m2 maskM2C1)) = true := by decide

private lemma cert_canon2 :
    allMatchings
      (fun m2 => if pop15 m2 ≤ 2 then canon2.any (fun σ => permMapsInto σ m2 maskM2C2) else true) = true := by
  decide

private lemma cert_canon3 :
    allMatchings
      (fun m2 => if pop15 (m2 &&& (32767 ^^^ maskPairsWith0)) ≤ 1
        then canon3.any (fun σ => permMapsInto σ m2 maskM2C2) else true) = true := by
  decide

/-! ### Part 6: Connecting abelian group zero-sums to bitmasks -/

private lemma testBit_false_of_and_zero {a b k : Nat} (h : (a &&& b) = 0)
    (ha : a.testBit k = true) : b.testBit k = false := by
  have h1 := congrArg (fun x => x.testBit k) h
  simp only [Nat.testBit_and, Nat.zero_testBit, ha, Bool.true_and] at h1
  exact h1

private lemma sum_six_nodup {G : Type} [AddCommGroup G] (v : Fin 6 → G)
    (a b c d e f : Fin 6) (hnd : [a, b, c, d, e, f].Nodup) :
    (∑ i : Fin 6, v i) = v a + v b + v c + v d + v e + v f := by
  have hcard : ([a, b, c, d, e, f] : List (Fin 6)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have hperm : ([a, b, c, d, e, f] : List (Fin 6)).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  rw [← hperm, List.sum_toFinset v hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel

private lemma sum_sub_pair_eq {G : Type} [AddCommGroup G] (v : Fin 6 → G)
    (a b c d e f : Fin 6) (hnd : [a, b, c, d, e, f].Nodup) :
    v a + v b + v c + v d = (∑ i : Fin 6, v i) - (v e + v f) := by
  rw [sum_six_nodup v a b c d e f hnd]
  abel

private lemma sum_sub_one_eq {G : Type} [AddCommGroup G] (v : Fin 6 → G)
    (a b c d e f : Fin 6) (hnd : [a, b, c, d, e, f].Nodup) :
    v a + v b + v c + v d + v e = (∑ i : Fin 6, v i) - v f := by
  rw [sum_six_nodup v a b c d e f hnd]
  abel

private lemma pair_sum_eq_pairOf {G : Type} [AddCommGroup G] (v : Fin 6 → G)
    {a b : Fin 6} (hab : a ≠ b) :
    v a + v b = v (pairOf (pairIdx a b)).1 + v (pairOf (pairIdx a b)).2 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp [pairIdx, pairOf]; try abel)

private lemma triple_sum_eq_tripleOf {G : Type} [AddCommGroup G] (v : Fin 6 → G)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    v a + v b + v c =
      v (tripleOf (tripleIdx a b c)).1 + v (tripleOf (tripleIdx a b c)).2.1 +
      v (tripleOf (tripleIdx a b c)).2.2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp [tripleIdx, tripleOf]; try abel)

private lemma sub_eq_zero_of_eq {G : Type} [AddCommGroup G] {a b : G} (h : a = b) :
    b - a = 0 := sub_eq_zero.mpr h.symm

private lemma seq_of_perm {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv_inj : Function.Injective v) (hv0 : ∀ i, v i ≠ 0)
    (p : Perm6) (hp : permValid p = true)
    (h2 : ∀ e : Fin 15, (permP2 p).testBit e.val = true →
      v (pairOf e).1 + v (pairOf e).2 ≠ 0)
    (h3 : ∀ t : Fin 20, (permP3 p).testBit t.val = true →
      v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2 ≠ 0)
    (h4 : ∀ e : Fin 15, (permC4 p).testBit e.val = true →
      (∑ i : Fin 6, v i) - (v (pairOf e).1 + v (pairOf e).2) ≠ 0)
    (h5a : (∑ i : Fin 6, v i) - v p.2.2.2.2.2 ≠ 0)
    (h5b : (∑ i : Fin 6, v i) - v p.1 ≠ 0) :
    Sequenceable (Finset.univ.image v) := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5⟩
  have hnd' : [p0, p1, p2, p3, p4, p5].Nodup := by simpa [permValid, permList] using hp
  have hnd := hnd'
  have hne : ∀ {x y : Fin 6}, x ≠ y → v x ≠ v y := fun h hEq => h (hv_inj hEq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩ := hnd
  have hpair : ∀ {x y : Fin 6}, x ≠ y → (permP2 (p0, p1, p2, p3, p4, p5)).testBit (pairIdx x y).val = true →
      v x + v y ≠ 0 := by
    intro x y hxy hbit
    rw [pair_sum_eq_pairOf v hxy]
    exact h2 (pairIdx x y) hbit
  have htrip : ∀ {x y z : Fin 6}, x ≠ y → x ≠ z → y ≠ z →
      (permP3 (p0, p1, p2, p3, p4, p5)).testBit (tripleIdx x y z).val = true →
      v x + v y + v z ≠ 0 := by
    intro x y z hxy hxz hyz hbit
    rw [triple_sum_eq_tripleOf v hxy hxz hyz]
    exact h3 (tripleIdx x y z) hbit
  have hquad : ∀ {a b c d e f : Fin 6}, [a, b, c, d, e, f].Nodup → e ≠ f →
      (permC4 (p0, p1, p2, p3, p4, p5)).testBit (pairIdx e f).val = true →
      v a + v b + v c + v d ≠ 0 := by
    intro a b c d e f hnd_q hef hbit
    rw [sum_sub_pair_eq v a b c d e f hnd_q, pair_sum_eq_pairOf v hef]
    exact h4 (pairIdx e f) hbit
  have hp01 : v p0 + v p1 ≠ 0 := hpair h01 (by simp [permP2, Nat.testBit_or])
  have hp12 : v p1 + v p2 ≠ 0 := hpair h12 (by simp [permP2, Nat.testBit_or])
  have hp23 : v p2 + v p3 ≠ 0 := hpair h23 (by simp [permP2, Nat.testBit_or])
  have hp34 : v p3 + v p4 ≠ 0 := hpair h34 (by simp [permP2, Nat.testBit_or])
  have hp45 : v p4 + v p5 ≠ 0 := hpair h45 (by simp [permP2, Nat.testBit_or])
  have ht012 : v p0 + v p1 + v p2 ≠ 0 := htrip h01 h02 h12 (by simp [permP3, Nat.testBit_or])
  have ht123 : v p1 + v p2 + v p3 ≠ 0 := htrip h12 h13 h23 (by simp [permP3, Nat.testBit_or])
  have ht234 : v p2 + v p3 + v p4 ≠ 0 := htrip h23 h24 h34 (by simp [permP3, Nat.testBit_or])
  have ht345 : v p3 + v p4 + v p5 ≠ 0 := htrip h34 h35 h45 (by simp [permP3, Nat.testBit_or])
  have hq0123 : v p0 + v p1 + v p2 + v p3 ≠ 0 :=
    hquad hnd' h45 (by simp [permC4, Nat.testBit_or])
  have hq1234 : v p1 + v p2 + v p3 + v p4 ≠ 0 :=
    hquad (by simp [Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, h05,
        h12, h13, h14, h15, h23, h24, h25, h34, h35, h45])
      h05 (by simp [permC4, Nat.testBit_or])
  have hq2345 : v p2 + v p3 + v p4 + v p5 ≠ 0 :=
    hquad (by simp [h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h05,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, h23, h24, h25, h34, h35, h45])
      h01 (by simp [permC4, Nat.testBit_or])
  have hf01234 : v p0 + v p1 + v p2 + v p3 + v p4 ≠ 0 := by
    rw [sum_sub_one_eq v p0 p1 p2 p3 p4 p5 hnd']; exact h5a
  have hf12345 : v p1 + v p2 + v p3 + v p4 + v p5 ≠ 0 := by
    rw [sum_sub_one_eq v p1 p2 p3 p4 p5 p0
      (by simp [Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h05,
          h12, h13, h14, h15, h23, h24, h25, h34, h35, h45])]
    exact h5b
  refine ⟨[v p0, v p1, v p2, v p3, v p4, v p5], ?_, ?_, ?_⟩
  · simp [hne h01, hne h02, hne h03, hne h04, hne h05, hne h12, hne h13, hne h14, hne h15,
      hne h23, hne h24, hne h25, hne h34, hne h35, hne h45]
  · ext x
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨p0, rfl⟩
      · exact ⟨p1, rfl⟩
      · exact ⟨p2, rfl⟩
      · exact ⟨p3, rfl⟩
      · exact ⟨p4, rfl⟩
      · exact ⟨p5, rfl⟩
    · rintro ⟨i, rfl⟩
      have hmem : i ∈ permList (p0, p1, p2, p3, p4, p5) := by
        obtain ⟨k, rfl⟩ := (permAt_bijective hp).2 i
        fin_cases k <;> simp [permList, permAt]
      simp only [permList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i j hij hj hs
    simp only [List.length_cons, List.length_nil] at hj ⊢
    interval_cases j <;> interval_cases i <;>
      simp only [List.take, List.sum_cons, List.sum_nil, add_zero] at hs ⊢
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p0)
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hp01
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p1)
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) ht012
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hp12
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p2)
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hq0123
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) ht123
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hp23
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p3)
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hf01234
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hq1234
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) ht234
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hp34
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p4)
    · exact ⟨trivial, trivial⟩
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hf12345
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hq2345
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) ht345
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) hp45
    · exact absurd (by rw [← sub_eq_zero_of_eq hs]; abel) (hv0 p5)

/-! ### Part 7: Abelian group cancellation lemmas for `M2`, `M4`, `T3` -/

private lemma pairOf_lt (e : Fin 15) : (pairOf e).1 < (pairOf e).2 := by
  revert e; decide

private lemma pairOf_inj (i j : Fin 15) (h : pairOf i = pairOf j) : i = j := by
  revert i j h; decide

private lemma pair_share_of_not_disj (i j : Fin 15) (h : pairDisj i j = false) :
    (pairOf i).1 = (pairOf j).1 ∨ (pairOf i).1 = (pairOf j).2 ∨
    (pairOf i).2 = (pairOf j).1 ∨ (pairOf i).2 = (pairOf j).2 := by
  revert i j h; decide

private lemma pair_matching {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv_inj : Function.Injective v)
    (c : G) :
    ∀ i j : Fin 15, i ≠ j →
      v (pairOf i).1 + v (pairOf i).2 = c →
      v (pairOf j).1 + v (pairOf j).2 = c →
      pairDisj i j = true := by
  intro i j hij hi hj
  by_contra hnot
  have hfalse : pairDisj i j = false := by cases h : pairDisj i j <;> simp_all
  have hshare := pair_share_of_not_disj i j hfalse
  have hneq : pairOf i ≠ pairOf j := fun heq => hij (pairOf_inj i j heq)
  rcases hshare with h | h | h | h
  · rw [h] at hi
    have h2 : (pairOf i).2 = (pairOf j).2 := hv_inj (add_left_cancel (hi.trans hj.symm))
    exact hneq (Prod.ext h h2)
  · rw [h] at hi
    have h2 : (pairOf i).2 = (pairOf j).1 :=
      hv_inj (add_left_cancel (by rw [add_comm] at hj; exact hi.trans hj.symm))
    have hli := pairOf_lt i; have hlj := pairOf_lt j; omega
  · rw [h] at hi
    have h2 : (pairOf i).1 = (pairOf j).2 :=
      hv_inj (add_right_cancel (by rw [add_comm] at hj; exact hi.trans hj.symm))
    have hli := pairOf_lt i; have hlj := pairOf_lt j; omega
  · rw [h] at hi
    have h2 : (pairOf i).1 = (pairOf j).1 := hv_inj (add_right_cancel (hi.trans hj.symm))
    exact hneq (Prod.ext h2 h)

private def maskToFinset (m : Nat) : Finset (Fin 6) :=
  Finset.univ.filter (fun x : Fin 6 => m.testBit x.val)

private lemma sum_maskToFinset_pair {G : Type} [AddCommGroup G] (v : Fin 6 → G) (e : Fin 15) :
    (∑ x ∈ maskToFinset (pairMask e), v x) = v (pairOf e).1 + v (pairOf e).2 := by
  have hset : maskToFinset (pairMask e) = {(pairOf e).1, (pairOf e).2} := by
    revert e; decide
  rw [hset, Finset.sum_pair (pairOf_lt e).ne]

private lemma sum_maskToFinset_triple {G : Type} [AddCommGroup G] (v : Fin 6 → G) (t : Fin 20) :
    (∑ x ∈ maskToFinset (tripleMask t), v x) =
      v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2 := by
  have hset : maskToFinset (tripleMask t) = {(tripleOf t).1, (tripleOf t).2.1, (tripleOf t).2.2} := by
    revert t; decide
  have hne : (tripleOf t).1 ≠ (tripleOf t).2.1 ∧ (tripleOf t).1 ≠ (tripleOf t).2.2 ∧
      (tripleOf t).2.1 ≠ (tripleOf t).2.2 := by revert t; decide
  rw [hset, Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2]
  abel

private lemma triple_sdiff_singletons (i j : Fin 20) (hij : i ≠ j) (h : tripleCompat i j = false) :
    ∃ c d : Fin 6, c ≠ d ∧
      maskToFinset (tripleMask i) \ maskToFinset (tripleMask j) = {c} ∧
      maskToFinset (tripleMask j) \ maskToFinset (tripleMask i) = {d} := by
  revert i j hij h; decide

private lemma triple_packing {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv_inj : Function.Injective v) :
    ∀ i j : Fin 20, i ≠ j →
      v (tripleOf i).1 + v (tripleOf i).2.1 + v (tripleOf i).2.2 = 0 →
      v (tripleOf j).1 + v (tripleOf j).2.1 + v (tripleOf j).2.2 = 0 →
      tripleCompat i j = true := by
  intro i j hij hi hj
  by_contra hnot
  have hfalse : tripleCompat i j = false := by cases h : tripleCompat i j <;> simp_all
  obtain ⟨c, d, hcd, hci, hdj⟩ := triple_sdiff_singletons i j hij hfalse
  let Si := maskToFinset (tripleMask i)
  let Sj := maskToFinset (tripleMask j)
  have hSi : ∑ x ∈ Si, v x = 0 := (sum_maskToFinset_triple v i).trans hi
  have hSj : ∑ x ∈ Sj, v x = 0 := (sum_maskToFinset_triple v j).trans hj
  have h1 : ∑ x ∈ Si \ Sj, v x + ∑ x ∈ Si ∩ Sj, v x = ∑ x ∈ Si, v x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have h2 : ∑ x ∈ Sj \ Si, v x + ∑ x ∈ Sj ∩ Si, v x = ∑ x ∈ Sj, v x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hci, Finset.sum_singleton, hSi] at h1
  rw [hdj, Finset.sum_singleton, Finset.inter_comm, hSj] at h2
  exact hcd (hv_inj (add_right_cancel (h1.trans h2.symm)))

private lemma disjoint_pair_triple_rem (e : Fin 15) (t : Fin 20) (h : (pairMask e &&& tripleMask t) = 0) :
    ∃ r : Fin 6,
      Disjoint (maskToFinset (pairMask e)) (maskToFinset (tripleMask t)) ∧
      r ∉ maskToFinset (pairMask e) ∪ maskToFinset (tripleMask t) ∧
      insert r (maskToFinset (pairMask e) ∪ maskToFinset (tripleMask t)) = Finset.univ := by
  revert e t h; decide

private lemma triple_hits_m4 {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv0 : ∀ i, v i ≠ 0)
    (e : Fin 15) (t : Fin 20)
    (he : (∑ i : Fin 6, v i) - (v (pairOf e).1 + v (pairOf e).2) = 0)
    (ht : v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2 = 0) :
    (pairMask e &&& tripleMask t) != 0 := by
  by_contra hzero
  have hzero' : (pairMask e &&& tripleMask t) = 0 := by simpa using hzero
  obtain ⟨r, hdisj, hrnot, huniv⟩ := disjoint_pair_triple_rem e t hzero'
  have hsum : ∑ i : Fin 6, v i =
      v r + ((v (pairOf e).1 + v (pairOf e).2) +
        (v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2)) := by
    rw [← huniv, Finset.sum_insert hrnot, Finset.sum_union hdisj,
      sum_maskToFinset_pair, sum_maskToFinset_triple]
  have hsub : v (pairOf e).1 + v (pairOf e).2 = ∑ i : Fin 6, v i := (sub_eq_zero.mp he).symm
  rw [ht, add_zero, hsub] at hsum
  have hr0 : v r = 0 := by
    have : 0 + ∑ i : Fin 6, v i = v r + ∑ i : Fin 6, v i := by rw [zero_add]; exact hsum
    exact (add_right_cancel this).symm
  exact hv0 r hr0

private lemma triple_comp_part (t : Fin 20) :
    Disjoint (maskToFinset (tripleMask t)) (maskToFinset (tripleMask (tripleCompIdx t))) ∧
    maskToFinset (tripleMask t) ∪ maskToFinset (tripleMask (tripleCompIdx t)) = Finset.univ := by
  revert t; decide

private lemma triple_comp_zero {G : Type} [AddCommGroup G]
    (v : Fin 6 → G) (hS : (∑ i : Fin 6, v i) = 0) (t : Fin 20)
    (ht : v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2 = 0) :
    v (tripleOf (tripleCompIdx t)).1 + v (tripleOf (tripleCompIdx t)).2.1 +
      v (tripleOf (tripleCompIdx t)).2.2 = 0 := by
  have hpart := triple_comp_part t
  have hsum :
      (v (tripleOf t).1 + v (tripleOf t).2.1 + v (tripleOf t).2.2) +
      (v (tripleOf (tripleCompIdx t)).1 + v (tripleOf (tripleCompIdx t)).2.1 +
        v (tripleOf (tripleCompIdx t)).2.2) = ∑ i : Fin 6, v i := by
    rw [← hpart.2, Finset.sum_union hpart.1, sum_maskToFinset_triple, sum_maskToFinset_triple]
  rw [ht, zero_add, hS] at hsum
  exact hsum

private def setBits15 (m : Nat) : List (Fin 15) :=
  (List.finRange 15).filter (fun e => m.testBit e.val)

private def missingVert (m : Nat) : Fin 6 :=
  ((List.finRange 6).find? (fun x => !m.testBit x.val)).getD 0

private lemma cert_matching_gt2 :
    allMatchings (fun m =>
      if pop15 m ≤ 2 then true
      else match setBits15 m with
        | [e1, e2, e3] =>
            m.testBit e1.val && m.testBit e2.val && m.testBit e3.val &&
            ((pairMask e1 &&& pairMask e2) == 0) &&
            (((pairMask e1 ||| pairMask e2) &&& pairMask e3) == 0) &&
            ((pairMask e1 ||| pairMask e2 ||| pairMask e3) == 63)
        | _ => false) = true := by decide

private lemma pair3_partition (e1 e2 e3 : Fin 15)
    (h12 : (pairMask e1 &&& pairMask e2) = 0)
    (h123 : ((pairMask e1 ||| pairMask e2) &&& pairMask e3) = 0)
    (hcov : (pairMask e1 ||| pairMask e2 ||| pairMask e3) = 63) :
    Disjoint (maskToFinset (pairMask e1)) (maskToFinset (pairMask e2)) ∧
    Disjoint (maskToFinset (pairMask e1) ∪ maskToFinset (pairMask e2)) (maskToFinset (pairMask e3)) ∧
    (maskToFinset (pairMask e1) ∪ maskToFinset (pairMask e2)) ∪ maskToFinset (pairMask e3) = Finset.univ := by
  revert e1 e2 e3 h12 h123 hcov; decide

private lemma pop15_le_two_of_sum_ne_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hS : (∑ i : Fin 6, v i) ≠ 0)
    (f2 : Fin 15 → Bool)
    (hf2 : ∀ e : Fin 15, f2 e = true ↔ v (pairOf e).1 + v (pairOf e).2 = 0)
    (hmatch : ∀ i j : Fin 15, i ≠ j → f2 i = true → f2 j = true → pairDisj i j = true) :
    pop15 (encodeBits 15 f2) ≤ 2 := by
  by_contra hgt
  have hcert := allMatchings_sound _ cert_matching_gt2 f2 hmatch
  simp only [hgt, ↓reduceIte] at hcert
  cases hsb : setBits15 (encodeBits 15 f2) with
  | nil => simp [hsb] at hcert
  | cons e1 l1 =>
    cases l1 with
    | nil => simp [hsb] at hcert
    | cons e2 l2 =>
      cases l2 with
      | nil => simp [hsb] at hcert
      | cons e3 l3 =>
        cases l3 with
        | cons _ _ => simp [hsb] at hcert
        | nil =>
          simp only [hsb, Bool.and_eq_true, beq_iff_eq] at hcert
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hd12⟩, hd123⟩, hcov⟩ := hcert
          obtain ⟨p1, p2, p3⟩ := pair3_partition e1 e2 e3 hd12 hd123 hcov
          rw [encodeBits_testBit, hf2] at h1 h2 h3
          have hsum : ∑ i : Fin 6, v i =
              (v (pairOf e1).1 + v (pairOf e1).2) +
              (v (pairOf e2).1 + v (pairOf e2).2) +
              (v (pairOf e3).1 + v (pairOf e3).2) := by
            rw [← p3, Finset.sum_union p2, Finset.sum_union p1,
              sum_maskToFinset_pair, sum_maskToFinset_pair, sum_maskToFinset_pair]
          rw [h1, h2, h3, add_zero, add_zero] at hsum
          exact hS hsum

private lemma cert_matching_no0_gt1 :
    allMatchings (fun m =>
      let m' := m &&& (32767 ^^^ maskPairsWith0)
      if pop15 m' ≤ 1 then true
      else match setBits15 m' with
        | [e1, e2] =>
            m.testBit e1.val && m.testBit e2.val &&
            ((pairMask e1 &&& 1) == 0) && ((pairMask e2 &&& 1) == 0) &&
            ((pairMask e1 &&& pairMask e2) == 0)
        | _ => false) = true := by decide

private lemma pair2_no0_partition (e1 e2 : Fin 15)
    (h01 : (pairMask e1 &&& 1) = 0) (h02 : (pairMask e2 &&& 1) = 0)
    (h12 : (pairMask e1 &&& pairMask e2) = 0) :
    ∃ r : Fin 6,
      Disjoint (maskToFinset (pairMask e1)) (maskToFinset (pairMask e2)) ∧
      r ∉ maskToFinset (pairMask e1) ∪ maskToFinset (pairMask e2) ∧
      (0 : Fin 6) ∉ insert r (maskToFinset (pairMask e1) ∪ maskToFinset (pairMask e2)) ∧
      insert (0 : Fin 6) (insert r (maskToFinset (pairMask e1) ∪ maskToFinset (pairMask e2))) = Finset.univ := by
  revert e1 e2 h01 h02 h12; decide

private lemma pop15_no0_le_one_of_five_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv0 : ∀ i, v i ≠ 0)
    (h5 : (∑ i : Fin 6, v i) - v 0 = 0)
    (f2 : Fin 15 → Bool)
    (hf2 : ∀ e : Fin 15, f2 e = true ↔ v (pairOf e).1 + v (pairOf e).2 = 0)
    (hmatch : ∀ i j : Fin 15, i ≠ j → f2 i = true → f2 j = true → pairDisj i j = true) :
    pop15 (encodeBits 15 f2 &&& (32767 ^^^ maskPairsWith0)) ≤ 1 := by
  by_contra hgt
  have hcert := allMatchings_sound _ cert_matching_no0_gt1 f2 hmatch
  simp only [hgt, ↓reduceIte] at hcert
  cases hsb : setBits15 (encodeBits 15 f2 &&& (32767 ^^^ maskPairsWith0)) with
  | nil => simp [hsb] at hcert
  | cons e1 l1 =>
    cases l1 with
    | nil => simp [hsb] at hcert
    | cons e2 l2 =>
      cases l2 with
      | cons _ _ => simp [hsb] at hcert
      | nil =>
        simp only [hsb, Bool.and_eq_true, beq_iff_eq] at hcert
        obtain ⟨⟨⟨⟨he1, he2⟩, h01⟩, h02⟩, hd12⟩ := hcert
        obtain ⟨r, p1, hrnot, h0not, huniv⟩ := pair2_no0_partition e1 e2 h01 h02 hd12
        rw [encodeBits_testBit, hf2] at he1 he2
        have hsum : ∑ i : Fin 6, v i =
            v 0 + (v r + ((v (pairOf e1).1 + v (pairOf e1).2) +
              (v (pairOf e2).1 + v (pairOf e2).2))) := by
          rw [← huniv, Finset.sum_insert h0not, Finset.sum_insert hrnot, Finset.sum_union p1,
            sum_maskToFinset_pair, sum_maskToFinset_pair]
        rw [he1, he2, add_zero, add_zero] at hsum
        have hS0 : ∑ i : Fin 6, v i = v 0 := sub_eq_zero.mp h5
        rw [hS0] at hsum
        have hr0 : v r = 0 := by
          have : v 0 + 0 = v 0 + v r := by rw [add_zero]; exact hsum
          exact (add_left_cancel this).symm
        exact hv0 r hr0

/-! ### Part 8: Reindexing by a canonicalizing permutation and solving all 3 cases -/

private lemma reindex_seq {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (σ : Perm6) (hσ : permValid σ = true)
    (hseq : Sequenceable (Finset.univ.image (v ∘ permAt σ))) :
    Sequenceable (Finset.univ.image v) := by
  have heq : Finset.univ.image (v ∘ permAt σ) = Finset.univ.image v := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨permAt σ i, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := (permAt_bijective hσ).2 j
      exact ⟨i, rfl⟩
  rwa [heq] at hseq

private lemma reindex_m2 {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (σ : Perm6) (hσ : permValid σ = true)
    (f2 : Fin 15 → Bool)
    (hf2 : ∀ e : Fin 15, f2 e = true ↔ v (pairOf e).1 + v (pairOf e).2 = 0)
    (target : Nat)
    (hmap : permMapsInto σ (encodeBits 15 f2) target = true) :
    ∀ e : Fin 15, target.testBit e.val = false →
      v (permAt σ (pairOf e).1) + v (permAt σ (pairOf e).2) ≠ 0 := by
  intro e ht hzero
  have h1 := (List.all_eq_true.mp hmap) e (List.mem_finRange e)
  simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
  rw [encodeBits_testBit] at h1
  have hne : permAt σ (pairOf e).1 ≠ permAt σ (pairOf e).2 :=
    fun h => (pairOf_lt e).ne (permAt_injective hσ h)
  rw [pair_sum_eq_pairOf v hne] at hzero
  have ht2 := (hf2 (pairIdx (permAt σ (pairOf e).1) (permAt σ (pairOf e).2))).mpr hzero
  rw [ht2] at h1
  exact Bool.false_ne_true h1.symm

private lemma solve_v {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : Fin 6 → G) (hv_inj : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) :
    Sequenceable (Finset.univ.image v) := by
  let f2 : Fin 15 → Bool := fun e => decide (v (pairOf e).1 + v (pairOf e).2 = 0)
  have hf2 : ∀ e, f2 e = true ↔ v (pairOf e).1 + v (pairOf e).2 = 0 := fun e => by
    simp [f2]
  have hm2_match : ∀ i j : Fin 15, i ≠ j → f2 i = true → f2 j = true → pairDisj i j = true :=
    fun i j hij hi hj => pair_matching v hv_inj 0 i j hij ((hf2 i).mp hi) ((hf2 j).mp hj)
  by_cases hS : (∑ i : Fin 6, v i) = 0
  · -- Case 1: ∑ v = 0
    have hex_σ : ∃ σ ∈ canon1, permMapsInto σ (encodeBits 15 f2) maskM2C1 = true := by
      have h := allMatchings_sound _ cert_canon1 f2 hm2_match
      exact List.any_eq_true.mp h
    obtain ⟨σ, hσ_mem, hσ_map⟩ := hex_σ
    have hσ_val : permValid σ = true := List.all_eq_true.mp canon1_valid σ hσ_mem
    apply reindex_seq v σ hσ_val
    let w : Fin 6 → G := v ∘ permAt σ
    have hw_inj : Function.Injective w := hv_inj.comp (permAt_injective hσ_val)
    have hw0 : ∀ i, w i ≠ 0 := fun i => hv0 (permAt σ i)
    have hwS : (∑ i : Fin 6, w i) = 0 := by
      have hbij : (∑ i : Fin 6, v (permAt σ i)) = ∑ i : Fin 6, v i :=
        Fintype.sum_bijective (permAt σ) (permAt_bijective hσ_val) _ _ (fun _ => rfl)
      exact hbij.trans hS
    have hm2_w : ∀ e : Fin 15, maskM2C1.testBit e.val = false →
        w (pairOf e).1 + w (pairOf e).2 ≠ 0 :=
      reindex_m2 v σ hσ_val f2 hf2 maskM2C1 hσ_map
    let g3 : Fin 20 → Bool := fun t =>
      decide (w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0)
    have hg3 : ∀ t, g3 t = true ↔ w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0 :=
      fun t => by simp [g3]
    have ht3_pack : ∀ i j : Fin 20, i ≠ j → g3 i = true → g3 j = true → tripleCompat i j = true :=
      fun i j hij hi hj => triple_packing w hw_inj i j hij ((hg3 i).mp hi) ((hg3 j).mp hj)
    have hsym : isSymPacking (encodeBits 20 g3) = true := by
      rw [isSymPacking, List.all_eq_true]
      intro t _
      rw [encodeBits_testBit, encodeBits_testBit]
      by_cases ht : g3 t = true
      · simp only [ht, Bool.not_true, Bool.false_or]
        exact (hg3 _).mpr (triple_comp_zero w hwS t ((hg3 t).mp ht))
      · simp [ht]
    have hex_p : ∃ p ∈ cover1, ((permP3 p &&& encodeBits 20 g3) == 0) = true := by
      have h := allPackings_sound _ _ cert_case1_fast g3 (fun _ _ => rfl) ht3_pack
      simp only [hsym, Bool.not_true, Bool.false_or, ← cover1P3_eq, List.any_map, Function.comp_def] at h
      exact List.any_eq_true.mp h
    obtain ⟨p, hp_mem, hp_t3⟩ := hex_p
    have hp_props := List.all_eq_true.mp cover1_props p hp_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_props hp_t3
    refine seq_of_perm w hw_inj hw0 p hp_props.1.1 ?_ ?_ ?_ ?_ ?_
    · intro e he
      exact hm2_w e (testBit_false_of_and_zero hp_props.1.2 he)
    · intro t ht
      have htb := testBit_false_of_and_zero hp_t3 ht
      rw [encodeBits_testBit] at htb
      exact fun h => Bool.false_ne_true (htb.symm.trans ((hg3 t).mpr h))
    · intro e he
      have hne := hm2_w e (testBit_false_of_and_zero hp_props.2 he)
      rw [hwS, zero_sub]
      exact neg_ne_zero.mpr hne
    · rw [hwS, zero_sub]; exact neg_ne_zero.mpr (hw0 _)
    · rw [hwS, zero_sub]; exact neg_ne_zero.mpr (hw0 _)
  · -- ∑ v ≠ 0: split on whether a zero-sum 5-set exists
    by_cases h5 : ∃ u : Fin 6, (∑ i : Fin 6, v i) - v u = 0
    · -- Case 3: unique zero-sum 5-set (missing u)
      obtain ⟨u, hu⟩ := h5
      let sw : Equiv.Perm (Fin 6) := Equiv.swap 0 u
      let v0 : Fin 6 → G := v ∘ sw
      have hv0_inj : Function.Injective v0 := hv_inj.comp sw.injective
      have hv0_ne0 : ∀ i, v0 i ≠ 0 := fun i => hv0 (sw i)
      have hv0_S : (∑ i : Fin 6, v0 i) = ∑ i : Fin 6, v i :=
        Fintype.sum_bijective sw sw.bijective _ _ (fun _ => rfl)
      have hv0_5 : (∑ i : Fin 6, v0 i) - v0 0 = 0 := by
        rw [hv0_S]; simpa [v0, sw] using hu
      have hseq_v0 : Sequenceable (Finset.univ.image v0) → Sequenceable (Finset.univ.image v) := by
        intro h
        have heq : Finset.univ.image v0 = Finset.univ.image v := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, v0, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨sw i, hi⟩, fun ⟨j, hj⟩ => ⟨sw.symm j, by simpa using hj⟩⟩
        rwa [heq] at h
      apply hseq_v0
      let f2' : Fin 15 → Bool := fun e => decide (v0 (pairOf e).1 + v0 (pairOf e).2 = 0)
      have hf2' : ∀ e, f2' e = true ↔ v0 (pairOf e).1 + v0 (pairOf e).2 = 0 := fun e => by
        simp [f2']
      have hm2'_match : ∀ i j : Fin 15, i ≠ j → f2' i = true → f2' j = true → pairDisj i j = true :=
        fun i j hij hi hj => pair_matching v0 hv0_inj 0 i j hij ((hf2' i).mp hi) ((hf2' j).mp hj)
      have hpop : pop15 (encodeBits 15 f2' &&& (32767 ^^^ maskPairsWith0)) ≤ 1 :=
        pop15_no0_le_one_of_five_zero v0 hv0_ne0 hv0_5 f2' hf2' hm2'_match
      have hex_σ : ∃ σ ∈ canon3, permMapsInto σ (encodeBits 15 f2') maskM2C2 = true := by
        have h := allMatchings_sound _ cert_canon3 f2' hm2'_match
        simp only [hpop, ↓reduceIte] at h
        exact List.any_eq_true.mp h
      obtain ⟨σ, hσ_mem, hσ_map⟩ := hex_σ
      have hσ_props := List.all_eq_true.mp canon3_valid σ hσ_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at hσ_props
      apply reindex_seq v0 σ hσ_props.1
      let w : Fin 6 → G := v0 ∘ permAt σ
      have hw_inj : Function.Injective w := hv0_inj.comp (permAt_injective hσ_props.1)
      have hw0 : ∀ i, w i ≠ 0 := fun i => hv0_ne0 (permAt σ i)
      have hwS : (∑ i : Fin 6, w i) = ∑ i : Fin 6, v0 i :=
        Fintype.sum_bijective (permAt σ) (permAt_bijective hσ_props.1) _ _ (fun _ => rfl)
      have hw_5 : (∑ i : Fin 6, w i) = w 0 := by
        have h1 : w 0 = v0 0 := by simp [w, permAt, hσ_props.2]
        rw [hwS, h1]; exact sub_eq_zero.mp hv0_5
      have hm2_w : ∀ e : Fin 15, maskM2C2.testBit e.val = false →
          w (pairOf e).1 + w (pairOf e).2 ≠ 0 :=
        reindex_m2 v0 σ hσ_props.1 f2' hf2' maskM2C2 hσ_map
      let f4 : Fin 15 → Bool := fun e =>
        decide ((∑ i : Fin 6, w i) - (w (pairOf e).1 + w (pairOf e).2) = 0)
      have hf4 : ∀ e, f4 e = true ↔ w (pairOf e).1 + w (pairOf e).2 = ∑ i : Fin 6, w i := fun e => by
        simp only [f4, decide_eq_true_eq, sub_eq_zero]
        exact eq_comm
      have hm4_match : ∀ i j : Fin 15, i ≠ j → f4 i = true → f4 j = true → pairDisj i j = true :=
        fun i j hij hi hj => pair_matching w hw_inj (∑ k : Fin 6, w k) i j hij ((hf4 i).mp hi) ((hf4 j).mp hj)
      have hm4_no0 : (encodeBits 15 f4 &&& maskPairsWith0) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k < 5
        · have hbit : (encodeBits 15 f4).testBit k = f4 ⟨k, by omega⟩ :=
            encodeBits_testBit 15 f4 ⟨k, by omega⟩
          rw [hbit]
          have hfalse : f4 ⟨k, by omega⟩ = false := by
            by_contra htrue
            have h1 := (hf4 ⟨k, by omega⟩).mp (by simpa using htrue)
            rw [hw_5] at h1
            have h0 : (pairOf ⟨k, by omega⟩).1 = 0 := by
              interval_cases k <;> rfl
            rw [h0] at h1
            have h2 : w (pairOf ⟨k, by omega⟩).2 = 0 := by
              have : w 0 + w (pairOf ⟨k, by omega⟩).2 = w 0 + 0 := by rw [add_zero]; exact h1
              exact add_left_cancel this
            exact hw0 _ h2
          simp [hfalse]
        · have h0 : maskPairsWith0.testBit k = false :=
            Nat.testBit_eq_false_of_lt (by
              have : maskPairsWith0 < 2 ^ 5 := by decide
              exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h0]
      let g3 : Fin 20 → Bool := fun t =>
        decide (w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0)
      have hg3 : ∀ t, g3 t = true ↔ w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0 :=
        fun t => by simp [g3]
      have ht3_pack : ∀ i j : Fin 20, i ≠ j → g3 i = true → g3 j = true → tripleCompat i j = true :=
        fun i j hij hi hj => triple_packing w hw_inj i j hij ((hg3 i).mp hi) ((hg3 j).mp hj)
      have hex_p : ∃ p ∈ cover3,
          ((permC4 p &&& encodeBits 15 f4) == 0) = true ∧
          ((permP3 p &&& encodeBits 20 g3) == 0) = true := by
        have h1 := allMatchings_sound _ cert_case3_fast f4 hm4_match
        simp only [hm4_no0, beq_self_eq_true, ↓reduceIte] at h1
        have h2 := allPackings_sound _ _ h1 g3 (fun _ _ => rfl) ht3_pack
        obtain ⟨q, hq_filt, hq_t3⟩ := List.any_eq_true.mp h2
        obtain ⟨hq_mem, hq_c4⟩ := List.mem_filter.mp hq_filt
        rw [← cover3Masks_eq] at hq_mem
        obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
        exact ⟨p, hp_mem, hq_c4, hq_t3⟩
      obtain ⟨p, hp_mem, hp_c4, hp_t3⟩ := hex_p
      have hp_props := List.all_eq_true.mp cover3_props p hp_mem
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp_props hp_c4 hp_t3
      refine seq_of_perm w hw_inj hw0 p hp_props.1.1.1 ?_ ?_ ?_ ?_ ?_
      · intro e he
        exact hm2_w e (testBit_false_of_and_zero hp_props.1.1.2 he)
      · intro t ht
        have htb := testBit_false_of_and_zero hp_t3 ht
        rw [encodeBits_testBit] at htb
        exact fun h => Bool.false_ne_true (htb.symm.trans ((hg3 t).mpr h))
      · intro e he
        have htb := testBit_false_of_and_zero hp_c4 he
        rw [encodeBits_testBit] at htb
        exact fun h => Bool.false_ne_true (htb.symm.trans ((hf4 e).mpr (sub_eq_zero.mp h).symm))
      · rw [hw_5]; exact sub_ne_zero.mpr (fun h => hp_props.2 (hw_inj h).symm)
      · rw [hw_5]; exact sub_ne_zero.mpr (fun h => hp_props.1.2 (hw_inj h).symm)
    · -- Case 2: ∑ v ≠ 0 and no zero-sum 5-set
      push Not at h5
      have hpop : pop15 (encodeBits 15 f2) ≤ 2 :=
        pop15_le_two_of_sum_ne_zero v hS f2 hf2 hm2_match
      have hex_σ : ∃ σ ∈ canon2, permMapsInto σ (encodeBits 15 f2) maskM2C2 = true := by
        have h := allMatchings_sound _ cert_canon2 f2 hm2_match
        simp only [hpop, ↓reduceIte] at h
        exact List.any_eq_true.mp h
      obtain ⟨σ, hσ_mem, hσ_map⟩ := hex_σ
      have hσ_val : permValid σ = true := List.all_eq_true.mp canon2_valid σ hσ_mem
      apply reindex_seq v σ hσ_val
      let w : Fin 6 → G := v ∘ permAt σ
      have hw_inj : Function.Injective w := hv_inj.comp (permAt_injective hσ_val)
      have hw0 : ∀ i, w i ≠ 0 := fun i => hv0 (permAt σ i)
      have hwS : (∑ i : Fin 6, w i) = ∑ i : Fin 6, v i :=
        Fintype.sum_bijective (permAt σ) (permAt_bijective hσ_val) _ _ (fun _ => rfl)
      have hw5 : ∀ u : Fin 6, (∑ i : Fin 6, w i) - w u ≠ 0 := fun u => by
        rw [hwS]; exact h5 (permAt σ u)
      have hm2_w : ∀ e : Fin 15, maskM2C2.testBit e.val = false →
          w (pairOf e).1 + w (pairOf e).2 ≠ 0 :=
        reindex_m2 v σ hσ_val f2 hf2 maskM2C2 hσ_map
      let f4 : Fin 15 → Bool := fun e =>
        decide ((∑ i : Fin 6, w i) - (w (pairOf e).1 + w (pairOf e).2) = 0)
      have hf4 : ∀ e, f4 e = true ↔ (∑ i : Fin 6, w i) - (w (pairOf e).1 + w (pairOf e).2) = 0 :=
        fun e => by simp [f4]
      have hm4_match : ∀ i j : Fin 15, i ≠ j → f4 i = true → f4 j = true → pairDisj i j = true :=
        fun i j hij hi hj => pair_matching w hw_inj (∑ k : Fin 6, w k) i j hij
            (sub_eq_zero.mp ((hf4 i).mp hi)).symm (sub_eq_zero.mp ((hf4 j).mp hj)).symm
      let g3 : Fin 20 → Bool := fun t =>
        decide (w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0)
      have hg3 : ∀ t, g3 t = true ↔ w (tripleOf t).1 + w (tripleOf t).2.1 + w (tripleOf t).2.2 = 0 :=
        fun t => by simp [g3]
      have ht3_allow : ∀ t : Fin 20, g3 t = true → tripleHitsAllM4 (encodeBits 15 f4) t = true := by
        intro t ht
        rw [tripleHitsAllM4, beq_iff_eq]
        apply Nat.eq_of_testBit_eq
        intro e
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases he_lt : e < 15
        · rw [encodeBits_testBit 15 f4 ⟨e, he_lt⟩, disjPairsMask_testBit ⟨e, he_lt⟩ t]
          by_cases he : f4 ⟨e, he_lt⟩ = true
          · have hhit := triple_hits_m4 w hw0 ⟨e, he_lt⟩ t ((hf4 ⟨e, he_lt⟩).mp he) ((hg3 t).mp ht)
            simp only [bne_iff_ne, ne_eq] at hhit
            simp [he, hhit]
          · simp [he]
        · have htb : (encodeBits 15 f4).testBit e = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (encodeBits_lt 15 f4) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [htb]
      have ht3_pack : ∀ i j : Fin 20, i ≠ j → g3 i = true → g3 j = true → tripleCompat i j = true :=
        fun i j hij hi hj => triple_packing w hw_inj i j hij ((hg3 i).mp hi) ((hg3 j).mp hj)
      have hex_p : ∃ p ∈ cover2,
          ((permC4 p &&& encodeBits 15 f4) == 0) = true ∧
          ((permP3 p &&& encodeBits 20 g3) == 0) = true := by
        have h1 := allMatchings_sound _ cert_case2_fast f4 hm4_match
        have h2 := allPackings_sound _ _ h1 g3 ht3_allow ht3_pack
        obtain ⟨q, hq_filt, hq_t3⟩ := List.any_eq_true.mp h2
        obtain ⟨hq_mem, hq_c4⟩ := List.mem_filter.mp hq_filt
        rw [← cover2Masks_eq] at hq_mem
        obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
        exact ⟨p, hp_mem, hq_c4, hq_t3⟩
      obtain ⟨p, hp_mem, hp_c4, hp_t3⟩ := hex_p
      have hp_props := List.all_eq_true.mp cover2_props p hp_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at hp_props hp_c4 hp_t3
      refine seq_of_perm w hw_inj hw0 p hp_props.1 ?_ ?_ ?_ ?_ ?_
      · intro e he
        exact hm2_w e (testBit_false_of_and_zero hp_props.2 he)
      · intro t ht
        have htb := testBit_false_of_and_zero hp_t3 ht
        rw [encodeBits_testBit] at htb
        exact fun h => Bool.false_ne_true (htb.symm.trans ((hg3 t).mpr h))
      · intro e he
        have htb := testBit_false_of_and_zero hp_c4 he
        rw [encodeBits_testBit] at htb
        exact fun h => Bool.false_ne_true (htb.symm.trans ((hf4 e).mpr h))
      · exact hw5 _
      · exact hw5 _

theorem solution : OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1.H1 := by
  intro G _ _ A h0 hcard _
  let e := Finset.equivFinOfCardEq hcard
  let v : Fin 6 → G := fun i => (e.symm i).val
  have hv_inj : Function.Injective v := fun i j h => e.symm.injective (Subtype.ext h)
  have hv0 : ∀ i, v i ≠ 0 := fun i h => h0 (h ▸ (e.symm i).property)
  have himg : Finset.univ.image v = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).property
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [← himg]
  exact solve_v v hv_inj hv0

end SeqSix

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1.H1 := SeqSix.solution

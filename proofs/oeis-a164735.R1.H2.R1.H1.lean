import OMAReductions.R_oeis_a164735_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a164735.R1.H2.lean (author @longvvy)
-- H1 of oeis-a164735.R1.H2.R1 is that proof's lemma unbalanced_cover; the file is that proof plus a short tail.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30c44c8749c3af31c3bc50bb93450946b2a28d19/proofs/oeis-a164735.R1.H2.lean (via LTS Wiki)
-- Credit: @longvvy

namespace ProofA164735H2
open OMA.S_oeis_a164735

abbrev Hist := Fin 10 → ℕ

def bag (h : Hist) : Multiset ℕ :=
  ∑ i : Fin 10, Multiset.replicate (h i) i.val

def output (h : Hist) : ℕ :=
  let ds := (bag h).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse

def step (h : Hist) (i : Fin 10) : ℕ :=
  (Nat.digits 10 (output h)).count i.val

def live (n : ℕ) (h : Hist) : Prop :=
  step (step (step h)) = h ∧ step h ≠ h ∧
  numDigits (output (step (step h))) = n ∧
  numDigits (output h) = n ∧
  numDigits (output (step h)) = n

def ind (i j : ℕ) : ℤ := if j = i then 1 else 0

def cor (H L i : ℕ) : ℤ :=
  ind i (10 - H) - ind i (9 - H) + ind i (L - 1) - ind i L

def sig (H L : ℕ) (i : Fin 4) : ℤ :=
  cor H L (9 - (i.val + 1)) - cor H L (i.val + 1)

def balanced (h : Hist) : Prop :=
  h 1 = h 8 ∧ h 2 = h 7 ∧ h 3 = h 6 ∧ h 4 = h 5

-- === Section 1: Column subtraction & word_histogram ===

private abbrev Pair := ℕ × ℕ
private def gap (p : Pair) : ℕ := p.2 - p.1
private def Lo (ps : List Pair) : List ℕ := ps.map Prod.fst
private def Hi (ps : List Pair) : List ℕ := ps.map Prod.snd
private def Legal (ps : List Pair) : Prop := ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 10

private def borrow : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | a :: as, b :: bs, k =>
    let q := if a < b + k then 1 else 0
    let next := borrow as bs q
    ((a + 10 * q - (b + k)) :: next.1, next.2)
  | _, _, k => ([], k)

private theorem borrow_spec {l r : List ℕ} {k : ℕ} (he : l.length = r.length)
    (hl : ∀ a ∈ l, a < 10) (hr : ∀ b ∈ r, b < 10) (hk : k ≤ 1) :
    let w := borrow l r k
    w.1.length = l.length ∧ (∀ d ∈ w.1, d < 10) ∧ w.2 ≤ 1 ∧
    Nat.ofDigits 10 w.1 + Nat.ofDigits 10 r + k = Nat.ofDigits 10 l + 10 ^ l.length * w.2 := by
  induction l generalizing r k with
  | nil =>
    obtain rfl : r = [] := List.length_eq_zero_iff.mp he.symm
    simp [borrow, hk, Nat.ofDigits]
  | cons a l ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      have ha := hl a (by simp)
      have hb := hr b (by simp)
      let q := if a < b + k then 1 else 0
      have hq : q ≤ 1 := by dsimp [q]; split <;> omega
      have hcolumn : a + 10 * q - (b + k) + b + k = a + 10 * q := by dsimp [q]; split <;> omega
      have hsmall : a + 10 * q - (b + k) < 10 := by dsimp [q]; split <;> omega
      obtain ⟨hlen, hd, ho, hval⟩ := ih (r := r) (by simpa using he)
        (fun d h => hl d (by simp [h])) (fun d h => hr d (by simp [h])) hq
      change ((a + 10 * q - (b + k)) :: (borrow l r q).1).length = _ ∧ _ ∧ _ ∧ _
      refine ⟨by simp [hlen], ?_, ho, ?_⟩
      · intro d hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hsmall
        · exact hd _ hh
      · change Nat.ofDigits 10 ((a + 10 * q - (b + k)) :: (borrow l r q).1) +
            Nat.ofDigits 10 (b :: r) + k =
            Nat.ofDigits 10 (a :: l) + 10 ^ (a :: l).length * (borrow l r q).2
        simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
        linarith only [hcolumn, hval]

private theorem borrow_append (l r x y : List ℕ) (k : ℕ) (he : l.length = r.length) :
    borrow (l ++ x) (r ++ y) k =
      ((borrow l r k).1 ++ (borrow x y (borrow l r k).2).1, (borrow x y (borrow l r k).2).2) := by
  induction l generalizing r k with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp he.symm
    rfl
  | cons a l ih =>
    cases r with
    | nil => simp at he
    | cons b r => simp only [List.cons_append, borrow, ih r _ (by simpa using he)]

private theorem low_tail (ps : List Pair) (hl : Legal ps) :
    borrow (Lo ps) (Hi ps) 1 = (ps.map (fun p => 9 - gap p), 1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hh : p.1 < p.2 + 1 := by omega
    have ht := ih (fun d hd => hl d (by simp [hd]))
    simp only [Lo, Hi, List.map_cons, borrow, if_pos hh, mul_one] at *
    rw [ht]
    have he : p.1 + 10 - (p.2 + 1) = 9 - gap p := by dsimp [gap]; omega
    rw [he]

private theorem high_tail (ps : List Pair) (hl : Legal ps) :
    borrow (Hi ps) (Lo ps) 0 = (ps.map gap, 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hh : ¬ p.2 < p.1 := by omega
    have ht := ih (fun d hd => hl d (by simp [hd]))
    simp only [Hi, Lo, List.map_cons, borrow, add_zero, if_neg hh, mul_zero] at *
    rw [ht]; rfl

private theorem middle_borrow (z c : ℕ) :
    borrow (List.replicate z c) (List.replicate z c) 1 = (List.replicate z 9, 1) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [List.replicate_succ, borrow, Nat.lt_succ_self, ↓reduceIte, mul_one, ih]
    congr 3; omega

private def negDigits : List Pair → List ℕ
  | [] => []
  | p :: ps => (10 - gap p) :: ps.map (fun d => 9 - gap d)

private def posDigits : List Pair → List ℕ
  | [] => []
  | p :: ps => (gap p - 1) :: ps.map gap

private theorem low_borrow (ps : List Pair) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (Lo ps) (Hi ps) 0 = (negDigits ps, 1) := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hp := hl p (by simp)
  have ht := low_tail ps (fun d hd => hl d (by simp [hd]))
  simp only [Lo, Hi, List.map_cons, borrow, add_zero, if_pos hp.1, mul_one] at *
  rw [ht]
  have he : p.1 + 10 - p.2 = 10 - gap p := by dsimp [gap]; omega
  rw [he]; rfl

private theorem high_borrow (ps : List Pair) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (Hi ps) (Lo ps) 1 = (posDigits ps, 0) := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hp := hl p (by simp)
  have hh : ¬ p.2 < p.1 + 1 := by omega
  have ht := high_tail ps (fun d hd => hl d (by simp [hd]))
  simp only [Lo, Hi, List.map_cons, borrow, if_neg hh, mul_zero, add_zero] at *
  rw [ht]
  have he : p.2 - (p.1 + 1) = gap p - 1 := by dsimp [gap]; omega
  rw [he]; rfl

def ascWord (ps : List Pair) (z c : ℕ) : List ℕ :=
  Lo ps ++ (List.replicate z c ++ Hi ps.reverse)

def outWord (ps : List Pair) (z : ℕ) : List ℕ :=
  negDigits ps ++ (List.replicate z 9 ++ posDigits ps.reverse)

private theorem column_word (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (ascWord ps z c) (ascWord ps z c).reverse 0 = (outWord ps z, 0) := by
  have hr : (ascWord ps z c).reverse = Hi ps ++ (List.replicate z c ++ Lo ps.reverse) := by
    simp [ascWord, Hi, Lo, List.map_reverse, List.append_assoc]
  rw [hr]; unfold ascWord outWord
  rw [borrow_append (Lo ps) (Hi ps) _ _ 0 (by simp [Lo, Hi]), low_borrow ps hl hn]
  simp only
  rw [borrow_append (List.replicate z c) (List.replicate z c) _ _ 1 rfl, middle_borrow]
  simp only
  rw [high_borrow ps.reverse (fun p h => hl p (by simpa using h)) (by simpa using hn)]

private theorem outWord_spec (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ []) (hc : c < 10) :
    (outWord ps z).length = (ascWord ps z c).length ∧
    (∀ d ∈ outWord ps z, d < 10) ∧
    Nat.ofDigits 10 (outWord ps z) =
      Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse := by
  have hword (d : ℕ) (hd : d ∈ ascWord ps z c) : d < 10 := by
    simp only [ascWord, Lo, Hi, List.mem_append, List.mem_map, List.mem_replicate,
      List.mem_reverse] at hd
    rcases hd with ⟨p, hp, rfl⟩ | ⟨_, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hl p hp).1.trans (hl p hp).2
    · exact hc
    · exact (hl p hp).2
  have hspec := borrow_spec (l := ascWord ps z c) (r := (ascWord ps z c).reverse)
    (by simp) hword (fun d hd => hword d (by simpa using hd)) (k := 0) (by decide)
  rw [column_word ps z c hl hn] at hspec
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  have hval := hspec.2.2.2
  simp only [mul_zero, add_zero] at hval
  omega

private theorem outWord_digits (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ []) (hc : c < 10)
    (hlast : ∀ hne : outWord ps z ≠ [], (outWord ps z).getLast hne ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse) =
      outWord ps z := by
  obtain ⟨_, hd, hval⟩ := outWord_spec ps z c hl hn hc
  rw [← hval]
  exact Nat.digits_ofDigits 10 (by decide) (outWord ps z) hd hlast

private theorem outWord_digits_of_len (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ [])
    (hc : c < 10)
    (hlen : (Nat.digits 10 (Nat.ofDigits 10 (ascWord ps z c) -
      Nat.ofDigits 10 (ascWord ps z c).reverse)).length = (ascWord ps z c).length) :
    Nat.digits 10 (Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse) =
      outWord ps z := by
  obtain ⟨hol, hd, hval⟩ := outWord_spec ps z c hl hn hc
  apply outWord_digits ps z c hl hn hc
  intro hne hz
  have hlt : Nat.ofDigits 10 (outWord ps z) < 10 ^ ((outWord ps z).length - 1) := by
    have hsplit := (List.dropLast_append_getLast hne).symm
    conv_lhs => rw [hsplit]
    rw [Nat.ofDigits_append, hz, Nat.ofDigits_singleton, mul_zero, add_zero]
    have hdl : ∀ d ∈ (outWord ps z).dropLast, d < 10 :=
      fun d h => hd d (List.dropLast_subset _ h)
    have hlt' := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hdl
    simpa [List.length_dropLast] using hlt'
  rw [hval] at hlt
  have hpos : 0 < (ascWord ps z c).length := by
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hn
    simp [ascWord, Lo]
  have hnz : Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse ≠ 0 := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  have hge := Nat.base_pow_length_digits_le 10 _ (by decide) hnz
  rw [hlen, ← hol] at hge
  have hpow : 10 * 10 ^ ((outWord ps z).length - 1) = 10 ^ (outWord ps z).length := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

private theorem count_word_histogram (ps : List Pair) (z : ℕ) (hn : ps ≠ []) (hl : Legal ps) (i : ℕ) :
    ((outWord ps z).count i : ℤ) =
      ((ps.map gap).count i : ℤ) + ((ps.map (fun p => 9 - gap p)).count i : ℤ) +
      (if i = 9 then (z : ℤ) else 0) +
      cor (gap (ps.head hn)) (gap (ps.getLast hn)) i := by
  have hneg : ((negDigits ps).count i : ℤ) =
      ((ps.map (fun p => 9 - gap p)).count i : ℤ) +
      ind i (10 - gap (ps.head hn)) - ind i (9 - gap (ps.head hn)) := by
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hn
    simp only [negDigits, List.head_cons, List.map_cons, List.count_cons, beq_iff_eq, ind]
    split_ifs <;> push_cast <;> omega
  have hpos : ((posDigits ps.reverse).count i : ℤ) =
      ((ps.map gap).count i : ℤ) +
      ind i (gap (ps.getLast hn) - 1) - ind i (gap (ps.getLast hn)) := by
    have hrn : ps.reverse ≠ [] := by simpa using hn
    obtain ⟨q, qs, hrev⟩ := List.exists_cons_of_ne_nil hrn
    have hq : q = ps.getLast hn := by
      have h1 := List.head_reverse (l := ps) hrn
      have h2 : (q :: qs).head (List.cons_ne_nil q qs) = ps.reverse.head hrn := by
        simp [hrev]
      rw [← h1, ← h2]; rfl
    have hmap : (ps.map gap).count i = (ps.reverse.map gap).count i := by
      rw [List.map_reverse, List.count_reverse]
    rw [hmap, hrev, hq]
    simp only [posDigits, List.map_cons, List.count_cons, beq_iff_eq, ind]
    split_ifs <;> push_cast <;> omega
  have hrep : ((List.replicate z 9).count i : ℤ) = if i = 9 then (z : ℤ) else 0 := by
    rw [List.count_replicate]; simp only [beq_iff_eq]
    by_cases h : i = 9
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [outWord, List.count_append, Nat.cast_add, hneg, hpos, hrep, cor]
  ring

-- === Section 2: SortedPairs and exists_peel ===

def SortedPairs (ps : List Pair) (z c : ℕ) : Prop :=
  Legal ps ∧
  (Lo ps).Pairwise (· ≤ ·) ∧
  (Hi ps).Pairwise (· ≥ ·) ∧
  (0 < z → c < 10 ∧ ∀ p ∈ ps, p.1 ≤ c ∧ c ≤ p.2)

private theorem exists_peel (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hlt : ∀ d ∈ l, d < 10) :
    ∃ (ps : List Pair) (z c : ℕ), SortedPairs ps z c ∧ l = ascWord ps z c := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil =>
      refine ⟨[], 0, 0, ⟨fun _ h => by simp at h, .nil, .nil, fun h => by omega⟩, rfl⟩
    | cons a l1 =>
      cases l1 with
      | nil =>
        refine ⟨[], 1, a, ⟨fun _ h => by simp at h, .nil, .nil,
          fun _ => ⟨hlt a (by simp), fun _ h => by simp at h⟩⟩, by simp [ascWord, Lo, Hi]⟩
      | cons b l2 =>
        have hne : b :: l2 ≠ [] := List.cons_ne_nil _ _
        let last := (b :: l2).getLast hne
        let mid := (b :: l2).dropLast
        have hsplit : a :: b :: l2 = a :: (mid ++ [last]) := by
          congr 1; exact (List.dropLast_append_getLast hne).symm
        have ha_lt : a < 10 := hlt a (by simp)
        have hlast_mem : last ∈ a :: b :: l2 := List.mem_cons_of_mem _ (List.getLast_mem hne)
        have hlast_lt : last < 10 := hlt last hlast_mem
        have hpw := List.pairwise_cons.mp hs
        have ha_le_last : a ≤ last := hpw.1 last (List.getLast_mem hne)
        by_cases heq : a = last
        · -- All elements in a :: b :: l2 equal a!
          have hall : ∀ d ∈ a :: b :: l2, d = a := by
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · rfl
            · have h1 : a ≤ d := hpw.1 d hd
              have h2 : d ≤ last := by
                have hpw2 := hpw.2
                rw [← List.dropLast_append_getLast hne] at hpw2 hd
                rcases List.mem_append.mp hd with hm | hm
                · exact (List.pairwise_append.mp hpw2).2.2 d hm last (by simp [last])
                · simp only [List.mem_singleton] at hm; omega
              omega
          refine ⟨[], (a :: b :: l2).length, a,
            ⟨fun _ h => by simp at h, .nil, .nil,
              fun _ => ⟨ha_lt, fun _ h => by simp at h⟩⟩, ?_⟩
          simp only [ascWord, Lo, Hi, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
          exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        · -- a < last: peel (a, last) and recurse on mid!
          have hmid_len : mid.length < k := by
            have : mid.length = l2.length := by simp [mid]
            simp only [List.length_cons] at hn; omega
          have hpw2 := hpw.2
          rw [← List.dropLast_append_getLast hne] at hpw2
          have hmid_pw : mid.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw2).1
          have hmid_lt : ∀ d ∈ mid, d < 10 :=
            fun d hd => hlt d (List.mem_cons_of_mem _ (List.dropLast_subset _ hd))
          obtain ⟨ps, z, c, hsp, hmid_eq⟩ := ih mid.length hmid_len mid hmid_pw hmid_lt rfl
          have ha_le_mid : ∀ d ∈ mid, a ≤ d :=
            fun d hd => hpw.1 d (List.dropLast_subset _ hd)
          have hmid_le_last : ∀ d ∈ mid, d ≤ last :=
            fun d hd => (List.pairwise_append.mp hpw2).2.2 d hd last (by simp [last])
          have hmem_asc : ∀ p ∈ ps, p.1 ∈ mid ∧ p.2 ∈ mid := by
            intro p hp
            rw [hmid_eq]
            simp only [ascWord, Lo, Hi, List.mem_append, List.mem_map, List.mem_reverse]
            exact ⟨Or.inl ⟨p, hp, rfl⟩, Or.inr (Or.inr ⟨p, hp, rfl⟩)⟩
          refine ⟨(a, last) :: ps, z, c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨by omega, hlast_lt⟩
            · exact hsp.1 p hp
          · simp only [Lo, List.map_cons, List.pairwise_cons]
            refine ⟨fun x hx => ?_, hsp.2.1⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact ha_le_mid p.1 (hmem_asc p hp).1
          · simp only [Hi, List.map_cons, List.pairwise_cons]
            refine ⟨fun x hx => ?_, hsp.2.2.1⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact hmid_le_last p.2 (hmem_asc p hp).2
          · intro hz
            obtain ⟨hc, hcp⟩ := hsp.2.2.2 hz
            refine ⟨hc, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp
            · have hcm : c ∈ mid := by
                rw [hmid_eq]
                simp [ascWord, List.mem_replicate, hz.ne']
              exact ⟨ha_le_mid c hcm, hmid_le_last c hcm⟩
            · exact hcp p hp
          · rw [hsplit, hmid_eq]
            simp [ascWord, Lo, Hi, List.append_assoc]

-- === Section 3: Pair-count & z-count extraction from SortedPairs ===

private theorem sorted_bag_eq_of_perm (h : Hist) (l : List ℕ)
    (hs : l.Pairwise (· ≤ ·)) (hp : (l : Multiset ℕ) = bag h) :
    (bag h).sort (· ≤ ·) = l := by
  have h1 : ((bag h).sort (· ≤ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hp]
  exact h1.eq_of_pairwise' ((bag h).pairwise_sort (· ≤ ·)) hs

private theorem bag_count_eq (h : Hist) (d : ℕ) :
    (bag h).count d = if hd : d < 10 then h ⟨d, hd⟩ else 0 := by
  simp only [bag, Multiset.count_sum', Multiset.count_replicate]
  split_ifs with hd
  · let j : Fin 10 := ⟨d, hd⟩
    change (∑ i : Fin 10, if i.val = j.val then h i else 0) = h j
    simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : i.val ≠ d := fun e => hd (e ▸ i.isLt)
    simp [this]

private theorem ascWord_count (ps : List Pair) (z c d : ℕ) :
    (ascWord ps z c).count d =
      (ps.map Prod.fst).count d + (ps.map Prod.snd).count d + (if d = c then z else 0) := by
  simp only [ascWord, Lo, Hi, List.count_append, List.map_reverse, List.count_reverse,
    List.count_replicate, beq_iff_eq]
  by_cases h : d = c
  · subst h; simp; omega
  · simp [h, Ne.symm h]

private theorem list_count_map_fst (ps : List Pair) (hl : Legal ps) (d : ℕ) :
    (ps.map Prod.fst).count d = ∑ b ∈ Finset.Ioo d 10, ps.count (d, b) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, List.count_cons, ih']
    have hsum : (∑ b ∈ Finset.Ioo d 10, (if p == (d, b) then 1 else 0)) =
        if p.1 == d then 1 else 0 := by
      by_cases h1 : p.1 = d
      · have hmem : p.2 ∈ Finset.Ioo d 10 := Finset.mem_Ioo.mpr ⟨by omega, hp.2⟩
        rw [Finset.sum_eq_single p.2]
        · simp [h1, Prod.ext_iff]
        · intro b _ hne; simp [Prod.ext_iff, Ne.symm hne]
        · intro hm; exact absurd hmem hm
      · simp only [beq_iff_eq, h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Prod.ext_iff, h1]
    simp only [Finset.sum_add_distrib, hsum]

private theorem list_count_map_snd (ps : List Pair) (hl : Legal ps) (d : ℕ) :
    (ps.map Prod.snd).count d = ∑ a ∈ Finset.range d, ps.count (a, d) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, List.count_cons, ih']
    have hsum : (∑ a ∈ Finset.range d, (if p == (a, d) then 1 else 0)) =
        if p.2 == d then 1 else 0 := by
      by_cases h2 : p.2 = d
      · have hmem : p.1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single p.1]
        · simp [h2, Prod.ext_iff]
        · intro a _ hne; simp [Prod.ext_iff, Ne.symm hne]
        · intro hm; exact absurd hmem hm
      · simp only [beq_iff_eq, h2, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [Prod.ext_iff, h2]
    simp only [Finset.sum_add_distrib, hsum]

private theorem list_count_map_gap (ps : List Pair) (hl : Legal ps) (g : ℕ) :
    (ps.map gap).count g = if 1 ≤ g ∧ g ≤ 9 then ∑ a ∈ Finset.range (10 - g), ps.count (a, a + g) else 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, List.count_cons, ih']
    by_cases hg : 1 ≤ g ∧ g ≤ 9
    · simp only [hg, and_self, ↓reduceIte]
      have hsum : (∑ a ∈ Finset.range (10 - g), (if p == (a, a + g) then 1 else 0)) =
          if gap p == g then 1 else 0 := by
        by_cases hpg : gap p = g
        · have hmem : p.1 ∈ Finset.range (10 - g) := Finset.mem_range.mpr (by dsimp [gap] at hpg; omega)
          rw [Finset.sum_eq_single p.1]
          · simp [hpg, Prod.ext_iff, show p.2 = p.1 + g by dsimp [gap] at hpg; omega]
          · intro a _ hne; simp [Prod.ext_iff, Ne.symm hne]
          · intro hm; exact absurd hmem hm
        · simp only [beq_iff_eq, hpg, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          simp only [Prod.ext_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro h1 h2; apply hpg; dsimp [gap]; omega
      simp only [Finset.sum_add_distrib, hsum]
    · have hne : gap p ≠ g := by dsimp [gap]; omega
      simp [hg, hne]

private theorem list_count_map_nine_sub_gap (ps : List Pair) (hl : Legal ps) (d : ℕ) :
    (ps.map (fun p => 9 - gap p)).count d =
      if d ≤ 8 then ∑ a ∈ Finset.range (d + 1), ps.count (a, a + (9 - d)) else 0 := by
  have hconv : (ps.map (fun p => 9 - gap p)).count d = if d ≤ 8 then (ps.map gap).count (9 - d) else 0 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := hl p (by simp)
      have ih' := ih (fun q hq => hl q (by simp [hq]))
      simp only [List.map_cons, List.count_cons, ih']
      by_cases hd : d ≤ 8
      · simp only [hd, ↓reduceIte]
        have heq : (9 - gap p == d) = (gap p == 9 - d) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, gap]; omega
        rw [heq]
      · have hne : 9 - gap p ≠ d := by dsimp [gap]; omega
        simp [hd, hne]
  rw [hconv]
  split_ifs with hd
  · rw [list_count_map_gap ps hl (9 - d), if_pos (by omega)]
    congr 1; congr 1; omega
  · rfl

-- === Section 4: Non-crossing cut soundness ===

private theorem pairwise_le_ge_no_cross {ps : List Pair}
    (hlo : (Lo ps).Pairwise (· ≤ ·)) (hhi : (Hi ps).Pairwise (· ≥ ·))
    {p q : Pair} (hp : p ∈ ps) (hq : q ∈ ps) :
    ¬ (p.1 < q.1 ∧ p.2 < q.2) := by
  induction ps with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [Lo, Hi, List.map_cons, List.pairwise_cons] at hlo hhi
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · omega
    · have h2 := hhi.1 q.2 (List.mem_map.mpr ⟨q, hq', rfl⟩)
      omega
    · have h1 := hlo.1 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩)
      omega
    · exact ih hlo.2 hhi.2 hp' hq'

theorem sortedPairs_cut {ps : List Pair} {z c : ℕ} (hsp : SortedPairs ps z c)
    (ca cb : ℕ) (hcab : ca < cb) :
    ((∀ a b, a < b → b < 10 → a ≤ ca → b < cb → ps.count (a, b) = 0) ∧
     (∀ d, d ≤ ca → (if d = c then z else 0) = 0)) ∨
    ((∀ a b, a < b → b < 10 → ca < a → cb ≤ b → ps.count (a, b) = 0) ∧
     (∀ d, cb ≤ d → (if d = c then z else 0) = 0)) := by
  by_contra h
  push Not at h
  obtain ⟨hL, hR⟩ := h
  -- Either L has a positive pair or positive z, and same for R!
  have exL : (∃ a b, (a, b) ∈ ps ∧ a ≤ ca ∧ b < cb) ∨ (0 < z ∧ c ≤ ca) := by
    by_cases hLp : ∀ a b, a < b → b < 10 → a ≤ ca → b < cb → ps.count (a, b) = 0
    · obtain ⟨d, hd, hdz⟩ := hL hLp
      split_ifs at hdz with hdc
      · exact Or.inr ⟨by omega, hdc ▸ hd⟩
      · exact absurd rfl hdz
    · push Not at hLp
      obtain ⟨a, b, _, _, ha, hb, hcnt⟩ := hLp
      exact Or.inl ⟨a, b, List.count_pos_iff.mp (by omega), ha, hb⟩
  have exR : (∃ a b, (a, b) ∈ ps ∧ ca < a ∧ cb ≤ b) ∨ (0 < z ∧ cb ≤ c) := by
    by_cases hRp : ∀ a b, a < b → b < 10 → ca < a → cb ≤ b → ps.count (a, b) = 0
    · obtain ⟨d, hd, hdz⟩ := hR hRp
      split_ifs at hdz with hdc
      · exact Or.inr ⟨by omega, hdc ▸ hd⟩
      · exact absurd rfl hdz
    · push Not at hRp
      obtain ⟨a, b, _, _, ha, hb, hcnt⟩ := hRp
      exact Or.inl ⟨a, b, List.count_pos_iff.mp (by omega), ha, hb⟩
  rcases exL with ⟨a1, b1, h1, ha1, hb1⟩ | ⟨hz1, hc1⟩ <;>
    rcases exR with ⟨a2, b2, h2, ha2, hb2⟩ | ⟨hz2, hc2⟩
  · exact pairwise_le_ge_no_cross hsp.2.1 hsp.2.2.1 h1 h2 ⟨by omega, by omega⟩
  · have := (hsp.2.2.2 hz2).2 (a1, b1) h1; omega
  · have := (hsp.2.2.2 hz1).2 (a2, b2) h2; omega
  · omega

-- === Section 5: Gap extrema & step package ===

private theorem gap_bounds {ps : List Pair} {z c : ℕ} (hsp : SortedPairs ps z c) (hn : ps ≠ []) :
    let H := gap (ps.head hn)
    let L := gap (ps.getLast hn)
    1 ≤ L ∧ L ≤ H ∧ H ≤ 9 ∧
    ∀ p ∈ ps, L ≤ gap p ∧ gap p ≤ H := by
  have h1 : ∀ p ∈ ps, (ps.head hn).1 ≤ p.1 ∧ p.2 ≤ (ps.head hn).2 := by
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hn
    have hlo := hsp.2.1; have hhi := hsp.2.2.1
    simp only [Lo, Hi, List.map_cons, List.pairwise_cons] at hlo hhi
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨hlo.1 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩), hhi.1 p.2 (List.mem_map.mpr ⟨p, hp', rfl⟩)⟩
  have h2 : ∀ p ∈ ps, p.1 ≤ (ps.getLast hn).1 ∧ (ps.getLast hn).2 ≤ p.2 := by
    have hsplit := (List.dropLast_append_getLast hn).symm
    have hlo := hsp.2.1; have hhi := hsp.2.2.1
    rw [hsplit] at hlo hhi
    simp only [Lo, Hi, List.map_append, List.map_singleton, List.pairwise_append] at hlo hhi
    intro p hp
    rw [hsplit] at hp
    rcases List.mem_append.mp hp with hp' | hp'
    · exact ⟨hlo.2.2 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩) _ (by simp),
             hhi.2.2 p.2 (List.mem_map.mpr ⟨p, hp', rfl⟩) _ (by simp)⟩
    · simp only [List.mem_singleton] at hp'; subst hp'; exact ⟨le_rfl, le_rfl⟩
  have hL := hsp.1 _ (List.getLast_mem hn)
  have hH := hsp.1 _ (List.head_mem hn)
  have hLH := h1 _ (List.getLast_mem hn)
  refine ⟨by dsimp [gap]; omega, by dsimp [gap]; omega, by dsimp [gap]; omega, fun p hp => ?_⟩
  have a := h1 p hp; have b := h2 p hp
  dsimp [gap]; omega

-- Forward verification of the 3 explicit phases!
def phase1 (a b c : ℕ) : Hist := ![1, a, 0, b + 1, c + 2, c + 1, b + 2, 0, a + 1, 0]
def phase2 (a b c : ℕ) : Hist := ![1, c, a + 2, b + 1, 0, 0, b + 1, a + 1, c + 2, 0]
def phase3 (a b c : ℕ) : Hist := ![0, 0, c + 2, b + 1, a + 1, a + 1, b + 2, c, 1, 0]

private theorem multiset_eq_bag_iff (h : Hist) (l : List ℕ) (hlt : ∀ d ∈ l, d < 10) :
    (l : Multiset ℕ) = bag h ↔ ∀ i : Fin 10, l.count i.val = h i := by
  constructor
  · intro he i
    have := congrArg (Multiset.count i.val) he
    simpa [bag_count_eq, i.isLt] using this
  · intro hc
    apply Multiset.ext.mpr
    intro d
    rw [Multiset.coe_count, bag_count_eq]
    split_ifs with hd
    · exact hc ⟨d, hd⟩
    · exact List.count_eq_zero_of_not_mem (fun hm => hd (hlt d hm))

private theorem step_of_ascWord (h : Hist) (ps : List Pair) (z c : ℕ)
    (hsp : SortedPairs ps z c) (hn : ps ≠ []) (hc : c < 10)
    (hbag : (ascWord ps z c : Multiset ℕ) = bag h)
    (hHpos : 0 < gap (ps.head hn))
    (hlast_pos : ∀ hne : outWord ps z ≠ [], (outWord ps z).getLast hne ≠ 0) :
    (∀ i : Fin 10, (step h i : ℤ) =
      ((ps.map gap).count i.val : ℤ) + ((ps.map (fun p => 9 - gap p)).count i.val : ℤ) +
      (if i.val = 9 then (z : ℤ) else 0) + cor (gap (ps.head hn)) (gap (ps.getLast hn)) i.val) ∧
    numDigits (output h) = 2 * ps.length + z := by
  have hpw_asc : (ascWord ps z c).Pairwise (· ≤ ·) := by
    unfold ascWord
    rw [List.pairwise_append]
    refine ⟨hsp.2.1, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
      · rw [Hi, List.map_reverse]
        exact List.pairwise_reverse.mpr hsp.2.2.1
      · intro x hx y hy
        rw [List.mem_replicate] at hx
        obtain ⟨hz, rfl⟩ := hx
        simp only [Hi, List.mem_map, List.mem_reverse] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        exact ((hsp.2.2.2 (Nat.pos_of_ne_zero hz)).2 p hp).2
    · intro x hx y hy
      simp only [Lo, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [List.mem_append, List.mem_replicate, Hi, List.mem_map, List.mem_reverse] at hy
      rcases hy with ⟨hz, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ((hsp.2.2.2 (Nat.pos_of_ne_zero hz)).2 p hp).1
      · by_contra hgt
        push Not at hgt
        have := hsp.1 p hp; have := hsp.1 q hq
        exact pairwise_le_ge_no_cross hsp.2.1 hsp.2.2.1 hq hp ⟨by omega, by omega⟩
  have hsort : (bag h).sort (· ≤ ·) = ascWord ps z c := sorted_bag_eq_of_perm h _ hpw_asc hbag
  have hdig : Nat.digits 10 (output h) = outWord ps z := by
    unfold output; rw [hsort]
    exact outWord_digits ps z c hsp.1 hn hc hlast_pos
  have hout_nz : output h ≠ 0 := by
    intro h0; rw [h0, Nat.digits_zero] at hdig
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hn
    simp [outWord, negDigits] at hdig
  have hlen : (outWord ps z).length = 2 * ps.length + z := by
    have := (outWord_spec ps z c hsp.1 hn hc).1
    rw [this]; simp [ascWord, Lo, Hi]; omega
  refine ⟨fun i => ?_, ?_⟩
  · unfold step; rw [hdig]; exact count_word_histogram ps z hn hsp.1 i.val
  · simp [numDigits, hout_nz, hdig, hlen]

-- Helper: last element of outWord ps z when ps ≠ []!
private theorem outWord_getLast_ne_zero (ps : List Pair) (z : ℕ) (hl : Legal ps) (hn : ps ≠ [])
    (hlast : 2 ≤ ps.length ∨ 2 ≤ gap (ps.head hn)) :
    ∀ hne : outWord ps z ≠ [], (outWord ps z).getLast hne ≠ 0 := by
  have hrn : ps.reverse ≠ [] := by simpa using hn
  obtain ⟨q, qs, hrev⟩ := List.exists_cons_of_ne_nil hrn
  have hpos_ne : posDigits ps.reverse ≠ [] := by rw [hrev]; simp [posDigits]
  intro hne
  have hgl : (outWord ps z).getLast hne = (posDigits ps.reverse).getLast hpos_ne := by
    simp only [outWord]
    rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hpos_ne)]
    rw [List.getLast_append_of_ne_nil _ hpos_ne]
  rw [hgl]; clear hgl; revert hpos_ne; rw [hrev]; intro hpos_ne
  cases qs with
  | nil =>
    have hps : ps = [q] := by
      have := congrArg List.reverse hrev
      simpa using this
    subst hps
    rcases hlast with h2 | h2
    · simp at h2
    · simp only [posDigits, List.map_nil, List.getLast_singleton, List.head_cons] at h2 ⊢
      omega
  | cons q' qs' =>
    have hmem := List.getLast_mem (l := (q' :: qs').map gap) (by simp)
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    have hpin : p ∈ ps := by
      have : p ∈ ps.reverse := by rw [hrev]; exact List.mem_cons_of_mem _ hp
      simpa using this
    have := hl p hpin
    simp only [posDigits, List.getLast_cons (show ((q' :: qs').map gap) ≠ [] by simp)]
    rw [← hpe]; dsimp [gap]; omega

-- Helper to prove pairwise sorted on concatenated replicate lists
private theorem pairwise_append_const {α : Type*} {r : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.Pairwise r) (h2 : l2.Pairwise r) (h12 : ∀ a ∈ l1, ∀ b ∈ l2, r a b) :
    (l1 ++ l2).Pairwise r := List.pairwise_append.mpr ⟨h1, h2, h12⟩

private theorem pairwise_rep_le (n x : ℕ) : (List.replicate n x).Pairwise (· ≤ ·) :=
  List.pairwise_replicate.mpr (Or.inr le_rfl)

private theorem pairwise_rep_ge (n x : ℕ) : (List.replicate n x).Pairwise (· ≥ ·) :=
  List.pairwise_replicate.mpr (Or.inr le_rfl)

private theorem step_phase1 (a b c : ℕ) :
    step (phase1 a b c) = phase2 a b c ∧ numDigits (output (phase1 a b c)) = 8 + 2 * (a + b + c) := by
  let ps1 : List Pair := [(0, 8)] ++ List.replicate a (1, 8) ++
    List.replicate (b + 1) (3, 6) ++ [(4, 6)] ++ List.replicate (c + 1) (4, 5)
  have h1_len : ps1.length = 4 + a + b + c := by simp [ps1]; omega
  have h1_ne : ps1 ≠ [] := by simp [ps1]
  have h1_sp : SortedPairs ps1 0 0 := by
    refine ⟨?_, ?_, ?_, fun h => by omega⟩
    · intro p hp; simp only [ps1, List.mem_append, List.mem_singleton, List.mem_replicate] at hp
      rcases hp with (((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩ <;> omega
    · simp only [ps1, Lo, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_le a 1) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (b + 1) 3) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (c + 1) 4) (by intro x hx y hy; simp at hx hy; omega)
    · simp only [ps1, Hi, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_ge a 8) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (b + 1) 6) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (c + 1) 5) (by intro x hx y hy; simp at hx hy; omega)
  have h1_bag : (ascWord ps1 0 0 : Multiset ℕ) = bag (phase1 a b c) := by
    rw [multiset_eq_bag_iff]
    · intro i; rw [ascWord_count]
      fin_cases i <;> (simp [ps1, phase1, List.count_replicate]; try omega)
    · intro d hd
      simp only [ascWord, Lo, Hi, ps1, List.mem_append, List.mem_map, List.mem_reverse,
        List.mem_singleton, List.mem_replicate] at hd
      rcases hd with ⟨p, (((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩, rfl⟩ |
        ⟨h0, _⟩ | ⟨p, (((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩, rfl⟩ <;> omega
  have h1_head : gap (ps1.head h1_ne) = 8 := by simp [ps1, gap]
  have h1_last : gap (ps1.getLast h1_ne) = 1 := by
    have hne' : List.replicate (c + 1) (4, 5) ≠ [] := by simp
    simp only [ps1, List.getLast_append_of_ne_nil _ hne', List.getLast_replicate, gap]
  obtain ⟨h1_step, h1_dig⟩ := step_of_ascWord (phase1 a b c) ps1 0 0 h1_sp h1_ne (by decide)
    h1_bag (by omega) (outWord_getLast_ne_zero ps1 0 h1_sp.1 h1_ne (Or.inl (by omega)))
  refine ⟨?_, by omega⟩
  ext i
  have hi := h1_step i
  rw [h1_head, h1_last] at hi
  fin_cases i <;> simp [ps1, phase2, gap, cor, ind, List.count_replicate] at hi ⊢ <;> omega

private theorem step_phase2 (a b c : ℕ) :
    step (phase2 a b c) = phase3 a b c ∧ numDigits (output (phase2 a b c)) = 8 + 2 * (a + b + c) := by
  let ps2 : List Pair := [(0, 8)] ++ List.replicate c (1, 8) ++ [(2, 8)] ++
    List.replicate (a + 1) (2, 7) ++ List.replicate (b + 1) (3, 6)
  have h2_len : ps2.length = 4 + a + b + c := by simp [ps2]; omega
  have h2_ne : ps2 ≠ [] := by simp [ps2]
  have h2_sp : SortedPairs ps2 0 0 := by
    refine ⟨?_, ?_, ?_, fun h => by omega⟩
    · intro p hp; simp only [ps2, List.mem_append, List.mem_singleton, List.mem_replicate] at hp
      rcases hp with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · simp only [ps2, Lo, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_le c 1) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (a + 1) 2) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (b + 1) 3) (by intro x hx y hy; simp at hx hy; omega)
    · simp only [ps2, Hi, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_ge c 8) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (a + 1) 7) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (b + 1) 6) (by intro x hx y hy; simp at hx hy; omega)
  have h2_bag : (ascWord ps2 0 0 : Multiset ℕ) = bag (phase2 a b c) := by
    rw [multiset_eq_bag_iff]
    · intro i; rw [ascWord_count]
      fin_cases i <;> (simp [ps2, phase2, List.count_replicate]; try omega)
    · intro d hd
      simp only [ascWord, Lo, Hi, ps2, List.mem_append, List.mem_map, List.mem_reverse,
        List.mem_singleton, List.mem_replicate] at hd
      rcases hd with ⟨p, (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩, rfl⟩ |
        ⟨h0, _⟩ | ⟨p, (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩, rfl⟩ <;> omega
  have h2_head : gap (ps2.head h2_ne) = 8 := by simp [ps2, gap]
  have h2_last : gap (ps2.getLast h2_ne) = 3 := by
    have hne' : List.replicate (b + 1) (3, 6) ≠ [] := by simp
    simp only [ps2, List.getLast_append_of_ne_nil _ hne', List.getLast_replicate, gap]
  obtain ⟨h2_step, h2_dig⟩ := step_of_ascWord (phase2 a b c) ps2 0 0 h2_sp h2_ne (by decide)
    h2_bag (by omega) (outWord_getLast_ne_zero ps2 0 h2_sp.1 h2_ne (Or.inl (by omega)))
  refine ⟨?_, by omega⟩
  ext i
  have hi := h2_step i
  rw [h2_head, h2_last] at hi
  fin_cases i <;> simp [ps2, phase3, gap, cor, ind, List.count_replicate] at hi ⊢ <;> omega

private theorem step_phase3 (a b c : ℕ) :
    step (phase3 a b c) = phase1 a b c ∧ numDigits (output (phase3 a b c)) = 8 + 2 * (a + b + c) := by
  let ps3 : List Pair := [(2, 8)] ++ List.replicate c (2, 7) ++ [(2, 6)] ++
    List.replicate (b + 1) (3, 6) ++ List.replicate (a + 1) (4, 5)
  have h3_len : ps3.length = 4 + a + b + c := by simp [ps3]; omega
  have h3_ne : ps3 ≠ [] := by simp [ps3]
  have h3_sp : SortedPairs ps3 0 0 := by
    refine ⟨?_, ?_, ?_, fun h => by omega⟩
    · intro p hp; simp only [ps3, List.mem_append, List.mem_singleton, List.mem_replicate] at hp
      rcases hp with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · simp only [ps3, Lo, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_le c 2) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (b + 1) 3) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_le (a + 1) 4) (by intro x hx y hy; simp at hx hy; omega)
    · simp only [ps3, Hi, List.map_append, List.map_singleton, List.map_replicate]
      refine pairwise_append_const (pairwise_append_const (pairwise_append_const (pairwise_append_const
        (by simp) (pairwise_rep_ge c 7) (by intro x hx y hy; simp at hx hy; omega))
        (by simp) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (b + 1) 6) (by intro x hx y hy; simp at hx hy; omega))
        (pairwise_rep_ge (a + 1) 5) (by intro x hx y hy; simp at hx hy; omega)
  have h3_bag : (ascWord ps3 0 0 : Multiset ℕ) = bag (phase3 a b c) := by
    rw [multiset_eq_bag_iff]
    · intro i; rw [ascWord_count]
      fin_cases i <;> (simp [ps3, phase3, List.count_replicate]; try omega)
    · intro d hd
      simp only [ascWord, Lo, Hi, ps3, List.mem_append, List.mem_map, List.mem_reverse,
        List.mem_singleton, List.mem_replicate] at hd
      rcases hd with ⟨p, (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩, rfl⟩ |
        ⟨h0, _⟩ | ⟨p, (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩, rfl⟩ <;> omega
  have h3_head : gap (ps3.head h3_ne) = 6 := by simp [ps3, gap]
  have h3_last : gap (ps3.getLast h3_ne) = 1 := by
    have hne' : List.replicate (a + 1) (4, 5) ≠ [] := by simp
    simp only [ps3, List.getLast_append_of_ne_nil _ hne', List.getLast_replicate, gap]
  obtain ⟨h3_step, h3_dig⟩ := step_of_ascWord (phase3 a b c) ps3 0 0 h3_sp h3_ne (by decide)
    h3_bag (by omega) (outWord_getLast_ne_zero ps3 0 h3_sp.1 h3_ne (Or.inl (by omega)))
  refine ⟨?_, by omega⟩
  ext i
  have hi := h3_step i
  rw [h3_head, h3_last] at hi
  fin_cases i <;> simp [ps3, phase1, gap, cor, ind, List.count_replicate] at hi ⊢ <;> omega

theorem forward_phases (a b c : ℕ) :
    let n := 8 + 2 * (a + b + c)
    step (phase1 a b c) = phase2 a b c ∧
    step (phase2 a b c) = phase3 a b c ∧
    step (phase3 a b c) = phase1 a b c ∧
    numDigits (output (phase1 a b c)) = n ∧
    numDigits (output (phase2 a b c)) = n ∧
    numDigits (output (phase3 a b c)) = n :=
  let ⟨s1, d1⟩ := step_phase1 a b c
  let ⟨s2, d2⟩ := step_phase2 a b c
  let ⟨s3, d3⟩ := step_phase3 a b c
  ⟨s1, s2, s3, d1, d2, d3⟩



-- === Section 6: StateData extraction & Boundary Lemma 1 ===

private structure StateData (n : ℕ) (h : Hist) where
  ps : List Pair
  z : ℕ
  c : ℕ
  hc : c < 10
  hsp : SortedPairs ps z c
  hne : ps ≠ []
  H : ℕ
  L : ℕ
  hH_eq : H = gap (ps.head hne)
  hL_eq : L = gap (ps.getLast hne)
  hH : 1 ≤ H ∧ H ≤ 9
  hL : 1 ≤ L ∧ L ≤ H
  hgap : ∀ p ∈ ps, L ≤ gap p ∧ gap p ≤ H
  h_eq : ∀ d : Fin 10, h d =
    (∑ b ∈ Finset.Ioo d.val 10, ps.count (d.val, b)) +
    (∑ a ∈ Finset.range d.val, ps.count (a, d.val)) +
    (if d.val = c then z else 0)
  step_eq : ∀ d : Fin 10, (step h d : ℤ) =
    ((if 1 ≤ d.val ∧ d.val ≤ 9 then ∑ a ∈ Finset.range (10 - d.val), ps.count (a, a + d.val) else 0) : ℕ) +
    ((if d.val ≤ 8 then ∑ a ∈ Finset.range (d.val + 1), ps.count (a, a + (9 - d.val)) else 0) : ℕ) +
    (if d.val = 9 then (z : ℤ) else 0) + cor H L d.val
  hsum : ∑ d : Fin 10, h d = n
  hlen : 2 * ps.length + z = n

private theorem step_zero_of_output_zero {h : Hist} (h0 : output h = 0) :
    step h = fun _ => 0 := by
  ext i; simp [step, h0]

private theorem output_zero_of_zero : output (fun _ => 0) = 0 := by
  simp [output, bag]

private theorem live_output_ne_zero {n : ℕ} {h : Hist} (hl : live n h) :
    output h ≠ 0 ∧ output (step h) ≠ 0 ∧ output (step (step h)) ≠ 0 := by
  obtain ⟨h3, hne, _, _, _⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hs1 : step h = fun _ => 0 := step_zero_of_output_zero h0
    have hs2 : step (step h) = fun _ => 0 := by rw [hs1]; exact step_zero_of_output_zero output_zero_of_zero
    have hs3 : step (step (step h)) = fun _ => 0 := by rw [hs2]; exact step_zero_of_output_zero output_zero_of_zero
    rw [h3] at hs3; exact hne (hs1.trans hs3.symm)
  · intro h0
    have hs2 : step (step h) = fun _ => 0 := step_zero_of_output_zero h0
    have hs3 : step (step (step h)) = fun _ => 0 := by rw [hs2]; exact step_zero_of_output_zero output_zero_of_zero
    rw [h3] at hs3
    have hs1 : step h = fun _ => 0 := by rw [hs3]; exact step_zero_of_output_zero output_zero_of_zero
    exact hne (hs1.trans hs3.symm)
  · intro h0
    have hs3 : step (step (step h)) = fun _ => 0 := step_zero_of_output_zero h0
    rw [h3] at hs3
    have hs1 : step h = fun _ => 0 := by rw [hs3]; exact step_zero_of_output_zero output_zero_of_zero
    exact hne (hs1.trans hs3.symm)

private theorem sum_step_eq_numDigits {h : Hist} (hnz : output h ≠ 0) :
    ∑ i : Fin 10, step h i = numDigits (output h) := by
  have h1 : (∑ i : Fin 10, step h i) = (Nat.digits 10 (output h)).length := by
    have hbag : bag (step h) = (Nat.digits 10 (output h) : Multiset ℕ) := by
      apply Multiset.ext.mpr; intro d
      rw [bag_count_eq, Multiset.coe_count]
      split_ifs with hd
      · rfl
      · exact (List.count_eq_zero_of_not_mem fun hm => hd (Nat.digits_lt_base (by decide) hm)).symm
    have hcard := congrArg Multiset.card hbag
    simp only [bag, Multiset.card_sum, Multiset.card_replicate, Multiset.coe_card] at hcard
    exact hcard
  rw [h1]; simp [numDigits, hnz]

private theorem extract_state {n : ℕ} {h : Hist}
    (hsum : ∑ i : Fin 10, h i = n) (hnz : output h ≠ 0) (hnd : numDigits (output h) = n) :
    Nonempty (StateData n h) := by
  let ds := (bag h).sort (· ≤ ·)
  have hds_perm : (ds : Multiset ℕ) = bag h := Multiset.sort_eq _ _
  have hds_pw : ds.Pairwise (· ≤ ·) := (bag h).pairwise_sort (· ≤ ·)
  have hds_lt : ∀ d ∈ ds, d < 10 := by
    intro d hd
    have hmem : d ∈ bag h := hds_perm ▸ (Multiset.mem_coe.mpr hd)
    simp only [bag, Multiset.mem_sum, Multiset.mem_replicate] at hmem
    obtain ⟨i, _, _, rfl⟩ := hmem
    exact i.isLt
  obtain ⟨ps, z, c0, hsp0, hds_eq⟩ := exists_peel ds hds_pw hds_lt
  let c := if z = 0 then 0 else c0
  have hc : c < 10 := by
    dsimp [c]; split_ifs with hz
    · decide
    · exact (hsp0.2.2.2 (Nat.pos_of_ne_zero hz)).1
  have hsp : SortedPairs ps z c := by
    refine ⟨hsp0.1, hsp0.2.1, hsp0.2.2.1, fun hz => ?_⟩
    have : c = c0 := by dsimp [c]; simp [hz.ne']
    rw [this]; exact hsp0.2.2.2 hz
  have hasc : ds = ascWord ps z c := by
    rw [hds_eq]; dsimp [c]; split_ifs with hz
    · subst hz; simp [ascWord]
    · rfl
  have hne : ps ≠ [] := by
    intro hnil; subst hnil
    apply hnz; unfold output
    change Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse = 0
    rw [hasc]; simp [ascWord, Lo, Hi]
  have hds_len : ds.length = n := by
    have := congrArg Multiset.card hds_perm
    simp only [bag, Multiset.coe_card, Multiset.card_sum, Multiset.card_replicate] at this
    omega
  have hdig_len : (Nat.digits 10 (output h)).length = ds.length := by
    rw [hds_len, ← hnd]; simp [numDigits, hnz]
  have hdig : Nat.digits 10 (output h) = outWord ps z := by
    have hout : output h = Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse := by
      unfold output; change Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse = _; rw [hasc]
    rw [hout]
    apply outWord_digits_of_len ps z c hsp.1 hne hc
    rw [← hout, ← hasc]; exact hdig_len
  have hgb := gap_bounds hsp hne
  refine ⟨{
    ps := ps, z := z, c := c, hc := hc, hsp := hsp, hne := hne
    H := gap (ps.head hne), L := gap (ps.getLast hne)
    hH_eq := rfl, hL_eq := rfl
    hH := ⟨by omega, hgb.2.2.1⟩, hL := ⟨hgb.1, hgb.2.1⟩
    hgap := hgb.2.2.2
    h_eq := fun d => by
      have hcnt : ds.count d.val = h d := by
        have := congrArg (Multiset.count d.val) hds_perm
        simpa [Multiset.coe_count, bag_count_eq, d.isLt] using this
      rw [← hcnt, hasc, ascWord_count, list_count_map_fst ps hsp.1, list_count_map_snd ps hsp.1]
    step_eq := fun d => by
      unfold step; rw [hdig, count_word_histogram ps z hne hsp.1 d.val]
      rw [list_count_map_gap ps hsp.1 d.val, list_count_map_nine_sub_gap ps hsp.1 d.val]
    hsum := hsum
    hlen := by
      rw [← hds_len, hasc]; simp [ascWord, Lo, Hi]; omega
  }⟩

private theorem StateData.count_09_eq_min {n : ℕ} {h : Hist} (sd : StateData n h) :
    sd.ps.count (0, 9) = min (h 0) (h 9) := by
  have h0 := sd.h_eq 0
  have h9 := sd.h_eq 9
  have hv0 : (0 : Fin 10).val = 0 := rfl
  have hv9 : (9 : Fin 10).val = 9 := rfl
  rw [hv0] at h0; rw [hv9] at h9
  have h0_ge : sd.ps.count (0, 9) ≤ h 0 := by
    rw [h0]
    have hmem : (9 : ℕ) ∈ Finset.Ioo 0 10 := by decide
    have := Finset.single_le_sum (f := fun b => sd.ps.count (0, b)) (fun _ _ => Nat.zero_le _) hmem
    omega
  have h9_ge : sd.ps.count (0, 9) ≤ h 9 := by
    rw [h9]
    have hmem : (0 : ℕ) ∈ Finset.range 9 := by decide
    have := Finset.single_le_sum (f := fun a => sd.ps.count (a, 9)) (fun _ _ => Nat.zero_le _) hmem
    omega
  rcases sortedPairs_cut sd.hsp 0 9 (by decide) with ⟨hLp, hLz⟩ | ⟨hRp, hRz⟩
  · have h0_eq : h 0 = sd.ps.count (0, 9) := by
      rw [h0]
      have hz0 : (if (0 : ℕ) = sd.c then sd.z else 0) = 0 := hLz 0 le_rfl
      have hsum : ∑ b ∈ Finset.Ioo 0 10, sd.ps.count (0, b) = sd.ps.count (0, 9) := by
        rw [Finset.sum_eq_single 9]
        · intro b hb hne
          have := Finset.mem_Ioo.mp hb
          exact hLp 0 b (by omega) (by omega) le_rfl (by omega)
        · intro hm; exact absurd (by decide : 9 ∈ Finset.Ioo 0 10) hm
      simp only [Finset.range_zero, Finset.sum_empty, hz0, hsum, add_zero]
    omega
  · have h9_eq : h 9 = sd.ps.count (0, 9) := by
      rw [h9]
      have hz9 : (if (9 : ℕ) = sd.c then sd.z else 0) = 0 := hRz 9 le_rfl
      have hsum : ∑ a ∈ Finset.range 9, sd.ps.count (a, 9) = sd.ps.count (0, 9) := by
        rw [Finset.sum_eq_single 0]
        · intro a ha hne
          have := Finset.mem_range.mp ha
          exact hRp a 9 (by omega) (by omega) (by omega) le_rfl
        · intro hm; exact absurd (by decide : 0 ∈ Finset.range 9) hm
      have hioo : Finset.Ioo 9 10 = ∅ := by decide
      simp only [hioo, Finset.sum_empty, zero_add, hz9, hsum, add_zero]
    omega

private theorem StateData.step_zero_eq {n : ℕ} {h : Hist} (sd : StateData n h) :
    (step h 0 : ℤ) = (sd.ps.count (0, 9) : ℤ) + (if sd.L = 1 then 1 else 0) - (if sd.H = 9 then 1 else 0) := by
  have hs := sd.step_eq 0
  have hH := sd.hH; have hL := sd.hL
  simp only [Fin.val_zero, le_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.zero_le,
    Nat.sub_zero, Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_zero,
    show (0 : ℕ) ≠ 9 by decide, cor, ind] at hs
  have h1 : 10 - sd.H ≠ 0 := by omega
  have h2 : (9 - sd.H = 0) ↔ (sd.H = 9) := by omega
  have h3 : (sd.L - 1 = 0) ↔ (sd.L = 1) := by omega
  have h4 : sd.L ≠ 0 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte] at hs
  omega

private theorem StateData.step_nine_eq {n : ℕ} {h : Hist} (sd : StateData n h) :
    (step h 9 : ℤ) = (sd.z : ℤ) + (sd.ps.count (0, 9) : ℤ) +
      (if sd.H = 1 then 1 else 0) - (if sd.L = 9 then 1 else 0) := by
  have hs := sd.step_eq 9
  have hv9 : (9 : Fin 10).val = 9 := rfl
  rw [hv9] at hs
  have hH := sd.hH; have hL := sd.hL
  simp only [show (1 : ℕ) ≤ 9 ∧ 9 ≤ 9 by decide, and_self, ↓reduceIte,
    show 10 - 9 = 1 by decide, Finset.range_one, Finset.sum_singleton, zero_add,
    show ¬((9 : ℕ) ≤ 8) by decide, Nat.cast_zero, add_zero, cor, ind] at hs
  have h1 : (10 - sd.H = 9) ↔ (sd.H = 1) := by omega
  have h2 : 9 - sd.H ≠ 9 := by omega
  have h3 : sd.L - 1 ≠ 9 := by omega
  simp only [h1, h2, h3, ↓reduceIte] at hs
  omega

private theorem StateData.H_eq_9_iff {n : ℕ} {h : Hist} (sd : StateData n h) :
    sd.H = 9 ↔ 0 < sd.ps.count (0, 9) := by
  constructor
  · intro hH
    have hhd := sd.hsp.1 _ (List.head_mem sd.hne)
    have hgap : gap (sd.ps.head sd.hne) = 9 := sd.hH_eq ▸ hH
    have hpair : sd.ps.head sd.hne = (0, 9) := by
      ext <;> (dsimp [gap] at hgap; omega)
    exact List.count_pos_iff.mpr (hpair ▸ List.head_mem sd.hne)
  · intro hpos
    have hmem : (0, 9) ∈ sd.ps := List.count_pos_iff.mp hpos
    have hg := (sd.hgap (0, 9) hmem).2
    have := sd.hH
    dsimp [gap] at hg; omega

private theorem StateData.sig_of_step {n : ℕ} {h : Hist} (sd : StateData n h) (i : Fin 4) :
    (step h ⟨9 - (i.val + 1), by omega⟩ : ℤ) - (step h ⟨i.val + 1, by omega⟩ : ℤ) =
      sig sd.H sd.L i := by
  have hs1 := sd.step_eq ⟨9 - (i.val + 1), by omega⟩
  have hs2 := sd.step_eq ⟨i.val + 1, by omega⟩
  have hi := i.isLt
  have hcond1 : 1 ≤ 9 - (i.val + 1) ∧ 9 - (i.val + 1) ≤ 9 := by omega
  have hcond2 : 9 - (i.val + 1) ≤ 8 := by omega
  have hcond3 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 9 := by omega
  have hcond4 : i.val + 1 ≤ 8 := by omega
  have hne1 : 9 - (i.val + 1) ≠ 9 := by omega
  have hne2 : i.val + 1 ≠ 9 := by omega
  simp only [hcond1, hcond2, hcond3, hcond4, hne1, hne2, and_self, ↓reduceIte, add_zero] at hs1 hs2
  have heqA : (10 - (9 - (i.val + 1))) = i.val + 1 + 1 := by omega
  have heqC : 9 - (9 - (i.val + 1)) = i.val + 1 := by omega
  have heqD : (9 - (i.val + 1) + 1) = 10 - (i.val + 1) := by omega
  rw [heqA, heqC, heqD] at hs1
  rw [hs1, hs2]; unfold sig; ring

private theorem StateData.balanced_step_of_H9_L1 {n : ℕ} {h : Hist} (sd : StateData n h)
    (hH : sd.H = 9) (hL : sd.L = 1) : balanced (step h) := by
  have hsig : ∀ i : Fin 4, sig 9 1 i = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (step h 8 : ℤ) - step h 1 = sig sd.H sd.L 0 := sd.sig_of_step 0
    rw [hH, hL, hsig 0] at h0; omega
  · have h1 : (step h 7 : ℤ) - step h 2 = sig sd.H sd.L 1 := sd.sig_of_step 1
    rw [hH, hL, hsig 1] at h1; omega
  · have h2 : (step h 6 : ℤ) - step h 3 = sig sd.H sd.L 2 := sd.sig_of_step 2
    rw [hH, hL, hsig 2] at h2; omega
  · have h3 : (step h 5 : ℤ) - step h 4 = sig sd.H sd.L 3 := sd.sig_of_step 3
    rw [hH, hL, hsig 3] at h3; omega

private structure CycleBound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2) : Prop where
  h0_le : h0 0 ≤ 1
  h1_le : h1 0 ≤ 1
  h2_le : h2 0 ≤ 1
  m0_eq : sd0.ps.count (0, 9) = if sd0.H = 9 then 1 else 0
  m1_eq : sd1.ps.count (0, 9) = if sd1.H = 9 then 1 else 0
  m2_eq : sd2.ps.count (0, 9) = if sd2.H = 9 then 1 else 0
  h1_0 : h1 0 = if sd0.L = 1 then 1 else 0
  h2_0 : h2 0 = if sd1.L = 1 then 1 else 0
  h0_0 : h0 0 = if sd2.L = 1 then 1 else 0
  ex_zero : sd0.ps.count (0, 9) = 0 ∨ sd1.ps.count (0, 9) = 0 ∨ sd2.ps.count (0, 9) = 0

private theorem cycle_boundary {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (hnb : ¬balanced h0) : CycleBound sd0 sd1 sd2 := by
  have hm0_le : sd0.ps.count (0, 9) ≤ h0 0 := sd0.count_09_eq_min ▸ Nat.min_le_left _ _
  have hm1_le : sd1.ps.count (0, 9) ≤ h1 0 := sd1.count_09_eq_min ▸ Nat.min_le_left _ _
  have hm2_le : sd2.ps.count (0, 9) ≤ h2 0 := sd2.count_09_eq_min ▸ Nat.min_le_left _ _
  have hz0 := sd0.step_zero_eq; rw [hs0] at hz0
  have hz1 := sd1.step_zero_eq; rw [hs1] at hz1
  have hz2 := sd2.step_zero_eq; rw [hs2] at hz2
  have hH0 := sd0.H_eq_9_iff
  have hH1 := sd1.H_eq_9_iff
  have hH2 := sd2.H_eq_9_iff
  have hex : sd0.ps.count (0, 9) = 0 ∨ sd1.ps.count (0, 9) = 0 ∨ sd2.ps.count (0, 9) = 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨p0, p1, p2⟩ := hall
    have eH0 : sd0.H = 9 := hH0.mpr (Nat.pos_of_ne_zero p0)
    have eH1 : sd1.H = 9 := hH1.mpr (Nat.pos_of_ne_zero p1)
    have eH2 : sd2.H = 9 := hH2.mpr (Nat.pos_of_ne_zero p2)
    have b0 : (h1 0 : ℤ) ≤ sd0.ps.count (0, 9) := by rw [hz0, eH0]; split_ifs <;> omega
    have b1 : (h2 0 : ℤ) ≤ sd1.ps.count (0, 9) := by rw [hz1, eH1]; split_ifs <;> omega
    have eL2 : sd2.L = 1 := by
      by_contra hne
      rw [eH2] at hz2; simp only [hne, ↓reduceIte] at hz2
      omega
    exact hnb (hs2 ▸ sd2.balanced_step_of_H9_L1 eH2 eL2)
  have hle : h0 0 ≤ 1 ∧ h1 0 ≤ 1 ∧ h2 0 ≤ 1 := by
    have step_le : ∀ {a b : Hist} (sda : StateData n a), step a = b →
        (sda.ps.count (0, 9) ≤ 1) → b 0 ≤ 1 := by
      intro a b sda hab hma
      have hza := sda.step_zero_eq; rw [hab] at hza
      have hHa := sda.H_eq_9_iff
      by_cases h0a : sda.ps.count (0, 9) = 0
      · have : sda.H ≠ 9 := fun e => by have := hHa.mp e; omega
        simp only [h0a, this, ↓reduceIte] at hza; split_ifs at hza <;> omega
      · have : sda.H = 9 := hHa.mpr (by omega)
        simp only [this, ↓reduceIte] at hza; split_ifs at hza <;> omega
    rcases hex with c0 | c1 | c2
    · have b1 : h1 0 ≤ 1 := step_le sd0 hs0 (by omega)
      have b2 : h2 0 ≤ 1 := step_le sd1 hs1 (by omega)
      have b0 : h0 0 ≤ 1 := step_le sd2 hs2 (by omega)
      exact ⟨b0, b1, b2⟩
    · have b2 : h2 0 ≤ 1 := step_le sd1 hs1 (by omega)
      have b0 : h0 0 ≤ 1 := step_le sd2 hs2 (by omega)
      have b1 : h1 0 ≤ 1 := step_le sd0 hs0 (by omega)
      exact ⟨b0, b1, b2⟩
    · have b0 : h0 0 ≤ 1 := step_le sd2 hs2 (by omega)
      have b1 : h1 0 ≤ 1 := step_le sd0 hs0 (by omega)
      have b2 : h2 0 ≤ 1 := step_le sd1 hs1 (by omega)
      exact ⟨b0, b1, b2⟩
  have em0 : sd0.ps.count (0, 9) = if sd0.H = 9 then 1 else 0 := by
    by_cases h9 : sd0.H = 9
    · simp only [h9, ↓reduceIte]; have := hH0.mp h9; omega
    · simp only [h9, ↓reduceIte]; by_contra hne; exact h9 (hH0.mpr (Nat.pos_of_ne_zero hne))
  have em1 : sd1.ps.count (0, 9) = if sd1.H = 9 then 1 else 0 := by
    by_cases h9 : sd1.H = 9
    · simp only [h9, ↓reduceIte]; have := hH1.mp h9; omega
    · simp only [h9, ↓reduceIte]; by_contra hne; exact h9 (hH1.mpr (Nat.pos_of_ne_zero hne))
  have em2 : sd2.ps.count (0, 9) = if sd2.H = 9 then 1 else 0 := by
    by_cases h9 : sd2.H = 9
    · simp only [h9, ↓reduceIte]; have := hH2.mp h9; omega
    · simp only [h9, ↓reduceIte]; by_contra hne; exact h9 (hH2.mpr (Nat.pos_of_ne_zero hne))
  have eq10 : h1 0 = if sd0.L = 1 then 1 else 0 := by
    rw [em0] at hz0
    by_cases h9 : sd0.H = 9 <;> by_cases h1' : sd0.L = 1 <;> simp only [h9, h1', ↓reduceIte] at hz0 ⊢ <;> omega
  have eq20 : h2 0 = if sd1.L = 1 then 1 else 0 := by
    rw [em1] at hz1
    by_cases h9 : sd1.H = 9 <;> by_cases h1' : sd1.L = 1 <;> simp only [h9, h1', ↓reduceIte] at hz1 ⊢ <;> omega
  have eq00 : h0 0 = if sd2.L = 1 then 1 else 0 := by
    rw [em2] at hz2
    by_cases h9 : sd2.H = 9 <;> by_cases h1' : sd2.L = 1 <;> simp only [h9, h1', ↓reduceIte] at hz2 ⊢ <;> omega
  exact {
    h0_le := hle.1, h1_le := hle.2.1, h2_le := hle.2.2
    m0_eq := em0, m1_eq := em1, m2_eq := em2
    h1_0 := eq10, h2_0 := eq20, h0_0 := eq00
    ex_zero := hex
  }

-- === Section 7: Pure-Nat Farkas Certificate Checkers & Soundness ===

private def cutAB (i : Nat) : Nat × Nat :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then (if i < 1 then (0, 1) else (0, 2))
        else if i < 3 then (0, 3) else if i < 4 then (0, 4) else (0, 5)
      else
        if i < 8 then (if i < 6 then (0, 6) else if i < 7 then (0, 7) else (0, 8))
        else if i < 9 then (0, 9) else if i < 10 then (1, 2) else (1, 3)
    else
      if i < 16 then
        if i < 13 then (if i < 12 then (1, 4) else (1, 5))
        else if i < 14 then (1, 6) else if i < 15 then (1, 7) else (1, 8)
      else
        if i < 19 then (if i < 17 then (1, 9) else if i < 18 then (2, 3) else (2, 4))
        else if i < 20 then (2, 5) else if i < 21 then (2, 6) else (2, 7)
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then (if i < 23 then (2, 8) else (2, 9))
        else if i < 25 then (3, 4) else if i < 26 then (3, 5) else (3, 6)
      else
        if i < 30 then (if i < 28 then (3, 7) else if i < 29 then (3, 8) else (3, 9))
        else if i < 31 then (4, 5) else if i < 32 then (4, 6) else (4, 7)
    else
      if i < 39 then
        if i < 36 then (if i < 34 then (4, 8) else if i < 35 then (4, 9) else (5, 6))
        else if i < 37 then (5, 7) else if i < 38 then (5, 8) else (5, 9)
      else
        if i < 42 then (if i < 40 then (6, 7) else if i < 41 then (6, 8) else (6, 9))
        else if i < 43 then (7, 8) else if i < 44 then (7, 9) else (8, 9)

private theorem cutAB_lt (i : Nat) : (cutAB i).1 < (cutAB i).2 := by
  by_cases h : i < 45
  · revert i h; decide
  · unfold cutAB
    have h1 : ¬i < 22 := by omega
    have h2 : ¬i < 33 := by omega
    have h3 : ¬i < 39 := by omega
    have h4 : ¬i < 42 := by omega
    have h5 : ¬i < 43 := by omega
    have h6 : ¬i < 44 := by omega
    simp [h1, h2, h3, h4, h5, h6]

private def getSig (i : Nat) : Int × Int × Int × Int :=
  if i < 10 then
    if i < 5 then
      if i < 2 then (if i < 1 then (-2, 1, 0, 0) else (-1, -1, 1, 0))
      else if i < 3 then (-1, 0, -1, 1) else if i < 4 then (-1, 0, 0, -2) else (-1, 1, 0, 2)
    else
      if i < 7 then (if i < 6 then (-1, 1, 1, -1) else (-1, 2, -1, 0))
      else if i < 8 then (0, -1, 1, 2) else if i < 9 then (0, -1, 2, -1) else (0, 0, -1, 3)
  else
    if i < 15 then
      if i < 12 then (if i < 11 then (0, 0, 0, 0) else (0, 0, 1, -3))
      else if i < 13 then (0, 1, -2, 1) else if i < 14 then (0, 1, -1, -2) else (1, -2, 1, 0)
    else
      if i < 18 then (if i < 16 then (1, -1, -1, 1) else if i < 17 then (1, -1, 0, -2) else (1, 0, 0, 2))
      else if i < 19 then (1, 0, 1, -1) else if i < 20 then (1, 1, -1, 0) else (2, -1, 0, 0)

private def sigIdx (H L : Nat) : Nat :=
  match H, L with
  | 1, 1 => 10
  | 2, 1 => 20 | 2, 2 => 10
  | 3, 1 => 19 | 3, 2 => 6  | 3, 3 => 10
  | 4, 1 => 18 | 4, 2 => 5  | 4, 3 => 8  | 4, 4 => 10
  | 5, 1 => 17 | 5, 2 => 4  | 5, 3 => 7  | 5, 4 => 9  | 5, 5 => 10
  | 6, 1 => 18 | 6, 2 => 5  | 6, 3 => 8  | 6, 4 => 10 | 6, 5 => 11 | 6, 6 => 10
  | 7, 1 => 19 | 7, 2 => 6  | 7, 3 => 10 | 7, 4 => 12 | 7, 5 => 13 | 7, 6 => 12 | 7, 7 => 10
  | 8, 1 => 20 | 8, 2 => 10 | 8, 3 => 14 | 8, 4 => 15 | 8, 5 => 16 | 8, 6 => 15 | 8, 7 => 14 | 8, 8 => 10
  | 9, 1 => 10 | 9, 2 => 0  | 9, 3 => 1  | 9, 4 => 2  | 9, 5 => 3  | 9, 6 => 2  | 9, 7 => 1  | 9, 8 => 0  | 9, 9 => 10
  | _, _ => 10

private theorem sigIdx_lt (H L : Nat) : sigIdx H L < 21 := by
  unfold sigIdx; split <;> decide

private theorem sigIdx_spec (H L : Nat) (h1 : 1 ≤ L) (h2 : L ≤ H) (h3 : H ≤ 9) :
    getSig (sigIdx H L) = (sig H L 0, sig H L 1, sig H L 2, sig H L 3) := by
  interval_cases H <;> interval_cases L <;> decide

private def minForcedH (si a0 a9 : Nat) : Nat :=
  let (s1, s2, s3, s4) := getSig si
  let p0 := a0 == 1
  let p1 := s1 < 0; let p2 := s2 < 0; let p3 := s3 < 0; let p4 := s4 < 0
  let p5 := s4 > 0; let p6 := s3 > 0; let p7 := s2 > 0; let p8 := s1 > 0
  let p9 := a9 == 1
  let lo :=
    if p0 then 0 else if p1 then 1 else if p2 then 2 else if p3 then 3 else if p4 then 4
    else if p5 then 5 else if p6 then 6 else if p7 then 7 else if p8 then 8 else 9
  let hi :=
    if p9 then 9 else if p8 then 8 else if p7 then 7 else if p6 then 6 else if p5 then 5
    else if p4 then 4 else if p3 then 3 else if p2 then 2 else if p1 then 1 else 0
  if lo < hi then hi - lo else 1

private theorem StateData.digit_bounds {n : ℕ} {h : Hist} (sd : StateData n h)
    (d : Fin 10) (hd : 0 < h d) :
    (sd.ps.head sd.hne).1 ≤ d.val ∧ d.val ≤ (sd.ps.head sd.hne).2 := by
  have h1 : ∀ p ∈ sd.ps, (sd.ps.head sd.hne).1 ≤ p.1 ∧ p.2 ≤ (sd.ps.head sd.hne).2 := by
    have haux : ∀ (l : List Pair) (hn : l ≠ []), (Lo l).Pairwise (· ≤ ·) → (Hi l).Pairwise (· ≥ ·) →
        ∀ p ∈ l, (l.head hn).1 ≤ p.1 ∧ p.2 ≤ (l.head hn).2 := by
      intro l hn hlo hhi
      obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hn
      simp only [Lo, Hi, List.map_cons, List.pairwise_cons, List.head_cons] at hlo hhi ⊢
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨hlo.1 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩), hhi.1 p.2 (List.mem_map.mpr ⟨p, hp', rfl⟩)⟩
    exact haux sd.ps sd.hne sd.hsp.2.1 sd.hsp.2.2.1
  rw [sd.h_eq d] at hd
  by_cases hA : 0 < ∑ b ∈ Finset.Ioo d.val 10, sd.ps.count (d.val, b)
  · obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hA)
    have hmem : (d.val, b) ∈ sd.ps := List.count_pos_iff.mp (Nat.pos_of_ne_zero hb)
    have hp := sd.hsp.1 _ hmem
    have hbnd := h1 _ hmem
    omega
  · by_cases hB : 0 < ∑ a ∈ Finset.range d.val, sd.ps.count (a, d.val)
    · obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hB)
      have hmem : (a, d.val) ∈ sd.ps := List.count_pos_iff.mp (Nat.pos_of_ne_zero ha)
      have hp := sd.hsp.1 _ hmem
      have hbnd := h1 _ hmem
      omega
    · have hz : 0 < if d.val = sd.c then sd.z else 0 := by omega
      split_ifs at hz with hdc
      · have hcz := (sd.hsp.2.2.2 hz).2 _ (List.head_mem sd.hne)
        omega
      · omega

private theorem minForcedH_le {n : ℕ} {h : Hist} (sd : StateData n h)
    {si a0 a9 : Nat}
    (ha0 : a0 = h 0) (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hsig : getSig si = ((h 8 : ℤ) - h 1, (h 7 : ℤ) - h 2, (h 6 : ℤ) - h 3, (h 5 : ℤ) - h 4)) :
    minForcedH si a0 a9 ≤ sd.H := by
  have hH_ge : 1 ≤ sd.H := sd.hH.1
  have hH_def : sd.H = (sd.ps.head sd.hne).2 - (sd.ps.head sd.hne).1 := sd.hH_eq
  have hdiff : ∀ d1 d2 : Fin 10, 0 < h d1 → 0 < h d2 → d1.val < d2.val → d2.val - d1.val ≤ sd.H := by
    intro d1 d2 h1 h2 hlt
    have b1 := sd.digit_bounds d1 h1
    have b2 := sd.digit_bounds d2 h2
    omega
  unfold minForcedH
  rw [hsig]
  dsimp only
  set p0 : Bool := (a0 == 1)
  set p1 : Prop := (h 8 : ℤ) - h 1 < 0
  set p2 : Prop := (h 7 : ℤ) - h 2 < 0
  set p3 : Prop := (h 6 : ℤ) - h 3 < 0
  set p4 : Prop := (h 5 : ℤ) - h 4 < 0
  set p5 : Prop := (h 5 : ℤ) - h 4 > 0
  set p6 : Prop := (h 6 : ℤ) - h 3 > 0
  set p7 : Prop := (h 7 : ℤ) - h 2 > 0
  set p8 : Prop := (h 8 : ℤ) - h 1 > 0
  set p9 : Bool := (a9 == 1)
  set lo :=
    if p0 then 0 else if p1 then 1 else if p2 then 2 else if p3 then 3 else if p4 then 4
    else if p5 then 5 else if p6 then 6 else if p7 then 7 else if p8 then 8 else 9
  set hi :=
    if p9 then 9 else if p8 then 8 else if p7 then 7 else if p6 then 6 else if p5 then 5
    else if p4 then 4 else if p3 then 3 else if p2 then 2 else if p1 then 1 else 0
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    have hlo_lt : lo < 10 := by
      dsimp only [lo]
      by_cases c0 : p0 = true; · simp [c0]
      by_cases c1 : p1; · simp [c0, c1]
      by_cases c2 : p2; · simp [c0, c1, c2]
      by_cases c3 : p3; · simp [c0, c1, c2, c3]
      by_cases c4 : p4; · simp [c0, c1, c2, c3, c4]
      by_cases c5 : p5; · simp [c0, c1, c2, c3, c4, c5]
      by_cases c6 : p6; · simp [c0, c1, c2, c3, c4, c5, c6]
      by_cases c7 : p7; · simp [c0, c1, c2, c3, c4, c5, c6, c7]
      by_cases c8 : p8; · simp [c0, c1, c2, c3, c4, c5, c6, c7, c8]
      simp [c0, c1, c2, c3, c4, c5, c6, c7, c8]
    have hhi_lt : hi < 10 := by
      dsimp only [hi]
      by_cases c9 : p9 = true; · simp [c9]
      by_cases c8 : p8; · simp [c9, c8]
      by_cases c7 : p7; · simp [c9, c8, c7]
      by_cases c6 : p6; · simp [c9, c8, c7, c6]
      by_cases c5 : p5; · simp [c9, c8, c7, c6, c5]
      by_cases c4 : p4; · simp [c9, c8, c7, c6, c5, c4]
      by_cases c3 : p3; · simp [c9, c8, c7, c6, c5, c4, c3]
      by_cases c2 : p2; · simp [c9, c8, c7, c6, c5, c4, c3, c2]
      by_cases c1 : p1; · simp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
      simp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
    have hlo_pos : 0 < h ⟨lo, hlo_lt⟩ := by
      have hp0 : p0 = true → 0 < h 0 := by intro hp; simp only [p0, beq_iff_eq] at hp; omega
      have hlo_ne9 : lo ≠ 9 := by omega
      by_cases c0 : p0 = true; · simp only [lo, c0, ↓reduceIte]; exact hp0 c0
      by_cases c1 : p1; · simp only [lo, c0, c1, ↓reduceIte]; exact (by dsimp [p1] at c1; omega : 0 < h 1)
      by_cases c2 : p2; · simp only [lo, c0, c1, c2, ↓reduceIte]; exact (by dsimp [p2] at c2; omega : 0 < h 2)
      by_cases c3 : p3; · simp only [lo, c0, c1, c2, c3, ↓reduceIte]; exact (by dsimp [p3] at c3; omega : 0 < h 3)
      by_cases c4 : p4; · simp only [lo, c0, c1, c2, c3, c4, ↓reduceIte]; exact (by dsimp [p4] at c4; omega : 0 < h 4)
      by_cases c5 : p5; · simp only [lo, c0, c1, c2, c3, c4, c5, ↓reduceIte]; exact (by dsimp [p5] at c5; omega : 0 < h 5)
      by_cases c6 : p6; · simp only [lo, c0, c1, c2, c3, c4, c5, c6, ↓reduceIte]; exact (by dsimp [p6] at c6; omega : 0 < h 6)
      by_cases c7 : p7; · simp only [lo, c0, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; exact (by dsimp [p7] at c7; omega : 0 < h 7)
      by_cases c8 : p8; · simp only [lo, c0, c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]; exact (by dsimp [p8] at c8; omega : 0 < h 8)
      exfalso; apply hlo_ne9; simp [lo, c0, c1, c2, c3, c4, c5, c6, c7, c8]
    have hhi_pos : 0 < h ⟨hi, hhi_lt⟩ := by
      have hp9 : p9 = true → 0 < h 9 := by
        intro hp; simp only [p9, beq_iff_eq] at hp; split_ifs at ha9 <;> omega
      have hhi_ne0 : hi ≠ 0 := by omega
      by_cases c9 : p9 = true; · simp only [hi, c9, ↓reduceIte]; exact hp9 c9
      by_cases c8 : p8; · simp only [hi, c9, c8, ↓reduceIte]; exact (by dsimp [p8] at c8; omega : 0 < h 8)
      by_cases c7 : p7; · simp only [hi, c9, c8, c7, ↓reduceIte]; exact (by dsimp [p7] at c7; omega : 0 < h 7)
      by_cases c6 : p6; · simp only [hi, c9, c8, c7, c6, ↓reduceIte]; exact (by dsimp [p6] at c6; omega : 0 < h 6)
      by_cases c5 : p5; · simp only [hi, c9, c8, c7, c6, c5, ↓reduceIte]; exact (by dsimp [p5] at c5; omega : 0 < h 5)
      by_cases c4 : p4; · simp only [hi, c9, c8, c7, c6, c5, c4, ↓reduceIte]; exact (by dsimp [p4] at c4; omega : 0 < h 4)
      by_cases c3 : p3; · simp only [hi, c9, c8, c7, c6, c5, c4, c3, ↓reduceIte]; exact (by dsimp [p3] at c3; omega : 0 < h 3)
      by_cases c2 : p2; · simp only [hi, c9, c8, c7, c6, c5, c4, c3, c2, ↓reduceIte]; exact (by dsimp [p2] at c2; omega : 0 < h 2)
      by_cases c1 : p1; · simp only [hi, c9, c8, c7, c6, c5, c4, c3, c2, c1, ↓reduceIte]; exact (by dsimp [p1] at c1; omega : 0 < h 1)
      exfalso; apply hhi_ne0; simp [hi, c9, c8, c7, c6, c5, c4, c3, c2, c1]
    exact hdiff ⟨lo, hlo_lt⟩ ⟨hi, hhi_lt⟩ hlo_pos hhi_pos hlt
  · simp only [hlt, ↓reduceIte]; exact hH_ge

-- === Section 8: Pure-Nat Verifier Engine & Farkas Soundness ===

private structure Vec10N where
  d0 : Nat := 10000
  d1 : Nat := 10000
  d2 : Nat := 10000
  d3 : Nat := 10000
  d4 : Nat := 10000
  d5 : Nat := 10000
  d6 : Nat := 10000
  d7 : Nat := 10000
  d8 : Nat := 10000
  d9 : Nat := 10000

private def Vec10N.get (v : Vec10N) (i : Nat) : Nat :=
  if i < 5 then
    if i < 2 then (if i == 0 then v.d0 else v.d1)
    else if i < 4 then (if i == 2 then v.d2 else v.d3)
    else v.d4
  else
    if i < 7 then (if i == 5 then v.d5 else v.d6)
    else if i < 9 then (if i == 7 then v.d7 else v.d8)
    else v.d9

private def updBiasOk (x : Nat) (isNeg : Bool) (mag : Nat) : Nat × Bool :=
  if isNeg then (x - mag, decide (mag ≤ x)) else (x + mag, true)

private theorem updBiasOk_spec (x : Nat) (isNeg : Bool) (mag : Nat)
    (h : (updBiasOk x isNeg mag).2 = true) :
    ((updBiasOk x isNeg mag).1 : ℤ) - 10000 =
      ((x : ℤ) - 10000) + (if isNeg then -(mag : ℤ) else (mag : ℤ)) := by
  cases isNeg
  · simp [updBiasOk]; omega
  · simp only [updBiasOk, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega

private def Vec10N.addSigned (v : Vec10N) (i : Nat) (isNeg : Bool) (mag : Nat) : Vec10N × Bool :=
  let (nv, ok) := updBiasOk (v.get i) isNeg mag
  let v' :=
    if i < 5 then
      if i < 2 then (if i == 0 then { v with d0 := nv } else { v with d1 := nv })
      else if i < 4 then (if i == 2 then { v with d2 := nv } else { v with d3 := nv })
      else { v with d4 := nv }
    else
      if i < 7 then (if i == 5 then { v with d5 := nv } else { v with d6 := nv })
      else if i < 9 then (if i == 7 then { v with d7 := nv } else { v with d8 := nv })
      else { v with d9 := nv }
  (v', ok)

private theorem Vec10N.get_addSigned (v : Vec10N) (i j : Nat) (isNeg : Bool) (mag : Nat)
    (hi : i < 10) (hj : j < 10) (hok : (v.addSigned i isNeg mag).2 = true) :
    (((v.addSigned i isNeg mag).1.get j : ℤ) - 10000) =
      ((v.get j : ℤ) - 10000) + if j = i then (if isNeg then -(mag : ℤ) else (mag : ℤ)) else 0 := by
  have hspec := updBiasOk_spec (v.get i) isNeg mag hok
  interval_cases i <;> interval_cases j <;>
    simp only [Vec10N.addSigned, Vec10N.get] at hspec ⊢ <;>
    simp_all

private structure WStream where
  w : Nat
  rem : Nat
  rest : List Nat

private def WStream.next (s : WStream) : Nat × WStream :=
  match s.rem with
  | 0 =>
    match s.rest with
    | [] => (0, s)
    | w' :: ws => (w' % 128, ⟨w' / 128, 7, ws⟩)
  | r + 1 => (s.w % 128, ⟨s.w / 128, r, s.rest⟩)

private def WStream.readSignedN (s : WStream) : Bool × Nat × WStream :=
  let (b, s1) := s.next
  if b == 127 then
    let (sg, s2) := s1.next
    let (hi, s3) := s2.next
    let (lo, s4) := s3.next
    (sg != 0, hi * 128 + lo, s4)
  else if b < 63 then (true, 63 - b, s1)
  else (false, b - 63, s1)

private def WStream.readNatN (s : WStream) : Nat × WStream :=
  let (b, s1) := s.next
  if b == 127 then
    let (hi, s2) := s1.next
    let (lo, s3) := s2.next
    (hi * 128 + lo, s3)
  else (b, s1)

private def pairAlive (a b : Nat) : List (Bool × Nat × Nat) → Bool
  | [] => true
  | (true, ca, cb) :: cs => if a ≤ ca && b < cb then false else pairAlive a b cs
  | (false, ca, cb) :: cs => if ca < a && cb ≤ b then false else pairAlive a b cs

private def zAlive (d : Nat) : List (Bool × Nat × Nat) → Bool
  | [] => true
  | (true, ca, _) :: cs => if d ≤ ca then false else zAlive d cs
  | (false, _, cb) :: cs => if cb ≤ d then false else zAlive d cs

private def CutSat (ps : List Pair) (z c : ℕ) : List (Bool × Nat × Nat) → Prop
  | [] => True
  | (true, ca, cb) :: cs =>
    (∀ a b, a < b → b < 10 → a ≤ ca → b < cb → ps.count (a, b) = 0) ∧
    (∀ d, d ≤ ca → (if d = c then z else 0) = 0) ∧
    CutSat ps z c cs
  | (false, ca, cb) :: cs =>
    (∀ a b, a < b → b < 10 → ca < a → cb ≤ b → ps.count (a, b) = 0) ∧
    (∀ d, cb ≤ d → (if d = c then z else 0) = 0) ∧
    CutSat ps z c cs

private theorem pairAlive_false_imp {ps : List Pair} {z c a b : ℕ} {cs : List (Bool × Nat × Nat)}
    (hcs : CutSat ps z c cs) (hab : a < b) (hb : b < 10) (hpa : pairAlive a b cs = false) :
    ps.count (a, b) = 0 := by
  induction cs with
  | nil => simp [pairAlive] at hpa
  | cons hd tl ih =>
    rcases hd with ⟨side, ca, cb⟩
    cases side
    · simp only [CutSat] at hcs
      simp only [pairAlive, Bool.and_eq_true, decide_eq_true_eq] at hpa
      split_ifs at hpa with hc
      · exact hcs.1 a b hab hb hc.1 hc.2
      · exact ih hcs.2.2 hpa
    · simp only [CutSat] at hcs
      simp only [pairAlive, Bool.and_eq_true, decide_eq_true_eq] at hpa
      split_ifs at hpa with hc
      · exact hcs.1 a b hab hb hc.1 hc.2
      · exact ih hcs.2.2 hpa

private theorem zAlive_false_imp {ps : List Pair} {z c d : ℕ} {cs : List (Bool × Nat × Nat)}
    (hcs : CutSat ps z c cs) (hza : zAlive d cs = false) :
    (if d = c then z else 0) = 0 := by
  induction cs with
  | nil => simp [zAlive] at hza
  | cons hd tl ih =>
    rcases hd with ⟨side, ca, cb⟩
    cases side
    · simp only [CutSat] at hcs
      simp only [zAlive] at hza
      split_ifs at hza with hc
      · exact hcs.2.1 d hc
      · exact ih hcs.2.2 hza
    · simp only [CutSat] at hcs
      simp only [zAlive] at hza
      split_ifs at hza with hc
      · exact hcs.2.1 d hc
      · exact ih hcs.2.2 hza

private def allRange (P : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, x => if P x then allRange P rem (x + 1) else false

private theorem allRange_sound (P : Nat → Bool) (rem start : Nat)
    (h : allRange P rem start = true) :
    ∀ x, start ≤ x → x < start + rem → P x = true := by
  induction rem generalizing start with
  | zero => intro x h1 h2; omega
  | succ rem ih =>
    simp only [allRange] at h
    split at h
    · intro x h1 h2
      by_cases hx : x = start
      · subst hx; assumption
      · exact ih (start + 1) h x (by omega) (by omega)
    · simp at h

private inductive NatTree where
  | leaf
  | node (v : Nat) (l r : NatTree)

private def NatTree.mem (x : Nat) : NatTree → Bool
  | .leaf => false
  | .node v l r => if x == v then true else if x < v then l.mem x else r.mem x

private def NatTree.eqInOrder : NatTree → List Nat → Option (List Nat)
  | .leaf, xs => some xs
  | .node v l r, xs =>
    match l.eqInOrder xs with
    | some (y :: ys) => if v == y then r.eqInOrder ys else none
    | _ => none

private theorem NatTree.eqInOrder_spec (t : NatTree) (xs ys : List Nat)
    (h : t.eqInOrder xs = some ys) :
    (∀ z ∈ ys, z ∈ xs) ∧ (∀ x, t.mem x = true → x ∈ xs) := by
  induction t generalizing xs ys with
  | leaf =>
    simp only [NatTree.eqInOrder, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hz => hz, fun _ hx => by simp [NatTree.mem] at hx⟩
  | node v l r ihl ihr =>
    simp only [NatTree.eqInOrder] at h
    cases hl : l.eqInOrder xs with
    | none => rw [hl] at h; simp at h
    | some mid =>
      rw [hl] at h
      cases mid with
      | nil => simp at h
      | cons y rest =>
        simp only [beq_iff_eq] at h
        by_cases hvy : v = y
        · simp only [hvy, ↓reduceIte] at h
          subst hvy
          obtain ⟨hmid_sub, hl_mem⟩ := ihl xs (v :: rest) hl
          obtain ⟨hys_sub, hr_mem⟩ := ihr rest ys h
          refine ⟨fun z hz => hmid_sub z (List.mem_cons_of_mem v (hys_sub z hz)), fun x hx => ?_⟩
          simp only [NatTree.mem, beq_iff_eq] at hx
          by_cases hxv : x = v
          · subst hxv; exact hmid_sub x (by simp)
          · simp only [hxv, ↓reduceIte] at hx
            by_cases hlt : x < v
            · simp only [hlt, ↓reduceIte] at hx; exact hl_mem x hx
            · simp only [hlt, ↓reduceIte] at hx; exact hmid_sub x (List.mem_cons_of_mem v (hr_mem x hx))
        · simp [hvy] at h

-- === Step 1 Checker & Soundness ===

private structure Dual1N where
  y0 : Nat := 10000
  y1 : Nat := 10000
  y2 : Nat := 10000
  y3 : Nat := 10000
  y4 : Nat := 10000
  y5 : Nat := 10000
  y6 : Nat := 10000
  y7 : Nat := 10000
  u0 : Nat := 0
  u1 : Nat := 0
  u2 : Nat := 0
  u3 : Nat := 0
  ok : Bool := true

private def readLeaf1N (s : WStream) : Dual1N × WStream :=
  let (keq, s0) := s.next
  let rec goEq : Nat → WStream → Dual1N → Dual1N × WStream
    | 0, s, D => (D, s)
    | k + 1, s, D =>
      let (r, s1) := s.next
      let (isNeg, mag, s2) := s1.readSignedN
      if r < 4 then
        if r < 2 then
          if r == 0 then let (nv, ok) := updBiasOk D.y0 isNeg mag; goEq k s2 { D with y0 := nv, ok := D.ok && ok }
          else let (nv, ok) := updBiasOk D.y1 isNeg mag; goEq k s2 { D with y1 := nv, ok := D.ok && ok }
        else
          if r == 2 then let (nv, ok) := updBiasOk D.y2 isNeg mag; goEq k s2 { D with y2 := nv, ok := D.ok && ok }
          else let (nv, ok) := updBiasOk D.y3 isNeg mag; goEq k s2 { D with y3 := nv, ok := D.ok && ok }
      else
        if r < 6 then
          if r == 4 then let (nv, ok) := updBiasOk D.y4 isNeg mag; goEq k s2 { D with y4 := nv, ok := D.ok && ok }
          else let (nv, ok) := updBiasOk D.y5 isNeg mag; goEq k s2 { D with y5 := nv, ok := D.ok && ok }
        else
          if r == 6 then let (nv, ok) := updBiasOk D.y6 isNeg mag; goEq k s2 { D with y6 := nv, ok := D.ok && ok }
          else let (nv, ok) := updBiasOk D.y7 isNeg mag; goEq k s2 { D with y7 := nv, ok := D.ok && ok }
  let (D1, s1) := goEq keq s0 {}
  let (kub, s2) := s1.next
  let rec goUb : Nat → WStream → Dual1N → Dual1N × WStream
    | 0, s, D => (D, s)
    | k + 1, s, D =>
      let (r, s1) := s.next
      let (v, s2) := s1.readNatN
      if r < 2 then
        if r == 0 then goUb k s2 { D with u0 := D.u0 + v }
        else goUb k s2 { D with u1 := D.u1 + v }
      else
        if r == 2 then goUb k s2 { D with u2 := D.u2 + v }
        else goUb k s2 { D with u3 := D.u3 + v }
  goUb kub s2 D1

private def checkLeaf1N (si a0 a9 H L a9n : Nat) (cs : List (Bool × Nat × Nat)) (D : Dual1N) : Bool :=
  if !D.ok || D.y1 > 20000 || D.y2 > 20000 || D.y3 > 20000 || D.y4 > 20000 then false
  else
    let (s1, s2, s3, s4) := getSig si
    let m : Int := if a0 == 1 && a9 == 1 then 1 else 0
    let c9 : Int := m + (if H == 1 then 1 else 0) - (if L == 9 then 1 else 0)
    let y0 : Int := Int.ofNat D.y0 - 10000
    let y1 : Int := Int.ofNat D.y1 - 10000
    let y2 : Int := Int.ofNat D.y2 - 10000
    let y3 : Int := Int.ofNat D.y3 - 10000
    let y4 : Int := Int.ofNat D.y4 - 10000
    let y5 : Int := Int.ofNat D.y5 - 10000
    let y7 : Int := Int.ofNat D.y7 - 10000
    let rhs : Int :=
      y0 * Int.ofNat a0 + y1 * s1 + y2 * s2 + y3 * s3 + y4 * s4 + y5 * m +
      (if a9n == 0 then y7 * (-c9) else 0) -
      Int.ofNat D.u0 - (if L ≥ 1 then Int.ofNat D.u1 else 0) -
      (if a9 == 1 then Int.ofNat D.u2 else 0) +
      (if a9n == 1 && c9 ≤ 0 then Int.ofNat D.u3 * (c9 - 1) else 0)
    if rhs ≥ 0 then false
    else
      let w9 := if a9 == 0 then D.y6 else 10000 - D.u2
      if a9 == 1 && D.u2 > 10000 then false
      else
        let w : Vec10N := ⟨D.y0, 20000 - D.y1, 20000 - D.y2, 20000 - D.y3, 20000 - D.y4,
                           D.y4, D.y3, D.y2, D.y1, w9⟩
        let aLo := if a0 == 0 then 1 else 0
        let bHi := if a9 == 0 then 8 else 9
        let Lmin := if L == 0 then 1 else L
        let okG := allRange (fun g =>
          let subU := (if g == H then D.u0 else 0) + (if L ≥ 1 && g == L then D.u1 else 0)
          if aLo + g ≤ bHi then
            allRange (fun a =>
              let b := a + g
              if !pairAlive a b cs then true
              else
                let lhs := 20000 + subU + (if a == 0 && b == 9 then 10000 else 0)
                let rhsC := w.get a + w.get b + (if a == 0 && b == 9 then D.y5 else 0)
                decide (lhs ≤ rhsC)) (bHi - g - aLo + 1) aLo
          else true) (H - Lmin + 1) Lmin
        if !okG then false
        else if a9n == 0 && c9 == 0 then true
        else
          let zSub := if a9n == 1 && c9 ≤ 0 then D.u3 else 0
          let zAdd := if a9n == 0 then D.y7 else 10000
          allRange (fun d =>
            if !zAlive d cs then true
            else decide (20000 + zSub ≤ w.get d + zAdd)) (bHi - aLo + 1) aLo

private def evalTree1N (si a0 a9 H L a9n : Nat) : Nat → List (Bool × Nat × Nat) → WStream → Option WStream
  | 0, _, _ => none
  | fuel + 1, cs, s =>
    let (tag, s1) := s.next
    if tag == 0 then
      let (D, s2) := readLeaf1N s1
      if checkLeaf1N si a0 a9 H L a9n cs D then some s2 else none
    else
      let (ca, cb) := cutAB (tag - 1)
      match evalTree1N si a0 a9 H L a9n fuel ((true, ca, cb) :: cs) s1 with
      | some s2 => evalTree1N si a0 a9 H L a9n fuel ((false, ca, cb) :: cs) s2
      | none => none

private def s1Key (si a0 a9 H L a9n : Nat) : Nat :=
  ((((si * 2 + a0) * 2 + a9) * 10 + H) * 10 + L) * 3 + a9n

private def s1HeaderKey (ws : List Nat) : Nat :=
  let s : WStream := ⟨0, 0, ws⟩
  let (si, s) := s.next; let (a0, s) := s.next; let (a9, s) := s.next
  let (H, s) := s.next; let (L, s) := s.next; let (a9n, _) := s.next
  s1Key si a0 a9 H L a9n

private def checkS1OneN (ws : List Nat) : Bool :=
  let s : WStream := ⟨0, 0, ws⟩
  let (si, s) := s.next; let (a0, s) := s.next; let (a9, s) := s.next
  let (H, s) := s.next; let (L, s) := s.next; let (a9n, s) := s.next
  if si < 21 && a0 < 2 && a9 < 2 && H < 10 && L < 10 && a9n < 3 then
    match evalTree1N si a0 a9 H L a9n 100 [] s with
    | some s' => s'.w == 0 && s'.rest.isEmpty
    | none => false
  else false

private theorem s1Key_inj {si a0 a9 H L a9n si' a0' a9' H' L' a9n' : Nat}
    (h : s1Key si a0 a9 H L a9n = s1Key si' a0' a9' H' L' a9n')
    (ha0 : a0 < 2) (ha9 : a9 < 2) (hH : H < 10) (hL : L < 10) (ha9n : a9n < 3)
    (ha0' : a0' < 2) (ha9' : a9' < 2) (hH' : H' < 10) (hL' : L' < 10) (ha9n' : a9n' < 3) :
    si = si' ∧ a0 = a0' ∧ a9 = a9' ∧ H = H' ∧ L = L' ∧ a9n = a9n' := by
  unfold s1Key at h; omega

private theorem sum_count_map_eq (ps : List Pair) (hl : Legal ps) (f : Pair → ℕ)
    (hf : ∀ p, p.1 < p.2 → p.2 < 10 → f p < 10) (W : ℕ → ℤ) :
    (∑ d ∈ Finset.range 10, ((ps.map f).count d : ℤ) * W d) =
      ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (ps.count (a, b) : ℤ) * W (f (a, b)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    have hL : (∑ d ∈ Finset.range 10, ((if f p == d then 1 else 0 : ℕ) : ℤ) * W d) = W (f p) := by
      rw [Finset.sum_eq_single (f p)]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_range.mpr (hf p hp.1 hp.2)) hm
    have hR : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        ((if p == (a, b) then 1 else 0 : ℕ) : ℤ) * W (f (a, b))) = W (f p) := by
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · simp
        · intro b _ hne; simp [Prod.ext_iff, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_Ioo.mpr ⟨hp.1, hp.2⟩) hm
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Prod.ext_iff, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    simp only [List.map_cons, List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih', hL, hR]

private theorem sum_z_weighted (z c : ℕ) (hc : c < 10) (W : ℕ → ℤ) :
    (∑ d ∈ Finset.range 10, ((if d = c then z else 0 : ℕ) : ℤ) * W d) = (z : ℤ) * W c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_range.mpr hc) hm

private theorem StateData.sum_in_weighted {n : ℕ} {h : Hist} (sd : StateData n h) (W : ℕ → ℤ) :
    (∑ d : Fin 10, (h d : ℤ) * W d.val) =
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (W a + W b)) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * W d) := by
  have hfst := sum_count_map_eq sd.ps sd.hsp.1 Prod.fst (fun p h1 h2 => by omega) W
  have hsnd := sum_count_map_eq sd.ps sd.hsp.1 Prod.snd (fun p _ h2 => h2) W
  have hrew : (∑ d : Fin 10, (h d : ℤ) * W d.val) =
      (∑ d ∈ Finset.range 10, ((sd.ps.map Prod.fst).count d : ℤ) * W d) +
      (∑ d ∈ Finset.range 10, ((sd.ps.map Prod.snd).count d : ℤ) * W d) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * W d) := by
    let F : ℕ → ℤ := fun d => if hd : d < 10 then (h ⟨d, hd⟩ : ℤ) * W d else 0
    have hF : (∑ d : Fin 10, (h d : ℤ) * W d.val) = ∑ i : Fin 10, F i.val :=
      Finset.sum_congr rfl fun i _ => by simp [F, i.isLt]
    rw [hF, Fin.sum_univ_eq_sum_range F, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdlt : d < 10 := Finset.mem_range.mp hd
    simp only [F, hdlt, ↓reduceDIte, sd.h_eq ⟨d, hdlt⟩,
      ← list_count_map_fst sd.ps sd.hsp.1 d, ← list_count_map_snd sd.ps sd.hsp.1 d,
      Nat.cast_add]
    ring
  rw [hrew, hfst, hsnd, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

private theorem StateData.sum_out_weighted {n : ℕ} {h : Hist} (sd : StateData n h) (W : ℕ → ℤ) :
    (∑ d : Fin 10, ((step h d : ℤ) - cor sd.H sd.L d.val) * W d.val) =
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (W (b - a) + W (9 - (b - a)))) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * W 9) := by
  have hg1 := sum_count_map_eq sd.ps sd.hsp.1 gap (fun p h1 h2 => by dsimp [gap]; omega) W
  have hg2 := sum_count_map_eq sd.ps sd.hsp.1 (fun p => 9 - gap p)
    (fun p h1 h2 => by dsimp [gap]; omega) W
  have hrew : (∑ d : Fin 10, ((step h d : ℤ) - cor sd.H sd.L d.val) * W d.val) =
      (∑ d ∈ Finset.range 10, ((sd.ps.map gap).count d : ℤ) * W d) +
      (∑ d ∈ Finset.range 10, ((sd.ps.map (fun p => 9 - gap p)).count d : ℤ) * W d) +
      (sd.z : ℤ) * W 9 := by
    have hz9 : (∑ d ∈ Finset.range 10, (if d = 9 then (sd.z : ℤ) else 0) * W d) = (sd.z : ℤ) * W 9 := by
      rw [Finset.sum_eq_single 9]
      · simp
      · intro d _ hne; simp [hne]
      · intro hm; exact absurd (by decide : 9 ∈ Finset.range 10) hm
    let F : ℕ → ℤ := fun d => if hd : d < 10 then ((step h ⟨d, hd⟩ : ℤ) - cor sd.H sd.L d) * W d else 0
    have hF : (∑ d : Fin 10, ((step h d : ℤ) - cor sd.H sd.L d.val) * W d.val) = ∑ i : Fin 10, F i.val :=
      Finset.sum_congr rfl fun i _ => by simp [F, i.isLt]
    rw [← hz9, hF, Fin.sum_univ_eq_sum_range F, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdlt : d < 10 := Finset.mem_range.mp hd
    simp only [F, hdlt, ↓reduceDIte, sd.step_eq ⟨d, hdlt⟩,
      ← list_count_map_gap sd.ps sd.hsp.1 d, ← list_count_map_nine_sub_gap sd.ps sd.hsp.1 d]
    ring
  rw [hrew, hg1, hg2, ← sum_z_weighted sd.z sd.c sd.hc (fun _ => W 9), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by dsimp [gap]; ring

private theorem StateData.sum_gap_ge_one {n : ℕ} {h : Hist} (sd : StateData n h)
    {g : ℕ} (hg : g = sd.H ∨ g = sd.L) :
    (1 : ℤ) ≤ ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if b - a = g then 1 else 0) := by
  have h1 := sum_count_map_eq sd.ps sd.hsp.1 gap (fun p h1 h2 => by dsimp [gap]; omega)
    (fun d => if d = g then 1 else 0)
  have hglt : g < 10 := by have := sd.hH; have := sd.hL; omega
  have h2 : (∑ d ∈ Finset.range 10, ((sd.ps.map gap).count d : ℤ) * (if d = g then 1 else 0)) =
      ((sd.ps.map gap).count g : ℤ) := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro d _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_range.mpr hglt) hm
  have hpos : 0 < (sd.ps.map gap).count g := by
    apply List.count_pos_iff.mpr
    rcases hg with rfl | rfl
    · exact List.mem_map.mpr ⟨sd.ps.head sd.hne, List.head_mem sd.hne, sd.hH_eq.symm⟩
    · exact List.mem_map.mpr ⟨sd.ps.getLast sd.hne, List.getLast_mem sd.hne, sd.hL_eq.symm⟩
  have heq : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if b - a = g then 1 else 0)) =
      ((sd.ps.map gap).count g : ℤ) := by
    rw [← h2, h1]; rfl
  omega

private theorem StateData.sum_09_eq {n : ℕ} {h : Hist} (sd : StateData n h) :
    (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if a = 0 ∧ b = 9 then 1 else 0)) =
      (sd.ps.count (0, 9) : ℤ) := by
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 9]
    · simp
    · intro b _ hne; simp [hne]
    · intro hm; exact absurd (by decide : 9 ∈ Finset.Ioo 0 10) hm
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => ?_; simp [hne]
  · intro hm; exact absurd (by decide : 0 ∈ Finset.range 10) hm

private theorem StateData.pair_count_zero_of_digit_zero {n : ℕ} {h : Hist} (sd : StateData n h)
    {a b : ℕ} (hab : a < b) (hb : b < 10) :
    (h 0 = 0 → a = 0 → sd.ps.count (a, b) = 0) ∧
    (h 9 = 0 → b = 9 → sd.ps.count (a, b) = 0) := by
  constructor
  · intro h0 ha; subst ha
    have he := sd.h_eq 0
    have hv0 : (0 : Fin 10).val = 0 := rfl; rw [hv0] at he
    have hmem : b ∈ Finset.Ioo 0 10 := Finset.mem_Ioo.mpr ⟨hab, hb⟩
    have := Finset.single_le_sum (f := fun b' => sd.ps.count (0, b')) (fun _ _ => Nat.zero_le _) hmem
    omega
  · intro h9 hb9; subst hb9
    have he := sd.h_eq 9
    have hv9 : (9 : Fin 10).val = 9 := rfl; rw [hv9] at he
    have hmem : a ∈ Finset.range 9 := Finset.mem_range.mpr hab
    have := Finset.single_le_sum (f := fun a' => sd.ps.count (a', 9)) (fun _ _ => Nat.zero_le _) hmem
    omega

private theorem StateData.z_zero_of_digit_zero {n : ℕ} {h : Hist} (sd : StateData n h) :
    (h 0 = 0 → (if (0 : ℕ) = sd.c then sd.z else 0) = 0) ∧
    (h 9 = 0 → (if (9 : ℕ) = sd.c then sd.z else 0) = 0) := by
  constructor
  · intro h0; have := sd.h_eq 0; have hv0 : (0 : Fin 10).val = 0 := rfl; rw [hv0] at this; omega
  · intro h9; have := sd.h_eq 9; have hv9 : (9 : Fin 10).val = 9 := rfl; rw [hv9] at this; omega

private theorem if_false_eq_true {c : Prop} [Decidable c] {b : Bool} :
    ((if c then false else b) = true) ↔ ¬c ∧ b = true := by
  by_cases hc : c <;> simp [hc]

private theorem if_true_eq_true {c : Prop} [Decidable c] {b : Bool} :
    ((if c then true else b) = true) ↔ c ∨ b = true := by
  by_cases hc : c <;> simp [hc]

private theorem not_eq_false_iff (b : Bool) : (¬b = false) ↔ b = true := by
  cases b <;> simp

private theorem checkLeaf1N_sound {n : ℕ} {h : Hist} (sd : StateData n h)
    {si a0 a9 L_arg a9n_arg : Nat} {cs : List (Bool × Nat × Nat)} {D : Dual1N}
    (_ha0_le : h 0 ≤ 1) (ha0 : a0 = h 0) (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hm_eq : sd.ps.count (0, 9) = if a0 = 1 ∧ a9 = 1 then 1 else 0)
    (hsig : getSig si = ((h 8 : ℤ) - h 1, (h 7 : ℤ) - h 2, (h 6 : ℤ) - h 3, (h 5 : ℤ) - h 4))
    (hL_arg : L_arg = 0 ∨ L_arg = sd.L)
    (ha9n_arg : a9n_arg = 2 ∨ (L_arg = sd.L ∧ a9n_arg = if 0 < step h 9 then 1 else 0))
    (hcs : CutSat sd.ps sd.z sd.c cs)
    (hchk : checkLeaf1N si a0 a9 sd.H L_arg a9n_arg cs D = true) : False := by
  simp only [checkLeaf1N, hsig] at hchk
  set mI : ℤ := if a0 = 1 ∧ a9 = 1 then 1 else 0
  set c9 : ℤ := mI + (if sd.H = 1 then 1 else 0) - (if L_arg = 9 then 1 else 0)
  set y0 : ℤ := (D.y0 : ℤ) - 10000
  set y1 : ℤ := (D.y1 : ℤ) - 10000
  set y2 : ℤ := (D.y2 : ℤ) - 10000
  set y3 : ℤ := (D.y3 : ℤ) - 10000
  set y4 : ℤ := (D.y4 : ℤ) - 10000
  set y5 : ℤ := (D.y5 : ℤ) - 10000
  set y7 : ℤ := (D.y7 : ℤ) - 10000
  set rhs : ℤ :=
    y0 * (a0 : ℤ) + y1 * ((h 8 : ℤ) - h 1) + y2 * ((h 7 : ℤ) - h 2) +
    y3 * ((h 6 : ℤ) - h 3) + y4 * ((h 5 : ℤ) - h 4) + y5 * mI +
    (if a9n_arg = 0 then y7 * (-c9) else 0) -
    (D.u0 : ℤ) - (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) -
    (if a9 = 1 then (D.u2 : ℤ) else 0) +
    (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) * (c9 - 1) else 0)
  set w9 : ℕ := if a9 = 0 then D.y6 else 10000 - D.u2
  set w : Vec10N := ⟨D.y0, 20000 - D.y1, 20000 - D.y2, 20000 - D.y3, 20000 - D.y4,
                     D.y4, D.y3, D.y2, D.y1, w9⟩
  set aLo : ℕ := if a0 = 0 then 1 else 0
  set bHi : ℕ := if a9 = 0 then 8 else 9
  set Lmin : ℕ := if L_arg = 0 then 1 else L_arg
  simp only [Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, if_false_eq_true, if_true_eq_true, not_eq_false_iff,
    not_or, not_and, not_lt, not_le, and_assoc, ge_iff_le, Int.ofNat_eq_natCast] at hchk
  obtain ⟨_, hy1, hy2, hy3, hy4, hrhs_neg, hu2_le, hokG, hokZ⟩ := hchk
  let W : ℕ → ℤ := fun d => (w.get d : ℤ) - 10000
  have hW_vals : W 0 = y0 ∧ W 1 = -y1 ∧ W 2 = -y2 ∧ W 3 = -y3 ∧ W 4 = -y4 ∧
      W 5 = y4 ∧ W 6 = y3 ∧ W 7 = y2 ∧ W 8 = y1 ∧
      (a9 = 1 → W 9 = -(D.u2 : ℤ)) := by
    refine ⟨by simp [W, w, Vec10N.get, y0], by simp [W, w, Vec10N.get, y1]; omega,
            by simp [W, w, Vec10N.get, y2]; omega, by simp [W, w, Vec10N.get, y3]; omega,
            by simp [W, w, Vec10N.get, y4]; omega, by simp [W, w, Vec10N.get, y4],
            by simp [W, w, Vec10N.get, y3], by simp [W, w, Vec10N.get, y2],
            by simp [W, w, Vec10N.get, y1], fun h9 => ?_⟩
    have := hu2_le h9; simp [W, w, Vec10N.get, w9, h9]; omega
  -- Define primal-dual weighted sum S
  let cP (a b : ℕ) : ℤ :=
    W a + W b + (if a = 0 ∧ b = 9 then y5 else 0) -
    (if b - a = sd.H then (D.u0 : ℤ) else 0) -
    (if L_arg ≥ 1 ∧ b - a = L_arg then (D.u1 : ℤ) else 0)
  let cZ (d : ℕ) : ℤ :=
    W d + (if a9n_arg = 0 then y7 else 0) -
    (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0)
  let S : ℤ :=
    (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * cP a b) +
    (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * cZ d)
  -- 1. Lower bound: 0 ≤ S
  have hS_nonneg : 0 ≤ S := by
    apply add_nonneg
    · refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
      have ha10 : a < 10 := Finset.mem_range.mp ha
      have hab : a < b ∧ b < 10 := Finset.mem_Ioo.mp hb
      by_cases hcnt : sd.ps.count (a, b) = 0
      · simp [hcnt]
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hmem : (a, b) ∈ sd.ps := List.count_pos_iff.mp (Nat.pos_of_ne_zero hcnt)
        have hgb := sd.hgap (a, b) hmem
        have hpa : pairAlive a b cs = true := by
          cases h' : pairAlive a b cs
          · exact absurd (pairAlive_false_imp hcs hab.1 hab.2 h') hcnt
          · rfl
        have ha_ge : aLo ≤ a := by
          dsimp [aLo]; split_ifs with h0
          · by_contra hlt
            have ha0' : a = 0 := by omega
            exact hcnt ((sd.pair_count_zero_of_digit_zero hab.1 hab.2).1 (by omega) ha0')
          · omega
        have hb_le : b ≤ bHi := by
          dsimp [bHi]; split_ifs with h9
          · by_contra hlt
            have hb9' : b = 9 := by omega
            have hh9 : h 9 = 0 := by split_ifs at ha9 <;> omega
            exact hcnt ((sd.pair_count_zero_of_digit_zero hab.1 hab.2).2 hh9 hb9')
          · omega
        have hg_lo : Lmin ≤ b - a := by
          dsimp [Lmin]; rcases hL_arg with rfl | rfl
          · have := sd.hL; dsimp [gap] at hgb; simp; omega
          · have := sd.hL; dsimp [gap] at hgb; split_ifs <;> omega
        have hg_hi : b - a ≤ sd.H := by dsimp [gap] at hgb; omega
        have hG := allRange_sound _ (sd.H - Lmin + 1) Lmin hokG (b - a) hg_lo (by omega)
        have hab_le : (if a0 = 0 then 1 else 0) + (b - a) ≤ (if a9 = 0 then 8 else 9) := by
          dsimp only [aLo, bHi] at ha_ge hb_le; omega
        simp only [hab_le, ↓reduceIte] at hG
        have hA := allRange_sound _ (bHi - (b - a) - aLo + 1) aLo hG a ha_ge (by omega)
        have hab_eq : a + (b - a) = b := by omega
        simp only [hab_eq, hpa, Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hA
        have he1 : (((if b - a = sd.H then D.u0 else 0) : ℕ) : ℤ) = if b - a = sd.H then (D.u0 : ℤ) else 0 := by
          by_cases h' : b - a = sd.H <;> simp [h']
        have he2 : (((if 1 ≤ L_arg ∧ b - a = L_arg then D.u1 else 0) : ℕ) : ℤ) =
            if L_arg ≥ 1 ∧ b - a = L_arg then (D.u1 : ℤ) else 0 := by
          by_cases h1 : L_arg ≥ 1 <;> by_cases h2 : b - a = L_arg <;> simp [h1, h2]
        have he3 : (((if a = 0 ∧ b = 9 then D.y5 else 0) : ℕ) : ℤ) -
            (((if a = 0 ∧ b = 9 then 10000 else 0) : ℕ) : ℤ) =
            if a = 0 ∧ b = 9 then y5 else 0 := by
          by_cases h1 : a = 0 <;> by_cases h2 : b = 9 <;> simp [h1, h2, y5]
        dsimp only [cP, W, w, w9]
        omega
    · refine Finset.sum_nonneg fun d hd => ?_
      have hd10 : d < 10 := Finset.mem_range.mp hd
      by_cases hz0 : (if d = sd.c then sd.z else 0) = 0
      · simp [hz0]
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hza : zAlive d cs = true := by
          cases h' : zAlive d cs
          · exact absurd (zAlive_false_imp hcs h') hz0
          · rfl
        have hd_ge : aLo ≤ d := by
          by_cases h0 : a0 = 0
          · simp only [aLo, h0, ↓reduceIte]
            by_contra hlt; have hd0 : d = 0 := by omega
            rw [hd0] at hz0; exact hz0 (sd.z_zero_of_digit_zero.1 (by omega))
          · simp only [aLo, h0, ↓reduceIte]; omega
        have hd_le : d ≤ bHi := by
          by_cases h9 : a9 = 0
          · simp only [bHi, h9, ↓reduceIte]
            by_contra hlt; have hd9 : d = 9 := by omega
            have hh9 : h 9 = 0 := by split_ifs at ha9 <;> omega
            rw [hd9] at hz0; exact hz0 (sd.z_zero_of_digit_zero.2 hh9)
          · simp only [bHi, h9, ↓reduceIte]; omega
        rcases hokZ with ⟨ha0', hc90⟩ | hokZ'
        · exfalso
          rcases ha9n_arg with h2 | ⟨hLeq, ha9n_eq⟩
          · omega
          · have hs9 := sd.step_nine_eq
            have hstep0 : step h 9 = 0 := by split_ifs at ha9n_eq <;> omega
            have hm_cast : (sd.ps.count (0, 9) : ℤ) = mI := by
              rw [hm_eq]; by_cases h1 : a0 = 1 ∧ a9 = 1 <;> simp [mI, h1]
            have hc9_eq : c9 = (sd.ps.count (0, 9) : ℤ) + (if sd.H = 1 then 1 else 0) - (if sd.L = 9 then 1 else 0) := by
              dsimp [c9]; rw [hm_cast, hLeq]
            have hz_zero : sd.z = 0 := by omega
            simp [hz_zero] at hz0
        · have hZ := allRange_sound _ (bHi - aLo + 1) aLo hokZ' d hd_ge (by omega)
          simp only [hza, Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hZ
          have he1 : (((if a9n_arg = 0 then D.y7 else 10000) : ℕ) : ℤ) - 10000 =
              if a9n_arg = 0 then y7 else 0 := by
            by_cases h1 : a9n_arg = 0 <;> simp [h1, y7]
          have he2 : (((if a9n_arg = 1 ∧ c9 ≤ 0 then D.u3 else 0) : ℕ) : ℤ) =
              if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0 := by
            by_cases h1 : a9n_arg = 1 <;> by_cases h2 : c9 ≤ 0 <;> simp [h1, h2]
          dsimp only [cZ, W, w, w9, c9, mI] at he2 hZ ⊢
          omega
  -- 2. Upper bound: S ≤ rhs
  have hS_le : S ≤ rhs := by
    have hin := sd.sum_in_weighted W
    have h09 := sd.sum_09_eq
    have hH1 := sd.sum_gap_ge_one (Or.inl rfl)
    have hL1 := sd.sum_gap_ge_one (Or.inr rfl)
    have hz_sum : (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ)) = (sd.z : ℤ) := by
      simpa using sum_z_weighted sd.z sd.c sd.hc (fun _ => 1)
    -- Split S into its linear components
    have hS_expand : S =
        (∑ d : Fin 10, (h d : ℤ) * W d.val) +
        y5 * (sd.ps.count (0, 9) : ℤ) -
        (D.u0 : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          (sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0)) -
        (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          (sd.ps.count (a, b) : ℤ) * (if b - a = L_arg then 1 else 0)) +
        (if a9n_arg = 0 then y7 else 0) * (sd.z : ℤ) -
        (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0) * (sd.z : ℤ) := by
      rw [hin, ← h09, ← hz_sum]
      dsimp only [S, cP, cZ]
      simp only [Finset.mul_sum]
      have hP : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) *
          (W a + W b + (if a = 0 ∧ b = 9 then y5 else 0) -
           (if b - a = sd.H then (D.u0 : ℤ) else 0) -
           (if L_arg ≥ 1 ∧ b - a = L_arg then (D.u1 : ℤ) else 0))) =
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (W a + W b)) +
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          y5 * ((sd.ps.count (a, b) : ℤ) * (if a = 0 ∧ b = 9 then 1 else 0))) -
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          (D.u0 : ℤ) * ((sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0))) -
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) *
            ((sd.ps.count (a, b) : ℤ) * (if b - a = L_arg then 1 else 0))) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have e09 : (if a = 0 ∧ b = 9 then y5 else 0) = y5 * (if a = 0 ∧ b = 9 then 1 else 0) := by
          by_cases h' : a = 0 ∧ b = 9 <;> simp [h']
        have eH : (if b - a = sd.H then (D.u0 : ℤ) else 0) = (D.u0 : ℤ) * (if b - a = sd.H then 1 else 0) := by
          by_cases h' : b - a = sd.H <;> simp [h']
        have eL : (if L_arg ≥ 1 ∧ b - a = L_arg then (D.u1 : ℤ) else 0) =
            (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) * (if b - a = L_arg then 1 else 0) := by
          by_cases h1 : L_arg ≥ 1 <;> by_cases h2 : b - a = L_arg <;> simp [h1, h2]
        rw [e09, eH, eL]; ring
      have hZ : (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
          (W d + (if a9n_arg = 0 then y7 else 0) -
           (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0))) =
        (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * W d) +
        (∑ d ∈ Finset.range 10, (if a9n_arg = 0 then y7 else 0) * ((if d = sd.c then sd.z else 0 : ℕ) : ℤ)) -
        (∑ d ∈ Finset.range 10, (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0) *
          ((if d = sd.c then sd.z else 0 : ℕ) : ℤ)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hP, hZ]; ring
    rw [hS_expand]
    have hdig : (∑ d : Fin 10, (h d : ℤ) * W d.val) ≤
        y0 * (a0 : ℤ) + y1 * ((h 8 : ℤ) - h 1) + y2 * ((h 7 : ℤ) - h 2) +
        y3 * ((h 6 : ℤ) - h 3) + y4 * ((h 5 : ℤ) - h 4) - (if a9 = 1 then (D.u2 : ℤ) else 0) := by
      have hexp : (∑ d : Fin 10, (h d : ℤ) * W d.val) =
          (h 0 : ℤ) * W 0 + (h 1 : ℤ) * W 1 + (h 2 : ℤ) * W 2 + (h 3 : ℤ) * W 3 +
          (h 4 : ℤ) * W 4 + (h 5 : ℤ) * W 5 + (h 6 : ℤ) * W 6 + (h 7 : ℤ) * W 7 +
          (h 8 : ℤ) * W 8 + (h 9 : ℤ) * W 9 := by
        simp [Fin.sum_univ_succ]; ring
      rw [hexp, hW_vals.1, hW_vals.2.1, hW_vals.2.2.1, hW_vals.2.2.2.1, hW_vals.2.2.2.2.1,
          hW_vals.2.2.2.2.2.1, hW_vals.2.2.2.2.2.2.1, hW_vals.2.2.2.2.2.2.2.1,
          hW_vals.2.2.2.2.2.2.2.2.1, ← ha0]
      by_cases h9 : 0 < h 9
      · have ha9_1 : a9 = 1 := by simp [ha9, h9]
        rw [hW_vals.2.2.2.2.2.2.2.2.2 ha9_1]
        have hge : (1 : ℤ) ≤ h 9 := by omega
        have hmul : (D.u2 : ℤ) * 1 ≤ (D.u2 : ℤ) * (h 9 : ℤ) :=
          mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
        simp only [ha9_1, ↓reduceIte]; linarith
      · have hh9 : h 9 = 0 := by omega
        have ha9_0 : a9 = 0 := by simp [ha9, h9]
        simp only [hh9, Nat.cast_zero, zero_mul, ha9_0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        linarith
    have hm_cast : (sd.ps.count (0, 9) : ℤ) = mI := by
      rw [hm_eq]; by_cases h1 : a0 = 1 ∧ a9 = 1 <;> simp [mI, h1]
    have hu0_bnd : (D.u0 : ℤ) ≤ (D.u0 : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg (α := ℤ) D.u0)
    have hu1_bnd : (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) ≤
        (if L_arg ≥ 1 then (D.u1 : ℤ) else 0) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          (sd.ps.count (a, b) : ℤ) * (if b - a = L_arg then 1 else 0)) := by
      rcases hL_arg with rfl | rfl
      · simp
      · have hLge : sd.L ≥ 1 := sd.hL.1
        simp only [hLge, ↓reduceIte]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg (α := ℤ) D.u1)
    have hz_bnd1 : (if a9n_arg = 0 then y7 else 0) * (sd.z : ℤ) =
        (if a9n_arg = 0 then y7 * (-c9) else 0) := by
      by_cases ha0' : a9n_arg = 0
      · rcases ha9n_arg with h2 | ⟨hLeq, ha9n_eq⟩
        · omega
        · have hs9 := sd.step_nine_eq
          have hstep0 : step h 9 = 0 := by split_ifs at ha9n_eq <;> omega
          have hc9_eq : c9 = (sd.ps.count (0, 9) : ℤ) + (if sd.H = 1 then 1 else 0) - (if sd.L = 9 then 1 else 0) := by
            dsimp [c9]; rw [hm_cast, hLeq]
          have hz_eq : (sd.z : ℤ) = -c9 := by omega
          simp [ha0', hz_eq]
      · simp [ha0']
    have hz_bnd2 : -(if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) else 0) * (sd.z : ℤ) ≤
        (if a9n_arg = 1 ∧ c9 ≤ 0 then (D.u3 : ℤ) * (c9 - 1) else 0) := by
      by_cases hc : a9n_arg = 1 ∧ c9 ≤ 0
      · rcases ha9n_arg with h2 | ⟨hLeq, ha9n_eq⟩
        · omega
        · have hs9 := sd.step_nine_eq
          have hstep1 : 1 ≤ step h 9 := by split_ifs at ha9n_eq <;> omega
          have hc9_eq : c9 = (sd.ps.count (0, 9) : ℤ) + (if sd.H = 1 then 1 else 0) - (if sd.L = 9 then 1 else 0) := by
            dsimp [c9]; rw [hm_cast, hLeq]
          have hz_ge : 1 - c9 ≤ (sd.z : ℤ) := by omega
          have hmul : (D.u3 : ℤ) * (1 - c9) ≤ (D.u3 : ℤ) * (sd.z : ℤ) :=
            mul_le_mul_of_nonneg_left hz_ge (Nat.cast_nonneg _)
          simp only [hc.1, hc.2, and_self, ↓reduceIte]
          linarith only [hmul]
      · simp only [hc, ↓reduceIte, neg_zero, zero_mul, le_refl]
    rw [hm_cast]
    dsimp only [rhs]
    linarith only [hdig, hu0_bnd, hu1_bnd, hz_bnd1, hz_bnd2]
  have hrhs_neg' : rhs < 0 := hrhs_neg
  linarith only [hS_nonneg, hS_le, hrhs_neg']

private theorem evalTree1N_sound {n : ℕ} {h : Hist} (sd : StateData n h)
    {si a0 a9 L_arg a9n_arg : Nat}
    (ha0_le : h 0 ≤ 1) (ha0 : a0 = h 0) (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hm_eq : sd.ps.count (0, 9) = if a0 = 1 ∧ a9 = 1 then 1 else 0)
    (hsig : getSig si = ((h 8 : ℤ) - h 1, (h 7 : ℤ) - h 2, (h 6 : ℤ) - h 3, (h 5 : ℤ) - h 4))
    (hL_arg : L_arg = 0 ∨ L_arg = sd.L)
    (ha9n_arg : a9n_arg = 2 ∨ (L_arg = sd.L ∧ a9n_arg = if 0 < step h 9 then 1 else 0)) :
    ∀ fuel cs s s', CutSat sd.ps sd.z sd.c cs →
      evalTree1N si a0 a9 sd.H L_arg a9n_arg fuel cs s = some s' → False := by
  intro fuel
  induction fuel with
  | zero => intro cs s s' _ h; simp [evalTree1N] at h
  | succ fuel ih =>
    intro cs s s' hcs hev
    simp only [evalTree1N] at hev
    by_cases htag : (s.next).1 == 0
    · simp only [htag, ↓reduceIte] at hev
      by_cases hchk : checkLeaf1N si a0 a9 sd.H L_arg a9n_arg cs (readLeaf1N (s.next).2).1 = true
      · exact checkLeaf1N_sound sd ha0_le ha0 ha9 hm_eq hsig hL_arg ha9n_arg hcs hchk
      · simp [hchk] at hev
    · simp only [htag] at hev
      cases hL : evalTree1N si a0 a9 sd.H L_arg a9n_arg fuel
        ((true, (cutAB ((s.next).1 - 1)).1, (cutAB ((s.next).1 - 1)).2) :: cs) (s.next).2 with
      | none => rw [hL] at hev; simp at hev
      | some s2 =>
        rw [hL] at hev
        have hlt := cutAB_lt ((s.next).1 - 1)
        rcases sortedPairs_cut sd.hsp _ _ hlt with ⟨hLp, hLz⟩ | ⟨hRp, hRz⟩
        · exact ih _ _ _ (show CutSat sd.ps sd.z sd.c ((true, _, _) :: cs) from ⟨hLp, hLz, hcs⟩) hL
        · exact ih _ _ _ (show CutSat sd.ps sd.z sd.c ((false, _, _) :: cs) from ⟨hRp, hRz, hcs⟩) hev

private theorem checkS1OneN_sound {n : ℕ} {h : Hist} (sd : StateData n h)
    {si a0 a9 L_arg a9n_arg : Nat} {ws : List Nat}
    (ha0_le : h 0 ≤ 1) (ha0 : a0 = h 0) (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hm_eq : sd.ps.count (0, 9) = if a0 = 1 ∧ a9 = 1 then 1 else 0)
    (hsig : getSig si = ((h 8 : ℤ) - h 1, (h 7 : ℤ) - h 2, (h 6 : ℤ) - h 3, (h 5 : ℤ) - h 4))
    (hL_arg : L_arg = 0 ∨ L_arg = sd.L)
    (ha9n_arg : a9n_arg = 2 ∨ (L_arg = sd.L ∧ a9n_arg = if 0 < step h 9 then 1 else 0))
    (hkey : s1HeaderKey ws = s1Key si a0 a9 sd.H L_arg a9n_arg)
    (hchk : checkS1OneN ws = true) : False := by
  unfold checkS1OneN at hchk
  unfold s1HeaderKey at hkey
  dsimp only at hchk hkey
  split_ifs at hchk with hbnd
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
    have ha0_lt : a0 < 2 := by omega
    have ha9_lt : a9 < 2 := by split_ifs at ha9 <;> omega
    have hH_lt : sd.H < 10 := by have := sd.hH; omega
    have hL_lt : L_arg < 10 := by have := sd.hH; have := sd.hL; rcases hL_arg with rfl | rfl <;> omega
    have ha9n_lt : a9n_arg < 3 := by
      rcases ha9n_arg with rfl | ⟨_, h'⟩
      · decide
      · split_ifs at h' <;> omega
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := s1Key_inj hkey
      hbnd.1.1.1.1.2 hbnd.1.1.1.2 hbnd.1.1.2 hbnd.1.2 hbnd.2
      ha0_lt ha9_lt hH_lt hL_lt ha9n_lt
    rw [e1, e2, e3, e4, e5, e6] at hchk
    cases hev : evalTree1N si a0 a9 sd.H L_arg a9n_arg 100 [] _ with
    | none => rw [hev] at hchk; simp at hchk
    | some s' => exact evalTree1N_sound sd ha0_le ha0 ha9 hm_eq hsig hL_arg ha9n_arg 100 [] _ s' trivial hev


-- === Section 9: Step 2 / Surv1 / Surv2 Pure-Nat Checker & Soundness ===

private def corNegPN (H L d : Nat) : Nat × Nat :=
  let p := (if 9 - H == d then 1 else 0) + (if L == d then 1 else 0)
  let q := (if 10 - H == d then 1 else 0) + (if L - 1 == d then 1 else 0)
  (p, q)

private theorem corNegPN_spec (H L d : Nat) :
    ((corNegPN H L d).1 : ℤ) - ((corNegPN H L d).2 : ℤ) = -cor H L d := by
  unfold corNegPN cor ind
  split_ifs <;> simp_all

private def isAllowedS2 (st a b : Nat) : Bool :=
  if st == 0 then (a==2 && b==6) || (a==2 && b==7) || (a==2 && b==8) || (a==3 && b==6) || (a==4 && b==5)
  else if st == 1 then (a==0 && b==8) || (a==1 && b==8) || (a==3 && b==6) || (a==4 && b==5) || (a==4 && b==6)
  else (a==0 && b==8) || (a==1 && b==8) || (a==2 && b==7) || (a==2 && b==8) || (a==3 && b==6)

private structure Dual3N where
  y0 : Vec10N := {}
  y1 : Vec10N := {}
  y2 : Vec10N := {}
  m0 : Nat := 10000
  m1 : Nat := 10000
  m2 : Nat := 10000
  z9_0 : Nat := 10000
  z9_1 : Nat := 10000
  z9_2 : Nat := 10000
  uH0 : Nat := 0
  uL0 : Nat := 0
  uH1 : Nat := 0
  uL1 : Nat := 0
  uH2 : Nat := 0
  uL2 : Nat := 0
  ua9_0 : Nat := 0
  ua9_1 : Nat := 0
  ua9_2 : Nat := 0
  uEx : Nat := 0
  rhsPos : Nat := 0
  rhsNeg : Nat := 0
  ok : Bool := true

private def readLeaf3N_goEq (H0 L0 H1 L1 H2 L2 : Nat) : Nat → WStream → Dual3N → Dual3N × WStream
  | 0, s, D => (D, s)
  | k + 1, s, D =>
    let (r, s1) := s.next
    let (isNeg, mag, s2) := s1.readSignedN
    if r < 10 then
      let (cp, cq) := corNegPN H2 L2 r
      let dp := if isNeg then mag * cq else mag * cp
      let dq := if isNeg then mag * cp else mag * cq
      let (nv, ok) := D.y0.addSigned r isNeg mag
      readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
        { D with y0 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
    else if r < 20 then
      let d := r - 10
      let (cp, cq) := corNegPN H0 L0 d
      let dp := if isNeg then mag * cq else mag * cp
      let dq := if isNeg then mag * cp else mag * cq
      let (nv, ok) := D.y1.addSigned d isNeg mag
      readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
        { D with y1 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
    else if r < 30 then
      let d := r - 20
      let (cp, cq) := corNegPN H1 L1 d
      let dp := if isNeg then mag * cq else mag * cp
      let dq := if isNeg then mag * cp else mag * cq
      let (nv, ok) := D.y2.addSigned d isNeg mag
      readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
        { D with y2 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
    else if r < 33 then
      if r == 30 then
        let dp := if H0 == 9 && !isNeg then mag else 0
        let dq := if H0 == 9 && isNeg then mag else 0
        let (nv, ok) := updBiasOk D.m0 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
          { D with m0 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
      else if r == 31 then
        let dp := if H1 == 9 && !isNeg then mag else 0
        let dq := if H1 == 9 && isNeg then mag else 0
        let (nv, ok) := updBiasOk D.m1 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
          { D with m1 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
      else
        let dp := if H2 == 9 && !isNeg then mag else 0
        let dq := if H2 == 9 && isNeg then mag else 0
        let (nv, ok) := updBiasOk D.m2 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2
          { D with m2 := nv, rhsPos := D.rhsPos + dp, rhsNeg := D.rhsNeg + dq, ok := D.ok && ok }
    else
      if r == 33 then
        let (nv, ok) := updBiasOk D.z9_0 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2 { D with z9_0 := nv, ok := D.ok && ok }
      else if r == 34 then
        let (nv, ok) := updBiasOk D.z9_1 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2 { D with z9_1 := nv, ok := D.ok && ok }
      else
        let (nv, ok) := updBiasOk D.z9_2 isNeg mag
        readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s2 { D with z9_2 := nv, ok := D.ok && ok }

private def readLeaf3N_goUb (a9_0 a9_1 a9_2 extraMode : Nat) : Nat → WStream → Dual3N → Dual3N × WStream
  | 0, s, D => (D, s)
  | k + 1, s, D =>
    let (r, s1) := s.next
    let (v, s2) := s1.readNatN
    if r < 6 then
      if r < 3 then
        if r == 0 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uH0 := D.uH0 + v, rhsNeg := D.rhsNeg + v }
        else if r == 1 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uL0 := D.uL0 + v, rhsNeg := D.rhsNeg + v }
        else readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uH1 := D.uH1 + v, rhsNeg := D.rhsNeg + v }
      else
        if r == 3 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uL1 := D.uL1 + v, rhsNeg := D.rhsNeg + v }
        else if r == 4 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uH2 := D.uH2 + v, rhsNeg := D.rhsNeg + v }
        else readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uL2 := D.uL2 + v, rhsNeg := D.rhsNeg + v }
    else if r < 9 then
      if r == 6 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with ua9_0 := D.ua9_0 + v, rhsNeg := D.rhsNeg + (if a9_0 == 1 then v else 0) }
      else if r == 7 then readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with ua9_1 := D.ua9_1 + v, rhsNeg := D.rhsNeg + (if a9_1 == 1 then v else 0) }
      else readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with ua9_2 := D.ua9_2 + v, rhsNeg := D.rhsNeg + (if a9_2 == 1 then v else 0) }
    else
      readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s2 { D with uEx := D.uEx + v, rhsNeg := D.rhsNeg + (if extraMode != 0 then v else 0) }

private def readLeaf3N (H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode : Nat) (s : WStream) : Dual3N × WStream :=
  let (keq, s0) := s.next
  let (D1, s1) := readLeaf3N_goEq H0 L0 H1 L1 H2 L2 keq s0 {}
  let (kub, s2) := s1.next
  readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode kub s2 D1

private def checkState3N (st H L a0 a9 extraMode : Nat) (cs : List (Bool × Nat × Nat))
    (yCur yNext : Vec10N) (mVal z9Val uH uL ua9 uEx : Nat) : Bool :=
  let aLo := if a0 == 0 then 1 else 0
  let bHi := if a9 == 0 then 8 else 9
  let okG := allRange (fun g =>
    let yNg := yNext.get g + yNext.get (9 - g)
    let subU := (if g == H then uH else 0) + (if g == L then uL else 0)
    if aLo + g ≤ bHi then
      allRange (fun a =>
        let b := a + g
        if !pairAlive a b cs then true
        else
          let exNeg :=
            if extraMode ≥ 1 && extraMode ≤ 8 && st == 0 then
              (if a == extraMode then uEx else 0) + (if b == extraMode then uEx else 0)
            else if extraMode == 9 && !isAllowedS2 st a b then uEx
            else 0
          let exPos :=
            if extraMode ≥ 1 && extraMode ≤ 8 && st == 1 then
              (if a == extraMode then uEx else 0) + (if b == extraMode then uEx else 0)
            else 0
          let lhs := yCur.get a + yCur.get b + subU + exNeg +
            (if a == 0 && b == 9 then 10000 else 0) +
            (if b == 9 then (if a9 == 0 then 10000 else ua9) else 0)
          let rhs := yNg + exPos +
            (if a == 0 && b == 9 then mVal else 0) +
            (if b == 9 && a9 == 0 then z9Val else 0)
          decide (lhs ≤ rhs)) (bHi - g - aLo + 1) aLo
    else true) (H - L + 1) L
  if !okG then false
  else
    allRange (fun d =>
      if !zAlive d cs then true
      else
        let exNeg :=
          if extraMode ≥ 1 && extraMode ≤ 8 && st == 0 && d == extraMode then uEx
          else if extraMode == 9 then uEx
          else 0
        let exPos :=
          if extraMode ≥ 1 && extraMode ≤ 8 && st == 1 && d == extraMode then uEx
          else 0
        let lhs := yCur.get d + exNeg + (if d == 9 then (if a9 == 0 then 10000 else ua9) else 0)
        let rhs := yNext.d9 + exPos + (if d == 9 && a9 == 0 then z9Val else 0)
        decide (lhs ≤ rhs)) (bHi - aLo + 1) aLo

private def checkLeaf3N (H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode : Nat)
    (c0 c1 c2 : List (Bool × Nat × Nat)) (D : Dual3N) : Bool :=
  if !D.ok || D.rhsPos ≥ D.rhsNeg then false
  else
    checkState3N 0 H0 L0 a0_0 a9_0 extraMode c0 D.y0 D.y1 D.m0 D.z9_0 D.uH0 D.uL0 D.ua9_0 D.uEx &&
    checkState3N 1 H1 L1 a0_1 a9_1 extraMode c1 D.y1 D.y2 D.m1 D.z9_1 D.uH1 D.uL1 D.ua9_1 D.uEx &&
    checkState3N 2 H2 L2 a0_2 a9_2 extraMode c2 D.y2 D.y0 D.m2 D.z9_2 D.uH2 D.uL2 D.ua9_2 D.uEx

private def evalTree3N (H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode : Nat) :
    Nat → List (Bool × Nat × Nat) → List (Bool × Nat × Nat) → List (Bool × Nat × Nat) → WStream → Option WStream
  | 0, _, _, _, _ => none
  | fuel + 1, c0, c1, c2, s =>
    let (tag, s1) := s.next
    if tag == 0 then
      let (D, s2) := readLeaf3N H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode s1
      if checkLeaf3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode c0 c1 c2 D then some s2 else none
    else
      let (ci, s2) := s1.next
      let (ca, cb) := cutAB ci
      if tag == 1 then
        match evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel ((true, ca, cb) :: c0) c1 c2 s2 with
        | some s3 => evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel ((false, ca, cb) :: c0) c1 c2 s3
        | none => none
      else if tag == 2 then
        match evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel c0 ((true, ca, cb) :: c1) c2 s2 with
        | some s3 => evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel c0 ((false, ca, cb) :: c1) c2 s3
        | none => none
      else
        match evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel c0 c1 ((true, ca, cb) :: c2) s2 with
        | some s3 => evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel c0 c1 ((false, ca, cb) :: c2) s3
        | none => none

private def s2Key (H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 : Nat) : Nat :=
  ((((((((((H0 * 10 + L0) * 10 + H1) * 10 + L1) * 10 + H2) * 10 + L2) *
    2 + a0_0) * 2 + a0_1) * 2 + a0_2) * 2 + a9_0) * 2 + a9_1) * 2 + a9_2

private def s2HeaderKey (ws : List Nat) : Nat :=
  let s : WStream := ⟨0, 0, ws⟩
  let (H0, s) := s.next; let (L0, s) := s.next
  let (H1, s) := s.next; let (L1, s) := s.next
  let (H2, s) := s.next; let (L2, s) := s.next
  let (a0_0, s) := s.next; let (a0_1, s) := s.next; let (a0_2, s) := s.next
  let (a9_0, s) := s.next; let (a9_1, s) := s.next; let (a9_2, _) := s.next
  s2Key H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2

private def checkS2OneN (ws : List Nat) : Bool :=
  let s : WStream := ⟨0, 0, ws⟩
  let (H0, s) := s.next; let (L0, s) := s.next
  let (H1, s) := s.next; let (L1, s) := s.next
  let (H2, s) := s.next; let (L2, s) := s.next
  let (a0_0, s) := s.next; let (a0_1, s) := s.next; let (a0_2, s) := s.next
  let (a9_0, s) := s.next; let (a9_1, s) := s.next; let (a9_2, s) := s.next
  if H0 < 10 && L0 < 10 && H1 < 10 && L1 < 10 && H2 < 10 && L2 < 10 &&
     a0_0 < 2 && a0_1 < 2 && a0_2 < 2 && a9_0 < 2 && a9_1 < 2 && a9_2 < 2 then
    match evalTree3N H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 0 500 [] [] [] s with
    | some s' => s'.w == 0 && s'.rest.isEmpty
    | none => false
  else false

private def checkSurv1OneN (d : Nat) (ws : List Nat) : Bool :=
  let s : WStream := ⟨0, 0, ws⟩
  let (d', s) := s.next
  if d' == d then
    match evalTree3N 6 2 6 2 6 2 0 0 0 0 0 0 d 500 [] [] [] s with
    | some s' => s'.w == 0 && s'.rest.isEmpty
    | none => false
  else false

private def checkSurv2OneN (ws : List Nat) : Bool :=
  match evalTree3N 6 1 8 1 8 3 0 1 1 0 0 0 9 500 [] [] [] ⟨0, 0, ws⟩ with
  | some s' => s'.w == 0 && s'.rest.isEmpty
  | none => false

private theorem s2Key_inj {H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2
    H0' L0' H1' L1' H2' L2' a0_0' a0_1' a0_2' a9_0' a9_1' a9_2' : Nat}
    (h : s2Key H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 =
         s2Key H0' L0' H1' L1' H2' L2' a0_0' a0_1' a0_2' a9_0' a9_1' a9_2')
    (_b1 : H0 < 10) (b2 : L0 < 10) (b3 : H1 < 10) (b4 : L1 < 10) (b5 : H2 < 10) (b6 : L2 < 10)
    (b7 : a0_0 < 2) (b8 : a0_1 < 2) (b9 : a0_2 < 2) (b10 : a9_0 < 2) (b11 : a9_1 < 2) (b12 : a9_2 < 2)
    (_c1 : H0' < 10) (c2 : L0' < 10) (c3 : H1' < 10) (c4 : L1' < 10) (c5 : H2' < 10) (c6 : L2' < 10)
    (c7 : a0_0' < 2) (c8 : a0_1' < 2) (c9 : a0_2' < 2) (c10 : a9_0' < 2) (c11 : a9_1' < 2) (c12 : a9_2' < 2) :
    H0 = H0' ∧ L0 = L0' ∧ H1 = H1' ∧ L1 = L1' ∧ H2 = H2' ∧ L2 = L2' ∧
    a0_0 = a0_0' ∧ a0_1 = a0_1' ∧ a0_2 = a0_2' ∧ a9_0 = a9_0' ∧ a9_1 = a9_1' ∧ a9_2 = a9_2' := by
  unfold s2Key at h; omega

-- Dual3Inv & readLeaf3N invariant
private def Dual3Inv (H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode : Nat) (D : Dual3N) : Prop :=
  D.ok = true →
  (D.rhsPos : ℤ) - (D.rhsNeg : ℤ) =
    (∑ d ∈ Finset.range 10, ((D.y0.get d : ℤ) - 10000) * (-cor H2 L2 d)) +
    (∑ d ∈ Finset.range 10, ((D.y1.get d : ℤ) - 10000) * (-cor H0 L0 d)) +
    (∑ d ∈ Finset.range 10, ((D.y2.get d : ℤ) - 10000) * (-cor H1 L1 d)) +
    ((D.m0 : ℤ) - 10000) * (if H0 = 9 then 1 else 0) +
    ((D.m1 : ℤ) - 10000) * (if H1 = 9 then 1 else 0) +
    ((D.m2 : ℤ) - 10000) * (if H2 = 9 then 1 else 0) -
    (D.uH0 : ℤ) - (D.uL0 : ℤ) - (D.uH1 : ℤ) - (D.uL1 : ℤ) - (D.uH2 : ℤ) - (D.uL2 : ℤ) -
    (if a9_0 = 1 then (D.ua9_0 : ℤ) else 0) -
    (if a9_1 = 1 then (D.ua9_1 : ℤ) else 0) -
    (if a9_2 = 1 then (D.ua9_2 : ℤ) else 0) -
    (if extraMode ≠ 0 then (D.uEx : ℤ) else 0)

private theorem sum_Vec10N_addSigned (v : Vec10N) (r : Nat) (isNeg : Bool) (mag : Nat)
    (F : ℕ → ℤ) (hr : r < 10) (hok : (v.addSigned r isNeg mag).2 = true) :
    (∑ d ∈ Finset.range 10, (((v.addSigned r isNeg mag).1.get d : ℤ) - 10000) * F d) =
      (∑ d ∈ Finset.range 10, ((v.get d : ℤ) - 10000) * F d) +
      (if isNeg then -(mag : ℤ) else (mag : ℤ)) * F r := by
  have h1 : ∀ d ∈ Finset.range 10,
      (((v.addSigned r isNeg mag).1.get d : ℤ) - 10000) * F d =
      ((v.get d : ℤ) - 10000) * F d +
      (if d = r then (if isNeg then -(mag : ℤ) else (mag : ℤ)) * F d else 0) := by
    intro d hd
    rw [Vec10N.get_addSigned v r d isNeg mag hr (Finset.mem_range.mp hd) hok]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro d _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_range.mpr hr) hm

private theorem corNeg_mul_diff (H L d mag : Nat) (isNeg : Bool) :
    ((if isNeg then mag * (corNegPN H L d).2 else mag * (corNegPN H L d).1 : ℕ) : ℤ) -
    ((if isNeg then mag * (corNegPN H L d).1 else mag * (corNegPN H L d).2 : ℕ) : ℤ) =
    (if isNeg then -(mag : ℤ) else (mag : ℤ)) * (-cor H L d) := by
  have hc := corNegPN_spec H L d
  cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul] <;> nlinarith

private theorem readLeaf3N_goEq_inv (H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode : Nat) :
    ∀ k s D, Dual3Inv H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode D →
      Dual3Inv H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode
        (readLeaf3N_goEq H0 L0 H1 L1 H2 L2 k s D).1 := by
  intro k
  induction k with
  | zero => intro s D hD; exact hD
  | succ k ih =>
    intro s D hD
    simp only [readLeaf3N_goEq]
    set r := (s.next).1
    set s1 := (s.next).2
    set isNeg := (s1.readSignedN).1
    set mag := (s1.readSignedN).2.1
    set s2 := (s1.readSignedN).2.2
    by_cases h10 : r < 10
    · simp only [h10, ↓reduceIte]
      apply ih; intro hok
      simp only [Bool.and_eq_true] at hok
      have hprev := hD hok.1
      have hsum := sum_Vec10N_addSigned D.y0 r isNeg mag (fun d => -cor H2 L2 d) h10 hok.2
      have hcd := corNeg_mul_diff H2 L2 r mag isNeg
      simp only [Nat.cast_add]; linarith
    simp only [h10, ↓reduceIte]
    by_cases h20 : r < 20
    · simp only [h20, ↓reduceIte]
      apply ih; intro hok
      simp only [Bool.and_eq_true] at hok
      have hprev := hD hok.1
      have hsum := sum_Vec10N_addSigned D.y1 (r - 10) isNeg mag (fun d => -cor H0 L0 d) (by omega) hok.2
      have hcd := corNeg_mul_diff H0 L0 (r - 10) mag isNeg
      simp only [Nat.cast_add]; linarith
    simp only [h20, ↓reduceIte]
    by_cases h30 : r < 30
    · simp only [h30, ↓reduceIte]
      apply ih; intro hok
      simp only [Bool.and_eq_true] at hok
      have hprev := hD hok.1
      have hsum := sum_Vec10N_addSigned D.y2 (r - 20) isNeg mag (fun d => -cor H1 L1 d) (by omega) hok.2
      have hcd := corNeg_mul_diff H1 L1 (r - 20) mag isNeg
      simp only [Nat.cast_add]; linarith
    simp only [h30, ↓reduceIte]
    by_cases h33 : r < 33
    · simp only [h33, ↓reduceIte]
      by_cases h30e : r == 30
      · simp only [h30e, ↓reduceIte]
        apply ih; intro hok
        simp only [Bool.and_eq_true] at hok
        have hprev := hD hok.1
        have hm := updBiasOk_spec D.m0 isNeg mag hok.2
        have hdpq : ((if H0 == 9 && !isNeg then mag else 0 : ℕ) : ℤ) -
            ((if H0 == 9 && isNeg then mag else 0 : ℕ) : ℤ) =
            (if isNeg then -(mag : ℤ) else (mag : ℤ)) * (if H0 = 9 then 1 else 0) := by
          cases isNeg <;> by_cases hH : H0 = 9 <;> simp [hH]
        simp only [Nat.cast_add]; rw [hm]; linarith
      simp only [h30e]
      by_cases h31e : r == 31
      · simp only [h31e, ↓reduceIte]
        apply ih; intro hok
        simp only [Bool.and_eq_true] at hok
        have hprev := hD hok.1
        have hm := updBiasOk_spec D.m1 isNeg mag hok.2
        have hdpq : ((if H1 == 9 && !isNeg then mag else 0 : ℕ) : ℤ) -
            ((if H1 == 9 && isNeg then mag else 0 : ℕ) : ℤ) =
            (if isNeg then -(mag : ℤ) else (mag : ℤ)) * (if H1 = 9 then 1 else 0) := by
          cases isNeg <;> by_cases hH : H1 = 9 <;> simp [hH]
        simp only [Nat.cast_add]; rw [hm]; linarith
      simp only [h31e]
      apply ih; intro hok
      simp only [Bool.and_eq_true] at hok
      have hprev := hD hok.1
      have hm := updBiasOk_spec D.m2 isNeg mag hok.2
      have hdpq : ((if H2 == 9 && !isNeg then mag else 0 : ℕ) : ℤ) -
          ((if H2 == 9 && isNeg then mag else 0 : ℕ) : ℤ) =
          (if isNeg then -(mag : ℤ) else (mag : ℤ)) * (if H2 = 9 then 1 else 0) := by
        cases isNeg <;> by_cases hH : H2 = 9 <;> simp [hH]
      simp only [Nat.cast_add]; rw [hm]; linarith
    simp only [h33, ↓reduceIte]
    by_cases h33e : r == 33
    · simp only [h33e, ↓reduceIte]; apply ih; intro hok; simp only [Bool.and_eq_true] at hok; exact hD hok.1
    simp only [h33e]
    by_cases h34e : r == 34
    · simp only [h34e, ↓reduceIte]; apply ih; intro hok; simp only [Bool.and_eq_true] at hok; exact hD hok.1
    simp only [h34e]; apply ih; intro hok; simp only [Bool.and_eq_true] at hok; exact hD hok.1

private theorem readLeaf3N_goUb_inv (H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode : Nat) :
    ∀ k s D, Dual3Inv H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode D →
      Dual3Inv H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode
        (readLeaf3N_goUb a9_0 a9_1 a9_2 extraMode k s D).1 := by
  intro k
  induction k with
  | zero => intro s D hD; exact hD
  | succ k ih =>
    intro s D hD
    simp only [readLeaf3N_goUb]
    set r := (s.next).1
    set v := ((s.next).2.readNatN).1
    by_cases h6 : r < 6
    · simp only [h6, ↓reduceIte]
      by_cases h3 : r < 3
      · simp only [h3, ↓reduceIte]
        by_cases h0 : r == 0
        · simp only [h0, ↓reduceIte]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
        simp only [h0]
        by_cases h1 : r == 1
        · simp only [h1, ↓reduceIte]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
        simp only [h1]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
      · simp only [h3, ↓reduceIte]
        by_cases h3e : r == 3
        · simp only [h3e, ↓reduceIte]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
        simp only [h3e]
        by_cases h4e : r == 4
        · simp only [h4e, ↓reduceIte]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
        simp only [h4e]; apply ih; intro hok; have := hD hok; simp only [Nat.cast_add]; linarith
    simp only [h6, ↓reduceIte]
    by_cases h9 : r < 9
    · simp only [h9, ↓reduceIte]
      by_cases h6e : r == 6
      · simp only [h6e, ↓reduceIte]; apply ih; intro hok; have := hD hok
        by_cases ha : a9_0 = 1 <;> simp [ha, Nat.cast_add] at * <;> linarith
      simp only [h6e]
      by_cases h7e : r == 7
      · simp only [h7e, ↓reduceIte]; apply ih; intro hok; have := hD hok
        by_cases ha : a9_1 = 1 <;> simp [ha, Nat.cast_add] at * <;> linarith
      simp only [h7e]; apply ih; intro hok; have := hD hok
      by_cases ha : a9_2 = 1 <;> simp [ha, Nat.cast_add] at * <;> linarith
    simp only [h9, ↓reduceIte]; apply ih; intro hok; have := hD hok
    by_cases he : extraMode = 0 <;> simp [he, Nat.cast_add] at * <;> linarith

private theorem readLeaf3N_inv (H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode : Nat) (s : WStream) :
    Dual3Inv H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode
      (readLeaf3N H0 L0 H1 L1 H2 L2 a9_0 a9_1 a9_2 extraMode s).1 := by
  unfold readLeaf3N
  apply readLeaf3N_goUb_inv
  apply readLeaf3N_goEq_inv
  intro _
  simp [Vec10N.get]

-- Per-state Farkas sum helper for 3-cycle!
private def stateExP (st extraMode a b : Nat) (uEx : ℤ) : ℤ :=
  (if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 1 then
    (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0) else 0) -
  (if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 0 then
    (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0)
   else if extraMode = 9 ∧ isAllowedS2 st a b = false then uEx else 0)

private def stateExZ (st extraMode d : Nat) (uEx : ℤ) : ℤ :=
  (if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 1 ∧ d = extraMode then uEx else 0) -
  (if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 0 ∧ d = extraMode then uEx
   else if extraMode = 9 then uEx else 0)

private theorem checkState3N_nonneg {n : ℕ} {h : Hist} (sd : StateData n h)
    {st a0 a9 extraMode : Nat} {cs : List (Bool × Nat × Nat)}
    {yCur yNext : Vec10N} {mVal z9Val uH uL ua9 uEx : Nat}
    (ha0 : a0 = h 0) (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hcs : CutSat sd.ps sd.z sd.c cs)
    (hchk : checkState3N st sd.H sd.L a0 a9 extraMode cs yCur yNext mVal z9Val uH uL ua9 uEx = true) :
    0 ≤
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) *
        (((yNext.get (b - a) : ℤ) - 10000) + ((yNext.get (9 - (b - a)) : ℤ) - 10000) -
         ((yCur.get a : ℤ) - 10000) - ((yCur.get b : ℤ) - 10000) -
         (if b - a = sd.H then (uH : ℤ) else 0) - (if b - a = sd.L then (uL : ℤ) else 0) +
         (if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0) -
         (if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExP st extraMode a b (uEx : ℤ))) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
        (((yNext.get 9 : ℤ) - 10000) - ((yCur.get d : ℤ) - 10000) -
         (if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExZ st extraMode d (uEx : ℤ))) := by
  simp only [checkState3N] at hchk
  set aLo : ℕ := if a0 = 0 then 1 else 0
  set bHi : ℕ := if a9 = 0 then 8 else 9
  simp only [Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, if_false_eq_true, not_eq_false_iff,
    and_assoc, ge_iff_le] at hchk
  obtain ⟨hokG, hokZ⟩ := hchk
  apply add_nonneg
  · refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
    have ha10 : a < 10 := Finset.mem_range.mp ha
    have hab : a < b ∧ b < 10 := Finset.mem_Ioo.mp hb
    by_cases hcnt : sd.ps.count (a, b) = 0
    · simp [hcnt]
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hmem : (a, b) ∈ sd.ps := List.count_pos_iff.mp (Nat.pos_of_ne_zero hcnt)
      have hgb := sd.hgap (a, b) hmem
      have hpa : pairAlive a b cs = true := by
        cases h' : pairAlive a b cs
        · exact absurd (pairAlive_false_imp hcs hab.1 hab.2 h') hcnt
        · rfl
      have ha_ge : aLo ≤ a := by
        dsimp [aLo]; split_ifs with h0
        · by_contra hlt; have ha0' : a = 0 := by omega
          exact hcnt ((sd.pair_count_zero_of_digit_zero hab.1 hab.2).1 (by omega) ha0')
        · omega
      have hb_le : b ≤ bHi := by
        dsimp [bHi]; split_ifs with h9
        · by_contra hlt; have hb9' : b = 9 := by omega
          have hh9 : h 9 = 0 := by split_ifs at ha9 <;> omega
          exact hcnt ((sd.pair_count_zero_of_digit_zero hab.1 hab.2).2 hh9 hb9')
        · omega
      have hG := allRange_sound _ (sd.H - sd.L + 1) sd.L hokG (b - a) (by dsimp [gap] at hgb; omega)
        (by have := sd.hL; dsimp [gap] at hgb; omega)
      have hab_le : (if a0 = 0 then 1 else 0) + (b - a) ≤ (if a9 = 0 then 8 else 9) := by
        dsimp only [aLo, bHi] at ha_ge hb_le; omega
      simp only [hab_le, ↓reduceIte] at hG
      have hA := allRange_sound _ (bHi - (b - a) - aLo + 1) aLo hG a ha_ge (by omega)
      have hab_eq : a + (b - a) = b := by omega
      simp only [hab_eq, hpa, Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hA
      have hb9_a9 : b = 9 → a9 = 1 := by
        intro hb9; dsimp [bHi] at hb_le; split_ifs at hb_le with h9
        · omega
        · split_ifs at ha9 <;> simp_all
      have he_subU : (((if b - a = sd.H then uH else 0) + (if b - a = sd.L then uL else 0) : ℕ) : ℤ) =
          (if b - a = sd.H then (uH : ℤ) else 0) + (if b - a = sd.L then (uL : ℤ) else 0) := by
        by_cases h1 : b - a = sd.H <;> by_cases h2 : b - a = sd.L <;> simp [h1, h2]
      have he_m : (((if a = 0 ∧ b = 9 then mVal else 0 : ℕ) : ℤ) -
          ((if a = 0 ∧ b = 9 then 10000 else 0 : ℕ) : ℤ)) =
          if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0 := by
        by_cases h1 : a = 0 ∧ b = 9 <;> simp [h1]
      have he_b9 : (((if b = 9 ∧ a9 = 0 then z9Val else 0 : ℕ) : ℤ) -
          ((if b = 9 then if a9 = 0 then 10000 else ua9 else 0 : ℕ) : ℤ)) =
          -(if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) := by
        by_cases hb9 : b = 9
        · have ha91 : a9 = 1 := hb9_a9 hb9; simp [hb9, ha91]
        · simp [hb9]
      have he_ex :
          (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1 then
              (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0) else 0 : ℕ) : ℤ) -
           ((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0 then
              (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0)
            else if extraMode = 9 ∧ isAllowedS2 st a b = false then uEx else 0 : ℕ) : ℤ)) =
          stateExP st extraMode a b (uEx : ℤ) := by
        dsimp only [stateExP]
        have h1 : (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1 then
            (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0) else 0 : ℕ) : ℤ)) =
            if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 1 then
              (if a = extraMode then (uEx : ℤ) else 0) + (if b = extraMode then (uEx : ℤ) else 0) else 0 := by
          by_cases c1 : 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1
          · simp only [c1]
            by_cases ca : a = extraMode <;> by_cases cb : b = extraMode <;> simp [ca, cb]
          · simp [c1]
        have h2 : (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0 then
            (if a = extraMode then uEx else 0) + (if b = extraMode then uEx else 0)
            else if extraMode = 9 ∧ isAllowedS2 st a b = false then uEx else 0 : ℕ) : ℤ)) =
            if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 0 then
              (if a = extraMode then (uEx : ℤ) else 0) + (if b = extraMode then (uEx : ℤ) else 0)
            else if extraMode = 9 ∧ isAllowedS2 st a b = false then (uEx : ℤ) else 0 := by
          by_cases c1 : 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0
          · simp only [c1]
            by_cases ca : a = extraMode <;> by_cases cb : b = extraMode <;> simp [ca, cb]
          · simp only [c1, ge_iff_le, ↓reduceIte]
            by_cases c2 : extraMode = 9 ∧ isAllowedS2 st a b = false <;> simp [c2]
        rw [h1, h2]
      omega
  · refine Finset.sum_nonneg fun d hd => ?_
    have hd10 : d < 10 := Finset.mem_range.mp hd
    by_cases hz0 : (if d = sd.c then sd.z else 0) = 0
    · simp [hz0]
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hza : zAlive d cs = true := by
        cases h' : zAlive d cs
        · exact absurd (zAlive_false_imp hcs h') hz0
        · rfl
      have hd_ge : aLo ≤ d := by
        by_cases h0 : a0 = 0
        · simp only [aLo, h0, ↓reduceIte]
          by_contra hlt; have hd0 : d = 0 := by omega
          rw [hd0] at hz0; exact hz0 (sd.z_zero_of_digit_zero.1 (by omega))
        · simp only [aLo, h0, ↓reduceIte]; omega
      have hd_le : d ≤ bHi := by
        by_cases h9 : a9 = 0
        · simp only [bHi, h9, ↓reduceIte]
          by_contra hlt; have hd9 : d = 9 := by omega
          have hh9 : h 9 = 0 := by split_ifs at ha9 <;> omega
          rw [hd9] at hz0; exact hz0 (sd.z_zero_of_digit_zero.2 hh9)
        · simp only [bHi, h9, ↓reduceIte]; omega
      have hZ := allRange_sound _ (bHi - aLo + 1) aLo hokZ d hd_ge (by omega)
      simp only [hza, Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hZ
      have hd9_a9 : d = 9 → a9 = 1 := by
        intro hd9; dsimp [bHi] at hd_le; split_ifs at hd_le with h9
        · omega
        · split_ifs at ha9 <;> simp_all
      have hy9 : yNext.get 9 = yNext.d9 := by simp [Vec10N.get]
      rw [hy9]
      have he_d9 : (((if d = 9 ∧ a9 = 0 then z9Val else 0 : ℕ) : ℤ) -
          ((if d = 9 then if a9 = 0 then 10000 else ua9 else 0 : ℕ) : ℤ)) =
          -(if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) := by
        by_cases hd9 : d = 9
        · have ha91 : a9 = 1 := hd9_a9 hd9; simp [hd9, ha91]
        · simp [hd9]
      have he_ex :
          (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1 ∧ d = extraMode then uEx else 0 : ℕ) : ℤ) -
           ((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0 ∧ d = extraMode then uEx
             else if extraMode = 9 then uEx else 0 : ℕ) : ℤ)) =
          stateExZ st extraMode d (uEx : ℤ) := by
        dsimp only [stateExZ]
        have h1 : (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1 ∧ d = extraMode then uEx else 0 : ℕ) : ℤ)) =
            if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 1 ∧ d = extraMode then (uEx : ℤ) else 0 := by
          by_cases c1 : 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 1 ∧ d = extraMode <;> simp [c1]
        have h2 : (((if 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0 ∧ d = extraMode then uEx
            else if extraMode = 9 then uEx else 0 : ℕ) : ℤ)) =
            if extraMode ≥ 1 ∧ extraMode ≤ 8 ∧ st = 0 ∧ d = extraMode then (uEx : ℤ)
            else if extraMode = 9 then (uEx : ℤ) else 0 := by
          by_cases c1 : 1 ≤ extraMode ∧ extraMode ≤ 8 ∧ st = 0 ∧ d = extraMode
          · simp [c1]
          · simp only [c1, ge_iff_le, ↓reduceIte]; by_cases c2 : extraMode = 9 <;> simp [c2]
        rw [h1, h2]
      omega

-- Per-state upper bound helper: expresses the state sum in terms of yCur, yNext, m, uH, uL, ua9, and Ex!
private def stateExSum {n : ℕ} {h : Hist} (sd : StateData n h) (st extraMode : Nat) (uEx : ℤ) : ℤ :=
  (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * stateExP st extraMode a b uEx) +
  (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * stateExZ st extraMode d uEx)

private theorem state_sum_le {n : ℕ} {h hNext : Hist} (sd : StateData n h)
    {st a9 extraMode : Nat} {yCur yNext : Vec10N} {mVal uH uL ua9 uEx : Nat}
    (hs : step h = hNext)
    (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (hm_eq : sd.ps.count (0, 9) = if sd.H = 9 then 1 else 0) :
    (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) *
      (((yNext.get (b - a) : ℤ) - 10000) + ((yNext.get (9 - (b - a)) : ℤ) - 10000) -
       ((yCur.get a : ℤ) - 10000) - ((yCur.get b : ℤ) - 10000) -
       (if b - a = sd.H then (uH : ℤ) else 0) - (if b - a = sd.L then (uL : ℤ) else 0) +
       (if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0) -
       (if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
       stateExP st extraMode a b (uEx : ℤ))) +
    (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
      (((yNext.get 9 : ℤ) - 10000) - ((yCur.get d : ℤ) - 10000) -
       (if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
       stateExZ st extraMode d (uEx : ℤ))) ≤
    (∑ d : Fin 10, (hNext d : ℤ) * ((yNext.get d.val : ℤ) - 10000)) -
    (∑ d : Fin 10, (h d : ℤ) * ((yCur.get d.val : ℤ) - 10000)) +
    (∑ d ∈ Finset.range 10, ((yNext.get d : ℤ) - 10000) * (-cor sd.H sd.L d)) +
    ((mVal : ℤ) - 10000) * (if sd.H = 9 then 1 else 0) -
    (uH : ℤ) - (uL : ℤ) - (if a9 = 1 then (ua9 : ℤ) else 0) +
    stateExSum sd st extraMode (uEx : ℤ) := by
  let WC (d : ℕ) : ℤ := (yCur.get d : ℤ) - 10000
  let WN (d : ℕ) : ℤ := (yNext.get d : ℤ) - 10000
  have hin := sd.sum_in_weighted WC
  have hout := sd.sum_out_weighted WN
  have h09 := sd.sum_09_eq
  have hH1 := sd.sum_gap_ge_one (Or.inl rfl)
  have hL1 := sd.sum_gap_ge_one (Or.inr rfl)
  have h9sum : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if b = 9 then (1 : ℤ) else 0)) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * (if d = 9 then (1 : ℤ) else 0)) =
      (h 9 : ℤ) := by
    have hW9 := sd.sum_in_weighted (fun d => if d = 9 then (1 : ℤ) else 0)
    have hL : (∑ d : Fin 10, (h d : ℤ) * (if d.val = 9 then (1 : ℤ) else 0)) = (h 9 : ℤ) := by
      rw [Finset.sum_eq_single (9 : Fin 10)]
      · simp
      · intro d _ hne
        have : d.val ≠ 9 := fun e => hne (Fin.ext e)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL] at hW9
    rw [hW9]
    refine congrArg (· + _) ?_
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hab := Finset.mem_Ioo.mp hb
    have ha9' : a ≠ 9 := by omega
    simp [ha9']
  -- Split LHS into exact sum of pieces!
  have hsplit :
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) *
        (WN (b - a) + WN (9 - (b - a)) - WC a - WC b -
         (if b - a = sd.H then (uH : ℤ) else 0) - (if b - a = sd.L then (uL : ℤ) else 0) +
         (if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0) -
         (if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExP st extraMode a b (uEx : ℤ))) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
        (WN 9 - WC d - (if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExZ st extraMode d (uEx : ℤ))) =
      ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (WN (b - a) + WN (9 - (b - a)))) +
       (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * WN 9)) -
      ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (WC a + WC b)) +
       (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * WC d)) +
      ((mVal : ℤ) - 10000) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if a = 0 ∧ b = 9 then 1 else 0)) -
      (uH : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0)) -
      (uL : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b - a = sd.L then 1 else 0)) -
      (if a9 = 1 then (ua9 : ℤ) else 0) *
        ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (if b = 9 then 1 else 0)) +
         (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * (if d = 9 then 1 else 0))) +
      stateExSum sd st extraMode (uEx : ℤ) := by
    have hP : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) *
        (WN (b - a) + WN (9 - (b - a)) - WC a - WC b -
         (if b - a = sd.H then (uH : ℤ) else 0) - (if b - a = sd.L then (uL : ℤ) else 0) +
         (if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0) -
         (if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExP st extraMode a b (uEx : ℤ))) =
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (WN (b - a) + WN (9 - (b - a)))) -
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * (WC a + WC b)) +
      ((mVal : ℤ) - 10000) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if a = 0 ∧ b = 9 then 1 else 0)) -
      (uH : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0)) -
      (uL : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b - a = sd.L then 1 else 0)) -
      (if a9 = 1 then (ua9 : ℤ) else 0) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        (sd.ps.count (a, b) : ℤ) * (if b = 9 then 1 else 0)) +
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, (sd.ps.count (a, b) : ℤ) * stateExP st extraMode a b (uEx : ℤ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have eH : (if b - a = sd.H then (uH : ℤ) else 0) = (uH : ℤ) * (if b - a = sd.H then 1 else 0) := by
        by_cases h' : b - a = sd.H <;> simp [h']
      have eL : (if b - a = sd.L then (uL : ℤ) else 0) = (uL : ℤ) * (if b - a = sd.L then 1 else 0) := by
        by_cases h' : b - a = sd.L <;> simp [h']
      have e09 : (if a = 0 ∧ b = 9 then ((mVal : ℤ) - 10000) else 0) =
          ((mVal : ℤ) - 10000) * (if a = 0 ∧ b = 9 then 1 else 0) := by
        by_cases h' : a = 0 ∧ b = 9 <;> simp [h']
      have eb9 : (if b = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) =
          (if a9 = 1 then (ua9 : ℤ) else 0) * (if b = 9 then 1 else 0) := by
        by_cases h1 : b = 9 <;> by_cases h2 : a9 = 1 <;> simp [h1, h2]
      rw [eH, eL, e09, eb9]; ring
    have hZ : (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
        (WN 9 - WC d - (if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) +
         stateExZ st extraMode d (uEx : ℤ))) =
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * WN 9) -
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * WC d) -
      (if a9 = 1 then (ua9 : ℤ) else 0) *
        (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * (if d = 9 then 1 else 0)) +
      (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * stateExZ st extraMode d (uEx : ℤ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have ed9 : (if d = 9 ∧ a9 = 1 then (ua9 : ℤ) else 0) =
          (if a9 = 1 then (ua9 : ℤ) else 0) * (if d = 9 then 1 else 0) := by
        by_cases h1 : d = 9 <;> by_cases h2 : a9 = 1 <;> simp [h1, h2]
      rw [ed9]; ring
    rw [hP, hZ]; dsimp only [stateExSum]; ring
  rw [hsplit, ← hin, ← hout, h09, h9sum, hm_eq]
  have hout_split : (∑ d : Fin 10, ((step h d : ℤ) - cor sd.H sd.L d.val) * WN d.val) =
      (∑ d : Fin 10, (hNext d : ℤ) * WN d.val) +
      (∑ d ∈ Finset.range 10, WN d * (-cor sd.H sd.L d)) := by
    rw [hs]
    have hcor_eq : (∑ d ∈ Finset.range 10, WN d * (-cor sd.H sd.L d)) =
        ∑ d : Fin 10, (-cor sd.H sd.L d.val) * WN d.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun d => WN d * (-cor sd.H sd.L d))]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hcor_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hout_split]
  have huH_le : (uH : ℤ) ≤ (uH : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if b - a = sd.H then 1 else 0)) := by
    nlinarith [Nat.cast_nonneg (α := ℤ) uH]
  have huL_le : (uL : ℤ) ≤ (uL : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
      (sd.ps.count (a, b) : ℤ) * (if b - a = sd.L then 1 else 0)) := by
    nlinarith [Nat.cast_nonneg (α := ℤ) uL]
  have hua9_le : (if a9 = 1 then (ua9 : ℤ) else 0) ≤ (if a9 = 1 then (ua9 : ℤ) else 0) * (h 9 : ℤ) := by
    by_cases h1 : a9 = 1
    · have hh9 : 0 < h 9 := by split_ifs at ha9 <;> omega
      have : (1 : ℤ) ≤ h 9 := by omega
      simp only [h1, ↓reduceIte]; nlinarith [Nat.cast_nonneg (α := ℤ) ua9]
    · simp [h1]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  dsimp only [WC, WN]
  linarith

-- Extra-mode sum bound for extraMode = 0, 1..8, 9
private def ExtraHyp {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2) (extraMode : Nat) : Prop :=
  if extraMode = 0 then True
  else if h : extraMode ≥ 1 ∧ extraMode ≤ 8 then
    h1 ⟨extraMode, by omega⟩ + 1 ≤ h0 ⟨extraMode, by omega⟩
  else if extraMode = 9 then
    (1 : ℤ) ≤
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 0 a b = false then (sd0.ps.count (a, b) : ℤ) else 0) +
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 1 a b = false then (sd1.ps.count (a, b) : ℤ) else 0) +
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 2 a b = false then (sd2.ps.count (a, b) : ℤ) else 0) +
      (sd0.z : ℤ) + (sd1.z : ℤ) + (sd2.z : ℤ)
  else False

private theorem extra_sum_le {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (extraMode uEx : Nat) (hex : ExtraHyp sd0 sd1 sd2 extraMode) :
    stateExSum sd0 0 extraMode (uEx : ℤ) +
    stateExSum sd1 1 extraMode (uEx : ℤ) +
    stateExSum sd2 2 extraMode (uEx : ℤ) ≤
    -(if extraMode ≠ 0 then (uEx : ℤ) else 0) := by
  by_cases h0m : extraMode = 0
  · subst h0m
    have hz : ∀ (h : Hist) (sd : StateData n h) st, stateExSum sd st 0 (uEx : ℤ) = 0 := by
      intro h sd st; simp [stateExSum, stateExP, stateExZ]
    rw [hz h0 sd0 0, hz h1 sd1 1, hz h2 sd2 2]; simp
  · by_cases h18 : extraMode ≥ 1 ∧ extraMode ≤ 8
    · unfold ExtraHyp at hex; rw [if_neg h0m, dif_pos h18] at hex
      have h0e : stateExSum sd0 0 extraMode (uEx : ℤ) = -(uEx : ℤ) * (h0 ⟨extraMode, by omega⟩ : ℤ) := by
        have hin := sd0.sum_in_weighted (fun d => if d = extraMode then -(uEx : ℤ) else 0)
        have hL : (∑ d : Fin 10, (h0 d : ℤ) * (if d.val = extraMode then -(uEx : ℤ) else 0)) =
            -(uEx : ℤ) * (h0 ⟨extraMode, by omega⟩ : ℤ) := by
          rw [Finset.sum_eq_single ⟨extraMode, by omega⟩]
          · simp; ring
          · intro d _ hne
            have : d.val ≠ extraMode := fun e => hne (Fin.ext e)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL] at hin; rw [hin]; dsimp only [stateExSum]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [stateExP]; simp only [h18.1, h18.2, show (0 : ℕ) ≠ 1 by decide, and_false,
            and_true, ↓reduceIte, zero_sub]
          by_cases ha : a = extraMode <;> by_cases hb : b = extraMode <;> (simp only [ha, hb, ↓reduceIte]; try ring)
        · refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [stateExZ]; simp only [h18.1, h18.2, show (0 : ℕ) ≠ 1 by decide, and_false,
            false_and, ↓reduceIte, zero_sub, show extraMode ≠ 9 by omega]
          by_cases hd : d = extraMode <;> simp [hd]
      have h1e : stateExSum sd1 1 extraMode (uEx : ℤ) = (uEx : ℤ) * (h1 ⟨extraMode, by omega⟩ : ℤ) := by
        have hin := sd1.sum_in_weighted (fun d => if d = extraMode then (uEx : ℤ) else 0)
        have hL : (∑ d : Fin 10, (h1 d : ℤ) * (if d.val = extraMode then (uEx : ℤ) else 0)) =
            (uEx : ℤ) * (h1 ⟨extraMode, by omega⟩ : ℤ) := by
          rw [Finset.sum_eq_single ⟨extraMode, by omega⟩]
          · simp; ring
          · intro d _ hne
            have : d.val ≠ extraMode := fun e => hne (Fin.ext e)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL] at hin; rw [hin]; dsimp only [stateExSum]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [stateExP]; simp only [h18.1, h18.2, show (1 : ℕ) ≠ 0 by decide, and_false,
            and_true, ↓reduceIte, sub_zero, show extraMode ≠ 9 by omega, false_and]
        · refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [stateExZ]; simp only [h18.1, h18.2, show (1 : ℕ) ≠ 0 by decide, and_false,
            false_and, ↓reduceIte, sub_zero, show extraMode ≠ 9 by omega]
          by_cases hd : d = extraMode <;> simp [hd]
      have h2e : stateExSum sd2 2 extraMode (uEx : ℤ) = 0 := by
        dsimp only [stateExSum, stateExP, stateExZ]
        simp [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show extraMode ≠ 9 by omega]
      rw [h0e, h1e, h2e]
      simp only [h0m, ne_eq, not_false_eq_true, ↓reduceIte]
      have hdiff : (1 : ℤ) ≤ (h0 ⟨extraMode, by omega⟩ : ℤ) - (h1 ⟨extraMode, by omega⟩ : ℤ) := by omega
      nlinarith [Nat.cast_nonneg (α := ℤ) uEx]
    · by_cases h9m : extraMode = 9
      · subst h9m
        simp only [ExtraHyp, show (9 : ℕ) ≠ 0 by decide, show ¬(9 ≥ 1 ∧ 9 ≤ 8) by decide,
          ↓reduceIte, ↓reduceDIte] at hex
        have hst : ∀ (h : Hist) (sd : StateData n h) st,
            stateExSum sd st 9 (uEx : ℤ) =
            -(uEx : ℤ) * ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
              if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0) + (sd.z : ℤ)) := by
          intro h sd st
          have hz_sum := sum_z_weighted sd.z sd.c sd.hc (fun _ => -(uEx : ℤ))
          dsimp only [stateExSum]
          have hZ : (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
              stateExZ st 9 d (uEx : ℤ)) = -(uEx : ℤ) * (sd.z : ℤ) := by
            have : (∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) *
                stateExZ st 9 d (uEx : ℤ)) =
                ∑ d ∈ Finset.range 10, ((if d = sd.c then sd.z else 0 : ℕ) : ℤ) * (-(uEx : ℤ)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp [stateExZ]
            rw [this, hz_sum]; ring
          have hP : (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
              (sd.ps.count (a, b) : ℤ) * stateExP st 9 a b (uEx : ℤ)) =
              -(uEx : ℤ) * (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
                if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp only [stateExP]
            cases isAllowedS2 st a b <;> (simp; try ring)
          rw [hP, hZ]; ring
        rw [hst h0 sd0 0, hst h1 sd1 1, hst h2 sd2 2]
        simp only [ne_eq, show (9 : ℕ) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]
        nlinarith [Nat.cast_nonneg (α := ℤ) uEx]
      · simp [ExtraHyp, h0m, h18, h9m] at hex

private theorem checkLeaf3N_sound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    {a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode : Nat}
    {c0 c1 c2 : List (Bool × Nat × Nat)} {D : Dual3N}
    (ha0_0 : a0_0 = h0 0) (ha0_1 : a0_1 = h1 0) (ha0_2 : a0_2 = h2 0)
    (ha9_0 : a9_0 = if 0 < h0 9 then 1 else 0)
    (ha9_1 : a9_1 = if 0 < h1 9 then 1 else 0)
    (ha9_2 : a9_2 = if 0 < h2 9 then 1 else 0)
    (hm0 : sd0.ps.count (0, 9) = if sd0.H = 9 then 1 else 0)
    (hm1 : sd1.ps.count (0, 9) = if sd1.H = 9 then 1 else 0)
    (hm2 : sd2.ps.count (0, 9) = if sd2.H = 9 then 1 else 0)
    (hc0 : CutSat sd0.ps sd0.z sd0.c c0)
    (hc1 : CutSat sd1.ps sd1.z sd1.c c1)
    (hc2 : CutSat sd2.ps sd2.z sd2.c c2)
    (hinv : Dual3Inv sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a9_0 a9_1 a9_2 extraMode D)
    (hex : ExtraHyp sd0 sd1 sd2 extraMode)
    (hchk : checkLeaf3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode c0 c1 c2 D = true) :
    False := by
  simp only [checkLeaf3N, Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, if_false_eq_true, not_eq_false_iff, not_or, not_le] at hchk
  obtain ⟨⟨hok, hlt⟩, ⟨hc0_ok, hc1_ok⟩, hc2_ok⟩ := hchk
  have hnn0 := checkState3N_nonneg sd0 ha0_0 ha9_0 hc0 hc0_ok
  have hnn1 := checkState3N_nonneg sd1 ha0_1 ha9_1 hc1 hc1_ok
  have hnn2 := checkState3N_nonneg sd2 ha0_2 ha9_2 hc2 hc2_ok
  have hle0 := state_sum_le sd0 (st := 0) (extraMode := extraMode) (yCur := D.y0) (yNext := D.y1)
    (mVal := D.m0) (uH := D.uH0) (uL := D.uL0) (ua9 := D.ua9_0) (uEx := D.uEx) hs0 ha9_0 hm0
  have hle1 := state_sum_le sd1 (st := 1) (extraMode := extraMode) (yCur := D.y1) (yNext := D.y2)
    (mVal := D.m1) (uH := D.uH1) (uL := D.uL1) (ua9 := D.ua9_1) (uEx := D.uEx) hs1 ha9_1 hm1
  have hle2 := state_sum_le sd2 (st := 2) (extraMode := extraMode) (yCur := D.y2) (yNext := D.y0)
    (mVal := D.m2) (uH := D.uH2) (uL := D.uL2) (ua9 := D.ua9_2) (uEx := D.uEx) hs2 ha9_2 hm2
  have hex_le := extra_sum_le sd0 sd1 sd2 extraMode D.uEx hex
  have hrhs := hinv hok
  linarith

private theorem evalTree3N_sound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    {a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode : Nat}
    (ha0_0 : a0_0 = h0 0) (ha0_1 : a0_1 = h1 0) (ha0_2 : a0_2 = h2 0)
    (ha9_0 : a9_0 = if 0 < h0 9 then 1 else 0)
    (ha9_1 : a9_1 = if 0 < h1 9 then 1 else 0)
    (ha9_2 : a9_2 = if 0 < h2 9 then 1 else 0)
    (hm0 : sd0.ps.count (0, 9) = if sd0.H = 9 then 1 else 0)
    (hm1 : sd1.ps.count (0, 9) = if sd1.H = 9 then 1 else 0)
    (hm2 : sd2.ps.count (0, 9) = if sd2.H = 9 then 1 else 0)
    (hex : ExtraHyp sd0 sd1 sd2 extraMode) :
    ∀ fuel c0 c1 c2 s s',
      CutSat sd0.ps sd0.z sd0.c c0 →
      CutSat sd1.ps sd1.z sd1.c c1 →
      CutSat sd2.ps sd2.z sd2.c c2 →
      evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode
        fuel c0 c1 c2 s = some s' → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [evalTree3N] at h
  | succ fuel ih =>
    intro c0 c1 c2 s s' hc0 hc1 hc2 hev
    simp only [evalTree3N] at hev
    by_cases htag0 : (s.next).1 == 0
    · simp only [htag0] at hev
      by_cases hchk : checkLeaf3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2
          extraMode c0 c1 c2 (readLeaf3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a9_0 a9_1 a9_2 extraMode (s.next).2).1 = true
      · exact checkLeaf3N_sound sd0 sd1 sd2 hs0 hs1 hs2 ha0_0 ha0_1 ha0_2 ha9_0 ha9_1 ha9_2
          hm0 hm1 hm2 hc0 hc1 hc2 (readLeaf3N_inv _ _ _ _ _ _ _ _ _ _ _) hex hchk
      · simp [hchk] at hev
    · simp only [htag0] at hev
      have hlt := cutAB_lt (((s.next).2).next).1
      by_cases htag1 : (s.next).1 == 1
      · simp only [htag1, ↓reduceIte] at hev
        cases hL : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel
            ((true, (cutAB (((s.next).2).next).1).1, (cutAB (((s.next).2).next).1).2) :: c0) c1 c2 (((s.next).2).next).2 with
        | none => rw [hL] at hev; simp at hev
        | some s3 =>
          rw [hL] at hev
          rcases sortedPairs_cut sd0.hsp _ _ hlt with ⟨hLp, hLz⟩ | ⟨hRp, hRz⟩
          · exact ih _ _ _ _ _ (show CutSat sd0.ps sd0.z sd0.c ((true, _, _) :: c0) from ⟨hLp, hLz, hc0⟩) hc1 hc2 hL
          · exact ih _ _ _ _ _ (show CutSat sd0.ps sd0.z sd0.c ((false, _, _) :: c0) from ⟨hRp, hRz, hc0⟩) hc1 hc2 hev
      · simp only [htag1] at hev
        by_cases htag2 : (s.next).1 == 2
        · simp only [htag2, ↓reduceIte] at hev
          cases hL : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel
              c0 ((true, (cutAB (((s.next).2).next).1).1, (cutAB (((s.next).2).next).1).2) :: c1) c2 (((s.next).2).next).2 with
          | none => rw [hL] at hev; simp at hev
          | some s3 =>
            rw [hL] at hev
            rcases sortedPairs_cut sd1.hsp _ _ hlt with ⟨hLp, hLz⟩ | ⟨hRp, hRz⟩
            · exact ih _ _ _ _ _ hc0 (show CutSat sd1.ps sd1.z sd1.c ((true, _, _) :: c1) from ⟨hLp, hLz, hc1⟩) hc2 hL
            · exact ih _ _ _ _ _ hc0 (show CutSat sd1.ps sd1.z sd1.c ((false, _, _) :: c1) from ⟨hRp, hRz, hc1⟩) hc2 hev
        · simp only [htag2] at hev
          cases hL : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 extraMode fuel
              c0 c1 ((true, (cutAB (((s.next).2).next).1).1, (cutAB (((s.next).2).next).1).2) :: c2) (((s.next).2).next).2 with
          | none => rw [hL] at hev; simp at hev
          | some s3 =>
            rw [hL] at hev
            rcases sortedPairs_cut sd2.hsp _ _ hlt with ⟨hLp, hLz⟩ | ⟨hRp, hRz⟩
            · exact ih _ _ _ _ _ hc0 hc1 (show CutSat sd2.ps sd2.z sd2.c ((true, _, _) :: c2) from ⟨hLp, hLz, hc2⟩) hL
            · exact ih _ _ _ _ _ hc0 hc1 (show CutSat sd2.ps sd2.z sd2.c ((false, _, _) :: c2) from ⟨hRp, hRz, hc2⟩) hev

private theorem checkS2OneN_sound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    {a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 : Nat} {ws : List Nat}
    (ha0_0_le : h0 0 ≤ 1) (ha0_1_le : h1 0 ≤ 1) (ha0_2_le : h2 0 ≤ 1)
    (ha0_0 : a0_0 = h0 0) (ha0_1 : a0_1 = h1 0) (ha0_2 : a0_2 = h2 0)
    (ha9_0 : a9_0 = if 0 < h0 9 then 1 else 0)
    (ha9_1 : a9_1 = if 0 < h1 9 then 1 else 0)
    (ha9_2 : a9_2 = if 0 < h2 9 then 1 else 0)
    (hm0 : sd0.ps.count (0, 9) = if sd0.H = 9 then 1 else 0)
    (hm1 : sd1.ps.count (0, 9) = if sd1.H = 9 then 1 else 0)
    (hm2 : sd2.ps.count (0, 9) = if sd2.H = 9 then 1 else 0)
    (hkey : s2HeaderKey ws = s2Key sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2)
    (hchk : checkS2OneN ws = true) : False := by
  unfold checkS2OneN at hchk
  unfold s2HeaderKey at hkey
  dsimp only at hchk hkey
  split_ifs at hchk with hbnd
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := s2Key_inj hkey
      hbnd.1.1.1.1.1.1.1.1.1.1.1 hbnd.1.1.1.1.1.1.1.1.1.1.2 hbnd.1.1.1.1.1.1.1.1.1.2
      hbnd.1.1.1.1.1.1.1.1.2 hbnd.1.1.1.1.1.1.1.2 hbnd.1.1.1.1.1.1.2
      hbnd.1.1.1.1.1.2 hbnd.1.1.1.1.2 hbnd.1.1.1.2 hbnd.1.1.2 hbnd.1.2 hbnd.2
      (by have := sd0.hH; omega) (by have := sd0.hH; have := sd0.hL; omega)
      (by have := sd1.hH; omega) (by have := sd1.hH; have := sd1.hL; omega)
      (by have := sd2.hH; omega) (by have := sd2.hH; have := sd2.hL; omega)
      (by omega) (by omega) (by omega)
      (by split_ifs at ha9_0 <;> omega) (by split_ifs at ha9_1 <;> omega) (by split_ifs at ha9_2 <;> omega)
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at hchk
    cases hev : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 0 500 [] [] [] _ with
    | none => rw [hev] at hchk; simp at hchk
    | some s' =>
      exact evalTree3N_sound sd0 sd1 sd2 hs0 hs1 hs2 ha0_0 ha0_1 ha0_2 ha9_0 ha9_1 ha9_2
        hm0 hm1 hm2 (by simp [ExtraHyp]) 500 [] [] [] _ s' trivial trivial trivial hev

private theorem checkSurv1OneN_sound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (hH0 : sd0.H = 6) (hL0 : sd0.L = 2) (hH1 : sd1.H = 6) (hL1 : sd1.L = 2)
    (hH2 : sd2.H = 6) (hL2 : sd2.L = 2)
    (ha0_0 : h0 0 = 0) (ha0_1 : h1 0 = 0) (ha0_2 : h2 0 = 0)
    (ha9_0 : h0 9 = 0) (ha9_1 : h1 9 = 0) (ha9_2 : h2 9 = 0)
    (hm0 : sd0.ps.count (0, 9) = 0) (hm1 : sd1.ps.count (0, 9) = 0) (hm2 : sd2.ps.count (0, 9) = 0)
    {d : Nat} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (ws : List Nat)
    (hchk : checkSurv1OneN d ws = true) :
    h0 ⟨d, by omega⟩ ≤ h1 ⟨d, by omega⟩ := by
  by_contra hgt
  have hex : ExtraHyp sd0 sd1 sd2 d := by
    simp only [ExtraHyp, show d ≠ 0 by omega, hd1, hd8, and_self, ↓reduceIte, ↓reduceDIte]; omega
  unfold checkSurv1OneN at hchk
  dsimp only at hchk
  by_cases hde : (((⟨0, 0, ws⟩ : WStream).next).1 == d) = true
  · simp only [hde, ↓reduceIte] at hchk
    cases hev : evalTree3N 6 2 6 2 6 2 0 0 0 0 0 0 d 500 [] [] [] ((⟨0, 0, ws⟩ : WStream).next).2 with
    | none => rw [hev] at hchk; simp at hchk
    | some s' =>
      have hev' : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L 0 0 0 0 0 0 d 500 [] [] []
          ((⟨0, 0, ws⟩ : WStream).next).2 = some s' := by
        rw [hH0, hL0, hH1, hL1, hH2, hL2]; exact hev
      exact evalTree3N_sound sd0 sd1 sd2 hs0 hs1 hs2 ha0_0.symm ha0_1.symm ha0_2.symm
        (by simp [ha9_0]) (by simp [ha9_1]) (by simp [ha9_2])
        (by rw [hH0]; simpa using hm0) (by rw [hH1]; simpa using hm1) (by rw [hH2]; simpa using hm2)
        hex 500 [] [] [] _ s' trivial trivial trivial hev'
  · simp [hde] at hchk

private theorem checkSurv2OneN_sound {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (hH0 : sd0.H = 6) (hL0 : sd0.L = 1) (hH1 : sd1.H = 8) (hL1 : sd1.L = 1)
    (hH2 : sd2.H = 8) (hL2 : sd2.L = 3)
    (ha0_0 : h0 0 = 0) (ha0_1 : h1 0 = 1) (ha0_2 : h2 0 = 1)
    (ha9_0 : h0 9 = 0) (ha9_1 : h1 9 = 0) (ha9_2 : h2 9 = 0)
    (hm0 : sd0.ps.count (0, 9) = 0) (hm1 : sd1.ps.count (0, 9) = 0) (hm2 : sd2.ps.count (0, 9) = 0)
    (ws : List Nat) (hchk : checkSurv2OneN ws = true) :
    (∀ a < 10, ∀ b, a < b → b < 10 → isAllowedS2 0 a b = false → sd0.ps.count (a, b) = 0) ∧
    (∀ a < 10, ∀ b, a < b → b < 10 → isAllowedS2 1 a b = false → sd1.ps.count (a, b) = 0) ∧
    (∀ a < 10, ∀ b, a < b → b < 10 → isAllowedS2 2 a b = false → sd2.ps.count (a, b) = 0) ∧
    sd0.z = 0 ∧ sd1.z = 0 ∧ sd2.z = 0 := by
  have hsum0 :
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 0 a b = false then (sd0.ps.count (a, b) : ℤ) else 0) +
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 1 a b = false then (sd1.ps.count (a, b) : ℤ) else 0) +
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 2 a b = false then (sd2.ps.count (a, b) : ℤ) else 0) +
      (sd0.z : ℤ) + (sd1.z : ℤ) + (sd2.z : ℤ) = 0 := by
    have hnn : ∀ (h : Hist) (sd : StateData n h) st,
        0 ≤ ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
          if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0 := by
      intro h sd st
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · positivity
      · positivity
    by_contra hne
    have hge1 : (1 : ℤ) ≤
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 0 a b = false then (sd0.ps.count (a, b) : ℤ) else 0) +
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 1 a b = false then (sd1.ps.count (a, b) : ℤ) else 0) +
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 2 a b = false then (sd2.ps.count (a, b) : ℤ) else 0) +
        (sd0.z : ℤ) + (sd1.z : ℤ) + (sd2.z : ℤ) := by
      have := hnn h0 sd0 0; have := hnn h1 sd1 1; have := hnn h2 sd2 2; omega
    have hex : ExtraHyp sd0 sd1 sd2 9 := by
      simp only [ExtraHyp, show (9 : ℕ) ≠ 0 by decide, show ¬(9 ≥ 1 ∧ 9 ≤ 8) by decide,
        ↓reduceIte, ↓reduceDIte]
      exact hge1
    unfold checkSurv2OneN at hchk
    cases hev : evalTree3N 6 1 8 1 8 3 0 1 1 0 0 0 9 500 [] [] [] ⟨0, 0, ws⟩ with
    | none => rw [hev] at hchk; simp at hchk
    | some s' =>
      have hev' : evalTree3N sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L 0 1 1 0 0 0 9 500 [] [] [] ⟨0, 0, ws⟩ = some s' := by
        rw [hH0, hL0, hH1, hL1, hH2, hL2]; exact hev
      exact evalTree3N_sound sd0 sd1 sd2 hs0 hs1 hs2 ha0_0.symm ha0_1.symm ha0_2.symm
        (by simp [ha9_0]) (by simp [ha9_1]) (by simp [ha9_2])
        (by rw [hH0]; simpa using hm0) (by rw [hH1]; simpa using hm1) (by rw [hH2]; simpa using hm2)
        hex 500 [] [] [] _ s' trivial trivial trivial hev'
  have hnn : ∀ (h : Hist) (sd : StateData n h) st,
      0 ≤ ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0 := by
    intro h sd st
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs <;> positivity
  have h0s := hnn h0 sd0 0; have h1s := hnn h1 sd1 1; have h2s := hnn h2 sd2 2
  have hz0 : sd0.z = 0 := by omega
  have hz1 : sd1.z = 0 := by omega
  have hz2 : sd2.z = 0 := by omega
  have extract_zero : ∀ (h : Hist) (sd : StateData n h) st,
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.Ioo a 10,
        if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0) = 0 →
      ∀ a < 10, ∀ b, a < b → b < 10 → isAllowedS2 st a b = false → sd.ps.count (a, b) = 0 := by
    intro h sd st hs a ha b hab hb hdis
    have h1 : (∑ b ∈ Finset.Ioo a 10,
        if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0) = 0 := by
      have hge := Finset.single_le_sum
        (f := fun a' => ∑ b ∈ Finset.Ioo a' 10, if isAllowedS2 st a' b = false then (sd.ps.count (a', b) : ℤ) else 0)
        (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> positivity)
        (Finset.mem_range.mpr ha)
      have hnn' : 0 ≤ ∑ b ∈ Finset.Ioo a 10, if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0 :=
        Finset.sum_nonneg fun b' _ => by split_ifs <;> positivity
      omega
    have h2 : (if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0) = 0 := by
      have hge := Finset.single_le_sum
        (f := fun b' => if isAllowedS2 st a b' = false then (sd.ps.count (a, b') : ℤ) else 0)
        (fun b' _ => by split_ifs <;> positivity)
        (Finset.mem_Ioo.mpr ⟨hab, hb⟩)
      have hnn' : 0 ≤ if isAllowedS2 st a b = false then (sd.ps.count (a, b) : ℤ) else 0 := by
        rw [if_pos hdis]; positivity
      omega
    simp only [hdis, ↓reduceIte, Nat.cast_eq_zero] at h2
    exact h2
  exact ⟨extract_zero h0 sd0 0 (by omega), extract_zero h1 sd1 1 (by omega),
         extract_zero h2 sd2 2 (by omega), hz0, hz1, hz2⟩

-- === Section 10: Survivor 1 & Survivor 2 Conclusions ===

private theorem surv1_absurd {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (hne : step h0 ≠ h0)
    (hH0 : sd0.H = 6) (hL0 : sd0.L = 2) (hH1 : sd1.H = 6) (hL1 : sd1.L = 2)
    (hH2 : sd2.H = 6) (hL2 : sd2.L = 2)
    (ha0_0 : h0 0 = 0) (ha0_1 : h1 0 = 0) (ha0_2 : h2 0 = 0)
    (ha9_0 : h0 9 = 0) (ha9_1 : h1 9 = 0) (ha9_2 : h2 9 = 0)
    (hm0 : sd0.ps.count (0, 9) = 0) (hm1 : sd1.ps.count (0, 9) = 0) (hm2 : sd2.ps.count (0, 9) = 0)
    (hcert : ∀ d, 1 ≤ d → d ≤ 8 → ∃ ws, checkSurv1OneN d ws = true) : False := by
  have hle : ∀ i : Fin 10, h0 i ≤ h1 i := by
    intro i
    by_cases h0i : i.val = 0
    · have : i = 0 := Fin.ext h0i; subst this; omega
    · by_cases h9i : i.val = 9
      · have : i = 9 := Fin.ext h9i; subst this; omega
      · obtain ⟨ws, hws⟩ := hcert i.val (by omega) (by omega)
        exact checkSurv1OneN_sound sd0 sd1 sd2 hs0 hs1 hs2 hH0 hL0 hH1 hL1 hH2 hL2
          ha0_0 ha0_1 ha0_2 ha9_0 ha9_1 ha9_2 hm0 hm1 hm2 (by omega) (by omega) ws hws
  have hsum_eq : ∑ i : Fin 10, h0 i = ∑ i : Fin 10, h1 i := sd0.hsum.trans sd1.hsum.symm
  have heq : h0 = h1 := by
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := h0) (g := h1)
      (fun i _ => hle i)).mp hsum_eq
    ext i; exact hall i (Finset.mem_univ i)
  exact hne (hs0.trans heq.symm)

private theorem surv2_gives_phases {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (hH0 : sd0.H = 6) (hL0 : sd0.L = 1) (hH1 : sd1.H = 8) (hL1 : sd1.L = 1)
    (hH2 : sd2.H = 8) (hL2 : sd2.L = 3)
    (ha0_0 : h0 0 = 0) (ha0_1 : h1 0 = 1) (ha0_2 : h2 0 = 1)
    (ha9_0 : h0 9 = 0) (ha9_1 : h1 9 = 0) (ha9_2 : h2 9 = 0)
    (hm0 : sd0.ps.count (0, 9) = 0) (hm1 : sd1.ps.count (0, 9) = 0) (hm2 : sd2.ps.count (0, 9) = 0)
    (ws : List Nat) (hws : checkSurv2OneN ws = true) :
    ∃ a b c : ℕ, 8 + 2 * (a + b + c) = n ∧
      h0 = phase3 a b c ∧ h1 = phase1 a b c ∧ h2 = phase2 a b c := by
  obtain ⟨hdis0, hdis1, hdis2, hz0, hz1, hz2⟩ :=
    checkSurv2OneN_sound sd0 sd1 sd2 hs0 hs1 hs2 hH0 hL0 hH1 hL1 hH2 hL2
      ha0_0 ha0_1 ha0_2 ha9_0 ha9_1 ha9_2 hm0 hm1 hm2 ws hws
  have simp_in : ∀ (h : Hist) (sd : StateData n h) (d : Fin 10), sd.z = 0 →
      h d = (∑ b ∈ Finset.Ioo d.val 10, sd.ps.count (d.val, b)) +
            (∑ a ∈ Finset.range d.val, sd.ps.count (a, d.val)) := by
    intro h sd d hz; have := sd.h_eq d; simp [hz] at this; exact this
  -- Evaluate the exact 10 digit counts for h0, h1, h2 from allowed pairs!
  have z0 : ∀ a b, a < b → b < 10 → isAllowedS2 0 a b = false → sd0.ps.count (a, b) = 0 :=
    fun a b h1 h2 h3 => hdis0 a (by omega) b h1 h2 h3
  have z1 : ∀ a b, a < b → b < 10 → isAllowedS2 1 a b = false → sd1.ps.count (a, b) = 0 :=
    fun a b h1 h2 h3 => hdis1 a (by omega) b h1 h2 h3
  have z2 : ∀ a b, a < b → b < 10 → isAllowedS2 2 a b = false → sd2.ps.count (a, b) = 0 :=
    fun a b h1 h2 h3 => hdis2 a (by omega) b h1 h2 h3
  -- Expand Finset sums explicitly over the tiny sets (0..9)
  have fin_ioo : ∀ (k : ℕ) (f : ℕ → ℕ),
      ∑ b ∈ Finset.Ioo k 10, f b = ∑ b ∈ Finset.range 10, if k < b then f b else 0 := by
    intro k f
    rw [← Finset.sum_filter]
    congr 1; ext b; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; omega
  -- Helper: expand h0, h1, h2 in terms of the 15 allowed variables
  set p0_26 := sd0.ps.count (2, 6)
  set p0_27 := sd0.ps.count (2, 7)
  set p0_28 := sd0.ps.count (2, 8)
  set p0_36 := sd0.ps.count (3, 6)
  set p0_45 := sd0.ps.count (4, 5)
  set p1_08 := sd1.ps.count (0, 8)
  set p1_18 := sd1.ps.count (1, 8)
  set p1_36 := sd1.ps.count (3, 6)
  set p1_45 := sd1.ps.count (4, 5)
  set p1_46 := sd1.ps.count (4, 6)
  set p2_08 := sd2.ps.count (0, 8)
  set p2_18 := sd2.ps.count (1, 8)
  set p2_27 := sd2.ps.count (2, 7)
  set p2_28 := sd2.ps.count (2, 8)
  set p2_36 := sd2.ps.count (3, 6)
  -- Filter Finset sums down to ONLY the allowed pairs using cleanSum (zero infinite simp!)
  have cleanSum : ∀ (f : ℕ × ℕ → ℕ) (st : ℕ),
      (∀ a b, a < b → b < 10 → isAllowedS2 st a b = false → f (a, b) = 0) →
      ∀ (S : Finset ℕ) (g : ℕ → ℕ × ℕ),
      (∀ x ∈ S, (g x).1 < (g x).2 ∧ (g x).2 < 10) →
      ∑ x ∈ S, f (g x) = ∑ x ∈ S.filter (fun x => isAllowedS2 st (g x).1 (g x).2), f (g x) := by
    intro f st hf S g hg
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => isAllowedS2 st (g x).1 (g x).2 = true)]
    have hz : ∑ x ∈ S.filter (fun x => ¬isAllowedS2 st (g x).1 (g x).2 = true), f (g x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx
      have hleg := hg x hxS
      have hfalse : isAllowedS2 st (g x).1 (g x).2 = false := by
        cases h' : isAllowedS2 st (g x).1 (g x).2 <;> simp_all
      exact hf _ _ hleg.1 hleg.2 hfalse
    omega
  -- Express h0, h1, h2 cleanly using cleanSum!
  have in_clean : ∀ (h : Hist) (sd : StateData n h) (st : ℕ)
      (hzf : ∀ a b, a < b → b < 10 → isAllowedS2 st a b = false → sd.ps.count (a, b) = 0),
      sd.z = 0 → ∀ (k : ℕ) (hk : k < 10),
      h ⟨k, hk⟩ = (∑ b ∈ (Finset.Ioo k 10).filter (fun b => isAllowedS2 st k b), sd.ps.count (k, b)) +
                  (∑ a ∈ (Finset.range k).filter (fun a => isAllowedS2 st a k), sd.ps.count (a, k)) := by
    intro h sd st hzf hz k hk
    have t := simp_in h sd ⟨k, hk⟩ hz
    rw [cleanSum (fun p => sd.ps.count p) st hzf (Finset.Ioo k 10) (fun b => (k, b)) (fun b hb => Finset.mem_Ioo.mp hb),
        cleanSum (fun p => sd.ps.count p) st hzf (Finset.range k) (fun a => (a, k)) (fun a ha => ⟨Finset.mem_range.mp ha, hk⟩)] at t
    exact t
  have h0_vals : h0 1 = 0 ∧ h0 2 = p0_26 + p0_27 + p0_28 ∧ h0 3 = p0_36 ∧ h0 4 = p0_45 ∧
      h0 5 = p0_45 ∧ h0 6 = p0_26 + p0_36 ∧ h0 7 = p0_27 ∧ h0 8 = p0_28 := by
    have e := in_clean h0 sd0 0 z0 hz0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 1 (by decide)
      have hf1 : (Finset.Ioo 1 10).filter (fun b => isAllowedS2 0 1 b) = ∅ := by decide
      have hf2 : (Finset.range 1).filter (fun a => isAllowedS2 0 a 1) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; exact t
    · have t := e 2 (by decide)
      have hf1 : (Finset.Ioo 2 10).filter (fun b => isAllowedS2 0 2 b) = {6, 7, 8} := by decide
      have hf2 : (Finset.range 2).filter (fun a => isAllowedS2 0 a 2) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h0 2 = _ at t; omega
    · have t := e 3 (by decide)
      have hf1 : (Finset.Ioo 3 10).filter (fun b => isAllowedS2 0 3 b) = {6} := by decide
      have hf2 : (Finset.range 3).filter (fun a => isAllowedS2 0 a 3) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h0 3 = _ at t; omega
    · have t := e 4 (by decide)
      have hf1 : (Finset.Ioo 4 10).filter (fun b => isAllowedS2 0 4 b) = {5} := by decide
      have hf2 : (Finset.range 4).filter (fun a => isAllowedS2 0 a 4) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h0 4 = _ at t; omega
    · have t := e 5 (by decide)
      have hf1 : (Finset.Ioo 5 10).filter (fun b => isAllowedS2 0 5 b) = ∅ := by decide
      have hf2 : (Finset.range 5).filter (fun a => isAllowedS2 0 a 5) = {4} := by decide
      rw [hf1, hf2] at t; simp at t; change h0 5 = _ at t; omega
    · have t := e 6 (by decide)
      have hf1 : (Finset.Ioo 6 10).filter (fun b => isAllowedS2 0 6 b) = ∅ := by decide
      have hf2 : (Finset.range 6).filter (fun a => isAllowedS2 0 a 6) = {2, 3} := by decide
      rw [hf1, hf2] at t; simp at t; change h0 6 = _ at t; omega
    · have t := e 7 (by decide)
      have hf1 : (Finset.Ioo 7 10).filter (fun b => isAllowedS2 0 7 b) = ∅ := by decide
      have hf2 : (Finset.range 7).filter (fun a => isAllowedS2 0 a 7) = {2} := by decide
      rw [hf1, hf2] at t; simp at t; change h0 7 = _ at t; omega
    · have t := e 8 (by decide)
      have hf1 : (Finset.Ioo 8 10).filter (fun b => isAllowedS2 0 8 b) = ∅ := by decide
      have hf2 : (Finset.range 8).filter (fun a => isAllowedS2 0 a 8) = {2} := by decide
      rw [hf1, hf2] at t; simp at t; change h0 8 = _ at t; omega
  have h1_vals : h1 0 = p1_08 ∧ h1 1 = p1_18 ∧ h1 2 = 0 ∧ h1 3 = p1_36 ∧
      h1 4 = p1_45 + p1_46 ∧ h1 5 = p1_45 ∧ h1 6 = p1_36 + p1_46 ∧ h1 7 = 0 ∧
      h1 8 = p1_08 + p1_18 := by
    have e := in_clean h1 sd1 1 z1 hz1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 0 (by decide)
      have hf1 : (Finset.Ioo 0 10).filter (fun b => isAllowedS2 1 0 b) = {8} := by decide
      rw [hf1] at t; simp at t; change h1 0 = _ at t; omega
    · have t := e 1 (by decide)
      have hf1 : (Finset.Ioo 1 10).filter (fun b => isAllowedS2 1 1 b) = {8} := by decide
      have hf2 : (Finset.range 1).filter (fun a => isAllowedS2 1 a 1) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h1 1 = _ at t; omega
    · have t := e 2 (by decide)
      have hf1 : (Finset.Ioo 2 10).filter (fun b => isAllowedS2 1 2 b) = ∅ := by decide
      have hf2 : (Finset.range 2).filter (fun a => isAllowedS2 1 a 2) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h1 2 = _ at t; omega
    · have t := e 3 (by decide)
      have hf1 : (Finset.Ioo 3 10).filter (fun b => isAllowedS2 1 3 b) = {6} := by decide
      have hf2 : (Finset.range 3).filter (fun a => isAllowedS2 1 a 3) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h1 3 = _ at t; omega
    · have t := e 4 (by decide)
      have hf1 : (Finset.Ioo 4 10).filter (fun b => isAllowedS2 1 4 b) = {5, 6} := by decide
      have hf2 : (Finset.range 4).filter (fun a => isAllowedS2 1 a 4) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h1 4 = _ at t; omega
    · have t := e 5 (by decide)
      have hf1 : (Finset.Ioo 5 10).filter (fun b => isAllowedS2 1 5 b) = ∅ := by decide
      have hf2 : (Finset.range 5).filter (fun a => isAllowedS2 1 a 5) = {4} := by decide
      rw [hf1, hf2] at t; simp at t; change h1 5 = _ at t; omega
    · have t := e 6 (by decide)
      have hf1 : (Finset.Ioo 6 10).filter (fun b => isAllowedS2 1 6 b) = ∅ := by decide
      have hf2 : (Finset.range 6).filter (fun a => isAllowedS2 1 a 6) = {3, 4} := by decide
      rw [hf1, hf2] at t; simp at t; change h1 6 = _ at t; omega
    · have t := e 7 (by decide)
      have hf1 : (Finset.Ioo 7 10).filter (fun b => isAllowedS2 1 7 b) = ∅ := by decide
      have hf2 : (Finset.range 7).filter (fun a => isAllowedS2 1 a 7) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h1 7 = _ at t; omega
    · have t := e 8 (by decide)
      have hf1 : (Finset.Ioo 8 10).filter (fun b => isAllowedS2 1 8 b) = ∅ := by decide
      have hf2 : (Finset.range 8).filter (fun a => isAllowedS2 1 a 8) = {0, 1} := by decide
      rw [hf1, hf2] at t; simp at t; change h1 8 = _ at t; omega
  have h2_vals : h2 0 = p2_08 ∧ h2 1 = p2_18 ∧ h2 2 = p2_27 + p2_28 ∧ h2 3 = p2_36 ∧
      h2 4 = 0 ∧ h2 5 = 0 ∧ h2 6 = p2_36 ∧ h2 7 = p2_27 ∧ h2 8 = p2_08 + p2_18 + p2_28 := by
    have e := in_clean h2 sd2 2 z2 hz2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 0 (by decide)
      have hf1 : (Finset.Ioo 0 10).filter (fun b => isAllowedS2 2 0 b) = {8} := by decide
      rw [hf1] at t; simp at t; change h2 0 = _ at t; omega
    · have t := e 1 (by decide)
      have hf1 : (Finset.Ioo 1 10).filter (fun b => isAllowedS2 2 1 b) = {8} := by decide
      have hf2 : (Finset.range 1).filter (fun a => isAllowedS2 2 a 1) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h2 1 = _ at t; omega
    · have t := e 2 (by decide)
      have hf1 : (Finset.Ioo 2 10).filter (fun b => isAllowedS2 2 2 b) = {7, 8} := by decide
      have hf2 : (Finset.range 2).filter (fun a => isAllowedS2 2 a 2) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h2 2 = _ at t; omega
    · have t := e 3 (by decide)
      have hf1 : (Finset.Ioo 3 10).filter (fun b => isAllowedS2 2 3 b) = {6} := by decide
      have hf2 : (Finset.range 3).filter (fun a => isAllowedS2 2 a 3) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h2 3 = _ at t; omega
    · have t := e 4 (by decide)
      have hf1 : (Finset.Ioo 4 10).filter (fun b => isAllowedS2 2 4 b) = ∅ := by decide
      have hf2 : (Finset.range 4).filter (fun a => isAllowedS2 2 a 4) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h2 4 = _ at t; omega
    · have t := e 5 (by decide)
      have hf1 : (Finset.Ioo 5 10).filter (fun b => isAllowedS2 2 5 b) = ∅ := by decide
      have hf2 : (Finset.range 5).filter (fun a => isAllowedS2 2 a 5) = ∅ := by decide
      rw [hf1, hf2] at t; simp at t; change h2 5 = _ at t; omega
    · have t := e 6 (by decide)
      have hf1 : (Finset.Ioo 6 10).filter (fun b => isAllowedS2 2 6 b) = ∅ := by decide
      have hf2 : (Finset.range 6).filter (fun a => isAllowedS2 2 a 6) = {3} := by decide
      rw [hf1, hf2] at t; simp at t; change h2 6 = _ at t; omega
    · have t := e 7 (by decide)
      have hf1 : (Finset.Ioo 7 10).filter (fun b => isAllowedS2 2 7 b) = ∅ := by decide
      have hf2 : (Finset.range 7).filter (fun a => isAllowedS2 2 a 7) = {2} := by decide
      rw [hf1, hf2] at t; simp at t; change h2 7 = _ at t; omega
    · have t := e 8 (by decide)
      have hf1 : (Finset.Ioo 8 10).filter (fun b => isAllowedS2 2 8 b) = ∅ := by decide
      have hf2 : (Finset.range 8).filter (fun a => isAllowedS2 2 a 8) = {0, 1, 2} := by decide
      rw [hf1, hf2] at t; simp at t; change h2 8 = _ at t; omega
  -- Helper for step_eq with cleanSum!
  have step_clean : ∀ (h h' : Hist) (sd : StateData n h) (st H L : ℕ)
      (hzf : ∀ a b, a < b → b < 10 → isAllowedS2 st a b = false → sd.ps.count (a, b) = 0),
      step h = h' → sd.H = H → sd.L = L → sd.z = 0 →
      ∀ (k : ℕ) (hk : k < 10), 1 ≤ k → k ≤ 8 →
      (h' ⟨k, hk⟩ : ℤ) =
        ((∑ a ∈ (Finset.range (10 - k)).filter (fun a => isAllowedS2 st a (a + k)), sd.ps.count (a, a + k)) : ℕ) +
        ((∑ a ∈ (Finset.range (k + 1)).filter (fun a => isAllowedS2 st a (a + (9 - k))), sd.ps.count (a, a + (9 - k))) : ℕ) +
        cor H L k := by
    intro h h' sd st H L hzf hs hH hL hz k hk hd1 hd8
    have t := sd.step_eq ⟨k, hk⟩
    rw [hs, hH, hL, hz] at t
    have hc1 : 1 ≤ k ∧ k ≤ 9 := ⟨hd1, by omega⟩
    have hc2 : k ≤ 8 := hd8
    have hc3 : k ≠ 9 := by omega
    simp only [hc1, hc2, hc3, ↓reduceIte, add_zero] at t
    rw [cleanSum (fun p => sd.ps.count p) st hzf (Finset.range (10 - k)) (fun a => (a, a + k))
          (fun a ha => by have := Finset.mem_range.mp ha; omega),
        cleanSum (fun p => sd.ps.count p) st hzf (Finset.range (k + 1)) (fun a => (a, a + (9 - k)))
          (fun a ha => by have := Finset.mem_range.mp ha; omega)] at t
    exact t
  -- Express step h0 = h1, step h1 = h2, step h2 = h0 for digits 1..8!
  have s0_eqs : (h1 1 : ℤ) = p0_45 - 1 ∧ (h1 3 : ℤ) = p0_36 + p0_28 - 1 ∧
      (h1 4 : ℤ) = p0_26 + p0_27 + 1 ∧ (h1 5 : ℤ) = p0_26 + p0_27 ∧
      (h1 6 : ℤ) = p0_36 + p0_28 ∧ (h1 8 : ℤ) = p0_45 := by
    have e := step_clean h0 h1 sd0 0 6 1 z0 hs0 hH0 hL0 hz0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 1 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 1)).filter (fun a => isAllowedS2 0 a (a + 1)) = {4} := by decide
      have f2 : (Finset.range (1 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 1))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h1 1 : ℤ) = _ at t; omega
    · have t := e 3 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 3)).filter (fun a => isAllowedS2 0 a (a + 3)) = {3} := by decide
      have f2 : (Finset.range (3 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 3))) = {2} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h1 3 : ℤ) = _ at t; omega
    · have t := e 4 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 4)).filter (fun a => isAllowedS2 0 a (a + 4)) = {2} := by decide
      have f2 : (Finset.range (4 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 4))) = {2} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h1 4 : ℤ) = _ at t; omega
    · have t := e 5 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 5)).filter (fun a => isAllowedS2 0 a (a + 5)) = {2} := by decide
      have f2 : (Finset.range (5 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 5))) = {2} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h1 5 : ℤ) = _ at t; omega
    · have t := e 6 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 6)).filter (fun a => isAllowedS2 0 a (a + 6)) = {2} := by decide
      have f2 : (Finset.range (6 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 6))) = {3} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h1 6 : ℤ) = _ at t; omega
    · have t := e 8 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 8)).filter (fun a => isAllowedS2 0 a (a + 8)) = ∅ := by decide
      have f2 : (Finset.range (8 + 1)).filter (fun a => isAllowedS2 0 a (a + (9 - 8))) = {4} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
  have s1_eqs : (h2 1 : ℤ) = p1_45 - 1 ∧ (h2 2 : ℤ) = p1_46 + p1_18 + 1 ∧
      (h2 3 : ℤ) = p1_36 ∧ (h2 4 : ℤ) = 0 ∧ (h2 6 : ℤ) = p1_36 ∧
      (h2 7 : ℤ) = p1_46 + p1_18 ∧ (h2 8 : ℤ) = p1_45 + p1_08 := by
    have e := step_clean h1 h2 sd1 1 8 1 z1 hs1 hH1 hL1 hz1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 1 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 1)).filter (fun a => isAllowedS2 1 a (a + 1)) = {4} := by decide
      have f2 : (Finset.range (1 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 1))) = {0} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h2 1 : ℤ) = _ at t; omega
    · have t := e 2 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 2)).filter (fun a => isAllowedS2 1 a (a + 2)) = {4} := by decide
      have f2 : (Finset.range (2 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 2))) = {1} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h2 2 : ℤ) = _ at t; omega
    · have t := e 3 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 3)).filter (fun a => isAllowedS2 1 a (a + 3)) = {3} := by decide
      have f2 : (Finset.range (3 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 3))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 4 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 4)).filter (fun a => isAllowedS2 1 a (a + 4)) = ∅ := by decide
      have f2 : (Finset.range (4 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 4))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 6 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 6)).filter (fun a => isAllowedS2 1 a (a + 6)) = ∅ := by decide
      have f2 : (Finset.range (6 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 6))) = {3} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 7 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 7)).filter (fun a => isAllowedS2 1 a (a + 7)) = {1} := by decide
      have f2 : (Finset.range (7 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 7))) = {4} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h2 7 : ℤ) = _ at t; omega
    · have t := e 8 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 8)).filter (fun a => isAllowedS2 1 a (a + 8)) = {0} := by decide
      have f2 : (Finset.range (8 + 1)).filter (fun a => isAllowedS2 1 a (a + (9 - 8))) = {4} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h2 8 : ℤ) = _ at t; omega
  have s2_eqs : (h0 2 : ℤ) = p2_18 + p2_08 + 1 ∧ (h0 3 : ℤ) = p2_36 + p2_28 - 1 ∧
      (h0 4 : ℤ) = p2_27 ∧ (h0 5 : ℤ) = p2_27 ∧ (h0 6 : ℤ) = p2_36 + p2_28 ∧
      (h0 7 : ℤ) = p2_18 ∧ (h0 8 : ℤ) = p2_08 := by
    have e := step_clean h2 h0 sd2 2 8 3 z2 hs2 hH2 hL2 hz2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t := e 2 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 2)).filter (fun a => isAllowedS2 2 a (a + 2)) = ∅ := by decide
      have f2 : (Finset.range (2 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 2))) = {1} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h0 2 : ℤ) = _ at t; omega
    · have t := e 3 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 3)).filter (fun a => isAllowedS2 2 a (a + 3)) = {3} := by decide
      have f2 : (Finset.range (3 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 3))) = {2} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h0 3 : ℤ) = _ at t; omega
    · have t := e 4 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 4)).filter (fun a => isAllowedS2 2 a (a + 4)) = ∅ := by decide
      have f2 : (Finset.range (4 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 4))) = {2} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 5 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 5)).filter (fun a => isAllowedS2 2 a (a + 5)) = {2} := by decide
      have f2 : (Finset.range (5 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 5))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 6 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 6)).filter (fun a => isAllowedS2 2 a (a + 6)) = {2} := by decide
      have f2 : (Finset.range (6 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 6))) = {3} := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; change (h0 6 : ℤ) = _ at t; omega
    · have t := e 7 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 7)).filter (fun a => isAllowedS2 2 a (a + 7)) = {1} := by decide
      have f2 : (Finset.range (7 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 7))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
    · have t := e 8 (by decide) (by decide) (by decide)
      have f1 : (Finset.range (10 - 8)).filter (fun a => isAllowedS2 2 a (a + 8)) = {0} := by decide
      have f2 : (Finset.range (8 + 1)).filter (fun a => isAllowedS2 2 a (a + (9 - 8))) = ∅ := by decide
      rw [f1, f2] at t; simp [cor, ind] at t; omega
  have hp2_36_pos : 1 ≤ p2_36 := by
    have hmem := List.getLast_mem sd2.hne
    have hgap3 : gap (sd2.ps.getLast sd2.hne) = 3 := sd2.hL_eq.symm.trans hL2
    have hleg := sd2.hsp.1 _ hmem
    have hcnt : 0 < sd2.ps.count (sd2.ps.getLast sd2.hne) := List.count_pos_iff.mpr hmem
    have hpair : sd2.ps.getLast sd2.hne = (3, 6) := by
      rcases hgl : sd2.ps.getLast sd2.hne with ⟨a, b⟩
      rw [hgl] at hgap3 hleg hcnt
      dsimp [gap] at hgap3
      have hal : isAllowedS2 2 a b = true := by
        cases h' : isAllowedS2 2 a b
        · exact absurd (z2 a b hleg.1 hleg.2 h') (Nat.ne_of_gt hcnt)
        · rfl
      have huniq : ∀ a : Fin 10, ∀ b : Fin 10, a.val < b.val → b.val - a.val = 3 →
          isAllowedS2 2 a.val b.val = true → a.val = 3 ∧ b.val = 6 := by decide
      have := huniq ⟨a, by omega⟩ ⟨b, hleg.2⟩ hleg.1 hgap3 hal
      exact Prod.ext this.1 this.2
    rw [hpair] at hcnt; exact hcnt
  refine ⟨p1_18, p2_36 - 1, p2_18, ?_, ?_, ?_, ?_⟩
  · have hs := sd0.hsum
    simp [Fin.sum_univ_succ] at hs
    omega
  · ext i; fin_cases i <;> simp [phase3] <;> omega
  · ext i; fin_cases i <;> simp [phase1] <;> omega
  · ext i; fin_cases i <;> simp [phase2] <;> omega

-- === Section 11: Step 1 & Step 2 Completeness Checkers & Soundness ===

private def checkStep1Complete (adj : Nat → List (Nat × Nat × Nat)) (s1Tree : NatTree) : Bool :=
  allRange (fun si =>
    allRange (fun a0 =>
      allRange (fun a9 =>
        let mfH := minForcedH si a0 a9
        allRange (fun H =>
          allRange (fun L =>
            allRange (fun a9n =>
              let m := if a0 == 1 && a9 == 1 then 1 else 0
              let c9 : Int := Int.ofNat m + (if H == 1 then 1 else 0) - (if L == 9 then 1 else 0)
              if (H == 9) != (m == 1) then true
              else if a0 == 0 && a9 == 0 && H > 7 then true
              else if H < mfH then true
              else if a9n == 0 && c9 > 0 then true
              else
                let u := si * 4 + a0 * 2 + a9
                let v := sigIdx H L * 4 + (if L == 1 then 1 else 0) * 2 + a9n
                (adj u).any (fun e => e == (v, H, L)) ||
                s1Tree.mem (s1Key si a0 a9 H L a9n) ||
                s1Tree.mem (s1Key si a0 a9 H L 2) ||
                s1Tree.mem (s1Key si a0 a9 H 0 2)) 2 0) H 1) 9 1) 2 0) 2 0) 21 0

private theorem step1_edge_valid
    (adj : Nat → List (Nat × Nat × Nat)) (s1Tree : NatTree) (allS1 : List (List Nat))
    (hTree : s1Tree.eqInOrder (allS1.map s1HeaderKey) = some [])
    (hAllS1 : ∀ ws ∈ allS1, checkS1OneN ws = true)
    (hComp : checkStep1Complete adj s1Tree = true)
    {n : ℕ} {h : Hist} (sd : StateData n h)
    {si a0 a9 a9n : Nat}
    (hsi : si < 21) (ha0_le : h 0 ≤ 1) (ha0 : a0 = h 0)
    (ha9 : a9 = if 0 < h 9 then 1 else 0)
    (ha9n : a9n = if 0 < step h 9 then 1 else 0)
    (hm_eq : sd.ps.count (0, 9) = if sd.H = 9 then 1 else 0)
    (hsig : getSig si = ((h 8 : ℤ) - h 1, (h 7 : ℤ) - h 2, (h 6 : ℤ) - h 3, (h 5 : ℤ) - h 4)) :
    (sigIdx sd.H sd.L * 4 + (if sd.L == 1 then 1 else 0) * 2 + a9n, sd.H, sd.L) ∈
      adj (si * 4 + a0 * 2 + a9) := by
  have ha0_lt : a0 < 2 := by omega
  have ha9_lt : a9 < 2 := by split_ifs at ha9 <;> omega
  have ha9n_lt : a9n < 2 := by split_ifs at ha9n <;> omega
  have h1 := allRange_sound _ 21 0 hComp si (Nat.zero_le _) (by omega)
  have h2 := allRange_sound _ 2 0 h1 a0 (Nat.zero_le _) (by omega)
  have h3 := allRange_sound _ 2 0 h2 a9 (Nat.zero_le _) (by omega)
  have h4 := allRange_sound _ 9 1 h3 sd.H sd.hH.1 (by have := sd.hH; omega)
  have h5 := allRange_sound _ sd.H 1 h4 sd.L sd.hL.1 (by have := sd.hL; omega)
  have h6 := allRange_sound _ 2 0 h5 a9n (Nat.zero_le _) (by omega)
  dsimp only at h6
  -- Rule out the 4 trivial skip branches!
  have hm_iff : sd.H = 9 ↔ a0 = 1 ∧ a9 = 1 := by
    have hmin := sd.count_09_eq_min
    have hH9 := sd.H_eq_9_iff
    constructor
    · intro h9; have hp := hH9.mp h9
      have : 0 < h 0 ∧ 0 < h 9 := by omega
      split_ifs at ha9 <;> omega
    · rintro ⟨e0, e9⟩
      have : 0 < h 0 ∧ 0 < h 9 := by split_ifs at ha9 <;> omega
      exact hH9.mpr (by omega)
  have hm_eq' : sd.ps.count (0, 9) = if a0 = 1 ∧ a9 = 1 then 1 else 0 := by
    rw [hm_eq]; by_cases h9 : sd.H = 9
    · simp [h9, hm_iff.mp h9]
    · have : ¬(a0 = 1 ∧ a9 = 1) := fun hc => h9 (hm_iff.mpr hc)
      simp [h9, this]
  have hskip1 : ((sd.H == 9) != ((if a0 == 1 && a9 == 1 then 1 else 0) == 1)) = false := by
    by_cases h9 : sd.H = 9
    · obtain ⟨e0, e9⟩ := hm_iff.mp h9; simp [h9, e0, e9]
    · have : ¬(a0 = 1 ∧ a9 = 1) := fun hc => h9 (hm_iff.mpr hc)
      by_cases e0 : a0 = 1 <;> by_cases e9 : a9 = 1 <;> simp_all
  have hskip2 : (a0 == 0 && a9 == 0 && decide (sd.H > 7)) = false := by
    by_contra ht
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    obtain ⟨⟨e0, e9⟩, hH7⟩ := ht
    have hhd := sd.hsp.1 _ (List.head_mem sd.hne)
    have hcnt : 0 < sd.ps.count (sd.ps.head sd.hne) := List.count_pos_iff.mpr (List.head_mem sd.hne)
    have hh9 : h 9 = 0 := by split_ifs at ha9 <;> omega
    have ha_ne0 : (sd.ps.head sd.hne).1 ≠ 0 := fun e =>
      (Nat.ne_of_gt hcnt) ((sd.pair_count_zero_of_digit_zero hhd.1 hhd.2).1 (by omega) e)
    have hb_ne9 : (sd.ps.head sd.hne).2 ≠ 9 := fun e =>
      (Nat.ne_of_gt hcnt) ((sd.pair_count_zero_of_digit_zero hhd.1 hhd.2).2 hh9 e)
    have hgap := sd.hH_eq; dsimp [gap] at hgap; omega
  have hskip3 : ¬(sd.H < minForcedH si a0 a9) := not_lt.mpr (minForcedH_le sd ha0 ha9 hsig)
  have hskip4 : (a9n == 0 && decide (Int.ofNat (if a0 == 1 && a9 == 1 then 1 else 0) +
      (if sd.H == 1 then 1 else 0) - (if sd.L == 9 then 1 else 0) > 0)) = false := by
    by_contra ht
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at ht
    have hs9 := sd.step_nine_eq
    have hstep0 : step h 9 = 0 := by split_ifs at ha9n <;> omega
    have hm_c : (sd.ps.count (0, 9) : ℤ) = ((if a0 == 1 && a9 == 1 then 1 else 0 : ℕ) : ℤ) := by
      rw [hm_eq']; by_cases e0 : a0 = 1 <;> by_cases e9 : a9 = 1 <;> simp [e0, e9]
    have hH1 : (if sd.H == 1 then (1 : ℤ) else 0) = if sd.H = 1 then 1 else 0 := by
      by_cases e : sd.H = 1 <;> simp [e]
    have hL9 : (if sd.L == 9 then (1 : ℤ) else 0) = if sd.L = 9 then 1 else 0 := by
      by_cases e : sd.L = 9 <;> simp [e]
    omega
  simp only [hskip1, hskip2, hskip3, hskip4, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h6
  have kill_cert : ∀ L_arg a9n_arg,
      (L_arg = 0 ∨ L_arg = sd.L) →
      (a9n_arg = 2 ∨ (L_arg = sd.L ∧ a9n_arg = a9n)) →
      s1Tree.mem (s1Key si a0 a9 sd.H L_arg a9n_arg) = true → False := by
    intro L_arg a9n_arg hLa ha9na hmem
    have hin := (s1Tree.eqInOrder_spec _ _ hTree).2 _ hmem
    obtain ⟨ws, hws_in, hws_key⟩ := List.mem_map.mp hin
    exact checkS1OneN_sound sd ha0_le ha0 ha9 hm_eq' hsig hLa
      (by rcases ha9na with rfl | ⟨e1, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨e1, ha9n⟩)
      hws_key (hAllS1 ws hws_in)
  rcases h6 with ((hadj | hc1) | hc2) | hc3
  · rw [List.any_eq_true] at hadj
    obtain ⟨e, he_mem, he_eq⟩ := hadj
    simp only [beq_iff_eq] at he_eq
    simpa [he_eq] using he_mem
  · exact False.elim (kill_cert sd.L a9n (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hc1)
  · exact False.elim (kill_cert sd.L 2 (Or.inr rfl) (Or.inl rfl) hc2)
  · exact False.elim (kill_cert 0 2 (Or.inl rfl) (Or.inl rfl) hc3)

private def surv1Key : Nat := s2Key 6 2 6 2 6 2 0 0 0 0 0 0
private def surv2Key : Nat := s2Key 6 1 8 1 8 3 0 1 1 0 0 0

private def isSurvOrS2 (s2Tree : NatTree) (k : Nat) : Bool :=
  k == surv1Key || k == surv2Key || s2Tree.mem k

private def checkStep2Complete (adj : Nat → List (Nat × Nat × Nat)) (s2Tree : NatTree) : Bool :=
  allRange (fun u0 =>
    let si0 := u0 / 4; let a0_0 := (u0 / 2) % 2; let a9_0 := u0 % 2
    if a0_0 == 1 && a9_0 == 1 then true
    else
      (adj u0).all fun (u1, H0, L0) =>
        let si1 := u1 / 4; let a0_1 := (u1 / 2) % 2; let a9_1 := u1 % 2
        (adj u1).all fun (u2, H1, L1) =>
          let si2 := u2 / 4; let a0_2 := (u2 / 2) % 2; let a9_2 := u2 % 2
          (adj u2).all fun (u3, H2, L2) =>
            if u3 != u0 then true
            else if si0 == 10 && si1 == 10 && si2 == 10 then true
            else
              let k0 := s2Key H0 L0 H1 L1 H2 L2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2
              let k1 := s2Key H1 L1 H2 L2 H0 L0 a0_1 a0_2 a0_0 a9_1 a9_2 a9_0
              let k2 := s2Key H2 L2 H0 L0 H1 L1 a0_2 a0_0 a0_1 a9_2 a9_0 a9_1
              isSurvOrS2 s2Tree k0 || isSurvOrS2 s2Tree k1 || isSurvOrS2 s2Tree k2) 84 0

private theorem step2_cycle_survivor
    (adj : Nat → List (Nat × Nat × Nat)) (s2Tree : NatTree) (allS2 : List (List Nat))
    (hTree : s2Tree.eqInOrder (allS2.map s2HeaderKey) = some [])
    (hAllS2 : ∀ ws ∈ allS2, checkS2OneN ws = true)
    (hComp : checkStep2Complete adj s2Tree = true)
    {n : ℕ} {h0 h1 h2 : Hist}
    (sd0 : StateData n h0) (sd1 : StateData n h1) (sd2 : StateData n h2)
    (hs0 : step h0 = h1) (hs1 : step h1 = h2) (hs2 : step h2 = h0)
    (cb : CycleBound sd0 sd1 sd2)
    (hm0_zero : sd0.ps.count (0, 9) = 0)
    (hnb : ¬balanced h0 ∨ ¬balanced h1 ∨ ¬balanced h2)
    {si0 si1 si2 a0_0 a0_1 a0_2 a9_0 a9_1 a9_2 : Nat}
    (hsi0 : si0 < 21) (_hsi1 : si1 < 21) (_hsi2 : si2 < 21)
    (ha0_0 : a0_0 = h0 0) (ha0_1 : a0_1 = h1 0) (ha0_2 : a0_2 = h2 0)
    (ha9_0 : a9_0 = if 0 < h0 9 then 1 else 0)
    (ha9_1 : a9_1 = if 0 < h1 9 then 1 else 0)
    (ha9_2 : a9_2 = if 0 < h2 9 then 1 else 0)
    (hbal0 : getSig si0 = ((h0 8 : ℤ) - h0 1, (h0 7 : ℤ) - h0 2, (h0 6 : ℤ) - h0 3, (h0 5 : ℤ) - h0 4))
    (hbal1 : getSig si1 = ((h1 8 : ℤ) - h1 1, (h1 7 : ℤ) - h1 2, (h1 6 : ℤ) - h1 3, (h1 5 : ℤ) - h1 4))
    (hbal2 : getSig si2 = ((h2 8 : ℤ) - h2 1, (h2 7 : ℤ) - h2 2, (h2 6 : ℤ) - h2 3, (h2 5 : ℤ) - h2 4))
    (he0 : (si1 * 4 + a0_1 * 2 + a9_1, sd0.H, sd0.L) ∈ adj (si0 * 4 + a0_0 * 2 + a9_0))
    (he1 : (si2 * 4 + a0_2 * 2 + a9_2, sd1.H, sd1.L) ∈ adj (si1 * 4 + a0_1 * 2 + a9_1))
    (he2 : (si0 * 4 + a0_0 * 2 + a9_0, sd2.H, sd2.L) ∈ adj (si2 * 4 + a0_2 * 2 + a9_2)) :
    let k0 := s2Key sd0.H sd0.L sd1.H sd1.L sd2.H sd2.L a0_0 a0_1 a0_2 a9_0 a9_1 a9_2
    let k1 := s2Key sd1.H sd1.L sd2.H sd2.L sd0.H sd0.L a0_1 a0_2 a0_0 a9_1 a9_2 a9_0
    let k2 := s2Key sd2.H sd2.L sd0.H sd0.L sd1.H sd1.L a0_2 a0_0 a0_1 a9_2 a9_0 a9_1
    (k0 = surv1Key ∨ k0 = surv2Key) ∨ (k1 = surv1Key ∨ k1 = surv2Key) ∨ (k2 = surv1Key ∨ k2 = surv2Key) := by
  have ha0_0_lt : a0_0 < 2 := by have := cb.h0_le; omega
  have ha0_1_lt : a0_1 < 2 := by have := cb.h1_le; omega
  have ha0_2_lt : a0_2 < 2 := by have := cb.h2_le; omega
  have ha9_0_lt : a9_0 < 2 := by split_ifs at ha9_0 <;> omega
  have ha9_1_lt : a9_1 < 2 := by split_ifs at ha9_1 <;> omega
  have ha9_2_lt : a9_2 < 2 := by split_ifs at ha9_2 <;> omega
  set u0 := si0 * 4 + a0_0 * 2 + a9_0
  set u1 := si1 * 4 + a0_1 * 2 + a9_1
  set u2 := si2 * 4 + a0_2 * 2 + a9_2
  have hu0_lt : u0 < 84 := by omega
  have hchk0 := allRange_sound _ 84 0 hComp u0 (Nat.zero_le _) hu0_lt
  dsimp only at hchk0
  have hdiv0 : u0 / 4 = si0 ∧ (u0 / 2) % 2 = a0_0 ∧ u0 % 2 = a9_0 := ⟨by omega, by omega, by omega⟩
  have hdiv1 : u1 / 4 = si1 ∧ (u1 / 2) % 2 = a0_1 ∧ u1 % 2 = a9_1 := ⟨by omega, by omega, by omega⟩
  have hdiv2 : u2 / 4 = si2 ∧ (u2 / 2) % 2 = a0_2 ∧ u2 % 2 = a9_2 := ⟨by omega, by omega, by omega⟩
  have hnot11 : (a0_0 == 1 && a9_0 == 1) = false := by
    by_contra ht
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at ht
    have hmin := sd0.count_09_eq_min
    have : 0 < h0 0 ∧ 0 < h0 9 := by split_ifs at ha9_0 <;> omega
    omega
  rw [hdiv0.1, hdiv0.2.1, hdiv0.2.2, hnot11] at hchk0
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk0
  have hchk1 := List.all_eq_true.mp hchk0 (u1, sd0.H, sd0.L) he0
  dsimp only at hchk1
  rw [hdiv1.1, hdiv1.2.1, hdiv1.2.2] at hchk1
  have hchk2 := List.all_eq_true.mp hchk1 (u2, sd1.H, sd1.L) he1
  dsimp only at hchk2
  rw [hdiv2.1, hdiv2.2.1, hdiv2.2.2] at hchk2
  have hchk3 := List.all_eq_true.mp hchk2 (u0, sd2.H, sd2.L) he2
  dsimp only at hchk3
  have hnbal : (si0 == 10 && si1 == 10 && si2 == 10) = false := by
    by_contra ht
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨e0, e1⟩, e2⟩ := ht
    have h10g : getSig 10 = (0, 0, 0, 0) := by decide
    rcases hnb with nb0 | nb1 | nb2
    · rw [e0, h10g] at hbal0; simp only [Prod.mk.injEq] at hbal0
      exact nb0 ⟨by omega, by omega, by omega, by omega⟩
    · rw [e1, h10g] at hbal1; simp only [Prod.mk.injEq] at hbal1
      exact nb1 ⟨by omega, by omega, by omega, by omega⟩
    · rw [e2, h10g] at hbal2; simp only [Prod.mk.injEq] at hbal2
      exact nb2 ⟨by omega, by omega, by omega, by omega⟩
  have hne_u0 : (u0 != u0) = false := by simp
  rw [hne_u0, hnbal] at hchk3
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, isSurvOrS2, beq_iff_eq] at hchk3
  rcases hchk3 with (((h | h) | h) | ((h | h) | h)) | ((h | h) | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exfalso
    have hin := (s2Tree.eqInOrder_spec _ _ hTree).2 _ h
    obtain ⟨ws, hws_in, hws_key⟩ := List.mem_map.mp hin
    exact checkS2OneN_sound sd0 sd1 sd2 hs0 hs1 hs2 cb.h0_le cb.h1_le cb.h2_le
      ha0_0 ha0_1 ha0_2 ha9_0 ha9_1 ha9_2 cb.m0_eq cb.m1_eq cb.m2_eq hws_key (hAllS2 ws hws_in)
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr h))
  · exfalso
    have hin := (s2Tree.eqInOrder_spec _ _ hTree).2 _ h
    obtain ⟨ws, hws_in, hws_key⟩ := List.mem_map.mp hin
    exact checkS2OneN_sound sd1 sd2 sd0 hs1 hs2 hs0 cb.h1_le cb.h2_le cb.h0_le
      ha0_1 ha0_2 ha0_0 ha9_1 ha9_2 ha9_0 cb.m1_eq cb.m2_eq cb.m0_eq hws_key (hAllS2 ws hws_in)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exfalso
    have hin := (s2Tree.eqInOrder_spec _ _ hTree).2 _ h
    obtain ⟨ws, hws_in, hws_key⟩ := List.mem_map.mp hin
    exact checkS2OneN_sound sd2 sd0 sd1 hs2 hs0 hs1 cb.h2_le cb.h0_le cb.h1_le
      ha0_2 ha0_0 ha0_1 ha9_2 ha9_0 ha9_1 cb.m2_eq cb.m0_eq cb.m1_eq hws_key (hAllS2 ws hws_in)

-- Combine Step 1 + Step 2 + Surv1 + Surv2 into the full classification theorem!
private theorem unbalanced_cover
    (adj : Nat → List (Nat × Nat × Nat))
    (s1Tree s2Tree : NatTree)
    (allS1 allS2 : List (List Nat))
    (hS1Tree : s1Tree.eqInOrder (allS1.map s1HeaderKey) = some [])
    (hAllS1 : ∀ ws ∈ allS1, checkS1OneN ws = true)
    (hS1Comp : checkStep1Complete adj s1Tree = true)
    (hS2Tree : s2Tree.eqInOrder (allS2.map s2HeaderKey) = some [])
    (hAllS2 : ∀ ws ∈ allS2, checkS2OneN ws = true)
    (hS2Comp : checkStep2Complete adj s2Tree = true)
    (hSurv1 : ∀ d, 1 ≤ d → d ≤ 8 → ∃ ws, checkSurv1OneN d ws = true)
    (surv2Ws : List Nat) (hSurv2 : checkSurv2OneN surv2Ws = true)
    {n : ℕ} {h : Hist} (hl : live n h) (hnb : ¬balanced h) :
    ∃ a b c : ℕ, 8 + 2 * (a + b + c) = n ∧
      (h = phase1 a b c ∨ h = phase2 a b c ∨ h = phase3 a b c) := by
  -- Extract StateData for the 3 states h, step h, step (step h)
  obtain ⟨hnz0, hnz1, hnz2⟩ := live_output_ne_zero hl
  obtain ⟨h3, hne, hnd2, hnd0, hnd1⟩ := hl
  set h0 := h
  set h1 := step h
  set h2 := step (step h)
  have hs0 : step h0 = h1 := rfl
  have hs1 : step h1 = h2 := rfl
  have hs2 : step h2 = h0 := h3
  have hsum0 : ∑ i : Fin 10, h0 i = n := by rw [← hs2, sum_step_eq_numDigits hnz2, hnd2]
  have hsum1 : ∑ i : Fin 10, h1 i = n := by rw [← hs0, sum_step_eq_numDigits hnz0, hnd0]
  have hsum2 : ∑ i : Fin 10, h2 i = n := by rw [← hs1, sum_step_eq_numDigits hnz1, hnd1]
  obtain ⟨sd0⟩ := extract_state hsum0 hnz0 hnd0
  obtain ⟨sd1⟩ := extract_state hsum1 hnz1 hnd1
  obtain ⟨sd2⟩ := extract_state hsum2 hnz2 hnd2
  have cb := cycle_boundary sd0 sd1 sd2 hs0 hs1 hs2 hnb
  -- Helper: given a rotation (a, b, c) with m_a = 0 and ¬balanced on one of them, classify (a, b, c)!
  have classify_rot : ∀ {x0 x1 x2 : Hist} (sx0 : StateData n x0) (sx1 : StateData n x1) (sx2 : StateData n x2),
      step x0 = x1 → step x1 = x2 → step x2 = x0 →
      step x0 ≠ x0 → CycleBound sx0 sx1 sx2 →
      sx0.ps.count (0, 9) = 0 → (¬balanced x0 ∨ ¬balanced x1 ∨ ¬balanced x2) →
      ∃ a b c : ℕ, 8 + 2 * (a + b + c) = n ∧
        (x0 = phase1 a b c ∨ x0 = phase2 a b c ∨ x0 = phase3 a b c) := by
    intro x0 x1 x2 sx0 sx1 sx2 ex0 ex1 ex2 exne cbx hmx0 hnb_any
    -- First handle the case where ¬balanced x0 vs ¬balanced x1 vs ¬balanced x2!
    -- Wait: checkStep2Complete ONLY checks ¬(si0 == 10 && si1 == 10 && si2 == 10)!
    -- So we only need `si0 ≠ 10 ∨ si1 ≠ 10 ∨ si2 ≠ 10`! Let's prove that directly:
    set si0 := sigIdx sx2.H sx2.L
    set si1 := sigIdx sx0.H sx0.L
    set si2 := sigIdx sx1.H sx1.L
    set a0_0 := x0 0; set a0_1 := x1 0; set a0_2 := x2 0
    set a9_0 := if 0 < x0 9 then 1 else 0
    set a9_1 := if 0 < x1 9 then 1 else 0
    set a9_2 := if 0 < x2 9 then 1 else 0
    have hsig0 : getSig si0 = ((x0 8 : ℤ) - x0 1, (x0 7 : ℤ) - x0 2, (x0 6 : ℤ) - x0 3, (x0 5 : ℤ) - x0 4) := by
      rw [sigIdx_spec sx2.H sx2.L sx2.hL.1 sx2.hL.2 sx2.hH.2]
      have e0 := sx2.sig_of_step 0; have e1 := sx2.sig_of_step 1
      have e2 := sx2.sig_of_step 2; have e3 := sx2.sig_of_step 3
      rw [ex2] at e0 e1 e2 e3
      change (_, _, _, _) = _
      ext <;> simp [← e0, ← e1, ← e2, ← e3]
    have hsig1 : getSig si1 = ((x1 8 : ℤ) - x1 1, (x1 7 : ℤ) - x1 2, (x1 6 : ℤ) - x1 3, (x1 5 : ℤ) - x1 4) := by
      rw [sigIdx_spec sx0.H sx0.L sx0.hL.1 sx0.hL.2 sx0.hH.2]
      have e0 := sx0.sig_of_step 0; have e1 := sx0.sig_of_step 1
      have e2 := sx0.sig_of_step 2; have e3 := sx0.sig_of_step 3
      rw [ex0] at e0 e1 e2 e3
      change (_, _, _, _) = _
      ext <;> simp [← e0, ← e1, ← e2, ← e3]
    have hsig2 : getSig si2 = ((x2 8 : ℤ) - x2 1, (x2 7 : ℤ) - x2 2, (x2 6 : ℤ) - x2 3, (x2 5 : ℤ) - x2 4) := by
      rw [sigIdx_spec sx1.H sx1.L sx1.hL.1 sx1.hL.2 sx1.hH.2]
      have e0 := sx1.sig_of_step 0; have e1 := sx1.sig_of_step 1
      have e2 := sx1.sig_of_step 2; have e3 := sx1.sig_of_step 3
      rw [ex1] at e0 e1 e2 e3
      change (_, _, _, _) = _
      ext <;> simp [← e0, ← e1, ← e2, ← e3]
    have he0' := step1_edge_valid adj s1Tree allS1 hS1Tree hAllS1 hS1Comp sx0
      (sigIdx_lt _ _) cbx.h0_le rfl rfl (by rw [ex0]) cbx.m0_eq hsig0
    have he1' := step1_edge_valid adj s1Tree allS1 hS1Tree hAllS1 hS1Comp sx1
      (sigIdx_lt _ _) cbx.h1_le rfl rfl (by rw [ex1]) cbx.m1_eq hsig1
    have he2' := step1_edge_valid adj s1Tree allS1 hS1Tree hAllS1 hS1Comp sx2
      (sigIdx_lt _ _) cbx.h2_le rfl rfl (by rw [ex2]) cbx.m2_eq hsig2
    have hL0eq : (if sx0.L == 1 then 1 else 0) = a0_1 := by
      dsimp [a0_1]; rw [cbx.h1_0]; by_cases e : sx0.L = 1 <;> simp [e]
    have hL1eq : (if sx1.L == 1 then 1 else 0) = a0_2 := by
      dsimp [a0_2]; rw [cbx.h2_0]; by_cases e : sx1.L = 1 <;> simp [e]
    have hL2eq : (if sx2.L == 1 then 1 else 0) = a0_0 := by
      dsimp [a0_0]; rw [cbx.h0_0]; by_cases e : sx2.L = 1 <;> simp [e]
    rw [hL0eq] at he0'; rw [hL1eq] at he1'; rw [hL2eq] at he2'
    -- Use a tiny helper to unpack s2Key = surv1Key or surv2Key!
    have handle_surv : ∀ {y0 y1 y2 : Hist} (sy0 : StateData n y0) (sy1 : StateData n y1) (sy2 : StateData n y2),
        step y0 = y1 → step y1 = y2 → step y2 = y0 →
        step y0 ≠ y0 → CycleBound sy0 sy1 sy2 →
        let k := s2Key sy0.H sy0.L sy1.H sy1.L sy2.H sy2.L
          (y0 0) (y1 0) (y2 0) (if 0 < y0 9 then 1 else 0) (if 0 < y1 9 then 1 else 0) (if 0 < y2 9 then 1 else 0)
        (k = surv1Key ∨ k = surv2Key) →
        ∃ a b c : ℕ, 8 + 2 * (a + b + c) = n ∧
          y0 = phase3 a b c ∧ y1 = phase1 a b c ∧ y2 = phase2 a b c := by
      intro y0 y1 y2 sy0 sy1 sy2 ey0 ey1 ey2 eyne cby k hk
      rcases hk with h1k | h2k
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := s2Key_inj h1k
          (by have := sy0.hH; omega) (by have := sy0.hH; have := sy0.hL; omega)
          (by have := sy1.hH; omega) (by have := sy1.hH; have := sy1.hL; omega)
          (by have := sy2.hH; omega) (by have := sy2.hH; have := sy2.hL; omega)
          (by have := cby.h0_le; omega) (by have := cby.h1_le; omega) (by have := cby.h2_le; omega)
          (by by_cases h : 0 < y0 9 <;> simp [h]) (by by_cases h : 0 < y1 9 <;> simp [h]) (by by_cases h : 0 < y2 9 <;> simp [h])
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exfalso
        exact surv1_absurd sy0 sy1 sy2 ey0 ey1 ey2 eyne e1 e2 e3 e4 e5 e6 e7 e8 e9
          (by split_ifs at e10 <;> omega) (by split_ifs at e11 <;> omega) (by split_ifs at e12 <;> omega)
          (by rw [cby.m0_eq, e1]; decide) (by rw [cby.m1_eq, e3]; decide) (by rw [cby.m2_eq, e5]; decide)
          hSurv1
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := s2Key_inj h2k
          (by have := sy0.hH; omega) (by have := sy0.hH; have := sy0.hL; omega)
          (by have := sy1.hH; omega) (by have := sy1.hH; have := sy1.hL; omega)
          (by have := sy2.hH; omega) (by have := sy2.hH; have := sy2.hL; omega)
          (by have := cby.h0_le; omega) (by have := cby.h1_le; omega) (by have := cby.h2_le; omega)
          (by by_cases h : 0 < y0 9 <;> simp [h]) (by by_cases h : 0 < y1 9 <;> simp [h]) (by by_cases h : 0 < y2 9 <;> simp [h])
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact surv2_gives_phases sy0 sy1 sy2 ey0 ey1 ey2 e1 e2 e3 e4 e5 e6 e7 e8 e9
          (by split_ifs at e10 <;> omega) (by split_ifs at e11 <;> omega) (by split_ifs at e12 <;> omega)
          (by rw [cby.m0_eq, e1]; decide) (by rw [cby.m1_eq, e3]; decide) (by rw [cby.m2_eq, e5]; decide)
          surv2Ws hSurv2
    -- Note: step2_cycle_survivor only needs ¬(si0 = 10 ∧ si1 = 10 ∧ si2 = 10), which follows from hnb_any!
    -- Wait: in step2_cycle_survivor above we passed `hnb : ¬balanced x0`; let's pass `¬(si0 = 10 ∧ si1 = 10 ∧ si2 = 10)`!
    -- (We will generalize step2_cycle_survivor's hypothesis to `¬balanced x0 ∨ ¬balanced x1 ∨ ¬balanced x2`.)
    have hsurv := step2_cycle_survivor adj s2Tree allS2 hS2Tree hAllS2 hS2Comp
      sx0 sx1 sx2 ex0 ex1 ex2 cbx hmx0 hnb_any
      (sigIdx_lt _ _) (sigIdx_lt _ _) (sigIdx_lt _ _)
      rfl rfl rfl rfl rfl rfl hsig0 hsig1 hsig2 he0' he1' he2'
    have ex1_ne : step x1 ≠ x1 := fun e => exne (by
      have e2 : x2 = x1 := ex1.symm.trans e
      have e0 : x0 = x1 := ex2.symm.trans (by rw [e2, e])
      exact ex0.trans e0.symm)
    have ex2_ne : step x2 ≠ x2 := fun e => exne (by
      have e0 : x0 = x2 := ex2.symm.trans e
      have e1 : x1 = x2 := ex0.symm.trans (by rw [e0, e])
      exact ex0.trans (e1.trans e0.symm))
    have cbx1 : CycleBound sx1 sx2 sx0 :=
      ⟨cbx.h1_le, cbx.h2_le, cbx.h0_le, cbx.m1_eq, cbx.m2_eq, cbx.m0_eq, cbx.h2_0, cbx.h0_0, cbx.h1_0,
        by rcases cbx.ex_zero with c | c | c; exact Or.inr (Or.inr c); exact Or.inl c; exact Or.inr (Or.inl c)⟩
    have cbx2 : CycleBound sx2 sx0 sx1 :=
      ⟨cbx.h2_le, cbx.h0_le, cbx.h1_le, cbx.m2_eq, cbx.m0_eq, cbx.m1_eq, cbx.h0_0, cbx.h1_0, cbx.h2_0,
        by rcases cbx.ex_zero with c | c | c; exact Or.inr (Or.inl c); exact Or.inr (Or.inr c); exact Or.inl c⟩
    rcases hsurv with h0s | h1s | h2s
    · obtain ⟨a, b, c, hn, e0, _, _⟩ := handle_surv sx0 sx1 sx2 ex0 ex1 ex2 exne cbx h0s
      exact ⟨a, b, c, hn, Or.inr (Or.inr e0)⟩
    · obtain ⟨a, b, c, hn, _, _, e0⟩ := handle_surv sx1 sx2 sx0 ex1 ex2 ex0 ex1_ne cbx1 h1s
      exact ⟨a, b, c, hn, Or.inr (Or.inl e0)⟩
    · obtain ⟨a, b, c, hn, _, e0, _⟩ := handle_surv sx2 sx0 sx1 ex2 ex0 ex1 ex2_ne cbx2 h2s
      exact ⟨a, b, c, hn, Or.inl e0⟩
  -- Pick whichever state among h0, h1, h2 has m = 0!
  have hne1 : step h1 ≠ h1 := fun e => hne (by
    have e2 : h2 = h1 := hs1.symm.trans e
    have e0 : h0 = h1 := hs2.symm.trans (by rw [e2, e])
    exact hs0.trans e0.symm)
  have hne2 : step h2 ≠ h2 := fun e => hne (by
    have e0 : h0 = h2 := hs2.symm.trans e
    have e1 : h1 = h2 := hs0.symm.trans (by rw [e0, e])
    exact hs0.trans (e1.trans e0.symm))
  have cb1 : CycleBound sd1 sd2 sd0 :=
    ⟨cb.h1_le, cb.h2_le, cb.h0_le, cb.m1_eq, cb.m2_eq, cb.m0_eq, cb.h2_0, cb.h0_0, cb.h1_0,
      by rcases cb.ex_zero with c | c | c; exact Or.inr (Or.inr c); exact Or.inl c; exact Or.inr (Or.inl c)⟩
  have cb2 : CycleBound sd2 sd0 sd1 :=
    ⟨cb.h2_le, cb.h0_le, cb.h1_le, cb.m2_eq, cb.m0_eq, cb.m1_eq, cb.h0_0, cb.h1_0, cb.h2_0,
      by rcases cb.ex_zero with c | c | c; exact Or.inr (Or.inl c); exact Or.inr (Or.inr c); exact Or.inl c⟩
  rcases cb.ex_zero with hm0 | hm1 | hm2
  · exact classify_rot sd0 sd1 sd2 hs0 hs1 hs2 hne cb hm0 (Or.inl hnb)
  · obtain ⟨a, b, c, hn, hp⟩ := classify_rot sd1 sd2 sd0 hs1 hs2 hs0 hne1 cb1 hm1 (Or.inr (Or.inr hnb))
    obtain ⟨f1, f2, f3, _, _, _⟩ := forward_phases a b c
    refine ⟨a, b, c, hn, ?_⟩
    rcases hp with e | e | e
    · exact Or.inr (Or.inr (by rw [← hs2, ← hs1, e, f1, f2]))
    · exact Or.inl (by rw [← hs2, ← hs1, e, f2, f3])
    · exact Or.inr (Or.inl (by rw [← hs2, ← hs1, e, f3, f1]))
  · obtain ⟨a, b, c, hn, hp⟩ := classify_rot sd2 sd0 sd1 hs2 hs0 hs1 hne2 cb2 hm2 (Or.inr (Or.inl hnb))
    obtain ⟨f1, f2, f3, _, _, _⟩ := forward_phases a b c
    refine ⟨a, b, c, hn, ?_⟩
    rcases hp with e | e | e
    · exact Or.inr (Or.inl (by rw [← hs2, e, f1]))
    · exact Or.inr (Or.inr (by rw [← hs2, e, f2]))
    · exact Or.inl (by rw [← hs2, e, f3])

-- === Section 12: Phase Soundness, classCount Bijection & Main Theorem ===

private def domainP (h : Hist) : Prop :=
  (fun i : Fin 4 => (h ⟨9 - (i.val + 1), by omega⟩ : ℤ) - h ⟨i.val + 1, by omega⟩) ∈
    (Finset.Icc 1 9).biUnion (fun H => (Finset.Icc 1 H).image (sig H)) ∧ (-2 : ℤ) ≤ (h 9 : ℤ) - h 0

private theorem phase_sound (a b c n : ℕ) (hn : 8 + 2 * (a + b + c) = n) :
    ∀ h, (h = phase1 a b c ∨ h = phase2 a b c ∨ h = phase3 a b c) →
      domainP h ∧ live n h ∧ ¬balanced h := by
  obtain ⟨f1, f2, f3, d1, d2, d3⟩ := forward_phases a b c
  have h12 : phase1 a b c ≠ phase2 a b c := fun e => by
    have := congrFun e 4; simp [phase1, phase2] at this
  have h23 : phase2 a b c ≠ phase3 a b c := fun e => by
    have := congrFun e 0; simp [phase2, phase3] at this
  have h31 : phase3 a b c ≠ phase1 a b c := fun e => by
    have := congrFun e 0; simp [phase3, phase1] at this
  intro h hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨⟨Finset.mem_biUnion.mpr ⟨6, by decide, Finset.mem_image.mpr ⟨1, by decide, ?_⟩⟩, ?_⟩,
      ⟨by rw [f1, f2, f3], by rw [f1]; exact h12.symm, by rw [f1, f2, d3, hn],
       by rw [d1, hn], by rw [f1, d2, hn]⟩, fun hb => ?_⟩
    · ext i; fin_cases i <;> (simp [phase1, sig, cor, ind]; try omega)
    · simp [phase1]
    · have := hb.1; simp [phase1] at this
  · refine ⟨⟨Finset.mem_biUnion.mpr ⟨8, by decide, Finset.mem_image.mpr ⟨1, by decide, ?_⟩⟩, ?_⟩,
      ⟨by rw [f2, f3, f1], by rw [f2]; exact h23.symm, by rw [f2, f3, d1, hn],
       by rw [d2, hn], by rw [f2, d3, hn]⟩, fun hb => ?_⟩
    · ext i; fin_cases i <;> (simp [phase2, sig, cor, ind]; try omega)
    · simp [phase2]
    · have := hb.1; simp [phase2] at this
  · refine ⟨⟨Finset.mem_biUnion.mpr ⟨8, by decide, Finset.mem_image.mpr ⟨3, by decide, ?_⟩⟩, ?_⟩,
      ⟨by rw [f3, f1, f2], by rw [f3]; exact h31.symm, by rw [f3, f1, d2, hn],
       by rw [d3, hn], by rw [f3, d1, hn]⟩, fun hb => ?_⟩
    · ext i; fin_cases i <;> (simp [phase3, sig, cor, ind]; try omega)
    · simp [phase3]
    · have := hb.1; simp [phase3] at this

private theorem sigmaFiber_ext {I A : Type*} {p : I → A → Prop} {i j : I}
    {x : {a // p i a}} {y : {a // p j a}} (hi : i = j) (hv : x.val = y.val) :
    (⟨i, x⟩ : Σ k, {a // p k a}) = ⟨j, y⟩ := by
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext hv)

private theorem fiberStep {A : Type*} (w : A → ℕ)
    (finite : ∀ k, Finite {x : A // w x = k}) (m : ℕ) :
    Nat.card {z : ℕ × A // 2 * z.1 + w z.2 = m} =
      ∑ i ∈ Finset.range (m + 1), if 2 ∣ i then Nat.card {x : A // w x = m - i} else 0 := by
  classical
  let F (i : Fin (m + 1)) := {x : A // 2 ∣ (i : ℕ) ∧ w x = m - i}
  let e : {z : ℕ × A // 2 * z.1 + w z.2 = m} ≃ Σ i : Fin (m + 1), F i := {
    toFun := fun ⟨⟨a, x⟩, hx⟩ => ⟨⟨2 * a, by dsimp at hx; omega⟩, ⟨x, by
      change 2 ∣ 2 * a ∧ w x = m - 2 * a
      change 2 * a + w x = m at hx
      exact ⟨by simp, by omega⟩⟩⟩
    invFun := fun ⟨i, x⟩ => ⟨(i.val / 2, x.val), by
      have hi := i.isLt
      obtain ⟨hd, hx⟩ := x.property
      dsimp
      omega⟩
    left_inv := by rintro ⟨⟨a, x⟩, hx⟩; simp
    right_inv := by
      rintro ⟨⟨i, hi⟩, ⟨x, hd, hx⟩⟩
      refine sigmaFiber_ext (p := fun (j : Fin (m + 1)) y => 2 ∣ j.val ∧ w y = m - j.val) ?_ ?_
      · apply Fin.ext
        change 2 * (i / 2) = i
        change 2 ∣ i at hd
        omega
      · rfl
  }
  let _ (i : Fin (m + 1)) : Finite (F i) := by
    have := finite (m - i)
    exact Finite.of_injective (fun (x : F i) => (⟨x.1, x.2.2⟩ : {y : A // w y = m - i}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {y : A // w y = m - i} => z.val) h))
  rw [Nat.card_congr e, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hd : 2 ∣ (i : ℕ)
  · simp only [hd, if_true]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp [hd]))
  · simp only [hd, if_false]
    let _ : IsEmpty (F i) := ⟨fun x => hd x.2.1⟩
    exact Nat.card_of_isEmpty

private theorem single_count (m : ℕ) :
    Nat.card {c : ℕ // 2 * c = m} =
      ∑ i ∈ Finset.range (m + 1), if 2 ∣ i then (if m - i = 0 then 1 else 0) else 0 := by
  classical
  have rhs : (∑ i ∈ Finset.range (m + 1), if 2 ∣ i then (if m - i = 0 then 1 else 0) else 0) =
      if 2 ∣ m then 1 else 0 := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi _
      have : m - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [this]
    · simp
  rw [rhs]
  by_cases hd : 2 ∣ m
  · simp only [hd, if_true]
    let _ : Unique {c : ℕ // 2 * c = m} :=
      ⟨⟨⟨m / 2, by omega⟩⟩, fun c => Subtype.ext (by have := c.2; dsimp; omega)⟩
    exact Nat.card_unique
  · simp only [hd, if_false]
    let _ : IsEmpty {c : ℕ // 2 * c = m} := ⟨fun c => hd ⟨c.1, c.2.symm⟩⟩
    exact Nat.card_of_isEmpty

private theorem weighted_triples (m : ℕ) :
    Nat.card {z : ℕ × ℕ × ℕ // 2 * z.1 + (2 * z.2.1 + 2 * z.2.2) = m} =
    [2, 2, 2].foldr (fun d (next : ℕ → ℕ) j => ∑ i ∈ Finset.range (j + 1),
      if d ∣ i then next (j - i) else 0) (fun j => if j = 0 then 1 else 0) m := by
  classical
  have singleFin (k : ℕ) : Finite {x : ℕ // 2 * x = k} :=
    Finite.of_injective (fun x => (⟨x.val, by have := x.property; omega⟩ : Fin (k + 1)))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  have pairFin (k : ℕ) : Finite {x : ℕ × ℕ // 2 * x.1 + 2 * x.2 = k} :=
    Finite.of_injective (fun x => ((⟨x.val.1, by have := x.property; omega⟩ : Fin (k + 1)),
      (⟨x.val.2, by have := x.property; omega⟩ : Fin (k + 1))))
      (fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)))
  rw [fiberStep (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2) pairFin]
  simp only [List.foldr_cons, List.foldr_nil]
  simp_rw [fiberStep (fun c : ℕ => 2 * c) singleFin, single_count]

private theorem classCount (n : ℕ) (P : Hist → Prop)
    (cover : ∀ h, P h → ∃ a b c : ℕ, 8 + 2 * (a + b + c) = n ∧
      (h = phase1 a b c ∨ h = phase2 a b c ∨ h = phase3 a b c))
    (sound : ∀ a b c : ℕ, 8 + 2 * (a + b + c) = n → ∀ h,
      (h = phase1 a b c ∨ h = phase2 a b c ∨ h = phase3 a b c) → P h) :
    Nat.card {h // P h} = 3 * (if 8 ≤ n then
      [2, 2, 2].foldr (fun d (next : ℕ → ℕ) m => ∑ i ∈ Finset.range (m + 1),
        if d ∣ i then next (m - i) else 0) (fun m => if m = 0 then 1 else 0) (n - 8) else 0) := by
  classical
  let T := {z : ℕ × ℕ × ℕ // 8 + 2 * (z.1 + z.2.1 + z.2.2) = n}
  let draw (i : Fin 3) (z : ℕ × ℕ × ℕ) : Hist :=
    let (a, b, c) := z
    ![phase1 a b c, phase2 a b c, phase3 a b c] i
  have inj (i j : Fin 3) (z z' : ℕ × ℕ × ℕ) (h : draw i z = draw j z') : i = j ∧ z = z' := by
    obtain ⟨a, b, c⟩ := z
    obtain ⟨a', b', c'⟩ := z'
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
    have h7 := congrFun h 7
    clear h
    fin_cases i <;> fin_cases j <;> simp_all [draw, phase1, phase2, phase3]
  let f : (Fin 3 × T) → {h // P h} := fun ⟨i, z⟩ => ⟨draw i z.1, by
    obtain ⟨⟨a, b, c⟩, hw⟩ := z
    apply sound a b c hw
    fin_cases i <;> simp [draw]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, z⟩ ⟨j, z'⟩ hh
      obtain ⟨hij, hzz⟩ := inj i j z.1 z'.1 (congrArg Subtype.val hh)
      exact Prod.ext hij (Subtype.ext hzz)
    · rintro ⟨h, hh⟩
      obtain ⟨a, b, c, hw, hp⟩ := cover h hh
      rcases hp with he | he | he
      · exact ⟨(0, ⟨(a, b, c), hw⟩), Subtype.ext he.symm⟩
      · exact ⟨(1, ⟨(a, b, c), hw⟩), Subtype.ext he.symm⟩
      · exact ⟨(2, ⟨(a, b, c), hw⟩), Subtype.ext he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin]
  by_cases hn : 8 ≤ n
  · rw [if_pos hn, ← weighted_triples]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun z => by omega))
  · rw [if_neg hn]
    let _ : IsEmpty T := ⟨fun z => by have := z.property; omega⟩
    rw [Nat.card_of_isEmpty]

private theorem h2_of_certs
    (adj : Nat → List (Nat × Nat × Nat))
    (s1Tree s2Tree : NatTree)
    (allS1 allS2 : List (List Nat))
    (hS1Tree : s1Tree.eqInOrder (allS1.map s1HeaderKey) = some [])
    (hAllS1 : ∀ ws ∈ allS1, checkS1OneN ws = true)
    (hS1Comp : checkStep1Complete adj s1Tree = true)
    (hS2Tree : s2Tree.eqInOrder (allS2.map s2HeaderKey) = some [])
    (hAllS2 : ∀ ws ∈ allS2, checkS2OneN ws = true)
    (hS2Comp : checkStep2Complete adj s2Tree = true)
    (hSurv1 : ∀ d, 1 ≤ d → d ≤ 8 → ∃ ws, checkSurv1OneN d ws = true)
    (surv2Ws : List Nat) (hSurv2 : checkSurv2OneN surv2Ws = true) :
    OMA.R_oeis_a164735_R1.H2 := by
  intro n
  exact classCount n (fun h => domainP h ∧ live n h ∧ ¬balanced h)
    (fun h hh => unbalanced_cover adj s1Tree s2Tree allS1 allS2 hS1Tree hAllS1 hS1Comp
      hS2Tree hAllS2 hS2Comp hSurv1 surv2Ws hSurv2 hh.2.1 hh.2.2)
    (fun a b c hn h hp => phase_sound a b c n hn h hp)

-- === Section 13: Embedded Exact Farkas Certificates & Kernel Verification ===

-- Reuse balanced constructor shapes in the certificate index trees.
private abbrev treeBlock7 (k0 k1 k2 k3 k4 k5 k6 : Nat) : NatTree :=
  (.node k3 (.node k1 (.node k0 .leaf .leaf) (.node k2 .leaf .leaf)) (.node k5 (.node k4 .leaf .leaf) (.node k6 .leaf .leaf)))

private abbrev treeBlock8 (k0 k1 k2 k3 k4 k5 k6 k7 : Nat) : NatTree :=
  (.node k4 (.node k2 (.node k1 (.node k0 .leaf .leaf) .leaf) (.node k3 .leaf .leaf)) (.node k6 (.node k5 .leaf .leaf) (.node k7 .leaf .leaf)))

private abbrev treeBlock14 (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 : Nat) : NatTree :=
  (.node k7 (.node k3 (.node k1 (.node k0 .leaf .leaf) (.node k2 .leaf .leaf)) (.node k5 (.node k4 .leaf .leaf) (.node k6 .leaf .leaf))) (.node k11 (.node k9 (.node k8 .leaf .leaf) (.node k10 .leaf .leaf)) (.node k13 (.node k12 .leaf .leaf) .leaf)))

private abbrev treeBlock15 (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 : Nat) : NatTree :=
  (.node k7 (.node k3 (.node k1 (.node k0 .leaf .leaf) (.node k2 .leaf .leaf)) (.node k5 (.node k4 .leaf .leaf) (.node k6 .leaf .leaf))) (.node k11 (.node k9 (.node k8 .leaf .leaf) (.node k10 .leaf .leaf)) (.node k13 (.node k12 .leaf .leaf) (.node k14 .leaf .leaf))))

-- Reuse repeated words from the original arithmetic certificates.
private abbrev w0 : Nat := 2533395054723204
private abbrev w1 : Nat := 34907363880222848
private abbrev w2 : Nat := 34922620537315073
private abbrev w3 : Nat := 34907398239961216
private abbrev w4 : Nat := 34951344345333888
private abbrev w5 : Nat := 1970410739433477
private abbrev w6 : Nat := 34951309985595520
private abbrev w7 : Nat := 34907329520484480
private abbrev w8 : Nat := 34995290450706560
private abbrev w9 : Nat := 34913823785746496
private abbrev w10 : Nat := 34920523658953089
private abbrev w11 : Nat := 1132429460954882
private abbrev w12 : Nat := 844545194459267
private abbrev w13 : Nat := 1695379414376194
private abbrev w14 : Nat := 34907432599732416
private abbrev w15 : Nat := 34916125612442113
private abbrev w16 : Nat := 36028968818704960
private abbrev w17 : Nat := 36048520444157697
private abbrev w18 : Nat := 130375435
private abbrev w19 : Nat := 272654091
private abbrev w20 : Nat := 2131507601154
private abbrev w21 : Nat := 34913823785746494
private abbrev w22 : Nat := 34913823911576192
private abbrev w23 : Nat := 34918222222344704
private abbrev w24 : Nat := 36048589167828993
private abbrev w25 : Nat := 1970410739433476
private abbrev w26 : Nat := 34907432598601985
private abbrev w27 : Nat := 34913823783649409
private abbrev w28 : Nat := 276848405
private abbrev w29 : Nat := 130096899
private abbrev w30 : Nat := 34907363879125505
private abbrev w31 : Nat := 34907363879158273
private abbrev w32 : Nat := 281595241037955
private abbrev w33 : Nat := 34907432601796800
private abbrev w34 : Nat := 569479239081729
private abbrev w35 : Nat := 34911727565930881
private abbrev w36 : Nat := 34916125612409345
private abbrev w37 : Nat := 34916125612441857
private abbrev w38 : Nat := 34918222222352384
private abbrev w39 : Nat := 36044190852858368
private abbrev w40 : Nat := 36044190852866048
private abbrev w41 : Nat := 16385
private abbrev w42 : Nat := 34907329519419905
private abbrev w43 : Nat := 34907432598601857
private abbrev w44 : Nat := 34911727565931009
private abbrev w45 : Nat := 36028934460031168
private abbrev w46 : Nat := 36039792533701120
private abbrev w47 : Nat := 16641
private abbrev w48 : Nat := 34907329518370944
private abbrev w49 : Nat := 34907329519419649
private abbrev w50 : Nat := 34907432598602113
private abbrev w51 : Nat := 34911727565930625
private abbrev w52 : Nat := 36028900099228161
private abbrev w53 : Nat := 36028968818671617
private abbrev w54 : Nat := 36092572317458443
private abbrev w55 : Nat := 562967138533506
private abbrev w56 : Nat := 567399544782978
private abbrev w57 : Nat := 567399546880258
private abbrev w58 : Nat := 1693258645209473
private abbrev w59 : Nat := 134291203
private abbrev w60 : Nat := 270556931
private abbrev w61 : Nat := 34907398238863873
private abbrev w62 : Nat := 34918222222344576
private abbrev w63 : Nat := 36083773808369666
private abbrev w64 : Nat := 36136555467087893
private abbrev w65 : Nat := 562950221881355
private abbrev w66 : Nat := 8830851292931
private abbrev w67 : Nat := 34907329519387137
private abbrev w68 : Nat := 34907329519419777
private abbrev w69 : Nat := 34907398238896641
private abbrev w70 : Nat := 34907501319176320
private abbrev w71 : Nat := 34909494188179518
private abbrev w72 : Nat := 34913823785746563
private abbrev w73 : Nat := 36028968818672001
private abbrev w74 : Nat := 36061784108490498
private abbrev w75 : Nat := 36088174002380803
private abbrev w76 : Nat := 36132157152010253
private abbrev w77 : Nat := 36136555467087886
private abbrev w78 : Nat := 268459778
private abbrev w79 : Nat := 563001498271874
private abbrev w80 : Nat := 130080514
private abbrev w81 : Nat := 272833507754115
private abbrev w82 : Nat := 34909494192373822
private abbrev w83 : Nat := 34911727565898241
private abbrev w84 : Nat := 34922688325615744
private abbrev w85 : Nat := 35015053875208214
private abbrev w86 : Nat := 36028865739489793
private abbrev w87 : Nat := 36028900099228033
private abbrev w88 : Nat := 130113281
private abbrev w89 : Nat := 9280341484209542
private abbrev w90 : Nat := 281578324369411
private abbrev w91 : Nat := 16897
private abbrev w92 : Nat := 2131239149313
private abbrev w93 : Nat := 34909494190276670
private abbrev w94 : Nat := 34911830646210688
private abbrev w95 : Nat := 34913823783649342
private abbrev w96 : Nat := 34913823783649344
private abbrev w97 : Nat := 34916125612441729
private abbrev w98 : Nat := 34920523658952833
private abbrev w99 : Nat := 34920523658952961
private abbrev w100 : Nat := 34922620268855680
private abbrev w101 : Nat := 34938115843948544
private abbrev w102 : Nat := 34997357536141458
private abbrev w103 : Nat := 35001790206648064
private abbrev w104 : Nat := 35032578411388698
private abbrev w105 : Nat := 36028865739456513
private abbrev w106 : Nat := 36028968819753150
private abbrev w107 : Nat := 36044190852858240
private abbrev w108 : Nat := 36046423565762817
private abbrev w109 : Nat := 36046423565795457
private abbrev w110 : Nat := 36046423565795713
private abbrev w111 : Nat := 36048589163634433
private abbrev w112 : Nat := 36079375761858562
private abbrev w113 : Nat := 36088174002495492
private abbrev w114 : Nat := 36096901908750092
private abbrev w115 : Nat := 36140885058379542
private abbrev w116 : Nat := 1130297955451070
private abbrev w117 : Nat := 1697680979992323
private abbrev w118 : Nat := 2814784934248768
private abbrev w119 : Nat := 8163238207291968
private abbrev w120 : Nat := 9843394523170624
private abbrev w121 : Nat := 9852190611965502
private abbrev w122 : Nat := 4467164520195
private abbrev w123 : Nat := 6529285660417
private abbrev w124 : Nat := 562967140630658
private abbrev w125 : Nat := 580542414217220
private abbrev w126 : Nat := 835782926369086
private abbrev w127 : Nat := 845266793007936
private abbrev w128 : Nat := 10415175468320702
private abbrev w129 : Nat := 12103922243077696
private abbrev w130 : Nat := 12667112716764864
private abbrev w131 : Nat := 13230097044572094
private abbrev w132 : Nat := 13230097044604736
private abbrev w133 : Nat := 15473237675740224
private abbrev w134 : Nat := 34907363879158145
private abbrev w135 : Nat := 34907363880222912
private abbrev w136 : Nat := 34907432599699584
private abbrev w137 : Nat := 34946946298806272
private abbrev w138 : Nat := 34951309983498240
private abbrev w139 : Nat := 34955811111321728
private abbrev w140 : Nat := 34962205371974400
private abbrev w141 : Nat := 34984196946796303
private abbrev w142 : Nat := 35019383470694423
private abbrev w143 : Nat := 36028900099195393
private abbrev w144 : Nat := 36028968818672192
private abbrev w145 : Nat := 36028968819753152
private abbrev w146 : Nat := 36044190852865792
private abbrev w147 : Nat := 36046423565762945
private abbrev w148 : Nat := 36101299686809355
private abbrev w149 : Nat := 36105767258119948
private abbrev w150 : Nat := 36123358911488012
private abbrev w151 : Nat := 36145352097013783
private abbrev w152 : Nat := 36154148726939673
private abbrev w153 : Nat := 130089088
private abbrev w154 : Nat := 536895492

private def adjTable (u : Nat) : List (Nat × Nat × Nat) :=
  if u < 42 then
    if u < 21 then
      if u < 10 then
        if u < 5 then
          if u < 2 then
            if u < 1 then
              [(75,6,1), (21,6,2), (33,6,3), (41,6,4), (45,6,5), (41,6,6), (79,7,1), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (49,7,6)]
            else
              [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (64,8,5), (65,8,5), (60,8,6), (61,8,6), (57,8,7), (41,8,8)]
          else
            if u < 3 then
              [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (53,7,5), (49,7,6), (41,7,7), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (65,8,5), (61,8,6)]
            else
              if u < 4 then
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6), (5,9,7), (1,9,8)]
              else
                [(71,5,1), (17,5,2), (29,5,3), (37,5,4), (41,5,5), (75,6,1), (21,6,2), (33,6,3), (41,6,4), (79,7,1), (25,7,2), (41,7,3), (49,7,4), (53,7,5)]
        else
          if u < 7 then
            if u < 6 then
              [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (60,8,4), (61,8,4), (65,8,5), (61,8,6), (57,8,7)]
            else
              [(74,6,1), (75,6,1), (20,6,2), (21,6,2), (33,6,3), (41,6,4), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4), (65,8,5)]
          else
            if u < 8 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6), (5,9,7)]
            else
              if u < 9 then
                [(75,4,1), (21,4,2), (41,4,4), (71,5,1), (17,5,2), (75,6,1), (21,6,2), (33,6,3), (79,7,1), (25,7,2), (41,7,3), (49,7,4)]
              else
                [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (60,8,4), (61,8,4), (65,8,5), (61,8,6)]
      else
        if u < 15 then
          if u < 12 then
            if u < 11 then
              [(70,5,1), (71,5,1), (16,5,2), (17,5,2), (74,6,1), (75,6,1), (21,6,2), (41,6,4), (78,7,1), (79,7,1), (25,7,2), (41,7,3), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
            else
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
          else
            if u < 13 then
              [(41,3,3), (75,4,1), (41,4,4), (71,5,1), (17,5,2), (75,6,1), (21,6,2), (33,6,3), (79,7,1), (25,7,2), (41,7,3), (49,7,4)]
            else
              if u < 14 then
                [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (60,8,4), (61,8,4), (64,8,5), (65,8,5), (57,8,7), (41,8,8)]
              else
                [(32,4,3), (71,5,1), (29,5,3), (37,5,4), (74,6,1), (75,6,1), (21,6,2), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4)]
        else
          if u < 18 then
            if u < 16 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (5,9,7), (1,9,8)]
            else
              if u < 17 then
                [(75,6,1), (33,6,3), (45,6,5), (41,6,6), (79,7,1), (41,7,3), (53,7,5), (49,7,6)]
              else
                [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
          else
            if u < 19 then
              [(79,7,1), (25,7,2), (41,7,3), (49,7,4), (83,8,1), (41,8,2), (57,8,3), (61,8,4)]
            else
              if u < 20 then
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
              else
                [(74,6,1), (20,6,2), (78,7,1), (24,7,2)]
    else
      if u < 31 then
        if u < 26 then
          if u < 23 then
            if u < 22 then
              [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3)]
            else
              [(79,7,1), (41,7,3), (49,7,4), (53,7,5), (83,8,1), (57,8,3), (61,8,4), (65,8,5)]
          else
            if u < 24 then
              [(43,9,1), (1,9,2), (5,9,3)]
            else
              if u < 25 then
                [(74,6,1), (32,6,3), (40,6,4), (78,7,1), (40,7,3), (48,7,4)]
              else
                [(82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4), (65,8,5), (61,8,6)]
        else
          if u < 28 then
            if u < 27 then
              [(79,7,1), (25,7,2), (41,7,3), (53,7,5), (49,7,6), (83,8,1), (41,8,2), (57,8,3), (65,8,5), (61,8,6)]
            else
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
          else
            if u < 29 then
              [(75,4,1), (33,4,3), (41,4,4), (71,5,1), (29,5,3), (37,5,4), (79,7,1), (41,7,3), (49,7,4)]
            else
              if u < 30 then
                [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3)]
              else
                [(75,6,1), (21,6,2), (33,6,3), (79,7,1), (25,7,2), (41,7,3), (83,8,1), (41,8,2), (57,8,3)]
      else
        if u < 36 then
          if u < 33 then
            if u < 32 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4)]
            else
              [(74,4,1), (20,4,2), (70,5,1), (16,5,2), (78,7,1), (24,7,2)]
          else
            if u < 34 then
              [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
            else
              if u < 35 then
                [(75,6,1), (33,6,3), (41,6,4), (79,7,1), (41,7,3), (49,7,4), (83,8,1), (57,8,3), (61,8,4)]
              else
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5)]
        else
          if u < 39 then
            if u < 37 then
              [(83,2,1), (41,2,2), (79,3,1), (25,3,2), (71,5,1), (17,5,2), (79,7,1), (25,7,2)]
            else
              if u < 38 then
                [(74,6,1), (75,6,1), (21,6,2), (32,6,3), (33,6,3), (40,6,4), (41,6,4), (45,6,5), (41,6,6), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (65,8,5)]
              else
                [(71,5,1), (17,5,2), (75,6,1), (21,6,2), (79,7,1), (25,7,2), (83,8,1), (41,8,2)]
          else
            if u < 40 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
            else
              if u < 41 then
                [(43,1,1), (78,3,1), (40,3,3), (70,5,1), (28,5,3), (40,5,5), (78,7,1), (40,7,3), (52,7,5), (40,7,7)]
              else
                [(71,5,1), (36,5,4), (37,5,4), (41,5,5), (74,6,1), (75,6,1), (21,6,2), (32,6,3), (33,6,3), (41,6,4), (41,6,6), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (41,7,7), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (65,8,5), (61,8,6), (57,8,7), (41,8,8)]
  else
    if u < 63 then
      if u < 52 then
        if u < 47 then
          if u < 44 then
            if u < 43 then
              [(71,5,1), (41,5,5), (75,6,1), (21,6,2), (33,6,3), (41,6,6), (79,7,1), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (41,7,7), (83,8,1), (41,8,2), (57,8,3), (61,8,4), (65,8,5), (61,8,6), (57,8,7), (41,8,8)]
            else
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6), (5,9,7), (1,9,8), (40,9,9), (41,9,9)]
          else
            if u < 45 then
              [(83,2,1), (41,2,2), (79,3,1), (25,3,2), (71,5,1), (17,5,2), (79,7,1), (25,7,2)]
            else
              if u < 46 then
                [(70,5,1), (71,5,1), (16,5,2), (17,5,2), (28,5,3), (29,5,3), (37,5,4), (41,5,5), (74,6,1), (75,6,1), (20,6,2), (21,6,2), (32,6,3), (33,6,3), (41,6,4), (45,6,5), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
              else
                [(75,6,1), (33,6,3), (41,6,6), (79,7,1), (41,7,3), (49,7,4), (83,8,1), (57,8,3), (61,8,4), (65,8,5)]
        else
          if u < 49 then
            if u < 48 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5)]
            else
              [(74,4,1), (20,4,2), (70,5,1), (16,5,2), (78,7,1), (24,7,2)]
          else
            if u < 50 then
              [(74,6,1), (75,6,1), (20,6,2), (21,6,2), (33,6,3), (41,6,4), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
            else
              if u < 51 then
                [(79,7,1), (25,7,2), (83,8,1), (41,8,2)]
              else
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4)]
      else
        if u < 57 then
          if u < 54 then
            if u < 53 then
              [(75,4,1), (33,4,3), (41,4,4), (71,5,1), (29,5,3), (37,5,4), (79,7,1), (41,7,3), (49,7,4)]
            else
              [(74,6,1), (75,6,1), (20,6,2), (21,6,2), (32,6,3), (33,6,3), (41,6,4), (45,6,5), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4)]
          else
            if u < 55 then
              [(79,7,1), (25,7,2), (83,8,1), (41,8,2)]
            else
              if u < 56 then
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5)]
              else
                [(74,6,1), (32,6,3), (40,6,4), (78,7,1), (40,7,3), (48,7,4)]
        else
          if u < 60 then
            if u < 58 then
              [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (49,7,6), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4), (65,8,5), (61,8,6)]
            else
              if u < 59 then
                [(83,8,1), (41,8,2), (57,8,3), (61,8,4)]
              else
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
          else
            if u < 61 then
              [(74,6,1), (20,6,2), (78,7,1), (24,7,2)]
            else
              if u < 62 then
                [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (65,8,5)]
              else
                [(83,8,1), (41,8,2), (57,8,3)]
    else
      if u < 73 then
        if u < 68 then
          if u < 65 then
            if u < 64 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5)]
            else
              [(75,6,1), (33,6,3), (45,6,5), (41,6,6), (79,7,1), (41,7,3), (53,7,5), (49,7,6)]
          else
            if u < 66 then
              [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (48,7,4), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (60,8,4), (61,8,4), (65,8,5)]
            else
              if u < 67 then
                [(83,8,1), (41,8,2), (57,8,3)]
              else
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6)]
        else
          if u < 70 then
            if u < 69 then
              [(41,3,3), (75,4,1), (41,4,4), (71,5,1), (17,5,2), (75,6,1), (21,6,2), (33,6,3), (79,7,1), (25,7,2), (41,7,3), (49,7,4)]
            else
              [(74,4,1), (75,4,1), (32,4,3), (41,4,4), (70,5,1), (71,5,1), (28,5,3), (29,5,3), (37,5,4), (74,6,1), (75,6,1), (20,6,2), (21,6,2), (33,6,3), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4)]
          else
            if u < 71 then
              [(83,8,1), (57,8,3), (65,8,5), (57,8,7), (41,8,8)]
            else
              if u < 72 then
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4)]
              else
                [(75,4,1), (21,4,2), (41,4,4), (71,5,1), (17,5,2), (75,6,1), (21,6,2), (33,6,3), (79,7,1), (25,7,2), (41,7,3), (49,7,4)]
      else
        if u < 78 then
          if u < 75 then
            if u < 74 then
              [(70,5,1), (71,5,1), (16,5,2), (17,5,2), (29,5,3), (74,6,1), (75,6,1), (20,6,2), (21,6,2), (33,6,3), (41,6,4), (78,7,1), (79,7,1), (25,7,2), (41,7,3), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4)]
            else
              [(82,8,1), (40,8,2)]
          else
            if u < 76 then
              [(43,9,1), (1,9,2), (5,9,3), (9,9,4)]
            else
              if u < 77 then
                [(71,5,1), (17,5,2), (29,5,3), (37,5,4), (41,5,5), (75,6,1), (21,6,2), (33,6,3), (41,6,4), (79,7,1), (25,7,2), (41,7,3), (49,7,4), (53,7,5)]
              else
                [(74,6,1), (75,6,1), (20,6,2), (21,6,2), (33,6,3), (41,6,4), (78,7,1), (79,7,1), (24,7,2), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (57,8,3), (61,8,4), (65,8,5)]
        else
          if u < 81 then
            if u < 79 then
              [(82,8,1), (56,8,3), (60,8,4)]
            else
              if u < 80 then
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5)]
              else
                [(75,6,1), (21,6,2), (33,6,3), (41,6,4), (45,6,5), (41,6,6), (79,7,1), (25,7,2), (41,7,3), (49,7,4), (53,7,5), (49,7,6)]
          else
            if u < 82 then
              [(78,7,1), (79,7,1), (24,7,2), (25,7,2), (40,7,3), (41,7,3), (49,7,4), (53,7,5), (49,7,6), (41,7,7), (82,8,1), (83,8,1), (40,8,2), (41,8,2), (56,8,3), (57,8,3), (61,8,4), (65,8,5), (61,8,6), (57,8,7)]
            else
              if u < 83 then
                [(82,8,1), (56,8,3), (64,8,5), (60,8,6)]
              else
                [(43,9,1), (1,9,2), (5,9,3), (9,9,4), (13,9,5), (9,9,6), (5,9,7)]
private def s1TreeData : NatTree := (.node 12552 (.node 7190 (.node 3732 (.node 2060 (.node 1365 (.node 564 (treeBlock15 183 186 189 192 195 198 213 216 219 222 225 228 233 552 561) (treeBlock14 822 825 828 831 852 855 858 863 866 1199 1353 1356 1359 1362)) (.node 1758 (treeBlock14 1383 1386 1389 1392 1397 1400 1413 1416 1419 1422 1425 1430 1433 1755) (treeBlock14 1761 1766 1989 1992 1997 2000 2019 2022 2025 2030 2033 2049 2052 2055))) (.node 2966 (.node 2586 (treeBlock14 2063 2066 2396 2399 2523 2526 2531 2532 2553 2556 2561 2564 2567 2583) (treeBlock14 2589 2594 2597 2600 2613 2616 2619 2622 2627 2630 2633 2955 2958 2963)) (.node 3249 (treeBlock14 3161 3164 3167 3186 3191 3192 3197 3200 3216 3219 3224 3227 3230 3233) (treeBlock14 3252 3257 3260 3263 3266 3593 3596 3599 3695 3698 3699 3723 3728 3731)))) (.node 5349 (.node 4386 (.node 3827 (treeBlock15 3753 3756 3761 3764 3767 3783 3786 3789 3794 3797 3800 3813 3816 3819 3822) (treeBlock14 3830 3833 4160 4161 4164 4325 4328 4330 4334 4353 4358 4359 4362 4367)) (.node 4790 (treeBlock14 4391 4394 4397 4400 4419 4424 4427 4430 4433 4452 4457 4460 4463 4466) (treeBlock14 4799 4983 4988 4989 4994 4995 4998 5013 5018 5019 5024 5025 5028 5033))) (.node 6214 (.node 5649 (treeBlock14 5352 5357 5360 5363 5366 5613 5616 5619 5622 5627 5630 5633 5643 5646) (treeBlock14 5652 5657 5660 5663 5666 5993 5996 5999 6184 6187 6191 6194 6197 6200)) (.node 6819 (treeBlock14 6217 6221 6224 6227 6230 6233 6549 6554 6557 6560 6563 6566 6813 6818) (treeBlock14 6822 6825 6830 6833 6843 6848 6849 6852 6855 6860 6863 6866 7184 7187))))) (.node 10383 (.node 8933 (.node 8046 (.node 7433 (treeBlock15 7193 7196 7199 7384 7388 7390 7393 7397 7400 7414 7418 7420 7423 7427 7430) (treeBlock14 7749 7752 7755 7758 7763 7766 8013 8016 8019 8024 8025 8028 8033 8043)) (.node 8558 (treeBlock14 8049 8054 8055 8058 8063 8066 8393 8396 8399 8523 8528 8529 8532 8553) (treeBlock14 8559 8562 8567 8582 8613 8618 8619 8622 8627 8630 8633 8922 8927 8930))) (.node 9593 (.node 9219 (treeBlock14 8949 8954 8957 8960 8963 8966 9183 9186 9189 9194 9197 9200 9213 9216) (treeBlock14 9224 9227 9230 9233 9243 9246 9249 9254 9257 9260 9263 9266 9587 9590)) (.node 9821 (treeBlock14 9596 9599 9724 9727 9731 9734 9754 9757 9761 9764 9767 9782 9814 9817) (treeBlock14 9824 9827 9830 9833 10122 10125 10130 10133 10149 10152 10157 10160 10163 10166)))) (.node 11567 (.node 10953 (.node 10452 (treeBlock15 10388 10389 10392 10397 10400 10413 10418 10419 10422 10427 10430 10433 10443 10448 10449) (treeBlock14 10457 10460 10463 10466 10790 10793 10796 10799 10863 10866 10893 10896 10901 10922)) (.node 11298 (treeBlock14 10956 10961 10964 10967 10982 11013 11016 11021 11024 11027 11030 11033 11286 11295) (treeBlock14 11319 11322 11327 11330 11333 11352 11355 11360 11363 11366 11553 11556 11561 11564))) (.node 12154 (.node 11646 (treeBlock14 11583 11586 11591 11594 11597 11600 11613 11616 11621 11624 11627 11630 11633 11643) (treeBlock14 11651 11654 11657 11660 11663 11666 11993 11996 11999 12062 12094 12098 12100 12122)) (.node 12392 (treeBlock14 12158 12160 12164 12166 12182 12214 12218 12220 12224 12226 12230 12232 12332 12362) (treeBlock14 12422 12453 12458 12461 12465 12486 12492 12497 12498 12519 12522 12525 12530 12531)))))) (.node 18233 (.node 14949 (.node 13727 (.node 12855 (.node 12789 (treeBlock15 12555 12558 12561 12564 12632 12662 12692 12722 12753 12758 12761 12764 12765 12783 12786) (treeBlock14 12794 12797 12798 12813 12816 12819 12822 12825 12830 12831 12843 12846 12849 12852)) (.node 13382 (treeBlock14 12858 12861 12864 13263 13266 13293 13296 13301 13322 13353 13356 13361 13364 13367) (treeBlock14 13413 13416 13421 13424 13427 13430 13433 13662 13665 13692 13695 13700 13719 13724))) (.node 14390 (.node 14013 (treeBlock14 13730 13733 13749 13752 13757 13760 13763 13766 13983 13988 13989 13994 13997 13998) (treeBlock14 14018 14019 14022 14027 14030 14033 14043 14048 14049 14052 14055 14060 14063 14066)) (.node 14617 (treeBlock14 14393 14396 14399 14524 14527 14531 14534 14554 14557 14561 14564 14567 14582 14614) (treeBlock14 14621 14624 14627 14630 14633 14889 14892 14897 14900 14919 14922 14927 14930 14933)))) (.node 16433 (.node 15758 (.node 15254 (treeBlock15 14952 14957 14960 14963 14966 15213 15216 15221 15224 15227 15230 15233 15243 15246 15251) (treeBlock14 15257 15260 15263 15266 15587 15590 15593 15596 15599 15723 15728 15729 15732 15753)) (.node 16122 (treeBlock14 15759 15762 15767 15782 15813 15818 15819 15822 15827 15830 15833 16092 16095 16100) (treeBlock14 16125 16130 16133 16152 16157 16160 16163 16166 16413 16416 16421 16424 16427 16430))) (.node 17333 (.node 16990 (treeBlock14 16443 16446 16451 16454 16457 16460 16463 16466 16790 16793 16796 16799 16984 16988) (treeBlock14 16993 16997 17000 17014 17018 17020 17023 17027 17030 17033 17319 17322 17325 17328)) (.node 17993 (treeBlock14 17349 17352 17355 17358 17363 17366 17643 17646 17649 17652 17657 17660 17663 17666) (treeBlock14 17996 17999 18184 18187 18191 18194 18197 18200 18214 18217 18221 18224 18227 18230))))) (.node 21786 (.node 20556 (.node 19424 (.node 18863 (treeBlock15 18522 18525 18530 18533 18552 18555 18560 18563 18566 18843 18846 18849 18854 18857 18860) (treeBlock14 18866 19190 19193 19196 19199 19383 19388 19389 19394 19395 19398 19413 19418 19419)) (.node 20057 (treeBlock14 19425 19428 19433 19725 19730 19733 19755 19760 19763 19766 20043 20046 20049 20054) (treeBlock14 20060 20063 20066 20393 20396 20399 20495 20498 20499 20523 20528 20531 20532 20553))) (.node 20930 (.node 20630 (treeBlock14 20561 20564 20567 20583 20586 20589 20594 20597 20600 20613 20616 20619 20622 20627) (treeBlock14 20633 20828 20830 20832 20858 20862 20867 20889 20894 20897 20900 20919 20924 20927)) (.node 21587 (treeBlock14 20933 20952 20957 20960 20963 20966 21243 21248 21249 21254 21255 21260 21261 21264) (treeBlock14 21590 21593 21596 21599 21723 21726 21731 21732 21753 21756 21761 21764 21767 21783)))) (.node 23033 (.node 22444 (.node 22092 (treeBlock15 21789 21794 21797 21800 21813 21816 21819 21822 21827 21830 21833 22059 22064 22067 22089) (treeBlock14 22097 22100 22116 22119 22124 22127 22130 22133 22149 22152 22157 22160 22163 22166)) (.node 22959 (treeBlock14 22447 22451 22454 22457 22460 22463 22466 22787 22790 22793 22796 22799 22953 22956) (treeBlock14 22962 22965 22983 22986 22989 22992 22997 23000 23013 23016 23019 23022 23025 23030))) (.node 24189 (.node 23366 (treeBlock14 23289 23292 23297 23300 23319 23322 23325 23330 23333 23349 23352 23355 23360 23363) (treeBlock14 23644 23648 23650 23653 23657 23660 23663 23666 23990 23993 23996 23999 24183 24186)) (.node 24552 (treeBlock14 24192 24195 24198 24213 24216 24219 24222 24225 24228 24233 24522 24525 24528 24531) (treeBlock14 24555 24558 24561 24566 24844 24848 24850 24854 24856 24859 24863 24866 25196 25199)))))))
private def s2TreeData : NatTree := (.node 52907015 (.node 47248839 (.node 41955463 (.node 35742279 (.node 33202065 (.node 20375888 (treeBlock8 14435459 14493059 14505859 14550659 14576259 14608259 14646659 20375312) (treeBlock7 27990594 28048194 28688194 33176465 33188689 33188753 33189265)) (.node 35677703 (treeBlock8 33207249 33208465 33228767 34390594 34448194 34972994 34979395 35088194) (treeBlock7 35678279 35678855 35684103 35684679 35685255 35735879 35736455))) (.node 41443460 (.node 39628767 (treeBlock8 35742855 35748679 35749255 35755079 35755655 35761479 35762055 39563928) (treeBlock7 41315463 41373063 41385863 41430663 41437703 41438279 41438855)) (.node 41502855 (treeBlock8 41444103 41444679 41445255 41456263 41488263 41495879 41496455 41502279) (treeBlock7 41508679 41509255 41515079 41515655 41521479 41522055 41526663)))) (.node 45975248 (.node 42724679 (.node 42646530 (treeBlock8 42006530 42013063 42019331 42019463 42020167 42070663 42128263 42595463) (treeBlock7 42653063 42665863 42710663 42717703 42718279 42718855 42724103)) (.node 42789255 (treeBlock8 42725255 42736263 42768263 42775879 42776455 42782279 42782855 42788679) (treeBlock7 42795079 42795655 42801479 42802055 42806663 45963736 45963928))) (.node 47190663 (.node 47069639 (treeBlock8 45975312 45975888 45975952 45981584 45982224 46028767 46485888 46556288) (treeBlock7 47075463 47076039 47126530 47133063 47133639 47145863 47146439)) (treeBlock15 47191239 47197639 47197703 47198279 47198855 47202756 47203396 47204039 47204103 47204679 47205255 47216263 47216839 47248194 47248263)))) (.node 48485255 (.node 47895879 (.node 47775239 (.node 47281479 (treeBlock8 47255879 47256455 47262279 47262855 47268679 47269255 47275079 47275655) (treeBlock7 47282055 47286663 47287239 47773063 47773639 47774535 47774855)) (.node 47838343 (treeBlock8 47830663 47831239 47832135 47832455 47832839 47837639 47837703 47838279) (treeBlock7 47838855 47888194 47888263 47888839 47889735 47890055 47890439))) (.node 48420679 (.node 48413639 (treeBlock8 47895943 47896071 47896455 47902279 47902343 47902855 48286849 48406530) (treeBlock7 48414535 48414855 48415239 48419331 48419527 48420039 48420103)) (treeBlock15 48421255 48471239 48472135 48472449 48472455 48472839 48477639 48477703 48478279 48478849 48478855 48484039 48484103 48484679 48484807))) (.node 52428703 (.node 49835079 (.node 48542407 (treeBlock8 48528839 48529735 48530055 48530439 48535879 48536007 48536455 48542279) (treeBlock7 48542855 49815879 49816455 49822279 49822855 49828679 49829255)) (.node 52388820 (treeBlock8 49835655 49841479 49842055 52363640 52388052 52388180 52388244 52388692) (treeBlock7 52388884 52428319 52428383 52428447 52428511 52428575 52428639))) (.node 52830215 (.node 52812303 (treeBlock8 52428767 52556301 52556365 52556429 52556493 52556557 52556621 52556685) (treeBlock7 52812367 52812431 52827654 52828934 52829575 52829639 52830214)) (treeBlock15 52835463 52835975 52836039 52836615 52876303 52876367 52876431 52887815 52893063 52893575 52893639 52894215 52905863 52906375 52906439))))) (.node 54245255 (.node 53604103 (.node 53016455 (.node 52964615 (.node 52957575 (treeBlock8 52940303 52940367 52940431 52940495 52950663 52951175 52951239 52951815) (treeBlock7 52957639 52958215 52962756 52963396 52963460 52963975 52964039)) (.node 53004559 (treeBlock8 52976263 52976775 52976839 52977415 53004303 53004367 53004431 53004495) (treeBlock7 53004623 53008263 53008775 53008839 53009415 53015815 53015879))) (.node 53580303 (.node 53035655 (treeBlock8 53022215 53022279 53022855 53028615 53028679 53029255 53035015 53035079) (treeBlock7 53041415 53041479 53042055 53046663 53047175 53047239 53047815)) (.node 53597575 (treeBlock8 53580367 53580431 53580495 53590663 53591175 53591239 53591815 53592839) (treeBlock7 53597639 53597703 53598215 53598279 53598855 53603975 53604039)))) (.node 53662855 (.node 53644623 (.node 53611015 (treeBlock8 53604167 53604615 53604679 53604743 53605255 53610375 53610439 53610503) (treeBlock7 53611079 53611655 53644303 53644367 53644431 53644495 53644559)) (.node 53656007 (treeBlock8 53648263 53648775 53648839 53649415 53650439 53655815 53655879 53655943) (treeBlock7 53656071 53656455 53656519 53662215 53662279 53662343 53662407))) (.node 54220495 (.node 53675079 (treeBlock8 53662919 53668615 53668679 53668743 53668807 53669255 53669319 53675015) (treeBlock7 53675143 53675207 53675655 53675719 54220303 54220367 54220431)) (treeBlock15 54230663 54231239 54231815 54232839 54237639 54237703 54238215 54238279 54238855 54244039 54244103 54244167 54244615 54244679 54244743)))) (.node 54949255 (.node 54860367 (.node 54302215 (.node 54289415 (treeBlock8 54284303 54284367 54284431 54284495 54284559 54284623 54288263 54288839) (treeBlock7 54290439 54295815 54295879 54295943 54296007 54296071 54296455)) (.node 54308743 (treeBlock8 54302279 54302343 54302407 54302855 54302919 54302983 54308615 54308679) (treeBlock7 54308807 54309255 54309319 54309383 54796301 54860301 54860303))) (.node 54924431 (.node 54878279 (treeBlock8 54860431 54860493 54860495 54870663 54871815 54872839 54877703 54878215) (treeBlock7 54878855 54884103 54884615 54884679 54885255 54924303 54924367)) (treeBlock15 54924495 54924559 54924623 54928263 54929415 54930439 54935815 54935879 54936455 54942215 54942279 54942855 54942919 54948615 54948679))) (.node 55589319 (.node 55564303 (.node 55517703 (treeBlock8 54949319 54949383 54949447 55500303 55500367 55500431 55511815 55512839) (treeBlock7 55518215 55518279 55518855 55524103 55524615 55524679 55525255)) (.node 55576455 (treeBlock8 55564367 55564431 55564559 55564623 55569415 55570439 55575815 55575879) (treeBlock7 55582215 55582279 55582855 55582919 55588615 55588679 55589255))) (.node 56204623 (.node 56164679 (treeBlock8 56140303 56140367 56140495 56152839 56157703 56158279 56158855 56164103) (treeBlock7 56165255 56170503 56171079 56171655 56204303 56204367 56204495)) (treeBlock15 56210439 56215879 56216455 56222279 56222855 56228679 56229255 56235079 56235655 56652303 56716303 56780303 56780495 56844303 56844495))))))
private def s1Chunk0 : List (List Nat) := [[114349490307072,w0,w9,w66], [167126316875776,580547509223553,281629602873664,w23,538992388], [57175422533632,w0,w96,538992388], [2251800900009984,w24,0], [1688851215024128,2199962820609], [1125901530038272,134258689], [114349492404224,w0,w9,w66], [87961481773056,w0,w9,w66], [57175424630784,w0,w96,538992388], [2251800902107136,w24,0], [1688851217121280,2199962820609], [1125901532135424,134258689], [175992473649152,w51,0], [101156160290816,96773673550082,1125934538129793,4432808976387], [562951849263104,7938], [562952117698560,7938], [35185460510848,w53,w24,32769], [2814751123964032,w146,8196], [1125901532135552,134258689], [562951847149696,8193], [2814750857625728,w40,w154], [1688851219218560,6598009331713,1], [1125901534232704,4398449205249], [175992475746432,36028865739489409,w78], [175992744181888,w51,0], [175993014730880,w51,0], [114349488209921,w0,w9,w66], [65971245023233,1139099416133761,563001502466496,w23,538992388], [65971513458689,34907432598634625,6598277783554,2], [2251800897912833,w24,0], [562951306084353,8194], [114349490307073,w0,w9,w66], [70369293631489,580547509223553,281629602873664,w23,538992388], [70369562066945,34907432598634625,6598277783554,2], [2251800900009985,w24,0], [158399748636673,w32,1125917088825360,4398445027073], [158400017072129,w55,7939], [114349492404225,w0,w9,w66], [70369295728641,1130306812772481,1407410317361216,2251817002992064,w2,32897], [61573471141889,w0,36039723692589120,w59], [2251800902107137,w24,0], [1688851217121281,2199962820609], [158400019169281,w55,7939], [158400287604737,w97,0], [70370103148545,36037627472740737,0], [562951580827649,7939], [562951849263105,7939], [158400558153729,w37,0], [57175422533761,w5,36037627472773696,0], [61573737480321,w25,2199562223680], [66040771903617,1130302786207745,36044121737003072,8830721237124], [3984700481732737,567348129955968,2199562223680], [57175424630913,w5,36037627472773696,0], [61573739577473,w25,2199562223680], [2814751123964033,w146,8196], [158400019169409,35201557201026,w105,268459779], [158400287604865,w97,0], [57175426728065,w0,36037627473821888,0], [2814750857625729,w40,w154], [1688851219218561,6598009331713,1], [158400021266561,1125917091954818,4398445027328], [44051080413313,36037627472773249,0], [44051348848769,36037627472773249,0], [158400560251009,w37,0], [158400828686465,w97,0], [114349486112770,w0,w9,w66], [87961475481602,w0,36044121734905920,w41], [136408975015938,w0,281509605228608,34922551549378944,32897], [1125900988973058,134275074], [114349488209922,w0,w9,w66], [65971245023234,34907432598634625,6598277783298,2], [136408977113090,w0,272816591421504,34922551549378944,32897], [136409245548546,w0,281509605130304,6529554071808,1], [136409513984002,w124,7940], [14724660000194562,w39,1398614224019460,1130348965495230,w100,16513], [87961479675906,w0,w9,130097155], [61573469044738,w0,2199830659136], [136409247645698,w0,272816591323200,6529554071808,1], [136409516081154,w32,w153], [136409784516610,w10,0], [114349492404226,w0,w9,w66], [149534132928514,87978117431426,w0,w96,270556932]]
private theorem s1Chunk0_ok : s1Chunk0.all checkS1OneN = true := by decide +kernel
private def s1Chunk1 : List (List Nat) := [[96757843230722,w0,2199830659134], [2251800902107138,w24,0], [136409518178306,w32,w153], [136409786613762,w10,0], [136410055049218,w98,0], [562951312392194,7940], [562951580827650,7940], [136410057162754,w10,0], [136410325598210,w10,0], [92428512002178,1130301444030465,36591850053714110,567348666900225,2], [136409245548674,w5,2256201619341888,272679152222270,1125917093019673,576144764117120,1], [3456934629867650,567348129955968,2199830659136], [65971247120514,21995602280449,2533395054723262,33783594285531200,10927604817666,32898], [136408979210370,w5,2256203498390080,272679152238654,33787924006830592,8830989672196], [65971783991426,36042025519251457,0], [17530683467497602,w107,2130305876864,563000965595138,134267008], [136409784516738,w10,0], [35184923639938,21995602280449,2533395054723262,281578324574272,36039723818418816,8796491554819], [35185192075394,2256203766792193,36044190185947198,w41], [136409249742978,w5,4400195043904,272816591437886,79181488603150,562984316305665,8195], [4582834540904578,1130298083377280,36042025520332992,0], [79235181969538,w55,8195], [79235450404994,36042025519284353,0], [96757845328002,w0,36028865740538046,268460035], [2814750857625730,w40,w154], [136409520275586,w12,w84,w41], [79235184066690,w79,134267008], [79235452502146,36042025519284353,0], [79235720937602,36042025519284353,0], [136410059260034,w10,0], [136410327695490,w10,0], [136410596130946,w98,0], [114418203492355,34911761925668993,w60], [118816518438915,34911761925668993,w60], [1688850671861763,2200231255809], [114349486112771,w0,34918222096498752,16513], [118816520536067,34911761925668993,w60], [7991320043847683,571746180677760,567382364881214,2200227037440], [1125900988973059,134291457], [114349488209923,w0,w9,w59], [87961477578755,w0,34350873830228032,270557188], [8554269999366147,1693248041009280,34907432599683264,2200227077890], [8554270267801603,1693248041009280,36046423566844096,0], [110021234917379,w124,8196], [118747536818179,w0,w9,w59], [118747805253635,w0,w9,w59], [65971515555843,w0,36048519781417024,w41], [9117220223320067,1134696134099072,562984316305856,8196], [110021237014531,w32,134283392], [110021505449987,w55,8196], [118747538915331,w0,w9,w59], [118747807350787,w0,w9,w59], [61573471141891,w0,36048519781417024,0], [2251800902107139,w24,0], [110021239111683,w32,134283392], [110021507547139,w55,8196], [110021775982595,w109,0], [158400021282819,1134700295881217,562984584708542,4432674725633], [562951849263107,8196], [562952117698563,8196], [88029926523011,36028934458933249,10892968238849,32897], [88030194958467,34911761925636097,w60], [57209778077827,w53,34922551817838081,4502201597955], [2924770731491459,567348129955968,36048588232458304,0], [65970976587907,4399658172545,w82,6598273588994,2], [3465729917583491,1693248036798592,34907398239961278,8830851276418], [65971513458819,36028934458966145,6598277783297,2], [2814750851334275,w40,8196], [110021234917507,w124,8196], [123145851764867,4399926575105,w82,6598277783298,2], [14126594931032195,562966596435975,563190740049923,844425735446272,1688884223148606,6598273556480,1], [4050670642528387,1693248036798592,36028865740538048,8196], [110021237014659,w32,134283392], [110021505450115,562967140597762,8196], [35185192075395,w53,36048589167828737,32769], [4613620598046851,1134696129888384,1125934269727168,134291456], [110021239111811,w32,134283392]]
private theorem s1Chunk1_ok : s1Chunk1.all checkS1OneN = true := by decide +kernel
private def s1Chunk2 : List (List Nat) := [[110021507547267,w55,8196], [110021775982723,w109,0], [2814750857625731,w40,w154], [110021241208963,w12,2200099094656], [110021509644419,w79,134283392], [110021778079875,w109,0], [110022046515331,w109,0], [158400023380099,1134700564316673,9117185048805822,4432804741248,w57,134283392], [110022317064323,w109,0], [140737769373700,w0,w21,w29], [118816524730372,w12,w27,w60], [149534399266820,2251816466120834,w2,0], [175991666245636,571751953039873,1125934538162496,4432804749057], [562951308181508,7940], [562951576616964,7940], [140737771470852,w0,w21,w29], [118816526827524,w12,w27,w60], [96757843230724,w81,w100,0], [175991668342788,571751953039873,1125934538162496,4432804749057], [562951310278660,7940], [562951578714116,7940], [175992473649156,w83,0], [149534403477508,w26,w11,1], [153932718424068,w26,w11,1], [158399752847364,w61,4398445027074], [158400021282820,w30,w78], [175992475762692,w83,0], [175992744198148,w83,0], [96757306359940,281560879169539,272833508835360,w22,w29], [96757574795396,w5,36028968818672190,w2,0], [92359796719748,w5,36028934458933824,2131507584769], [2814750855528580,w38,7940], [4640009145548932,576144222978176,563001500369216,2131511738624], [136409786613892,w25,2131379617856], [136410055049348,w98,0], [140737773568132,w0,w106,w2,0], [118747809448068,w0,w106,w2,0], [96757845328004,2533360692854788,w93,130096898], [2814750857625732,w38,7940], [136409520275588,w12,w84,w41], [136409788711044,w79,w153], [136410057146500,w98,0], [136410325581956,w98,0], [175992477859972,w143,130113282], [175992746295428,w83,0], [175993014730884,w83,0], [70403384934405,580550462013569,844579556294976,w72,4501524258563], [136374351036421,w0,w14,w13,1], [15920997907562501,569547694293248,123162490585089,34907398238863745,w80], [96826829045765,w56,569478970622208,1], [158399748636677,w69,w80], [158400017072133,w15,0], [158364317253637,w0,17570230981116224,w39,w125,w126,34913823783649411,7939], [175956771733509,1407529507618947,567355786707073,1407410317541440,576195641999808,w23,274751236], [175991399907333,1689821597630849,2200231256065,1693255424016897,w95,7939], [96826831142917,w56,569478970622208,1], [158399750733829,w69,w80], [158400019169285,w15,0], [158400287604741,w51,0], [149534403477509,w26,w11,1], [175991670456325,1130306007433601,34911727626207294,2251817001959424,w2,w47], [175991938891781,1130304128385409,34913823781552190,w41], [175992207327237,w31,w78], [175992475762693,w44,0], [175992744198149,w44,0], [114349492404357,w5,36028934458966592,w34,1], [118816526827653,w25,w45,w34,1], [123146122297477,w73,w17,0], [35185460510853,w105,268460036], [562951310278789,8196], [158400019169413,4400195043841,34918290279104574,w41], [158400287604869,w97,0], [118747541012613,w5,w16,w17,0], [118816528924805,w25,w45,w34,1]]
private theorem s1Chunk2_ok : s1Chunk2.all checkS1OneN = true := by decide +kernel
private def s1Chunk3 : List (List Nat) := [[96757845328005,w73,w17,0], [2814750857625733,w40,w154], [562951312375941,8196], [158400021266565,w86,268459779], [158400289702021,w97,0], [158400558137477,w51,0], [175991672553605,1130306007433601,563956096090174,281612684107522,17592316117120,835817284010176,34909494190276737,4467164503810], [175991940989061,1130306007433601,281612684689470,w22,130113283], [158400023380101,w52,130113283], [175992477859973,w52,130113282], [175992746295429,w44,0], [158400828686469,w51,0], [17565832406106118,w39,w125,w126,w72,w117,1], [118816524730374,w12,w27,w60], [136374619471878,w0,w14,w13,1], [101190515818502,580550462013569,844579556294976,w72,4501524258563], [13123840863371270,1693248041009280,272747871977536,2130970689792], [175992203116550,w134,7938], [17565832408203270,w39,w125,w126,w72,w117,1], [118816526827526,w12,w27,w60], [136374621569030,w0,w14,w13,1], [136374890004486,w0,w14,w13,1], [13123840865468422,1693248041009280,272747871977536,2130970689792], [175992205213702,w134,7938], [175992473649158,w51,0], [149534403477510,w26,w11,1], [127544439357446,34907398238863617,4467164503810], [1688851219234822,w123,1], [1125901534248966,4398445010689], [175992475762694,w35,0], [175992744198150,w35,0], [114349492404358,w5,w16,w2,32897], [96757574795398,w5,w16,w111,0], [96757843230854,w25,34909494190276672,134274818], [175991668342918,w25,835629642776640,1688884491583808,569478970630144,1], [2814751123964038,w146,8196], [562951578714246,8195], [175992473649286,36028865739489409,7938], [14724660004388998,36039792533701248,21990366846979,2524598424797376,36028968821866686,34922689256791809,0], [96757576892550,w0,w145,w111,0], [96757845328006,w12,36044190185947264,w41], [175991670440070,844510832590851,835629642776705,1688884491583808,569478970630144,1], [1688851219218566,6598009331713,1], [562951580811398,8195], [175992475746438,36028865739489409,w78], [175992744181894,w51,0], [175992477859974,w87,130113282], [175992746295430,w35,0], [175993014730886,w51,0], [140737765179399,w0,w21,w29], [118816520536071,w57,569479239074048,1], [149534395072519,34907432598634753,w20], [1125900988973063,130096897], [140737767276551,w0,w21,w29], [118816522633223,w12,w27,w60], [149534397169671,34907432598634753,w20], [2251800897912839,w2,0], [158399746539527,w30,7939], [158398406459399,w0,844459558567998,6528620822656,1], [140737771470855,w0,w21,w29], [118816526827527,w12,w27,w60], [149534401363975,w50,w20], [2251800902107143,w2,0], [158399750733831,1693252202758657,34918221828063294,0], [158400019169287,w36,0], [158400287604743,w36,0], [153932716326919,w50,w11,1], [158399750750215,1693255960855041,w95,272654083], [158400019185671,w36,0], [158400287621127,w36,0], [171524636033031,149567944228993,w50,w11,1], [189185809989639,w58,34907329592213566,2256207570026497,2131111182398,563035321106562,w27,272654083], [158399752847367,w61,4398445027074]]
private theorem s1Chunk3_ok : s1Chunk3.all checkS1OneN = true := by decide +kernel
private def s1Chunk4 : List (List Nat) := [[158400021282823,w36,0], [158400289718279,w36,0], [158400558153735,w36,0], [140737769373831,w5,w144,w2,0], [65971247120519,w53,w2,0], [92359794622599,w5,w144,w2,0], [8017708595544199,w46,281543964631043,w22,w29], [9143608770822279,1130298083377280,34922688325615680,0], [136409784516743,w55,7940], [140737771470983,w5,w144,w2,0], [145136086417543,w81,w22,w29], [149534401364103,2814766419542146,w38,7940], [8017708597641351,w46,281543964631043,w22,w29], [9143608772919431,1130298083377280,34922688325615680,0], [136409786613895,w55,7940], [136410055049351,w99,0], [140737773568135,w0,w106,w2,0], [118747809448071,w0,w106,w2,0], [96757845328007,w81,w22,w29], [8017708599738503,w46,281543964631043,w22,w29], [136409520275591,w12,w84,w41], [136409788711047,w79,w153], [136410057146503,w99,0], [136410325581959,w99,0], [158399754944647,1693252202758657,w71,272654083], [158400023380103,w143,130113283], [158400291815559,w36,0], [158400560251015,w36,0], [158400828686471,w36,0], [17570230448422920,w39,1139094321127428,576195105096126,2131239141632], [127578253819912,1139102368923905,576195641999808,w23,274751236], [15920997903368200,2256197994446976,272782231797824,2131239141632], [158399476006920,1125917096149122,w80], [136374080503816,w0,w14,w13,1], [189150907072520,17570212462198914,w39,2256198134947844,1688885027422526,w34,1], [20385015114235912,562967137501212,34916125670121476,1961614108573696,w95,7939], [16483948127322120,2256197994446976,272782231814208,w62,0], [158399746539528,34907363879158017,7939], [9126015242600456,4398449180800,1688884223115393,w92], [136374084698120,w0,w14,w13,1], [136374353133576,w0,w14,w13,1], [24325664792379400,564324473028736,576151684652803,562967142728000,34916125670121476,1961614108573696,w95,7939], [16483948131516424,36048588899369344,127560537096192,34907398238863745,w80], [158399750733832,w69,w80], [158400019169288,w15,0], [158400287604744,w37,0], [127544437260296,w147,0], [1688851217137672,w92], [158400019185672,w15,0], [158400287621128,w15,0], [171524636033032,127577711673473,w50,w11,1], [127544439357448,w147,0], [189186078425096,567356054012289,2256207525970110,w96,272654083], [158400021282824,w15,0], [189186615296008,34907329519387009,w41], [158400558153736,w37,0], [118747536818312,w5,w16,w17,0], [118816524730504,w25,w45,w34,1], [123146120200328,w73,w17,0], [30787411902600,w105,268460036], [158399748636808,1693252202791425,w71,7939], [158400017072264,w86,7939], [118747538915464,w5,w16,w17,0], [118816526827656,w25,w45,w34,1], [123146122297480,w73,w17,0], [70369832599688,w53,w17,0], [158399750733960,1693252202791425,w71,7939], [158400019169416,w86,7939], [158400287604872,w37,0], [118747541012616,w5,w16,w17,0]]
private theorem s1Chunk4_ok : s1Chunk4.all checkS1OneN = true := by decide +kernel
private def s1Chunk5 : List (List Nat) := [[118816528924808,w25,w45,w34,1], [123146124394632,w73,w17,0], [2814750857625736,w40,w154], [158399752831112,1693252202791425,w71,7939], [158400021266568,w86,268459779], [158400289702024,w37,0], [158400558137480,w37,0], [158400023380104,w52,130113283], [158400291815560,w15,0], [158400560251016,w37,0], [158400828686472,w37,0], [140737760985097,272833509851395,2131507593472], [2251800354750473,34922620541509633,0], [140737763082249,34911796285407617,w29], [145136078028809,w81,34922620537307520,0], [136408972918793,34911761925669249,7940], [12521307144978441,6597740871936,835714201714689,34913823785746560,w29], [140737767276553,w0,w21,w29], [96757570600969,2524598961700996,w21,w29], [12521307952381961,w107,2251816999862272,w2,0], [13084258174238729,10995787383040,1970394093338753,w9,w29], [136409513984009,w124,7940], [9143607428644873,4398449180800,2251834176536705,w2,0], [140737771470857,w0,w21,w29], [145136086417417,w0,w21,w29], [12521307956576265,w107,2251816999862272,w2,0], [12521308225011721,569547694293248,2251816999862273,w2,0], [136409518178313,w32,w153], [136409786613769,w10,0], [136410055049225,w10,0], [145136084336649,w56,w23,272654084], [562951308197897,7940], [562951576633353,7940], [22104582584811529,4398445002880,2251834445004929,w2,w47], [153932716326921,2251834176536833,w2,w47], [22592835003891721,1130298083442816,w116,1], [22592835272327177,1130298083442816,w116,1], [175992473665545,w83,w47], [153932718424073,2251834176536705,w2,w47], [562951312392201,7940], [175992207327241,w30,w78], [189186615296009,w67,w41], [189186883731465,w67,w41], [140737767276681,w53,w2,0], [145136082223241,w81,w22,w29], [61642186424457,36028900099194881,567348666867457,1], [13084258174238857,1134696129888384,36028968818704832,w2,0], [136409513984137,1125917094051970,130097152], [140737769373833,w5,w144,w2,0], [65971247120521,w53,w2,0], [12521307954479241,1693248036798592,34909494192373824,w20], [11958358269493385,w46,w90,w22,w29], [136409516081289,w32,2131511738624], [136409784516745,w10,0], [140737771470985,w0,w82,w20], [118747807350921,w0,w82,w20], [12521307956576393,w46,w90,w22,w29], [12521308225011849,36039792533700992,281578324377729,w22,w29], [136409518178441,w32,2131511738624], [136409786613897,w10,0], [136410055049353,w10,0], [140737773568137,w0,w82,w20], [145136088514697,w0,w82,w20], [12521307958673545,w46,w90,w22,w29], [8580658553159817,w107,281578324377601,w22,w29], [136409520275593,w12,w84,0], [136409788711049,w10,0], [136410057146505,w10,0], [136410325581961,w10,0], [136410059260041,w10,0], [189186885828745,36591850052616705,4432802701057], [136410596130953,w10,0], [118815979470858,563001500369154,6529285652736,1], [136374076309514,w0,w14,w13,1], [118816518438922,w57,569479239074048,1]]
private theorem s1Chunk5_ok : s1Chunk5.all checkS1OneN = true := by decide +kernel
private def s1Chunk6 : List (List Nat) := [[136374613180426,w0,w14,w13,1], [175990588309514,835783729610883,1407409780523264,34907363880206528,w78], [136374080503818,w0,w14,w13,1], [118816522633226,w12,w27,w60], [136374617374730,w0,w14,w13,1], [175991664148490,w56,844510831607830,34913823781552257,16513], [136375154245642,w0,w14,w13,1], [189184732037130,70403107061889,562984316305537,268459777], [136374084698122,w0,w14,w13,1], [118816526827530,w12,w27,w60], [189151179702282,576178726371457,1970410738483231,2251834981876288,w2,16769], [175991668342794,w56,844510831607830,34913823781552257,16513], [136375158439946,w0,w14,w13,1], [189186344747018,70403375497345,562984584740993,270556929], [189152253444106,136374610034817,844579556294915,w72,4501524258563], [193582768078858,34362884225,w47], [167194491109386,w79,272646144], [171592539717642,34362884481,w47], [154000355770378,34362884609,w47], [140737767292938,w12,34913823785746561,w122], [171593080782858,w56,1970410738466845,1130297955467456,1], [197981628284938,171558445252993,131976026653057,w56,272646144], [562951306100746,272654084], [145136084336650,w56,w23,272654084], [131942481674250,2251834176536961,w2,w47], [189186074230794,1394334833311875,1127143304085632,4432804782081,34362851713,w47], [562951576633354,272654083], [19778015980437514,4398445002880,2524598424830084,w116,1], [131942483771402,2251834176536833,w2,w47], [2251801170558986,w2,w47], [22592835272327178,569479243251968,563000960368641,272646144], [562951847165962,272654082], [153932718424074,2251834176536705,w2,w47], [1688851219234826,w123,1], [1125901534248970,4398445010689], [562951849263114,268459777], [562952117698570,268459777], [114417930862730,34907363879124993,268459779], [118815979470986,34911761925636097,268459779], [92427702501514,34907398238863361,4398445027074], [88029658087562,34344448285442049,4398445043458], [114349488210058,w5,34907398238896704,4432804765442], [118816522633354,34907398238863361,4432804765442], [92428512002186,34907398238863361,4432804765442], [175991664148618,4401805623297,34909494186082366,270548994], [1125901259505802,134291200], [70369025196170,17599166382081,281629602873662,w22,w66], [65971247120522,w53,36048589163634177,32769], [92359794622602,w25,34346544236855360,8830851276418], [189185805779082,4408784945153,272679152599102,1688866503278607,10927061622784,16513], [66040771903626,w105,4432674725633], [1125901530038410,134274816], [114349492404362,w5,w16,w2,32897], [35184923639946,8804952408065,87995561541950,2533395054690308,34346544236855360,8830851292930], [61573471142026,w5,w16,36048520444157441,32897], [35185460510858,36037661832478721,268460035], [2814751123964042,w146,8196], [189186344747146,4400195010561,34909494186082366,270548994], [1125901800571018,134258432], [114349494501514,w5,w16,w2,32897], [87961483870346,w5,w16,w2,32897], [57175426728074,w0,36028934460014784,569479507533569,2], [2814750857625738,w40,w154], [1688851219218570,6598009331713,1], [1125901534232714,4398449205249], [562951849246858,268460033], [1125902071103626,134242048], [118747528429579,1688867049570690,2200227077890], [2251800354750475,w111,0], [167126042148875,1139101295182337,2251817002992064,w17,0], [123145845473291,281629602873603,36044122129187328,8196], [158399205474315,562967142727938,7939], [96825751109643,w79,6529017200896,1], [118747534721035,w0,w9,w59]]
private theorem s1Chunk6_ok : s1Chunk6.all checkS1OneN = true := by decide +kernel
private def s1Chunk7 : List (List Nat) := [[118747803156491,w0,w9,w59], [158399209668619,w0,272782231699520,w62,0], [96826826948619,w56,569478970622208,1], [158399746539531,w31,7939], [158398406459403,w0,844459558568000,6528620822656,1], [118747538915339,w0,w9,w59], [118747807350795,w0,w9,w59], [158399213862923,w0,272782231797824,w62,0], [96826831142923,w56,569478970622208,1], [158399750733835,w69,w80], [158400019169291,w15,0], [158400287604747,w15,0], [131942479577099,1130297954369921,1], [1125901259522059,130080513], [105554202607627,1130297954369921,1], [1688851215040523,w92], [158400017088523,w15,0], [171524633935883,123179665162497,w50,1132498180431618,1], [175991668359179,1130306007433601,1126906005029054,2256197994487809,272782231814208,w62,w47], [22592835003891723,1130298083426432,w116,1], [158400019185675,w15,0], [158400287621131,w15,0], [171524636033035,123179665162369,w50,1132498180431618,1], [127544439357451,w147,0], [189186078425099,w58,835663465775166,281612684689536,w62,w47], [158400021282827,w15,0], [158400289718283,w15,0], [158400558153739,w15,0], [118747536818315,w5,w16,w17,0], [118816524730507,w25,w45,w34,1], [123146120200331,w53,w17,0], [189185805779083,175939049750658,4402074059137,34346544234758206,4432674725634], [66040771903627,w105,4432674725633], [562951576617099,8196], [118747538915467,w5,w16,w17,0], [118816526827659,w25,w45,w34,1], [123146122297483,w73,w17,0], [2814750855528587,w40,8196], [158399750733963,1693251934355969,34346544234758206,w60], [158400019169419,4400195043841,34918290279104574,w41], [158400287604875,w15,0], [118747541012619,w5,w16,w17,0], [118816528924811,1407495147880579,36028934460031104,w34,1], [96757845328011,w73,w17,0], [2814750857625739,w40,w154], [562951312375947,8196], [158400021266571,w86,268459779], [158400289702027,w15,0], [158400558137483,w15,0], [158400023380107,w52,130113283], [158400291815563,w15,0], [158400560251019,w15,0], [158400828686475,w15,0], [136374078406668,w0,w14,w13,1], [17548240484302860,w39,1697646228037636,576178457903678,130056320], [175991393615884,567399012122754,281595240022044,36044190722822038,562966604824576,7938], [136409243451404,1125917094052098,130096897], [136374080503820,w0,w14,w13,1], [136374348939276,w0,w14,w13,1], [175991395713036,w0,36033298191335486,1693248041050114,272816591437888,130056320], [175991664148492,563748549919233,1134696268324865,2256204035260864,34922619874574398,0], [136409513984012,w124,7940], [189184732037132,175939047653506,w0,844459558567998,6528620822656,1], [136374084698124,w0,w14,w13,1], [175956771733516,w0,2252870873301182,w24,1398614224028033,576195105096126,2130970689792], [175991399907340,w0,36033298191335486,1693248041050114,272816591437888,w100,0], [175991668342796,1689407938593281,2199962820609,96774210453762,w61,130096898], [136409518178316,w32,w153], [136409786613772,w10,0]]
private theorem s1Chunk7_ok : s1Chunk7.all checkS1OneN = true := by decide +kernel
private def s1Chunk8 : List (List Nat) := [[136410055049228,w35,0], [149534399283212,w26,w11,1], [153932714229772,w26,w11,1], [22619223280861196,1130298083442816,4467034423358], [175992203132940,w30,7938], [149534401380364,w26,w11,1], [153932716326924,w26,w11,1], [175991936794636,1130304128385537,34913823781552190,w47], [175992205230092,w30,7938], [175992473665548,w35,0], [149534403477516,w26,w11,1], [153932718424076,w26,w11,1], [189186078425100,2256208598630657,272747871977534,6529017200896,1], [175992207327244,w30,w78], [175992475762700,w35,0], [175992744198156,w35,0], [114349492404364,w5,w16,w2,32897], [96757574795404,w5,w16,w111,0], [136408981307532,w5,2256203766825536,w93,130096898], [136409249742988,w5,2256203766825536,w71,270556930], [136409518178444,w32,2251816456699927,34922620268863488,0], [136409786613900,w10,0], [136410055049356,w10,0], [114349494501516,w5,w16,w2,32897], [96757576892556,w0,w145,w111,0], [136408983404684,w5,2256203766825536,w93,130096898], [136409251840140,w5,2256203766825536,w71,270556930], [136409520275596,w12,w84,w41], [136409788711052,w10,0], [136410057146508,w10,0], [136410325581964,w35,0], [175991940989068,1130304128385537,w93,130113282], [175992209424524,36028934458933761,2131776020225], [136410059260044,w10,0], [175992746295436,w35,0], [136410596130956,w35,0], [118747532623885,w0,w9,w59], [118816520536077,w57,569479239074048,1], [127544162517005,34907432598634881,2200231272450], [1125900988973069,134291457], [118747534721037,w0,w9,w59], [118816522633229,w12,w27,w60], [123146118103053,w0,w9,w59], [2251800897912845,w24,0], [175991932583949,w44,0], [189184732037133,281629602873475,1970410738483240,567352295948864,34907329520468160,w41], [118747538915341,w0,w9,w59], [118816526827533,w12,w27,w60], [123146122297357,w0,w9,w59], [2251800902107149,w24,0], [175991936778253,1130304128418305,34913823781552190,0], [175992205213709,w31,7938], [175992473649165,w44,0], [127544435163149,w108,0], [131942750109709,w108,0], [175992203132941,w31,7938], [127544437260301,w108,0], [131942752206861,w108,0], [175992205230093,w31,7938], [175992473665549,w44,0], [127544439357453,w108,0], [189186078425101,567356054012161,2256207525970110,w96,272654083], [175992207327245,w31,w78], [175992475762701,w44,0], [175992744198157,w44,0], [114349492404365,w5,w16,w17,0], [118747807350925,w5,w16,w17,0], [12494919677509773,w46,w90,w22,w59], [12494919945945229,w46,w90,2200231215360], [13057870167801997,1693248036798592,2200099094592], [110021507547277,w110,0], [110021775982733,w110,0], [118747541012621,w5,w16,w17,0], [118747809448077,w0,w145,w17,0], [12494919679606925,w46,w90,w22,w59]]
private theorem s1Chunk8_ok : s1Chunk8.all checkS1OneN = true := by decide +kernel
private def s1Chunk9 : List (List Nat) := [[12494919948042381,w107,281578324377601,6598277726464,1], [110021241208973,w12,2200099094656], [110021509644429,w110,0], [110021778079885,w110,0], [110022046515341,w110,0], [175992209424525,36028934458966529,2131776020225], [175992477859981,w52,130113282], [175992746295437,w44,0], [175993014730893,w44,0], [17565832406106126,w39,w125,w126,w72,w117,1], [118816524730382,w12,w27,w60], [24299242151477262,2252865095647360,w24,1398614224028033,576195105096126,w62,16513], [136374887907342,w0,w14,w13,1], [9165599003377678,2199694360832,1693252202791169,34918221828063294,0], [158400017072142,w55,7939], [158364317253646,w0,17565832934605120,w39,w125,w126,w72,w117,1], [118816526827534,w12,w27,w60], [101190249480206,136356626956418,w0,w14,w13,1], [136374890004494,w0,w14,w13,1], [9165599005474830,2199694360832,1693252202791169,34918221828063294,0], [158400019169294,w55,7939], [158400287604750,w49,0], [171524633935886,1693255423983745,w95,272654083], [96758111682574,34907398238863745,4467164503810], [2251801170558990,w2,w47], [562951578730510,7939], [189186613198862,34907329519387009,0], [22056204075286542,1693248036814976,w21,w122], [153932718424078,w43,w11,1], [1688851219234830,w123,1], [562951580827662,7939], [189186615296014,34907329519387009,0], [189186883731470,w49,0], [114349494501518,w5,w16,w2,32897], [11320572273229966,w39,21990501015556,2524598424797376,36028900102389950,130080513], [70369566261390,w5,w16,36048589167828737,0], [2814750857625742,w40,w154], [158399752831118,w25,272782231601216,34918221958087040,0], [158400021266574,w79,6529289814272,1], [158400289702030,w37,0], [158400558137486,w37,0], [189186617393294,36028900099195265,w88], [189186885828750,36028900099227905,w88], [158400828686478,w49,0], [136374082600975,w0,w14,w13,1], [136374351036431,w0,w14,w13,1], [189185537343503,w12,36033298191335553,1693248041050114,272816591437888,w100,0], [189185805778959,2256208598630913,1407409780523070,w135,270556930], [136409516081167,w32,w153], [136409784516623,w10,0], [127577991675919,w32,36039792412069786,4501528453123,2524598424797316,34907432599732414,573877554044674,16770], [118782167089167,w12,1407512591450241,34907432599732353,w13,1], [189185539440655,w12,36033298191335553,1693248041050114,272816591437888,w100,0], [189185807876111,2256208598630913,1407409780523070,w135,270556930], [136409518178319,w32,w153], [136409786613775,w10,0], [136410055049231,w49,0], [153932716326927,w43,w11,1], [562951310295055,7940], [189186344763407,567354443399681,281578325016638,1132428924043520,1], [189186613198863,w68,0], [153932718424079,w43,w11,1], [562951312392207,7940], [175992207327247,w30,w78], [189186615296015,w68,0], [189186883731471,w49,0], [114349494501519,w5,w16,w2,32897], [11316174226718863,36039792533701248,1693248041066499,34909494192373824,2131511795714], [96757845328015,w0,36028865740538046,268460035]]
private theorem s1Chunk9_ok : s1Chunk9.all checkS1OneN = true := by decide +kernel
private def s1Chunk10 : List (List Nat) := [[136409251840143,w5,2256202156212800,w71,7940], [136409520275599,w12,w84,w41], [136409788711055,w10,0], [136410057146511,w99,0], [136410325581967,w99,0], [189186348957839,567354443399681,281578324869182,w153], [189186617393295,w87,w88], [189186885828751,36028900099227905,w88], [136410596130959,w49,0], [118747536818192,w0,w9,w59], [118816524730384,w12,w27,w60], [123146120200208,281629600776323,w23,8196], [189185805778960,281629600776323,2533360691888168,1407409780523072,w135,270556930], [562951308181520,8196], [562951576616976,8196], [118747538915344,w0,w9,w59], [118816526827536,w12,w27,w60], [96757843230736,281629600776323,36048520175698304,0], [189185807876112,281629600776323,2533360691888168,1407409780523072,w135,270556930], [562951310278672,8196], [562951578714128,8196], [189186613182480,w42,0], [131942752206864,36046423565762689,0], [158400019185680,w69,4467164503810], [189186613198864,w42,0], [1688851219234832,w123,1], [175992207327248,w31,w78], [189186615296016,w42,0], [189186883731472,w42,0], [118747541012624,w5,w16,w17,0], [118747809448080,w0,w145,w17,0], [96757845328016,2533360692854788,34909494190276672,134291202], [9117220227514512,w46,1970394093330435,36048588232458304,w41], [110021241208976,w12,2200099094656], [110021509644432,w79,134283392], [110021778079888,36046423565795585,0], [110022046515344,36046423565795585,0], [189186617393296,w52,w88], [189186885828752,w52,w88], [189187154264208,w42,0], [149602575581201,w57,130039936], [149602844016657,w57,130039936], [1688850671861777,2131507585025], [140737765179409,w57,w23,7940], [123214567047185,w57,130039936], [123214835482641,563035858010242,2130574311553], [1125900988973073,130096897], [140737767276561,w0,w21,w29], [101155617112081,2524598961700996,34907329522565310,0], [189185535246353,563000965595266,1970410738483236,1693254081806912,34907329520468158,0], [175991664148497,571752221475329,567382364913984,130039936], [158399746539537,w30,7939], [140737769373713,w0,w21,w29], [145136084320273,w81,w23,7940], [149534399266833,563000965595266,w23,7940], [189185805778961,2256208598630913,272816591667262,563000960368669,w62,0], [158399748636689,w61,w80], [175992203116561,w30,7938], [140737771470865,w0,w21,w29], [145136086417425,w81,w23,7940], [149534401363985,2251816466120834,w2,0], [2251800902107153,w2,0], [158399750733841,w61,w80], [175992205213713,w30,7938], [189186613182481,w67,0], [149602846130193,w57,272646144], [25477918612275217,580542269505664,1970480000041280,35167174913,w47], [153932710035473,34907363879125121,7940], [132010662182929,w57,272646144], [153932712132625,w43,w11,1], [158399746555921,w30,7939], [22060602117603345,1693248036814976,w116,1], [189185805795345,563000963465474,13512929456427419,562966604824612,562950221881091,34913823783649410,272654083], [158399748653073,w61,w80], [158400017088529,w36,w47], [19778015980437521,4398445002880,2524598424830084,1130297955483838,1], [197981900914705,564164088004737,2256198128656130,272713512435774,158346325803048,1134700564283905,34362851774,w47]]
private theorem s1Chunk10_ok : s1Chunk10.all checkS1OneN = true := by decide +kernel
private def s1Chunk11 : List (List Nat) := [[158399750750225,w61,w80], [158400019185681,w30,7938], [189186613198865,w67,0], [153932718424081,w43,w11,1], [158399752847377,w61,4398445027074], [175992207327249,w30,w78], [189186615296017,w67,0], [189186883731473,w67,0], [140737773568145,w0,w106,w2,0], [118816528924817,w25,w45,w34,1], [96757845328017,2533360692854788,w93,130096898], [175991670440081,13200046129665,567399544783038,34913823911575936,16513], [1125901265797265,4398445043712], [189186346844305,8800389005825,1125934538162366,4432804732928], [562951849246865,7940], [562952117682321,7940], [158399754944657,36028968818672129,34927018583826177,0], [158400023380113,36028934458933761,2131776020225], [189186617393297,w143,w88], [189186885828753,w143,w88], [189187154264209,w67,0], [140737765179410,w0,w33,w20], [145136080125970,563000963498114,w23,7940], [123214835482642,563035858010242,2130574311553], [1125900988973074,w80], [140737767276562,w0,w33,w20], [101155617112082,2524598961700996,34907329522565310,0], [189185535246354,1689820255453569,569548235382785,2251817001959426,w2,0], [175991664148498,571752221475201,567382364913984,130039936], [158399746539538,w31,7939], [167126048440338,563001502466178,1970410738483232,2251868804743744,w2,0], [145136084320274,2524598961700996,w9,w29], [127544166711314,w50,w20], [189185805778962,w58,34911727626207294,281612684115969,w23,7940], [158399748636690,w69,w80], [175992203116562,w31,7938], [140737771470866,w0,w33,w20], [145136086417426,844579554197635,34913823785746561,w29], [123146122297362,w50,2200227077890], [2251800902107154,w2,0], [158399750733842,w69,w80], [175992205213714,w31,7938], [189186613182482,w42,0], [171524629741586,1693257034596481,w21,w122], [189185803698194,w58,34907329592262718,34922619874578944,272782231355393,272646144], [189186072133650,567356054012289,4467034423358], [22082592350158866,1693248036814976,w21,w122], [127544435163154,w147,0], [189186074230802,w58,272713512353854,1688867048538148,1132429192503041,1], [175992203132946,w31,7938], [22029815525687314,562966598533162,564255891939074,564084093247234,1398614224019203,571797058585022,272646144], [171524633935890,1693255692419201,w21,w122], [189185807892498,w58,835697825513534,1130304457130112,34911727566979262,281612684116225,w23,272654084], [189186076327954,w58,835697825300542,4467034423424], [175992205230098,w31,7938], [189186613198866,w42,0], [171524636033042,1693257034596481,w21,w122], [153932718424082,w50,w11,1], [189186078425106,w58,272713512353854,1688867048538148,1132429192503041,1], [175992207327250,w31,w78], [189186615296018,w42,0], [189186883731474,w42,0], [136374086795410,w0,w118,w38,274751236], [136374355230866,w0,w118,w38,274751236], [15920997911756946,36039792533700992,281612684116097,2251816462991388,w38,0], [96826833240210,844510832590851,34909494188179585,270556930], [158399752831122,36028934458966529,w92], [158400021266578,w86,268459779], [158400289702034,w15,0], [158400558137490,w15,0], [189186080522386,w58,272713512353854,2814766955380772,w38,7941], [175992209424530,36028934458966529,2131776020225], [189186617393298,w52,w88], [189186885828754,w52,w88]]
private theorem s1Chunk11_ok : s1Chunk11.all checkS1OneN = true := by decide +kernel
private def s1Chunk12 : List (List Nat) := [[189187154264210,w42,0], [140737767276563,w0,w33,w20], [145136082223123,w0,w33,w20], [149534397169683,w26,w20], [2251800897912851,w2,0], [562951306084371,7938], [140737769373715,w0,w33,w20], [145136084320275,w0,w33,w20], [101155887644691,2524598424830084,34907432601780414,w20], [2251800900010003,w2,0], [189186074214419,1126699845517569,4398449221633,34907398238896513,w80], [175992203116563,w134,7938], [140737771470867,w0,w33,w20], [145136086417427,w0,w33,w20], [149534401363987,w26,w20], [2251800902107155,w2,0], [1688851217121299,w92], [175992205213715,w134,7938], [189186613182483,w68,0], [149534399283219,w26,w11,1], [153932714229779,w43,w11,1], [197982167253011,1130309497094273,571756834783294,562984316273086,571780406189826,w62,0], [189186342666259,567354443399425,4467034423358], [149534401380371,w26,w11,1], [153932716326931,w43,w11,1], [2251801170558995,w2,w47], [189186344763411,567354443399425,281578325016638,2130970689792], [189186613198867,w68,0], [149534403477523,w26,w11,1], [153932718424083,w43,w11,1], [1688851219234835,w123,1], [189186346860563,567354443399425,281578325016638,1132428924043520,1], [189186615296019,w68,0], [189186883731475,w68,0], [136374086795411,w0,w118,w38,274751236], [118816528924819,w25,w45,w34,1], [189151181799571,580550461980929,1407529509716288,36028968819802240,w2,16769], [136374892101779,w5,2814784935297600,w38,274751236], [13123840867565715,36044190580212096,101172255932416,36028900099195137,130064129], [175992207310995,w87,130064129], [175992475746451,w87,130064129], [175992744181907,w35,0], [189186348957843,567354443399425,281578325016638,34913823911576064,7941], [189186617393299,w87,w88], [189186885828755,w87,w88], [189187154264211,w68,0], [18111155813744660,w39,580542678458372,272832972947774,2130970689792], [145136084320276,w0,w33,w20], [149534399266836,844579554197635,34913823785746689,w29], [2251800900010004,w2,0], [1688851215024148,w92], [1125901530038292,130064129], [140737771470868,w0,w33,w20], [145136086417428,w0,w33,w20], [149534401363988,844579554197635,34913823785746689,w29], [2251800902107156,w2,0], [1688851217121300,w92], [1125901532135444,130064129], [189186613182484,w49,0], [153932716326932,w43,w11,1], [2251801170558996,w2,w47], [1688851485573140,1132429192503041,1], [562951847165972,7937], [153932718424084,w43,w11,1], [1688851219234836,w123,1], [1125901534248980,4398445010689], [562951849263124,7937], [189186883731476,w49,0], [158364319350932,w0,576213082964416,36035325379743642,1695448138047490,1398630330220545,576195105096126,w22,w117,1], [118816528924820,w25,w45,w34,1], [189151181799572,2533360692854788,136374611099968,w0,w118,w38,274751236], [189185809973396,175956491731457,567399012073858,1407425886339094,36028900100292800,4432804749057], [189151718670484,136374073131393,w0,w118,w38,274751236], [189151987105940,844510832590851,835630179795075,844579556294976,34909494192373891,w13,1]]
private theorem s1Chunk12_ok : s1Chunk12.all checkS1OneN = true := by decide +kernel
private def s1Chunk13 : List (List Nat) := [[189186615279764,36028865739489537,7937], [189186883715220,36028865739489537,7937], [189186885828756,36028900099227905,w88], [189187154264212,w49,0]]
private theorem s1Chunk13_ok : s1Chunk13.all checkS1OneN = true := by decide +kernel
private def allS1Data : List (List Nat) := s1Chunk0 ++ s1Chunk1 ++ s1Chunk2 ++ s1Chunk3 ++ s1Chunk4 ++ s1Chunk5 ++ s1Chunk6 ++ s1Chunk7 ++ s1Chunk8 ++ s1Chunk9 ++ s1Chunk10 ++ s1Chunk11 ++ s1Chunk12 ++ s1Chunk13
private theorem allS1Data_ok : ∀ ws ∈ allS1Data, checkS1OneN ws = true :=
  List.all_eq_true.mp (by simp only [allS1Data, List.all_append, s1Chunk0_ok, s1Chunk1_ok, s1Chunk2_ok, s1Chunk3_ok, s1Chunk4_ok, s1Chunk5_ok, s1Chunk6_ok, s1Chunk7_ok, s1Chunk8_ok, s1Chunk9_ok, s1Chunk10_ok, s1Chunk11_ok, s1Chunk12_ok, s1Chunk13_ok, Bool.and_self])
private theorem s1TreeData_ok : s1TreeData.eqInOrder (allS1Data.map s1HeaderKey) = some [] := by decide +kernel
private theorem step1Complete_ok : checkStep1Complete adjTable s1TreeData = true := by decide +kernel
private def s2Chunk0 : List (List Nat) := [[138791698690,34916469210890240,36079377099907077,36110096585170701,134701075], [138789617922,36068619957846016,36145351555915541,8865211424539], [138793812226,34916400491413504,36079377099907077,36158545699594258,0], [138787537154,34964572844605440,4501524455183], [138795925762,36068482518892544,4673323294488], [138785456386,29845865180971008,29865005033790083,32714700808673927,36672840638143759,36695210195247379,37284550030057113,4512570209845508,3], [138798039298,36068551238369280,35019349106761495,285229698], [563089009410179,36068619955732480,34997390822039306,134701081], [563054918107267,34946946296709120,w28], [104427798916,36068826114179072,34408155125587595,36136486472867473,36721393911914521,33281], [104425718148,w138,w47], [104425718276,w138,w47], [563020826804357,w137,w28], [563054922301573,9008264677163008,33805654441386370,34949113502113287,34434509588127243,36158547037708440,132017368891777,4235542408413719,7617847151854787,9834597893375814,12653918856055100,14910254434257862,827845342268862,36096900711056389,5084142035296021,845266251908416,131], [563089282039941,34907638758113280,34949079146569474,36145282836438805,268460059], [563020830998661,w137,w28], [563020835192965,w137,w28], [563054660157573,34344894963122176,34927087571755010,36646759457480710,34447602527559823,11037384810137,33411], [563020837290117,w137,w28], [563261609230469,34911830646210689,6530090999555,1], [104427798917,34907398237863936,4398445108999], [104425718149,w138,w47], [104429879813,36068723034963968,35001790212857486,35028180100603928,276848797], [104431976965,34907776197083136,34935883937423363,36096901912878728,35015053875208211,268460061], [104425718277,w138,w47], [139058070149,w4,272654092], [104966767237,w139,2258335810559762,1], [70875464325,w8,w91], [139060167301,34955742391844992,272654098], [104968864389,34951413064810624,2258334199930636,1], [70877561477,w8,w91], [104964686469,w6,w47], [70873383557,w4,w28], [104966783621,w6,w47], [70875480709,w4,w28], [104968880773,w6,w47], [70877577861,w4,w28], [104970977925,w4,7957], [70879675013,w4,w28], [104973075077,34951378705072256,4501524537100], [70881772165,w4,w28], [563158261563526,7881815549280257,36083706963861641,36101300227907341,36708336141639441,11272193342660763,584991785323198], [563261609230470,34911796286472321,4398445092611], [138791698950,564153083248768,6201245851213839,34362886206], [138789618182,1690053258526848,1132435903799319,14910150273974273,2130112], [138793812486,563981284556928,9011597571809294,2097344], [138787537414,w4,272654092], [139058070022,w4,272654092], [104966767110,w139,2258334199930642,1], [70875464198,w8,w91], [138791731718,34357745503174784,36677513040339077,8221], [139060167174,w4,272654092], [104968864262,w139,2258334199930642,1], [70877561350,w8,w91], [138795926022,34920798537924736,34438840246902156,35028145734573848,17025], [138785456646,w6,w47], [104964686342,w6,w47], [70873383430,w4,w28], [104966783494,w6,w47], [70875480582,w4,w28], [104968880646,w6,w47], [70877577734,w4,w28], [104970977798,w6,w47], [70879674886,w4,w28], [104973074950,34951413064810624,2137681911564], [70881772038,w4,w28], [138798039558,w4,7957], [138791699078,1127412274315392,1719636320329485,10977850789167678,17233349697], [70068044422,34995359168086016,4535884390171], [138789618310,34916297412198528,34957807056985863,272654093], [70072238726,34344998042353664,34377332298964996,36092434872197129,35001858387124240,35019452190170903,4432809385755]]
private theorem s2Chunk0_ok : s2Chunk0.all checkS2OneN = true := by decide +kernel
private def s2Chunk1 : List (List Nat) := [[138791715462,34916572290105472,34962273290248196,36114563355369486,36145352097013527,8221], [173419889286,34916606649843840,36070580205740036,36101368947384077,36140953777856531,134701082], [138787537542,34955742391844992,272654098], [138785456774,w6,w47], [138791699206,564462320894080,3087567163498511,17220732736], [70068044550,34995359168086016,4535884390171], [138789618438,w70,34962205103496963,272654098], [138793812742,34916400491413632,36092503597932549,36158544625803279,0], [138787537670,34955742391844992,272654098], [139058070278,34955776751583360,130391826], [104966767366,w139,2258335810559762,1], [70875464454,w8,w91], [139060167430,34955776751583360,130391826], [104968864518,34951413064810624,2258335810559756,1], [70877561606,w8,w91], [138795926278,36051130851016832,36096970628210697,36145351560060944,8221], [138785456902,w6,w47], [104964686598,w6,w47], [70873383686,w4,w28], [104966783750,w6,w47], [70875480838,w4,w28], [104968880902,w4,7957], [70877577990,w4,w28], [104970978054,w4,7957], [70879675142,w4,w28], [104973075206,34951378705072256,4501524537100], [70881772294,w4,w28], [138798039814,w4,7957], [563055182348423,34907363878109185,268459796], [563158261563527,34907363878109185,268459796], [563054649671815,w101,w41], [563089009410183,34907329518370816,w41], [563054918107271,w101,w41], [563089277845639,34907329518370816,w41], [563020292030599,w101,w41], [563020560466055,w101,w41], [563261609230471,34911830646210689,10928674414340,16513], [69799608583,w101,w41], [69801722119,34982096309059584,w47], [104698298759,34995427889660032,35028180096425750,17025], [138791698823,34907466959437952,34940213797166722,270565378], [104700395911,34916331771936896,35019348569857813,4535884390171], [70068044167,34938115843964928,w41], [138789618055,34907466959437952,34940213797166722,270565378], [104698315143,17456912561881216,34372967955697410,36699435360821260,4501394202267,8717322532438536,15486363615889473,576178723226045,w23,11839541476352006,845334975580990,132], [138793812359,w1,w78], [104702509447,16898497557053568,6533316542720,567399573110785,w23,268460038], [138787537287,w1,w78], [104696234375,563741034823808,562950226075670,136], [104698331527,15213908572782720,3941956208054145,36088103940726787,573951915188238,1961600147800705,10406379368973376,16036222521576254,1125969970610494,580542269612036,844647738868030,34957772588056704,34997459810000653,36158546769206934,7028457892496001,12666975281972926,62], [139058069895,w1,w78], [104966766983,w70,34997391354699522,7958], [70875464071,w8,w91], [104163557767,34951309983481984,w47], [104431993223,34982130668798080,7958], [104700428679,564290522202240,6205643897724944,571797622720062], [139060167047,34911761926733952,268459784], [104968864135,w70,35001789401210626,7964], [70877561223,w8,w91], [138795925895,34349293009649792,34940213532909571,36092572313264137,36114563623821327,11003035557911,32897], [104704622983,564153083248768,9574547525230605,2097344], [104425718151,34907329518387200,w41], [138785456519,w6,w47], [104694153607,w6,w47], [104964686215,w4,7957], [70873383303,w4,w28], [104966783367,w6,w47], [70875480455,w4,w28], [104968880519,w6,w47], [70877577607,w4,w28], [104970977671,w6,w47], [70879674759,w4,w28], [104973074823,w6,w47], [70881771911,w4,w28], [138798039431,w6,w47]]
private theorem s2Chunk1_ok : s2Chunk1.all checkS2OneN = true := by decide +kernel
private def s2Chunk2 : List (List Nat) := [[104706736519,w4,7964], [138789618183,34911761926733952,268459784], [104698315271,15776824434901120,36046595426389889,36136485405302536,4501396299547,8717322802954756,34907466959438016,34957874434203394,836573780279296,35001790086774915,1699852090498839,w91], [242405704199,w94,6534386245384,1], [70875447815,w8,w91], [277033878023,34938150205800576,7957], [138787537415,w94,1132433219198728,1], [104696234503,w136,1132433219198722,1], [242403623431,34911899365687424,35001787790581512,7964], [70873367047,w8,w91], [277031797255,w1,7957], [104698331655,w94,1132433219198728,1], [139058070023,34907466959437952,35001787790581506,0], [104966767111,w70,35001787790581506,7964], [139326505479,w70,34997391354699522,7958], [70875464199,w8,w91], [104425718279,34938150203703296,7948], [138785456647,w6,w47], [104694153735,w6,w47], [242401542663,w6,w47], [70871286279,w6,w47], [277029716487,w6,w47], [104964686343,w6,w47], [139324424711,w6,w47], [208043901447,w6,w47], [70873383431,w4,w28], [104966783495,w6,w47], [139326521863,w6,w47], [70875480583,w4,w28], [70875415175,34995290450690048,w91], [70068044423,34938115843964928,w41], [104698315399,15214046011736192,36105697338856962,1961614108704768,9843394523136574,16599206306220350,34916641009615038,34962205107707910,36114563623821326,36136486743416597,1695454849310745,7591456992739329,571797622753342], [242405704327,34907535678914688,34971000391147138,8796489752213], [70875447943,w8,w91], [277033878151,w1,7957], [70072238727,34938150205800448,7948], [173151453831,w1,w78], [104700412551,3941990242730112,34984265397788427,2258335810641687,9843257074827265,64], [139060150919,34911796286472320,130227976], [104968848007,34995324810444928,276848406], [70877545095,w8,w91], [104696234631,w94,1132431608569608,1], [242403623559,34907570038653056,34390458251681410,569451588460172,1], [70873367175,34951309985579008,w47], [70873367175,w8,w91], [277031797383,w8,w91], [104698331783,w136,1132431608569602,1], [139058070151,w94,1132431608569608,1], [104966767239,w70,34997389744070402,7958], [70875464327,34982130670895104,7958], [70875464327,w8,w91], [104700428935,w136,1132433219198722,1], [139060167303,w136,1132433219198722,1], [104968864391,w70,35001787790581506,7964], [173688341127,34911899365687424,34997389744070408,7958], [70877561479,w8,w91], [104694153863,w6,w47], [242401542791,w6,w47], [70871286407,w6,w47], [277029716615,w6,w47], [104964686471,w6,w47], [173684163207,w6,w47], [70873383559,w4,w28], [104966783623,w6,w47], [173686260359,w6,w47], [70875480711,w4,w28], [104964686727,w6,w47], [70873383815,w4,w28], [104966783879,w4,7957], [70875480967,w4,w28], [104968881031,w4,7957], [70877578119,w4,w28], [104970978183,w4,7957], [70879675271,w4,w28], [104973075335,w6,w47], [70881772423,w4,w28]]
private theorem s2Chunk2_ok : s2Chunk2.all checkS2OneN = true := by decide +kernel
private def s2Chunk3 : List (List Nat) := [[567384509382792,14079006680809473,34907741881404546,34416950690111626,36132157152124562,35028180096425625,624528516465281,3087583276958016,6465419907924798,15486295173253694,15204081420160573,36039792537896064,34992990623752195,650945378066197,848826735100047,6461021593026881,8717426429527616,12095263060494398,14646217243934910,36083705353077760,34984196946796557,35184644742939,8154372853695166,845438063183808,34903275123802242,34975468503637765,34997391891668753,4467169107734,6465488623206411,12095331775809342,845438602152766,34909425468702850,2533379748667400,12095332321034944,34947186815929918,34966603686944523,36110165577310223,835631253062017,3087582740054334,844717003637568,34997391780217089,w115,2821354487734298,2], [563054653866120,w48,w41], [563123373342856,w48,w41], [563157733081224,w48,w41], [563054922301576,w48,w41], [563123641778312,w48,w41], [563158001516680,w48,w41]]
private theorem s2Chunk3_ok : s2Chunk3.all checkS2OneN = true := by decide +kernel
private def s2Chunk4 : List (List Nat) := [[563021091061896,24783920073556097,1130401435680896,1820831259197851,615734569353615,6474079090508096,w129,w127,34949007908274309,36110165036211979,w64,2821286032514843,694998459187457,1970410738614309,7600253892035264,w132,19707681047579712,36044190852859392,w113,36132157152124942,162796710944792,2546589462642714,5330688472384196,8185229513639357,10947371847305284,13801877989804728,16018628999597249,4516878658490042,34340634412236933,36070580742643461,36655556632715403,w141,36140953247244051,569486218829850,1407412465090818,7037269564195264,w130,576195683945408,34927017682012931,w54,w141,35023849431326483,1693282665455388,4785112722374800,12095159966598334,14356065675119424,16599206306221374,12389847316611262,34927087041137024,36079308378349319,36123291530043151,w85,35032578409291546,83563158470786,4213551102165566,7600254160471358,10406378838394816,15473238204172733,567433424244286,36039792449814659,36642326252167171,34408189495828748,36681843168534160,36699574144180501,34469628455870234,109957070471553,2533396665467074,4750147943629504,8712923686732984,12095298227685561,14400049361652551,16555222619721014,37159953972117689,34927087575949314,33818712198995974,36668579502021898,41194445852696722,31078665085658263,33915406131862171,845300616953856,34953408620265605,74766921228306,7591457262110014,9852191153030974,13230097044605248,16599206306221376,36125691483340990,2821285495611415,10977712541843457,36130020810408126,11294183719460634,14910184636779198,845438602186176,16902586961510533,36039792439332610,34949010427092743,36127758832901903,w142,1695386125672219,5339520524681217,7591457262110014,10415175468287806,13793081359862464,16036221990964416,2814784935268030,35010583082328064,11294183719460889,14910184636779198,845438602186176,14083267342942341,16897810660117762,36092572208205827,36123360517955343,35023849968230422,567520197566236,2524597614575655,4772138444669632,10969294161528124,13221300146211389,273692553596225,12949051850935809,34940213532876801,36088174002495241,34979798631833614,36127758832951058,w142,569486218829595,1407412465025153,7037269564195264,w130,567399590923200,34909425489677059,36057316805631746,35006253755408391,569554137145112,1411824470114305,3659362611495361,5889309639984067,8717425353573819,10991354728384574,13810674619599424,16572782859963591,35008518952108222,1842816126836761,1970410738614302,7600253892035136,w132,1125934538165312,567520201695000,70374656541086,7600253892002494,w120,12667112190347582,836641972260288,12952797301489793,36123358105977216,52776832876674,6465419907924670,10969363151554496,1399591923584318,36033950981865601,36057385529303042,37218540947972235,34984196944699023,37258125782638740,35028145736687768,66005332156061,1970411007901716,5898106001392576,12095194336855870,14360463990082368,16599206037769533,36044190760566846,34935884201680900,36668612788002952,37816643052953746,33334897567736215,4638961557148,584991779032066,34988660491354624,5902182981312287,8154441577366974,w128,14918981266705088,836641972260286,34953408620265605,12402491291852818,836573248621504,34953408626557061,w149,5669082235953170,8154441577366974,w128,1125936149872960,4570244096023,13221300414679560,16608002936147262,14650958619427008,6756431101446529,w24,w54,w64,14347252889829761,34903756107759808,w2,36066182427680773,w54,w141,36132157152124691,w104,4604483895683,2524598424797322,4785332315751102,567433403270592,34997391778119815,36149750407749398,567520201760796,1235889462608270,1240321866678681,8163224222957982,12104127870896064,15481965581962048,584991250550334,16335066598788865,34931417171379712,36079377368358663,35006188521578254,1130401571577624,694998457024661,1970410738614307,7600253892035136,w132,12398127746124864,36079307306567680,34971070725578764,34988595261759248,35028180100554773,633387687632669,12103819137695767,9007234421899584,34364068630404864,34966706235547657,35001755310006032,35023850232487703,677299437486210,4222347463623232,7046065130832960,9276013235193539,11532346932021436,13801877989804736,16027425629506754,1125935074987709,4570248273688,4776535675338763,12104127868830912,836642502839360,34927087450063107,52776688672531,7587058947163454,w120,836642494499137,34909391136227459,34927087575948930,36070580742643462,35010655019130639,571849524600857,633324605768085,5339520001114432,w131,w133,845506786856510,34386059838095491,34966603686944523,36127758031806480,35028180096426007,14347252889820831,36042197319106752,34988592040337412,835632326778655,3087582740054334,5348316631008064,1408250571360704,34903481229885573,34962205371981578,36105767262347022,36132157152124946,w104,6465474116207233,w121,2251816522746176,35041440539270922,836539418443776,34953408632848517,w114,35041440543563792,1398616103092609,3659363148333502,10969123153511360,2251834444976062,35023781785624598,12095317247804033,15482033764535102,584991787454016,36624629906818688,34957807057019016,36105767256039181,1697646620696594,2]]
private theorem s2Chunk4_ok : s2Chunk4.all checkS2OneN = true := by decide +kernel
private def s2Chunk5 : List (List Nat) := [[563055450800264,16893790541332609,16902827196599809,36044190852859392,w113,36132157152124942,101155344506904,2546591341838533,4767739592770238,8739382836987066,12095331784165566,14963028307872705,2256284356201929,6756602631734019,w24,w54,w64,628928708362625,5902504316371264,w131,w133,576195157528126,36039792533703552,34390424428896008,36096867546914444,36686344300552336,w85,34469628457967386,844429762003329,5335122751553858,11541109728609853,14342870730279614,17738300889550147,16901796628808000,36039792537896448,36127686892068867,w142,633318976544539,5339520529596736,13221300414663230,15482034305600574,1408457277197888,20276026015826051,36044190852859392,w113,36132157152124943,140806482583576,2533395054723212,8163238207292864,13793081359862464,564462589362368,1218362237542428,615734835642639,6474079090508096,w129,w127,32089006397243521,34931279732481795,38898628533837575,32723463074718221,38374953900613009,36140953784148374,32780606794817562,96797022306433,3659329589706769,7600253353067713,13234495084841153,15482034305666112,34903378149478334,36070580742627073,36105766452780810,36145352097013778,835633400520479,4776467499057598,7591422900307136,13784147819497664,836711224446144,36039689095872647,34394788382023683,37227371925053069,36127793201062161,35028180100587543,6465473042456221,13510815591172414,36048623529664513,33827474475474693,36668751309135628,35001790202454290,35019383481180439,35041477860466715,1970410738728960,4213551370601024,11532347450033214,13784284729936574,16045018620890302,34913823796232256,36057385793560323,10931631431687,6465473847772033,w121,36241934656], [563089810538632,14646525944676481,6756430833046017,36052987214340097,w54,w64,1407412464533633,9289206818931136,12667112725153984,567399590923200,36044190852860160,34940213797167109,34997391891685129,w115,573952720560154,158404037329538,3650567592214924,7600253892035902,10969363153684288,8445349351964862,34927018315374336,34971070725578502,34988595261759248,1695386125672219,136413801054593,9280410744784524,13230097044605502,16599206306253888,16898050882584766,34935883132061696,36123290456186632,w85,w104,57174879395871,8717425888429374,13230097044605248,16599206306253888,34909288063303742,37196480112582660,37231667164929546,34997357536141586,36712769086971928,2533379480231964,17724796931375808,34953408624459838,35041442691178514,12658316098502656,845438602186174,34953408628654213,w149,602532502560786,3087582740054334,10977816165221184,36240884030], [563124170277000,14079040774226049,36081711104184449,1691056265928729,1407426423373854,5339520531694016,14356065675119422,10696065815645502,w24,34940213797166853,34997391891685129,w115,569554674049050,664181800141186,1407412465009054,7037269564195264,w130,13510816113363904,36611573483085953,34940213797166725,36092606677196553,34430043627495184,37829734918643478,36158547041902746,826840260296833,3078786110128444,5357113260933954,7609049448219970,10978159246673984,13221300414679612,15486432888982590,18023211844243008,34909391136231297,36070580742594563,36655556630617866,36140953782050580,131975889739802,3650567592214924,8163238207292862,17724796956543168,33783456882229310,36615834352803458,37196583734993030,34975537495761036,35006256970522385,34478493278839065,70378145759617,8163237668291902,12104059151419328,14356065675119424,273692018838976,36039689091681027,37209675590180873,34975400323162253,36140953782017809,569486227202330,6465473579811201,17733765395646782,34953408624459838,35041442691178514,1398628988338176,6456693075476928,8708629799601724,12112856320346179,14356065675119425,16599206306254144,34931417049727036,36158547037609748,1398615029334145,4785332315718078,34947152456156608,w148,2138759798801], [563158530015368,14646422865461377,36033573098131203,36083775687417858,36127758837080077,1693282938003479,5902181371183361,8726222522516926,13793081351440446,34903206350786241,36096901908717322,35032646061252626,1970410738630656,10415072382813760,15486432620546624,567399601409600,34957807057011712,36110165577309965,43986645425951,4213448285061310,14910185146418240,14645530050170432,32657350825349122,39439380479286402,34390321360167176,34412724987584268,33871320190328593,37829906727820694,36158650125312154,826837039071361,7591422631871678,12090934272460992,14919049990343486,9570166447803840,34386129193033216,36673115530731147,36132088428453524,36149750411976728,8220]]
private theorem s2Chunk5_ok : s2Chunk5.all checkS2OneN = true := by decide +kernel
private def s2Chunk6 : List (List Nat) := [[563192889753736,16898222679146625,36039792424653187,w54,w64,796052860977281,3087582471651646,7037199779316542,9834598964938436,13766621404334524,16067009927187648,1130351974944453,34359739028606208,34377229488201349,34957772690989065,37227268847935245,34430112351166737,36140953782050581,569486223007770,1381035728617474,3619779924361659,5933292252644286,8154442651092414,10986955339745345,14347199784585790,16625596464450884,20988098], [563227249492104,19708849814519937,36127756292985858,6465473847762967,13793081359862078,34907673116774336,34927018852278018,34953476928823046,4432805224211,16035981439238148,2146496], [563261609230472,564153351684225,15766997017059349,2146496], [71137509640,34999791576416385,2821285495611159,1], [105497248008,35004189622927489,2821285227159320,1], [139856986376,34999791576416385,2821284958707479,1], [174216724744,34999825936154753,35019383466499863,17025], [208576463112,34929457191977089,35023781781430038,0], [242936201480,564015644278913,9574547523133451,2113728], [277295939848,564324881924225,10137497476554763,2097344], [71137575176,563912565080193,w65,135], [105497313544,563878205341825,w65,135], [139857051912,563878205341825,w65,135], [69533253896,34995427887562880,35028180096425750,w91], [70070124808,34357745503191168,34460831827992213,276848156], [70338560264,34911865005949056,35023781781430038,w91], [104698298632,w7,w41], [70606995720,35026076774187136,w91], [70606995720,34995324810444928,276848406], [138791698696,w7,w41], [70340657416,34999791576432768,2262733588700951,17025], [104700395784,w7,w41], [70609092872,34911899365687424,35023781781430038,7964], [71137591560,563465888481409,w65,135], [105497329928,12957538913894529,4432809099392,34951481784385664,w149,283140114], [139857068296,2253037303251073,34984196950925323,6196853443936641,3945047722557632,1], [70604914952,563706406649984,w65,135], [138789617928,w7,w41], [70338576648,563706406649984,w65,135], [104698315016,w7,w41], [70607012104,34995324810444928,276848406], [138793812232,w7,w41], [70342770952,563740766388352,562950223978508,135], [104702509320,w7,w41], [70611206408,34999722856956032,276848412], [71137607944,16893790541332609,34984263931663362,6196851833315093,3945047722557632,1961614108672001,4222348000461374,589423635858496,34957806939406471,36110165577309965,17281], [105497346312,16335066835730561,1693248309608576,282419378815018,36077209923915009,593770638753793,34918222222344960,10997398102022,7028457355624577,593787857406142], [139857084680,22527825561010305,1695383176790272,844803155951873,4638833115264,8154441577366921,w128,598170569510592], [174216823048,22527688122056833,1695383176790272,844803155951873,4638833115264,w89,593787857406144], [138787537160,w7,w41], [70336495880,563741034823808,562950226075670,136], [104696234248,w7,w41], [70604931336,14650786552234112,6600024655874,3377735961411585,35006188521611010,584940320645146,4222347459395902,34630271296], [70338593032,563500248219776,w65,135], [104698331400,w7,w41], [70607028488,563500248219776,w65,135], [104163557640,w48,w41], [104431993096,w48,w41], [138791731464,w48,w41], [70340690184,563500248219776,w65,135], [104700428552,w7,w41], [70609125640,16902586365919360,36042094319537922,589338366976015,12666974736713150,11259034505023038,34944611579404419,34966603684847243,36110199939145999,34452138283622419,35032578411388570,1970397851435521,7028473473270337,10419573783283646,14919049180875200,580594009394624,34918222222344832,567348671143942,1], [138795925768,w7,w41], [70344884488,1690156337741952,2821285764063254,13784215967580161,16702737598], [104704622856,w7,w41]]
private theorem s2Chunk6_ok : s2Chunk6.all checkS2OneN = true := by decide +kernel
private def s2Chunk7 : List (List Nat) := [[70613319944,15205112748195968,36088171458466178,845009314127886,34913789451174017,36633599147089923,36659954947677964,34447704535097360,1165482462240409,13221300414678206,15482033768696894,35704013120], [71137624328,15776686727512193,24775330468236545,36044225216792320,37768261057765382,38375091079438476,1699783907860758,1847221949629060,1970410738614302,7600253892035136,w132,576178726374464,2821353678176512,3096379369095169,7600253892002622,836298353936192,36052918635331713,567588788674323,149642302423189,8726222522549771,12667077826414654,273692547353536,36033607449480963,w112,w150,1695453507084310,831237770559617,4222313638691138,7037267427034166,9245226909599426,12068908069456054,14373660008680256,16572816416378168,9008195968188598,34940213801295873,36123290724720393,w85,w104,2889522738119041,7600253892002622,w120,12104127877187902,16599206306253632,6756602570883262,w24,w54,w64,628926558781825,5339520001114432,w131,w133,576195157528126,36044190848650368,34935815482204292,36651158315655177,34988594722758798,37258091420803220,35023781785657368,4432803094172,584991779032066,36105697464861184,2264994236358674,567433403302590,34931485223944322,8153979305345153,3377716425394110,36057316537179905,567348671160327,1834059490033793,1407412465008798,7037269564195264,w130,576195683945408,34988660491354496,633318970245250,4213551903277376,12095331763192894,14347269045193534,845404240350528,16902414619689089,8458474545516290,36039792428847490,36083775687434243,36127758837063693,567451482202135,5339520524566557,w131,w133,576195157528126,34940177438739969,1695386125541135,7591031499915649,12095194336855872,15481965581962048,584991250550334,36039689095876098,34931417173532675,36083706424860295,34430043623300879,35019383470677781,6236436133060381,9843360698205760,12667112729315646,12389332189941440,34935883132061568,36123290456186632,w85,w104,633391718351233,12103819137695760,34933992677490880,36681842367324169,35032646325510165,4222298865303937,12104128414058430,836641968098240,36039792445620483,34931417171435523,34971000659648135,36695141465284371,34460797468303384,11272193338465948,598185924856510,34988660491354496,6210041956810882,845060621960766,36096901784797314,13519595260370717,1125935611907262,4432804814851,13221300414679559,1408354193771838,34903171992256645,35006188521611028,2821354487734298,1961614108622849,1407666957058878,34951481784369281,w149,283140114], [105497362696,14641990727647361,18582777614094850,36044190737501955,36096970363969540,569553600241686,1970410738630657,11532003850552256,14347269045193406,567433959050560,36037902412595333,w75,w77,1983605146746880,4213551370617411,7604651129013310,11532347999536962,14342870730214077,1980100240264516,1688885564309633,573881584803588,11531679562744705,16045018075597502,11827378454052928,36088104911638915,36110096585187342,36132157152124948,35028180100603928,694994700623645,1407426423341089,5339520531694016,15473203850775358,5630496237240510,34953476391919618,36127758300258321,154000481984535,9280410744784524,13230097044605502,16599206306253888,33777306447167678,34953408205152001,35032576530128655,845300616953856,33783353803014277,34390595963330306,33286447385780621,36686310477701265,37266922410467606,33343659827454234,17592458707074,273692528445246,18582778150963841,36039792537896448,34944612116275203,w85,1191973962669850,668510588469520,3659363683156289,7024074898228288,9843394523170494,12667112727284033,14910254971128770,273691750387134,36602639040909057,34940179443687427,34430111810019340,36149784234811157,3087566895063068,571780679829952,36105766989693568,4508032700997656,1398629525110785,6465386083009216,10978159783577277,13793080820845121,2251817053326785,36154078392557312,1979207100203008,6461055954764736,10415174929352382,13221299877792320,15490831203912765,3377734351867456,w103,61572785840155,5348316083601596,12090933729265088,15482033764535101,34907501318114880,w74,4604475514888,w89,571797624850624], [139857101064,16893790541332609,20276026057740034,36048589167821952,36127756957999116,123248516145175,8163238207258636,12667112184055744,16599206836833216,34903378150572222,34971070725578507,36127758837128976,35028180102684695,12965441387388701,845335516646462,34992988358705285,36154148722679573,8153979305345665,5066566285658046,w2,36066182427680773,4638845738771,w89,571797624850624]]
private theorem s2Chunk7_ok : s2Chunk7.all checkS2OneN = true := by decide +kernel
private def s2Chunk8 : List (List Nat) := [[174216839432,17456740494753921,36033607445286659,w112,w150,2205600309270,836642481866499,36039792443523208,34931417171435523,34988592845692679,35006188521611028,36149750411976472,175990852575260,4209015071342612,7591423703532608,10415141106485056,13221300146211390,16045018889325758,3379040618594368,36110096589348619,1693317029339289,835632595730710,8163238207260094,12658178652080064,16599206836833216,6756430772224190,34971070725578764,36127758837161744,35032578415534103,8717410026668161,2814786277445312,36149680614498068,35184657326108,13221300414679614,282454286929214,w140,3947251710058512,1], [208576577800,14646560304414849,36033573085548931,36083775687417858,36127758837063693,4432809304087,8717425888428041,13793081351489728,571815039569601,34997391891366656,2206674116374,w89,593787857406144,34913823905286144,36057317069889283,34988661569363975,36149680614498068,4639103688732], [242936316168,23658020435148929,36136555466916352,17592456601627,282453737441854,34918290937612928,34935815482203908,36668647154016008,w102,w151,8830855880731], [138785456392,w7,w41], [70334415112,563706675085440,562950226075669,136], [104694153480,w7,w41], [70602850568,9021287018020992,4467168985216,34907466959552640,w74,270548994], [70604947720,14641990727647360,16902723846835459,36037902425149186,w75,w77,633326220099713,7600253344645822,w120,12667112190347582,836641703824832,36042369174372481,36079307575091204,34979866818600972,154034837446418,7041427358892298,13234495344887489,584991779064897,36048623527560960,36088173998268166,36127689308135566,2137149284375,836642481866499,35010582954377352,4570113679385,1399248816931331,34951447424647297,34997460078452492,13221300413759488,1408354193771838,34907466959552645,w74,6223236083761154,w121,16688089408], [104964686088,w7,w41], [70873383176,w3,w18], [70607044872,14641990996082816,5067581243297921,w63,w76,13519595245690904,5066585285856446,34962205369884289,35019348037099536,1257875940859675,1970395972895135,w119,w127,37727164585508997,33805448549310851,37205208285191687,36096970634518796,33862592279896080,36158477781327640,655378465489026,2533394515001383,7023938526790338,10406379907974848,13216901831281086,845404240268611,36048589056639237,36083775683272453,34984196950958093,2537777795178259,13234220464833344,4503635332402496,34962205369884289,35023781785526288,2264994232172802,567433403302590,34913823787843719,10997129649923,12658301024092289,16045018620857278,36509401408], [104966783240,w7,w41], [70875480328,w3,w18], [70609142024,16902586365919360,36037902412566914,w75,w77,2524564062060544,10978056683389630,571780676714942,w140,1132501942951952,5339451809366017,8717391530771902,12104059690420288,14347269045193534,845438602186048,34913823787843842,10997129649923,16513], [104968880392,w7,w41], [70877577480,w3,w18], [70611239176,19717336133025920,36092569504977794,7028457355616272,571797624850622,34944611581479168,36096970628210315,34997460078452752,35014950791798550,1136902942433306,1398614492463746,1407632595190206,2195585], [104970977544,w7,w41], [70879674632,w3,w18], [70613336328,15205250187149440,36088171458466690,845009314127886,36624663905828993,36092572313247753,36127758031806479,35019383466499863,573952984817435,6465441098662529,12104059690387005,14329676859149116,845438602186043,517], [104973074696,w7,w41], [70881771784,w3,w18], [138798039304,w7,w41], [70346998024,34344517006016640,35028179022601867,w91], [104706736392,w7,w41], [70615433480,564290522202240,9574547525230604,2113728]]
private theorem s2Chunk8_ok : s2Chunk8.all checkS2OneN = true := by decide +kernel
private def s2Chunk9 : List (List Nat) := [[71137608072,15204940681068673,18587244935827201,36044190852859264,w113,w77,615734568829569,6474079090508096,w129,w127,36035325400711301,34403652659715847,36136555467087887,35028180096425753,4570115776157,1970410739466252,5339520001114688,14910253897354174,36039792437231678,34940213801328643,35001755844812553,36145352092819223,4508067067011227,10977712541843457,14649929169387838,10134371071725313,36048589163634432,34940282516643589,w54,34988595259662351,1693282933759764,826839187079553,5339451277476416,8172034837218752,10401980523431873,13230097313008062,15482033500376128,1130383109213760,36046492332507269,2264994087902997,3940666372524992,36096901912796928,2138218864663,2524598424797321,4785332315751102,593770643950016,34997391891366912,36149750407749398,6218838045646876,w121,36241934656], [105497346440,18587038448107649,36037902412599041,w75,w77,1970410199646208,w119,15482034305600064,10133134329777728,34918222222352128,36061784112717572,36092572317458440,w141,1134799478021907,171632537043102,7591422898177039,10406378838394816,14356065675119424,836641972260288,10134439791214720,36052987482791552,36659851866349574,34993062296182800,36149749606620949,4570244145180,4776536214339727,12658144290243773,14910253897354176,273692018838974,34935883132061440,34997391891521288,w115,569554674049050,12658316098486273,598185924890046,36083703908143235,34975400321064973,36132157152124689,2821286032515096,14347252890452353,16893584114532544,19712766598204547,36044190737501955,36092572317458436,2205600309270,4222279274725517,12095331763192894,15481999406893886,34340290757135936,34971000391196676,35019451649056532,2524481918607133,10415038008394432,13221266052876736,563001552801216,36611539114919552,36088174002495497,36140953509388052,637716878794779,3659329323401536,11532003850552254,13784284461484733,16049416667401406,34340565636219073,w2,36066182427680901,34997391891685385,36149750139330326,584940469116956,4785332315717950,584974816248256,36096901908529664,7028457892486941,10415175468287678,2212032], [139857084808,14646525944676481,34999722942975746,1754929276395547,1970395972944158,w119,282316839586624,34935815482116352,34408120767897352,36127758832918288,35019383472791575,6501903572763,1979207100186625,4767738787545666,11540938196206780,13779886414990013,16058213565779133,34990961125769408,4673327537941,2251816470315394,35032643640991488,7591457261191168,845060621994046,34913823796232327,36057385793560323,3388631351959559,17281], [174216823176,20276025747325057,36037902412567427,w75,36140953513598991,1394230404890624,3663760926392764,9856452016473024,12649519201077693,16049417204239293,34340256398459072,34984196946566913,36149680614497940,6210052149199232,282385563257150,2206401396992,16036015819948036,34953405948493888,w114,35032644450541584,17281], [138787537288,w1,7947], [70336496008,563741034823808,562950226075670,136], [104696234376,w1,7947], [70604931464,14646389042593920,34911762012720898,1218368944218119,6201257396502933,19713041701538110,36088173998130304,36127689308135184,4501524668439,21968259537405570,1695385861390592,1200675290136833,5339520531710401,8163238207260094,13797479674808256,16036221990964417,16893824632701118,36048623529658368,36088173998268168,36695141465186318,35023781781463192,4570113679132,7037098036003335,1408181841397952,34344826243694721,36088241379663618,34984196953071758,35023884327968790,4535753940636,1688867074705026,11001957588745,3096330238968449,10419470429324224,1408182384593344,36130020810375296,584940464922394,4222347459395902,34964572844687552,4673323360271,w89,593787857406144,35001790206345984,2206405664535], [277031797128,w1,268459797], [70338593160,23653588297334912,1130332716007552,1227165037592862,282248096022562,34979866281689728,4501528747794,34907466959552640,w74,3087500859949825,6465420444828480,10406379371103934,282282477750720,34390456641013504,w114,35019451653201936,2138218897179,14910184636779141,598170032672192], [104698331528,w7,w41], [139058069896,w1,7947], [70607028616,16893790809768064,36042197392478082,36132155004510212,132050384330776,3105175999873303,5339520001082174,8726222522549822,10969363153684544,14356065675086654,282488646634814,2821353678176512,1961614108770305,4789730628567616,9297968029992382,16607968828066112,34907570038636736,w148,2258335810560017,1961614108704769,4222348000461374,16036050177590720,34911899365736638,36145282836438805,8219]]
private theorem s2Chunk9_ok : s2Chunk9.all checkS2OneN = true := by decide +kernel
private def s2Chunk10 : List (List Nat) := [[104966766984,w1,7947], [70875464072,w8,w91], [70340690312,11827378667929728,36037902412566914,w75,w77,281697784463360,34962205103374848,1398613955584016,13510833244996542,37174489070476417,34940282525032453,32714735136988681,37240360464032527,33884618206060053,39536452656603161,w47], [104700428680,w1,7947], [139060167048,w1,7947], [173419905416,w1,7947], [70609125768,15205249918713984,36044121743298179,36132087358808077,1961565519626369,9289206296708544,845438052731072,34913823785746561,4398449418247,9280341482111108,64], [104968864136,w7,w41], [139328602504,w1,7947], [70877561224,w8,w91], [70342787464,21964910235762816,1128103355302144,7591409188602270,10406344476591936,16036222521576256,1125935611875006,9011597431676674,36046801523982528,36092572048924677,35010586303848464,2206944649242], [104702525832,w7,w41], [139062264200,w7,w41], [70611222920,1127240475623552,593736413486861,10415174923011518,580593189358272], [104970961288,w1,7947], [70879658376,w8,w91], [71137624456,11836071413301377,19713076104285953,36048589167821952,36127756957999116,136408295940119,7037029043929353,13230097029924544,16898188855217216,34944612007153153,36132157147832075,35023781781463064,70368874684188,4226677323333949,8163238207259710,13230096505604032,273692014677057,36101368943182336,4673194991389,584991242193922,34992991429084544,35010586836573973,w152,1398616639947009,3650567592214973,7600253885760446,1399248307325120,34907638758146177,36052918759120642,34953476928823302,4638837350163,15473100228364805,14649929438858816,20280424123108482,36088105010202496,36110096585187342,w64,35032578411388953,655383288889601,4776536213536797,9280410201588926,14356065675119422,16599206306221374,5067615332483134,w63,w76,101162319618072,3096379369980220,5335121686168384,8730620032140733,12090934274525372,14356065943571262,10696065282952509,34935883664744064,36083706963844872,34984162584944654,35015053606756116,2103859158810,1948419701571607,4248738426962491,8172035374089284,10964964301834177,13230096507701819,1412752240282690,34903618668839426,36057385797754881,36651054963777160,34979798631833614,36127689849233426,35032577874485399,1398614492463745,836023991927742,36140884932165762,7028458697802369,9289206300903102,1399592441612480,34951619223355522,w114,34997460078452752,4673199185693,13221300414679559,1408354193771838,2228357], [105497362824,14641990727647361,7319586676461314,36048623529664641,36651158317752325,36695141467381902,708154478321816,2533395053821982,12666872196499008,11821966253099968,33233907841260928,40024424562402181,34975400335745549,33866990584373009,37825508412858005,1781312457301789,7600253331259425,w120,13793081359862462,584991250550336,36033641811298945,34940281715482626,36132157147913993,35023781781463064,655377928568962,1970395972944163,8163238207292096,282316839586624,34922619996210560,34953408205152261,35032576530128655,281697784463360,36039723812129152,34390457987473413,34975400321065101,34993062300393489,35032646061252630,822439529431297,5352714677469499,11532278743107008,13784284729920188,16045018620890302,34340222040834240,34997357531815681,1132504627470102,5339279467429889,12658315830969790,14919049453472702,1134747599244736,35032643640983936,1398615029335041,4785332315718078,3377734620251584,w148,4467168944145], [139857101192,16898188587843713,5067581247491841,w63,w76,1961531965186072,w119,14919049447180864,11835160401022400,36082020312469251,34975400321064973,36127758837161745,35032578415534103,1970395972944128,w119,282316839586624,36088105010202368,36110096585187342,36699505420509205,1132436172250907,14355858953666561,3377734620286272,w103,4570248323099,2524598424797322,4785332315751102,571831449781696,34966600075444359,6218837897207823,w121,36241934656], [174216839560,19717336401461377,36033607445286657,w112,w150,2205600309270,8717425892622343,273692547352640,32661852280326784,38309357399645443,34390630329360903,33304040641356172,37834305030168213,26457403760795,11532072555331594,14910184636779197,571797645823424,w140,1132501942951952,1]]
private theorem s2Chunk10_ok : s2Chunk10.all checkS2OneN = true := by decide +kernel
private def s2Chunk11 : List (List Nat) := [[208576577928,17456740494753921,36037833690993027,36127756689547267,1130332716146711,7036994681176095,13230097029924544,33777478242667584,36088105014550273,34997357536124945,36149750414057238,4467036561436,11532072555331592,16045018075597501,33777684402176192,34922620537314945,36066182427680517,34988662370525193,36136486474964628,1132504627470362,7591457261191170,845060621994046,130], [242936316296,23658192233840769,36136555466916352,11531679025864731,10696066354612926,34922620537298432,34390527239626501,34430112349069329,36140953782050581,1132504627470362,1], [138785456520,w1,w19], [70334415240,w1,w19], [104694153608,w1,w19], [70602850696,w1,w19], [277029716360,w3,w18], [70604947848,w3,w18], [104964686216,w1,w19], [139324424584,w1,w19], [173684162952,w1,w19], [208043901320,w1,w19], [70873383304,w3,w18], [105233121672,w3,w18], [70607045000,w3,w18], [104966783368,w1,w19], [139326521736,w1,w19], [173686260104,w1,w19], [70875480456,w3,w18], [105235218824,w3,w18], [70609142152,w1,w19], [104968880520,w1,w19], [139328618888,w1,w19], [173688357256,w1,w19], [70877577608,w3,w18], [105237315976,w3,w18], [70611239304,w1,w19], [104970977672,w1,w19], [139330716040,w1,w19], [173690454408,w1,w19], [70879674760,w3,w18], [105239413128,w3,w18], [71137608200,14650924259623041,16894134199569025,36044190852859264,w113,36136555467087887,3087582739202048,8717426427446081,1408181841397952,9571490045411457,34377229488119552,36651055232245385,36127620047560718,34465195789525143,52784613301789,2533395054723264,13220853710816192,273588933364800,36132152856887680,845300616953856,34913823785746565,3382132798005255,12658316098519041,16045018620857278,5629536043614528,34962205371981568,36105767262347022,4638963621906], [105497346568,23657814276718721,1693317029347456,140814263435678,7037029043929353,13230097029924544,10134061503745088,36607209529958528,33814382345543812,36114563892272777,34452172645458198,2819182838603418,2524482187378818,9843257075827521,12095332321069376,282454280637374,36132152319984000,1398615566205569,3659363148333502,1399248823256000,2253174742302848,36136485405319179,140806482575490,3659363685203982,10978159777252800,13793080820861504,15767013981949377,36044225214695552,34377332298964996,36114563892272905,36699539780247316,4570244095769,1961613841055763,4222348000494142,10406241391052224,12653917247637952,849802555296829,34997391780217088,w115,4510204347998234,9843257074843649,36241934656], [139857084936,16893927980286081,36037902423085570,w75,36136555467087887,1394231210115072,9843395055814205,12653917516024126,282420193495997,36596763552927491,34381593443377155,34412416007905293,37262524095504405,34465195781168793,39582689156765,8726222522548798,16607865488771134,36039723455610942,34935815486382083,36673010836594440,35006154159775252,36712769089068824,4673192894620,1961613841072144,4222348268896830,11532347986936896,16045018075597501,5629535775097152,34962205371981568,36105767262347022,4638963621906], [174216823304,16893824901070977,36033607445286659,w112,w150,2205600309270,11259016280770306,36611539121250305,37214004917198600,34434373222965263,38392684872064662,36158615765574042,92359261962498,2524598424780988,4785332315767486,10982386020910272,13784250368084542,16045018620890304,12390328621334720,36110095121126275,83563018362905,2533395054723262,4776536222728896,11541144098800830,14360463990033213,563001819106622,36048519903053952,36668647416193033,w102,36145352097013526,74766925373467,6465454269792829,11541144635672124,13784284461484732,16049417204321470,2097345], [138787537416,w1,7947], [104696234504,w7,w41]]
private theorem s2Chunk11_ok : s2Chunk11.all checkS2OneN = true := by decide +kernel
private def s2Chunk12 : List (List Nat) := [[70604931592,15209338996015232,21969307806240515,36088171854873600,36145351828561934,1227055251349276,3650568129118656,7028404223181758,9289206837806784,12658247375751360,14910253897354174,3377716962266558,36057316537179905,7890095571132423,1688885028456382,11001957588745,1394217788129921,6474182175982014,10978159238284862,3377734889767232,35006188521611010,134668314], [277031797256,w1,268459797], [104698331656,w1,7947], [139058070024,w1,7947], [70607028744,20843236576739456,34951344435531522,1398616371503122,9280410744784574,14356030767990974,576195157528128,36048589161531776,33264626800107525,38348633002958604,36114666971488400,35032578419745047,1825231182266753,2537793100365854,9289206837806785,16607865488804032,36140884932165696,1394218325000833,6474182444417469,14918980729783869,9570165910900158,36620335476416129,34962136648310919,36105767262347278,36132088434712594,1398615566196765,12658316082644414,845369878481853,136], [104966767112,w7,w41], [70875464200,w8,w91], [104700428808,w7,w41], [139060167176,w1,7947], [173419905544,w7,w41], [70609125896,1127240475623552,589338366959374,12104024783291838,35436596030], [104968864264,w1,7947], [139328602632,w7,w41], [70877561352,w8,w91], [71137624584,16898326295232641,5067580708540546,w63,w76,2854332464652312,7600253883646784,13793081359861568,5067580643557568,w63,w76,1394220472475672,3676955334377917,7028474284917700,10406345548269250,13234494017341886,571797914274881,36088173895356547,34979798631833614,36132157152124948,565088172318744,1407426423472156,3659363685237184,6465454269793216,13234495086922046,15473237675756609,11827241229041854,36044190750085634,36061784112717828,36659920317390603,36695141465251858,79173433434264,6474147814179390,8726222522517054,10978159783544894,15486363896908608,19707682121289406,36044190852859648,34944612112130180,36136555462876948,2206669905689,567399553139074,36061714315231872,1130332980174856,836505060802561,34953405948493957,w114,35032644450541584,6465440561775489,13221300414679614,15482034305600574,34899758656], [105497362952,15776514928820353,21960580701130497,2200763941120,2533394515722255,7037200853107648,13230097298376384,282385563257920,36055219745868417,6812583447249537,9280410744784576,12667112729315518,16599206838930368,33777581394264126,36066112898637313,36097004723707659,34992958946434704,34469628464242710,83570670452865,3650567055311037,8163238207259582,10406378838378432,15481896858257854,5066566017175102,34940213797084672,34997357531881227,826837307498269,3100777416458557,8726152993538878,11532347466811454,1399592452065981,33777650044534913,36057385797754625,33840635054317575,36114632615928207,35023918421352597,2832411335810844,1961614108688386,4222348000461374,1399248292676672,19708368241410178,36037902412599426,36088174002397187,w77,1974808246206464,7028336034316865,12090934532523713,16049416935853245,16901729251508545,36110095121126275,4467169075225,2533395054690320,5339520001114816,13221265784407486,16036187629161536,33777684402176192,33809983762129026,34966534428450312,33308370236907280,37266750603386518,578419488645402,1697646238531841,34907466958373694,34953476928823042,6210041946325122,845060621960766,135], [139857101320,23658329672794241,36145281229849088,193556461395995,836023991894147,34909356778586242,36083775152660483,34430111275262093,36140953782050581,569554674049050,1394231478632449,3663761194844606,7600253355164736,10406378838427584,16594567726860734,14082580632584510,16902655146232451,34953408473597568,36132157147848463,35023781781463064,6210041804185372,845335516678462,34346406814679170,34957772697165570,34997357531897615,4467164929814,7024074881449996,9289206300903102,16598931946342592,3377735961444670,w103,4570248323099,8154441577366922,w128,576229517265600,136]]
private theorem s2Chunk12_ok : s2Chunk12.all checkS2OneN = true := by decide +kernel
private def s2Chunk13 : List (List Nat) := [[174216839688,20276025747325057,5067580704345473,w63,36132157152026637,3096295879221272,8726188160713536,w127,34909391142518913,34953408473587715,34984196950974477,34443238563995156,36149819133550360,92359247290524,4213447479640249,7578229564048449,10401981595141952,13216901831248445,16049416935853246,16901762004828480,34944612009250433,36127688771231499,w142,2138218897179,1961614109507599,8717356900516926,12090934272428094,836642500741950,34909288073789570,34944612116291588,36092572313263115,36114701327015695,35006119797939476,37275787770355480,26457397485852,7024074881449996,9289206300903102,16598931946342592,4227262], [208576578056,17456774854492289,36088173878580483,1691056265928728,3395303720354072,282453737473088,36044121856542592,36092606677196809,36136555462876820,w152,1394231210262528,3650567055311294,6474250899686336,10982557830055484,13784250368084544,16045018620890304,34903446872162496,36083706967941122,34430112078487821,37271354810408725,1132504898019483,1394231210246146,3650567055311294,6474250899686336,11532348263761470,14356065136118461,845404240350528,34346406837747970,34927018852278018,36070580742643718,36673115526471179,35001790204551187,36149750411976728,541089820], [242936316424,21969445452791937,36136555466932608,12095331743367168,34340531275304510,36070511213616899,36114598252011275,36136555462876948,w152,0], [138785456648,w1,w19], [104694153736,w1,w19], [70602850824,w1,w19], [277029716488,w3,w18], [70604947976,w3,w18], [104964686344,w1,w19], [139324424712,w1,w19], [173684163080,w1,w19], [208043901448,w1,w19], [70873383432,w3,w18], [70607045128,w1,w19], [104966783496,w1,w19], [139326521864,w3,w18], [173686260232,w1,w19], [70875480584,w3,w18], [105235218952,w3,w18], [139594957320,w3,w18], [70609142280,w1,w19], [104968880648,w1,w19], [139328619016,w1,w19], [173688357384,w1,w19], [70877577736,w3,w18], [105237316104,w3,w18], [139597054472,w3,w18], [71137591944,1690259416940673,2205600243717,1948419164618776,4235543482155581,7028473750111299,11563133794486462,13797478869453499,16045017815534784,4227265], [71137608328,34907570038636673,w74,1132502207094792,1], [71137608328,14646389042593921,6756430564609794,w24,w54,w64,1394231478681600,3668159241355708,8167636245447617,10406378838378433,13230096505604542,1399591921519681,35008518952091776,118747534745625,2537790685249715,4811720863351485,7556270742570172,9891774645290809,12640691699157314,15468840164084676,3386545535946302,w140,3947251710058512,12095331743432705,15482033764535102,35705065024], [105497346696,18587038448107649,5067580704344707,w63,w76,3659347838115864,282316839585600,36140882646499712,12658316098486272,598185924890046,36051062192392961,36114563892109318,6603646820374,4789559089168385,9838995939722427,13212503784737342,15490830935460924,598238215310914,34913823907382528,34975400316837643,2136339734292,w89,593787857406144], [139857085064,11836174492516481,16894271657382274,36048589046157059,36136555466956813,845301132853248,2821348181147777,4776363605213185,16598965773371582,34909356789071934,36057385793543810,34957807061196807,36110096589365261,36132088160002067,35032646598156312,1398629793464320,7028472934269374,16036221969991614,34991029842054846,36154148722679573,70369029407362,3087582737957052,7591457262109760,10978159781447486,836641957562944,128], [174216823432,34907570038636673,w74,1132502207094792,1], [174216823432,17461448047345793,34971070597436930,831236696186905,3659363685204286,7600253892035520,9838996208273217,13234495086872893,16599206838979650,33214768808476861,34359636219960833,32138726893265029,34971001999809932,33867196759580689,35032715044953749,35184644734978,13221300414679614,282454286929214], [138787537544,w1,7947], [70604931720,21960340390559872,36132152856887680,1398613955592577,3377734083412926,35006188521611010,134668314]]
private theorem s2Chunk13_ok : s2Chunk13.all checkS2OneN = true := by decide +kernel
private def s2Chunk14 : List (List Nat) := [[277031797384,w3,w18], [139058070152,w1,7947], [70607028872,21960340390559872,36132152856887680,4213413922275328,34907604397295040,34997389744070402,36149750407749270,17409], [104966767240,w1,7947], [70875464328,w8,w91], [139060167304,w7,w41], [70609126024,20843270936477824,36110095116932610,3087514015531008,7028473477464896,282316839586238,36044122129188992,34940282520838149,36096901906636555,35001858393399312,655309064855575,3096379369947451,7002085198398272,9293604347381434,12104094589176003,16621161902099259,8454339], [104968864392,w7,w41], [70877561480,w8,w91], [71137624712,16898017057587329,5067581241184770,w63,w76,1416210705031192,5335123022135747,8743815245497916,12645121423001790,14949835242130369,10133117206531526,34918222222352128,36061784112717572,36092572317458440,34988595261759248,1693282933890837,615734571483265,6474113450246464,w129,282316839586624,34940281442797056,34997357531815689,36145352092819223,593736551653404,4222347459395902,571797073298496,34913823905286272,34957772701425670,36101368943189773,36127689849233426,4467164929819,12658316099420166,17239641534], [105497363080,19708746466869377,36044190737501955,36092572317458436,2205600309270,7037029043929356,12095332310582976,16045018620890302,34907535679029440,w74,1693317024899080,3096296148025502,10415174920962880,13793081359862208,34909356780683328,36057385797754626,34957807061196807,34430112346972177,36154147921583893,3087479385309184,10978158965687104,14919049447164480,571797645823424], [139857101448,16893962340024449,36052918633238913,1394231747035136,4785331776782910,8163238207260096,10969363153651776,571797094238782,565150448943360,2520131653845021,7019677386539710,9852190614062782,12095332321069376,33777650042437822,36057385797754625,36105767255990281,w102,w151,4467169107995], [174216839816,20839010060484737,34971070597435779,831233474961433,12658315830986174,16045018620857278,32651990653763776,34922586173382017,36066182427680773,36092503319044105,36110096853638927,35001755842715667,36149750411976728,105553388920605,2524598424780988,4785332584202942,7591456725271744,10982557830088766,14356065134004801,845404240350528,130], [208576578184,21960511920816257,61572785455232,4213482644799676,12090934261974208,15482034305600318,33777650041359936,36057385793560321,36105767255990281,w102,w151,4467169107995], [242936316552,21969342373576833,36132086553477632,11531679025864728,10133116401191614,34922620537298432,36105662840856582,w102,w151,4467169107995], [138785456776,w1,w19], [70602850952,w1,w19], [277029716616,w3,w18], [70604948104,w1,w19], [104964686472,w1,w19], [70873383560,w3,w18], [70607045256,w1,w19], [104966783624,w1,w19], [70875480712,w3,w18], [105235219080,w3,w18], [70609142408,w1,w19], [104968880776,w1,w19], [70877577864,w3,w18], [105237316232,w3,w18], [139597054600,w3,w18], [173956792968,w3,w18], [71137608456,16893790809768065,36033538725826434,w112,36132157151993868,1970362954817560,7600253351019073,13797478598937152,16045018084035774,34903378152734913,34962205371981828,36105767258152718,35019451646959634,2827944189779741,4503616856523584,w103,36154148726939415,17025], [105497346824,19708849546084481,36044190735404803,36127756689547268,39582553219095,12658316099453502,16045018618760254,36057316411310144,3650498058256384,7028472942658496,9843360161302206,12095332321069376,1019582], [139857085192,16893962340024449,36048589044060547,2205868744717,12095332289576967,282454286895934,4570247938176,8154441577366920,12104059690420285,2212029], [70604931848,20275888576807040,36057385401324417,580542414217239,273074036375870,36052918222210432,34957807061164038,36132156342525710,12094698235642241,15482033764535102,64], [277031797512,w3,w18], [139058070280,w7,w41]]
private theorem s2Chunk14_ok : s2Chunk14.all checkS2OneN = true := by decide +kernel
private def s2Chunk15 : List (List Nat) := [[70607029000,24779522563915904,2203985297664,3659328784400523,8154407215563712,282282471425982,36048520175700480,34390526706950149,34971002001907340,36114563892273168,35028283171381013,545284125], [104966767368,w1,7947], [70875464456,w8,w91], [139060167432,w1,7947], [70609126152,24779660002869376,606930552995968,4222347998363966,10969225704211904,34907913634974656,36052987482791682,34957772701425670,36664353256349453,36712596212342802,8349], [104968864520,w1,7947], [70877561608,w8,w91], [71137624840,16902895872000129,36044190735404801,36127756689547268,620124692684823,4789730630714046,8730586475627968,13797479674775616,34942857489973441,35001790206648075,36145352092819223,4467169107995,1961613841072144,7019677384442686,10406310114723518,16598965504969152,2130110], [105497363208,15209647696789633,36044190735405443,36127756689547268,65970832285719,6474079090458812,9843360696108606,14905717329725758,8444266540961216,34918222220254848,34957738341687302,36110061956996877,2101709447187,17193468290], [139857101576,19708574668177537,4570247938176,4785331770458245,12947883828413888,34918187856321920,36629166742937733,34966603410104329,33867196755386127,36140953782050453,1132504627470362,2], [208576578312,21960511920816257,584940320276608,6474216537817406,34903275071373502,34962205369884417,36110165577309838,128278292], [242936316680,21969445452791937,36136555466932608,11531679025873025,9007216494348990,36070580201512576,36114598252011275,36136555462876948,w152,0], [70602851080,w1,w19], [277029716744,w3,w18], [70604948232,w1,w19], [104964686600,w1,w19], [70873383688,w3,w18], [70607045384,w3,w18], [104966783752,w1,w19], [70875480840,w3,w18], [105235219208,w3,w18], [70609142536,w1,w19], [104968880904,w1,w19], [70877577992,w3,w18], [105237316360,w3,w18], [71137608584,21960340390559873,36132152319984000,281732142104576,34997391891366912,36149750407749398,278945820], [105497346952,22528134798655617,36037833703574915,36101368141914115,4570248241174,10696066308473218,36052987482791938,36083775687499782,34975400316870413,34434441942458130,2821354758283419,4776363605213186,16598965773371582,34913789184835646,36061784112717828,34971002001907721,34997391895879698,2206674116631], [174216823688,564290253766785,826835965321220,11540800746766654,14910184636779197,567399599312320], [277031797640,w1,268459797], [139058070408,w1,7947], [104966767496,w7,w41], [70875464584,w8,w91], [139060167560,w3,4432804896514], [104968864648,w7,w41], [70877561736,w8,w91], [139062264712,w1,7947], [104970961800,w7,w41], [70879658888,w8,w91], [71137624968,15209167197323393,36037765002989953,36127756420980739,831234280276609,8163203830776254,10406378838394814,836642496547390,2821348718018691,1398629256724481,5357078628549053,8145645484312000,10986955337566142,14918981535107650,3377837967904448,w103,134684699], [105497363336,21960512189251713,4570247954560,836023991894147,34909425500160130,36057385797754883,34966603154202631,34997357536141071,36158581401640986,278937858], [174216840072,19708402869485697,576144227238016,571797073298494,34913823905286400,36066216789483651,36677548199043081,36132157147930388,2206674116634], [242936316808,23658295313055873,36132087090315904,17592320712728,282453737441854,34913823905285760,34966569327206027,34993062031924623,4501524668053], [277029716872,w3,w18], [104964686728,w3,w18], [70873383816,w3,w18], [104966783880,w1,w19], [70875480968,w3,w18], [104968881032,w1,w19], [70877578120,w3,w18], [104970978184,w3,w18], [70879675272,w3,w18], [71137575944,34903275071357057,34412416001613581,35010586836541201,4570244112154]]
private theorem s2Chunk15_ok : s2Chunk15.all checkS2OneN = true := by decide +kernel
private def s2Chunk16 : List (List Nat) := [[71137592328,564427961155713,7591442205646860,9843394523137853,593771446174142], [71137608712,1690327867998337,2136071249931,2533394515705871,5348316631007936,11541143555639104,845404240350142,131], [174216823816,34903171992141953,34975400048402177,1132434024636178,1], [71137625096,15213633694875777,36044190729113985,2821352876875780,584991740280833,36048589167807488,34944680567349253,33845033371394060,34430112346955280,35010586836573845,37280117349064473,74767606505501,3096379906785465,5357113260933954,13238892061821378,16036188165999680,35708256578], [174216840200,564393332981889,4776313676111876,34899723712]]
private theorem s2Chunk16_ok : s2Chunk16.all checkS2OneN = true := by decide +kernel
private def allS2Data : List (List Nat) := s2Chunk0 ++ s2Chunk1 ++ s2Chunk2 ++ s2Chunk3 ++ s2Chunk4 ++ s2Chunk5 ++ s2Chunk6 ++ s2Chunk7 ++ s2Chunk8 ++ s2Chunk9 ++ s2Chunk10 ++ s2Chunk11 ++ s2Chunk12 ++ s2Chunk13 ++ s2Chunk14 ++ s2Chunk15 ++ s2Chunk16
private theorem allS2Data_ok : ∀ ws ∈ allS2Data, checkS2OneN ws = true :=
  List.all_eq_true.mp (by simp only [allS2Data, List.all_append, s2Chunk0_ok, s2Chunk1_ok, s2Chunk2_ok, s2Chunk3_ok, s2Chunk4_ok, s2Chunk5_ok, s2Chunk6_ok, s2Chunk7_ok, s2Chunk8_ok, s2Chunk9_ok, s2Chunk10_ok, s2Chunk11_ok, s2Chunk12_ok, s2Chunk13_ok, s2Chunk14_ok, s2Chunk15_ok, s2Chunk16_ok, Bool.and_self])
private theorem s2TreeData_ok : s2TreeData.eqInOrder (allS2Data.map s2HeaderKey) = some [] := by decide +kernel
private theorem step2Complete_ok : checkStep2Complete adjTable s2TreeData = true := by decide +kernel
private def surv1Data1 : List Nat := [844819532382209,137]
private theorem surv1Data1_ok : checkSurv1OneN 1 surv1Data1 = true := by decide +kernel
private def surv1Data2 : List Nat := [4213538474590338,8717390991787070,13221265780213952,16599206302026814,3377770862248256,36057316537179905,130228231]
private theorem surv1Data2_ok : checkSurv1OneN 2 surv1Data2 = true := by decide +kernel
private def surv1Data3 : List Nat := [1398619861582083,3650567055245760,6478648409326532,8743819540563524,10934177707690048,14360462914144964,1988929352846785,3378045746480384,w148,130392081]
private theorem surv1Data3_ok : checkSurv1OneN 3 surv1Data3 = true := by decide +kernel
private def surv1Data4 : List Nat := [1407411928072324,3659363148366272,10982419835356094,34907535681142976,36061818466131714,4707687129102]
private theorem surv1Data4_ok : checkSurv1OneN 4 surv1Data4 = true := by decide +kernel
private def surv1Data5 : List Nat := [1407411659636869,3650567592214976,845094425953214,34913823794135305,36057317078277891,9105733640199]
private theorem surv1Data5_ok : checkSurv1OneN 5 surv1Data5 = true := by decide +kernel
private def surv1Data6 : List Nat := [2590558648697094,5317531647329081,8308382600807878,10815426425538513,13784282582256339,16001037619006662,11277553334767282,34957806939410953,35001857856511757,0]
private theorem surv1Data6_ok : checkSurv1OneN 6 surv1Data6 = true := by decide +kernel
private def surv1Data7 : List Nat := [7023923212747143,13234495359551678,1395159248883009,34371008366526594,34438805897633548,1136936767364759,33921]
private theorem surv1Data7_ok : checkSurv1OneN 7 surv1Data7 = true := by decide +kernel
private def surv1Data8 : List Nat := [602583391551496]
private theorem surv1Data8_ok : checkSurv1OneN 8 surv1Data8 = true := by decide +kernel
private theorem surv1_all_ok : ∀ d, 1 ≤ d → d ≤ 8 → ∃ ws, checkSurv1OneN d ws = true := by
  intro d h1 h8; interval_cases d
  · exact ⟨surv1Data1, surv1Data1_ok⟩
  · exact ⟨surv1Data2, surv1Data2_ok⟩
  · exact ⟨surv1Data3, surv1Data3_ok⟩
  · exact ⟨surv1Data4, surv1Data4_ok⟩
  · exact ⟨surv1Data5, surv1Data5_ok⟩
  · exact ⟨surv1Data6, surv1Data6_ok⟩
  · exact ⟨surv1Data7, surv1Data7_ok⟩
  · exact ⟨surv1Data8, surv1Data8_ok⟩
private def surv2Data : List Nat := [36037730594998787,1128035709492999,7037254791315732,9280410744784576,836367073380542,24212139451367555,45622896200048770,24253579768486534,32156217856186764,31616084157441680,38388767631188501,28272643199641113,17901960601757,2489410294317211,4820518835290820,7024071947683014,9267215799830199,12077741745719621,14356066748959552,1373168747842884,34947221178958848,36092503593787147,36110165577309967,12095316442488861,845404240317246,133]
private theorem surv2Data_ok : checkSurv2OneN surv2Data = true := by decide +kernel

theorem main_h2 : OMA.R_oeis_a164735_R1.H2 :=
  h2_of_certs adjTable s1TreeData s2TreeData allS1Data allS2Data
    s1TreeData_ok allS1Data_ok step1Complete_ok
    s2TreeData_ok allS2Data_ok step2Complete_ok
    surv1_all_ok surv2Data surv2Data_ok


/-- H1 of `oeis-a164735.R1.H2.R1`: the classification `unbalanced_cover` proved above. -/
theorem step_h1 : OMA.R_oeis_a164735_R1_H2_R1.H1 := by
  intro n
  dsimp only
  intro h hl hnb
  exact unbalanced_cover adjTable s1TreeData s2TreeData allS1Data allS2Data
    s1TreeData_ok allS1Data_ok step1Complete_ok
    s2TreeData_ok allS2Data_ok step2Complete_ok
    surv1_all_ok surv2Data surv2Data_ok (n := n) (h := h) hl hnb

end ProofA164735H2

theorem OMA.solution : OMA.R_oeis_a164735_R1_H2_R1.H1 := ProofA164735H2.step_h1

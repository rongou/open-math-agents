import OMAStatements.S_oeis_a217626

open OMA.S_oeis_a217626

def hits : List ℤ → ℕ
  | a :: b :: l => (if (b-a)/9 = 1 then 1 else 0) + hits (b :: l)
  | _ => 0

lemma windows_eq (l : List ℤ) :
    windows 2 (matchWord 2 0) l = hits l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [windows, hits, ih]
      have h : (matchWord 2 0 [a,b] = true) ↔ (b-a)/9 = 1 := by
        change (([(b-a)/9] : List ℤ) == [1]) = true ↔ _
        simp
      simp [h]

lemma append_le (l r : List ℤ) : hits l + hits r ≤ hits (l ++ r) := by
  induction l with
  | nil => simp [hits]
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => exact Nat.le_refl 0
      | cons b r => simp [hits]
    | cons b l =>
      simp only [hits, List.cons_append] at *
      omega

lemma flat_le {α : Type} (l : List α) (f : α → List ℤ) :
    (l.map fun a => hits (f a)).sum ≤ hits (l.flatMap f) := by
  induction l with
  | nil => simp [hits]
  | cons a l ih =>
    simpa using (Nat.add_le_add_left ih (hits (f a))).trans (append_le (f a) (l.flatMap f))

lemma hits_shift (l : List ℤ) (c : ℤ) :
    hits (l.map fun a => a+c) = hits l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, hits] at *
      rw [show b+c-(a+c) = b-a by ring, ih]

lemma rows_shift (m k mask : ℕ) (p c : ℤ) :
    lexRows m k mask (p+c) = (lexRows m k mask p).map (fun a => a+10^k*c) := by
  induction k generalizing mask p c with
  | zero => simp [lexRows]
  | succ k ih =>
    simp only [lexRows, List.map_flatMap]
    apply List.flatMap_congr
    intro d _
    rw [show 10*(p+c)+(d:ℤ) = (10*p+d)+10*c by ring, ih]
    simp only [pow_succ]
    congr 1
    funext a
    ring

/- Each consecutive pair of remaining letters contributes one hit for each
   ordering of the other letters. The triple {0, 1, 10} contributes an
   additional hit from [0, 10, 1] to [1, 0, 10]. -/
def adj (mask : ℕ) : ℕ :=
  ((List.range 10).filter fun d => mask.testBit d && mask.testBit (d+1)).length

def bound (k mask : ℕ) : ℕ :=
  (k-2).factorial * adj mask + (if mask.testBit 0 && mask.testBit 1 && mask.testBit 10 then 1 else 0)

abbrev valid (k mask : ℕ) : Prop := mask < 2048 ∧ (letters 11 mask).length = k

def baseCheck (mask : ℕ) : Bool :=
  if (letters 11 mask).length = 3 then decide (bound 3 mask ≤ hits (lexRows 11 3 mask 0))
  else true

def stepCheck (mask : ℕ) : Bool :=
  let l := letters 11 mask
  let k := l.length
  if 3 < k then
    decide (bound k mask ≤ (l.map fun d => bound (k-1) (mask-2^d)).sum) &&
    l.all (fun d => decide (valid (k-1) (mask-2^d)))
  else true

-- Check the three-letter cases and the transfer of the bound to child masks.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma checks : (List.range 2048).all (fun m => baseCheck m && stepCheck m) = true := by
  decide +kernel

lemma lower (k mask : ℕ) (p : ℤ) (hk : 3 ≤ k) (hv : valid k mask) :
    bound k mask ≤ hits (lexRows 11 k mask p) := by
  have h := List.all_eq_true.mp checks mask (List.mem_range.mpr hv.1)
  have hlen := hv.2
  clear hv
  obtain he | he := eq_or_lt_of_le hk
  · cases he
    have hb := (Bool.and_eq_true_iff.mp h).1
    simp only [baseCheck, hlen, if_true, decide_eq_true_eq] at hb
    rw [← zero_add p, rows_shift, hits_shift]
    exact hb
  · have hs := (Bool.and_eq_true_iff.mp h).2
    simp only [stepCheck, hlen, if_pos he, Bool.and_eq_true_iff, decide_eq_true_eq,
      List.all_eq_true] at hs
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs
    rw [lexRows]
    refine hs.1.trans (le_trans ?_ (flat_le _ _))
    apply List.sum_le_sum
    intro d hd
    exact lower j (mask-2^d) (10*p+d) (by omega) (hs.2 d hd)
termination_by k


open OMA.S_oeis_a217626

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a217626.main) := by
  intro h
  have hw := (h 2 11 0 (by decide) (by decide) (by decide)).1
  change windows 2 (matchWord 2 0) (lexRows 11 11 2047 0) = 3628800 at hw
  rw [windows_eq] at hw
  have hb := lower 11 2047 0 (by decide) (by decide)
  have hn : bound 11 2047 = 3628801 := by decide
  omega

import OMAReductions.R_oeis_a352305_R2_H1_R1

-- Credit: @sashaMSU
-- Check all bounded even targets with bit masks certified in the Lean kernel.

namespace A352305SmallSieve

private def runMask (start width : ℕ) : ℕ := ((1 <<< width) - 1) <<< start

private theorem runMask_bit (start width n : ℕ) :
    (runMask start width).testBit n = true ↔ start ≤ n ∧ n < start+width := by
  rw [runMask, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- The positions 0, d, ..., (2^depth-1)d, built by doubling. -/
private def stripes (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth+1 => let lower := stripes d depth; lower ||| (lower <<< (d * 2^depth))

private theorem stripe_bit (d depth k : ℕ) (hk : k < 2^depth) :
    (stripes d depth).testBit (d*k) = true := by
  induction depth generalizing k with
  | zero =>
    have hzero : k=0 := by simpa using hk
    simp [stripes, hzero]
  | succ depth ih =>
    change ((stripes d depth) ||| ((stripes d depth) <<< (d * 2^depth))).testBit (d*k) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hlt : k < 2^depth
    · exact Or.inl (ih k hlt)
    · have hk' : k-2^depth < 2^depth := by rw [pow_succ] at hk; omega
      refine Or.inr ?_
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, ← Nat.mul_sub_left_distrib]
      exact ⟨decide_eq_true (Nat.mul_le_mul_left d (by omega)), ih _ hk'⟩

private def properMultiples (d : ℕ) : ℕ :=
  (stripes d (Nat.log 2 (100001/d)+1)) <<< (d*2)

private theorem properMultiple_bit {d q : ℕ} (hd : 0 < d)
    (hD : d ∣ q) (hl : 2*d ≤ q) (hq : q < 100001) :
    (properMultiples d).testBit q = true := by
  obtain ⟨k,rfl⟩ := hD
  have hk : 2 ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hd
    simpa only [Nat.mul_comm d 2] using hl
  have hdiv : k ≤ 100001/d := (Nat.le_div_iff_mul_le hd).2 (by simpa only [Nat.mul_comm k d] using hq.le)
  have hlt : k-2 < 2^(Nat.log 2 (100001/d)+1) :=
    ((Nat.sub_le ..).trans hdiv).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  rw [properMultiples, Nat.testBit_shiftLeft, Bool.and_eq_true, ← Nat.mul_sub_left_distrib]
  exact ⟨decide_eq_true (Nat.mul_le_mul_left d hk), stripe_bit d _ _ hlt⟩

private def clearMask (bits removed : ℕ) : ℕ := bits ^^^ (bits &&& removed)

private theorem clearMask_bit {a b n : ℕ} (h : (clearMask a b).testBit n = true) :
    a.testBit n = true ∧ b.testBit n = false := by
  rw [clearMask, Nat.testBit_xor, Nat.testBit_and] at h
  cases ha : a.testBit n <;> cases hb : b.testBit n <;> simp_all

private def sieveOn : List ℕ → ℕ
  | [] => runMask 2 99999
  | d::ds => clearMask (sieveOn ds) (properMultiples d)

private theorem sieveOn_bit {ds : List ℕ} {n : ℕ} (h : (sieveOn ds).testBit n = true) :
    (runMask 2 99999).testBit n = true ∧ ∀ d ∈ ds, (properMultiples d).testBit n = false := by
  induction ds with
  | nil => exact ⟨h, by simp⟩
  | cons d ds ih =>
    obtain ⟨hOld,hGone⟩ := clearMask_bit h
    obtain ⟨hStart,hRest⟩ := ih hOld
    refine ⟨hStart, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with heq | hmem
    · subst r
      exact hGone
    · exact hRest r hmem

private def divisorCandidates : List ℕ := (List.range 315).map (·+2)

private def sieve : ℕ := sieveOn divisorCandidates

private theorem primeFromSieve {n : ℕ} (h : sieve.testBit n = true) : n.Prime := by
  obtain ⟨hStart,hStruck⟩ := sieveOn_bit h
  obtain ⟨hn2,hnw⟩ := (runMask_bit 2 99999 n).mp hStart
  change n < 100001 at hnw
  by_contra hn
  let d := n.minFac
  have hd2 : 2 ≤ d := (Nat.minFac_prime (by omega : n≠1)).two_le
  have hsq : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have hd316 : d ≤ 316 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_left (show 317≤d from h) 2
    norm_num at hbig
    omega
  have hmem : d ∈ divisorCandidates :=
    List.mem_map.mpr ⟨d-2,List.mem_range.mpr (by omega), by omega⟩
  have hTwoD : 2*d ≤ n := calc
    _ ≤ d*d := Nat.mul_le_mul_right d hd2
    _ ≤ n := by simpa only [pow_two] using hsq
  have hFound := properMultiple_bit (show 0<d by omega) (Nat.minFac_dvd n) hTwoD hnw
  rw [hStruck d hmem] at hFound
  contradiction

private def pairMask (primes p : ℕ) : ℕ := (primes >>> (p+1)) <<< (2*p+1)

private theorem pairMask_bit {primes p n : ℕ} (h : (pairMask primes p).testBit n = true) :
    p < n-p ∧ primes.testBit (n-p) = true := by
  rw [pairMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at h
  obtain ⟨hlo,hprime⟩ := h
  have hindex : p+1+(n-(2*p+1)) = n-p := by omega
  exact ⟨by omega, hindex ▸ hprime⟩

private structure Masks where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ
  six : ℕ

private def maskAt (m : Masks) : ℕ → ℕ
  | 0 => m.one
  | 1 => m.two
  | 2 => m.three
  | 3 => m.four
  | 4 => m.five
  | 5 => m.six
  | _ => 0

/-- Inserting one row promotes each covered position to the next threshold. -/
private def insertMask (b : ℕ) (m : Masks) : Masks :=
  ⟨m.one ||| b, m.two ||| (b &&& m.one), m.three ||| (b &&& m.two),
    m.four ||| (b &&& m.three), m.five ||| (b &&& m.four), m.six ||| (b &&& m.five)⟩

private def countMasks (row : ℕ → ℕ) : List ℕ → Masks
  | [] => ⟨0,0,0,0,0,0⟩
  | p::ps => insertMask (row p) (countMasks row ps)

private theorem insertMask_succ (m : Masks) (b i : ℕ) (hi : i < 5) :
    maskAt (insertMask b m) (i+1) = maskAt m (i+1) ||| (b &&& maskAt m i) := by
  interval_cases i <;> rfl

private theorem countMasks_bit (row : ℕ → ℕ) (ps : List ℕ) (n i : ℕ) (hi : i < 6)
    (h : (maskAt (countMasks row ps) i).testBit n = true) :
    i+1 ≤ (ps.filter (fun p => (row p).testBit n)).length := by
  induction ps generalizing i with
  | nil =>
    interval_cases i <;> simp [countMasks, maskAt] at h
  | cons p ps ih =>
    simp only [List.filter_cons]
    cases i with
    | zero =>
      change ((maskAt (countMasks row ps) 0) ||| row p).testBit n = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with htail | hp
      · have hcount := ih 0 (by decide) htail
        split <;> simp_all
      · simp [hp]
    | succ i =>
      rw [countMasks, insertMask_succ _ _ _ (by omega)] at h
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with htail | ⟨hp,htail⟩
      · have hcount := ih (i+1) hi htail
        split
        · simpa only [List.length_cons] using Nat.le_succ_of_le hcount
        · exact hcount
      · have hcount := ih i (by omega) htail
        simpa [hp] using hcount

private theorem stripesWindow_bit {depth start width r : ℕ}
    (h : r < 2^depth) (hw : 2*r < width) :
    ((stripes 2 depth <<< start) &&& runMask start width).testBit (start+2*r) = true := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.le_add_right ..), stripe_bit 2 depth r h⟩
  · exact (runMask_bit start width _).mpr ⟨by omega, by omega⟩

private def needed : ℕ := (stripes 2 16 <<< 190) &&& runMask 190 99811

private theorem needed_bit {n : ℕ} (hl : 188 < n) (hu : n ≤ 100000) (he : Even n) :
    needed.testBit n = true := by
  obtain ⟨k,hk⟩ := he
  have heq : n = 190 + 2*(k-95) := by omega
  have hlt : k-95 < 2^16 := by norm_num; omega
  rw [heq]
  exact stripesWindow_bit hlt (by omega)

private def smallSummands : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
   619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
   733, 739, 743, 751]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem smallSummandsValid :
    (smallSummands.all (fun p => decide (3 ≤ p ∧ p ≤ 4096) && sieve.testBit p)) = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
private theorem smallSummandsNodup : smallSummands.Nodup := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem covers :
    (countMasks (pairMask sieve) smallSummands).six &&& needed = needed := by decide +kernel

theorem sixRepresentations (n : ℕ) (hl : 188 < n) (hu : n ≤ 100000) (he : Even n) :
    6 ≤ ((Finset.Icc 3 4096).filter
      (fun p => p < n-p ∧ p.Prime ∧ (n-p).Prime)).card := by
  have hw := needed_bit hl hu he
  have hcover : ((countMasks (pairMask sieve) smallSummands).six).testBit n = true := by
    simpa only [Nat.testBit_and, hw, Bool.and_true] using
      congrArg (fun m : ℕ => m.testBit n) covers
  let hits := smallSummands.filter (fun p => (pairMask sieve p).testBit n)
  have hcount : 6 ≤ hits.length := countMasks_bit (pairMask sieve) smallSummands n 5 (by decide) hcover
  have hnodup : hits.Nodup := smallSummandsNodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup] at hcount
  refine hcount.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hps,hbit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  have hsmall := List.all_eq_true.mp smallSummandsValid p hps
  rw [Bool.and_eq_true] at hsmall
  obtain ⟨hbound,hprime⟩ := hsmall
  obtain ⟨hlt,hq⟩ := pairMask_bit hbit
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (decide_eq_true_eq.mp hbound),
    hlt, primeFromSieve hprime, primeFromSieve hq⟩

end A352305SmallSieve

theorem OMA.solution : OMA.R_oeis_a352305_R2_H1_R1.H1 :=
  A352305SmallSieve.sixRepresentations

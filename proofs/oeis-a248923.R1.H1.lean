import OMAReductions.R_oeis_a248923_R1

/-!
# A248923, the first 400 indices

The witness indices k are from Michel Lagneau's table
https://oeis.org/A248923/b248923.txt (OEIS A248923).
The primality, indices and square identities are all checked here. We do not
need minimality of k. Each row gives k, p(n), p(k), p(n+k) and a square root.

The sieve encodes membership in a set of naturals by bits of a natural number.
A geometric series marks all multiples of a divisor except 0 and the divisor
itself. The seed 3 marks just 0 and 1. To read prime ranks, count the bits in
each complete 32768-bit block once and count the final partial block separately.
The parallel addition step groups adjacent fields in pairs. A zero high half
in each addend keeps carries inside the appropriate field.
-/

namespace A248923Rank

def bit (w : ℕ) := (1 : ℕ) <<< w
def marks (N p : ℕ) := (bit (p * (N / p + 1)) / (bit p - 1)) - (1 + bit p)
def sieve (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => marks N p ||| sieve N ps
def bm (N : ℕ) (ps : List ℕ) := (bit N - 1) ^^^ sieve N ps
def mask (w : ℕ) := (bit 32768 - 1) / (bit w + 1)
def addPairs (w x : ℕ) := (x &&& mask w) + ((x >>> w) &&& mask w)
def pop (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => addPairs (2^i) (pop x i)
def total (x : ℕ) := pop x 15 % bit 32768
def subtotal (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => subtotal m j + total ((m % bit ((j+1)*32768)) >>> (j*32768))
def score (m p : ℕ) :=
  let j := p / 32768
  subtotal m j + total ((m % bit p) >>> (j*32768))
def isRank (m k p : ℕ) := (p < 13300000) && decide (bit p ≤ m % bit (p+1)) && (score m p + 1 == k)
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
def check (m : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | n, (k,a,b,c,d) :: rs => n ≤ k && isRank m n a && isRank m k b && isRank m (n+k) c && a*b == c+d*d && check m (n+1) rs

/-- A word of k copies of the w-bit digit a (low bits first). -/
def copies (w a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^w * copies w a k + a

theorem bit_eq (w : ℕ) : bit w = 2^w := by simp [bit, Nat.shiftLeft_eq]

theorem copies_mul (w a k : ℕ) :
    (2^w-1) * copies w a k + a = 2^(w*k)*a := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, Nat.mul_succ, pow_add, mul_right_comm, ← ih]
    have h := Nat.two_pow_pos w
    generalize 2^w = x at *
    cases x with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; ring

theorem copies_bit (w a : ℕ) (ha : a < 2^w) (k i : ℕ) :
    (copies w a k).testBit i = true ↔ i < w*k ∧ a.testBit (i % w) = true := by
  induction k generalizing i with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, Nat.testBit_two_pow_mul_add _ ha, Nat.mul_succ]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h, and_iff_right (by omega : i < w*k+w)]
    · rename_i h
      rw [ih, Nat.mod_eq_sub_mod (by omega : i ≥ w)]
      exact and_congr_left' (by omega)

theorem marks_bit (N p i : ℕ) (hp : 2 ≤ p) (hi : i < N) :
    (marks N p).testBit i = true ↔ p < i ∧ p ∣ i := by
  have hp0 : 0 < p := by omega
  have ht := Nat.lt_mul_div_succ N hp0
  have hm := Nat.lt_two_pow_self (n := p)
  have hc : bit (p * (N / p + 1)) / (bit p - 1) = copies p 1 (N/p+1) := by
    rw [bit_eq, bit_eq]
    have h := copies_mul p 1 (N/p+1)
    rw [mul_one] at h
    exact (Nat.div_mod_unique (c := 1) (by omega : 0 < 2^p - 1)).mpr
      ⟨by rw [add_comm]; exact h, by omega⟩ |>.1
  unfold marks
  rw [hc, bit_eq]
  by_cases hn : N / p = 0
  · rw [hn] at ht ⊢
    simp [copies, show ¬ p < i by simp at ht; omega]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk] at ht ⊢
  have he : copies p 1 (k.succ + 1) - (1 + 2^p) = 2^(p+p) * copies p 1 k := by
    rw [copies, copies, pow_add]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [he, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq, copies_bit _ _ (by omega)]
  have mod : (i - (p + p)) % p = 0 ↔ p ∣ i - (p + p) :=
    Nat.dvd_iff_mod_eq_zero.symm
  have hbit (j : ℕ) : (1:ℕ).testBit j = true ↔ j = 0 := by
    rw [← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  rw [hbit, mod]
  rw [Nat.mul_succ, Nat.mul_succ] at ht
  constructor
  · rintro ⟨h, -, hd⟩
    exact ⟨by omega, by simpa [Nat.sub_add_cancel h] using dvd_add hd (dvd_add (dvd_refl p) (dvd_refl p))⟩
  · rintro ⟨h,hd⟩
    have hu : p+p ≤ i := by
      have hh := Nat.le_of_dvd (by omega : 0 < i-p) (Nat.dvd_sub hd (dvd_refl p))
      omega
    exact ⟨hu, by omega, Nat.dvd_sub hd (dvd_add (dvd_refl p) (dvd_refl p))⟩

theorem sieve_bit (N i : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) (hi : i < N) :
    (sieve N ps).testBit i = true ↔ i < 2 ∨ ∃ p ∈ ps, p < i ∧ p ∣ i := by
  induction ps with
  | nil =>
    change ((2:ℕ)^2-1).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons p ps ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, marks_bit _ _ _ (hps _ (by simp)) hi,
      ih (fun q hq => hps q (by simp [hq]))]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact or_left_comm

/-- Put a single bit at each trial divisor. -/
def singles : List ℕ → ℕ
  | [] => 0
  | p :: ps => bit p ||| singles ps

theorem singles_bit (ps : List ℕ) (i : ℕ) : (singles ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [singles]
  | cons p ps ih =>
    rw [singles, Nat.testBit_or, Bool.or_eq_true, bit_eq, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := p)]

/-- Check small divisor coverage by running the same sieve up to B. -/
def valid (N B : ℕ) (ps : List ℕ) : Bool :=
  decide (N ≤ B*B) && ps.all (fun p => 2 ≤ p) &&
    ((sieve B ps ||| singles ps) % bit B == bit B - 1)

theorem bm_correct (N B : ℕ) (ps : List ℕ) (hv : valid N B ps = true)
    (i : ℕ) (hi : i < N) : (bm N ps).testBit i = true ↔ i.Prime := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨hN,hp⟩,hc⟩ := hv
  rw [bm, bit_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  have h := sieve_bit N i ps hp hi
  simp only [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [h]
  constructor
  · intro hn
    by_contra hnprime
    have hi2 : 2 ≤ i := by omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hnprime
    have hb : i.minFac < B := by
      by_contra! hge
      have := Nat.mul_self_le_mul_self hge
      rw [pow_two] at hsq
      omega
    have hpr := Nat.minFac_prime (by omega : i ≠ 1)
    have h2 := hpr.two_le
    have hh := congrArg (fun x : ℕ => x.testBit i.minFac) hc
    simp only [bit_eq, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
      Nat.testBit_or, Nat.testBit_two_pow_sub_one, Bool.or_eq_true, singles_bit,
      sieve_bit B _ ps hp hb] at hh
    rcases hh with ((hl | ⟨p,hp',hl,hd⟩) | hm)
    · omega
    · exact (Nat.prime_def_lt'.mp hpr).2 p (hp p hp') hl hd
    · exact hn (Or.inr ⟨i.minFac,hm,by nlinarith, Nat.minFac_dvd i⟩)
  · intro hpri hno
    rcases hno with hlt | ⟨p,hmem,hlt,hd⟩
    · exact (not_lt.mpr hpri.two_le) hlt
    · exact (Nat.prime_def_lt'.mp hpri).2 p (hp p hmem) hlt hd

theorem mask_copies {w k : ℕ} (h : (w+w)*k = 32768) (hw : 0 < w) :
    mask w = copies (w+w) (2^w-1) k := by
  rw [mask, bit_eq, bit_eq, ← h]
  apply Nat.div_eq_of_eq_mul_right (by positivity)
  have he := copies_mul (w+w) (2^w-1) k
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^w-1 by have := Nat.lt_two_pow_self (n := w); omega)
  rw [← mul_assoc, show (2^w - 1) * (2^w + 1) = 2^(w+w) - 1 by
    rw [pow_add]
    have := Nat.two_pow_pos w
    generalize 2^w = x at *
    cases x with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; exact Nat.eq_sub_of_add_eq (by ring)]
  rw [mul_comm (2^w-1), Nat.sub_one_mul]
  omega

/-- Get the w bits starting at position u. -/
def win (x u w : ℕ) := (x >>> u) % 2^w

theorem win_bit (x u w i : ℕ) :
    (win x u w).testBit i = (decide (i < w) && x.testBit (u+i)) := by
  rw [win, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem win_mask (x u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u+(w+w) ≤ 32768) :
    win (x &&& mask w) u (w+w) = win x u w := by
  obtain ⟨k,hk⟩ := hd
  rw [mask_copies hk.symm hw]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [win_bit, win_bit, Nat.testBit_and]
  by_cases hi : i < w+w
  · have hm : (copies (w+w) (2^w-1) k).testBit (u+i) = true ↔ i < w := by
      have hlt : 2^w - 1 < 2^(w+w) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+w by omega)
        have := Nat.two_pow_pos w
        omega
      rw [copies_bit _ _ hlt, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd hu, zero_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      omega
    simp only [decide_eq_true hi, Bool.true_and]
    by_cases hw' : i < w
    · simp [hm.mpr hw', hw']
    · simp [Bool.eq_false_iff.mpr (mt hm.mp hw'), hw']
  · simp [hi, show ¬ i < w by omega]

theorem mask_carry (x y u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u ≤ 32768) :
    (x &&& mask w) % 2^u + (y &&& mask w) % 2^u < 2^u := by
  obtain ⟨k, rfl⟩ := hu
  cases k with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Nat.mul_succ] at *
    let a := (w+w)*k
    have hl (z : ℕ) : (z &&& mask w) % 2^(a+(w+w)) < 2^w * 2^a := by
      have hh := win_mask z a w hw hd (dvd_mul_right _ k) hub
      have hh' : win (z &&& mask w) a (w+w) < 2^w := by
        rw [hh]
        exact Nat.mod_lt _ (Nat.two_pow_pos w)
      rw [win, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add] at hh'
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hh'
    have hbound : 2^w * 2^a + 2^w * 2^a ≤ 2^(a+(w+w)) := by
      rw [← two_mul, ← mul_assoc, ← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (Nat.add_lt_add (hl x) (hl y)) hbound

theorem win_add (x y u w : ℕ) (hc : x % 2^u + y % 2^u < 2^u)
    (hb : win x u w + win y u w < 2^w) :
    win (x+y) u w = win x u w + win y u w := by
  have he : (x+y) / 2^u = x / 2^u + y / 2^u := by
    refine ((Nat.div_mod_unique (c := x % 2^u + y % 2^u) (Nat.two_pow_pos u)).mpr ⟨?_,hc⟩).1
    rw [mul_add]
    have := Nat.mod_add_div x (2^u)
    have := Nat.mod_add_div y (2^u)
    omega
  simp only [win, Nat.shiftRight_eq_div_pow] at *
  rw [he, Nat.add_mod, Nat.mod_eq_of_lt hb]

theorem win_pairs (x u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u+(w+w) ≤ 32768) :
    win (addPairs w x) u (w+w) = win x u w + win x (u+w) w := by
  have hs : win (x >>> w) u w = win x (u+w) w := by
    simp only [win, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add, mul_comm]
  rw [addPairs, win_add _ _ _ _ (mask_carry x (x >>> w) u w hw hd hu (by omega))]
  · rw [win_mask _ _ _ hw hd hu hub, win_mask _ _ _ hw hd hu hub, hs]
  · rw [win_mask _ _ _ hw hd hu hub, win_mask _ _ _ hw hd hu hub]
    have h (z : ℕ) : win z u w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hl : 2^w + 2^w ≤ 2^(w+w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (Nat.add_lt_add (h _) (h _)) hl

theorem pop_correct (x j u : ℕ) (hj : j ≤ 15) (hu : 2^j ∣ u)
    (hub : u+2^j ≤ 32768) :
    win (pop x j) u (2^j) = Nat.count (fun i => x.testBit (u+i) = true) (2^j) := by
  induction j generalizing u with
  | zero =>
    have he := Nat.count_succ (fun i => x.testBit (u+i) = true) 0
    rw [zero_add] at he
    rw [pop, pow_zero, he, Nat.count_zero, zero_add, add_zero, win,
      Nat.shiftRight_eq_div_pow, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  | succ j ih =>
    have hd := Nat.pow_dvd_pow 2 hj
    change 2^(j+1) ∣ 32768 at hd
    rw [pow_succ, mul_two] at hu hub hd
    have hu' : 2^j ∣ u := dvd_trans (dvd_add (dvd_refl _) (dvd_refl _)) hu
    rw [pop, pow_succ, mul_two, win_pairs _ _ _ (by positivity) hd hu hub, Nat.count_add,
      ih u (by omega) hu' (by omega), ih (u+2^j) (by omega) (dvd_add hu' (dvd_refl _)) (by omega)]
    simp only [Nat.add_assoc]

/-- Number of set bits in a word of at most 32768 bits. -/

theorem total_correct (x : ℕ) :
    total x = Nat.count (fun i => x.testBit i = true) 32768 := by
  have he := pop_correct x 15 0 le_rfl (dvd_zero _) le_rfl
  change win (pop x 15) 0 32768 = Nat.count _ 32768 at he
  simpa only [total, bit_eq, win, Nat.shiftRight_zero, zero_add] using he

/-- Count a slice by discarding whole lower blocks after truncating at the upper end. -/
theorem count_slice (m u p : ℕ) (hu : u ≤ p) (hp : p ≤ u + 32768) :
    Nat.count (fun i => m.testBit i = true) u + total ((m % bit p) >>> u)
      = Nat.count (fun i => m.testBit i = true) p := by
  rw [total_correct, bit_eq]
  conv => rhs; rw [← Nat.add_sub_of_le hu, Nat.count_add]
  apply congrArg (Nat.count (fun i => m.testBit i = true) u + ·)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  rw [← and_assoc]
  exact and_congr_left' (by omega)

theorem subtotal_correct (m j : ℕ) : subtotal m j =
    Nat.count (fun i => m.testBit i = true) (j*32768) := by
  induction j with
  | zero => simp [subtotal]
  | succ j ih =>
    rw [subtotal, ih]
    exact count_slice _ _ _ (by omega) (by omega)

theorem score_correct (m p : ℕ) : score m p = Nat.count (fun i => m.testBit i = true) p := by
  unfold score
  dsimp only
  rw [subtotal_correct]
  exact count_slice _ _ _ (by omega) (by omega)

theorem rank_correct (m : ℕ)
    (hm : ∀ i < 13300000, m.testBit i = true ↔ Nat.Prime i)
    (k p : ℕ) (h : isRank m k p = true) : Nat.nth Nat.Prime (k-1) = p := by
  simp only [isRank, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bit_eq, score_correct] at h
  obtain ⟨⟨hp, ht⟩, rfl⟩ := h
  have hw : (m % 2^(p+1)).testBit p = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : p < p+1), Bool.true_and] at hw
  have he : Nat.count (fun i => m.testBit i = true) p = Nat.count Nat.Prime p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    exact Finset.filter_congr (fun i hi => hm i (lt_trans (Finset.mem_range.mp hi) hp))
  rw [he, Nat.add_sub_cancel]
  exact Nat.nth_count ((hm p hp).mp hw)

theorem sound (m : ℕ) (hm : ∀ i < 13300000, m.testBit i = true ↔ Nat.Prime i)
    (rs : List Row) (n : ℕ) (h : check m n rs = true) :
    ∀ j, n ≤ j → j < n + rs.length →
      ∃ k : ℕ, j ≤ k ∧ IsSquare ((Nat.nth Nat.Prime (j-1) : ℤ) *
        (Nat.nth Nat.Prime (k-1) : ℤ) - (Nat.nth Nat.Prime (j+k-1) : ℤ)) := by
  induction rs generalizing n with
  | nil => simp only [List.length_nil]; intros; omega
  | cons r rs ih =>
    obtain ⟨k,a,b,c,d⟩ := r
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,hc⟩,hd⟩,hr⟩ := h
    intro j hj hj'
    rw [List.length_cons] at hj'
    by_cases hnj : n = j
    · subst j
      refine ⟨k,hk,(d : ℤ),?_⟩
      rw [rank_correct _ hm _ _ ha, rank_correct _ hm _ _ hb, rank_correct _ hm _ _ hc,
        ← Nat.cast_mul, hd, Nat.cast_add, Nat.cast_mul]
      ring
    · exact ih (n+1) hr j (by omega) (by omega)

/-- Trial divisors. Only their coverage up to the square-root bound is needed. -/
def divisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
   73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,
   179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,
   283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,
   547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,
   661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,
   811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,
   947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,
   1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,
   1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,
   1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,
   1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,
   1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,
   1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,
   1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,
   2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,
   2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,
   2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,
   2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,
   2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,
   2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,
   3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,
   3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,
   3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,
   3581,3583,3593,3607,3613,3617,3623,3631,3637,3643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverage : valid 13300000 3650 divisors = true := by decide +kernel

def witnesses : List Row :=
  [(1,2,2,3,1),
   (3,3,5,11,2),
   (5,5,11,19,6),
   (57,7,269,283,40),
   (99,11,523,569,72),
   (10,13,29,53,18),
   (30,17,113,157,42),
   (17,19,59,97,32),
   (28,23,107,157,48),
   (91,29,467,547,114),
   (398,31,2729,2803,286),
   (2638,37,23719,23827,924),
   (292,41,1907,2011,276),
   (1383,43,11471,11617,694),
   (69,47,347,433,126),
   (1055,53,8431,8599,662),
   (860,59,6673,6823,622),
   (679,61,5081,5237,552),
   (10782,67,113921,114143,2742),
   (5440,71,53327,53593,1932),
   (1630,73,13781,13997,996),
   (997,79,7883,8101,784),
   (640,83,4751,4957,624),
   (34,89,139,271,110),
   (186,97,1109,1297,326),
   (1248,101,10163,10399,1008),
   (102,103,557,727,238),
   (2039,107,17761,18043,1372),
   (1457,109,12163,12451,1146),
   (95,113,499,691,236),
   (7621,127,77557,77863,3126),
   (3980,131,37573,37963,2210),
   (273,137,1753,2017,488),
   (4005,139,37871,38273,2286),
   (1071,149,8599,8867,1128),
   (889,151,6911,7237,1018),
   (56,157,263,487,202),
   (6309,163,62897,63347,3192),
   (4295,167,41039,41413,2610),
   (211,173,1297,1597,472),
   (6423,179,64109,64627,3378),
   (1004,181,7949,8353,1196),
   (2689,191,24151,24677,2142),
   (427,193,2963,3343,754),
   (542,197,3917,4273,876),
   (463,199,3299,3637,808),
   (2430,211,21647,22093,2132),
   (4815,223,46591,47137,3216),
   (223,227,1409,1747,564),
   (277,229,1787,2179,638),
   (70,233,349,661,284),
   (29151,239,339583,340237,8990),
   (2999,241,27437,27961,2566),
   (6596,251,66067,66721,4064),
   (5037,257,49009,49549,3542),
   (6727,263,67523,68113,4206),
   (383,269,2647,3079,842),
   (1652,271,13999,14593,1944),
   (12778,277,137219,137947,6154),
   (87,281,449,853,354),
   (89,283,461,863,360),
   (10021,293,104959,105691,5536),
   (3057,307,28019,28649,2928),
   (11111,311,117763,118529,6042),
   (4975,313,48353,49033,3884),
   (38924,317,466087,467083,12136),
   (3767,331,35363,36097,3416),
   (393,337,2699,3259,952),
   (8728,347,90121,90931,5584),
   (65071,349,815291,816223,16844),
   (112,353,613,1093,464),
   (4496,359,43013,43891,3924),
   (9855,367,103007,103969,6140),
   (152,373,881,1429,572),
   (26944,379,311897,312799,10858),
   (375,383,2557,3187,988),
   (552,389,4003,4651,1246),
   (369284,397,5321621,5322701,45906),
   (13651,401,147689,148693,7686),
   (11536,409,122653,123601,7074),
   (43335,419,523597,524707,14794),
   (293,421,1913,2557,896),
   (1188,431,9623,10357,2034),
   (2506,433,22391,23203,3110),
   (592,439,4337,5059,1378),
   (44098,443,533641,534799,15358),
   (1581,449,13313,14173,2442),
   (12600,457,135277,136273,7854),
   (2971,461,27091,28051,3530),
   (98,463,521,1123,490),
   (38462,467,460063,461257,14642),
   (5527,479,54331,55333,5096),
   (12795,487,137413,138547,8172),
   (1967,491,17047,17977,2890),
   (8356,499,85889,87011,6540),
   (352,503,2377,3167,1092),
   (2834,509,25741,26713,3616),
   (5277,521,51563,52639,5178),
   (1912,523,16493,17483,2934),
   (1318,541,10847,11827,2420),
   (285856,547,4040627,4042069,46970),
   (2385,557,21211,22171,3434),
   (493,563,3529,4363,1408),
   (251,569,1597,2389,952),
   (11777,571,125507,126733,8458),
   (6287,577,62627,63743,6006),
   (604,587,4447,5393,1614),
   (3970,593,37507,38707,4712),
   (8933,599,92467,93637,7436),
   (1103,601,8849,9833,2304),
   (1336,607,11003,12097,2582),
   (1467,613,12269,13297,2740),
   (22092,617,250741,252013,12428),
   (793,619,6079,7057,1938),
   (35076,631,415957,417523,16188),
   (1380,641,11443,12527,2706),
   (323,643,2141,3079,1172),
   (1030,647,8219,9277,2304),
   (1129,653,9103,10163,2436),
   (115660,659,1521031,1522933,31636),
   (6838,661,68791,70207,6738),
   (6983,673,70481,71789,6882),
   (88242,677,1134883,1136587,27698),
   (211,683,1297,2251,940),
   (662,691,4951,6037,1848),
   (3215,701,29629,31013,4554),
   (10104,709,105977,107449,8662),
   (1509,719,12637,13859,3012),
   (428292,727,6241661,6243691,67316),
   (6607,733,66179,67607,6960),
   (12056,739,128813,130307,9750),
   (14833,743,161773,163403,10956),
   (606,751,4457,5623,1828),
   (5387,757,52769,54277,6316),
   (459,761,3253,4349,1572),
   (2334,769,20731,22039,3990),
   (1506,773,12611,13903,3120),
   (8282,787,85049,86587,8176),
   (2610,797,23447,24859,4320),
   (188,809,1123,2203,952),
   (162,811,953,1999,878),
   (2482,821,22133,23593,4260),
   (2876,823,26171,27689,4638),
   (1170,827,9439,10789,2792),
   (33401,829,394007,395959,18062),
   (10790,839,114001,115763,9774),
   (936,853,7349,8693,2502),
   (1159,857,9371,10723,2832),
   (29141,859,339373,341311,17064),
   (1827,863,15661,17167,3674),
   (17006,877,188029,189877,12834),
   (15891,881,174673,176509,12398),
   (2232,883,19717,21211,4170),
   (6020,887,59557,61363,7264),
   (185376,907,2533733,2536087,47912),
   (11621,911,123661,125507,10608),
   (8818,919,91163,92893,9148),
   (210,929,1291,2503,1094),
   (6649,937,66713,68477,7902),
   (4056,941,38453,40129,6012),
   (45653,947,554347,556609,22900),
   (380,953,2617,3917,1578),
   (584,967,4259,5669,2028),
   (666,971,4973,6367,2196),
   (41529,977,499879,502039,22088),
   (618,983,4561,6007,2116),
   (6780,991,68087,70117,8210),
   (881,997,6841,8377,2610),
   (528,1009,3797,5237,1956),
   (4934,1013,47869,49697,6960),
   (148225,1019,1990081,1992439,45010),
   (66615,1021,836153,838597,29204),
   (258,1031,1627,3001,1294),
   (144817,1033,1940123,1942543,44746),
   (295,1039,1933,3331,1416),
   (623,1049,4603,6131,2196),
   (4059,1051,38501,40387,6358),
   (12655,1061,135851,137911,12000),
   (4102,1063,38933,40879,6430),
   (1650,1069,13967,15679,3862),
   (2396,1087,21341,23071,4814),
   (43109,1091,520633,522919,23822),
   (928,1093,7253,8933,2814),
   (769,1097,5851,7523,2532),
   (75502,1103,958369,961003,32498),
   (21083,1109,238267,240599,16248),
   (544,1117,3923,5527,2092),
   (34442,1123,407861,410239,21392),
   (16315,1129,179719,182107,14238),
   (948,1151,7487,9181,2934),
   (14613,1153,159191,161459,13542),
   (3863,1163,36451,38449,6508),
   (3216,1171,29633,31699,5888),
   (92972,1181,1200527,1203343,37638),
   (62168,1187,775949,778567,30336),
   (1082,1193,8689,10453,3218),
   (13120,1201,141269,143669,13020),
   (921,1213,7211,9007,2956),
   (16085,1217,176983,179411,14670),
   (119452,1223,1575517,1578407,43878),
   (107503,1229,1405597,1408597,41546),
   (772,1231,5867,7681,2686),
   (1008,1237,8009,9817,3146),
   (2405,1249,21419,23431,5170),
   (527,1259,3793,5531,2184),
   (2067,1277,18043,20107,4798),
   (3886,1279,36653,38851,6844),
   (1013,1283,8059,9901,3214),
   (43746,1289,528973,531793,26102),
   (6587,1291,65957,68311,9224),
   (93564,1297,1209269,1212149,39588),
   (34758,1301,411823,414679,23138),
   (5960,1303,58967,61357,8762),
   (319105,1307,4549021,4552363,77078),
   (978,1319,7703,9661,3186),
   (14979,1321,163573,166297,14694),
   (27252,1327,315697,318319,20460),
   (34477,1361,408283,411067,23564),
   (5923,1367,58511,60937,8940),
   (806,1373,6199,8171,2916),
   (7358,1381,74597,77141,10146),
   (419,1399,2897,4759,2012),
   (822,1409,6317,8329,2982),
   (11820,1423,126011,128657,13386),
   (634,1427,4691,6661,2586),
   (6263,1429,62327,64927,9434),
   (16766,1433,185221,187897,16286),
   (2922,1439,26647,28933,6190),
   (7823,1447,79861,82351,10746),
   (13357,1451,144203,146953,14460),
   (93863,1453,1213259,1216543,41972),
   (427,1459,2963,4933,2078),
   (15139,1471,165553,168463,15600),
   (620,1481,4583,6607,2604),
   (7542,1483,76679,79357,10660),
   (17151,1487,189799,192677,16794),
   (5793,1489,57131,59659,9220),
   (459522,1493,6731401,6735037,100216),
   (453,1499,3203,5197,2190),
   (2485,1511,22157,24571,5784),
   (960,1523,7561,9739,3392),
   (41015,1531,493277,496303,27472),
   (361,1543,2437,4447,1938),
   (404357,1549,5868217,5872033,95310),
   (327895,1553,4683589,4687153,85258),
   (24534,1559,281227,284269,20932),
   (11615,1567,123593,126487,13912),
   (59284,1571,736741,740011,34010),
   (52885,1579,650873,654163,32048),
   (799,1583,6131,8377,3114),
   (121442,1597,1604111,1607663,50598),
   (4088,1601,38791,41507,7878),
   (97388,1607,1262917,1266323,45036),
   (5944,1609,58757,61613,9720),
   (4991,1613,48523,51263,8844),
   (13058,1619,140587,143629,15082),
   (29362,1621,342233,345577,23546),
   (2734,1627,24691,27361,6336),
   (29823,1637,348043,351347,23862),
   (400,1657,2741,4937,2130),
   (2201,1663,19427,21977,5682),
   (9388,1667,97609,100699,12752),
   (420,1669,2903,5107,2200),
   (4297,1693,41051,43787,8334),
   (62419,1697,779341,782941,36356),
   (59685,1699,742199,746101,35500),
   (287,1709,1873,4013,1788),
   (50326,1721,616219,619763,32556),
   (1310,1723,10739,13297,4300),
   (30217,1733,353047,356467,24728),
   (555,1741,4019,6343,2644),
   (25401,1747,292223,295837,22588),
   (37273,1753,444109,447841,27894),
   (88297,1759,1135657,1139539,44682),
   (25141,1777,289019,292427,22656),
   (8223,1783,84377,87547,12262),
   (1646,1787,13921,16631,4986),
   (567,1789,4127,6547,2716),
   (4036,1801,38237,41221,8296),
   (124675,1811,1650553,1654519,54658),
   (38126,1823,455491,459229,28808),
   (8316,1831,85439,88793,12504),
   (6810,1847,68489,71647,11244),
   (13183,1861,141971,145531,16250),
   (11806,1867,125813,129187,15322),
   (14693,1871,160087,163573,17302),
   (7490,1873,76081,79357,11934),
   (33016,1877,389401,392893,27028),
   (46238,1879,562297,566047,32496),
   (1446,1889,12073,14821,4774),
   (116962,1901,1539973,1544209,54092),
   (3592,1907,33563,36637,7998),
   (84544,1913,1083721,1087873,45520),
   (10439,1931,109843,113233,14560),
   (3806,1933,35831,38923,8320),
   (247008,1949,3451411,3456023,81996),
   (9824,1951,102593,106207,14144),
   (927,1973,7247,9931,3780),
   (30507,1979,356803,360781,26566),
   (70149,1987,884417,888479,41910),
   (222230,1993,3081061,3085609,78342),
   (73500,1997,930323,934567,43092),
   (2294,1999,20323,23293,6372),
   (1501,2003,12569,15451,5016),
   (249132,2011,3484421,3489287,83688),
   (3785,2017,35537,38833,8464),
   (36655,2027,436091,440281,29724),
   (301704,2029,4282423,4287403,93192),
   (1475,2039,12347,15277,5016),
   (551672,2053,8189561,8194777,129634),
   (3580,2063,33427,36697,8302),
   (445,2069,3121,5749,2540),
   (49863,2081,610063,614219,35622),
   (83041,2083,1063079,1067441,47046),
   (5122,2087,49877,53299,10200),
   (454,2089,3209,5857,2588),
   (59568,2099,740527,745117,39416),
   (46749,2111,569083,573109,34652),
   (56094,2113,693827,698051,38280),
   (2829,2129,25679,28927,7392),
   (381365,2131,5508761,5514007,108322),
   (946,2137,7477,10333,3996),
   (16830,2141,185947,189823,19948),
   (1524,2143,12781,15859,5232),
   (80885,2153,1032701,1037089,47142),
   (1678,2161,14303,17419,5558),
   (509,2179,3637,6427,2814),
   (480789,2203,7064977,7070347,124728),
   (62995,2207,787123,791561,41670),
   (805,2213,6197,9157,3702),
   (25745,2221,296687,300931,25664),
   (1380,2237,11443,14627,5058),
   (104297,2239,1360517,1365163,55180),
   (104568,2243,1364299,1369021,55306),
   (237538,2251,3309473,3314459,86292),
   (2830,2267,25693,29131,7630),
   (9344,2269,97103,101107,14840),
   (603,2273,4441,7417,3176),
   (2543,2281,22751,26227,7202),
   (994,2287,7873,10987,4242),
   (9347,2293,97151,101159,14922),
   (11941,2297,127507,131479,17110),
   (3060,2309,28051,31643,8046),
   (867028,2311,13292753,13298359,175232),
   (15667,2333,172009,176213,20028),
   (5582,2339,54907,58573,11330),
   (9999,2341,104723,108827,15654),
   (4094,2347,38861,42463,9548),
   (51989,2351,638767,643681,38744),
   (11405,2357,121171,125231,16896),
   (39726,2371,476243,480937,33596),
   (137363,2377,1832669,1838069,65988),
   (8778,2381,90697,94693,14692),
   (26578,2383,307091,311737,27046),
   (10440,2389,109847,114067,16196),
   (12334,2393,132103,136303,17776),
   (62782,2399,784243,789001,43366),
   (87929,2411,1130641,1135451,52200),
   (1592,2417,13421,16921,5694),
   (585,2423,4261,7459,3212),
   (363263,2437,5228441,5233981,112856),
   (378482,2441,5463721,5469517,115462),
   (8075,2447,82601,86851,14214),
   (619,2459,4567,7753,3350),
   (139826,2467,1868051,1873433,67872),
   (18667,2473,208379,212851,22696),
   (26571,2477,306991,311807,27570),
   (11640,2503,123863,128273,17604),
   (3936,2521,37139,41143,9674),
   (1633,2531,13807,17417,5910),
   (2810,2539,25471,29269,8040),
   (71328,2543,900719,905917,47850),
   (13319,2549,143687,148207,19134),
   (548,2551,3947,7213,3172),
   (45635,2557,554117,559213,37634),
   (1998,2579,17383,21121,6694),
   (479,2591,3407,6637,2970),
   (33644,2593,397289,402277,32090),
   (62681,2609,782891,788023,45186),
   (647533,2617,9723893,9729917,159492),
   (53566,2621,660013,665017,41584),
   (30855,2633,361411,366199,30842),
   (28220,2647,327647,332473,29444),
   (1468,2657,12277,15889,5710),
   (30423,2659,355559,360817,30742),
   (1732,2663,14779,18493,6272),
   (1072,2671,8609,12203,4794),
   (151694,2677,2039819,2045539,73882),
   (38136,2683,455603,460913,34956),
   (12464,2687,133583,138157,18942),
   (312456,2689,4446821,4452769,109330),
   (445,2693,3121,6449,2898),
   (60480,2699,753229,758671,45080),
   (4153,2707,39451,43633,10332),
   (97762,2711,1268011,1273421,58620),
   (524253,2713,7753439,7759943,145008),
   (2021,2719,17579,21557,6912),
   (1299,2729,10651,14479,5390),
   (2777,2731,25163,29209,8288),
   (44907,2741,544403,549739,38622)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem verified : check (bm 13300000 divisors) 1 witnesses = true := by decide +kernel

end A248923Rank

open A248923Rank

theorem OMA.solution : OMA.R_oeis_a248923_R1.H1 := by
  intro n hn h400
  have hw : witnesses.length = 400 := by decide +kernel
  exact sound _ (bm_correct _ _ _ coverage) _ _ verified n hn (by omega)

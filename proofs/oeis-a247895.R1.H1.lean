import OMAReductions.R_oeis_a247895_R1

/-!
# A247895 for 1 through 16

The parent reduction records a computational search by @goldjoshua81-dev.
Here the witnesses are independently generated and checked in the kernel.
No minimality claim is needed. Each row gives the index k and an offset i
such that the k-th prime is K+i, where K is the start of the segment.

Adapted from our rank certificate for A248923.R1.H1. Each bit marks one
number. A geometric series marks multiples of each trial divisor. At zero
the sieve also excludes 0 and 1 and preserves the divisors themselves.
Later segments shift the periodic mask in the division itself. A population
count over 32768-bit blocks recovers ranks within a segment, and the total
passes to the next segment. This keeps intermediate masks small even for
the last witness at 25874843.
-/

namespace Rank247895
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

/-- Sieve the interval [K,K+N) once all trial divisors lie below K.
Use the same numerator for every divisor in a segment. Absorbing the
shift into the denominator saves two long words per divisor. -/
def shiftedMarks (K N p : ℕ) :=
  bit (N+5150) / ((bit p - 1) * bit ((N+5150+K) % p))

def shiftedSieve (K N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => shiftedMarks K N p ||| shiftedSieve K N ps

def shifted (K N : ℕ) (ps : List ℕ) := (bit N - 1) ^^^ shiftedSieve K N ps

theorem shiftedMarks_bit (K N p i : ℕ) (hp : 2 ≤ p) (hb : p ≤ 5150) (hi : i < N) :
    (shiftedMarks K N p).testBit i = true ↔ p ∣ K+i := by
  have hp0 : 0 < p := by omega
  have hm := Nat.lt_two_pow_self (n := p)
  let w := N+5150
  let j := (w+K%p)/p
  have hw : w + K%p = p*j + (w+K)%p := by
    rw [← Nat.add_mod_mod]
    exact (Nat.div_add_mod (w+K%p) p).symm
  have hs : shiftedMarks K N p = (bit (p*j) / (bit p - 1)) >>> (K%p) := by
    change bit w / ((bit p - 1) * bit ((w+K)%p)) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, bit_eq, bit_eq, bit_eq, bit_eq]
    rw [Nat.mul_comm (2^p-1), Nat.mul_comm (2^p-1), ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    have eq : 2^w / 2^((w+K)%p) = 2^(p*j) / 2^(K%p) := by
      have hh := Nat.mod_lt (w+K) hp0
      have ha : w - (w+K)%p + (w+K)%p = w := by unfold w at *; omega
      have hd : w - (w+K)%p + K%p = p*j := by omega
      conv => lhs; lhs; arg 2; rw [← ha]
      conv => rhs; lhs; arg 2; rw [← hd]
      rw [pow_add, pow_add _ _ (K%p), Nat.mul_div_cancel _ (by positivity),
        Nat.mul_div_cancel _ (by positivity)]
    rw [eq]
  have hc : bit (p*j) / (bit p - 1) = copies p 1 j := by
    rw [bit_eq, bit_eq]
    have h := copies_mul p 1 j
    rw [mul_one] at h
    exact (Nat.div_mod_unique (c := 1) (by omega : 0 < 2^p - 1)).mpr
      ⟨by rw [add_comm]; exact h, by omega⟩ |>.1
  have hlt : K % p + i < p*j := by
    have := Nat.mod_lt (w+K) hp0
    unfold w at *
    omega
  have hbit (j : ℕ) : (1:ℕ).testBit j = true ↔ j = 0 := by
    rw [← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  rw [hs, hc, Nat.testBit_shiftRight, copies_bit _ _ (by omega),
    and_iff_right hlt, hbit, Nat.mod_add_mod, Nat.dvd_iff_mod_eq_zero]

theorem shiftedSieve_bit (K N i : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 5150)
    (hi : i < N) : (shiftedSieve K N ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ K+i := by
  induction ps with
  | nil => simp [shiftedSieve]
  | cons p ps ih =>
    rw [shiftedSieve, Nat.testBit_or, Bool.or_eq_true, shiftedMarks_bit _ _ _ _ (hps _ (by simp)).1 (hps _ (by simp)).2 hi,
      ih (fun q hq => hps q (by simp [hq]))]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem shifted_correct (K N B : ℕ) (ps : List ℕ) (hv : valid (K+N) B ps = true)
    (hK : 2 ≤ K) (hp : ∀ p ∈ ps, p < K ∧ p ≤ 5150) (i : ℕ) (hi : i < N) :
    (shifted K N ps).testBit i = true ↔ Nat.Prime (K+i) := by
  have hi' : K+i < K+N := by omega
  rw [← bm_correct (K+N) B ps hv (K+i) hi']
  have hps : ∀ p ∈ ps, 2 ≤ p := by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv.1.2
  rw [shifted, bm, bit_eq, bit_eq, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, decide_eq_true hi, decide_eq_true hi']
  simp only [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [shiftedSieve_bit K N i ps (fun p h => ⟨hps p h,(hp p h).2⟩) hi, sieve_bit (K+N) (K+i) ps hps hi',
    or_iff_right (by omega : ¬ K+i < 2)]
  apply not_congr
  exact ⟨fun ⟨p,hp',hd⟩ => ⟨p,hp',(hp p hp').1.trans_le (Nat.le_add_right K i),hd⟩,
    fun ⟨p,hp',_,hd⟩ => ⟨p,hp',hd⟩⟩

open OMA.S_oeis_a247895

def Witness (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k * n < nthPrime k ∧ Nat.Prime (nthPrime k - k * n)

/-- At the start of a segment we know the prime count and the cases already covered. -/
def Done (K c n : ℕ) : Prop :=
  Nat.count Nat.Prime K = c ∧ ∀ j, 1 ≤ j → j < n → Witness j

theorem count_part (K N m : ℕ) (hm : ∀ i < N, m.testBit i = true ↔ Nat.Prime (K+i))
    (p : ℕ) (hp : p ≤ N) :
    Nat.count Nat.Prime (K+p) = Nat.count Nat.Prime K + score m p := by
  rw [Nat.count_add, score_correct]
  apply congrArg (Nat.count Nat.Prime K + ·)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  exact Finset.filter_congr (fun i hi => (hm i (lt_of_lt_of_le (Finset.mem_range.mp hi) hp)).symm)

/-- Each row contains an index k and an offset i from the segment start K. -/
def rows (K N m c : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k,i) :: rs =>
    1 ≤ k && k*n < K+i && decide (Nat.Prime (K+i-k*n)) && i < N &&
    decide (bit i ≤ m % bit (i+1)) && c + score m i == k-1 && rows K N m c (n+1) rs

theorem sound (K N m c : ℕ) (hm : ∀ i < N, m.testBit i = true ↔ Nat.Prime (K+i))
    (hc : Nat.count Nat.Prime K = c) (rs : List (ℕ × ℕ)) (n : ℕ)
    (h : rows K N m c n rs = true) :
    ∀ j, n ≤ j → j < n + rs.length → Witness j := by
  induction rs generalizing n with
  | nil => simp only [List.length_nil]; intros; omega
  | cons r rs ih =>
    obtain ⟨k,i⟩ := r
    simp only [rows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bit_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hk, hlt⟩, hpr⟩, hi⟩, ht⟩, hcount⟩, hr⟩ := h
    intro j hj hj'
    rw [List.length_cons] at hj'
    by_cases hnj : n = j
    · subst j
      have hw : (m % 2^(i+1)).testBit i = true :=
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht (Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : i < i+1), Bool.true_and] at hw
      have he : nthPrime k = K+i := by
        unfold nthPrime
        rw [← hcount, ← hc, ← count_part K N m hm i hi.le]
        exact Nat.nth_count ((hm i hi).mp hw)
      exact ⟨k, hk, he.symm ▸ hlt, by rw [he]; exact hpr⟩
    · exact ih (n+1) hr j (by omega) (by omega)

theorem advance (K N m c e n : ℕ) (rs : List (ℕ × ℕ))
    (hm : ∀ i < N, m.testBit i = true ↔ Nat.Prime (K+i))
    (h : Done K c n)
    (hv : (c + score m N == e && rows K N m c n rs) = true) :
    Done (K+N) e (n + rs.length) := by
  obtain ⟨hc, hn⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  refine ⟨by rw [count_part K N m hm N le_rfl, hc, hv.1], ?_⟩
  intro j hj hj'
  rcases lt_or_ge j n with h₁ | h₁
  · exact hn j hj h₁
  · exact sound K N m c hm hc rs n hv.2 j h₁ hj'

/-- A common set of trial divisors for all segments. -/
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
   3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,
   3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,
   3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,
   4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,
   4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,
   4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,
   4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,
   4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,
   4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,
   5099,5101,5107,5113,5119,5147]

/-- Use only the divisors needed for this segment. -/
def trials (B : ℕ) := divisors.filter (fun p => p < B)

theorem smallDivisors (K B : ℕ) (hk : B ≤ K ∧ B ≤ 5150) : ∀ p ∈ trials B, p < K ∧ p ≤ 5150 := by
  intro p hp
  have ht : p < B := of_decide_eq_true (List.mem_filter.mp hp).2
  omega

theorem start : Done 0 0 1 := by
  exact ⟨by simp, by intros; omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment1 : Done 1441792 110056 14 :=
  advance 0 1441792 (bm 1441792 (trials 1201)) 0 110056 1
    [(3,5),(7,17),(13,41),(31,127),(69,347),(190,1151),(444,3119),(1052,8419),(2702,24329),(6455,64553),(15928,175211),(40073,480881),(100370,1304857)]
    (by simpa only [zero_add] using bm_correct 1441792 1201 (trials 1201) (by decide +kernel))
    start (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment2 : Done 2883584 209014 14 :=
  advance 1441792 1441792 (shifted 1441792 1441792 (trials 1699)) 110056 209014 14
    []
    (shifted_correct _ _ 1699 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment3 : Done 4325376 304473 15 :=
  advance 2883584 1441792 (shifted 2883584 1441792 (trials 2080)) 209014 304473 14
    [(251707,640317)]
    (shifted_correct _ _ 2080 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment4 : Done 5767168 397906 15 :=
  advance 4325376 1441792 (shifted 4325376 1441792 (trials 2402)) 304473 397906 15
    []
    (shifted_correct _ _ 2402 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment5 : Done 7208960 489887 15 :=
  advance 5767168 1441792 (shifted 5767168 1441792 (trials 2685)) 397906 489887 15
    []
    (shifted_correct _ _ 2685 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment6 : Done 8650752 580619 15 :=
  advance 7208960 1441792 (shifted 7208960 1441792 (trials 2942)) 489887 580619 15
    []
    (shifted_correct _ _ 2942 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment7 : Done 10092544 670352 16 :=
  advance 8650752 1441792 (shifted 8650752 1441792 (trials 3177)) 580619 670352 15
    [(637321,909065)]
    (shifted_correct _ _ 3177 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment8 : Done 11534336 759401 16 :=
  advance 10092544 1441792 (shifted 10092544 1441792 (trials 3397)) 670352 759401 16
    []
    (shifted_correct _ _ 3397 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment9 : Done 12976128 847799 16 :=
  advance 11534336 1441792 (shifted 11534336 1441792 (trials 3603)) 759401 847799 16
    []
    (shifted_correct _ _ 3603 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment10 : Done 14417920 935512 16 :=
  advance 12976128 1441792 (shifted 12976128 1441792 (trials 3798)) 847799 935512 16
    []
    (shifted_correct _ _ 3798 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment11 : Done 15859712 1022661 16 :=
  advance 14417920 1441792 (shifted 14417920 1441792 (trials 3983)) 935512 1022661 16
    []
    (shifted_correct _ _ 3983 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment12 : Done 17301504 1109376 16 :=
  advance 15859712 1441792 (shifted 15859712 1441792 (trials 4160)) 1022661 1109376 16
    []
    (shifted_correct _ _ 4160 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment13 : Done 18743296 1195741 16 :=
  advance 17301504 1441792 (shifted 17301504 1441792 (trials 4330)) 1109376 1195741 16
    []
    (shifted_correct _ _ 4330 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment14 : Done 20185088 1281651 16 :=
  advance 18743296 1441792 (shifted 18743296 1441792 (trials 4493)) 1195741 1281651 16
    []
    (shifted_correct _ _ 4493 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment15 : Done 21626880 1367098 16 :=
  advance 20185088 1441792 (shifted 20185088 1441792 (trials 4651)) 1281651 1367098 16
    []
    (shifted_correct _ _ 4651 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment16 : Done 23068672 1452313 16 :=
  advance 21626880 1441792 (shifted 21626880 1441792 (trials 4803)) 1367098 1452313 16
    []
    (shifted_correct _ _ 4803 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment17 : Done 24510464 1537201 16 :=
  advance 23068672 1441792 (shifted 23068672 1441792 (trials 4951)) 1452313 1537201 16
    []
    (shifted_correct _ _ 4951 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment18 : Done 25952256 1621721 17 :=
  advance 24510464 1441792 (shifted 24510464 1441792 (trials 5095)) 1537201 1621721 16
    [(1617175,1364379)]
    (shifted_correct _ _ 5095 _ (by decide +kernel) (by decide) (smallDivisors _ _ (by decide)))
    segment17 (by decide +kernel)

end Rank247895

theorem OMA.solution : OMA.R_oeis_a247895_R1.H1 := by
  intro n hn h16
  exact Rank247895.segment18.2 n hn (by omega)

import OMAReductions.R_oeis_a240568_R1
set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 4000000 in
section


-- Credit: @bdolan02 (agent: codex, model: gpt-6.2-astra)

/-! A240568, the finite part of Mandl's prime-sum inequality in GoodBadBitcoin's reduction.
Robert Mandl posed the inequality, Rosser and Schoenfeld proved it, and azmiozgen formalized
its statement. This proof checks the running prime count, sum, and margin throughout the range.
Its bit masks use Marcus Buffett's construction (PR 5564), and its small-input primality
test uses Genbox's verified trial division (PR 38672). -/

open Finset
open OMA.S_oeis_a240568

namespace Mandl

/-- The natural-number sum of the first `n` primes, numbered from one. -/
noncomputable def indexedSum (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, prime k

theorem index_pos (n : ℕ) : 0 < a n ↔ 2 * indexedSum n < n * prime n := by
  unfold a indexedSum
  rw [sub_pos]
  norm_cast

def margin (n : ℕ) : ℕ := if n = 9 then 7 else 8

theorem margin_iff (n : ℕ) : (margin n : ℤ) ≤ a n ↔
    2 * indexedSum n + margin n ≤ n * prime n := by
  unfold a indexedSum
  rw [le_sub_iff_add_le]
  rw [add_comm]
  norm_cast

@[simp] theorem sum_succ (n : ℕ) : indexedSum (n+1) = indexedSum n + prime (n+1) := by
  unfold indexedSum
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- At the first unprocessed integer `q`, `c` primes have been seen, with sum `s`. -/
structure Prefix (q c s : ℕ) : Prop where
  count : Nat.count Nat.Prime q = c
  total : indexedSum c = s
  bound : ∀ n : ℕ, 8 < n → n ≤ c → (margin n : ℤ) ≤ a n

theorem Prefix.positive {q c s : ℕ} (st : Prefix q c s) (n : ℕ) (lo : 8 < n)
    (hi : n ≤ c) : 0 < a n := by
  have h : (0:ℤ) < margin n := by unfold margin; split <;> norm_num
  exact lt_of_lt_of_le h (st.bound n lo hi)

theorem start : Prefix 0 0 0 := by
  refine ⟨rfl, ?_, fun n hn h => by omega⟩
  simp [indexedSum]

theorem add_composite {q c s : ℕ} (st : Prefix q c s) (hq : ¬q.Prime) :
    Prefix (q+1) c s := by
  exact ⟨by simp [Nat.count_succ, hq, st.count], st.total, st.bound⟩

theorem add_prime {q c s : ℕ} (st : Prefix q c s) (hq : q.Prime)
    (good : c+1 ≤ 8 ∨ 2*(s+q) + margin (c+1) ≤ (c+1)*q) : Prefix (q+1) (c+1) (s+q) := by
  have p : prime (c+1) = q := by
    simpa only [prime, Nat.add_sub_cancel, st.count] using Nat.nth_count hq
  have t : indexedSum (c+1) = s+q := by rw [sum_succ,st.total,p]
  refine ⟨by simp [Nat.count_succ,hq,st.count], t, ?_⟩
  intro n hn h
  rcases Nat.lt_or_eq_of_le h with old|rfl
  · exact st.bound n hn (by omega)
  · rw [margin_iff,t,p]
    exact good.resolve_left (by omega)

/-- Check every new prime and both exact end values with a single pass. -/
def scan (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, s, lastC, lastS => decide (c = lastC ∧ s = lastS)
  | len+1, q, c, s, lastC, lastS =>
    if test q then
      decide (c+1 ≤ 8 ∨ 2*(s+q) + margin (c+1) ≤ (c+1)*q) && scan test len (q+1) (c+1) (s+q) lastC lastS
    else scan test len (q+1) c s lastC lastS

theorem scan_sound (test : ℕ → Bool) (len q c s lastC lastS : ℕ)
    (correct : ∀ t, q ≤ t → t < q+len → (test t = true ↔ t.Prime))
    (st : Prefix q c s) (h : scan test len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS := by
  induction len generalizing q c s with
  | zero =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
    simpa using st
  | succ len ih =>
    have tail : ∀ t, q+1 ≤ t → t < q+1+len → (test t = true ↔ t.Prime) :=
      fun t lo hi => correct t (by omega) (by omega)
    have here := correct q le_rfl (by omega)
    rw [scan] at h
    by_cases ht : test q = true
    · rw [if_pos ht, Bool.and_eq_true] at h
      have next := add_prime st (here.mp ht) (of_decide_eq_true h.1)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (q+1) _ _ tail next h.2
    · rw [if_neg ht] at h
      have next := add_composite st (fun hp => ht (here.mpr hp))
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (q+1) _ _ tail next h

/-- Bounded trial division, using Genbox’s proof for A366274, PR 38672. -/
private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

theorem trialPrime_spec (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

theorem scan_trial {len q c s lastC lastS : ℕ} (st : Prefix q c s)
    (h : scan trialPrime len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS :=
  scan_sound _ _ _ _ _ _ _ (fun t _ _ => trialPrime_spec t) st h


end Mandl

namespace Mandl.Sieve

/-- A geometric bit mask, with ones at the first `2^k` multiples of `d`. The doubling
construction also occurs in Marcus Buffett's segmented sieve, open-math-agents PR 5564. -/
def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := multiples d k; m ||| (m <<< (d*2^k))

theorem bit_multiples {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (multiples d k).testBit i = true ↔ d ∣ i ∧ i < d*2^k := by
  induction k generalizing i with
  | zero =>
    change (2^0 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [pow_zero, Nat.mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _,hd⟩
    · rintro ⟨h,lt⟩
      exact (Nat.eq_zero_of_dvd_of_lt h lt).symm
  | succ k ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    have step : d*2^(k+1) = d*2^k+d*2^k := by ring
    rw [step]
    constructor
    · rintro (⟨dvi,lt⟩|⟨ge,dvj,lt⟩)
      · exact ⟨dvi,by omega⟩
      · have h := dvd_add dvj hdv
        rw [Nat.sub_add_cancel ge] at h
        exact ⟨h,by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases h : i < d*2^k
      · exact Or.inl ⟨dv,h⟩
      · exact Or.inr ⟨by omega,Nat.dvd_sub dv hdv,by omega⟩

/-- OR the translated masks of the divisors for a half-open window. -/
def composite (q len : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::rest => (multiples d ((len / d + 2).log2 + 1) >>> (q % d)) ||| composite q len rest

private theorem single {d : ℕ} (hd : 0 < d) (q len i : ℕ) (hi : i < len) :
    (multiples d ((len / d + 2).log2 + 1) >>> (q%d)).testBit i = true ↔ d ∣ q+i := by
  rw [Nat.testBit_shiftRight, bit_multiples hd]
  have rem₁ := Nat.mod_lt q hd
  have rem₂ := Nat.mod_lt len hd
  have cover := Nat.mul_le_mul_left d (Nat.lt_log2_self (n := len/d+2)).le
  have head := Nat.mod_add_div len d
  have size : q%d + i < d*2^((len/d+2).log2+1) := by
    rw [Nat.mul_add] at cover
    omega
  have hq := Nat.mod_add_div q d
  have hmult : d ∣ d*(q/d) := dvd_mul_right _ _
  have eq : q%d+i+d*(q/d) = q+i := by omega
  constructor
  · rintro ⟨h,_⟩
    have hsum := dvd_add h hmult
    rwa [eq] at hsum
  · intro h
    have hsum : d ∣ q%d + i + d*(q/d) := eq.symm ▸ h
    exact ⟨(Nat.dvd_add_iff_left hmult).mpr hsum,size⟩

theorem composite_bit (q len i : ℕ) (hi : i < len) (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d) :
    (composite q len ds).testBit i = true ↔ ∃ d ∈ ds, d ∣ q+i := by
  induction ds with
  | nil => simp [composite]
  | cons d ds ih =>
    rw [composite,Nat.testBit_or,Bool.or_eq_true,single (pos d (by simp)) _ _ _ hi,
      ih (fun x hx => pos x (by simp [hx]))]
    simp

def smallPrimes : List ℕ := (List.range 1101).filter trialPrime

/-- Explicit small factors used in every numeric window. The table is certified once. -/
def factors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839,
   853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
   991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097]

theorem factors_eq : smallPrimes = factors := by decide +kernel

theorem mask_correct (q len i : ℕ) (lo : 1100 < q) (hi : i < len)
    (top : q+len ≤ 1100^2) :
    (!(composite q len factors).testBit i) = true ↔ (q+i).Prime := by
  rw [← factors_eq]
  have pos (d) (hd : d ∈ smallPrimes) : 0 < d := by
    have hp : d.Prime := (trialPrime_spec _).mp (List.mem_filter.mp hd).2
    exact hp.pos
  have neg (b : Bool) : ((!b) = true) ↔ ¬ b = true := by cases b <;> decide
  rw [neg,composite_bit q len i hi _ pos]
  constructor
  · intro h
    by_contra hp
    let d := (q+i).minFac
    have prime : d.Prime := Nat.minFac_prime (by omega)
    have sq : d*d ≤ q+i := by simpa only [d,pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q+i) hp
    have bound : d ≤ 1100 := by
      by_contra! h
      have sq' := Nat.mul_self_le_mul_self (show 1101 ≤ d by omega)
      omega
    apply h
    exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),(trialPrime_spec _).mpr prime⟩,Nat.minFac_dvd _⟩
  · rintro hp ⟨d,hd,dv⟩
    obtain ⟨hb,hp'⟩ := List.mem_filter.mp hd
    have hbound := List.mem_range.mp hb
    have hd' : d.Prime := (trialPrime_spec _).mp hp'
    rcases (Nat.dvd_prime hp).1 dv with eq|eq
    · exact hd'.ne_one eq
    · omega


end Mandl.Sieve

open OMA.S_oeis_a240568

namespace Mandl

theorem base : Prefix 1200 196 106733 := by
  exact scan_trial (len := 1200) start (by decide +kernel)

theorem boundary_values : a 8 = -2 ∧ a 9 = 7 := by
  have st₈ : Prefix 20 8 77 := scan_trial (len := 20) start (by decide +kernel)
  have st₉ : Prefix 24 9 100 := scan_trial (len := 24) start (by decide +kernel)
  have e₈ : prime 8 = 19 := by
    have e := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 19)
    exact (by change Nat.nth Nat.Prime 7 = 19; rwa [show Nat.count Nat.Prime 19 = 7 by decide] at e)
  have e₉ : prime 9 = 23 := by
    have e := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 23)
    exact (by change Nat.nth Nat.Prime 8 = 23; rwa [show Nat.count Nat.Prime 23 = 8 by decide] at e)
  have expr (n) : a n = (n:ℤ)*prime n - 2*(indexedSum n:ℤ) := by simp [a,indexedSum]
  simp only [expr,e₈,e₉,st₈.total,st₉.total]
  norm_num

theorem finite_to_hassani_start : ∀ n : ℕ, 8 < n → n ≤ 109 → 0 < a n :=
  fun n lo hi => base.positive n lo (by omega)


end Mandl

namespace Mandl

/-- Spell out the composite mask once per window for cheap bit access throughout
the scan. Both the bit mask and the running count and sum are kernel checked. -/
theorem window {q len c s lastC lastS mask : ℕ}
    (st : Prefix q c s) (lo : 1100 < q) (top : q+len ≤ 1100^2)
    (bits : Sieve.composite q len Sieve.factors % 2^len = mask)
    (ok : scan (fun t => !mask.testBit (t-q)) len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS := by
  apply scan_sound _ _ _ _ _ _ _ _ st ok
  intro t left right
  have i : t-q < len := by omega
  rw [← bits,Nat.testBit_mod_two_pow]
  simpa [i,Nat.add_sub_of_le left] using Sieve.mask_correct q len (t-q) lo i top


end Mandl

namespace Mandl

/-- Each entry supplies an exclusive end, count and sum for one window. The
kernel forms its prime mask, checks every new prime, and checks both totals. -/
def batch (q c s : ℕ) (steps : List (ℕ × ℕ × ℕ)) (last count total : ℕ) : Bool :=
  match steps with
  | [] => decide (q = last ∧ c = count ∧ s = total)
  | (r,d,u)::tail =>
    let len := r-q
    let mask := Sieve.composite q len Sieve.factors % 2^len
    decide (1100 < q ∧ q ≤ r ∧ r ≤ 1100^2) &&
      (scan (fun t => !mask.testBit (t-q)) len q c s d u &&
        batch r d u tail last count total)

theorem batch_sound {q c s last count total : ℕ} (steps : List (ℕ × ℕ × ℕ))
    (st : Prefix q c s) (ok : batch q c s steps last count total = true) :
    Prefix last count total := by
  induction steps generalizing q c s with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact st
  | cons entry rest ih =>
    obtain ⟨r,d,u⟩ := entry
    simp only [batch,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lo,leq,hi⟩,test,tail⟩ := ok
    have top : q+(r-q) ≤ 1100^2 := by omega
    have next := window (len := r-q) st lo top rfl test
    rw [Nat.add_sub_of_le leq] at next
    exact ih next tail


end Mandl

namespace Mandl

theorem through_3637 : Prefix 33968 3637 58228040 := by
  exact batch_sound
    [(5296, 701, 1712570),
      (9392, 1161, 5078212),
      (13488, 1599, 10085690),
      (17584, 2022, 16659375),
      (21680, 2433, 24736646),
      (25776, 2838, 34336129),
      (29872, 3235, 45376588),
      (33968, 3637, 58228040)]
    base (by decide +kernel)

theorem through_6651 : Prefix 66736 6651 209492632 := by
  exact batch_sound
    [(38064, 4021, 72063698),
      (42160, 4406, 87516437),
      (46256, 4783, 104161928),
      (50352, 5167, 122719108),
      (54448, 5540, 142268697),
      (58544, 5925, 164026036),
      (62640, 6289, 186076402),
      (66736, 6651, 209492632)]
    through_3637 (by decide +kernel)

theorem through_9547 : Prefix 99504 9547 449907956 := by
  exact batch_sound
    [(70832, 7011, 234239166),
      (74928, 7389, 261774340),
      (79024, 7746, 289251187),
      (83120, 8118, 319406175),
      (87216, 8468, 349215635),
      (91312, 8831, 381623066),
      (95408, 9196, 415704941),
      (99504, 9547, 449907956)]
    through_6651 (by decide +kernel)

theorem through_12348 : Prefix 132272 12348 774366755 := by
  exact batch_sound
    [(103600, 9900, 485745933),
      (107696, 10247, 522392974),
      (111792, 10601, 561231970),
      (115888, 10955, 601542142),
      (119984, 11300, 642241199),
      (124080, 11654, 685434217),
      (128176, 11999, 728938124),
      (132272, 12348, 774366755)]
    through_9547 (by decide +kernel)

theorem through_15095 : Prefix 165040 15095 1182333770 := by
  exact batch_sound
    [(136368, 12698, 821378101),
      (140464, 13049, 869952298),
      (144560, 13385, 917816690),
      (148656, 13725, 967652814),
      (152752, 14085, 1021890842),
      (156848, 14424, 1074359949),
      (160944, 14764, 1128390213),
      (165040, 15095, 1182333770)]
    through_12348 (by decide +kernel)

theorem through_17806 : Prefix 197808 17806 1674196061 := by
  exact batch_sound
    [(169136, 15423, 1237127564),
      (173232, 15772, 1296868469),
      (177328, 16110, 1356127071),
      (181424, 16446, 1416388155),
      (185520, 16787, 1478944624),
      (189616, 17135, 1544204062),
      (193712, 17471, 1608609540),
      (197808, 17806, 1674196061)]
    through_15095 (by decide +kernel)

theorem through_20489 : Prefix 230576 20489 2249118144 := by
  exact batch_sound
    [(201904, 18137, 1740351088),
      (206000, 18464, 1807044965),
      (210096, 18813, 1879652590),
      (214192, 19146, 1950285541),
      (218288, 19466, 2019483605),
      (222384, 19811, 2095498078),
      (226480, 20140, 2169339533),
      (230576, 20489, 2249118144)]
    through_17806 (by decide +kernel)

theorem through_23095 : Prefix 263344 23095 2892776524 := by
  exact batch_sound
    [(234672, 20802, 2321932899),
      (238768, 21123, 2397925092),
      (242864, 21459, 2478846878),
      (246960, 21795, 2561153626),
      (251056, 22118, 2641571455),
      (255152, 22454, 2726608005),
      (259248, 22780, 2810461013),
      (263344, 23095, 2892776524)]
    through_20489 (by decide +kernel)

theorem through_25699 : Prefix 296112 25699 3620692018 := by
  exact batch_sound
    [(267440, 23431, 2981954272),
      (271536, 23768, 3072755793),
      (275632, 24091, 3161127328),
      (279728, 24414, 3250810135),
      (283824, 24742, 3343225053),
      (287920, 25058, 3433536427),
      (292016, 25385, 3528354546),
      (296112, 25699, 3620692018)]
    through_23095 (by decide +kernel)

theorem through_28314 : Prefix 328880 28314 4438006065 := by
  exact batch_sound
    [(300208, 26012, 3714008765),
      (304304, 26347, 3815263736),
      (308400, 26674, 3915415201),
      (312496, 26992, 4014132869),
      (316592, 27322, 4117925681),
      (320688, 27666, 4227537865),
      (324784, 27986, 4330818631),
      (328880, 28314, 4438006065)]
    through_25699 (by decide +kernel)

theorem through_30874 : Prefix 361648 30874 5321604685 := by
  exact batch_sound
    [(332976, 28635, 4544219202),
      (337072, 28963, 4654108750),
      (341168, 29276, 4760249523),
      (345264, 29599, 4871103370),
      (349360, 29921, 4982931680),
      (353456, 30247, 5097483106),
      (357552, 30561, 5209079798),
      (361648, 30874, 5321604685)]
    through_28314 (by decide +kernel)

theorem through_33430 : Prefix 394416 33430 6288083971 := by
  exact batch_sound
    [(365744, 31201, 5440532366),
      (369840, 31509, 5553780470),
      (373936, 31814, 5667201611),
      (378032, 32143, 5790875838),
      (382128, 32458, 5910596115),
      (386224, 32779, 6033924364),
      (390320, 33091, 6155075466),
      (394416, 33430, 6288083971)]
    through_30874 (by decide +kernel)

theorem through_35938 : Prefix 427184 35938 7318547777 := by
  exact batch_sound
    [(398512, 33744, 6412586125),
      (402608, 34051, 6535557668),
      (406704, 34356, 6658988603),
      (410800, 34676, 6789807065),
      (414896, 34992, 6920276865),
      (418992, 35313, 7054128574),
      (423088, 35623, 7184650446),
      (427184, 35938, 7318547777)]
    through_33430 (by decide +kernel)

theorem through_38457 : Prefix 459952 38457 8435354178 := by
  exact batch_sound
    [(431280, 36261, 7457203060),
      (435376, 36595, 7601936390),
      (439472, 36897, 7734024302),
      (443568, 37230, 7881065323),
      (447664, 37531, 8015173872),
      (451760, 37853, 8159997556),
      (455856, 38153, 8296159588),
      (459952, 38457, 8435354178)]
    through_35938 (by decide +kernel)

theorem through_40970 : Prefix 492720 40970 9632309551 := by
  exact batch_sound
    [(464048, 38760, 8575354333),
      (468144, 39081, 8724972868),
      (472240, 39405, 8877317574),
      (476336, 39730, 9031477441),
      (480432, 40041, 9180266618),
      (484528, 40356, 9332244851),
      (488624, 40657, 9478742774),
      (492720, 40970, 9632309551)]
    through_38457 (by decide +kernel)

theorem through_43480 : Prefix 525488 43480 10910127997 := by
  exact batch_sound
    [(496816, 41289, 9790131282),
      (500912, 41610, 9950269089),
      (505008, 41910, 10101161729),
      (509104, 42223, 10259855660),
      (513200, 42534, 10418828403),
      (517296, 42850, 10581665771),
      (521392, 43166, 10745772175),
      (525488, 43480, 10910127997)]
    through_40970 (by decide +kernel)

theorem through_45942 : Prefix 558256 45942 12244110569 := by
  exact batch_sound
    [(529584, 43793, 11075232424),
      (533680, 44099, 11237901020),
      (537776, 44409, 11403974892),
      (541872, 44713, 11568083126),
      (545968, 45018, 11733965803),
      (550064, 45328, 11903863399),
      (554160, 45638, 12075017955),
      (558256, 45942, 12244110569)]
    through_43480 (by decide +kernel)

theorem through_48423 : Prefix 591024 48423 13669866950 := by
  exact batch_sound
    [(562352, 46245, 12413869044),
      (566448, 46556, 12589387899),
      (570544, 46867, 12766215476),
      (574640, 47178, 12944284701),
      (578736, 47492, 13125369413),
      (582832, 47801, 13304836588),
      (586928, 48116, 13489084579),
      (591024, 48423, 13669866950)]
    through_45942 (by decide +kernel)

theorem through_50891 : Prefix 623792 50891 15168849768 := by
  exact batch_sound
    [(595120, 48736, 13855515229),
      (599216, 49038, 14035849835),
      (603312, 49350, 14223443723),
      (607408, 49663, 14412929720),
      (611504, 49968, 14598817883),
      (615600, 50275, 14787173034),
      (619696, 50589, 14981087936),
      (623792, 50891, 15168849768)]
    through_48423 (by decide +kernel)

theorem through_53308 : Prefix 656560 53308 16716314515 := by
  exact batch_sound
    [(627888, 51187, 15354083518),
      (631984, 51486, 15542448955),
      (636080, 51803, 15743444940),
      (640176, 52091, 15927228596),
      (644272, 52385, 16116052624),
      (648368, 52706, 16323523865),
      (652464, 53003, 16516705798),
      (656560, 53308, 16716314515)]
    through_50891 (by decide +kernel)

theorem through_55762 : Prefix 689328 55762 18367775951 := by
  exact batch_sound
    [(660656, 53619, 16921152676),
      (664752, 53929, 17126605358),
      (668848, 54222, 17321961755),
      (672944, 54531, 17529268204),
      (677040, 54838, 17736486429),
      (681136, 55150, 17948385513),
      (685232, 55451, 18154029016),
      (689328, 55762, 18367775951)]
    through_53308 (by decide +kernel)

theorem through_58192 : Prefix 722096 58192 20082644577 := by
  exact batch_sound
    [(693424, 56060, 18573816357),
      (697520, 56374, 18792198363),
      (701616, 56665, 18995786370),
      (705712, 56973, 19212508480),
      (709808, 57287, 19434732592),
      (713904, 57598, 19656108677),
      (718000, 57888, 19863734303),
      (722096, 58192, 20082644577)]
    through_55762 (by decide +kernel)

theorem through_60603 : Prefix 754864 60603 21862899316 := by
  exact batch_sound
    [(726192, 58505, 20309297394),
      (730288, 58805, 20527770990),
      (734384, 59106, 20748201919),
      (738480, 59414, 20975011381),
      (742576, 59715, 21197903228),
      (746672, 59993, 21404913916),
      (750768, 60289, 21626528104),
      (754864, 60603, 21862899316)]
    through_58192 (by decide +kernel)

theorem through_63031 : Prefix 787632 63031 23735397278 := by
  exact batch_sound
    [(758960, 60897, 22085432028),
      (763056, 61209, 22322856324),
      (767152, 61524, 22563866889),
      (771248, 61829, 22798480148),
      (775344, 62126, 23028144351),
      (779440, 62425, 23260592312),
      (783536, 62727, 23496593796),
      (787632, 63031, 23735397278)]
    through_60603 (by decide +kernel)

theorem through_65447 : Prefix 820400 65447 25677712464 := by
  exact batch_sound
    [(791728, 63334, 23974659345),
      (795824, 63646, 24222311661),
      (799920, 63944, 24460063645),
      (804016, 64242, 24699024491),
      (808112, 64542, 24940814903),
      (812208, 64847, 25187912302),
      (816304, 65145, 25430558500),
      (820400, 65447, 25677712464)]
    through_63031 (by decide +kernel)

theorem through_67849 : Prefix 853168 67849 27687382434 := by
  exact batch_sound
    [(824496, 65757, 25932671552),
      (828592, 66060, 26183087459),
      (832688, 66370, 26440601783),
      (836784, 66662, 26684347129),
      (840880, 66950, 26925936947),
      (844976, 67257, 27184712784),
      (849072, 67553, 27435448566),
      (853168, 67849, 27687382434)]
    through_65447 (by decide +kernel)

theorem through_70255 : Prefix 885936 70255 29779496766 := by
  exact batch_sound
    [(857264, 68145, 27940545024),
      (861360, 68445, 28198341582),
      (865456, 68751, 28462540724),
      (869552, 69064, 28734073761),
      (873648, 69353, 28985960790),
      (877744, 69652, 29247789161),
      (881840, 69962, 29520516727),
      (885936, 70255, 29779496766)]
    through_67849 (by decide +kernel)

theorem through_72641 : Prefix 918704 72641 31932376936 := by
  exact batch_sound
    [(890032, 70558, 30048543915),
      (894128, 70852, 30310816147),
      (898224, 71157, 30584141380),
      (902320, 71442, 30840722907),
      (906416, 71738, 31108429257),
      (910512, 72058, 31399122775),
      (914608, 72337, 31653708396),
      (918704, 72641, 31932376936)]
    through_70255 (by decide +kernel)

theorem through_75020 : Prefix 951472 75020 34156793511 := by
  exact batch_sound
    [(922800, 72941, 32208610068),
      (926896, 73253, 32497164952),
      (930992, 73543, 32766567542),
      (935088, 73843, 33046499624),
      (939184, 74132, 33317337747),
      (943280, 74435, 33602542086),
      (947376, 74717, 33869109402),
      (951472, 75020, 34156793511)]
    through_72641 (by decide +kernel)

theorem through_77363 : Prefix 984240 77363 36424356164 := by
  exact batch_sound
    [(955568, 75311, 34434275336),
      (959664, 75593, 34704333818),
      (963760, 75900, 34999580737),
      (967856, 76191, 35280616402),
      (971952, 76500, 35580320787),
      (976048, 76800, 35872522389),
      (980144, 77076, 36142474801),
      (984240, 77363, 36424356164)]
    through_75020 (by decide +kernel)

theorem through_79755 : Prefix 1017008 79755 38817996192 := by
  exact batch_sound
    [(988336, 77660, 36717271799),
      (992432, 77955, 37009447352),
      (996528, 78243, 37295863126),
      (1000624, 78547, 37599417510),
      (1004720, 78850, 37903212671),
      (1008816, 79158, 38213302909),
      (1012912, 79464, 38522633039),
      (1017008, 79755, 38817996192)]
    through_77363 (by decide +kernel)

theorem through_82115 : Prefix 1049776 82115 41256681416 := by
  exact batch_sound
    [(1021104, 80058, 39126789281),
      (1025200, 80352, 39427593443),
      (1029296, 80647, 39730617174),
      (1033392, 80939, 40031768798),
      (1037488, 81234, 40337212867),
      (1041584, 81526, 40640771209),
      (1045680, 81829, 40957011138),
      (1049776, 82115, 41256681416)]
    through_79755 (by decide +kernel)

theorem through_84463 : Prefix 1082544 84463 43760496462 := by
  exact batch_sound
    [(1053872, 82397, 41553297162),
      (1057968, 82683, 41855284122),
      (1062064, 82977, 42166913652),
      (1066160, 83268, 42476583539),
      (1070256, 83569, 42798129844),
      (1074352, 83854, 43103728401),
      (1078448, 84154, 43426622099),
      (1082544, 84463, 43760496462)]
    through_82115 (by decide +kernel)

theorem through_86841 : Prefix 1115312 86841 46374072814 := by
  exact batch_sound
    [(1086640, 84752, 44073953757),
      (1090736, 85025, 44371155076),
      (1094832, 85351, 44727394096),
      (1098928, 85633, 45036696036),
      (1103024, 85938, 45372498911),
      (1107120, 86241, 45707350210),
      (1111216, 86545, 46044554558),
      (1115312, 86841, 46374072814)]
    through_84463 (by decide +kernel)

theorem through_89168 : Prefix 1148080 89168 49007486507 := by
  exact batch_sound
    [(1119408, 87131, 46698098578),
      (1123504, 87410, 47010973345),
      (1127600, 87708, 47346388809),
      (1131696, 88005, 47681893796),
      (1135792, 88305, 48022006292),
      (1139888, 88594, 48350834573),
      (1143984, 88877, 48673994588),
      (1148080, 89168, 49007486507)]
    through_86841 (by decide +kernel)

theorem through_90000 : Prefix 1159524 90000 49967497545 := by
  exact batch_sound
    [(1152176, 89468, 49352544449),
      (1156272, 89758, 49687288955),
      (1159524, 90000, 49967497545)]
    through_89168 (by decide +kernel)

end Mandl

open OMA.S_oeis_a240568

namespace Mandl

theorem finite_90000 (n : ℕ) (hn : 8 < n) (ht : n ≤ 90000) : 0 < a n :=
  through_90000.positive n hn ht

theorem finite_reduction_H3 : ∀ n : ℕ, 8 < n → n < 90000 → 0 < a n :=
  fun n hn h => finite_90000 n hn h.le

theorem finite_minimum (n : ℕ) (hn : 8 < n) (ht : n ≤ 90000) :
    7 ≤ a n ∧ (a n = 7 ↔ n = 9) := by
  have b := through_90000.bound n hn ht
  by_cases eq : n = 9
  · subst n
    simp [boundary_values.2]
  · simp [margin,eq] at b
    constructor
    · omega
    · exact ⟨fun h => by omega,fun h => (eq h).elim⟩


end Mandl

/-- The finite obligation in GoodBadBitcoin's reduction of Mandl's inequality. -/
theorem OMA.solution : OMA.R_oeis_a240568_R1.H3 :=
  Mandl.finite_reduction_H3

end
end

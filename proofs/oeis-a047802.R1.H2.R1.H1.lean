import OMAReductions.R_oeis_a047802_R1_H2_R1

/-! The finite bridge below 3000. The unsigned packed kernel sieve is adapted
from the A350399 proof by @LordMike. Independent mask segments keep the peak
memory bounded. Lean checks the prime counts, all rational logarithmic bounds,
the coverage of the prime inputs, and every witness inequality. -/
-- Credit: @LordMike

namespace A047802Blocks

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr

open scoped BigOperators

/-- The eight-bit base case of a divide-and-conquer population count. -/
def bytePop (n : ℕ) : ℕ :=
  let a := n - ((n >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b + (b >>> 4)) &&& 0x0f

def asNat (b : Bool) : ℕ := if b then 1 else 0

private theorem bytePop_sound (m : ℕ) (hm : m < 256) :
    bytePop m = ∑ i ∈ Finset.range 8, asNat (m.testBit i) := by
  have check : ∀ x : Fin 256,
      bytePop x.val = ∑ i ∈ Finset.range 8, asNat (x.val.testBit i) := by decide +kernel
  exact check ⟨m,hm⟩

/-- Count the low `8 * 2^k` bits, normalizing each slice before visiting it. -/
def pop : ℕ → ℕ → ℕ
  | 0,m => bytePop (m%256)
  | k+1,m =>
    let t := 8 * 2^k
    withVal (m % 2^t) fun a => withVal (m >>> t) fun b => pop k a + pop k b

theorem pop_sound (k m : ℕ) :
    pop k m = ∑ i ∈ Finset.range (8*2^k), asNat (m.testBit i) := by
  induction k generalizing m with
  | zero =>
    have h : m%256<256 := Nat.mod_lt _ (by decide)
    simp only [pop, pow_zero,mul_one]
    rw [bytePop_sound _ h]
    apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    change asNat ((m%2^8).testBit i) = _
    rw [Nat.testBit_mod_two_pow]
    simp [hl]
  | succ k ih =>
    simp only [pop,withVal_eq,ih]
    rw [show 8*2^(k+1)=8*2^k+8*2^k by rw [pow_succ]; ring,Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hi]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_shiftRight]

/-- Complement the composite mask within the given interval, leaving high bits zero. -/
def primesSlice (m lo len : ℕ) : ℕ := (2^len-1) ^^^ ((m >>> lo) % 2^len)

theorem primesSlice_testBit {N B : ℕ} {L : List ℕ} (ok : sieveOK N B L = true)
    {lo len : ℕ} (hl : 2 ≤ lo) (he : lo+len ≤ N) (i : ℕ) :
    (primesSlice (cm N L) lo len).testBit i = decide (i < len ∧ (lo+i).Prime) := by
  by_cases hi : i < len
  · have hs := sieve_spec N B L ok (lo+i) (by omega) (by omega)
    cases e : (cm N L).testBit (lo+i) with
    | false => simp [primesSlice,hi,e,hs.mp e]
    | true =>
      have hn : ¬ (lo+i).Prime := by
        intro hp
        have q := hs.mpr hp
        simp [e] at q
      simp [primesSlice,hi,e,hn]
  · simp [primesSlice,hi]

/-- Count primes in `[lo, lo+len)` using a padded binary block depth. -/
def primeCount (m lo len depth : ℕ) : ℕ := pop depth (primesSlice m lo len)

theorem primeCount_sound {N B : ℕ} {L : List ℕ} (ok : sieveOK N B L = true)
    {lo len depth : ℕ} (hl : 2 ≤ lo) (he : lo+len ≤ N) (hcap : len ≤ 8*2^depth) :
    primeCount (cm N L) lo len depth = ((Finset.range len).filter (fun i => (lo+i).Prime)).card := by
  simp only [primeCount,pop_sound,primesSlice_testBit ok hl he]
  have sub : Finset.range len ⊆ Finset.range (8*2^depth) := Finset.range_mono hcap
  rw [← Finset.sum_subset sub (fun i _ h => by
    have h' : ¬ i<len := fun h' => h (Finset.mem_range.mpr h')
    simp [asNat,h'])]
  calc
    _ = ∑ i ∈ Finset.range len, if (lo+i).Prime then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [asNat,Finset.mem_range.mp hi]
    _ = _ := by simp

end A047802Blocks

namespace A047802Blocks
open scoped BigOperators

def firstMultiple (a p : ℕ) : ℕ := max (2*p) (((a+p-1)/p)*p)

private theorem firstMultiple_ge (a : ℕ) {p : ℕ} (hp : 0 < p) :
    a ≤ firstMultiple a p := by
  have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((a+p-1)/p))
  rw [Nat.succ_mul] at h
  exact (by omega : a ≤ ((a+p-1)/p)*p).trans (le_max_right _ _)

private theorem firstMultiple_dvd (a p : ℕ) : p ∣ firstMultiple a p := by
  unfold firstMultiple
  rcases le_total (2*p) (((a+p-1)/p)*p) with h|h
  · rw [max_eq_right h]; exact dvd_mul_left _ _
  · rw [max_eq_left h]; exact dvd_mul_left _ _

private theorem firstMultiple_le {a p x : ℕ} (hp : 0 < p) (hax : a ≤ x) (hpx : 2*p ≤ x)
    (hd : p ∣ x) : firstMultiple a p ≤ x := by
  apply max_le hpx
  obtain ⟨k, rfl⟩ := hd
  have hnext : a+p-1 < (k+1)*p := by rw [Nat.add_mul,one_mul]; rw [Nat.mul_comm p k] at hax; omega
  have hq := (Nat.div_lt_iff_lt_mul hp).mpr hnext
  rw [Nat.mul_comm p k]
  exact Nat.mul_le_mul_right p (by omega)

private theorem pj_covers (N : ℕ) {p : ℕ} (hp : 0 < p) : N ≤ p*2^pj N p := by
  have h : N/p < 2^(Nat.log2 (N/p)+1) := Nat.lt_log2_self
  have t := (Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at t
  exact t.le

/-- Construct only the bits in a local segment, rather than a masked prefix up to the segment. -/
def localPM (a len p : ℕ) : ℕ :=
  let off := firstMultiple a p - a
  if len≤off then 0 else ((dbl p (pj len p)) <<< off) % 2^len

private theorem localPM_bit (a len : ℕ) {p : ℕ} (hp : 0 < p) (i : ℕ) (hi : i<len) :
    (localPM a len p).testBit i = decide (2*p ≤ a+i ∧ p ∣ a+i) := by
  have hbase := firstMultiple_ge a hp
  have h2p : 2*p≤firstMultiple a p := le_max_left _ _
  have hdvd := firstMultiple_dvd a p
  let off := firstMultiple a p - a
  have he : a+off=firstMultiple a p := by dsimp [off]; omega
  change (if len≤off then 0 else ((dbl p (pj len p)) <<< off) % 2^len).testBit i = _
  by_cases hn : len≤off
  · rw [if_pos hn]
    simp only [Nat.zero_testBit, Bool.false_eq, decide_eq_false_iff_not]
    rintro ⟨hpos,hd⟩
    have hb := firstMultiple_le hp (by omega : a≤a+i) hpos hd
    omega
  · rw [if_neg hn, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have hlen := pj_covers len hp
    constructor
    · rintro ⟨hle,hd,hs⟩
      have addEq : i-off + firstMultiple a p = a+i := by omega
      exact ⟨by omega, addEq ▸ dvd_add hd hdvd⟩
    · rintro ⟨hpos,hd⟩
      have hb := firstMultiple_le hp (by omega : a≤a+i) hpos hd
      have subEq : (a+i)-firstMultiple a p = i-off := by omega
      exact ⟨by omega, subEq ▸ Nat.dvd_sub hd hdvd, by omega⟩

def localCM (a len : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => localPM a len p ||| localCM a len ps

theorem localCM_bit (a len : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 0<p) (i : ℕ) (hi : i<len) :
    (localCM a len ps).testBit i = true ↔ ∃ p ∈ ps, 2*p ≤ a+i ∧ p ∣ a+i := by
  induction ps with
  | nil => simp [localCM]
  | cons p ps ih =>
    rw [localCM, Nat.testBit_or, Bool.or_eq_true, localPM_bit a len (hps p (by simp)) i hi,
      ih (fun q hq => hps q (by simp [hq]))]
    simp

theorem cm_bit_short {N : ℕ} {ps : List ℕ} (hps : ∀ p ∈ ps, 0<p) {x : ℕ} (hx : x<N) :
    (cm N ps).testBit x = true ↔ ∃ p ∈ ps, 2*p ≤ x ∧ p ∣ x := by
  rw [cm_testBit N ps hps]
  constructor
  · rintro ⟨p,hp,h2,hd,-⟩; exact ⟨p,hp,h2,hd⟩
  · rintro ⟨p,hp,h2,hd⟩; have h := pj_covers N (hps p hp); exact ⟨p,hp,h2,hd,by omega⟩

def listedMask : List ℕ → ℕ
  | [] => 0
  | p :: ps => 2^p ||| listedMask ps

theorem listedMask_bit (ps : List ℕ) (i : ℕ) :
    (listedMask ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [listedMask]
  | cons p ps ih =>
    simp only [listedMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,ih]
    rw [eq_comm]

def fastBaseOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B+1)^2) &&
  L.all (fun p => decide (2≤p) && decide (N≤p*2^pj N p)) &&
  withVal (cm N L) fun m => withVal (listedMask L) fun u =>
    allBelow (fun d => decide (d<2) || m.testBit d || u.testBit d) (B+1)

theorem fastBaseOK_sound {N B : ℕ} {L : List ℕ} (h : fastBaseOK N B L = true) :
    sieveOK N B L = true := by
  simpa only [sieveOK,fastBaseOK,withVal_eq,Bool.and_eq_true,allBelow_spec,Bool.or_eq_true,
    List.contains_iff_mem,listedMask_bit] using h

theorem sieveOK_from_base {N B : ℕ} {ps : List ℕ} (hN : N ≤ (B+1)^2)
    (hbase : B+1 ≤ N) (hs : sieveOK (B+1) B ps = true) : sieveOK N B ps = true := by
  simp only [sieveOK,withVal_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    allBelow_spec,Bool.or_eq_true,List.contains_iff_mem] at hs ⊢
  have hps : ∀ p ∈ ps, 0<p := fun p hp => by have h := (hs.1.2 p hp).1; omega
  refine ⟨⟨hN, fun p hp => ⟨(hs.1.2 p hp).1,pj_covers N (hps p hp)⟩⟩, ?_⟩
  intro x hx
  rcases hs.2 x hx with (small|marked)|listed
  · exact Or.inl (Or.inl small)
  · obtain ⟨p,hp,h2,hd⟩ := (cm_bit_short hps hx).mp marked
    apply Or.inl; apply Or.inr
    exact (cm_bit_short hps (hx.trans_le hbase)).mpr ⟨p,hp,h2,hd⟩
  · exact Or.inr listed

end A047802Blocks

namespace A047802Blocks
open scoped BigOperators

def taylorSum (z : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, z^(i+1)/(i+1 : ℕ)
def tailError (z : ℚ) (n : ℕ) : ℚ := |z|^(n+1)/(1-|z|)

theorem logTaylor_bounds (z : ℚ) (n : ℕ) (hz : |(z:ℝ)| < 1) :
    -(taylorSum z n : ℝ) - (tailError z n : ℝ) ≤ Real.log (1-(z:ℝ)) ∧
      Real.log (1-(z:ℝ)) ≤ -(taylorSum z n : ℝ) + (tailError z n : ℝ) := by
  have t := Real.abs_log_sub_add_sum_range_le hz n
  have h : |(taylorSum z n : ℝ) + Real.log (1-(z:ℝ))| ≤ (tailError z n : ℝ) := by
    simpa [taylorSum,tailError, Rat.cast_sum] using t
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

def fixedScale : ℚ := 2^80

def fixedUpper (q : ℚ) : ℤ := Int.ceil (fixedScale*q)
def fixedLower (q : ℚ) : ℤ := Int.floor (fixedScale*q)

theorem fixedScale_pos : 0 < (fixedScale : ℝ) := by norm_num [fixedScale]

theorem fixedUpper_sound (q : ℚ) : (q:ℝ) ≤ (fixedUpper q : ℤ) / (fixedScale:ℝ) := by
  have hr : fixedScale*q ≤ (fixedUpper q : ℤ) := Int.le_ceil _
  have em : (fixedScale : ℝ)*(q:ℝ) ≤ (fixedUpper q : ℤ) := by exact_mod_cast hr
  exact (le_div_iff₀ fixedScale_pos).mpr (by simpa [mul_comm] using em)

theorem fixedLower_sound (q : ℚ) : (fixedLower q : ℤ) / (fixedScale:ℝ) ≤ (q:ℝ) := by
  have hr : ((fixedLower q : ℤ) : ℚ) ≤ fixedScale*q := Int.floor_le _
  have em : ((fixedLower q : ℤ) : ℝ) ≤ (fixedScale:ℝ)*(q:ℝ) := by exact_mod_cast hr
  exact (div_le_iff₀ fixedScale_pos).mpr (by simpa [mul_comm] using em)

/-- Upper score for `log (p/(p-1))`. Use a longer sum for the comparison with `log 2`. -/
def upperScore (p n : ℕ) : ℤ :=
  let z : ℚ := 1/p
  fixedUpper (taylorSum z n + tailError z n)

def lowerMinusScore (p n : ℕ) : ℤ :=
  let z : ℚ := 1/p
  fixedLower (taylorSum z n - tailError z n)

/-- Lower score for `log (1 + 1/p)`. -/
def lowerScore (p n : ℕ) : ℤ :=
  let z : ℚ := -(1/p)
  fixedLower (-taylorSum z n - tailError z n)

private theorem recip_abs_lt_one {p : ℕ} (hp : 2 ≤ p) : |(1:ℝ)/p| < 1 := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)

private theorem minusLog_eq {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) = -Real.log (1-(1:ℝ)/p) := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (p:ℝ) ≠ 0 := by linarith
  have hs : (p:ℝ)-1 ≠ 0 := by linarith
  rw [show (1:ℝ)-1/p=((p:ℝ)-1)/p by field_simp [hn] <;> ring,
    Real.log_div hn hs, Real.log_div hs hn]
  ring

theorem upperScore_sound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) ≤ (upperScore p n : ℤ) / (fixedScale:ℝ) := by
  have hz : |(((1:ℚ)/p : ℚ):ℝ)| < 1 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using recip_abs_lt_one hp
  have e := (logTaylor_bounds ((1:ℚ)/p) n hz).1
  have f := fixedUpper_sound (taylorSum ((1:ℚ)/p) n + tailError ((1:ℚ)/p) n)
  rw [minusLog_eq hp]
  change -Real.log (1-(1:ℝ)/p) ≤ _
  push_cast at e f
  unfold upperScore
  linarith only [e,f]

theorem lowerMinusScore_sound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (lowerMinusScore p n : ℤ) / (fixedScale:ℝ) ≤ Real.log ((p:ℝ)/((p:ℝ)-1)) := by
  have hz : |(((1:ℚ)/p : ℚ):ℝ)| < 1 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using recip_abs_lt_one hp
  have e := (logTaylor_bounds ((1:ℚ)/p) n hz).2
  have f := fixedLower_sound (taylorSum ((1:ℚ)/p) n - tailError ((1:ℚ)/p) n)
  rw [minusLog_eq hp]
  push_cast at e f
  unfold lowerMinusScore
  linarith only [e,f]

theorem lowerScore_sound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (lowerScore p n : ℤ) / (fixedScale:ℝ) ≤ Real.log (1+(1:ℝ)/p) := by
  have hz : |((-(1/p):ℚ):ℝ)| < 1 := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,abs_neg] using recip_abs_lt_one hp
  have e := (logTaylor_bounds (-(1/p):ℚ) n hz).1
  have f := fixedLower_sound (-taylorSum (-(1/p):ℚ) n - tailError (-(1/p):ℚ) n)
  unfold lowerScore
  apply f.trans
  simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sub,sub_neg_eq_add] using e

theorem blockUpper {a p : ℕ} (ha : 2 ≤ a) (hap : a ≤ p) (n : ℕ) :
    Real.log ((p:ℝ)/((p:ℝ)-1)) ≤ (upperScore a n : ℤ) / (fixedScale:ℝ) := by
  have har : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hpr : (a:ℝ) ≤ p := by exact_mod_cast hap
  have hpa : 0 < (p:ℝ)-1 := by linarith
  have haa : 0 < (a:ℝ)-1 := by linarith
  apply le_trans _ (upperScore_sound ha n)
  apply Real.log_le_log (div_pos (by linarith) hpa)
  apply (div_le_div_iff₀ hpa haa).mpr
  nlinarith only [hpr]

theorem blockLower {b p : ℕ} (hp : 2 ≤ p) (hpb : p ≤ b) (n : ℕ) :
    (lowerScore b n : ℤ) / (fixedScale:ℝ) ≤ Real.log (1+(1:ℝ)/p) := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hbr : (p:ℝ) ≤ b := by exact_mod_cast hpb
  apply (lowerScore_sound (hp.trans hpb) n).trans
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by linarith) hbr)

end A047802Blocks

namespace A047802Blocks
open scoped BigOperators

structure CountBlock where
  low : ℕ
  span : ℕ
  depth : ℕ
  primes : ℕ
  hiLog : ℤ
  loLog : ℤ

structure Witness where
  y : ℕ
  x0 : ℕ
  x1 : ℕ
  Q : ℕ
  Q1 : ℕ
  R : ℕ
  atBlock : ℕ
  take0 : ℕ
  take1 : ℕ

def lazyWeight (n : ℕ) (f : Unit → ℤ) : ℤ :=
  if n=0 then 0 else (n:ℤ)*f ()

theorem lazyWeight_eq (n : ℕ) (f : Unit → ℤ) : lazyWeight n f = (n:ℤ)*f () := by
  by_cases e : n=0 <;> simp [lazyWeight,e]

def checkBlock (m N : ℕ) (b : CountBlock) : Bool := decide (
  2 ≤ b.low ∧ 0 < b.span ∧ b.low+b.span ≤ N ∧ b.span ≤ 8*2^b.depth ∧
  b.primes = primeCount m b.low b.span b.depth ∧
  b.hiLog = lazyWeight b.primes (fun _ => upperScore b.low 12) ∧
  b.loLog = lazyWeight b.primes (fun _ => lowerScore (b.low+b.span-1) 12))

def checkGrid (N B : ℕ) (ps : List ℕ) (bs : List CountBlock) : Bool :=
  sieveOK N B ps && withVal (cm N ps) (fun m => bs.all (checkBlock m N))

def checkGridPacked (N B : ℕ) (ps : List ℕ) (packs : List (List CountBlock)) : Bool :=
  sieveOK N B ps && withVal (cm N ps) (fun m => packs.all (fun pack => pack.all (checkBlock m N)))

theorem checkGridPacked_sound {N B : ℕ} {ps : List ℕ} {packs : List (List CountBlock)}
    (ok : checkGridPacked N B ps packs = true) : checkGrid N B ps packs.flatten = true := by
  simpa only [checkGrid,checkGridPacked,withVal_eq,List.all_flatten] using ok

noncomputable def plusLog (p : ℕ) : ℝ := Real.log (1+1/(p:ℝ))
noncomputable def minusLog (p : ℕ) : ℝ := Real.log ((p:ℝ)/((p:ℝ)-1))

noncomputable def logSpan (f : ℕ → ℝ) (low span : ℕ) : ℝ :=
    ∑ i ∈ (Finset.range span).filter (fun i => (low+i).Prime), f (low+i)

theorem logSpan_add (f : ℕ → ℝ) (low a b : ℕ) :
    logSpan f low (a+b) = logSpan f low a + logSpan f (low+a) b := by
  simp [logSpan,Finset.sum_filter,Finset.sum_range_add,Nat.add_assoc]

theorem blockBounds {N B : ℕ} {ps : List ℕ} (hs : sieveOK N B ps = true) {b : CountBlock}
    (ok : checkBlock (cm N ps) N b = true) :
    logSpan minusLog b.low b.span ≤ (b.hiLog:ℝ)/(fixedScale:ℝ) ∧
      (b.loLog:ℝ)/(fixedScale:ℝ) ≤ logSpan plusLog b.low b.span := by
  obtain ⟨hl,_,he,hcap,hcount,hu,hd⟩ := of_decide_eq_true ok
  simp only [lazyWeight_eq] at hu hd
  have e := hcount.trans (primeCount_sound hs hl he hcap)
  rcases b with ⟨low,span,depth,primes,high,down⟩
  dsimp only at *
  let C := (Finset.range span).filter (fun i => (low+i).Prime)
  have highRewrite : (high:ℝ)/(fixedScale:ℝ) =
      C.card • ((upperScore low 12:ℝ)/(fixedScale:ℝ)) := by
    rw [hu,nsmul_eq_mul,← e]
    push_cast
    ring
  have lowRewrite : (down:ℝ)/(fixedScale:ℝ) =
      C.card • ((lowerScore (low+span-1) 12:ℝ)/(fixedScale:ℝ)) := by
    rw [hd,nsmul_eq_mul,← e]
    push_cast
    ring
  constructor
  · rw [highRewrite,← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => blockUpper hl (by omega : low≤low+i) 12)
  · rw [lowRewrite,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact blockLower (by omega : 2≤low+i) (by omega : low+i≤low+span-1) 12

def consecutive : ℕ → List CountBlock → Bool
  | _,[] => true
  | start,b::bs => b.low == start && consecutive (start+b.span) bs

def fullSpan (bs : List CountBlock) : ℕ := (bs.map (·.span)).sum
def ups (bs : List CountBlock) : ℤ := (bs.map (·.hiLog)).sum
def downs (bs : List CountBlock) : ℤ := (bs.map (·.loLog)).sum

theorem spanBounds {N B : ℕ} {ps : List ℕ} (hs : sieveOK N B ps = true)
    {bs : List CountBlock} {start : ℕ} (ct : consecutive start bs = true)
    (hbs : ∀ b ∈ bs, checkBlock (cm N ps) N b = true) :
    logSpan minusLog start (fullSpan bs) ≤ (ups bs:ℝ)/(fixedScale:ℝ) ∧
      (downs bs:ℝ)/(fixedScale:ℝ) ≤ logSpan plusLog start (fullSpan bs) := by
  induction bs generalizing start with
  | nil => simp [logSpan,fullSpan,ups,downs]
  | cons b bs ih =>
    simp only [consecutive,Bool.and_eq_true,beq_iff_eq] at ct
    obtain ⟨u0,d0⟩ := blockBounds hs (hbs b (by simp))
    obtain ⟨u1,d1⟩ := ih ct.2 (fun p hp => hbs p (by simp [hp]))
    simp only [fullSpan,ups,downs,List.map_cons,List.sum_cons,Int.cast_add,add_div]
    change logSpan minusLog start (b.span+fullSpan bs) ≤ _ ∧
      _ ≤ logSpan plusLog start (b.span+fullSpan bs)
    rw [logSpan_add,logSpan_add]
    exact ⟨add_le_add (by simpa only [ct.1] using u0) u1,
      add_le_add (by simpa only [ct.1] using d0) d1⟩

theorem logSpan_prod {f : ℕ → ℝ} {a b k : ℕ} (h : a+k=b+1)
    (hp : ∀ p : ℕ, a ≤ p → 0 < f p) :
    Real.log (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, f p) =
      logSpan (fun p => Real.log (f p)) a k := by
  rw [Real.log_prod (fun p x => (hp p (Finset.mem_Icc.mp (Finset.mem_filter.mp x).1).1).ne')]
  have eq : Finset.Icc a b = Finset.Ico a (a+k) := by
    ext x; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
  rw [eq,Finset.sum_filter,Finset.sum_Ico_eq_sum_range]
  simp [logSpan,Finset.sum_filter,Nat.add_comm]

def checkPrime (m N p : ℕ) : Bool := decide (2≤p ∧ p<N) && !(m.testBit p)

theorem checkPrime_sound {N B p : ℕ} {ps : List ℕ} (hs : sieveOK N B ps = true)
    (hc : checkPrime (cm N ps) N p = true) : p.Prime := by
  simp only [checkPrime,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at hc
  have hbit : (cm N ps).testBit p = false := by
    cases e : (cm N ps).testBit p with
    | false => rfl
    | true => exfalso; simpa [e] using hc.2
  exact (sieve_spec N B ps hs p hc.1.1 hc.1.2).1 hbit

def tau (y : ℕ) : ℚ := 1+1/((y:ℚ)+(y:ℚ)^2+(y:ℚ)^3)
def upsilon (q : ℕ) : ℚ := 1+1/((q:ℚ)+(q:ℚ)^2)

def checkRowWith (pr : ℕ → Bool) (bs : List CountBlock) (loTwo hiTwo : ℤ) (w : Witness) : Bool :=
  let b0 := (bs.drop w.atBlock).take w.take0
  let b1 := (bs.drop w.atBlock).take w.take1
  pr w.Q && pr w.Q1 && pr w.R &&
  consecutive w.y b0 && consecutive w.y b1 &&
  decide (29 ≤ w.y ∧ w.y+fullSpan b0=w.x0+1 ∧ w.y+fullSpan b1=w.x1+1 ∧
    ups b0 ≤ loTwo ∧ hiTwo < downs b1 ∧
    w.y < w.Q ∧ w.Q < w.Q1 ∧ w.Q1 < w.x0+1 ∧ w.x1 < w.R ∧
    tau w.y * upsilon w.Q < 1+1/(w.R:ℚ) ∧ w.R < w.y*w.Q ∧
    tau w.y * (1+1/((w.x0+1 : ℕ):ℚ)) < upsilon w.Q * upsilon w.Q1 ∧
    w.Q*w.Q1 < w.y*(w.x0+1))

def checkRow (m N : ℕ) (bs : List CountBlock) (loTwo hiTwo : ℤ) (w : Witness) : Bool :=
  checkRowWith (checkPrime m N) bs loTwo hiTwo w

end A047802Blocks

namespace A047802Blocks

theorem localSlice_eq {N a span lo len : ℕ} {ps : List ℕ} (hps : ∀ p ∈ ps, 0<p)
    (ha : a ≤ lo) (he : lo+len ≤ a+span) (hN : a+span ≤ N) :
    primesSlice (localCM a span ps) (lo-a) len = primesSlice (cm N ps) lo len := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [primesSlice, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i<len
  · simp only [hi,decide_true,Bool.true_and]
    have hp : (lo-a)+i < span := by omega
    have hl : lo+i<N := by omega
    have e : (localCM a span ps).testBit ((lo-a)+i) = (cm N ps).testBit (lo+i) :=
      Bool.eq_iff_iff.mpr (((localCM_bit a span ps hps _ hp).trans (by
        have e : a+(lo-a+i) = lo+i := by omega
        rw [e])).trans (cm_bit_short hps hl).symm)
    rw [e]
  · simp [hi]

def checkLocalBlock (m N a len : ℕ) (b : CountBlock) : Bool := decide (
  a ≤ b.low ∧ b.low+b.span ≤ a+len ∧ a+len ≤ N ∧
  2 ≤ b.low ∧ 0 < b.span ∧ b.span ≤ 8*2^b.depth ∧
  b.primes = primeCount m (b.low-a) b.span b.depth ∧
  b.hiLog = lazyWeight b.primes (fun _ => upperScore b.low 12) ∧
  b.loLog = lazyWeight b.primes (fun _ => lowerScore (b.low+b.span-1) 12))

structure LocalPack where
  low : ℕ
  span : ℕ
  blocks : List CountBlock

def checkLocalPack (N : ℕ) (ps : List ℕ) (pack : LocalPack) : Bool :=
  withVal (localCM pack.low pack.span ps) fun m =>
    pack.blocks.all (checkLocalBlock m N pack.low pack.span)

theorem checkLocalPack_sound {N a span : ℕ} {ps : List ℕ} (hps : ∀ p ∈ ps, 0<p)
    {ks : List CountBlock} (ok : checkLocalPack N ps ⟨a,span,ks⟩ = true) :
    ∀ b ∈ ks, checkBlock (cm N ps) N b = true := by
  intro b hb
  simp only [checkLocalPack,withVal_eq,List.all_eq_true] at ok
  obtain ⟨ha, he, hn, h0, h1, h2, hc, h3, h4⟩ := of_decide_eq_true (ok b hb)
  exact decide_eq_true ⟨h0,h1,he.trans hn,h2,
    (by simpa only [primeCount,localSlice_eq hps ha he hn] using hc),h3,h4⟩

theorem checkAllLocal_sound {N B : ℕ} {ps : List ℕ} {packs : List LocalPack}
    (hs : sieveOK N B ps = true) (hps : ∀ p ∈ ps, 0<p)
    (ok : packs.all (checkLocalPack N ps) = true) :
    checkGrid N B ps (packs.flatMap LocalPack.blocks) = true := by
  simp only [checkGrid,Bool.and_eq_true,withVal_eq,List.all_eq_true] at ok ⊢
  refine ⟨hs, fun b hb => ?_⟩
  obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hb
  cases p
  exact checkLocalPack_sound hps (ok _ hp) _ hb

def localPrime (ps : List ℕ) (N q : ℕ) : Bool := decide (2≤q ∧ q<N) &&
  ps.all (fun d => decide (q < 2*d) || decide (¬ d ∣ q))

theorem localPrime_eq {ps : List ℕ} (hps : ∀ p ∈ ps, 0<p) (N q : ℕ) :
    localPrime ps N q = checkPrime (cm N ps) N q := by
  apply Bool.eq_iff_iff.mpr
  simp only [localPrime,checkPrime,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hN,hcheck⟩
    refine ⟨hN, ?_⟩
    have ez : ¬ (cm N ps).testBit q = true := by
      intro ht
      obtain ⟨p,hp,h2,hd⟩ := (cm_bit_short hps hN.2).mp ht
      exact (hcheck p hp).elim (fun h => (Nat.not_lt_of_ge h2) h) (fun h => h hd)
    cases ee : (cm N ps).testBit q <;> simp_all
  · rintro ⟨hN,hm⟩
    refine ⟨hN, fun p hp => ?_⟩
    by_cases h : q<2*p
    · exact Or.inl h
    · refine Or.inr fun hd => ?_
      have ht := (cm_bit_short hps hN.2).mpr ⟨p,hp,by omega,hd⟩
      simp [ht] at hm

end A047802Blocks

namespace A047802Blocks
open scoped BigOperators

def loTwo : ℤ := lowerMinusScore 2 64
def hiTwo : ℤ := upperScore 2 64

theorem loTwo_sound : (loTwo:ℝ)/(fixedScale:ℝ) ≤ Real.log 2 := by
  have h := lowerMinusScore_sound (p:=2) (by decide) 64
  norm_num at h ⊢
  exact h

theorem hiTwo_sound : Real.log 2 ≤ (hiTwo:ℝ)/(fixedScale:ℝ) := by
  have h := upperScore_sound (p:=2) (by decide) 64
  norm_num at h ⊢
  exact h

private theorem factor0_pos {a p : ℕ} (a2 : 2 ≤ a) (hp : a≤p) :
    0 < (p:ℝ)/((p:ℝ)-1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast a2.trans hp
  exact div_pos (by linarith) (by linarith)

private theorem factor1_pos {a p : ℕ} (a2 : 2 ≤ a) (hp : a≤p) :
    0 < 1+1/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast a2.trans hp
  have h' : (0:ℝ)<p := by linarith
  positivity

def WitnessClaim (y : ℕ) : Prop :=
  ∃ x0 x1 Q Q1 R : ℕ, Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y<Q ∧ Q<Q1 ∧ Q1<x0+1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p:ℚ)/((p:ℚ)-1)) ≤ 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1+1/(p:ℚ))) ∧
    x1<R ∧ tau y * upsilon Q < 1+1/(R:ℚ) ∧ R<y*Q ∧
    tau y * (1+1/((x0+1 : ℕ):ℚ)) < upsilon Q * upsilon Q1 ∧ Q*Q1<y*(x0+1)

theorem checkRow_sound {N B : ℕ} {ps : List ℕ} {bs : List CountBlock}
    (hgrid : checkGrid N B ps bs = true) {w : Witness}
    (ok : checkRow (cm N ps) N bs loTwo hiTwo w = true) : WitnessClaim w.y := by
  let b0 := (bs.drop w.atBlock).take w.take0
  let b1 := (bs.drop w.atBlock).take w.take1
  simp only [checkRow, checkRowWith, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨hq,hq1⟩,hr⟩,ct0⟩,ct1⟩,hy,e0,e1,u,l,yq,qq1,q1x,xr,tur,ryq,tux,pq⟩
  simp only [checkGrid,Bool.and_eq_true,withVal_eq,List.all_eq_true] at hgrid
  have single {n k : ℕ} {b : CountBlock} (h : b ∈ (bs.drop n).take k) :
      checkBlock (cm N ps) N b = true :=
    hgrid.2 b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have uu := (spanBounds hgrid.1 ct0 (fun _ x => single x)).1
  have ll := (spanBounds hgrid.1 ct1 (fun _ x => single x)).2
  have hy2 : 2 ≤ w.y := by omega
  have u' : (ups b0:ℝ) ≤ (loTwo:ℝ) := by dsimp [b0]; exact_mod_cast u
  have l' : (hiTwo:ℝ) < (downs b1:ℝ) := by dsimp [b1]; exact_mod_cast l
  have other0 := (div_le_div_of_nonneg_right u' fixedScale_pos.le).trans loTwo_sound
  have other1 := hiTwo_sound.trans_lt ((div_lt_div_iff_of_pos_right fixedScale_pos).mpr l')
  have log0 := logSpan_prod (k:=fullSpan b0) e0 (fun _ x => factor0_pos hy2 x)
  have log1 := logSpan_prod (k:=fullSpan b1) e1 (fun _ x => factor1_pos hy2 x)
  have p0 : 0 < ∏ p ∈ (Finset.Icc w.y w.x0).filter Nat.Prime, (p:ℝ)/((p:ℝ)-1) :=
    Finset.prod_pos (fun p hp => factor0_pos hy2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have p1 : 0 < ∏ p ∈ (Finset.Icc w.y w.x1).filter Nat.Prime, (1+1/(p:ℝ)) :=
    Finset.prod_pos (fun p hp => factor1_pos hy2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have pp0 := (Real.log_le_log_iff p0 (by norm_num : (0:ℝ)<2)).mp (log0.le.trans (uu.trans other0))
  have pp1 := (Real.log_lt_log_iff (by norm_num : (0:ℝ)<2) p1).mp (other1.trans_le (ll.trans log1.ge))
  refine ⟨w.x0,w.x1,w.Q,w.Q1,w.R,checkPrime_sound hgrid.1 hq,checkPrime_sound hgrid.1 hq1,
    checkPrime_sound hgrid.1 hr,yq,qq1,q1x,?_,?_,xr,tur,ryq,tux,pq⟩
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact pp0
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    exact pp1

def coverage (m : ℕ) (ws : List Witness) : Bool :=
  (List.range 3000).all fun y => decide (y<29) || m.testBit y || ws.any (fun w => w.y == y)

def checkFinal (N : ℕ) (ps : List ℕ) (bs : List CountBlock) (ws : List Witness) : Bool :=
  withVal (cm N ps) (fun m => ws.all (checkRow m N bs loTwo hiTwo) && coverage m ws)

def checkFinalPacked (N : ℕ) (ps : List ℕ) (bs : List CountBlock)
    (packs : List (List Witness)) : Bool :=
  withVal (cm N ps) (fun m =>
    packs.all (fun pack => pack.all (checkRow m N bs loTwo hiTwo)) && coverage m packs.flatten)

theorem checkFinalPacked_sound {N : ℕ} {ps : List ℕ} {bs : List CountBlock} {packs : List (List Witness)}
    (ok : checkFinalPacked N ps bs packs = true) : checkFinal N ps bs packs.flatten = true := by
  simpa only [checkFinal,checkFinalPacked,withVal_eq,List.all_flatten] using ok

theorem coverage_sound {N B y : ℕ} {ps : List ℕ} {bs : List CountBlock} {ws : List Witness}
    (hN : 3000 ≤ N) (hg : checkGrid N B ps bs = true) (hw : checkFinal N ps bs ws = true)
    (hy : y.Prime) (hl : 29 ≤ y) (hu : y<3000) : WitnessClaim y := by
  have hs : sieveOK N B ps = true := ((by simpa only [checkGrid,Bool.and_eq_true] using hg) :
    sieveOK N B ps = true ∧ withVal (cm N ps) (fun m => bs.all (checkBlock m N)) = true).1
  simp only [checkFinal,withVal_eq,Bool.and_eq_true] at hw
  have a := (List.all_eq_true.mp hw.2) y (List.mem_range.mpr hu)
  have b := (sieve_spec N B ps hs y (by omega) (by omega)).2 hy
  have any : ∃ w ∈ ws, w.y=y := by simpa [Nat.not_lt.mpr hl,b] using a
  obtain ⟨w,hm,he⟩ := any
  exact he ▸ checkRow_sound hg ((List.all_eq_true.mp hw.1) w hm)

end A047802Blocks

namespace A047802Blocks

def localRows (N : ℕ) (ps : List ℕ) (bs : List CountBlock) (ws : List Witness) : Bool :=
  ws.all (checkRowWith (localPrime ps N) bs loTwo hiTwo)

theorem coverage_retarget {N : ℕ} {ps : List ℕ} {ws : List Witness} (hN : 3000≤N)
    (hps : ∀ p ∈ ps, 0<p) (h : coverage (cm 3000 ps) ws = true) : coverage (cm N ps) ws = true := by
  simp only [coverage,List.all_eq_true] at h ⊢
  intro x hx
  have hx' := List.mem_range.mp hx
  have e : (cm 3000 ps).testBit x = (cm N ps).testBit x := by
    apply Bool.eq_iff_iff.mpr
    exact (cm_bit_short hps hx').trans (cm_bit_short hps (hx'.trans_le hN)).symm
  rw [← e]
  exact h x hx

theorem finishLocal {N : ℕ} {ps : List ℕ} {bs : List CountBlock} {ws : List Witness}
    (hN : 3000≤N) (hps : ∀ p ∈ ps, 0<p)
    (h : localRows N ps bs ws = true) (hc : coverage (cm 3000 ps) ws = true) :
    checkFinal N ps bs ws = true := by
  simp only [checkFinal,withVal_eq,Bool.and_eq_true]
  constructor
  · change ws.all (checkRowWith (checkPrime (cm N ps) N) bs loTwo hiTwo) = true
    simpa only [localRows,funext (localPrime_eq hps N)] using h
  · exact coverage_retarget hN hps hc

end A047802Blocks

namespace A047802Blocks
set_option maxRecDepth 8192 in
private def rowPack0 : List Witness := [
⟨29,936,991,37,41,997,0,298,315⟩,
⟨31,1192,1249,41,43,1259,2,370,387⟩,
⟨37,1510,1579,43,47,1583,4,456,475⟩,
⟨41,1870,1949,53,59,1951,6,546,567⟩,
⟨43,2266,2341,59,61,2347,8,644,667⟩,
⟨47,2706,2791,61,67,2797,10,758,783⟩,
⟨53,3249,3382,67,71,3389,12,833,835⟩,
⟨59,3737,3889,67,71,3907,14,838,840⟩]
set_option maxRecDepth 8192 in
private def rowPack1 : List Witness := [
⟨61,4296,4560,79,83,4561,16,843,846⟩,
⟨67,4938,5241,79,83,5261,18,848,851⟩,
⟨71,5675,5905,89,97,5923,20,853,855⟩,
⟨73,6268,6787,97,101,6791,22,856,860⟩,
⟨79,7204,7647,97,101,7649,24,861,864⟩,
⟨83,8117,8615,107,109,8623,26,865,868⟩,
⟨89,8964,9514,107,109,9521,28,868,871⟩,
⟨97,9900,10509,109,113,10513,30,871,874⟩]
set_option maxRecDepth 8192 in
private def rowPack2 : List Witness := [
⟨101,10935,11606,127,131,11617,32,874,877⟩,
⟨103,12076,12817,127,131,12821,34,877,880⟩,
⟨107,13074,14154,137,139,14159,36,879,883⟩,
⟨109,14438,15323,149,151,15329,38,882,885⟩,
⟨113,15630,16920,151,157,16921,40,884,888⟩,
⟨127,17259,18318,149,151,18329,42,887,890⟩,
⟨131,18318,19830,157,163,19841,44,888,892⟩,
⟨137,19830,21466,157,163,21467,46,890,894⟩]
set_option maxRecDepth 8192 in
private def rowPack3 : List Witness := [
⟨139,21466,23237,173,179,23251,48,892,896⟩,
⟨149,22781,24661,167,173,24671,50,893,897⟩,
⟨151,24661,26697,179,181,26699,52,895,899⟩,
⟨157,26173,28332,181,191,28349,54,896,900⟩,
⟨163,28332,30670,191,193,30671,56,898,902⟩,
⟨167,30068,32549,197,199,32561,58,899,903⟩,
⟨173,31910,34544,211,223,34549,60,900,904⟩,
⟨179,33866,36659,211,223,36671,62,901,905⟩]
set_option maxRecDepth 8192 in
private def rowPack4 : List Witness := [
⟨181,35940,38904,223,227,38917,64,902,906⟩,
⟨191,38141,41287,223,227,41299,66,903,907⟩,
⟨193,40477,43816,229,233,43853,68,904,908⟩,
⟨197,42113,46499,239,241,46507,70,904,909⟩,
⟨199,44693,49347,251,257,49363,72,905,910⟩,
⟨211,47430,51341,251,257,51343,74,906,910⟩,
⟨223,49347,54485,251,257,54493,76,906,911⟩,
⟨227,52368,57821,257,263,57829,78,907,912⟩]
set_option maxRecDepth 8192 in
private def rowPack5 : List Witness := [
⟨229,54485,60158,263,269,60161,80,907,912⟩,
⟨233,57821,62590,269,271,62591,82,908,912⟩,
⟨239,60158,66422,281,283,66431,84,908,913⟩,
⟨241,62590,69107,293,307,69109,86,908,913⟩,
⟨251,66422,73339,293,307,73351,88,909,914⟩,
⟨257,69107,76303,307,311,76333,90,909,914⟩,
⟨263,71900,79387,307,311,79393,92,909,914⟩,
⟨269,74806,82595,311,313,82601,94,909,914⟩]
set_option maxRecDepth 8192 in
private def rowPack6 : List Witness := [
⟨271,77830,85932,331,337,85933,96,909,914⟩,
⟨277,80975,91194,331,337,91199,98,909,915⟩,
⟨281,84247,94879,347,349,94889,100,909,915⟩,
⟨283,87651,98713,349,353,98717,102,909,915⟩,
⟨293,91194,102702,353,359,102761,104,909,915⟩,
⟨307,94879,106853,349,353,106859,106,909,915⟩,
⟨311,98713,111171,359,367,111187,108,909,915⟩,
⟨313,102702,115663,373,379,115679,110,909,915⟩]
set_option maxRecDepth 8192 in
private def rowPack7 : List Witness := [
⟨317,106853,120337,383,389,120349,112,909,915⟩,
⟨331,111171,122744,373,379,122753,114,909,914⟩,
⟨337,115663,127704,379,383,127709,116,909,914⟩,
⟨347,117977,132865,383,389,132887,118,908,914⟩,
⟨349,122744,138234,397,401,138239,120,908,914⟩,
⟨353,127704,140999,401,409,141023,122,908,913⟩,
⟨359,130259,146697,409,419,146701,124,907,913⟩,
⟨367,135523,152624,419,421,152629,126,907,913⟩]
set_option maxRecDepth 8192 in
private def rowPack8 : List Witness := [
⟨373,140999,158791,431,433,158803,128,907,913⟩,
⟨379,143820,161967,431,433,161969,130,906,912⟩,
⟨383,149631,168512,443,449,168523,132,906,912⟩,
⟨389,152624,171883,443,449,171889,134,905,911⟩,
⟨397,158791,178828,457,461,178831,136,905,911⟩,
⟨401,161967,186054,467,479,186071,138,904,911⟩,
⟨409,168512,189776,467,479,189797,140,904,910⟩,
⟨419,171883,197444,479,487,197453,142,903,910⟩]
set_option maxRecDepth 8192 in
private def rowPack9 : List Witness := [
⟨421,178828,201393,479,487,201401,144,903,909⟩,
⟨431,182405,209530,487,491,209533,146,902,909⟩,
⟨433,189776,213721,499,503,213727,148,902,908⟩,
⟨439,193572,222356,509,521,222361,150,901,908⟩,
⟨443,201393,226804,521,523,226813,152,901,907⟩,
⟨449,205421,231341,521,523,231347,154,900,906⟩,
⟨457,209530,240688,541,547,240701,156,899,906⟩,
⟨461,217996,245502,541,547,245513,158,899,905⟩]
set_option maxRecDepth 8192 in
private def rowPack10 : List Witness := [
⟨463,222356,250413,541,547,250423,160,898,904⟩,
⟨467,226804,260531,563,569,260539,162,897,904⟩,
⟨479,235968,265742,557,563,265747,164,897,903⟩,
⟨487,240688,276479,569,571,276487,166,896,903⟩,
⟨491,245502,282009,577,587,282011,168,895,902⟩,
⟨499,250413,287650,577,587,287669,170,894,901⟩,
⟨503,260531,293404,587,593,293413,172,894,900⟩,
⟨509,265742,305259,601,607,305267,174,893,900⟩]
set_option maxRecDepth 8192 in
private def rowPack11 : List Witness := [
⟨521,271057,311365,599,601,311371,176,892,899⟩,
⟨523,276479,317593,613,617,317599,178,891,898⟩,
⟨541,287650,323945,599,601,323951,180,891,897⟩,
⟨547,293404,337033,617,619,337039,182,890,897⟩,
⟨557,299273,343774,619,631,343787,184,889,896⟩,
⟨563,305259,350650,631,641,350657,186,888,895⟩,
⟨569,311365,357664,631,641,357667,188,887,894⟩,
⟨571,317593,364818,641,643,364829,190,886,893⟩]
set_option maxRecDepth 8192 in
private def rowPack12 : List Witness := [
⟨577,323945,372115,647,653,372121,192,885,892⟩,
⟨587,330424,387150,661,673,387151,194,884,892⟩,
⟨593,343774,394894,673,677,394897,196,884,891⟩,
⟨599,350650,402792,673,677,402797,198,883,890⟩,
⟨601,357664,410848,691,701,410857,200,882,889⟩,
⟨607,364818,419065,691,701,419087,202,881,888⟩,
⟨613,372115,427447,701,709,427451,204,880,887⟩,
⟨617,379558,435996,709,719,435997,206,879,886⟩]
set_option maxRecDepth 8192 in
private def rowPack13 : List Witness := [
⟨619,387150,444716,719,727,444739,208,878,885⟩,
⟨631,394894,453611,719,727,453617,210,877,884⟩,
⟨641,402792,462684,727,733,462697,212,876,883⟩,
⟨643,410848,471938,739,743,471943,214,875,882⟩,
⟨647,419065,481377,751,757,481379,216,874,881⟩,
⟨653,427447,500826,769,773,500831,218,873,881⟩,
⟨659,435996,510843,787,797,510847,220,872,880⟩,
⟨661,444716,521060,797,809,521063,222,871,879⟩]
set_option maxRecDepth 8192 in
private def rowPack14 : List Witness := [
⟨673,453611,531482,797,809,531497,224,870,878⟩,
⟨677,462684,542112,809,811,542117,226,869,877⟩,
⟨683,471938,552955,811,821,552971,228,868,876⟩,
⟨691,481377,564015,821,823,564017,230,867,875⟩,
⟨701,491005,575296,821,823,575303,232,866,874⟩,
⟨709,500826,575296,821,823,575303,234,865,872⟩,
⟨719,510843,586802,821,823,586811,236,864,871⟩,
⟨727,521060,598539,827,829,598541,238,863,870⟩]
set_option maxRecDepth 8192 in
private def rowPack15 : List Witness := [
⟨733,531482,610510,839,853,610523,240,862,869⟩,
⟨739,531482,622721,853,857,622723,242,860,868⟩,
⟨743,542112,635176,857,859,635197,244,859,867⟩,
⟨751,552955,647880,863,877,647891,246,858,866⟩,
⟨757,564015,660838,877,881,660851,248,857,865⟩,
⟨761,575296,674055,887,907,674057,250,856,864⟩,
⟨769,586802,687537,907,911,687541,252,855,863⟩,
⟨773,598539,701288,911,919,701291,254,854,862⟩]
set_option maxRecDepth 8192 in
private def rowPack16 : List Witness := [
⟨787,610510,715314,911,919,715339,256,853,861⟩,
⟨797,610510,715314,907,911,715339,258,851,859⟩,
⟨809,622721,729621,907,911,729637,260,850,858⟩,
⟨811,635176,744214,919,929,744221,262,849,857⟩,
⟨821,647880,759099,929,937,759103,264,848,856⟩,
⟨823,660838,774282,941,947,774283,266,847,855⟩,
⟨827,674055,789768,967,971,789793,268,846,854⟩,
⟨829,674055,805564,977,983,805573,270,844,853⟩]
set_option maxRecDepth 8192 in
private def rowPack17 : List Witness := [
⟨839,687537,805564,967,971,805573,272,843,851⟩,
⟨853,701288,821676,967,971,821677,274,842,850⟩,
⟨857,715314,838110,983,991,838133,276,841,849⟩,
⟨859,729621,854873,997,1009,854881,278,840,848⟩,
⟨863,729621,871971,1013,1019,871973,280,838,847⟩,
⟨877,744214,871971,997,1009,871973,282,837,845⟩,
⟨881,759099,889411,1013,1019,889429,284,836,844⟩,
⟨883,774282,907200,1031,1033,907211,286,835,843⟩]
set_option maxRecDepth 8192 in
private def rowPack18 : List Witness := [
⟨887,774282,925345,1049,1051,925349,288,833,842⟩,
⟨907,789768,943852,1049,1051,943871,290,832,841⟩,
⟨911,805564,943852,1039,1049,943871,292,831,839⟩,
⟨919,821676,962730,1049,1051,962737,294,830,838⟩,
⟨929,821676,981985,1061,1063,982021,296,828,837⟩,
⟨937,838110,1001625,1069,1087,1001629,298,827,836⟩,
⟨941,854873,1001625,1069,1087,1001629,300,826,834⟩,
⟨947,871971,1021658,1087,1091,1021661,302,825,833⟩]
set_option maxRecDepth 8192 in
private def rowPack19 : List Witness := [
⟨953,871971,1042092,1097,1103,1042099,304,823,832⟩,
⟨967,889411,1062934,1103,1109,1062947,306,822,831⟩,
⟨971,907200,1062934,1097,1103,1062947,308,821,829⟩,
⟨977,925345,1084193,1117,1123,1084217,310,820,828⟩,
⟨983,925345,1105877,1129,1151,1105879,312,818,827⟩,
⟨991,943852,1127995,1151,1153,1128031,314,817,826⟩,
⟨997,962730,1127995,1151,1153,1128031,316,816,824⟩,
⟨1009,962730,1150555,1151,1153,1150561,318,814,823⟩]
set_option maxRecDepth 8192 in
private def rowPack20 : List Witness := [
⟨1013,981985,1173567,1163,1171,1173581,320,813,822⟩,
⟨1019,1001625,1173567,1153,1163,1173581,322,812,820⟩,
⟨1021,1001625,1197039,1181,1187,1197041,324,810,819⟩,
⟨1031,1021658,1220980,1187,1193,1220981,326,809,818⟩,
⟨1033,1042092,1220980,1187,1193,1220981,328,808,816⟩,
⟨1039,1042092,1245400,1201,1213,1245401,330,806,815⟩,
⟨1049,1062934,1270309,1213,1217,1270319,332,805,814⟩,
⟨1051,1084193,1295716,1237,1249,1295717,334,804,813⟩]
set_option maxRecDepth 8192 in
private def rowPack21 : List Witness := [
⟨1061,1084193,1295716,1223,1229,1295717,336,802,811⟩,
⟨1063,1105877,1321631,1249,1259,1321633,338,801,810⟩,
⟨1069,1127995,1348064,1277,1279,1348073,340,800,809⟩,
⟨1087,1127995,1348064,1249,1259,1348073,342,798,807⟩,
⟨1091,1150555,1375026,1277,1279,1375037,344,797,806⟩,
⟨1093,1173567,1402527,1289,1291,1402529,346,796,805⟩,
⟨1097,1173567,1402527,1279,1283,1402529,348,794,803⟩,
⟨1103,1197039,1430578,1297,1301,1430587,350,793,802⟩]
set_option maxRecDepth 8192 in
private def rowPack22 : List Witness := [
⟨1109,1220980,1459190,1319,1321,1459207,352,792,801⟩,
⟨1117,1220980,1459190,1307,1319,1459207,354,790,799⟩,
⟨1123,1245400,1488374,1327,1361,1488379,356,789,798⟩,
⟨1129,1245400,1518142,1361,1367,1518149,358,787,797⟩,
⟨1151,1270309,1518142,1319,1321,1518149,360,786,795⟩,
⟨1153,1295716,1548505,1361,1367,1548517,362,785,794⟩,
⟨1163,1295716,1548505,1361,1367,1548517,364,783,792⟩,
⟨1171,1321631,1579476,1361,1367,1579511,366,782,791⟩]
set_option maxRecDepth 8192 in
private def rowPack23 : List Witness := [
⟨1181,1321631,1611066,1367,1373,1611079,368,780,790⟩,
⟨1187,1348064,1611066,1361,1367,1611079,370,779,788⟩,
⟨1193,1375026,1643288,1381,1399,1643293,372,778,787⟩,
⟨1201,1375026,1676154,1399,1409,1676167,374,776,786⟩,
⟨1213,1402527,1676154,1399,1409,1676167,376,775,784⟩,
⟨1217,1402527,1709678,1409,1423,1709689,378,773,783⟩,
⟨1223,1430578,1709678,1399,1409,1709689,380,772,781⟩,
⟨1229,1459190,1743872,1423,1427,1743881,382,771,780⟩]
set_option maxRecDepth 8192 in
private def rowPack24 : List Witness := [
⟨1231,1459190,1778750,1447,1451,1778753,384,769,779⟩,
⟨1237,1488374,1778750,1439,1447,1778753,386,768,777⟩,
⟨1249,1488374,1814326,1453,1459,1814339,388,766,776⟩,
⟨1259,1518142,1814326,1447,1451,1814339,390,765,774⟩,
⟨1277,1518142,1850613,1451,1453,1850633,392,763,773⟩,
⟨1279,1548505,1850613,1447,1451,1850633,394,762,771⟩,
⟨1283,1579476,1887626,1481,1483,1887637,396,761,770⟩,
⟨1289,1579476,1925379,1499,1511,1925381,398,759,769⟩]
set_option maxRecDepth 8192 in
private def rowPack25 : List Witness := [
⟨1291,1611066,1925379,1493,1499,1925381,400,758,767⟩,
⟨1297,1611066,1963887,1523,1531,1963889,402,756,766⟩,
⟨1301,1643288,1963887,1511,1523,1963889,404,755,764⟩,
⟨1303,1643288,2003165,1543,1549,2003191,406,753,763⟩,
⟨1307,1676154,2003165,1543,1549,2003191,408,752,761⟩,
⟨1319,1676154,2043229,1553,1559,2043257,410,750,760⟩,
⟨1321,1709678,2084094,1579,1583,2084101,412,749,759⟩,
⟨1327,1743872,2084094,1571,1579,2084101,414,748,757⟩]
set_option maxRecDepth 8192 in
private def rowPack26 : List Witness := [
⟨1361,1743872,2125776,1567,1571,2125793,416,746,756⟩,
⟨1367,1778750,2125776,1559,1567,2125793,418,745,754⟩,
⟨1373,1778750,2168292,1583,1597,2168293,420,743,753⟩,
⟨1381,1814326,2168292,1571,1579,2168293,422,742,751⟩,
⟨1399,1814326,2211658,1583,1597,2211667,424,740,750⟩,
⟨1409,1850613,2211658,1571,1579,2211667,426,739,748⟩,
⟨1423,1850613,2255892,1597,1601,2255899,428,737,747⟩,
⟨1427,1887626,2255892,1583,1597,2255899,430,736,745⟩]
set_option maxRecDepth 8192 in
private def rowPack27 : List Witness := [
⟨1429,1887626,2301010,1613,1619,2301011,432,734,744⟩,
⟨1433,1925379,2301010,1607,1609,2301011,434,733,742⟩,
⟨1439,1925379,2347031,1637,1657,2347043,436,731,741⟩,
⟨1447,1963887,2393972,1657,1663,2393987,438,730,740⟩,
⟨1451,1963887,2393972,1657,1663,2393987,440,728,738⟩,
⟨1453,2003165,2441852,1693,1697,2441867,442,727,737⟩,
⟨1459,2003165,2441852,1693,1697,2441867,444,725,735⟩,
⟨1471,2043229,2490690,1697,1699,2490701,446,724,734⟩]
set_option maxRecDepth 8192 in
private def rowPack28 : List Witness := [
⟨1481,2043229,2490690,1693,1697,2490701,448,722,732⟩,
⟨1483,2084094,2540504,1721,1723,2540513,450,721,731⟩,
⟨1487,2084094,2540504,1709,1721,2540513,452,719,729⟩,
⟨1489,2125776,2591315,1741,1747,2591333,454,718,728⟩,
⟨1493,2125776,2591315,1741,1747,2591333,456,716,726⟩,
⟨1499,2168292,2643142,1777,1783,2643161,458,715,725⟩,
⟨1511,2168292,2643142,1753,1759,2643161,460,713,723⟩,
⟨1523,2211658,2696005,1777,1783,2696009,462,712,722⟩]
set_option maxRecDepth 8192 in
private def rowPack29 : List Witness := [
⟨1531,2211658,2696005,1777,1783,2696009,464,710,720⟩,
⟨1543,2255892,2749926,1783,1787,2749991,466,709,719⟩,
⟨1549,2255892,2749926,1777,1783,2749991,468,707,717⟩,
⟨1553,2301010,2804925,1811,1823,2804927,470,706,716⟩,
⟨1559,2301010,2804925,1801,1811,2804927,472,704,714⟩,
⟨1567,2347031,2861024,1831,1847,2861041,474,703,713⟩,
⟨1571,2347031,2861024,1823,1831,2861041,476,701,711⟩,
⟨1579,2347031,2918245,1861,1867,2918249,478,699,710⟩]
set_option maxRecDepth 8192 in
private def rowPack30 : List Witness := [
⟨1583,2393972,2918245,1847,1861,2918249,480,698,708⟩,
⟨1597,2393972,2918245,1831,1847,2918249,482,696,706⟩,
⟨1601,2441852,2976610,1861,1867,2976619,484,695,705⟩,
⟨1607,2441852,2976610,1861,1867,2976619,486,693,703⟩,
⟨1609,2490690,3036143,1889,1901,3036151,488,692,702⟩,
⟨1613,2490690,3036143,1889,1901,3036151,490,690,700⟩,
⟨1619,2540504,3096866,1913,1931,3096889,492,689,699⟩,
⟨1621,2540504,3096866,1913,1931,3096889,494,687,697⟩]
set_option maxRecDepth 8192 in
private def rowPack31 : List Witness := [
⟨1627,2591315,3158804,1949,1951,3158819,496,686,696⟩,
⟨1637,2591315,3158804,1931,1933,3158819,498,684,694⟩,
⟨1657,2643142,3221981,1949,1951,3221983,500,683,693⟩,
⟨1663,2643142,3221981,1949,1951,3221983,502,681,691⟩,
⟨1667,2643142,3286421,1973,1979,3286427,504,679,690⟩,
⟨1669,2696005,3286421,1973,1979,3286427,506,678,688⟩,
⟨1693,2696005,3352150,1987,1993,3352169,508,676,687⟩,
⟨1697,2749926,3352150,1979,1987,3352169,510,675,685⟩]
set_option maxRecDepth 8192 in
private def rowPack32 : List Witness := [
⟨1699,2749926,3352150,1979,1987,3352169,512,673,683⟩,
⟨1709,2804925,3419194,2003,2011,3419197,514,672,682⟩,
⟨1721,2804925,3419194,1987,1993,3419197,516,670,680⟩,
⟨1723,2804925,3487578,2027,2029,3487597,518,668,679⟩,
⟨1733,2861024,3487578,2017,2027,3487597,520,667,677⟩,
⟨1741,2861024,3557330,2053,2063,3557339,522,665,676⟩,
⟨1747,2918245,3557330,2039,2053,3557339,524,664,674⟩,
⟨1753,2918245,3628477,2081,2083,3628481,526,662,673⟩]
set_option maxRecDepth 8192 in
private def rowPack33 : List Witness := [
⟨1759,2976610,3628477,2063,2069,3628481,528,661,671⟩,
⟨1777,2976610,3628477,2053,2063,3628481,530,659,669⟩,
⟨1783,2976610,3701047,2081,2083,3701063,532,657,668⟩,
⟨1787,3036143,3701047,2081,2083,3701063,534,656,666⟩,
⟨1789,3036143,3775068,2111,2113,3775081,536,654,665⟩,
⟨1801,3096866,3775068,2099,2111,3775081,538,653,663⟩,
⟨1811,3096866,3850570,2129,2131,3850571,540,651,662⟩,
⟨1823,3158804,3850570,2113,2129,3850571,542,650,660⟩]
set_option maxRecDepth 8192 in
private def rowPack34 : List Witness := [
⟨1831,3158804,3850570,2111,2113,3850571,544,648,658⟩,
⟨1847,3158804,3927582,2129,2131,3927593,546,646,657⟩,
⟨1861,3221981,3927582,2111,2113,3927593,548,645,655⟩,
⟨1867,3221981,4006134,2153,2161,4006141,550,643,654⟩,
⟨1871,3286421,4006134,2143,2153,4006141,552,642,652⟩,
⟨1873,3286421,4086257,2203,2207,4086287,554,640,651⟩,
⟨1877,3286421,4086257,2179,2203,4086287,556,638,649⟩,
⟨1879,3352150,4086257,2179,2203,4086287,558,637,647⟩]
set_option maxRecDepth 8192 in
private def rowPack35 : List Witness := [
⟨1889,3352150,4167983,2207,2213,4168001,560,635,646⟩,
⟨1901,3419194,4167983,2203,2207,4168001,562,634,644⟩,
⟨1907,3419194,4251343,2237,2239,4251347,564,632,643⟩,
⟨1913,3419194,4251343,2237,2239,4251347,566,630,641⟩,
⟨1931,3487578,4251343,2203,2207,4251347,568,629,639⟩,
⟨1933,3487578,4336370,2251,2267,4336379,570,627,638⟩,
⟨1949,3557330,4336370,2237,2239,4336379,572,626,636⟩,
⟨1951,3557330,4423098,2269,2273,4423117,574,624,635⟩]
set_option maxRecDepth 8192 in
private def rowPack36 : List Witness := [
⟨1973,3557330,4423098,2243,2251,4423117,576,622,633⟩,
⟨1979,3628477,4423098,2237,2239,4423117,578,621,631⟩,
⟨1987,3628477,4511560,2273,2281,4511581,580,619,630⟩,
⟨1993,3628477,4511560,2267,2269,4511581,582,617,628⟩,
⟨1997,3701047,4601792,2309,2311,4601809,584,616,627⟩,
⟨1999,3701047,4601792,2309,2311,4601809,586,614,625⟩,
⟨2003,3775068,4601792,2309,2311,4601809,588,613,623⟩,
⟨2011,3775068,4693828,2339,2341,4693831,590,611,622⟩]
set_option maxRecDepth 8192 in
private def rowPack37 : List Witness := [
⟨2017,3775068,4693828,2333,2339,4693831,592,609,620⟩,
⟨2027,3850570,4787705,2371,2377,4787719,594,608,619⟩,
⟨2029,3850570,4787705,2371,2377,4787719,596,606,617⟩,
⟨2039,3850570,4787705,2351,2357,4787719,598,604,615⟩,
⟨2053,3927582,4883460,2381,2383,4883503,600,603,614⟩,
⟨2063,3927582,4883460,2371,2377,4883503,602,601,612⟩,
⟨2069,4006134,4981130,2411,2417,4981157,604,600,611⟩,
⟨2081,4006134,4981130,2399,2411,4981157,606,598,609⟩]
set_option maxRecDepth 8192 in
private def rowPack38 : List Witness := [
⟨2083,4006134,4981130,2393,2399,4981157,608,596,607⟩,
⟨2087,4086257,5080753,2437,2441,5080793,610,595,606⟩,
⟨2089,4086257,5080753,2437,2441,5080793,612,593,604⟩,
⟨2099,4086257,5080753,2423,2437,5080793,614,591,602⟩,
⟨2111,4167983,5182369,2459,2467,5182379,616,590,601⟩,
⟨2113,4167983,5182369,2459,2467,5182379,618,588,599⟩,
⟨2129,4251343,5286017,2503,2521,5286019,620,587,598⟩,
⟨2131,4251343,5286017,2503,2521,5286019,622,585,596⟩]
set_option maxRecDepth 8192 in
private def rowPack39 : List Witness := [
⟨2137,4251343,5286017,2477,2503,5286019,624,583,594⟩,
⟨2141,4336370,5391738,2521,2531,5391761,626,582,593⟩,
⟨2143,4336370,5391738,2521,2531,5391761,628,580,591⟩,
⟨2153,4336370,5391738,2521,2531,5391761,630,578,589⟩,
⟨2161,4423098,5499573,2549,2551,5499581,632,577,588⟩,
⟨2179,4423098,5499573,2531,2539,5499581,634,575,586⟩,
⟨2203,4423098,5499573,2503,2521,5499581,636,573,584⟩,
⟨2207,4511560,5609565,2543,2549,5609587,638,572,583⟩]
set_option maxRecDepth 8192 in
private def rowPack40 : List Witness := [
⟨2213,4511560,5609565,2539,2543,5609587,640,570,581⟩,
⟨2221,4511560,5721757,2579,2591,5721767,642,568,580⟩,
⟨2237,4601792,5721757,2579,2591,5721767,644,567,578⟩,
⟨2239,4601792,5721757,2557,2579,5721767,646,565,576⟩,
⟨2243,4601792,5836193,2609,2617,5836217,648,563,575⟩,
⟨2251,4693828,5836193,2593,2609,5836217,650,562,573⟩,
⟨2267,4693828,5836193,2579,2591,5836217,652,560,571⟩,
⟨2269,4693828,5952917,2633,2647,5952949,654,558,570⟩]
set_option maxRecDepth 8192 in
private def rowPack41 : List Witness := [
⟨2273,4787705,5952917,2621,2633,5952949,656,557,568⟩,
⟨2281,4787705,5952917,2617,2621,5952949,658,555,566⟩,
⟨2287,4787705,6071976,2657,2659,6071983,660,553,565⟩,
⟨2293,4883460,6071976,2657,2659,6071983,662,552,563⟩,
⟨2297,4883460,6071976,2647,2657,6071983,664,550,561⟩,
⟨2309,4883460,6193416,2683,2687,6193427,666,548,560⟩,
⟨2311,4981130,6193416,2683,2687,6193427,668,547,558⟩,
⟨2333,4981130,6193416,2657,2659,6193427,670,545,556⟩]
set_option maxRecDepth 8192 in
private def rowPack42 : List Witness := [
⟨2339,4981130,6317285,2707,2711,6317293,672,543,555⟩,
⟨2341,5080753,6317285,2699,2707,6317293,674,542,553⟩,
⟨2347,5080753,6317285,2693,2699,6317293,676,540,551⟩,
⟨2351,5080753,6443631,2741,2749,6443639,678,538,550⟩,
⟨2357,5182369,6443631,2741,2749,6443639,680,537,548⟩,
⟨2371,5182369,6443631,2719,2729,6443639,682,535,546⟩,
⟨2377,5182369,6572504,2767,2777,6572513,684,533,545⟩,
⟨2381,5286017,6572504,2767,2777,6572513,686,532,543⟩]
set_option maxRecDepth 8192 in
private def rowPack43 : List Witness := [
⟨2383,5286017,6572504,2767,2777,6572513,688,530,541⟩,
⟨2389,5286017,6703955,2819,2833,6703973,690,528,540⟩,
⟨2393,5391738,6703955,2803,2819,6703973,692,527,538⟩,
⟨2399,5391738,6703955,2797,2801,6703973,694,525,536⟩,
⟨2411,5391738,6838035,2837,2843,6838037,696,523,535⟩,
⟨2417,5499573,6838035,2833,2837,6838037,698,522,533⟩,
⟨2423,5499573,6838035,2833,2837,6838037,700,520,531⟩,
⟨2437,5499573,6974796,2879,2887,6974809,702,518,530⟩]
set_option maxRecDepth 8192 in
private def rowPack44 : List Witness := [
⟨2441,5609565,6974796,2861,2879,6974809,704,517,528⟩,
⟨2447,5609565,6974796,2851,2857,6974809,706,515,526⟩,
⟨2459,5609565,7114292,2897,2903,7114297,708,513,525⟩,
⟨2467,5721757,7114292,2887,2897,7114297,710,512,523⟩,
⟨2473,5721757,7114292,2879,2887,7114297,712,510,521⟩,
⟨2477,5721757,7256578,2939,2953,7256581,714,508,520⟩,
⟨2503,5836193,7256578,2903,2909,7256581,716,507,518⟩,
⟨2521,5836193,7256578,2879,2887,7256581,718,505,516⟩]
set_option maxRecDepth 8192 in
private def rowPack45 : List Witness := [
⟨2531,5836193,7401710,2927,2939,7401721,720,503,515⟩,
⟨2539,5952917,7401710,2917,2927,7401721,722,502,513⟩,
⟨2543,5952917,7401710,2917,2927,7401721,724,500,511⟩,
⟨2549,5952917,7549745,2963,2969,7549753,726,498,510⟩,
⟨2551,5952917,7549745,2963,2969,7549753,728,496,508⟩,
⟨2557,6071976,7549745,2953,2957,7549753,730,495,506⟩,
⟨2579,6071976,7700740,2999,3001,7700753,732,493,505⟩,
⟨2591,6071976,7700740,2999,3001,7700753,734,491,503⟩]
set_option maxRecDepth 8192 in
private def rowPack46 : List Witness := [
⟨2593,6193416,7700740,2971,2999,7700753,736,490,501⟩,
⟨2609,6193416,7854755,3011,3019,7854757,738,488,500⟩,
⟨2617,6193416,7854755,3011,3019,7854757,740,486,498⟩,
⟨2621,6317285,7854755,2999,3001,7854757,742,485,496⟩,
⟨2633,6317285,8011851,3049,3061,8011891,744,483,495⟩,
⟨2647,6317285,8011851,3037,3041,8011891,746,481,493⟩,
⟨2657,6317285,8011851,3019,3023,8011891,748,479,491⟩,
⟨2659,6443631,8011851,3019,3023,8011891,750,478,489⟩]
set_option maxRecDepth 8192 in
private def rowPack47 : List Witness := [
⟨2663,6443631,8172089,3079,3083,8172091,752,476,488⟩,
⟨2671,6443631,8172089,3061,3067,8172091,754,474,486⟩,
⟨2677,6572504,8172089,3061,3067,8172091,756,473,484⟩,
⟨2683,6572504,8335531,3109,3119,8335543,758,471,483⟩,
⟨2687,6572504,8335531,3109,3119,8335543,760,469,481⟩,
⟨2689,6703955,8335531,3109,3119,8335543,762,468,479⟩,
⟨2693,6703955,8502242,3163,3167,8502251,764,466,478⟩,
⟨2699,6703955,8502242,3163,3167,8502251,766,464,476⟩]
set_option maxRecDepth 8192 in
private def rowPack48 : List Witness := [
⟨2707,6703955,8502242,3163,3167,8502251,768,462,474⟩,
⟨2711,6838035,8502242,3137,3163,8502251,770,461,472⟩,
⟨2713,6838035,8672287,3203,3209,8672297,772,459,471⟩,
⟨2719,6838035,8672287,3191,3203,8672297,774,457,469⟩,
⟨2729,6974796,8672287,3181,3187,8672297,776,456,467⟩,
⟨2731,6974796,8845733,3251,3253,8845789,778,454,466⟩,
⟨2741,6974796,8845733,3229,3251,8845789,780,452,464⟩,
⟨2749,6974796,8845733,3221,3229,8845789,782,450,462⟩]
set_option maxRecDepth 8192 in
private def rowPack49 : List Witness := [
⟨2753,7114292,9022648,3299,3301,9022679,784,449,461⟩,
⟨2767,7114292,9022648,3271,3299,9022679,786,447,459⟩,
⟨2777,7114292,9022648,3251,3253,9022679,788,445,457⟩,
⟨2789,7256578,9022648,3251,3253,9022679,790,444,455⟩,
⟨2791,7256578,9203101,3299,3301,9203111,792,442,454⟩,
⟨2797,7256578,9203101,3299,3301,9203111,794,440,452⟩,
⟨2801,7256578,9203101,3299,3301,9203111,796,438,450⟩,
⟨2803,7401710,9387164,3359,3361,9387199,798,437,449⟩]
set_option maxRecDepth 8192 in
private def rowPack50 : List Witness := [
⟨2819,7401710,9387164,3331,3343,9387199,800,435,447⟩,
⟨2833,7401710,9387164,3319,3323,9387199,802,433,445⟩,
⟨2837,7549745,9387164,3313,3319,9387199,804,432,443⟩,
⟨2843,7549745,9574908,3371,3373,9574909,806,430,442⟩,
⟨2851,7549745,9574908,3359,3361,9574909,808,428,440⟩,
⟨2857,7549745,9574908,3359,3361,9574909,810,426,438⟩,
⟨2861,7700740,9766407,3433,3449,9766423,812,425,437⟩,
⟨2879,7700740,9766407,3407,3413,9766423,814,423,435⟩]
set_option maxRecDepth 8192 in
private def rowPack51 : List Witness := [
⟨2887,7700740,9766407,3389,3391,9766423,816,421,433⟩,
⟨2897,7700740,9766407,3373,3389,9766423,818,419,431⟩,
⟨2903,7854755,9961736,3433,3449,9961739,820,418,430⟩,
⟨2909,7854755,9961736,3433,3449,9961739,822,416,428⟩,
⟨2917,7854755,9961736,3433,3449,9961739,824,414,426⟩,
⟨2927,8011851,10160971,3491,3499,10160981,826,413,425⟩,
⟨2939,8011851,10160971,3461,3463,10160981,828,411,423⟩,
⟨2953,8011851,10160971,3449,3457,10160981,830,409,421⟩]
set_option maxRecDepth 8192 in
private def rowPack52 : List Witness := [
⟨2957,8011851,10160971,3449,3457,10160981,832,407,419⟩,
⟨2963,8172089,10364191,3499,3511,10364197,834,406,418⟩,
⟨2969,8172089,10364191,3491,3499,10364197,836,404,416⟩,
⟨2971,8172089,10364191,3491,3499,10364197,838,402,414⟩,
⟨2999,8172089,10571475,3527,3529,10571497,840,400,413⟩]
def witnessesPacks : List (List Witness) := [rowPack0,rowPack1,rowPack2,rowPack3,rowPack4,rowPack5,rowPack6,rowPack7,rowPack8,rowPack9,rowPack10,rowPack11,rowPack12,rowPack13,rowPack14,rowPack15,rowPack16,rowPack17,rowPack18,rowPack19,rowPack20,rowPack21,rowPack22,rowPack23,rowPack24,rowPack25,rowPack26,rowPack27,rowPack28,rowPack29,rowPack30,rowPack31,rowPack32,rowPack33,rowPack34,rowPack35,rowPack36,rowPack37,rowPack38,rowPack39,rowPack40,rowPack41,rowPack42,rowPack43,rowPack44,rowPack45,rowPack46,rowPack47,rowPack48,rowPack49,rowPack50,rowPack51,rowPack52]
def witnesses : List Witness := witnessesPacks.flatten
def nMask : ℕ := 10571498
def baseBound : ℕ := 3251
def basePrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251]
set_option maxRecDepth 8192 in
private def localPack0 : LocalPack := ⟨29,129,[
⟨29,1,0,1,42422802564198784041427,40984461145730778888805⟩,
⟨30,1,0,0,0,0⟩,
⟨31,1,0,1,39640463431302711955683,38381821131651586405715⟩,
⟨32,5,0,0,0,0⟩,
⟨37,1,0,1,33123327326966321656727,32239932461487322875561⟩,
⟨38,3,0,0,0,0⟩,
⟨41,1,0,1,29851536914241378476978,29132152293421518930676⟩,
⟨42,1,0,0,0,0⟩,
⟨43,1,0,1,28446625867558832718495,27792622162339378198467⟩,
⟨44,3,0,0,0,0⟩,
⟨47,1,0,1,25999406773553821062146,25452009970171636890848⟩,
⟨48,5,0,0,0,0⟩,
⟨53,1,0,1,23027854717126080688488,22597402222062188093760⟩,
⟨54,5,0,0,0,0⟩,
⟨59,1,0,1,20665901859739549070745,20318559285991229948870⟩,
⟨60,1,0,0,0,0⟩,
⟨61,1,0,1,19982699909024920246300,19657763522277791662147⟩,
⟨62,5,0,0,0,0⟩,
⟨67,1,0,1,18179678218191421561917,17910339725462189482984⟩,
⟨68,3,0,0,0,0⟩,
⟨71,1,0,1,17148171483585278715706,16908329042640950845108⟩,
⟨72,1,0,0,0,0⟩,
⟨73,1,0,1,16675103264042683417692,16448224062923638234325⟩,
⟨74,5,0,0,0,0⟩,
⟨79,1,0,1,15400537179071157967456,15206814589182282215151⟩,
⟨80,3,0,0,0,0⟩,
⟨83,1,0,1,14653825716409367471442,14478326577012151460672⟩,
⟨84,5,0,0,0,0⟩,
⟨89,1,0,1,13660324096642183788297,13507691583389168243010⟩,
⟨90,7,0,0,0,0⟩,
⟨97,1,0,1,12527840810440006977290,12399347870996660869750⟩,
⟨98,3,0,0,0,0⟩,
⟨101,1,0,1,12029211882102956942275,11910695552454130670967⟩,
⟨102,1,0,0,0,0⟩,
⟨103,1,0,1,11794491792128717512180,11680533568015053060993⟩,
⟨104,3,0,0,0,0⟩,
⟨107,1,0,1,11351499548397703911783,11245902673664484182028⟩,
⟨108,1,0,0,0,0⟩,
⟨109,1,0,1,11142252326825611647655,11040495176846369708600⟩,
⟨110,3,0,0,0,0⟩,
⟨113,1,0,1,10746078041905492889320,10651397709820082835525⟩,
⟨114,13,1,0,0,0⟩,
⟨127,1,0,1,9556775614837687149302,9481819740453713811864⟩,
⟨128,3,0,0,0,0⟩,
⟨131,1,0,1,9263844714539757098531,9193396544617159652417⟩,
⟨132,5,0,0,0,0⟩,
⟨137,1,0,1,8856639022838872253432,8792226532767709148967⟩,
⟨138,1,0,0,0,0⟩,
⟨139,1,0,1,8728744199168716082699,8666172018330512309515⟩,
⟨140,9,1,0,0,0⟩,
⟨149,1,0,1,8140945374142678404981,8086490482594333330565⟩,
⟨150,1,0,0,0,0⟩,
⟨151,1,0,1,8032759252130828001362,7979737352619483144128⟩,
⟨152,5,0,0,0,0⟩,
⟨157,1,0,1,7724791903728743869379,7675745275342414098076⟩]⟩
set_option maxRecDepth 8192 in
private def localPack1 : LocalPack := ⟨158,155,[
⟨158,5,0,0,0,0⟩,
⟨163,1,0,1,7439566983303487577261,7394064760003062298832⟩,
⟨164,3,0,0,0,0⟩,
⟨167,1,0,1,7260837559616823144101,7217489017395328316572⟩,
⟨168,5,0,0,0,0⟩,
⟨173,1,0,1,7008285247926155371129,6967891448713795839801⟩,
⟨174,5,0,0,0,0⟩,
⟨179,1,0,1,6772711380866300593638,6734980202522867649373⟩,
⟨180,1,0,0,0,0⟩,
⟨181,1,0,1,6697667101403696039749,6660765167070932585851⟩,
⟨182,9,1,0,0,0⟩,
⟨191,1,0,1,6346081867105185395016,6312942907395468440954⟩,
⟨192,1,0,0,0,0⟩,
⟨193,1,0,1,6280148250900866340966,6247692559539140636324⟩,
⟨194,3,0,0,0,0⟩,
⟨197,1,0,1,6152307525395531645711,6121156467774610463151⟩,
⟨198,1,0,0,0,0⟩,
⟨199,1,0,1,6090319276715644335761,6059791232380879095899⟩,
⟨200,11,1,0,0,0⟩,
⟨211,1,0,1,5743126333601382113394,5715971970562659353610⟩,
⟨212,11,1,0,0,0⟩,
⟨223,1,0,1,5433383616146097422809,5409073093615649733381⟩,
⟨224,3,0,0,0,0⟩,
⟨227,1,0,1,5337429507070036095011,5313968202750046740515⟩,
⟨228,1,0,0,0,0⟩,
⟨229,1,0,1,5290712250002503574717,5267658964476025695787⟩,
⟨230,3,0,0,0,0⟩,
⟨233,1,0,1,5199688960450439052849,5177420417026899784161⟩,
⟨234,5,0,0,0,0⟩,
⟨239,1,0,1,5068878787058347955129,5047714304610793992443⟩,
⟨240,1,0,0,0,0⟩,
⟨241,1,0,1,5026725826939199712759,5005911167636258211836⟩,
⟨242,9,1,0,0,0⟩,
⟨251,1,0,1,4826057585194597856387,4806868438764966163906⟩,
⟨252,5,0,0,0,0⟩,
⟨257,1,0,1,4713167059881247789124,4694863452386183967539⟩,
⟨258,5,0,0,0,0⟩,
⟨263,1,0,1,4605437263465216781085,4587959281151942871333⟩,
⟨264,5,0,0,0,0⟩,
⟨269,1,0,1,4502522223637911280036,4485815238202019189357⟩,
⟨270,1,0,0,0,0⟩,
⟨271,1,0,1,4469231779884286061401,4452770483737972952194⟩,
⟨272,5,0,0,0,0⟩,
⟨277,1,0,1,4372250044674068783388,4356494154494647299311⟩,
⟨278,3,0,0,0,0⟩,
⟨281,1,0,1,4309900534893899177960,4294590021160693491763⟩,
⟨282,1,0,0,0,0⟩,
⟨283,1,0,1,4279387900785828708368,4264293026744857337614⟩,
⟨284,9,1,0,0,0⟩,
⟨293,1,0,1,4133083750879606347047,4119001666514378082302⟩,
⟨294,13,1,0,0,0⟩,
⟨307,1,0,1,3944296548182485679634,3931469544891972083671⟩,
⟨308,3,0,0,0,0⟩,
⟨311,1,0,1,3893484265911444861228,3880985097486701416739⟩,
⟨312,1,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack2 : LocalPack := ⟨313,167,[
⟨313,1,0,1,3868565923945322065081,3856225979783421804298⟩,
⟨314,3,0,0,0,0⟩,
⟨317,1,0,1,3819674013655576049471,3807643524399346671518⟩,
⟨318,13,1,0,0,0⟩,
⟨331,1,0,1,3657872138949597123121,3646837817094338868158⟩,
⟨332,5,0,0,0,0⟩,
⟨337,1,0,1,3592649953418704505340,3582005049069149478174⟩,
⟨338,9,1,0,0,0⟩,
⟨347,1,0,1,3488965826009279512080,3478925622704516327722⟩,
⟨348,1,0,0,0,0⟩,
⟨349,1,0,1,3468943039049861438669,3459017580454688020134⟩,
⟨350,3,0,0,0,0⟩,
⟨353,1,0,1,3429579093305712169978,3419877300734409912447⟩,
⟨354,5,0,0,0,0⟩,
⟨359,1,0,1,3372180204960677288045,3362799997562190361328⟩,
⟨360,7,0,0,0,0⟩,
⟨367,1,0,1,3298571813455198047092,3289596096748722122609⟩,
⟨368,5,0,0,0,0⟩,
⟨373,1,0,1,3245440391045053681055,3236751115881303379995⟩,
⟨374,5,0,0,0,0⟩,
⟨379,1,0,1,3193993455291832123819,3185577125498915001378⟩,
⟨380,3,0,0,0,0⟩,
⟨383,1,0,1,3160592178293115968601,3152350729102352472353⟩,
⟨384,5,0,0,0,0⟩,
⟨389,1,0,1,3111779889555669977916,3103790715454216249750⟩,
⟨390,7,0,0,0,0⟩,
⟨397,1,0,1,3048994856063779285715,3041324420651865050046⟩,
⟨398,3,0,0,0,0⟩,
⟨401,1,0,1,3018542940556567585891,3011024768538330544363⟩,
⟨402,7,0,0,0,0⟩,
⟨409,1,0,1,2959428208894480369824,2952201270789810492675⟩,
⟨410,9,1,0,0,0⟩,
⟨419,1,0,1,2888713010338157327668,2881826917967618978794⟩,
⟨420,1,0,0,0,0⟩,
⟨421,1,0,1,2874973577569160554715,2868152756032221558678⟩,
⟨422,9,1,0,0,0⟩,
⟨431,1,0,1,2808191319874253460633,2801683338793143382353⟩,
⟨432,1,0,0,0,0⟩,
⟨433,1,0,1,2795205452462549851758,2788757452613932495875⟩,
⟨434,5,0,0,0,0⟩,
⟨439,1,0,1,2756958594189760443231,2750685645439537495334⟩,
⟨440,3,0,0,0,0⟩,
⟨443,1,0,1,2732036913271633044446,2725876734622536389022⟩,
⟨444,5,0,0,0,0⟩,
⟨449,1,0,1,2695487893976959220759,2689491252998305358596⟩,
⟨450,7,0,0,0,0⟩,
⟨457,1,0,1,2648250390029769921019,2642461859972733653698⟩,
⟨458,3,0,0,0,0⟩,
⟨461,1,0,1,2625247111154486083270,2619558597248218877285⟩,
⟨462,1,0,0,0,0⟩,
⟨463,1,0,1,2613894682349817939804,2608255207242156033053⟩,
⟨464,3,0,0,0,0⟩,
⟨467,1,0,1,2591481848970458737816,2585938568056441046345⟩,
⟨468,11,1,0,0,0⟩,
⟨479,1,0,1,2526491660641145355588,2521222643969648636856⟩]⟩
set_option maxRecDepth 8192 in
private def localPack3 : LocalPack := ⟨480,179,[
⟨480,7,0,0,0,0⟩,
⟨487,1,0,1,2484946033432636123491,2479848704657455523153⟩,
⟨488,3,0,0,0,0⟩,
⟨491,1,0,1,2464681423753253380674,2459666809051457248026⟩,
⟨492,7,0,0,0,0⟩,
⟨499,1,0,1,2425127833538460872550,2420272719514126567830⟩,
⟨500,3,0,0,0,0⟩,
⟨503,1,0,1,2405823320577929485868,2401045118187036678038⟩,
⟨504,5,0,0,0,0⟩,
⟨509,1,0,1,2377436006353184504051,2372769789406651939596⟩,
⟨510,11,1,0,0,0⟩,
⟨521,1,0,1,2322624767478717704998,2318171025978772057640⟩,
⟨522,1,0,0,0,0⟩,
⟨523,1,0,1,2313734332308821451296,2309314588773445884596⟩,
⟨524,17,2,0,0,0⟩,
⟨541,1,0,1,2236681155341812303574,2232550624542473757826⟩,
⟨542,5,0,0,0,0⟩,
⟨547,1,0,1,2212124715337014540141,2208084302649488101284⟩,
⟨548,9,1,0,0,0⟩,
⟨557,1,0,1,2172374025009501712277,2168477387895653697479⟩,
⟨558,5,0,0,0,0⟩,
⟨563,1,0,1,2149202023137770641174,2145387998022922850589⟩,
⟨564,5,0,0,0,0⟩,
⟨569,1,0,1,2126519140421472384845,2122785127718824624295⟩,
⟨570,1,0,0,0,0⟩,
⟨571,1,0,1,2119064205342472602971,2115356304576722406647⟩,
⟨572,5,0,0,0,0⟩,
⟨577,1,0,1,2097009753232245432126,2093378565696136213252⟩,
⟨578,9,1,0,0,0⟩,
⟨587,1,0,1,2061255093759259714624,2057746572755118367678⟩,
⟨588,5,0,0,0,0⟩,
⟨593,1,0,1,2040381614494831764120,2036943733145656539766⟩,
⟨594,5,0,0,0,0⟩,
⟨599,1,0,1,2019926651400452786836,2016557297624146979778⟩,
⟨600,1,0,0,0,0⟩,
⟨601,1,0,1,2013199165683365377246,2009852199608801800062⟩,
⟨602,5,0,0,0,0⟩,
⟨607,1,0,1,1993282924142653663161,1990001798504700540054⟩,
⟨608,5,0,0,0,0⟩,
⟨613,1,0,1,1973756878617188126141,1970539669565297553493⟩,
⟨614,3,0,0,0,0⟩,
⟨617,1,0,1,1960950664524976308366,1957775034529283440508⟩,
⟨618,1,0,0,0,0⟩,
⟨619,1,0,1,1954609673351939496402,1951454531264967286624⟩,
⟨620,11,1,0,0,0⟩,
⟨631,1,0,1,1917408521869955757952,1914372244239162988063⟩,
⟨632,9,1,0,0,0⟩,
⟨641,1,0,1,1887472389051443151235,1884530108218901266385⟩,
⟨642,1,0,0,0,0⟩,
⟨643,1,0,1,1881596986242755338354,1878672980424339698853⟩,
⟨644,3,0,0,0,0⟩,
⟨647,1,0,1,1869955236891574995599,1867067273986819826776⟩,
⟨648,5,0,0,0,0⟩,
⟨653,1,0,1,1852760239445119908396,1849925104077004161998⟩,
⟨654,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack4 : LocalPack := ⟨659,195,[
⟨659,1,0,1,1835878590653822277937,1833094846461727161203⟩,
⟨660,1,0,0,0,0⟩,
⟨661,1,0,1,1830319531477171026239,1827552607472426096882⟩,
⟨662,11,1,0,0,0⟩,
⟨673,1,0,1,1797659542562036639127,1794990410856667866213⟩,
⟨674,3,0,0,0,0⟩,
⟨677,1,0,1,1787030361783461449591,1784392677634177456213⟩,
⟨678,5,0,0,0,0⟩,
⟨683,1,0,1,1771320199110729257927,1768728654368222010422⟩,
⟨684,7,0,0,0,0⟩,
⟨691,1,0,1,1750798017249213078897,1748266132031670014713⟩,
⟨692,9,1,0,0,0⟩,
⟨701,1,0,1,1725804460986326563794,1723344296986462814413⟩,
⟨702,7,0,0,0,0⟩,
⟨709,1,0,1,1706317601003077504388,1703912642347201599386⟩,
⟨710,9,1,0,0,0⟩,
⟨719,1,0,1,1682569262022305104964,1680230735539885256364⟩,
⟨720,7,0,0,0,0⟩,
⟨727,1,0,1,1664041308312260201358,1661753965586910499646⟩,
⟨728,5,0,0,0,0⟩,
⟨733,1,0,1,1650410931569574031532,1648160881885624015559⟩,
⟨734,5,0,0,0,0⟩,
⟨739,1,0,1,1637002037015793489588,1634788375709149686689⟩,
⟨740,3,0,0,0,0⟩,
⟨743,1,0,1,1628183168149842757459,1625993277552159836944⟩,
⟨744,7,0,0,0,0⟩,
⟨751,1,0,1,1610827446337423928272,1608683962741904162095⟩,
⟨752,5,0,0,0,0⟩,
⟨757,1,0,1,1598051547455770669295,1595941907836061454523⟩,
⟨758,3,0,0,0,0⟩,
⟨761,1,0,1,1589646277190494775950,1587558756856445248155⟩,
⟨762,7,0,0,0,0⟩,
⟨769,1,0,1,1573098230573422751423,1571053917807157643666⟩,
⟨770,3,0,0,0,0⟩,
⟨773,1,0,1,1564952735836522186249,1562929525530043229448⟩,
⟨774,13,1,0,0,0⟩,
⟨787,1,0,1,1537095972634602275804,1535144104207946913462⟩,
⟨788,9,1,0,0,0⟩,
⟨797,1,0,1,1517797838560366137939,1515894643279423142283⟩,
⟨798,11,1,0,0,0⟩,
⟨809,1,0,1,1495270221069185898298,1493423067762685759075⟩,
⟨810,1,0,0,0,0⟩,
⟨811,1,0,1,1491580472516667642603,1489742418480622145987⟩,
⟨812,9,1,0,0,0⟩,
⟨821,1,0,1,1473401546933975383491,1471607996220606007442⟩,
⟨822,1,0,0,0,0⟩,
⟨823,1,0,1,1469818806726390372699,1468033962563454886049⟩,
⟨824,3,0,0,0,0⟩,
⟨827,1,0,1,1462705344336978742077,1460937724155022814592⟩,
⟨828,1,0,0,0,0⟩,
⟨829,1,0,1,1459174371011875636296,1457415269475201295246⟩,
⟨830,9,1,0,0,0⟩,
⟨839,1,0,1,1441772168042300350575,1440054749925318628220⟩,
⟨840,13,1,0,0,0⟩,
⟨853,1,0,1,1418094965672552089535,1416433459767089441053⟩]⟩
set_option maxRecDepth 8192 in
private def localPack5 : LocalPack := ⟨854,185,[
⟨854,3,0,0,0,0⟩,
⟨857,1,0,1,1411472220600238930217,1409826188482786425459⟩,
⟨858,1,0,0,0,0⟩,
⟨859,1,0,1,1408183991036682652221,1406545614877379331145⟩,
⟨860,3,0,0,0,0⟩,
⟨863,1,0,1,1401653281205888821802,1400030057587254560551⟩,
⟨864,13,1,0,0,0⟩,
⟨877,1,0,1,1379265203363868303241,1377693390825892139989⟩,
⟨878,3,0,0,0,0⟩,
⟨881,1,0,1,1372999374854841714721,1371441802909844776065⟩,
⟨882,1,0,0,0,0⟩,
⟨883,1,0,1,1369887760874072883781,1368337236761411487728⟩,
⟨884,3,0,0,0,0⟩,
⟨887,1,0,1,1363706652912188155037,1362170081710348233985⟩,
⟨888,19,2,0,0,0⟩,
⟨907,1,0,1,1333619351585751284611,1332149798283685119002⟩,
⟨908,3,0,0,0,0⟩,
⟨911,1,0,1,1327760506466400908394,1326303829809281611495⟩,
⟨912,7,0,0,0,0⟩,
⟨919,1,0,1,1316195905312989805575,1314764479358762997176⟩,
⟨920,9,1,0,0,0⟩,
⟨929,1,0,1,1302020394692096228499,1300619619387096330544⟩,
⟨930,7,0,0,0,0⟩,
⟨937,1,0,1,1290897954600800539964,1289520996521308212083⟩,
⟨938,3,0,0,0,0⟩,
⟨941,1,0,1,1285407691130928644967,1284042414516011932896⟩,
⟨942,5,0,0,0,0⟩,
⟨947,1,0,1,1277259304880331592594,1275911273701306466899⟩,
⟨948,5,0,0,0,0⟩,
⟨953,1,0,1,1269213575492855539587,1267882465048926913822⟩,
⟨954,13,1,0,0,0⟩,
⟨967,1,0,1,1250828688529012750269,1249535842109005719500⟩,
⟨968,3,0,0,0,0⟩,
⟨971,1,0,1,1245673288589497697829,1244391071905323924529⟩,
⟨972,5,0,0,0,0⟩,
⟨977,1,0,1,1238019380712461564691,1236752864500934365926⟩,
⟨978,5,0,0,0,0⟩,
⟨983,1,0,1,1230458955704085158874,1229207853347372089153⟩,
⟨984,7,0,0,0,0⟩,
⟨991,1,0,1,1220520870570642870485,1219289886125259082059⟩,
⟨992,5,0,0,0,0⟩,
⟨997,1,0,1,1213172023148408648100,1211955810390052224450⟩,
⟨998,11,1,0,0,0⟩,
⟨1009,1,0,1,1198736657082209738857,1197549201061183183125⟩,
⟨1010,3,0,0,0,0⟩,
⟨1013,1,0,1,1194000906554385300927,1192822809760715718547⟩,
⟨1014,5,0,0,0,0⟩,
⟨1019,1,0,1,1186967026737246136549,1185802762669405803048⟩,
⟨1020,1,0,0,0,0⟩,
⟨1021,1,0,1,1184640780354329025094,1183481073090830799647⟩,
⟨1022,9,1,0,0,0⟩,
⟨1031,1,0,1,1173144992220500533778,1172007672612091078922⟩,
⟨1032,1,0,0,0,0⟩,
⟨1033,1,0,1,1170872556044602457318,1169739636123138850831⟩,
⟨1034,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack6 : LocalPack := ⟨1039,193,[
⟨1039,1,0,1,1164107764109032612256,1162987891147273464908⟩,
⟨1040,9,1,0,0,0⟩,
⟨1049,1,0,1,1153005160947919948949,1151906537474362173962⟩,
⟨1050,1,0,0,0,0⟩,
⟨1051,1,0,1,1150810005621409213842,1149715559421525444331⟩,
⟨1052,9,1,0,0,0⟩,
⟨1061,1,0,1,1139958424508961925745,1138884511561996219183⟩,
⟨1062,1,0,0,0,0⟩,
⟨1063,1,0,1,1137812620098672887202,1136742744416638646356⟩,
⟨1064,5,0,0,0,0⟩,
⟨1069,1,0,1,1131423404637738846500,1130365505086945214483⟩,
⟨1070,17,2,0,0,0⟩,
⟨1087,1,0,1,1112679157805687451256,1111656004412875522590⟩,
⟨1088,3,0,0,0,0⟩,
⟨1091,1,0,1,1108597803146223706639,1107582138502793271306⟩,
⟨1092,1,0,0,0,0⟩,
⟨1093,1,0,1,1106568333200060986400,1105556382136953553741⟩,
⟨1094,3,0,0,0,0⟩,
⟨1097,1,0,1,1102531603653775982385,1101527018910012996881⟩,
⟨1098,5,0,0,0,0⟩,
⟨1103,1,0,1,1096531430836125205635,1095537745669849696923⟩,
⟨1104,5,0,0,0,0⟩,
⟨1109,1,0,1,1090596212541289960583,1089613250522122492053⟩,
⟨1110,7,0,0,0,0⟩,
⟨1117,1,0,1,1082781818568122716647,1081812886162626718334⟩,
⟨1118,5,0,0,0,0⟩,
⟨1123,1,0,1,1076994119883878343905,1076035513509020672764⟩,
⟨1124,5,0,0,0,0⟩,
⟨1129,1,0,1,1071267965194244601729,1070319520656655617868⟩,
⟨1130,21,2,0,0,0⟩,
⟨1151,1,0,1,1050783047131890923187,1049870512890233642278⟩,
⟨1152,1,0,0,0,0⟩,
⟨1153,1,0,1,1048959562222395989545,1048050191009849442581⟩,
⟨1154,9,1,0,0,0⟩,
⟨1163,1,0,1,1039936253042610326047,1039042452972880264875⟩,
⟨1164,7,0,0,0,0⟩,
⟨1171,1,0,1,1032828614392567706974,1031946985079828852809⟩,
⟨1172,9,1,0,0,0⟩,
⟨1181,1,0,1,1024079535710293779250,1023212773409802274822⟩,
⟨1182,5,0,0,0,0⟩,
⟨1187,1,0,1,1018900877519352155948,1018042855626304383819⟩,
⟨1188,5,0,0,0,0⟩,
⟨1193,1,0,1,1013774331621300882529,1012924918592153352136⟩,
⟨1194,7,0,0,0,0⟩,
⟨1201,1,0,1,1007018650160230719353,1006180515523134657892⟩,
⟨1202,11,1,0,0,0⟩,
⟨1213,1,0,1,997052278878814104724,996230645263839558436⟩,
⟨1214,3,0,0,0,0⟩,
⟨1217,1,0,1,993773849314146923548,992957607867660319201⟩,
⟨1218,5,0,0,0,0⟩,
⟨1223,1,0,1,988896431103532532846,988088178924333785074⟩,
⟨1224,5,0,0,0,0⟩,
⟨1229,1,0,1,984066655569572930759,983266275932232252106⟩,
⟨1230,1,0,0,0,0⟩,
⟨1231,1,0,1,982467197196589419791,981669416193577481016⟩]⟩
set_option maxRecDepth 8192 in
private def localPack7 : LocalPack := ⟨1232,219,[
⟨1232,5,0,0,0,0⟩,
⟨1237,1,0,1,977699866968259346439,976909806383680149963⟩,
⟨1238,11,1,0,0,0⟩,
⟨1249,1,0,1,968302670601282014205,967527718401193186943⟩,
⟨1250,9,1,0,0,0⟩,
⟨1259,1,0,1,960608568313602244203,959845877825885898393⟩,
⟨1260,17,2,0,0,0⟩,
⟨1277,1,0,1,947062970185221170237,946321629232625648015⟩,
⟨1278,1,0,0,0,0⟩,
⟨1279,1,0,1,945581447984474505278,944842423721647740184⟩,
⟨1280,3,0,0,0,0⟩,
⟨1283,1,0,1,942632265781124017205,941897842437777249181⟩,
⟨1284,5,0,0,0,0⟩,
⟨1289,1,0,1,938242825219396221717,937515223110596080119⟩,
⟨1290,1,0,0,0,0⟩,
⟨1291,1,0,1,936788748630185103760,936063399158816916850⟩,
⟨1292,5,0,0,0,0⟩,
⟨1297,1,0,1,932453435826184735318,931734781854566672054⟩,
⟨1298,3,0,0,0,0⟩,
⟨1301,1,0,1,929585451119209942249,928871209442207800077⟩,
⟨1302,1,0,0,0,0⟩,
⟨1303,1,0,1,928158064489631508068,927446013737373721559⟩,
⟨1304,3,0,0,0,0⟩,
⟨1307,1,0,1,925316401557355650518,924608702519648511481⟩,
⟨1308,11,1,0,0,0⟩,
⟨1319,1,0,1,916894863530725159957,916199982931002001246⟩,
⟨1320,1,0,0,0,0⟩,
⟨1321,1,0,1,915506154782167785926,914813376695003240313⟩,
⟨1322,5,0,0,0,0⟩,
⟨1327,1,0,1,911365154065871789968,910678626577893339017⟩,
⟨1328,33,3,0,0,0⟩,
⟨1361,1,0,1,888589396576626667497,887936741801378723883⟩,
⟨1362,5,0,0,0,0⟩,
⟨1367,1,0,1,884687796242655181522,884040858125566828901⟩,
⟨1368,5,0,0,0,0⟩,
⟨1373,1,0,1,880820308265877549434,880179012025533903086⟩,
⟨1374,7,0,0,0,0⟩,
⟨1381,1,0,1,875715952536672319144,875082064712540759752⟩,
⟨1382,17,2,0,0,0⟩,
⟨1399,1,0,1,864444670092856881312,863826988961253524642⟩,
⟨1400,9,1,0,0,0⟩,
⟨1409,1,0,1,858307327224733446524,857698382634981693692⟩,
⟨1410,13,1,0,0,0⟩,
⟨1423,1,0,1,849860013638939903232,849262992154174068909⟩,
⟨1424,3,0,0,0,0⟩,
⟨1427,1,0,1,847476949963247617938,846883270790356479071⟩,
⟨1428,1,0,0,0,0⟩,
⟨1429,1,0,1,846290422809968910517,845698404277714210703⟩,
⟨1430,3,0,0,0,0⟩,
⟨1433,1,0,1,843927307999102970074,843338589912970686856⟩,
⟨1434,5,0,0,0,0⟩,
⟨1439,1,0,1,840407277233246500596,839823458306638755769⟩,
⟨1440,7,0,0,0,0⟩,
⟨1447,1,0,1,835759327869337145643,835181946595159181347⟩,
⟨1448,3,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack8 : LocalPack := ⟨1451,171,[
⟨1451,1,0,1,833454579453848828650,832880377149054728000⟩,
⟨1452,1,0,0,0,0⟩,
⟨1453,1,0,1,832306965484360981660,831734342827899219698⟩,
⟨1454,5,0,0,0,0⟩,
⟨1459,1,0,1,828883007866960213007,828315085240894605036⟩,
⟨1460,11,1,0,0,0⟩,
⟨1471,1,0,1,822118916153801132380,821560221638371436572⟩,
⟨1472,9,1,0,0,0⟩,
⟨1481,1,0,1,816565934195821941373,816014759038060757055⟩,
⟨1482,1,0,0,0,0⟩,
⟨1483,1,0,1,815464327455639201188,814914637944865762412⟩,
⟨1484,3,0,0,0,0⟩,
⟨1487,1,0,1,813270006866212952156,812723270685946884789⟩,
⟨1488,1,0,0,0,0⟩,
⟨1489,1,0,1,812177269119375138322,811632000686913010228⟩,
⟨1490,3,0,0,0,0⟩,
⟨1493,1,0,1,810000579457818114157,809458228845162243523⟩,
⟨1494,5,0,0,0,0⟩,
⟨1499,1,0,1,806757333653217946549,806219316051702215186⟩,
⟨1500,11,1,0,0,0⟩,
⟨1511,1,0,1,800348138874103303442,799818632954632715489⟩,
⟨1512,11,1,0,0,0⟩,
⟨1523,1,0,1,794039975747810343716,793518781108634904439⟩,
⟨1524,7,0,0,0,0⟩,
⟨1531,1,0,1,789889488809460129167,789373726782064766697⟩,
⟨1532,11,1,0,0,0⟩,
⟨1543,1,0,1,783744481008952679407,783236710010665872435⟩,
⟨1544,5,0,0,0,0⟩,
⟨1549,1,0,1,780707692366045259746,780203847418269910580⟩,
⟨1550,3,0,0,0,0⟩,
⟨1553,1,0,1,778696207029051029057,778194954205862684503⟩,
⟨1554,5,0,0,0,0⟩,
⟨1559,1,0,1,775698338845934479854,775200936863234085330⟩,
⟨1560,7,0,0,0,0⟩,
⟨1567,1,0,1,771736904352909732746,771244568176375146701⟩,
⟨1568,3,0,0,0,0⟩,
⟨1571,1,0,1,769771321528158298314,769281489282854930838⟩,
⟨1572,7,0,0,0,0⟩,
⟨1579,1,0,1,765870041208112092204,765385159858071995637⟩,
⟨1580,3,0,0,0,0⟩,
⟨1583,1,0,1,763934192633722446351,763451758630926773192⟩,
⟨1584,13,1,0,0,0⟩,
⟨1597,1,0,1,757235113774144516052,756761101152396021775⟩,
⟨1598,3,0,0,0,0⟩,
⟨1601,1,0,1,755342617271540997958,754870970274119358679⟩,
⟨1602,5,0,0,0,0⟩,
⟨1607,1,0,1,752521542888191621580,752053411260546522643⟩,
⟨1608,1,0,0,0,0⟩,
⟨1609,1,0,1,751585861705233294823,751118893137308029749⟩,
⟨1610,3,0,0,0,0⟩,
⟨1613,1,0,1,749721462548790939706,749256807134746744744⟩,
⟨1614,5,0,0,0,0⟩,
⟨1619,1,0,1,746942142769965808931,746480924992719950144⟩,
⟨1620,1,0,0,0,0⟩,
⟨1621,1,0,1,746020276444503627211,745560196072164015392⟩]⟩
set_option maxRecDepth 8192 in
private def localPack9 : LocalPack := ⟨1622,245,[
⟨1622,5,0,0,0,0⟩,
⟨1627,1,0,1,743268280169566766004,742811586881116793305⟩,
⟨1628,9,1,0,0,0⟩,
⟨1637,1,0,1,738726463325282307202,738275332632606934980⟩,
⟨1638,19,2,0,0,0⟩,
⟨1657,1,0,1,729807338562604511379,729367032449271124916⟩,
⟨1658,5,0,0,0,0⟩,
⟨1663,1,0,1,727173447256798140674,726736312606322246712⟩,
⟨1664,3,0,0,0,0⟩,
⟨1667,1,0,1,725428056339430162307,724993016999199475749⟩,
⟨1668,1,0,0,0,0⟩,
⟨1669,1,0,1,724558499132602977594,724124501802581015349⟩,
⟨1670,23,2,0,0,0⟩,
⟨1693,1,0,1,714284109177970245239,713862329342895009634⟩,
⟨1694,3,0,0,0,0⟩,
⟨1697,1,0,1,712599973249671160166,712180179426708750921⟩,
⟨1698,1,0,0,0,0⟩,
⟨1699,1,0,1,711760879915032020058,711342073842070194801⟩,
⟨1700,9,1,0,0,0⟩,
⟨1709,1,0,1,707594880964639308273,707180961736016170279⟩,
⟨1710,11,1,0,0,0⟩,
⟨1721,1,0,1,702659606886557414139,702251439795988343772⟩,
⟨1722,1,0,0,0,0⟩,
⟨1723,1,0,1,701843746629512139851,701436526562195562869⟩,
⟨1724,9,1,0,0,0⟩,
⟨1733,1,0,1,697792700247326040948,697390166218505752672⟩,
⟨1734,7,0,0,0,0⟩,
⟨1741,1,0,1,694585379414338915407,694186536223069452210⟩,
⟨1742,5,0,0,0,0⟩,
⟨1747,1,0,1,692199171281162918954,691803063007016683780⟩,
⟨1748,5,0,0,0,0⟩,
⟨1753,1,0,1,689829302377622861861,689435900986245441380⟩,
⟨1754,5,0,0,0,0⟩,
⟨1759,1,0,1,687475605455401818736,687084883294289772782⟩,
⟨1760,17,2,0,0,0⟩,
⟨1777,1,0,1,680509907985632205177,680127061322401139149⟩,
⟨1778,5,0,0,0,0⟩,
⟨1783,1,0,1,678219271428855908637,677838997076753210286⟩,
⟨1784,3,0,0,0,0⟩,
⟨1787,1,0,1,676700728340390901798,676322154486601513239⟩,
⟨1788,1,0,0,0,0⟩,
⟨1789,1,0,1,675944003975147482529,675566276096318198663⟩,
⟨1790,11,1,0,0,0⟩,
⟨1801,1,0,1,671438961783468242687,671066250711431276744⟩,
⟨1802,9,1,0,0,0⟩,
⟨1811,1,0,1,667730378541171303965,667361772185960657648⟩,
⟨1812,11,1,0,0,0⟩,
⟨1823,1,0,1,663333799695689093376,662970030113592518120⟩,
⟨1824,7,0,0,0,0⟩,
⟨1831,1,0,1,660434771745893534144,660074173982000939770⟩,
⟨1832,15,1,0,0,0⟩,
⟨1847,1,0,1,654712076448451276091,654357699123186759152⟩,
⟨1848,13,1,0,0,0⟩,
⟨1861,1,0,1,649785460209114628195,649436394675152455888⟩,
⟨1862,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack10 : LocalPack := ⟨1867,203,[
⟨1867,1,0,1,647696677488476776189,647349851941783594205⟩,
⟨1868,3,0,0,0,0⟩,
⟨1871,1,0,1,646311600325418602339,645966256146370614578⟩,
⟨1872,1,0,0,0,0⟩,
⟨1873,1,0,1,645621280826285173765,645276673774515366199⟩,
⟨1874,3,0,0,0,0⟩,
⟨1877,1,0,1,644245056341516201015,643901916481697112017⟩,
⟨1878,1,0,0,0,0⟩,
⟨1879,1,0,1,643559141955797791194,643216732180683435241⟩,
⟨1880,9,1,0,0,0⟩,
⟨1889,1,0,1,640151362384123533810,639812568315705453907⟩,
⟨1890,11,1,0,0,0⟩,
⟨1901,1,0,1,636109364644474178189,635774834329473492099⟩,
⟨1902,5,0,0,0,0⟩,
⟨1907,1,0,1,634107446803849358078,633775018245077555745⟩,
⟨1908,5,0,0,0,0⟩,
⟨1913,1,0,1,632118090017203436812,631787743469621491918⟩,
⟨1914,17,2,0,0,0⟩,
⟨1931,1,0,1,626224214787189136813,625899998249383977049⟩,
⟨1932,1,0,0,0,0⟩,
⟨1933,1,0,1,625576117252649472108,625252571276363278161⟩,
⟨1934,15,1,0,0,0⟩,
⟨1949,1,0,1,620439233333096361200,620120977749332120617⟩,
⟨1950,1,0,0,0,0⟩,
⟨1951,1,0,1,619803048497897732226,619485445077129309111⟩,
⟨1952,21,2,0,0,0⟩,
⟨1973,1,0,1,612890162488086250478,612579602473532285097⟩,
⟨1974,5,0,0,0,0⟩,
⟨1979,1,0,1,611031511423270797404,610722831687266985844⟩,
⟨1980,7,0,0,0,0⟩,
⟨1987,1,0,1,608570775305345562224,608264576160193921497⟩,
⟨1988,5,0,0,0,0⟩,
⟨1993,1,0,1,606738190710437760722,606433832437970887378⟩,
⟨1994,3,0,0,0,0⟩,
⟨1997,1,0,1,605522586971684186929,605219446740259245003⟩,
⟨1998,1,0,0,0,0⟩,
⟨1999,1,0,1,604916609876610544422,604614075925572591476⟩,
⟨2000,3,0,0,0,0⟩,
⟨2003,1,0,1,603708287010106200271,603406960176024309508⟩,
⟨2004,7,0,0,0,0⟩,
⟨2011,1,0,1,601306065425615634226,601007131252013577774⟩,
⟨2012,5,0,0,0,0⟩,
⟨2017,1,0,1,599516907706473136117,599219749375736602740⟩,
⟨2018,9,1,0,0,0⟩,
⟨2027,1,0,1,596558521661086329790,596264288099629388757⟩,
⟨2028,1,0,0,0,0⟩,
⟨2029,1,0,1,595970344637831646394,595676690846868738037⟩,
⟨2030,9,1,0,0,0⟩,
⟨2039,1,0,1,593046771576268112689,592755991093137690360⟩,
⟨2040,13,1,0,0,0⟩,
⟨2053,1,0,1,589001629002982605844,588714800830453620281⟩,
⟨2054,9,1,0,0,0⟩,
⟨2063,1,0,1,586145863416868215280,585861809195222863642⟩,
⟨2064,5,0,0,0,0⟩,
⟨2069,1,0,1,584445657800386560505,584163248677144408865⟩]⟩
set_option maxRecDepth 8192 in
private def localPack11 : LocalPack := ⟨2070,217,[
⟨2070,11,1,0,0,0⟩,
⟨2081,1,0,1,581074666132790045231,580795504620183389684⟩,
⟨2082,1,0,0,0,0⟩,
⟨2083,1,0,1,580516611209885216217,580237985515859053865⟩,
⟨2084,3,0,0,0,0⟩,
⟨2087,1,0,1,579403710882148901819,579126152207634969943⟩,
⟨2088,1,0,0,0,0⟩,
⟨2089,1,0,1,578848859330286879518,578571831868486272823⟩,
⟨2090,9,1,0,0,0⟩,
⟨2099,1,0,1,576090465804957378074,575816071669404795888⟩,
⟨2100,11,1,0,0,0⟩,
⟨2111,1,0,1,572814898001559405763,572543614591936010351⟩,
⟨2112,1,0,0,0,0⟩,
⟨2113,1,0,1,572272588018691150339,572001817917259321515⟩,
⟨2114,15,1,0,0,0⟩,
⟨2129,1,0,1,567970797205247301107,567704081629720269108⟩,
⟨2130,1,0,0,0,0⟩,
⟨2131,1,0,1,567437616432592884191,567171401261467654404⟩,
⟨2132,5,0,0,0,0⟩,
⟨2137,1,0,1,565844063508145235458,565579341129593611041⟩,
⟨2138,3,0,0,0,0⟩,
⟨2141,1,0,1,564786658071825279185,564522923923516955271⟩,
⟨2142,1,0,0,0,0⟩,
⟨2143,1,0,1,564259435968125951015,563996193861085527164⟩,
⟨2144,9,1,0,0,0⟩,
⟨2153,1,0,1,561638021536939260246,561377219102889567783⟩,
⟨2154,7,0,0,0,0⟩,
⟨2161,1,0,1,559558362044680958424,559299487012522566477⟩,
⟨2162,17,2,0,0,0⟩,
⟨2179,1,0,1,554934973992355440308,554680358257798282751⟩,
⟨2180,23,2,0,0,0⟩,
⟨2203,1,0,1,548888009254139555839,548638910988607664213⟩,
⟨2204,3,0,0,0,0⟩,
⟨2207,1,0,1,547892970907325851432,547644774762523845492⟩,
⟨2208,5,0,0,0,0⟩,
⟨2213,1,0,1,546407159410140916341,546160307285450966344⟩,
⟨2214,7,0,0,0,0⟩,
⟨2221,1,0,1,544438567911241056366,544193490897375590147⟩,
⟨2222,15,1,0,0,0⟩,
⟨2237,1,0,1,540543635034925087037,540302051279379159036⟩,
⟨2238,1,0,0,0,0⟩,
⟨2239,1,0,1,540060683368164349440,539819531012138869265⟩,
⟨2240,3,0,0,0,0⟩,
⟨2243,1,0,1,539097364391516751278,538857071375137634050⟩,
⟨2244,7,0,0,0,0⟩,
⟨2251,1,0,1,537180999558232282714,536942411498172957063⟩,
⟨2252,15,1,0,0,0⟩,
⟨2267,1,0,1,533388854721357071813,533153622583753854365⟩,
⟨2268,1,0,0,0,0⟩,
⟨2269,1,0,1,532918597836187256682,532683780204513128000⟩,
⟨2270,3,0,0,0,0⟩,
⟨2273,1,0,1,531980567270642178345,531746575370739829417⟩,
⟨2274,7,0,0,0,0⟩,
⟨2281,1,0,1,530114377981103638183,529882024531636813881⟩,
⟨2282,5,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack12 : LocalPack := ⟨2287,191,[
⟨2287,1,0,1,528723305875519777723,528492169996735207790⟩,
⟨2288,5,0,0,0,0⟩,
⟨2293,1,0,1,527339515281850051035,527109587428353581362⟩,
⟨2294,3,0,0,0,0⟩,
⟨2297,1,0,1,526421005319800981564,526191877562697631156⟩,
⟨2298,11,1,0,0,0⟩,
⟨2309,1,0,1,523684573757350992396,523457821390983970567⟩,
⟨2310,1,0,0,0,0⟩,
⟨2311,1,0,1,523231265304536438488,523004905243264811801⟩,
⟨2312,21,2,0,0,0⟩,
⟨2333,1,0,1,518296179263374282952,518074068187680810161⟩,
⟨2334,5,0,0,0,0⟩,
⟨2339,1,0,1,516966362213778723859,516745389194774950628⟩,
⟨2340,1,0,0,0,0⟩,
⟨2341,1,0,1,516524605001260682003,516304009391307024971⟩,
⟨2342,5,0,0,0,0⟩,
⟨2347,1,0,1,515203851656305226658,514984382490281204928⟩,
⟨2348,3,0,0,0,0⟩,
⟨2351,1,0,1,514327095447478903093,514108372457492447477⟩,
⟨2352,5,0,0,0,0⟩,
⟨2357,1,0,1,513017542014241884414,512799931173350346594⟩,
⟨2358,13,1,0,0,0⟩,
⟨2371,1,0,1,509987697761191282139,509772649178910961587⟩,
⟨2372,5,0,0,0,0⟩,
⟨2377,1,0,1,508700120956234133755,508486156650888754028⟩,
⟨2378,3,0,0,0,0⟩,
⟨2381,1,0,1,507845342319930341678,507632096316467459949⟩,
⟨2382,1,0,0,0,0⟩,
⟨2383,1,0,1,507419029323298688410,507206141115112126970⟩,
⟨2384,5,0,0,0,0⟩,
⟨2389,1,0,1,506144373989408920523,505932553780676182932⟩,
⟨2390,3,0,0,0,0⟩,
⟨2393,1,0,1,505298155575634048358,505087042907875902580⟩,
⟨2394,5,0,0,0,0⟩,
⟨2399,1,0,1,504034120127896262431,503824062143015521574⟩,
⟨2400,11,1,0,0,0⟩,
⟨2411,1,0,1,501524927173961707806,501316954981736709690⟩,
⟨2412,5,0,0,0,0⟩,
⟨2417,1,0,1,500279675922550170554,500072734995893553925⟩,
⟨2418,5,0,0,0,0⟩,
⟨2423,1,0,1,499040593098653637748,498834675785980756090⟩,
⟨2424,13,1,0,0,0⟩,
⟨2437,1,0,1,496173132191576229451,495969573977786304141⟩,
⟨2438,3,0,0,0,0⟩,
⟨2441,1,0,1,495359900237325402455,495157008607552571610⟩,
⟨2442,5,0,0,0,0⟩,
⟨2447,1,0,1,494145038400297982734,493943140524035802340⟩,
⟨2448,11,1,0,0,0⟩,
⟨2459,1,0,1,491733104040031775469,491533171892200476637⟩,
⟨2460,7,0,0,0,0⟩,
⟨2467,1,0,1,490138186164391149375,489939548596170668864⟩,
⟨2468,5,0,0,0,0⟩,
⟨2473,1,0,1,488948770917774302136,488751096050485044303⟩,
⟨2474,3,0,0,0,0⟩,
⟨2477,1,0,1,488159029291744367741,487961992342178469407⟩]⟩
set_option maxRecDepth 8192 in
private def localPack13 : LocalPack := ⟨2478,233,[
⟨2478,25,2,0,0,0⟩,
⟨2503,1,0,1,483087247033546756842,482894282280248396313⟩,
⟨2504,17,2,0,0,0⟩,
⟨2521,1,0,1,479637308261259684902,479447089216708070947⟩,
⟨2522,9,1,0,0,0⟩,
⟨2531,1,0,1,477741883164362278813,477553164264266870539⟩,
⟨2532,7,0,0,0,0⟩,
⟨2539,1,0,1,476236295153993402150,476048763629101077429⟩,
⟨2540,3,0,0,0,0⟩,
⟨2543,1,0,1,475487054159000629844,475300112123847860827⟩,
⟨2544,5,0,0,0,0⟩,
⟨2549,1,0,1,474367602560707428600,474181539562187538750⟩,
⟨2550,1,0,0,0,0⟩,
⟨2551,1,0,1,473995622466828341637,473809851103079962866⟩,
⟨2552,5,0,0,0,0⟩,
⟨2557,1,0,1,472883174273043697326,472698273711430807951⟩,
⟨2558,21,2,0,0,0⟩,
⟨2579,1,0,1,468848491280637593746,468666731829958486373⟩,
⟨2580,11,1,0,0,0⟩,
⟨2591,1,0,1,466676639500894445520,466496559759013463277⟩,
⟨2592,1,0,0,0,0⟩,
⟨2593,1,0,1,466316618940757230821,466136816885427504496⟩,
⟨2594,15,1,0,0,0⟩,
⟨2609,1,0,1,463456329085909420774,463278725583157369911⟩,
⟨2610,7,0,0,0,0⟩,
⟨2617,1,0,1,462039302247351070220,461862782929876690808⟩,
⟨2618,3,0,0,0,0⟩,
⟨2621,1,0,1,461334033308644881493,461158052364719994693⟩,
⟨2622,11,1,0,0,0⟩,
⟨2633,1,0,1,459231086097572273726,459056705578439670079⟩,
⟨2634,13,1,0,0,0⟩,
⟨2647,1,0,1,456801750991294828268,456629210193615804067⟩,
⟨2648,9,1,0,0,0⟩,
⟨2657,1,0,1,455082188552747592092,454910944075120323368⟩,
⟨2658,1,0,0,0,0⟩,
⟨2659,1,0,1,454739828425391258075,454568841458238451168⟩,
⟨2660,3,0,0,0,0⟩,
⟨2663,1,0,1,454056651202292991300,453886177516589379866⟩,
⟨2664,7,0,0,0,0⟩,
⟨2671,1,0,1,452696436525402046975,452526982493173300108⟩,
⟨2672,5,0,0,0,0⟩,
⟨2677,1,0,1,451681611686090659072,451512916402359996831⟩,
⟨2678,5,0,0,0,0⟩,
⟨2683,1,0,1,450671326603907240103,450503384983994305447⟩,
⟨2684,3,0,0,0,0⟩,
⟨2687,1,0,1,450000310282271069709,449832868302487552493⟩,
⟨2688,1,0,0,0,0⟩,
⟨2689,1,0,1,449665550884344784458,449498357888900605540⟩,
⟨2690,3,0,0,0,0⟩,
⟨2693,1,0,1,448997524052434207222,448830827362488374410⟩,
⟨2694,5,0,0,0,0⟩,
⟨2699,1,0,1,447999197127830656757,447833240762809042863⟩,
⟨2700,7,0,0,0,0⟩,
⟨2707,1,0,1,446674979999181476653,446510003086842932664⟩,
⟨2708,3,0,0,0,0⟩]⟩
set_option maxRecDepth 8192 in
private def localPack14 : LocalPack := ⟨2711,207,[
⟨2711,1,0,1,446015802740166901275,445851312305775347289⟩,
⟨2712,1,0,0,0,0⟩,
⟨2713,1,0,1,445686943154657513273,445522695152724643873⟩,
⟨2714,5,0,0,0,0⟩,
⟨2719,1,0,1,444703267701539200226,444539743789891812008⟩,
⟨2720,9,1,0,0,0⟩,
⟨2729,1,0,1,443073422447093403476,442911094756175344984⟩,
⟨2730,1,0,0,0,0⟩,
⟨2731,1,0,1,442748885964870077687,442586795942590431779⟩,
⟨2732,9,1,0,0,0⟩,
⟨2741,1,0,1,441133308895692262976,440972399423257536506⟩,
⟨2742,7,0,0,0,0⟩,
⟨2749,1,0,1,439849311606574682584,439689337312591953465⟩,
⟨2750,3,0,0,0,0⟩,
⟨2753,1,0,1,439210111866280893149,439050602107238581620⟩,
⟨2754,13,1,0,0,0⟩,
⟨2767,1,0,1,436987468923800977955,436829569202596032386⟩,
⟨2768,9,1,0,0,0⟩,
⟨2777,1,0,1,435413590017305406469,435256825445054888200⟩,
⟨2778,11,1,0,0,0⟩,
⟨2789,1,0,1,433539835958692305364,433384417480382113748⟩,
⟨2790,1,0,0,0,0⟩,
⟨2791,1,0,1,433229110393208493880,433073914577460385746⟩,
⟨2792,5,0,0,0,0⟩,
⟨2797,1,0,1,432299600392201510032,432145069700655371280⟩,
⟨2798,3,0,0,0,0⟩,
⟨2801,1,0,1,431682139782188250692,431528050134160081169⟩,
⟨2802,1,0,0,0,0⟩,
⟨2803,1,0,1,431374070451985923946,431220200617992307987⟩,
⟨2804,15,1,0,0,0⟩,
⟨2819,1,0,1,428925255382817506104,428773127252164187588⟩,
⟨2820,13,1,0,0,0⟩,
⟨2833,1,0,1,426805236424154506987,426654608139246906944⟩,
⟨2834,3,0,0,0,0⟩,
⟨2837,1,0,1,426203360527420317643,426053156696811852208⟩,
⟨2838,5,0,0,0,0⟩,
⟨2843,1,0,1,425303722808521630361,425154152303307327063⟩,
⟨2844,7,0,0,0,0⟩,
⟨2851,1,0,1,424110097180611857423,423961364897295933965⟩,
⟨2852,5,0,0,0,0⟩,
⟨2857,1,0,1,423219265521198152086,423071157288770758431⟩,
⟨2858,3,0,0,0,0⟩,
⟨2861,1,0,1,422627453916027460592,422479759538071871597⟩,
⟨2862,17,2,0,0,0⟩,
⟨2879,1,0,1,419984655818410874533,419838802488227881236⟩,
⟨2880,7,0,0,0,0⟩,
⟨2887,1,0,1,418820658827643532892,418675612709132307219⟩,
⟨2888,9,1,0,0,0⟩,
⟨2897,1,0,1,417374704513256584816,417230658020486830262⟩,
⟨2898,5,0,0,0,0⟩,
⟨2903,1,0,1,416511914409320742689,416368462739733985312⟩,
⟨2904,5,0,0,0,0⟩,
⟨2909,1,0,1,415652684037739667671,415509823514549183665⟩,
⟨2910,7,0,0,0,0⟩,
⟨2917,1,0,1,414512542931089173221,414370464935871039786⟩]⟩
set_option maxRecDepth 8192 in
private def localPack15 : LocalPack := ⟨2918,3605,[
⟨2918,9,1,0,0,0⟩,
⟨2927,1,0,1,413096132368944983307,412955023525083722407⟩,
⟨2928,11,1,0,0,0⟩,
⟨2939,1,0,1,411409164975953525163,411269206080592806958⟩,
⟨2940,13,1,0,0,0⟩,
⟨2953,1,0,1,409458367881949501726,409319732914721982968⟩,
⟨2954,3,0,0,0,0⟩,
⟨2957,1,0,1,408904390712060008243,408766130560410007617⟩,
⟨2958,5,0,0,0,0⟩,
⟨2963,1,0,1,408076229905001455518,407938529133059301537⟩,
⟨2964,5,0,0,0,0⟩,
⟨2969,1,0,1,407251416893114611659,407114272112986030200⟩,
⟨2970,1,0,0,0,0⟩,
⟨2971,1,0,1,406977219670702266457,406840259473039849143⟩,
⟨2972,27,2,0,0,0⟩,
⟨2999,1,0,1,403176865372549311047,403042450679152904139⟩,
⟨3000,61,3,7,2821297154754070328980,2765064797448597136675⟩,
⟨3061,62,3,8,3160074054226968156208,3097327987054788209688⟩,
⟨3123,63,3,5,1935829991909242631060,1897544858801854931655⟩,
⟨3186,64,3,7,2656562802322596904324,2604240899857851070509⟩,
⟨3250,66,4,9,3348309728388665662092,3281656600517074503642⟩,
⟨3316,67,4,10,3646285111685638337390,3574060098802370152160⟩,
⟨3383,68,4,6,2144436059281422091302,2102175037953221915034⟩,
⟨3451,70,4,9,3153262556929832872560,3090564536198848314723⟩,
⟨3521,71,4,11,3777356655354147940228,3702682472970629027880⟩,
⟨3592,72,4,9,3029467477885060113729,2969928331947148498632⟩,
⟨3664,74,4,10,3299920368830164998490,3234584152044505705520⟩,
⟨3738,75,4,8,2587667321635604564424,2536762390128627385216⟩,
⟨3813,77,4,10,3170952987660784231530,3108177982450094171740⟩,
⟨3890,78,4,10,3108177982450094171750,3047072025241831046250⟩,
⟨3968,80,4,8,2437657620193464837008,2389476616705024674448⟩,
⟨4048,81,4,10,2986845770881280843070,2928244702737701298960⟩,
⟨4129,83,4,9,2635420232463931169073,2583481521465332179290⟩,
⟨4212,85,4,13,3731695531005479814543,3657869364817146051573⟩,
⟨4297,86,4,8,2250996532195166800976,2206824095580112259664⟩,
⟨4383,88,4,10,2758530119475140324590,2704229559681260411660⟩,
⟨4471,90,4,10,2704229559681260411670,2650862459069203928410⟩,
⟨4561,92,4,12,3181034950883044714104,3118132163616556228752⟩,
⟨4653,94,4,10,2598443469680463523970,2546983722924927023850⟩,
⟨4747,95,4,11,2801682095217419726246,2746707438405052935560⟩,
⟨4842,97,4,10,2497006762186411759610,2447961574861543579340⟩,
⟨4939,99,4,14,3427146204806161011090,3359793852145811398878⟩,
⟨5038,101,4,11,2639838026685994670558,2587950580467230378741⟩,
⟨5139,103,4,12,2823218815055160413184,2767740127707560269032⟩,
⟨5242,105,4,9,2075805095780670201783,2035038325680506834595⟩,
⟨5347,107,4,15,3391730542800844724340,3325183340062453227870⟩,
⟨5454,110,4,13,2881825561387459464167,2824846894455356580823⟩,
⟨5564,112,4,13,2824846894455356580836,2769101523328143923907⟩,
⟨5676,114,4,12,2556093713841363622080,2505762133421396408760⟩,
⟨5790,116,4,18,3758643200132094613158,3684813276616753671648⟩,
⟨5906,119,4,8,1637694789607446076296,1605345933956814850976⟩,
⟨6025,121,4,16,3210691867913629701968,3147475902125786521264⟩,
⟨6146,123,4,13,2557324170477201548540,2507144562227026701057⟩,
⟨6269,126,4,19,3664288206331808255410,3592085482757077175557⟩,
⟨6395,128,4,10,1890571306714251145040,1853470022204178938240⟩]⟩
set_option maxRecDepth 8192 in
private def localPack16 : LocalPack := ⟨6523,12919,[
⟨6523,131,5,14,2594858031085850513550,2543768168101726030780⟩,
⟨6654,134,5,16,2907163620687686892336,2849769893012454307312⟩,
⟨6788,136,5,17,3027880511325732701536,2968403115357447944811⟩,
⟨6924,139,5,17,2968403115357447944828,2909980738801380804374⟩,
⟨7063,142,5,12,2054104050918621744276,2013617858097960353892⟩,
⟨7205,145,5,17,2852625298972110501364,2796345188809503627236⟩,
⟨7350,148,5,13,2138381614971973362017,2096170147154214724034⟩,
⟨7498,150,5,21,3386121006941423784999,3319704772550689204983⟩,
⟨7648,153,5,17,2687380053969605546908,2634669439342999745760⟩,
⟨7801,157,5,18,2789649994598470319058,2734610717147469818220⟩,
⟨7958,160,5,16,2430765081908862060656,2382853481773473373952⟩,
⟨8118,163,5,17,2531781824384315459841,2481944201247086198502⟩,
⟨8281,166,5,18,2627940918967503033726,2576293704905119159986⟩,
⟨8447,169,5,16,2290038848804550364448,2245117884690377342304⟩,
⟨8616,173,5,23,3227356959242417429585,3163827033183837793693⟩,
⟨8789,176,5,19,2613596244804039916548,2562283517931480133639⟩,
⟨8965,180,5,19,2562283517931480133658,2511847623770385009430⟩,
⟨9145,183,5,21,2776252636798846589391,2721784211870710851018⟩,
⟨9328,187,5,24,3110610527852240972616,3049473928998907472136⟩,
⟨9515,191,5,19,2414166860457468415460,2366657111225443111612⟩,
⟨9706,195,5,23,2864900713588694293027,2808473700800528069721⟩,
⟨9901,199,5,20,2442151044174372234560,2394031032431931551460⟩,
⟨10100,203,5,23,2753135687296721284202,2698888024553927301989⟩,
⟨10303,207,5,22,2581545066964626114968,2530697754563831680014⟩,
⟨10510,211,5,21,2415666038447293876398,2368121097925960138524⟩,
⟨10721,215,5,21,2368121097925960138545,2321562089488230055740⟩,
⟨10936,219,5,23,2542663240868061489643,2492742289637304764060⟩,
⟨11155,224,5,23,2492742289637304764083,2443669540715674760882⟩,
⟨11379,228,5,23,2443669540715674760905,2395665693218203145338⟩,
⟨11607,233,5,25,2603984449150220810175,2552738334248354784125⟩,
⟨11840,237,5,25,2552738334248354784150,2502641121818001030075⟩,
⟨12077,242,5,25,2502641121818001030100,2453476113728394897575⟩,
⟨12319,247,5,29,2846032291924938081216,2790087842690531430394⟩,
⟨12566,252,5,27,2597667991470494780049,2546596227513302441397⟩,
⟨12818,257,6,29,2735232985106880400048,2681467649693311175773⟩,
⟨13075,262,6,27,2496538846266186267126,2447493506158901510925⟩,
⟨13337,267,6,25,2266197690887871769400,2221718344835939064025⟩,
⟨13604,273,6,30,2666062013803126876860,2613611112610135297620⟩,
⟨13877,278,6,28,2439370371769459611140,2391460169083268322116⟩,
⟨14155,284,6,27,2306050877330294453496,2260691702229650554395⟩,
⟨14439,289,6,30,2511879669144056171580,2462588667619966804170⟩,
⟨14728,295,6,33,2708847534381963484620,2655653324148064240275⟩,
⟨15023,301,6,34,2736127667304066186984,2682381824092727449322⟩,
⟨15324,307,6,32,2524594657969625834688,2475008876290811947968⟩,
⟨15631,313,6,36,2784384985827163441500,2729722427346212398296⟩,
⟨15944,319,6,31,2350594312437016231897,2304485805986920624763⟩,
⟨16263,326,6,30,2230147554180890927220,2186320318257949038900⟩,
⟨16589,332,6,31,2259197662199880673561,2214869561712817003163⟩,
⟨16921,339,6,36,2572106587795529423064,2521586924204149867176⟩,
⟨17260,346,6,38,2661675086659935970946,2609365320934196606856⟩,
⟨17606,353,6,34,2334695287151649595642,2288803512404610147960⟩,
⟨17959,360,6,42,2827345515323341947522,2771781774513395496510⟩,
⟨18319,367,6,33,2177828537117667890148,2135054028888959196480⟩,
⟨18686,374,6,31,2005656815016901063391,1966300292066985266714⟩,
⟨19060,382,6,40,2537161667183206795800,2487309764948521484440⟩]⟩
set_option maxRecDepth 8192 in
private def localPack17 : LocalPack := ⟨19442,38380,[
⟨19442,389,6,39,2425127020824808447368,2377555128461798368824⟩,
⟨19831,397,6,43,2621406936509162304131,2569957248993537234174⟩,
⟨20228,405,6,39,2330891458389487258941,2285137863768329668332⟩,
⟨20633,413,6,42,2460917699442816565938,2412624287062204871544⟩,
⟨21046,421,6,39,2240293980843475952187,2196357439428730175325⟩,
⟨21467,430,6,50,2815842871062474583800,2760545794589888691450⟩,
⟨21897,438,6,44,2429280299239102048520,2381639887704221517340⟩,
⟨22335,447,6,45,2435768066970226551870,2387975413883782053015⟩,
⟨22782,456,6,47,2494107654500839033196,2445164648979292806481⟩,
⟨23238,465,6,45,2341115089448259070080,2295186663462830429355⟩,
⟨23703,475,6,53,2703219848078444727960,2650111403110725542005⟩,
⟨24178,484,6,40,2000084077819415503440,1960830962885914634440⟩,
⟨24662,494,6,46,2254955607318801829652,2210673121567700946056⟩,
⟨25156,504,6,50,2402905566921414071850,2355708060889027366850⟩,
⟨25660,514,7,50,2355708060889027366900,2309446233330829382150⟩,
⟨26174,524,7,51,2355635157997445969844,2309400386086885635021⟩,
⟨26698,534,7,53,2399965107109900758016,2352902647550654774210⟩,
⟨27232,545,7,51,2264113868397799877121,2219689910788092955326⟩,
⟨27777,556,7,54,2350259905540333717458,2304138154626914380506⟩,
⟨28333,567,7,60,2560153505141015978400,2509924018897048652400⟩,
⟨28900,579,7,57,2384427817952196219837,2337594237313365763092⟩,
⟨29479,590,7,48,1968500410369150116336,1929874764183472773696⟩,
⟨30069,602,7,57,2291726282467873918821,2246744321877321314499⟩,
⟨30671,614,7,66,2601493425331635206328,2550435650285578707102⟩,
⟨31285,626,7,54,2086720077506382578592,2045784123236316590874⟩,
⟨31911,639,7,65,2462517926117788489080,2414174665697834805610⟩,
⟨32550,652,7,66,2451315814400878418070,2403177690784974339258⟩,
⟨33202,665,7,69,2512413040366109536566,2463079490336177933127⟩,
⟨33867,678,7,64,2284595469297324459776,2239756038175088270016⟩,
⟨34545,691,7,63,2204759850078602515860,2161522516803613490898⟩,
⟨35236,705,7,63,2161522516803613490961,2119122623242167898824⟩,
⟨35941,719,7,69,2320943825455707698781,2275423329793964475429⟩,
⟨36660,734,7,73,2407331928622600097266,2360078217795271508439⟩,
⟨37394,748,7,66,2133769347595724925504,2091923602877077673154⟩,
⟨38142,763,7,73,2313794288030707123410,2268415860291916625668⟩,
⟨38905,779,7,74,2299490050158929182258,2254350313259076946908⟩,
⟨39684,794,7,70,2132493539569397112010,2090662896110881574650⟩,
⟨40478,810,7,81,2419195636928305822176,2371734578106496985481⟩,
⟨41288,826,7,80,2342453904302713072160,2296509802645579698880⟩,
⟨42114,843,7,87,2497454410377067922619,2448443106659587910085⟩,
⟨42957,860,7,74,2082583791871373624744,2041708275543816252138⟩,
⟨43817,877,7,81,2234842842149312384178,2190989548656296240886⟩,
⟨44694,894,7,80,2163940294969181472560,2121504043280469748720⟩,
⟨45588,912,7,81,2148022843821475620660,2105893426651017888069⟩,
⟨46500,931,7,84,2183889479489944476600,2141022524565217201524⟩,
⟨47431,949,7,86,2191999251340579515932,2149001550048259043754⟩,
⟨48380,968,7,94,2348908670982980815360,2302832505145426728330⟩,
⟨49348,987,7,96,2351828941425116658816,2305712358061006205568⟩,
⟨50335,1007,7,85,2041516150366515911265,2001474336949487445235⟩,
⟨51342,1027,8,100,2354675690528808759200,2308498085015541811300⟩,
⟨52369,1048,8,96,2216158161614920138944,2172678454904269754016⟩,
⟨53417,1069,8,95,2150046387665683610840,2107862694966801460400⟩,
⟨54486,1090,8,95,2107862694966801460495,2066521270460696549360⟩,
⟨55576,1112,8,111,2414566958117234915679,2367202045966107845574⟩,
⟨56688,1134,8,110,2345875901407854621850,2299868390839459696080⟩]⟩
set_option maxRecDepth 8192 in
private def localPack18 : LocalPack := ⟨57822,114062,[
⟨57822,1157,8,102,2132605235142044445558,2090769239699997731742⟩,
⟨58979,1180,8,113,2316244353785291604886,2270811566438636137484⟩,
⟨60159,1204,8,100,2009567757910297466900,1970137819745585053100⟩,
⟨61363,1228,8,109,2147450223522687707988,2105318128802256126558⟩,
⟨62591,1252,8,121,2337096271422687993823,2291264035342615138234⟩,
⟨63843,1277,8,103,1950414840002391398765,1912167007159972088953⟩,
⟨65120,1303,8,117,2172073202307929460384,2129463975273186468384⟩,
⟨66423,1329,8,124,2256867802853633522172,2212597531197618939512⟩,
⟨67752,1356,8,115,2052005774901017564985,2011742130132159547355⟩,
⟨69108,1383,8,123,2151689408750048907294,2109473983233105065190⟩,
⟨70491,1410,8,132,2263825738103820070092,2219431133186881759068⟩,
⟨71901,1439,8,126,2118547899860205315600,2076979707712805265468⟩,
⟨73340,1467,8,133,2192367469252405558127,2149373837983865718379⟩,
⟨74807,1497,8,134,2165534543532616588576,2123048874962209525682⟩,
⟨76304,1527,8,139,2202267116565277045436,2159059609391500329839⟩,
⟨77831,1557,8,130,2019264382884136999260,1979661238255139032620⟩,
⟨79388,1588,8,145,2208083688823039690375,2164781246751783506990⟩,
⟨80976,1620,8,150,2239428875950120869450,2195505480860452377450⟩,
⟨82596,1652,8,140,2049138448803088885760,2008957117398560698460⟩,
⟨84248,1685,8,145,2080705585877080723550,2039906250209169247095⟩,
⟨85933,1719,8,153,2152452801944847550536,2110239418641375696021⟩,
⟨87652,1754,8,145,1999900102633983502910,1960665102772745889740⟩,
⟨89406,1789,8,163,2204058012082466069319,2160820099887154467924⟩,
⟨91195,1824,8,165,2187333229947119553585,2144441807149491493545⟩,
⟨93019,1861,8,163,2118448573123437051362,2076896575119058472799⟩,
⟨94880,1898,8,168,2140605059018416094832,2098623519899406242400⟩,
⟨96778,1936,8,160,1998689066570863088160,1959490152208105857440⟩,
⟨98714,1975,8,172,2106451913623713796920,2065133962422971792528⟩,
⟨100689,2014,8,186,2233226261689957868850,2189432608262676597924⟩,
⟨102703,2055,9,167,1965780890214338666045,1927218689613403827816⟩,
⟨104758,2096,9,182,2100322164728380219718,2059122997107894330340⟩,
⟨106854,2138,9,182,2059122997107894330522,2018730810855947503588⟩,
⟨108992,2180,9,184,2040914665920298575240,2000893671584818260240⟩,
⟨111172,2224,9,195,2120512314994780221645,2078923192070059843755⟩,
⟨113396,2268,9,184,1961650601748159032240,1923185367989706227992⟩,
⟨115664,2314,9,204,2132227255814674296456,2090405943530426636856⟩,
⟨117978,2360,9,197,2018676327821049252455,1979087038250358025119⟩,
⟨120338,2407,9,213,2139825071813838880164,2097863444629619163900⟩,
⟨122745,2455,9,208,2048617823863665662608,2008447082306077096736⟩,
⟨125200,2505,9,211,2037415069070107055073,1997449956266147145214⟩,
⟨127705,2555,9,221,2092115830970703882175,2051079622876989570190⟩,
⟨130260,2606,9,221,2051079622876989570411,2010850116366507890981⟩,
⟨132866,2658,9,221,2010850116366507891202,1971411645478793476049⟩,
⟨135524,2711,9,236,2105217865760159549320,2063931170802489293124⟩,
⟨138235,2765,9,237,2072676641865211705620,2032031455784368617387⟩,
⟨141000,2821,9,232,1989161593847989532864,1950144730074808062904⟩,
⟨143821,2877,9,237,1992173711326420305876,1953103626508813027512⟩,
⟨146698,2934,9,254,2093199667228854468558,2052155850761762761470⟩,
⟨149632,2993,9,256,2068314558248075854336,2027754455034756722432⟩,
⟨152625,3053,9,255,2019833539194777204240,1980222472758044303295⟩,
⟨155678,3114,9,254,1972456894433502953340,1933775788900102653178⟩,
⟨158792,3176,9,262,1994682112959948406296,1955568646426221288526⟩,
⟨161968,3240,9,261,1948104643958945635014,1909898999260818053175⟩,
⟨165208,3305,9,267,1953804723381756399492,1915485164827850998431⟩,
⟨168513,3371,9,284,2037444894423631773896,1997486278621991732180⟩]⟩
set_option maxRecDepth 8192 in
private def localPack19 : LocalPack := ⟨171884,247182,[
⟨171884,3438,9,276,1941219059505879289296,1903152358464548006544⟩,
⟨175322,3507,9,296,2041061949657631195720,2001034748973808478656⟩,
⟨178829,3577,9,297,2007795001504125399489,1968421831723517949207⟩,
⟨182406,3649,9,315,2087720124555246310080,2046774644953628829750⟩,
⟨186055,3722,9,306,1988295369383525149206,1949299838509681074312⟩,
⟨189777,3796,9,311,1981151143060492856883,1942300326239449494816⟩,
⟨193573,3872,9,316,1973527019587350612412,1934825021710097928728⟩,
⟨197445,3949,9,313,1916456429731837505667,1878877826445026182886⟩,
⟨201394,4028,9,327,1962917090247679111521,1924427301985256764530⟩,
⟨205422,4109,10,347,2042129277641847392677,2002082080685497246362⟩,
⟨209531,4191,10,342,1973233635718847430474,1934539249953596079888⟩,
⟨213722,4275,10,338,1911913059895659283970,1874419667427968769264⟩,
⟨217997,4360,10,365,2024151416009492902085,1984461547830098838500⟩,
⟨222357,4448,10,359,1951840262112343789459,1913561544159639519513⟩,
⟨226805,4537,10,378,2014836389115163617024,1975322023134808818078⟩,
⟨231342,4627,10,359,1876033350014276100068,1839247057307655098188⟩,
⟨235969,4720,10,371,1900726067579777274543,1863452051417797713236⟩,
⟨240689,4814,10,395,1983998814851833145215,1945095055033813369375⟩,
⟨245503,4911,10,401,1974640802705213066526,1935915011235858044576⟩,
⟨250414,5009,10,404,1950398165933383167508,1912149599682620123156⟩,
⟨255423,5109,10,400,1893217425428336756000,1856091596779834136400⟩,
⟨260532,5211,10,414,1921054802667128331588,1883384439150858755166⟩,
⟨265743,5315,10,443,2015312334646933402710,1975795313134254387490⟩,
⟨271058,5422,10,430,1917814863764626155330,1880204870288239291720⟩,
⟨276480,5530,10,443,1937048273343465131215,1899064173688623590979⟩,
⟨282010,5641,10,434,1860482734494046588436,1823997544635860115102⟩,
⟨287651,5754,10,452,1899647212385734498208,1862392943756286448964⟩,
⟨293405,5869,10,448,1845911590271717542784,1809711742562765457920⟩,
⟨299274,5986,10,490,1979372218428024720090,1940557629203015964610⟩,
⟨305260,6106,10,477,1889073447203752276230,1852027973416045739844⟩,
⟨311366,6228,10,499,1937446454370244914927,1899453181466869931209⟩,
⟨317594,6352,10,511,1945131414287716503212,1906990817355283749558⟩,
⟨323946,6479,10,524,1955505260849645176196,1917161498250127327440⟩,
⟨330425,6609,10,520,1902526677652798111720,1865219410533577095920⟩,
⟨337034,6741,10,522,1872393331343321623734,1835677974484091781576⟩,
⟨343775,6876,10,538,1891943966039159729442,1854844327765428271880⟩,
⟨350651,7014,10,555,1913454650389986414855,1875930739244616870165⟩,
⟨357665,7154,10,551,1862410517700511523904,1825889110908788211806⟩,
⟨364819,7297,10,550,1822575337567755928850,1786835541084545520250⟩,
⟨372116,7443,10,586,1903792049228261227616,1866459400315320256944⟩,
⟨379559,7592,10,587,1869644484616199643635,1832980859159892265768⟩,
⟨387151,7744,10,617,1926659608350346726305,1888877233546237803895⟩,
⟨394895,7898,10,596,1824588057039801833856,1788811332114399035348⟩,
⟨402793,8056,10,618,1854841280615266114452,1818471179819835473520⟩,
⟨410849,8217,11,640,1883206399813421850240,1846280651959490375680⟩]⟩
set_option maxRecDepth 8192 in
private def localPack20 : LocalPack := ⟨419066,241773,[
⟨419066,8382,11,642,1852050278996863783746,1815732636623084513280⟩,
⟨427448,8549,11,685,1937347127861079271085,1899359711457280081175⟩,
⟨435997,8720,11,677,1877177408257779000612,1840369718414875115550⟩,
⟨444717,8895,11,654,1777846079532242726754,1742983778030953106604⟩,
⟨453612,9073,11,679,1809611598292075167933,1774126065426122432045⟩,
⟨462685,9254,11,727,1899542930139603841812,1862295767054741768254⟩,
⟨471939,9439,11,731,1872542236199472122593,1835824844614905628335⟩,
⟨481378,9628,11,730,1833313456318578808780,1797364486383521865820⟩,
⟨491006,9821,11,756,1861380207816359631660,1824879313752294059064⟩,
⟨500827,10017,11,754,1820051590700039313630,1784362662908936844162⟩,
⟨510844,10217,11,786,1860091582289687480244,1823618743346291232912⟩,
⟨521061,10422,11,795,1844499873995294568435,1808330521877792268645⟩,
⟨531483,10630,11,796,1810605151465059932672,1775101943625202685272⟩,
⟨542113,10843,11,812,1810782384703096207396,1775274439855189852908⟩,
⟨552956,11060,11,826,1805882619852693127060,1770470362963332187374⟩,
⟨564016,11281,11,857,1836916587239195744900,1800896454975822150183⟩,
⟨575297,11506,11,877,1842924376912247405440,1806788389283083102802⟩,
⟨586803,11737,11,886,1825330117337299463922,1789536490371664028266⟩,
⟨598540,11971,11,900,1817813590670990548800,1782169573911357002400⟩,
⟨610511,12211,11,925,1831674284297783586725,1795756824108003813400⟩,
⟨622722,12455,11,912,1770519160634053490448,1735801540971319844928⟩,
⟨635177,12704,11,939,1787190402381654972855,1752146182233239253030⟩,
⟨647881,12958,11,969,1808125293486697377099,1772670810200675669331⟩]⟩
set_option maxRecDepth 8192 in
private def localPack21 : LocalPack := ⟨660839,246362,[
⟨660839,13217,11,979,1790964626611415357300,1755847074021262399045⟩,
⟨674056,13482,11,1015,1820413462851462038840,1784716770952951554565⟩,
⟨687538,13751,11,1006,1768891696136619965432,1734206927010100725984⟩,
⟨701289,14026,11,1062,1830743296704499972230,1794845792208805051140⟩,
⟨715315,14307,11,1063,1796535854160037448673,1761307946997932461383⟩,
⟨729622,14593,11,1064,1762964868867168523088,1728395606468510057624⟩,
⟨744215,14885,11,1084,1760884245687842954528,1726355488921343701000⟩,
⟨759100,15183,11,1146,1825095378509095832646,1789306860581967965280⟩,
⟨774283,15486,11,1139,1778377412044381774659,1743506494043819926004⟩,
⟨789769,15796,11,1177,1801674401658978098549,1766346071216645298457⟩,
⟨805565,16112,11,1169,1754340320520185518498,1719940004526934796053⟩,
⟨821677,16434,12,1212,1783205547892767300456,1748239752840591289992⟩,
⟨838111,16763,12,1212,1748239752840591291204,1713958958106781455264⟩,
⟨854874,17098,12,1266,1790323466141242016418,1755218017598382836010⟩,
⟨871972,17440,12,1289,1787105864679554089454,1752063450364000426744⟩,
⟨889412,17789,12,1281,1741189511184084211257,1707047091493552723593⟩]⟩
set_option maxRecDepth 8192 in
private def localPack22 : LocalPack := ⟨907201,243355,[
⟨907201,18145,12,1339,1784337279867187430606,1749348402801057555198⟩,
⟨925346,18507,12,1343,1754574238208977071269,1720170657748534708870⟩,
⟨943853,18878,12,1343,1720170657748534710213,1686440157180636697440⟩,
⟨962731,19255,12,1385,1739180653533270162185,1705078394911540040490⟩,
⟨981986,19640,12,1415,1742011500938504808125,1707853918210790730960⟩,
⟨1001626,20033,12,1476,1781478716098323053700,1746546923214885522960⟩,
⟨1021659,20434,12,1461,1728797462613108232521,1694898123206057773281⟩,
⟨1042093,20842,12,1467,1701858690447150414474,1668488676747995109123⟩,
⟨1062935,21259,12,1549,1761751165836840099730,1727206531475417762832⟩,
⟨1084194,21684,12,1570,1750622501237189083330,1716296368083352030050⟩,
⟨1105878,22118,12,1588,1735973651284307660008,1701934273273392370164⟩,
⟨1127996,22560,12,1606,1721225719695886743724,1687476063780683917334⟩]⟩
set_option maxRecDepth 8192 in
private def localPack23 : LocalPack := ⟨1150556,224471,[
⟨1150556,23012,12,1675,1759976592050215170750,1725465938563079149000⟩,
⟨1173568,23472,12,1709,1760490321793613294629,1725969966506135689889⟩,
⟨1197040,23941,12,1690,1706781300992024177180,1673314713174237843190⟩,
⟨1220981,24420,12,1707,1690146873010901775864,1657006219350548578494⟩,
⟨1245401,24909,12,1802,1749223905840473662286,1714924061376911904394⟩,
⟨1270310,25407,12,1797,1710165670529584181706,1676631962198209605771⟩,
⟨1295717,25915,12,1828,1705555496326281114432,1672112384016004130028⟩,
⟨1321632,26433,12,1873,1713274887998892636196,1679680801725959162785⟩,
⟨1348065,26962,12,1895,1699410101052158364670,1666087474074007487755⟩]⟩
set_option maxRecDepth 8192 in
private def localPack24 : LocalPack := ⟨1375027,236040,[
⟨1375027,27501,12,1976,1737302822570046859920,1703237490572276442992⟩,
⟨1402528,28051,12,1942,1673930772617085453506,1641108084381042671818⟩,
⟨1430579,28612,12,2045,1728149347352848747600,1694263566759798270275⟩,
⟨1459191,29184,12,2054,1701719983435024768384,1668352711960962602822⟩,
⟨1488375,29768,12,2130,1730083386794961221220,1696159613329613817780⟩,
⟨1518143,30363,12,2093,1666695807839850575151,1634015339599056507639⟩,
⟨1548506,30971,12,2163,1688664682060563416412,1655552676995530007268⟩,
⟨1579477,31590,12,2206,1688464727439731484422,1655357093000169503772⟩]⟩
set_option maxRecDepth 8192 in
private def localPack25 : LocalPack := ⟨1611067,239547,[
⟨1611067,32222,12,2240,1680870302955747821120,1647911389836205217920⟩,
⟨1643289,32866,13,2311,1700144295496192082049,1666807904121899794538⟩,
⟨1676155,33524,13,2336,1684839144971336185824,1651802204110219705792⟩,
⟨1709679,34194,13,2354,1664530132052849825742,1631891883938140580162⟩,
⟨1743873,34878,13,2420,1677645861992480972680,1644750336524138521700⟩,
⟨1778751,35576,13,2479,1684849621588156777394,1651812453174630690030⟩,
⟨1814327,36287,13,2514,1675133726212594417494,1642287549783491633400⟩]⟩
set_option maxRecDepth 8192 in
private def localPack26 : LocalPack := ⟨1850614,233481,[
⟨1850614,37013,13,2595,1695201349120191247095,1661961464251554042000⟩,
⟨1887627,37753,13,2606,1669006387606762944206,1636280372734722919620⟩,
⟨1925380,38508,13,2679,1682116315639417770009,1649133298494777086898⟩,
⟨1963888,39278,13,2691,1656520233762390872733,1624039242180955426710⟩,
⟨2003166,40064,13,2784,1680165459023329585824,1647220481990493384096⟩,
⟨2043230,40865,13,2783,1646628807966789905060,1614341651008424779925⟩]⟩
set_option maxRecDepth 8192 in
private def localPack27 : LocalPack := ⟨2084095,216916,[
⟨2084095,41682,13,2859,1658427157827195994884,1625908894127999131179⟩,
⟨2125777,42516,13,2928,1665149087795306563296,1632498751820474849376⟩,
⟨2168293,43366,13,2975,1658703479052565807925,1626179771132651385175⟩,
⟨2211659,44234,13,2997,1638205302213296205138,1606083038702022795750⟩,
⟨2255893,45118,13,3107,1665031698781176121357,1632383911999841791440⟩]⟩
set_option maxRecDepth 8192 in
private def localPack28 : LocalPack := ⟨2301011,239494,[
⟨2301011,46021,13,3089,1622926908325558835969,1591104276525324014121⟩,
⟨2347032,46941,13,3210,1653429824424179376900,1621009381253550770220⟩,
⟨2393973,47880,13,3244,1638178951023837604052,1606057433374829907868⟩,
⟨2441853,48838,13,3318,1642693762002985710564,1610483466123708858738⟩,
⟨2490691,49814,13,3376,1638635377225328848192,1606505151641747057376⟩]⟩
set_option maxRecDepth 8192 in
private def localPack29 : LocalPack := ⟨2540505,209422,[
⟨2540505,50811,13,3467,1649808459935407896809,1617458706438475498795⟩,
⟨2591316,51827,13,3495,1630521539948794889070,1598550112055320272360⟩,
⟨2643143,52863,13,3587,1640629256635889507723,1608459966034091755791⟩,
⟨2696006,53921,13,3622,1624154445769579133668,1592307764823618054970⟩]⟩
set_option maxRecDepth 8192 in
private def localPack30 : LocalPack := ⟨2749927,226684,[
⟨2749927,54999,13,3711,1631434046179029987696,1599444875305934641905⟩,
⟨2804926,56099,13,3808,1641251976600646491648,1609070289713546584736⟩,
⟨2861025,57221,13,3814,1611605589539775916152,1580005203815183056940⟩,
⟨2918246,58365,13,3907,1618531812088599952377,1586795846226572340152⟩]⟩
set_option maxRecDepth 8192 in
private def localPack31 : LocalPack := ⟨2976611,245371,[
⟨2976611,59533,13,3982,1617256478032815734334,1585545154142252133556⟩,
⟨3036144,60723,13,4086,1626955675496042750874,1595054516862582780948⟩,
⟨3096867,61938,13,4132,1613011567223737657308,1581383554014719639164⟩,
⟨3158805,63177,13,4272,1634963829320155449216,1602905262303255710016⟩]⟩
set_option maxRecDepth 8192 in
private def localPack32 : LocalPack := ⟨3221982,197213,[
⟨3221982,64440,13,4299,1613035983764442021471,1581407649178089578547⟩,
⟨3286422,65729,14,4364,1605318209121466140856,1573841113875490028752⟩,
⟨3352151,67044,14,4467,1610987226324888629223,1579398784192764408351⟩]⟩
set_option maxRecDepth 8192 in
private def localPack33 : LocalPack := ⟨3419195,209283,[
⟨3419195,68384,14,4496,1589652324542348063584,1558482621964612409264⟩,
⟨3487579,69752,14,4569,1583787166315906165140,1552732328306092746633⟩,
⟨3557331,71147,14,4772,1621719997959438522376,1589921395737205735004⟩]⟩
set_option maxRecDepth 8192 in
private def localPack34 : LocalPack := ⟨3628478,222093,[
⟨3628478,72570,14,4794,1597251293202884391552,1565932449997620272478⟩,
⟨3701048,74021,14,4880,1594023853981724437440,1562768463597263164400⟩,
⟨3775069,75502,14,5011,1604719830140550356816,1573254478028370296047⟩]⟩
set_option maxRecDepth 8192 in
private def localPack35 : LocalPack := ⟨3850571,235687,[
⟨3850571,77012,14,5067,1590836248287717484626,1559643146385176915028⟩,
⟨3927583,78552,14,5117,1575033349132218334345,1544150207380228893865⟩,
⟨4006135,80123,14,5322,1606012781645022122412,1574522215496475336288⟩]⟩
set_option maxRecDepth 8192 in
private def localPack36 : LocalPack := ⟨4086258,165086,[
⟨4086258,81726,14,5358,1585172873098480811790,1554090735122923153740⟩,
⟨4167984,83360,14,5454,1581935585920198378074,1550917120712127333372⟩]⟩
set_option maxRecDepth 8192 in
private def localPack37 : LocalPack := ⟨4251344,171755,[
⟨4251344,85027,14,5521,1569969457911927949699,1539185696907678261058⟩,
⟨4336371,86728,14,5669,1580446244479193641231,1549456895747486060616⟩]⟩
set_option maxRecDepth 8192 in
private def localPack38 : LocalPack := ⟨4423099,178694,[
⟨4423099,88462,14,5836,1595101507070440762540,1563824996533018836236⟩,
⟨4511561,90232,14,5854,1568648308722462697308,1537890234734414255604⟩]⟩
set_option maxRecDepth 8192 in
private def localPack39 : LocalPack := ⟨4601793,185913,[
⟨4601793,92036,14,6002,1576770958127084796254,1545853831116120188724⟩,
⟨4693829,93877,14,6094,1569549024795340964122,1538773415518472670262⟩]⟩
set_option maxRecDepth 8192 in
private def localPack40 : LocalPack := ⟨4787706,193425,[
⟨4787706,95755,14,6228,1572609260231218875672,1541773503555508803924⟩,
⟨4883461,97670,14,6402,1584848100475653083268,1553772401099084225928⟩]⟩
set_option maxRecDepth 8192 in
private def localPack41 : LocalPack := ⟨4981131,201239,[
⟨4981131,99623,14,6445,1564208548123023723425,1533537674562702201525⟩,
⟨5080754,101616,14,6548,1558045724288064244808,1527495534009417193760⟩]⟩
set_option maxRecDepth 8192 in
private def localPack42 : LocalPack := ⟨5182370,209369,[
⟨5182370,103648,14,6708,1564819798737808579668,1534136880548533309152⟩,
⟨5286018,105721,14,6858,1568442266965092647610,1537688311648858828530⟩]⟩
set_option maxRecDepth 8192 in
private def localPack43 : LocalPack := ⟨5391739,217827,[
⟨5391739,107835,14,6928,1553383584587823565408,1522925019238341663600⟩,
⟨5499574,109992,14,7040,1547545054191386455040,1517200890173581521920⟩]⟩
set_option maxRecDepth 8192 in
private def localPack44 : LocalPack := ⟨5609566,226628,[
⟨5609566,112192,14,7213,1554484377957676643237,1524004108332158855118⟩,
⟨5721758,114436,14,7290,1540273111013647318230,1510071457533179501070⟩]⟩
set_option maxRecDepth 8192 in
private def localPack45 : LocalPack := ⟨5836194,235783,[
⟨5836194,116724,14,7554,1564757172867714404136,1534075626173037041436⟩,
⟨5952918,119059,14,7593,1541995794219204436455,1511760420735142841613⟩]⟩
set_option maxRecDepth 8192 in
private def localPack46 : LocalPack := ⟨6071977,245309,[
⟨6071977,121440,14,7745,1542023503041443614790,1511787633354760378250⟩,
⟨6193417,123869,14,7974,1556487358085327219874,1525967836281433399392⟩]⟩
set_option maxRecDepth 8192 in
private def localPack47 : LocalPack := ⟨6317286,126346,[
⟨6317286,126346,14,7988,1528646987235526719092,1498673449448758390832⟩]⟩
set_option maxRecDepth 8192 in
private def localPack48 : LocalPack := ⟨6443632,128873,[
⟨6443632,128873,14,8230,1544076425759048775950,1513800332191239621020⟩]⟩
set_option maxRecDepth 8192 in
private def localPack49 : LocalPack := ⟨6572505,131451,[
⟨6572505,131451,15,8357,1537160313016061917575,1507019710157603927977⟩]⟩
set_option maxRecDepth 8192 in
private def localPack50 : LocalPack := ⟨6703956,134080,[
⟨6703956,134080,15,8552,1542184104495372605424,1511945003699429040880⟩]⟩
set_option maxRecDepth 8192 in
private def localPack51 : LocalPack := ⟨6838036,136761,[
⟨6838036,136761,15,8756,1548011044479911220396,1517657823643415421836⟩]⟩
set_option maxRecDepth 8192 in
private def localPack52 : LocalPack := ⟨6974797,139496,[
⟨6974797,139496,15,8882,1539497120785840093024,1509310887880580388138⟩]⟩
set_option maxRecDepth 8192 in
private def localPack53 : LocalPack := ⟨7114293,142286,[
⟨7114293,142286,15,8963,1523075150650038515930,1493210901143829481517⟩]⟩
set_option maxRecDepth 8192 in
private def localPack54 : LocalPack := ⟨7256579,145132,[
⟨7256579,145132,15,9171,1527863123328133466160,1497904935850406601486⟩]⟩
set_option maxRecDepth 8192 in
private def localPack55 : LocalPack := ⟨7401711,148035,[
⟨7401711,148035,15,9330,1523874501306759751110,1493994452793740751690⟩]⟩
set_option maxRecDepth 8192 in
private def localPack56 : LocalPack := ⟨7549746,150995,[
⟨7549746,150995,15,9552,1529542873857000187488,1499551819589162116800⟩]⟩
set_option maxRecDepth 8192 in
private def localPack57 : LocalPack := ⟨7700741,154015,[
⟨7700741,154015,15,9685,1520431257613173701185,1490618843956084864840⟩]⟩
set_option maxRecDepth 8192 in
private def localPack58 : LocalPack := ⟨7854756,157096,[
⟨7854756,157096,15,9880,1520631303901509402200,1490814838217177606120⟩]⟩
set_option maxRecDepth 8192 in
private def localPack59 : LocalPack := ⟨8011852,160238,[
⟨8011852,160238,15,10039,1514806696443547174800,1485104428079413153521⟩]⟩
set_option maxRecDepth 8192 in
private def localPack60 : LocalPack := ⟨8172090,163442,[
⟨8172090,163442,15,10263,1518241532560914164520,1488472053246389154339⟩]⟩
set_option maxRecDepth 8192 in
private def localPack61 : LocalPack := ⟨8335532,166711,[
⟨8335532,166711,15,10434,1513272669158416110636,1483600591474432222638⟩]⟩
set_option maxRecDepth 8192 in
private def localPack62 : LocalPack := ⟨8502243,170045,[
⟨8502243,170045,15,10728,1525404173407869369024,1495494261787994929368⟩]⟩
set_option maxRecDepth 8192 in
private def localPack63 : LocalPack := ⟨8672288,173446,[
⟨8672288,173446,15,10854,1513058791708323739728,1483390930339151527770⟩]⟩
set_option maxRecDepth 8192 in
private def localPack64 : LocalPack := ⟨8845734,176915,[
⟨8845734,176915,15,11013,1505121090457442039328,1475608858243333389978⟩]⟩
set_option maxRecDepth 8192 in
private def localPack65 : LocalPack := ⟨9022649,180453,[
⟨9022649,180453,15,11252,1507631968850811534364,1478070552878702984524⟩]⟩
set_option maxRecDepth 8192 in
private def localPack66 : LocalPack := ⟨9203102,184063,[
⟨9203102,184063,15,11500,1510648005519470712000,1481027303353238204500⟩]⟩
set_option maxRecDepth 8192 in
private def localPack67 : LocalPack := ⟨9387165,187744,[
⟨9387165,187744,15,11640,1499057200959277637760,1469663813530363906920⟩]⟩
set_option maxRecDepth 8192 in
private def localPack68 : LocalPack := ⟨9574909,191499,[
⟨9574909,191499,15,11931,1506405408868623016524,1476867922398502547082⟩]⟩
set_option maxRecDepth 8192 in
private def localPack69 : LocalPack := ⟨9766408,195329,[
⟨9766408,195329,15,12068,1493826342092459046364,1464535504538727470584⟩]⟩
set_option maxRecDepth 8192 in
private def localPack70 : LocalPack := ⟨9961737,199235,[
⟨9961737,199235,15,12361,1500093086808353531079,1470679457791653413745⟩]⟩
set_option maxRecDepth 8192 in
private def localPack71 : LocalPack := ⟨10160972,203220,[
⟨10160972,203220,15,12536,1491500500192230996656,1462255311925585608304⟩]⟩
set_option maxRecDepth 8192 in
private def localPack72 : LocalPack := ⟨10364192,207284,[
⟨10364192,207284,15,12902,1504947194835984818130,1475438402583249341876⟩]⟩

def audits : List LocalPack := [localPack0,localPack1,localPack2,localPack3,localPack4,localPack5,localPack6,localPack7,localPack8,localPack9,localPack10,localPack11,localPack12,localPack13,localPack14,localPack15,localPack16,localPack17,localPack18,localPack19,localPack20,localPack21,localPack22,localPack23,localPack24,localPack25,localPack26,localPack27,localPack28,localPack29,localPack30,localPack31,localPack32,localPack33,localPack34,localPack35,localPack36,localPack37,localPack38,localPack39,localPack40,localPack41,localPack42,localPack43,localPack44,localPack45,localPack46,localPack47,localPack48,localPack49,localPack50,localPack51,localPack52,localPack53,localPack54,localPack55,localPack56,localPack57,localPack58,localPack59,localPack60,localPack61,localPack62,localPack63,localPack64,localPack65,localPack66,localPack67,localPack68,localPack69,localPack70,localPack71,localPack72]
def auditBlocks : List CountBlock := audits.flatMap LocalPack.blocks

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private theorem hBase : sieveOK (baseBound+1) baseBound basePrimes = true :=
  fastBaseOK_sound (by decide +kernel)

private theorem hSieve : sieveOK nMask baseBound basePrimes = true :=
  sieveOK_from_base (by decide) (by decide) hBase

private theorem hPs : ∀ p ∈ basePrimes, 0<p := by
  have t := hBase
  simp only [sieveOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t
  intro p hp
  have h := (t.1.2 p hp).1
  omega

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck0 : checkLocalPack nMask basePrimes localPack0 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck1 : checkLocalPack nMask basePrimes localPack1 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck2 : checkLocalPack nMask basePrimes localPack2 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck3 : checkLocalPack nMask basePrimes localPack3 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck4 : checkLocalPack nMask basePrimes localPack4 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck5 : checkLocalPack nMask basePrimes localPack5 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck6 : checkLocalPack nMask basePrimes localPack6 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck7 : checkLocalPack nMask basePrimes localPack7 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck8 : checkLocalPack nMask basePrimes localPack8 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck9 : checkLocalPack nMask basePrimes localPack9 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck10 : checkLocalPack nMask basePrimes localPack10 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck11 : checkLocalPack nMask basePrimes localPack11 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck12 : checkLocalPack nMask basePrimes localPack12 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck13 : checkLocalPack nMask basePrimes localPack13 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck14 : checkLocalPack nMask basePrimes localPack14 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck15 : checkLocalPack nMask basePrimes localPack15 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck16 : checkLocalPack nMask basePrimes localPack16 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck17 : checkLocalPack nMask basePrimes localPack17 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck18 : checkLocalPack nMask basePrimes localPack18 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck19 : checkLocalPack nMask basePrimes localPack19 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck20 : checkLocalPack nMask basePrimes localPack20 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck21 : checkLocalPack nMask basePrimes localPack21 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck22 : checkLocalPack nMask basePrimes localPack22 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck23 : checkLocalPack nMask basePrimes localPack23 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck24 : checkLocalPack nMask basePrimes localPack24 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck25 : checkLocalPack nMask basePrimes localPack25 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck26 : checkLocalPack nMask basePrimes localPack26 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck27 : checkLocalPack nMask basePrimes localPack27 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck28 : checkLocalPack nMask basePrimes localPack28 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck29 : checkLocalPack nMask basePrimes localPack29 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck30 : checkLocalPack nMask basePrimes localPack30 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck31 : checkLocalPack nMask basePrimes localPack31 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck32 : checkLocalPack nMask basePrimes localPack32 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck33 : checkLocalPack nMask basePrimes localPack33 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck34 : checkLocalPack nMask basePrimes localPack34 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck35 : checkLocalPack nMask basePrimes localPack35 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck36 : checkLocalPack nMask basePrimes localPack36 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck37 : checkLocalPack nMask basePrimes localPack37 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck38 : checkLocalPack nMask basePrimes localPack38 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck39 : checkLocalPack nMask basePrimes localPack39 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck40 : checkLocalPack nMask basePrimes localPack40 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck41 : checkLocalPack nMask basePrimes localPack41 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck42 : checkLocalPack nMask basePrimes localPack42 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck43 : checkLocalPack nMask basePrimes localPack43 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck44 : checkLocalPack nMask basePrimes localPack44 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck45 : checkLocalPack nMask basePrimes localPack45 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck46 : checkLocalPack nMask basePrimes localPack46 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck47 : checkLocalPack nMask basePrimes localPack47 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck48 : checkLocalPack nMask basePrimes localPack48 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck49 : checkLocalPack nMask basePrimes localPack49 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck50 : checkLocalPack nMask basePrimes localPack50 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck51 : checkLocalPack nMask basePrimes localPack51 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck52 : checkLocalPack nMask basePrimes localPack52 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck53 : checkLocalPack nMask basePrimes localPack53 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck54 : checkLocalPack nMask basePrimes localPack54 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck55 : checkLocalPack nMask basePrimes localPack55 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck56 : checkLocalPack nMask basePrimes localPack56 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck57 : checkLocalPack nMask basePrimes localPack57 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck58 : checkLocalPack nMask basePrimes localPack58 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck59 : checkLocalPack nMask basePrimes localPack59 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck60 : checkLocalPack nMask basePrimes localPack60 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck61 : checkLocalPack nMask basePrimes localPack61 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck62 : checkLocalPack nMask basePrimes localPack62 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck63 : checkLocalPack nMask basePrimes localPack63 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck64 : checkLocalPack nMask basePrimes localPack64 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck65 : checkLocalPack nMask basePrimes localPack65 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck66 : checkLocalPack nMask basePrimes localPack66 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck67 : checkLocalPack nMask basePrimes localPack67 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck68 : checkLocalPack nMask basePrimes localPack68 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck69 : checkLocalPack nMask basePrimes localPack69 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck70 : checkLocalPack nMask basePrimes localPack70 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck71 : checkLocalPack nMask basePrimes localPack71 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def packCheck72 : checkLocalPack nMask basePrimes localPack72 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem hGrid : checkGrid nMask baseBound basePrimes auditBlocks = true := by
  apply checkAllLocal_sound hSieve hPs
  simp only [audits, List.all_cons, List.all_nil, Bool.true_and,
    packCheck0, packCheck1, packCheck2, packCheck3, packCheck4, packCheck5, packCheck6, packCheck7, packCheck8, packCheck9, packCheck10, packCheck11, packCheck12, packCheck13, packCheck14, packCheck15, packCheck16, packCheck17, packCheck18, packCheck19, packCheck20, packCheck21, packCheck22, packCheck23, packCheck24, packCheck25, packCheck26, packCheck27, packCheck28, packCheck29, packCheck30, packCheck31, packCheck32, packCheck33, packCheck34, packCheck35, packCheck36, packCheck37, packCheck38, packCheck39, packCheck40, packCheck41, packCheck42, packCheck43, packCheck44, packCheck45, packCheck46, packCheck47, packCheck48, packCheck49, packCheck50, packCheck51, packCheck52, packCheck53, packCheck54, packCheck55, packCheck56, packCheck57, packCheck58, packCheck59, packCheck60, packCheck61, packCheck62, packCheck63, packCheck64, packCheck65, packCheck66, packCheck67, packCheck68, packCheck69, packCheck70, packCheck71, packCheck72]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck0 :
    rowPack0.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck1 :
    rowPack1.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck2 :
    rowPack2.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck3 :
    rowPack3.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck4 :
    rowPack4.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck5 :
    rowPack5.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck6 :
    rowPack6.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck7 :
    rowPack7.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck8 :
    rowPack8.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck9 :
    rowPack9.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck10 :
    rowPack10.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck11 :
    rowPack11.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck12 :
    rowPack12.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck13 :
    rowPack13.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck14 :
    rowPack14.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck15 :
    rowPack15.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck16 :
    rowPack16.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck17 :
    rowPack17.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck18 :
    rowPack18.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck19 :
    rowPack19.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck20 :
    rowPack20.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck21 :
    rowPack21.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck22 :
    rowPack22.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck23 :
    rowPack23.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck24 :
    rowPack24.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck25 :
    rowPack25.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck26 :
    rowPack26.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck27 :
    rowPack27.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck28 :
    rowPack28.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck29 :
    rowPack29.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck30 :
    rowPack30.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck31 :
    rowPack31.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck32 :
    rowPack32.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck33 :
    rowPack33.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck34 :
    rowPack34.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck35 :
    rowPack35.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck36 :
    rowPack36.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck37 :
    rowPack37.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck38 :
    rowPack38.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck39 :
    rowPack39.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck40 :
    rowPack40.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck41 :
    rowPack41.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck42 :
    rowPack42.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck43 :
    rowPack43.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck44 :
    rowPack44.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck45 :
    rowPack45.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck46 :
    rowPack46.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck47 :
    rowPack47.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck48 :
    rowPack48.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck49 :
    rowPack49.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck50 :
    rowPack50.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck51 :
    rowPack51.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private def rowCheck52 :
    rowPack52.all (checkRowWith (localPrime basePrimes nMask) auditBlocks loTwo hiTwo) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem hLocalRows : localRows nMask basePrimes auditBlocks witnesses = true := by
  simp only [localRows, witnesses, witnessesPacks, List.all_flatten, List.all_cons,
    List.all_nil, Bool.true_and, rowCheck0, rowCheck1, rowCheck2, rowCheck3, rowCheck4, rowCheck5, rowCheck6, rowCheck7, rowCheck8, rowCheck9, rowCheck10, rowCheck11, rowCheck12, rowCheck13, rowCheck14, rowCheck15, rowCheck16, rowCheck17, rowCheck18, rowCheck19, rowCheck20, rowCheck21, rowCheck22, rowCheck23, rowCheck24, rowCheck25, rowCheck26, rowCheck27, rowCheck28, rowCheck29, rowCheck30, rowCheck31, rowCheck32, rowCheck33, rowCheck34, rowCheck35, rowCheck36, rowCheck37, rowCheck38, rowCheck39, rowCheck40, rowCheck41, rowCheck42, rowCheck43, rowCheck44, rowCheck45, rowCheck46, rowCheck47, rowCheck48, rowCheck49, rowCheck50, rowCheck51, rowCheck52]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 45000 in
private theorem hCoverage : coverage (cm 3000 basePrimes) witnesses = true := by
  have h : withVal (cm 3000 basePrimes) (fun m => coverage m witnesses) = true := by decide +kernel
  simpa only [withVal_eq] using h

private theorem hRows : checkFinal nMask basePrimes auditBlocks witnesses = true :=
  finishLocal (by decide) hPs hLocalRows hCoverage

end A047802Blocks

theorem OMA.solution : OMA.R_oeis_a047802_R1_H2_R1.H1 := by
  intro y hp hy small
  exact A047802Blocks.coverage_sound (by decide) A047802Blocks.hGrid A047802Blocks.hRows hp hy small

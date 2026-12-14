import OMAReductions.R_oeis_a231903_R1

-- Reduction oeis-a231903.R1.H1.R2 of step oeis-a231903.R1.H1
-- Credit: @Eloitor

/-!
# Two representations of multiples of six

The finite certificate orients a pair as (6j−1, 6i+1). The residue of each
member determines its position uniquely, even if the first is the larger.
A sieve on indices i strikes the multiples of each prime d starting at d².
The corresponding positions are d² / 6, d² / 6 + d, ... with integer division.
Shifting the survivor mask by j marks the sums 6(i+j). Two accumulators
track positions hit at least once and at least twice by distinct j.

For the remaining range, discard pairs with either member divisible by
a prime through the cube root of the sum. The remaining members are primes
or products of two primes, including squares. The Liouville function gives
their signs. Inclusion-exclusion expresses four times the prime-pair count
as the sieve count minus two first moments plus the mixed moment.

For comparison, the bit sieve in A352305 uses an uncompressed index.
The primorial test here adapts the test in the earlier A231903 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a352305.R2.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a231903.R1.H1.R1.lean (via LTS Wiki)

The finite range and the identity are unconditional. H1, H2 and H3 are
separate open estimates for the tail.
-/

namespace OMA.R_oeis_a231903_R1_H1_R2

open Finset ArithmeticFunction OMA.S_oeis_a231903

/-- A geometric series in base 2^d sets every d-th bit, starting at zero. -/
lemma progression {d t k : ℕ} (hd : 0 < d) (hk : k < t) :
    (((1 <<< (d*t)) - 1) / ((1 <<< d) - 1) : ℕ).testBit (d*k) = true := by
  have hp : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul, ← Nat.geomSum_eq hp]
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ hp]
    cases k with
    | zero => simp [hd]
    | succ k =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

/-- Locate a progression starting at a inside a window starting at L.
When a precedes the window, use the least nonnegative offset modulo d. -/
lemma offset {a L d i : ℕ} (hd : 0 < d) (ha : a ≤ L+i) (hv : d ∣ L+i-a) :
    let s := if L ≤ a then a-L else (a%d+d-L%d)%d
    s ≤ i ∧ d ∣ i-s := by
  intro s
  suffices hs : s ≤ i ∧ i % d = s % d from
    ⟨hs.1,(Nat.modEq_iff_dvd' hs.1).mp hs.2.symm⟩
  unfold s
  split
  next h =>
    have le : a-L ≤ i := by omega
    exact ⟨le, (show a-L ≡ i [MOD d] from (Nat.modEq_iff_dvd' le).2
      (by rw [show i-(a-L)=L+i-a by omega]; exact hv)).symm⟩
  next h =>
    have em : a % d = (L+i)%d := (Nat.modEq_iff_dvd' ha).mpr hv
    have r : (a%d+d-L%d)%d = i%d := by
      have ha' : a%d+d-L%d+L%d = a%d+d := by have := Nat.mod_lt L hd; omega
      have hc : a%d+d-L%d+L ≡ i+L [MOD d] := by
        change _ % d = _ % d
        rw [Nat.add_mod _ L, Nat.mod_add_mod, ha', Nat.add_mod_right, Nat.mod_mod, em, add_comm i]
      exact hc.add_right_cancel' L
    rw [r,Nat.mod_mod]
    exact ⟨Nat.mod_le _ _,rfl⟩

/-- A composite 6(L+i)+1 is struck by its least prime factor d. Since d²
is 1 modulo 6, the strike positions for d start at the index ⌊d²/6⌋. -/
lemma strike {d i M L : ℕ} (h : d.Prime) (hd : 5 ≤ d) (hdv : d ∣ 6*(L+i)+1)
    (hs : d^2 ≤ 6*(L+i)+1) (hi : i ≤ M) :
    let a := d*d/6
    let s := if L ≤ a then a-L else (a%d+d-L%d)%d
    (if M < s then 0 else
      ((((1 <<< (d * (M / d + 1))) - 1) / ((1 <<< d) - 1)) <<< s) : ℕ).testBit i = true := by
  intro a s
  have h2 : ¬2 ∣ d := fun hv => by have := (Nat.dvd_prime h).mp hv; omega
  have h3 : ¬3 ∣ d := fun hv => by have := (Nat.dvd_prime h).mp hv; omega
  have h6 : ¬d ∣ 6 := by
    rw [show 6 = 2*3 by decide, h.dvd_mul]
    rintro (hh|hh)
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
  have e : d*d%6 = 1 := by
    rw [Nat.mul_mod]
    rcases (show d%6 = 1 ∨ d%6 = 5 by omega) with e|e <;> rw [e]
  rw [pow_two] at hs
  have diff : 6*(L+i-d*d/6) = 6*(L+i)+1-d*d := by omega
  have dv : d ∣ L+i-d*d/6 := (h.dvd_mul.mp (show d ∣ 6*(L+i-d*d/6) by
    rw [diff]
    exact Nat.dvd_sub hdv (dvd_mul_right _ _))).resolve_left h6
  have hl : a ≤ L+i := by unfold a; omega
  obtain ⟨hsle, hsd⟩ : s ≤ i ∧ d ∣ i-s := offset h.pos hl dv
  obtain ⟨k,hk⟩ := hsd
  have bound : k ≤ M / d := (Nat.le_div_iff_mul_le h.pos).2 (by rw [mul_comm]; omega)
  rw [if_neg (by omega), Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hk]
  exact ⟨by omega, progression h.pos (by omega)⟩

lemma marked {xs : List ℕ} (f : ℕ → ℕ) {d i : ℕ} (hd : d ∈ xs)
    (hi : (f d).testBit i = true) :
    (xs.foldl (fun b x => b ||| f x) 0).testBit i = true := by
  induction xs using List.reverseRecOn with
  | nil => simp at hd
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_append.mp hd with h|h
    · exact Or.inl (ih h)
    · rw [List.mem_singleton.mp h] at hi
      exact Or.inr hi

/-- The mask retains only primes. We need only this direction for witnesses. -/
lemma sieve_sound {M B i L : ℕ} (P : ℕ → Bool)
    (hp : ∀ a : ℕ, 1 < a → a ≤ 6399 → (P a = true ↔ a.Prime)) (hB' : B ≤ 6399) (hB : 6*(L+M)+1 < B^2) :
    let ds := (List.range B).filter (fun d => decide (5 ≤ d ∧ P d = true))
    let bad := ds.foldl (fun (b : ℕ) d =>
      let a := d*d/6
      let s := if L ≤ a then a-L else (a%d+d-L%d)%d
      b ||| (if M < s then 0 else
        ((((1 <<< (d * (M / d + 1))) - 1) / ((1 <<< d) - 1)) <<< s))) 0
    let bits := (((1 : ℕ) <<< M) - 1) <<< 1
    (bits ^^^ (bits &&& bad)).testBit i = true → (6*(L+i)+1).Prime := by
  intro ds bad bits h
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  have good : bits.testBit i = true ∧ bad.testBit i = false := by
    cases a : bits.testBit i <;> cases b : bad.testBit i <;> simp [a,b] at h ⊢
  have hi := good.1
  unfold bits at hi
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hi
  have bd : 0 < i ∧ i ≤ M := by omega
  by_contra hn
  generalize he : (6*(L+i)+1).minFac = d
  have hd : d.Prime := he ▸ Nat.minFac_prime (by omega : 6*(L+i)+1 ≠ 1)
  have dv : d ∣ 6*(L+i)+1 := he ▸ Nat.minFac_dvd (6*(L+i)+1)
  have low : 5 ≤ d := by
    have := hd.two_le
    by_contra! hsmall
    interval_cases d <;> omega
  have sq : d^2 ≤ 6*(L+i)+1 := he ▸ Nat.minFac_sq_le_self (by omega) hn
  have lt : d < B := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have mem : d ∈ ds := List.mem_filter.mpr ⟨List.mem_range.mpr lt, decide_eq_true ⟨low,(hp d (by omega) (by omega)).mpr hd⟩⟩
  have hit : bad.testBit i = true := marked _ mem (strike hd low dv sq bd.2)
  exact Bool.false_ne_true (good.2.symm.trans hit)

-- Compute small primes directly. Through 6399 every composite has a
-- prime factor at most 79, so larger inputs need just one gcd.
set_option maxRecDepth 4096 in
lemma prime_test (a : ℕ) (ha : 1 < a) (hu : a ≤ 6399) :
    (if a ≤ 79 then a.Prime else a.gcd 3217644767340672907899084554130 = 1) ↔ a.Prime := by
  split
  · rfl
  next hlarge =>
    have prim : 3217644767340672907899084554130 = primorial 79 := by decide +kernel
    rw [prim, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro cp
      by_contra hn
      have sq := Nat.minFac_sq_le_self (by omega) hn
      have hp := Nat.minFac_prime (by omega : a ≠ 1)
      have le : a.minFac ≤ 79 := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 80 ≤ a.minFac from h) 2
        omega
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cp (Nat.minFac_dvd a)
        (hp.dvd_primorial_iff.mpr le))
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun h => hlarge (hp.dvd_primorial_iff.mp h))

/-- Take the smaller summand in each pair. A swap between different
pairs is impossible because the two summands differ modulo six. -/
lemma oriented (m j k : ℕ) (hne : j ≠ k)
    (hj : 1 ≤ j ∧ j ≤ m ∧ (6*j-1).Prime ∧ (6*(m-j)+1).Prime)
    (hk : 1 ≤ k ∧ k ≤ m ∧ (6*k-1).Prime ∧ (6*(m-k)+1).Prime) :
    2 ≤ numReps (6*m) := by
  let a (i : ℕ) := min (6*i-1) (6*(m-i)+1)
  let S := (range (6*m)).filter (fun p => 3 < p ∧ p < 6*m-p ∧ p.Prime ∧ (6*m-p).Prime)
  have mem (i : ℕ) (hi : 1 ≤ i ∧ i ≤ m ∧ (6*i-1).Prime ∧ (6*(m-i)+1).Prime) : a i ∈ S := by
    obtain ⟨hl,hu,hp,hq⟩ := hi
    have := hq.two_le
    unfold a S
    rw [mem_filter, mem_range]
    rcases le_total (6*i-1) (6*(m-i)+1) with h|h
    · rw [min_eq_left h, show 6*m-(6*i-1) = 6*(m-i)+1 by omega]
      exact ⟨by omega,by omega,by omega,hp,hq⟩
    · rw [min_eq_right h, show 6*m-(6*(m-i)+1) = 6*i-1 by omega]
      exact ⟨by omega,by omega,by omega,hq,hp⟩
  have ne : a j ≠ a k := by unfold a; omega
  have sub : ({a j,a k} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem j hj
    · rw [mem_singleton.mp hx]
      exact mem k hk
  exact (card_pair ne).symm.le.trans (card_le_card sub)

/-- The first mask records a witness, the second two distinct witnesses.
The new row is intersected with the old first mask before it is added. -/
lemma count_hits (primes m : ℕ) (js : List ℕ) (hn : js.Nodup) :
    let hits := js.foldl (fun (s : ℕ × ℕ) j =>
      let row := primes <<< j
      (s.1 ||| row, s.2 ||| (s.1 &&& row))) (0,0)
    let ok := fun j => j ≤ m ∧ primes.testBit (m-j) = true
    (hits.1.testBit m = true → ∃ j ∈ js, ok j) ∧
    (hits.2.testBit m = true → ∃ j ∈ js, ∃ k ∈ js, j ≠ k ∧ ok j ∧ ok k) := by
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton js a ih =>
    have hnd := List.nodup_append'.mp hn
    obtain ⟨one,two⟩ := ih hnd.1
    have ne (j : ℕ) (hj : j ∈ js) : j ≠ a := fun e => hnd.2.2 hj (List.mem_singleton.mpr e)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_or,
      Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h|h)
      · obtain ⟨j,hj,h⟩ := one h
        exact ⟨j,.inl hj,h⟩
      · exact ⟨a,.inr rfl,h⟩
    · rintro (h|⟨h,ha⟩)
      · obtain ⟨j,hj,k,hk,e,hj',hk'⟩ := two h
        exact ⟨j,.inl hj,k,.inl hk,e,hj',hk'⟩
      · obtain ⟨j,hj,hj'⟩ := one h
        exact ⟨j,.inl hj,a,.inr rfl,ne j hj,hj',ha⟩

/-- Check the sums 6(L+m) for U < m ≤ M. Bits i in the sieve represent
6(L+i)+1. A shift by j adds the complementary summand 6j−1.
B bounds trial divisors and J bounds the shifts. -/
lemma finite_of_check (M B J L U : ℕ) (hB : 6*(L+M)+1 < B^2) (hB' : B ≤ 6399) (hJ : 6*J ≤ 6399)
    (P : ℕ → Bool) (hp : ∀ a : ℕ, 1 < a → a ≤ 6399 → (P a = true ↔ a.Prime))
    (cert :
      let ds := (List.range B).filter (fun d => decide (5 ≤ d ∧ P d = true))
      let bad := ds.foldl (fun (b : ℕ) d =>
        let a := d*d/6
        let s := if L ≤ a then a-L else (a%d+d-L%d)%d
        b ||| (if M < s then 0 else
          ((((1 <<< (d * (M / d + 1))) - 1) / ((1 <<< d) - 1)) <<< s))) 0
      let bits := (((1 : ℕ) <<< M) - 1) <<< 1
      let primes := bits ^^^ (bits &&& bad)
      let js := (List.range J).filter (fun j => decide (1 ≤ j ∧ P (6*j-1) = true))
      let hits := js.foldl (fun (s : ℕ × ℕ) j =>
        let row := primes <<< j
        (s.1 ||| row, s.2 ||| (s.1 &&& row))) (0,0)
      let want := (((1 : ℕ) <<< (M-U)) - 1) <<< (U+1)
      want &&& hits.2 = want)
    (m : ℕ) (lo : U < m) (hi : m ≤ M) : 2 ≤ numReps (6*(L+m)) := by
  let ds := (List.range B).filter (fun d => decide (5 ≤ d ∧ P d = true))
  let bad := ds.foldl (fun (b : ℕ) d =>
    let a := d*d/6
    let s := if L ≤ a then a-L else (a%d+d-L%d)%d
    b ||| (if M < s then 0 else
      ((((1 <<< (d * (M / d + 1))) - 1) / ((1 <<< d) - 1)) <<< s))) 0
  let bits := (((1 : ℕ) <<< M) - 1) <<< 1
  let primes := bits ^^^ (bits &&& bad)
  let js := (List.range J).filter (fun j => decide (1 ≤ j ∧ P (6*j-1) = true))
  let hits := js.foldl (fun (s : ℕ × ℕ) j =>
    let row := primes <<< j
    (s.1 ||| row, s.2 ||| (s.1 &&& row))) (0,0)
  let want := (((1 : ℕ) <<< (M-U)) - 1) <<< (U+1)
  change want &&& hits.2 = want at cert
  have hw : want.testBit m = true := by
    unfold want
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  have twice : hits.2.testBit m = true := by
    have h := congrArg (fun z : ℕ => z.testBit m) cert
    simpa only [Nat.testBit_and, hw, Bool.true_and] using h
  have nd : js.Nodup := List.nodup_range.filter _
  obtain ⟨j,hj,k,hk,ne,okj,okk⟩ := (count_hits primes m js nd).2 twice
  have valid (x : ℕ) (hx : x ∈ js) (ok : x ≤ m ∧ primes.testBit (m-x) = true) :
      1 ≤ x ∧ x ≤ L+m ∧ (6*x-1).Prime ∧ (6*(L+m-x)+1).Prime := by
    simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    rw [show L+m-x = L+(m-x) by omega]
    exact ⟨hx.2.1,by omega,(hp _ (by omega) (by omega)).mp hx.2.2,
      sieve_sound P hp hB' hB ok.2⟩
  exact oriented (L+m) j k ne (valid j hj okj) (valid k hk okk)

-- The twenty windows overlap by 170 indices, so at each new target all
-- shifts j < 170 have their complementary index inside the current window.
-- Only the first window has to start at m = 11 (the sum 66).
set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
lemma finite_block (b : Fin 20) (m : ℕ) (lo : (if b.val = 0 then 10 else 170) < m)
    (hi : m ≤ 210170) : 2 ≤ numReps (6*(210000*b.val + m)) := by
  refine finite_of_check 210170 5050 170 (210000*b.val) (if b.val = 0 then 10 else 170)
    (by omega) (by decide) (by decide)
    (fun a => decide (if a ≤ 79 then a.Prime else a.gcd 3217644767340672907899084554130 = 1))
    (by intro a ha hu; rw [decide_eq_true_eq]; exact prime_test a ha hu) ?_ m lo hi
  fin_cases b <;> decide +kernel

lemma finite_pairs (n : ℕ) (hn : 62 < n) (h6 : n%6=0) (hu : n ≤ 25200000) :
    2 ≤ numReps n := by
  let b : Fin 20 := ⟨(n/6-171)/210000, by omega⟩
  let m := n/6 - 210000*b.val
  have hh := finite_block b m (by dsimp only [m,b]; split <;> omega) (by dsimp only [m,b]; omega)
  rwa [show 6*(210000*b.val + m) = n by dsimp only [m,b]; omega] at hh

/-- After removing the least prime factor, a composite cofactor would
force the number to be at least the cube of that least factor. -/
lemma rough_sign {a n : ℕ} (ha : 3 < a) (han : a < n) (hr : n < a.minFac ^ 3) :
    liouville a = if a.Prime then -1 else 1 := by
  have sign (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  split
  · exact sign a ‹_›
  next h =>
    let d := a.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    obtain ⟨b, hb⟩ : d ∣ a := Nat.minFac_dvd a
    have b0 : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (by omega : 0 < a) : 0 < d*b)
    have b1 : b ≠ 1 := by
      intro he
      rw [he, mul_one] at hb
      exact h (hb.symm ▸ hd)
    have pb : b.Prime := by
      by_contra hnp
      have bd : d ≤ b.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime b1).two_le
          (dvd_trans (Nat.minFac_dvd b) (show b ∣ a by rw [hb]; exact dvd_mul_left _ _))
      have sq : d^2 ≤ b := (Nat.pow_le_pow_left bd 2).trans (Nat.minFac_sq_le_self b0 hnp)
      have lo : d^3 ≤ a := by
        calc
          _ = d * d^2 := pow_succ' d 2
          _ ≤ d * b := Nat.mul_le_mul_left d sq
          _ = a := hb.symm
      exact (han.trans hr).not_ge lo
    rw [hb, liouville_apply_mul, sign d hd, sign b pb]
    norm_num

/-- The signed sum has weight four at a prime pair and zero elsewhere. -/
lemma parity_identity (n : ℕ) (S : Finset ℕ)
    (hs : ∀ a ∈ S, 3 < a ∧ a < n-a ∧ n < a.minFac^3 ∧ n < (n-a).minFac^3) :
    (S.card : ℤ) - (∑ a ∈ S, (liouville a + liouville (n-a))) +
        (∑ a ∈ S, liouville a * liouville (n-a)) =
      4 * ((S.filter (fun a => a.Prime ∧ (n-a).Prime)).card : ℤ) := by
  rw [natCast_card_filter, Finset.mul_sum]
  have hcard : (S.card : ℤ) = ∑ _a ∈ S, (1 : ℤ) := by simp
  rw [hcard, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hl,hu,hp,hq⟩ := hs a ha
  rw [rough_sign hl (by omega) hp,rough_sign (by omega) (by omega) hq]
  by_cases h : a.Prime <;> by_cases k : (n-a).Prime <;> norm_num [h,k]

/-- Lower bound on the number of pairs left by the two sieves. -/
def H1 : Prop := ∀ n : ℕ, 25200000 < n → n % 6 = 0 →
  let S := (range n).filter (fun a =>
    3 < a ∧ a < n-a ∧ n < a.minFac^3 ∧ n < (n-a).minFac^3)
  17 ≤ S.card

/-- Upper bound on the sum of the two marginal Liouville sums. -/
def H2 : Prop := ∀ n : ℕ, 25200000 < n → n % 6 = 0 →
  let S := (range n).filter (fun a =>
    3 < a ∧ a < n-a ∧ n < a.minFac^3 ∧ n < (n-a).minFac^3)
  2 * (∑ a ∈ S, (liouville a + liouville (n-a))) ≤ (S.card : ℤ)

/-- One-sided correlation bound on the same sifted set. -/
def H3 : Prop := ∀ n : ℕ, 25200000 < n → n % 6 = 0 →
  let S := (range n).filter (fun a =>
    3 < a ∧ a < n-a ∧ n < a.minFac^3 ∧ n < (n-a).minFac^3)
  0 ≤ (S.card : ℤ) + 4 * (∑ a ∈ S, liouville a * liouville (n-a))

-- For the sifted count R, H2 and H3 leave at least R/4 in the signed
-- identity. By H1 this exceeds 4, so one prime pair cannot suffice.
theorem main : H1 → H2 → H3 → OMA.R_oeis_a231903_R1.H1 := by
  intro size first corr n hn _ h6 one
  by_cases small : n ≤ 25200000
  · have := finite_pairs n hn h6 small
    omega
  let S := (range n).filter (fun a =>
    3 < a ∧ a < n-a ∧ n < a.minFac^3 ∧ n < (n-a).minFac^3)
  have ident := parity_identity n S (fun _ ha => (mem_filter.mp ha).2)
  have bound : (S.filter (fun a => a.Prime ∧ (n-a).Prime)).card ≤ numReps n := by
    apply card_le_card
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hr,hl,hu,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hr,hl,hu,hp⟩
  have large := size n (by omega) h6
  have bias := first n (by omega) h6
  have cross := corr n (by omega) h6
  change 17 ≤ S.card at large
  change 2 * (∑ a ∈ S, (liouville a + liouville (n-a))) ≤ (S.card : ℤ) at bias
  change 0 ≤ (S.card : ℤ) + 4 * (∑ a ∈ S, liouville a * liouville (n-a)) at cross
  omega

end OMA.R_oeis_a231903_R1_H1_R2

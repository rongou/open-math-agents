import OMAReductions.R_oeis_a339709_R1

-- Step oeis-a339709.R1.H3: hypothesis H3 of reduction oeis-a339709.R1
-- Credit: @mkahugu
-- Reuses the kernel-reducible bitset pulses sieve and PLift evaluation pattern
-- of @Genbox from proofs/OeisA111291.colton_conjecture.R1.H1.lean.
--
-- Method: every count n <= 800 (n != 12) is attained by some even 2 * k <= 18160.
-- We build two 18161-bit masks: oddPrimeMask (via a bitset sieve over the 31 odd
-- primes <= 131) and revSemiMask (odd semiprimes <= 18160, bit-reversed around 18160).
-- For each k <= 9080, oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k)) has bit p
-- set iff p < 2 * k is an odd prime and 2 * k - p is a semiprime. We count its bits
-- in O(1) GMP ops via 16-bit SWAR popcount modulo 65535 and verify all 800 witnesses
-- via decide +kernel against an explicit witness table.

namespace A339709H3

open Finset
open OMA.S_oeis_a339709

private def fromWords : List Nat → Nat
  | [] => 0
  | w :: ws => w ||| (fromWords ws <<< 512)

-- Bitset sieve for odd primes up to 18160 (after @Genbox in
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean).

private def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

private lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len + 1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat) ^ step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat) ^ step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

private lemma pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

private def smallOddPrimes : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131
]

private lemma smallOddPrimes_props :
    ∀ p ∈ smallOddPrimes, p.Prime ∧ p ≠ 2 ∧ p ≤ 131 := by
  decide +kernel

private lemma smallOddPrimes_complete :
    ∀ p : Fin 135, p.val.Prime → p.val ≠ 2 → p.val ∈ smallOddPrimes := by
  decide +kernel

private def multMask (p : Nat) : Nat :=
  pulses p (18160 / p - 1) <<< (2 * p)

private lemma multMask_bit {p i : Nat} (hp : 2 ≤ p) (hple : p ≤ 131)
    (hi : i ≤ 18160) (hi0 : 0 < i) :
    (multMask p).testBit i = true ↔ p ∣ i ∧ p ≠ i := by
  unfold multMask
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulses_bit (by omega)]
  constructor
  · rintro ⟨hle, j, _, he⟩
    refine ⟨⟨j + 2, ?_⟩, ?_⟩
    · rw [Nat.mul_add]
      omega
    · omega
  · rintro ⟨⟨m, rfl⟩, hne⟩
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp at hi0
      · simp at hne
      · omega
    have hml : m ≤ 18160 / p :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hi)
    have hdiv : 2 ≤ 18160 / p :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hle2p : 2 * p ≤ p * m := by
      have := Nat.mul_le_mul_left p hm2
      omega
    refine ⟨hle2p, m - 2, by omega, ?_⟩
    have hsub := Nat.mul_sub p m 2
    omega

private def rejectMask : List Nat → Nat
  | [] => 0
  | p :: ps => multMask p ||| rejectMask ps

private lemma rejectMask_bit {i : Nat} (hi : i ≤ 18160) (hi0 : 0 < i)
    (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 131) :
    (rejectMask ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ i ∧ p ≠ i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    have hp := hps p (by simp)
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, multMask_bit hp.1 hp.2 hi hi0,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

private def oddBox : Nat :=
  pulses 2 9079 <<< 3

private lemma oddBox_bit (i : Nat) :
    oddBox.testBit i = true ↔ 3 ≤ i ∧ i ≤ 18160 ∧ i % 2 = 1 := by
  unfold oddBox
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulses_bit (by decide)]
  constructor
  · rintro ⟨h3, j, hj, he⟩
    omega
  · rintro ⟨h3, hle, hodd⟩
    exact ⟨h3, (i - 3) / 2, by omega, by omega⟩

private def oddPrimeMaskSpec : Nat :=
  oddBox ^^^ (oddBox &&& rejectMask smallOddPrimes)

private lemma oddPrimeMaskSpec_bit (i : Nat) :
    oddPrimeMaskSpec.testBit i = true ↔ i ≤ 18160 ∧ i.Prime ∧ i ≠ 2 := by
  unfold oddPrimeMaskSpec
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases hb : oddBox.testBit i
  · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
    rintro ⟨hle, hp, hne2⟩
    have hodd : i % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    have h3 : 3 ≤ i := by
      have := hp.two_le
      omega
    have ht := (oddBox_bit i).mpr ⟨h3, hle, hodd⟩
    rw [hb] at ht
    cases ht
  · simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true']
    obtain ⟨h3, hle, hodd⟩ := (oddBox_bit i).mp hb
    have hps : ∀ p ∈ smallOddPrimes, 2 ≤ p ∧ p ≤ 131 := fun p hp => by
      have h := smallOddPrimes_props p hp
      exact ⟨h.1.two_le, h.2.2⟩
    have hrej := rejectMask_bit hle (by omega) smallOddPrimes hps
    rw [← Bool.not_eq_true, hrej]
    constructor
    · intro hno
      refine ⟨hle, ?_, by omega⟩
      by_contra hnot
      have hmp : i.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : i.minFac ^ 2 ≤ i := Nat.minFac_sq_le_self (by omega) hnot
      have hlt : i.minFac < 135 := by
        by_contra hge
        have : 135 ^ 2 ≤ i.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hne2 : i.minFac ≠ 2 := by
        intro h2
        have hd : 2 ∣ i := h2 ▸ i.minFac_dvd
        omega
      have hmem : i.minFac ∈ smallOddPrimes :=
        smallOddPrimes_complete ⟨i.minFac, hlt⟩ hmp hne2
      exact hno ⟨i.minFac, hmem, i.minFac_dvd,
        ne_of_lt ((Nat.not_prime_iff_minFac_lt (by omega)).mp hnot)⟩
    · rintro ⟨_, hp, _⟩ ⟨p, hpmem, hdvd, hne⟩
      have hp2 : 2 ≤ p := (smallOddPrimes_props p hpmem).1.two_le
      exact hne ((Nat.dvd_prime_two_le hp hp2).mp hdvd)

private def oddPrimeMask : Nat := fromWords [
  0x208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8,
  0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00,
  0x808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a008280,
  0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a2000002882000020082822822000880880822080,
  0x20a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020,
  0x820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a008002002202000280080000,
  0xa00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a2800002022020800882002880000020002802000020880,
  0x28008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200,
  0x820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a200082280008008,
  0x820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a0002000,
  0x800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000,
  0x8028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a288280,
  0x200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a0000020080080,
  0x808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028,
  0x220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a000280200280200080000002088202008288002080200,
  0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a2002000882000880882,
  0x8220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000,
  0x208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a080280088000088000202082208008208,
  0x28000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a2000020002800820,
  0x8008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820,
  0x8220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a002000288082088,
  0x220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a0800082820802080000000802020080002,
  0x800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200,
  0x220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a,
  0x808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a2000000880020800002002,
  0x20020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200,
  0x808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a088002,
  0x8a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a0,
  0x8008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820,
  0x8020000a00820808028020a08800020208020000820800200200200a080200082008082200202000008002200000008002002088080208000002088080280008,
  0x800000000820208208800208200200a28800000000008808820028a00200800820000a0020080802000800080022000020820080880080020020080822002,
  0x20020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220,
  0x208808000000800a08008000008000008800820020000008828000200220a000280080088000000208202080002008000002082200000288002082208000000,
  0x20228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a0,
  0xa08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00,
  0x208028828000020200200028028a00000020000028220800a00008020a
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def oddPrimeMask_ok : PLift (oddPrimeMask = oddPrimeMaskSpec) := ⟨by decide +kernel⟩

private lemma oddPrimeMask_bit (i : Nat) :
    oddPrimeMask.testBit i = true ↔ i ≤ 18160 ∧ i.Prime ∧ i ≠ 2 := by
  rw [oddPrimeMask_ok.down, oddPrimeMaskSpec_bit]

-- Reversed bitset of odd semiprimes <= 18160: bit (18160 - m) is set iff
-- m <= 18160 is odd and ArithmeticFunction.cardFactors m = 2.

private lemma cardFactors_eq_two_iff (m : Nat) :
    ArithmeticFunction.cardFactors m = 2 ↔ ∃ a b, a.Prime ∧ b.Prime ∧ a ≤ b ∧ m = a * b := by
  constructor
  · intro h
    rw [ArithmeticFunction.cardFactors_apply] at h
    have hm0 : m ≠ 0 := by
      intro hz
      subst hz
      simp at h
    rcases List.length_eq_two.mp h with ⟨a, b, hab⟩
    have ha : a.Prime :=
      Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [hab])
    have hb : b.Prime :=
      Nat.prime_of_mem_primeFactorsList (show b ∈ m.primeFactorsList by simp [hab])
    have hprod : m = a * b := by
      have hp := Nat.prod_primeFactorsList hm0
      rw [hab] at hp
      simpa using hp.symm
    rcases le_total a b with hle | hle
    · exact ⟨a, b, ha, hb, hle, hprod⟩
    · exact ⟨b, a, hb, ha, hle, by rw [hprod, Nat.mul_comm]⟩
  · rintro ⟨a, b, ha, hb, _, rfl⟩
    rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime ha,
      ArithmeticFunction.cardFactors_apply_prime hb]

private def revSemiAux (pm p : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let q := p + 2 * n
    let acc' := if pm.testBit q then acc ||| (1 <<< (18160 - p * q)) else acc
    revSemiAux pm p n acc'

private lemma revSemiAux_bit (pm p : Nat) :
    ∀ n acc j,
      (revSemiAux pm p n acc).testBit j = true ↔
        acc.testBit j = true ∨
          ∃ r < n, pm.testBit (p + 2 * r) = true ∧ j = 18160 - p * (p + 2 * r) := by
  intro n
  induction n with
  | zero =>
    intro acc j
    simp [revSemiAux]
  | succ n ih =>
    intro acc j
    simp only [revSemiAux]
    rw [ih]
    cases hq : pm.testBit (p + 2 * n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r, by omega, hpm, hj⟩
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · by_cases hrn : r = n
          · subst hrn
            rw [hq] at hpm
            cases hpm
          · exact Or.inr ⟨r, by omega, hpm, hj⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ((h | ⟨hle, hsub⟩) | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨n, by omega, hq, by omega⟩
        · exact Or.inr ⟨r, by omega, hpm, hj⟩
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hrn : r = n
          · subst hrn
            exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr ⟨r, by omega, hpm, hj⟩

private def revSemiForPrime (pm p : Nat) : Nat :=
  revSemiAux pm p ((18160 / p - p) / 2 + 1) 0

private def revSemiSpec (pm : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => revSemiForPrime pm p ||| revSemiSpec pm ps

private lemma revSemiSpec_bit (pm : Nat) (ps : List Nat) (j : Nat) :
    (revSemiSpec pm ps).testBit j = true ↔
      ∃ p ∈ ps, ∃ r < (18160 / p - p) / 2 + 1,
        pm.testBit (p + 2 * r) = true ∧ j = 18160 - p * (p + 2 * r) := by
  induction ps with
  | nil => simp [revSemiSpec]
  | cons p ps ih =>
    rw [revSemiSpec, Nat.testBit_or, Bool.or_eq_true, revSemiForPrime, revSemiAux_bit, ih]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hr⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hr⟩
    · rintro ⟨q, rfl | hq, hr⟩
      · exact Or.inl hr
      · exact Or.inr ⟨q, hq, hr⟩

private def revSemiMask : Nat := fromWords [
  0x28028208022a288a0820020a008002a8a88020a088a802802082a828820208a08020000802228088000000828200aa00a800080082020a200a22a0008088022a,
  0x82a808808a0000880282a08882aa00a28828a00008a202002a0880820a80000022028080802820a0a0080800202008882a80220a8822002a080a22088002a2a,
  0x200a0802022a02808080222aa20a22028800a88a08a28800800008820a28a888000080088a20002888aa80a880020a02800200220080a2a202228002028000a8,
  0x8208002a288a020a8000a820808000aa022a0820a282a802a80a2a002222802082022082088020a0a8080a2080020822aa808802282000a2820280aa8808a08,
  0x82802200800082000888888aa2a82800000020820802a008000222808aa2808820a002028208a0802a20a2820828082080a208a280002a8a800000288002088,
  0x8282082a02080202882200a0820028800a0a002a280800000008828200800222208800200008282082280208888020080282202a08880080a0a08822208002a2,
  0x2aa00a20a88202200200202208828a080a0202000200088800808a8220a2000808088a82028080082a280a8008080082a020a8282a8aa02220880282020a0200,
  0x888008a280a8a20a08800002aa022aa02a08a20208a000a8a288a0820208a080008200a82a220aa00a82000800822802820028828280828a082200080000280,
  0x2888a0200820228008020aaa028a200020000a8000000820a880082880228080a8a2002822880a00000820800a0a028022a2a880a820aa800802aa000a820020,
  0xa20882a808a8080820a20882800880888000282822802222002080a0a8028820a202220080a08a080a820aa8020020228222888208202200a08220a80a22a0a,
  0x2800000a20200820022a00020a80202288200a220a08282020a08082228288a2a0880028a0208202a0022a08a02200008000a08008208800880a080020a82200,
  0x8a0a02020aaa200aa8200000200228a0228000a028a2820880a208a80200000282220a80228a000a0008828a2008a8022200a002022080280a088000200820a0,
  0x28808028a880a2a288080a022020020a02a22822aa00200a00a000a08a082a2a80a800a2880000200800a0228800828808288228008000a0082a000208a0a088,
  0xa008aaa0a20802800808080a02aa20002800a208802002a8822a282a022880082022800a0280a2800020a88a00a2820a82a00888820082080882a880a080020,
  0xa08a80020a20088a22a08808aa20022080820008a882080a8a8800a080a882000a2a082800a200808a28aa0002a0a0000a88000a88228280a0020200a2808802,
  0x80a2aaa8a002282a808082820088a80080088aa08200a00802280228208208a80a0a008008800a0020a02022020000aa00a2202a0888aaa28a00208a20000280,
  0x800828808a8082282020088a8a880088202a0802008822222a28022200a208002200080aaa02880008a00880020008208028800800aa200888002a2008a88,
  0xa08000008a08082800a20288020a800a8a20808822a2a020022820028022008880208208a80288222200028028a08002820020a8280022882002a000200008a0,
  0x8008a0828228a2a22a0200a0008a888220222080282288008a0028a880002020008a080202020a020a0888022880888000002020a0028288a02228a8820220,
  0x800028000882a0a88a0a28080a22a00aa08aa20a200280800280aaaa088a000800a888a20802200002a0a820020800280820822a28a20a0228020202a2a88000,
  0x822a22228a08028200200a08088200200200202020000088808aa02a88022a0a02020000800a208080a0a20028a82a2022822820222800a22a02000022a208a0,
  0x8808002288a00800008200822208082028888280a22808228a002a8202a0aa8880aa02a002a80008202a080a2088a8a00a202028222002a0028a208a02208a8,
  0xa0a0a222020a8a2802a220002a08a28a20220aa8000a00000228a008a88a0a228080022208200080220800a0220a88028800200a8a80a80022220008800282a8,
  0x800028208a0a800a882202a8a0a20a8a8888a2028080a02082088a0002282a020020802a828028aa800280002082a880282000a0828000820028282800002082,
  0xa220820800a0200008a0020228888008888008a000082a8800820022a00aa0aaa02a8808000222080000222080a0a02020a28a288008822082000088020a0000,
  0x8aa22080a8208022200200200020202028880882008028808808828a0200aa80820022a08a0820a88882022282082a000088a2a22808020820822882a020888a,
  0xa02820280a8a082082a8028222088082a020280a8020000aa8800a200a8a008a08288202a800a002820088a00288a880202a8280828a0880200202028282aa2,
  0x2a0a888020a88020282a0800800288088aa008aa8208008000028a28020a080022008a882a80020a820020a00a28a80208022008028000a8028a222228aa8028,
  0x80200880a800880a2a008a08228220a200a2000808288828080a000028200a080202822a02000082282a808a802220a0022a08000822820200088a20208a080,
  0x2aa02220288022228008808280280a0aa082a0208088a22a00a08802a222208828288082aaa20880228222aa0800802088a0a020220a282000a888a822a0088,
  0x2000a02aa282000082a08000022002082028a0208a0a0a02a2a28828aa0008808002a2a88828022822022a00a0a80808008000088000a00a02200a802820a000,
  0x2800aa2200a8082aa0a8808000202a820822a280aa800aa2808a820008002802808aa020028800020a800a220000282a0a288a0a228082a02a00088882020228,
  0x228008082000a80088a2aa2820a022aa88a822800008800088888800008828880282880020a880808a002000020282a0a20802828aa00222880222208208a880,
  0xa02220288a82220a800220a0a0008a02008a288088a008220a2288082088a02220002008a202a0208a8000280222800aa8a80a0a80800a222a20202000a20a8a,
  0x28820a00002a22a8802a28228002088208802a0222a8020080a28000a80888888822a028a82828208082a0a0800200208a00082002a028a82a22088a0208088,
  0x820880a200a28088080a2a000222a0880a8022808082a000a88aa80028
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def revSemiMask_ok :
    PLift (revSemiMask = revSemiSpec oddPrimeMask smallOddPrimes) := ⟨by decide +kernel⟩

private lemma revSemiMask_bit (j : Nat) :
    revSemiMask.testBit j = true ↔
      ∃ m ≤ 18160, m % 2 = 1 ∧ ArithmeticFunction.cardFactors m = 2 ∧ j = 18160 - m := by
  rw [revSemiMask_ok.down, revSemiSpec_bit]
  constructor
  · rintro ⟨p, hpmem, r, hr, hqbit, hj⟩
    obtain ⟨hp, hpne2, hple⟩ := smallOddPrimes_props p hpmem
    obtain ⟨hqle, hq, hqne2⟩ := (oddPrimeMask_bit (p + 2 * r)).mp hqbit
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hpne2
      · exact h
    have hqodd : (p + 2 * r) % 2 = 1 := by omega
    have hpdiv : p ≤ 18160 / p := by
      have hp2 : p * p ≤ 18160 := by
        have := Nat.mul_le_mul hple hple
        omega
      exact (Nat.le_div_iff_mul_le hp.pos).mpr hp2
    have hqdiv : p + 2 * r ≤ 18160 / p := by omega
    have hmle : p * (p + 2 * r) ≤ 18160 := by
      have h1 := Nat.mul_le_mul_left p hqdiv
      have h2 := Nat.mul_div_le 18160 p
      omega
    have hmodd : (p * (p + 2 * r)) % 2 = 1 := by
      rw [Nat.mul_mod, hpodd, hqodd]
    refine ⟨p * (p + 2 * r), hmle, hmodd, ?_, hj⟩
    exact (cardFactors_eq_two_iff _).mpr ⟨p, p + 2 * r, hp, hq, by omega, rfl⟩
  · rintro ⟨m, hmle, hmodd, hcf, hj⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := (cardFactors_eq_two_iff m).mp hcf
    have hane2 : a ≠ 2 := by
      rintro rfl
      omega
    have hbne2 : b ≠ 2 := by
      rintro rfl
      omega
    have haodd : a % 2 = 1 := by
      rcases ha.eq_two_or_odd with rfl | h
      · exact absurd rfl hane2
      · exact h
    have hbodd : b % 2 = 1 := by
      rcases hb.eq_two_or_odd with rfl | h
      · exact absurd rfl hbne2
      · exact h
    have ha135 : a < 135 := by
      by_contra hge
      have h1 : 135 * 135 ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
      have h2 : a * a ≤ a * b := Nat.mul_le_mul_left a hab
      omega
    have hamem : a ∈ smallOddPrimes := smallOddPrimes_complete ⟨a, ha135⟩ ha hane2
    have hble : b ≤ 18160 := by
      have := Nat.mul_le_mul_right b ha.one_le
      omega
    have hbdiv : b ≤ 18160 / a :=
      (Nat.le_div_iff_mul_le ha.pos).mpr (by simpa [Nat.mul_comm] using hmle)
    refine ⟨a, hamem, (b - a) / 2, by omega, ?_, ?_⟩
    · have heq : a + 2 * ((b - a) / 2) = b := by omega
      rw [heq]
      exact (oddPrimeMask_bit b).mpr ⟨hble, hb, hbne2⟩
    · have heq : a + 2 * ((b - a) / 2) = b := by omega
      rw [heq]
      exact hj

private lemma pairMask_bit {k : Nat} (hk : k ≤ 9080) (p : Nat) :
    (oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))).testBit p = true ↔
      p < 2 * k ∧ p.Prime ∧ p ≠ 2 ∧ ArithmeticFunction.cardFactors (2 * k - p) = 2 := by
  rw [Nat.testBit_and, Bool.and_eq_true, oddPrimeMask_bit, Nat.testBit_shiftRight, revSemiMask_bit]
  constructor
  · rintro ⟨⟨_, hp, hne2⟩, ⟨m, hmle, hmodd, hcf, heq⟩⟩
    have hmpos : 0 < m := by omega
    have hlt : p < 2 * k := by omega
    have hsub : 2 * k - p = m := by omega
    rw [hsub]
    exact ⟨hlt, hp, hne2, hcf⟩
  · rintro ⟨hlt, hp, hne2, hcf⟩
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    refine ⟨⟨by omega, hp, hne2⟩, ⟨2 * k - p, by omega, by omega, hcf, by omega⟩⟩

-- 16-bit SWAR popcount modulo 65535 for bitsets of width 18176 = 16 * 1136.

private def packed (w len : Nat) (f : Nat → Nat) : Nat :=
  ∑ j ∈ range len, f j * 2 ^ (w * j)

private lemma packed_lt {w len : Nat} (f : Nat → Nat) (hf : ∀ j < len, f j < 2 ^ w) :
    packed w len f < 2 ^ (w * len) := by
  induction len with
  | zero => simp [packed]
  | succ len ih =>
    unfold packed at *
    rw [sum_range_succ]
    have hprev := ih (fun j hj => hf j (by omega))
    have hlast : f len + 1 ≤ 2 ^ w := hf len (by omega)
    have hmul : (f len + 1) * 2 ^ (w * len) ≤ 2 ^ w * 2 ^ (w * len) :=
      Nat.mul_le_mul_right _ hlast
    rw [Nat.add_mul, one_mul] at hmul
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * len))]
    omega

private lemma packed_testBit {w len : Nat} (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ j < len, f j < 2 ^ w) (i : Nat) :
    (packed w len f).testBit i = if i / w < len then (f (i / w)).testBit (i % w) else false := by
  induction len with
  | zero => simp [packed]
  | succ len ih =>
    have hprev_lt : packed w len f < 2 ^ (w * len) := packed_lt f (fun j hj => hf j (by omega))
    have hsplit : packed w (len + 1) f = (f len <<< (w * len)) ||| packed w len f := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt hprev_lt, Nat.shiftLeft_eq]
      unfold packed
      rw [sum_range_succ, Nat.add_comm]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun j hj => hf j (by omega))]
    by_cases hlt : i / w < len
    · have hi_lt : i < w * len := by
        have hdm := Nat.div_add_mod i w
        have hml : i % w < w := Nat.mod_lt i hw
        have h1 : w * (i / w + 1) ≤ w * len := Nat.mul_le_mul_left w (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have hge_false : decide (w * len ≤ i) = false := decide_eq_false (by omega)
      have hlt' : i / w < len + 1 := by omega
      simp [hlt, hlt', hge_false]
    · have hi_ge : w * len ≤ i := by
        have hdm := Nat.div_add_mod i w
        have h1 : w * len ≤ w * (i / w) := Nat.mul_le_mul_left w (by omega)
        omega
      simp only [hlt, ↓reduceIte, Bool.or_false, decide_eq_true hi_ge, Bool.true_and]
      by_cases heq : i / w = len
      · have hsub : i - w * len = i % w := by
          have hdm := Nat.div_add_mod i w
          rw [heq] at hdm
          omega
        simp [heq, hsub]
      · have hnot : ¬ (i / w < len + 1) := by omega
        simp only [hnot, ↓reduceIte]
        have hge : w ≤ i - w * len := by
          have hdm := Nat.div_add_mod i w
          have h1 : w * (len + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        have hlt2 : f len < 2 ^ (i - w * len) :=
          lt_of_lt_of_le (hf len (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
        exact Nat.testBit_lt_two_pow hlt2

private lemma swarMask_eq_packed (w K : Nat) (hw : 0 < w) :
    (2 ^ w - 1) * pulses (2 * w) K = packed (2 * w) K (fun _ => 2 ^ w - 1) := by
  unfold pulses packed
  have hbase : 2 ≤ (2 : Nat) ^ (2 * w) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 2 * w by omega)
  rw [← Nat.geomSum_eq hbase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.pow_mul]

private lemma testBit_two_pow_sub_one (w r : Nat) :
    (2 ^ w - 1).testBit r = decide (r < w) := by
  have h1 : 2 ^ w - 1 = pulses 1 w := by
    unfold pulses
    simp
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [pulses_bit (by decide), decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hr
    exact ⟨r, hr, by omega⟩

private lemma swarStep {w K : Nat} (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ j < 2 * K, f j < 2 ^ w) :
    let x := packed w (2 * K) f
    let m := (2 ^ w - 1) * pulses (2 * w) K
    (x &&& m) + ((x >>> w) &&& m) = packed (2 * w) K (fun j => f (2 * j) + f (2 * j + 1)) := by
  intro x m
  have hw2 : 0 < 2 * w := by omega
  have hpow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hm_eq : m = packed (2 * w) K (fun _ => 2 ^ w - 1) := swarMask_eq_packed w K hw
  have hm_bd : ∀ j < K, 2 ^ w - 1 < 2 ^ (2 * w) :=
    fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) hpow
  have hlo : x &&& m = packed (2 * w) K (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hm_eq,
      packed_testBit hw f hf i,
      packed_testBit hw2 (fun _ => 2 ^ w - 1) hm_bd i,
      packed_testBit hw2 (fun j => f (2 * j)) (fun j hj => (hf (2 * j) (by omega)).trans hpow) i]
    by_cases hq : i / (2 * w) < K
    · simp only [hq, ↓reduceIte, testBit_two_pow_sub_one]
      by_cases hr : i % (2 * w) < w
      · have hdecomp : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by
          have hdm := Nat.div_add_mod i (2 * w)
          rw [← Nat.mul_assoc, Nat.mul_comm w 2]
          exact hdm.symm
        have hdiv : i / w = 2 * (i / (2 * w)) := by
          calc i / w = (w * (2 * (i / (2 * w))) + i % (2 * w)) / w := congrArg (· / w) hdecomp
            _ = 2 * (i / (2 * w)) + i % (2 * w) / w := Nat.mul_add_div hw _ _
            _ = 2 * (i / (2 * w)) := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : i % w = i % (2 * w) := by
          calc i % w = (w * (2 * (i / (2 * w))) + i % (2 * w)) % w := congrArg (· % w) hdecomp
            _ = i % (2 * w) % w := Nat.mul_add_mod _ _ _
            _ = i % (2 * w) := Nat.mod_eq_of_lt hr
        have hlt2 : 2 * (i / (2 * w)) < 2 * K := by omega
        rw [hdiv, hmod]
        simp [hr, hlt2]
      · simp only [decide_eq_false hr, Bool.and_false]
        have hlt2 : f (2 * (i / (2 * w))) < 2 ^ (i % (2 * w)) :=
          lt_of_lt_of_le (hf (2 * (i / (2 * w))) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp [hq]
  have hhi : (x >>> w) &&& m = packed (2 * w) K (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hm_eq,
      packed_testBit hw f hf (w + i),
      packed_testBit hw2 (fun _ => 2 ^ w - 1) hm_bd i,
      packed_testBit hw2 (fun j => f (2 * j + 1))
        (fun j hj => (hf (2 * j + 1) (by omega)).trans hpow) i]
    by_cases hq : i / (2 * w) < K
    · simp only [hq, ↓reduceIte, testBit_two_pow_sub_one]
      by_cases hr : i % (2 * w) < w
      · have hdecomp : w + i = w * (2 * (i / (2 * w)) + 1) + i % (2 * w) := by
          have hdm := Nat.div_add_mod i (2 * w)
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm w 2]
          omega
        have hdiv : (w + i) / w = 2 * (i / (2 * w)) + 1 := by
          calc (w + i) / w
              = (w * (2 * (i / (2 * w)) + 1) + i % (2 * w)) / w := congrArg (· / w) hdecomp
            _ = (2 * (i / (2 * w)) + 1) + i % (2 * w) / w := Nat.mul_add_div hw _ _
            _ = 2 * (i / (2 * w)) + 1 := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : (w + i) % w = i % (2 * w) := by
          calc (w + i) % w
              = (w * (2 * (i / (2 * w)) + 1) + i % (2 * w)) % w := congrArg (· % w) hdecomp
            _ = i % (2 * w) % w := Nat.mul_add_mod _ _ _
            _ = i % (2 * w) := Nat.mod_eq_of_lt hr
        have hlt2 : 2 * (i / (2 * w)) + 1 < 2 * K := by omega
        rw [hdiv, hmod]
        simp [hr, hlt2]
      · simp only [decide_eq_false hr, Bool.and_false]
        have hlt2 : f (2 * (i / (2 * w)) + 1) < 2 ^ (i % (2 * w)) :=
          lt_of_lt_of_le (hf (2 * (i / (2 * w)) + 1) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp [hq]
  rw [hlo, hhi]
  unfold packed
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_mul]

private lemma sum_range_pair (K : Nat) (f : Nat → Nat) :
    ∑ j ∈ range K, (f (2 * j) + f (2 * j + 1)) = ∑ i ∈ range (2 * K), f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, Nat.add_assoc]

private lemma packed16_mod (K : Nat) (f : Nat → Nat) (hsum : ∑ j ∈ range K, f j < 65535) :
    packed 16 K f % 65535 = ∑ j ∈ range K, f j := by
  have hm : (2 ^ 16 : Nat) ≡ 1 [MOD 65535] := by decide
  have hrel : packed 16 K f ≡ ∑ j ∈ range K, f j [MOD 65535] := by
    induction K with
    | zero => simp [packed, Nat.ModEq]
    | succ K ih =>
      unfold packed at *
      rw [sum_range_succ, sum_range_succ]
      apply (ih (by
        have := sum_range_succ f K
        omega)).add
      rw [Nat.pow_mul]
      simpa using (Nat.ModEq.refl (f K)).mul (hm.pow K)
  exact Eq.trans hrel (Nat.mod_eq_of_lt hsum)

private def M1 : Nat := pulses 2 9088
private def M2 : Nat := 3 * pulses 4 4544
private def M4 : Nat := 15 * pulses 8 2272
private def M8 : Nat := 255 * pulses 16 1136

private def swarPop (m1 m2 m4 m8 x : Nat) : Nat :=
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x4 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x8 := (x4 &&& m8) + ((x4 >>> 8) &&& m8)
  x8 % 65535

private lemma swarPop_eq (x : Nat) (hx : ∀ i ≥ 18176, x.testBit i = false) :
    swarPop M1 M2 M4 M8 x = ∑ i ∈ range 18176, (x.testBit i).toNat := by
  let f0 : Nat → Nat := fun i => (x.testBit i).toNat
  let f1 : Nat → Nat := fun j => f0 (2 * j) + f0 (2 * j + 1)
  let f2 : Nat → Nat := fun j => f1 (2 * j) + f1 (2 * j + 1)
  let f4 : Nat → Nat := fun j => f2 (2 * j) + f2 (2 * j + 1)
  let f8 : Nat → Nat := fun j => f4 (2 * j) + f4 (2 * j + 1)
  have hf0 : ∀ j < 18176, f0 j ≤ 1 := fun j _ => by
    dsimp [f0]; cases x.testBit j <;> decide
  have hf1 : ∀ j < 9088, f1 j ≤ 2 := fun j hj => by
    dsimp [f1]; have := hf0 (2 * j) (by omega); have := hf0 (2 * j + 1) (by omega); omega
  have hf2 : ∀ j < 4544, f2 j ≤ 4 := fun j hj => by
    dsimp [f2]; have := hf1 (2 * j) (by omega); have := hf1 (2 * j + 1) (by omega); omega
  have hf4 : ∀ j < 2272, f4 j ≤ 8 := fun j hj => by
    dsimp [f4]; have := hf2 (2 * j) (by omega); have := hf2 (2 * j + 1) (by omega); omega
  have hf8 : ∀ j < 1136, f8 j ≤ 16 := fun j hj => by
    dsimp [f8]; have := hf4 (2 * j) (by omega); have := hf4 (2 * j + 1) (by omega); omega
  have hx_eq : x = packed 1 18176 f0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [packed_testBit (by decide : 0 < 1) f0 (fun j hj => by have := hf0 j hj; omega) i]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hi : i < 18176
    · simp only [hi, ↓reduceIte, f0]
      cases x.testBit i <;> decide
    · simp only [hi, ↓reduceIte]
      exact hx i (by omega)
  have h1 : (x &&& M1) + ((x >>> 1) &&& M1) = packed 2 9088 f1 := by
    rw [hx_eq]
    simpa [M1, f1] using swarStep (w := 1) (K := 9088) (by decide) f0
      (fun j hj => by have := hf0 j (by omega); omega)
  have h2 : (packed 2 9088 f1 &&& M2) + ((packed 2 9088 f1 >>> 2) &&& M2) =
      packed 4 4544 f2 := by
    simpa [M2, f2] using swarStep (w := 2) (K := 4544) (by decide) f1
      (fun j hj => by have := hf1 j (by omega); omega)
  have h4 : (packed 4 4544 f2 &&& M4) + ((packed 4 4544 f2 >>> 4) &&& M4) =
      packed 8 2272 f4 := by
    simpa [M4, f4] using swarStep (w := 4) (K := 2272) (by decide) f2
      (fun j hj => by have := hf2 j (by omega); omega)
  have h8 : (packed 8 2272 f4 &&& M8) + ((packed 8 2272 f4 >>> 8) &&& M8) =
      packed 16 1136 f8 := by
    simpa [M8, f8] using swarStep (w := 8) (K := 1136) (by decide) f4
      (fun j hj => by have := hf4 j (by omega); omega)
  have hsum_eq : ∑ j ∈ range 1136, f8 j = ∑ i ∈ range 18176, f0 i := by
    rw [sum_range_pair 1136 f4, sum_range_pair 2272 f2,
      sum_range_pair 4544 f1, sum_range_pair 9088 f0]
  have hsum_lt : ∑ j ∈ range 1136, f8 j < 65535 := by
    have hle : ∑ j ∈ range 1136, f8 j ≤ ∑ _j ∈ range 1136, (16 : Nat) :=
      Finset.sum_le_sum fun j hj => hf8 j (Finset.mem_range.mp hj)
    simp at hle
    omega
  unfold swarPop
  dsimp only
  rw [h1, h2, h4, h8, packed16_mod 1136 f8 hsum_lt, hsum_eq]

private lemma swarPop_eq_dec {k : Nat} (hk : k ≤ 9080) :
    swarPop M1 M2 M4 M8 (oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))) = dec (2 * k) := by
  let x := oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))
  have hx : ∀ i ≥ 18176, x.testBit i = false := fun i hi => by
    dsimp [x]
    rw [Nat.testBit_and]
    have hpm : oddPrimeMask.testBit i = false := by
      cases h : oddPrimeMask.testBit i
      · rfl
      · exfalso
        have := (oddPrimeMask_bit i).mp h
        omega
    simp [hpm]
  rw [swarPop_eq x hx]
  have hcard :
      ∑ i ∈ range 18176, (x.testBit i).toNat =
        ((range 18176).filter (fun p => x.testBit p = true)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x.testBit i <;> simp
  rw [hcard]
  unfold dec
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, x, pairMask_bit hk]
  constructor
  · rintro ⟨_, hlt, hp, hne2, hcf⟩
    exact ⟨hlt, hp, hne2, hcf⟩
  · rintro ⟨hlt, hp, hne2, hcf⟩
    exact ⟨by omega, hlt, hp, hne2, hcf⟩

-- Witness table for n = 0 .. 800 (entry 12 is unused).

private def witnesses : List Nat := [
  1, 6, 10, 13, 14, 22, 19, 26, 38, 40, 31, 46, 0, 49, 68, 64,
  61, 79, 83, 76, 103, 94, 111, 121, 116, 124, 133, 136, 148, 160, 154, 176,
  191, 206, 163, 209, 201, 220, 227, 199, 246, 229, 244, 250, 277, 271, 259, 289,
  309, 286, 313, 321, 339, 316, 301, 343, 365, 362, 355, 387, 346, 380, 434, 398,
  417, 410, 354, 439, 468, 447, 484, 471, 503, 451, 430, 501, 456, 560, 486, 496,
  534, 575, 601, 556, 589, 591, 564, 651, 621, 619, 573, 637, 654, 618, 576, 635,
  636, 681, 670, 695, 708, 702, 745, 726, 696, 678, 762, 790, 723, 732, 783, 784,
  711, 843, 768, 900, 771, 859, 822, 923, 789, 873, 910, 864, 990, 876, 894, 888,
  954, 984, 909, 921, 906, 933, 994, 972, 996, 1099, 993, 1056, 981, 1014, 999, 1095,
  1047, 1074, 978, 1038, 1089, 1143, 1209, 1098, 1152, 1230, 1161, 1197, 1104, 1101, 1119, 1191,
  1280, 1290, 1221, 1137, 1182, 1266, 1269, 1233, 1336, 1278, 1251, 1179, 1410, 1263, 1441, 1254,
  1296, 1521, 1332, 1323, 1347, 1480, 1512, 1449, 1416, 1461, 1284, 1413, 1422, 1491, 1455, 1401,
  1383, 1615, 1437, 1494, 1503, 1539, 1446, 1536, 1570, 1434, 1389, 1566, 1655, 1506, 1596, 1527,
  1635, 1587, 1632, 1674, 1866, 1611, 1677, 1662, 1716, 1686, 1671, 1743, 1967, 1704, 1572, 1629,
  1644, 1752, 1935, 1722, 1713, 2189, 2014, 1746, 1932, 1821, 1863, 1797, 1836, 1887, 1929, 1857,
  2010, 2013, 1908, 1956, 1953, 1884, 1896, 1971, 1791, 1902, 1959, 1944, 1998, 2019, 1992, 1986,
  2121, 2097, 2118, 2073, 2115, 2166, 2061, 2034, 2265, 2025, 2160, 2157, 2163, 2178, 2133, 2268,
  2286, 2226, 2217, 2181, 2337, 2289, 2154, 2151, 2211, 2250, 2313, 2380, 2298, 2530, 2346, 2532,
  2334, 2352, 2253, 2556, 2361, 2421, 2550, 2385, 2301, 2376, 2960, 2445, 2418, 2499, 2496, 2517,
  2505, 2487, 2439, 2406, 2685, 2424, 2604, 2652, 2577, 2610, 2583, 2661, 2469, 2790, 2598, 2454,
  2712, 2523, 2631, 2802, 2766, 2616, 3377, 3175, 2751, 2718, 2898, 2586, 2682, 2643, 2667, 2679,
  2649, 2676, 2892, 3009, 2799, 2862, 2808, 2709, 2922, 2811, 2859, 2901, 3039, 2913, 3360, 2868,
  2928, 2934, 3030, 3132, 3078, 2895, 2919, 3111, 3015, 2946, 3051, 3261, 3057, 3087, 3090, 3033,
  3069, 2994, 3036, 3138, 3117, 3108, 3264, 3018, 3417, 3168, 3093, 3186, 3204, 3201, 3216, 3297,
  3252, 3171, 3330, 3432, 3357, 3291, 3790, 3399, 3225, 3279, 3303, 3444, 3525, 3099, 3282, 3504,
  3321, 3306, 3324, 3375, 3408, 3621, 3381, 3390, 3546, 3669, 3501, 3729, 3387, 4381, 3612, 3735,
  3660, 3423, 3489, 3639, 3843, 3414, 3564, 3681, 3684, 4186, 3597, 3579, 3645, 3687, 3768, 3603,
  3744, 3765, 3702, 3816, 3738, 3756, 3960, 3750, 3981, 3849, 3861, 3699, 3672, 4165, 3858, 3864,
  3840, 3924, 4008, 3945, 3954, 3888, 3798, 3957, 4020, 3807, 3921, 4143, 4005, 4122, 3951, 4026,
  3942, 3975, 4158, 4059, 4257, 4032, 3930, 4440, 4083, 4308, 4047, 4176, 4188, 4014, 4098, 4170,
  4272, 4131, 4056, 4191, 4260, 4077, 4296, 4035, 4116, 4416, 4086, 4377, 4365, 4155, 4329, 4233,
  4314, 4101, 4248, 4194, 4206, 4299, 4395, 4464, 4548, 4437, 4563, 4431, 4419, 4596, 4359, 4950,
  4539, 4446, 4725, 4629, 4900, 4653, 4710, 4743, 4731, 4584, 4545, 4572, 4644, 4734, 4479, 4719,
  4542, 4638, 4812, 4590, 4614, 4752, 4665, 4536, 4689, 4857, 4617, 4755, 4611, 5600, 4695, 4746,
  5076, 4848, 4902, 5064, 4944, 4872, 4890, 5001, 4860, 5073, 4956, 4989, 4887, 4968, 5010, 4992,
  5019, 4854, 5004, 5181, 4881, 5082, 5067, 5775, 5265, 5028, 5307, 5157, 5097, 5046, 5136, 5175,
  5211, 5202, 5037, 5130, 5025, 5196, 5088, 5169, 5289, 5310, 5190, 5433, 5199, 5346, 5253, 5319,
  5214, 5439, 5055, 5367, 5376, 5382, 5448, 5337, 5670, 5475, 5424, 5553, 5415, 5601, 5388, 5442,
  5340, 5316, 5412, 5427, 5343, 5607, 5682, 5514, 5928, 5544, 5580, 5295, 5796, 6845, 5490, 5592,
  5718, 5811, 5640, 5709, 5694, 5754, 5829, 5496, 5649, 5769, 5724, 5757, 5502, 5733, 5841, 5715,
  5850, 6865, 5931, 5745, 5826, 5820, 5697, 5994, 5937, 5595, 5898, 5760, 6189, 5895, 6030, 6009,
  5814, 5919, 5967, 6024, 6312, 5910, 6114, 6084, 5835, 5901, 5964, 5925, 6477, 6075, 5982, 6171,
  6096, 6060, 5955, 6234, 6129, 6117, 6051, 6300, 6126, 6318, 6138, 6369, 6291, 6207, 6465, 6402,
  6237, 6612, 6309, 6285, 6672, 6495, 6165, 6492, 6840, 6336, 6393, 6447, 6324, 6615, 6408, 6675,
  6522, 6468, 6396, 6474, 6210, 6657, 6378, 6591, 6882, 6708, 6315, 6390, 6531, 6573, 6753, 6480,
  6585, 6855, 6747, 6714, 6888, 6537, 6645, 6819, 6723, 6741, 6756, 6651, 8255, 6609, 6924, 6726,
  6804, 6780, 6600, 7041, 6807, 6837, 6654, 6744, 6846, 6966, 6942, 6945, 7209, 6720, 7020, 6999,
  7050, 7158, 6735, 6993, 6861, 7059, 7062, 7128, 7113, 7071, 9080, 7029, 7197, 7239, 7215, 7182,
  7149, 6951, 7278, 7398, 6990, 7005, 8365, 7482, 7284, 7065, 7248, 7458, 7329, 7170, 7287, 7674,
  7104, 7281, 7362, 7200, 7224, 7110, 7290, 7821, 7161, 7521, 7311, 7026, 7560, 7497, 7380, 7296,
  7641
]

private def checkEntry (pm rsm m1 m2 m4 m8 n k : Nat) : Bool :=
  if n == 12 then true
  else decide (0 < k ∧ k ≤ 9080 ∧
    swarPop m1 m2 m4 m8 (pm &&& (rsm >>> (18160 - 2 * k))) = n)

private def checkList (pm rsm m1 m2 m4 m8 : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | n, k :: ks =>
    checkEntry pm rsm m1 m2 m4 m8 n k && checkList pm rsm m1 m2 m4 m8 (n + 1) ks

private lemma checkList_spec (pm rsm m1 m2 m4 m8 : Nat) :
    ∀ (start : Nat) (ks : List Nat),
      checkList pm rsm m1 m2 m4 m8 start ks = true →
      ∀ i (hi : i < ks.length),
        checkEntry pm rsm m1 m2 m4 m8 (start + i) ks[i] = true := by
  intro start ks
  induction ks generalizing start with
  | nil =>
    intro _ i hi
    simp at hi
  | cons k ks ih =>
    intro h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have h' := ih (start + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def witnesses_ok :
    PLift (witnesses.length = 801 ∧
      checkList oddPrimeMask revSemiMask M1 M2 M4 M8 0 witnesses = true) :=
  ⟨by decide +kernel⟩

theorem solution : OMA.R_oeis_a339709_R1.H3 := by
  intro n hn hne12
  have hlt : n < witnesses.length := by
    rw [witnesses_ok.down.1]
    omega
  have hentry := checkList_spec oddPrimeMask revSemiMask M1 M2 M4 M8 0 witnesses
    witnesses_ok.down.2 n hlt
  simp only [Nat.zero_add, checkEntry, beq_iff_eq, hne12, ↓reduceIte, decide_eq_true_eq] at hentry
  refine ⟨witnesses[n], hentry.1, ?_⟩
  rw [← swarPop_eq_dec hentry.2.1, hentry.2.2]

end A339709H3

theorem OMA.solution : OMA.R_oeis_a339709_R1.H3 := by
  exact A339709H3.solution

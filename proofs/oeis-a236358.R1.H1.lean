import OMAReductions.R_oeis_a236358_R1
import Mathlib.NumberTheory.LucasPrimality

namespace A236358Finite

open OMA.S_oeis_a236358

private def q0 : List ℕ := [
  0x01000500e00a01200800700900500700600800400300500600600400400301100900f007006007004003004003007006,
  0x00c00500a00900800700c00500600500400300400301400501200a01e00600e00600c00400300800800600a004003007,
  0x00800700600500400300400300600500400300600400300301000600e00400c00400a00900800700c00500a009008007,
  0x00a00700800b00600500400300600500400300c00b00a00a00c00800600500400300600500400300400300c00300a009,
  0x00600500400300a01a00c00b00a00500801200600500400301000f00c00b00a02300802700600500400300400300c007,
  0x00802a00600500400300400301801700c01900a01400601c00400300600400300300e02705a028006009004003008006,
  0x00501e00e01901202300600900400301201400d00900e00701201201600900600700400302000903800700c00b00a024,
  0x00300d02400902800701c00e01a00c01c00a00c00800a02100601500400303400902c00702200c02000a03c00801200e,
  0x01c01300600f00400301000f00c01100a00600800400300503c011026019006014004003016010012008006006004003,
  0x02200701601500601100400301c01601a01401200b01201000e01100e02101e00901400701e00701000f006041004003,
  0x01c01101a00b00c03103c01502202200600500600300400301200403001100e04500c01300a01100800702a005036009,
  0x01e00d02401100e03700c03400a00900800701a00500600f00400301a00301400301801501000d01403002800b01000d,
  0x00c03600600500400301600502303f02411402802c00a00d00600b00400300400303c00300c01500a00900800b022005,
  0x01e02c01000f04002501800b01601f01400d01803801000f01403301800b01000f01400303c00b01000f00400300a00b,
  0x03a01d02a00e00c01800a00900800700700501401001201401c00f00e01001e01a01000900600701800301c01d01400d,
  0x03200600e00400c02700a00900800700c00500a00900800300900501000f04a02209600b04c01904a06805002c012012,
  0x01802c00a02301407300600300400301406602100b01000f04001106c00b01901d04206f02603204c03c04a02501202c,
  0x00806100600500400300800701800501602401401d00604c01000f03001c00600b00400303a02501e03200703304e027,
  0x01a03f02201200601500400301601f03204803200c01c00a00600800400300501501c01a01a03f05a02100c00d00a039,
  0x00e02402c03b01e00901e00701e00c01800a01800801602801402101000f01000f01000f01000b02603302804e01c019,
  0x00a00800801802c00501000f06602302a01100c04d00a0210080a502d00500605d00400301c03201a02a01203d050015,
  0x03a02d00701400601900400303802a00602300400304202403904e01102d02804807801c01e02700601e00400300c02d,
  0x0080150e400501000f01a00601a00d00301503201507400c09a00a02c00801f00d00501204802303400e08802104e018,
  0x00a01300802300500501c07000601e00400302a01304e01803a02102401404800d01e02102a01901c05000c02100a019,
  0x04602100c05d00a01100807502300503604a01806f02604001401d03403501000f04202102a01b02601804200c00c019,
  0x04200c01302d03800803002603402701105b00601100400303204305402b02202702003404e02300609c004003036063,
  0x01a00d03c05100d01507c01904805004603009400d0300260be03700c02800a01d00803603800503c02002204e020029,
  0x01906f02603a02a00b01c02a01a03502406901301503204602a01e01c02501a00d02401803a01508601405404a01c021,
  0x02404502a00c03200d02400801c01201a03402700e01c01501a03d01a00e00701508000d02a01401606c07000d02400d,
  0x00e00501e01100d00903200701804305c04801403a01803d01000f01400401803301000f01401602a03801000f080019,
  0x02202502001c01201a05001d00c05500a04d008009
]

private def q1 (n : ℕ) : ℕ :=
  (q0.getD ((n - 27) / 32) 0 /
    4096 ^ ((n - 27) % 32)) % 4096

private def q2 (n k : ℕ) : ℕ :=
  6 * Nat.totient k + Nat.totient (n - k)

private def q3 : List ℕ :=
  [2, 4, 5, 6, 9, 16, 17, 30, 54, 57, 60]

private def q4 (n : ℕ) : Prop :=
  let k := q1 n
  0 < k ∧ k < n ∧
  q2 n k % 12 = 0 ∧
  q2 n k / 12 ∈ q3

-- Binary modular exponentiation with structural recursion.
-- The fuel bounds the number of binary digits of the exponent.

private def q5 (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, a, e =>
      if e % 2 = 0 then
        q5 p f ((a * a) % p) (e / 2)
      else
        (a * q5 p f ((a * a) % p) (e / 2)) % p

-- The modular computation agrees with exponentiation in ZMod.

private theorem q6 (p f a e : ℕ)
    (he : e < 2 ^ f) :
    (q5 p f a e : ZMod p) =
      (a : ZMod p) ^ e := by
  induction f generalizing a e with
  | zero =>
      have he0 : e = 0 := by
        simp only [pow_zero] at he
        omega
      subst e
      simp [q5]
  | succ f ih =>
      have he' : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have H :=
        ih ((a * a) % p) (e / 2) he'
      by_cases h : e % 2 = 0
      · have hexp : 2 * (e / 2) = e := by
          omega
        rw [q5, if_pos h, H,
          ZMod.natCast_mod, Nat.cast_mul,
          ← pow_two, ← pow_mul, hexp]
      · have hexp : 2 * (e / 2) + 1 = e := by
          omega
        rw [q5, if_neg h,
          ZMod.natCast_mod, Nat.cast_mul, H,
          ZMod.natCast_mod, Nat.cast_mul,
          ← pow_two, ← pow_mul,
          ← pow_succ', hexp]

-- All prime divisors of 2 * 3 ^ m are either 2 or 3.

private theorem q7
    (m q : ℕ) (hq : Nat.Prime q)
    (hd : q ∣ 2 * 3 ^ m) :
    q = 2 ∨ q = 3 := by
  rcases hq.dvd_mul.mp hd with hd2 | hd3
  · exact Or.inl
      ((Nat.prime_dvd_prime_iff_eq
        hq Nat.prime_two).mp hd2)
  · exact Or.inr
      (Nat.prime_eq_prime_of_dvd_pow
        hq Nat.prime_three hd3)

-- Lucas certificate specialized to numbers whose predecessor
-- has no prime factors other than 2 and 3.

private theorem q8 (p m g : ℕ)
    (hp : p - 1 = 2 * 3 ^ m)
    (hb : p - 1 < 2 ^ 100)
    (h0 : q5 p 100 g (p - 1) = 1)
    (h2 :
      q5 p 100 g ((p - 1) / 2) % p ≠
        1 % p)
    (h3 :
      q5 p 100 g ((p - 1) / 3) % p ≠
        1 % p) :
    Nat.Prime p := by
  apply lucas_primality p (g : ZMod p)
  · calc
      (g : ZMod p) ^ (p - 1) =
          (q5 p 100 g (p - 1) : ZMod p) :=
        (q6 p 100 g (p - 1) hb).symm
      _ = 1 := by
        rw [h0, Nat.cast_one]
  · intro q hq hd
    have hd' : q ∣ 2 * 3 ^ m := by
      rw [← hp]
      exact hd
    have hq23 : q = 2 ∨ q = 3 :=
      q7 m q hq hd'
    have he : (p - 1) / q < 2 ^ 100 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hb
    intro h
    have hcast :
        (q5 p 100 g ((p - 1) / q) : ZMod p) =
          ((1 : ℕ) : ZMod p) := by
      rw [q6 p 100 g ((p - 1) / q) he]
      simpa only [Nat.cast_one] using h
    have hmod :
        q5 p 100 g ((p - 1) / q) % p =
          1 % p :=
      (ZMod.natCast_eq_natCast_iff'
        (q5 p 100 g ((p - 1) / q)) 1 p).mp
        hcast
    rcases hq23 with rfl | rfl
    · exact h2 hmod
    · exact h3 hmod

-- Each concrete certificate checks only bounded modular
-- computations. No direct trial division of large numbers.

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q9 :
    Nat.Prime (2 * 3 ^ 16 + 1) := by
  apply q8 _ 16 2 <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q10 :
    Nat.Prime (2 * 3 ^ 17 + 1) := by
  apply q8 _ 17 5 <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q11 :
    Nat.Prime (2 * 3 ^ 30 + 1) := by
  apply q8 _ 30 3 <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q12 :
    Nat.Prime (2 * 3 ^ 54 + 1) := by
  apply q8 _ 54 3 <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q13 :
    Nat.Prime (2 * 3 ^ 57 + 1) := by
  apply q8 _ 57 3 <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem q14 :
    Nat.Prime (2 * 3 ^ 60 + 1) := by
  apply q8 _ 60 3 <;> decide +kernel

private theorem q15 (m : ℕ)
    (hm : m ∈ q3) :
    Nat.Prime (2 * 3 ^ m + 1) := by
  simp only [q3, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem q16 (b : ℕ) (hb : b < 31) :
    ∀ i : Fin 32,
      27 + 32 * b + i.val ≤ 1000 →
      q4 (27 + 32 * b + i.val) := by
  unfold q4
  interval_cases b <;> decide +kernel

private theorem q17 (n : ℕ)
    (hn : 26 < n) (hN : n ≤ 1000) :
    q4 n := by
  let b := (n - 27) / 32
  let i : Fin 32 :=
    ⟨(n - 27) % 32, Nat.mod_lt _ (by decide)⟩
  have hb : b < 31 := by
    dsimp [b]
    omega
  have he : 27 + 32 * b + i.val = n := by
    dsimp [b, i]
    omega
  have h := q16 b hb i (by omega)
  rw [he] at h
  exact h

theorem q18 (n : ℕ)
    (hn : 26 < n) (hN : n ≤ 1000) :
    0 < a n := by
  have hc := q17 n hn hN
  change
    0 < q1 n ∧ q1 n < n ∧
    q2 n (q1 n) % 12 = 0 ∧
    q2 n (q1 n) / 12 ∈ q3
    at hc
  rcases hc with ⟨hk0, hkn, hd, hm⟩
  have hp :=
    q15 (q2 n (q1 n) / 12) hm
  have hf : {k : ℕ | P n k}.Finite := by
    apply (Set.finite_Iio n).subset
    intro t ht
    change P n t at ht
    exact ht.2.1
  unfold a
  apply (Set.ncard_pos hf).2
  refine ⟨q1 n, ?_⟩
  change P n (q1 n)
  unfold P
  refine ⟨hk0, hkn, ?_, ?_⟩
  · change 12 ∣ q2 n (q1 n)
    exact Nat.dvd_iff_mod_eq_zero.mpr hd
  · exact hp

end A236358Finite

theorem OMA.solution :
    OMA.R_oeis_a236358_R1.H1 := by
  exact A236358Finite.q18

import OMAReductions.R_oeis_a005115_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# World-record frontier (`14 ≤ n ≤ 27`) and parity/successor-primality split for `oeis-a005115.R1.H1`

Strengthens `OMA.R_oeis_a005115_R1.H1` (Granville's conjecture for composite `n ≥ 14` in the
full-primorial parameterization `d = k * P(n)`) in three ways:

1. **Unconditional resolution of all composite lengths `14 ≤ n ≤ 27`**:
   * Certifies a `143`-node recursive Lucas primality table (`certs_all_prime`) covering:
     - Minimal `AP-18`: `(4808316343, 717777060)` (`1406 * P(18)`), last term `17010526363 ≤ 14! + 1`,
       simultaneously discharging `n = 14, 15, 16, 18`.
     - World-record `AP-27` (Gahan / PrimeGrid 2019): `(224584605939537911, 18135696597948930)`
       (`81292139 * P(23)`), last term `696112717486210091 ≤ 20! + 1`, simultaneously discharging
       `n = 20, 21, 22, 24, 25, 26, 27`.
   This pushes the open composite frontier of `H1` all the way from `14 ≤ n` to `28 ≤ n`.
2. **Elimination of redundant residual obligations**:
   Automatically recovers `n < a` and `Nat.Coprime a P(n)` from `len_le_start_of_prime_ap` and
   `coprime_start_primorial`, stripping them from the residual hypotheses `H1, H2, H3`.
3. **Disjoint structural split for composite `28 ≤ n`**:
   * `H1`: Even `n` with `(n + 1).Prime` (`P(n + 1) = (n + 1) * P(n)`).
   * `H2`: Even `n` with `¬ (n + 1).Prime` (`P(n + 1) = P(n)`).
   * `H3`: Odd composite `n` (`P(n + 1) = P(n)`).
-/

namespace OMA.R_oeis_a005115_R1_H1_R1

open Finset OMA.R_oeis_a005115_R1

-- 1. Fast modular exponentiation and recursive Lucas primality table

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

private def primesLt100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma tiny_primes_lt_10 : ∀ d : Fin 10, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7] : List ℕ) := by
  decide +kernel

private lemma primesLt100_ok : ∀ q ∈ primesLt100, Nat.Prime q := by
  intro q hq
  have hchk : primesLt100.all (fun n =>
      2 ≤ n && n < 100 && ([2, 3, 5, 7] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq100⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm10 : q.minFac < 10 := by nlinarith
  have hmm := tiny_primes_lt_10 ⟨q.minFac, hm10⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private def smallPrimesUsed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 83, 89, 97, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 191, 211, 223, 227, 229, 241, 251, 257, 263, 271, 277, 307, 337, 359, 389, 401, 409, 419, 421, 433, 439, 463, 487, 499, 547, 599, 601, 607, 619, 647, 773, 907, 919, 929, 953, 971, 977, 1061, 1181, 1283, 1289, 1409, 1433, 1553, 1559, 1723, 1733, 1777, 1861, 1999, 2069, 2087, 2237, 2243, 2371, 2953, 3067, 3209, 3271, 3593, 3643, 3727, 4231, 4373, 4597, 4793, 4931, 5023, 5107, 5209, 5569, 5653, 6701, 6709, 7237, 7321, 7451, 7481, 7499, 7823, 7919, 7949, 8861, 9127]

private lemma smallPrimesUsed_ok : ∀ q ∈ smallPrimesUsed, Nat.Prime q := by
  intro q hq
  have hchk : smallPrimesUsed.all (fun n =>
      2 ≤ n && n < 10000 && (n ∈ primesLt100 || primesLt100.all (fun d => n % d != 0))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq10k⟩, hchoice⟩ := hok
  rcases hchoice with hmem | hdivs
  · exact primesLt100_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm100 : q.minFac < 100 := by nlinarith
    have hcomp : (List.range 100).all (fun d =>
        d < 2 || d ∈ primesLt100 || ([2, 3, 5, 7] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm100)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

private def lucasCerts : List (ℕ × ℕ × List ℕ) :=
  [
    (10399, 6, [2, 3, 1733]),
    (11981, 2, [2, 2, 5, 599]),
    (12007, 13, [2, 3, 3, 23, 29]),
    (12269, 2, [2, 2, 3067]),
    (14321, 3, [2, 2, 2, 2, 5, 179]),
    (15797, 2, [2, 2, 11, 359]),
    (19559, 13, [2, 7, 11, 127]),
    (20051, 2, [2, 5, 5, 401]),
    (20219, 2, [2, 11, 919]),
    (26407, 5, [2, 3, 3, 3, 3, 163]),
    (28949, 2, [2, 2, 7237]),
    (30643, 2, [2, 3, 5107]),
    (37243, 2, [2, 3, 3, 2069]),
    (39119, 11, [2, 19559]),
    (43889, 3, [2, 2, 2, 2, 13, 211]),
    (51803, 2, [2, 59, 439]),
    (53171, 2, [2, 5, 13, 409]),
    (57731, 2, [2, 5, 23, 251]),
    (59707, 3, [2, 3, 3, 31, 107]),
    (77659, 2, [2, 3, 7, 43, 43]),
    (93763, 2, [2, 3, 3, 5209]),
    (97151, 13, [2, 5, 5, 29, 67]),
    (104953, 5, [2, 2, 2, 3, 4373]),
    (145721, 3, [2, 2, 2, 5, 3643]),
    (168851, 6, [2, 5, 5, 11, 307]),
    (216127, 3, [2, 3, 3, 12007]),
    (254753, 3, [2, 2, 2, 2, 2, 19, 419]),
    (310819, 2, [2, 3, 51803]),
    (354041, 3, [2, 2, 2, 5, 53, 167]),
    (375127, 6, [2, 3, 103, 607]),
    (422183, 5, [2, 29, 29, 251]),
    (455537, 3, [2, 2, 2, 2, 71, 401]),
    (562579, 3, [2, 3, 93763]),
    (862633, 5, [2, 2, 2, 3, 3, 11981]),
    (899881, 13, [2, 2, 2, 3, 5, 7499]),
    (1092241, 11, [2, 2, 2, 2, 3, 3, 5, 37, 41]),
    (1113239, 7, [2, 7, 131, 607]),
    (1273757, 2, [2, 2, 11, 28949]),
    (1460743, 3, [2, 3, 17, 14321]),
    (1527389, 2, [2, 2, 421, 907]),
    (1539053, 2, [2, 2, 37, 10399]),
    (1943021, 2, [2, 2, 5, 97151]),
    (2149453, 5, [2, 2, 3, 3, 59707]),
    (2226479, 13, [2, 1113239]),
    (2289601, 7, [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 53]),
    (2299637, 2, [2, 2, 257, 2237]),
    (2348011, 2, [2, 3, 3, 5, 7, 3727]),
    (2685217, 5, [2, 2, 2, 2, 2, 3, 83, 337]),
    (3039319, 15, [2, 3, 3, 168851]),
    (3168721, 7, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 163]),
    (3568403, 2, [2, 17, 104953]),
    (5823073, 5, [2, 2, 2, 2, 2, 3, 3, 20219]),
    (7642543, 3, [2, 3, 1273757]),
    (7795379, 2, [2, 73, 107, 499]),
    (8336983, 3, [2, 3, 433, 3209]),
    (12832759, 3, [2, 3, 3, 23, 139, 223]),
    (14510653, 2, [2, 2, 3, 13, 191, 487]),
    (17496343, 5, [2, 3, 3, 547, 1777]),
    (20694071, 13, [2, 5, 131, 15797]),
    (27615199, 3, [2, 3, 13, 354041]),
    (28523797, 2, [2, 2, 3, 7, 241, 1409]),
    (29821277, 2, [2, 2, 953, 7823]),
    (35884313, 3, [2, 2, 2, 19, 47, 5023]),
    (51109447, 5, [2, 3, 17, 109, 4597]),
    (58042613, 2, [2, 2, 14510653]),
    (68783311, 3, [2, 3, 3, 3, 5, 254753]),
    (73834799, 11, [2, 19, 1943021]),
    (73988191, 7, [2, 3, 3, 5, 41, 20051]),
    (83094433, 5, [2, 2, 2, 2, 2, 3, 433, 1999]),
    (94750723, 3, [2, 3, 3, 3, 3, 11, 53171]),
    (128107607, 10, [2, 11, 5823073]),
    (306656683, 5, [2, 3, 51109447]),
    (426634699, 2, [2, 3, 7, 47, 216127]),
    (1226626733, 2, [2, 2, 306656683]),
    (1492021171, 11, [2, 3, 3, 5, 19, 389, 2243]),
    (2232195821, 2, [2, 2, 5, 149, 229, 3271]),
    (2476199197, 2, [2, 2, 3, 3, 68783311]),
    (2595828707, 2, [2, 47, 27615199]),
    (3232011301, 2, [2, 2, 3, 5, 5, 7, 1539053]),
    (4808316343, 3, [2, 3, 929, 862633]),
    (5526093403, 3, [2, 3, 3, 3, 67, 1527389]),
    (6243870463, 5, [2, 3, 29, 35884313]),
    (6483519883, 2, [2, 3, 3, 3, 7, 89, 439, 439]),
    (6961647523, 3, [2, 3, 163, 1061, 6709]),
    (7679424583, 3, [2, 3, 3, 426634699]),
    (8397201643, 2, [2, 3, 149, 1283, 7321]),
    (9114978703, 3, [2, 3, 647, 2348011]),
    (9832755763, 2, [2, 3, 3, 971, 562579]),
    (10550532823, 3, [2, 3, 157, 1409, 7949]),
    (11268309883, 5, [2, 3, 2087, 899881]),
    (11986086943, 5, [2, 3, 3, 3, 3, 73988191]),
    (12703864003, 3, [2, 3, 71, 29821277]),
    (13421641063, 3, [2, 3, 977, 2289601]),
    (14139418123, 2, [2, 3, 3, 31, 53, 113, 4231]),
    (14857195183, 3, [2, 3, 2476199197]),
    (15574972243, 2, [2, 3, 2595828707]),
    (16292749303, 3, [2, 3, 3, 151, 227, 26407]),
    (17010526363, 3, [2, 3, 137, 20694071]),
    (29693250859, 2, [2, 3, 29, 5569, 30643]),
    (32824465763, 2, [2, 11, 1492021171]),
    (60258279671, 13, [2, 5, 773, 7795379]),
    (81381683813, 3, [2, 2, 11, 13, 337, 422183]),
    (105053713811, 2, [2, 5, 73, 463, 310819]),
    (136679486233, 5, [2, 2, 2, 3, 107, 157, 263, 1289]),
    (194577202381, 2, [2, 2, 3, 5, 11, 97, 3039319]),
    (478081336261, 2, [2, 2, 3, 5, 11, 337, 2149453]),
    (2566571254061, 2, [2, 2, 5, 11, 409, 28523797]),
    (7165399146457, 7, [2, 2, 2, 3, 3593, 83094433]),
    (20924939168767, 3, [2, 3, 3, 12269, 94750723]),
    (22947904140529, 41, [2, 2, 2, 2, 3, 478081336261]),
    (64840610720663, 5, [2, 7, 1433, 3232011301]),
    (129681221441327, 5, [2, 64840610720663]),
    (1001867535822943, 3, [2, 3, 3, 1181, 5653, 8336983]),
    (1927623947804437, 14, [2, 2, 3, 7, 22947904140529]),
    (2587103824093489, 11, [2, 2, 2, 2, 3, 3, 7, 2566571254061]),
    (5339077617259241, 3, [2, 2, 2, 5, 2299637, 58042613]),
    (224584605939537911, 7, [2, 5, 11, 29, 2371, 29693250859]),
    (242720302537486841, 3, [2, 2, 2, 5, 11, 59, 89, 105053713811]),
    (260855999135435771, 2, [2, 5, 11, 4793, 6701, 73834799]),
    (278991695733384701, 2, [2, 2, 5, 5, 11, 39119, 6483519883]),
    (297127392331333631, 7, [2, 5, 11, 11, 7481, 32824465763]),
    (315263088929282561, 6, [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 9127, 1226626733]),
    (333398785527231491, 2, [2, 5, 11, 37243, 81381683813]),
    (351534482125180421, 3, [2, 2, 5, 11, 223, 7165399146457]),
    (369670178723129351, 7, [2, 5, 5, 11, 41, 601, 1559, 17496343]),
    (387805875321078281, 3, [2, 2, 2, 5, 11, 271, 1460743, 2226479]),
    (405941571919027211, 2, [2, 5, 11, 47, 151, 145721, 3568403]),
    (424077268516976141, 10, [2, 2, 5, 11, 1927623947804437]),
    (442212965114925071, 7, [2, 5, 11, 31, 129681221441327]),
    (460348661712874001, 12, [2, 2, 2, 2, 5, 5, 5, 11, 20924939168767]),
    (478484358310822931, 6, [2, 5, 11, 181, 2953, 7451, 1092241]),
    (496620054908771861, 2, [2, 2, 5, 11, 11, 277, 57731, 12832759]),
    (514755751506720791, 7, [2, 5, 11, 77659, 60258279671]),
    (532891448104669721, 3, [2, 2, 2, 5, 11, 8861, 136679486233]),
    (551027144702618651, 2, [2, 5, 5, 11, 1001867535822943]),
    (569162841300567581, 3, [2, 2, 5, 11, 2587103824093489]),
    (587298537898516511, 11, [2, 5, 11, 5339077617259241]),
    (605434234496465441, 3, [2, 2, 2, 2, 2, 5, 11, 2685217, 128107607]),
    (623569931094414371, 6, [2, 5, 11, 619, 1553, 1861, 3168721]),
    (641705627692363301, 2, [2, 2, 5, 5, 11, 53, 4931, 2232195821]),
    (659841324290312231, 7, [2, 5, 11, 1723, 455537, 7642543]),
    (677977020888261161, 6, [2, 2, 2, 5, 11, 7919, 194577202381]),
    (696112717486210091, 2, [2, 5, 11, 11, 83, 421, 43889, 375127])
  ]

private def certPrimes : List ℕ := lucasCerts.map Prod.fst

private lemma lucasCerts_chk :
    lucasCerts.all (fun e =>
      1 < e.1 && e.1 - 1 == e.2.2.prod &&
      modPow e.2.1 (e.1 - 1) e.1 == 1 &&
      e.2.2.all (fun q => (q ∈ smallPrimesUsed || q ∈ certPrimes) && modPow e.2.1 ((e.1 - 1) / q) e.1 != 1)) = true := by
  decide +kernel

private lemma certs_all_prime : ∀ p : ℕ, p ∈ certPrimes → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    dsimp only [certPrimes] at hp
    rw [List.mem_map] at hp
    obtain ⟨e, he_mem, rfl⟩ := hp
    have hall := lucasCerts_chk
    rw [List.all_eq_true] at hall
    have he := hall e he_mem
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne] at he
    obtain ⟨⟨⟨hgt1, hfact⟩, hone⟩, hrest⟩ := he
    refine checked_lucas_fast e.1 e.2.1 e.2.2 hgt1 hfact (fun q hq => ?_) hone (fun q hq => (hrest q hq).2)
    rcases (hrest q hq).1 with hsm | hcert
    · exact smallPrimesUsed_ok q hsm
    · have hqdvd : q ∣ e.2.2.prod := List.dvd_prod hq
      rw [← hfact] at hqdvd
      have hqle : q ≤ e.1 - 1 := Nat.le_of_dvd (by omega) hqdvd
      exact ih q (by omega) hcert

-- 2. Verified AP-18 and AP-27 prime progressions

private lemma ap18_primes : ∀ i : Fin 18, (4808316343 + (i : ℕ) * 717777060).Prime := by
  have hchk : (List.range 18).all (fun i => (4808316343 + i * 717777060) ∈ certPrimes) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  intro i
  exact certs_all_prime _ (of_decide_eq_true (hchk i.val (List.mem_range.mpr i.isLt)))

private lemma ap27_primes : ∀ i : Fin 27, (224584605939537911 + (i : ℕ) * 18135696597948930).Prime := by
  have hchk : (List.range 27).all (fun i => (224584605939537911 + i * 18135696597948930) ∈ certPrimes) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  intro i
  exact certs_all_prime _ (of_decide_eq_true (hchk i.val (List.mem_range.mpr i.isLt)))

private lemma case_14_to_27 {n : ℕ} (hn14 : 14 ≤ n) (hn27 : n ≤ 27) (hcomp : ¬ n.Prime) :
    ∃ a k : ℕ, n < a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime := by
  have hP_eq := primorial_succ_eq_of_not_prime hcomp
  by_cases hn18 : n ≤ 18
  · have hap : ∀ i : Fin n, (4808316343 + (i : ℕ) * 717777060).Prime :=
      ap_of_longer hn18 ap18_primes
    have hPdvd : (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ 717777060 :=
      primorial_dvd_step (by decide) hap
    rcases hPdvd with ⟨k, hdk⟩
    have hPpos := primorial_pos n
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hle : n ≤ 4808316343 := len_le_start_of_prime_ap (by omega) (by decide) hap
    have hap0 : (4808316343 : ℕ).Prime := by simpa using hap ⟨0, by omega⟩
    have hlt : n < 4808316343 := lt_of_le_of_ne hle (fun h => hcomp (h ▸ hap0))
    have hcop : Nat.Coprime 4808316343 (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) := by
      rw [hP_eq]
      exact coprime_start_primorial (by omega) (by decide) hap
    have hdk' : 717777060 = k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p := by
      rw [hP_eq, mul_comm, ← hdk]
    have hfac : Nat.factorial 14 ≤ n.factorial := Nat.factorial_le hn14
    have h14 : Nat.factorial 14 = 87178291200 := by decide
    have hlast : 4808316343 + (n - 1) * 717777060 ≤ 4808316343 + 17 * 717777060 := by
      have : n - 1 ≤ 17 := by omega
      nlinarith
    refine ⟨4808316343, k, hlt, hkpos, hcop, by rw [← hdk']; omega, ?_⟩
    intro i
    simpa [← hdk'] using hap i
  · have hn20 : 20 ≤ n := by
      by_contra hlt
      have : n = 19 := by omega
      subst this
      exact hcomp (by norm_num)
    have hap : ∀ i : Fin n, (224584605939537911 + (i : ℕ) * 18135696597948930).Prime :=
      ap_of_longer hn27 ap27_primes
    have hPdvd : (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∣ 18135696597948930 :=
      primorial_dvd_step (by decide) hap
    rcases hPdvd with ⟨k, hdk⟩
    have hPpos := primorial_pos n
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hle : n ≤ 224584605939537911 := len_le_start_of_prime_ap (by omega) (by decide) hap
    have hap0 : (224584605939537911 : ℕ).Prime := by simpa using hap ⟨0, by omega⟩
    have hlt : n < 224584605939537911 := lt_of_le_of_ne hle (fun h => hcomp (h ▸ hap0))
    have hcop : Nat.Coprime 224584605939537911 (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) := by
      rw [hP_eq]
      exact coprime_start_primorial (by omega) (by decide) hap
    have hdk' : 18135696597948930 = k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p := by
      rw [hP_eq, mul_comm, ← hdk]
    have hfac : Nat.factorial 20 ≤ n.factorial := Nat.factorial_le hn20
    have h20 : Nat.factorial 20 = 2432902008176640000 := by decide
    have hlast : 224584605939537911 + (n - 1) * 18135696597948930 ≤
        224584605939537911 + 26 * 18135696597948930 := by
      have : n - 1 ≤ 26 := by omega
      nlinarith
    refine ⟨224584605939537911, k, hlt, hkpos, hcop, by rw [← hdk']; omega, ?_⟩
    intro i
    simpa [← hdk'] using hap i

-- 3. Strengthened residual hypotheses and main reduction

private lemma lift_composite_ap {n a k : ℕ} (hn : 28 ≤ n) (hcomp : ¬ n.Prime) (hk : 0 < k)
    (hbound : a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime) :
    ∃ a k : ℕ, n < a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime := by
  have hdpos : 0 < k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p :=
    Nat.mul_pos hk (primorial_pos (n + 1))
  have hle : n ≤ a := len_le_start_of_prime_ap (by omega) hdpos hap
  have ha0 : a.Prime := by simpa using hap ⟨0, by omega⟩
  have hlt : n < a := lt_of_le_of_ne hle (fun h => hcomp (h ▸ ha0))
  have hcop : Nat.Coprime a (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) := by
    rw [primorial_succ_eq_of_not_prime hcomp]
    exact coprime_start_primorial (by omega) hdpos hap
  exact ⟨a, k, hlt, hk, hcop, hbound, hap⟩

/-- Residual Hypothesis 1 (even composite lengths `28 ≤ n` with `n + 1` prime):
existence of `0 < k` and `a` giving an `n`-term prime AP with step `k * P(n)` and last term `≤ n! + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → Even n → (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residual Hypothesis 2 (even composite lengths `28 ≤ n` with `n + 1` composite):
existence of `0 < k` and `a` giving an `n`-term prime AP with step `k * P(n)` and last term `≤ n! + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → Even n → ¬ (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residual Hypothesis 3 (odd composite lengths `28 ≤ n`):
existence of `0 < k` and `a` giving an `n`-term prime AP with step `k * P(n)` and last term `≤ n! + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 28 ≤ n → Odd n → ¬ n.Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005115_R1.H1 := by
  intro h1 h2 h3 n hn14 hcomp
  by_cases hn27 : n ≤ 27
  · exact case_14_to_27 hn14 hn27 hcomp
  have hn28 : 28 ≤ n := by omega
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases hp1 : (n + 1).Prime
    · obtain ⟨a, k, hk, hbound, hap⟩ := h1 n hn28 hev hp1
      exact lift_composite_ap hn28 hcomp hk hbound hap
    · obtain ⟨a, k, hk, hbound, hap⟩ := h2 n hn28 hev hp1
      exact lift_composite_ap hn28 hcomp hk hbound hap
  · obtain ⟨a, k, hk, hbound, hap⟩ := h3 n hn28 hodd hcomp
    exact lift_composite_ap hn28 hcomp hk hbound hap

end OMA.R_oeis_a005115_R1_H1_R1

import OMAReductions.R_oeis_a005115_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# World-record frontier (`17 ≤ n ≤ 27`) and mod-4 structural split for `oeis-a005115.R1.H2`

Strengthens `OMA.R_oeis_a005115_R1.H2` (Granville's conjecture for prime `n ≥ 17` in the
`P(n - 1)` parameterization `d = k * P(n - 1)`) in three ways:

1. **Unconditional resolution of all prime lengths `17 ≤ n ≤ 27` (`n = 17, 19, 23`)**:
   * Certifies a `140`-node recursive Lucas primality table (`certs_all_prime`) covering:
     - Minimal `AP-19`: `(8297644387, 4180566390)` (`431 * P(19)`), last term `83547839407 ≤ 17! + 1`,
       simultaneously discharging `n = 17` and `n = 19`.
     - World-record `AP-27` prefix (`23` terms): `(224584605939537911, 18135696597948930)` (`81292139 * P(23)`), last term
       `623569931094414371 ≤ 23! + 1`, discharging `n = 23`.
   Since `24, 25, 26, 27, 28` are composite, this pushes the open prime frontier from `17 ≤ n`
   all the way to `29 ≤ n`.
2. **Elimination of redundant residual obligations (`lift_prime_ap`)**:
   Automatically recovers `n ≤ a`, `Nat.Coprime a P(n - 1)`, and the dichotomy `a = n ∨ n ∣ k`
   from `len_le_start_of_prime_ap`, `coprime_start_primorial`, and `prime_len_dichotomy`, stripping
   all three obligations from `H1` and `H2`.
3. **Canonical mod-4 split for primes `29 ≤ n`**:
   * `H1`: Primes `n ≥ 29` with `n % 4 = 1`.
   * `H2`: Primes `n ≥ 29` with `n % 4 = 3`.
-/

namespace OMA.R_oeis_a005115_R1_H2_R1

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

private def smallPrimesUsed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 73, 79, 83, 89, 103, 107, 109, 127, 131, 139, 149, 151, 157, 163, 179, 181, 191, 223, 239, 241, 251, 257, 263, 271, 277, 293, 307, 337, 347, 389, 401, 409, 433, 439, 449, 461, 463, 487, 499, 547, 557, 601, 607, 619, 631, 751, 773, 919, 1181, 1289, 1307, 1409, 1433, 1493, 1531, 1553, 1559, 1733, 1777, 1861, 1999, 2029, 2069, 2237, 2243, 2371, 2953, 3067, 3209, 3593, 3643, 3919, 4373, 4597, 4793, 5107, 5569, 5653, 6701, 7451, 7481, 7723, 8101, 8861, 9127]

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
    (10891, 2, [2, 3, 3, 5, 11, 11]),
    (12269, 2, [2, 2, 3067]),
    (14321, 3, [2, 2, 2, 2, 5, 179]),
    (15913, 5, [2, 2, 2, 3, 3, 13, 17]),
    (19403, 2, [2, 89, 109]),
    (19559, 13, [2, 7, 11, 127]),
    (20219, 2, [2, 11, 919]),
    (24247, 3, [2, 3, 3, 3, 449]),
    (30643, 2, [2, 3, 5107]),
    (32233, 5, [2, 2, 2, 3, 17, 79]),
    (37243, 2, [2, 3, 3, 2069]),
    (37861, 2, [2, 2, 3, 5, 631]),
    (39119, 11, [2, 19559]),
    (51803, 2, [2, 59, 439]),
    (53171, 2, [2, 5, 13, 409]),
    (57301, 6, [2, 2, 3, 5, 5, 191]),
    (57731, 2, [2, 5, 23, 251]),
    (59707, 3, [2, 3, 3, 31, 107]),
    (65837, 2, [2, 2, 109, 151]),
    (77659, 2, [2, 3, 7, 43, 43]),
    (97151, 13, [2, 5, 5, 29, 67]),
    (104953, 5, [2, 2, 2, 3, 4373]),
    (110431, 3, [2, 3, 3, 3, 5, 409]),
    (145721, 3, [2, 2, 2, 5, 3643]),
    (178223, 5, [2, 11, 8101]),
    (227167, 3, [2, 3, 37861]),
    (261017, 3, [2, 2, 2, 7, 59, 79]),
    (287141, 2, [2, 2, 5, 7, 7, 293]),
    (289637, 2, [2, 2, 19, 37, 103]),
    (310819, 2, [2, 3, 51803]),
    (310861, 6, [2, 2, 3, 3, 5, 11, 157]),
    (344873, 3, [2, 2, 2, 11, 3919]),
    (401993, 3, [2, 2, 2, 109, 461]),
    (422183, 5, [2, 29, 29, 251]),
    (530869, 2, [2, 2, 3, 13, 41, 83]),
    (574283, 2, [2, 287141]),
    (803987, 2, [2, 401993]),
    (1092241, 11, [2, 2, 2, 2, 3, 3, 5, 37, 41]),
    (1113239, 7, [2, 7, 131, 607]),
    (1460743, 3, [2, 3, 17, 14321]),
    (1539053, 2, [2, 2, 37, 10399]),
    (1943021, 2, [2, 2, 5, 97151]),
    (2149453, 5, [2, 2, 3, 3, 59707]),
    (2226479, 13, [2, 1113239]),
    (2299637, 2, [2, 2, 257, 2237]),
    (2685217, 5, [2, 2, 2, 2, 2, 3, 83, 337]),
    (3168721, 7, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 163]),
    (3568403, 2, [2, 17, 104953]),
    (4984673, 3, [2, 2, 2, 2, 2, 7, 7, 11, 17, 17]),
    (5359763, 2, [2, 347, 7723]),
    (5685451, 3, [2, 3, 5, 5, 29, 1307]),
    (5823073, 5, [2, 2, 2, 2, 2, 3, 3, 20219]),
    (7795379, 2, [2, 73, 107, 499]),
    (8336983, 3, [2, 3, 433, 3209]),
    (12832759, 3, [2, 3, 3, 23, 139, 223]),
    (14510653, 2, [2, 2, 3, 13, 191, 487]),
    (17496343, 5, [2, 3, 3, 547, 1777]),
    (18681323, 2, [2, 11, 41, 139, 149]),
    (28523797, 2, [2, 2, 3, 7, 241, 1409]),
    (29108909, 2, [2, 2, 127, 57301]),
    (44372891, 2, [2, 5, 17, 261017]),
    (48239221, 11, [2, 2, 3, 5, 803987]),
    (51109447, 5, [2, 3, 17, 109, 4597]),
    (58042613, 2, [2, 2, 14510653]),
    (73834799, 11, [2, 19, 1943021]),
    (83094433, 5, [2, 2, 2, 2, 2, 3, 433, 1999]),
    (94750723, 3, [2, 3, 3, 3, 3, 11, 53171]),
    (122260979, 2, [2, 7, 7, 7, 178223]),
    (128107607, 10, [2, 11, 5823073]),
    (289435327, 6, [2, 3, 48239221]),
    (306656683, 5, [2, 3, 51109447]),
    (1226626733, 2, [2, 2, 306656683]),
    (1382940731, 2, [2, 5, 401, 344873]),
    (1492021171, 11, [2, 3, 3, 5, 19, 389, 2243]),
    (1736611963, 2, [2, 3, 289435327]),
    (3232011301, 2, [2, 2, 3, 5, 5, 7, 1539053]),
    (3306969709, 2, [2, 2, 3, 7, 2029, 19403]),
    (5563507121, 3, [2, 2, 2, 2, 5, 131, 530869]),
    (5917178353, 5, [2, 2, 2, 2, 3, 23, 5359763]),
    (6483519883, 2, [2, 3, 3, 3, 7, 89, 439, 439]),
    (8297644387, 2, [2, 3, 1382940731]),
    (12478210777, 10, [2, 2, 2, 3, 3, 10891, 15913]),
    (16658777167, 3, [2, 3, 557, 4984673]),
    (20839343557, 2, [2, 2, 3, 1736611963]),
    (25019909947, 2, [2, 3, 3, 41, 307, 110431]),
    (29200476337, 5, [2, 2, 2, 2, 3, 107, 5685451]),
    (29693250859, 2, [2, 3, 29, 5569, 30643]),
    (32824465763, 2, [2, 11, 1492021171]),
    (33381042727, 5, [2, 3, 5563507121]),
    (37561609117, 2, [2, 2, 3, 3, 3, 1531, 227167]),
    (41742175507, 2, [2, 3, 239, 29108909]),
    (45922741897, 5, [2, 2, 2, 3, 23, 29, 89, 32233]),
    (50103308287, 3, [2, 3, 3, 149, 18681323]),
    (54283874677, 2, [2, 2, 3, 37, 122260979]),
    (58464441067, 2, [2, 3, 47, 47, 67, 65837]),
    (60258279671, 13, [2, 5, 773, 7795379]),
    (62645007457, 5, [2, 2, 2, 2, 2, 3, 3, 751, 289637]),
    (66825573847, 3, [2, 3, 251, 44372891]),
    (71006140237, 2, [2, 2, 3, 5917178353]),
    (75186706627, 3, [2, 3, 3, 3, 3, 1493, 310861]),
    (79367273017, 5, [2, 2, 2, 3, 3306969709]),
    (81381683813, 3, [2, 2, 11, 13, 337, 422183]),
    (83547839407, 6, [2, 3, 24247, 574283]),
    (105053713811, 2, [2, 5, 73, 463, 310819]),
    (136679486233, 5, [2, 2, 2, 3, 107, 157, 263, 1289]),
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
    (623569931094414371, 6, [2, 5, 11, 619, 1553, 1861, 3168721])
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

-- 2. Verified AP-19 and AP-23 prime progressions + obligation lifting

private lemma ap19_primes : ∀ i : Fin 19, (8297644387 + (i : ℕ) * 4180566390).Prime := by
  have hchk : (List.range 19).all (fun i => (8297644387 + i * 4180566390) ∈ certPrimes) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  intro i
  exact certs_all_prime _ (of_decide_eq_true (hchk i.val (List.mem_range.mpr i.isLt)))

private lemma ap23_primes : ∀ i : Fin 23, (224584605939537911 + (i : ℕ) * 18135696597948930).Prime := by
  have hchk : (List.range 23).all (fun i => (224584605939537911 + i * 18135696597948930) ∈ certPrimes) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  intro i
  exact certs_all_prime _ (of_decide_eq_true (hchk i.val (List.mem_range.mpr i.isLt)))

private lemma lift_prime_ap {n a k : ℕ} (hn : 17 ≤ n) (hnp : n.Prime) (hk : 0 < k)
    (hbound : a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1)
    (hap : ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime) :
    ∃ a k : ℕ, n ≤ a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∧
      (a = n ∨ n ∣ k) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime := by
  have hdpos : 0 < k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p :=
    Nat.mul_pos hk (primorial_pos n)
  have hle : n ≤ a := len_le_start_of_prime_ap (by omega) hdpos hap
  have hcop : Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) :=
    coprime_start_primorial (by omega) hdpos hap
  have hdich : a = n ∨ n ∣ k := by
    rcases prime_len_dichotomy (by omega) hnp hdpos hap with ha_eq | hn_dvd_d
    · exact Or.inl ha_eq
    · right
      have hncop : Nat.Coprime n (∏ p ∈ (Finset.range n).filter Nat.Prime, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
        exact (Nat.coprime_primes hnp hprime).mpr (ne_of_gt (Finset.mem_range.mp hmem))
      exact hncop.dvd_of_dvd_mul_right hn_dvd_d
  exact ⟨a, k, hle, hk, hcop, hdich, hbound, hap⟩

private lemma case_17_to_27 {n : ℕ} (hn17 : 17 ≤ n) (hn27 : n ≤ 27) (hnp : n.Prime) :
    ∃ a k : ℕ, n ≤ a ∧ 0 < k ∧
      Nat.Coprime a (∏ p ∈ (Finset.range n).filter Nat.Prime, p) ∧
      (a = n ∨ n ∣ k) ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime := by
  have hcases : n = 17 ∨ n = 19 ∨ n = 23 := by
    have hfin : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
        n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 := by omega
    rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hnp (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hnp (by decide)
    · exact absurd hnp (by decide)
    · exact absurd hnp (by decide)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hnp (by decide)
    · exact absurd hnp (by decide)
    · exact absurd hnp (by decide)
    · exact absurd hnp (by decide)
  rcases hcases with rfl | rfl | rfl
  · have hap : ∀ i : Fin 17, (8297644387 + (i : ℕ) * 4180566390).Prime := ap_of_longer (by decide) ap19_primes
    rcases primorial_dvd_step (by decide) hap with ⟨k, hdk⟩
    have hdk' : 4180566390 = k * ∏ p ∈ (Finset.range 17).filter Nat.Prime, p := by rw [mul_comm, ← hdk]
    have hkpos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hk; simp at hdk; exact hk
    have h17 : Nat.factorial 17 = 355687428096000 := by decide
    have hbound : 8297644387 + (17 - 1) * (k * ∏ p ∈ (Finset.range 17).filter Nat.Prime, p) ≤ Nat.factorial 17 + 1 := by
      rw [← hdk', h17]; omega
    exact lift_prime_ap (by omega) hnp hkpos hbound (fun i => by simpa [← hdk'] using hap i)
  · have hap : ∀ i : Fin 19, (8297644387 + (i : ℕ) * 4180566390).Prime := ap19_primes
    rcases primorial_dvd_step (by decide) hap with ⟨k, hdk⟩
    have hdk' : 4180566390 = k * ∏ p ∈ (Finset.range 19).filter Nat.Prime, p := by rw [mul_comm, ← hdk]
    have hkpos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hk; simp at hdk; exact hk
    have h19 : Nat.factorial 19 = 121645100408832000 := by decide
    have hbound : 8297644387 + (19 - 1) * (k * ∏ p ∈ (Finset.range 19).filter Nat.Prime, p) ≤ Nat.factorial 19 + 1 := by
      rw [← hdk', h19]; omega
    exact lift_prime_ap (by omega) hnp hkpos hbound (fun i => by simpa [← hdk'] using hap i)
  · have hap : ∀ i : Fin 23, (224584605939537911 + (i : ℕ) * 18135696597948930).Prime := ap23_primes
    rcases primorial_dvd_step (by decide) hap with ⟨k, hdk⟩
    have hdk' : 18135696597948930 = k * ∏ p ∈ (Finset.range 23).filter Nat.Prime, p := by rw [mul_comm, ← hdk]
    have hkpos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hk; simp at hdk; exact hk
    have h23 : Nat.factorial 23 = 25852016738884976640000 := by decide
    have hbound : 224584605939537911 + (23 - 1) * (k * ∏ p ∈ (Finset.range 23).filter Nat.Prime, p) ≤ Nat.factorial 23 + 1 := by
      rw [← hdk', h23]; omega
    exact lift_prime_ap (by omega) hnp hkpos hbound (fun i => by simpa [← hdk'] using hap i)

-- 3. Strengthened residual hypotheses and main reduction

/-- Residual Hypothesis 1 (primes `n ≥ 29` with `n ≡ 1 [MOD 4]`):
existence of `0 < k` and `a` giving an `n`-term prime AP with step `k * P(n - 1)` and last term `≤ n! + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n.Prime → n % 4 = 1 →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime

/-- Residual Hypothesis 2 (primes `n ≥ 29` with `n ≡ 3 [MOD 4]`):
existence of `0 < k` and `a` giving an `n`-term prime AP with step `k * P(n - 1)` and last term `≤ n! + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n.Prime → n % 4 = 3 →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1.H2 := by
  intro h1 h2 n hn17 hnp
  by_cases hn27 : n ≤ 27
  · exact case_17_to_27 hn17 hn27 hnp
  have hn29 : 29 ≤ n := by
    by_contra hlt
    have : n = 28 := by omega
    subst this
    exact absurd hnp (by decide)
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by
    rcases hnp.eq_two_or_odd with rfl | hodd
    · omega
    · omega
  rcases hmod4 with h41 | h43
  · obtain ⟨a, k, hk, hbound, hap⟩ := h1 n hn29 hnp h41
    exact lift_prime_ap (by omega) hnp hk hbound hap
  · obtain ⟨a, k, hk, hbound, hap⟩ := h2 n hn29 hnp h43
    exact lift_prime_ap (by omega) hnp hk hbound hap

end OMA.R_oeis_a005115_R1_H2_R1

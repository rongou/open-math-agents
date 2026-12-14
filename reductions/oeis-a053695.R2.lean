import OMAStatements.S_oeis_a053695

-- Credit: @Ethant35
/-!
# Dyadic upper and lower estimates for the prime-gap problem

At scale m use the cutoff 2^(m+3) and the integer length ceil(m²/3).
One short-interval assertion gives a prime in every interval of twice
this length on the next dyadic block. A different assertion gives a single
empty open interval of the original length below the cutoff. Neither uses
the record predicate, the enumeration of primes, or any other hypothesis.

The thresholds differ because the lower estimates can be certified using
just one divisor per integer, while the upper estimates require prime covers.
-/

namespace OMA.R_oeis_a053695_R2

open OMA.S_oeis_a053695

/-- Uniform existence of a prime just to the right of each point. -/
def H1 : Prop :=
  ∀ m : ℕ, 21 ≤ m → ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3)

/-- Existence of one long composite run starting below each power of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 75 ≤ m → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

/-- A list of proper divisors, in order, certifies an empty open interval.
No primality assumption is needed on either endpoint. -/
theorem composite_run (a b : ℕ) (ds : List ℕ)
    (hlen : b ≤ a + 1 + ds.length)
    (hd : (ds.zipIdx (a + 1)).all
      (fun t => 1 < t.1 && t.1 < t.2 && t.2 % t.1 == 0) = true) :
    ∀ y : ℕ, a < y → y < b → ¬ y.Prime := by
  intro y hy hyb
  let i := y - (a + 1)
  have hi : i < (ds.zipIdx (a + 1)).length := by
    rw [List.length_zipIdx]; unfold i; omega
  have he := List.all_eq_true.mp hd _ (List.getElem_mem hi)
  rw [List.getElem_zipIdx] at he
  have hiy : a + 1 + i = y := by unfold i; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hiy] at he
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he.2) he.1.1 he.1.2

-- The following criterion adapts the converse direction of the following lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-509519.R1.H1.lean#L11-L23 (via LTS Wiki)
/-- The prime check needs only one gcd. A composite has a factor no
larger than its square root. -/
theorem prime_by_gcd {d q : ℕ} (hq : 2 ≤ q) (hbound : q < (d + 1) ^ 2)
    (hg : Nat.gcd q d.factorial = 1) : q.Prime := by
  by_contra hn
  have hs : q.minFac ≤ d := by
    by_contra! h
    exact (not_le_of_gt hbound)
      ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  have hd : q.minFac ∣ Nat.gcd q d.factorial :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (Nat.minFac_pos q) hs)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : q ≠ 1)).ne_one (Nat.dvd_one.mp hd)

/-- Consecutive selected primes may skip intermediate primes. The check
only needs a bound for the distance between successive entries. -/
theorem prime_cover (a b w d : ℕ) (l : List ℕ)
    (ha : 2 ≤ a) (hb : b + w ≤ (d + 1) ^ 2) (hl : b ≤ l.getLastD a)
    (h : (l.zip (a :: l)).all
      (fun z => z.1 ≤ z.2 + w && Nat.gcd z.1 d.factorial == 1) = true) :
    ∀ x : ℕ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + w := by
  intro x hax hxb
  have hx : 2 ≤ x := ha.trans hax
  clear ha
  induction l generalizing a with
  | nil => simp only [List.getLastD_nil] at hl; omega
  | cons q l ih =>
    rw [List.getLastD_cons] at hl
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    by_cases hq : x < q
    · exact ⟨q, prime_by_gcd (by omega) (by omega) h.1.2, hq, by omega⟩
    · exact ih q hl h.2 (by omega)

theorem join_cover {a b c w : ℕ}
    (l : ∀ x : ℕ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + w)
    (r : ∀ x : ℕ, b ≤ x → x < c → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + w) :
    ∀ x : ℕ, a ≤ x → x < c → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + w := by
  intro x hx hy
  by_cases h : x < b
  · exact l x hx h
  · exact r x (Nat.le_of_not_gt h) hy

-- The first-prime argument adapts the unbounded-gap proof to an arbitrary interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a053695.R1.H2.lean#L21-L43 (via LTS Wiki)
theorem gap_of_empty {x d : ℕ} (hx : 2 ≤ x)
    (he : ∀ y : ℕ, x < y → y < x + d → ¬ y.Prime) :
    ∃ k : ℕ, Nat.nth Nat.Prime k ≤ x ∧ d ≤ gap k := by
  classical
  have hex : ∃ j, x < Nat.nth Nat.Prime j := by
    refine ⟨x + 1, ?_⟩
    exact Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
  have htop := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro h
    rw [h, Nat.nth_prime_zero_eq_two] at htop
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlow := Nat.le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  rw [hk] at htop
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
  have hhigh : x + d ≤ Nat.nth Nat.Prime (k + 1) :=
    not_lt.mp fun h => he _ htop h hp
  exact ⟨k, hlow, by unfold gap; omega⟩

theorem gap_of_prime {k q d : ℕ} (hq : q.Prime) (hlo : Nat.nth Nat.Prime k < q)
    (hhi : q ≤ Nat.nth Nat.Prime k + d) : gap k ≤ d := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hk : k < Nat.count Nat.Prime q := by
    apply hmono.lt_iff_lt.mp
    rwa [Nat.nth_count hq]
  have h := hmono.monotone (show k + 1 ≤ Nat.count Nat.Prime q from hk)
  rw [Nat.nth_count hq] at h
  change Nat.nth Nat.Prime (k + 1) ≤ q at h
  unfold gap
  omega

theorem first_crossing (d : ℕ) (hex : ∃ i, d ≤ gap i) :
    ∃ j : ℕ, IsRecord j ∧ d ≤ gap j ∧ ∀ k, d ≤ gap k → j ≤ k := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  intro i hi
  exact (lt_of_not_ge (Nat.find_min hex hi)).trans_le (Nat.find_spec hex)

theorem records_infinite : Set.Infinite {g : ℕ | ∃ k, IsRecord k ∧ gap k = g} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let a := (n + 2).factorial
  have ha : 0 < a := Nat.factorial_pos _
  have he : ∀ y : ℕ, a + 1 < y → y < a + 1 + (n + 1) → ¬ y.Prime := by
    intro y h hy
    have hf : y - a ∣ a := Nat.dvd_factorial (by omega) (by omega : y - a ≤ n + 2)
    have hd : y - a ∣ y := by
      have hh := Nat.dvd_add hf (dvd_refl (y - a))
      rwa [show a + (y - a) = y by omega] at hh
    exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)
  obtain ⟨i, _, hi⟩ := gap_of_empty (by omega) he
  obtain ⟨j, hj, hge, _⟩ := first_crossing (n + 1) ⟨i, hi⟩
  exact ⟨gap j, ⟨j, hj, rfl⟩, hge⟩

/-- A record at the next rank exceeds every earlier gap, including those
that were not themselves records. Use the first crossing of the earlier
value to find its witness in the increasing enumeration. -/
theorem earlier_bound {n k : ℕ} (hk : IsRecord k) (he : gap k = recordGap (n + 1))
    {i : ℕ} (hi : Nat.nth Nat.Prime i < Nat.nth Nat.Prime k) : gap i ≤ recordGap n := by
  classical
  obtain ⟨j, hj, hge, hle⟩ := first_crossing (gap i) ⟨i, le_rfl⟩
  have hjk := (hle i le_rfl).trans_lt ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hi)
  let R := fun g : ℕ => ∃ l, IsRecord l ∧ gap l = g
  have hval : recordGap (Nat.count R (gap j)) = gap j := Nat.nth_count (p := R) ⟨j, hj, rfl⟩
  have hmono : StrictMono recordGap := Nat.nth_strictMono records_infinite
  have hidx : Nat.count R (gap j) < n + 1 := by
    apply hmono.lt_iff_lt.mp
    rw [hval, ← he]
    exact hk j hjk
  exact hge.trans (hval.symm.le.trans (hmono.monotone (Nat.le_of_lt_succ hidx)))

theorem record_start {n k : ℕ} (he : gap k = recordGap (n + 1)) :
    3 ≤ Nat.nth Nat.Prime k := by
  have hk : k ≠ 0 := by
    intro h
    subst k
    have h1 : gap 0 = 1 := by simp [gap, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    have hm : StrictMono recordGap := Nat.nth_strictMono records_infinite
    have hlt := hm (show 0 < n + 1 by omega)
    obtain ⟨j, _, hj⟩ := Nat.nth_mem_of_infinite records_infinite 0
    change gap j = recordGap 0 at hj
    have hp := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self j)
    change Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) at hp
    unfold gap at hj
    omega
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.pos_of_ne_zero hk)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact h

/- For each upper estimate the certificate lists a sparse chain of primes.
   All gcd checks and distances are computed in the kernel. For longer
   lists, each byte of data (low byte first) is half the increment to
   the next prime, starting at the odd integer just below the block.
   The scan reconstructs the list. No decoding correctness lemma is needed
   because the reconstructed list itself is verified by prime_cover. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_base1 :
    ∀ x : ℕ, 3 ≤ x → x < 7 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 :=
  prime_cover 3 7 2 3
      [5, 7]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_base2 :
    ∀ x : ℕ, 7 ≤ x → x < 23 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 4 :=
  prime_cover 7 23 4 5
      [11, 13, 17, 19, 23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_base3 :
    ∀ x : ℕ, 23 ≤ x → x < 113 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 8 :=
  prime_cover 23 113 8 11
      [31, 37, 43, 47, 53, 61, 67, 73, 79, 83, 89, 97, 103, 109, 113]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_base4 :
    ∀ x : ℕ, 113 ≤ x → x < 256 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 16 :=
  prime_cover 113 256 16 16
      [127, 139, 151, 167, 181, 197, 211, 227, 241, 257]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_5 :
    ∀ x : ℕ, 256 ≤ x → x < 512 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 18 :=
  prime_cover 256 512 18 23
      [271, 283, 293, 311, 317, 331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_6 :
    ∀ x : ℕ, 512 ≤ x → x < 1024 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 24 :=
  prime_cover 512 1024 24 32
      [523, 547, 571, 593, 617, 641, 661, 683, 701, 719, 743, 761, 773, 797, 821, 839, 863, 887,
      911, 929, 953, 977, 997, 1021, 1039]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_7 :
    ∀ x : ℕ, 1024 ≤ x → x < 2048 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 34 :=
  prime_cover 1024 2048 34 45
      [1051, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439,
      1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879,
      1913, 1933, 1951, 1979, 2011, 2039, 2069]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_8 :
    ∀ x : ℕ, 2048 ≤ x → x < 4096 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 44 :=
  prime_cover 2048 4096 44 64
      [2089, 2131, 2161, 2203, 2243, 2287, 2311, 2351, 2393, 2437, 2477, 2521, 2557, 2593, 2633,
      2677, 2719, 2753, 2797, 2837, 2879, 2917, 2957, 3001, 3041, 3083, 3121, 3163, 3203, 3229,
      3271, 3313, 3347, 3391, 3433, 3469, 3511, 3547, 3583, 3623, 3659, 3701, 3739, 3779, 3823,
      3863, 3907, 3947, 3989, 4027, 4057, 4099]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_9 :
    ∀ x : ℕ, 4096 ≤ x → x < 8192 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 54 :=
  prime_cover 4096 8192 54 90
      [4139, 4177, 4231, 4283, 4337, 4391, 4441, 4493, 4547, 4597, 4651, 4703, 4751, 4801, 4831,
      4877, 4931, 4973, 5023, 5077, 5119, 5171, 5209, 5261, 5309, 5351, 5399, 5449, 5503, 5557,
      5591, 5641, 5693, 5743, 5791, 5843, 5897, 5939, 5987, 6037, 6091, 6143, 6197, 6247, 6301,
      6353, 6397, 6451, 6491, 6529, 6581, 6619, 6673, 6719, 6763, 6803, 6857, 6911, 6961, 7013,
      7057, 7109, 7159, 7213, 7253, 7307, 7351, 7393, 7433, 7487, 7541, 7591, 7643, 7691, 7741,
      7793, 7841, 7883, 7937, 7963, 8017, 8069, 8123, 8171, 8221]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_10 :
    ∀ x : ℕ, 8192 ≤ x → x < 16384 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 68 :=
  prime_cover 8192 16384 68 128
      [8243, 8311, 8377, 8443, 8501, 8563, 8629, 8693, 8761, 8821, 8887, 8951, 9013, 9067, 9133,
      9199, 9257, 9323, 9391, 9439, 9497, 9551, 9619, 9679, 9743, 9811, 9871, 9931, 9973, 10039,
      10103, 10169, 10223, 10289, 10357, 10399, 10463, 10531, 10597, 10663, 10729, 10789, 10853,
      10909, 10973, 11027, 11093, 11161, 11213, 11279, 11329, 11393, 11447, 11503, 11551, 11617,
      11681, 11743, 11807, 11867, 11933, 11987, 12049, 12113, 12163, 12227, 12289, 12347, 12413,
      12479, 12547, 12613, 12671, 12739, 12799, 12853, 12919, 12983, 13049, 13109, 13177, 13241,
      13309, 13367, 13421, 13487, 13553, 13619, 13687, 13751, 13807, 13873, 13933, 13999, 14057,
      14107, 14173, 14221, 14281, 14347, 14411, 14479, 14543, 14593, 14657, 14723, 14783, 14851,
      14897, 14957, 15017, 15083, 15149, 15217, 15277, 15331, 15391, 15451, 15511, 15569, 15629,
      15683, 15749, 15817, 15881, 15937, 16001, 16069, 16127, 16193, 16253, 16319, 16381, 16447]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_11 :
    ∀ x : ℕ, 16384 ≤ x → x < 32768 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 82 :=
  prime_cover 16384 32768 82 181
      [16453, 16529, 16607, 16673, 16747, 16829, 16903, 16981, 17053, 17123, 17203, 17257, 17333,
      17401, 17483, 17551, 17627, 17707, 17789, 17863, 17939, 18013, 18089, 18169, 18251, 18329,
      18401, 18481, 18553, 18617, 18691, 18773, 18839, 18919, 19001, 19081, 19163, 19237, 19319,
      19391, 19471, 19553, 19609, 19687, 19763, 19843, 19919, 19997, 20071, 20149, 20231, 20297,
      20369, 20443, 20521, 20599, 20681, 20759, 20809, 20887, 20963, 21031, 21107, 21187, 21269,
      21347, 21419, 21499, 21577, 21649, 21727, 21803, 21881, 21961, 22039, 22111, 22193, 22273,
      22349, 22409, 22483, 22549, 22621, 22699, 22777, 22859, 22937, 23017, 23099, 23173, 23251,
      23333, 23399, 23473, 23549, 23629, 23689, 23767, 23833, 23911, 23993, 24071, 24151, 24229,
      24281, 24359, 24439, 24517, 24593, 24671, 24749, 24821, 24889, 24971, 25037, 25117, 25189,
      25261, 25343, 25423, 25471, 25541, 25621, 25703, 25771, 25849, 25931, 26003, 26083, 26161,
      26237, 26317, 26399, 26479, 26561, 26641, 26723, 26801, 26881, 26959, 27031, 27109, 27191,
      27271, 27337, 27409, 27487, 27551, 27631, 27701, 27779, 27851, 27919, 28001, 28081, 28163,
      28229, 28309, 28387, 28463, 28541, 28621, 28703, 28771, 28843, 28921, 28979, 29059, 29137,
      29209, 29287, 29363, 29443, 29501, 29581, 29663, 29741, 29819, 29881, 29959, 30029, 30109,
      30187, 30269, 30347, 30427, 30509, 30577, 30649, 30727, 30809, 30881, 30949, 31019, 31091,
      31159, 31237, 31319, 31397, 31477, 31547, 31627, 31699, 31771, 31849, 31907, 31981, 32063,
      32143, 32213, 32261, 32341, 32423, 32503, 32579, 32653, 32719, 32801]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cover_12 :
    ∀ x : ℕ, 32768 ≤ x → x < 65536 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 96 :=
  prime_cover 32768 65536 96 256
      [32843, 32939, 33029, 33119, 33211, 33301, 33391, 33487, 33581, 33647, 33739, 33829, 33923,
      34019, 34061, 34157, 34253, 34337, 34429, 34519, 34613, 34703, 34781, 34877, 34963, 35059,
      35153, 35227, 35323, 35419, 35509, 35603, 35677, 35771, 35863, 35951, 36037, 36131, 36217,
      36313, 36389, 36479, 36571, 36653, 36749, 36833, 36929, 37021, 37117, 37201, 37277, 37369,
      37463, 37549, 37643, 37717, 37813, 37907, 37997, 38083, 38177, 38273, 38351, 38447, 38543,
      38639, 38729, 38821, 38917, 38993, 39089, 39181, 39251, 39343, 39439, 39521, 39607, 39703,
      39799, 39887, 39983, 40063, 40153, 40241, 40289, 40361, 40433, 40529, 40609, 40699, 40787,
      40883, 40973, 41057, 41149, 41243, 41333, 41413, 41507, 41603, 41687, 41777, 41863, 41959,
      42043, 42139, 42227, 42323, 42409, 42499, 42589, 42683, 42773, 42863, 42953, 43049, 43133,
      43223, 43319, 43411, 43499, 43591, 43669, 43759, 43853, 43943, 44029, 44123, 44207, 44293,
      44389, 44483, 44579, 44657, 44753, 44843, 44939, 45013, 45083, 45179, 45263, 45343, 45439,
      45533, 45613, 45707, 45779, 45869, 45959, 46051, 46147, 46237, 46327, 46411, 46507, 46601,
      46691, 46771, 46867, 46957, 47051, 47147, 47237, 47317, 47407, 47501, 47591, 47681, 47777,
      47869, 47963, 48049, 48131, 48221, 48313, 48409, 48497, 48593, 48679, 48767, 48859, 48953,
      49043, 49139, 49223, 49307, 49393, 49481, 49559, 49639, 49727, 49823, 49919, 49999, 50093,
      50177, 50273, 50363, 50459, 50551, 50647, 50741, 50833, 50929, 51001, 51071, 51157, 51241,
      51329, 51421, 51517, 51613, 51691, 51787, 51871, 51949, 52027, 52121, 52201, 52291, 52387,
      52457, 52553, 52639, 52733, 52817, 52903, 52999, 53093, 53189, 53281, 53377, 53453, 53549,
      53639, 53731, 53819, 53899, 53993, 54083, 54167, 54251, 54347, 54443, 54539, 54631, 54727,
      54799, 54881, 54973, 55061, 55147, 55243, 55339, 55411, 55501, 55589, 55681, 55763, 55849,
      55933, 56009, 56101, 56197, 56269, 56359, 56453, 56543, 56633, 56713, 56809, 56897, 56993,
      57089, 57179, 57271, 57367, 57457, 57529, 57601, 57697, 57793, 57881, 57977, 58073, 58169,
      58243, 58337, 58427, 58511, 58603, 58699, 58789, 58831, 58921, 59011, 59107, 59197, 59281,
      59377, 59473, 59567, 59663, 59753, 59833, 59929, 60017, 60107, 60169, 60259, 60353, 60449,
      60539, 60631, 60727, 60821, 60917, 61007, 61099, 61169, 61261, 61357, 61441, 61519, 61613,
      61703, 61781, 61871, 61967, 62057, 62143, 62233, 62327, 62423, 62507, 62603, 62687, 62773,
      62869, 62939, 63031, 63127, 63211, 63299, 63391, 63487, 63577, 63671, 63761, 63857, 63949,
      64037, 64123, 64217, 64303, 64399, 64489, 64579, 64667, 64763, 64853, 64937, 65033, 65129,
      65213, 65309, 65393, 65479, 65563]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_13_0 :
    ∀ x : ℕ, 65535 ≤ x → x < 113453 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 114 :=
  prime_cover 65535 113453 114 362
    (let data : ℕ := 0x38363334393936233934323438373534393936363539393634303639322236393633362d3939383732373633393537393935393738313836302236383736383339333738373839393037303239373534333335373938393936393934363836362a2e2f33372d2c3936373833393936343630382839393336383139383937392d352d3931392f3937353937302f3738392b393239273138392b3935373830333430363833363937303335343236342f373938393435343539313833363738362b383331363839343831333237363836333637383439392d38362b3938343938361c322d392e393333323138373336383636363738393736383433382b2d35373539393930283336383439383639362a3939303937363939383337363939352d3633363738393936343939383637363638343932333739363236372d392f393736393635373333332a32392e393839362b39363239373935343839373036322d3735392b36353438393436323138362e383039363333393337383636333135392a2e39332f3939373837353637353939363736353939363939343633383438373939383435363337383637323939373936383733393935393735373837333639353938
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 65535).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_13_1 :
    ∀ x : ℕ, 113453 ≤ x → x < 131072 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 114 :=
  prime_cover 113453 131072 114 362
    (let data : ℕ := 0x39391f383732373230343839303937393534383439382d3933372f37393338333633343338363936272d3637392c31353432372f3631323738393739393332371d37383937352d39343633302f373539363336273937333632223939393038373930393938373638343938343932343627382e36323939373537353733362f3933312d38362d3739383933343939382a333739392f2b353438283939383937303932373929342d39
     let steps := (List.range 168).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 113453).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_13 :
    ∀ x : ℕ, 65536 ≤ x → x < 131072 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 114 := by
  intro x hx hxe
  exact (join_cover cover_13_0 cover_13_1) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_14_0 :
    ∀ x : ℕ, 131071 ≤ x → x < 186799 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 132 :=
  prime_cover 131071 186799 132 512
    (let data : ℕ := 0x3142423c3f3c3840424140393542423f403f393f3f3e40413a42414240423f3c3f3f413d414240413c42403f3f3b42303742423f41343e424038403f394142423d2a424140413f3f313c38403f3f383a3e40414240323c4240423f413f3f403840393f334241364039423f413d3b423f3f3c394237423c422a413a3f363c423e3c3f4041423d3f4242353c424041423c4042413c403f3b3d3f42423f414042423f41424237383f3c40383c423f423d3f3e303a3e3f40423c3f41403f3c36363e3c40413f423d3f42413742423c3c3f423f3f41403f413f3a41423a424140393032424038423f42393a423c322d3f424042412e3f413d33383a3c2340414240394235423f42423c3f424242403f3941403b424240393e422e3f3e3c3a414240413d38423f423a413c3f3f4240423c3b403f3f423b4236424240413d3b3f3f3a4140413c423c423f3c3f403c353c3f4041403e40413f42403c413c3c393f424242343c4236393b424239423c37424140413c423f42403f30423f393b42423f42404242364137423e4240393f3342423e42423f423d423e3d3e3f4240414042423c423f3842373f413d3f38403c33423c3f42363c412a423636424033413f4242403b42
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 131071).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_14_1 :
    ∀ x : ℕ, 186799 ≤ x → x < 242647 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 132 :=
  prime_cover 186799 242647 132 512
    (let data : ℕ := 0x3f4042423c3542403f3e3d413940414042412e39393f3f3b4240423b3f4242424042413f423f3c423d323f42423d3e423d423f42423c3f41403e3f3f403c3c3c3b403842423f342c423c3640424239383c423f3a3f3e3f3d353c3f3f3741404142374241423f423d3f423b4041343c423f423c3f3c3c3c41423d3f413c3d3c41423d3c3f3642413c3d3f41423d3f3e3f3f3f404142423c2d3d363f3c42324240423f393f413d42383f423f37413f403f3c41424240414240423f3f3f363e42343f3f413d41403c41403e3d3f3641393a3e3f4242423c373f363c3f413f403c3f3f413d41423f4240423c423b3a413c303f36393f3f403c3c4241403c3c424131413c40413c404142423d3c3e42423f3c3d413d4235423f3f3f404142423c3f3f4033413f423f3a3c3f3342413c3f403e3f3c3f3f40424140413d4128423641423f4240423b393642424038343f3c3b3c3d363f413c424041393d393f394233423f423c3c413f3f404230424136403c3c42423f383d42413f4042423c3c35424240423c3f38423c3a3c4242353c423d3f3e423f42363c313c3e4042423e423c4042423c3f42414242373c35424041333f42423f3c3a3f4241364035403f413d42423b
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 186799).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_14_2 :
    ∀ x : ℕ, 242647 ≤ x → x < 262144 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 132 :=
  prime_cover 242647 262144 132 512
    (let data : ℕ := 0x4042413f403f393e40423c3f393c3f423c3b3f30403f3c3c3f42423e42423f423d3f41422e3c3b40423e3942403f3e394240423c3f41403e3d41403f41423940413a3e3a4142423d393c3342383f3d3f3e423042423a42423b40423c3f41373f36363b3c4240413d364142424240423e3c394237413f403c39414042323f3a3f3c3b3a354041424240424236413c423942393f423c3d3f414033413c4242
     let steps := (List.range 158).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 242647).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_14 :
    ∀ x : ℕ, 131072 ≤ x → x < 262144 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 132 := by
  intro x hx hxe
  exact (join_cover cover_14_0 (join_cover cover_14_1 cover_14_2)) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_15_0 :
    ∀ x : ℕ, 262143 ≤ x → x < 325667 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 :=
  prime_cover 262143 325667 150 724
    (let data : ℕ := 0x4b454a454647454842493c484b3c4b4a493e3d3f48484b3e49474b48454b40454b4748464b4a4b4546484b414b48494a454b404b4b4b323f494a4248454047454b40484b4a4b434a46454a49414348474641464a4b494833483f4547454b3f494b4b4a464448494b484a4b404b48474b494a4948444b4b433f4b484b334a48404b4745434a45404b484b3f4b4b4847404b4b424a45464a494b4b4b4a49444b43484b4b4b414545374b484a4548464b4b4a454b4b4b43423e464b4b3f48474b45463f4a40454b4b41464b484b4b4b4b4a45494b3e4b4b484540424a4842494a493f4b45414846443f463f424b443949424146483c4847484b484b4b4b494a42494b4a4b4b463e4b4543454b3b4648484446444b404b3f3f45484a3d4b4a4b4b484b4b494a48464b474648473d4b454b453e4b424b49484a454b254b454a4b42464a48494a494a4540424a3f3c45494b424b4b4a4b4b463f4a45454b493f48484b4b484a4b484639484b4b354644464b454b4448464a45494b4844494148484b48463645484b4a464b48414644454b3d424b424a494b4b484b4b4b4a4b434b4b4b4a42464b3c4a454344454842404a484b4b3a4b3c48414b464b4a4548453d48474640
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 262143).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_15_1 :
    ∀ x : ℕ, 325667 ≤ x → x < 389047 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 :=
  prime_cover 325667 389047 150 724
    (let data : ℕ := 0x4849443d4a46484b3b3a424a3d4848473c484b43413d4844464b4b42414b46454247464545484a454b4b39494a4b3d4b3e4b3948334b464a4b4b464b454b4b484a3745484a4647484b4845434b454541374a424b464241424b464137364b4a484b4b49473c494b4b3c4b484745424947464b4b4a4b464b4a43383f48434b3e464b4b3848424b4b2e4a48494b384b4b464a454b4b4b3d4746454a49484b44494a33434b4a494b484a45494a46414b454b4b4b46394b4a3d414b4b3a4b48444648484b443c3f46473c49483c454b3e4b4b464b4a4b454641454b4647464b4b4a494b4b3b464a454239494b4247484b4b4b464b44494a48464b4a433f484a464a45494a45374b47464a4b404b4b4742424b454947463e494a4b494547493647463c48414b48494847464a3949474b4648453c4a4b484b4b404b4a464a484b493f45444647464b483b494845484b454a4b4b454b49454a4b454945454745484b49484b484b4b414648444b464b3945474b4b4b46454b4a4b494446484b4542413f464b454b4b484b41464b4a464b484a49444b4b4b43484b4b4b45424a484b49484a3f493c4a4548494b484b3f4a42463e484948484b444944464a484941433b4b484849
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 325667).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_15_2 :
    ∀ x : ℕ, 389047 ≤ x → x < 452549 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 :=
  prime_cover 389047 452549 150 724
    (let data : ℕ := 0x4a3d4a484b49484b4a463845423f4b4647464b3c4b4b4a4b4b4047484932484b4b4b46444b4348484b4b4248474b4b484b4347454b494a4b46473c4641464a404a4b4648454a3045404b4b41484b48494a4b404a494a4b45464b4b4b484b44464a3d45474b4b39464844483c433f48424b484b4748494a4b494b4a4b464b454b483f414b4549454a464a43424a42464b444b4b434b4b48424a4b4849484b4a464b45444b4b4b434b394b3f3f4b4b4b4a494b424b474b49443a4b4b4b4a3d4a494a494445403c4b484b4b3e493c4b454a4b4b434a3f48494b41464b48473f4641464b3e484b48403c3c4a494b4b4a464b424a4b49484a4246444b484b494b444b4b45493f454b44394947433f48454b4a484b463c3e374b484746354b4348474b42464a43414b4b3f483f454b483c403e404b47454647404b4b4a4b484645473f45484548464b48424a37484b47464b48474b453a4a46474b4b4948454b4a453d3845484849484448494b41494a4b4b494b4b4b4a45464a4b4b334546484b4b4a463b49483c3e463c42484b3945423f47464b4b48454442484b4b494a434b4b4a424947464b4845454a4b48464a4b4845404b4547484b49484a454b43484248483947
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 389047).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_15_3 :
    ∀ x : ℕ, 452549 ≤ x → x < 516091 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 :=
  prime_cover 452549 516091 150 724
    (let data : ℕ := 0x46454b4845483f48364a4b48464b4b4a494b2f3c49424b4b4a4b42483c4b463e49444b484b464a454b40474b4848494a3f46484a4b4849484b3b45464547483144494b4b48474b464b4a4b48423c4b49454448344a4b484b484b49484b3f484b424844404b42414549414b494b45424b4745484b464a4b4b42494a4b4845454b4642453e464749454b42454b394b424b4b44464b4b424b474b4549484b474b494a464845383f3d4a49481748434b4b4a4647454b464b47424b494b41454b4944394b494a4b48463f4b444b4848464b4a464b47404b4a49414b4947494446484b3c484545474641484b4b4b48484b4b494742454b45434a484b4b464a4b464b4b3f483f44494b484b4b4847454b4b48423f4b46484a3f4846454245454b484b4a45433f3f4a3f46424a494b454b444b434b4b4a4b46424b47484b4b493e4842464a464b4b4a45483f434b4443423e464b4b4b4b484a4849484b4b454b444b4b46484b4a464b42454a464b48384b494a42484b453c45464a3d45414845464749414b424647454b4546414b49444b48494a464b47484b494b3e453a444b3f464b473f4246483f4b4244494a4543444b464a4248463e434b4b414b40484a42464b3f4746
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 452549).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_15_4 :
    ∀ x : ℕ, 516091 ≤ x → x < 524288 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 :=
  prime_cover 516091 524288 150 724
    (let data : ℕ := 0x484b4b464a404b47423d4b454b3c424b4b4a4947434a4948474942474b493c4b484b414b493e48494b4b4a46474641363f46484a4b454642484847
     let steps := (List.range 59).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 516091).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_15 :
    ∀ x : ℕ, 262144 ≤ x → x < 524288 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 150 := by
  intro x hx hxe
  exact (join_cover (join_cover cover_15_0 cover_15_1) (join_cover cover_15_2 (join_cover cover_15_3 cover_15_4))) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_0 :
    ∀ x : ℕ, 524287 ≤ x → x < 597391 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 524287 597391 172 1024
    (let data : ℕ := 0x55565556555450515544394951504e495052535253544f45565556515553544e5256484e555654514f5156545553554d55535151554a54555156554e5055505556545556545551564f564f5456524d55515654555654525354554d55504f56555355535451544c4a5554564e55564c4e515052534f444f5154514a54514f4d5455545456544b5553544e55535446534c5654545256524e53524b53525454475451545254535551544e534f56545155475451555055564f565554564b5247515553493b555654545455425456524b50544e5254544e545355565250545154424654534b465355544a524d51544e555354515253555451544b5154565455565554424d52534555534e4f5654515553555453554d5550515556554e5355534f515145544455504f54504f44555453554b565455564b434e51564e40515655505556524e53555655505547554d4b4b5251484d544c5352545654525456524d544f56514e555646545655515352534c414b524b4b4e5655534e4f54564555565554564b5155535254514d4345564e554d545455515453554d554b4d5455564b545551515354515452503f554e534555484e56523f5456525451534f56515553484e484953
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 524287).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_1 :
    ∀ x : ℕ, 597391 ≤ x → x < 669931 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 597391 669931 172 1024
    (let data : ℕ := 0x544c4a51545556544c54485456555654544c5049564f5154534353555355565451545554515456555156554a4c5355565554545051555054554d54544e4e5554564b4f50555354515554514a5554454d42494d55504b554e4a52544d545545544d5455565455544d5155504956555154564e544b55563c5448513a5156555345484b4f54564c50515250525352514e5153394656555355545345545254534e5554505152505553544f4d494a52535254564e4b4354505145514f4d374d4e4e554b51564e454c473156555054543f455550545452565548565250544b5454554b565452514d4e52535250555046564c56554a544c505451515253544c5454505154484f51535556554a555453544653525153544e5256524e54535545504e525355564b55564c4d495454474f54564f3f544e5154514b4140564849474e4b523f565455534f564f56554d5256455556544e55485351544656545553544f5453554e54535454555655565550523c425456515553515455565253555448535151555055474351544e5453434e50525654544f5655544b4d5454553e545455504b51554d4f5454564f56525456524e54564b545554545655544854565454554e45564554
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 597391).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_2 :
    ∀ x : ℕ, 669931 ≤ x → x < 742369 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 669931 742369 172 1024
    (let data : ℕ := 0x54524d513d544a3c4c514254514b454e5654524e514853544e545455514e4d4e494a4e5143505442525156555454564c4e535455545456465651544252565443505556554d494d554d55545456524e4a55564f4b5156554e50555055564b515454494a54554b51504953524d55534c565454525454564f504b4b5250545449544b515456555453435654554a4f4d4c4b4d5556545550524b564f54545652505256554a374d55504e524b5355564f50555655484b535154435355564e51485455545154545048554556514b54464a52504555514e564f54515450524a4b4f5355485354514e554844525055505554504e52564f54564956524b5456525150515154555051524d4b514b544e5556544e4f5154545654404b535545565554444c565554544e535250544537545354545554504b515452515054545254535254514b5649514e53525354514f545655515054515554514a4e5253554e544e515655514e565547544f5151544a54524e425655514a3c544f4454555447515454514950554d555051544c5451545055504e4c545355484e50554d5550515556495655514a4f5655544751544c5456555654494e5049474b555352564e5455505251544a5154
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 669931).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_3 :
    ∀ x : ℕ, 742369 ≤ x → x < 815351 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 742369 815351 172 1024
    (let data : ℕ := 0x4d5455504e5154555652535254545655563f4c54515355564f564f5355505454514f5450555652535452564e514c545352564b5554565550554e564555565553554e54545655545456554d4e524e565155534f535451544f5456524452534b5449544e505154555655545046505154515151524d5455564b51543055515655535241515454544c5655514b5055454e564c4e535451545551545054544350555439534c54564f5456525456544e554b5655474c53555453525055534b55545456555355565455514b564b55515454515655535154544c5456514b55534944545550524b53524b4e42504b554b51504953544e4c5651544953524d5454514f50554e53515556494a555655515055535547514f504c545153525646414b544f4d4e515454524455504b51524b45544d5553514c544b5055535541514f514d55504e524a55534e5455474e555654555655514d4e525154515156554d554d4e52545456514e554b51504656555355515654524853555355504555504e544656524d4b5452535451545553544e52564f504e4e554b53515455564e5553545455544d54524d5551564953485145525355535553524b4b504e5455535455514b4d5152355556
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 742369).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_4 :
    ∀ x : ℕ, 815351 ≤ x → x < 887989 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 815351 887989 172 1024
    (let data : ℕ := 0x555454505553544c3b51464b53514f5150515455565250514c5649564f544b4b51565556545545565556544f5456524e54515054515253544b55515651545553555349515454505550555654525456554e53554b4b5456544e5556515448544e51544e4b5554544853544e4e51554b4e5354545556545254505454554d495150545547524a545452545156545556374e564e554d555454475556554e505152545451504650544c5654545439544c4a54555654554b534e54554d3c4f5156544e52415452534f53553f504c504f565454525355534f4a54525355503a5453554d4654564c50554e4556544b5556435355564c4e51544a4e49544d4e49545051544c534f565556545551564b3f4056545556464751465354525654555054554b47425548564f50554155535256554d46505554545627544e544950554e534c4e50555646564b54554d545455565155505253525652505550555054515454554254564656524b5646544b56514b4e55534e4c56485250555349535253515550555654545551544d525655514a4c515454544d54484852534e525655544d54544e5244544e555651555456424b4b52334a52534e525654494d4e54545554515654525454
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 815351).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_5 :
    ∀ x : ℕ, 887989 ≤ x → x < 960977 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 887989 960977 172 1024
    (let data : ℕ := 0x5456555450554556554b5352504e4656544b3f52565455535455564f4e53545554545654525352535253514b4654515654545254544854565551535550514b5556544e555154475451484f4e535256524851564b51485551564f4556554b4d4b5248504c4e4a5256555352504e54554e534c545655504e52504b545554565556555655535154555453554e545355535550524d524e4e5354554b3855504f4d5455564b55545651544c544e56514e51523f4b5453554e4d555354554e4a5544555352565551535556465451423f4e4a455253545556545155564c545148534e485454524e564f5456544b4e5454554850545455564b5455504c534c54565554534053524b4e485451544a4e52534e4b514c4d55565154514f5154545655565454514b55564c4b4d485448495448534c5451515352564b525652535254564e51544f56545155544b565455514a52565451545553553e455452514d46535455544d524d4e5556525354555655544d514e514e55483f53544b4e525051554e54565253455253554d4f5655534e554e4854544247555354555346545351555655515450545154555655565554535556554a55564c4b54565454484f565547555354555156
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 887989).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_6 :
    ∀ x : ℕ, 960977 ≤ x → x < 1033843 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 960977 1033843 172 1024
    (let data : ℕ := 0x4e5554504c4e56544852514a51404853514f41555354545556555456555355503d5456555453544f544e4b4e5453554e51564e5451514e52534c4d54545554424d5251565455474554525655505256544e545556544c4853525651555652534e54524754544354545150514e54554e5454565149565452505454514f56555652425456545256554d514f38524d555655565152535442525355534c565455534c51564e55565455515351544b51555456545553555354484956555450555648524e544a514b3a4d545248514556523e51544b554755565554484e3b4e554850394c545652565452564e484f5655544e5154515453544e4b51525352534f515456485253554d4c545156545455565154515452535451515455485453524e4d545250524d545556545451554d524e5355545654425551564e514f54564f4b56555655565256545550514b5254565454554553544e5254514e565554564f5654554856544f56425248565455515351465355534353554d5253555654464d5454464d545250545148555655515355565455534e544e524e53525054514f544d464e544e545649484e515051554a494d4e485556543c545244524856524a51545154495652
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 960977).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_16_7 :
    ∀ x : ℕ, 1033843 ≤ x → x < 1048576 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 :=
  prime_cover 1033843 1048576 172 1024
    (let data : ℕ := 0x5345554b54545154534f4b51545450515554515154565451544f5154544b534e3d5154545655534c5651544f4853514e5154525654514e52535248514b5456524b4a514e524b54564f54565154555447554e505553544e52515453
     let steps := (List.range 91).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1033843).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_16 :
    ∀ x : ℕ, 524288 ≤ x → x < 1048576 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 172 := by
  intro x hx hxe
  exact (join_cover (join_cover (join_cover cover_16_0 cover_16_1) (join_cover cover_16_2 cover_16_3)) (join_cover (join_cover cover_16_4 cover_16_5) (join_cover cover_16_6 cover_16_7))) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_0 :
    ∀ x : ℕ, 1048575 ≤ x → x < 1130813 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1048575 1130813 194 1448
    (let data : ℕ := 0x605f615f615f5d61565a615a5c605e5a565e5f5b5c5d575d605d5a61605d545c555f60554a605860505d555c5e5a5f5a5b5f5850605b59605a5b5d59525d57595a605a585f606051615f615d604d585c5d4f5d5f61575f5860605f515e536061545f605e59615c6061595a555f605e535a5b505a5a5b605f555f5d615f4b615c60525660495a5c5a58565e6051545f605d615f5d52475e53606157445e5f5d5d525c5a605a5d6058605c4e60605e535d61605a5c58605d5d5c61605d5f5e57545f5b6053615d5a605960605d5b5d5f555d5c4e5d615a5d59605e5c545e5f575d5d61515961595a5b5a4a57585f5e5c5e545f5758605f60605a5d54615d5f5d615f605a605b5760476061575a5d605f5e5a5a5f575e60605d5660615661545960585a566051615f5a5d5d5e575d5f615f5d5d5e5d5661485d5d50615c615d5f4953605b5d5c5757605d5b5f5d605e5c585f5d5d60605761515f585a595a55605f5e5c4f565d575d57585f61535b56605e5d5f5d575b5c5d605461595e5f615f5a57605e604d5e5d6060545f60605a5e5360615c525d535d6159605a615c60575a60605d615d355d5e5d5f5e5f555f5d61605f575a605a555f5e605c615f605a5b505c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1048575).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_1 :
    ∀ x : ℕ, 1130813 ≤ x → x < 1213427 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1130813 1213427 194 1448
    (let data : ℕ := 0x5d60605a5f5d5a5e60595b5f605a5e5f5b60595a605a5d615a5d545a575d5c5e605d6054605f605d615a605f585f5a5b605c5b565e5f5e535d45615d56605d5a61595e5c5e5748605c5e5f5b5f545d585f57515e605f5a615f615f5b605f605d605e5660585f54555f605b605d5f605e594b5b515d5c585f525f5e60605c5b575f52605f615f4b5a615f3f5d615c615d5f5b5f5b5a5d5f60606061605f5e5f5a615d515a605d5f52605f615f6054585a5a5c5d6156615f57615d5c5d60615c61605a5c5b505e5f60615c5b5c5a615d5f5e5a5f5e5f5e565a4b5a575e5f555961595b59604f5d605f545d5e5f605a615c5e5c5d5e5c5e59575d605a5e60575a595e5f57615c5856605e60605d595d615f5d5d606057615d606059605e5f61575c605d605e565d615d5a605c5d605a605e5d5d5f615f606058575f5b535a5b5d565e605a5f61595d5b545c545e515f54615d53615f5a60615d565a5d5d585f5e605754564f605d5a5f5761603c5a5f60585c495a605c615f5b5f5e575f5b5d5f5b5f585f605e5d5f5d5e5f605b5d5f553e4e60605b5a5f5d516058606057575f5e5c4f605a4a58605f54605b5960555960545a5a555f57615c605e605c5b595a5d5854
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1130813).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_2 :
    ∀ x : ℕ, 1213427 ≤ x → x < 1295513 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1213427 1295513 194 1448
    (let data : ℕ := 0x5f60605a585f60555f5b50605e605f5760614d60615c5b60565e4a605559605d614e605f5e5159606060616060545f554b5f615c5a5a5b605f545e5f5b565d5d615d5a455f6057615d605f615a595b505a5e5d566054605b57505b475d60615f5e5f5a6061605c5d5e5f605a545b57505e5960585c5461595d606060616059605e565a605d60525f5d605d605a615d5a5456605a5d5a5a605a615a574d5e5a5c5e605d4d57575b545d604a57586060605c5d4e5a5a5a60585a6048535a55475d5b594e6156605a5d555d5d605f5a5152605f54555a605655566160565e605d5f555f525f605d5a615f61605658605f615d594e5d60605d614d615f60615d5c5556605e5f5b605d5f60605e5f5e5f5e5f5152595e565a60525f6150605e5d60545d5c465d535e60605f5d525948615f5a605e535d605e595556615f5e5d60595d615d5c615f5b415d5e5f60525c5d614d585c5d61605f5e5f604e605a405f6060615f5751585a5c555c605a5e5f5b5f6054605e605661565e5f60614d5d61605c5e5f585d545d575a605c605a60585d5f615d5c5a605e60545f6160395f515560566153615a5f5b5a595b5753605b5d5c615f5a605b5f5d605e605a59585f5d5a615a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1213427).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_3 :
    ∀ x : ℕ, 1295513 ≤ x → x < 1377881 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1295513 1377881 194 1448
    (let data : ℕ := 0x545a5c605d615d5c615a5a5c5e545a60605f60615c5d60605d494d5d5e5d5f60525d605d5c5e5f5a605d514b57575d616056604b615f5b5c545e5f615d565b5a595e5160595d60605d57585f5b5a5160595a5e5a5a5f5b5d5c585a60605f5b5f5d5b5f5e5a605d5d5f4e5e60605f5a5e505a605d6060605d5e5a5f60575a615f515a61596061605a5660576061545f5a424e614d5b60605c555f5a42615f54584e5d575d5f61575f556060594f5f5d5a61505a60605e514b5f5d60615354605e5c5a5d61605f585660615d5c585d5951605e5f615c5a585f5a585f5a5a5e5f555d545d5f46605f5e565a5e5f4c57595e474f60605c5b57595b5d5f60545e5f605e5f5b5f5a60585f615f5b5d545f5a61605c614a5e6060605c5d5e5d5a5352604d5d6060585f60605d5160615f5d5e5f5161535d615c615d605f4b5a5a605e575c5d58605d575d5f5d5e5960605d5b5f5d5a575e5f6054615c5a555d575f60605d5259615f5d615c55575f605d5e605f5a516061605f5e5c5d5d615a5f575d5b596057615a605460575c5a61475d605e5f615f5e5f605a61605f615d605f5d60615c575b5d545f5d5d575e5f585a5a605f6153525c495f5a5d5e5a5f6160545d6054
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1295513).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_4 :
    ∀ x : ℕ, 1377881 ≤ x → x < 1459823 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1377881 1459823 194 1448
    (let data : ℕ := 0x56615a595e5c5a4b61605f54615d5f605b5f5d575d60545758575f5e59615f5e595a605e5f615d475b5a5a565e5d575f5b595d5a585f5e5058565b5d5d5c515a5e5f5b5f61575c5d615d60546056555f5b5c5d5d603d5a545d5a5a5f60615f615f5a605460615d59575d605b605c615f5e605d5c51615c5d5d5a615f584d4c5a505a6144615f4e605d606150615f58575f575d61595e5a53555960615f6159605a5d5760615f615d5c5d5a615d605f5e5a5d5a5c605e605f545b4d52605658575d505a5d546052565e5f5556605841575e5f615f5d615a575f4c5952605f525f605e5a5060615f5a5a61535d5460553b60615d5c615a565a6058605a565e6053615d5f5758605c61565e5d5d575f5e5f5a5b5c5d5a48615a5a5a5f5e5a59615f4e60525f4f605c61605f6160565a5e545a505b4a605e605a5a575a5c61535a615d5a5a605f615a5c5a555c605d5460525d605960584b5d5a5a5c605e60475b5f5e5f585a5f5a575a5b54605c5a605b5954605e5f615f5b595a5e6059605a5e59615a5d605c55545d4e5d5a595b5456605d60605b5960615c545e515f5b5960555960586060515d5f615d5960575e59615f5d60605d5e535e4b5f5d576061565e5a60
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1377881).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_5 :
    ∀ x : ℕ, 1459823 ≤ x → x < 1542137 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1459823 1542137 194 1448
    (let data : ℕ := 0x575661535a5e5c605e515c605e5f5a5d5e59615c5a5b575d5f4b5e60605a605a5f5e5f5e5f5e575f5e5f5e4b605f575d60585c585f5b60605d605f5d5a605a60585c605d605d605e60604460605a5d61475d5e5d535a605a5b595d4b5a6160505d5a57615a5a5660605d61575c5d6060603a605d5a5c605e60595b5c5d5d5460615c5a604f565e5c5a515e595e5d595e605a5f58575961595b5f5a54605e506052515f6060585c5e5d5f585f615c5e60605c5857565a5a5b5d5f6042585f614e5c605d55595a5d5d615f615f605e6059615d6060605f5e5f5e5f605e56605d5a5b5d5a5c60615c545b5d5c4258545a5f5d4b585f615f5d575d5e5f61605c4e615d5f5e5a5f5e5a545660605d5560545c4e605e596159605a5b5f57605e5f5d5e595a615d5651615a5c5a5b5d595a515e5f60614d574b60545a5e515d60605f5b5c615d5c5b535b596060615f57605d5e5f60604f50605a5a5b5f61605952605f5e59615d59525d5f574e585f5d5e60565d57545a605d615f60615a5f585f575a614e605a5f615c585d5a59585f5d5a60514e60605e5f5d5560606050615d53614e5654615756605a545e5f60605b59585c605d61595d5d615d5d5c5d615a5c615d5a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1459823).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_6 :
    ∀ x : ℕ, 1542137 ≤ x → x < 1624471 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1542137 1624471 194 1448
    (let data : ℕ := 0x6054615c5a5d61605f5b5f5d6060605d5e5d575f61605d59605e5c515d5a5e5d5c615f605e595a605d615d5c605d545b5f615c5d615a5c6052505556605a58575d605061545d53576061595d5a5d61475b53575d5a5a605e5f60615c5d585660615a56615c615d5c515d605e5c615c5e5f60605d5b605c555f5b4b5f615f5761605f615f5854604d605e5c5e5f5a55605d6059615f544f56605a5d555f60605d60606058545d4a5a5d5d585f5b5360575d5458575d5756605a3d575f60605d5d5e5a5f5b595e5a5c615a5f5b5f5e6060605c615d5f605a605d575d5a5d5d6055595e5f465c605a5e5d5f57544f60575c6154565d575e5f57575b5c615f5760615f4c505a5e605f5b5961576060594f605a5c5a585f6159514e6157605a605f5b5f585f604660534b5b60545f555f5e59615d5f5a60605d60605a5b5c61565d5e5d4e595a5b5f5b5960605a61535e5a5f5d5a5b595b60505a5d5a57605e5d50525d5f60575a545b5d5a5f605a5a585f605b5f545a615a53605a555d5f605e605c615d5d5c5e605c5b5c5a615d4d60604e5a605b5d5f605e5f5d5a615c555f5d615661535d5e5d5361595a555f5d60605d5a615f585c605d555c5e565e605d5f5e5f49
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1542137).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_7 :
    ∀ x : ℕ, 1624471 ≤ x → x < 1706629 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1624471 1706629 194 1448
    (let data : ℕ := 0x605d5e60605d4d5b595d60615f615a60565b575f5b574a5a4e5a495960525f605b605a5f5760555f5e5d575d5d5f5b5d5060615c6159604f6059615f5d605e5f51585a5c5e54605f605a5a5d57545e5f615f5a585c5d585c5a5b605f5e5f52575d4d6153585f5e5f5a605a5d5e605c615c5a6061605a59615f5b5a4e6059545760575a605e575d5d5f5d605d61605d5c575d615c4e555a5d5f615d5c6153615a475554605f61604a605b59615960525a5c5d5a61545f605b595d585d56545a455a575e595b5f60585a5d5f5d5e60605d5a5f615d605f5e575f5e5c5a585f5b5f585f425e5f5a6055544e5f5e605960615f6160575c5d61605f6160595d5e605f54605a615f5b595a605758505e5a5c5e604e5a575f60525f60605d5b5f5a615c5b4a606058605f60605a615d5d5c5d615c6160575c605a54585f5d615a50605a345a5a595d4c595d615d5c61595e575d50605b56575a606060615f615d605957605d5a4f5d4d585f5d5b5d535a615a5d5c5b60605f4e5b5d5d505a585447605b4d57555f5d615a5d5c605e5d5f605e5f57605d5e5f6160575d5d6056525f615f5d5a5d61605c5d605a5e54535e5d575a5d60505e5c4e55536160605d5f575b595d60
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1624471).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_8 :
    ∀ x : ℕ, 1706629 ≤ x → x < 1788827 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1706629 1788827 194 1448
    (let data : ℕ := 0x5f6156545a5b5a5c5e4a57545e565a5b4e57535e5f605e5f5a5a6054615f5e5f5e5c5d605e57545f57544b5e5c48605a5a605a5e50605e5f615f4b5d5e5157575a56615d60605c615f5e5a604a5a5b5d5f5d615f61595b605f615d595b5d605d5f60605b4d5d525d5f615d5d59605b595e5c5a5b5c605b5954575455605d565b5f515761545c61605f6054555f5a4f605f6060545d5a5d61605c5e5f5d5d5a61605f5e575f5d5b59615f60545b594b604e615c60605d60525d5f54615f5d5b60605f57605a5a61575d5f4e605a5e545f575d615f5e605454605f5e5f615f5d60605a5e595a61605d5f575d5b5a605c5d4b615d5c5d585a5a575f5a5761605f52605c5a5d605e5f615061605f5b53605e42605f605d605d615d605159555a5c61605f605a5e59605455605f605e605d5d5f5e5f5e5f57485a5b5f5a5b5f5d5b59575e5f5e5f585f615a445e595a615c6159605b5c60615a545d5c605d605457555f6156605a5d61565d5e5d595d5b605d5a605c5d515d5a615f585f60605d61605c5d61534e604f505e5f575d5a5a585d60605f5d614a606160605f4e4c545c605e5f5e605d5f5760455e5a514b5f5b4d4b5d4659605e5a60575a56615d5a605f5460
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1706629).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_9 :
    ∀ x : ℕ, 1788827 ≤ x → x < 1870787 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1788827 1870787 194 1448
    (let data : ℕ := 0x5f615f605b5f51545a60615c5b5d5c6156573f615c615d5c555f5d5b5f60605d5b5d5f575d525f5e5f524d60545d615f605451605e5a595a4c595b5f5b415b5c615d56605a5d615a5d5d5f615f574e575d60615960575b59555c5b5f5e595e57515f6156605b5f5a585f5b5f5e5c575a5d5d5e5f5a60615f61515c5755605958545a5f5e5c61605a566040605c615f4258595d5e604a60545d60605e545a60595b605d605f615c515a61505d4b60545e605051545e5a5f615f5157515a605149605d5a5f585960615f5758535d5a60605d554b4754615f5d5e5d575f5d545e59555a5f5b6053555a53615f605e5f5d5856605d615960615c5e5a5f5a615a5c605e5a53615f5b575d5960615c5a5a60615d565b5f585f60585c5e5a5960605b5d5f5155565e535d5e595e5f575a5b59605d5b5d5f605a615f614d5b5f5e5a5d5c5a5856615c6160595b5354615f585c58485f585a5a5d545f5d60615c5d575b5f6054555f575d5a615c605e5d5d60605f5e5a5f55605d6060595b5d51535a5b595b5960615c5a525d57565d605d60615f5d605856605d5256525a60595d5e605a575f5d615d575f51604e5b5f5a5e5c585f5a61605d575c605e5a605c58605d605958
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1788827).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_10 :
    ∀ x : ℕ, 1870787 ≤ x → x < 1952963 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1870787 1952963 194 1448
    (let data : ℕ := 0x5c5e595d57575d5b5f3d5d5a5c5d585a5760545f5b4a60605860605d5f5b545f615f54615f585f5e60605f60575a61605c575a605d5a605a5b5c5d615c6058545a5f615f555d5c5b5c615a5f5e60505b545f5b575d5a5760604e5a5f6054615a5a5f5a5d615f5b5d5f605d525d5f606058605c525f605b5f4f5c615c605a5d5e605f57615c4f60595e5c5d5d5d5a6054615f61605a5f5755535457554a5a5e5c51615c5d5560505e4d5b575f4e5e60595a605e4e5c5d60614e545c605460585f615d5c61575f5d5b59615f5e5f5e47615f615c605d615c616057565e5d5f5761515c5a5b5f615f5d5b5f5b5d605f5e5f5a605a5e5f5e56615f485a5d61605c5a614b5f606058605c5760615f5e5a5f5a5d61505e605d51605a5f5b5354604f5f6159615c585a5c58534f535d5e605f61545f5d585c61595e5f575a4660575f573c5e595a5a5760614e575f5a5a57545b59545d615c585f605e60234f605f605e5f5e5a5d5a5f5e5a595b5f5d52605d56605e5a5f5d5560575f5d5a605d5d5e5f605d605d575d5b595d615c605d5a5b604e5f605d615a5d5f555c5e5f5e5654605b5f555f5a5d60615c5b5a605d5c5d5a615f585d5f615c5a515e5f55535b605d6057
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1870787).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_11 :
    ∀ x : ℕ, 1952963 ≤ x → x < 2035193 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 1952963 2035193 194 1448
    (let data : ℕ := 0x605f605d61594f5c58535e5f5a5d615d5d5061565e5d5d6035615961595a60615c5d61605d5f5e5a605961605d5a5c615d535e57605d56584d54604e4c5f5a61595d605e5f604b615d5a5961565e5d5c5d605e606060595560595e605d605a5f615a57605c5a5d605158545f575e60605d50615f5a5451545e605f5d555f5d585a5f575d5a5a615d575c615d535d4f605c5e5d605f5e5c5d58575c5a5b5f585c5e5f515d605e5f5b5d5c5b5d5c555760605d5c6057575e595b605f585760595d604f535e545f615c61605a5f615f60605d615f5d5d5d61545a595e5654575e5f61545459615a5f5d555f5556615c585c4656615357615c606153524b5c54605e605f5e6050585c5d5a6055566061505b5c5e56586059515d605b5d5760595d605559525f5d555f6052575f5b5f5e535760545a615d5f61565a5e5d605f4f5a56615a5a5c5a5b59525d5d5d6053615961595d61605f5a615f605b605f5d605b5c615d575d5f60605d57605d6060615f5a615d535d605d615f555a4e605f6154603f5f5e5d5c60555c4e5a615f5d5e535e5d605f5e5f5a615d605c5d5e5f5d5256605b505d5b5d6059576055595d5a5a615f4e5b5f5e4b6056605d51605d605a5a6061
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 1952963).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_17_12 :
    ∀ x : ℕ, 2035193 ≤ x → x < 2097152 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 :=
  prime_cover 2035193 2097152 194 1448
    (let data : ℕ := 0x57565a605e59585f54585a6056605d5e605f615c5d585f5b5d565a615f5e59615f615a5c5a605d605e545a565a5a60605d5460545a575d4c575a5c60605e605a5f60615f484f565a555f585f55605c615d5d4a485e5f5e60605d5f5a61604d60615c585960615c60615c5d606159546058605f5b505d605e5c5d606060616056605d52575f5a615d5c4e615f5e5f54605b5f5e5f5b5a5f5a5e6053615f5d5b4d5d5e5657615f6159605860605f5b5c555d596057605e60605f605e5f60545d575d604f605a5c57575e5f5e565a61595b5f5d5b5f55605c615d4b5d54604e545759615f585c586059605d60615c5760615d485f606060615c5d605a615c525d60545d5c5a605b5d565e5d5453585d5f55595b5c615f4e574b5b605f605e5d5c5b4e565e60535a5b565d5d5e5f5d615f5e5c615d5958605f5e5a575f605760605d5d5e4e5c555f5b5c555f605e5f5a61605f5e5d
     let steps := (List.range 339).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2035193).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_17 :
    ∀ x : ℕ, 1048576 ≤ x → x < 2097152 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 194 := by
  intro x hx hxe
  exact (join_cover (join_cover (join_cover cover_17_0 (join_cover cover_17_1 cover_17_2)) (join_cover cover_17_3 (join_cover cover_17_4 cover_17_5))) (join_cover (join_cover cover_17_6 (join_cover cover_17_7 cover_17_8)) (join_cover (join_cover cover_17_9 cover_17_10) (join_cover cover_17_11 cover_17_12)))) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_0 :
    ∀ x : ℕ, 2097151 ≤ x → x < 2189287 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2097151 2189287 216 2048
    (let data : ℕ := 0x6766636c656a6c6668666765676b5a676b6a5f646c696b6c6469636b6762695e62696c6c646563575d696468696c6c60676b6969646c6669696c626966666a666c666c5d6b67606c5c69696c6969646b6c6c64686c6c695e6c50646b6960616569606c645d666b5e6b69696c576c5e6b4668636c646b6c5e696c60656c646b69646c6b5869696b6a6b6769686c6a655e6b57606a6c6b6c616c5c6c6c6c6a6968606c66696c6c63556969696c6b6c586c6b66616c6c696b676b6967696c6b666960646968645d6b646c6c655e665c6664626a666b6a566c69666a6b5a64696c63695d696b6465646c6b67636b6a6c636962675c615d6b66645a6c60665d68696c6c69666c606c6c676b67656c6169636b586369666c666c6263646c66605c6a696669695c6c6c6a626a68676c66596c645a6969696b6769696b6a6851616269696c69616b58686a63636b676869606a696369606c6b696c5169666969646c69665f696969635d6c64686a695c666a68696969696765696a65646b6769636864655a5b6c655a6363696669696a54636666626c6a6c576c66655869636b696a666b6964626753696468666a6867666c6c63685e666c6c6269696468666769696b696963
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2097151).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_1 :
    ∀ x : ℕ, 2189287 ≤ x → x < 2281529 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2189287 2281529 216 2048
    (let data : ℕ := 0x656469685e656a686a6c69636c6362666c606a6c656a6c60686a696b6c6a6c656a6c6c685b686c6a6b636c676969696b666c666a5d666968636a6c66696968616b6a636c4d696c636a696b67686a666b67696b6c5b69656a6869696a636c6c6c6b5a66645f666469686961686a6669696b646c656a656c6a69536c63586c666b6c6c64696b646c686c69666a6869676c6c6b616c686a696b58576956555f6a655e696c6b67695c676b676566676b636a6c696969656a596a636c666c6b5460645a65636462666a68585f6c645f636969696a6b67696969686a6968695b69666b6a686c665b6b645f6a6b696c696a6c626c6666586863606969676c6669666c6c666b6751696b6c69636c6369696369606769666c60605d6969536c6669616c6c66636c695a6b6c6c61656a65666069636a686a546c696b64606569696c6c676b6c6969646969656c6a6069626465606a5f636766686a6869635869686c6a69666666685e69696566696765696c6a686a686c666c66616c6962616c696c665f5d5a6366696a69686c6c64686c6a65696c606a5d69666c576c656a6555666b60646c69695c6c5e666866635a64686961666663566769506c6c616269606468695b6866
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2189287).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_2 :
    ∀ x : ℕ, 2281529 ≤ x → x < 2374007 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2281529 2374007 216 2048
    (let data : ℕ := 0x5c6a686c6c6a6c6c68606c646569696a686c6c696c63666a6263646c666c636869616966626c6964636966546b6766626a65616566636969696a6c6b696c6a65646c6869616860676965666169696c69696368696a4e696b606c60676969626c6a6c6b696766686a6c5a696b6c585d606c6b696c6768695b6c5f636c636c6a686964696b6769696b5a696c6660646c696560646b666967696966686669696765646869696a626169685b6c606968695b686c525d666b6c666a686a686c60696669635b63696564696c606c696c696b60696a68696667656c66696c6664566c5e62636c6969616c666863526861666c6b5d6661696c5c6a6969666c6b666c6c6664656669676b67606c6b69695b666c63656769656a6c5768676c66696c6b61696c665a6c69666c6c69636c60686c69636c696a63666c696b676b6969696960636c5b636c696c5c64666b69676b6c6c6c696a686a605d6968676c5a6864696b676c686c676b6766666c696b6c66556c50666c606969695e6b6a69626a59696a6c696c6269696969616b6c6c665866666b696a686a66666c536c6a6c6966696860676b675f696469696b69585f6c6c6a6566675c666a6b6c6c605a6c66676966595b69
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2281529).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_3 :
    ∀ x : ℕ, 2374007 ≤ x → x < 2466053 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2374007 2466053 216 2048
    (let data : ℕ := 0x65615c69696c6c646b6c6a626a686969616c69665d6b67695c6369695e66686a6c665f696969636a60686a6c665d6b6c6a6c696b60676960626a685866696b69696a6c6b646b6469695d666c6365616b6964636969656a6b69666a6c686952626169626c6c6469696869646b67666368646c666b6a68676c6b64696c6c69636c6c666b69666a6b696c61656663606c636967686c67685e60695f6a696669696c685e696b6c6369616c6c5f675c646b666967695c6a50646b696763696969686964685b696960695367665d6666606869695a696c6c6c606a6c6b6c6a6c696962636c6c676b636a546863696c64665c675d68676c5456636a6b6a6b6c6963676c6b5d6a626a5f6a685b62695b66696b69605e66656c69636c69696c615c69666c666c665a6a6b6969666c64666c65636a4a676c696b636069546360696a636963636b5e686c646c6b696c636c64696b5d67686961696c665d606b6c576c5e5c6a6b5b656460696b645a6b6969695b696669606068666c6a69686a6c6b646c6b696a66695f696c6c69696a6c6c686766655d695257576c66696c66696c5d666b6a665d6c655562666c665e606c69655b5d666c5d6b646b6769694e686766696c6b6c67
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2374007).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_4 :
    ∀ x : ℕ, 2466053 ≤ x → x < 2557843 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2466053 2557843 216 2048
    (let data : ℕ := 0x6a6b6664606b6669666969675f6469696b546a68606a626a69636b635d696a63696c5c676c68696c6c6a69605d69606963686c616c696b6a686c64666269696c61666b676c6266635a696c6c405f6c646b645d696b696364565a696c696c6c69696169685b666b6c646b67626c63696c6c66646c63606b58666266646867626c6a6258625e6b63696a696c66606b676c6369694b5c696964685e6c686366666c6c615a68696c6a63606b696c66616c63636b5265546769665661666969666c6b636a6c6b6c616359666c64665d4e5a696968696a62645c6c5a5b6c5c6a6867696c576660685e6b666069606a6c656769656658686c6c69666c666c6a68696a6c6c66696c696b676c6869616c6c664b69696c6b69676c63566966666667666c6b6a666b5a6c666a6b666a6969686a6c686a666b696a6966696b6c6c6960695a6969676569696a626c696c6a69696c606369575f5a636a686a6c6c666c6c635a665f6a6869696a6c6564685e6960486b6c616b63645c6958656a596969696c6964696b55686a5d605169685b696c696b67696b676b696460686c666a5c66646c6b5e6b66676c666b696c6c6a684c696c6b5b6b6c4f5a656c616b6a656a6c60685e6969
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2466053).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_5 :
    ∀ x : ℕ, 2557843 ≤ x → x < 2649733 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2557843 2649733 216 2048
    (let data : ℕ := 0x66676b605d616b606a69696267696c63664e56636c6c69636c636a696b67686a6b6c616b5d696c645d666b6163565b666b6a6669695a5a656963666a685a6c666a6363636c66665d62636a5a6c6b636967696c6c636c696c636c6c6b6c60696967696c626a5d665f6a6b6a69656a5a6b64696c666b6c6966675d696c68676b6c6c6669666c67606c696c636c6c5c4c696b6c646b64635d6b605d606c646c666c685d676c666b6969576958696c666b6c6c586663696941695e68646960696965675c69584e6b67686c6a605f676b646c655b5f6769666366685e656a68696a6867575f6c694b645f6669606966646c5f6c646b69675c5e69626a666b67686a6c6b66666969636a6864686a6866646c606b67666b676c686c696969695e6c696c6c6b646b606a6c6c6c686a69686c6c6a6851696c616c5f67685a646c6b69646863666c666366676563636a6365696a6c6c696968695e636c6669656654605a69695d636a546b6a696869645d6c6b696064695a5a5c6c666c6a696c5f646c68636a606869696a68696c6a6b666c6c69696a65636c606a6066626c6a6c6c6c66635a6c6c6660686a6b695e6c6b60636c6064606861696b6c615d6c6968616969596666
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2557843).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_6 :
    ∀ x : ℕ, 2649733 ≤ x → x < 2741903 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2649733 2741903 216 2048
    (let data : ℕ := 0x696665666c645c6c63696a696b676869695e6666696c6969696666606b676c6b676b666a686c646b69675d606c62636a69626957615f57676b6a6b6969646c666c6c655e686a5f69666c69666769656c5b6b5a5a6c6a6c6b6361635a606c6668676c6854666c69636a6b5e634a6c6c5e656a6c696965696a6068696c696c666a6668696a686c6c636a6b6a656c666c6c666a666b6c676b666768696c6a6b636c6c5d69616369696c6b64696c696b695b6c5a69686a6054566a69695a6c666c696965696a6b6c6363696960696a686a686c6769626a59636c6955686366636a6867696b675a6c686c60665d606c6669676c6b69646b6c69665d6c64696c6b6c6a69626c6c6a5d656a6c576c6b6c69556c5f696355696057606b6c6a6c6c6c636966696c6b644b5f676b63646b6c4263606a68675d69635a696c666c6b6463545f6c636c6c696367695c6a6b5b6569636a6c6c69666c685d6c67686c526b6c6a68645a6b635b69686a6969685e5c6a6264636c66696c66666869646b69645d636b606667696c656c696c6768696a6b636c646b676c6b676665646b645766686a6c6c6b6967666b64696c656969606c5b6855696669626a656c616965546a6c66696263
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2649733).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_7 :
    ∀ x : ℕ, 2741903 ≤ x → x < 2833937 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2741903 2833937 216 2048
    (let data : ℕ := 0x686a686c6c6969646c60686a686963646c6969696968676068646c6b6a6b616c545f5b6c636c6c5f6366636a6866526c6869676669656c616b646c696b6957586b6a54626c6169606867686c6a68586369606c66626666616c5f666a6c5a636c6266695769556c6b64696b636a5d6c666c6b6a6b676663696c66686669666c5e5d6261626c636c58666c666c6b6c69646669686c6c5d69696a686166626c696966616c665c6c696a696b6c6a696c6669696c666c665f5b6858696b676c696c4d646b6a686c646c656c6a566c676c65696c646c695d68695d666664695f4b646c6b6c646b6c675d696b6c61686c6c696769686669696a6b676b696669696c6c666a60606b666a6c5a5969616c6b6c5b666c696b66606667695c5760695b68666c61696b69615f69696c64695a65616666606261686c6961636663606b6a686c6c69696a6566606a635c675466546b6c69635a676b67636c69656469686c6c636a69666b5a6c6c645c616b67656964695f666c6a6c6b6a68606c5b6c66685b696968695e5d636c666c69696c6b645f6a696b576c616b6c6c636c69666960646c636c6c696b5d6a6c6566666966606c616c6b5863696662676c5f6966525a666c69666c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2741903).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_8 :
    ∀ x : ℕ, 2833937 ≤ x → x < 2926067 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2833937 2926067 216 2048
    (let data : ℕ := 0x6c696b6c4f656966646863636a6867696b646c69666b6460666068666c69696160666b6969676b5b695f6c6a6860606c69616b696a695f615069696c66676b6c69696964686a6b6c6a6c60686966646c66696c5d6c666b666a666c66606663656c6a6c6b586b6a6b66696a695a6b6c6468696a69636968696469666b646b6a666b69606c69696a366365666c606c6c6667666b6a63686a6c696c686a666c596958656a696c6b5e6365665e696969596168606c6a65616c6869675d6c60685b6c6264696b616c656a6c626c696663676b676969695c69676c6b6967696c6360696b675c6966646b64686669646c666b696c6966675a5a6c6969666b5d6c5b6c6b6c5a6c646c636b6a6b576a6263616c6c696b64696c69666c6b616c6b646c666c6c6360685e656c6664606966666c696c5c6160685e666969686766696c666c6c4e656c665b666b69676966606c6968676b64695f58686c646c6c68605e576c656a6c696c63696866676b6c69696a6968636c546c67686a6c65696c606a626a666c5f6468555d6c696b695269476948665265646b64666c6c686a666561696b6c6463696869695e6c6360696c696669626465676969696663666b605b695a68666c61
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2833937).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_9 :
    ∀ x : ℕ, 2926067 ≤ x → x < 3018241 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 2926067 3018241 216 2048
    (let data : ℕ := 0x615a626a696c696269545e6b66675f69635a635e6b646c6c6c60696c6c6c69696b6c616c636b696a68646869635d6c666c606c676b666c696a66626366636a686a62646c69696b6a666b696c6c695e606b696c66676869696a6b6367666c5f69666c666769696566616b6a686969646c6c6c6668676b6a625e696b6a6b575b686c69696669645a5a62665e59666a5d6668695e596c69696c6468696a696b5e63696062665b6864656c6663636a6c6b5d6a655b626a6c6b676c6c666c666c686655696c6569666c5b6c6b586c5769626666676b695a6c665d646c666b636a6c5f5d666c5568676c68695e59676867696c69666b69636069645d6b6a6c656a686a6c696366686966676b64696b6c6165605b6669696c6c636b696963696652625d5a646b67696966694e666c5669676c686967656a6c656a596a68696a5a68695b696c6b6a686468696360696465696c6162676867696b6a5f5e6968606c64666c626969676b675769666b6c6763696c6b69696a5366666a6069606b6967486c666665666a656a69696c56696c64696c69686c67666b69646c6b6c646c696c5f636465646969686a6b6c5e666c6b5e6968676b696c63636969696169636c6b696a666c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 2926067).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_10 :
    ∀ x : ℕ, 3018241 ≤ x → x < 3110369 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3018241 3110369 216 2048
    (let data : ℕ := 0x6c6c5d635d68606c6168696a6c6555686a6c6c6b616c6660696c68696c696c526c595b686c6c6a6869646b636964695f58626c66586b63696a6c5f5e656a636b66675969676b675a6c6c6b64686a6b676b67626469635c5b696c656a696c686a696b6966676c6869665e6365666c696a696c695d6666636864696b5a6a6b67666c6c66596a686a666b67626c6a685e62696c696a5f64606369606b6a6b6c5e6c6b6a636c6b6a666c636c5766605d5c696c696a6c66656c5e65636c5d6963606a6c6c686c666a6968676c5a696b6a69636c5d696954696b6063676c6c69576669656a69606c666c666c6b54646c6b676c5f666964666c69666863696660616c62695b6c696c5a5d666c696b6c6a656966614b656c6a6566665d6a69636c666263636a6c694e686c6c69676867686a635d6563676c69686a686a636564635a6b6c5b6b635d696c63676b6a666c68606c69666c616968696c67696869696a625e625d666c636c696c69516a6b666c646b696967696b6760665c6c666966676b6a69626a6c69666c6b6a5a4d6a606869696964686a605d696c6669656667656462666c676b676966666c6b676b6c6c69646b6669634c6c6c6b666a6c60685b696c4d6a62
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3018241).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_11 :
    ∀ x : ℕ, 3110369 ≤ x → x < 3202541 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3110369 3202541 216 2048
    (let data : ℕ := 0x666b6a6b695e626a655b696c5f5b5d6c686c6c665b6b5d6a685e696668666c696a6c696b5e63696c666c576b69696967696b586b676c6b665e6369516866696c696c6657636a6c576c6c6b606a63696b67686a635d6b6c5d546c646869676b6c666a6b646b63696a68696469686054696c616c5c6a63696966626c5a64576c686c646b6a66666c6b676b695b696b6966696a6c686c666a6564606966696b6c66696a6c5c6c6a626c64696b61636366695d6c69666b6c646c6c5c6961666c696b6a666b6a6c665f5e59696a695f69676b6a68635b656c636c6c6a6c655b6c6263696967696969695d63626c6c6a6c6c6c66665a666c626c6a6963686c676b646b6a68666c665e5c6c6a69696c5a65696667636b6c666c696c6c6a69686a6368695d636a695f64635f6462676869635e6c666962696c6a6863696960646968556c6969666c6264636c546c695d6c686a65696c666c665a60666a596c666a65696c5d646b6964655a616b616861596c66605d6a5f5163696a6c69606c6b696769695a6b6a6b666a696b6c5d6a696c6c6b6c6c61456c69626c6a6c696c68646c656a6c6c6b675f6c636c6c6a6c695a666c666c606060666b69516946506c646b6c696a69
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3110369).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_12 :
    ∀ x : ℕ, 3202541 ≤ x → x < 3294791 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3202541 3294791 216 2048
    (let data : ℕ := 0x635d6c59616c666c6b6c6c616b676b6c646962636c605e6c6c63666c696b6c69666a666b69636a68645f5b694e6c666b676b636366606666696c666c696c6964686c6a69686a666969685b666668696a696c60686a666b6a6b6c6a5d696c54546b6963676b6a6962666c696664686a6b6c6c616b6c636a6b6966695b5d69666b646668636c696c64666b6c696c63616c655b6c6b6960665163675f6c696064685e51686c69635d6c636c67696c5c636a6863696a6c696b6a696c666c5f63696c69634c6c63696564696968696a6366685e69666567634d69676b695d676b676c656c666c676c696b64685d675c6c6967666c68695263546965636c6c6a5f646c666c666c6b5a6a69686c696c6c6a69626a6b5e6968606c6a6960696c696c6c5f6a5a62645f646c69666c62646969696b63676b5d6469666c6b6a6b6c6c66696c6a6c6b696a546969696843625b6c6b6969586b605e6569666c666964656a686a6c57686a476666676b69676b6c6c635e65676c686a666b6a686a6c666254606a6c6c685a6c666c6a666869695a6469696c6b636669616c66666c506a666b6a63656966676b5e6c656a6c696c6669665d6b556860676b6a626a6969696c6b5b696b6a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3202541).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_13 :
    ∀ x : ℕ, 3294791 ≤ x → x < 3386683 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3294791 3386683 216 2048
    (let data : ℕ := 0x6969646c696b6469656a695d66636869696a65696969676b6c6a5a68675f6c60696a666b64606869696c606a68616b6966696963696a5f696a62696666676b6a6b696c5e60605f606c4f6b69676b6a626969606c6762616669606968696c61696c5f695e6c6b6c6c6757696b64626c69646b676b576961655e695f6c646665696462666c666c696a6854676c65675a66696c6c69626a6066626c6a606c686c6766625e696b695d67696c686c6669556b64695f6a66696b6a66626c66546967666356636a6c57696855656c676266696c665d6a6c62545d66695d64696669656c6663696c69666c696c67696959676966626961696c685b696968696c676b60646869666a4d6964655b6c6b67696b5d666c6c646669696b67626c666c5a695b69696953696a655d615a656964686c6c616c666b605d6a5d69696c68696969696748686169696b5d6c64686466695d69576c6b6a6858696b6a6669696b696c6c6c635a696c6469686c6a57666c686769666c6b6a6b61686a6c6969666c696c636c6b646c6c685d64666c6564606c666c606969686966606369676566666663605b695f646b69525d60655a5a6a6c696b6c616b6967626a606c635d666969696c486c6c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3294791).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_14 :
    ∀ x : ℕ, 3386683 ≤ x → x < 3478367 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3386683 3478367 216 2048
    (let data : ℕ := 0x695c6c6c666c69606c6469666c62695e5a6c6b6964696269576c55695a6c6969666b636961686a626a6c5d6b6069695e6b696c616c65695e57695f6a6669696c695d5c64666b5a696a69685e665c5a695b5c67666c6b5e686a5a6c56696a695d656a65675f6369666c6a6b6c696966615d62646b6769636261696b605d64666b6969645f6c6c6a686a69686a626c676b5e6c69666c5c6c64696b64695469606c626c5a6664686a69686a69635f646c62696c636c6768526c6b5b6b646c6b6c546969676b5b62696a696c6b5b6264656c6a68695b6b6c696466635f67696665665d615a666c6c6b67686a5a6c6b6c5a63586c68676c6b5e5d6662666c675f676b5d63645d695a686366645d686c69636753526b6c5a6c6c5a696a5f676b646c6b6c64696966696c696c63695d69656369696a57696c666b5b6b646c6669666669656c57636c666a686c666a6260696a63635f6a5d666c66606c68696c6468676b676b69556c6668606c66636a60686c6763606c65696366666a66625b6c6966626c66666c646569466b636c5b65676c6c69696366696c656a5d6c6b675d606c5f6c526b69676569696a656c66586b636a686a6c5667666c6669656c696a6c696c686c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3386683).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_15 :
    ∀ x : ℕ, 3478367 ≤ x → x < 3570551 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3478367 3570551 216 2048
    (let data : ℕ := 0x65696a686366696c6a6c6662666c66676b69696c606a65696c636966696357646c695f5b6c6b6c6a606269666762646c666860695e696c6c686c666c67686c5b6b646b6769686c6a5a69666b666a6950665a6c636a6b69696a636b6a6c63696c6c63696c6c6b61696b515e69596a686a68695b686a63606c656666696c696c6655696b69676c656c6c694f5d69656a68636769696260676b605e63605f69696c6a6b5469695b59556960696c6b69666c5e686a68636c666c6c6a686a6c69696563615f6c666a68676b606c6969646b69616c6c6b69696c61636c6264685d6c675169686a6c6c6969666b6a6867666c6b6c66696a6269636a68676b67696959696c696a686c5e62646969656058696b696a626a6c6c686c67636c6c5f6c606c526c6c62636a6b6669676b6462666a5766696b5e5c695e6c5d6c656c6762695e6665696469626a6c69696c6b61656c64606c666962696964696c6c6569696967625e5f6a6263665a6c6a636b69676b6c66696a696266676b526960686a666b6a6668676b696a695a696867696c6261696b64656456696a6662646b61696869645c696765676b6a665c67666c6b5a676b6969676b546366646c5f526c6b6c6466596961
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3478367).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_16 :
    ∀ x : ℕ, 3570551 ≤ x → x < 3662657 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3570551 3662657 216 2048
    (let data : ℕ := 0x66665469636c68676c686760636668695e65636768696a6c6b646c686c6c69606a6c6b6c6952696969506658666c696b696a6357696c6c6c65636a695d6c6b666a66696c6b6c696c6969636664606269606c6466606b5b596c6459676b696a57665f6369696a686964656069676968696a665d6564696365696c586c69696569696a6c6960506a69686a5d6963656a6c666c6b6c6a6369655b63636b6964696969696c606b646b66675a696b646c6c62666c6a6c6b6a6c6b695e6c6b64656c66556b6c67686a66625e696b675d6b616c6c6368666c63695a6a656c66675c696a575c6c676869696c676c6b6766686c6c69666a68676969635d696c6c65676b696c6169686361686a6c6c6c68696a6b6c6a6960636963575f6c646b6169696c636c6c696c696b696969646869696a6669665f6363666a69685d67686363696964626768646b69695a676c666c6c6b66646c6b46666c6c666b6c5a6c696c666c66636c6a686c526b6a666b6a63696c6c6c4b6b6c666c63615d6b6c51695a6a63666b6c5868645a6c666c576669695f6c64656469576b696c635b686c576a6365666a516965676b6169696c66695d6c5c6c6666665e606968425a6c64695c6a6c69666c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3570551).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_17 :
    ∀ x : ℕ, 3662657 ≤ x → x < 3754403 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3662657 3754403 216 2048
    (let data : ℕ := 0x6c63686a696c66636867626a536667696c6c65676b5e66695c6c696c6963676b6c6c616b5b68615367636c6c696c69695a6866696c6a566c66675d63536c6c666c636c6769655a6967656a6968666667546c6b4f6b646860616b67656a62676b6c5e695a68696667686a66636c6669656c5467686a68606c6469696b6766636c66606b646665696c696468666a68696a69596469696965696c696a68636769665c5d66696a686c6c4f6965546a686360696964656958696b6c6a65636c6a606c6b696c6a68665b6b69515a5a6a686a695f6a6b6a69636c66535e5f6366614e69696c656c666c6c696c6a5a5f546a696369696b5a61696c66696c6c6869646b63666c666765696a685a696a6669626c6a6c666c606b6967655e6869616c6b5d616566616969696965675f66676b6763696665546a696b6a66636969606666606b6c6c6a60626a5d6b4b5a696c69666a686c646c6255636c6b67686a6263676b6c6c6669646b6a5f63645f4e615c6a6b5868696369696a6360696c6c5c69646b6967696b6c666c646654696b54676b5d67696b67635f64566c6067696966626a686c64666c666b696a6b64696b696c696a666266546a686c6c695e6c69566060666a66
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3662657).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_18 :
    ∀ x : ℕ, 3754403 ≤ x → x < 3846541 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3754403 3846541 216 2048
    (let data : ℕ := 0x6163695d5066675c606c646669666c6969686a63656c6a686a6566695268696969546a696b6c6963696a6b69575d6468676b6967696c686c6969666a686a6c685b6b6c6669616660596a6c6564625b69686c696c6a6c655169695e63696c685b5f61696c66696b6c665b6b6967686a6c656c6a68666a6c695f6961696b646b6769696b63696a65646b67626a6569546c646c69666b676c68696c69646b6a54686a6c696b676c68605d69616b6c6c666c606a68696a6c6669686c55666c696c636059646c6b6c6c63696964695d655e6c68676566696c666669666c676b6c696c6a5f646c6b6360696a696c656a626a69626966695b6b67696b6c61696c506763696b6c64576c6c625b6c60565b6b6a636c6b6a54696b60616b6c665857596a68606769666c6b696c676263695b69696b6c6a686969665e5f6a6c686a656a6b666a6c6567606b5a6c69666c5b6569646c5a6869666c6a65696a62666c6a68616b696c64666c626a4e6c696c636c666b635b696564666c686c696c646968696a596a686c6669646962586c6b676b666a685a6c69636c6a5958686a4a69696c67576b6c694c68696660645d60696c6b69676b67655e5d69626a686a6963656a6b646c66
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3754403).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_19 :
    ∀ x : ℕ, 3846541 ≤ x → x < 3938531 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3846541 3938531 216 2048
    (let data : ℕ := 0x65696c676c6b6c6a6267626366696766606660696b6769602d68606a686765666c616368695b6c6b696061696c666c6b6766696065676c686366636c696966695b6c68676c686768696a6b6060646c6c6c65696a66656a6c696b5b5f616669626c67686a51696c6c666b67666965696c636c64665d69686c6c666a66686369605e605f67666c6b6c6c6966695b65676b6a685e6569636a6c696c636c5f666c64695d686c67696269696a6864686a696369696b6963696a69625d63696c666c696c6966696a6b676861626a666869696c696a68676b67665c6a6c696b67636c59696769696b6765696a68525c6c646b646c6b6a6b666169685b65616b6a6c696963696269635b6966606669446a686a5d666566666c5569656a546b67656c666a6c6965636961666b6a6c606c6c6867696068646c695f5e6c536c666c665d636c646968675c696a68696c66696c6762616b69676855656c6663696c696a6564696c6b646c666c666963686a5f57666c695455696c656a686466636c6c5d63696b5d6966676b5e56696967696b6c616c696662676b6a6b5e696869695b6c5f6c6c69616b6c6c616b6a60306b6a6b436c6b69606c64666c666669655569546263636969
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3846541).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_20 :
    ∀ x : ℕ, 3938531 ≤ x → x < 4030813 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 3938531 4030813 216 2048
    (let data : ℕ := 0x646b696c6c6c6469686c6c5b6c5a69696b676b676c6969696869696364696b6964636c6269616b6a666c686c5d6c6966676867624c6c65695b6c665d6b67696962695d666c665e6c696b63606a69686a68646968636a5c676b696c6369616c65666160656765616c6563636966646960686c666c66636963646b6c6769666c686c666a68695d6c646b6a686769696b6c6967636969696c696b6c5d666c5e666363656465646c5d5c6c6c606a6c656a6260676c6c5f6666675f696c6a6c6c696269696a6c606869696c61666c5a6c6b5d5e696563606351666469696c666c666669696c696c66655e5d666b6c666a68606c6469516368676c5f6a694e6c596c616c5a6b696c6768695e605f6a696b6c6c636966676c69685e68696c6c6a6c6b6a666c666b6c69646b6c696769696b646b6c645655636c625b6c6b586957656c695e6b696c646569606a626a686a5d69696b64636b525d6869676b6c6a66686a6c666b6465695e6b6a68676c6869646968666367696b676b6960666c665163696c6c645f6a5d625464656c6067696c66696b6762646c656c6768586b69636667665066695d696769666c5f6a6c6b6a68696a695c66675d6c66696b6c6c6a686a68636a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 3938531).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_21 :
    ∀ x : ℕ, 4030813 ≤ x → x < 4123153 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 4030813 4123153 216 2048
    (let data : ℕ := 0x6465616b57696c6c674d6969646c636966596a6c6c5d5a606c6b5b596967695a6b676c695f63606c6a5d6b6a5f696c6a6c666c5c51666a6b6c6a6969686969616b6c616c6369655e635469656960636a6c69696c686969696c67686c6460656a68696c696a6563606c60616b5b686c6c6a69696c6c6b6a68696c676b6c66666967626a69696c69666c6c6963636968696a695c676360665c66646c6c5d6b6c6a625a616c6c4e6b6768696a69656c6a685569696b6c6c636769696b6c6a6b63696a6c63696b606c6669616c66665f69695b6c6b6c69616869696a696c5f6369676c6966636c6b6c61696c65616b64696c69576266646c66696b6a686c6c6666676b6967626c64656769696c6969636c5a666c66596a5f6c5d696c6367696b6a68676969696c6968606a656969665b5c6766636c5f644e69666c666b646269676c665d686a545d59696a5f6c6157656a6c6b64696c6b69636966646c695f6a63576b666a5a686469696561666c6b69645f696a6c656c666969696c6a4d6c6468676b64696c6969696969665a5d6c6867696c63696b6c6960615a69666b6a696b6c69556b6c6c64666b69696c696c696a696c6b696c69606a68606a6c665c676363685a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4030813).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_18_22 :
    ∀ x : ℕ, 4123153 ≤ x → x < 4194304 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 :=
  prime_cover 4123153 4194304 216 2048
    (let data : ℕ := 0x6a6b5e6c606968665e5f6a6c6b6964696c6b6a68676c6c6b615c6a626a6c6c6869676c62666468696c6c6c666967666b666a5a6261636c66686a6c6c6b6c646c6b666c616c6c686466656c696969646b63516c4c6c6c666b6c69675a686a576b646c6669656165646069695d6c686c6c69666768635a5a6a6c6b63695b606b676c6864696b676b696c666a66666c6c6969686a6266666c695e686a68606c6c666a686c636969586c666c6b696a5a6b6369646c576c656a656768676b666a686c666969546a6c6b6c6a686766696b6a54566963676c666b696a6b675a686964626766696c68675c636957665b656c6a605f63615a68635b69686067625d695b606b67696c6369696b6a6c66666b6c6c616b6c4e6c5e66686963676c656c6a656c696768696a6260675f5a576c6966696069695a55684c6c54666c695f64696b6c6c6667686c66555d6066696b6c666967685a676c5d6b6c6a696c6b6c
     let steps := (List.range 348).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4123153).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_18 :
    ∀ x : ℕ, 2097152 ≤ x → x < 4194304 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 216 := by
  intro x hx hxe
  exact (join_cover (join_cover (join_cover (join_cover cover_18_0 cover_18_1) (join_cover cover_18_2 (join_cover cover_18_3 cover_18_4))) (join_cover (join_cover cover_18_5 (join_cover cover_18_6 cover_18_7)) (join_cover cover_18_8 (join_cover cover_18_9 cover_18_10)))) (join_cover (join_cover (join_cover cover_18_11 (join_cover cover_18_12 cover_18_13)) (join_cover cover_18_14 (join_cover cover_18_15 cover_18_16))) (join_cover (join_cover cover_18_17 (join_cover cover_18_18 cover_18_19)) (join_cover cover_18_20 (join_cover cover_18_21 cover_18_22))))) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_0 :
    ∀ x : ℕ, 4194303 ≤ x → x < 4298383 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4194303 4298383 242 2896
    (let data : ℕ := 0x787974786f6d777875757960777878757878766e786a7274727875786171726f75696c727878797760727876747879787475757969756e787578766e7077787270747276747972777869756f757371786972737773777578766e755e77787969786e78787971766c7577737874757975726c6e7975787778726a7778697572767875746c7071787575667872737773787577797779787871787578797578667779747276786f63697878756e7879777975627878726c79757178797878786878757875787677786c7572787374796675776a716c7372777578757374757573786e7972747879717378787577797178797775736c787479657579746f7672786c7175697377786f78786d77556f71787879696e7564757478737476717378726e72786463786e766e7078717276786f757179776f7671707574767472757377697876697478726a75776f70787574767875787776786e73747374787275756c69737878756b6f7876786e7971707166797778786f737574697366776a6e767478797779777377737773787478727378717576716f786d777974786d6576747872767875787878757176776d6e6f787678747978777572797779787875787473747970
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4194303).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_1 :
    ∀ x : ℕ, 4298383 ≤ x → x < 4401743 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4298383 4401743 242 2896
    (let data : ℕ := 0x7176776f75757977757867756c78696f7874697873747071667876726e6c795967776a716f7978756e70787277786f78797475797874797164756e78757879656a6b7374737770746c7071795f78737778737778706e7978726e78766e7077796e727875727674797775637279747870747276787578746d7577797778756d777578737172757674706971696975787876756c6e7275787879787877765f75786d787577786d68757876717279777872786d717579726e7861787277797869657873787779777875636d777878787578766b786d7773664e74786d6566707572777978657879727779747876786f77787864777579727772697867776f78736e78756f70777972606c74787678786c7574757872766e7878787977706e78787263787579777674737769787375747377727978746d78686f6c6a6e7072776f786c766c727470777872797778787563727873786f74765f7075747872706570786e70746d7878746c7276786675777872757972777578757867786b787579626f767473786e7878786d6e7371786d6f77766e79726c776f6c78647577787872797763707770627974786c697578757879757773657875796b737772697578766e7566
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4298383).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_2 :
    ∀ x : ℕ, 4401743 ≤ x → x < 4505177 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4401743 4505177 242 2896
    (let data : ℕ := 0x7778795f637678787175786f797877757674737779776f79777864786c786b72786a787275777377707175706e79777579786b766e5770787778796977796e786a7578786e78767172787579757578776d7472787671727077706e72736e6c787569786d746c78796e7078787575726e7275797556756678647878787175677862727875787876745e75776f6d777875766e786f7276775a6a7877786d777879777578697977736e735f797877737872787776776a6c75727472796c777878757879756e756973697472676e7875727879747575787879777374767577787971796e766e78797575786572797770777578787567756f7578717977666d747579776c6c78756d6f777975667176756c71706e707871737272757877797571736c74796b787878767773747377796876787175797571796969786875765f78727573786e6c7977736b786c79636b7278786f767178726d7472787875726c797778767878627974736c78747674727866736e64716f6073726e757074726475727776756f72786e7375656d77786f79786e767778787579786e78787578787678727770777978776a75607767686d786f777869706b75786d746c75726a716f6f787678
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4401743).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_3 :
    ∀ x : ℕ, 4505177 ≤ x → x < 4608797 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4505177 4608797 242 2896
    (let data : ℕ := 0x68796b7878797874736e786c796374706977796b756973727476756f6e727876746f6d756977796978667572776f737478727878787972776c64756b737175727278797460757579776d77736e79726f776f7879787179747674786378797572727275776963786a77756f757972757872785f707862757878766b78756978797779777374797878747876786e72786f6979777377757377796f69785f787078786f7779756b6f7576776777697278796e72797277796e78787977697866757878796e726c6c7977727975777977787275786678796e757579786f786c6e78787870727778786f6f6d787577786d7778757968797778737778797878727476747075746f786474666f7572786c78707779776678766f71787876757478646e79787467747962757279777879756e7876786e7569796f687870787877787876787478666c725872687578767872626c797772667678787875787778636c7878727675746d776f78727575796e787978786f6c757574786f787678715d7875707865706e75756f727878697671757578727875787876757875787878717371787570656f7876717576776d687860707778787378686a7467777968787974765f6a7479
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4505177).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_4 :
    ∀ x : ℕ, 4608797 ≤ x → x < 4711853 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4608797 4711853 242 2896
    (let data : ℕ := 0x747977797874787276747071736f7472796c6f65707871767775786d7473607776746a7166736e696c7579716f787978777275767577727270777978747878786967757272776c76746c756c79746a7175756973746f6a72786f5f6c7872785872776378737466757977797578777275787377787263787969727871787371787972777573747576717866767778707467756b787374757278796b79747675747875697878796b7876726c756278757878757671737772796879746c7572786a776c6a6876756b786a6b57696d785f7572796c77796f71787677737475707469766878757678787170747279747374787575677472767268726a747678717869737574756d716975726d757278727569776f79716675676b6a776c737575716c757578766e6f7279637574636f75797877667674787875766b7375716c79726e736b67687374786979747875787378786f7875777977726f79686a6c72747071787578766e797778796f7574787972777978747978777369697472787678696f65677479787277787374786979747575727275736e767577797773777365787369746f5e787779786e7278727371754b78737479747573786b767571706374797878
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4608797).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_5 :
    ∀ x : ℕ, 4711853 ≤ x → x < 4815311 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4711853 4815311 242 2896
    (let data : ℕ := 0x787575786e756d6f7877737779777579776d6e797770776d6f7775696c79745d75787678726f77766c65787878767874787977757875757977797778767871737779717066747572735d6e75797779757871757977755b7778727878735478787571707772766e69787875797578696278797478756f727374607876715d7870637278786f747075787778707274707874787875706f776f786f786d68737475735d7877695a737473786f6972747678697577786f7879776f76687977786f78796c71707875626c6d6f756f777873786f726e767878686a78775d797769736e78757977727576747272696f6f786f5d75737175726c757371787579757878786e787672787779726f74647778767176726077796375717677786c756d65796b7879787472796e726f785a786477707575747878757879777977797275786c71757974797778796e666f7974677473777378697778757977727971797274706e757578787278796f75717869757878757975746f7275725b77767472797578777371786f6d74797775706b765f786a72757877727675696f7271707175756c73757775756171796b737773776f7279777377755a787879776f787575727573777975
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4711853).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_6 :
    ∀ x : ℕ, 4815311 ≤ x → x < 4919269 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4815311 4919269 242 2896
    (let data : ℕ := 0x786f73787875747878797179777975777876747875637675776673787571787678786074767775786f7570747579787779726f777675757475797770786872787875766f75777270726e7971797275666e797877786c7078787578776f6c797779786f6e7378787772796b76727577796872736e706576746c79787779777974786c6c7575796977726a7779777575787579776073777971796f6c777677787674797169617173786b7878796e756f6f7977766e7975777879755f6f736e75757078717875787675777077727266786f786c757570727479786e76746c757971786f79717879777872756c78756d74786f7575797278747668797877786f796f78777374647872776d657873786978727874736972656f79757175736f756c77787978777876787578786f776f79726e7974727972746d777878727978776c63697273777671787578757371677877697374735c787870717875786c726f737575777971787677786d74797179726e7576726e7375746c797277736f72716d7478766f7469787665607278766e7867787178787872787678717575767776757878717875787377796f72716775746d746f7662766e647577797772786d6275797779
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4815311).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_7 :
    ∀ x : ℕ, 4919269 ≤ x → x < 5023019 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 4919269 5023019 242 2896
    (let data : ℕ := 0x687878756c78757075776f7272737577727078786f71797476777374787875667879777374797779786578677868797878697776717575786f787875756c72797773777279777371757077786f7275787677757978726f756075756c6e7672716c7971706f78787875757754736f6e72787378786e70717378747372786f77787878767778786c6c72727879787478767779727470777977737770547877736f7478786975786979747977767470687377787278765d6870777572737773757172787977787369786e79777572757078747977646b736e766e736f7872777579756f78776f646f715271696f756d7775706e797577766c72777870786c777077786a787874726f78787575736f6e7870717569797578776f787665767578777978686d71787570786f716a6f7772797772787977756f7570776972756c7879757571727279776a72726b7279627578766e7879747978756b78766e79596f637374786f6d72757775756f6972787974787876786579777971757972747875757978786b796b69706f777975756f756873787278777677766e6c757978686a77757878787977726a7874735f7872767574756f7278757876786f787872717878787377
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 4919269).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_8 :
    ∀ x : ℕ, 5023019 ≤ x → x < 5126689 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5023019 5126689 242 2896
    (let data : ℕ := 0x7872647572747575647874787876786e72795778777674737271756c7677796e6a7478725e6e7578787272756c7870636c747260727572706e72786c76787175767872757475797770726f77697077737877737773757175786f78727674787974786c7872756d786e78757065787879716f7372747278797779756c6e78727578767871767577767478726c6d78777971757678657275796c7775786f78706e7978746a77796678657377667872756d68797472736e727576786e78756c75767577795f786c72797766727578767769736b796b757374757975777879757175787072757772797275687675777875757977785b6869796e75756f7578787677787677787678717875736c77786f78757869707877797773746d74767478786f796e757366776a7778757876746c78667978777876747971764d6978787078746969787876787776727277766e7677767178736f7478756c75787879747278697569767257746d72757772757869756678737176777279726e736f78776a78787478767878666b736c776f72787671786d7871796f74737172706e76786f787773747576787778787975757478737775786f736b786f756970747578707178707479
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5023019).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_9 :
    ∀ x : ℕ, 5126689 ≤ x → x < 5230471 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5126689 5230471 242 2896
    (let data : ℕ := 0x6978667878706e797275727578757473776976787772727977796b76686975727575797877787579757572777579777977767176786b78767872757769727573717974787878787971787269735f7677766978757169707877756c755e776f767574616e6778727277766e75797776776c6f797775637872607971797775706f77796b6c726f7870787778766974756d7779777378787778787579776f727269697374736e7377737757786f727278797266777377737262756f796972756e7873757577796879747378776d78786f6e736f776f726d7779757878717573757874797775706b76786f7278657278787578766e7972757773754e776f6f7876757778796e78786f787579777677607870786c726e6c6f7075747879747075747876786578797578696e767277796f77786f787573746f796e7878756f7879727478766e756f6c797878786f786c72717677756f787878756f7977726f757071757878756d78757877786f7677787875786778667178706f777368786f79756f69727875787473757572687978786b75766e7875737478736e786f72725d72766e7875786f78787377727575757975787574757071757879756e73747078726f686978
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5126689).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_10 :
    ∀ x : ℕ, 5230471 ≤ x → x < 5334409 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5230471 5334409 242 2896
    (let data : ℕ := 0x79776f75787977787875797779726e7873777374736e7678606f776f7878766e667674786f796c747977787279507971726969797278717875786f6972757674757677797874787374757977767773787472787278707778786d72787472736e79726c786e76746c6973786e766b75727573696e78737772787875787677786f757872797575697278786e7578736e787576786872797475796f78786e7876717677786975726f7878727279777975727476726579777870777975787874757575786f70786275757374756a7778756f76777677797760756f75766f71796f6c756e787678786b7674797478767878686f707170776f78787278767176657876786f7752747276787172795973727776756c756e7878786177797779787859735f797770786e73786e7875796e7879777273757467777875787878796b7077737779776475776d7172786f737578787475757966776f72765a71787279787277757377787278637875737773747675777875786c78726966766f6e7576776775787875786872756c7878767778797772726975766b6d6e757875797571757650797775787876776a6878797476747077797277737878727874736e78757677767574
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5230471).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_11 :
    ∀ x : ℕ, 5334409 ≤ x → x < 5437979 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5334409 5437979 242 2896
    (let data : ℕ := 0x7179777378757779716f78727678776c5b6f6977757579777972657575766c7479787779667874757273777974726f7876786f77787578757869756c78786f6f7878767175787678786e78787074726f727677766b796b76537978726b7876786873747573786e786c7377786f7878787279786378787866717569726a746c757555787862767578776f69787878697875646c6b7356796e7374697575796e78667677736f6260797178757579776f797475797476746963706f7877696c757968796e787377787878767874797775726c797773786e737478727572727078626c7075686f786f7273777377797775787678786978747875786d7475796869737874637572797475796b75737577796f75787875787874766b7267786b767577736672717072657876757778796e76717878767275747872797278657677757975786f776c737778786f786772697874707778767871786d716f786f787878766e7977767776716c757575797778737877797778736e786f6c79787274757272646e6a78787278747273777861776a7874757873667778697069726f786c7778706c7472787366776d78757478756f6f7977787371787875787975717276746d746f
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5334409).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_12 :
    ∀ x : ℕ, 5437979 ≤ x → x < 5541469 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5437979 5541469 242 2896
    (let data : ℕ := 0x6d777978747378727577637878727977757977787873786f7778787872796570786e7876686c757879666078747675715b78787775727578785d78737476747866767472796e786f72767472706c75777377696f786f796b6978797275785f7873747858777366787274787879776c756c787579757878787475757072746f72767175796f7772787074755d757968796b757579776d726e786f7863767778726f796e75766e757977757873717375787178767166736e7878706c776c787578766e76757473757778696f7578797874796c747371617871797874727872796e7971786678786f76787872747875727972727578775b666b7873776f7873746c757579777374797178786f786f786f786d747377607377766e79747879715b7476757578567873786f726f776f73776f78727974786c6f79687666657878757572696676777677737779787779727479756c777977786f72767475676f777870786b6f6f796278727572786f796b7867777671787065726c66736c6c787476747377786c647574736e7279786b7873727779627677797574697374787278697071727876787772726f78797775766e786d746d74727879777071786f6f7675746d78
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5437979).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_13 :
    ∀ x : ℕ, 5541469 ≤ x → x < 5644781 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5541469 5644781 242 2896
    (let data : ℕ := 0x7562797469786978756a687077727875787378777978747675666e78797875787778766f6375777870756e6f6a747878757573747878646c72786f7577797778796c777675747578546a717071667869726778696f5c7276747879747375786b797779756e6c7875797875776f757975727770776c75786a77786a72747674796e75737878746072757579756e727279787778707172677866787874727878737572727175795f787969786c746a747854726d7572787467747974787579726e6775757778697578787674787878766e796e6973777869767763757578707772757671737773717875787977796e7579726b726f76786f727178736b6a6876776d72717279777377737778757876787478796c786f6b72787263766e73686d6870776672786d726077786979777671797476776f7972747978757572697778786978767179717374737877667975696f7472796c6f7872786f727874737568726f79786c776a786878757378745d757677787975717969787779716f757678746f7375757769786f7878697377757579606f787877726d7176775a75797779757878787878756978786e6f72696f7677785b74647779687977737479756579786365
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5541469).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_14 :
    ∀ x : ℕ, 5644781 ≤ x → x < 5747881 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5644781 5747881 242 2896
    (let data : ℕ := 0x70776d726e796e75757875736c7875716c7872726f767572756e70787875776f79756c77797779716f79717576756e7576757463757878767572776f6d75747575797877737778756160747674706b736b797779777378716c7578667975746673776f66646671735f78707778796e72736b75796f627968797578576e7579756b727971766e787378727868787278786069796e78766e787077797773785a787472757378757574726c79696f5d78786b6c6a786579777876747278797577797779777374757671757669726e6f7873777977607377766b6f7875757975626f6a72716f6979786e5e756977737772785d767875787179727878777977736e76686a6e636d6b757978787769786778637773776a697778797479776373786969777678687975786b76747873777879776c757876776978786f73776774787879776d6f72755477697977797572747678776a727472797275747878767577796e7369776f70786f6b75786a68767574696d787577737877736f77797571787866707478757573757779777578785e7173627875787573775e747978776676786e7968787269735f78767778787978627273757472786f78726d78746d577277787873
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5644781).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_15 :
    ∀ x : ℕ, 5747881 ≤ x → x < 5851369 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5747881 5851369 242 2896
    (let data : ℕ := 0x7272736074695d79787479717873747377786d6f757772787972724d736e6f757671797773777371787278766b787675776a77736f6e79787776756c75637472796863556f746c786c787278796c6e73786f6e79776f7876726b787275787677767778766b7971797775667977786075787579777870776f6f61757775726f6c796c6e7878737178766f716978786f786d716471797778787566787977756f7377796b7672746c797275697769785d797469787675605f7870786e78796e787575786a6e6a77787971767175706f77796f777279726b787278786f72757878787578797776786279776975706e6f7375787578786572767877766276787778797478786f7575767479716c787875736f756c78786e786f78787279787764727565786378696f706e7878757878767874787875737878756f75716f737274795f73756f7779776673727577647779786f6c7877756a77787377797773776075767779787572786e727866766f6963777977787879777374726f787974787377797574736e7578707571766c7878747878765a6e796b766e79777875705d75786e6f7075696e756f75737875786f716f787879786e7876777876776f75786c78727971
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5747881).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_16 :
    ∀ x : ℕ, 5851369 ≤ x → x < 5955149 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5851369 5955149 242 2896
    (let data : ℕ := 0x74766e73787872667775757579757572777869737475766f7170786e79716d6e6771787077797178727879776676787571797775797773777878696a776d787571787866786477797478786d77707875697574787564757877797478737779756e78786c7278547575797778766e697279755a787874637875797571737578667877797478766e706c787569777275727977787270777878766f756e707577697377676c77796e6f7879787878756b766e78736e6f78796f757475766f787877797775787876746f7878726a777674797778786670786e737176756e7872766e7879726b7278786a6c78757779777377767872746d717965646e73747878736e616c72777077786a7274766b78766378786077797779777375716973747879726e757579697577727578766878767868787978756f7778757977787675747378687879777878647478757875796e736b797775797578787176787571797472796c745d7977756379777977736b70717677796b757678727466796b72786f6378726d74736f7775737271707872727871736275706b79787571727675746477727863756f70747977756c6d757869746978787875737577756c787977737275717875
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5851369).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_17 :
    ∀ x : ℕ, 5955149 ≤ x → x < 6058847 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 5955149 6058847 242 2896
    (let data : ℕ := 0x71796c717870747278607279777579727778727572797773776f78787575737469757279776f76776c707472757873747873756e6f797856767776756f78697479716f797875747377767574786361787775787570776d74787977797877796974676875786a777872697573786b736c6b76757571797778756778787574757579757577757878706e7675697577797470786c777378776675756d7577727578706c78686d6f7779776f6d6e5a787870756e70787877757876727571767878696c6e647478797575716c6c5e6f6e7077797779697574707877797173746a6e75787578787975786e787875737877646b7276746678727975747575787977757876786e78767779696c77766e7573717677756d77757977726979627878786c6c7377667864787466787878796b787878727975787878757779687578766e75757677647872686064786b787078717678756c786b727878736e76787473777977797779777677784e75795f787875797775726a7775727662787674787978727176787779776d77796572796e79776f72787372757779717279776c7876786f78787775727977787978756275756c736f786678686f6c78736975727473786b786f6a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 5955149).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_18 :
    ∀ x : ℕ, 6058847 ≤ x → x < 6162059 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6058847 6162059 242 2896
    (let data : ℕ := 0x78777578767476756c7475786c75754e5877797770777278757678746f785e6f7278727571736e796e7578786975786a6873747372786e6c70786e79777972696e786a777374797478756a656f7878727971727972787479686f786c7879786675787577617277796c717878766879747977766e7878706879717876756f78776079787269747878786c7875797778797277757278787678716d7769797779717977696a6966757571787675787475727977786f647575776675787369747977757375787478546976777876755f6f766e737773657977726a747879697272776a747278786d74797764777977736c77606c757872677469797775787872765f7374786a72746979776f75756f7576727175787273746d77756c7671786f786f7878757074727674797772787671757876776a696f50697879756c7178757875737478787273756f7778766572766c7778616c6e7065766e73695c707874796e727879777377767778766e7978777671736e69637974786f7875796f786e7879716072796c78756c6f7577727578757378747875727873747872737277766c77797874737469787867776a6f6e7272787974766971706f786f72786e6f6f72786370
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6058847).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_19 :
    ∀ x : ℕ, 6162059 ≤ x → x < 6266033 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6162059 6266033 242 2896
    (let data : ℕ := 0x6f696878787875787675726e7977706e7878726c766b73746f7977785b77786d6e757576777879777665796e786c756c7072746f757879756b75787878727879687578736e757878787578766f77797571786f7878727978777275797772727977757872796f75786e73757775736878787675777878787872796879777977707775787876747879627872787672777275787876787473777860757279727475797775647179777876756e766c7478796b677575777878786f786f70757877796c756f77637377767778797277797179726b7879726e787675777276776a6e73777674787873666b78757873787878747876787776666e767779776f7578796f6f77726f78787674796e787876746f766e76777377786f786d747977787879777872786f79777374767778767877786d7778797274736b69636c78757876786f77797479776c73785f7071756a717273757775786976726272726f766275737875786c626c6370745e7475786f7561756c787577797778786f63787269786c767778785a7068796f787767756f785a757574787876776c6d7859736878787870777270777872767778796e78707473746f75756f7377727879777977737761717870
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6162059).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_20 :
    ∀ x : ℕ, 6266033 ≤ x → x < 6369949 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6266033 6369949 242 2896
    (let data : ℕ := 0x787378777977667564747978747876747279776f787872796c6e796e736f77796878737473787878687573697877797277736b7878756c75797778737874727374725d786c79777972777879787473716f70776d77797571727576786f6f7478706b695173637178786a7274756c7977757575786f706f757776787577727578787971697978787779786f7871796f6e737172737475764d666f796f777879777377797871707478677577737473787778797574787077797776717875737470787769696d747674667579747678785a74736b727678746a747579746a6c777977706f71796e766e757377787375776f7069757779777878737778766977796e7075777275737778737464787476747671727272677578786b6f726c7977797274737572747375747575676b73747578677775697876696b797571756f787872786f7576777678787578786978716c72797472796e7867786e76777371736c717872787978786878767877796c7577796e647779727478757975776f757072786e79716978737878786e6f78797874727377786a777275796e75787879787262756f6975766f74786c78757279757577727876756e75787879717978717374727576
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6266033).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_21 :
    ∀ x : ℕ, 6369949 ≤ x → x < 6473099 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6369949 6473099 242 2896
    (let data : ℕ := 0x6f6e72736f727770756f776c73716f79696c777576757278757178796f776f67787578717875767467786e78756978646e796b7977796f776f7972786e78786f6d786e787876747377797778737572756b78787678756e79786f7277787569766e7978747978576575726c78757876786e69616977787878796870787574667867786e7878707175787678776978796677787270756c71787977727968707179776f6373755972766c77796977757971757378777975756e787674706c7479717879687869787972786f7778787578727272736074786c706f757473777975726e72726c7876746f7677787873537878756c64777978776a717570786e757273787478736974726f786975757878727573777377795d74797478736b796e7864787577736077727372757778787576746375786d777972657275787273715d7675777971607977727972726e787878736f7577725b78776d757277756d756e756f7978746376786f74767479787277706e6d65767574666f737275787842697871796959797773697875777374787278786c796975777977766575767877786672786a6e766e78795a6e75736977786f7875787861697772787875766c75716c7275
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6369949).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_22 :
    ∀ x : ℕ, 6473099 ≤ x → x < 6576547 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6473099 6576547 242 2896
    (let data : ℕ := 0x7276667779775b78747578787978787875727779746c797760797877766971787278737773606c6e7578786f7263797769726c576a6b66787975757470776f756f707778636f72696f787977767466757669576f777579776d6f785f7678657869786f79627564717372716c7279777671787578786975797478787879787769726d757274766f787775727974787875786975797175766b766e7977727578796e75737874787578766f776d6f727475757969786578726a7872757778766e737175767779777878797277796e7278727572707772726c6c7969727878757179726b7878726f76757574696f6a6c6b787875736e737175766e6972787972726e7077786f7575797574727975757178647776716c7566766872736f7778667668797571796f757473747377756c78787974727374787578737173756f78776f796e787977787971796875787872766e6f786979785f6a7778697972777971757876747377787879727478757866787875787876787572777672747279777369726876777872786f7879787779756f6b785a727378786c757877757575736977706b787576787874557877736974617776756c786c6c786f7469667977786679777675
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6473099).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_23 :
    ∀ x : ℕ, 6576547 ≤ x → x < 6680273 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6576547 6680273 242 2896
    (let data : ℕ := 0x7475726c79776c73727779776f78766e75647179686f6a777377737173717971787677787972776f7876747972777977707877667678787874727077797277757075787778757576697169786f786f7678747378626c767877797878775b6e79716f706b78797874727977797179787271737773687977786f78737178767778767875717870747878697579686f7575755d7974787977766e797473787277707475707775787864757178697674786f7576716678726f7378627978777576787271727377797272716178757476777677786f786c7971756c73717675756b736974766e7978746178717878726372757878766c6e7867757779777275787279776d7874726f78737772797478797862755d7278796b757876757475727275757675787473786b7575797778787879725d74737869776f6f797772786f7273776f73777978727577787575756c7366567873777977786d747671677875776d72717677757977797277756978706057786b796b765f6a6f71786f6c78797473747870747278766c746076776f786d6b6978797173786f74766e7978787473776d777875736e727576776c78706e7977766c777074757579777977737772757374646e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6576547).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_24 :
    ∀ x : ℕ, 6680273 ≤ x → x < 6783949 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6680273 6783949 242 2896
    (let data : ℕ := 0x73776d6c7179726f747375786e7378747878757570777879716f787879776d7577737577796c6f727779747360757574726a75697554747278786f6c76756b64777377767772727678757871767775796e7875796e75755b786e6f79717570787875786e727878797478766e72787978777672726e786f7669746d78757860776c75737476756c774374706e78576d7778797472757677787378657879607871757677787375747278727561757478757974797868637575787375776d65796f756e707169695a757671727975757277757273757878757469756976636e7977786078727974737778796f777879777279776f73747674767875786e6d7274756c79746c7075747977737769786f78797472767865796c756c786e6f797179756e76777678757874797770787776786f77706c757179787278786f777978776a77697975626d7574756171736e767773726b7575766f74786c7677766f686c766e79787877786678767775787972777377796e6f787278787978506d7778737475786d7775707878746f7678786e797779756e757371727377787977797277786f73776a75726e76787577797772677578747576777569786c787378787578777570
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6680273).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_25 :
    ∀ x : ℕ, 6783949 ≤ x → x < 6887389 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6783949 6887389 242 2896
    (let data : ℕ := 0x78797274757861716c69756f7878785467787778676f78786e7971787978777878756d777374797178756c796e7576777978775a7879727172787872787879747669776c766e7078774e767872775e6e69737878717866797478766f6b73756e706c785f767274706e695b68767274766f72777572726c6975767875756f7878787875756e797877726f76786e796e796e7876746f727978727877707473787274757677727269756967787574785e77787977737577795d6e786f7878727572766b72756d716f7879726e695e7472796b7573747875767773786e78796e7279777978777866737179747867757779776d787473726b6c73786e7675747879727776727871737175787677786c73747879717878796e795979687365766969786e7975776f7575767578717678717576787274787377786f75756a7776776d77787974676f78774e757875726f7978756f7776726c5f757977767871767877757878786a727275777876717677787878707772737170786b5d73757476747678786e79757574707179776d787173727772736b76786e796e786f7872707776757878777878787278766377737875756f697473636578766678596379756978777878
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6783949).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_26 :
    ∀ x : ℕ, 6887389 ≤ x → x < 6991493 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6887389 6991493 242 2896
    (let data : ℕ := 0x78786b766f75777978756f78777873747878707877727873747977727978787775786c70777678746f6d6f777578787579787778767170756f77647473747963627078697779786872757872797779785f6d777579757172786f7873717872757878697678787572696878756a7778736f77796e78726072797776787478786d787878747275787975717672667779777977707271797769797478767874726f797778786d71786c787378777572727374737578777377726978736e7875797776786f6f6578737778797872786870787871787872646b6c786a7778706e7971756c72797577786f7267747578786c69706c6878757879777377727572756d65787876747978777377757875785a7978607778756c78697279786f717870716f7575786f7575787678787274666a6e7276717879777578767778666f78787875736f6f71756d6e787377797877697968786f78796e797574787875736e7876747978727475786f707772787972777977757978757878756c6c7877697275787669786f72726f75787578787578787874736e7377676975717866736f5d777578786d78776177797478786c797179777678786c577877787279717977797868787677
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6887389).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_27 :
    ∀ x : ℕ, 6991493 ≤ x → x < 7095079 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 6991493 7095079 242 2896
    (let data : ℕ := 0x6c7977757863796e767479716c78706f7878756b76777878727977786f69727879747075747579747278786f7669786f68797478787975696e787677797571787672757778757867787274707773776d6c5c69756a7277797871767779637874725b78667574786c72756a75757274766b726978786f737778756d7176787175757678756077706f777876716d7472737476747878765a75727278746d74787575796e6970686f6673747968786a7874787578787867776c6f7576776c75796879786e7878737778797773786c75716378797179747278727575787578796e727876757878727775786c7873786e79746f787575647868797863786e797772756c64786e79746c7876756e796b7377696c75797571756c727975747978777279776f796e72796e78736c74726f707779786e757378786f7773786f756b7876716d74737776756e787672786f727872787868787078747078717570786f78727764697575787175766966786e7572786f786f75797778736e756a7575717879746c78797778706c716678767274766b757879757778796977786c796e7968787870776372786f7878697572696f66796b6c6475777377786a74786d74767779747876
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 6991493).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_28 :
    ∀ x : ℕ, 7095079 ≤ x → x < 7198483 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7095079 7198483 242 2896
    (let data : ℕ := 0x67757571736b63786f6d7775787675777977796c746f6d6f657273727478727878796971787867775a7872757678777875797277737773787478757870787875727572787167777959786f6d787175787878796e78707577797865617878756977787962706e76746f7878766e7078777078776d74797172787873717579777978756e727272786f796e79777678786e797571785a75756f69757575796b7578787273727178497775726a7475797779787773717677787978786e786d69746f6f63796e76697766737773747272786f756976776f756d696e7975716d777575797877706e737478756a7571617878777377727879757778797172756c76777270757878756c746d717378786279776d6f746f767479697776787875727875776f786c737278756e787953797778797878776a746c79777969776d5177707773757877637377757972657372716072787977787878756c676b73716d596d717375756c746d74787971767875757877757876786f6e6c6a7875777879686a71757279776c756f75757977797773787179726b7678756e69787969756f786f777270777572737779776975726c766e6d7473786c78786f6c6e75796b7978776a697775
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7095079).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_29 :
    ∀ x : ℕ, 7198483 ≤ x → x < 7301831 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7198483 7301831 242 2896
    (let data : ℕ := 0x75727476725d697878787868796e7875786f6f6d77737479717879777873717578707178796f77735c73776c75726a72747377647577727275797871756978765c786778686676787578695f78736f6e76697779777876776f7678787877797577727575705d6b7975757478727878796c7779757877676f69776978757377796e6f6c75765c757879746372757674757569787677697878727962756f757960717071766867787878757475796e75767478797278786e73747870756f71786f7876747977796e786c7879726f6677797877786f727867696f787572776171795f79757878756c747978777879787178787077667678786b76777878736f777572787879746c6d6f757773776f727372747578766e75767872747570757155786b6c797778787969746f756c7875797275687875786c784f6e7876776d7479716079666f747675777866787375786f777876776f7873727877786f7278786d7878786c7878756c71797872727577794a697566737572747378726e78726f786f796e756c6d746c6f78727873777975786c786e78617578757779777366756e7576757466617869717878756c7978746979787278696e737779717974677475757977
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7198483).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_30 :
    ∀ x : ℕ, 7301831 ≤ x → x < 7405303 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7301831 7405303 242 2896
    (let data : ℕ := 0x796e736f727569776f757879726974757576785d5f7578677878776f73727475736e766e79776f7278786f7879727778757279757874705f6c7978787277755d79785f787270747078747972696e78786177697368757876725d756e707878717677697878796b6f73667271787677787270786c7479717872786f727578737773777876716a7775757978726f787877676e78766e7578666676786f747278786f7377795a6f77676e797770777977797278777977786c75766b787866727576777374706c7769757377757272797778696972766c726b787278796f6879717879727778786f7875757972757773776c76697577607873717873757877787378777962755d737878757178757371697675786e6c6d716c667875787279776f78726a68797175787374757873756e786f6676757475766e757278767871736e706f6876777873747375785f7879787472757878756c6d5f79697172786f7578787878757677766b6d74767178757578797877727873786f747675776c6a77787074787878707479776f76787175676c77786c7272756d6f7869786e7578737478707877766f6f77727974736873776475716c7875767877727971787977617877706c
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7301831).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_31 :
    ∀ x : ℕ, 7405303 ≤ x → x < 7508701 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7405303 7508701 242 2896
    (let data : ℕ := 0x756c796e72727579627977787077736c75776f6f78727665726a77787965786d74787876787578777275787674697077697377727074757975777971786d7475646e706f78746d756e78726f7870747962796f7169787578787975756e7978787575776f7978756c7571786678707778646f6974726472777573777972725d686f756976777377797872777578766f7778797773786e75767572786b78727669757772706f786c7479776775747377646e78766c6e786c7077736978717873786f756b737878747278766e6976695f6f76785178727572777579577574727674737479686f757572755d5e74736b766f7778796e787975756c747875707178637678715e777275787977786c79726e6f7374787879757479727476667874787660787173746f78787876747573777879786b79756c747278757876786e7977706b6a7578756c6b796b7575797779666c77677176757778797878776d7577736e766b726078796b7579717275767178706e78797577797767786e6772717362767779747872757869757977756a6e7674737779786f72747875786f7978786e5e6e796f6e727678786e757975717869787678746f70757773786b7377787278787575
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7405303).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_32 :
    ∀ x : ℕ, 7508701 ≤ x → x < 7611977 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7508701 7611977 242 2896
    (let data : ℕ := 0x756f72746d757475756d77757978777879786e616f726f697775787975747974587779787472707274727879787173686673717977797775787878796c787577796b766b766e786d776d74787575797577764b6e736e6f737776756c7574757279756579727478787372687861786e786a77787275766b5e7476747879776f786678556e78786979747876715e777566787975777879776f7566766f77756a6c75776f706e78797874797776786e787878765f72736f77787272787578787863726c757875796c656979787179716f78576c697572795c6f6a74726c7678727173757878777378776c7377797274767877697678777872787977755271786c786f737778727071787977787374756d71797577796e7279687873777873757779776f7377796b78707278745b72787865666c75646f776f786f78786f7579786e69796578767877767871797478786c7569767578726e6f7875766b756a777879717278707877796f776f736b79636f757773776f6f7371756777787578787978776f75766675777878705a7179717977646f787275777575795c6d787772787977756c78786f7573716676726f66777972717072726e7576786f7760736678777872
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7508701).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_33 :
    ∀ x : ℕ, 7611977 ≤ x → x < 7715563 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7611977 7715563 242 2896
    (let data : ℕ := 0x73745a6f6f787878697372746c7972727874796e79727773727577696a72606c74797469757572727576667475796e796e7675777572797575747578797578726e7878637275726d6e75796e727674737278716c796e79776f7575736c7577786475757875787779717374785b776f6d7275687878727371767779606c747956697578697878737175707473787872776f787374786678787078747876776178686f79717570697176726b72736b766579776978796e7078757778757869765c7071787569757968735975787272707272757566717977796b7579757574787875677577727972747977786d69777977797478796e787672747974787578796f6e786d687375747579786f77756c7875727678756e787978756c7574785e7866717578736f7862757875787977797877736c756e767170786e756c6d7176666c75747377757873746d7772787879777873627668797778757878797178757579777878737574727975757877796f7779776c7870747677787572756d787175737877786f7372786e72786975787671636d74797178727576786c7779787776716c787977787278787572736b767778705f73747378776c7579637764787778677779
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7611977).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_34 :
    ∀ x : ℕ, 7715563 ≤ x → x < 7818907 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7715563 7818907 242 2896
    (let data : ℕ := 0x69725b6e7878756969666c787875796e786d7475756f7578756f7876777977787579776d7577796b79775778696f75767875787874796e73777275797772757375747374766e7867786b78766e75786a7875777279687875766e667579787779727577796f78787272697577796272796e6f786f7377787374757578787878796e6c6f6a777371797778767779787875787572777579635069796b75787678716c7377787875766e7870727775727576777878757371737478736f5f787368786d6e75787879666e797769756a77787273777378757862795a7479756677796e6979776c79747678757854776f786f7872786a6e5a767470777275727978697574796563677878786e756976717278787675777075746978726a74797778637267777878787669786e75727275796e7866766e666f796f7778726d71756f78705c6a6e64777578766c75786f6f787872776c78757968737479777972657962797878776970756c7866747378726e797578726077797574757372777870776f6d787778787873754d75767871787371786979747878756f787878786f6d78727479717678777674785b777377787972757473755f7572737779726e79787775696c78
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7715563).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_35 :
    ∀ x : ℕ, 7818907 ≤ x → x < 7922413 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7818907 7922413 242 2896
    (let data : ℕ := 0x76756e73747869797877736b75736f755c57787972777578787569786f726f7977757876776f726a5c76777873716d747878766e78707277757872797778797175767472797778797772737173756c68796c7773786b7674797773776967776a75787874727579787175767575757878777974757672777078776f70786578796f757878697574787273747873756e757264777677766b737461786f727878696f777675786e756c78756d7770787775667848786d7779726b786c78767877796c75776d6e7573776f726d757869786c746f76777579777876666f5f7579776c787875795a776c6c7873787274787872786f75787675756c717273787466736e78787075747878787858656c7977757377616b697875786c786679627971766b75737779786c667877757878786d7263786e7374737578786671757677797569756e76787571797874796e786673747971796e786f786f767779777876776d777975717578787575727879777570786e786c7579746979717377787875787972686d6f72787176757268706b7579787776786579687578727279717677786f75757279716f7866727971727374756d776a68706e7074757378777876786b69726a74
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7818907).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_36 :
    ∀ x : ℕ, 7922413 ≤ x → x < 8026027 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 7922413 8026027 242 2896
    (let data : ℕ := 0x705a75727778736b78787675716f72786f787369787776786b7560737574757264777572786f5d756678767578787172796c7271726f78707577787573777270697578697874797476727578747272787275787678747978717378757773777678727478667878737479785a7175786d7776787274706e757863797874727873787779747579756c757571727378727877757977737473717878757674677878716c72766e7279756c7779717878757678776f79597054746d7778796c71767278717872736e736974766b7377797778646e6f73757878756f7878686f727971797763736c7778727578726d7878726f7778797779777374737269787871707475757873747374766f777963757778786f786d68736f7775797778787674636f7861787178787977707877787273777576746f7272787974766f777876787578696e736f75787277757677797878787773786c6b6c7878647872687077787878696c5a797778757864787278787274737568767572756b75767172547372746f73747876697770746c6f6d6678776f786c73776f7377766b76756f74765c6f7878706e7972747873786579667172787873777567786b787579747374757978787778
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 7922413).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_37 :
    ∀ x : ℕ, 8026027 ≤ x → x < 8129117 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 8026027 8129117 242 2896
    (let data : ℕ := 0x7871787875787375747077676c756b7977796c74797278777377766372566f7575726a536f786f797778766e696f7275736375786e7377787977677578776a7278746c796b706c78777872757678777876777977796e75756c7578726f786d6b7873717878697873786f7176777665646f68697873787875776c786a6e725d7575766e737578717672786e726d6c68736971797778757975786e6f796c757778696f786a6876756f6e6d777977757867777978786b72787675777872797479777674797878786f756f72747275735f786f787071706e7978777678787869777278646f715a677779776f737565797772757957757769786f7279716f78796e76746678616f77786f70757478787075717557696f767266777878696f7971797176786c6e696a7877635b727878756e76757775547876756f7877767578787478706e7977795f787270776a6e72727968696f7977736b7876787278786c72776f765d77786c796b737779716d7470716d757877787977737778787579787170776c78736f777875676e796b69726d6966776f78767775787873727779747971736e796e797172787578767878757176777876656f7369746d77737476747377787371
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8026027).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_38 :
    ∀ x : ℕ, 8129117 ≤ x → x < 8232251 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 8129117 8232251 242 2896
    (let data : ℕ := 0x757763757872766975786c7479776678786c7578756c75787077736977797578786c746f78767769696966766e79756e78706f657878797271797478767175796e78726c78726f78616e7975717974736675777374676e70717977757666777974736c687374757278727273786563737472756f78767778796e6979787874757879776f797877796e72756d71756f7872796977696f6963725b74737779726071797278787578667472666c78797869776c57757978786e787677797776777275736c777371737872776678766e7072776a727478797173756b796e755e62737559796c747278757975786f77797779746c757275727977727875787677796b696d6c786f776c757876776c70657876786b726f757374697563737472786f78735f76757172756979757578786c66777575757671666a68786174766e72706f77696a7877696c787672786e7678716c727978747377797775756a7775727879747276757272757779776678757677737871797779787275776f797578787173717974637978777377786f7275766e797772757873747678776c78706c6b75696f78726f75787374737778646e796974697377787974707577797766755d67756c75
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8129117).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_39 :
    ∀ x : ℕ, 8232251 ≤ x → x < 8335297 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 8232251 8335297 242 2896
    (let data : ℕ := 0x69786c6d71737278697275776d6f747876667776746f6a726f787875757775757878797872787176777579717257767166606979777575796f785475756f7262727371797868787677787873626f72697677796b766e737278777875707172796c787274727969746f6c787978777962697972697878786f78726e766c6e7977726c76726e7977787653756c73787769737479775a7573757479777878796e787977727879786c747869757875707778787377796077736e6f73726b647578747977797178766b6c69706f77786a6e69797874587775797575726e787978777576787571787878757276667779777578767865786f7876777569736977706b79787577736278737479777977796c5f677779777669717378777878676f6e757573757770775e696f747377786979756b786d77756f7267757179757875787178726f75757270636f637166727570786f72755a697766757978747275767877757968736e6f78766f777372746978757878787377796b6070637860687978716973787775725473757478767877796e7870686f7377727279777875697876656f78786c707779777570786f746c73696f6f7775786978727869797574757876777879
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8232251).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_19_40 :
    ∀ x : ℕ, 8335297 ≤ x → x < 8388608 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 :=
  prime_cover 8335297 8388608 242 2896
    (let data : ℕ := 0x6978726d657975786e6c756f7377707772736e737473786e6f7879756e767574726f787879597077727275727275797571756178716c72796e757579727779687974706e75786c737158777867756c777678786f72757473697778786d77736f6e6d786e797779756b75677470756f7769787978776a776a74797778766074736c786c77796b75786f736e787578786a74787279716c737773725976777275787677786f7273787479787160757377766b7878766f60747875667377797772797275717857787977767577727977787974766e766e7576757572787773787479777875786c787875
     let steps := (List.range 232).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8335297).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_19 :
    ∀ x : ℕ, 4194304 ≤ x → x < 8388608 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 242 := by
  intro x hx hxe
  exact (join_cover (join_cover (join_cover (join_cover (join_cover cover_19_0 cover_19_1) (join_cover cover_19_2 (join_cover cover_19_3 cover_19_4))) (join_cover (join_cover cover_19_5 cover_19_6) (join_cover cover_19_7 (join_cover cover_19_8 cover_19_9)))) (join_cover (join_cover (join_cover cover_19_10 cover_19_11) (join_cover cover_19_12 (join_cover cover_19_13 cover_19_14))) (join_cover (join_cover cover_19_15 cover_19_16) (join_cover cover_19_17 (join_cover cover_19_18 cover_19_19))))) (join_cover (join_cover (join_cover (join_cover cover_19_20 cover_19_21) (join_cover cover_19_22 (join_cover cover_19_23 cover_19_24))) (join_cover (join_cover cover_19_25 cover_19_26) (join_cover cover_19_27 (join_cover cover_19_28 cover_19_29)))) (join_cover (join_cover (join_cover cover_19_30 cover_19_31) (join_cover cover_19_32 (join_cover cover_19_33 cover_19_34))) (join_cover (join_cover cover_19_35 (join_cover cover_19_36 cover_19_37)) (join_cover cover_19_38 (join_cover cover_19_39 cover_19_40)))))) x (by omega) hxe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_0 :
    ∀ x : ℕ, 8388607 ≤ x → x < 8502953 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8388607 8502953 268 4096
    (let data : ℕ := 0x7b8183767884847e817e8385848384857a7884857e86848571858480817e8475857580858385747f8082746c7b788577848584788085867c817484857d5b6e7c848484718485837e82817a827d8182867c75817d8481857d858682807e848586828481867f838584727e7182868485807b8485837e82867e728178848272837b79837c807f86827e86847f7e7d7f6e85838181828486828180845d7584798681798682867885868571826c7e86817f86787e7c7d827d7e7c818384847e7f807e817e7e85746c78857a84857b86737e81838584847e867f74847f83828186787e858085698486827b837f77817c84818367848382847e8477818286827b84837e767178857883767e7e86828484718281838485868182867f837c807f8678757c81847d858684858481837c7e835a8281816e817f8682867873837881858685848169867e8286858174818271828382837b7e668482847d7e84766b847683798385778469818281757e7b868283827d7e7e8185838175858486846c8478847f837b727f8678817f868484797d7f7d75757e81817c7182867e7885698486858078858184728685847a857a7e847b8584867b847c7a817e8584847d84858073757d857d
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8388607).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_1 :
    ∀ x : ℕ, 8502953 ≤ x → x < 8617877 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8502953 8617877 268 4096
    (let data : ℕ := 0x7d7f847d8283858385807684867b8485837e728184817e8286828382728379787b8679817a85838485867585837c7d8581817d8274828384757c84867b7984868583728581818678828076846c6e6d7e8685868583828684818284807c787e83857e837b7b858684817e7e84846a7584838574858082847b86698184817b85868584808584847485847d7c817d7285868584866f817c6c84837981847d7f7d828085817b86857b6b857b86857a8481828685846c8084818283817e8179808485867b847b8584848384828183858184817d848584758379778185868584867f867b7f7d8283827781828685868580857e837f847d6d848180857d816c787e848583857e7d8485848084848584807f848682846b7e81847e858381848484697e857d847f7d857b86847b765982807f77817f81817e868586857e777b8581837f75838184857e8684817f786e84857d8586847e7f80827b81698480847b827d79867b818277787983858684817c83817e81856b8478798183677e8385868581818480727f837f83788485868586737e8681827d8283797b8685777c7e7e7a7b8178858379748272808581817a8185837e7c787581816f868485867e847f808479868485
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8502953).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_2 :
    ∀ x : ℕ, 8617877 ≤ x → x < 8732923 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8617877 8732923 268 4096
    (let data : ℕ := 0x7b82817e8483788283857d7f80826c867e85818471858484868481857e84867e828082867f7d817c7e867885818183797d828081857d7f8477817581848586847b8581866d7a8181827e7e838583818484848580847f81817e78817b7d84857b7e7b807c7484857d848584847e868584817d757b6f8286798684757b85837282867e7e7b7f7b7a85848384788580828171847f818480828382868485868284867c838482727e86857a826e857d848580707a8584837f84816b85867f7e817286858483847f837f84847e807e7e8281817a827584787d817284827b75818382817a847b7c817e74856f81837c867e847c868485817e7d848583857e837e7b84857e788084828384828483858484717c8678848583798682808584807b847b787c83848577827b84836f7c817a7e85867f7e807e79808485868584847b7d6f7e85848181808479867e7e7c8382867e858483846f787f7a846c827d857b868482778286768483828477817e787b847680818584868284668085868473837b7c837f7d85867681687e7e7b7e7e787f7d82848682867e847c838280828184867e817c8478807f7d85837c7b867e828081858681738486858382836d86828384847f7e807f
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8617877).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_3 :
    ∀ x : ℕ, 8732923 ≤ x → x < 8847427 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8732923 8847427 268 4096
    (let data : ℕ := 0x817b848280797a817e858684818476867e848575867e8160787282867c7e78788682847185848084857a827884868485817e867e817e7f817d73817d7e85758684828685838286847c77767d75847e857e8186768673838584867e82848486818571798384847c7a817e8286818284867c607b837981868581837f837e858379867f847b818385866f66847f8382867b8584848681758172758283768382866f8583727e8475857d827b84807e85837c75836d7b757877847b7e738186857a827e868280757e737a85787a7b7f847e78748281597986848286847b7e8584867e857880818286847f8082818184847a7b7986857a858183827b8684818185818684826b8485837c80856b8172737e747c817d827e818381847b7f68818182837e7e84857a858186788281847e8480847e81758580788485867683828685867c847d7b8179848679776f8484817c837e79847b847a8580848586858084857b75847d8586856e85868584837c837c8186857580847e847b81708082847d858384817e8581787d827e867983787981837686828085867b6c7c807c83857a8278847d7581847b82848678737b7e8385837c837e82837f7d7e828385846f8079817886827d
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8732923).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_4 :
    ∀ x : ℕ, 8847427 ≤ x → x < 8962279 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8847427 8962279 268 4096
    (let data : ℕ := 0x858384847b8485847e847b848471817c7a76867b6c72767d85867f867e857a81847f80857e80856b8586828184847a82868484787f80857d8479845d84847e86847c8486787383767e8075677e837c8685787781827e7d858486848485807e7c817b7184847e848575848483847b84848578838485867e84856e82867f787e847181827b7e818483788586827d8580818575836d837e828183828186858682836d867e8583827e77827e8381797d7c8682867f8382847b808175857e6f83818580857d758484787e817e737b7884867986827d8182847886828385838580827b7e867f848480828384827d82817b7e83817c83848277787e8485867c847d7f84867f847e8682837e857d827b847a858384788584867986827b6e856e81857a817e857e8381707a85867b75787e828484788367867384867c7e8684817c8372707d85837e8583818482837678846b8580817b767e787d85847b7a827e867986828184868274766f8684857d847386797b867986798685817e866c8584755f8286828685868580857a827a857a847e8482837f867e8185807584797a797e8372858084857d85868284838485868184828483847c838284838284847b867e8181827d84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8847427).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_5 :
    ∀ x : ℕ, 8962279 ≤ x → x < 9077119 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 8962279 9077119 268 4096
    (let data : ℕ := 0x7c83797b86767584747f8382818384828681738684817f817184857b7b81846f7d6c8484847e818584867e82838586787360786f8682817d7975847a82807b858679817e86858483828480847f6f838583797b8378828685847e72808583857e7a7c7d8184738681817e758280828678757e7f80826c7e8684817e8286857e6f868482847e868482837f807b81847e8286858075858183847f78837f8486848485867c8180847b82847a7e828186847285807f8481837e7b818482748574857e6f807686857b777b7b847984807e85847e868286828385747c84788178847d828685847e8480827d76837e827884847b7b867e84847e847f78808476807f8384847e827e838586827b7b8183846c7e81848586857d858682837e82838280758484857e838184858184818180847e84787c807f838181827a82847e838182786e7c7e84848381848583828385847883847b827d786c82847a7b7b817977757386847b7f7a7b81817e8569808484798685847e84718584818672827e84847d8482817e817e80857283768385837e82868481827d728281848381828679728685818684847878847885838485837c7485788486847c6e7e827a7e84817e85838575867e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 8962279).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_6 :
    ∀ x : ℕ, 9077119 ≤ x → x < 9191977 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9077119 9191977 268 4096
    (let data : ℕ := 0x856e848478827e7e807978867e827e7b8474847f777e81828685848084768082837c77858484808586787b85848481836f82818385837c7a85837e81857b848486726f7f7580788482808484818475797a7674796e847e8283817e8584867e82868283827e81837b788478847f7e808469848586858486818482867e8580857e7e7d726d837b7f7484857d858685847e867e84827d768382747b8482727784847b848581818486797d7c807f807b76748580857a8584816c8486758578817d7b768684857484847f778485837c848186847083848586827a82868286828384817e858385848682837981778485847b81808584847184847c83857e868584718484858477817e827e727d81846f72817e81817f86738486857d856c867b72787b8284867e857e8381797d82868484828381828468827e86848583857e818382817481827e7e7e6980787c7e86788485847b84868481858379867f7d8482838184768481838286848281838278848085838584867f7d847384697d856e708184807e767e7571848581838184857d7f8682868479847d84858085778280847984847b807e7882817779867e81857b7e867e7c847d816d84817e8484867e857e81808583
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9077119).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_7 :
    ∀ x : ℕ, 9191977 ≤ x → x < 9306779 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9191977 9306779 268 4096
    (let data : ℕ := 0x867c8381847e8485867c838580828681827d8185868578837f848379817482865a7c7a7b84827d7b827e7e83857d81847e7584817c84867f847e7d7e8280858186847c867c7b817778848583858082867e84828486816a848681847b81797580818476807b8184857e868584847e84847d8274817c7e86727e8284818186827d8482838577857a857a8482868482847b8682818478777e816f85867b847e7c837f77827e8681847f838286827b818085867b8485847e8484867c7b8682807e84848485848085807381847d6c7b84786a8685807c84777e768483817e85777f8682867e84738681798084828085716d8384858486828186848182817e867e84857e8381818484847e8572848381768381827b6c8385837e827b84788186858480708084827b81717f807f7d857e8480798679638679837e8584818385837e848581817e7e848381847e85867681837384837f86857b808184737b747986758182867e85847d82657f8373847d827584807f817e7877848284848682867e70847d858078847f7e867e82867f8084828085846e7e826e7c7574818584868278847278818481837b7584846c857a857a79818082777e85837e5e817e777e7c847280847e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9191977).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_8 :
    ∀ x : ℕ, 9306779 ≤ x → x < 9421331 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9306779 9421331 268 4096
    (let data : ℕ := 0x818381827a7e84827b7d7b84817b85867e848586816f7c7a848586817f817874857884848082697b8385847e68797182866c848485848085867c837c8382807e7f78867c77827185817d8584807c787e86787972867e797a78768480858481777e82817d827e83818283857e7e848375857a82847a7e85818084847e85837e7b82847b8184817e80797a847e737d84827b7d828682846e7e7f8082867c667d7b78797881727b807e818482847e8180668586788286818482748484857d7e7381718485868182867984867c748580737286828184868481696a7a7f7d8184788584807e857d84857e7d828486857e7a7b84818172857a857a84857e848181787d8481827b7e847b7e7b7e83857d7f83858685867e85788480617b83818175817c8483857e8384847e82867e8485808484826f867b8178858085867f7d818286767d82787a73848682867f867f7d828186828477818185808482847d857d84707e868575836486767b868583848583858384758577856e7e7c848684857e868182848385837c7d6d7e867e84828484807e7e7c868482867f7a848182847d84828070837e857e8184807f83858480787f7d7b817f8385817475817c7883827b7d788275
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9306779).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_9 :
    ∀ x : ℕ, 9421331 ≤ x → x < 9536213 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9421331 9536213 268 4096
    (let data : ℕ := 0x837e737770847e818082847b7286827a7b7f868584698681847e82847e786f806f847f7e8670837c83858480848584788682807e82867984848085867e827d7f806682816386857d847e8182837e85838485837e7b82867f868485867f7e6c7a7c86798178848483817f86847f848679838578848681738480817b7c86847f837f7d81817f848384847f83848283827e81867e78818280858682847d857e8682847b8384817b708183738186857d7f7e837e5785866c7f777e6a868283857e80827e847782837683856f8685817d7e82847b8685848681848286827e8385867b85847d7c8085867e81818275847d84858084857d7885867e827d81847c837e827a7e847674648684847885807f728385847a7b8470868286847b848584838584867e857782848385868580848583857d847882838577826c8480858381817b7c867e7b827e7d84707d847b7e82867f818682847877847f8378828486828378857a8586827a857a6d7a7c8682867f8385836c787e81797e86827a847b84827a7e8578867e82837b7b84858079867c7e867083857a81827d7b7b8485867b858174848283847c8184818075857e84847b727779838484816a867e7c788684767d847e85
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9421331).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_10 :
    ∀ x : ℕ, 9536213 ≤ x → x < 9651133 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9536213 9651133 268 4096
    (let data : ℕ := 0x797a767a858382837c837b817f868476848081857b7d81858682837f7a767586787e76847e807f84837f817e7b848679865e848084858481868179867f7e86828184866d868481798682847a827a817c84817e837b7e7c83858486707d857e6c84787881866c7b787986817f7784857d697e828384847980827a85867e84707d858681817f818684818286768078827e868482868283858682837f787a84856b79848481848483818586798070807c7a7e7660868485838277848584847a817e82817e83828685836a86847c7878818486817f847b7d73808185847b847a8584837c7b838179847d847f8682867f74827a797e81847d847f8084857a857a7882867e858381858685848385868586858486827e838485868181827a828684857a78847e827a858373837b8281757b8486707a826581798478847e847a7e8484847b7e828685867c848681827a847b847b84858084847f6e7c727e7e8684788586858480827785808475858085867b847e7c6b7b8482808580847c818484847b8384858481817e8381817f7b7778847684698681786f82868586797d8583797a85868584867980827e8381847384848084817e7b857d857e807e7c7d85867680858385
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9536213).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_11 :
    ∀ x : ℕ, 9651133 ≤ x → x < 9765949 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9651133 9765949 268 4096
    (let data : ℕ := 0x85788085817d7f7d81848583858480848179816b848586728184818485777585785c73717e78817e668185837e76757e868584817e868284867881847c8682867b85848181848480847f78658286737d7c7d848281867f6e827b8669857b8486857d847e858385846e6f857d7e857e777e728577817e828682867b858382817d848584867b84817e827b808478857b867b858481868284868583848586857d857a857283817b84857a7e7e7e85837671847e7c848684817c7a84858681847f80788586848281847b867e8185867c7d8184697e7b7978837f83726f7e8583738480847f7e84867c8685867b848583727f867c7a8583847f78807c8682868485807884847b857a7f8184867b78827e7e868275866081827d7b85627983828181867e7986798385818082818357857d82778283847f81817d858180857a79867e7e738084816385757e868586857d7b818181827e8684857e868482747b84858381846c75817885807f8486798384787e75827b867e8484847e85847a8581817d7f7d8182868283797b847d818280827a81817f867c80818584867e7e8578867f81868485837e7c8481838584817d8178847f7a7e84857d858484787e867e8182848186
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9651133).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_12 :
    ∀ x : ℕ, 9765949 ≤ x → x < 9880603 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9765949 9880603 268 4096
    (let data : ℕ := 0x7b84857785838473847e867f83757e7f7b83858384857a7f787e8481867f8682867f81837b81847e8565828382818679807b857a7273867f808185866f85837e85747c84867e8586828084797a828186828481787e80848484828186697e7986817b858381848586827d797584668381827e6b7b7b818584758384857d856b858682787d82847e7d8584807086856b85838481738384827b86857a82808586857b7d856f867f7a707e7a7f867c807c8184847a7b7e8485777e84828483708471858684818182847d857a7c848682838584867e818182817a7b84857e75848381767a7e847f7b7785756f78848483827d757f7e867c838580857e7e7a7681788076807e85837e85788082806f85848085868574758286827e867b85817b807f8072828385867974856f6b857e838485816f867e85868584808286857d8476837c7d84858486817f8384697f7e808184738681787b827d8284788483848584758085868584838482807273868482757d858676847e848085788385847e81808284818684828175847b687e8583767a8583848586858081828486847f847e808184818485848082757a8280738685747e817e768072857b757e81748481817e7977727e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9765949).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_13 :
    ∀ x : ℕ, 9880603 ≤ x → x < 9995213 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9880603 9995213 268 4096
    (let data : ℕ := 0x83798684828685838284867b7b85817b7584836d788382807f77858084788580787e7e8185837f868583848178857a8584867978837f837e788580848578697d847e81847b8482698681737884868482808485817b80757f84867c84867e7270868584788684827d8286816d838484787f7e86858486817e827e7e81817e8684847e81827d858478808286858480798675858486847c717b82847b72806a84816884857e8082846f86817f6e8586848281867572828477857e838583787c838185867c7d81706c7e8685867e857884868580847885847e86827d7983858486817f7d817f8678857b817d7c867f81837980828682757b7e848681817579807c7d8580827e867f807c6e848583817e7f847e747b857a857583827e7d7e7c8682866a8381848182787e5c7b827d858684828085867c786b72817f86796e858379848486817f867e787b7e817e848586848580857e867378837c837e858480847c777f7d768379817e86738183817e7e858477827184857e8183817e7084807c86847684807f7584718577857e847d8178857e7e867e8584818184867e8283847f837282868485868283826f747c808566758183817e7c816c86857d857a7f8385838181
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9880603).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_14 :
    ∀ x : ℕ, 9995213 ≤ x → x < 10110059 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 9995213 10110059 268 4096
    (let data : ℕ := 0x78837f83818580817e727f86827d84856b818583847c8385837b8562827e74727c86857a797e818684857e867b8584867e7f78807684808184827b80847e847b81827e7d7e857184847c867f83847f8184867c86858450848181848184827d827b848681847c687278847978847b867c867986858672827d7f847e868584837e7e85697784858379787b7b807881857d81828681858685808284808583857e84817e7a84827b7b818672856c8373817d7e7b85867e84826f7d7882817e7581747885818486817e7e817c697d8580798385848084788584867e858684817f868583727f838578868481818284867e8184827d857d84827782818385807c7b8382818384857d7e7e8482847d73807b75798183818577828078827e84847e846b7f8177767a7e7c84838181828481837885728486826f80857d858685847484847b7c83858685777e858484837c7d847c8685778182817a6c8586857e7a8485866c8485838283828084828378848485847883857283737e83827d81817f86817e7e7b79837b78708082847d787f7e818085837b7e7f848082868583828684817f7d7585848483828186847f7a727c8481818384858385837c7b846e7f8681827e868584
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 9995213).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_15 :
    ∀ x : ℕ, 10110059 ≤ x → x < 10224859 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10110059 10224859 268 4096
    (let data : ℕ := 0x7e81858382817d78788586828684787f837e8584778284867c867b7b75847f8085777b848584867278827482868584808278787d85867f8684828679847182868580827a7e7e7e7b848281817d81758280847b8581698684816d817e837e85867f81777f86797b7b7a85848381798684827b74827d848485638381767d857a76868583697f818184868580817b8481817885817b6e737a827e84848381788584867e85837981867e81847e7f837f77767e84847e6f808479867e858676778584867e8286818280828480818580787f6f816f847880818586858486797883767d6f857b84837f8474817b828484867f81808581837f808584867b827a82838476848081828184867c6f817e80758253858075816c85867e8586848584838185848073808281867e857d8271857586858480797e80847e78848284818685867e8586827e867681867f7a8481828381828382817e7e867b84737d79867c838184857d6f737d8580817e848571827d84857e838185847e7b867884817e8181858682867884737583828484788483817e848586857e867e81847b847b7f8684548580847f8381817f8679787a857b8378827b84718280857785787a85867c837c86858682
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10110059).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_16 :
    ∀ x : ℕ, 10224859 ≤ x → x < 10339789 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10224859 10339789 268 4096
    (let data : ℕ := 0x8184857e86847f7e84867e85788385837e858379787b8486817b7b84817c8682807c80708684848584838284867984807b7e817e85837e82817886768682807b827d817c7782837e82837f78848681857a827e8684858382837b7b827d857581818486817e817f84787e727e7d787f848373747881848484857884777e8575837b84846c847f8085807c8483856984868583828684827d858384847884767a85758673837b8584808584848472777f80857d857a817b857a6f7f86857e7d827e86787f8682867f8681817f817e7e7a7981748284807f866f8584807c847880707d8575837b847f83817e817e848581837f8471737a787f867e7e7f84867c6e8284818684817f817b6e767d857e807e84827b7a828084847f867884858684818284847d84818475857575867c8078817e7f7e8678768484867f84837c7e84777e7c86847f7e78868481697f8186827d817f8385837b827e8184867e677e868482837c867f778583757f807584767e86847e7b758584847e7e86848275838185867e78818580757f867e857874817e7f808286828477827d7c7d7b848280858486858381827d8283848485868184857d7585868584808485808470787d857a7e848484
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10224859).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_17 :
    ∀ x : ℕ, 10339789 ≤ x → x < 10454573 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10339789 10454573 268 4096
    (let data : ℕ := 0x7e817d7b8281868284847e8484848684857e8084817e827d827e6c867e8478848275837b7875858685847b867675657f7a6f846f847b82688280817b85808485848078697c8483828484818675817e697b7f86667f75807e8481767e867585837f788672847b738484848678848479848183856b82847b7a847b6a8382818382818678857b817e868479757e8685847d85847880848586828681847e85867b847b7c8675818184858382837c74847e84857e83848586827784847e7585848483787f8079868482867683847881827e84808286858483857775856f84818682837c777686858486737a7c80828085727484828081828084787e8473818684857e8682817e777e8481827478847f7e7b7e86847c7e807e8584867f7d848283847c837c83858480847f847e86817c7b8681848470807b857e6f81866f7c86858180857b8486856f7d8482847b808286848184847b858486796b697f7d857a827e807f7b8685867c7e8678847c7e8181867f807f837f8483818583848473846981757584837c86817b82848085838583817e82847b848081847b84787e817c867e828676787d8581837f80827d7f86857e7e7e8183848580818580707d85847b847b8684
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10339789).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_18 :
    ∀ x : ℕ, 10454573 ≤ x → x < 10569193 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10454573 10569193 268 4096
    (let data : ℕ := 0x7e81757e81827d7c8484718281868485837c7a8485867b8283817e7c7d8481847f837f6680857e817a81817c8085866a727d84857a7e85837b8572807e848583827e848480797e86666d778485847b86858484807b84827a7b82807c83817b737e77857d85757b77697e7c837284857d827b80848185847d82868485817e867f8085777981837f84838272777f7d757e84847f83848481847c808577858477827e81868586857d858484806c85838584787185848085818483857d82818375858183817884828684828171857a7981846f7b848484817a84787b828183857e86848586827b817e6c868485847886798183857a82807e7f867e81796e847b82817e848486848581847e86827886826f817e7275848081826e81847f7e7d7c80847e82866985818178747e76867b758581777884858385848184808478787b797184768082847d7f8183858474847e84828186817f867f867b76817b7b7d85847d857d817e8473848480846c78858678787e7585847d78738480847c867e7f867e8281777e6784808479848486827d7c848684828084818281757b86827e84847e83856f7a858486857b865a7b848584837f80847e84848586857b818085867b827b84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10454573).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_19 :
    ∀ x : ℕ, 10569193 ≤ x → x < 10683611 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10569193 10683611 268 4096
    (let data : ℕ := 0x7886827b816f818385847b7e8181848085717c8082788082868584807c7d768084848281757d75857a847b8479867c867e79818364837684867e858684817e857e7e83816c85847e8385847b7e868283817e827e77827a82867b857a847b7885867671857e7e8475818684828684827881867e7e7f7b8673837c83707d7585838185868281787481817885848486827d7f7a797e78838581747986797781857d85848483797e867e7f7d85868182838178817b847b708384848586828184717e7e8485867e8584867e7573848369847e7f717f86828682868284818183818581716f737d847f847e867e7c867e7b8284817d7f7d847f867e827e7b7d7e82777e7e847b7f6681757d85778581838583766e84767d847b847c75867b847e7f7b81837684867e7f837f86797a857b7e7283817f7d787f7d857886827e817182808464847e7d8586857880727f868185808481858483768676807e7e846a7e867f867c84818184818084787e6486827e758483828183848575807f84867285817d817e827e84848186767b7e8186857a82847e8081786c848485747f81867576817e7e7e8072847b827e788676867b8284818382817a847981837f868583848586827a7b
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10569193).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_20 :
    ∀ x : ℕ, 10683611 ≤ x → x < 10798531 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10683611 10798531 268 4096
    (let data : ℕ := 0x7c80847f6e82837c868484788481817f8672847b8283797d6f858676867c867f838583858364747e85817a7e7b828684827482787d858484807f808577857583827a78817c8678857d7c8684817c847d857d7c8081788584867f807e82818180827a846a84837e7e85847880828480788286828384847b857e7e848478816e7e7e818283857e6f7d8277767b7283857a85837c757b848084847f8381858480847e85837e7f8486848181727f83848572817d7e857d8586817983817b7e7f848384827d7c7b6e78847c848484818385787b807c7d78848583847f7b7d85847b8385848186847b78858685847e7a798184868286847873868485837885847e847a7e858183827d7f7580817c867b7f808485867e8485867e858480848485867c75867e826b82837f84807b7e818175826c847b7e86797d82838584837c867f8478808476728684848481797284807e828682818486817083848283847c8184817e7d817e85838182817e7d7f8685808476867e8577847e7f7e847d8584807f847e837c7d84858382807b85847b868581868184857e8661867983847b7f8481866a83677e8478667a7c837b8580818280817c847a8584788483857586827d7e857e8385
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10683611).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_21 :
    ∀ x : ℕ, 10798531 ≤ x → x < 10913191 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10798531 10913191 268 4096
    (let data : ℕ := 0x7c6e847c7d84858385848175867e818281848682868278788472837f848681847b8485837e7e848284807f777c847e808173808586828486827d817e75756f798384788578847e848672827d82817e7a82808473868584787e807f7a7e8485778580827e8682837b8481818586827e7b81848384846d7481817f7b7e84816c6e797e77828381517c867b85846c7883857a7e8584757d8581868473818385867f80847c84847182807c7a857d85868272866a81847e86857b84807b79838286797881867e816f857e837e85777b857e81837885848682847a7e8476728480857d7c69867f807e817881798379867e81858486828673747f847d826c847b86857d85847e867e7f8483817675788082847b847b86857e8685807e858481788478848384827d8581838182848084817f7a82848384857b837e85847a84858486817f818477857e8685818681827a6f7f78807b8485837e787882817e86857e7d7983848581817e867f86858384788586826e8284807884828183817f777e84857d8584818384857d738180738486817078837b6a7d85837e8584867f86826c7e7d7f7b7d6a86758586767b84847a7c7e8684827184827b8684727584858084857e7d8583
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10798531).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_22 :
    ∀ x : ℕ, 10913191 ≤ x → x < 11027389 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 10913191 11027389 268 4096
    (let data : ℕ := 0x82868281848183857e86846382847a7e72847b827d7f80788284717b818281847a85868580857d847f8082728082787e7785778281867b81857e74827e847a82868281847e847d7e787e7e828180856b857886818281837e7e7c81847584838181817b8583817c84807f807e828682837f868583828486787e707481848584838178767e83797a7e7c848181848076867b78797e7b787a7c84717c848381818281717281827482817e7d7e8586757882787e8483817e6f8574817e8277847c86797e74707875867384867e73867e8181727582817e837c8673867f837f7884788076847a7c7d7e857e86828084828486817f7d767e747e8584848084847c8385837c7d85757d787e82837e857e8678847885867e7572827b7d84817576817e7275838578867e82755c84857581847779867675838581807c818372817e79817e7b7d82848681788586858483858678858174847e7f80848586857781758485848384817e847e7f86827b847d7e857e83847585807f8082777c7278848381727e828682817b7b7773848675728584777881857d787f7e7e837c837f8480847e7f84778482867e767e8186827a8173867f7b84867e81848286857d8584807c866d8486
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 10913191).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_23 :
    ∀ x : ℕ, 11027389 ≤ x → x < 11142107 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11027389 11142107 268 4096
    (let data : ℕ := 0x867e8284848178848483828684858384847f7b7e8484838184827b7e867b858184817581867e857e7a81817f847e84868584868485867f7e848480857d8485867683848586735f7b8478827a8280766e7885818486848485847e867884857d85845c857880827580758575807c804e84828486827a848580817885867e8478847e7c86738685818075857e817e84807e7e7c837f7e84818385867e84847f838583858382867b82847b847d85846f7d8281837e85838485725c7b84858085848484867879837c837b7f8685837c807c817d7e6f7f80827d7f7a8280827e7a7b817f868481818277758283828183818584867f7d7872828678828184837f847e86827e8082867681817d7c7a85847e8183787f84836c846682848172808586767b7a827d7c7e75717686847b7b6385837e7c866c8485778583848185837e81848286856e827583818580847f8385837e7f808272867e7c86828382817b84747384867e858481808481788482787b8385807f7884837884827d85866c7e7285778283847f77847b81828481838181857a7885847e8381848586847684806a7478857e8484807083738376838184817f78847a82818679867b817c867e7f77818283857a
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11027389).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_24 :
    ∀ x : ℕ, 11142107 ≤ x → x < 11256827 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11142107 11256827 268 4096
    (let data : ℕ := 0x7d817b828483858486857e867b818283848485837e857d7f74857d78848182818183847c8385637a7e857e8382808182837e8580737278868484797a85868584787d8586827d8272867e8485758183858183727e8182848186857a847e8574857a85848183786a7a6a7773837f8682868476867e7f7b86847e85837e8286856978848384857b84867b79867b85867e847f837f8082868586856e6a7a757e81826f7d82867b81817f818177766981777f8685807f8085847a848278808280858379847a8580857e7869867f80827d848286796b84827d5e86708082807f7e83827b7e867e7e69828085818085817184858384858684738384787f868283827e807e7882838176848082836d808182786f815f7e8484857e867f8384857a7680828685847d8584807686858682807e847f75817886827e77857d847f868485847b7e7b847e8682817d82848678857d8584808476866d78847a7e8485868284777f84607d8484707e808485838184787f84868485817b8186847b7e7e847f83857a85837e7c7d7b84787683847f7e7a81726f78817e8286848581837285847e8381827a857e817d828684858384827d8586828481848480817e82846e7f7e8682868284
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11142107).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_25 :
    ∀ x : ℕ, 11256827 ≤ x → x < 11371169 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11256827 11371169 268 4096
    (let data : ℕ := 0x808482807b8485866c858681788184858379837b84847f7e8660857a82868584818382728685847b867c867f7d8584838280818586767b86817c808586757c817883847f7e837e85847a7885868181857a7b82787d76868283848181827d847b8286797e867e827d7c7883827e80796981848180858075677e77797d8169818581867c78847e7a7b768679868476837980828085777b827d8278868580847e7c807b7e817c837375808485867b85867f8085848081858474858378828381817f75847781827d7984847d7e7f787a847e738183857d8182808173807681838485807e7b847b7e8485667b846e816d867f868485838184768685847a7e816d837c86847b85808284807c848679838286827b7e8477827b805e867e798082837b7b847981847b508485837f807f8474817f7d828181668682867f7784857d7c787e8486797d7f7d85847b7b7a82817d7e8584866c7f8186857a787e847f7d795a8682837c807c838584777885748467848177828171856f817e838172848586858480847e82817e84788681817e7e856b85808281818481748577847b8280858484847d856686828183797e848486828685818384847b84817f81837c83827d84757b85
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11256827).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_26 :
    ∀ x : ℕ, 11371169 ≤ x → x < 11485739 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11371169 11485739 268 4096
    (let data : ℕ := 0x8381856f7e867f7a8580788485867e827d82817e8184778184817c748184827883857a7b816f8482847a818281838184798082868284867c74817b857a85867984868584777c8379787b84868281808586828384857d827586827e86857d8577828186857d817b85847e867086817e827283798684847f7b7e8679867e8482817d8286798384737e728486818581835e808586827e7781848185808584866c7f8679777e7c848180828378848484797a827a7b7f867f80647e81697d847579847d84827e7e7e817e72817d847c86727e7f7b637b80848280706e847f77817f7e8183828075818286737a858381787383857d708670808185847e867e827d847c81837e7f837e7e8284847d8172826c80818283827e86797e868281818384817b797e83857d828484846f807c7e8684817c7a7e8484857a7c838584837c86846982818384827d6f7e7e7f837e7e84827d8580827e81818486847b8286787f7e7a8586727582847e84846f84807c7184858685808286817c84867f84848681847b827a857a858480848571856e82837386757585847182868281867581798385817d856c868586728185787d7c6c7e7584788480858681828484847e86858084788284
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11371169).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_27 :
    ∀ x : ℕ, 11485739 ≤ x → x < 11600131 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11485739 11600131 268 4096
    (let data : ℕ := 0x817f8183856c818684818281847d7884847b857d73808485747c597983828186847e8178827d817c837c8085817e7e867386847e78847983858379818472777f757d857d85868485804e847c77848574857e817e837e84857a7b7f757485836c7e7f847a818178857b7a7f80818584867e857e867b8482847d858381828382777885848382836c857d848485837f817b7a8584837686847c7a826e8286827b7a8584837f7d7e847b757f7b847e7e8684858184868283818283828186827d7e8182837c80847b7686697b8286828681828481837b7b8479867e7c7a7b6c847f83828685847e8084737a69857a76867c7e7283857d8284868484847e7f808182868286827e8679867f7d7c7d827e838584807882817586827e86818481827d82867b8185848382867b7f867f847d82848684828483817e5b8681827880847e7f847d7f81836f7684716a86827a847f7d73838172847c836c7e7b858471847f81866f7e82838577827a7c7e8681857584817e83858676867c8180817282868586788583647a7f8085817b868584746c7e738381827e808176866d83797181827b6c848681827e8681828382868584847e8480848580817b7b84857d8275846f7a668581
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11485739).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_28 :
    ∀ x : ℕ, 11600131 ≤ x → x < 11715163 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11600131 11715163 268 4096
    (let data : ℕ := 0x85817d8584777e7b7e827a7c86817e81768685807c777e858381827b8484868484847b85847e847d847b67728486828486857d858679867e84847c868584848381797779808284846f867e84847e817f868286847e76867f8385867f7b80857d847882808182747e7c83738681756d8682838485848685837e8184786d838286857a8181827e8484837f7a7884857d6f7f8681827785868584837c7e867e847b7b827e818684817e817e828684818583847c7e6284857482807b8584868184846f817e848584807c84747c8385866c857e7e7a797e8079867e7f84807c78807f8382817e84758382847b7d8280847f7b807f807386857a85847e81838176818381827275847e838283857485848684848485848684828483848185848385837e85847a85807e818176866c7f838286858085847d84858178817485697e7a78858684828085758483787b648685867e827b83856f727b818385818486817e737a78848577818484828481817d84857884777e8274817e826e707e867f81838281847785787e83857e777b768684857e837e817c838178797e817e848481848685848382818084857a8286847c86847b73818381827d8572867e857e867f7b7d847881
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11600131).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_29 :
    ∀ x : ℕ, 11715163 ≤ x → x < 11829401 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11715163 11829401 268 4096
    (let data : ℕ := 0x8685847b7b8675737b7a7c848181838286787f758486848478847b7b7c7e7a7f817278837f848483818272778581807e7986798682727e8685867e817e847e7e7e857e80767d8286737d817e82818675857d828085838181827d7e78817e847c868481786d788381827a818286798385817b847a827d82867f867980738661807b848479867b857a847c86737e837c817d84827e8483787f867e827a826980828483798681847c86857d7b7c787b84717f787b81865e808485808286798376838184817c7e868481847b797d826e82838584848382817a82808586817e7e82847e837b82787482817e867e82847d85777b7f7d8578847b758370865e78846e75757c74858084827d847c8486857e86797e6c7e747e847f7e86827e7a828084847c838181857b817d7b858381827e7e84846986847585788181867e848275808280827785867e7f838482868182848183848280827a75817f84847b837e818485778586857e7d8184857d82838283827d7e7b8467867e84847f86847c8684707a7e85838281817a85807c7e86826f7b81837f66837c807b6f797d858183727e7c5a7a738678827e86847f8084847e8178818185867986817f7a7384867c7a7b85847d
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11715163).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_30 :
    ∀ x : ℕ, 11829401 ≤ x → x < 11943907 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11829401 11943907 268 4096
    (let data : ℕ := 0x848586817f81818367807c78868185808185807c697e7e808478817e7e76817b8679717f847e847d857a7c837f8486848572757883817b7b7b817b827d816a868575818486767d847e8284846e857e7a727c867b817b8284868475847e84827184847c86857872807f78868286847e827d78817c758685847d8583727f837f7e7886767d8583857e8678846f817b8284867f8483787e857d858484807f808485748481797d85868485848384827e8183827e807e81856e8280848485867c818372847b856c7e716c7c8186847b79867e846781848679868482717e7e7f7a857a827d81817b78827d787c8385847b837e738484834f867e7e817977858382868284867f848081827b787e817e7d7c837f8483817b82818384857a7b847986847e847f7485817e86787e81827e846e857a857d8182837e857a82868481857a828184867b84858381847b7b7b847f848681857b848181747b7f7886817861817e74856e82866f788286848286737d82847d768684818484767a7b847b847f7782818483818286847f83727f8385866f847f7a7c836d868284868485817b8186848581837c7d7f7b6c867c6e828183828678848584838583857e7d847c81848685848385
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11829401).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_31 :
    ∀ x : ℕ, 11943907 ≤ x → x < 12058621 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 11943907 12058621 268 4096
    (let data : ℕ := 0x6f7b857d7386818484857a85818681857b838583848286857580847b857d8485868571857e7d7b8485837c848078827e84847e7e86817585847e8685837c837e7b827e86857b817d7f8385868284868482867e85847d7c808472848485818186857d827a847c837e857e868485868578807c7d7f8186798484848078827d6a847b86827e817e7e8184867e818583847885786e798681757e7c7d7281827e868584718584847d84817f81867f807084838485846c848682816f8184867386816f7f7d7c77798381697e8583767d7e81827e7d797e7d858480848185847e8685837f847d79848682807f72848484867c848682817181818283828678847f7d7e818581838280816985758486817983858082867282727e6f867f848085866c8181737283847c8183858483847b8182867e858078847f7e7781847f8483857a81768366847f807e7386768084817c8385787b867c7581866f8182866a8481808580818569848384847b7c8385817d7986857d8584867c8385517884817281838286797d84847b8482808485868584808586817881847981867986827a84847b8275808284627b8584807e827e8180825f78858075788473847880757b7f7d857e7a7b84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 11943907).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_32 :
    ∀ x : ℕ, 12058621 ≤ x → x < 12173087 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12058621 12173087 268 4096
    (let data : ℕ := 0x7a7e817b7f6c8082867875828385848681847b8485837e82847a7e7f7a817e7c867f7d72828679817e8462758185847e86728485848685788085847b8481808476847e7d827b868586817c808284837e7b857d7c837c838577828373817e7d7f867c867f778281837285818186828084757b85846f868284838185847b7e868485837f807e8280828085868482807686857d7984818073837f867e827b747e8482838484857880797d81797e7d857d82777882847e86857a81797d81817e7e81847b7f847484847083858684728185777b7f748586857a7b8473807686827e68787e8484857869868584867f847d85816c7581818483817c756b8580758482837f7d7c867c83847f7b6b85848483857e868277828477788185847d767d788182788084787c6b827d856984817d8584818486857e7e867e85837f7d7083787f867e857a857881757e7d84858081857d7f7e848484838286817f84848184868280676c7d81856e6d817e83817b7885638384827e81757d78727c808185847e7a7983818184857d7f867c7a817e81828481837f7e818384817e7c7e7b7e8681858478837f847a816a7d85848183818185808184818185807c83817e7f7a798676868286
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12058621).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_33 :
    ∀ x : ℕ, 12173087 ≤ x → x < 12287801 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12173087 12287801 268 4096
    (let data : ℕ := 0x848480817e817e8572848085847e86847882867879807f77848581838482867e847e8284867374788578727e6e82837e857e74817c838584818684856b828684817c86827b807c848375858081847c78867086847f7e8184748485867e7f7b7a827a857d7b7f8085867b847f867e8583827782847b807c807b7b7f7d85848681848586857b866f8485867e798682748179686f797d7c77818586818275867e7b7e7e8281838478798684857e837e7684867b85848382848183847e7e817e8584787d857e8477818481827e756e85787a847c8184867e7c868283817b8484787e818184857d7f81807b7c8084857e687083827d847984847880857d7f84847d858381847e7f84818484837f7886608586757e78818283857e818379847e83857e83817f86858081828184807e8580828480847f837c7e728381858483818584817e807b7f8384857a8584807c8480848179838476847d847986857b7785808182837c7b6f848682726e7c8478807675848186768183858382806a7580827e7b8384817e756984857e86848578838185867e758584848682838583788184857a827e81837b8485728069707574827a737d7681838575867e8182867e858481847d8485
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12173087).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_34 :
    ∀ x : ℕ, 12287801 ≤ x → x < 12402259 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12287801 12402259 268 4096
    (let data : ℕ := 0x7c86768084737b847778857d84857e848681847b7384846e857886737e8478847b8481867f7d7b7e848185838185867c777b8586828085837980788485838182836f827778858081827e8483818581818481807371857a85777e797d7e816d7d79867e857d7885867c81807b7c848184847580787f86817e818478817f81837c80847e817c867f778485868485837e818284867b8271728280847e8586827a857e847d7f80828484866d7e77857d817c7e7b8085847d7c86798681857b848678817e8283826e85837c848682807f7d7e78857a7b84828183857d7e6d7e6c7a85838286797a7f808181848179867378817e7484858685848385847b7a8586847e8584817d85846c7e8684827b8082757d848580818182757d698584847b84848084858081817f6e827b83855a84777f867e8584847b86817f7a7983797583828685787a7b85818372827a857d7b7b8284806a868463818178828075847b7e81788580848586708684858682808586828075768475837c71697380857a847f868281837f867c86797d848583727e82747881828385867e81856e8286858084828082787d857e8085866f7c868284867e81858486848583727c847b7479866375858382
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12287801).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_35 :
    ∀ x : ℕ, 12402259 ≤ x → x < 12516431 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12402259 12516431 268 4096
    (let data : ℕ := 0x83727f8484867e7c84817e867c84868580827d827584777f847a7b84827b7a7e76817b8172817b8678828684826e758586858379837c83827b81807578827d85816e7e82807e858381858186847b7e6f847f7d638182848382687c81837875857d7f7283817e8185717c817e868482788186827283847b7e7c86858483708685808485847e848679757e8685867c848084856384868485788381827a7f84817a846f84828181867884818184857e84867c837c836f85607e8475807f81846c8670838577858480767e8682867b8182838584818085818084787b7f8681797e867e727e857a81828477648675847981838485838286797e757e847b77827e7e817e74847585847b847e68828382807585657e708478837c867f7b78847a70867e817e817e7284738682817283817f7b71768478807f80817e82818379867e827886708682717e847b82867e75827d768478807972817a6d837b7f7e80848485867981818682847781858084856f8682726086847e8485808184817581818185807f7b817e868278837f8183817e8476867c867e787f818183857e867e8485837e857a85837e8586738483817c7e717f83848481828475837282837e7e828685837f86
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12402259).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_36 :
    ∀ x : ℕ, 12516431 ≤ x → x < 12630743 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12516431 12630743 268 4096
    (let data : ℕ := 0x80818182847a85867b798381737e8078857b867e827d8175827e847e84866d838584807f837876847a828084788581867e7986858384828082868284867e8181847e8581846c8352867c816b7e857e837f7e867b727c847a788581868185818681827a8580858381847f8480857d85848084787f8477817e82837e827d7b827a858661837c83858685817d7c84867e818181756f8178857e74856c7a7074816a868283846f84817b7e81826c81818381758281838578867b818283857d7e7b8280818575867f86827e7a8284866d837e857e83856f837e8583828382868584777e7e7f716973816e858082818070807b857e6f727b7d7e828477737e778286737a7c7878837c868485637d7b847f867c84788084857181817e827d816a867c847d7e5883857e83858085847d847e7f7d7c7d82867e858382847d8583817983848485846c7d84817e82818486817f84808563847d82838584807e8584868182838485788481867c6b697c7e83818569847e808184818283767d85867b7f81836982867e857b7584838581837f86828684728584867f8685847d817977827d847f8373847b86827d6f7f8484777f84848082808586828084846a848375847984868281
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12516431).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_37 :
    ∀ x : ℕ, 12630743 ≤ x → x < 12745483 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12630743 12745483 268 4096
    (let data : ℕ := 0x85807e85807f7e86858480847b8586847b848286847f7d848184728286848281787e86828084817f846f7e867e7e707e867678847d84857578817d827a857d7c807c81867b847b81858372738381827b81867f6e82817e8082837c838283827b84867e7f837e828672827b8685837c848079847b817e867f837f8474828186827a85777f8382867e8485818085807e828085846e82847e6972777c84788082837f817b7d855775867e818286856e7f7e8477727e85807b7c8373778284817e8184868283827d7f7d7b84858480648682777e7e857d7585868485837f7a788283727f80847b6682807e82817e7e7d7c818480847b8284868481817878847f8486847c808586818485817e848172817e847785758681857880818485788480827e8684827b7a858078847e7080757c8085718485868284817e7e86857b807384807c7d6a83857a7e8280798181837f7785787d7f72817185848084857e818382817d7e8182837c7a8478857782838272868281847d64788682818481867f78838284837983848478857e8480757c81866c848586828385837b8584848684827a7b847e7584827b847a85838485867f7e8484817d7f84847b848385837e85867f868281
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12630743).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_38 :
    ∀ x : ℕ, 12745483 ≤ x → x < 12859697 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12745483 12859697 268 4096
    (let data : ℕ := 0x847d7f8673867f7d7b856b8586857d857b84807e85847e8181868482868283787b7f7e7d827a697b82868286847f71847e8281848679837678748283857a827781848181847b82818486827e866f818484847b7e848586827d82807c7b80858486827e7d757b847b8584758379838284837e82837b7e7b677a828378847c7d857e86857b8180737d7380728482816f8684857e818480847c74828181847a85776f84787f7b7e86707e848379867f807f818076817e847e8667866f7885867b847b8284847e86697b857d81817c7d757e857e807e7c8483767a7585788084847e6d808583786f857e7286857d8478857d85788685868281698679748286797b807c8183798183857a7f8085846371857584816b8185838481608467757d79847d817c8382837f8384817b8580847f8081817c7e836d8685807e6a81868485867b8586857d768477827d7b7e7f86856b857a7e827d826b85847b7a8485838184798685847e787b7e8682838286847386857d7b85837c7e868484847383847e727e827a84858075847f83857e807978727a857d85867e82867b858082817e7481757369867e858382838583817f84718586798685847e818483817b8580847f7d7e7980
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12745483).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_39 :
    ∀ x : ℕ, 12859697 ≤ x → x < 12974341 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12859697 12974341 268 4096
    (let data : ℕ := 0x818284867e817f848069847f777983787875847c837e847e7e78828684857580818283797e6b8284818684856f7d7386827e867b8586828474847b7f84817e838584847e86847e84857880828684857e868586856e8481758581848183828084857d7e848485758375827b78847d7f7e837284827a797d73848484868473847a827e867c747b828486827e8075697c837e7f7a827d827d81737d81827e867e7e828084817e7c8682807c7b7e7e818385837e828186827d828478837f80848586737d788181827b78757e868586857a82777e81847069847e84848070838482847b807c72837c727e867e847b7e81817f7d856285868575808584847e8684767d82848385867f8385816284846c82808575847a738184847d79728384817b7885848483848586818485838286847c8184817d82818480818482777f7d8281868182838485788363787f7a788284818673788384847f7e8685757b84867e85837e857e8682748475767a73837e7c8481837b78818482868182718584847e75818186857a7b7386858477788185807e7e826e81858382867e848185838185868574817e82867f8181837980826f7878867884827d85838485817a857d7e8473867e8584
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12859697).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_40 :
    ∀ x : ℕ, 12974341 ≤ x → x < 13088767 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 12974341 13088767 268 4096
    (let data : ℕ := 0x827b8685847d78758583738685867c8685868286668586787f838572837e85787184847b857a6c848584848184847e8480827e697e86827e7a7b8286857b867e85787e808584846e7885807f848381787e73867e788281867e818286846f8269868584817e838176787e787a78848586857a81797e84847d85837c83817e7f6882867f8480856f8382846f867b84858084857d79838182777c74847f8372846d7d827a78857e837885867e73848079817a857e8084827b7d857b7e86817b8581848682757a857584817e8682867f787478817b857d827a8580847c7886847f7574857d707b86857d857e8684817c84817b7b7b7d8274858483857d73868283828684826f847e7a72858382688485807f838485747b858685837e82748275807584857e68847b7f807f866f82807e787f78808485867b858471848482848684858678857b868280788586847c847b84847e7e818481867f867b787983858483847e817b857481787585846e817882867e8584807975868181857b787883857e817d8584847e6c8684857d79868482807675807c77787e738385778476837e7381816e798682848385818486828685867b7f808482727884787d857d79808584837c83
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 12974341).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_41 :
    ∀ x : ℕ, 13088767 ≤ x → x < 13203251 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13088767 13203251 268 4096
    (let data : ℕ := 0x867b857a827a7885788685847d81828678858174857e8684817b847e858481807e8286858177797e846e828384816d8481868482808482847880827880828685777b7f86828477858084827b867c868464867f818684857d7c83827577728185867c7883797d7585867e82757b807582847e7d8184857b8186818284867e8583847c6c8384727e7f80858184817775817e697e85837e7c8384847c7a828183857878866c817683738675787e738186828486817c837f7d858180857a7f8085837981818480847f848384797883858084757e8286857e8184787784857e7e71798682747b7f72838283848581817d708685848670867e7881817f80817b8583857e7d82866f8284848483827d8583768081857b847e7a8476806a8382867e827b8184867584857a82837c75838586848584817d7f84807684847a857e84867c7785817d7b7e817e7f8163757b847d8479847d81817c808286817f7d84858681547e8482728682837c8678828486728476848184807386857d857481847f74817b8286828679778484707e807e7c8685867b827b806a7e7d8583857d7f6f6c7e83817b8580848586858681817e7f818382806a7d638485847b83857a7885807c81837e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13088767).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_42 :
    ∀ x : ℕ, 13203251 ≤ x → x < 13317793 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13203251 13317793 268 4096
    (let data : ℕ := 0x7885777c698684857d8577818470847d857a73817e7b7e81807b8485688284777c7e847b7d7f77817f7a7b8482848084767d8586828184807c7d7f807e6f828682777b8485687e7f7a8280827b847b8168848479838283817c8684828184847d7e7e857b71847683817e81828685807e7e81857e86827d7b6d7e86858078847f837f7e77848571827d7f8084847b7e79777284767a856f818085867f808577817c847e7b7a85848484867f847a8583828678857d73817881867e7e858486847f84817485837f7182867086828678848283788286858081798484808569848480758182777f7b83847f7b757a82817d7f788084847882838176807f84808485728082837c807684817e84847e7a7b81817c8081857d85818385867e7f77817f8081757e768684827481817e8278868484828486796c84727e86826e8185847d7986848584867f8679778286818586768477737e8678848485867c7a828480827a84818283818484858084846c7c7e867b85817175817c8384828685837e827e807285818684858685847e86847c7a817b848274847b8584808286846f7885848483827e778179838184828183857e7e757d85777c8180847e7f817d797d848578847e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13203251).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_43 :
    ∀ x : ℕ, 13317793 ≤ x → x < 13432633 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13317793 13432633 268 4096
    (let data : ℕ := 0x7b8584868584808476718586857d7f75866f82837f8082868580828480787f84867e828684757b8583857e8381846985728381847e7584857a7b7984868580847e7e81787f867c86767d8586848184848580788482867885848679838583828682787d84647b7a827a847e817b737a827e8186817975847a7e828483847c7d81795d847e807c8082816e8283827d848580817e84857586857e8685847e778485837384817d858483858684827d7c698486817e857d70817e86787f7181797a856f8682867f83848485807f848684787f847e86857e86848583818481787f867b7e798382818375847c7e81866985847d84828070637d81847c7e86818485748281837e8286848181847f7e8685868584837380828481838182807b85868481827884807f81818682846c7e8385807f838473817e8679847a857e60867f7a66827e81818480817582867e79848382868580796c84658281838584848486828684727e79777e7b828484837f6c83828186827b7b8486857d7f7883847f74827286848181847c808586857d848584838284847e72817d847b78827e807f808280847b857d8484858679668477817e7f6c84818382847e86858081858483788475848181
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13317793).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_44 :
    ∀ x : ℕ, 13432633 ≤ x → x < 13546961 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13432633 13546961 268 4096
    (let data : ℕ := 0x7d7983857d7f848085838583847b82847d6d8382867b7e7f6c8682837c7d85867b847e8185747e7b82837f86816d6e857a847984747e818281847e847e867974788575838485845a80857e86817b6c7f847b777e847f7e807980827884808481827a8173837c727a7285808485807f667d827a85837e818485758484867884817b858681797e867e84848583818280858684818481827e8679817d85787e847d8284837f86787e7c867386848580677e807f867e82868484827a7e7281848178828186848584777e82867e7e827583848577757e7c818684856b7c7e83816a7b866f73848181847d817c84867e848586857e8385837e8182848685747f7b81808182807b816780856e81857a85717e7b8581807960817e7e847577818586788584818666828084788173848484838577847e7585867b787f8684858184867c7b8681816081847c847a737472857a84828684827d81817e85837f868584868478858382697b7a7e697b848586848283858684678486578482807f837386847e827b7d847c867f8484818685756f83857a7e7f7d826c7281847a7f86827e867e8584817e8385867b5e838572848084858384856f80858484816f867e85808484828186
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13432633).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_45 :
    ∀ x : ℕ, 13546961 ≤ x → x < 13661783 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13546961 13661783 268 4096
    (let data : ℕ := 0x83787c78837f8484837b7e817e8580858184816b8185788486828675857b7d85847d8485867e817e7f7e6579867b827d827878837f848481868586857e84777c867b858682847b71858385807f6980818584807f86828685867b8284806f827d75857584837f71817b8479848183847f7e84807f7e7a857e867f867e8280848182868484828486847f8486847f7a8578847e7b7d757f847e847d675d8684858382848075857e818385787d847e78847983797d857a858484747c7e81748283828381857e84777e848580848586847b7b856e7e7c8486767e867f7e81838583738681847b7885807e81797286857b8481817e727e81868586857d7579867e75857b84787b8385807c8186857d8586827e81848085847d857d707884867e828085818184818682817d848584807b8185847d827e8186848485817e8678677b8180798183828486857a857a85848084857a8286847f8483847e79867e7c84847e727a7c84847b7a797e7e84847d7e857e818381667f8478837f7e81747e7b7e81788481827d82817e7e83827a827d798667867b858084788185807c837f837978817884848081857e84867c867e84857d787c62826c848183768381847b848584788082
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13546961).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_46 :
    ∀ x : ℕ, 13661783 ≤ x → x < 13776481 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13661783 13776481 268 4096
    (let data : ℕ := 0x7e7e81858076817b7d7c817e83847870867c7e8475847e8682837b78827d7e8584838286788583847b8485837e84847c847a7582867c7a787c78758672848280828673837e85808575808484846a818186858082867f8384857a857d847b8181848584807f8181847d847f7e75837e817e8182867f867f81817e7b717c838485868583847c81867686818178758583817582727a66827e867b84846d86847c8684818170868185757e84868281848676787586817e8485867b768486728274857a828684817b756985838178827b81747b8185777e817371858484867f7b8486857d7b7c7e7785847d8184847f8385868581838584868584867e8583827d7584696f797d7b8283818485837f81838484816d83827e807e8482817e847e848685847d857e778581776f7e84848583827e838581838184828078857d76868481827e806f81857a858672827a8182837f6282787d8586828085867f83858180857e7b7d828486828469868184846685808583816d83817b7b81828486848485867e7f7d79847d82847d848584806f8184854e777b84827b847e8084858682838275868184856b857a81857e7d848179786c8477828184867e7f83797e7d857884847d82
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13661783).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_47 :
    ∀ x : ℕ, 13776481 ≤ x → x < 13891327 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13776481 13891327 268 4096
    (let data : ℕ := 0x7b8484858075857e7e817d817e7c86788485718280817b84858682868478848478857b8180847e787686857d7c81838578786b7c8676867e7f847d8580737d827a73848679807f6c847e84848670818082837c836f858486828670838281868184827e807e856c80797e71797d858486817e7e857b867e828484838583827e758483857e818481867384717c808485808178767b7d7e857e7d82867e817e848584848085868482807f808280817c8385837e858084797e7e868583827a82867e8485777e857e86848586847c7785757b7b8385807f7d827a7b82757e808478858481787d81787c7e7d848578787d7983817b827e8484748182628286827d82818486798084817e7f7a7c8385837e857e777e7c7e86828474848280847074818571787f7e84847880847e7f8484868485846e82847d84818484847b84857d858685848382807581787c8184807f816384867884857e868286847b85847b7a8584838185847e6581827e8186857d827b7a84847b6c8584807e7b7f7d827b7e867e82867f8385837c83818485868485846f868182837c83828684818286797d7c867b857e7e7d817e85867681868284867b828378817f83848481848269866c7f7d6c7e
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13776481).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_48 :
    ∀ x : ℕ, 13891327 ≤ x → x < 14006263 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 13891327 14006263 268 4096
    (let data : ℕ := 0x85777981808577857e727d798481747f848679807b7b7f7d8185837e7e728583847f7d787e7e857d84828384847b6f848172697f8681848286798483848185787e7d7e6f788578867e84858477828684857e717e817e817977797e8385867e8485837e858180827d827d7f8085756b8586827d81758484828184818172757482808185818376838182847d847f868476837e81858085847a82848384858681828684698184858678798379867e85868577798682688482867b7f80827d857d7c8370807c86847f838182838286798684827b84817886847c6e8185847d85848084828486848280847c83827d788479847a84857d848580858682807b81847980828685817886848479748574758586797d81737d85867e828081858079687f778578807b81848278817e7d818185867c848082777f7d828384848583847c71848181827b8082848679807e7c777e7c7b8483758583858085837e847f807e827e86848173807b7f8384858685847e867e8275808284847e86828384857a81817881848580817e828685808179847e7a7b7c808485818675858486767e8382868484787f7e807e82837f747f7a7f808581868482807983817b67808184858370848483
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 13891327).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_49 :
    ∀ x : ℕ, 14006263 ≤ x → x < 14120747 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14006263 14120747 268 4096
    (let data : ℕ := 0x7b86857880847b827a817e8584847e7a827a84856f837e73867e858376848075828375847e827b8184787d76837881758580858486856f83857e7e807f7e866c82807f7a827d858085777f8381858384828483817e82777f86847582807b8484767a76847e81847e84807585777b8586857e8676847e86847c7782807684817d78858474817c8175777e857e84807c837f807f7d7f7e84847a81846c84856b847f83786d86828471727986787b82847d858682867e85837f8082867f86697e85837e7e857779867e82847a8485837f787a857d8485847e7a7b7581767a7c757b84867c867083788584848084857d848581867f847b867c6b7686847b8481797e867c81848382697d8565698182727a7e8584848082868583847c838566807f867b7f787d7e847f867e7e848580828486827b83817b827b74858382818084827b7d8583857a81827d6d7184737578867e7e7f84868484827a7c8684827d787e81827e84847d81828180858183817e82867f868286857d85867680847f7b86827b7a7e7c838485807f7b7280846685788481838584787e81607d817e828685837f81868185778280857a85807e817f8081858679868583798183798681817b85836f84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14006263).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_50 :
    ∀ x : ℕ, 14120747 ≤ x → x < 14235163 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14120747 14235163 268 4096
    (let data : ℕ := 0x828384848283817e82817d7b8578867b857e717b857a847f86787f756b8272867f74817c868485847e788084848586827e867e846f827d7974815b84787d858682807e7e82867c838478857a7b847c81838272867686857d8584788085847d848479868580757f6c80848584808185837e7b7b85868580828684818185867e857d8277856e70848181717f7d7b8482748185866c8581818376837e8580817b7f8186857d818173846e817e8271797e7281867e6f817c80828685847883828483798385867e7e857e848070848078848581807f7d81818586857a79818384798184817581748280817f867585867f808575837375847b868182838584817e72868581748284847d85807f808583797a845b71646e7581767b8081706e857d848574817f86755a7c817a8586846f697b73847a84858480847b858084858685847a7b857d827b7d7e79808478858486827781827e7d81848286848586828477847b828480738670816e82837980848584817886848584807c80847b857784828684847e7e85838275867e7882807e78817f7a826f868586856e8481848581848682867f868182808586798480817582867e857d857781828481868182847e8180847b76
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14120747).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_51 :
    ∀ x : ℕ, 14235163 ≤ x → x < 14349563 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14235163 14349563 268 4096
    (let data : ℕ := 0x848681857b83857d76807c836474857d857d856f8681847b858471817b8584787e84867b7975847e838184857e86848286818286858676847e777c6585837974858180827283857d7e82817a76868482808581817a66788584847b7a82868185807c7a8584837f7e8682837c83827d78847b827e808577816d7e57847e838583827e7d7e7282818480847b7e7e82847e8673747e7e84858681797e7884846f7b7d84857e8385837b737580757b79816984837f84867884857e867f8186848181828385807b72857b6b6984847b7f7779868475828084857b816e7e8284818373807e78787b8584848183797d707185867b817c84818384797e837885848082868280827a798385838284866f8586846c7f7d817e6d7e8186797d81797e78807e78827d7e7b708384798478847a82867e788584867f807879787b7a85837c83847f8474848283848185837986827283848185848684847f7d7e84707481857d7e697c847e847b7a7f8384858181867f83857a8485848481867585837f8181867b8185848385847a85867e816c7f807f86828373867e7b7b858478817e817e8474828679837981838578868586828684788586847c867b848485758681857b84818672
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14235163).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_52 :
    ∀ x : ℕ, 14349563 ≤ x → x < 14464117 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14349563 14464117 268 4096
    (let data : ℕ := 0x847f7b8379807977858081787f867c7a7e857d8467818486797784817b827d8284867e8584747384837f7d85867686827e7d858373807879786e847f7176837c84867278827784817e5d7f868179837e7f8480847885847d73867e82817e8385848475748181827d847c8186827e847a7f688482817e8082818483856f807f71848584867c80848586817c84838185847b787a7381847d7f6f84717f847a7e7c867f84837f847e7886858681827a7b7c837f8480767e7e847e847a7e79817e86848577707179848480737b787e8378678685867c78838184858682848681857580858684858384817b8584808478797776867c7e6f86737d7e7f847b7a767d84857d7f807882848672767d848284808581867e7c7e83857d7c848186847c848681848485848481867b858685868583708685787b787880827d817b858685818075857e7a84787e81857a787f8385818483787b828682757d7e8583856c7d8485807e8182847a7b8286797b8675818485868580848586738084847b6984857e8484837983787f80847f77817f6c71857586858384858684827e778184817b788482868281848186848578847b8483858685867e858486857580857b74787b8581837f
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14349563).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_53 :
    ∀ x : ℕ, 14464117 ≤ x → x < 14578931 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14464117 14578931 268 4096
    (let data : ℕ := 0x848183827a7b8485817178856e82867e847b827d8581808484728484708678847b827d8284847e868586817e7e7f838278838583847b81647178758572838484607b8485847a8584808485867b84827e7d727c8670868482868584867e857e84848382866f7585817d788283847f75838485807c83847c817e83847585838185867986857e6b757b788584847a85758385836c8584807c727d817e7e7b7e8485838182847d857e8684847f83826981818484847d79848486818284867e8280797e7e7a857d846f7e857d85848085838184846a78838181858084858679868280857a8281868185867b847e827b6e8281807c8381858084847b85777c8682787e777f8381858381857a85847e866a818372827d7885867980757b7e857d7f837f808584848477798373868286818284867e857d8260847d827d7585728682848673777c808482848184818382807f7b867f81817e7d8185867e818580847e826f817e868182848385838584837579728085777e8284817d7282867384867c7d7e8484858685848382817b838283737e807f8483818473837f847e71848470807e84857e868485817481848283858478778173847d7582848372858085838584807f65
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14464117).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_54 :
    ∀ x : ℕ, 14578931 ≤ x → x < 14693647 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14578931 14693647 268 4096
    (let data : ℕ := 0x84827b86817c7e86857a7b7f848679838584817b7d8479778178847f8078847e787f7d85868280637c837e8485818681797a82867b7581847c7e7d7c807f7d7c817b867980827775767a7c84807e82867f84807b8284867e82868580827b7d84857481787f7a6c84848181767b8682846f86817f807e788281866c857a817b828382837c777e8485838286817e81857b868482838586827d787b817e82777b7380858679728481817b818382847d796e7f867e817e847e7986827e636f8186767b867e7f84848183856c867684867081837b84787c8186858484837b82817d79747c83858382868274737e7e757d858682807686697e857d7e7e8485807f6b847b8584808584818679868485867b858484848183858384708379868485727e8385836478867e847f7d85818684847f83817e857e74768178847e86818185868584867e8583758473718484858379817d848484857884808275807e75817e85788381847f7b807f847583858385848084827b8480847b7986848283858180768382818682847b84818478867e8286817c7e84808482867e81817e7c818478818480828682808584847b847578727a8182837b84817e847f7e71828379848085838281
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14578931).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_55 :
    ∀ x : ℕ, 14693647 ≤ x → x < 14808569 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14693647 14808569 268 4096
    (let data : ℕ := 0x83847384807b82847e7e837575858483848479808482867b7b847e82757d7c7e8084847870817e86847f84837c7e75838283817e85808280816f7f72867e856f638483857a817e847f867e85758376867e7e7e82807f816e7c8184867f7782727d84848581838178828385868581778173848672847b828486817f7e8682867f8084857d8185817e7b847d82868184847f837f848085868584868185818684858376716c7e85847e848378848286857d7885847e86857b84847b868278867f75848070868182758673817e86828085867b82847e83857d7e82847b7a81856c7d8577857d7f7e7a85847d82808184817f806a81868481798174857e817a817c8483847686727f847d8586857d847b7686827d6d7e7d858483848284697d858481847b83857e84867e82848084847e7f7a7e767a78857d7f807f757d827d847c84818684828681827a827a7b82847e8682808578847b78788673837c80857e8384848584778286857d82847e837b787e8286858685807b84827d7885847b8382787d737e7d7c6e857e86827e847a7b84847e72827482867e827b8685847b867c8682848372858486827d7f867e85867e84737d84858081858483848286767d7b847e75
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14693647).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_56 :
    ∀ x : ℕ, 14808569 ≤ x → x < 14922673 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14808569 14922673 268 4096
    (let data : ℕ := 0x847e858678797a8182727785867680828183757b857866818085808182848184847d78858685847d7b7986846a807c807b7f848382817b8480828679867e8586847c7e867282837c697d6c78858471817e7c847e8078827a85868284817e7b84837c726f817e818682808269728184818085848078847f78817d81827e7e7b75838586828486847c867f86858384846f787972847b7d7884827d8584696e857e727e83817b7f7e84837e766f836a80817b828685848681857a857d72857a817986787081865e7e81808484827d6f82818684847e757f848682817d756d77857d8581838484826f6983857e74817f81807e8179837b827a7b7f7d85747f81818685847a78857d84797b838575806985867b85807e7e817b7e7c74848280828480727f7b8486758586848583797d79847e7481828685808281807c868482868283786786848583828684767d857d858480848281867e85837f7d85867b7c7e7b7e8384858480828084786c7e85837981747e78857d7e797d8586847e7f847286827e816e7f808284867c80848482815f8476787d7c83826f867f847884868283798685847e8081828480847e8485847b84808574767e7d788485747e8484857a6c8572
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14808569).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_57 :
    ∀ x : ℕ, 14922673 ≤ x → x < 15037021 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 14922673 15037021 268 4096
    (let data : ℕ := 0x7282848681827884837b828685848481848685847d8281868586828382818385726e795f8472858483788584867e7084837b7c7e8180767d847c8684827d8584867b7f7d79847e867f83818583818580827e8684847083827d817e85866c828480818182847a85807086828381857a6f82817b7e817e8480827785867c817e86768484748482807c817d7f847e867b7b81828384857e7e867c7886858478838482848081857d827e868584838482807086827d856e7f6f84807084838586848283767d828183797b8384858184837f806c81787f80517e857e868280767d81857a847e85837c84847e8678846f8181787e7975848385848681828378818185807c848181847b7e86847c8378728472738084827e847a82838482847d7c84867e767a7684867c867e84786c8185816f8484867884817e697f8072797d8586847977817f6b828085868485807c7b74827a76788385788486708685847e788480827d82817878867c847d8286827a7b84846c847f808280817c7d817f7883728583828484807b7077827d7b7975847a76808485717c848678608584807e73837b796e8286847c86847e8577857d817882807f83857e7e5a80827e80847e8478857d8478
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 14922673).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_58 :
    ∀ x : ℕ, 15037021 ≤ x → x < 15151117 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15037021 15151117 268 4096
    (let data : ℕ := 0x856b817981867f8678796e8286787b847b7e84768174797e867e82808185868181797283737e6c847b7b80787e7c6e82818379868185867684868286858685847e8682868485867885867e84788586817e817e85756c8486847b758560867f8484837f838286847e846f847f84748281807e817b7c7e81716f84857e77817f7883788286857d847e7c83828180737a817e85807f848682837c847a8572837b84858184807e81786c8181847684848373698486827d697c84848382777e7f8673787883858174787986818284866d7b7a858168728482866a7e868169727f7e788183828672797e81866d7e7a828480737d7f837e7e828174827d7c7d85788085688485848385837e7c727886847882816882807f78847e81838275838485838172857584818685788081858081848272838283826c847a847e84858480858372827d8185867c8685847884867f7a857a797d817e668586827d7f867c80828673818381817f69698385838181798382836783858384738484867c807c8679837f7e84868274818277847f7b808484797d7983788181787c808586848182847d8484817c8480788485837e72737a827b84868182848186827d827a84857b837c838286
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15037021).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_59 :
    ∀ x : ℕ, 15151117 ≤ x → x < 15265451 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15151117 15265451 268 4096
    (let data : ℕ := 0x8685818385867f867e6f8584867c8486817c7d7f8085697d706984727278848384767d84857a85757e81847d827e7b84868179867c7484827d817c84867e85868479866f848482818684828382817e777b7f868184828186847c83857b7a8271768486857e7a828682867e7e70847d817f80727e7f847d8586856b7b8586857a7e738483828382837f8480738084858480858486817c80817e84697384867f78807e82787b7a8584868286857d84847c777686857a858481848679757b777e82867b7986857d8584867c817e838580827d846973808181847c868478847b7b7f86857b868580818182836f81858382847d3a838184847978777b84827e847d85788481808578818381817f86858370866f7b84707e86827d7f80848272567e857469856b8281848180798682838179847a738480847986858381845a857e868479817e847878847b758385777f867c7d858183828174847884787b7f8385728379837f83797e847d7983857e81718476868281846b848271858183847f868286858084848284818180857d73837b7f72817e848183857a8484818481797d827b8486857e86826e847c837378817e868467837c868578847a81827e817a847f7d8580
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15151117).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_60 :
    ∀ x : ℕ, 15265451 ≤ x → x < 15380093 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15265451 15380093 268 4096
    (let data : ℕ := 0x84867c7e7a8469847e82848486817e7c8382838584867e7c8480708483847f84868185868286788476754e8685787d8584847e8685846e7b85837e8581748182838481857482866f7f7d828483798385867e7c80857485837377787f868478767e8681858186848586858181867b78857e86847381867e7e70808484857e7a81857e868578867e7f8085837c8685867e7b81848583848578818085757d848584837e8583848584868575867f8172867b7f807c7880757684837c83827b83857e817d787f8186827d858183768484807c8682758180846f7f80817b7f8085866c827b807f7a7f8384858480848479847a85847e787580818280798481818679848480828084848586827d787281827a8578837f848382837e708472748574847c80697e7f867b7e81847c84868184848572817d817f8384697f807b85867f867c8370866a7d8584808182758382817b7e778481828481868485747e8583857e6e84848581777c847b80728580817c7d8278847881838583787e81827d827b848181837983818584808481787e8280847e848479848474817e737d846a66817e787584777f867e7f6c7a85868173868577787b76847b787d8577858685838286848281
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15265451).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_61 :
    ∀ x : ℕ, 15380093 ≤ x → x < 15494509 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15380093 15494509 268 4096
    (let data : ℕ := 0x7e817e8485817e86857d84817e7e817b82838286847b847c817e8475848684818580847e827775797d7c7286707b7e8685847d827a818185867e85868580817984867e7f69838175727f7d81858384848283828685867c7d8485837e8583828186827b7d6784868584867f847a857a828174818485787881807c77817e84857a7f847e778281787872808581807b82847a7882657c807b797e86827b7e8481868283857d85847b7b86848583738481807b857a7b8281657f818384857a7b7f75866384858483857782758183818175817884847b8583858085846885847b848684707d76847e7e86847885868584837081788681827b777e8182837b827e868185598580857e74847e7f8682787d8580847e818581807f86847c80678475837c80858082867b7272818284807e84847e84847e847885777b847e848584807c837582807e7c7e78837f846f808185777671857a827a7983857d757b797d7f777c6f80848580827886858084858660768184818184817d84708483757e828684857d827d7f7782817e8484808281817d758281818481836d7b8078857e6f84837384807980858084847f86848485867281857d7f7d7f8085847a827e817e7b7d827a7f
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15380093).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_62 :
    ∀ x : ℕ, 15494509 ≤ x → x < 15609823 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15494509 15609823 268 4096
    (let data : ℕ := 0x8581718485807b7e85758384858679867e817e737a858682818381847c7d818484847e8586857d857d7c7a79777e7c7d858382687f81848679867872817b75858679667e7e8684847e7e7e8482847e8480857884847b868584837c83827b7d8482847e868284838584818183817386828483848586857581847d7f808280828184867c56848485866f7f7a857d82717582747f8183767a847f7d827e86798682868485818486848485847d7b7b7285817b8486847f84837b7c80847b85868485848682837e7c86848182807b8583828684818566868485867f6e81847f847e84808478737d7983857e868283827e86827d7e7e7f7b84848186827e818483788581807f7e84818085778584867e858382838184828682837c83847885867b857d82847e74858384828183817e8575847d7978817e867f7182808185847b84727e7e81838484857a7e75857a84857e8378857d858181847a85807c808280828685818082848085758480697e81827e777e8185817d858085868284807f78807e78848182818484808286817c8081827784847f867584827d827e818477797b758385848484817a85867f837f7e7e7e84848684828186797b787e848682817a84857b83
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15494509).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_63 :
    ∀ x : ℕ, 15609823 ≤ x → x < 15724187 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15609823 15724187 268 4096
    (let data : ℕ := 0x867e707581868581838584867b8571826b858486727c80788584847e848685807282838583817f867b8485807b7981817d8284837b847c80857d857d8485787586818485867b7f837582848084768084727c777984867e858171817e847f69837f7d8581838485757b867c847d84787f8682836c7f787b7e78847b83858486787f848382837b857a7975868575868286857b7d61868280848583818586857d7b81828382757e81848382787d827a7e7f7b81757e86787c86848281837e72767d7f7e808475848283847f80826980847e79778284818684767e837b8470837e858486847080818182848681817e7e817c8481867f78807e817b82778173848679847a8281817b80608283737778857e7e868164838284868574817983817e82838280817e727b8586848182838184858385788084856e817c8382817a85787d78847884857782868485777b7584857a7e85817b81748482718584847e83767a6d837284856f8184867986738186788580827e7175858382868584758085807c8381828382817e838280787b7f787a7e84758181857d8281817e8084738073807c7b7d8580827e86847b8470848684847f867f8186817e6a6878847f75808284868484
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15609823).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_64 :
    ∀ x : ℕ, 15724187 ≤ x → x < 15838189 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15724187 15838189 268 4096
    (let data : ℕ := 0x857e8675697b84828183827d788584817a858684857d84857e7a857d8478846a7e7d7c77857b77698485848679747c8684728184857e8684858685818174858480847e827d8286767d85867e84797d78557d84826b6a8481867e7e8281838182868485837e7c817d7386787e84857a75827e86797472817f807680848479868482817e83858684856e7b85777b847e7f7d6682848679807b75827d7b73868286817e8176816e7b6685808182837080738180857b8684817986817e827d7c8361866f8584867e847f83828480857283818280788586847b84857e7a8577797e837f78846c84838176808281838586857a79818085867b82847d757278848179817e86677e788679847d84857a7b8176847e816e857475857d8484848283617a827d85847e8069817e8182847b7d85777b8284867e7b847e817c7e83857782837983678472817584848385846e848482777c8081798082817e86847882838583818286797e83768685868283847f7b8472868586817f848483857d738679836f7f84727d84858684818481857d858163847a7f7b84837b848185848684857e7d8583798085847482867582838179847e7d6a7e7a6f7e856f78598584847e7584838584
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15724187).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_65 :
    ∀ x : ℕ, 15838189 ≤ x → x < 15952847 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15838189 15952847 268 4096
    (let data : ℕ := 0x815f7e7f7b787a706f8480848586857d7f818385667d738684857e7d857e86827d7986858484818685808277847c7785868584867f868182847d817e82867e85868482837c838482847d85848681827a85837e857b817e7d847f8078848584727a8284847e84718484817c7d84817f86817f81807870867f7d847b84828480848280827d7f638379727179848075847f83757b8583818481828684857d7e857e78818384737d7f7e66847b8180857d817c7e7d7e78848481828183797b7e7e7e84787d85807c7e818486758563757e86817c7e8183847c80788586818185847a827d7e7f7d7e6d837c8483857e777e8280847b7884857b776d868586827e8681848277818286847c75867e7b8185818382848078856f6e767e83817e8184848586857d85817e7a847986857e8486857b7880847f7e8385808586827e84866a7a8275817d7e85848184867c8685788682807e7c847d7b7e7e81827e867282837585868284867e7e7684867b8482787d7c81807c7e8082817e837b7986827e847a7b8584868181858084848586857e868581836d818685817e8679867c8481837f808485847d84827e7a7e7f807c697a82807e7e827e84837279816084806d6f7a8484
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15838189).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_66 :
    ∀ x : ℕ, 15952847 ≤ x → x < 16067617 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 15952847 16067617 268 4096
    (let data : ℕ := 0x8484827e807879867e857d847e7f83827d84858685757d82848384848580737a828481787e8184847a81817e848286827e816f865a85718464788481838583847f7d7f7e8480857a817e827d76867f808284838586847e827a7f7883847f7d858382818474847e7c7b867e84858685848684848584787d85817b80788281868485848484867e72827e7e866f85867e7f808484788485837c7a827b7a828682866f758485847d7f86787585867e7572788584868481857b868583827e8375797e7b6086798480848583788184848280857a858486828085868283855c7f7d8586817c84838583858481868586798484817d817e7c848384848283848586857e848480857a817e857d82868476847e84847e757e8378818284868179838176847485848466788681828381857b838584837c83828082867e7f7b817184857d7c777f847e837c7d7f848076848679698475786f8480667086817e6186827e81817a84858484837b786a718577857b7d827584817e7b847d7981837f747e7986816d837f868575817784767e868482838584848480846d7a85838184828084788482848679778283858378797b8085868481816f7c74798682818486817e827d73817e84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 15952847).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_67 :
    ∀ x : ℕ, 16067617 ≤ x → x < 16181911 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16067617 16181911 268 4096
    (let data : ℕ := 0x8485837b85818183818485637a7e8485817d6f7b81827e7a84797a768684817f81817a828081616f80848584847d8481847f7e8481817d7c8085817e84848483706c808481818284867c86768682807f818685867e857e7d7e85847a84727e817c838481767e847b8678848283847f7b80817c8481817a8583728278867878757b7b7882717f84847185847d7f83828480767a7885777b82717e82868482818684857e817d81847b858685757286828081857e848685848681647b817d857e7e8684857e8183858381827a7b787e70817b80826c7e8376867f8384796885847e6684847e697a85847e8484837e7c7a8485788480848481798385838281667b5685848684847875857e7d7e8170807c848684817b848584838584847e7d84707b7b848471827d8286858381788586727285867878727e8281838584867c848672847c84846e82848679838485868179807e847f787d8482777e817986757f668385846e846a8385757e7d857e8376867f8373818385837c787a7b84857d7e64867f5c848578837e828376848685848376778586817e857e84867e8475767e837e8286857e84848085847d7b7c7b86787e7c818684827b848682818474827d85867e84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16067617).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_68 :
    ∀ x : ℕ, 16181911 ≤ x → x < 16296307 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16181911 16296307 268 4096
    (let data : ℕ := 0x7b817e827877858483847f8481867f80857776807282837f848684758283848275847d85847e8186826f816b82807c84868478847e84858376788085837e5d8284727b848085868281837e8586857d858676847b84837e7e84827d828082818060846184837c8376818082867284858685807e7e7f8477818586787e818163827a857e8385808581808281788670847e848678857d7e82866a86826284697f7b837e8578837f847e8682838286827b8183846f847f83738682808278728682817b818075828183798079838281818379848382788486737d7e708384848580607e8583818166858483816a807e7e827b77848281866a84847e8178697a7e85867f7d857b7d757e817b817e85817a767e7e7881728486786a867c6f7e81817e787785808482698186787e817884848581838485817d78857b866f817b8586858486817e7f8484867e7b848283858382837f84777e857d8581818676867b858174847f778484857b86857a8584838485817b7286848181828486817f8685718485867e8286817e8281847a7b8586848574847b827d8185847d828082818385817a7e8182868485835d857184788583857e86757e8584808283828172807c7179757b7d
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16181911).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_69 :
    ∀ x : ℕ, 16296307 ≤ x → x < 16410991 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16296307 16410991 268 4096
    (let data : ℕ := 0x817e81788478737d81848586827a8580847b827d7f8382817184848584867086856e7f787d7885837f8183827b7d84817c7e7e69867e707a85748484788586828184867e84858484867f7d7f84837882847b846e82837f81867e7e81827d767e7e808482867978807f807f788184867383858372788286858084858684817c7b80758185837e858084847b7b84847c7e6276867e8584847e837b847b7e82848685848385848678827e86857e787d798673837e817e848284868185867e7b847f84867e81797e7b867f86848581807f8474857e837f84837b7581857b7d858477817f866f8484737d85757e86857e7e7d85808485846c7782788385747e81827d7b7f86827a7c8186847c837e85837e84857d7c787e7a7e827d79867e7e8178797d84707b7e7a7678747c83858486828484806c827d81827484857e7e717f8682838281838473748185778584837c818684858082867e857784857182866f7b817f78568586827e86857b7a8485787d84857b8486857d7b82848379718283797e81807e817f837c7b6e848584838185848385818084788580828180857e817785867c8184687f81807e848277827e818382817d728485787d84847986847e85867e84
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16296307).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_70 :
    ∀ x : ℕ, 16410991 ≤ x → x < 16525319 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16410991 16525319 268 4096
    (let data : ℕ := 0x7b7e7e8679698381857b817482817d85837c8084847c84817e7877857d857b836784867e7b8283817b816c82846f847d7f8084828175808481857d848281867f81866a867b70848682847b847a7b7f848661778277847f75867f848081818179777e8185817283827d818284847e86858480847686857d85847b8082817a8580827d847f807f8679837c867e85847e867c7e7e7a7e7c848084857e837b827d82837e7b668181847c867680707a85817284817784828072847b8586858085817e83797782777e8584868178847882838584868584868286847e81857e8478867e7f80828471858385786e7f838286858483818584838583858384637c868581807f838272817e7d81815a827b7283857a85818370847d8478828382777c868586857577787f728681827e817a857b8480848586857d848172617d85846e78816f82807f7e847e7a768682807f7d8569818373848085867e72858474737a858381798373866985837f81838484857e6e8176758082758483818566837b827e7184817f8483848182866f6f7f848186858483787e857e8484747f847e7e838182867f816e817e85847e7b7e777e7e857e83817c7e86757f838482867c867e7f7d848580
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16410991).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_71 :
    ∀ x : ℕ, 16525319 ≤ x → x < 16639969 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16525319 16639969 268 4096
    (let data : ℕ := 0x7e857e8681847b8581868184856b7885847784857d737481848478858672828478806f827e8682837683817882867f7e848382868485787e8385838284817e757a818178857878847e7e837b6975857d827a84697e7f867e8185837f867386848181737481848485807c7a82866f7284767e7b848376817d6a837684838584867e8584867c848478808584868571827d7b7e818473807c7185837e757b81858081858085867f77848281868476788685867e8484857b84847e7b74697e76868586857d7f7e7785807f7d82837e7e85837c8486826f7b84867c77848182867f7d8584868286797d84848580818284817d828684817f867c777984867c5c857e837c868473867e7f7e7e748485807e828186858183818281867e81858484777c627f7e8685848373867e81757e85847a7e827d848479867f807f8681857b7d84737b7581727e8084817f868184848586828681757e857d848482837c7b71827a7c83847e8286828469788184817476868482807e78847c837c83827b7e86848485727d7e8182807b847e728581727a847e847f8480857d7f8483827a858679867e847f81866a86798382788684827d7686858183847b7f8382867e848484857e846c6f
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16525319).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_72 :
    ∀ x : ℕ, 16639969 ≤ x → x < 16754737 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16639969 16754737 268 4096
    (let data : ℕ := 0x85848682778283857a6c85807e797d828676847e81867f7d817e637b826c80827d8484857b75847a82788684827b847d7f837e8184857d846c8284818385867e84848278808281698184868583827d817b85837e81818284866f858682837e697e82848082868265858684858381858483788184826c847b8384857784827e80816f7f847e867e7c807c777f84808583858082807c83738685867b85868281727a828085817d7c86827e81848681758179806c75848584868182808485807c7d8586767e817b778584867f8081857d7377767e8685867c7e807e7c837e7878857e84847181858486827d828385847e7b83827b84867c7e8486858082846e847c787d84817c8477818484847e8482847d85807f808583857e83857e847d8584816e7e84857a82836f8286847b8482818682867f838575818684858684828678727f81867e8185807879867c75777f7b77857a85817e8183858184817e7b8381697b8583857e788484807b827a81858456847e828486827d82867f807986818586858486817986847c8486858478777983857d7f84807f8486847f7b808485847a7f7b7b77856e5a7e7f846f77737d8473807f7d7b7b847e7e856e847e7f8486817884
     let steps := (List.range 450).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16639969).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover_20_73 :
    ∀ x : ℕ, 16754737 ≤ x → x < 16777216 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 :=
  prime_cover 16754737 16777216 268 4096
    (let data : ℕ := 0x7782818685808274818182698483817e818583847f847278868481828480827a85818486847b82848183847f7e84838478857e8384847b82847b7d8485517a857e868482808485867f7e8685847e80817f867f847e7e8684
     let steps := (List.range 88).map fun j => 2 * ((data >>> (8 * j)) % 256)
     (steps.scanl (· + ·) 16754737).tail)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cover_20 :
    ∀ x : ℕ, 8388608 ≤ x → x < 16777216 → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 268 := by
  intro x hx hxe
  exact (join_cover (join_cover (join_cover (join_cover (join_cover (join_cover cover_20_0 cover_20_1) (join_cover cover_20_2 cover_20_3)) (join_cover (join_cover cover_20_4 cover_20_5) (join_cover cover_20_6 (join_cover cover_20_7 cover_20_8)))) (join_cover (join_cover (join_cover cover_20_9 cover_20_10) (join_cover cover_20_11 cover_20_12)) (join_cover (join_cover cover_20_13 cover_20_14) (join_cover cover_20_15 (join_cover cover_20_16 cover_20_17))))) (join_cover (join_cover (join_cover (join_cover cover_20_18 cover_20_19) (join_cover cover_20_20 cover_20_21)) (join_cover (join_cover cover_20_22 cover_20_23) (join_cover cover_20_24 (join_cover cover_20_25 cover_20_26)))) (join_cover (join_cover (join_cover cover_20_27 cover_20_28) (join_cover cover_20_29 (join_cover cover_20_30 cover_20_31))) (join_cover (join_cover cover_20_32 cover_20_33) (join_cover cover_20_34 (join_cover cover_20_35 cover_20_36)))))) (join_cover (join_cover (join_cover (join_cover (join_cover cover_20_37 cover_20_38) (join_cover cover_20_39 cover_20_40)) (join_cover (join_cover cover_20_41 cover_20_42) (join_cover cover_20_43 (join_cover cover_20_44 cover_20_45)))) (join_cover (join_cover (join_cover cover_20_46 cover_20_47) (join_cover cover_20_48 cover_20_49)) (join_cover (join_cover cover_20_50 cover_20_51) (join_cover cover_20_52 (join_cover cover_20_53 cover_20_54))))) (join_cover (join_cover (join_cover (join_cover cover_20_55 cover_20_56) (join_cover cover_20_57 cover_20_58)) (join_cover (join_cover cover_20_59 cover_20_60) (join_cover cover_20_61 (join_cover cover_20_62 cover_20_63)))) (join_cover (join_cover (join_cover cover_20_64 cover_20_65) (join_cover cover_20_66 (join_cover cover_20_67 cover_20_68))) (join_cover (join_cover cover_20_69 cover_20_70) (join_cover cover_20_71 (join_cover cover_20_72 cover_20_73))))))) x (by omega) hxe

theorem upper_all (m : ℕ) (hm : 5 ≤ m) (hi : 21 ≤ m → H1) :
    ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
      ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3) := by
  by_cases h : 21 ≤ m
  · exact hi h m h
  interval_cases m
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20

/- Composite blocks. Starting positions are drawn from the OEIS A002386
   table. The proof relies solely on the displayed divisors. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_5 :
    ∀ y : ℕ, 113 < y → y < 127 → ¬ y.Prime :=
  composite_run 113 127
      [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_7 :
    ∀ y : ℕ, 887 < y → y < 907 → ¬ y.Prime :=
  composite_run 887 907
      [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_8 :
    ∀ y : ℕ, 1327 < y → y < 1361 → ¬ y.Prime :=
  composite_run 1327 1361
      [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2,
      23, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_11 :
    ∀ y : ℕ, 15683 < y → y < 15727 → ¬ y.Prime :=
  composite_run 15683 15727
      [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3,
      2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_12 :
    ∀ y : ℕ, 31397 < y → y < 31469 → ¬ y.Prime :=
  composite_run 31397 31469
      [2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3,
      2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 211, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71,
      2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_15 :
    ∀ y : ℕ, 155921 < y → y < 156007 → ¬ y.Prime :=
  composite_run 155921 156007
      [2, 41, 2, 3, 2, 241, 2, 211, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3,
      2, 563, 2, 7, 2, 3, 2, 83, 2, 263, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 61,
      2, 3, 2, 7, 2, 151, 2, 3, 2, 13, 2, 389, 2, 3, 2, 47, 2, 5, 2, 3, 2, 257, 2, 73, 2, 3, 2, 5,
      2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_17 :
    ∀ y : ℕ, 492113 < y → y < 492227 → ¬ y.Prime :=
  composite_run 492113 492227
      [2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 199, 2, 3, 2, 23, 2, 17, 2, 3, 2, 37, 2, 181, 2, 3,
      2, 941, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 223, 2, 7, 2, 3, 2, 13, 2, 463,
      2, 3, 2, 11, 2, 5, 2, 3, 2, 677, 2, 577, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2,
      1487, 2, 139, 2, 3, 2, 509, 2, 5, 2, 3, 2, 61, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2, 43, 2, 23,
      2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_19 :
    ∀ y : ℕ, 2010733 < y → y < 2010881 → ¬ y.Prime :=
  composite_run 2010733 2010881
      [2, 3, 2, 67, 2, 2029, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 251,
      2, 41, 2, 3, 2, 11, 2, 1103, 2, 3, 2, 29, 2, 5, 2, 3, 2, 59, 2, 419, 2, 3, 2, 5, 2, 79, 2,
      3, 2, 71, 2, 367, 2, 3, 2, 1151, 2, 7, 2, 3, 2, 617, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5,
      2, 641, 2, 3, 2, 23, 2, 487, 2, 3, 2, 7, 2, 887, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3,
      2, 5, 2, 167, 2, 3, 2, 107, 2, 13, 2, 3, 2, 1367, 2, 293, 2, 3, 2, 3391, 2, 5, 2, 3, 2, 7,
      2, 67, 2, 3, 2, 5, 2, 11, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_22 :
    ∀ y : ℕ, 20831323 < y → y < 20831533 → ¬ y.Prime :=
  composite_run 20831323 20831533
      [2, 3, 2, 11, 2, 71, 2, 3, 2, 37, 2, 5, 2, 3, 2, 389, 2, 17, 2, 3, 2, 5, 2, 283, 2, 3, 2,
      101, 2, 19, 2, 3, 2, 8929, 2, 1223, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 7,
      2, 3, 2, 877, 2, 1487, 2, 3, 2, 47, 2, 1217, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 547, 2, 3,
      2, 5, 2, 37, 2, 3, 2, 31, 2, 167, 2, 3, 2, 1019, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2, 19, 2,
      79, 2, 3, 2, 5, 2, 11, 2, 3, 2, 103, 2, 17, 2, 3, 2, 7, 2, 173, 2, 3, 2, 4079, 2, 5, 2, 3,
      2, 11, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 71, 2, 13, 2, 3, 2, 17, 2, 43, 2, 3, 2, 29, 2, 5,
      2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 593, 2, 3, 2, 421, 2, 7, 2, 3, 2, 151, 2, 107, 2, 3, 2,
      139, 2, 5, 2, 3, 2, 199, 2, 1433, 2, 3, 2, 5, 2, 5449, 2, 3, 2, 7, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_26 :
    ∀ y : ℕ, 436273009 < y → y < 436273291 → ¬ y.Prime :=
  composite_run 436273009 436273291
      [2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 5903, 2, 3, 2, 5, 2, 2089, 2, 3, 2, 37, 2, 7, 2, 3, 2,
      61, 2, 23, 2, 3, 2, 149, 2, 5, 2, 3, 2, 26879, 2, 53, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2,
      2251, 2, 3, 2, 127, 2, 1747, 2, 3, 2, 199, 2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 41, 2,
      3, 2, 17, 2, 4507, 2, 3, 2, 13, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 373, 2, 91099, 2, 3, 2,
      5, 2, 7, 2, 3, 2, 571, 2, 11, 2, 3, 2, 2671, 2, 29, 2, 3, 2, 107, 2, 5, 2, 3, 2, 2207, 2,
      43, 2, 3, 2, 5, 2, 1123, 2, 3, 2, 9283, 2, 9257, 2, 3, 2, 53, 2, 7, 2, 3, 2, 401, 2, 5, 2,
      3, 2, 41, 2, 1567, 2, 3, 2, 5, 2, 23, 2, 3, 2, 1607, 2, 2447, 2, 3, 2, 7, 2, 11, 2, 3, 2,
      17, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 6367, 2, 3, 2, 11, 2, 971, 2, 3, 2, 1583, 2,
      193, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 101, 2, 3, 2, 13411, 2, 7, 2, 3,
      2, 67, 2, 163, 2, 3, 2, 13, 2, 5, 2, 3, 2, 24977, 2, 17, 2, 3, 2, 5, 2, 2953, 2, 3, 2, 7, 2,
      6691, 2, 3, 2, 11, 2, 13, 2, 3, 2, 89, 2, 5, 2, 3, 2, 103, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_30 :
    ∀ y : ℕ, 4302407359 < y → y < 4302407713 → ¬ y.Prime :=
  composite_run 4302407359 4302407713
      [2, 3, 2, 191, 2, 5, 2, 3, 2, 13, 2, 317, 2, 3, 2, 5, 2, 71, 2, 3, 2, 59, 2, 2399, 2, 3, 2,
      79, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 283, 2, 47, 2, 3, 2, 5, 2, 33563, 2, 3, 2, 173, 2, 17,
      2, 3, 2, 7, 2, 353, 2, 3, 2, 3527, 2, 5, 2, 3, 2, 1489, 2, 7, 2, 3, 2, 5, 2, 2417, 2, 3, 2,
      43, 2, 19, 2, 3, 2, 13, 2, 1381, 2, 3, 2, 5903, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 181,
      2, 3, 2, 37, 2, 7, 2, 3, 2, 3767, 2, 67, 2, 3, 2, 11, 2, 5, 2, 3, 2, 277, 2, 29, 2, 3, 2, 5,
      2, 73, 2, 3, 2, 7, 2, 509, 2, 3, 2, 1069, 2, 31, 2, 3, 2, 244747, 2, 5, 2, 3, 2, 19, 2, 643,
      2, 3, 2, 5, 2, 11, 2, 3, 2, 23, 2, 1871, 2, 3, 2, 4133, 2, 113, 2, 3, 2, 7, 2, 5, 2, 3, 2,
      11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 109, 2, 719, 2, 3, 2, 673, 2, 7517, 2, 3, 2, 12721, 2,
      5, 2, 3, 2, 281, 2, 569, 2, 3, 2, 5, 2, 5939, 2, 3, 2, 463, 2, 11, 2, 3, 2, 1093, 2, 7, 2,
      3, 2, 13, 2, 5, 2, 3, 2, 2543, 2, 41, 2, 3, 2, 5, 2, 17, 2, 3, 2, 379, 2, 23, 2, 3, 2, 7, 2,
      13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 5179, 2, 7, 2, 3, 2, 5, 2, 439, 2, 3, 2, 17, 2, 61, 2, 3, 2,
      163, 2, 11, 2, 3, 2, 179, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 233, 2, 3, 2, 11, 2, 7, 2,
      3, 2, 6793, 2, 6703, 2, 3, 2, 37, 2, 5, 2, 3, 2, 43, 2, 197, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7,
      2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_33 :
    ∀ y : ℕ, 42652618343 < y → y < 42652618807 → ¬ y.Prime :=
  composite_run 42652618343 42652618807
      [2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 8663, 2, 3, 2, 89599, 2, 733, 2, 3, 2, 17, 2, 19,
      2, 3, 2, 59431, 2, 5, 2, 3, 2, 7, 2, 223, 2, 3, 2, 5, 2, 23, 2, 3, 2, 739, 2, 7, 2, 3, 2,
      137, 2, 15991, 2, 3, 2, 127, 2, 5, 2, 3, 2, 1321, 2, 13, 2, 3, 2, 5, 2, 131, 2, 3, 2, 7, 2,
      1777, 2, 3, 2, 31, 2, 23143, 2, 3, 2, 23, 2, 5, 2, 3, 2, 193, 2, 1051, 2, 3, 2, 5, 2, 41, 2,
      3, 2, 827, 2, 157, 2, 3, 2, 63629, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 3671, 2, 3, 2,
      5, 2, 7, 2, 3, 2, 11, 2, 19, 2, 3, 2, 47, 2, 13, 2, 3, 2, 421, 2, 5, 2, 3, 2, 317, 2, 37, 2,
      3, 2, 5, 2, 683, 2, 3, 2, 53, 2, 113, 2, 3, 2, 1669, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 41,
      2, 3187, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 109, 2, 3, 2, 7, 2, 67, 2, 3, 2, 3391, 2, 5, 2,
      3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 487, 2, 3, 2, 1129, 2, 29, 2, 3, 2, 7349,
      2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 59, 2, 7, 2, 3, 2, 491, 2, 43, 2, 3, 2,
      11, 2, 5, 2, 3, 2, 13, 2, 743, 2, 3, 2, 5, 2, 770167, 2, 3, 2, 7, 2, 199, 2, 3, 2, 29, 2,
      17, 2, 3, 2, 2113, 2, 5, 2, 3, 2, 37, 2, 77447, 2, 3, 2, 5, 2, 11, 2, 3, 2, 283, 2, 23, 2,
      3, 2, 9643, 2, 557, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 1613, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2857,
      2, 41, 2, 3, 2, 13, 2, 983, 2, 3, 2, 5701, 2, 5, 2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2, 173, 2,
      3, 2, 277, 2, 11, 2, 3, 2, 271, 2, 7, 2, 3, 2, 229, 2, 5, 2, 3, 2, 71, 2, 17, 2, 3, 2, 5, 2,
      7207, 2, 3, 2, 4421, 2, 29, 2, 3, 2, 7, 2, 83, 2, 3, 2, 967, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3,
      2, 5, 2, 73, 2, 3, 2, 43, 2, 99257, 2, 3, 2, 19, 2, 11, 2, 3, 2, 79, 2, 5, 2, 3, 2, 7, 2,
      13, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_38 :
    ∀ y : ℕ, 1968188556461 < y → y < 1968188557063 → ¬ y.Prime :=
  composite_run 1968188556461 1968188557063
      [2, 17, 2, 3, 2, 7, 2, 3181, 2, 3, 2, 53, 2, 5, 2, 3, 2, 149, 2, 7, 2, 3, 2, 5, 2, 13007, 2,
      3, 2, 293, 2, 2657, 2, 3, 2, 17, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 75043, 2, 3, 2, 5,
      2, 139, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13043, 2, 13, 2, 3, 2, 12011, 2, 5, 2, 3, 2, 373859, 2,
      3413, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 61, 2, 3, 2, 239, 2, 1867, 2, 3, 2, 79, 2, 5, 2, 3,
      2, 23, 2, 43, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 567997, 2, 3, 2, 11, 2, 103, 2, 3, 2, 7,
      2, 5, 2, 3, 2, 17, 2, 131431, 2, 3, 2, 5, 2, 7, 2, 3, 2, 83663, 2, 14929, 2, 3, 2, 193, 2,
      19, 2, 3, 2, 163, 2, 5, 2, 3, 2, 1117, 2, 11, 2, 3, 2, 5, 2, 131, 2, 3, 2, 109, 2, 47, 2, 3,
      2, 34963, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 31, 2,
      796177, 2, 3, 2, 7, 2, 797, 2, 3, 2, 331, 2, 5, 2, 3, 2, 452161, 2, 7, 2, 3, 2, 5, 2, 11, 2,
      3, 2, 17, 2, 83, 2, 3, 2, 23, 2, 29, 2, 3, 2, 101, 2, 5, 2, 3, 2, 7, 2, 79, 2, 3, 2, 5, 2,
      11909, 2, 3, 2, 1153, 2, 7, 2, 3, 2, 13, 2, 107, 2, 3, 2, 43, 2, 5, 2, 3, 2, 1009, 2, 1049,
      2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5531, 2, 5, 2, 3, 2, 59,
      2, 4483, 2, 3, 2, 5, 2, 181, 2, 3, 2, 53, 2, 30449, 2, 3, 2, 61, 2, 23, 2, 3, 2, 7, 2, 5, 2,
      3, 2, 19, 2, 274357, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3067, 2, 12239, 2, 3, 2, 41, 2, 11, 2, 3, 2,
      367, 2, 5, 2, 3, 2, 9539, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 647, 2, 3, 2, 31, 2, 7,
      2, 3, 2, 89, 2, 5, 2, 3, 2, 83, 2, 17, 2, 3, 2, 5, 2, 37, 2, 3, 2, 90721, 2, 29, 2, 3, 2, 7,
      2, 283, 2, 3, 2, 13, 2, 5, 2, 3, 2, 131, 2, 7, 2, 3, 2, 5, 2, 167, 2, 3, 2, 4127, 2, 73, 2,
      3, 2, 11, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 571, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2,
      7, 2, 3, 2, 8101, 2, 163, 2, 3, 2, 107, 2, 5, 2, 3, 2, 311, 2, 11, 2, 3, 2, 5, 2, 1367, 2,
      3, 2, 7, 2, 17, 2, 3, 2, 3229, 2, 157, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1511, 2, 41, 2, 3, 2, 5,
      2, 13, 2, 3, 2, 43, 2, 53, 2, 3, 2, 17, 2, 9679, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 191, 2,
      3, 2, 5, 2, 7, 2, 3, 2, 991031, 2, 3617, 2, 3, 2, 19, 2, 36583, 2, 3, 2, 31, 2, 5, 2, 3, 2,
      11, 2, 1809757, 2, 3, 2, 5, 2, 29, 2, 3, 2, 359, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_43 :
    ∀ y : ℕ, 42842283925351 < y → y < 42842283926129 → ¬ y.Prime :=
  composite_run 42842283925351 42842283926129
      [2, 3, 2, 5, 2, 7, 2, 3, 2, 257, 2, 13, 2, 3, 2, 17, 2, 883, 2, 3, 2, 31, 2, 5, 2, 3, 2,
      431911, 2, 152639, 2, 3, 2, 5, 2, 37, 2, 3, 2, 251, 2, 14608523, 2, 3, 2, 11, 2, 7, 2, 3, 2,
      5743, 2, 5, 2, 3, 2, 50069, 2, 23, 2, 3, 2, 5, 2, 13207099, 2, 3, 2, 83, 2, 97, 2, 3, 2, 7,
      2, 343631, 2, 3, 2, 19, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 6661, 2, 3, 2, 271, 2,
      13687, 2, 3, 2, 23, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 509, 2, 3,
      2, 2113, 2, 7, 2, 3, 2, 73, 2, 5503, 2, 3, 2, 13, 2, 5, 2, 3, 2, 89, 2, 1259, 2, 3, 2, 5, 2,
      11, 2, 3, 2, 7, 2, 3760147, 2, 3, 2, 211, 2, 13, 2, 3, 2, 283, 2, 5, 2, 3, 2, 11, 2, 53, 2,
      3, 2, 5, 2, 17, 2, 3, 2, 295837, 2, 384151, 2, 3, 2, 19, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2,
      31, 2, 47, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 11, 2, 3, 2, 79, 2, 10069, 2, 3, 2, 355591, 2,
      5, 2, 3, 2, 163, 2, 531239, 2, 3, 2, 5, 2, 13, 2, 3, 2, 2333, 2, 41, 2, 3, 2, 258331, 2, 7,
      2, 3, 2, 191, 2, 5, 2, 3, 2, 1523737, 2, 31, 2, 3, 2, 5, 2, 113, 2, 3, 2, 43, 2, 73, 2, 3,
      2, 7, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 151, 2, 3, 2, 11, 2, 677,
      2, 3, 2, 101, 2, 967, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 401, 2, 3, 2, 5, 2, 23, 2, 3, 2,
      139, 2, 7, 2, 3, 2, 193, 2, 19, 2, 3, 2, 41179, 2, 5, 2, 3, 2, 733, 2, 709507, 2, 3, 2, 5,
      2, 43, 2, 3, 2, 7, 2, 6203, 2, 3, 2, 11, 2, 1231, 2, 3, 2, 23, 2, 5, 2, 3, 2, 59, 2, 17, 2,
      3, 2, 5, 2, 109, 2, 3, 2, 127, 2, 13, 2, 3, 2, 37, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 419, 2,
      11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 331, 2, 3579221, 2, 3, 2, 3691, 2, 71, 2, 3, 2, 11, 2, 5, 2,
      3, 2, 379, 2, 2081, 2, 3, 2, 5, 2, 31, 2, 3, 2, 97, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2,
      92779, 2, 5, 2, 3, 2, 325463, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 751, 2, 17, 2, 3, 2, 7, 2,
      41, 2, 3, 2, 113, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 1321, 2, 3, 2, 23, 2, 686417, 2,
      3, 2, 17, 2, 179, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 29633, 2, 3, 2, 5, 2, 919, 2, 3, 2,
      277087, 2, 7, 2, 3, 2, 67, 2, 13, 2, 3, 2, 1158617, 2, 5, 2, 3, 2, 83, 2, 1277, 2, 3, 2, 5,
      2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 47, 2, 211, 2, 3, 2, 27397, 2, 5, 2, 3, 2, 2131, 2, 983,
      2, 3, 2, 5, 2, 1804399, 2, 3, 2, 13, 2, 23, 2, 3, 2, 557, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2,
      17, 2, 3727, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 31, 2, 3, 2, 61, 2, 197, 2, 3, 2, 19, 2, 5,
      2, 3, 2, 23, 2, 241, 2, 3, 2, 5, 2, 349, 2, 3, 2, 101141, 2, 283121, 2, 3, 2, 5059, 2, 7, 2,
      3, 2, 89, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 79, 2, 37, 2, 3, 2, 7, 2,
      24593, 2, 3, 2, 51659, 2, 5, 2, 3, 2, 181, 2, 7, 2, 3, 2, 5, 2, 761, 2, 3, 2, 17, 2, 193, 2,
      3, 2, 499, 2, 283, 2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 2, 103, 2,
      7, 2, 3, 2, 13, 2, 61, 2, 3, 2, 11, 2, 5, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_49 :
    ∀ y : ℕ, 1693182318746371 < y → y < 1693182318747503 → ¬ y.Prime :=
  composite_run 1693182318746371 1693182318747503
      [2, 3, 2, 5, 2, 1787, 2, 3, 2, 263, 2, 131, 2, 3, 2, 7, 2, 1307, 2, 3, 2, 23, 2, 5, 2, 3, 2,
      13, 2, 7, 2, 3, 2, 5, 2, 709, 2, 3, 2, 1008563, 2, 11, 2, 3, 2, 89, 2, 17807, 2, 3, 2, 47,
      2, 5, 2, 3, 2, 7, 2, 844867, 2, 3, 2, 5, 2, 17, 2, 3, 2, 2582681, 2, 7, 2, 3, 2, 91807, 2,
      13721, 2, 3, 2, 181, 2, 5, 2, 3, 2, 4638377, 2, 48298189, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2,
      167, 2, 3, 2, 13, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 73, 2, 2797, 2, 3, 2, 5, 2, 59, 2, 3,
      2, 11, 2, 13, 2, 3, 2, 467, 2, 1499, 2, 3, 2, 7, 2, 5, 2, 3, 2, 149, 2, 22691, 2, 3, 2, 5,
      2, 7, 2, 3, 2, 23, 2, 761, 2, 3, 2, 96362029, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, 461, 2,
      1277, 2, 3, 2, 5, 2, 1221593, 2, 3, 2, 17987, 2, 24192799, 2, 3, 2, 11, 2, 7, 2, 3, 2, 17,
      2, 5, 2, 3, 2, 2287, 2, 13, 2, 3, 2, 5, 2, 61, 2, 3, 2, 967229, 2, 2262409, 2, 3, 2, 7, 2,
      308851, 2, 3, 2, 761347, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 293, 2, 3, 2, 23053, 2, 23,
      2, 3, 2, 362221, 2, 101, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 67, 2, 3, 2,
      53, 2, 7, 2, 3, 2, 19, 2, 13, 2, 3, 2, 431, 2, 5, 2, 3, 2, 23, 2, 281, 2, 3, 2, 5, 2, 11, 2,
      3, 2, 7, 2, 439, 2, 3, 2, 37, 2, 41, 2, 3, 2, 991, 2, 5, 2, 3, 2, 11, 2, 229, 2, 3, 2, 5, 2,
      97, 2, 3, 2, 13, 2, 54139, 2, 3, 2, 227191, 2, 3301147, 2, 3, 2, 7, 2, 5, 2, 3, 2, 5522273,
      2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 107, 2, 11, 2, 3, 2, 1019, 2, 28327799, 2, 3, 2, 28607, 2,
      5, 2, 3, 2, 463, 2, 23, 2, 3, 2, 5, 2, 79, 2, 3, 2, 19, 2, 43, 2, 3, 2, 17, 2, 7, 2, 3, 2,
      4489747, 2, 5, 2, 3, 2, 13, 2, 16301, 2, 3, 2, 5, 2, 26699, 2, 3, 2, 4567, 2, 241, 2, 3, 2,
      7, 2, 11, 2, 3, 2, 137, 2, 5, 2, 3, 2, 337, 2, 7, 2, 3, 2, 5, 2, 127, 2, 3, 2, 11, 2,
      23808853, 2, 3, 2, 105251, 2, 71, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 523,
      2, 3, 2, 2551, 2, 7, 2, 3, 2, 13, 2, 233, 2, 3, 2, 109, 2, 5, 2, 3, 2, 17, 2, 2741, 2, 3, 2,
      5, 2, 173, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 23, 2, 3, 2, 419, 2, 5, 2, 3, 2, 37, 2, 389,
      2, 3, 2, 5, 2, 31, 2, 3, 2, 3391, 2, 19, 2, 3, 2, 73, 2, 59447, 2, 3, 2, 7, 2, 5, 2, 3, 2,
      11725547, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 89, 2, 61, 2, 3, 2, 30941, 2, 29, 2, 3, 2, 11,
      2, 5, 2, 3, 2, 53, 2, 13, 2, 3, 2, 5, 2, 56747, 2, 3, 2, 17, 2, 37, 2, 3, 2, 47, 2, 7, 2, 3,
      2, 88589, 2, 5, 2, 3, 2, 19, 2, 746797, 2, 3, 2, 5, 2, 11, 2, 3, 2, 1609, 2, 2621, 2, 3, 2,
      7, 2, 452531, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 659,
      2, 3, 2, 295247, 2, 13, 2, 3, 2, 102217, 2, 5, 2, 3, 2, 7, 2, 353, 2, 3, 2, 5, 2, 3449, 2,
      3, 2, 518239, 2, 7, 2, 3, 2, 1297, 2, 251, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1861, 2, 109, 2, 3,
      2, 5, 2, 373463, 2, 3, 2, 7, 2, 31, 2, 3, 2, 157, 2, 8087, 2, 3, 2, 19, 2, 5, 2, 3, 2, 6547,
      2, 103, 2, 3, 2, 5, 2, 13, 2, 3, 2, 37, 2, 29, 2, 3, 2, 57367, 2, 11, 2, 3, 2, 7, 2, 5, 2,
      3, 2, 199, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 587, 2, 3, 2, 367, 2, 107, 2, 3, 2, 151,
      2, 5, 2, 3, 2, 13, 2, 41, 2, 3, 2, 5, 2, 687031, 2, 3, 2, 29, 2, 474709, 2, 3, 2, 61, 2, 7,
      2, 3, 2, 43, 2, 5, 2, 3, 2, 102481, 2, 2143, 2, 3, 2, 5, 2, 947, 2, 3, 2, 23, 2, 24749, 2,
      3, 2, 7, 2, 5479, 2, 3, 2, 173, 2, 5, 2, 3, 2, 283, 2, 7, 2, 3, 2, 5, 2, 33181, 2, 3, 2,
      1567, 2, 17, 2, 3, 2, 13, 2, 43997, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2,
      2106523, 2, 3, 2, 54293, 2, 7, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 569, 2,
      68929391, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 23, 2, 3, 2, 67, 2, 61, 2, 3, 2, 59, 2, 5, 2, 3,
      2, 6679, 2, 12823, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 79103, 2, 3, 2, 383, 2, 6091, 2, 3, 2,
      7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3187, 2, 6277, 2, 3, 2, 263647, 2,
      19, 2, 3, 2, 107, 2, 5, 2, 3, 2, 17, 2, 601, 2, 3, 2, 5, 2, 673, 2, 3, 2, 739, 2, 11, 2, 3,
      2, 71, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 379, 2, 157, 2, 3, 2, 5, 2, 37, 2, 3, 2, 131, 2,
      263, 2, 3, 2, 7, 2, 13, 2, 3, 2, 1481321, 2, 5, 2, 3, 2, 197, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3,
      2, 43, 2, 83, 2, 3, 2, 36366269, 2, 11, 2, 3, 2, 4457, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5,
      2, 113, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 53, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_59 :
    ∀ y : ℕ, 1425172824437699411 < y → y < 1425172824437700887 → ¬ y.Prime :=
  composite_run 1425172824437699411 1425172824437700887
      [2, 17, 2, 3, 2, 79, 2, 269, 2, 3, 2, 37019, 2, 5, 2, 3, 2, 27065459, 2, 769, 2, 3, 2, 5, 2,
      12289, 2, 3, 2, 13, 2, 3187, 2, 3, 2, 11, 2, 7, 2, 3, 2, 661, 2, 5, 2, 3, 2, 107, 2, 73, 2,
      3, 2, 5, 2, 13, 2, 3, 2, 181, 2, 4993, 2, 3, 2, 7, 2, 1567, 2, 3, 2, 993253, 2, 5, 2, 3, 2,
      787, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2, 311, 2, 29, 2, 3, 2, 9168407, 2, 47, 2, 3, 2, 11, 2,
      5, 2, 3, 2, 7, 2, 2776183, 2, 3, 2, 5, 2, 139, 2, 3, 2, 211, 2, 7, 2, 3, 2, 83, 2, 101, 2,
      3, 2, 1433, 2, 5, 2, 3, 2, 17, 2, 122250157, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 8673107, 2,
      3, 2, 449, 2, 67, 2, 3, 2, 5527, 2, 5, 2, 3, 2, 11, 2, 809, 2, 3, 2, 5, 2, 37, 2, 3, 2, 71,
      2, 116447, 2, 3, 2, 13, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 113383, 2, 2251, 2, 3, 2, 5, 2, 7,
      2, 3, 2, 531359, 2, 11, 2, 3, 2, 43, 2, 251, 2, 3, 2, 169243, 2, 5, 2, 3, 2, 281, 2, 97, 2,
      3, 2, 5, 2, 7130407, 2, 3, 2, 17, 2, 114889, 2, 3, 2, 24023, 2, 7, 2, 3, 2, 1999631, 2, 5,
      2, 3, 2, 109, 2, 23, 2, 3, 2, 5, 2, 29, 2, 3, 2, 31, 2, 657147307, 2, 3, 2, 7, 2, 11, 2, 3,
      2, 437279, 2, 5, 2, 3, 2, 3347471, 2, 7, 2, 3, 2, 5, 2, 476975971, 2, 3, 2, 11, 2, 19, 2, 3,
      2, 23, 2, 17, 2, 3, 2, 16747, 2, 5, 2, 3, 2, 7, 2, 68957909, 2, 3, 2, 5, 2, 89391721, 2, 3,
      2, 51409, 2, 7, 2, 3, 2, 547, 2, 258112223, 2, 3, 2, 13, 2, 5, 2, 3, 2, 508547617, 2, 59, 2,
      3, 2, 5, 2, 31437613, 2, 3, 2, 7, 2, 61, 2, 3, 2, 11, 2, 13, 2, 3, 2, 647, 2, 5, 2, 3, 2,
      19, 2, 47, 2, 3, 2, 5, 2, 28591, 2, 3, 2, 229551227, 2, 29399, 2, 3, 2, 47843, 2, 23, 2, 3,
      2, 7, 2, 5, 2, 3, 2, 10238791, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 181, 2, 3, 2, 67, 2,
      239, 2, 3, 2, 11, 2, 5, 2, 3, 2, 5431, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 9533, 2, 605609,
      2, 3, 2, 31, 2, 7, 2, 3, 2, 428873, 2, 5, 2, 3, 2, 59, 2, 151, 2, 3, 2, 5, 2, 11, 2, 3, 2,
      79, 2, 18127, 2, 3, 2, 7, 2, 73, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 47933,
      2, 3, 2, 53, 2, 17, 2, 3, 2, 15259, 2, 31, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5,
      2, 23, 2, 3, 2, 54078419, 2, 7, 2, 3, 2, 17, 2, 3805721, 2, 3, 2, 2777, 2, 5, 2, 3, 2, 3347,
      2, 43, 2, 3, 2, 5, 2, 11895823, 2, 3, 2, 7, 2, 6477203, 2, 3, 2, 13, 2, 555829, 2, 3, 2, 23,
      2, 5, 2, 3, 2, 409, 2, 283, 2, 3, 2, 5, 2, 796871, 2, 3, 2, 383, 2, 13, 2, 3, 2, 19, 2, 11,
      2, 3, 2, 7, 2, 5, 2, 3, 2, 97, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 89, 2, 3, 2,
      9869179, 2, 79, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 179, 2, 3, 2, 5, 2, 197, 2, 3, 2, 149, 2,
      47, 2, 3, 2, 241, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 503, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2,
      107, 2, 81199, 2, 3, 2, 7, 2, 431, 2, 3, 2, 307, 2, 5, 2, 3, 2, 3701, 2, 7, 2, 3, 2, 5, 2,
      17, 2, 3, 2, 19, 2, 53, 2, 3, 2, 577, 2, 61, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2,
      5, 2, 122448839, 2, 3, 2, 17, 2, 7, 2, 3, 2, 47, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2,
      182641, 2, 3, 2, 5, 2, 2797, 2, 3, 2, 7, 2, 443, 2, 3, 2, 8093, 2, 29, 2, 3, 2, 14083, 2, 5,
      2, 3, 2, 1051, 2, 2903569, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 23, 2, 3, 2, 70373, 2, 17, 2,
      3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1693, 2, 37, 2, 3, 2, 29, 2,
      3272879, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 641, 2, 3, 2, 5, 2, 337, 2, 3, 2, 263, 2, 11, 2,
      3, 2, 475681, 2, 7, 2, 3, 2, 2475089, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2, 64811, 2, 3,
      2, 107201, 2, 919, 2, 3, 2, 7, 2, 1571, 2, 3, 2, 109, 2, 5, 2, 3, 2, 463, 2, 7, 2, 3, 2, 5,
      2, 73, 2, 3, 2, 56209, 2, 41, 2, 3, 2, 101, 2, 11, 2, 3, 2, 32569, 2, 5, 2, 3, 2, 7, 2, 23,
      2, 3, 2, 5, 2, 83, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 510707, 2, 3, 2, 61, 2, 5, 2, 3, 2,
      173099, 2, 113, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, 293, 2, 3, 2, 2679401,
      2, 5, 2, 3, 2, 137, 2, 41183, 2, 3, 2, 5, 2, 173, 2, 3, 2, 29, 2, 17, 2, 3, 2, 11, 2, 739,
      2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 197, 2, 2711, 2, 3, 2, 17,
      2, 59, 2, 3, 2, 19, 2, 5, 2, 3, 2, 257, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 977, 2, 197927,
      2, 3, 2, 40459499, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 756919, 2, 19, 2, 3, 2, 5, 2, 331, 2,
      3, 2, 844999, 2, 79, 2, 3, 2, 7, 2, 107, 2, 3, 2, 13, 2, 5, 2, 3, 2, 157, 2, 7, 2, 3, 2, 5,
      2, 11, 2, 3, 2, 118043, 2, 12853, 2, 3, 2, 53, 2, 13, 2, 3, 2, 103, 2, 5, 2, 3, 2, 7, 2,
      677, 2, 3, 2, 5, 2, 89, 2, 3, 2, 2371801, 2, 7, 2, 3, 2, 19, 2, 41, 2, 3, 2, 3329, 2, 5, 2,
      3, 2, 233, 2, 271, 2, 3, 2, 5, 2, 90067, 2, 3, 2, 7, 2, 11, 2, 3, 2, 113, 2, 2687, 2, 3, 2,
      37, 2, 5, 2, 3, 2, 73, 2, 373, 2, 3, 2, 5, 2, 13, 2, 3, 2, 67, 2, 38851, 2, 3, 2, 2027, 2,
      457, 2, 3, 2, 7, 2, 5, 2, 3, 2, 43, 2, 2819, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 31, 2, 3, 2,
      66533, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2, 13, 2, 5087, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2,
      3313, 2, 3, 2, 163, 2, 7, 2, 3, 2, 6263, 2, 5, 2, 3, 2, 4003, 2, 29, 2, 3, 2, 5, 2, 71, 2,
      3, 2, 47, 2, 1808887, 2, 3, 2, 7, 2, 17, 2, 3, 2, 107, 2, 5, 2, 3, 2, 61, 2, 7, 2, 3, 2, 5,
      2, 131, 2, 3, 2, 165553, 2, 281, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 7121,
      2, 3, 2, 5, 2, 151, 2, 3, 2, 15541, 2, 7, 2, 3, 2, 31, 2, 563, 2, 3, 2, 223, 2, 5, 2, 3, 2,
      244639, 2, 11, 2, 3, 2, 5, 2, 409, 2, 3, 2, 7, 2, 59, 2, 3, 2, 349279013, 2, 167, 2, 3, 2,
      11, 2, 5, 2, 3, 2, 79, 2, 17, 2, 3, 2, 5, 2, 3907, 2, 3, 2, 149211191, 2, 19, 2, 3, 2,
      1647404173, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1675759,
      2, 30689, 2, 3, 2]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_67 :
    ∀ y : ℕ, 101412319996363309069 < y → y < 101412319996363310923 → ¬ y.Prime :=
  composite_run 101412319996363309069 101412319996363310923
      [2, 3, 2, 7, 2, 5, 2, 3, 2, 83, 2, 1783, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 23, 2, 3, 2, 71,
      2, 1019, 2, 3, 2, 241, 2, 5, 2, 3, 2, 11, 2, 4063013, 2, 3, 2, 5, 2, 89, 2, 3, 2,
      3267169313, 2, 53, 2, 3, 2, 37, 2, 7, 2, 3, 2, 1255942657, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3,
      2, 5, 2, 173, 2, 3, 2, 611279, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2,
      51579947, 2, 7, 2, 3, 2, 5, 2, 4723, 2, 3, 2, 1321, 2, 1877, 2, 3, 2, 137939, 2, 38327, 2,
      3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 61, 2, 3, 2, 33564151, 2, 7, 2, 3, 2,
      493513879, 2, 11, 2, 3, 2, 101, 2, 5, 2, 3, 2, 29, 2, 23, 2, 3, 2, 5, 2, 116483, 2, 3, 2, 7,
      2, 19, 2, 3, 2, 50645731, 2, 47, 2, 3, 2, 1669, 2, 5, 2, 3, 2, 2797, 2, 17, 2, 3, 2, 5, 2,
      829014077, 2, 3, 2, 13, 2, 6907, 2, 3, 2, 23, 2, 832973, 2, 3, 2, 7, 2, 5, 2, 3, 2, 46261,
      2, 9839002907, 2, 3, 2, 5, 2, 7, 2, 3, 2, 15024359711, 2, 127, 2, 3, 2, 11, 2, 41, 2, 3, 2,
      163, 2, 5, 2, 3, 2, 19, 2, 122117, 2, 3, 2, 5, 2, 33613, 2, 3, 2, 1039, 2, 4049, 2, 3, 2,
      79, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 59, 2, 17, 2,
      3, 2, 7, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 347, 2, 7, 2, 3, 2, 5, 2, 5437, 2, 3, 2, 41, 2,
      9521, 2, 3, 2, 17, 2, 109, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2,
      5501, 2, 7, 2, 3, 2, 13, 2, 387743, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2,
      81973, 2, 3, 2, 7, 2, 13, 2, 3, 2, 643, 2, 281, 2, 3, 2, 701, 2, 5, 2, 3, 2, 2633, 2, 19, 2,
      3, 2, 5, 2, 44924021, 2, 3, 2, 919, 2, 11, 2, 3, 2, 43, 2, 97, 2, 3, 2, 7, 2, 5, 2, 3, 2,
      17, 2, 19232449, 2, 3, 2, 5, 2, 7, 2, 3, 2, 54819073, 2, 1420921, 2, 3, 2, 3919, 2, 29, 2,
      3, 2, 71, 2, 5, 2, 3, 2, 313, 2, 13, 2, 3, 2, 5, 2, 151, 2, 3, 2, 1607, 2, 453923, 2, 3, 2,
      19, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 139, 2, 113, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 43, 2,
      3, 2, 7, 2, 43009501, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3101069, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2,
      17, 2, 708225359, 2, 3, 2, 211, 2, 13, 2, 3, 2, 134681, 2, 5, 2, 3, 2, 7, 2, 157, 2, 3, 2,
      5, 2, 101, 2, 3, 2, 181, 2, 7, 2, 3, 2, 11, 2, 163, 2, 3, 2, 137, 2, 5, 2, 3, 2, 4924262731,
      2, 89, 2, 3, 2, 5, 2, 34939, 2, 3, 2, 7, 2, 15467, 2, 3, 2, 102735967, 2, 17, 2, 3, 2,
      56167, 2, 5, 2, 3, 2, 647, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 23, 2, 29, 2, 3, 2, 269, 2,
      19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 107, 2, 3718361, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 1184347,
      2, 3, 2, 911, 2, 271, 2, 3, 2, 283, 2, 5, 2, 3, 2, 13, 2, 883483, 2, 3, 2, 5, 2, 11, 2, 3,
      2, 29, 2, 7937, 2, 3, 2, 227, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2,
      2753, 2, 3, 2, 449, 2, 23, 2, 3, 2, 7, 2, 379, 2, 3, 2, 37, 2, 5, 2, 3, 2, 3167, 2, 7, 2, 3,
      2, 5, 2, 71, 2, 3, 2, 79, 2, 11, 2, 3, 2, 13, 2, 37339, 2, 3, 2, 541, 2, 5, 2, 3, 2, 7, 2,
      43, 2, 3, 2, 5, 2, 139, 2, 3, 2, 1087, 2, 7, 2, 3, 2, 401, 2, 3137, 2, 3, 2, 751, 2, 5, 2,
      3, 2, 16493, 2, 73, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 17, 2, 3, 2, 97, 2, 11, 2, 3, 2, 41,
      2, 5, 2, 3, 2, 19, 2, 421, 2, 3, 2, 5, 2, 67, 2, 3, 2, 11, 2, 33353, 2, 3, 2, 17, 2, 83, 2,
      3, 2, 7, 2, 5, 2, 3, 2, 2036129, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 666821, 2, 6247, 2, 3, 2,
      76207, 2, 61, 2, 3, 2, 3041, 2, 5, 2, 3, 2, 71, 2, 59, 2, 3, 2, 5, 2, 159899, 2, 3, 2, 263,
      2, 10973, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 18461, 2, 170773, 2, 3, 2, 5, 2,
      547, 2, 3, 2, 2677, 2, 181, 2, 3, 2, 7, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3,
      2, 5, 2, 3215777, 2, 3, 2, 281, 2, 1753, 2, 3, 2, 115807, 2, 211, 2, 3, 2, 11, 2, 5, 2, 3,
      2, 7, 2, 19, 2, 3, 2, 5, 2, 41, 2, 3, 2, 13, 2, 7, 2, 3, 2, 1463359, 2, 23, 2, 3, 2, 19919,
      2, 5, 2, 3, 2, 59, 2, 97, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 1531, 2, 3, 2, 7499, 2, 37, 2,
      3, 2, 31, 2, 5, 2, 3, 2, 11, 2, 4813, 2, 3, 2, 5, 2, 1347987031, 2, 3, 2, 17, 2, 644912461,
      2, 3, 2, 19, 2, 114199, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 471187, 2, 3, 2, 5, 2, 7, 2, 3, 2,
      151, 2, 11, 2, 3, 2, 12269, 2, 972581, 2, 3, 2, 73, 2, 5, 2, 3, 2, 389, 2, 757, 2, 3, 2, 5,
      2, 1063, 2, 3, 2, 439, 2, 124799, 2, 3, 2, 48131, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 47, 2,
      103, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43801, 2, 530377, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 5, 2,
      3, 2, 479, 2, 7, 2, 3, 2, 5, 2, 6323, 2, 3, 2, 11, 2, 13, 2, 3, 2, 37, 2, 113, 2, 3, 2, 23,
      2, 5, 2, 3, 2, 7, 2, 4616371, 2, 3, 2, 5, 2, 6217, 2, 3, 2, 43, 2, 7, 2, 3, 2, 2319482471,
      2, 19, 2, 3, 2, 29, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 317, 2, 3, 2, 7, 2, 41, 2, 3,
      2, 11, 2, 67, 2, 3, 2, 373, 2, 5, 2, 3, 2, 120175073, 2, 13, 2, 3, 2, 5, 2, 8287, 2, 3, 2,
      4657956923, 2, 13721, 2, 3, 2, 71693, 2, 2213, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4651, 2, 11, 2, 3,
      2, 5, 2, 7, 2, 3, 2, 107, 2, 2699, 2, 3, 2, 116292269, 2, 3023, 2, 3, 2, 11, 2, 5, 2, 3, 2,
      81937, 2, 6581, 2, 3, 2, 5, 2, 47, 2, 3, 2, 23, 2, 17, 2, 3, 2, 337, 2, 7, 2, 3, 2, 139, 2,
      5, 2, 3, 2, 223577, 2, 2413573, 2, 3, 2, 5, 2, 11, 2, 3, 2, 8923, 2, 2521, 2, 3, 2, 7, 2,
      3036937, 2, 3, 2, 59, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 102983, 2, 3, 2, 13, 2, 79, 2,
      3, 2, 29, 2, 5613832453, 2, 3, 2, 4783, 2, 5, 2, 3, 2, 7, 2, 2221, 2, 3, 2, 5, 2, 13, 2, 3,
      2, 47, 2, 7, 2, 3, 2, 1583, 2, 223, 2, 3, 2, 2549, 2, 5, 2, 3, 2, 266723, 2, 457, 2, 3, 2,
      5, 2, 19, 2, 3, 2, 7, 2, 193, 2, 3, 2, 5764529777, 2, 1472837, 2, 3, 2, 251, 2, 5, 2, 3, 2,
      13, 2, 40307249, 2, 3, 2, 5, 2, 31, 2, 3, 2, 173, 2, 37, 2, 3, 2, 1481, 2, 11, 2, 3, 2, 7,
      2, 5, 2, 3, 2, 61, 2, 1439, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 67, 2, 167, 2, 3,
      2, 19, 2, 5, 2, 3, 2, 8543, 2, 5021, 2, 3, 2, 5, 2, 17, 2, 3, 2, 73, 2, 671219, 2, 3, 2, 13,
      2, 7, 2, 3, 2, 103, 2, 5, 2, 3, 2, 13697, 2, 19, 2, 3, 2, 5, 2, 163, 2, 3, 2, 17, 2, 13, 2,
      3, 2, 7, 2, 2551, 2, 3, 2, 397, 2, 5, 2, 3, 2, 863, 2, 7, 2, 3, 2, 5, 2, 2351, 2, 3, 2, 31,
      2, 97, 2, 3, 2, 23, 2, 47, 2, 3, 2, 1453, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 16433, 2,
      3, 2, 37, 2, 7, 2, 3, 2, 19, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7621, 2, 13, 2, 3, 2, 5, 2,
      109, 2, 3, 2, 7, 2, 31, 2, 3, 2, 181, 2, 89, 2, 3, 2, 17, 2, 5, 2, 3, 2, 257, 2, 3889, 2, 3,
      2, 5, 2, 11, 2, 3, 2, 86927, 2, 643, 2, 3, 2, 592661, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11,
      2, 3779, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3541, 2, 269, 2, 3, 2, 43, 2, 13, 2, 3, 2, 361819889, 2,
      5, 2, 3, 2, 1870951, 2, 17, 2, 3, 2, 5, 2, 2053, 2, 3, 2, 19, 2, 11, 2, 3, 2, 983, 2, 7, 2,
      3, 2, 271, 2, 5, 2, 3, 2, 53, 2, 10301, 2, 3, 2, 5, 2, 127, 2, 3, 2, 13, 2, 4729, 2, 3, 2,
      7, 2, 19, 2, 3, 2, 362157293, 2, 5, 2, 3, 2, 859, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2,
      46557517, 2, 43, 2, 3, 2, 41, 2, 11, 2, 3, 2, 211, 2, 5, 2, 3, 2, 7, 2, 22315721, 2, 3, 2,
      5, 2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 89, 2, 31, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2, 29, 2,
      3, 2, 5, 2, 79, 2, 3, 2, 7, 2]
    (by decide +kernel) (by decide +kernel)

theorem use_run {a b k l m : ℕ}
    (ha : 2 ≤ a) (hbound : a < 2 ^ (k + 3)) (hlen : a + (l ^ 2 + 2) / 3 ≤ b)
    (he : ∀ y : ℕ, a < y → y < b → ¬ y.Prime) (hk : k ≤ m) (hl : m ≤ l) :
    ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
      ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime := by
  refine ⟨a, ha, hbound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro y hy hyb
  have hsq := Nat.pow_le_pow_left hl 2
  exact he y hy (by omega)

theorem lower_all (m : ℕ) (hm : 5 ≤ m) (lo : 75 ≤ m → H2) :
    ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
      ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime := by
  by_cases h6 : m ≤ 6
  · exact use_run (k := 5) (by decide) (by decide) (by decide) run_5 (by omega) h6
  by_cases h7 : m ≤ 7
  · exact use_run (k := 7) (by decide) (by decide) (by decide) run_7 (by omega) h7
  by_cases h10 : m ≤ 10
  · exact use_run (k := 8) (by decide) (by decide) (by decide) run_8 (by omega) h10
  by_cases h11 : m ≤ 11
  · exact use_run (k := 11) (by decide) (by decide) (by decide) run_11 (by omega) h11
  by_cases h14 : m ≤ 14
  · exact use_run (k := 12) (by decide) (by decide) (by decide) run_12 (by omega) h14
  by_cases h16 : m ≤ 16
  · exact use_run (k := 15) (by decide) (by decide) (by decide) run_15 (by omega) h16
  by_cases h18 : m ≤ 18
  · exact use_run (k := 17) (by decide) (by decide) (by decide) run_17 (by omega) h18
  by_cases h21 : m ≤ 21
  · exact use_run (k := 19) (by decide) (by decide) (by decide) run_19 (by omega) h21
  by_cases h25 : m ≤ 25
  · exact use_run (k := 22) (by decide) (by decide) (by decide) run_22 (by omega) h25
  by_cases h29 : m ≤ 29
  · exact use_run (k := 26) (by decide) (by decide) (by decide) run_26 (by omega) h29
  by_cases h32 : m ≤ 32
  · exact use_run (k := 30) (by decide) (by decide) (by decide) run_30 (by omega) h32
  by_cases h37 : m ≤ 37
  · exact use_run (k := 33) (by decide) (by decide) (by decide) run_33 (by omega) h37
  by_cases h42 : m ≤ 42
  · exact use_run (k := 38) (by decide) (by decide) (by decide) run_38 (by omega) h42
  by_cases h48 : m ≤ 48
  · exact use_run (k := 43) (by decide) (by decide) (by decide) run_43 (by omega) h48
  by_cases h58 : m ≤ 58
  · exact use_run (k := 49) (by decide) (by decide) (by decide) run_49 (by omega) h58
  by_cases h66 : m ≤ 66
  · exact use_run (k := 59) (by decide) (by decide) (by decide) run_59 (by omega) h66
  by_cases h74 : m ≤ 74
  · exact use_run (k := 67) (by decide) (by decide) (by decide) run_67 (by omega) h74
  exact lo (by omega) m (by omega)

/-- Bracket each starting point by a later prime and an earlier empty interval.
The four small intervals before the first dyadic block do not need tail estimates. -/
theorem bracket (p : ℕ) (hp : 3 ≤ p) (hu : 2 ^ 24 ≤ p → H1) (hl : 2 ^ 78 ≤ p → H2) :
    ∃ r : ℕ, (∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 2 * r) ∧
      ∃ x : ℕ, 2 ≤ x ∧ x < p ∧ ∀ y : ℕ, x < y → y < x + r → ¬ y.Prime := by
  by_cases h7 : p < 7
  · exact ⟨1, cover_base1 p hp h7, 2, by decide, hp, by intro y hy h; omega⟩
  by_cases h23 : p < 23
  · exact ⟨2, cover_base2 p (by omega) h23, 3, by decide, by omega,
      composite_run 3 5 [2] (by decide) (by decide)⟩
  by_cases h113 : p < 113
  · exact ⟨4, cover_base3 p (by omega) h113, 7, by decide, by omega,
      composite_run 7 11 [2,3,2] (by decide) (by decide)⟩
  by_cases h256 : p < 256
  · exact ⟨8, cover_base4 p (by omega) h256, 89, by decide, by omega,
      composite_run 89 97 [2,7,2,3,2,5,2] (by decide) (by decide)⟩
  let m := Nat.log 2 p - 3
  have hlog : 8 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hm : 5 ≤ m := by unfold m; omega
  have ha : 2 ^ (m + 3) ≤ p := by
    rw [show m + 3 = Nat.log 2 p by unfold m; omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have hb : p < 2 ^ (m + 4) := by
    rw [show m + 4 = (Nat.log 2 p).succ by unfold m; omega]
    exact Nat.lt_pow_succ_log_self (by decide) p
  have up := upper_all m hm (fun h => hu ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 24 ≤ m + 3 by omega)).trans ha)) p ha hb
  obtain ⟨x, hx, hxp, he⟩ := lower_all m hm (fun h => hl ((Nat.pow_le_pow_right
    (by decide : 0 < 2) (show 78 ≤ m + 3 by omega)).trans ha))
  exact ⟨_, up, x, hx, hxp.trans_le ha, he⟩

theorem local_bound {n k : ℕ} (hk : IsRecord k) (he : gap k = recordGap (n + 1))
    (hu : 2 ^ 24 ≤ Nat.nth Nat.Prime k → H1) (hl : 2 ^ 78 ≤ Nat.nth Nat.Prime k → H2) :
    recordGap (n + 1) ≤ 2 * recordGap n := by
  obtain ⟨r, ⟨q, hq, hpq, hqr⟩, x, hx, hxp, hrun⟩ := bracket _ (record_start he) hu hl
  obtain ⟨j, hj, hr⟩ := gap_of_empty hx hrun
  have hprev := earlier_bound hk he (hj.trans_lt hxp)
  rw [← he]
  exact (gap_of_prime hq hpq hqr).trans (Nat.mul_le_mul_left 2 (hr.trans hprev))

/-- Unconditional bound for every successor record starting below 2^24. -/
theorem checked_prefix {n k : ℕ} (hk : IsRecord k) (he : gap k = recordGap (n + 1))
    (hp : Nat.nth Nat.Prime k < 16777216) : recordGap (n + 1) ≤ 2 * recordGap n := by
  apply local_bound hk he
  · intro h; norm_num at h; omega
  · intro h; norm_num at h; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053695.main := by
  intro hu hl n
  obtain ⟨k, hk, he⟩ := Nat.nth_mem_of_infinite records_infinite (n + 1)
  exact local_bound hk he (fun _ => hu) (fun _ => hl)

end OMA.R_oeis_a053695_R2

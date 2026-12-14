import OMAReductions.R_oeis_a276495_R1

open OMA.S_oeis_a276495

private def factorial255 : ℕ := 3350850684932979117652665123754814942022584063591740702576779884286208799035732771005626138126763314259280802118502282445926550135522251856727692533193070412811083330325659322041700029792166250734253390513754466045711240338462701034020262992581378423147276636643647155396305352541105541439434840109915068285430675068591638581980604162940383356586739198268782104924614076605793562865241982176207428620969776803149467431386807972438247689158656000000000000000000000000000000000000000000000000000000000000000

private theorem factorial255_eq : factorial255 = Nat.factorial 255 := by decide +kernel

private def smallPrime (p : ℕ) : Bool :=
  if p ≤ 255 then decide p.Prime else decide (p.gcd factorial255 = 1)

private theorem smallPrime_sound {p : ℕ} (hbound : p < 65536)
    (h : smallPrime p = true) : p.Prime := by
  unfold smallPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    have hgcd : p.gcd factorial255 = 1 := of_decide_eq_true h
    by_contra hnonprime
    have hfac := Nat.minFac_prime (n := p) (by omega)
    have hsq := Nat.minFac_sq_le_self (n := p) (by omega) hnonprime
    have hle : p.minFac ≤ 255 := by
      by_contra! hlt
      have := (Nat.pow_le_pow_left (by omega : 256 ≤ p.minFac) 2).trans hsq
      omega
    have hdvd : p.minFac ∣ factorial255 := by
      rw [factorial255_eq]
      exact Nat.dvd_factorial hfac.pos hle
    have hone := Nat.dvd_gcd (Nat.minFac_dvd p) hdvd
    rw [hgcd] at hone
    exact hfac.not_dvd_one hone

private def exceptionalWitnesses : List (ℕ × ℕ) := [
  (3181, 60), (3967, 18), (5617, 16), (7747, 18), (7913, 43),
  (11437, 32), (11993, 19), (13973, 27), (14101, 24), (14231, 17),
  (14489, 19), (16117, 18), (16849, 26), (18391, 28), (18611, 27),
  (19583, 19), (19819, 22), (21289, 26), (21683, 27), (21893, 75),
  (22147, 16), (22817, 17), (23651, 17), (24943, 18), (25829, 17),
  (27197, 17), (27437, 21), (28057, 18), (29101, 20), (29971, 16),
  (29977, 22), (30409, 30), (30587, 17)]

/- The small search considers all subtractions with exponent below 15,
   and additions with exponent at most 15. -/
private def checkedAt (n : ℕ) : Bool :=
  if n < 31951 then
    ((List.range 15).any fun k => smallPrime (n - 2 ^ k)) ||
    ((List.range 15).any fun k => smallPrime (n + 2 ^ (k + 1))) ||
    exceptionalWitnesses.any (fun nk => decide (nk.1 = n))
  else true

private def checkedBlock (b : ℕ) : Bool :=
  (List.range 256).all fun j => checkedAt (2 * (256 * b + j) + 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H3.lean
-- The Pratt checker is reused from the published Lean proof above.
private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨71153, 3, [2, 2, 2, 2, 4447]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨87683, 2, [2, 7, 6263]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨95507, 2, [2, 17, 53, 53]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨145303, 5, [2, 3, 61, 397]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨153889, 11, [2, 2, 2, 2, 2, 3, 7, 229]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨154723, 7, [2, 3, 107, 241]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨156901, 6, [2, 2, 3, 5, 5, 523]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨158269, 2, [2, 2, 3, 11, 11, 109]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨161659, 2, [2, 3, 3, 7, 1283]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨266111, 17, [2, 5, 13, 23, 89]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨269891, 2, [2, 5, 137, 197]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨13913, 3, [2, 2, 2, 37, 47]⟩,
  ⟨278261, 2, [2, 2, 5, 13913]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨287087, 5, [2, 23, 79, 79]⟩,
  ⟨1451, 2, [2, 5, 5, 29]⟩,
  ⟨290201, 3, [2, 2, 2, 5, 5, 1451]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨536281, 13, [2, 2, 2, 3, 5, 41, 109]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨538777, 5, [2, 2, 2, 3, 3, 7, 1069]⟩,
  ⟨6043, 5, [2, 3, 19, 53]⟩,
  ⟨543871, 12, [2, 3, 3, 5, 6043]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨269419, 3, [2, 3, 83, 541]⟩,
  ⟨1077677, 2, [2, 2, 269419]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨2124589, 2, [2, 2, 3, 47, 3767]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨191551, 3, [2, 3, 5, 5, 1277]⟩,
  ⟨4214123, 2, [2, 11, 191551]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨5867, 5, [2, 7, 419]⟩,
  ⟨105607, 3, [2, 3, 3, 5867]⟩,
  ⟨4224281, 3, [2, 2, 2, 5, 105607]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨8329, 7, [2, 2, 2, 3, 347]⟩,
  ⟨349819, 2, [2, 3, 7, 8329]⟩,
  ⟨4197829, 2, [2, 2, 3, 349819]⟩,
  ⟨16791317, 2, [2, 2, 4197829]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨4195357, 2, [2, 2, 3, 11, 37, 859]⟩,
  ⟨67125713, 3, [2, 2, 2, 2, 4195357]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1823, 5, [2, 911]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
  ⟨67130153, 3, [2, 2, 2, 1823, 4603]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨74573, 2, [2, 2, 103, 181]⟩,
  ⟨447439, 6, [2, 3, 74573]⟩,
  ⟨134231701, 6, [2, 2, 3, 5, 5, 447439]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨1242929, 3, [2, 2, 2, 2, 131, 593]⟩,
  ⟨22372723, 2, [2, 3, 3, 1242929]⟩,
  ⟨134236339, 2, [2, 3, 22372723]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨2063, 5, [2, 1031]⟩,
  ⟨134239411, 3, [2, 3, 3, 3, 5, 241, 2063]⟩,
  ⟨1024633, 5, [2, 2, 2, 3, 3, 7, 19, 107]⟩,
  ⟨268453847, 5, [2, 131, 1024633]⟩,
  ⟨135851, 2, [2, 5, 5, 11, 13, 19]⟩,
  ⟨271703, 5, [2, 135851]⟩,
  ⟨543407, 5, [2, 271703]⟩,
  ⟨1073772233, 3, [2, 2, 2, 13, 19, 543407]⟩,
  ⟨49853, 2, [2, 2, 11, 11, 103]⟩,
  ⟨99707, 2, [2, 49853]⟩,
  ⟨4294978733, 2, [2, 2, 11, 11, 89, 99707]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨19709, 2, [2, 2, 13, 379]⟩,
  ⟨39419, 2, [2, 19709]⟩,
  ⟨2680493, 2, [2, 2, 17, 39419]⟩,
  ⟨5360987, 2, [2, 2680493]⟩,
  ⟨8796093030121, 14, [2, 2, 2, 3, 5, 11, 11, 113, 5360987]⟩,
  ⟨2153, 3, [2, 2, 2, 269]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨33791, 7, [2, 5, 31, 109]⟩,
  ⟨7159028843, 5, [2, 7, 37, 409, 33791]⟩,
  ⟨357951442151, 7, [2, 5, 5, 7159028843]⟩,
  ⟨16954728008924267, 2, [2, 11, 2153, 357951442151]⟩,
  ⟨1152921504606850157, 2, [2, 2, 17, 16954728008924267]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨9521, 3, [2, 2, 2, 2, 5, 7, 17]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨1624429, 2, [2, 2, 3, 3, 3, 13, 13, 89]⟩,
  ⟨6497717, 2, [2, 2, 1624429]⟩,
  ⟨311890417, 5, [2, 2, 2, 2, 3, 6497717]⟩,
  ⟨37778931862957161731461, 7, [2, 2, 3, 5, 73, 167, 9521, 17393, 311890417]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificatesChecked : checkAll certificates [] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem witnessesChecked :
    exceptionalWitnesses.all (fun nk =>
      decide (1 ≤ nk.2 ∧ nk.2 ≤ 75) &&
        (certificates.map Certificate.prime).contains (nk.1 + 2 ^ nk.2)) = true := by
  decide +kernel

private theorem exceptionalPrime {nk : ℕ × ℕ} (h : nk ∈ exceptionalWitnesses) :
    1 ≤ nk.2 ∧ nk.2 ≤ 75 ∧ (nk.1 + 2 ^ nk.2).Prime := by
  have hw := List.all_eq_true.mp witnessesChecked nk h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hw
  exact ⟨hw.1.1, hw.1.2, checkAll_sound certificates [] (by simp) certificatesChecked _ hw.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem allBlocksChecked (b : ℕ) (hb : b < 63) : checkedBlock b = true := by
  interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a276495_R1.H2 := by
  intro n hn hpol
  obtain ⟨i, hn_eq⟩ := hpol.1
  let b := i / 256
  let j := i % 256
  have hb : b < 63 := by
    dsimp [b]
    omega
  have hj : j ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hindex : 256 * b + j = i := Nat.div_add_mod i 256
  have hcovered := List.all_eq_true.mp (allBlocksChecked b hb) j hj
  rw [hindex, ← hn_eq] at hcovered
  simp only [checkedAt, if_pos hn, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    or_assoc] at hcovered
  rcases hcovered with ⟨k, _, hprime⟩ | ⟨k, hk, hprime⟩ | ⟨nk, hnk, heq⟩
  · have hp := smallPrime_sound ((Nat.sub_le n _).trans_lt (by omega)) hprime
    have hle : 2 ^ k ≤ n := by
      have := hp.two_le
      omega
    exact (hpol.2 _ k hp (Nat.sub_add_cancel hle).symm).elim
  · have hkle : k + 1 ≤ 15 := List.mem_range.mp hk
    have hpow : 2 ^ (k + 1) ≤ (32768 : ℕ) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkle
    exact ⟨k + 1, Nat.succ_pos k, by omega, smallPrime_sound (by omega) hprime⟩
  · obtain ⟨hpos, hmax, hp⟩ := exceptionalPrime hnk
    exact ⟨nk.2, hpos, hmax, heq ▸ hp⟩

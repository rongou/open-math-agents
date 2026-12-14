import OMAReductions.R_oeis_a107360_R1

/-!
# A simultaneous Euler test for OEIS A107360

Write M = 2^p - 1, W = (2^p + 1)/3 and N = M W. Since M - 1 = 3 (W - 1),
there is a single Fermat test modulo N for the pair. Testing just the prime
bases up to sqrt M is both necessary and sufficient. In the forward direction
we can do better at base 3: one fewer squaring gives a prescribed residue
modulo N, with the sign at W determined by p modulo 6.

The finite part uses the kernel to check the repeated squarings. The two
remaining searches concern only primes passing the prescribed residue test.
-/

namespace OMA.R_oeis_a107360_R1_H3_R2

open OMA.S_oeis_a107360

lemma wagstaff_eq {p : ℕ} (h : Odd p) : (2^p + 1) / 3 * 3 = 2^p + 1 := by
  apply Nat.div_mul_cancel
  simpa using h.nat_add_dvd_pow_add_pow (x := 2) (y := 1)

lemma size_bounds {p : ℕ} (hp : 5 ≤ p) :
    3 < (2^p + 1)/3 ∧ (2^p + 1)/3 < 2^p - 1 ∧ 2^p - 1 < ((2^p + 1)/3)^2 := by
  have h : 32 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have h' : 10 ≤ (2^p + 1)/3 := by omega
  refine ⟨by omega, by omega, ?_⟩
  have : 2^p - 1 < 4 * ((2^p + 1)/3) := by omega
  exact this.trans_le (by rw [sq]; gcongr; omega)

lemma common_test (p a : ℕ) (ho : Odd p) (hm : (2^p - 1).Prime)
    (hw : ((2^p+1)/3).Prime) :
    a^(2^p) ≡ a^2 [MOD (2^p - 1) * ((2^p+1)/3)] := by
  have he := wagstaff_eq ho
  have hw2 := hw.two_le
  have hc := hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw.pos (by omega))
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_pow]
    apply Int.ModEq.pow_eq_pow hm _ (by omega) (by decide)
    exact dvd_of_eq (by omega)
  · rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_pow]
    apply Int.ModEq.pow_eq_pow hw _ (by omega) (by decide)
    exact ⟨3, by omega⟩

/-- A composite component supplies a prime base at which the joint test fails.
Conversely no prime base in the indicated range can divide a prime component. -/
lemma joint_iff {p : ℕ} (hp : 5 ≤ p) (ho : Odd p) :
    ((2^p - 1).Prime ∧ ((2^p+1)/3).Prime) ↔
      ∀ q : ℕ, q.Prime → q^2 ≤ 2^p - 1 →
        q^(2^p-2) ≡ 1 [MOD (2^p - 1) * ((2^p+1)/3)] := by
  obtain ⟨hw3, hwm, hsq⟩ := size_bounds hp
  have he := wagstaff_eq ho
  constructor
  · rintro ⟨hm, hw⟩ q hq hq2
    have hqw : q < (2^p+1)/3 := by
      by_contra! h
      exact (not_le_of_gt (hq2.trans_lt hsq)) (Nat.pow_le_pow_left h _)
    have hc := hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw.pos hwm)
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    have aux (n : ℕ) (hn : n.Prime) (hlt : q < n) :
        q^(n-1) ≡ 1 [MOD n] :=
      Nat.ModEq.pow_card_sub_one_eq_one hn
        (hn.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hlt)).symm
    constructor
    · convert aux _ hm (hqw.trans hwm) using 2
      omega
    · have h := (aux _ hw hqw).pow 3
      rw [← pow_mul, one_pow, show ((2^p+1)/3 - 1) * 3 = 2^p-2 by omega] at h
      exact h
  · intro test
    have aux (n : ℕ) (hn : 1 < n) (hle : n ≤ 2^p-1)
        (hd : n ∣ (2^p-1) * ((2^p+1)/3)) : n.Prime := by
      by_contra h
      have hq := Nat.minFac_prime (by omega : n ≠ 1)
      have ht := test _ hq ((Nat.minFac_sq_le_self (by omega) h).trans hle)
      have hd' := (Nat.minFac_dvd n).trans hd
      have hzero : n.minFac ^ (2^p-2) ≡ 0 [MOD n.minFac] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
      exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp ((ht.of_dvd hd').symm.trans hzero))
    exact ⟨aux _ (by omega) le_rfl (dvd_mul_right _ _),
      aux _ (by omega) hwm.le (dvd_mul_left _ _)⟩

lemma half_power {p : ℕ} (hp : 5 ≤ p) : 2^(p-1) * 2 = 2^p := by
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]

lemma mersenne_three {p : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hm : (2^p-1).Prime) :
    (3 : ZMod (2^p-1))^(2^(p-1)) = -3 := by
  let : Fact (mersenne p).Prime := ⟨hm⟩
  have h := legendreSym.eq_pow (mersenne p) 3
  rw [legendreSym_mersenne_three (by omega) ho] at h
  have he := half_power hp
  have := hm.two_le
  have h1 : 2^(p-1) = mersenne p / 2 + 1 := by unfold mersenne; omega
  rw [h1, pow_succ]
  push_cast at h
  change (3 : ZMod (mersenne p)) ^ (mersenne p / 2) * 3 = -3
  rw [← h]
  ring

lemma wagstaff_mod {p : ℕ} (r : ℕ) (hr : p % 6 = r) :
    2^p ≡ 2^r [MOD 9] := by
  have he : p = r + 6 * (p/6) := by omega
  calc
    2^p = 2^r * (2^6)^(p/6) := by rw [← pow_mul, ← pow_add, ← he]
    _ ≡ 2^r * 1^(p/6) [MOD 9] :=
      ((show 2^6 ≡ 1 [MOD 9] by decide).pow _).mul_left _
    _ = _ := by simp

lemma wagstaff_three {p : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hw : ((2^p+1)/3).Prime)
    (hr : p % 6 = 1 ∨ p % 6 = 5) :
    (3 : ZMod ((2^p+1)/3))^(2^(p-1)) = if p % 6 = 1 then -3 else 3 := by
  let w := (2^p+1)/3
  let : Fact w.Prime := ⟨hw⟩
  have he := wagstaff_eq ho
  have h4 : w % 4 = 3 := by
    have h : 4 ∣ 2^p := pow_dvd_pow 2 (by omega : 2 ≤ p)
    have h0 := Nat.mod_eq_zero_of_dvd h
    dsimp [w]; omega
  have hx : 2^(p-1) = w / 2 * 3 + 1 := by
    have := half_power hp
    dsimp [w] at *
    omega
  have h := legendreSym.eq_pow w 3
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
    legendreSym.quadratic_reciprocity_three_mod_four (by decide) h4, legendreSym.mod] at h
  change (3 : ZMod w) ^ (2^(p-1)) = _
  rw [hx, pow_succ, pow_mul]
  rcases hr with hr | hr
  · have hh : 2^p % 9 = 2 := wagstaff_mod 1 hr
    have hm : (w : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
      have ht := Nat.mod_add_div (2^p) 9
      rw [hh] at ht
      have hu : w = 3 * (2^p / 9) + 1 := by dsimp [w]; omega
      rw [hu]
      push_cast
      omega
    rw [hm, show legendreSym 3 1 = 1 by rfl] at h
    push_cast at h
    rw [if_pos hr, ← h]
    ring
  · have hh : 2^p % 9 = 5 := wagstaff_mod 5 hr
    have hm : (w : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      have ht := Nat.mod_add_div (2^p) 9
      rw [hh] at ht
      have hu : w = 3 * (2^p / 9) + 2 := by dsimp [w]; omega
      rw [hu]
      push_cast
      omega
    rw [hm, show legendreSym 3 2 = -1 by rfl] at h
    push_cast at h
    rw [if_neg (by omega), ← h]
    ring

/-- The extra squaring in the Fermat test loses the distinction between the
two signs. Retain both signs, combined into a single divisibility. -/
lemma prescribed {p : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hm : (2^p-1).Prime)
    (hw : ((2^p+1)/3).Prime) (hr : p % 6 = 1 ∨ p % 6 = 5) :
    (2^p-1) * ((2^p+1)/3) ∣
      3^(2^(p-1)) + (if p % 6 = 1 then 3 else 3 * 2^p) := by
  obtain ⟨_, hwm, _⟩ := size_bounds hp
  have hc := hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw.pos hwm)
  apply hc.mul_dvd_of_dvd_of_dvd
  · have h : (2 : ZMod (2^p-1))^p = 1 := by
      have hh := ZMod.natCast_self (2^p-1)
      rw [Nat.cast_sub (by have := hm.two_le; omega), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at hh
      exact hh
    rw [← ZMod.natCast_eq_zero_iff]
    split <;> push_cast <;> rw [mersenne_three hp ho hm] <;> simp [h]
  · have h : (2 : ZMod ((2^p+1)/3))^p = -1 := by
      have hh := (ZMod.natCast_eq_zero_iff (2^p+1) ((2^p+1)/3)).mpr ⟨3, (wagstaff_eq ho).symm⟩
      push_cast at hh
      exact eq_neg_of_add_eq_zero_left hh
    rw [← ZMod.natCast_eq_zero_iff]
    by_cases h1 : p % 6 = 1
    · rw [if_pos h1]
      push_cast
      rw [wagstaff_three hp ho hw hr, if_pos h1, neg_add_cancel]
    · rw [if_neg h1]
      push_cast
      rw [wagstaff_three hp ho hw hr, if_neg h1, h]
      ring

/-- The kernel needs only modular squarings, never the full double exponential. -/
lemma squarings (n k : ℕ) (hn : 3 < n) :
    Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x ^ 2 % n) k =
      3^(2^k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hn]
  | succ k ih =>
    change (Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x ^ 2 % n) k)^2 % n = _
    rw [ih, pow_succ (2 : ℕ) k, pow_mul, ← Nat.pow_mod]

lemma test_values {p : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hm : (2^p-1).Prime)
    (hw : ((2^p+1)/3).Prime) (hr : p % 6 = 1 ∨ p % 6 = 5) :
    3^(2^(p-1)) % (2^p-1) = (2^p-1) - 3 ∧
    (3^(2^(p-1)) % ((2^p+1)/3) = (2^p+1)/3 - 3 ∨
     3^(2^(p-1)) % ((2^p+1)/3) = 3) := by
  obtain ⟨hw3, hwm, _⟩ := size_bounds hp
  have neg (n : ℕ) (hn : 3 < n) (h : (3 : ZMod n)^(2^(p-1)) = -3) :
      3^(2^(p-1)) % n = n - 3 := by
    refine Nat.mod_eq_of_modEq ?_ (by omega)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_sub hn.le,
      ZMod.natCast_self, zero_sub, Nat.cast_ofNat, h]
  refine ⟨neg _ (by omega) (mersenne_three hp ho hm), ?_⟩
  have h := wagstaff_three hp ho hw hr
  split at h
  · exact Or.inl (neg _ hw3 h)
  · right
    apply Nat.mod_eq_of_modEq _ hw3
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h

lemma prime_residues {p : ℕ} (hp : 5 ≤ p) (h : p.Prime) (ho : Odd p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have ht : ¬ 3 ∣ p := fun hd => by
    rcases h.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega
  obtain ⟨k, hk⟩ := ho
  omega

lemma sieve {p : ℕ} (h : p.Prime) (hp : 61 < p) :
    p.gcd 117288381359406970983270 = 1 := by
  apply Nat.Coprime.gcd_eq_one
  rw [show 117288381359406970983270 =
    2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61 by decide]
  simp only [Nat.coprime_mul_iff_right]
  repeat' apply And.intro
  all_goals exact Nat.coprime_of_lt_prime (by decide) (by omega) h

lemma verify_interval (s len : ℕ)
    (cert : (List.range' s len).all (fun p =>
      let m := 2^p - 1
      let w := (2^p+1)/3
      (p > 61 && p.gcd 117288381359406970983270 != 1) ||
      [5,7,13,17,19,31,61,127].contains p ||
      Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x ^ 2 % m) (p-1) != m - 3 ||
      (let a := Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x ^ 2 % w) (p-1)
       a != w - 3 && a != 3)) = true)
    (p : ℕ) (hp : 5 ≤ p) (hs : s ≤ p) (hl : p < s + len) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] := by
  have h := List.all_eq_true.mp cert p (List.mem_range'_1.mpr ⟨hs, hl⟩)
  have hpr : p.Prime := Nat.Prime.of_mersenne hm
  obtain ⟨hw3, hwm, _⟩ := size_bounds hp
  obtain ⟨hM, hW⟩ := test_values hp ho hm hw (prime_residues hp hpr ho)
  have hg : (decide (p > 61) && p.gcd 117288381359406970983270 != 1) = false := by
    by_cases h61 : 61 < p
    · simp [sieve hpr h61]
    · simp [show ¬ p > 61 from h61]
  simp only [hg, Bool.false_or, squarings _ _ hw3, squarings _ _ (hw3.trans hwm), hM] at h
  rcases hW with e | e <;> simpa [e] using h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_5 (p : ℕ) (hp : 5 ≤ p) (hs : 5 ≤ p) (hl : p < 129) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 5 124 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_129 (p : ℕ) (hp : 5 ≤ p) (hs : 129 ≤ p) (hl : p < 257) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 129 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_257 (p : ℕ) (hp : 5 ≤ p) (hs : 257 ≤ p) (hl : p < 385) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 257 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_385 (p : ℕ) (hp : 5 ≤ p) (hs : 385 ≤ p) (hl : p < 513) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 385 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_513 (p : ℕ) (hp : 5 ≤ p) (hs : 513 ≤ p) (hl : p < 641) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 513 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_641 (p : ℕ) (hp : 5 ≤ p) (hs : 641 ≤ p) (hl : p < 769) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 641 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_769 (p : ℕ) (hp : 5 ≤ p) (hs : 769 ≤ p) (hl : p < 897) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 769 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_897 (p : ℕ) (hp : 5 ≤ p) (hs : 897 ≤ p) (hl : p < 1025) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 897 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1025 (p : ℕ) (hp : 5 ≤ p) (hs : 1025 ≤ p) (hl : p < 1153) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1025 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1153 (p : ℕ) (hp : 5 ≤ p) (hs : 1153 ≤ p) (hl : p < 1281) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1153 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1281 (p : ℕ) (hp : 5 ≤ p) (hs : 1281 ≤ p) (hl : p < 1409) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1281 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1409 (p : ℕ) (hp : 5 ≤ p) (hs : 1409 ≤ p) (hl : p < 1537) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1409 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1537 (p : ℕ) (hp : 5 ≤ p) (hs : 1537 ≤ p) (hl : p < 1665) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1537 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1665 (p : ℕ) (hp : 5 ≤ p) (hs : 1665 ≤ p) (hl : p < 1793) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1665 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1793 (p : ℕ) (hp : 5 ≤ p) (hs : 1793 ≤ p) (hl : p < 1921) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1793 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_1921 (p : ℕ) (hp : 5 ≤ p) (hs : 1921 ≤ p) (hl : p < 2049) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 1921 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2049 (p : ℕ) (hp : 5 ≤ p) (hs : 2049 ≤ p) (hl : p < 2177) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2049 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2177 (p : ℕ) (hp : 5 ≤ p) (hs : 2177 ≤ p) (hl : p < 2305) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2177 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2305 (p : ℕ) (hp : 5 ≤ p) (hs : 2305 ≤ p) (hl : p < 2433) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2305 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2433 (p : ℕ) (hp : 5 ≤ p) (hs : 2433 ≤ p) (hl : p < 2561) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2433 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2561 (p : ℕ) (hp : 5 ≤ p) (hs : 2561 ≤ p) (hl : p < 2689) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2561 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2689 (p : ℕ) (hp : 5 ≤ p) (hs : 2689 ≤ p) (hl : p < 2817) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2689 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2817 (p : ℕ) (hp : 5 ≤ p) (hs : 2817 ≤ p) (hl : p < 2945) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2817 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_2945 (p : ℕ) (hp : 5 ≤ p) (hs : 2945 ≤ p) (hl : p < 3073) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 2945 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3073 (p : ℕ) (hp : 5 ≤ p) (hs : 3073 ≤ p) (hl : p < 3201) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3073 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3201 (p : ℕ) (hp : 5 ≤ p) (hs : 3201 ≤ p) (hl : p < 3329) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3201 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3329 (p : ℕ) (hp : 5 ≤ p) (hs : 3329 ≤ p) (hl : p < 3457) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3329 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3457 (p : ℕ) (hp : 5 ≤ p) (hs : 3457 ≤ p) (hl : p < 3585) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3457 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3585 (p : ℕ) (hp : 5 ≤ p) (hs : 3585 ≤ p) (hl : p < 3713) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3585 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3713 (p : ℕ) (hp : 5 ≤ p) (hs : 3713 ≤ p) (hl : p < 3841) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3713 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3841 (p : ℕ) (hp : 5 ≤ p) (hs : 3841 ≤ p) (hl : p < 3969) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3841 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma block_3969 (p : ℕ) (hp : 5 ≤ p) (hs : 3969 ≤ p) (hl : p < 4097) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] :=
  verify_interval 3969 128 (by decide +kernel) p hp hs hl ho hm hw

set_option maxHeartbeats 2000000 in
lemma survivors (p : ℕ) (hp : 5 ≤ p) (hub : p ≤ 4096) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) :
    p ∈ [5,7,13,17,19,31,61,127] := by
  by_cases h2049 : p < 2049
  · by_cases h1025 : p < 1025
    · by_cases h513 : p < 513
      · by_cases h257 : p < 257
        · by_cases h129 : p < 129
          · exact block_5 p hp (by omega) (by omega) ho hm hw
          · exact block_129 p hp (by omega) (by omega) ho hm hw
        · by_cases h385 : p < 385
          · exact block_257 p hp (by omega) (by omega) ho hm hw
          · exact block_385 p hp (by omega) (by omega) ho hm hw
      · by_cases h769 : p < 769
        · by_cases h641 : p < 641
          · exact block_513 p hp (by omega) (by omega) ho hm hw
          · exact block_641 p hp (by omega) (by omega) ho hm hw
        · by_cases h897 : p < 897
          · exact block_769 p hp (by omega) (by omega) ho hm hw
          · exact block_897 p hp (by omega) (by omega) ho hm hw
    · by_cases h1537 : p < 1537
      · by_cases h1281 : p < 1281
        · by_cases h1153 : p < 1153
          · exact block_1025 p hp (by omega) (by omega) ho hm hw
          · exact block_1153 p hp (by omega) (by omega) ho hm hw
        · by_cases h1409 : p < 1409
          · exact block_1281 p hp (by omega) (by omega) ho hm hw
          · exact block_1409 p hp (by omega) (by omega) ho hm hw
      · by_cases h1793 : p < 1793
        · by_cases h1665 : p < 1665
          · exact block_1537 p hp (by omega) (by omega) ho hm hw
          · exact block_1665 p hp (by omega) (by omega) ho hm hw
        · by_cases h1921 : p < 1921
          · exact block_1793 p hp (by omega) (by omega) ho hm hw
          · exact block_1921 p hp (by omega) (by omega) ho hm hw
  · by_cases h3073 : p < 3073
    · by_cases h2561 : p < 2561
      · by_cases h2305 : p < 2305
        · by_cases h2177 : p < 2177
          · exact block_2049 p hp (by omega) (by omega) ho hm hw
          · exact block_2177 p hp (by omega) (by omega) ho hm hw
        · by_cases h2433 : p < 2433
          · exact block_2305 p hp (by omega) (by omega) ho hm hw
          · exact block_2433 p hp (by omega) (by omega) ho hm hw
      · by_cases h2817 : p < 2817
        · by_cases h2689 : p < 2689
          · exact block_2561 p hp (by omega) (by omega) ho hm hw
          · exact block_2689 p hp (by omega) (by omega) ho hm hw
        · by_cases h2945 : p < 2945
          · exact block_2817 p hp (by omega) (by omega) ho hm hw
          · exact block_2945 p hp (by omega) (by omega) ho hm hw
    · by_cases h3585 : p < 3585
      · by_cases h3329 : p < 3329
        · by_cases h3201 : p < 3201
          · exact block_3073 p hp (by omega) (by omega) ho hm hw
          · exact block_3201 p hp (by omega) (by omega) ho hm hw
        · by_cases h3457 : p < 3457
          · exact block_3329 p hp (by omega) (by omega) ho hm hw
          · exact block_3457 p hp (by omega) (by omega) ho hm hw
      · by_cases h3841 : p < 3841
        · by_cases h3713 : p < 3713
          · exact block_3585 p hp (by omega) (by omega) ho hm hw
          · exact block_3713 p hp (by omega) (by omega) ho hm hw
        · by_cases h3969 : p < 3969
          · exact block_3841 p hp (by omega) (by omega) ho hm hw
          · exact block_3969 p hp (by omega) (by omega) ho hm hw

lemma bounded (p : ℕ) (hub : p ≤ 4096) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) : NA p := by
  by_cases hp : 5 ≤ p
  · have hs := survivors p hp hub ho hm hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨7, by decide⟩
  · have h : p.Prime := Nat.Prime.of_mersenne hm
    have := h.two_le
    obtain ⟨k, hk⟩ := ho
    have he : p = 3 := by omega
    rw [he]
    exact ⟨1, by decide⟩

/-- Equal signs. Find a joint Fermat witness after the base-3 screen. -/
def H1 : Prop := ∀ p : ℕ, 4096 < p → p.Prime → ¬ NA p → p % 6 = 1 →
  (2^p-1) * ((2^p+1)/3) ∣ 3^(2^(p-1)) + 3 →
  ∃ q : ℕ, q.Prime ∧ q^2 ≤ 2^p-1 ∧
    ¬ q^(2^p-2) ≡ 1 [MOD (2^p-1) * ((2^p+1)/3)]

/-- Opposite signs. The CRT representative carries a factor of 2^p. -/
def H2 : Prop := ∀ p : ℕ, 4096 < p → p.Prime → ¬ NA p → p % 6 = 5 →
  (2^p-1) * ((2^p+1)/3) ∣ 3^(2^(p-1)) + 3 * 2^p →
  ∃ q : ℕ, q.Prime ∧ q^2 ≤ 2^p-1 ∧
    ¬ q^(2^p-2) ≡ 1 [MOD (2^p-1) * ((2^p+1)/3)]

theorem main : H1 → H2 → OMA.R_oeis_a107360_R1.H3 := by
  rintro h1 h2 p ho ⟨hm, hw⟩
  by_cases hb : p ≤ 4096
  · exact bounded p hb ho hm hw
  have hp : 5 ≤ p := by omega
  have hpr : p.Prime := Nat.Prime.of_mersenne hm
  have hr := prime_residues hp hpr ho
  have hd := prescribed hp ho hm hw hr
  have ht := (joint_iff hp ho).mp ⟨hm, hw⟩
  by_contra hn
  rcases hr with hr | hr
  · rw [if_pos hr] at hd
    obtain ⟨q, hq, hle, hne⟩ := h1 p (by omega) hpr hn hr hd
    exact hne (ht q hq hle)
  · rw [if_neg (by omega)] at hd
    obtain ⟨q, hq, hle, hne⟩ := h2 p (by omega) hpr hn hr hd
    exact hne (ht q hq hle)

end OMA.R_oeis_a107360_R1_H3_R2

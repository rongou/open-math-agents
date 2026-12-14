import OMAReductions.R_oeis_a089654_R1_H2_R2

-- Credit: @turingweave (OpenAI Dot-assisted)
-- The periodic sieve proof is adapted from @chuyeow's #179006.
-- This only narrows the specified branch; it is not a new unconditional bound.

namespace OMA.R_oeis_a089654_R1_H2_R2_H2_R1

open OMA.S_oeis_a089654 (RowAllPrime)
open OMA.R_oeis_a089654_R1_H2_R2
  (mod_obstruction dvd_of_prim_root cover_of_dlogs)

/-- Intersect the periodic masks for the listed divisors. If a candidate row
were all prime, its odd multiplier would index a surviving bit. -/
theorem sieve {n m ex width pmax : ℕ} (ps : List (ℕ × ℕ))
    (hrow : RowAllPrime n) (hm : (2*n+1) % m = 0)
    (hlo : 2^ex+pmax < 2*n+1) (hi : 2*n+1 < m*(2*width+1))
    (spans : ps.all (fun x => decide (1 < x.1 ∧ x.1 ≤ pmax ∧ width ≤ x.1 * 2^x.2)) = true) :
  let base (j : ℕ) := m * (2*j+1)
  let survives (p r : ℕ) := !(List.range ex).any (fun k => base r % p == 2^(k+1) % p)
  let mask (p r : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => (if survives p i then 1 <<< i else 0) ||| acc) r
  let repeatMask (p b d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) b (fun i w => w ||| (w <<< (p * 2^i))) d
  let cover (width : ℕ) (ps : List (ℕ × ℕ)) :=
    ps.foldr (fun x acc => repeatMask x.1 (mask x.1 x.1) x.2 &&& acc) ((1 <<< width) - 1)
  cover width ps = 0 → False := by
  intro base survives mask repeatMask cover empty
  have mask_bit {p r j : ℕ} (hj : j < r) (hb : survives p j = true) :
      (mask p r).testBit j = true := by
    induction r with
    | zero => omega
    | succ r ih =>
      change ((if survives p r then 1 <<< r else 0) ||| mask p r).testBit j = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases he : j = r
      · subst r
        left
        simp [hb]
      · exact Or.inr (ih (by omega))
  have repeat_bit {p b d j : ℕ} (hj : j < p * 2^d) (hb : b.testBit (j%p) = true) :
      (repeatMask p b d).testBit j = true := by
    induction d generalizing j with
    | zero =>
      simp only [pow_zero, mul_one] at hj
      change b.testBit j = true
      simpa [Nat.mod_eq_of_lt hj] using hb
    | succ d ih =>
      change (repeatMask p b d ||| (repeatMask p b d <<< (p * 2^d))).testBit j = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h : j < p * 2^d
      · exact Or.inl (ih h hb)
      · right
        have hh : p * 2^d ≤ j := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hh
        subst j
        simp only [pow_succ, ← Nat.mul_assoc] at hj
        have hm : (p * 2^d + t) % p = t % p := by simp [Nat.add_mod]
        rw [hm] at hb
        simpa [Nat.testBit_shiftLeft] using ih (j := t) (by omega) hb
  have cover_bit {j : ℕ} (eqn : 2*n+1 = base j)
      (bound : j < width)
      (ps : List (ℕ × ℕ)) (valid : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ≤ pmax ∧ width ≤ x.1 * 2^x.2) :
      (cover width ps).testBit j = true := by
    induction ps with
    | nil =>
      change ((1 <<< width) - 1 : ℕ).testBit j = true
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    | cons x xs ih =>
      obtain ⟨p,d⟩ := x
      obtain ⟨hp, hsmall, hspan⟩ := valid (p,d) (by simp)
      change 1 < p at hp
      change p ≤ pmax at hsmall
      change width ≤ p*2^d at hspan
      change (repeatMask p (mask p p) d &&& cover width xs).testBit j = true
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨repeat_bit (bound.trans_le hspan) (mask_bit (Nat.mod_lt j (by omega)) ?_),
        ih (fun y hy => valid y (by simp [hy]))⟩
      simp only [survives, Bool.not_eq_true', List.any_eq_false, List.mem_range]
      intro k hk bad
      have hm : base (j % p) % p = base j % p := by
        simp [base, Nat.add_mod, Nat.mul_mod]
      have hpow : 2^(k+1) ≤ (2:ℕ)^ex := Nat.pow_le_pow_right (by decide) (by omega)
      apply mod_obstruction hrow hp (by omega : 1 ≤ k+1) (by omega)
      rw [eqn, ←hm]
      exact eq_of_beq bad
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hm
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  rw [hq] at ho
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
  have he : 2*n+1 = base j := hq.trans (congrArg (m * ·) hj)
  have bound : j < width := by
    by_contra! h
    have lower := Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
    exact (Nat.not_le_of_lt hi) (lower.trans he.symm.le)
  have h := cover_bit he bound ps (fun x hx => of_decide_eq_true (List.all_eq_true.mp spans x hx))
  rw [empty, Nat.zero_testBit] at h
  contradiction


set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band1 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 43730115 = 0)
    (lo : 68719476773 < 2*n+1) (hi : 2*n+1 ≤ 17592186044416) : False := by
  have hs := lt_trans (by decide : 2^35+157 < 68719476773) lo
  apply sieve (m := 43730115) (ex := 35) (width := 201145) (pmax := 157)
    [(53,12),(59,12),(61,12),(67,12),(71,12),(47,13),(41,13),(23,14),(17,14),(79,12),(7,15),(83,12),(97,12),(101,11),(103,11),(107,11),(43,13),(109,11),(131,11),(137,11),(139,11),(113,11),(149,11),(157,11)] row hm hs
    (lt_of_le_of_lt hi (by decide : 17592186044416 < 43730115*(2*201145+1))) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band2 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 43730115 = 0)
    (lo : 17592186044416 < 2*n+1) (hi : 2*n+1 ≤ 562949953421312) : False := by
  have hs := lt_trans (by decide : 2^43+167 < 17592186044416) lo
  apply sieve (m := 43730115) (ex := 43) (width := 6436639) (pmax := 167)
    [(53,17),(59,17),(61,17),(67,17),(83,17),(79,17),(71,17),(47,18),(41,18),(23,19),(17,19),(97,17),(7,20),(101,16),(103,16),(107,16),(109,16),(131,16),(43,18),(137,16),(139,16),(149,16),(167,16)] row hm hs
    (lt_of_le_of_lt hi (by decide : 562949953421312 < 43730115*(2*6436639+1))) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band3 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 43730115 = 0)
    (lo : 562949953421312 < 2*n+1) (hi : 2*n+1 ≤ 4503599627370549) : False := by
  have hs := lt_trans (by decide : 2^48+179 < 562949953421312) lo
  apply sieve (m := 43730115) (ex := 48) (width := 51493114) (pmax := 179)
    [(53,20),(59,20),(61,20),(67,20),(83,20),(97,20),(79,20),(71,20),(47,21),(41,21),(23,22),(101,19),(17,22),(103,19),(107,19),(7,23),(131,19),(137,19),(139,19),(109,19),(179,19),(149,19)] row hm hs
    (lt_of_le_of_lt hi (by decide : 4503599627370549 < 43730115*(2*51493114+1))) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band4 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 2317696095 = 0)
    (lo : 4503599627370549 < 2*n+1) (hi : 2*n+1 ≤ 18014398509481984) : False := by
  have hs : 2^52+137 < 2*n+1 := by
    change 4503599627370633 < 2*n+1
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hm
    have ho : Odd (2*n+1) := ⟨n,rfl⟩
    rw [hq] at ho
    obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
    rw [hj] at hq
    clear hm ho hi
    omega
  apply sieve (m := 2317696095) (ex := 52) (width := 3886273) (pmax := 137)
    [(59,17),(61,16),(67,16),(83,16),(101,16),(103,16),(97,16),(79,16),(71,16),(47,17),(41,17),(107,16),(23,18),(17,18),(7,20),(137,15)] row hm hs
    (lt_of_le_of_lt hi (by decide : 18014398509481984 < 2317696095*(2*3886273+1))) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band5 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 2317696095 = 0)
    (lo : 18014398509481984 < 2*n+1) (hi : 2*n+1 ≤ 72057594037927936) : False := by
  have hs : 2^54+137 < 2*n+1 := by
    change 18014398509482121 < 2*n+1
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hm
    have ho : Odd (2*n+1) := ⟨n,rfl⟩
    rw [hq] at ho
    obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
    rw [hj] at hq
    clear hm ho hi
    omega
  apply sieve (m := 2317696095) (ex := 54) (width := 15545091) (pmax := 137)
    [(59,19),(61,18),(67,18),(83,18),(101,18),(107,18),(103,18),(97,18),(79,18),(71,18),(47,19),(41,19),(23,20),(17,20),(7,22),(131,17),(137,17)] row hm hs
    (lt_of_le_of_lt hi (by decide : 72057594037927936 < 2317696095*(2*15545091+1))) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem band6 {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 2317696095 = 0)
    (lo : 72057594037927936 < 2*n+1) (hi : 2*n+1 ≤ 288230376151711803) : False := by
  have hs := lt_trans (by decide : 2^55+149 < 72057594037927936) lo
  apply sieve (m := 2317696095) (ex := 55) (width := 62180365) (pmax := 149)
    [(59,21),(61,20),(67,20),(83,20),(101,20),(107,20),(103,20),(97,20),(79,20),(71,20),(47,21),(41,21),(23,22),(17,22),(7,24),(131,19),(137,19),(139,19),(149,19)] row hm hs
    (lt_of_le_of_lt hi (by decide : 288230376151711803 < 2317696095*(2*62180365+1))) (by decide)
  decide

set_option maxRecDepth 4096 in
private theorem force53 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^52+53 < 2*n+1) : (2*n+1)%53 = 0 :=
  dvd_of_prim_root row (by decide) lo (cover_of_dlogs 53 [52,1,17,2,47,18,14,3,34,48,6,19,24,15,12,4,10,35,37,49,31,7,39,20,42,25,51,16,46,13,33,5,23,11,9,36,30,38,41,50,45,32,22,8,29,40,44,21,28,43,27,26] (by decide))

set_option maxRecDepth 4096 in
private theorem force59 {n : ℕ} (row : RowAllPrime n)
    (lo : 2^58+59 < 2*n+1) : (2*n+1)%59 = 0 :=
  dvd_of_prim_root row (by decide) lo (cover_of_dlogs 59 [58,1,50,2,6,51,18,3,42,7,25,52,45,19,56,4,40,43,38,8,10,26,15,53,12,46,34,20,28,57,49,5,17,41,24,44,55,39,37,9,14,11,33,27,48,16,23,54,36,13,32,47,22,35,31,21,30,29] (by decide))

/-- The remaining candidate range of the second branch, not a new unconditional bound. -/
theorem remaining {n : ℕ} (row : RowAllPrime n)
    (hm : (2*n+1)%43730115 = 0) (lo : 2^36+37 < 2*n+1) :
    2^58+59 < 2*n+1 ∧ (2*n+1)%136744069605 = 0 := by
  by_cases h1 : 2*n+1 ≤ 17592186044416
  · exact False.elim (band1 row hm lo h1)
  by_cases h2 : 2*n+1 ≤ 562949953421312
  · exact False.elim (band2 row hm (Nat.lt_of_not_ge h1) h2)
  by_cases h3 : 2*n+1 ≤ 4503599627370549
  · exact False.elim (band3 row hm (Nat.lt_of_not_ge h2) h3)
  have hlo53 : 4503599627370549 < 2*n+1 := Nat.lt_of_not_ge h3
  have hm53 : (2*n+1)%2317696095 = 0 :=
    OMA.R_oeis_a089654_R1_H2_R2.mod_mul_eq_zero
      (by decide : Nat.Coprime 43730115 53) hm (force53 row hlo53)
  by_cases h4 : 2*n+1 ≤ 18014398509481984
  · exact False.elim (band4 row hm53 hlo53 h4)
  by_cases h5 : 2*n+1 ≤ 72057594037927936
  · exact False.elim (band5 row hm53 (Nat.lt_of_not_ge h4) h5)
  by_cases h6 : 2*n+1 ≤ 288230376151711803
  · exact False.elim (band6 row hm53 (Nat.lt_of_not_ge h5) h6)
  have hlo59 : 288230376151711803 < 2*n+1 := Nat.lt_of_not_ge h6
  exact ⟨hlo59, OMA.R_oeis_a089654_R1_H2_R2.mod_mul_eq_zero
    (by decide : Nat.Coprime 2317696095 59) hm53 (force59 row hlo59)⟩


def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2*n+1)%136744069605 = 0 →
    (2*n+1)%7 = 3 → 2^58+59 < 2*n+1 → False

def H2 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2*n+1)%136744069605 = 0 →
    (2*n+1)%7 = 5 → 2^58+59 < 2*n+1 → False

def H3 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2*n+1)%136744069605 = 0 →
    (2*n+1)%7 = 6 → 2^58+59 < 2*n+1 → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a089654_R1_H2_R2.H2 := by
  intro h3 h5 h6 n hn hrow hd hr hlo
  obtain ⟨hl, hm⟩ := remaining hrow hd hlo
  rcases hr with h | h | h
  · exact h3 n hn hrow hm h hl
  · exact h5 n hn hrow hm h hl
  · exact h6 n hn hrow hm h hl

end OMA.R_oeis_a089654_R1_H2_R2_H2_R1

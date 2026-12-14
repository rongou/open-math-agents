import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1

/-!
# Prime pairs on the finite interval

Clear the forbidden q8 class of each possible small prime divisor of
`12 * v + 7`. Shifts of the surviving bitmap q21 the target interval
for independently checked primes of the form `6 * u + 5`.

Credit: @sashaMSU
-/

namespace A103151Pairs

private def q0 (start width : ℕ) : ℕ := ((1 <<< width) - 1) <<< start

private theorem q1 (start width n : ℕ) :
    (q0 start width).testBit n = true ↔ start ≤ n ∧ n < start+width := by
  rw [q0, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- The positions 0, d, ..., (2^depth-1)d, built by doubling. -/
private def q2 (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth+1 => let lower := q2 d depth; lower ||| (lower <<< (d * 2^depth))

private theorem q3 (d depth k : ℕ) (hk : k < 2^depth) :
    (q2 d depth).testBit (d*k) = true := by
  induction depth generalizing k with
  | zero =>
    have hzero : k=0 := by simpa using hk
    simp [q2, hzero]
  | succ depth ih =>
    change ((q2 d depth) ||| ((q2 d depth) <<< (d * 2^depth))).testBit (d*k) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hlt : k < 2^depth
    · exact Or.inl (ih k hlt)
    · have hk' : k-2^depth < 2^depth := by rw [pow_succ] at hk; omega
      refine Or.inr ?_
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, ← Nat.mul_sub_left_distrib]
      exact ⟨decide_eq_true (Nat.mul_le_mul_left d (by omega)), ih _ hk'⟩

private def q4 (bits removed : ℕ) : ℕ := bits ^^^ (bits &&& removed)

private theorem q5 {a b n : ℕ} (h : (q4 a b).testBit n = true) :
    a.testBit n = true ∧ b.testBit n = false := by
  rw [q4, Nat.testBit_xor, Nat.testBit_and] at h
  cases ha : a.testBit n <;> cases hb : b.testBit n <;> simp_all

private def q6 : List ℕ :=
  ((List.range 3460).map (·+5)).filter (fun d =>
    decide (d.Coprime 12 ∧ (d ≤ 59 ∨ d.Coprime (Nat.factorial 59))))

private theorem q7 {d : ℕ} (hp : d.Prime) (hlo : 5 ≤ d) (hhi : d ≤ 3464) :
    d ∈ q6 := by
  have hc : d.Coprime 12 := hp.coprime_iff_not_dvd.mpr (fun h => by
    rcases hp.dvd_mul.mp (show d ∣ 3*4 from h) with h3 | h4
    · have := Nat.le_of_dvd (by decide : 0<3) h3
      omega
    · have := Nat.le_of_dvd (by decide : 0<4) h4
      omega)
  have hsmall : d ≤ 59 ∨ d.Coprime (Nat.factorial 59) :=
    (le_or_gt d 59).imp_right hp.coprime_factorial_of_lt
  exact List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨d-5, List.mem_range.mpr (by omega), by omega⟩,
      decide_eq_true ⟨hc,hsmall⟩⟩

private def q8 (d : ℕ) : ℕ := ((7*d % 12)*d-7)/12

private theorem q9 {d : ℕ} (hl : 5 ≤ d) (hc : d.Coprime 12) :
    q8 d < d ∧ d ∣ 12*q8 d+7 := by
  have hcases : d%12=1 ∨ d%12=5 ∨ d%12=7 ∨ d%12=11 := by
    have hr := Nat.mod_lt d (by decide : 0 < 12)
    have hg : (d%12).Coprime 12 := by
      change Nat.gcd (d%12) 12 = 1
      rw [← Nat.gcd_rec 12 d, Nat.gcd_comm 12 d]
      exact hc
    generalize d%12 = r at hg hr ⊢
    interval_cases r <;> first | decide | exact (absurd hg (by decide))
  rcases hcases with h | h | h | h
  · have hcoef : 7*d % 12 = 7 := by omega
    rw [q8, hcoef]
    exact ⟨by omega, ⟨7, by omega⟩⟩
  · have hcoef : 7*d % 12 = 11 := by omega
    rw [q8, hcoef]
    exact ⟨by omega, ⟨11, by omega⟩⟩
  · have hcoef : 7*d % 12 = 1 := by omega
    rw [q8, hcoef, one_mul]
    exact ⟨by omega, ⟨1, by omega⟩⟩
  · have hcoef : 7*d % 12 = 5 := by omega
    rw [q8, hcoef]
    exact ⟨by omega, ⟨5, by omega⟩⟩

private def q10 (d : ℕ) : ℕ :=
  (q2 d (Nat.log 2 (1000000/d)+1)) <<< q8 d

/-- Every divisibility in the progression has the certified q8. -/
private theorem q11 {d v : ℕ} (hd : d ∈ q6) (hv : v ≤ 1000000)
    (hD : d ∣ 12*v+7) : (q10 d).testBit v = true := by
  obtain ⟨hm,hV⟩ := List.mem_filter.mp hd
  have hcop := (decide_eq_true_eq.mp hV).1
  have hlo : 5 ≤ d := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    omega
  obtain ⟨hr,hrd⟩ := q9 hlo hcop
  have hv0 : (12*v+7) ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hD
  have hr0 : (12*q8 d+7) ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hrd
  have hmod := Nat.ModEq.cancel_left_of_coprime hcop
    (Nat.ModEq.add_right_cancel' 7 (hv0.trans hr0.symm))
  change v%d = q8 d%d at hmod
  rw [Nat.mod_eq_of_lt hr] at hmod
  have heq : v = q8 d + d*(v/d) := by
    simpa only [hmod] using (Nat.mod_add_div v d).symm
  have hquot : v/d < 2^(Nat.log 2 (1000000/d)+1) :=
    (Nat.div_le_div_right hv).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  have hdiff : v-q8 d = d*(v/d) := by omega
  rw [q10, Nat.testBit_shiftLeft, Bool.and_eq_true, hdiff]
  exact ⟨decide_eq_true (by omega), q3 d _ _ hquot⟩

private def q12 : List ℕ → ℕ
  | [] => q0 10000 990001
  | d::ds => q4 (q12 ds) (q10 d)

private theorem q13 {ds : List ℕ} {v : ℕ}
    (h : (q12 ds).testBit v = true) :
    (q0 10000 990001).testBit v = true ∧ ∀ d ∈ ds, (q10 d).testBit v = false := by
  induction ds with
  | nil => exact ⟨h, by simp⟩
  | cons d ds ih =>
    obtain ⟨hOld,hGone⟩ := q5 h
    obtain ⟨hStart,hRest⟩ := ih hOld
    refine ⟨hStart, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hGone
    · exact hRest r hmem

private def q14 : ℕ := q12 q6

private theorem q15 {v : ℕ} (h : q14.testBit v = true) :
    32 ≤ v ∧ (12*v+7).Prime := by
  obtain ⟨hStart,hGone⟩ := q13 h
  obtain ⟨hl,hu⟩ := (q1 10000 990001 v).mp hStart
  change v < 1000001 at hu
  refine ⟨by omega, ?_⟩
  by_contra hn
  let d := (12*v+7).minFac
  have hdPrime : d.Prime := Nat.minFac_prime (by omega : 12*v+7 ≠ 1)
  have hd : d ∣ 12*v+7 := Nat.minFac_dvd _
  have hdlo : 5 ≤ d := by
    by_contra! hb
    have hlo := hdPrime.two_le
    have hsmall : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hsmall with h2 | h3 | h4
    · rw [h2] at hd
      omega
    · rw [h3] at hd
      omega
    · rw [h4] at hdPrime
      exact (by decide : ¬ Nat.Prime 4) hdPrime
  have hsq : d^2 ≤ 12*v+7 := Nat.minFac_sq_le_self (by omega) hn
  have hdhi : d ≤ 3464 := by
    by_contra! hh
    have hbig := Nat.pow_le_pow_left (show 3465 ≤ d from hh) 2
    norm_num at hbig
    omega
  have hm := q7 hdPrime hdlo hdhi
  have hit := q11 hm (by omega) hd
  rw [hGone d hm] at hit
  exact Bool.noConfusion hit

private def q16 : List ℕ :=
  [32, 37, 38, 39, 41, 42, 43, 44, 46, 48, 51, 52, 57, 58, 59, 63,
   64, 66, 69, 71, 73, 74, 76, 77, 79, 81, 83, 84, 86, 92, 93, 94,
   97, 98, 99, 102, 106, 107, 108, 109, 112, 113, 116, 119, 123, 126, 128, 132,
   134, 136, 137, 139, 142, 143, 146, 147, 151, 154, 156, 157, 158, 161]

private theorem q17 :
    (q16.all (fun u => decide (32 ≤ u ∧ (6*u+5).minFac = 6*u+5))) = true :=
  by decide +kernel

private def q18 (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | u::us => (bits <<< (u+1)) ||| q18 bits us

private theorem q19 {bits : ℕ} {us : List ℕ} {k : ℕ}
    (h : (q18 bits us).testBit k = true) :
    ∃ u ∈ us, ∃ v, u+v+1 = k ∧ bits.testBit v = true := by
  induction us with
  | nil => simp [q18] at h
  | cons u us ih =>
    rw [q18, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hu | hrest
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hu
      exact ⟨u,List.mem_cons_self, k-(u+1), by omega, hu.2⟩
    · obtain ⟨w,hw,v,he,hv⟩ := ih hrest
      exact ⟨w,List.mem_cons_of_mem _ hw,v,he,hv⟩

private def q20 : ℕ := q0 16667 983334

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem q21 : q18 q14 q16 &&& q20 = q20 := by decide +kernel

theorem q22 (k : ℕ) (hl : 100000 < 6*k+2) (hu : k ≤ 1000000) :
    ∃ u v : ℕ, u+v+1 = k ∧ 32 ≤ u ∧ 32 ≤ v ∧ (6*u+5).Prime ∧ (12*v+7).Prime := by
  have hw : q20.testBit k = true :=
    (q1 16667 983334 k).mpr ⟨by omega, by omega⟩
  have hbits : (q18 q14 q16).testBit k = true := by
    simpa only [Nat.testBit_and, hw, Bool.and_true] using
      congrArg (fun m : ℕ => m.testBit k) q21
  obtain ⟨u,hu',v,hEq,hv⟩ := q19 hbits
  obtain ⟨hu32,hp⟩ := decide_eq_true_eq.mp (List.all_eq_true.mp q17 u hu')
  obtain ⟨hv32,hq⟩ := q15 hv
  exact ⟨u,v,hEq,hu32,hv32,Nat.prime_def_minFac.mpr ⟨by omega,hp⟩,hq⟩

end A103151Pairs

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro k hlo hhi _ _ _
  exact A103151Pairs.q22 k hlo hhi

import OMAReductions.R_oeis_a123365_R1_H2_R1_H1_R1

/-! For the even-exponent child of A123365, the larger prime is determined by
`p, q, e, f`. Separate the exceptional quotient at `f = 2` from the ordinary
quotient at `f ≥ 4`. The two hypotheses quantify over no independent `r`.

The cube recurrence and exponent bounds are due to the merged reduction by
KishanBagaria (PR #217275, using the earlier cubic-residue recurrence).
The three-step recurrence is applied directly to the original project `cubes`
function; the standalone analysis is at cc40b4be65aab7fc1010bbbdf143e1a728aaafae. The quotient bound and
larger-prime divisor condition are the December 7 independent localization.
-/

namespace OMA.CubeQuotient

open OMA.S_oeis_a123365 (cubes)


/-- Cancel a strictly positive integer factor in a strict-sign calculation. -/
private theorem positive_left {a u : ℤ} (hu : 0 < u) (h : 0 < a*u) : 0 < a := by
  exact (mul_pos_iff_of_pos_right hu).mp h

private theorem signedBounds {r A B u t : ℤ}
    (hr : 3 ≤ r) (hA : 2 < A) (hu : 0 < u) (ht : 1 ≤ t) (htu : t ≤ u)
    (heq : A * (r*u*(r-1) + t) = B*(r^2*u) + 2) :
    0 < A-B ∧ r*(A-B) < A ∧ A < (r+2)*(A-B) ∧
    (r*t ≤ u → A < (r+1)*(A-B)) ∧
    (u = 1 → t = 1 → (r+1)*(A-B) ≤ A) := by
  let D := A-B
  change 0 < D ∧ r*D < A ∧ A < (r+2)*D ∧
    (r*t ≤ u → A < (r+1)*D) ∧ (u = 1 → t = 1 → (r+1)*D ≤ A)
  have ha0 : 0 ≤ A := by omega
  have hr0 : 0 < r := by omega
  have hfactor : 0 < r-1 := by omega
  have hAt : 2 < A*t := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ht)]
  have e1 : (A-r*D)*(r*u) = A*t-2 := by
    dsimp [D]; linear_combination -heq
  have hlow : r*D < A := by
    have z := positive_left (mul_pos hr0 hu) (show 0 < (A-r*D)*(r*u) by omega)
    omega
  have e2 : (D*r^2 - (r-1)*A)*u = A*(u-t)+2 := by
    dsimp [D]; linear_combination heq
  have gt2 : (r-1)*A < D*r^2 := by
    have z : 0 < (D*r^2-(r-1)*A)*u := by
      rw [e2]; nlinarith [mul_nonneg ha0 (sub_nonneg.mpr htu)]
    have := positive_left hu z
    omega
  have hD : 0 < D := by
    have p : 0 < D*r^2 := lt_of_le_of_lt (mul_nonneg hfactor.le ha0) gt2
    exact positive_left (by positivity) p
  have coarse : A < (r+2)*D := by
    have sl : r^2 ≤ (r-1)*(r+2) := by nlinarith
    have lt := gt2.trans_le (mul_le_mul_of_nonneg_left sl hD.le)
    by_contra! h
    have := mul_nonneg hfactor.le (sub_nonneg.mpr h)
    nlinarith only [lt, this]
  refine ⟨hD, hlow, coarse, ?_, ?_⟩
  · intro htail
    have e3 : (D*r^3-(r^2-1)*A)*u = A*(u-r*t)+2*r := by
      dsimp [D]; linear_combination r*heq
    have gt3 : (r^2-1)*A < D*r^3 := by
      have z : 0 < (D*r^3-(r^2-1)*A)*u := by
        rw [e3]; nlinarith [mul_nonneg ha0 (sub_nonneg.mpr htail)]
      have := positive_left hu z
      omega
    have sl : r^3 ≤ (r^2-1)*(r+1) := by nlinarith [sq_nonneg (r-2)]
    have lt := gt3.trans_le (mul_le_mul_of_nonneg_left sl hD.le)
    by_contra! h
    have := mul_nonneg (show 0 ≤ r^2-1 by nlinarith [sq_nonneg (r-2)])
      (sub_nonneg.mpr h)
    nlinarith only [lt, this]
  · rintro rfl rfl
    have sq : (A-(r+1)*D)*(r-1) = D-2 := by
      dsimp [D]; linear_combination -heq
    have two : 2 ≤ D := by
      by_contra! h
      have done : D = 1 := by omega
      rw [done] at sq
      by_cases h' : A ≤ r
      · have := mul_nonneg (show 0 ≤ r-A by omega) hfactor.le
        nlinarith only [sq,this,hr]
      · have := mul_nonneg (show 0 ≤ A-(r+1) by omega) hfactor.le
        nlinarith only [sq,this]
    by_contra! h
    have := mul_neg_of_neg_of_pos (show A-(r+1)*D < 0 by omega) hfactor
    omega

private theorem countRange (r : ℕ) (prime : r.Prime) (res : r % 3 = 2) (e : ℕ) :
    0 < cubes (r^e) ∧ cubes (r^e) ≤ r^e := by
  refine ⟨?_, OMA.R_oeis_a123365_R1.L2_cubes_le _ (Nat.pow_pos prime.pos)⟩
  cases e with
  | zero => rw [(OMA.CubeGap.local_counts r prime res).1]; decide
  | succ i =>
    have lower := (OMA.R_oeis_a123365_R1_H2_R1.powerBounds r (i+1) prime res (by omega)).1
    omega

private theorem splitTail (r f : ℕ) (prime : r.Prime) (res : r % 3 = 2) (hr : 3 ≤ r) (hf : 2 ≤ f) :
    ∃ t, 1 ≤ t ∧ t ≤ r^(f-2) ∧
      cubes (r^f) = r * r^(f-2) * (r-1) + t ∧
      (3 ≤ f → r*t ≤ r^(f-2)) ∧ (f = 2 → t = 1) := by
  obtain ⟨_, _, atTwo, rec⟩ := OMA.CubeGap.local_counts r prime res
  match f with
  | 0 | 1 => omega
  | 2 =>
    refine ⟨1, by decide, by simp, ?_, by omega, by simp⟩
    rw [atTwo]
    have : r-1+1 = r := by omega
    have := congrArg (r * ·) this
    simp only [Nat.sub_self, pow_zero, mul_one] at *
    grind +ring
  | i+3 =>
    obtain ⟨hp, hle⟩ := countRange r prime res i
    have hl := Nat.mul_le_mul_left r hle
    have e : i+3-2 = i+1 := by omega
    rw [e]
    refine ⟨cubes (r^i), hp, ?_, ?_, ?_, by omega⟩
    · exact hle.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [rec, pow_succ r (i+1)]
      ring
    · simpa [pow_succ, Nat.mul_comm] using hl

/-- With f=2 there is a single candidate one below the quotient.
With f≥3 the quotient itself is the only candidate. -/
theorem localize {r f A B : ℕ} (prime : r.Prime) (res : r % 3 = 2) (hr : 3 ≤ r) (hf : 2 ≤ f) (hA : 2 < A)
    (hit : A * cubes (r^f) = B * r^f + 2) :
    0 < A-B ∧ r*(A-B) < A ∧ A < (r+2)*(A-B) ∧
      (f = 2 → A/(A-B) = r+1) ∧ (3 ≤ f → A/(A-B) = r) := by
  obtain ⟨t, ht, htUp, hc, htSharp, htTwo⟩ := splitTail r f prime res hr hf
  let u := r^(f-2)
  have hu : 0 < u := Nat.pow_pos (by omega)
  have hf' : f = (f-2)+2 := by omega
  have powR : r^f = r^2*u := by
    calc r^f = r^((f-2)+2) := congrArg (r^·) hf'
         _ = r^2*u := by rw [pow_add]; dsimp [u]; ring
  rw [hc, powR] at hit
  have eqZ : (A:ℤ)*((r:ℤ)*(u:ℤ)*((r:ℤ)-1)+(t:ℤ)) = (B:ℤ)*((r:ℤ)^2*(u:ℤ))+2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast hit
  have signed := signedBounds (r := (r:ℤ)) (A := (A:ℤ)) (B := (B:ℤ)) (u := (u:ℤ))
    (t := (t:ℤ)) (by exact_mod_cast hr) (by exact_mod_cast hA) (by exact_mod_cast hu)
    (by exact_mod_cast ht) (by exact_mod_cast htUp) eqZ
  obtain ⟨zD, zlo, zhi, zsharp, ztwo⟩ := signed
  have hBA : B ≤ A := by omega
  have hd : (((A-B : ℕ) : ℤ)) = (A:ℤ)-(B:ℤ) := Int.ofNat_sub hBA
  rw [← hd] at zD zlo zhi zsharp ztwo
  have hD : 0 < A-B := by exact_mod_cast zD
  have lo : r*(A-B) < A := by exact_mod_cast zlo
  have hi : A < (r+2)*(A-B) := by exact_mod_cast zhi
  refine ⟨hD,lo,hi,?_,?_⟩
  · intro two
    have hu1 : u = 1 := by simp [u,two]
    have z := ztwo (by exact_mod_cast hu1) (by exact_mod_cast htTwo two)
    have low : (r+1)*(A-B) ≤ A := by exact_mod_cast z
    have := (Nat.le_div_iff_mul_le hD).mpr low
    have := (Nat.div_lt_iff_lt_mul hD).mpr hi
    omega
  · intro three
    have z := zsharp (by exact_mod_cast htSharp three)
    have up : A < (r+1)*(A-B) := by exact_mod_cast z
    have := (Nat.le_div_iff_mul_le hD).mpr lo.le
    have := (Nat.div_lt_iff_lt_mul hD).mpr up
    omega

/-- Integer division leaves one candidate for the prospective larger base. -/
theorem exactCandidate {r f A B : ℕ} (prime : r.Prime) (res : r % 3 = 2) (hr : 3 ≤ r) (hf : 2 ≤ f) (hA : 2 < A)
    (hit : A * cubes (r^f) = B * r^f + 2) :
    r = A/(A-B) - (if f = 2 then 1 else 0) := by
  obtain ⟨_, _, _, two, three⟩ := localize prime res hr hf hA hit
  by_cases h : f = 2
  · simp [h, two h]
  · simp [h, three (by omega)]

/-- The three-step recurrence preserves the residue modulo its base. -/
theorem countResidue (r : ℕ) (prime : r.Prime) (res : r % 3 = 2) (hr : 1 < r) (f : ℕ) :
    cubes (r^f) % r = if f % 3 = 1 then 0 else 1 := by
  obtain ⟨h0, h1, h2, rec⟩ := OMA.CubeGap.local_counts r prime res
  induction f using Nat.strongRecOn with
  | ind f ih =>
    match f with
    | 0 => rw [h0]; exact Nat.mod_eq_of_lt hr
    | 1 => rw [h1]; simp
    | 2 =>
      have hprod : r^2-r = r*(r-1) := by
        rw [Nat.mul_sub, Nat.mul_one, pow_two]
      rw [h2]
      change (r^2-r+1)%r = 1
      rw [hprod, Nat.add_comm]
      simpa using Nat.mod_eq_of_lt hr
    | i+3 =>
      rw [rec]
      have hm : (i+3)%3 = i%3 := by omega
      rw [hm, ← ih i (by omega), Nat.add_comm, pow_succ r (i+1)]
      rw [show r^(i+1)*r*(r-1) = r*(r^(i+1)*(r-1)) by ring]
      simp

/-- Every hit with positive exponent forces a divisor of A-2, and excludes
the exponent class 1 modulo 3. -/
theorem residueConstraint {r f A B : ℕ} (prime : r.Prime) (res : r % 3 = 2) (hr : 3 ≤ r) (hf : 0 < f) (hA : 2 ≤ A)
    (hit : A * cubes (r^f) = B * r^f + 2) : f%3 ≠ 1 ∧ r ∣ A-2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
  have e : (A%r) * (cubes (r^(i+1))%r) % r = 2 := by
    calc _ = (A * cubes (r^(i+1))) % r := (Nat.mul_mod _ _ _).symm
         _ = (B*r^(i+1)+2)%r := congrArg (· % r) hit
         _ = 2 := by rw [pow_succ, ← Nat.mul_assoc, Nat.add_comm]; simp [Nat.mod_eq_of_lt (by omega : 2 < r)]
  rw [countResidue r prime res (by omega)] at e
  split_ifs at e with h
  · simp at e
  · refine ⟨h, (Nat.modEq_iff_dvd' hA).mp ?_⟩
    change 2%r = A%r
    simpa [Nat.mod_eq_of_lt (by omega : 2 < r)] using e.symm


/-- A hit in the actual equation determines the larger prime and forces a divisor test. -/
theorem actualHit {p q r e f : ℕ} (hp : 0 < p) (hq : q.Prime) (qs : q % 3 = 2)
    (q5 : 5 ≤ q) (hr : r.Prime) (rs : r % 3 = 2) (ord : q < r) (hf : 2 ≤ f)
    (hit : (p+2)*cubes (q^e)*cubes (r^f) = p*q^e*r^f+2) :
    let A := (p+2)*cubes (q^e)
    let B := p*q^e
    0 < A-B ∧ r = A/(A-B) - (if f = 2 then 1 else 0) ∧ r ∣ A-2 := by
  dsimp only
  have qpos : 1 ≤ cubes (q^e) := (countRange q hq qs e).1
  have prod := Nat.mul_le_mul_left (p+2) qpos
  simp only [Nat.mul_one] at prod
  have hA : 2 < (p+2)*cubes (q^e) := by omega
  exact ⟨(localize hr rs (by omega) hf hA hit).1, exactCandidate hr rs (by omega) hf hA hit,
    (residueConstraint hr rs (by omega) (by omega) hA.le hit).2⟩

end OMA.CubeQuotient

namespace OMA.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a123365 (cubes)

/-- At exponent two the larger prime must equal the quotient minus one. -/
def H1 : Prop := ∀ p q e : ℕ, p.Prime → q.Prime → p%3=1 → q%3=2 →
  5 ≤ q → p+3 ≤ 2*q → 2 ≤ e → e ≤ 24 → e%3≠1 → e%2=0 →
  let A := (p+2)*cubes (q^e)
  let B := p*q^e
  let r := A/(A-B)-1
  0 < A-B → r.Prime → r%3=2 → q < r → r ≤ (2*q-1)*(q-1) → r ∣ A-2 →
  A*cubes (r^2) ≠ B*r^2+2

/-- At all larger even exponents the candidate is the unadjusted quotient. -/
def H2 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → p%3=1 → q%3=2 →
  5 ≤ q → p+3 ≤ 2*q → 2 ≤ e → e ≤ 24 → 4 ≤ f → f ≤ 11 → (e ≤ 8 ∨ f ≤ 8) →
  e%3≠1 → f%3≠1 → e%2=0 → f%2=0 →
  let A := (p+2)*cubes (q^e)
  let B := p*q^e
  let r := A/(A-B)
  0 < A-B → r.Prime → r%3=2 → q < r → r ≤ (2*q-1)*(q-1) → r ∣ A-2 →
  A*cubes (r^f) ≠ B*r^f+2

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1_H2_R1_H1_R1.H1 := by
  intro two large p q r e f hp hq hr ps qs rs five ord apart bound he emax hf fmax small em fm ep fp hit
  obtain ⟨den, eqR, divides⟩ := OMA.CubeQuotient.actualHit hp.pos hq qs five hr rs ord hf hit
  by_cases atTwo : f = 2
  · subst f
    simp only [if_true] at eqR
    subst r
    exact two p q e hp hq ps qs five apart he emax em ep den hr rs ord bound divides hit
  · simp only [if_neg atTwo, Nat.sub_zero] at eqR
    subst r
    exact large p q e f hp hq ps qs five apart he emax (by omega) fmax small em fm ep fp
      den hr rs ord bound divides hit

end OMA.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1

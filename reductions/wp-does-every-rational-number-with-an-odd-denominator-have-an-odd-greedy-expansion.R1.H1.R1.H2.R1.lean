import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1

-- uses note #492597

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

theorem raw_step (numerator denominator choice residue : ℕ) (denPositive : 0 < denominator)
    (oddChoice : Odd choice) (balance : numerator*choice=denominator+residue) (short : residue < 2*numerator) :
    (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1/(choice : ℚ) ≤ value} : ℕ) : ℚ)) ((numerator : ℚ)/denominator) = (residue : ℚ)/(denominator*choice) := by
  have choicePositive : 0 < choice := by have := Nat.odd_iff.mp oddChoice; omega
  have denQ : (0 : ℚ) < denominator := by exact_mod_cast denPositive
  have choiceQ : (0 : ℚ) < choice := by exact_mod_cast choicePositive
  have least : sInf {other : ℕ | Odd other ∧ 1/(other : ℚ) ≤ (numerator : ℚ)/denominator} = choice := by
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨oddChoice,(div_le_div_iff₀ choiceQ denQ).mpr ?_⟩
      rw [one_mul]; exact_mod_cast (show denominator ≤ numerator*choice by omega)
    · intro other accepted
      obtain ⟨oddOther, inequality⟩ := accepted
      have otherPositive : 0 < other := by have := Nat.odd_iff.mp oddOther; omega
      have cross := (div_le_div_iff₀ (by exact_mod_cast otherPositive : (0 : ℚ)<other) denQ).mp inequality
      rw [one_mul] at cross
      have bound : denominator ≤ numerator*other := by exact_mod_cast cross
      by_contra! missed
      have apart : other+2 ≤ choice := by have := Nat.odd_iff.mp oddOther; have := Nat.odd_iff.mp oddChoice; omega
      have ordered := Nat.mul_le_mul_left numerator apart
      nlinarith
  change (numerator:ℚ)/denominator-1/_ = _
  rw [least]
  have identity : (numerator:ℚ)*choice=denominator+residue := by exact_mod_cast balance
  field_simp; linarith

theorem advance_mod (numerator residue modulus left right : ℕ)
    (same : left ≡ right [MOD numerator * modulus]) :
    left * ((left + residue) / numerator) ≡ right * ((right + residue) / numerator) [MOD modulus] := by
  apply (Nat.ModEq.of_mul_left numerator same).mul
  change (left + residue) / numerator % modulus = (right + residue) / numerator % modulus
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / numerator) (same.add_right residue)

theorem smaller_mod {left right large small : ℕ} (same : left ≡ right [MOD large])
    (factor : small ∣ large) : left % small = right % small := same.of_dvd factor

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem residue_profile (den : ℕ) (fourClass : den % 4 = 3) (threeClass : den % 3 ≠ 0) :
    let advance := fun base num rem : ℕ => base * ((base + rem) / num)
    let three := advance den 2 3
    let four := advance three 3 4
    let five := advance four 4 5
    let six := advance five 5 6
    let seven := advance six 6 7
    let two := advance seven 7 2
    three % 6 = 5 ∧ four % 8 = 7 ∧
      (if den % 5 = 0 ∨ den % 5 = 2 then five % 10 = 5 else five % 10 = 9 ∧
        (if den % 9 ≠ 7 ∧ den % 9 ≠ 8 then six % 12 = 3 else six % 12 = 11 ∧
          (if den % 7 = 0 ∨ den % 7 = 4 then seven % 14 = 7 else
           if den % 7 = 2 then seven % 14 = 5 ∧ two % 4 = 1 else seven % 14 = 13))) := by
  let advance := fun base num rem : ℕ => base * ((base + rem) / num)
  let three := fun base => advance base 2 3
  let four := fun base => advance (three base) 3 4
  let five := fun base => advance (four base) 4 5
  let six := fun base => advance (five base) 5 6
  let seven := fun base => advance (six base) 6 7
  let two := fun base => advance (seven base) 7 2
  let profile := fun f n s a b c e g h : ℕ => a = 5 ∧ b = 7 ∧
    (if f = 0 ∨ f = 2 then c = 5 else c = 9 ∧
      (if n ≠ 7 ∧ n ≠ 8 then e = 3 else e = 11 ∧
        (if s = 0 ∨ s = 4 then g = 7 else if s = 2 then g = 5 ∧ h = 1 else g = 13)))
  let entry := fun base : ℕ => profile (base % 5) (base % 9) (base % 7)
    (three base % 6) (four base % 8) (five base % 10) (six base % 12) (seven base % 14) (two base % 4)
  have table : ∀ high : Fin 42, ∀ low : Fin 40,
      entry (12 * (40 * high.val + low.val) + 7) ∧ entry (12 * (40 * high.val + low.val) + 11) := by
    dsimp only [entry, profile, two, seven, six, five, four, three, advance]
    decide +kernel
  let rep := den % 20160
  let high : Fin 42 := ⟨rep / 480, by dsimp [rep]; omega⟩
  let low : Fin 40 := ⟨rep / 12 % 40, Nat.mod_lt _ (by decide)⟩
  have repClass : rep % 12 = 7 ∨ rep % 12 = 11 := by
    have modFour : rep % 12 % 4 = 3 := by
      dsimp [rep]; rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12), Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 20160)]
    have modThree : rep % 12 % 3 ≠ 0 := by
      dsimp [rep]; rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 20160)]
    have classify : ∀ value : Fin 12, value.val % 4 = 3 → value.val % 3 ≠ 0 → value.val = 7 ∨ value.val = 11 := by decide
    exact classify ⟨_, Nat.mod_lt rep (by decide)⟩ modFour modThree
  have block : 40 * high.val + low.val = rep / 12 := by
    have quotient : rep / 12 / 40 = rep / 480 := Nat.div_div_eq_div_mul rep 12 40
    dsimp only [high, low]; rw [← quotient, Nat.add_comm]; exact Nat.mod_add_div _ _
  have loc : rep = 12 * (40 * high.val + low.val) + 7 ∨ rep = 12 * (40 * high.val + low.val) + 11 := by
    rw [block]; have := Nat.mod_add_div rep 12; omega
  have small : entry rep := loc.elim (fun eq => eq ▸ (table high low).1) (fun eq => eq ▸ (table high low).2)
  have initial : den ≡ rep [MOD 20160] := (Nat.mod_modEq den 20160).symm
  have threeEq : three den ≡ three rep [MOD 10080] := advance_mod 2 3 10080 den rep initial
  have fourEq : four den ≡ four rep [MOD 3360] := advance_mod 3 4 3360 _ _ threeEq
  have fiveEq : five den ≡ five rep [MOD 840] := advance_mod 4 5 840 _ _ fourEq
  have sixEq : six den ≡ six rep [MOD 168] := advance_mod 5 6 168 _ _ fiveEq
  have sevenEq : seven den ≡ seven rep [MOD 28] := advance_mod 6 7 28 _ _ sixEq
  have twoEq : two den ≡ two rep [MOD 4] := advance_mod 7 2 4 _ _ sevenEq
  change entry den
  dsimp only [entry]
  rw [smaller_mod initial (by decide : 5 ∣ 20160), smaller_mod initial (by decide : 9 ∣ 20160),
    smaller_mod initial (by decide : 7 ∣ 20160), smaller_mod threeEq (by decide : 6 ∣ 10080),
    smaller_mod fourEq (by decide : 8 ∣ 3360), smaller_mod fiveEq (by decide : 10 ∣ 840),
    smaller_mod sixEq (by decide : 12 ∣ 168), smaller_mod sevenEq (by decide : 14 ∣ 28),
    smaller_mod twoEq (dvd_refl 4)]
  exact small

theorem unit_num (den : ℕ) (positive : 0 < den) : ((1 : ℚ) / den).num.natAbs < 2 := by
  let value : ℚ := ⟨1, den, positive.ne', by simp⟩
  have same : (1 : ℚ) / den = value := by simpa [value] using Rat.num_div_den value
  rw [same]; change 1 < (2 : ℕ); decide

theorem divides_unit (num den : ℕ) (positive : 0 < den) (factor : num ∣ den) :
    ((num : ℚ) / den).num.natAbs < 2 := by
  obtain ⟨rest, rfl⟩ := factor
  have npos : 0 < num := Nat.pos_of_mul_pos_right positive
  have rpos : 0 < rest := Nat.pos_of_mul_pos_left positive
  have nz : (num : ℚ) ≠ 0 := by exact_mod_cast npos.ne'
  have same : (num : ℚ) / ((num * rest : ℕ) : ℚ) = 1 / (rest : ℚ) := by
    rw [Nat.cast_mul]; field_simp
  rw [same]; exact unit_num rest rpos

theorem prepend {step : ℚ → ℚ} {start next : ℚ} (edge : step start = next)
    (tail : ∃ index : ℕ, ((step^[index]) next).num.natAbs < 2) :
    ∃ index : ℕ, ((step^[index]) start).num.natAbs < 2 := by
  obtain ⟨index, found⟩ := tail
  exact ⟨index + 1, by rwa [Function.iterate_succ_apply, edge]⟩

theorem edge (num den rem : ℕ) (positive : 0 < den) (parity : (den + rem) / num % 2 = 1)
    (balance : num * ((den + rem) / num) = den + rem) (short : rem < 2 * num) :
    (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))
      ((num : ℚ) / den) = (rem : ℚ) / ((den * ((den + rem) / num) : ℕ) : ℚ) := by
  simpa only [Nat.cast_mul] using raw_step num den _ rem positive (Nat.odd_iff.mpr parity) balance short

theorem class_edge (num den rem sample : ℕ) (positive : 0 < den) (npos : 0 < num)
    (atClass : den % (num * 2) = sample) (pick : (sample + rem) % (num * 2) = num) (short : rem < 2 * num) :
    (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))
      ((num : ℚ) / den) = (rem : ℚ) / ((den * ((den + rem) / num) : ℕ) : ℚ) := by
  have congr : den ≡ sample [MOD num * 2] := by change _ % _ = _ % _; rw [← atClass, Nat.mod_mod]
  have selected : (den + rem) % (num * 2) = num := Eq.trans (congr.add_right rem) pick
  have small : (den + rem) % num = 0 := by
    rw [← Nat.mod_mod_of_dvd (den + rem) (Nat.dvd_mul_right num 2), selected, Nat.mod_self]
  apply edge num den rem positive _ _ short
  · rw [← Nat.mod_mul_right_div_self, selected, Nat.div_self npos]
  · rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero small)]

theorem grow (den num rem : ℕ) (npos : 0 < num) (enough : num ≤ den) :
    den ≤ den * ((den + rem) / num) := Nat.le_mul_of_pos_right den (Nat.div_pos (by omega) npos)

theorem fits {num den : ℕ} (large : 6 < den) (bounded : num ≤ 7) : num ≤ den := by omega

theorem divides_at {den num period : ℕ} (periodic : num ∣ period) (atClass : den % period = num) : num ∣ den := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd den periodic, atClass, Nat.mod_self]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 8192 in
theorem class_counts :
    let outcome := fun den : ℕ => if den % 4 ≠ 3 ∨ den % 3 = 0 then 0 else
      if den % 5 = 0 ∨ den % 5 = 2 then 3 else if den % 9 ≠ 7 ∧ den % 9 ≠ 8 then 5 else
      if den % 7 = 0 ∨ den % 7 = 4 then 5 else if den % 7 = 2 then 7 else 6
    let total := fun category : ℕ => (List.range 1260).countP (fun den => outcome den == category)
    (total 3, total 5, total 7, total 6) = (84, 96, 6, 24) := by decide +kernel

def H1 : Prop :=
  let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
  let advance := fun den num : ℕ => den * ((den + (num + 1)) / num)
  ∀ den : ℕ, 6 < den → den % 4 = 3 → den % 9 = 7 →
    (den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4) → (den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6) →
    let last := advance (advance (advance (advance (advance (advance den 2) 3) 4) 5) 6) 7
    ∃ index : ℕ, ((step^[index]) ((8 : ℚ) / last)).num.natAbs < 2

def H2 : Prop :=
  let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
  let advance := fun den num : ℕ => den * ((den + (num + 1)) / num)
  ∀ den : ℕ, 6 < den → den % 4 = 3 → den % 9 = 8 →
    (den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4) → (den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6) →
    let last := advance (advance (advance (advance (advance (advance den 2) 3) 4) 5) 6) 7
    ∃ index : ℕ, ((step^[index]) ((8 : ℚ) / last)).num.natAbs < 2

theorem reached_unit (step : ℚ → ℚ) (num den : ℕ) (positive : 0 < den) (factor : num ∣ den) :
    ∃ index : ℕ, ((step^[index]) ((num : ℚ) / den)).num.natAbs < 2 :=
  ⟨0, by simpa using divides_unit num den positive factor⟩

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1.H2 := by
  intro first second value _ small oddDen numerator difficult
  let step := fun x : ℚ => x - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ x} : ℕ) : ℚ)
  let den := value.den
  have positive : 0 < den := value.den_pos
  have repr : (2 : ℚ) / den = value := by simpa [den, numerator] using Rat.num_div_den value
  have large : 6 < den := by
    rw [← repr] at small
    have cross := (div_lt_div_iff₀ (show 0 < (den : ℚ) by exact_mod_cast positive) (by norm_num : (0 : ℚ) < 3)).mp small
    norm_num at cross; exact_mod_cast cross
  have odd : den % 2 = 1 := Nat.odd_iff.mp oddDen
  change ¬ ((den + 1) / 2 % 2 = 1 ∨ 3 ∣ den) at difficult
  have fourClass : den % 4 = 3 := by omega
  have threeClass : den % 3 ≠ 0 := fun eq => difficult (Or.inr (Nat.dvd_of_mod_eq_zero eq))
  let advance := fun base num rem : ℕ => base * ((base + rem) / num)
  let three := advance den 2 3
  let four := advance three 3 4
  let five := advance four 4 5
  let six := advance five 5 6
  let seven := advance six 6 7
  let two := advance seven 7 2
  have threeLarge : 6 < three := lt_of_lt_of_le large (grow den 2 3 (by decide) (fits large (by decide)))
  have fourLarge : 6 < four := lt_of_lt_of_le threeLarge (grow three 3 4 (by decide) (fits threeLarge (by decide)))
  have fiveLarge : 6 < five := lt_of_lt_of_le fourLarge (grow four 4 5 (by decide) (fits fourLarge (by decide)))
  have sixLarge : 6 < six := lt_of_lt_of_le fiveLarge (grow five 5 6 (by decide) (fits fiveLarge (by decide)))
  have sevenLarge : 6 < seven := lt_of_lt_of_le sixLarge (grow six 6 7 (by decide) (fits sixLarge (by decide)))
  obtain ⟨threeClass', fourClass', rest⟩ := residue_profile den fourClass threeClass
  change three % 6 = 5 at threeClass'
  change four % 8 = 7 at fourClass'
  change (if den % 5 = 0 ∨ den % 5 = 2 then five % 10 = 5 else five % 10 = 9 ∧
    (if den % 9 ≠ 7 ∧ den % 9 ≠ 8 then six % 12 = 3 else six % 12 = 11 ∧
     (if den % 7 = 0 ∨ den % 7 = 4 then seven % 14 = 7 else
      if den % 7 = 2 then seven % 14 = 5 ∧ two % 4 = 1 else seven % 14 = 13))) at rest
  change ∃ index : ℕ, ((step^[index]) value).num.natAbs < 2
  rw [← repr]
  apply prepend (step := step) (class_edge 2 den 3 3 positive (by decide) fourClass (by decide) (by decide))
  apply prepend (step := step) (class_edge 3 three 4 5 (Nat.zero_lt_of_lt threeLarge) (by decide) threeClass' (by decide) (by decide))
  apply prepend (step := step) (class_edge 4 four 5 7 (Nat.zero_lt_of_lt fourLarge) (by decide) fourClass' (by decide) (by decide))
  by_cases early : den % 5 = 0 ∨ den % 5 = 2
  · rw [if_pos early] at rest
    exact reached_unit step 5 five (Nat.zero_lt_of_lt fiveLarge) (divides_at (by decide : 5 ∣ 10) rest)
  rw [if_neg early] at rest
  obtain ⟨fiveClass, rest⟩ := rest
  apply prepend (step := step) (class_edge 5 five 6 9 (Nat.zero_lt_of_lt fiveLarge) (by decide) fiveClass (by decide) (by decide))
  by_cases middle : den % 9 ≠ 7 ∧ den % 9 ≠ 8
  · rw [if_pos middle] at rest
    apply prepend (step := step) (class_edge 6 six 3 3 (Nat.zero_lt_of_lt sixLarge) (by decide) rest (by decide) (by decide))
    have growing := grow six 6 3 (by decide) (fits sixLarge (by decide))
    have factor : 3 ∣ six := divides_at (by decide : 3 ∣ 12) rest
    exact reached_unit step 3 _ (lt_of_lt_of_le (Nat.zero_lt_of_lt sixLarge) growing) (factor.trans (Nat.dvd_mul_right six _))
  rw [if_neg middle] at rest
  obtain ⟨sixClass, rest⟩ := rest
  apply prepend (step := step) (class_edge 6 six 7 11 (Nat.zero_lt_of_lt sixLarge) (by decide) sixClass (by decide) (by decide))
  by_cases seventh : den % 7 = 0 ∨ den % 7 = 4
  · rw [if_pos seventh] at rest
    exact reached_unit step 7 seven (Nat.zero_lt_of_lt sevenLarge) (divides_at (by decide : 7 ∣ 14) rest)
  rw [if_neg seventh] at rest
  by_cases returning : den % 7 = 2
  · rw [if_pos returning] at rest
    apply prepend (step := step) (class_edge 7 seven 2 5 (Nat.zero_lt_of_lt sevenLarge) (by decide) rest.1 (by decide) (by decide))
    have twoLarge : 6 < two := lt_of_lt_of_le sevenLarge (grow seven 7 2 (by decide) (fits sevenLarge (by decide)))
    apply prepend (step := step) (class_edge 2 two 1 1 (Nat.zero_lt_of_lt twoLarge) (by decide) rest.2 (by decide) (by decide))
    have growing := grow two 2 1 (by decide) (fits twoLarge (by decide))
    exact reached_unit step 1 _ (lt_of_lt_of_le (Nat.zero_lt_of_lt twoLarge) growing) (one_dvd _)
  rw [if_neg returning] at rest
  apply prepend (step := step) (class_edge 7 seven 8 13 (Nat.zero_lt_of_lt sevenLarge) (by decide) rest (by decide) (by decide))
  have fifth : den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4 := by omega
  have last : den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6 := by omega
  rcases (show den % 9 = 7 ∨ den % 9 = 8 by omega) with left | right
  · exact first den large fourClass left fifth last
  · exact second den large fourClass right fifth last

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

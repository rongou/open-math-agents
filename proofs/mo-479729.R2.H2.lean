import OMAReductions.R_mo_479729_R2
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! Strict log-concavity of the finite restricted-partition table.
Rows are integers whose base-2^200 digits are partition counts. The checker
verifies the partition recurrence and the strict inequalities on blocks of
digits. Beyond cap 730, deleting a part larger than 730 yields a single
upper bound valid for the remaining rows. -/

namespace PartitionRectangle
open OMA.S_mo_479729

private abbrev width : ℕ := 200
private def place (i : ℕ) := 2 ^ (width * i)
private def low (i x : ℕ) := x &&& (place i - 1)
private def drop (i x : ℕ) := x >>> (width * i)
private def digit (x i : ℕ) := low 1 (drop i x)

private theorem place_pos (i : ℕ) : 0 < place i := pow_pos (by decide) _
private theorem place_add (i j : ℕ) : place (i+j) = place i * place j := by
  simp [place, Nat.mul_add, pow_add]

private theorem low_eq (i x : ℕ) : low i x = x % place i :=
  Nat.and_two_pow_sub_one_eq_mod ..
private theorem drop_eq (i x : ℕ) : drop i x = x / place i :=
  Nat.shiftRight_eq_div_pow ..

private theorem digit_drop (x a i : ℕ) : digit (drop a x) i = digit x (a+i) := by
  simp only [digit, drop, Nat.mul_add, Nat.shiftRight_add]
private theorem digit_low {x n i : ℕ} (hi : i < n) :
    digit (low n x) i = digit x i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  simp only [digit, low_eq, drop_eq, place_add, Nat.succ_eq_add_one]
  rw [Nat.mul_assoc, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right ..)

private theorem digit_shift (x k i : ℕ) :
    digit (x <<< (width*k)) i = if k ≤ i then digit x (i-k) else 0 := by
  rw [Nat.shiftLeft_eq, show 2 ^ (width*k) = place k from rfl]
  by_cases hk : k ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left, digit, drop_eq, place_add]
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (place_pos _)]
  · rw [if_neg hk]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (by omega : i < k))
    simp only [digit, drop_eq, low_eq, Nat.succ_eq_add_one, place_add, Nat.mul_assoc]
    rw [show x * (place i * (place 1 * place j)) =
        (x * (place 1 * place j)) * place i by ac_rfl, Nat.mul_div_cancel _ (place_pos _)]
    exact Nat.mod_eq_zero_of_dvd ⟨x*place j, by ac_rfl⟩

private def count (k m : ℕ) := p (m+k) k

private theorem count_one (m : ℕ) : count 1 m = 1 :=
  Nat.le_antisymm (PartitionFewParts.one _) (PartitionMassTransfer.positive 1 m (by decide))

private def guard : ℕ := ((place 3201 - 1) / (place 1 - 1)) <<< (width-1)

set_option maxRecDepth 8192 in
private theorem guard_set : ∀ i : Fin 3201, guard.testBit (width*i.val+199) = true := by
  decide +kernel

/-- At every digit boundary the lower part occupies less than half the modulus. -/
private theorem half_low {x : ℕ} (clear : x &&& guard = 0) {j : ℕ}
    (hj : 0 < j) (hu : j ≤ 3201) : 2 * (x % place j) < place j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let t := width*i+199
  have ht : width*(i+1) = t+1 := by change 200*(i+1) = 200*i+199+1; omega
  have hg := guard_set ⟨i,by omega⟩
  have off : x.testBit t = false := by
    have e := congrArg (fun v : ℕ => v.testBit t) clear
    simpa [t, hg, Nat.testBit_and] using e
  have hmod := Nat.mod_lt x (place_pos (i+1))
  have small : x % place (i+1) < 2 ^ t := by
    by_contra! h
    have yes := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
      (show x % place (i+1) < 2^(t+1) by simpa only [place,ht] using hmod)
    have no : (x % place (i+1)).testBit t = false := by
      rw [place,ht,Nat.testBit_mod_two_pow]
      simp [off]
    simp [no] at yes
  calc
    2 * (x % place (i+1)) < 2 * 2^t := by omega
    _ = place (i+1) := by
      rw [place, ht, pow_succ 2 t]
      exact Nat.mul_comm _ _

private theorem digit_add {x y : ℕ} (hx : x &&& guard = 0) (hy : y &&& guard = 0)
    {i : ℕ} (hi : i < 3201) : digit (x+y) i = digit x i + digit y i := by
  have noCarry (j : ℕ) (hj : j ≤ 3201) :
      (x+y) / place j = x / place j + y / place j := by
    apply Nat.add_div_eq_of_add_mod_lt
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · simp [place,Nat.mod_one]
    · have := half_low hx pos hj
      have := half_low hy pos hj
      omega
  have rem (z : ℕ) :
      (z / place i) / place 1 = z / place (i+1) := by rw [Nat.div_div_eq_div_mul, place_add]
  have parts (z : ℕ) := Nat.mod_add_div (z / place i) (place 1)
  simp only [digit, low_eq, drop_eq]
  have a := parts (x+y)
  have b := parts x
  have c := parts y
  simp only [rem] at a b c
  rw [noCarry (i+1) (by omega), Nat.mul_add, noCarry i (by omega)] at a
  rw [noCarry i (by omega)]
  omega

/-- Compare the outer two rows against the central row throughout a block of digits. -/
private def packets : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c => decide (a*c < b*b)
  | d+1, a, b, c =>
    let h := 2^d
    packets d (low h a) (low h b) (low h c) &&
      packets d (drop h a) (drop h b) (drop h c)

private theorem packets_sound {d a b c : ℕ} (ok : packets d a b c = true)
    (bounds : a < place (2^d) ∧ b < place (2^d) ∧ c < place (2^d))
    {i : ℕ} (hi : i < 2^d) : digit a i * digit c i < digit b i ^ 2 := by
  induction d generalizing a b c i with
  | zero =>
    have zero : i=0 := by simpa using hi
    have single (x : ℕ) (h : x < place 1) : digit x 0 = x := by
      simp [digit,drop,low_eq,Nat.mod_eq_of_lt h]
    simpa only [zero, single a bounds.1, single b bounds.2.1, single c bounds.2.2, pow_two]
      using (of_decide_eq_true ok : a*c<b*b)
  | succ d ih =>
    let h := 2^d
    have split : 2^(d+1) = h+h := by simp [h,pow_succ,Nat.mul_two]
    have lowSmall (x : ℕ) : low h x < place h := by rw [low_eq]; exact Nat.mod_lt _ (place_pos _)
    have highSmall (x : ℕ) (hx : x < place (2^(d+1))) : drop h x < place h := by
      rw [drop_eq]
      apply (Nat.div_lt_iff_lt_mul (place_pos h)).2
      simpa only [split, place_add] using hx
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases small : i<h
    · have hlt := ih left ⟨lowSmall _,lowSmall _,lowSmall _⟩ small
      change i < 2^d at small
      simpa only [digit_low small] using hlt
    · have hlt := ih right ⟨highSmall _ bounds.1,highSmall _ bounds.2.1,highSmall _ bounds.2.2⟩
          (i:=i-h) (by omega)
      change ¬i < 2^d at small
      simpa only [h, digit_drop, Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hlt

private def block (rowOuter rowInner start d : ℕ) : Bool :=
  let n := 2^d
  packets d (low n (drop (start-1) rowOuter)) (low n (drop start rowInner))
    (low n (drop (start+1) rowOuter))

private theorem block_sound {x y start d m : ℕ} (ok : block x y start d = true)
    (pos : 0 < start) (lo : start ≤ m) (hi : m < start+2^d) :
    digit x (m-1) * digit x (m+1) < digit y m ^ 2 := by
  have sm (v : ℕ) : low (2^d) v < place (2^d) := by rw [low_eq]; exact Nat.mod_lt _ (place_pos _)
  have ix : m-start < 2^d := by omega
  have h := packets_sound (i:=m-start) ok ⟨sm _,sm _,sm _⟩ ix
  simpa only [digit_low ix, digit_drop, show start-1+(m-start)=m-1 by omega,
    show start+1+(m-start)=m+1 by omega, Nat.add_sub_of_le lo] using h

/-- The six blocks cover all central masses from 38 through 3199. -/
private def comparison (x y : ℕ) : Bool :=
  block x y 38 11 && block x y 2086 10 && block x y 3110 6 &&
    block x y 3174 4 && block x y 3190 3 && block x y 3198 1

private theorem comparison_sound {x y : ℕ} (ok : comparison x y = true)
    {m : ℕ} (hm : 38 ≤ m) (upper : m < 3200) :
    digit x (m-1) * digit x (m+1) < digit y m ^ 2 := by
  simp only [comparison, Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  by_cases h : m < 2086
  · exact block_sound a (by decide) hm (by omega)
  by_cases h' : m < 3110
  · exact block_sound b (by decide) (by omega) (by omega)
  by_cases h'' : m < 3174
  · exact block_sound c (by decide) (by omega) (by omega)
  by_cases h''' : m < 3190
  · exact block_sound d (by decide) (by omega) (by omega)
  by_cases h'''' : m < 3198
  · exact block_sound e (by decide) (by omega) (by omega)
  exact block_sound f (by decide) (by omega) (by omega)


/-- Multiplication by a truncated geometric series, one binary factor at a time. -/
private def addShifts : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f+1, s, x => if 200*3201 ≤ s then x else
    addShifts f (2*s) (low 3201 (x + (x <<< s)))

private def next (cap x : ℕ) := addShifts 12 (width*cap) x
private def ones := (place 3201 - 1) / (place 1 - 1)

/-- Row index zero stands for cap one. -/
private def row : ℕ → ℕ
  | 0 => ones
  | j+1 => next (j+2) (row j)

private def step (k a b : ℕ) : Bool :=
  let s := b <<< (width*k)
  (a &&& guard == 0) && (s &&& guard == 0) && (low 3201 (a+s) == b) &&
    (k < 40 || comparison b b)

/-- A successful step certifies the partition recurrence digit by digit. -/
private theorem step_sound {k a b : ℕ} (ok : step (k+1) a b = true)
    (agree : ∀ m < 3201, digit a m = count k m) :
    ∀ m < 3201, digit b m = count (k+1) m := by
  simp only [step, Bool.and_eq_true_iff, beq_iff_eq] at ok
  obtain ⟨⟨⟨ga,gb⟩,eq⟩,_⟩ := ok
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have e := congrArg (fun z => digit z m) eq
    simp only [digit_low hm, digit_add ga gb hm, digit_shift, agree m hm] at e
    rw [show count (k+1) m = count k m +
      (if k+1 ≤ m then count (k+1) (m-(k+1)) else 0) from PartitionMassTransfer.recurrence k m]
    by_cases small : k+1 ≤ m
    · simpa only [if_pos small, ih (m-(k+1)) (by omega) (by omega)] using e.symm
    · simpa only [if_neg small] using e.symm

private theorem step_comparison {k a b : ℕ} (ok : step k a b = true) (hk : 40 ≤ k) :
    comparison b b = true := by
  simpa [step, Nat.not_lt_of_ge hk] using (Bool.and_eq_true_iff.mp ok).2

private def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, a =>
    let b := next (j+2) a
    step (j+2) a b && walk n (j+1) b

private theorem walk_sound {a n j : ℕ} (ok : walk n a (row a) = true)
    (lo : a ≤ j) (hi : j < a+n) : step (j+2) (row j) (row (j+1)) = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact first
    · exact ih rest (by omega) (by omega)


/-- The extra contribution after allowing a part exceeding 730, including
all choices of its size. Each application raises the least degree by 731. -/
private def extra (x : ℕ) := addShifts 12 width (low 3201 (x <<< (width*731)))
private def upperRow :=
  let r := row 729
  let f := fun x => low 3201 (r + extra x)
  f (f (f (f r)))
private def slackRow := extra upperRow

private def sumOK (a b c : ℕ) : Bool :=
  (a &&& guard == 0) && (b &&& guard == 0) && (low 3201 (a+b) == c)

private theorem sum_sound {a b c : ℕ} (ok : sumOK a b c = true) {m : ℕ} (hm : m < 3201) :
    digit a m + digit b m = digit c m := by
  obtain ⟨⟨ga,gb⟩,eq⟩ : (a &&& guard = 0 ∧ b &&& guard = 0) ∧ low 3201 (a+b) = c := by
    simpa only [sumOK, Bool.and_eq_true_iff,beq_iff_eq] using ok
  have e := congrArg (fun z => digit z m) eq
  simpa only [digit_low hm,digit_add ga gb hm] using e

private theorem shift_sum {a b c k l m : ℕ}
    (ok : sumOK (a <<< (width*k)) (b <<< (width*l)) c = true) (hm : m < 3201) :
    digit c m = (if k ≤ m then digit a (m-k) else 0) +
      (if l ≤ m then digit b (m-l) else 0) :=
  (sum_sound ok hm).symm.trans (congrArg₂ Nat.add (digit_shift a k m) (digit_shift b l m))

private def upperCheck : Bool :=
  sumOK (row 729) slackRow upperRow &&
    sumOK (slackRow <<< (width*1)) (upperRow <<< (width*731)) slackRow &&
    comparison upperRow (row 729)

private def upper (m : ℕ) := digit upperRow m
private def slack (m : ℕ) := digit slackRow m

private theorem majorant (cert : upperCheck = true)
    (base : ∀ m < 3201, digit (row 729) m = count 730 m) :
    ∀ m < 3201, ∀ d, count (730+d) m + slack (m-d) ≤ upper m := by
  obtain ⟨⟨hbase,hnext⟩,_⟩ : (_ ∧ _) ∧ _ := by
    simpa only [upperCheck,Bool.and_eq_true_iff] using cert
  have initial {m : ℕ} (hm : m < 3201) : count 730 m + slack m = upper m := by
    have e := sum_sound hbase hm
    simpa only [base m hm,slack,upper] using e
  have tails {m : ℕ} (hm : m < 3201) :
      slack m = slack (m-1) + (if 731 ≤ m then upper (m-731) else 0) := by
    have e := shift_sum (a:=slackRow) (b:=upperRow) (k:=1) (l:=731) hnext hm
    by_cases h : 1 ≤ m
    · simpa only [if_pos h,slack,upper] using e
    · obtain rfl : m=0 := by omega
      simp
  intro m
  induction m using Nat.strong_induction_on with
  | h m inner =>
    intro hm d
    induction d with
    | zero => exact (initial hm).le
    | succ d prev =>
      have recurrence := PartitionMassTransfer.recurrence (730+d) m
      change count (730+d+1) m = count (730+d) m +
        (if 730+d+1 ≤ m then count (730+d+1) (m-(730+d+1)) else 0) at recurrence
      have t := tails (m:=m-d) (by omega)
      rw [show m-d-1=m-(d+1) by omega, show m-d-731=m-(730+d+1) by omega] at t
      change count (730+d+1) m + slack (m-(d+1)) ≤ upper m
      by_cases small : 730+d+1 ≤ m
      · rw [if_pos small] at recurrence
        rw [if_pos (by omega)] at t
        have u := inner (m-(730+d+1)) (by omega) (by omega) (d+1)
        change count (730+d+1) (m-(730+d+1)) + _ ≤ upper (m-(730+d+1)) at u
        omega
      · rw [if_neg small] at recurrence
        rw [if_neg (by omega)] at t
        omega

private theorem cap_mono (m : ℕ) : Monotone (fun k => count k m) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := PartitionMassTransfer.recurrence k m
  change count (k+1) m = count k m + _ at h
  change count k m ≤ count (k+1) m
  omega


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem initial_digits : ∀ i : Fin 3201, digit (row 0) i.val = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem upper_checked : upperCheck = true := by decide +kernel


private def Steps := ∀ j < 729, step (j+2) (row j) (row (j+1)) = true

private theorem row_sound (steps : Steps) (j : ℕ) (hj : j ≤ 729) :
    ∀ m < 3201, digit (row j) m = count (j+1) m := by
  induction j with
  | zero =>
    intro m hm
    rw [count_one]
    exact initial_digits ⟨m,hm⟩
  | succ j ih =>
    exact step_sound (steps j (by omega)) (ih (by omega))

private theorem assemble (steps : Steps) : OMA.R_mo_479729_R2.H2 := by
  intro K m hk _ hm hM
  change count K (m-1) * count K (m+1) < count K m ^ 2
  by_cases small : K ≤ 730
  · let j := K-2
    have hj : j < 729 := by dsimp [j]; omega
    have e : j+1+1=K := by dsimp [j]; omega
    have cmp := step_comparison (steps j hj) (by omega)
    have h := comparison_sound cmp hm hM
    have agree := row_sound steps (j+1) (by omega)
    simpa only [agree (m-1) (by omega), agree (m+1) (by omega), agree m (by omega),e] using h
  · have agree := row_sound steps 729 (by decide)
    have bounds := majorant upper_checked agree
    have up (i : ℕ) (hi : i < 3201) : count K i ≤ upper i := by
      have h := bounds i hi (K-730)
      rw [show 730+(K-730)=K by omega] at h
      omega
    have cmp := (Bool.and_eq_true_iff.mp upper_checked).2
    have h := comparison_sound cmp hm hM
    have lower : count 730 m ≤ count K m := cap_mono m (by omega)
    calc
      count K (m-1) * count K (m+1) ≤ upper (m-1) * upper (m+1) :=
        Nat.mul_le_mul (up _ (by omega)) (up _ (by omega))
      _ < count 730 m ^ 2 := by simpa only [upper, agree m (by omega)] using h
      _ ≤ count K m ^ 2 := Nat.pow_le_pow_left lower 2


/-- Materialize one packed row so neither half of the calculation needs to
retain the entire prefix. The kernel checks the value against the recurrence. -/
private def midpoint : ℕ := eval% (row 384)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem midpoint_eq : midpoint = row 384 := by decide +kernel

private def resume : ℕ → ℕ
  | 0 => midpoint
  | t+1 => next (384+t+2) (resume t)

private theorem resume_eq (t : ℕ) : resume t = row (384+t) := by
  induction t with
  | zero => exact midpoint_eq
  | succ t ih =>
    change next (384+t+2) (resume t) = next (384+t+2) (row (384+t))
    rw [ih]

private def seed (j : ℕ) := if 384 ≤ j then resume (j-384) else row j

private theorem seed_eq (j : ℕ) : seed j = row j := by
  by_cases h : 384 ≤ j
  · simp only [seed,if_pos h,resume_eq,Nat.add_sub_of_le h]
  · simp only [seed,if_neg h]


private def batch (q : ℕ) : Bool := walk (min 32 (729-32*q)) (32*q) (seed (32*q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch00 : batch 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch01 : batch 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch02 : batch 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch03 : batch 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch04 : batch 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch05 : batch 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch06 : batch 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch07 : batch 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch08 : batch 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch09 : batch 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch10 : batch 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch11 : batch 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch12 : batch 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch13 : batch 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch14 : batch 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch15 : batch 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch16 : batch 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch17 : batch 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch18 : batch 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch19 : batch 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch20 : batch 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch21 : batch 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem batch22 : batch 22 = true := by decide +kernel

private theorem batches (q : Fin 23) : batch q.val = true := by
  fin_cases q
  · exact batch00
  · exact batch01
  · exact batch02
  · exact batch03
  · exact batch04
  · exact batch05
  · exact batch06
  · exact batch07
  · exact batch08
  · exact batch09
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22

private theorem checked : Steps := by
  intro j hj
  let q : Fin 23 := ⟨j/32, by omega⟩
  have cert := batches q
  simp only [batch,seed_eq] at cert
  exact walk_sound cert (by dsimp [q]; omega) (by dsimp [q]; omega)

end PartitionRectangle

theorem OMA.solution : OMA.R_mo_479729_R2.H2 :=
  PartitionRectangle.assemble PartitionRectangle.checked

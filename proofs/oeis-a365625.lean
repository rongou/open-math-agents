import OMAStatements.S_oeis_a365625

/-! David James Sycamore recorded the terminal pair, and Michael De Vlieger tabulated the
sequence at https://oeis.org/A365625/b365625.txt. The original Lean proof in PR #67473 checked
that table. This replay finds the least unused admissible term in blocks of 100 decimal numbers.
A snapshot records the unordered set of used numbers and the last two terms. Every transition
is recomputed from the digit rule, including novelty and minimality, between consecutive snapshots. -/
namespace DigitReplay

open OMA.S_oeis_a365625

theorem forbidden_terminal
    (history : List ℕ) (hasZero : 0 ∈ history) :
    {k : ℕ | Adm (18592 :: 23674 :: history) k} = ∅ := by
  have shared : (dig 23674 ∩ dig 18592).Nonempty := by decide
  have cover : ∀ d ∈ Finset.Icc 1 9, d ∈ dig 23674 ∪ dig 18592 := by decide
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro k admissible
  change Adm (18592 :: 23674 :: history) k at admissible
  change k ∉ (18592 :: 23674 :: history) ∧
    (if (dig 23674 ∩ dig 18592).Nonempty then
      Disjoint (dig k) (dig 23674 ∪ dig 18592)
    else ¬ Disjoint (dig k) (dig 23674 ∪ dig 18592)) at admissible
  rw [if_pos shared] at admissible
  have nonzero : k ≠ 0 := by
    intro hk
    exact admissible.1 (hk.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hasZero))
  let digits := Nat.digits 10 k
  have nonempty : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nonzero
  let top := digits.getLast nonempty
  have digitMem : top ∈ digits := List.getLast_mem nonempty
  have topMem : top ∈ dig k := by
    simpa [dig, nonzero, digits] using digitMem
  have topPos : 0 < top := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 nonzero)
  have topLt : top < 10 := Nat.digits_lt_base (by norm_num) digitMem
  exact (Finset.disjoint_left.mp admissible.2) topMem
    (cover top (Finset.mem_Icc.mpr ⟨topPos, by omega⟩))

theorem next_eq_of_adm_min
    {history : List ℕ} {candidate : ℕ} (valid : Adm history candidate)
    (minimal : ∀ k < candidate, ¬ Adm history k) : next history = candidate := by
  refine IsLeast.csInf_eq ⟨valid, ?_⟩
  intro k hk
  by_contra! before
  exact minimal k before hk
/-- A digit read at a place at or below the leading digit occurs in the decimal expansion. -/
theorem digit_at_mem {n i : ℕ} (h : 0 < n / 10 ^ i) :
    n / 10 ^ i % 10 ∈ dig n := by
  have raw : ∀ (j x : ℕ), 0 < x / 10 ^ j → x / 10 ^ j % 10 ∈ Nat.digits 10 x := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simp only [pow_zero, Nat.div_one] at hx ⊢
      rw [Nat.digits_eq_cons_digits_div (by decide) hx.ne']
      exact List.mem_cons_self
    | succ j ih =>
      intro x hx
      have nz : x ≠ 0 := by
        rintro rfl
        simp at hx
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hx ⊢
      rw [Nat.digits_eq_cons_digits_div (by decide) nz]
      exact List.mem_cons_of_mem _ (ih _ hx)
  have nz : n ≠ 0 := by
    rintro rfl
    simp at h
  simp only [dig, if_neg nz, List.mem_toFinset]
  exact raw i n h

def rawDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else (2 ^ (x % 10)) ||| rawDigits fuel (x / 10)

theorem rawDigits_test {fuel x d : ℕ} (h : x < 10 ^ fuel) :
    (rawDigits fuel x).testBit d = true ↔ d ∈ Nat.digits 10 x := by
  induction fuel generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst x
    simp [rawDigits]
  | succ fuel ih =>
    by_cases hz : x = 0
    · subst x
      simp [rawDigits]
    have small : x / 10 < 10 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h)
    rw [Nat.digits_eq_cons_digits_div (by decide) hz]
    simp only [rawDigits, if_neg hz, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih small, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def digitSignature (x : ℕ) : ℕ :=
  if x = 0 then 1 else rawDigits (if x < 1000000 then 6 else Nat.log 10 x + 1) x

theorem digitSignature_test {x d : ℕ} :
    (digitSignature x).testBit d = true ↔ d ∈ dig x := by
  by_cases hz : x = 0
  · subst x
    simp [digitSignature, dig, Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [digitSignature, dig, if_neg hz, List.mem_toFinset]
  apply rawDigits_test
  split
  · assumption
  · exact Nat.lt_pow_succ_log_self (by decide) x

theorem and_zero_iff (a b : ℕ) :
    a &&& b = 0 ↔ ∀ d, a.testBit d = true → b.testBit d = false := by
  constructor
  · intro h d bit
    simpa [Nat.testBit_and, bit] using congrArg (fun m : ℕ => m.testBit d) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases bit : a.testBit d = true
    · simp [Nat.testBit_and, bit, h d bit]
    · simp [Nat.testBit_and, Bool.eq_false_of_not_eq_true bit]

theorem signature_disjoint {a b : Finset ℕ} {m n : ℕ}
    (ha : ∀ d, m.testBit d = true ↔ d ∈ a)
    (hb : ∀ d, n.testBit d = true ↔ d ∈ b) : m &&& n = 0 ↔ Disjoint a b := by
  rw [and_zero_iff, Finset.disjoint_left]
  constructor
  · intro h d hd hm
    have := h d ((ha d).mpr hd)
    rw [(hb d).mpr hm] at this
    contradiction
  · intro h d hd
    exact Bool.eq_false_of_not_eq_true fun yes => h ((ha d).mp hd) ((hb d).mp yes)

def decimalPlaces (x : ℕ) : ℕ :=
  if x < 100 then if x < 10 then 1 else 2
  else if x < 10000 then if x < 1000 then 3 else 4
  else if x < 1000000 then if x < 100000 then 5 else 6
  else Nat.log 10 x + 1

def jumpForbidden (forbidden : ℕ) (x : ℕ) : ℕ → Option ℕ
  | 0 => none
  | i + 1 =>
    let q := x / 10 ^ i
    if 0 < q ∧ forbidden.testBit (q % 10) then some ((q + 1) * 10 ^ i)
    else jumpForbidden forbidden x i

theorem jumpForbidden_sound (forbidden fuel : ℕ)
    {x stop : ℕ} (jump : jumpForbidden forbidden x fuel = some stop) :
    ∀ y, x ≤ y → y < stop → digitSignature y &&& forbidden ≠ 0 := by
  induction fuel with
  | zero => simp [jumpForbidden] at jump
  | succ i ih =>
    rw [jumpForbidden] at jump
    split at jump
    next bad =>
      obtain rfl := Option.some.inj jump
      intro y low high
      have pos : 0 < (10 : ℕ) ^ i := by positivity
      have le : x / 10 ^ i ≤ y / 10 ^ i := Nat.div_le_div_right low
      have lt := (Nat.div_lt_iff_lt_mul pos).mpr high
      have eq : y / 10 ^ i = x / 10 ^ i := by omega
      have mem := digit_at_mem (n := y) (i := i) (eq ▸ bad.1)
      intro empty
      have hasBit := (and_zero_iff _ _).mp empty _ (digitSignature_test.mpr mem)
      rw [eq, bad.2] at hasBit
      contradiction
    next => exact ih jump

end DigitReplay

namespace DigitReplay

/-- Put the low bits of a mask ten positions apart, one for each decimal tens digit. -/
def spreadDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => (spreadDigits k (m/2) <<< 10) + m%2

/-- The offsets in [0,100) whose two padded decimal digits both avoid f. -/
def suffixWord (f : ℕ) : ℕ :=
  let a := f ^^^ 1023
  a * spreadDigits 10 a

def eligibleWord (avoid : Bool) (f h : ℕ) : ℕ :=
  if digitSignature h &&& f != 0 then
    if avoid then 0 else 2^100-1
  else if avoid then suffixWord f else suffixWord f ^^^ (2^100-1)

private theorem spread_test {a : ℕ} (ha : a<2^10) (k m n : ℕ) (hn : n<10*k) :
    (a*spreadDigits k m).testBit n = (m.testBit (n/10) && a.testBit (n%10)) := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
    have hsmall : a*(m%2)<2^10 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm|hm
      · simp [hm]
      · simpa [hm] using ha
    have hshift : a*spreadDigits (k+1) m =
        2^10*(a*spreadDigits k (m/2))+a*(m%2) := by
      simp only [spreadDigits,Nat.shiftLeft_eq];ring
    rw [hshift,Nat.testBit_two_pow_mul_add _ hsmall]
    by_cases h : n<10
    · simp only [h,if_true,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
      rcases Nat.mod_two_eq_zero_or_one m with hm|hm
      · simp [hm,Nat.testBit_eq_decide_div_mod_eq]
      · simp [hm,Nat.testBit_eq_decide_div_mod_eq]
    · have hd : (n-10)/10+1=n/10 := by omega
      have hr : (n-10)%10=n%10 := by omega
      rw [if_neg h,ih (m/2) (n-10) (by omega),←Nat.testBit_add_one,hd,hr]

theorem suffixWord_test {f n : ℕ} (hf : f<1024) (hn : n<100) :
    (suffixWord f).testBit n = (!f.testBit (n/10) && !f.testBit (n%10)) := by
  have big (i : ℕ) (hi : i<10) : (1023:ℕ).testBit i = true := by
    simpa using Nat.testBit_two_pow_sub_one 10 i |>.trans (decide_eq_true hi)
  rw [suffixWord,spread_test (Nat.xor_lt_two_pow hf (by decide)) 10 _ n (by omega)]
  simp [Nat.testBit_xor,big _ (show n/10<10 by omega),big _ (Nat.mod_lt n (by decide : 0<10))]

private theorem padded_digits {h n d : ℕ} (hh : 0<h) (hn : n<100) :
    (digitSignature (100*h+n)).testBit d = true ↔
    d=n%10 ∨ d=n/10 ∨ (digitSignature h).testBit d = true := by
  rw [digitSignature_test,digitSignature_test]
  have h0 : 100*h+n≠0 := by omega
  have h1 : 10*h+n/10≠0 := by omega
  simp only [OMA.S_oeis_a365625.dig,if_neg h0,if_neg hh.ne',List.mem_toFinset]
  rw [Nat.digits_eq_cons_digits_div (by decide) h0,
    show (100*h+n)/10=10*h+n/10 by omega,
    Nat.digits_eq_cons_digits_div (by decide) h1]
  simp only [List.mem_cons]
  rw [show (100*h+n)%10=n%10 by omega,show (10*h+n/10)%10=n/10 by omega,
    show (10*h+n/10)/10=h by omega]

private theorem padded_clear {f h n : ℕ} (hh : 0<h) (hn : n<100) :
    (digitSignature (100*h+n) &&& f == 0) =
      ((digitSignature h &&& f == 0) && (!f.testBit (n/10) && !f.testBit (n%10))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,and_zero_iff,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro H
    exact ⟨fun d hd => H d ((padded_digits hh hn).2 (Or.inr (Or.inr hd))),
      H _ ((padded_digits hh hn).2 (Or.inr (Or.inl rfl))),
      H _ ((padded_digits hh hn).2 (Or.inl rfl))⟩
  · rintro ⟨hi,ht,hu⟩ d hd
    rcases (padded_digits hh hn).1 hd with rfl|rfl|e
    · exact hu
    · exact ht
    · exact hi _ e

theorem eligibleWord_spec (avoid : Bool) {f h n : ℕ} (hf : f<1024)
    (hh : 0<h) (hn : n<100) :
    (eligibleWord avoid f h).testBit n =
      ((digitSignature (100*h+n) &&& f == 0) == avoid) := by
  have hbit := (Nat.testBit_two_pow_sub_one 100 n).trans (decide_eq_true hn)
  rw [padded_clear hh hn]
  cases avoid <;> by_cases hz : digitSignature h &&& f = 0 <;>
    simp [eligibleWord,hz,Nat.testBit_xor,hbit,suffixWord_test hf hn]

end DigitReplay

namespace DigitReplay
open OMA.S_oeis_a365625

/-- The set-theoretic digit rule agrees with the comparison of two Boolean
tests, including the convention that zero has decimal digit zero. -/
theorem adm_iff_rule (a b : Nat) (tail : List Nat) (x : Nat) :
    Adm (b::a::tail) x ↔ x∉(b::a::tail) ∧
      ((digitSignature x &&& (digitSignature a ||| digitSignature b) == 0) ==
        (digitSignature a &&& digitSignature b != 0))=true := by
  have overlap : (digitSignature a &&& digitSignature b≠0) ↔ (dig a ∩ dig b).Nonempty := by
    rw [ne_eq,signature_disjoint (fun _ => digitSignature_test) (fun _ => digitSignature_test)]
    exact Finset.not_disjoint_iff_nonempty_inter
  have clear : digitSignature x &&& (digitSignature a ||| digitSignature b)=0 ↔
      Disjoint (dig x) (dig a ∪ dig b) := by
    apply signature_disjoint (fun _ => digitSignature_test)
    intro d
    simp [Nat.testBit_or,digitSignature_test,Finset.mem_union]
  have combine (P Q : Prop) [Decidable P] (u v : Bool)
      (hu : u=true ↔ P) (hv : v=true ↔ Q) :
      (if P then Q else ¬Q) ↔ (v==u)=true := by
    cases u <;> cases v <;> simp_all
  simp only [Adm,List.tail_cons,List.headD_cons]
  apply and_congr_right fun _ => ?_
  exact combine _ _ _ _ (by simpa only [bne_iff_ne] using overlap)
    (by simpa only [beq_iff_eq] using clear)

def wasUsed (small : Nat) (large : List Nat) (x : Nat) : Bool :=
  if x < 100000 then small.testBit x else large.contains x

/-- The two storage cases record exactly the selected integer. -/
theorem bitMember_set (small : Nat) (large : List Nat) (y x : Nat) :
    wasUsed (if y<100000 then small ||| (1 <<< y) else small)
      (if y<100000 then large else y::large) x=true ↔
      x=y ∨ wasUsed small large x=true := by
  by_cases hy : y<100000 <;> by_cases hx : x<100000
  · simp only [wasUsed,hx,hy,if_true,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)
  · have ne : x≠y := by omega
    simp [wasUsed,hx,hy,ne]
  · have ne : x≠y := by omega
    simp [wasUsed,hx,hy,ne]
  · simp [wasUsed,hx,hy]

/-- A candidate selected by a sound minimal search is the OEIS next term. -/
theorem step_next (a b : Nat) (tail : List Nat) (small : Nat) (large : List Nat)
    (candidate : Nat) (seen : ∀ x, wasUsed small large x=true ↔ x∈b::a::tail)
    (selected : wasUsed small large candidate=false ∧
      ((digitSignature candidate &&& (digitSignature a ||| digitSignature b) == 0) ==
        (digitSignature a &&& digitSignature b != 0))=true)
    (first : ∀ x<candidate, wasUsed small large x=true ∨
      ((digitSignature x &&& (digitSignature a ||| digitSignature b) == 0) ==
        (digitSignature a &&& digitSignature b != 0))=false) :
    next (b::a::tail)=candidate := by
  apply next_eq_of_adm_min
  · apply (adm_iff_rule ..).mpr
    refine ⟨?_,selected.2⟩
    intro h
    have := (seen candidate).mpr h
    simp [selected.1] at this
  · intro x hx h
    obtain ⟨fresh,fits⟩ := (adm_iff_rule ..).mp h
    rcases first x hx with used|bad
    · exact fresh ((seen x).mp used)
    · simp [bad] at fits

end DigitReplay

namespace DigitReplay

/-- Least hit in the half-line starting at `lo`. -/
def LeastHit (ok : Nat → Bool) (lo y : Nat) : Prop :=
  lo ≤ y ∧ ok y = true ∧ ∀ x, lo ≤ x → x < y → ok x = false

def ruleHit (avoid : Bool) (f : Nat) (used : Nat → Bool) (x : Nat) : Bool :=
  (((digitSignature x &&& f == 0) == avoid) && !used x)

theorem skip_hit (f x j : Nat) {z : Nat} (h : jumpForbidden f x j = some z)
    (used : Nat → Bool) {t : Nat} (hlo : x ≤ t) (hhi : t < z) :
    ruleHit true f used t = false := by
  simp [ruleHit, jumpForbidden_sound _ _ h t hlo hhi]

/-- Used only for the small initial prefix or above the finite novelty mask. -/
def seek (avoid : Bool) (f : Nat) (used : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, x =>
    if ruleHit avoid f used x then some x else
    let y := if avoid then (jumpForbidden f x (decimalPlaces x)).getD (x+1) else x+1
    seek avoid f used fuel (max (x+1) y)

theorem seek_sound {avoid f used fuel x y} (h : seek avoid f used fuel x = some y) :
    LeastHit (ruleHit avoid f used) x y := by
  induction fuel generalizing x with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek] at h
    split at h
    next yes =>
      cases h
      exact ⟨le_rfl, yes, by omega⟩
    next miss =>
      obtain ⟨ll,v,hh⟩ := ih h
      refine ⟨by omega, v, ?_⟩
      intro z lo hi
      by_cases hnext : max (x+1) (if avoid then (jumpForbidden f x (decimalPlaces x)).getD (x+1) else x+1) ≤ z
      · exact hh z hnext hi
      by_cases e : z = x
      · simpa [e] using Bool.eq_false_of_not_eq_true miss
      cases avoid with
      | false => simp at hnext; omega
      | true =>
        simp only [if_true] at hnext
        cases eq : jumpForbidden f x (decimalPlaces x) with
        | none => simp [eq] at hnext; omega
        | some t =>
          simp [eq] at hnext
          apply skip_hit _ _ _ eq _ lo
          omega

/-- The eligible unused positions in the current block from the starting offset. -/
def survivors (sm base offset word : Nat) :=
  ((word &&& ((sm >>> base) ^^^ (2^100-1))) >>> offset)

theorem survivors_bit {sm base r i word : Nat} (hi : r+i<100) :
    (survivors sm base r word).testBit i = (word.testBit (r+i) && !sm.testBit (base+r+i)) := by
  simp only [survivors, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.xor_true, Nat.add_assoc]

private theorem lower_bits {s i t : Nat} (h : s%2^t = 0) (hi : i<t) : s.testBit i=false := by
  simpa [Nat.testBit_mod_two_pow, hi] using congrArg (fun a : Nat => a.testBit i) h

/-- The sentinel 100000 signifies the exhaustion of ordinary unused values. -/
def seekBlocks (avoid : Bool) (f sm : Nat) (words : Nat → Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, x =>
    if x≥100000 then some 100000 else
    let s := survivors sm (100*(x/100)) (x%100) (words (x/100))
    if s != 0 then
      let i := (s ^^^ (s-1)).log2
      if x%100+i<100 && s.testBit i && s%2^i==0 then some (x+i) else none
    else
      let stop := 100*(x/100+1)
      let jump := if avoid then (jumpForbidden f x (decimalPlaces x)).getD stop else stop
      seekBlocks avoid f sm words fuel (min 100000 (max stop jump))

/-- All indices in an exhausted search interval fail either the digit condition or novelty. -/
theorem seekBlocks_sound {avoid : Bool} {f sm : Nat} {words : Nat → Nat}
    (word_ok : ∀ h i, 0<h → i<100 → (words h).testBit i = ((digitSignature (100*h+i) &&& f == 0)==avoid))
    {fuel x y : Nat} (lo : 100 ≤ x) (hi : x≤100000)
    (h : seekBlocks avoid f sm words fuel x = some y) :
    x≤y ∧ y≤100000 ∧ (y<100000 → ruleHit avoid f sm.testBit y=true) ∧
    ∀ z, x≤z → z<y → ruleHit avoid f sm.testBit z=false := by
  induction fuel generalizing x with
  | zero => simp [seekBlocks] at h
  | succ fuel ih =>
    rw [seekBlocks] at h
    split at h
    next endp =>
      cases h
      exact ⟨hi, le_rfl, by omega, by omega⟩
    next before =>
      let block := x / 100
      let r := x % 100
      let s := survivors sm (100*block) r (words block)
      have xeq : 100*block+r=x := Nat.div_add_mod _ _
      have hb : 0 < block := Nat.div_pos lo (by decide)
      have hr : r < 100 := Nat.mod_lt _ (by decide)
      have bit (i : Nat) (bound : r+i<100) : s.testBit i = ruleHit avoid f sm.testBit (x+i) := by
        rw [show s=survivors sm (100*block) r (words block) by rfl, survivors_bit bound, word_ok _ _ hb bound]
        simp only [ruleHit, ← Nat.add_assoc, xeq]
      change (if s != 0 then _ else _) = some y at h
      split at h
      next nonzero =>
        let i := (s ^^^ (s-1)).log2
        change (if _ then some (x+i) else none) = some y at h
        split at h
        next checked =>
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
          obtain ⟨⟨limit, valid⟩, lower⟩ := checked
          change r+i < 100 at limit
          change s.testBit i = true at valid
          change s%2^i = 0 at lower
          have cap : block<1000 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
          refine ⟨by omega, by omega, fun _ => (bit i limit).symm.trans valid, ?_⟩
          intro z zl zh
          have small : z-x < i := by omega
          have rewriteZ : x+(z-x)=z := by omega
          rw [← rewriteZ, ← bit (z-x) (by omega)]
          exact lower_bits lower small
        next => contradiction
      next noHits =>
        have nil : s=0 := by simpa using noHits
        let stop := 100*(block+1)
        let jump := if avoid then (jumpForbidden f x (decimalPlaces x)).getD stop else stop
        let nextStart := min 100000 (max stop jump)
        have hs : x<stop := by dsimp [stop]; omega
        have hn : x≤nextStart := by dsimp [nextStart]; omega
        obtain ⟨ny,endBound,valid,minimal⟩ := ih (x:=nextStart) (by omega) (by simp [nextStart]) h
        refine ⟨by omega, endBound, valid, ?_⟩
        intro z zl zh
        by_cases hnz : nextStart≤z
        · exact minimal _ hnz zh
        by_cases window : z<stop
        · have bound : r+(z-x)<100 := by dsimp [stop] at window; omega
          have rewriteZ : x+(z-x)=z := by omega
          rw [← rewriteZ, ← bit (z-x) bound, nil, Nat.zero_testBit]
        cases avoid with
        | false => dsimp [nextStart,jump] at hnz; omega
        | true =>
          have zjump : z < (jumpForbidden f x (decimalPlaces x)).getD stop := by dsimp [nextStart,jump] at hnz; omega
          cases eq : jumpForbidden f x (decimalPlaces x) with
          | none => simp [eq] at zjump; omega
          | some t => exact skip_hit _ _ _ eq _ zl (by simpa [eq] using zjump)

end DigitReplay

namespace DigitReplay
open OMA.S_oeis_a365625

private def repeated (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 10*repeated d k + d

private theorem repeated_strict (d : Nat) (hd : 0<d) : StrictMono (repeated d) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [repeated]
  omega

private theorem only_number (d x : Nat) (allDigits : ∀ j∈Nat.digits 10 x, j=d) :
    ∃ k,x=repeated d k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases zero : x=0
    · exact ⟨0,zero⟩
    have digits := Nat.digits_eq_cons_digits_div (b:=10) (by decide) zero
    rw [digits] at allDigits
    have last := allDigits _ List.mem_cons_self
    obtain ⟨k,short⟩ := ih (x/10) (Nat.div_lt_self (by omega) (by decide))
      (fun j hj => allDigits j (List.mem_cons_of_mem _ hj))
    exact ⟨k+1,by rw [repeated,←short,←last];omega⟩

private theorem mask_rep {d x : Nat} (hd : d<10) (positive : 0<x)
    (clear : digitSignature x &&& (1023 ^^^ 2^d)=0) : ∃ k,x=repeated d k := by
  apply only_number
  intro j hj
  have small : j<10 := Nat.digits_lt_base (by decide) hj
  by_contra ne
  have witness : ∀ (d j : Fin 10), j≠d → (1023 ^^^ 2^d.val).testBit j.val=true := by decide +kernel
  have bit := witness ⟨d,hd⟩ ⟨j,small⟩ (fun e=> ne (congrArg Fin.val e))
  have member : j∈dig x := by simpa [dig,Nat.ne_of_gt positive] using hj
  have empty := (and_zero_iff _ _).mp clear j (digitSignature_test.mpr member)
  simp [bit] at empty

private def novelty (used : Nat→Bool) (x : Nat) : Bool := decide (100000≤x) && !used x

private def repLoop (ok : Nat→Bool) (d : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, v => if ok v then some v else repLoop ok d fuel (10*v+d)

private theorem repLoop_first {ok : Nat→Bool} {d fuel k y : Nat}
    (hit : repLoop ok d fuel (repeated d k)=some y) :
    ∃ j,k≤j ∧ y=repeated d j ∧ ok y=true ∧ ∀ i, k ≤ i → i < j → ok (repeated d i)=false := by
  induction fuel generalizing k with
  | zero => simp [repLoop] at hit
  | succ fuel ih =>
    simp only [repLoop] at hit
    split at hit
    next yes =>
      cases hit
      exact ⟨k,le_rfl,rfl,yes,by omega⟩
    next no =>
      obtain ⟨j,hj,r,oky,least⟩ := ih (k:=k+1) hit
      refine ⟨j,by omega,r,oky,?_⟩
      intro i lo hi
      by_cases eq : i=k
      · simpa [eq] using Bool.eq_false_of_not_eq_true no
      · exact least i (by omega) hi

/-- When exactly one nonzero digit survives, check its repdigits from one
through forty decimal places. Confirm the chosen number with the real rule. -/
def repSearch (f : Nat) (used : Nat→Bool) : Option Nat :=
  let d := (1023 ^^^ f).log2
  if 0<d ∧ d<10 ∧ f=(1023 ^^^ 2^d) then
    match repLoop (novelty used) d 40 d with
    | none => none
    | some y => if ruleHit true f used y then some y else none
  else none

theorem repSearch_sound {f : Nat} {used : Nat→Bool} {y : Nat}
    (hit : repSearch f used=some y) :
    LeastHit (ruleHit true f used) 100000 y := by
  let d := (1023 ^^^ f).log2
  unfold repSearch at hit
  change (if 0<d ∧ d<10 ∧ f=(1023 ^^^ 2^d) then
      match repLoop (novelty used) d 40 d with
      | none => none
      | some v => if ruleHit true f used v then some v else none
    else none)=some y at hit
  split at hit
  next good =>
    obtain ⟨hd,small,mask⟩ := good
    cases e : repLoop (novelty used) d 40 d with
    | none => simp [e] at hit
    | some v =>
      simp only [e] at hit
      split at hit
      next yes =>
        cases hit
        have initial : repeated d 1=d := by simp [repeated]
        have hit' : repLoop (novelty used) d 40 (repeated d 1)=some y := by simpa only [initial] using e
        obtain ⟨k,_,eq,nov,least⟩ := repLoop_first hit' 
        have ok := Bool.and_eq_true_iff.mp nov
        refine ⟨of_decide_eq_true ok.1,yes,?_⟩
        intro x lo hi
        apply Bool.eq_false_of_not_eq_true
        intro fits
        have both := Bool.and_eq_true_iff.mp fits
        have clear : digitSignature x &&& f=0 := by simpa using both.1
        obtain ⟨i,rep⟩ := mask_rep small (by omega) (mask ▸ clear)
        have nz : i≠0 := by rintro rfl;simp [repeated] at rep;omega
        have step : i<k := (repeated_strict d hd).lt_iff_lt.mp (rep ▸ eq ▸ hi)
        have no := least i (by omega) step
        have take : novelty used x=true := by simp only [novelty,decide_eq_true lo,Bool.true_and];exact both.2
        rw [←rep,take] at no
        contradiction
      next => contradiction
  next => contradiction

end DigitReplay

namespace DigitReplay

structure Replay where
  earlier : Nat
  last : Nat
  floor : Nat
  small : Nat
  large : List Nat
  deriving DecidableEq

def maskOf (s : Replay) := digitSignature s.earlier ||| digitSignature s.last
def avoidOf (s : Replay) := digitSignature s.earlier &&& digitSignature s.last != 0
def chosen (s : Replay) := ruleHit (avoidOf s) (maskOf s) (wasUsed s.small s.large)

/-- Above the ordinary bitset, a one-digit alphabet has only repeated digits. -/
def largePick (avoid : Bool) (f : Nat) (used : Nat → Bool) : Option Nat :=
  match (if avoid then repSearch f used else none) with
  | some y => some y
  | none => seek avoid f used 20000 100000

private theorem largePick_sound {avoid f used y} (h : largePick avoid f used = some y) :
    LeastHit (ruleHit avoid f used) 100000 y := by
  cases avoid with
  | false => exact seek_sound h
  | true =>
    cases choice : repSearch f used with
    | none => apply seek_sound; simpa [largePick, choice] using h
    | some z =>
      simp only [largePick, if_true, choice, Option.some.injEq] at h
      exact h ▸ repSearch_sound choice

def pick (s : Replay) : Option Nat :=
  let avoid := avoidOf s
  let f := maskOf s
  let used := wasUsed s.small s.large
  if s.floor < 100 ∨ 100000 < s.floor then seek avoid f used 20000 s.floor
  else if f<1024 then
    match seekBlocks avoid f s.small (eligibleWord avoid f) 1100 s.floor with
    | none => none
    | some z => if z<100000 then some z else largePick avoid f used
  else none

def advance (used : Nat → Bool) : Nat → Nat → Nat
  | 0, k => k
  | n+1, k => if used k then advance used n (k+1) else k

def step (s : Replay) : Option Replay :=
  match pick s with
  | none => none
  | some y =>
    let sm := if y < 100000 then s.small ||| (1 <<< y) else s.small
    let lg := if y < 100000 then s.large else y :: s.large
    let lo := if y=s.floor then advance (wasUsed sm lg) 16 (y+1) else s.floor
    some ⟨s.last, y, lo, sm, lg⟩

def run : Nat → Replay → Option Replay
  | 0, s => some s
  | n+1, s => match step s with | none => none | some t => run n t

private theorem picked {s : Replay} {y : Nat} (h : pick s = some y) : LeastHit (chosen s) s.floor y := by
  unfold pick at h
  dsimp only at h
  split at h
  · exact seek_sound h
  split at h
  next fSmall =>
    cases eq : seekBlocks (avoidOf s) (maskOf s) s.small (eligibleWord (avoidOf s) (maskOf s)) 1100 s.floor with
    | none => simp [eq] at h
    | some z =>
      simp only [eq] at h
      have understand (j : Nat) (hj : j<100000) : chosen s j = ruleHit (avoidOf s) (maskOf s) s.small.testBit j := by
        simp [chosen, ruleHit, wasUsed, hj]
      obtain ⟨lo, cap, yes, no⟩ := seekBlocks_sound (fun h i hh hi => eligibleWord_spec _ fSmall hh hi)
        (by omega) (by omega) eq
      split at h
      next within =>
        cases h
        refine ⟨lo, (understand _ within).trans (yes within), ?_⟩
        intro x lx hx
        exact (understand _ (by omega)).trans (no x lx hx)
      next outside =>
        obtain ⟨bound, hit, minimal⟩ := largePick_sound h
        refine ⟨by omega, hit, ?_⟩
        intro x lx hx
        by_cases hx' : x < 100000
        · exact (understand _ hx').trans (no _ lx (by omega))
        · exact minimal _ (by omega) hx
  next => contradiction

private theorem advance_correct (used : Nat → Bool) (fuel k x : Nat) (lo : k≤x) (hi : x<advance used fuel k) : used x=true := by
  induction fuel generalizing k with
  | zero => simp [advance] at hi; omega
  | succ n ih =>
    simp only [advance] at hi
    split at hi
    next test => by_cases e : x=k; simpa [e] using test; exact ih (k+1) (by omega) hi
    next => omega

theorem step_sound {s t : Replay} (h : step s = some t) :
    ∃ y, LeastHit (chosen s) s.floor y ∧ t.earlier=s.last ∧ t.last=y ∧
      t.small=(if y < 100000 then s.small ||| (1 <<< y) else s.small) ∧
      t.large=(if y < 100000 then s.large else y::s.large) ∧
      ∀ x < t.floor, x<s.floor ∨ x=y ∨ wasUsed t.small t.large x=true := by
  unfold step at h
  cases eq : pick s with
  | none => simp [eq] at h
  | some y =>
    simp only [eq, Option.some.injEq] at h
    subst t
    refine ⟨y, picked eq, rfl, rfl, rfl, rfl, ?_⟩
    intro x hx
    dsimp only at hx ⊢
    split at hx
    next same =>
      by_cases before : x<s.floor
      · exact Or.inl before
      by_cases sameX : x=y
      · exact Or.inr (Or.inl sameX)
      · exact Or.inr (Or.inr (advance_correct _ _ _ _ (by omega) hx))
    next => exact Or.inl hx

end DigitReplay

namespace DigitReplay
open OMA.S_oeis_a365625

/-- The compressed replay retains the two latest terms and exact novelty
information for the entire list. Its lower search bound skips only old terms. -/
structure SoundAt (n : Nat) (s : Replay) : Prop where
  heads : ∃ tail, terms n=s.last::s.earlier::tail
  seen : ∀ x, wasUsed s.small s.large x=true ↔ x∈terms n
  zero_mem : 0∈terms n
  below : ∀ x<s.floor, wasUsed s.small s.large x=true

private theorem chosen_iff {n : Nat} {s : Replay} (hs : SoundAt n s) (x : Nat) :
    chosen s x=true ↔ Adm (terms n) x := by
  obtain ⟨tail,history⟩ := hs.heads
  rw [history,adm_iff_rule]
  have mem : wasUsed s.small s.large x=true ↔ x∈s.last::s.earlier::tail :=
    history ▸ hs.seen x
  by_cases h : wasUsed s.small s.large x=true
  · simp only [chosen,ruleHit,h,Bool.not_true,Bool.and_false,Bool.false_eq_true]
    simp only [mem.mp h,not_true_eq_false,false_and]
  · have empty := Bool.eq_false_of_not_eq_true h
    have fresh : x∉s.last::s.earlier::tail := fun m => h (mem.mpr m)
    simp only [chosen,ruleHit,avoidOf,maskOf,empty,Bool.not_false,Bool.and_true,
      fresh,not_false_eq_true,true_and]

theorem initial_sound : SoundAt 0 ⟨0,1,2,3,[]⟩ := by
  constructor
  · exact ⟨[],rfl⟩
  · intro x
    change wasUsed 3 [] x=true ↔ x∈([1,0] : List Nat)
    by_cases h : x<100000
    · simp only [wasUsed,h,if_true,show 3=(2:Nat)^0 ||| 2^1 from rfl,
        Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
        List.mem_cons,List.not_mem_nil,or_false]
      exact (or_congr eq_comm eq_comm).trans or_comm
    · have h0 : x≠0 := by omega
      have h1 : x≠1 := by omega
      simp [wasUsed,h,h0,h1]
  · decide
  · intro x hx
    change x<2 at hx
    interval_cases x <;> decide

theorem step_preserves {n : Nat} {s t : Replay} (start : SoundAt n s)
    (advance : step s=some t) : SoundAt (n+1) t := by
  obtain ⟨y,least,early,last,small,large,low⟩ := step_sound advance
  have following : next (terms n)=y := by
    apply next_eq_of_adm_min ((chosen_iff start y).mp least.2.1)
    intro x before adm
    by_cases old : x<s.floor
    · exact adm.1 ((start.seen x).mp (start.below x old))
    · have yes := (chosen_iff start x).mpr adm
      have no := least.2.2 x (by omega) before
      simp [yes] at no
  have terms_step : terms (n+1)=y::terms n := by rw [terms,following]
  have atStep (x) : wasUsed t.small t.large x=true ↔ x=y ∨ wasUsed s.small s.large x=true := by
    rw [small,large]
    exact bitMember_set _ _ _ _
  constructor
  · obtain ⟨tail,heads⟩ := start.heads
    exact ⟨s.earlier::tail,by rw [terms_step,heads,last,early]⟩
  · intro x
    rw [atStep,terms_step,List.mem_cons,start.seen]
  · exact terms_step ▸ List.mem_cons_of_mem _ start.zero_mem
  · intro x hx
    rcases low x hx with old|same|already
    · exact (atStep x).mpr (.inr (start.below x old))
    · exact (atStep x).mpr (.inl same)
    · exact already

/-- Independently computed intervals of the trace compose through their
endpoint states. -/
theorem run_sound {n count : Nat} {s t : Replay} (start : SoundAt n s)
    (closed : run count s=some t) : SoundAt (n+count) t := by
  induction count generalizing n s with
  | zero =>
    change some s=some t at closed
    cases closed
    exact start
  | succ count ih =>
    rw [run] at closed
    cases h : step s with
    | none => simp [h] at closed
    | some s' =>
      simp only [h] at closed
      have after := ih (step_preserves start h) closed
      exact (show (n+1)+count=n+(count+1) by omega) ▸ after

theorem terminal_of_sound {n : Nat} {s : Replay} (atN : SoundAt n s)
    (earlier : s.earlier=23674) (last : s.last=18592) :
    {k : Nat | Adm (terms n) k}=∅ := by
  obtain ⟨tail,history⟩ := atN.heads
  rw [last,earlier] at history
  rw [history]
  apply forbidden_terminal
  have z := history ▸ atN.zero_mem
  simpa using z

end DigitReplay

namespace DigitReplay

/-- Expand packed positions of 17 bits each to an integer membership set. -/
private def pointBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, word => (1 <<< (word % 131072)) ||| pointBits n (word >>> 17)


private def sparse1 : Nat := 0 ||| pointBits 3 0x640029e014d ||| (0x1fc001fd <<< 200) ||| (0x1f9 <<< 300) ||| (0xf <<< 444)

private def sparse2 : Nat := sparse1 ||| pointBits 1 0x1ff ||| (0x64ad23dfa6001f701 <<< 301) ||| (0x3e7f9 <<< 401) ||| (0x701 <<< 440)

private def sparse3 : Nat := sparse2 ||| pointBits 4 0x19000b20058e02bc ||| (0x8c0003deffb7ef <<< 500) ||| (0x2fcf <<< 600)

private def sparse4 : Nat := sparse3 ||| pointBits 2 0x70a0384 ||| (0x281fdff73df <<< 701) ||| (0x87f9f <<< 801)

private def sparse5 : Nat := sparse4 ||| pointBits 4 0x3e80116c08b00457 ||| (0x4013feffbf <<< 902) ||| (0xff <<< 1000)

private def sparse6 : Nat := sparse5 ||| pointBits 5 0x15b307d002ef417760bb8 ||| (0x140f3b <<< 1113) ||| (0x6f <<< 2002) ||| (0x7f <<< 2222) ||| (0xf <<< 3333)

private def sparse7 : Nat := sparse6 ||| pointBits 5 0x1a0a0bb804e201f4e0fa4 ||| (0x174009 <<< 2006) ||| (0x38be7f9fe7f9 <<< 2229) ||| (0x3d <<< 3004) ||| (0x47d0fc7 <<< 3337) ||| (0x1f <<< 4444)

private def sparse8 : Nat := sparse7 ||| pointBits 11 0x6830341615d109c884e3c271a0fa607d28238c11ba08db ||| (0xfbd <<< 2025) ||| (0x401524093e7f9 <<< 3030) ||| (0x4011f8021 <<< 3349) ||| (0x521e87e1 <<< 4449) ||| (0xf <<< 5556)

private def sparse9 : Nat := sparse8 ||| pointBits 9 0x139009c7048901f520fa80697834b812ec0820 ||| (0x5f97f5 <<< 2040) ||| (0x74f <<< 2276) ||| (0x2801c3 <<< 3048) ||| (0x47f1 <<< 4040) ||| (0x21f82c01 <<< 4465) ||| (0x407 <<< 5565) ||| (0x20181 <<< 6669)

private def sparse10 : Nat := sparse9 ||| pointBits 12 0xf308685c342c13c109df84ee8251011c008c783f5c1b9a09da ||| (0xa265dbf4030007 <<< 2037) ||| (0x1f671 <<< 2283) ||| (0x1b <<< 2322) ||| (0x41d0107 <<< 3057) ||| (0xa160b <<< 3376) ||| (0x40203 <<< 5568)

private def sparse11 : Nat := sparse10 ||| pointBits 15 0x798834501a200d0f85dd81d2a0e3106e7835a81ad20ce40521028f811ec07fb ||| (0xf63904401 <<< 2064) ||| (0x401001dd <<< 2200) ||| (0x3739 <<< 2324) ||| (0x40007 <<< 2424) ||| (0x5d0c401 <<< 3064) ||| (0x90a41 <<< 3378) ||| (0x451 <<< 4060)

private def sparse12 : Nat := sparse11 ||| pointBits 24 0xae504f0c278011c108c98464823220fda07ec837441ba00d6f06b7035b41a8e0d4606a202a8813ba09c4045082274105e0825 ||| (0x17dc8401003bd004010040100401 <<< 2240) ||| (0x360007 <<< 2427) ||| (0x7711 <<< 3085) ||| (0x27 <<< 3303)

private def sparse13 : Nat := sparse12 ||| pointBits 21 0x17780aea04f102452122608c8036b019da0ceb067503060148a0a4404f00277c13bc09b204ca0264412ee0902 ||| (0x202808001fbfed <<< 2347) ||| (0x39 <<< 2502) ||| (0x2401004010040100401 <<< 3330) ||| (0x303 <<< 3435) ||| (0x11003001 <<< 4056) ||| (0x30d <<< 4546)

private def sparse14 : Nat := sparse13 ||| pointBits 17 0x15c809f104f382792113007fd03f8c1fc20fdb0708036bc154e0a660521828a013020980 ||| (0x1c9e0197f7 <<< 2368) ||| (0x201003 <<< 2508) ||| (0x10e5 <<< 2550) ||| (0x3f <<< 3404) ||| (0x138401 <<< 3430) ||| (0x20e01 <<< 4547) ||| (0x1a0001 <<< 4647)

private def sparse15 : Nat := sparse14 ||| pointBits 17 0x1a6e0d1484f4c279413c2094583a641c6a0e340709836c415260a8e0546029a814c809fe ||| (0xe20080070000f <<< 2385) ||| (0x40240073 <<< 2602) ||| (0x1060f9fe3 <<< 3448) ||| (0x80031 <<< 3534) ||| (0xf <<< 4074) ||| (0x2008041 <<< 4559) ||| (0x10501 <<< 5579)

private def sparse16 : Nat := sparse15 ||| pointBits 26 0x3e801e630d3c069c034de1a2b0bbc859f42cf616170abe04bb0245011f208ef8475c23ac1136089a039d01c980e360717038601c2e0e16 ||| (0x2d0027b8f87 <<< 3468) ||| (0x107 <<< 3555) ||| (0x3f0f83 <<< 4078) ||| (0x2605 <<< 5067) ||| (0xf <<< 5596)

private def sparse17 : Nat := sparse16 ||| pointBits 29 0x1e6b0daf86d6034e21a210bf285f902fbe16df0b3f0560427f613f709ee84f302518123c08b6045601f540fa1076c038dc1c320de606ef0372817ea0beb ||| (0x4007d601 <<< 3001) ||| (0x165 <<< 3111) ||| (0x400501 <<< 3486) ||| (0x59 <<< 3663) ||| (0x1d <<< 4405) ||| (0x14601 <<< 5001) ||| (0x207 <<< 5656) ||| (0x8641 <<< 6001)

private def sparse18 : Nat := sparse17 ||| pointBits 32 0xfd786f1c373c1b600dac85e042dc4141f09ff04ff42776139b09cd04a34247a11e108c50460022ec116207e483b6c1d3e0e9a074b039e01cee0e59072a037fc17c20bc6 ||| (0x1d80098ff60100401 <<< 3071) ||| (0x1d <<< 3495) ||| (0x80019 <<< 3540) ||| (0x1f9 <<< 4011)

private def sparse19 : Nat := sparse18 ||| pointBits 29 0x1b620bd905eb02dc6168f0b110586c284613fc09f084f8027bc13c509cc04b0023b0119908cc046501fba0fd3077d03be41db80e9b07048380418da0c6c ||| (0x25ef7bf <<< 3136) ||| (0x10021b <<< 3545) ||| (0x149 <<< 3680) ||| (0x26b980401 <<< 4081)

private def sparse20 : Nat := sparse19 ||| pointBits 17 0x17b50bc1859fc2c4a162309920496c24b0125608cd846681fce0e7b072e0395819dc0ce5 ||| (0x58000ddf3401 <<< 3147) ||| (0x40108003cfa2001 <<< 3547) ||| (0x1f05 <<< 4107) ||| (0x193 <<< 4140) ||| (0x94000481 <<< 4569) ||| (0x21000101 <<< 5071)

private def sparse21 : Nat := sparse20 ||| pointBits 31 0x6d8c2c4815ae0ac185098284813ff09ef84f58258812a6092604908244a122008f5047a423c411d008e3046f023380ede075e83ae81d240e7c073d039e41cba0e32 ||| (0x1f8781 <<< 3168) ||| (0x10007d <<< 3311) ||| (0x8000e8b <<< 3577) ||| (0x298e73 <<< 4145) ||| (0x1d <<< 4604)

private def sparse22 : Nat := sparse21 ||| pointBits 27 0x7d2036c21ad20d1505f282f66170c0b4985a442c6c16350aeb057082b7015850ac205608284a12c5095504aa4245c119d0898841f81f680fa2 ||| (0x29be7d07 <<< 4157) ||| (0x8341e0401 <<< 4570) ||| (0x1403 <<< 4676) ||| (0x1178401 <<< 5081) ||| (0x80207 <<< 6777)

private def sparse23 : Nat := sparse22 ||| pointBits 21 0x1c3b0e1b06f34374a1ad40d4206a0c2fce17e60bc105dc82d5015cc09d084e782738138a0958048042276113a ||| (0x1000fd <<< 4022) ||| (0x1d9f41 <<< 4179) ||| (0x2010100401 <<< 4650) ||| (0x1b <<< 5106) ||| (0x4000c5 <<< 5159) ||| (0x3e1 <<< 5600) ||| (0x14006100401 <<< 5650) ||| (0x1105 <<< 6068)

private def sparse24 : Nat := sparse23 ||| pointBits 32 0xfdb07d083e821c030de786f3837901ba60b5805ab42d2414660a1b850cc2862141e09fa04ef025e212f0097404b202556128909318498024b812470917845641f6a0fac ||| (0x101004010040100401 <<< 4052) ||| (0x40013100135 <<< 4200) ||| (0x3f <<< 4414) ||| (0xc201 <<< 5012) ||| (0x10841 <<< 5689) ||| (0xe1 <<< 6161) ||| (0x38401 <<< 7002)

private def sparse25 : Nat := sparse24 ||| pointBits 24 0x1012080783812184e0c0c85f182e8616fd0b7c05b682d6213f809f204f68278c13a509d204ca025da12cb0945048cc24621230 ||| (0x200802001fb <<< 4121) ||| (0x1084401 <<< 4182) ||| (0x40014400b <<< 4226) ||| (0x9804010040100401 <<< 4451) ||| (0xa0581 <<< 5160) ||| (0x480005 <<< 5677) ||| (0x701 <<< 6012)

private def sparse26 : Nat := sparse25 ||| pointBits 27 0x70f036dc1b6c0c0d85e302f16178a0bba85d102c96164a0b20851a4284013ee09e804c402574129e094e04a1024c812060901847e4237a104c ||| (0x4fbd <<< 4207) ||| (0x2d1 <<< 4241) ||| (0xf <<< 4515) ||| (0x100420081 <<< 4658) ||| (0x1e7 <<< 5120) ||| (0x500c005 <<< 5176) ||| (0x8000808010001 <<< 6061)

private def sparse27 : Nat := sparse26 ||| pointBits 37 0x1f540fa186ec837501ba70db986b5435a619c80c2986148304a17ea0bf485f242f8217b70bb985c042e0016990b1b858c02c5c157d0a4205024272a138b096304a8824c211d108e3842e0216a10b2 ||| (0x30406380e4f940401 <<< 5162) ||| (0x701 <<< 6789)

private def sparse28 : Nat := sparse27 ||| pointBits 24 0x11cb87d283e921c0a0ddc86dd436e81b6d0d9b86cd8305418200bf785fb82e0e16a30b4e05a6c2cf8164d0b2605908294213f9 ||| (0x2b <<< 5030) ||| (0xc0be1c0b <<< 5198) ||| (0x163 <<< 5250) ||| (0x3e3 <<< 5510) ||| (0x170001 <<< 6013) ||| (0x3022010401 <<< 6062) ||| (0x1407 <<< 6876)

private def sparse29 : Nat := sparse28 ||| pointBits 29 0x208d0ffa87edc3e961c3d0e1b8703437c21bdd0ded86f2435be19ce0c5e8615430a818220c1085e5c2f2a17940b8505ab82d5214d70a6a8502c275a13ac ||| (0x80073d <<< 5257) ||| (0x11804010040100401 <<< 5551) ||| (0x78642009 <<< 6079) ||| (0x145 <<< 6200) ||| (0x8100401 <<< 7003) ||| (0x310c03 <<< 7071)

private def sparse30 : Nat := sparse29 ||| pointBits 36 0x101287ff03f861fb10fd807d783eac1f4d0e200704c38161bd20de8860bc305a182c0c0805fc42fe017de0beb05ebc2f2c17900bc385ac82c8a16130af9857c029b414d80a298503028141403 ||| (0x100401004010040018201 <<< 5023) ||| (0x1601 <<< 5223) ||| (0x101764001 <<< 5268) ||| (0x200a01 <<< 5890) ||| (0x3803 <<< 7088) ||| (0xf <<< 9000)

private def sparse31 : Nat := sparse30 ||| pointBits 30 0x473023310f0a07104382e1c140e0286f6437ae1b780dbb867243144189f0c4e061f030f418760bdc85c442d4a16760b1d858742be215900abf053ac29d214d9 ||| (0x4010005d <<< 5133) ||| (0x1cf04010003820001 <<< 5213) ||| (0x1d11 <<< 5295) ||| (0x1e048100401 <<< 6093) ||| (0x410160101 <<< 6162)

private def sparse32 : Nat := sparse31 ||| pointBits 30 0x9c401f610fae07d14394a1bdc0dec06f4c36f21b5d0d7486300314818a30c44061d02ff417f90bfc05f0c2d14164e0b188589c2be415b00a76051bc287e1435 ||| (0x85e830004021 <<< 5273) ||| (0x2601 <<< 5512) ||| (0x201203104421100601 <<< 6163) ||| (0x21b <<< 6607) ||| (0x850020001 <<< 7172)

private def sparse33 : Nat := sparse32 ||| pointBits 27 0x81683ffa1fcd0fd907e403ecc1f4c0fa2079b43cd81e1f0f0e0786c38da1c680e1487038340a1a040ced0676433a218c10c5d05ff42ff617e2 ||| (0x57000100401 <<< 6004) ||| (0x10097830461 <<< 6193) ||| (0x941 <<< 6261) ||| (0x80845 <<< 6290) ||| (0x7e00100401 <<< 7004) ||| (0x20004010201 <<< 7098)

private def sparse34 : Nat := sparse33 ||| pointBits 29 0x271011cf88cc8412420060fff87ee83f721f980fc9879d83cea1c6e0dc386e1035e01a220d0c0683833bc19db0c6f0636c31b018c30c6105ec02f40179f ||| (0x7860001 <<< 6213) ||| (0x58014529d6581 <<< 6263) ||| (0x200803860100401 <<< 7073) ||| (0x20288900401 <<< 7170)

private def sparse35 : Nat := sparse34 ||| pointBits 32 0x138888e8447342333119608080403e20070ffb07f043f801fbc0f0a873a038de1c690e230711437c41b890dc406de8345819e20cee8675031be18000bfe05e842f361792 ||| (0x40100401 <<< 6074) ||| (0x20024401100a01 <<< 6278) ||| (0x40100401 <<< 7074) ||| (0x422218201 <<< 7183) ||| (0x8b <<< 7300) ||| (0x291 <<< 7330) ||| (0x461000b1 <<< 8014)

private def sparse36 : Nat := sparse35 ||| pointBits 27 0xad9c476a22721135880003f8c1fc50fd207e483f221e1d0e7607334391e1c7c0e1a070a837c81b830d120688c340c19ca0c800638431c0183c ||| (0x4010000cc0401 <<< 6124) ||| (0x741 <<< 6234) ||| (0x190424f6001 <<< 6304) ||| (0x381 <<< 6620) ||| (0x140343 <<< 8023) ||| (0x10040583 <<< 9012)

private def sparse37 : Nat := sparse36 ||| pointBits 23 0x138d09c464e2211cc88e0c470420280fe807eec3f4a1c670e3307040380c1a2d0ce5864b030f018670c33060a0300a1804 ||| (0x100582c00380021 <<< 6327) ||| (0x2409 <<< 6401) ||| (0xc03 <<< 6671) ||| (0x941 <<< 6800) ||| (0x6781 <<< 7134) ||| (0x60220923 <<< 7213) ||| (0x1000100041 <<< 7302) ||| (0xa8681 <<< 9014)

private def sparse38 : Nat := sparse37 ||| pointBits 32 0x15b409c5048ea238b11aa08cb444e620931030080c8405c20290ffb87f503f941fc40fcd07e643eb21f4f0e8c8745c3a281cd10e658732838341bed0cea8641831e418ec ||| (0x72701001 <<< 7219) ||| (0x64020259984000e5c1 <<< 7274) ||| (0x443 <<< 7401)

private def sparse39 : Nat := sparse38 ||| pointBits 21 0x2b6a138a89018475223a211cd88e10469e2337104788184406820130ffc073f839a41c390df986fbc37aa1bcb ||| (0x15840100401 <<< 7015) ||| (0x270502001cd81 <<< 7283) ||| (0xa3 <<< 7712) ||| (0x197a481 <<< 8035) ||| (0x400100401665c1 <<< 8085)

private def sparse40 : Nat := sparse39 ||| pointBits 22 0x4e24240811f908fc047ce23a411c688e30456220d0103f081e440ee202f0fe787f383ee21e5b0e2186e4837221b8c ||| (0x3860001 <<< 7324) ||| (0x10040804708a7d9f85 <<< 7372) ||| (0x190003 <<< 7702) ||| (0x1007100401 <<< 8084) ||| (0x241005 <<< 8200) ||| (0x605 <<< 9032)

private def sparse41 : Nat := sparse40 ||| pointBits 17 0x4e2515b4891dc46b2235311a5883f041a81f760e2b07150389a1c250df806eb437461b93 ||| (0x800100030800201 <<< 7389) ||| (0xe2401 <<< 7710) ||| (0x13f88421 <<< 8130) ||| (0x1020080200611a06421 <<< 8180) ||| (0x11b <<< 8300) ||| (0x4040030003 <<< 9093) ||| (0x2090020001 <<< 9192)

private def sparse42 : Nat := sparse41 ||| pointBits 20 0x4e201d4c048ec244a11f988fbc4682209410470822840e21fdf0f2d072c4394e1c890e0386f04376e1b8e ||| (0x488401 <<< 7135) ||| (0xa9 <<< 7250) ||| (0x10020010101 <<< 7405) ||| (0x8f <<< 7730) ||| (0x400803 <<< 8209) ||| (0x47e1 <<< 9045) ||| (0x321c0040007 <<< 9102) ||| (0x21403 <<< 9232) ||| (0x4010041 <<< 11115)

private def sparse43 : Nat := sparse42 ||| pointBits 21 0x4e37271b13890474a20f8106d0836041a220bc104c0825c40f42076102c078e8393a1c930e178704437ec1bf1 ||| (0x401000081 <<< 7251) ||| (0x1b9 <<< 7350) ||| (0x80008810c00221 <<< 7415) ||| (0x807 <<< 7500) ||| (0x303 <<< 7772) ||| (0x1785822004401 <<< 8205) ||| (0x39 <<< 10007) ||| (0x20003803 <<< 11122)

private def sparse44 : Nat := sparse43 ||| pointBits 22 0xea6656d02b6795b3857222b74138f09c584e26251c1272092e0482e23e911c888e1c46cc236511b20840041fa2003 ||| (0x40100401 <<< 8006) ||| (0x33 <<< 8254) ||| (0x610084068410225a1d <<< 8281) ||| (0x103689 <<< 8402) ||| (0x891 <<< 8511) ||| (0x40100401 <<< 9006) ||| (0x150021 <<< 9135) ||| (0x80181 <<< 9292)

private def sparse45 : Nat := sparse44 ||| pointBits 19 0xaf2c56f82b75139009c7c4e3a26ac12a9891fc48f62461122a8898041d020e2105f082f43f7c1fb4 ||| (0x10000d7c401 <<< 8046) ||| (0x1000100401 <<< 8226) ||| (0x68c026650200109 <<< 8291) ||| (0x9e0401 <<< 9046) ||| (0x21010440100401 <<< 9096) ||| (0x401000200011 <<< 9190)

private def sparse46 : Nat := sparse45 ||| pointBits 18 0xea6a2b88139209ab84a4e252112618915c489a226c113188988426a2134109007f843fa41faa ||| (0xcf <<< 8352) ||| (0x19c0404217000108fe7 <<< 8383) ||| (0x2542a3 <<< 9145) ||| (0x50e8641 <<< 9195) ||| (0x4010343 <<< 20024)

private def sparse47 : Nat := sparse46 ||| pointBits 25 0xc3504e22208d4eaa2754e3a9a15b64adb056d1272a1390c9c842742139309c9449722480123c0898442802047100707f203f401f81 ||| (0x5d1 <<< 8156) ||| (0x800189bc40040011 <<< 8395) ||| (0x2351 <<< 9156) ||| (0x290cc20080401 <<< 9196) ||| (0x9c01 <<< 9294) ||| (0x1068000401 <<< 11116)

private def sparse48 : Nat := sparse47 ||| pointBits 28 0x3aaa1d54cea6c56e42b7115b689dd04e4c27250b24c58622c2f15e60939448ac244b120008484420a210410390812840902040100c07fe83fd01fe5 ||| (0x291 <<< 8356) ||| (0x12f87e21 <<< 9241) ||| (0x18401 <<< 9330) ||| (0x60102e258f <<< 10023) ||| (0x21c0041 <<< 11136)

private def sparse49 : Nat := sparse48 ||| pointBits 27 0x2b671046c75623aa915b98ada44eea2725938e89c4e4e26164b0af3c579a277713ba89dd049cc24b11218890ac485022681057082b0410c205e ||| (0xb0004f <<< 8482) ||| (0xa008003 <<< 9295) ||| (0x44f3 <<< 9349) ||| (0x10070680d <<< 10032) ||| (0x1f <<< 11162) ||| (0xa0003 <<< 11314)

private def sparse50 : Nat := sparse49 ||| pointBits 33 0x9c684e23a7119046e75653aac15bd8adca56db277e13bb49cae4e4d271d8b3dc59302c97161a0af544b2c258012aa092584920240b11e988f3c4762239d11ab88d344672232f ||| (0x201a7a9d <<< 9312) ||| (0x10009d <<< 9402) ||| (0x200103 <<< 9501) ||| (0x2361c040100401 <<< 10017) ||| (0x40100401 <<< 11117)

private def sparse51 : Nat := sparse50 ||| pointBits 22 0xeace75553a9b95cc8adee56e32b6e13bf89dd84e4527220ae544ef2277813bb0916c4870241511d388e4c47122343 ||| (0x5fe401 <<< 9057) ||| (0x12800401 <<< 9147) ||| (0xb00c021 <<< 9337) ||| (0x8401120237 <<< 9390) ||| (0x7f1 <<< 10067) ||| (0xd05 <<< 11214)

private def sparse52 : Nat := sparse51 ||| pointBits 17 0x9c6c3b2f9d970ead0755b2b9995be8add856d3272a93938574627b01356896044852241f ||| (0x53 <<< 9173) ||| (0x4c40401 <<< 9347) ||| (0x120503c6b9b0081 <<< 9396) ||| (0x8100489 <<< 9503) ||| (0xcff3 <<< 10106) ||| (0x6058001 <<< 11226)

private def sparse53 : Nat := sparse52 ||| pointBits 25 0x9c45411c1d570addc4e5c15d20ae7c4f6427b113578960c4b042555129e894a04a28251312890927c493c2497120088fdc47da23d8 ||| (0x17d9 <<< 9267) ||| (0x267b22a7 <<< 9434) ||| (0xcbf3f <<< 10122) ||| (0x100400101 <<< 11223)

private def sparse54 : Nat := sparse53 ||| pointBits 19 0x30d555b3c9c6d2b9b15cd49dd64e5f272f1395859f62c9915fe8afd84fb02586127a893c449922451 ||| (0x1cd83fcfc1 <<< 10136) ||| (0x1f <<< 11173) ||| (0x38001 <<< 11217) ||| (0x848150401 <<< 22237) ||| (0x49207 <<< 30045) ||| (0x7c1 <<< 33337)

private def sparse55 : Nat := sparse54 ||| pointBits 22 0x186ae9c6e4e24209750496824a41249d984affa57fa2b9e15cd0596a2cb416588b11c586a290414508a2804e442718 ||| (0x1f01 <<< 10165) ||| (0xe7b <<< 10201) ||| (0x9b <<< 10300) ||| (0x24090301 <<< 11227) ||| (0x180201 <<< 20047) ||| (0x3e0201 <<< 22256) ||| (0x4f <<< 30064) ||| (0x8020d <<< 44445)

private def sparse56 : Nat := sparse55 ||| pointBits 20 0x88b8271c138de8244411d1d558ea7057ff277f93bb89ccc4e612730138a057ca290514520a1084f0c277c ||| (0x1df4010040100401 <<< 10028) ||| (0x1e7c01 <<< 10203) ||| (0x40100401 <<< 11118) ||| (0x6401 <<< 11168) ||| (0x17 <<< 11262) ||| (0x87c1 <<< 22327) ||| (0x93 <<< 30073)

private def sparse57 : Nat := sparse56 ||| pointBits 31 0x2b69d38ee9c764e3920a69053276602c0d96060af3257982bcb15d94aec857512ba815ba0adbc56d42735939a09cb24e46271e0b0d858602b9614538a29450822765 ||| (0x40100401 <<< 10128) ||| (0x6fd <<< 10178) ||| (0x430401 <<< 10208) ||| (0x3f <<< 11183) ||| (0x4800060100401 <<< 11218) ||| (0x8100401 <<< 30048) ||| (0x40083 <<< 33356)

private def sparse58 : Nat := sparse57 ||| pointBits 40 0x6c81ab6c95b62ada84e3ca71e105368267412aa0951049c767d3b3d1d990ecc676622bfd95ea8aea85753278093c009cd44e6927280b3f0599e2cb7165b0b27459342c9416090b04457f42bf914848a1184f9427b8 ||| (0x40007d7e5 <<< 10226) ||| (0x135 <<< 10406) ||| (0x8007 <<< 11321) ||| (0x1781 <<< 30076)

private def sparse59 : Nat := sparse58 ||| pointBits 21 0xd90461ab2b9915b54ada9414ea0a70eb0e757e2bcd15d68ade44f022777939b49cd82ca216500b278587828af ||| (0x89c7f9c0401 <<< 10227) ||| (0x69 <<< 10308) ||| (0x371 <<< 11267) ||| (0x2c9 <<< 11448) ||| (0x429005f <<< 30334) ||| (0x41e07 <<< 33366)

private def sparse60 : Nat := sparse59 ||| pointBits 19 0x411a9b20cd9054e40271f106c282ff417e95ff8af58579c2bcd8b0f4521428c914640a2c8516228b0 ||| (0x1079b <<< 10264) ||| (0x6401 <<< 10302) ||| (0xa19 <<< 11274) ||| (0x1fc401 <<< 22268) ||| (0x820038401 <<< 22328) ||| (0xa003 <<< 30343) ||| (0xf <<< 33385) ||| (0x1e1 <<< 33438) ||| (0x60083 <<< 44467)

private def sparse61 : Nat := sparse60 ||| pointBits 19 0x411d208d9046b573c2b9a15cccae01570020d91058282714131a093d048a823b2c2f16004b00056d5 ||| (0x7e90040100401 <<< 22249) ||| (0x29f0001 <<< 22429) ||| (0x10007 <<< 22556) ||| (0xc3 <<< 33447) ||| (0x161e07c100401 <<< 44449) ||| (0x40307c1 <<< 55559)

private def sparse62 : Nat := sparse61 ||| pointBits 24 0x97e9cbf46099cd9cb56e92b741085c842941e2a0d9d06ca82a9414fa0964b18e58c22c4316190b0c658622be915edcae2a56df ||| (0x160c1f060160401 <<< 22329) ||| (0x8101c9 <<< 22559) ||| (0x7e1 <<< 33389) ||| (0x2000b <<< 33536) ||| (0x540607 <<< 55577) ||| (0xa03 <<< 66677)

private def sparse63 : Nat := sparse62 ||| pointBits 26 0x2b6735b3897f3cbf965fa4b56c5766abb2d5d90ae7b573d2b99d5c0aae045701ab74d079483c941b3164b0b24c58c92c3295f20af7c57ba ||| (0x7f3d0e4010041 <<< 22348) ||| (0xe01 <<< 22423) ||| (0x107 <<< 22577) ||| (0x47 <<< 22666) ||| (0x403008010d <<< 33455) ||| (0x8100401 <<< 66669)

private def sparse64 : Nat := sparse63 ||| pointBits 28 0x984dcc2665fb7048b57962bb315c16ae0a570122815091a845b4217a0fb50704837f4197965a0b2c4592d2c93963d0b186585f2c1d960a4b050577f ||| (0x270dc0b164011f <<< 22435) ||| (0x140701 <<< 22524) ||| (0x84000200309 <<< 33456) ||| (0x360001 <<< 33538) ||| (0x503 <<< 55588)

private def sparse65 : Nat := sparse64 ||| pointBits 28 0x82cb4133db45ed9cd6cb3abe415e60ae82573eab9a55c66ae325707a2b3514368a194503a118508c0831b418aa0b5cc50c59692c7c9621cb0805830 ||| (0x6f920481d <<< 22465) ||| (0x45d17 <<< 22535) ||| (0x14b301 <<< 22624) ||| (0x60b <<< 33466) ||| (0x509 <<< 33585) ||| (0x10007 <<< 33667)

private def sparse66 : Nat := sparse65 ||| pointBits 26 0x209b0d9df6ce7ac6115dd2aee6574b2ba115c6e8ded4215a0f3d078c8389418fa0c79063a8307417f1b8f8ccdc62a4314496ad8b31457d7 ||| (0x85001806010401 <<< 22538) ||| (0x182639100008042601 <<< 22625) ||| (0x40313 <<< 22724) ||| (0x300e0c01 <<< 33468) ||| (0x107 <<< 44556)

private def sparse67 : Nat := sparse66 ||| pointBits 25 0x1047f6cb42e5515dd4ae85573e2b8a10c3a8433421520fc5071a838c41b5a0d8905b482d141681a958b29c593a2c95164a0b1f457e1 ||| (0x1f843 <<< 22583) ||| (0xf1f <<< 22645) ||| (0xe0701 <<< 22679) ||| (0x4241c01 <<< 22726) ||| (0xaa310043f <<< 33544)

private def sparse68 : Nat := sparse67 ||| pointBits 20 0x6ce7365a9b2d29c7a424720e38ed44768b3b449d55cea725ab82d5b96638b316593c2c98164a49ce04e64 ||| (0x44018060187 <<< 22657) ||| (0x130005023 <<< 22734) ||| (0x2c03415 <<< 33574) ||| (0x41e01 <<< 33635) ||| (0x40203 <<< 33735) ||| (0xa13 <<< 33844) ||| (0xf <<< 44565) ||| (0x40141 <<< 44678)

private def sparse69 : Nat := sparse68 ||| pointBits 35 0x445e222ef04d0824541225d4c0d9726cb8b65ad8704c35961ac2bbc15dd6aeca574daba3d5c52ae1e4e24a123d071e837841bba0cd4ed2a75752cc896634b14c4f1a278813c0c9c7a4e29 ||| (0x6afa60100601 <<< 20049) ||| (0x480c01e01 <<< 22745) ||| (0x200089 <<< 22845) ||| (0x270401 <<< 40049)

private def sparse70 : Nat := sparse69 ||| pointBits 24 0x97ee41365d4ccd9e16cb9b0e1d5de69c84422e20f8ced36768a3ab59d584c514598c2cb21654cb262592b279713bc49de04e47 ||| (0x1e441 <<< 20083) ||| (0x1cf77 <<< 20228) ||| (0x8473008801 <<< 22758) ||| (0x14cc01 <<< 30079) ||| (0x4004010603 <<< 33648)

private def sparse71 : Nat := sparse70 ||| pointBits 28 0x6cf1b0e295e94af2f577aabbd15c3e9c8a421ca0fcd07e4839d419f20ce8ecca75923ac81d63ccce45e9e2d5d16678b328596c2c8716414b1d858d7 ||| (0x1a4e09a5e7c01 <<< 20235) ||| (0x4000208013 <<< 22834) ||| (0x125c00108601 <<< 30339) ||| (0x741 <<< 33739)

private def sparse72 : Nat := sparse71 ||| pointBits 35 0x368c95f24af915798ab9955c58ae2a570ca7741390a8622430fa187909268465422120fb90730839541c0a0ded06ec7724315397a90bd465ea02cb91658cb27659372c9a163d8b1ba5014 ||| (0x10773088330d <<< 20256) ||| (0x491801 <<< 22933) ||| (0x65704037 <<< 30364)

private def sparse73 : Nat := sparse72 ||| pointBits 41 0xd97557caabbe95dbcaedc5737ab9b95c68ae214e462722d0c4e8620424ba0f490740839f41cf20e2cee5277272f5a17ac8b57259d02cd7966b0b35459972ccb16550b2a0593e2c8616424b1da58e72c7093ec09e684f2b ||| (0x4fa005f97 <<< 20295) ||| (0xf370001201 <<< 30367)

private def sparse74 : Nat := sparse73 ||| pointBits 31 0x367895e9aae705715ab8895c409c8d431420f690732839741ca1de38ef1677883b951db20ed8e76b3334b199ccc5165ea12c8096400b1ee4fb227aa13cfc9e7c4f36 ||| (0x29a0003afeb <<< 20327) ||| (0x10004390001 <<< 22837) ||| (0x79 <<< 30430) ||| (0x400601 <<< 44745) ||| (0x20381 <<< 55668)

private def sparse75 : Nat := sparse74 ||| pointBits 31 0x56d0a606b085282ccc14c9b9d6da936d19b67a5b31ed9866cbf30491630cb18557e3abf095f36af9a576b2bb555d22ae904adea18a90c5286214264a0e8d074483a1 ||| (0x4c7f0307e1f <<< 33755) ||| (0x8000403 <<< 33836) ||| (0x701 <<< 33936) ||| (0xc0401 <<< 44579) ||| (0x107 <<< 44657)

private def sparse76 : Nat := sparse75 ||| pointBits 33 0x10546829ac14d209c504da8268b6935b3e6d9cc58c72be7d5de2aee7576a2ba1d5d0686314315a1285092278503bf61deb0ef5277a63bc89de40ef1e772d3b959db24ed7c76b5 ||| (0x33fcf <<< 30437) ||| (0x1b <<< 33795) ||| (0xc080281 <<< 33847) ||| (0x15c7 <<< 40078) ||| (0x120701 <<< 55679)

private def sparse77 : Nat := sparse76 ||| pointBits 33 0x15b439857cc2b65fbb05488276c13b209b6da946d28367d5b3d6d9926cc8b0e2d8712c38858c7ac61d5f86af5457a72bbf55dba9dd44319a18c8efde77af3bd71deb4ee84772c ||| (0x2001f3f <<< 30455) ||| (0x1001c9 <<< 30660) ||| (0x1b85 <<< 40087) ||| (0x3401 <<< 44685) ||| (0x2603 <<< 44845) ||| (0xf <<< 55765)

private def sparse78 : Nat := sparse77 ||| pointBits 28 0xadce4bf9a10a705b482cbba99db576da976d28b68e5b462da3062a2304a572aeaf5957ac2bd5d5dc2aed74e50a128cefc477ce3be69dd20ee8e7745 ||| (0xc05 <<< 33857) ||| (0x1f <<< 40405) ||| (0x14c7f1 <<< 40440) ||| (0x121187e1 <<< 50060) ||| (0x801401 <<< 55776) ||| (0x1807 <<< 66787)

private def sparse79 : Nat := sparse78 ||| pointBits 23 0x61a7eb73b38699bdbcded66f4737a198204c0fe606d085d842e41661d4d2ea687451b6afdb4aec39e61ceaf4f15dc08a08 ||| (0x27 <<< 30468) ||| (0xcd2007 <<< 30537) ||| (0x400906479 <<< 30673) ||| (0x40c0f823 <<< 33864) ||| (0x445 <<< 40464) ||| (0x1a0400201 <<< 66867)

private def large79 : List Nat := [555555] ++ []

private def sparse80 : Nat := sparse79 ||| pointBits 35 0x56e9eb74d387f9c3ece1ae67730c3a845b416de0b54e4bb7069b6a55b3dac39f60ab2f50172e4afae57c9abce55dfe91d54505218ed0c6a862c424d9e044f01a780a3bc61ddd0eebc775d ||| (0x119fe3f <<< 30474) ||| (0x300201 <<< 30688) ||| (0x6401 <<< 33885) ||| (0x40c05 <<< 40457)

private def large80 : List Nat := [777777,666666,444444,99999999,9999999,999999] ++ large79

private def sparse81 : Nat := sparse80 ||| pointBits 26 0x2fbe333c399dd392f9b53ada3a61d33056d63d0af3b579c237c10c9e8645431b21311097e846840741e0c8f02678123bf51df84ef6077aa ||| (0x217 <<< 30495) ||| (0xa010fe41 <<< 30534) ||| (0x63 <<< 30803) ||| (0x250c01 <<< 33938) ||| (0x11002201 <<< 40456) ||| (0xc03 <<< 89888)

private def large81 : List Nat := [8888888,4444444,55555555,7777777,888888,5555555] ++ large80

private def sparse82 : Nat := sparse81 ||| pointBits 29 0x170ecafc2440962044e8a76e76b73b1b54eda9e61d830ebd8754c34f61a530c758630b5805ab72bea55f4cafa457aaabba11c168df142659e2d0f0dc780e ||| (0x209e4002e6d <<< 30564) ||| (0x8301 <<< 30635) ||| (0xe1 <<< 30699) ||| (0x301c1 <<< 33957) ||| (0x701 <<< 34356) ||| (0x4420b <<< 40476)

private def large82 : List Nat := [77777777,6666666,44444444] ++ large81

private def sparse83 : Nat := sparse82 ||| pointBits 34 0x2e1e2e4dc726cb839dc1aadaa96d1db1525874ebecc5eb42f5917500b9755b242d8d96c68b5825ab7ac7a56322afb14707a38391be48a1c4340a03acf16e78553c1a9e0acf0507810 ||| (0x178501 <<< 30568) ||| (0x40181f0f <<< 30645) ||| (0x20783 <<< 34367) ||| (0x400301 <<< 40478)

private def large83 : List Nat := [4444444444,444444444,777777777777,77777777777,7777777777,777777777] ++ large82

private def sparse84 : Nat := sparse83 ||| pointBits 32 0xb88f441020b41053d7dde3979dc1d2dd4f6e7b373d5b542da436d1e367d9b3b2b64a5ac1ac6416310afb357ce1e084f03c780f3be91ddecc5505ea22cc79643cb216590a ||| (0x1081c0b8441081 <<< 22847) ||| (0x4110801 <<< 22946) ||| (0xf <<< 24245) ||| (0x1601 <<< 44786) ||| (0x2c040983f <<< 44864)

private def sparse85 : Nat := sparse84 ||| pointBits 26 0x2e24708b782d6414fe0a7cdcf76cfa30ec98762c3a95cac2d6316b14b19958cc2c6495f88af9e57ca2bd8d5ec4af604f4c199d0a0f04f4a ||| (0x135003f <<< 20404) ||| (0x19400f9 <<< 20502) ||| (0x70001 <<< 22879) ||| (0x50001d <<< 24252) ||| (0x30b83 <<< 40488) ||| (0x8020081 <<< 55869)

private def sparse86 : Nat := sparse85 ||| pointBits 32 0x861e421520b6d05ad82d0c151dd546eaa2754e3693db48cda4561d9ae5f172ecb6375ac6ad5c56ae0b1a258cdac6693e009efc4f4e16718b36859ae2cd196640a08c502f ||| (0xf01 <<< 40498) ||| (0x1c7f1 <<< 40540) ||| (0xa8200d01 <<< 44957) ||| (0xf <<< 50506) ||| (0x100400087e1 <<< 50550)

private def sparse87 : Nat := sparse86 ||| pointBits 25 0x17df3981bc46da187b085e842ac16d60b46da5a6d23ae5fd6c96b58558ce2bef55f76afb04f4f19a68c5185ed52f6317b04a0625030 ||| (0x5d400b <<< 20426) ||| (0x5f9 <<< 20552) ||| (0x400425 <<< 20580) ||| (0x501d <<< 22965) ||| (0x80218f <<< 40557) ||| (0x80017 <<< 50566) ||| (0x8020401 <<< 56558)

private def sparse88 : Nat := sparse87 ||| pointBits 29 0x17e05afc2cc12660830d028460421c210cd085f75583aa95d548dd006d4fad6396b08afc54f9227c0d3d409e9f352d99a70cd3659a428a114500a1bc50dc ||| (0x802005 <<< 20447) ||| (0xf0449800caf <<< 20565) ||| (0x100015 <<< 22974) ||| (0xa03c1 <<< 50569) ||| (0x40d <<< 68686)

private def large88 : List Nat := [88888888,9999999999,999999999] ++ large83

private def sparse89 : Nat := sparse88 ||| pointBits 32 0xbf03dcb82bf1d33c49825cc12a18b70c5a75533866db4b2c59b62c9afbd17da0afc657d7a7c153e089ec64f6227b013d426a5c335219a80b3aa59c82cdf9418ca0c45061 ||| (0x79415035 <<< 20450) ||| (0x31400801 <<< 20598) ||| (0x10019 <<< 20704) ||| (0x1100041 <<< 24258) ||| (0xc0b <<< 40574)

private def large89 : List Nat := [7777777777777,888888888,666666666,66666666] ++ large88

private def sparse90 : Nat := sparse89 ||| pointBits 29 0x17ebbbf5cdcc5ee62572e5a4ee4d075f77ce8cb6ea8373e5b9dedabc62d23168d8b3abef85acf2d6515f72abe04fb027ca13d9062aa2f6e14394a1c25094 ||| (0x802b9a001007 <<< 20457) ||| (0x18060001 <<< 20569) ||| (0x10013 <<< 20804) ||| (0x2c1b <<< 22985) ||| (0x40300d <<< 40566)

private def large90 : List Nat := [8888888888888,888888888888,88888888888,77777777777777,8888888888,44444444444] ++ large89

private def sparse91 : Nat := sparse90 ||| pointBits 34 0x308e97ecda4f04453a208708c18438bef41d558ea377519ba33dba02bd415cbbae5656ca4b1894f63a79dcc556628d2f6497b0cbd725ea52ceb94698a3485149287a143c8a12a5091 ||| (0x180a01 <<< 20456) ||| (0x1d <<< 20495) ||| (0x350001 <<< 20524) ||| (0x6e5 <<< 20650) ||| (0x80711 <<< 40586) ||| (0x10d <<< 50597)

private def large91 : List Nat := [6666666666,99999999999,88888888888888] ++ large90

private def sparse92 : Nat := sparse91 ||| pointBits 31 0x5fb3e94114a049a0f4adea1a2d0d046ead37565baa2c5af62d72ea797506b9805acc2d6593ec89f014f45a7a00c57662b8315497d98bdbe5edd2f6514558a0f85007 ||| (0x401004010f <<< 20546) ||| (0x405791 <<< 20658) ||| (0xa800d <<< 20725) ||| (0x8e21 <<< 40645) ||| (0x70001 <<< 45459)

private def large92 : List Nat := [777777777777777,66666666666,444444444444] ++ large91

private def sparse93 : Nat := sparse92 ||| pointBits 34 0x296d934289a13cc26a10e700148009b97a9c33ae0f37078b83a9c1acdd646eb1b756dba26dd0c6e8536aa1b4b69ed148eca11a4d510680233ff19a94b5e4596d2cac94560a1865090 ||| (0x20880200802000f <<< 22936) ||| (0x1f67 <<< 23227) ||| (0x908079 <<< 25262) ||| (0x10088020f01 <<< 33958)

private def sparse94 : Nat := sparse93 ||| pointBits 41 0x156ebab7155b867101117988a8c34621a0b08b982a8b9821cc0add526d5a36ac5b556da9648ed22875141284b9425c1e0bcf05c77e73be19df08dcf46e4436251aa34d04c6803315f18af0c56a5af32891143e4a18850bd ||| (0x80a26d41b6801 <<< 20339) ||| (0x45b <<< 23252) ||| (0xc0401 <<< 30579)

private def sparse95 : Nat := sparse94 ||| pointBits 40 0xc2e1e1706ea875f8fa94654a2a9c672b7b88dec45b21a3308c384344219dd55aea5f752db83d1bacadd5c6e85b74098bb4c5b162d831699334a8a234267a1335097684ba3c6a9e348f17a78ba3c5c9df74a24850c5 ||| (0x12081 <<< 25279) ||| (0x8000803e0600f <<< 30755) ||| (0x12002d <<< 30833) ||| (0x60200401 <<< 55968)

private def large95 : List Nat := [666666666666,999999999999] ++ large92

private def sparse96 : Nat := sparse95 ||| pointBits 42 0x30bab8248a95054a7a6147116f846a401de003d001d755b3aab9c9bae4bf6eb7375b5baccdd176e8a37435b566dab2633ab19c18c188a1e4261a1308f07e7827352e999d4c76a63b228ae94570a2b25113288814438a1ec4f99 ||| (0x12001393 <<< 20678) ||| (0xa02f <<< 20777) ||| (0x245 <<< 23257) ||| (0x43f <<< 50655)

private def large96 : List Nat := [9999999999999] ++ large95

private def sparse97 : Nat := sparse96 ||| pointBits 46 0x30baf8249baa3d5bb2a6a9535295c2446fe1a450d20846bc23561170eab77557b8679bb66dd706eb7b754dba06c5ea4ae1237cd099878a33c501e21cf0ee722637401b914d51c682a335399a74c76c5133288a14350a1a250d02847941eca02e4f85 ||| (0x1567d19 <<< 20375) ||| (0x67 <<< 23267) ||| (0x10700401 <<< 30765)

private def sparse98 : Nat := sparse97 ||| pointBits 43 0x61a770d178689c1295e676f3355745a9b34e226711130a59852425f9e61cc6114af7a570d23b68a0b3c529e230f114722d384b1aa48d51e66b4316416c68a2e8517228b014578a2ae5143289a143f0a1f450f32819140ac9f5c4fac ||| (0x2cd <<< 20630) ||| (0x2b <<< 20757) ||| (0x240f <<< 23275) ||| (0xf83 <<< 30788)

private def large98 : List Nat := [777797,999999999999999,777779,888888888888888,7777777777777777,99999999999999,222222] ++ large96

private def sparse99 : Nat := sparse98 ||| pointBits 35 0x6094ef37176d7bb69dd5beead7536898573b2e1c9c6e0d74708a2895143e78d73c5d9e1d4f0ae74e93a711c9cce4d866aa31e818b4cc5925b1e2d8e96c6cb5ec5ae128929435ca16e509e ||| (0x80200802000fb <<< 20532) ||| (0x71 <<< 20733) ||| (0x2400061 <<< 20833) ||| (0x168b <<< 30856)

private def large99 : List Nat := [88888888888888888,77777777777777777,22222222,8888888888888888,777977,9999999999999999,2222222,777799] ++ large98

private def sparse100 : Nat := sparse99 ||| pointBits 38 0x2f37776ffbb7dc50b2010300786eda35b619802cbfe62f6b17ad335691fd4570a2b3d146e8a274513203b4f14c78953a941b13cd05666b831e9957c8abe051aa28d3945eca28c51392880142b4a1365071 ||| (0x5900401 <<< 20673) ||| (0x10051 <<< 20759) ||| (0x116401 <<< 23279) ||| (0x161 <<< 23327) ||| (0x102400b <<< 30936)

private def large100 : List Nat := [999999999999999999,6666666666666,333333,888888888888888888,99999999999999999] ++ large99

private def sparse101 : Nat := sparse100 ||| pointBits 30 0x2f58d5a5a95c2c0fee0104f3367989376f5bb6cddb56e8ab307d9838c61362f622b8d15a080ee3c761e3acd9026c7c31dc16d30b5ee517528b19456ca2b450ff ||| (0x4004024080e001 <<< 20753) ||| (0x28011 <<< 20905) ||| (0x2001d <<< 22003) ||| (0x1000701 <<< 23328) ||| (0x200749 <<< 30867) ||| (0x20002a1 <<< 35368)

private def large101 : List Nat := [777777777777777777,33333333,222222222,3333333] ++ large100

private def sparse102 : Nat := sparse101 ||| pointBits 38 0x305595a5caba34348e119708ca846141689c35ed0555d422e62d7312b9865ac7a38891c3e8e104568a28c90c94862d4311a1329098080ef3c4f1aa5cd068683031ed18f50bdc05ed72f669667ca2f85164 ||| (0x1b <<< 22022) ||| (0x1c00401004000f701 <<< 23234) ||| (0x200c020008421 <<< 23324) ||| (0xf01 <<< 26278)

private def sparse103 : Nat := sparse102 ||| pointBits 39 0x5eb26b4dd5750aba7c35a21acd097f848d42331d574bd694f64a3854f14e789f3c3c1e1c8f03078173c0a1df98efb877b9384e1ba04d5386a98341d1a0b0d00a6804335d99ae4b5fc519028bf14594a21650da ||| (0x100401004000f <<< 20346) ||| (0x58100021 <<< 20769) ||| (0x1070000f7 <<< 23342) ||| (0x10a0001 <<< 34369)

private def large103 : List Nat := [777979] ++ large101

private def sparse104 : Nat := sparse103 ||| pointBits 44 0xc156deb9ef5c95a7095efcaf7a45990d7a86b4c262213030924848e4246e0b56eab85eb72ea856ca8b5974fa127cad3db49ed84900a38651c308685434221a090cb486534325a0425020c80f040761e3d8f1e666ba2f7097b2c9f8e4fb3 ||| (0x401004000f <<< 30746) ||| (0x6b <<< 30843) ||| (0x100f261 <<< 30884)

private def large104 : List Nat := [666666666666666,99999999999999999999,66666666666666,9999999999999999999,777997,8888888888888888888] ++ large103

private def sparse105 : Nat := sparse104 ||| pointBits 38 0x30cfd8573c2b8615570aa55b24ad9156b2ab59333c599ddc472a237d092575603aae56b329f2d4f9623868ea5e6e84341a9a0b4bed0560b28de146aca350516c28b5145a0a27c513a289814434a2185010 ||| (0x55 <<< 20640) ||| (0xcdf <<< 20866) ||| (0x800181 <<< 23369) ||| (0x5000101 <<< 24268) ||| (0x228f <<< 40667)

private def large105 : List Nat := [88888888888888888888] ++ large104

private def sparse106 : Nat := sparse105 ||| pointBits 40 0xafc856cdab5a72be88d0f44702124d0869799d2ea156b4099e149b4a4d9524048f1c478ca38a51c368686432aa0430f1b478ae3c251c348d8a06862341f1a0d8ac5856102b0715830abf051c128df146ec9fa04fce ||| (0x2f998001 <<< 20863) ||| (0x1ccc001 <<< 23364) ||| (0x264f <<< 30967)

private def large106 : List Nat := [666668,2222222222,777999,6666666666666666,888888888888888888888] ++ large105

private def sparse107 : Nat := sparse106 ||| pointBits 48 0xc340e0adad08b683ead96d6b52679b2f6295f4c471e1af8f49e5b1c27d193dca95f4478ea1a2d0cba810d40851e40cf20478dc3c6b1e2e0f13478903c3f9c360d0cc6844341f97ba8b88c5b7e2b08947a8a39851c028df945c0a2de50fe285394034a0064ff9 ||| (0x47b <<< 20433) ||| (0x8079 <<< 20893) ||| (0x621 <<< 23384)

private def large107 : List Nat := [666686,779779,779777] ++ large106

private def sparse108 : Nat := sparse107 ||| pointBits 37 0x182b7ad9752dc28269412e9c6cce36271a10d7d5b2e2d9313e929eec4903a1a310cb8813840871e41cd9045f6b2e2396e08b7005b7f2b0915820abe8519e28ca14628a2e2516b28b11441ca1524fef ||| (0x3dd <<< 20930) ||| (0x21045 <<< 20960) ||| (0xf <<< 23396) ||| (0x3b <<< 30943)

private def large108 : List Nat := [888888888888888888888888,88888888888888888888888,66666666666666666,8888888888888888888888,3333333333,22222222222,333333333,999999999999999999999,779797] ++ large107

private def sparse109 : Nat := sparse108 ||| pointBits 32 0xafccd2e6297294170a0b548b3dd97ceac35d51ad68d3dce9bfd4cf3a3cdd1c48865f4089a0440d114686734201a0dcbed45c502e2597128a21450d62861142e0a146509a ||| (0x100648e2000a7 <<< 20942) ||| (0x53 <<< 22036) ||| (0x2e7 <<< 23427) ||| (0x5b20002008001 <<< 30949)

private def large109 : List Nat := [6666666666666666666,7777777777777777777,666666666666666666] ++ large108

private def sparse110 : Nat := sparse109 ||| pointBits 33 0x1869ca1c348baa3447092e767a3b305d97ebaa24f7324e45271a8f3b479d21aa50d1e868e40789b22cd90c68c6343417df0bef45c542e2897130a40852012900147b8a3c851d2 ||| (0x140d73000761 <<< 22038) ||| (0xce3 <<< 23437) ||| (0x1b2003a1 <<< 33039)

private def large110 : List Nat := [666688,333333333333,33333333333] ++ large109

private def sparse111 : Nat := sparse110 ||| pointBits 40 0xacbe50f0a871933ce8d283dda1eecabd735eb92eac97302b1a64bd8a57d524068a334355219790cb68651431b9ba28d9186a99316918b44c58e5f7f2fbf17b9cbda65d0e2e57972acb9545bb12dd816b58b59a511c ||| (0x60d <<< 22074) ||| (0x4010040007601 <<< 23345) ||| (0x204401 <<< 23425) ||| (0x8025 <<< 33068) ||| (0x2411 <<< 34435)

private def large111 : List Nat := [779979,779977,779799] ++ large110

private def sparse112 : Nat := sparse111 ||| pointBits 48 0xc318e18c308f35b37a1e44e36a679f1e758e0bc704a34aae1b14f46a5ed92bf292114348a042cf21679083c751e384f15e78863c3e9e088f0326e8b355098f54c77263b72fb615888a3a851bd28ca945e4a26251122884941c8a07e503627f293f4c9f044f79 ||| (0x80431 <<< 20978) ||| (0x2020003791 <<< 23445) ||| (0x10043 <<< 34477)

private def large112 : List Nat := [797777,779999,779997] ++ large111

private def sparse113 : Nat := sparse112 ||| pointBits 34 0x30c7584e3c255e129ab3014e369a0fc8fee47f122ed8f4ec79e5756abaab5d542e629636cb1ac58d3a7d293e529e974f4b27a552fc695fe49062482d0d688217410a17e00bdd2516d ||| (0x24190040007 <<< 30957) ||| (0x198160007731 <<< 33045) ||| (0x77 <<< 34453)

private def large113 : List Nat := [797779,777787,77777777777777777777,8888888888888888888888888,777778] ++ large112

private def sparse114 : Nat := sparse113 ||| pointBits 40 0xc334618eeb35159a49a18cd0a65d092419920b447262390c63e630ab185175c8bab75d562c6dd3ed29f684fb2a7d2d14726aa331f218f5cc7ac5f7d2fb697da4bdd65cb02df296f8cb7c456b82b229467ca3165176 ||| (0x60480400076a1 <<< 20945) ||| (0x3681 <<< 22045) ||| (0xb1 <<< 40750)

private def large114 : List Nat := [44444444444444,4444444444444,777877,777788,797799,797797] ++ large113

private def sparse115 : Nat := sparse114 ||| pointBits 36 0xc273d627a71c534339a1949c8dc1d6cd2d66953190d3e989c034bf4257fd26d48ae5451da1ae10d6e86af410da0864d9666cae355118fe0c7dc63e72e5a172c4b7785bbb2dda957e4a3b251c7 ||| (0x6011 <<< 20985) ||| (0xac06400041100441 <<< 22029) ||| (0x4b <<< 22202) ||| (0x1b9203 <<< 33078)

private def large115 : List Nat := [797977,777777777777777777777] ++ large114

private def sparse116 : Nat := sparse115 ||| pointBits 39 0x47a862866e0f5633c2ed217604bae85d73aead9755a9f3643d6a1af90d7286ab420420e9105b88246411e208c9043a821c410c2052ce1b2709d36419b144c7d25fac2fcd17e60bf025d722e5c972d4af045780 ||| (0x771 <<< 22089) ||| (0x401004010029 <<< 22204) ||| (0x740100401 <<< 22270) ||| (0x20190001 <<< 23459) ||| (0x40100401 <<< 33370)

private def sparse117 : Nat := sparse116 ||| pointBits 39 0x5a211c9cce0fb5f7f2fbe57da2bae958d6a7e212f6e9392457aa28f10d6a840b4170a0b7d055482a0414b1c38ce1c470dc36481b234c8f45d0f2df216f04b77a59122c88162b8b15857e72bf315f90af6457a8 ||| (0x20080200801d <<< 22305) ||| (0x400ce00100401 <<< 22370) ||| (0x20083 <<< 25578) ||| (0x77 <<< 33403)

private def large117 : List Nat := [555555555] ++ large115

private def sparse118 : Nat := sparse117 ||| pointBits 46 0x30a176b01b57d5a22e3888c6455da5ac6c1528aa4f0527727cdd38728b094573a2b4d148e8a43443aa20450d8686bf41d420e9d0644830e418220be8e1f463f42fd997eb8bf445cbb2df616f9cb78a5bc42cec165d0b16658b02c57960a8af3c5787 ||| (0x10040100400ec00100401 <<< 22470) ||| (0x63 <<< 22803) ||| (0xe400100401 <<< 33470)

private def sparse119 : Nat := sparse118 ||| pointBits 55 0x562929ca32e879002b415d8ca4b1f358f92c6ed635ea9465282294093e8e8af74569221d9102487ae423aa11bd08d8840f4206a103107e883ea41eb20f31078483ac41d5a0ea5066c832c365a191f4c12860922fce97e10bb805cdc2e5d172b0b7da5be82de316efcb3b459762c7e163c8b07c5834 ||| (0x200802008019 <<< 22705) ||| (0x802008005 <<< 22805) ||| (0x17 <<< 34533)

private def sparse120 : Nat := sparse119 ||| pointBits 49 0x18694b5a056c32b1b54e5481fe3939da958cd4b66a42fc09760ab1ed58f62c6b9633a97e94712a28a5102c87b14361213410860842642081c400c930647f31fa98f74c5a05f882fc397e18ba285d102e37971b8b8ae5c562e2696f28b78e5b452d9e16580b2ac5942 ||| (0x17 <<< 23003) ||| (0x1c1 <<< 23456) ||| (0x10301 <<< 23526) ||| (0x3781 <<< 34456)

private def sparse121 : Nat := sparse120 ||| pointBits 51 0x619b6b6214f5fa2c2cee81af72d7b66a56b41a58da8c5f85f81a7b49387e97ed443da2071103686ea437421b010d6c8458421d210450434813e4094a0480f21478f5326f18570c2b45fca2e8c171d4b8e85c722dfb96fc0ac6a56302b14147e8a3ca51dc28c0945e0a15c50a5 ||| (0x400ce001 <<< 22890) ||| (0x48020001b <<< 23465) ||| (0x3401 <<< 45546)

private def sparse122 : Nat := sparse121 ||| pointBits 42 0x30d3d869ac34ae143ed92b5b347304b97adbabad4b662feafcd17e60b21a5908ac84163fab1fc58dc2c6c53f209f8d4fc627b653da697f2478f238b1148884d44269a0e41063082e2415a209f904a08148409698f78b3c05631 ||| (0x379 <<< 33600) ||| (0x40100401 <<< 33630) ||| (0x4c001 <<< 33890) ||| (0xc6f1 <<< 34539)

private def large122 : List Nat := [444448,666866] ++ large117

private def sparse123 : Nat := sparse122 ||| pointBits 44 0xc339dad1e9efb4f62767d374598db2c6a262ff2fd617e6ab21458dd27e493f229f664572228e8c7e463e030d417ea0bf485f8e2fc517ba0bdbc5c822df916fa4b39c59c42cd316670b32458202bf515ef0af0c57222b7a15af8aca05646 ||| (0x100175 <<< 22600) ||| (0x4004d <<< 24002) ||| (0x22b <<< 40685)

private def large123 : List Nat := [666868,444449,888889,9999999999999999999999,666669] ++ large122

private def sparse124 : Nat := sparse123 ||| pointBits 49 0x18677acf5d63829f013ba87de93b301cc1edd71688eb41ad6cbc9ef14a3822c2d15cc887f43a521d2508e48444420720e68e2026d6034661a328d09064e1320c99058c7fe63e12e8c97220b90c5c832e2917120b80059b02cbd16530b22c58a22c4c16144b0965758 ||| (0x40100401 <<< 22630) ||| (0x34009 <<< 23006) ||| (0x40100401 <<< 33930) ||| (0x14000401 <<< 33980)

private def large124 : List Nat := [444494,888898] ++ large123

private def sparse125 : Nat := sparse124 ||| pointBits 37 0x15af69dd4ce38dcc24bf625faeafd716b449f964a39a3281147a88b8440ba1bed09b284d5389e9c4f0e26c68f234771a12cd082659232c818ff8c35a61aa2e8d17454b8b65c5a2dfc96fe0b7e65a28 ||| (0x1ddf77 <<< 23024) ||| (0x50009 <<< 24006) ||| (0x439 <<< 34030)

private def large125 : List Nat := [888988,666888,666886,888899] ++ large124

private def sparse126 : Nat := sparse125 ||| pointBits 38 0x3072d5afc767e3992dcc26de176a5bb05318250bf675fb32cc51643cb21b590aa328d148c88bb437f21bf0e280692a342519508c9f864e53272186b8bf165dda2eec97448b9125c012dfe16fe8b5445aa0 ||| (0x6afbb <<< 23045) ||| (0x1c3 <<< 23082) ||| (0x378d <<< 34036)

private def large126 : List Nat := [444444444444444,999999999999999999999999,99999999999999999999999] ++ large125

private def sparse127 : Nat := sparse126 ||| pointBits 32 0xc1cedb26ebfd504068202bf211e944d5116a882d9356c72b24d59262c87d63fcabe44fc727be13dee875343a621c0d0dfe852a38a31a4b8d19a61da2eee97478b9185c28 ||| (0x4e1 <<< 23059) ||| (0x9f <<< 23092) ||| (0x47 <<< 23203) ||| (0x24e1 <<< 23549) ||| (0x65003 <<< 25008) ||| (0x639 <<< 34050)

private def large127 : List Nat := [222222222222,4444444444444444,3333333333333,66666666666666666666] ++ large126

private def sparse128 : Nat := sparse127 ||| pointBits 31 0x60f72b664fc867a6335f5dafa8d51b6a8d2cde566f0b318598aac8496402b2004fcba3299117a870543821a3d0ca8a6434320d18770c3885de82e9b17488ba385af0 ||| (0x70001 <<< 23068) ||| (0x40100401004005 <<< 23206) ||| (0x10007d <<< 23300) ||| (0x10000e1 <<< 23558) ||| (0x9001785 <<< 34056)

private def large128 : List Nat := [44444444444444444,666666666666666666666,2222222222222,5555555555,88888888888888888888888888] ++ large127

private def sparse129 : Nat := sparse128 ||| pointBits 50 0x30d3783e397b1cba89c1fad8e26c4ab62516cccb66059beac93963d6b1b94717a38b51460888043dba1c250e0c86c1435621a8d0bf88524342499524c870643731fe18fa0c7be5faf2fc497374b96c5c8d2e3997170b8aa5c492de496ed0b7565b542d9b16cb0b6445b0c ||| (0x120100401 <<< 23537) ||| (0x4f <<< 23593)

private def large129 : List Nat := [666699,444444444444444444,22222222222222,666696,6666666666666666666666,555599,444499,555595,555559] ++ large128

private def sparse130 : Nat := sparse129 ||| pointBits 57 0xd8e56c4f2dd896ec0b66b5b342ce0d6704b257592b2c7d5529e9efb4f71a329d161e88c1445fa1d590ea8874b4390a145509ae84b24239a0ff907c083ad41d520e19068e813432b019204c87c641b31fe98584bf9a5fcc2fc917e40bd3e5b6a2db416d78b6805b0d2d7d166e8b2f659062c74162c8b11c584f ||| (0x90040100401 <<< 23027) ||| (0x3e1 <<< 23567)

private def large130 : List Nat := [555955,4444444444444444444] ++ large129

private def sparse131 : Nat := sparse130 ||| pointBits 27 0x5b3465d4b27258234c118208beddbf6edf375e1baeed8f86c4fb447d769ab5a14fab27c093df29088479ea3c7d195288d6445f217fcc83a5fd1 ||| (0x3240100401 <<< 34037) ||| (0x4f <<< 34093) ||| (0x1c100401 <<< 34547) ||| (0x100045 <<< 35933) ||| (0x2c9 <<< 36030) ||| (0xc4401 <<< 40746) ||| (0x381 <<< 45567)

private def large131 : List Nat := [555555555555,55555555555,99999999999999999999999999,555959,666969,797979,9999999999999999999999999,666966] ++ large130

private def sparse132 : Nat := sparse131 ||| pointBits 39 0x4bec25ed8f4ca70cfb83fdbcf6dd7b636eb17cd8bdcbb665bbb2ddd16ecab65555f2a7f213f889f5b4fad23d05148a88d9343499658cac6643930e29870cc35e5f932fc89771cb8f05c532e0c96f30b4425a20 ||| (0x1ade8001 <<< 24027) ||| (0x84b7 <<< 25055) ||| (0x40b <<< 40766)

private def large132 : List Nat := [555995,444994,444949,666996,797997,444944] ++ large131

private def sparse133 : Nat := sparse132 ||| pointBits 38 0x30cb38652b66bc71261312e1b36f3e317d176d2b7795b4c21d350c00851d428e1b25cd92a695234989a23cd11c620230f5987a8bab85c7c2e3c97190b8be5c5e2e19970c8b8605b4a2d8596b98b54e5a39 ||| (0x2f <<< 23074) ||| (0x4008b <<< 23502) ||| (0x148017 <<< 35035) ||| (0xc9 <<< 36060)

private def large133 : List Nat := [449444,669669,669666,444999,555556,559559,666999,559555,555999,797999] ++ large132

private def sparse134 : Nat := sparse133 ||| pointBits 17 0x1869897d9cbdb65b4d02ae4fae2485519ca86034301214c50a3e695632cb97818bbf85c94 ||| (0x5b <<< 23403) ||| (0x100400b <<< 23606) ||| (0x4411 <<< 23660)

private def large134 : List Nat := [449499,449494,669699,222222222222222,799779,449449,799777,669696] ++ large133

/-- Each endpoint records its last two terms, the first unused positive integer,
and the sets of small and large terms encountered by this point. -/
private def epoch : Nat → Replay
  | 0 => ⟨0,1,2,((1 <<< 2)-1) ||| 0,[]⟩
  | 1 => ⟨152,308,153,((1 <<< 153)-1) ||| sparse1,[]⟩
  | 2 => ⟨296,297,298,((1 <<< 298)-1) ||| sparse2,[]⟩
  | 3 => ⟨493,555,494,((1 <<< 494)-1) ||| sparse3,[]⟩
  | 4 => ⟨815,671,672,((1 <<< 672)-1) ||| sparse4,[]⟩
  | 5 => ⟨861,925,862,((1 <<< 862)-1) ||| sparse5,[]⟩
  | 6 => ⟨5555,1043,1045,((1 <<< 1045)-1) ||| sparse6,[]⟩
  | 7 => ⟨1165,1166,1167,((1 <<< 1167)-1) ||| sparse7,[]⟩
  | 8 => ⟨5585,1274,1275,((1 <<< 1275)-1) ||| sparse8,[]⟩
  | 9 => ⟨2062,1385,1386,((1 <<< 1386)-1) ||| sparse9,[]⟩
  | 10 => ⟨1494,2075,1495,((1 <<< 1495)-1) ||| sparse10,[]⟩
  | 11 => ⟨3397,1605,1606,((1 <<< 1606)-1) ||| sparse11,[]⟩
  | 12 => ⟨1716,2340,1717,((1 <<< 1717)-1) ||| sparse12,[]⟩
  | 13 => ⟨1826,3403,1827,((1 <<< 1827)-1) ||| sparse13,[]⟩
  | 14 => ⟨2550,1937,1938,((1 <<< 1938)-1) ||| sparse14,[]⟩
  | 15 => ⟨4574,2127,2128,((1 <<< 2128)-1) ||| sparse15,[]⟩
  | 16 => ⟨5757,2371,2379,((1 <<< 2379)-1) ||| sparse16,[]⟩
  | 17 => ⟨7787,2547,2548,((1 <<< 2548)-1) ||| sparse17,[]⟩
  | 18 => ⟨2682,2683,2684,((1 <<< 2684)-1) ||| sparse18,[]⟩
  | 19 => ⟨3158,2798,2799,((1 <<< 2799)-1) ||| sparse19,[]⟩
  | 20 => ⟨2906,2907,2908,((1 <<< 2908)-1) ||| sparse20,[]⟩
  | 21 => ⟨3052,4774,3062,((1 <<< 3062)-1) ||| sparse21,[]⟩
  | 22 => ⟨3276,5900,3277,((1 <<< 3277)-1) ||| sparse22,[]⟩
  | 23 => ⟨3529,6076,3531,((1 <<< 3531)-1) ||| sparse23,[]⟩
  | 24 => ⟨3721,4840,3722,((1 <<< 3722)-1) ||| sparse24,[]⟩
  | 25 => ⟨7177,3846,3847,((1 <<< 3847)-1) ||| sparse25,[]⟩
  | 26 => ⟨3955,3956,3957,((1 <<< 3957)-1) ||| sparse26,[]⟩
  | 27 => ⟨4269,5013,4273,((1 <<< 4273)-1) ||| sparse27,[]⟩
  | 28 => ⟨4383,4384,4385,((1 <<< 4385)-1) ||| sparse28,[]⟩
  | 29 => ⟨7013,4626,4627,((1 <<< 4627)-1) ||| sparse29,[]⟩
  | 30 => ⟨4791,5235,4792,((1 <<< 4792)-1) ||| sparse30,[]⟩
  | 31 => ⟨4913,6268,4914,((1 <<< 4914)-1) ||| sparse31,[]⟩
  | 32 => ⟨6308,5134,5140,((1 <<< 5140)-1) ||| sparse32,[]⟩
  | 33 => ⟨5387,6296,5388,((1 <<< 5388)-1) ||| sparse33,[]⟩
  | 34 => ⟨7201,5494,5495,((1 <<< 5495)-1) ||| sparse34,[]⟩
  | 35 => ⟨5713,5714,5715,((1 <<< 5715)-1) ||| sparse35,[]⟩
  | 36 => ⟨6317,5846,5847,((1 <<< 5847)-1) ||| sparse36,[]⟩
  | 37 => ⟨5970,6383,5971,((1 <<< 5971)-1) ||| sparse37,[]⟩
  | 38 => ⟨6359,7402,6365,((1 <<< 6365)-1) ||| sparse38,[]⟩
  | 39 => ⟨6488,6489,6490,((1 <<< 6490)-1) ||| sparse39,[]⟩
  | 40 => ⟨8202,6595,6596,((1 <<< 6596)-1) ||| sparse40,[]⟩
  | 41 => ⟨6755,8201,6756,((1 <<< 6756)-1) ||| sparse41,[]⟩
  | 42 => ⟨7770,6897,6898,((1 <<< 6898)-1) ||| sparse42,[]⟩
  | 43 => ⟨7062,11151,7063,((1 <<< 7063)-1) ||| sparse43,[]⟩
  | 44 => ⟨7463,8298,7464,((1 <<< 7464)-1) ||| sparse44,[]⟩
  | 45 => ⟨7578,9136,7579,((1 <<< 7579)-1) ||| sparse45,[]⟩
  | 46 => ⟨7684,9205,7685,((1 <<< 7685)-1) ||| sparse46,[]⟩
  | 47 => ⟨9245,7832,7833,((1 <<< 7833)-1) ||| sparse47,[]⟩
  | 48 => ⟨7939,7940,7941,((1 <<< 7941)-1) ||| sparse48,[]⟩
  | 49 => ⟨8271,9363,8272,((1 <<< 8272)-1) ||| sparse49,[]⟩
  | 50 => ⟨8531,8532,8533,((1 <<< 8533)-1) ||| sparse50,[]⟩
  | 51 => ⟨9307,8643,8644,((1 <<< 8644)-1) ||| sparse51,[]⟩
  | 52 => ⟨8752,10160,8753,((1 <<< 8753)-1) ||| sparse52,[]⟩
  | 53 => ⟨8872,9463,8873,((1 <<< 8873)-1) ||| sparse53,[]⟩
  | 54 => ⟨50005,8982,8983,((1 <<< 8983)-1) ||| sparse54,[]⟩
  | 55 => ⟨9462,10307,9464,((1 <<< 9464)-1) ||| sparse55,[]⟩
  | 56 => ⟨9596,9597,9598,((1 <<< 9598)-1) ||| sparse56,[]⟩
  | 57 => ⟨9713,22425,9714,((1 <<< 9714)-1) ||| sparse57,[]⟩
  | 58 => ⟨9823,10414,9824,((1 <<< 9824)-1) ||| sparse58,[]⟩
  | 59 => ⟨10257,9935,9936,((1 <<< 9936)-1) ||| sparse59,[]⟩
  | 60 => ⟨10258,33633,10259,((1 <<< 10259)-1) ||| sparse60,[]⟩
  | 61 => ⟨44664,10398,10399,((1 <<< 10399)-1) ||| sparse61,[]⟩
  | 62 => ⟨33449,10527,10528,((1 <<< 10528)-1) ||| sparse62,[]⟩
  | 63 => ⟨22458,10638,10639,((1 <<< 10639)-1) ||| sparse63,[]⟩
  | 64 => ⟨22623,10746,10747,((1 <<< 10747)-1) ||| sparse64,[]⟩
  | 65 => ⟨10852,33476,10853,((1 <<< 10853)-1) ||| sparse65,[]⟩
  | 66 => ⟨10961,10962,10963,((1 <<< 10963)-1) ||| sparse66,[]⟩
  | 67 => ⟨11070,11071,11072,((1 <<< 11072)-1) ||| sparse67,[]⟩
  | 68 => ⟨11304,22695,11305,((1 <<< 11305)-1) ||| sparse68,[]⟩
  | 69 => ⟨11443,50050,11449,((1 <<< 11449)-1) ||| sparse69,[]⟩
  | 70 => ⟨11568,20239,11569,((1 <<< 11569)-1) ||| sparse70,[]⟩
  | 71 => ⟨11676,20283,11677,((1 <<< 11677)-1) ||| sparse71,[]⟩
  | 72 => ⟨25255,11784,11785,((1 <<< 11785)-1) ||| sparse72,[]⟩
  | 73 => ⟨30406,11893,11894,((1 <<< 11894)-1) ||| sparse73,[]⟩
  | 74 => ⟨12002,33689,12003,((1 <<< 12003)-1) ||| sparse74,[]⟩
  | 75 => ⟨33786,12112,12113,((1 <<< 12113)-1) ||| sparse75,[]⟩
  | 76 => ⟨33856,12221,12222,((1 <<< 12222)-1) ||| sparse76,[]⟩
  | 77 => ⟨55768,12330,12331,((1 <<< 12331)-1) ||| sparse77,[]⟩
  | 78 => ⟨12440,33868,12441,((1 <<< 12441)-1) ||| sparse78,[]⟩
  | 79 => ⟨12551,33886,12552,((1 <<< 12552)-1) ||| sparse79,large79⟩
  | 80 => ⟨12659,12660,12661,((1 <<< 12661)-1) ||| sparse80,large80⟩
  | 81 => ⟨12771,12772,12773,((1 <<< 12773)-1) ||| sparse81,large81⟩
  | 82 => ⟨30644,12880,12881,((1 <<< 12881)-1) ||| sparse82,large82⟩
  | 83 => ⟨12988,12989,12990,((1 <<< 12990)-1) ||| sparse83,large83⟩
  | 84 => ⟨24247,13097,13098,((1 <<< 13098)-1) ||| sparse84,large83⟩
  | 85 => ⟨13208,67767,13209,((1 <<< 13209)-1) ||| sparse85,large83⟩
  | 86 => ⟨13317,13318,13319,((1 <<< 13319)-1) ||| sparse86,large83⟩
  | 87 => ⟨50585,13428,13429,((1 <<< 13429)-1) ||| sparse87,large83⟩
  | 88 => ⟨13539,13540,13541,((1 <<< 13541)-1) ||| sparse88,large88⟩
  | 89 => ⟨13652,40709,13653,((1 <<< 13653)-1) ||| sparse89,large89⟩
  | 90 => ⟨13762,44000,13763,((1 <<< 13763)-1) ||| sparse90,large90⟩
  | 91 => ⟨13874,20659,13875,((1 <<< 13875)-1) ||| sparse91,large91⟩
  | 92 => ⟨20744,13987,13988,((1 <<< 13988)-1) ||| sparse92,large92⟩
  | 93 => ⟨37337,14096,14097,((1 <<< 14097)-1) ||| sparse93,large92⟩
  | 94 => ⟨14206,14207,14208,((1 <<< 14208)-1) ||| sparse94,large92⟩
  | 95 => ⟨20772,14317,14318,((1 <<< 14318)-1) ||| sparse95,large95⟩
  | 96 => ⟨14426,14427,14428,((1 <<< 14428)-1) ||| sparse96,large96⟩
  | 97 => ⟨14535,14536,14537,((1 <<< 14537)-1) ||| sparse97,large96⟩
  | 98 => ⟨14643,25288,14644,((1 <<< 14644)-1) ||| sparse98,large98⟩
  | 99 => ⟨14753,29929,14754,((1 <<< 14754)-1) ||| sparse99,large99⟩
  | 100 => ⟨14863,14864,14865,((1 <<< 14865)-1) ||| sparse100,large100⟩
  | 101 => ⟨14975,20826,14976,((1 <<< 14976)-1) ||| sparse101,large101⟩
  | 102 => ⟨15086,47499,15087,((1 <<< 15087)-1) ||| sparse102,large101⟩
  | 103 => ⟨15196,15197,15198,((1 <<< 15198)-1) ||| sparse103,large103⟩
  | 104 => ⟨15306,24289,15307,((1 <<< 15307)-1) ||| sparse104,large104⟩
  | 105 => ⟨15418,15419,15420,((1 <<< 15420)-1) ||| sparse105,large105⟩
  | 106 => ⟨15527,30894,15528,((1 <<< 15528)-1) ||| sparse106,large106⟩
  | 107 => ⟨15639,88877,15640,((1 <<< 15640)-1) ||| sparse107,large107⟩
  | 108 => ⟨15750,15751,15752,((1 <<< 15752)-1) ||| sparse108,large108⟩
  | 109 => ⟨15862,30997,15863,((1 <<< 15863)-1) ||| sparse109,large109⟩
  | 110 => ⟨33064,15973,15974,((1 <<< 15974)-1) ||| sparse110,large110⟩
  | 111 => ⟨16083,16084,16085,((1 <<< 16085)-1) ||| sparse111,large111⟩
  | 112 => ⟨24428,16194,16195,((1 <<< 16195)-1) ||| sparse112,large112⟩
  | 113 => ⟨16303,16304,16305,((1 <<< 16305)-1) ||| sparse113,large113⟩
  | 114 => ⟨20975,16415,16416,((1 <<< 16416)-1) ||| sparse114,large114⟩
  | 115 => ⟨33094,16527,16528,((1 <<< 16528)-1) ||| sparse115,large115⟩
  | 116 => ⟨16638,22402,16639,((1 <<< 16639)-1) ||| sparse116,large115⟩
  | 117 => ⟨48894,16751,16752,((1 <<< 16752)-1) ||| sparse117,large117⟩
  | 118 => ⟨16861,16862,16863,((1 <<< 16863)-1) ||| sparse118,large117⟩
  | 119 => ⟨23533,16971,16972,((1 <<< 16972)-1) ||| sparse119,large117⟩
  | 120 => ⟨17083,52555,17084,((1 <<< 17084)-1) ||| sparse120,large117⟩
  | 121 => ⟨24522,17194,17195,((1 <<< 17195)-1) ||| sparse121,large117⟩
  | 122 => ⟨48948,17306,17307,((1 <<< 17307)-1) ||| sparse122,large122⟩
  | 123 => ⟨17420,35556,17421,((1 <<< 17421)-1) ||| sparse123,large123⟩
  | 124 => ⟨17532,40689,17533,((1 <<< 17533)-1) ||| sparse124,large124⟩
  | 125 => ⟨17645,23080,17646,((1 <<< 17646)-1) ||| sparse125,large125⟩
  | 126 => ⟨17756,49484,17757,((1 <<< 17757)-1) ||| sparse126,large126⟩
  | 127 => ⟨17866,17867,17868,((1 <<< 17868)-1) ||| sparse127,large127⟩
  | 128 => ⟨23320,17979,17980,((1 <<< 17980)-1) ||| sparse128,large128⟩
  | 129 => ⟨23557,18090,18091,((1 <<< 18091)-1) ||| sparse129,large129⟩
  | 130 => ⟨23402,18199,18200,((1 <<< 18200)-1) ||| sparse130,large130⟩
  | 131 => ⟨24529,18308,18309,((1 <<< 18309)-1) ||| sparse131,large131⟩
  | 132 => ⟨23073,18420,18421,((1 <<< 18421)-1) ||| sparse132,large132⟩
  | 133 => ⟨46744,18531,18532,((1 <<< 18532)-1) ||| sparse133,large133⟩
  | 134 => ⟨23674,18592,18593,((1 <<< 18593)-1) ||| sparse134,large134⟩
  | _ => ⟨0,1,2,3,[]⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block0 : PLift (run 180 (epoch 0) = some (epoch 1)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block1 : PLift (run 180 (epoch 1) = some (epoch 2)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block2 : PLift (run 180 (epoch 2) = some (epoch 3)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block3 : PLift (run 180 (epoch 3) = some (epoch 4)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block4 : PLift (run 180 (epoch 4) = some (epoch 5)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block5 : PLift (run 180 (epoch 5) = some (epoch 6)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block6 : PLift (run 180 (epoch 6) = some (epoch 7)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block7 : PLift (run 180 (epoch 7) = some (epoch 8)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block8 : PLift (run 180 (epoch 8) = some (epoch 9)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block9 : PLift (run 180 (epoch 9) = some (epoch 10)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block10 : PLift (run 180 (epoch 10) = some (epoch 11)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block11 : PLift (run 180 (epoch 11) = some (epoch 12)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block12 : PLift (run 180 (epoch 12) = some (epoch 13)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block13 : PLift (run 180 (epoch 13) = some (epoch 14)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block14 : PLift (run 180 (epoch 14) = some (epoch 15)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block15 : PLift (run 180 (epoch 15) = some (epoch 16)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block16 : PLift (run 180 (epoch 16) = some (epoch 17)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block17 : PLift (run 180 (epoch 17) = some (epoch 18)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block18 : PLift (run 180 (epoch 18) = some (epoch 19)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block19 : PLift (run 180 (epoch 19) = some (epoch 20)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block20 : PLift (run 180 (epoch 20) = some (epoch 21)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block21 : PLift (run 180 (epoch 21) = some (epoch 22)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block22 : PLift (run 180 (epoch 22) = some (epoch 23)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block23 : PLift (run 180 (epoch 23) = some (epoch 24)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block24 : PLift (run 180 (epoch 24) = some (epoch 25)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block25 : PLift (run 180 (epoch 25) = some (epoch 26)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block26 : PLift (run 180 (epoch 26) = some (epoch 27)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block27 : PLift (run 180 (epoch 27) = some (epoch 28)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block28 : PLift (run 180 (epoch 28) = some (epoch 29)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block29 : PLift (run 180 (epoch 29) = some (epoch 30)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block30 : PLift (run 180 (epoch 30) = some (epoch 31)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block31 : PLift (run 180 (epoch 31) = some (epoch 32)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block32 : PLift (run 180 (epoch 32) = some (epoch 33)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block33 : PLift (run 180 (epoch 33) = some (epoch 34)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block34 : PLift (run 180 (epoch 34) = some (epoch 35)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block35 : PLift (run 180 (epoch 35) = some (epoch 36)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block36 : PLift (run 180 (epoch 36) = some (epoch 37)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block37 : PLift (run 180 (epoch 37) = some (epoch 38)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block38 : PLift (run 180 (epoch 38) = some (epoch 39)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block39 : PLift (run 180 (epoch 39) = some (epoch 40)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block40 : PLift (run 180 (epoch 40) = some (epoch 41)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block41 : PLift (run 180 (epoch 41) = some (epoch 42)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block42 : PLift (run 180 (epoch 42) = some (epoch 43)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block43 : PLift (run 180 (epoch 43) = some (epoch 44)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block44 : PLift (run 180 (epoch 44) = some (epoch 45)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block45 : PLift (run 180 (epoch 45) = some (epoch 46)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block46 : PLift (run 180 (epoch 46) = some (epoch 47)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block47 : PLift (run 180 (epoch 47) = some (epoch 48)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block48 : PLift (run 180 (epoch 48) = some (epoch 49)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block49 : PLift (run 180 (epoch 49) = some (epoch 50)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block50 : PLift (run 180 (epoch 50) = some (epoch 51)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block51 : PLift (run 180 (epoch 51) = some (epoch 52)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block52 : PLift (run 180 (epoch 52) = some (epoch 53)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block53 : PLift (run 180 (epoch 53) = some (epoch 54)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block54 : PLift (run 180 (epoch 54) = some (epoch 55)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block55 : PLift (run 180 (epoch 55) = some (epoch 56)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block56 : PLift (run 180 (epoch 56) = some (epoch 57)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block57 : PLift (run 180 (epoch 57) = some (epoch 58)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block58 : PLift (run 180 (epoch 58) = some (epoch 59)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block59 : PLift (run 180 (epoch 59) = some (epoch 60)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block60 : PLift (run 180 (epoch 60) = some (epoch 61)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block61 : PLift (run 180 (epoch 61) = some (epoch 62)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block62 : PLift (run 180 (epoch 62) = some (epoch 63)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block63 : PLift (run 180 (epoch 63) = some (epoch 64)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block64 : PLift (run 180 (epoch 64) = some (epoch 65)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block65 : PLift (run 180 (epoch 65) = some (epoch 66)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block66 : PLift (run 180 (epoch 66) = some (epoch 67)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block67 : PLift (run 180 (epoch 67) = some (epoch 68)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block68 : PLift (run 180 (epoch 68) = some (epoch 69)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block69 : PLift (run 180 (epoch 69) = some (epoch 70)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block70 : PLift (run 180 (epoch 70) = some (epoch 71)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block71 : PLift (run 180 (epoch 71) = some (epoch 72)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block72 : PLift (run 180 (epoch 72) = some (epoch 73)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block73 : PLift (run 180 (epoch 73) = some (epoch 74)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block74 : PLift (run 180 (epoch 74) = some (epoch 75)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block75 : PLift (run 180 (epoch 75) = some (epoch 76)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block76 : PLift (run 180 (epoch 76) = some (epoch 77)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block77 : PLift (run 180 (epoch 77) = some (epoch 78)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block78 : PLift (run 180 (epoch 78) = some (epoch 79)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block79 : PLift (run 180 (epoch 79) = some (epoch 80)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block80 : PLift (run 180 (epoch 80) = some (epoch 81)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block81 : PLift (run 180 (epoch 81) = some (epoch 82)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block82 : PLift (run 180 (epoch 82) = some (epoch 83)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block83 : PLift (run 180 (epoch 83) = some (epoch 84)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block84 : PLift (run 180 (epoch 84) = some (epoch 85)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block85 : PLift (run 180 (epoch 85) = some (epoch 86)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block86 : PLift (run 180 (epoch 86) = some (epoch 87)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block87 : PLift (run 180 (epoch 87) = some (epoch 88)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block88 : PLift (run 180 (epoch 88) = some (epoch 89)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block89 : PLift (run 180 (epoch 89) = some (epoch 90)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block90 : PLift (run 180 (epoch 90) = some (epoch 91)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block91 : PLift (run 180 (epoch 91) = some (epoch 92)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block92 : PLift (run 180 (epoch 92) = some (epoch 93)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block93 : PLift (run 180 (epoch 93) = some (epoch 94)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block94 : PLift (run 180 (epoch 94) = some (epoch 95)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block95 : PLift (run 180 (epoch 95) = some (epoch 96)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block96 : PLift (run 180 (epoch 96) = some (epoch 97)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block97 : PLift (run 180 (epoch 97) = some (epoch 98)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block98 : PLift (run 180 (epoch 98) = some (epoch 99)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block99 : PLift (run 180 (epoch 99) = some (epoch 100)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block100 : PLift (run 180 (epoch 100) = some (epoch 101)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block101 : PLift (run 180 (epoch 101) = some (epoch 102)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block102 : PLift (run 180 (epoch 102) = some (epoch 103)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block103 : PLift (run 180 (epoch 103) = some (epoch 104)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block104 : PLift (run 180 (epoch 104) = some (epoch 105)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block105 : PLift (run 180 (epoch 105) = some (epoch 106)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block106 : PLift (run 180 (epoch 106) = some (epoch 107)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block107 : PLift (run 180 (epoch 107) = some (epoch 108)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block108 : PLift (run 180 (epoch 108) = some (epoch 109)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block109 : PLift (run 180 (epoch 109) = some (epoch 110)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block110 : PLift (run 180 (epoch 110) = some (epoch 111)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block111 : PLift (run 180 (epoch 111) = some (epoch 112)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block112 : PLift (run 180 (epoch 112) = some (epoch 113)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block113 : PLift (run 180 (epoch 113) = some (epoch 114)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block114 : PLift (run 180 (epoch 114) = some (epoch 115)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block115 : PLift (run 180 (epoch 115) = some (epoch 116)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block116 : PLift (run 180 (epoch 116) = some (epoch 117)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block117 : PLift (run 180 (epoch 117) = some (epoch 118)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block118 : PLift (run 180 (epoch 118) = some (epoch 119)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block119 : PLift (run 180 (epoch 119) = some (epoch 120)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block120 : PLift (run 180 (epoch 120) = some (epoch 121)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block121 : PLift (run 180 (epoch 121) = some (epoch 122)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block122 : PLift (run 180 (epoch 122) = some (epoch 123)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block123 : PLift (run 180 (epoch 123) = some (epoch 124)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block124 : PLift (run 180 (epoch 124) = some (epoch 125)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block125 : PLift (run 180 (epoch 125) = some (epoch 126)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block126 : PLift (run 180 (epoch 126) = some (epoch 127)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block127 : PLift (run 180 (epoch 127) = some (epoch 128)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block128 : PLift (run 180 (epoch 128) = some (epoch 129)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block129 : PLift (run 180 (epoch 129) = some (epoch 130)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block130 : PLift (run 180 (epoch 130) = some (epoch 131)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block131 : PLift (run 180 (epoch 131) = some (epoch 132)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block132 : PLift (run 180 (epoch 132) = some (epoch 133)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block133 : PLift (run 100 (epoch 133) = some (epoch 134)) := ⟨by decide +kernel⟩



private def records (i : Nat) : Nat → Prop
  | 0 => True
  | n+1 => run (min 180 (24040-i*180)) (epoch i) = some (epoch (i+1)) ∧ records (i+1) n

private theorem progress {n i K} (beg : SoundAt K (epoch i)) (ok : records i n) : ∃ k, SoundAt k (epoch (i+n)) := by
  induction n generalizing i K with
  | zero => exact ⟨K, by simpa using beg⟩
  | succ n ih =>
    obtain ⟨nextStep, rest⟩ := ok
    obtain ⟨k, hk⟩ := ih (run_sound beg nextStep) rest
    exact ⟨k, by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hk⟩

set_option maxRecDepth 20000 in
private theorem allBlocks : records 0 134 :=
  ⟨block0.down, block1.down, block2.down, block3.down, block4.down, block5.down, block6.down, block7.down, block8.down, block9.down, block10.down, block11.down, block12.down, block13.down, block14.down, block15.down, block16.down, block17.down, block18.down, block19.down, block20.down, block21.down, block22.down, block23.down, block24.down, block25.down, block26.down, block27.down, block28.down, block29.down, block30.down, block31.down, block32.down, block33.down, block34.down, block35.down, block36.down, block37.down, block38.down, block39.down, block40.down, block41.down, block42.down, block43.down, block44.down, block45.down, block46.down, block47.down, block48.down, block49.down, block50.down, block51.down, block52.down, block53.down, block54.down, block55.down, block56.down, block57.down, block58.down, block59.down, block60.down, block61.down, block62.down, block63.down, block64.down, block65.down, block66.down, block67.down, block68.down, block69.down, block70.down, block71.down, block72.down, block73.down, block74.down, block75.down, block76.down, block77.down, block78.down, block79.down, block80.down, block81.down, block82.down, block83.down, block84.down, block85.down, block86.down, block87.down, block88.down, block89.down, block90.down, block91.down, block92.down, block93.down, block94.down, block95.down, block96.down, block97.down, block98.down, block99.down, block100.down, block101.down, block102.down, block103.down, block104.down, block105.down, block106.down, block107.down, block108.down, block109.down, block110.down, block111.down, block112.down, block113.down, block114.down, block115.down, block116.down, block117.down, block118.down, block119.down, block120.down, block121.down, block122.down, block123.down, block124.down, block125.down, block126.down, block127.down, block128.down, block129.down, block130.down, block131.down, block132.down, block133.down, trivial⟩

theorem result : ∃ n : Nat, {k : Nat | OMA.S_oeis_a365625.Adm (OMA.S_oeis_a365625.terms n) k} = ∅ := by
  obtain ⟨k, hk⟩ := progress (i:=0) (n:=134) (K:=0) initial_sound allBlocks
  exact ⟨k, terminal_of_sound hk rfl rfl⟩


end DigitReplay

theorem OMA.solution : type_of% @OMA.S_oeis_a365625.main := DigitReplay.result

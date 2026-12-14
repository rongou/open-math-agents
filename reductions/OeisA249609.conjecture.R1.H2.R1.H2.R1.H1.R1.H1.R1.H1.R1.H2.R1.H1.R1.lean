import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Column 21 supplies witnesses for 14 of the 189 lifts modulo 198450.
The long-division and xor-fold certificates follow PR 138631 and use
the periodic-column lemma from PR 5614.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

/-- Fold the halves with xor until only one byte remains. -/
private def foldParity : ℕ → ℕ → ℕ
  | 0, v => (Nat.digits 2 v).count 1 % 2
  | j+1, v =>
    let w := 8 * 2^j
    foldParity j ((v >>> w) ^^^ (v &&& ((1 <<< w)-1)))

private theorem foldParity_eq (j v : ℕ) :
    foldParity j v = (Nat.digits 2 v).count 1 % 2 := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    change foldParity j ((v >>> (8 * 2^j)) ^^^ (v &&& ((1 <<< (8 * 2^j))-1))) = _
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, ih, xor_weight]
    have h := count_ones_append (v / 2^(8*2^j)) (8*2^j) (v % 2^(8*2^j))
      (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def appendDigit (w t : ℕ) (s : Bool × ℕ) (v : ℕ) : ℕ :=
  (((v <<< w) + (if s.1 then (1 <<< w) - 1 else 0)) <<< t) + s.2

private def divisionStep (w t d : ℕ) (s : Bool × ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let stem : ℕ := (((1 : ℕ) <<< w) - 1) <<< t
  let scale := state.1 + (if s.1 then 1 else 0)
  let small := scale * (stem % d) + (state.1 <<< t) + s.2
  (small % d, state.2 ^^^ (scale * (stem / d) + small / d))

/-- Factor out the repeated bit block before dividing. Its quotient and
remainder only depend on the width and the divisor. -/
private theorem divisionStep_eq (w t d : ℕ) (hd : 0 < d) (s : Bool × ℕ)
    (state : ℕ × ℕ) :
    divisionStep w t d s state =
      let v := appendDigit w t s state.1
      (v % d, state.2 ^^^ (v / d)) := by
  obtain ⟨b, c⟩ := s
  let stem : ℕ := (((1 : ℕ) <<< w) - 1) <<< t
  let scale := state.1 + (if b then 1 else 0)
  let small := scale * (stem % d) + (state.1 <<< t) + c
  have hjoin : appendDigit w t (b, c) state.1 = scale * stem + (state.1 <<< t) + c := by
    simp only [appendDigit, stem, scale, Nat.shiftLeft_eq, Nat.one_mul]
    have hs := Nat.sub_add_cancel (Nat.one_le_two_pow (n := w))
    conv_lhs => rw [show state.1 * 2^w = state.1 * ((2^w - 1) + 1) by rw [hs]]
    cases b <;> simp <;> ring
  have he : appendDigit w t (b, c) state.1 = small + (scale * (stem / d)) * d := by
    rw [hjoin]
    dsimp only [small]
    calc
      _ = scale * (stem % d + d * (stem / d)) + (state.1 <<< t) + c := by
        rw [Nat.mod_add_div]
      _ = _ := by ring
  change (small % d, state.2 ^^^ (scale * (stem / d) + small / d)) = _
  dsimp only
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
    Nat.add_comm (small / d)]

/-- Concatenating a digit adds the quotient parity from dividing that digit with
the incoming remainder. Accumulating the quotient blocks by xor makes the
final parity certificate use only one digit's width. -/
private theorem divisionFold (w t d : ℕ) (hd : 0 < d) (ds : List (Bool × ℕ))
    (hc : ∀ s ∈ ds, s.2 < 2^t) :
    let word := ds.foldr (appendDigit w t) 0
    let state := ds.foldr (divisionStep w t d) (0, 0)
    state.1 = word % d ∧
      (Nat.digits 2 state.2).count 1 % 2 = (Nat.digits 2 (word / d)).count 1 % 2 := by
  induction ds with
  | nil => simp [Nat.digits]
  | cons s ds ih =>
    obtain ⟨b, c⟩ := s
    have hsmall := hc (b, c) (by simp)
    have ⟨hrem, hpar⟩ := ih (fun s hs => hc s (List.mem_cons_of_mem _ hs))
    let word := ds.foldr (appendDigit w t) 0
    let state := ds.foldr (divisionStep w t d) (0, 0)
    change state.1 = word % d at hrem
    change (Nat.digits 2 state.2).count 1 % 2 = (Nat.digits 2 (word / d)).count 1 % 2 at hpar
    let fill : ℕ := if b then 2^w - 1 else 0
    let suffix := fill * 2^t + c
    have hf : fill < 2^w := by
      cases b
      · exact Nat.two_pow_pos w
      · exact Nat.sub_lt (Nat.two_pow_pos w) (by decide)
    have hsuffix : suffix < 2^(w+t) := by
      rw [pow_add]
      have hm := Nat.mul_le_mul_right (2^t) (Nat.succ_le_of_lt hf)
      rw [Nat.succ_mul] at hm
      dsimp only [suffix]
      omega
    have hjoin (v : ℕ) : appendDigit w t (b,c) v = v * 2^(w+t) + suffix := by
      simp only [appendDigit, Nat.shiftLeft_eq, Nat.one_mul, pow_add, fill, suffix,
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    let part := word % d * 2^(w+t) + suffix
    have hword : word * 2^(w+t) + suffix = part + (word/d * 2^(w+t))*d := by
      dsimp only [part]
      calc
        word * 2^(w+t) + suffix = (word%d+d*(word/d))*2^(w+t)+suffix := by
          rw [Nat.mod_add_div]
        _ = _ := by ring
    have hpart : part / d < 2^(w+t) := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have hm := Nat.mul_le_mul_right (2^(w+t)) (Nat.succ_le_of_lt (Nat.mod_lt word hd))
      rw [Nat.succ_mul, Nat.mul_comm d] at hm
      dsimp only [part]
      omega
    change (divisionStep w t d (b,c) state).1 = appendDigit w t (b,c) word % d ∧
      (Nat.digits 2 (divisionStep w t d (b,c) state).2).count 1 % 2 =
        (Nat.digits 2 (appendDigit w t (b,c) word / d)).count 1 % 2
    rw [divisionStep_eq w t d hd]
    change appendDigit w t (b,c) state.1 % d = appendDigit w t (b,c) word % d ∧
      (Nat.digits 2 (state.2 ^^^ (appendDigit w t (b,c) state.1 / d))).count 1 % 2 =
        (Nat.digits 2 (appendDigit w t (b,c) word / d)).count 1 % 2
    rw [hjoin word, hjoin state.1, hrem]
    change part % d = (word * 2^(w+t) + suffix) % d ∧
      (Nat.digits 2 (state.2 ^^^ (part / d))).count 1 % 2 =
        (Nat.digits 2 ((word * 2^(w+t) + suffix) / d)).count 1 % 2
    rw [hword, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, xor_weight]
    rw [Nat.add_comm (part / d), count_ones_append _ _ _ hpart]
    exact ⟨rfl, by omega⟩

private theorem divideCertificate {w t d k : ℕ} {ds : List (Bool × ℕ)}
    (hd : 0 < d) (hc : ∀ s ∈ ds, s.2 < 2^t)
    (hw : ds.foldr (fun s n => (n * 2^w + (if s.1 then 2^w-1 else 0))*2^t+s.2) 0 =
      (2^(w+t)).descFactorial k)
    (h : (Nat.digits 2 (ds.foldr (divisionStep w t d) (0, 0)).2).count 1 % 2 = 0) :
    (Nat.digits 2 ((2^(w+t)).descFactorial k / d)).count 1 % 2 = 0 := by
  have hp := (divisionFold w t d hd ds hc).2
  unfold appendDigit at hp
  simp only [Nat.shiftLeft_eq, Nat.one_mul, hw] at hp
  exact hp.symm.trans h

private theorem certifyColumn {q k t d z l m : ℕ} {ds : List (Bool × ℕ)} {rs : List ℕ}
    (ht : t ≤ 209) (hd : 0 < d) (hm : 2^l%d=1%d) (hc : ∀ s ∈ ds, s.2 < 2^t)
    (hw : ∀ w : ℕ, ds.foldr (fun s n => (n * 2^w + (if s.1 then 2^w-1 else 0))*2^t+s.2) 0 =
      (2^(w+t)).descFactorial k)
    (hf : k.factorial = d * 2^z) (hperiod : l+l = 3240*m) (hpos : 0 < m) (hr : q%m ∈ rs)
    (hpar : ∀ r ∈ rs,
      (Nat.digits 2 (ds.foldr (divisionStep (3240*r+209-t) t d) (0, 0)).2).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2^(3240*q+209)).choose k) = true := by
  apply (periodic_column (ds := ds) (by omega) hd hm hc hw hf).2
  rw [show (3240*q+209-t)%(l+l) = 3240*(q%m)+209-t by
    have hlt := Nat.mod_lt q hpos
    have hdecomp := Nat.mod_add_div q m
    have he : (3240*q+209-t) = (3240*(q%m)+209-t) + (l+l)*(q/m) := by
      rw [hperiod, mul_assoc]
      omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]]
  exact divideCertificate hd hc (hw _) (hpar _ hr)

private def digits21 : List (Bool × ℕ) :=
  [(false, 0), (false, 2432902008176640000),
   (true, 9693796036947951616), (false, 13803759753640703999),
   (true, 5575812828558562816), (false, 8037811822645051775),
   (true, 14846764555761944416), (false, 1206647803780373359),
   (true, 18135410430548160976), (false, 63030812099294895),
   (true, 18436601773844040166), (false, 1307535010540394),
   (true, 18446608488526652086), (false, 11310276995380),
   (true, 18446743317598367116), (false, 40171771629),
   (true, 18446744072037270796), (false, 53327945),
   (true, 18446744073708294766), (false, 20614),
   (true, 18446744073709551406), (false, 0)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 18446744073709551616) :
    digits21.foldr (fun s n => (n*x + (if s.1 then x-1 else 0))*B + s.2) 0 =
      (x*B).descFactorial 21 := by
  let low (n c : ℕ) := (n*x+0)*B+c
  let high (n c : ℕ) := (n*x+(x-1))*B+c
  calc
    _ = low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low
      (high (low (high (low 0 0) 18446744073709551406) 20614) 18446744073708294766) 53327945)
      18446744072037270796) 40171771629) 18446743317598367116) 11310276995380)
      18446608488526652086) 1307535010540394) 18436601773844040166) 63030812099294895)
      18135410430548160976) 1206647803780373359) 14846764555761944416) 8037811822645051775)
      5575812828558562816) 13803759753640703999) 9693796036947951616) 2432902008176640000) 0 := rfl
    _ = _ := by
      dsimp only [low, high]
      rw [hB]
      apply Int.ofNat_inj.mp
      norm_num [Nat.descFactorial]
      simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      ring

-- This Boolean checker is evaluated only on explicit, bounded lists of residues.
private def checkResidues (t d : ℕ) (digits : List (Bool × ℕ)) (rs : List ℕ) : Bool :=
  rs.all fun r =>
    foldParity ((3240*r+209).log2 - 2)
       (digits.foldr (divisionStep (3240*r+209-t) t d) (0, 0)).2 == 0

private theorem checkResidues_sound {t d : ℕ} {digits : List (Bool × ℕ)} {rs : List ℕ}
    (h : checkResidues t d digits rs = true) (r : ℕ) (hr : r ∈ rs) :
    (Nat.digits 2 (digits.foldr (divisionStep (3240*r+209-t) t d) (0, 0)).2).count 1 % 2 = 0 := by
  have hf := List.all_eq_true.mp h r hr
  exact (foldParity_eq _ _).symm.trans (beq_iff_eq.mp hf)

private def covered : List ℕ :=
  [1493, 1703, 3285, 11783, 12735, 12833, 19425, 20139, 20393, 20603,
   20715, 21233, 22283, 29843]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem covered_checked : checkResidues 64 194896477400625 digits21 covered = true := by
  decide +kernel

private theorem period_from_shift (l d : ℕ) (h : ((1 : ℕ) <<< l) % d = 1 % d) :
    2^l % d = 1 % d := by
  simpa only [Nat.shiftLeft_eq, Nat.one_mul] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem period21 : 2^321489000 % 194896477400625 = 1 % 194896477400625 :=
  period_from_shift 321489000 194896477400625 (by decide +kernel)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem hit21 (q : ℕ) (hr : q % 198450 ∈ covered) :
    OeisA249609.isEvil ((2^(3240*q+209)).choose 21) = true := by
  refine certifyColumn (t := 64) (d := 194896477400625) (l := 321489000) (z := 18)
    (ds := digits21) (by decide) (by decide) period21 (by decide) ?_ (by decide)
    (by decide) (by decide) hr (@checkResidues_sound 64 194896477400625 digits21 covered covered_checked)
  intro w
  rw [pow_add]
  exact falling21 (2^w) (2^64) (by positivity) (by decide)

private def baseResidues : List ℕ :=
  [525, 1239, 1493, 1703, 1815, 2333, 3075, 3285, 3383]

private def remaining1 : List ℕ :=
  [525, 1239, 1815, 2333, 3075, 3383, 9975, 10689, 10943, 11153,
   11265, 12525, 21975, 22185, 28875, 29589, 30053, 30165, 30683, 31425,
   31635, 31733, 38325, 39039, 39293, 39503, 39615, 40133, 40875, 41085,
   41183, 47775, 48489, 48743, 48953, 49065, 49583, 50325, 50535, 50633,
   57225, 57939, 58193, 58403, 58515, 59033, 59775, 59985, 60083, 66675,
   67389, 67643, 67853, 67965, 68483, 69225, 69435, 69533]

private def remaining2 : List ℕ :=
  [76125, 76839, 77093, 77303, 77415, 77933, 78675, 78885, 78983, 85575,
   86289, 86543, 86753, 86865, 87383, 88125, 88335, 88433, 95025, 95739,
   95993, 96203, 96315, 96833, 97575, 97785, 97883, 104475, 105189, 105443,
   105653, 105765, 106283, 107025, 107235, 107333, 113925, 114639, 114893, 115103,
   115215, 115733, 116475, 116685, 116783, 123375, 124089, 124343, 124553, 124665,
   125183, 125925, 126135, 126233, 132825, 133539, 133793, 134003]

private def remaining3 : List ℕ :=
  [134115, 134633, 135375, 135585, 135683, 142275, 142989, 143243, 143453, 143565,
   144083, 144825, 145035, 145133, 151725, 152439, 152693, 152903, 153015, 153533,
   154275, 154485, 154583, 161175, 161889, 162143, 162353, 162465, 162983, 163725,
   163935, 164033, 170625, 171339, 171593, 171803, 171915, 172433, 173175, 173385,
   173483, 180075, 180789, 181043, 181253, 181365, 181883, 182625, 182835, 182933,
   189525, 190239, 190493, 190703, 190815, 191333, 192075, 192285, 192383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift_coverage (q : ℕ) (hq : q % 9450 ∈ baseResidues) :
    q % 198450 ∈ covered ∨ q % 198450 ∈ remaining1 ∨
      q % 198450 ∈ remaining2 ∨ q % 198450 ∈ remaining3 := by
  have finite : ∀ i : Fin 21, ∀ s ∈ baseResidues,
      s + 9450*i.val ∈ covered ∨ s + 9450*i.val ∈ remaining1 ∨
        s + 9450*i.val ∈ remaining2 ∨ s + 9450*i.val ∈ remaining3 := by decide +kernel
  have h := finite ⟨(q/9450)%21, Nat.mod_lt _ (by decide)⟩ (q%9450) hq
  dsimp only at h
  rwa [show q%9450 + 9450*((q/9450)%21) = q%198450 by omega] at h

def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ remaining1 →
    ∃ k ∈ List.range' 1 (2^(3240*q+209)),
      OeisA249609.isEvil ((2^(3240*q+209)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ remaining2 →
    ∃ k ∈ List.range' 1 (2^(3240*q+209)),
      OeisA249609.isEvil ((2^(3240*q+209)).choose k) = true

def H3 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ remaining3 →
    ∃ k ∈ List.range' 1 (2^(3240*q+209)),
      OeisA249609.isEvil ((2^(3240*q+209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 q hq
  change q % 9450 ∈ baseResidues at hq
  rcases lift_coverage q hq with h | h | h | h
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 3240*q+209 by omega)
    exact witness _ 21 (by decide) (by omega) (hit21 q h)
  · exact h1 q h
  · exact h2 q h
  · exact h3 q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

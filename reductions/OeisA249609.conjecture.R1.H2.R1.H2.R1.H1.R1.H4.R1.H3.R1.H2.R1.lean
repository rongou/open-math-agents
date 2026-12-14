import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Tactic

/-! Column 20 covers three of the five lifts of 1460 modulo 1890.
The periodicity theorem is PanPapag's (PR 5614). The binary parity fold
follows the parent reduction. The expansion of the twentieth falling
factorial is from the sibling reduction ending H2.R1.H3.R1. -/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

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

/-- Folding two halves by XOR preserves the parity of the binary digit sum. -/
private theorem parity_fold (j n : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let width := 8 * 2^j
                    let high := v >>> width
                    f (high ^^^ (v - (high <<< width))))) j n = (Nat.digits 2 n).count 1 % 2 := by
  let parity := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let width := 8 * 2^j
                    let high := v >>> width
                    f (high ^^^ (v - (high <<< width))))
  change parity j n = _
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    let w := 8*2^j
    have splitLow : n - ((n >>> w) <<< w) = n % 2^w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have h := Nat.mod_add_div n (2^w)
      omega
    change parity j ((n >>> w) ^^^ (n - ((n >>> w) <<< w))) = _
    rw [splitLow, Nat.shiftRight_eq_div_pow, ih, xor_weight]
    have h := count_ones_append (n/2^w) w (n%2^w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem column20 (q : ℕ) (hq : q % 9450 ∈ ([3350, 5240, 9020] : List ℕ)) :
    OeisA249609.isEvil ((2^(3240*q+2801)).choose 20) = true := by
  let ds : List (Bool × ℕ) := [(false, 0), (true, 1031276404198014976), (false, 431565146817638399), (true, 484311774265693696), (false, 610116075740491775), (true, 781536717261618976), (false, 161429736530118959), (true, 1100660601244334256), (false, 12953636989943895), (true, 1150417645851379426), (false, 381922055502194), (true, 1152875223959095066), (false, 4465226757380), (true, 1152921162354335076), (false, 20692933629), (true, 1152921503632905076), (false, 34916945), (true, 1152921504605926426), (false, 16814), (true, 1152921504606846786), (false, 0)]
  have falling (x B : ℕ) (hx : 0 < x) (hB : B = 1152921504606846976) :
      ds.foldr
        (fun s v => (v * x + (if s.1 then x-1 else 0)) * B + s.2) 0 =
        (x * B).descFactorial 20 := by
    let low (v c : ℕ) := (v * x + 0) * B + c
    let high (v c : ℕ) := (v * x + (x-1)) * B + c
    calc
      _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1152921504606846786) 16814) 1152921504605926426) 34916945) 1152921503632905076) 20692933629) 1152921162354335076) 4465226757380) 1152875223959095066) 381922055502194) 1150417645851379426) 12953636989943895) 1100660601244334256) 161429736530118959) 781536717261618976) 610116075740491775) 484311774265693696) 431565146817638399) 1031276404198014976) 0) := rfl
      _ = _ := by
        dsimp only [low, high]
        rw [hB]
        apply Int.ofNat_inj.mp
        norm_num [Nat.descFactorial]
        simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
        ring
  let word (w : ℕ) := ds.foldr
    (fun s v => (((v <<< w) + (if s.1 then (1 <<< w)-1 else 0)) <<< 60) + s.2) 0
  have assemble (w : ℕ) : word w = (2^(w+60)).descFactorial 20 := by
    rw [pow_add]
    simpa only [word, Nat.shiftLeft_eq, Nat.one_mul] using
      falling (2^w) (2^60) (Nat.two_pow_pos _) rfl
  have order : (2:ℕ)^15309000 % 9280784638125 = 1 % 9280784638125 := by
    rw [← Nat.one_shiftLeft]
    decide +kernel
  apply (periodic_column (a := 3240*q+2801) (k := 20) (t := 60) (l := 15309000) (d := 9280784638125)
    (z := 18) (ds := ds) (by omega) (by decide) order
    (by dsimp only [ds]; decide) (fun w => by
      rw [pow_add 2 w 60]
      exact falling (2^w) (2^60) (Nat.two_pow_pos _) rfl) (by decide)).2
  have check : (Nat.digits 2 (word (3240*(q%9450)+2801-60) / 9280784638125)).count 1 % 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h
    · rw [h, ← parity_fold 25]
      dsimp only [word, ds]
      decide +kernel
    · rw [h, ← parity_fold 26]
      dsimp only [word, ds]
      decide +kernel
    · rw [h, ← parity_fold 27]
      dsimp only [word, ds]
      decide +kernel
  rw [assemble] at check
  rwa [show 3240*(q%9450)+2801-60+60 = (3240*q+2801-60)%(15309000+15309000)+60 by omega] at check


/-- The lift q = 1460 modulo 9450. -/
def H1 : Prop :=
  ∀ q : ℕ, q % 9450 = 1460 →
    ∃ k ∈ List.range' 1 (2^(3240*q+2801)),
      OeisA249609.isEvil ((2^(3240*q+2801)).choose k) = true


/-- The lift q = 7130 modulo 9450. -/
def H2 : Prop :=
  ∀ q : ℕ, q % 9450 = 7130 →
    ∃ k ∈ List.range' 1 (2^(3240*q+2801)),
      OeisA249609.isEvil ((2^(3240*q+2801)).choose k) = true


theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have cases : q % 9450 = 1460 ∨ q % 9450 = 3350 ∨ q % 9450 = 5240 ∨
      q % 9450 = 7130 ∨ q % 9450 = 9020 := by omega
  have witness (hc : q % 9450 ∈ ([3350, 5240, 9020] : List ℕ)) :
      ∃ k ∈ List.range' 1 (2^(3240*q+2801)),
        OeisA249609.isEvil ((2^(3240*q+2801)).choose k) = true := by
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 3240*q+2801 by omega)
    exact ⟨20, List.mem_range'_1.mpr ⟨by decide, by omega⟩, column20 q hc⟩
  rcases cases with h | h | h | h | h
  · exact h1 q h
  · exact witness (by simp [h])
  · exact witness (by simp [h])
  · exact h2 q h
  · exact witness (by simp [h])

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

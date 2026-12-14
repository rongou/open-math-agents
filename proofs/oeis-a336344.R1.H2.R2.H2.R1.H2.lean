import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1
import Mathlib

/-! Continued-fraction witnesses for the forty residue classes modulo 2048. -/

-- Credit: @josephabickel for the continued-fraction certificate method in the parent reduction.

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

private def fraction : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | q :: qs => (q * (fraction qs).1 + (fraction qs).2, (fraction qs).1)

private def admissible : List ℕ → Prop
  | [] => False
  | [q] => 2 ≤ q
  | q :: r :: qs => 0 < q ∧ admissible (r :: qs)

private lemma certificate (qs : List ℕ) (hq : admissible qs) :
    0 < (fraction qs).2 ∧ (fraction qs).2 < (fraction qs).1 ∧
    Nat.gcd (fraction qs).1 (fraction qs).2 = 1 ∧
    cfLen (fraction qs).1 (fraction qs).2 = qs.length := by
  induction qs with
  | nil => exact False.elim hq
  | cons q qs ih =>
    cases qs with
    | nil => simpa [fraction] using terminal q hq
    | cons r rest => exact prepend q hq.1 (ih hq.2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family10 (t : ℕ) :
    1 ≤ (1024 * t + 2045) ∧ (1024 * t + 2045) ≤ (2048 * t + 4106) ∧ Nat.gcd (2048 * t + 4106) (1024 * t + 2045) = 1 ∧
    cfLen ((2048 * t + 4106) ^ 2) ((1024 * t + 2045) ^ 2) = 2 * cfLen (2048 * t + 4106) (1024 * t + 2045) := by
  have small := certificate [2, 64 * t + 127, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 31, 1, 8, 6, 1, 1 * t + 1, 7, 16, 9] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4106) (1024 * t + 2045) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4106) ^ 2) ((1024 * t + 2045) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family26 (t : ℕ) :
    1 ≤ (1024 * t + 2053) ∧ (1024 * t + 2053) ≤ (2048 * t + 4122) ∧ Nat.gcd (2048 * t + 4122) (1024 * t + 2053) = 1 ∧
    cfLen ((2048 * t + 4122) ^ 2) ((1024 * t + 2053) ^ 2) = 2 * cfLen (2048 * t + 4122) (1024 * t + 2053) := by
  have small := certificate [2, 64 * t + 128, 3, 5] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 32, 63, 1, 1 * t + 1, 40, 1, 24] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4122) (1024 * t + 2053) = 4 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4122) ^ 2) ((1024 * t + 2053) ^ 2) = 8 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family274 (t : ℕ) :
    1 ≤ (1024 * t + 1169) ∧ (1024 * t + 1169) ≤ (2048 * t + 2322) ∧ Nat.gcd (2048 * t + 2322) (1024 * t + 1169) = 1 ∧
    cfLen ((2048 * t + 2322) ^ 2) ((1024 * t + 1169) ^ 2) = 2 * cfLen (2048 * t + 2322) (1024 * t + 1169) := by
  have small := certificate [1, 1, 64 * t + 72, 16] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 17, 3, 21, 1 * t + 1, 11, 93] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2322) (1024 * t + 1169) = 4 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2322) ^ 2) ((1024 * t + 1169) ^ 2) = 8 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family322 (t : ℕ) :
    1 ≤ (1024 * t + 1177) ∧ (1024 * t + 1177) ≤ (2048 * t + 2370) ∧ Nat.gcd (2048 * t + 2370) (1024 * t + 1177) = 1 ∧
    cfLen ((2048 * t + 2370) ^ 2) ((1024 * t + 1177) ^ 2) = 2 * cfLen (2048 * t + 2370) (1024 * t + 1177) := by
  have small := certificate [2, 64 * t + 73, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 18, 3, 21, 1 * t + 1, 9, 2, 1, 1, 6, 1, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2370) (1024 * t + 1177) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2370) ^ 2) ((1024 * t + 1177) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family354 (t : ℕ) :
    1 ≤ (1024 * t + 2233) ∧ (1024 * t + 2233) ≤ (2048 * t + 4450) ∧ Nat.gcd (2048 * t + 4450) (1024 * t + 2233) = 1 ∧
    cfLen ((2048 * t + 4450) ^ 2) ((1024 * t + 2233) ^ 2) = 2 * cfLen (2048 * t + 4450) (1024 * t + 2233) := by
  have small := certificate [1, 1, 64 * t + 138, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 33, 1, 20, 2, 1, 1 * t + 1, 1, 1, 50, 1, 2, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4450) (1024 * t + 2233) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4450) ^ 2) ((1024 * t + 2233) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family610 (t : ℕ) :
    1 ≤ (1024 * t + 2345) ∧ (1024 * t + 2345) ≤ (2048 * t + 4706) ∧ Nat.gcd (2048 * t + 4706) (1024 * t + 2345) = 1 ∧
    cfLen ((2048 * t + 4706) ^ 2) ((1024 * t + 2345) ^ 2) = 2 * cfLen (2048 * t + 4706) (1024 * t + 2345) := by
  have small := certificate [2, 64 * t + 146, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 36, 1, 1, 2, 1, 2, 3, 1 * t + 1, 1, 340, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4706) (1024 * t + 2345) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4706) ^ 2) ((1024 * t + 2345) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family650 (t : ℕ) :
    1 ≤ (1024 * t + 1357) ∧ (1024 * t + 1357) ≤ (2048 * t + 2698) ∧ Nat.gcd (2048 * t + 2698) (1024 * t + 1357) = 1 ∧
    cfLen ((2048 * t + 2698) ^ 2) ((1024 * t + 1357) ^ 2) = 2 * cfLen (2048 * t + 2698) (1024 * t + 1357) := by
  have small := certificate [1, 1, 64 * t + 83, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 20, 3, 1, 3, 4, 1 * t + 1, 11, 1, 1, 44] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2698) (1024 * t + 1357) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2698) ^ 2) ((1024 * t + 1357) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family674 (t : ℕ) :
    1 ≤ (1024 * t + 1369) ∧ (1024 * t + 1369) ≤ (2048 * t + 2722) ∧ Nat.gcd (2048 * t + 2722) (1024 * t + 1369) = 1 ∧
    cfLen ((2048 * t + 2722) ^ 2) ((1024 * t + 1369) ^ 2) = 2 * cfLen (2048 * t + 2722) (1024 * t + 1369) := by
  have small := certificate [1, 1, 64 * t + 84, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 20, 2, 4, 1, 5, 1 * t + 1, 6, 4, 1, 5, 1, 4] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2722) (1024 * t + 1369) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2722) ^ 2) ((1024 * t + 1369) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family762 (t : ℕ) :
    1 ≤ (1024 * t + 1413) ∧ (1024 * t + 1413) ≤ (2048 * t + 2810) ∧ Nat.gcd (2048 * t + 2810) (1024 * t + 1413) = 1 ∧
    cfLen ((2048 * t + 2810) ^ 2) ((1024 * t + 1413) ^ 2) = 2 * cfLen (2048 * t + 2810) (1024 * t + 1413) := by
  have small := certificate [1, 1, 64 * t + 87, 3, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 21, 7, 9, 1 * t + 1, 3, 1, 3, 68] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2810) (1024 * t + 1413) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2810) ^ 2) ((1024 * t + 1413) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family770 (t : ℕ) :
    1 ≤ (1024 * t + 2441) ∧ (1024 * t + 2441) ≤ (2048 * t + 4866) ∧ Nat.gcd (2048 * t + 4866) (1024 * t + 2441) = 1 ∧
    cfLen ((2048 * t + 4866) ^ 2) ((1024 * t + 2441) ^ 2) = 2 * cfLen (2048 * t + 4866) (1024 * t + 2441) := by
  have small := certificate [1, 1, 64 * t + 151, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 37, 4, 1, 11, 1, 1 * t + 1, 2, 5, 2, 4, 1, 7] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4866) (1024 * t + 2441) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4866) ^ 2) ((1024 * t + 2441) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family890 (t : ℕ) :
    1 ≤ (1024 * t + 1477) ∧ (1024 * t + 1477) ≤ (2048 * t + 2938) ∧ Nat.gcd (2048 * t + 2938) (1024 * t + 1477) = 1 ∧
    cfLen ((2048 * t + 2938) ^ 2) ((1024 * t + 1477) ^ 2) = 2 * cfLen (2048 * t + 2938) (1024 * t + 1477) := by
  have small := certificate [1, 1, 64 * t + 91, 3, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 22, 7, 9, 1 * t + 1, 3, 25, 1, 12] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2938) (1024 * t + 1477) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2938) ^ 2) ((1024 * t + 1477) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family962 (t : ℕ) :
    1 ≤ (1024 * t + 1513) ∧ (1024 * t + 1513) ≤ (2048 * t + 3010) ∧ Nat.gcd (2048 * t + 3010) (1024 * t + 1513) = 1 ∧
    cfLen ((2048 * t + 3010) ^ 2) ((1024 * t + 1513) ^ 2) = 2 * cfLen (2048 * t + 3010) (1024 * t + 1513) := by
  have small := certificate [1, 1, 64 * t + 93, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 22, 1, 2, 2, 1, 2, 2, 1 * t + 1, 19, 3, 8, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3010) (1024 * t + 1513) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3010) ^ 2) ((1024 * t + 1513) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1090 (t : ℕ) :
    1 ≤ (1024 * t + 1577) ∧ (1024 * t + 1577) ≤ (2048 * t + 3138) ∧ Nat.gcd (2048 * t + 3138) (1024 * t + 1577) = 1 ∧
    cfLen ((2048 * t + 3138) ^ 2) ((1024 * t + 1577) ^ 2) = 2 * cfLen (2048 * t + 3138) (1024 * t + 1577) := by
  have small := certificate [1, 1, 64 * t + 97, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 23, 1, 2, 2, 1, 2, 2, 1 * t + 1, 8, 1, 3, 29] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3138) (1024 * t + 1577) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3138) ^ 2) ((1024 * t + 1577) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1122 (t : ℕ) :
    1 ≤ (1024 * t + 1577) ∧ (1024 * t + 1577) ≤ (2048 * t + 3170) ∧ Nat.gcd (2048 * t + 3170) (1024 * t + 1577) = 1 ∧
    cfLen ((2048 * t + 3170) ^ 2) ((1024 * t + 1577) ^ 2) = 2 * cfLen (2048 * t + 3170) (1024 * t + 1577) := by
  have small := certificate [2, 64 * t + 98, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 24, 1, 1, 2, 1, 2, 3, 1 * t + 1, 4, 21, 12] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3170) (1024 * t + 1577) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3170) ^ 2) ((1024 * t + 1577) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1186 (t : ℕ) :
    1 ≤ (1024 * t + 1625) ∧ (1024 * t + 1625) ≤ (2048 * t + 3234) ∧ Nat.gcd (2048 * t + 3234) (1024 * t + 1625) = 1 ∧
    cfLen ((2048 * t + 3234) ^ 2) ((1024 * t + 1625) ^ 2) = 2 * cfLen (2048 * t + 3234) (1024 * t + 1625) := by
  have small := certificate [1, 1, 64 * t + 100, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 24, 2, 4, 1, 5, 1 * t + 1, 2, 2, 3, 5, 5, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3234) (1024 * t + 1625) = 7 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3234) ^ 2) ((1024 * t + 1625) ^ 2) = 14 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1194 (t : ℕ) :
    1 ≤ (1024 * t + 1629) ∧ (1024 * t + 1629) ≤ (2048 * t + 3242) ∧ Nat.gcd (2048 * t + 3242) (1024 * t + 1629) = 1 ∧
    cfLen ((2048 * t + 3242) ^ 2) ((1024 * t + 1629) ^ 2) = 2 * cfLen (2048 * t + 3242) (1024 * t + 1629) := by
  have small := certificate [1, 1, 64 * t + 100, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 24, 1, 1, 15, 2, 1 * t + 1, 9, 1, 3, 26] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3242) (1024 * t + 1629) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3242) ^ 2) ((1024 * t + 1629) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1218 (t : ℕ) :
    1 ≤ (1024 * t + 1625) ∧ (1024 * t + 1625) ≤ (2048 * t + 3266) ∧ Nat.gcd (2048 * t + 3266) (1024 * t + 1625) = 1 ∧
    cfLen ((2048 * t + 3266) ^ 2) ((1024 * t + 1625) ^ 2) = 2 * cfLen (2048 * t + 3266) (1024 * t + 1625) := by
  have small := certificate [2, 64 * t + 101, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 25, 3, 21, 1 * t + 1, 1, 1, 5, 5, 3, 2, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3266) (1024 * t + 1625) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3266) ^ 2) ((1024 * t + 1625) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1322 (t : ℕ) :
    1 ≤ (1024 * t + 1693) ∧ (1024 * t + 1693) ≤ (2048 * t + 3370) ∧ Nat.gcd (2048 * t + 3370) (1024 * t + 1693) = 1 ∧
    cfLen ((2048 * t + 3370) ^ 2) ((1024 * t + 1693) ^ 2) = 2 * cfLen (2048 * t + 3370) (1024 * t + 1693) := by
  have small := certificate [1, 1, 64 * t + 104, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 25, 1, 1, 15, 2, 1 * t + 1, 6, 16, 1, 9] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3370) (1024 * t + 1693) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3370) ^ 2) ((1024 * t + 1693) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1514 (t : ℕ) :
    1 ≤ (1024 * t + 2813) ∧ (1024 * t + 2813) ≤ (2048 * t + 5610) ∧ Nat.gcd (2048 * t + 5610) (1024 * t + 2813) = 1 ∧
    cfLen ((2048 * t + 5610) ^ 2) ((1024 * t + 2813) ^ 2) = 2 * cfLen (2048 * t + 5610) (1024 * t + 2813) := by
  have small := certificate [1, 1, 64 * t + 174, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 43, 63, 1, 1 * t + 1, 1, 3, 6, 1, 6, 5] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 5610) (1024 * t + 2813) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 5610) ^ 2) ((1024 * t + 2813) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1538 (t : ℕ) :
    1 ≤ (1024 * t + 1785) ∧ (1024 * t + 1785) ≤ (2048 * t + 3586) ∧ Nat.gcd (2048 * t + 3586) (1024 * t + 1785) = 1 ∧
    cfLen ((2048 * t + 3586) ^ 2) ((1024 * t + 1785) ^ 2) = 2 * cfLen (2048 * t + 3586) (1024 * t + 1785) := by
  have small := certificate [2, 64 * t + 111, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 27, 1, 4, 1, 4, 1, 1, 1 * t + 1, 4, 1, 204] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3586) (1024 * t + 1785) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3586) ^ 2) ((1024 * t + 1785) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1730 (t : ℕ) :
    1 ≤ (1024 * t + 1881) ∧ (1024 * t + 1881) ≤ (2048 * t + 3778) ∧ Nat.gcd (2048 * t + 3778) (1024 * t + 1881) = 1 ∧
    cfLen ((2048 * t + 3778) ^ 2) ((1024 * t + 1881) ^ 2) = 2 * cfLen (2048 * t + 3778) (1024 * t + 1881) := by
  have small := certificate [2, 64 * t + 117, 1, 1, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 29, 3, 21, 1 * t + 1, 1, 3, 1, 5, 1, 4, 6] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3778) (1024 * t + 1881) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3778) ^ 2) ((1024 * t + 1881) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1802 (t : ℕ) :
    1 ≤ (1024 * t + 1917) ∧ (1024 * t + 1917) ≤ (2048 * t + 3850) ∧ Nat.gcd (2048 * t + 3850) (1024 * t + 1917) = 1 ∧
    cfLen ((2048 * t + 3850) ^ 2) ((1024 * t + 1917) ^ 2) = 2 * cfLen (2048 * t + 3850) (1024 * t + 1917) := by
  have small := certificate [2, 64 * t + 119, 1, 4, 3] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 29, 1, 8, 6, 1, 1 * t + 1, 60, 4, 4] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3850) (1024 * t + 1917) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3850) ^ 2) ((1024 * t + 1917) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family38 (t : ℕ) :
    1 ≤ (1024 * t + 2059) ∧ (1024 * t + 2059) ≤ (2048 * t + 4134) ∧ Nat.gcd (2048 * t + 4134) (1024 * t + 2059) = 1 ∧
    cfLen ((2048 * t + 4134) ^ 2) ((1024 * t + 2059) ^ 2) = 2 * cfLen (2048 * t + 4134) (1024 * t + 2059) := by
  have small := certificate [2, 64 * t + 128, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 32, 9, 7, 1 * t + 1, 1, 6, 1, 15, 8] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4134) (1024 * t + 2059) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4134) ^ 2) ((1024 * t + 2059) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family166 (t : ℕ) :
    1 ≤ (1024 * t + 2123) ∧ (1024 * t + 2123) ≤ (2048 * t + 4262) ∧ Nat.gcd (2048 * t + 4262) (1024 * t + 2123) = 1 ∧
    cfLen ((2048 * t + 4262) ^ 2) ((1024 * t + 2123) ^ 2) = 2 * cfLen (2048 * t + 4262) (1024 * t + 2123) := by
  have small := certificate [2, 64 * t + 132, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 33, 9, 7, 1 * t + 1, 1, 14, 1, 3, 16] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4262) (1024 * t + 2123) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4262) ^ 2) ((1024 * t + 2123) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family358 (t : ℕ) :
    1 ≤ (1024 * t + 1211) ∧ (1024 * t + 1211) ≤ (2048 * t + 2406) ∧ Nat.gcd (2048 * t + 2406) (1024 * t + 1211) = 1 ∧
    cfLen ((2048 * t + 2406) ^ 2) ((1024 * t + 1211) ^ 2) = 2 * cfLen (2048 * t + 2406) (1024 * t + 1211) := by
  have small := certificate [1, 1, 64 * t + 74, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 17, 1, 63, 1 * t + 1, 6, 7, 1, 1, 2, 4] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2406) (1024 * t + 1211) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2406) ^ 2) ((1024 * t + 1211) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family390 (t : ℕ) :
    1 ≤ (1024 * t + 2251) ∧ (1024 * t + 2251) ≤ (2048 * t + 4486) ∧ Nat.gcd (2048 * t + 4486) (1024 * t + 2251) = 1 ∧
    cfLen ((2048 * t + 4486) ^ 2) ((1024 * t + 2251) ^ 2) = 2 * cfLen (2048 * t + 4486) (1024 * t + 2251) := by
  have small := certificate [1, 1, 64 * t + 139, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 34, 4, 3, 1, 3, 1 * t + 1, 1, 13, 36, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4486) (1024 * t + 2251) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4486) ^ 2) ((1024 * t + 2251) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family486 (t : ℕ) :
    1 ≤ (1024 * t + 1275) ∧ (1024 * t + 1275) ≤ (2048 * t + 2534) ∧ Nat.gcd (2048 * t + 2534) (1024 * t + 1275) = 1 ∧
    cfLen ((2048 * t + 2534) ^ 2) ((1024 * t + 1275) ^ 2) = 2 * cfLen (2048 * t + 2534) (1024 * t + 1275) := by
  have small := certificate [1, 1, 64 * t + 78, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 18, 1, 63, 1 * t + 1, 4, 2, 3, 4, 2, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2534) (1024 * t + 1275) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2534) ^ 2) ((1024 * t + 1275) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family614 (t : ℕ) :
    1 ≤ (1024 * t + 1339) ∧ (1024 * t + 1339) ≤ (2048 * t + 2662) ∧ Nat.gcd (2048 * t + 2662) (1024 * t + 1339) = 1 ∧
    cfLen ((2048 * t + 2662) ^ 2) ((1024 * t + 1339) ^ 2) = 2 * cfLen (2048 * t + 2662) (1024 * t + 1339) := by
  have small := certificate [1, 1, 64 * t + 82, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 19, 1, 63, 1 * t + 1, 3, 2, 8, 5, 1, 2] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2662) (1024 * t + 1339) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2662) ^ 2) ((1024 * t + 1339) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1542 (t : ℕ) :
    1 ≤ (1024 * t + 1803) ∧ (1024 * t + 1803) ≤ (2048 * t + 3590) ∧ Nat.gcd (2048 * t + 3590) (1024 * t + 1803) = 1 ∧
    cfLen ((2048 * t + 3590) ^ 2) ((1024 * t + 1803) ^ 2) = 2 * cfLen (2048 * t + 3590) (1024 * t + 1803) := by
  have small := certificate [1, 1, 64 * t + 111, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 27, 4, 3, 1, 3, 1 * t + 1, 2, 27, 1, 17] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3590) (1024 * t + 1803) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3590) ^ 2) ((1024 * t + 1803) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1830 (t : ℕ) :
    1 ≤ (1024 * t + 1931) ∧ (1024 * t + 1931) ≤ (2048 * t + 3878) ∧ Nat.gcd (2048 * t + 3878) (1024 * t + 1931) = 1 ∧
    cfLen ((2048 * t + 3878) ^ 2) ((1024 * t + 1931) ^ 2) = 2 * cfLen (2048 * t + 3878) (1024 * t + 1931) := by
  have small := certificate [2, 64 * t + 120, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 30, 9, 7, 1 * t + 1, 1, 2, 1, 63, 4] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3878) (1024 * t + 1931) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3878) ^ 2) ((1024 * t + 1931) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1958 (t : ℕ) :
    1 ≤ (1024 * t + 2011) ∧ (1024 * t + 2011) ≤ (2048 * t + 4006) ∧ Nat.gcd (2048 * t + 4006) (1024 * t + 2011) = 1 ∧
    cfLen ((2048 * t + 4006) ^ 2) ((1024 * t + 2011) ^ 2) = 2 * cfLen (2048 * t + 4006) (1024 * t + 2011) := by
  have small := certificate [1, 1, 64 * t + 124, 1, 2, 5] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 30, 2, 15, 1, 1, 1 * t + 1, 2, 3, 1, 113] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4006) (1024 * t + 2011) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4006) ^ 2) ((1024 * t + 2011) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family158 (t : ℕ) :
    1 ≤ (1024 * t + 2119) ∧ (1024 * t + 2119) ≤ (2048 * t + 4254) ∧ Nat.gcd (2048 * t + 4254) (1024 * t + 2119) = 1 ∧
    cfLen ((2048 * t + 4254) ^ 2) ((1024 * t + 2119) ^ 2) = 2 * cfLen (2048 * t + 4254) (1024 * t + 2119) := by
  have small := certificate [2, 64 * t + 132, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 33, 21, 3, 1 * t + 1, 1, 2, 1, 12, 20] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4254) (1024 * t + 2119) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4254) ^ 2) ((1024 * t + 2119) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family478 (t : ℕ) :
    1 ≤ (1024 * t + 1271) ∧ (1024 * t + 1271) ≤ (2048 * t + 2526) ∧ Nat.gcd (2048 * t + 2526) (1024 * t + 1271) = 1 ∧
    cfLen ((2048 * t + 2526) ^ 2) ((1024 * t + 1271) ^ 2) = 2 * cfLen (2048 * t + 2526) (1024 * t + 1271) := by
  have small := certificate [1, 1, 64 * t + 78, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 18, 1, 11, 1, 4, 1 * t + 1, 29, 3, 1, 8] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 2526) (1024 * t + 1271) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 2526) ^ 2) ((1024 * t + 1271) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family510 (t : ℕ) :
    1 ≤ (1024 * t + 2311) ∧ (1024 * t + 2311) ≤ (2048 * t + 4606) ∧ Nat.gcd (2048 * t + 4606) (1024 * t + 2311) = 1 ∧
    cfLen ((2048 * t + 4606) ^ 2) ((1024 * t + 2311) ^ 2) = 2 * cfLen (2048 * t + 4606) (1024 * t + 2311) := by
  have small := certificate [1, 1, 64 * t + 143, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 35, 5, 1, 4, 2, 1 * t + 1, 1, 3, 1, 204] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 4606) (1024 * t + 2311) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 4606) ^ 2) ((1024 * t + 2311) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1022 (t : ℕ) :
    1 ≤ (1024 * t + 1543) ∧ (1024 * t + 1543) ≤ (2048 * t + 3070) ∧ Nat.gcd (2048 * t + 3070) (1024 * t + 1543) = 1 ∧
    cfLen ((2048 * t + 3070) ^ 2) ((1024 * t + 1543) ^ 2) = 2 * cfLen (2048 * t + 3070) (1024 * t + 1543) := by
  have small := certificate [1, 1, 64 * t + 95, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 23, 5, 1, 4, 2, 1 * t + 1, 20, 12, 1, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3070) (1024 * t + 1543) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3070) ^ 2) ((1024 * t + 1543) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1374 (t : ℕ) :
    1 ≤ (1024 * t + 1719) ∧ (1024 * t + 1719) ≤ (2048 * t + 3422) ∧ Nat.gcd (2048 * t + 3422) (1024 * t + 1719) = 1 ∧
    cfLen ((2048 * t + 3422) ^ 2) ((1024 * t + 1719) ^ 2) = 2 * cfLen (2048 * t + 3422) (1024 * t + 1719) := by
  have small := certificate [1, 1, 64 * t + 106, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 25, 1, 11, 1, 4, 1 * t + 1, 2, 8, 3, 19] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3422) (1024 * t + 1719) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3422) ^ 2) ((1024 * t + 1719) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1438 (t : ℕ) :
    1 ≤ (1024 * t + 1751) ∧ (1024 * t + 1751) ≤ (2048 * t + 3486) ∧ Nat.gcd (2048 * t + 3486) (1024 * t + 1751) = 1 ∧
    cfLen ((2048 * t + 3486) ^ 2) ((1024 * t + 1751) ^ 2) = 2 * cfLen (2048 * t + 3486) (1024 * t + 1751) := by
  have small := certificate [1, 1, 64 * t + 108, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 26, 2, 2, 1, 2, 2, 1, 1 * t + 1, 341, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3486) (1024 * t + 1751) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3486) ^ 2) ((1024 * t + 1751) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1534 (t : ℕ) :
    1 ≤ (1024 * t + 1783) ∧ (1024 * t + 1783) ≤ (2048 * t + 3582) ∧ Nat.gcd (2048 * t + 3582) (1024 * t + 1783) = 1 ∧
    cfLen ((2048 * t + 3582) ^ 2) ((1024 * t + 1783) ^ 2) = 2 * cfLen (2048 * t + 3582) (1024 * t + 1783) := by
  have small := certificate [2, 64 * t + 111, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 27, 1, 3, 1, 12, 1 * t + 1, 1, 2, 341] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3582) (1024 * t + 1783) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3582) ^ 2) ((1024 * t + 1783) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1694 (t : ℕ) :
    1 ≤ (1024 * t + 1863) ∧ (1024 * t + 1863) ≤ (2048 * t + 3742) ∧ Nat.gcd (2048 * t + 3742) (1024 * t + 1863) = 1 ∧
    cfLen ((2048 * t + 3742) ^ 2) ((1024 * t + 1863) ^ 2) = 2 * cfLen (2048 * t + 3742) (1024 * t + 1863) := by
  have small := certificate [2, 64 * t + 116, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [4, 16 * t + 29, 21, 3, 1 * t + 1, 2, 50, 1, 2, 3] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3742) (1024 * t + 1863) = 5 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3742) ^ 2) ((1024 * t + 1863) ^ 2) = 10 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family1918 (t : ℕ) :
    1 ≤ (1024 * t + 1991) ∧ (1024 * t + 1991) ≤ (2048 * t + 3966) ∧ Nat.gcd (2048 * t + 3966) (1024 * t + 1991) = 1 ∧
    cfLen ((2048 * t + 3966) ^ 2) ((1024 * t + 1991) ^ 2) = 2 * cfLen (2048 * t + 3966) (1024 * t + 1991) := by
  have small := certificate [1, 1, 64 * t + 123, 2, 3, 2] (by simp only [admissible]; omega)
  have square := certificate [3, 1, 16 * t + 30, 5, 1, 4, 2, 1 * t + 1, 2, 19, 5, 5] (by simp only [admissible]; omega)
  dsimp only [fraction, List.length] at small square
  have hsmall : cfLen (2048 * t + 3966) (1024 * t + 1991) = 6 := by
    have h := small.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((2048 * t + 3966) ^ 2) ((1024 * t + 1991) ^ 2) = 12 := by
    have h := square.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H2 := by
  intro n hn ⟨w, hw, hmod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change n % 2048 = 10 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4106 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2045, family10 t⟩
    · have he : n = 2058 := by omega
      subst n
      exact ⟨59, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 26 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4122 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2053, family26 t⟩
    · have he : n = 2074 := by omega
      subst n
      exact ⟨3, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 274 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2322 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1169, family274 t⟩
    · have he : n = 274 := by omega
      subst n
      exact ⟨3, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 322 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2370 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1177, family322 t⟩
    · have he : n = 322 := by omega
      subst n
      exact ⟨17, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 354 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4450 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2233, family354 t⟩
    · have he : n = 354 ∨ n = 2402 := by omega
      rcases he with rfl | rfl
      · exact ⟨5, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨9, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 610 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4706 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2345, family610 t⟩
    · have he : n = 610 ∨ n = 2658 := by omega
      rcases he with rfl | rfl
      · exact ⟨7, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨35, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 650 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2698 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1357, family650 t⟩
    · have he : n = 650 := by omega
      subst n
      exact ⟨73, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 674 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2722 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1369, family674 t⟩
    · have he : n = 674 := by omega
      subst n
      exact ⟨23, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 762 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2810 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1413, family762 t⟩
    · have he : n = 762 := by omega
      subst n
      exact ⟨19, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 770 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4866 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2441, family770 t⟩
    · have he : n = 770 ∨ n = 2818 := by omega
      rcases he with rfl | rfl
      · exact ⟨13, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨35, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 890 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2938 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1477, family890 t⟩
    · have he : n = 890 := by omega
      subst n
      exact ⟨63, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 962 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3010 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1513, family962 t⟩
    · have he : n = 962 := by omega
      subst n
      exact ⟨11, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1090 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3138 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1577, family1090 t⟩
    · have he : n = 1090 := by omega
      subst n
      exact ⟨9, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1122 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3170 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1577, family1122 t⟩
    · have he : n = 1122 := by omega
      subst n
      exact ⟨53, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1186 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3234 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1625, family1186 t⟩
    · have he : n = 1186 := by omega
      subst n
      exact ⟨5, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1194 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3242 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1629, family1194 t⟩
    · have he : n = 1194 := by omega
      subst n
      exact ⟨7, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1218 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3266 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1625, family1218 t⟩
    · have he : n = 1218 := by omega
      subst n
      exact ⟨71, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1322 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3370 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1693, family1322 t⟩
    · have he : n = 1322 := by omega
      subst n
      exact ⟨15, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1514 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 5610 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2813, family1514 t⟩
    · have he : n = 1514 ∨ n = 3562 := by omega
      rcases he with rfl | rfl
      · exact ⟨9, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨7, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1538 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3586 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1785, family1538 t⟩
    · have he : n = 1538 := by omega
      subst n
      exact ⟨17, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1730 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3778 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1881, family1730 t⟩
    · have he : n = 1730 := by omega
      subst n
      exact ⟨21, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1802 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3850 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1917, family1802 t⟩
    · have he : n = 1802 := by omega
      subst n
      exact ⟨25, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 38 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4134 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2059, family38 t⟩
    · have he : n = 2086 := by omega
      subst n
      exact ⟨5, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 166 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4262 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2123, family166 t⟩
    · have he : n = 166 ∨ n = 2214 := by omega
      rcases he with rfl | rfl
      · exact ⟨3, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨7, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 358 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2406 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1211, family358 t⟩
    · have he : n = 358 := by omega
      subst n
      exact ⟨13, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 390 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4486 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2251, family390 t⟩
    · have he : n = 390 ∨ n = 2438 := by omega
      rcases he with rfl | rfl
      · exact ⟨23, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨9, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 486 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2534 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1275, family486 t⟩
    · have he : n = 486 := by omega
      subst n
      exact ⟨5, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 614 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2662 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1339, family614 t⟩
    · have he : n = 614 := by omega
      subst n
      exact ⟨13, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1542 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3590 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1803, family1542 t⟩
    · have he : n = 1542 := by omega
      subst n
      exact ⟨5, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1830 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3878 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1931, family1830 t⟩
    · have he : n = 1830 := by omega
      subst n
      exact ⟨23, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1958 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 4006 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 2011, family1958 t⟩
    · have he : n = 1958 := by omega
      subst n
      exact ⟨9, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 158 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4254 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2119, family158 t⟩
    · have he : n = 158 ∨ n = 2206 := by omega
      rcases he with rfl | rfl
      · exact ⟨17, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨19, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 478 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 2526 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1271, family478 t⟩
    · have he : n = 478 := by omega
      subst n
      exact ⟨11, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 510 at hmod
    by_cases ht : 2 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 2) + 4606 := by omega
      generalize n / 2048 - 2 = t at he
      rw [he]
      exact ⟨1024 * t + 2311, family510 t⟩
    · have he : n = 510 ∨ n = 2558 := by omega
      rcases he with rfl | rfl
      · exact ⟨83, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
      · exact ⟨21, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1022 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3070 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1543, family1022 t⟩
    · have he : n = 1022 := by omega
      subst n
      exact ⟨39, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1374 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3422 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1719, family1374 t⟩
    · have he : n = 1374 := by omega
      subst n
      exact ⟨31, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1438 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3486 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1751, family1438 t⟩
    · have he : n = 1438 := by omega
      subst n
      exact ⟨15, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1534 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3582 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1783, family1534 t⟩
    · have he : n = 1534 := by omega
      subst n
      exact ⟨3, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1694 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3742 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1863, family1694 t⟩
    · have he : n = 1694 := by omega
      subst n
      exact ⟨13, by decide, by decide, by norm_num, by norm_num [cfLen]⟩
  · change n % 2048 = 1918 at hmod
    by_cases ht : 1 ≤ n / 2048
    · have he : n = 2048 * (n / 2048 - 1) + 3966 := by omega
      generalize n / 2048 - 1 = t at he
      rw [he]
      exact ⟨1024 * t + 1991, family1918 t⟩
    · have he : n = 1918 := by omega
      subst n
      exact ⟨39, by decide, by decide, by norm_num, by norm_num [cfLen]⟩

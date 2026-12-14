import OMAReductions.R_oeis_a224183_R1
import Mathlib

/-!
# Descent for negative Collatz starts congruent to seven modulo eight

A shortcut combines the odd step with the immediately following halving.
Its action on an arithmetic progression is affine while the stride is even.
A descent certificate therefore gives a stopping time for every member of
the progression. The sieve covers 6473 of 8192 residue classes above
65536 in absolute value. Of the 1719 residual classes, 767 have eleven
odd shortcuts and 952 have at least twelve. Direct checking proves descent
for the entire finite prefix of this branch, with at most 130 shortcuts.

Source: Michel Lagneau, https://oeis.org/A224183 . We use the descent
criterion in the parent reduction and the classical parity-vector method
of Terras (Acta Arith. 30 (1976), 241–252), here for negative inputs.
-/

namespace OMA.R_oeis_a224183_R1_H2_R1
open OMA.S_oeis_a224183 OMA.R_oeis_a224183_R1

/-- One halving, preceded by an odd step if needed. -/
private def short (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3*z+1)/2

private theorem short_hit (z : ℤ) : ∃ j : ℕ, collatz^[j] z = short z := by
  by_cases h : z % 2 = 0
  · exact ⟨1, by simpa [short,h] using collatz_even z h⟩
  · have ho : z % 2 = 1 := by omega
    refine ⟨2, ?_⟩
    change collatz (collatz z) = short z
    rw [collatz_odd z ho, collatz_even _ (by omega)]
    simp [short,h]

/-- Slope of the next affine iterate, assuming an even current stride. -/
private def slope (c e : ℤ) : ℤ := if c % 2 = 0 then e / 2 else 3*(e/2)

private theorem short_line (c e q : ℤ) (h : e % 2 = 0) :
    short (c+e*q) = short c + slope c e*q := by
  obtain ⟨t,rfl⟩ : ∃ t : ℤ, e = 2*t := ⟨e/2, by omega⟩
  have hp : (c+2*t*q) % 2 = c % 2 := by rw [mul_assoc]; omega
  simp only [short,slope,hp]
  by_cases hc : c % 2 = 0
  · simp only [hc, if_true]
    have hdiv : 2*t/2=t := by omega
    rw [hdiv, mul_assoc]; omega
  · simp only [hc, if_false]
    have hdiv : 2*t/2=t := by omega
    rw [hdiv, show 3*(c+2*t*q)+1 = (3*c+1)+2*(3*t*q) by ring]; omega

/-- Test whether an affine image lies strictly above the starting negative
progression or whether a further uniform shortcut achieves it. -/
private def cert (b d : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, c, e => decide (b < c ∧ d ≤ e)
  | k+1, c, e => decide (b < c ∧ d ≤ e) ||
      (decide (e % 2 = 0) && cert b d k (short c) (slope c e))

private theorem cert_sound (b d : ℤ) (q : ℤ) (hq : 0 ≤ q) (k : ℕ) (c e : ℤ)
    (h : cert b d k c e = true) :
    ∃ j : ℕ, b+d*q < collatz^[j] (c+e*q) := by
  have doneAt : ∀ x y : ℤ, b < x ∧ d ≤ y → ∃ j : ℕ, b+d*q < collatz^[j] (x+y*q) :=
    fun _ _ ⟨hl,hs⟩ => ⟨0, add_lt_add_of_lt_of_le hl (mul_le_mul_of_nonneg_right hs hq)⟩
  induction k generalizing c e with
  | zero => exact doneAt _ _ (by simpa [cert] using h)
  | succ k ih =>
    simp only [cert, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with hv | ⟨he,hr⟩
    · exact doneAt _ _ hv
    · obtain ⟨i,hi⟩ := short_hit (c+e*q)
      obtain ⟨j,hj⟩ := ih (short c) (slope c e) hr
      refine ⟨j+i, ?_⟩
      rwa [Function.iterate_add_apply, hi, short_line c e q he]

/-- Surviving residues, after sixteen uniform shortcut tests. -/
private def residual (r : ℕ) : Bool := !cert (-(r:ℤ)-65536) (-65536) 16 (-(r:ℤ)-65536) (-65536)

private def odds : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, z => (if z%2=0 then 0 else 1) + odds k (short z)

private def small (i : ℕ) : Bool :=
  let z : ℤ := -(8*(i:ℤ)+1)
  decide (-18 < z) || cert z 0 130 z 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem smallBlock (i : ℕ) (hi : i < 32) :
    (List.range 256).all (fun j => small (256*i+j)) = true := by
  interval_cases i <;> decide +kernel

private theorem smallDescent (n : ℤ) (hn : n ≤ -18) (hm : n % 8 = 7)
    (hlo : -65536 ≤ n) : ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs := by
  let i := n.natAbs / 8
  have hnabs : (n.natAbs : ℤ) = -n := by omega
  have repr : -(8*(i:ℤ)+1) = n := by dsimp [i]; omega
  have hi : i < 8192 := by dsimp [i]; omega
  have h := List.all_eq_true.mp (smallBlock (i/256) (by omega)) (i%256)
    (List.mem_range.mpr (by omega))
  rw [show 256*(i/256)+i%256=i by omega] at h
  simp only [small, repr, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨k,hk⟩ := cert_sound n 0 0 (by decide) 130 n 0 (h.resolve_left (by omega))
  simp only [zero_mul,add_zero] at hk
  have := iter_neg k n (by omega)
  exact ⟨k, by omega⟩

/-- Residual classes with the lower odd-step count. -/
def H1 : Prop := ∀ n : ℤ, n < -65536 → n % 8 = 7 →
  residual (n.natAbs % 65536) = true → odds 16 (-(n.natAbs % 65536 : ℤ)) ≤ 11 →
  ∃ j : ℕ, (collatz^[j] n).natAbs < n.natAbs

/-- Residual classes with at least twelve odd shortcuts and larger slope. -/
def H2 : Prop := ∀ n : ℤ, n < -65536 → n % 8 = 7 →
  residual (n.natAbs % 65536) = true → 12 ≤ odds 16 (-(n.natAbs % 65536 : ℤ)) →
  ∃ j : ℕ, (collatz^[j] n).natAbs < n.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a224183_R1.H2 := by
  intro h₁ h₂ n hn hm
  by_cases hs : -65536 ≤ n
  · exact smallDescent n hn hm hs
  let r := n.natAbs % 65536
  by_cases hr : residual r = true
  · by_cases ho : odds 16 (-(n.natAbs % 65536 : ℤ)) ≤ 11
    · exact h₁ n (by omega) hm hr ho
    · exact h₂ n (by omega) hm hr (by omega)
  have hc : cert (-(r:ℤ)-65536) (-65536) 16 (-(r:ℤ)-65536) (-65536) = true := by
    simpa [residual] using hr
  let q : ℤ := (n.natAbs : ℤ) / 65536 - 1
  have hz : (n.natAbs : ℤ) = -n := by omega
  have repr : -(r:ℤ)-65536+(-65536)*q = n := by dsimp [r,q]; omega
  obtain ⟨j,hj⟩ := cert_sound _ _ q (by dsimp [q]; omega) 16 _ _ hc
  rw [repr] at hj
  have := iter_neg j n (by omega)
  exact ⟨j, by omega⟩

end OMA.R_oeis_a224183_R1_H2_R1

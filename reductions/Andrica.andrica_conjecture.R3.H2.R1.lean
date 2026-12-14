import OMAReductions.R_Andrica_andrica_conjecture_R3
import Mathlib

/-! Separate the coarse integer gap bound from the boundary cases.
The Boolean checks only encode finite arithmetic predicates. -/
namespace OMA.R_Andrica_andrica_conjecture_R3_H2_R1

def H1 : Prop :=
  ∀ n : ℕ,
    let p := n.nth Nat.Prime
    let g := (n+1).nth Nat.Prime - p - 1
    (!decide (g ≤ 2 * Nat.sqrt p + 1)) = false

def H2 : Prop :=
  ∀ n : ℕ,
    let p := n.nth Nat.Prime
    let g := (n+1).nth Nat.Prime - p - 1
    2 * Nat.sqrt p ≤ g →
    g ≤ 2 * Nat.sqrt p + 1 →
    (!decide (g^2 < 4*p)) = false

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R3.H2 := by
  intro h1 h2 n
  let p := n.nth Nat.Prime
  let g := (n+1).nth Nat.Prime - p - 1
  let k := Nat.sqrt p
  change g^2 < 4*p
  have hk : k^2 ≤ p := Nat.sqrt_le' p
  have hb : g ≤ 2*k+1 := by
    have h := h1 n
    change (!decide (g ≤ 2*k+1)) = false at h
    simpa using h
  by_cases hs : g < 2*k
  · have hsucc : g + 1 ≤ 2*k := by omega
    have hmul : (g+1)*(g+1) ≤ (2*k)*(2*k) :=
      Nat.mul_le_mul hsucc hsucc
    have hg : g^2 < (2*k)^2 := by
      nlinarith [hmul, Nat.zero_le g]
    have hle : (2*k)^2 ≤ 4*p := by nlinarith [hk]
    exact lt_of_lt_of_le hg hle
  · have h := h2 n (Nat.le_of_not_gt hs) hb
    change (!decide (g^2 < 4*p)) = false at h
    simpa using h

end OMA.R_Andrica_andrica_conjecture_R3_H2_R1

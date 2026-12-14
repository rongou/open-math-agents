import OMAStatements.S_oeis_a002814
import Mathlib

open OMA.S_oeis_a002814 Function

private def v (n : ℕ) := a (n+1) - 2

/-- A divisor of the shifted term is exactly a modulus for which the starting
point returns after n iterations. Return times are multiples of the minimal period. -/
private theorem b (d n : ℕ) :
    (d : ℤ) ∣ v n ↔
      IsPeriodicPt (fun x : ZMod d => x^3 + 3*x^2 - 3) n 2 := by
  let F (x : ZMod d) := x^3 + 3*x^2 - 3
  have c (i : ℕ) : (a (i+1) : ZMod d) = F^[i] 2 := by
    induction i with
    | zero => simp [a]
    | succ i d =>
      rw [iterate_succ_apply', ← d]
      simp [F, a]
  show (d : ℤ) ∣ (a (n+1) - 2) ↔ F^[n] 2 = 2
  rw [← c, eq_comm, ← Int.cast_ofNat (R := ZMod d),
    ZMod.intCast_eq_intCast_iff_dvd_sub]

private theorem e (d n m : ℕ) :
    (d : ℤ) ∣ v n ∧ (d : ℤ) ∣ v m ↔ (d : ℤ) ∣ v (n.gcd m) := by
  simp [b, isPeriodicPt_iff_minimalPeriod_dvd, Nat.dvd_gcd_iff]

private theorem f (n : ℕ) : 0 ≤ v n := by
  apply sub_nonneg.mpr
  induction n with
  | zero => decide
  | succ n d =>
    change 2 ≤ a (n+1)^3 + 3*a (n+1)^2 - 3
    have h : (0 : ℤ) ≤ 2 := by decide
    nlinarith only [pow_le_pow_left₀ h d 2, pow_le_pow_left₀ h d 3]

theorem OMA.solution : type_of% @OMA.S_oeis_a002814.main := by
  intro n m _ _
  show (Int.gcd (v n) (v m) : ℤ) = v (n.gcd m)
  let c := v (n.gcd m)
  have g : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (f (n.gcd m))
  have h := (e c.natAbs n m).mpr (by rw [g])
  exact Int.dvd_antisymm (Int.natCast_nonneg _) (f _)
    ((e _ n m).mp ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩)
    (by simpa only [g] using Int.dvd_coe_gcd h.1 h.2)


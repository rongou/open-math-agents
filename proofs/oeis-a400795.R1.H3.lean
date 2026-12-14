import OMAReductions.R_oeis_a400795_R1
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
Verifies the explicit witness in H3 of the accepted reduction.
Credit: @dwilfand-sys, reduction PR16688 and statement PR12595.
-/

theorem OMA.solution : OMA.R_oeis_a400795_R1.H3 := by
  intro n q _ hq hlt hd hcop
  let m := (n+1)/q
  have hm : q*m=n+1 := Nat.mul_div_cancel' hd
  have hm2 : 2 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left q (by omega : m ≤ 1)
    omega
  have ha : q-1+1=q := by omega
  have hb : 2*m-1+1=2*m := by omega
  have hsum : (q-1)*(2*m-1)+(q-1)+(2*m-1)+1=2*(n+1) := by
    calc
      _ = (q-1+1)*(2*m-1+1) := by ring
      _ = q*(2*m) := by rw [ha,hb]
      _ = 2*(q*m) := by ring
      _ = _ := by rw [hm]
  have he : 2*n+1=(2*m-1)+(2*m)*(q-1) := by
    calc
      _ = (q-1)*(2*m-1)+(q-1)+(2*m-1) := by omega
      _ = (q-1)*(2*m-1+1)+(2*m-1) := by ring
      _ = (q-1)*(2*m)+(2*m-1) := by rw [hb]
      _ = _ := by ring
  have hcop' : Nat.Coprime (q-1) (2*m-1) := by
    rwa [he,Nat.coprime_add_mul_right_right] at hcop
  refine ⟨by omega,by omega,?_⟩
  change ((q-1)*(2*m-1)+(q-1)+(2*m-1)-Nat.gcd (q-1) (2*m-1))/2=n
  rw [hcop'.gcd_eq_one]
  omega


import OMAReductions.R_oeis_a007390_R1

open OMA.S_oeis_a007390

namespace ScratchA007390

open PowerSeries

lemma lucas_rec (k : ℕ) : lucas (k+2) = lucas (k+1) + lucas k := by
  have h1 : Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) := by
    simpa only [show k+3 = (k+1)+2 by omega] using (Nat.fib_add_two (n := k+1))
  have h2 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two (n := k)
  unfold lucas
  rw [h1, h2]
  push_cast
  ring

lemma b_ge2 (k : ℕ) (hk : 2 ≤ k) : b k = if k%2=0 then 3 else (k:ℤ)+1 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [b, hk0, hk1]

lemma b_second (k : ℕ) (hk : 2 ≤ k) : b (k+4) - 2*b (k+2) + b k = 0 := by
  rw [b_ge2 (k+4) (by omega), b_ge2 (k+2) (by omega), b_ge2 k hk]
  have h2 : (k+2)%2 = k%2 := by omega
  have h4 : (k+4)%2 = k%2 := by omega
  rw [h2, h4]
  by_cases h : k%2=0 <;> simp [h] <;> push_cast <;> ring

def rec6 (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  f (k+6) - f (k+5) - 3*f (k+4) + 2*f (k+3) + 3*f (k+2) - f (k+1) - f k

lemma lucas_ann (k : ℕ) : rec6 lucas k = 0 := by
  unfold rec6
  have h1 := lucas_rec (k+4)
  have h2 := lucas_rec (k+2)
  have h3 := lucas_rec k
  have i1 : k+6 = (k+4)+2 := by omega
  have i2 : k+5 = (k+4)+1 := by omega
  have i3 : k+4 = (k+2)+2 := by omega
  have i4 : k+3 = (k+2)+1 := by omega
  simp only [i1,i2,i3,i4] at *
  linarith

lemma b_ann (k : ℕ) (hk : 2 ≤ k) : rec6 b k = 0 := by
  unfold rec6
  have h1 := b_second (k+2) (by omega)
  have h2 := b_second (k+1) (by omega)
  have h3 := b_second k hk
  have i1 : k+6 = (k+2)+4 := by omega
  have i2 : k+4 = (k+2)+2 := by omega
  have i3 : k+5 = (k+1)+4 := by omega
  have i4 : k+3 = (k+1)+2 := by omega
  simp only [i1,i2,i3,i4] at *
  linarith

lemma a_ann (k : ℕ) (hk : 2 ≤ k) : rec6 a k = 0 := by
  unfold rec6 a
  have h1 := lucas_ann k
  have h2 := b_ann k hk
  simp only [rec6] at h1 h2
  linarith

lemma derived_H2 : ∀ n : ℕ, 7 < n → a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4)+a (n-5)+a (n-6) := by
  intro n hn
  have hn6 : 6 ≤ n := by omega
  let k := n-6
  have hk : 2 ≤ k := by dsimp [k]; omega
  have heq : n = k+6 := by dsimp [k]; omega
  rw [heq]
  have h := a_ann k hk
  unfold rec6 at h
  simp only [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega,
    show k+6-3 = k+3 by omega, show k+6-4 = k+2 by omega,
    show k+6-5 = k+1 by omega, show k+6-6 = k by omega]
  linarith

open PowerSeries in
lemma derived_H1_of_H2 (h2 : ∀ n : ℕ, 7 < n → a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4)+a (n-5)+a (n-6)) :
    ((1-X)^2*(1+X)^2*(1-X-X^2) * PowerSeries.mk a =
      (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ)) := by
  have hD : ((1-X)^2*(1+X)^2*(1-X-X^2) : PowerSeries ℤ) =
      1-X-3*X^2+2*X^3+3*X^4-X^5-X^6 := by ring
  have hmul : ((1-X)^2*(1+X)^2*(1-X-X^2) : PowerSeries ℤ) * PowerSeries.mk a =
      (PowerSeries.mk a - PowerSeries.mk a*X - 3*(PowerSeries.mk a*X^2)
       + 2*(PowerSeries.mk a*X^3) + 3*(PowerSeries.mk a*X^4)
       - PowerSeries.mk a*X^5 - PowerSeries.mk a*X^6) := by
    rw [hD]
    ring
  have hR : (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) =
      4*X^4+X^5-2*X^6-X^7 := by ring
  have c2 : (2 : PowerSeries ℤ) = C (2 : ℤ) := (map_ofNat (C : ℤ →+* PowerSeries ℤ) 2).symm
  have c3 : (3 : PowerSeries ℤ) = C (3 : ℤ) := (map_ofNat (C : ℤ →+* PowerSeries ℤ) 3).symm
  have c4 : (4 : PowerSeries ℤ) = C (4 : ℤ) := (map_ofNat (C : ℤ →+* PowerSeries ℤ) 4).symm
  have hmulC := hmul
  rw [c2, c3] at hmulC
  have hRC := hR
  rw [c2, c4] at hRC
  have hcoeffD (k : ℕ) :
      PowerSeries.coeff (k+6) (((1-X)^2*(1+X)^2*(1-X-X^2) : PowerSeries ℤ) * PowerSeries.mk a) =
      a (k+6)-a (k+5)-3*a (k+4)+2*a (k+3)+3*a (k+2)-a (k+1)-a k := by
    rw [hmulC]
    have h1 : 1 ≤ k+6 := by omega
    have h2' : 2 ≤ k+6 := by omega
    have h3 : 3 ≤ k+6 := by omega
    have h4 : 4 ≤ k+6 := by omega
    have h5 : 5 ≤ k+6 := by omega
    have h6 : 6 ≤ k+6 := by omega
    simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      if_pos h1, if_pos h2', if_pos h3, if_pos h4, if_pos h5, if_pos h6]
    have hfirst : PowerSeries.coeff (k+6) (PowerSeries.mk a * X) = a (k+5) := by
      have heq : k+6 = (k+5)+1 := by omega
      rw [heq, PowerSeries.coeff_succ_mul_X]
      simp [PowerSeries.coeff_mk]
    have e2 : k+6-2 = k+4 := by omega
    have e3 : k+6-3 = k+3 := by omega
    have e4 : k+6-4 = k+2 := by omega
    have e5 : k+6-5 = k+1 := by omega
    have e6 : k+6-6 = k := by omega
    rw [e2,e3,e4,e5,e6,hfirst]
  have hcoeffR (k : ℕ) (hk : 2 ≤ k) :
      PowerSeries.coeff (k+6) (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) = 0 := by
    rw [hR]
    rw [c2, c4]
    have h4 : k+6 ≠ 4 := by omega
    have h5 : k+6 ≠ 5 := by omega
    have h6 : k+6 ≠ 6 := by omega
    have h7 : k+6 ≠ 7 := by omega
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
    ring
  ext n
  by_cases hn : n < 8
  · rw [hmulC, hR]
    simp only [c2, c4]
    interval_cases n <;>
      simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
        PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X] <;>
      norm_num [a, lucas, b, Nat.fib]
  · have hn8 : 8 ≤ n := by omega
    let k := n-6
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hne : n = k+6 := by dsimp [k]; omega
    rw [hne, hcoeffD, hcoeffR k hk]
    have hr := h2 (k+6) (by omega)
    simp only [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega,
      show k+6-3 = k+3 by omega, show k+6-4 = k+2 by omega,
      show k+6-5 = k+1 by omega, show k+6-6 = k by omega] at hr
    linarith


end ScratchA007390

theorem OMA.solution : OMA.R_oeis_a007390_R1.H1 := by
  exact ScratchA007390.derived_H1_of_H2 ScratchA007390.derived_H2

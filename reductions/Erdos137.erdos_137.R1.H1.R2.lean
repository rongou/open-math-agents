import OMAReductions.R_Erdos137_erdos_137_R1
import Mathlib

/-! A Pell-orbit reduction for a powerful product of three consecutive integers.
If the squarefree part of m²−1 is d, the center m is a coordinate of a
positive power of the fundamental solution for d. The admissible indices are
an explicit arithmetic progression. Only the center needs a powerfulness test.
The converse below shows that the progression search includes every witness. -/

namespace OMA.R_Erdos137_erdos_137_R1_H1_R2
open Finset Pell

/-- Find a powerful first coordinate among the positive multiples of the orbit stride. -/
def H1 : Prop := ∃ (d : ℕ) (u : Solution₁ (d : ℤ)) (j : ℕ),
  Squarefree d ∧ IsFundamental u ∧
    (u^((d / Nat.gcd d u.y.natAbs) * (j+1))).x.natAbs.Powerful

/-- The second powerfulness condition is exactly an index divisibility test. -/
def H2 : Prop := ∀ (d : ℕ) (u : Solution₁ (d : ℤ)) (k : ℕ) (_ : Squarefree d),
  ((u^k).x.natAbs^2-1).Powerful ↔ d / Nat.gcd d u.y.natAbs ∣ k

theorem powerful_mul_iff_coprime {m n : ℕ} (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (m*n).Powerful ↔ m.Powerful ∧ n.Powerful := by
  have split {a b : ℕ} (h : (a*b).Powerful) (hc : a.Coprime b) (haz : a ≠ 0)
      (hbz : b ≠ 0) : a.Powerful := by
    intro p hp
    obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
    apply ((hc.coprime_dvd_left hpa).pow_left 2).dvd_of_dvd_mul_right
    exact h p (Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_left hpa _, mul_ne_zero haz hbz⟩)
  constructor
  · intro h
    exact ⟨split h hc hm hn, split (by rwa [mul_comm]) hc.symm hn hm⟩
  · rintro ⟨h1,h2⟩ p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hpm with hd|hd
    · exact dvd_mul_of_dvd_left (h1 p (Nat.mem_primeFactors.mpr ⟨hpp,hd,hm⟩)) _
    · exact dvd_mul_of_dvd_right (h2 p (Nat.mem_primeFactors.mpr ⟨hpp,hd,hn⟩)) _

theorem block (n : ℕ) : (∏ x ∈ Ioc n (n+3), x) = (n+2)*((n+1)*(n+3)) := by
  have hi : Ioc n (n+3) = insert (n+1) {n+2,n+3} := by
    ext x
    simp only [mem_Ioc,mem_insert,mem_singleton]
    omega
  rw [hi,prod_insert (by simp),prod_insert (by simp),prod_singleton]
  ring

theorem triple_iff :
    (∃ n : ℕ, (∏ x ∈ Ioc n (n+3), x).Powerful) ↔
      ∃ m : ℕ, 2 ≤ m ∧ m.Powerful ∧ (m^2-1).Powerful := by
  have step (n : ℕ) : (∏ x ∈ Ioc n (n+3), x).Powerful ↔
      (n+2).Powerful ∧ ((n+2)^2-1).Powerful := by
    rw [block]
    have he : (n+2)^2 - 1 = (n+1)*(n+3) := by
      apply Nat.sub_eq_of_eq_add; ring
    rw [he]
    apply powerful_mul_iff_coprime _ (by omega) (by positivity)
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · change (n+1+1).Coprime (n+1)
      simp
    · change (n+2).Coprime (n+2+1)
      simp
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n+2, by omega, (step n).mp hn⟩
  · rintro ⟨m, hm, h1, h2⟩
    refine ⟨m-2, (step _).mpr ?_⟩
    rw [Nat.sub_add_cancel hm]
    exact ⟨h1,h2⟩


theorem coordinate_large {d : ℕ} {u : Solution₁ (d : ℤ)} (hu : IsFundamental u)
    {k : ℕ} (hk : 0 < k) : 2 ≤ (u^k).x.natAbs := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hy := Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 k
  have hx := Solution₁.x_pow_pos hu.x_pos (k+1)
  have hp := (u^(k+1)).prop_x
  have hlarge : 1 < (u^(k+1)).x := by nlinarith [mul_pos hu.d_pos (sq_pos_of_pos hy)]
  have hcast : (u^(k+1)).x ≤ ((u^(k+1)).x.natAbs : ℤ) := Int.le_natAbs
  change 2 ≤ (u^(k+1)).x.natAbs
  exact_mod_cast (le_trans (show (2:ℤ) ≤ (u^(k+1)).x by omega) hcast)

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1.H1 := by
  rintro ⟨d,u,j,hs,hu,hx⟩ test
  let s := d / Nat.gcd d u.y.natAbs
  have hd : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hspos : 0 < s := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hd)
  apply triple_iff.mpr
  exact ⟨_,coordinate_large hu (mul_pos hspos (Nat.succ_pos j)),hx,
    (test d u _ hs).mpr (dvd_mul_right s (j+1))⟩

/-- Completeness of the restricted search, including the strict lower bound
on the index which rules out the trivial Pell solution. -/
theorem converse (test : H2) : OMA.R_Erdos137_erdos_137_R1.H1 → H1 := by
  intro target
  obtain ⟨m,hm,hx,hout⟩ := triple_iff.mp target
  obtain ⟨d,y,he,hs⟩ := Nat.sq_mul_squarefree (m^2-1)
  have he' : m^2 = 1 + d*y^2 := by
    have hm' : 1 ≤ m^2 := by nlinarith
    rw [mul_comm] at he
    omega
  have hi : (m : ℤ)^2 - (d : ℤ)*(y : ℤ)^2 = 1 := by
    have hi' : (m : ℤ)^2 = 1 + (d : ℤ)*(y : ℤ)^2 := by exact_mod_cast he'
    omega
  let a : Solution₁ (d : ℤ) := Solution₁.mk m y hi
  have hax : 1 < a.x := by change 1 < (m : ℤ); omega
  obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare (Solution₁.d_pos_of_one_lt_x hax)
    (Solution₁.d_nonsquare_of_one_lt_x hax)
  obtain ⟨k,hk⟩ := hu.eq_pow_of_nonneg (zero_lt_one.trans hax)
    (show 0 ≤ a.y by change 0 ≤ (y : ℤ); positivity)
  have hm' : (u^k).x.natAbs = m := by rw [← hk]; simp [a]
  obtain ⟨t,ht⟩ := (test d u k hs).mp (by rwa [hm'])
  cases t with
  | zero => simp [ht] at hm'; omega
  | succ j => exact ⟨d,u,j,hs,hu,by rwa [← ht,hm']⟩

end OMA.R_Erdos137_erdos_137_R1_H1_R2

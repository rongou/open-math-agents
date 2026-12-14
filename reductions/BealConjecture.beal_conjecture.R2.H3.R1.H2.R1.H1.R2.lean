import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1
-- Credit: @haraldschilly

/-! Corrected form of reduction R1 of this step. Its hypothesis R1.H1 is false as stated:
`(x, y, z) = (1, -1, 0)` is pairwise coprime in the sense of `IsCoprime` (since `IsCoprime 1 0` and
`IsCoprime (-1) 0` hold) and satisfies `x ^ 3 + y ^ 3 = z ^ 5`, but `z.natAbs = 0`. So R1 can never
close. Here the classification carries the missing hypothesis `z ≠ 0`, which is Bruin's theorem
(N. Bruin, On powers as sums of two cubes, ANTS IV, LNCS 1838 (2000), 169-184): every primitive
integer solution of `x ^ 3 + y ^ 3 = z ^ 5` with `z ≠ 0` has `z = ±1`. The step itself has `w ≠ 0`,
so nothing is lost. The derivation follows R1. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R2

private theorem dvd_sub_of_add {p m n : ℕ} (hp : p ∣ m + n) (hn : p ∣ n) : p ∣ m :=
  (Nat.dvd_add_left hn).mp hp

private theorem coprime_wu {u v w : ℕ} (hcruv : u.Coprime v)
    (heq : u ^ 3 = v ^ 3 + w ^ 5) : w.Coprime u := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpu
  have hsum : p ∣ v ^ 3 + w ^ 5 := heq ▸ dvd_pow hpu (by decide)
  have hpv3 : p ∣ v ^ 3 := dvd_sub_of_add hsum (dvd_pow hpw (by decide))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpu, hp.dvd_of_dvd_pow hpv3⟩) hcruv

private theorem coprime_wv {u v w : ℕ} (hcruv : u.Coprime v)
    (heq : u ^ 3 = v ^ 3 + w ^ 5) : w.Coprime v := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpv
  have h : p ∣ u ^ 3 := heq ▸ dvd_add (dvd_pow hpv (by decide)) (dvd_pow hpw (by decide))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp.dvd_of_dvd_pow h, hpv⟩) hcruv

/-- Bruin's classification: every primitive integer solution of `x ^ 3 + y ^ 3 = z ^ 5` with
`z ≠ 0` has `|z| = 1`. -/
def H1 : Prop := ∀ x y z : ℤ, z ≠ 0 → IsCoprime x y → IsCoprime x z → IsCoprime y z →
    x ^ 3 + y ^ 3 = z ^ 5 → z.natAbs = 1

/-- The cube gap: `v ^ 3 + 1` is never a cube for `v ≠ 0`. -/
def H2 : Prop := ∀ u v : ℕ, v ≠ 0 → u ^ 3 ≠ v ^ 3 + 1

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro hbruin hgap u v w hu hv hw hcruv heq
  have hvw : IsCoprime (v : ℤ) (w : ℤ) := (coprime_wv hcruv heq).symm.isCoprime
  have huw : IsCoprime (u : ℤ) (w : ℤ) := (coprime_wu hcruv heq).symm.isCoprime
  have heqZ : (u : ℤ) ^ 3 + (-(v : ℤ)) ^ 3 = (w : ℤ) ^ 5 := by
    have h' : (u : ℤ) ^ 3 = (v : ℤ) ^ 3 + (w : ℤ) ^ 5 := by exact_mod_cast heq
    linear_combination h'
  have hw0 : (w : ℤ) ≠ 0 := by exact_mod_cast hw
  have hzw : (w : ℤ).natAbs = 1 :=
    hbruin (u : ℤ) (-(v : ℤ)) (w : ℤ) hw0 hcruv.isCoprime.neg_right huw hvw.neg_left heqZ
  have hw1 : w = 1 := by simpa using hzw
  subst hw1
  exact hgap u v hv heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R2

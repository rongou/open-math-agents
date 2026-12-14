import OMAStatements.S_mo_445309

namespace OMA.R_mo_445309_R1

-- Credit: @bigdegenenergy.
open OMA.S_mo_445309 (a b denominator numerator IsWeierstrassExpansion)

private lemma a_eval_zero_succ (n : ℕ) :
    (a (n + 1)).eval₂ (Int.castRingHom ℂ) 0 = 0 := by
  cases n with
  | zero => simp [a]
  | succ n =>
    rw [a]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_sub]

private lemma b_eval_zero (n : ℕ) :
    (b n).eval₂ (Int.castRingHom ℂ) 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [b]
  | one => simp [b, Polynomial.eval₂_add]
  | more n _ ih =>
    rw [b]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_add, ih]

private lemma denominator_initial (k : ℂ) :
    PowerSeries.coeff 0 (denominator k) = 1 ∧ PowerSeries.coeff 1 (denominator k) = 0 := by
  constructor <;> norm_num [denominator, PowerSeries.coeff_mk, a, Polynomial.eval₂_neg]

private lemma numerator_initial (k : ℂ) :
    PowerSeries.coeff 0 (numerator k) = 0 ∧ PowerSeries.coeff 1 (numerator k) = 1 := by
  constructor <;> norm_num [numerator, PowerSeries.coeff_mk, b]

/-- At zero modulus the denominator is constant and the numerator obeys the sine equation. -/
def H1 : Prop :=
  denominator 0 = 1 ∧
    PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (numerator 0)) = -numerator 0

/-- The mixed bilinear identity for the recurrence series at nonzero modulus. -/
def H2 : Prop :=
  ∀ k : ℂ, k ≠ 0 →
    let A := denominator k
    let B := numerator k
    let D := PowerSeries.derivative ℂ
    let m := PowerSeries.C (k ^ 2)
    A * D (D B) - 2 * D A * D B + D (D A) * B = -(1 + m) * A * B

/-- The denominator bilinear identity for the recurrence series at nonzero modulus. -/
def H3 : Prop :=
  ∀ k : ℂ, k ≠ 0 →
    let A := denominator k
    let B := numerator k
    let D := PowerSeries.derivative ℂ
    let m := PowerSeries.C (k ^ 2)
    A * D (D A) - (D A) ^ 2 = -m * B ^ 2

/-- The zero-modulus specialization collapses the polynomial recurrences in every degree. -/
theorem trigonometric_case : H1 := by
  constructor
  · apply PowerSeries.ext
    intro n
    by_cases hn : n = 0
    · subst n
      exact (denominator_initial 0).1.trans PowerSeries.coeff_zero_one.symm
    rw [PowerSeries.coeff_one, if_neg hn, denominator, PowerSeries.coeff_mk]
    split_ifs with he
    · have hd : n / 2 = (n / 2 - 1) + 1 := by omega
      rw [hd, show (0 : ℂ) ^ 2 = 0 by norm_num, a_eval_zero_succ]
      simp
    · rfl
  · apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_derivative, map_neg, numerator, PowerSeries.coeff_mk,
      zero_pow (by decide : 2 ≠ 0), b_eval_zero, mul_one]
    have hp : (n + 1 + 1) % 2 = n % 2 := by omega
    rw [hp]
    split_ifs with ho
    · have hd : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      have hf : ((n + 1 + 1).factorial : ℂ) =
          ((n : ℂ) + 1 + 1) * (((n : ℂ) + 1) * (n.factorial : ℂ)) := by
        rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
        push_cast
        ring
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hn2 : ((n : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [hd, pow_succ, hf, Nat.cast_add, Nat.cast_one]
      field_simp <;> ring
    · simp

/-- The product rule converts the two bilinear identities into the quotient ODE. -/
private lemma quotient_equation (A s m : PowerSeries ℂ)
    (hmix : let D := PowerSeries.derivative ℂ
            A * D (D (A * s)) - 2 * D A * D (A * s) + D (D A) * (A * s) =
              -(1 + m) * A * (A * s))
    (hden : let D := PowerSeries.derivative ℂ
            A * D (D A) - (D A) ^ 2 = -m * (A * s) ^ 2)
    (U : PowerSeries ℂ) (hU : A * U = 1) :
    PowerSeries.derivative ℂ (PowerSeries.derivative ℂ s) = -(1 + m) * s + 2 * m * s ^ 3 := by
  let D := PowerSeries.derivative ℂ
  change A * D (D (A * s)) - 2 * D A * D (A * s) + D (D A) * (A * s) =
    -(1 + m) * A * (A * s) at hmix
  change A * D (D A) - (D A) ^ 2 = -m * (A * s) ^ 2 at hden
  have hp (x y : PowerSeries ℂ) : D (x * y) = x * D y + y * D x := by
    simpa only [smul_eq_mul] using D.leibniz x y
  rw [hp A s, map_add, hp A (D s), hp s (D A)] at hmix
  have h : A ^ 2 * D (D s) = A ^ 2 * (-(1 + m) * s + 2 * m * s ^ 3) := by
    linear_combination hmix - 2 * s * hden
  have hU2 : U ^ 2 * A ^ 2 = 1 := by
    rw [← mul_pow, mul_comm U A, hU, one_pow]
  calc
    D (D s) = U ^ 2 * (A ^ 2 * D (D s)) := by rw [← mul_assoc, hU2, one_mul]
    _ = U ^ 2 * (A ^ 2 * (-(1 + m) * s + 2 * m * s ^ 3)) := by rw [h]
    _ = -(1 + m) * s + 2 * m * s ^ 3 := by rw [← mul_assoc, hU2, one_mul]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_445309.main := by
  intro htrig hmix hden k
  obtain ⟨hA0, hA1⟩ := denominator_initial k
  obtain ⟨hB0, hB1⟩ := numerator_initial k
  by_cases hk : k = 0
  · subst k
    obtain ⟨ha, hb⟩ := htrig
    refine ⟨numerator 0, hB0, hB1, ?_, hA0, hA1, ?_, ?_⟩
    · simpa using hb
    · simp [ha]
    · simp [ha]
  · let A := denominator k
    let B := numerator k
    have hc : PowerSeries.constantCoeff A = 1 := by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hA0
    let U := PowerSeries.invOfUnit A (1 : ℂˣ)
    have hU : A * U = 1 := PowerSeries.mul_invOfUnit A 1 (by simpa using hc)
    let s := U * B
    have hB : B = A * s := by
      change B = A * (U * B)
      rw [← mul_assoc, hU, one_mul]
    change PowerSeries.coeff 0 B = 0 at hB0
    change PowerSeries.coeff 1 B = 1 at hB1
    rw [hB, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hc, one_mul] at hB0
    rw [hB, PowerSeries.coeff_one_mul, hA1, hc, zero_mul, mul_one, zero_add] at hB1
    have hm := hmix k hk
    have hd := hden k hk
    change A * _ - 2 * _ * _ + _ * B = -(1 + PowerSeries.C (k ^ 2)) * A * B at hm
    change A * _ - _ ^ 2 = -PowerSeries.C (k ^ 2) * B ^ 2 at hd
    have hq := quotient_equation A s (PowerSeries.C (k ^ 2))
      (by simpa only [← hB] using hm) (by simpa only [← hB] using hd) U hU
    exact ⟨s, by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hB0,
      hB1, hq, hA0, hA1, hB, hden k hk⟩

end OMA.R_mo_445309_R1

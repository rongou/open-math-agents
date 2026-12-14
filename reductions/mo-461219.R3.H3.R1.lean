import OMAReductions.R_mo_461219_R3
import Mathlib

-- Source: reductions/mo-461219.R3.lean
namespace OMA.R_mo_461219_R3_H3_R1
open Finset

private theorem geometric_identity {base exponent : ℕ} (positive : 1 ≤ base) :
    (∑ index ∈ range (exponent+1), base^index)*(base-1)+1 = base*base^exponent := by
  have equation := geom_sum_mul_add (base-1) (exponent+1)
  rw [Nat.sub_add_cancel positive,pow_succ,mul_comm (base^exponent) base] at equation
  exact equation

def H1 : Prop := ∀ c p b e : ℕ,
  0 < c → c < p → p.Prime → b.Prime → 3 ≤ b → 2 ≤ e → (e+1).Prime →
  p = ∑ i ∈ Finset.range (e+1), b^i → 2*c+(b-1) = 2*b^e →
  c*Nat.totient (2*(c*p)) ∣
    (∑ d ∈ (2*p-b).divisors, d)*(∑ d ∈ (2*(c*p)+1).divisors, d) → False

def H2 : Prop := ∀ c p b e : ℕ,
  0 < c → c < p → p.Prime → b.Prime → 3 ≤ b → 2 ≤ e → (e+1).Prime →
  p = ∑ i ∈ Finset.range (e+1), b^i → 2*c = 2*b^e+(b-1) →
  c*Nat.totient (2*(c*p)) ∣
    (∑ d ∈ (2*(c*p)-1).divisors, d)*(∑ d ∈ (2*p+b).divisors, d) →
  (2*(c*p)-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R3.H3 := by
  intro h1 h2 cofactor prime base exponent apos unbalanced primality bp q3 e2 he equal pattern condition
  have positive : 1 < cofactor*prime := by nlinarith only [Nat.mul_le_mul_right prime (show 1 ≤ cofactor by omega),primality.one_lt]
  have last := Finset.single_le_sum (f := fun index : ℕ => base^index) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show exponent < exponent+1 by omega))
  rw [← equal] at last
  have square := Nat.pow_le_pow_right bp.pos e2
  have qlt : base < prime := by nlinarith only [square,last,Nat.mul_le_mul_right base q3,bp.pos]
  have nd : ¬ base ∣ 2*prime := by
    intro divides
    rcases bp.dvd_mul.mp divides with two | other
    · have := (Nat.prime_dvd_prime_iff_eq bp Nat.prime_two).mp two; omega
    · have := (Nat.prime_dvd_prime_iff_eq bp primality).mp other; omega
  have geom := geometric_identity (exponent := exponent) (show 1 ≤ base by omega)
  rw [← equal] at geom
  have blockSum : (∑ d ∈ (base^exponent).divisors, d) = prime := by
    rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow bp,← equal]
  have splitSum (rest : ℕ) (cop : ¬ base ∣ rest) :
      (∑ d ∈ (rest*base^exponent).divisors, d) = (∑ d ∈ rest.divisors, d) * prime := by
    rw [((bp.coprime_iff_not_dvd.mpr cop).pow_left exponent).symm.sum_divisors_mul,blockSum]
  rw [show cofactor*prime*Nat.totient (2*(cofactor*prime)) =
    prime*(cofactor*Nat.totient (2*(cofactor*prime))) by ring] at condition
  rcases pattern with minus | plus
  · have sub : 2*prime-base+base=2*prime := Nat.sub_add_cancel (by omega)
    have left : 2*(cofactor*prime)-1=(2*prime-base)*base^exponent := by
      nlinarith only [congrArg (·*prime) minus,congrArg (·*base^exponent) sub,geom,Nat.sub_add_cancel (show 1 ≤ 2*(cofactor*prime) by omega)]
    have fresh : ¬ base ∣ 2*prime-base := by
      intro divides
      exact nd (sub ▸ Nat.dvd_add divides (dvd_refl base))
    rw [left, splitSum _ fresh] at condition
    exfalso
    apply h1 cofactor prime base exponent apos unbalanced primality bp q3 e2 he equal minus
    apply Nat.dvd_of_mul_dvd_mul_left primality.pos
    convert condition using 1 <;> ring
  · have right : 2*(cofactor*prime)+1=(2*prime+base)*base^exponent := by
      nlinarith only [congrArg (·*prime) plus,geom]
    have fresh : ¬ base ∣ 2*prime+base := by
      intro divides
      exact nd ((Nat.dvd_add_iff_left (dvd_refl base)).mpr divides)
    rw [right, splitSum _ fresh] at condition
    apply h2 cofactor prime base exponent apos unbalanced primality bp q3 e2 he equal plus
    apply Nat.dvd_of_mul_dvd_mul_left primality.pos
    convert condition using 1 <;> ring

end OMA.R_mo_461219_R3_H3_R1

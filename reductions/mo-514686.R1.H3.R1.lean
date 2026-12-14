import OMAReductions.R_mo_514686_R1

/-!
Eliminate the three quadratic roots for n = 3 by successive quadratic
norms. The resulting polynomial agrees with the example in John C's
MathOverflow question 514686. Its discriminant has square class 3201.
-/

namespace OMA.R_mo_514686_R1_H3_R1
open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → n.Prime → ∀ (u : ℝ), 1 < u → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
    (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
    (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n →
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree < Nat.choose (n-1) ((n-1)/2) →
      aeval (u^n) P ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → ¬ n.Prime → ∀ (u : ℝ), 1 < u → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
    (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
    (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n →
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree < Nat.choose (n-1) ((n-1)/2) →
      aeval (u^n) P ≠ 0


private lemma norm_zero (u z x A B : ℂ) (hx : x^2 - 2*u*x + z = 0)
    (h : A*x + B = 0) : A^2*z + 2*u*A*B + B^2 = 0 := by
  linear_combination A^2 * hx + (2*u*A - A*x + B) * h

private lemma eliminate (u z a b c : ℂ) (hz : IsPrimitiveRoot z 3)
    (ha : a^2 - 2*u*a + 1 = 0) (hb : b^2 - 2*u*b + z = 0)
    (hc : c^2 - 2*u*c + z^2 = 0) (hp : a*b*c = 8) :
    262144*(u^3)^2 - 15446080*u^3 + 17850625 = 0 := by
  have hz3 := hz.pow_eq_one
  have hz2 : z^2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination hz3)).resolve_left
    exact sub_ne_zero.mpr (hz.ne_one (by decide))
  have q := norm_zero u (z^2) c (a*b) (-8) hc (by linear_combination hp)
  have r : (2*u*z^2*a^2-16*u*a)*b + (64-a^2) = 0 := by
    linear_combination q - z^2*a^2*hb + a^2*hz3
  have t := norm_zero u z b _ _ hb r
  have f : a^4 - 32*u^2*a^3 - (256*u^2+128)*a^2 - 2048*u^2*a + 4096 = 0 := by
    linear_combination t - (4*u^2*a^4*z^2-64*u^2*a^3)*hz3 - 256*u^2*a^2*hz2
  let A := 8*u^3-4*u-32*u^2*(4*u^2-1)-(256*u^2+128)*2*u-2048*u^2
  let B := 1-4*u^2+64*u^3+256*u^2+128+4096
  have lin : A*a+B = 0 := by
    dsimp [A,B]
    linear_combination f - (a^2 + (2*u-32*u^2)*a + 4*u^2-1-64*u^3-256*u^2-128)*ha
  have final := norm_zero u 1 a A B ha lin
  dsimp [A,B] at final
  linear_combination final

private lemma no_rat (q : ℚ) (h : 262144*q^2 - 15446080*q + 17850625 = 0) : False := by
  have bad : IsSquare (3201 : ℚ) := by
    refine ⟨(524288*q-15446080)/262080, ?_⟩
    linear_combination (-1048576/262080^2) * h
  exact (by norm_num : ¬ IsSquare (3201 : ℚ)) bad

theorem main : H1 → H2 → OMA.R_mo_514686_R1.H3 := by
  intro primes composites n hn hn'
  by_cases h : 3 < n
  · by_cases hp : n.Prime
    · exact primes n hn h hp
    · exact composites n hn h hp
  have he : n = 3 := by obtain ⟨j,hj⟩ := hn; omega
  subst n
  intro u _ z hz w hw _ hp P hP hd hzero
  have hp' : w 0 * w 1 * w 2 = 8 := by
    simpa [Fin.prod_univ_succ, mul_assoc, show (2:ℂ)^3 = 8 by norm_num] using hp
  have eq := eliminate u z (w 0) (w 1) (w 2) hz
    (by simpa using hw 0) (by simpa using hw 1) (by simpa using hw 2) hp'
  have realEq : 262144*(u^3)^2 - 15446080*u^3 + 17850625 = 0 := by
    exact_mod_cast eq
  have hd' : P.natDegree ≤ 1 := by norm_num [Nat.choose] at hd; omega
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd'
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast] at hzero
  by_cases ha : a = 0
  · subst a
    simp at hzero
    simp [hzero] at hP
  have hra : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hu : u^3 = ((-b/a : ℚ) : ℝ) := by
    push_cast
    apply (eq_div_iff hra).mpr
    linarith
  rw [hu] at realEq
  exact no_rat (-b/a) (by exact_mod_cast realEq)

end OMA.R_mo_514686_R1_H3_R1

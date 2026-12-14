import OMAReductions.R_mo_491655_R1
import Mathlib

/-! The registered congruence from the inert moments, the quadratic lift, and the split values. -/

namespace OMA.R_mo_491655_R1_H1_R1
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

private lemma lift_moments {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h13 : p ≠ 13)
    {X Y Z : ℤ} (hX : (p : ℤ) ∣ X) (hY : ¬ (p : ℤ) ∣ Y)
    (hrel : (p : ℤ) ^ 2 ∣ 40 * (17 * Y + 15 * Z) ^ 2 +
      X * (1063 * X + 7172 * Y + 6420 * Z)) :
    (p : ℤ) ^ 2 ∣ X := by
  have pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have np : ∀ k : ℕ, 0 < k → k < 11 → ¬ (p : ℤ) ∣ k := by
    intro k hk hk' hd
    have := Int.le_of_dvd (by exact_mod_cast hk) hd
    omega
  obtain ⟨a, ha⟩ := hX
  -- p ∣ 17Y+15Z
  have hT : (p : ℤ) ∣ 17 * Y + 15 * Z := by
    have h1 : (p : ℤ) ∣ 40 * (17 * Y + 15 * Z) ^ 2 := by
      have := (dvd_pow_self (p : ℤ) two_ne_zero).trans hrel
      have h2 : (p : ℤ) ∣ X * (1063 * X + 7172 * Y + 6420 * Z) := ⟨a * (1063 * X + 7172 * Y + 6420 * Z), by rw [ha]; ring⟩
      simpa using (dvd_sub this h2)
    rcases pz.dvd_or_dvd h1 with h | h
    · exact absurd (h.trans (by norm_num : (40 : ℤ) ∣ 8 * 5)) (by
        intro hd
        rcases pz.dvd_or_dvd hd with h' | h'
        · exact np 8 (by norm_num) (by norm_num) (by exact_mod_cast h')
        · exact np 5 (by norm_num) (by norm_num) (by exact_mod_cast h'))
    · exact pz.dvd_of_dvd_pow h
  obtain ⟨b, hb⟩ := hT
  -- p ∣ a·(1063pa + 7172Y + 6420Z)
  have h3 : (p : ℤ) ∣ a * (1063 * p * a + 7172 * Y + 6420 * Z) := by
    have e : 40 * (17 * Y + 15 * Z) ^ 2 + X * (1063 * X + 7172 * Y + 6420 * Z)
        = (p : ℤ) * (40 * p * b ^ 2 + a * (1063 * p * a + 7172 * Y + 6420 * Z)) := by
      rw [hb, ha]; ring
    rw [e, pow_two] at hrel
    have := (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) hrel)
    have h4 : (p : ℤ) ∣ 40 * p * b ^ 2 := ⟨40 * b ^ 2, by ring⟩
    simpa using dvd_sub this h4
  have h5 : (p : ℤ) ∣ a * (8 * 3 * 5 * 13 * Y) := by
    have e : a * (8 * 3 * 5 * 13 * Y) = (p : ℤ) * (1063 * 15 * a * a + 6420 * a * b)
        - 15 * (a * (1063 * p * a + 7172 * Y + 6420 * Z)) := by
      have hZ : 15 * Z = p * b - 17 * Y := by linarith
      linear_combination (6420 * a) * hZ
    rw [e]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h3 _)
  have hp13 : ¬ (p : ℤ) ∣ 13 := by
    intro hd
    have h' := (Int.natCast_dvd_natCast.1 (by exact_mod_cast hd : ((p : ℕ) : ℤ) ∣ ((13 : ℕ) : ℤ)))
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).1 h' with h | h <;> omega
  have ha' : (p : ℤ) ∣ a := by
    rcases pz.dvd_or_dvd h5 with h | h
    · exact h
    · exfalso
      rcases pz.dvd_or_dvd h with h | h
      · rcases pz.dvd_or_dvd h with h | h
        · rcases pz.dvd_or_dvd h with h | h
          · rcases pz.dvd_or_dvd h with h | h
            · exact np 8 (by norm_num) (by norm_num) (by exact_mod_cast h)
            · exact np 3 (by norm_num) (by norm_num) (by exact_mod_cast h)
          · exact np 5 (by norm_num) (by norm_num) (by exact_mod_cast h)
        · exact hp13 h
      · exact hY h
  obtain ⟨c, hc⟩ := ha'
  exact ⟨c, by rw [ha, hc]; ring⟩


/-- The two initial moments at inert primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
    ((p : ℤ) ∣ ∑ n ∈ range p, OMA.S_mo_491655.a n) ∧
      (¬ (p : ℤ) ∣ ∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n)

/-- The quadratic identity controlling the lift from modulo p to modulo p squared. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
    let X := ∑ n ∈ range p, OMA.S_mo_491655.a n
    let Y := ∑ n ∈ range p, (n : ℤ) * OMA.S_mo_491655.a n
    let Z := ∑ n ∈ range p, (n : ℤ) ^ 2 * OMA.S_mo_491655.a n
    (p : ℤ) ^ 2 ∣ 40 * (17 * Y + 15 * Z) ^ 2 + X * (1063 * X + 7172 * Y + 6420 * Z)

/-- The Laurent period is the ordinary partial sum. -/
def H3 : Prop := ∀ p : ℕ,
  let xu : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xv : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yu : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yv : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let A := xu*yu+xv*yv-1
  let B := xv*yu
  let E := xu*yv
  let seq (k : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) := ∑ j ∈ range (k/2+1),
    (k.choose (2*j):LaurentPolynomial (LaurentPolynomial ℤ))*(Nat.centralBinom j:LaurentPolynomial (LaurentPolynomial ℤ))*(B*E)^j*A^(k-2*j)
  let S := ∑ k ∈ range p, (p.choose (k+1):ℤ)*(((seq k).coeff 0).coeff 0)
  S = ∑ n ∈ range p, OMA.S_mo_491655.a n

/-- The two split prime values of the ordinary partial sum. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → Odd p →
    (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) →
      (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ range p, OMA.S_mo_491655.a n ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ)^2]) ∧
    (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) →
      2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ range p, OMA.S_mo_491655.a n ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ)^2])

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491655_R1.H1 := by
  intro hMom hQuad hBridge hSplit p hp hpOdd
  dsimp only
  have hS := hBridge p
  dsimp only at hS
  rw [hS]
  refine ⟨(hSplit p hp hpOdd).1, (hSplit p hp hpOdd).2, ?_⟩
  intro hc
  rw [Int.modEq_zero_iff_dvd]
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  · have h11 : 11 ≤ p := by rcases hc with h | h | h | h <;> omega
    obtain ⟨hX, hY⟩ := hMom p hp hc
    exact lift_moments hp h11 h13 hX hY (hQuad p hp h11)

end OMA.R_mo_491655_R1_H1_R1

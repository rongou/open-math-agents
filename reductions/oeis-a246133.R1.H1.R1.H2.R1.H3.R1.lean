import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1

-- Credit: @Pampasgras

/-!
# An integer product test for the prime-power obstruction in A246133

Write F(X) = ∏ (k(p-k)+X) over 1 ≤ k ≤ (p-1)/2.
For an odd prime p ≥ 7, vanishing of the harmonic expression in the parent
forces F(p²+p⁴) ≡ F(p²) modulo p⁸. This tests the derivative F'(p²) modulo p⁴
using only multiplication and reduction. All denominators have disappeared.

The key is the correction term in the harmonic expression. Pairing k with p-k
gives p(w-p²w²) modulo p⁵, where w = 1/(k(p-k)). The factor in parentheses
is the reciprocal of k(p-k)+p² modulo p⁴. Multiplying by p³ lets us perform
the whole product calculation in ZMod (p⁸), since two increments multiply to zero.

H1 is a concrete computation for the two known Wolstenholme primes.
H2 covers any additional ones. No bound on their number is assumed.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1

open Finset OMA.R_oeis_a246133_R1_H1_R1_H2_R1

/-- Pair the two reciprocal powers before summing. The cubic term corrects the
denominator from k(p-k) to k(p-k)+p², to exactly the required precision. -/
lemma pair {R : Type*} [CommRing R] (P x y a b c : R)
    (h : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hc : 3 * c = 1)
    (hn : P ^ 8 = 0) :
    let g := a * b - P ^ 2 * (a * b) ^ 2
    P ^ 3 * ((a + P ^ 2 * c * a ^ 3) + (b + P ^ 2 * c * b ^ 3)) = P ^ 4 * g ∧
    (x * y + P ^ 2) * (1 + P ^ 4 * g) = x * y + P ^ 2 + P ^ 4 := by
  have hs : a + b = P * (a * b) := by
    linear_combination a * b * h - b * ha - a * hb
  have he : x * y * (a * b) = 1 := by rw [mul_mul_mul_comm, ha, hb, one_mul]
  have ht : a ^ 3 + b ^ 3 = (P * (a * b)) ^ 3 - 3 * (a * b) * (P * (a * b)) := by
    rw [← hs]
    ring
  dsimp only
  constructor
  · linear_combination P ^ 3 * hs + P ^ 5 * c * ht + c * (a*b)^3 * hn - P ^ 6 * (a*b)^2 * hc
  · linear_combination (P ^ 4 - P ^ 6 * (a*b)) * he - (a*b)^2 * hn

lemma lift_zero {p : ℕ} (h : p.Prime) (x : ZMod (p ^ 8))
    (hx : ZMod.castHom (show p ^ 5 ∣ p ^ 8 from pow_dvd_pow p (by decide)) (ZMod (p ^ 5)) x = 0) :
    (p : ZMod (p ^ 8)) ^ 3 * x = 0 := by
  have : NeZero (p ^ 8) := ⟨(pow_pos h.pos _).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (show p ^ 8 = p ^ 3 * p ^ 5 by ring)).trans (Nat.mul_dvd_mul_left _ hx)

/-- The two half-interval products agree modulo p⁸ if the harmonic obstruction vanishes. -/
lemma collision (p : ℕ) (hp : p.Prime) (hl : 7 ≤ p)
    (hz : ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ + (p : ZMod (p ^ 5)) ^ 2 *
      (3 : ZMod (p ^ 5))⁻¹ * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ ^ 3 = 0) :
    (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2 + p^4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2) [MOD p^8] := by
  let R := ZMod (p ^ 8)
  let P : R := p
  let a := fun k : ℕ => (k : R)⁻¹
  let u := fun k : ℕ => a k + P^2 * a 3 * a k ^ 3
  let S := Ico 1 (p / 2 + 1)
  let g := fun k : ℕ => a k * a (p-k) - P^2 * (a k * a (p-k))^2
  have cop (k : ℕ) (hk : k ∈ Ico 1 p) : k.Coprime (p ^ 8) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    exact ((Nat.coprime_of_lt_prime (by omega) h2 hp).symm).pow_right _
  have inv (k : ℕ) (hk : k ∈ Ico 1 p) : (k : R) * a k = 1 :=
    ZMod.coe_mul_inv_eq_one k (cop k hk)
  have nil : P ^ 8 = 0 := by
    change (p : ZMod (p ^ 8)) ^ 8 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have fact (k : ℕ) (hk : k ∈ S) :
      P^3 * (u k + u (p-k)) = P^4 * g k ∧
      ((k : R) * ((p-k : ℕ) : R) + P^2) * (1 + P^4 * g k) = (k : R) * ((p-k : ℕ) : R) + P^2 + P^4 := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have e : (k : R) + ((p-k : ℕ) : R) = P := by rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    exact pair P _ _ _ _ _ e (inv k (mem_Ico.mpr (by omega)))
      (inv (p-k) (mem_Ico.mpr (by omega))) (inv 3 (mem_Ico.mpr (by omega))) nil
  have zero : P^3 * ∑ k ∈ Ico 1 p, u k = 0 := by
    apply lift_zero hp
    rw [map_sum]
    rw [mul_sum, ← sum_add_distrib] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro k hk
    dsimp only [u, P, a, R]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast,
      castHom_inv_of_coprime _ _ _ _ (cop k hk),
      castHom_inv_of_coprime _ _ _ _ (cop 3 (mem_Ico.mpr (by omega)))]
    simp
  have small : P^4 * ∑ k ∈ S, g k = 0 := by
    rw [mul_sum]
    rw [sum_congr (s₂ := S) (g := fun k => P^3 * (u k + u (p-k))) rfl (fun k hk => (fact k hk).1.symm)]
    rw [← mul_sum, sum_add_distrib]
    dsimp only [S]
    have ho := hp.odd_of_ne_two (by omega)
    rw [sum_Ico_reflect u 1 (show p/2+1 ≤ p+1 by omega),
        show p+1-(p/2+1) = p/2+1 by obtain ⟨j,hj⟩ := ho; omega,
        Nat.add_sub_cancel, sum_Ico_consecutive u (by omega) (by omega)]
    exact zero
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    _ = ∏ k ∈ S, (((k * (p-k) + p^2 : ℕ) : R) * (1 + P^4 * g k)) := by
      apply prod_congr rfl
      intro k hk
      dsimp only [R]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      exact (fact k hk).2.symm
    _ = _ := by
      rw [prod_mul_distrib]
      simp_rw [show ∀ k, 1 + P^4 * g k = 1 - (-P^4) * g k from fun k => by ring]
      rw [OMA.R_oeis_a246133_R1.prod_one_sub_of_sq_zero _ (by linear_combination nil),
        neg_mul, small, neg_zero, sub_zero, mul_one]

/-- A finite certificate for the two known Wolstenholme primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p = 16843 ∨ p = 2124679 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2 + p^4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2) [MOD p^8]

/-- Open for any additional Wolstenholme primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ∣ (bernoulli (p - 3)).num →
    p ≠ 16843 → p ≠ 2124679 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2 + p^4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2) [MOD p^8]

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H1_R1_H2_R1.H3 := by
  intro f g p hp h b z
  have e := collision p hp h z
  by_cases k : p = 16843 ∨ p = 2124679
  · exact f p k e
  · exact g p hp h b (fun a => k (.inl a)) (fun a => k (.inr a)) e

end OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1

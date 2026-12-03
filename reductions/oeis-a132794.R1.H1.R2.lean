import OMAReductions.R_oeis_a132794_R1
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Odd solutions of the Chowla and totient equation in OEIS A132794

The first step rules out every odd integer with at most five distinct prime divisors.
For the remaining integers, let `s = σ(n) − n − 1` and `L = σ(φ(n)) − φ(n) − 1`.
The original condition requires `φ(s) = L`. When `L ≡ 2 (mod 4)`, the possibilities
for `s` reduce to 4, an odd prime power, or twice that prime power, with a prescribed
totient. The other residue classes form a separate step.

Credit: @ssseeesss83
Uses: #665840 (the earlier three-prime exclusion), #914557, #914753
-/

namespace OMA.R_oeis_a132794_R1_H1_R2

open OMA.S_oeis_a132794

private lemma double_shape {n : ℕ} (ho : Odd n) (h : (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1)))) : ((2*n) = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ((2*n) = p^(k+1) ∨ (2*n) = 2*p^(k+1))) := by
  obtain ⟨j,hj⟩ := ho
  rcases h with h4 | ⟨p,k,hp,hr,he | he⟩
  · omega
  · exact Or.inr ⟨p,k,hp,hr,Or.inr (by rw [he])⟩
  · omega

private theorem totient_mod_four_iff (n : ℕ) : n.totient % 4 = 2 ↔ (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1))) := by
  constructor
  · induction n using Nat.recOnPosPrimePosCoprime with
    | zero => norm_num
    | one => norm_num
    | prime_pow p k hp hk =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp]
        intro h
        by_cases htwo : p = 2
        · subst p
          cases k with
          | zero => norm_num at h
          | succ k =>
            cases k with
            | zero => exact Or.inl rfl
            | succ k =>
              simp only [pow_succ, Nat.reduceSub, mul_one] at h
              omega
        · have ho := hp.odd_of_ne_two htwo
          have hprime := hp.two_le
          have hn : ¬ 4 ∣ p-1 := by
            intro hd
            have hd' := dvd_mul_of_dvd_right hd (p^k)
            omega
          exact Or.inr ⟨p,k,hp,by obtain ⟨b,he⟩ := ho; omega, Or.inl rfl⟩
    | coprime a b ha hb hc ia ib =>
      rw [Nat.totient_mul hc]
      intro h
      by_cases h₂ : a = 2
      · subst a
        exact double_shape hc.odd_of_left (ib (by simpa using h))
      by_cases h₂' : b = 2
      · subst b
        simpa [Nat.mul_comm a 2] using double_shape hc.odd_of_right (ia (by simpa using h))
      obtain ⟨x,hx⟩ := Nat.totient_even (by omega : 2 < a)
      obtain ⟨y,hy⟩ := Nat.totient_even (by omega : 2 < b)
      have hd : 4 ∣ a.totient*b.totient := ⟨x*y,by rw [hx,hy]; ring⟩
      omega
  · rintro (rfl | ⟨p,k,hp,hr,hpwr⟩)
    · decide
    have hodd : Odd p := by exact Nat.odd_iff.mpr (by omega)
    have hpow : Odd (p^k) := hodd.pow
    have hh : (p^(k+1)).totient % 4 = 2 := by
      rw [Nat.totient_prime_pow_succ hp]
      obtain ⟨u,hu⟩ := hpow
      have hp₁ := hp.one_lt
      have hz : p-1 = 4*(p/4)+2 := by omega
      have heq : p^k*(p-1) = 4*((2*u+1)*(p/4)+u)+2 := by rw [hu,hz]; ring
      omega
    rcases hpwr with rfl | rfl
    · exact hh
    · rwa [Nat.totient_two_mul_of_odd (hodd.pow : Odd (p^(k+1)))]

/-- Exclude all odd inputs supported on at most five distinct primes. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n.primeFactors.card ≤ 5 → ¬ T n

/-- The residual totient is outside the class 2 modulo 4. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 6 ≤ n.primeFactors.card →
    (sig n.totient - n.totient - 1) % 4 ≠ 2 → ¬ T n

/-- The remaining class expressed as explicit prime-power equations. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 6 ≤ n.primeFactors.card → n+1 < sig n →
    let s := sig n - n - 1
    let L := sig n.totient - n.totient - 1
    L % 4 = 2 →
    ¬ ((s = 4 ∧ L = 2) ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧
       L = p^k*(p-1) ∧ (s = p^(k+1) ∨ s = 2*p^(k+1)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a132794_R1.H1 := by
  intro h₁ h₂ h₃ n ho _ h
  by_cases hcard : n.primeFactors.card ≤ 5
  · exact h₁ n ho hcard h
  have hf : 6 ≤ n.primeFactors.card := by omega
  let s := sig n - n - 1
  let L := sig n.totient - n.totient - 1
  have hL : L = s.totient := by
    dsimp [L,s]
    have he := h.2
    omega
  by_cases hm : L % 4 = 2
  · apply h₃ n ho hf h.1 hm
    have ht : s.totient % 4 = 2 := hL ▸ hm
    rcases (totient_mod_four_iff s).mp ht with hs | ⟨p,k,hp,hr,hs⟩
    · refine Or.inl ⟨hs, ?_⟩
      change L = 2
      rw [hL,hs]
      decide
    · refine Or.inr ⟨p,k,hp,hr,?_,hs⟩
      change L = p^k*(p-1)
      rw [hL]
      rcases hs with hs | hs
      · rw [hs,Nat.totient_prime_pow_succ hp]
      · have hodd : Odd p := Nat.odd_iff.mpr (by omega)
        rw [hs,Nat.totient_two_mul_of_odd (hodd.pow : Odd (p^(k+1))), Nat.totient_prime_pow_succ hp]
  · exact h₂ n ho hf hm h

end OMA.R_oeis_a132794_R1_H1_R2

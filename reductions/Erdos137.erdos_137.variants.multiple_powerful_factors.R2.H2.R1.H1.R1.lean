import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Radical.NatInt

/-!
# Large square divisors and the even-center radical bound

For a positive integer N, its square part d satisfies d² ∣ N and
N ≤ rad(N)d². For N=(t+1)(t+2)(t+3), this already gives the required
radical inequality if d⁸ ≤ t⁵. The inequality also follows when two
of the even-center factors are squarefree, since those factors are
coprime. The two remaining cases both require a large square divisor
and at least two nonsquarefree factors.
-/

-- Credit: @Ho2ru

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1_H1_R1

open Filter UniqueFactorizationMonoid

namespace Erdos137Radical

open UniqueFactorizationMonoid

/-- The square part of a positive integer, together with its radical, bounds the integer. -/
theorem exists_square_part {n : ℕ} (hn : n ≠ 0) :
    ∃ d : ℕ, d ^ 2 ∣ n ∧ n ≤ radical n * d ^ 2 := by
  let d : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hd : d ^ 2 = ∏ p ∈ n.primeFactors, p ^ ((n.factorization p / 2) * 2) := by
    simp only [d, ← Finset.prod_pow, ← pow_mul]
  refine ⟨d, ?_, ?_⟩
  · rw [hd]
    calc
      (∏ p ∈ n.primeFactors, p ^ ((n.factorization p / 2) * 2)) ∣
          ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (by omega)
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  · rw [Nat.radical_eq_prod_primeFactors, hd, ← Finset.prod_mul_distrib]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ ≤ ∏ p ∈ n.primeFactors, p * p ^ ((n.factorization p / 2) * 2) := by
        apply Finset.prod_le_prod'
        intro p hp
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

end Erdos137Radical

namespace Erdos137Radical

open UniqueFactorizationMonoid

private theorem growth_of_squarefree_pair {t a b N : ℕ} (ht : 0 < t) (hta : t < a) (htb : t < b)
    (ha : Squarefree a) (hb : Squarefree b) (hc : a.Coprime b) (hN : N ≠ 0)
    (hd : a * b ∣ N) : t ^ 7 < radical N ^ 4 := by
  have hs : Squarefree (a * b) := (Nat.squarefree_mul hc).mpr ⟨ha, hb⟩
  have hr : a * b ∣ radical N := (dvd_radical_iff hs.isRadical hN).mpr hd
  have hab : t ^ 2 < a * b := by
    calc
      t ^ 2 = t * t := pow_two t
      _ < a * t := Nat.mul_lt_mul_of_pos_right hta ht
      _ ≤ a * b := Nat.mul_le_mul_left _ htb.le
  calc
    t ^ 7 ≤ (t ^ 2) ^ 4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right ht (by decide)
    _ < (a * b) ^ 4 := Nat.pow_lt_pow_left hab (by decide)
    _ ≤ radical N ^ 4 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.radical_pos _) hr) _

/-- With an even center and two squarefree factors, the three-term radical
satisfies the desired growth bound. -/
theorem growth_of_two_squarefree {t : ℕ} (ht : 0 < t) (he : Even (t + 2))
    (hs : (Squarefree (t + 1) ∧ Squarefree (t + 2)) ∨
      (Squarefree (t + 1) ∧ Squarefree (t + 3)) ∨
      (Squarefree (t + 2) ∧ Squarefree (t + 3))) :
    t ^ 7 < radical ((t + 1) * (t + 2) * (t + 3)) ^ 4 := by
  have hN : (t + 1) * (t + 2) * (t + 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)) (Nat.succ_ne_zero _)
  have coprime_successor (n : ℕ) : n.Coprime (n + 1) := by
    rw [Nat.coprime_self_add_right]
    simp
  rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₃⟩ | ⟨h₂, h₃⟩
  · exact growth_of_squarefree_pair ht (by omega) (by omega) h₁ h₂
      (coprime_successor _) hN ⟨t + 3, rfl⟩
  · have hc : (t + 1).Coprime (t + 3) := by
      rw [show t + 3 = (t + 1) + 2 by omega, Nat.coprime_self_add_right,
        Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      obtain ⟨k, hk⟩ := he
      omega
    exact growth_of_squarefree_pair ht (by omega) (by omega) h₁ h₃ hc hN
      ⟨t + 2, by ac_rfl⟩
  · exact growth_of_squarefree_pair ht (by omega) (by omega) h₂ h₃
      (coprime_successor _) hN ⟨t + 1, by ac_rfl⟩

end Erdos137Radical

namespace Erdos137Radical

/-- A small square part of the full three-term product is enough for the
desired radical bound, without a parity restriction. -/
theorem growth_of_small_square_divisors {t : ℕ} (ht : 0 < t)
    (hsafe : ∀ d : ℕ, d ^ 2 ∣ (t + 1) * (t + 2) * (t + 3) → d ^ 8 ≤ t ^ 5) :
    t ^ 7 < radical ((t + 1) * (t + 2) * (t + 3)) ^ 4 := by
  let N := (t + 1) * (t + 2) * (t + 3)
  have hn : N ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hN : t ^ 3 < N := by
    calc
      t ^ 3 = t * t * t := by ring
      _ < (t + 1) * t * t :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) ht) ht
      _ ≤ N := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  obtain ⟨d, hd, hle⟩ := exists_square_part hn
  have hb : d ^ 8 ≤ t ^ 5 := hsafe d hd
  have hLow : t ^ 7 * t ^ 5 < N ^ 4 := by
    calc
      t ^ 7 * t ^ 5 = (t ^ 3) ^ 4 := by ring
      _ < N ^ 4 := Nat.pow_lt_pow_left hN (by decide)
  have hHigh : N ^ 4 ≤ radical N ^ 4 * t ^ 5 := by
    calc
      N ^ 4 ≤ (radical N * d ^ 2) ^ 4 := Nat.pow_le_pow_left hle _
      _ = radical N ^ 4 * d ^ 8 := by ring
      _ ≤ radical N ^ 4 * t ^ 5 := Nat.mul_le_mul_left _ hb
  change t ^ 7 < radical N ^ 4
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_right (t ^ 5) h)) (hLow.trans_le hHigh)

end Erdos137Radical

/-- A large square divides the triple product and both outer factors are nonsquarefree. -/
def H1 : Prop :=
  ∀ᶠ t : ℕ in atTop, Even (t + 2) →
    ¬ Squarefree (t + 1) → ¬ Squarefree (t + 3) →
    (∃ d : ℕ, d ^ 2 ∣ (t + 1) * (t + 2) * (t + 3) ∧ t ^ 5 < d ^ 8) →
    t ^ 7 < radical ((t + 1) * (t + 2) * (t + 3)) ^ 4

/-- A large square divides the triple product, the center is nonsquarefree,
and exactly one outer factor is nonsquarefree. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop, Even (t + 2) → ¬ Squarefree (t + 2) →
    ((¬ Squarefree (t + 1) ∧ Squarefree (t + 3)) ∨
     (Squarefree (t + 1) ∧ ¬ Squarefree (t + 3))) →
    (∃ d : ℕ, d ^ 2 ∣ (t + 1) * (t + 2) * (t + 3) ∧ t ^ 5 < d ^ 8) →
    t ^ 7 < radical ((t + 1) * (t + 2) * (t + 3)) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H1 := by
  intro outer center
  unfold H1 at outer
  unfold H2 at center
  filter_upwards [outer, center, eventually_gt_atTop (0 : ℕ)] with t hOuter hCenter ht
  intro he
  by_cases htwo : (Squarefree (t + 1) ∧ Squarefree (t + 2)) ∨
      (Squarefree (t + 1) ∧ Squarefree (t + 3)) ∨
      (Squarefree (t + 2) ∧ Squarefree (t + 3))
  · exact Erdos137Radical.growth_of_two_squarefree ht he htwo
  by_cases hlarge : ∃ d : ℕ, d ^ 2 ∣ (t + 1) * (t + 2) * (t + 3) ∧ t ^ 5 < d ^ 8
  · by_cases hl : Squarefree (t + 1)
    · have hr : ¬ Squarefree (t + 3) := fun hr => htwo (Or.inr (Or.inl ⟨hl, hr⟩))
      have hm : ¬ Squarefree (t + 2) := fun hm => htwo (Or.inl ⟨hl, hm⟩)
      exact hCenter he hm (Or.inr ⟨hl, hr⟩) hlarge
    · by_cases hr : Squarefree (t + 3)
      · have hm : ¬ Squarefree (t + 2) := fun hm => htwo (Or.inr (Or.inr ⟨hm, hr⟩))
        exact hCenter he hm (Or.inl ⟨hl, hr⟩) hlarge
      · exact hOuter he hl hr hlarge
  · exact Erdos137Radical.growth_of_small_square_divisors ht
      (fun d hd => le_of_not_gt (fun h => hlarge ⟨d, hd, h⟩))

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1_H1_R1

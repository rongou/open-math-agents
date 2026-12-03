import FormalConjectures.ErdosProblems.«307»
import Mathlib.Data.Nat.Squarefree

-- Reduction Erdos307.erdos_307.R2 of Erdős Problem 307
-- Credit: @perturbedmuffin

/-!
# An unordered prime-support certificate for Erdős Problem 307

For a support `S` write `N = ∏ p ∈ S, p` and `C = ∑ p ∈ S, N / p`. A solution with
products `a ≥ b` gives `C + 2N = (a+b)²` and `C - 2N = (a-b)²`. Conversely, the
square roots determine `a` and `b`, with `ab = N`, and hence determine the two
prime sets. With the usual cofactor sums `c,d`, the two squares only give the
single equation `bc + ad = a² + b²`. There can a priori be an integer defect.

`H1` is the arithmetic lemma that a single opposite-side congruence at a modulus
strictly larger than the total reciprocal mass kills this defect. `H2` asks for
one unordered support with the two squares and that single congruence at its
largest prime. The modulus is automatically large enough since each reciprocal
is at most `1/2` and the support has at most `ℓ + 1` elements. This leaves a
single support search with no search over partitions or matching rational sums.

The sum-of-squares relaxation and the integral defect are described by Bonfioli,
*On the equation n″ = n and Erdős Problem 307*, Proposition `pairform`.
-/

namespace OMA.R_Erdos307_erdos_307_R2

open BigOperators Finset

private theorem squarefree_prime_product (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree

private theorem cofactor_sum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    (∑ p ∈ (a * b).primeFactors, a * b / p) =
      b * (∑ p ∈ a.primeFactors, a / p) + a * (∑ p ∈ b.primeFactors, b / p) := by
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union hc.disjoint_primeFactors, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [mul_comm a b, Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)]
  · exact sum_congr rfl fun p hp => Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)

private theorem cofactor_sum_small {S : Finset ℕ} {N l : ℕ} (hN : 0 < N) (hl : 1 < l)
    (hS : ∀ p ∈ S, Nat.Prime p) (hmax : ∀ p ∈ S, p ≤ l) :
    (∑ p ∈ S, N / p) < l * N := by
  have hcard : S.card ≤ l + 1 := by
    simpa only [card_range] using
      card_le_card (show S ⊆ range (l + 1) from fun p hp =>
        mem_range.mpr (Nat.lt_succ_of_le (hmax p hp)))
  have hhalf : 2 * (N / 2) ≤ N := by omega
  calc
    (∑ p ∈ S, N / p) ≤ ∑ _p ∈ S, N / 2 := by
      exact sum_le_sum fun p hp => Nat.div_le_div_left (hS p hp).two_le (by decide)
    _ = S.card * (N / 2) := by simp
    _ ≤ (l + 1) * (N / 2) := Nat.mul_le_mul_right _ hcard
    _ < l * N := by
      have hleft := Nat.mul_le_mul_left (l + 1) hhalf
      have hright := Nat.mul_lt_mul_of_pos_right (show l + 1 < 2 * l by omega) hN
      nlinarith only [hleft, hright]

private theorem reciprocal_sum_eq {a : ℕ} (ha : a ≠ 0) :
    (∑ p ∈ a.primeFactors, (p : ℚ)⁻¹) = (∑ p ∈ a.primeFactors, a / p : ℕ) / (a : ℚ) := by
  apply (eq_div_iff (by exact_mod_cast ha)).mpr
  rw [sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.cast_div hd hp0, inv_mul_eq_div]

private theorem square_recovery {N C u v : ℕ} (hN : 0 < N)
    (hu : u ^ 2 = C + 2 * N) (hv : v ^ 2 + 2 * N = C) :
    let a := (u + v) / 2
    let b := (u - v) / 2
    0 < b ∧ b ≤ a ∧ a * b = N ∧ a ^ 2 + b ^ 2 = C := by
  let a := (u + v) / 2
  let b := (u - v) / 2
  change 0 < b ∧ b ≤ a ∧ a * b = N ∧ a ^ 2 + b ^ 2 = C
  have huv : v < u := by
    by_contra! h
    have hsq : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have square_mod_two (x : ℕ) : x ^ 2 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with hx | hx <;> simp [hx]
  have hsquares : u ^ 2 % 2 = v ^ 2 % 2 := by omega
  have hpar : u % 2 = v % 2 := by rwa [square_mod_two, square_mod_two] at hsquares
  have hU : a + b = u := by dsimp [a, b]; omega
  have hV : a = b + v := by dsimp [a, b]; omega
  have hdifference : u ^ 2 = v ^ 2 + 4 * (a * b) := by
    rw [← hU, hV]
    ring
  have hprod : a * b = N := by omega
  have hsum : a ^ 2 + b ^ 2 = C := by
    have h : u ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by
      rw [← hU]
      ring
    rw [hprod] at h
    omega
  exact ⟨by omega, by omega, hprod, hsum⟩

/-- A coprime pair with a cofactor identity is rigid under one sufficiently large modulus. -/
def H1 : Prop :=
  ∀ a b c d l : ℕ, a.Coprime b → 0 < b → b ≤ a → 1 < l →
    a ^ 2 + b ^ 2 < l * (a * b) → b * c + a * d = a ^ 2 + b ^ 2 →
    (l ∣ a ∧ l ∣ d ∨ l ∣ b ∧ l ∣ c) → c = b ∧ d = a

/-- Find a single prime support with two square values and an opposite-side divisibility. -/
def H2 : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∃ l ∈ S, (∀ p ∈ S, p ≤ l) ∧ ∃ u v : ℕ,
      let N := ∏ p ∈ S, p
      let C := ∑ p ∈ S, N / p
      let a := (u + v) / 2
      let b := (u - v) / 2
      u ^ 2 = C + 2 * N ∧ v ^ 2 + 2 * N = C ∧
      ((l ∣ a ∧ l ∣ ∑ p ∈ b.primeFactors, b / p) ∨
        (l ∣ b ∧ l ∣ ∑ p ∈ a.primeFactors, a / p))

theorem main : H1 → H2 → type_of% @Erdos307.erdos_307 := by
  intro h₁ h₂
  obtain ⟨S, hS, l, hlS, hmax, u, v, hu, hv, hlocal⟩ := h₂
  let N := ∏ p ∈ S, p
  let C := ∑ p ∈ S, N / p
  let a := (u + v) / 2
  let b := (u - v) / 2
  let c := ∑ p ∈ a.primeFactors, a / p
  let d := ∑ p ∈ b.primeFactors, b / p
  change u ^ 2 = C + 2 * N at hu
  change v ^ 2 + 2 * N = C at hv
  change (l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c) at hlocal
  have hN : 0 < N := Nat.pos_of_ne_zero <|
    prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
  have hl : 1 < l := (hS l hlS).one_lt
  obtain ⟨hb, hba, hab, hsum⟩ := square_recovery hN hu hv
  change 0 < b at hb
  change b ≤ a at hba
  change a * b = N at hab
  change a ^ 2 + b ^ 2 = C at hsum
  have ha : 0 < a := hb.trans_le hba
  have hnSq : Squarefree (a * b) := hab ▸ squarefree_prime_product S hS
  have hc : a.Coprime b := Nat.coprime_of_squarefree_mul hnSq
  have hset : (a * b).primeFactors = S := by
    rw [hab]
    exact Nat.primeFactors_prod hS
  have hcof : C = b * c + a * d := by
    have heq := cofactor_sum_mul ha.ne' hb.ne' hc
    rw [hset, hab] at heq
    exact heq
  have hcap : a ^ 2 + b ^ 2 < l * (a * b) := by
    rw [hab, hsum]
    exact cofactor_sum_small hN hl hS hmax
  obtain ⟨hceq, hdeq⟩ := h₁ a b c d l hc hb hba hl hcap (hcof.symm.trans hsum.symm) hlocal
  refine ⟨a.primeFactors, b.primeFactors, fun _ hp => Nat.prime_of_mem_primeFactors hp,
    fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_⟩
  have hsa : (∑ p ∈ a.primeFactors, (p : ℚ)⁻¹) = (c : ℚ) / a := reciprocal_sum_eq ha.ne'
  have hsb : (∑ p ∈ b.primeFactors, (p : ℚ)⁻¹) = (d : ℚ) / b := reciprocal_sum_eq hb.ne'
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hsa, hsb, hceq, hdeq]
  field_simp

end OMA.R_Erdos307_erdos_307_R2

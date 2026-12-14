import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2
import Mathlib

/-!
The lifting-the-exponent formula turns the desired valuation into one
plus the valuation of the exponent. Each level up to that valuation
forces a prime divisor from a new layer of the sequence 2^(3^j)+1.
Start at j=2 since 2^3+1 is a power of three.
-/
-- Source: reductions/Erdos1052.erdos_1052.R4.H1.R3.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1

private theorem lift_three {a : ℕ} (ha : Odd a) :
    ((1 : ℕ) + 2 ^ a).factorization 3 = 1 + a.factorization 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (by decide : Odd 3)
    (by decide : 3 ∣ (2 : ℕ) + 1) (by decide : ¬ 3 ∣ (2 : ℕ)) ha
  rw [one_pow, show (2 : ℕ) + 1 = 3 by rfl, padicValNat.self (by decide : 1 < 3)] at h
  rw [add_comm 1, Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_def a Nat.prime_three]
  exact h

private theorem layer {a j : ℕ} (ha : Odd a) (hj : 3 ^ j ∣ a) :
    2 ^ (3 ^ j) + 1 ∣ (2 : ℕ) ^ a + 1 := by
  obtain ⟨u, hu⟩ := hj
  have huodd : Odd u := ha.of_dvd_nat (by rw [hu]; exact dvd_mul_left _ _)
  rw [hu, pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (3 ^ j)) 1 huodd

/-- A new prime in each layer starting at the second. -/
def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ q : ℕ, q.Prime ∧ 3 < q ∧
    q ∣ 2 ^ (3 ^ j) + 1 ∧ ¬ q ∣ 2 ^ (3 ^ (j - 1)) + 1

/-- A uniform bound on how long a unitary perfect number can meet every layer. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧ ∀ q : ℕ, q.Prime → 3 < q →
      q ∣ 2 ^ (3 ^ j) + 1 → ¬ q ∣ 2 ^ (3 ^ (j - 1)) + 1 → ¬ q ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H1 := by
  rintro hnew ⟨J, hJ⟩
  refine ⟨J, ?_⟩
  intro n hn ha
  rw [lift_three ha]
  obtain ⟨j, hj, hle, hmiss⟩ := hJ n hn
  by_contra! h
  have hd : 3 ^ j ∣ n.factorization 2 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').2 (by omega)
  obtain ⟨q, hp, hq, hdiv, hfresh⟩ := hnew j hj
  apply hmiss q hp hq hdiv hfresh
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.two_dvd_of_isUnitaryPerfect hn,
      hn.2.ne'⟩
  have he : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm _ 1, ← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  apply (hp.dvd_mul.mp (hdiv.trans ((layer ha hd).trans he))).resolve_left
  intro hd2
  have := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3

/-! Removing the full power of five reduces the uniform bound to a cofactor equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1

-- Sum over unitary divisors by choosing whole prime powers independently.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n

-- Each odd prime power supplies an even factor in the product.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    n.primeFactors.card ≤ n.factorization 2 + 2

-- Bound the two-adic exponent for solutions of the residual product equation.
-- Writing n = 5^b * m removes the prime 5 from the unknown cofactor m.
def H3 : Prop :=
  ∃ A : ℕ, ∀ b m : ℕ, 0 < b → 0 < m → ¬ 5 ∣ m →
    (1 + 5 ^ b) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) =
      2 * (5 ^ b * m) → m.factorization 2 ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R11_H2_R3.H2 := by
  rintro hprod hcount ⟨A, hA⟩
  refine ⟨A + 2, ?_⟩
  intro n hn hd
  have hpos := hn.2
  have hp : Nat.Prime 5 := by decide
  let b := n.factorization 5
  let m := n / 5 ^ b
  have hb : 0 < b := hp.factorization_pos_of_dvd (by omega) hd
  have he : 5 ^ b * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 5)
  have hm : m ≠ 0 := by intro hz; simp [hz] at he; omega
  have h5 : ¬ 5 ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  have hf := Nat.factorization_mul (pow_ne_zero b (by decide : (5:ℕ) ≠ 0)) hm
  rw [he, hp.factorization_pow] at hf
  have hother (p : ℕ) (hne : p ≠ 5) : n.factorization p = m.factorization p := by
    simp [hf, Finsupp.single_eq_of_ne hne]
  have hs : n.primeFactors = insert 5 m.primeFactors := by
    rw [← he, Nat.primeFactors_mul (by positivity) hm, Nat.primeFactors_pow _ (by omega),
      hp.primeFactors, Finset.singleton_union]
  have hnot : 5 ∉ m.primeFactors := fun h => h5 (Nat.dvd_of_mem_primeFactors h)
  have hbal := hprod n hn
  have hsplit := hbal
  rw [hs, Finset.prod_insert hnot] at hsplit
  have htail : (∏ p ∈ m.primeFactors, (1 + p ^ n.factorization p)) =
      ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) := by
    apply Finset.prod_congr rfl
    intro p h
    rw [hother p (fun e => hnot (e ▸ h))]
  rw [htail] at hsplit
  have hbound := hA b m hb (Nat.pos_of_ne_zero hm) h5 (he ▸ hsplit)
  have hc := hcount n hpos hbal
  rw [hother 2 (by decide)] at hc
  omega

end OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1

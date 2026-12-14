import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1

/-! Recover the removed prime power from the cofactor deficiency and locate
its prime base in a shifted prime power of the cofactor. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ m P e : ℕ, P.Prime → P ≠ 2 → 0 < e →
    (∀ q ∈ m.primeFactors, q < P) →
    let S := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
    let d := 2 * m - S
    0 < d → S = d * P ^ e →
    2 ∈ m.primeFactors → P ∣ 1 + 2 ^ m.factorization 2 →
    2 * padicValNat 2 m < P → padicValNat 2 m ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ m P e : ℕ, P.Prime → P ≠ 2 → 0 < e →
    (∀ q ∈ m.primeFactors, q < P) →
    let S := ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)
    let d := 2 * m - S
    0 < d → S = d * P ^ e →
    (∃ q ∈ m.primeFactors, q ≠ 2 ∧ P ∣ 1 + q ^ m.factorization q) →
    2 * padicValNat 2 m < P → padicValNat 2 m ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1.H2 := by
  intro ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨max B C, ?_⟩
  intro P e k hp hodd he hk
  dsimp only
  let m := k * (1 + P ^ e)
  intro _ hsmall hsum ha
  change (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * k * P ^ e at hsum
  have hm : m ≠ 0 := Nat.mul_ne_zero hk.ne' (by omega)
  have hx : P ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcop : ¬ 2 ∣ P ^ e := fun h => hodd
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have hv : padicValNat 2 (m * P ^ e) = padicValNat 2 m := by
    rw [padicValNat.mul hm hx, padicValNat.eq_zero_of_not_dvd hcop, Nat.add_zero]
  change max (max B C) 1 < padicValNat 2 (m * P ^ e) at ha
  change P ≤ 2 * padicValNat 2 (m * P ^ e)
  rw [hv] at ha ⊢
  by_contra! hlarge
  have hd : 2 * m - (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * k := by
    rw [hsum]
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_assoc]
    simp
  have hdvd : P ∣ ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right (dvd_pow_self P he.ne') _
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => 1 + q ^ m.factorization q)).mp hdvd
  have hpos : 0 < 2 * k := by omega
  by_cases htwo : q = 2
  · subst q
    have h := hb m P e hp hodd he hsmall
    dsimp only at h
    rw [hd] at h
    have := h hpos hsum hq hdiv hlarge
    omega
  · have h := hc m P e hp hodd he hsmall
    dsimp only at h
    rw [hd] at h
    have := h hpos hsum ⟨q, hq, htwo, hdiv⟩ hlarge
    omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2

/-! Count smooth windows using bounded multiplicities of prime-pair factorizations. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H1_R1

open Finset
open scoped Classical BigOperators

/-- Count ordered pairs of large prime divisors, retaining a small cofactor.
Multiplying the counts records independent witness choices for every shift. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ B L : ℕ, k + 2 ≤ B → ∃ Y ≥ max L (B.factorial ^ (k+1)),
    let M := B.factorial ^ (k+1)
    let W := fun n : ℕ => (((range (Y+1)).product (range (Y+1))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ Y < z.1^2 ∧ Y < z.2^2 ∧
      ∃ c ≤ Y, n = z.1 * z.2 * c).card
    Y^2 ≤ A * ∑ t ∈ range (Y^2), ∏ i ∈ range (k+1), W (M*(t+1)-1-i)

/-- Up to the cubic scale a positive integer has boundedly many prime
divisors above the square root of the cutoff, hence bounded pair multiplicity. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ Y n : ℕ, 0 < n → n ≤ Y^3 →
    (((range (Y+1)).product (range (Y+1))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ Y < z.1^2 ∧ Y < z.2^2 ∧
      ∃ c ≤ Y, n = z.1 * z.2 * c).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2.H1 := by
  classical
  intro hmass hbound k
  obtain ⟨A, ha⟩ := hmass k
  obtain ⟨D, hd⟩ := hbound
  refine ⟨A * D^(k+1), ?_⟩
  intro B L hB
  let M := B.factorial ^ (k+1)
  obtain ⟨Y, hY, hsum⟩ := ha B L hB
  let pairs := fun n : ℕ => ((range (Y+1)).product (range (Y+1))).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ Y < z.1^2 ∧ Y < z.2^2 ∧
    ∃ c ≤ Y, n = z.1 * z.2 * c
  let n := fun t i : ℕ => M*(t+1)-1-i
  let good := fun t : ℕ => ∀ i ≤ k, ∀ p ∈ (n t i).primeFactors, p ≤ Y
  refine ⟨Y, (le_max_left ..).trans hY, ?_⟩
  have hM : M ≤ Y := (le_max_right ..).trans hY
  have hBk : k+2 ≤ M := hB.trans ((Nat.self_le_factorial B).trans
    (Nat.le_pow (by omega : 0 < k+1)))
  have hlocal (t) (ht : t ∈ range (Y^2)) :
      (∏ i ∈ range (k+1), (pairs (n t i)).card) ≤ if good t then D^(k+1) else 0 := by
    split_ifs with hg
    · calc
        _ ≤ ∏ _i ∈ range (k+1), D := by
          apply prod_le_prod'
          intro i hi
          apply hd
          · have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
            simp only [mem_range] at hi
            dsimp [n]
            omega
          · have ht' := mem_range.mp ht
            calc
              n t i ≤ M*(t+1) := by dsimp [n]; omega
              _ ≤ Y*(Y^2) := Nat.mul_le_mul hM (by omega)
              _ = Y^3 := by ring
        _ = _ := by simp
    · dsimp only [good] at hg
      push Not at hg
      obtain ⟨i, hi, p, hp, hlarge⟩ := hg
      have he : pairs (n t i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz, ha, hb, _, _, c, hc, heq⟩ := mem_filter.mp hz
        obtain ⟨hz₁, hz₂⟩ := mem_product.mp hz
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hdiv := Nat.dvd_of_mem_primeFactors hp
        rw [heq] at hdiv
        rcases hprime.dvd_mul.mp hdiv with hab | h
        · rcases hprime.dvd_mul.mp hab with h | h
          · have := (Nat.le_of_dvd ha.pos h).trans_lt (mem_range.mp hz₁)
            omega
          · have := (Nat.le_of_dvd hb.pos h).trans_lt (mem_range.mp hz₂)
            omega
        · have hn := (Nat.mem_primeFactors.mp hp).2.2
          have hcpos : 0 < c := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at heq; contradiction
          exact (not_lt_of_ge ((Nat.le_of_dvd hcpos h).trans hc)) hlarge
      rw [prod_eq_zero (mem_range.mpr (by omega : i < k+1)) (by rw [he]; rfl)]
  have htotal := sum_le_sum hlocal
  rw [← sum_filter] at htotal
  simp only [sum_const, smul_eq_mul] at htotal
  have hcard : ((range (Y^2)).filter good).card =
      ((range (Y^2)).filter fun t => ∀ i ≤ k, ∀ p ∈
        (B.factorial ^ (k+1) * (t+1)-1-i).primeFactors, p ≤ Y).card := by
    apply congrArg Finset.card
    ext t
    simp only [mem_filter, good, n, M]
  rw [hcard] at htotal
  exact hsum.trans ((Nat.mul_le_mul_left A htotal).trans_eq (by
    ac_rfl))

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H1_R1

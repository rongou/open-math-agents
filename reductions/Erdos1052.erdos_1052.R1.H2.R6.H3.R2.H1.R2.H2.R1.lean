import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2

/-! A prime divisor of the two-component transfers divisibility of the exponent
to a congruence on a prime factor of the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1

/-- A primitive divisor at index 2a detects a in the residue field size. -/
def H1 : Prop :=
  ∀ a : ℕ, 3 < a → ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a + 1 ∧ a ∣ r - 1

/-- For each p, the odd prime factors of unitary perfect numbers occupy
only bounded depths in the congruence classes 1 modulo powers of p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ E : ℕ, ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    r.Prime → r ∣ n → (r - 1).factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2.H2 := by
  intro hprim hbound p hp
  obtain ⟨E, hE⟩ := hbound p hp
  refine ⟨max ((Finset.range 4).sup (fun d : ℕ => d.factorization p)) E, ?_⟩
  intro n q b k hn hq _ _ hqb ha _
  let a := padicValNat 2 n
  have hba : b ∣ a := by
    change b ∣ padicValNat 2 n
    rw [ha]
    exact dvd_mul_left b _
  have hb : b ≠ 0 := fun h => hqb (h ▸ dvd_zero q)
  have hapos : 0 < a := by
    change 0 < padicValNat 2 n
    rw [ha]
    exact Nat.mul_pos (pow_pos hq.pos _) (Nat.pos_of_ne_zero hb)
  by_cases hsmall : a ≤ 3
  · have hle := Nat.le_of_dvd hapos hba
    exact (Finset.le_sup (f := fun d : ℕ => d.factorization p)
      (Finset.mem_range.mpr (by omega : b < 4))).trans (le_max_left _ _)
  obtain ⟨r, hr, hplus, horder⟩ := hprim a (by omega)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat hapos, hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun s => 1 + s ^ n.factorization s) htwo
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hprod
  have hrn : r ∣ n := (hr.dvd_mul.mp (hplus.trans hprod)).resolve_left (by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
    subst r
    norm_num at horder
    omega)
  have hle := (Nat.factorization_le_iff_dvd hb (by have := hr.two_le; omega : r - 1 ≠ 0)).mpr
    (hba.trans horder)
  exact (hle p).trans ((hE n r hn hr hrn).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1

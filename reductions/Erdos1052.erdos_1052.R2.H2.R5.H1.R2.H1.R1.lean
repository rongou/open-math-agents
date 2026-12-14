import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2

/-! Prime orders of negative two on the core and squarefree factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R1

/- A prime divisor of the cyclotomic quotient (2^p+1)/3 witnesses
the prime order p. The exceptional exponent three is handled separately. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p + 1 ∧
    orderOf (-2 : ZMod q) = p

/- Only prime-valued orders on the squarefree part need to be bounded.
Orders at divisors of the fixed core belong to a finite set already. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      Odd a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
        (orderOf (-2 : ZMod q)).Prime → orderOf (-2 : ZMod q) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2.H1 := by
  classical
  intro witness localBound c hc powerful
  obtain ⟨K, hK⟩ := localBound c hc powerful
  refine ⟨max 3 (max K (c.primeFactors.sup fun q => orderOf (-2 : ZMod q))), ?_⟩
  intro a S b u ha hcard hsub hpr E ho p hp _ _
  by_cases hsmall : p ≤ 3
  · exact hsmall.trans (le_max_left ..)
  have prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q, hq, hd, horder⟩ := witness p prime (by omega)
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
  have hom := ho.of_dvd_nat (show m ∣ a by rw [hm]; exact dvd_mul_left ..)
  have hs : q ∣ 2 ^ a + 1 := by
    rw [hm, pow_mul]
    exact hd.trans (by simpa using hom.nat_add_dvd_pow_add_pow (2 ^ p) 1)
  have hn : ¬ q ∣ 2 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    subst q
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ho.pos.ne'
    omega
  have hu : q ∣ u := hs.trans (FixedCoreBudget.seed_dvd_u (a := a) ho.pos hc)
  have he := dvd_mul_of_dvd_left hu (∏ r ∈ S, (1 + r))
  rw [E] at he
  apply le_trans _ (le_max_right 3 _)
  rcases hq.dvd_mul.mp he with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (hn h).elim
    rcases hq.dvd_mul.mp h with h | h
    · exact (hn (hq.dvd_of_dvd_pow h)).elim
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, h, hc.pos.ne'⟩
    rw [← horder]
    exact (Finset.le_sup (f := fun r => orderOf (-2 : ZMod r)) hmem).trans (le_max_right ..)
  · obtain ⟨r, hr, hdvd⟩ := (hq.prime.dvd_finsetProd_iff id).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).mp hdvd
    have hbound := hK a S ha hcard hsub hpr E ho q (eq ▸ hr) hs (horder ▸ prime)
    rw [horder] at hbound
    exact hbound.trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R1

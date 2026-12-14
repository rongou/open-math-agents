import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t : ℕ) (U : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ U ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ U ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        U.card + 2 ≤ a + 1 - k₀ ∧
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) = r ∧
          (1 + d) * t * (∏ p ∈ U, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ U, p}.Finite

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t : ℕ) (U : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ U ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ U ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        U.card + 3 ≤ a + 1 - k₀ ∧
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ∃ s z : ℕ, s.Prime ∧ s ∉ U ∧ s ≠ d ∧ s ≠ r ∧
          ordCompl[q] (2 ^ a + 1) = r * (s * z) ∧ z ∣ ∏ p ∈ U, p ∧
          z * (1 + d) * t * (1 + s) * (∏ p ∈ U, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ U, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
    du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, c, ec, hdiv, he⟩
  by_cases h : c = 1
  · subst c
    exact Or.inl ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
      du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, by simpa using ec, by simpa using he⟩
  obtain ⟨s, sp, sc⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨p, hp, hdvd⟩ := (sp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp (sc.trans hdiv)
  have hsp : s = p := ((Nat.dvd_prime (hall p hp).1).mp hdvd).resolve_left sp.ne_one
  subst p
  obtain ⟨z, rfl⟩ := sc
  let V := U.erase s
  have eP : (∏ p ∈ U, p) = s * ∏ p ∈ V, p :=
    (Finset.mul_prod_erase U (fun p : ℕ => p) hp).symm
  have eS : (∏ p ∈ U, (1 + p)) = (1 + s) * ∏ p ∈ V, (1 + p) :=
    (Finset.mul_prod_erase U (fun p : ℕ => 1 + p) hp).symm
  rw [eP] at hdiv
  rw [eP, eS] at he
  right
  refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, V, dp, dn, dq,
    fun hh => du (Finset.mem_of_mem_erase hh), rp, rn, rq, rs,
    fun hh => ru (Finset.mem_of_mem_erase hh), dr, ht, hshift, ?_,
    fun p hh => hall p (Finset.mem_of_mem_erase hh), s, z, sp, Finset.notMem_erase _ _,
    fun hh => du (hh ▸ hp), fun hh => ru (hh ▸ hp), ec,
    Nat.dvd_of_mul_dvd_mul_left sp.pos hdiv, ?_⟩
  · have := Finset.card_erase_add_one hp
    dsimp [V]
    omega
  · apply Nat.eq_of_mul_eq_mul_left sp.pos
    convert he using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (U : Finset ℕ) (z : ℕ), (∀ p ∈ U, p.Prime) → z ∣ ∏ p ∈ U, p →
    ∃ V W : Finset ℕ, Disjoint V W ∧ U = V ∪ W ∧ z = ∏ p ∈ V, p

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
        ∃ (s : ℕ) (V W : Finset ℕ), s.Prime ∧ s ∉ U ∧ s ≠ d ∧ s ≠ r ∧
          Disjoint V W ∧ U = V ∪ W ∧
          ordCompl[q] (2 ^ a + 1) = r * (s * ∏ p ∈ V, p) ∧
          (1 + r + t) * (1 + s) * (∏ p ∈ U, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ W, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro split finite q k v j b hq hn hk hv hj hw hb hd hf
  apply (finite q k v j b hq hn hk hv hj hw hb hd hf).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
    du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, s, z, sp, su, sd, sr, ec, hdvd, he⟩
  obtain ⟨V, W, hdis, hU, hz⟩ := split U z (fun p hp => (hall p hp).1) hdvd
  refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
    du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, s, V, W, sp, su, sd, sr,
    hdis, hU, hz ▸ ec, ?_⟩
  have hp : 0 < z := by
    rw [hz]
    apply Finset.prod_pos
    intro p hp
    exact (hall p (hU ▸ Finset.mem_union_left W hp)).1.pos
  have hprod : (∏ p ∈ U, p) = z * ∏ p ∈ W, p := by
    rw [hU, Finset.prod_union hdis, hz]
  rw [hprod] at he
  have hdt : 1 + r + t = (1 + d) * t := by rw [ht]; ring
  rw [hdt]
  apply Nat.eq_of_mul_eq_mul_left hp
  convert he using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

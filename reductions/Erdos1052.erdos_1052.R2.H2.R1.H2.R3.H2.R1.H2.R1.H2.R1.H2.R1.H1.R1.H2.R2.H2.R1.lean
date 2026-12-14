import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (A B n : ℕ) (W : Finset ℕ), (∀ p ∈ W, p.Prime ∧ p ≠ 2) →
    A * B = 2 ^ n * ∏ p ∈ W, p →
    ∃ (b c : ℕ) (X Y : Finset ℕ), b + c = n ∧ Disjoint X Y ∧ W = X ∪ Y ∧
      A = 2 ^ b * ∏ p ∈ X, p ∧ B = 2 ^ c * ∏ p ∈ Y, p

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
          ∃ (g b c : ℕ) (X Y : Finset ℕ),
            1 + d = q ^ j' * g ∧ b + c = a + 1 - k₀ ∧
            Disjoint X Y ∧ W = X ∪ Y ∧
            1 + s = 2 ^ b * ∏ p ∈ X, p ∧
            g * t * (∏ p ∈ U, (1 + p)) = 2 ^ c * ∏ p ∈ Y, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro split fin q k v j a₀ hq hn hk hv hj hw ha hd hf
  apply (fin q k v j a₀ hq hn hk hv hj hw ha hd hf).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
    du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, s, V, W, sp, su, sd, sr,
    hdis, hU, he, hbal⟩
  obtain ⟨g, hg⟩ := dvd_trans (dvd_mul_left (q ^ j) 2) hshift
  have hdt : 1 + r + t = (1 + d) * t := by rw [ht]; ring
  rw [hdt, hg] at hbal
  have hcancel : (1 + s) * (g * t * ∏ p ∈ U, (1 + p)) =
      2 ^ (a₀ * m + 1 - k) * ∏ p ∈ W, p := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos j)
    convert hbal using 1 <;> ring
  obtain ⟨b, c, X, Y, hbc, hxy, hwxy, hs, hrest⟩ := split _ _ _ W (by
    intro p hp
    have h := hall p (hU ▸ Finset.mem_union_right V hp)
    exact ⟨h.1, h.2.1⟩) hcancel
  exact ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq,
    du, rp, rn, rq, rs, ru, dr, ht, hshift, hc, hall, s, V, W, sp, su, sd, sr,
    hdis, hU, he, g, b, c, X, Y, hg, hbc, hxy, hwxy, hs, hrest⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

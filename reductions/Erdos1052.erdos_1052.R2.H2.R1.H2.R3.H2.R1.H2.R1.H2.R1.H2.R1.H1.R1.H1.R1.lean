import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Intermediate odd powers yield a divisor chain below a prime cofactor.
def H1 : Prop :=
  ∀ x B r m : ℕ, 2 ≤ x → 3 ≤ m → Odd m → B ∣ x + 1 →
    B * r = x ^ m + 1 → r.Prime → B = x + 1 ∧ m.Prime

-- Bound prime indices of the alternating geometric quotient subject to balance.
def H2 : Prop :=
  ∀ q k v j b : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → 1 ≤ v → 1 ≤ j →
    2 ^ (k - 1) < q ^ (v + j) → 1 ≤ b → q ^ v = 2 ^ b + 1 →
    ∃ M : ℕ, ∀ m : ℕ, m.Prime → 3 ≤ m → m ≠ q →
      let a := b * m
      let r := (2 ^ a + 1) / (2 ^ b + 1)
      k ≤ a → 5 ≤ a → r.Prime → ¬ q ∣ 1 + r →
      ∀ (d : ℕ) (U : Finset ℕ), d.Prime → d < r → d ∣ 1 + r →
        2 * q ^ j ∣ 1 + d → d ∉ U → r ∉ U →
        U.card + 2 ≤ a + 1 - k →
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) →
        (1 + d) * ((1 + r) / d) * (∏ p ∈ U, (1 + p)) =
          2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ U, p → m ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro chain bound q k v j b hq hn hk hv hj hw hb hd hf
  by_cases hbase : q ^ v = 2 ^ b + 1
  · obtain ⟨M, hM⟩ := bound q k v j b hq hn hk hv hj hw hb hbase
    apply (Set.finite_Iic M).subset
    rintro m ⟨hm, ho, hqm, _, hka, h5, hval, _, _, d, r, t, U, dp, _, _, du,
      rp, _, _, rs, ru, dr, ht, hs, hc, hall, hr, he⟩
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (2 ^ (b*m) + 1) q
    rw [hr, hval] at eqn
    have hpow : q ^ v * r = (2 ^ b) ^ m + 1 := by simpa [pow_mul] using eqn
    have hp := (chain (2^b) _ _ m (by exact Nat.le_self_pow (by omega) _) hm ho
      (hbase ▸ dvd_refl _) hpow rp).2
    rw [hbase] at eqn
    have hrdiv : (2 ^ (b*m) + 1) / (2 ^ b + 1) = r := by
      rw [← eqn, Nat.mul_div_cancel_left _ (by positivity)]
    have h := hM m hp hm (fun e => hqm (e ▸ dvd_refl _))
    dsimp only at h
    rw [hrdiv] at h
    apply h hka h5 rp rs d U dp dr ⟨t, ht⟩ hs du ru hc hall
    simpa only [ht, Nat.mul_div_cancel_left _ dp.pos] using he
  · apply (Set.finite_empty).subset
    rintro m ⟨hm, ho, _, _, _, _, hval, _, _, d, r, t, U, _, _, _, _, rp,
      _, _, _, _, _, _, _, _, _, hr, _⟩
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (2 ^ (b*m) + 1) q
    rw [hr, hval] at eqn
    have hpow : q ^ v * r = (2 ^ b) ^ m + 1 := by simpa [pow_mul] using eqn
    have div : q ^ v ∣ 2 ^ b + 1 := hf ▸ Nat.ordProj_dvd _ _
    exact (hbase (chain _ _ _ _ (Nat.le_self_pow (by omega) _) hm ho div hpow rp).1).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

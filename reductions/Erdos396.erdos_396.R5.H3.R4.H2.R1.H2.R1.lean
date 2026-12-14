import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4_H2_R1

namespace OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1_H2_R1

-- Simultaneous square-root smoothness along arbitrarily long progression segments.
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, 3 ≤ B → k < B →
    ∀ u L : ℕ, 2 ≤ u → ∃ Y ≥ L, let T := Y ^ (u + 2)
      ∃ S : Finset ℕ, T < d * S.card ∧
        ∀ t, t ∈ S ↔ t < T ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          p ∣ n - i → p ^ 2 ≤ 2 * n

-- On square-root smooth tuples, the medium-prime carry conditions retain
-- a positive proportion, uniformly in the fixed progression and exponent.
def H2 : Prop :=
  ∀ k : ℕ, ∃ e : ℕ, 0 < e ∧ ∀ B : ℕ, 3 ≤ B → k < B →
    ∀ u : ℕ, 2 ≤ u → ∃ L : ℕ, ∀ Y ≥ L, let T := Y ^ (u + 2)
      ∀ S : Finset ℕ,
        (∀ t, t ∈ S ↔ t < T ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime →
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          p ∣ n - i → p ^ 2 ≤ 2 * n) →
        ∃ G : Finset ℕ, G ⊆ S ∧ S.card ≤ e * G.card ∧
          ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Y < p →
            let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
            p ∣ n - i → p ^ 2 ≤ 2 * n → ∃ a : ℕ, p ^ a ≤ 2 * (n % (p ^ a))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1.H2 := by
  intro smooth retain k
  obtain ⟨d, hd, hs⟩ := smooth k
  obtain ⟨e, he, hr⟩ := retain k
  let c := d * e
  have hc : 0 < c := Nat.mul_pos hd he
  refine ⟨c, hc, ?_⟩
  intro B hB hk u hu
  let N := 64 * c ^ 2 * (k + 1) ^ 2 * B.factorial ^ ((k + 1) ^ 2) + 16 * c * (k + 1)
  obtain ⟨L, hL⟩ := hr B hB hk u hu
  obtain ⟨Y, hY, S, hcard, hsm⟩ := hs B hB hk u (max L (N + 1)) hu
  let T := Y ^ (u + 2)
  have hYT : Y ≤ T := Nat.le_pow (by omega)
  have hlarge : N + 1 ≤ T := (le_max_right L _).trans (hY.trans hYT)
  obtain ⟨G, hG, hcount, hcarry⟩ := hL Y ((le_max_left _ _).trans hY) S hsm
  have hsub : G ⊆ Finset.range T := fun t ht => Finset.mem_range.mpr ((hsm t).1 (hG ht)).1
  have hgood : T / c < G.card := by
    apply (Nat.div_lt_iff_lt_mul hc).2
    calc
      T < d * S.card := hcard
      _ ≤ d * (e * G.card) := Nat.mul_le_mul_left _ hcount
      _ = G.card * c := by dsimp [c]; ac_rfl
  refine ⟨T, Y, by omega, le_rfl, by change N ≤ T; omega, Finset.range T \ G, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  · intro t ht i hi p hp hYp
    dsimp only
    intro hdiv hnocarry
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, fun hg => ?_⟩
    obtain ⟨a, ha⟩ := hcarry t hg i hi p hp hYp hdiv (((hsm t).1 (hG hg)).2 i hi p hp hdiv)
    exact (Nat.not_lt_of_ge ha) (hnocarry a)

end OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1_H2_R1

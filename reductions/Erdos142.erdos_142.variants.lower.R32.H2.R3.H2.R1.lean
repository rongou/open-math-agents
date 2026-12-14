import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1

open Real Filter

/-- Quantitative cyclic progression bound at prime moduli. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ q : ℕ in atTop,
    q.Prime → ∀ B : Finset (ZMod q),
      (q : ℝ) / log (q : ℝ) ^ (1 + e) < B.card →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ B

/-- Embed the vertices in a prime cyclic interval with room to rectify every
modular progression. Halving the exponent gain absorbs the bounded dilation. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ k Q : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), F.biUnion id ⊆ Finset.Icc 1 N →
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) →
      (F : Set (Finset ℕ)).Pairwise Disjoint →
      (N : ℝ) / log (N : ℝ) ^ (1 + e / 2) < 4 * (F.card : ℝ) →
      ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧
        ∃ B : Finset (ZMod q), (q : ℝ) / log (q : ℝ) ^ (1 + e) < B.card ∧
          ∀ a d : ZMod q, d ≠ 0 → (∀ i : ℕ, i < k → a + i * d ∈ B) →
            ∃ P : Set ℕ, P ⊆ (F.biUnion id : Set ℕ) ∧ P.IsAPOfLength k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3.H2 := by
  intro cyclic embed
  obtain ⟨e, he, bound⟩ := cyclic
  refine ⟨e / 2, by linarith, ?_⟩
  intro k hk hdiv
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (bound k hk hdiv)
  filter_upwards [embed e he k Q hk] with N hN
  intro F hsub htrip hdisj hcard
  obtain ⟨q, hq, prime, B, hB, liftAP⟩ := hN F hsub htrip hdisj hcard
  obtain ⟨a, d, hd, hm⟩ := hQ q hq prime B hB
  exact liftAP a d hd hm

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1

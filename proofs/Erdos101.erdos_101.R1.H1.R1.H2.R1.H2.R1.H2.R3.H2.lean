import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3
/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H2.{R2, R3} H1 and H2
-/
namespace ScratchR1H1R1H2R1H2
open EuclideanGeometry MvPolynomial
open scoped Classical
theorem r3_h2 :
    ∀ m : ℕ, ∀ W : Finset (ℝ² × ℝ²), 4 * m ≤ W.card →
      (∀ v ∈ W, v.1 ≠ v.2) →
      ∃ W' ⊆ W, W'.card = m ∧ Disjoint (W'.image Prod.fst) (W'.image Prod.snd) := by
  intro m W hm hne
  let V := W.image Prod.fst ∪ W.image Prod.snd
  let good : (V → Fin 2) → Finset (ℝ² × ℝ²) := fun c =>
    W.filter (fun v => ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)
  have hsingle : ∀ v ∈ W,
      4 * (Finset.univ.filter (fun c : V → Fin 2 =>
        ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card =
      Fintype.card (V → Fin 2) := by
    intro v hv
    have hv1 : v.1 ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hv)
    have hv2 : v.2 ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hv)
    let a : V := ⟨v.1, hv1⟩
    let b : V := ⟨v.2, hv2⟩
    have hab : a ≠ b := fun h => hne v hv (congrArg Subtype.val h)
    let S0 := Finset.univ.filter (fun c : V → Fin 2 =>
      ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)
    let g : (Fin 2 × Fin 2) × S0 → (V → Fin 2) := fun ⟨⟨k1, k2⟩, ⟨c, _⟩⟩ x =>
      if x = a then k1 else if x = b then k2 else c x
    have hbij : Function.Bijective g := by
      constructor
      · rintro ⟨⟨k1, k2⟩, ⟨c1, hc1⟩⟩ ⟨⟨j1, j2⟩, ⟨c2, hc2⟩⟩ hEq
        have hk1 : k1 = j1 := by
          have := congrFun hEq a
          simpa [g] using this
        have hk2 : k2 = j2 := by
          have := congrFun hEq b
          simpa [g, hab.symm] using this
        have hc : c1 = c2 := by
          funext x
          by_cases hxa : x = a
          · subst hxa
            obtain ⟨_, _, ha1, _⟩ := (Finset.mem_filter.mp hc1).2
            obtain ⟨_, _, ha2, _⟩ := (Finset.mem_filter.mp hc2).2
            exact ha1.trans ha2.symm
          · by_cases hxb : x = b
            · subst hxb
              obtain ⟨_, _, _, hb1⟩ := (Finset.mem_filter.mp hc1).2
              obtain ⟨_, _, _, hb2⟩ := (Finset.mem_filter.mp hc2).2
              exact hb1.trans hb2.symm
            · have := congrFun hEq x
              simpa [g, hxa, hxb] using this
        subst hk1; subst hk2; subst hc; rfl
      · intro c
        let c0 : V → Fin 2 := fun x => if x = a then 0 else if x = b then 1 else c x
        have hc0 : c0 ∈ S0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2, ?_, ?_⟩
          · simp [c0, a]
          · simp [c0, b, hab.symm]
        refine ⟨⟨⟨c a, c b⟩, ⟨c0, hc0⟩⟩, ?_⟩
        funext x
        by_cases hxa : x = a
        · simp [g, hxa]
        · by_cases hxb : x = b
          · simp [g, hxb, hab.symm]
          · simp [g, c0, hxa, hxb]
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
    have h4 : 2 * 2 * S0.card = 4 * S0.card := by ring
    rw [h4] at hcard
    exact hcard
  have hsum : 4 * ∑ c : V → Fin 2, (good c).card = W.card * Fintype.card (V → Fin 2) := by
    have hswap : ∑ c : V → Fin 2, (good c).card =
        ∑ v ∈ W, (Finset.univ.filter (fun c : V → Fin 2 =>
          ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card := by
      simp_rw [good, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc ∑ v ∈ W, 4 * (Finset.univ.filter (fun c : V → Fin 2 =>
            ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card
        = ∑ _v ∈ W, Fintype.card (V → Fin 2) := Finset.sum_congr rfl hsingle
      _ = W.card * Fintype.card (V → Fin 2) := by simp
  have hex : ∃ c : V → Fin 2, W.card ≤ 4 * (good c).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : V → Fin 2, 4 * (good c).card < ∑ _c : V → Fin 2, W.card := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hall c
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex
  have hm_good : m ≤ (good c).card := by omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hm_good
  refine ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨v1, hv1W', rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨v2, hv2W', hv2eq⟩ := Finset.mem_image.mp hx2
  obtain ⟨_, h1a, _, hc1, _⟩ := Finset.mem_filter.mp (hW'sub hv1W')
  obtain ⟨_, _, h2b, _, hc2⟩ := Finset.mem_filter.mp (hW'sub hv2W')
  have hsub : (⟨v1.1, h1a⟩ : V) = ⟨v2.2, h2b⟩ := Subtype.ext hv2eq.symm
  rw [hsub] at hc1
  rw [hc1] at hc2
  exact absurd hc2 (by decide)
end ScratchR1H1R1H2R1H2
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2 := ScratchR1H1R1H2R1H2.r3_h2
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

-- Each incidence may choose its own witnesses from bounded vertex lists.
def H1 : Prop :=
  ∀ ρ' δ : ℝ, 0 < ρ' → 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T' : Finset (V × V × V), ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) →
        (T' : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T',
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
        ∃ U ⊆ T', η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∃ A : V → Finset ℝ, (∀ v, (A v).card ≤ k) ∧
            ∀ e ∈ U, ∃ x ∈ A e.1, ∃ y ∈ A e.2.1, ∃ z ∈ A e.2.2,
              ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
                z-x = Real.log |1-t| ∧ z-y = Real.log |t|

-- Independent uniform choices satisfy each witnessed triple with probability
-- at least the reciprocal cube of the padded list size.
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ) (A : ι → Finset ℝ),
    (∀ v, (A v).card ≤ k) → ∀ (U : Finset (ι × ι × ι))
      (P : (ι × ι × ι) → ℝ → ℝ → ℝ → Prop),
      (∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
      (∀ e ∈ U, ∃ x ∈ A e.1, ∃ y ∈ A e.2.1, ∃ z ∈ A e.2.2, P e x y z) →
      ∃ p : ι → ℝ, ∃ S ⊆ U, (U.card : ℝ) / ((k : ℝ)+1)^3 ≤ S.card ∧
        ∀ e ∈ S, P e (p e.1) (p e.2.1) (p e.2.2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3.H1 := by
  classical
  intro lists round ρ δ hρ hδ
  obtain ⟨k, η, hη, N, extract⟩ := lists ρ δ hρ hδ
  refine ⟨η / ((k : ℝ)+1)^3, by positivity, N, ?_⟩
  intro V hn hv X Y Z hx hy hz hxy hxz hyz T hc hi hp hd
  obtain ⟨U, hu, hcU, A, hk, hw⟩ :=
    extract V hn hv X Y Z hx hy hz hxy hxz hyz T hc hi hp hd
  have distinct : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 := by
    intro e he
    obtain ⟨ha,hb,hd',_⟩ := hp e (hu he)
    exact ⟨fun h => Finset.disjoint_left.mp hxy ha (h.symm ▸ hb),
      fun h => Finset.disjoint_left.mp hxz ha (h.symm ▸ hd'),
      fun h => Finset.disjoint_left.mp hyz hb (h.symm ▸ hd')⟩
  obtain ⟨p,S,hs,hcount,good⟩ := round V k A hk U
    (fun e x y z => ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
      z-x = Real.log |1-t| ∧ z-y = Real.log |t|) distinct hw
  refine ⟨S, hs.trans hu, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hcU (by positivity)).trans hcount
  · let L : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v : V, p v • LinearMap.proj v
    have single (v : V) : L (Pi.single v 1) = p v := by
      simp [L, LinearMap.sum_apply, Pi.single_apply]
    let W := (L.comp (LinearMap.fst ℝ (V → ℝ) ℝ) - LinearMap.snd ℝ (V → ℝ) ℝ).ker
    refine ⟨W, ?_, ?_⟩
    · simp [W, LinearMap.mem_ker]
    · intro e he t ht
      obtain ⟨a,b⟩ := good e he t ht
      simp [W, LinearMap.mem_ker, single, a, b]

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3_H1_R1

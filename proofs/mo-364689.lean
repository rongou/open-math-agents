import OMAStatements.S_mo_364689

open OMA.S_mo_364689

namespace OMA.P_mo_364689

theorem key {G : Type*} [Group G] (c x y : G) (h1 : Commute c x) :
    Commute (c * y⁻¹) (x * y) ↔ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
  have h1' : c * x⁻¹ = x⁻¹ * c := (h1.inv_right).eq
  constructor
  · intro h2
    have h2' : c * y⁻¹ * (x * y) = x * y * (c * y⁻¹) := h2.eq
    calc c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹
        = (c * x⁻¹) * (y⁻¹ * x * y ^ 2) * c⁻¹ := by group
      _ = (x⁻¹ * c) * (y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [h1']
      _ = x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ := by simp only [pow_two]; group
      _ = x⁻¹ * (x * y * (c * y⁻¹)) * y * c⁻¹ := by rw [h2']
      _ = y := by group
  · intro h3
    have h4 : x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ = y := by
      calc x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹
          = (x⁻¹ * c) * (y⁻¹ * x * y ^ 2) * c⁻¹ := by simp only [pow_two]; group
        _ = (c * x⁻¹) * (y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [h1']
        _ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by group
        _ = y := h3
    show c * y⁻¹ * (x * y) = x * y * (c * y⁻¹)
    calc c * y⁻¹ * (x * y)
        = x * (x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹) * c * y⁻¹ := by group
      _ = x * y * c * y⁻¹ := by rw [h4]
      _ = x * y * (c * y⁻¹) := by group

theorem fwd {G : Type*} [Group G] (c c0 x y z : G) (hc : Commute c x) (h : c * z * c⁻¹ = y)
    (hc0 : Commute c0 x) (h0 : c0 * z * c0⁻¹ = y) :
    Commute (c * c0⁻¹) x ∧ Commute (c * c0⁻¹) y := by
  refine ⟨hc.mul_left hc0.inv_left, ?_⟩
  have e0 : c0⁻¹ * y = z * c0⁻¹ := by rw [← h0]; group
  have e : c * z = y * c := by rw [← h]; group
  show c * c0⁻¹ * y = y * (c * c0⁻¹)
  calc c * c0⁻¹ * y = c * (c0⁻¹ * y) := by group
    _ = c * (z * c0⁻¹) := by rw [e0]
    _ = (c * z) * c0⁻¹ := by group
    _ = (y * c) * c0⁻¹ := by rw [e]
    _ = y * (c * c0⁻¹) := by group

theorem bwd {G : Type*} [Group G] (d c0 x y z : G) (hd : Commute d x) (hdy : Commute d y)
    (hc0 : Commute c0 x) (h0 : c0 * z * c0⁻¹ = y) :
    Commute (d * c0) x ∧ d * c0 * z * (d * c0)⁻¹ = y := by
  refine ⟨hd.mul_left hc0, ?_⟩
  have e : d * y = y * d := hdy.eq
  calc d * c0 * z * (d * c0)⁻¹ = d * (c0 * z * c0⁻¹) * d⁻¹ := by group
    _ = d * y * d⁻¹ := by rw [h0]
    _ = y * d * d⁻¹ := by rw [e]
    _ = y := by group

end OMA.P_mo_364689

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ x y
  have hmem : ∀ c, c ∈ cosetCut x y ↔
      Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
    intro c
    simp only [cosetCut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (OMA.P_mo_364689.key c x y h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (OMA.P_mo_364689.key c x y h1).2 h2⟩
  have hcom : ∀ d, d ∈ common x y ↔ Commute d x ∧ Commute d y := by
    intro d
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hex : ∃ c : G, Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y
  · rw [if_pos hex]
    obtain ⟨c0, hc0, h0⟩ := hex
    apply Finset.card_nbij' (fun c => c * c0⁻¹) (fun d => d * c0)
    · intro c hc
      rw [Finset.mem_coe, hmem] at hc
      rw [Finset.mem_coe, hcom]
      exact OMA.P_mo_364689.fwd c c0 x y _ hc.1 hc.2 hc0 h0
    · intro d hd
      rw [Finset.mem_coe, hcom] at hd
      rw [Finset.mem_coe, hmem]
      exact OMA.P_mo_364689.bwd d c0 x y _ hd.1 hd.2 hc0 h0
    · intro c _
      simp
    · intro d _
      simp
  · rw [if_neg hex, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact hex ⟨c, (hmem c).1 hc⟩

-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1
/-! Characterize collinearity of a five-point set by its triple determinants. -/

open EuclideanGeometry

private theorem collinear_iff_det (G : Finset ℝ²) (hG : G.card = 5) :
    Collinear ℝ (G : Set ℝ²) ↔
      ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p, v, hp⟩ a ha b hb c hc
    obtain ⟨i, rfl⟩ := hp a ha
    obtain ⟨j, rfl⟩ := hp b hb
    obtain ⟨k, rfl⟩ := hp c hc
    change (j * v 0 + p 0 - (i * v 0 + p 0)) * (k * v 1 + p 1 - (i * v 1 + p 1)) -
      (j * v 1 + p 1 - (i * v 1 + p 1)) * (k * v 0 + p 0 - (i * v 0 + p 0)) = 0
    ring
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
    refine ⟨a, b - a, fun c hc => ?_⟩
    have hd := h a ha b hb c hc
    by_cases h₀ : b 0 - a 0 = 0
    · have h₁ : b 1 - a 1 ≠ 0 := by
        intro he
        apply hab
        ext i
        fin_cases i <;> dsimp <;> linarith
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      change c i = _ / _ * (b i - a i) + a i
      fin_cases i <;> dsimp <;> field_simp <;> nlinarith
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      change c i = _ / _ * (b i - a i) + a i
      fin_cases i <;> dsimp <;> field_simp <;> nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S
  constructor
  · intro h G hGS hG
    exact fun hd => h G hGS G.finite_toSet (by simpa using hG) ((collinear_iff_det G hG).mpr hd)
  · intro h A hAS hfin hcard hcol
    let G := hfin.toFinset
    have hGA : (G : Set ℝ²) = A := hfin.coe_toFinset
    have hG : G.card = 5 := by simpa only [← hGA, Set.ncard_coe_finset] using hcard
    exact h G (Finset.coe_subset.mp (hGA ▸ hAS)) hG
      ((collinear_iff_det G hG).mp (hGA ▸ hcol))

import OMAStatements.S_mo_382439
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_382439

theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P P_ξ _ _ π actG actH hπ h1 hmul
    refine ⟨?_, ?_⟩
    · intro f hf
      refine ⟨?_, ?_, ?_⟩
      · intro p g h
        simp only [inducedAssocMap, hf, hmul]
      · intro p h₁ h₂
        simp only [inducedAssocMap, hmul]
      · intro p
        simp only [restrictBaseMap, inducedAssocMap, h1]
    · intro γ hγ1 hγ2
      refine ⟨?_, ?_⟩
      · intro p g
        simp only [restrictBaseMap, hγ1, mul_one]
        simpa only [one_mul] using hγ2 p 1 (π g)
      · intro p h
        simp only [inducedAssocMap, restrictBaseMap]
        rw [← hγ2, one_mul]
  · intro H P₁ P₂ P_ξ _ actH f₁ f₂ φ h1
    constructor
    · intro h p x
      simp only [inducedAssocMap, h]
    · intro h p
      simpa only [inducedAssocMap, h1] using h p 1
  · intro G H P P_ξ _ _ π actG actH f hf hG1 hGmul hGtrans hGfree hH1 hHfree hHtrans hπsurj ⟨p₀⟩
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨h, hh⟩ := hHtrans (f p₀) y
      obtain ⟨g, hg⟩ := hπsurj h
      exact ⟨actG p₀ g, by rw [hf, hg, hh]⟩
    have hfiber (p q : P) : f p = f q ↔ ∃ k : G, π k = 1 ∧ actG p k = q := by
      constructor
      · intro hpq
        obtain ⟨k, hk⟩ := hGtrans p q
        refine ⟨k, ?_, hk⟩
        apply hHfree (f p) (f p) (π k) 1
        · rw [← hf, hk, hpq, hH1]
        · rfl
      · rintro ⟨k, hk1, hk2⟩
        rw [← hk2, hf, hk1, hH1]
    refine ⟨hsurj, hfiber, ?_⟩
    intro ε hε hker y
    obtain ⟨p, hp⟩ := hsurj y
    refine ⟨p, hp, ?_, ?_⟩
    · intro hpe
      apply hε
      apply hGfree p ε 1
      rw [hpe, hG1]
    · intro q
      constructor
      · intro hq
        obtain ⟨k, hk1, hk⟩ := (hfiber p q).mp (hp.trans hq.symm)
        rcases (hker k).mp hk1 with rfl | rfl
        · exact Or.inl (hk.symm.trans (hG1 p))
        · exact Or.inr hk.symm
      · rintro (rfl | rfl)
        · exact hp
        · rw [hf, (hker ε).mpr (Or.inr rfl), hH1, hp]
  · intro I G H _ _ π g gTilde hπ_mul hπ_inv hg hgTilde
    have hker_obs : ∀ α β γ, π (cechObstruction gTilde α β γ) = 1 := by
      intro α β γ
      simp only [cechObstruction, hπ_mul, hπ_inv, hgTilde]
      rw [hg, mul_inv_cancel]
    refine ⟨hker_obs, ?_, ?_, ?_⟩
    · intro hZ α β γ δ
      have hc : cechObstruction gTilde β γ δ * gTilde α β =
          gTilde α β * cechObstruction gTilde β γ δ :=
        hZ _ (gTilde α β) (hker_obs β γ δ)
      simp only [cechObstruction] at hc ⊢
      calc
        (gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹) *
            (gTilde α β * gTilde β δ * (gTilde α δ)⁻¹)
          = ((gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹) * gTilde α β) *
              gTilde β δ * (gTilde α δ)⁻¹ := by simp only [mul_assoc]
        _ = (gTilde α β * (gTilde β γ * gTilde γ δ * (gTilde β δ)⁻¹)) *
              gTilde β δ * (gTilde α δ)⁻¹ := by rw [hc]
        _ = gTilde α β * gTilde β γ * gTilde γ δ *
              ((gTilde β δ)⁻¹ * gTilde β δ) * (gTilde α δ)⁻¹ := by
                simp only [mul_assoc]
        _ = gTilde α β * gTilde β γ * gTilde γ δ * (gTilde α δ)⁻¹ := by
              rw [inv_mul_cancel, mul_one]
        _ = gTilde α β * gTilde β γ * ((gTilde α γ)⁻¹ * gTilde α γ) *
              gTilde γ δ * (gTilde α δ)⁻¹ := by rw [inv_mul_cancel, mul_one]
        _ = (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) *
              (gTilde α γ * gTilde γ δ * (gTilde α δ)⁻¹) := by simp only [mul_assoc]
    · intro hZ lam hlam α β γ
      have h1 : lam β γ * gTilde α β = gTilde α β * lam β γ := hZ _ _ (hlam β γ)
      have hinv : π ((lam α γ)⁻¹) = 1 := by simp only [hπ_inv, hlam, inv_one]
      have h2 : (lam α γ)⁻¹ * (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) =
          (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) * (lam α γ)⁻¹ :=
        hZ _ _ hinv
      simp only [cechObstruction]
      calc
        (lam α β * gTilde α β) * (lam β γ * gTilde β γ) * (lam α γ * gTilde α γ)⁻¹
          = lam α β * (gTilde α β * lam β γ) * gTilde β γ *
              ((gTilde α γ)⁻¹ * (lam α γ)⁻¹) := by simp only [mul_inv_rev, mul_assoc]
        _ = lam α β * (lam β γ * gTilde α β) * gTilde β γ *
              (gTilde α γ)⁻¹ * (lam α γ)⁻¹ := by
                rw [← h1]
                simp only [mul_assoc]
        _ = lam α β * lam β γ *
              ((gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) * (lam α γ)⁻¹) := by
                simp only [mul_assoc]
        _ = lam α β * lam β γ *
              ((lam α γ)⁻¹ * (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹)) := by rw [h2]
        _ = lam α β * lam β γ * (lam α γ)⁻¹ *
              (gTilde α β * gTilde β γ * (gTilde α γ)⁻¹) := by simp only [mul_assoc]
    · constructor
      · intro h α β γ
        exact mul_inv_eq_one.mp (h α β γ)
      · intro h α β γ
        exact mul_inv_eq_one.mpr (h α β γ)

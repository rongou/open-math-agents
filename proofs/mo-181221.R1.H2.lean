import OMAReductions.R_mo_181221_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_181221_R1.H2 := by
  intro R _ M _ _ d A B C hAB hBC hAd
  have hA_comap : A ≤ A.comap d := fun x hx => hAd x hx
  have hA_BA : A ≤ B ⊓ A.comap d := le_inf hAB hA_comap
  have hA_CA : A ≤ C ⊓ A.comap d := le_inf (hAB.trans hBC) hA_comap
  let P₁ : Submodule R M := B ⊓ A.comap d ⊔ A
  let N₁ : Submodule R P₁ := (B ⊓ C.map d ⊔ A).comap P₁.subtype
  let P₂ : Submodule R M := C ⊓ A.comap d ⊔ A
  let N₂ : Submodule R P₂ := (C ⊓ C.map d ⊔ A).comap P₂.subtype
  let P₃ : Submodule R M := C ⊓ A.comap d
  let N₃ : Submodule R P₃ := (B ⊓ A.comap d ⊔ C ⊓ C.map d).comap P₃.subtype
  have hP₁₂ : P₁ ≤ P₂ := sup_le_sup_right (inf_le_inf_right _ hBC) A
  have hP₂₃ : P₂ ≤ P₃ := sup_le le_rfl hA_CA
  have hN₁₂ : N₁ ≤ N₂.comap (Submodule.inclusion hP₁₂) := by
    intro x hx
    exact (sup_le_sup_right (inf_le_inf_right _ hBC) A) hx
  have hN₂₃ : N₂ ≤ N₃.comap (Submodule.inclusion hP₂₃) := by
    intro x hx
    exact (sup_le le_sup_right (hA_BA.trans le_sup_left)) hx
  let i : (P₁ ⧸ N₁) →ₗ[R] (P₂ ⧸ N₂) := Submodule.mapQ N₁ N₂ (Submodule.inclusion hP₁₂) hN₁₂
  let π : (P₂ ⧸ N₂) →ₗ[R] (P₃ ⧸ N₃) := Submodule.mapQ N₂ N₃ (Submodule.inclusion hP₂₃) hN₂₃
  refine ⟨i, π, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N₁ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨c, hc, a, ha, hca⟩ := Submodule.mem_sup.mp hq
    change c + a = (x : M) at hca
    have hxB : (x : M) ∈ B := (sup_le inf_le_left hAB) x.2
    have hcB : c ∈ B := by
      have hc_eq : c = (x : M) - a := eq_sub_of_add_eq hca
      rw [hc_eq]
      exact B.sub_mem hxB (hAB ha)
    have hmem : (x : M) ∈ B ⊓ C.map d ⊔ A := by
      rw [← hca]
      exact Submodule.add_mem_sup ⟨hcB, hc.2⟩ ha
    exact (Submodule.Quotient.mk_eq_zero N₁).mpr hmem
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N₃ q
    exact ⟨Submodule.Quotient.mk ⟨y.1, Submodule.mem_sup_left y.2⟩, rfl⟩
  · ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N₂ q
    constructor
    · rintro ⟨q₁, hq₁⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N₁ q₁
      rw [LinearMap.mem_ker, ← hq₁, Submodule.mapQ_apply, Submodule.mapQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have hw : (w : M) ∈ B ⊓ A.comap d := (sup_le le_rfl hA_BA) w.2
      exact Submodule.mem_sup_left hw
    · intro hx
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      change u + v = (x : M) at huv
      refine ⟨Submodule.Quotient.mk ⟨u, Submodule.mem_sup_left hu⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      have hdiff : ((Submodule.inclusion hP₁₂ ⟨u, Submodule.mem_sup_left hu⟩ - x : P₂) : M) = -v := by
        change u - (x : M) = -v
        rw [← huv]
        abel
      change ((Submodule.inclusion hP₁₂ ⟨u, Submodule.mem_sup_left hu⟩ - x : P₂) : M) ∈
        C ⊓ C.map d ⊔ A
      rw [hdiff]
      exact Submodule.mem_sup_left ((C ⊓ C.map d).neg_mem hv)

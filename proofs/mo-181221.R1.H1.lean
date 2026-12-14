import OMAReductions.R_mo_181221_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_181221_R1.H1 := by
  intro R _ M _ _ A B C Z D hAB hBC hDZ
  let P₁ : Submodule R M := B ⊓ Z ⊔ A
  let N₁ : Submodule R P₁ := (B ⊓ D ⊔ A).comap P₁.subtype
  let P₂ : Submodule R M := C ⊓ Z ⊔ A
  let N₂ : Submodule R P₂ := (C ⊓ D ⊔ A).comap P₂.subtype
  let P₃ : Submodule R M := C ⊓ Z ⊔ B
  let N₃ : Submodule R P₃ := (C ⊓ D ⊔ B).comap P₃.subtype
  have hP₁₂ : P₁ ≤ P₂ := sup_le_sup_right (inf_le_inf_right Z hBC) A
  have hP₂₃ : P₂ ≤ P₃ := sup_le_sup_left hAB (C ⊓ Z)
  have hN₁₂ : N₁ ≤ N₂.comap (Submodule.inclusion hP₁₂) := by
    intro x hx
    change (x : M) ∈ C ⊓ D ⊔ A
    exact sup_le_sup_right (inf_le_inf_right D hBC) A hx
  have hN₂₃ : N₂ ≤ N₃.comap (Submodule.inclusion hP₂₃) := by
    intro x hx
    change (x : M) ∈ C ⊓ D ⊔ B
    exact sup_le_sup_left hAB (C ⊓ D) hx
  let i : (P₁ ⧸ N₁) →ₗ[R] (P₂ ⧸ N₂) := Submodule.mapQ N₁ N₂ (Submodule.inclusion hP₁₂) hN₁₂
  let π : (P₂ ⧸ N₂) →ₗ[R] (P₃ ⧸ N₃) := Submodule.mapQ N₂ N₃ (Submodule.inclusion hP₂₃) hN₂₃
  refine ⟨i, π, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk (Submodule.inclusion hP₁₂ x) = (0 : P₂ ⧸ N₂) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
      have hx_mem : (x : M) ∈ C ⊓ D ⊔ A := hq
      rw [Submodule.mem_sup] at hx_mem
      obtain ⟨c, hc, a, ha, hca⟩ := hx_mem
      have hxB : (x : M) ∈ B := (sup_le inf_le_left hAB) x.2
      have haB : a ∈ B := hAB ha
      have hcB : c ∈ B := by
        have hsub : c = (x : M) - a := by rw [← hca, add_sub_cancel_right]
        rw [hsub]
        exact B.sub_mem hxB haB
      have hcBD : c ∈ B ⊓ D := ⟨hcB, hc.2⟩
      change (x : M) ∈ B ⊓ D ⊔ A
      rw [← hca]
      exact Submodule.add_mem_sup hcBD ha
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      have hy : (y : M) ∈ C ⊓ Z ⊔ B := y.2
      rw [Submodule.mem_sup] at hy
      obtain ⟨z, hz, b, hb, hzb⟩ := hy
      let y' : P₂ := ⟨z, Submodule.mem_sup_left hz⟩
      refine ⟨Submodule.Quotient.mk y', ?_⟩
      change Submodule.Quotient.mk (Submodule.inclusion hP₂₃ y') = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      change z - (y : M) ∈ C ⊓ D ⊔ B
      have hsub : z - (y : M) = -b := by
        rw [← hzb]
        abel
      rw [hsub]
      exact Submodule.neg_mem _ (Submodule.mem_sup_right hb)
  · apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (Submodule.inclusion hP₂₃ (Submodule.inclusion hP₁₂ x)) = (0 : P₃ ⧸ N₃)
        rw [Submodule.Quotient.mk_eq_zero]
        change (x : M) ∈ C ⊓ D ⊔ B
        have hxB : (x : M) ∈ B := (sup_le inf_le_left hAB) x.2
        exact Submodule.mem_sup_right hxB
    · intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [LinearMap.mem_ker] at hq
        change Submodule.Quotient.mk (Submodule.inclusion hP₂₃ x) = (0 : P₃ ⧸ N₃) at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq
        have hx1 : (x : M) ∈ C ⊓ Z ⊔ A := x.2
        have hx2 : (x : M) ∈ C ⊓ D ⊔ B := hq
        rw [Submodule.mem_sup] at hx1 hx2
        obtain ⟨z, hz, a, ha, hza⟩ := hx1
        obtain ⟨d, hd, b, hb, hdb⟩ := hx2
        have hzd_eq : z - d = b - a := by
          have : z + a = d + b := hza.trans hdb.symm
          calc z - d = (z + a) - d - a := by abel
            _ = (d + b) - d - a := by rw [this]
            _ = b - a := by abel
        have hzdB : z - d ∈ B := by
          rw [hzd_eq]
          exact B.sub_mem hb (hAB ha)
        have hzdZ : z - d ∈ Z := Z.sub_mem hz.2 (hDZ hd.2)
        have hzdBZ : z - d ∈ B ⊓ Z := ⟨hzdB, hzdZ⟩
        let w : P₁ := ⟨(z - d) + a, Submodule.add_mem_sup hzdBZ ha⟩
        refine ⟨Submodule.Quotient.mk w, ?_⟩
        change Submodule.Quotient.mk (Submodule.inclusion hP₁₂ w) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        change ((z - d) + a) - (x : M) ∈ C ⊓ D ⊔ A
        have hdiff : ((z - d) + a) - (x : M) = -d := by
          rw [← hza]
          abel
        rw [hdiff]
        exact Submodule.neg_mem _ (Submodule.mem_sup_left hd)

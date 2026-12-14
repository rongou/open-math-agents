import OMAStatements.S_mo_321119
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_321119

theorem OMA.solution : type_of% @OMA.S_mo_321119.main := by
  intro k S A Q _ _ _ _ _ _ _ f g hf hg hex
  refine ⟨?_, ?_, ?_⟩
  · intro φ₁ φ₂ hφ
    ext q
    obtain ⟨a, rfl⟩ := hg q
    have h := LinearMap.congr_fun hφ a
    simpa [LinearMap.dualMap_apply'] using h
  · intro ψ
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨ψ.comp r, ?_⟩
    ext s
    have hrs : r (f s) = s := LinearMap.congr_fun hr s
    simp [LinearMap.dualMap_apply', hrs]
  · apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      ext s
      have hgf : g (f s) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f s)
      simp [LinearMap.dualMap_apply', hgf]
    · intro ψ hψ
      rw [LinearMap.mem_ker] at hψ
      have hwell : ∀ a₁ a₂ : A, g a₁ = g a₂ → ψ a₁ = ψ a₂ := by
        intro a₁ a₂ hga
        have hker : a₁ - a₂ ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, map_sub, hga, sub_self]
        rw [← hex] at hker
        obtain ⟨x, hx⟩ := hker
        have hψx : ψ (f x) = 0 := by
          have h := LinearMap.congr_fun hψ x
          simpa [LinearMap.dualMap_apply'] using h
        have hsub : ψ a₁ - ψ a₂ = 0 := by rw [← map_sub, ← hx, hψx]
        exact sub_eq_zero.mp hsub
      let φFun : Q → k := fun q => ψ (hg q).choose
      have hφg : ∀ a : A, φFun (g a) = ψ a := fun a =>
        hwell (hg (g a)).choose a (hg (g a)).choose_spec
      let φ : Module.Dual k Q :=
        { toFun := φFun
          map_add' := fun q₁ q₂ => by
            obtain ⟨a₁, rfl⟩ := hg q₁
            obtain ⟨a₂, rfl⟩ := hg q₂
            rw [← map_add, hφg, hφg, hφg, map_add]
          map_smul' := fun c q => by
            obtain ⟨a, rfl⟩ := hg q
            rw [← map_smul, hφg, hφg, map_smul, RingHom.id_apply] }
      refine ⟨φ, ?_⟩
      ext a
      exact hφg a

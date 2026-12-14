import OMAStatements.S_mo_173128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173128.main := by
  open Classical in
  intro X
  constructor
  · intro hX ⟨e⟩
    have hfin : Finite X := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      exact hX ⟨Infinite.natEmbedding X⟩
    let _ : Fintype X := Fintype.ofFinite X
    let φ : OMA.S_mo_173128.InjSeq X → Σ n : Fin (Fintype.card X + 1), Fin n.val → X :=
      fun ⟨n, f⟩ =>
        have hn : n < Fintype.card X + 1 := by
          have hle : n ≤ Fintype.card X := by
            simpa using Fintype.card_le_of_injective f f.injective
          omega
        ⟨⟨n, hn⟩, f⟩
    have hφ : Function.Injective φ := by
      rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
      have hn : n₁ = n₂ := by
        have := congrArg (fun p => p.1.val) h
        simpa [φ] using this
      subst hn
      have hf : (f₁ : Fin n₁ → X) = (f₂ : Fin n₁ → X) := by
        simpa [φ] using eq_of_heq (Sigma.mk.inj h).2
      exact congrArg (Sigma.mk n₁) (DFunLike.ext' hf)
    have hfinSeq : Finite (OMA.S_mo_173128.InjSeq X) := Finite.of_injective φ hφ
    have hinfSeq : Infinite (OMA.S_mo_173128.InjSeq X) := Infinite.of_injective e e.injective
    exact not_finite (OMA.S_mo_173128.InjSeq X)
  · intro hSeq ⟨f⟩
    let g : ℕ ↪ OMA.S_mo_173128.InjSeq X :=
      ⟨fun k => ⟨1, ⟨fun _ => f k, fun _ _ _ => Subsingleton.elim _ _⟩⟩, by
        intro k₁ k₂ h
        have h' := eq_of_heq (Sigma.mk.inj h).2
        have h0 : f k₁ = f k₂ := congrFun (congrArg DFunLike.coe h') ⟨0, by omega⟩
        exact f.injective h0⟩
    exact hSeq ⟨g⟩

import OMAStatements.S_mo_78416

open OMA.S_mo_78416

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  intro n G _ _ _ _ ρ _ _ P _ _ _
  classical
  set v : G → EuclideanSpace ℂ (Fin n × Fin n) := fun g => coordinates n (orbit ρ P g) with hv
  have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n × Fin n)) = n * n := by
    simp [finrank_euclideanSpace]
  have h1 : Submodule.span ℂ (Set.range v) =
      (Submodule.span ℂ (Set.range (orbit ρ P))).map
        ((coordinates n : Square n ≃ₗ[ℂ] _) : Square n →ₗ[ℂ] _) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have key : Submodule.span ℂ (Set.range (orbit ρ P)) = ⊤ ↔
      Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [h1, Submodule.map_eq_top_iff]
  rw [key]
  constructor
  · intro htop
    obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℂ v
    have hsp' : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ a)) := by rw [hsp, htop]
    let b := Module.Basis.mk hli hsp'
    have : Finite κ := Module.Finite.finite_basis b
    let _ : Fintype κ := Fintype.ofFinite κ
    have hc : Fintype.card κ = n * n := by
      rw [← hfr, Module.finrank_eq_card_basis b]
    let e : Fin (n * n) ≃ κ := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨a ∘ e, ?_⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    exact hli.comp e e.injective
  · rintro ⟨g, hg⟩
    have hli : LinearIndependent ℂ (fun i => v (g i)) :=
      (Matrix.det_gram_ne_zero_iff_linearIndependent).mp hg
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [hfr, Fintype.card_fin])
    rw [eq_top_iff, ← hsp]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, rfl⟩

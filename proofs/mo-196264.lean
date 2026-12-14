import OMAStatements.S_mo_196264

open OMA.S_mo_196264

namespace OMA.P_mo_196264

theorem coord_spec {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) :
    coordinate hT y z • y = z :=
  (Classical.choose_spec (hT y z)).1

theorem coord_eq {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) (g : G) (h : g • y = z) :
    coordinate hT y z = g :=
  ((hT y z).unique (coord_spec hT y z) h)

end OMA.P_mo_196264

open OMA.P_mo_196264 in
theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have key : ∀ y z : T, ∀ σ : Γ, coordinate hT y (σ • y) = coordinate hT z (σ • z) := by
    intro y z σ
    obtain ⟨h, hh⟩ := (hT y z).exists
    symm
    apply coord_eq
    rw [← hh, smul_comm σ h y, smul_smul, mul_comm (coordinate hT y (σ • y)) h, mul_smul,
      coord_spec hT y (σ • y)]
  refine ⟨?_, key, ?_⟩
  · intro y σ
    rw [coord_eq hT y y 1 (one_smul _ _), coord_eq hT (σ • y) (σ • y) 1 (one_smul _ _)]
    simp
  · intro y
    refine ⟨{ toFun := fun σ => coordinate hT y (σ • y),
              map_one' := ?_, map_mul' := ?_ }, fun σ => rfl⟩
    · exact coord_eq hT y _ 1 (by rw [one_smul, one_smul])
    · intro σ τ
      apply coord_eq
      rw [mul_comm, mul_smul (coordinate hT y (τ • y)) (coordinate hT y (σ • y)) y,
        coord_spec hT y (σ • y), ← smul_comm σ (coordinate hT y (τ • y)) y,
        coord_spec hT y (τ • y), ← mul_smul]

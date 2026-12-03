import OMAStatements.S_mo_302412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302412.main := by
  intro G _ _ _ _ _ _ H K _ _ _ _
  let F := {x : G ⧸ H | ∀ k ∈ K, k • x = x}
  have hf (g : G) : (QuotientGroup.mk g : G ⧸ H) ∈ F ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
    constructor
    · intro h k hk
      have he := (h k hk).symm
      change (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (k * g) at he
      simpa only [mul_assoc] using QuotientGroup.eq.mp he
    · intro h k hk
      symm
      change (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (k * g)
      apply QuotientGroup.eq.mpr
      simpa only [mul_assoc] using h k hk
  change (interior F).Nonempty ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨QuotientGroup.mk ⁻¹' interior F, isOpen_interior.preimage QuotientGroup.continuous_mk, ⟨g, hx⟩, ?_⟩
    intro t ht
    exact (hf t).mp (interior_subset ht)
  · rintro ⟨U, ho, hn, h⟩
    let q : G → G ⧸ H := QuotientGroup.mk
    have hs : q '' U ⊆ F := by
      rintro _ ⟨g, hg, rfl⟩
      exact (hf g).mpr (h g hg)
    exact (hn.image q).mono (interior_maximal hs (QuotientGroup.isOpenMap_coe U ho))

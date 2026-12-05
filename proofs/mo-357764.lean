import OMAStatements.S_mo_357764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, lt_sSup_iff, OMA.S_mo_357764.certifies]
  constructor
  · rintro ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hr⟩
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
    exact ⟨α, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hr⟩

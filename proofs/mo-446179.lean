import OMAStatements.S_mo_446179
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_446179.main := fun p q r s => ⟨⟨fun h => by
      have h1 := h 1 0 0 1
      rw [Prod.mk.injEq] at h1
      obtain ⟨hq, hs⟩ := h1
      constructor
      · linarith
      · linarith,
    fun ⟨hp, hq⟩ a b c d => by
      rw [hp, hq, Prod.mk.injEq]
      constructor <;> ring⟩,
  fun a b => ⟨fun h => ⟨by have := h 0 1; linarith, by have := h 1 0; linarith⟩,
    fun ⟨ha, hb⟩ c d => by rw [ha, hb]; ring⟩,
  fun a b => by
    rw [Prod.mk.injEq]
    constructor <;> ring⟩

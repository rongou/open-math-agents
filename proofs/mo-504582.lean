import OMAStatements.S_mo_504582

open OMA.S_mo_504582

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_504582.main := by
  have h : ∀ q : Fin 1001, q.val.Prime → q.val ≠ 71 →
      ((∃ (u : Fin 32) (v : Fin 4), q.val = u.val ^ 2 + 71 * v.val ^ 2) ↔
        rootCount q.val = 7) := by decide
  intro q hq hp hn
  have he := h ⟨q, by omega⟩ hp hn
  change ((∃ (u : Fin 32) (v : Fin 4), q = u.val ^ 2 + 71 * v.val ^ 2) ↔
    rootCount q = 7) at he
  rw [← he]
  constructor
  · rintro ⟨u, v, huv⟩
    have hu : u < 32 := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left hh 2
      omega
    have hv : v < 4 := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left hh 2
      omega
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u.val, v.val, huv⟩

import Mathlib

/-! Source: https://mathoverflow.net/questions/477949 -/

namespace OMA.S_mo_477949

/-- Each row of e lists one cluster; the equivalence places each data item
in exactly one slot. The per-cluster average is counted once per item. -/
noncomputable def cost {g B p : ℕ}
    (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
    (e : Fin g × Fin B ≃ Fin (g * B)) : ℝ :=
  ∑ s : Fin g, ∑ _i : Fin B, ∑ j : Fin p,
    w j * ((∑ k : Fin B, x (e (s, k)) j) / B)

/-- Every balanced clustering has the same objective. Consecutive blocks
are therefore optimal for any data and any weights. -/
theorem main :
    ∀ (g B p : ℕ), 0 < B →
      ∀ (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
        (e : Fin g × Fin B ≃ Fin (g * B)),
        cost x w e = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j := by sorry

end OMA.S_mo_477949

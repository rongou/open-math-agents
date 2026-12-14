import OMAStatements.S_mo_354759
open OMA.S_mo_354759
-- Same outer automorphism alpha (inverse alpha^[3]). Work with x itself instead of (i k)^-1 * x: x * x = i w,
-- and one decide over all pairs k, w rules out the two conjugation identities that x forces.
def f : G → G
  | .a j => .a (3 * j)
  | .xa j => .xa (3 * j - 1)
def α : MulAut G := ⟨⟨f, f^[3], by decide, by decide⟩, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_354759.main := by
  refine ⟨fun b => if b = 1 then 1 else α, if_pos rfl, by decide, ?_⟩
  rintro ⟨X, _, i, p, hi, hp, hex, hband⟩
  have ⟨x, hx⟩ := hp (.ofAdd 1)
  have ⟨k, hk⟩ := hband x
  have ⟨w, hw⟩ := (hex (x * x)).1 (by rw [map_mul, hx]; rfl)
  simp [hx, -map_mul] at hk
  refine (by decide : ∀ k w, (∀ g, w * g * w⁻¹ = k * α (k * α g * k⁻¹) * k⁻¹) → k * α w * k⁻¹ ≠ w) k w (fun g => hi ?_) (hi ?_) <;> simp only [← hk] <;> simp [hw] <;> group

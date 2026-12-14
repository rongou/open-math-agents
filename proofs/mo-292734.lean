import OMAStatements.S_mo_292734
import Mathlib

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := hG.index H
  have key : ∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    intro g
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g (fun k g₀ hk' => by
      rw [← mul_right_inj, ← (hH hk').comm, mul_inv_cancel_right])]
    simp [hk]
  refine ⟨k, hk, key, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range, key]
  · intro hd
    ext g
    rw [key]
    simp only [MonoidHom.one_apply, OneMemClass.coe_one]
    obtain ⟨c, hc⟩ := hd
    rw [hc, pow_mul, Monoid.pow_exponent_eq_one, one_pow]

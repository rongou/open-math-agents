import OMAStatements.S_mo_290410
import Mathlib.Data.ZMod.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  let f : ℤ →+ ℤ :=
    { toFun := fun x => 2 * x
      map_zero' := by simp
      map_add' := fun x y => by rw [mul_add] }
  let g : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have hf : Function.Injective f := by
    intro x y hxy
    change 2 * x = 2 * y at hxy
    omega
  have hg : Function.Surjective g := ZMod.intCast_surjective
  have hex : ∀ b : ℤ, g b = 0 ↔ ∃ a : ℤ, f a = b := by
    intro b
    change (b : ZMod 2) = 0 ↔ ∃ a : ℤ, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
  have htf : ∀ (n : ℕ), n ≠ 0 → ∀ x : ℤ, n • x = 0 → x = 0 := by
    intro n hn x hx
    rw [nsmul_eq_mul] at hx
    rcases mul_eq_zero.mp hx with h1 | h2
    · exact False.elim (hn (Int.natCast_eq_zero.mp h1))
    · exact h2
  have hC := h ℤ ℤ (ZMod 2) f g hf hg hex htf htf
  have h1 : (1 : ZMod 2) = 0 := hC 2 (by decide) (1 : ZMod 2) (by decide)
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

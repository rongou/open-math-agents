import OMAStatements.S_mo_474470
import Mathlib

open OMA.S_mo_474470

private theorem ident {F : Type*} [Field F] (u : F) (hu : u ≠ 0) : classicalEq ((u+16)^3/u) ((u+256)^3/u^2) = 0 := by
  unfold classicalEq
  field_simp [hu] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_474470.main := by
  intro p hp h a b ⟨x, ha, hb⟩
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases this with H|H
    · exact hp.out.ne_one H
    · exact h H
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    apply h2p
    apply f.injective
    simpa only [map_ofNat, map_zero] using hz.symm.symm
  change (x+16)^3-f a*x = 0 at ha
  have hx : x ≠ 0 := by
    intro e
    rw [e] at ha
    have h16 : (16 : K) ≠ 0 := by convert pow_ne_zero 4 h2 using 1 <;> norm_num
    simpa [h16] using ha
  have hb' := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hx)
  change (2^12/x+16)^3-f b*(2^12/x) = 0 at hb'
  have ha' : f a = (x+16)^3/x := (eq_div_iff hx).mpr (by linear_combination -ha)
  have h4096 : (4096 : K) ≠ 0 := by convert pow_ne_zero 12 h2 using 1 <;> norm_num
  have hb'' : f b = (x+256)^3/x^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    field_simp [hx] at hb'
    apply (mul_right_cancel₀ h4096)
    linear_combination -hb'
  apply f.injective
  simp only [classicalEq, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero]
  rw [ha', hb'']
  exact ident x hx

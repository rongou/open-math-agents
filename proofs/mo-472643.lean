import OMAStatements.S_mo_472643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp hp5 hℓ hℓ2 hcop heq
  obtain ⟨hab, hac, hbc⟩ := hcop
  have := Fact.mk hℓ
  have hΔ : (OMA.S_mo_472643.freyCurve a b p).Δ
      = 16 * (a ^ p) ^ 2 * (b ^ p) ^ 2 * (a ^ p + b ^ p) ^ 2 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, OMA.S_mo_472643.freyCurve]
    ring
  have hc4 : (OMA.S_mo_472643.freyCurve a b p).c₄
      = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      OMA.S_mo_472643.freyCurve]
    ring
  rw [hΔ, hc4]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h'
    exact hℓ2 this
  have h16 : (16 : ZMod ℓ) ≠ 0 := by
    have : (16 : ZMod ℓ) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have heq' : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p + (c : ZMod ℓ) ^ p = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod ℓ) heq
  have cop : ∀ x y : ℤ, IsCoprime x y → (x : ZMod ℓ) = 0 → (y : ZMod ℓ) ≠ 0 := by
    intro x y h hx hy
    obtain ⟨u, v, h⟩ := h
    have := congrArg (Int.cast : ℤ → ZMod ℓ) h
    push_cast at this
    rw [hx, hy] at this
    simp at this
  have hp0 : p ≠ 0 := by omega
  constructor
  · intro h
    simp only [mul_eq_zero, not_or] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    have hAB : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p = -(c : ZMod ℓ) ^ p := by
      linear_combination heq'
    rw [hAB]
    simp [h16, ha, hb, hc]
  · intro h
    simp only [mul_eq_zero] at h
    rcases h with (ha | hb) | hc
    · have hb := cop a b hab ha
      rw [ha, zero_pow hp0]
      simp [h16, hb, hp0]
    · have ha := cop b a hab.symm hb
      rw [hb, zero_pow hp0]
      simp [h16, ha, hp0]
    · have ha := cop c a hac.symm hc
      have hb := cop c b hbc.symm hc
      have hAB : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p = 0 := by
        rw [hc, zero_pow hp0] at heq'
        simpa using heq'
      have key : ((a : ZMod ℓ) ^ p) ^ 2 + (a : ZMod ℓ) ^ p * (b : ZMod ℓ) ^ p
          + ((b : ZMod ℓ) ^ p) ^ 2 = -((a : ZMod ℓ) ^ p * (b : ZMod ℓ) ^ p) := by
        linear_combination ((a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p) * hAB
      rw [key]
      simp [h16, ha, hb, hp0]

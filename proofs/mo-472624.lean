import OMAStatements.S_mo_472624
import Mathlib

open OMA.S_mo_472624 Polynomial

private lemma not_two_mul (c : ℤ) (h : intValued) (hh : (X - C (c : ℚ)) = 2 * h.1) : False := by
  obtain ⟨m, hm⟩ := h.2 (c + 1)
  have := congrArg (Polynomial.eval ((c + 1 : ℤ) : ℚ)) hh
  simp only [eval_sub, eval_X, eval_C, eval_mul, eval_ofNat] at this
  rw [hm] at this
  push_cast at this
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * m)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472624.main) := by
  rintro ⟨e⟩
  have hX : (X : ℚ[X]) ∈ intValued := fun n => ⟨n, by simp⟩
  have hG : (C (1 / 2 : ℚ) * (X * (X - 1)) : ℚ[X]) ∈ intValued := by
    intro n
    refine ⟨n * (n - 1) / 2, ?_⟩
    have hd : (2 : ℤ) ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
    simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one]
    rw [Int.cast_div hd (by norm_num)]
    push_cast
    ring
  set x : intValued := ⟨X, hX⟩
  set g : intValued := ⟨_, hG⟩
  have h2c : ((2 : intValued) : ℚ[X]) = 2 := by
    first | rfl | norm_cast | simp
  have hxg : x * x - x = 2 * g := by
    apply Subtype.ext
    show (X * X - X : ℚ[X]) = ((2 : intValued) : ℚ[X]) * (C (1 / 2) * (X * (X - 1)))
    rw [h2c]
    have h2 : (2 : ℚ[X]) * C (1 / 2) = 1 := by
      rw [← C_ofNat, ← C_mul]; norm_num
    linear_combination (-(X * (X - 1) : ℚ[X])) * h2
  set φ : ℤ[X] →+* (ZMod 2)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
      show (2 : ZMod 2) = 0 from rfl, C_0]
  have hid : φ (e x) * φ (e x) = φ (e x) := by
    have := congrArg (fun t => φ (e t)) hxg
    simp only [map_sub, map_mul, map_ofNat] at this
    rw [h2z, zero_mul] at this
    exact sub_eq_zero.1 this
  -- `w` with `φ w = 0` is divisible by 2
  have hdiv : ∀ w : ℤ[X], φ w = 0 → ∃ v : ℤ[X], w = 2 * v := by
    intro w hw
    have : C (2 : ℤ) ∣ w := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun p => Polynomial.coeff p i) hw
      simp only [φ, coe_mapRingHom, coeff_map, eq_intCast, coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
    obtain ⟨v, hv⟩ := this
    exact ⟨v, by rw [hv, C_ofNat]⟩
  rcases (IsIdempotentElem.iff_eq_zero_or_one.1 hid) with h0 | h1
  · obtain ⟨v, hv⟩ := hdiv _ h0
    have hx : x = 2 * e.symm v := by
      apply e.injective; rw [hv, map_mul, map_ofNat, e.apply_symm_apply]
    exact not_two_mul 0 (e.symm v) (by
      have := congrArg Subtype.val hx
      simpa [x, h2c] using this)
  · obtain ⟨v, hv⟩ := hdiv (e x - 1) (by rw [map_sub, h1, map_one, sub_self])
    have hx : x - 1 = 2 * e.symm v := by
      apply e.injective; rw [map_sub, map_one, hv, map_mul, map_ofNat, e.apply_symm_apply]
    exact not_two_mul 1 (e.symm v) (by
      have := congrArg Subtype.val hx
      simpa [x, h2c] using this)

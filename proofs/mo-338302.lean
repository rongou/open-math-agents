import OMAStatements.S_mo_338302
import Mathlib
open OMA.S_mo_338302
open Set
private lemma scaleMod {p f} (h : Modular p f) (c : ℂ) : Modular p (fun z => c * f z) := by
  refine ⟨fun γ hγ z => congrArg (c * ·) (h.1 γ hγ z), ?_⟩
  intro γ
  obtain ⟨w, hw, F, hF, Y, hY⟩ := h.2 γ
  exact ⟨w, hw, fun t => c * F t, hF.const_smul c , Y, fun z hz => congrArg (c * ·) (hY z hz)⟩
theorem OMA.solution : type_of% @OMA.S_mo_338302.main := by
  intro p hp hp7 L hL hlog a ha hmin k hk A hA f hf hm he
  let g := quotient L (a / k)
  have hg (z) : g z ≠ 0 := Complex.exp_ne_zero _
  have hpow (z) : g z ^ k = quotient L a z := by
    dsimp [g, quotient]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp [Nat.ne_of_gt hk]
  let R := fun z => f z / g z
  have hc : Continuous R := hf.div (Complex.continuous_exp.comp (continuous_const.mul hL)) hg
  have hr (z) : R z ^ k = A := by
    simp only [R, div_pow, hpow, he]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  let S := {x : ℂ | x ^ k = A}
  have hs : S.Finite := by
    simpa [S, Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hk A)
  let H := fun z => (⟨R z, hr z⟩ : S)
  letI : DiscreteTopology S := hs.isDiscrete.to_subtype
  have hcH : Continuous H := hc.subtype_mk hr
  have hsub := (isPreconnected_range hcH).subsingleton
  let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hall (z) : R z = R z₀ := congrArg Subtype.val (hsub (mem_range_self z) (mem_range_self z₀))
  have hn : R z₀ ≠ 0 := by
    intro h
    exact hA (by simpa [h, Nat.ne_of_gt hk] using (hr z₀).symm)
  have eqg : g = fun z => (R z₀)⁻¹ * f z := by
    funext z
    have hh := (div_eq_iff (hg z)).mp (hall z)
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hle := hmin (a / k) (div_pos ha (by positivity)) (show Modular p g from eqg ▸ scaleMod hm _)
  have h := (le_div_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)).mp hle
  by_contra hn'
  have ht : 1 < k := by omega
  have htt : (1 : ℚ) < k := by exact_mod_cast ht
  nlinarith [mul_pos ha (sub_pos.mpr htt)]

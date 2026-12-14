import OMAStatements.S_mo_69806
import Mathlib

open MvPolynomial OMA.S_mo_69806

private lemma mono_eq_iff (a b c a' b' c' : ℕ) :
    mono a b c = mono a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp [mono] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma hm (a b c : ℕ) (r : ZMod 3) :
    monomial (mono a b c) r = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [mono, show r = r * 1 * 1 by ring, ← monomial_mul, ← monomial_mul,
    ← C_mul_X_pow_eq_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  ring

private lemma hF : F (ZMod 3) ^ 2 = monomial (mono 6 2 0) 1 + monomial (mono 0 6 2) 1 +
    monomial (mono 2 0 6) 1 + monomial (mono 3 4 1) 2 + monomial (mono 4 1 3) 2 +
    monomial (mono 1 3 4) 2 := by
  simp only [hm, F, map_one, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_69806.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ v hv ⟨h0, hd⟩
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    have d0 := hd 0
    have d1 := hd 1
    have d2 := hd 2
    simp [F, pderiv_X] at d0 d1 d2
    have e2 : v 2 ^ 3 = 0 := by linear_combination d0 - v 1 * v 0 ^ 2 * h3
    have e0 : v 0 ^ 3 = 0 := by linear_combination d1 - v 2 * v 1 ^ 2 * h3
    have e1 : v 1 ^ 3 = 0 := by linear_combination d2 - v 0 * v 2 ^ 2 * h3
    apply hv
    funext i
    fin_cases i
    · exact pow_eq_zero_iff (by norm_num) |>.1 e0
    · exact pow_eq_zero_iff (by norm_num) |>.1 e1
    · exact pow_eq_zero_iff (by norm_num) |>.1 e2
  · intro u hu w hw
    simp only [OMA.S_mo_69806.interior, List.mem_cons, List.not_mem_nil, or_false] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      simp [hF, coeff_add, coeff_monomial, mono_eq_iff]

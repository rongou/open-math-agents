import OMAStatements.S_mo_141895
import Mathlib

namespace OMA.W247b

open Polynomial

noncomputable def Q (m : ℚ) : ℚ[X] := X ^ 2 + C m

theorem cc_eval (a b c : ℚ[X]) (t : ℚ) :
    (OMA.S_mo_141895.curveCoefficient a b c).eval t =
      1 / 4 * ((a.eval t) ^ 6 + (b.eval t) ^ 6 + (c.eval t) ^ 6 -
        2 * (a.eval t) ^ 3 * (b.eval t) ^ 3 - 2 * (b.eval t) ^ 3 * (c.eval t) ^ 3 -
        2 * (c.eval t) ^ 3 * (a.eval t) ^ 3) := by
  simp [OMA.S_mo_141895.curveCoefficient, OMA.S_mo_141895.coefficient]

theorem cc_Q (m s : ℚ) :
    OMA.S_mo_141895.curveCoefficient (Q m) 0 (C s * Q m) = C ((s ^ 3 - 1) ^ 2 / 4) * Q m ^ 6 := by
  apply Polynomial.funext
  intro t
  rw [cc_eval]
  simp [Q]
  ring

theorem natDeg_Q (m r : ℚ) (hr : r ≠ 0) : (C r * Q m ^ 6).natDegree = 12 := by
  rw [natDegree_C_mul hr, natDegree_pow, Q, natDegree_X_pow_add_C]

theorem new_Q (m s : ℚ) (hm : m ≠ 0) (hs : (s ^ 3 - 1) ^ 2 / 4 ≠ 0)
    (hk : OMA.S_mo_141895.curveCoefficient (Q m) 0 (C s * Q m) ≠ OMA.S_mo_141895.kihara) :
    OMA.S_mo_141895.IsNewExample m (Q m) 0 (C s * Q m) := by
  refine ⟨?_, ?_, hk, ?_⟩
  · rw [cc_Q]; exact natDeg_Q m _ hs
  · rw [cc_Q, coeff_zero_eq_eval_zero]
    simp [Q]
    exact ⟨by simpa using hs, hm⟩
  · intro t ht
    rw [cc_Q]
    simp [Q]
    field_simp
    ring

theorem part1 : ∀ m : ℚ, m ≠ 0 → ∃ a b c : ℚ[X], OMA.S_mo_141895.IsNewExample m a b c := by
  intro m hm
  by_cases h2 : OMA.S_mo_141895.curveCoefficient (Q m) 0 (C 2 * Q m) = OMA.S_mo_141895.kihara
  · refine ⟨Q m, 0, C 3 * Q m, new_Q m 3 hm (by norm_num) ?_⟩
    intro h3
    rw [← h3, cc_Q, cc_Q] at h2
    have := congrArg (Polynomial.eval 0) h2
    simp [Q] at this
    norm_num at this
    exact hm this
  · exact ⟨Q m, 0, C 2 * Q m, new_Q m 2 hm (by norm_num) h2⟩

end OMA.W247b

namespace OMA.W247b

open Polynomial

noncomputable def ka : ℚ[X] := 24 * X ^ 3 - 49
noncomputable def kb : ℚ[X] := 24 * X ^ 3 + 16
noncomputable def kc : ℚ[X] := 39

noncomputable def P12 : ℚ[X] := 12615782400 * X ^ 12 - 37973505024 * X ^ 9 +
  57965723712 * X ^ 6 - 60300519552 * X ^ 3 + 31812289600

theorem kk_eq : OMA.S_mo_141895.curveCoefficient ka kb kc = C (1 / 4) * P12 := by
  apply Polynomial.funext
  intro t
  rw [cc_eval]
  simp [ka, kb, kc, P12]
  ring

theorem kk_eval (t : ℚ) : (OMA.S_mo_141895.curveCoefficient ka kb kc).eval t =
    1 / 4 * (12615782400 * t ^ 12 - 37973505024 * t ^ 9 +
      57965723712 * t ^ 6 - 60300519552 * t ^ 3 + 31812289600) := by
  rw [kk_eq]; simp [P12]

theorem P12_deg : P12.natDegree = 12 := by
  unfold P12
  compute_degree!

noncomputable def coefR (A B C : ℚ) : ℚ :=
  1 / 4 * (A ^ 6 + B ^ 6 + C ^ 6 - 2 * A ^ 3 * B ^ 3 - 2 * B ^ 3 * C ^ 3 - 2 * C ^ 3 * A ^ 3)

theorem sym (t : ℚ) (ht : t ≠ 0) :
    coefR ((24 * (7 / 6 / t) ^ 3 - 49) * (t ^ 2 / (7 / 6)))
      ((24 * (7 / 6 / t) ^ 3 + 16) * (t ^ 2 / (7 / 6))) (39 * (t ^ 2 / (7 / 6))) =
    coefR (24 * t ^ 3 - 49) (24 * t ^ 3 + 16) 39 := by
  unfold coefR
  field_simp
  ring

theorem part2_new : OMA.S_mo_141895.IsNewExample (7 / 6) ka kb kc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kk_eq, natDegree_C_mul (by norm_num), P12_deg]
  · rw [coeff_zero_eq_eval_zero, kk_eval]; norm_num
  · intro h
    have := congrArg (Polynomial.eval 1) h
    rw [kk_eval] at this
    simp [OMA.S_mo_141895.kihara, OMA.S_mo_141895.curveCoefficient,
      OMA.S_mo_141895.coefficient] at this
    norm_num at this
  · intro t ht
    simp only [kk_eval]
    field_simp
    ring

theorem part2 : ∃ m : ℚ, m ≠ 0 ∧ m ≠ 14 / 3 ∧ ∃ a b c : ℚ[X],
    OMA.S_mo_141895.IsNewExample m a b c ∧
      (∀ t : ℚ, t ≠ 0 → ∀ i : Fin 6, ∃ y : ℚ,
        y ^ 2 = OMA.S_mo_141895.xCoordinates m a b c t i ^ 3 +
          (OMA.S_mo_141895.curveCoefficient a b c).eval t) ∧
      ∃ t : ℚ, t ≠ 0 ∧ (OMA.S_mo_141895.curveCoefficient a b c).eval t ≠ 0 ∧
        Function.Injective (OMA.S_mo_141895.xCoordinates m a b c t) := by
  refine ⟨7 / 6, by norm_num, by norm_num, ka, kb, kc, part2_new, ?_, 1, one_ne_zero, ?_, ?_⟩
  · intro t ht i
    rw [cc_eval]
    simp only [OMA.S_mo_141895.xCoordinates, ka, kb, kc]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases i <;> simp
    · exact ⟨((24 * t ^ 3 - 49) ^ 3 + (24 * t ^ 3 + 16) ^ 3 - 39 ^ 3) / 2, by ring⟩
    · exact ⟨((24 * t ^ 3 + 16) ^ 3 + 39 ^ 3 - (24 * t ^ 3 - 49) ^ 3) / 2, by ring⟩
    · exact ⟨(39 ^ 3 + (24 * t ^ 3 - 49) ^ 3 - (24 * t ^ 3 + 16) ^ 3) / 2, by ring⟩
    · refine ⟨(((24 * (7 / 6 / t) ^ 3 - 49) * (t ^ 2 / (7 / 6))) ^ 3 + ((24 * (7 / 6 / t) ^ 3 + 16) * (t ^ 2 / (7 / 6))) ^ 3 - (39 * (t ^ 2 / (7 / 6))) ^ 3) / 2, ?_⟩
      have := sym t ht
      unfold coefR at this
      linear_combination this
    · refine ⟨(((24 * (7 / 6 / t) ^ 3 + 16) * (t ^ 2 / (7 / 6))) ^ 3 + (39 * (t ^ 2 / (7 / 6))) ^ 3 - ((24 * (7 / 6 / t) ^ 3 - 49) * (t ^ 2 / (7 / 6))) ^ 3) / 2, ?_⟩
      have := sym t ht
      unfold coefR at this
      linear_combination this
    · refine ⟨((39 * (t ^ 2 / (7 / 6))) ^ 3 + ((24 * (7 / 6 / t) ^ 3 - 49) * (t ^ 2 / (7 / 6))) ^ 3 - ((24 * (7 / 6 / t) ^ 3 + 16) * (t ^ 2 / (7 / 6))) ^ 3) / 2, ?_⟩
      have := sym t ht
      unfold coefR at this
      linear_combination this
  · rw [kk_eval]; norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_141895.xCoordinates, ka, kb, kc] at h ⊢
    all_goals norm_num at h

end OMA.W247b

theorem OMA.solution : type_of% @OMA.S_mo_141895.main :=
  ⟨OMA.W247b.part1, OMA.W247b.part2⟩

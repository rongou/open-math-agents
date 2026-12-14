import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R2

/-!
# Proof of OpenQuantumProblem23.sicPOVMs.R2.H1 (Hoggar's 1998 Theorem)

Credit: @bigdegenenergy

We prove `HasSICPOVM 8` via the 3-qubit Pauli covariance theorem
`OMA.R_OpenQuantumProblem23_sicPOVMs_R2.hasSICPOVM_of_pauli_fiducial` with Hoggar's fiducial vector
`w : (Fin 3 → ZMod 2) → ℂ` given by `w 0 = -1 + 2i` and `w j = 1` for `j ≠ 0`.
-/

namespace OMA.P_OpenQuantumProblem23_sicPOVMs_R2_H1

open OpenQuantumProblem23 OMA.R_OpenQuantumProblem23_sicPOVMs_R2
open scoped BigOperators

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma fin_zmod2_add_eq_zero_iff (j a : Fin 3 → ZMod 2) : j + a = 0 ↔ j = a := by
  constructor
  · intro h
    ext r
    have hr : j r + a r = 0 := congrFun h r
    calc
      j r = j r + (a r + a r) := by rw [zmod2_add_self, add_zero]
      _ = (j r + a r) + a r := by ring
      _ = a r := by rw [hr, zero_add]
  · rintro rfl
    ext r
    exact zmod2_add_self (j r)

private lemma pauli_char_sum_zero {b : Fin 3 → ZMod 2} (hb : b ≠ 0) :
    ∑ j : Fin 3 → ZMod 2, (if (∑ r : Fin 3, b r * j r) = 0 then (1 : ℂ) else -1) = 0 := by
  have hex : ∃ r₀ : Fin 3, b r₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  rcases hex with ⟨r₀, hr₀⟩
  have hbr₀ : b r₀ = 1 := zmod2_eq_one_of_ne_zero hr₀
  let e : Fin 3 → ZMod 2 := Pi.single r₀ 1
  let f : (Fin 3 → ZMod 2) → ℂ := fun j =>
    if (∑ r : Fin 3, b r * j r) = 0 then (1 : ℂ) else -1
  have hflip : ∀ j : Fin 3 → ZMod 2, f (j + e) = -f j := by
    intro j
    have hdot : (∑ r : Fin 3, b r * (j r + e r)) = (∑ r : Fin 3, b r * j r) + 1 := by
      have hterm : ∀ r : Fin 3, b r * (j r + e r) = b r * j r + b r * e r := fun r => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsingle : ∑ r : Fin 3, b r * e r = 1 := by
        have hfun : (fun r : Fin 3 => b r * e r) = Pi.single r₀ (b r₀ * 1) := by
          ext r
          by_cases hr : r = r₀
          · subst hr; simp [e]
          · simp [e, hr]
        rw [hfun, Finset.sum_pi_single']
        simp [hbr₀]
      rw [hsingle]
    simp only [f, Pi.add_apply, hdot]
    by_cases hs : (∑ r : Fin 3, b r * j r) = 0
    · rw [if_pos hs, hs, zero_add, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
    · have hs1 : (∑ r : Fin 3, b r * j r) = 1 := zmod2_eq_one_of_ne_zero hs
      rw [if_neg hs, hs1, if_pos (by decide : (1 + 1 : ZMod 2) = 0)]
      norm_num
  have hsum_eq : ∑ j : Fin 3 → ZMod 2, f j = ∑ j : Fin 3 → ZMod 2, f (j + e) :=
    (Fintype.sum_equiv (Equiv.addRight e) (fun j => f (j + e)) (fun j => f j)
      (fun _ => rfl)).symm
  have hneg : ∑ j : Fin 3 → ZMod 2, f j = -(∑ j : Fin 3 → ZMod 2, f j) := by
    calc
      ∑ j : Fin 3 → ZMod 2, f j = ∑ j : Fin 3 → ZMod 2, f (j + e) := hsum_eq
      _ = ∑ j : Fin 3 → ZMod 2, -f j := Finset.sum_congr rfl (fun j _ => hflip j)
      _ = -(∑ j : Fin 3 → ZMod 2, f j) := by simp
  have h2 : (2 : ℂ) * ∑ j : Fin 3 → ZMod 2, f j = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma pauli_char_sum_zero_b :
    ∑ _j : Fin 3 → ZMod 2, (1 : ℂ) = 8 := by
  simp

theorem hoggar_sic : HasSICPOVM 8 := by
  let w : (Fin 3 → ZMod 2) → ℂ := fun j => if j = 0 then -1 + 2 * Complex.I else 1
  have hw0 : w 0 = -1 + 2 * Complex.I := if_pos rfl
  have hw_ne : ∀ {j : Fin 3 → ZMod 2}, j ≠ 0 → w j = 1 := fun hj => if_neg hj
  have hnorm0 : Complex.normSq (w 0) = 5 := by
    rw [hw0, Complex.normSq_apply]
    simp
    norm_num
  have hnorm_ne : ∀ {j : Fin 3 → ZMod 2}, j ≠ 0 → Complex.normSq (w j) = 1 := fun hj => by
    rw [hw_ne hj]
    simp
  have h8 : HasSICPOVM (2 ^ 3) := by
    refine hasSICPOVM_of_pauli_fiducial 3 w 12 (by norm_num) ?_ ?_
    · have hdecomp : ∀ k : Fin 3 → ZMod 2,
          Complex.normSq (w k) = 1 + (if k = 0 then (4 : ℝ) else 0) := by
        intro k
        by_cases hk : k = 0
        · subst hk; rw [hnorm0]; simp; norm_num
        · rw [hnorm_ne hk, if_neg hk, add_zero]
      simp_rw [hdecomp, Finset.sum_add_distrib]
      have hconst : ∑ _k : Fin 3 → ZMod 2, (1 : ℝ) = 8 := by simp
      have hdelta : ∑ k : Fin 3 → ZMod 2, (if k = 0 then (4 : ℝ) else 0) = 4 := by simp
      rw [hconst, hdelta]
      norm_num
    · intro a b hab
      have htarget : (12 : ℝ) ^ 2 * sicOverlapSq (2 ^ 3) = 16 := by
        simp [sicOverlapSq]
        norm_num
      rw [htarget]
      let χ : (Fin 3 → ZMod 2) → ℂ :=
        fun j => if (∑ r : Fin 3, b r * j r) = 0 then (1 : ℂ) else -1
      have hχ0 : χ 0 = 1 := by simp [χ]
      change Complex.normSq (∑ j : Fin 3 → ZMod 2, χ j * (star (w j) * w (j + a))) = 16
      by_cases ha : a = 0
      · subst ha
        have hb : b ≠ 0 := fun hb0 => hab (Prod.ext rfl hb0)
        have hterm : ∀ j : Fin 3 → ZMod 2,
            χ j * (star (w j) * w (j + 0)) = χ j + (if j = 0 then 4 * χ j else 0) := by
          intro j
          rw [add_zero]
          by_cases hj : j = 0
          · subst hj
            have hmul : star (w 0) * w 0 = (5 : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, hnorm0]
              norm_num
            rw [hmul, if_pos rfl]
            ring
          · rw [hw_ne hj, if_neg hj, star_one]
            ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsum1 : ∑ j : Fin 3 → ZMod 2, χ j = 0 := pauli_char_sum_zero hb
        have hsum2 : ∑ j : Fin 3 → ZMod 2, (if j = 0 then 4 * χ j else 0) = 4 := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_univ 0) h),
            if_pos rfl, hχ0]
          ring
        rw [hsum1, hsum2, zero_add]
        norm_num
      · have hterm : ∀ j : Fin 3 → ZMod 2,
            χ j * (star (w j) * w (j + a)) =
              χ j + (if j = 0 then (-2 - 2 * Complex.I) * χ j else 0) +
                (if j = a then (-2 + 2 * Complex.I) * χ j else 0) := by
          intro j
          by_cases hj0 : j = 0
          · subst hj0
            have hja : (0 : Fin 3 → ZMod 2) + a ≠ 0 := by simpa using ha
            rw [hw0, hw_ne hja, if_pos rfl, if_neg (Ne.symm ha)]
            have hstar0 : star (-1 + 2 * Complex.I) = -1 - 2 * Complex.I := by
              simp
              ring
            rw [hstar0]
            ring
          · by_cases hja : j = a
            · subst hja
              have hj_add : j + j = 0 := (fin_zmod2_add_eq_zero_iff j j).mpr rfl
              rw [hw_ne hj0, hj_add, hw0, if_neg hj0, if_pos rfl, star_one]
              ring
            · have hja0 : j + a ≠ 0 := by
                intro h
                exact hja ((fin_zmod2_add_eq_zero_iff j a).mp h)
              rw [hw_ne hj0, hw_ne hja0, if_neg hj0, if_neg hja, star_one]
              ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsum2 : ∑ j : Fin 3 → ZMod 2, (if j = 0 then (-2 - 2 * Complex.I) * χ j else 0) =
            -2 - 2 * Complex.I := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_univ 0) h),
            if_pos rfl, hχ0]
          ring
        have hsum3 : ∑ j : Fin 3 → ZMod 2, (if j = a then (-2 + 2 * Complex.I) * χ j else 0) =
            (-2 + 2 * Complex.I) * χ a := by
          rw [Finset.sum_eq_single a (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_univ a) h),
            if_pos rfl]
        rw [hsum2, hsum3]
        by_cases hb : b = 0
        · have hχ_one : ∀ j : Fin 3 → ZMod 2, χ j = 1 := fun j => by simp [χ, hb]
          have hsum1 : ∑ j : Fin 3 → ZMod 2, χ j = 8 := by
            simp_rw [hχ_one]
            exact pauli_char_sum_zero_b
          rw [hsum1, hχ_one a]
          have hval : (8 : ℂ) + (-2 - 2 * Complex.I) + (-2 + 2 * Complex.I) * 1 = 4 := by ring
          rw [hval]
          norm_num
        · have hsum1 : ∑ j : Fin 3 → ZMod 2, χ j = 0 := pauli_char_sum_zero hb
          rw [hsum1, zero_add]
          dsimp [χ]
          split_ifs
          · have hval : (-2 - 2 * Complex.I) + (-2 + 2 * Complex.I) * 1 = -4 := by ring
            rw [hval]
            norm_num
          · have hval : (-2 - 2 * Complex.I) + (-2 + 2 * Complex.I) * (-1) = -4 * Complex.I := by
              ring
            rw [hval, Complex.normSq_apply]
            simp
            norm_num
  simpa using h8

end OMA.P_OpenQuantumProblem23_sicPOVMs_R2_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem23_sicPOVMs_R2.H1 :=
  OMA.P_OpenQuantumProblem23_sicPOVMs_R2_H1.hoggar_sic

import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Step Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Matrix Hadamard
open scoped BigOperators


namespace OMA.AuxStep

lemma paley (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hc : Fintype.card F = q) (hq : q % 4 = 3) :
    ∃ A, Hadamard.IsHadamard' (n := q + 1) A := by
  let c (x : F) : ℝ := quadraticChar F x
  have cz : c 0 = 0 := by simp [c]
  have co : c 1 = 1 := by simp [c]
  have cm (x y : F) : c (x * y) = c x * c y := by simp only [c, map_mul, Int.cast_mul]
  have cn (x : F) : c (-x) = -c x := by
    have h : quadraticChar F (-1) = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, hc]
      exact not_not.mpr hq
    rw [← neg_one_mul, cm]
    simp only [c, h, Int.cast_neg, Int.cast_one, neg_one_mul]
  have cs : ∑ x, c x = 0 := by
    have h := Equiv.sum_comp (Equiv.neg F) c
    change (∑ x, c (-x)) = _ at h
    simp_rw [cn, Finset.sum_neg_distrib] at h
    linarith
  have corr (i j : F) (hij : i ≠ j) :
      ∑ x, c (x - i) * c (x - j) = -1 := by
    let e := (Equiv.subRight i).trans ((Equiv.inv F).trans
      ((Equiv.mulLeft₀ (i-j) (sub_ne_zero.mpr hij)).trans (Equiv.addLeft 1)))
    have he (x : F) : c (x-i) * c (x-j) = c (e x) - if x = i then 1 else 0 := by
      change _ = c (1 + (i-j) * (x-i)⁻¹) - _
      by_cases hx : x = i
      · simp [hx, cz, co]
      have ht := sub_ne_zero.mpr hx
      have hh : c ((x-i)^2) = 1 := by
        simp only [c, quadraticChar_sq_one' ht, Int.cast_one]
      rw [if_neg hx, sub_zero, ← cm, show (x-i)*(x-j) =
        (x-i)^2 * (1 + (i-j) * (x-i)⁻¹) by field_simp; ring, cm, hh, one_mul]
    simp_rw [he, Finset.sum_sub_distrib]
    rw [e.sum_comp c, cs]
    simp
  let b (x i : F) := c (x-i) - if x = i then 1 else 0
  have bs (i : F) : ∑ x, b x i = -1 := by
    have h : (∑ x, c (x-i)) = 0 := ((Equiv.subRight i).sum_comp c).trans cs
    simp [b, Finset.sum_sub_distrib, h]
  have bb (i j : F) (hij : i ≠ j) : ∑ x, b x i * b x j = -1 := by
    have h : c (j-i) = -c (i-j) := by rw [← neg_sub i j, cn]
    simp [b, sub_mul, mul_sub, Finset.sum_sub_distrib, corr i j hij, Ne.symm hij, h]
  let A : Matrix (Option F) (Option F) ℝ := fun x i =>
    match x, i with
    | some y, some j => b y j
    | _, _ => 1
  have pm (x i : Option F) : A x i ∈ ({1, -1} : Finset ℝ) := by
    cases x with
    | none => simp [A]
    | some x =>
      cases i with
      | none => simp [A]
      | some i =>
        by_cases hx : x = i
        · simp [A, b, hx, cz]
        simp only [A, b, if_neg hx, sub_zero, Finset.mem_insert, Finset.mem_singleton]
        unfold c
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx) with h | h <;> rw [h] <;> simp
  have card : Fintype.card (Option F) = q + 1 := by simp [hc]
  have dot (i j : Option F) : (∑ x, A x i * A x j) =
      if i = j then ((q+1 : ℕ) : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      have sq (x : Option F) : A x i * A x i = 1 := by
        have hp := pm x i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with he | he <;> rw [he] <;> norm_num
      simp only [sq, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, mul_one, if_true]
    rw [if_neg h, Fintype.sum_option]
    rcases i with _ | i <;> rcases j with _ | j
    · exact (h rfl).elim
    · simp [A, bs]
    · simp [A, bs]
    · simp [A, bb i j (fun he => h (congrArg some he))]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨A.submatrix e e, fun i j => pm (e i) (e j), ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change (∑ x, A (e x) (e i) * A (e x) (e j)) = _
  rw [e.sum_comp (fun x => A x (e i) * A x (e j)), dot, ← Matrix.diagonal_natCast]
  simp [Matrix.diagonal_apply, e.injective.eq_iff]

end OMA.AuxStep

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1.H2 := by
  classical
  intro q hq h
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p n)
  apply OMA.AuxStep.paley (GaloisField p n) _ _ h
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']

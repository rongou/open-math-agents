import OMAStatements.S_mo_180217
import Mathlib

-- Problem: mo-180217
-- Upstream: https://mathoverflow.net/questions/180217
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_180217
open OMA.S_mo_180217 Polynomial

theorem fallingPoly_eq_zero (d : Nat) (x : Int) :
    fallingPoly d x = 0 ↔ ∃ k : Nat, k < d ∧ x = (k : Int) := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    simp only [fallingPoly, mul_eq_zero, ih, sub_eq_zero]
    constructor
    · rintro (⟨k, hk, rfl⟩ | h)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨d, by omega, h⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr (by rw [h])

theorem foldl_eq {n : Nat} (f : Fin n → Int) (l : List (Fin n)) (a : Int) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem eval_eq (n : Nat) (c0 : Int) (c : Fin n → Int) (t : Int) :
    affineLinearEval n c0 c (ratNormalEmbed n t) =
      (C c0 + ∑ i : Fin n, C (c i) * X ^ (i.1 + 1)).eval t := by
  simp only [affineLinearEval, foldl_eq, ratNormalEmbed, eval_add, eval_C, eval_finsetSum,
    eval_mul, eval_pow, eval_X]
  rw [Fin.sum_univ_def]

theorem coeff_poly (n : Nat) (c0 : Int) (c : Fin n → Int) (m : Nat) :
    (C c0 + ∑ i : Fin n, C (c i) * X ^ (i.1 + 1)).coeff m =
      (if m = 0 then c0 else 0) + ∑ i : Fin n, if m = i.1 + 1 then c i else 0 := by
  simp only [coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]

end OMA.Aux_mo_180217

theorem OMA.solution : type_of% @OMA.S_mo_180217.main := by
  open OMA.S_mo_180217 OMA.Aux_mo_180217 Polynomial in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d
    exact ⟨fun t => rfl, fun t => rfl, fun p hp => Prod.ext rfl hp.symm⟩
  · rintro d ⟨x, y⟩
    simp only [fallingCurve, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      obtain ⟨k, hk, rfl⟩ := (fallingPoly_eq_zero d x).mp h1.symm
      exact ⟨k, hk, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨((fallingPoly_eq_zero d k).mpr ⟨k, hk, rfl⟩).symm, rfl⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro c0 c h
      have hP : (C c0 + ∑ i : Fin n, C (c i) * X ^ (i.1 + 1) : ℤ[X]) = 0 := by
        apply Polynomial.funext
        intro t
        rw [← eval_eq, eval_zero]
        exact h _ ⟨t, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun P => P.coeff 0) hP
        simp only [coeff_poly, coeff_zero] at this
        simpa using this
      · have := congrArg (fun P => P.coeff (i.1 + 1)) hP
        simp only [coeff_poly, coeff_zero] at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj
          rw [if_neg]
          intro h'
          exact hj (Fin.ext (by omega))
        · simp
    · set Q : ℤ[X] := ∏ j ∈ Finset.range n, (X - C (j : ℤ)) with hQ
      have hdeg : Q.natDegree = n := by
        rw [hQ, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hQsum : Q = C (Q.coeff 0) + ∑ i : Fin n, C (Q.coeff (i.1 + 1)) * X ^ (i.1 + 1) := by
        conv_lhs => rw [as_sum_range' Q (n + 1) (by omega)]
        rw [Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
          (fun i => C (Q.coeff (i + 1)) * X ^ (i + 1)) n]
        simp only [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [C_mul_X_pow_eq_monomial]
      have key : ∀ t : Int, affineLinearEval n (Q.coeff 0) (fun i => Q.coeff (i.1 + 1))
          (ratNormalEmbed n t) = 0 ↔ ∃ k : Nat, k < n ∧ t = (k : Int) := by
        intro t
        rw [eval_eq, ← hQsum, hQ, eval_prod, Finset.prod_eq_zero_iff]
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_range]
      refine ⟨Q.coeff 0, fun i => Q.coeff (i.1 + 1), ?_, key⟩
      by_contra hc
      push Not at hc
      have h1 := (key n).mp (by
        rw [eval_eq, hc.1]
        simp [hc.2])
      obtain ⟨k, hk, hk'⟩ := h1
      omega
  · rintro ⟨x, y⟩
    simp only [planeHyperbola, Prod.mk.injEq]
    constructor
    · constructor
      · rintro ⟨h1, rfl⟩
        rcases mul_self_eq_one_iff.mp h1 with h | h
        · left; exact ⟨h, h⟩
        · right; exact ⟨h, h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    · constructor
      · rintro ⟨h1, rfl⟩
        simp at h1
        exact ⟨h1, rfl⟩
      · rintro ⟨rfl, rfl⟩; norm_num
  · intro R _ h1 p ⟨hp, h0⟩
    simp only [planeHyperbola] at hp
    rw [h0, mul_zero] at hp
    exact h1 hp.symm
  · intro R _ p
    obtain ⟨x, y, z⟩ := p
    simp only [twistedCubicEqs, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp only [true_and]
      ring
    · rintro ⟨-, h2, h3⟩
      exact ⟨h2, by rw [h3, h2]; ring⟩
  · rintro ⟨x, y, z⟩
    simp only [twistedCubicEqs, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      have : x * (x - 1) * (x - 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · subst h''; left; norm_num
        · have : x = 1 := by linarith
          subst this; right; left; norm_num
      · have : x = 2 := by linarith
        subst this; right; right; norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · intro R _ y z
    simp [homogQuadric1, homogQuadric2]

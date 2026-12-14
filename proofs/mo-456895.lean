import OMAStatements.S_mo_456895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456895.main := by
  intro p hp k hk a ha
  have := Fact.mk hp
  have hp2 := hp.two_le
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := by
    rcases k with _ | _ | m
    · simp at hk; omega
    · simp at hk; omega
    · exact ⟨m, rfl⟩
  have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp4 : p % 4 = 3 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  set f : ZMod p → ZMod p := fun x => x ^ 3 + a * x with hf
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (f x) = 0 := by
    have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) (f x)
        = ∑ x : ZMod p, quadraticChar (ZMod p) (f (-x)) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun x => by simp)).symm
    have h2 : ∀ x, quadraticChar (ZMod p) (f (-x)) = - quadraticChar (ZMod p) (f x) := by
      intro x
      have : f (-x) = (-1) * f x := by simp only [hf]; ring
      rw [this, map_mul, hneg]; ring
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  have hcard : (Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + a * q.1} : ℤ)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← quadraticChar_card_sqrts hF (f x)]
    simp only [Finset.sum_boole, Set.toFinset_ofPred, hf]
  rw [Finset.sum_add_distrib, hS] at hcard
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    zero_add] at hcard
  have : Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + a * q.1} = p := by
    exact_mod_cast hcard
  rw [Nat.card_eq_fintype_card, this]; omega

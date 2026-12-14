import OMAStatements.S_mo_427266
import Mathlib
open Polynomial OMA.S_mo_427266
 theorem OMA.solution : type_of% @OMA.S_mo_427266.main := by
  constructor
  · refine ⟨X^2 + 1, ?_, ?_, ?_⟩
    · simpa using (monic_X_pow_add_C (R := ℤ) (n := 2) 1 (by decide) )
    · simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one]
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [← C_1, natDegree_X_pow_add_C]; decide
      · intro x hx
        simp [Polynomial.IsRoot] at hx
        nlinarith [sq_nonneg x]
    · intro N
      obtain ⟨p,hp,hN,hm⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (N+2) (by decide)
      haveI : Fact p.Prime := ⟨hp⟩
      change p % 4 = 1 % 4 at hm
      obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
      have hsq : a^2 + 1 = 0 := by rw [pow_two, ← ha]; ring
      have htwo : (2 : ZMod p) ≠ 0 := by
        change ((2 : ℕ) : ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      refine ⟨p, by omega, hp, X-C a, X-C (-a), ?_, ?_, ?_⟩
      · refine ⟨monic_X_sub_C _, irreducible_X_sub_C _, dvd_iff_isRoot.mpr ?_⟩
        simpa [Polynomial.IsRoot] using hsq
      · refine ⟨monic_X_sub_C _, irreducible_X_sub_C _, dvd_iff_isRoot.mpr ?_⟩
        simpa [Polynomial.IsRoot] using hsq
      · intro h
        have e := congrArg (fun q : (ZMod p)[X] => q.eval 0) h
        simp at e
        have hz : (2 : ZMod p)*a = 0 := by linear_combination -e
        rcases mul_eq_zero.mp hz with h|h
        · exact htwo h
        · simp [h] at hsq
  · refine ⟨X, monic_X, by simpa using (irreducible_X (R := ℚ)), ?_⟩
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨X, ⟨monic_X, irreducible_X, by simp⟩, ?_⟩
    rintro g ⟨hg, hi, hd⟩
    simp only [map_X] at hd
    have ha := (normalize_eq_normalize_iff.mpr ⟨hd, (hi.associated_of_dvd irreducible_X hd).symm.dvd⟩)
    simpa only [hg.normalize_eq_self, monic_X.normalize_eq_self] using ha

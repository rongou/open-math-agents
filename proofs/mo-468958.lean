import OMAStatements.S_mo_468958
import Mathlib

namespace OMA.P_mo_468958

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) (ZMod 2)

theorem two_eq : (2 : P) = 0 := by
  have := CharP.cast_eq_zero P 2
  exact_mod_cast this

theorem allInt (S : Subalgebra (ZMod 2) P) (h0 : IsIntegral S (X 0 : P))
    (h1 : IsIntegral S (X 1 : P)) : Algebra.IsIntegral S P := by
  constructor
  intro a
  have ha : a ∈ Algebra.adjoin (ZMod 2) (Set.range (X : Fin 2 → P)) := by
    rw [MvPolynomial.adjoin_range_X]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact h0
    · exact h1
  | algebraMap r =>
    have : (algebraMap (ZMod 2) P r) = algebraMap S P (algebraMap (ZMod 2) S r) := rfl
    rw [this]; exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem intOf (S : Subalgebra (ZMod 2) P) (x c : P) (hc : c ∈ S) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = c) : IsIntegral S x := by
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨c, hc⟩, Polynomial.monic_X_pow_sub_C _ hn, ?_⟩
  simp [Polynomial.eval₂_sub, h]

theorem indep_of (v : Fin 2 → P) (h0 : IsIntegral (Algebra.adjoin (ZMod 2) (Set.range v)) (X 0 : P))
    (h1 : IsIntegral (Algebra.adjoin (ZMod 2) (Set.range v)) (X 1 : P)) :
    AlgebraicIndependent (ZMod 2) v := by
  have := allInt _ h0 h1
  have : Algebra.IsAlgebraic (Algebra.adjoin (ZMod 2) (Set.range v)) P :=
    Algebra.IsIntegral.isAlgebraic
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (ZMod 2) v
    (by rw [MvPolynomial.trdeg_of_isDomain]; simp)).1

end OMA.P_mo_468958

open MvPolynomial OMA.P_mo_468958 in
theorem OMA.solution : type_of% @OMA.S_mo_468958.main := by
  have hT := two_eq
  refine ⟨?_, ?_, ?_⟩
  · have m1 : OMA.S_mo_468958.f1 ∈ Algebra.adjoin (ZMod 2) (Set.range ![OMA.S_mo_468958.f1, OMA.S_mo_468958.g]) :=
      Algebra.subset_adjoin ⟨0, rfl⟩
    have m2 : OMA.S_mo_468958.g ∈ Algebra.adjoin (ZMod 2) (Set.range ![OMA.S_mo_468958.f1, OMA.S_mo_468958.g]) :=
      Algebra.subset_adjoin ⟨1, rfl⟩
    apply indep_of
    · exact intOf _ _ _ m2 2 (by norm_num) (by simp [OMA.S_mo_468958.g])
    · refine intOf _ _ _ (Subalgebra.add_mem _ (Subalgebra.pow_mem _ m1 2) m2) 4 (by norm_num) ?_
      simp only [OMA.S_mo_468958.f1, OMA.S_mo_468958.g]
      linear_combination (-(X 0 ^ 2 + X 0 * X 1 ^ 2 : P)) * hT
  · have m1 : OMA.S_mo_468958.f1 ∈ Algebra.adjoin (ZMod 2) (Set.range ![OMA.S_mo_468958.f1, OMA.S_mo_468958.h]) :=
      Algebra.subset_adjoin ⟨0, rfl⟩
    have m2 : OMA.S_mo_468958.h ∈ Algebra.adjoin (ZMod 2) (Set.range ![OMA.S_mo_468958.f1, OMA.S_mo_468958.h]) :=
      Algebra.subset_adjoin ⟨1, rfl⟩
    apply indep_of
    · refine intOf _ _ _ (Subalgebra.add_mem _ (Subalgebra.pow_mem _ m1 2) m2) 2 (by norm_num) ?_
      simp only [OMA.S_mo_468958.f1, OMA.S_mo_468958.h]
      linear_combination (-(X 0 * X 1 ^ 2 + X 1 ^ 4 : P)) * hT
    · exact intOf _ _ _ m2 4 (by norm_num) (by simp [OMA.S_mo_468958.h])
  · intro hind
    have key : aeval (R := ZMod 2) ![OMA.S_mo_468958.f1, OMA.S_mo_468958.f2] (X 1 - X 0 ^ 2 : P) = aeval (R := ZMod 2) ![OMA.S_mo_468958.f1, OMA.S_mo_468958.f2] 0 := by
      simp only [map_sub, map_pow, aeval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        OMA.S_mo_468958.f1, OMA.S_mo_468958.f2, OMA.S_mo_468958.g, OMA.S_mo_468958.h]
      linear_combination (-(X 0 * X 1 ^ 2 : P)) * hT
    have e := hind key
    have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ZMod 2) else 1)) e
    simp at this

import OMAStatements.S_mo_355946
import Mathlib

/-!
The mean lies in the convex hull (it is a center of mass with weights `1`), so the midpoint of
`f x s` and the mean does too. The mean is permutation invariant (`Equiv.sum_comp`). Writing
`T y = T.linear y + T 0`, the mean of `T ∘ x` is `T.linear (mean x) + T 0` (as `n ≠ 0`), and the
affine identity reduces to a module identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355946.main := by
  intro E S _ _ n hn f hconv hperm haff
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmean : ∀ x : Fin n → E, OMA.S_mo_355946.arithMean x ∈ convexHull ℝ (Set.range x) := by
    intro x
    have e : OMA.S_mo_355946.arithMean x = Finset.univ.centerMass (fun _ => (1 : ℝ)) x := by
      simp [Finset.centerMass, OMA.S_mo_355946.arithMean]
    rw [e]
    apply Finset.centerMass_mem_convexHull
    · intros
      exact zero_le_one
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      exact Nat.cast_pos.2 hn
    · intro i _
      exact Set.mem_range_self i
  refine ⟨fun x s => ?_, fun x σ s => ?_, fun x T s => ?_⟩
  · exact convex_convexHull ℝ _ (hconv x s) (hmean x) (by norm_num) (by norm_num) (by norm_num)
  · have hm : OMA.S_mo_355946.arithMean (x ∘ σ) = OMA.S_mo_355946.arithMean x := by
      unfold OMA.S_mo_355946.arithMean
      rw [show ∑ i, (x ∘ σ) i = ∑ i, x i from Equiv.sum_comp σ x]
    rw [hperm, hm]
  · rw [haff]
    have hT : ∀ y, T y = T.linear y + T 0 := fun y => by simpa using T.map_vadd 0 y
    have hm : OMA.S_mo_355946.arithMean (T ∘ x) =
        T.linear (OMA.S_mo_355946.arithMean x) + T 0 := by
      unfold OMA.S_mo_355946.arithMean
      simp only [Function.comp_apply]
      rw [Finset.sum_congr rfl (fun i _ => hT (x i)), Finset.sum_add_distrib, map_smul, map_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    rw [hm, hT (f x s),
      hT ((1 / 2 : ℝ) • f x s + (1 / 2 : ℝ) • OMA.S_mo_355946.arithMean x),
      map_add, map_smul, map_smul]
    module

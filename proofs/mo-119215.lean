import OMAStatements.S_mo_119215
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  classical
  constructor
  · intro hinv i j
    by_cases hij : i = j
    · rw [hij]
    · have hpow_eq : ∀ t : k, t ≠ 0 → t ^ a i = t ^ a j := by
        intro t ht
        let v : Fin n → k := Pi.single i 1 + Pi.single j 1
        let ξ : Fin n → k := Pi.single i 1 - Pi.single j 1
        have hzero : ∑ m : Fin n, v m * ξ m = 0 := by
          have hterm : ∀ m : Fin n, v m * ξ m =
              (if m = i then (1 : k) else 0) - (if m = j then (1 : k) else 0) := by
            intro m
            by_cases hmi : m = i
            · subst hmi; simp [v, ξ, hij]
            · by_cases hmj : m = j
              · subst hmj; simp [v, ξ, hmi]
              · simp [v, ξ, hmi, hmj]
          simp [hterm]
        have hres := hinv t ht v ξ hzero
        have hterm2 : ∀ m : Fin n, (t ^ a m * v m) * ξ m =
            (if m = i then t ^ a i else 0) - (if m = j then t ^ a j else 0) := by
          intro m
          by_cases hmi : m = i
          · subst hmi; simp [v, ξ, hij]
          · by_cases hmj : m = j
            · subst hmj; simp [v, ξ, hmi]
            · simp [v, ξ, hmi, hmj]
        simp only [hterm2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hres
        exact sub_eq_zero.mp hres
      by_contra hne
      wlog hlt : a i < a j generalizing i j
      · exact this j i (Ne.symm hij) (fun t ht => (hpow_eq t ht).symm) (Ne.symm hne) (by omega)
      let d := a j - a i
      have hd_pos : 0 < d := by omega
      have hroot : ∀ t : k, t ≠ 0 → t ^ d = 1 := by
        intro t ht
        have h1 := hpow_eq t ht
        have h2 : t ^ a i * t ^ d = t ^ a i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, h1]
        exact mul_left_cancel₀ (pow_ne_zero (a i) ht) h2
      let P : Polynomial k := Polynomial.X ^ d - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : Polynomial k => f.coeff d) h0
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, ne_of_gt hd_pos] at hc
      have hinf : ({t : k | t ≠ 0} : Set k).Infinite := by
        have hcompl : ({t : k | t ≠ 0} : Set k) = Set.univ \ {0} := by ext t; simp
        rw [hcompl]
        exact Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0)
      have hsub : ({t : k | t ≠ 0} : Set k) ⊆ (P.roots.toFinset : Set k) := by
        intro t ht
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
          Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        exact sub_eq_zero.mpr (hroot t ht)
      exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  · intro heq t _ v ξ hzero
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let i0 : Fin n := ⟨0, hn⟩
      have hconst : ∀ i : Fin n, (t ^ a i * v i) * ξ i = t ^ a i0 * (v i * ξ i) := by
        intro i
        rw [heq i i0, mul_assoc]
      simp only [hconst, ← Finset.mul_sum, hzero, mul_zero]

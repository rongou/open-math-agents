import OMAStatements.S_mo_362641
import Mathlib

open Polynomial

lemma esymm_diag (k : Type) [Field k] (n j : ℕ) :
    MvPolynomial.aeval (fun _ : Fin n => (X : k[X])) (MvPolynomial.esymm (Fin n) k j)
      = C ((n.choose j : ℕ) : k) * X ^ j := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
  rw [Finset.sum_congr rfl (g := fun _ => (X : k[X]) ^ j)]
  · simp [Finset.card_powersetCard, map_natCast]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    simp [Finset.prod_const, ht.2]

lemma choose_char (p : ℕ) (hp : p.Prime) (k : Type) [Field k] [CharP k p] (v m j : ℕ) :
    (((p ^ v * m).choose j : ℕ) : k) = if p ^ v ∣ j then ((m.choose (j / p ^ v) : ℕ) : k) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((1 + X : k[X]) ^ (p ^ v * m)) = expand k (p ^ v) ((1 + X) ^ m) := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, map_one, expand_X]
  have h2 := congrArg (fun f => Polynomial.coeff f j) h1
  rw [coeff_one_add_X_pow, coeff_expand (pow_pos hp.pos v)] at h2
  rw [h2]
  simp [coeff_one_add_X_pow]

theorem OMA.solution : type_of% @OMA.S_mo_362641.main := by
  intro p hp k _ _ n hn
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ n.factorization p with hq
  set m := n / q with hm
  have hn' : n = q * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hqpos : 0 < q := pow_pos hp.pos _
  simp_rw [esymm_diag]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    simp only
    have key := choose_char p hp k (n.factorization p) m (j.val + 1)
    rw [← hq, ← hn'] at key
    rw [key]
    split_ifs with hd
    · obtain ⟨r, hr⟩ := hd
      rw [hr, pow_mul, ← Polynomial.algebraMap_eq]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
    · rw [map_zero, zero_mul]
      exact Subalgebra.zero_mem _
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hqn : q ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have hmem : C ((n.choose q : ℕ) : k) * X ^ q ∈ Algebra.adjoin k (Set.range (fun j : Fin n =>
        C ((n.choose (j.val + 1) : ℕ) : k) * (X : k[X]) ^ (j.val + 1))) := by
      apply Algebra.subset_adjoin
      refine ⟨⟨q - 1, by omega⟩, ?_⟩
      simp only
      rw [Nat.sub_add_cancel hqpos]
    have hc : ((n.choose q : ℕ) : k) = (m : k) := by
      have key := choose_char p hp k (n.factorization p) m q
      rw [← hq, ← hn'] at key
      rw [key, if_pos dvd_rfl, Nat.div_self hqpos, Nat.choose_one_right]
    have hm0 : (m : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]; exact hpm
    have := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ((m : k)⁻¹)) hmem
    rw [hc, Polynomial.algebraMap_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hm0, C_1, one_mul] at this
    exact this

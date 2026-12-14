import OMAStatements.S_mo_486574

open scoped BigOperators Matrix
open MvPolynomial OMA.S_mo_486574

private theorem affineGenerator_mem {k : Type*} [Field k] {n : ℕ} (i : Fin n) :
    (X (Sum.inl i) * X (Sum.inr i) : AffineCotangent k n) ∈ affineDiagonal k n :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private theorem affineLift_preserves_iff_monomial {k : Type*} [Field k] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) k)ˣ) :
    (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n ↔ Monomial A := by
  let M : Matrix (Fin n) (Fin n) k := A
  let N : Matrix (Fin n) (Fin n) k := ↑A⁻¹
  have hMN : M * N = 1 := A.mul_inv
  change (Algebra.adjoin k (Set.range fun i : Fin n =>
    (X (Sum.inl i) : AffineCotangent k n) * X (Sum.inr i))).map (affineLift A) ≤
      affineDiagonal k n ↔ Monomial A
  simp only [← Algebra.adjoin_image, Algebra.adjoin_le_iff, ← Set.range_comp',
    Set.range_subset_iff, SetLike.mem_coe]
  constructor
  · intro h i
    -- At two distinct coordinate vectors, every diagonal product vanishes.
    have hoff (p q : Fin n) (hpq : p ≠ q) : N p i * M i q = 0 := by
      let v : Fin n ⊕ Fin n → k :=
        Sum.elim (fun l => if l = p then 1 else 0) (fun l => if l = q then 1 else 0)
      have hd : affineDiagonal k n ≤ (aeval v).equalizer (aeval (fun _ => 0)) := by
        apply Algebra.adjoin_le
        rintro _ ⟨l, rfl⟩
        refine (AlgHom.mem_equalizer (aeval v) (aeval (fun _ => 0)) _).mpr ?_
        by_cases hl : l = p
        · subst l
          simp [v, hpq]
        · simp [v, hl]
      have heval := (AlgHom.mem_equalizer _ _ _).mp (hd (h i))
      simpa only [affineLift, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, map_sum,
        aeval_C, Algebra.algebraMap_self, RingHom.id_apply, v, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
        using heval
    have hsum : ∑ j, M i j * N j i = 1 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply_eq] using
        congrArg (fun B : Matrix (Fin n) (Fin n) k => B i i) hMN
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    obtain ⟨hM, hN⟩ := mul_ne_zero_iff.mp hj
    exact ⟨j, hM, fun l hl => (mul_eq_zero.mp (hoff j l hl.symm)).resolve_left hN⟩
  · intro h
    change ∀ i, ∃ j, M i j ≠ 0 ∧ ∀ l, l ≠ j → M i l = 0 at h
    choose σ hnon hzero using h
    -- Row i of the product with the inverse is a multiple of row σ i of the inverse.
    have hsingle (i l : Fin n) :
        M i (σ i) * N (σ i) l = (1 : Matrix (Fin n) (Fin n) k) i l := by
      rw [← hMN, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _) ?_
      intro j _ hj
      rw [hzero i j hj, zero_mul]
    have hdiag (i : Fin n) : M i (σ i) * N (σ i) i = 1 :=
      (hsingle i i).trans (Matrix.one_apply_eq i)
    have hN (i l : Fin n) (hil : i ≠ l) : N (σ i) l = 0 :=
      (mul_eq_zero.mp ((hsingle i l).trans (Matrix.one_apply_ne hil))).resolve_left (hnon i)
    have hσ : Function.Injective σ := by
      intro i l hil
      by_contra hne
      have hz := hN i l hne
      rw [hil] at hz
      have hd := hdiag l
      rw [hz, mul_zero] at hd
      exact zero_ne_one hd
    have hcolumn (i j : Fin n) (hj : j ≠ σ i) : N j i = 0 := by
      obtain ⟨l, rfl⟩ := Finite.surjective_of_injective hσ j
      exact hN l i fun hli => hj (congrArg σ hli)
    intro i
    suffices heq : affineLift A (X (Sum.inl i) * X (Sum.inr i)) =
        X (Sum.inl (σ i)) * X (Sum.inr (σ i)) by
      rw [heq]
      exact affineGenerator_mem (σ i)
    simp only [map_mul, affineLift, aeval_X, Sum.elim_inl, Sum.elim_inr]
    change (∑ j, C (N j i) * X (Sum.inl j)) * (∑ j, C (M i j) * X (Sum.inr j)) = _
    have hmomentum : (∑ j, C (N j i) * X (Sum.inl j) : AffineCotangent k n) =
        C (N (σ i) i) * X (Sum.inl (σ i)) :=
      Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)
        (fun j _ hj => by rw [hcolumn i j hj, map_zero, zero_mul])
    have hbase : (∑ j, C (M i j) * X (Sum.inr j) : AffineCotangent k n) =
        C (M i (σ i)) * X (Sum.inr (σ i)) :=
      Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)
        (fun j _ hj => by rw [hzero i j hj, map_zero, zero_mul])
    rw [hmomentum, hbase, mul_mul_mul_comm, ← C.map_mul, mul_comm (N (σ i) i),
      hdiag, C.map_one, one_mul]

private theorem torusLift_preserves {k : Type*} [Field k] {n : ℕ}
    (E : (Matrix (Fin n) (Fin n) ℤ)ˣ) (c : Multiplicative (Fin n → ℤ) →* kˣ) :
    (torusDiagonal k n).map (torusLift E c) ≤ torusDiagonal k n := by
  rw [Subalgebra.map_le]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  change torusLift E c (X i) ∈ torusDiagonal k n
  rw [torusLift, aevalTower_X]
  apply (torusDiagonal k n).sum_mem
  intro j _
  exact (torusDiagonal k n).mul_mem ((torusDiagonal k n).intCast_mem _)
    (Algebra.subset_adjoin ⟨j, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_486574.main := by
  intro k _ _ _ n
  constructor
  · intro G _
    exact ⟨fun h A hA => (affineLift_preserves_iff_monomial A).mp (h A hA),
      fun h A hA => (affineLift_preserves_iff_monomial A).mpr (h A hA)⟩
  · intro G _ hlift g hg
    obtain ⟨E, c, heq⟩ := hlift g hg
    rw [heq]
    exact torusLift_preserves E c

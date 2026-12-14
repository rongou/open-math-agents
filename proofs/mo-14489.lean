import OMAStatements.S_mo_14489

open OMA.S_mo_14489

namespace OMA.P_mo_14489

lemma sup_eq_of_map_eq {R : Type*} [CommRing R] (A B K : Ideal R)
    (h : A.map (Ideal.Quotient.mk K) = B.map (Ideal.Quotient.mk K)) : A ⊔ K = B ⊔ K := by
  have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk K)) h
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h2
  have hk : Ideal.comap (Ideal.Quotient.mk K) ⊥ = K := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [hk] at h2
  exact h2

lemma y_pow_mem (k : Type) [Field k] (m e : ℕ) (he : m ≤ e) :
    (MvPolynomial.X 1 : Plane k) ^ e ∈ jetIdeal k m := by
  unfold jetIdeal
  apply Ideal.pow_le_pow_right he
  apply Ideal.pow_mem_pow
  apply Ideal.subset_span
  simp

lemma jet_span_eq (k : Type) [Field k] (m : ℕ) (a b : Plane k) (h : a - b ∈ jetIdeal k m) :
    jet k m (Ideal.span {a}) = jet k m (Ideal.span {b}) := by
  unfold jet
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  congr 2
  exact Ideal.Quotient.eq.mpr h

end OMA.P_mo_14489

theorem OMA.solution : type_of% @OMA.S_mo_14489.main := by
  refine ⟨?_, ?_⟩
  · intro k _
    refine ⟨?_, ?_⟩
    · intro m
      refine ⟨m, fun n hn => ?_⟩
      apply OMA.P_mo_14489.jet_span_eq
      simp only [add_sub_cancel_left]
      exact OMA.P_mo_14489.y_pow_mem k m (n + 1) (by omega)
    · intro m
      refine ⟨m + 1, fun n hn => ?_⟩
      apply OMA.P_mo_14489.jet_span_eq
      simp only [add_sub_cancel_left]
      exact OMA.P_mo_14489.y_pow_mem k m (n - 1) (by omega)
  · intro k _ I J hIJ M _ _ L m
    obtain ⟨N, hN⟩ := hIJ m
    refine ⟨N, fun n hn => ?_⟩
    have h := OMA.P_mo_14489.sup_eq_of_map_eq (I n) J (jetIdeal k m) (hN n hn)
    unfold restrictRelations
    rw [sup_assoc, sup_assoc, ← Submodule.sup_smul, ← Submodule.sup_smul, h]

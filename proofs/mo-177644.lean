import OMAStatements.S_mo_177644

namespace OMA.P_mo_177644

open OMA.S_mo_177644

private lemma twistPoly_comp_inv {k : Type} [Field k] (m : Nat) (tau : k ≃+* k)
    (f : MvPolynomial (Fin m) k) :
    twistPoly m tau (twistPoly m tau.symm f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [twistPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    rw [map_mul, map_mul, ihp]
    simp [twistPoly]

private lemma twistPoly_isHomogeneous {k : Type} [Field k] (m : Nat) (tau : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (d : Nat) :
    f.IsHomogeneous d <-> (twistPoly m tau f).IsHomogeneous d := by
  constructor
  · intro hf
    exact hf.map (tau : k →+* k)
  · intro hf
    have hback := hf.map (tau.symm : k →+* k)
    have heq : MvPolynomial.map (tau.symm : k →+* k) (twistPoly m tau f) = f := by
      simpa [twistPoly] using twistPoly_comp_inv m tau.symm f
    rwa [heq] at hback

private lemma eval_twistPoly {k : Type} [Field k] (m : Nat) (tau : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (P : Fin m -> k) :
    tau (MvPolynomial.eval P (twistPoly m tau.symm f)) = MvPolynomial.eval (tau ∘ P) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [twistPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    rw [map_mul, map_mul, map_mul, map_mul, ihp]
    simp [twistPoly]

private lemma comap_pointIdeal {k : Type} [Field k] (m : Nat) (tau : k ≃+* k)
    (P : Fin m -> k) :
    Ideal.comap (twistPoly m tau.symm) (pointIdeal P) = pointIdeal (tau ∘ P) := by
  ext f
  simp only [Ideal.mem_comap, pointIdeal, RingHom.mem_ker]
  rw [← eval_twistPoly m tau f P]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact tau.injective (by rw [h, map_zero])

private lemma comap_span_twist {k : Type} [Field k] (m : Nat) (tau : k ≃+* k)
    (idx : Type) (F : idx -> MvPolynomial (Fin m) k) :
    Ideal.comap (twistPoly m tau.symm)
      (Ideal.span (Set.range (fun j => twistPoly m tau.symm (F j)))) =
      Ideal.span (Set.range F) := by
  apply le_antisymm
  · intro f hf
    have hmem : twistPoly m tau.symm f ∈
        Ideal.span (Set.range (fun j => twistPoly m tau.symm (F j))) := hf
    have himg : ∀ g, g ∈ Ideal.span (Set.range (fun j => twistPoly m tau.symm (F j))) ->
        twistPoly m tau g ∈ Ideal.span (Set.range F) := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨j, rfl⟩
        rw [twistPoly_comp_inv m tau (F j)]
        exact Ideal.subset_span ⟨j, rfl⟩
      · rw [map_zero]
        exact Ideal.zero_mem _
      · intro x y _ _ ihx ihy
        rw [map_add]
        exact Ideal.add_mem _ ihx ihy
      · intro r x _ ihx
        change twistPoly m tau (r * x) ∈ Ideal.span (Set.range F)
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ ihx
    have hres := himg (twistPoly m tau.symm f) hmem
    rwa [twistPoly_comp_inv m tau f] at hres
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩

private theorem main_proof :
    ∀ (k : Type) [Field k] (sigma : k ≃+* k) (m : Nat),
      ((∀ f : MvPolynomial (Fin m) k,
          twistPoly m sigma (twistPoly m sigma.symm f) = f ∧
          twistPoly m sigma.symm (twistPoly m sigma f) = f) ∧
        (∀ c : k, twistPoly m sigma.symm (MvPolynomial.C c) = MvPolynomial.C (sigma.symm c)) ∧
        (∀ i : Fin m, twistPoly m sigma.symm (MvPolynomial.X i) = MvPolynomial.X i) ∧
        (∀ (f : MvPolynomial (Fin m) k) (d : Nat),
          f.IsHomogeneous d <-> (twistPoly m sigma.symm f).IsHomogeneous d)) ∧
      ((∀ (f : MvPolynomial (Fin m) k) (P : Fin m -> k),
          sigma (MvPolynomial.eval P (twistPoly m sigma.symm f)) =
            MvPolynomial.eval (sigma ∘ P) f) ∧
        (∀ (idx : Type) (F : idx -> MvPolynomial (Fin m) k) (P : Fin m -> k),
          P ∈ zeroLocus (fun j => twistPoly m sigma.symm (F j)) <->
            (sigma ∘ P) ∈ zeroLocus F) ∧
        (∀ P : Fin m -> k, (∃ i : Fin m, P i ≠ 0) <-> (∃ i : Fin m, (sigma ∘ P) i ≠ 0)) ∧
        (∀ P Q : Fin m -> k, ProjEquiv P Q <-> ProjEquiv (sigma ∘ P) (sigma ∘ Q))) ∧
      ((∀ P : Fin m -> k,
          Ideal.comap (twistPoly m sigma.symm) (pointIdeal P) = pointIdeal (sigma ∘ P)) ∧
        (∀ (P : Fin m -> k) (i : Fin m),
          twistPoly m sigma.symm (MvPolynomial.X i - MvPolynomial.C (sigma (P i))) =
            MvPolynomial.X i - MvPolynomial.C (P i)) ∧
        (∀ (idx : Type) (F : idx -> MvPolynomial (Fin m) k),
          Ideal.comap (twistPoly m sigma.symm)
            (Ideal.span (Set.range (fun j => twistPoly m sigma.symm (F j)))) =
            Ideal.span (Set.range F))) ∧
      (∀ P : Fin m -> k,
        Ideal.comap (twistPoly m sigma) (pointIdeal P) = pointIdeal (sigma.symm ∘ P)) := by
  intro k _ sigma m
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      exact ⟨twistPoly_comp_inv m sigma f, twistPoly_comp_inv m sigma.symm f⟩
    · intro c
      exact MvPolynomial.map_C (sigma.symm : k →+* k) c
    · intro i
      exact MvPolynomial.map_X (sigma.symm : k →+* k) i
    · intro f d
      exact twistPoly_isHomogeneous m sigma.symm f d
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro f P
      exact eval_twistPoly m sigma f P
    · intro idx F P
      constructor
      · intro hP j
        rw [← eval_twistPoly m sigma (F j) P, hP j, map_zero]
      · intro hP j
        have h := hP j
        rw [← eval_twistPoly m sigma (F j) P] at h
        exact sigma.injective (by rw [h, map_zero])
    · intro P
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, fun h => hi (sigma.injective (by simpa using h))⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun h => hi (by simp [h])⟩
    · intro P Q
      constructor
      · rintro ⟨lam, hlam, hQ⟩
        refine ⟨sigma lam, fun h => hlam (sigma.injective (by simpa using h)), fun i => ?_⟩
        simp [Function.comp, hQ i]
      · rintro ⟨mu, hmu, hQ⟩
        refine ⟨sigma.symm mu, fun h => hmu (sigma.symm.injective (by simpa using h)), fun i => ?_⟩
        apply sigma.injective
        have hi := hQ i
        simp only [Function.comp] at hi
        rw [map_mul, sigma.apply_symm_apply, hi]
  · refine ⟨?_, ?_, ?_⟩
    · exact comap_pointIdeal m sigma
    · intro P i
      simp [twistPoly]
    · exact comap_span_twist m sigma
  · intro P
    simpa using comap_pointIdeal m sigma.symm P

end OMA.P_mo_177644

theorem OMA.solution : type_of% @OMA.S_mo_177644.main :=
  OMA.P_mo_177644.main_proof

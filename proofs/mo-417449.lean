-- Credit: @zhibuzhibu
import OMAStatements.S_mo_417449

namespace OMA.Work

lemma completion_contraction {A : Type*} [CommRing A] (I J : Ideal A)
    (hJ : IsHausdorff I (A ⧸ J)) :
    (J.map (algebraMap A (AdicCompletion I A))).comap
      (algebraMap A (AdicCompletion I A)) = J := by
  let c := algebraMap A (AdicCompletion I A)
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  change c x ∈ J.map c at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hJ.haus
  intro n
  apply SModEq.zero.mpr
  change x ∈ Submodule.comap J.mkQ (I ^ n • (⊤ : Submodule A (A ⧸ J)))
  rw [Submodule.comap_smul_top_of_surjective _ _ J.mkQ_surjective,
    Submodule.ker_mkQ]
  have hp : (AdicCompletion.evalₐ I n).toRingHom.comp c =
      Ideal.Quotient.mk (I ^ n) := by
    ext a
    exact (AdicCompletion.evalₐ I n).commutes a
  have hxmap : ((AdicCompletion.evalₐ I n).toRingHom.comp c) x ∈
      (J.map c).map (AdicCompletion.evalₐ I n).toRingHom :=
    Ideal.mem_map_of_mem (AdicCompletion.evalₐ I n).toRingHom hx
  rw [Ideal.map_map, hp] at hxmap
  have hs := Ideal.mem_quotient_iff_mem_sup.mp hxmap
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top, sup_comm] using hs

lemma noetherian_of_contraction {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) [IsNoetherianRing B]
    (h : ∀ J : Ideal A, J.FG → (J.map f).comap f = J) : IsNoetherianRing A := by
  apply isNoetherian_iff_fg_wellFounded.mpr
  let e : {J : Ideal A // J.FG} ↪o Ideal B :=
    { toFun := fun J => J.val.map f
      inj' := by
        intro J K he
        apply Subtype.ext
        calc
          J.val = (J.val.map f).comap f := (h J.val J.property).symm
          _ = (K.val.map f).comap f := congrArg (Ideal.comap f) he
          _ = K.val := h K.val K.property
      map_rel_iff' := by
        intro J K
        constructor
        · intro he
          change J.val ≤ K.val
          rw [← h J.val J.property, ← h K.val K.property]
          exact Ideal.comap_mono he
        · intro he
          exact Ideal.map_mono he }
  exact e.dual.wellFoundedLT

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ hB
  letI := hB
  constructor
  · intro hA
    letI := hA
    intro J _
    infer_instance
  · intro h
    exact OMA.Work.noetherian_of_contraction
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))
      (fun J hJ => OMA.Work.completion_contraction _ J (h J hJ))

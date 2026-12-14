import OMAStatements.S_mo_201289

open OMA.S_mo_201289 Filter

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {I : Type*}

lemma T (μ : Ultrafilter I) (x : I → X) : Tendsto x μ (nhds (ultralimitMap X μ (Quotient.mk _ x))) :=
  by
  unfold ultralimitMap; exact Classical.choose_spec (p := fun y => (μ.map x : Filter X) ≤ nhds y) _

lemma C (μ : Ultrafilter I) (a : X) : ultralimitMap X μ (Quotient.mk _ fun _ => a) = a :=
  tendsto_nhds_unique (T μ _) tendsto_const_nhds

lemma Cn (μ : Ultrafilter I) : Continuous (ultralimitMap X μ) := by
  refine continuous_def.2 fun V hV => isOpen_iff_forall_mem_open.2 fun q hq => ?_
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hq)
  obtain ⟨W, hWK, hW, hyW⟩ := mem_nhds_iff.1 hK
  refine ⟨ultrapowerBox μ fun _ => W, fun q hq => ?_, .basic _ ⟨_, fun _ => hW, rfl⟩,
    T μ x (hW.mem_nhds hyW)⟩
  induction q using Quotient.inductionOn with
  | h z => exact hKV (hKc.mem_of_tendsto (T μ z) (mem_of_superset (x := {j | z j ∈ W}) hq fun _ h => hWK h))

lemma H [Finite X] (μ : Ultrafilter I) :
    ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ :=
  ⟨{ toFun := ultralimitMap X μ
     invFun := fun a => Quotient.mk _ fun _ => a
     left_inv := fun q => q.inductionOn fun x =>
       Quotient.sound (mem_of_superset (T μ x ((isOpen_discrete {_}).mem_nhds rfl)) fun _ => Eq.symm)
     right_inv := C μ
     continuous_toFun := Cn μ
     continuous_invFun := continuous_of_discreteTopology }, rfl⟩

lemma N [Infinite I] (e : I → X) (he : e.Injective) (h : ∃ h : Ultrapower X (hyperfilter I) ≃ₜ X,
    (h : Ultrapower X (hyperfilter I) → X) = ultralimitMap X (hyperfilter I)) : False := by
  obtain ⟨g, hg⟩ := h
  have := (hg ▸ g.injective) (C _ (ultralimitMap X (hyperfilter I) (Quotient.mk _ e))).symm
  exact notMem_hyperfilter_of_finite (Set.Subsingleton.finite fun a ha b hb => he (ha.trans hb.symm))
    (Quotient.exact this)

theorem OMA.solution : type_of% @OMA.S_mo_201289.main := by
  intro X _ _ _
  refine ⟨fun I μ x => ⟨fun U hU h => T μ x (hU.mem_nhds h), fun y hy => tendsto_nhds_unique
    ((nhds_basis_opens y).tendsto_right_iff.2 fun U ⟨hyU, hU⟩ => hy U hU hyU) (T μ x)⟩,
    fun I μ => Cn μ, ⟨fun h => ?_, fun _ I μ => H μ⟩, ⟨fun h => ?_, fun _ μ => H μ⟩⟩ <;>
    by_contra hX <;> have := not_finite_iff_infinite.1 hX
  · exact N (fun n : ULift ℕ => Infinite.natEmbedding X n.down)
      (fun a b h => ULift.ext _ _ ((Infinite.natEmbedding X).injective h)) (h _ _)
  · exact N _ (Infinite.natEmbedding X).injective (h _)

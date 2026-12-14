import OMAStatements.S_mo_340171

/-
Crux. For every universe u, let I = Fin 3 ⊕ Fin 0 and V = ULift.{u} (I → ℂ).
For every complex submodule W of V, assume that for every g : SO 3 0 and
every v : V with v ∈ W, the vector with coordinate i given by
∑ j : I, ((matrix g i j : ℝ) : ℂ) * v.down j lies in W after applying ULift.up.
Then W = ⊥ ∨ W = ⊤.
-/

open OMA.S_mo_340171
open scoped BigOperators Matrix Matrix.Norms.Elementwise ContDiff

namespace SO30Counterexample

noncomputable section

universe u

private abbrev I := Index 3 0
private abbrev V := ULift.{u} (I → ℂ)

private def matrixHom : SO 3 0 →* Matrix I I ℝ where
  toFun := matrix
  map_one' := rfl
  map_mul' _ _ := rfl

private def standard : Representation ℂ (SO 3 0) V.{u} :=
  (((ContinuousLinearEquiv.ulift : V.{u} ≃L[ℂ] (I → ℂ)).symm.toLinearEquiv
      |>.conjAlgEquiv ℂ).toMonoidHom).comp <|
    Matrix.toLinAlgEquiv'.toMonoidHom.comp <|
      (Complex.ofRealHom.mapMatrix).toMonoidHom.comp matrixHom

private theorem standard_apply (g : SO 3 0) (v : V.{u}) :
    (standard g v).down = (matrix g).map Complex.ofReal *ᵥ v.down := rfl

private theorem form_eq_dot (x y : I → ℝ) :
    form 3 0 x y = ∑ i, x i * y i := by
  simp [form, Fintype.sum_sum_type]

private def mkSO (M : Matrix I I ℝ) (hd : M.det = 1)
    (h : ∀ x y : I → ℝ, ∑ i, (M *ᵥ x) i * (M *ᵥ y) i = ∑ i, x i * y i) :
    SO 3 0 :=
  ⟨⟨M, hd⟩, fun x y => by
    change form 3 0 (M *ᵥ x) (M *ᵥ y) = form 3 0 x y
    simpa only [form_eq_dot] using h x y⟩

private def flipSO (i : I) : SO 3 0 := by
  let d : I → ℝ := fun j => if j = i then 1 else -1
  refine mkSO (Matrix.diagonal d) ?_ ?_
  · rw [Matrix.det_diagonal, ← Finset.prod_erase_mul _ d (Finset.mem_univ i)]
    have h : ∏ j ∈ Finset.univ.erase i, d j = ∏ _ ∈ Finset.univ.erase i, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [d, (Finset.mem_erase.mp hj).1]
    rw [h, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    norm_num [d, Fintype.card_sum]
  · intro x y
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec_diagonal, d]
    by_cases h : j = i <;> simp [h]

private def negSwapSO (i j : I) (hij : i ≠ j) : SO 3 0 := by
  refine mkSO (-(Equiv.swap i j).permMatrix ℝ) ?_ ?_
  · norm_num [Matrix.det_neg, Fintype.card_sum, Equiv.Perm.sign_swap hij]
  · intro x y
    simpa only [Matrix.neg_mulVec, Matrix.permMatrix_mulVec, Pi.neg_apply, neg_mul_neg,
      Function.comp_apply] using Equiv.sum_comp (Equiv.swap i j) (fun k => x k * y k)

private theorem standard_flip (i : I) (v : V.{u}) (j : I) :
    (standard (flipSO i) v).down j = (if j = i then v.down j else -v.down j) := by
  rw [standard_apply]
  let d : I → ℝ := fun k => if k = i then 1 else -1
  change ((Matrix.diagonal d).map Complex.ofReal *ᵥ v.down) j = _
  have hmap : (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (Complex.ofReal ∘ d) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [hmap, Matrix.mulVec_diagonal]
  by_cases h : j = i <;> simp [d, h]

private theorem standard_negSwap (i j : I) (hij : i ≠ j) (v : V.{u}) (k : I) :
    (standard (negSwapSO i j hij) v).down k = -v.down (Equiv.swap i j k) := by
  rw [standard_apply]
  change ((-(Equiv.swap i j).permMatrix ℝ).map Complex.ofReal *ᵥ v.down) k = _
  have hmap : ((Equiv.swap i j).permMatrix ℝ).map Complex.ofReal =
      (Equiv.swap i j).permMatrix ℂ := by
    ext a b
    change Complex.ofReal ((Equiv.swap i j).toPEquiv.toMatrix a b) = _
    by_cases h : (Equiv.swap i j) a = b <;> simp [PEquiv.toMatrix, Equiv.toPEquiv_apply, h]
  rw [Matrix.map_neg _ Complex.ofReal_neg, hmap, Matrix.neg_mulVec, Matrix.permMatrix_mulVec]
  rfl

private def e (i : I) : V.{u} := ULift.up (fun j => if j = i then 1 else 0)

private theorem standard_invariant_submodule (W : Submodule ℂ V.{u})
    (hW : ∀ (g : SO 3 0) (v : V.{u}), v ∈ W → standard g v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hbot
  have hnonzero : ∃ i, v.down i ≠ 0 := by
    by_contra! h
    apply hv0
    exact ULift.ext _ _ (funext h)
  obtain ⟨i, hi⟩ := hnonzero
  have hproj : ((2 * v.down i)⁻¹ : ℂ) • (v + standard (flipSO i) v) = e.{u} i := by
    apply ULift.ext
    funext j
    change (2 * v.down i)⁻¹ * (v.down j + (standard (flipSO i) v).down j) =
      (if j = i then 1 else 0)
    rw [standard_flip]
    split_ifs with h
    · subst j
      rw [← two_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hi)]
    · simp
  have hei : e.{u} i ∈ W := hproj ▸ W.smul_mem _ (W.add_mem hv (hW _ _ hv))
  have hall (j : I) : e.{u} j ∈ W := by
    by_cases hij : i = j
    · simpa [hij] using hei
    have h : -standard (negSwapSO i j hij) (e.{u} i) = e.{u} j := by
      apply ULift.ext
      funext k
      change -(standard (negSwapSO i j hij) (e.{u} i)).down k = (if k = j then 1 else 0)
      rw [standard_negSwap, neg_neg]
      have hk : (Equiv.swap i j) k = i ↔ k = j := by
        rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      simp [e, hk]
    exact h ▸ W.neg_mem (hW _ _ hei)
  apply top_unique
  intro v _
  have hsum : ∑ j : I, v.down j • e.{u} j = v := by
    apply ULift.ext
    funext k
    let heval : V.{u} →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) k).comp
      (ContinuousLinearEquiv.ulift : V.{u} ≃L[ℂ] (I → ℂ)).toContinuousLinearMap
    change heval (∑ j : I, v.down j • e.{u} j) = v.down k
    rw [map_sum, Finset.sum_eq_single k]
    · change v.down k * (if k = k then 1 else 0) = v.down k
      simp
    · intro j _ hj
      change v.down j * (if k = j then 1 else 0) = 0
      simp [Ne.symm hj]
    · simp
  rw [← hsum]
  exact W.sum_mem (fun j _ => W.smul_mem _ (hall j))


private theorem standard_continuous :
    Continuous (fun z : SO 3 0 × V.{u} => standard z.1 z.2) := by
  change Continuous (fun z : SO 3 0 × V.{u} =>
    ULift.up ((matrix z.1).map Complex.ofReal *ᵥ z.2.down))
  apply continuous_uliftUp.comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul
  · apply Complex.continuous_ofReal.comp
    change Continuous (fun z : SO 3 0 × V.{u} => z.1.val.val i j)
    fun_prop
  · exact (continuous_apply j).comp (continuous_uliftDown.comp continuous_snd)

private theorem standard_smooth : Smooth (standard : Representation ℂ (SO 3 0) V.{u}) := by
  intro v l g
  let orbit : RealMatrices 3 0 → (I → ℂ) :=
    fun M => M.map Complex.ofReal *ᵥ v.down
  refine ⟨fun M => l (ULift.up (orbit M)), ?_, Filter.Eventually.of_forall (fun _ => rfl)⟩
  have hs : ContDiff ℝ ∞ orbit := by
    apply contDiff_pi.mpr
    intro i
    simp only [orbit, Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply ContDiff.sum
    intro j _
    have hentry : ContDiff ℝ ∞ (fun M : RealMatrices 3 0 => M i j) :=
      (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (I → ℝ) i)
    exact (Complex.ofRealCLM.contDiff.comp hentry).mul contDiff_const
  let l' : (I → ℂ) →L[ℝ] ℂ := (l.restrictScalars ℝ).comp
    (ContinuousLinearEquiv.ulift : V.{u} ≃L[ℝ] (I → ℂ)).symm.toContinuousLinearMap
  exact l'.contDiff.comp hs

private theorem standard_norm_le (g : SO 3 0) (v : V.{u}) :
    ‖standard g v‖ ≤ 3 * ‖matrix g‖ * ‖v‖ := by
  change ‖(standard g v).down‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [standard_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  calc
    ‖∑ j : I, (↑(matrix g i j) : ℂ) * v.down j‖
        ≤ ∑ j : I, ‖(↑(matrix g i j) : ℂ) * v.down j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, ‖matrix g‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_le_pi_norm _ _)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Fintype.card_sum, mul_assoc]

private theorem standard_moderate :
    ModerateGrowth (standard : Representation ℂ (SO 3 0) V.{u}) := by
  intro s hs
  obtain ⟨C, hC, hbound⟩ := s.bound_of_continuous_normedSpace hs
  let c : NNReal := ⟨3 * C, by positivity⟩
  let t : Seminorm ℂ V.{u} := c • normSeminorm ℂ V.{u}
  refine ⟨t, 1, ?_, ?_⟩
  · change Continuous (fun v : V.{u} => (c : ℝ) * ‖v‖)
    exact continuous_const.mul continuous_norm
  · intro g v
    change s (standard g v) ≤ _ ^ (1 : ℕ) * ((3 * C) * ‖v‖)
    rw [pow_one]
    calc
      s (standard g v) ≤ C * ‖standard g v‖ := hbound _
      _ ≤ C * (3 * ‖matrix g‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (standard_norm_le g v) hC.le
      _ = ‖matrix g‖ * ((3 * C) * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg (matrix g⁻¹)]) (by positivity)

private instance finiteV : FiniteDimensional ℂ V.{u} :=
  Module.Finite.of_surjective (ULift.moduleEquiv : V.{u} ≃ₗ[ℂ] (I → ℂ)).symm.toLinearMap
    (ULift.moduleEquiv : V.{u} ≃ₗ[ℂ] (I → ℂ)).symm.surjective

private theorem standard_admissible :
    Admissible (standard : Representation ℂ (SO 3 0) V.{u}) := by
  intro k σ _ _
  infer_instance

private theorem standard_irreducible :
    TopologicallyIrreducible (standard : Representation ℂ (SO 3 0) V.{u}) :=
  ⟨inferInstance, fun W _ hW => standard_invariant_submodule W hW⟩

private theorem countable_seminorms :
    ∃ s : ℕ → Seminorm ℂ V.{u}, WithSeminorms s := by
  refine ⟨fun _ => normSeminorm ℂ V.{u}, ?_⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
    comap_norm_nhds_zero]

private theorem empty_flag :
    IsParabolicWithRadical (⊤ : Subgroup (SO 3 0)) (⊥ : Subgroup (SO 3 0)) := by
  refine ⟨∅, Set.finite_empty, ?_, ?_, ?_, ?_⟩
  · simp [IsChain]
  · simp
  · simp
  · intro g
    have hflag : completedFlag (∅ : Set (Submodule ℝ (RealVectors 3 0))) =
        ({{0}, Set.univ} : Set (Set (RealVectors 3 0))) := by
      simp [completedFlag]
    rw [hflag]
    constructor
    · intro hg
      obtain rfl := Subgroup.mem_bot.mp hg
      refine ⟨Subgroup.mem_top _, ?_⟩
      intro A hA B _ _ _ x _
      rcases (show A = {0} ∨ A = Set.univ by simpa using hA) with rfl | rfl
      · simp [act]
      · simp
    · rintro ⟨_, h⟩
      have hsub : ({0} : Set (RealVectors 3 0)) ⊂ Set.univ := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
        intro he
        have hx : (fun _ : I => (1 : ℝ)) ∈ ({0} : Set (RealVectors 3 0)) :=
          he ▸ Set.mem_univ _
        have hc := congrFun (Set.mem_singleton_iff.mp hx) (Sum.inl 0)
        norm_num at hc
      have hcover : ¬ ∃ C ∈ ({{0}, Set.univ} : Set (Set (RealVectors 3 0))),
          ({0} : Set (RealVectors 3 0)) ⊂ C ∧ C ⊂ Set.univ := by
        rintro ⟨C, hC, h1, h2⟩
        rcases (show C = {0} ∨ C = Set.univ by simpa using hC) with rfl | rfl
        · simp at h1
        · simp at h2
      have he (x : RealVectors 3 0) : act g x = x := by
        have hx := h {0} (by simp) Set.univ (by simp) hsub hcover x (by simp)
        exact sub_eq_zero.mp (Set.mem_singleton_iff.mp hx)
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      apply Matrix.SpecialLinearGroup.toLin'_injective
      apply LinearEquiv.ext
      intro x
      simpa [act] using he x

private theorem fixed_dual_finrank :
    Module.finrank ℂ (invariantFunctionals (⊥ : Subgroup (SO 3 0))
      (standard : Representation ℂ (SO 3 0) V.{u})) = 3 := by
  have htop : invariantFunctionals (⊥ : Subgroup (SO 3 0))
      (standard : Representation ℂ (SO 3 0) V.{u}) = ⊤ := by
    apply top_unique
    intro l _
    change ∀ g ∈ (⊥ : Subgroup (SO 3 0)), ∀ v : V.{u}, l (standard g v) = l v
    intro g hg v
    obtain rfl := Subgroup.mem_bot.mp hg
    simp
  rw [htop, finrank_top, ← LinearMap.toContinuousLinearMap.finrank_eq]
  change Module.finrank ℂ (Module.Dual ℂ V.{u}) = 3
  simp [V, I, Module.finrank_fintype_fun_eq_card, Fintype.card_sum]

end
end SO30Counterexample

open SO30Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340171.main) := by
  intro h
  have hg := h 3 0 ⊤ ⊥ empty_flag
  have hr := hg _ countable_seminorms standard standard_continuous standard_smooth
    standard_moderate standard_admissible standard_irreducible
  have hb := Module.finrank_le_of_rank_le (n := 1) (by simpa using hr)
  rw [fixed_dual_finrank] at hb
  norm_num at hb

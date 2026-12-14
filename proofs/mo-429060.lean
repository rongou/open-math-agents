import OMAStatements.S_mo_429060

open OMA.S_mo_429060

namespace OMA.P_mo_429060

theorem cover {V : Type*} (K : Complex V) (x : Point K) :
    ∃ v, (∀ w, x.val w ≤ x.val v) ∧ 0 < x.val v ∧ {v} ∈ K.faces := by
  obtain ⟨hnn, s, hs, -⟩ := x.property
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s.val x.val (K.nonempty s.val s.property)
  refine ⟨v, fun w => ?_, (hs v).mp hv,
    K.hered s.val s.property {v} (Finset.singleton_nonempty v)
      (Finset.singleton_subset_iff.mpr hv)⟩
  by_cases hw : w ∈ s.val
  · exact hmax w hw
  · have h1 : ¬ 0 < x.val w := fun h => hw ((hs w).mpr h)
    have h2 := hnn v
    linarith [hnn w, not_lt.mp h1]

theorem le_dual {V : Type*} (K : Complex V) : primal K ≤ dual K := by
  rw [TopologicalSpace.le_def]
  intro U hU
  have hU' : ∀ s : Face K, ∃ W : Set (Point K), @IsOpen _ (primal K) W ∧
      ∀ x ∈ block s, (x ∈ W ↔ x ∈ U) := by
    intro s
    have h0 := (isOpen_iSup_iff.mp hU) s
    rw [isOpen_coinduced] at h0
    obtain ⟨W, hW, hWU⟩ := (@isOpen_induced_iff _ _ (primal K) _ _).mp h0
    refine ⟨W, hW, fun x hx => ?_⟩
    have h3 := congrArg (fun S => (⟨x, hx⟩ : block s) ∈ S) hWU
    simpa using h3
  show @IsOpen _ (⨆ s : Face K, TopologicalSpace.coinduced (Subtype.val : simplex s → Point K)
    (simplexTopology s)) U
  rw [isOpen_iSup_iff]
  intro t
  rw [isOpen_coinduced]
  letI : TopologicalSpace (simplex t) := simplexTopology t
  have hc : Continuous (fun y : simplex t => y.val.val) := continuous_induced_dom
  rw [← isClosed_compl_iff]
  have key : ((Subtype.val : simplex t → Point K) ⁻¹' U)ᶜ =
      ⋃ v ∈ t.val, {y : simplex t | (∀ w, y.val.val w ≤ y.val.val v) ∧ y.val ∉ U} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq,
      exists_prop]
    constructor
    · intro hy
      obtain ⟨v, hmax, hpos, -⟩ := cover K y.val
      refine ⟨v, ?_, hmax, hy⟩
      by_contra hv
      have h5 : y.val.val v = 0 := y.property v hv
      linarith
    · rintro ⟨v, -, -, hy⟩
      exact hy
  rw [key]
  refine isClosed_biUnion_finset fun v hv => ?_
  have hface : {v} ∈ K.faces := K.hered t.val t.property {v} (Finset.singleton_nonempty v)
    (Finset.singleton_subset_iff.mpr hv)
  obtain ⟨W, hW, hWU⟩ := hU' ⟨{v}, hface⟩
  have hWt := (isOpen_iSup_iff.mp hW) t
  rw [isOpen_coinduced] at hWt
  have hblk : ∀ y : simplex t, (∀ w, y.val.val w ≤ y.val.val v) →
      y.val ∈ block (⟨{v}, hface⟩ : Face K) := by
    intro y h1 v' hv' w
    rw [Finset.mem_singleton] at hv'
    rw [hv']
    exact h1 w
  have hset : {y : simplex t | (∀ w, y.val.val w ≤ y.val.val v) ∧ y.val ∉ U} =
      {y : simplex t | ∀ w, y.val.val w ≤ y.val.val v} ∩
        ((Subtype.val : simplex t → Point K) ⁻¹' W)ᶜ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => h2 ((hWU y.val (hblk y h1)).mp h3)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => h2 ((hWU y.val (hblk y h1)).mpr h3)⟩
  rw [hset]
  refine IsClosed.inter ?_ (isClosed_compl_iff.mpr hWt)
  rw [Set.setOf_forall]
  exact isClosed_iInter fun w =>
    isClosed_le ((continuous_apply w).comp hc) ((continuous_apply v).comp hc)

end OMA.P_mo_429060

theorem OMA.solution : type_of% @OMA.S_mo_429060.main := by
  intro V K
  have h1 : dual K ≤ primal K := by
    refine iSup_le fun s => ?_
    rw [coinduced_le_iff_le_induced]
  have h2 : primal K ≤ dual K := OMA.P_mo_429060.le_dual K
  exact ⟨@Homeomorph.mk _ _ (dual K) (primal K) (Equiv.refl _)
    (continuous_id_iff_le.mpr h1) (continuous_id_iff_le.mpr h2), fun _ => rfl⟩

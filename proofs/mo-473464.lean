import OMAStatements.S_mo_473464

namespace OMA.P_mo_473464

open OMA.S_mo_473464

private lemma sInter_isNormal (ℒ : Set (Set Formula))
    (hℒ : ∀ L ∈ ℒ, IsNormalModalLogic L) : IsNormalModalLogic (⋂₀ ℒ) :=
  ⟨fun φ ψ L hL => (hℒ L hL).1 φ ψ,
   fun φ ψ χ L hL => (hℒ L hL).2.1 φ ψ χ,
   fun φ L hL => (hℒ L hL).2.2.1 φ,
   fun φ ψ L hL => (hℒ L hL).2.2.2.1 φ ψ,
   fun φ ψ hφ hφψ L hL => (hℒ L hL).2.2.2.2.1 φ ψ (hφ L hL) (hφψ L hL),
   fun φ hφ L hL => (hℒ L hL).2.2.2.2.2.1 φ (hφ L hL),
   fun φ σ hφ L hL => (hℒ L hL).2.2.2.2.2.2 φ σ (hφ L hL)⟩

private lemma logicSum_isNormal (ℒ : Set (Set Formula)) :
    IsNormalModalLogic (logicSum ℒ) :=
  ⟨fun φ ψ _ hK _ => hK.1 φ ψ,
   fun φ ψ χ _ hK _ => hK.2.1 φ ψ χ,
   fun φ _ hK _ => hK.2.2.1 φ,
   fun φ ψ _ hK _ => hK.2.2.2.1 φ ψ,
   fun φ ψ hφ hφψ K hK hsub => hK.2.2.2.2.1 φ ψ (hφ K hK hsub) (hφψ K hK hsub),
   fun φ hφ K hK hsub => hK.2.2.2.2.2.1 φ (hφ K hK hsub),
   fun φ σ hφ K hK hsub => hK.2.2.2.2.2.2 φ σ (hφ K hK hsub)⟩

private lemma subset_logicSum (ℒ : Set (Set Formula)) {L : Set Formula} (hL : L ∈ ℒ) :
    L ⊆ logicSum ℒ :=
  fun _ hφ _ _ hsub => hsub L hL hφ

private lemma logicSum_minimal (ℒ : Set (Set Formula)) {K : Set Formula}
    (hK : IsNormalModalLogic K) (hsub : ∀ L ∈ ℒ, L ⊆ K) :
    logicSum ℒ ⊆ K :=
  fun _ hφ => hφ K hK hsub

private lemma forces_subst (F : KripkeFrame) (V : ℕ → F.W → Prop) (σ : ℕ → Formula) :
    ∀ (φ : Formula) (w : F.W),
      Forces F V w (φ.subst σ) ↔ Forces F (fun n u => Forces F V u (σ n)) w φ
  | .atom _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp φ ψ, w => by
    simp only [Formula.subst, Forces, forces_subst F V σ φ w, forces_subst F V σ ψ w]
  | .box φ, w => by
    simp only [Formula.subst, Forces]
    constructor
    · intro h u hR
      exact (forces_subst F V σ φ u).mp (h u hR)
    · intro h u hR
      exact (forces_subst F V σ φ u).mpr (h u hR)

private lemma frameLogic_isNormal (F : KripkeFrame) :
    IsNormalModalLogic (FrameLogic F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ψ V w hφ _
    exact hφ
  · intro φ ψ χ V w h1 h2 hφ
    exact h1 hφ (h2 hφ)
  · intro φ V w hnn
    exact Classical.byContradiction hnn
  · intro φ ψ V w h1 h2 u hR
    exact h1 u hR (h2 u hR)
  · intro φ ψ hφ hφψ V w
    exact hφψ V w (hφ V w)
  · intro φ hφ V w u _
    exact hφ V u
  · intro φ σ hφ V w
    exact (forces_subst F V σ φ w).mpr (hφ (fun n u => Forces F V u (σ n)) w)

private lemma isFrameOf_logicSum_iff (F : KripkeFrame) (ℒ : Set (Set Formula)) :
    IsFrameOf (logicSum ℒ) F ↔ ∀ L ∈ ℒ, IsFrameOf L F := by
  constructor
  · intro hF L hL φ hφ
    exact hF φ (subset_logicSum ℒ hL hφ)
  · intro hF φ hφ
    exact logicSum_minimal ℒ (frameLogic_isNormal F) hF hφ

private lemma forces_listImp {F : KripkeFrame} {V : ℕ → F.W → Prop} {w : F.W} :
    ∀ (Δ : List Formula) (ψ : Formula),
      Forces F V w (listImp Δ ψ) → (∀ χ ∈ Δ, Forces F V w χ) → Forces F V w ψ
  | [], _, h, _ => h
  | φ :: Δ, ψ, h, hall =>
    forces_listImp Δ ψ
      (h (hall φ (List.mem_cons_self ..)))
      (fun χ hχ => hall χ (List.mem_cons_of_mem φ hχ))

private lemma soundness (L Γ : Set Formula) (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W)
    (_hL : IsNormalModalLogic L) (hF : IsFrameOf L F) (hΓ : ∀ φ ∈ Γ, Forces F V w φ) :
    Consistent L Γ := by
  rintro ⟨Δ, hΔ, hmem⟩
  exact forces_listImp Δ .bot (hF _ hmem V w) (fun χ hχ => hΓ χ (hΔ χ hχ))

private lemma imp_refl {L : Set Formula} (hL : IsNormalModalLogic L) (φ : Formula) :
    Formula.imp φ φ ∈ L := by
  have h1 := hL.2.1 φ (Formula.imp φ φ) φ
  have h2 := hL.1 φ (Formula.imp φ φ)
  have h3 := hL.2.2.2.2.1 _ _ h2 h1
  have h4 := hL.1 φ φ
  exact hL.2.2.2.2.1 _ _ h4 h3

private lemma imp_add_prefix {L : Set Formula} (hL : IsNormalModalLogic L)
    (α φ ψ : Formula) (h : Formula.imp φ ψ ∈ L) :
    Formula.imp (Formula.imp α φ) (Formula.imp α ψ) ∈ L := by
  have h1 := hL.2.2.2.2.1 _ _ h (hL.1 (Formula.imp φ ψ) α)
  exact hL.2.2.2.2.1 _ _ h1 (hL.2.1 α φ ψ)

private lemma imp_trans {L : Set Formula} (hL : IsNormalModalLogic L)
    {φ ψ χ : Formula} (h1 : Formula.imp φ ψ ∈ L) (h2 : Formula.imp ψ χ ∈ L) :
    Formula.imp φ χ ∈ L :=
  hL.2.2.2.2.1 _ _ h1 (imp_add_prefix hL φ ψ χ h2)

private lemma imp_listImp_of_right {L : Set Formula} (hL : IsNormalModalLogic L)
    (ψ : Formula) : ∀ Δ : List Formula, Formula.imp ψ (listImp Δ ψ) ∈ L
  | [] => imp_refl hL ψ
  | α :: Δ =>
    imp_trans hL (imp_listImp_of_right hL ψ Δ) (hL.1 (listImp Δ ψ) α)

private lemma listImp_imp_append_right {L : Set Formula} (hL : IsNormalModalLogic L)
    (Δ₂ : List Formula) (ψ : Formula) :
    ∀ Δ₁ : List Formula, Formula.imp (listImp Δ₁ ψ) (listImp (Δ₁ ++ Δ₂) ψ) ∈ L
  | [] => imp_listImp_of_right hL ψ Δ₂
  | α :: Δ₁ =>
    imp_add_prefix hL α (listImp Δ₁ ψ) (listImp (Δ₁ ++ Δ₂) ψ)
      (listImp_imp_append_right hL Δ₂ ψ Δ₁)

private lemma listImp_append_left {L : Set Formula} (hL : IsNormalModalLogic L)
    (Δ₂ : List Formula) (ψ : Formula) (h : listImp Δ₂ ψ ∈ L) :
    ∀ Δ₁ : List Formula, listImp (Δ₁ ++ Δ₂) ψ ∈ L
  | [] => h
  | α :: Δ₁ =>
    hL.2.2.2.2.1 _ _ (listImp_append_left hL Δ₂ ψ h Δ₁) (hL.1 (listImp (Δ₁ ++ Δ₂) ψ) α)

private lemma listImp_append_right {L : Set Formula} (hL : IsNormalModalLogic L)
    (Δ₁ Δ₂ : List Formula) (ψ : Formula) (h : listImp Δ₁ ψ ∈ L) :
    listImp (Δ₁ ++ Δ₂) ψ ∈ L :=
  hL.2.2.2.2.1 _ _ h (listImp_imp_append_right hL Δ₂ ψ Δ₁)

private lemma stronglyKripkeComplete_univ : StronglyKripkeComplete Set.univ := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ => trivial,
    fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => trivial⟩, ?_⟩
  intro Γ hcons
  exfalso
  exact hcons ⟨[], fun _ h => False.elim (List.not_mem_nil h), trivial⟩

private lemma stronglyKripkeComplete_inter (L₁ L₂ : Set Formula)
    (h₁ : StronglyKripkeComplete L₁) (h₂ : StronglyKripkeComplete L₂) :
    StronglyKripkeComplete (L₁ ∩ L₂) := by
  have hnorm : IsNormalModalLogic (L₁ ∩ L₂) := by
    have heq : L₁ ∩ L₂ = ⋂₀ ({L₁, L₂} : Set (Set Formula)) := by
      ext φ
      simp
    rw [heq]
    refine sInter_isNormal {L₁, L₂} ?_
    rintro L (rfl | rfl)
    · exact h₁.1
    · exact h₂.1
  refine ⟨hnorm, ?_⟩
  intro Γ hcons
  by_cases h1c : Consistent L₁ Γ
  · obtain ⟨F, V, w, hF, hΓ⟩ := h₁.2 Γ h1c
    exact ⟨F, V, w, fun φ hφ => hF φ hφ.1, hΓ⟩
  · have h2c : Consistent L₂ Γ := by
      intro h2d
      have h1d : Derives L₁ Γ .bot := Classical.not_not.mp h1c
      obtain ⟨Δ₁, hΔ₁, hm₁⟩ := h1d
      obtain ⟨Δ₂, hΔ₂, hm₂⟩ := h2d
      apply hcons
      refine ⟨Δ₁ ++ Δ₂, ?_, ?_⟩
      · intro ψ hψ
        rcases List.mem_append.mp hψ with hψ₁ | hψ₂
        · exact hΔ₁ ψ hψ₁
        · exact hΔ₂ ψ hψ₂
      · exact ⟨listImp_append_right h₁.1 Δ₁ Δ₂ .bot hm₁,
          listImp_append_left h₂.1 Δ₂ .bot hm₂ Δ₁⟩
    obtain ⟨F, V, w, hF, hΓ⟩ := h₂.2 Γ h2c
    exact ⟨F, V, w, fun φ hφ => hF φ hφ.2, hΓ⟩

private lemma completeLattice_of_logicSum_closed (C : Set (Set Formula))
    (hC_norm : ∀ L ∈ C, IsNormalModalLogic L)
    (hC_sum : ∀ S : Set (Set Formula), S ⊆ C → logicSum S ∈ C)
    (S : Set (Set Formula)) (hS : S ⊆ C) :
    (∃ supL ∈ C, (∀ L ∈ S, L ⊆ supL) ∧ (∀ K ∈ C, (∀ L ∈ S, L ⊆ K) → supL ⊆ K)) ∧
    (∃ infL ∈ C, (∀ L ∈ S, infL ⊆ L) ∧ (∀ K ∈ C, (∀ L ∈ S, K ⊆ L) → K ⊆ infL)) := by
  constructor
  · refine ⟨logicSum S, hC_sum S hS, fun L hL => subset_logicSum S hL, ?_⟩
    intro K hKC hsub
    exact logicSum_minimal S (hC_norm K hKC) hsub
  · let LB : Set (Set Formula) := { K ∈ C | ∀ L ∈ S, K ⊆ L }
    have hLB : LB ⊆ C := fun _ hK => hK.1
    refine ⟨logicSum LB, hC_sum LB hLB, ?_, ?_⟩
    · intro L hLS
      exact logicSum_minimal LB (hC_norm L (hS hLS)) (fun K hK => hK.2 L hLS)
    · intro K hKC hsub
      exact subset_logicSum LB ⟨hKC, hsub⟩

end OMA.P_mo_473464

theorem OMA.solution : type_of% @OMA.S_mo_473464.main :=
  ⟨fun ℒ =>
    ⟨OMA.P_mo_473464.sInter_isNormal ℒ,
     OMA.P_mo_473464.logicSum_isNormal ℒ,
     fun _ hL => OMA.P_mo_473464.subset_logicSum ℒ hL,
     fun _ hK hsub => OMA.P_mo_473464.logicSum_minimal ℒ hK hsub⟩,
   fun F =>
    ⟨OMA.P_mo_473464.frameLogic_isNormal F,
     OMA.P_mo_473464.isFrameOf_logicSum_iff F⟩,
   OMA.P_mo_473464.soundness,
   ⟨OMA.P_mo_473464.stronglyKripkeComplete_univ,
    OMA.P_mo_473464.stronglyKripkeComplete_inter⟩,
   OMA.P_mo_473464.completeLattice_of_logicSum_closed⟩

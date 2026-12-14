import OMAStatements.S_mo_90604

private lemma isLocalHomeomorph_prodMap {A B C D : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {f : A → C} {g : B → D} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨a, b⟩
  rcases hf a with ⟨e₁, ha, rfl⟩
  rcases hg b with ⟨e₂, hb, rfl⟩
  exact ⟨e₁.prod e₂, ⟨ha, hb⟩, rfl⟩

private lemma isLocalHomeomorph_sumElim {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → C} {g : B → C} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Sum.elim f g) := by
  intro x
  cases x with
  | inl a =>
    rcases hf a with ⟨e, ha, rfl⟩
    refine ⟨{
      toFun := Sum.elim e g
      invFun := Sum.inl ∘ e.symm
      source := Sum.inl '' e.source
      target := e.target
      map_source' := by rintro _ ⟨a', ha', rfl⟩; exact e.map_source ha'
      map_target' := by intro c hc; exact ⟨e.symm c, e.map_target hc, rfl⟩
      left_inv' := by rintro _ ⟨a', ha', rfl⟩; simp [e.left_inv ha']
      right_inv' := by intro c hc; simp [e.right_inv hc]
      open_source := by
        rw [isOpen_sum_iff]
        refine ⟨?_, by simp⟩
        rw [Set.preimage_image_eq _ Sum.inl_injective]
        exact e.open_source
      open_target := e.open_target
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_restrict]
        have h1 : ContinuousOn e e.source := e.continuousOn_toFun
        rw [continuousOn_iff_continuous_restrict] at h1
        have h2 : Continuous (fun y : (Sum.inl '' e.source : Set (A ⊕ B)) =>
            (⟨Sum.elim id (fun _ => a) y.1, by
              rcases y.2 with ⟨a', ha', hy⟩
              rw [← hy]; exact ha'⟩ : e.source)) :=
          Continuous.subtype_mk ((continuous_id.sumElim continuous_const).comp continuous_subtype_val) _
        exact (h1.comp h2).congr (by rintro ⟨y, ⟨a', ha', rfl⟩⟩; rfl)
      continuousOn_invFun := continuous_inl.comp_continuousOn e.continuousOn_invFun
    }, ⟨a, ha, rfl⟩, rfl⟩
  | inr b =>
    rcases hg b with ⟨e, hb, rfl⟩
    refine ⟨{
      toFun := Sum.elim f e
      invFun := Sum.inr ∘ e.symm
      source := Sum.inr '' e.source
      target := e.target
      map_source' := by rintro _ ⟨b', hb', rfl⟩; exact e.map_source hb'
      map_target' := by intro c hc; exact ⟨e.symm c, e.map_target hc, rfl⟩
      left_inv' := by rintro _ ⟨b', hb', rfl⟩; simp [e.left_inv hb']
      right_inv' := by intro c hc; simp [e.right_inv hc]
      open_source := by
        rw [isOpen_sum_iff]
        refine ⟨by simp, ?_⟩
        rw [Set.preimage_image_eq _ Sum.inr_injective]
        exact e.open_source
      open_target := e.open_target
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_restrict]
        have h1 : ContinuousOn e e.source := e.continuousOn_toFun
        rw [continuousOn_iff_continuous_restrict] at h1
        have h2 : Continuous (fun y : (Sum.inr '' e.source : Set (A ⊕ B)) =>
            (⟨Sum.elim (fun _ => b) id y.1, by
              rcases y.2 with ⟨b', hb', hy⟩
              rw [← hy]; exact hb'⟩ : e.source)) :=
          Continuous.subtype_mk ((continuous_const.sumElim continuous_id).comp continuous_subtype_val) _
        exact (h1.comp h2).congr (by rintro ⟨y, ⟨b', hb', rfl⟩⟩; rfl)
      continuousOn_invFun := continuous_inr.comp_continuousOn e.continuousOn_invFun
    }, ⟨b, hb, rfl⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_90604.main := by
  intro X L₀ L₁ _ _ _ p₀ p₁ hp₀ hp₁ hne₀ hne₁ hlo₀ hlo₁
  let I : Type := Set.Icc (0 : ℝ) 1
  let I₀ : Set I := { t | t.1 < 1 }
  let I₁ : Set I := { t | 0 < t.1 }
  have hI₀_open : IsOpen I₀ := isOpen_lt continuous_subtype_val continuous_const
  have hI₁_open : IsOpen I₁ := isOpen_lt continuous_const continuous_subtype_val
  let L : Type := (L₀ × I₀) ⊕ (L₁ × I₁)
  let p : L → X × I := Sum.elim (Prod.map p₀ Subtype.val) (Prod.map p₁ Subtype.val)
  have hp : IsLocalHomeomorph p := by
    have h0 : IsLocalHomeomorph (Prod.map p₀ (Subtype.val : I₀ → I)) :=
      isLocalHomeomorph_prodMap hp₀ hI₀_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have h1 : IsLocalHomeomorph (Prod.map p₁ (Subtype.val : I₁ → I)) :=
      isLocalHomeomorph_prodMap hp₁ hI₁_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact isLocalHomeomorph_sumElim h0 h1
  have hne : ∀ q : X × I, Nonempty { y : L // p y = q } := by
    rintro ⟨x, t⟩
    by_cases ht : t.1 < 1
    · rcases hne₀ x with ⟨⟨y₀, hy₀⟩⟩
      exact ⟨⟨Sum.inl (y₀, ⟨t, ht⟩), by simp [p, hy₀]⟩⟩
    · have ht1 : 0 < t.1 := by linarith [t.2.1, t.2.2]
      rcases hne₁ x with ⟨⟨y₁, hy₁⟩⟩
      exact ⟨⟨Sum.inr (y₁, ⟨t, ht1⟩), by simp [p, hy₁]⟩⟩
  let embed : ∀ q : X × I, { y : L // p y = q } →
      Lex ({ z : L₀ // p₀ z = q.1 } ⊕ { z : L₁ // p₁ z = q.1 }) := fun q y =>
    match y with
    | ⟨Sum.inl (a, _), h⟩ => toLex (Sum.inl ⟨a, congrArg Prod.fst h⟩)
    | ⟨Sum.inr (b, _), h⟩ => toLex (Sum.inr ⟨b, congrArg Prod.fst h⟩)
  have hembed_inj : ∀ q : X × I, Function.Injective (embed q) := by
    intro q y₁ y₂ h
    rcases y₁ with ⟨y₁, hy₁⟩
    rcases y₂ with ⟨y₂, hy₂⟩
    cases y₁ with
    | inl a₁ =>
      cases y₂ with
      | inl a₂ =>
        rcases a₁ with ⟨a₁, t₁⟩
        rcases a₂ with ⟨a₂, t₂⟩
        simp only [embed, toLex_inj, Sum.inl.injEq] at h
        have ha : a₁ = a₂ := congrArg Subtype.val h
        have ht : t₁.1 = t₂.1 := by
          have h1 := congrArg Prod.snd hy₁
          have h2 := congrArg Prod.snd hy₂
          simp only [p, Sum.elim_inl, Prod.map_apply] at h1 h2
          exact h1.trans h2.symm
        ext
        simp [ha, Subtype.ext ht]
      | inr b₂ => simp [embed] at h
    | inr b₁ =>
      cases y₂ with
      | inl a₂ => simp [embed] at h
      | inr b₂ =>
        rcases b₁ with ⟨b₁, t₁⟩
        rcases b₂ with ⟨b₂, t₂⟩
        simp only [embed, toLex_inj, Sum.inr.injEq] at h
        have hb : b₁ = b₂ := congrArg Subtype.val h
        have ht : t₁.1 = t₂.1 := by
          have h1 := congrArg Prod.snd hy₁
          have h2 := congrArg Prod.snd hy₂
          simp only [p, Sum.elim_inr, Prod.map_apply] at h1 h2
          exact h1.trans h2.symm
        ext
        simp [hb, Subtype.ext ht]
  let hlo : ∀ q : X × I, LinearOrder { y : L // p y = q } := fun q =>
    @LinearOrder.lift' _ _
      (@Sum.Lex.linearOrder _ _ (hlo₀ q.1) (hlo₁ q.1))
      (embed q) (hembed_inj q)
  refine ⟨L, inferInstance, p, hp, hne, hlo, ?_, ?_⟩
  · intro x
    let q0 : X × I := (x, ⟨0, by norm_num⟩)
    have h0_mem : (⟨0, by norm_num⟩ : I) ∈ I₀ := by show (0 : ℝ) < 1; norm_num
    refine ⟨@RelIso.mk _ _ (@LE.le _ (hlo q0).toLE) (@LE.le _ (hlo₀ x).toLE)
      { toFun := fun y =>
          match y with
          | ⟨Sum.inl (a, _), h⟩ => ⟨a, congrArg Prod.fst h⟩
          | ⟨Sum.inr (_, t), h⟩ => by
            exfalso
            have ht := congrArg Prod.snd h
            simp only [p, Sum.elim_inr, Prod.map_apply] at ht
            have hpos : (0 : ℝ) < t.1.1 := t.2
            rw [ht] at hpos
            exact lt_irrefl (0 : ℝ) hpos
        invFun := fun z => ⟨Sum.inl (z.1, ⟨⟨0, by norm_num⟩, h0_mem⟩), by simp [p, q0, z.2]⟩
        left_inv := by
          rintro ⟨y, hy⟩
          cases y with
          | inl a =>
            rcases a with ⟨a, t⟩
            have ht : t.1 = ⟨0, by norm_num⟩ := congrArg Prod.snd hy
            have ht' : (⟨⟨0, by norm_num⟩, h0_mem⟩ : I₀) = t := Subtype.ext ht.symm
            exact Subtype.ext (congrArg (fun s => Sum.inl (a, s)) ht')
          | inr b =>
            rcases b with ⟨b, t⟩
            have ht := congrArg Prod.snd hy
            simp only [p, Sum.elim_inr, Prod.map_apply] at ht
            have hpos : (0 : ℝ) < t.1.1 := t.2
            rw [ht] at hpos
            exact (lt_irrefl (0 : ℝ) hpos).elim
        right_inv := by rintro ⟨z, hz⟩; rfl } ?_⟩
    intro y₁ y₂
    rcases y₁ with ⟨y₁, hy₁⟩
    rcases y₂ with ⟨y₂, hy₂⟩
    cases y₁ with
    | inl a₁ =>
      cases y₂ with
      | inl a₂ =>
        rcases a₁ with ⟨a₁, t₁⟩
        rcases a₂ with ⟨a₂, t₂⟩
        change @LE.le _ (hlo₀ x).toLE ⟨a₁, _⟩ ⟨a₂, _⟩ ↔
          @LE.le _ (@Sum.Lex.linearOrder _ _ (hlo₀ x) (hlo₁ x)).toLE
            (toLex (Sum.inl ⟨a₁, _⟩)) (toLex (Sum.inl ⟨a₂, _⟩))
        exact ⟨Sum.Lex.inl, fun h => by cases h; assumption⟩
      | inr b₂ =>
        rcases b₂ with ⟨b₂, t₂⟩
        have ht := congrArg Prod.snd hy₂
        simp only [p, Sum.elim_inr, Prod.map_apply] at ht
        have hpos : (0 : ℝ) < t₂.1.1 := t₂.2
        rw [ht] at hpos
        exact (lt_irrefl (0 : ℝ) hpos).elim
    | inr b₁ =>
      rcases b₁ with ⟨b₁, t₁⟩
      have ht := congrArg Prod.snd hy₁
      simp only [p, Sum.elim_inr, Prod.map_apply] at ht
      have hpos : (0 : ℝ) < t₁.1.1 := t₁.2
      rw [ht] at hpos
      exact (lt_irrefl (0 : ℝ) hpos).elim
  · intro x
    let q1 : X × I := (x, ⟨1, by norm_num⟩)
    have h1_mem : (⟨1, by norm_num⟩ : I) ∈ I₁ := by show (0 : ℝ) < 1; norm_num
    refine ⟨@RelIso.mk _ _ (@LE.le _ (hlo q1).toLE) (@LE.le _ (hlo₁ x).toLE)
      { toFun := fun y =>
          match y with
          | ⟨Sum.inl (_, t), h⟩ => by
            exfalso
            have ht := congrArg Prod.snd h
            simp only [p, Sum.elim_inl, Prod.map_apply] at ht
            have hlt : t.1.1 < (1 : ℝ) := t.2
            rw [ht] at hlt
            exact lt_irrefl (1 : ℝ) hlt
          | ⟨Sum.inr (b, _), h⟩ => ⟨b, congrArg Prod.fst h⟩
        invFun := fun z => ⟨Sum.inr (z.1, ⟨⟨1, by norm_num⟩, h1_mem⟩), by simp [p, q1, z.2]⟩
        left_inv := by
          rintro ⟨y, hy⟩
          cases y with
          | inl a =>
            rcases a with ⟨a, t⟩
            have ht := congrArg Prod.snd hy
            simp only [p, Sum.elim_inl, Prod.map_apply] at ht
            have hlt : t.1.1 < (1 : ℝ) := t.2
            rw [ht] at hlt
            exact (lt_irrefl (1 : ℝ) hlt).elim
          | inr b =>
            rcases b with ⟨b, t⟩
            have ht : t.1 = ⟨1, by norm_num⟩ := congrArg Prod.snd hy
            have ht' : (⟨⟨1, by norm_num⟩, h1_mem⟩ : I₁) = t := Subtype.ext ht.symm
            exact Subtype.ext (congrArg (fun s => Sum.inr (b, s)) ht')
        right_inv := by rintro ⟨z, hz⟩; rfl } ?_⟩
    intro y₁ y₂
    rcases y₁ with ⟨y₁, hy₁⟩
    rcases y₂ with ⟨y₂, hy₂⟩
    cases y₁ with
    | inl a₁ =>
      rcases a₁ with ⟨a₁, t₁⟩
      have ht := congrArg Prod.snd hy₁
      simp only [p, Sum.elim_inl, Prod.map_apply] at ht
      have hlt : t₁.1.1 < (1 : ℝ) := t₁.2
      rw [ht] at hlt
      exact (lt_irrefl (1 : ℝ) hlt).elim
    | inr b₁ =>
      cases y₂ with
      | inl a₂ =>
        rcases a₂ with ⟨a₂, t₂⟩
        have ht := congrArg Prod.snd hy₂
        simp only [p, Sum.elim_inl, Prod.map_apply] at ht
        have hlt : t₂.1.1 < (1 : ℝ) := t₂.2
        rw [ht] at hlt
        exact (lt_irrefl (1 : ℝ) hlt).elim
      | inr b₂ =>
        rcases b₁ with ⟨b₁, t₁⟩
        rcases b₂ with ⟨b₂, t₂⟩
        change @LE.le _ (hlo₁ x).toLE ⟨b₁, _⟩ ⟨b₂, _⟩ ↔
          @LE.le _ (@Sum.Lex.linearOrder _ _ (hlo₀ x) (hlo₁ x)).toLE
            (toLex (Sum.inr ⟨b₁, _⟩)) (toLex (Sum.inr ⟨b₂, _⟩))
        exact ⟨Sum.Lex.inr, fun h => by cases h; assumption⟩

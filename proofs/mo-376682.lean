import OMAStatements.S_mo_376682

open OMA.S_mo_376682

private def wedgeInl (X : Type) [TopologicalSpace X] (x0 : X) : C(X, Wedge X x0) :=
  ⟨fun x => Quotient.mk (wedgeSetoid X x0) (Sum.inl x),
   continuous_quot_mk.comp continuous_inl⟩

private def wedgeInr (X : Type) [TopologicalSpace X] (x0 : X) : C(X, Wedge X x0) :=
  ⟨fun x => Quotient.mk (wedgeSetoid X x0) (Sum.inr x),
   continuous_quot_mk.comp continuous_inr⟩

private def hofibInl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0) :
    Hofib f y0 → Hofib (wedgeMap f hf) (wedgeBase Y y0) :=
  fun p =>
    ⟨(wedgeInl X x0 p.1.1, (wedgeInl Y y0).comp p.1.2),
     by
       change Quotient.mk (wedgeSetoid Y y0) (Sum.inl (p.1.2 0)) = wedgeBase Y y0
       rw [p.2.1]; rfl,
     by
       change Quotient.mk (wedgeSetoid Y y0) (Sum.inl (p.1.2 1)) =
         wedgeMap f hf (Quotient.mk (wedgeSetoid X x0) (Sum.inl p.1.1))
       rw [p.2.2]; rfl⟩

private def hofibInr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0) :
    Hofib f y0 → Hofib (wedgeMap f hf) (wedgeBase Y y0) :=
  fun p =>
    ⟨(wedgeInr X x0 p.1.1, (wedgeInr Y y0).comp p.1.2),
     by
       change Quotient.mk (wedgeSetoid Y y0) (Sum.inr (p.1.2 0)) = wedgeBase Y y0
       rw [p.2.1]
       exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)),
     by
       change Quotient.mk (wedgeSetoid Y y0) (Sum.inr (p.1.2 1)) =
         wedgeMap f hf (Quotient.mk (wedgeSetoid X x0) (Sum.inr p.1.1))
       rw [p.2.2]; rfl⟩

private lemma hofibInl_base_eq_hofibInr_base {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0) :
    hofibInl x0 y0 f hf (hofibBase f x0 y0 hf) =
      hofibInr x0 y0 f hf (hofibBase f x0 y0 hf) := by
  apply Subtype.ext
  apply Prod.ext
  · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · ext t
    exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma continuous_hofibInl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0) :
    Continuous (hofibInl x0 y0 f hf) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (wedgeInl X x0).continuous.comp (continuous_fst.comp continuous_subtype_val)
  · exact (ContinuousMap.continuous_postcomp (wedgeInl Y y0)).comp
      (continuous_snd.comp continuous_subtype_val)

private lemma continuous_hofibInr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0) :
    Continuous (hofibInr x0 y0 f hf) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (wedgeInr X x0).continuous.comp (continuous_fst.comp continuous_subtype_val)
  · exact (ContinuousMap.continuous_postcomp (wedgeInr Y y0)).comp
      (continuous_snd.comp continuous_subtype_val)

theorem OMA.solution : type_of% @OMA.S_mo_376682.main := by
  intro X Y _ _ x0 y0 f hf
  let Φ : Wedge (Hofib f y0) (hofibBase f x0 y0 hf) →
      Hofib (wedgeMap f hf) (wedgeBase Y y0) :=
    Quotient.lift (Sum.elim (hofibInl x0 y0 f hf) (hofibInr x0 y0 f hf)) (by
      intro a b hab
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hofibInl_base_eq_hofibInr_base x0 y0 f hf
      · exact (hofibInl_base_eq_hofibInr_base x0 y0 f hf).symm)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · exact continuous_quot_lift _
      (continuous_sum_dom.mpr ⟨continuous_hofibInl x0 y0 f hf, continuous_hofibInr x0 y0 f hf⟩)
  · intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun s1 s2 h => ?_) hq
    cases s1 with
    | inl p1 =>
      cases s2 with
      | inl p2 =>
        congr 1
        have h1 : p1.1.1 = p2.1.1 := by
          have hx := Quotient.exact (congrArg (fun p => p.1.1) h)
          rcases hx with hx | ⟨_, hx⟩ | ⟨hx, _⟩
          · exact Sum.inl.inj hx
          · cases hx
          · cases hx
        have h2 : p1.1.2 = p2.1.2 := by
          ext t
          have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
          rcases ht with ht | ⟨_, ht⟩ | ⟨ht, _⟩
          · exact Sum.inl.inj ht
          · cases ht
          · cases ht
        exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 h2))
      | inr p2 =>
        have hx := Quotient.exact (congrArg (fun p => p.1.1) h)
        have h1 : p1.1.1 = x0 ∧ p2.1.1 = x0 := by
          rcases hx with hx | ⟨hx1, hx2⟩ | ⟨hx1, _⟩
          · cases hx
          · exact ⟨Sum.inl.inj hx1, Sum.inr.inj hx2⟩
          · cases hx1
        have h2 : p1.1.2 = ContinuousMap.const unitInterval y0 ∧
            p2.1.2 = ContinuousMap.const unitInterval y0 := by
          constructor <;> ext t
          · have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
            rcases ht with ht | ⟨ht1, _⟩ | ⟨ht1, _⟩
            · cases ht
            · exact Sum.inl.inj ht1
            · cases ht1
          · have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
            rcases ht with ht | ⟨_, ht2⟩ | ⟨ht1, _⟩
            · cases ht
            · exact Sum.inr.inj ht2
            · cases ht1
        have hp1 : p1 = hofibBase f x0 y0 hf := Subtype.ext (Prod.ext h1.1 h2.1)
        have hp2 : p2 = hofibBase f x0 y0 hf := Subtype.ext (Prod.ext h1.2 h2.2)
        subst hp1; subst hp2
        exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | inr p1 =>
      cases s2 with
      | inl p2 =>
        have hx := Quotient.exact (congrArg (fun p => p.1.1) h)
        have h1 : p1.1.1 = x0 ∧ p2.1.1 = x0 := by
          rcases hx with hx | ⟨hx1, _⟩ | ⟨hx1, hx2⟩
          · cases hx
          · cases hx1
          · exact ⟨Sum.inr.inj hx1, Sum.inl.inj hx2⟩
        have h2 : p1.1.2 = ContinuousMap.const unitInterval y0 ∧
            p2.1.2 = ContinuousMap.const unitInterval y0 := by
          constructor <;> ext t
          · have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
            rcases ht with ht | ⟨ht1, _⟩ | ⟨ht1, _⟩
            · cases ht
            · cases ht1
            · exact Sum.inr.inj ht1
          · have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
            rcases ht with ht | ⟨ht1, _⟩ | ⟨_, ht2⟩
            · cases ht
            · cases ht1
            · exact Sum.inl.inj ht2
        have hp1 : p1 = hofibBase f x0 y0 hf := Subtype.ext (Prod.ext h1.1 h2.1)
        have hp2 : p2 = hofibBase f x0 y0 hf := Subtype.ext (Prod.ext h1.2 h2.2)
        subst hp1; subst hp2
        exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | inr p2 =>
        congr 1
        have h1 : p1.1.1 = p2.1.1 := by
          have hx := Quotient.exact (congrArg (fun p => p.1.1) h)
          rcases hx with hx | ⟨hx, _⟩ | ⟨_, hx⟩
          · exact Sum.inr.inj hx
          · cases hx
          · cases hx
        have h2 : p1.1.2 = p2.1.2 := by
          ext t
          have ht := Quotient.exact (congrArg (fun p => p.1.2 t) h)
          rcases ht with ht | ⟨ht, _⟩ | ⟨_, ht⟩
          · exact Sum.inr.inj ht
          · cases ht
          · cases ht
        exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 h2))
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t; rfl

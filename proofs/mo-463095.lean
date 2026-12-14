import OMAStatements.S_mo_463095

open OMA.S_mo_463095

namespace OMA.P_mo_463095

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev cap (A B : OpenSet X) : OpenSet X := ⟨A.1 ∩ B.1, A.2.inter B.2⟩
abbrev cup (A B : OpenSet X) : OpenSet X := ⟨A.1 ∪ B.1, A.2.union B.2⟩

def pair (A B : OpenSet X) : Bool → OpenSet X
  | true => A
  | false => B

lemma pair_cover (A B : OpenSet X) : (cup A B).1 = ⋃ b, (pair A B b).1 := by
  ext x
  constructor
  · rintro (h | h)
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  · intro h
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

lemma res_pair {G : Presheaf X} {A B W W' : OpenSet X}
    (e : W = W') (a : G.obj A) (b : G.obj B)
    (ha : W.1 ⊆ A.1) (hb : W.1 ⊆ B.1)
    (ha' : W'.1 ⊆ A.1) (hb' : W'.1 ⊆ B.1)
    (h : G.res ha a = G.res hb b) : G.res ha' a = G.res hb' b := by
  subst W'
  exact h

lemma glue_pair {G : Presheaf X} (hg : IsSheaf G) (A B : OpenSet X)
    (a : G.obj A) (b : G.obj B)
    (h : G.res (V := cap A B) Set.inter_subset_left a =
      G.res (V := cap A B) Set.inter_subset_right b) :
    ∃ s : G.obj (cup A B), G.res Set.subset_union_left s = a ∧
      G.res Set.subset_union_right s = b := by
  let fam : ∀ i, G.obj (pair A B i) := fun i => match i with
    | true => a
    | false => b
  obtain ⟨s, hs⟩ := (hg (cup A B) Bool (pair A B) (pair_cover A B)).2 fam (by
    intro i j
    cases i <;> cases j
    · rfl
    · exact res_pair (Subtype.ext (Set.inter_comm _ _)) b a _ _ _ _ h.symm
    · exact h
    · rfl)
  exact ⟨s, hs true, hs false⟩

abbrev img (f : X → Y) (ho : IsOpenMap f) (U : OpenSet X) : OpenSet Y :=
  ⟨f '' U.1, ho U.1 U.2⟩

lemma eval_res (f : X → Y) (G : Presheaf Y) (ho : IsOpenMap f)
    {U V : OpenSet X} (h : V.1 ⊆ U.1) (s : (inverseImagePresheaf f G).obj U) :
    openMapColimitEval f G ho V ((inverseImagePresheaf f G).res h s) =
      G.res (U := img f ho U) (V := img f ho V) (Set.image_mono h)
        (openMapColimitEval f G ho U s) := by
  refine Quot.inductionOn s fun a => ?_
  exact (G.res_comp (Set.image_mono h) a.hsub a.sec).symm

lemma open_case (f : X → Y) (G : Presheaf Y) (ho : IsOpenMap f)
    (hi : Function.Injective f) (hg : IsSheaf G) :
    (∀ U : OpenSet X, Function.Bijective (openMapColimitEval f G ho U)) ∧
      IsSheaf (inverseImagePresheaf f G) := by
  have bij (U : OpenSet X) : Function.Bijective (openMapColimitEval f G ho U) := by
    constructor
    · intro s t
      refine Quot.inductionOn s fun a => Quot.inductionOn t fun b h => ?_
      exact Quot.sound ⟨img f ho U, Set.Subset.rfl, a.hsub, b.hsub, h⟩
    · intro s
      exact ⟨Quot.mk _ ⟨img f ho U, Set.Subset.rfl, s⟩, G.res_id _ s⟩
  refine ⟨bij, ?_⟩
  intro U ι Us hc
  have hc' : (img f ho U).1 = ⋃ i, (img f ho (Us i)).1 := by
    change f '' U.1 = ⋃ i, f '' (Us i).1
    rw [hc, Set.image_iUnion]
  have hg' := hg (img f ho U) ι (fun i => img f ho (Us i)) hc'
  constructor
  · intro s t h
    apply (bij U).1
    apply hg'.1
    intro i
    let hi' : (Us i).1 ⊆ U.1 := hc ▸ Set.subset_iUnion (fun j => (Us j).1) i
    rw [← eval_res f G ho hi' s, ← eval_res f G ho hi' t, h i]
  · intro fam h
    let fam' := fun i => openMapColimitEval f G ho (Us i) (fam i)
    obtain ⟨s, hs⟩ := hg'.2 fam' (by
      intro i j
      have e : img f ho (cap (Us i) (Us j)) = cap (img f ho (Us i)) (img f ho (Us j)) :=
        Subtype.ext (Set.image_inter hi)
      apply res_pair e (fam' i) (fam' j) (Set.image_mono Set.inter_subset_left)
        (Set.image_mono Set.inter_subset_right)
      rw [← eval_res f G ho (V := cap (Us i) (Us j)) Set.inter_subset_left (fam i),
        ← eval_res f G ho (V := cap (Us i) (Us j)) Set.inter_subset_right (fam j), h i j])
    obtain ⟨t, ht⟩ := (bij U).2 s
    refine ⟨t, fun i => (bij (Us i)).1 ?_⟩
    rw [eval_res, ht, hs i]

def point (p : Y) : Presheaf Y where
  obj U := p ∈ U.1 → Bool
  res h s hp := s (h hp)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

lemma point_sheaf (p : Y) : IsSheaf (point p) := by
  classical
  intro U ι Us hc
  have cover (hp : p ∈ U.1) : ∃ i, p ∈ (Us i).1 := Set.mem_iUnion.mp (hc ▸ hp)
  constructor
  · intro s t h
    funext hp
    obtain ⟨i, hi⟩ := cover hp
    exact congrFun (h i) hi
  · intro fam h
    refine ⟨fun hp => fam (cover hp).choose (cover hp).choose_spec, fun i => ?_⟩
    funext hi
    let w := cover ((hc ▸ Set.subset_iUnion (fun j => (Us j).1) i) hi)
    exact congrFun (h w.choose i) ⟨w.choose_spec, hi⟩

def readPoint (f : X → Y) (p : Y) (A : OpenSet X)
    (ha : ∀ V : OpenSet Y, f '' A.1 ⊆ V.1 → p ∈ V.1) :
    (inverseImagePresheaf f (point p)).obj A → Bool :=
  Quot.lift (fun a => a.sec (ha a.V a.hsub)) (by
    rintro a b ⟨W, hw, _, _, he⟩
    exact congrFun he (ha W hw))

lemma point_fails (f : X → Y) (p : Y) (A B : OpenSet X)
    (hd : A.1 ∩ B.1 = ∅)
    (ha : ∀ V : OpenSet Y, f '' A.1 ⊆ V.1 → p ∈ V.1)
    (hb : ∀ V : OpenSet Y, f '' B.1 ⊆ V.1 → p ∈ V.1) :
    ¬ IsSheaf (inverseImagePresheaf f (point p)) := by
  intro hg
  let topOpen : OpenSet Y := ⟨Set.univ, isOpen_univ⟩
  let a : (inverseImagePresheaf f (point p)).obj A :=
    Quot.mk _ ⟨topOpen, Set.subset_univ _, fun _ => true⟩
  let b : (inverseImagePresheaf f (point p)).obj B :=
    Quot.mk _ ⟨topOpen, Set.subset_univ _, fun _ => false⟩
  have h : (inverseImagePresheaf f (point p)).res (V := cap A B) Set.inter_subset_left a =
      (inverseImagePresheaf f (point p)).res (V := cap A B) Set.inter_subset_right b := by
    refine Quot.sound ⟨⟨∅, isOpen_empty⟩, ?_, Set.empty_subset _, Set.empty_subset _, ?_⟩
    · change f '' (A.1 ∩ B.1) ⊆ ∅
      simp [hd]
    · exact funext fun hp => hp.elim
  obtain ⟨s, hsa, hsb⟩ := glue_pair hg A B a b h
  have e (t : (inverseImagePresheaf f (point p)).obj (cup A B)) :
      readPoint f p A ha ((inverseImagePresheaf f (point p)).res Set.subset_union_left t) =
      readPoint f p B hb ((inverseImagePresheaf f (point p)).res Set.subset_union_right t) :=
    Quot.inductionOn t fun _ => rfl
  have bad := e s
  rw [hsa, hsb] at bad
  exact Bool.noConfusion bad

def genericTopology : TopologicalSpace (Fin 3) where
  IsOpen s := s = ∅ ∨ 0 ∈ s
  isOpen_univ := Or.inr trivial
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    all_goals first | exact Or.inr ⟨hs, ht⟩ | exact Or.inl (by simp)
  isOpen_sUnion S hs := by
    by_cases h : ⋃₀ S = ∅
    · exact Or.inl h
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h
      obtain ⟨s, hs', hxs⟩ := Set.mem_sUnion.mp hx
      rcases hs s hs' with rfl | hp
      · exact hxs.elim
      · exact Or.inr (Set.mem_sUnion_of_mem hp hs')

lemma germ_exact (f : X → Y) (G : Presheaf Y) (U : OpenSet X)
    {a b : InvGerm f G U} (h : Quot.mk _ a = Quot.mk (invGermRel f G U) b) :
    invGermRel f G U a b := by
  let S : Setoid (InvGerm f G U) := ⟨invGermRel f G U, by
    constructor
    · intro c
      exact ⟨c.V, c.hsub, Set.Subset.rfl, Set.Subset.rfl, rfl⟩
    · rintro c d ⟨W, hw, hc, hd, he⟩
      exact ⟨W, hw, hd, hc, he.symm⟩
    · rintro c d e ⟨V, hv, hc, hd, hcd⟩ ⟨W, hw, hd', he, hde⟩
      refine ⟨cap V W, fun x hx => ⟨hv hx, hw hx⟩,
        Set.inter_subset_left.trans hc, Set.inter_subset_right.trans he, ?_⟩
      have hleft := congrArg (G.res (V := cap V W) Set.inter_subset_left) hcd
      have hright := congrArg (G.res (V := cap V W) Set.inter_subset_right) hde
      simp only [G.res_comp] at hleft hright
      exact hleft.trans hright⟩
  exact Quotient.exact (s := S) h

lemma separate_case (f : X → Y) (G : Presheaf Y) (A B : OpenSet X) (hg : IsSheaf G)
    (sep : ∀ W : OpenSet Y, f '' (A.1 ∩ B.1) ⊆ W.1 →
      ∃ V T : OpenSet Y, f '' A.1 ⊆ V.1 ∧ f '' B.1 ⊆ T.1 ∧ V.1 ∩ T.1 ⊆ W.1)
    (s : (inverseImagePresheaf f G).obj A) (t : (inverseImagePresheaf f G).obj B)
    (h : (inverseImagePresheaf f G).res (V := cap A B) Set.inter_subset_left s =
      (inverseImagePresheaf f G).res (V := cap A B) Set.inter_subset_right t) :
    ∃ u : (inverseImagePresheaf f G).obj (cup A B),
      (inverseImagePresheaf f G).res Set.subset_union_left u = s ∧
      (inverseImagePresheaf f G).res Set.subset_union_right u = t := by
  revert h
  refine Quot.inductionOn s fun a => Quot.inductionOn t fun b h => ?_
  obtain ⟨W, hw, hwa, hwb, he⟩ := germ_exact f G (cap A B) h
  obtain ⟨V, T, hv, ht, hvt⟩ := sep W hw
  let L := cap V a.V
  let R := cap T b.V
  have hL : f '' A.1 ⊆ L.1 := fun _ hx => ⟨hv hx, a.hsub hx⟩
  have hR : f '' B.1 ⊆ R.1 := fun _ hx => ⟨ht hx, b.hsub hx⟩
  have hw' : (cap L R).1 ⊆ W.1 := fun _ hx => hvt ⟨hx.1.1, hx.2.1⟩
  have h' : G.res (V := cap L R) Set.inter_subset_left
      (G.res (V := L) Set.inter_subset_right a.sec) =
      G.res (V := cap L R) Set.inter_subset_right
      (G.res (V := R) Set.inter_subset_right b.sec) := by
    simpa only [G.res_comp] using congrArg (G.res (V := cap L R) hw') he
  obtain ⟨u, hu, hu'⟩ := glue_pair hg L R _ _ h'
  have himg : f '' (cup A B).1 ⊆ (cup L R).1 := by
    change f '' (A.1 ∪ B.1) ⊆ L.1 ∪ R.1
    rw [Set.image_union]
    exact Set.union_subset_union hL hR
  refine ⟨Quot.mk _ ⟨cup L R, himg, u⟩, ?_, ?_⟩
  · exact Quot.sound ⟨L, hL, Set.subset_union_left, Set.inter_subset_right, hu⟩
  · exact Quot.sound ⟨R, hR, Set.subset_union_right, Set.inter_subset_right, hu'⟩

end OMA.P_mo_463095

open OMA.P_mo_463095

theorem OMA.solution : type_of% @OMA.S_mo_463095.main := by
  refine ⟨?_, ?_, ?_, separate_case⟩
  · intro X Y _ _ f G _ ho hi hg
    exact open_case f G ho hi hg
  · intro _ _ hBool hUnit
    dsimp only
    refine ⟨continuous_const, fun _ _ => hUnit _, point (), point_sheaf (), ?_⟩
    apply point_fails _ () ⟨{true}, hBool _⟩ ⟨{false}, hBool _⟩
    · ext x
      cases x <;> simp
    · exact fun V h => h ⟨true, rfl, rfl⟩
    · exact fun V h => h ⟨false, rfl, rfl⟩
  · letI := genericTopology
    refine ⟨genericTopology, fun _ => Iff.rfl, ?_, point 0, point_sheaf 0, ?_⟩
    · constructor
      change _ ∨ (0 : Fin 3) ∈ {x : Fin 3 | x ≠ 0}ᶜ
      exact Or.inr (fun hn => hn rfl)
    · let a : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
      let b : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
      have op (x : {x : Fin 3 // x ≠ 0}) : IsOpen ({x} : Set {x : Fin 3 // x ≠ 0}) := by
        apply isOpen_induced_iff.2
        refine ⟨{0, x.val}, Or.inr (by simp), ?_⟩
        ext z
        simp [z.property, Subtype.ext_iff]
      have pos (x : {x : Fin 3 // x ≠ 0}) (V : OpenSet (Fin 3))
          (h : Subtype.val '' ({x} : Set {x : Fin 3 // x ≠ 0}) ⊆ V.1) : 0 ∈ V.1 := by
        have hx : x.val ∈ V.1 := h ⟨x, rfl, rfl⟩
        rcases V.2 with e | hp
        · exact ((show x.val ∈ (∅ : Set (Fin 3)) from e ▸ hx).elim)
        · exact hp
      apply point_fails Subtype.val 0 ⟨{a}, op a⟩ ⟨{b}, op b⟩
      · have hab : a ≠ b := by decide
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        exact ⟨fun ⟨ha, hb⟩ => hab (ha.symm.trans hb), False.elim⟩
      · exact pos a
      · exact pos b

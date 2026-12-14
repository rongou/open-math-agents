import OMAStatements.S_mo_484489

/-
Crux. For every n : ℕ, k : Fin (n+2), J : Type u, put
i : A ⟶ B := stratSumMap (fun _ : J ↦ hornExtension.{u} (n+1) k).
For every C : Strat.{u}, every Q : ∀ d : ℕ, Set (C.X _⦋d⦌) stable under
all simplicial operators, every m : ℕ, put W := Shell.space B C,
U := Shell.layer B C m, L := Shell.rim i C Q m. Then there exists
R : ∀ d : ℕ, W.X _⦋d⦌ → ∀ e : ℕ, W.X _⦋e⦌ → Prop such that
L is closed under R, and for every S : ∀ d : ℕ, Set (W.X _⦋d⦌)
closed under both R and all simplicial operators, with L ≤ S and S < U,
there exist d : ℕ, j : Fin (d+1) and a : simplex d j ⟶ W with
Shell.Cell W S j a, S < Shell.imagePlus S a ≤ U and Shell.imagePlus S a
closed under R. Here the layer consists of coefficients and words of
length m+1. Its rim has coefficient in Q or a letter in the horn.
-/

open CategoryTheory HomotopicalAlgebra Opposite Simplicial
open CategoryTheory.Limits OMA.S_mo_484489
open OMA.S_mo_484489.Strat

universe u

private structure Marking (X : SSet.{u}) where
  thin (n : ℕ) : Set (X _⦋n⦌)
  degenerate_thin (n : ℕ) : X.degenerate n ⊆ thin n
  vertices_unmarked : thin 0 = ∅

private def markedStrat (X : SSet.{u}) (s : Marking X) : Strat.{u} :=
  ⟨X, s.thin, s.vertices_unmarked, s.degenerate_thin⟩

private structure StratCommMon where
  monoids : SimplicialObject CommMonCat.{u}
  marking : Marking (monoids ⋙ forget CommMonCat)
  mul_thin (n : ℕ) {x y : monoids.obj (op ⦋n⦌)} :
    x ∈ marking.thin n → y ∈ marking.thin n → x * y ∈ marking.thin n

private structure StratCommMonMap (A B : StratCommMon.{u}) where
  underlying : A.monoids ⟶ B.monoids
  preserves_thin (n : ℕ) {x : A.monoids.obj (op ⦋n⦌)} :
    x ∈ A.marking.thin n → underlying.app (op ⦋n⦌) x ∈ B.marking.thin n

private instance : Category StratCommMon.{u} where
  Hom := StratCommMonMap
  id A := ⟨𝟙 _, fun _ _ h ↦ h⟩
  comp f g := ⟨f.underlying ≫ g.underlying, fun n _ h ↦ g.preserves_thin n (f.preserves_thin n h)⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by rfl

private def forgetMonoid : StratCommMon.{u} ⥤ Strat.{u} where
  obj X := markedStrat _ X.marking
  map f := ⟨Functor.whiskerRight f.underlying (forget CommMonCat), fun n _ h ↦ f.preserves_thin n h⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private theorem strat_hom_ext {X Y : Strat.{u}} (f g : X ⟶ Y)
    (h : f.val = g.val) : f = g := Subtype.ext h

private def simplicialMonoids : StratCommMon.{u} ⥤ SimplicialObject CommMonCat.{u} where
  obj X := X.monoids
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem markedMonoid_hom_ext {X Y : StratCommMon.{u}} (f g : X ⟶ Y)
    (h : f.underlying = g.underlying) : f = g := by
  change StratCommMonMap X Y at f g
  cases f
  cases g
  cases h
  rfl

private theorem thin_pos {X : SSet.{u}} (s : Marking X) {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ s.thin n) : 0 < n := by
  cases n with
  | zero => simpa [s.vertices_unmarked] using hx
  | succ n => exact Nat.zero_lt_succ n

private theorem map_degenerate {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ X.degenerate n) : f.app (op ⦋n⦌) x ∈ Y.degenerate n := by
  rcases hx with ⟨m, hm, g, y, rfl⟩
  exact ⟨m, hm, g, f.app (op ⦋m⦌) y,
    (congrArg (fun t : X _⦋m⦌ ⟶ Y _⦋n⦌ ↦ t y) (f.naturality g.op)).symm⟩

private def liftLimitCone {J : Type u} [Category.{u} J] (F : J ⥤ StratCommMon.{u})
    (c : Cone (F ⋙ simplicialMonoids)) : Cone F where
  pt := {
    monoids := c.pt
    marking := {
      thin := fun n ↦ {x | 0 < n ∧ ∀ j, (c.π.app j).app (op ⦋n⦌) x ∈ (F.obj j).marking.thin n}
      degenerate_thin := by
        intro n x hx
        refine ⟨?_, fun j ↦ (F.obj j).marking.degenerate_thin n ?_⟩
        · obtain ⟨m, hm, _⟩ := hx
          omega
        · exact map_degenerate (Functor.whiskerRight (c.π.app j) (forget CommMonCat)) hx
      vertices_unmarked := by ext x; simp }
    mul_thin := by
      intro n x y hx hy
      refine ⟨hx.1, fun j ↦ ?_⟩
      change (c.π.app j).app (op ⦋n⦌) (x * y) ∈ (F.obj j).marking.thin n
      rw [map_mul]
      exact (F.obj j).mul_thin n (hx.2 j) (hy.2 j) }
  π := {
    app := fun j ↦ ⟨c.π.app j, fun _ _ hx ↦ hx.2 j⟩
    naturality := by
      intro i j f
      apply markedMonoid_hom_ext
      exact c.π.naturality f }

private def liftedLimitIsLimit {J : Type u} [Category.{u} J] (F : J ⥤ StratCommMon.{u})
    {c : Cone (F ⋙ simplicialMonoids)} (hc : IsLimit c) :
    IsLimit (liftLimitCone F c) where
  lift s := ⟨hc.lift (simplicialMonoids.mapCone s), by
    intro n x hx
    refine ⟨thin_pos s.pt.marking hx, fun j ↦ ?_⟩
    have h := congrArg
      (fun m : s.pt.monoids ⟶ (F.obj j).monoids ↦ m.app (op ⦋n⦌) x)
      (hc.fac (simplicialMonoids.mapCone s) j)
    change (c.π.app j).app (op ⦋n⦌)
      ((hc.lift (simplicialMonoids.mapCone s)).app (op ⦋n⦌) x) =
      (s.π.app j).underlying.app (op ⦋n⦌) x at h
    change (c.π.app j).app (op ⦋n⦌)
      ((hc.lift (simplicialMonoids.mapCone s)).app (op ⦋n⦌) x) ∈ (F.obj j).marking.thin n
    rw [h]
    exact (s.π.app j).preserves_thin n hx⟩
  fac s j := by
    apply markedMonoid_hom_ext
    exact hc.fac (simplicialMonoids.mapCone s) j
  uniq s m hm := by
    apply markedMonoid_hom_ext
    exact hc.uniq (simplicialMonoids.mapCone s) m.underlying (fun j ↦ congrArg StratCommMonMap.underlying (hm j))

private theorem markedMonoidLimits : HasLimitsOfSize.{u, u} StratCommMon.{u} where
  has_limits_of_shape J _ := {
    has_limit F := ⟨⟨liftLimitCone F (limit.cone (F ⋙ simplicialMonoids)),
      liftedLimitIsLimit F (limit.isLimit (F ⋙ simplicialMonoids))⟩⟩ }
private def singleWord {α : Type u} (x : α) : Multiplicative (Multiset α) :=
  Multiplicative.ofAdd {x}

private def evalWords {α M : Type u} [CommMonoid M] (f : α → M) :
    Multiplicative (Multiset α) →* M where
  toFun s := (s.toAdd.map f).prod
  map_one' := by
    change ((0 : Multiset α).map f).prod = 1
    simp
  map_mul' s t := by
    change ((s.toAdd + t.toAdd).map f).prod = (s.toAdd.map f).prod * (t.toAdd.map f).prod
    rw [Multiset.map_add, Multiset.prod_add]

private theorem evalWords_single {α M : Type u} [CommMonoid M] (f : α → M) (x : α) :
    evalWords f (singleWord x) = f x := by
  change (Multiset.map f {x}).prod = f x
  simp

private theorem word_hom_ext {α M : Type u} [CommMonoid M]
    {f g : Multiplicative (Multiset α) →* M}
    (h : ∀ x, f (singleWord x) = g (singleWord x)) : f = g := by
  apply MonoidHom.ext
  intro x
  have h' : ∀ s : Multiset α, f (Multiplicative.ofAdd s) = g (Multiplicative.ofAdd s) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact (map_one f).trans (map_one g).symm
    | cons a s hs =>
      rw [← Multiset.singleton_add]
      change f (singleWord a * Multiplicative.ofAdd s) = g (singleWord a * Multiplicative.ofAdd s)
      rw [map_mul, map_mul, h, hs]
  exact h' x.toAdd

section
variable {J : Type u} [Category.{u} J] (F : J ⥤ CommMonCat.{u})

private abbrev ColimitWords := Multiplicative (Multiset ((j : J) × F.obj j))

private def colimitRelation (a b : ColimitWords F) : Prop :=
  (∃ j : J, a = singleWord ⟨j, 1⟩ ∧ b = 1) ∨
  (∃ (j : J) (x y : F.obj j),
    a = singleWord ⟨j, x * y⟩ ∧ b = singleWord ⟨j, x⟩ * singleWord ⟨j, y⟩) ∨
  (∃ (i j : J) (f : i ⟶ j) (x : F.obj i),
    a = singleWord ⟨i, x⟩ ∧ b = singleWord ⟨j, F.map f x⟩)

private def colimitCon : Con (ColimitWords F) := conGen (colimitRelation F)

private theorem quotient_rel {a b : ColimitWords F} (h : colimitRelation F a b) :
    (colimitCon F).mk' a = (colimitCon F).mk' b :=
  (colimitCon F).eq.mpr (ConGen.Rel.of _ _ h)

private def colimitInclusion (j : J) : F.obj j →* (colimitCon F).Quotient where
  toFun x := (colimitCon F).mk' (singleWord ⟨j, x⟩)
  map_one' := (quotient_rel F (Or.inl ⟨j, rfl, rfl⟩)).trans (map_one _)
  map_mul' x y := (quotient_rel F (Or.inr (Or.inl ⟨j, x, y, rfl, rfl⟩))).trans (map_mul _ _ _)

private def commMonColimitCocone : Cocone F where
  pt := CommMonCat.of (colimitCon F).Quotient
  ι := {
    app := fun j ↦ CommMonCat.ofHom (colimitInclusion F j)
    naturality := by
      intro i j f
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact (quotient_rel F (Or.inr (Or.inr ⟨i, j, f, x, rfl, rfl⟩))).symm }

private def evalCocone (s : Cocone F) : ColimitWords F →* s.pt :=
  evalWords (fun jx ↦ s.ι.app jx.1 jx.2)

private theorem evalCocone_respects (s : Cocone F) : colimitCon F ≤ Con.ker (evalCocone F s) := by
  apply Con.conGen_le.mpr
  intro a b h
  rw [Con.ker_apply]
  rcases h with (⟨j, rfl, rfl⟩ | ⟨j, x, y, rfl, rfl⟩ | ⟨i, j, f, x, rfl, rfl⟩)
  · simp [evalCocone, evalWords_single]
  · simp only [map_mul, evalCocone, evalWords_single]
  · simp only [evalCocone, evalWords_single]
    exact (congrArg (fun k : F.obj i ⟶ s.pt ↦ k x) (s.ι.naturality f)).symm

private def commMonColimitIsColimit : IsColimit (commMonColimitCocone F) where
  desc s := CommMonCat.ofHom ((colimitCon F).lift (evalCocone F s) (evalCocone_respects F s))
  fac s j := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro x
    change (colimitCon F).lift (evalCocone F s) (evalCocone_respects F s)
      ((colimitCon F).mk' (singleWord ⟨j, x⟩)) = s.ι.app j x
    rw [Con.lift_mk']
    exact evalWords_single _ _
  uniq s m hm := by
    apply CommMonCat.hom_ext
    apply Con.hom_ext
    apply word_hom_ext
    rintro ⟨j, x⟩
    change m ((colimitCon F).mk' (singleWord ⟨j, x⟩)) =
      (colimitCon F).lift (evalCocone F s) (evalCocone_respects F s)
        ((colimitCon F).mk' (singleWord ⟨j, x⟩))
    rw [Con.lift_mk']
    have h := congrArg (fun k : F.obj j ⟶ s.pt ↦ k x) (hm j)
    change m ((colimitCon F).mk' (singleWord ⟨j, x⟩)) = s.ι.app j x at h
    exact h.trans (evalWords_single _ _).symm

end

private theorem commMonColimits : HasColimitsOfSize.{u, u} CommMonCat.{u} where
  has_colimits_of_shape J _ := {
    has_colimit F := ⟨⟨commMonColimitCocone F, commMonColimitIsColimit F⟩⟩ }
private def markingGenerators {J : Type u} [Category.{u} J] (F : J ⥤ StratCommMon.{u})
    (c : Cocone (F ⋙ simplicialMonoids)) (n : ℕ) : Set (c.pt.obj (op ⦋n⦌)) :=
  SSet.degenerate (c.pt ⋙ forget CommMonCat) n ∪
    {x | ∃ (j : J) (y : (F.obj j).monoids.obj (op ⦋n⦌)),
      y ∈ (F.obj j).marking.thin n ∧ (c.ι.app j).app (op ⦋n⦌) y = x}

private def liftColimitCocone {J : Type u} [Category.{u} J] (F : J ⥤ StratCommMon.{u})
    (c : Cocone (F ⋙ simplicialMonoids)) : Cocone F where
  pt := {
    monoids := c.pt
    marking := {
      thin := fun n ↦ {x | 0 < n ∧ x ∈ Subsemigroup.closure (markingGenerators F c n)}
      degenerate_thin := by
        intro n x hx
        refine ⟨?_, Subsemigroup.subset_closure (Or.inl hx)⟩
        obtain ⟨m, hm, _⟩ := hx
        omega
      vertices_unmarked := by ext x; simp }
    mul_thin := by
      intro n x y hx hy
      exact ⟨hx.1, (Subsemigroup.closure _).mul_mem hx.2 hy.2⟩ }
  ι := {
    app := fun j ↦ ⟨c.ι.app j, fun _ _ hx ↦
      ⟨thin_pos (F.obj j).marking hx, Subsemigroup.subset_closure (Or.inr ⟨j, _, hx, rfl⟩)⟩⟩
    naturality := by
      intro i j f
      apply markedMonoid_hom_ext
      exact c.ι.naturality f }

private def liftedColimitIsColimit {J : Type u} [Category.{u} J] (F : J ⥤ StratCommMon.{u})
    {c : Cocone (F ⋙ simplicialMonoids)} (hc : IsColimit c) :
    IsColimit (liftColimitCocone F c) where
  desc s := ⟨hc.desc (simplicialMonoids.mapCocone s), by
    intro n x hx
    let m := hc.desc (simplicialMonoids.mapCocone s)
    change m.app (op ⦋n⦌) x ∈ s.pt.marking.thin n
    refine Subsemigroup.closure_induction
      (p := fun z _ ↦ m.app (op ⦋n⦌) z ∈ s.pt.marking.thin n) ?_ ?_ hx.2
    · intro z hz
      rcases hz with hd | ⟨j, y, hy, rfl⟩
      · exact s.pt.marking.degenerate_thin n
          (map_degenerate (Functor.whiskerRight m (forget CommMonCat)) hd)
      · have h := congrArg
          (fun f : (F.obj j).monoids ⟶ s.pt.monoids ↦ f.app (op ⦋n⦌) y)
          (hc.fac (simplicialMonoids.mapCocone s) j)
        change m.app (op ⦋n⦌) ((c.ι.app j).app (op ⦋n⦌) y) =
          (s.ι.app j).underlying.app (op ⦋n⦌) y at h
        rw [h]
        exact (s.ι.app j).preserves_thin n hy
    · intro a b _ _ ha hb
      rw [map_mul]
      exact s.pt.mul_thin n ha hb⟩
  fac s j := by
    apply markedMonoid_hom_ext
    exact hc.fac (simplicialMonoids.mapCocone s) j
  uniq s m hm := by
    apply markedMonoid_hom_ext
    exact hc.uniq (simplicialMonoids.mapCocone s) m.underlying
      (fun j ↦ congrArg StratCommMonMap.underlying (hm j))

private theorem markedMonoidColimits : HasColimitsOfSize.{u, u} StratCommMon.{u} := by
  letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
  refine ⟨fun J _ ↦ ⟨fun F ↦ ?_⟩⟩
  exact ⟨⟨liftColimitCocone F (colimit.cocone (F ⋙ simplicialMonoids)),
    liftedColimitIsColimit F (colimit.isColimit (F ⋙ simplicialMonoids))⟩⟩

private theorem liftedFilteredColimit_thin_iff {J : Type u} [Category.{u} J] [IsFiltered J]
    (F : J ⥤ StratCommMon.{u}) {c : Cocone (F ⋙ simplicialMonoids)} (hc : IsColimit c)
    (n : ℕ) (x : c.pt.obj (op ⦋n⦌)) :
    x ∈ (liftColimitCocone F c).pt.marking.thin n ↔
      ∃ (j : J) (y : (F.obj j).monoids.obj (op ⦋n⦌)),
        y ∈ (F.obj j).marking.thin n ∧ (c.ι.app j).app (op ⦋n⦌) y = x := by
  constructor
  · intro hx
    refine Subsemigroup.closure_induction ?_ ?_ hx.2
    · intro v hv
      rcases hv with hv | hv
      · obtain ⟨m, hm, f, y, rfl⟩ := hv
        let G := (evaluation SimplexCategoryᵒᵖ CommMonCat.{u}).obj (op ⦋m⦌) ⋙ forget CommMonCat.{u}
        obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves G hc) y
        have hzy : (c.ι.app j).app (op ⦋m⦌) z = y := hz
        refine ⟨j, (F.obj j).monoids.map f.op z,
          (F.obj j).marking.degenerate_thin n ⟨m, hm, f, z, rfl⟩, ?_⟩
        have eq := congrArg
          (fun h : (F.obj j).monoids.obj (op ⦋m⦌) ⟶ c.pt.obj (op ⦋n⦌) ↦ h z)
          ((c.ι.app j).naturality f.op)
        exact eq.trans (congrArg (fun w ↦ c.pt.map f.op w) hzy)
      · exact hv
    · intro v w _ _ hv hw
      obtain ⟨j, y, hy, rfl⟩ := hv
      obtain ⟨k, z, hz, rfl⟩ := hw
      let m := IsFiltered.max j k
      let a := IsFiltered.leftToMax j k
      let b := IsFiltered.rightToMax j k
      let y' := (F.map a).underlying.app (op ⦋n⦌) y
      let z' := (F.map b).underlying.app (op ⦋n⦌) z
      refine ⟨m, y' * z', (F.obj m).mul_thin n
        ((F.map a).preserves_thin n hy) ((F.map b).preserves_thin n hz), ?_⟩
      have ea := congrArg (fun h : (F.obj j).monoids ⟶ c.pt ↦ h.app (op ⦋n⦌) y) (c.w a)
      have eb := congrArg (fun h : (F.obj k).monoids ⟶ c.pt ↦ h.app (op ⦋n⦌) z) (c.w b)
      change (c.ι.app m).app (op ⦋n⦌) y' = (c.ι.app j).app (op ⦋n⦌) y at ea
      change (c.ι.app m).app (op ⦋n⦌) z' = (c.ι.app k).app (op ⦋n⦌) z at eb
      exact ((c.ι.app m).app (op ⦋n⦌)).hom.map_mul y' z' |>.trans (congrArg₂ (· * ·) ea eb)
  · rintro ⟨j, y, hy, rfl⟩
    exact (liftColimitCocone F c).ι.app j |>.preserves_thin n hy

private def freeWords : Type u ⥤ CommMonCat.{u} where
  obj X := CommMonCat.of (Multiplicative (Multiset X))
  map f := CommMonCat.ofHom {
    toFun := fun s ↦ Multiplicative.ofAdd (s.toAdd.map f)
    map_one' := by
      change Multiplicative.ofAdd ((0 : Multiset _).map f) = 1
      rw [Multiset.map_zero]
      rfl
    map_mul' s t := by
      change Multiplicative.ofAdd ((s.toAdd + t.toAdd).map f) =
        Multiplicative.ofAdd (s.toAdd.map f + t.toAdd.map f)
      rw [Multiset.map_add] }
  map_id X := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    change Multiset X at s
    change s.map id = s
    exact Multiset.map_id s
  map_comp := by
    intro X Y Z f g
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    change Multiset X at s
    change s.map (g ∘ f) = (s.map f).map g
    exact (Multiset.map_map g f s).symm

private def freeMarkedObj (X : Strat.{u}) : StratCommMon.{u} where
  monoids := X.X ⋙ freeWords
  marking := {
    thin := fun n ↦ {s | 0 < n ∧ ∀ x ∈ (show Multiset (X.X _⦋n⦌) from s),
      x ∈ X.thin n}
    degenerate_thin := by
      intro n s hs
      obtain ⟨m, hm, f, t, rfl⟩ := hs
      refine ⟨by omega, fun x hx ↦ ?_⟩
      change x ∈ Multiset.map (X.X.map f.op)
        (show Multiset (X.X _⦋m⦌) from t) at hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact X.degenerate n ⟨m, hm, f, a, rfl⟩
    vertices_unmarked := by ext x; simp }
  mul_thin := by
    intro n s t hs ht
    refine ⟨hs.1, fun x hx ↦ ?_⟩
    change x ∈ (show Multiset (X.X _⦋n⦌) from s) +
      (show Multiset (X.X _⦋n⦌) from t) at hx
    exact (Multiset.mem_add.mp hx).elim (hs.2 x) (ht.2 x)

private def freeMarked : Strat.{u} ⥤ StratCommMon.{u} where
  obj := freeMarkedObj
  map f := ⟨Functor.whiskerRight f.val freeWords, by
    intro n s hs
    refine ⟨hs.1, fun y hy ↦ ?_⟩
    change y ∈ Multiset.map (f.val.app (op ⦋n⦌))
      (show Multiset (_ _⦋n⦌) from s) at hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact f.property n (hs.2 x hx)⟩
  map_id X := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact freeWords.map_id (X.X.obj d)
  map_comp f g := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact freeWords.map_comp (f.val.app d) (g.val.app d)

private def freeMarkedUnit (X : Strat.{u}) : X ⟶ forgetMonoid.obj (freeMarked.obj X) :=
  ⟨{
    app := fun d ↦ ↾fun x ↦ singleWord x
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      change singleWord (X.X.map f x) =
        Multiplicative.ofAdd (Multiset.map (X.X.map f) {x})
      rw [Multiset.map_singleton]
      rfl }, by
    intro n x hx
    exact ⟨thin_pos (X := X.X) ⟨X.thin, X.degenerate, X.noVertices⟩ hx, fun y hy ↦ (Multiset.mem_singleton.mp hy).symm ▸ hx⟩⟩

private theorem unit_thin (X : StratCommMon.{u}) {n : ℕ} (h : 0 < n) :
    (1 : X.monoids.obj (op ⦋n⦌)) ∈ X.marking.thin n := by
  let f : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  exact X.marking.degenerate_thin n ⟨0, h, f, 1, (CommMonCat.Hom.hom (X.monoids.map f.op)).map_one⟩

private def markedApp {X : Strat.{u}} {Y : StratCommMon.{u}} (f : X ⟶ forgetMonoid.obj Y)
    (d : SimplexCategoryᵒᵖ) : X.X.obj d → Y.monoids.obj d :=
  f.val.app d

private theorem evalWords_thin {X : Strat.{u}} {Y : StratCommMon.{u}}
    (f : X ⟶ forgetMonoid.obj Y) {n : ℕ} (hn : 0 < n)
    (s : Multiset (X.X _⦋n⦌)) (hs : ∀ x ∈ s, x ∈ X.thin n) :
    evalWords (markedApp f (op ⦋n⦌)) (Multiplicative.ofAdd s) ∈ Y.marking.thin n := by
  induction s using Multiset.induction_on with
  | empty => exact unit_thin Y hn
  | cons x s ih =>
    rw [← Multiset.singleton_add]
    change evalWords _ (singleWord x * Multiplicative.ofAdd s) ∈ Y.marking.thin n
    rw [map_mul, evalWords_single]
    exact Y.mul_thin n (f.property n (hs x (Multiset.mem_cons_self _ _)))
      (ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))

private def freeMarkedLift {X : Strat.{u}} {Y : StratCommMon.{u}}
    (f : X ⟶ forgetMonoid.obj Y) : freeMarked.obj X ⟶ Y :=
  ⟨{
    app := fun d ↦ CommMonCat.ofHom (evalWords (markedApp f d))
    naturality := by
      intro d e k
      apply CommMonCat.hom_ext
      apply word_hom_ext
      intro x
      change evalWords (markedApp f e)
        (Multiplicative.ofAdd (Multiset.map (X.X.map k) {x})) =
          Y.monoids.map k (evalWords (markedApp f d) (singleWord x))
      rw [Multiset.map_singleton]
      change evalWords (markedApp f e) (singleWord (X.X.map k x)) = _
      simp only [evalWords_single]
      exact congrArg (fun m : X.X.obj d ⟶ (forgetMonoid.obj Y).X.obj e ↦ m x)
        (f.val.naturality k) }, by
    intro n s hs
    exact evalWords_thin f hs.1 (Multiplicative.toAdd s) hs.2⟩

private theorem freeMarkedUnit_lift {X : Strat.{u}} {Y : StratCommMon.{u}}
    (f : X ⟶ forgetMonoid.obj Y) : freeMarkedUnit X ≫ forgetMonoid.map (freeMarkedLift f) = f := by
  apply strat_hom_ext
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact evalWords_single (markedApp f d) x

private theorem freeMarkedLift_unit {X : Strat.{u}} {Y : StratCommMon.{u}}
    (f : freeMarked.obj X ⟶ Y) : freeMarkedLift (freeMarkedUnit X ≫ forgetMonoid.map f) = f := by
  apply markedMonoid_hom_ext
  ext d : 1
  apply CommMonCat.hom_ext
  apply word_hom_ext
  intro x
  exact evalWords_single _ _

private def freeMarkedAdjunction : freeMarked.{u} ⊣ forgetMonoid.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y ↦ {
      toFun := fun f ↦ freeMarkedUnit X ≫ forgetMonoid.map f
      invFun := freeMarkedLift
      left_inv := freeMarkedLift_unit
      right_inv := freeMarkedUnit_lift }
    homEquiv_naturality_left_symm := by
      intro X₁ X₂ Y f g
      apply markedMonoid_hom_ext
      ext d : 1
      apply CommMonCat.hom_ext
      apply word_hom_ext
      intro x
      change evalWords (markedApp (f ≫ g) d) (singleWord x) =
        evalWords (markedApp g d)
          (Multiplicative.ofAdd (Multiset.map (f.val.app d) {x}))
      rw [Multiset.map_singleton]
      change evalWords _ (singleWord x) = evalWords _ (singleWord (f.val.app d x))
      rw [evalWords_single, evalWords_single]
      rfl
    homEquiv_naturality_right := by
      intro X Y₁ Y₂ f g
      change freeMarkedUnit X ≫ forgetMonoid.map (f ≫ g) =
        (freeMarkedUnit X ≫ forgetMonoid.map f) ≫ forgetMonoid.map g
      rw [Functor.map_comp, Category.assoc] }

private theorem freeMarked_hasLiftingProperty_iff
    {A B : Strat.{u}} {X Y : StratCommMon.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (freeMarked.map i) p ↔ HasLiftingProperty i (forgetMonoid.map p) :=
  freeMarkedAdjunction.hasLiftingProperty_iff i p

private def minimallyMarked (X : SSet.{u}) : Strat.{u} :=
  mark X (fun _ _ ↦ False)

private def fromMinimallyMarked {X : SSet.{u}} {Y : Strat.{u}} (f : X ⟶ Y.X) :
    minimallyMarked X ⟶ Y :=
  ⟨f, by
    intro n x hx
    exact Y.degenerate n
      (map_degenerate f (hx.elim id fun h ↦ h.2.elim))⟩

private theorem stratMono_iff_underlying {X Y : Strat.{u}} (i : X ⟶ Y) :
    Mono i ↔ Mono i.val := by
  constructor
  · intro hi
    letI : Mono i := hi
    constructor
    intro A f g h
    have hm : fromMinimallyMarked f ≫ i = fromMinimallyMarked g ≫ i := strat_hom_ext _ _ h
    exact congrArg Subtype.val ((cancel_mono i).mp hm)
  · intro hi
    letI : Mono i.val := hi
    constructor
    intro A f g h
    exact strat_hom_ext f g ((cancel_mono i.val).mp (congrArg Subtype.val h))

/- A thinness extension changes the marking in one degree. In a pushout
under a free monoid, the new thin simplices are generated multiplicatively
by the old ones and the image of the missing face. Each such product
has a witness from the same primed simplex. -/
private theorem epi_trivial_for_fibrant_extensions [V : ModelCategory Strat.{u}]
    (hv : IsVerity V) {A B : Strat.{u}} (j : A ⟶ B) (hm : Mono j) [Epi j]
    (h : ∀ Z : Strat.{u}, Z.WeakComplicial → Z.extendsAlong j) :
    trivialCofibrations Strat j := by
  let d := MorphismProperty.factorizationData (W₁ := trivialCofibrations Strat)
    (W₂ := fibrations Strat) (terminal.from A)
  have hf : IsFibrant d.Z := by
    rw [isFibrant_iff]
    have e : terminal.from d.Z = d.p := Subsingleton.elim _ _
    rw [e]
    exact ⟨d.hp⟩
  obtain ⟨k, hk⟩ := h _ ((hv.2 _).mp hf) d.i
  have ht : trivialCofibrations Strat k := by
    have hv' : (fibrations Strat).llp d.i := by
      rw [fibrations_llp]
      exact d.hi
    have step {P Q : Strat.{u}} (v : P ⟶ Q) :
        (fibrations Strat).llp v → trivialCofibrations Strat v := by
      rw [fibrations_llp]
      exact id
    apply step
    intro X Y p hp
    letI := hv' p hp
    constructor
    intro a b sq
    have s : CommSq (j ≫ a) d.i p b := ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hk]⟩
    refine CommSq.HasLift.mk' ⟨s.lift, (cancel_epi j).mp ?_, s.fac_right⟩
    rw [← Category.assoc, hk, s.fac_left]
  refine ⟨?_, (weakEquivalences Strat).of_postcomp j k ht.2 (by rw [hk]; exact d.hi.2)⟩
  change cofibrations Strat j
  rw [hv.1]
  exact hm

private theorem thinness_trivial [V : ModelCategory Strat.{u}]
    (hv : IsVerity V) (n : ℕ) (k : Fin (n + 1)) (hn : 2 ≤ n) :
    trivialCofibrations Strat (thinnessExtension n k) := by
  haveI : Epi (thinnessExtension.{u} n k) := by
    constructor
    intro Z f g e
    have he := congrArg Subtype.val e
    exact Subtype.ext he
  apply epi_trivial_for_fibrant_extensions hv _ _ (fun _ h ↦ h.2 n hn k)
  constructor
  intro Z f g e
  have he := congrArg Subtype.val e
  exact Subtype.ext he

private def thinnessFace (d : ℕ) (k : Fin (d + 2)) : (Δ[d + 1] : SSet.{u}) _⦋d⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k)

private theorem thinness_new_face {d e : ℕ} (k : Fin (d + 2))
    (x : (Δ[d + 1] : SSet.{u}) _⦋e⦌) (hx : x ∈ (doublePrime.{u} (d + 1) k).thin e)
    (hn : x ∉ (prime.{u} (d + 1) k).thin e) :
    ∃ h : d = e, x = h ▸ thinnessFace d k := by
  rcases hx with hd | ⟨he, ha | hed⟩
  · exact (hn (Or.inl hd)).elim
  · exact (hn (Or.inr ⟨he, Or.inl ha⟩)).elim
  · have h : e = d := by omega
    subst e
    have hnd : x ∈ (Δ[d+1] : SSet.{u}).nonDegenerate d := fun hx ↦ hn (Or.inl hx)
    letI : Mono (SSet.stdSimplex.objEquiv x) :=
      (SSet.stdSimplex.mem_nonDegenerate_iff_mono x).mp hnd
    obtain ⟨i, hi⟩ := SimplexCategory.eq_δ_of_mono (SSet.stdSimplex.objEquiv x)
    have hxi : x = thinnessFace d i := by
      apply SSet.stdSimplex.objEquiv.injective
      simpa [thinnessFace] using hi
    have hhorn : x ∉ (Λ[d + 1, k]).obj (op ⦋d⦌) :=
      fun hh ↦ hn (Or.inr ⟨he, Or.inr ⟨rfl, hh⟩⟩)
    rw [hxi] at hhorn
    exact ⟨rfl, (SSet.objEquiv_symm_δ_notMem_horn_iff.{u} i k).mp hhorn ▸ hxi⟩

private theorem thinness_degeneracy_index {d : ℕ} (k : Fin (d + 2)) :
    ∃ j : Fin (d + 1), (k = j.castSucc ∨ k = j.succ) ∧
      SimplexCategory.δ k ≫ SimplexCategory.σ j = 𝟙 ⦋d⦌ := by
  induction k using Fin.lastCases with
  | last =>
    exact ⟨Fin.last d, Or.inr (Fin.ext rfl),
      SimplexCategory.δ_comp_σ_succ' (Fin.ext rfl)⟩
  | cast j =>
    exact ⟨j, Or.inl rfl, SimplexCategory.δ_comp_σ_self⟩

private theorem admissible_projection_degenerate {d e : ℕ} {k : Fin (d + 2)}
    (j : Fin (d + 1)) (hkj : k = j.castSucc ∨ k = j.succ)
    (t : (Δ[d + 1] : SSet.{u}) _⦋e⦌) (ht : admissible.{u} k t) :
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t ≫ SimplexCategory.σ j)
      ∈ (Δ[d] : SSet.{u}).degenerate e := by
  have ha : j.castSucc.val ≤ k.val + 1 ∧ k.val ≤ j.castSucc.val + 1 := by
    rcases hkj with rfl | rfl <;> simp <;> omega
  have hb : j.succ.val ≤ k.val + 1 ∧ k.val ≤ j.succ.val + 1 := by
    rcases hkj with rfl | rfl <;> simp <;> omega
  obtain ⟨a, ha⟩ := ht j.castSucc (by unfold Nat.dist; omega)
  obtain ⟨b, hb⟩ := ht j.succ (by unfold Nat.dist; omega)
  change t a = j.castSucc at ha
  change t b = j.succ at hb
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono,
    SimplexCategory.mono_iff_injective]
  intro hinj
  have h : (SSet.stdSimplex.objEquiv t ≫ SimplexCategory.σ j) a =
      (SSet.stdSimplex.objEquiv t ≫ SimplexCategory.σ j) b := by
    change j.predAbove (t a) = j.predAbove (t b)
    rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have hab := hinj h
  rw [hab, hb] at ha
  have hval := congrArg Fin.val ha
  simp at hval

private theorem projected_thin_simplex {d e : ℕ} {k : Fin (d + 2)}
    (j : Fin (d + 1)) (hkj : k = j.castSucc ∨ k = j.succ)
    (t : (Δ[d + 1] : SSet.{u}) _⦋e⦌) (ht : t ∈ (prime.{u} (d + 1) k).thin e) :
    let w := SSet.stdSimplex.objEquiv.symm
      (SSet.stdSimplex.objEquiv t ≫ SimplexCategory.σ j)
    w ∈ (Δ[d] : SSet.{u}).degenerate e ∨
      ∃ h : d = e, w = h ▸ SSet.stdSimplex.objEquiv.symm (𝟙 ⦋d⦌) := by
  dsimp only
  rcases ht with hdeg | ⟨_, ha | ⟨hed, _⟩⟩
  · exact Or.inl (map_degenerate (SSet.stdSimplex.map (SimplexCategory.σ j)) hdeg)
  · exact Or.inl (admissible_projection_degenerate j hkj t ha)
  · have h : e = d := by omega
    subst e
    let f := SSet.stdSimplex.objEquiv t ≫ SimplexCategory.σ j
    by_cases hmono : Mono f
    · letI := hmono
      exact Or.inr ⟨rfl, congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.eq_id_of_mono f)⟩
    · exact Or.inl ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mpr
        (fun hc ↦ hmono ((SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono f).mp hc)))


private def thinnessGenerators {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) (e : ℕ) :
    Set (X.monoids.obj (op ⦋e⦌)) :=
  X.marking.thin e ∪ {x | ∃ h : d = e,
    x = h ▸ g.val.app (op ⦋d⦌) (thinnessFace.{u} d k)}

private def addThinness {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) : StratCommMon.{u} where
  monoids := X.monoids
  marking := {
    thin e := {x | 0 < e ∧ x ∈ Subsemigroup.closure (thinnessGenerators g e)}
    degenerate_thin e x h :=
      ⟨thin_pos X.marking (X.marking.degenerate_thin e h),
        Subsemigroup.subset_closure (Or.inl (X.marking.degenerate_thin e h))⟩
    vertices_unmarked := by ext x; simp }
  mul_thin := by
    intro _ _ _ hx hy
    exact ⟨hx.1, Subsemigroup.mul_mem _ hx.2 hy.2⟩

private def addThinnessInclusion {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) : X ⟶ addThinness g :=
  ⟨𝟙 _, fun _ _ hx ↦ ⟨thin_pos X.marking hx, Subsemigroup.subset_closure (Or.inl hx)⟩⟩

private theorem addThinness_same_degree {d e : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) (h : d ≠ e)
    {x : X.monoids.obj (op ⦋e⦌)}
    (hx : x ∈ (addThinness g).marking.thin e) : x ∈ X.marking.thin e := by
  apply Subsemigroup.closure_le (s := thinnessGenerators g e)
    (S := ⟨X.marking.thin e, fun ha hb ↦ X.mul_thin e ha hb⟩) |>.mpr ?_ hx.2
  rintro y (hy | ⟨he, _⟩)
  · exact hy
  · exact (h he).elim

private def mulStratMaps {A : Strat.{u}} {X : StratCommMon.{u}}
    (a b : A ⟶ forgetMonoid.obj X) : A ⟶ forgetMonoid.obj X :=
  ⟨{
    app d := ↾fun x ↦ markedApp a d x * markedApp b d x
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      have ha := congrArg (fun m : A.X.obj d ⟶ (forgetMonoid.obj X).X.obj e ↦ m x)
        (a.val.naturality f)
      have hb := congrArg (fun m : A.X.obj d ⟶ (forgetMonoid.obj X).X.obj e ↦ m x)
        (b.val.naturality f)
      change markedApp a e (A.X.map f x) =
        X.monoids.map f (markedApp a d x) at ha
      change markedApp b e (A.X.map f x) =
        X.monoids.map f (markedApp b d x) at hb
      change markedApp a e (A.X.map f x) * markedApp b e (A.X.map f x) =
        X.monoids.map f (markedApp a d x * markedApp b d x)
      rw [ha, hb, map_mul] },
    fun e _ hx ↦ X.mul_thin e (a.property e hx) (b.property e hx)⟩

private theorem thinness_old_witness {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (x : X.monoids.obj (op ⦋d⦌)) (hx : x ∈ X.marking.thin d) :
    ∃ s : prime (d + 1) k ⟶ forgetMonoid.obj X,
      s.val.app (op ⦋d⦌) (thinnessFace.{u} d k) = x := by
  obtain ⟨j, hkj, hj⟩ := thinness_degeneracy_index k
  let f : (Δ[d] : SSet.{u}) ⟶ (forgetMonoid.obj X).X := SSet.yonedaEquiv.symm x
  let φ := SSet.stdSimplex.map (SimplexCategory.σ j)
  refine ⟨⟨φ ≫ f, ?_⟩, ?_⟩
  · intro e t ht
    rcases projected_thin_simplex j hkj t ht with h | ⟨he, h⟩
    · exact X.marking.degenerate_thin e (map_degenerate f h)
    · subst e
      change f.app (op ⦋d⦌) (SSet.stdSimplex.objEquiv.{u}.symm
        (SSet.stdSimplex.objEquiv.{u} t ≫ SimplexCategory.σ j)) ∈ X.marking.thin d
      exact (congrArg (fun v ↦ f.app (op ⦋d⦌) v) h).symm ▸
        ((SSet.yonedaEquiv_symm_app_id (X := (forgetMonoid.obj X).X) (n := d) x).symm ▸ hx)
  · change f.app (op ⦋d⦌) (SSet.stdSimplex.objEquiv.{u}.symm
      (SSet.stdSimplex.objEquiv.{u} (thinnessFace.{u} d k) ≫ SimplexCategory.σ j)) = x
    simp only [thinnessFace, Equiv.apply_symm_apply, hj]
    exact SSet.yonedaEquiv_symm_app_id (X := (forgetMonoid.obj X).X) (n := d) x

private theorem thinness_closure_witness {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) {x : X.monoids.obj (op ⦋d⦌)}
    (hx : x ∈ (addThinness g).marking.thin d) :
    ∃ s : prime (d + 1) k ⟶ forgetMonoid.obj X,
      s.val.app (op ⦋d⦌) (thinnessFace.{u} d k) = x := by
  refine Subsemigroup.closure_induction ?_ ?_ hx.2
  · intro t ht
    rcases ht with ht | ⟨h, ht⟩
    · exact thinness_old_witness t ht
    · have hh : h = rfl := Subsingleton.elim _ _
      cases hh
      exact ⟨g, ht.symm⟩
  · intro a b _ _ ha hb
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨mulStratMaps s t, congrArg₂ (fun x y : X.monoids.obj (op ⦋d⦌) ↦ x * y) hs ht⟩


private theorem addThinness_trivial [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) (hd : 0 < d) :
    trivialCofibrations Strat (forgetMonoid.map (addThinnessInclusion g)) := by
  let j := forgetMonoid.map (addThinnessInclusion g)
  haveI : Epi j := by
    constructor
    intro Z f q e
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  apply epi_trivial_for_fibrant_extensions hv j
    ((stratMono_iff_underlying _).mpr (inferInstanceAs (Mono (𝟙 (forgetMonoid.obj X).X))))
  intro Z hz a
  refine ⟨⟨a.val, ?_⟩, strat_hom_ext _ _ (Category.id_comp _)⟩
  intro e x hx
  by_cases he : d = e
  · subst e
    obtain ⟨s, hs⟩ := thinness_closure_witness g hx
    obtain ⟨t, ht⟩ := hz.2 (d+1) (by omega) k (s ≫ a)
    have eq := congrArg Subtype.val ht
    change 𝟙 _ ≫ t.val = s.val ≫ a.val at eq
    rw [Category.id_comp] at eq
    have hm := t.property d (x := thinnessFace.{u} d k) (Or.inr ⟨hd, Or.inr rfl⟩)
    rw [eq] at hm
    change a.val.app (op ⦋d⦌) (s.val.app (op ⦋d⦌) (thinnessFace.{u} d k)) ∈ _ at hm
    rw [hs] at hm
    exact hm
  · exact a.property e (addThinness_same_degree g he hx)

private def addThinnessTop {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) (hd : 0 < d) :
    doublePrime (d + 1) k ⟶ forgetMonoid.obj (addThinness g) :=
  ⟨g.val, by
    intro e t ht
    by_cases hs : t ∈ (prime (d + 1) k).thin e
    · exact (addThinnessInclusion g).preserves_thin e (g.property e hs)
    · obtain ⟨he, heq⟩ := thinness_new_face k t ht hs
      subst e
      subst t
      exact ⟨hd, Subsemigroup.subset_closure (Or.inr ⟨rfl, rfl⟩)⟩⟩

private theorem addThinness_pushout {d : ℕ} {k : Fin (d + 2)} {X : StratCommMon.{u}}
    (g : prime (d + 1) k ⟶ forgetMonoid.obj X) (hd : 0 < d) :
    IsPushout (freeMarked.map (thinnessExtension (d + 1) k)) (freeMarkedLift g)
      (freeMarkedLift (addThinnessTop g hd)) (addThinnessInclusion g) := by
  let f := freeMarked.map (thinnessExtension.{u} (d + 1) k)
  let t := freeMarkedLift (addThinnessTop g hd)
  let i := addThinnessInclusion g
  have hfg (e : SimplexCategoryᵒᵖ) (x : (Δ[d + 1] : SSet.{u}).obj e) :
      f.underlying.app e (singleWord x) = singleWord x := by
    change Multiplicative.ofAdd (Multiset.map (fun y : (Δ[d + 1] : SSet.{u}).obj e ↦ y) {x}) =
      singleWord x
    rw [Multiset.map_singleton]
    rfl
  have hs : CommSq f (freeMarkedLift g) t i := by
    constructor
    apply markedMonoid_hom_ext
    ext e : 1
    apply CommMonCat.hom_ext
    apply word_hom_ext
    intro x
    change t.underlying.app e (f.underlying.app e (singleWord x)) =
      (freeMarkedLift g).underlying.app e (singleWord x)
    have he := congrArg (fun v ↦ t.underlying.app e v) (hfg e x)
    exact he
  apply IsPushout.of_isColimit' hs
  apply PushoutCocone.isColimitAux'
  intro s
  have hc (e : SimplexCategoryᵒᵖ) (x : (Δ[d + 1] : SSet.{u}).obj e) :
      s.inl.underlying.app e (singleWord x) = s.inr.underlying.app e (markedApp g e x) := by
    have h := congrArg (fun m : freeMarked.obj (prime (d + 1) k) ⟶ s.pt ↦
      m.underlying.app e (singleWord x)) s.condition
    change s.inl.underlying.app e (f.underlying.app e (singleWord x)) =
      s.inr.underlying.app e (evalWords (markedApp g e) (singleWord x)) at h
    calc
      _ = s.inl.underlying.app e (f.underlying.app e (singleWord x)) :=
        (congrArg (fun v ↦ s.inl.underlying.app e v) (hfg e x)).symm
      _ = s.inr.underlying.app e (evalWords (markedApp g e) (singleWord x)) := h
      _ = _ := congrArg (fun v ↦ s.inr.underlying.app e v) (evalWords_single (markedApp g e) x)
  let l : addThinness g ⟶ s.pt := ⟨s.inr.underlying, by
    intro e x hx
    refine Subsemigroup.closure_induction ?_ ?_ hx.2
    · intro z hz
      rcases hz with hz | ⟨he, hz⟩
      · exact s.inr.preserves_thin e hz
      · subst e
        subst z
        exact (hc (op ⦋d⦌) (thinnessFace.{u} d k)) ▸ s.inl.preserves_thin d
          ((freeMarkedUnit (doublePrime (d + 1) k)).property d
            (x := thinnessFace.{u} d k) (Or.inr ⟨hd, Or.inr rfl⟩))
    · intro v w _ _ hv hw
      change s.inr.underlying.app (op ⦋e⦌) (v * w) ∈ s.pt.marking.thin e
      rw [map_mul]
      exact s.pt.mul_thin e hv hw⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · apply markedMonoid_hom_ext
    ext e : 1
    apply CommMonCat.hom_ext
    apply word_hom_ext
    intro x
    change s.inr.underlying.app e (evalWords (markedApp g e) (singleWord x)) =
      s.inl.underlying.app e (singleWord x)
    calc
      _ = s.inr.underlying.app e (markedApp g e x) :=
        congrArg (fun v ↦ s.inr.underlying.app e v) (evalWords_single (markedApp g e) x)
      _ = _ := (hc e x).symm
  · exact markedMonoid_hom_ext _ _ (Category.id_comp _)
  · intro m _ hm
    apply markedMonoid_hom_ext
    have h := congrArg StratCommMonMap.underlying hm
    change 𝟙 _ ≫ m.underlying = s.inr.underlying at h
    simpa only [Category.id_comp] using h

private theorem thinness_pushout_weak [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {d : ℕ} {k : Fin (d + 2)} (hd : 0 < d) {X T : StratCommMon.{u}}
    (g : freeMarked.obj (prime (d + 1) k) ⟶ X)
    (a : freeMarked.obj (doublePrime (d + 1) k) ⟶ T) (b : X ⟶ T)
    (h : IsPushout (freeMarked.map (thinnessExtension (d + 1) k)) g a b) :
    weakEquivalences Strat (forgetMonoid.map b) := by
  let f := freeMarkedUnit (prime (d + 1) k) ≫ forgetMonoid.map g
  have hs := addThinness_pushout f hd
  have he : freeMarkedLift f = g := freeMarkedLift_unit g
  rw [he] at hs
  let e : addThinness f ≅ T := hs.isColimit.coconePointUniqueUpToIso h.isColimit
  have eq : addThinnessInclusion f ≫ e.hom = b :=
    hs.isColimit.comp_coconePointUniqueUpToIso_hom h.isColimit WalkingSpan.right
  rw [← eq, Functor.map_comp]
  exact (weakEquivalences Strat).comp_mem _ _ (addThinness_trivial hv f hd).2
    (mem_weakEquivalences (forgetMonoid.map e.hom))

private theorem stratMono_iff_componentMono {X Y : Strat.{u}} (i : X ⟶ Y) :
    Mono i ↔ ∀ d, Mono (i.val.app d) :=
  (stratMono_iff_underlying i).trans (NatTrans.mono_iff_mono_app i.val)

private def underlyingStrat : Strat.{u} ⥤ SSet.{u} where
  obj X := X.X
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private def minimallyMarkedFunctor : SSet.{u} ⥤ Strat.{u} where
  obj := minimallyMarked
  map f := fromMinimallyMarked f
  map_id _ := strat_hom_ext _ _ rfl
  map_comp f g := by
    apply strat_hom_ext
    rfl

private def minimalMarkingAdjunction : minimallyMarkedFunctor.{u} ⊣ underlyingStrat.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y ↦ {
      toFun := fun f ↦ f.val
      invFun := fun f ↦ fromMinimallyMarked f
      left_inv := fun f ↦ strat_hom_ext _ _ rfl
      right_inv := fun _ ↦ rfl }
    homEquiv_naturality_left_symm := fun _ _ ↦ strat_hom_ext _ _ rfl
    homEquiv_naturality_right := by
      intro X Y Z f g
      change (f ≫ g).val = f.val ≫ g.val
      rfl }

private def markTop (n : ℕ) : Strat.{u} :=
  mark Δ[n + 1] (fun d t ↦ ∃ h : n + 1 = d,
    t = h ▸ SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))

private def markTopMap (n : ℕ) : minimallyMarked (Δ[n + 1] : SSet.{u}) ⟶ markTop n :=
  fromMinimallyMarked (𝟙 _)

private def stratGeneratingMonoSource (a : ℕ ⊕ ℕ) : SSet.{u} :=
  match a with
  | Sum.inl n => SSet.boundary n
  | Sum.inr n => Δ[n + 1]

private def stratGeneratingMonoTarget (a : ℕ ⊕ ℕ) : Strat.{u} :=
  match a with
  | Sum.inl n => minimallyMarked Δ[n]
  | Sum.inr n => markTop n

private def stratGeneratingMono (a : ℕ ⊕ ℕ) :
    minimallyMarked (stratGeneratingMonoSource a) ⟶ stratGeneratingMonoTarget a :=
  match a with
  | Sum.inl n => fromMinimallyMarked ∂Δ[n].ι
  | Sum.inr n => markTopMap n

private theorem stratGeneratingMono_mono (a : ℕ ⊕ ℕ) : Mono (stratGeneratingMono.{u} a) := by
  apply (stratMono_iff_underlying _).mpr
  cases a with
  | inl n => exact inferInstanceAs (Mono (SSet.boundary.{u} n).ι)
  | inr n => exact inferInstanceAs (Mono (𝟙 (Δ[n + 1] : SSet.{u})))

private theorem markTopMap_lift_reflects {X Y : Strat.{u}} {p : X ⟶ Y}
    (h : ∀ n, HasLiftingProperty (markTopMap n) p) {d : ℕ}
    (x : X.X _⦋d⦌)
    (hx : p.val.app (op ⦋d⦌) x ∈ Y.thin d) : x ∈ X.thin d := by
  cases d with
  | zero => simpa [Y.noVertices] using hx
  | succ n =>
    let y := p.val.app (op ⦋n + 1⦌) x
    let a : minimallyMarked (Δ[n + 1] : SSet.{u}) ⟶ X := fromMinimallyMarked (SSet.yonedaEquiv.symm x)
    let b : markTop n ⟶ Y := ⟨SSet.yonedaEquiv.symm y, by
      intro e t ht
      rcases ht with hdeg | ⟨_, h, ht⟩
      · exact Y.degenerate e (map_degenerate (SSet.yonedaEquiv.symm y) hdeg)
      · subst e
        subst t
        have heq : (SSet.yonedaEquiv.symm y).app (op ⦋n + 1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = y :=
          SSet.yonedaEquiv_symm_app_id y
        exact heq.symm ▸ hx⟩
    have sq : CommSq a (markTopMap n) p b :=
      ⟨strat_hom_ext _ _ (by
        change SSet.yonedaEquiv.symm x ≫ p.val = 𝟙 _ ≫ SSet.yonedaEquiv.symm y
        rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])⟩
    letI := h n
    have ht := sq.lift.property (n + 1)
      (x := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) (Or.inr ⟨by omega, rfl, rfl⟩)
    have hl := congrArg Subtype.val sq.fac_left
    change 𝟙 _ ≫ sq.lift.val = SSet.yonedaEquiv.symm x at hl
    rw [Category.id_comp] at hl
    rw [hl] at ht
    have heq : (SSet.yonedaEquiv.symm x).app (op ⦋n + 1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = x :=
      SSet.yonedaEquiv_symm_app_id x
    exact heq ▸ ht

private theorem stratRlp_of_underlying {X Y : Strat.{u}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.val)
    (hr : ∀ (d : ℕ) (x : X.X _⦋d⦌),
      p.val.app (op ⦋d⦌) x ∈ Y.thin d → x ∈ X.thin d) :
    ∀ (A B : Strat.{u}) (j : A ⟶ B), Mono j → HasLiftingProperty j p := by
  intro A B j hj
  haveI hjp : HasLiftingProperty j.val p.val :=
    hp j.val ((stratMono_iff_underlying j).mp hj)
  constructor
  intro a b sq
  let usq : CommSq a.val j.val p.val b.val :=
    ⟨congrArg Subtype.val sq.w⟩
  let l : B ⟶ X := ⟨usq.lift, by
    intro d x hx
    apply hr
    have hs := congrArg (fun m : B.X ⟶ Y.X ↦ m.app (op ⦋d⦌) x)
      usq.fac_right
    change p.val.app (op ⦋d⦌) (usq.lift.app (op ⦋d⦌) x) =
      b.val.app (op ⦋d⦌) x at hs
    rw [hs]
    exact b.property d hx⟩
  exact CommSq.HasLift.mk' ⟨l, strat_hom_ext _ _ usq.fac_left, strat_hom_ext _ _ usq.fac_right⟩

private theorem stratGeneratingMono_lifts_iff {X Y : Strat.{u}} (p : X ⟶ Y) :
    (∀ a, HasLiftingProperty (stratGeneratingMono a) p) ↔
      ∀ (A B : Strat.{u}) (j : A ⟶ B), Mono j → HasLiftingProperty j p := by
  constructor
  · intro hp
    have hunderlying : (MorphismProperty.monomorphisms SSet.{u}).rlp p.val := by
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact (minimalMarkingAdjunction.hasLiftingProperty_iff ∂Δ[n].ι p).mp (hp (Sum.inl n))
    exact stratRlp_of_underlying p hunderlying (fun d x hx ↦
      markTopMap_lift_reflects (fun n ↦ hp (Sum.inr n)) (d := d) x hx)
  · intro hp a
    exact hp _ _ _ (stratGeneratingMono_mono a)

private def unmarkedMonoids : StratCommMon.{u} ⥤ SSet.{u} :=
  forgetMonoid ⋙ underlyingStrat

private def freeMinimalAdjunction :
    minimallyMarkedFunctor.{u} ⋙ freeMarked.{u} ⊣ unmarkedMonoids.{u} :=
  minimalMarkingAdjunction.comp freeMarkedAdjunction

private theorem simplicialMonoids_preservesColimits :
    PreservesColimitsOfSize.{u, u} simplicialMonoids.{u} where
  preservesColimitsOfShape {J} _ := {
    preservesColimit := fun {F} ↦ by
      letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
      let c := colimit.cocone (F ⋙ simplicialMonoids)
      have hc : IsColimit c := colimit.isColimit _
      exact preservesColimit_of_preserves_colimit_cocone
        (liftedColimitIsColimit F hc) hc }

private theorem unmarkedMonoids_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u, u} unmarkedMonoids.{u} := by
  constructor
  intro J _ _
  letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
  letI := simplicialMonoids_preservesColimits.{u}
  change PreservesColimitsOfShape J
    (simplicialMonoids ⋙ ((Functor.whiskeringRight _ _ _).obj (forget CommMonCat)))
  infer_instance

private def stratColimitMarking {J : Type u} [Category.{u} J] {F : J ⥤ Strat.{u}}
    (c : Cocone (F ⋙ underlyingStrat)) : Marking c.pt where
  thin n := {x | x ∈ c.pt.degenerate n ∨
    ∃ (j : J) (y : (F.obj j).X _⦋n⦌), y ∈ (F.obj j).thin n ∧
      (c.ι.app j).app (op ⦋n⦌) y = x}
  degenerate_thin := fun _ _ h ↦ Or.inl h
  vertices_unmarked := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨j, y, hy, _⟩
    simpa [(F.obj j).noVertices] using hy

private def liftStratColimitCocone {J : Type u} [Category.{u} J] {F : J ⥤ Strat.{u}}
    (c : Cocone (F ⋙ underlyingStrat)) : Cocone F where
  pt := markedStrat c.pt (stratColimitMarking c)
  ι := {
    app := fun j ↦ ⟨c.ι.app j, fun _ y hy ↦ Or.inr ⟨j, y, hy, rfl⟩⟩
    naturality := by
      intro i j f
      apply strat_hom_ext
      exact c.ι.naturality f }

private def IsColimit.ofStrat {J : Type u} [Category.{u} J] {F : J ⥤ Strat.{u}}
    {c : Cocone F} (hc : IsColimit (underlyingStrat.mapCocone c))
    (hthin : ∀ n (x : c.pt.X _⦋n⦌), x ∈ c.pt.thin n →
      x ∈ c.pt.X.degenerate n ∨
        ∃ (j : J) (y : (F.obj j).X _⦋n⦌), y ∈ (F.obj j).thin n ∧
          (c.ι.app j).val.app (op ⦋n⦌) y = x) :
    IsColimit c where
  desc s := ⟨hc.desc (underlyingStrat.mapCocone s), by
    intro n x hx
    rcases hthin n x hx with hd | ⟨j, y, hy, rfl⟩
    · exact s.pt.degenerate n (map_degenerate _ hd)
    · have e := congrArg (fun f : (F.obj j).X ⟶ s.pt.X ↦
        f.app (op ⦋n⦌) y) (hc.fac (underlyingStrat.mapCocone s) j)
      exact e.symm ▸ (s.ι.app j).property n hy⟩
  fac s j := strat_hom_ext _ _ (hc.fac (underlyingStrat.mapCocone s) j)
  uniq s f hf := by
    apply strat_hom_ext
    exact hc.uniq (underlyingStrat.mapCocone s) f.val
      (fun j ↦ congrArg Subtype.val (hf j))

private theorem stratColimits : HasColimitsOfSize.{u, u} Strat.{u} where
  has_colimits_of_shape := fun J _ ↦ ⟨fun F ↦
    ⟨⟨liftStratColimitCocone (colimit.cocone (F ⋙ underlyingStrat)),
      IsColimit.ofStrat (colimit.isColimit (F ⋙ underlyingStrat)) (fun _ _ h ↦ h)⟩⟩⟩

private theorem underlyingStrat_preservesColimits : PreservesColimitsOfSize.{u, u} underlyingStrat.{u} where
  preservesColimitsOfShape := {
    preservesColimit := fun {F} ↦
      let hc := colimit.isColimit (F ⋙ underlyingStrat)
      preservesColimit_of_preserves_colimit_cocone
        (IsColimit.ofStrat (c := liftStratColimitCocone _) hc (fun _ _ h ↦ h)) hc }

private theorem forgetMonoid_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u, u} forgetMonoid.{u} := by
  constructor
  intro J _ _
  constructor
  intro F
  letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
  letI := unmarkedMonoids_preservesFilteredColimits.{u}
  let c := colimit.cocone (F ⋙ simplicialMonoids)
  let hc := colimit.isColimit (F ⋙ simplicialMonoids)
  let hs := liftedColimitIsColimit F hc
  apply preservesColimit_of_preserves_colimit_cocone hs
  apply IsColimit.ofStrat (c := forgetMonoid.mapCocone (liftColimitCocone F c))
    (isColimitOfPreserves unmarkedMonoids hs)
  intro n x hx
  exact Or.inr ((liftedFilteredColimit_thin_iff F hc n x).mp hx)

private theorem freeMinimallyMarked_finitelyPresentable (A : SSet.{u})
    [IsFinitelyPresentable.{u} A] : IsFinitelyPresentable.{u} (freeMarked.obj (minimallyMarked A)) := by
  let e : coyoneda.obj (op (freeMarked.obj (minimallyMarked A))) ≅
      unmarkedMonoids ⋙ coyoneda.obj (op A) :=
    NatIso.ofComponents (fun X ↦ by
      change (freeMarked.obj (minimallyMarked A) ⟶ X) ≅ (A ⟶ unmarkedMonoids.obj X)
      exact Equiv.toIso (freeMinimalAdjunction.homEquiv A X)) (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro h
      exact freeMinimalAdjunction.homEquiv_naturality_right h f)
  letI := unmarkedMonoids_preservesFilteredColimits.{u}
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso e.symm

private def freeGeneratingMonomorphisms : MorphismProperty StratCommMon.{u} :=
  MorphismProperty.ofHoms (fun a ↦ freeMarked.map (stratGeneratingMono a))

private theorem freeGeneratingMonomorphisms_rlp :
    freeGeneratingMonomorphisms.{u}.rlp =
      (fun _ _ p ↦ ∀ (A B : Strat.{u}) (j : A ⟶ B), Mono j →
        HasLiftingProperty j (forgetMonoid.map p)) := by
  ext X Y p
  change freeGeneratingMonomorphisms.rlp p ↔ _
  rw [← stratGeneratingMono_lifts_iff]
  constructor
  · intro h a
    exact (freeMarked_hasLiftingProperty_iff _ _).mp (h _ (MorphismProperty.ofHoms.mk a))
  · intro h A B i hi
    cases hi with
    | mk a => exact (freeMarked_hasLiftingProperty_iff _ _).mpr (h a)

private theorem freeGeneratingMonomorphisms_hasFactorization :
    MorphismProperty.HasFactorization freeGeneratingMonomorphisms.{u}.rlp.llp
      freeGeneratingMonomorphisms.{u}.rlp := by
  letI : HasColimitsOfSize.{u, u} StratCommMon.{u} := markedMonoidColimits
  letI : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  letI : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  letI : MorphismProperty.IsSmall.{u} freeGeneratingMonomorphisms.{u} :=
    MorphismProperty.isSmall_ofHoms _
  letI : MorphismProperty.HasSmallObjectArgument.{u} freeGeneratingMonomorphisms.{u} :=
    ⟨Cardinal.aleph0, inferInstance, inferInstance, {
      preservesColimit := by
        intro A B X Y i hi f hf
        haveI : IsFinitelyPresentable.{u} A := by
          cases hi with
          | mk a =>
            haveI : IsFinitelyPresentable.{u} (stratGeneratingMonoSource a) := by
              cases a with
              | inl n => exact inferInstanceAs (IsFinitelyPresentable.{u} (∂Δ[n] : SSet.{u}))
              | inr n => exact inferInstanceAs (IsFinitelyPresentable.{u} (Δ[n + 1] : SSet.{u}))
            exact freeMinimallyMarked_finitelyPresentable (stratGeneratingMonoSource a)
        infer_instance }⟩
  infer_instance

universe v

private def stratMonomorphisms : MorphismProperty Strat.{u} :=
  fun _ _ f ↦ Mono f

private theorem transferredTrivialFibrationsFactorization :
    MorphismProperty.HasFactorization
      (stratMonomorphisms.rlp.inverseImage forgetMonoid.{u}).llp
      (stratMonomorphisms.rlp.inverseImage forgetMonoid.{u}) := by
  have h : freeGeneratingMonomorphisms.{u}.rlp =
      stratMonomorphisms.rlp.inverseImage forgetMonoid.{u} :=
    freeGeneratingMonomorphisms_rlp
  rw [← h]
  exact freeGeneratingMonomorphisms_hasFactorization


private def stratSum {J : Type u} (A : J → Strat.{u}) : Strat.{u} where
  X := {
    obj d := (j : J) × (A j).X.obj d
    map f := ↾fun x ↦ ⟨x.1, (A x.1).X.map f x.2⟩
    map_id d := by
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨j, x⟩ := x
      change (⟨j, (A j).X.map (𝟙 d) x⟩ : (j : J) × (A j).X.obj d) = ⟨j, x⟩
      rw [(A j).X.map_id]
      rfl
    map_comp f g := by
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨j, x⟩ := x
      change (⟨j, (A j).X.map (f ≫ g) x⟩ : (j : J) × (A j).X.obj _) =
        ⟨j, (A j).X.map g ((A j).X.map f x)⟩
      rw [(A j).X.map_comp]
      rfl }
  thin n := {x | x.2 ∈ (A x.1).thin n}
  degenerate n := by
      rintro _ ⟨m, hm, f, ⟨j, y⟩, rfl⟩
      exact (A j).degenerate n ⟨m, hm, f, y, rfl⟩
  noVertices := by
      ext x
      exact (Set.ext_iff.mp (A x.1).noVertices) x.2

private def stratSumInclusion {J : Type u} (A : J → Strat.{u}) (j : J) :
    A j ⟶ stratSum A := ⟨{
      app _ := ↾fun x ↦ ⟨j, x⟩
      naturality _ _ _ := rfl }, fun _ _ h ↦ h⟩

private def stratSumDesc {J : Type u} {A : J → Strat.{u}} {T : Strat.{u}}
    (f : ∀ j, A j ⟶ T) : stratSum A ⟶ T := ⟨{
      app d := ↾fun x ↦ (f x.1).val.app d x.2
      naturality d e g := by
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨j, x⟩ := x
        exact congrArg (fun k : (A j).X.obj d ⟶ T.X.obj e ↦ k x)
          ((f j).val.naturality g) }, fun n x h ↦ (f x.1).property n h⟩

private theorem stratSum_hom_ext {J : Type u} {A : J → Strat.{u}} {T : Strat.{u}}
    (f g : stratSum A ⟶ T)
    (h : ∀ j, stratSumInclusion A j ≫ f = stratSumInclusion A j ≫ g) : f = g := by
  apply strat_hom_ext
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨j, x⟩ := x
  exact congrArg (fun k : A j ⟶ T ↦ k.val.app d x) (h j)

private def stratSumMap {J : Type u} {A B : J → Strat.{u}}
    (f : ∀ j, A j ⟶ B j) : stratSum A ⟶ stratSum B :=
  stratSumDesc (fun j ↦ f j ≫ stratSumInclusion B j)

private theorem stratSumMap_mono {J : Type u} {A B : J → Strat.{u}}
    (f : ∀ j, A j ⟶ B j) (hf : ∀ j, Mono (f j)) : Mono (stratSumMap f) := by
  apply (stratMono_iff_componentMono _).mpr
  intro d
  apply (mono_iff_injective _).mpr
  intro x y h
  obtain ⟨j, x⟩ := x
  obtain ⟨k, y⟩ := y
  change (⟨j, (f j).val.app d x⟩ : (q : J) × (B q).X.obj d) =
    ⟨k, (f k).val.app d y⟩ at h
  have e : j = k := congrArg Sigma.fst h
  subst k
  have e' := Sigma.mk.inj_iff.mp h
  have inj := (mono_iff_injective _).mp ((stratMono_iff_componentMono (f j)).mp (hf j) d)
  exact congrArg (Sigma.mk j) (inj (eq_of_heq e'.2))

private def stratSumCofan {J : Type u} (A : J → Strat.{u}) : Cofan A :=
  Cofan.mk (stratSum A) (stratSumInclusion A)

private def stratSumCofanIsColimit {J : Type u} (A : J → Strat.{u}) :
    IsColimit (stratSumCofan A) :=
  Cofan.IsColimit.mk _
    (fun s ↦ stratSumDesc s.inj)
    (fun s j ↦ by
      apply strat_hom_ext
      rfl)
    (fun s m hm ↦ stratSum_hom_ext m (stratSumDesc s.inj) (fun j ↦ by
      have e : stratSumInclusion A j ≫ stratSumDesc s.inj = s.inj j := by
        apply strat_hom_ext
        rfl
      rw [e]
      exact hm j))
private theorem freeMarked_pushout_mono
    {A B : Strat.{u}} {X T : StratCommMon.{u}}
    (i : A ⟶ B) (hi : Mono i) (g : freeMarked.obj A ⟶ X)
    {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}
    (h : IsPushout (freeMarked.map i) g a b) : Mono (forgetMonoid.map b) := by
  classical
  apply (stratMono_iff_componentMono _).2
  intro d
  letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
  letI := simplicialMonoids_preservesColimits.{u}
  let F := simplicialMonoids ⋙ ((evaluation SimplexCategoryᵒᵖ CommMonCat.{u}).obj d)
  have h' := h.map F
  have hi' : Function.Injective (i.val.app d) :=
    (mono_iff_injective _).mp ((stratMono_iff_componentMono i).mp hi d)
  let letter : A.X.obj d → X.monoids.obj d := fun x ↦ g.underlying.app d (singleWord x)
  let e : F.obj (freeMarked.obj B) ⟶ F.obj X :=
    CommMonCat.ofHom (evalWords (Function.extend (i.val.app d) letter fun _ ↦ 1))
  have he : F.map (freeMarked.map i) ≫ e = F.map g ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply CommMonCat.hom_ext
    apply word_hom_ext
    intro x
    change evalWords (Function.extend (i.val.app d) letter fun _ ↦ 1)
      (Multiplicative.ofAdd (Multiset.map (i.val.app d) {x})) = letter x
    rw [Multiset.map_singleton]
    exact (evalWords_single _ _).trans (hi'.extend_apply _ _ _)
  let r := h'.isColimit.desc (PushoutCocone.mk e (𝟙 _) he)
  have hr : F.map b ≫ r = 𝟙 _ := h'.isColimit.fac _ WalkingSpan.right
  apply (mono_iff_injective _).mpr
  intro x y eq
  have xx := congrArg (fun f : F.obj X ⟶ F.obj X ↦ f x) hr
  have yy := congrArg (fun f : F.obj X ⟶ F.obj X ↦ f y) hr
  change r ((forgetMonoid.map b).val.app d x) = x at xx
  change r ((forgetMonoid.map b).val.app d y) = y at yy
  exact xx.symm.trans ((congrArg (fun z ↦ r z) eq).trans yy)


private def freeFamily {I : Type u} {L R : I → Strat.{u}} (i : ∀ t, L t ⟶ R t) :
    MorphismProperty StratCommMon.{u} :=
  MorphismProperty.ofHoms (fun t ↦ freeMarked.map (i t))

private theorem freePushouts_le_of_sum {I : Type u} {L₀ R₀ : I → Strat.{u}}
    (i : ∀ t, L₀ t ⟶ R₀ t) (P : MorphismProperty StratCommMon.{u})
    (hP : ∀ (J : Type u) (tag : J → I) (X T : StratCommMon.{u})
      (g : freeMarked.obj (stratSum (fun j ↦ L₀ (tag j))) ⟶ X)
      (a : freeMarked.obj (stratSum (fun j ↦ R₀ (tag j))) ⟶ T) (b : X ⟶ T),
      IsPushout (freeMarked.map (stratSumMap (fun j ↦ i (tag j)))) g a b →
      P b) :
    ((freeFamily i).coproducts.{u}).pushouts ≤ P := by
  classical
  letI : PreservesColimitsOfSize.{u, u} freeMarked.{u} :=
    freeMarkedAdjunction.leftAdjoint_preservesColimits
  intro X T b hb
  obtain ⟨U, V, p, f, a, hp, hs⟩ := hb
  obtain ⟨J, hj⟩ := (MorphismProperty.coproducts_iff _ _).mp hp
  cases hj with
  | mk D E c d hc hd η hη =>
    have liftTag {L R : StratCommMon.{u}} {f : L ⟶ R} (hf : freeFamily i f) :
        ∃ t : I,
          ∃ (l : L ≅ freeMarked.obj (L₀ t))
            (r : R ≅ freeMarked.obj (R₀ t)),
            f ≫ r.hom = l.hom ≫ freeMarked.map (i t) := by
      cases hf with
      | mk t => exact ⟨t, Iso.refl _, Iso.refl _, by simp⟩
    choose tag left right comm using fun j ↦ liftTag (hη j)
    let A (j : J) := L₀ (tag ⟨j⟩)
    let B (j : J) := R₀ (tag ⟨j⟩)
    let t (j : J) : A j ⟶ B j := i (tag ⟨j⟩)
    let m := stratSumMap t
    let l : D ≅ Discrete.functor A ⋙ freeMarked := Discrete.natIso left
    let r : E ≅ Discrete.functor B ⋙ freeMarked := Discrete.natIso right
    let c' := (Cocone.precompose l.hom).obj (freeMarked.mapCocone (stratSumCofan A))
    let d' := (Cocone.precompose r.hom).obj (freeMarked.mapCocone (stratSumCofan B))
    let hc' : IsColimit c' := (IsColimit.precomposeHomEquiv l _).symm
      (isColimitOfPreserves freeMarked (stratSumCofanIsColimit A))
    let hd' : IsColimit d' := (IsColimit.precomposeHomEquiv r _).symm
      (isColimitOfPreserves freeMarked (stratSumCofanIsColimit B))
    let e₁ : freeMarked.obj (stratSum A) ≅ c.pt := hc'.coconePointUniqueUpToIso hc
    let e₂ : freeMarked.obj (stratSum B) ≅ d.pt := hd'.coconePointUniqueUpToIso hd
    let p : c.pt ⟶ d.pt := hc.desc { pt := d.pt, ι := η ≫ d.ι }
    have he : freeMarked.map m ≫ e₂.hom = e₁.hom ≫ p := by
      apply hc'.hom_ext
      intro j
      have er := hd'.comp_coconePointUniqueUpToIso_hom hd j
      have el := hc'.comp_coconePointUniqueUpToIso_hom hc j
      have ep : c.ι.app j ≫ p = η.app j ≫ d.ι.app j := hc.fac _ j
      change ((left j).hom ≫ freeMarked.map (stratSumInclusion A j.as)) ≫
          freeMarked.map m ≫ e₂.hom =
            ((left j).hom ≫ freeMarked.map (stratSumInclusion A j.as)) ≫ e₁.hom ≫ p
      change ((right j).hom ≫ freeMarked.map (stratSumInclusion B j.as)) ≫ e₂.hom =
        d.ι.app j at er
      have ee : stratSumInclusion A j.as ≫ m = t j.as ≫ stratSumInclusion B j.as := by
        apply strat_hom_ext
        rfl
      have ef := congrArg (fun z : A j.as ⟶ stratSum B ↦ freeMarked.map z) ee
      simp only [freeMarked.map_comp] at ef
      have ec : (left j).hom ≫ freeMarked.map (t j.as) = η.app j ≫ (right j).hom :=
        (comm j).symm
      calc
        _ = (left j).hom ≫
            (freeMarked.map (stratSumInclusion A j.as) ≫ freeMarked.map m) ≫ e₂.hom := by
              simp only [Category.assoc]
        _ = ((left j).hom ≫ freeMarked.map (t j.as)) ≫
            freeMarked.map (stratSumInclusion B j.as) ≫ e₂.hom := by rw [ef]; simp only [Category.assoc]
        _ = η.app j ≫ (((right j).hom ≫ freeMarked.map (stratSumInclusion B j.as)) ≫ e₂.hom) := by
          rw [ec]
          simp only [Category.assoc]
        _ = η.app j ≫ d.ι.app j := by rw [er]
        _ = c.ι.app j ≫ p := ep.symm
        _ = (((left j).hom ≫ freeMarked.map (stratSumInclusion A j.as)) ≫ e₁.hom) ≫ p :=
          (congrArg (fun q : D.obj j ⟶ c.pt ↦ q ≫ p) el).symm
        _ = _ := Category.assoc _ _ _
    have he' : p ≫ e₂.inv = e₁.inv ≫ freeMarked.map m := by
      apply (cancel_mono e₂.hom).mp
      calc
        (p ≫ e₂.inv) ≫ e₂.hom = p := by simp
        _ = (e₁.inv ≫ freeMarked.map m) ≫ e₂.hom := by
          rw [Category.assoc, he]
          simp
    have hnew : IsPushout (freeMarked.map m) (e₁.hom ≫ f) (e₂.hom ≫ a) b :=
      hs.flip.of_iso e₁.symm e₂.symm (Iso.refl _) (Iso.refl _) he'
        (by change f ≫ 𝟙 X = e₁.inv ≫ e₁.hom ≫ f; simp)
        (by change a ≫ 𝟙 T = e₂.inv ≫ e₂.hom ≫ a; simp)
        (by change b ≫ 𝟙 T = 𝟙 X ≫ b; simp)
    exact hP J (fun j ↦ tag ⟨j⟩) X T _ _ _ hnew



private theorem sum_hasLift {J : Type u} {A B : J → Strat.{u}}
    (i : ∀ j, A j ⟶ B j) {X Y : Strat.{u}} (p : X ⟶ Y)
    (hi : ∀ j, HasLiftingProperty (i j) p) : HasLiftingProperty (stratSumMap i) p := by
  constructor
  intro a b sq
  have s (j : J) : CommSq (stratSumInclusion A j ≫ a) (i j) p (stratSumInclusion B j ≫ b) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc]
    have h : stratSumInclusion A j ≫ stratSumMap i = i j ≫ stratSumInclusion B j :=
      strat_hom_ext _ _ rfl
    rw [h, Category.assoc]
  let l := stratSumDesc (fun j ↦ (s j).lift)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply stratSum_hom_ext
    intro j
    exact (s j).fac_left
  · apply stratSum_hom_ext
    intro j
    exact (s j).fac_right

private theorem freeCellStep [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {I : Type u} {A B : I → Strat.{u}} (i : ∀ t, A t ⟶ B t)
    (hi : (MorphismProperty.ofHoms i).rlp = fibrations Strat)
    (hpush : ∀ (C D : Strat.{u}) (j : C ⟶ D), trivialCofibrations Strat j →
      ∀ (X T : StratCommMon.{u}) (g : freeMarked.obj C ⟶ X)
        (a : freeMarked.obj D ⟶ T) (b : X ⟶ T),
        IsPushout (freeMarked.map j) g a b → weakEquivalences Strat (forgetMonoid.map b)) :
    ((freeFamily i).coproducts.{u}).pushouts ≤
      (trivialCofibrations Strat).inverseImage forgetMonoid := by
  apply freePushouts_le_of_sum
  intro J tag X T g a b h
  let j := stratSumMap (fun t ↦ i (tag t))
  have hj : trivialCofibrations Strat j := by
    rw [← fibrations_llp, ← hi]
    intro P Q p hp
    exact sum_hasLift _ _ (fun t ↦ hp _ (MorphismProperty.ofHoms.mk (tag t)))
  have hm : cofibrations Strat j := hj.1
  rw [hv.1] at hm
  refine ⟨?_, hpush _ _ j hj X T g a b h⟩
  change cofibrations Strat (forgetMonoid.map b)
  rw [hv.1]
  exact freeMarked_pushout_mono j hm g h

private theorem preservesWellOrderContinuousOfShape_of_filtered {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (J : Type u) [LinearOrder J] [SuccOrder J]
    (G : C ⥤ D) [PreservesFilteredColimitsOfSize.{u, u} G] :
    PreservesWellOrderContinuousOfShape J G := by
  constructor
  intro j hj
  letI : Nonempty (Set.Iio j) := hj.nonempty_Iio.to_subtype
  letI : IsFilteredOrEmpty (Set.Iio j) := isFilteredOrEmpty_of_directed_le _
  letI : IsFiltered (Set.Iio j) := ⟨⟩
  infer_instance


private theorem transfiniteTransfer [V : ModelCategory Strat.{u}] :
    MorphismProperty.IsStableUnderTransfiniteComposition.{u}
      ((trivialCofibrations Strat.{u}).inverseImage forgetMonoid.{u}) := by
  rw [← fibrations_llp]
  constructor
  intro J _ _ _ _
  letI := forgetMonoid_preservesFilteredColimits.{u}
  letI := preservesWellOrderContinuousOfShape_of_filtered J forgetMonoid.{u}
  constructor
  intro X Y f hf
  obtain ⟨c⟩ := hf
  let c' : (fibrations Strat.{u}).llp.TransfiniteCompositionOfShape J
      (forgetMonoid.map f) := {
    __ := c.toTransfiniteCompositionOfShape.map forgetMonoid
    map_mem := fun j hj ↦ c.map_mem j hj }
  exact (fibrations Strat).llp.transfiniteCompositionsOfShape_le J _ ⟨c'⟩

private theorem freeFamily_rlp [V : ModelCategory Strat.{u}] {I : Type u} {A B : I → Strat.{u}}
    (i : ∀ t, A t ⟶ B t) (hi : (MorphismProperty.ofHoms i).rlp = fibrations Strat) :
    (freeFamily i).rlp = (fibrations Strat).inverseImage forgetMonoid := by
  rw [← hi]
  ext X Y p
  constructor
  · intro h L R f hf
    cases hf with
    | mk t => exact (freeMarked_hasLiftingProperty_iff (i t) p).mp (h _ (MorphismProperty.ofHoms.mk t))
  · intro h L R f hf
    cases hf with
    | mk t => exact (freeMarked_hasLiftingProperty_iff (i t) p).mpr (h _ (MorphismProperty.ofHoms.mk t))

private theorem cellAcyclicity [V : ModelCategory Strat.{u}] {I : Type u} {A B : I → Strat.{u}}
    (i : ∀ t, A t ⟶ B t) [MorphismProperty.HasSmallObjectArgument.{u} (freeFamily i)]
    (h : ((freeFamily i).coproducts.{u}).pushouts ≤
      (trivialCofibrations Strat).inverseImage forgetMonoid) :
    (freeFamily i).rlp.llp ≤ (weakEquivalences Strat).inverseImage forgetMonoid := by
  letI := transfiniteTransfer.{u}
  let P := (trivialCofibrations Strat.{u}).inverseImage forgetMonoid
  have he : (freeFamily i).rlp.llp ≤ P := by
    rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u}, MorphismProperty.retracts_le_iff]
    intro X Y f hf
    obtain ⟨J, _, _, _, _, ⟨c⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ f).mp hf
    exact P.transfiniteCompositionsOfShape_le J f ⟨c.ofLE h⟩
  exact fun _ _ f hf ↦ (he f hf).2

section
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
variable (F W : MorphismProperty C)
variable [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts] [F.IsStableUnderRetracts]
variable [MorphismProperty.HasFactorization F.llp F]
variable [MorphismProperty.HasFactorization (F ⊓ W).llp (F ⊓ W)]

private theorem liftingEquivalence (hW : F.llp ≤ W) :
    (F ⊓ W).llp ⊓ W = F.llp := by
  apply le_antisymm
  · intro A B f hf
    let d := MorphismProperty.factorizationData (W₁ := F.llp) (W₂ := F) f
    have hd : W d.p := W.of_precomp d.i d.p (hW _ d.hi) (by rw [d.fac]; exact hf.2)
    letI : HasLiftingProperty f d.p := hf.1 d.p ⟨d.hp, hd⟩
    exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
  · intro A B f hf
    refine ⟨?_, hW _ hf⟩
    intro X Y p hp
    exact hf p hp.1

private def modelOfAcyclicity (hW : F.llp ≤ W) : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨(F ⊓ W).llp⟩
  letI : CategoryWithFibrations C := ⟨F⟩
  letI : CategoryWithWeakEquivalences C := ⟨W⟩
  have hEq : trivialCofibrations C = F.llp := liftingEquivalence F W hW
  exact {
    categoryWithCofibrations := ‹CategoryWithCofibrations C›
    categoryWithFibrations := ‹CategoryWithFibrations C›
    categoryWithWeakEquivalences := ‹CategoryWithWeakEquivalences C›
    cm2 := by change W.HasTwoOutOfThreeProperty; infer_instance
    cm3a := by change W.IsStableUnderRetracts; infer_instance
    cm3b := by change F.IsStableUnderRetracts; infer_instance
    cm3c := by change ((F ⊓ W).llp).IsStableUnderRetracts; infer_instance
    cm4a := by
      intro A B X Y i p hi hw hp
      have hi : F.llp i := by
        rw [← hEq]
        exact mem_trivialCofibrations i
      exact hi p (mem_fibrations p)
    cm4b := by
      intro A B X Y i p hi hp hw
      exact (mem_cofibrations i) p (mem_trivialFibrations p)
    cm5a := by rw [hEq]; exact ‹MorphismProperty.HasFactorization F.llp F›
    cm5b := by change MorphismProperty.HasFactorization (F ⊓ W).llp (F ⊓ W); infer_instance }

end



open CategoryTheory.MonoidalCategory

private theorem strat_apply {X Y : Strat.{u}} {f g : X ⟶ Y} (h : f = g)
    (d : SimplexCategoryᵒᵖ) (x : X.X.obj d) : f.val.app d x = g.val.app d x :=
  congrArg (fun k : X ⟶ Y ↦ k.val.app d x) h

private theorem strat_ext {X Y : Strat.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.X.obj d), f.val.app d x = g.val.app d x) :
    f = g :=
  strat_hom_ext f g (NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (h d)))

private def levelCommMonoid (A : CommMon Strat.{u}) (d : SimplexCategoryᵒᵖ) :
    CommMonoid (A.X.X.obj d) where
  one := A.mon.one.val.app d PUnit.unit
  mul x y := A.mon.mul.val.app d (x,y)
  one_mul x := strat_apply (MonObj.one_mul A.X) d (PUnit.unit,x)
  mul_one x := strat_apply (MonObj.mul_one A.X) d (x,PUnit.unit)
  mul_assoc x y z := strat_apply (MonObj.mul_assoc A.X) d ((x,y),z)
  mul_comm x y := strat_apply (IsCommMonObj.mul_comm A.X) d (y,x)

private def levelAt (A : CommMon Strat.{u}) (d : SimplexCategoryᵒᵖ) : CommMonCat.{u} :=
  @CommMonCat.of (A.X.X.obj d) (levelCommMonoid A d)

private def levelHom (M N : CommMonCat.{u}) (f : M →* N) : M ⟶ N :=
  @CommMonCat.ofHom M N (inferInstanceAs (CommMonoid M)) (inferInstanceAs (CommMonoid N)) f

private def levelObject (A : CommMon Strat.{u}) : StratCommMon.{u} where
  monoids := {
    obj := levelAt A
    map := fun {d e} f ↦ levelHom (levelAt A d) (levelAt A e) (show levelAt A d →* levelAt A e from {
      toFun := A.X.X.map f
      map_one' := (congrArg (fun k : (𝟙_ Strat.{u}).X.obj d ⟶ A.X.X.obj e ↦
        k PUnit.unit) (A.mon.one.val.naturality f)).symm
      map_mul' := fun x y ↦ (congrArg (fun k : (A.X ⊗ A.X).X.obj d ⟶ A.X.X.obj e ↦
        k (x,y)) (A.mon.mul.val.naturality f)).symm })
    map_id := by
      intro d
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact congrArg (fun t : A.X.X.obj d ⟶ A.X.X.obj d ↦ t x) (A.X.X.map_id d)
    map_comp := by
      intro d e l f g
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact congrArg (fun t : A.X.X.obj d ⟶ A.X.X.obj l ↦ t x) (A.X.X.map_comp f g) }
  marking := ⟨A.X.thin, A.X.degenerate, A.X.noVertices⟩
  mul_thin := fun n x y hx hy ↦ A.mon.mul.property n (x := (x,y)) ⟨hx,hy⟩

private def levelFunctor : CommMon Strat.{u} ⥤ StratCommMon.{u} where
  obj := levelObject
  map {A B} f := ⟨{
    app := fun d ↦ levelHom (levelAt A d) (levelAt B d) (show levelAt A d →* levelAt B d from {
      toFun := f.hom.hom.val.app d
      map_one' := strat_apply (IsMonHom.one_hom f.hom.hom) d PUnit.unit
      map_mul' := fun x y ↦ strat_apply (IsMonHom.mul_hom f.hom.hom) d (x,y) })
    naturality := by
      intro d e g
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact congrArg (fun t : A.X.X.obj d ⟶ B.X.X.obj e ↦ t x)
        (f.hom.hom.val.naturality g) }, fun n _ h ↦ f.hom.hom.property n h⟩
  map_id _ := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)
  map_comp _ _ := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)

private def internalObject (A : StratCommMon.{u}) : CommMon Strat.{u} := by
  letI : MonObj (forgetMonoid.obj A) := {
    one := ⟨{
      app := fun d ↦ ↾fun _ ↦ (1 : A.monoids.obj d)
      naturality := by
        intro d e f
        apply ConcreteCategory.hom_ext
        intro x
        exact (A.monoids.map f).hom.map_one.symm }, fun n _ hx ↦ unit_thin A hx⟩
    mul := ⟨{
      app := fun d ↦ ↾fun x : (A.monoids.obj d) × (A.monoids.obj d) ↦ x.1 * x.2
      naturality := by
        intro d e f
        apply ConcreteCategory.hom_ext
        intro x
        exact ((A.monoids.map f).hom.map_mul x.1 x.2).symm },
      fun n _ h ↦ A.mul_thin n h.1 h.2⟩
    one_mul := strat_ext fun d x ↦ @one_mul ↥(A.monoids.obj d) _ x.2
    mul_one := strat_ext fun d x ↦ @mul_one ↥(A.monoids.obj d) _ x.1
    mul_assoc := strat_ext fun d x ↦ @mul_assoc ↥(A.monoids.obj d) _ x.1.1 x.1.2 x.2 }
  letI : IsCommMonObj (forgetMonoid.obj A) :=
    ⟨strat_ext fun d x ↦ @mul_comm ↥(A.monoids.obj d) _ x.2 x.1⟩
  exact CommMon.mk (forgetMonoid.obj A)

private def levelPreimage {A B : CommMon Strat.{u}}
    (f : levelFunctor.obj A ⟶ levelFunctor.obj B) : A ⟶ B :=
  CommMon.homMk {
    hom := forgetMonoid.map f
    isMonHom_hom := {
      one_hom := strat_ext fun d _ ↦ (f.underlying.app d).hom.map_one
      mul_hom := strat_ext fun d x ↦ (f.underlying.app d).hom.map_mul x.1 x.2 } }

private def levelIso (A : StratCommMon.{u}) : levelFunctor.obj (internalObject A) ≅ A where
  hom := ⟨{
    app := fun d ↦ levelHom (levelAt (internalObject A) d) (A.monoids.obj d) { toFun := fun x ↦ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    naturality := fun _ _ _ ↦ CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl) }, fun _ _ h ↦ h⟩
  inv := ⟨{
    app := fun d ↦ levelHom (A.monoids.obj d) (levelAt (internalObject A) d) { toFun := fun x ↦ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    naturality := fun _ _ _ ↦ CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl) }, fun _ _ h ↦ h⟩
  hom_inv_id := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)
  inv_hom_id := by
    apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)

private theorem levelEquivalence : levelFunctor.{u}.IsEquivalence where
  faithful := ⟨by
    intro A B f g h
    apply CommMon.hom_ext
    exact congrArg (fun t ↦ forgetMonoid.map t) h⟩
  full := ⟨fun f ↦ ⟨levelPreimage f, by
    apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)⟩⟩
  essSurj := ⟨fun A ↦ ⟨internalObject A, ⟨levelIso A⟩⟩⟩


section
variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) [F.IsEquivalence]

private theorem lift_of_level {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty (F.map i) (F.map p)) :
    HasLiftingProperty i p := by
  constructor
  intro a b sq
  have s : CommSq (F.map a) (F.map i) (F.map p) (F.map b) := by
    constructor
    rw [← F.map_comp, ← F.map_comp, sq.w]
  letI := h
  refine CommSq.HasLift.mk' ⟨F.preimage s.lift, F.map_injective ?_, F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage, s.fac_left]
  · rw [F.map_comp, F.map_preimage, s.fac_right]

private def inverseModel [ModelCategory D] : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨(cofibrations D).inverseImage F⟩
  letI : CategoryWithFibrations C := ⟨(fibrations D).inverseImage F⟩
  letI : CategoryWithWeakEquivalences C := ⟨(weakEquivalences D).inverseImage F⟩
  exact {
    categoryWithCofibrations := ‹CategoryWithCofibrations C›
    categoryWithFibrations := ‹CategoryWithFibrations C›
    categoryWithWeakEquivalences := ‹CategoryWithWeakEquivalences C›
    cm1a := by
      constructor
      intro J _ _
      exact ⟨fun K ↦ hasLimit_of_created K F⟩
    cm1b := by
      constructor
      intro J _ _
      exact ⟨fun K ↦ hasColimit_of_created K F⟩
    cm2 := by change ((weakEquivalences D).inverseImage F).HasTwoOutOfThreeProperty; infer_instance
    cm3a := by change ((weakEquivalences D).inverseImage F).IsStableUnderRetracts; infer_instance
    cm3b := by change ((fibrations D).inverseImage F).IsStableUnderRetracts; infer_instance
    cm3c := by change ((cofibrations D).inverseImage F).IsStableUnderRetracts; infer_instance
    cm4a := by
      intro A B X Y i p hi hw hp
      haveI : Cofibration (F.map i) := ⟨mem_cofibrations i⟩
      haveI : WeakEquivalence (F.map i) := ⟨mem_weakEquivalences i⟩
      haveI : Fibration (F.map p) := ⟨mem_fibrations p⟩
      exact lift_of_level F i p (ModelCategory.cm4a _ _)
    cm4b := by
      intro A B X Y i p hi hp hw
      haveI : Cofibration (F.map i) := ⟨mem_cofibrations i⟩
      haveI : WeakEquivalence (F.map p) := ⟨mem_weakEquivalences p⟩
      haveI : Fibration (F.map p) := ⟨mem_fibrations p⟩
      exact lift_of_level F i p (ModelCategory.cm4b _ _)
    cm5a := by
      constructor
      intro X Y f
      exact ⟨(MorphismProperty.factorizationData (trivialCofibrations D)
        (fibrations D) (F.map f)).ofIsEquivalence⟩
    cm5b := by
      constructor
      intro X Y f
      exact ⟨(MorphismProperty.factorizationData (cofibrations D)
        (trivialFibrations D) (F.map f)).ofIsEquivalence⟩ }

end

private theorem filtered_finitely_many {J : Type u} [Category.{u} J] [IsFiltered J]
    {i : J} {T : Type u} [Finite T] (P : T → ∀ {j : J}, (i ⟶ j) → Prop)
    (hP : ∀ t, ∃ (j : J) (a : i ⟶ j), P t a)
    (hstable : ∀ t {j k} (a : i ⟶ j) (b : j ⟶ k), P t a → P t (a ≫ b)) :
    ∃ (j : J) (a : i ⟶ j), ∀ t, P t a := by
  classical
  letI := Fintype.ofFinite T
  suffices h : ∀ s : Finset T, ∃ (j : J) (a : i ⟶ j), ∀ t ∈ s, P t a by
    obtain ⟨j, a, ha⟩ := h Finset.univ
    exact ⟨j, a, fun t ↦ ha t (Finset.mem_univ t)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | @insert t s hts ih =>
    obtain ⟨j, a, ha⟩ := ih
    obtain ⟨k, b, hb⟩ := hP t
    let l := IsFiltered.max j k
    let c : j ⟶ l := IsFiltered.leftToMax j k
    let d : k ⟶ l := IsFiltered.rightToMax j k
    let e := IsFiltered.coeqHom (a ≫ c) (b ≫ d)
    refine ⟨_, (a ≫ c) ≫ e, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [IsFiltered.coeq_condition (a ≫ c) (b ≫ d)]
      exact hstable v _ e (hstable v b d hb)
    · exact hstable v _ e (hstable v a c (ha v hv))

private theorem freeMarked_finitelyPresentable (A : Strat.{u}) [A.X.Finite] :
    IsFinitelyPresentable.{u} (freeMarked.obj A) := by
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  constructor
  intro F
  letI : HasColimitsOfSize.{u, u} CommMonCat.{u} := commMonColimits
  letI := unmarkedMonoids_preservesFilteredColimits.{u}
  let c := colimit.cocone (F ⋙ simplicialMonoids)
  let hc := colimit.isColimit (F ⋙ simplicialMonoids)
  let s := liftColimitCocone F c
  let hs : IsColimit s := liftedColimitIsColimit F hc
  let hs' := isColimitOfPreserves unmarkedMonoids hs
  apply preservesColimit_of_preserves_colimit_cocone hs
  apply Types.FilteredColimit.isColimitOf
  · intro f
    let g := freeMarkedAdjunction.homEquiv A s.pt f
    obtain ⟨i, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs' g.val
    have hthin (n : ℕ) (x : A.X _⦋n⦌) (hx : x ∈ A.thin n) :
        ∃ (j : J) (b : i ⟶ j),
          (a ≫ unmarkedMonoids.map (F.map b)).app (op ⦋n⦌) x ∈
            (F.obj j).marking.thin n := by
      obtain ⟨k, y, hy, eq⟩ := (liftedFilteredColimit_thin_iff F hc n _).mp
        (g.property n hx)
      have e := congrArg (fun z : A.X ⟶ s.pt.monoids ⋙ forget CommMonCat ↦
        z.app (op ⦋n⦌) x) ha
      change (c.ι.app i).app (op ⦋n⦌) (a.app (op ⦋n⦌) x) = _ at e
      let D := (evaluation SimplexCategoryᵒᵖ CommMonCat.{u}).obj (op ⦋n⦌) ⋙ forget CommMonCat.{u}
      obtain ⟨j, b, d, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _
        (isColimitOfPreserves D hc) (i := i) (j := k)
        (xi := a.app (op ⦋n⦌) x) (xj := y)).mp (e.trans eq.symm)
      refine ⟨j, b, ?_⟩
      change (F.map b).underlying.app (op ⦋n⦌) (a.app (op ⦋n⦌) x) ∈ _
      change (F.map b).underlying.app (op ⦋n⦌) (a.app (op ⦋n⦌) x) =
        (F.map d).underlying.app (op ⦋n⦌) y at h
      rw [h]
      exact (F.map d).preserves_thin n hy
    letI : Finite A.X.N := SSet.Finite.finite
    let P (t : A.X.N) {j : J} (b : i ⟶ j) : Prop :=
      t.simplex ∈ A.thin t.dim →
        (a ≫ unmarkedMonoids.map (F.map b)).app (op ⦋t.dim⦌) t.simplex ∈
          (F.obj j).marking.thin t.dim
    obtain ⟨j, b, hb⟩ := filtered_finitely_many P (fun t ↦ by
      by_cases ht : t.simplex ∈ A.thin t.dim
      · obtain ⟨j, b, hb⟩ := hthin t.dim t.simplex ht
        exact ⟨j, b, fun _ ↦ hb⟩
      · exact ⟨i, 𝟙 i, fun h ↦ (ht h).elim⟩) (by
      intro t j k b d hb ht
      have hp := (F.map d).preserves_thin t.dim (hb ht)
      change ((a ≫ unmarkedMonoids.map (F.map (b ≫ d))).app (op ⦋t.dim⦌)) t.simplex ∈ _
      rw [F.map_comp, unmarkedMonoids.map_comp, ← Category.assoc]
      exact hp)
    let l : A ⟶ forgetMonoid.obj (F.obj j) :=
      ⟨a ≫ unmarkedMonoids.map (F.map b), by
        intro n x hx
        by_cases hdeg : x ∈ A.X.degenerate n
        · exact (F.obj j).marking.degenerate_thin n (map_degenerate
            (a ≫ unmarkedMonoids.map (F.map b)) hdeg)
        · let tS : A.X.S := { dim := n, simplex := x }
          let t : A.X.N := SSet.N.mk' tS
            (Classical.byContradiction fun hn ↦ hdeg ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ x).mpr hn))
          exact hb t hx⟩
    refine ⟨j, (freeMarkedAdjunction.homEquiv A (F.obj j)).symm l, ?_⟩
    apply (freeMarkedAdjunction.homEquiv A s.pt).injective
    change g = freeMarkedAdjunction.homEquiv A s.pt
      ((freeMarkedAdjunction.homEquiv A (F.obj j)).symm l ≫ s.ι.app j)
    rw [freeMarkedAdjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply strat_hom_ext
    change g.val = (a ≫ unmarkedMonoids.map (F.map b)) ≫
      unmarkedMonoids.map (s.ι.app j)
    rw [Category.assoc, ← unmarkedMonoids.map_comp, s.w b]
    exact ha.symm
  · intro i j f g h
    change f ≫ s.ι.app i = g ≫ s.ι.app j at h
    let f' := freeMarkedAdjunction.homEquiv A (F.obj i) f
    let g' := freeMarkedAdjunction.homEquiv A (F.obj j) g
    have h' : f'.val ≫ unmarkedMonoids.map (s.ι.app i) =
        g'.val ≫ unmarkedMonoids.map (s.ι.app j) := by
      change (f' ≫ forgetMonoid.map (s.ι.app i )).val =
        (g' ≫ forgetMonoid.map (s.ι.app j)).val
      dsimp [f', g']
      rw [← freeMarkedAdjunction.homEquiv_naturality_right,
        ← freeMarkedAdjunction.homEquiv_naturality_right, h]
    obtain ⟨k, b, d, eq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs'
      f'.val g'.val h'
    refine ⟨k, b, d, ?_⟩
    change f ≫ F.map b = g ≫ F.map d
    apply (freeMarkedAdjunction.homEquiv A (F.obj k)).injective
    rw [freeMarkedAdjunction.homEquiv_naturality_right,
      freeMarkedAdjunction.homEquiv_naturality_right]
    exact strat_hom_ext _ _ eq



private def monoidGenerators (a : ℕ ⊕ ℕ) : StratCommMon.{u} :=
  freeMarked.obj (stratGeneratingMonoTarget a)

private theorem generators_ext {X Y : StratCommMon.{u}} (f g : X ⟶ Y)
    (h : ∀ (a : ℕ ⊕ ℕ) (i : monoidGenerators a ⟶ X), i ≫ f = i ≫ g) :
    f = g := by
  apply markedMonoid_hom_ext
  ext d : 1
  apply CommMonCat.hom_ext
  apply MonoidHom.ext
  intro x
  obtain ⟨⟨n⟩⟩ := d
  let φ : (Δ[n] : SSet.{u}) ⟶ unmarkedMonoids.obj X := SSet.yonedaEquiv.symm x
  let t := (freeMinimalAdjunction.homEquiv _ X).symm φ
  have eq := congrArg (freeMinimalAdjunction.homEquiv (Δ[n] : SSet.{u}) Y) (h (Sum.inl n) t)
  change freeMinimalAdjunction.homEquiv _ Y (t ≫ f) =
    freeMinimalAdjunction.homEquiv _ Y (t ≫ g) at eq
  rw [freeMinimalAdjunction.homEquiv_naturality_right,
    freeMinimalAdjunction.homEquiv_naturality_right] at eq
  unfold t at eq
  rw [Equiv.apply_symm_apply] at eq
  have e := congrArg (fun z : (Δ[n] : SSet.{u}) ⟶ unmarkedMonoids.obj Y ↦
    z.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) eq
  change (unmarkedMonoids.map f).app (op ⦋n⦌)
    (φ.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) =
    (unmarkedMonoids.map g).app (op ⦋n⦌)
    (φ.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) at e
  unfold φ at e
  have ex : (SSet.yonedaEquiv.symm (show (unmarkedMonoids.obj X) _⦋n⦌ from x)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = x :=
    SSet.yonedaEquiv_symm_app_id (show (unmarkedMonoids.obj X) _⦋n⦌ from x)
  rw [ex] at e
  exact e

private theorem monoid_iso {X Y : StratCommMon.{u}} (f : X ⟶ Y)
    [IsIso (forgetMonoid.map f)] : IsIso f := by
  let g := inv (forgetMonoid.map f)
  let b (d : SimplexCategoryᵒᵖ) : Y.monoids.obj d → X.monoids.obj d := g.val.app d
  have hl (d : SimplexCategoryᵒᵖ) : Function.LeftInverse (b d) (f.underlying.app d).hom :=
    fun x ↦ strat_apply (IsIso.hom_inv_id (forgetMonoid.map f)) d x
  have hr (d : SimplexCategoryᵒᵖ) : Function.RightInverse (b d) (f.underlying.app d).hom :=
    fun x ↦ strat_apply (IsIso.inv_hom_id (forgetMonoid.map f)) d x
  let k (d : SimplexCategoryᵒᵖ) : Y.monoids.obj d →* X.monoids.obj d := {
    toFun := b d
    map_one' := (hl d).injective ((hr d 1).trans (f.underlying.app d).hom.map_one.symm)
    map_mul' := fun x y ↦ (hl d).injective (by rw [hr d, map_mul, hr d, hr d]) }
  let j : Y ⟶ X := ⟨{
    app := fun d ↦ levelHom _ _ (k d)
    naturality := fun d e a ↦ CommMonCat.hom_ext (MonoidHom.ext fun y ↦
      congrArg (fun p : (forgetMonoid.obj Y).X.obj d ⟶ (forgetMonoid.obj X).X.obj e ↦ p y)
        (g.val.naturality a)) }, fun n _ h ↦ g.property n h⟩
  refine ⟨j, ?_, ?_⟩
  · apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext (hl d))
  · apply markedMonoid_hom_ext
    ext d : 1
    exact CommMonCat.hom_ext (MonoidHom.ext (hr d))

private theorem generators_detect {X Y : StratCommMon.{u}} (f : X ⟶ Y) [Mono f]
    (h : ∀ (a : ℕ ⊕ ℕ) (b : monoidGenerators a ⟶ Y), ∃ c, c ≫ f = b) :
    IsIso f := by
  have hrl : freeGeneratingMonomorphisms.rlp f := by
    rintro _ _ _ ⟨a⟩
    constructor
    intro u v sq
    obtain ⟨l, hl⟩ := h a v
    change freeMarked.obj (stratGeneratingMonoTarget a) ⟶ _ at l
    refine CommSq.HasLift.mk' ⟨l, (cancel_mono f).mp ?_, hl⟩
    exact (Category.assoc _ l f).trans ((congrArg (fun z ↦ freeMarked.map (stratGeneratingMono a) ≫ z) hl).trans sq.w.symm)
  rw [freeGeneratingMonomorphisms_rlp] at hrl
  haveI hm : Mono (forgetMonoid.map f) := by
    constructor
    intro A u v e
    let t := freeMarkedAdjunction.homEquiv A X
    apply t.symm.injective
    apply (cancel_mono f).mp
    apply (freeMarkedAdjunction.homEquiv A Y).injective
    rw [freeMarkedAdjunction.homEquiv_naturality_right,
      freeMarkedAdjunction.homEquiv_naturality_right]
    change t (t.symm u) ≫ _ = t (t.symm v) ≫ _
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  haveI := hrl _ _ (forgetMonoid.map f) hm
  have s : CommSq (𝟙 _) (forgetMonoid.map f) (forgetMonoid.map f) (𝟙 _) := ⟨by simp⟩
  haveI : IsIso (forgetMonoid.map f) := ⟨s.lift, s.fac_left, s.fac_right⟩
  exact monoid_iso f

private theorem localPresentation [Fact Cardinal.aleph0.{u}.IsRegular] :
    IsCardinalLocallyPresentable StratCommMon.{u} Cardinal.aleph0.{u} := by
  letI : HasColimitsOfSize.{u,u} StratCommMon.{u} := markedMonoidColimits
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj monoidGenerators, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro X Y f g h
    exact generators_ext f g (fun a ↦ h _ (ObjectProperty.ofObj.mk a))
  · intro X S h
    haveI : IsIso S.arrow := generators_detect S.arrow (fun a b ↦ by
      have hf := h _ (ObjectProperty.ofObj.mk a) b
      exact ⟨S.factorThru b hf, S.factorThru_arrow b hf⟩)
    exact Subobject.eq_top_of_isIso_arrow S
  · rintro _ ⟨a⟩
    rw [isCardinalPresentable_iff]
    haveI : (stratGeneratingMonoTarget.{u} a).X.Finite := by
      cases a with
      | inl n => exact inferInstanceAs (SSet.Finite (Δ[n] : SSet.{u}))
      | inr n => exact inferInstanceAs (SSet.Finite (Δ[n+1] : SSet.{u}))
    exact freeMarked_finitelyPresentable (stratGeneratingMonoTarget a)


private theorem familySmallArgument {C : Type (u+1)} [Category.{u} C]
    [HasColimitsOfSize.{u,u} C] [IsLocallyPresentable.{u} C]
    {I : Type u} {A B : I → C} (i : ∀ a, A a ⟶ B a) :
    MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.ofHoms i) := by
  have h (t : I) : ∃ κ : Cardinal.{u}, ∃ _ : Fact κ.IsRegular,
      IsCardinalPresentable (A t) κ := by
    haveI : IsPresentable.{u} (A t) := inferInstance
    exact Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (op (A t)))
  choose κ hk hA using h
  obtain ⟨μ, hm, ht⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u}
    (fun t ↦ (κ t).ord.ToType)
  haveI : Fact μ.IsRegular := ⟨hm⟩
  have hn : Nonempty μ.ord.ToType := by
    by_contra hempty
    haveI : IsEmpty μ.ord.ToType := not_nonempty_iff.mp hempty
    have he : Cardinal.mk μ.ord.ToType = 0 := by simp
    rw [Cardinal.mk_ord_toType] at he
    exact hm.pos.ne' he
  letI : OrderBot μ.ord.ToType := by
    let m : μ.ord.ToType := wellFounded_lt.min Set.univ (Set.univ_nonempty)
    exact { bot := m, bot_le := fun x ↦ wellFounded_lt.min_le (Set.mem_univ x) }
  letI : MorphismProperty.IsSmall.{u} (MorphismProperty.ofHoms i) :=
    MorphismProperty.isSmall_ofHoms _
  exact ⟨μ, inferInstance, inferInstance, {
    preservesColimit := by
      intro X Y U V f hf g hg
      cases hf with
      | mk t =>
        letI : Fact (κ t).IsRegular := hk t
        letI : IsCardinalPresentable (A t) (κ t) := hA t
        have hle : κ t ≤ μ := by
          have hl := (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (ht t)
          rw [Cardinal.mk_ord_toType] at hl
          exact hl.le
        have hp : IsCardinalPresentable (A t) μ := isCardinalPresentable_of_le _ hle
        obtain ⟨ha⟩ := hp
        haveI : PreservesColimitsOfShape μ.ord.ToType (coyoneda.obj (op (A t))) :=
          ha _
        infer_instance }⟩




private theorem strat_finitelyPresentable (A : Strat.{u}) [A.X.Finite] :
    IsFinitelyPresentable.{u} A := by
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  constructor
  intro F
  let c := colimit.cocone (F ⋙ underlyingStrat)
  let hc := colimit.isColimit (F ⋙ underlyingStrat)
  let s := liftStratColimitCocone c
  let hs : IsColimit s := IsColimit.ofStrat hc (fun _ _ h ↦ h)
  apply preservesColimit_of_preserves_colimit_cocone hs
  apply Types.FilteredColimit.isColimitOf
  · intro g
    change A ⟶ s.pt at g
    obtain ⟨i, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc g.val
    have hthin (n : ℕ) (x : A.X _⦋n⦌) (hx : x ∈ A.thin n) :
        ∃ (j : J) (b : i ⟶ j),
          (a ≫ underlyingStrat.map (F.map b)).app (op ⦋n⦌) x ∈
            (F.obj j).thin n := by
      have hh : ∃ (k : J) (y : (F.obj k).X _⦋n⦌), y ∈ (F.obj k).thin n ∧
          (c.ι.app k).app (op ⦋n⦌) y = g.val.app (op ⦋n⦌) x := by
        rcases g.property n hx with hd | ht
        · obtain ⟨m, hm, p, z, hz⟩ := hd
          let T := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
          obtain ⟨k, y, hy⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves T hc) z
          change (c.ι.app k).app (op ⦋m⦌) y = z at hy
          refine ⟨k, (F.obj k).X.map p.op y, (F.obj k).degenerate _ ⟨m, hm, p, y, rfl⟩, ?_⟩
          have e := congrArg (fun f : (F.obj k).X _⦋m⦌ ⟶ c.pt _⦋n⦌ ↦ f y)
            ((c.ι.app k).naturality p.op)
          exact e.trans ((congrArg (fun z ↦ c.pt.map p.op z) hy).trans hz)
        · exact ht
      obtain ⟨k, y, hy, eq⟩ := hh
      have e := congrArg (fun z : A.X ⟶ s.pt.X ↦
        z.app (op ⦋n⦌) x) ha
      change (c.ι.app i).app (op ⦋n⦌) (a.app (op ⦋n⦌) x) = _ at e
      let D := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
      obtain ⟨j, b, d, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _
        (isColimitOfPreserves D hc) (i := i) (j := k)
        (xi := a.app (op ⦋n⦌) x) (xj := y)).mp (e.trans eq.symm)
      refine ⟨j, b, ?_⟩
      change (F.map b).val.app (op ⦋n⦌) (a.app (op ⦋n⦌) x) ∈ _
      change (F.map b).val.app (op ⦋n⦌) (a.app (op ⦋n⦌) x) =
        (F.map d).val.app (op ⦋n⦌) y at h
      rw [h]
      exact (F.map d).property n hy
    letI : Finite A.X.N := SSet.Finite.finite
    let P (t : A.X.N) {j : J} (b : i ⟶ j) : Prop :=
      t.simplex ∈ A.thin t.dim →
        (a ≫ underlyingStrat.map (F.map b)).app (op ⦋t.dim⦌) t.simplex ∈
          (F.obj j).thin t.dim
    obtain ⟨j, b, hb⟩ := filtered_finitely_many P (fun t ↦ by
      by_cases ht : t.simplex ∈ A.thin t.dim
      · obtain ⟨j, b, hb⟩ := hthin t.dim t.simplex ht
        exact ⟨j, b, fun _ ↦ hb⟩
      · exact ⟨i, 𝟙 i, fun h ↦ (ht h).elim⟩) (by
      intro t j k b d hb ht
      have hp := (F.map d).property t.dim (hb ht)
      change ((a ≫ underlyingStrat.map (F.map (b ≫ d))).app (op ⦋t.dim⦌)) t.simplex ∈ _
      rw [F.map_comp, underlyingStrat.map_comp, ← Category.assoc]
      exact hp)
    let l : A ⟶ F.obj j :=
      ⟨a ≫ underlyingStrat.map (F.map b), by
        intro n x hx
        by_cases hdeg : x ∈ A.X.degenerate n
        · exact (F.obj j).degenerate n (map_degenerate
            (a ≫ underlyingStrat.map (F.map b)) hdeg)
        · let tS : A.X.S := { dim := n, simplex := x }
          let t : A.X.N := SSet.N.mk' tS
            (Classical.byContradiction fun hn ↦ hdeg ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ x).mpr hn))
          exact hb t hx⟩
    refine ⟨j, l, ?_⟩
    apply strat_hom_ext
    change g.val = (a ≫ underlyingStrat.map (F.map b)) ≫ c.ι.app j
    rw [Category.assoc]
    exact ha.symm.trans (congrArg (a ≫ ·) (c.w b).symm)
  · intro i j f g h
    change f ≫ s.ι.app i = g ≫ s.ι.app j at h
    obtain ⟨k, b, d, eq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc
      f.val g.val (congrArg Subtype.val h)
    exact ⟨k, b, d, strat_hom_ext _ _ eq⟩

private theorem stratLocallyPresentable
    [HasColimitsOfSize.{u,u} Strat.{u}] [Fact Cardinal.aleph0.{u}.IsRegular] :
    IsCardinalLocallyPresentable Strat.{u} Cardinal.aleph0.{u} := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj stratGeneratingMonoTarget, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro X Y f g h
    apply strat_hom_ext
    ext d : 1
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨n⟩⟩ := d
    let φ : (Δ[n] : SSet.{u}) ⟶ X.X := SSet.yonedaEquiv.symm x
    have e := congrArg Subtype.val (h _ (ObjectProperty.ofObj.mk (Sum.inl n))
      (fromMinimallyMarked φ))
    change φ ≫ f.val = φ ≫ g.val at e
    unfold φ at e
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at e
    exact SSet.yonedaEquiv.symm.injective e
  · intro X S h
    have hl : ∀ a, HasLiftingProperty (stratGeneratingMono a) S.arrow := by
      intro a
      constructor
      intro u v sq
      have hf := h _ (ObjectProperty.ofObj.mk a) v
      let l := S.factorThru v hf
      have hl : l ≫ S.arrow = v := S.factorThru_arrow v hf
      refine CommSq.HasLift.mk' ⟨l, (cancel_mono S.arrow).mp ?_, hl⟩
      rw [Category.assoc, hl, sq.w]
    haveI := (stratGeneratingMono_lifts_iff S.arrow).mp hl _ _ S.arrow inferInstance
    have s : CommSq (𝟙 _) S.arrow S.arrow (𝟙 _) := ⟨by simp⟩
    haveI : IsIso S.arrow := ⟨s.lift, s.fac_left, s.fac_right⟩
    exact Subobject.eq_top_of_isIso_arrow S
  · rintro _ ⟨a⟩
    rw [isCardinalPresentable_iff]
    haveI : (stratGeneratingMonoTarget.{u} a).X.Finite := by
      cases a with
      | inl n => exact inferInstanceAs (SSet.Finite (Δ[n] : SSet.{u}))
      | inr n => exact inferInstanceAs (SSet.Finite (Δ[n+1] : SSet.{u}))
    exact strat_finitelyPresentable (stratGeneratingMonoTarget a)

section
variable {C : Type (u+1)} [Category.{u} C] [ModelCategory C]
  {A B X Y Z : C}

private theorem extend_fibrant {i : A ⟶ B} (h : trivialCofibrations C i)
    [IsFibrant X] (f : A ⟶ X) : ∃ g : B ⟶ X, i ≫ g = f := by
  have ht : Fibration (terminal.from X) := (isFibrant_iff X).mp inferInstance
  have hi : (fibrations C).llp i := by rw [fibrations_llp]; exact h
  letI := hi _ (mem_fibrations (terminal.from X))
  have s : CommSq f i (terminal.from X) (terminal.from B) := ⟨Subsingleton.elim _ _⟩
  exact ⟨s.lift, s.fac_left⟩

private noncomputable def relativeFold (i : A ⟶ B) : pushout i i ⟶ B :=
  pushout.desc (𝟙 _) (𝟙 _) rfl

private noncomputable def relCylinder (i : A ⟶ B) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (relativeFold i)

private noncomputable def relStart (i : A ⟶ B) : B ⟶ (relCylinder i).Z :=
  pushout.inl i i ≫ (relCylinder i).i

private noncomputable def relStop (i : A ⟶ B) : B ⟶ (relCylinder i).Z :=
  pushout.inr i i ≫ (relCylinder i).i

private theorem rel_boundary (i : A ⟶ B) : i ≫ relStart i = i ≫ relStop i := by
  unfold relStart relStop
  rw [← Category.assoc, pushout.condition, Category.assoc]

private theorem rel_start_trivial {i : A ⟶ B} (hi : cofibrations C i) :
    trivialCofibrations C (relStart i) := by
  refine ⟨(cofibrations C).comp_mem _ _ ((cofibrations C).pushout_inl i i hi)
    (relCylinder i).hi, ?_⟩
  apply (weakEquivalences C).of_postcomp _ _ (relCylinder i).hp.2
  have e : relStart i ≫ (relCylinder i).p = 𝟙 B := by
    unfold relStart
    rw [Category.assoc, (relCylinder i).fac]
    simp [relativeFold, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  rw [e]
  exact (weakEquivalences C).id_mem _

private theorem rel_stop_trivial {i : A ⟶ B} (hi : cofibrations C i) :
    trivialCofibrations C (relStop i) := by
  refine ⟨(cofibrations C).comp_mem _ _ ((cofibrations C).pushout_inr i i hi)
    (relCylinder i).hi, ?_⟩
  apply (weakEquivalences C).of_postcomp _ _ (relCylinder i).hp.2
  have e : relStop i ≫ (relCylinder i).p = 𝟙 B := by
    unfold relStop
    rw [Category.assoc, (relCylinder i).fac]
    simp [relativeFold, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  rw [e]
  exact (weakEquivalences C).id_mem _

private theorem retract_homotopy [IsFibrant Z] (j : X ⟶ Z)
    (hj : trivialCofibrations C j) (s : Z ⟶ X) (hs : j ≫ s = 𝟙 X)
    (i : A ⟶ B) (a : A ⟶ X) (b : B ⟶ Z) (hb : i ≫ b = a ≫ j) :
    ∃ h : (relCylinder i).Z ⟶ Z, relStart i ≫ h = b ∧ relStop i ≫ h = b ≫ s ≫ j := by
  have ht : trivialCofibrations C (relCylinder j).i := by
    refine ⟨(relCylinder j).hi, ?_⟩
    exact (weakEquivalences C).of_precomp (pushout.inl j j) _
      ((trivialCofibrations C).pushout_inl _ _ hj).2 (rel_start_trivial hj.1).2
  let d : pushout j j ⟶ Z := pushout.desc (𝟙 Z) (s ≫ j) (by
    rw [← Category.assoc, hs, Category.id_comp, Category.comp_id])
  obtain ⟨t, ht'⟩ := extend_fibrant ht d
  let v : pushout i i ⟶ pushout j j :=
    pushout.desc (b ≫ pushout.inl j j) (b ≫ pushout.inr j j) (by
      rw [← Category.assoc, hb, Category.assoc, pushout.condition,
        ← Category.assoc i, hb, Category.assoc])
  have hp : (cofibrations C).rlp (relCylinder j).p := by
    rw [cofibrations_rlp]
    exact (relCylinder j).hp
  letI := hp _ (relCylinder i).hi
  have sq : CommSq (v ≫ (relCylinder j).i) (relCylinder i).i
      (relCylinder j).p ((relCylinder i).p ≫ b) := by
    constructor
    rw [Category.assoc, (relCylinder j).fac, ← Category.assoc, (relCylinder i).fac]
    apply pushout.hom_ext <;> simp [v, relativeFold, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  refine ⟨sq.lift ≫ t, ?_, ?_⟩
  · unfold relStart
    rw [Category.assoc, ← Category.assoc (relCylinder i).i, sq.fac_left, Category.assoc, ht']
    simp [v, d, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  · unfold relStop
    rw [Category.assoc, ← Category.assoc (relCylinder i).i, sq.fac_left, Category.assoc, ht']
    simp [v, d, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]

private def hasRelLift (i : A ⟶ B) (f : X ⟶ Y) : Prop :=
  ∀ (a : A ⟶ X) (b : B ⟶ Y), a ≫ f = i ≫ b →
    ∃ (l : B ⟶ X) (h : (relCylinder i).Z ⟶ Y),
      i ≫ l = a ∧ relStart i ≫ h = b ∧ relStop i ≫ h = l ≫ f

private theorem weak_hasRelLift [IsFibrant X] [IsFibrant Y] {f : X ⟶ Y}
    (hf : weakEquivalences C f) {i : A ⟶ B} (hi : cofibrations C i) :
    hasRelLift i f := by
  intro a b w
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : IsFibrant d.Z := isFibrant_of_fibration d.p
  obtain ⟨s, hs⟩ := extend_fibrant d.hi (𝟙 X)
  have hp : (cofibrations C).rlp d.p := by
    rw [cofibrations_rlp]
    exact ⟨d.hp, (weakEquivalences C).of_precomp d.i d.p d.hi.2 (by rw [d.fac]; exact hf)⟩
  letI := hp _ hi
  have sq : CommSq (a ≫ d.i) i d.p b := ⟨by rw [Category.assoc, d.fac, w]⟩
  obtain ⟨h, h₀, h₁⟩ := retract_homotopy d.i d.hi s hs i a sq.lift sq.fac_left
  refine ⟨sq.lift ≫ s, h ≫ d.p, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Category.assoc, hs, Category.comp_id]
  · rw [← Category.assoc, h₀, sq.fac_right]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, d.fac, Category.assoc]

private theorem lift_after_retract {i : A ⟶ B} (hi : cofibrations C i)
    {q : Z ⟶ Y} (hq : fibrations C q) (j : X ⟶ Z)
    (hh : hasRelLift i (j ≫ q)) (a : A ⟶ X) (b : B ⟶ Y)
    (w : a ≫ j ≫ q = i ≫ b) :
    ∃ l : B ⟶ Z, i ≫ l = a ≫ j ∧ l ≫ q = b := by
  obtain ⟨u, h, hu, h₀, h₁⟩ := hh a b w
  have hp : (trivialCofibrations C).rlp q := by rw [trivialCofibrations_rlp]; exact hq
  letI := hp _ (rel_stop_trivial hi)
  have sq : CommSq (u ≫ j) (relStop i) q h := ⟨by rw [Category.assoc, h₁]⟩
  refine ⟨relStart i ≫ sq.lift, ?_, ?_⟩
  · rw [← Category.assoc, rel_boundary, Category.assoc, sq.fac_left, ← Category.assoc, hu]
  · rw [Category.assoc, sq.fac_right, h₀]

private theorem other_end_cof {D : C} {i : A ⟶ B} (hi : cofibrations C i)
    (r t : A ⟶ D) :
    ∃ k : pushout t i ⟶ pushout (t ≫ pushout.inl r i) i,
      cofibrations C k ∧
      pushout.inl t i ≫ k = pushout.inl r i ≫ pushout.inl (t ≫ pushout.inl r i) i ∧
      pushout.inr t i ≫ k = pushout.inr (t ≫ pushout.inl r i) i := by
  let f := t ≫ pushout.inl r i
  let k : pushout t i ⟶ pushout f i :=
    pushout.desc (pushout.inl r i ≫ pushout.inl f i) (pushout.inr f i)
      (by rw [← Category.assoc]; exact pushout.condition)
  refine ⟨k, ?_, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
  have h : IsPushout (r ≫ pushout.inl t i) i k
      (pushout.inr r i ≫ pushout.inl f i) := by
    refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_⟩⟩
    · dsimp [k, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
      rw [Category.assoc, pushout.inl_desc, ← Category.assoc, pushout.condition, Category.assoc]
    · exact pushout.desc (pushout.desc (pushout.inl t i ≫ s.inl) s.inr
        (by rw [← Category.assoc]; exact s.condition)) (pushout.inr t i ≫ s.inl)
          (by simp [f, pushout.condition_assoc, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc])
    · intro s
      apply pushout.hom_ext <;> simp [k, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
    · intro s
      simp [pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
    · intro s m hm hn
      apply pushout.hom_ext
      · apply pushout.hom_ext
        · have e := congrArg (fun g ↦ pushout.inl t i ≫ g) hm
          simpa [k, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc] using e
        · simpa [pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc] using hn
      · have e := congrArg (fun g ↦ pushout.inr t i ≫ g) hm
        simpa [k, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc] using e
  exact (cofibrations C).of_isPushout h hi


private theorem transport_lift [IsFibrant Y] {i : A ⟶ B} (hi : cofibrations C i)
    {q : Z ⟶ Y} (hq : fibrations C q)
    {D : C} {r t : A ⟶ D} (hr : trivialCofibrations C r) (ht : trivialCofibrations C t)
    (p : D ⟶ A) (hpr : r ≫ p = 𝟙 A) (hpt : t ≫ p = 𝟙 A)
    (H : D ⟶ Z) (b : B ⟶ Y) (w : r ≫ H ≫ q = i ≫ b)
    (hl : ∀ v : B ⟶ Y, t ≫ H ≫ q = i ≫ v →
      ∃ l : B ⟶ Z, i ≫ l = t ≫ H ∧ l ≫ q = v) :
    ∃ l : B ⟶ Z, i ≫ l = r ≫ H ∧ l ≫ q = b := by
  let f := t ≫ pushout.inl r i
  let m : pushout r i ⟶ B := pushout.desc (p ≫ i) (𝟙 _) (by
    rw [← Category.assoc, hpr, Category.id_comp, Category.comp_id])
  let g : pushout f i ⟶ B := pushout.desc m (𝟙 _) (by
    dsimp [f, m]
    rw [Category.assoc, pushout.inl_desc, ← Category.assoc, hpt,
      Category.id_comp, Category.comp_id])
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) g
  obtain ⟨k, hk, hk₀, hk₁⟩ := other_end_cof hi r t
  have htr (s : A ⟶ D) (hs : trivialCofibrations C s) (l : pushout s i ⟶ pushout f i)
      (hc : cofibrations C l) (he : pushout.inr s i ≫ l ≫ g = 𝟙 B) :
      trivialCofibrations C (l ≫ d.i) := by
    refine ⟨(cofibrations C).comp_mem _ _ hc d.hi, ?_⟩
    apply (weakEquivalences C).of_postcomp _ _ d.hp.2
    rw [Category.assoc, d.fac]
    exact (weakEquivalences C).of_precomp (pushout.inr s i) _
      ((trivialCofibrations C).pushout_inr _ _ hs).2
      (by rw [he]; exact (weakEquivalences C).id_mem _)
  have ha := htr r hr (pushout.inl f i) ((cofibrations C).pushout_inl _ _ hi)
    (by dsimp [g, m]; rw [pushout.inl_desc, pushout.inr_desc])
  have hc := htr t ht k hk (by rw [← Category.assoc, hk₁]; exact pushout.inr_desc _ _ _)
  obtain ⟨u, hu⟩ := extend_fibrant ha (pushout.desc (H ≫ q) b w)
  have h₀ : pushout.inl t i ≫ k ≫ d.i ≫ u = H ≫ q := by
    rw [← Category.assoc, hk₀, Category.assoc, ← Category.assoc (pushout.inl f i),
      hu, pushout.inl_desc]
  obtain ⟨l, hl₀, hl₁⟩ := hl (pushout.inr t i ≫ k ≫ d.i ≫ u) (by
    rw [← h₀, ← Category.assoc, pushout.condition, Category.assoc])
  have hp : (trivialCofibrations C).rlp q := by rw [trivialCofibrations_rlp]; exact hq
  letI := hp _ hc
  have sq : CommSq (pushout.desc H l hl₀.symm) (k ≫ d.i) q u := by
    constructor
    rw [Category.assoc]
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, h₀]
    · rw [pushout.inr_desc_assoc, hl₁]
  refine ⟨pushout.inr r i ≫ pushout.inl f i ≫ d.i ≫ sq.lift, ?_, ?_⟩
  · rw [← Category.assoc, ← pushout.condition, Category.assoc,
      ← Category.assoc (pushout.inl r i), ← hk₀, Category.assoc, ← Category.assoc k,
      sq.fac_left, pushout.inl_desc]
  · rw [Category.assoc, Category.assoc, Category.assoc, sq.fac_right,
      ← Category.assoc (pushout.inl f i), hu, pushout.inr_desc]

private theorem strict_lift_of_rel [IsFibrant X] [IsFibrant Y] [IsFibrant Z]
    {i : A ⟶ B} (hi : cofibrations C i) (he : cofibrations C (initial.to A))
    {q : Z ⟶ Y} (hq : fibrations C q) {j : X ⟶ Z} (hj : trivialCofibrations C j)
    (hh : hasRelLift i (j ≫ q)) : HasLiftingProperty i q := by
  constructor
  intro a b w
  obtain ⟨s, hs⟩ := extend_fibrant hj (𝟙 X)
  let e := initial.to A
  obtain ⟨H, hr, ht⟩ := retract_homotopy j hj s hs e (initial.to X) a
    (Subsingleton.elim _ _)
  have h₀ : relStart e ≫ (relCylinder e).p = 𝟙 A := by
    unfold relStart
    rw [Category.assoc, (relCylinder e).fac]
    exact pushout.inl_desc _ _ _
  have h₁ : relStop e ≫ (relCylinder e).p = 𝟙 A := by
    unfold relStop
    rw [Category.assoc, (relCylinder e).fac]
    exact pushout.inr_desc _ _ _
  obtain ⟨l, hl, hl'⟩ := transport_lift hi hq (rel_start_trivial he) (rel_stop_trivial he)
    (relCylinder e).p h₀ h₁ H b (by rw [← Category.assoc, hr, w.w]) (by
      intro v hv
      rw [← Category.assoc, ht, ← Category.assoc a] at hv
      rw [ht, ← Category.assoc a]
      exact lift_after_retract hi hq j hh (a ≫ s) v ((Category.assoc _ _ _).symm.trans hv))
  exact CommSq.HasLift.mk' ⟨l, hl.trans hr, hl'⟩

private theorem weak_iff_relative_tests {I : Type} {L R : I → C}
    (i : ∀ a, L a ⟶ R a) (hi : ∀ a, cofibrations C (i a))
    (he : ∀ a, cofibrations C (initial.to (L a)))
    (ht : ∀ {P Q : C} (p : P ⟶ Q), (∀ a, HasLiftingProperty (i a) p) →
      trivialFibrations C p)
    [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) :
    weakEquivalences C f ↔ ∀ a, hasRelLift (i a) f := by
  refine ⟨fun h a ↦ weak_hasRelLift h (hi a), fun h ↦ ?_⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : IsFibrant d.Z := isFibrant_of_fibration d.p
  have hp := ht d.p (fun a ↦ strict_lift_of_rel (hi a) (he a) d.hp d.hi
    (by rw [d.fac]; exact h a))
  rw [← d.fac]
  exact (weakEquivalences C).comp_mem _ _ d.hi.2 hp.2

end

private theorem stratInitialMono [V : ModelCategory Strat.{u}] (X : Strat.{u}) :
    Mono (initial.to X) := by
  let E := stratSum (fun _ : PEmpty.{u+1} ↦ X)
  let g := initial.to E
  apply (stratMono_iff_componentMono _).mpr
  intro d
  rw [mono_iff_injective]
  intro x
  exact (g.val.app d x).1.elim

private theorem stratWeakTests [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {X Y : Strat.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) :
    weakEquivalences Strat f ↔ ∀ a, hasRelLift (stratGeneratingMono a) f := by
  apply weak_iff_relative_tests
  · intro a
    rw [hv.1]
    exact stratGeneratingMono_mono a
  · intro a
    rw [hv.1]
    exact stratInitialMono _
  · intro P Q p hp
    rw [← cofibrations_rlp, hv.1]
    exact fun _ _ m hm ↦ (stratGeneratingMono_lifts_iff p).mp hp _ _ m hm

private def weakSolutionSet [ModelCategory Strat.{u}] : Prop :=
  ∃ (I : Type u) (F : I → Arrow Strat.{u}), (∀ t, weakEquivalences Strat (F t).hom) ∧
    ∀ (p : Arrow Strat.{u}), weakEquivalences Strat p.hom → ∀ a
      (s : Arrow.mk (stratGeneratingMono a) ⟶ p),
      ∃ (t : I) (u : Arrow.mk (stratGeneratingMono a) ⟶ F t) (v : F t ⟶ p), u ≫ v = s

private theorem smallGeneratingFamily [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} Strat.{u}] [IsLocallyPresentable.{u} Strat.{u}]
    (h : weakSolutionSet.{u}) :
    ∃ (I : Type u) (A B : I → Strat.{u}) (i : ∀ t, A t ⟶ B t),
      (MorphismProperty.ofHoms i).rlp = fibrations Strat := by
  obtain ⟨I, F, hw, hs⟩ := h
  let d (t : I) := MorphismProperty.factorizationData (cofibrations Strat)
    (trivialFibrations Strat) (F t).hom
  let i (t : I) := (d t).i
  let J := MorphismProperty.ofHoms i
  have hi (t : I) : trivialCofibrations Strat (i t) :=
    ⟨(d t).hi, (weakEquivalences Strat).of_postcomp _ _ (d t).hp.2
      (by rw [(d t).fac]; exact hw t)⟩
  have hle : fibrations Strat ≤ J.rlp := by
    intro X Y p hp A B j hj
    have h' : (trivialCofibrations Strat).rlp p := by rw [trivialCofibrations_rlp]; exact hp
    cases hj with
    | mk t => exact h' _ (hi t)
  have test {X Y : Strat.{u}} (p : X ⟶ Y) (hp : J.rlp p) (hwp : weakEquivalences Strat p) :
      trivialFibrations Strat p := by
    rw [← cofibrations_rlp, hv.1]
    suffices hf : ∀ a, HasLiftingProperty (stratGeneratingMono a) p from
      fun _ _ m hm ↦ (stratGeneratingMono_lifts_iff p).mp hf _ _ m hm
    intro a
    constructor
    intro x y sq
    let s : Arrow.mk (stratGeneratingMono a) ⟶ Arrow.mk p := Arrow.homMk x y sq.w
    obtain ⟨t, u, v, r⟩ := hs (Arrow.mk p) hwp a s
    have cx : u.left ≫ v.left = x := congrArg Arrow.Hom.left r
    have cy : u.right ≫ v.right = y := congrArg Arrow.Hom.right r
    have hq : (cofibrations Strat).rlp (d t).p := by rw [cofibrations_rlp]; exact (d t).hp
    have hc : cofibrations Strat (stratGeneratingMono a) := by
      rw [hv.1]; exact stratGeneratingMono_mono a
    letI := hq _ hc
    letI := hp _ (MorphismProperty.ofHoms.mk t)
    have su : CommSq (u.left ≫ (d t).i) (stratGeneratingMono a) (d t).p u.right :=
      ⟨by rw [Category.assoc, (d t).fac]; exact Arrow.w u⟩
    have sv : CommSq v.left (i t) p ((d t).p ≫ v.right) := by
      constructor
      unfold i
      rw [← Category.assoc, (d t).fac]
      exact Arrow.w v
    refine CommSq.HasLift.mk' ⟨su.lift ≫ sv.lift, ?_, ?_⟩
    · rw [← Category.assoc, su.fac_left, Category.assoc]
      exact (congrArg (u.left ≫ ·) sv.fac_left).trans cx
    · rw [Category.assoc, sv.fac_right, ← Category.assoc, su.fac_right, cy]
  refine ⟨I, _, _, i, le_antisymm ?_ hle⟩
  haveI : MorphismProperty.HasSmallObjectArgument.{u} J := familySmallArgument i
  intro X Y p hp
  have htest : trivialCofibrations Strat ≤ J.rlp.llp := by
    intro A B j hj
    let e := MorphismProperty.factorizationData J.rlp.llp J.rlp j
    have he : trivialCofibrations Strat e.i := by
      have he' : (fibrations Strat).llp e.i := fun _ _ p h ↦ e.hi p (hle p h)
      rwa [fibrations_llp] at he'
    have hf := test e.p e.hp ((weakEquivalences Strat).of_precomp e.i e.p he.2
      (by rw [e.fac]; exact hj.2))
    have hq : (cofibrations Strat).rlp e.p := by rw [cofibrations_rlp]; exact hf
    letI : HasLiftingProperty j e.p := hq j hj.1
    exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty e.fac) e.hi
  have hh : (trivialCofibrations Strat).rlp p := fun _ _ k hk ↦ htest k hk p hp
  rwa [trivialCofibrations_rlp] at hh

section
variable {C : Type (u+1)} [Category.{u} C]
  [HasColimitsOfSize.{u,u} C] {A B : C}

private theorem trivialSigma [ModelCategory C] (j : A ⟶ B) (hj : trivialCofibrations C j) (S : Type u) :
    trivialCofibrations C ((sigmaConst.map j).app S) := by
  have hj' : (fibrations C).llp j := by rw [fibrations_llp]; exact hj
  suffices he : (fibrations C).llp ((sigmaConst.map j).app S) by
    rwa [fibrations_llp] at he
  intro X Y p hp
  letI := hj' p hp
  constructor
  intro a b sq
  let t (s : S) : CommSq (Sigma.ι (fun _ : S ↦ A) s ≫ a) j p
      (Sigma.ι (fun _ : S ↦ B) s ≫ b) := by
    constructor
    rw [Category.assoc, sq.w]
    change Sigma.ι (fun _ : S ↦ A) s ≫ Limits.Sigma.map (fun _ ↦ j) ≫ b = _
    rw [Sigma.ι_map_assoc]
  refine CommSq.HasLift.mk' ⟨Sigma.desc (fun s ↦ (t s).lift), ?_, ?_⟩
  · apply Sigma.hom_ext
    intro s
    change Sigma.ι (fun _ : S ↦ A) s ≫ Limits.Sigma.map (fun _ ↦ j) ≫ _ = _
    rw [Sigma.ι_map_assoc, Sigma.ι_desc]
    exact (t s).fac_left
  · apply Sigma.hom_ext
    intro s
    rw [Sigma.ι_desc_assoc]
    exact (t s).fac_right

private noncomputable def stepMap (j : A ⟶ B) :
    coyoneda.obj (op A) ⋙ sigmaConst.obj A ⟶ coyoneda.obj (op A) ⋙ sigmaConst.obj B :=
  Functor.whiskerLeft _ (sigmaConst.map j)

private noncomputable def stepObj (j : A ⟶ B) : C ⥤ C :=
  pushout (stepMap j) (sigmaConstAdj A).counit

private noncomputable def stepIn (j : A ⟶ B) : 𝟭 C ⟶ stepObj j :=
  pushout.inr (stepMap j) (sigmaConstAdj A).counit

private theorem step_trivial [ModelCategory C] (j : A ⟶ B) (hj : trivialCofibrations C j) (X : C) :
    trivialCofibrations C ((stepIn j).app X) := by
  have sq := (IsPushout.of_hasPushout (stepMap j) (sigmaConstAdj A).counit).map
    ((evaluation C C).obj X)
  exact (trivialCofibrations C).of_isPushout sq.flip (trivialSigma j hj (A ⟶ X))

private theorem step_extends (j : A ⟶ B) (X : C) (a : A ⟶ X) :
    ∃ l : B ⟶ (stepObj j).obj X, j ≫ l = a ≫ (stepIn j).app X := by
  let d := (pushout.inl (stepMap j) (sigmaConstAdj A).counit).app X
  refine ⟨Sigma.ι (fun _ : A ⟶ X ↦ B) a ≫ d, ?_⟩
  have w := NatTrans.congr_app (pushout.condition (f := stepMap j)
    (g := (sigmaConstAdj A).counit)) X
  change Limits.Sigma.map (fun _ : A ⟶ X ↦ j) ≫ d =
    Sigma.desc (fun g : A ⟶ X ↦ g) ≫ (stepIn j).app X at w
  have e := congrArg (fun g ↦ Sigma.ι (fun _ : A ⟶ X ↦ A) a ≫ g) w
  rw [Sigma.ι_map_assoc] at e
  exact e.trans (Sigma.ι_desc_assoc (f := fun _ : A ⟶ X ↦ A) (fun g : A ⟶ X ↦ g) a ((stepIn j).app X))


private theorem colimit_preserves {J : Type} [SmallCategory J] {K : Type u} [SmallCategory K]
    (F : J ⥤ C ⥤ C) (hF : ∀ j, PreservesColimitsOfShape K (F.obj j)) :
    PreservesColimitsOfShape K (colimit F) := by
  constructor
  intro D
  let c := colimit.cocone D
  let hc := colimit.isColimit D
  let h (j : J) := isColimitOfPreserves (F.obj j) hc
  let e (X : C) := isColimitOfPreserves ((evaluation C C).obj X) (colimit.isColimit F)
  let t (s : Cocone (D ⋙ colimit F)) (j : J) : Cocone (D ⋙ F.obj j) :=
    { pt := s.pt
      ι := Functor.whiskerLeft D (colimit.ι F j) ≫ s.ι }
  let b (s : Cocone (D ⋙ colimit F)) :
      Cocone (F ⋙ (evaluation C C).obj c.pt) := {
    pt := s.pt
    ι := {
      app := fun j ↦ (h j).desc (t s j)
      naturality := by
        intro j l f
        apply (h j).hom_ext
        intro k
        change (F.obj j).map (c.ι.app k) ≫ (F.map f).app c.pt ≫ _ =
          (F.obj j).map (c.ι.app k) ≫ _ ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc]
        erw [(F.map f).naturality (c.ι.app k), Category.assoc]
        have hl := (h l).fac (t s l) k
        have hj := (h j).fac (t s j) k
        change (F.obj l).map (c.ι.app k) ≫ _ = (colimit.ι F l).app (D.obj k) ≫ s.ι.app k at hl
        change (F.obj j).map (c.ι.app k) ≫ _ = (colimit.ι F j).app (D.obj k) ≫ s.ι.app k at hj
        rw [hl, hj, ← Category.assoc]
        exact congrArg (· ≫ s.ι.app k) (NatTrans.congr_app (colimit.w F f) (D.obj k)) } }
  apply preservesColimit_of_preserves_colimit_cocone hc
  exact {
    desc := fun s ↦ (e c.pt).desc (b s)
    fac := by
      intro s k
      apply (e (D.obj k)).hom_ext
      intro j
      change (colimit.ι F j).app (D.obj k) ≫ (colimit F).map (c.ι.app k) ≫ _ =
        (colimit.ι F j).app (D.obj k) ≫ s.ι.app k
      rw [← Category.assoc, ← (colimit.ι F j).naturality, Category.assoc]
      have hh := (e c.pt).fac (b s) j
      change (colimit.ι F j).app c.pt ≫ _ = (h j).desc (t s j) at hh
      erw [hh]
      exact (h j).fac (t s j) k
    uniq := by
      intro s m hm
      apply (e c.pt).hom_ext
      intro j
      rw [(e c.pt).fac]
      apply (h j).hom_ext
      intro k
      change (F.obj j).map (c.ι.app k) ≫ (colimit.ι F j).app c.pt ≫ m =
        (F.obj j).map (c.ι.app k) ≫ (h j).desc (t s j)
      rw [← Category.assoc]
      erw [(colimit.ι F j).naturality (c.ι.app k), Category.assoc]
      have hk : (colimit F).map (c.ι.app k) ≫ m = s.ι.app k := hm k
      rw [hk]
      exact ((h j).fac (t s j) k).symm }

private theorem step_filtered (j : A ⟶ B) [IsFinitelyPresentable.{u} A] :
    PreservesFilteredColimitsOfSize.{u,u} (stepObj j) := by
  constructor
  intro K _ _
  letI : PreservesFilteredColimitsOfSize.{u,u} (coyoneda.obj (op A)) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp inferInstance
  apply colimit_preserves (span (stepMap j) (sigmaConstAdj A).counit)
  intro k
  rcases k with _ | (_ | _)
  · exact inferInstanceAs (PreservesColimitsOfShape K (coyoneda.obj (op A) ⋙ sigmaConst.{u}.obj A))
  · exact inferInstanceAs (PreservesColimitsOfShape K (coyoneda.obj (op A) ⋙ sigmaConst.{u}.obj B))
  · exact inferInstanceAs (PreservesColimitsOfShape K (𝟭 C))

variable {L R : ℕ → C} (i : ∀ n, L n ⟶ R n)

private noncomputable def replacementStage : ℕ → (C ⥤ C) :=
  Nat.rec (motive := fun _ ↦ C ⥤ C) (𝟭 C) (fun n D ↦ D ⋙ stepObj (i n.unpair.1))

private noncomputable def replacementEdge (n : ℕ) :
    replacementStage i n ⟶ replacementStage i (n+1) :=
  Functor.whiskerLeft _ (stepIn (i n.unpair.1))

private noncomputable def replacementTower : ℕ ⥤ C ⥤ C :=
  Functor.ofSequence (replacementEdge i)

private noncomputable def replacement : C ⥤ C := colimit (replacementTower i)

private noncomputable def replacementUnit : 𝟭 C ⟶ replacement i :=
  colimit.ι (replacementTower i) 0

private theorem replacement_filtered (hl : ∀ n, IsFinitelyPresentable.{u} (L n)) :
    PreservesFilteredColimitsOfSize.{u,u} (replacement i) := by
  constructor
  intro K _ _
  apply colimit_preserves (replacementTower i)
  intro n
  change PreservesColimitsOfShape K (replacementStage i n)
  induction n with
  | zero => exact inferInstanceAs (PreservesColimitsOfShape K (𝟭 C))
  | succ n ih =>
    letI := hl n.unpair.1
    letI := step_filtered (i n.unpair.1)
    change PreservesColimitsOfShape K (replacementStage i n ⋙ stepObj (i n.unpair.1))
    infer_instance

private theorem replacement_trivial [ModelCategory C] (hi : ∀ n, trivialCofibrations C (i n)) (X : C) :
    trivialCofibrations C ((replacementUnit i).app X) := by
  let G := (evaluation C C).obj X
  let F := replacementTower i ⋙ G
  let s := G.mapCocone (colimit.cocone (replacementTower i))
  have h : IsColimit s := isColimitOfPreserves G (colimit.isColimit (replacementTower i))
  let e : (trivialCofibrations C).TransfiniteCompositionOfShape ℕ ((replacementUnit i).app X) := {
    F := F
    isoBot := Iso.refl _
    isWellOrderContinuous := by
      constructor
      rintro (_ | n) hn
      · exact (hn.not_isMin (isMin_bot (α := ℕ))).elim
      · exact (Order.not_isSuccLimit_succ n hn).elim
    incl := s.ι
    isColimit := h
    fac := Category.id_comp _
    map_mem := by
      intro n hn
      change trivialCofibrations C (G.map ((Functor.ofSequence (replacementEdge i)).map
        (homOfLE (Nat.le_succ n))))
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact step_trivial _ (hi n.unpair.1) ((replacementStage i n).obj X) }
  rw [← fibrations_llp]
  have hle : trivialCofibrations C ≤ (fibrations C).llp := by rw [fibrations_llp]
  exact (fibrations C).llp.transfiniteCompositionsOfShape_le ℕ _ ⟨e.ofLE hle⟩

private theorem replacement_extends (hl : ∀ n, IsFinitelyPresentable.{u} (L n)) (X : C)
    (m : ℕ) (a : L m ⟶ (replacement i).obj X) :
    ∃ b : R m ⟶ (replacement i).obj X, i m ≫ b = a := by
  let G := (evaluation C C).obj X
  let F := replacementTower i ⋙ G
  let s := G.mapCocone (colimit.cocone (replacementTower i))
  have h : IsColimit s := isColimitOfPreserves G (colimit.isColimit (replacementTower i))
  letI := hl m
  letI : PreservesFilteredColimitsOfSize.{0,0} (coyoneda.obj (op (L m))) :=
    preservesFilteredColimitsOfSize_shrink.{0,u,0,u} (coyoneda.obj (op (L m)))
  letI : IsFinitelyPresentable.{0} (L m) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  obtain ⟨k, u, hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit h a
  let n := Nat.pair m k
  have he : n.unpair.1 = m := by simp [n]
  let v := u ≫ F.map (homOfLE (Nat.right_le_pair m k))
  have hv : v ≫ s.ι.app n = a := by
    unfold v
    rw [Category.assoc]
    exact (congrArg (u ≫ ·) (s.w (homOfLE (Nat.right_le_pair m k)))).trans hu
  have ex (l : ℕ) (t : L l ⟶ F.obj n) (e : n.unpair.1 = l) :
      ∃ b : R l ⟶ F.obj (n+1), i l ≫ b = t ≫ F.map (homOfLE (Nat.le_succ n)) := by
    subst l
    change ∃ b : _ ⟶ _, _ = t ≫ G.map ((Functor.ofSequence (replacementEdge i)).map
      (homOfLE (Nat.le_succ n)))
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact step_extends _ ((replacementStage i n).obj X) t
  obtain ⟨b, hb⟩ := ex m v he
  refine ⟨b ≫ s.ι.app (n+1), ?_⟩
  erw [← Category.assoc, hb, Category.assoc]
  exact (congrArg (v ≫ ·) (s.w (homOfLE (Nat.le_succ n)))).trans hv
end

private def elementaryDomain (a : (Σ n : ℕ, Fin (n + 2)) ⊕ (Σ n : ℕ, Fin (n + 3))) :
    Strat.{u} :=
  match a with
  | .inl ⟨n, k⟩ => (simplex (n+1) k).restrict (SSet.horn (n+1) k)
  | .inr ⟨n, k⟩ => prime (n+2) k

private theorem finitaryReplacement [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} Strat.{u}] :
    ∃ (R : Strat.{u} ⥤ Strat.{u}) (η : 𝟭 _ ⟶ R),
      PreservesFilteredColimitsOfSize.{u,u} R ∧
      (∀ X, trivialCofibrations Strat (η.app X)) ∧ ∀ X, IsFibrant (R.obj X) := by
  let E := (Σ n : ℕ, Fin (n + 2)) ⊕ (Σ n : ℕ, Fin (n + 3))
  haveI : Nonempty E := ⟨Sum.inl ⟨0, 0⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat E
  let A (n : ℕ) := elementaryDomain.{u} (g n)
  let d (n : ℕ) := MorphismProperty.factorizationData (trivialCofibrations Strat)
    (fibrations Strat) (terminal.from (A n))
  let i (n : ℕ) := (d n).i
  have hA (n : ℕ) : IsFinitelyPresentable.{u} (A n) := by
    haveI : (A n).X.Finite := by
      unfold A
      rcases g n with ⟨m, k⟩ | ⟨m, k⟩
      · exact inferInstanceAs (SSet.Finite (SSet.horn.{u} (m+1) k : SSet.{u}))
      · exact inferInstanceAs (SSet.Finite (Δ[m+2] : SSet.{u}))
    exact strat_finitelyPresentable _
  refine ⟨replacement i, replacementUnit i, replacement_filtered i hA,
    replacement_trivial i (fun n ↦ (d n).hi), ?_⟩
  intro X
  have ext (e : E) {B : Strat.{u}} (j : elementaryDomain e ⟶ B)
      (h : ∀ Y : Strat.{u}, Y.WeakComplicial → Y.extendsAlong j) :
      ((replacement i).obj X).extendsAlong j := by
    obtain ⟨n, rfl⟩ := hg e
    have hf : IsFibrant (d n).Z := by
      rw [isFibrant_iff]
      have eq : terminal.from (d n).Z = (d n).p := Subsingleton.elim _ _
      rw [eq]
      exact ⟨(d n).hp⟩
    intro a
    obtain ⟨t, ht⟩ := h _ ((hv.2 _).mp hf) (i n)
    obtain ⟨u, hu⟩ := replacement_extends i hA X n a
    exact ⟨t ≫ u, by rw [← Category.assoc, ht]; exact hu⟩
  apply (hv.2 _).mpr
  constructor
  · rintro (_ | n) hn k
    · omega
    exact ext (Sum.inl ⟨n,k⟩) (hornExtension (n+1) k) (fun _ h ↦ h.1 _ hn _)
  · rintro (_ | _ | n) hn k
    · omega
    · omega
    exact ext (Sum.inr ⟨n,k⟩) (thinnessExtension (n+2) k) (fun _ h ↦ h.2 _ hn _)

private def extensionTest {C : Type (u+1)} [Category.{u} C] {I : Type}
    {A B : I → C} (i : ∀ t, A t ⟶ B t) (Y : C) : Prop :=
  ∀ t (a : A t ⟶ Y), ∃ b : B t ⟶ Y, i t ≫ b = a

private noncomputable def cylinderTest [ModelCategory Strat.{u}] (a : ℕ ⊕ ℕ) :
    Arrow.mk (stratGeneratingMono.{u} a) ⟶ Arrow.mk (relStop (stratGeneratingMono a)) :=
  Arrow.homMk (stratGeneratingMono a) (relStart (stratGeneratingMono a))
    (rel_boundary _).symm

private theorem detectWeak [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} Strat.{u}] :
    ∃ (R : Strat.{u} ⥤ Strat.{u}), PreservesFilteredColimitsOfSize.{u,u} R ∧
      ∀ p : Arrow Strat.{u}, weakEquivalences Strat p.hom ↔
        extensionTest cylinderTest (R.mapArrow.obj p) := by
  obtain ⟨R, η, hR, ht, hf⟩ := finitaryReplacement hv
  refine ⟨R, hR, fun p ↦ ?_⟩
  have hw : weakEquivalences Strat p.hom ↔ weakEquivalences Strat (R.map p.hom) := by
    have e : p.hom ≫ η.app _ = η.app _ ≫ R.map p.hom := η.naturality p.hom
    constructor
    · intro h
      apply (weakEquivalences Strat).of_precomp _ _ (ht p.left).2
      rw [← e]
      exact (weakEquivalences Strat).comp_mem _ _ h (ht p.right).2
    · intro h
      apply (weakEquivalences Strat).of_postcomp _ _ (ht p.right).2
      rw [e]
      exact (weakEquivalences Strat).comp_mem _ _ (ht p.left).2 h
  haveI := hf p.left
  haveI := hf p.right
  rw [hw, stratWeakTests hv]
  constructor
  · intro h t s
    obtain ⟨l, k, hl, hk, he⟩ := h t s.left s.right (Arrow.w s)
    exact ⟨Arrow.homMk l k he.symm, Arrow.hom_ext _ _ hl hk⟩
  · intro h t a b e
    obtain ⟨s, hs⟩ := h t (Arrow.homMk a b e)
    exact ⟨s.left, s.right, congrArg Arrow.Hom.left hs,
      congrArg Arrow.Hom.right hs, (Arrow.w s).symm⟩

section
variable {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
  [Fact Cardinal.aleph0.{u}.IsRegular] [IsCardinalLocallyPresentable C Cardinal.aleph0.{u}]

private theorem smallStage (T : C ⥤ C) [PreservesFilteredColimitsOfSize.{u,u} T]
    (X A B : C) (f : A ⟶ B) (a : A ⟶ T.obj X) :
    ∃ (I : Type u) (P : I → C), ∀ (Y : C) (g : X ⟶ Y) (b : B ⟶ T.obj Y),
       f ≫ b = a ≫ T.map g →
       ∃ (i : I) (u : X ⟶ P i) (v : P i ⟶ Y) (w : B ⟶ T.obj (P i)),
        u ≫ v = g ∧ f ≫ w = a ≫ T.map u := by
  letI : IsLocallyPresentable.{u} C := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have pres (U : C) : ∃ κ : Cardinal.{u}, ∃ _ : Fact κ.IsRegular, IsCardinalPresentable U κ := by
    haveI : IsPresentable.{u} U := inferInstance
    exact Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (op U))
  obtain ⟨x, hx, px⟩ := pres X
  obtain ⟨y, hy, py⟩ := pres A
  obtain ⟨z, hz, pz⟩ := pres B
  let c := max (max x y) z
  let κ := Order.succ c
  haveI : Fact κ.IsRegular :=
    ⟨Cardinal.isRegular_succ (hx.out.aleph0_le.trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  have hx' : x ≤ κ := le_trans ((le_max_left _ y).trans (le_max_left _ z)) (Order.le_succ c)
  have hy' : y ≤ κ := le_trans ((le_max_right x _).trans (le_max_left _ z)) (Order.le_succ c)
  have hz' : z ≤ κ := le_trans (le_max_right (max x y) _) (Order.le_succ c)
  haveI : IsCardinalPresentable X κ := isCardinalPresentable_of_le _ hx'
  haveI : IsCardinalPresentable A κ := isCardinalPresentable_of_le _ hy'
  haveI : IsCardinalPresentable B κ := isCardinalPresentable_of_le _ hz'
  haveI : IsCardinalLocallyPresentable C κ :=
    IsCardinalLocallyPresentable.of_le C (hx.out.aleph0_le.trans hx')
  obtain ⟨P, hp, hp'⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  obtain ⟨D, hd, hd'⟩ := ObjectProperty.EssentiallySmall.exists_small P.isoClosure
  let I := Shrink.{u} (Subtype D)
  let Q (i : I) : C := ((equivShrink (Subtype D)).symm i).val
  refine ⟨I, Q, ?_⟩
  intro Y g b e
  obtain ⟨J, _, _, ⟨c⟩⟩ := hp'.exists_colimitsOfShape Y
  haveI : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ c.isColimit g
  let hs := isColimitOfPreserves T c.isColimit
  obtain ⟨k, v, hv⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hs b
  obtain ⟨l, p, q, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hs
    (f ≫ v) (a ≫ T.map u) (by
      change (f ≫ v) ≫ T.map _ = (a ≫ T.map u) ≫ T.map _
      erw [Category.assoc, hv, Category.assoc, ← Functor.map_comp, hu, e])
  have hD := ObjectProperty.le_isoClosure P _ (c.prop_diag_obj l)
  rw [hd'] at hD
  obtain ⟨Z, hZ, ⟨eZ⟩⟩ := hD
  let t := equivShrink.{u} (Subtype D) ⟨Z, hZ⟩
  have ht : Q t = Z := by simp [Q, t]
  let d : c.diag.obj l ≅ Q t := eZ ≪≫ eqToIso ht.symm
  refine ⟨t, u ≫ c.diag.map q ≫ d.hom, d.inv ≫ c.ι.app l,
    v ≫ T.map (c.diag.map p) ≫ T.map d.hom, ?_, ?_⟩
  · erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, c.ι.naturality]
    simpa using hu
  · change (f ≫ v) ≫ T.map (c.diag.map p) = (a ≫ T.map u) ≫ T.map (c.diag.map q) at h
    erw [← Category.assoc, ← Category.assoc, h, T.map_comp u, T.map_comp (c.diag.map q) d.hom]
    erw [Category.assoc, Category.assoc] <;> rfl

private theorem nextSmall (T : C ⥤ C) [PreservesFilteredColimitsOfSize.{u,u} T]
    {I : Type} {A B : I → C} (i : ∀ t, A t ⟶ B t) (X : C) :
    ∃ (J : Type u) (P : J → C), ∀ (Y : C) (g : X ⟶ Y), extensionTest i (T.obj Y) →
      ∃ (j : J) (u : X ⟶ P j) (v : P j ⟶ Y), u ≫ v = g ∧
        ∀ t (a : A t ⟶ T.obj X), ∃ b : B t ⟶ T.obj (P j), i t ≫ b = a ≫ T.map u := by
  let K := Σ t, A t ⟶ T.obj X
  let L : K → C := fun k ↦ A k.1
  let R : K → C := fun k ↦ B k.1
  let f : ∐ L ⟶ ∐ R := Limits.Sigma.map (f := L) (g := R) (fun k : K ↦ i k.1)
  let a : ∐ L ⟶ T.obj X := Limits.Sigma.desc (fun k : K ↦ k.2)
  obtain ⟨J, P, h⟩ := smallStage T _ _ _ f a
  refine ⟨J, P, ?_⟩
  intro Y g he
  choose b hb using fun k : K ↦ he k.1 (k.2 ≫ T.map g)
  have e : f ≫ Limits.Sigma.desc (f := R) b = a ≫ T.map g := by
    apply Limits.Sigma.hom_ext
    intro k
    simp only [f, a, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
    exact hb k
  obtain ⟨j, u, v, w, r, s⟩ := h Y g _ e
  refine ⟨j, u, v, r, fun t a' ↦ ⟨Limits.Sigma.ι R ⟨t,a'⟩ ≫ w, ?_⟩⟩
  have eq := congrArg (Limits.Sigma.ι L ⟨t,a'⟩ ≫ ·) s
  simp only [f, a, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc_assoc] at eq
  exact eq

private theorem solutionTower (T : C ⥤ C) [PreservesFilteredColimitsOfSize.{u,u} T]
    {I : Type} {A B : I → C} (i : ∀ t, A t ⟶ B t)
    (ha : ∀ t, IsFinitelyPresentable.{u} (A t)) :
    ∃ (J : Type u) (P : J → C), (∀ j, extensionTest i (T.obj (P j))) ∧
     ∀ Y : C, extensionTest i (T.obj Y) → ∀ t (s : A t ⟶ Y),
       ∃ (j : J) (u : A t ⟶ P j) (v : P j ⟶ Y), u ≫ v = s := by
  choose K P h using nextSmall T i
  let L : ℕ → Σ J : Type u, J → C :=
    Nat.rec (motive := fun _ ↦ Σ J : Type u, J → C)
      ⟨ULift.{u} I, fun t ↦ A t.down⟩
      (fun _ l ↦ ⟨Σ j, K (l.2 j), fun q ↦ P (l.2 q.1) q.2⟩)
  let Z := Σ w : ∀ n, (L n).1, ∀ n, (L n).2 (w n) ⟶ (L (n+1)).2 (w (n+1))
  let F (z : Z) := Functor.ofSequence z.2
  let Q (z : Z) := colimit (F z)
  let J := {z : Z // extensionTest i (T.obj (Q z))}
  refine ⟨J, fun z ↦ Q z.val, fun z ↦ z.property, ?_⟩
  intro Y hy t s
  let U (n : ℕ) := Σ k : (L n).1, (L n).2 k ⟶ Y
  let X (n : ℕ) (u : U n) := (L n).2 u.1
  have hs (n : ℕ) (u : U n) : ∃ (v : U (n+1)) (d : X n u ⟶ X (n+1) v),
      d ≫ v.2 = u.2 ∧ ∀ k (a : A k ⟶ T.obj (X n u)),
        ∃ b : B k ⟶ T.obj (X (n+1) v), i k ≫ b = a ≫ T.map d := by
    obtain ⟨j, d, e, hd⟩ := h _ Y u.2 hy
    exact ⟨⟨⟨u.1, j⟩, e⟩, d, hd⟩
  choose succ edge hc using hs
  let w : ∀ n, U n := Nat.rec (motive := U) ⟨⟨t⟩, s⟩ succ
  let z : Z := ⟨fun n ↦ (w n).1, fun n ↦ edge n (w n)⟩
  have hz : extensionTest i (T.obj (Q z)) := by
    intro k a
    letI := ha k
    letI : PreservesFilteredColimitsOfSize.{0,0} (coyoneda.obj (op (A k))) :=
      preservesFilteredColimitsOfSize_shrink.{0,u,0,u} (coyoneda.obj (op (A k)))
    letI : IsFinitelyPresentable.{0} (A k) :=
      isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr inferInstance
    letI := preservesFilteredColimitsOfSize_shrink.{0,u,0,u} T
    let c := T.mapCocone (colimit.cocone (F z))
    have hf : IsColimit c := isColimitOfPreserves T (colimit.isColimit (F z))
    obtain ⟨n, x, hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hf a
    obtain ⟨b, hb⟩ := (hc n (w n)).2 k x
    refine ⟨b ≫ c.ι.app (n+1), ?_⟩
    have ee : T.map (edge n (w n)) ≫ c.ι.app (n+1) = c.ι.app n := by
      have e := c.w (homOfLE (Nat.le_succ n))
      dsimp only [Functor.comp_map, F] at e
      rw [Functor.ofSequence_map_homOfLE_succ] at e
      exact e
    erw [← Category.assoc, hb, Category.assoc, ee]
    exact hx
  let c : Cocone (F z) := {
    pt := Y
    ι := NatTrans.ofSequence (fun n ↦ (w n).2) (by
      intro n
      dsimp only [F]
      erw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, Category.comp_id]
      exact (hc n (w n)).1) }
  exact ⟨⟨z,hz⟩, colimit.ι (F z) 0, colimit.desc (F z) c, colimit.ι_desc c 0⟩

end

section
variable {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]

private theorem finiteArrow (p : Arrow C) [IsFinitelyPresentable.{u} p.left]
    [IsFinitelyPresentable.{u} p.right] : IsFinitelyPresentable.{u} p := by
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  constructor
  intro F
  let s := colimit.cocone F
  let h := colimit.isColimit F
  let l := Arrow.leftFunc.mapCocone s
  let r := Arrow.rightFunc.mapCocone s
  have hl : IsColimit l := isColimitOfPreserves Arrow.leftFunc h
  have hr : IsColimit r := isColimitOfPreserves Arrow.rightFunc h
  apply preservesColimit_of_preserves_colimit_cocone h
  apply Types.FilteredColimit.isColimitOf
  · intro g
    change p ⟶ s.pt at g
    obtain ⟨i, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hl g.left
    obtain ⟨j, b, hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hr g.right
    change p.left ⟶ (F.obj i).left at a
    change p.right ⟶ (F.obj j).right at b
    change a ≫ (s.ι.app i).left = g.left at ha
    change b ≫ (s.ι.app j).right = g.right at hb
    obtain ⟨k,u,v,e⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hr (i := i) (j := j)
      (a ≫ (F.obj i).hom) (p.hom ≫ b) (by
        change _ ≫ (s.ι.app i).right = _ ≫ (s.ι.app j).right
        erw [Category.assoc, ← Arrow.w, ← Category.assoc, ha, Arrow.w, Category.assoc, hb])
    change (a ≫ (F.obj i).hom) ≫ (F.map u).right = (p.hom ≫ b) ≫ (F.map v).right at e
    have he : (a ≫ (F.map u).left) ≫ (F.obj k).hom = p.hom ≫ b ≫ (F.map v).right := by
      erw [Category.assoc, Arrow.w, ← Category.assoc, e, Category.assoc]
    refine ⟨k, Arrow.homMk _ _ he, ?_⟩
    change g = (Arrow.homMk _ _ he : p ⟶ F.obj k) ≫ s.ι.app k
    apply Arrow.hom_ext
    · change g.left = (a ≫ (F.map u).left) ≫ (s.ι.app k).left
      erw [Category.assoc, ← Arrow.comp_left, s.w, ha]
    · change g.right = (b ≫ (F.map v).right) ≫ (s.ι.app k).right
      erw [Category.assoc, ← Arrow.comp_right, s.w, hb]
  · intro i j f g hfg
    change p ⟶ F.obj i at f
    change p ⟶ F.obj j at g
    change f ≫ s.ι.app i = g ≫ s.ι.app j at hfg
    obtain ⟨k,u,v,he⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hl (i := i) (j := j)
      f.left g.left (congrArg Arrow.Hom.left hfg)
    let a := f ≫ F.map u
    let b := g ≫ F.map v
    have h' : a ≫ s.ι.app k = b ≫ s.ι.app k := by
      unfold a b
      erw [Category.assoc, Category.assoc, s.w, s.w, hfg]
    obtain ⟨m,x,y,eq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hr (i := k) (j := k)
      a.right b.right (congrArg Arrow.Hom.right h')
    let t := IsFiltered.coeqHom x y
    have ht : x ≫ t = y ≫ t := IsFiltered.coeq_condition x y
    refine ⟨_, u ≫ x ≫ t, v ≫ y ≫ t, ?_⟩
    change f ≫ F.map _ = g ≫ F.map _
    erw [F.map_comp u, F.map_comp v, ← Category.assoc, ← Category.assoc]
    change a ≫ F.map (x ≫ t) = b ≫ F.map (y ≫ t)
    apply Arrow.hom_ext
    · erw [Arrow.comp_left, Arrow.comp_left, ht]
      exact congrArg (· ≫ (F.map (y ≫ t)).left) (show a.left = b.left from he)
    · erw [F.map_comp, F.map_comp, ← Category.assoc, ← Category.assoc,
        Arrow.comp_right, Arrow.comp_right]
      exact congrArg (· ≫ (F.map t).right) (show (a ≫ F.map x).right = (b ≫ F.map y).right from eq)

private theorem arrow_filtered (R : C ⥤ C) [PreservesFilteredColimitsOfSize.{u,u} R] :
    PreservesFilteredColimitsOfSize.{u,u} R.mapArrow := by
  constructor
  intro J _ _
  constructor
  intro F
  let c := colimit.cocone F
  let hc := colimit.isColimit F
  let s := R.mapArrow.mapCocone c
  have hl : IsColimit (Arrow.leftFunc.mapCocone s) :=
    isColimitOfPreserves R (isColimitOfPreserves Arrow.leftFunc hc)
  have hr : IsColimit (Arrow.rightFunc.mapCocone s) :=
    isColimitOfPreserves R (isColimitOfPreserves Arrow.rightFunc hc)
  apply preservesColimit_of_preserves_colimit_cocone hc
  change IsColimit s
  let a (t : Cocone (F ⋙ R.mapArrow)) := hl.desc (Arrow.leftFunc.mapCocone t)
  let b (t : Cocone (F ⋙ R.mapArrow)) := hr.desc (Arrow.rightFunc.mapCocone t)
  have ha (t : Cocone (F ⋙ R.mapArrow)) (j : J) :
      (s.ι.app j).left ≫ a t = (t.ι.app j).left :=
    hl.fac (Arrow.leftFunc.mapCocone t) j
  have hb (t : Cocone (F ⋙ R.mapArrow)) (j : J) :
      (s.ι.app j).right ≫ b t = (t.ι.app j).right :=
    hr.fac (Arrow.rightFunc.mapCocone t) j
  have he (t : Cocone (F ⋙ R.mapArrow)) : a t ≫ t.pt.hom = s.pt.hom ≫ b t := by
    apply hl.hom_ext
    intro j
    change (s.ι.app j).left ≫ a t ≫ t.pt.hom = (s.ι.app j).left ≫ s.pt.hom ≫ b t
    erw [← Category.assoc, ha, Arrow.w, ← Category.assoc, Arrow.w, Category.assoc, hb]
    rfl
  refine { desc := fun t ↦ Arrow.homMk (a t) (b t) (he t)
           fac := fun t j ↦ Arrow.hom_ext _ _ (ha t j) (hb t j)
           uniq := ?_ }
  intro t m hm
  apply Arrow.hom_ext
  · apply hl.hom_ext
    intro j
    exact (congrArg Arrow.Hom.left (hm j)).trans (ha t j).symm
  · apply hr.hom_ext
    intro j
    exact (congrArg Arrow.Hom.right (hm j)).trans (hb t j).symm

private theorem finiteInitial : IsFinitelyPresentable.{u} (⊥_ C) := by
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  constructor
  intro F
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
  apply Types.FilteredColimit.isColimitOf
  · intro g
    obtain ⟨i⟩ := (IsFiltered.nonempty : Nonempty J)
    exact ⟨i, initial.to _, Subsingleton.elim (α := (⊥_ C) ⟶ colimit F) _ _⟩
  · intro i j f g e
    exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j,
      Subsingleton.elim (α := (⊥_ C) ⟶ F.obj (IsFiltered.max i j)) _ _⟩

end

private theorem genFinite (a : ℕ ⊕ ℕ) :
    IsFinitelyPresentable.{u} (stratGeneratingMonoTarget.{u} a) := by
  haveI : (stratGeneratingMonoTarget.{u} a).X.Finite := by
    cases a with
    | inl n => exact inferInstanceAs (SSet.Finite (Δ[n] : SSet.{u}))
    | inr n => exact inferInstanceAs (SSet.Finite (Δ[n+1] : SSet.{u}))
  exact strat_finitelyPresentable _

private theorem coverIso {A B : Strat.{u}} (m : A ⟶ B) [Mono m]
    (h : ∀ t (f : stratGeneratingMonoTarget t ⟶ B), ∃ g, g ≫ m = f) : IsIso m := by
  have hl : ∀ t, HasLiftingProperty (stratGeneratingMono t) m := by
    intro t
    constructor
    intro u v sq
    obtain ⟨l, e⟩ := h t v
    refine CommSq.HasLift.mk' ⟨l, (cancel_mono m).mp ?_, e⟩
    rw [Category.assoc, e, sq.w]
  haveI := (stratGeneratingMono_lifts_iff m).mp hl _ _ m inferInstance
  have s : CommSq (𝟙 _) m m (𝟙 _) := ⟨by simp⟩
  exact ⟨s.lift, s.fac_left, s.fac_right⟩

private theorem arrowLocallyPresentable [HasColimitsOfSize.{u,u} Strat.{u}]
    [Fact Cardinal.aleph0.{u}.IsRegular] :
    IsCardinalLocallyPresentable (Arrow Strat.{u}) Cardinal.aleph0.{u} := by
  let G : (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) → Arrow Strat.{u} :=
    Sum.elim (fun t ↦ Arrow.mk (𝟙 (stratGeneratingMonoTarget t)))
      (fun t ↦ Arrow.mk (initial.to (stratGeneratingMonoTarget t)))
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj G, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro X Y f g h
    have ext {A B : Strat.{u}} (p q : A ⟶ B)
        (he : ∀ t (v : stratGeneratingMonoTarget t ⟶ A), v ≫ p = v ≫ q) : p = q := by
      apply strat_hom_ext
      ext d : 1
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨⟨n⟩⟩ := d
      let φ : (Δ[n] : SSet.{u}) ⟶ A.X := SSet.yonedaEquiv.symm x
      have e := congrArg Subtype.val (he (Sum.inl n) (fromMinimallyMarked φ))
      change φ ≫ p.val = φ ≫ q.val at e
      unfold φ at e
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at e
      exact SSet.yonedaEquiv.symm.injective e
    apply Arrow.hom_ext
    · apply ext
      intro t v
      let a : G (Sum.inl t) ⟶ X := Arrow.homMk v (v ≫ X.hom) (Category.id_comp _).symm
      exact congrArg Arrow.Hom.left (h _ (ObjectProperty.ofObj.mk (Sum.inl t)) a)
    · apply ext
      intro t v
      let a : G (Sum.inr t) ⟶ X := Arrow.homMk (initial.to _) v
        (Subsingleton.elim (α := (⊥_ Strat) ⟶ X.right) _ _)
      exact congrArg Arrow.Hom.right (h _ (ObjectProperty.ofObj.mk (Sum.inr t)) a)
  · intro X S h
    haveI : IsIso S.arrow.left := by
      apply coverIso
      intro t v
      let a : G (Sum.inl t) ⟶ X := Arrow.homMk v (v ≫ X.hom) (Category.id_comp _).symm
      have hf := h _ (ObjectProperty.ofObj.mk (Sum.inl t)) a
      exact ⟨(S.factorThru a hf).left, congrArg Arrow.Hom.left (S.factorThru_arrow a hf)⟩
    haveI : Mono S.arrow.right := by
      constructor
      intro Z f g e
      let a : Arrow.mk (initial.to Z) ⟶ (S : Arrow Strat.{u}) :=
        Arrow.homMk (initial.to _) f (initialIsInitial.hom_ext _ _)
      let b : Arrow.mk (initial.to Z) ⟶ (S : Arrow Strat.{u}) :=
        Arrow.homMk (initial.to _) g (initialIsInitial.hom_ext _ _)
      have eq : a ≫ S.arrow = b ≫ S.arrow := Arrow.hom_ext _ _ rfl e
      exact congrArg Arrow.Hom.right ((cancel_mono S.arrow).mp eq)
    haveI : IsIso S.arrow.right := by
      apply coverIso
      intro t v
      let a : G (Sum.inr t) ⟶ X := Arrow.homMk (initial.to _) v
        (Subsingleton.elim (α := (⊥_ Strat) ⟶ X.right) _ _)
      have hf := h _ (ObjectProperty.ofObj.mk (Sum.inr t)) a
      exact ⟨(S.factorThru a hf).right, congrArg Arrow.Hom.right (S.factorThru_arrow a hf)⟩
    let e : (S : Arrow Strat.{u}) ≅ X :=
      Arrow.isoMk (asIso S.arrow.left) (asIso S.arrow.right) (Arrow.w S.arrow)
    have he : S.arrow = e.hom := Arrow.hom_ext _ _ rfl rfl
    haveI : IsIso S.arrow := by rw [he]; infer_instance
    exact Subobject.eq_top_of_isIso_arrow S
  · rintro _ ⟨t | t⟩
    · rw [isCardinalPresentable_iff]
      exact @finiteArrow _ _ _ (G (Sum.inl t)) (genFinite t) (genFinite t)
    · rw [isCardinalPresentable_iff]
      exact @finiteArrow _ _ _ (G (Sum.inr t)) finiteInitial (genFinite t)

private theorem solutionsForWeak [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} Strat.{u}] [Fact Cardinal.aleph0.{u}.IsRegular] :
    weakSolutionSet.{u} := by
  obtain ⟨R,hR,h⟩ := detectWeak hv
  haveI : PreservesFilteredColimitsOfSize.{u,u} R.mapArrow := arrow_filtered R
  haveI : IsCardinalLocallyPresentable (Arrow Strat.{u}) Cardinal.aleph0.{u} :=
    arrowLocallyPresentable
  have ha (a : ℕ ⊕ ℕ) : IsFinitelyPresentable.{u} (Arrow.mk (stratGeneratingMono.{u} a)) := by
    haveI : (minimallyMarked (stratGeneratingMonoSource.{u} a)).X.Finite := by
      cases a with
      | inl n => exact inferInstanceAs (SSet.Finite (∂Δ[n] : SSet.{u}))
      | inr n => exact inferInstanceAs (SSet.Finite (Δ[n+1] : SSet.{u}))
    have hl : IsFinitelyPresentable.{u} (minimallyMarked (stratGeneratingMonoSource.{u} a)) :=
      strat_finitelyPresentable _
    exact @finiteArrow _ _ _ (Arrow.mk (stratGeneratingMono a)) hl (genFinite a)
  obtain ⟨J,P,hp,hq⟩ := solutionTower R.mapArrow cylinderTest ha
  exact ⟨J, P, fun j ↦ (h _).mpr (hp j), fun p w ↦ hq p ((h _).mp w)⟩

/- To prove the pushout weak, one can instead extend maps into weak
complicial sets, first over the pushout, then over the relative cylinder.
The second extension lets us lift a homotopy while fixing the source. -/

private theorem weak_of_two_extensions [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {A B : Strat.{u}} (j : A ⟶ B) (hm : Mono j)
    (h : ∀ Z : Strat.{u}, Z.WeakComplicial → Z.extendsAlong j)
    (hh : ∀ Z : Strat.{u}, Z.WeakComplicial →
      Z.extendsAlong (relCylinder j).i) : weakEquivalences Strat j := by
  have hc : cofibrations Strat j := by rw [hv.1]; exact hm
  let e := MorphismProperty.factorizationData (trivialCofibrations Strat)
    (fibrations Strat) (terminal.from B)
  haveI : IsFibrant e.Z := by
    rw [isFibrant_iff]
    have eq : terminal.from e.Z = e.p := Subsingleton.elim _ _
    rw [eq]
    exact ⟨e.hp⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations Strat)
    (fibrations Strat) (j ≫ e.i)
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : IsFibrant d.Z := isFibrant_of_fibration d.p
  obtain ⟨k, hk⟩ := h _ ((hv.2 _).mp inferInstance) d.i
  have eq : j ≫ k ≫ d.p = j ≫ e.i := by rw [← Category.assoc, hk, d.fac]
  obtain ⟨u, hu⟩ := hh _ ((hv.2 _).mp inferInstance) (pushout.desc _ _ eq)
  have hp : (trivialCofibrations Strat).rlp d.p := by rw [trivialCofibrations_rlp]; exact d.hp
  letI := hp _ (rel_start_trivial hc)
  letI := hp _ e.hi
  have s : CommSq k (relStart j) d.p u := by
    constructor
    unfold relStart
    rw [Category.assoc, hu, pushout.inl_desc]
  let l := relStop j ≫ s.lift
  have hl : j ≫ l = d.i := by
    unfold l
    rw [← Category.assoc, ← rel_boundary, Category.assoc, s.fac_left, hk]
  have t : CommSq l e.i d.p (𝟙 _) := by
    constructor
    unfold l relStop
    rw [Category.assoc, s.fac_right, Category.assoc, hu, pushout.inr_desc, Category.comp_id]
  have r : RetractArrow (j ≫ e.i) d.i := {
    i := Arrow.homMk (𝟙 _) t.lift (by
      change 𝟙 _ ≫ d.i = (j ≫ e.i) ≫ t.lift
      rw [Category.id_comp, Category.assoc, t.fac_left, hl])
    r := Arrow.homMk (𝟙 _) d.p (by
      change 𝟙 _ ≫ j ≫ e.i = d.i ≫ d.p
      rw [Category.id_comp, d.fac])
    retract := Arrow.hom_ext _ _ (Category.id_comp _) t.fac_right }
  exact (weakEquivalences Strat).of_postcomp j e.i e.hi.2
    (MorphismProperty.of_retract r d.hi.2)


private theorem pushout_cover {A B C P : Type u} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (h : IsPushout i j l r) (x : P) :
    (∃ y, l y = x) ∨ (∃ y, r y = x) := by
  classical
  let f : P ⟶ ULift.{u} Bool := ↾fun y ↦ ULift.up (decide (y = x))
  let g : P ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
  by_contra! hn
  have e : f = g := by
    apply h.hom_ext
    · apply ConcreteCategory.hom_ext
      intro y
      exact congrArg ULift.up (decide_eq_false (hn.1 y))
    · apply ConcreteCategory.hom_ext
      intro y
      exact congrArg ULift.up (decide_eq_false (hn.2 y))
  have he := congrArg (fun k : P ⟶ ULift.{u} Bool ↦ (k x).down) e
  change decide (x = x) = false at he
  simp at he

private theorem union_mono {A B C P Z : Strat.{u}} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (h : IsPushout i j l r)
    (u : B ⟶ Z) (v : C ⟶ Z) (w : i ≫ u = j ≫ v)
    (hu : Mono u) (hv : Mono v)
    (hm : ∀ d (x : B.X.obj d) (y : C.X.obj d), u.val.app d x = v.val.app d y →
      ∃ a, i.val.app d a = x ∧ j.val.app d a = y) :
    Mono (h.desc u v w) := by
  apply (stratMono_iff_componentMono _).mpr
  intro d
  apply (mono_iff_injective _).mpr
  letI := underlyingStrat_preservesColimits.{u}
  let E := underlyingStrat ⋙ (evaluation _ _).obj d
  have cover (x : P.X.obj d) : (∃ y, l.val.app d y = x) ∨ (∃ y, r.val.app d y = x) :=
    pushout_cover (h.map E) x
  have il := (mono_iff_injective _).mp ((stratMono_iff_componentMono u).mp hu d)
  have ir := (mono_iff_injective _).mp ((stratMono_iff_componentMono v).mp hv d)
  have hl (x : B.X.obj d) : (h.desc u v w).val.app d (l.val.app d x) = u.val.app d x :=
    strat_apply (h.inl_desc _ _ _) d x
  have hr (x : C.X.obj d) : (h.desc u v w).val.app d (r.val.app d x) = v.val.app d x :=
    strat_apply (h.inr_desc _ _ _) d x
  have mix (x : B.X.obj d) (y : C.X.obj d) (e : u.val.app d x = v.val.app d y) :
      l.val.app d x = r.val.app d y := by
    obtain ⟨a, rfl, rfl⟩ := hm d x y e
    exact strat_apply h.w d a
  intro x y eq
  rcases cover x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases cover y with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> simp only [hl,hr] at eq
  · exact congrArg (l.val.app d) (il eq)
  · exact mix x y eq
  · exact (mix y x eq.symm).symm
  · exact congrArg (r.val.app d) (ir eq)

private abbrev Ends := ULift.{u} Bool

private structure TestInterval where
  I : Strat.{u}
  atEnd : Ends.{u} → (point ⟶ I)
  distinct (d : SimplexCategoryᵒᵖ) :
    Function.Injective (fun b ↦ (atEnd b).val.app d PUnit.unit)
  injective {A B : Strat.{u}} (i : A ⟶ B) : Mono i → I.extendsAlong i

private theorem interval_exists [V : ModelCategory Strat.{u}] (hv : IsVerity V) :
    Nonempty TestInterval.{u} := by
  let D (_ : Ends.{u}) := point.{u}
  let t := pointIsTerminal.from (stratSum D)
  let d := MorphismProperty.factorizationData (cofibrations Strat) (trivialFibrations Strat) t
  have hi : Mono d.i := by
    have step {U W : Strat.{u}} (f : U ⟶ W) : cofibrations Strat f → Mono f := by
      rw [hv.1]
      exact id
    exact step _ d.hi
  refine ⟨⟨d.Z, fun b ↦ stratSumInclusion D b ≫ d.i, ?_, ?_⟩⟩
  · intro e b c he
    have inj := (mono_iff_injective _).mp ((stratMono_iff_componentMono _).mp hi e)
    have e' : (⟨b, PUnit.unit⟩ : (j : Ends.{u}) × (D j).X.obj e) = ⟨c,PUnit.unit⟩ := inj he
    exact congrArg Sigma.fst e'
  · intro A B i hm f
    have hp : (cofibrations Strat).rlp d.p := by rw [cofibrations_rlp]; exact d.hp
    have hc : cofibrations Strat i := by rw [hv.1]; exact hm
    letI := hp i hc
    have s : CommSq f i d.p (pointIsTerminal.from B) := ⟨pointIsTerminal.hom_ext _ _⟩
    exact ⟨s.lift, s.fac_left⟩

namespace TestInterval
variable (K : TestInterval.{u}) {A B : Strat.{u}}

private def time (b : Ends.{u}) (d : SimplexCategoryᵒᵖ) : K.I.X.obj d :=
  (K.atEnd b).val.app d PUnit.unit

private def proj (A : Strat.{u}) : Strat.product A K.I ⟶ A :=
  ⟨CartesianMonoidalCategory.fst _ _, fun _ _ h ↦ h.1⟩

private def side (A : Strat.{u}) (b : Ends.{u}) : A ⟶ Strat.product A K.I :=
  ⟨CartesianMonoidalCategory.lift (𝟙 A.X) ((pointIsTerminal.from A ≫ K.atEnd b).val),
    fun n _ h ↦ ⟨h, (pointIsTerminal.from A ≫ K.atEnd b).property n h⟩⟩

private def along (i : A ⟶ B) : Strat.product A K.I ⟶ Strat.product B K.I :=
  ⟨CartesianMonoidalCategory.lift ((K.proj A).val ≫ i.val)
    (CartesianMonoidalCategory.snd _ _), fun n _ h ↦ ⟨i.property n h.1,h.2⟩⟩

private theorem proj_weak [V : ModelCategory Strat.{u}] (hv : IsVerity V) (A : Strat.{u}) :
    weakEquivalences Strat (K.proj A) := by
  suffices ht : trivialFibrations Strat (K.proj A) from ht.2
  rw [← cofibrations_rlp, hv.1]
  intro X Y i hi
  constructor
  intro f g sq
  let p : Strat.product A K.I ⟶ K.I := ⟨CartesianMonoidalCategory.snd _ _, fun _ _ h ↦ h.2⟩
  obtain ⟨t, ht⟩ := K.injective i hi (f ≫ p)
  let l : Y ⟶ Strat.product A K.I :=
    ⟨CartesianMonoidalCategory.lift g.val t.val, fun n _ h ↦ ⟨g.property n h, t.property n h⟩⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, strat_ext (fun _ _ ↦ rfl)⟩
  apply strat_ext
  intro d x
  exact Prod.ext (strat_apply sq.w.symm d x) (strat_apply ht d x)
end TestInterval


namespace TestInterval
variable (K : TestInterval.{u}) {A B Z : Strat.{u}}

private def ends (A : Strat.{u}) :
    stratSum (fun _ : Ends.{u} ↦ A) ⟶ Strat.product A K.I :=
  stratSumDesc (K.side A)

private theorem ends_mono (A : Strat.{u}) : Mono (K.ends A) := by
  apply (stratMono_iff_componentMono _).mpr
  intro d
  apply (mono_iff_injective _).mpr
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  change (x,K.time b d) = (y,K.time c d) at h
  have e : b = c := K.distinct d (congrArg Prod.snd h)
  subst c
  exact congrArg (Sigma.mk b) (congrArg Prod.fst h)

private theorem along_mono (i : A ⟶ B) (hi : Mono i) : Mono (K.along i) := by
  apply (stratMono_iff_componentMono _).mpr
  intro d
  apply (mono_iff_injective _).mpr
  rintro ⟨x,t⟩ ⟨y,s⟩ he
  have il := (mono_iff_injective _).mp ((stratMono_iff_componentMono i).mp hi d)
  have h := congrArg Prod.snd he
  exact Prod.ext (il (congrArg Prod.fst he)) h

private theorem homotopy [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    (i : A ⟶ B) (hi : trivialCofibrations Strat i)
    [IsFibrant Z] (f : Ends.{u} → (B ⟶ Z)) (g : A ⟶ Z) (hf : ∀ b, i ≫ f b = g) :
    ∃ H : Strat.product B K.I ⟶ Z, (∀ b, K.side B b ≫ H = f b) ∧
      K.along i ≫ H = K.proj A ≫ g := by
  let j := stratSumMap (fun _ : Ends.{u} ↦ i)
  have hj : trivialCofibrations Strat j := by
    have hi' : (fibrations Strat).llp i := by rw [fibrations_llp]; exact hi
    rw [← fibrations_llp]
    intro X Y p hp
    exact sum_hasLift _ _ (fun _ ↦ hi' p hp)
  have hm : Mono i := by
    have h : cofibrations Strat i := hi.1
    rw [hv.1] at h
    exact h
  have w : j ≫ K.ends B = K.ends A ≫ K.along i := strat_ext (by
    rintro d ⟨b,x⟩
    rfl)
  let sq := IsPushout.of_hasPushout j (K.ends A)
  let m := sq.desc (K.ends B) (K.along i) w
  have hmono : Mono m := by
    apply union_mono sq _ _ _ (K.ends_mono B) (K.along_mono i hm)
    rintro d ⟨b,x⟩ ⟨a,t⟩ he
    refine ⟨⟨b,a⟩, congrArg (Sigma.mk b) (congrArg Prod.fst he.symm), ?_⟩
    have h := congrArg Prod.snd he
    exact Prod.ext rfl h
  have ht : trivialCofibrations Strat m := by
    refine ⟨?_, ?_⟩
    · change cofibrations Strat m
      rw [hv.1]
      exact hmono
    · apply (weakEquivalences Strat).of_postcomp _ _ (K.proj_weak hv B)
      apply (weakEquivalences Strat).of_precomp (pushout.inr j (K.ends A)) _
        ((trivialCofibrations Strat).pushout_inr _ _ hj).2
      have h : pushout.inr j (K.ends A) ≫ m = K.along i := sq.inr_desc _ _ _
      have e : K.along i ≫ K.proj B = K.proj A ≫ i := strat_ext (fun _ _ ↦ rfl)
      rw [← Category.assoc, h, e]
      exact (weakEquivalences Strat).comp_mem _ _ (K.proj_weak hv A) hi.2
  have e : j ≫ stratSumDesc f = K.ends A ≫ K.proj A ≫ g := by
    apply strat_ext
    rintro d ⟨b,x⟩
    exact strat_apply (hf b) d x
  obtain ⟨H, hH⟩ := extend_fibrant ht (sq.desc _ _ e)
  refine ⟨H, ?_, ?_⟩
  · have l : pushout.inl j (K.ends A) ≫ m = K.ends B := sq.inl_desc _ _ _
    have hl : K.ends B ≫ H = stratSumDesc f := by
      rw [← l, Category.assoc, hH]
      exact sq.inl_desc _ _ _
    intro b
    exact strat_ext (fun d x ↦ strat_apply hl d ⟨b,x⟩)
  · have r : pushout.inr j (K.ends A) ≫ m = K.along i := sq.inr_desc _ _ _
    rw [← r, Category.assoc, hH]
    exact sq.inr_desc _ _ _

private theorem weak_of_homotopy [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    (H : Strat.product A K.I ⟶ B) (b c : Ends.{u})
    (hb : weakEquivalences Strat (K.side A b ≫ H)) :
    weakEquivalences Strat (K.side A c ≫ H) := by
  have hw (t : Ends.{u}) : weakEquivalences Strat (K.side A t) := by
    apply (weakEquivalences Strat).of_postcomp _ _ (K.proj_weak hv A)
    have e : K.side A t ≫ K.proj A = 𝟙 A := strat_ext (fun _ _ ↦ rfl)
    rw [e]
    exact (weakEquivalences Strat).id_mem _
  exact (weakEquivalences Strat).comp_mem _ _ (hw c)
    ((weakEquivalences Strat).of_precomp _ _ (hw b) hb)
end TestInterval


namespace TestInterval

variable (K : TestInterval.{u}) (Y : StratCommMon.{u})

private def pathSections (d : SimplexCategoryᵒᵖ) :
    Submonoid (∀ e : SimplexCategoryᵒᵖ, (d ⟶ e) → K.I.X.obj e → Y.monoids.obj e) where
  carrier := {s | (∀ e m (f : d ⟶ e) (g : e ⟶ m) t,
      s m (f ≫ g) (K.I.X.map g t) = Y.monoids.map g (s e f t)) ∧
    ∀ n m : ℕ, m < n → ∀ (f : d ⟶ op ⦋m⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) t,
      t ∈ K.I.thin n → s _ (f ≫ g.op) t ∈ Y.marking.thin n}
  one_mem' := by
    constructor
    · intro e m f g t
      exact (map_one (CommMonCat.Hom.hom (Y.monoids.map g))).symm
    · intro n m h f g t _
      exact unit_thin Y (Nat.zero_lt_of_lt h)
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro e m f g t
      change a m (f ≫ g) _ * b m (f ≫ g) _ = Y.monoids.map g (a e f t * b e f t)
      rw [ha.1 e m f g t, hb.1 e m f g t, map_mul]
    · intro n m h f g t ht
      exact Y.mul_thin n (ha.2 n m h f g t ht) (hb.2 n m h f g t ht)

private def pathMap {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) :
    K.pathSections Y d →* K.pathSections Y e where
  toFun s := ⟨fun m g t ↦ s.val m (f ≫ g) t, by
    constructor
    · intro a b g h t
      dsimp only
      rw [← Category.assoc]
      exact s.property.1 _ _ _ _ _
    · intro n m hn g h t ht
      dsimp only
      rw [← Category.assoc]
      exact s.property.2 n m hn _ h t ht⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def pathSimplicial : SimplicialObject CommMonCat.{u} where
  obj d := CommMonCat.of (K.pathSections Y d)
  map f := CommMonCat.ofHom (K.pathMap Y f)
  map_id d := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    apply Subtype.ext
    funext e f t
    change s.val e (𝟙 d ≫ f) t = s.val e f t
    rw [Category.id_comp]
  map_comp f g := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    apply Subtype.ext
    funext e h t
    change s.val e ((f ≫ g) ≫ h) t = s.val e (f ≫ g ≫ h) t
    rw [Category.assoc]

private def paths : StratCommMon.{u} where
  monoids := K.pathSimplicial Y
  marking := {
    thin := fun n ↦ fun s : K.pathSections Y (op ⦋n⦌) ↦ 0 < n ∧
      ∀ t ∈ K.I.thin n, s.val _ (𝟙 _) t ∈ Y.marking.thin n
    vertices_unmarked := Set.eq_empty_of_forall_notMem (fun _ h ↦ (Nat.lt_irrefl 0) h.1)
    degenerate_thin := by
      rintro n _ ⟨m,hm,g,s,rfl⟩
      refine ⟨Nat.zero_lt_of_lt hm, ?_⟩
      intro t ht
      change s.val _ (g.op ≫ 𝟙 _) t ∈ Y.marking.thin n
      rw [Category.comp_id, ← Category.id_comp g.op]
      exact s.property.2 n m hm _ g t ht }
  mul_thin := by
    intro n a b ha hb
    exact ⟨ha.1, fun t h ↦ Y.mul_thin n (ha.2 t h) (hb.2 t h)⟩

private def pathEval : Strat.product (forgetMonoid.obj (K.paths Y)) K.I ⟶ forgetMonoid.obj Y :=
  ⟨{
    app d := ↾fun x ↦ x.1.val d (𝟙 _) x.2
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      rintro ⟨s,t⟩
      change s.val e (f ≫ 𝟙 e) (K.I.X.map f t) = Y.monoids.map f (s.val d (𝟙 d) t)
      rw [Category.comp_id]
      simpa only [Category.id_comp] using s.property.1 d e (𝟙 d) f t },
    fun _ _ h ↦ h.1.2 _ h.2⟩

private def constantPath : Y ⟶ K.paths Y := by
  let p (d : SimplexCategoryᵒᵖ) (y : Y.monoids.obj d) : K.pathSections Y d :=
    ⟨fun e f _ ↦ Y.monoids.map f y, by
      refine ⟨fun e m f g _ ↦ Y.monoids.map_comp_apply f g y, ?_⟩
      intro n m hm f g _ _
      exact Y.marking.degenerate_thin n
        ⟨m, hm, g, Y.monoids.map f y, (Y.monoids.map_comp_apply f g.op y).symm⟩⟩
  refine ⟨{
    app := fun d ↦ CommMonCat.ofHom {
      toFun := p d
      map_one' := by
        apply Subtype.ext
        funext e f t
        exact map_one (CommMonCat.Hom.hom (Y.monoids.map f))
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext e f t
        exact map_mul (CommMonCat.Hom.hom (Y.monoids.map f)) x y }
    naturality := by
      intro d e f
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro y
      apply Subtype.ext
      funext m g t
      exact (Y.monoids.map_comp_apply f g y).symm }, ?_⟩
  intro n y hy
  refine ⟨thin_pos Y.marking hy, ?_⟩
  intro t ht
  change Y.monoids.map (𝟙 _) y ∈ Y.marking.thin n
  rw [Y.monoids.map_id]
  exact hy

end TestInterval


namespace TestInterval
variable (K : TestInterval.{u}) {Y : StratCommMon.{u}} {A : Strat.{u}}

private def transpose (H : Strat.product A K.I ⟶ forgetMonoid.obj Y) :
    A ⟶ forgetMonoid.obj (K.paths Y) :=
  ⟨{
    app d := ↾fun x ↦ (⟨fun e f t ↦ H.val.app e (A.X.map f x,t), by
      constructor
      · intro e m f g t
        dsimp only
        rw [A.X.map_comp_apply]
        exact congrArg (fun l : (Strat.product A K.I).X.obj e ⟶ (forgetMonoid.obj Y).X.obj m ↦
          l (A.X.map f x,t)) (H.val.naturality g)
      · intro n m hn f g t ht
        apply H.property n
        exact ⟨A.degenerate n ⟨m, hn, g, A.X.map f x, (A.X.map_comp_apply f g.op x).symm⟩, ht⟩⟩ :
        K.pathSections Y d)
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      funext m g t
      change H.val.app m (A.X.map g (A.X.map f x), t) = H.val.app m (A.X.map (f ≫ g) x, t)
      rw [A.X.map_comp_apply] }, by
    intro n x hx
    have hn : 0 < n := by
      cases n with
      | zero => simpa [A.noVertices] using hx
      | succ n => exact Nat.zero_lt_succ n
    refine ⟨hn, ?_⟩
    intro t ht
    apply H.property n
    refine ⟨?_, ht⟩
    change A.X.map (𝟙 _) x ∈ A.thin n
    rw [A.X.map_id]
    exact hx⟩

private def atTime (Y : StratCommMon.{u}) (b : Ends.{u}) : K.paths Y ⟶ Y :=
  ⟨{
    app d := CommMonCat.ofHom (show K.pathSections Y d →* Y.monoids.obj d from {
      toFun := fun s ↦ s.val d (𝟙 d) (K.time b d)
      map_one' := rfl
      map_mul' _ _ := rfl })
    naturality := by
      intro d e f
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro s
      change s.val e (f ≫ 𝟙 e) (K.time b e) = Y.monoids.map f (s.val d (𝟙 d) (K.time b d))
      have h : K.time b e = K.I.X.map f (K.time b d) :=
        (K.atEnd b).val.naturality_apply f PUnit.unit
      rw [Category.comp_id,h]
      simpa only [Category.id_comp] using s.property.1 d e (𝟙 d) f (K.time b d) },
    fun n s hs ↦ hs.2 _ ((K.atEnd b).property n (x := PUnit.unit) hs.1)⟩

private theorem constant_atTime (Y : StratCommMon.{u}) (b : Ends.{u}) :
    K.constantPath Y ≫ K.atTime Y b = 𝟙 Y := by
  apply markedMonoid_hom_ext
  ext d : 1
  apply CommMonCat.hom_ext
  apply MonoidHom.ext
  intro x
  change Y.monoids.map (𝟙 _) x = x
  rw [Y.monoids.map_id]
  rfl

private theorem transpose_atTime (H : Strat.product A K.I ⟶ forgetMonoid.obj Y)
    (b : Ends.{u}) :
    K.transpose H ≫ forgetMonoid.map (K.atTime Y b) = K.side A b ≫ H := by
  apply strat_ext
  intro d x
  change H.val.app d (A.X.map (𝟙 d) x,K.time b d) = H.val.app d (x,K.time b d)
  rw [A.X.map_id]
  rfl

private theorem transpose_const {B : Strat.{u}} (i : A ⟶ B)
    (H : Strat.product B K.I ⟶ forgetMonoid.obj Y) (g : A ⟶ forgetMonoid.obj Y)
    (hh : K.along i ≫ H = K.proj A ≫ g) :
    i ≫ K.transpose H = g ≫ forgetMonoid.map (K.constantPath Y) := by
  apply strat_ext
  intro d x
  apply Subtype.ext
  funext e f t
  change H.val.app e (B.X.map f (i.val.app d x),t) =
    (forgetMonoid.obj Y).X.map f (g.val.app d x)
  rw [← i.val.naturality_apply, ← g.val.naturality_apply]
  exact strat_apply hh e (A.X.map f x,t)

private theorem weak_paths [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    {X : StratCommMon.{u}} (H : X ⟶ K.paths Y) (b c : Ends.{u})
    (hb : weakEquivalences Strat (forgetMonoid.map (H ≫ K.atTime Y b))) :
    weakEquivalences Strat (forgetMonoid.map (H ≫ K.atTime Y c)) := by
  let h := K.along (forgetMonoid.map H) ≫ K.pathEval Y
  have e (t : Ends.{u}) : K.side _ t ≫ h = forgetMonoid.map (H ≫ K.atTime Y t) :=
    strat_ext (fun _ _ ↦ rfl)
  rw [← e] at hb ⊢
  exact K.weak_of_homotopy hv h b c hb
end TestInterval


private theorem adj_lift {A B : Strat.{u}} {Y : StratCommMon.{u}}
    {i : A ⟶ B} {g : freeMarked.obj A ⟶ Y} {h : B ⟶ forgetMonoid.obj Y}
    (w : i ≫ h = freeMarkedAdjunction.homEquiv A Y g) :
    freeMarked.map i ≫ freeMarkedLift h = g := by
  apply (freeMarkedAdjunction.homEquiv A Y).injective
  rw [freeMarkedAdjunction.homEquiv_naturality_left]
  exact (congrArg (i ≫ ·) (freeMarkedUnit_lift h)).trans w

private theorem pushout_extends_fibrant
    [V : ModelCategory Strat.{u}] {A B : Strat.{u}} {X T Z : StratCommMon.{u}}
    {i : A ⟶ B} (hi : trivialCofibrations Strat i)
    {g : freeMarked.obj A ⟶ X} {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}
    (sq : IsPushout (freeMarked.map i) g a b) [IsFibrant (forgetMonoid.obj Z)] (f : X ⟶ Z) :
    ∃ k : T ⟶ Z, b ≫ k = f := by
  obtain ⟨u, hu⟩ := extend_fibrant hi (freeMarkedAdjunction.homEquiv _ _ (g ≫ f))
  exact ⟨sq.desc _ _ (adj_lift hu), sq.inr_desc _ _ _⟩

private theorem pushout_homotopic
    [V : ModelCategory Strat.{u}] (hv : IsVerity V) {A B : Strat.{u}} {X T Z : StratCommMon.{u}}
    {i : A ⟶ B} (hi : trivialCofibrations Strat i)
    {g : freeMarked.obj A ⟶ X} {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}
    (sq : IsPushout (freeMarked.map i) g a b) [IsFibrant (forgetMonoid.obj Z)]
    (l r : T ⟶ Z) (w : b ≫ l = b ≫ r)
    (hl : weakEquivalences Strat (forgetMonoid.map l)) :
    weakEquivalences Strat (forgetMonoid.map r) := by
  obtain ⟨K⟩ := interval_exists hv
  let f (t : Ends.{u}) : T ⟶ Z := if t.down then r else l
  have hf (t : Ends.{u}) : b ≫ f t = b ≫ l := by unfold f; split; exact w.symm; rfl
  let U := freeMarkedAdjunction.{u}
  let q := g ≫ b ≫ l
  have h (t : Ends.{u}) :
      i ≫ U.homEquiv B Z (a ≫ f t) = U.homEquiv A Z q := by
    rw [← U.homEquiv_naturality_left, ← Category.assoc, sq.w, Category.assoc, hf]
  obtain ⟨H, hH, hH'⟩ := K.homotopy hv i hi _ _ h
  have hq : i ≫ K.transpose H = U.homEquiv A _ (g ≫ (b ≫ l) ≫ K.constantPath Z) := by
    rw [K.transpose_const i H _ hH', ← U.homEquiv_naturality_right]
    simp only [q, Category.assoc]
  let c := sq.desc _ _ (adj_lift hq)
  have e (t : Ends.{u}) : c ≫ K.atTime Z t = f t := by
    apply sq.hom_ext
    · rw [← Category.assoc]
      unfold c
      rw [sq.inl_desc]
      apply (U.homEquiv B Z).injective
      rw [U.homEquiv_naturality_right]
      have ee : U.homEquiv B _ (freeMarkedLift (K.transpose H)) = K.transpose H :=
        freeMarkedUnit_lift _
      rw [ee, K.transpose_atTime, hH]
    · rw [← Category.assoc]
      unfold c
      rw [sq.inr_desc, Category.assoc, K.constant_atTime, Category.comp_id, hf]
  have h₀ : c ≫ K.atTime Z ⟨false⟩ = l := e ⟨false⟩
  have h₁ : c ≫ K.atTime Z ⟨true⟩ = r := e ⟨true⟩
  rw [← h₀] at hl
  rw [← h₁]
  exact K.weak_paths hv c _ _ hl


private theorem weak_factor_pair {C : Type (u+1)} [Category.{u} C] [ModelCategory C]
    {X T R S : C} (b : X ⟶ T) (k : T ⟶ R) (s : R ⟶ S) (f : T ⟶ S)
    [IsFibrant R] (he : weakEquivalences C (b ≫ k))
    (hf : trivialCofibrations C f) (hks : weakEquivalences C (k ≫ s))
    (hw : (b ≫ k) ≫ s = b ≫ f) : weakEquivalences C b := by
  obtain ⟨r,hr⟩ := extend_fibrant hf k
  have hsr : weakEquivalences C (s ≫ r) := by
    apply (weakEquivalences C).of_precomp _ _ he
    rw [← Category.assoc, hw, Category.assoc, hr]
    exact he
  let a := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) s
  let z := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (s ≫ r)
  have hz : trivialCofibrations C z.i := by
    refine ⟨z.hi, (weakEquivalences C).of_postcomp _ _ z.hp.2 ?_⟩
    rw [z.fac]
    exact hsr
  obtain ⟨u,hu⟩ := extend_fibrant hz (𝟙 R)
  have hp : (cofibrations C).rlp z.p := by rw [cofibrations_rlp]; exact z.hp
  letI := hp _ a.hi
  have sq : CommSq z.i a.i z.p (a.p ≫ r) := ⟨by rw [z.fac, ← Category.assoc, a.fac]⟩
  have rt : RetractArrow k (k ≫ a.i) := {
    i := Arrow.homMk (𝟙 _) a.i (by simp)
    r := Arrow.homMk (𝟙 _) (sq.lift ≫ u) (by
      change 𝟙 T ≫ k = (k ≫ a.i) ≫ sq.lift ≫ u
      rw [Category.id_comp, Category.assoc, ← Category.assoc a.i, sq.fac_left, hu, Category.comp_id])
    retract := Arrow.hom_ext _ _ (Category.id_comp _)
      (show a.i ≫ sq.lift ≫ u = 𝟙 R by rw [← Category.assoc, sq.fac_left, hu]) }
  have hk : weakEquivalences C (k ≫ a.i) := by
    apply (weakEquivalences C).of_postcomp _ _ a.hp.2
    rw [Category.assoc, a.fac]
    exact hks
  exact (weakEquivalences C).of_postcomp b k (MorphismProperty.of_retract rt hk) he

private theorem weak_free_pushout [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    (R : StratCommMon.{u} ⥤ StratCommMon.{u}) (η : 𝟭 _ ⟶ R)
    (hη : ∀ X, trivialCofibrations Strat (forgetMonoid.map (η.app X)))
    (hR : ∀ X, IsFibrant (forgetMonoid.obj (R.obj X)))
    {A B : Strat.{u}} {X T : StratCommMon.{u}}
    {i : A ⟶ B} (hi : trivialCofibrations Strat i)
    {g : freeMarked.obj A ⟶ X} {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}
    (sq : IsPushout (freeMarked.map i) g a b) :
    weakEquivalences Strat (forgetMonoid.map b) := by
  obtain ⟨k,hk⟩ := pushout_extends_fibrant hi sq (η.app X)
  have w : b ≫ k ≫ R.map b = b ≫ η.app T := by
    rw [← Category.assoc, hk]
    exact (η.naturality b).symm
  have hw := pushout_homotopic hv hi sq _ _ w.symm (hη T).2
  refine weak_factor_pair (forgetMonoid.map b) (forgetMonoid.map k) (forgetMonoid.map (R.map b))
    (forgetMonoid.map (η.app T)) ?_ (hη T) ?_ ?_
  · rw [← Functor.map_comp, hk]
    exact (hη X).2
  · rw [← Functor.map_comp]
    exact hw
  · rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, w]


private def allThinFaces {d : ℕ} (k : Fin (d + 2)) (hd : 0 < d) (X : StratCommMon.{u}) :
    StratCommMon.{u} where
  monoids := X.monoids
  marking := {
    thin := fun e x ↦ (e ≠ d → x ∈ X.marking.thin e) ∧ (∀ h : e = d,
      ∃ s : prime (d+1) k ⟶ forgetMonoid.obj X,
        s.val.app (op ⦋d⦌) (thinnessFace.{u} d k) = h ▸ x)
    degenerate_thin := by
      intro e x hx
      refine ⟨fun _ ↦ X.marking.degenerate_thin e hx, ?_⟩
      intro h
      subst e
      exact thinness_old_witness x (X.marking.degenerate_thin d hx)
    vertices_unmarked := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact (Nat.lt_irrefl 0) (thin_pos X.marking (hx.1 hd.ne)) }
  mul_thin := by
    intro e x y hx hy
    refine ⟨fun h ↦ X.mul_thin _ (hx.1 h) (hy.1 h), ?_⟩
    intro h
    subst e
    obtain ⟨s,hs⟩ := hx.2 rfl
    obtain ⟨t,ht⟩ := hy.2 rfl
    exact ⟨mulStratMaps s t, congrArg₂ (fun x y : X.monoids.obj (op ⦋d⦌) ↦ x * y) hs ht⟩

private def intoAllThin {d : ℕ} (k : Fin (d + 2)) (hd : 0 < d) (X : StratCommMon.{u}) :
    X ⟶ allThinFaces k hd X :=
  ⟨𝟙 _, by
    intro e x hx
    refine ⟨fun _ ↦ hx, ?_⟩
    intro h
    subst e
    exact thinness_old_witness x hx⟩

private theorem allThin_extends {d : ℕ} (k : Fin (d + 2)) (hd : 0 < d)
    (X : StratCommMon.{u}) (Z : Strat.{u}) (hz : Z.WeakComplicial) :
    Z.extendsAlong (forgetMonoid.map (intoAllThin k hd X)) := by
  intro a
  refine ⟨⟨a.val, ?_⟩, strat_hom_ext _ _ (Category.id_comp _)⟩
  intro e x hx
  by_cases he : e = d
  · subst e
    obtain ⟨s, hs⟩ := hx.2 rfl
    obtain ⟨t, ht⟩ := hz.2 (d+1) (by omega) k (s ≫ a)
    have eq := congrArg Subtype.val ht
    change 𝟙 _ ≫ t.val = s.val ≫ a.val at eq
    rw [Category.id_comp] at eq
    have hm := t.property d (x := thinnessFace.{u} d k) (Or.inr ⟨hd, Or.inr rfl⟩)
    rw [eq] at hm
    change a.val.app (op ⦋d⦌) (s.val.app (op ⦋d⦌) (thinnessFace.{u} d k)) ∈ _ at hm
    rw [hs] at hm
    exact hm
  · exact a.property e (hx.1 he)


private theorem step_desc {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
    {A B X Y : C} (j : A ⟶ B) (f : X ⟶ Y)
    (h : ∀ a : A ⟶ X, ∃ b : B ⟶ Y, j ≫ b = a ≫ f) :
    ∃ l : (stepObj j).obj X ⟶ Y, (stepIn j).app X ≫ l = f := by
  choose b hb using h
  have sq := (IsPushout.of_hasPushout (stepMap j) (sigmaConstAdj A).counit).map
    ((evaluation C C).obj X)
  have w : (stepMap j).app X ≫ Sigma.desc b = (sigmaConstAdj A).counit.app X ≫ f := by
    apply Sigma.hom_ext
    intro a
    change Sigma.ι (fun _ : A ⟶ X ↦ A) a ≫ Limits.Sigma.map (fun _ ↦ j) ≫ Sigma.desc b =
      Sigma.ι (fun _ : A ⟶ X ↦ A) a ≫ Sigma.desc (fun a : A ⟶ X ↦ a) ≫ f
    rw [Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc, hb]
  exact ⟨sq.desc _ _ w, sq.inr_desc _ _ _⟩

private theorem step_epi {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
    {A B : C} (j : A ⟶ B) [Epi j] (X : C) : Epi ((stepIn j).app X) := by
  have sq := (IsPushout.of_hasPushout (stepMap j) (sigmaConstAdj A).counit).map
    ((evaluation C C).obj X)
  refine sq.epi_inr_of_epi (inst := ?_)
  change Epi (Limits.Sigma.map (fun _ : A ⟶ X ↦ j))
  infer_instance

private theorem lift_free_extension {A B : Strat.{u}} {X Y : StratCommMon.{u}}
    (i : A ⟶ B) (f : X ⟶ Y)
    (h : ∀ a : A ⟶ forgetMonoid.obj X, ∃ b : B ⟶ forgetMonoid.obj Y,
      i ≫ b = a ≫ forgetMonoid.map f) :
    ∀ a : freeMarked.obj A ⟶ X, ∃ b : freeMarked.obj B ⟶ Y,
      freeMarked.map i ≫ b = a ≫ f := by
  intro a
  obtain ⟨b, hb⟩ := h (freeMarkedAdjunction.homEquiv A X a)
  refine ⟨freeMarkedLift b, adj_lift ?_⟩
  rw [freeMarkedAdjunction.homEquiv_naturality_right]
  exact hb

private theorem extend_at_step [HasColimitsOfSize.{u,u} StratCommMon.{u}]
    {A B : Strat.{u}} (j : A ⟶ B) (X : StratCommMon.{u})
    (a : A ⟶ forgetMonoid.obj X) :
    ∃ b : B ⟶ forgetMonoid.obj ((stepObj (freeMarked.map j)).obj X),
      j ≫ b = a ≫ forgetMonoid.map ((stepIn (freeMarked.map j)).app X) := by
  let U := freeMarkedAdjunction.{u}
  obtain ⟨b, hb⟩ := step_extends (freeMarked.map j) X ((U.homEquiv A X).symm a)
  refine ⟨U.homEquiv _ _ b, ?_⟩
  rw [← U.homEquiv_naturality_left, hb, U.homEquiv_naturality_right, Equiv.apply_symm_apply]

private theorem thin_step [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} StratCommMon.{u}]
    {d : ℕ} (k : Fin (d+2)) (hd : 0 < d) (X : StratCommMon.{u}) :
    trivialCofibrations Strat (forgetMonoid.map
      ((stepIn (freeMarked.map (thinnessExtension (d+1) k))).app X)) := by
  let j := thinnessExtension.{u} (d+1) k
  let e := intoAllThin k hd X
  let m := (stepIn (freeMarked.map j)).app X
  have he : trivialCofibrations Strat (forgetMonoid.map e) := by
    haveI : Epi (forgetMonoid.map e) := by
      constructor
      intro Z f q eq
      apply strat_hom_ext
      have w := congrArg Subtype.val eq
      change 𝟙 _ ≫ f.val = 𝟙 _ ≫ q.val at w
      simpa using w
    exact epi_trivial_for_fibrant_extensions hv _
      ((stratMono_iff_underlying _).mpr (inferInstanceAs (Mono (𝟙 (forgetMonoid.obj X).X))))
      (allThin_extends k hd X)
  have ex : ∀ a : prime (d+1) k ⟶ forgetMonoid.obj X,
      ∃ b : doublePrime (d+1) k ⟶ forgetMonoid.obj (allThinFaces k hd X),
        j ≫ b = a ≫ forgetMonoid.map e := by
    intro a
    refine ⟨⟨a.val, ?_⟩, strat_hom_ext _ _ rfl⟩
    intro n t ht
    by_cases hs : t ∈ (prime (d + 1) k).thin n
    · exact e.preserves_thin n (a.property n hs)
    obtain ⟨hn, heq⟩ := thinness_new_face k t ht hs
    subst n
    subst t
    exact ⟨fun h ↦ (h rfl).elim, fun h ↦ by cases h; exact ⟨a, rfl⟩⟩
  obtain ⟨l,hl⟩ := step_desc (freeMarked.map j) e (lift_free_extension j e ex)
  let r : allThinFaces k hd X ⟶ (stepObj (freeMarked.map j)).obj X := ⟨m.underlying, by
    intro n x hx
    by_cases hn : n = d
    · subst n
      obtain ⟨a, ha⟩ := hx.2 rfl
      obtain ⟨b, hb⟩ := extend_at_step j X a
      have ht := b.property d (x := thinnessFace.{u} d k) (Or.inr ⟨hd, Or.inr rfl⟩)
      have eq := congrArg Subtype.val hb
      change 𝟙 _ ≫ b.val = a.val ≫ (forgetMonoid.map m).val at eq
      rw [Category.id_comp] at eq
      rw [eq] at ht
      change m.underlying.app _ (a.val.app _ (thinnessFace.{u} d k)) ∈ _ at ht
      change a.val.app _ _ = x at ha
      rw [ha] at ht
      exact ht
    · exact m.preserves_thin n (hx.1 hn)⟩
  have hr : e ≫ r = m := markedMonoid_hom_ext _ _ (Category.id_comp _)
  haveI : Epi j := by
    constructor
    intro Z f g h
    apply strat_hom_ext
    have w := congrArg Subtype.val h
    change 𝟙 _ ≫ f.val = 𝟙 _ ≫ g.val at w
    simpa using w
  letI : freeMarked.{u}.IsLeftAdjoint := ⟨_, ⟨freeMarkedAdjunction⟩⟩
  haveI : Epi m := step_epi _ _
  have eq : l ≫ r = 𝟙 _ := by
    apply (cancel_epi m).mp
    rw [← Category.assoc, show m ≫ l = e from hl, hr, Category.comp_id]
  have rt : RetractArrow m e := {
    i := Arrow.homMk (𝟙 _) l (by rw [Category.id_comp]; exact hl.symm)
    r := Arrow.homMk (𝟙 _) r (by rw [Category.id_comp]; exact hr.symm)
    retract := Arrow.hom_ext _ _ (Category.id_comp _) eq }
  exact MorphismProperty.of_retract (rt.map forgetMonoid) he


private theorem tower_trivial [V : ModelCategory Strat.{u}]
    [HasColimitsOfSize.{u,u} StratCommMon.{u}]
    {L R : ℕ → StratCommMon.{u}} (i : ∀ n, L n ⟶ R n)
    (h : ∀ n X, trivialCofibrations Strat (forgetMonoid.map ((stepIn (i n)).app X)))
    (X : StratCommMon.{u}) :
    trivialCofibrations Strat (forgetMonoid.map ((replacementUnit i).app X)) := by
  let G := (evaluation _ _).obj X ⋙ forgetMonoid
  let F := replacementTower i ⋙ G
  letI := forgetMonoid_preservesFilteredColimits.{u}
  letI : PreservesFilteredColimitsOfSize.{0,0} forgetMonoid.{u} :=
    preservesFilteredColimitsOfSize_shrink.{0,u,0,u} _
  let s := G.mapCocone (colimit.cocone (replacementTower i))
  have hc : IsColimit s := isColimitOfPreserves G (colimit.isColimit (replacementTower i))
  let e : (trivialCofibrations Strat).TransfiniteCompositionOfShape ℕ
      (forgetMonoid.map ((replacementUnit i).app X)) := {
    F := F
    isoBot := Iso.refl _
    isWellOrderContinuous := by
      constructor
      rintro (_ | n) hn
      · exact (hn.not_isMin (isMin_bot (α := ℕ))).elim
      · exact (Order.not_isSuccLimit_succ n hn).elim
    incl := s.ι
    isColimit := hc
    fac := Category.id_comp _
    map_mem := by
      intro n hn
      change trivialCofibrations Strat (G.map ((Functor.ofSequence (replacementEdge i)).map
        (homOfLE (Nat.le_succ n))))
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact h n.unpair.1 ((replacementStage i n).obj X) }
  rw [← fibrations_llp]
  have hle : trivialCofibrations Strat ≤ (fibrations Strat).llp := by rw [fibrations_llp]
  exact (fibrations Strat).llp.transfiniteCompositionsOfShape_le ℕ _ ⟨e.ofLE hle⟩

private abbrev Elem := (Σ n : ℕ, Fin (n + 2)) ⊕ (Σ n : ℕ, Fin (n + 3))

private def elementaryTarget (a : Elem) : Strat.{u} :=
  match a with
  | .inl ⟨n, k⟩ => simplex (n+1) k
  | .inr ⟨n, k⟩ => doublePrime (n+2) k

private def elementaryMap (e : Elem) : elementaryDomain.{u} e ⟶ elementaryTarget.{u} e :=
  match e with
  | .inl ⟨n, k⟩ => hornExtension (n+1) k
  | .inr ⟨n, k⟩ => thinnessExtension (n+2) k

private theorem monoidReplacement [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} StratCommMon.{u}]
    (horn : ∀ n (k : Fin (n+2)) (X : StratCommMon.{u}),
      trivialCofibrations Strat (forgetMonoid.map
        ((stepIn (freeMarked.map (hornExtension (n+1) k))).app X))) :
    ∃ (R : StratCommMon.{u} ⥤ StratCommMon.{u}) (η : 𝟭 _ ⟶ R),
      (∀ X, trivialCofibrations Strat (forgetMonoid.map (η.app X))) ∧
      ∀ X, IsFibrant (forgetMonoid.obj (R.obj X)) := by
  haveI : Nonempty Elem := ⟨Sum.inl ⟨0, 0⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat Elem
  let L (n : ℕ) := freeMarked.obj (elementaryDomain.{u} (g n))
  let i (n : ℕ) := freeMarked.map (elementaryMap.{u} (g n))
  have hl (n : ℕ) : IsFinitelyPresentable.{u} (L n) := by
    haveI : (elementaryDomain.{u} (g n)).X.Finite := by
      rcases g n with ⟨m, k⟩ | ⟨m, k⟩
      · exact inferInstanceAs (SSet.Finite (SSet.horn.{u} (m+1) k : SSet.{u}))
      · exact inferInstanceAs (SSet.Finite (Δ[m+2] : SSet.{u}))
    exact freeMarked_finitelyPresentable _
  refine ⟨replacement i, replacementUnit i, tower_trivial i ?_, ?_⟩
  · intro n X
    unfold i
    rcases g n with ⟨m, k⟩ | ⟨m, k⟩
    · exact horn m k X
    · exact thin_step hv k (Nat.zero_lt_succ _) X
  intro X
  apply (hv.2 _).mpr
  let Y := (replacement i).obj X
  have ex (e : Elem) : (forgetMonoid.obj Y).extendsAlong (elementaryMap e) := by
    obtain ⟨n,rfl⟩ := hg e
    intro a
    let U := freeMarkedAdjunction.{u}
    obtain ⟨b,hb⟩ := replacement_extends i hl X n ((U.homEquiv _ Y).symm a)
    refine ⟨U.homEquiv _ _ b, ?_⟩
    rw [← U.homEquiv_naturality_left]
    change U.homEquiv _ _ (i n ≫ b) = a
    rw [hb, Equiv.apply_symm_apply]
  constructor
  · rintro (_ | n) hn k
    · omega
    exact ex (Sum.inl ⟨n, k⟩)
  · rintro (_ | _ | n) hn k
    · omega
    · omega
    exact ex (Sum.inr ⟨n, k⟩)


private def hasOld {A B : Strat.{u}} (i : A ⟶ B) {d : ℕ} (w : Multiset (B.X _⦋d⦌)) :=
  ∃ y : A.X _⦋d⦌, i.val.app _ y ∈ w

private def wordThin (B : Strat.{u}) {d : ℕ} (w : Multiset (B.X _⦋d⦌)) :=
  ∀ y ∈ w, y ∈ B.thin d

namespace WordCell

variable {A B : Strat.{u}} {X T : StratCommMon.{u}}
  {i : A ⟶ B} {g : freeMarked.obj A ⟶ X}
  {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}

private def value (a : freeMarked.obj B ⟶ T) (b : X ⟶ T) {d : ℕ}
    (x : X.monoids.obj (op ⦋d⦌)) (w : Multiset (B.X _⦋d⦌)) : T.monoids.obj (op ⦋d⦌) :=
  b.underlying.app _ x * a.underlying.app _ (Multiplicative.ofAdd w)

private theorem value_zero {d : ℕ} (x : X.monoids.obj (op ⦋d⦌)) :
    value a b x 0 = b.underlying.app _ x := by
  change b.underlying.app _ x * a.underlying.app _ 1 = _
  rw [map_one, mul_one]

private theorem value_map {d e : ℕ} (f : ⦋e⦌ ⟶ ⦋d⦌)
    (x : X.monoids.obj (op ⦋d⦌)) (w : Multiset (B.X _⦋d⦌)) :
    T.monoids.map f.op (value a b x w) =
    value a b (X.monoids.map f.op x) (w.map (B.X.map f.op)) := by
  unfold value
  rw [map_mul]
  exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom (b.underlying.naturality f.op).symm x)
    (ConcreteCategory.congr_hom (a.underlying.naturality f.op).symm (Multiplicative.ofAdd w))

private theorem value_thin {d : ℕ} {x : X.monoids.obj (op ⦋d⦌)}
    {w : Multiset (B.X _⦋d⦌)} (hx : x ∈ X.marking.thin d) (hw : wordThin B w) :
    value a b x w ∈ T.marking.thin d :=
  T.mul_thin _ (b.preserves_thin _ hx)
    (a.preserves_thin _ ⟨thin_pos _ hx, hw⟩)

private theorem value_add {d : ℕ} (x y : X.monoids.obj (op ⦋d⦌))
    (w v : Multiset (B.X _⦋d⦌)) :
    value a b (x*y) (w+v) = value a b x w * value a b y v := by
  unfold value
  rw [map_mul]
  have e := (a.underlying.app (op ⦋d⦌)).hom.map_mul w v
  refine (congrArg (b.underlying.app _ x * b.underlying.app _ y * ·) e).trans ?_
  change b.underlying.app _ x * b.underlying.app _ y *
    (a.underlying.app _ (Multiplicative.ofAdd w) * a.underlying.app _ (Multiplicative.ofAdd v)) = _
  ac_rfl

private theorem value_old (sq : IsPushout (freeMarked.map i) g a b)
    {d : ℕ} (x : X.monoids.obj (op ⦋d⦌)) (w : Multiset (B.X _⦋d⦌)) (y : A.X _⦋d⦌) :
    value a b x (i.val.app _ y ::ₘ w) =
      value a b (x * g.underlying.app _ (singleWord y)) w := by
  have e := congrArg (fun f : freeMarked.obj A ⟶ T ↦
    f.underlying.app (op ⦋d⦌) (singleWord y)) sq.w
  change a.underlying.app _ (Multiplicative.ofAdd (Multiset.map (i.val.app _) {y})) =
    b.underlying.app _ (g.underlying.app _ (singleWord y)) at e
  rw [Multiset.map_singleton] at e
  rw [← Multiset.singleton_add]
  unfold value
  have h := (a.underlying.app (op ⦋d⦌)).hom.map_mul (singleWord (i.val.app _ y)) w
  refine (congrArg (b.underlying.app _ x * ·) h).trans ?_
  change b.underlying.app _ x *
    (a.underlying.app (op ⦋d⦌) (singleWord (i.val.app _ y)) *
      a.underlying.app _ (Multiplicative.ofAdd w)) = _
  change a.underlying.app (op ⦋d⦌) (singleWord (i.val.app _ y)) = _ at e
  rw [map_mul, e, mul_assoc]

private abbrev Degree (d : ℕ) :=
  simplicialMonoids.{u} ⋙ ((evaluation SimplexCategoryᵒᵖ CommMonCat.{u}).obj (op ⦋d⦌))

private theorem degree_pushout (sq : IsPushout (freeMarked.map i) g a b) (d : ℕ) :
    IsPushout ((Degree d).map (freeMarked.map i)) ((Degree d).map g)
      ((Degree d).map a) ((Degree d).map b) := by
  letI := commMonColimits.{u}
  letI := simplicialMonoids_preservesColimits.{u}
  exact sq.map _


private theorem value_surj (sq : IsPushout (freeMarked.map i) g a b) {d : ℕ}
    (t : T.monoids.obj (op ⦋d⦌)) :
    ∃ x w, value a b (d := d) x w = t := by
  let h := degree_pushout sq d
  let A' := (Degree d).map a
  let B' := (Degree d).map b
  let M : Submonoid ((Degree d).obj T) := {
    carrier := {z | ∃ x w, value a b (d := d) x w = z}
    one_mem' := ⟨1, 0, (value_zero _).trans (map_one _)⟩
    mul_mem' := by
      rintro _ _ ⟨x,w,rfl⟩ ⟨y,v,rfl⟩
      exact ⟨x*y, w+v, value_add _ _ _ _⟩ }
  let s : CommMonCat.of M ⟶ (Degree d).obj T := CommMonCat.ofHom M.subtype
  let l := CommMonCat.ofHom (A'.hom.codRestrict M (fun w ↦ by
    refine ⟨1, w, ?_⟩
    unfold value
    rw [map_one, one_mul]
    rfl))
  let r := CommMonCat.ofHom (B'.hom.codRestrict M (fun x ↦ ⟨x, 0, value_zero _⟩))
  have hl : l ≫ s = A' := rfl
  have hr : r ≫ s = B' := rfl
  have w : (Degree d).map (freeMarked.map i) ≫ l = (Degree d).map g ≫ r := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    exact ConcreteCategory.congr_hom h.w y
  let p := h.desc _ _ w
  have he : p ≫ s = 𝟙 _ := by
    apply h.hom_ext
    · rw [← Category.assoc, show (Degree d).map a ≫ p = l from h.inl_desc _ _ _, hl,
        Category.comp_id]
    · rw [← Category.assoc, show (Degree d).map b ≫ p = r from h.inr_desc _ _ _, hr,
        Category.comp_id]
  have e : (p t).val = t := ConcreteCategory.congr_hom he t
  exact e ▸ (p t).property


private theorem value_thin_surj (sq : IsPushout (freeMarked.map i) g a b) {d : ℕ}
    (t : T.monoids.obj (op ⦋d⦌)) (ht : t ∈ T.marking.thin d) :
    ∃ x w, x ∈ X.marking.thin d ∧ wordThin B w ∧ value a b (d := d) x w = t := by
  let S : StratCommMon.{u} := {
    monoids := T.monoids
    marking := {
      thin := fun n z ↦ ∃ x w,
        x ∈ X.marking.thin n ∧ wordThin B w ∧ value a b (d := n) x w = z
      degenerate_thin := by
        rintro n _ ⟨m,hm,f,y,rfl⟩
        obtain ⟨x,w,h⟩ := value_surj sq (d := m) y
        refine ⟨X.monoids.map f.op x, w.map (B.X.map f.op),
          X.marking.degenerate_thin _ ⟨m,hm,f,x,rfl⟩, ?_, ?_⟩
        · intro z hz
          obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hz
          exact B.degenerate _ ⟨m,hm,f,r,rfl⟩
        · exact (value_map f x w).symm.trans (congrArg (T.monoids.map f.op) h)
      vertices_unmarked := by
        apply Set.eq_empty_of_forall_notMem
        rintro z ⟨x,w,hx,_⟩
        exact (Nat.lt_irrefl _) (thin_pos X.marking hx) }
    mul_thin := by
      rintro n _ _ ⟨x,w,hx,hw,rfl⟩ ⟨y,v,hy,hv,rfl⟩
      exact ⟨x*y, w+v, X.mul_thin n hx hy, fun z hz ↦
        (Multiset.mem_add.mp hz).elim (hw z) (hv z), value_add _ _ _ _⟩ }
  let l : freeMarked.obj B ⟶ S := ⟨a.underlying, by
    intro n w hw
    refine ⟨1,w,unit_thin _ hw.1,hw.2,?_⟩
    unfold value
    rw [map_one, one_mul]
    rfl⟩
  let r : X ⟶ S := ⟨b.underlying, by
    intro n x hx
    exact ⟨x, 0, hx, fun y hy ↦ (Multiset.notMem_zero y hy).elim, value_zero _⟩⟩
  let s : S ⟶ T := ⟨𝟙 _, by
    rintro n _ ⟨x,w,hx,hw,rfl⟩
    exact value_thin hx hw⟩
  have eq := congrArg StratCommMonMap.underlying sq.w
  have w : freeMarked.map i ≫ l = g ≫ r := markedMonoid_hom_ext _ _ eq
  let p := sq.desc _ _ w
  have he : p ≫ s = 𝟙 _ := by
    apply sq.hom_ext
    · rw [← Category.assoc, show a ≫ p = l from sq.inl_desc _ _ _, Category.comp_id]
      exact markedMonoid_hom_ext _ _ (Category.comp_id _)
    · rw [← Category.assoc, show b ≫ p = r from sq.inr_desc _ _ _, Category.comp_id]
      exact markedMonoid_hom_ext _ _ (Category.comp_id _)
  have e : p.underlying.app (op ⦋d⦌) t = t :=
    congrArg (fun z : T ⟶ T ↦ z.underlying.app (op ⦋d⦌) t) he
  have h := p.preserves_thin _ ht
  rw [e] at h
  exact h


private theorem fresh_inj (sq : IsPushout (freeMarked.map i) g a b)
    (hi : ∀ d, Function.Injective (i.val.app (op ⦋d⦌))) {d : ℕ}
    {x y : X.monoids.obj (op ⦋d⦌)} {w v : Multiset (B.X _⦋d⦌)}
    (hw : ¬hasOld i w) (hv : ¬hasOld i v) (he : value a b x w = value a b y v) :
    x = y ∧ w = v := by
  classical
  let D := op ⦋d⦌
  let M := X.monoids.obj D
  let W := Multiplicative (Multiset (B.X.obj D))
  let s : M →* M × W := {
    toFun := fun m ↦ (m, 1)
    map_one' := rfl
    map_mul' := by simp }
  let t : W →* M × W := {
    toFun := fun v ↦ (1, v)
    map_one' := rfl
    map_mul' := by simp }
  let l := i.val.app D
  let u := fun z : A.X.obj D ↦ s (g.underlying.app D (singleWord z))
  let r := Function.extend l u (fun z ↦ t (singleWord z))
  let e := CommMonCat.ofHom (evalWords r)
  let f := CommMonCat.ofHom s
  have h := degree_pushout sq d
  have q : (Degree d).map (freeMarked.map i) ≫ e = (Degree d).map g ≫ f := by
    apply CommMonCat.hom_ext
    apply word_hom_ext
    intro z
    change evalWords r (Multiplicative.ofAdd (Multiset.map l {z})) = u z
    rw [Multiset.map_singleton]
    exact (evalWords_single _ _).trans ((hi d).extend_apply _ _ _)
  let p := h.desc _ _ q
  have hp (x : M) (w : Multiset (B.X.obj D)) (hw : ¬hasOld i w) :
      p (value a b x w) = (x, Multiplicative.ofAdd w) := by
    have hr : evalWords r (Multiplicative.ofAdd w) = t (Multiplicative.ofAdd w) := by
      induction w using Multiset.induction_on with
      | empty => exact (map_one _).trans (map_one _).symm
      | cons z w ih =>
        have hn : ¬∃ y, l y = z := by
          rintro ⟨y,rfl⟩
          exact hw ⟨y,Multiset.mem_cons_self _ _⟩
        have er : r z = t (singleWord z) := by
          unfold r Function.extend
          rw [dif_neg hn]
        have hw' : ¬hasOld i w := fun ⟨y,hy⟩ ↦ hw ⟨y,Multiset.mem_cons_of_mem hy⟩
        rw [← Multiset.singleton_add]
        change evalWords r (singleWord z * Multiplicative.ofAdd w) =
          t (singleWord z * Multiplicative.ofAdd w)
        rw [map_mul, map_mul, evalWords_single, er, ih hw']
    have hp₁ : p (b.underlying.app D x) = s x :=
      ConcreteCategory.congr_hom (h.inr_desc _ _ q) x
    have hp₂ : p (a.underlying.app D (Multiplicative.ofAdd w)) =
        evalWords r (Multiplicative.ofAdd w) :=
      ConcreteCategory.congr_hom (h.inl_desc _ _ q) (Multiplicative.ofAdd w)
    unfold value
    erw [map_mul, hp₁, hp₂, hr]
    exact Prod.ext (mul_one _) (one_mul _)
  have eq := (hp x w hw).symm.trans ((congrArg (fun z ↦ p z) he).trans (hp y v hv))
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem reduce (sq : IsPushout (freeMarked.map i) g a b) {d : ℕ}
    (x : X.monoids.obj (op ⦋d⦌)) (w : Multiset (B.X _⦋d⦌)) :
    ∃ y v, ¬hasOld i v ∧ v.card ≤ w.card ∧ value a b x w = value a b y v := by
  induction w using Multiset.strongInductionOn generalizing x with
  | _ w ih =>
    by_cases h : hasOld i w
    · obtain ⟨z,hz⟩ := h
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hz
      obtain ⟨y,u,hu,hc,he⟩ := ih v (Multiset.lt_cons_self _ _) (x * g.underlying.app _ (singleWord z))
      exact ⟨y,u,hu,hc.trans (by simp), (value_old sq x v z).trans he⟩
    exact ⟨x,w,h,le_rfl,rfl⟩


end WordCell

private abbrev PowerFn (B C Z : Strat.{u}) :=
  ∀ d : ℕ, C.X _⦋d⦌ → Multiset (B.X _⦋d⦌) → Z.X _⦋d⦌

private def PowerGood (B C Z : Strat.{u}) (h : PowerFn B C Z)
    (d : ℕ) (c : C.X _⦋d⦌) (w : Multiset (B.X _⦋d⦌)) : Prop :=
  (∀ (e : ℕ) (f : ⦋e⦌ ⟶ ⦋d⦌),
    Z.X.map f.op (h d c w) = h e (C.X.map f.op c) (w.map (B.X.map f.op))) ∧
  (c ∈ C.thin d → wordThin B w → h d c w ∈ Z.thin d)

private def PowerExtension {A B : Strat.{u}} (i : A ⟶ B) : Prop :=
  ∀ (C Z : Strat.{u}), Z.WeakComplicial →
  ∀ (Q : ∀ d : ℕ, Set (C.X _⦋d⦌)),
    (∀ d e (f : ⦋e⦌ ⟶ ⦋d⦌) c, c ∈ Q d → C.X.map f.op c ∈ Q e) →
  ∀ (m : ℕ) (h : PowerFn B C Z),
    (∀ d c w, Multiset.card w = m+1 → (c ∈ Q d ∨ hasOld i w) → PowerGood B C Z h d c w) →
    ∃ l : PowerFn B C Z, ∀ d c w, Multiset.card w = m+1 →
      PowerGood B C Z l d c w ∧ ((c ∈ Q d ∨ hasOld i w) → l d c w = h d c w)

namespace WordCell
variable {A B : Strat.{u}} {X T : StratCommMon.{u}}
  {i : A ⟶ B} {g : freeMarked.obj A ⟶ X}
  {a : freeMarked.obj B ⟶ T} {b : X ⟶ T}


private theorem fresh_rank (sq : IsPushout (freeMarked.map i) g a b)
    (hi : ∀ d, Function.Injective (i.val.app (op ⦋d⦌))) {d : ℕ}
    {x y : X.monoids.obj (op ⦋d⦌)} {w v : Multiset (B.X _⦋d⦌)}
    (hw : ¬hasOld i w) (he : value a b x w = value a b y v) : w.card ≤ v.card := by
  obtain ⟨y',v',hv',hc,he'⟩ := reduce sq y v
  rw [(fresh_inj sq hi hw hv' (he.trans he')).2]
  exact hc

private abbrev Curve (T : StratCommMon.{u}) (K : TestInterval.{u}) (Z : Strat.{u}) :=
  ∀ d : ℕ, T.monoids.obj (op ⦋d⦌) → K.I.X _⦋d⦌ → Z.X _⦋d⦌

private abbrev Coeff (X : StratCommMon.{u}) (K : TestInterval.{u}) :=
  Strat.product (forgetMonoid.obj X) K.I

variable {K : TestInterval.{u}} {Z : Strat.{u}}

private def pull (a : freeMarked.obj B ⟶ T) (b : X ⟶ T) (K : TestInterval.{u})
    (Z : Strat.{u}) (H : Curve T K Z) : PowerFn B (Coeff X K) Z :=
  fun d c w ↦ H d (value a b c.1 w) c.2

private def Bound (a : freeMarked.obj B ⟶ T) (b : X ⟶ T) (K : TestInterval.{u})
    (Z : Strat.{u}) (m : ℕ) (H : Curve T K Z) : Prop :=
  ∀ d c w, Multiset.card w ≤ m → PowerGood B (Coeff X K) Z (pull a b K Z H) d c w

private def Agrees (a : freeMarked.obj B ⟶ T) (b : X ⟶ T) (K : TestInterval.{u})
    (Z : Strat.{u}) (m : ℕ) (H G : Curve T K Z) : Prop :=
  ∀ d c w, Multiset.card w ≤ m → pull a b K Z G d c w = pull a b K Z H d c w

private def Pinned (T : StratCommMon.{u}) (K : TestInterval.{u}) (Z : Strat.{u})
    (S : Set Ends.{u}) (F : S → (forgetMonoid.obj T ⟶ Z)) (H : Curve T K Z) : Prop :=
  ∀ (r : S) d t, H d t (K.time r.val (op ⦋d⦌)) = (F r).val.app _ t

private def Regular {A B : Strat.{u}} (i : A ⟶ B) : Prop :=
  ∀ d (x : A.X _⦋d⦌), i.val.app _ x ∈ B.thin d → x ∈ A.thin d

private theorem pull_nat (H : Curve T K Z) (d : ℕ) (x : X.monoids.obj (op ⦋d⦌))
    (r : K.I.X _⦋d⦌) (w : Multiset (B.X _⦋d⦌)) :
    PowerGood B (Coeff X K) Z (pull a b K Z H) d (x,r) w ↔
      (∀ (e : ℕ) (f : ⦋e⦌ ⟶ ⦋d⦌),
        Z.X.map f.op (H d (value a b x w) r) =
        H e (T.monoids.map f.op (value a b x w)) (K.I.X.map f.op r)) ∧
      (x ∈ X.marking.thin d → r ∈ K.I.thin d → wordThin B w →
        H d (value a b x w) r ∈ Z.thin d) := by
  unfold PowerGood pull
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨fun e f ↦ by rw [value_map]; exact h e f, fun hx hr ↦ h' ⟨hx,hr⟩⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun e f ↦ by have e' := h e f; rw [value_map] at e'; exact e',
      fun hc ↦ h' hc.1 hc.2⟩


private theorem time_nat (K : TestInterval.{u}) (r : Ends.{u})
    {d e : ℕ} (f : ⦋e⦌ ⟶ ⦋d⦌) :
    K.I.X.map f.op (K.time r (op ⦋d⦌)) = K.time r (op ⦋e⦌) :=
  ConcreteCategory.congr_hom ((K.atEnd r).val.naturality f.op).symm PUnit.unit

private def pinSet (X : StratCommMon.{u}) (K : TestInterval.{u}) (S : Set Ends.{u})
    (d : ℕ) : Set ((Coeff X K).X _⦋d⦌) :=
  {c | ∃ r : S, c.2 = K.time r.val (op ⦋d⦌)}

private theorem boundary_good (sq : IsPushout (freeMarked.map i) g a b)
    (hi : Regular i) {m : ℕ} {H : Curve T K Z} (h : Bound a b K Z m H)
    {S : Set Ends.{u}} {F : S → (forgetMonoid.obj T ⟶ Z)} (hp : Pinned T K Z S F H)
    (d : ℕ) (c : (Coeff X K).X _⦋d⦌) (w : Multiset (B.X _⦋d⦌))
    (hw : w.card = m+1) (ho : c ∈ pinSet X K S d ∨ hasOld i w) :
    PowerGood B (Coeff X K) Z (pull a b K Z H) d c w := by
  rcases c with ⟨x,r⟩
  apply (pull_nat _ _ _ _ _).mpr
  rcases ho with ⟨s,hs⟩ | ⟨y,hy⟩
  · change r = _ at hs
    subst r
    constructor
    · intro e f
      rw [time_nat, hp, hp]
      exact ConcreteCategory.congr_hom ((F s).val.naturality f.op).symm _
    · intro hx _ hw'
      rw [hp]
      exact (F s).property _ (value_thin hx hw')
  · obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.card_cons] at hw
    have ht := (pull_nat H d ((show X.monoids.obj (op ⦋d⦌) from x) * g.underlying.app _ (singleWord y)) r v
      (a := a) (b := b)).mp (h _ _ _ (by omega))
    erw [value_old sq x v y]
    refine ⟨ht.1, ?_⟩
    intro hx hr hh
    have hy' := hi d y (hh _ (Multiset.mem_cons_self _ _))
    have hg := g.preserves_thin _ ((freeMarkedUnit A).property _ hy')
    exact ht.2 (X.mul_thin d hx hg) hr (fun z hz ↦ hh z (Multiset.mem_cons_of_mem hz))

private theorem next_bound (sq : IsPushout (freeMarked.map i) g a b)
    (hinj : ∀ d, Function.Injective (i.val.app (op ⦋d⦌))) (hi : Regular i)
    (ext : PowerExtension i) (hz : Z.WeakComplicial)
    {m : ℕ} {H : Curve T K Z} (h : Bound a b K Z m H)
    {S : Set Ends.{u}} {F : S → (forgetMonoid.obj T ⟶ Z)} (hp : Pinned T K Z S F H) :
    ∃ G : Curve T K Z, Bound a b K Z (m+1) G ∧ Pinned T K Z S F G ∧
      Agrees a b K Z m H G := by
  classical
  have hq : ∀ d e (f : ⦋e⦌ ⟶ ⦋d⦌) c, c ∈ pinSet X K S d →
      (Coeff X K).X.map f.op c ∈ pinSet X K S e := by
    rintro d e f ⟨x,r⟩ ⟨s,hs⟩
    change r = _ at hs
    subst r
    exact ⟨s, time_nat K _ f⟩
  obtain ⟨l, hl⟩ := ext _ _ hz _ hq m _ (boundary_good sq hi h hp)
  let D (d : ℕ) := X.monoids.obj (op ⦋d⦌) ×
    {w : Multiset (B.X _⦋d⦌) // w.card = m+1 ∧ ¬hasOld i w}
  let j (d : ℕ) (z : D d) := value a b z.1 z.2.val
  have inj (d : ℕ) : Function.Injective (j d) := by
    intro z z' he
    obtain ⟨h₁,h₂⟩ := fresh_inj sq hinj z.2.property.2 z'.2.property.2 he
    exact Prod.ext h₁ (Subtype.ext h₂)
  let G : Curve T K Z := fun d t r ↦
    Function.extend (j d) (fun z ↦ l d (z.1,r) z.2.val) (fun t ↦ H d t r) t
  have gp : Pinned T K Z S F G := by
    intro s d t
    by_cases ht : ∃ z, j d z = t
    · obtain ⟨z,rfl⟩ := ht
      unfold G
      rw [(inj d).extend_apply]
      exact ((hl d _ _ z.2.property.1).2 (Or.inl ⟨s,rfl⟩)).trans (hp s d _)
    · unfold G
      rw [Function.extend_apply' _ _ _ ht, hp]
  have agree : Agrees a b K Z m H G := by
    rintro d ⟨x,r⟩ w hw
    have ht : ¬∃ z, j d z = value a b x w := by
      rintro ⟨z,hz⟩
      have hle := fresh_rank sq hinj z.2.property.2 hz
      exact (Nat.not_succ_le_self m) (z.2.property.1.symm.le.trans (hle.trans hw))
    exact Function.extend_apply' (fun z : D d ↦ l d (z.1,r) z.2.val) (fun t ↦ H d t r) _ ht
  have top : ∀ d c w, Multiset.card w = m+1 → pull a b K Z G d c w = l d c w := by
    rintro d ⟨x,r⟩ w hw
    by_cases ho : hasOld i w
    · refine Eq.trans ?_ ((hl d (x,r) w hw).2 (Or.inr ho)).symm
      obtain ⟨y,hy⟩ := ho
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [Multiset.card_cons] at hw
      unfold pull
      dsimp only
      erw [value_old sq x v y]
      exact agree d ((show X.monoids.obj (op ⦋d⦌) from x) * g.underlying.app _ (singleWord y),r) v (by omega)
    · let z : D d := (x,⟨w,hw,ho⟩)
      exact (inj d).extend_apply (fun z ↦ l d (z.1,r) z.2.val) (fun t ↦ H d t r) z
  refine ⟨G, ?_, gp, agree⟩
  intro d c w hw
  rcases hw.eq_or_lt with he | he
  · obtain ⟨hn,ht⟩ := (hl d c w he).1
    unfold PowerGood
    rw [top _ _ _ he]
    refine ⟨fun e f ↦ ?_,ht⟩
    rw [top _ _ _ ((Multiset.card_map _ _).trans he)]
    exact hn e f
  · have hh : w.card ≤ m := by omega
    obtain ⟨hn,ht⟩ := h d c w hh
    unfold PowerGood
    rw [agree _ _ _ hh]
    refine ⟨fun e f ↦ ?_,ht⟩
    rw [agree _ _ _ (by simpa using hh)]
    exact hn e f


private theorem first_curve (K : TestInterval.{u}) (Z : Strat.{u}) (a : freeMarked.obj B ⟶ T)
    (b : X ⟶ T) (hb : Mono (forgetMonoid.map b)) (u : forgetMonoid.obj X ⟶ Z)
    (S : Set Ends.{u}) (F : S → (forgetMonoid.obj T ⟶ Z))
    (hu : ∀ s, forgetMonoid.map b ≫ F s = u) :
    ∃ H : Curve T K Z, Bound a b K Z 0 H ∧ Pinned T K Z S F H ∧
      ∀ d x r, H d (b.underlying.app _ x) r = u.val.app _ x := by
  classical
  let p (d : ℕ) (s : S) := K.time s.val (op ⦋d⦌)
  have hp (d : ℕ) : Function.Injective (p d) :=
    fun _ _ h ↦ Subtype.ext (K.distinct _ h)
  let q (d : ℕ) (t : T.monoids.obj (op ⦋d⦌)) (r : K.I.X _⦋d⦌) :=
    Function.extend (p d) (fun s ↦ (F s).val.app _ t) (fun _ ↦ u.val.app _ (1 : X.monoids.obj (op ⦋d⦌))) r
  let j (d : ℕ) := (forgetMonoid.map b).val.app (op ⦋d⦌)
  have hj (d : ℕ) : Function.Injective (j d) :=
    (mono_iff_injective _).mp ((stratMono_iff_componentMono _).mp hb _)
  let H : Curve T K Z := fun d t r ↦
    Function.extend (j d) (u.val.app _) (fun t ↦ q d t r) t
  have e (d : ℕ) (x : X.monoids.obj (op ⦋d⦌)) (r : K.I.X _⦋d⦌) :
      H d (b.underlying.app _ x) r = u.val.app _ x :=
    (hj d).extend_apply _ _ x
  refine ⟨H,?_,?_,e⟩
  · rintro d ⟨x,r⟩ w hw
    have he := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    apply (pull_nat _ _ _ _ _).mpr
    erw [value_zero (a := a) (b := b) x]
    constructor
    · intro l f
      have nat : T.monoids.map f.op (b.underlying.app _ x) =
          b.underlying.app _ (X.monoids.map f.op x) :=
        ConcreteCategory.congr_hom (b.underlying.naturality f.op).symm x
      erw [nat,e,e]
      exact ConcreteCategory.congr_hom (u.val.naturality f.op).symm x
    · intro hx _ _
      erw [e]
      exact u.property _ hx
  · intro s d t
    by_cases h : ∃ x, j d x = t
    · obtain ⟨x,rfl⟩ := h
      exact (e d x _).trans (strat_apply (hu s).symm _ x)
    · unfold H
      rw [Function.extend_apply' _ _ _ h]
      exact (hp d).extend_apply (fun z ↦ (F z).val.app _ t) (fun _ ↦ u.val.app _ (1 : X.monoids.obj (op ⦋d⦌))) s

private theorem cylinder (sq : IsPushout (freeMarked.map i) g a b)
    (hinj : ∀ d, Function.Injective (i.val.app (op ⦋d⦌))) (hi : Regular i)
    (ext : PowerExtension i) (K : TestInterval.{u}) (hz : Z.WeakComplicial)
    (hb : Mono (forgetMonoid.map b)) (u : forgetMonoid.obj X ⟶ Z)
    (S : Set Ends.{u}) (F : S → (forgetMonoid.obj T ⟶ Z))
    (hu : ∀ s, forgetMonoid.map b ≫ F s = u) :
    ∃ H : Coeff T K ⟶ Z,
      (∀ r, forgetMonoid.map b ≫ K.side _ r ≫ H = u) ∧
      ∀ s : S, K.side _ s.val ≫ H = F s := by
  classical
  obtain ⟨H,hH,hp,he⟩ := first_curve K Z a b hb u S F hu
  let D (m : ℕ) := {H : Curve T K Z // Bound a b K Z m H ∧ Pinned T K Z S F H}
  have hn (m : ℕ) (z : D m) : ∃ z' : D (m+1), Agrees a b K Z m z.val z'.val := by
    obtain ⟨G,hg,hg',ha⟩ := next_bound sq hinj hi ext hz z.property.1 z.property.2
    exact ⟨⟨G,hg,hg'⟩,ha⟩
  choose nextH hnext using hn
  let seq : ∀ m, D m := Nat.rec (motive := D) ⟨H,hH,hp⟩ nextH
  have st (m n : ℕ) (hmn : m ≤ n) :
      Agrees a b K Z m (seq m).val (seq n).val := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ _ _ ↦ rfl
    | succ n h ih =>
      intro d c w hw
      exact (hnext n (seq n) d c w (hw.trans h)).trans (ih d c w hw)
  choose xx ww hrep using fun (d : ℕ) (t : T.monoids.obj (op ⦋d⦌)) ↦ value_surj sq (d := d) t
  let G : Curve T K Z := fun d t r ↦ (seq (ww d t).card).val d t r
  have eq (m d : ℕ) (x : X.monoids.obj (op ⦋d⦌)) (w : Multiset (B.X _⦋d⦌))
      (r : K.I.X _⦋d⦌) (hw : w.card ≤ m) :
      G d (value a b x w) r = (seq m).val d (value a b x w) r := by
    let t := value a b x w
    let n := (ww d t).card
    have ha := st n (max n m) (le_max_left _ _) d (xx d t,r) (ww d t) le_rfl
    change (seq (max n m)).val d (value a b (xx d t) (ww d t)) r =
      (seq n).val d (value a b (xx d t) (ww d t)) r at ha
    rw [hrep] at ha
    exact ha.symm.trans (st m _ (le_max_right n m) d (x,r) w hw)
  have all (d : ℕ) (c : (Coeff X K).X _⦋d⦌) (w : Multiset (B.X _⦋d⦌)) :
      PowerGood B (Coeff X K) Z (pull a b K Z G) d c w := by
    have h := (seq w.card).property.1 d c w le_rfl
    unfold PowerGood pull at h ⊢
    erw [eq w.card d c.1 w c.2 le_rfl]
    refine ⟨fun l f ↦ ?_,h.2⟩
    erw [eq w.card l ((Coeff X K).X.map f.op c).1 (w.map (B.X.map f.op)) ((Coeff X K).X.map f.op c).2 (by simp)]
    exact h.1 l f
  let v : Coeff T K ⟶ Z := ⟨{
    app := fun d ↦ ↾fun t ↦ G d.unop.len t.1 t.2
    naturality := by
      intro d l f
      apply ConcreteCategory.hom_ext
      rintro ⟨t,r⟩
      obtain ⟨x,w,e⟩ := value_surj sq (d := d.unop.len) t
      subst t
      exact (((pull_nat _ _ _ _ _).mp (all _ (x,r) w)).1 l.unop.len f.unop).symm }, by
    rintro d ⟨t,r⟩ ⟨ht,hr⟩
    obtain ⟨x,w,hx,hw,e⟩ := value_thin_surj sq (d := d) t ht
    subst t
    exact ((pull_nat _ _ _ _ _).mp (all d (x,r) w)).2 hx hr hw⟩
  refine ⟨v,?_,?_⟩
  · intro r
    apply strat_ext
    intro d x
    have e := eq 0 d.unop.len x 0 (K.time r d) le_rfl
    erw [value_zero (a := a) (b := b) x] at e
    exact e.trans (he _ _ _)
  · intro s
    apply strat_ext
    intro d t
    exact (seq (ww d.unop.len t).card).property.2 s d.unop.len t


private theorem pushout_trivial [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    (sq : IsPushout (freeMarked.map i) g a b) (hm : Mono i)
    (hi : Regular i) (ext : PowerExtension i) :
    trivialCofibrations Strat (forgetMonoid.map b) := by
  have hinj (d : ℕ) : Function.Injective (i.val.app (op ⦋d⦌)) :=
    (mono_iff_injective _).mp ((stratMono_iff_componentMono _).mp hm _)
  have hb := freeMarked_pushout_mono i hm g sq
  refine ⟨?_,?_⟩
  · change cofibrations Strat _
    rw [hv.1]
    exact hb
  obtain ⟨K⟩ := interval_exists hv
  let j := forgetMonoid.map b
  let e := MorphismProperty.factorizationData (trivialCofibrations Strat)
    (fibrations Strat) (terminal.from (forgetMonoid.obj T))
  haveI : IsFibrant e.Z := by
    rw [isFibrant_iff]
    have eq : terminal.from e.Z = e.p := Subsingleton.elim _ _
    rw [eq]
    exact ⟨e.hp⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations Strat)
    (fibrations Strat) (j ≫ e.i)
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : IsFibrant d.Z := isFibrant_of_fibration d.p
  obtain ⟨G,hG,_⟩ := cylinder sq hinj hi ext K ((hv.2 d.Z).mp inferInstance) hb d.i
    ∅ (fun s ↦ s.property.elim) (fun s ↦ s.property.elim)
  let k := K.side (forgetMonoid.obj T) ⟨false⟩ ≫ G
  have hk : j ≫ k = d.i := hG _
  have w : (j ≫ k) ≫ d.p = j ≫ e.i := by rw [hk,d.fac]
  let F (t : (Set.univ : Set Ends.{u})) := if t.val.down then k ≫ d.p else e.i
  have hf (t) : j ≫ F t = j ≫ e.i := by
    unfold F
    split
    · rw [← Category.assoc,w]
    · rfl
  obtain ⟨H,_,hH⟩ := cylinder sq hinj hi ext K ((hv.2 e.Z).mp inferInstance) hb (j ≫ e.i)
    _ F hf
  refine weak_factor_pair j k d.p e.i ?_ e.hi ?_ w
  · rw [hk]
    exact d.hi.2
  · have h₀ : K.side _ ⟨false⟩ ≫ H = e.i := hH ⟨⟨false⟩,trivial⟩
    have h₁ : K.side _ ⟨true⟩ ≫ H = k ≫ d.p := hH ⟨⟨true⟩,trivial⟩
    rw [← h₁]
    exact K.weak_of_homotopy hv H ⟨false⟩ ⟨true⟩ (by rw [h₀]; exact e.hi.2)

end WordCell


private theorem single_step_pushout {C : Type (u+1)} [Category.{u} C]
    [HasColimitsOfSize.{u,u} C] {A B : C} (j : A ⟶ B) (P : MorphismProperty C)
    (hj : P j) (X : C) : P.coproducts.{u}.pushouts ((stepIn j).app X) := by
  have sq := (IsPushout.of_hasPushout (stepMap j) (sigmaConstAdj A).counit).map
    ((evaluation C C).obj X)
  refine MorphismProperty.pushouts_mk _ sq.flip ?_
  let J := A ⟶ X
  let D := Discrete.functor (fun _ : J ↦ A)
  let E := Discrete.functor (fun _ : J ↦ B)
  let η : D ⟶ E := Discrete.natTrans (fun _ ↦ j)
  apply (MorphismProperty.coproducts_iff _ _).mpr
  refine ⟨J,?_⟩
  have h := MorphismProperty.colimitsOfShape.mk (W := P) D E _ _
    (colimit.isColimit D) (colimit.isColimit E) η (fun _ ↦ hj)
  exact h


namespace Shell

private abbrev Region (W : Strat.{u}) := ∀ d : ℕ, Set (W.X _⦋d⦌)
private abbrev Graph (W Z : Strat.{u}) := ∀ d : ℕ, W.X _⦋d⦌ → Set (Z.X _⦋d⦌)
private abbrev Rule (W : Strat.{u}) :=
  ∀ d : ℕ, W.X _⦋d⦌ → ∀ e : ℕ, W.X _⦋e⦌ → Prop

variable {W Z : Strat.{u}}

private def Closed (W : Strat.{u}) (R : Rule W) (S : Region W) :=
  ∀ d x, x ∈ S d → ∀ e y, R d x e y → y ∈ S e

private def domain (W Z : Strat.{u}) (G : Graph W Z) : Region W :=
  fun d ↦ {x | (G d x).Nonempty}

private structure Good (W Z : Strat.{u}) (G : Graph W Z) : Prop where
  single : ∀ d x, (G d x).Subsingleton
  natural : ∀ d x z, z ∈ G d x → ∀ e (f : ⦋e⦌ ⟶ ⦋d⦌),
    Z.X.map f.op z ∈ G e (W.X.map f.op x)
  marks : ∀ d x z, z ∈ G d x → x ∈ W.thin d → z ∈ Z.thin d

private def imagePlus (S : Region W) {U : Strat.{u}} (a : U ⟶ W) : Region W :=
  fun e ↦ S e ∪ Set.range (a.val.app (op ⦋e⦌))

private structure Cell (W : Strat.{u}) (S : Region W) {d : ℕ} (k : Fin (d+1))
    (a : simplex d k ⟶ W) : Prop where
  positive : 1 ≤ d
  boundary : ∀ e (x : (Δ[d] : SSet.{u}) _⦋e⦌),
    a.val.app _ x ∈ S e ↔ x ∈ (SSet.horn d k).obj _
  unique : ∀ e, Set.InjOn (a.val.app (op ⦋e⦌)) ((SSet.horn d k).obj _)ᶜ
  thin : (∀ e x, x ∉ (SSet.horn d k).obj (op ⦋e⦌) →
      a.val.app _ x ∈ W.thin e → x ∈ (simplex d k).thin e) ∨
    (2 ≤ d ∧ (∀ e x, x ∈ (prime d k).thin e → a.val.app _ x ∈ W.thin e) ∧
      ∀ e x, x ∉ (SSet.horn d k).obj (op ⦋e⦌) →
        a.val.app _ x ∈ W.thin e → x ∈ (doublePrime d k).thin e)

private def Shellable (W : Strat.{u}) (L U : Region W) : Prop :=
  ∃ R : Rule W, Closed W R L ∧
    ∀ S : Region W, L ≤ S → S ≤ U → Closed W R S →
      (∀ d x, x ∈ S d → ∀ e (f : ⦋e⦌ ⟶ ⦋d⦌), W.X.map f.op x ∈ S e) →
      ¬ U ≤ S → ∃ (d : ℕ) (k : Fin (d+1)) (a : simplex d k ⟶ W),
        Cell W S k a ∧ imagePlus S a ≤ U ∧ Closed W R (imagePlus S a) ∧
          ¬imagePlus S a ≤ S


private theorem cell_filler (hz : Z.WeakComplicial)
    {G : Graph W Z} (hg : Good W Z G) {d : ℕ} {k : Fin (d+1)} {a : simplex d k ⟶ W}
    (hc : Cell W (domain W Z G) k a) :
    ∃ l : simplex d k ⟶ Z,
      (∀ e x, x ∈ (SSet.horn d k).obj (op ⦋e⦌) →
        l.val.app _ x ∈ G e (a.val.app _ x)) ∧
      ∀ e x, a.val.app (op ⦋e⦌) x ∈ W.thin e → l.val.app _ x ∈ Z.thin e := by
  let A := (simplex.{u} d k).restrict (SSet.horn d k)
  have ex (e : ℕ) (x : A.X _⦋e⦌) : ∃ z, z ∈ G e (a.val.app _ x.val) :=
    (hc.boundary _ _).mpr x.property
  choose b hb using ex
  let f : A ⟶ Z := ⟨{
    app := fun e ↦ ↾fun x ↦ b e.unop.len x
    naturality := by
      intro e m t
      apply ConcreteCategory.hom_ext
      intro x
      have h := hg.natural _ _ _ (hb e.unop.len x) m.unop.len t.unop
      have eq : W.X.map t (a.val.app _ x.val) = a.val.app _ ((simplex d k).X.map t x.val) :=
        ConcreteCategory.congr_hom (a.val.naturality t).symm x.val
      erw [eq] at h
      exact hg.single _ _ (hb _ (A.X.map t x)) h },
    fun e x hx ↦ hg.marks _ _ _ (hb e x) (a.property e hx)⟩
  obtain ⟨l,hl⟩ := hz.1 d hc.positive k f
  have hb' (e : ℕ) (x : (Δ[d] : SSet.{u}) _⦋e⦌)
      (hx : x ∈ (SSet.horn d k).obj _) : l.val.app _ x ∈ G e (a.val.app _ x) := by
    have eq : l.val.app _ x = b e ⟨x,hx⟩ := strat_apply hl _ ⟨x,hx⟩
    rw [eq]
    exact hb e ⟨x,hx⟩
  refine ⟨l,hb',?_⟩
  intro e x hx
  by_cases he : x ∈ (SSet.horn d k).obj (op ⦋e⦌)
  · exact hg.marks _ _ _ (hb' e x he) hx
  rcases hc.thin with h | ⟨hd, hp, ht⟩
  · exact l.property _ (h e x he hx)
  let l' : prime d k ⟶ Z := ⟨l.val, by
    intro m y hy
    by_cases hm : y ∈ (SSet.horn d k).obj (op ⦋m⦌)
    · exact hg.marks _ _ _ (hb' m y hm) (hp m y hy)
    apply l.property
    rcases hy with h | ⟨h,h'|h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,h'⟩
    · exact (hm h'.2).elim⟩
  obtain ⟨t,h⟩ := hz.2 d hd k l'
  have eq : t.val.app _ x = l.val.app _ x := strat_apply h _ x
  rw [← eq]
  exact t.property _ (ht e x he hx)

private theorem grow (hz : Z.WeakComplicial)
    {G : Graph W Z} (hg : Good W Z G) {d : ℕ} {k : Fin (d+1)} {a : simplex d k ⟶ W}
    (hc : Cell W (domain W Z G) k a) :
    ∃ H : Graph W Z, G ≤ H ∧ Good W Z H ∧ domain W Z H = imagePlus (domain W Z G) a := by
  obtain ⟨l,hl,ht⟩ := cell_filler hz hg hc
  let H : Graph W Z := fun e x ↦ G e x ∪
    {z | ∃ y : (Δ[d] : SSet.{u}) _⦋e⦌, a.val.app _ y = x ∧ l.val.app _ y = z}
  have he (e : ℕ) y z (h : z ∈ G e (a.val.app (op ⦋e⦌) y)) : z = l.val.app _ y :=
    hg.single _ _ h (hl e y ((hc.boundary e y).mp ⟨z,h⟩))
  refine ⟨H,fun _ _ _ h ↦ Or.inl h,⟨?_,?_,?_⟩,?_⟩
  · rintro e x z (hz|⟨u,rfl,rfl⟩) t (ht|⟨v,hv,rfl⟩)
    · exact hg.single _ _ hz ht
    · subst x
      exact he _ _ _ hz
    · exact (he _ _ _ ht).symm
    · by_cases hu : u ∈ (SSet.horn d k).obj (op ⦋e⦌)
      · have h := hl _ _ hu
        rw [← hv] at h
        exact he _ _ _ h
      have hn : v ∉ (SSet.horn d k).obj (op ⦋e⦌) := by
        intro hv'
        have hh := (hc.boundary _ _).mpr hv'
        rw [hv] at hh
        exact hu ((hc.boundary _ _).mp hh)
      exact congrArg (fun w ↦ l.val.app _ w) (hc.unique _ hn hu hv).symm
  · rintro e x z (h|⟨y,rfl,rfl⟩) m f
    · exact Or.inl (hg.natural _ _ _ h _ f)
    · exact Or.inr ⟨(simplex d k).X.map f.op y,
        ConcreteCategory.congr_hom (a.val.naturality f.op) y,
        ConcreteCategory.congr_hom (l.val.naturality f.op) y⟩
  · rintro e x z (h|⟨y,rfl,rfl⟩) hx
    · exact hg.marks _ _ _ h hx
    · exact ht _ _ hx
  · funext e
    ext x
    constructor
    · rintro ⟨z,h|⟨y,hy,_⟩⟩
      · exact Or.inl ⟨z,h⟩
      · exact Or.inr ⟨y,hy⟩
    · rintro (⟨z,h⟩|⟨y,rfl⟩)
      · exact ⟨z,Or.inl h⟩
      · exact ⟨_,Or.inr ⟨y,rfl,rfl⟩⟩


private theorem extend_graph (hz : Z.WeakComplicial)
    {L U : Region W} (sh : Shellable W L U) (hlu : L ≤ U)
    {G : Graph W Z} (hg : Good W Z G) (hd : domain W Z G = L) :
    ∃ H : Graph W Z, G ≤ H ∧ Good W Z H ∧ U ≤ domain W Z H := by
  classical
  obtain ⟨R,hr,hs⟩ := sh
  let P : Set (Graph W Z) := {H | G ≤ H ∧ Good W Z H ∧
    domain W Z H ≤ U ∧ Closed W R (domain W Z H)}
  have hg' : G ∈ P := ⟨le_rfl,hg,hd.symm ▸ hlu,by rw [hd]; exact hr⟩
  obtain ⟨H,hH⟩ := zorn_le₀ P (by
    intro C hC chain
    by_cases h : C.Nonempty
    · obtain ⟨D,hD⟩ := h
      let F : Graph W Z := fun e x ↦ ⋃ M ∈ C, M e x
      have inc : ∀ M ∈ C, M ≤ F :=
        fun M hM _ _ z hz ↦ Set.mem_iUnion₂.mpr ⟨M,hM,hz⟩
      refine ⟨F,⟨(hC hD).1.trans (inc D hD),⟨?_,?_,?_⟩,?_,?_⟩,inc⟩
      · intro e x y hy z hz
        obtain ⟨M,hM,hy⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨N,hN,hz⟩ := Set.mem_iUnion₂.mp hz
        rcases chain.total hM hN with h | h
        · exact (hC hN).2.1.single _ _ (h e x hy) hz
        · exact (hC hM).2.1.single _ _ hy (h e x hz)
      · intro e x z hz l f
        obtain ⟨M,hM,hz⟩ := Set.mem_iUnion₂.mp hz
        exact inc M hM _ _ ((hC hM).2.1.natural _ _ _ hz _ f)
      · intro e x z hz hx
        obtain ⟨M,hM,hz⟩ := Set.mem_iUnion₂.mp hz
        exact (hC hM).2.1.marks _ _ _ hz hx
      · rintro e x ⟨z,hz⟩
        obtain ⟨M,hM,hz⟩ := Set.mem_iUnion₂.mp hz
        exact (hC hM).2.2.1 e ⟨z,hz⟩
      · rintro e x ⟨z,hz⟩ l y hy
        obtain ⟨M,hM,hz⟩ := Set.mem_iUnion₂.mp hz
        obtain ⟨w,hw⟩ := (hC hM).2.2.2 e x ⟨z,hz⟩ l y hy
        exact ⟨w,inc M hM _ _ hw⟩
    · exact ⟨G,hg',fun M hM ↦ (h ⟨M,hM⟩).elim⟩)
  obtain ⟨hgh,hgood,hle,hcl⟩ := hH.1
  refine ⟨H,hgh,hgood,?_⟩
  by_contra hn
  have h₁ : L ≤ domain W Z H := by
    rw [← hd]
    rintro d x ⟨z,hz⟩
    exact ⟨z,hgh d x hz⟩
  obtain ⟨d,k,a,hc,hb,hr',hs'⟩ := hs _ h₁ hle hcl
    (fun _ _ ⟨z,hz⟩ _ f ↦ ⟨_,hgood.natural _ _ _ hz _ f⟩) hn
  obtain ⟨M,hm,hmg,he⟩ := grow hz hgood hc
  have hh : M ∈ P := ⟨hgh.trans hm,hmg,by rw [he]; exact hb,by rw [he]; exact hr'⟩
  have he' := hH.2 hh hm
  apply hs'
  rw [← he]
  rintro e x ⟨z,hz⟩
  exact ⟨z,he' e x hz⟩


private abbrev space (B C : Strat.{u}) := Strat.product C (forgetMonoid.obj (freeMarked.obj B))

private def layer (B C : Strat.{u}) (m : ℕ) : Region (space B C) :=
  fun d ↦ {x | (show Multiset (B.X _⦋d⦌) from x.2).card = m+1}

private def rim {A B : Strat.{u}} (i : A ⟶ B) (C : Strat.{u}) (Q : Region C)
    (m : ℕ) : Region (space B C) :=
  fun d ↦ {x | x ∈ layer B C m d ∧ (x.1 ∈ Q d ∨ hasOld i (d := d) x.2)}

private def HornShells {A B : Strat.{u}} (i : A ⟶ B) : Prop :=
  ∀ (C : Strat.{u}) (Q : Region C),
    (∀ d e (f : ⦋e⦌ ⟶ ⦋d⦌) c, c ∈ Q d → C.X.map f.op c ∈ Q e) →
    ∀ m, Shellable (space B C) (rim i C Q m) (layer B C m)

private theorem power {A B : Strat.{u}} {i : A ⟶ B} (hs : HornShells i) :
    PowerExtension i := by
  classical
  intro C Z hz Q hq m h hh
  let D := space B C
  let G : Graph D Z := fun d x ↦ {z | x ∈ rim i C Q m d ∧ z = h d x.1 x.2}
  have hg : Good D Z G := by
    constructor
    · exact fun _ _ _ hy _ hz ↦ hy.2.trans hz.2.symm
    · rintro d ⟨c,w⟩ _ ⟨⟨hw,ho⟩,rfl⟩ e f
      change Multiset.card (show Multiset (B.X _⦋d⦌) from w) = m+1 at hw
      refine ⟨⟨?_,?_⟩,(hh d c w hw ho).1 e f⟩
      · exact (Multiset.card_map _ _).trans hw
      · rcases ho with hc | ⟨y,hy⟩
        · exact Or.inl (hq _ _ f _ hc)
        · apply Or.inr
          refine ⟨A.X.map f.op y,?_⟩
          exact Multiset.mem_map.mpr ⟨_,hy,ConcreteCategory.congr_hom (i.val.naturality f.op).symm y⟩
    · rintro d ⟨c,w⟩ _ ⟨⟨hw,ho⟩,rfl⟩ ⟨hc,hw'⟩
      exact (hh d c w hw ho).2 hc hw'.2
  have hd : domain D Z G = rim i C Q m := by
    funext d
    ext x
    exact ⟨fun ⟨_,hx,_⟩ ↦ hx, fun hx ↦ ⟨_,hx,rfl⟩⟩
  obtain ⟨H,hgh,hH,hu⟩ := extend_graph hz (hs C Q hq m) (fun _ _ hx ↦ hx.1) hg hd
  have ex (d : ℕ) (x : D.X _⦋d⦌) : ∃ z, x ∈ layer B C m d → z ∈ H d x := by
    by_cases hx : x ∈ layer B C m d
    · obtain ⟨z,hz⟩ := hu d hx
      exact ⟨z,fun _ ↦ hz⟩
    · exact ⟨h d x.1 x.2,fun h ↦ (hx h).elim⟩
  choose l hl using ex
  refine ⟨fun d c w ↦ l d (c,w),?_⟩
  intro d c w hw
  have hmem := hl d (c,w) hw
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e f
    exact hH.single _ _ (hH.natural _ _ _ hmem _ f)
      (hl e (C.X.map f.op c,w.map (B.X.map f.op)) ((Multiset.card_map _ _).trans hw))
  · intro hc hw'
    have hp : 0 < d := by
      cases d with
      | zero => rw [C.noVertices] at hc; exact hc.elim
      | succ d => exact Nat.zero_lt_succ _
    exact hH.marks _ _ _ hmem ⟨hc,hp,hw'⟩
  · intro ho
    exact hH.single _ _ hmem (hgh _ _ ⟨⟨hw,ho⟩,rfl⟩)


/- A simplex with exactly one face outside S is nondegenerate. The two
nondegenerate simplices in the complement of the horn then have unique
degeneracy presentations, even when several other faces coincide. -/

open SimplexCategory

private def Stable (S : Region W) :=
  ∀ d x, x ∈ S d → ∀ e (f : ⦋e⦌ ⟶ ⦋d⦌), W.X.map f.op x ∈ S e

private theorem twice {X : SSet.{u}} {d e l : ℕ} (f : ⦋e⦌ ⟶ ⦋d⦌)
    (g : ⦋l⦌ ⟶ ⦋e⦌) (x : X _⦋d⦌) :
    X.map g.op (X.map f.op x) = X.map (g ≫ f).op x := by
  rw [op_comp, X.map_comp]
  rfl

private theorem factorSkip {d e : ℕ} (f : ⦋e⦌ ⟶ ⦋d+1⦌) (i : Fin (d+2))
    (hi : i ∉ Set.range f.toOrderHom) : ∃ g : ⦋e⦌ ⟶ ⦋d⦌, f = g ≫ δ i := by
  obtain ⟨p,_,hp⟩ := thinness_degeneracy_index i
  refine ⟨f ≫ σ p,SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun t ↦ ?_)⟩
  obtain ⟨a,ha⟩ := (Fin.eq_self_or_eq_succAbove i (f t)).resolve_left
    (fun h ↦ hi ⟨t,h⟩)
  change f t = (δ i) ((σ p) (f t))
  rw [ha]
  change δ i a = δ i ((δ i ≫ σ p) a)
  rw [hp]
  rfl

private def Covers {d e : ℕ} (j : Fin (d+2)) (f : ⦋e⦌ ⟶ ⦋d+1⦌) :=
  ∀ i, i ≠ j → i ∈ Set.range f.toOrderHom

private theorem covers_iff {d e : ℕ} (j : Fin (d+2)) (x : (Δ[d+1] : SSet.{u}) _⦋e⦌) :
    x ∉ (SSet.horn (d+1) j).obj _ ↔ Covers j (SSet.stdSimplex.objEquiv x) := by
  rw [SSet.mem_horn_iff_notMem_range]
  push Not
  rfl

private theorem splitCover {d e : ℕ} {j : Fin (d+2)} {f : ⦋e⦌ ⟶ ⦋d+1⦌}
    (h : Covers j f) : Epi f ∨ ∃ g : ⦋e⦌ ⟶ ⦋d⦌, Epi g ∧ f = g ≫ δ j := by
  by_cases hj : j ∈ Set.range f.toOrderHom
  · exact Or.inl (epi_iff_surjective.mpr fun i ↦ by
      by_cases hi : i = j
      · exact hi.symm ▸ hj
      · exact h i hi)
  obtain ⟨g,rfl⟩ := factorSkip f j hj
  refine Or.inr ⟨g,epi_iff_surjective.mpr ?_,rfl⟩
  intro a
  obtain ⟨t,ht⟩ := h (j.succAbove a) (Fin.succAbove_ne _ _)
  exact ⟨t,Fin.succAbove_right_injective (p := j) ht⟩

private theorem back {S : Region W} (hs : Stable S) {d e : ℕ}
    {x : W.X _⦋d⦌} (f : ⦋e⦌ ⟶ ⦋d⦌) [Epi f] (h : W.X.map f.op x ∈ S e) : x ∈ S d := by
  choose g hg using epi_iff_surjective.mp (inferInstance : Epi f)
  have hm : Monotone g := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hl
    · exact le_rfl
    by_contra! hlt
    have := f.toOrderHom.monotone hlt.le
    rw [hg,hg] at this
    exact hl.not_ge this
  let a : ⦋d⦌ ⟶ ⦋e⦌ := SimplexCategory.Hom.mk ⟨g,hm⟩
  have ha : a ≫ f = 𝟙 _ := SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ hg)
  have := hs _ _ h _ a
  rw [twice,ha,op_id,W.X.map_id] at this
  exact this

private theorem otherND {S : Region W} (hs : Stable S) {d : ℕ} (j : Fin (d+2)) (z : W.X _⦋d+1⦌)
    (hn : W.X.map (δ j).op z ∉ S d)
    (ho : ∀ i, i ≠ j → W.X.map (δ i).op z ∈ S d) :
    z ∈ W.X.nonDegenerate (d+1) := by
  intro h
  rw [SSet.degenerate_eq_iUnion_range_σ] at h
  obtain ⟨p,y,rfl⟩ := Set.mem_iUnion.mp h
  change W.X.map (δ j).op (W.X.map (σ p).op y) ∉ S d at hn
  have hy : y ∉ S d := fun h ↦ hn (hs _ _ (hs _ _ h _ (σ p)) _ (δ j))
  have h' (i : Fin (d+2)) (hi : δ i ≫ σ p = 𝟙 _) : i = j := by
    by_contra hne
    have e := ho i hne
    change W.X.map (δ i).op (W.X.map (σ p).op y) ∈ S d at e
    rw [twice,hi,op_id,W.X.map_id] at e
    exact hy e
  exact (ne_of_lt Fin.castSucc_lt_succ)
    ((h' p.castSucc δ_comp_σ_self).trans (h' p.succ δ_comp_σ_succ).symm)

private theorem injCover {d e : ℕ} {j : Fin (d+2)} (z : W.X _⦋d+1⦌)
    (hz : z ∈ W.X.nonDegenerate (d+1))
    (hx : W.X.map (δ j).op z ∈ W.X.nonDegenerate d)
    (f g : ⦋e⦌ ⟶ ⦋d+1⦌) (hf : Covers j f) (hg : Covers j g)
    (he : W.X.map f.op z = W.X.map g.op z) : f = g := by
  let Z : W.X.nonDegenerate (d+1) := ⟨z,hz⟩
  let X : W.X.nonDegenerate d := ⟨_,hx⟩
  rcases splitCover hf with h | ⟨f',h,rfl⟩ <;>
    rcases splitCover hg with h' | ⟨g',h',rfl⟩
  · exact W.X.unique_nonDegenerate_map _ f Z rfl g Z he
  · rw [← twice] at he
    exact (Nat.succ_ne_self d (W.X.unique_nonDegenerate_dim _ f Z rfl g' X he)).elim
  · rw [← twice] at he
    exact (Nat.succ_ne_self d (W.X.unique_nonDegenerate_dim _ g Z rfl f' X he.symm)).elim
  · rw [← twice,← twice] at he
    rw [W.X.unique_nonDegenerate_map _ f' X rfl g' X he]

private theorem coveredFace {d e : ℕ} {j : Fin (d+2)} (t : (Δ[d+1] : SSet.{u}) _⦋e⦌)
    (ho : t ∉ (SSet.horn (d+1) j).obj _) (hn : t ∉ (simplex (d+1) j).thin e) :
    ∃ h : e = d, SSet.stdSimplex.objEquiv t ≫ 𝟙 _ =
      (eqToHom (congrArg (fun i ↦ ⦋i⦌) h)) ≫ δ j := by
  let f := SSet.stdSimplex.objEquiv t
  have hm : Mono f := (SSet.stdSimplex.mem_nonDegenerate_iff_mono t).mp
    (fun h ↦ hn (Or.inl h))
  rcases splitCover ((covers_iff j t).mp ho) with h | ⟨g,hg,he⟩
  · have he : d+1 ≤ e := len_le_of_epi (SSet.stdSimplex.objEquiv t)
    exact (hn (Or.inr ⟨by omega,fun i _ ↦ epi_iff_surjective.mp h i⟩)).elim
  · change Mono (SSet.stdSimplex.objEquiv t) at hm
    rw [he] at hm
    haveI : Mono g := mono_of_mono g (δ j)
    have h₁ : e ≤ d := len_le_of_mono g
    have h₂ : d ≤ e := len_le_of_epi g
    have h : e = d := by omega
    subst e
    refine ⟨rfl,?_⟩
    rw [he,eq_id_of_mono g, Category.comp_id]
    rfl

private theorem buildCell {S : Region W} (hs : Stable S) {d : ℕ} (j : Fin (d+2))
    (z : W.X _⦋d+1⦌) (a : simplex (d+1) j ⟶ W)
    (ha : ∀ e (t : (Δ[d+1] : SSet.{u}) _⦋e⦌),
      a.val.app _ t = W.X.map (SSet.stdSimplex.objEquiv t).op z)
    (hn : W.X.map (δ j).op z ∉ S d)
    (hx : W.X.map (δ j).op z ∈ W.X.nonDegenerate d)
    (ho : ∀ i, i ≠ j → W.X.map (δ i).op z ∈ S d)
    (ht : W.X.map (δ j).op z ∈ W.thin d → ∀ i, W.X.map (δ i).op z ∈ W.thin d) :
    Cell W S j a := by
  refine ⟨Nat.succ_pos _,?_,?_,?_⟩
  · intro e t
    rw [ha]
    constructor
    · intro he
      by_contra h
      rcases splitCover ((covers_iff j t).mp h) with h | ⟨g,hg,ef⟩
      · exact hn (hs _ _ (back hs _ he) _ (δ j))
      · rw [ef,← twice] at he
        exact hn (back hs g he)
    · intro h
      obtain ⟨i,hi,hi'⟩ := (SSet.mem_horn_iff_notMem_range _ _).mp h
      obtain ⟨g,hg⟩ := factorSkip (SSet.stdSimplex.objEquiv t) i hi'
      rw [hg,← twice]
      exact hs _ _ (ho i hi) _ g
  · intro e t hu s hv he
    replace he := (ha e t).symm.trans (he.trans (ha e s))
    exact SSet.stdSimplex.objEquiv.injective (injCover z (otherND hs j z hn ho) hx _ _
      ((covers_iff j t).mp hu) ((covers_iff j s).mp hv) he)
  · by_cases h : W.X.map (δ j).op z ∈ W.thin d
    · have hd : 0 < d := by
        cases d with
        | zero => rw [W.noVertices] at h; exact h.elim
        | succ => exact Nat.succ_pos _
      right
      refine ⟨by omega,?_,?_⟩
      · intro e t hy
        by_cases hh : t ∈ (simplex (d+1) j).thin e
        · exact a.property e hh
        rcases hy with hy | ⟨he,hy|⟨hed,_⟩⟩
        · exact (hh (Or.inl hy)).elim
        · exact (hh (Or.inr ⟨he,hy⟩)).elim
        have heq : e = d := by omega
        subst e
        haveI : Mono (SSet.stdSimplex.objEquiv t) :=
          (SSet.stdSimplex.mem_nonDegenerate_iff_mono t).mp (fun hg ↦ hh (Or.inl hg))
        obtain ⟨i,hi⟩ := eq_δ_of_mono (SSet.stdSimplex.objEquiv t)
        erw [ha d t,hi]
        exact ht h i
      · intro e t ho' _
        by_cases hh : t ∈ (simplex (d+1) j).thin e
        · exact hh.imp_right fun h ↦ ⟨h.1,Or.inl h.2⟩
        obtain ⟨rfl,_⟩ := coveredFace t ho' hh
        exact Or.inr ⟨hd,Or.inr rfl⟩
    · left
      intro e t ho' hthin
      by_contra hh
      obtain ⟨rfl,he⟩ := coveredFace t ho' hh
      simp only [Category.comp_id,eqToHom_refl,Category.id_comp] at he
      erw [ha _ t,he] at hthin
      exact h hthin

/- The flag s orients both ordinals. The vertex near s r is the neighbor
of the omitted vertex edge s r in the direction of smaller score. -/

open SimplexCategory

private def edge {d : ℕ} (s : Bool) (p : Fin (d+1)) : Fin (d+2) :=
  if s then p.succ else p.castSucc

private def near {d : ℕ} (s : Bool) (p : Fin (d+1)) : Fin (d+2) :=
  if s then p.castSucc else p.succ

private def score {d : ℕ} (s : Bool) (p : Fin d) : ℕ :=
  if s then p.val else d - p.val - 1

private theorem distinct {d : ℕ} (s : Bool) (p : Fin (d+1)) : near s p ≠ edge s p := by
  cases s
  · exact ne_of_gt Fin.castSucc_lt_succ
  · exact ne_of_lt Fin.castSucc_lt_succ

private theorem skipNear {d : ℕ} (s : Bool) (p : Fin (d+1)) :
    (edge s p).succAbove p = near s p := by
  cases s
  · exact Fin.succAbove_of_le_castSucc _ _ le_rfl
  · exact Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ

private theorem collapse {d : ℕ} (s : Bool) (p : Fin (d+1)) :
    δ (edge s p) ≫ σ p = 𝟙 _ := by
  cases s
  · exact δ_comp_σ_self
  · exact δ_comp_σ_succ

private theorem sigmaEdge {d : ℕ} (s : Bool) (p : Fin (d+1)) : σ p (edge s p) = p := by
  cases s
  · exact Fin.predAbove_castSucc_self _
  · exact Fin.predAbove_succ_self _

private theorem sigmaNear {d : ℕ} (s : Bool) (p : Fin (d+1)) : σ p (near s p) = p := by
  cases s
  · exact Fin.predAbove_succ_self _
  · exact Fin.predAbove_castSucc_self _

private theorem scoreMono {d e : ℕ} (s : Bool) (f : ⦋d⦌ ⟶ ⦋e⦌) {i j : Fin (d+1)}
    (h : score s i ≤ score s j) : score s (f i) ≤ score s (f j) := by
  cases s
  · have hh : j ≤ i := by simp [score] at h; omega
    have hh' : f j ≤ f i := f.toOrderHom.monotone hh
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_left hh' _) _
  · exact f.toOrderHom.monotone (show i ≤ j from h)

private theorem scoreSkip {d : ℕ} (s : Bool) (i : Fin (d+2)) (t : Fin (d+1)) :
    score s t ≤ score s (i.succAbove t) ∧ score s (i.succAbove t) ≤ score s t + 1 := by
  rcases lt_or_ge t.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    cases s <;> simp [score] <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    cases s <;> simp [score] <;> omega

private theorem beforeEdge {d : ℕ} (s : Bool) (p : Fin (d+1)) :
    score s (near s p) = score s p ∧ score s (edge s p) = score s p + 1 := by
  cases s <;> simp [near,edge,score] <;> omega

private def patchRow {n d : ℕ} (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (a : Fin (d+1) → Fin (n+2)) (i : Fin (d+2)) : Fin (n+2) :=
  if i = edge s p then edge s r else a (σ p i)

private theorem patchSkip {n d : ℕ} (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (a : Fin (d+1) → Fin (n+2)) (t : Fin (d+1)) :
    patchRow s r p a ((edge s p).succAbove t) = a t := by
  unfold patchRow
  rw [if_neg (Fin.succAbove_ne _ _)]
  change a ((δ (edge s p) ≫ σ p) t) = a t
  rw [collapse]
  rfl

private theorem patchMono {n d : ℕ} (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (a : Fin (d+1) → Fin (n+2)) (ha : Monotone a) (hit : a p = near s r)
    (last : ∀ t, a t = near s r → score s t ≤ score s p) :
    Monotone (patchRow s r p a) := by
  intro i j hij
  rcases Fin.eq_self_or_eq_succAbove (edge s p) i with rfl | ⟨i,rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove (edge s p) j with rfl | ⟨j,rfl⟩
  · exact le_rfl
  · rw [patchSkip,patchRow,if_pos rfl]
    have hl := lt_of_le_of_ne hij (Fin.succAbove_ne _ _).symm
    have hj := (Fin.succAbove_lt_iff_castSucc_lt (edge s p) j).not.mp hl.not_gt
    cases s
    · have h : p ≤ j := by simp [edge] at hj; omega
      have := ha h
      rw [hit] at this
      exact Fin.castSucc_lt_succ.le.trans this
    · have h : p < j := by simp [edge] at hj; omega
      have hn : a j ≠ near true r := fun hj ↦ h.not_ge (last j hj)
      have := ha h.le
      rw [hit] at this
      exact Nat.succ_le_of_lt (show r.castSucc < a j from lt_of_le_of_ne this hn.symm)
  · rw [patchSkip,patchRow,if_pos rfl]
    have hi := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp (lt_of_le_of_ne hij (Fin.succAbove_ne _ _))
    cases s
    · have h : i < p := by simp [edge] at hi; omega
      have hn : a i ≠ near false r := by
        intro he
        have := last i he
        simp [score] at this
        omega
      have := ha h.le
      rw [hit] at this
      exact Nat.le_of_lt_succ (show (a i).val < r.val+1 from lt_of_le_of_ne this (fun h ↦ hn (Fin.ext h)))
    · have h : i ≤ p := by simp [edge] at hi; omega
      have := ha h
      rw [hit] at this
      exact this.trans Fin.castSucc_lt_succ.le
  · rw [patchSkip,patchSkip]
    exact ha ((Fin.succAboveOrderEmb _).le_iff_le.mp hij)

/- Choose the last occurrence of the neighbor across all letters.
Repeat the coefficient there and insert the omitted vertex in exactly
the letters which hit the neighbor at that row. -/

variable {J : Type u} {C : Strat.{u}} {n d e : ℕ} {s : Bool} {r : Fin (n+1)}

private abbrev Bx (J : Type u) (s : Bool) (r : Fin (n+1)) :=
  stratSum (fun _ : J ↦ simplex (n+1) (edge s r))
private abbrev Wx (J : Type u) (C : Strat.{u}) (s : Bool) (r : Fin (n+1)) :=
  space (Bx J s r) C
private abbrev Letter (J : Type u) (n d : ℕ) :=
  (_ : J) × (Δ[n+1] : SSet.{u}) _⦋d⦌
private abbrev Point (J : Type u) (C : Strat.{u}) (n d : ℕ) :=
  C.X _⦋d⦌ × Multiset (Letter J n d)
private def takeL (f : ⦋e⦌ ⟶ ⦋d⦌) (a : Letter J n d) : Letter J n e :=
  ⟨a.1,(Δ[n+1] : SSet.{u}).map f.op a.2⟩
private def takeP (f : ⦋e⦌ ⟶ ⦋d⦌) (x : Point J C n d) : Point J C n e :=
  (C.X.map f.op x.1, x.2.map (takeL f))

private def Hits (s : Bool) (r : Fin (n+1)) (x : Point J C n d) (i : Fin (d+1)) :=
  ∃ a ∈ x.2, a.2 i = near s r

private def Peak (s : Bool) (r : Fin (n+1)) (x : Point J C n d) (p : Fin (d+1)) :=
  Hits s r x p ∧ ∀ i, Hits s r x i → score s i ≤ score s p

private theorem peakExists {x : Point J C n d} (h : ∃ i, Hits s r x i) :
    ∃ p, Peak s r x p := by
  classical
  let T := Finset.univ.filter (Hits s r x)
  have ht : ∀ i, i ∈ T ↔ Hits s r x i := by simp [T]
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image T (score s) ⟨i,(ht _).mpr hi⟩
  exact ⟨p,(ht _).mp hp,fun t h ↦ hm t ((ht _).mpr h)⟩

private theorem hitsMap (x : Point J C n d) (f : ⦋e⦌ ⟶ ⦋d⦌) (t : Fin (e+1)) :
    Hits s r (takeP f x) t ↔ Hits s r x (f t) := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨b,hb,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,Multiset.mem_map.mpr ⟨a,ha,rfl⟩,h⟩

private def changeVal (s : Bool) (r : Fin (n+1)) (v : Fin (n+2)) :=
  if v = near s r then edge s r else v

private noncomputable def upL (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (a : Letter J n d) : Letter J n (d+1) := by
  classical
  exact if h : Monotone (patchRow s r p a.2) ∧ a.2 p = near s r then
    ⟨a.1,SSet.stdSimplex.objEquiv.symm
      (show ⦋d+1⦌ ⟶ ⦋n+1⦌ from SimplexCategory.Hom.mk ⟨_,h.1⟩)⟩
  else takeL (σ p) a

private noncomputable def up (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (x : Point J C n d) : Point J C n (d+1) :=
  (C.X.map (σ p).op x.1,x.2.map (upL s r p))

private theorem upSkip (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (a : Letter J n d) : takeL (δ (edge s p)) (upL s r p a) = a := by
  unfold upL
  split
  · exact Sigma.ext rfl (heq_of_eq (SSet.stdSimplex.ext _ _ (patchSkip s r p a.2)))
  · have h := twice (X := (Δ[n+1] : SSet.{u})) (σ p) (δ (edge s p)) a.2
    rw [collapse,op_id,CategoryTheory.Functor.map_id] at h
    exact Sigma.ext rfl (heq_of_eq h)

private theorem downUp (s : Bool) (r : Fin (n+1)) (p : Fin (d+1))
    (x : Point J C n d) : takeP (δ (edge s p)) (up s r p x) = x := by
  apply Prod.ext
  · change C.X.map _ (C.X.map _ _) = _
    rw [twice,collapse,op_id,CategoryTheory.Functor.map_id]
    rfl
  · change (x.2.map _).map _ = x.2
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun a _ ↦ show _ = id a from upSkip s r p a)).trans
      (Multiset.map_id _)

private theorem upAt {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p)
    {a : Letter J n d} (ha : a ∈ x.2) :
    (upL s r p a).2 (edge s p) = changeVal s r (a.2 p) := by
  unfold upL changeVal
  split
  · rename_i h
    rw [if_pos h.2]
    exact if_pos rfl
  · rename_i h
    have hn : a.2 p ≠ near s r := fun he ↦ h ⟨patchMono s r p a.2
      (SSet.stdSimplex.asOrderHom a.2).monotone he (fun t ht ↦ hp.2 t ⟨a,ha,ht⟩),he⟩
    rw [if_neg hn]
    change a.2 (σ p (edge s p)) = _
    rw [sigmaEdge]

/- Pulling back the paired simplex preserves the pairing when the two
distinguished rows and their order are preserved. -/

private theorem upNear (s : Bool) (r : Fin (n+1)) (p : Fin (d+1)) (a : Letter J n d) :
    (upL s r p a).2 (near s p) = a.2 p := by
  rw [← skipNear]
  exact congrArg (fun b : Letter J n d ↦ b.2 p) (upSkip s r p a)

private theorem topVal {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p)
    {a : Letter J n (d+1)} (ha : a ∈ (up s r p x).2) :
    a.2 (edge s p) = changeVal s r (a.2 (near s p)) := by
  obtain ⟨a,h,rfl⟩ := Multiset.mem_map.mp ha
  rw [upNear,upAt hp h]

private theorem peakUp {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p) :
    Peak s r (up s r p x) (near s p) := by
  have h (i : Fin (d+1)) : Hits s r (up s r p x) ((edge s p).succAbove i) ↔ Hits s r x i := by
    have he := hitsMap (s := s) (r := r) (up s r p x) (δ (edge s p)) i
    rw [downUp] at he
    exact he.symm
  constructor
  · rw [← skipNear,h]
    exact hp.1
  · intro t ht
    rcases Fin.eq_self_or_eq_succAbove (edge s p) t with rfl | ⟨i,rfl⟩
    · obtain ⟨a,ha,he⟩ := ht
      rw [topVal hp ha,changeVal] at he
      split at he
      · exact ((distinct s r) he.symm).elim
      · contradiction
    rw [← skipNear]
    exact scoreMono s (δ (edge s p)) (hp.2 i ((h i).mp ht))

private theorem scoreInj {m : ℕ} (s : Bool) : Function.Injective (@score m s) := by
  intro i j h
  apply Fin.ext
  cases s <;> simp [score] at h <;> omega

private theorem peakPre {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p)
    (f : ⦋e⦌ ⟶ ⦋d⦌) (q : Fin (e+1)) (hf : f q = p) (hm : Mono f) :
    Peak s r (takeP f x) q := by
  constructor
  · rw [hitsMap,hf]
    exact hp.1
  intro i hi
  have h := hp.2 _ ((hitsMap _ _ _).mp hi)
  rw [← hf] at h
  by_contra! hn
  have he := scoreInj s (h.antisymm (scoreMono s f hn.le))
  exact hn.ne (congrArg (score s) (SimplexCategory.mono_iff_injective.mp hm he).symm)

private theorem upComm {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p)
    {q : Fin (e+1)} (f : ⦋e⦌ ⟶ ⦋d+1⦌) (g : ⦋e+1⦌ ⟶ ⦋d+1⦌)
    (hq : Peak s r (takeP f (up s r p x)) q)
    (hf : f q = near s p) (hg : g (edge s q) = edge s p)
    (he : δ (edge s q) ≫ g = f) :
    up s r q (takeP f (up s r p x)) = takeP g (up s r p x) := by
  have he' (t : Fin (e+1)) : g ((edge s q).succAbove t) = f t :=
    congrArg (fun h : ⦋e⦌ ⟶ ⦋d+1⦌ ↦ h t) he
  apply Prod.ext
  · change C.X.map (σ q).op (C.X.map f.op (C.X.map (σ p).op x.1)) =
      C.X.map g.op (C.X.map (σ p).op x.1)
    rw [twice,twice,twice]
    have hh : σ q ≫ f ≫ σ p = g ≫ σ p := by
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro i
      change σ p (f (σ q i)) = σ p (g i)
      rcases Fin.eq_self_or_eq_succAbove (edge s q) i with rfl | ⟨i,rfl⟩
      · rw [sigmaEdge,hf,hg,sigmaNear,sigmaEdge]
      · rw [he']
        change σ p (f ((δ (edge s q) ≫ σ q) i)) = _
        rw [collapse]
        rfl
    rw [Category.assoc,hh]
  · let z := up s r p x
    change (z.2.map (takeL f)).map (upL s r q) = z.2.map (takeL g)
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a ha
    have ham : takeL f a ∈ (takeP f z).2 := Multiset.mem_map.mpr ⟨a,ha,rfl⟩
    have hh : (upL s r q (takeL f a)).1 = a.1 := by unfold upL; split <;> rfl
    refine Sigma.ext hh (heq_of_eq (SSet.stdSimplex.ext _ _ ?_))
    intro i
    change (upL s r q (takeL f a)).2 i = a.2 (g i)
    rcases Fin.eq_self_or_eq_succAbove (edge s q) i with rfl | ⟨i,rfl⟩
    · rw [upAt hq ham,hg,topVal hp ha]
      change changeVal s r (a.2 (f q)) = _
      rw [hf]
    · rw [he']
      exact congrArg (fun b : Letter J n e ↦ b.2 i) (upSkip s r q (takeL f a))

/- Require the domain to contain the partner of every simplex for
which a pivot exists. This includes degenerate simplices. -/

private abbrev hiMap (J : Type u) (s : Bool) (r : Fin (n+1)) :=
  stratSumMap (fun _ : J ↦ hornExtension.{u} (n+1) (edge s r))

private def Clean (s : Bool) (r : Fin (n+1)) (x : Point J C n d) :=
  ∀ a ∈ x.2, ∀ i, i ≠ edge s r → i ∈ Set.range a.2

private theorem cleanIff (s : Bool) (r : Fin (n+1)) (x : Point J C n d) :
    Clean s r x ↔ ¬hasOld (hiMap J s r) (d := d) x.2 := by
  constructor
  · rintro hc ⟨⟨j,a,ha⟩,hm⟩
    obtain ⟨i,hi,h⟩ := (SSet.mem_horn_iff_notMem_range a (edge s r)).mp ha
    exact h (hc ⟨j,a⟩ hm i hi)
  · rintro ho ⟨j,a⟩ hm i hi
    by_contra h
    exact ho ⟨⟨j,⟨a,(SSet.mem_horn_iff_notMem_range a _).mpr ⟨i,hi,h⟩⟩⟩,hm⟩

private theorem cleanBack {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r (up s r p x)) : Clean s r x := by
  intro a ha i hi
  obtain ⟨t,ht⟩ := hc (upL s r p a) (Multiset.mem_map.mpr ⟨a,ha,rfl⟩) i hi
  rcases Fin.eq_self_or_eq_succAbove (edge s p) t with rfl | ⟨t,rfl⟩
  · rw [upAt hp ha,changeVal] at ht
    split at ht
    · exact (hi ht.symm).elim
    · exact ⟨p,ht⟩
  · have h : (upL s r p a).2 ((edge s p).succAbove t) = a.2 t :=
      congrArg (fun b : Letter J n d ↦ b.2 t) (upSkip s r p a)
    exact ⟨t,h.symm.trans ht⟩

private def rule (J : Type u) (C : Strat.{u}) (s : Bool) (r : Fin (n+1)) :
    Rule (Wx J C s r) :=
  fun d x e y ↦ ∃ p : Fin (d+1), Peak s r (J := J) (C := C) x p ∧
    ∃ h : e = d+1, h ▸ (show Point J C n e from y) = up s r p (J := J) (C := C) x

private theorem closeRim (s : Bool) (r : Fin (n+1)) (J : Type u)
    (Q : Region C) (hq : Stable Q) (m : ℕ) :
    Closed (Wx J C s r) (rule J C s r) (rim (hiMap J s r) C Q m) := by
  rintro d x ⟨hl,ho⟩ e y ⟨p,hp,rfl,he⟩
  change Point J C n d at x
  change Point J C n (d+1) at y
  change y = up s r p x at he
  subst y
  refine ⟨(Multiset.card_map _ x.2).trans hl,?_⟩
  rcases ho with hc|ho
  · exact Or.inl (hq _ _ hc _ (σ p))
  · right
    by_contra h
    exact (cleanIff s r x).mp (cleanBack hp ((cleanIff s r _).mpr h)) ho

private theorem peakOfMissing {Q : Region C} {m : ℕ} {S : Region (Wx J C s r)}
    (hl : rim (hiMap J s r) C Q m ≤ S) {x : Point J C n d}
    (hw : x.2.card = m+1) (hn : x ∉ S d) : Clean s r x ∧ ∃ p, Peak s r x p := by
  have hc := (cleanIff s r x).mpr (fun h ↦ hn (hl d ⟨hw,Or.inr h⟩))
  have hne : x.2 ≠ 0 := by intro h; rw [h,Multiset.card_zero] at hw; omega
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨i,hi⟩ := hc _ ha _ (distinct s r)
  exact ⟨hc,peakExists ⟨i,a,ha,hi⟩⟩

private theorem closeUp {S : Region (Wx J C s r)}
    (hs : Closed _ (rule J C s r) S) {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hx : x ∈ S d) : up s r p x ∈ S (d+1) :=
  hs _ x hx _ _ ⟨p,hp,rfl,rfl⟩

private theorem coverUp {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p)
    (f : ⦋e⦌ ⟶ ⦋d+1⦌) (hf : Covers (edge s p) f)
    {q : Fin (e+1)} (hq : Peak s r (takeP f (up s r p x)) q) :
    ∃ g : ⦋e+1⦌ ⟶ ⦋d+1⦌, up s r q (takeP f (up s r p x)) = takeP g (up s r p x) := by
  have ht := peakUp hp
  obtain ⟨t,ht'⟩ := hf (near s p) (distinct s p)
  have ht'' := hq.2 t ((hitsMap _ f t).mpr (ht'.symm ▸ ht.1))
  have hfq : f q = near s p := by
    apply scoreInj s
    exact (ht.2 _ ((hitsMap _ f q).mp hq.1)).antisymm (by
      have h := scoreMono s f ht''
      change f t = near s p at ht'
      rw [ht'] at h
      exact h)
  have hm := patchMono s p q f.toOrderHom f.toOrderHom.monotone hfq
    (fun i hi ↦ hq.2 i ((hitsMap _ f i).mpr (hi.symm ▸ ht.1)))
  let g : ⦋e+1⦌ ⟶ ⦋d+1⦌ := SimplexCategory.Hom.mk ⟨_,hm⟩
  refine ⟨g,upComm hp f g hq hfq ?_ ?_⟩
  · exact if_pos rfl
  · exact SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ (patchSkip s p q f.toOrderHom))

/- Deleting the neighboring row decreases the pivot score. Deleting
any other row in the horn gives the partner of a smaller simplex. -/

private theorem pullPair {l : ℕ} (s : Bool) (p : Fin (l+2)) (i : Fin (l+3))
    (h₁ : i ≠ edge s p) (h₂ : i ≠ near s p) :
    ∃ q : Fin (l+1), i.succAbove (edge s q) = edge s p ∧
      i.succAbove (near s q) = near s p := by
  have h : i ≠ p.castSucc ∧ i ≠ p.succ := by
    cases s
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  suffices ∃ q : Fin (l+1), i.succAbove q.castSucc = p.castSucc ∧
      i.succAbove q.succ = p.succ by
    obtain ⟨q,hq,hq'⟩ := this
    cases s
    · exact ⟨q,hq,hq'⟩
    · exact ⟨q,hq',hq⟩
  have hval₁ : i.val ≠ p.val := fun he ↦ h.1 (Fin.ext he)
  have hval₂ : i.val ≠ p.val+1 := fun he ↦ h.2 (Fin.ext he)
  by_cases hi : i.val < p.val
  · let q : Fin (l+1) := ⟨p.val-1,by omega⟩
    refine ⟨q,?_,?_⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ p.val-1; omega)]
      apply Fin.ext
      change p.val-1+1 = p.val
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ p.val-1+1; omega)]
      apply Fin.ext
      change p.val-1+1+1 = p.val+1
      omega
  · let q : Fin (l+1) := ⟨p.val,by omega⟩
    refine ⟨q,?_,?_⟩
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by change p.val < i.val; omega)]
      rfl
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by change p.val+1 < i.val; omega)]
      rfl

private theorem awayFace {l : ℕ} {x : Point J C n (l+1)} {p : Fin (l+2)}
    (hp : Peak s r x p) (i : Fin (l+3)) (h₁ : i ≠ edge s p) (h₂ : i ≠ near s p) :
    ∃ (y : Point J C n l) (q : Fin (l+1)), Peak s r y q ∧ y.2.card = x.2.card ∧
      up s r q y = takeP (δ i) (up s r p x) := by
  obtain ⟨q,hg,hg'⟩ := pullPair s p i h₁ h₂
  let f := δ (edge s q) ≫ δ i
  have hf : f q = near s p := by
    change i.succAbove ((edge s q).succAbove q) = _
    rw [skipNear,hg']
  have hq := peakPre (peakUp hp) f q hf (by unfold f; infer_instance)
  refine ⟨_,q,hq,?_,upComm hp f (δ i) hq hf hg rfl⟩
  change ((x.2.map _).map _).card = _
  rw [Multiset.card_map,Multiset.card_map]

private theorem nearScore {x : Point J C n d} {p q : Fin (d+1)}
    (hp : Peak s r x p) (hq : Peak s r (takeP (δ (near s p)) (up s r p x)) q) :
    score s q < score s p := by
  have hb := (peakUp hp).2 _ ((hitsMap _ _ _).mp hq.1)
  change score s ((near s p).succAbove q) ≤ score s (near s p) at hb
  have hl := lt_of_le_of_ne hb (fun h ↦ Fin.succAbove_ne _ _ (scoreInj s h))
  rw [(beforeEdge s p).1] at hl
  exact lt_of_le_of_lt (scoreSkip s _ _).1 hl

private theorem allFaces {Q : Region C} {m : ℕ} {S : Region (Wx J C s r)}
    (hl : rim (hiMap J s r) C Q m ≤ S) (hs : Closed _ (rule J C s r) S)
    {x : Point J C n d} {p : Fin (d+1)} (hp : Peak s r x p) (hw : x.2.card = m+1)
    (hd : ∀ l, l < d → ∀ y : Point J C n l, y.2.card = m+1 → y ∈ S l)
    (hmin : ∀ y : Point J C n d, y.2.card = m+1 → y ∉ S d →
      ∀ q, Peak s r y q → score s p ≤ score s q)
    (i : Fin (d+2)) (hi : i ≠ edge s p) : takeP (δ i) (up s r p x) ∈ S d := by
  by_cases he : i = near s p
  · subst i
    by_contra hn
    have hw' : (takeP (δ (near s p)) (up s r p x)).2.card = m+1 := by
      change ((x.2.map _).map _).card = _
      rw [Multiset.card_map,Multiset.card_map,hw]
    obtain ⟨_,q,hq⟩ := peakOfMissing hl hw' hn
    exact (nearScore hp hq).not_ge (hmin _ hw' hn q hq)
  cases d with
  | zero =>
    have h₁ : i.val ≠ (edge s p).val := fun h ↦ hi (Fin.ext h)
    have h₂ : i.val ≠ (near s p).val := fun h ↦ he (Fin.ext h)
    cases s <;> simp [near,edge] at h₁ h₂ <;> omega
  | succ l =>
    obtain ⟨y,q,hq,hy,heq⟩ := awayFace hp i hi he
    rw [← heq]
    exact closeUp hs hq (hd _ (Nat.lt_succ_self l) y (hy.trans hw))

/- A monotone map injective on the selected rows cannot omit an
adjacent value if the selection contains the adjacent rows. -/

private theorem across {m l : ℕ} (g : Fin (m+1) → Fin (l+1)) (hg : Monotone g)
    (f : Fin (e+1) → Fin (m+1)) (hi : Function.Injective (g ∘ f))
    (b : Fin (m+1)) (h : ∀ a, Nat.dist a.val b.val ≤ 1 → a ∈ Set.range f)
    (j : Fin (l+1)) (hj : Nat.dist j.val (g b).val ≤ 1) (hit : j ∈ Set.range g) :
    j ∈ Set.range (g ∘ f) := by
  obtain ⟨t,ht⟩ := hit
  obtain ⟨u,hu⟩ := h b (by simp [Nat.dist])
  have aux (a : Fin (m+1)) (ha : Nat.dist a.val b.val ≤ 1) (hne : a.val ≠ b.val)
      (hb : g a = j ∨ g a = g b) : j ∈ Set.range (g ∘ f) := by
    obtain ⟨v,hv⟩ := h a ha
    rcases hb with hb | hb
    · exact ⟨v,by simp only [Function.comp_apply,hv,hb]⟩
    · have he := hi (show (g ∘ f) v = (g ∘ f) u by simp only [Function.comp_apply,hv,hu,hb])
      exact (hne (congrArg Fin.val (hv.symm.trans ((congrArg f he).trans hu)))).elim
  unfold Nat.dist at hj
  rcases lt_trichotomy t b with hlt|rfl|hlt
  · let a : Fin (m+1) := ⟨b.val-1,by omega⟩
    apply aux a (by unfold Nat.dist; dsimp [a]; omega) (by dsimp [a]; omega)
    have h₁ : g t ≤ g a := hg (by change t.val ≤ b.val-1; omega)
    have h₂ : g a ≤ g b := hg (by change b.val-1 ≤ b.val; omega)
    rw [ht] at h₁
    have h' : (g a).val = j.val ∨ (g a).val = (g b).val := by omega
    exact h'.imp Fin.ext Fin.ext
  · exact ⟨u,by simp only [Function.comp_apply,hu,ht]⟩
  · let a : Fin (m+1) := ⟨b.val+1,by omega⟩
    apply aux a (by unfold Nat.dist; dsimp [a]; omega) (by dsimp [a]; omega)
    have h₁ : g a ≤ g t := hg (by change b.val+1 ≤ t.val; omega)
    have h₂ : g b ≤ g a := hg (by change b.val ≤ b.val+1; omega)
    rw [ht] at h₁
    have h' : (g a).val = j.val ∨ (g a).val = (g b).val := by omega
    exact h'.imp Fin.ext Fin.ext

private theorem letterMark {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r x)
    (t : (Δ[d+1] : SSet.{u}) _⦋e⦌) (he : 0 < e) (ht : admissible (edge s p) t)
    {a : Letter J n d} (ha : a ∈ x.2) :
    (takeL (SSet.stdSimplex.objEquiv t) (upL s r p a)).2 ∈ (simplex (n+1) (edge s r)).thin e := by
  let b := upL s r p a
  let y := (takeL (SSet.stdSimplex.objEquiv t) b).2
  by_cases hy : y ∈ (Δ[n+1] : SSet.{u}).degenerate e
  · exact Or.inl hy
  have hi : Function.Injective (b.2 ∘ t) :=
    SimplexCategory.mono_iff_injective.mp
      ((SSet.stdSimplex.mem_nonDegenerate_iff_mono y).mp (fun h ↦ hy h))
  have hbe : b.2 (edge s p) = edge s r := by
    have h : b.2 (edge s p) = changeVal s r (a.2 p) := upAt hp ha
    rw [h,changeVal]
    split
    · rfl
    · rename_i hn
      obtain ⟨u,hu⟩ := ht (edge s p) (by simp [Nat.dist])
      obtain ⟨v,hv⟩ := ht (near s p) (by cases s <;> simp [Nat.dist,near,edge])
      rw [changeVal,if_neg hn] at h
      have heq : (b.2 ∘ t) v = (b.2 ∘ t) u := by
        change b.2 (t v) = b.2 (t u)
        rw [hv,hu,h]
        exact upNear s r p a
      exact ((distinct s p) (hv.symm.trans ((congrArg (fun i ↦ t i) (hi heq)).trans hu))).elim
  refine Or.inr ⟨he,?_⟩
  intro j hj
  apply across b.2 (SSet.stdSimplex.asOrderHom b.2).monotone t hi (edge s p) ht j
  · rwa [hbe]
  by_cases h : j = edge s r
  · exact ⟨_,hbe.trans h.symm⟩
  obtain ⟨i,hi⟩ := hc _ ha j h
  exact ⟨(edge s p).succAbove i,
    (congrArg (fun c : Letter J n d ↦ c.2 i) (upSkip s r p a)).trans hi⟩

private theorem thinDim (a : (Δ[n+1] : SSet.{u}) _⦋d⦌)
    (h : ∀ i, i ≠ edge s r → i ∈ Set.range a)
    (ha : a ∈ (simplex (n+1) (edge s r)).thin d) : n+1 ≤ d := by
  have hc : Covers (edge s r) (SSet.stdSimplex.objEquiv a) := h
  rcases splitCover hc with hh | ⟨g,hg,he⟩
  · exact len_le_of_epi (SSet.stdSimplex.objEquiv a)
  have hle : n ≤ d := len_le_of_epi g
  by_contra! hn
  have hn' : d = n := by omega
  subst d
  rw [eq_id_of_epi g,Category.id_comp] at he
  rcases ha with ha|⟨_,ha⟩
  · have hm : Mono (SSet.stdSimplex.objEquiv a) := by rw [he]; infer_instance
    exact (SSet.stdSimplex.mem_nonDegenerate_iff_mono a).mpr hm ha
  · obtain ⟨t,ht⟩ := ha (edge s r) (by simp [Nat.dist])
    change SSet.stdSimplex.objEquiv a t = edge s r at ht
    rw [he] at ht
    exact Fin.succAbove_ne _ _ ht

private theorem thinLarge (a : (Δ[n+1] : SSet.{u}) _⦋d⦌) (k : Fin (n+2))
    (hd : n+1 ≤ d) : a ∈ (simplex (n+1) k).thin d := by
  by_cases h : a ∈ (Δ[n+1] : SSet.{u}).degenerate d
  · exact Or.inl h
  have hm : Mono (SSet.stdSimplex.objEquiv a) :=
    (SSet.stdSimplex.mem_nonDegenerate_iff_mono a).mp (fun hh ↦ h hh)
  have hle : d ≤ n+1 := len_le_of_mono (SSet.stdSimplex.objEquiv a)
  have he := hle.antisymm hd
  subst d
  refine Or.inr ⟨Nat.succ_pos _,?_⟩
  intro i _
  refine ⟨i,?_⟩
  change SSet.stdSimplex.objEquiv a i = i
  rw [eq_id_of_mono (SSet.stdSimplex.objEquiv a)]
  rfl

private theorem evaluate {X : SSet.{u}} {m l : ℕ} (x : X _⦋l⦌) (t : (Δ[l] : SSet.{u}) _⦋m⦌) :
    (SSet.yonedaEquiv.symm x).app _ t = X.map (SSet.stdSimplex.objEquiv t).op x := by
  obtain ⟨f,rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm,Equiv.apply_symm_apply]

private theorem applyThin {D : Strat.{u}} {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (x : D.X _⦋l⦌)
    (h : SSet.stdSimplex.objEquiv.symm f ∈ (Δ[l] : SSet.{u}).degenerate m) :
    D.X.map f.op x ∈ D.thin m := by
  have h' := D.degenerate m (map_degenerate (SSet.yonedaEquiv.symm x) h)
  erw [evaluate (X := D.X) x,Equiv.apply_symm_apply] at h'
  exact h'

private theorem upMarks {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r x)
    (t : (Δ[d+1] : SSet.{u}) _⦋e⦌) (he : 0 < e) (ht : admissible (edge s p) t) :
    takeP (SSet.stdSimplex.objEquiv t) (up s r p x) ∈ (Wx J C s r).thin e := by
  refine ⟨?_,he,?_⟩
  · change C.X.map _ (C.X.map _ _) ∈ _
    rw [twice]
    exact applyThin (D := C) _ x.1 (admissible_projection_degenerate p
      (by cases s; exact Or.inl rfl; exact Or.inr rfl) t ht)
  intro a ha
  change a ∈ ((x.2.map (upL s r p)).map (takeL (SSet.stdSimplex.objEquiv t))) at ha
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hv
  exact letterMark hp hc t he ht hb

private theorem faceMarks {x : Point J C n d} {p : Fin (d+1)}
    (hc : Clean s r x) (hx : x ∈ (Wx J C s r).thin d) (i : Fin (d+2)) :
    takeP (δ i) (up s r p x) ∈ (Wx J C s r).thin d := by
  refine ⟨?_,hx.2.1,?_⟩
  · change C.X.map _ (C.X.map _ _) ∈ _
    rw [twice]
    by_cases h : Mono (δ i ≫ σ p)
    · rw [eq_id_of_mono (δ i ≫ σ p),op_id,C.X.map_id]
      exact hx.1
    exact applyThin (D := C) _ x.1 ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mpr
      (fun hh ↦ h ((SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono _).mp hh)))
  intro a ha
  change a ∈ ((x.2.map (upL s r p)).map (takeL (δ i))) at ha
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hv
  exact thinLarge _ _ (thinDim b.2 (hc b hb) (hx.2.2 b hb))

private noncomputable def chart {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r x) :
    simplex (d+1) (edge s p) ⟶ Wx J C s r :=
  ⟨SSet.yonedaEquiv.symm (up s r p x),by
    intro e t ht
    rcases ht with h|⟨he,ht⟩
    · exact (Wx J C s r).degenerate _ (map_degenerate _ h)
    erw [evaluate (X := (Wx J C s r).X) (up s r p x) t]
    exact upMarks hp hc t he ht⟩

/- Minimize first the missing dimension and then the pivot score.
The characteristic map adds a whole pair with all its degeneracies. -/

private theorem chartEq {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r x) (e : ℕ)
    (t : (Δ[d+1] : SSet.{u}) _⦋e⦌) :
    (chart hp hc).val.app _ t = takeP (SSet.stdSimplex.objEquiv t) (up s r p x) :=
  evaluate (X := (Wx J C s r).X) (up s r p x) t

private theorem chartClosed {S : Region (Wx J C s r)}
    (hs : Closed _ (rule J C s r) S) {x : Point J C n d} {p : Fin (d+1)}
    (hp : Peak s r x p) (hc : Clean s r x)
    (hcell : Cell _ S (edge s p) (chart hp hc)) :
    Closed _ (rule J C s r) (imagePlus S (chart hp hc)) := by
  rintro e y (hy | ⟨t,rfl⟩) l z hz
  · exact Or.inl (hs _ _ hy _ _ hz)
  by_cases ht : t ∈ (SSet.horn (d+1) (edge s p)).obj (op ⦋e⦌)
  · exact Or.inl (hs _ _ ((hcell.boundary e t).mpr ht) _ _ hz)
  rcases hz with ⟨q,hq,rfl,he⟩
  change Point J C n (e+1) at z
  change z = up s r q (J := J) (C := C) ((chart hp hc).val.app _ t) at he
  erw [chartEq hp hc e t] at hq he
  obtain ⟨g,hg⟩ := coverUp hp _ ((covers_iff _ _).mp ht) hq
  refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm g,?_⟩
  erw [chartEq hp hc,Equiv.apply_symm_apply]
  exact (he.trans hg).symm

private theorem lowND {m : ℕ} {S : Region (Wx J C s r)}
    (hs : Stable S) {x : Point J C n d} (hw : x.2.card = m+1) (hn : x ∉ S d)
    (hd : ∀ l, l < d → ∀ y : Point J C n l, y.2.card = m+1 → y ∈ S l) :
    x ∈ (Wx J C s r).X.nonDegenerate d := by
  rintro ⟨l,hlt,f,y,he⟩
  change Point J C n l at y
  change takeP f y = x at he
  subst x
  change (y.2.map (takeL f)).card = m+1 at hw
  rw [Multiset.card_map] at hw
  exact hn (hs _ _ (hd l hlt y hw) _ f)

private theorem shellAt (J : Type u) (s : Bool) (r : Fin (n+1)) :
    HornShells (hiMap J s r) := by
  classical
  intro C Q hQ m
  let W := Wx J C s r
  refine ⟨rule J C s r,closeRim s r J Q (fun d x hx e f ↦ hQ d e f x hx) m,?_⟩
  intro S hl hu hs hst hn
  let Missing (d : ℕ) (x : Point J C n d) := x.2.card = m+1 ∧ x ∉ S d
  have miss : ∃ d, ∃ x : Point J C n d, Missing d x := by
    by_contra h
    exact hn (fun d x hx ↦ by by_contra h'; exact h ⟨d,x,hx,h'⟩)
  let d := Nat.find miss
  have hd (l : ℕ) (hlt : l < d) (y : Point J C n l) (hy : y.2.card = m+1) : y ∈ S l := by
    by_contra h
    exact Nat.find_min miss hlt ⟨y,hy,h⟩
  let P (a : ℕ) := ∃ x : Point J C n d, Missing d x ∧
    ∃ p, Peak s r x p ∧ score s p = a
  have ep : ∃ a, P a := by
    obtain ⟨x,hx,hn⟩ := Nat.find_spec miss
    obtain ⟨_,p,hp⟩ := peakOfMissing hl hx hn
    exact ⟨_,x,⟨hx,hn⟩,p,hp,rfl⟩
  obtain ⟨x,⟨hw,hx⟩,p,hp,he⟩ := Nat.find_spec ep
  have hc := (peakOfMissing hl hw hx).1
  have hoff := allFaces hl hs hp hw hd (fun y hy hny q hq ↦
    he.trans_le (Nat.find_min' ep ⟨y,⟨hy,hny⟩,q,hq,rfl⟩))
  have hc' : Cell W S (edge s p) (chart hp hc) := by
    apply buildCell hst _ (up s r p x) _ (chartEq hp hc)
    · change takeP (δ (edge s p)) (up s r p x) ∉ S d
      rwa [downUp]
    · change takeP (δ (edge s p)) (up s r p x) ∈ W.X.nonDegenerate d
      rw [downUp]
      exact lowND hst hw hx hd
    · exact hoff
    · change takeP (δ (edge s p)) (up s r p x) ∈ W.thin d → _
      rw [downUp]
      exact fun h i ↦ faceMarks hc h i
  refine ⟨d+1,edge s p,chart hp hc,hc',?_,chartClosed hs hp hc hc',?_⟩
  · rintro e y (hy|⟨t,rfl⟩)
    · exact hu _ hy
    erw [chartEq hp hc e t]
    change ((x.2.map (upL s r p)).map (takeL (SSet.stdSimplex.objEquiv t))).card = m+1
    rw [Multiset.card_map,Multiset.card_map,hw]
  · intro h
    let t := thinnessFace.{u} d (edge s p)
    have ht : t ∉ (SSet.horn (d+1) (edge s p)).obj _ :=
      (SSet.objEquiv_symm_δ_notMem_horn_iff _ _).mpr rfl
    exact ht ((hc'.boundary d t).mp (h d (Or.inr ⟨t,rfl⟩)))

end Shell

private theorem symmetric_horn_shells (n : ℕ) (k : Fin (n+2)) (J : Type u) :
    Shell.HornShells (stratSumMap (fun _ : J ↦ hornExtension.{u} (n+1) k)) := by
  obtain ⟨r,hr,_⟩ := thinness_degeneracy_index k
  rcases hr with rfl | rfl
  · exact Shell.shellAt J false r
  · exact Shell.shellAt J true r

private theorem symmetric_horn (n : ℕ) (k : Fin (n+2)) (J : Type u) :
    PowerExtension (stratSumMap (fun _ : J ↦ hornExtension.{u} (n+1) k)) := by
  exact Shell.power (symmetric_horn_shells n k J)


private theorem horn_step [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} StratCommMon.{u}]
    (n : ℕ) (k : Fin (n+2)) (X : StratCommMon.{u}) :
    trivialCofibrations Strat (forgetMonoid.map
      ((stepIn (freeMarked.map (hornExtension (n+1) k))).app X)) := by
  let i (_ : PUnit.{u+1}) := hornExtension.{u} (n+1) k
  have h : ((freeFamily i).coproducts.{u}).pushouts ≤
      (trivialCofibrations Strat).inverseImage forgetMonoid := by
    apply freePushouts_le_of_sum
    intro J tag Y T g a b sq
    apply WordCell.pushout_trivial hv sq
    · apply stratSumMap_mono
      intro j
      apply (stratMono_iff_underlying _).mpr
      exact inferInstanceAs (Mono (SSet.horn.{u} (n+1) k).ι)
    · rintro d ⟨j,x⟩ hx
      exact hx
    · exact symmetric_horn n k J
  exact h _ (single_step_pushout _ (freeFamily i) (MorphismProperty.ofHoms.mk PUnit.unit) X)

private theorem transferData [V : ModelCategory Strat.{u}] (hv : IsVerity V)
    [HasColimitsOfSize.{u,u} StratCommMon.{u}] :
      ∀ (C D : Strat.{u}) (j : C ⟶ D), trivialCofibrations Strat j →
        ∀ (X T : StratCommMon.{u}) (g : freeMarked.obj C ⟶ X)
          (a : freeMarked.obj D ⟶ T) (b : X ⟶ T),
          IsPushout (freeMarked.map j) g a b → weakEquivalences Strat (forgetMonoid.map b) := by
  obtain ⟨R, η, hη, hR⟩ := monoidReplacement hv (horn_step hv)
  intro C D j hj X T g a b sq
  exact weak_free_pushout hv R η hη hR hj sq

private theorem transferToInternal [V : ModelCategory Strat.{u}] (hv : IsVerity V) :
    ∃ M : ModelCategory (CommMon Strat.{u}),
      letI := M
      weakEquivalences (CommMon Strat.{u}) =
        (weakEquivalences Strat.{u}).inverseImage (CommMon.forget Strat.{u}) ∧
      fibrations (CommMon Strat.{u}) =
        (fibrations Strat.{u}).inverseImage (CommMon.forget Strat.{u}) := by
  letI : HasLimitsOfSize.{u, u} StratCommMon.{u} := markedMonoidLimits
  letI : HasColimitsOfSize.{u, u} StratCommMon.{u} := markedMonoidColimits
  letI : HasFiniteLimits StratCommMon.{u} := hasFiniteLimits_of_hasLimitsOfSize _
  letI : HasFiniteColimits StratCommMon.{u} := hasFiniteColimits_of_hasColimitsOfSize _
  let F := (fibrations Strat.{u}).inverseImage forgetMonoid
  let W := (weakEquivalences Strat.{u}).inverseImage forgetMonoid
  letI : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  letI : HasColimitsOfSize.{u,u} Strat.{u} := stratColimits
  letI : IsLocallyPresentable.{u} Strat.{u} :=
    ⟨Cardinal.aleph0, inferInstance, stratLocallyPresentable⟩
  have hp := transferData hv
  obtain ⟨I, A, B, i, hi⟩ := smallGeneratingFamily hv (solutionsForWeak hv)
  letI : IsLocallyPresentable.{u} StratCommMon.{u} :=
    ⟨Cardinal.aleph0, inferInstance, localPresentation⟩
  letI : MorphismProperty.HasSmallObjectArgument.{u} (freeFamily i) :=
    familySmallArgument (fun t ↦ freeMarked.map (i t))
  have he : (freeFamily i).rlp = F := freeFamily_rlp i hi
  haveI : MorphismProperty.HasFactorization F.llp F := by
    rw [← he]
    infer_instance
  haveI : MorphismProperty.HasFactorization (F ⊓ W).llp (F ⊓ W) := by
    have ht : F ⊓ W = stratMonomorphisms.rlp.inverseImage forgetMonoid := by
      change (trivialFibrations Strat).inverseImage forgetMonoid =
        (MorphismProperty.monomorphisms Strat).rlp.inverseImage forgetMonoid
      rw [← cofibrations_rlp, hv.1]
    rw [ht]
    exact transferredTrivialFibrationsFactorization
  have ha : F.llp ≤ W := by
    rw [← he]
    exact cellAcyclicity i (freeCellStep hv i hi hp)
  letI : ModelCategory StratCommMon.{u} := modelOfAcyclicity F W ha
  letI := levelEquivalence.{u}
  exact ⟨inverseModel levelFunctor, rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_484489.main :=
  fun V hv ↦ @transferToInternal V hv

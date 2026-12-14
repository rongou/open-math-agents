import OMAStatements.S_mo_441900

open OMA.S_mo_441900
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace Counter

abbrev D := (Discrete Bool)ᵒᵖ
abbrev M := D ⥤ Type

def Supported (X : M) : Prop := ∃ d : D, Nonempty (X.obj d)

lemma supported_map {X Y : M} (f : X ⟶ Y) : Supported X → Supported Y := by
  rintro ⟨d, ⟨x⟩⟩
  exact ⟨d, ⟨f.app d x⟩⟩

def emptyHom {X Y : M} (h : ¬ Supported X) : X ⟶ Y where
  app d := ↾fun x => (h ⟨d, ⟨x⟩⟩).elim
  naturality d e f := by
    ext x
    exact (h ⟨d, ⟨x⟩⟩).elim

lemma emptyHom_ext {X Y : M} (h : ¬ Supported X) (f g : X ⟶ Y) : f = g := by
  ext d x
  exact (h ⟨d, ⟨x⟩⟩).elim

instance modelWeak : CategoryWithWeakEquivalences M where
  weakEquivalences := fun X Y _ => Supported X ↔ Supported Y

instance modelFib : CategoryWithFibrations M where
  fibrations := fun X _ f => IsIso f ∨ ¬ Supported X

instance modelCof : CategoryWithCofibrations M where
  cofibrations := ⊤

lemma w_iff {X Y : M} (f : X ⟶ Y) :
    WeakEquivalence f ↔ (Supported X ↔ Supported Y) := by
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

lemma f_iff {X Y : M} (f : X ⟶ Y) :
    Fibration f ↔ (IsIso f ∨ ¬ Supported X) := by
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

lemma tf_iso {X Y : M} (f : X ⟶ Y) (hw : WeakEquivalence f)
    (hf : Fibration f) : IsIso f := by
  rcases (f_iff f).mp hf with h | h
  · exact h
  have hy : ¬ Supported Y := fun hy => h ((w_iff f).mp hw |>.mpr hy)
  exact ⟨⟨emptyHom hy, emptyHom_ext h _ _, emptyHom_ext hy _ _⟩⟩

lemma lift_aux {X Y A B : M} {i : X ⟶ Y} {p : A ⟶ B}
    (hi : WeakEquivalence i) (hp : Fibration p) : HasLiftingProperty i p := by
  rcases (f_iff p).mp hp with h | h
  · let _ := h
    infer_instance
  constructor
  intro u v sq
  have hx : ¬ Supported X := fun hx => h (supported_map u hx)
  have hy : ¬ Supported Y := fun hy => hx ((w_iff i).mp hi |>.mpr hy)
  exact ⟨⟨⟨emptyHom hy, emptyHom_ext hx _ _, emptyHom_ext hy _ _⟩⟩⟩

noncomputable instance model : ModelCategory M where
  categoryWithFibrations := modelFib
  categoryWithCofibrations := modelCof
  categoryWithWeakEquivalences := modelWeak
  cm2 := by
    refine { toIsStableUnderComposition := ⟨?_⟩
             toHasOfPostcompProperty := ⟨?_⟩
             toHasOfPrecompProperty := ⟨?_⟩ }
    · intro X Y Z f g hf hg
      exact Iff.trans hf hg
    · intro X Y Z f g h₁ h₂
      exact Iff.trans h₂ (Iff.symm h₁)
    · intro X Y Z f g h₁ h₂
      exact Iff.trans (Iff.symm h₁) h₂
  cm3a := by
    constructor
    intro X Y Z W f g h hg
    change Supported Z ↔ Supported W at hg
    change Supported X ↔ Supported Y
    exact ⟨fun hx => supported_map h.r.right (hg.mp (supported_map h.i.left hx)),
      fun hy => supported_map h.r.left (hg.mpr (supported_map h.i.right hy))⟩
  cm3b := by
    constructor
    intro X Y Z W f g h hg
    change IsIso g ∨ ¬ Supported Z at hg
    change IsIso f ∨ ¬ Supported X
    rcases hg with hg | hg
    · left
      let hs : (MorphismProperty.isomorphisms M).IsStableUnderRetracts := inferInstance
      exact hs.of_retract h hg
    · exact Or.inr fun hx => hg (supported_map h.i.left hx)
  cm3c := by
    constructor
    intros
    trivial
  cm4a := by
    intro A B X Y i p _ hi hp
    exact lift_aux hi hp
  cm4b := by
    intro A B X Y i p _ hp hw
    have := tf_iso p hw hp
    infer_instance
  cm5a := by
    constructor
    intro X Y f
    classical
    by_cases hw : Supported X ↔ Supported Y
    · exact ⟨⟨Y, f, 𝟙 Y, by simp, ⟨trivial, hw⟩, Or.inl (by infer_instance)⟩⟩
    · have hx : ¬ Supported X := fun hx => hw ⟨supported_map f, fun _ => hx⟩
      exact ⟨⟨X, 𝟙 X, f, by simp, ⟨trivial, Iff.rfl⟩, Or.inr hx⟩⟩
  cm5b := by
    constructor
    intro X Y f
    exact ⟨⟨Y, f, 𝟙 Y, by simp, trivial, ⟨Or.inl (by infer_instance), Iff.rfl⟩⟩⟩

def family (P : Bool → Prop) : M where
  obj d := Subtype (fun _ : Unit => P d.unop.as)
  map {d e} f := ↾fun x => ⟨(), by
    have h := @Discrete.eq_of_hom Bool e.unop d.unop f.unop
    rw [h]
    exact x.property⟩
  map_id d := by ext x
  map_comp f g := by ext x

abbrev X₀ := family (fun b => b = false)
abbrev X₁ := family (fun b => b = true)
abbrev Zero := family (fun _ => False)
abbrev One := family (fun _ => True)

lemma support₀ : Supported X₀ :=
  ⟨Opposite.op (Discrete.mk false), ⟨⟨(), rfl⟩⟩⟩

lemma support₁ : Supported X₁ :=
  ⟨Opposite.op (Discrete.mk true), ⟨⟨(), rfl⟩⟩⟩

lemma supportOne : Supported One :=
  ⟨Opposite.op (Discrete.mk true), ⟨⟨(), trivial⟩⟩⟩

lemma notSupportZero : ¬ Supported Zero := by
  rintro ⟨d, ⟨x⟩⟩
  exact x.property

def toOne (X : M) : X ⟶ One where
  app d := ↾fun _ => ⟨(), trivial⟩
  naturality d e f := by
    ext x
    exact Subtype.ext (Subsingleton.elim _ _)

lemma toOne_ext {X : M} (f g : X ⟶ One) : f = g := by
  ext d x
  exact Subtype.ext (Subsingleton.elim _ _)

def theory : FinitaryAlgebraicTheory where
  sig :=
    { SortIdx := Fin 3
      Op := Unit
      arity := fun _ => 2
      dom := fun _ i => i.castSucc
      cod := fun _ => 2 }
  EqIdx := Empty
  eqs e := e.elim

def carriers : Fin 3 → M := Fin.cases X₀ (Fin.cases X₁ (fun _ => Zero))

noncomputable def algA : Algebra theory M where
  carrier := carriers
  op o := emptyHom (by
    rintro ⟨d, ⟨x⟩⟩
    have p : d.unop.as = false :=
      ((Pi.π (fun i : Fin 2 => carriers i.castSucc) 0).app d x).property
    have q : d.unop.as = true :=
      ((Pi.π (fun i : Fin 2 => carriers i.castSucc) 1).app d x).property
    exact Bool.false_ne_true (p.symm.trans q))
  eq_holds e := e.elim

noncomputable def algB : Algebra theory M where
  carrier := fun _ => One
  op _ := toOne _
  eq_holds e := e.elim

noncomputable def algMap : algA ⟶ algB where
  hom _ := toOne _
  map_op _ := toOne_ext _ _

lemma topos : IsGrothendieckTopos M := by
  exact ⟨Discrete Bool, inferInstance, ⊥, ⟨(sheafBotEquivalence Type).symm⟩⟩

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441900.main) := by
  classical
  intro h
  have ht := h M topos theory
  obtain ⟨algModel, hw, hf⟩ := ht
  let _ := algModel
  have fact : (trivialCofibrations (Algebra theory M)).HasFactorization
      (fibrations (Algebra theory M)) := inferInstance
  obtain ⟨factor⟩ := fact
  obtain ⟨F⟩ := factor algMap
  have hi : WeakEquivalence F.i := ⟨F.hi.2⟩
  have hp : Fibration F.p := ⟨F.hp⟩
  have hout : ¬ Supported (F.Z.carrier (2 : Fin 3)) :=
    fun h => notSupportZero (((w_iff (F.i.hom (2 : Fin 3))).mp ((hw F.i).mp hi (2 : Fin 3))).mpr h)
  have hinputs (i : Fin 2) : Supported (algA.carrier i.castSucc) := by
    fin_cases i
    · exact support₀
    · exact support₁
  have hiso (i : Fin 2) : IsIso (F.p.hom i.castSucc) := by
    have hs := supported_map (F.i.hom i.castSucc) (hinputs i)
    exact ((f_iff _).mp ((hf F.p).mp hp i.castSucc)).resolve_right (fun hn => hn hs)
  let legs (i : Fin 2) : Counter.One ⟶ F.Z.carrier i.castSucc := by
    exact @CategoryTheory.inv M _ _ _ (F.p.hom i.castSucc) (hiso i)
  exact hout (supported_map (Pi.lift legs ≫ F.Z.op ()) supportOne)

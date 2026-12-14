import OMAStatements.S_mo_499466

open OMA.S_mo_499466
open CategoryTheory CategoryTheory.Limits Opposite WalkingReflexivePair

universe u

private def graphObj (G : GraphData.{u}) : WalkingReflexivePair → Type u
  | zero => G.vertices
  | one => G.edges

private def graphMap (G : GraphData.{u}) :
    ∀ {X Y}, Hom X Y → graphObj G X → graphObj G Y
  | _, _, .id _ => id
  | _, _, .left => G.source
  | _, _, .right => G.target
  | _, _, .reflexion => G.loop
  | _, _, .leftCompReflexion => G.loop ∘ G.source
  | _, _, .rightCompReflexion => G.loop ∘ G.target

private theorem graphMap_comp (G : GraphData.{u})
    (h : ∀ v : G.vertices, G.source (G.loop v) = v ∧ G.target (G.loop v) = v)
    {X Y Z : WalkingReflexivePair} (f : Hom X Y) (g : Hom Y Z)
    (v : graphObj G X) :
    graphMap G (Hom.comp f g) v = graphMap G g (graphMap G f v) := by
  have hl (v : G.vertices) := (h v).1
  have hr (v : G.vertices) := (h v).2
  cases f <;> cases g <;> (try rfl) <;> dsimp only [graphObj] at v
  all_goals dsimp only [Hom.comp, graphMap, Function.comp, id]
  all_goals simp only [hl, hr] <;> rfl

private def graphFunctor (G : GraphData.{u})
    (h : ∀ v : G.vertices, G.source (G.loop v) = v ∧ G.target (G.loop v) = v) :
    WalkingReflexivePair ⥤ Type u where
  obj := graphObj G
  map f := ↾(graphMap G f)
  map_id X := by rfl
  map_comp f g := by
    ext v
    exact graphMap_comp G h f g v

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨rfl, rfl, ?_⟩
  intro G
  constructor
  · rintro ⟨F, rfl⟩ v
    change F.obj (op (op zero)) at v
    constructor
    · change F.map (sourceArrow.op) (F.map (loopArrow.op) v) = v
      rw [← F.map_comp_apply loopArrow.op sourceArrow.op v]
      have he : loopArrow.op ≫ sourceArrow.op = 𝟙 (op (op zero)) := rfl
      rw [he, F.map_id]
      rfl
    · change F.map (targetArrow.op) (F.map (loopArrow.op) v) = v
      rw [← F.map_comp_apply loopArrow.op targetArrow.op v]
      have he : loopArrow.op ≫ targetArrow.op = 𝟙 (op (op zero)) := rfl
      rw [he, F.map_id]
      rfl
  · intro h
    refine ⟨unopUnop WalkingReflexivePair ⋙ graphFunctor G h, ?_⟩
    cases G
    rfl

import Mathlib.Topology.Constructions

namespace OMA.S_mo_463095

/-!
# When the Inverse Image Presheaf `f^# G` Is Already a Sheaf (`mo-463095`)

For a continuous map `f : X → Y` and a sheaf `G` on `Y`, the inverse image presheaf is
defined on open sets `U ⊆ X` as the directed colimit
  `(f^# G)(U) := varinjlim_{V ⊇ f(U)} G(V)`.
Its sheafification is `f^* G`. When does `f^# G` already satisfy the sheaf axiom?

1. **Open Embeddings (Sufficient Criterion)**: If `f : X → Y` is an injective open map
   (e.g., an open immersion of schemes), then `f(U)` is minimum in `{V ⊇ f(U)}`, so the
   canonical colimit evaluation map `(f^# G)(U) → G(f(U))` is bijective and `f^# G` is
   **already a sheaf** for every sheaf `G`.
2. **Mere Open Maps Are Insufficient**: Even when `f : X → Y` is continuous and open
   (e.g., `Bool → Unit` with discrete topologies), failing injectivity causes `f^# G` to
   fail the sheaf gluing axiom for a constant sheaf with 2-element stalk.
3. **Closed Immersions Fail in General (3-Point Irreducible Zariski Scheme)**: On `Fin 3`
   with opens `U = ∅ ∨ 0 ∈ U` (generic point `0`, two closed points `1, 2`), the closed
   immersion `i : {1, 2} ↪ Fin 3` has `i^# G` failing the sheaf gluing axiom for the
   constant sheaf with stalk `Bool`.
4. **Godement / Separating-Neighborhood Gluing Criterion**: For any continuous `f : X → Y`,
   any sheaf `G` on `Y`, and any binary open cover `U = U₁ ∪ U₂` admitting separating open
   extensions `V₁, V₂ ⊆ Y` (`f '' U₁ ⊆ V₁`, `f '' U₂ ⊆ V₂`, and `V₁ ∩ V₂` shrinkable inside
   any open neighborhood of `f '' (U₁ ∩ U₂)`), any compatible pair in `(f^# G)(U₁) × (f^# G)(U₂)`
   glues to a section in `(f^# G)(U₁ ∪ U₂)`.
-/

/-- Open subsets of a topological space `X`. -/
abbrev OpenSet (X : Type) [TopologicalSpace X] : Type :=
  {U : Set X // IsOpen U}

/-- A presheaf of types on a topological space `X`. -/
structure Presheaf (X : Type) [TopologicalSpace X] where
  obj : OpenSet X → Type
  res : ∀ {U V : OpenSet X}, V.1 ⊆ U.1 → obj U → obj V
  res_id : ∀ (U : OpenSet X) (s : obj U), res (Set.Subset.refl U.1) s = s
  res_comp : ∀ {U V W : OpenSet X} (h₁ : W.1 ⊆ V.1) (h₂ : V.1 ⊆ U.1) (s : obj U),
    res h₁ (res h₂ s) = res (h₁.trans h₂) s

/-- The sheaf axiom (locality and gluing over arbitrary open covers). -/
def IsSheaf {X : Type} [TopologicalSpace X] (G : Presheaf X) : Prop :=
  ∀ (U : OpenSet X) (ι : Type) (Us : ι → OpenSet X) (hcov : U.1 = ⋃ i, (Us i).1),
    (∀ s t : G.obj U,
      (∀ i, G.res (hcov ▸ Set.subset_iUnion (fun j => (Us j).1) i) s =
            G.res (hcov ▸ Set.subset_iUnion (fun j => (Us j).1) i) t) → s = t) ∧
    (∀ fam : ∀ i, G.obj (Us i),
      (∀ i j,
        G.res (U := Us i) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
          Set.inter_subset_left (fam i) =
        G.res (U := Us j) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
          Set.inter_subset_right (fam j)) →
      ∃ s : G.obj U, ∀ i,
        G.res (hcov ▸ Set.subset_iUnion (fun j => (Us j).1) i) s = fam i)

/-- A representative germ `(V, s)` for the directed colimit `(f^# G)(U)`. -/
structure InvGerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (U : OpenSet X) where
  V : OpenSet Y
  hsub : f '' U.1 ⊆ V.1
  sec : G.obj V

/-- Directed-colimit equivalence relation on `InvGerm f G U`. -/
def invGermRel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (U : OpenSet X) (a b : InvGerm f G U) : Prop :=
  ∃ (W : OpenSet Y) (_ : f '' U.1 ⊆ W.1) (h1 : W.1 ⊆ a.V.1) (h2 : W.1 ⊆ b.V.1),
    G.res h1 a.sec = G.res h2 b.sec

/-- The inverse image presheaf `f^# G` defined as the directed colimit quotient
`(f^# G)(U) = Quot (invGermRel f G U)`. -/
def inverseImagePresheaf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) : Presheaf X where
  obj U := Quot (invGermRel f G U)
  res {U U'} hUU' :=
    Quot.lift
      (fun a => Quot.mk (invGermRel f G U') ⟨a.V, (Set.image_mono hUU').trans a.hsub, a.sec⟩)
      (by
        intro a b ⟨W, hW, h1, h2, hres⟩
        exact Quot.sound ⟨W, (Set.image_mono hUU').trans hW, h1, h2, hres⟩)
  res_id U s := by
    refine Quot.inductionOn s fun a => ?_
    rfl
  res_comp {U V W} h₁ h₂ s := by
    refine Quot.inductionOn s fun a => ?_
    rfl

/-- For an open map `f : X → Y`, the canonical evaluation map `(f^# G)(U) → G(f(U))`
restricting each germ `(V, s)` to the minimum open neighborhood `f(U) ⊆ V`. -/
def openMapColimitEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (hopen : IsOpenMap f) (U : OpenSet X) :
    (inverseImagePresheaf f G).obj U → G.obj ⟨f '' U.1, hopen U.1 U.2⟩ :=
  Quot.lift
    (fun a => G.res (V := ⟨f '' U.1, hopen U.1 U.2⟩) a.hsub a.sec)
    (by
      intro a b ⟨W, hW, h1, h2, hres⟩
      have hA : G.res (V := ⟨f '' U.1, hopen U.1 U.2⟩) a.hsub a.sec =
          G.res (U := W) (V := ⟨f '' U.1, hopen U.1 U.2⟩) hW (G.res h1 a.sec) :=
        (G.res_comp hW h1 a.sec).symm
      have hB : G.res (V := ⟨f '' U.1, hopen U.1 U.2⟩) b.hsub b.sec =
          G.res (U := W) (V := ⟨f '' U.1, hopen U.1 U.2⟩) hW (G.res h2 b.sec) :=
        (G.res_comp hW h2 b.sec).symm
      rw [hA, hB, hres])

/-- Main theorem for `mo-463095`:
1. Open embeddings: if `f : X → Y` is continuous, open, and injective, and `G` is a sheaf
   on `Y`, then the canonical map `openMapColimitEval f G hopen U : (f^# G)(U) → G(f(U))`
   is bijective for every open `U` and `f^# G` is already a sheaf.
2. Mere open maps fail: on discrete `Bool` and `Unit`, `f : Bool → Unit` is continuous and
   open, yet there is a sheaf `G` on `Unit` whose inverse image presheaf `f^# G` is not a
   sheaf.
3. Closed immersions fail in general: on `Fin 3` with the 3-point irreducible Zariski
   topology (`IsOpen s ↔ s = ∅ ∨ 0 ∈ s`), the subset `{x : Fin 3 | x ≠ 0}` is closed, yet
   there is a sheaf `G` on `Fin 3` whose inverse image presheaf along the closed immersion
   `Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3` is not a sheaf.
4. Godement / separating-neighborhood gluing: for any `f : X → Y`, sheaf `G` on `Y`, and
   open sets `U₁, U₂ ⊆ X` whose intersection neighborhoods lift to separating open
   extensions `V₁ ⊇ f '' U₁`, `V₂ ⊇ f '' U₂` with `V₁ ∩ V₂ ⊆ W`, any compatible pair
   `s₁ ∈ (f^# G)(U₁)`, `s₂ ∈ (f^# G)(U₂)` glues to a section in `(f^# G)(U₁ ∪ U₂)`. -/
theorem main :
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y) (G : Presheaf Y),
      Continuous f → (hopen : IsOpenMap f) → Function.Injective f → IsSheaf G →
        (∀ U : OpenSet X, Function.Bijective (openMapColimitEval f G hopen U)) ∧
        IsSheaf (inverseImagePresheaf f G)) ∧
    (∀ [TopologicalSpace Bool] [TopologicalSpace Unit],
      (∀ s : Set Bool, IsOpen s) → (∀ s : Set Unit, IsOpen s) →
      let f : Bool → Unit := fun _ => ()
      Continuous f ∧ IsOpenMap f ∧
        ∃ G : Presheaf Unit, IsSheaf G ∧ ¬ IsSheaf (inverseImagePresheaf f G)) ∧
    (∃ (t : TopologicalSpace (Fin 3)),
      (∀ s : Set (Fin 3), @IsOpen _ t s ↔ s = ∅ ∨ (0 : Fin 3) ∈ s) ∧
      @IsClosed _ t {x : Fin 3 | x ≠ 0} ∧
      letI : TopologicalSpace (Fin 3) := t
      ∃ G : Presheaf (Fin 3), IsSheaf G ∧
        ¬ IsSheaf (inverseImagePresheaf (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3) G)) ∧
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y) (G : Presheaf Y) (U₁ U₂ : OpenSet X),
      IsSheaf G →
      (∀ (W : OpenSet Y), f '' (U₁.1 ∩ U₂.1) ⊆ W.1 →
        ∃ (V₁ V₂ : OpenSet Y), f '' U₁.1 ⊆ V₁.1 ∧ f '' U₂.1 ⊆ V₂.1 ∧ V₁.1 ∩ V₂.1 ⊆ W.1) →
      ∀ (s₁ : (inverseImagePresheaf f G).obj U₁) (s₂ : (inverseImagePresheaf f G).obj U₂),
        (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
          Set.inter_subset_left s₁ =
        (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
          Set.inter_subset_right s₂ →
        ∃ s : (inverseImagePresheaf f G).obj ⟨U₁.1 ∪ U₂.1, U₁.2.union U₂.2⟩,
          (inverseImagePresheaf f G).res Set.subset_union_left s = s₁ ∧
          (inverseImagePresheaf f G).res Set.subset_union_right s = s₂) := by
  sorry

end OMA.S_mo_463095

import Mathlib.Logic.Basic

/-!
# Separated and locally separated morphisms of sheaves on a site

Formalization of MathOverflow 501360 (Scholze, Étale Cohomology of Diamonds, Def. 10.1(i),
and Scholze–Weinstein, Berkeley Lectures on p-adic Geometry, Def. 9.2.2):

On a site C equipped with classes of open immersions and closed immersions:
- A morphism of sheaves (presheaves) f : F → G is representable in a class P if for every
  T ∈ C and s ∈ G(T), the fiber product h_T ×_G F → h_T is representable by a morphism S → T in P.
- f : F → G is separated if its diagonal Δ_f : F → F ×_G F is representable in closed immersions.
- f : F → G is locally separated if there is an open cover {j_i : U_i → F} (representable in open
  immersions and covering F in the site) such that every composite f ∘ j_i : U_i → G is separated.

We prove:
1. Monomorphism cancellation and the Scholze–Weinstein footnote:
   - If g ∘ f : F → G → H is separated, then f : F → G is separated (with no hypothesis on g).
   - In particular, if F is separated over the terminal sheaf *, then every morphism f : F → G to
     any sheaf G is separated.
   - Consequently, if F admits an open cover by sheaves separated over * (e.g., a perfectoid space
     covered by affinoid opens), then every morphism f : F → G to any sheaf G is automatically
     locally separated.
2. Basic stability:
   - Every separated morphism is locally separated.
   - Both separated and locally separated morphisms are stable under arbitrary base change.
3. Composition and cancellation for locally separated morphisms:
   - Separated morphisms are stable under composition.
   - If g ∘ f is locally separated, then f is locally separated.
4. Strict separation (line with two origins):
   - There exists a site and a sheaf L (the line with doubled origin, covered by two separated
     copies of the affine line) whose terminal morphism L → * is locally separated but NOT separated.
-/

namespace OMA.S_mo_501360

/-- A small category equipped with classes of open and closed immersions and covering families. -/
structure SiteData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  IsOpenImm : ∀ {X Y : Obj}, Hom X Y → Prop
  IsClosedImm : ∀ {X Y : Obj}, Hom X Y → Prop
  open_id : ∀ X : Obj, IsOpenImm (id X)
  closed_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z},
    IsClosedImm f → IsClosedImm g → IsClosedImm (comp f g)
  IsCover : ∀ {T : Obj} {ι : Type}, (ι → Sigma (fun S => Hom S T)) → Prop
  cover_id : ∀ T : Obj, IsCover (fun _ : Unit => (⟨T, id T⟩ : Sigma (fun S => Hom S T)))

/-- A presheaf (sheaf of sets) on a site C: a contravariant functor C^op → Type. -/
structure PSh (C : SiteData) where
  sec : C.Obj → Type
  res : ∀ {X Y : C.Obj}, C.Hom X Y → sec Y → sec X
  res_id : ∀ {X : C.Obj} (s : sec X), res (C.id X) s = s
  res_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (s : sec Z),
    res (C.comp f g) s = res f (res g s)

/-- A morphism (natural transformation) of presheaves on C. -/
structure PShHom {C : SiteData} (F G : PSh C) where
  app : ∀ {X : C.Obj}, F.sec X → G.sec X
  nat : ∀ {X Y : C.Obj} (u : C.Hom X Y) (s : F.sec Y),
    app (F.res u s) = G.res u (app s)

/-- Composition of morphisms of presheaves. -/
def pshComp {C : SiteData} {F G H : PSh C} (f : PShHom F G) (g : PShHom G H) :
    PShHom F H where
  app s := g.app (f.app s)
  nat u s := by rw [f.nat u s, g.nat u (f.app s)]

/-- The terminal sheaf * on C. -/
def terminalPSh (C : SiteData) : PSh C where
  sec _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- Unique morphism from any sheaf F to the terminal sheaf *. -/
def toTerminal {C : SiteData} (F : PSh C) : PShHom F (terminalPSh C) where
  app _ := ()
  nat _ _ := rfl

/-- Fiber product F ×_H G of presheaves over H. -/
def fiberProd {C : SiteData} {F G H : PSh C} (f : PShHom F H) (g : PShHom G H) : PSh C where
  sec X := { p : F.sec X × G.sec X // f.app p.1 = g.app p.2 }
  res u p := ⟨(F.res u p.1.1, G.res u p.1.2), by
    rw [f.nat u p.1.1, g.nat u p.1.2, p.2]⟩
  res_id p := by
    apply Subtype.ext
    exact Prod.ext (F.res_id p.1.1) (G.res_id p.1.2)
  res_comp u v p := by
    apply Subtype.ext
    exact Prod.ext (F.res_comp u v p.1.1) (G.res_comp u v p.1.2)

/-- Second projection F ×_H G → G (the base change of f along g). -/
def fiberProdSnd {C : SiteData} {F G H : PSh C} (f : PShHom F H) (g : PShHom G H) :
    PShHom (fiberProd f g) G where
  app p := p.1.2
  nat _ _ := rfl

/-- Diagonal morphism Δ_f : F → F ×_G F of a morphism f : F → G. -/
def diagonal {C : SiteData} {F G : PSh C} (f : PShHom F G) :
    PShHom F (fiberProd f f) where
  app x := ⟨(x, x), rfl⟩
  nat _ _ := rfl

/-- A morphism f : F → G of presheaves is representable in a class P of morphisms of C if for
every T ∈ C and s ∈ G(T), the fiber product h_T ×_G F → h_T is represented by a morphism
p : S → T in P (i.e. Hom(U, S) naturally bijects onto {(u : U → T, x ∈ F(U)) | f(x) = u*(s)}). -/
def RepIn {C : SiteData} (P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {F G : PSh C} (f : PShHom F G) : Prop :=
  ∀ (T : C.Obj) (s : G.sec T),
    ∃ (S : C.Obj) (p : C.Hom S T),
      P p ∧
      ∃ (lift : F.sec S),
        f.app lift = G.res p s ∧
        ∀ (U : C.Obj) (u : C.Hom U T) (x : F.sec U),
          f.app x = G.res u s →
          ∃ (a : C.Hom U S), (C.comp a p = u ∧ F.res a lift = x) ∧ ∀ (a' : C.Hom U S), C.comp a' p = u → F.res a' lift = x → a' = a

/-- A morphism f : F → G of sheaves is separated if its diagonal Δ_f : F → F ×_G F is
representable in closed immersions. -/
def IsSeparated {C : SiteData} {F G : PSh C} (f : PShHom F G) : Prop :=
  RepIn (@C.IsClosedImm) (diagonal f)

/-- An open cover of a sheaf F on C: a family of morphisms j_i : U_i → F that are representable
in open immersions and jointly cover every section of F locally in the site C. -/
structure OpenCover {C : SiteData} (F : PSh C) where
  Idx : Type
  U : Idx → PSh C
  map : ∀ i : Idx, PShHom (U i) F
  rep_open : ∀ i : Idx, RepIn (@C.IsOpenImm) (map i)
  covers : ∀ (T : C.Obj) (s : F.sec T),
    ∃ (ι : Type) (cov : ι → Sigma (fun S => C.Hom S T)),
      C.IsCover cov ∧
      ∀ α : ι, ∃ (i : Idx) (w : (U i).sec (cov α).1),
        (map i).app w = F.res (cov α).2 s

/-- A morphism f : F → G of sheaves is locally separated (Scholze ECD, Def. 10.1(i)) if there
exists an open cover {j_i : U_i → F} such that each composite f ∘ j_i : U_i → G is separated. -/
def IsLocallySeparated {C : SiteData} {F G : PSh C} (f : PShHom F G) : Prop :=
  ∃ cov : OpenCover F, ∀ i : cov.Idx, IsSeparated (pshComp (cov.map i) f)

theorem main :
    (∀ (C : SiteData) (F G H : PSh C) (f : PShHom F G) (g : PShHom G H),
      IsSeparated (pshComp f g) → IsSeparated f) ∧
    (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      IsSeparated (toTerminal F) → IsSeparated f) ∧
    (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      (∃ cov : OpenCover F, ∀ i : cov.Idx, IsSeparated (toTerminal (cov.U i))) →
      IsLocallySeparated f) ∧
    (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      IsSeparated f → IsLocallySeparated f) ∧
    (∀ (C : SiteData) (F G G' : PSh C) (f : PShHom F G) (g : PShHom G' G),
      IsSeparated f → IsSeparated (fiberProdSnd f g)) ∧
    (∀ (C : SiteData) (F G G' : PSh C) (f : PShHom F G) (g : PShHom G' G),
      IsLocallySeparated f → IsLocallySeparated (fiberProdSnd f g)) ∧
    (∀ (C : SiteData) (F G H : PSh C) (f : PShHom F G) (g : PShHom G H),
      IsSeparated f → IsSeparated g → IsSeparated (pshComp f g)) ∧
    (∀ (C : SiteData) (F G H : PSh C) (f : PShHom F G) (g : PShHom G H),
      IsLocallySeparated (pshComp f g) → IsLocallySeparated f) ∧
    (∃ (C : SiteData) (L : PSh C),
      IsLocallySeparated (toTerminal L) ∧ ¬ IsSeparated (toTerminal L)) := by
  sorry

end OMA.S_mo_501360

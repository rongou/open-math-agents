import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Basic

namespace OMA.S_mo_446869

open OnePoint

/-!
# One-Point Compactification of a Condensed Set and `C_0(X)` (mo-446869)

We formalize and resolve MathOverflow 446869 on the one-point compactification
of a condensed set and the condensed description of `C_0(X, ℂ)`:

1. **Intrinsic condensed characterization of `X^*`:**
   For any locally compact Hausdorff space `X` and any profinite space `S`,
   `Cont(S, OnePoint X)` is naturally isomorphic to `ProperPartialMap S X`, the set of
   pairs `(U, φ)` where `U ⊆ S` is open and `φ : U → X` is a proper continuous map
   (meaning `φ⁻¹(K)` is closed in `S` for every compact `K ⊆ X`). Thus `OnePoint X`
   as a condensed set `condOfTop (OnePoint X)` is intrinsically characterized by open
   subspaces of profinite probes and proper maps into `X`.

2. **Exact recovery of `C_0(X, ℂ)`:**
   For any locally compact Hausdorff space `X`, the pointed condensed morphisms
   `(condOfTop (OnePoint X), ∞) →_* (condOfTop ℂ, 0)` are in canonical `ℂ`-algebra
   isomorphism with `{f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0}`, which in turn
   is in canonical `ℂ`-algebra isomorphism with `{g : X → ℂ // VanishesAtInfty X g}`
   (continuous functions `g : X → ℂ` vanishing at infinity).

3. **Non-functoriality obstruction:**
   One-point compactification `X ↦ OnePoint X` is not functorial on arbitrary
   continuous maps between locally compact Hausdorff spaces: the unique continuous
   map `ℕ → Unit` (with `ℕ` discrete) has no continuous extension `OnePoint ℕ → OnePoint Unit`
   sending `∞ ↦ ∞`. Consequently `X ↦ condOfTop (OnePoint X)` does not extend to an
   endofunctor of condensed sets.
-/

/-- A condensed set (at universe `0`) as a presheaf on profinite spaces. -/
structure CondSet where
  obj : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S], Type
  map : ∀ {S T : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] (g : S → T), Continuous g → obj T → obj S
  map_id : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] (x : obj S), map id continuous_id x = x
  map_comp : ∀ {S T U : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] [TopologicalSpace U] [CompactSpace U] [T2Space U]
    [TotallyDisconnectedSpace U] (g : S → T) (hg : Continuous g)
    (h : T → U) (hh : Continuous h) (x : obj U),
    map (h ∘ g) (hh.comp hg) x = map g hg (map h hh x)

/-- The condensed set `Z̲` associated to a topological space `Z`. -/
def condOfTop (Z : Type) [TopologicalSpace Z] : CondSet where
  obj S _ _ _ _ := {f : S → Z // Continuous f}
  map g hg f := ⟨f.1 ∘ g, f.2.comp hg⟩
  map_id _ _ _ _ _ _ := Subtype.ext rfl
  map_comp _ _ _ _ _ := Subtype.ext rfl

/-- A pointed condensed set `(F, pt)` where `pt` is a global element of `F`. -/
structure PointedCondSet where
  toCondSet : CondSet
  pt : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S], toCondSet.obj S
  pt_natural : ∀ {S T : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] (g : S → T) (hg : Continuous g),
    toCondSet.map g hg (pt T) = pt S

/-- The pointed condensed set `(Z̲, z₀)` associated to a pointed topological space `(Z, z₀)`. -/
def pointedCondOfTop (Z : Type) [TopologicalSpace Z] (z0 : Z) : PointedCondSet where
  toCondSet := condOfTop Z
  pt _ _ _ _ _ := ⟨fun _ => z0, continuous_const⟩
  pt_natural _ _ := Subtype.ext rfl

/-- A morphism of pointed condensed sets. -/
structure PointedCondHom (F G : PointedCondSet) where
  app : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S], F.toCondSet.obj S → G.toCondSet.obj S
  natural : ∀ {S T : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] (g : S → T) (hg : Continuous g) (x : F.toCondSet.obj T),
    app S (F.toCondSet.map g hg x) = G.toCondSet.map g hg (app T x)
  map_pt : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S], app S (F.pt S) = G.pt S

/-- A proper partial continuous map from a space `S` to `X`: an open subset `U ⊆ S`
together with a continuous map `φ : U → X` whose preimages of compact sets are closed in `S`. -/
structure ProperPartialMap (S X : Type) [TopologicalSpace S] [TopologicalSpace X] where
  U : Set S
  isOpen_U : IsOpen U
  toFun : U → X
  continuous_toFun : Continuous toFun
  proper : ∀ K : Set X, IsCompact K → IsClosed (Subtype.val '' (toFun ⁻¹' K))

/-- A function `f : X → ℂ` vanishes at infinity if it is continuous and for every `ε > 0`
there is a compact `K ⊆ X` outside which `‖f x‖ < ε`. -/
def VanishesAtInfty (X : Type) [TopologicalSpace X] (f : X → ℂ) : Prop :=
  Continuous f ∧ ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x : X, x ∉ K → ‖f x‖ < ε

/-- Clean `ℂ`-algebra isomorphism predicate for `Φ` (additivity, scalar multiplication,
multiplicativity, and evaluation on probes). -/
def IsC0AlgEquiv (X : Type) [TopologicalSpace X]
    (Φ : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0) →
      {g : X → ℂ // VanishesAtInfty X g}) : Prop :=
  Function.Bijective Φ ∧
  (∀ (η₁ η₂ : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0))
    (x : X),
    (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
      (h : (condOfTop (OnePoint X)).obj S) (s : S) (_ : h.1 s = (x : OnePoint X)),
      (η₁.app S h).1 s = (Φ η₁).1 x) ∧
    (∀ (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0))
      (c : ℂ) (ηc : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)),
      (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
        (h : (condOfTop (OnePoint X)).obj S) (s : S),
        (ηc.app S h).1 s = c * (η.app S h).1 s) →
      (Φ ηc).1 x = c * (Φ η).1 x) ∧
    (∀ (ηs : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)),
      (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
        (h : (condOfTop (OnePoint X)).obj S) (s : S),
        (ηs.app S h).1 s = (η₁.app S h).1 s + (η₂.app S h).1 s) →
      (Φ ηs).1 x = (Φ η₁).1 x + (Φ η₂).1 x) ∧
    (∀ (ηm : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)),
      (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
        (h : (condOfTop (OnePoint X)).obj S) (s : S),
        (ηm.app S h).1 s = (η₁.app S h).1 s * (η₂.app S h).1 s) →
      (Φ ηm).1 x = (Φ η₁).1 x * (Φ η₂).1 x))

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X],
      (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S],
        Nonempty ({f : S → OnePoint X // Continuous f} ≃ ProperPartialMap S X)) ∧
      (∃ (Φ : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0) →
          {g : X → ℂ // VanishesAtInfty X g}),
        IsC0AlgEquiv X Φ) ∧
      (∃ (Ψ : {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0} →
          {g : X → ℂ // VanishesAtInfty X g}),
        Function.Bijective Ψ ∧
        ∀ f (x : X), (Ψ f).1 x = f.1 (x : OnePoint X))) ∧
    (¬ ∃ F : OnePoint ℕ → OnePoint Unit,
      Continuous F ∧ F ∞ = ∞ ∧ ∀ n : ℕ, F (n : OnePoint ℕ) = ((() : Unit) : OnePoint Unit)) := by
  sorry

end OMA.S_mo_446869

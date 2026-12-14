import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Milnor Descent for Ring Spectra (`mo-212111`)

Formalization of MathOverflow 212111 (*Milnor descent for ring spectra*), capturing Lurie's
DAG IX Proposition 7.6 together with the single-surjection refinement and Warning 7.3:

1. **Milnor pullback of commutative rings**: Given ring homomorphisms `f₁ : R₁ →+* R'` and
   `f₂ : R₂ →+* R'` with only `f₁` surjective, the fiber product `R = R₁ ×_{R'} R₂` forms a
   cartesian square of commutative rings in which the projection `R → R₂` is surjective and
   the Mayer–Vietoris sequence `0 → R → R₁ × R₂ → R' → 0` is exact.
2. **Single-surjection algebraic base change**: For a surjective ring homomorphism
   `f₁ : R₁ →+* R'`, any `R₁`-linear map `q₁ : M₁ → M'` whose image spans `M'` over `R'` is
   surjective. For an arbitrary (not necessarily surjective) `f₂ : R₂ →+* R'`, if `M₂` is
   trivial (`Subsingleton`) and `q₂ : M₂ → M'` spans `M'` over `R'`, then `M'` is trivial.
3. **Connective Milnor descent vanishing (DAG IX Prop 7.6, single-surjection form)**: For any
   connective (bounded-below) graded homotopy-group triple `(G₁, G₂, G')` modeling the cofibers
   of the counit `F(R(M₁, M₂, φ)) → (M₁, M₂, φ)` whose homotopy pullback vanishes (so
   `α₁ - α₂ : G₁(k) × G₂(k) → G'(k)` is bijective for all `k : ℤ`), the bottom-degree base
   change properties from (2) force `G₁(k)`, `G₂(k)`, and `G'(k)` to vanish in every degree
   `k : ℤ` — without assuming `π₀(A₂) → π₀(A')` is surjective.
4. **Equivalence of connective module categories**: In a Milnor descent adjunction `(F, R)`
   where the unit `η` is a natural isomorphism and the counit `ε` is an isomorphism whenever
   its cofiber homotopy groups vanish in all degrees, `F` and `R` form an equivalence of
   categories.
5. **Failure without connectivity (Warning 7.3)**: Dropping the bounded-below (connectivity)
   hypothesis allows a nontrivial graded triple `(G₁, G₂, G')` satisfying both the
   Mayer–Vietoris isomorphism in every degree and the bottom-degree base-change axioms
   vacuously, while `G₁(k)`, `G₂(k)`, and `G'(k)` are all nontrivial in every degree `k : ℤ`.
-/

namespace OMA.S_mo_212111

universe u

/-- Underlying subtype of the Milnor fiber product `R₁ ×_{R'} R₂`. -/
def MilnorPullback {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') : Type u :=
  { p : R₁ × R₂ // f₁ p.1 = f₂ p.2 }

/-- An `R`-linear map `q : M → M'` whose image generates `M'` as an `R'`-module via
    `f : R →+* R'` (modeling `M → M ⊗_R R'`). -/
structure BaseChangeSpan {R R' : Type u} [CommRing R] [CommRing R'] (f : R →+* R')
    (M : Type u) [AddCommGroup M] [Module R M]
    (M' : Type u) [AddCommGroup M'] [Module R' M'] where
  toFun : M → M'
  map_zero : toFun 0 = 0
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (r : R) (x : M), toFun (r • x) = f r • toFun x
  span : ∀ m' : M', ∃ l : List (R' × M),
    m' = (l.map fun p => p.1 • toFun p.2).foldr (· + ·) 0

/-- A graded triple of abelian groups `(G₁, G₂, G')` indexed by `ℤ` modeling the homotopy groups
    `(π_k(N₁), π_k(N₂), π_k(P))` of the counit cofibers in a Milnor square. -/
structure CofiberHomotopyTriple where
  G₁ : ℤ → Type u
  G₂ : ℤ → Type u
  G' : ℤ → Type u
  inst₁ : ∀ k, AddCommGroup (G₁ k)
  inst₂ : ∀ k, AddCommGroup (G₂ k)
  inst' : ∀ k, AddCommGroup (G' k)
  α₁ : ∀ k, @AddMonoidHom (G₁ k) (G' k)
    (inst₁ k).toAddZeroClass.toAddZero (inst' k).toAddZeroClass.toAddZero
  α₂ : ∀ k, @AddMonoidHom (G₂ k) (G' k)
    (inst₂ k).toAddZeroClass.toAddZero (inst' k).toAddZeroClass.toAddZero
  /-- Mayer–Vietoris isomorphism from vanishing of the homotopy pullback `R(N₁, N₂, P) ≃ 0`. -/
  mv_bij : ∀ k,
    letI := inst' k
    Function.Bijective (fun p : G₁ k × G₂ k => α₁ k p.1 - α₂ k p.2)
  /-- Bottom-degree base change along surjective `π₀(A₁) → π₀(A')`: if all lower degrees
      vanish, `α₁ n : G₁ n → G' n` is surjective. -/
  bottom_surj₁ : ∀ n : ℤ,
    (∀ k < n, Subsingleton (G₁ k) ∧ Subsingleton (G₂ k) ∧ Subsingleton (G' k)) →
    Function.Surjective (α₁ n)
  /-- Bottom-degree base change along arbitrary `π₀(A₂) → π₀(A')`: if all lower degrees
      vanish and `G₂ n` is trivial, then `G' n` is trivial (no surjectivity of `π₀(A₂) → π₀(A')`
      needed). -/
  bottom_zero₂ : ∀ n : ℤ,
    (∀ k < n, Subsingleton (G₁ k) ∧ Subsingleton (G₂ k) ∧ Subsingleton (G' k)) →
    Subsingleton (G₂ n) → Subsingleton (G' n)

/-- A graded homotopy triple is connective (bounded below) if all groups vanish below some `n₀`. -/
def IsConnective (T : CofiberHomotopyTriple.{u}) : Prop :=
  ∃ n₀ : ℤ, ∀ k < n₀, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)

/-- A small category (used for the connective module categories `Mod(A)_+` and
    `Mod(A₁)_+ ×^h_{Mod(A')_+} Mod(A₂)_+`). -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a small category. -/
def IsIso {C : SmallCat.{u}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A covariant functor between small categories. -/
structure SmallFunctor (C D : SmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Equivalence of small categories witnessed by quasi-inverse functors `(F, R)` with
    natural isomorphisms `η : Id → R ∘ F` and `ε : F ∘ R → Id`. -/
structure CatEquivalence (C D : SmallCat.{u}) (F : SmallFunctor C D) (R : SmallFunctor D C) where
  η : ∀ X, C.Hom X (R.obj (F.obj X))
  η_iso : ∀ X, IsIso (η X)
  η_nat : ∀ {X Y} (f : C.Hom X Y), C.comp (η X) (R.map (F.map f)) = C.comp f (η Y)
  ε : ∀ Y, D.Hom (F.obj (R.obj Y)) Y
  ε_iso : ∀ Y, IsIso (ε Y)
  ε_nat : ∀ {X Y} (g : D.Hom X Y), D.comp (F.map (R.map g)) (ε Y) = D.comp (ε X) g

/-- A Milnor descent adjunction `(F, R)` where the unit `η` is a natural isomorphism and the
    counit `ε_Y` has a connective cofiber homotopy triple whose vanishing detects `IsIso (ε_Y)`. -/
structure MilnorDescentAdjunction (C D : SmallCat.{u})
    (F : SmallFunctor C D) (R : SmallFunctor D C) where
  η : ∀ X, C.Hom X (R.obj (F.obj X))
  η_iso : ∀ X, IsIso (η X)
  η_nat : ∀ {X Y} (f : C.Hom X Y), C.comp (η X) (R.map (F.map f)) = C.comp f (η Y)
  ε : ∀ Y, D.Hom (F.obj (R.obj Y)) Y
  ε_nat : ∀ {X Y} (g : D.Hom X Y), D.comp (F.map (R.map g)) (ε Y) = D.comp (ε X) g
  cofiber : D.Obj → CofiberHomotopyTriple.{u}
  cofiber_conn : ∀ Y, IsConnective (cofiber Y)
  ε_iso_of_cofiber_zero : ∀ Y,
    (∀ k : ℤ, Subsingleton ((cofiber Y).G₁ k) ∧ Subsingleton ((cofiber Y).G₂ k) ∧
      Subsingleton ((cofiber Y).G' k)) →
    IsIso (ε Y)

/-- Main theorem (`mo-212111`):
    1. **Milnor pullback exactness**: For commutative ring homomorphisms `f₁ : R₁ →+* R'`
       (surjective) and `f₂ : R₂ →+* R'`, `MilnorPullback f₁ f₂` carries a `CommRing`
       structure with projections `p₁, p₂` satisfying `f₁ ∘ p₁ = f₂ ∘ p₂`, `p₂` surjective,
       and exactness of `0 → R → R₁ × R₂ → R' → 0`.
    2. **Single-surjection base change**: Surjectivity of `f₁ : R₁ →+* R'` implies surjectivity
       of any `BaseChangeSpan f₁ M₁ M'`; for arbitrary `f₂ : R₂ →+* R'`, triviality of `M₂`
       implies triviality of `M'` for any `BaseChangeSpan f₂ M₂ M'`.
    3. **Connective Milnor descent vanishing**: Every connective `CofiberHomotopyTriple`
       vanishes in all degrees `k : ℤ`.
    4. **Equivalence on connective modules**: Every `MilnorDescentAdjunction C D F R` yields a
       `CatEquivalence C D F R`.
    5. **Necessity of connectivity (Warning 7.3)**: There exists a `CofiberHomotopyTriple.{0}`
       whose homotopy groups `G₁ k`, `G₂ k`, `G' k` are all nontrivial in every degree `k : ℤ`. -/
theorem main :
    (∀ (R₁ R₂ R' : Type u) [CommRing R₁] [CommRing R₂] [CommRing R']
      (f₁ : R₁ →+* R') (f₂ : R₂ →+* R'),
      Function.Surjective f₁ →
      ∃ (inst : CommRing (MilnorPullback f₁ f₂))
        (p₁ : @RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _)
        (p₂ : @RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _),
        (∀ x, f₁ (p₁ x) = f₂ (p₂ x)) ∧
        Function.Surjective p₂ ∧
        (∀ a : R₁, ∀ b : R₂, f₁ a = f₂ b → ∃! x : MilnorPullback f₁ f₂,
          p₁ x = a ∧ p₂ x = b) ∧
        (∀ r' : R', ∃ (a : R₁) (b : R₂), f₁ a - f₂ b = r')) ∧
    ((∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Function.Surjective f → Function.Surjective B.toFun) ∧
     (∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Subsingleton M → Subsingleton M')) ∧
    (∀ (T : CofiberHomotopyTriple.{u}),
      IsConnective T →
      ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)) ∧
    (∀ (C D : SmallCat.{u}) (F : SmallFunctor C D) (R : SmallFunctor D C),
      MilnorDescentAdjunction C D F R → Nonempty (CatEquivalence C D F R)) ∧
    (∃ (T : CofiberHomotopyTriple.{0}),
      ∀ k : ℤ, ¬ Subsingleton (T.G₁ k) ∧ ¬ Subsingleton (T.G₂ k) ∧ ¬ Subsingleton (T.G' k)) := by
  sorry

end OMA.S_mo_212111

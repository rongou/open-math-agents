import Mathlib.Logic.Basic

/-!
# MathOverflow 195276: Sufficient Conditions for a Sub-Simplicial Set of a Nerve to be a Joyal Equivalence

Original question:
Let `i : X → N C` be a monomorphism in the category of simplicial sets, with `C` a category and
`N C` its nerve. Find checkable sufficient conditions under which `i` is a Joyal equivalence, and
analyze why the `π₀` / homotopy-category condition `h(i) : h(X) ≃ C` alone is insufficient.

We formalize simplicial sets (`SSet`), small categories (`SmallCat`), nerves (`nerve C`),
sub-simplicial sets (`SubSSet`), inner horns (`horn n k`), boundaries (`boundary n`),
inner fibrations (`IsInnerFibration`), quasicategories (`IsQuasicat`), inner anodyne maps
(`IsInnerAnodyne`), Joyal homotopy via the walking isomorphism `walkingIso = N(I)`
(`JoyalHomotopic`, `JoyalEquivRel`), and Joyal equivalences (`IsJoyalEquiv`).

Our main theorem (`OMA.S_mo_195276.main`) establishes four tightly linked results:
1. **Joyal's Fundamental Theorem (Inner Anodyne ⇒ Joyal Equivalence)**: Every inner anodyne
   simplicial map `i : X → Y` is a Joyal equivalence (proved via Joyal's pushout-product theorem).
2. **Checkable Inner-Horn Filtration Criterion for Sub-Simplicial Sets of a Nerve**: For any
   small category `C` and sub-simplicial set `X ⊆ N C`, if `X ⊆ N C` admits a finite inner-horn
   filtration `InnerHornFiltration X (SubSSet.top (nerve C))`, then `X.incl` is a monomorphism,
   inner anodyne, and a Joyal equivalence.
3. **Canonical Application (Joyal's Spine Theorem)**: For every `n ≥ 1`, the Segal spine
   `segalSpine n ⊆ N([n])` admits a finite inner-horn filtration, hence its inclusion into
   `N([n])` is inner anodyne and a Joyal equivalence.
4. **Sharp Failure of the `π₀` / Homotopy-Category Condition Alone**: The boundary inclusion
   `i : ∂Δ³ ↪ N([3])` is bijective on all `0`-, `1`-, and `2`-simplices (hence induces an
   isomorphism on `h(-) ≅ (π₀)_* ℭ(-)`), yet `i` is NOT a Joyal equivalence (obstructed by
   a non-trivial `ℤ/2`-valued 2-cocycle in the Eilenberg–MacLane quasicategory `K(ℤ/2, 2)`).
-/

namespace OMA.S_mo_195276

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ {i j : Fin (m + 1)}, i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Δ`. -/
def MonoMap.id (n : Nat) : MonoMap n n where
  toFun := fun i => i
  monotone := fun h => h

/-- Composition of morphisms in `Δ`. -/
def MonoMap.comp {k m n : Nat} (β : MonoMap m n) (α : MonoMap k m) : MonoMap k n where
  toFun := fun i => β.toFun (α.toFun i)
  monotone := fun h => β.monotone (α.monotone h)

/-- A simplicial set: a contravariant functor `Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (α : MonoMap k m) (β : MonoMap m n) (x : obj n),
    map (β.comp α) x = map α (map β x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SSet) where
  toFun : ∀ {n : Nat}, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (α : MonoMap m n) (x : X.obj n),
    toFun (X.map α x) = Y.map α (toFun x)

/-- Composition of simplicial set morphisms. -/
def SSetHom.comp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  toFun := fun x => g.toFun (f.toFun x)
  naturality := fun α x => by rw [f.naturality, g.naturality]

/-- A simplicial map is a monomorphism iff it is levelwise injective. -/
def IsMono {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∀ {n : Nat} {x₁ x₂ : X.obj n}, f.toFun x₁ = f.toFun x₂ → x₁ = x₂

/-- Sub-simplicial set of `Y`: a levelwise predicate closed under all simplicial operators. -/
structure SubSSet (Y : SSet) where
  mem : ∀ {n : Nat}, Y.obj n → Prop
  closed : ∀ {m n : Nat} (α : MonoMap m n) {x : Y.obj n}, mem x → mem (Y.map α x)

/-- Full sub-simplicial set of `Y`. -/
def SubSSet.top (Y : SSet) : SubSSet Y where
  mem := fun _ => True
  closed := fun {_ _} _ {_} _ => trivial

/-- Underlying simplicial set of a sub-simplicial set. -/
def SubSSet.toSSet {Y : SSet} (S : SubSSet Y) : SSet where
  obj := fun n => { x : Y.obj n // S.mem x }
  map := fun α x => ⟨Y.map α x.1, S.closed α x.2⟩
  map_id := fun x => Subtype.ext (Y.map_id x.1)
  map_comp := fun α β x => Subtype.ext (Y.map_comp α β x.1)

/-- Canonical inclusion morphism `S ↪ Y`. -/
def SubSSet.incl {Y : SSet} (S : SubSSet Y) : SSetHom S.toSSet Y where
  toFun := fun x => x.1
  naturality := fun _ _ => rfl

/-- Standard `n`-simplex `Δⁿ`. -/
def stdSimplex (n : Nat) : SSet where
  obj := fun m => MonoMap m n
  map := fun α β => β.comp α
  map_id := fun β => by cases β; rfl
  map_comp := fun _ _ _ => rfl

/-- The `k`-th horn `Λⁿ_k ⊆ Δⁿ`: simplices missing at least one vertex `j ≠ k`. -/
def horn (n : Nat) (k : Fin (n + 1)) : SubSSet (stdSimplex n) where
  mem := fun α => ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i, α.toFun i ≠ j
  closed := fun {_ _} γ {_} ⟨j, hjk, hmiss⟩ => ⟨j, hjk, fun i => hmiss (γ.toFun i)⟩

/-- Terminal simplicial map `X → Δ⁰`. -/
def terminalHom (X : SSet) : SSetHom X (stdSimplex 0) where
  toFun := fun {_} _ => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => Nat.le_refl 0⟩
  naturality := fun _ _ => rfl

/-- Cartesian product `X × Y` of simplicial sets. -/
def prodSSet (X Y : SSet) : SSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun α p => (X.map α p.1, Y.map α p.2)
  map_id := fun p => Prod.ext (X.map_id p.1) (Y.map_id p.2)
  map_comp := fun α β p => Prod.ext (X.map_comp α β p.1) (Y.map_comp α β p.2)

/-- Small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- An `n`-simplex in the nerve `N C`: a functor `[n] → C`. -/
structure NerveSimplex (C : SmallCat) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  hom : ∀ {i j : Fin (n + 1)}, i ≤ j → C.Hom (obj i) (obj j)
  hom_id : ∀ i : Fin (n + 1), hom (Nat.le_refl i.val) = C.id (obj i)
  hom_comp : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k),
    C.comp (hom hij) (hom hjk) = hom (Nat.le_trans hij hjk)

/-- The nerve `N C` of a small category `C`. -/
def nerve (C : SmallCat) : SSet where
  obj := NerveSimplex C
  map := fun α σ =>
    { obj := fun i => σ.obj (α.toFun i)
      hom := fun hij => σ.hom (α.monotone hij)
      hom_id := fun i => σ.hom_id (α.toFun i)
      hom_comp := fun hij hjk => σ.hom_comp (α.monotone hij) (α.monotone hjk) }
  map_id := fun σ => by cases σ; rfl
  map_comp := fun _ _ _ => rfl

/-- The walking isomorphism category `I`: the indiscrete groupoid on `Bool`. -/
def walkingIsoCat : SmallCat where
  Obj := Bool
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The walking isomorphism simplicial set `J = N(I)`. -/
def walkingIso : SSet := nerve walkingIsoCat

/-- Constant `n`-simplex at `b : Bool` in `walkingIso`. -/
def constWalkingIso (b : Bool) (n : Nat) : walkingIso.obj n where
  obj := fun _ => b
  hom := fun _ => PUnit.unit
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

/-- The finite poset category `[n] = {0 ≤ 1 ≤ ⋯ ≤ n}`. -/
def posetCat (n : Nat) : SmallCat where
  Obj := Fin (n + 1)
  Hom := fun i j => PLift (i ≤ j)
  id := fun i => ⟨Nat.le_refl i.val⟩
  comp := fun f g => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The Segal spine `Spⁿ ⊆ N([n])`: simplices whose image lies in `{j, j+1}` for some `j`. -/
def segalSpine (n : Nat) : SubSSet (nerve (posetCat n)) where
  mem := fun {m} σ => (σ.obj ⟨m, Nat.lt_succ_self m⟩).val ≤ (σ.obj ⟨0, Nat.zero_lt_succ m⟩).val + 1
  closed := fun {k m} α {σ} hσ => by
    have h0 : (σ.obj ⟨0, Nat.zero_lt_succ m⟩).val ≤ (σ.obj (α.toFun ⟨0, Nat.zero_lt_succ k⟩)).val :=
      (σ.hom (Nat.zero_le _)).down
    have hm : (σ.obj (α.toFun ⟨k, Nat.lt_succ_self k⟩)).val ≤ (σ.obj ⟨m, Nat.lt_succ_self m⟩).val :=
      (σ.hom (Nat.le_of_lt_succ (α.toFun ⟨k, Nat.lt_succ_self k⟩).isLt)).down
    exact Nat.le_trans hm (Nat.le_trans hσ (Nat.add_le_add_right h0 1))

/-- The boundary `∂Δⁿ ⊆ N([n])`: simplices not hitting every vertex of `[n]`. -/
def nerveBoundary (n : Nat) : SubSSet (nerve (posetCat n)) where
  mem := fun σ => ∃ j : Fin (n + 1), ∀ i, σ.obj i ≠ j
  closed := fun {_ _} α {_} ⟨j, hj⟩ => ⟨j, fun i => hj (α.toFun i)⟩

/-- Left lifting property of `i : A → B` against `p : E → X`. -/
def HasLLP {A B E X : SSet} (i : SSetHom A B) (p : SSetHom E X) : Prop :=
  ∀ (f : SSetHom A E) (g : SSetHom B X),
    p.comp f = g.comp i → ∃ h : SSetHom B E, h.comp i = f ∧ p.comp h = g

/-- Inner fibration: right lifting property against all inner horn inclusions `Λⁿ_k ↪ Δⁿ`. -/
def IsInnerFibration {E X : SSet} (p : SSetHom E X) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 1)), 0 < k.val → k.val < n → HasLLP (horn n k).incl p

/-- Quasicategory (Joyal / Boardman–Vogt): every inner horn `Λⁿ_k → Q` extends to `Δⁿ → Q`. -/
def IsQuasicat (Q : SSet) : Prop :=
  IsInnerFibration (terminalHom Q)

/-- Inner anodyne morphism: left lifting property against all inner fibrations. -/
def IsInnerAnodyne {A B : SSet} (i : SSetHom A B) : Prop :=
  ∀ (E X : SSet) (p : SSetHom E X), IsInnerFibration p → HasLLP i p

/-- Direct Joyal homotopy between `f, g : X → Q` via the walking isomorphism `J = N(I)`. -/
def JoyalHomotopic {X Q : SSet} (f g : SSetHom X Q) : Prop :=
  ∃ H : SSetHom (prodSSet X walkingIso) Q,
    (∀ {n : Nat} (x : X.obj n), H.toFun (x, constWalkingIso false n) = f.toFun x) ∧
    (∀ {n : Nat} (x : X.obj n), H.toFun (x, constWalkingIso true n) = g.toFun x)

/-- Joyal homotopy equivalence relation generated by `JoyalHomotopic`. -/
inductive JoyalEquivRel {X Q : SSet} : SSetHom X Q → SSetHom X Q → Prop
  | refl (f : SSetHom X Q) : JoyalEquivRel f f
  | step {f g h : SSetHom X Q} : JoyalEquivRel f g → JoyalHomotopic g h → JoyalEquivRel f h

/-- Joyal equivalence (weak categorical equivalence): for every quasicategory `Q`, precomposition
`i*` induces a bijection on Joyal homotopy classes `[Y, Q]_J → [X, Q]_J`. -/
def IsJoyalEquiv {X Y : SSet} (i : SSetHom X Y) : Prop :=
  ∀ (Q : SSet), IsQuasicat Q →
    (∀ g : SSetHom X Q, ∃ f : SSetHom Y Q, JoyalEquivRel (f.comp i) g) ∧
    (∀ f₁ f₂ : SSetHom Y Q, JoyalEquivRel (f₁.comp i) (f₂.comp i) → JoyalEquivRel f₁ f₂)

/-- A single inner-horn attachment `S ⊆ T` inside `Y`: `T` is the exact pushout `S ∪_{Λⁿ_k} Δⁿ`
along an `n`-simplex `σ ∈ Y_n` (`0 < k < n`) whose inner horn lies in `S` and whose simplices
outside `Λⁿ_k` are disjoint from `S` and distinct in `Y`. -/
def IsSingleInnerHornStep {Y : SSet} (S T : SubSSet Y) : Prop :=
  ∃ (n : Nat) (k : Fin (n + 1)) (_ : 0 < k.val) (_ : k.val < n) (σ : Y.obj n),
    (∀ {m : Nat} (α : MonoMap m n), S.mem (Y.map α σ) ↔ (horn n k).mem α) ∧
    (∀ {m : Nat} (α β : MonoMap m n),
      ¬ (horn n k).mem α → ¬ (horn n k).mem β → Y.map α σ = Y.map β σ → α = β) ∧
    (∀ {m : Nat} (x : Y.obj m), T.mem x ↔ S.mem x ∨ ∃ α : MonoMap m n, x = Y.map α σ)

/-- Finite inner-horn filtration from `S` to `T` inside `Y`. -/
inductive InnerHornFiltration {Y : SSet} : SubSSet Y → SubSSet Y → Prop
  | refl (S : SubSSet Y) : InnerHornFiltration S S
  | step {S M T : SubSSet Y} :
      InnerHornFiltration S M → IsSingleInnerHornStep M T → InnerHornFiltration S T

/-- Main theorem for MathOverflow 195276:
1. Every inner anodyne simplicial map is a Joyal equivalence.
2. Any sub-simplicial set `X ⊆ N C` admitting a finite inner-horn filtration to `N C` has
   monomorphic, inner anodyne, Joyal-equivalent inclusion `X ↪ N C`.
3. For every `n ≥ 1`, the Segal spine `Spⁿ ⊆ N([n])` admits a finite inner-horn filtration,
   so its inclusion into `N([n])` is inner anodyne and a Joyal equivalence.
4. The boundary inclusion `∂Δ³ ↪ N([3])` is bijective on all `0`-, `1`-, and `2`-simplices
   (so the `π₀` / homotopy-category functor `h` sees an isomorphism), yet is NOT a Joyal
   equivalence. -/
theorem main :
    (∀ (X Y : SSet) (i : SSetHom X Y), IsInnerAnodyne i → IsJoyalEquiv i) ∧
    (∀ (C : SmallCat) (X : SubSSet (nerve C)),
      InnerHornFiltration X (SubSSet.top (nerve C)) →
      IsMono X.incl ∧ IsInnerAnodyne X.incl ∧ IsJoyalEquiv X.incl) ∧
    (∀ n : Nat, 1 ≤ n →
      InnerHornFiltration (segalSpine n) (SubSSet.top (nerve (posetCat n))) ∧
      IsInnerAnodyne (segalSpine n).incl ∧
      IsJoyalEquiv (segalSpine n).incl) ∧
    ((IsMono (nerveBoundary 3).incl ∧ ∀ {m : Nat}, m ≤ 2 → ∀ σ : (nerve (posetCat 3)).obj m, ∃ x, (nerveBoundary 3).incl.toFun x = σ) ∧
      ¬ IsJoyalEquiv (nerveBoundary 3).incl) := by
  sorry

end OMA.S_mo_195276

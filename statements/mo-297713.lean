import Mathlib.Algebra.Group.Defs

/-!
# Closed substack of a quotient stack (MO 297713)

Fix a group `G` acting on a space `X`, and form the quotient stack `[X / G]`
whose objects over a base `T` are `G`-torsors `P → T` equipped with a
`G`-equivariant morphism `φ : P → X`. We formalize the complete answers to all
three questions (Q1, Q2, Q3) of MO 297713:

1. **Q1 (Non-uniqueness of presentation vs. atlas torsor property)**:
   - *Negative*: The canonical map `π : X → [X / G]` is *not* intrinsically
     universal in the category of stacks, because `[X / G]` does not uniquely
     determine `X` or `G`: for *every* group `G` acting on itself by left
     translation, every object of `[G / G](T)` is *uniquely* isomorphic to the
     trivial object `(G × T, pr₁)`, so `[G / G]` is equivalent to the point
     stack `pt` (witnessed concretely by `G = Unit` vs. `G = ℤ/2`, whose
     underlying spaces are not bijective).
   - *Positive*: `π : X → [X / G]` is the universal `G`-torsor (atlas): for
     every object `A = (P, φ) ∈ [X / G](T)`, pulling back `A` along the
     `G`-torsor `P → T` yields an explicit isomorphism
     `P ×_T A ≅ π ∘ φ` in `[X / G](P)`.
2. **Q2 (`F ≃ [Z / G]` always holds)**:
   For *every* substack `F ⊆ [X / G]` (isomorphism-closed, pullback-stable,
   and satisfying torsor descent and pointwise atlas testing), its pullback
   `Z = F ×_{[X / G]} X = {x ∈ X : π(x) ∈ F}` is automatically `G`-invariant,
   and for *every* base `T`, an object `A = (P, φ) ∈ [X / G](T)` lies in `F(T)`
   if and only if `φ(P) ⊆ Z` — yielding an explicit equivalence of groupoids
   `[Z / G](T) ≃ F(T)`.
3. **Q3 (Universal property of the locus `V = U ×_{[X / G]} F`)**:
   For any base `U` and any object `A ∈ [X / G](U)`, the fiberwise locus
   `V = {u ∈ U : u* A ∈ F(Unit)}` satisfies the exact universal property: for
   every base `T` and morphism `f : T → U`, the pullback `f* A` lies in `F(T)`
   if and only if `f` factors (uniquely) through `V ↪ U`.
-/

namespace OMA.S_mo_297713

/-- A left `G`-action on a type `X`. -/
structure GAction (G X : Type) [Group G] where
  act : G → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)

/-- A left `G`-torsor over a base `T`, given constructively by a surjective
fiber-preserving `G`-action together with its division map `div` (inverse to
the shear map `(g, p) ↦ (g · p, p)`). -/
structure GTorsor (G : Type) [Group G] (T : Type) where
  P : Type
  proj : P → T
  act : G → P → P
  act_one : ∀ p, act 1 p = p
  act_mul : ∀ g h p, act (g * h) p = act g (act h p)
  proj_act : ∀ g p, proj (act g p) = proj p
  surj : ∀ t : T, ∃ p : P, proj p = t
  div : ∀ (p q : P), proj p = proj q → G
  act_div : ∀ p q h, act (div p q h) p = q
  div_act : ∀ g p, div p (act g p) (proj_act g p).symm = g

/-- An object of the quotient stack `[X / G](T)`: a `G`-torsor `E` over `T`
with a `G`-equivariant map `phi : E.P → X`. -/
structure QuotStackObj {G X : Type} [Group G] (α : GAction G X) (T : Type) where
  torsor : GTorsor G T
  phi : torsor.P → X
  equivariant : ∀ g p, phi (torsor.act g p) = α.act g (phi p)

/-- An isomorphism `(E₁, φ₁) ≅ (E₂, φ₂)` in the groupoid `[X / G](T)`:
a bijective `G`-equivariant map over `T` intertwining `φ₁` and `φ₂`. -/
structure QuotStackIso {G X : Type} [Group G] {α : GAction G X} {T : Type}
    (A B : QuotStackObj α T) where
  toFun : A.torsor.P → B.torsor.P
  proj_comp : ∀ p, B.torsor.proj (toFun p) = A.torsor.proj p
  act_comp : ∀ g p, toFun (A.torsor.act g p) = B.torsor.act g (toFun p)
  phi_comp : ∀ p, B.phi (toFun p) = A.phi p
  inj : ∀ p₁ p₂, toFun p₁ = toFun p₂ → p₁ = p₂
  surj : ∀ q, ∃ p, toFun p = q

/-- The trivial `G`-torsor `G × T → T` with left multiplication on `G`. -/
def trivialTorsor (G : Type) [Group G] (T : Type) : GTorsor G T where
  P := G × T
  proj := Prod.snd
  act := fun g p => (g * p.1, p.2)
  act_one := fun p => by cases p; exact congrArg (fun x => (x, _)) (one_mul _)
  act_mul := fun g h p => by cases p; exact congrArg (fun x => (x, _)) (mul_assoc g h _)
  proj_act := fun _ _ => rfl
  surj := fun t => ⟨(1, t), rfl⟩
  div := fun p q _ => q.1 * p.1⁻¹
  act_div := fun p q h => by
    cases p with | mk g₁ t₁ =>
    cases q with | mk g₂ t₂ =>
    cases h
    exact congrArg (fun x => (x, t₁)) (by rw [mul_assoc, inv_mul_cancel, mul_one])
  div_act := fun g p => by
    cases p with | mk h t =>
    exact by rw [mul_assoc, mul_inv_cancel, mul_one]

/-- The canonical atlas morphism `π : X → [X / G]` evaluated on `x : T → X`:
sends `x` to the trivial torsor `G × T` with equivariant map `(g, t) ↦ g · x(t)`. -/
def atlasObj {G X : Type} [Group G] (α : GAction G X) {T : Type} (x : T → X) :
    QuotStackObj α T where
  torsor := trivialTorsor G T
  phi := fun p => α.act p.1 (x p.2)
  equivariant := fun g p => α.act_mul g p.1 (x p.2)

/-- Pullback of a `G`-torsor `E` over `T` along `f : T' → T`. -/
def pullbackTorsor {G T T' : Type} [Group G] (f : T' → T) (E : GTorsor G T) :
    GTorsor G T' where
  P := { pair : T' × E.P // f pair.1 = E.proj pair.2 }
  proj := fun pair => pair.1.1
  act := fun g pair => ⟨(pair.1.1, E.act g pair.1.2), by rw [E.proj_act]; exact pair.2⟩
  act_one := fun pair => Subtype.ext (Prod.ext rfl (E.act_one pair.1.2))
  act_mul := fun g h pair => Subtype.ext (Prod.ext rfl (E.act_mul g h pair.1.2))
  proj_act := fun _ _ => rfl
  surj := fun t' =>
    match E.surj (f t') with
    | ⟨p, hp⟩ => ⟨⟨(t', p), hp.symm⟩, rfl⟩
  div := fun p q h => E.div p.1.2 q.1.2 (by rw [← p.2, ← q.2, h])
  act_div := fun p q h => Subtype.ext (Prod.ext h (E.act_div p.1.2 q.1.2 _))
  div_act := fun g p => E.div_act g p.1.2

/-- Pullback of an object `A ∈ [X / G](T)` along `f : T' → T`. -/
def pullbackObj {G X T T' : Type} [Group G] {α : GAction G X}
    (f : T' → T) (A : QuotStackObj α T) : QuotStackObj α T' where
  torsor := pullbackTorsor f A.torsor
  phi := fun pair => A.phi pair.1.2
  equivariant := fun g pair => A.equivariant g pair.1.2

/-- Left multiplication action of a group `G` on itself (`[G / G]`). -/
def leftMulAction (G : Type) [Group G] : GAction G G where
  act := fun g h => g * h
  act_one := one_mul
  act_mul := mul_assoc

/-- The cyclic group `ℤ/2` as a concrete two-element type. -/
inductive Z2 where
  | zero : Z2
  | one : Z2

instance : Group Z2 where
  mul
    | Z2.zero, x => x
    | Z2.one, Z2.zero => Z2.one
    | Z2.one, Z2.one => Z2.zero
  one := Z2.zero
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

/-- The trivial one-element group. -/
inductive TrivG where
  | pt : TrivG

instance : Group TrivG where
  mul := fun _ _ => TrivG.pt
  one := TrivG.pt
  inv := fun _ => TrivG.pt
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul_cancel := fun _ => rfl

/-- A substack `F ⊆ [X / G]` (isomorphism-closed, pullback-stable, satisfying
torsor descent and pointwise testing on the atlas `X`). -/
structure Substack {G X : Type} [Group G] (α : GAction G X) where
  mem : ∀ {T : Type}, QuotStackObj α T → Prop
  iso_closed : ∀ {T : Type} {A B : QuotStackObj α T},
    Nonempty (QuotStackIso A B) → mem A → mem B
  pullback_stable : ∀ {T T' : Type} (f : T' → T) (A : QuotStackObj α T),
    mem A → mem (pullbackObj f A)
  pointwise_triv : ∀ {T : Type} (x : T → X),
    (∀ t : T, mem (atlasObj α (fun (_ : Unit) => x t))) →
    mem (atlasObj α x)
  torsor_descent : ∀ {T : Type} (A : QuotStackObj α T),
    mem (pullbackObj A.torsor.proj A) → mem A

/-- The pullback `Z = F ×_{[X / G]} X ⊆ X` of a substack `F` along `X → [X / G]`. -/
def pullbackSubscheme {G X : Type} [Group G] {α : GAction G X}
    (F : Substack α) (x : X) : Prop :=
  F.mem (atlasObj α (fun (_ : Unit) => x))

/-- Restriction of a `G`-action `α` to a `G`-invariant subset `Z ⊆ X`. -/
def restrictAction {G X : Type} [Group G] (α : GAction G X)
    (Z : X → Prop) (hZ : ∀ g x, Z x → Z (α.act g x)) :
    GAction G {x : X // Z x} where
  act := fun g x => ⟨α.act g x.1, hZ g x.1 x.2⟩
  act_one := fun x => Subtype.ext (α.act_one x.1)
  act_mul := fun g h x => Subtype.ext (α.act_mul g h x.1)

/-- The fiberwise locus `V = U ×_{[X / G]} F ⊆ U` where an object `A ∈ [X / G](U)`
satisfies the substack property `F`. -/
def fiberLocus {G X U : Type} [Group G] {α : GAction G X}
    (F : Substack α) (A : QuotStackObj α U) (u : U) : Prop :=
  F.mem (pullbackObj (fun (_ : Unit) => u) A)

/-- Complete formalization of MO 297713 (*closed substack of quotient stack*):
1. **Q1 (Negative & Positive)**: `[G / G](T)` is contractible (uniquely
   isomorphic to the trivial object) for every group `G` — witnessed by
   `Unit` vs. `ℤ/2` having non-bijective presentations of the same point stack
   — while `π : X → [X / G]` is the universal `G`-torsor atlas
   (`pullbackObj A.torsor.proj A ≅ atlasObj α A.phi`).
2. **Q2 (`F ≃ [Z / G]` always)**: For every substack `F ⊆ [X / G]`, the
   pullback `Z = F ×_{[X / G]} X` is automatically `G`-invariant, and
   `A ∈ F(T) ↔ ∀ p, A.phi p ∈ Z`, yielding a canonical equivalence
   `[Z / G](T) ≃ F(T)` for every base `T`.
3. **Q3 (Universal property of `V = U ×_{[X / G]} F`)**: For every object
   `A ∈ [X / G](U)` and every morphism `f : T → U`, `f* A ∈ F(T)` if and only
   if `f` factors uniquely through `V ↪ U`. -/
theorem main :
    -- Part 1 (Q1): Contractibility of [G / G], non-uniqueness of X, and atlas torsor property
    ((∀ (G : Type) [Group G] (T : Type) (A : QuotStackObj (leftMulAction G) T),
        Nonempty (QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) ∧
        ∀ (h₁ h₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
          (p : A.torsor.P), h₁.toFun p = h₂.toFun p) ∧
      ((∀ T (A : QuotStackObj (leftMulAction TrivG) T),
          Nonempty (QuotStackIso A (atlasObj (leftMulAction TrivG) (fun _ => (1 : TrivG))))) ∧
        (∀ T (A : QuotStackObj (leftMulAction Z2) T),
          Nonempty (QuotStackIso A (atlasObj (leftMulAction Z2) (fun _ => (1 : Z2))))) ∧
        ¬ ∃ (f : TrivG → Z2) (g : Z2 → TrivG), (∀ b, f (g b) = b)) ∧
      (∀ (G X : Type) [Group G] (α : GAction G X) (T : Type) (A : QuotStackObj α T),
        Nonempty (QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi)))) ∧
    -- Part 2 (Q2): G-invariance of Z = F ×_{[X / G]} X and equivalence F ≃ [Z / G]
    (∀ (G X : Type) [Group G] (α : GAction G X) (F : Substack α),
      (∀ g x, pullbackSubscheme F x ↔ pullbackSubscheme F (α.act g x)) ∧
      (∀ (T : Type) (A : QuotStackObj α T),
        F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p)) ∧
      (∀ (hZ : ∀ g x, pullbackSubscheme F x → pullbackSubscheme F (α.act g x)) (T : Type),
        ∃ (toF : QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T →
            {A : QuotStackObj α T // F.mem A})
          (ofF : {A : QuotStackObj α T // F.mem A} →
            QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T),
          (∀ B, ofF (toF B) = B) ∧ (∀ A, toF (ofF A) = A))) ∧
    -- Part 3 (Q3): Universal property of the locus V = U ×_{[X / G]} F ↪ U
    (∀ (G X : Type) [Group G] (α : GAction G X) (F : Substack α)
       (U : Type) (A : QuotStackObj α U) (T : Type) (f : T → U),
      (F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t)) ∧
      (F.mem (pullbackObj f A) →
        ∃ (f' : T → {u : U // fiberLocus F A u}),
          (∀ t, (f' t).1 = f t) ∧
          (∀ (f'' : T → {u : U // fiberLocus F A u}),
            (∀ t, (f'' t).1 = f t) → ∀ t, f'' t = f' t))) := by
  sorry

end OMA.S_mo_297713

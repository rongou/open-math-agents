import Mathlib.Logic.Basic

/-!
# MathOverflow 224687: Calculation of minimal right add(M)-approximations

Formalization of MathOverflow 224687:
Given a finite-dimensional quiver algebra `A` and a generator `M` with `Ext^1(M, M) = 0`,
Wakamatsu's lemma guarantees for every `A`-module `N` a surjective map `f : M_1 -> N`
with `M_1 in add(M)` and `Ext^1(M, ker f) = 0`. The question asks for the fastest way to
compute such a map `f` when `M` is a rigid generator (`Ext^1(M, M) = 0`).

Key mathematical answer formalized here in five parts:
1. **Evaluation construction & generator surjectivity**: For any finite `End(M)`-generating
   family `phi_1, ..., phi_d` of `Hom(M, N)`, the evaluation morphism `ev : M^d -> N` is a
   right `add(M)`-approximation; if `M` is a generator, every right `add(M)`-approximation
   is automatically an epimorphism (surjective).
2. **The rigid-generator trick (no minimality needed!)**: When `Ext^1(M, M) = 0`, we have
   `Ext^1(M, M_1) = 0` for every `M_1 in add(M)`, and consequently *every* right
   `add(M)`-approximation `f : M_1 -> N` (even non-minimal!) automatically satisfies
   `Ext^1(M, ker f) = 0`. Thus one never needs to minimize `ev : M^d -> N` to obtain
   `Ext^1(M, ker f) = 0`.
3. **Wakamatsu's Lemma in full generality**: For any extension-closed subcategory `X`,
   any right minimal `X`-approximation `f : M_1 -> N` with kernel `K` satisfies
   `Ext^1(W, K) = 0` for all `W in X`.
4. **Reduction to minimal approximations**: Splitting off any kernel direct summand `M'`
   from `M_1 = M_0 (+) M'` preserves being a right `add(M)`-approximation, and if `f`
   is right minimal then any such kernel summand `M'` is zero.
5. **Concrete quiver algebra witness (`F_2[x]/(x^2)`)**: There exists a concrete abelian
   category (realized in the proof by `F_2[x]/(x^2)`-modules) with (a) a rigid object `A`
   (`Ext^1(A, A) = 0`) admitting a non-minimal surjective right `add(A)`-approximation
   `A (+) A -> S` whose kernel `K_1` still satisfies `Ext^1(A, K_1) = 0`, and (b) a
   non-rigid object `S` (`¬Ext^1(S, S) = 0`) admitting a right `add(S)`-approximation
   `S -> 0` whose kernel `K_2` fails `Ext^1(S, K_2) = 0`.
-/

namespace OMA.S_mo_224687

/-- An abelian category with finite biproducts, short exact sequences, and pushouts
    of short exact sequences along arbitrary morphisms from the kernel. -/
structure AbCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {X Y Z W} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y),
    comp (comp h g) f = comp h (comp g f)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero X Y
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (g h : Hom Y Z) (f : Hom X Y),
    comp (add g h) f = add (comp g f) (comp h f)
  /-- Zero object. -/
  zeroObj : Obj
  to_zeroObj_unique : ∀ {X} (f : Hom X zeroObj), f = zero X zeroObj
  from_zeroObj_unique : ∀ {X} (f : Hom zeroObj X), f = zero zeroObj X
  /-- Finite biproducts. -/
  biproduct : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biproduct X Y)
  inr : ∀ X Y, Hom Y (biproduct X Y)
  fst : ∀ X Y, Hom (biproduct X Y) X
  snd : ∀ X Y, Hom (biproduct X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero X Y
  biproduct_id : ∀ X Y,
    add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biproduct X Y)
  /-- Short exact sequences `0 -> K --u--> E --v--> N -> 0`. -/
  IsSES : ∀ {K E N}, Hom K E → Hom E N → Prop
  ses_mono : ∀ {K E N} {u : Hom K E} {v : Hom E N}, IsSES u v →
    ∀ {W} (a b : Hom W K), comp u a = comp u b → a = b
  ses_epi : ∀ {K E N} {u : Hom K E} {v : Hom E N}, IsSES u v →
    ∀ {W} (a b : Hom N W), comp a v = comp b v → a = b
  ses_comp_zero : ∀ {K E N} {u : Hom K E} {v : Hom E N}, IsSES u v →
    comp v u = zero K N
  ses_ker_univ : ∀ {K E N} {u : Hom K E} {v : Hom E N}, IsSES u v →
    ∀ {W} (h : Hom W E), comp v h = zero W N → ∃ t : Hom W K, comp u t = h
  /-- Pushout of a short exact sequence `0 -> K --u--> E --v--> X -> 0` along any
      morphism `g : K -> L`: yields a short exact sequence `0 -> L --j--> P --q--> X -> 0`
      and a morphism `α : E -> P` with `α ∘ u = j ∘ g`, `q ∘ α = v`, and the universal
      property for morphisms `f : L -> N` annihilating `g`. -/
  pushout_ses : ∀ {K E X L} {u : Hom K E} {v : Hom E X} (g : Hom K L),
    IsSES u v →
    ∃ (P : Obj) (j : Hom L P) (q : Hom P X) (α : Hom E P),
      IsSES j q ∧
      comp α u = comp j g ∧
      comp q α = v ∧
      ∀ {N} (f : Hom L N), comp f g = zero K N →
        ∃ π : Hom P N, comp π j = f ∧ comp π α = zero E N
  /-- Splitting equivalence for short exact sequences: if `0 -> A --j--> P --q--> B -> 0`
      has a retraction `r : P -> A` (`r ∘ j = id_A`), then it also has a complementary
      section `s : B -> P` (`q ∘ s = id_B` and `j ∘ r + s ∘ q = id_P`). -/
  ses_retract_to_split : ∀ {A P B} {j : Hom A P} {q : Hom P B},
    IsSES j q → ∀ (r : Hom P A), comp r j = id A →
      ∃ s : Hom B P, comp q s = id B ∧ add (comp j r) (comp s q) = id P

/-- An isomorphism in `C`. -/
def IsIso {C : AbCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Epimorphism in `C`. -/
def IsEpi {C : AbCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W} (a b : C.Hom Y W), C.comp a f = C.comp b f → a = b

/-- Finite direct power `M^d` in `C`. -/
def finPow (C : AbCat) (M : C.Obj) : Nat → C.Obj
  | 0 => C.zeroObj
  | d + 1 => C.biproduct M (finPow C M d)

/-- Evaluation morphism `(φ_0, ..., φ_{d-1}) : M^d -> N` for a family `φ : Fin d -> Hom M N`. -/
def evalMor (C : AbCat) {M N : C.Obj} : ∀ {d : Nat}, (Fin d → C.Hom M N) → C.Hom (finPow C M d) N
  | 0, _ => C.zero C.zeroObj N
  | _ + 1, φ =>
    C.add (C.comp (φ ⟨0, by omega⟩) (C.fst M _))
      (C.comp (evalMor C (fun i => φ i.succ)) (C.snd M _))

/-- Finite sum of morphisms in `C`. -/
def homSum (C : AbCat) {X Y : C.Obj} : ∀ {d : Nat}, (Fin d → C.Hom X Y) → C.Hom X Y
  | 0, _ => C.zero X Y
  | _ + 1, f => C.add (f ⟨0, by omega⟩) (homSum C (fun i => f i.succ))

/-- The additive closure `add(M)`: objects isomorphic to a direct summand of some `M^d`. -/
def InAdd (C : AbCat) (M X : C.Obj) : Prop :=
  ∃ (d : Nat) (s : C.Hom X (finPow C M d)) (r : C.Hom (finPow C M d) X),
    C.comp r s = C.id X

/-- `M` is a generator of `C` if every object admits an epimorphism from some object in `add(M)`. -/
def IsGenerator (C : AbCat) (M : C.Obj) : Prop :=
  ∀ N : C.Obj, ∃ (M' : C.Obj) (e : C.Hom M' N), InAdd C M M' ∧ IsEpi e

/-- Yoneda vanishing `Ext^1(X, Y) = 0`: every short exact sequence `0 -> Y -> E -> X -> 0`
    admits a retraction (splits). -/
def Ext1Vanishes (C : AbCat) (X Y : C.Obj) : Prop :=
  ∀ {E : C.Obj} {u : C.Hom Y E} {v : C.Hom E X}, C.IsSES u v →
    ∃ r : C.Hom E Y, C.comp r u = C.id Y

/-- A subcategory `X` is closed under extensions. -/
def ExtClosed (C : AbCat) (X : C.Obj → Prop) : Prop :=
  ∀ {A B E : C.Obj} {u : C.Hom A E} {v : C.Hom E B},
    C.IsSES u v → X A → X B → X E

/-- A morphism `f : M₁ -> N` is a right `X`-approximation (precover) of `N`. -/
def IsRightApprox (C : AbCat) (X : C.Obj → Prop) {M₁ N : C.Obj} (f : C.Hom M₁ N) : Prop :=
  X M₁ ∧ ∀ {W : C.Obj} (g : C.Hom W N), X W → ∃ h : C.Hom W M₁, C.comp f h = g

/-- A morphism `f : M₁ -> N` is right minimal: every endomorphism `h` with `f ∘ h = f` is an iso. -/
def IsRightMinimal {C : AbCat} {M₁ N : C.Obj} (f : C.Hom M₁ N) : Prop :=
  ∀ h : C.Hom M₁ M₁, C.comp f h = f → IsIso h

/-- `φ : Fin d -> Hom M N` generates `Hom(M, N)` as a right `End(M)`-module. -/
def EndGenerates (C : AbCat) {M N : C.Obj} {d : Nat} (φ : Fin d → C.Hom M N) : Prop :=
  ∀ g : C.Hom M N, ∃ c : Fin d → C.Hom M M, g = homSum C (fun i => C.comp (φ i) (c i))

/--
Main theorem for MathOverflow 224687:
1. Evaluation construction & generator surjectivity: any finite `End(M)`-generating family
   for `Hom(M, N)` yields a right `add(M)`-approximation `evalMor : M^d -> N`, and if `M`
   is a generator then every right `add(M)`-approximation is an epimorphism.
2. Rigid-generator trick (no minimality required): if `Ext^1(M, M) = 0`, then
   `Ext^1(M, M₁) = 0` for all `M₁ in add(M)`, and *every* right `add(M)`-approximation
   `f : M₁ -> N` with short exact sequence `0 -> K -> M₁ -> N -> 0` automatically
   satisfies `Ext^1(M, K) = 0` without needing right minimality.
3. Wakamatsu's Lemma in full generality: for any extension-closed subcategory `X`, any
   right minimal `X`-approximation `f : M₁ -> N` with kernel `K` satisfies
   `Ext^1(W, K) = 0` for all `W in X`.
4. Minimal approximation reduction: splitting off any kernel summand `M'` from
   `M₁ = M₀ (+) M'` preserves being a right `add(M)`-approximation, and if `f` is right
   minimal then `M'` is isomorphic to `0`.
5. Concrete quiver algebra witness (`F_2[x]/(x^2)`): there exists a concrete `AbCat`
   with (a) a rigid object `A` (`Ext^1(A, A) = 0`) admitting a non-minimal surjective
   right `add(A)`-approximation `A (+) A -> S` whose kernel `K₁` still satisfies
   `Ext^1(A, K₁) = 0`, and (b) a non-rigid object `S` (`¬Ext^1(S, S) = 0`) admitting a
   right `add(S)`-approximation `S -> 0` whose kernel `K₂` fails `Ext^1(S, K₂) = 0`.
-/
theorem main :
    -- Part 1: Evaluation construction & generator surjectivity
    (∀ (C : AbCat) (M N : C.Obj) {d : Nat} (φ : Fin d → C.Hom M N),
      EndGenerates C φ → IsRightApprox C (InAdd C M) (evalMor C φ)) ∧
    (∀ (C : AbCat) (M M₁ N : C.Obj) (f : C.Hom M₁ N),
      IsGenerator C M → IsRightApprox C (InAdd C M) f → IsEpi f) ∧
    -- Part 2: Rigid-generator trick (Ext^1(M, M) = 0 => no minimality needed!)
    (∀ (C : AbCat) (M M₁ : C.Obj),
      Ext1Vanishes C M M → InAdd C M M₁ → Ext1Vanishes C M M₁) ∧
    (∀ (C : AbCat) (M K M₁ N : C.Obj) (ι : C.Hom K M₁) (f : C.Hom M₁ N),
      Ext1Vanishes C M M → C.IsSES ι f → IsRightApprox C (InAdd C M) f →
      Ext1Vanishes C M K) ∧
    -- Part 3: Wakamatsu's Lemma in full generality
    (∀ (C : AbCat) (X : C.Obj → Prop) (K M₁ N : C.Obj) (ι : C.Hom K M₁) (f : C.Hom M₁ N),
      ExtClosed C X → C.IsSES ι f → IsRightApprox C X f → IsRightMinimal f →
      ∀ W : C.Obj, X W → Ext1Vanishes C W K) ∧
    -- Part 4: Kernel summand reduction & minimality criterion
    (∀ (C : AbCat) (M M₀ M' N : C.Obj) (f : C.Hom (C.biproduct M₀ M') N),
      IsRightApprox C (InAdd C M) f →
      C.comp f (C.inr M₀ M') = C.zero M' N →
      IsRightApprox C (InAdd C M) (C.comp f (C.inl M₀ M')) ∧
      (IsRightMinimal f → IsIso (C.zero M' C.zeroObj))) ∧
    -- Part 5: Concrete quiver algebra witness (rigid non-minimal vs non-rigid failure)
    (∃ (C : AbCat) (A S K₁ : C.Obj) (ι₁ : C.Hom K₁ (C.biproduct A A))
       (f₁ : C.Hom (C.biproduct A A) S)
       (K₂ : C.Obj) (ι₂ : C.Hom K₂ S) (f₂ : C.Hom S C.zeroObj),
       Ext1Vanishes C A A ∧
       C.IsSES ι₁ f₁ ∧ IsRightApprox C (InAdd C A) f₁ ∧ ¬IsRightMinimal f₁ ∧
       IsEpi f₁ ∧ Ext1Vanishes C A K₁ ∧
       ¬Ext1Vanishes C S S ∧
       C.IsSES ι₂ f₂ ∧ IsRightApprox C (InAdd C S) f₂ ∧ ¬Ext1Vanishes C S K₂) := by
  sorry

end OMA.S_mo_224687

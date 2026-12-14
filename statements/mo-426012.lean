import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_426012

/-- A `k`-linear additive category (objects, `k`-vector space hom-sets, zero object,
and finite biproducts). -/
structure PreAbCat (k : Type) [Field k] where
  Obj : Type 1
  Hom : Obj → Obj → Type
  zero_obj : Obj
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zero_hom : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  smul : ∀ {X Y}, k → Hom X Y → Hom X Y
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  add_zero : ∀ {X Y} (f : Hom X Y), add f (zero_hom X Y) = f
  add_neg_cancel : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero_hom X Y
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (h₁ h₂ : Hom Y Z) (f : Hom X Y),
    comp (add h₁ h₂) f = add (comp h₁ f) (comp h₂ f)
  comp_zero : ∀ {X Y Z} (h : Hom Y Z), comp h (zero_hom X Y) = zero_hom X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero_hom Y Z) f = zero_hom X Z
  one_smul : ∀ {X Y} (f : Hom X Y), smul 1 f = f
  mul_smul : ∀ {X Y} (a b : k) (f : Hom X Y), smul (a * b) f = smul a (smul b f)
  smul_add : ∀ {X Y} (a : k) (f g : Hom X Y), smul a (add f g) = add (smul a f) (smul a g)
  add_smul : ∀ {X Y} (a b : k) (f : Hom X Y), smul (a + b) f = add (smul a f) (smul b f)
  comp_smul : ∀ {X Y Z} (h : Hom Y Z) (a : k) (f : Hom X Y),
    comp h (smul a f) = smul a (comp h f)
  smul_comp : ∀ {X Y Z} (a : k) (h : Hom Y Z) (f : Hom X Y),
    comp (smul a h) f = smul a (comp h f)
  zero_obj_to : ∀ {X} (f : Hom X zero_obj), f = zero_hom X zero_obj
  zero_obj_from : ∀ {X} (f : Hom zero_obj X), f = zero_hom zero_obj X
  biprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprod X Y)
  inr : ∀ X Y, Hom Y (biprod X Y)
  fst : ∀ X Y, Hom (biprod X Y) X
  snd : ∀ X Y, Hom (biprod X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero_hom Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero_hom X Y
  inl_fst_add_inr_snd : ∀ X Y,
    add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)

namespace PreAbCat

variable {k : Type} [Field k] (C : PreAbCat k)

/-- An object is zero iff its identity morphism is zero. -/
def IsZero (X : C.Obj) : Prop :=
  C.id X = C.zero_hom X X

/-- A morphism is an isomorphism iff it admits a two-sided inverse. -/
def IsIso {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Two objects are isomorphic iff there is an isomorphism between them. -/
def Iso (X Y : C.Obj) : Prop :=
  ∃ f : C.Hom X Y, C.IsIso f

/-- A morphism is a monomorphism iff it is left-cancellative. -/
def IsMono {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (g h : C.Hom W X), C.comp f g = C.comp f h → g = h

/-- A morphism is an epimorphism iff it is right-cancellative. -/
def IsEpi {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g h : C.Hom Y Z), C.comp g f = C.comp h f → g = h

/-- `f : X → Y` is a kernel of `g : Y → Z`. -/
def IsKernel {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) : Prop :=
  C.comp g f = C.zero_hom X Z ∧
    ∀ {W : C.Obj} (h : C.Hom W Y), C.comp g h = C.zero_hom W Z →
      ∃ u : C.Hom W X, C.comp f u = h ∧ ∀ u' : C.Hom W X, C.comp f u' = h → u' = u

/-- `g : Y → Z` is a cokernel of `f : X → Y`. -/
def IsCokernel {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) : Prop :=
  C.comp g f = C.zero_hom X Z ∧
    ∀ {W : C.Obj} (h : C.Hom Y W), C.comp h f = C.zero_hom X W →
      ∃ u : C.Hom Z W, C.comp u g = h ∧ ∀ u' : C.Hom Z W, C.comp u' g = h → u' = u

/-- `0 → X →f Y →g Z → 0` is a short exact sequence. -/
def IsSES {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) : Prop :=
  C.IsMono f ∧ C.IsEpi g ∧ C.IsKernel f g ∧ C.IsCokernel f g

/-- A simple object (corresponding to a `σ`-stable object in the phase subcategory `P(φ)`):
nonzero, and every monomorphism into it is either from a zero object or an isomorphism. -/
def IsSimple (S : C.Obj) : Prop :=
  ¬ C.IsZero S ∧ ∀ {K : C.Obj} (i : C.Hom K S), C.IsMono i → C.IsZero K ∨ C.IsIso i

/-- An indecomposable object: nonzero, and not isomorphic to any nontrivial biproduct. -/
def IsIndecomposable (E : C.Obj) : Prop :=
  ¬ C.IsZero E ∧ ∀ (A B : C.Obj), C.Iso E (C.biprod A B) → C.IsZero A ∨ C.IsZero B

/-- A Jordan-Hölder filtration of `E` with ordered list of simple composition factors
`[S₁, ..., Sₙ]`, meaning `0 = E₀ ⊂ E₁ ⊂ ... ⊂ Eₙ = E` with `Eᵢ / Eᵢ₋₁ ≅ Sᵢ`. -/
inductive JHFiltration : C.Obj → List C.Obj → Prop where
  | nil {E : C.Obj} : C.IsZero E → JHFiltration E []
  | cons {E S Q : C.Obj} {rest : List C.Obj}
      (i : C.Hom S E) (p : C.Hom E Q) :
      C.IsSimple S → C.IsSES i p → JHFiltration Q rest → JHFiltration E (S :: rest)

/-- An object is a finite direct sum of simple objects (the trivial semistable case). -/
inductive IsDirectSumOfSimples : C.Obj → Prop where
  | zero {E : C.Obj} : C.IsZero E → IsDirectSumOfSimples E
  | cons {E S E' : C.Obj} :
      C.IsSimple S → IsDirectSumOfSimples E' → C.Iso E (C.biprod S E') →
        IsDirectSumOfSimples E

end PreAbCat

/-- A `k`-linear abelian category: a `k`-linear additive category with kernels, cokernels,
every monomorphism a kernel of its cokernel, every epimorphism a cokernel of its kernel,
and every bimorphism an isomorphism. -/
structure AbCat (k : Type) [Field k] extends PreAbCat k where
  has_ker : ∀ {X Y : Obj} (f : Hom X Y), ∃ (K : Obj) (i : Hom K X), toPreAbCat.IsKernel i f
  has_coker : ∀ {X Y : Obj} (f : Hom X Y), ∃ (Q : Obj) (p : Hom Y Q), toPreAbCat.IsCokernel f p
  mono_is_ker : ∀ {X Y : Obj} (f : Hom X Y), toPreAbCat.IsMono f →
    ∃ (Q : Obj) (p : Hom Y Q), toPreAbCat.IsSES f p
  epi_is_coker : ∀ {X Y : Obj} (g : Hom X Y), toPreAbCat.IsEpi g →
    ∃ (K : Obj) (i : Hom K X), toPreAbCat.IsSES i g
  epi_mono_iso : ∀ {X Y : Obj} (f : Hom X Y),
    toPreAbCat.IsMono f → toPreAbCat.IsEpi f → toPreAbCat.IsIso f

/-- Resolution of MathOverflow 426012 (*Existence of different Jordan-Hölder filtrations*):
for any field `k` (in particular `k = ℂ` for a Bridgeland stability condition `σ` on `D^b(X)`
of a projective K3 surface, whose phase subcategory `P(φ)` is a finite-length `ℂ`-linear
abelian subcategory of the tilting heart):

1. **Subobject and quotient criteria**: in any finite-length `k`-linear abelian category `C`,
   a simple object `S` occurs as the bottom (subobject) Jordan-Hölder factor of some
   JH filtration of `E` iff `Hom(S, E) ≠ 0`, and occurs as the top (quotient) JH factor
   of some JH filtration of `E` iff `Hom(E, S) ≠ 0`.
2. **Length-2 rigidity**: any length-2 object admitting two JH filtrations with distinct
   non-isomorphic factor orders `[S₁, S₂]` and `[S₂, S₁]` splits as a direct sum of simples,
   so length 3 is the sharp minimum for a nontrivial example.
3. **Existence of a nontrivial (even indecomposable) length-3 example**: over every field `k`,
   there exists a `k`-linear abelian category `C` containing three pairwise non-isomorphic
   simple objects `S₁, S₂, S₃` and an indecomposable (hence not a direct sum of simples)
   length-3 object `E` admitting two JH filtrations with distinct factor orders
   `[S₂, S₁, S₃]` and `[S₂, S₃, S₁]`, with exact bottom factor `{S₂}` and top factors
   `{S₁, S₃}` witnessed by `Hom`. -/
theorem main :
    (∀ (k : Type) [Field k] (C : AbCat k),
      (∀ X : C.Obj, ∃ fs, C.toPreAbCat.JHFiltration X fs) →
      ∀ (E S : C.Obj), C.toPreAbCat.IsSimple S →
        ((∃ rest, C.toPreAbCat.JHFiltration E (S :: rest)) ↔
          ∃ f : C.Hom S E, f ≠ C.zero_hom S E) ∧
        ((∃ init, C.toPreAbCat.JHFiltration E (init ++ [S])) ↔
          ∃ g : C.Hom E S, g ≠ C.zero_hom E S)) ∧
    (∀ (k : Type) [Field k] (C : AbCat k) (E S₁ S₂ : C.Obj),
      ¬ C.toPreAbCat.Iso S₁ S₂ →
      C.toPreAbCat.JHFiltration E [S₁, S₂] →
      C.toPreAbCat.JHFiltration E [S₂, S₁] →
      C.toPreAbCat.IsDirectSumOfSimples E) ∧
    (∀ (k : Type) [Field k],
      ∃ (C : AbCat k) (S₁ S₂ S₃ E : C.Obj),
        C.toPreAbCat.IsSimple S₁ ∧
        C.toPreAbCat.IsSimple S₂ ∧
        C.toPreAbCat.IsSimple S₃ ∧
        ¬ C.toPreAbCat.Iso S₁ S₂ ∧
        ¬ C.toPreAbCat.Iso S₁ S₃ ∧
        ¬ C.toPreAbCat.Iso S₂ S₃ ∧
        C.toPreAbCat.IsIndecomposable E ∧
        ¬ C.toPreAbCat.IsDirectSumOfSimples E ∧
        C.toPreAbCat.JHFiltration E [S₂, S₁, S₃] ∧
        C.toPreAbCat.JHFiltration E [S₂, S₃, S₁] ∧
        (∃ f : C.Hom S₂ E, f ≠ C.zero_hom S₂ E) ∧
        (∀ f : C.Hom S₁ E, f = C.zero_hom S₁ E) ∧
        (∀ f : C.Hom S₃ E, f = C.zero_hom S₃ E) ∧
        (∃ g : C.Hom E S₁, g ≠ C.zero_hom E S₁) ∧
        (∃ g : C.Hom E S₃, g ≠ C.zero_hom E S₃) ∧
        (∀ g : C.Hom E S₂, g = C.zero_hom E S₂)) := by
  sorry

end OMA.S_mo_426012

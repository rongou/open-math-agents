import Mathlib.Logic.Basic

/-!
# Unique Smashing Extensions of t-Structures from Compact Objects (mo-384060)

Let `T` be a compactly generated triangulated category with small coproducts
and subcategory `T₀` of compact objects, and let `t₀ = (U₀, V₀)` be a
t-structure on `T₀`. We formalize the general theory and concrete models
answering `mo-384060`:

1. **Orthogonality duality and automatic coproduct closure of the left aisle**:
   For every t-structure `(U, V)` on `T`, `U = ⊥(V[-1])` and `V = (U[1])⊥`.
   In particular, the left aisle `U` is automatically closed under all small
   coproducts, and a t-structure `(U, V)` extends `t₀` on `T₀` iff its
   truncation triangles on compact objects agree with those of `t₀`.
2. **Universal sandwich for smashing extensions**:
   The compactly generated co-aisle `V_cg := (U₀[1])⊥` is automatically
   smashing (coproduct-closed), and every smashing extension `(U, V)` of `t₀`
   satisfies `U_cg ⊆ U ⊆ U_max` and `V_min ⊆ V ⊆ V_cg`, where `V_min` is the
   smallest replete, cosuspended, extension-closed, coproduct-closed
   subcategory containing `V₀`.
3. **Exact uniqueness criterion**:
   If `V_cg ⊆ V_min`, then `t₀` has at most one smashing extension (and when
   `t_cg` is a t-structure, it is the unique smashing extension). Conversely,
   whenever both `t_cg` and `t_max` are smashing extensions, uniqueness holds
   iff `V_cg = V_min` (equivalently `U_cg = U_max`).
4. **Positive compactly generated model**:
   In the graded category `GrCat`, the standard t-structure on compact
   (finite-support) objects extends uniquely to a smashing t-structure.
5. **Negative compactly generated model**:
   In the asymmetric graded category `AsymGrCat` (which satisfies compact
   generation `T₀⊥ = 0`), the t-structure `({0}, T₀)` on compact objects
   admits two distinct smashing extensions `t₁ ≠ t₂`.
-/

namespace OMA.S_mo_384060

/-- A triangulated category with small coproducts, formulated via its shift
autoequivalence, orthogonality `HomZero X Y` (`Hom(X, Y) = 0`), distinguished
triangles `DistTri A B C`, and `Nat`-indexed / `Type`-indexed coproducts. -/
structure TriCat where
  Obj : Type
  zero : Obj
  shift : Obj → Obj
  unshift : Obj → Obj
  HomZero : Obj → Obj → Prop
  DistTri : Obj → Obj → Obj → Prop
  Coprod : (I : Type) → (I → Obj) → Obj
  shift_unshift : ∀ X, shift (unshift X) = X
  unshift_shift : ∀ X, unshift (shift X) = X
  shift_zero : shift zero = zero
  hom_zero_left : ∀ Y, HomZero zero Y
  hom_zero_right : ∀ X, HomZero X zero
  hom_shift : ∀ X Y, HomZero (shift X) (shift Y) ↔ HomZero X Y
  tri_rot : ∀ A B C, DistTri A B C → DistTri B C (shift A)
  tri_rot_inv : ∀ A B C, DistTri A B C → DistTri (unshift C) A B
  tri_triv_l : ∀ X, DistTri X X zero
  tri_triv_r : ∀ X, DistTri zero X X
  tri_hom_left : ∀ A B C W, DistTri A B C → HomZero A W → HomZero C W → HomZero B W
  tri_hom_right : ∀ A B C W, DistTri A B C → HomZero W A → HomZero W C → HomZero W B
  tri_eq_of_zero_right : ∀ A B C, DistTri A B C → HomZero C C → A = B
  tri_eq_of_zero_left : ∀ A B C, DistTri A B C → HomZero A A → B = C
  hom_coprod_left : ∀ (I : Type) (f : I → Obj) (W : Obj),
    HomZero (Coprod I f) W ↔ ∀ i : I, HomZero (f i) W

/-- An object `C` is compact if `Hom(C, ∐ fᵢ) = 0 ↔ ∀ i, Hom(C, fᵢ) = 0`. -/
def IsCompact (T : TriCat) (C : T.Obj) : Prop :=
  ∀ (I : Type) (f : I → T.Obj),
    T.HomZero C (T.Coprod I f) ↔ ∀ i : I, T.HomZero C (f i)

/-- Compact generation: `T₀` consists of compact objects and `T₀⊥ = 0`. -/
def IsCompactlyGenerated (T : TriCat) (T₀ : T.Obj → Prop) : Prop :=
  (∀ C, T₀ C → IsCompact T C) ∧
  (∀ Y, (∀ C, T₀ C → T.HomZero C Y) → T.HomZero Y Y)

/-- A subcategory `S` is closed under all small coproducts. -/
def CoprodClosed (T : TriCat) (S : T.Obj → Prop) : Prop :=
  ∀ (I : Type) (f : I → T.Obj), (∀ i, S (f i)) → S (T.Coprod I f)

/-- A t-structure `(U, V)` on `T` (in cohomological indexing `U = T^≤0`,
`V = T^≥0`, with `V[-1] = T^≥1`). -/
structure TStructure (T : TriCat) where
  U : T.Obj → Prop
  V : T.Obj → Prop
  U_shift : ∀ X, U X → U (T.shift X)
  V_unshift : ∀ X, V X → V (T.unshift X)
  orth : ∀ X Y, U X → V Y → T.HomZero X (T.unshift Y)
  trunc : ∀ X, ∃ A B, U A ∧ V B ∧ T.DistTri A X (T.unshift B)

/-- A t-structure `t₀` on a subcategory `T₀ ⊆ T`. -/
structure SubTStructure (T : TriCat) (T₀ : T.Obj → Prop) where
  U₀ : T.Obj → Prop
  V₀ : T.Obj → Prop
  U₀_sub : ∀ C, U₀ C → T₀ C
  V₀_sub : ∀ C, V₀ C → T₀ C
  U₀_shift : ∀ C, U₀ C → U₀ (T.shift C)
  V₀_unshift : ∀ C, V₀ C → V₀ (T.unshift C)
  orth₀ : ∀ C D, U₀ C → V₀ D → T.HomZero C (T.unshift D)
  trunc₀ : ∀ C, T₀ C → ∃ A B, U₀ A ∧ V₀ B ∧ T.DistTri A C (T.unshift B)

/-- A t-structure `t` on `T` is smashing if its co-aisle `V` is closed under
all small coproducts. -/
def IsSmashing {T : TriCat} (t : TStructure T) : Prop :=
  CoprodClosed T t.V

/-- A t-structure `t` on `T` extends `t₀` on `T₀` if `U` and `V` agree with
`U₀` and `V₀` on `T₀`. -/
def Extends {T : TriCat} {T₀ : T.Obj → Prop} (t : TStructure T)
    (t₀ : SubTStructure T T₀) : Prop :=
  (∀ C, T₀ C → (t.U C ↔ t₀.U₀ C)) ∧ (∀ C, T₀ C → (t.V C ↔ t₀.V₀ C))

/-- The compactly generated co-aisle `V_cg = (U₀[1])⊥`. -/
def Vcg {T : TriCat} {T₀ : T.Obj → Prop} (t₀ : SubTStructure T T₀) (Y : T.Obj) : Prop :=
  ∀ C, t₀.U₀ C → T.HomZero (T.shift C) Y

/-- The compactly generated aisle `U_cg = ⊥(V_cg[-1])`. -/
def Ucg {T : TriCat} {T₀ : T.Obj → Prop} (t₀ : SubTStructure T T₀) (X : T.Obj) : Prop :=
  ∀ Y, Vcg t₀ Y → T.HomZero X (T.unshift Y)

/-- The smallest cosuspended, extension-closed, coproduct-closed subcategory
containing `V₀`. -/
inductive Vmin {T : TriCat} {T₀ : T.Obj → Prop} (t₀ : SubTStructure T T₀) : T.Obj → Prop
  | of_base {C} : t₀.V₀ C → Vmin t₀ C
  | of_unshift {X} : Vmin t₀ X → Vmin t₀ (T.unshift X)
  | of_ext {A B C} : T.DistTri A B C → Vmin t₀ A → Vmin t₀ C → Vmin t₀ B
  | of_coprod {I : Type} {f : I → T.Obj} : (∀ i, Vmin t₀ (f i)) → Vmin t₀ (T.Coprod I f)

/-- The maximal possible aisle `U_max = ⊥(V_min[-1])` for a smashing extension. -/
def Umax {T : TriCat} {T₀ : T.Obj → Prop} (t₀ : SubTStructure T T₀) (X : T.Obj) : Prop :=
  ∀ Y, Vmin t₀ Y → T.HomZero X (T.unshift Y)

/-- Two t-structures are equal if their aisles and co-aisles coincide. -/
def TStructEq {T : TriCat} (t₁ t₂ : TStructure T) : Prop :=
  (∀ X, t₁.U X ↔ t₂.U X) ∧ (∀ X, t₁.V X ↔ t₂.V X)

/-- Main theorem characterizing unique smashing extensions of t-structures from
compact objects, together with positive and negative compactly generated models. -/
theorem main :
    -- 1. Orthogonality duality, automatic coproduct closure of U, and truncation compatibility
    (∀ (T : TriCat) (t : TStructure T),
      (∀ X, t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y)) ∧
      (∀ Y, t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y) ∧
      CoprodClosed T t.U ∧
      (∀ (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀),
        (∀ C, T₀ C → T₀ (T.unshift C)) →
        (Extends t t₀ ↔
          ∀ C, T₀ C → ∀ A B, t₀.U₀ A → t₀.V₀ B →
            T.DistTri A C (T.unshift B) → t.U A ∧ t.V B))) ∧
    -- 2. Universal sandwich for every smashing extension
    (∀ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀),
      (∀ C, T₀ C → IsCompact T C) →
      (∀ C, T₀ C → T₀ (T.shift C)) →
      CoprodClosed T (Vcg t₀) ∧
      (∀ t : TStructure T, IsSmashing t → Extends t t₀ →
        (∀ X, Ucg t₀ X → t.U X) ∧
        (∀ X, t.U X → Umax t₀ X) ∧
        (∀ Y, Vmin t₀ Y → t.V Y) ∧
        (∀ Y, t.V Y → Vcg t₀ Y))) ∧
    -- 3. Exact necessary and sufficient uniqueness criterion
    (∀ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀),
      ((∀ Y, Vcg t₀ Y → Vmin t₀ Y) →
        ∀ t₁ t₂ : TStructure T,
          IsSmashing t₁ → Extends t₁ t₀ →
          IsSmashing t₂ → Extends t₂ t₀ →
          TStructEq t₁ t₂) ∧
      (∀ t_cg t_max : TStructure T,
        (∀ Y, t_cg.V Y ↔ Vcg t₀ Y) →
        (∀ Y, t_max.V Y ↔ Vmin t₀ Y) →
        IsSmashing t_cg → Extends t_cg t₀ →
        IsSmashing t_max → Extends t_max t₀ →
        ((∀ t₁ t₂ : TStructure T,
            IsSmashing t₁ → Extends t₁ t₀ →
            IsSmashing t₂ → Extends t₂ t₀ →
            TStructEq t₁ t₂) ↔
         (∀ Y, Vcg t₀ Y ↔ Vmin t₀ Y)))) ∧
    -- 4. Positive compactly generated model: unique smashing extension
    (∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀) (t : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t ∧ Extends t t₀ ∧
      ∀ t' : TStructure T, IsSmashing t' → Extends t' t₀ → TStructEq t' t) ∧
    -- 5. Negative compactly generated model: two distinct smashing extensions
    (∃ (T : TriCat) (T₀ : T.Obj → Prop) (t₀ : SubTStructure T T₀)
       (t₁ t₂ : TStructure T),
      IsCompactlyGenerated T T₀ ∧
      IsSmashing t₁ ∧ Extends t₁ t₀ ∧
      IsSmashing t₂ ∧ Extends t₂ t₀ ∧
      ¬ TStructEq t₁ t₂) := by
  sorry

end OMA.S_mo_384060

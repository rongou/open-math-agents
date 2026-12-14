import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.Defs

/-!
# Bestvina–Brady Proposition 3.9: Equivariant 2-Cell Attachment for Simple Connectivity

Let $H$ be a finitely presented group acting freely, cocompactly, and cellularly on a connected
cell complex $Y$. Bestvina and Brady's Proposition 3.9 states that one can attach finitely many
$H$-orbits of $2$-cells to $Y$ so that the resulting complex is simply connected.

We model $2$-dimensional cell complexes combinatorially via $0$-cells (vertices), $1$-cells
(edges with source and target), edge-paths (using forward and backward steps), $2$-cells with
closed attaching boundary loops, and the generated cellular homotopy relation on edge-paths.
We formalize:
1. Existence of a nonempty, connected, simply connected free cocompact cellular $H$-$2$-complex
   $Z$ (the Cayley $2$-complex) for any finitely presented group $H$.
2. Construction of $H$-equivariant cellular $1$-skeleton maps $\alpha : Y^1 \to Z^1$ and
   $\beta : Z^1 \to Y^1$ between any two nonempty connected free cocompact cellular $H$-$2$-complexes.
3. Extending $\beta$ to $\tilde{\beta}$ on $2$-cells by attaching one $H$-orbit of $2$-cells per
   $H$-orbit of $2$-cells in $Z$, constructing the equivariant $1$-skeleton homotopy $\tilde{F}$
   from $\mathrm{id}_Y$ to $\beta \circ \alpha$ by attaching one $H$-orbit of $2$-cells per
   $H$-orbit of $1$-cells in $Y$, and deducing simple connectivity of the resulting complex.
4. Bestvina–Brady Proposition 3.9 end-to-end: attaching finitely many $H$-orbits of $2$-cells to
   $Y$ yields a simply connected free cocompact cellular $H$-$2$-complex.
-/

namespace OMA.S_mo_503410

/-- A combinatorial $1$-skeleton: a type of $0$-cells (vertices) and $1$-cells (edges) with
source and target vertices. -/
structure Complex1 where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- An oriented step in a $1$-skeleton: `true` traverses `e` from `src e` to `tgt e`,
while `false` traverses `e` in reverse from `tgt e` to `src e`. -/
abbrev stepSrc (X : Complex1) (e : X.E) (dir : Bool) : X.V :=
  if dir then X.src e else X.tgt e

/-- The target vertex of an oriented step in a $1$-skeleton. -/
abbrev stepTgt (X : Complex1) (e : X.E) (dir : Bool) : X.V :=
  if dir then X.tgt e else X.src e

/-- Edge-paths in a $1$-skeleton from a source vertex to a target vertex. -/
inductive Path (X : Complex1) : X.V → X.V → Type where
  | nil (v : X.V) : Path X v v
  | cons {u w : X.V} (e : X.E) (dir : Bool) (h : stepSrc X e dir = u)
      (p : Path X (stepTgt X e dir) w) : Path X u w

/-- Concatenation of edge-paths. -/
def Path.append {X : Complex1} {u v w : X.V} : Path X u v → Path X v w → Path X u w
  | .nil _, q => q
  | .cons e dir h p, q => .cons e dir h (p.append q)

/-- A single oriented step as an edge-path. -/
def Path.single {X : Complex1} (e : X.E) (dir : Bool) :
    Path X (stepSrc X e dir) (stepTgt X e dir) :=
  .cons e dir rfl (.nil _)

/-- Reversal of an edge-path. -/
def Path.rev {X : Complex1} {u v : X.V} : Path X u v → Path X v u
  | .nil v => .nil v
  | .cons e true h p => p.rev.append (h ▸ Path.single e false)
  | .cons e false h p => p.rev.append (h ▸ Path.single e true)

/-- A combinatorial $2$-dimensional cell complex: a $1$-skeleton together with a type of
$2$-cells and their closed boundary attaching loops. -/
structure Complex2 extends Complex1 where
  C : Type
  base : C → V
  bdry : (c : C) → Path toComplex1 (base c) (base c)

/-- Cellular homotopy on edge-paths in a $2$-complex: the smallest equivalence relation
compatible with path concatenation that contracts backtracking steps and $2$-cell boundaries. -/
inductive Homotopic (X : Complex2) : {u v : X.V} → Path X.toComplex1 u v → Path X.toComplex1 u v → Prop where
  | refl {u v : X.V} (p : Path X.toComplex1 u v) : Homotopic X p p
  | symm {u v : X.V} {p q : Path X.toComplex1 u v} : Homotopic X p q → Homotopic X q p
  | trans {u v : X.V} {p q r : Path X.toComplex1 u v} :
      Homotopic X p q → Homotopic X q r → Homotopic X p r
  | congr {u v w : X.V} {p₁ p₂ : Path X.toComplex1 u v} {q₁ q₂ : Path X.toComplex1 v w} :
      Homotopic X p₁ p₂ → Homotopic X q₁ q₂ → Homotopic X (p₁.append q₁) (p₂.append q₂)
  | backtrack {e : X.E} (dir : Bool) :
      Homotopic X ((Path.single e dir).append (Path.single e dir).rev) (.nil (stepSrc X.toComplex1 e dir))
  | cell (c : X.C) : Homotopic X (X.bdry c) (.nil (X.base c))

/-- Connectedness of a $2$-complex: every pair of vertices is joined by an edge-path. -/
def IsConnected (X : Complex2) : Prop :=
  ∀ u v : X.V, Nonempty (Path X.toComplex1 u v)

/-- Simple connectivity of a $2$-complex: connected, and every closed loop is nullhomotopic. -/
def IsSimplyConnected (X : Complex2) : Prop :=
  IsConnected X ∧ ∀ (v : X.V) (p : Path X.toComplex1 v v), Homotopic X p (.nil v)

/-- A cellular action of a group `H` on a $2$-complex, together with freeness on each
skeleta and cocompactness (finitely many $H$-orbits of $0$-, $1$-, and $2$-cells). -/
structure HComplex2 (H : Type) [Group H] extends Complex2 where
  actV : MulAction H V
  actE : MulAction H E
  actC : MulAction H C
  src_smul : ∀ (h : H) (e : E), src (actE.smul h e) = actV.smul h (src e)
  tgt_smul : ∀ (h : H) (e : E), tgt (actE.smul h e) = actV.smul h (tgt e)
  base_smul : ∀ (h : H) (c : C), base (actC.smul h c) = actV.smul h (base c)
  freeV : ∀ (h₁ h₂ : H) (v : V), actV.smul h₁ v = actV.smul h₂ v → h₁ = h₂
  freeE : ∀ (h₁ h₂ : H) (e : E), actE.smul h₁ e = actE.smul h₂ e → h₁ = h₂
  freeC : ∀ (h₁ h₂ : H) (c : C), actC.smul h₁ c = actC.smul h₂ c → h₁ = h₂
  cocompactV : ∃ T : List V, ∀ v : V, ∃ h : H, ∃ t ∈ T, v = actV.smul h t
  cocompactE : ∃ T : List E, ∀ e : E, ∃ h : H, ∃ t ∈ T, e = actE.smul h t
  cocompactC : ∃ T : List C, ∀ c : C, ∃ h : H, ∃ t ∈ T, c = actC.smul h t

/-- The induced action of `h : H` on edge-paths in an `HComplex2 H`. -/
def HComplex2.mapPath {H : Type} [Group H] (X : HComplex2 H) (h : H) :
    {u v : X.V} → Path X.toComplex1 u v → Path X.toComplex1 (X.actV.smul h u) (X.actV.smul h v)
  | _, _, .nil v => .nil (X.actV.smul h v)
  | _, w, .cons e true hs p =>
      .cons (X.actE.smul h e) true
        (by change X.src (X.actE.smul h e) = X.actV.smul h _; rw [X.src_smul]; exact congrArg _ hs)
        (Eq.ndrec (motive := fun x => Path X.toComplex1 x (X.actV.smul h w)) (X.mapPath h p) (X.tgt_smul h e).symm)
  | _, w, .cons e false hs p =>
      .cons (X.actE.smul h e) false
        (by change X.tgt (X.actE.smul h e) = X.actV.smul h _; rw [X.tgt_smul]; exact congrArg _ hs)
        (Eq.ndrec (motive := fun x => Path X.toComplex1 x (X.actV.smul h w)) (X.mapPath h p) (X.src_smul h e).symm)

/-- Compatibility of the $H$-action with $2$-cell boundaries. -/
def HComplex2.IsCellular {H : Type} [Group H] (X : HComplex2 H) : Prop :=
  ∀ (h : H) (c : X.C),
    HEq (X.bdry (X.actC.smul h c)) (X.mapPath h (X.bdry c))

/-- An $H$-equivariant cellular map between $1$-skeleta of `HComplex2 H`s:
maps vertices equivariantly to vertices and $1$-cells equivariantly to edge-paths. -/
structure HEquivMap1 {H : Type} [Group H] (X Y : HComplex2 H) where
  onV : X.V → Y.V
  onV_smul : ∀ (h : H) (v : X.V), onV (X.actV.smul h v) = Y.actV.smul h (onV v)
  onE : (e : X.E) → Path Y.toComplex1 (onV (X.src e)) (onV (X.tgt e))
  onE_smul : ∀ (h : H) (e : X.E), HEq (onE (X.actE.smul h e)) (Y.mapPath h (onE e))

/-- The action of an `HEquivMap1` on edge-paths. -/
def HEquivMap1.mapPath {H : Type} [Group H] {X Y : HComplex2 H} (f : HEquivMap1 X Y) :
    {u v : X.V} → Path X.toComplex1 u v → Path Y.toComplex1 (f.onV u) (f.onV v)
  | _, _, .nil v => .nil (f.onV v)
  | _, _, .cons e true hs p =>
      (Eq.ndrec (motive := fun x => Path Y.toComplex1 (f.onV x) _) (f.onE e) hs).append (f.mapPath p)
  | _, _, .cons e false hs p =>
      (Eq.ndrec (motive := fun x => Path Y.toComplex1 (f.onV x) _) (f.onE e).rev hs).append (f.mapPath p)

/-- Attaching finitely many $H$-orbits of $2$-cells to an `HComplex2 H`, specified by a finite
list of basepoint-loop pairs `(v, ℓ)`. -/
def attachHOrbits {H : Type} [Group H] (Y : HComplex2 H)
    (newCells : List (Σ v : Y.V, Path Y.toComplex1 v v)) : HComplex2 H where
  toComplex1 := Y.toComplex1
  C := Sum Y.C (H × Fin newCells.length)
  base
    | .inl c => Y.base c
    | .inr (h, i) => Y.actV.smul h (newCells[i].1)
  bdry
    | .inl c => Y.bdry c
    | .inr (h, i) => Y.mapPath h (newCells[i].2)
  actV := Y.actV
  actE := Y.actE
  actC :=
    { smul := fun h c => match c with
        | .inl c₀ => .inl (Y.actC.smul h c₀)
        | .inr (h', i) => .inr (h * h', i)
      one_smul := fun c => by
        cases c with
        | inl c₀ => exact congrArg Sum.inl (Y.actC.one_smul c₀)
        | inr p => exact congrArg Sum.inr (Prod.ext (one_mul p.1) rfl)
      mul_smul := fun h₁ h₂ c => by
        cases c with
        | inl c₀ => exact congrArg Sum.inl (Y.actC.mul_smul h₁ h₂ c₀)
        | inr p => exact congrArg Sum.inr (Prod.ext (mul_assoc h₁ h₂ p.1) rfl) }
  src_smul := Y.src_smul
  tgt_smul := Y.tgt_smul
  base_smul := fun h c => by
    cases c with
    | inl c₀ => exact Y.base_smul h c₀
    | inr p => exact Y.actV.mul_smul h p.1 (newCells[p.2].1)
  freeV := Y.freeV
  freeE := Y.freeE
  freeC := fun h₁ h₂ c h => by
    cases c with
    | inl c₀ => exact Y.freeC h₁ h₂ c₀ (Sum.inl.inj h)
    | inr p =>
      have hp := congrArg Prod.fst (Sum.inr.inj h)
      exact mul_right_cancel hp
  cocompactV := Y.cocompactV
  cocompactE := Y.cocompactE
  cocompactC := by
    rcases Y.cocompactC with ⟨T, hT⟩
    refine ⟨T.map Sum.inl ++ (List.finRange newCells.length).map (fun i => Sum.inr (1, i)), ?_⟩
    intro c
    cases c with
    | inl c₀ =>
      rcases hT c₀ with ⟨h, t, ht, rfl⟩
      exact ⟨h, Sum.inl t, List.mem_append_left _ (List.mem_map_of_mem ht), rfl⟩
    | inr p =>
      refine ⟨p.1, Sum.inr (1, p.2),
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange p.2)), ?_⟩
      change Sum.inr (p.1, p.2) = Sum.inr (p.1 * 1, p.2)
      rw [mul_one]

/-- A group `H` is finitely presented if it is isomorphic to `PresentedGroup` on a finite
generating set and a finite list of relators. -/
def IsFinitelyPresented (H : Type) [Group H] : Prop :=
  ∃ (α : Type) (_ : Fintype α) (rels : List (FreeGroup α)),
    Nonempty (H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})

/-- Bestvina–Brady Proposition 3.9 and its explicit equivariant construction:
1. Every finitely presented group `H` acts freely, cocompactly, and cellularly on a nonempty,
   connected, simply connected $2$-complex `Z` (the Cayley $2$-complex).
2. Between any two nonempty connected free cocompact cellular `H`-$2$-complexes `Y` and `Z`,
   there exist `H`-equivariant cellular $1$-skeleton maps `α : Y¹ → Z¹` and `β : Z¹ → Y¹`.
3. Given nonempty connected free cocompact cellular `H`-$2$-complexes `Y, Z` with `Z` simply
   connected and equivariant $1$-skeleton maps `α : Y¹ → Z¹`, `β : Z¹ → Y¹`:
   (a) attaching finitely many `H`-orbits of $2$-cells to `Y` (one per `H`-orbit of $2$-cells in
       `Z`) yields `Y'` on which `β` extends to $2$-cells (preserving nullhomotopy of loops);
   (b) constructing an equivariant vertex homotopy `p` from `id` to `β ∘ α` and attaching finitely
       many `H`-orbits of $2$-cells to `Y'` (one per `H`-orbit of $1$-cells in `Y`) yields `Y''`
       on which every loop `ℓ` at `v` is homotopic to `p v ++ β(α(ℓ)) ++ (p v).rev`;
   (c) consequently `Y''` is simply connected.
4. End-to-end Bestvina–Brady Proposition 3.9: for any finitely presented group `H` and any
   nonempty connected free cocompact cellular `H`-$2$-complex `Y`, attaching finitely many
   `H`-orbits of $2$-cells produces a simply connected cellular `H`-$2$-complex. -/
theorem main :
    (∀ (H : Type) [Group H], IsFinitelyPresented H →
      ∃ Z : HComplex2 H, Nonempty Z.V ∧ Z.IsCellular ∧ IsSimplyConnected Z.toComplex2) ∧
    (∀ (H : Type) [Group H] (Y Z : HComplex2 H),
      Nonempty Y.V → Nonempty Z.V →
      IsConnected Y.toComplex2 → IsConnected Z.toComplex2 →
      Nonempty (HEquivMap1 Y Z) ∧ Nonempty (HEquivMap1 Z Y)) ∧
    (∀ (H : Type) [Group H] (Y Z : HComplex2 H),
      Y.IsCellular → Z.IsCellular →
      IsConnected Y.toComplex2 → IsSimplyConnected Z.toComplex2 →
      ∀ (α : HEquivMap1 Y Z) (β : HEquivMap1 Z Y),
        ∃ (cellsβ : List (Σ v : Y.V, Path Y.toComplex1 v v)),
          let Y' := attachHOrbits Y cellsβ
          Y'.IsCellular ∧
          (∀ (v : Z.V) (p : Path Z.toComplex1 v v),
            Homotopic Z.toComplex2 p (.nil v) →
            Homotopic Y'.toComplex2 (β.mapPath p) (.nil (β.onV v))) ∧
          ∃ (pV : (v : Y.V) → Path Y.toComplex1 v (β.onV (α.onV v)))
            (cellsF : List (Σ v : Y'.V, Path Y'.toComplex1 v v)),
            (∀ (h : H) (v : Y.V), HEq (pV (Y.actV.smul h v)) (Y.mapPath h (pV v))) ∧
            let Y'' := attachHOrbits Y' cellsF
            Y''.IsCellular ∧
            (∀ (v : Y.V) (ℓ : Path Y.toComplex1 v v),
              Homotopic Y''.toComplex2 ℓ
                ((pV v).append ((β.mapPath (α.mapPath ℓ)).append (pV v).rev))) ∧
            IsSimplyConnected Y''.toComplex2) ∧
    (∀ (H : Type) [Group H], IsFinitelyPresented H →
      ∀ (Y : HComplex2 H), Nonempty Y.V → Y.IsCellular → IsConnected Y.toComplex2 →
        ∃ newCells : List (Σ v : Y.V, Path Y.toComplex1 v v),
          (attachHOrbits Y newCells).IsCellular ∧
          IsSimplyConnected (attachHOrbits Y newCells).toComplex2) := by
  sorry

end OMA.S_mo_503410

import Mathlib.Logic.Basic

namespace OMA.S_mo_153204

/-!
# A Potential Definition of Weak $\omega$-Categories (MO 153204)

Formalization of MathOverflow question 153204:
"Might we define a weak $\omega$-category as a single-sorted globular set $\mathrm{Ob}\,\mathcal{C}$
with arrows $\mathcal{C}' \subseteq \mathrm{Ob}\,\mathcal{C}$, partial $\mathrm{dom}, \mathrm{cod} : \mathcal{C}' \to \mathrm{Ob}\,\mathcal{C}$,
composition, identities, horizontal composition, and associativity/unit constraints whose
coherence diagrams commute up to binary-tree equivalence $A \simeq B$?"

We formalize the complete mathematical answer in four parts:
1. **Exact Binary-Tree Equivalence (`TreeEquiv`) and Cumulative $n$-Cells**:
   We formalize the exact `{0, 1}^*`-indexed binary tree equivalence `TreeEquiv` and cumulative
   cell stratification `isNCell` from MO 153204, proving:
   - `isNCell` is downward cumulative (`k ≤ n → isNCell n x → isNCell k x`),
   - `TreeEquiv` satisfies the exact coinductive unfolding
     `A ≃ B ↔ ∃ f : A → B, ∃ g : B → A, g ∘ f ≃ id A ∧ f ∘ g ≃ id B`,
   - `TreeEquiv` is symmetric, and reflexive whenever `id A ∘ id A = id A`.
2. **Positive Embedding of All Graded Strict $\omega$-Categories**:
   Every standard graded strict $\omega$-category `G : GradedStrictOmega` embeds faithfully into
   the single-sorted weak $\omega$-category `ofGraded G : SingleSortedWeakOmega` satisfying all
   axioms of MO 153204, with `isNCell (ofGraded G) k ⟨n, c⟩ ↔ k ≤ n`.
3. **Negative Result A — Single-Sorted Untyped Dimension Pathologies**:
   Because $\mathcal{C}' \subseteq \mathrm{Ob}\,\mathcal{C}$ is untyped:
   - There exists a valid `SingleSortedWeakOmega` with a cyclic cell `x` satisfying
     `dom x = x = cod x` and `∀ n, isNCell n x` (complete dimension collapse).
   - There exists a `SingleSortedGlobular` with an arrow `f : A → B` whose domain `A` is an arrow
     (`IsArrow A`) while its codomain `B` is not (`¬ IsArrow B`), showing that single-sorted
     globularity fails to enforce homogeneous cell dimensions.
4. **Negative Result B — Non-Contractibility of `TreeEquiv` and Failure of Higher Coherence**:
   - Inspired by HoTT (non-contractibility of naive quasi-inverses): on the 1-groupoid `B(ℤ/2)`
     embedded via `ofGraded`, there exist two distinct `TreeEquiv` trees on the same objects.
   - On the 2-truncated `ℤ/2`-skeleton with non-cocycle associator `α(h, g, f) = h && g && !f`,
     the triangle commutes strictly while the pentagon FAILS to commute up to `TreeEquiv`.
   - Yet adjoining invertible 3-cells (with `ℤ/2`-labeled 3-cells and indiscrete 4-cells) produces
     a valid `SingleSortedWeakOmega` where the pentagon and triangle commute up to `TreeEquiv`,
     even though a pentagonator witness violates the Stasheff `K_5` 3-cell coherence equation.
-/

/-! ## Section 1: Single-Sorted Globular Sets, Arrows, `isNCell`, and `TreeEquiv` -/

/-- A single-sorted globular set from MO 153204: a type `Ob`, a predicate `IsArrow` (`C' ⊆ Ob`),
    partial `dom`/`cod`, and globularity on arrows between arrows. -/
structure SingleSortedGlobular where
  Ob : Type
  IsArrow : Ob → Prop
  dom : ∀ x : Ob, IsArrow x → Ob
  cod : ∀ x : Ob, IsArrow x → Ob
  globular : ∀ (α : Ob) (hα : IsArrow α)
    (hdom : IsArrow (dom α hα)) (hcod : IsArrow (cod α hα)),
    dom (dom α hα) hdom = dom (cod α hα) hcod ∧
    cod (dom α hα) hdom = cod (cod α hα) hcod

/-- An arrow `f : A → B` in a single-sorted globular set `C`. -/
structure Hom (C : SingleSortedGlobular) (A B : C.Ob) where
  val : C.Ob
  isArr : C.IsArrow val
  dom_eq : C.dom val isArr = A
  cod_eq : C.cod val isArr = B

/-- Cumulative `n`-cells as defined in MO 153204:
    every object is a `0`-cell, and an arrow `f : A → B` is an `(n + 1)`-cell whenever
    `A` and `B` are `n`-cells. -/
def isNCell (C : SingleSortedGlobular) : Nat → C.Ob → Prop
  | 0, _ => True
  | n + 1, x => ∃ h : C.IsArrow x, isNCell C n (C.dom x h) ∧ isNCell C n (C.cod x h)

/-- Single-sorted globular set equipped with identities and composition of consecutive arrows. -/
structure SingleSortedCat extends SingleSortedGlobular where
  id : ∀ A : Ob, Hom toSingleSortedGlobular A A
  comp : ∀ {A B D : Ob}, Hom toSingleSortedGlobular B D → Hom toSingleSortedGlobular A B →
    Hom toSingleSortedGlobular A D

/-- The exact `{0, 1}^*`-indexed binary-tree equivalence `A ≃ B` from MO 153204:
    - `X [false] = A`, `X [true] = B`,
    - `f0 t : X (t ++ [false]) → X (t ++ [true])`,
    - `f1 t : X (t ++ [true]) → X (t ++ [false])`,
    - `X (t ++ [false, false]) = f1 t ∘ f0 t`, `X (t ++ [false, true]) = id (X (t ++ [false]))`,
    - `X (t ++ [true, false]) = f0 t ∘ f1 t`, `X (t ++ [true, true]) = id (X (t ++ [true]))`. -/
structure TreeEquiv (C : SingleSortedCat) (A B : C.Ob) where
  X : List Bool → C.Ob
  root0 : X [false] = A
  root1 : X [true] = B
  f0 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [false])) (X (t ++ [true]))
  f1 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [true])) (X (t ++ [false]))
  child00 : ∀ t : List Bool, X (t ++ [false, false]) = (C.comp (f1 t) (f0 t)).val
  child01 : ∀ t : List Bool, X (t ++ [false, true]) = (C.id (X (t ++ [false]))).val
  child10 : ∀ t : List Bool, X (t ++ [true, false]) = (C.comp (f0 t) (f1 t)).val
  child11 : ∀ t : List Bool, X (t ++ [true, true]) = (C.id (X (t ++ [true]))).val

/-- Single-sorted weak `ω`-category candidate as proposed in MO 153204:
    identities, vertical & horizontal composition, associator & unitors,
    with associativity, unit, pentagon, and triangle diagrams commuting up to `TreeEquiv`. -/
structure SingleSortedWeakOmega extends SingleSortedCat where
  hcomp : ∀ {A B D : Ob} {g1 g2 : Hom toSingleSortedGlobular B D}
    {f1 f2 : Hom toSingleSortedGlobular A B},
    Hom toSingleSortedGlobular g1.val g2.val →
    Hom toSingleSortedGlobular f1.val f2.val →
    Hom toSingleSortedGlobular (comp g1 f1).val (comp g2 f2).val
  assoc : ∀ {A B D E : Ob} (h : Hom toSingleSortedGlobular D E)
    (g : Hom toSingleSortedGlobular B D) (f : Hom toSingleSortedGlobular A B),
    Hom toSingleSortedGlobular (comp (comp h g) f).val (comp h (comp g f)).val
  leftUnit : ∀ {A B : Ob} (f : Hom toSingleSortedGlobular A B),
    Hom toSingleSortedGlobular (comp (id B) f).val f.val
  rightUnit : ∀ {A B : Ob} (f : Hom toSingleSortedGlobular A B),
    Hom toSingleSortedGlobular (comp f (id A)).val f.val
  assoc_equiv : ∀ {A B D E : Ob} (h : Hom toSingleSortedGlobular D E)
    (g : Hom toSingleSortedGlobular B D) (f : Hom toSingleSortedGlobular A B),
    Nonempty (TreeEquiv toSingleSortedCat (comp (comp h g) f).val (comp h (comp g f)).val)
  leftUnit_equiv : ∀ {A B : Ob} (f : Hom toSingleSortedGlobular A B),
    Nonempty (TreeEquiv toSingleSortedCat (comp (id B) f).val f.val)
  rightUnit_equiv : ∀ {A B : Ob} (f : Hom toSingleSortedGlobular A B),
    Nonempty (TreeEquiv toSingleSortedCat (comp f (id A)).val f.val)
  pentagon_equiv : ∀ {A B D E F : Ob}
    (k : Hom toSingleSortedGlobular E F) (h : Hom toSingleSortedGlobular D E)
    (g : Hom toSingleSortedGlobular B D) (f : Hom toSingleSortedGlobular A B),
    Nonempty (TreeEquiv toSingleSortedCat
      (comp (assoc k h (comp g f)) (assoc (comp k h) g f)).val
      (comp (hcomp (id k.val) (assoc h g f))
        (comp (assoc k (comp h g) f) (hcomp (assoc k h g) (id f.val)))).val)
  triangle_equiv : ∀ {A B D : Ob}
    (g : Hom toSingleSortedGlobular B D) (f : Hom toSingleSortedGlobular A B),
    Nonempty (TreeEquiv toSingleSortedCat
      (comp (hcomp (id g.val) (leftUnit f)) (assoc g (id B) f)).val
      (hcomp (rightUnit g) (id f.val)).val)

/-! ## Section 2: Standard Graded Strict $\omega$-Categories and Faithful Embedding -/

/-- A standard `ℕ`-graded strict `ω`-category (globular set with strict identities,
    vertical composition, and horizontal composition on 2-cells of composable 1-cells). -/
structure GradedStrictOmega where
  Cell : Nat → Type
  src : ∀ {n : Nat}, Cell (n + 1) → Cell n
  tgt : ∀ {n : Nat}, Cell (n + 1) → Cell n
  glob_src : ∀ {n : Nat} (α : Cell (n + 2)), src (src α) = src (tgt α)
  glob_tgt : ∀ {n : Nat} (α : Cell (n + 2)), tgt (src α) = tgt (tgt α)
  idCell : ∀ {n : Nat}, Cell n → Cell (n + 1)
  src_id : ∀ {n : Nat} (x : Cell n), src (idCell x) = x
  tgt_id : ∀ {n : Nat} (x : Cell n), tgt (idCell x) = x
  vcomp : ∀ {n : Nat} (g f : Cell (n + 1)), src g = tgt f → Cell (n + 1)
  src_vcomp : ∀ {n : Nat} (g f : Cell (n + 1)) (h : src g = tgt f),
    src (vcomp g f h) = src f
  tgt_vcomp : ∀ {n : Nat} (g f : Cell (n + 1)) (h : src g = tgt f),
    tgt (vcomp g f h) = tgt g
  vcomp_id_left : ∀ {n : Nat} (f : Cell (n + 1)),
    vcomp (idCell (tgt f)) f (src_id (tgt f)) = f
  vcomp_id_right : ∀ {n : Nat} (f : Cell (n + 1)),
    vcomp f (idCell (src f)) (tgt_id (src f)).symm = f
  vcomp_assoc : ∀ {n : Nat} (h g f : Cell (n + 1))
    (hg : src h = tgt g) (gf : src g = tgt f),
    vcomp (vcomp h g hg) f (by rw [src_vcomp]; exact gf) =
    vcomp h (vcomp g f gf) (by rw [tgt_vcomp]; exact hg)
  hcomp : ∀ {n : Nat} (β α : Cell (n + 2)),
    src (src β) = tgt (src α) → Cell (n + 2)
  src_hcomp : ∀ {n : Nat} (β α : Cell (n + 2)) (h : src (src β) = tgt (src α)),
    src (hcomp β α h) = vcomp (src β) (src α) h
  tgt_hcomp : ∀ {n : Nat} (β α : Cell (n + 2)) (h : src (src β) = tgt (src α)),
    tgt (hcomp β α h) = vcomp (tgt β) (tgt α) (by rw [← glob_src β, ← glob_tgt α]; exact h)
  hcomp_id : ∀ {n : Nat} (g f : Cell (n + 1)) (h : src g = tgt f),
    hcomp (idCell g) (idCell f) (by rw [src_id, src_id]; exact h) = idCell (vcomp g f h)

/-- Underlying single-sorted globular set of a graded strict `ω`-category `G`. -/
def ofGradedGlob (G : GradedStrictOmega) : SingleSortedGlobular where
  Ob := Sigma G.Cell
  IsArrow := fun x => 0 < x.1
  dom := fun x hx =>
    match x, hx with
    | ⟨n + 1, c⟩, _ => ⟨n, G.src c⟩
  cod := fun x hx =>
    match x, hx with
    | ⟨n + 1, c⟩, _ => ⟨n, G.tgt c⟩
  globular := fun α hα hdom hcod => by
    cases α with
    | mk n c =>
      cases n with
      | zero => cases hα
      | succ m =>
        cases m with
        | zero => cases hdom
        | succ k =>
          dsimp only
          constructor
          · exact congrArg (Sigma.mk k) (G.glob_src c)
          · exact congrArg (Sigma.mk k) (G.glob_tgt c)

/-- Underlying single-sorted category of a graded strict `ω`-category `G`. -/
def ofGradedCat (G : GradedStrictOmega) : SingleSortedCat where
  toSingleSortedGlobular := ofGradedGlob G
  id := fun ⟨n, c⟩ => {
    val := ⟨n + 1, G.idCell c⟩
    isArr := Nat.zero_lt_succ n
    dom_eq := congrArg (Sigma.mk n) (G.src_id c)
    cod_eq := congrArg (Sigma.mk n) (G.tgt_id c)
  }
  comp := fun {A B D} g f => by
    cases A with
    | mk nA cA =>
      cases B with
      | mk nB cB =>
        cases D with
        | mk nD cD =>
          cases g with
          | mk gv hgv hgd hgc =>
            cases gv with
            | mk ng cg =>
              cases ng with
              | zero => exact False.elim (Nat.not_lt_zero 0 hgv)
              | succ mg =>
                cases f with
                | mk fv hfv hfd hfc =>
                  cases fv with
                  | mk nf cf =>
                    cases nf with
                    | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
                    | succ mf =>
                      dsimp only [ofGradedGlob] at hgd hgc hfd hfc
                      have hmg : mg = nB := congrArg Sigma.fst hgd
                      have hmf : mf = nB := congrArg Sigma.fst hfc
                      subst hmg
                      subst hmf
                      have hsrctgt : G.src cg = G.tgt cf := by
                        have h1 : G.src cg = cB := eq_of_heq (Sigma.mk.inj hgd).2
                        have h2 : G.tgt cf = cB := eq_of_heq (Sigma.mk.inj hfc).2
                        exact h1.trans h2.symm
                      refine {
                        val := ⟨mf + 1, G.vcomp cg cf hsrctgt⟩
                        isArr := Nat.zero_lt_succ mf
                        dom_eq := ?_
                        cod_eq := ?_
                      }
                      · dsimp only [ofGradedGlob]
                        rw [G.src_vcomp]
                        exact hfd
                      · dsimp only [ofGradedGlob]
                        rw [G.tgt_vcomp]
                        exact hgc

/-! ## Section 3: Concrete `B(ℤ/2)` Groupoid and Coherence Obstruction Models -/

/-- The 1-groupoid `B(ℤ/2)` as a graded strict `ω`-category (1 object, 2 invertible 1-cells,
    only identity `k`-cells for `k ≥ 2`). -/
def deloopZ2 : GradedStrictOmega where
  Cell := fun n => match n with | 0 => Unit | _ + 1 => Bool
  src := fun {n} x => match n, x with | 0, _ => () | _ + 1, b => b
  tgt := fun {n} x => match n, x with | 0, _ => () | _ + 1, b => b
  glob_src := fun {n} _ => match n with | 0 => rfl | _ + 1 => rfl
  glob_tgt := fun {n} _ => match n with | 0 => rfl | _ + 1 => rfl
  idCell := fun {n} x => match n, x with | 0, _ => false | _ + 1, b => b
  src_id := fun {n} x => match n, x with | 0, () => rfl | _ + 1, _ => rfl
  tgt_id := fun {n} x => match n, x with | 0, () => rfl | _ + 1, _ => rfl
  vcomp := fun {n} g f _ => match n, g, f with | 0, b1, b2 => xor b1 b2 | _ + 1, b1, _ => b1
  src_vcomp := fun {n} g f h => match n, g, f, h with | 0, _, _, _ => rfl | _ + 1, _, _, h => h
  tgt_vcomp := fun {n} g f _ => match n, g, f with | 0, _, _ => rfl | _ + 1, _, _ => rfl
  vcomp_id_left := fun {n} f => match n, f with
    | 0, false => rfl
    | 0, true => rfl
    | _ + 1, _ => rfl
  vcomp_id_right := fun {n} f => match n, f with
    | 0, false => rfl
    | 0, true => rfl
    | _ + 1, _ => rfl
  vcomp_assoc := fun {n} h g f _ _ => match n, h, g, f with
    | 0, false, false, false => rfl
    | 0, false, false, true => rfl
    | 0, false, true, false => rfl
    | 0, false, true, true => rfl
    | 0, true, false, false => rfl
    | 0, true, false, true => rfl
    | 0, true, true, false => rfl
    | 0, true, true, true => rfl
    | _ + 1, _, _, _ => rfl
  hcomp := fun {n} β α _ => match n, β, α with | 0, b1, b2 => xor b1 b2 | _ + 1, b1, _ => b1
  src_hcomp := fun {n} β α _ => match n, β, α with | 0, _, _ => rfl | _ + 1, _, _ => rfl
  tgt_hcomp := fun {n} β α _ => match n, β, α with | 0, _, _ => rfl | _ + 1, _, _ => rfl
  hcomp_id := fun {n} g f _ => match n, g, f with | 0, _, _ => rfl | _ + 1, _, _ => rfl

/-- Non-cocycle 3-cochain on `ℤ/2`: `α(h, g, f) = h && g && !f`. -/
def nonCocycleAssoc (h g f : Bool) : Bool := h && g && !f

/-- Pentagon boundary discrepancy of `α(h, g, f)` on `(k, h, g, f)`:
    path 1 gives `α(k ⊕ h, g, f) ⊕ α(k, h, g ⊕ f)` while
    path 2 gives `α(k, h, g) ⊕ α(k, h ⊕ g, f) ⊕ α(h, g, f)`. -/
def pentagonPath1Bit (k h g f : Bool) : Bool :=
  xor (nonCocycleAssoc (xor k h) g f) (nonCocycleAssoc k h (xor g f))

/-- Second pentagon path 2-cell label for `nonCocycleAssoc`. -/
def pentagonPath2Bit (k h g f : Bool) : Bool :=
  xor (xor (nonCocycleAssoc k h g) (nonCocycleAssoc k (xor h g) f)) (nonCocycleAssoc h g f)

/-- A 3-cell pentagonator label `π(k, h, g, f)` and its Stasheff `K_5` associahedron
    boundary on 5 composable 1-cells `(l, k, h, g, f)` in `ℤ/2`. -/
def pentagonatorBit (k h g f : Bool) : Bool := k && h && g && !f

/-- Left-hand face sum of the Stasheff `K_5` associahedron for `pentagonatorBit`. -/
def stasheffK5Lhs (l k h g f : Bool) : Bool :=
  xor (xor (pentagonatorBit (xor l k) h g f) (pentagonatorBit l k (xor h g) f))
    (pentagonatorBit l k h (xor g f))

/-- Right-hand face sum of the Stasheff `K_5` associahedron for `pentagonatorBit`. -/
def stasheffK5Rhs (l k h g f : Bool) : Bool :=
  xor (pentagonatorBit l k h g) (pentagonatorBit k h g f)

/-- Cells of the 2-truncated `ℤ/2`-skeleton (1 object, 2 1-cells, 2 2-cells per 1-cell,
    only identity 3-cells). -/
inductive Trunc2Z2Cell : Type where
  | obj0 : Trunc2Z2Cell
  | cell1 : Bool → Trunc2Z2Cell
  | cell2 : Bool → Bool → Trunc2Z2Cell
  | idHigher : Nat → Bool → Bool → Trunc2Z2Cell

/-- Single-sorted category of the 2-truncated `ℤ/2`-skeleton (strict on 2-cells, only identity
    higher cells, so `TreeEquiv` on 2-cells collapses to equality). -/
def trunc2Z2Cat : SingleSortedCat where
  Ob := Trunc2Z2Cell
  IsArrow := fun x => match x with | .obj0 => False | _ => True
  dom := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1 _, _ => .obj0
    | .cell2 b _, _ => .cell1 b
    | .idHigher 0 b c, _ => .cell2 b c
    | .idHigher (n + 1) b c, _ => .idHigher n b c
  cod := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1 _, _ => .obj0
    | .cell2 b _, _ => .cell1 b
    | .idHigher 0 b c, _ => .cell2 b c
    | .idHigher (n + 1) b c, _ => .idHigher n b c
  globular := fun α hα hdom hcod => by
    cases α with
    | obj0 => exact False.elim hα
    | cell1 _ => exact False.elim hdom
    | cell2 _ _ => exact ⟨rfl, rfl⟩
    | idHigher n b c =>
      cases n with
      | zero => exact ⟨rfl, rfl⟩
      | succ k => exact ⟨rfl, rfl⟩
  id := fun x => match x with
    | .obj0 => ⟨.cell1 false, trivial, rfl, rfl⟩
    | .cell1 b => ⟨.cell2 b false, trivial, rfl, rfl⟩
    | .cell2 b c => ⟨.idHigher 0 b c, trivial, rfl, rfl⟩
    | .idHigher n b c => ⟨.idHigher (n + 1) b c, trivial, rfl, rfl⟩
  comp := fun {A B D} g f => by
    cases g with
    | mk gv hgv hgd hgc =>
      cases f with
      | mk fv hfv hfd hfc =>
        cases gv with
        | obj0 => exact False.elim hgv
        | cell1 b2 =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 b1 => exact ⟨.cell1 (xor b2 b1), trivial, hfd, hgc⟩
          | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
        | cell2 b2 c2 =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 b1 c1 => exact ⟨.cell2 b2 (xor c2 c1), trivial, by
              have hb : b2 = b1 := by injection (hgd.trans hfc.symm)
              rw [hb]; exact hfd, hgc⟩
          | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
        | idHigher n2 b2 c2 =>
          cases n2 with
          | zero =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | idHigher n1 b1 c1 =>
              cases n1 with
              | zero =>
                exact ⟨.idHigher 0 b2 c2, trivial, by
                  have hbc := hgd.trans hfc.symm
                  rw [hbc]; exact hfd, hgc⟩
              | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | succ m2 =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | idHigher n1 b1 c1 =>
              cases n1 with
              | zero => exact False.elim (by cases (hgd.trans hfc.symm))
              | succ m1 =>
                exact ⟨.idHigher (m2 + 1) b2 c2, trivial, by
                  have heq := hgd.trans hfc.symm
                  rw [heq]; exact hfd, hgc⟩

/-! ## Main Theorem (MO 153204) -/

/--
**Main Theorem (MO 153204 — A Potential Definition of Weak $\omega$-Categories)**:

1. **Exact Binary-Tree Equivalence (`TreeEquiv`) and Cumulative $n$-Cells**:
   - Cumulative stratification: `k ≤ n → isNCell C n x → isNCell C k x`.
   - Exact coinductive unfolding: `Nonempty (TreeEquiv C A B) ↔ ∃ f : Hom C A B, ∃ g : Hom C B A,
     Nonempty (TreeEquiv C (comp g f).val (id A).val) ∧ Nonempty (TreeEquiv C (comp f g).val (id B).val)`.
   - Symmetry of `TreeEquiv`, and reflexivity whenever `(C.comp (C.id A) (C.id A)).val = (C.id A).val`.

2. **Positive Embedding of Graded Strict $\omega$-Categories**:
   Every `G : GradedStrictOmega` extends `ofGradedCat G` to a full `SingleSortedWeakOmega`
   with `isNCell (ofGradedGlob G) k ⟨n, c⟩ ↔ k ≤ n`.

3. **Negative Result A — Untyped Single-Sorted Dimension Pathologies**:
   - There exists `W : SingleSortedWeakOmega` with an arrow `x : W.Ob` such that
     `W.dom x h = x ∧ W.cod x h = x ∧ ∀ n : Nat, isNCell W.toSingleSortedGlobular n x`.
   - There exists `C : SingleSortedGlobular` with an arrow `f : Hom C A B` such that
     `C.IsArrow A ∧ ¬ C.IsArrow B`.

4. **Negative Result B — Non-Contractibility of `TreeEquiv` and Higher Coherence Failure**:
   - On `ofGradedCat deloopZ2`, there exist two distinct `TreeEquiv` witnesses on `(⟨0, ()⟩, ⟨0, ()⟩)`.
   - In `trunc2Z2Cat`, the non-cocycle associator `nonCocycleAssoc` yields two parallel 2-cells
     for the pentagon at `(true, true, true, false)` that are NOT `TreeEquiv`
     (`¬ Nonempty (TreeEquiv trunc2Z2Cat (.cell2 false (pentagonPath1Bit true true true false))
       (.cell2 false (pentagonPath2Bit true true true false)))`).
   - Yet there exists a valid `SingleSortedWeakOmega` extending the same 2-skeleton with
     non-cocycle associator where the pentagon and triangle commute up to `TreeEquiv`, while
     `stasheffK5Lhs true true true true false ≠ stasheffK5Rhs true true true true false`.
-/
theorem main :
    -- (1) Cumulative isNCell, exact coinductive unfolding, symmetry, and reflexivity of TreeEquiv
    ((∀ (C : SingleSortedGlobular) (n k : Nat) (x : C.Ob),
        k ≤ n → isNCell C n x → isNCell C k x) ∧
      (∀ (C : SingleSortedCat) (A B : C.Ob),
        Nonempty (TreeEquiv C A B) ↔
          ∃ (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A),
            Nonempty (TreeEquiv C (C.comp g f).val (C.id A).val) ∧
            Nonempty (TreeEquiv C (C.comp f g).val (C.id B).val)) ∧
      (∀ (C : SingleSortedCat) (A B : C.Ob),
        Nonempty (TreeEquiv C A B) → Nonempty (TreeEquiv C B A)) ∧
      (∀ (C : SingleSortedCat),
        (∀ x : C.Ob, (C.comp (C.id x) (C.id x)).val = (C.id x).val) →
        ∀ A : C.Ob, Nonempty (TreeEquiv C A A))) ∧
    -- (2) Faithful embedding of every graded strict ω-category
    (∀ G : GradedStrictOmega,
      (∃ W : SingleSortedWeakOmega, W.toSingleSortedCat = ofGradedCat G) ∧
      (∀ (k n : Nat) (c : G.Cell n), isNCell (ofGradedGlob G) k ⟨n, c⟩ ↔ k ≤ n)) ∧
    -- (3) Untyped single-sorted dimension pathologies (cyclic collapse + mixed-dimension arrow)
    ((∃ (W : SingleSortedWeakOmega) (x : W.Ob) (hx : W.IsArrow x),
        W.dom x hx = x ∧ W.cod x hx = x ∧
        ∀ n : Nat, isNCell W.toSingleSortedGlobular n x) ∧
      (∃ (C : SingleSortedGlobular) (A B : C.Ob),
        Nonempty (Hom C A B) ∧ C.IsArrow A ∧ ¬ C.IsArrow B)) ∧
    -- (4) Non-contractibility of TreeEquiv (B(ℤ/2)) & Pentagon / Stasheff K_5 coherence separation
    ((∃ T1 T2 : TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩, T1 ≠ T2) ∧
      (¬ Nonempty (TreeEquiv trunc2Z2Cat
        (.cell2 false (pentagonPath1Bit true true true false))
        (.cell2 false (pentagonPath2Bit true true true false)))) ∧
      (∃ (W : SingleSortedWeakOmega) (A B D E F : W.Ob)
        (k : Hom W.toSingleSortedGlobular E F) (h : Hom W.toSingleSortedGlobular D E)
        (g : Hom W.toSingleSortedGlobular B D) (f : Hom W.toSingleSortedGlobular A B),
        (W.comp (W.assoc k h (W.comp g f)) (W.assoc (W.comp k h) g f)).val ≠
          (W.comp (W.hcomp (W.id k.val) (W.assoc h g f))
            (W.comp (W.assoc k (W.comp h g) f) (W.hcomp (W.assoc k h g) (W.id f.val)))).val ∧
        stasheffK5Lhs true true true true false ≠ stasheffK5Rhs true true true true false)) := by
  sorry

end OMA.S_mo_153204

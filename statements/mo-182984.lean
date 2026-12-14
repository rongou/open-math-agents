import Mathlib.Logic.Basic

/-!
# Formal Statement for MathOverflow 182984

What suffices to check completeness in an $n$-fold Segal space?
Source: https://mathoverflow.net/questions/182984

We model spaces as small groupoids (`Grpd`, i.e., homotopy 1-types) with homotopy
equivalences given by equivalences of groupoids (`IsGrpdEquiv`: full, faithful, and
essentially surjective functors) and homotopy fiber products given by iso-comma
groupoids (`isoComma`).

We formalize:
1. Simplicial groupoids (`SimpGrpd`), $n$-uple simplicial groupoids (`NSimpGrpd n`),
   the Segal condition (`IsSegal`), the homotopy category relation (`H1CompRel`),
   homotopy-invertible 1-simplices (`IsH1Inv`), and completeness (`IsComplete`).
2. $n$-uple Segal spaces (`IsNUpleSegal`), essential constancy (`IsEssConst`), and
   $n$-fold Segal spaces (`IsNFoldSegal`).
3. The four-part main theorem answering all questions of MathOverflow 182984:
   - (1) For every $n$-uple Segal space, completeness in all indices holds iff it holds
         whenever all fixed indices are $0$ or $1$.
   - (2) For every $n$-fold Segal space, completeness in all indices holds iff it holds
         on the $n$ canonical slices $X_{1,\dots,1,\bullet,0,\dots,0}$ ($m$ ones before
         $\bullet$ and $n-1-m$ zeros after $\bullet$).
   - (3) Minimality: for every $n$ and every $m \in \mathrm{Fin}\ n$, there exists an
         $n$-fold Segal space satisfying all $n - 1$ other canonical completeness
         conditions while failing the $m$-th one.
   - (4) Well-definedness of the homotopy category composition on `H1Hom X` for every
         Segal space $X$ (existence, uniqueness, associativity, and units).
-/

namespace OMA.S_mo_182984

/-! ## 1. Groupoids as 1-truncated Spaces -/

/-- A small groupoid, modeling a homotopy 1-type (space). -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- Transport an equality of objects to a morphism in a groupoid. -/
def Grpd.eqToHom {G : Grpd} {x y : G.Obj} (h : x = y) : G.Hom x y :=
  h ▸ G.id x

/-- A functor between small groupoids (map of spaces). -/
structure GrpdFunctor (G H : Grpd) where
  onObj : G.Obj → H.Obj
  onHom : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (onObj x) (onObj y)
  onId : ∀ x : G.Obj, onHom (G.id x) = H.id (onObj x)
  onComp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    onHom (G.comp g f) = H.comp (onHom g) (onHom f)

/-- Identity functor on a groupoid. -/
def GrpdFunctor.id (G : Grpd) : GrpdFunctor G G where
  onObj := fun x => x
  onHom := fun f => f
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- Composition of groupoid functors. -/
def GrpdFunctor.comp {G H K : Grpd} (F₂ : GrpdFunctor H K) (F₁ : GrpdFunctor G H) :
    GrpdFunctor G K where
  onObj := fun x => F₂.onObj (F₁.onObj x)
  onHom := fun f => F₂.onHom (F₁.onHom f)
  onId := fun x => by rw [F₁.onId, F₂.onId]
  onComp := fun g f => by rw [F₁.onComp, F₂.onComp]

/-- A functor of groupoids is an equivalence (homotopy equivalence of 1-types)
    iff it is faithful, full, and essentially surjective. -/
def IsGrpdEquiv {G H : Grpd} (F : GrpdFunctor G H) : Prop :=
  (∀ {x y : G.Obj} (u v : G.Hom x y), F.onHom u = F.onHom v → u = v) ∧
  (∀ {x y : G.Obj} (w : H.Hom (F.onObj x) (F.onObj y)), ∃ u : G.Hom x y, F.onHom u = w) ∧
  (∀ y : H.Obj, ∃ x : G.Obj, Nonempty (H.Hom (F.onObj x) y))

/-! ## 2. Homotopy Fiber Products (Iso-Comma Groupoids) -/

/-- Objects of the homotopy fiber product `A ×^h_C B`. -/
structure IsoCommaObj {A B C : Grpd} (u : GrpdFunctor A C) (v : GrpdFunctor B C) where
  a : A.Obj
  b : B.Obj
  γ : C.Hom (u.onObj a) (v.onObj b)

/-- Morphisms in the homotopy fiber product `A ×^h_C B`. -/
structure IsoCommaHom {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    (p q : IsoCommaObj u v) where
  α : A.Hom p.a q.a
  β : B.Hom p.b q.b
  comm : C.comp (v.onHom β) p.γ = C.comp q.γ (u.onHom α)

/-- The homotopy fiber product (iso-comma groupoid) of `u : A → C` and `v : B → C`. -/
def isoComma {A B C : Grpd} (u : GrpdFunctor A C) (v : GrpdFunctor B C) : Grpd where
  Obj := IsoCommaObj u v
  Hom := IsoCommaHom
  id := fun p =>
    { α := A.id p.a
      β := B.id p.b
      comm := by rw [v.onId, u.onId, C.id_comp, C.comp_id] }
  comp := fun {p q r} g f =>
    { α := A.comp g.α f.α
      β := B.comp g.β f.β
      comm := by
        rw [v.onComp, u.onComp, ← C.comp_assoc, f.comm, C.comp_assoc, g.comm, ← C.comp_assoc] }
  inv := fun {p q} f =>
    { α := A.inv f.α
      β := B.inv f.β
      comm := by
        have h1 : C.comp (v.onHom (B.inv f.β)) (v.onHom f.β) = C.id (v.onObj p.b) := by
          rw [← v.onComp, B.inv_comp, v.onId]
        have h2 : C.comp (u.onHom f.α) (u.onHom (A.inv f.α)) = C.id (u.onObj q.a) := by
          rw [← u.onComp, A.comp_inv, u.onId]
        calc C.comp (v.onHom (B.inv f.β)) q.γ
            = C.comp (v.onHom (B.inv f.β)) (C.comp q.γ (C.id (u.onObj q.a))) := by rw [C.comp_id]
          _ = C.comp (v.onHom (B.inv f.β)) (C.comp q.γ (C.comp (u.onHom f.α) (u.onHom (A.inv f.α)))) := by rw [h2]
          _ = C.comp (v.onHom (B.inv f.β)) (C.comp (C.comp q.γ (u.onHom f.α)) (u.onHom (A.inv f.α))) := by congr 1; rw [C.comp_assoc]
          _ = C.comp (v.onHom (B.inv f.β)) (C.comp (C.comp (v.onHom f.β) p.γ) (u.onHom (A.inv f.α))) := by rw [← f.comm]
          _ = C.comp (C.comp (v.onHom (B.inv f.β)) (C.comp (v.onHom f.β) p.γ)) (u.onHom (A.inv f.α)) := by rw [C.comp_assoc]
          _ = C.comp (C.comp (C.comp (v.onHom (B.inv f.β)) (v.onHom f.β)) p.γ) (u.onHom (A.inv f.α)) := by rw [C.comp_assoc]
          _ = C.comp p.γ (u.onHom (A.inv f.α)) := by rw [h1, C.id_comp] }
  id_comp := fun f => by cases f; dsimp only; congr 1; exact A.id_comp _; exact B.id_comp _
  comp_id := fun f => by cases f; dsimp only; congr 1; exact A.comp_id _; exact B.comp_id _
  comp_assoc := fun h g f => by
    cases h; cases g; cases f; dsimp only; congr 1; exact A.comp_assoc _ _ _; exact B.comp_assoc _ _ _
  inv_comp := fun f => by cases f; dsimp only; congr 1; exact A.inv_comp _; exact B.inv_comp _
  comp_inv := fun f => by cases f; dsimp only; congr 1; exact A.comp_inv _; exact B.comp_inv _

/-- Second projection from `isoComma u v` to `B`. -/
def isoCommaSnd {A B C : Grpd} (u : GrpdFunctor A C) (v : GrpdFunctor B C) :
    GrpdFunctor (isoComma u v) B where
  onObj := fun p => p.b
  onHom := fun f => f.β
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-! ## 3. Simplex Category `Δ`, Simplicial Groupoids, and `n`-uple Simplicial Groupoids -/

/-- Morphisms in the simplex category `Δ`: weakly order-preserving maps `[m] → [n]`. -/
structure MonoFin (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Δ`. -/
def MonoFin.id (n : Nat) : MonoFin n n where
  fn := fun i => i
  mono := fun h => h

/-- Composition in `Δ`. -/
def MonoFin.comp {k m n : Nat} (g : MonoFin m n) (f : MonoFin k m) : MonoFin k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun h => g.mono (f.mono h)

/-- Transport a morphism in `Δ` across equalities of its endpoints. -/
def MonoFin.cast {a b a' b' : Nat} (ha : a = a') (hb : b = b') (f : MonoFin a b) :
    MonoFin a' b' :=
  ha ▸ hb ▸ f

/-- Constant map `[k] → [0]` in `Δ`. -/
def MonoFin.constZero (k : Nat) : MonoFin k 0 where
  fn := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun _ => Nat.le_refl 0

/-- Constant vertex inclusion `[0] → [n]` selecting vertex `v`. -/
def MonoFin.vertex {n : Nat} (v : Fin (n + 1)) : MonoFin 0 n where
  fn := fun _ => v
  mono := fun _ => Nat.le_refl v.val

/-- Initial segment inclusion `[k] → [k + 1]` sending `i ↦ i` (i.e. `d_{k+1}`). -/
def MonoFin.initSeg (k : Nat) : MonoFin k (k + 1) where
  fn := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  mono := fun h => h

/-- Last edge inclusion `[1] → [k + 1]` sending `0 ↦ k`, `1 ↦ k + 1`. -/
def MonoFin.lastEdge (k : Nat) : MonoFin 1 (k + 1) where
  fn := fun i =>
    if i.val = 0 then ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
    else ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · exfalso; omega
    · simp [hi, hj]

/-- Standard coface maps `[0] → [1]` (`δ⁰ : 0 ↦ 1` and `δ¹ : 0 ↦ 0`). -/
def MonoFin.δ0_1 : MonoFin 0 1 := MonoFin.vertex ⟨1, by omega⟩
def MonoFin.δ1_1 : MonoFin 0 1 := MonoFin.vertex ⟨0, by omega⟩

/-- Standard coface maps `[1] → [2]`. -/
def MonoFin.δ0_2 : MonoFin 1 2 := MonoFin.lastEdge 1
def MonoFin.δ2_2 : MonoFin 1 2 := MonoFin.initSeg 1
def MonoFin.δ1_2 : MonoFin 1 2 where
  fn := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · exfalso; omega
    · simp [hi, hj]

/-- A simplicial groupoid (functor `Δ^op → Grpd`). -/
structure SimpGrpd where
  obj : Nat → Grpd
  map : ∀ {m n : Nat}, MonoFin m n → GrpdFunctor (obj n) (obj m)
  map_id : ∀ n : Nat, map (MonoFin.id n) = GrpdFunctor.id (obj n)
  map_comp : ∀ {k m n : Nat} (g : MonoFin m n) (f : MonoFin k m),
    map (MonoFin.comp g f) = GrpdFunctor.comp (map f) (map g)

/-- Face maps `d_0, d_1 : X_1 → X_0` and degeneracy `s_0 : X_0 → X_1`. -/
def SimpGrpd.d0 (X : SimpGrpd) : GrpdFunctor (X.obj 1) (X.obj 0) := X.map MonoFin.δ0_1
def SimpGrpd.d1 (X : SimpGrpd) : GrpdFunctor (X.obj 1) (X.obj 0) := X.map MonoFin.δ1_1
def SimpGrpd.s0 (X : SimpGrpd) : GrpdFunctor (X.obj 0) (X.obj 1) := X.map (MonoFin.constZero 1)

/-- Face maps `d_0, d_1, d_2 : X_2 → X_1`. -/
def SimpGrpd.d0_2 (X : SimpGrpd) : GrpdFunctor (X.obj 2) (X.obj 1) := X.map MonoFin.δ0_2
def SimpGrpd.d1_2 (X : SimpGrpd) : GrpdFunctor (X.obj 2) (X.obj 1) := X.map MonoFin.δ1_2
def SimpGrpd.d2_2 (X : SimpGrpd) : GrpdFunctor (X.obj 2) (X.obj 1) := X.map MonoFin.δ2_2

/-- An `n`-uple simplicial groupoid (functor `(Δ^op)^n → Grpd`). -/
structure NSimpGrpd (n : Nat) where
  obj : (Fin n → Nat) → Grpd
  map : ∀ {α β : Fin n → Nat}, (∀ r : Fin n, MonoFin (α r) (β r)) →
    GrpdFunctor (obj β) (obj α)
  map_id : ∀ α : Fin n → Nat, map (fun r => MonoFin.id (α r)) = GrpdFunctor.id (obj α)
  map_comp : ∀ {α β γ : Fin n → Nat}
    (g : ∀ r : Fin n, MonoFin (β r) (γ r)) (f : ∀ r : Fin n, MonoFin (α r) (β r)),
    map (fun r => MonoFin.comp (g r) (f r)) = GrpdFunctor.comp (map f) (map g)

/-- Update coordinate `m` of a multi-index `idx : Fin n → Nat` to `k`. -/
def updateIdx {n : Nat} (idx : Fin n → Nat) (m : Fin n) (k : Nat) : Fin n → Nat :=
  fun r => if r = m then k else idx r

/-- Slice an `n`-uple simplicial groupoid along coordinate `m`, fixing all other coordinates to `idx`. -/
def NSimpGrpd.slice {n : Nat} (X : NSimpGrpd n) (m : Fin n) (idx : Fin n → Nat) : SimpGrpd where
  obj := fun k => X.obj (updateIdx idx m k)
  map := fun {a b} f => X.map (fun r =>
    if h : r = m then
      MonoFin.cast (if_pos h).symm (if_pos h).symm f
    else
      MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx r)))
  map_id := fun k => by
    have hcast_id : ∀ {a b : Nat} (h : a = b), MonoFin.cast h h (MonoFin.id a) = MonoFin.id b :=
      fun h => by cases h; rfl
    rw [← X.map_id (updateIdx idx m k)]
    congr 1; funext r
    by_cases h : r = m
    · rw [dif_pos h]; exact hcast_id _
    · rw [dif_neg h]; exact hcast_id _
  map_comp := fun {a b c} g f => by
    have hcast_comp : ∀ {a a' b b' c c' : Nat} (ha : a = a') (hb : b = b') (hc : c = c')
        (g : MonoFin b c) (f : MonoFin a b),
        MonoFin.cast ha hc (MonoFin.comp g f) =
          MonoFin.comp (MonoFin.cast hb hc g) (MonoFin.cast ha hb f) :=
      fun ha hb hc g f => by cases ha; cases hb; cases hc; rfl
    rw [← X.map_comp]
    congr 1; funext r
    by_cases h : r = m
    · rw [dif_pos h, dif_pos h, dif_pos h]; exact hcast_comp _ _ _ g f
    · rw [dif_neg h, dif_neg h, dif_neg h]; exact hcast_comp _ _ _ (MonoFin.id (idx r)) (MonoFin.id (idx r))

/-! ## 4. Segal Condition -/

/-- Recursive pair `(segalTarget (j + 1), rightmost vertex projection to X_0)`. -/
def segalTargetPair (X : SimpGrpd) : Nat → (G : Grpd) × GrpdFunctor G (X.obj 0)
  | 0 => ⟨X.obj 1, X.d0⟩
  | j + 1 =>
    let p := segalTargetPair X j
    ⟨isoComma p.2 X.d1, GrpdFunctor.comp X.d0 (isoCommaSnd p.2 X.d1)⟩

/-- The `j`-fold homotopy fiber product `X_1 ×^h_{X_0} ... ×^h_{X_0} X_1` (with `X_0` for `j = 0`). -/
def segalTarget (X : SimpGrpd) : Nat → Grpd
  | 0 => X.obj 0
  | j + 1 => (segalTargetPair X j).1

/-- The canonical Segal map `X_{j+1} → (segalTargetPair X j).1` together with its rightmost vertex law. -/
def segalMapPos (X : SimpGrpd) :
    ∀ j : Nat,
      (F : GrpdFunctor (X.obj (j + 1)) (segalTargetPair X j).1) ×'
      (GrpdFunctor.comp (segalTargetPair X j).2 F =
        X.map (MonoFin.vertex ⟨j + 1, Nat.lt_succ_self (j + 1)⟩))
  | 0 => ⟨GrpdFunctor.id (X.obj 1), rfl⟩
  | j + 1 =>
    let prev := segalMapPos X j
    let Fprev := prev.1
    let hprev := prev.2
    let L : GrpdFunctor (X.obj (j + 2)) (segalTargetPair X j).1 :=
      GrpdFunctor.comp Fprev (X.map (MonoFin.initSeg (j + 1)))
    let R : GrpdFunctor (X.obj (j + 2)) (X.obj 1) :=
      X.map (MonoFin.lastEdge (j + 1))
    have hcompat : GrpdFunctor.comp (segalTargetPair X j).2 L =
        GrpdFunctor.comp X.d1 R := by
      have hL : GrpdFunctor.comp (segalTargetPair X j).2 L =
          GrpdFunctor.comp (X.map (MonoFin.vertex ⟨j + 1, Nat.lt_succ_self (j + 1)⟩))
            (X.map (MonoFin.initSeg (j + 1))) := by
        rw [← hprev]; rfl
      rw [hL, ← X.map_comp, SimpGrpd.d1, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.initSeg (j + 1)) (MonoFin.vertex ⟨j + 1, Nat.lt_succ_self (j + 1)⟩) =
          MonoFin.comp (MonoFin.lastEdge (j + 1)) MonoFin.δ1_1 := rfl
      rw [hm]
    let F : GrpdFunctor (X.obj (j + 2)) (segalTargetPair X (j + 1)).1 :=
      { onObj := fun x =>
          { a := L.onObj x
            b := R.onObj x
            γ := Grpd.eqToHom (show (segalTargetPair X j).2.onObj (L.onObj x) = X.d1.onObj (R.onObj x) from
              congrFun (congrArg GrpdFunctor.onObj hcompat) x) }
        onHom := fun {x y} f =>
          { α := L.onHom f
            β := R.onHom f
            comm := by
              change (X.obj 0).comp ((GrpdFunctor.comp X.d1 R).onHom f)
                (Grpd.eqToHom (show ((segalTargetPair X j).2.comp L).onObj x = (X.d1.comp R).onObj x from
                  congrFun (congrArg GrpdFunctor.onObj hcompat) x)) =
                (X.obj 0).comp (Grpd.eqToHom (show ((segalTargetPair X j).2.comp L).onObj y = (X.d1.comp R).onObj y from
                  congrFun (congrArg GrpdFunctor.onObj hcompat) y))
                ((GrpdFunctor.comp (segalTargetPair X j).2 L).onHom f)
              generalize GrpdFunctor.comp (segalTargetPair X j).2 L = G1 at hcompat ⊢
              generalize GrpdFunctor.comp X.d1 R = G2 at hcompat ⊢
              cases hcompat
              simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id] }
        onId := fun x => by congr 1; exact L.onId x; exact R.onId x
        onComp := fun g f => by congr 1; exact L.onComp g f; exact R.onComp g f }
    ⟨F, by
      change GrpdFunctor.comp X.d0 R = X.map (MonoFin.vertex ⟨j + 2, Nat.lt_succ_self (j + 2)⟩)
      rw [SimpGrpd.d0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.lastEdge (j + 1)) MonoFin.δ0_1 =
          MonoFin.vertex ⟨j + 2, Nat.lt_succ_self (j + 2)⟩ := rfl
      rw [hm]⟩

/-- The `j`-th Segal map `X_j → segalTarget X j`. -/
def segalMap (X : SimpGrpd) : ∀ j : Nat, GrpdFunctor (X.obj j) (segalTarget X j)
  | 0 => GrpdFunctor.id (X.obj 0)
  | j + 1 => (segalMapPos X j).1

/-- A simplicial groupoid `X` is a Segal space iff every Segal map `segalMap X j`
    is an equivalence of groupoids. -/
def IsSegal (X : SimpGrpd) : Prop :=
  ∀ j : Nat, IsGrpdEquiv (segalMap X j)

/-! ## 5. Homotopy Category `h_1 X` and Completeness -/

/-- Points of the homotopy fiber `{x} ×^h_{X_0} X_1 ×^h_{X_0} {y}`. -/
structure HomFiberObj (X : SimpGrpd) (x y : (X.obj 0).Obj) where
  f : (X.obj 1).Obj
  src : (X.obj 0).Hom x (X.d1.onObj f)
  tgt : (X.obj 0).Hom (X.d0.onObj f) y

/-- Path-component relation on the homotopy fiber `{x} ×^h_{X_0} X_1 ×^h_{X_0} {y}`. -/
def HomFiberRel (X : SimpGrpd) {x y : (X.obj 0).Obj}
    (u v : HomFiberObj X x y) : Prop :=
  ∃ α : (X.obj 1).Hom u.f v.f,
    (X.obj 0).comp (X.d1.onHom α) u.src = v.src ∧
    (X.obj 0).comp v.tgt (X.d0.onHom α) = u.tgt

/-- Morphism set `hom_{h_1 X}(x, y) = π_0({x} ×^h_{X_0} X_1 ×^h_{X_0} {y})`. -/
def H1Hom (X : SimpGrpd) (x y : (X.obj 0).Obj) : Type :=
  Quot (HomFiberRel X (x := x) (y := y))

/-- Canonical point in the homotopy fiber over `(d_1 f, d_0 f)` represented by `f : X_1`. -/
def selfFiber (X : SimpGrpd) (f : (X.obj 1).Obj) :
    HomFiberObj X (X.d1.onObj f) (X.d0.onObj f) where
  f := f
  src := (X.obj 0).id (X.d1.onObj f)
  tgt := (X.obj 0).id (X.d0.onObj f)

/-- Identity arrow in the homotopy fiber over `(x, x)` represented by `s_0 x`. -/
def idFiber (X : SimpGrpd) (x : (X.obj 0).Obj) : HomFiberObj X x x where
  f := X.s0.onObj x
  src := Grpd.eqToHom (by
    change x = (GrpdFunctor.comp X.d1 X.s0).onObj x
    have h : GrpdFunctor.comp X.d1 X.s0 = GrpdFunctor.id (X.obj 0) := by
      rw [SimpGrpd.d1, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ1_1 = MonoFin.id 0 := by
        dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
        exact Fin.ext (by simp [MonoFin.constZero])
      rw [hm, X.map_id]
    exact (congrFun (congrArg GrpdFunctor.onObj h) x).symm)
  tgt := Grpd.eqToHom (by
    change (GrpdFunctor.comp X.d0 X.s0).onObj x = x
    have h : GrpdFunctor.comp X.d0 X.s0 = GrpdFunctor.id (X.obj 0) := by
      rw [SimpGrpd.d0, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ0_1 = MonoFin.id 0 := by
        dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
        exact Fin.ext (by simp [MonoFin.constZero])
      rw [hm, X.map_id]
    exact congrFun (congrArg GrpdFunctor.onObj h) x)

/-- Composition relation in `h_1 X` defined by the 2-simplex zig-zag
    `{x} ×^h_{X_0} X_1 ×^h_{X_0} {y} × {y} ×^h_{X_0} X_1 ×^h_{X_0} {z} ← {x} ×^h_{X_0} X_2 ×^h_{X_0} {z} → {x} ×^h_{X_0} X_1 ×^h_{X_0} {z}`. -/
def H1CompRel (X : SimpGrpd) {x y z : (X.obj 0).Obj}
    (g : HomFiberObj X y z) (f : HomFiberObj X x y) (h : HomFiberObj X x z) : Prop :=
  ∃ (σ : (X.obj 2).Obj)
    (α : (X.obj 1).Hom (X.d2_2.onObj σ) f.f)
    (β : (X.obj 1).Hom (X.d0_2.onObj σ) g.f)
    (γ : (X.obj 1).Hom (X.d1_2.onObj σ) h.f)
    (px : (X.obj 0).Hom x (X.d1.onObj (X.d2_2.onObj σ)))
    (py : (X.obj 0).Hom (X.d0.onObj (X.d2_2.onObj σ)) y)
    (pz : (X.obj 0).Hom (X.d0.onObj (X.d0_2.onObj σ)) z),
    (X.obj 0).comp (X.d1.onHom α) px = f.src ∧
    (X.obj 0).comp f.tgt (X.d0.onHom α) = py ∧
    (X.obj 0).comp (X.d1.onHom β)
      ((X.obj 0).comp (Grpd.eqToHom (show X.d0.onObj (X.d2_2.onObj σ) = X.d1.onObj (X.d0_2.onObj σ) by
        have h20 : GrpdFunctor.comp X.d0 X.d2_2 = GrpdFunctor.comp X.d1 X.d0_2 := by
          rw [SimpGrpd.d0, SimpGrpd.d2_2, SimpGrpd.d1, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]
          have hm : MonoFin.comp MonoFin.δ2_2 MonoFin.δ0_1 = MonoFin.comp MonoFin.δ0_2 MonoFin.δ1_1 := rfl
          rw [hm]
        exact congrFun (congrArg GrpdFunctor.onObj h20) σ)) ((X.obj 0).inv py)) = g.src ∧
    (X.obj 0).comp g.tgt (X.d0.onHom β) = pz ∧
    (X.obj 0).comp (X.d1.onHom γ)
      ((X.obj 0).comp (Grpd.eqToHom (show X.d1.onObj (X.d2_2.onObj σ) = X.d1.onObj (X.d1_2.onObj σ) by
        have h21 : GrpdFunctor.comp X.d1 X.d2_2 = GrpdFunctor.comp X.d1 X.d1_2 := by
          rw [SimpGrpd.d1, SimpGrpd.d2_2, SimpGrpd.d1_2, ← X.map_comp, ← X.map_comp]
          have hm : MonoFin.comp MonoFin.δ2_2 MonoFin.δ1_1 = MonoFin.comp MonoFin.δ1_2 MonoFin.δ1_1 := rfl
          rw [hm]
        exact congrFun (congrArg GrpdFunctor.onObj h21) σ)) px) = h.src ∧
    (X.obj 0).comp h.tgt (X.d0.onHom γ) =
      (X.obj 0).comp pz (Grpd.eqToHom (show X.d0.onObj (X.d1_2.onObj σ) = X.d0.onObj (X.d0_2.onObj σ) by
        have h01 : GrpdFunctor.comp X.d0 X.d1_2 = GrpdFunctor.comp X.d0 X.d0_2 := by
          rw [SimpGrpd.d0, SimpGrpd.d1_2, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]
          have hm : MonoFin.comp MonoFin.δ1_2 MonoFin.δ0_1 = MonoFin.comp MonoFin.δ0_2 MonoFin.δ0_1 := rfl
          rw [hm]
        exact congrFun (congrArg GrpdFunctor.onObj h01) σ))

/-- A 1-simplex `f : X_1` is homotopy-invertible iff its image in `h_1 X` is invertible. -/
def IsH1Inv (X : SimpGrpd) (f : (X.obj 1).Obj) : Prop :=
  ∃ g : HomFiberObj X (X.d0.onObj f) (X.d1.onObj f),
    H1CompRel X g (selfFiber X f) (idFiber X (X.d1.onObj f)) ∧
    H1CompRel X (selfFiber X f) g (idFiber X (X.d0.onObj f))

/-- The full subgroupoid `(X_1)^inv ⊆ X_1` of homotopy-invertible 1-simplices. -/
def invSubgrpd (X : SimpGrpd) : Grpd where
  Obj := { f : (X.obj 1).Obj // IsH1Inv X f }
  Hom := fun u v => (X.obj 1).Hom u.val v.val
  id := fun u => (X.obj 1).id u.val
  comp := fun g f => (X.obj 1).comp g f
  inv := fun f => (X.obj 1).inv f
  id_comp := fun f => (X.obj 1).id_comp f
  comp_id := fun f => (X.obj 1).comp_id f
  comp_assoc := fun h g f => (X.obj 1).comp_assoc h g f
  inv_comp := fun f => (X.obj 1).inv_comp f
  comp_inv := fun f => (X.obj 1).comp_inv f

/-- The degeneracy functor `s_0 : X_0 → (X_1)^inv`. -/
def s0ToInv (X : SimpGrpd) : GrpdFunctor (X.obj 0) (invSubgrpd X) where
  onObj := fun x => ⟨X.s0.onObj x, by
    have hmap_eq : ∀ {A B : Grpd} (F : GrpdFunctor A B) {a b : A.Obj} (h : a = b),
        F.onHom (Grpd.eqToHom h) = Grpd.eqToHom (congrArg F.onObj h) :=
      fun {_ _} F {_ _} h => by cases h; exact F.onId _
    have hcomp_eq : ∀ {A : Grpd} {a b c : A.Obj} (h2 : b = c) (h1 : a = b),
        A.comp (Grpd.eqToHom h2) (Grpd.eqToHom h1) = Grpd.eqToHom (h1.trans h2) :=
      fun {A} {_ _ _} h2 h1 => by cases h1; cases h2; exact A.id_comp _
    have hinv_eq : ∀ {A : Grpd} {a b : A.Obj} (h : a = b),
        A.inv (Grpd.eqToHom h) = Grpd.eqToHom h.symm :=
      fun {A} {_ _} h => by cases h; dsimp only [Grpd.eqToHom]; rw [← A.comp_id (A.inv _), A.inv_comp]
    have hd1 : GrpdFunctor.comp X.d1 X.s0 = GrpdFunctor.id (X.obj 0) := by
      rw [SimpGrpd.d1, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ1_1 = MonoFin.id 0 := by
        dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
        exact Fin.ext (by simp [MonoFin.constZero])
      rw [hm, X.map_id]
    have hd0 : GrpdFunctor.comp X.d0 X.s0 = GrpdFunctor.id (X.obj 0) := by
      rw [SimpGrpd.d0, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ0_1 = MonoFin.id 0 := by
        dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
        exact Fin.ext (by simp [MonoFin.constZero])
      rw [hm, X.map_id]
    have hd2_s : GrpdFunctor.comp X.d2_2 (X.map (MonoFin.constZero 2)) = X.s0 := by
      rw [SimpGrpd.d2_2, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 2) MonoFin.δ2_2 = MonoFin.constZero 1 := rfl
      rw [hm]
    have hd1_s : GrpdFunctor.comp X.d1_2 (X.map (MonoFin.constZero 2)) = X.s0 := by
      rw [SimpGrpd.d1_2, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 2) MonoFin.δ1_2 = MonoFin.constZero 1 := rfl
      rw [hm]
    have hd0_s : GrpdFunctor.comp X.d0_2 (X.map (MonoFin.constZero 2)) = X.s0 := by
      rw [SimpGrpd.d0_2, SimpGrpd.s0, ← X.map_comp]
      have hm : MonoFin.comp (MonoFin.constZero 2) MonoFin.δ0_2 = MonoFin.constZero 1 := rfl
      rw [hm]
    have heq0 : X.d0.onObj (X.s0.onObj x) = x := congrFun (congrArg GrpdFunctor.onObj hd0) x
    have heq1 : X.d1.onObj (X.s0.onObj x) = x := congrFun (congrArg GrpdFunctor.onObj hd1) x
    let g : HomFiberObj X (X.d0.onObj (X.s0.onObj x)) (X.d1.onObj (X.s0.onObj x)) :=
      { f := X.s0.onObj x
        src := Grpd.eqToHom (heq0.trans heq1.symm)
        tgt := Grpd.eqToHom (heq0.trans heq1.symm) }
    refine ⟨g, ?_, ?_⟩
    · let σ := (X.map (MonoFin.constZero 2)).onObj x
      have hα_obj : X.d2_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd2_s) x
      have hβ_obj : X.d0_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd0_s) x
      have hγ_obj : X.d1_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd1_s) x
      have hγ2_obj : X.d1_2.onObj σ = X.s0.onObj (X.d1.onObj (X.s0.onObj x)) :=
        hγ_obj.trans (congrArg X.s0.onObj heq1.symm)
      refine ⟨σ, Grpd.eqToHom hα_obj, Grpd.eqToHom hβ_obj, Grpd.eqToHom hγ2_obj,
        Grpd.eqToHom (congrArg X.d1.onObj hα_obj).symm,
        Grpd.eqToHom (congrArg X.d0.onObj hα_obj),
        Grpd.eqToHom ((congrArg X.d0.onObj hβ_obj).trans (heq0.trans heq1.symm)),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [selfFiber]; rw [hmap_eq, hcomp_eq]; rfl
      · dsimp only [selfFiber]; rw [hmap_eq]; change (X.obj 0).comp (Grpd.eqToHom rfl) _ = _; rw [hcomp_eq]
      · rw [hmap_eq, hinv_eq, hcomp_eq, hcomp_eq]
      · rw [hmap_eq, hcomp_eq]
      · dsimp only [idFiber]; rw [hmap_eq, hcomp_eq, hcomp_eq]
      · dsimp only [idFiber]; rw [hmap_eq, hcomp_eq, hcomp_eq]
    · let σ := (X.map (MonoFin.constZero 2)).onObj x
      have hα_obj : X.d2_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd2_s) x
      have hβ_obj : X.d0_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd0_s) x
      have hγ_obj : X.d1_2.onObj σ = X.s0.onObj x := congrFun (congrArg GrpdFunctor.onObj hd1_s) x
      have hγ2_obj : X.d1_2.onObj σ = X.s0.onObj (X.d0.onObj (X.s0.onObj x)) :=
        hγ_obj.trans (congrArg X.s0.onObj heq0.symm)
      refine ⟨σ, Grpd.eqToHom hα_obj, Grpd.eqToHom hβ_obj, Grpd.eqToHom hγ2_obj,
        Grpd.eqToHom ((heq0.trans heq1.symm).trans (congrArg X.d1.onObj hα_obj).symm),
        Grpd.eqToHom ((congrArg X.d0.onObj hα_obj).trans (heq0.trans heq1.symm)),
        Grpd.eqToHom (congrArg X.d0.onObj hβ_obj),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmap_eq, hcomp_eq]
      · rw [hmap_eq, hcomp_eq]
      · dsimp only [selfFiber]; rw [hmap_eq, hinv_eq, hcomp_eq, hcomp_eq]; rfl
      · dsimp only [selfFiber]; rw [hmap_eq]; change (X.obj 0).comp (Grpd.eqToHom rfl) _ = _; rw [hcomp_eq]
      · dsimp only [idFiber]; rw [hmap_eq, hcomp_eq, hcomp_eq]
      · dsimp only [idFiber]; rw [hmap_eq, hcomp_eq, hcomp_eq]⟩
  onHom := fun f => X.s0.onHom f
  onId := fun x => X.s0.onId x
  onComp := fun g f => X.s0.onComp g f

/-- A Segal space `X` is complete iff `s_0 : X_0 → (X_1)^inv` is an equivalence of groupoids. -/
def IsComplete (X : SimpGrpd) : Prop :=
  IsGrpdEquiv (s0ToInv X)

/-! ## 6. `n`-uple Segal Spaces, Essential Constancy, and `n`-fold Segal Spaces -/

/-- An `n`-uple simplicial groupoid is an `n`-uple Segal space iff every 1D slice is Segal. -/
def IsNUpleSegal {n : Nat} (X : NSimpGrpd n) : Prop :=
  ∀ (m : Fin n) (idx : Fin n → Nat), IsSegal (X.slice m idx)

/-- An `n`-uple Segal space is complete iff every 1D slice is complete. -/
def IsCompleteNUple {n : Nat} (X : NSimpGrpd n) : Prop :=
  ∀ (m : Fin n) (idx : Fin n → Nat), IsComplete (X.slice m idx)

/-- Zero out all coordinates `r ≥ m` of `idx`. -/
def zeroTail {n : Nat} (idx : Fin n → Nat) (m : Fin n) : Fin n → Nat :=
  fun r => if r.val < m.val then idx r else 0

/-- Essential constancy: for every `m` and every `idx` with `idx m = 0`, the degeneracy map
    `X_{i_1, ..., i_{m-1}, 0, 0, ..., 0} → X_{i_1, ..., i_{m-1}, 0, i_{m+1}, ..., i_n}`
    is an equivalence of groupoids. -/
def IsEssConst {n : Nat} (X : NSimpGrpd n) : Prop :=
  ∀ (m : Fin n) (idx : Fin n → Nat), idx m = 0 →
    IsGrpdEquiv (X.map (α := idx) (β := zeroTail idx m) (fun r =>
      if h : r.val < m.val then
        MonoFin.cast rfl (if_pos h).symm (MonoFin.id (idx r))
      else
        MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (idx r))))

/-- An `n`-fold Segal space is an `n`-uple Segal space satisfying essential constancy. -/
def IsNFoldSegal {n : Nat} (X : NSimpGrpd n) : Prop :=
  IsNUpleSegal X ∧ IsEssConst X

/-- The canonical index `(1, ..., 1, 0, ..., 0)` with `1`s strictly before `m` and `0`s from `m` onward. -/
def canonicalIdx {n : Nat} (m : Fin n) : Fin n → Nat :=
  fun r => if r.val < m.val then 1 else 0

/-! ## 7. Main Theorem (MathOverflow 182984) -/

/--
Complete resolution of MathOverflow 182984:
1. **Expectation 1 (`n`-uple Segal spaces)**: Completeness holds in all indices iff it holds
   whenever all fixed indices are `0` or `1`.
2. **Expectation 2 (`n`-fold Segal spaces)**: Under essential constancy, completeness holds
   in all indices iff it holds on the `n` canonical slices `X_{1,...,1,•,0,...,0}`.
3. **Minimality**: No proper subset of those `n` canonical slices suffices: for every `n`
   and every `m : Fin n`, there exists an `n`-fold Segal space complete on all `k ≠ m`
   canonical slices but not on the `m`-th.
4. **Homotopy category `h_1 X` well-definedness**: For every Segal space `X`, the zig-zag
   composition relation `H1CompRel` is total, functional (up to `HomFiberRel`), associative,
   and unital with `idFiber`.
-/
theorem main :
    -- (1) Expectation 1: binary {0, 1} reduction for n-uple Segal spaces
    (∀ (n : Nat) (X : NSimpGrpd n), IsNUpleSegal X →
      (IsCompleteNUple X ↔
        ∀ (m : Fin n) (idx : Fin n → Nat),
          (∀ r : Fin n, r ≠ m → idx r = 0 ∨ idx r = 1) →
          IsComplete (X.slice m idx))) ∧
    -- (2) Expectation 2: canonical n-map reduction for n-fold Segal spaces
    (∀ (n : Nat) (X : NSimpGrpd n), IsNFoldSegal X →
      (IsCompleteNUple X ↔
        ∀ m : Fin n, IsComplete (X.slice m (canonicalIdx m)))) ∧
    -- (3) Minimality: each of the n canonical completeness checks is indispensable
    (∀ (n : Nat) (m : Fin n),
      ∃ X : NSimpGrpd n,
        IsNFoldSegal X ∧
        (∀ k : Fin n, k ≠ m → IsComplete (X.slice k (canonicalIdx k))) ∧
        ¬ IsComplete (X.slice m (canonicalIdx m))) ∧
    -- (4) Homotopy category h_1 X: well-defined associative unital composition on H1Hom X
    (∀ (X : SimpGrpd), IsSegal X →
      (∀ {x y z : (X.obj 0).Obj} (g : HomFiberObj X y z) (f : HomFiberObj X x y),
        ∃ h : HomFiberObj X x z, H1CompRel X g f h) ∧
      (∀ {x y z : (X.obj 0).Obj}
        {g g' : HomFiberObj X y z} {f f' : HomFiberObj X x y}
        {h h' : HomFiberObj X x z},
        HomFiberRel X g g' → HomFiberRel X f f' →
        H1CompRel X g f h → H1CompRel X g' f' h' →
        (Quot.mk (HomFiberRel X) h : H1Hom X x z) = Quot.mk (HomFiberRel X) h') ∧
      (∀ {x y : (X.obj 0).Obj} (f : HomFiberObj X x y),
        H1CompRel X (idFiber X y) f f ∧ H1CompRel X f (idFiber X x) f) ∧
      (∀ {w x y z : (X.obj 0).Obj}
        (k : HomFiberObj X y z) (g : HomFiberObj X x y) (f : HomFiberObj X w x)
        (gf : HomFiberObj X w y) (kg : HomFiberObj X x z)
        (k_gf kg_f : HomFiberObj X w z),
        H1CompRel X g f gf → H1CompRel X k g kg →
        H1CompRel X k gf k_gf → H1CompRel X kg f kg_f →
        (Quot.mk (HomFiberRel X) k_gf : H1Hom X w z) = Quot.mk (HomFiberRel X) kg_f)) := by
  sorry

end OMA.S_mo_182984

import Mathlib.Init

/-!
# Truncations of Orientals (MathOverflow 445744)

Formalization of the canonical colimit presentation of the $m$-truncation $O(n)_{\le m}$
of Street's $n$-th oriental $O(n)$ as a colimit of lower orientals $O(k)$ with $k \le m$,
for all natural numbers $n > m \ge 0$:

1. **Truncated Globe Collapse & $(m+1)$-Coskeletality**: In any strict $m$-category $C$,
   two parallel $m$-cells admit an $(m+1)$-cell between them iff they are equal (with a
   unique witness), and any two parallel $k$-cells for $k \ge m + 1$ are automatically
   equal with a unique $(k+1)$-cell between them.
2. **General Cellular Coequalizer Presentation ($n > m \ge 0$)**: For any cellular
   skeletal oriental tower $O(0), O(1), \dots, O(n)$ and any strict $m$-category $C$,
   functors $O(n) \to C$ are in canonical bijection with functors from the $m$-skeleton
   $\mathrm{sk}_m(O(n))$ into $C$ that coequalize the two $O(m)$-hemispheres of every
   non-degenerate $(m+1)$-simplex of $\Delta^n$.
3. **Concrete Recovery of Both Examples ($m = 0$ and $m = 1$)**:
   - $O(n)_{\le 0} \cong O(0)$ for all $n \in \mathbb{N}$;
   - $O(n)_{\le 1} \cong [n] \cong O(1) \amalg_{O(0)} \dots \amalg_{O(0)} O(1)$ for all $n \in \mathbb{N}$.
4. **Concrete $m = 2, n = 3$ Coequalizer & Strict Separation**:
   - $O(3)_{\le 2}$-diagrams in a strict $2$-category $C$ are in canonical bijection with
     $\partial O(3)$-diagrams satisfying the tetrahedral hemisphere equation;
   - There exists a strict $2$-category (with $\mathbb{Z}/2\mathbb{Z}$ as $2$-cells) and a
     $\partial O(3)$-diagram violating the tetrahedral equation, showing that the
     $(m+1)$-simplex coequalizer is strictly required for $m \ge 2$.
-/

namespace OMA.S_mo_445744

/-- Constructive bijection between two types. -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b

/-- Reflexive globular set. -/
structure GlobularSet where
  Cell : Nat → Type
  src : (k : Nat) → Cell (k + 1) → Cell k
  tgt : (k : Nat) → Cell (k + 1) → Cell k
  idCell : (k : Nat) → Cell k → Cell (k + 1)
  src_id : ∀ k x, src k (idCell k x) = x
  tgt_id : ∀ k x, tgt k (idCell k x) = x
  glob_src : ∀ k x, src k (src (k + 1) x) = src k (tgt (k + 1) x)
  glob_tgt : ∀ k x, tgt k (src (k + 1) x) = tgt k (tgt (k + 1) x)

/-- Iterated source map from `(k + d)`-cells to `k`-cells. -/
def GlobularSet.iterSrc (G : GlobularSet) (k : Nat) : (d : Nat) → G.Cell (k + d) → G.Cell k
  | 0, x => x
  | d + 1, x => G.iterSrc k d (G.src (k + d) x)

/-- Iterated target map from `(k + d)`-cells to `k`-cells. -/
def GlobularSet.iterTgt (G : GlobularSet) (k : Nat) : (d : Nat) → G.Cell (k + d) → G.Cell k
  | 0, x => x
  | d + 1, x => G.iterTgt k d (G.tgt (k + d) x)

/-- Iterated identity map from `k`-cells to `(k + d)`-cells. -/
def GlobularSet.iterId (G : GlobularSet) (k : Nat) : (d : Nat) → G.Cell k → G.Cell (k + d)
  | 0, x => x
  | d + 1, x => G.idCell (k + d) (G.iterId k d x)

/-- Strict $\omega$-category (globular set with associative, unital, functorial $j$-compositions
and $2$-dimensional interchange). -/
structure StrictOmegaCat extends GlobularSet where
  comp : (j d : Nat) → (x y : Cell (j + d + 1)) →
    toGlobularSet.iterSrc j (d + 1) x = toGlobularSet.iterTgt j (d + 1) y →
    Cell (j + d + 1)
  src_comp_zero : ∀ j x y h, src j (comp j 0 x y h) = src j y
  tgt_comp_zero : ∀ j x y h, tgt j (comp j 0 x y h) = tgt j x
  src_comp_succ : ∀ j d x y h h',
    src (j + d + 1) (comp j (d + 1) x y h) =
      comp j d (src (j + d + 1) x) (src (j + d + 1) y) h'
  tgt_comp_succ : ∀ j d x y h h',
    tgt (j + d + 1) (comp j (d + 1) x y h) =
      comp j d (tgt (j + d + 1) x) (tgt (j + d + 1) y) h'
  comp_id_left : ∀ j d x h,
    comp j d (toGlobularSet.iterId j (d + 1) (toGlobularSet.iterTgt j (d + 1) x)) x h = x
  comp_id_right : ∀ j d x h,
    comp j d x (toGlobularSet.iterId j (d + 1) (toGlobularSet.iterSrc j (d + 1) x)) h = x
  comp_assoc : ∀ j d x y z hxy hyz h1 h2,
    comp j d (comp j d x y hxy) z h1 = comp j d x (comp j d y z hyz) h2
  comp_idCell : ∀ j d x y h h',
    idCell (j + d + 1) (comp j d x y h) =
      comp j (d + 1) (idCell (j + d + 1) x) (idCell (j + d + 1) y) h'
  interchange_2 : ∀ (x1 x2 y1 y2 : Cell 2) hx hy h1 h2 hL hR,
    comp 1 0 (comp 0 1 x1 y1 h1) (comp 0 1 x2 y2 h2) hL =
      comp 0 1 (comp 1 0 x1 x2 hx) (comp 1 0 y1 y2 hy) hR

/-- A strict $\omega$-category is a strict $m$-category iff every cell of dimension $> m$
is an identity cell on its source. -/
def IsMCat (C : StrictOmegaCat) (m : Nat) : Prop :=
  ∀ k, m ≤ k → ∀ x : C.Cell (k + 1), x = C.idCell k (C.src k x)

/-- Strict $\omega$-functor between strict $\omega$-categories. -/
structure OmegaFunctor (C D : StrictOmegaCat) where
  mapCell : (k : Nat) → C.Cell k → D.Cell k
  map_src : ∀ k x, mapCell k (C.src k x) = D.src k (mapCell (k + 1) x)
  map_tgt : ∀ k x, mapCell k (C.tgt k x) = D.tgt k (mapCell (k + 1) x)
  map_id : ∀ k x, mapCell (k + 1) (C.idCell k x) = D.idCell k (mapCell k x)
  map_comp : ∀ j d x y h h',
    mapCell (j + d + 1) (C.comp j d x y h) =
      D.comp j d (mapCell (j + d + 1) x) (mapCell (j + d + 1) y) h'

/-- Composition of strict $\omega$-functors. -/
def OmegaFunctor.comp {A B C : StrictOmegaCat}
    (G : OmegaFunctor B C) (F : OmegaFunctor A B) : OmegaFunctor A C where
  mapCell k x := G.mapCell k (F.mapCell k x)
  map_src k x := (congrArg (G.mapCell k) (F.map_src k x)).trans (G.map_src k (F.mapCell (k + 1) x))
  map_tgt k x := (congrArg (G.mapCell k) (F.map_tgt k x)).trans (G.map_tgt k (F.mapCell (k + 1) x))
  map_id k x := (congrArg (G.mapCell (k + 1)) (F.map_id k x)).trans (G.map_id k (F.mapCell k x))
  map_comp j d x y h h' :=
    (congrArg (G.mapCell (j + d + 1))
      (F.map_comp j d x y h
        (let rec aux : (r : Nat) → (u : A.Cell (j + r)) →
            F.mapCell j (A.iterSrc j r u) = B.iterSrc j r (F.mapCell (j + r) u)
          | 0, _ => rfl
          | r + 1, u => (aux r (A.src (j + r) u)).trans
              (congrArg (B.iterSrc j r) (F.map_src (j + r) u))
         let rec auxT : (r : Nat) → (u : A.Cell (j + r)) →
            F.mapCell j (A.iterTgt j r u) = B.iterTgt j r (F.mapCell (j + r) u)
          | 0, _ => rfl
          | r + 1, u => (auxT r (A.tgt (j + r) u)).trans
              (congrArg (B.iterTgt j r) (F.map_tgt (j + r) u))
         ((aux (d + 1) x).symm.trans (congrArg (F.mapCell j) h)).trans (auxT (d + 1) y)))).trans
      (G.map_comp j d (F.mapCell (j + d + 1) x) (F.mapCell (j + d + 1) y) _ h')

/-- Cellular skeletal tower of Street's orientals $O(n)$:
for each $n$ and $k \le n$, `skel n k` is the $k$-skeleton $\mathrm{sk}_k(O(n))$ with
`skel n n = O n`; passing from `skel n k` to `skel n (k + 1)` attaches one $(k+1)$-cell
for each non-degenerate $(k+1)$-simplex $\sigma \in (\Delta^n)_{k+1}$ along its parallel
$k$-hemispheres; and at each dimension $m$, the hemisphere equality in an $m$-category is
detected by the two canonical $O(m)$-hemisphere maps `hem0 σ, hem1 σ : O(m) → skel n m`. -/
structure SimplicialOrientalTower where
  O : Nat → StrictOmegaCat
  skel : Nat → Nat → StrictOmegaCat
  skel_top : ∀ n, skel n n = O n
  skelIncl : ∀ n k, OmegaFunctor (skel n k) (skel n (k + 1))
  Simplex : Nat → Nat → Type
  hemiSrc : ∀ n k, Simplex n (k + 1) → ∀ C : StrictOmegaCat,
    OmegaFunctor (skel n k) C → C.Cell k
  hemiTgt : ∀ n k, Simplex n (k + 1) → ∀ C : StrictOmegaCat,
    OmegaFunctor (skel n k) C → C.Cell k
  hemi_parallel_src : ∀ n k (σ : Simplex n (k + 2)) (C : StrictOmegaCat)
    (f : OmegaFunctor (skel n (k + 1)) C),
    C.src k (hemiSrc n (k + 1) σ C f) = C.src k (hemiTgt n (k + 1) σ C f)
  hemi_parallel_tgt : ∀ n k (σ : Simplex n (k + 2)) (C : StrictOmegaCat)
    (f : OmegaFunctor (skel n (k + 1)) C),
    C.tgt k (hemiSrc n (k + 1) σ C f) = C.tgt k (hemiTgt n (k + 1) σ C f)
  attach_step : ∀ n k (C : StrictOmegaCat),
    Bijection
      (OmegaFunctor (skel n (k + 1)) C)
      { p : OmegaFunctor (skel n k) C ×
          ((σ : Simplex n (k + 1)) → C.Cell (k + 1)) //
        ∀ σ, C.src k (p.2 σ) = hemiSrc n k σ C p.1 ∧
             C.tgt k (p.2 σ) = hemiTgt n k σ C p.1 }
  attach_step_fst : ∀ n k (C : StrictOmegaCat) (g : OmegaFunctor (skel n (k + 1)) C),
    ((attach_step n k C).toFun g).1.1 = g.comp (skelIncl n k)
  hem0 : ∀ n m, Simplex n (m + 1) → OmegaFunctor (O m) (skel n m)
  hem1 : ∀ n m, Simplex n (m + 1) → OmegaFunctor (O m) (skel n m)
  hem_eq_iff : ∀ n m (σ : Simplex n (m + 1)) (C : StrictOmegaCat),
    IsMCat C m →
    ∀ f : OmegaFunctor (skel n m) C,
      hemiSrc n m σ C f = hemiTgt n m σ C f ↔
        f.comp (hem0 n m σ) = f.comp (hem1 n m σ)

/-- Concrete $0$-truncated $n$-simplex in a strict $\omega$-category $C$
(vertices $v_0, \dots, v_n$ and $1$-cells $e_{ij} : v_i \to v_j$ for $i < j$). -/
structure Trunc0Simplex (C : StrictOmegaCat) (n : Nat) where
  v : Fin (n + 1) → C.Cell 0
  e : (i j : Fin (n + 1)) → i.val < j.val → C.Cell 1
  e_src : ∀ i j h, C.src 0 (e i j h) = v i
  e_tgt : ∀ i j h, C.tgt 0 (e i j h) = v j

/-- Concrete $1$-truncated $n$-simplex in a strict $\omega$-category $C$
(vertices $v_i$, $1$-cells $e_{ij}$, and $2$-cells $\alpha_{ijk} : e_{jk} \circ_0 e_{ij} \Rightarrow e_{ik}$). -/
structure Trunc1Simplex (C : StrictOmegaCat) (n : Nat) where
  v : Fin (n + 1) → C.Cell 0
  e : (i j : Fin (n + 1)) → i.val < j.val → C.Cell 1
  e_src : ∀ i j h, C.src 0 (e i j h) = v i
  e_tgt : ∀ i j h, C.tgt 0 (e i j h) = v j
  face : (i j k : Fin (n + 1)) → i.val < j.val → j.val < k.val → C.Cell 2
  face_src : ∀ i j k hij hjk,
    C.src 1 (face i j k hij hjk) =
      C.comp 0 0 (e j k hjk) (e i j hij) ((e_src j k hjk).trans (e_tgt i j hij).symm)
  face_tgt : ∀ i j k hij hjk,
    C.tgt 1 (face i j k hij hjk) = e i k (Nat.lt_trans hij hjk)

/-- Concrete $n$-fold composable spine chain in $C$, representing
$[n] \cong O(1) \amalg_{O(0)} \dots \amalg_{O(0)} O(1)$. -/
structure SpineChain (C : StrictOmegaCat) (n : Nat) where
  v : Fin (n + 1) → C.Cell 0
  step : Fin n → C.Cell 1
  step_src : ∀ i : Fin n, C.src 0 (step i) = v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  step_tgt : ∀ i : Fin n, C.tgt 0 (step i) = v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Concrete $\partial O(3)$-diagram in a strict $\omega$-category $C$:
4 vertices, 6 edges, and 4 oriented $2$-faces $f_{012}, f_{013}, f_{023}, f_{123}$. -/
structure BdryO3Diagram (C : StrictOmegaCat) where
  v0 : C.Cell 0
  v1 : C.Cell 0
  v2 : C.Cell 0
  v3 : C.Cell 0
  e01 : C.Cell 1
  e02 : C.Cell 1
  e03 : C.Cell 1
  e12 : C.Cell 1
  e13 : C.Cell 1
  e23 : C.Cell 1
  e01_src : C.src 0 e01 = v0
  e01_tgt : C.tgt 0 e01 = v1
  e02_src : C.src 0 e02 = v0
  e02_tgt : C.tgt 0 e02 = v2
  e03_src : C.src 0 e03 = v0
  e03_tgt : C.tgt 0 e03 = v3
  e12_src : C.src 0 e12 = v1
  e12_tgt : C.tgt 0 e12 = v2
  e13_src : C.src 0 e13 = v1
  e13_tgt : C.tgt 0 e13 = v3
  e23_src : C.src 0 e23 = v2
  e23_tgt : C.tgt 0 e23 = v3
  f012 : C.Cell 2
  f013 : C.Cell 2
  f023 : C.Cell 2
  f123 : C.Cell 2
  f012_src : C.src 1 f012 = C.comp 0 0 e12 e01 (e12_src.trans e01_tgt.symm)
  f012_tgt : C.tgt 1 f012 = e02
  f013_src : C.src 1 f013 = C.comp 0 0 e13 e01 (e13_src.trans e01_tgt.symm)
  f013_tgt : C.tgt 1 f013 = e03
  f023_src : C.src 1 f023 = C.comp 0 0 e23 e02 (e23_src.trans e02_tgt.symm)
  f023_tgt : C.tgt 1 f023 = e03
  f123_src : C.src 1 f123 = C.comp 0 0 e23 e12 (e23_src.trans e12_tgt.symm)
  f123_tgt : C.tgt 1 f123 = e13

/-- Negative tetrahedral hemisphere $f_{023} \circ_1 (\mathrm{id}(e_{23}) \circ_0 f_{012})$. -/
def BdryO3Diagram.hemiNeg {C : StrictOmegaCat} (d : BdryO3Diagram C) : C.Cell 2 :=
  let h1 : C.iterSrc 0 2 (C.idCell 1 d.e23) = C.iterTgt 0 2 d.f012 :=
    ((congrArg (C.src 0) (C.src_id 1 d.e23)).trans d.e23_src).trans
      ((congrArg (C.tgt 0) d.f012_tgt).trans d.e02_tgt).symm
  let w : C.Cell 2 := C.comp 0 1 (C.idCell 1 d.e23) d.f012 h1
  let h1t : C.src 0 (C.tgt 1 (C.idCell 1 d.e23)) = C.tgt 0 (C.tgt 1 d.f012) :=
    ((congrArg (C.src 0) (C.tgt_id 1 d.e23)).trans d.e23_src).trans
      ((congrArg (C.tgt 0) d.f012_tgt).trans d.e02_tgt).symm
  let h2 : C.src 1 d.f023 = C.tgt 1 w :=
    let hcongr : ∀ {x1 x2 y1 y2 : C.Cell 1}, x1 = x2 → y1 = y2 →
        ∀ (ha : C.src 0 x1 = C.tgt 0 y1) (hb : C.src 0 x2 = C.tgt 0 y2),
        C.comp 0 0 x1 y1 ha = C.comp 0 0 x2 y2 hb :=
      fun {_ x2 _ y2} hx hy _ hb => match x2, y2, hx, hy, hb with | _, _, rfl, rfl, _ => rfl
    d.f023_src.trans
      ((hcongr (C.tgt_id 1 d.e23).symm d.f012_tgt.symm
          (d.e23_src.trans d.e02_tgt.symm) h1t).trans
        (C.tgt_comp_succ 0 0 (C.idCell 1 d.e23) d.f012 h1 h1t).symm)
  C.comp 1 0 d.f023 w h2

/-- Positive tetrahedral hemisphere $f_{013} \circ_1 (f_{123} \circ_0 \mathrm{id}(e_{01}))$. -/
def BdryO3Diagram.hemiPos {C : StrictOmegaCat} (d : BdryO3Diagram C) : C.Cell 2 :=
  let h1 : C.iterSrc 0 2 d.f123 = C.iterTgt 0 2 (C.idCell 1 d.e01) :=
    ((congrArg (C.src 0) d.f123_src).trans
      ((C.src_comp_zero 0 d.e23 d.e12 (d.e23_src.trans d.e12_tgt.symm)).trans d.e12_src)).trans
      ((congrArg (C.tgt 0) (C.tgt_id 1 d.e01)).trans d.e01_tgt).symm
  let w : C.Cell 2 := C.comp 0 1 d.f123 (C.idCell 1 d.e01) h1
  let h1t : C.src 0 (C.tgt 1 d.f123) = C.tgt 0 (C.tgt 1 (C.idCell 1 d.e01)) :=
    ((congrArg (C.src 0) d.f123_tgt).trans d.e13_src).trans
      ((congrArg (C.tgt 0) (C.tgt_id 1 d.e01)).trans d.e01_tgt).symm
  let h2 : C.src 1 d.f013 = C.tgt 1 w :=
    let hcongr : ∀ {x1 x2 y1 y2 : C.Cell 1}, x1 = x2 → y1 = y2 →
        ∀ (ha : C.src 0 x1 = C.tgt 0 y1) (hb : C.src 0 x2 = C.tgt 0 y2),
        C.comp 0 0 x1 y1 ha = C.comp 0 0 x2 y2 hb :=
      fun {_ x2 _ y2} hx hy _ hb => match x2, y2, hx, hy, hb with | _, _, rfl, rfl, _ => rfl
    d.f013_src.trans
      ((hcongr d.f123_tgt.symm (C.tgt_id 1 d.e01).symm
          (d.e13_src.trans d.e01_tgt.symm) h1t).trans
        (C.tgt_comp_succ 0 0 d.f123 (C.idCell 1 d.e01) h1 h1t).symm)
  C.comp 1 0 d.f013 w h2

/-- Concrete $O(3)$-diagram in a strict $\omega$-category $C$:
a $\partial O(3)$-diagram together with a $3$-cell from `hemiNeg` to `hemiPos`. -/
structure Trunc2O3Diagram (C : StrictOmegaCat) where
  bdry : BdryO3Diagram C
  cell3 : C.Cell 3
  cell3_src : C.src 2 cell3 = bdry.hemiNeg
  cell3_tgt : C.tgt 2 cell3 = bdry.hemiPos

/-- Main theorem establishing the canonical colimit/coequalizer presentation of
$O(n)_{\le m}$ for all $n > m \ge 0$, recovery of the $m = 0$ and $m = 1$ examples,
the concrete $m = 2, n = 3$ tetrahedral coequalizer, and strict separation for $m = 2$. -/
theorem main :
    -- Pillar 1: Truncated globe collapse & (m+1)-coskeletality in any strict m-category
    (∀ (C : StrictOmegaCat) (m : Nat), IsMCat C m →
      (∀ u v : C.Cell m,
        (∃ x : C.Cell (m + 1), C.src m x = u ∧ C.tgt m x = v) ↔ u = v) ∧
      (∀ (u : C.Cell m) (x : C.Cell (m + 1)),
        C.src m x = u → C.tgt m x = u → x = C.idCell m u) ∧
      (∀ (k : Nat), m ≤ k → ∀ (u v : C.Cell (k + 1)),
        C.src k u = C.src k v →
        u = v ∧ ∃ x : C.Cell (k + 2),
          C.src (k + 1) x = u ∧ C.tgt (k + 1) x = v ∧
          ∀ y : C.Cell (k + 2), C.src (k + 1) y = u → C.tgt (k + 1) y = v → y = x)) ∧
    -- Pillar 2: General cellular coequalizer presentation of O(n)_{≤ m} for all n > m
    (∀ (T : SimplicialOrientalTower) (n m : Nat), m < n →
      ∀ (C : StrictOmegaCat), IsMCat C m →
        Nonempty (Bijection
          (OmegaFunctor (T.O n) C)
          { f : OmegaFunctor (T.skel n m) C //
            ∀ σ : T.Simplex n (m + 1),
              f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) })) ∧
    -- Pillar 3a: Concrete recovery of O(n)_{≤ 0} ≃ O(0)
    (∀ (C : StrictOmegaCat), IsMCat C 0 → ∀ n : Nat,
      Nonempty (Bijection (Trunc0Simplex C n) (C.Cell 0))) ∧
    -- Pillar 3b: Concrete recovery of O(n)_{≤ 1} ≃ [n] ≃ O(1) ⨿_{O(0)} ... ⨿_{O(0)} O(1)
    (∀ (C : StrictOmegaCat), IsMCat C 1 → ∀ n : Nat,
      Nonempty (Bijection (Trunc1Simplex C n) (SpineChain C n))) ∧
    -- Pillar 4a: Concrete m = 2, n = 3 tetrahedral coequalizer presentation
    (∀ (C : StrictOmegaCat), IsMCat C 2 →
      Nonempty (Bijection
        (Trunc2O3Diagram C)
        { d : BdryO3Diagram C // d.hemiNeg = d.hemiPos })) ∧
    -- Pillar 4b: Strict separation for m = 2 (sk_2(O(3)) ≠ O(3)_{≤ 2})
    (∃ (C : StrictOmegaCat), IsMCat C 2 ∧
      ∃ d : BdryO3Diagram C, d.hemiNeg ≠ d.hemiPos) := by
  sorry

end OMA.S_mo_445744

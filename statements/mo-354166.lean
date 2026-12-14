import Mathlib.Init

/-!
# Simplicial model for LBG // S^1 for a finite group G (MathOverflow 354166)

For a group `G` and an element `g : G` of exact finite order `k >= 1`, the cyclic
subgroup `<g>` is central in the centralizer `C_G(g)`, yielding a central extension
`1 -> Z/kZ -> C_G(g) -> Q -> 1` with `Q = C_G(g)/<g>` classified by a normalized
2-cocycle `omega : B Q -> B^2(Z/kZ)`.

Fiorenza's candidate simplicial model `M_[g]` is the simplicial homotopy pullback of
`B Q --omega--> B^2(Z/kZ) <--mod k-- B^2 Z`. On the other hand, the component `[g]`
of the Borel homotopy quotient `LBG // S^1 = (B C_G(g)) // B Z` is modeled by the
Duskin nerve of the central crossed module `Z --(m |-> g^m)--> C_G(g)`.

We formalize both simplicial sets and state:
1. The extension 2-cocycle induces a simplicial map `B Q -> B^2(Z/kZ)`.
2. Fiorenza's homotopy pullback `M_[g]` is strictly isomorphic as a simplicial set
   to the Borel quotient Duskin nerve, compatibly with the projections to `B^2 Z`.
3. The strict fiber of `M_[g] -> B^2 Z` over `0` is strictly isomorphic as a
   simplicial set to `B C_G(g)`.
4. For the identity element `g = 1` (order `k = 1`), `M_[1]` splits strictly as the
   simplicial product `B G x B^2 Z`.
5. The fundamental group `pi_1(M_[g])` (1-simplices modulo 2-simplex homotopy) is
   in canonical bijection with `Q`, and `pi_2(M_[g])` (2-simplices with trivial
   boundary) is in canonical bijection with `Z` (via `k Z`).
-/

namespace OMA.S_mo_354166

/-- An abstract group structure in `Type`. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Natural-number power in a group. -/
def npow (G : Grp) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul (npow G x n) x

/-- Integer power in a group. -/
def zpow (G : Grp) (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => npow G x n
  | Int.negSucc n => G.inv (npow G x (n + 1))

/-- An element `g` has exact finite order `k >= 1` in `G`. -/
def HasExactOrder (G : Grp) (g : G.Carrier) (k : Nat) : Prop :=
  1 ≤ k ∧ ∀ m : Int, zpow G g m = G.one ↔ (k : Int) ∣ m

/-- The centralizer subgroup `C_G(g)` of `g` in `G`. -/
def centralizerGrp (G : Grp) (g : G.Carrier) : Grp where
  Carrier := { x : G.Carrier // G.mul g x = G.mul x g }
  mul x y := ⟨G.mul x.1 y.1, by
    rw [← G.mul_assoc, x.2, G.mul_assoc, y.2, ← G.mul_assoc]⟩
  one := ⟨G.one, by rw [G.mul_one, G.one_mul]⟩
  inv x := ⟨G.inv x.1, by
    have h1 : G.mul (G.inv x.1) (G.mul g x.1) = G.mul (G.inv x.1) (G.mul x.1 g) :=
      congrArg (G.mul (G.inv x.1)) x.2
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
    have h2 : G.mul (G.mul (G.mul (G.inv x.1) g) x.1) (G.inv x.1) = G.mul g (G.inv x.1) :=
      congrArg (fun t => G.mul t (G.inv x.1)) h1
    rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one] at h2
    exact h2.symm⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (G.one_mul a.1)
  mul_one a := Subtype.ext (G.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (G.inv_mul_cancel a.1)
  mul_inv_cancel a := Subtype.ext (G.mul_inv_cancel a.1)

/-- The element `g` viewed inside its own centralizer `C_G(g)`. -/
def centGen (G : Grp) (g : G.Carrier) : (centralizerGrp G g).Carrier :=
  ⟨g, rfl⟩

/-- A central extension `1 -> <g> -> C -> Q -> 1` with normalized section and coordinate map. -/
structure CentralExtData (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp) where
  proj : C.Carrier → Q.Carrier
  proj_one : proj C.one = Q.one
  proj_mul : ∀ x y, proj (C.mul x y) = Q.mul (proj x) (proj y)
  proj_gen : proj g = Q.one
  sect : Q.Carrier → C.Carrier
  sect_one : sect Q.one = C.one
  proj_sect : ∀ q, proj (sect q) = q
  coord : C.Carrier → Fin k
  decomp : ∀ x, x = C.mul (zpow C g (coord x).val) (sect (proj x))

/-- The normalized 2-cocycle `omega : Q x Q -> Z/kZ` associated to a section. -/
def extCocycle (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (q1 q2 : Q.Carrier) : Fin k :=
  ext.coord (C.mul (ext.sect q1) (ext.sect q2))

/-- An order-preserving map `[m] -> [n]` in the simplex category `Delta`. -/
structure SimplexMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j, i ≤ j → fn i ≤ fn j

/-- A simplicial set (contravariant functor `Delta^op -> Set`). -/
structure SSet where
  Simplex : Nat → Type
  map : ∀ {m n}, SimplexMap m n → Simplex n → Simplex m
  map_id : ∀ {n} (x : Simplex n), map ⟨id, fun _ _ h => h⟩ x = x
  map_comp : ∀ {k m n} (f : SimplexMap k m) (g : SimplexMap m n) (x : Simplex n),
    map ⟨fun i => g.fn (f.fn i), fun _ _ h => g.mono _ _ (f.mono _ _ h)⟩ x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SSetMap (X Y : SSet) where
  app : ∀ n, X.Simplex n → Y.Simplex n
  nat : ∀ {m n} (f : SimplexMap m n) (x : X.Simplex n),
    app m (X.map f x) = Y.map f (app n x)

/-- A strict isomorphism of simplicial sets. -/
structure SSetIso (X Y : SSet) where
  toMap : SSetMap X Y
  invMap : SSetMap Y X
  left_inv : ∀ n (x : X.Simplex n), invMap.app n (toMap.app n x) = x
  right_inv : ∀ n (y : Y.Simplex n), toMap.app n (invMap.app n y) = y

/-- An `n`-simplex of the classifying simplicial set `B H` (labels on 1-faces `i <= j`). -/
structure ClassifyingSimplex (H : Grp) (n : Nat) where
  val : ∀ (i j : Fin (n + 1)), i ≤ j → H.Carrier
  diag : ∀ i, val i i (Nat.le_refl _) = H.one
  comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    H.mul (val i j hij) (val j l hjl) = val i l (Nat.le_trans hij hjl)

/-- The classifying simplicial set `B H` (nerve of the one-object groupoid). -/
def classifyingSSet (H : Grp) : SSet where
  Simplex := ClassifyingSimplex H
  map f x :=
    { val := fun i j hij => x.val (f.fn i) (f.fn j) (f.mono i j hij)
      diag := fun i => x.diag (f.fn i)
      comp := fun i j l hij hjl =>
        x.comp (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- An `n`-simplex of the Dold-Kan 2-groupoid nerve `B^2 Z` (labels on 2-faces `i <= j <= l`). -/
structure B2IntSimplex (n : Nat) where
  val : ∀ (i j l : Fin (n + 1)), i ≤ j → j ≤ l → Int
  norm_left : ∀ i j (hij : i ≤ j), val i i j (Nat.le_refl _) hij = 0
  norm_right : ∀ i j (hij : i ≤ j), val i j j hij (Nat.le_refl _) = 0
  cocycle : ∀ i j l r (hij : i ≤ j) (hjl : j ≤ l) (hlr : l ≤ r),
    val j l r hjl hlr - val i l r (Nat.le_trans hij hjl) hlr +
    val i j r hij (Nat.le_trans hjl hlr) - val i j l hij hjl = 0

/-- The simplicial set `B^2 Z` (Dold-Kan nerve of `Z[2]`). -/
def b2IntSSet : SSet where
  Simplex := B2IntSimplex
  map f x :=
    { val := fun i j l hij hjl => x.val (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl)
      norm_left := fun i j hij => x.norm_left (f.fn i) (f.fn j) (f.mono i j hij)
      norm_right := fun i j hij => x.norm_right (f.fn i) (f.fn j) (f.mono i j hij)
      cocycle := fun i j l r hij hjl hlr =>
        x.cocycle (f.fn i) (f.fn j) (f.fn l) (f.fn r)
          (f.mono i j hij) (f.mono j l hjl) (f.mono l r hlr) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- An `n`-simplex of the Dold-Kan 2-groupoid nerve `B^2(Z/kZ)`. -/
structure B2ZModSimplex (k n : Nat) where
  val : ∀ (i j l : Fin (n + 1)), i ≤ j → j ≤ l → Fin k
  norm_left : ∀ i j (hij : i ≤ j), (val i i j (Nat.le_refl _) hij).val = 0
  norm_right : ∀ i j (hij : i ≤ j), (val i j j hij (Nat.le_refl _)).val = 0
  cocycle : ∀ i j l r (hij : i ≤ j) (hjl : j ≤ l) (hlr : l ≤ r),
    ((val j l r hjl hlr).val + (val i j r hij (Nat.le_trans hjl hlr)).val) % k =
    ((val i l r (Nat.le_trans hij hjl) hlr).val + (val i j l hij hjl).val) % k

/-- The simplicial set `B^2(Z/kZ)`. -/
def b2ZModSSet (k : Nat) : SSet where
  Simplex := B2ZModSimplex k
  map f x :=
    { val := fun i j l hij hjl => x.val (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl)
      norm_left := fun i j hij => x.norm_left (f.fn i) (f.fn j) (f.mono i j hij)
      norm_right := fun i j hij => x.norm_right (f.fn i) (f.fn j) (f.mono i j hij)
      cocycle := fun i j l r hij hjl hlr =>
        x.cocycle (f.fn i) (f.fn j) (f.fn l) (f.fn r)
          (f.mono i j hij) (f.mono j l hjl) (f.mono l r hlr) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- An `n`-simplex of the Borel homotopy quotient model `N(Z -> C)` (Duskin nerve). -/
structure BorelQuotSimplex (C : Grp) (g : C.Carrier) (n : Nat) where
  edge : ∀ (i j : Fin (n + 1)), i ≤ j → C.Carrier
  edge_diag : ∀ i, edge i i (Nat.le_refl _) = C.one
  face : B2IntSimplex n
  compat : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    C.mul (edge i j hij) (edge j l hjl) =
    C.mul (zpow C g (face.val i j l hij hjl)) (edge i l (Nat.le_trans hij hjl))

/-- The Duskin nerve modeling the Borel homotopy quotient `(B C) // B Z`. -/
def borelQuotSSet (C : Grp) (g : C.Carrier) : SSet where
  Simplex := BorelQuotSimplex C g
  map f x :=
    { edge := fun i j hij => x.edge (f.fn i) (f.fn j) (f.mono i j hij)
      edge_diag := fun i => x.edge_diag (f.fn i)
      face := b2IntSSet.map f x.face
      compat := fun i j l hij hjl =>
        x.compat (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The canonical projection `N(Z -> C) -> B^2 Z`. -/
def borelProj (C : Grp) (g : C.Carrier) : SSetMap (borelQuotSSet C g) b2IntSSet where
  app _ x := x.face
  nat _ _ := rfl

/-- An `n`-simplex of Fiorenza's homotopy pullback `B Q x^h_{B^2(Z/kZ)} B^2 Z`. -/
structure FiorenzaPullbackSimplex (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) (n : Nat) where
  base : ClassifyingSimplex Q n
  face : B2IntSimplex n
  eta : ∀ (i j : Fin (n + 1)), i ≤ j → Fin k
  eta_diag : ∀ i, (eta i i (Nat.le_refl _)).val = 0
  homotopy : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    (face.val i j l hij hjl + ((eta i l (Nat.le_trans hij hjl)).val : Int)) % (k : Int) =
    ((((extCocycle C g k Q ext (base.val i j hij) (base.val j l hjl)).val +
      (eta i j hij).val + (eta j l hjl).val : Nat) : Int)) % (k : Int)

/-- Fiorenza's simplicial homotopy pullback model `M_[g]`. -/
def fiorenzaPullbackSSet (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) : SSet where
  Simplex := FiorenzaPullbackSimplex C g k Q ext
  map f x :=
    { base := (classifyingSSet Q).map f x.base
      face := b2IntSSet.map f x.face
      eta := fun i j hij => x.eta (f.fn i) (f.fn j) (f.mono i j hij)
      eta_diag := fun i => x.eta_diag (f.fn i)
      homotopy := fun i j l hij hjl =>
        x.homotopy (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The canonical projection `M_[g] -> B^2 Z`. -/
def fiorenzaProjB2Z (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) :
    SSetMap (fiorenzaPullbackSSet C g k Q ext) b2IntSSet where
  app _ x := x.face
  nat _ _ := rfl

/-- The strict fiber of a simplicial map `p : X -> B^2 Z` over `0`. -/
def fiberOverZeroSSet (X : SSet) (p : SSetMap X b2IntSSet) : SSet where
  Simplex n := { x : X.Simplex n // ∀ i j l hij hjl, (p.app n x).val i j l hij hjl = 0 }
  map f x := ⟨X.map f x.1, fun i j l hij hjl => by
    have hnat := p.nat f x.1
    have hval := congrArg (fun s => s.val i j l hij hjl) hnat
    rw [hval]
    exact x.2 (f.fn i) (f.fn j) (f.fn l) (f.mono i j hij) (f.mono j l hjl)⟩
  map_id x := Subtype.ext (X.map_id x.1)
  map_comp f g x := Subtype.ext (X.map_comp f g x.1)

/-- The Cartesian product of two simplicial sets. -/
def prodSSet (X Y : SSet) : SSet where
  Simplex n := X.Simplex n × Y.Simplex n
  map f x := (X.map f x.1, Y.map f x.2)
  map_id x := Prod.ext (X.map_id x.1) (Y.map_id x.2)
  map_comp f g x := Prod.ext (X.map_comp f g x.1) (Y.map_comp f g x.2)

/-- Two 1-simplices of `M_[g]` are homotopic if they bound a 2-simplex whose third edge is trivial. -/
def RelHomotopic1 (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q)
    (x y : FiorenzaPullbackSimplex C g k Q ext 1) : Prop :=
  ∃ sigma : FiorenzaPullbackSimplex C g k Q ext 2,
    sigma.base.val 0 1 (Nat.zero_le _) = x.base.val 0 1 (Nat.zero_le _) ∧
    sigma.eta 0 1 (Nat.zero_le _) = x.eta 0 1 (Nat.zero_le _) ∧
    sigma.base.val 0 2 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _) ∧
    sigma.eta 0 2 (Nat.zero_le _) = y.eta 0 1 (Nat.zero_le _) ∧
    sigma.base.val 1 2 (Nat.le_succ _) = Q.one ∧
    (sigma.eta 1 2 (Nat.le_succ _)).val = 0

/-- A 2-simplex of `M_[g]` with trivial 1-skeleton boundary (representing an element of `pi_2`). -/
def Spherical2Simplex (C : Grp) (g : C.Carrier) (k : Nat) (Q : Grp)
    (ext : CentralExtData C g k Q) : Type :=
  { sigma : FiorenzaPullbackSimplex C g k Q ext 2 //
    (∀ i j hij, sigma.base.val i j hij = Q.one) ∧
    (∀ i j hij, (sigma.eta i j hij).val = 0) }

/-- Main theorem (MathOverflow 354166): Fiorenza's simplicial homotopy pullback `M_[g]`
is a genuine simplicial model for the `[g]`-component of `LBG // S^1`. -/
theorem main :
    ∀ (G : Grp) (g : G.Carrier) (k : Nat) (Q : Grp)
      (hord : HasExactOrder G g k)
      (ext : CentralExtData (centralizerGrp G g) (centGen G g) k Q),
      -- 1. The extension 2-cocycle defines a simplicial map `B Q -> B^2(Z/kZ)`.
      (∃ omegaMap : SSetMap (classifyingSSet Q) (b2ZModSSet k),
        ∀ n (q : ClassifyingSimplex Q n) (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l),
          (omegaMap.app n q).val i j l hij hjl =
          extCocycle (centralizerGrp G g) (centGen G g) k Q ext
            (q.val i j hij) (q.val j l hjl)) ∧
      -- 2. Fiorenza's homotopy pullback `M_[g]` is strictly isomorphic as a simplicial set
      --    to the Borel homotopy quotient Duskin nerve `(B C_G(g)) // B Z` over `B^2 Z`.
      (∃ iso : SSetIso
          (fiorenzaPullbackSSet (centralizerGrp G g) (centGen G g) k Q ext)
          (borelQuotSSet (centralizerGrp G g) (centGen G g)),
        ∀ n x,
          (borelProj (centralizerGrp G g) (centGen G g)).app n (iso.toMap.app n x) =
          (fiorenzaProjB2Z (centralizerGrp G g) (centGen G g) k Q ext).app n x) ∧
      -- 3. The strict fiber of `M_[g] -> B^2 Z` over `0` is isomorphic to `B C_G(g)`.
      Nonempty (SSetIso
        (fiberOverZeroSSet
          (fiorenzaPullbackSSet (centralizerGrp G g) (centGen G g) k Q ext)
          (fiorenzaProjB2Z (centralizerGrp G g) (centGen G g) k Q ext))
        (classifyingSSet (centralizerGrp G g))) ∧
      -- 4. For the identity component `g = 1`, `M_[1]` splits strictly as `B G x B^2 Z`.
      (g = G.one →
        Nonempty (SSetIso
          (fiorenzaPullbackSSet (centralizerGrp G g) (centGen G g) k Q ext)
          (prodSSet (classifyingSSet G) b2IntSSet))) ∧
      -- 5. `pi_1(M_[g])` is canonically isomorphic to `Q = C_G(g)/<g>`.
      ((∀ q : Q.Carrier, ∃ x : FiorenzaPullbackSimplex (centralizerGrp G g) (centGen G g) k Q ext 1,
          x.base.val 0 1 (Nat.zero_le _) = q) ∧
       (∀ x y : FiorenzaPullbackSimplex (centralizerGrp G g) (centGen G g) k Q ext 1,
          RelHomotopic1 (centralizerGrp G g) (centGen G g) k Q ext x y ↔
          x.base.val 0 1 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _))) ∧
      -- 6. `pi_2(M_[g])` (spherical 2-simplices) is in canonical bijection with `Z` via `k Z`.
      (∃ (toInt : Spherical2Simplex (centralizerGrp G g) (centGen G g) k Q ext → Int)
         (ofInt : Int → Spherical2Simplex (centralizerGrp G g) (centGen G g) k Q ext),
        (∀ s, ofInt (toInt s) = s) ∧
        (∀ n, toInt (ofInt n) = n) ∧
        (∀ s, s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) = (k : Int) * toInt s)) := by
  sorry

end OMA.S_mo_354166

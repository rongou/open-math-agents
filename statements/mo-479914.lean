import Mathlib.Logic.Basic

namespace OMA.S_mo_479914

/-!
# Weil Restriction of Disjoint Unions, Finite Point Sets, and Affine Spaces (MO 479914)

For a finite separable extension `k'/k` with Galois closure `L/k`, Galois group `G = Gal(L/k)`,
and `H = Gal(L/k') ≤ G`, Grothendieck's Galois equivalence identifies finite étale `k`-schemes
with finite `G`-sets, and Weil restriction `R_{k'/k}` corresponds to the right adjoint
`Coind_H^G` of restriction `Res_H^G`.

This formalization establishes:
1. **Universal Property & Orbit-Stabilizer Decomposition**:
   - `Coind_H^G(T)` is the exact right adjoint to `Res_H^G` on `G`-sets.
   - When `T = I` carries the trivial `H`-action (corresponding to a disjoint union
     `⨆_{i ∈ I} Spec(k')`), `Coind_H^G(I)` is canonically `G`-isomorphic to the exponential
     `G`-set `LeftCoset G H → I`.
   - Every orbit `G · f` in any `G`-set is `G`-equivariantly isomorphic to the left coset
     space `LeftCoset G (Stab_G(f))`, confirming that each connected component `Y_O` of
     `R_{k'/k}(⨆_{i=1}^r Spec(k'))` is `Spec(L^{Stab_G(f)})`.
2. **Complete Concrete Decompositions for Quadratic `C_2` and Cubic `S_3`**:
   - For `G = C_2` acting on `Bool → Fin 2` (`r = 2` points), the 4 geometric points partition
     into exactly 3 orbits of sizes `(1, 1, 2)` and stabilizer orders `(2, 2, 1)`, yielding
     `Spec(k) ⊔ Spec(k) ⊔ Spec(k')`.
   - For `G = S_3` acting on `Fin 3 → Fin 3` (`r = 3` points), the 27 geometric points
     partition into exactly 10 orbits: 3 constant orbits (`Y_111, Y_222, Y_333`, size 1,
     stabilizer order 6, i.e. `Spec(k)`), 6 two-of-a-kind orbits (including `Y_112`, size 3,
     stabilizer order 2, i.e. `Spec(k')`), and 1 all-distinct orbit (`Y_123`, size 6,
     stabilizer order 1, i.e. `Spec(L)`), totaling `3*1 + 6*3 + 1*6 = 27`.
3. **Affine Spaces `X'_i = A^{d_i}_{k'}` & Weil Restriction Dimension Formula**:
   - The total fiber dimension `D(f) = ∑_{σ} d_{f(σ)}` is `G`-invariant on every orbit.
   - Functorially for every coefficient type `B`, `(Fin d → Fin n → B) ≃ (Fin (n * d) → B)`
     naturally in maps `B → B'`, witnessing `R_{K/k}(A^d_K) ≅ A^{n d}_k`.
   - On the `S_3` cubic strata, `Y_111`, `Y_112`, `Y_123` have affine dimensions
     `3 * d 0`, `2 * d 0 + d 1`, and `d 0 + d 1 + d 2` over `k`, `k'`, `L` respectively.
-/

/-! ### Part 1: Concrete Groups, Actions, Coinduction, and Coset-Orbit Equivalence -/

/-- A concrete group structure on a carrier type. -/
structure FinGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A subgroup of a `FinGroup` given by a closed predicate. -/
structure Subgroup (G : FinGroup) where
  mem : G.carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- A left group action of `G` on a type `X`. -/
structure GAction (G : FinGroup) (X : Type) where
  act : G.carrier → X → X
  one_act : ∀ x, act G.one x = x
  mul_act : ∀ g1 g2 x, act (G.mul g1 g2) x = act g1 (act g2 x)

/-- A left action of a subgroup `H ≤ G` on a type `T`. -/
structure SubgroupAction (G : FinGroup) (H : Subgroup G) (T : Type) where
  act : (h : G.carrier) → H.mem h → T → T
  one_act : ∀ t, act G.one H.one_mem t = t
  mul_act : ∀ {h1 h2} (hh1 : H.mem h1) (hh2 : H.mem h2) (t : T),
    act (G.mul h1 h2) (H.mul_mem hh1 hh2) t = act h1 hh1 (act h2 hh2 t)

/-- Equivariant map between two `G`-sets. -/
structure GMap {G : FinGroup} {X Y : Type} (A : GAction G X) (B : GAction G Y) where
  toFun : X → Y
  map_act : ∀ g x, toFun (A.act g x) = B.act g (toFun x)

/-- Equivariant map between two `H`-sets. -/
structure HMap {G : FinGroup} {H : Subgroup G} {X Y : Type}
    (A : SubgroupAction G H X) (B : SubgroupAction G H Y) where
  toFun : X → Y
  map_act : ∀ {h} (hh : H.mem h) (x : X), toFun (A.act h hh x) = B.act h hh (toFun x)

/-- A `G`-equivariant bijection between two `G`-sets. -/
structure GEquiv {G : FinGroup} {X Y : Type} (A : GAction G X) (B : GAction G Y) where
  toMap : GMap A B
  invMap : GMap B A
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

/-- Restriction of a `G`-action to a subgroup `H ≤ G`. -/
def resHAction (G : FinGroup) (H : Subgroup G) {S : Type} (A : GAction G S) :
    SubgroupAction G H S where
  act := fun h _ s => A.act h s
  one_act := A.one_act
  mul_act := fun _ _ s => A.mul_act _ _ s

/-- Trivial `H`-action on a set `I` (modeling a disjoint union of `|I|` copies of `Spec(k')`). -/
def trivHAction (G : FinGroup) (H : Subgroup G) (I : Type) : SubgroupAction G H I where
  act := fun _ _ i => i
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl

/-- Coinduction (Weil restriction on `G`-sets): `H`-equivariant maps `G → T`
satisfying `f (g * h) = h⁻¹ · f g`. -/
def CoindH (G : FinGroup) (H : Subgroup G) {T : Type} (B : SubgroupAction G H T) : Type :=
  { f : G.carrier → T //
    ∀ (g h : G.carrier) (hh : H.mem h),
      f (G.mul g h) = B.act (G.inv h) (H.inv_mem hh) (f g) }

/-- Left-coset equivalence relation on `G` modulo a subgroup `H`: `g1 H = g2 H`. -/
def LeftCosetRel (G : FinGroup) (H : Subgroup G) (g1 g2 : G.carrier) : Prop :=
  H.mem (G.mul (G.inv g2) g1)

/-- Left coset space `G / H`. -/
def LeftCoset (G : FinGroup) (H : Subgroup G) : Type :=
  Quot (LeftCosetRel G H)

/-- Canonical quotient projection `G → G / H`. -/
def mkCoset (G : FinGroup) (H : Subgroup G) (g : G.carrier) : LeftCoset G H :=
  Quot.mk (LeftCosetRel G H) g

/-- Predicate asserting that `A` is the canonical left-translation `G`-action on `G / H`. -/
def IsLeftCosetAction (G : FinGroup) (H : Subgroup G) (A : GAction G (LeftCoset G H)) : Prop :=
  ∀ g1 g2, A.act g1 (mkCoset G H g2) = mkCoset G H (G.mul g1 g2)

/-- Predicate asserting that `A` is the canonical left-translation action `(g · f)(x) = f(g⁻¹ * x)`
on `CoindH G H B`. -/
def IsCoindHAction (G : FinGroup) (H : Subgroup G) {T : Type} (B : SubgroupAction G H T)
    (A : GAction G (CoindH G H B)) : Prop :=
  ∀ g f x, (A.act g f).val x = f.val (G.mul (G.inv g) x)

/-- Predicate asserting that `E` is the exponential action `(g · f)(σ) = f(g⁻¹ · σ)` on `Σ → I`. -/
def IsExpAction (G : FinGroup) {Emb : Type} (actE : GAction G Emb) (I : Type)
    (E : GAction G (Emb → I)) : Prop :=
  ∀ g f σ, E.act g f σ = f (actE.act (G.inv g) σ)

/-- Two elements of a `G`-set lie in the same `G`-orbit. -/
def InSameOrbit {G : FinGroup} {X : Type} (A : GAction G X) (x y : X) : Prop :=
  ∃ g : G.carrier, A.act g x = y

/-- The orbit subtype `G · x` inside a `G`-set `X`. -/
def OrbitSub {G : FinGroup} {X : Type} (A : GAction G X) (x : X) : Type :=
  { y : X // InSameOrbit A x y }

/-- Predicate asserting that `O` is the restricted `G`-action on the orbit `G · x`. -/
def IsOrbitAction {G : FinGroup} {X : Type} (A : GAction G X) (x : X)
    (O : GAction G (OrbitSub A x)) : Prop :=
  ∀ g y, (O.act g y).val = A.act g y.val

/-! ### Part 2: Concrete Quadratic `C_2` and Cubic `S_3` Groups and Orbit Decompositions -/

/-- The cyclic group `C_2` on `Bool` with `xor`. -/
def c2Group : FinGroup where
  carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- Regular action of `C_2` on `Bool` (the 2 embeddings of a quadratic extension `k'/k`). -/
def c2RegAction : GAction c2Group Bool where
  act := xor
  one_act := fun b => by cases b <;> rfl
  mul_act := fun g1 g2 b => by cases g1 <;> cases g2 <;> cases b <;> rfl

/-- Concrete action of `S_3` (encoded by `Fin 6`) on `Fin 3`:
`0 = id`, `1 = (0 1)`, `2 = (1 2)`, `3 = (0 2)`, `4 = (0 1 2)`, `5 = (0 2 1)`. -/
def s3Apply (g : Fin 6) (x : Fin 3) : Fin 3 :=
  match g.val, x.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, _ => ⟨2, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, _ => ⟨2, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, _ => ⟨1, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨1, by decide⟩ | 3, _ => ⟨0, by decide⟩
  | 4, 0 => ⟨1, by decide⟩ | 4, 1 => ⟨2, by decide⟩ | 4, _ => ⟨0, by decide⟩
  | _, 0 => ⟨2, by decide⟩ | _, 1 => ⟨0, by decide⟩ | _, _ => ⟨1, by decide⟩

/-- Composition table for `S_3` matching `s3Apply (s3Mul g1 g2) x = s3Apply g1 (s3Apply g2 x)`. -/
def s3Mul (g1 g2 : Fin 6) : Fin 6 :=
  match g1.val, g2.val with
  | 0, _ => g2
  | _, 0 => g1
  | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨4, by decide⟩ | 1, 3 => ⟨5, by decide⟩
  | 1, 4 => ⟨2, by decide⟩ | 1, _ => ⟨3, by decide⟩
  | 2, 1 => ⟨5, by decide⟩ | 2, 2 => ⟨0, by decide⟩ | 2, 3 => ⟨4, by decide⟩
  | 2, 4 => ⟨3, by decide⟩ | 2, _ => ⟨1, by decide⟩
  | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨5, by decide⟩ | 3, 3 => ⟨0, by decide⟩
  | 3, 4 => ⟨1, by decide⟩ | 3, _ => ⟨2, by decide⟩
  | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨1, by decide⟩ | 4, 3 => ⟨2, by decide⟩
  | 4, 4 => ⟨5, by decide⟩ | 4, _ => ⟨0, by decide⟩
  | _, 1 => ⟨2, by decide⟩ | _, 2 => ⟨3, by decide⟩ | _, 3 => ⟨1, by decide⟩
  | _, 4 => ⟨0, by decide⟩ | _, _ => ⟨4, by decide⟩

/-- Inverse in `S_3`: swaps the two 3-cycles `4 ↔ 5`, fixes involutions and `0`. -/
def s3Inv (g : Fin 6) : Fin 6 :=
  match g.val with
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | _ => g

/-- Predicate asserting that `G` is the concrete symmetric group `S_3` on `Fin 6`. -/
def IsS3Group (G : FinGroup) : Prop :=
  ∃ e : G.carrier = Fin 6,
    e ▸ G.one = ⟨0, by decide⟩ ∧
    (∀ a b, e ▸ G.mul (e.symm ▸ a) (e.symm ▸ b) = s3Mul a b) ∧
    (∀ a, e ▸ G.inv (e.symm ▸ a) = s3Inv a)

/-- The 3 orbit representatives for `C_2` acting on `Bool → Fin 2` (`r = 2` points). -/
def c2OrbitRep (k : Fin 3) (b : Bool) : Fin 2 :=
  match k.val, b with
  | 0, _ => ⟨0, by decide⟩
  | 1, _ => ⟨1, by decide⟩
  | _, false => ⟨0, by decide⟩
  | _, true => ⟨1, by decide⟩

/-- The 10 orbit representatives for `S_3` acting on `Fin 3 → Fin 3` (`r = 3` points):
`0..2` are constant (`Y_111, Y_222, Y_333`), `3..8` are two-of-a-kind (with `3` = `Y_112`),
and `9` is all-distinct (`Y_123`). -/
def s3OrbitRep (k : Fin 10) (i : Fin 3) : Fin 3 :=
  match k.val, i.val with
  | 0, _ => ⟨0, by decide⟩
  | 1, _ => ⟨1, by decide⟩
  | 2, _ => ⟨2, by decide⟩
  | 3, 2 => ⟨1, by decide⟩ | 3, _ => ⟨0, by decide⟩
  | 4, 2 => ⟨2, by decide⟩ | 4, _ => ⟨0, by decide⟩
  | 5, 2 => ⟨0, by decide⟩ | 5, _ => ⟨1, by decide⟩
  | 6, 2 => ⟨2, by decide⟩ | 6, _ => ⟨1, by decide⟩
  | 7, 2 => ⟨0, by decide⟩ | 7, _ => ⟨2, by decide⟩
  | 8, 2 => ⟨1, by decide⟩ | 8, _ => ⟨2, by decide⟩
  | _, 0 => ⟨0, by decide⟩ | _, 1 => ⟨1, by decide⟩ | _, _ => ⟨2, by decide⟩

/-- Count of elements in `Fin n` satisfying a decidable predicate. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Finite sum of natural numbers indexed by `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Expected stabilizer order for each of the 10 `S_3`-orbits on `Fin 3 → Fin 3`. -/
def s3ExpectedStabOrder (k : Fin 10) : Nat :=
  if k.val < 3 then 6 else if k.val < 9 then 2 else 1

/-- Expected orbit size for each of the 10 `S_3`-orbits on `Fin 3 → Fin 3`. -/
def s3ExpectedOrbitSize (k : Fin 10) : Nat :=
  if k.val < 3 then 1 else if k.val < 9 then 3 else 6

/-! ### Part 3: Affine Spaces `X'_i = A^{d_i}_{k'}` and Weil Restriction Dimension Formula -/

/-- Total affine-space dimension `D(f) = ∑_{σ : Fin n} d(f(σ))` of the product stratum
`∏_σ A^{d(f(σ))}` over the Galois closure. -/
def fiberDim (n r : Nat) (d : Fin r → Nat) (f : Fin n → Fin r) : Nat :=
  sumFin n (fun i => d (f i))

/-- Main theorem combining the general Weil restriction adjunction and orbit-stabilizer
decomposition, the complete concrete `C_2` (quadratic) and `S_3` (cubic) orbit classifications,
and the affine-space Weil restriction dimension formula. -/
theorem main :
    -- Part 1a: Exact right-adjoint universal property `Hom_G(S, Coind_H^G(T)) ≃ Hom_H(Res_H^G(S), T)`
    (∀ (G : FinGroup) (H : Subgroup G) (S T : Type)
       (A : GAction G S) (B : SubgroupAction G H T),
       ∃ (C : GAction G (CoindH G H B))
         (toH : GMap A C → HMap (resHAction G H A) B)
         (ofH : HMap (resHAction G H A) B → GMap A C),
         IsCoindHAction G H B C ∧
         (∀ φ, ofH (toH φ) = φ) ∧
         (∀ ψ, toH (ofH ψ) = ψ)) ∧
    -- Part 1b: For trivial `H`-action `I`, `Coind_H^G(I) ≅ (G/H → I)` as `G`-sets,
    -- and every orbit `G · x` is `G`-equivariantly isomorphic to `G / Stab_G(x)`
    (∀ (G : FinGroup) (H : Subgroup G) (I : Type),
       ∃ (C : GAction G (CoindH G H (trivHAction G H I)))
         (L : GAction G (LeftCoset G H))
         (E : GAction G (LeftCoset G H → I))
         (e : GEquiv C E),
         IsCoindHAction G H (trivHAction G H I) C ∧
         IsLeftCosetAction G H L ∧
         IsExpAction G L I E ∧
         ∀ f g, e.toMap.toFun f (mkCoset G H g) = f.val g) ∧
    (∀ (G : FinGroup) (X : Type) (A : GAction G X) (x : X),
       ∃ (Stab : Subgroup G)
         (L : GAction G (LeftCoset G Stab))
         (O : GAction G (OrbitSub A x))
         (φ : GMap L O),
         (∀ g, Stab.mem g ↔ A.act g x = x) ∧
         IsLeftCosetAction G Stab L ∧
         IsOrbitAction A x O ∧
         (∀ u v, φ.toFun u = φ.toFun v → u = v) ∧
         (∀ y, ∃ u, φ.toFun u = y) ∧
         ∀ g, (φ.toFun (mkCoset G Stab g)).val = A.act g x) ∧
    -- Part 2a: Concrete quadratic `C_2` decomposition of `R_{k'/k}(Spec(k') ⊔ Spec(k'))`
    -- into 3 orbits of sizes `(1, 1, 2)` and stabilizer orders `(2, 2, 1)`
    (∃ E : GAction c2Group (Bool → Fin 2),
       IsExpAction c2Group c2RegAction (Fin 2) E ∧
       (∀ f : Bool → Fin 2, ∃ k : Fin 3, InSameOrbit E (c2OrbitRep k) f) ∧
       (∀ k1 k2 : Fin 3, InSameOrbit E (c2OrbitRep k1) (c2OrbitRep k2) → k1 = k2) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨0, by decide⟩) = c2OrbitRep ⟨0, by decide⟩) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨1, by decide⟩) = c2OrbitRep ⟨1, by decide⟩) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨2, by decide⟩) = c2OrbitRep ⟨2, by decide⟩ ↔ g = false)) ∧
    -- Part 2b: Concrete cubic `S_3` decomposition of `R_{k'/k}(P_1 ⊔ P_2 ⊔ P_3)` into
    -- 10 orbits: 3 of size 1 (`Spec(k)`), 6 of size 3 (`Spec(k')`, incl. `Y_112`),
    -- and 1 of size 6 (`Spec(L)`, `Y_123`), with `∑ orbitSize = 27`
    (∃ (G : FinGroup) (act3 : GAction G (Fin 3)) (E : GAction G (Fin 3 → Fin 3))
       (eG : G.carrier = Fin 6),
       IsS3Group G ∧
       (∀ g i, act3.act (eG.symm ▸ g) i = s3Apply g i) ∧
       IsExpAction G act3 (Fin 3) E ∧
       (∀ f : Fin 3 → Fin 3, ∃ k : Fin 10, InSameOrbit E (s3OrbitRep k) f) ∧
       (∀ k1 k2 : Fin 10, InSameOrbit E (s3OrbitRep k1) (s3OrbitRep k2) → k1 = k2) ∧
       (∀ k : Fin 10,
         countFin 6 (fun g =>
           decide (∀ i : Fin 3, E.act (eG.symm ▸ g) (s3OrbitRep k) i = s3OrbitRep k i)) =
           s3ExpectedStabOrder k ∧
         s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6) ∧
       sumFin 10 s3ExpectedOrbitSize = 27) ∧
    -- Part 3: Affine-space Weil restriction functorial bijection `R_{K/k}(A^d_K) ≅ A^{n d}_k`,
    -- `G`-invariance of `D(f) = ∑_σ d_{f(σ)}`, and exact `S_3` stratum dimensions
    (∀ (n d : Nat),
       ∃ (toFlat : ∀ (B : Type), (Fin d → Fin n → B) → (Fin (n * d) → B))
         (ofFlat : ∀ (B : Type), (Fin (n * d) → B) → (Fin d → Fin n → B)),
         (∀ B v, ofFlat B (toFlat B v) = v) ∧
         (∀ B w, toFlat B (ofFlat B w) = w) ∧
         (∀ (B B' : Type) (φ : B → B') (v : Fin d → Fin n → B),
           toFlat B' (fun j i => φ (v j i)) = fun idx => φ (toFlat B v idx))) ∧
    (∀ (G : FinGroup) (n r : Nat) (actE : GAction G (Fin n)) (d : Fin r → Nat)
       (f : Fin n → Fin r) (g : G.carrier),
       fiberDim n r d (fun i => f (actE.act (G.inv g) i)) = fiberDim n r d f) ∧
    (∀ d : Fin 3 → Nat,
       fiberDim 3 3 d (s3OrbitRep ⟨0, by decide⟩) = 3 * d ⟨0, by decide⟩ ∧
       fiberDim 3 3 d (s3OrbitRep ⟨3, by decide⟩) = 2 * d ⟨0, by decide⟩ + d ⟨1, by decide⟩ ∧
       fiberDim 3 3 d (s3OrbitRep ⟨9, by decide⟩) =
         d ⟨0, by decide⟩ + d ⟨1, by decide⟩ + d ⟨2, by decide⟩) := by
  sorry

end OMA.S_mo_479914

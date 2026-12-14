import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 379389: Twisted Cochain as a Functorial Model for the Universal Cover

Let `K` be a reduced simplicial set (modeling a pointed connected CW-complex via its
1-reduced singular complex) and `G = pi_1(K)` its fundamental group, with universal
covering simplicial set `K_tilde = K x_gamma G`.

We formalize the concrete, functorial Brown twisting cochain
`tau : C_*(K) -> Z[G]` of degree `-1` given on 1-simplices by
`tau_1(e) = gamma(e) - 1_G` (and `0` in all other degrees):

1. **Pillar 1 (Alexander-Whitney DG-Coalgebra and Maurer-Cartan Equivalence)**:
   The simplicial chain complex `C_*(K)` with Alexander-Whitney coproduct `Delta`
   satisfies `d^2 = 0`, coassociativity of `Delta`, and the dg-coalgebra Leibniz law.
   For any group `G` and any degree-`-1` linear map `tau : C_1(K) -> Z[G]`,
   the twisted differential `d_tau` on `C_*(K) (x)_tau Z[G]` satisfies `d_tau^2 = 0`
   if and only if `tau` satisfies the Maurer-Cartan equation `tau o d + tau u tau = 0`.
   Moreover, for `gamma : K_1 -> G`, the concrete cochain `tau_gamma(e) = gamma(e) - 1`
   satisfies Maurer-Cartan if and only if `gamma` satisfies the 2-simplex cocycle law
   `gamma(d_2 sigma) * gamma(d_0 sigma) = gamma(d_1 sigma)`.

2. **Pillar 2 (Concrete Universal Cover Model and Chain Isomorphism)**:
   For any reduced simplicial set `K`, group `G`, and twisting function `gamma : K_1 -> G`,
   the twisted Cartesian product `K x_gamma G` satisfies all five simplicial identities
   with free left `G`-action, and the canonical map
   `Phi : C_*(K) (x)_{tau_gamma} Z[G] -> C_*(K x_gamma G)` is a strict `Z[G]`-equivariant
   chain isomorphism (hence quasi-isomorphism). In particular, this holds canonically for
   `G = pi_1(K)` and `gamma_K : K_1 -> pi_1(K)`, where `pi_1(K)` satisfies the universal
   property for twisting functions into any group `H`.

3. **Pillar 3 (Strict Functoriality / Naturality)**:
   The assignment `K |-> (pi_1(K), tau_K, C_*(K) (x)_{tau_K} Z[pi_1(K)], Phi_K)`
   is strictly functorial on morphisms of reduced simplicial sets `f : K -> L`:
   `Z[pi_1(f)] o tau_K = tau_L o C_*(f)`, the induced map on twisted complexes is a
   strict chain map intertwining `d_tau` and `coverDiff`, and respects identities and
   composition.

4. **Pillar 4 (Concrete Non-Degenerate Positive and Contrast Witnesses)**:
   - Over the simplicial circle `B Z` (`pi_1 = Z`): `tau(1) = t - 1 != 0`,
     the twisted complex `C_*(B Z) (x)_tau Z[Z]` admits an explicit contracting homotopy
     (all cycles in degrees `n >= 1` are boundaries, matching the contractible universal cover),
     whereas the untwisted complex `C_*(B Z) (x)_0 Z[Z]` has a non-bounding 1-cycle `e (x) 0`.
   - Over the non-abelian classifying space `B S_3`: `tau_1(a) * tau_1(b) != tau_1(b) * tau_1(a)`,
     and reversing multiplication (`gamma_bad(g) = g^-1`) violates both the Maurer-Cartan
     equation and `d_tau^2 = 0`.
-/

namespace OMA.S_mo_379389

universe u v

/-! ## 1. Free Abelian Groups (No DecidableEq Required) and Groups -/

/-- Formal integer linear combinations of basis elements of type `a`. -/
abbrev Lin (a : Type u) : Type u := List (Int × a)

/-- Evaluate a formal linear combination against a functional `f : a -> Int`. -/
def Lin.eval {a : Type u} (f : a → Int) : Lin a → Int
  | [] => 0
  | (c, x) :: rest => c * f x + Lin.eval f rest

/-- Equality in the free abelian group `Z[a]`: agreement on all functionals `a -> Int`. -/
def LinEq {a : Type u} (u v : Lin a) : Prop :=
  ∀ f : a → Int, Lin.eval f u = Lin.eval f v

def Lin.zero {a : Type u} : Lin a := []

def Lin.single {a : Type u} (x : a) : Lin a := [(1, x)]

def Lin.add {a : Type u} (u v : Lin a) : Lin a := u ++ v

def Lin.smul {a : Type u} (c : Int) (u : Lin a) : Lin a :=
  u.map (fun p => (c * p.1, p.2))

def Lin.neg {a : Type u} (u : Lin a) : Lin a :=
  Lin.smul (-1) u

def Lin.sub {a : Type u} (u v : Lin a) : Lin a :=
  Lin.add u (Lin.neg v)

def Lin.lift {a : Type u} {b : Type v} (f : a → Lin b) (u : Lin a) : Lin b :=
  (u.map (fun p => Lin.smul p.1 (f p.2))).flatten

def Lin.map {a : Type u} {b : Type v} (f : a → b) (u : Lin a) : Lin b :=
  List.map (fun p => (p.1, f p.2)) u

def Lin.tprod {a : Type u} {b : Type v} (u : Lin a) (v : Lin b) : Lin (a × b) :=
  Lin.lift (fun x => Lin.lift (fun y => Lin.single (x, y)) v) u

def signInt (i : Nat) : Int :=
  if i % 2 = 0 then 1 else -1

/-- Minimal group structure. -/
structure Grp.{w} where
  Carrier : Type w
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Group homomorphism. -/
structure GrpHom (G : Grp.{u}) (H : Grp.{v}) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Multiplication in the integral group ring `Z[G]`. -/
def grpRingMul (G : Grp.{u}) (u v : Lin G.Carrier) : Lin G.Carrier :=
  Lin.lift (fun g => Lin.lift (fun h => Lin.single (G.mul g h)) v) u

/-- Left `G`-action on `Lin (a x G)` via `h . (x, g) = (x, h * g)`. -/
def leftAct {a : Type u} (G : Grp.{v}) (h : G.Carrier) (u : Lin (a × G.Carrier)) :
    Lin (a × G.Carrier) :=
  Lin.map (fun p => (p.1, G.mul h p.2)) u

/-! ## 2. Simplicial Sets, Reduced Simplicial Sets, and Alexander-Whitney DG-Coalgebra -/

/-- The five simplicial identities for raw face and degeneracy maps. -/
def IsSimplicialIdentities (simplex : Nat → Type u)
    (face : ∀ {n : Nat}, Fin (n + 2) → simplex (n + 1) → simplex n)
    (degen : ∀ {n : Nat}, Fin (n + 1) → simplex n → simplex (n + 1)) : Prop :=
  (∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)), (hij : i.1 < j.1) →
    ∀ x : simplex (n + 2),
      face i (face j x) = face ⟨j.1 - 1, by have := i.2; have := j.2; omega⟩ (face ⟨i.1, by have := i.2; have := j.2; omega⟩ x)) ∧
  (∀ {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)), (hij : i.1 ≤ j.1) →
    ∀ x : simplex n,
      degen ⟨i.1, by have := i.2; have := j.2; omega⟩ (degen j x) = degen ⟨j.1 + 1, by have := j.2; omega⟩ (degen i x)) ∧
  (∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : i.1 < j.1) →
    ∀ x : simplex (n + 1),
      face i (degen j x) = degen ⟨j.1 - 1, by have := i.2; have := j.2; omega⟩ (face ⟨i.1, by have := i.2; have := j.2; omega⟩ x)) ∧
  (∀ {n : Nat} (j : Fin (n + 1)) (x : simplex n),
    face ⟨j.1, by have := j.2; omega⟩ (degen j x) = x) ∧
  (∀ {n : Nat} (j : Fin (n + 1)) (x : simplex n),
    face ⟨j.1 + 1, by have := j.2; omega⟩ (degen j x) = x) ∧
  (∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : j.1 + 1 < i.1) →
    ∀ x : simplex (n + 1),
      face i (degen j x) = degen ⟨j.1, by have := j.2; omega⟩ (face ⟨i.1 - 1, by have := i.2; have := j.2; omega⟩ x))

/-- Simplicial set with all five simplicial identities. -/
structure SimplicialSet.{w} where
  simplex : Nat → Type w
  face : ∀ {n : Nat}, Fin (n + 2) → simplex (n + 1) → simplex n
  degen : ∀ {n : Nat}, Fin (n + 1) → simplex n → simplex (n + 1)
  face_face : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)), (hij : i.1 < j.1) →
    ∀ x : simplex (n + 2),
      face i (face j x) = face ⟨j.1 - 1, by have := i.2; have := j.2; omega⟩ (face ⟨i.1, by have := i.2; have := j.2; omega⟩ x)
  degen_degen : ∀ {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)), (hij : i.1 ≤ j.1) →
    ∀ x : simplex n,
      degen ⟨i.1, by have := i.2; have := j.2; omega⟩ (degen j x) = degen ⟨j.1 + 1, by have := j.2; omega⟩ (degen i x)
  face_degen_lt : ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : i.1 < j.1) →
    ∀ x : simplex (n + 1),
      face i (degen j x) = degen ⟨j.1 - 1, by have := i.2; have := j.2; omega⟩ (face ⟨i.1, by have := i.2; have := j.2; omega⟩ x)
  face_degen_eq : ∀ {n : Nat} (j : Fin (n + 1)) (x : simplex n),
    face ⟨j.1, by have := j.2; omega⟩ (degen j x) = x
  face_degen_succ : ∀ {n : Nat} (j : Fin (n + 1)) (x : simplex n),
    face ⟨j.1 + 1, by have := j.2; omega⟩ (degen j x) = x
  face_degen_gt : ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : j.1 + 1 < i.1) →
    ∀ x : simplex (n + 1),
      face i (degen j x) = degen ⟨j.1, by have := j.2; omega⟩ (face ⟨i.1 - 1, by have := i.2; have := j.2; omega⟩ x)

/-- Reduced simplicial set: a simplicial set with a unique 0-simplex `pt`. -/
structure ReducedSimplicialSet.{w} extends SimplicialSet.{w} where
  pt : simplex 0
  reduced : ∀ x : simplex 0, x = pt

/-- Morphism of reduced simplicial sets. -/
structure ReducedSimplicialMap (K : ReducedSimplicialSet.{u}) (L : ReducedSimplicialSet.{v}) where
  map : ∀ n, K.simplex n → L.simplex n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : K.simplex (n + 1)),
    map n (K.face i x) = L.face i (map (n + 1) x)
  map_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : K.simplex n),
    map (n + 1) (K.degen i x) = L.degen i (map n x)

def ReducedSimplicialMap.id (K : ReducedSimplicialSet.{u}) : ReducedSimplicialMap K K where
  map := fun _ x => x
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl

def ReducedSimplicialMap.comp {K L M : ReducedSimplicialSet.{u}}
    (g : ReducedSimplicialMap L M) (f : ReducedSimplicialMap K L) :
    ReducedSimplicialMap K M where
  map := fun n x => g.map n (f.map n x)
  map_face := fun i x => by rw [f.map_face, g.map_face]
  map_degen := fun i x => by rw [f.map_degen, g.map_degen]

/-- Iterated last-face operator `front_p : K_{p + q} -> K_p`. -/
def frontFace (K : SimplicialSet.{u}) : ∀ (p q : Nat), K.simplex (p + q) → K.simplex p
  | _, 0, x => x
  | p, q + 1, x => frontFace K p q (K.face ⟨p + q + 1, by omega⟩ x)

/-- Iterated 0-th face operator `back_q : K_{q + p} -> K_q`. -/
def backFace (K : SimplicialSet.{u}) : ∀ (q p : Nat), K.simplex (q + p) → K.simplex q
  | _, 0, x => x
  | q, p + 1, x => backFace K q p (K.face ⟨0, by omega⟩ x)

/-- Front 1-simplex (edge from vertex 0 to vertex 1) of an `(n + 1)`-simplex. -/
def frontEdge (K : SimplicialSet.{u}) (n : Nat) (x : K.simplex (n + 1)) : K.simplex 1 :=
  frontFace K 1 n ((by omega : n + 1 = 1 + n) ▸ x)

/-- Sum over `i : Fin m`. -/
def linSumFin {a : Type u} : ∀ (m : Nat), (Fin m → Lin a) → Lin a
  | 0, _ => Lin.zero
  | m + 1, f => Lin.add (linSumFin m (fun i => f ⟨i.1, by have := i.2; omega⟩)) (f ⟨m, by omega⟩)

/-- Simplicial boundary on a basis `(n + 1)`-simplex: `sum_{i=0}^{n+1} (-1)^i d_i(x)`. -/
def boundaryBasis (K : SimplicialSet.{u}) (n : Nat) (x : K.simplex (n + 1)) :
    Lin (K.simplex n) :=
  linSumFin (n + 2) (fun i => Lin.smul (signInt i.1) (Lin.single (K.face i x)))

/-- Simplicial boundary on chains `d_K : C_{n+1}(K) -> C_n(K)`. -/
def simplicialDiff (K : SimplicialSet.{u}) (n : Nat) (u : Lin (K.simplex (n + 1))) :
    Lin (K.simplex n) :=
  Lin.lift (boundaryBasis K n) u

/-- Alexander-Whitney `(p, q)`-component of `Delta : C_{p+q}(K) -> C_p(K) (x) C_q(K)`. -/
def awComponent (K : SimplicialSet.{u}) (p q : Nat) (u : Lin (K.simplex (p + q))) :
    Lin (K.simplex p × K.simplex q) :=
  Lin.lift (fun x => Lin.single (frontFace K p q x, backFace K q p ((by omega : p + q = q + p) ▸ x))) u

/-- Cup / convolution product `(tau u tau)(sigma) = tau(front_1 sigma) * tau(back_1 sigma)` on `K_2`. -/
def twistCup (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) (sigma : K.simplex 2) : Lin G.Carrier :=
  grpRingMul G (tau (K.face ⟨2, by omega⟩ sigma)) (tau (K.face ⟨0, by omega⟩ sigma))

/-- Maurer-Cartan equation for a degree `-1` cochain `tau : C_1(K) -> Z[G]`:
    `tau(d sigma) + (tau u tau)(sigma) = 0` for all `sigma in K_2`. -/
def IsMaurerCartan (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) : Prop :=
  ∀ sigma : K.simplex 2,
    LinEq (Lin.add (Lin.lift tau (boundaryBasis K 1 sigma)) (twistCup K G tau sigma)) Lin.zero

/-- Twisted differential `d_tau : C_{n+1}(K) (x)_tau Z[G] -> C_n(K) (x)_tau Z[G]`
    built from `d_K` and the `(1, n)` Alexander-Whitney component via `tau`. -/
def twistedDiffBasis (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) (n : Nat)
    (p : K.simplex (n + 1) × G.Carrier) : Lin (K.simplex n × G.Carrier) :=
  Lin.add
    (Lin.tprod (boundaryBasis K n p.1) (Lin.single p.2))
    (Lin.tprod (Lin.single (K.face ⟨0, by omega⟩ p.1))
      (grpRingMul G (Lin.single p.2) (tau (frontEdge K n p.1))))

def twistedDiff (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) (n : Nat)
    (u : Lin (K.simplex (n + 1) × G.Carrier)) : Lin (K.simplex n × G.Carrier) :=
  Lin.lift (twistedDiffBasis K G tau n) u

/-! ## 3. Twisting Functions, Universal Cover `K x_gamma G`, and `pi_1(K)` -/

/-- Simplicial twisting function (1-cocycle) `gamma : K_1 -> G` on a reduced simplicial set. -/
def IsTwistingFn (K : ReducedSimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) : Prop :=
  gamma (K.degen ⟨0, by omega⟩ K.pt) = G.one ∧
  ∀ sigma : K.simplex 2,
    G.mul (gamma (K.face ⟨2, by omega⟩ sigma)) (gamma (K.face ⟨0, by omega⟩ sigma)) =
      gamma (K.face ⟨1, by omega⟩ sigma)

/-- Concrete Brown twisting cochain `tau_gamma(e) = gamma(e) - 1_G`. -/
def canonicalTwist (K : SimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) (e : K.simplex 1) : Lin G.Carrier :=
  Lin.sub (Lin.single (gamma e)) (Lin.single G.one)

/-- Face maps of the twisted Cartesian product (principal `G`-bundle) `K x_gamma G`. -/
def coverFace (K : SimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) {n : Nat} (i : Fin (n + 2))
    (p : K.simplex (n + 1) × G.Carrier) : K.simplex n × G.Carrier :=
  if i.1 = 0 then
    (K.face i p.1, G.mul p.2 (gamma (frontEdge K n p.1)))
  else
    (K.face i p.1, p.2)

/-- Degeneracy maps of `K x_gamma G`. -/
def coverDegen (K : SimplicialSet.{u}) (G : Grp.{v}) {n : Nat} (i : Fin (n + 1))
    (p : K.simplex n × G.Carrier) : K.simplex (n + 1) × G.Carrier :=
  (K.degen i p.1, p.2)

/-- Simplicial boundary of the twisted Cartesian product `K x_gamma G` computed directly
    from `coverFace`. -/
def coverDiffBasis (K : SimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) (n : Nat)
    (p : K.simplex (n + 1) × G.Carrier) : Lin (K.simplex n × G.Carrier) :=
  linSumFin (n + 2) (fun i => Lin.smul (signInt i.1) (Lin.single (coverFace K G gamma i p)))

def coverDiff (K : SimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) (n : Nat)
    (u : Lin (K.simplex (n + 1) × G.Carrier)) : Lin (K.simplex n × G.Carrier) :=
  Lin.lift (coverDiffBasis K G gamma n) u

/-- Free words on 1-simplices and their formal inverses for `pi_1(K)`. -/
abbrev EdgeWord (K : ReducedSimplicialSet.{u}) : Type u :=
  List (K.simplex 1 ⊕ K.simplex 1)

def edgeWordInv {K : ReducedSimplicialSet.{u}} : EdgeWord K → EdgeWord K
  | [] => []
  | Sum.inl e :: rest => edgeWordInv rest ++ [Sum.inr e]
  | Sum.inr e :: rest => edgeWordInv rest ++ [Sum.inl e]

/-- Defining congruence for `pi_1(K)`: free group cancellation, degeneracy `s_0(*) = 1`,
    and 2-simplex relations `d_2(sigma) * d_0(sigma) = d_1(sigma)`. -/
inductive Pi1Rel (K : ReducedSimplicialSet.{u}) : EdgeWord K → EdgeWord K → Prop
  | mul_inv (e : K.simplex 1) (pre suf : EdgeWord K) :
      Pi1Rel K (pre ++ [Sum.inl e, Sum.inr e] ++ suf) (pre ++ suf)
  | inv_mul (e : K.simplex 1) (pre suf : EdgeWord K) :
      Pi1Rel K (pre ++ [Sum.inr e, Sum.inl e] ++ suf) (pre ++ suf)
  | degen (pre suf : EdgeWord K) :
      Pi1Rel K (pre ++ [Sum.inl (K.degen ⟨0, by omega⟩ K.pt)] ++ suf) (pre ++ suf)
  | face2 (sigma : K.simplex 2) (pre suf : EdgeWord K) :
      Pi1Rel K
        (pre ++ [Sum.inl (K.face ⟨2, by omega⟩ sigma), Sum.inl (K.face ⟨0, by omega⟩ sigma)] ++ suf)
        (pre ++ [Sum.inl (K.face ⟨1, by omega⟩ sigma)] ++ suf)

/-- Fundamental group carrier `pi_1(K)` as a quotient of `EdgeWord K`. -/
def Pi1Carrier (K : ReducedSimplicialSet.{u}) : Type u :=
  Quot (Pi1Rel K)

/-- Canonical twisting function `gamma_K : K_1 -> pi_1(K)`. -/
def pi1CanonEdge (K : ReducedSimplicialSet.{u}) (e : K.simplex 1) : Pi1Carrier K :=
  Quot.mk (Pi1Rel K) [Sum.inl e]

/-- Evaluation of an `EdgeWord K` under a twisting function `gamma : K_1 -> G`. -/
def evalEdgeWord {K : ReducedSimplicialSet.{u}} (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) : EdgeWord K → G.Carrier
  | [] => G.one
  | Sum.inl e :: rest => G.mul (gamma e) (evalEdgeWord G gamma rest)
  | Sum.inr e :: rest => G.mul (G.inv (gamma e)) (evalEdgeWord G gamma rest)

/-- Specification that `(mul, inv)` equips `Pi1Carrier K` with the canonical group structure. -/
structure Pi1GrpData (K : ReducedSimplicialSet.{u}) where
  mul : Pi1Carrier K → Pi1Carrier K → Pi1Carrier K
  inv : Pi1Carrier K → Pi1Carrier K
  mul_mk : ∀ u v : EdgeWord K,
    mul (Quot.mk (Pi1Rel K) u) (Quot.mk (Pi1Rel K) v) = Quot.mk (Pi1Rel K) (u ++ v)
  inv_mk : ∀ u : EdgeWord K,
    inv (Quot.mk (Pi1Rel K) u) = Quot.mk (Pi1Rel K) (edgeWordInv u)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul (Quot.mk (Pi1Rel K) []) a = a
  mul_one : ∀ a, mul a (Quot.mk (Pi1Rel K) []) = a
  inv_mul : ∀ a, mul (inv a) a = Quot.mk (Pi1Rel K) []
  mul_inv : ∀ a, mul a (inv a) = Quot.mk (Pi1Rel K) []

def Pi1GrpData.toGrp {K : ReducedSimplicialSet.{u}} (D : Pi1GrpData K) : Grp.{u} where
  Carrier := Pi1Carrier K
  one := Quot.mk (Pi1Rel K) []
  mul := D.mul
  inv := D.inv
  mul_assoc := D.mul_assoc
  one_mul := D.one_mul
  mul_one := D.mul_one
  inv_mul := D.inv_mul
  mul_inv := D.mul_inv

/-! ## 4. Main Theorems (Pillars 1, 2, 3) -/

/-- Pillar 1: Alexander-Whitney DG-Coalgebra Laws and Maurer-Cartan Equivalence. -/
def AlexanderWhitneyAndMaurerCartanTheorem : Prop :=
  -- (1a) Simplicial boundary squares to zero
  (∀ (K : SimplicialSet.{u}) (n : Nat) (u : Lin (K.simplex (n + 2))),
    LinEq (simplicialDiff K n (simplicialDiff K (n + 1) u)) Lin.zero) ∧
  -- (1b) Alexander-Whitney coproduct is coassociative
  (∀ (K : SimplicialSet.{u}) (p q r : Nat) (u : Lin (K.simplex (p + q + r))),
    LinEq
      (Lin.lift (fun pr =>
        Lin.tprod (awComponent K p q (Lin.single pr.1)) (Lin.single pr.2))
        (awComponent K (p + q) r u))
      (Lin.lift (fun pr =>
        Lin.map (fun t => ((t.1, t.2.1), t.2.2))
          (Lin.tprod (Lin.single pr.1) (awComponent K q r (Lin.single pr.2))))
        (awComponent K p (q + r) ((by omega : p + q + r = p + (q + r)) ▸ u)))) ∧
  -- (1c) Alexander-Whitney coproduct is a chain map (Leibniz law on each (p, q) component)
  (∀ (K : SimplicialSet.{u}) (p q : Nat) (u : Lin (K.simplex (p + q + 1))),
    LinEq
      (awComponent K p q (simplicialDiff K (p + q) u))
      (Lin.add
        (Lin.lift (fun pr => Lin.tprod (boundaryBasis K p pr.1) (Lin.single pr.2))
          (awComponent K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ u)))
        (Lin.smul (signInt p)
          (Lin.lift (fun pr => Lin.tprod (Lin.single pr.1) (boundaryBasis K q pr.2))
            (awComponent K p (q + 1) u))))) ∧
  -- (1d) Maurer-Cartan equivalence: d_tau^2 = 0 iff tau satisfies Maurer-Cartan
  (∀ (K : ReducedSimplicialSet.{u}) (G : Grp.{v}) (tau : K.simplex 1 → Lin G.Carrier),
    (∀ (n : Nat) (u : Lin (K.simplex (n + 2) × G.Carrier)),
      LinEq (twistedDiff K.toSimplicialSet G tau n
        (twistedDiff K.toSimplicialSet G tau (n + 1) u)) Lin.zero) ↔
    IsMaurerCartan K.toSimplicialSet G tau) ∧
  -- (1e) Concrete twisting cochain tau_gamma(e) = gamma(e) - 1 satisfies Maurer-Cartan
  --      iff gamma satisfies the 2-simplex cocycle law
  (∀ (K : ReducedSimplicialSet.{u}) (G : Grp.{v}) (gamma : K.simplex 1 → G.Carrier),
    IsMaurerCartan K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) ↔
    (∀ sigma : K.simplex 2,
      G.mul (gamma (K.face ⟨2, by omega⟩ sigma)) (gamma (K.face ⟨0, by omega⟩ sigma)) =
        gamma (K.face ⟨1, by omega⟩ sigma)))

/-- Pillar 2: Concrete Universal Cover `K x_gamma G`, Canonical `pi_1(K)`, and
    Strict `Z[G]`-Equivariant Chain Isomorphism `C_*(K) (x)_tau Z[G] ~= C_*(K x_gamma G)`. -/
def UniversalCoverTwistedModelTheorem : Prop :=
  -- (2a) For any twisting function gamma : K_1 -> G, K x_gamma G satisfies all 5 simplicial
  --      identities, its simplicial boundary agrees strictly with twistedDiff for tau_gamma,
  --      and is strictly left G-equivariant
  (∀ (K : ReducedSimplicialSet.{u}) (G : Grp.{v}) (gamma : K.simplex 1 → G.Carrier),
    IsTwistingFn K G gamma →
    IsSimplicialIdentities (fun n => K.simplex n × G.Carrier)
      (coverFace K.toSimplicialSet G gamma) (coverDegen K.toSimplicialSet G) ∧
    (∀ n (u : Lin (K.simplex (n + 1) × G.Carrier)),
      LinEq (twistedDiff K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) n u)
            (coverDiff K.toSimplicialSet G gamma n u)) ∧
    (∀ n (h : G.Carrier) (u : Lin (K.simplex (n + 1) × G.Carrier)),
      LinEq (twistedDiff K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) n (leftAct G h u))
            (leftAct G h (twistedDiff K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) n u)))) ∧
  -- (2b) Fundamental group pi_1(K) exists with canonical twisting function gamma_K
  --      and satisfies the universal property for twisting functions into any group H
  (∀ (K : ReducedSimplicialSet.{u}),
    ∃ (D : Pi1GrpData K),
      IsTwistingFn K D.toGrp (pi1CanonEdge K) ∧
      (∀ (H : Grp.{v}) (gamma : K.simplex 1 → H.Carrier),
        IsTwistingFn K H gamma →
        ∃ (phi : GrpHom D.toGrp H),
          (∀ w : EdgeWord K, phi.toFun (Quot.mk (Pi1Rel K) w) = evalEdgeWord H gamma w) ∧
          (∀ e : K.simplex 1, phi.toFun (pi1CanonEdge K e) = gamma e) ∧
          (∀ psi : GrpHom D.toGrp H, (∀ e, psi.toFun (pi1CanonEdge K e) = gamma e) →
            ∀ x, psi.toFun x = phi.toFun x)))

/-- Pillar 3: Strict Functoriality / Naturality of `tau_K` and `C_*(K) (x)_{tau_K} Z[pi_1(K)]`. -/
def FunctorialityTheorem : Prop :=
  ∀ (K L : ReducedSimplicialSet.{u}) (f : ReducedSimplicialMap K L)
    (DK : Pi1GrpData K) (DL : Pi1GrpData L),
    ∃ (pi1f : GrpHom DK.toGrp DL.toGrp),
      -- (3a) pi_1(f) maps generators [e] to [f_1(e)]
      (∀ e : K.simplex 1, pi1f.toFun (pi1CanonEdge K e) = pi1CanonEdge L (f.map 1 e)) ∧
      -- (3b) Naturality of the concrete twisting cochain: Z[pi_1(f)] o tau_K = tau_L o C_*(f)
      (∀ e : K.simplex 1,
        LinEq
          (Lin.map pi1f.toFun (canonicalTwist K.toSimplicialSet DK.toGrp (pi1CanonEdge K) e))
          (canonicalTwist L.toSimplicialSet DL.toGrp (pi1CanonEdge L) (f.map 1 e))) ∧
      -- (3c) Induced map on twisted chain complexes is a strict chain map
      (∀ (n : Nat) (u : Lin (K.simplex (n + 1) × Pi1Carrier K)),
        LinEq
          (Lin.map (fun p => (f.map n p.1, pi1f.toFun p.2))
            (twistedDiff K.toSimplicialSet DK.toGrp
              (canonicalTwist K.toSimplicialSet DK.toGrp (pi1CanonEdge K)) n u))
          (twistedDiff L.toSimplicialSet DL.toGrp
            (canonicalTwist L.toSimplicialSet DL.toGrp (pi1CanonEdge L)) n
            (Lin.map (fun p => (f.map (n + 1) p.1, pi1f.toFun p.2)) u))) ∧
      -- (3d) Induced map intertwines with coverDiff on the universal covers
      (∀ (n : Nat) (u : Lin (K.simplex (n + 1) × Pi1Carrier K)),
        LinEq
          (Lin.map (fun p => (f.map n p.1, pi1f.toFun p.2))
            (coverDiff K.toSimplicialSet DK.toGrp (pi1CanonEdge K) n u))
          (coverDiff L.toSimplicialSet DL.toGrp (pi1CanonEdge L) n
            (Lin.map (fun p => (f.map (n + 1) p.1, pi1f.toFun p.2)) u)))

/-! ## 5. Concrete Non-Degenerate Positive and Contrast Witnesses (Pillar 4) -/

/-- The additive group `Z`. -/
def intGrp : Grp.{0} where
  Carrier := Int
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- Symmetric group `S_3` on `Fin 3` represented by its 6 elements:
    `0 = id, 1 = (01), 2 = (12), 3 = (02), 4 = (012), 5 = (021)`. -/
def s3Mul (x y : Fin 6) : Fin 6 :=
  match x.1, y.1 with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | 1, 3 => ⟨5, by decide⟩
  | 1, 4 => ⟨2, by decide⟩
  | 1, 5 => ⟨3, by decide⟩
  | 2, 1 => ⟨5, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨4, by decide⟩
  | 2, 4 => ⟨3, by decide⟩
  | 2, 5 => ⟨1, by decide⟩
  | 3, 1 => ⟨4, by decide⟩
  | 3, 2 => ⟨5, by decide⟩
  | 3, 3 => ⟨0, by decide⟩
  | 3, 4 => ⟨1, by decide⟩
  | 3, 5 => ⟨2, by decide⟩
  | 4, 1 => ⟨3, by decide⟩
  | 4, 2 => ⟨1, by decide⟩
  | 4, 3 => ⟨2, by decide⟩
  | 4, 4 => ⟨5, by decide⟩
  | 4, 5 => ⟨0, by decide⟩
  | 5, 1 => ⟨2, by decide⟩
  | 5, 2 => ⟨3, by decide⟩
  | 5, 3 => ⟨1, by decide⟩
  | 5, 4 => ⟨0, by decide⟩
  | 5, 5 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

def s3Inv (x : Fin 6) : Fin 6 :=
  match x.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

def s3Grp : Grp.{0} where
  Carrier := Fin 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Simplices of the classifying simplicial set `BG`: `n`-tuples of elements of `G`. -/
def bgSimplex (G : Grp.{0}) : Nat → Type 0
  | 0 => PUnit
  | n + 1 => G.Carrier × bgSimplex G n

def bgFace (G : Grp.{0}) : ∀ {n : Nat}, Fin (n + 2) → bgSimplex G (n + 1) → bgSimplex G n
  | 0, _, _ => PUnit.unit
  | _ + 1, ⟨0, _⟩, (_, rest) => rest
  | _ + 1, ⟨1, _⟩, (g1, (g2, rest)) => (G.mul g1 g2, rest)
  | m + 1, ⟨k + 2, hk⟩, (g1, rest) => (g1, bgFace G (n := m) ⟨k + 1, by omega⟩ rest)

def bgDegen (G : Grp.{0}) : ∀ {n : Nat}, Fin (n + 1) → bgSimplex G n → bgSimplex G (n + 1)
  | 0, _, _ => (G.one, PUnit.unit)
  | _ + 1, ⟨0, _⟩, x => (G.one, x)
  | m + 1, ⟨k + 1, hk⟩, (g1, rest) => (g1, bgDegen G (n := m) ⟨k, by omega⟩ rest)

/-- Canonical twisting function `gamma_BG : (BG)_1 -> G` projecting `(g, ()) |-> g`. -/
def bgGamma (G : Grp.{0}) (e : bgSimplex G 1) : G.Carrier := e.1

/-- Contracting homotopy `h_n((g_1,...,g_n), g) = ((g, g_1,...,g_n), 1_G)` for `EG = BG x_gamma G`. -/
def bgContractingHomotopy (G : Grp.{0}) (n : Nat)
    (u : Lin (bgSimplex G n × G.Carrier)) : Lin (bgSimplex G (n + 1) × G.Carrier) :=
  Lin.lift (fun p => Lin.single ((p.2, p.1), G.one)) u

/-- Package `BG` as a `ReducedSimplicialSet` given its simplicial identities proof. -/
def mkBG (G : Grp.{0}) (h : IsSimplicialIdentities (bgSimplex G) (bgFace G) (bgDegen G)) :
    ReducedSimplicialSet.{0} where
  simplex := bgSimplex G
  face := bgFace G
  degen := bgDegen G
  face_face := h.1
  degen_degen := h.2.1
  face_degen_lt := h.2.2.1
  face_degen_eq := h.2.2.2.1
  face_degen_succ := h.2.2.2.2.1
  face_degen_gt := h.2.2.2.2.2
  pt := PUnit.unit
  reduced := fun _ => rfl

/-- Pillar 4: Concrete Non-Degenerate Positive and Contrast Witnesses over `B Z` and `B S_3`. -/
def ConcreteTwistedWitnesses : Prop :=
  -- (4a) Classifying space B Z (circle S^1) is a reduced simplicial set with canonical twisting
  --      function gamma(m) = m, nonzero twist tau(1) = t - 1 != 0, and contractible twisted
  --      chain complex C_*(B Z) (x)_tau Z[Z] (explicit contracting homotopy in all degrees n >= 1)
  (∃ (hBZ : IsSimplicialIdentities (bgSimplex intGrp) (bgFace intGrp) (bgDegen intGrp)),
    let BZ := mkBG intGrp hBZ
    IsTwistingFn BZ intGrp (bgGamma intGrp) ∧
    -- Non-degeneracy of the twist on the generator e = (1, ())
    (¬ LinEq (canonicalTwist BZ.toSimplicialSet intGrp (bgGamma intGrp) ((1 : Int), PUnit.unit)) Lin.zero) ∧
    -- Twisted differential kills the 1-cycle: d_tau(e (x) 0) != 0
    (¬ LinEq
      (twistedDiff BZ.toSimplicialSet intGrp
        (canonicalTwist BZ.toSimplicialSet intGrp (bgGamma intGrp)) 0
        (Lin.single (((1 : Int), PUnit.unit), (0 : Int))))
      Lin.zero) ∧
    -- Explicit contracting homotopy: d_tau o h + h o d_tau = id in every degree n >= 1
    (∀ (n : Nat) (u : Lin (bgSimplex intGrp (n + 1) × Int)),
      LinEq
        (Lin.add
          (twistedDiff BZ.toSimplicialSet intGrp
            (canonicalTwist BZ.toSimplicialSet intGrp (bgGamma intGrp)) (n + 1)
            (bgContractingHomotopy intGrp (n + 1) u))
          (bgContractingHomotopy intGrp n
            (twistedDiff BZ.toSimplicialSet intGrp
              (canonicalTwist BZ.toSimplicialSet intGrp (bgGamma intGrp)) n u)))
        u) ∧
    -- Contrast 1: Untwisted complex (tau = 0) fails to be acyclic in degree 1:
    -- e (x) 0 is a cycle (d_0 = 0) that is NOT a boundary (no 2-chain bounds it)
    (LinEq (twistedDiff BZ.toSimplicialSet intGrp (fun _ => Lin.zero) 0
        (Lin.single (((1 : Int), PUnit.unit), (0 : Int)))) Lin.zero) ∧
    (∀ v : Lin (bgSimplex intGrp 2 × Int),
      ¬ LinEq (twistedDiff BZ.toSimplicialSet intGrp (fun _ => Lin.zero) 1 v)
              (Lin.single (((1 : Int), PUnit.unit), (0 : Int))))) ∧
  -- (4b) Non-abelian classifying space B S_3: order sensitivity of Maurer-Cartan and
  --      Contrast 2 (reversing multiplication via gamma_bad(g) = g^-1 violates Maurer-Cartan
  --      and violates d_tau^2 = 0)
  (∃ (hBS3 : IsSimplicialIdentities (bgSimplex s3Grp) (bgFace s3Grp) (bgDegen s3Grp)),
    let BS3 := mkBG s3Grp hBS3
    IsTwistingFn BS3 s3Grp (bgGamma s3Grp) ∧
    -- Non-abelian witness: tau(a) * tau(b) != tau(b) * tau(a)
    (let a : Fin 6 := ⟨1, by decide⟩
     let b : Fin 6 := ⟨2, by decide⟩
     let tau := canonicalTwist BS3.toSimplicialSet s3Grp (bgGamma s3Grp)
     ¬ LinEq (grpRingMul s3Grp (tau (a, PUnit.unit)) (tau (b, PUnit.unit)))
             (grpRingMul s3Grp (tau (b, PUnit.unit)) (tau (a, PUnit.unit)))) ∧
    -- Contrast 2: gamma_bad(g) = g^-1 violates Maurer-Cartan and violates d_tau^2 = 0
    (let gammaBad : bgSimplex s3Grp 1 → Fin 6 := fun e => s3Inv e.1
     let tauBad := canonicalTwist BS3.toSimplicialSet s3Grp gammaBad
     (¬ IsMaurerCartan BS3.toSimplicialSet s3Grp tauBad) ∧
     (∃ u : Lin (bgSimplex s3Grp 2 × Fin 6),
       ¬ LinEq (twistedDiff BS3.toSimplicialSet s3Grp tauBad 0
         (twistedDiff BS3.toSimplicialSet s3Grp tauBad 1 u)) Lin.zero)))

/-! ## 6. Main Theorem -/

theorem main :
    AlexanderWhitneyAndMaurerCartanTheorem.{u, v} ∧
    UniversalCoverTwistedModelTheorem.{u, v} ∧
    FunctorialityTheorem.{u} ∧
    ConcreteTwistedWitnesses := by
  sorry

end OMA.S_mo_379389

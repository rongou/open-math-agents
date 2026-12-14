/-
Formalization of MathOverflow 392353:
Structure of fibers of (complex) moment map of hypertoric variety.

For any smooth unimodular cooriented hyperplane arrangement (A, eta) in dimension n
with m hyperplanes, we construct the hypertoric variety M(A, eta) over an arbitrary
field k as the GIT quotient of the complex moment map zero-level mu_K^{-1}(0)^{st}
by the gauge torus K = ker(beta : (k^*)^m -> (k^*)^n), together with the residual
torus action of T = (k^*)^n and the complex moment map fibers p^{-1}(lam).

We formalize:
1. Complete combinatorial classification and finiteness of T-orbits in every fiber
   p^{-1}(lam) via feasible sign vectors, with explicit upper bound 3^{|F_lam|}.
2. Exact stabilizer group isomorphism Stab_T(x) ~= (k^*)^{|Z(eps)|} for every point
   x in p^{-1}(lam), giving orbit dimension n - |Z(eps)|.
3. Generic fibers (lam off all hyperplanes) are single free T-orbits.
4. Face-poset chamber stratification: every orbit in p^{-1}(lam) lies in the
   closure of an open n-dimensional free T-orbit (chamber), realizing p^{-1}(lam)
   as a finite union of toric varieties.
5. Explicit instantiation on the braid arrangement B_d (d >= 2), proving it is
   smooth and unimodular, and that its central fiber p^{-1}(0) contains at least
   two distinct open (d - 1)-dimensional free T-orbits (so p^{-1}(0) is not a single
   toric variety) as well as at least one T-fixed point.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace OMA.S_mo_392353

/-- Cooriented affine hyperplane arrangement with `m` hyperplanes in dimension `n`,
given by integer normal vectors `a_e` in `Z^n` and rational affine shifts `eta_e`. -/
structure ArrData (n m : Nat) where
  a : Fin m → Fin n → Int
  eta : Fin m → Rat

/-- Affine linear form `<a_e, x> + eta_e` defining the `e`-th hyperplane over `Q`. -/
def evalArr {n m : Nat} (A : ArrData n m) (e : Fin m) (x : Fin n → Rat) : Rat :=
  ∑ i : Fin n, (A.a e i : Rat) * x i + A.eta e

/-- Linear pairing `<a_e, lam>` over an arbitrary field `k`. -/
def evalLinear {k : Type} [Field k] {n m : Nat} (A : ArrData n m) (e : Fin m)
    (lam : Fin n → k) : k :=
  ∑ i : Fin n, (A.a e i : k) * lam i

/-- Signed support of a cotangent coordinate pair `(z_e, w_e)`:
`pos` for `(z_e != 0, w_e = 0)`, `neg` for `(z_e = 0, w_e != 0)`,
`zero` for `(0, 0)`, and `both` for `(z_e != 0, w_e != 0)`. -/
inductive Sign where
  | pos
  | neg
  | zero
  | both
  deriving DecidableEq

/-- Open face condition in the cooriented hyperplane arrangement `(A, eta)`:
a sign vector `eps` is feasible (corresponding to GIT stability by Gale duality)
when there is `x in Q^n` satisfying the strict sign constraints for `pos`, `neg`,
and `zero`, with `both` unconstrained. -/
def OpenFace {n m : Nat} (A : ArrData n m) (eps : Fin m → Sign) : Prop :=
  ∃ x : Fin n → Rat, ∀ e : Fin m,
    match eps e with
    | .pos => 0 < evalArr A e x
    | .neg => evalArr A e x < 0
    | .zero => evalArr A e x = 0
    | .both => True

/-- The zero-set `Z(eps) = { e | eps(e) = zero }` of a sign vector. -/
def zeroSet {m : Nat} (eps : Fin m → Sign) : Finset (Fin m) :=
  Finset.univ.filter (fun e => eps e = .zero)

/-- Face-poset (orbit-closure) partial order: `eps' <= eps` when every coordinate
of `eps'` either agrees with `eps` or specializes to `zero`. -/
def FaceLe {m : Nat} (eps' eps : Fin m → Sign) : Prop :=
  ∀ e : Fin m, eps' e = eps e ∨ eps' e = .zero

/-- A cooriented arrangement `(A, eta)` is smooth and unimodular if:
(1) `beta : Z^m -> Z^n` admits an integer right inverse (essentiality), and
(2) every subset `S` of hyperplanes with non-empty common intersection in `Q^n`
    is unimodularly linearly independent over `Z`. -/
structure IsSmoothUnimodular {n m : Nat} (A : ArrData n m) : Prop where
  essential :
    ∃ s : Fin n → Fin m → Int,
      ∀ i j : Fin n, ∑ e : Fin m, A.a e i * s j e = if i = j then 1 else 0
  simple_unimodular :
    ∀ S : Finset (Fin m),
      (∃ x : Fin n → Rat, ∀ e ∈ S, evalArr A e x = 0) →
      ∃ v : Fin m → Fin n → Int,
        ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∑ i : Fin n, A.a e₁ i * v e₂ i = if e₁ = e₂ then 1 else 0

/-- Split algebraic torus `(k^*)^r`. -/
def Torus (k : Type) [Field k] (r : Nat) : Type :=
  Fin r → kˣ

/-- Pointwise multiplication in `(k^*)^r`. -/
def torusMul {k : Type} [Field k] {r : Nat} (t₁ t₂ : Torus k r) : Torus k r :=
  fun i => t₁ i * t₂ i

/-- Identity element of `(k^*)^r`. -/
def torusOne (k : Type) [Field k] (r : Nat) : Torus k r :=
  fun _ => 1

/-- Homomorphism `beta : (k^*)^m -> (k^*)^n` induced by the arrangement normals. -/
def betaMap {k : Type} [Field k] {n m : Nat} (A : ArrData n m) (t : Torus k m) : Torus k n :=
  fun i => ∏ e : Fin m, (t e) ^ (A.a e i)

/-- Membership in the gauge subtorus `K = ker(beta : (k^*)^m -> (k^*)^n)`. -/
def InGaugeK {k : Type} [Field k] {n m : Nat} (A : ArrData n m) (t : Torus k m) : Prop :=
  betaMap A t = torusOne k n

/-- Sign of a cotangent coordinate pair `(z, w) in k x k`. -/
def signOfPair {k : Type} [Field k] [DecidableEq k] (z w : k) : Sign :=
  if z = 0 then (if w = 0 then .zero else .neg) else (if w = 0 then .pos else .both)

/-- Point `(z, w)` in the ambient cotangent space `T^* k^m = k^m x k^m`. -/
structure CotangentPt (k : Type) (m : Nat) where
  z : Fin m → k
  w : Fin m → k

/-- Hamiltonian action of the ambient torus `D = (k^*)^m` on `T^* k^m`. -/
def torusActD {k : Type} [Field k] {m : Nat} (t : Torus k m) (p : CotangentPt k m) :
    CotangentPt k m where
  z e := (t e : k) * p.z e
  w e := ((t e)⁻¹ : k) * p.w e

/-- Zero-level of the complex moment map `mu_K : T^* k^m -> k^k`:
`(z_e w_e)_e` lies in the image of `beta^* : k^n -> k^m`. -/
def IsMomentZero {k : Type} [Field k] {n m : Nat} (A : ArrData n m) (p : CotangentPt k m) : Prop :=
  ∃ lam : Fin n → k, ∀ e : Fin m, p.z e * p.w e = evalLinear A e lam

/-- GIT stability locus `mu_K^{-1}(0)^{st}` characterized via Gale duality by
non-emptiness of the open face associated to the signed support of `(z, w)`. -/
def IsStable {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (p : CotangentPt k m) : Prop :=
  OpenFace A (fun e => signOfPair (p.z e) (p.w e))

/-- Stable points in the zero-level of the gauge complex moment map. -/
def StableMomentPt (k : Type) [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m) : Type :=
  { p : CotangentPt k m // IsMomentZero A p ∧ IsStable A p }

/-- Orbit equivalence relation for the gauge torus `K` on `mu_K^{-1}(0)^{st}`. -/
def GaugeRel {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (p q : StableMomentPt k A) : Prop :=
  ∃ t : Torus k m, InGaugeK A t ∧ torusActD t p.1 = q.1

/-- The hypertoric variety `M(A, eta) = mu_K^{-1}(0)^{st} / K`. -/
def HypertoricVar (k : Type) [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m) : Type :=
  Quot (GaugeRel (k := k) A)

/-- Membership of `x in M(A, eta)` in the complex moment map fiber `p^{-1}(lam)`. -/
def InMomentFiber {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (lam : Fin n → k) (x : HypertoricVar k A) : Prop :=
  ∃ p : StableMomentPt k A, Quot.mk (GaugeRel A) p = x ∧
    ∀ e : Fin m, p.1.z e * p.1.w e = evalLinear A e lam

/-- Two points of `M(A, eta)` lie in the same residual `T = D / K`-orbit. -/
def SameTOrbit {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (x y : HypertoricVar k A) : Prop :=
  ∃ (p q : StableMomentPt k A) (t : Torus k m),
    Quot.mk (GaugeRel A) p = x ∧ Quot.mk (GaugeRel A) q = y ∧ torusActD t p.1 = q.1

/-- Membership of `g in T = (k^*)^n` in the stabilizer `Stab_T(x)` of `x in M(A, eta)`. -/
def InTStab {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (x : HypertoricVar k A) (g : Torus k n) : Prop :=
  ∃ (p : StableMomentPt k A) (t s : Torus k m),
    Quot.mk (GaugeRel A) p = x ∧ betaMap A t = g ∧ InGaugeK A s ∧
      torusActD (torusMul s t) p.1 = p.1

/-- The set of `T`-orbits inside the complex moment map fiber `p^{-1}(lam)`. -/
def OrbitInFiber {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (lam : Fin n → k) : Type :=
  Quot (fun x y : { x : HypertoricVar k A // InMomentFiber A lam x } => SameTOrbit A x.1 y.1)

/-- Sign vectors feasible for the arrangement `(A, eta)` and compatible with the
flat `F_lam = { e | <a_e, lam> = 0 }` of `lam in k^n`. -/
def FeasSign {k : Type} [Field k] {n m : Nat} (A : ArrData n m)
    (lam : Fin n → k) (eps : Fin m → Sign) : Prop :=
  OpenFace A eps ∧ ∀ e : Fin m, (evalLinear A e lam = 0 ↔ eps e ≠ .both)

/-- The flat `F_lam = { e in Fin m | <a_e, lam> = 0 }` of hyperplanes vanishing at `lam`. -/
def flatOf {k : Type} [Field k] [DecidableEq k] {n m : Nat} (A : ArrData n m)
    (lam : Fin n → k) : Finset (Fin m) :=
  Finset.univ.filter (fun e => evalLinear A e lam = 0)

/-- Ordered list of edges `(i, j)` with `i < j` in the complete graph `K_d`. -/
def braidEdges (d : Nat) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun i =>
    ((List.finRange d).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)

/-- The smooth cooriented braid arrangement `B_d` in dimension `d - 1` with
normal vectors `e_i - e_j` (in `Z^d / Z(1,...,1) ~= Z^{d-1}`) and explicit
generic base-3 affine shifts `eta_e = 3^e`. -/
def braidArr (d : Nat) : ArrData (d - 1) (braidEdges d).length where
  a e r :=
    let p := (braidEdges d)[e.1]'e.2
    (if p.1.1 = r.1 then (1 : Int) else 0) - (if p.2.1 = r.1 then 1 else 0)
  eta e := (3 ^ e.1 : Rat)

/-- Main theorem answering MathOverflow 392353:
(1) For every smooth unimodular hypertoric variety `M(A, eta)` over any field `k`:
  - The gauge torus `K` acts freely on `mu_K^{-1}(0)^{st}`, every point lies in a
    unique complex moment map fiber `p^{-1}(lam)`, and `T`-orbits preserve fibers.
  - For every `lam in k^n`, the `T`-orbits in `p^{-1}(lam)` are in explicit bijection
    with `FeasSign A lam`, and the number of `T`-orbits is finite and bounded by
    `3^{|F_lam|}`.
  - For every `x in p^{-1}(lam)` represented by `p` with signed support `eps`,
    `Stab_T(x)` is isomorphic as a group to `(k^*)^{|Z(eps)|}`.
  - For generic `lam` (with `F_lam = empty`), `p^{-1}(lam)` is a single free `T`-orbit.
  - Every feasible orbit `eps` in `p^{-1}(lam)` lies in the face-closure of an open
    `n`-dimensional free `T`-orbit (`zeroSet eps_max = empty`).
(2) For the braid arrangement `B_d` (`d >= 2`):
  - `B_d` is smooth and unimodular.
  - The central fiber `p^{-1}(0)` of `M(B_d)` contains at least two distinct open
    `(d - 1)`-dimensional free `T`-orbits (hence is not a single toric variety),
    and contains at least one `T`-fixed point (stabilizer equal to all of `T`). -/
theorem main : ∀ (k : Type) [Field k] [DecidableEq k],
    (∀ (n m : Nat) (A : ArrData n m), IsSmoothUnimodular A →
      -- (1a) Free gauge action on mu_K^{-1}(0)^{st}
      (∀ (p : StableMomentPt k A) (t : Torus k m),
        InGaugeK A t → torusActD t p.1 = p.1 → t = torusOne k m) ∧
      -- (1b) Unique complex moment map fiber and T-invariance
      (∀ (x : HypertoricVar k A),
        (∃ lam : Fin n → k, InMomentFiber A lam x) ∧
        (∀ lam₁ lam₂, InMomentFiber A lam₁ x → InMomentFiber A lam₂ x → lam₁ = lam₂)) ∧
      (∀ (lam : Fin n → k) (x y : HypertoricVar k A),
        InMomentFiber A lam x → SameTOrbit A x y → InMomentFiber A lam y) ∧
      -- (1c) Exact bijection of T-orbits in p^{-1}(lam) with FeasSign A lam, and finiteness <= 3^{|F_lam|}
      (∀ (lam : Fin n → k),
        (∃ f : OrbitInFiber (k := k) A lam → { eps : Fin m → Sign // FeasSign A lam eps },
          Function.Bijective f) ∧
        (∃ (N : Nat) (inj : { eps : Fin m → Sign // FeasSign A lam eps } → Fin N),
          Function.Injective inj ∧ N ≤ 3 ^ (flatOf A lam).card)) ∧
      -- (1d) Exact stabilizer group isomorphism Stab_T(x) ~= (k^*)^{|Z(eps)|}
      (∀ (p : StableMomentPt k A),
        let eps : Fin m → Sign := fun e => signOfPair (p.1.z e) (p.1.w e)
        let x : HypertoricVar k A := Quot.mk (GaugeRel A) p
        ∃ φ : ({ e : Fin m // e ∈ zeroSet eps } → kˣ) → { g : Torus k n // InTStab A x g },
          Function.Bijective φ ∧
          ∀ u₁ u₂, (φ (fun e => u₁ e * u₂ e)).1 = torusMul (φ u₁).1 (φ u₂).1) ∧
      -- (1e) Generic fiber (F_lam = empty) is a single free T-orbit
      (∀ (lam : Fin n → k), (∀ e : Fin m, evalLinear A e lam ≠ 0) →
        (∃ x : HypertoricVar k A, InMomentFiber A lam x) ∧
        (∀ x y : HypertoricVar k A, InMomentFiber A lam x → InMomentFiber A lam y → SameTOrbit A x y) ∧
        (∀ (x : HypertoricVar k A) (g : Torus k n),
          InMomentFiber A lam x → (InTStab A x g ↔ g = torusOne k n))) ∧
      -- (1f) Chamber stratification: every orbit lies in the face-closure of an open free orbit
      (∀ (lam : Fin n → k) (eps : Fin m → Sign), FeasSign A lam eps →
        ∃ eps_max : Fin m → Sign,
          FeasSign A lam eps_max ∧ zeroSet eps_max = ∅ ∧ FaceLe eps eps_max)) ∧
    -- (2) Braid arrangement B_d (d >= 2): smooth unimodular, >= 2 open free orbits & >= 1 T-fixed point in p^{-1}(0)
    (∀ d : Nat, 2 ≤ d →
      IsSmoothUnimodular (braidArr d) ∧
      (∃ x₁ x₂ : HypertoricVar k (braidArr d),
        InMomentFiber (braidArr d) (fun _ => (0 : k)) x₁ ∧
        InMomentFiber (braidArr d) (fun _ => (0 : k)) x₂ ∧
        ¬ SameTOrbit (braidArr d) x₁ x₂ ∧
        (∀ g, InTStab (braidArr d) x₁ g ↔ g = torusOne k (d - 1)) ∧
        (∀ g, InTStab (braidArr d) x₂ g ↔ g = torusOne k (d - 1))) ∧
      (∃ x₀ : HypertoricVar k (braidArr d),
        InMomentFiber (braidArr d) (fun _ => (0 : k)) x₀ ∧
        ∀ g : Torus k (d - 1), InTStab (braidArr d) x₀ g)) := by
  sorry

end OMA.S_mo_392353

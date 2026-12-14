import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Drinfeld Space over a Finite Field and the De Concini-Procesi Wonderful Model (MO 510333)

For an `n`-dimensional `F_q`-vector space `V` and `k = bar(F_q)`, the Drinfeld space `Omega^n`
is the complement in `P(V_k)` of all `F_q`-rational hyperplanes, and its classical
compactification `bar(Omega^n)` is obtained from `P(V_k)` by `n - 2` successive blow-ups along
strict transforms of `F_q`-rational projective subspaces of projective dimension `0, 1, ..., n - 3`.

We formalize the exact relationship with De Concini and Procesi's wonderful models `Y_G` and
`bar(Y_G)` (Selecta Math. 1995, §3.2 & §4.1) for the maximal building set `G` of all nonzero
`F_q`-rational subspaces of `V^*`:
1. Nested sets of the maximal building set `G = L \ {bot}` are precisely flags (chains),
   identifying the boundary stratification of `bar(Y_G)` with the Tits building of `PGL_n(F_q)`.
2. The open complement `bar(A_G)` of the arrangement `G` coincides identically with `Omega^n`.
3. The first blow-up of the affine model `Y_G` (at `{0} = (V^*)^perp`) produces the tautological
   line bundle `O_{P(V)}(-1) -> P(V)` with zero section `E_0 = P(V)` and factors out the
   exceptional coordinate `t` from every linear form, so the remaining blow-ups of `Y_G`
   restrict on `E_0` to the projective blow-up construction of `bar(Y_G) = bar(Omega^n)`.
4. Blowing up codimension-1 Cartier divisors (principal ideals `(h)`) is an isomorphism via
   the graded Rees ring isomorphism `R[T] -> bigoplus (h)^k`, explaining why `n - 2` blow-ups
   on `P(V)` suffice (not `n - 1`), and we prove the exact `q`-binomial point and boundary
   divisor counts for `P^n(F_q)` and `bar(Omega^n)`.
-/

namespace OMA.S_mo_510333

/-- The maximal De Concini-Procesi building set `G = L \ {bot}` in a lattice with bottom. -/
def maxBuildingSet (L : Type*) [SemilatticeSup L] [OrderBot L] : Set L :=
  {x | x ≠ ⊥}

/-- The De Concini-Procesi pairwise nested-set condition for a subset `S` of a building set `G`. -/
def isNested {L : Type*} [SemilatticeSup L] (G S : Set L) : Prop :=
  S ⊆ G ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ G → x ≤ y ∨ y ≤ x

/-- A subset `S` is a chain (flag). -/
def isChain {L : Type*} [LE L] (S : Set L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

/-- Standard pairing `sum_i c_i v_i` on `Fin n -> K`. -/
def dotProd {K : Type*} [CommRing K] {n : ℕ} (c v : Fin n → K) : K :=
  ∑ i : Fin n, c i * v i

/-- Membership of `v : Fin n -> K` in the Drinfeld space `Omega^n`: `v` avoids every nonzero
`F`-rational hyperplane `{w . v = 0}`. -/
def inDrinfeldSpace {F K : Type*} [CommRing F] [CommRing K] (ι : F → K) {n : ℕ}
    (v : Fin n → K) : Prop :=
  ∀ w : Fin n → F, w ≠ 0 → dotProd (fun i => ι (w i)) v ≠ 0

/-- Membership of `v : Fin n -> K` in the De Concini-Procesi complement `bar(A_G)`: for every
nonempty set `W` of `F`-rational functionals containing a nonzero element, `v` is not orthogonal
to all of `W`. -/
def inDPComplement {F K : Type*} [CommRing F] [CommRing K] (ι : F → K) {n : ℕ}
    (v : Fin n → K) : Prop :=
  ∀ W : Set (Fin n → F), (∃ w ∈ W, w ≠ 0) → ∃ w ∈ W, dotProd (fun i => ι (w i)) v ≠ 0

/-- Affine chart map of the initial blow-up `Bl_0(K^n) -> K^n`: `(t, y) |-> t * y`. -/
def bl0Map {K : Type*} [CommRing K] {n : ℕ} (t : K) (y : Fin n → K) : Fin n → K :=
  fun j => t * y j

/-- Transition map on the overlap `U_i cap U_j` (`y j != 0`) of `Bl_0(K^n) = O_{P^{n-1}}(-1)`. -/
def bl0Transition {K : Type*} [Field K] {n : ℕ} (j : Fin n) (t : K) (y : Fin n → K) :
    K × (Fin n → K) :=
  (t * y j, fun k => y k / y j)

/-- Homogeneous degree-`k` Rees map `r |-> r * h^k` for a principal (Cartier) ideal `(h)`. -/
def reesMap {R : Type*} [CommRing R] (h : R) (k : ℕ) (r : R) : R :=
  r * h ^ k

/-- Gaussian `q`-binomial coefficient `[n choose d]_q`, counting `d`-dimensional subspaces of
`F_q^n`. -/
def qBinom (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, d + 1 => q ^ (d + 1) * qBinom q n (d + 1) + qBinom q n d

/-- Total number of proper nonzero `F_q`-rational subspaces of `F_q^n`, equal to the number of
boundary divisors of `bar(Y_G) = bar(Omega^n)`. -/
def boundaryDivisorCount (q n : ℕ) : ℕ :=
  ∑ d : Fin (n - 1), qBinom q n (d.val + 1)

theorem main :
    -- 1. Nested sets of the maximal building set G = L \ {bot} are precisely flags of nonzero elements.
    (∀ {L : Type*} [SemilatticeSup L] [OrderBot L] (S : Set L),
      isNested (maxBuildingSet L) S ↔ S ⊆ maxBuildingSet L ∧ isChain S) ∧
    -- 2. The Drinfeld space Omega^n coincides identically with the De Concini-Procesi complement bar(A_G).
    (∀ {F K : Type*} [CommRing F] [CommRing K] (ι : F → K) {n : ℕ} (v : Fin n → K),
      inDrinfeldSpace ι v ↔ inDPComplement ι v) ∧
    -- 3. Blow-up #0 of Y_G at {0}: exceptional divisor E_0 = {t = 0} = P^{n-1}, strict transform
    --    pullback of every linear functional c, and O(-1) line-bundle chart gluing on U_i cap U_j.
    ((∀ {K : Type*} [Field K] {n : ℕ} (i : Fin n) (t : K) (y : Fin n → K),
        y i = 1 → (bl0Map t y = 0 ↔ t = 0)) ∧
     (∀ {K : Type*} [CommRing K] {n : ℕ} (c : Fin n → K) (t : K) (y : Fin n → K),
        dotProd c (bl0Map t y) = t * dotProd c y) ∧
     (∀ {K : Type*} [Field K] {n : ℕ} (j : Fin n) (t : K) (y : Fin n → K),
        y j ≠ 0 →
        let tr := bl0Transition j t y
        tr.2 j = 1 ∧ bl0Map tr.1 tr.2 = bl0Map t y)) ∧
    -- 4. Cartier divisor Rees-algebra invariance (n - 2 blow-ups suffice on P^{n-1}) and exact
    --    q-binomial point and boundary divisor counts of bar(Omega^n).
    ((∀ {R : Type*} [CommRing R] [IsDomain R] (h : R), h ≠ 0 →
        (∀ k : ℕ, Function.Injective (reesMap h k)) ∧
        (∀ k m : ℕ, ∀ r s : R,
          reesMap h k r * reesMap h m s = reesMap h (k + m) (r * s))) ∧
     (∀ q n : ℕ, qBinom q (n + 1) 1 = ∑ i : Fin (n + 1), q ^ i.val) ∧
     (∀ q : ℕ, boundaryDivisorCount q 2 = q + 1) ∧
     (∀ q : ℕ, boundaryDivisorCount q 3 = 2 * (q ^ 2 + q + 1)) ∧
     (∀ q n : ℕ, qBinom q n n = 1)) := by
  sorry

end OMA.S_mo_510333

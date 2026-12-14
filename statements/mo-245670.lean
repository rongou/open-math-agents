import Mathlib.Algebra.Group.Defs

/-!
# Hasse Principle for H^2 of a Maximal Torus of a Split Simply Connected Group (MathOverflow 245670)

By Tate-Nakayama / Poitou-Tate duality, the second Tate-Shafarevich group
`Sha^2(k, T)` of an algebraic torus `T` over a number field `k` split over a
finite Galois extension `K/k` with Galois group `G = Gal(K/k)` and character
lattice `M = X*(T)` is controlled by the cyclic-restriction Tate-Shafarevich
group `Sha^1_cyc(G, M) = ker(H^1(G, M) -> prod_{g in G} H^1(<g>, M))`.

We formalize the complete Galois-cohomological theorem behind MathOverflow 245670:
1. **Rank-1 tori (`Z_eps`)**: For any finite group `G` and sign homomorphism
   `eps : G -> {1, -1}`:
   - if `eps = 1` (split 1-dimensional torus), every 1-cocycle `G -> Z` is `0`;
   - if `eps` is non-trivial (quadratic non-split 1-dimensional torus), every
     1-cocycle vanishes on `ker eps`, is constant on `G \ ker eps`, is a
     coboundary iff its value on `G \ ker eps` is even, and hence
     `Sha^1_cyc(G, Z_eps) = 0`.
2. **Sp_{2n}, SO_{2n+1}, SO_{2n} (Borovoi's answer)**: For every finite group `G`
   acting on `Z^n` via signed permutations in the Weyl group `W(B_n) = (+-1)^n \rtimes S_n`,
   every cyclic-locally-trivial 1-cocycle `G -> Z^n` is a global coboundary
   (`Sha^1_cyc(G, Z^n) = 0`).
3. **SL_n (Borovoi's question)**: For every finite group `G` acting on `Z^n` (`n >= 1`)
   by permutations in `W(A_{n-1}) = S_n`, every cyclic-locally-trivial 1-cocycle
   into the character lattice `X*(T_{SL_n}) = Z^n / Z*(1,...,1)` is a global
   coboundary (`Sha^1_cyc(G, Z^n / Z*1) = 0`).
4. **Sharpness of simple connectedness (`PGL_4` counterexample)**: For the Klein
   four-group `V_4 <= S_4` acting regularly on the root lattice
   `X*(T_{PGL_4}) = {v in Z^4 : v_0 + v_1 + v_2 + v_3 = 0}`, there exists a
   1-cocycle that is a coboundary on every cyclic subgroup of `V_4` and whose
   double is a global coboundary, yet is not a global coboundary itself
   (`Sha^1_cyc(V_4, X*(T_{PGL_4})) != 0`).
-/

namespace OMA.S_mo_245670

/-- A finite group of order `N >= 1` on `Fin N`. -/
structure FinGroup (N : Nat) where
  pos : 0 < N
  one : Fin N
  mul : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c : Fin N, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin N, mul one a = a
  mul_one : ∀ a : Fin N, mul a one = a
  inv_mul : ∀ a : Fin N, mul (inv a) a = one
  mul_inv : ∀ a : Fin N, mul a (inv a) = one

/-- A sign character `eps : G -> {1, -1}` giving a rank-1 `G`-lattice `Z_eps`. -/
structure SignChar {N : Nat} (G : FinGroup N) where
  val : Fin N → Int
  is_pm : ∀ g : Fin N, val g = 1 ∨ val g = -1
  map_one : val G.one = 1
  map_mul : ∀ g h : Fin N, val (G.mul g h) = val g * val h

/-- 1-cocycle condition for a rank-1 signed `G`-lattice `Z_eps`. -/
def IsCocycle1 {N : Nat} {G : FinGroup N} (eps : SignChar G) (f : Fin N → Int) : Prop :=
  ∀ g h : Fin N, f (G.mul g h) = f g + eps.val g * f h

/-- Global 1-coboundary condition for `Z_eps`. -/
def IsCoboundary1 {N : Nat} {G : FinGroup N} (eps : SignChar G) (f : Fin N → Int) : Prop :=
  ∃ m : Int, ∀ g : Fin N, f g = eps.val g * m - m

/-- Cyclic-local 1-coboundary condition for `Z_eps`. -/
def IsLocallyTrivial1 {N : Nat} {G : FinGroup N} (eps : SignChar G) (f : Fin N → Int) : Prop :=
  ∀ g : Fin N, ∃ m : Int, f g = eps.val g * m - m

/-- A signed-permutation action of `G` on `Z^n` (image in the Weyl group
`W(B_n) = (+-1)^n \rtimes S_n`), where `(g . v)_i = sgn g i * v (perm (G.inv g) i)`. -/
structure SignedPermAction {N : Nat} (G : FinGroup N) (n : Nat) where
  perm : Fin N → Fin n → Fin n
  sgn : Fin N → Fin n → Int
  sgn_pm : ∀ g i, sgn g i = 1 ∨ sgn g i = -1
  perm_one : ∀ i, perm G.one i = i
  perm_mul : ∀ g h i, perm (G.mul g h) i = perm g (perm h i)
  sgn_one : ∀ i, sgn G.one i = 1
  sgn_mul : ∀ g h i, sgn (G.mul g h) i = sgn g i * sgn h (perm (G.inv g) i)

/-- Action of `g in G` on a vector `v : Fin n -> Int` via a signed permutation. -/
def signedAct {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (g : Fin N) (v : Fin n → Int) : Fin n → Int :=
  fun i => A.sgn g i * v (A.perm (G.inv g) i)

/-- 1-cocycle condition for `Z^n` under a signed-permutation action. -/
def IsSignedCocycle {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∀ g h : Fin N, ∀ i : Fin n, f (G.mul g h) i = f g i + signedAct A g (f h) i

/-- Global 1-coboundary condition for `Z^n` under a signed-permutation action. -/
def IsSignedCoboundary {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∃ m : Fin n → Int, ∀ g : Fin N, ∀ i : Fin n, f g i = signedAct A g m i - m i

/-- Cyclic-local 1-coboundary condition for `Z^n` under a signed-permutation action. -/
def IsSignedLocallyTrivial {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∀ g : Fin N, ∃ m : Fin n → Int, ∀ i : Fin n, f g i = signedAct A g m i - m i

/-- A pure permutation action of `G` on `Fin n` (image in `W(A_{n-1}) = S_n`). -/
structure PermAction {N : Nat} (G : FinGroup N) (n : Nat) where
  perm : Fin N → Fin n → Fin n
  perm_one : ∀ i, perm G.one i = i
  perm_mul : ∀ g h i, perm (G.mul g h) i = perm g (perm h i)

/-- Permutation action of `g in G` on `v : Fin n -> Int`. -/
def permAct {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (g : Fin N) (v : Fin n → Int) : Fin n → Int :=
  fun i => v (P.perm (G.inv g) i)

/-- 1-cocycle condition in the quotient character lattice `X*(T_{SL_n}) = Z^n / Z*(1,...,1)`:
`f(gh) = f(g) + g . f(h)` modulo constant vectors. -/
def IsSLCocycle {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∀ g h : Fin N, ∃ c : Int, ∀ i : Fin n, f (G.mul g h) i = f g i + permAct P g (f h) i + c

/-- Global 1-coboundary condition in `X*(T_{SL_n}) = Z^n / Z*(1,...,1)`. -/
def IsSLCoboundary {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∃ m : Fin n → Int, ∀ g : Fin N, ∃ d : Int, ∀ i : Fin n,
    f g i = permAct P g m i - m i + d

/-- Cyclic-local 1-coboundary condition in `X*(T_{SL_n}) = Z^n / Z*(1,...,1)`. -/
def IsSLLocallyTrivial {N n : Nat} {G : FinGroup N} (P : PermAction G n)
    (f : Fin N → Fin n → Int) : Prop :=
  ∀ g : Fin N, ∃ m : Fin n → Int, ∃ d : Int, ∀ i : Fin n,
    f g i = permAct P g m i - m i + d

/-- The Klein four-group `V_4 = Z/2 x Z/2` realized on `Fin 4` via bitwise XOR. -/
def kleinV4 : FinGroup 4 where
  pos := by omega
  one := ⟨0, by omega⟩
  mul a b := ⟨a.val ^^^ b.val, by revert a b; decide⟩
  inv a := a
  mul_assoc a b c := by
    apply Fin.ext
    revert a b c; decide
  one_mul a := by
    apply Fin.ext
    revert a; decide
  mul_one a := by
    apply Fin.ext
    revert a; decide
  inv_mul a := by
    apply Fin.ext
    revert a; decide
  mul_inv a := by
    apply Fin.ext
    revert a; decide

/-- Regular permutation action of `V_4` on `Fin 4` (giving a maximal torus in `PGL_4`). -/
def kleinRegularAction : PermAction kleinV4 4 where
  perm g i := kleinV4.mul g i
  perm_one i := kleinV4.one_mul i
  perm_mul g h i := kleinV4.mul_assoc g h i

/-- Predicate that a vector in `Z^4` lies in the root lattice
`X*(T_{PGL_4}) = I_{V_4} = {v in Z^4 : v_0 + v_1 + v_2 + v_3 = 0}`. -/
def InRootLattice4 (v : Fin 4 → Int) : Prop :=
  v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ = 0

/-- Main theorem (MathOverflow 245670):
1. Vanishing of `Sha^1_cyc(G, Z_eps)` and structure of `H^1(G, Z_eps)` for rank-1 tori.
2. Vanishing of `Sha^1_cyc(G, Z^n)` for all signed-permutation actions in `W(B_n)`
   (maximal tori of `Sp_{2n}`, `SO_{2n+1}`, `SO_{2n}`).
3. Vanishing of `Sha^1_cyc(G, Z^n / Z*1)` for all permutation actions in `S_n`
   (maximal tori of `SL_n`).
4. Explicit non-vanishing order-2 class in `Sha^1_cyc(V_4, X*(T_{PGL_4}))`, showing
   the necessity of simple connectedness. -/
theorem main :
    -- 1. Rank-1 tori (split and quadratic non-split)
    (∀ (N : Nat) (G : FinGroup N) (eps : SignChar G) (f : Fin N → Int),
      IsCocycle1 eps f →
      ((∀ g : Fin N, eps.val g = 1) → ∀ g : Fin N, f g = 0) ∧
      (∀ g : Fin N, eps.val g = 1 → f g = 0) ∧
      (∀ g h : Fin N, eps.val g = -1 → eps.val h = -1 → f g = f h) ∧
      (IsLocallyTrivial1 eps f → IsCoboundary1 eps f)) ∧
    -- 2. Sp_{2n}, SO_{2n+1}, SO_{2n}: signed-permutation actions in W(B_n)
    (∀ (N n : Nat) (G : FinGroup N) (A : SignedPermAction G n) (f : Fin N → Fin n → Int),
      IsSignedCocycle A f → IsSignedLocallyTrivial A f → IsSignedCoboundary A f) ∧
    -- 3. SL_n: permutation actions on X*(T_{SL_n}) = Z^n / Z*(1,...,1)
    (∀ (N n : Nat) (G : FinGroup N) (P : PermAction G n) (f : Fin N → Fin n → Int),
      1 ≤ n → IsSLCocycle P f → IsSLLocallyTrivial P f → IsSLCoboundary P f) ∧
    -- 4. PGL_4 counterexample: Sha^1_cyc(V_4, X*(T_{PGL_4})) != 0 (order-2 element)
    (∃ f : Fin 4 → Fin 4 → Int,
      (∀ g : Fin 4, InRootLattice4 (f g)) ∧
      (∀ g h i : Fin 4, f (kleinV4.mul g h) i = f g i + permAct kleinRegularAction g (f h) i) ∧
      (∀ g : Fin 4, ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (¬ ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, 2 * f g i = permAct kleinRegularAction g m i - m i)) := by
  sorry

end OMA.S_mo_245670

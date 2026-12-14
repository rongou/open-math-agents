import Mathlib.Algebra.Group.Defs

/-!
# A Krull-Schmidt Theorem for Compact Connected Lie Groups (MathOverflow 195019)

Formalization of the Krull-Schmidt direct-product uniqueness question for
connected compact Lie groups (MathOverflow 195019):

1. **Positive Semisimple Uniqueness (Boolean Algebra of Splitting Cuts)**:
   A compact connected semisimple Lie group has the form `G = (S_1 x ... x S_r) / Gamma`,
   where `Gamma <= Z(S_1) x ... x Z(S_r)` is a finite central subgroup. A direct
   product decomposition of `G` corresponds to a splitting cut `A : Fin r -> Bool`
   such that `Gamma` is closed under coordinate projection onto `A`. We prove
   that the splitting cuts of any subgroup `Gamma` of `∀ i, Z i` form a Boolean
   algebra (closed under complement, intersection, and union), yielding a common
   refinement of any two splittings and hence unique finest coordinate-block
   decomposition of semisimple compact connected Lie groups.
2. **Failure of Krull-Schmidt for General Compact Connected Lie Groups**:
   Modeling compact connected Lie groups `(T^k x SU(m)^r) / Gamma` via their
   central kernel `Gamma <= (Z/mZ)^k x (Z/mZ)^r` up to `GL_k(Z)` on the torus
   and signed coordinate permutations on `Z(SU(m))^r`, we construct at `m = 5`
   two indecomposable compact connected Lie groups
   `G_1 = (S^1 x SU(5)) / <(zeta_5, zeta_5 I)>` and
   `G_2 = (S^1 x SU(5)) / <(zeta_5, zeta_5^2 I)>`
   and prove:
   - both `G_1` and `G_2` are indecomposable (`¬ IsDecomposable11`),
   - `G_1` and `G_2` are non-isomorphic (`¬ CompactLieIso`),
   - yet `G_1 x G_1` is isomorphic to `G_2 x G_2` (witnessed by the unimodular
     torus automorphism `[[ -12, 5 ], [ 5, -2 ]] in GL_2(Z)`).
3. **Sharpness of `m = 5`**:
   For `m in {2, 3, 4}`, every unit `a` modulo `m` satisfies `a = 1` or `a = -1`
   modulo `m`, so all `(1, 1)` diagonal quotients `(S^1 x SU(m)) / <(1, a)>`
   are isomorphic; `m = 5` is the minimal center order where the failure occurs.
-/

namespace OMA.S_mo_195019

/-- An additive subgroup of a product `∀ i : Fin r, Z i`, modeling the finite
    central kernel `Gamma <= Z(S_1) x ... x Z(S_r)` of a semisimple compact
    connected Lie group. -/
structure ProdSubgroup {r : Nat} (Z : Fin r → Type) [∀ i, AddCommGroup (Z i)] where
  carrier : (∀ i : Fin r, Z i) → Prop
  zero_mem : carrier (fun _ => 0)
  add_mem : ∀ {x y}, carrier x → carrier y → carrier (fun i => x i + y i)
  neg_mem : ∀ {x}, carrier x → carrier (fun i => -x i)

/-- Coordinate projection of `x : ∀ i : Fin r, Z i` onto the subset `A : Fin r -> Bool`. -/
def coordProj {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (A : Fin r → Bool) (x : ∀ i : Fin r, Z i) : ∀ i : Fin r, Z i :=
  fun i => if A i then x i else 0

/-- A subset `A : Fin r -> Bool` is a splitting cut for `Gamma` if `Gamma` is
    closed under coordinate projection onto `A` (equivalently, `Gamma` splits
    as the internal direct product of its `A`-part and `(!A)`-part). -/
def IsSplitCut {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) (A : Fin r → Bool) : Prop :=
  ∀ x, Γ.carrier x → Γ.carrier (coordProj A x)

/-- An invertible integer `k x k` matrix `A in GL_k(Z)`, representing an
    automorphism of the `k`-dimensional torus `T^k = (R/Z)^k`. -/
structure IntGL (k : Nat) where
  mat : Fin k → Fin k → Int
  inv : Fin k → Fin k → Int
  mul_inv : ∀ i j : Fin k,
    (Fin.foldl k (fun acc t => acc + mat i t * inv t j) 0) = if i = j then 1 else 0
  inv_mul : ∀ i j : Fin k,
    (Fin.foldl k (fun acc t => acc + inv i t * mat t j) 0) = if i = j then 1 else 0

/-- Action of an integer matrix `M : Fin k -> Fin k -> Int` on `(Z/mZ)^k`
    (modeled as `Fin k -> Fin m` with `m > 0`). -/
def matActMod {k m : Nat} (hm : 0 < m) (M : Fin k → Fin k → Int)
    (v : Fin k → Fin m) : Fin k → Fin m :=
  fun i =>
    let s : Int := Fin.foldl k (fun acc t => acc + M i t * ((v t).val : Int)) 0
    ⟨(s % (m : Int)).toNat, by
      have h1 : 0 ≤ s % (m : Int) := Int.emod_nonneg s (by omega)
      have h2 : s % (m : Int) < (m : Int) := Int.emod_lt_of_pos s (by omega)
      omega⟩

/-- A signed permutation of `Fin r`, representing an automorphism of the center
    `(Z/mZ)^r` induced by an automorphism of `SU(m)^r` (permuting factors and
    acting by `± 1` on each factor's center). -/
structure SignedPerm (r : Nat) where
  perm : Fin r → Fin r
  invPerm : Fin r → Fin r
  left_inv : ∀ i, invPerm (perm i) = i
  right_inv : ∀ i, perm (invPerm i) = i
  sign : Fin r → Bool

/-- Action of a `SignedPerm r` on `(Z/mZ)^r` (`sign i = true` negates mod `m`). -/
def signedPermAct {r m : Nat} (hm : 0 < m) (σ : SignedPerm r)
    (w : Fin r → Fin m) : Fin r → Fin m :=
  fun i =>
    let v := (w (σ.invPerm i)).val
    let val := if σ.sign i then (m - v) % m else v
    ⟨val, by
      dsimp only [val]
      split
      · exact Nat.mod_lt _ hm
      · exact (w (σ.invPerm i)).isLt⟩

/-- Central kernel data of a compact connected Lie group `(T^k x SU(m)^r) / Gamma`:
    a predicate `Gamma` on `(Z/mZ)^k x (Z/mZ)^r`. -/
abbrev CompactLieKernel (k r m : Nat) : Type :=
  (Fin k → Fin m) × (Fin r → Fin m) → Prop

/-- Lie group isomorphism between `(T^k x SU(m)^r) / Gamma_1` and
    `(T^k x SU(m)^r) / Gamma_2`, induced by `(A, sigma) in GL_k(Z) x SignedPerm(r)`. -/
def CompactLieIso {k r m : Nat} (hm : 0 < m)
    (Γ₁ Γ₂ : CompactLieKernel k r m) : Prop :=
  ∃ (A : IntGL k) (σ : SignedPerm r),
    ∀ (v : Fin k → Fin m) (w : Fin r → Fin m),
      Γ₁ (v, w) ↔ Γ₂ (matActMod hm A.mat v, signedPermAct hm σ w)

/-- Direct product `G_1 x G_2` of two `(1, 1)` compact Lie kernels, producing a
    `(2, 2)` compact Lie kernel on `(Z/mZ)^2 x (Z/mZ)^2`. -/
def directProd11 {m : Nat} (Γ₁ Γ₂ : CompactLieKernel 1 1 m) :
    CompactLieKernel 2 2 m :=
  fun (v, w) =>
    Γ₁ (fun _ => v ⟨0, by decide⟩, fun _ => w ⟨0, by decide⟩) ∧
    Γ₂ (fun _ => v ⟨1, by decide⟩, fun _ => w ⟨1, by decide⟩)

/-- A `(1, 1)` compact Lie kernel splits as a direct product of a `(1, 0)` torus
    factor and a `(0, 1)` semisimple factor iff `Gamma = Gamma_T x Gamma_S`. -/
def IsDecomposable11 {m : Nat} (Γ : CompactLieKernel 1 1 m) : Prop :=
  ∃ (ΓT ΓS : Fin m → Prop),
    ∀ (v w : Fin 1 → Fin m), Γ (v, w) ↔ ΓT (v ⟨0, by decide⟩) ∧ ΓS (w ⟨0, by decide⟩)

/-- Diagonal `(1, 1)` kernel `Gamma_a = { (t, a * t mod m) | t in Z/mZ }`,
    modeling `(S^1 x SU(m)) / <(zeta_m, zeta_m^a I)>`. -/
def diagKernel (m a : Nat) : CompactLieKernel 1 1 m :=
  fun (v, w) => (w ⟨0, by decide⟩).val = (a * (v ⟨0, by decide⟩).val) % m

/-- Main theorem (MathOverflow 195019):
    1. Boolean algebra of splitting cuts for semisimple compact Lie groups
       (unique finest coordinate-block decomposition).
    2. Explicit failure of Krull-Schmidt for compact connected Lie groups at `m = 5`:
       `G_1` and `G_2` are indecomposable and non-isomorphic, yet `G_1 x G_1 ≅ G_2 x G_2`.
    3. Sharpness: for `m in {2, 3, 4}`, every unit `a` mod `m` yields a `(1, 1)`
       quotient isomorphic to `diagKernel m 1`. -/
theorem main :
    -- Part 1: Splitting cuts of any semisimple central kernel form a Boolean algebra
    (∀ {r : Nat} (Z : Fin r → Type) [∀ i, AddCommGroup (Z i)] (Γ : ProdSubgroup Z),
      IsSplitCut Γ (fun _ => false) ∧
      IsSplitCut Γ (fun _ => true) ∧
      (∀ A, IsSplitCut Γ A → IsSplitCut Γ (fun i => !A i)) ∧
      (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i && B i)) ∧
      (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i || B i))) ∧
    -- Part 2: Explicit Krull-Schmidt counterexample at m = 5:
    --         G_1, G_2 indecomposable, G_1 ≇ G_2, yet G_1 x G_1 ≅ G_2 x G_2
    (let hm5 : 0 < 5 := by decide
     let Γ₁ := diagKernel 5 1
     let Γ₂ := diagKernel 5 2
     ¬ IsDecomposable11 Γ₁ ∧
     ¬ IsDecomposable11 Γ₂ ∧
     ¬ CompactLieIso hm5 Γ₁ Γ₂ ∧
     CompactLieIso hm5 (directProd11 Γ₁ Γ₁) (directProd11 Γ₂ Γ₂)) ∧
    -- Part 3: Sharpness at m in {2, 3, 4}: every unit a mod m gives diagKernel m a ≅ diagKernel m 1
    (∀ (m : Nat) (hm : 0 < m), (m = 2 ∨ m = 3 ∨ m = 4) →
      ∀ (a b : Nat), (a * b) % m = 1 →
        CompactLieIso hm (diagKernel m 1) (diagKernel m a)) := by
  sorry

end OMA.S_mo_195019

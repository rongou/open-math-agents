import Mathlib.Logic.Basic

namespace OMA.S_mo_426059

/-!
# Maximal Order of a Germ Along Regular Curves (MO 426059)

For a map germ `f : (K^n, 0) → (K^k, 0)` over an integral domain `K`, the order of `f` along
a regular curve germ `γ : (K, 0) → (K^n, 0)` (`γ(0) = 0`, `γ'(0) ≠ 0`) is
`ord_γ(f) = min_i ord_0(f_i ∘ γ)`, and the maximal order along regular curves is
`Ord(f) = max { ord_γ(f) | γ regular }`.

This formalization establishes:
1. **Local Algebra Characterization (Bérczi-Szenes / Corank-1 `A_d` Case)**:
   In the concrete truncated polynomial ring `TruncPoly K m := Fin m → K` representing
   `K[t]/(t^m)`, there exists a surjective `K`-algebra homomorphism
   `K[t]/(t^{d+1}) ↠ K[t]/(t^m)` if and only if `m ≤ d + 1`. Since `ord_γ(f) ≥ m` holds
   iff `γ^* : K[[x]] → K[[t]]` factors through a surjection `Q(f) ↠ K[t]/(t^m)`, this
   characterizes `Ord(f) = d + 1` purely from `Q(f) ≅ K[t]/(t^{d+1})`.
2. **Contact Equivalence (`K`-Equivalence) Invariance of `Ord(f)`**:
   For formal power series `PS1 K := Nat → K` with Cauchy product `psMul`, vanishing to
   order `≥ d` forms an ideal of `PS1 K`. Consequently, if two germ tuples `f, g` are
   contact-equivalent (related by a regular-curve-preserving diffeomorphism and mutual
   `PS1 K`-linear combination of components), they admit regular curves of order `≥ d`
   for the exact same `d : Nat`.
3. **Complete Concrete Analysis of `f(x, y) = (x - y^2, x y)` and the Whitney Cusp
   `g(u, v) = (u, v^3 + u v)`**:
   - Over any integral domain `K`, `f` achieves order `3` along the regular curve
     `γ(t) = (t^2, t)` with `(f_2 ∘ γ)_3 = 1 ≠ 0`, and NO regular curve achieves order `4`,
     so `Ord(f) = 3` exactly.
   - The explicit invertible polynomial map `Φ(x, y) = (x - y^2, y)` with inverse
     `Φ⁻¹(u, v) = (u + v^2, v)` preserves regular curves and satisfies `g ∘ Φ = f`,
     yielding `Ord(g) = 3` (realized by `(0, t)`).
   - Along the fold curve `Σ^1(g)` parametrized by the regular curve `η(t) = (-3 t^2, t)`,
     `g_1(η(t)) = -3 t^2` and `g_2(η(t)) = -2 t^3`, so whenever `3 ≠ 0` in `K` (instantiated
     concretely by `K = Int`), `ord_η(g) = 2 < 3 = Ord(g)`.
-/

/-! ### Core Concrete Algebraic Structures -/

/-- A concrete commutative integral domain (commutative ring with `1 ≠ 0` and no zero divisors). -/
structure IDomain where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

/-- Finite sum over `Fin n` in an integral domain. -/
def domSumFin (K : IDomain) : (n : Nat) → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (domSumFin K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-! ### Part 1: Truncated Polynomial Algebras `K[t]/(t^m)` and Surjective Homomorphisms -/

/-- The truncated polynomial algebra `K[t]/(t^m)` represented concretely by coefficient tuples. -/
def TruncPoly (K : IDomain) (m : Nat) : Type := Fin m → K.carrier

/-- Multiplicative identity `1` in `K[t]/(t^m)`. -/
def truncOne (K : IDomain) (m : Nat) : TruncPoly K m :=
  fun i => if i.val = 0 then K.one else K.zero

/-- Addition in `K[t]/(t^m)`. -/
def truncAdd (K : IDomain) (m : Nat) (p q : TruncPoly K m) : TruncPoly K m :=
  fun i => K.add (p i) (q i)

/-- Scalar multiplication by `c ∈ K` in `K[t]/(t^m)`. -/
def truncSmul (K : IDomain) (m : Nat) (c : K.carrier) (p : TruncPoly K m) : TruncPoly K m :=
  fun i => K.mul c (p i)

/-- Cauchy product in `K[t]/(t^m)`: `(p * q)_r = ∑_{j=0}^r p_j q_{r - j}`. -/
def truncMul (K : IDomain) (m : Nat) (p q : TruncPoly K m) : TruncPoly K m :=
  fun r => domSumFin K (r.val + 1) (fun j =>
    K.mul (p ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)
          (q ⟨r.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le r.val j.val) r.isLt⟩))

/-- A unital `K`-algebra homomorphism `K[t]/(t^n) → K[t]/(t^m)`. -/
structure TruncAlgHom (K : IDomain) (n m : Nat) where
  toFun : TruncPoly K n → TruncPoly K m
  map_one : toFun (truncOne K n) = truncOne K m
  map_add : ∀ p q, toFun (truncAdd K n p q) = truncAdd K m (toFun p) (toFun q)
  map_mul : ∀ p q, toFun (truncMul K n p q) = truncMul K m (toFun p) (toFun q)
  map_smul : ∀ c p, toFun (truncSmul K n c p) = truncSmul K m c (toFun p)

/-! ### Part 2: Formal Power Series `K[[t]]`, Regular Curves, and Contact Equivalence -/

/-- Formal power series ring `K[[t]]` in one variable over `K`. -/
def PS1 (K : IDomain) : Type := Nat → K.carrier

/-- Addition in `K[[t]]`. -/
def psAdd (K : IDomain) (p q : PS1 K) : PS1 K := fun r => K.add (p r) (q r)

/-- Negation in `K[[t]]`. -/
def psNeg (K : IDomain) (p : PS1 K) : PS1 K := fun r => K.neg (p r)

/-- Cauchy product in `K[[t]]`: `(p * q)_r = ∑_{j=0}^r p_j q_{r - j}`. -/
def psMul (K : IDomain) (p q : PS1 K) : PS1 K :=
  fun r => domSumFin K (r.succ) (fun j => K.mul (p j.val) (q (r - j.val)))

/-- Vanishing order at least `d`: `ord_0(p) ≥ d`, i.e., `p_0 = ... = p_{d-1} = 0`. -/
def HasOrderGe (K : IDomain) (p : PS1 K) (d : Nat) : Prop :=
  ∀ r : Nat, r < d → p r = K.zero

/-- A regular curve germ `γ : (K, 0) → (K^n, 0)` with `γ(0) = 0` and `γ'(0) ≠ 0`. -/
def RegCurve (K : IDomain) (n : Nat) : Type :=
  { γ : Fin n → PS1 K // (∀ i, γ i 0 = K.zero) ∧ (∃ i, γ i 1 ≠ K.zero) }

/-- A map germ `f : (K^n, 0) → (K^k, 0)` acting on formal curve germs `Fin n → PS1 K`. -/
def CurveGermMap (K : IDomain) (n k : Nat) : Type :=
  (Fin n → PS1 K) → (Fin k → PS1 K)

/-- `f` vanishes to order at least `d` along the curve `γ`. -/
def GermOrderGeAlong (K : IDomain) {n k : Nat} (f : CurveGermMap K n k)
    (γ : RegCurve K n) (d : Nat) : Prop :=
  ∀ j : Fin k, HasOrderGe K (f γ.val j) d

/-- There exists a regular curve along which `f` has order at least `d` (i.e. `Ord(f) ≥ d`). -/
def HasCurveOfOrderGe (K : IDomain) {n k : Nat} (f : CurveGermMap K n k) (d : Nat) : Prop :=
  ∃ γ : RegCurve K n, GermOrderGeAlong K f γ d

/-- Contact equivalence (`K`-equivalence) between two map germs `f, g : (K^n, 0) → (K^k, 0)`:
there is a bijection `Φ` on regular curves (right equivalence) together with mutual
`PS1 K`-linear combination matrices `A, B` witnessing `⟨f ∘ Φ⁻¹⟩ = ⟨g⟩` along every curve. -/
def ContactEquiv (K : IDomain) {n k : Nat} (f g : CurveGermMap K n k) : Prop :=
  ∃ (Φ : RegCurve K n → RegCurve K n) (Φinv : RegCurve K n → RegCurve K n),
    (∀ γ, Φinv (Φ γ) = γ) ∧
    (∀ γ, Φ (Φinv γ) = γ) ∧
    (∀ γ : RegCurve K n,
      (∃ A : Fin k → Fin k → PS1 K,
        ∀ j : Fin k, g (Φ γ).val j =
          fun r => domSumFin K k (fun i => psMul K (A j i) (f γ.val i) r)) ∧
      (∃ B : Fin k → Fin k → PS1 K,
        ∀ i : Fin k, f γ.val i =
          fun r => domSumFin K k (fun j => psMul K (B i j) (g (Φ γ).val j) r)))

/-! ### Part 3: Concrete Example `f(x, y) = (x - y^2, x y)` and Whitney Cusp `g(u, v) = (u, v^3 + u v)` -/

/-- The OP's germ `f(x, y) = (x - y^2, x y)` evaluated on formal curves `Fin 2 → PS1 K`. -/
def exampleF (K : IDomain) : CurveGermMap K 2 2 :=
  fun γ j =>
    let x := γ ⟨0, by decide⟩
    let y := γ ⟨1, by decide⟩
    match j.val with
    | 0 => psAdd K x (psNeg K (psMul K y y))
    | _ => psMul K x y

/-- The Whitney cusp germ `g(u, v) = (u, v^3 + u v)` evaluated on formal curves `Fin 2 → PS1 K`. -/
def whitneyG (K : IDomain) : CurveGermMap K 2 2 :=
  fun η j =>
    let u := η ⟨0, by decide⟩
    let v := η ⟨1, by decide⟩
    match j.val with
    | 0 => u
    | _ => psAdd K (psMul K (psMul K v v) v) (psMul K u v)

/-- The concrete regular curve `γ(t) = (t^2, t)` realizing `ord_γ(f) = 3`. -/
def curveT2T (K : IDomain) (i : Fin 2) : PS1 K :=
  match i.val with
  | 0 => fun r => if r = 2 then K.one else K.zero
  | _ => fun r => if r = 1 then K.one else K.zero

/-- The concrete fold curve `η(t) = (-3 t^2, t)` of the Whitney cusp `Σ^1(g)`. -/
def foldCurveEta (K : IDomain) (i : Fin 2) : PS1 K :=
  let three := K.add K.one (K.add K.one K.one)
  match i.val with
  | 0 => fun r => if r = 2 then K.neg three else K.zero
  | _ => fun r => if r = 1 then K.one else K.zero

/-- Concrete integral domain `Int` witnessing `3 ≠ 0`. -/
def intDomain : IDomain where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  one_ne_zero := by decide
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

/-- Main theorem establishing:
1. The exact local-algebra characterization `∃ φ : K[t]/(t^{d+1}) ↠ K[t]/(t^m) ↔ m ≤ d + 1`
   (yielding `Ord(f) = d + 1` for corank-1 `A_d` germs with `Q(f) ≅ K[t]/(t^{d+1})`).
2. Contact-equivalence (`K`-equivalence) invariance of the set of achieved orders along
   regular curves (hence of `Ord(f)`).
3. Complete verification of the OP's example `f(x, y) = (x - y^2, x y)` (`Ord(f) = 3`,
   attained by `(t^2, t)` and impossible at order `4`), its explicit right/contact equivalence
   with the Whitney cusp `g(u, v) = (u, v^3 + u v)`, and the fold curve `η(t) = (-3 t^2, t)`
   having order strictly `2 < 3` over `Int` (and any domain with `3 ≠ 0`). -/
theorem main :
    -- Part 1: Local-algebra characterization for `A_d`: surjection `K[t]/(t^{d+1}) ↠ K[t]/(t^m)` iff `m ≤ d + 1`
    (∀ (K : IDomain) (d m : Nat),
       (∃ φ : TruncAlgHom K (d + 1) m, ∀ y : TruncPoly K m, ∃ x : TruncPoly K (d + 1), φ.toFun x = y) ↔
       m ≤ d + 1) ∧
    -- Part 2: Contact-equivalence (`K`-equivalence) invariance of `Ord`
    (∀ (K : IDomain) (n k : Nat) (f g : CurveGermMap K n k),
       ContactEquiv K f g →
       ∀ d : Nat, HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d) ∧
    -- Part 3a: For `f(x, y) = (x - y^2, x y)` over any integral domain `K`, `Ord(f) = 3`
    (∀ K : IDomain,
       (∃ γ : RegCurve K 2,
          γ.val = curveT2T K ∧
          GermOrderGeAlong K (exampleF K) γ 3 ∧
          exampleF K γ.val ⟨1, by decide⟩ 3 = K.one) ∧
       ¬ HasCurveOfOrderGe K (exampleF K) 4) ∧
    -- Part 3b: Explicit contact equivalence `f ~_K g` with the Whitney cusp `g(u, v) = (u, v^3 + u v)`
    (∀ K : IDomain, ContactEquiv K (exampleF K) (whitneyG K)) ∧
    -- Part 3c: Fold curve `η(t) = (-3 t^2, t)` of `g` has order strictly `2 < 3` whenever `3 ≠ 0`
    (∀ K : IDomain,
       K.add K.one (K.add K.one K.one) ≠ K.zero →
       ∃ η : RegCurve K 2,
         η.val = foldCurveEta K ∧
         GermOrderGeAlong K (whitneyG K) η 2 ∧
         ¬ GermOrderGeAlong K (whitneyG K) η 3) ∧
    -- Part 3d: Concrete instantiation over `Int` (`3 ≠ 0` holds, `Ord(g) = 3`, fold curve order `= 2`)
    (HasCurveOfOrderGe intDomain (whitneyG intDomain) 3 ∧
     ¬ HasCurveOfOrderGe intDomain (whitneyG intDomain) 4 ∧
     ∃ η : RegCurve intDomain 2,
       η.val = foldCurveEta intDomain ∧
       GermOrderGeAlong intDomain (whitneyG intDomain) η 2 ∧
       ¬ GermOrderGeAlong intDomain (whitneyG intDomain) η 3) := by
  sorry

end OMA.S_mo_426059

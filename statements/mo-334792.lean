import Mathlib.Algebra.Field.Defs

/-!
# Drinfeld Polynomial Theorem for the Yangian `Y(gl_2)` / `Y(sl_2)`

Formalization of `mo-334792` (*Drinfeld Polynomial for Yangian Y(sl_2)*).

Over any field `k` of characteristic zero, we formalize the RTT presentation of the
Yangian `Y(gl_2)` (with `Y(sl_2)`-highest-weight normalization `T_{22}(u) v_0 = v_0`),
its matrix-multiplication coproduct, evaluation representations, direct singular-vector
calculation, and Drinfeld's finite-dimensionality theorem:

1. **Coproduct closure**: The tensor product of any two `Y(gl_2)`-representations via the
   matrix-multiplication coproduct `Delta(T_{ij}(u)) = sum_a T_{ia}(u) \otimes T_{aj}(u)`
   satisfies the RTT Yang-Baxter relations.
2. **Evaluation modules and `2^N`-dimensional tensor products**: For any `a_1, ..., a_N : k`,
   there is a `2^N`-dimensional representation `W = L(a_1) \otimes ... \otimes L(a_N)` with
   a nonzero highest-weight vector whose highest-weight series `d(u) = 1 + sum_{r>=1} d_r u^{-r}`
   satisfies the Drinfeld polynomial identity `P(u) d(u) = P(u + 1)` for
   `P(u) = prod_{i=1}^N (u - a_i)`.
3. **Direct singular-vector calculation (Chari-Pressley / Drinfeld)**: For any highest-weight
   representation whose highest weight is determined by a monic degree-`N` Drinfeld polynomial
   `P(u) = sum_{j=0}^N p_j u^j`, we have `d_1 = N` and for every `s >= 0` the vector
   `w_s = sum_{j=0}^N p_j t_{01}^{(s+j+1)} v_0` is singular (`t_{10}^{(r)} w_s = 0` for all `r >= 1`).
4. **Finite-dimensionality of irreducible highest-weight representations**: Every irreducible
   highest-weight `Y(gl_2)`-representation `V` whose highest weight is determined by a split
   Drinfeld polynomial `P(u) = prod_{i=1}^N (u - a_i)` is finite-dimensional of dimension at
   most `2^N` (every `(2^N + 1)`-tuple of vectors in `V` is linearly dependent).
-/

namespace OMA.S_mo_334792

/-- Sum of `f : Fin n -> A` in a commutative ring (here a field `k`). -/
def finSum {k : Type} [Field k] : (n : Nat) → (Fin n → k) → k
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- A vector space over a field `k`. -/
structure VecSpace (k : Type) [Field k] where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x

/-- Sum of `f : Fin n -> V.Carrier` in a `k`-vector space `V`. -/
def vecFinSum {k : Type} [Field k] (V : VecSpace k) : (n : Nat) → (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | n + 1, f =>
    V.add (vecFinSum V n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)

/-- A `k`-linear endomorphism of a `k`-vector space `V`. -/
structure LinEnd {k : Type} [Field k] (V : VecSpace k) where
  toFun : V.Carrier → V.Carrier
  map_add : ∀ x y, toFun (V.add x y) = V.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = V.smul a (toFun x)

/-- Representation of the Yangian `Y(gl_2)` in the RTT presentation:
generating series `T_{ij}(u) = delta_{ij} + sum_{r>=1} t_{ij}^{(r)} u^{-r}` satisfying
`(u - v) [T_{ij}(u), T_{kl}(v)] = T_{kj}(v) T_{il}(u) - T_{kj}(u) T_{il}(v)`. -/
structure YangianRep (k : Type) [Field k] (V : VecSpace k) where
  t : Fin 2 → Fin 2 → Nat → LinEnd V
  t_zero : ∀ (i j : Fin 2) (v : V.Carrier),
    (t i j 0).toFun v = if i = j then v else V.zero
  rtt : ∀ (i j l m : Fin 2) (r s : Nat) (v : V.Carrier),
    V.add
      (V.add ((t i j (r + 1)).toFun ((t l m s).toFun v))
             (V.neg ((t l m s).toFun ((t i j (r + 1)).toFun v))))
      (V.neg (V.add ((t i j r).toFun ((t l m (s + 1)).toFun v))
                    (V.neg ((t l m (s + 1)).toFun ((t i j r).toFun v))))) =
    V.add ((t l j s).toFun ((t i m r).toFun v))
          (V.neg ((t l j r).toFun ((t i m s).toFun v)))

/-- A `Y(gl_2)`-invariant subspace (submodule) of `V`. -/
structure YangianSubmodule {k : Type} [Field k] {V : VecSpace k}
    (ρ : YangianRep k V) where
  mem : V.Carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ x y, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ a x, mem x → mem (V.smul a x)
  t_mem : ∀ (i j : Fin 2) (r : Nat) (x : V.Carrier), mem x → mem ((ρ.t i j r).toFun x)

/-- A highest-weight vector `v0` in a `Y(gl_2)`-representation `ρ` with normalized
highest weight `(d, delta_{r,0})` (i.e. `T_{10}(u) v0 = 0`, `T_{00}(u) v0 = d(u) v0`,
`T_{11}(u) v0 = v0`). -/
structure IsHighestWeightVec {k : Type} [Field k] {V : VecSpace k}
    (ρ : YangianRep k V) (d : Nat → k) (v0 : V.Carrier) : Prop where
  ne_zero : v0 ≠ V.zero
  d_zero : d 0 = 1
  ann_raise : ∀ r : Nat, (ρ.t 1 0 (r + 1)).toFun v0 = V.zero
  eig_00 : ∀ r : Nat, (ρ.t 0 0 r).toFun v0 = V.smul (d r) v0
  eig_11 : ∀ r : Nat, (ρ.t 1 1 (r + 1)).toFun v0 = V.zero

/-- A highest-weight representation `ρ` is cyclic (generated by `v0`) and irreducible:
every `Y(gl_2)`-submodule is either `{0}` or all of `V`. -/
def IsIrredHighestWeight {k : Type} [Field k] {V : VecSpace k}
    (ρ : YangianRep k V) (d : Nat → k) (v0 : V.Carrier) : Prop :=
  IsHighestWeightVec ρ d v0 ∧
  ∀ M : YangianSubmodule ρ, (∀ x, M.mem x → x = V.zero) ∨ (∀ x, M.mem x)

/-- The `k`-vector space `Fin n -> k` of dimension `n`. -/
def finVecSpace (k : Type) [Field k] (n : Nat) : VecSpace k where
  Carrier := Fin n → k
  zero := fun _ => 0
  add x y := fun i => x i + y i
  neg x := fun i => -x i
  smul a x := fun i => a * x i
  add_assoc x y z := funext fun i => add_assoc (x i) (y i) (z i)
  zero_add x := funext fun i => zero_add (x i)
  add_zero x := funext fun i => add_zero (x i)
  add_comm x y := funext fun i => add_comm (x i) (y i)
  neg_add_cancel x := funext fun i => neg_add_cancel (x i)
  smul_add a x y := funext fun i => left_distrib a (x i) (y i)
  add_smul a b x := funext fun i => right_distrib a b (x i)
  mul_smul a b x := funext fun i => mul_assoc a b (x i)
  one_smul x := funext fun i => one_mul (x i)

/-- The tensor product vector space `(Fin n1 x Fin n2) -> k` of two finite-dimensional
coordinate vector spaces `k^{n1}` and `k^{n2}`. -/
def tensorVecSpace (k : Type) [Field k] (n1 n2 : Nat) : VecSpace k where
  Carrier := Fin n1 → Fin n2 → k
  zero := fun _ _ => 0
  add x y := fun i j => x i j + y i j
  neg x := fun i j => -x i j
  smul a x := fun i j => a * x i j
  add_assoc x y z := funext fun i => funext fun j => add_assoc (x i j) (y i j) (z i j)
  zero_add x := funext fun i => funext fun j => zero_add (x i j)
  add_zero x := funext fun i => funext fun j => add_zero (x i j)
  add_comm x y := funext fun i => funext fun j => add_comm (x i j) (y i j)
  neg_add_cancel x := funext fun i => funext fun j => neg_add_cancel (x i j)
  smul_add a x y := funext fun i => funext fun j => left_distrib a (x i j) (y i j)
  add_smul a b x := funext fun i => funext fun j => right_distrib a b (x i j)
  mul_smul a b x := funext fun i => funext fun j => mul_assoc a b (x i j)
  one_smul x := funext fun i => funext fun j => one_mul (x i j)

/-- Binomial coefficient `Nat.choose` defined recursively. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Polynomial addition on coefficient lists `[c_0, c_1, ..., c_N]`. -/
def polyAdd {k : Type} [Field k] : List k → List k → List k
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Multiply a polynomial `p` by `(u - a)`. -/
def polyMulLin {k : Type} [Field k] (p : List k) (a : k) : List k :=
  polyAdd (0 :: p) (p.map (fun c => -(a * c)))

/-- Split monic polynomial `prod_{i=0}^{N-1} (u - a_i)` of degree `N`. -/
def splitPoly {k : Type} [Field k] : (N : Nat) → (Fin N → k) → List k
  | 0, _ => [1]
  | N + 1, a =>
    polyMulLin (splitPoly N (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (a ⟨N, Nat.lt_succ_self N⟩)

/-- A monic polynomial `P(u) = sum_{j=0}^N p_j u^j` (with `p.length = N + 1` and
`p.getLast? = some 1`) is the Drinfeld polynomial of the highest-weight series
`d(u) = 1 + sum_{r>=1} d_r u^{-r}` if `P(u) d(u) = P(u + 1)` as formal Laurent series
in `u^{-1}`:
- Non-negative powers `u^m` (`0 <= m <= N`):
  `sum_{r=0}^{N-m} p_{m+r} d_r = sum_{j=m}^N p_j * binom(j, m)`.
- Negative powers `u^{-r}` (`r >= 1`):
  `sum_{j=0}^N p_j d_{j+r} = 0`. -/
def IsDrinfeldPoly {k : Type} [Field k] (N : Nat) (p : List k) (d : Nat → k) : Prop :=
  d 0 = 1 ∧
  p.length = N + 1 ∧
  p.getLast? = some 1 ∧
  (∀ m : Nat, m ≤ N →
    finSum (N - m + 1) (fun r => p.getD (m + r.val) 0 * d r.val) =
    finSum (N - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val) m : k))) ∧
  (∀ r : Nat, 1 ≤ r →
    finSum (N + 1) (fun j => p.getD j.val 0 * d (j.val + r)) = 0)

/-- Finite-dimensionality bound `dim_k V <= D`: any `D + 1` vectors in `V` are
linearly dependent over `k`. -/
def HasDimLe {k : Type} [Field k] (V : VecSpace k) (D : Nat) : Prop :=
  ∀ vs : Fin (D + 1) → V.Carrier,
    ∃ c : Fin (D + 1) → k,
      (∃ i : Fin (D + 1), c i ≠ 0) ∧
      vecFinSum V (D + 1) (fun i => V.smul (c i) (vs i)) = V.zero

/-- **Drinfeld Polynomial Theorem for the Yangian `Y(gl_2)` / `Y(sl_2)` (`mo-334792`)**:
Over any field `k` of characteristic zero:
1. **Coproduct closure**: The tensor product of any two finite-dimensional `Y(gl_2)`-representations
   via the matrix-multiplication coproduct `Delta(T_{ij}(u)) = sum_a T_{ia}(u) \otimes T_{aj}(u)`
   is a `Y(gl_2)`-representation.
2. **Evaluation tensor products**: For every `N : Nat` and roots `a : Fin N -> k`, there exists
   a `2^N`-dimensional `Y(gl_2)`-representation on `finVecSpace k (2 ^ N)` with a highest-weight
   vector whose highest-weight series has Drinfeld polynomial `splitPoly N a = prod_i (u - a_i)`.
3. **Direct singular-vector calculation (Chari-Pressley / Drinfeld)**: In any highest-weight
   `Y(gl_2)`-representation `ρ` whose highest weight `d` has a monic degree-`N` Drinfeld
   polynomial `p`, we have `d 1 = (N : k)`, and for every `s : Nat` the vector
   `w_s = sum_{j=0}^N p_j * t_{01}^{(s + j + 1)} v0` is annihilated by all raising operators
   `t_{10}^{(r)}` (`r >= 1`).
4. **Finite-dimensionality of irreducible highest-weight representations**: Every irreducible
   highest-weight `Y(gl_2)`-representation `V` whose highest weight is determined by a split
   Drinfeld polynomial `splitPoly N a` satisfies `HasDimLe V (2 ^ N)` (i.e. `dim_k V <= 2^N`). -/
theorem main :
    ∀ (k : Type) [Field k], (∀ n : Nat, n ≠ 0 → (n : k) ≠ 0) →
      -- 1. Coproduct closure on tensor products of finite-dimensional representations
      (∀ (n1 n2 : Nat)
        (ρ1 : YangianRep k (finVecSpace k n1))
        (ρ2 : YangianRep k (finVecSpace k n2)),
        ∃ ρ12 : YangianRep k (tensorVecSpace k n1 n2),
          ∀ (i j : Fin 2) (r : Nat) (v1 : Fin n1 → k) (v2 : Fin n2 → k)
            (p1 : Fin n1) (p2 : Fin n2),
            (ρ12.t i j r).toFun (fun x y => v1 x * v2 y) p1 p2 =
            finSum 2 (fun a =>
              finSum (r + 1) (fun q =>
                (ρ1.t i a q.val).toFun v1 p1 *
                (ρ2.t a j (r - q.val)).toFun v2 p2))) ∧
      -- 2. Existence of 2^N-dimensional evaluation tensor product with split Drinfeld polynomial
      (∀ (N : Nat) (a : Fin N → k),
        ∃ (ρW : YangianRep k (finVecSpace k (2 ^ N))) (d : Nat → k)
          (vPlus : (finVecSpace k (2 ^ N)).Carrier),
          IsHighestWeightVec ρW d vPlus ∧
          IsDrinfeldPoly N (splitPoly N a) d) ∧
      -- 3. Direct singular-vector calculation (Chari-Pressley / Drinfeld)
      (∀ (V : VecSpace k) (ρ : YangianRep k V) (d : Nat → k) (v0 : V.Carrier)
        (N : Nat) (p : List k),
        IsHighestWeightVec ρ d v0 →
        IsDrinfeldPoly N p d →
        d 1 = (N : k) ∧
        ∀ (s r : Nat),
          (ρ.t 1 0 (r + 1)).toFun
            (vecFinSum V (N + 1) (fun j =>
              V.smul (p.getD j.val 0) ((ρ.t 0 1 (s + j.val + 1)).toFun v0))) =
          V.zero) ∧
      -- 4. Finite-dimensionality of irreducible highest-weight representations
      (∀ (V : VecSpace k) (ρ : YangianRep k V) (d : Nat → k) (v0 : V.Carrier)
        (N : Nat) (a : Fin N → k),
        IsIrredHighestWeight ρ d v0 →
        IsDrinfeldPoly N (splitPoly N a) d →
        HasDimLe V (2 ^ N)) := by
  sorry

end OMA.S_mo_334792

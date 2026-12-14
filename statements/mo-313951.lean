import Mathlib.Logic.Basic

/-!
# Manifestation of Littlewood–Richardson / Schubert Structure Constants in the Root Tensor Algebra (MO-313951)

Let `(a, b)` (`a < b`) denote transpositions in `S_N`, embedded into the root vector space `V_N`
with relation `(a, b) + (b, c) = (a, c)` and simple-root basis `α_r = (r, r + 1)` (`0 ≤ r < N - 1`).
In the tensor algebra `F = T(V_N)`, each degree-`m` tensor is uniquely determined by its coordinates
in the simple-root tensor basis `{α_{r_1} ⊗ ⋯ ⊗ α_{r_m}}`, where `(a, b)` has coordinate `1` at `r`
iff `a ≤ r < b`. Consequently, the `(r_1, …, r_m)`-coordinate of the Bruhat transposition-chain sum
`T_{w/u}` (and `T_w := T_{w/id}`) counts saturated Bruhat chains `u → u(a_1, b_1) → ⋯ → w` with
`a_i ≤ r_i < b_i`.

We formalize four bridged theorems establishing the exact mechanism (via Monk's formula):
1. **Root Space Relation & Simple-Root Expansion**: `rootVec N a b + rootVec N b c = rootVec N a c`
   and `rootVec N a b = ∑_{a ≤ r < b} rootVec N r (r + 1)` for all `a < b`.
2. **Exact Iterated Monk Operator Identity**: For all `N`, `u, w`, `m`, and `r : Fin m → Fin (N - 1)`,
   iterating the concrete Monk operator `monkApply` `m` times on `deltaPerm N u` yields
   `T_skew N u w m r` identically.
3. **General Cohomology Ring Theorem**: For any associative unital structure-constant table `c` on
   a permutation basis satisfying Monk's formula for simple transpositions `s_r`,
   `T_skew N u w m r = ∑_{v ∈ basis} c u v w * T_perm N v m r`, and whenever degree-`m` Schubert
   classes lie in the span of degree-1 Monk words, the tensors `{T_perm N v m | ℓ(v) = m}` are
   linearly independent.
4. **Concrete Instantiation on `H*(Fl_3)`**: Explicit structure constants `cFl3` on all `6`
   permutations of `S_3` unconditionally satisfy the exact expansion `T_{w/u} = ∑_v c_{u,v}^w T_v`
   and linear independence of `{T_v | ℓ(v) = m}` in every degree `m`.
-/

namespace OMA.S_mo_313951

/-- Finite sum `∑_{i=0}^{m-1} f i` in `Int`. -/
def finSumInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => finSumInt m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

/-- Sum of `f` over a list in `Int`. -/
def listSumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSumInt xs f

/-- Boolean universal quantifier over `Fin m`. -/
def finAll : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, p => finAll m (fun i => p i.castSucc) && p ⟨m, Nat.lt_succ_self m⟩

/-- Decidable extensional equality of functions `Fin N → Fin N`. -/
def permEqB (N : Nat) (u v : Fin N → Fin N) : Bool :=
  finAll N (fun x => decide (u x = v x))

/-- Membership of `u` in `L` up to extensional equality `permEqB N`. -/
def memPerm (N : Nat) (u : Fin N → Fin N) : List (Fin N → Fin N) → Prop
  | [] => False
  | x :: xs => permEqB N u x = true ∨ memPerm N u xs

/-- Pairwise distinctness of a list of permutations under `permEqB N`. -/
def noDupPerm (N : Nat) : List (Fin N → Fin N) → Prop
  | [] => True
  | x :: xs => ¬ memPerm N x xs ∧ noDupPerm N xs

/-- Identity permutation on `Fin N`. -/
def idPerm (N : Nat) : Fin N → Fin N := fun x => x

/-- Right-composition of `u` with transposition `(a, b)`. -/
def compSwap {N : Nat} (u : Fin N → Fin N) (a b : Fin N) : Fin N → Fin N :=
  fun x => if x = a then u b else if x = b then u a else u x

/-- Transposition `(a, b)` on `Fin N`. -/
def swapPerm (N : Nat) (a b : Fin N) : Fin N → Fin N :=
  compSwap (idPerm N) a b

/-- Inversion count (Bruhat length `ℓ(w)`) of `w : Fin N → Fin N`. -/
def invCount (N : Nat) (w : Fin N → Fin N) : Nat :=
  let rec sumNat : (m : Nat) → (Fin m → Nat) → Nat
    | 0, _ => 0
    | m + 1, f => sumNat m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩
  sumNat N (fun i =>
    sumNat N (fun j =>
      if i.val < j.val ∧ (w j).val < (w i).val then 1 else 0))

/-- Root vector `e_a - e_b ∈ ℤ^N` representing the transposition `(a, b)` in the root space `V_N`. -/
def rootVec (N : Nat) (a b : Fin N) (k : Fin N) : Int :=
  (if k = a then (1 : Int) else 0) - (if k = b then (1 : Int) else 0)

/-- Coordinate of the skew Bruhat transposition-chain tensor `T_{w/u} ∈ V_N^{⊗ m}` in the
simple-root tensor basis `{α_{r_0} ⊗ ⋯ ⊗ α_{r_{m-1}}}`. -/
def T_skew (N : Nat) (u w : Fin N → Fin N) : (m : Nat) → (Fin m → Fin (N - 1)) → Int
  | 0, _ => if permEqB N u w then 1 else 0
  | m + 1, r =>
    finSumInt N (fun a =>
      finSumInt N (fun b =>
        if a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
           (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
           invCount N (compSwap u a b) = invCount N u + 1 then
          T_skew N (compSwap u a b) w m (fun i => r i.succ)
        else
          0))

/-- Coordinate of the Bruhat transposition-chain tensor `T_w := T_{w/id} ∈ V_N^{⊗ m}`. -/
def T_perm (N : Nat) (w : Fin N → Fin N) (m : Nat) (r : Fin m → Fin (N - 1)) : Int :=
  T_skew N (idPerm N) w m r

/-- Indicator function `δ_u` on `Fin N → Fin N`. -/
def deltaPerm (N : Nat) (u w : Fin N → Fin N) : Int :=
  if permEqB N u w then 1 else 0

/-- Single-step Monk multiplication operator by `s_r` on `ℤ[S_N]`. -/
def monkApply (N : Nat) (r : Fin (N - 1)) (f : (Fin N → Fin N) → Int)
    (w : Fin N → Fin N) : Int :=
  finSumInt N (fun a =>
    finSumInt N (fun b =>
      if a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
         invCount N (compSwap w a b) + 1 = invCount N w then
        f (compSwap w a b)
      else
        0))

/-- Iterated `m`-fold Monk multiplication operator `s_{r_0} ⋯ s_{r_{m-1}}`. -/
def monkIter (N : Nat) : (m : Nat) → (Fin m → Fin (N - 1)) →
    ((Fin N → Fin N) → Int) → (Fin N → Fin N) → Int
  | 0, _, f, w => f w
  | m + 1, r, f, w =>
    monkIter N m (fun i => r i.succ) (monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) f) w

/-- Concrete constructor for permutations in `S_3`. -/
def mkPerm3 (x0 x1 x2 : Fin 3) : Fin 3 → Fin 3 :=
  fun i => match i.val with
    | 0 => x0
    | 1 => x1
    | _ => x2

/-- The six permutations of `S_3`. -/
def p123 : Fin 3 → Fin 3 := mkPerm3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
def p213 : Fin 3 → Fin 3 := mkPerm3 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
def p132 : Fin 3 → Fin 3 := mkPerm3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
def p312 : Fin 3 → Fin 3 := mkPerm3 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
def p231 : Fin 3 → Fin 3 := mkPerm3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
def p321 : Fin 3 → Fin 3 := mkPerm3 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩

/-- Complete basis list of `S_3`. -/
def basis3 : List (Fin 3 → Fin 3) := [p123, p213, p132, p312, p231, p321]

/-- Exact Littlewood–Richardson / Schubert structure constants `c_{u,v}^w` of `H*(Fl_3)`. -/
def cFl3 (u v w : Fin 3 → Fin 3) : Int :=
  if permEqB 3 u p123 then (if permEqB 3 v w then 1 else 0)
  else if permEqB 3 v p123 then (if permEqB 3 u w then 1 else 0)
  else if permEqB 3 u p213 && permEqB 3 v p213 then (if permEqB 3 w p312 then 1 else 0)
  else if permEqB 3 u p132 && permEqB 3 v p132 then (if permEqB 3 w p231 then 1 else 0)
  else if (permEqB 3 u p213 && permEqB 3 v p132) || (permEqB 3 u p132 && permEqB 3 v p213) then
    (if permEqB 3 w p312 || permEqB 3 w p231 then 1 else 0)
  else if (permEqB 3 u p213 && permEqB 3 v p231) || (permEqB 3 u p231 && permEqB 3 v p213) then
    (if permEqB 3 w p321 then 1 else 0)
  else if (permEqB 3 u p132 && permEqB 3 v p312) || (permEqB 3 u p312 && permEqB 3 v p132) then
    (if permEqB 3 w p321 then 1 else 0)
  else 0

/-- Main theorem for MO-313951:
(1) Root-space relation `(a, b) + (b, c) = (a, c)` and exact simple-root basis expansion;
(2) Exact iterated Monk operator identity `monkIter N m r (deltaPerm N u) w = T_skew N u w m r`;
(3) General cohomology ring theorem: any associative unital structure-constant table satisfying
    Monk's formula yields `T_{w/u} = ∑_v c_{u,v}^w T_v`, and degree-1 Monk generation implies
    linear independence of `{T_v | ℓ(v) = m}`;
(4) Unconditional concrete instantiation on `H*(Fl_3)` (`S_3`) proving both `T_{w/u} = ∑_v c_{u,v}^w T_v`
    and linear independence of `{T_v | ℓ(v) = m}` in every degree `m`. -/
theorem main :
    -- Part 1: Root space relation and simple-root basis expansion
    ((∀ (N : Nat) (a b c k : Fin N),
        rootVec N a b k + rootVec N b c k = rootVec N a c k) ∧
     (∀ (N : Nat) (a b k : Fin N), a.val < b.val →
        rootVec N a b k =
          finSumInt (N - 1) (fun r =>
            if a.val ≤ r.val ∧ r.val < b.val then
              rootVec N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k
            else 0))) ∧
    -- Part 2: Exact iterated Monk operator identity
    (∀ (N : Nat) (u w : Fin N → Fin N) (m : Nat) (r : Fin m → Fin (N - 1)),
        monkIter N m r (deltaPerm N u) w = T_skew N u w m r) ∧
    -- Part 3: General cohomology ring expansion T_{w/u} = ∑_v c_{u,v}^w T_v & linear independence
    (∀ (N : Nat) (basis : List (Fin N → Fin N))
        (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int),
        noDupPerm N basis →
        memPerm N (idPerm N) basis →
        (∀ u, memPerm N u basis → ∀ a b : Fin N, a.val < b.val → memPerm N (compSwap u a b) basis) →
        (∀ v w, memPerm N v basis → memPerm N w basis →
          c (idPerm N) v w = if permEqB N v w then 1 else 0) →
        (∀ u w, memPerm N u basis → memPerm N w basis →
          c u (idPerm N) w = if permEqB N u w then 1 else 0) →
        (∀ u v x w, memPerm N u basis → memPerm N v basis → memPerm N x basis → memPerm N w basis →
          listSumInt basis (fun y => c u v y * c y x w) =
            listSumInt basis (fun y => c v x y * c u y w)) →
        (∀ u w, memPerm N u basis → memPerm N w basis → ∀ r : Fin (N - 1),
          c u (swapPerm N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
            T_skew N u w 1 (fun _ => r)) →
        (∀ u w, memPerm N u basis → memPerm N w basis →
          ∀ (m : Nat) (r : Fin m → Fin (N - 1)),
            T_skew N u w m r = listSumInt basis (fun v => c u v w * T_perm N v m r)) ∧
        (∀ (m : Nat) (coeff : (Fin N → Fin N) → Int),
          (∀ r : Fin m → Fin (N - 1),
            listSumInt basis (fun v => coeff v * T_perm N v m r) = 0) →
          (∀ v, memPerm N v basis → invCount N v = m →
            ∃ words : List (Int × (Fin m → Fin (N - 1))),
              ∀ u, memPerm N u basis →
                listSumInt words (fun p => p.1 * T_perm N u m p.2) =
                  if permEqB N v u then 1 else 0) →
          ∀ v, memPerm N v basis → invCount N v = m → coeff v = 0)) ∧
    -- Part 4: Unconditional concrete instantiation on H*(Fl_3)
    ((∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 →
        ∀ (m : Nat) (r : Fin m → Fin 2),
          T_skew 3 u w m r = listSumInt basis3 (fun v => cFl3 u v w * T_perm 3 v m r)) ∧
     (∀ (m : Nat) (coeff : (Fin 3 → Fin 3) → Int),
        (∀ r : Fin m → Fin 2,
          listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0) →
        ∀ v, memPerm 3 v basis3 → invCount 3 v = m → coeff v = 0)) := by
  sorry

end OMA.S_mo_313951

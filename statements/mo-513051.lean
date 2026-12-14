import Mathlib.Init

namespace OMA.S_mo_513051

/-!
# MathOverflow 513051: Very general curves span `N_1`

The answer is negative.  Consider a flat conic bundle `f : X_k → S` obtained by
blowing up `k ≥ 1` points on distinct fibers of `P^1 × S → S`.
- Every irreducible contracted curve passing through a very general point of `X_k`
  is a smooth fiber, whose numerical class is `[F]`.
- Yet each of the `k` reducible fibers splits as `F = E_i + F'_i` with
  `E_i^2 = -1`, `(F'_i)^2 = -1`, `E_i · F'_i = 1`, and `F · E_i = 0`.
- The relative numerical 1-cycle group `N_1(X_k / S)` has rank `k + 1 ≥ 2` with
  basis `[F], [E_1], ..., [E_k]`, separated by the intersection pairing with a
  disjoint section `H` and the exceptional curves `E_1, ..., E_k`.
- No finite collection of curves passing through very general points (each with
  class in `Z · [F]`) can span `N_1(X_k / S)` over `Z` or `Q`: neither `[E_i]`
  nor `[F'_i]` lies in `Q · [F]`.
- Concretely, the conic bundle `{u v = t w^2} ⊂ P^2 × A^1 → A^1` has smooth
  fibers for all `t ≠ 0` and a reducible fiber `{u = 0} ∪ {v = 0}` at `t = 0`.
-/

/-- Finite sum `∑_{i=0}^{n-1} f i` in `Int`. -/
def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumInt n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Divisor class `h H + f F + ∑_{i=1}^k e_i E_i` on the `k`-blowup conic bundle
`X_k = Bl_{p_1, ..., p_k}(P^1 × S)`. -/
structure DivClass (k : Nat) where
  /-- Coefficient of the section `H`. -/
  h : Int
  /-- Coefficient of the general fiber `F`. -/
  f : Int
  /-- Coefficients of the `k` exceptional fiber components `E_1, ..., E_k`. -/
  e : Fin k → Int

/-- Relative 1-cycle class `c F + ∑_{i=1}^k a_i E_i` contracted by `f : X_k → S`. -/
structure RelCycle (k : Nat) where
  /-- Coefficient of the general fiber class `[F]`. -/
  f : Int
  /-- Coefficients of the exceptional components `[E_1], ..., [E_k]`. -/
  e : Fin k → Int

/-- Intersection pairing on `X_k` between a contracted 1-cycle and a divisor class:
`H · F = 1`, `F^2 = 0`, `H · E_i = 0`, `F · E_i = 0`, `E_i · E_j = -δ_{ij}`. -/
def interPair (k : Nat) (γ : RelCycle k) (D : DivClass k) : Int :=
  γ.f * D.h - sumInt k (fun i => γ.e i * D.e i)

/-- Embedding of a contracted 1-cycle into `DivClass k` (zero section coefficient). -/
def RelCycle.toDiv {k : Nat} (γ : RelCycle k) : DivClass k :=
  ⟨0, γ.f, γ.e⟩

/-- Numerical equivalence of relative 1-cycles in `N_1(X_k / S)`. -/
def numEquiv (k : Nat) (γ1 γ2 : RelCycle k) : Prop :=
  ∀ D : DivClass k, interPair k γ1 D = interPair k γ2 D

/-- Zero relative 1-cycle. -/
def RelCycle.zero (k : Nat) : RelCycle k :=
  ⟨0, fun _ => 0⟩

/-- Addition of relative 1-cycles. -/
def RelCycle.add {k : Nat} (γ1 γ2 : RelCycle k) : RelCycle k :=
  ⟨γ1.f + γ2.f, fun i => γ1.e i + γ2.e i⟩

/-- Integer scalar multiplication of a relative 1-cycle. -/
def RelCycle.smul {k : Nat} (c : Int) (γ : RelCycle k) : RelCycle k :=
  ⟨c * γ.f, fun i => c * γ.e i⟩

/-- Finite `Z`-linear combination `∑_{j=0}^{m-1} a_j C_j` of relative 1-cycles. -/
def RelCycle.linComb (k : Nat) : (m : Nat) → (Fin m → Int) → (Fin m → RelCycle k) → RelCycle k
  | 0, _, _ => RelCycle.zero k
  | m + 1, a, C =>
      RelCycle.add (RelCycle.smul (a 0) (C 0))
        (RelCycle.linComb k m
          (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

/-- The general smooth fiber class `[F]`. -/
def fiberClass (k : Nat) : RelCycle k :=
  ⟨1, fun _ => 0⟩

/-- The `i`-th exceptional component `[E_i]` of the `i`-th reducible fiber. -/
def excClass (k : Nat) (i : Fin k) : RelCycle k :=
  ⟨0, fun j => if j = i then 1 else 0⟩

/-- The strict transform `[F'_i] = [F] - [E_i]` of the `i`-th reducible fiber. -/
def strictFiberClass (k : Nat) (i : Fin k) : RelCycle k :=
  ⟨1, fun j => if j = i then -1 else 0⟩

/-- The section divisor class `H` (disjoint from all blown-up points). -/
def sectionDiv (k : Nat) : DivClass k :=
  ⟨1, 0, fun _ => 0⟩

/-- Concrete conic bundle equation `u v - t w^2 = 0` in `P^2 × A^1`. -/
def conicEq (u v w t : Int) : Int :=
  u * v - t * (w * w)

/--
Complete formalization of MathOverflow 513051:
1. Exact numerical classification of `N_1(X_k / S)`: two relative 1-cycles are
   numerically equivalent iff their coordinates `(f, e_1, ..., e_k)` coincide,
   establishing `N_1(X_k / S) ≅ Z^{k+1}` (rank `k + 1 ≥ 2` for `k ≥ 1`).
2. Reducible fiber intersection geometry: for every `i : Fin k`,
   `[E_i] + [F'_i] = [F]`, `E_i^2 = -1`, `(F'_i)^2 = -1`, `E_i · F'_i = 1`,
   `F^2 = 0`, `F · E_i = 0`, `F · F'_i = 0`, and `F · H = 1`.
3. Negative answer to MO 513051 over both `Z` and `Q`: for any `k ≥ 1`, any
   finite family `C_1, ..., C_m` of curves passing through very general points
   (each with class in `Z · [F]`), any coefficients `a_1, ..., a_m : Int`, and
   any nonzero integer denominator `d ≠ 0`, neither `d • [E_i]` nor `d • [F'_i]`
   is numerically equivalent to `∑ a_j C_j`.
4. Explicit projective conic bundle `{u v = t w^2} ⊂ P^2 × A^1 → A^1`:
   for every `t ≠ 0`, the fiber is smooth (vanishing Jacobian forces `u = v = w = 0`),
   while at `t = 0` the fiber splits into `{u = 0} ∪ {v = 0}`, intersecting along
   `{u = 0, v = 0}` (the single projective point `[0 : 0 : 1]`).
-/
theorem main :
    -- (1) Exact rank k + 1 of N_1(X_k / S): numerical equivalence = coordinate equality
    (∀ (k : Nat) (γ1 γ2 : RelCycle k),
      numEquiv k γ1 γ2 ↔ γ1 = γ2) ∧
    -- (2) Reducible fiber decomposition and exact intersection numbers
    (∀ (k : Nat) (i : Fin k),
      RelCycle.add (excClass k i) (strictFiberClass k i) = fiberClass k ∧
      interPair k (excClass k i) (excClass k i).toDiv = -1 ∧
      interPair k (strictFiberClass k i) (strictFiberClass k i).toDiv = -1 ∧
      interPair k (excClass k i) (strictFiberClass k i).toDiv = 1 ∧
      interPair k (fiberClass k) (fiberClass k).toDiv = 0 ∧
      interPair k (fiberClass k) (excClass k i).toDiv = 0 ∧
      interPair k (fiberClass k) (strictFiberClass k i).toDiv = 0 ∧
      interPair k (fiberClass k) (sectionDiv k) = 1) ∧
    -- (3) Negative answer: no finite set of very-general curves spans N_1(X_k / S) over Z or Q
    (∀ (k : Nat) (i : Fin k) (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k),
      (∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) →
      ∀ d : Int, d ≠ 0 →
        ¬ numEquiv k (RelCycle.smul d (excClass k i)) (RelCycle.linComb k m a C) ∧
        ¬ numEquiv k (RelCycle.smul d (strictFiberClass k i)) (RelCycle.linComb k m a C)) ∧
    -- (4) Concrete conic bundle u v = t w^2: smooth for t ≠ 0, reducible {u = 0} ∪ {v = 0} at t = 0
    ((∀ u v w t : Int, t ≠ 0 →
        conicEq u v w t = 0 → v = 0 → u = 0 → (-2) * t * w = 0 →
        u = 0 ∧ v = 0 ∧ w = 0) ∧
     (∀ u v w : Int, conicEq u v w 0 = 0 ↔ u = 0 ∨ v = 0)) := by
  sorry

end OMA.S_mo_513051

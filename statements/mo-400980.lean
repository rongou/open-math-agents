import Mathlib.Algebra.Field.Defs
import Mathlib.Data.ZMod.Defs

/-!
# Fusion Categories with a Strict Skeleton (MO 400980)

MathOverflow 400980 (Sebastien Palcoux) asks: which fusion categories admit a strict skeleton
(where isomorphic objects are equal and all associativity/unit isomorphisms are identities)?

We formalize the complete structural answer over any field K:
1. Multiplicity-One Theorem (EGNO Remark 4.10.8 / Palcoux): in a strict skeletal fusion
   category, strictness of tensoring with arbitrary endomorphisms g in Mat_m(K) forces the
   Kronecker-product identity g \otimes I_d = I_d \otimes g for every fusion coefficient
   d = N_{ik}^l, which forces d <= 1 (multiplicity one).
2. Rigidity Obstruction to Non-Pointed Strict Skeletons: in a strict skeletal rigid category
   where the associator matrix F = alpha_{X, X*, X}^X is the identity matrix on the simple
   summands S of X* \otimes X, the rigidity adjunction requires F(Y, 1) != 0 for every simple
   summand Y in S, forcing Y = 1 for all Y in S (so X* \otimes X ~= 1, i.e., every simple
   object is invertible and the category must be pointed).
3. Pointed Fusion Categories Vec_G^omega: a pointed fusion category Vec_G^omega admits a
   strict skeleton (associator gauge-equivalent to 1) if and only if its 3-cocycle omega is
   a 3-coboundary in Z^3(G, K^x) (i.e. [omega] = 1 in H^3(G, K^x)), and every 3-coboundary
   satisfies the pentagon 3-cocycle identity.
4. Concrete Non-Strict Pointed Example Vec_{C_2}^omega: for any field K with char(K) != 2,
   the sign 3-cocycle omega(1, 1, 1) = -1 on C_2 = ZMod 2 satisfies the pentagon identity
   but is not a 3-coboundary, so Vec_{C_2}^omega admits no strict skeleton.
-/

namespace OMA.S_mo_400980

/-- Identity matrix of size d over a field K. -/
def idMat {K : Type*} [Field K] (d : ℕ) : Fin d → Fin d → K :=
  fun i j => if i = j then 1 else 0

/-- Kronecker product A \otimes B of a (p x p) matrix A and a (q x q) matrix B,
    indexed by Fin (p * q) via row-major coordinates (i / q, i % q). -/
def kronMat {K : Type*} [Field K] {p q : ℕ}
    (A : Fin p → Fin p → K) (B : Fin q → Fin q → K) :
    Fin (p * q) → Fin (p * q) → K :=
  fun i j =>
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 (by simpa using i))
    have hi : i.1 / q < p := Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ i.2)
    have hj : j.1 / q < p := Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ j.2)
    A ⟨i.1 / q, hi⟩ ⟨j.1 / q, hj⟩ * B ⟨i.1 % q, Nat.mod_lt _ hq⟩ ⟨j.1 % q, Nat.mod_lt _ hq⟩

/-- Pentagon 3-cocycle condition for omega : G -> G -> G -> K^x. -/
def IsThreeCocycle {G K : Type*} [Group G] [Field K] (ω : G → G → G → Kˣ) : Prop :=
  ∀ a b c d : G, ω a b c * ω a (b * c) d * ω b c d = ω (a * b) c d * ω a b (c * d)

/-- Triviality in H^3(G, K^x): omega is a 3-coboundary d(beta). -/
def IsThreeCoboundary {G K : Type*} [Group G] [Field K] (ω : G → G → G → Kˣ) : Prop :=
  ∃ β : G → G → Kˣ, ∀ a b c : G, ω a b c = β a b * β (a * b) c * (β b c * β a (b * c))⁻¹

/-- Gauge equivalence of a 3-cocycle omega to the strict (identity) associator via a
    monoidal structure gauge beta : G -> G -> K^x. -/
def GaugeStrict {G K : Type*} [Group G] [Field K] (ω : G → G → G → Kˣ) : Prop :=
  ∃ β : G → G → Kˣ, ∀ a b c : G, ω a b c * β b c * β a (b * c) = β a b * β (a * b) c

/-- The unit -1 in K^x for any field K. -/
def negOneUnit (K : Type*) [Field K] : Kˣ :=
  ⟨-1, -1, by rw [neg_mul_neg, one_mul], by rw [neg_mul_neg, one_mul]⟩

/-- The non-trivial sign 3-cocycle on C_2 = ZMod 2 (additive group):
    omega(1, 1, 1) = -1 and omega(a, b, c) = 1 otherwise. -/
def omegaC2 (K : Type*) [Field K] (a b c : Multiplicative (ZMod 2)) : Kˣ :=
  if Multiplicative.toAdd a = 1 ∧ Multiplicative.toAdd b = 1 ∧ Multiplicative.toAdd c = 1 then
    negOneUnit K
  else
    1

/--
Main theorem for MO 400980:
1. Multiplicity-One Theorem: over any field K, if a fusion coefficient d satisfies the
   strict Kronecker identity g \otimes I_d = I_d \otimes g for all 2 x 2 matrices g, then d <= 1.
2. Rigidity Obstruction: over any field K and index set S of simple summands of X* \otimes X
   with unit u in S, if the associator matrix F = id_S is strict and every Y in S satisfies
   the rigidity non-vanishing condition F(Y, u) != 0, then every Y in S equals u (pointed).
3. Pointed Classification: for every group G and field K, every 3-coboundary is a 3-cocycle,
   and a 3-cocycle omega is gauge-equivalent to the strict associator iff it is a 3-coboundary.
4. Concrete Non-Strict Pointed Example: for every field K, omegaC2 is a 3-cocycle on C_2,
   and when (2 : K) != 0 it is not a 3-coboundary (so Vec_{C_2}^omega has no strict skeleton).
-/
theorem main :
    (∀ {K : Type} [Field K] (d : ℕ),
      (∀ (g : Fin 2 → Fin 2 → K) (i j : Fin (2 * d)),
        kronMat g (idMat d) i j =
          kronMat (idMat d) g ⟨i.1, Nat.mul_comm 2 d ▸ i.2⟩
            ⟨j.1, Nat.mul_comm 2 d ▸ j.2⟩) →
      d ≤ 1) ∧
    (∀ {K S : Type} [Field K] [DecidableEq S] (u : S) (F : S → S → K),
      (∀ s t : S, F s t = if s = t then 1 else 0) →
      (∀ y : S, F y u ≠ 0) →
      ∀ y : S, y = u) ∧
    (∀ {G K : Type} [Group G] [Field K] (ω : G → G → G → Kˣ),
      (IsThreeCoboundary ω → IsThreeCocycle ω) ∧
      (GaugeStrict ω ↔ IsThreeCoboundary ω)) ∧
    (∀ {K : Type} [Field K],
      IsThreeCocycle (omegaC2 K) ∧
      ((2 : K) ≠ 0 → ¬ IsThreeCoboundary (omegaC2 K))) := by
  sorry

end OMA.S_mo_400980

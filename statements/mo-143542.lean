/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 143542: On a characterisation of regular D-modules.
Source: https://mathoverflow.net/questions/143542/on-a-characterisation-of-regular-d-modules
-/

import Mathlib.Init

namespace OMA.S_mo_143542

/-- Concrete univariate polynomial over Q, represented by its coefficient sequence with finite support. -/
structure QPoly where
  coeff : Nat → Rat
  bound : Nat
  vanish : ∀ n : Nat, bound ≤ n → coeff n = 0

/-- Constant polynomial c in Q[z]. -/
def qPolyConst (c : Rat) : QPoly where
  coeff := fun n => match n with | 0 => c | _ + 1 => 0
  bound := 1
  vanish := fun n hn => by
    cases n with
    | zero => exact absurd hn (by omega)
    | succ _ => rfl

/-- Cauchy product of coefficient sequences (shared by Q[z] and Q[[z]]). -/
def cauchyMul (f g : Nat → Rat) (n : Nat) : Rat :=
  let rec go (k : Nat) (acc : Rat) : Rat :=
    match k with
    | 0 => acc + f 0 * g n
    | k' + 1 => go k' (acc + f (k' + 1) * g (n - (k' + 1)))
  go n 0

/-- Formal derivative on Q[[z]] (and Q[z]): (d/dz f)_n = (n + 1) * f_{n+1}. -/
def seriesDeriv (f : Nat → Rat) (n : Nat) : Rat :=
  ((n + 1 : Nat) : Rat) * f (n + 1)

/-- Polynomial derivative d/dz : Q[z] -> Q[z]. -/
def polyDeriv (p : QPoly) : QPoly where
  coeff := seriesDeriv p.coeff
  bound := p.bound
  vanish := fun n hn => by
    dsimp only [seriesDeriv]
    rw [p.vanish (n + 1) (by omega), Rat.mul_zero]

/-- Pointwise subtraction of formal power series in Q[[z]]. -/
def seriesSub (f g : Nat → Rat) (n : Nat) : Rat :=
  f n - g n

/-- Scalar multiplication of formal power series by c in Q. -/
def seriesSmul (c : Rat) (f : Nat → Rat) (n : Nat) : Rat :=
  c * f n

/-- Polynomial product in Q[z]. -/
def qPolyMul (p q : QPoly) : QPoly where
  coeff := cauchyMul p.coeff q.coeff
  bound := p.bound + q.bound
  vanish := fun n hn => by
    dsimp only [cauchyMul]
    have hgo : ∀ (k : Nat) (acc : Rat),
        acc = 0 → k ≤ n → cauchyMul.go p.coeff q.coeff n k acc = 0 := by
      intro k
      induction k with
      | zero =>
        intro acc hacc _
        dsimp only [cauchyMul.go]
        by_cases h0 : p.bound ≤ 0
        · rw [hacc, p.vanish 0 h0, Rat.zero_mul, Rat.add_zero]
        · rw [hacc, q.vanish n (by omega), Rat.mul_zero, Rat.add_zero]
      | succ k' ih =>
        intro acc hacc hk
        dsimp only [cauchyMul.go]
        apply ih _ _ (by omega)
        by_cases hp : p.bound ≤ k' + 1
        · rw [hacc, p.vanish (k' + 1) hp, Rat.zero_mul, Rat.add_zero]
        · rw [hacc, q.vanish (n - (k' + 1)) (by omega), Rat.mul_zero, Rat.add_zero]
    exact hgo n 0 rfl (Nat.le_refl n)

/-- Concrete formal Laurent series in Q((w)) = { sum_{k >= v} a_k w^k }. -/
structure QLaur where
  coeff : Int → Rat
  valBound : Int
  vanishBelow : ∀ k : Int, k < valBound → coeff k = 0

/-- Shift by w^(-m) on Q((w)): (w^(-m) * f)_k = f_{k + m}. -/
def laurShiftNeg (m : Nat) (f : QLaur) : QLaur where
  coeff := fun k => f.coeff (k + (m : Int))
  valBound := f.valBound - (m : Int)
  vanishBelow := fun k hk => f.vanishBelow (k + (m : Int)) (by omega)

/-- Sum of two formal Laurent series in Q((w)). -/
def laurAdd (f g : QLaur) : QLaur where
  coeff := fun k => f.coeff k + g.coeff k
  valBound := min f.valBound g.valBound
  vanishBelow := fun k hk => by
    have h1 : k < f.valBound := by omega
    have h2 : k < g.valBound := by omega
    rw [f.vanishBelow k h1, g.vanishBelow k h2, Rat.add_zero]

/-- Scalar multiplication on Q((w)). -/
def laurSmul (c : Rat) (f : QLaur) : QLaur where
  coeff := fun k => c * f.coeff k
  valBound := f.valBound
  vanishBelow := fun k hk => by
    rw [f.vanishBelow k hk, Rat.mul_zero]

/-- Logarithmic derivative w * d/dw on Q((w)): (w d/dw f)_k = k * f_k. -/
def laurLogDeriv (f : QLaur) : QLaur where
  coeff := fun k => (k : Rat) * f.coeff k
  valBound := f.valBound
  vanishBelow := fun k hk => by
    rw [f.vanishBelow k hk, Rat.mul_zero]

/-- Multiplication by w^(-1) * p(w^(-1)) on Q((w)) for a polynomial p in Q[z]. -/
def laurMulPolyInv (p : QPoly) (f : QLaur) : QLaur :=
  let rec go (m : Nat) : QLaur :=
    match m with
    | 0 =>
      { coeff := fun _ => 0
        valBound := 0
        vanishBelow := fun _ _ => rfl }
    | m' + 1 =>
      laurAdd (go m') (laurSmul (p.coeff m') (laurShiftNeg (m' + 1) f))
  go p.bound

/-- Rank-1 algebraic D-module M = (Q[z], nabla) on A^1_Q with connection nabla_{d/dz}(f) = f' - a * f. -/
structure Rank1DMod where
  conn : QPoly

/-- Action of nabla_{d/dz} on Q[[z]] (and Q[z]): f |-> f' - conn * f. -/
def dmodNabla (M : Rank1DMod) (f : Nat → Rat) : Nat → Rat :=
  seriesSub (seriesDeriv f) (cauchyMul M.conn.coeff f)

/-- Induced logarithmic differential operator theta_M = w d/dw + w^(-1) * conn(w^(-1)) on Q((w)) at infinity (w = 1/z). -/
def dmodThetaInfty (M : Rank1DMod) (f : QLaur) : QLaur :=
  laurAdd (laurLogDeriv f) (laurMulPolyInv M.conn f)

/-- m-fold iterate of theta_M on Q((w)). -/
def iterateTheta (M : Rank1DMod) : Nat → QLaur → QLaur
  | 0, f => f
  | m + 1, f => dmodThetaInfty M (iterateTheta M m f)

/-- Horizontal sections (de Rham H^0) of M in Q[[z]]: solutions to u' - conn * u = 0. -/
def IsHorizontal (M : Rank1DMod) (u : Nat → Rat) : Prop :=
  ∀ n : Nat, dmodNabla M u n = 0

/-- Algebraic endomorphism condition on g in Q[z]: g' = 0 (since nabla(g*f) - g*nabla(f) = g'*f). -/
def IsAlgebraicEnd (g : QPoly) : Prop :=
  ∀ n : Nat, (polyDeriv g).coeff n = 0

/--
Condition that the de Rham comparison morphism
  DR(M) : RHom_{D}(M, M) -> RHom_Q(DR(M), DR(M))
is a quasi-isomorphism (both sides concentrated in degree 0 and isomorphic to Q):
1. H^1(RHom_D(M, M)) = 0: d/dz : Q[z] -> Q[z] is surjective.
2. H^1(DR(M)) = 0: nabla_{d/dz} : Q[[z]] -> Q[[z]] is surjective.
3. H^0(DR(M)) is 1-dimensional over Q with a non-zero horizontal basis section u0.
4. Every scalar c in Q corresponds to a unique algebraic endomorphism g in ker(nabla_End)
   acting by multiplication by c on H^0(DR(M)).
-/
def HasIsoDeRhamEnd (M : Rank1DMod) : Prop :=
  (∀ q : QPoly, ∃ p : QPoly, ∀ n : Nat, (polyDeriv p).coeff n = q.coeff n) ∧
  (∀ v : Nat → Rat, ∃ u : Nat → Rat, ∀ n : Nat, dmodNabla M u n = v n) ∧
  (∃ u0 : Nat → Rat,
    IsHorizontal M u0 ∧
    (∃ n : Nat, u0 n ≠ 0) ∧
    (∀ u : Nat → Rat, IsHorizontal M u → ∃ c : Rat, ∀ n : Nat, u n = seriesSmul c u0 n)) ∧
  (∀ c : Rat, ∃ g : QPoly,
    IsAlgebraicEnd g ∧
    (∀ u : Nat → Rat, IsHorizontal M u → ∀ n : Nat, cauchyMul g.coeff u n = seriesSmul c u n) ∧
    (∀ g' : QPoly, IsAlgebraicEnd g' →
      (∀ u : Nat → Rat, IsHorizontal M u → ∀ n : Nat, cauchyMul g'.coeff u n = seriesSmul c u n) →
      ∀ n : Nat, g'.coeff n = g.coeff n))

/--
Deligne-Fuchs regularity at infinity (w = 1/z = 0):
There exists a non-zero formal Laurent series f in Q((w)) whose cyclic Q[[w]]-lattice under
theta_M = w d/dw + w^(-1) * conn(w^(-1)) has uniformly bounded pole order at w = 0.
-/
def IsRegularAtInfty (M : Rank1DMod) : Prop :=
  ∃ (f : QLaur) (B : Int),
    (∃ k : Int, f.coeff k ≠ 0) ∧
    (∀ (m : Nat) (k : Int), k < B → (iterateTheta M m f).coeff k = 0)

/--
MathOverflow 143542 (On a characterisation of regular D-modules):

1. (Counterexample to the Converse): There exists a rank-1 holonomic D-module M on A^1_Q
   (the exponential D-module with nabla_{d/dz}(f) = f' - f) such that:
     - DR(M) : RHom_D(M, M) -> RHom_Q(DR(M), DR(M)) is a quasi-isomorphism (HasIsoDeRhamEnd M),
     - yet M is NOT regular at infinity (¬ IsRegularAtInfty M).

2. (Regular Positive Witness): There exists a rank-1 D-module M0 on A^1_Q
   (the trivial D-module with nabla_{d/dz}(f) = f') such that both
   HasIsoDeRhamEnd M0 and IsRegularAtInfty M0 hold.

3. (General Endomorphism Connection Formula): For every rank-1 D-module M on A^1_Q and every
   g, f in Q[z], the commutator nabla(g * f) - g * nabla(f) equals g' * f, and the algebraic
   de Rham endomorphism complex 0 -> Q[z] --(d/dz)--> Q[z] -> 0 always has H^0 = Q and H^1 = 0.
-/
theorem main :
    (∃ M : Rank1DMod,
      HasIsoDeRhamEnd M ∧ ¬ IsRegularAtInfty M) ∧
    (∃ M0 : Rank1DMod,
      HasIsoDeRhamEnd M0 ∧ IsRegularAtInfty M0) ∧
    (∀ (M : Rank1DMod) (g f : QPoly) (n : Nat),
      seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
      (qPolyMul (polyDeriv g) f).coeff n) ∧
    (∀ (g : QPoly), IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n) ∧
    (∀ (q : QPoly), ∃ p : QPoly, ∀ n : Nat, (polyDeriv p).coeff n = q.coeff n) := by
  sorry

end OMA.S_mo_143542

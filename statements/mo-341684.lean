import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# MathOverflow 341684: Noncrossing Partitions in Hopf Algebras via Compositional Inversion

Partition polynomials (OEIS A134264) constructed from the noncrossing partitions $\mathrm{NC}(n)$
compute compositional inverses (Lagrange reversion) of formal power series $X / A(X)$ and govern
the cocommutative incidence Hopf algebra of noncrossing partitions (Figueroa–Gracia-Bondía–Várilly;
Speicher's free probability $S$-transform / multiplicative convolution):

1. **Noncrossing Partition Compositional Inversion (OEIS A134264)**: For any commutative ring $R$
   and sequence $a : \mathbb{N} \to R$ with $a_0 = 1$, let $A(X) = \sum_{n \ge 0} a_n X^n$ and
   $$G_a(X) = \sum_{n \ge 0} \left(\sum_{\pi \in \mathrm{NC}(n)} \prod_{B \in \pi} a_{|B|}\right) X^{n+1}.$$
   Then $G_a(X) = X \cdot A(G_a(X))$, and $G_a$ is the exact two-sided compositional inverse of
   $F_a(X) = X \cdot A(X)^{-1}$: $F_a(G_a(X)) = X = G_a(F_a(X))$.
2. **Cocommutative Hopf Algebra / Commutative Group Law (Reverted Cauchy Product)**:
   - Every normalized formal power series $G \in X + X^2 R⟦X⟧$ is uniquely of the form
     $G = G_a$ for a unique $a : \mathbb{N} \to R$ with $a_0 = 1$.
   - The Cauchy product of $A(X)$ and $B(X)$ corresponds to the commutative, associative
     Lagrange-reverted Cauchy product on characters: $X \cdot F_{a * b}(X) = F_a(X) \cdot F_b(X)$,
     with identity $G_{\delta_0}(X) = X$ and antipode / inverse given by $A(X) \mapsto A(X)^{-1}$.
3. **Catalan Specialization**: Setting $a_n = 1$ for all $n$ gives
   $G_1(X) - G_1(X)^2 = X$, where $[X^{n+1}] G_1(X) = |\mathrm{NC}(n)|$.
-/

namespace OMA.S_mo_341684

/-- A partition `π` of `Fin n` is noncrossing if no two distinct blocks `B₁ ≠ B₂` contain
elements `a < b < c < d` with `a, c ∈ B₁` and `b, d ∈ B₂`. -/
def IsNoncrossing {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts, B₁ ≠ B₂ →
    ∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c ∈ B₁, ∀ d ∈ B₂, ¬ (a < b ∧ b < c ∧ c < d)

instance instDecidableIsNoncrossing {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : Decidable (IsNoncrossing π) := by
  unfold IsNoncrossing
  infer_instance

/-- The `n`-th noncrossing partition polynomial (OEIS A134264) evaluated at `a : ℕ → R`:
`∑_{π ∈ NC(n)} ∏_{B ∈ π} a_{|B|}`. -/
def ncPoly {R : Type} [CommRing R] (a : ℕ → R) (n : ℕ) : R :=
  ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter IsNoncrossing,
    ∏ B ∈ π.parts, a B.card

/-- The generating formal power series `G_a(X) = ∑_{n ≥ 0} ncPoly a n * X^{n+1}` in `R⟦X⟧`. -/
noncomputable def ncSeries {R : Type} [CommRing R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 => ncPoly a k

theorem main :
    (∀ (R : Type) [CommRing R] (a : ℕ → R), a 0 = 1 →
      let A : PowerSeries R := PowerSeries.mk a
      let G : PowerSeries R := ncSeries a
      G = PowerSeries.X * A.subst G ∧
      ∃ Ainv : PowerSeries R, A * Ainv = 1 ∧
        (PowerSeries.X * Ainv).subst G = PowerSeries.X ∧
        G.subst (PowerSeries.X * Ainv) = PowerSeries.X) ∧
    (∀ (R : Type) [CommRing R],
      (∀ G : PowerSeries R, G.constantCoeff = 0 → PowerSeries.coeff 1 G = 1 →
        ∃! a : ℕ → R, a 0 = 1 ∧ ncSeries a = G) ∧
      (∀ (a b : ℕ → R), a 0 = 1 → b 0 = 1 →
        let A : PowerSeries R := PowerSeries.mk a
        let B : PowerSeries R := PowerSeries.mk b
        let c : ℕ → R := fun n => PowerSeries.coeff n (A * B)
        c 0 = 1 ∧
        ncSeries c = ncSeries (fun n => PowerSeries.coeff n (B * A)) ∧
        ∀ (Ainv Binv Cinv : PowerSeries R),
          A * Ainv = 1 → B * Binv = 1 → (A * B) * Cinv = 1 →
          PowerSeries.X * (PowerSeries.X * Cinv) = (PowerSeries.X * Ainv) * (PowerSeries.X * Binv)) ∧
      (ncSeries (fun n => if n = 0 then (1 : R) else 0) = PowerSeries.X) ∧
      (∀ (a : ℕ → R), a 0 = 1 →
        ∀ Ainv : PowerSeries R, PowerSeries.mk a * Ainv = 1 →
          let ainv : ℕ → R := fun n => PowerSeries.coeff n Ainv
          ainv 0 = 1 ∧
          ncSeries (fun n => PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk ainv)) =
            PowerSeries.X)) ∧
    (let G1 : PowerSeries ℤ := ncSeries (fun _ => (1 : ℤ));
      G1 - G1 ^ 2 = PowerSeries.X ∧
      ∀ n : ℕ, PowerSeries.coeff (n + 1) G1 =
        (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          IsNoncrossing).card : ℤ)) := by
  sorry

end OMA.S_mo_341684

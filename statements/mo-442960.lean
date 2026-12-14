import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_mo_442960

open Polynomial PowerSeries

/-- Grothendieck's inductive definition (EGA IV.16.8 / Hazewinkel) of a differential operator of
order at most `n` on a commutative `R`-algebra `A`: order `0` means `A`-linear (commuting with all
left-multiplication operators `ℓ_a`), and order `≤ n + 1` means every commutator `[D, ℓ_a]` has
order `≤ n`. -/
def IsGrothendieckDiffOp {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A] :
    ℕ → (A →ₗ[R] A) → Prop
  | 0, D => ∀ a : A, D ∘ₗ LinearMap.mulLeft R a = LinearMap.mulLeft R a ∘ₗ D
  | n + 1, D =>
      ∀ a : A, IsGrothendieckDiffOp n (D ∘ₗ LinearMap.mulLeft R a - LinearMap.mulLeft R a ∘ₗ D)

/-- The shift-invariant formal differential operator `F(d/dX) : R[X] →ₗ[R] R[X]` associated to a
formal power series `F ∈ R⟦X⟧`, acting on `p ∈ R[X]` by `∑_{k=0}^{deg p} f_k · (d/dX)^k p`. -/
noncomputable def shefferOp {R : Type*} [CommRing R] (F : R⟦X⟧) : R[X] →ₗ[R] R[X] where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1),
    (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p)
  map_add' p q := by
    have hzero : ∀ (r : R[X]) (k : ℕ), r.natDegree < k →
        (Polynomial.derivative (R := R))^[k] r = 0 := by
      intro r k hk
      induction k generalizing r with
      | zero => omega
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        by_cases h0 : r.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
          have hiter : ∀ m : ℕ, (Polynomial.derivative (R := R))^[m] (0 : R[X]) = 0 := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
          exact hiter k
        · exact ih (Polynomial.derivative r) (by
            have hdeg := Polynomial.natDegree_derivative_lt h0
            omega)
    have htrunc : ∀ (r : R[X]) (N : ℕ), r.natDegree + 1 ≤ N →
        ∑ k ∈ Finset.range (r.natDegree + 1),
          (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] r) =
        ∑ k ∈ Finset.range N,
          (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] r) := by
      intro r N hN
      refine Finset.sum_subset (Finset.range_mono hN) ?_
      intro k _ hk
      have hlt : r.natDegree < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      rw [hzero r k hlt, smul_zero]
    let N := max (p.natDegree + 1) (q.natDegree + 1)
    have hpq : (p + q).natDegree + 1 ≤ N := by
      have h := Polynomial.natDegree_add_le p q
      omega
    rw [htrunc (p + q) N hpq, htrunc p N (le_max_left _ _), htrunc q N (le_max_right _ _)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hlin : ∀ m : ℕ, (Polynomial.derivative (R := R))^[m] (p + q) =
        (Polynomial.derivative (R := R))^[m] p + (Polynomial.derivative (R := R))^[m] q := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihm, map_add]
    rw [hlin k, smul_add]
  map_smul' c p := by
    have hzero : ∀ (r : R[X]) (k : ℕ), r.natDegree < k →
        (Polynomial.derivative (R := R))^[k] r = 0 := by
      intro r k hk
      induction k generalizing r with
      | zero => omega
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        by_cases h0 : r.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
          have hiter : ∀ m : ℕ, (Polynomial.derivative (R := R))^[m] (0 : R[X]) = 0 := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
          exact hiter k
        · exact ih (Polynomial.derivative r) (by
            have hdeg := Polynomial.natDegree_derivative_lt h0
            omega)
    have htrunc : ∀ (r : R[X]) (N : ℕ), r.natDegree + 1 ≤ N →
        ∑ k ∈ Finset.range (r.natDegree + 1),
          (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] r) =
        ∑ k ∈ Finset.range N,
          (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] r) := by
      intro r N hN
      refine Finset.sum_subset (Finset.range_mono hN) ?_
      intro k _ hk
      have hlt : r.natDegree < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      rw [hzero r k hlt, smul_zero]
    have hcp : (c • p).natDegree + 1 ≤ p.natDegree + 1 := by
      have h := Polynomial.natDegree_smul_le c p
      omega
    rw [htrunc (c • p) (p.natDegree + 1) hcp, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hlin : ∀ m : ℕ, (Polynomial.derivative (R := R))^[m] (c • p) =
        c • (Polynomial.derivative (R := R))^[m] p := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, map_smul]
    rw [hlin k, smul_comm]

/-- Formalization of MathOverflow 442960 (*Grothendieck schemes and the Sheffer differential op
calculus*): over any commutative ring `R`, the Sheffer–Appell formal differential operator
calculus `F ↦ F(d/dX)` on `R[X]` is unified with Grothendieck's commutator definition of
differential operators:
1. `F ↦ shefferOp F` is a ring homomorphism `R⟦X⟧ → End_R(R[X])` commuting with `d/dX`.
2. **Graves–Pincherle–Lie derivative**: `[shefferOp F, ℓ_X] = shefferOp (F')` for all `F ∈ R⟦X⟧`,
   and every polynomial operator `P(d/dX)` with `natDegree P ≤ n` is a Grothendieck differential
   operator of order `≤ n` on `R[X]`.
3. **Strict Appell–Sheffer sequences**: for every `A ∈ R⟦X⟧` with `constantCoeff A = 1`, setting
   `Ainv := invOfUnit A 1`, `L := d/dX`, and `R_op := shefferOp A ∘ ℓ_X ∘ shefferOp Ainv`,
   the Appell polynomials `A_n := shefferOp A (X^n)` satisfy lowering `L A_{n+1} = (n+1) A_n`,
   raising `R_op A_n = A_{n+1}`, the explicit Grothendieck/Pincherle raising formula
   `R_op = ℓ_X + shefferOp (A' · A⁻¹)`, the general Graves–Pincherle–Lie commutator
   `[shefferOp h, R_op] = shefferOp h'` for all `h ∈ R⟦X⟧`, and umbral inversion
   `shefferOp A ∘ shefferOp Ainv = id = shefferOp Ainv ∘ shefferOp A`. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (shefferOp (1 : R⟦X⟧) = LinearMap.id ∧
        (∀ F G : R⟦X⟧, shefferOp (F * G) = shefferOp F ∘ₗ shefferOp G) ∧
        (∀ F : R⟦X⟧,
          shefferOp F ∘ₗ Polynomial.derivative (R := R) =
            Polynomial.derivative (R := R) ∘ₗ shefferOp F)) ∧
      ((∀ F : R⟦X⟧,
          shefferOp F ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) -
            LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp F =
          shefferOp (PowerSeries.derivative R F)) ∧
        (∀ (n : ℕ) (P : R[X]), P.natDegree ≤ n →
          IsGrothendieckDiffOp n (shefferOp (P : R⟦X⟧)))) ∧
      (∀ (A : R⟦X⟧), PowerSeries.constantCoeff A = 1 →
        let Ainv : R⟦X⟧ := PowerSeries.invOfUnit A 1
        let L : R[X] →ₗ[R] R[X] := Polynomial.derivative (R := R)
        let R_op : R[X] →ₗ[R] R[X] :=
          shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp Ainv
        (∀ n : ℕ, L (shefferOp A (Polynomial.X ^ (n + 1))) =
          ((n + 1 : ℕ) : R) • shefferOp A (Polynomial.X ^ n)) ∧
        L (shefferOp A 1) = 0 ∧
        (∀ n : ℕ, R_op (shefferOp A (Polynomial.X ^ n)) =
          shefferOp A (Polynomial.X ^ (n + 1))) ∧
        R_op = LinearMap.mulLeft R (Polynomial.X : R[X]) +
          shefferOp (PowerSeries.derivative R A * Ainv) ∧
        (∀ h : R⟦X⟧,
          shefferOp h ∘ₗ R_op - R_op ∘ₗ shefferOp h =
            shefferOp (PowerSeries.derivative R h)) ∧
        shefferOp A ∘ₗ shefferOp Ainv = LinearMap.id ∧
        shefferOp Ainv ∘ₗ shefferOp A = LinearMap.id) := by
  sorry

end OMA.S_mo_442960

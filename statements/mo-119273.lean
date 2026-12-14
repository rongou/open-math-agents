import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_119273

/-!
# Real Schubert Calculus and Even-Even Partitions (MO-119273)

For the real Grassmannian `Gr_{2k}(2n, R)` and the complex Grassmannian `Gr_k(n, C)`,
MO-119273 studies why the even-even Schubert classes `sigma_{DDa}` for doubled partitions
`DDa = (2 a_1, 2 a_1, ..., 2 a_k, 2 a_k)` obey the same Giambelli/Schur determinant formula
`Delta_a(p)` in the Pontryagin classes `p_1, ..., p_{n-k}` as `sigma_a = Delta_a(c)` in the
Chern classes `c_1, ..., c_{n-k}` on `Gr_k(n, C)`.

We formalize the complete algebraic-cohomological mechanism:
1. General even-even Giambelli squaring: over any commutative ring `R`, if all odd classes
   `w_{2m+1}` vanish, then `Delta_{DDa}(w) = (Delta_a(m |-> w_{2m}))^2` for every `k` and
   every tuple `a : Fin k -> Int`.
2. Characteristic-2 Pontryagin-Schubert identification: over any characteristic-2 commutative
   ring `R`, vanishing odd Stiefel-Whitney classes imply
   `Delta_{DDa}(w) = Delta_a(m |-> w_{2m}^2)`, matching the mod-2 reduction `p_m = w_{2m}^2`.
3. Whitney-sum presentation compatibility: a rank-`(2k, 2m)` Stiefel-Whitney system with
   vanishing odd classes in characteristic 2 induces a rank-`(k, m)` Pontryagin Whitney-sum
   system via `p_j = w_{2j}^2`, `pPerp_j = (wPerp_{2j})^2`.
4. Exact single-row Giambelli formula `Delta_{(2i, 2i)}(w) = w_{2i}^2 - w_{2i-1} w_{2i+1}`
   and a characteristic-2 counterexample showing the odd-class vanishing hypothesis is needed.
5. Universal Grassmannian Schubert calculus identity `sigma_1^4 = 2 sigma_{2,2}` for every
   rank-`(2, 2)` Whitney-sum system (applying simultaneously to `Gr_2(4, C)` and `Gr_4(8, R)`),
   together with a non-degenerate integral cohomology ring witness where `sigma_1^4 != 0`.
-/

/-- The even-even doubled partition `DDa = (2 a_0, 2 a_0, ..., 2 a_{k-1}, 2 a_{k-1})`. -/
def doubleEvenPartition {k : Nat} (a : Fin k → Int) : Fin (2 * k) → Int :=
  fun r => 2 * a ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩

/-- The `k x k` Giambelli/Jacobi-Trudi matrix `(u (a_i - i + j))_{i, j}`. -/
def giambelliMatrix {R : Type*} {k : Nat} (u : Int → R) (a : Fin k → Int) :
    Matrix (Fin k) (Fin k) R :=
  fun i j => u (a i - (i.val : Int) + (j.val : Int))

/-- The Schur/Giambelli determinant `Delta_a(u) = det (u (a_i - i + j))`. -/
noncomputable def schurDet {R : Type*} [CommRing R] {k : Nat}
    (u : Int → R) (a : Fin k → Int) : R :=
  (giambelliMatrix u a).det

/-- A pair of characteristic-class sequences `(c, cPerp)` satisfying the Grassmannian
    rank bounds `(k, m)` and the Whitney sum relation `c(t) * cPerp(t) = 1`. -/
def IsWhitneyPair (R : Type*) [CommRing R] (k m : Nat) (c cPerp : Int → R) : Prop :=
  c 0 = 1 ∧
  cPerp 0 = 1 ∧
  (∀ j : Int, j < 0 → c j = 0 ∧ cPerp j = 0) ∧
  (∀ j : Int, (k : Int) < j → c j = 0) ∧
  (∀ j : Int, (m : Int) < j → cPerp j = 0) ∧
  (∀ d : Nat, 0 < d →
    (Finset.range (d + 1)).sum (fun r => c (r : Int) * cPerp ((d - r : Nat) : Int)) = 0)

/-- Bundled Whitney-sum characteristic-class system of rank `(k, m)` in a commutative ring `R`. -/
structure WhitneySystem (R : Type*) [CommRing R] (k m : Nat) where
  c : Int → R
  cPerp : Int → R
  valid : IsWhitneyPair R k m c cPerp

/-- Main theorem for MO-119273. -/
theorem main :
    (∀ (R : Type) [CommRing R] (k : Nat) (a : Fin k → Int) (w : Int → R),
      (∀ m : Int, w (2 * m + 1) = 0) →
      schurDet w (doubleEvenPartition a) = (schurDet (fun m => w (2 * m)) a) ^ 2) ∧
    (∀ (R : Type) [CommRing R] (k : Nat) (a : Fin k → Int) (w : Int → R),
      (∀ x : R, x + x = 0) →
      (∀ m : Int, w (2 * m + 1) = 0) →
      schurDet w (doubleEvenPartition a) = schurDet (fun m => (w (2 * m)) ^ 2) a) ∧
    (∀ (R : Type) [CommRing R] (k m : Nat) (W : WhitneySystem R (2 * k) (2 * m)),
      (∀ x : R, x + x = 0) →
      (∀ j : Int, W.c (2 * j + 1) = 0 ∧ W.cPerp (2 * j + 1) = 0) →
      IsWhitneyPair R k m (fun j => (W.c (2 * j)) ^ 2) (fun j => (W.cPerp (2 * j)) ^ 2)) ∧
    (∀ (R : Type) [CommRing R] (w : Int → R) (i : Int),
      schurDet w (doubleEvenPartition (fun _ : Fin 1 => i)) =
        w (2 * i) ^ 2 - w (2 * i - 1) * w (2 * i + 1)) ∧
    (∃ (R : Type) (_ : CommRing R) (w : Int → R),
      (∀ x : R, x + x = 0) ∧
      schurDet w (doubleEvenPartition (fun _ : Fin 1 => (1 : Int))) ≠
        schurDet (fun m => (w (2 * m)) ^ 2) (fun _ : Fin 1 => (1 : Int))) ∧
    (∀ (R : Type) [CommRing R] (W : WhitneySystem R 2 2),
      schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) ^ 4 =
        2 * schurDet W.cPerp (fun _ : Fin 2 => (2 : Int))) ∧
    (∃ (R : Type) (_ : CommRing R) (W : WhitneySystem R 2 2),
      schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) ^ 4 ≠ 0) := by
  sorry

end OMA.S_mo_119273

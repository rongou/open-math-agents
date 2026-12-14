import Mathlib

namespace OMA.S_mo_333396

/-- Generators of the rank-`n` nilHecke algebra (the KLR algebra `R(nα)` for a single vertex):
polynomial generators `y r` of degree `2` and Demazure generators `psi r` of degree `-2`. -/
inductive NHGen (n : ℕ) where
  | y (r : Fin n)
  | psi (r : Fin (n - 1))

/-- The `ℤ`-grading on monomials in the nilHecke generators (`deg y = 2`, `deg psi = -2`). -/
def nhDeg {n : ℕ} (w : FreeMonoid (NHGen n)) : ℤ :=
  (w.toList.map fun g => match g with | NHGen.y _ => (2 : ℤ) | NHGen.psi _ => -2).sum

/-- Defining relations of the nilHecke (single-vertex KLR) algebra over `ℂ`. -/
inductive NHRel (n : ℕ) :
    MonoidAlgebra ℂ (FreeMonoid (NHGen n)) → MonoidAlgebra ℂ (FreeMonoid (NHGen n)) → Prop where
  | y_comm (r s : Fin n) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.y r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y s)) 1)
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.y s)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y r)) 1)
  | psi_sq (r : Fin (n - 1)) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1)
        0
  | psi_comm (r s : Fin (n - 1)) (h : r.1 + 1 < s.1) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi s)) 1)
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi s)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1)
  | psi_braid (r s : Fin (n - 1)) (h : s.1 = r.1 + 1) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi s)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1)
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi s)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi s)) 1)
  | psi_y_comm (r : Fin (n - 1)) (s : Fin n) (h1 : s.1 ≠ r.1) (h2 : s.1 ≠ r.1 + 1) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y s)) 1)
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.y s)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1)
  | y_psi_sub (r : Fin (n - 1)) (r0 r1 : Fin n) (h0 : r0.1 = r.1) (h1 : r1.1 = r.1 + 1) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.y r0)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 -
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y r1)) 1)
        1
  | psi_y_sub (r : Fin (n - 1)) (r0 r1 : Fin n) (h0 : r0.1 = r.1) (h1 : r1.1 = r.1 + 1) :
      NHRel n
        (MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y r0)) 1 -
          MonoidAlgebra.single (FreeMonoid.of (NHGen.y r1)) 1 *
          MonoidAlgebra.single (FreeMonoid.of (NHGen.psi r)) 1)
        1

/-- For every `n : ℕ`, the nilHecke (single-vertex KLR) algebra `RingQuot (NHRel n)` over `ℂ`
admits a homogeneous conjugate-linear ring automorphism (in fact, an involution). -/
theorem main :
    ∀ n : ℕ, ∃ φ : RingQuot (NHRel n) ≃+* RingQuot (NHRel n),
      (∀ (c : ℂ) (x : RingQuot (NHRel n)),
        φ (RingQuot.mkRingHom (NHRel n) (MonoidAlgebra.single 1 c) * x) =
          RingQuot.mkRingHom (NHRel n) (MonoidAlgebra.single 1 (starRingEnd ℂ c)) * φ x) ∧
      (∀ (d : ℤ) (a : MonoidAlgebra ℂ (FreeMonoid (NHGen n))),
        (∀ w, a.coeff w ≠ 0 → nhDeg w = d) →
          ∃ b : MonoidAlgebra ℂ (FreeMonoid (NHGen n)),
            (∀ w, b.coeff w ≠ 0 → nhDeg w = d) ∧
            φ (RingQuot.mkRingHom (NHRel n) a) = RingQuot.mkRingHom (NHRel n) b) ∧
      (∀ x : RingQuot (NHRel n), φ (φ x) = x) := by
  sorry

end OMA.S_mo_333396

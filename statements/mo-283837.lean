import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Morita equivalent algebras in a fusion category

Source: https://mathoverflow.net/questions/283837 (comment by Qiaochu Yuan and answer).
Credit: @yhay81

In the discussion of Morita equivalence for ordinary algebras, the answer explains that the
corner algebra `B = e M_n(A) e` of an idempotent matrix `e ∈ M_n(A)` arises as the endomorphism
ring `End_A(P)` of the finitely generated projective direct summand `P = e(A^n)` of `A^n`.

We state this isomorphism for any commutative ring `A`, `n : ℕ`, and idempotent matrix
`e : Matrix (Fin n) (Fin n) A` (`e * e = e`): the corner ring `CornerRing A n e he` of matrices
`M` satisfying `e * M * e = M` (with multiplicative identity `e` and matrix operations) is
ring-isomorphic to `Module.End A (LinearMap.range (Matrix.mulVecLin e))`.

Not stated here: Morita equivalence of module categories, algebras internal to braided fusion
categories, or constructive methods for finding a full idempotent.
-/

namespace OMA.S_mo_283837

/-- The corner ring `e M_n(A) e = { M : Matrix (Fin n) (Fin n) A | e * M * e = M }` of an
idempotent matrix `e`. -/
structure CornerRing (A : Type) [CommRing A] (n : ℕ)
    (e : Matrix (Fin n) (Fin n) A) (he : e * e = e) where
  val : Matrix (Fin n) (Fin n) A
  prop : e * val * e = val

namespace CornerRing

variable {A : Type} [CommRing A] {n : ℕ} {e : Matrix (Fin n) (Fin n) A} {he : e * e = e}

instance : Zero (CornerRing A n e he) := ⟨⟨0, by simp⟩⟩
instance : One (CornerRing A n e he) := ⟨⟨e, by simp [he]⟩⟩
instance : Add (CornerRing A n e he) :=
  ⟨fun M N => ⟨M.val + N.val, by simp [mul_add, add_mul, M.prop, N.prop]⟩⟩
instance : Neg (CornerRing A n e he) :=
  ⟨fun M => ⟨-M.val, by simp [M.prop]⟩⟩
instance : Sub (CornerRing A n e he) :=
  ⟨fun M N => ⟨M.val - N.val, by simp [mul_sub, sub_mul, M.prop, N.prop]⟩⟩
instance : Mul (CornerRing A n e he) :=
  ⟨fun M N => ⟨M.val * N.val, by
    have hL : e * M.val = M.val := by
      calc e * M.val = e * (e * M.val * e) := by rw [M.prop]
        _ = (e * e) * M.val * e := by simp only [Matrix.mul_assoc]
        _ = e * M.val * e := by rw [he]
        _ = M.val := M.prop
    have hR : N.val * e = N.val := by
      calc N.val * e = (e * N.val * e) * e := by rw [N.prop]
        _ = e * N.val * (e * e) := by simp only [Matrix.mul_assoc]
        _ = e * N.val * e := by rw [he]
        _ = N.val := N.prop
    calc e * (M.val * N.val) * e = (e * M.val) * (N.val * e) := by simp only [Matrix.mul_assoc]
      _ = M.val * N.val := by rw [hL, hR]⟩⟩

instance : Ring (CornerRing A n e he) where
  add_assoc a b c := by
    change CornerRing.mk ((a.val + b.val) + c.val) _ = CornerRing.mk (a.val + (b.val + c.val)) _
    congr 1; exact add_assoc a.val b.val c.val
  zero_add a := by
    cases a with | mk v hp =>
    change CornerRing.mk (0 + v) _ = CornerRing.mk v hp
    congr 1; exact zero_add v
  add_zero a := by
    cases a with | mk v hp =>
    change CornerRing.mk (v + 0) _ = CornerRing.mk v hp
    congr 1; exact add_zero v
  nsmul := nsmulRec
  add_comm a b := by
    change CornerRing.mk (a.val + b.val) _ = CornerRing.mk (b.val + a.val) _
    congr 1; exact add_comm a.val b.val
  zsmul := zsmulRec
  neg_add_cancel a := by
    change CornerRing.mk (-a.val + a.val) _ = CornerRing.mk 0 _
    congr 1; exact neg_add_cancel a.val
  sub_eq_add_neg a b := by
    change CornerRing.mk (a.val - b.val) _ = CornerRing.mk (a.val + -b.val) _
    congr 1; exact sub_eq_add_neg a.val b.val
  mul_assoc a b c := by
    change CornerRing.mk ((a.val * b.val) * c.val) _ = CornerRing.mk (a.val * (b.val * c.val)) _
    congr 1; exact Matrix.mul_assoc a.val b.val c.val
  one_mul a := by
    cases a with | mk v hp =>
    change CornerRing.mk (e * v) _ = CornerRing.mk v hp
    congr 1
    calc e * v = e * (e * v * e) := by rw [hp]
      _ = (e * e) * v * e := by simp only [Matrix.mul_assoc]
      _ = e * v * e := by rw [he]
      _ = v := hp
  mul_one a := by
    cases a with | mk v hp =>
    change CornerRing.mk (v * e) _ = CornerRing.mk v hp
    congr 1
    calc v * e = (e * v * e) * e := by rw [hp]
      _ = e * v * (e * e) := by simp only [Matrix.mul_assoc]
      _ = e * v * e := by rw [he]
      _ = v := hp
  left_distrib a b c := by
    change CornerRing.mk (a.val * (b.val + c.val)) _ = CornerRing.mk (a.val * b.val + a.val * c.val) _
    congr 1; exact Matrix.mul_add a.val b.val c.val
  right_distrib a b c := by
    change CornerRing.mk ((a.val + b.val) * c.val) _ = CornerRing.mk (a.val * c.val + b.val * c.val) _
    congr 1; exact Matrix.add_mul a.val b.val c.val
  zero_mul a := by
    change CornerRing.mk (0 * a.val) _ = CornerRing.mk 0 _
    congr 1; exact Matrix.zero_mul a.val
  mul_zero a := by
    change CornerRing.mk (a.val * 0) _ = CornerRing.mk 0 _
    congr 1; exact Matrix.mul_zero a.val

end CornerRing

/-- For any commutative ring `A` and idempotent matrix `e : Matrix (Fin n) (Fin n) A`, the corner
ring `e M_n(A) e` is ring-isomorphic to `Module.End A (LinearMap.range (Matrix.mulVecLin e))`. -/
theorem main :
    ∀ (A : Type) [CommRing A] (n : ℕ) (e : Matrix (Fin n) (Fin n) A) (he : e * e = e),
      Nonempty (CornerRing A n e he ≃+* Module.End A (LinearMap.range (Matrix.mulVecLin e))) := by
  sorry

end OMA.S_mo_283837

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! # Failure of Zariski-local simple connectedness of affine varieties (dim ≥ 2)
Source: https://mathoverflow.net/questions/406128

Question (1) asks whether an irreducible algebraic variety `X / k` of dimension
at least `2` (over a field of characteristic `0`, or more generally `char k ≠ 2`)
is locally simply connected in the Zariski topology.

As explained in the comments, the answer is no: for any point `x ∈ X` of a
positive-dimensional variety, there is a regular function `f` invertible near `x`
that is not a square in the function field, so `Spec(O_V[T]/(T^2 - f)) → V`
gives a nontrivial connected degree-2 finite étale cover of a Zariski open
neighborhood `V` of `x`.

We formalize the affirmative claim for affine space `𝔸^n_k` (`n ≥ 2`, `(2 : k) ≠ 0`)
at the origin `0`: that there exists a principal Zariski open neighborhood `D(g)`
of `0` (`g(0) ≠ 0`) such that no smaller principal Zariski open neighborhood
`D(h) ⊆ D(g)` of `0` (`h(0) ≠ 0`, `g ∣ h`) admits a connected (integral-domain)
degree-2 étale cover `A[T]/(T^2 - f)` (`f ∈ Aˣ`, modeled as `QuadCover A f`).
This statement is false and is disproved in `OMA.disproof`.

Credit: @yhay81
-/

namespace OMA.S_mo_406128

/-- The quadratic `A`-algebra `A[T] / (T^2 - f)`, free of rank `2` over `A`.
When `2` and `f` are units in `A`, its discriminant `4 f` is a unit, so
`Spec(QuadCover A f) → Spec(A)` is a finite étale cover of degree `2`. -/
structure QuadCover (A : Type) [CommRing A] (f : A) where
  re : A
  im : A

instance (A : Type) [CommRing A] (f : A) : CommRing (QuadCover A f) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  mul x y := ⟨x.re * y.re + f * x.im * y.im, x.re * y.im + x.im * y.re⟩
  one := ⟨1, 0⟩
  nsmul n x := ⟨(n : A) * x.re, (n : A) * x.im⟩
  nsmul_zero x := by
    show QuadCover.mk ((0 : ℕ) * x.re) ((0 : ℕ) * x.im) = QuadCover.mk 0 0
    congr 1 <;> simp
  nsmul_succ n x := by
    show QuadCover.mk (((n + 1 : ℕ) : A) * x.re) (((n + 1 : ℕ) : A) * x.im) =
         QuadCover.mk ((n : A) * x.re + x.re) ((n : A) * x.im + x.im)
    congr 1 <;> push_cast <;> ring
  zsmul z x := ⟨(z : A) * x.re, (z : A) * x.im⟩
  zsmul_zero' x := by
    show QuadCover.mk (((0 : ℤ) : A) * x.re) (((0 : ℤ) : A) * x.im) = QuadCover.mk 0 0
    congr 1 <;> simp
  zsmul_succ' n x := by
    show QuadCover.mk ((((Int.ofNat n.succ) : ℤ) : A) * x.re) ((((Int.ofNat n.succ) : ℤ) : A) * x.im) =
         QuadCover.mk ((((Int.ofNat n) : ℤ) : A) * x.re + x.re) ((((Int.ofNat n) : ℤ) : A) * x.im + x.im)
    congr 1 <;> simp only [Int.ofNat_eq_natCast] <;> push_cast <;> ring
  zsmul_neg' n x := by
    show QuadCover.mk ((((Int.negSucc n) : ℤ) : A) * x.re) ((((Int.negSucc n) : ℤ) : A) * x.im) =
         QuadCover.mk (-((((Int.ofNat n.succ) : ℤ) : A) * x.re)) (-((((Int.ofNat n.succ) : ℤ) : A) * x.im))
    congr 1 <;> simp only [Int.cast_negSucc, Int.ofNat_eq_natCast] <;> push_cast <;> ring
  add_assoc a b c := by
    show QuadCover.mk ((a.re + b.re) + c.re) ((a.im + b.im) + c.im) =
         QuadCover.mk (a.re + (b.re + c.re)) (a.im + (b.im + c.im))
    congr 1 <;> ring
  zero_add a := by
    cases a with | mk r i =>
    show QuadCover.mk (0 + r) (0 + i) = QuadCover.mk r i
    congr 1 <;> ring
  add_zero a := by
    cases a with | mk r i =>
    show QuadCover.mk (r + 0) (i + 0) = QuadCover.mk r i
    congr 1 <;> ring
  add_comm a b := by
    show QuadCover.mk (a.re + b.re) (a.im + b.im) =
         QuadCover.mk (b.re + a.re) (b.im + a.im)
    congr 1 <;> ring
  neg_add_cancel a := by
    show QuadCover.mk (-a.re + a.re) (-a.im + a.im) = QuadCover.mk 0 0
    congr 1 <;> ring
  mul_assoc a b c := by
    show QuadCover.mk
      ((a.re * b.re + f * a.im * b.im) * c.re + f * (a.re * b.im + a.im * b.re) * c.im)
      ((a.re * b.re + f * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re) =
      QuadCover.mk
      (a.re * (b.re * c.re + f * b.im * c.im) + f * a.im * (b.re * c.im + b.im * c.re))
      (a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + f * b.im * c.im))
    congr 1 <;> ring
  one_mul a := by
    cases a with | mk r i =>
    show QuadCover.mk (1 * r + f * 0 * i) (1 * i + 0 * r) = QuadCover.mk r i
    congr 1 <;> ring
  mul_one a := by
    cases a with | mk r i =>
    show QuadCover.mk (r * 1 + f * i * 0) (r * 0 + i * 1) = QuadCover.mk r i
    congr 1 <;> ring
  mul_comm a b := by
    show QuadCover.mk (a.re * b.re + f * a.im * b.im) (a.re * b.im + a.im * b.re) =
         QuadCover.mk (b.re * a.re + f * b.im * a.im) (b.re * a.im + b.im * a.re)
    congr 1 <;> ring
  left_distrib a b c := by
    show QuadCover.mk
      (a.re * (b.re + c.re) + f * a.im * (b.im + c.im))
      (a.re * (b.im + c.im) + a.im * (b.re + c.re)) =
      QuadCover.mk
      ((a.re * b.re + f * a.im * b.im) + (a.re * c.re + f * a.im * c.im))
      ((a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re))
    congr 1 <;> ring
  right_distrib a b c := by
    show QuadCover.mk
      ((a.re + b.re) * c.re + f * (a.im + b.im) * c.im)
      ((a.re + b.re) * c.im + (a.im + b.im) * c.re) =
      QuadCover.mk
      ((a.re * c.re + f * a.im * c.im) + (b.re * c.re + f * b.im * c.im))
      ((a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re))
    congr 1 <;> ring
  zero_mul a := by
    show QuadCover.mk (0 * a.re + f * 0 * a.im) (0 * a.im + 0 * a.re) = QuadCover.mk 0 0
    congr 1 <;> ring
  mul_zero a := by
    show QuadCover.mk (a.re * 0 + f * a.im * 0) (a.re * 0 + a.im * 0) = QuadCover.mk 0 0
    congr 1 <;> ring

theorem main :
    ∀ (k : Type) [Field k],
      (2 : k) ≠ 0 →
      ∀ (n : ℕ), 2 ≤ n →
        ∃ (g : MvPolynomial (Fin n) k),
          MvPolynomial.eval 0 g ≠ 0 ∧
          ∀ (h : MvPolynomial (Fin n) k),
            MvPolynomial.eval 0 h ≠ 0 →
            g ∣ h →
            ∀ (f : Localization.Away h),
              IsUnit f →
              ¬ IsDomain (QuadCover (Localization.Away h) f) := by
  sorry

end OMA.S_mo_406128

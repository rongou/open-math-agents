import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Ring

/-!
# Statement of MathOverflow 382740: Computing `m_3` of an `Ext`-algebra

We formalize the core homological algebra and concrete computation of the `A_3`-structure
(`m_3` higher multiplication) on the cohomology / `Ext`-algebra of a DG-algebra:
1. Homotopy Transfer Theorem (Kadeishvili / Homological Perturbation Lemma): given any
   `ℚ`-algebra `A` with parity involution `σ`, differential `d` satisfying `d² = 0`,
   `d ∘ σ = -σ ∘ d`, and the graded Leibniz rule, and any homotopy contraction `(i, p, h)`
   onto a `ℚ`-module `H` with parity involution `σH`, the transferred binary product
   `m₂(a, b) = p(i(a) * i(b))` is strictly associative, and the transferred triple product
   `m₃(a, b, c) = p(h(i(a) * i(b)) * i(c) - i(σH a) * h(i(b) * i(c)))` satisfies the
   Stasheff `A_4` (Hochschild 3-cocycle) identity.
2. Massey Product Theorem & Indeterminacy: whenever `m₂(a, b) = 0` and `m₂(b, c) = 0`,
   `m₃(a, b, c)` is represented by a cocycle and any other choice of bounding cochains
   `(u', v')` yields a cocycle whose class differs from `m₃(a, b, c)` by the exact Massey
   indeterminacy `m₂(p(u' - h(i a * i b)), c) - m₂(σH a, p(v' - h(i b * i c)))`.
3. Gauge Stability in `HH³`: shifting `m₃` by the Hochschild coboundary `δ_HH(f₂)` of any
   parity-reversing bilinear `A_∞`-gauge `f₂` preserves the Stasheff `A_4` cocycle identity.
4. Concrete non-formal `Ext`-algebra computation for `R = ℚ[x]/(x³)`: on the explicit
   2-periodic endomorphism DG-algebra `PeriodicEnd3` of the minimal resolution of `ℚ` over
   `ℚ[x]/(x³)`, we construct an explicit strong deformation retract onto `ExtSpace3` and
   prove `m₂(y, y) = 0`, `m₃(y, y, y) = -z ≠ 0`, and that `m₃(y, y, y) + δ_HH(f₂)(y, y, y) ≠ 0`
   for every parity-reversing `f₂`, establishing non-vanishing of `[m₃] ∈ HH³` (non-formality).
-/

namespace OMA.S_mo_382740

section HomotopyTransfer

/-- Transferred binary multiplication `m₂(a, b) = p(i(a) * i(b))` on `H`. -/
def transferredM2 {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
    (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (a b : H) : H :=
  p (i a * i b)

/-- Transferred triple multiplication `m₃(a, b, c)` via Homological Perturbation / Kadeishvili. -/
def transferredM3 {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
    (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A)
    (a b c : H) : H :=
  p (h (i a * i b) * i c - i (σH a) * h (i b * i c))

/-- Hochschild 2-cochain coboundary `δ_HH(f₂)` with respect to `m₂` and parity `σH`. -/
def hochschildCoboundary {H : Type} [AddCommGroup H] [Module ℚ H]
    (σH : H →ₗ[ℚ] H) (m2 : H → H → H) (f2 : H →ₗ[ℚ] H →ₗ[ℚ] H)
    (a b c : H) : H :=
  m2 (σH a) (f2 b c) - f2 (m2 a b) c + f2 a (m2 b c) - m2 (f2 a b) c

/-- Stasheff `A_4` (Hochschild 3-cocycle) identity for a triple product `m₃` over `(m₂, σH)`. -/
def IsStasheffA4 {H : Type} [AddCommGroup H] [Module ℚ H]
    (σH : H →ₗ[ℚ] H) (m2 : H → H → H) (m3 : H → H → H → H) : Prop :=
  ∀ a b c d : H,
    m2 (m3 a b c) d + m2 (σH a) (m3 b c d) =
      m3 (m2 a b) c d - m3 a (m2 b c) d + m3 a b (m2 c d)

/-- Super DG-algebra axioms on a `ℚ`-algebra `A` with parity involution `σ` and differential `d`. -/
def IsSuperDGA {A : Type} [Ring A] [Algebra ℚ A]
    (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A) : Prop :=
  (∀ x : A, σ (σ x) = x) ∧
  (∀ x : A, d (d x) = 0) ∧
  (∀ x : A, d (σ x) = -σ (d x)) ∧
  (∀ x y : A, d (x * y) = d x * y + σ x * d y)

/-- Homotopy contraction (deformation retract) data `(σH, i, p, h)` from `(A, σ, d)` onto `H`. -/
def IsContraction {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
    (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
    (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A) : Prop :=
  (∀ x : H, σH (σH x) = x) ∧
  (∀ x : H, p (i x) = x) ∧
  (∀ x : H, d (i x) = 0) ∧
  (∀ a : A, p (d a) = 0) ∧
  (∀ a : A, a - i (p a) = d (h a) + h (d a)) ∧
  (∀ x : H, σ (i x) = i (σH x)) ∧
  (∀ a : A, p (σ a) = σH (p a)) ∧
  (∀ a : A, h (σ a) = -σ (h a))

end HomotopyTransfer

section ConcreteTruncPolyExt

/-- The truncated polynomial ring `R = ℚ[x]/(x³)` with elements `(c₀, c₁, c₂) ↦ c₀ + c₁ x + c₂ x²`. -/
structure TruncPoly3 where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  deriving DecidableEq

/-- The 2-periodic endomorphism algebra `PeriodicEnd3` of the minimal 2-periodic projective
resolution `⋯ → R → R → R` (alternating differentials `x` and `x²`) of `ℚ` over `R = ℚ[x]/(x³)`.
An element consists of an even-degree pair `(e0, e1) : R × R` and an odd-degree pair `(o0, o1) : R × R`. -/
structure PeriodicEnd3 where
  e0 : TruncPoly3
  e1 : TruncPoly3
  o0 : TruncPoly3
  o1 : TruncPoly3
  deriving DecidableEq

instance : Zero TruncPoly3 := ⟨⟨0, 0, 0⟩⟩
instance : One TruncPoly3 := ⟨⟨1, 0, 0⟩⟩
instance : Add TruncPoly3 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg TruncPoly3 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub TruncPoly3 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul TruncPoly3 := ⟨fun a b =>
  ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : SMul ℚ TruncPoly3 := ⟨fun q a => ⟨q * a.c0, q * a.c1, q * a.c2⟩⟩

instance : Zero PeriodicEnd3 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One PeriodicEnd3 := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add PeriodicEnd3 := ⟨fun a b => ⟨a.e0 + b.e0, a.e1 + b.e1, a.o0 + b.o0, a.o1 + b.o1⟩⟩
instance : Neg PeriodicEnd3 := ⟨fun a => ⟨-a.e0, -a.e1, -a.o0, -a.o1⟩⟩
instance : Sub PeriodicEnd3 := ⟨fun a b => ⟨a.e0 - b.e0, a.e1 - b.e1, a.o0 - b.o0, a.o1 - b.o1⟩⟩
instance : Mul PeriodicEnd3 := ⟨fun a b =>
  ⟨a.e0 * b.e0 + a.o0 * b.o1,
   a.e1 * b.e1 + a.o1 * b.o0,
   a.e0 * b.o0 + a.o0 * b.e1,
   a.e1 * b.o1 + a.o1 * b.e0⟩⟩
instance : SMul ℚ PeriodicEnd3 := ⟨fun q a => ⟨q • a.e0, q • a.e1, q • a.o0, q • a.o1⟩⟩

instance : Ring PeriodicEnd3 where
  add_assoc a b c := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases c with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  zero_add a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  add_zero a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    have h3 : ∀ x : PeriodicEnd3, -x = ⟨-x.e0, -x.e1, -x.o0, -x.o1⟩ := fun _ => rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [h0, h1, h2, h3, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  add_comm a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  sub_eq_add_neg a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    have h3 : ∀ x : PeriodicEnd3, -x = ⟨-x.e0, -x.e1, -x.o0, -x.o1⟩ := fun _ => rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    have h5 : ∀ x y : PeriodicEnd3, x - y = ⟨x.e0 - y.e0, x.e1 - y.e1, x.o0 - y.o0, x.o1 - y.o1⟩ := fun _ _ => rfl
    have h6 : ∀ x y : TruncPoly3, x - y = ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, h3, h4, h5, h6, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  mul_assoc a b c := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases c with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  one_mul a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (1 : PeriodicEnd3) = ⟨⟨1,0,0⟩, ⟨1,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  mul_one a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (1 : PeriodicEnd3) = ⟨⟨1,0,0⟩, ⟨1,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  left_distrib a b c := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases c with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h1, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  right_distrib a b c := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases c with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h1, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  zero_mul a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  mul_zero a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h0, hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

instance : Module ℚ PeriodicEnd3 where
  one_smul a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (q : ℚ) (x : PeriodicEnd3), q • x = ⟨q • x.e0, q • x.e1, q • x.o0, q • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (q : ℚ) (x : TruncPoly3), q • x = ⟨q * x.c0, q * x.c1, q * x.c2⟩ := fun _ _ => rfl
    simp only [hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  mul_smul q r a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    simp only [hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  smul_zero q := by
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    simp only [h0, hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  smul_add q a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [hs1, hs2, h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  add_smul q r a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [hs1, hs2, h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  zero_smul a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    simp only [h0, hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

instance : Algebra ℚ PeriodicEnd3 where
  algebraMap :=
    { toFun := fun q => ⟨⟨q, 0, 0⟩, ⟨q, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
      map_one' := rfl
      map_mul' := fun q r => by
        have hm1 : ∀ x y : PeriodicEnd3, x * y =
          ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
           x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
        have hm2 : ∀ x y : TruncPoly3, x * y =
          ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
        have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
        simp only [hm1, hm2, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
        repeat' (first | exact trivial | constructor | ring)
      map_zero' := rfl
      map_add' := fun q r => by
        have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
        have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
        simp only [h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
        repeat' (first | exact trivial | constructor | ring) }
  commutes' q a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hm1, hm2, h2,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  smul_def' q a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hs1, hs2, hm1, hm2, h2,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- Parity involution `σ(e, o) = (e, -o)` on `PeriodicEnd3`. -/
def periodicSigma : PeriodicEnd3 →ₐ[ℚ] PeriodicEnd3 where
  toFun a := ⟨a.e0, a.e1, -a.o0, -a.o1⟩
  map_one' := by
    have h0 : (1 : PeriodicEnd3) = ⟨⟨1,0,0⟩, ⟨1,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [h0, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor)
  map_mul' a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hm1 : ∀ x y : PeriodicEnd3, x * y =
      ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
       x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := fun _ _ => rfl
    have hm2 : ∀ x y : TruncPoly3, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [hm1, hm2, h2, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_zero' := by
    have h0 : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [h0, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor)
  map_add' a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [h1, h2, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  commutes' q := by
    have ha : algebraMap ℚ PeriodicEnd3 q = ⟨⟨q,0,0⟩, ⟨q,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
    have h4 : ∀ x : TruncPoly3, -x = ⟨-x.c0, -x.c1, -x.c2⟩ := fun _ => rfl
    simp only [ha, h4, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor)

/-- Differential `d` on `PeriodicEnd3`:
`d_even(e0, e1) = (x*(e1 - e0), x²*(e0 - e1))` in odd degree,
`d_odd(o0, o1) = (x*o1 + x²*o0, x²*o0 + x*o1)` in even degree. -/
def periodicDiff : PeriodicEnd3 →ₗ[ℚ] PeriodicEnd3 where
  toFun a :=
    ⟨⟨0, a.o1.c0, a.o1.c1 + a.o0.c0⟩,
     ⟨0, a.o1.c0, a.o0.c0 + a.o1.c1⟩,
     ⟨0, a.e1.c0 - a.e0.c0, a.e1.c1 - a.e0.c1⟩,
     ⟨0, 0, a.e0.c0 - a.e1.c0⟩⟩
  map_add' a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ x y : PeriodicEnd3, x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := fun _ _ => rfl
    have h2 : ∀ x y : TruncPoly3, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_smul' q a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (x : PeriodicEnd3), c • x = ⟨c • x.e0, c • x.e1, c • x.o0, c • x.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (x : TruncPoly3), c • x = ⟨c * x.c0, c * x.c1, c * x.c2⟩ := fun _ _ => rfl
    simp only [RingHom.id_apply, hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- Cohomology `Ext`-space `ExtSpace3 = (ℚ × ℚ) × (ℚ × ℚ)` (even and odd parts). -/
abbrev ExtSpace3 := (ℚ × ℚ) × (ℚ × ℚ)

/-- Parity involution on `ExtSpace3`: `(e, o) ↦ (e, -o)`. -/
def extSigma : ExtSpace3 →ₗ[ℚ] ExtSpace3 where
  toFun x := (x.1, (-x.2.1, -x.2.2))
  map_add' x y := by
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases y with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_smul' q x := by
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [RingHom.id_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- Inclusion `i : ExtSpace3 →ₗ[ℚ] PeriodicEnd3` of cohomology representatives. -/
def extInc : ExtSpace3 →ₗ[ℚ] PeriodicEnd3 where
  toFun x := ⟨⟨x.1.1, 0, x.1.2⟩, ⟨x.1.1, 0, 0⟩, ⟨x.2.1, 0, 0⟩, ⟨0, -x.2.1, x.2.2⟩⟩
  map_add' x y := by
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases y with ⟨⟨_,_⟩,⟨_,_⟩⟩
    have h1 : ∀ u v : PeriodicEnd3, u + v = ⟨u.e0 + v.e0, u.e1 + v.e1, u.o0 + v.o0, u.o1 + v.o1⟩ := fun _ _ => rfl
    have h2 : ∀ u v : TruncPoly3, u + v = ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩ := fun _ _ => rfl
    simp only [Prod.mk_add_mk, h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_smul' q x := by
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (u : PeriodicEnd3), c • u = ⟨c • u.e0, c • u.e1, c • u.o0, c • u.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (u : TruncPoly3), c • u = ⟨c * u.c0, c * u.c1, c * u.c2⟩ := fun _ _ => rfl
    simp only [RingHom.id_apply, Prod.smul_mk, smul_eq_mul, hs1, hs2,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- Projection `p : PeriodicEnd3 →ₗ[ℚ] ExtSpace3` onto cohomology. -/
def extProj : PeriodicEnd3 →ₗ[ℚ] ExtSpace3 where
  toFun a := ((a.e0.c0, a.e0.c2 - a.e1.c2), (a.o0.c0, a.o0.c1 + a.o1.c2))
  map_add' a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ u v : PeriodicEnd3, u + v = ⟨u.e0 + v.e0, u.e1 + v.e1, u.o0 + v.o0, u.o1 + v.o1⟩ := fun _ _ => rfl
    have h2 : ∀ u v : TruncPoly3, u + v = ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, Prod.mk_add_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_smul' q a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (u : PeriodicEnd3), c • u = ⟨c • u.e0, c • u.e1, c • u.o0, c • u.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (u : TruncPoly3), c • u = ⟨c * u.c0, c * u.c1, c * u.c2⟩ := fun _ _ => rfl
    simp only [RingHom.id_apply, hs1, hs2, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- Contracting homotopy `h : PeriodicEnd3 →ₗ[ℚ] PeriodicEnd3`. -/
def extHom : PeriodicEnd3 →ₗ[ℚ] PeriodicEnd3 where
  toFun a := ⟨⟨0, 0, 0⟩, ⟨a.o0.c1, a.o0.c2, 0⟩, ⟨0, 0, 0⟩, ⟨a.e0.c1, a.e1.c2, 0⟩⟩
  map_add' a b := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases b with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have h1 : ∀ u v : PeriodicEnd3, u + v = ⟨u.e0 + v.e0, u.e1 + v.e1, u.o0 + v.o0, u.o1 + v.o1⟩ := fun _ _ => rfl
    have h2 : ∀ u v : TruncPoly3, u + v = ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩ := fun _ _ => rfl
    simp only [h1, h2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  map_smul' q a := by
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    have hs1 : ∀ (c : ℚ) (u : PeriodicEnd3), c • u = ⟨c • u.e0, c • u.e1, c • u.o0, c • u.o1⟩ := fun _ _ => rfl
    have hs2 : ∀ (c : ℚ) (u : TruncPoly3), c • u = ⟨c * u.c0, c * u.c1, c * u.c2⟩ := fun _ _ => rfl
    simp only [RingHom.id_apply, hs1, hs2, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

/-- The Yoneda `Ext¹` generator `y` in `ExtSpace3`. -/
def extY : ExtSpace3 := ((0, 0), (1, 0))

/-- The periodicity `Ext²` generator `z` in `ExtSpace3`. -/
def extZ : ExtSpace3 := ((1, 0), (0, 0))

end ConcreteTruncPolyExt

/-- Main theorem for MathOverflow 382740:
1. Homotopy Transfer Theorem (Kadeishvili / HPL): for any super DG-algebra `(A, σ, d)` and
   contraction `(σH, i, p, h)` onto `H`, the transferred binary product `m₂` is strictly
   associative and the transferred triple product `m₃` satisfies the Stasheff `A_4`
   (Hochschild 3-cocycle) identity.
2. Massey Product Theorem & Indeterminacy: whenever `m₂(a, b) = 0` and `m₂(b, c) = 0`,
   the Massey representative is a cocycle projecting to `m₃(a, b, c)`, and any other
   bounding cochains `(u', v')` yield a cocycle whose class differs by exact Massey
   indeterminacy.
3. Gauge Stability: shifting `m₃` by `δ_HH(f₂)` for any parity-reversing bilinear `f₂`
   preserves the Stasheff `A_4` cocycle identity.
4. Concrete Non-Formal `Ext`-algebra (`R = ℚ[x]/(x³)`): `PeriodicEnd3` with
   `(periodicSigma, periodicDiff)` and `(extSigma, extInc, extProj, extHom)` is a strong
   deformation retract (satisfying all three side conditions `h ∘ i = 0`, `p ∘ h = 0`,
   `h ∘ h = 0`), on which `m₂(y, y) = 0`, `m₃(y, y, y) = -z ≠ 0`, and for every
   parity-reversing `ℚ`-bilinear `f₂`, `m₃(y, y, y) + δ_HH(f₂)(y, y, y) ≠ 0`. -/
theorem main :
    (∀ (A H : Type) [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
        (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
        (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A),
      IsSuperDGA σ d → IsContraction σ d σH i p h →
      (∀ a b c : H,
        transferredM2 i p (transferredM2 i p a b) c =
          transferredM2 i p a (transferredM2 i p b c)) ∧
      IsStasheffA4 σH (transferredM2 i p) (transferredM3 σH i p h)) ∧
    (∀ (A H : Type) [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
        (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
        (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A),
      IsSuperDGA σ d → IsContraction σ d σH i p h →
      ∀ a b c : H,
        transferredM2 i p a b = 0 → transferredM2 i p b c = 0 →
        d (h (i a * i b) * i c - i (σH a) * h (i b * i c)) = 0 ∧
        ∀ u' v' : A, d u' = i a * i b → d v' = i b * i c →
          d (u' * i c - i (σH a) * v') = 0 ∧
          p (u' * i c - i (σH a) * v') - transferredM3 σH i p h a b c =
            transferredM2 i p (p (u' - h (i a * i b))) c -
              transferredM2 i p (σH a) (p (v' - h (i b * i c)))) ∧
    (∀ (A H : Type) [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
        (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
        (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A),
      IsSuperDGA σ d → IsContraction σ d σH i p h →
      ∀ f2 : H →ₗ[ℚ] H →ₗ[ℚ] H,
        (∀ x y : H, σH (f2 x y) = -f2 (σH x) (σH y)) →
        IsStasheffA4 σH (transferredM2 i p)
          (fun a b c =>
            transferredM3 σH i p h a b c +
              hochschildCoboundary σH (transferredM2 i p) f2 a b c)) ∧
    (IsSuperDGA periodicSigma periodicDiff ∧
     IsContraction periodicSigma periodicDiff extSigma extInc extProj extHom ∧
     (∀ x : ExtSpace3, extHom (extInc x) = 0) ∧
     (∀ a : PeriodicEnd3, extProj (extHom a) = 0) ∧
     (∀ a : PeriodicEnd3, extHom (extHom a) = 0) ∧
     transferredM2 extInc extProj extY extY = 0 ∧
     transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ ∧
     (-extZ : ExtSpace3) ≠ 0 ∧
     ∀ f2 : ExtSpace3 →ₗ[ℚ] ExtSpace3 →ₗ[ℚ] ExtSpace3,
       (∀ x y : ExtSpace3, extSigma (f2 x y) = -f2 (extSigma x) (extSigma y)) →
       transferredM3 extSigma extInc extProj extHom extY extY extY +
         hochschildCoboundary extSigma (transferredM2 extInc extProj) f2 extY extY extY ≠ 0) := by
  sorry

end OMA.S_mo_382740

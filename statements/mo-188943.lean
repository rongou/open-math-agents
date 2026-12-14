import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_188943

/-- The special linear group `SL₂(K)`. -/
def SL2 (K : Type) [CommRing K] : Type :=
  { g : Matrix (Fin 2) (Fin 2) K // g.det = 1 }

/-- The general linear group `GL₂(ℂ)`. -/
def GL2C : Type :=
  { g : Matrix (Fin 2) (Fin 2) ℂ // g.det ≠ 0 }

/-- The Lie algebra `sl₂(K)` of traceless `2 × 2` matrices. -/
def sl2 (K : Type) [CommRing K] : Type :=
  { X : Matrix (Fin 2) (Fin 2) K // X 0 0 + X 1 1 = 0 }

/-- Commutator Lie bracket on `sl₂(K)`. -/
def sl2Bracket {K : Type} [CommRing K] (X Y : sl2 K) : sl2 K :=
  ⟨X.1 * Y.1 - Y.1 * X.1, by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring⟩

/-- Adjoint action of `GL₂(ℂ)` on `sl₂(ℂ)` via `g X g⁻¹`. -/
noncomputable def adGL2C (g : GL2C) (X : sl2 ℂ) : sl2 ℂ :=
  let adj : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![g.1 1 1, -g.1 0 1], ![-g.1 1 0, g.1 0 0]]
  ⟨(g.1.det)⁻¹ • (g.1 * X.1 * adj), by
    have htr : X.1 0 0 + X.1 1 1 = 0 := X.2
    simp only [adj, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    calc g.1.det⁻¹ * ((g.1 0 0 * X.1 0 0 + g.1 0 1 * X.1 1 0) * g.1 1 1 +
            (g.1 0 0 * X.1 0 1 + g.1 0 1 * X.1 1 1) * -g.1 1 0) +
          g.1.det⁻¹ * ((g.1 1 0 * X.1 0 0 + g.1 1 1 * X.1 1 0) * -g.1 0 1 +
            (g.1 1 0 * X.1 0 1 + g.1 1 1 * X.1 1 1) * g.1 0 0)
        = g.1.det⁻¹ * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (X.1 0 0 + X.1 1 1) := by ring
      _ = 0 := by rw [htr, mul_zero]⟩

/-- A `ℂ`-Lie algebra automorphism of `sl₂(ℂ) × sl₂(ℂ)`. -/
def IsSl2ProdAut (φ : (sl2 ℂ × sl2 ℂ) → (sl2 ℂ × sl2 ℂ)) : Prop :=
  Function.Bijective φ ∧
  (∀ x y, (φ (⟨x.1.1 + y.1.1, by simp [add_add_add_comm, x.1.2, y.1.2]⟩,
              ⟨x.2.1 + y.2.1, by simp [add_add_add_comm, x.2.2, y.2.2]⟩)).1.1 =
            (φ x).1.1 + (φ y).1.1 ∧
          (φ (⟨x.1.1 + y.1.1, by simp [add_add_add_comm, x.1.2, y.1.2]⟩,
              ⟨x.2.1 + y.2.1, by simp [add_add_add_comm, x.2.2, y.2.2]⟩)).2.1 =
            (φ x).2.1 + (φ y).2.1) ∧
  (∀ c : ℂ, ∀ x,
    (φ (⟨c • x.1.1, by simp [smul_eq_mul, ← mul_add, x.1.2]⟩,
        ⟨c • x.2.1, by simp [smul_eq_mul, ← mul_add, x.2.2]⟩)).1.1 = c • (φ x).1.1 ∧
    (φ (⟨c • x.1.1, by simp [smul_eq_mul, ← mul_add, x.1.2]⟩,
        ⟨c • x.2.1, by simp [smul_eq_mul, ← mul_add, x.2.2]⟩)).2.1 = c • (φ x).2.1) ∧
  (∀ x y, φ (sl2Bracket x.1 y.1, sl2Bracket x.2 y.2) =
    (sl2Bracket (φ x).1 (φ y).1, sl2Bracket (φ x).2 (φ y).2))

/-- Explicit quaternion algebra `(a, b)_R` over a commutative ring `R`. -/
structure Quat (R : Type) (a b : R) where
  w : R
  x : R
  y : R
  z : R

/-- Multiplication in the quaternion algebra `(a, b)_R`. -/
def qMul {R : Type} [CommRing R] {a b : R} (p q : Quat R a b) : Quat R a b :=
  ⟨p.w * q.w + a * p.x * q.x + b * p.y * q.y - a * b * p.z * q.z,
   p.w * q.x + p.x * q.w - b * p.y * q.z + b * p.z * q.y,
   p.w * q.y + p.y * q.w + a * p.x * q.z - a * p.z * q.x,
   p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x⟩

/-- Addition in `(a, b)_R`. -/
def qAdd {R : Type} [CommRing R] {a b : R} (p q : Quat R a b) : Quat R a b :=
  ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- Subtraction in `(a, b)_R`. -/
def qSub {R : Type} [CommRing R] {a b : R} (p q : Quat R a b) : Quat R a b :=
  ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩

/-- Reduced norm on `(a, b)_R`. -/
def qNrd {R : Type} [CommRing R] {a b : R} (q : Quat R a b) : R :=
  q.w ^ 2 - a * q.x ^ 2 - b * q.y ^ 2 + a * b * q.z ^ 2

/-- Norm-1 group `SL₁((a, b)_R)`. -/
def SL1Quat (R : Type) [CommRing R] (a b : R) : Type :=
  { q : Quat R a b // qNrd q = 1 }

/-- Group multiplication on `SL₁((a, b)_R)`. -/
def sl1Mul {R : Type} [CommRing R] {a b : R} (p q : SL1Quat R a b) : SL1Quat R a b :=
  ⟨qMul p.1 q.1, by
    have hp := p.2; have hq := q.2
    simp only [qNrd, qMul] at hp hq ⊢
    calc (p.1.w * q.1.w + a * p.1.x * q.1.x + b * p.1.y * q.1.y - a * b * p.1.z * q.1.z) ^ 2 -
          a * (p.1.w * q.1.x + p.1.x * q.1.w - b * p.1.y * q.1.z + b * p.1.z * q.1.y) ^ 2 -
          b * (p.1.w * q.1.y + p.1.y * q.1.w + a * p.1.x * q.1.z - a * p.1.z * q.1.x) ^ 2 +
          a * b * (p.1.w * q.1.z + p.1.z * q.1.w + p.1.x * q.1.y - p.1.y * q.1.x) ^ 2
        = (p.1.w ^ 2 - a * p.1.x ^ 2 - b * p.1.y ^ 2 + a * b * p.1.z ^ 2) *
          (q.1.w ^ 2 - a * q.1.x ^ 2 - b * q.1.y ^ 2 + a * b * q.1.z ^ 2) := by ring
      _ = 1 * 1 := by rw [hp, hq]
      _ = 1 := one_mul 1⟩

/-- Pure quaternion Lie algebra `sl₁((a, b)_R)` (trace-zero elements). -/
def PureQuat (R : Type) [CommRing R] (a b : R) : Type :=
  { q : Quat R a b // q.w = 0 }

/-- Commutator Lie bracket on `sl₁((a, b)_R)`. -/
def pqBracket {R : Type} [CommRing R] {a b : R} (u v : PureQuat R a b) : PureQuat R a b :=
  ⟨qSub (qMul u.1 v.1) (qMul v.1 u.1), by
    simp only [qSub, qMul, u.2, v.2]
    ring⟩

/-- Quadratic extension `ℚ(√d)` represented as pairs `(re, im)`. -/
structure QuadQ (d : ℚ) where
  re : ℚ
  im : ℚ

/-- Addition in `ℚ(√d)`. -/
def quadAdd {d : ℚ} (u v : QuadQ d) : QuadQ d := ⟨u.re + v.re, u.im + v.im⟩

/-- Multiplication in `ℚ(√d)`. -/
def quadMul {d : ℚ} (u v : QuadQ d) : QuadQ d :=
  ⟨u.re * v.re + d * u.im * v.im, u.re * v.im + u.im * v.re⟩

/-- Commutative ring structure on `ℚ(√d)`. -/
instance instCommRingQuadQ (d : ℚ) : CommRing (QuadQ d) where
  add := quadAdd
  zero := ⟨0, 0⟩
  neg u := ⟨-u.re, -u.im⟩
  mul := quadMul
  one := ⟨1, 0⟩
  nsmul n u := ⟨(n : ℚ) * u.re, (n : ℚ) * u.im⟩
  zsmul n u := ⟨(n : ℚ) * u.re, (n : ℚ) * u.im⟩
  nsmul_zero u := by cases u; apply congrArg₂ QuadQ.mk <;> simp
  nsmul_succ n u := by
    rcases u with ⟨u1, u2⟩
    show QuadQ.mk (((n + 1 : ℕ) : ℚ) * u1) (((n + 1 : ℕ) : ℚ) * u2) =
         QuadQ.mk ((n : ℚ) * u1 + u1) ((n : ℚ) * u2 + u2)
    apply congrArg₂ QuadQ.mk <;> push_cast <;> ring
  zsmul_zero' u := by cases u; apply congrArg₂ QuadQ.mk <;> simp
  zsmul_succ' n u := by
    rcases u with ⟨u1, u2⟩
    show QuadQ.mk (((Int.ofNat (n + 1)) : ℚ) * u1) (((Int.ofNat (n + 1)) : ℚ) * u2) =
         QuadQ.mk (((Int.ofNat n) : ℚ) * u1 + u1) (((Int.ofNat n) : ℚ) * u2 + u2)
    apply congrArg₂ QuadQ.mk <;> simp only [Int.ofNat_eq_natCast] <;> push_cast <;> ring
  zsmul_neg' n u := by
    rcases u with ⟨u1, u2⟩
    show QuadQ.mk (((Int.negSucc n) : ℚ) * u1) (((Int.negSucc n) : ℚ) * u2) =
         QuadQ.mk (-(((Int.ofNat (n + 1)) : ℚ) * u1)) (-(((Int.ofNat (n + 1)) : ℚ) * u2))
    apply congrArg₂ QuadQ.mk <;> simp only [Int.ofNat_eq_natCast] <;> push_cast <;> ring
  add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    show QuadQ.mk (a1 + b1 + c1) (a2 + b2 + c2) = QuadQ.mk (a1 + (b1 + c1)) (a2 + (b2 + c2))
    apply congrArg₂ QuadQ.mk <;> ring
  zero_add a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (0 + a1) (0 + a2) = QuadQ.mk a1 a2
    apply congrArg₂ QuadQ.mk <;> ring
  add_zero a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (a1 + 0) (a2 + 0) = QuadQ.mk a1 a2
    apply congrArg₂ QuadQ.mk <;> ring
  neg_add_cancel a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (-a1 + a1) (-a2 + a2) = QuadQ.mk 0 0
    apply congrArg₂ QuadQ.mk <;> ring
  add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    show QuadQ.mk (a1 + b1) (a2 + b2) = QuadQ.mk (b1 + a1) (b2 + a2)
    apply congrArg₂ QuadQ.mk <;> ring
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    show QuadQ.mk ((a1 * b1 + d * a2 * b2) * c1 + d * (a1 * b2 + a2 * b1) * c2)
                  ((a1 * b1 + d * a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1) =
         QuadQ.mk (a1 * (b1 * c1 + d * b2 * c2) + d * a2 * (b1 * c2 + b2 * c1))
                  (a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 + d * b2 * c2))
    apply congrArg₂ QuadQ.mk <;> ring
  one_mul a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (1 * a1 + d * 0 * a2) (1 * a2 + 0 * a1) = QuadQ.mk a1 a2
    apply congrArg₂ QuadQ.mk <;> ring
  mul_one a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (a1 * 1 + d * a2 * 0) (a1 * 0 + a2 * 1) = QuadQ.mk a1 a2
    apply congrArg₂ QuadQ.mk <;> ring
  left_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    show QuadQ.mk (a1 * (b1 + c1) + d * a2 * (b2 + c2)) (a1 * (b2 + c2) + a2 * (b1 + c1)) =
         QuadQ.mk ((a1 * b1 + d * a2 * b2) + (a1 * c1 + d * a2 * c2))
                  ((a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1))
    apply congrArg₂ QuadQ.mk <;> ring
  right_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    show QuadQ.mk ((a1 + b1) * c1 + d * (a2 + b2) * c2) ((a1 + b1) * c2 + (a2 + b2) * c1) =
         QuadQ.mk ((a1 * c1 + d * a2 * c2) + (b1 * c1 + d * b2 * c2))
                  ((a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1))
    apply congrArg₂ QuadQ.mk <;> ring
  zero_mul a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (0 * a1 + d * 0 * a2) (0 * a2 + 0 * a1) = QuadQ.mk 0 0
    apply congrArg₂ QuadQ.mk <;> ring
  mul_zero a := by
    rcases a with ⟨a1, a2⟩
    show QuadQ.mk (a1 * 0 + d * a2 * 0) (a1 * 0 + a2 * 0) = QuadQ.mk 0 0
    apply congrArg₂ QuadQ.mk <;> ring
  mul_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    show QuadQ.mk (a1 * b1 + d * a2 * b2) (a1 * b2 + a2 * b1) =
         QuadQ.mk (b1 * a1 + d * b2 * a2) (b1 * a2 + b2 * a1)
    apply congrArg₂ QuadQ.mk <;> ring

/-- Scalar multiplication by `ℚ` on `PureQuat ℚ a b`. -/
def pqQSmul {a b : ℚ} (c : ℚ) (u : PureQuat ℚ a b) : PureQuat ℚ a b :=
  ⟨⟨0, c * u.1.x, c * u.1.y, c * u.1.z⟩, rfl⟩

/-- Scalar multiplication by `ℚ` on `PureQuat (QuadQ d) a b` (Weil restriction). -/
def pqQuadSmul {d : ℚ} {a b : QuadQ d} (c : ℚ) (u : PureQuat (QuadQ d) a b) :
    PureQuat (QuadQ d) a b :=
  let cq : QuadQ d := ⟨c, 0⟩
  ⟨⟨0, cq * u.1.x, cq * u.1.y, cq * u.1.z⟩, rfl⟩

/-- Addition on `PureQuat R a b`. -/
def pqAdd {R : Type} [CommRing R] {a b : R} (u v : PureQuat R a b) : PureQuat R a b :=
  ⟨qAdd u.1 v.1, by simp [qAdd, u.2, v.2]⟩

/-- Zero element of `PureQuat R a b`. -/
def pqZero {R : Type} [CommRing R] {a b : R} : PureQuat R a b :=
  ⟨⟨0, 0, 0, 0⟩, rfl⟩

/-- `ℚ`-Lie ideal predicate on `PureQuat (QuadQ d) a b`. -/
def IsResQLieIdeal {d : ℚ} {a b : QuadQ d} (I : Set (PureQuat (QuadQ d) a b)) : Prop :=
  pqZero ∈ I ∧
  (∀ u ∈ I, ∀ v ∈ I, pqAdd u v ∈ I) ∧
  (∀ c : ℚ, ∀ u ∈ I, pqQuadSmul c u ∈ I) ∧
  (∀ u ∈ I, ∀ v, pqBracket u v ∈ I)

/-- `ℚ`-Lie algebra isomorphism between two Type II Weil-restriction forms. -/
def IsResQLieIso {d₁ d₂ : ℚ} {a₁ b₁ : QuadQ d₁} {a₂ b₂ : QuadQ d₂}
    (φ : PureQuat (QuadQ d₁) a₁ b₁ → PureQuat (QuadQ d₂) a₂ b₂) : Prop :=
  Function.Bijective φ ∧
  (∀ u v, φ (pqAdd u v) = pqAdd (φ u) (φ v)) ∧
  (∀ c : ℚ, ∀ u, φ (pqQuadSmul c u) = pqQuadSmul c (φ u)) ∧
  (∀ u v, φ (pqBracket u v) = pqBracket (φ u) (φ v))

/-- `ℚ`-Lie algebra isomorphism between a Type II form and a Type I product form. -/
def IsTypeIItoTypeIIso {d : ℚ} {a b : QuadQ d} {a₁ b₁ a₂ b₂ : ℚ}
    (φ : PureQuat (QuadQ d) a b → PureQuat ℚ a₁ b₁ × PureQuat ℚ a₂ b₂) : Prop :=
  Function.Bijective φ ∧
  (∀ u v, φ (pqAdd u v) = (pqAdd (φ u).1 (φ v).1, pqAdd (φ u).2 (φ v).2)) ∧
  (∀ c : ℚ, ∀ u, φ (pqQuadSmul c u) = (pqQSmul c (φ u).1, pqQSmul c (φ u).2)) ∧
  (∀ u v, φ (pqBracket u v) = (pqBracket (φ u).1 (φ v).1, pqBracket (φ u).2 (φ v).2))

/-- Classification and structural properties of `ℚ`-forms of `SL₂ × SL₂`:
(1) `Aut_Lie(sl₂(ℂ) × sl₂(ℂ)) ≃ (PGL₂(ℂ) × PGL₂(ℂ)) ⋊ ℤ/2ℤ` (inner vs. swap dichotomy);
(2) Type I inner forms `SL₁(B₁) × SL₁(B₂)` split over `ℂ`, are non-simple over `ℚ`, and
    realize both split (`SL₂(ℚ)`) and anisotropic (`(-1, -1)_ℚ`) factors;
(3) Type II outer forms `Res_{E/ℚ}(SL₁(B))` for quadratic `E = ℚ(√d)` split over `ℂ`,
    have `ℚ`-simple 6-dimensional Lie algebras, and are never `ℚ`-isomorphic to Type I forms;
(4) Type II split forms `Res_{ℚ(√d₁)/ℚ}(SL₂)` and `Res_{ℚ(√d₂)/ℚ}(SL₂)` are `ℚ`-Lie
    isomorphic if and only if `d₂ = c² d₁` for some `c ∈ ℚ×`. -/
theorem main :
    -- (1) Automorphism group dichotomy: (PGL₂(ℂ) × PGL₂(ℂ)) ⋊ ℤ/2ℤ
    ((∀ φ, IsSl2ProdAut φ →
        (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₁ X, adGL2C g₂ Y)) ∨
        (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₂ Y, adGL2C g₁ X))) ∧
      (∀ g₁ g₂ : GL2C,
        (∀ X, adGL2C g₁ X = adGL2C g₂ X) ↔ ∃ c : ℂ, c ≠ 0 ∧ g₁.1 = c • g₂.1)) ∧
    -- (2) Type I forms: SL₁(B₁) × SL₁(B₂)
    ((∀ a₁ b₁ a₂ b₂ : ℚ, a₁ ≠ 0 → b₁ ≠ 0 → a₂ ≠ 0 → b₂ ≠ 0 →
        ∃ Φ : (SL1Quat ℂ a₁ b₁ × SL1Quat ℂ a₂ b₂) → (SL2 ℂ × SL2 ℂ),
          Function.Bijective Φ ∧
          ∀ p q, (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (Φ p).1.1 * (Φ q).1.1 ∧
                 (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (Φ p).2.1 * (Φ q).2.1) ∧
      (∃ Ψ : SL1Quat ℚ 1 1 → SL2 ℚ, Function.Bijective Ψ ∧
        ∀ p q : SL1Quat ℚ 1 1, (Ψ (sl1Mul p q)).1 = (Ψ p).1 * (Ψ q).1) ∧
      (∀ u : PureQuat ℚ (-1) (-1),
        (∀ v, pqBracket u (pqBracket u (pqBracket u v)) = pqZero) → u = pqZero) ∧
      (∃ X : sl2 ℚ, X.1 ≠ 0 ∧
        ∀ Y, sl2Bracket X (sl2Bracket X (sl2Bracket X Y)) = ⟨0, by simp⟩)) ∧
    -- (3) Type II forms: Res_{E/ℚ}(SL₁(B)) are ℚ-simple and split over ℂ
    ((∀ d : ℚ, (¬ ∃ r : ℚ, r ^ 2 = d) →
        ∀ a b : QuadQ d, a ≠ 0 → b ≠ 0 →
        (∃ s : ℂ, s ^ 2 = (d : ℂ) ∧
          let ePlus : QuadQ d → ℂ := fun z => (z.re : ℂ) + (z.im : ℂ) * s
          let eMinus : QuadQ d → ℂ := fun z => (z.re : ℂ) - (z.im : ℂ) * s
          ∃ Φ : (SL1Quat ℂ (ePlus a) (ePlus b) × SL1Quat ℂ (eMinus a) (eMinus b)) →
            (SL2 ℂ × SL2 ℂ),
            Function.Bijective Φ ∧
            ∀ p q, (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (Φ p).1.1 * (Φ q).1.1 ∧
                   (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (Φ p).2.1 * (Φ q).2.1) ∧
        (∀ I : Set (PureQuat (QuadQ d) a b), IsResQLieIdeal I →
          (∀ u ∈ I, u = pqZero) ∨ (∀ u, u ∈ I)) ∧
        (∀ a₁ b₁ a₂ b₂ : ℚ, ¬ ∃ φ, IsTypeIItoTypeIIso (d := d) (a := a) (b := b)
          (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) φ))) ∧
    -- (4) Exact field invariant separating Type II forms Res_{ℚ(√d)/ℚ}(SL₂)
    (∀ d₁ d₂ : ℚ, (¬ ∃ r : ℚ, r ^ 2 = d₁) → (¬ ∃ r : ℚ, r ^ 2 = d₂) →
      ((∃ φ, IsResQLieIso (d₁ := d₁) (d₂ := d₂) (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 1) φ) ↔
        ∃ c : ℚ, c ≠ 0 ∧ d₂ = c ^ 2 * d₁)) := by
  sorry

end OMA.S_mo_188943

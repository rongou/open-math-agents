import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Ring

namespace OMA.S_mo_267415

/-- Quadratic extension `R[y] / (y² - x)` with free `R`-basis `{1, y}`. -/
structure QuadExt (R : Type*) (x : R) where
  re : R
  im : R

section QuadExtInstances

variable {R : Type*} [CommRing R] {x : R}

private def quadZero : QuadExt R x := ⟨0, 0⟩
private def quadOne : QuadExt R x := ⟨1, 0⟩
private def quadAdd (a b : QuadExt R x) : QuadExt R x := ⟨a.re + b.re, a.im + b.im⟩
private def quadNeg (a : QuadExt R x) : QuadExt R x := ⟨-a.re, -a.im⟩
private def quadSub (a b : QuadExt R x) : QuadExt R x := ⟨a.re - b.re, a.im - b.im⟩
private def quadMul (a b : QuadExt R x) : QuadExt R x :=
  ⟨a.re * b.re + x * a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Zero (QuadExt R x) := ⟨quadZero⟩
instance : One (QuadExt R x) := ⟨quadOne⟩
instance : Add (QuadExt R x) := ⟨quadAdd⟩
instance : Neg (QuadExt R x) := ⟨quadNeg⟩
instance : Sub (QuadExt R x) := ⟨quadSub⟩
instance : Mul (QuadExt R x) := ⟨quadMul⟩

instance : CommRing (QuadExt R x) where
  add_assoc a b c := by
    show quadAdd (quadAdd a b) c = quadAdd a (quadAdd b c)
    dsimp only [quadAdd]; congr 1 <;> ring
  zero_add a := by
    show quadAdd quadZero a = a
    cases a; dsimp only [quadAdd, quadZero]; congr 1 <;> ring
  add_zero a := by
    show quadAdd a quadZero = a
    cases a; dsimp only [quadAdd, quadZero]; congr 1 <;> ring
  nsmul := nsmulRec
  add_comm a b := by
    show quadAdd a b = quadAdd b a
    dsimp only [quadAdd]; congr 1 <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by
    show quadAdd (quadNeg a) a = quadZero
    dsimp only [quadAdd, quadNeg, quadZero]; congr 1 <;> ring
  sub_eq_add_neg a b := by
    show quadSub a b = quadAdd a (quadNeg b)
    dsimp only [quadSub, quadAdd, quadNeg]; congr 1 <;> ring
  left_distrib a b c := by
    show quadMul a (quadAdd b c) = quadAdd (quadMul a b) (quadMul a c)
    dsimp only [quadMul, quadAdd]; congr 1 <;> ring
  right_distrib a b c := by
    show quadMul (quadAdd a b) c = quadAdd (quadMul a c) (quadMul b c)
    dsimp only [quadMul, quadAdd]; congr 1 <;> ring
  zero_mul a := by
    show quadMul quadZero a = quadZero
    dsimp only [quadMul, quadZero]; congr 1 <;> ring
  mul_zero a := by
    show quadMul a quadZero = quadZero
    dsimp only [quadMul, quadZero]; congr 1 <;> ring
  mul_assoc a b c := by
    show quadMul (quadMul a b) c = quadMul a (quadMul b c)
    dsimp only [quadMul]; congr 1 <;> ring
  one_mul a := by
    show quadMul quadOne a = a
    cases a; dsimp only [quadMul, quadOne]; congr 1 <;> ring
  mul_one a := by
    show quadMul a quadOne = a
    cases a; dsimp only [quadMul, quadOne]; congr 1 <;> ring
  mul_comm a b := by
    show quadMul a b = quadMul b a
    dsimp only [quadMul]; congr 1 <;> ring

end QuadExtInstances

/-- The local `(ℤ/2ℤ)³`-Galois cover `S = R[y₁, y₂, y₃] / (y₁² - x₁, y₂² - x₂, y₃² - x₃)`
realized as three iterated quadratic extensions. -/
abbrev CubeCover (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : Type _ :=
  QuadExt (QuadExt (QuadExt R x₁) ⟨x₂, 0⟩) ⟨⟨x₃, 0⟩, ⟨0, 0⟩⟩

/-- The bidouble cover `A = S^{⟨τ⟩}` with free `R`-basis `{1, w₁, w₂, w₃}` where
`w₁ = y₂y₃`, `w₂ = y₃y₁`, `w₃ = y₁y₂`. -/
structure BidoubleCover (R : Type*) (x₁ x₂ x₃ : R) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R

/-- The `τ`-anti-invariant `A`-submodule `S⁻ = {u ∈ S | τ(u) = -u}` with free `R`-basis
`{y₁y₂y₃, y₁, y₂, y₃}`, representing the numerator of the canonical module `f_* ω_{Y/X}`. -/
structure OddPart (R : Type*) (x₁ x₂ x₃ : R) where
  u0 : R
  u1 : R
  u2 : R
  u3 : R

section AlgebraicStructures

variable {R : Type*} [CommRing R] {x₁ x₂ x₃ : R}

/-- Construct an element of `CubeCover R x₁ x₂ x₃` from its 8 basis coordinates
`(c0, c1, c2, c3, c23, c31, c12, c123)` along `{1, y₁, y₂, y₃, y₂y₃, y₃y₁, y₁y₂, y₁y₂y₃}`. -/
def mkCube (c0 c1 c2 c3 c23 c31 c12 c123 : R) : CubeCover R x₁ x₂ x₃ :=
  ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩

/-- Coefficient of `y₁ y₂ y₃` in `S = CubeCover R x₁ x₂ x₃`. -/
def coeff123 (z : CubeCover R x₁ x₂ x₃) : R := z.im.im.im

private def quadIn {S : Type*} [CommRing S] {x : S} : S →+* QuadExt S x where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := by
    show (⟨r * s, 0⟩ : QuadExt S x) = quadMul ⟨r, 0⟩ ⟨s, 0⟩
    dsimp only [quadMul]; congr 1 <;> ring
  map_zero' := rfl
  map_add' r s := by
    show (⟨r + s, 0⟩ : QuadExt S x) = quadAdd ⟨r, 0⟩ ⟨s, 0⟩
    dsimp only [quadAdd]; congr 1; ring

instance : SMul R (CubeCover R x₁ x₂ x₃) :=
  ⟨fun r z => mkCube (r * z.re.re.re) (r * z.re.re.im) (r * z.re.im.re) (r * z.im.re.re)
    (r * z.im.im.re) (r * z.im.re.im) (r * z.re.im.im) (r * z.im.im.im)⟩

instance : Algebra R (CubeCover R x₁ x₂ x₃) where
  algebraMap := (quadIn.comp quadIn).comp quadIn
  commutes' := fun r a => mul_comm _ _
  smul_def' := fun r a => by
    rcases a with ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
    have h1 : ∀ (S : Type _) [CommRing S] (x s u v : S),
        quadIn (x := x) s * ⟨u, v⟩ = ⟨s * u, s * v⟩ := fun S _ x s u v => by
      show quadMul ⟨s, 0⟩ ⟨u, v⟩ = ⟨s * u, s * v⟩
      dsimp only [quadMul]; congr 1 <;> ring
    change mkCube (r * c0) (r * c1) (r * c2) (r * c3) (r * c23) (r * c31) (r * c12) (r * c123) =
      quadIn (quadIn (quadIn r)) *
        ⟨⟨⟨c0, c1⟩, ⟨c2, c12⟩⟩, ⟨⟨c3, c31⟩, ⟨c23, c123⟩⟩⟩
    rw [h1, h1, h1, h1, h1, h1, h1]
    rfl

private def bidZero : BidoubleCover R x₁ x₂ x₃ := ⟨0, 0, 0, 0⟩
private def bidOne : BidoubleCover R x₁ x₂ x₃ := ⟨1, 0, 0, 0⟩
private def bidAdd (a b : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3⟩
private def bidNeg (a : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨-a.a0, -a.a1, -a.a2, -a.a3⟩
private def bidSub (a b : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3⟩
private def bidMul (a b : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  { a0 := a.a0 * b.a0 + x₂ * x₃ * a.a1 * b.a1 + x₃ * x₁ * a.a2 * b.a2 + x₁ * x₂ * a.a3 * b.a3
    a1 := a.a0 * b.a1 + a.a1 * b.a0 + x₁ * (a.a2 * b.a3 + a.a3 * b.a2)
    a2 := a.a0 * b.a2 + a.a2 * b.a0 + x₂ * (a.a3 * b.a1 + a.a1 * b.a3)
    a3 := a.a0 * b.a3 + a.a3 * b.a0 + x₃ * (a.a1 * b.a2 + a.a2 * b.a1) }
private def bidSmul (r : R) (a : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨r * a.a0, r * a.a1, r * a.a2, r * a.a3⟩

instance : Zero (BidoubleCover R x₁ x₂ x₃) := ⟨bidZero⟩
instance : One (BidoubleCover R x₁ x₂ x₃) := ⟨bidOne⟩
instance : Add (BidoubleCover R x₁ x₂ x₃) := ⟨bidAdd⟩
instance : Neg (BidoubleCover R x₁ x₂ x₃) := ⟨bidNeg⟩
instance : Sub (BidoubleCover R x₁ x₂ x₃) := ⟨bidSub⟩
instance : Mul (BidoubleCover R x₁ x₂ x₃) := ⟨bidMul⟩
instance : SMul R (BidoubleCover R x₁ x₂ x₃) := ⟨bidSmul⟩

instance : CommRing (BidoubleCover R x₁ x₂ x₃) where
  add_assoc a b c := by
    show bidAdd (bidAdd a b) c = bidAdd a (bidAdd b c)
    dsimp only [bidAdd]; congr 1 <;> ring
  zero_add a := by
    show bidAdd bidZero a = a
    cases a; dsimp only [bidAdd, bidZero]; congr 1 <;> ring
  add_zero a := by
    show bidAdd a bidZero = a
    cases a; dsimp only [bidAdd, bidZero]; congr 1 <;> ring
  nsmul := nsmulRec
  add_comm a b := by
    show bidAdd a b = bidAdd b a
    dsimp only [bidAdd]; congr 1 <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by
    show bidAdd (bidNeg a) a = bidZero
    dsimp only [bidAdd, bidNeg, bidZero]; congr 1 <;> ring
  sub_eq_add_neg a b := by
    show bidSub a b = bidAdd a (bidNeg b)
    dsimp only [bidSub, bidAdd, bidNeg]; congr 1 <;> ring
  left_distrib a b c := by
    show bidMul a (bidAdd b c) = bidAdd (bidMul a b) (bidMul a c)
    dsimp only [bidMul, bidAdd]; congr 1 <;> ring
  right_distrib a b c := by
    show bidMul (bidAdd a b) c = bidAdd (bidMul a c) (bidMul b c)
    dsimp only [bidMul, bidAdd]; congr 1 <;> ring
  zero_mul a := by
    show bidMul bidZero a = bidZero
    dsimp only [bidMul, bidZero]; congr 1 <;> ring
  mul_zero a := by
    show bidMul a bidZero = bidZero
    dsimp only [bidMul, bidZero]; congr 1 <;> ring
  mul_assoc a b c := by
    show bidMul (bidMul a b) c = bidMul a (bidMul b c)
    dsimp only [bidMul]; congr 1 <;> ring
  one_mul a := by
    show bidMul bidOne a = a
    cases a; dsimp only [bidMul, bidOne]; congr 1 <;> ring
  mul_one a := by
    show bidMul a bidOne = a
    cases a; dsimp only [bidMul, bidOne]; congr 1 <;> ring
  mul_comm a b := by
    show bidMul a b = bidMul b a
    dsimp only [bidMul]; congr 1 <;> ring

instance : Algebra R (BidoubleCover R x₁ x₂ x₃) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by
        show (⟨r * s, 0, 0, 0⟩ : BidoubleCover R x₁ x₂ x₃) = bidMul ⟨r, 0, 0, 0⟩ ⟨s, 0, 0, 0⟩
        dsimp only [bidMul]; congr 1 <;> ring
      map_zero' := rfl
      map_add' := fun r s => by
        show (⟨r + s, 0, 0, 0⟩ : BidoubleCover R x₁ x₂ x₃) = bidAdd ⟨r, 0, 0, 0⟩ ⟨s, 0, 0, 0⟩
        dsimp only [bidAdd]; congr 1 <;> ring }
  commutes' := fun r a => mul_comm _ _
  smul_def' := fun r a => by
    show bidSmul r a = bidMul ⟨r, 0, 0, 0⟩ a
    dsimp only [bidSmul, bidMul]; congr 1 <;> ring

private def oddZero : OddPart R x₁ x₂ x₃ := ⟨0, 0, 0, 0⟩
private def oddAdd (u v : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ :=
  ⟨u.u0 + v.u0, u.u1 + v.u1, u.u2 + v.u2, u.u3 + v.u3⟩
private def oddNeg (u : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ :=
  ⟨-u.u0, -u.u1, -u.u2, -u.u3⟩
private def oddSub (u v : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ :=
  ⟨u.u0 - v.u0, u.u1 - v.u1, u.u2 - v.u2, u.u3 - v.u3⟩
private def oddSmul (a : BidoubleCover R x₁ x₂ x₃) (u : OddPart R x₁ x₂ x₃) :
    OddPart R x₁ x₂ x₃ :=
  { u0 := a.a0 * u.u0 + a.a1 * u.u1 + a.a2 * u.u2 + a.a3 * u.u3
    u1 := a.a0 * u.u1 + x₂ * x₃ * a.a1 * u.u0 + x₃ * a.a2 * u.u3 + x₂ * a.a3 * u.u2
    u2 := a.a0 * u.u2 + x₃ * x₁ * a.a2 * u.u0 + x₁ * a.a3 * u.u1 + x₃ * a.a1 * u.u3
    u3 := a.a0 * u.u3 + x₁ * x₂ * a.a3 * u.u0 + x₂ * a.a1 * u.u2 + x₁ * a.a2 * u.u1 }

instance : Zero (OddPart R x₁ x₂ x₃) := ⟨oddZero⟩
instance : Add (OddPart R x₁ x₂ x₃) := ⟨oddAdd⟩
instance : Neg (OddPart R x₁ x₂ x₃) := ⟨oddNeg⟩
instance : Sub (OddPart R x₁ x₂ x₃) := ⟨oddSub⟩

instance : AddCommGroup (OddPart R x₁ x₂ x₃) where
  add_assoc a b c := by
    show oddAdd (oddAdd a b) c = oddAdd a (oddAdd b c)
    dsimp only [oddAdd]; congr 1 <;> ring
  zero_add a := by
    show oddAdd oddZero a = a
    cases a; dsimp only [oddAdd, oddZero]; congr 1 <;> ring
  add_zero a := by
    show oddAdd a oddZero = a
    cases a; dsimp only [oddAdd, oddZero]; congr 1 <;> ring
  nsmul := nsmulRec
  add_comm a b := by
    show oddAdd a b = oddAdd b a
    dsimp only [oddAdd]; congr 1 <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by
    show oddAdd (oddNeg a) a = oddZero
    dsimp only [oddAdd, oddNeg, oddZero]; congr 1 <;> ring
  sub_eq_add_neg a b := by
    show oddSub a b = oddAdd a (oddNeg b)
    dsimp only [oddSub, oddAdd, oddNeg]; congr 1 <;> ring

instance : SMul (BidoubleCover R x₁ x₂ x₃) (OddPart R x₁ x₂ x₃) := ⟨oddSmul⟩

instance : Module (BidoubleCover R x₁ x₂ x₃) (OddPart R x₁ x₂ x₃) where
  one_smul u := by
    show oddSmul bidOne u = u
    cases u; dsimp only [oddSmul, bidOne]; congr 1 <;> ring
  mul_smul a b u := by
    show oddSmul (bidMul a b) u = oddSmul a (oddSmul b u)
    dsimp only [oddSmul, bidMul]; congr 1 <;> ring
  smul_zero a := by
    show oddSmul a oddZero = oddZero
    dsimp only [oddSmul, oddZero]; congr 1 <;> ring
  smul_add a u v := by
    show oddSmul a (oddAdd u v) = oddAdd (oddSmul a u) (oddSmul a v)
    dsimp only [oddSmul, oddAdd]; congr 1 <;> ring
  add_smul a b u := by
    show oddSmul (bidAdd a b) u = oddAdd (oddSmul a u) (oddSmul b u)
    dsimp only [oddSmul, bidAdd, oddAdd]; congr 1 <;> ring
  zero_smul u := by
    show oddSmul bidZero u = oddZero
    dsimp only [oddSmul, bidZero, oddZero]; congr 1 <;> ring

/-- Canonical `A`-module structure on the relative dualizing module `Hom_R(A, R)` via
`(a • φ)(b) = φ(a * b)`. -/
def DualModule (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : Type _ :=
  BidoubleCover R x₁ x₂ x₃ →ₗ[R] R

instance : AddCommGroup (DualModule R x₁ x₂ x₃) :=
  inferInstanceAs (AddCommGroup (BidoubleCover R x₁ x₂ x₃ →ₗ[R] R))

instance : CoeFun (DualModule R x₁ x₂ x₃) (fun _ => BidoubleCover R x₁ x₂ x₃ → R) :=
  ⟨fun φ => φ.toFun⟩

instance : Module (BidoubleCover R x₁ x₂ x₃) (DualModule R x₁ x₂ x₃) where
  smul a φ :=
    { toFun := fun b => φ (a * b)
      map_add' := fun b c => by
        change φ.toFun (a * (b + c)) = φ.toFun (a * b) + φ.toFun (a * c)
        rw [mul_add]; exact φ.map_add' _ _
      map_smul' := fun r b => by
        change φ.toFun (a * (r • b)) = r • φ.toFun (a * b)
        rw [Algebra.mul_smul_comm]; exact φ.map_smul' _ _ }
  one_smul φ := by apply LinearMap.ext; intro b; change φ.toFun (1 * b) = φ.toFun b; rw [one_mul]
  mul_smul a b φ := by
    apply LinearMap.ext; intro c
    change φ.toFun (a * b * c) = φ.toFun (b * (a * c))
    rw [mul_comm a b, mul_assoc]
  smul_zero a := by apply LinearMap.ext; intro b; rfl
  smul_add a φ ψ := by apply LinearMap.ext; intro b; rfl
  add_smul a b φ := by
    apply LinearMap.ext; intro c
    change φ.toFun ((a + b) * c) = φ.toFun (a * c) + φ.toFun (b * c)
    rw [add_mul]; exact φ.map_add' _ _
  zero_smul φ := by
    apply LinearMap.ext; intro b
    change φ.toFun (0 * b) = 0
    rw [zero_mul]
    have h0 : (φ : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R) 0 = 0 := LinearMap.map_zero _
    exact h0

/-- Generators `y₁, y₂, y₃` of `S = CubeCover R x₁ x₂ x₃`. -/
def y₁ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : CubeCover R x₁ x₂ x₃ := mkCube 0 1 0 0 0 0 0 0
def y₂ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : CubeCover R x₁ x₂ x₃ := mkCube 0 0 1 0 0 0 0 0
def y₃ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : CubeCover R x₁ x₂ x₃ := mkCube 0 0 0 1 0 0 0 0

/-- Generators `w₁, w₂, w₃` of the bidouble cover `A = BidoubleCover R x₁ x₂ x₃`. -/
def w₁ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : BidoubleCover R x₁ x₂ x₃ := ⟨0, 1, 0, 0⟩
def w₂ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : BidoubleCover R x₁ x₂ x₃ := ⟨0, 0, 1, 0⟩
def w₃ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R) : BidoubleCover R x₁ x₂ x₃ := ⟨0, 0, 0, 1⟩

/-- The `(ℤ/2ℤ)³`-Galois generators `σ₁, σ₂, σ₃` on `CubeCover R x₁ x₂ x₃`. -/
def σ₁ (z : CubeCover R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  mkCube z.re.re.re (-z.re.re.im) z.re.im.re z.im.re.re
    z.im.im.re (-z.im.re.im) (-z.re.im.im) (-z.im.im.im)

def σ₂ (z : CubeCover R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  mkCube z.re.re.re z.re.re.im (-z.re.im.re) z.im.re.re
    (-z.im.im.re) z.im.re.im (-z.re.im.im) (-z.im.im.im)

def σ₃ (z : CubeCover R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  mkCube z.re.re.re z.re.re.im z.re.im.re (-z.im.re.re)
    (-z.im.im.re) (-z.im.re.im) z.re.im.im (-z.im.im.im)

/-- The central involution `τ = σ₁ ∘ σ₂ ∘ σ₃` multiplying `y₁, y₂, y₃` by `-1`. -/
def τ (z : CubeCover R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  σ₁ (σ₂ (σ₃ z))

/-- The induced `(ℤ/2ℤ)²`-Galois involutions `barσ₁, barσ₂, barσ₃` on `BidoubleCover`. -/
def barσ₁ (a : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨a.a0, a.a1, -a.a2, -a.a3⟩

def barσ₂ (a : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨a.a0, -a.a1, a.a2, -a.a3⟩

def barσ₃ (a : BidoubleCover R x₁ x₂ x₃) : BidoubleCover R x₁ x₂ x₃ :=
  ⟨a.a0, -a.a1, -a.a2, a.a3⟩

/-- The Galois trace `Tr_{A/R}(a) = ∑_{g ∈ (ℤ/2ℤ)²} g(a)` (the `R`-coordinate). -/
def galoisTrace (a : BidoubleCover R x₁ x₂ x₃) : R :=
  (a + barσ₁ a + barσ₂ a + barσ₃ a).a0

/-- Embedding of the bidouble cover `A = S^{⟨τ⟩}` into `S = CubeCover R x₁ x₂ x₃`. -/
def toCube (a : BidoubleCover R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  mkCube a.a0 0 0 0 a.a1 a.a2 a.a3 0

/-- Embedding of the `τ`-anti-invariant module `S⁻` into `S = CubeCover R x₁ x₂ x₃`. -/
def oddToCube (u : OddPart R x₁ x₂ x₃) : CubeCover R x₁ x₂ x₃ :=
  mkCube 0 u.u1 u.u2 u.u3 0 0 0 u.u0

/-- The `σ_k`-actions restricted to `S⁻ = OddPart R x₁ x₂ x₃`. -/
def oddσ₁ (u : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ := ⟨-u.u0, -u.u1, u.u2, u.u3⟩
def oddσ₂ (u : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ := ⟨-u.u0, u.u1, -u.u2, u.u3⟩
def oddσ₃ (u : OddPart R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ := ⟨-u.u0, u.u1, u.u2, -u.u3⟩

end AlgebraicStructures

/-- Catanese's bidouble cover pushforward of the canonical bundle (`mo-267415`).

For a local `(ℤ/2ℤ)²`-Galois bidouble cover `f : Y → X` (char `≠ 2`) with branch equations
`x₁, x₂, x₃ ∈ R`, adjoining square roots `y₁² = x₁, y₂² = x₂, y₃² = x₃` defines a
`(ℤ/2ℤ)³`-Galois cover `Z = Spec S` with involutions `σ₁, σ₂, σ₃` satisfying
`σᵢ(yᵢ) = -yᵢ`, `σₖ(yᵢ) = yᵢ` (`k ≠ i`), and central involution `τ = σ₁σ₂σ₃`.

1. **Cover & Quotient Structure**: `σ₁, σ₂, σ₃` are commuting `R`-algebra automorphisms of
   `S` with `yᵢ² = xᵢ`; `toCube : A → S` is an injective `R`-algebra homomorphism identifying
   `A = S^{⟨τ⟩}` (when `2 ∈ Rˣ`) with the `τ = +1` eigenspace, generated by
   `w₁ = y₂y₃, w₂ = y₃y₁, w₃ = y₁y₂` satisfying Catanese's relations
   `w₁² = x₂x₃, w₂² = x₃x₁, w₃² = x₁x₂, w₁w₂ = x₃w₃, w₂w₃ = x₁w₁, w₃w₁ = x₂w₂`,
   while `oddToCube : S⁻ → S` identifies `S⁻ = R·y₁y₂y₃ ⊕ R·y₁ ⊕ R·y₂ ⊕ R·y₃` with the
   `τ = -1` eigenspace and satisfies `oddToCube (a • u) = toCube a * oddToCube u`.
2. **Canonical `A`-Module Isomorphism (`f_* ω_{Y/X} ≅ S⁻`)**: There is an `A`-linear
   isomorphism `Φ : OddPart R x₁ x₂ x₃ ≃ₗ[A] DualModule R x₁ x₂ x₃` given by
   `Φ(u)(a) = coeff123 (oddToCube u * toCube a)`, mapping the basis
   `{y₁y₂y₃, y₁, y₂, y₃}` of `S⁻` bijectively onto the dual basis `{1*, w₁*, w₂*, w₃*}`
   of `Hom_R(A, R)`.
3. **Twisted Galois Equivariance & Characters**: Because every `σₖ` negates the ramification
   factor `y₁y₂y₃`, `Φ` satisfies `Φ(oddσₖ u)(barσₖ a) = -Φ(u)(a)`. Equivalently, under the
   twisted Galois action `ρₖ(u) = -oddσₖ(u)` (representing `σₖ` acting on `u / (y₁y₂y₃)`),
   `Φ` is `(ℤ/2ℤ)²`-equivariant: `y₁y₂y₃` spans the trivial-character summand (`ω_X`), while
   each `yᵢ` spans the `χᵢ`-eigenspace (`ρᵢ(yᵢ) = yᵢ`, `ρₖ(yᵢ) = -yᵢ` for `k ≠ i`, matching
   `ω_X(Lᵢ)`).
4. **Trace / Inverse Different Formula**: Whenever `2, x₁, x₂, x₃` are invertible in `R`,
   every `u ∈ S⁻` corresponds uniquely to the fractional inverse-different element
   `α_u = u / (4 y₁y₂y₃) ∈ A` satisfying `toCube α_u * (4 • (y₁ * y₂ * y₃)) = oddToCube u`
   and `Tr_{A/R}(α_u * a) = Φ(u)(a)` for all `a ∈ A`. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (x₁ x₂ x₃ : R),
      -- 1. Generators yᵢ² = xᵢ and commuting (ℤ/2ℤ)³-Galois involutions on S
      (y₁ R x₁ x₂ x₃ * y₁ R x₁ x₂ x₃ = algebraMap R _ x₁ ∧
       y₂ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ = algebraMap R _ x₂ ∧
       y₃ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ = algebraMap R _ x₃ ∧
       (∃ e₁ e₂ e₃ : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃,
         (∀ z, e₁ z = σ₁ z) ∧ (∀ z, e₂ z = σ₂ z) ∧ (∀ z, e₃ z = σ₃ z) ∧
         e₁ (y₁ R x₁ x₂ x₃) = -y₁ R x₁ x₂ x₃ ∧
         e₁ (y₂ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ ∧
         e₁ (y₃ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ ∧
         e₂ (y₁ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ ∧
         e₂ (y₂ R x₁ x₂ x₃) = -y₂ R x₁ x₂ x₃ ∧
         e₂ (y₃ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ ∧
         e₃ (y₁ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ ∧
         e₃ (y₂ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ ∧
         e₃ (y₃ R x₁ x₂ x₃) = -y₃ R x₁ x₂ x₃)) ∧
      -- 2. Quotient A = S^{⟨τ⟩}, Catanese bidouble relations, and S = S⁺ ⊕ S⁻
      (Function.Injective (toCube (R := R) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)) ∧
       (∀ a b : BidoubleCover R x₁ x₂ x₃, toCube (a * b) = toCube a * toCube b) ∧
       toCube (w₁ R x₁ x₂ x₃) = y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ ∧
       toCube (w₂ R x₁ x₂ x₃) = y₃ R x₁ x₂ x₃ * y₁ R x₁ x₂ x₃ ∧
       toCube (w₃ R x₁ x₂ x₃) = y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ ∧
       w₁ R x₁ x₂ x₃ * w₁ R x₁ x₂ x₃ = algebraMap R _ (x₂ * x₃) ∧
       w₂ R x₁ x₂ x₃ * w₂ R x₁ x₂ x₃ = algebraMap R _ (x₃ * x₁) ∧
       w₃ R x₁ x₂ x₃ * w₃ R x₁ x₂ x₃ = algebraMap R _ (x₁ * x₂) ∧
       w₁ R x₁ x₂ x₃ * w₂ R x₁ x₂ x₃ = x₃ • w₃ R x₁ x₂ x₃ ∧
       w₂ R x₁ x₂ x₃ * w₃ R x₁ x₂ x₃ = x₁ • w₁ R x₁ x₂ x₃ ∧
       w₃ R x₁ x₂ x₃ * w₁ R x₁ x₂ x₃ = x₂ • w₂ R x₁ x₂ x₃ ∧
       (∀ a : BidoubleCover R x₁ x₂ x₃, ∀ u : OddPart R x₁ x₂ x₃,
         oddToCube (a • u) = toCube a * oddToCube u) ∧
       (IsUnit (2 : R) →
         (∀ z : CubeCover R x₁ x₂ x₃, τ z = z ↔ ∃ a, toCube a = z) ∧
         (∀ z : CubeCover R x₁ x₂ x₃, τ z = -z ↔ ∃ u, oddToCube u = z))) ∧
      -- 3 & 4. Canonical A-linear isomorphism S⁻ ≃ₗ[A] Hom_R(A, R) with dual basis & twisted Galois equivariance
      (∃ Φ : OddPart R x₁ x₂ x₃ ≃ₗ[BidoubleCover R x₁ x₂ x₃] DualModule R x₁ x₂ x₃,
        (∀ u a, Φ u a = coeff123 (oddToCube u * toCube a)) ∧
        (Φ ⟨1, 0, 0, 0⟩ 1 = 1 ∧ Φ ⟨1, 0, 0, 0⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨1, 0, 0, 0⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨1, 0, 0, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 1, 0, 0⟩ 1 = 0 ∧ Φ ⟨0, 1, 0, 0⟩ (w₁ R x₁ x₂ x₃) = 1 ∧
         Φ ⟨0, 1, 0, 0⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨0, 1, 0, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 0, 1, 0⟩ 1 = 0 ∧ Φ ⟨0, 0, 1, 0⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨0, 0, 1, 0⟩ (w₂ R x₁ x₂ x₃) = 1 ∧ Φ ⟨0, 0, 1, 0⟩ (w₃ R x₁ x₂ x₃) = 0) ∧
        (Φ ⟨0, 0, 0, 1⟩ 1 = 0 ∧ Φ ⟨0, 0, 0, 1⟩ (w₁ R x₁ x₂ x₃) = 0 ∧
         Φ ⟨0, 0, 0, 1⟩ (w₂ R x₁ x₂ x₃) = 0 ∧ Φ ⟨0, 0, 0, 1⟩ (w₃ R x₁ x₂ x₃) = 1) ∧
        (∀ u a, Φ (-oddσ₁ u) a = Φ u (barσ₁ a)) ∧
        (∀ u a, Φ (-oddσ₂ u) a = Φ u (barσ₂ a)) ∧
        (∀ u a, Φ (-oddσ₃ u) a = Φ u (barσ₃ a)) ∧
        (-oddσ₁ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ ∧
         -oddσ₂ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ ∧
         -oddσ₃ (⟨1, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩) ∧
        (-oddσ₁ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 1, 0, 0⟩ ∧
         -oddσ₂ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 1, 0, 0⟩ ∧
         -oddσ₃ (⟨0, 1, 0, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 1, 0, 0⟩) ∧
        (-oddσ₁ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 1, 0⟩ ∧
         -oddσ₂ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 0, 1, 0⟩ ∧
         -oddσ₃ (⟨0, 0, 1, 0⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 1, 0⟩) ∧
        (-oddσ₁ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 0, 1⟩ ∧
         -oddσ₂ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = -⟨0, 0, 0, 1⟩ ∧
         -oddσ₃ (⟨0, 0, 0, 1⟩ : OddPart R x₁ x₂ x₃) = ⟨0, 0, 0, 1⟩) ∧
        -- 5. Trace / Inverse Different identification: α_u = u / (4 y₁ y₂ y₃)
        (IsUnit (2 : R) → IsUnit x₁ → IsUnit x₂ → IsUnit x₃ →
          ∀ u : OddPart R x₁ x₂ x₃,
            ∃! α : BidoubleCover R x₁ x₂ x₃,
              toCube α * ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
                oddToCube u ∧
              ∀ a : BidoubleCover R x₁ x₂ x₃, galoisTrace (α * a) = Φ u a)) := by
  sorry

end OMA.S_mo_267415

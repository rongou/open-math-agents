import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Harrison Cohomology Cannot Be Expressed as Ext in the Category of Modules

Formalization of MathOverflow 478633 (*Can Harrison cohomology be written using Ext?*):
following Michael Barr's classical obstruction, for a commutative algebra `A` over a field `k`,
the `k`-linear dual `A* = Hom_k(A, k)` is an injective `A`-module, so `Ext^{n+1}_A(X, A*) = 0`
for every `A`-module `X` and every `n >= 0`. Nevertheless, Harrison cohomology does not vanish
on `A*`:
1. For any commutative ring `A`, any `A`-module `X` with a projective resolution `P`, any
   injective `A`-module `I`, and any `n : Nat`, `Ext^{n+1}_A(X, I)` is trivial.
2. For any field `k` and the dual numbers `A = k[x]/(x^2)`, `A*` is an injective `A`-module,
   yet `Harr^2(A, A*) != 0`; hence no `A`-module `X` (with any projective resolution) admits
   a bijection `Harr^2(A, A*) ≃ Ext^2_A(X, A*)`.
3. For any field `k` and `B = k[x, y]/(x^2, xy, y^2)`, `B*` is an injective `B`-module, yet
   `Harr^3(B, B*) != 0`; hence no `B`-module `X` (with any projective resolution) admits a
   bijection `Harr^3(B, B*) ≃ Ext^3_B(X, B*)`.
4. In positive contrast:
   - In degree 1, evaluation at `eps` embeds `Harr^1(k[x]/(x^2), M)` into `M` with exact image
     `{m : M | eps . m + eps . m = 0}` (identifying `Harr^1` with `Hom_A(Omega^1_{A/k}, M)`).
   - For the smooth 2-dimensional etale algebra `k x k`, `Harr^2(k x k, M) = 0` for every
     `(k x k)`-module `M`.
-/

namespace OMA.S_mo_478633

section HomologicalAlgebra

/-- An `A`-module `I` is injective if every `A`-linear map along an injective `A`-linear map
`N1 -> N2` extends to `N2`. -/
def IsInjectiveMod (A : Type) [CommRing A] (I : Type) [AddCommGroup I] [Module A I] : Prop :=
  ∀ (N₁ N₂ : Type) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
    (ι : N₁ →ₗ[A] N₂), Function.Injective ι →
    ∀ (f : N₁ →ₗ[A] I), ∃ g : N₂ →ₗ[A] I, g.comp ι = f

/-- An `A`-module `P` is projective if every `A`-linear map into a quotient lifts. -/
def IsProjectiveMod (A : Type) [CommRing A] (P : Type) [AddCommGroup P] [Module A P] : Prop :=
  ∀ (M₁ M₂ : Type) [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (p : M₁ →ₗ[A] M₂), Function.Surjective p →
    ∀ (f : P →ₗ[A] M₂), ∃ g : P →ₗ[A] M₁, p.comp g = f

/-- A projective resolution `... -> P_2 -> P_1 -> P_0 -> X -> 0` of an `A`-module `X`. -/
structure ProjResolution (A : Type) [CommRing A] (X : Type) [AddCommGroup X] [Module A X] where
  obj : ℕ → Type
  instAdd : ∀ n, AddCommGroup (obj n)
  instMod : ∀ n, @Module A (obj n) _ (instAdd n).toAddCommMonoid
  proj : ∀ n, @IsProjectiveMod A _ (obj n) (instAdd n) (instMod n)
  d : ∀ n, @LinearMap A A _ _ (RingHom.id A) (obj (n + 1)) (obj n)
        (instAdd (n + 1)).toAddCommMonoid (instAdd n).toAddCommMonoid
        (instMod (n + 1)) (instMod n)
  aug : @LinearMap A A _ _ (RingHom.id A) (obj 0) X
        (instAdd 0).toAddCommMonoid _ (instMod 0) _
  aug_surj : Function.Surjective aug
  exact_zero : ∀ x : obj 0, aug x = 0 ↔ ∃ y : obj 1, d 0 y = x
  exact_succ : ∀ n (x : obj (n + 1)), d n x = 0 ↔ ∃ y : obj (n + 2), d (n + 1) y = x

/-- An `(n + 1)`-cocycle in `Hom_A(P_bullet, M)` for a projective resolution `P`. -/
def ExtCocycle {A X M : Type} [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup M] [Module A M] (P : ProjResolution A X) (n : ℕ) : Type :=
  { φ : @LinearMap A A _ _ (RingHom.id A) (P.obj (n + 1)) M
          (P.instAdd (n + 1)).toAddCommMonoid _ (P.instMod (n + 1)) _ //
    ∀ x : P.obj (n + 2), φ (P.d (n + 1) x) = 0 }

/-- Two `(n + 1)`-cocycles are cohomologous if their difference is a coboundary `psi o d_n`. -/
def ExtCoboundaryRel {A X M : Type} [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup M] [Module A M] (P : ProjResolution A X) (n : ℕ)
    (φ₁ φ₂ : ExtCocycle P (M := M) n) : Prop :=
  ∃ ψ : @LinearMap A A _ _ (RingHom.id A) (P.obj n) M
          (P.instAdd n).toAddCommMonoid _ (P.instMod n) _,
    ∀ x : P.obj (n + 1), φ₁.val x - φ₂.val x = ψ (P.d n x)

/-- The `(n + 1)`-st Ext group `Ext^{n+1}_A(X, M)` computed from a projective resolution `P`. -/
def ExtCohomology {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
    (P : ProjResolution A X) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) : Type :=
  Quot (ExtCoboundaryRel P (M := M) n)

/-- The zero cohomology class in `Ext^{n+1}_A(X, M)`. -/
def extZero {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
    (P : ProjResolution A X) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :
    ExtCohomology P M n :=
  letI := P.instAdd (n + 1)
  letI := P.instMod (n + 1)
  Quot.mk _ ⟨(0 : P.obj (n + 1) →ₗ[A] M), fun _ => rfl⟩

end HomologicalAlgebra

section HarrisonCohomology

/-- Degree-1 Hochschild/Harrison coboundary `(d^1 f)(a, b) = a . f(b) - f(a b) + b . f(a)`. -/
def harrD1 {k A M : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] (f : A →ₗ[k] M) (a b : A) : M :=
  a • f b - f (a * b) + b • f a

/-- First Harrison cohomology `Harr^1(A, M)`: `k`-derivations `A -> M` (since `d^0 = 0`
on symmetric `A`-modules). -/
def Harr1 (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Type :=
  { f : A →ₗ[k] M // ∀ a b : A, harrD1 f a b = 0 }

/-- Harrison 2-cochains: `k`-bilinear maps `A x A -> M` vanishing on `(1, 1)`-shuffles,
i.e. symmetric bilinear maps `f(a, b) - f(b, a) = 0`. -/
structure HarrCochain2 (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] where
  toFun : A →ₗ[k] (A →ₗ[k] M)
  shuffle11 : ∀ a b : A, toFun a b - toFun b a = 0

/-- Degree-2 Hochschild/Harrison coboundary
`(d^2 f)(a, b, c) = a . f(b, c) - f(a b, c) + f(a, b c) - c . f(a, b)`. -/
def harrD2 {k A M : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] (f : HarrCochain2 k A M) (a b c : A) : M :=
  a • f.toFun b c - f.toFun (a * b) c + f.toFun a (b * c) - c • f.toFun a b

/-- Harrison 2-cocycles. -/
def Harr2Cocycle (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Type :=
  { f : HarrCochain2 k A M // ∀ a b c : A, harrD2 f a b c = 0 }

/-- Cohomologous Harrison 2-cocycles differ by `d^1 h` for a `k`-linear map `h : A -> M`. -/
def Harr2Cohomologous (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] (f g : Harr2Cocycle k A M) : Prop :=
  ∃ h : A →ₗ[k] M, ∀ a b : A, f.val.toFun a b - g.val.toFun a b = harrD1 h a b

/-- Second Harrison cohomology `Harr^2(A, M)`. -/
def Harr2 (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Type :=
  Quot (Harr2Cohomologous k A M)

/-- The zero cohomology class in `Harr^2(A, M)`. -/
def harr2Zero (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Harr2 k A M :=
  Quot.mk _ ⟨⟨0, fun _ _ => sub_self 0⟩, fun _ _ _ => by simp [harrD2]⟩

/-- Harrison 3-cochains: `k`-trilinear maps `A x A x A -> M` vanishing on `(1, 2)`-shuffles
and `(2, 1)`-shuffles. -/
structure HarrCochain3 (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] where
  toFun : A →ₗ[k] (A →ₗ[k] (A →ₗ[k] M))
  shuffle12 : ∀ a b c : A, toFun a b c - toFun b a c + toFun b c a = 0
  shuffle21 : ∀ a b c : A, toFun a b c - toFun a c b + toFun c a b = 0

/-- Degree-3 Hochschild/Harrison coboundary
`(d^3 f)(a, b, c, e) = a . f(b, c, e) - f(a b, c, e) + f(a, b c, e) - f(a, b, c e) + e . f(a, b, c)`. -/
def harrD3 {k A M : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] (f : HarrCochain3 k A M) (a b c e : A) : M :=
  a • f.toFun b c e - f.toFun (a * b) c e + f.toFun a (b * c) e -
    f.toFun a b (c * e) + e • f.toFun a b c

/-- Harrison 3-cocycles. -/
def Harr3Cocycle (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Type :=
  { f : HarrCochain3 k A M // ∀ a b c e : A, harrD3 f a b c e = 0 }

/-- Cohomologous Harrison 3-cocycles differ by `d^2 h` for a Harrison 2-cochain `h`. -/
def Harr3Cohomologous (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] (f g : Harr3Cocycle k A M) : Prop :=
  ∃ h : HarrCochain2 k A M, ∀ a b c : A, f.val.toFun a b c - g.val.toFun a b c = harrD2 h a b c

/-- Third Harrison cohomology `Harr^3(A, M)`. -/
def Harr3 (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Type :=
  Quot (Harr3Cohomologous k A M)

/-- The zero cohomology class in `Harr^3(A, M)`. -/
def harr3Zero (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] : Harr3 k A M :=
  Quot.mk _ ⟨⟨0, fun _ _ _ => by simp, fun _ _ _ => by simp⟩, fun _ _ _ _ => by simp [harrD3]⟩

end HarrisonCohomology

section ConcreteAlgebras

/-- The `k`-linear dual `A* = Hom_k(A, k)` equipped with its canonical `A`-module structure
`(a . phi)(b) = phi(a * b)`. -/
structure AlgDual (k A : Type) [CommRing k] [CommRing A] [Algebra k A] where
  toLinearMap : Module.Dual k A

instance instAddCommGroupAlgDual (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    AddCommGroup (AlgDual k A) where
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  add_assoc f g h := by
    rcases f with ⟨f⟩; rcases g with ⟨g⟩; rcases h with ⟨h⟩
    change AlgDual.mk ((f + g) + h) = AlgDual.mk (f + (g + h))
    rw [add_assoc]
  zero := ⟨0⟩
  zero_add f := by
    rcases f with ⟨f⟩
    change AlgDual.mk (0 + f) = AlgDual.mk f
    rw [zero_add]
  add_zero f := by
    rcases f with ⟨f⟩
    change AlgDual.mk (f + 0) = AlgDual.mk f
    rw [add_zero]
  nsmul n f := ⟨n • f.toLinearMap⟩
  nsmul_zero f := by
    rcases f with ⟨f⟩
    change AlgDual.mk (0 • f) = AlgDual.mk 0
    rw [zero_nsmul]
  nsmul_succ n f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((n + 1) • f) = AlgDual.mk (n • f + f)
    rw [succ_nsmul]
  neg f := ⟨-f.toLinearMap⟩
  zsmul n f := ⟨n • f.toLinearMap⟩
  zsmul_zero' f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((0 : ℤ) • f) = AlgDual.mk 0
    rw [zero_zsmul]
  zsmul_succ' n f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((n.succ : ℤ) • f) = AlgDual.mk ((n : ℤ) • f + f)
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := by
    rcases f with ⟨f⟩
    change AlgDual.mk (Int.negSucc n • f) = AlgDual.mk (-((n.succ : ℤ) • f))
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := by
    rcases f with ⟨f⟩
    change AlgDual.mk (-f + f) = AlgDual.mk 0
    rw [neg_add_cancel]
  add_comm f g := by
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    change AlgDual.mk (f + g) = AlgDual.mk (g + f)
    rw [add_comm]

instance instModuleKAlgDual (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    Module k (AlgDual k A) where
  smul c f := ⟨c • f.toLinearMap⟩
  one_smul f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((1 : k) • f) = AlgDual.mk f
    rw [one_smul]
  mul_smul c d f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((c * d) • f) = AlgDual.mk (c • (d • f))
    rw [mul_smul]
  smul_zero c := by
    change AlgDual.mk (c • (0 : Module.Dual k A)) = AlgDual.mk 0
    rw [smul_zero]
  smul_add c f g := by
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    change AlgDual.mk (c • (f + g)) = AlgDual.mk (c • f + c • g)
    rw [smul_add]
  add_smul c d f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((c + d) • f) = AlgDual.mk (c • f + d • f)
    rw [add_smul]
  zero_smul f := by
    rcases f with ⟨f⟩
    change AlgDual.mk ((0 : k) • f) = AlgDual.mk 0
    rw [zero_smul]

instance instModuleAAlgDual (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    Module A (AlgDual k A) where
  smul a f := ⟨{
    toFun := fun b => f.toLinearMap (a * b)
    map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
    map_smul' := fun c b => by
      simp only [RingHom.id_apply, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  }⟩
  one_smul f := by
    rcases f with ⟨f⟩
    show AlgDual.mk _ = AlgDual.mk f
    congr 1; ext b; simp
  mul_smul a₁ a₂ f := by
    rcases f with ⟨f⟩
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext b; exact congrArg f (by rw [mul_comm a₁ a₂, mul_assoc])
  smul_zero a := by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1
  smul_add a f g := by
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    show AlgDual.mk _ = AlgDual.mk _
    congr 1
  add_smul a₁ a₂ f := by
    rcases f with ⟨f⟩
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext b; exact (congrArg f (add_mul a₁ a₂ b)).trans (map_add f (a₁ * b) (a₂ * b))
  zero_smul f := by
    rcases f with ⟨f⟩
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext b; simp

/-- The dual numbers `k[x]/(x^2)` with basis `{1, eps}` and `eps^2 = 0`. -/
structure DualNumbers (k : Type) where
  c0 : k
  c1 : k

/-- The nilpotent generator `eps = x mod (x^2)` of `DualNumbers k`. -/
def DualNumbers.eps (k : Type) [Zero k] [One k] : DualNumbers k := ⟨0, 1⟩

instance instCommRingDualNumbers (k : Type) [CommRing k] : CommRing (DualNumbers k) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
  add_assoc a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    change DualNumbers.mk ((a0 + b0) + c0) ((a1 + b1) + c1) =
      DualNumbers.mk (a0 + (b0 + c0)) (a1 + (b1 + c1))
    rw [add_assoc, add_assoc]
  zero := ⟨0, 0⟩
  zero_add a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (0 + a0) (0 + a1) = DualNumbers.mk a0 a1
    rw [zero_add, zero_add]
  add_zero a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (a0 + 0) (a1 + 0) = DualNumbers.mk a0 a1
    rw [add_zero, add_zero]
  nsmul n a := ⟨n • a.c0, n • a.c1⟩
  nsmul_zero a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (0 • a0) (0 • a1) = DualNumbers.mk 0 0
    rw [zero_nsmul, zero_nsmul]
  nsmul_succ n a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk ((n + 1) • a0) ((n + 1) • a1) =
      DualNumbers.mk (n • a0 + a0) (n • a1 + a1)
    rw [succ_nsmul, succ_nsmul]
  neg a := ⟨-a.c0, -a.c1⟩
  zsmul n a := ⟨n • a.c0, n • a.c1⟩
  zsmul_zero' a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk ((0 : ℤ) • a0) ((0 : ℤ) • a1) = DualNumbers.mk 0 0
    rw [zero_zsmul, zero_zsmul]
  zsmul_succ' n a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk ((n.succ : ℤ) • a0) ((n.succ : ℤ) • a1) =
      DualNumbers.mk ((n : ℤ) • a0 + a0) ((n : ℤ) • a1 + a1)
    rw [Nat.cast_succ, add_zsmul, one_zsmul, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (Int.negSucc n • a0) (Int.negSucc n • a1) =
      DualNumbers.mk (-((n.succ : ℤ) • a0)) (-((n.succ : ℤ) • a1))
    rw [negSucc_zsmul, negSucc_zsmul, natCast_zsmul, natCast_zsmul]
  neg_add_cancel a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (-a0 + a0) (-a1 + a1) = DualNumbers.mk 0 0
    rw [neg_add_cancel, neg_add_cancel]
  add_comm a b := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    change DualNumbers.mk (a0 + b0) (a1 + b1) = DualNumbers.mk (b0 + a0) (b1 + a1)
    rw [add_comm a0 b0, add_comm a1 b1]
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0⟩
  left_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    change DualNumbers.mk (a0 * (b0 + c0)) (a0 * (b1 + c1) + a1 * (b0 + c0)) =
      DualNumbers.mk (a0 * b0 + a0 * c0) ((a0 * b1 + a1 * b0) + (a0 * c1 + a1 * c0))
    congr 1
    · exact mul_add _ _ _
    · rw [mul_add, mul_add]; ac_rfl
  right_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    change DualNumbers.mk ((a0 + b0) * c0) ((a0 + b0) * c1 + (a1 + b1) * c0) =
      DualNumbers.mk (a0 * c0 + b0 * c0) ((a0 * c1 + a1 * c0) + (b0 * c1 + b1 * c0))
    congr 1
    · exact add_mul _ _ _
    · rw [add_mul, add_mul]; ac_rfl
  zero_mul a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (0 * a0) (0 * a1 + 0 * a0) = DualNumbers.mk 0 0
    simp
  mul_zero a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (a0 * 0) (a0 * 0 + a1 * 0) = DualNumbers.mk 0 0
    simp
  mul_assoc a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    change DualNumbers.mk ((a0 * b0) * c0) ((a0 * b0) * c1 + (a0 * b1 + a1 * b0) * c0) =
      DualNumbers.mk (a0 * (b0 * c0)) (a0 * (b0 * c1 + b1 * c0) + a1 * (b0 * c0))
    congr 1
    · exact mul_assoc _ _ _
    · rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]; ac_rfl
  one := ⟨1, 0⟩
  one_mul a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (1 * a0) (1 * a1 + 0 * a0) = DualNumbers.mk a0 a1
    simp
  mul_one a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (a0 * 1) (a0 * 0 + a1 * 1) = DualNumbers.mk a0 a1
    simp
  mul_comm a b := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    change DualNumbers.mk (a0 * b0) (a0 * b1 + a1 * b0) =
      DualNumbers.mk (b0 * a0) (b0 * a1 + b1 * a0)
    congr 1
    · exact mul_comm _ _
    · rw [mul_comm a0 b1, mul_comm a1 b0, add_comm]

instance instAlgebraDualNumbers (k : Type) [CommRing k] : Algebra k (DualNumbers k) where
  smul c a := ⟨c * a.c0, c * a.c1⟩
  algebraMap := {
    toFun := fun c => ⟨c, 0⟩
    map_one' := rfl
    map_mul' := fun c d => by
      change DualNumbers.mk (c * d) 0 = DualNumbers.mk (c * d) (c * 0 + 0 * d)
      simp
    map_zero' := rfl
    map_add' := fun c d => by
      change DualNumbers.mk (c + d) 0 = DualNumbers.mk (c + d) (0 + 0)
      simp
  }
  commutes' c a := mul_comm _ _
  smul_def' c a := by
    rcases a with ⟨a0, a1⟩
    change DualNumbers.mk (c * a0) (c * a1) = DualNumbers.mk (c * a0) (c * a1 + 0 * a0)
    simp

/-- The 3-dimensional commutative local algebra `k[x, y]/(x^2, xy, y^2)`. -/
structure TruncTwoVar (k : Type) where
  c0 : k
  c1 : k
  c2 : k

instance instCommRingTruncTwoVar (k : Type) [CommRing k] : CommRing (TruncTwoVar k) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  add_assoc a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    change TruncTwoVar.mk ((a0 + b0) + c0) ((a1 + b1) + c1) ((a2 + b2) + c2) =
      TruncTwoVar.mk (a0 + (b0 + c0)) (a1 + (b1 + c1)) (a2 + (b2 + c2))
    rw [add_assoc, add_assoc, add_assoc]
  zero := ⟨0, 0, 0⟩
  zero_add a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (0 + a0) (0 + a1) (0 + a2) = TruncTwoVar.mk a0 a1 a2
    rw [zero_add, zero_add, zero_add]
  add_zero a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (a0 + 0) (a1 + 0) (a2 + 0) = TruncTwoVar.mk a0 a1 a2
    rw [add_zero, add_zero, add_zero]
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  nsmul_zero a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (0 • a0) (0 • a1) (0 • a2) = TruncTwoVar.mk 0 0 0
    rw [zero_nsmul, zero_nsmul, zero_nsmul]
  nsmul_succ n a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk ((n + 1) • a0) ((n + 1) • a1) ((n + 1) • a2) =
      TruncTwoVar.mk (n • a0 + a0) (n • a1 + a1) (n • a2 + a2)
    rw [succ_nsmul, succ_nsmul, succ_nsmul]
  neg a := ⟨-a.c0, -a.c1, -a.c2⟩
  zsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  zsmul_zero' a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk ((0 : ℤ) • a0) ((0 : ℤ) • a1) ((0 : ℤ) • a2) = TruncTwoVar.mk 0 0 0
    rw [zero_zsmul, zero_zsmul, zero_zsmul]
  zsmul_succ' n a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk ((n.succ : ℤ) • a0) ((n.succ : ℤ) • a1) ((n.succ : ℤ) • a2) =
      TruncTwoVar.mk ((n : ℤ) • a0 + a0) ((n : ℤ) • a1 + a1) ((n : ℤ) • a2 + a2)
    rw [Nat.cast_succ, add_zsmul, one_zsmul, add_zsmul, one_zsmul, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (Int.negSucc n • a0) (Int.negSucc n • a1) (Int.negSucc n • a2) =
      TruncTwoVar.mk (-((n.succ : ℤ) • a0)) (-((n.succ : ℤ) • a1)) (-((n.succ : ℤ) • a2))
    rw [negSucc_zsmul, negSucc_zsmul, negSucc_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul]
  neg_add_cancel a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (-a0 + a0) (-a1 + a1) (-a2 + a2) = TruncTwoVar.mk 0 0 0
    rw [neg_add_cancel, neg_add_cancel, neg_add_cancel]
  add_comm a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    change TruncTwoVar.mk (a0 + b0) (a1 + b1) (a2 + b2) =
      TruncTwoVar.mk (b0 + a0) (b1 + a1) (b2 + a2)
    rw [add_comm a0 b0, add_comm a1 b1, add_comm a2 b2]
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c2 * b.c0⟩
  left_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    change TruncTwoVar.mk (a0 * (b0 + c0)) (a0 * (b1 + c1) + a1 * (b0 + c0))
        (a0 * (b2 + c2) + a2 * (b0 + c0)) =
      TruncTwoVar.mk (a0 * b0 + a0 * c0)
        ((a0 * b1 + a1 * b0) + (a0 * c1 + a1 * c0))
        ((a0 * b2 + a2 * b0) + (a0 * c2 + a2 * c0))
    congr 1
    · exact mul_add _ _ _
    · rw [mul_add, mul_add]; ac_rfl
    · rw [mul_add, mul_add]; ac_rfl
  right_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    change TruncTwoVar.mk ((a0 + b0) * c0) ((a0 + b0) * c1 + (a1 + b1) * c0)
        ((a0 + b0) * c2 + (a2 + b2) * c0) =
      TruncTwoVar.mk (a0 * c0 + b0 * c0)
        ((a0 * c1 + a1 * c0) + (b0 * c1 + b1 * c0))
        ((a0 * c2 + a2 * c0) + (b0 * c2 + b2 * c0))
    congr 1
    · exact add_mul _ _ _
    · rw [add_mul, add_mul]; ac_rfl
    · rw [add_mul, add_mul]; ac_rfl
  zero_mul a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (0 * a0) (0 * a1 + 0 * a0) (0 * a2 + 0 * a0) = TruncTwoVar.mk 0 0 0
    simp
  mul_zero a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (a0 * 0) (a0 * 0 + a1 * 0) (a0 * 0 + a2 * 0) = TruncTwoVar.mk 0 0 0
    simp
  mul_assoc a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    change TruncTwoVar.mk ((a0 * b0) * c0)
        ((a0 * b0) * c1 + (a0 * b1 + a1 * b0) * c0)
        ((a0 * b0) * c2 + (a0 * b2 + a2 * b0) * c0) =
      TruncTwoVar.mk (a0 * (b0 * c0))
        (a0 * (b0 * c1 + b1 * c0) + a1 * (b0 * c0))
        (a0 * (b0 * c2 + b2 * c0) + a2 * (b0 * c0))
    congr 1
    · exact mul_assoc _ _ _
    · rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]; ac_rfl
    · rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]; ac_rfl
  one := ⟨1, 0, 0⟩
  one_mul a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (1 * a0) (1 * a1 + 0 * a0) (1 * a2 + 0 * a0) = TruncTwoVar.mk a0 a1 a2
    simp
  mul_one a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (a0 * 1) (a0 * 0 + a1 * 1) (a0 * 0 + a2 * 1) = TruncTwoVar.mk a0 a1 a2
    simp
  mul_comm a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    change TruncTwoVar.mk (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a2 * b0) =
      TruncTwoVar.mk (b0 * a0) (b0 * a1 + b1 * a0) (b0 * a2 + b2 * a0)
    congr 1
    · exact mul_comm _ _
    · rw [mul_comm a0 b1, mul_comm a1 b0, add_comm]
    · rw [mul_comm a0 b2, mul_comm a2 b0, add_comm]

instance instAlgebraTruncTwoVar (k : Type) [CommRing k] : Algebra k (TruncTwoVar k) where
  smul c a := ⟨c * a.c0, c * a.c1, c * a.c2⟩
  algebraMap := {
    toFun := fun c => ⟨c, 0, 0⟩
    map_one' := rfl
    map_mul' := fun c d => by
      change TruncTwoVar.mk (c * d) 0 0 =
        TruncTwoVar.mk (c * d) (c * 0 + 0 * d) (c * 0 + 0 * d)
      simp
    map_zero' := rfl
    map_add' := fun c d => by
      change TruncTwoVar.mk (c + d) 0 0 = TruncTwoVar.mk (c + d) (0 + 0) (0 + 0)
      simp
  }
  commutes' c a := mul_comm _ _
  smul_def' c a := by
    rcases a with ⟨a0, a1, a2⟩
    change TruncTwoVar.mk (c * a0) (c * a1) (c * a2) =
      TruncTwoVar.mk (c * a0) (c * a1 + 0 * a0) (c * a2 + 0 * a0)
    simp

/-- Canonical evaluation map `Harr^1(k[x]/(x^2), M) -> M` sending a `k`-derivation `f`
to `f(eps)`. -/
def harr1EvalEps (k M : Type) [CommRing k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] (f : Harr1 k (DualNumbers k) M) : M :=
  f.val (DualNumbers.eps k)

end ConcreteAlgebras

/-- Main theorem for MO-478633 (*Can Harrison cohomology be written using Ext?*):
1. `Ext^{n+1}_A(X, I) = 0` for every commutative ring `A`, every `A`-module `X` with a
   projective resolution `P`, every injective `A`-module `I`, and every `n : Nat`.
2. Over any field `k`, for `A = k[x]/(x^2)`, `A*` is an injective `A`-module, yet
   `Harr^2(A, A*) != 0`; thus no `A`-module `X` with a projective resolution admits a
   bijection `Harr^2(A, A*) ≃ Ext^2_A(X, A*)`.
3. Over any field `k`, for `B = k[x, y]/(x^2, xy, y^2)`, `B*` is an injective `B`-module, yet
   `Harr^3(B, B*) != 0`; thus no `B`-module `X` with a projective resolution admits a
   bijection `Harr^3(B, B*) ≃ Ext^3_B(X, B*)`.
4. Positive contrasts:
   - In degree 1, `harr1EvalEps` is injective with exact image `{m : M | eps . m + eps . m = 0}`.
   - For the smooth 2-dimensional etale algebra `k x k`, `Harr^2(k x k, M) = 0` for every
     `(k x k)`-module `M`. -/
theorem main :
    (∀ (A X I : Type) [CommRing A] [AddCommGroup X] [Module A X]
        [AddCommGroup I] [Module A I] (P : ProjResolution A X),
      IsInjectiveMod A I →
      ∀ (n : ℕ) (c : ExtCohomology P I n), c = extZero P I n) ∧
    (∀ (k : Type) [Field k],
      IsInjectiveMod (DualNumbers k) (AlgDual k (DualNumbers k)) ∧
      (∃ c : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)),
        c ≠ harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k))) ∧
      (∀ (X : Type) [AddCommGroup X] [Module (DualNumbers k) X]
          (P : ProjResolution (DualNumbers k) X),
        ¬ Nonempty (Equiv (Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)))
          (ExtCohomology P (AlgDual k (DualNumbers k)) 1)))) ∧
    (∀ (k : Type) [Field k],
      IsInjectiveMod (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) ∧
      (∃ c : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)),
        c ≠ harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k))) ∧
      (∀ (X : Type) [AddCommGroup X] [Module (TruncTwoVar k) X]
          (P : ProjResolution (TruncTwoVar k) X),
        ¬ Nonempty (Equiv (Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)))
          (ExtCohomology P (AlgDual k (TruncTwoVar k)) 2)))) ∧
    (∀ (k M : Type) [Field k] [AddCommGroup M] [Module k M]
        [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M],
      Function.Injective (harr1EvalEps k M) ∧
      ∀ m : M, (∃ f : Harr1 k (DualNumbers k) M, harr1EvalEps k M f = m) ↔
        DualNumbers.eps k • m + DualNumbers.eps k • m = 0) ∧
    (∀ (k M : Type) [Field k] [AddCommGroup M] [Module k M]
        [Module (k × k) M] [IsScalarTower k (k × k) M],
      ∀ c : Harr2 k (k × k) M, c = harr2Zero k (k × k) M) := by
  sorry

end OMA.S_mo_478633

/-
MathOverflow 294107: Isomorphism classes of line bundles with connections
https://mathoverflow.net/questions/294107

Formalization of the Cech hypercohomology classification of isomorphism classes
of line bundles with connections and its relation to Pic(X):

1. Group structure on `LineConn(U) = H^1(U, O_X^* --dlog--> Omega_X^1)`:
   isomorphism classes of line bundles with connections form an abelian group
   under tensor product, with canonical homomorphisms to/from `H^0(O_X^*)`,
   `H^0(Omega_X^1)`, `Pic(U) = H^1(U, O_X^*)`, and `H^1(U, Omega_X^1)`.
2. Exact 5-term Deligne-Atiyah sequence and Atiyah's obstruction theorem:
   `H^0(O_X^*) --dlog--> H^0(Omega_X^1) --iota--> LineConn(U) --pi--> Pic(U) --At--> H^1(Omega_X^1)`
   is exact at `H^0(Omega_X^1)`, `LineConn(U)`, and `Pic(U)`. In particular, a
   line bundle `[L] in Pic(U)` admits a connection iff its Atiyah class
   `At([L]) = [dlog(g_{ij})] in H^1(U, Omega_X^1)` vanishes.
3. Short exact sequence for constant global units (Esnault-Viehweg / MO answer):
   whenever `dlog : H^0(O_X^*) -> H^0(Omega_X^1)` is zero,
   `0 -> H^0(Omega_X^1) -> LineConn(U) -> ker(At) -> 0` is exact.
4. Fixed-bundle connection moduli and fiber identification (`M^{(L)} = A^{(L)} / G^{(L)}`):
   for every line bundle cocycle `g`, the connection space `A(g)` is nonempty iff
   `At([g]) = 0`, in which case `H^0(Omega_X^1)` acts simply transitively on `A(g)`,
   and the gauge quotient `M(g) = A(g) / H^0(O_X^*)` maps bijectively onto the
   fiber `pi^{-1}([g]) subset LineConn(U)`.
5. Concrete projective line `P^1_Z` example (addressing `CP^n`):
   there exists a Cech dlog cover `X` (the standard two-chart affine cover of
   `P^1_Z`) with a bijection `Z -> Pic(X)` sending `l |-> [O(l)]` such that
   `H^0(Omega^1) = 0`, `dlog|_{H^0(O^*)} = 0`, `O(l)` admits a connection iff
   `l = 0`, and `LineConn(X)` is trivial while `Pic(X)` is infinite (`At(O(1)) != 0`).
-/
import Mathlib.Algebra.Group.Defs

namespace OMA.S_mo_294107

universe u

/-! ### Group homomorphisms and Cech `dlog` complex data -/

/-- Homomorphism of multiplicative groups `G ->* H`. -/
structure GrpHom (G H : Type u) [CommGroup G] [CommGroup H] where
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

/-- Homomorphism of additive groups `A ->+ B`. -/
structure AddGrpHom (A B : Type u) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b

/-- Multiplicative-to-additive homomorphism `dlog : G -> A` satisfying
`dlog(a * b) = dlog(a) + dlog(b)`. -/
structure DLogHom (G A : Type u) [CommGroup G] [AddCommGroup A] where
  toFun : G → A
  map_mul : ∀ a b, toFun (a * b) = toFun a + toFun b

/-- Cech cover data for the 2-term Deligne complex `[O_X^* --dlog--> Omega_X^1]`. -/
structure CechDLogData where
  I : Type u
  U : I → Type u
  instU : ∀ i, CommGroup (U i)
  U2 : I → I → Type u
  instU2 : ∀ i j, CommGroup (U2 i j)
  U3 : I → I → I → Type u
  instU3 : ∀ i j k, CommGroup (U3 i j k)
  Ω : I → Type u
  instΩ : ∀ i, AddCommGroup (Ω i)
  Ω2 : I → I → Type u
  instΩ2 : ∀ i j, AddCommGroup (Ω2 i j)
  Ω3 : I → I → I → Type u
  instΩ3 : ∀ i j k, AddCommGroup (Ω3 i j k)
  resU₁ : ∀ i j, @GrpHom (U i) (U2 i j) (instU i) (instU2 i j)
  resU₂ : ∀ i j, @GrpHom (U j) (U2 i j) (instU j) (instU2 i j)
  resU₁₂ : ∀ i j k, @GrpHom (U2 i j) (U3 i j k) (instU2 i j) (instU3 i j k)
  resU₂₃ : ∀ i j k, @GrpHom (U2 j k) (U3 i j k) (instU2 j k) (instU3 i j k)
  resU₁₃ : ∀ i j k, @GrpHom (U2 i k) (U3 i j k) (instU2 i k) (instU3 i j k)
  resU_compat_1 : ∀ i j k u,
    (resU₁₂ i j k).toFun ((resU₁ i j).toFun u) = (resU₁₃ i j k).toFun ((resU₁ i k).toFun u)
  resU_compat_2 : ∀ i j k u,
    (resU₁₂ i j k).toFun ((resU₂ i j).toFun u) = (resU₂₃ i j k).toFun ((resU₁ j k).toFun u)
  resU_compat_3 : ∀ i j k u,
    (resU₂₃ i j k).toFun ((resU₂ j k).toFun u) = (resU₁₃ i j k).toFun ((resU₂ i k).toFun u)
  resΩ₁ : ∀ i j, @AddGrpHom (Ω i) (Ω2 i j) (instΩ i) (instΩ2 i j)
  resΩ₂ : ∀ i j, @AddGrpHom (Ω j) (Ω2 i j) (instΩ j) (instΩ2 i j)
  resΩ₁₂ : ∀ i j k, @AddGrpHom (Ω2 i j) (Ω3 i j k) (instΩ2 i j) (instΩ3 i j k)
  resΩ₂₃ : ∀ i j k, @AddGrpHom (Ω2 j k) (Ω3 i j k) (instΩ2 j k) (instΩ3 i j k)
  resΩ₁₃ : ∀ i j k, @AddGrpHom (Ω2 i k) (Ω3 i j k) (instΩ2 i k) (instΩ3 i j k)
  resΩ_compat_1 : ∀ i j k α,
    (resΩ₁₂ i j k).toFun ((resΩ₁ i j).toFun α) = (resΩ₁₃ i j k).toFun ((resΩ₁ i k).toFun α)
  resΩ_compat_2 : ∀ i j k α,
    (resΩ₁₂ i j k).toFun ((resΩ₂ i j).toFun α) = (resΩ₂₃ i j k).toFun ((resΩ₁ j k).toFun α)
  resΩ_compat_3 : ∀ i j k α,
    (resΩ₂₃ i j k).toFun ((resΩ₂ j k).toFun α) = (resΩ₁₃ i j k).toFun ((resΩ₂ i k).toFun α)
  dlog : ∀ i, @DLogHom (U i) (Ω i) (instU i) (instΩ i)
  dlog2 : ∀ i j, @DLogHom (U2 i j) (Ω2 i j) (instU2 i j) (instΩ2 i j)
  dlog3 : ∀ i j k, @DLogHom (U3 i j k) (Ω3 i j k) (instU3 i j k) (instΩ3 i j k)
  dlog_res₁ : ∀ i j u,
    (dlog2 i j).toFun ((resU₁ i j).toFun u) = (resΩ₁ i j).toFun ((dlog i).toFun u)
  dlog_res₂ : ∀ i j u,
    (dlog2 i j).toFun ((resU₂ i j).toFun u) = (resΩ₂ i j).toFun ((dlog j).toFun u)
  dlog_res₁₂ : ∀ i j k g,
    (dlog3 i j k).toFun ((resU₁₂ i j k).toFun g) = (resΩ₁₂ i j k).toFun ((dlog2 i j).toFun g)
  dlog_res₂₃ : ∀ i j k g,
    (dlog3 i j k).toFun ((resU₂₃ i j k).toFun g) = (resΩ₂₃ i j k).toFun ((dlog2 j k).toFun g)
  dlog_res₁₃ : ∀ i j k g,
    (dlog3 i j k).toFun ((resU₁₃ i j k).toFun g) = (resΩ₁₃ i j k).toFun ((dlog2 i k).toFun g)

instance cechInstU (X : CechDLogData.{u}) (i : X.I) : CommGroup (X.U i) := X.instU i
instance cechInstU2 (X : CechDLogData.{u}) (i j : X.I) : CommGroup (X.U2 i j) := X.instU2 i j
instance cechInstU3 (X : CechDLogData.{u}) (i j k : X.I) : CommGroup (X.U3 i j k) := X.instU3 i j k
instance cechInstΩ (X : CechDLogData.{u}) (i : X.I) : AddCommGroup (X.Ω i) := X.instΩ i
instance cechInstΩ2 (X : CechDLogData.{u}) (i j : X.I) : AddCommGroup (X.Ω2 i j) := X.instΩ2 i j
instance cechInstΩ3 (X : CechDLogData.{u}) (i j k : X.I) : AddCommGroup (X.Ω3 i j k) := X.instΩ3 i j k

/-! ### Global sections `H^0(O_X^*)` and `H^0(Omega_X^1)` -/

/-- Global units `H^0(U, O_X^*)`. -/
def H0Units (X : CechDLogData.{u}) : Type u :=
  { u : ∀ i : X.I, X.U i // ∀ i j, (X.resU₁ i j).toFun (u i) = (X.resU₂ i j).toFun (u j) }

/-- Global 1-forms `H^0(U, Omega_X^1)`. -/
def H0Omega (X : CechDLogData.{u}) : Type u :=
  { α : ∀ i : X.I, X.Ω i // ∀ i j, (X.resΩ₁ i j).toFun (α i) = (X.resΩ₂ i j).toFun (α j) }

/-- Zero global 1-form `0 in H^0(U, Omega_X^1)`. -/
def h0OmegaZero (X : CechDLogData.{u}) : H0Omega X :=
  ⟨fun _ => 0, fun i j => by
    have h1 : (X.resΩ₁ i j).toFun 0 = 0 := by
      have h := (X.resΩ₁ i j).map_add 0 0
      rw [add_zero] at h
      calc
        (X.resΩ₁ i j).toFun 0 = (X.resΩ₁ i j).toFun 0 + 0 := (add_zero _).symm
        _ = (X.resΩ₁ i j).toFun 0 + ((X.resΩ₁ i j).toFun 0 + -((X.resΩ₁ i j).toFun 0)) := by
            rw [add_neg_cancel]
        _ = ((X.resΩ₁ i j).toFun 0 + (X.resΩ₁ i j).toFun 0) + -((X.resΩ₁ i j).toFun 0) :=
            (add_assoc _ _ _).symm
        _ = (X.resΩ₁ i j).toFun 0 + -((X.resΩ₁ i j).toFun 0) := by rw [← h]
        _ = 0 := add_neg_cancel _
    have h2 : (X.resΩ₂ i j).toFun 0 = 0 := by
      have h := (X.resΩ₂ i j).map_add 0 0
      rw [add_zero] at h
      calc
        (X.resΩ₂ i j).toFun 0 = (X.resΩ₂ i j).toFun 0 + 0 := (add_zero _).symm
        _ = (X.resΩ₂ i j).toFun 0 + ((X.resΩ₂ i j).toFun 0 + -((X.resΩ₂ i j).toFun 0)) := by
            rw [add_neg_cancel]
        _ = ((X.resΩ₂ i j).toFun 0 + (X.resΩ₂ i j).toFun 0) + -((X.resΩ₂ i j).toFun 0) :=
            (add_assoc _ _ _).symm
        _ = (X.resΩ₂ i j).toFun 0 + -((X.resΩ₂ i j).toFun 0) := by rw [← h]
        _ = 0 := add_neg_cancel _
    rw [h1, h2]⟩

/-- Logarithmic derivative on global units `dlog : H^0(U, O_X^*) -> H^0(U, Omega_X^1)`. -/
def h0DLog (X : CechDLogData.{u}) (u : H0Units X) : H0Omega X :=
  ⟨fun i => (X.dlog i).toFun (u.val i), fun i j => by
    rw [← X.dlog_res₁, ← X.dlog_res₂, u.property i j]⟩

/-! ### Cech 1-cocycles, `Pic(U)`, `H^1(U, Omega_X^1)`, and `LineConn(U)` -/

/-- Multiplicative 1-cocycle (line bundle transition functions `g_{ij}`). -/
def MultCocycle (X : CechDLogData.{u}) : Type u :=
  { g : ∀ i j : X.I, X.U2 i j //
    ∀ i j k, (X.resU₁₂ i j k).toFun (g i j) * (X.resU₂₃ i j k).toFun (g j k) =
             (X.resU₁₃ i j k).toFun (g i k) }

/-- Additive 1-cocycle (1-form cocycle `eta_{ij}`). -/
def AddCocycle (X : CechDLogData.{u}) : Type u :=
  { η : ∀ i j : X.I, X.Ω2 i j //
    ∀ i j k, (X.resΩ₁₂ i j k).toFun (η i j) + (X.resΩ₂₃ i j k).toFun (η j k) =
             (X.resΩ₁₃ i j k).toFun (η i k) }

/-- Hypercohomology 1-cocycle for `[O_X^* --dlog--> Omega_X^1]`: a line bundle
transition cocycle `g_{ij}` equipped with local connection 1-forms `omega_i`
satisfying `omega_j - omega_i = dlog(g_{ij})` on overlaps `U_{ij}`. -/
structure ConnCocycle (X : CechDLogData.{u}) where
  g : MultCocycle X
  ω : ∀ i : X.I, X.Ω i
  compat : ∀ i j,
    (X.resΩ₂ i j).toFun (ω j) + -((X.resΩ₁ i j).toFun (ω i)) =
    (X.dlog2 i j).toFun (g.val i j)

/-- Trivial multiplicative 1-cocycle `g_{ij} = 1`. -/
def multCocycleOne (X : CechDLogData.{u}) : MultCocycle X :=
  ⟨fun _ _ => 1, fun i j k => by
    have hm1 : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H), f.toFun 1 = 1 := by
      intro G H _ _ f
      have h := f.map_mul 1 1
      rw [mul_one] at h
      calc
        f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
        _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
        _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
        _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
        _ = 1 := mul_inv_cancel _
    rw [hm1 (X.resU₁₂ i j k), hm1 (X.resU₂₃ i j k), hm1 (X.resU₁₃ i j k), mul_one]⟩

/-- Trivial additive 1-cocycle `eta_{ij} = 0`. -/
def addCocycleZero (X : CechDLogData.{u}) : AddCocycle X :=
  ⟨fun _ _ => 0, fun i j k => by
    have hm0 : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddGrpHom A B), f.toFun 0 = 0 := by
      intro A B _ _ f
      have h := f.map_add 0 0
      rw [add_zero] at h
      calc
        f.toFun 0 = f.toFun 0 + 0 := (add_zero _).symm
        _ = f.toFun 0 + (f.toFun 0 + -(f.toFun 0)) := by rw [add_neg_cancel]
        _ = (f.toFun 0 + f.toFun 0) + -(f.toFun 0) := (add_assoc _ _ _).symm
        _ = f.toFun 0 + -(f.toFun 0) := by rw [← h]
        _ = 0 := add_neg_cancel _
    rw [hm0 (X.resΩ₁₂ i j k), hm0 (X.resΩ₂₃ i j k), hm0 (X.resΩ₁₃ i j k), add_zero]⟩

/-- Setoid defining `Pic(U) = H^1(U, O_X^*)`. -/
def picSetoid (X : CechDLogData.{u}) : Setoid (MultCocycle X) where
  r g₁ g₂ := ∃ u : ∀ i : X.I, X.U i, ∀ i j,
    g₂.val i j = ((X.resU₁ i j).toFun (u i))⁻¹ * g₁.val i j * (X.resU₂ i j).toFun (u j)
  iseqv :=
    { refl := fun g => ⟨fun _ => 1, fun i j => by
        have hm1 : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H), f.toFun 1 = 1 := by
          intro G H _ _ f
          have h := f.map_mul 1 1
          rw [mul_one] at h
          calc
            f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
            _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
            _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
            _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
            _ = 1 := mul_inv_cancel _
        have hinv1 : (1 : X.U2 i j)⁻¹ = 1 := by
          calc
            (1 : X.U2 i j)⁻¹ = 1 * (1 : X.U2 i j)⁻¹ := (one_mul _).symm
            _ = 1 := mul_inv_cancel 1
        rw [hm1 (X.resU₁ i j), hm1 (X.resU₂ i j), hinv1, one_mul, mul_one]⟩
      symm := fun {g₁ g₂} ⟨u, hu⟩ => ⟨fun i => (u i)⁻¹, fun i j => by
        have hinv : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H) (x : G),
            f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
          intro G H _ _ f x
          have h1 : f.toFun 1 = 1 := by
            have h := f.map_mul 1 1
            rw [mul_one] at h
            calc
              f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
              _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
              _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
              _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
              _ = 1 := mul_inv_cancel _
          have hprod : f.toFun x * f.toFun x⁻¹ = 1 := by
            rw [← f.map_mul, mul_inv_cancel, h1]
          calc
            f.toFun x⁻¹ = 1 * f.toFun x⁻¹ := (one_mul _).symm
            _ = ((f.toFun x)⁻¹ * f.toFun x) * f.toFun x⁻¹ := by rw [inv_mul_cancel]
            _ = (f.toFun x)⁻¹ * (f.toFun x * f.toFun x⁻¹) := mul_assoc _ _ _
            _ = (f.toFun x)⁻¹ * 1 := by rw [hprod]
            _ = (f.toFun x)⁻¹ := mul_one _
        have hinv_inv : ∀ a : X.U2 i j, a⁻¹⁻¹ = a := fun a => by
          calc
            a⁻¹⁻¹ = a⁻¹⁻¹ * 1 := (mul_one _).symm
            _ = a⁻¹⁻¹ * (a⁻¹ * a) := by rw [inv_mul_cancel]
            _ = (a⁻¹⁻¹ * a⁻¹) * a := (mul_assoc _ _ _).symm
            _ = 1 * a := by rw [inv_mul_cancel]
            _ = a := one_mul _
        rw [hinv (X.resU₁ i j), hinv (X.resU₂ i j), hinv_inv, hu i j]
        calc
          g₁.val i j = 1 * g₁.val i j * 1 := by rw [one_mul, mul_one]
          _ = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * g₁.val i j *
              ((X.resU₂ i j).toFun (u j) * ((X.resU₂ i j).toFun (u j))⁻¹) := by
                rw [mul_inv_cancel, mul_inv_cancel]
          _ = (X.resU₁ i j).toFun (u i) *
              ((((X.resU₁ i j).toFun (u i))⁻¹ * g₁.val i j) * (X.resU₂ i j).toFun (u j)) *
              ((X.resU₂ i j).toFun (u j))⁻¹ := by
                simp only [mul_assoc]⟩
      trans := fun {g₁ g₂ g₃} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨fun i => u i * v i, fun i j => by
        rw [hv i j, hu i j, (X.resU₁ i j).map_mul, (X.resU₂ i j).map_mul]
        have hinv_mul : ∀ a b : X.U2 i j, (a * b)⁻¹ = b⁻¹ * a⁻¹ := fun a b => by
          have hprod : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
            calc
              (a * b) * (b⁻¹ * a⁻¹) = a * ((b * b⁻¹) * a⁻¹) := by simp only [mul_assoc]
              _ = a * (1 * a⁻¹) := by rw [mul_inv_cancel]
              _ = a * a⁻¹ := by rw [one_mul]
              _ = 1 := mul_inv_cancel a
          calc
            (a * b)⁻¹ = (a * b)⁻¹ * 1 := (mul_one _).symm
            _ = (a * b)⁻¹ * ((a * b) * (b⁻¹ * a⁻¹)) := by rw [hprod]
            _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := (mul_assoc _ _ _).symm
            _ = 1 * (b⁻¹ * a⁻¹) := by rw [inv_mul_cancel]
            _ = b⁻¹ * a⁻¹ := one_mul _
        rw [hinv_mul]
        simp only [mul_assoc]⟩ }

/-- Picard group `Pic(U) = H^1(U, O_X^*)`. -/
def Pic (X : CechDLogData.{u}) : Type u :=
  Quotient (picSetoid X)

/-- Setoid defining `H^1(U, Omega_X^1)`. -/
def h1OmegaSetoid (X : CechDLogData.{u}) : Setoid (AddCocycle X) where
  r η₁ η₂ := ∃ α : ∀ i : X.I, X.Ω i, ∀ i j,
    η₂.val i j = η₁.val i j + ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i)))
  iseqv :=
    { refl := fun η => ⟨fun _ => 0, fun i j => by
        have hm0 : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddGrpHom A B), f.toFun 0 = 0 := by
          intro A B _ _ f
          have h := f.map_add 0 0
          rw [add_zero] at h
          calc
            f.toFun 0 = f.toFun 0 + 0 := (add_zero _).symm
            _ = f.toFun 0 + (f.toFun 0 + -(f.toFun 0)) := by rw [add_neg_cancel]
            _ = (f.toFun 0 + f.toFun 0) + -(f.toFun 0) := (add_assoc _ _ _).symm
            _ = f.toFun 0 + -(f.toFun 0) := by rw [← h]
            _ = 0 := add_neg_cancel _
        have hneg0 : -(0 : X.Ω2 i j) = 0 := by
          calc
            -(0 : X.Ω2 i j) = 0 + -(0 : X.Ω2 i j) := (zero_add _).symm
            _ = 0 := add_neg_cancel 0
        rw [hm0 (X.resΩ₁ i j), hm0 (X.resΩ₂ i j), hneg0, add_zero, add_zero]⟩
      symm := fun {η₁ η₂} ⟨α, hα⟩ => ⟨fun i => -(α i), fun i j => by
        have hneg : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddGrpHom A B) (x : A),
            f.toFun (-x) = -(f.toFun x) := by
          intro A B _ _ f x
          have h0 : f.toFun 0 = 0 := by
            have h := f.map_add 0 0
            rw [add_zero] at h
            calc
              f.toFun 0 = f.toFun 0 + 0 := (add_zero _).symm
              _ = f.toFun 0 + (f.toFun 0 + -(f.toFun 0)) := by rw [add_neg_cancel]
              _ = (f.toFun 0 + f.toFun 0) + -(f.toFun 0) := (add_assoc _ _ _).symm
              _ = f.toFun 0 + -(f.toFun 0) := by rw [← h]
              _ = 0 := add_neg_cancel _
          have hsum : f.toFun x + f.toFun (-x) = 0 := by
            rw [← f.map_add, add_neg_cancel, h0]
          calc
            f.toFun (-x) = 0 + f.toFun (-x) := (zero_add _).symm
            _ = (-(f.toFun x) + f.toFun x) + f.toFun (-x) := by rw [neg_add_cancel]
            _ = -(f.toFun x) + (f.toFun x + f.toFun (-x)) := add_assoc _ _ _
            _ = -(f.toFun x) + 0 := by rw [hsum]
            _ = -(f.toFun x) := add_zero _
        have hnn : ∀ a : X.Ω2 i j, -(-a) = a := fun a => by
          calc
            -(-a) = -(-a) + 0 := (add_zero _).symm
            _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
            _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
            _ = 0 + a := by rw [neg_add_cancel]
            _ = a := zero_add _
        rw [hneg (X.resΩ₁ i j), hneg (X.resΩ₂ i j), hnn, hα i j, add_assoc]
        have hcancel : ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i))) +
            (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i)) = 0 := by
          calc
            ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i))) +
                (-((X.resΩ₂ i j).toFun (α j)) + (X.resΩ₁ i j).toFun (α i))
              = ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₂ i j).toFun (α j))) +
                (-((X.resΩ₁ i j).toFun (α i)) + (X.resΩ₁ i j).toFun (α i)) := by
                  rw [add_assoc, ← add_assoc (-((X.resΩ₁ i j).toFun (α i))),
                      add_comm (-((X.resΩ₁ i j).toFun (α i))), add_assoc, ← add_assoc]
            _ = 0 + 0 := by rw [add_neg_cancel, neg_add_cancel]
            _ = 0 := add_zero 0
        rw [hcancel, add_zero]⟩
      trans := fun {η₁ η₂ η₃} ⟨α, hα⟩ ⟨β, hβ⟩ => ⟨fun i => α i + β i, fun i j => by
        rw [hβ i j, hα i j, (X.resΩ₁ i j).map_add, (X.resΩ₂ i j).map_add]
        have hneg_add : ∀ a b : X.Ω2 i j, -(a + b) = -a + -b := fun a b => by
          have hsum : (a + b) + (-a + -b) = 0 := by
            calc
              (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
                rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc, ← add_assoc]
              _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
              _ = 0 := add_zero 0
          calc
            -(a + b) = -(a + b) + 0 := (add_zero _).symm
            _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [hsum]
            _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
            _ = 0 + (-a + -b) := by rw [neg_add_cancel]
            _ = -a + -b := zero_add _
        rw [hneg_add, add_assoc]
        congr 1
        calc
          ((X.resΩ₂ i j).toFun (α j) + -((X.resΩ₁ i j).toFun (α i))) +
              ((X.resΩ₂ i j).toFun (β j) + -((X.resΩ₁ i j).toFun (β i)))
            = ((X.resΩ₂ i j).toFun (α j) + (X.resΩ₂ i j).toFun (β j)) +
              (-((X.resΩ₁ i j).toFun (α i)) + -((X.resΩ₁ i j).toFun (β i))) := by
                rw [add_assoc, ← add_assoc (-((X.resΩ₁ i j).toFun (α i))),
                    add_comm (-((X.resΩ₁ i j).toFun (α i))), add_assoc, ← add_assoc]⟩ }

/-- First Cech cohomology of 1-forms `H^1(U, Omega_X^1)`. -/
def H1Omega (X : CechDLogData.{u}) : Type u :=
  Quotient (h1OmegaSetoid X)

/-- Setoid defining `LineConn(U) = H^1(U, O_X^* --dlog--> Omega_X^1)`
(isomorphism classes of line bundles with connections). -/
def lineConnSetoid (X : CechDLogData.{u}) : Setoid (ConnCocycle X) where
  r c₁ c₂ := ∃ u : ∀ i : X.I, X.U i,
    (∀ i j, c₂.g.val i j =
      ((X.resU₁ i j).toFun (u i))⁻¹ * c₁.g.val i j * (X.resU₂ i j).toFun (u j)) ∧
    (∀ i, c₂.ω i = c₁.ω i + (X.dlog i).toFun (u i))
  iseqv :=
    { refl := fun c => ⟨fun _ => 1,
        by
          have hm1 : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H), f.toFun 1 = 1 := by
            intro G H _ _ f
            have h := f.map_mul 1 1
            rw [mul_one] at h
            calc
              f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
              _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
              _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
              _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
              _ = 1 := mul_inv_cancel _
          intro i j
          have hinv1 : (1 : X.U2 i j)⁻¹ = 1 := by
            calc
              (1 : X.U2 i j)⁻¹ = 1 * (1 : X.U2 i j)⁻¹ := (one_mul _).symm
              _ = 1 := mul_inv_cancel 1
          rw [hm1 (X.resU₁ i j), hm1 (X.resU₂ i j), hinv1, one_mul, mul_one],
        fun i => by
          have hd1 : (X.dlog i).toFun 1 = 0 := by
            have h := (X.dlog i).map_mul 1 1
            rw [mul_one] at h
            calc
              (X.dlog i).toFun 1 = (X.dlog i).toFun 1 + 0 := (add_zero _).symm
              _ = (X.dlog i).toFun 1 + ((X.dlog i).toFun 1 + -((X.dlog i).toFun 1)) := by
                  rw [add_neg_cancel]
              _ = ((X.dlog i).toFun 1 + (X.dlog i).toFun 1) + -((X.dlog i).toFun 1) :=
                  (add_assoc _ _ _).symm
              _ = (X.dlog i).toFun 1 + -((X.dlog i).toFun 1) := by rw [← h]
              _ = 0 := add_neg_cancel _
          rw [hd1, add_zero]⟩
      symm := fun {c₁ c₂} ⟨u, hug, huω⟩ => ⟨fun i => (u i)⁻¹,
        by
          have hinv : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H) (x : G),
              f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
            intro G H _ _ f x
            have h1 : f.toFun 1 = 1 := by
              have h := f.map_mul 1 1
              rw [mul_one] at h
              calc
                f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
                _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
                _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
                _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
                _ = 1 := mul_inv_cancel _
            have hprod : f.toFun x * f.toFun x⁻¹ = 1 := by
              rw [← f.map_mul, mul_inv_cancel, h1]
            calc
              f.toFun x⁻¹ = 1 * f.toFun x⁻¹ := (one_mul _).symm
              _ = ((f.toFun x)⁻¹ * f.toFun x) * f.toFun x⁻¹ := by rw [inv_mul_cancel]
              _ = (f.toFun x)⁻¹ * (f.toFun x * f.toFun x⁻¹) := mul_assoc _ _ _
              _ = (f.toFun x)⁻¹ * 1 := by rw [hprod]
              _ = (f.toFun x)⁻¹ := mul_one _
          intro i j
          have hinv_inv : ∀ a : X.U2 i j, a⁻¹⁻¹ = a := fun a => by
            calc
              a⁻¹⁻¹ = a⁻¹⁻¹ * 1 := (mul_one _).symm
              _ = a⁻¹⁻¹ * (a⁻¹ * a) := by rw [inv_mul_cancel]
              _ = (a⁻¹⁻¹ * a⁻¹) * a := (mul_assoc _ _ _).symm
              _ = 1 * a := by rw [inv_mul_cancel]
              _ = a := one_mul _
          rw [hinv (X.resU₁ i j), hinv (X.resU₂ i j), hinv_inv, hug i j]
          calc
            c₁.g.val i j = 1 * c₁.g.val i j * 1 := by rw [one_mul, mul_one]
            _ = ((X.resU₁ i j).toFun (u i) * ((X.resU₁ i j).toFun (u i))⁻¹) * c₁.g.val i j *
                ((X.resU₂ i j).toFun (u j) * ((X.resU₂ i j).toFun (u j))⁻¹) := by
                  rw [mul_inv_cancel, mul_inv_cancel]
            _ = (X.resU₁ i j).toFun (u i) *
                ((((X.resU₁ i j).toFun (u i))⁻¹ * c₁.g.val i j) * (X.resU₂ i j).toFun (u j)) *
                ((X.resU₂ i j).toFun (u j))⁻¹ := by
                  simp only [mul_assoc],
        fun i => by
          have hdinv : (X.dlog i).toFun (u i)⁻¹ = -((X.dlog i).toFun (u i)) := by
            have hd1 : (X.dlog i).toFun 1 = 0 := by
              have h := (X.dlog i).map_mul 1 1
              rw [mul_one] at h
              calc
                (X.dlog i).toFun 1 = (X.dlog i).toFun 1 + 0 := (add_zero _).symm
                _ = (X.dlog i).toFun 1 + ((X.dlog i).toFun 1 + -((X.dlog i).toFun 1)) := by
                    rw [add_neg_cancel]
                _ = ((X.dlog i).toFun 1 + (X.dlog i).toFun 1) + -((X.dlog i).toFun 1) :=
                    (add_assoc _ _ _).symm
                _ = (X.dlog i).toFun 1 + -((X.dlog i).toFun 1) := by rw [← h]
                _ = 0 := add_neg_cancel _
            have hsum : (X.dlog i).toFun (u i) + (X.dlog i).toFun (u i)⁻¹ = 0 := by
              rw [← (X.dlog i).map_mul, mul_inv_cancel, hd1]
            calc
              (X.dlog i).toFun (u i)⁻¹ = 0 + (X.dlog i).toFun (u i)⁻¹ := (zero_add _).symm
              _ = (-((X.dlog i).toFun (u i)) + (X.dlog i).toFun (u i)) + (X.dlog i).toFun (u i)⁻¹ := by
                  rw [neg_add_cancel]
              _ = -((X.dlog i).toFun (u i)) + ((X.dlog i).toFun (u i) + (X.dlog i).toFun (u i)⁻¹) :=
                  add_assoc _ _ _
              _ = -((X.dlog i).toFun (u i)) + 0 := by rw [hsum]
              _ = -((X.dlog i).toFun (u i)) := add_zero _
          rw [huω i, hdinv, add_assoc, add_neg_cancel, add_zero]⟩
      trans := fun {c₁ c₂ c₃} ⟨u, hug, huω⟩ ⟨v, hvg, hvω⟩ => ⟨fun i => u i * v i,
        fun i j => by
          rw [hvg i j, hug i j, (X.resU₁ i j).map_mul, (X.resU₂ i j).map_mul]
          have hinv_mul : ∀ a b : X.U2 i j, (a * b)⁻¹ = b⁻¹ * a⁻¹ := fun a b => by
            have hprod : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
              calc
                (a * b) * (b⁻¹ * a⁻¹) = a * ((b * b⁻¹) * a⁻¹) := by simp only [mul_assoc]
                _ = a * (1 * a⁻¹) := by rw [mul_inv_cancel]
                _ = a * a⁻¹ := by rw [one_mul]
                _ = 1 := mul_inv_cancel a
            calc
              (a * b)⁻¹ = (a * b)⁻¹ * 1 := (mul_one _).symm
              _ = (a * b)⁻¹ * ((a * b) * (b⁻¹ * a⁻¹)) := by rw [hprod]
              _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := (mul_assoc _ _ _).symm
              _ = 1 * (b⁻¹ * a⁻¹) := by rw [inv_mul_cancel]
              _ = b⁻¹ * a⁻¹ := one_mul _
          rw [hinv_mul]
          simp only [mul_assoc],
        fun i => by
          rw [hvω i, huω i, (X.dlog i).map_mul, add_assoc]⟩ }

/-- Isomorphism classes of line bundles with connections:
`LineConn(U) = H^1(U, O_X^* --dlog--> Omega_X^1)`. -/
def LineConn (X : CechDLogData.{u}) : Type u :=
  Quotient (lineConnSetoid X)

/-! ### Canonical maps in the Deligne-Atiyah exact sequence -/

/-- Canonical map `iota : H^0(U, Omega_X^1) -> LineConn(U)` equipping the
trivial line bundle with a global 1-form connection. -/
def iotaConn (X : CechDLogData.{u}) (α : H0Omega X) : LineConn X :=
  Quotient.mk (lineConnSetoid X)
    { g := multCocycleOne X
      ω := α.val
      compat := fun i j => by
        rw [← α.property i j, add_neg_cancel]
        have hd1 : (X.dlog2 i j).toFun 1 = 0 := by
          have h := (X.dlog2 i j).map_mul 1 1
          rw [mul_one] at h
          calc
            (X.dlog2 i j).toFun 1 = (X.dlog2 i j).toFun 1 + 0 := (add_zero _).symm
            _ = (X.dlog2 i j).toFun 1 + ((X.dlog2 i j).toFun 1 + -((X.dlog2 i j).toFun 1)) := by
                rw [add_neg_cancel]
            _ = ((X.dlog2 i j).toFun 1 + (X.dlog2 i j).toFun 1) + -((X.dlog2 i j).toFun 1) :=
                (add_assoc _ _ _).symm
            _ = (X.dlog2 i j).toFun 1 + -((X.dlog2 i j).toFun 1) := by rw [← h]
            _ = 0 := add_neg_cancel _
        exact hd1.symm }

/-- Forgetful map `pi : LineConn(U) -> Pic(U)` forgetting the connection. -/
def piPic (X : CechDLogData.{u}) : LineConn X → Pic X :=
  Quotient.lift (fun c => Quotient.mk (picSetoid X) c.g)
    (fun _ _ ⟨u, hug, _⟩ => Quotient.sound ⟨u, hug⟩)

/-- Atiyah / Hodge first Chern class map `At : Pic(U) -> H^1(U, Omega_X^1)`
sending `[g_{ij}] |-> [dlog(g_{ij})]`. -/
def atiyahClass (X : CechDLogData.{u}) : Pic X → H1Omega X :=
  Quotient.lift
    (fun g => Quotient.mk (h1OmegaSetoid X)
      ⟨fun i j => (X.dlog2 i j).toFun (g.val i j), fun i j k => by
        rw [← X.dlog_res₁₂, ← X.dlog_res₂₃, ← X.dlog_res₁₃, ← (X.dlog3 i j k).map_mul,
            g.property i j k]⟩)
    (fun g₁ g₂ ⟨u, hu⟩ => Quotient.sound ⟨fun i => (X.dlog i).toFun (u i), fun i j => by
      have hdinv : ∀ {G A : Type u} [CommGroup G] [AddCommGroup A] (f : DLogHom G A) (x : G),
          f.toFun x⁻¹ = -(f.toFun x) := by
        intro G A _ _ f x
        have h1 : f.toFun 1 = 0 := by
          have h := f.map_mul 1 1
          rw [mul_one] at h
          calc
            f.toFun 1 = f.toFun 1 + 0 := (add_zero _).symm
            _ = f.toFun 1 + (f.toFun 1 + -(f.toFun 1)) := by rw [add_neg_cancel]
            _ = (f.toFun 1 + f.toFun 1) + -(f.toFun 1) := (add_assoc _ _ _).symm
            _ = f.toFun 1 + -(f.toFun 1) := by rw [← h]
            _ = 0 := add_neg_cancel _
        have hsum : f.toFun x + f.toFun x⁻¹ = 0 := by
          rw [← f.map_mul, mul_inv_cancel, h1]
        calc
          f.toFun x⁻¹ = 0 + f.toFun x⁻¹ := (zero_add _).symm
          _ = (-(f.toFun x) + f.toFun x) + f.toFun x⁻¹ := by rw [neg_add_cancel]
          _ = -(f.toFun x) + (f.toFun x + f.toFun x⁻¹) := add_assoc _ _ _
          _ = -(f.toFun x) + 0 := by rw [hsum]
          _ = -(f.toFun x) := add_zero _
      change (X.dlog2 i j).toFun (g₂.val i j) =
        (X.dlog2 i j).toFun (g₁.val i j) +
        ((X.resΩ₂ i j).toFun ((X.dlog j).toFun (u j)) + -((X.resΩ₁ i j).toFun ((X.dlog i).toFun (u i))))
      rw [hu i j, (X.dlog2 i j).map_mul, (X.dlog2 i j).map_mul, hdinv (X.dlog2 i j),
          X.dlog_res₁, X.dlog_res₂]
      calc
        -((X.resΩ₁ i j).toFun ((X.dlog i).toFun (u i))) + (X.dlog2 i j).toFun (g₁.val i j) +
            (X.resΩ₂ i j).toFun ((X.dlog j).toFun (u j))
          = (X.dlog2 i j).toFun (g₁.val i j) + -((X.resΩ₁ i j).toFun ((X.dlog i).toFun (u i))) +
            (X.resΩ₂ i j).toFun ((X.dlog j).toFun (u j)) := by rw [add_comm (-((X.resΩ₁ i j).toFun _))]
        _ = (X.dlog2 i j).toFun (g₁.val i j) +
            ((X.resΩ₂ i j).toFun ((X.dlog j).toFun (u j)) + -((X.resΩ₁ i j).toFun ((X.dlog i).toFun (u i)))) := by
              rw [add_assoc, add_comm (-((X.resΩ₁ i j).toFun _))]⟩)

/-- Trivial class `0 in LineConn(U)`. -/
def lineConnZero (X : CechDLogData.{u}) : LineConn X :=
  iotaConn X (h0OmegaZero X)

/-- Trivial class `1 in Pic(U)`. -/
def picOne (X : CechDLogData.{u}) : Pic X :=
  Quotient.mk (picSetoid X) (multCocycleOne X)

/-- Zero class `0 in H^1(U, Omega_X^1)`. -/
def h1OmegaZero (X : CechDLogData.{u}) : H1Omega X :=
  Quotient.mk (h1OmegaSetoid X) (addCocycleZero X)

/-! ### Fixed-bundle connection space `A(g)` and gauge quotient `M(g) = A(g) / G(g)` -/

/-- Space `A(g)` of connections on a fixed line bundle cocycle `g`. -/
def ConnOn (X : CechDLogData.{u}) (g : MultCocycle X) : Type u :=
  { ω : ∀ i : X.I, X.Ω i //
    ∀ i j, (X.resΩ₂ i j).toFun (ω j) + -((X.resΩ₁ i j).toFun (ω i)) =
           (X.dlog2 i j).toFun (g.val i j) }

/-- Gauge action of `H^0(U, O_X^*) = Aut(L_g)` on `A(g)`. -/
def gaugeSetoid (X : CechDLogData.{u}) (g : MultCocycle X) : Setoid (ConnOn X g) where
  r ω₁ ω₂ := ∃ u : H0Units X, ∀ i, ω₂.val i = ω₁.val i + (X.dlog i).toFun (u.val i)
  iseqv :=
    { refl := fun ω => ⟨⟨fun _ => 1, fun i j => by
        have hm1 : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H), f.toFun 1 = 1 := by
          intro G H _ _ f
          have h := f.map_mul 1 1
          rw [mul_one] at h
          calc
            f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
            _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
            _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
            _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
            _ = 1 := mul_inv_cancel _
        rw [hm1 (X.resU₁ i j), hm1 (X.resU₂ i j)]⟩, fun i => by
        have hd1 : (X.dlog i).toFun 1 = 0 := by
          have h := (X.dlog i).map_mul 1 1
          rw [mul_one] at h
          calc
            (X.dlog i).toFun 1 = (X.dlog i).toFun 1 + 0 := (add_zero _).symm
            _ = (X.dlog i).toFun 1 + ((X.dlog i).toFun 1 + -((X.dlog i).toFun 1)) := by
                rw [add_neg_cancel]
            _ = ((X.dlog i).toFun 1 + (X.dlog i).toFun 1) + -((X.dlog i).toFun 1) :=
                (add_assoc _ _ _).symm
            _ = (X.dlog i).toFun 1 + -((X.dlog i).toFun 1) := by rw [← h]
            _ = 0 := add_neg_cancel _
        rw [hd1, add_zero]⟩
      symm := fun {ω₁ ω₂} ⟨u, hu⟩ => ⟨⟨fun i => (u.val i)⁻¹, fun i j => by
        have hinv : ∀ {G H : Type u} [CommGroup G] [CommGroup H] (f : GrpHom G H) (x : G),
            f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
          intro G H _ _ f x
          have h1 : f.toFun 1 = 1 := by
            have h := f.map_mul 1 1
            rw [mul_one] at h
            calc
              f.toFun 1 = f.toFun 1 * 1 := (mul_one _).symm
              _ = f.toFun 1 * (f.toFun 1 * (f.toFun 1)⁻¹) := by rw [mul_inv_cancel]
              _ = (f.toFun 1 * f.toFun 1) * (f.toFun 1)⁻¹ := (mul_assoc _ _ _).symm
              _ = f.toFun 1 * (f.toFun 1)⁻¹ := by rw [← h]
              _ = 1 := mul_inv_cancel _
          have hprod : f.toFun x * f.toFun x⁻¹ = 1 := by
            rw [← f.map_mul, mul_inv_cancel, h1]
          calc
            f.toFun x⁻¹ = 1 * f.toFun x⁻¹ := (one_mul _).symm
            _ = ((f.toFun x)⁻¹ * f.toFun x) * f.toFun x⁻¹ := by rw [inv_mul_cancel]
            _ = (f.toFun x)⁻¹ * (f.toFun x * f.toFun x⁻¹) := mul_assoc _ _ _
            _ = (f.toFun x)⁻¹ * 1 := by rw [hprod]
            _ = (f.toFun x)⁻¹ := mul_one _
        rw [hinv (X.resU₁ i j), hinv (X.resU₂ i j), u.property i j]⟩, fun i => by
        have hdinv : (X.dlog i).toFun (u.val i)⁻¹ = -((X.dlog i).toFun (u.val i)) := by
          have hd1 : (X.dlog i).toFun 1 = 0 := by
            have h := (X.dlog i).map_mul 1 1
            rw [mul_one] at h
            calc
              (X.dlog i).toFun 1 = (X.dlog i).toFun 1 + 0 := (add_zero _).symm
              _ = (X.dlog i).toFun 1 + ((X.dlog i).toFun 1 + -((X.dlog i).toFun 1)) := by
                  rw [add_neg_cancel]
              _ = ((X.dlog i).toFun 1 + (X.dlog i).toFun 1) + -((X.dlog i).toFun 1) :=
                  (add_assoc _ _ _).symm
              _ = (X.dlog i).toFun 1 + -((X.dlog i).toFun 1) := by rw [← h]
              _ = 0 := add_neg_cancel _
          have hsum : (X.dlog i).toFun (u.val i) + (X.dlog i).toFun (u.val i)⁻¹ = 0 := by
            rw [← (X.dlog i).map_mul, mul_inv_cancel, hd1]
          calc
            (X.dlog i).toFun (u.val i)⁻¹ = 0 + (X.dlog i).toFun (u.val i)⁻¹ := (zero_add _).symm
            _ = (-((X.dlog i).toFun (u.val i)) + (X.dlog i).toFun (u.val i)) +
                (X.dlog i).toFun (u.val i)⁻¹ := by rw [neg_add_cancel]
            _ = -((X.dlog i).toFun (u.val i)) +
                ((X.dlog i).toFun (u.val i) + (X.dlog i).toFun (u.val i)⁻¹) := add_assoc _ _ _
            _ = -((X.dlog i).toFun (u.val i)) + 0 := by rw [hsum]
            _ = -((X.dlog i).toFun (u.val i)) := add_zero _
        rw [hu i, hdinv, add_assoc, add_neg_cancel, add_zero]⟩
      trans := fun {ω₁ ω₂ ω₃} ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨⟨fun i => u.val i * v.val i, fun i j => by
          rw [(X.resU₁ i j).map_mul, (X.resU₂ i j).map_mul, u.property i j, v.property i j]⟩,
        fun i => by
          rw [hv i, hu i, (X.dlog i).map_mul, add_assoc]⟩ }

/-- Moduli space `M(g) = A(g) / G(g)` of connections on a fixed line bundle `g`. -/
def ModuliConnOn (X : CechDLogData.{u}) (g : MultCocycle X) : Type u :=
  Quotient (gaugeSetoid X g)

/-- Canonical map `M(g) -> pi^{-1}([g]) subset LineConn(U)`. -/
def moduliToFiber (X : CechDLogData.{u}) (g : MultCocycle X) :
    ModuliConnOn X g → { x : LineConn X // piPic X x = Quotient.mk (picSetoid X) g } :=
  Quotient.lift
    (fun ω => ⟨Quotient.mk (lineConnSetoid X) ⟨g, ω.val, ω.property⟩, rfl⟩)
    (fun ω₁ ω₂ ⟨u, hu⟩ => Subtype.ext (Quotient.sound ⟨u.val, fun i j => by
      rw [u.property i j]
      calc
        g.val i j = 1 * g.val i j := (one_mul _).symm
        _ = (((X.resU₂ i j).toFun (u.val j))⁻¹ * (X.resU₂ i j).toFun (u.val j)) * g.val i j := by
              rw [inv_mul_cancel]
        _ = ((X.resU₂ i j).toFun (u.val j))⁻¹ * g.val i j * (X.resU₂ i j).toFun (u.val j) := by
              rw [mul_assoc, mul_comm ((X.resU₂ i j).toFun (u.val j)) (g.val i j), ← mul_assoc],
      hu⟩))

/-- Main theorem for MathOverflow 294107:
1. `LineConn(U) = H^1(U, O_X^* --dlog--> Omega_X^1)` carries an abelian group
   structure under tensor product for which `iotaConn` and `piPic` are group
   homomorphisms (with `AddCommGroup` structure on `LineConn(U)` and `Pic(U)`).
2. Exact 5-term Deligne-Atiyah sequence:
   `H^0(O_X^*) --dlog--> H^0(Omega_X^1) --iota--> LineConn(U) --pi--> Pic(U) --At--> H^1(Omega_X^1)`
   is exact at `H^0(Omega_X^1)`, `LineConn(U)`, and `Pic(U)`.
3. Short exact sequence when `dlog|_{H^0(O_X^*)} = 0`:
   `iotaConn` is injective, `im(iotaConn) = ker(piPic)`, and `im(piPic) = ker(atiyahClass)`.
4. Fixed-bundle moduli `M(g) = A(g) / G(g)`:
   for every line bundle cocycle `g`, `Nonempty (ConnOn X g) <-> atiyahClass X [g] = 0`;
   whenever `ConnOn X g` is nonempty, `H^0(Omega_X^1)` acts simply transitively
   on `ConnOn X g`; and `moduliToFiber X g : ModuliConnOn X g -> pi^{-1}([g])`
   is a bijection.
5. Concrete projective line `P^1_Z` example:
   there exists `X : CechDLogData.{0}` and `L : Int -> Pic X` such that `L` is
   bijective, `∀ α : H0Omega X, α = h0OmegaZero X`,
   `∀ u : H0Units X, h0DLog X u = h0OmegaZero X`,
   `∀ l : Int, (∃ x : LineConn X, piPic X x = L l) ↔ l = 0`,
   and `∀ x : LineConn X, x = lineConnZero X` while `atiyahClass X (L 1) ≠ h1OmegaZero X`. -/
theorem main :
    (∀ X : CechDLogData.{u},
      ∃ (instLC : AddCommGroup (LineConn X)) (instPic : AddCommGroup (Pic X)),
        (instLC.zero = lineConnZero X) ∧
        (instPic.zero = picOne X) ∧
        (∀ α β : H0Omega X,
          instLC.add (iotaConn X α) (iotaConn X β) =
          iotaConn X ⟨fun i => α.val i + β.val i, fun i j => by
            rw [(X.resΩ₁ i j).map_add, (X.resΩ₂ i j).map_add, α.property i j, β.property i j]⟩) ∧
        (∀ x y : LineConn X, piPic X (instLC.add x y) = instPic.add (piPic X x) (piPic X y))) ∧
    (∀ X : CechDLogData.{u},
      (∀ α : H0Omega X, iotaConn X α = lineConnZero X ↔ ∃ u : H0Units X, h0DLog X u = α) ∧
      (∀ x : LineConn X, piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x) ∧
      (∀ L : Pic X, atiyahClass X L = h1OmegaZero X ↔ ∃ x : LineConn X, piPic X x = L)) ∧
    (∀ X : CechDLogData.{u},
      (∀ u : H0Units X, h0DLog X u = h0OmegaZero X) →
      (∀ α β : H0Omega X, iotaConn X α = iotaConn X β → α = β) ∧
      (∀ x : LineConn X, piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x) ∧
      (∀ L : Pic X, (∃ x : LineConn X, piPic X x = L) ↔ atiyahClass X L = h1OmegaZero X)) ∧
    (∀ (X : CechDLogData.{u}) (g : MultCocycle X),
      (Nonempty (ConnOn X g) ↔ atiyahClass X (Quotient.mk (picSetoid X) g) = h1OmegaZero X) ∧
      (∀ ω₁ ω₂ : ConnOn X g,
        ∃ α : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + α.val i) ∧
          ∀ β : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + β.val i) → β = α) ∧
      (∀ a b : ModuliConnOn X g, moduliToFiber X g a = moduliToFiber X g b → a = b) ∧
      (∀ y : { x : LineConn X // piPic X x = Quotient.mk (picSetoid X) g }, ∃ a : ModuliConnOn X g, moduliToFiber X g a = y)) ∧
    (∃ (X : CechDLogData.{0}) (L : Int → Pic X),
      (∀ l₁ l₂ : Int, L l₁ = L l₂ → l₁ = l₂) ∧
      (∀ P : Pic X, ∃ l : Int, L l = P) ∧
      (∀ α : H0Omega X, α = h0OmegaZero X) ∧
      (∀ u : H0Units X, h0DLog X u = h0OmegaZero X) ∧
      (∀ l : Int, (∃ x : LineConn X, piPic X x = L l) ↔ l = 0) ∧
      (∀ x : LineConn X, x = lineConnZero X) ∧
      atiyahClass X (L 1) ≠ h1OmegaZero X) := by
  sorry

end OMA.S_mo_294107

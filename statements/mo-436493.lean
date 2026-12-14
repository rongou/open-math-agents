import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod

/-!
# Self-Gluing of Lagrangian Correspondences on Poincare Cochain Complexes (MO 436493)

Given an n-dimensional Poincare cochain complex (C, omega) over a commutative ring R
(meaning omega : C -> C^v[-n] is a quasi-isomorphism) and a span C <-f- D -f'-> C:

1. (Positive theorem) If (D, f, f') is equipped with a Lagrangian isotropy homotopy H
   witnessing (f')^* omega - f^* omega = d H such that the induced map
   eta_H : fib(f) -> fib(f')^v[-(n+1)] is a quasi-isomorphism, then the homotopy equalizer
   fib(f - f') is canonically an (n+1)-dimensional Poincare complex via the explicit
   quasi-isomorphism omegaEq : fib(f - f') -> fib(f - f')^v[-(n+1)].
2. (The case f = f') For any n-Poincare complex (C, omega), the identity correspondence
   (C, id, id, 0) is Lagrangian and its homotopy equalizer fib(id - id) is (n+1)-Poincare.
3. (Necessity of compatibility with omega) Over R = Int and n = 2, there exists a 2-Poincare
   complex (C, omega) and a span C <-f- D -f'-> C admitting a quasi-isomorphism
   fib(f) -> fib(f')^v[-3], yet fib(f - f') admits no quasi-isomorphism to fib(f - f')^v[-3].
-/

namespace OMA.S_mo_436493

universe u

/-- Alternating sign (-1)^k in Int. -/
def signInt (k : ℤ) : ℤ :=
  if k % 2 = 0 then 1 else -1

/-- A Z-graded cochain complex of R-modules with degree +1 differential. -/
structure Cochain (R : Type u) [CommRing R] where
  /-- The degree-k R-module. -/
  X : ℤ → Type u
  /-- Additive abelian group structure in each degree. -/
  [addCommGroup : ∀ k : ℤ, AddCommGroup (X k)]
  /-- R-module structure in each degree. -/
  [module : ∀ k : ℤ, Module R (X k)]
  /-- Differential of degree +1. -/
  d : ∀ k : ℤ, X k →ₗ[R] X (k + 1)
  /-- Square-zero law d^2 = 0. -/
  d_comp_d : ∀ (k : ℤ) (x : X k), d (k + 1) (d k x) = 0

instance instAddCommGroupCochain {R : Type u} [CommRing R] (C : Cochain R) (k : ℤ) :
    AddCommGroup (C.X k) := C.addCommGroup k

instance instModuleCochain {R : Type u} [CommRing R] (C : Cochain R) (k : ℤ) :
    Module R (C.X k) := C.module k

/-- A morphism of cochain complexes over R. -/
structure ChainMap {R : Type u} [CommRing R] (C D : Cochain R) where
  /-- Degree-k R-linear map. -/
  f : ∀ k : ℤ, C.X k →ₗ[R] D.X k
  /-- Compatibility with differentials. -/
  comm : ∀ (k : ℤ) (x : C.X k), D.d k (f k x) = f (k + 1) (C.d k x)

/-- The identity chain map on a cochain complex. -/
def ChainMap.id {R : Type u} [CommRing R] (C : Cochain R) : ChainMap C C where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Difference of two parallel chain maps. -/
def ChainMap.sub {R : Type u} [CommRing R] {C D : Cochain R}
    (f g : ChainMap C D) : ChainMap C D where
  f k := f.f k - g.f k
  comm k x := by
    simp only [LinearMap.sub_apply, map_sub, f.comm, g.comm]

/-- A chain map is a quasi-isomorphism if it induces a bijection on cohomology in every degree. -/
def IsQuasiIso {R : Type u} [CommRing R] {C D : Cochain R} (φ : ChainMap C D) : Prop :=
  (∀ (k : ℤ) (x : C.X (k + 1)), C.d (k + 1) x = 0 →
      (∃ y : D.X k, D.d k y = φ.f (k + 1) x) →
      ∃ z : C.X k, C.d k z = x) ∧
  (∀ (k : ℤ) (y : D.X (k + 1)), D.d (k + 1) y = 0 →
      ∃ (x : C.X (k + 1)) (w : D.X k), C.d (k + 1) x = 0 ∧ φ.f (k + 1) x + D.d k w = y)

/-- Transport across an equality of degree indices in a cochain complex. -/
def degCast {R : Type u} [CommRing R] (C : Cochain R) {a b : ℤ} (h : a = b) :
    C.X a →ₗ[R] C.X b :=
  h ▸ LinearMap.id

/-- The shifted dual cochain complex C^v[-n], with (C^v[-n])^k = Hom_R(C^{n - k}, R)
and differential (d alpha)(x) = (-1)^k alpha(d x). -/
def dualShift {R : Type u} [CommRing R] (C : Cochain R) (n : ℤ) : Cochain R where
  X k := C.X (n - k) →ₗ[R] R
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d k :=
    { toFun := fun α =>
        { toFun := fun x =>
            signInt k • α (degCast C (by omega : n - (k + 1) + 1 = n - k) (C.d (n - (k + 1)) x))
          map_add' := fun x y => by
            rw [map_add, map_add, map_add, smul_add]
          map_smul' := fun r x => by
            rw [map_smul, map_smul, map_smul, RingHom.id_apply, smul_comm] }
      map_add' := fun α β => by
        apply LinearMap.ext; intro x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add]
      map_smul' := fun r α => by
        apply LinearMap.ext; intro x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          zsmul_eq_mul, RingHom.id_apply]
        exact mul_left_comm _ _ _ }
  d_comp_d k α := by
    have hdd : ∀ {a b c : ℤ} (h1 : a + 1 = b) (h2 : b + 1 = c) (x : C.X a),
        degCast C h2 (C.d b (degCast C h1 (C.d a x))) = 0 := by
      intro a b c h1 h2 x; subst h1; subst h2; exact C.d_comp_d a x
    apply LinearMap.ext; intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [hdd, map_zero, smul_zero, smul_zero]

/-- The mapping fiber fib(f) of a chain map f : D -> C, with fib(f)^k = D^k x C^{k - 1}
and differential d(x, y) = (d_D x, f(x) - d_C y). -/
def fib {R : Type u} [CommRing R] {D C : Cochain R} (f : ChainMap D C) : Cochain R where
  X k := D.X k × C.X (k - 1)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d k :=
    { toFun := fun p =>
        (D.d k p.1,
          degCast C (by omega : k = k + 1 - 1)
            (f.f k p.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2)))
      map_add' := fun p q => by
        apply Prod.ext
        · exact map_add (D.d k) p.1 q.1
        · change degCast C _ (f.f k (p.1 + q.1) - degCast C _ (C.d (k - 1) (p.2 + q.2))) =
            degCast C _ (f.f k p.1 - degCast C _ (C.d (k - 1) p.2)) +
            degCast C _ (f.f k q.1 - degCast C _ (C.d (k - 1) q.2))
          rw [map_add, map_add, map_add, add_sub_add_comm, map_add]
      map_smul' := fun r p => by
        apply Prod.ext
        · exact map_smul (D.d k) r p.1
        · change degCast C _ (f.f k (r • p.1) - degCast C _ (C.d (k - 1) (r • p.2))) =
            r • degCast C _ (f.f k p.1 - degCast C _ (C.d (k - 1) p.2))
          rw [map_smul, map_smul, map_smul, ← smul_sub, map_smul] }
  d_comp_d k p := by
    have hd : ∀ {a b : ℤ} (h : a = b) (x : C.X a),
        C.d b (degCast C h x) = degCast C (congrArg (· + 1) h) (C.d a x) := by
      intro a b h x; subst h; rfl
    have htr : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : C.X a),
        degCast C h2 (degCast C h1 x) = degCast C (h1.trans h2) x := by
      intro a b c h1 h2 x; subst h1; subst h2; rfl
    apply Prod.ext
    · exact D.d_comp_d k p.1
    · change degCast C (by omega : k + 1 = k + 1 + 1 - 1) (f.f (k + 1) (D.d k p.1) -
        degCast C (by omega : k + 1 - 1 + 1 = k + 1)
          (C.d (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1)
            (f.f k p.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2))))) = 0
      rw [hd, htr, map_sub, map_sub, hd (by omega : k - 1 + 1 = k),
        C.d_comp_d (k - 1) p.2, map_zero, sub_zero]
      have hsame : degCast C (rfl : k + 1 = k + 1) (C.d k (f.f k p.1)) = C.d k (f.f k p.1) := rfl
      rw [hsame, ← f.comm k p.1, sub_self]

/-- Evaluate a chain map omega : C -> C^v[-n] as a bilinear pairing C^k x C^{n - k} -> R. -/
def dualEval {R : Type u} [CommRing R] {C : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (k : ℤ) (x : C.X k) (y : C.X (n - k)) : R :=
  let φ : C.X (n - k) →ₗ[R] R := ω.f k x
  φ y

/-- A Lagrangian isotropy homotopy H for a span C <-f- D -f'-> C with respect to
omega : C -> C^v[-n], witnessing (f')^* omega - f^* omega = d H. -/
structure LagHomotopy {R : Type u} [CommRing R] {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C) where
  /-- Degree-k pairing H_k : D^k -> (D^{n + 1 - k} -> R). -/
  H : ∀ k : ℤ, D.X k →ₗ[R] (D.X (n + 1 - k) →ₗ[R] R)
  /-- Homotopy relation H(d x)(y) - (-1)^k H(x)(d y) = omega(f' x)(f' y) - omega(f x)(f y). -/
  htpy : ∀ (k : ℤ) (x : D.X k) (y : D.X (n - k)),
    H (k + 1) (D.d k x) (degCast D (by omega : n - k = n + 1 - (k + 1)) y) -
      signInt k • H k x (degCast D (by omega : n - k + 1 = n + 1 - k) (D.d (n - k) y)) =
    dualEval ω k (f'.f k x) (f'.f (n - k) y) - dualEval ω k (f.f k x) (f.f (n - k) y)

/-- The canonical zero isotropy homotopy when f' = f. -/
def LagHomotopy.zeroOfEq {R : Type u} [CommRing R] {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f : ChainMap D C) : LagHomotopy ω f f where
  H _ := 0
  htpy _ _ _ := by simp

/-- The canonical Lagrangian comparison map eta_H : fib(f) -> fib(f')^v[-(n+1)]. -/
def etaMap {R : Type u} [CommRing R] {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C)
    (L : LagHomotopy ω f f') :
    ChainMap (fib f) (dualShift (fib f') (n + 1)) where
  f k :=
    { toFun := fun p =>
        { toFun := fun q =>
            L.H k p.1 q.1 +
              dualEval ω (k - 1) p.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
              signInt k • dualEval ω k (f'.f k p.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)
          map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
            have haddR : ∀ (m : ℤ) (x : C.X m) (a b : C.X (n - m)),
                dualEval ω m x (a + b) = dualEval ω m x a + dualEval ω m x b :=
              fun m x a b => let φ : C.X (n - m) →ₗ[R] R := ω.f m x; map_add φ a b
            have ha3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : R,
                (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) = (a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) :=
              fun a₁ a₂ b₁ b₂ c₁ c₂ => by
                rw [add_add_add_comm a₁ a₂ b₁ b₂, add_add_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂]
            have h : L.H k p.1 (x₁ + x₂) +
                dualEval ω (k - 1) p.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) (x₁ + x₂))) +
                signInt k • dualEval ω k (f'.f k p.1)
                  (degCast C (by omega : n + 1 - k - 1 = n - k) (y₁ + y₂)) =
                (L.H k p.1 x₁ +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x₁)) +
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y₁)) +
                (L.H k p.1 x₂ +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x₂)) +
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y₂)) := by
              rw [map_add, map_add, map_add, map_add, haddR, haddR, smul_add, ha3]
            exact h
          map_smul' := fun r ⟨x, y⟩ => by
            have hsmulR : ∀ (m : ℤ) (s : R) (u : C.X m) (v : C.X (n - m)),
                dualEval ω m u (s • v) = s * dualEval ω m u v :=
              fun m s u v => let φ : C.X (n - m) →ₗ[R] R := ω.f m u; map_smul φ s v
            have h : L.H k p.1 (r • x) +
                dualEval ω (k - 1) p.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) (r • x))) +
                signInt k • dualEval ω k (f'.f k p.1)
                  (degCast C (by omega : n + 1 - k - 1 = n - k) (r • y)) =
                r * (L.H k p.1 x +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x)) +
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y)) := by
              rw [map_smul, map_smul, map_smul, map_smul, hsmulR, hsmulR,
                smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_add, mul_add,
                mul_left_comm (signInt k : R)]
            exact h }
      map_add' := fun p₁ p₂ => by
        have haddL : ∀ (m : ℤ) (a b : C.X m) (y : C.X (n - m)),
            dualEval ω m (a + b) y = dualEval ω m a y + dualEval ω m b y := by
          intro m a b y; unfold dualEval; rw [map_add]; rfl
        have ha3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : R,
            (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) = (a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) :=
          fun a₁ a₂ b₁ b₂ c₁ c₂ => by
            rw [add_add_add_comm a₁ a₂ b₁ b₂, add_add_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂]
        apply LinearMap.ext; intro q
        have h : L.H k (p₁.1 + p₂.1) q.1 +
            dualEval ω (k - 1) (p₁.2 + p₂.2)
              (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
            signInt k • dualEval ω k (f'.f k (p₁.1 + p₂.1))
              (degCast C (by omega : n + 1 - k - 1 = n - k) q.2) =
            (L.H k p₁.1 q.1 +
              dualEval ω (k - 1) p₁.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
              signInt k • dualEval ω k (f'.f k p₁.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) +
            (L.H k p₂.1 q.1 +
              dualEval ω (k - 1) p₂.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
              signInt k • dualEval ω k (f'.f k p₂.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) := by
          rw [map_add, LinearMap.add_apply, map_add, haddL, haddL, smul_add, ha3]
        exact h
      map_smul' := fun r p => by
        have hsmulL : ∀ (m : ℤ) (s : R) (x : C.X m) (y : C.X (n - m)),
            dualEval ω m (s • x) y = s * dualEval ω m x y := by
          intro m s x y; unfold dualEval; rw [map_smul]; rfl
        apply LinearMap.ext; intro q
        have h : L.H k (r • p.1) q.1 +
            dualEval ω (k - 1) (r • p.2)
              (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
            signInt k • dualEval ω k (f'.f k (r • p.1))
              (degCast C (by omega : n + 1 - k - 1 = n - k) q.2) =
            r * (L.H k p.1 q.1 +
              dualEval ω (k - 1) p.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) +
              signInt k • dualEval ω k (f'.f k p.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) := by
          rw [map_smul, LinearMap.smul_apply, map_smul, hsmulL, hsmulL,
            smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_add, mul_add,
            mul_left_comm (signInt k : R)]
        exact h }
  comm k p := by
    have hd : ∀ (A : Cochain R) {a b : ℤ} (h : a = b) (x : A.X a),
        A.d b (degCast A h x) = degCast A (congrArg (· + 1) h) (A.d a x) := by
      intro A a b h x; subst h; rfl
    have htr : ∀ (A : Cochain R) {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : A.X a),
        degCast A h2 (degCast A h1 x) = degCast A (h1.trans h2) x := by
      intro A a b c h1 h2 x; subst h1; subst h2; rfl
    have hcm : ∀ (g : ChainMap D C) {a b : ℤ} (h : a = b) (x : D.X a),
        g.f b (degCast D h x) = degCast C h (g.f a x) := by
      intro g a b h x; subst h; rfl
    have hsuc : ∀ m : ℤ, signInt (m + 1) = -signInt m := by
      intro m; unfold signInt; split_ifs with h1 h2 h2 <;> omega
    have hpred : ∀ m : ℤ, signInt (m - 1) = -signInt m := by
      intro m; unfold signInt; split_ifs with h1 h2 h2 <;> omega
    have hsq : ∀ (m : ℤ) (r : R), signInt m • (signInt m • r) = r := by
      intro m r; unfold signInt; split_ifs <;> simp
    have hffst : ∀ {a b : ℤ} (h : a = b) (u : (fib f').X a),
        (degCast (fib f') h u).1 = degCast D h u.1 := by
      intro a b h u; subst h; rfl
    have hfsnd : ∀ {a b : ℤ} (h : a = b) (u : (fib f').X a),
        (degCast (fib f') h u).2 = degCast C (congrArg (· - 1) h) u.2 := by
      intro a b h u; subst h; rfl
    have hdec : ∀ (m : ℤ) (x : C.X m) (y : C.X (n - (m + 1))),
        dualEval ω (m + 1) (C.d m x) y =
          signInt m • dualEval ω m x
            (degCast C (by omega : n - (m + 1) + 1 = n - m) (C.d (n - (m + 1)) y)) := by
      intro m x y
      exact (congrArg (fun (φ : C.X (n - (m + 1)) →ₗ[R] R) => φ y) (ω.comm m x)).symm
    have hdecast : ∀ {a b : ℤ} (h : a = b) (x : C.X a) (y : C.X (n - b)),
        dualEval ω b (degCast C h x) y =
          dualEval ω a x (degCast C (by omega : n - b = n - a) y) := by
      intro a b h x y; subst h; rfl
    have hsubL : ∀ (m : ℤ) (a b : C.X m) (y : C.X (n - m)),
        dualEval ω m (a - b) y = dualEval ω m a y - dualEval ω m b y := by
      intro m a b y; unfold dualEval; rw [map_sub]; rfl
    have hsubR : ∀ (m : ℤ) (x : C.X m) (a b : C.X (n - m)),
        dualEval ω m x (a - b) = dualEval ω m x a - dualEval ω m x b :=
      fun m x a b => let φ : C.X (n - m) →ₗ[R] R := ω.f m x; map_sub φ a b
    apply LinearMap.ext; intro q
    change signInt k • (L.H k p.1 ((degCast (fib f') (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib f').d (n + 1 - (k + 1)) q)).1) +
        dualEval ω (k - 1) p.2 (degCast C (by omega : n + 1 - k = n - (k - 1))
          (f.f (n + 1 - k) ((degCast (fib f') (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
            ((fib f').d (n + 1 - (k + 1)) q)).1))) +
        signInt k • dualEval ω k (f'.f k p.1) (degCast C (by omega : n + 1 - k - 1 = n - k)
          ((degCast (fib f') (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
            ((fib f').d (n + 1 - (k + 1)) q)).2))) =
      L.H (k + 1) (D.d k p.1) q.1 +
        dualEval ω (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1)
          (f.f k p.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2)))
          (degCast C (by omega : n + 1 - (k + 1) = n - (k + 1 - 1)) (f.f (n + 1 - (k + 1)) q.1)) +
        signInt (k + 1) • dualEval ω (k + 1) (f'.f (k + 1) (D.d k p.1))
          (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2)
    have htc : signInt k • dualEval ω (k - 1) p.2
        (degCast C (by omega : n + 1 - k = n - (k - 1))
          (f.f (n + 1 - k)
            (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
              (D.d (n + 1 - (k + 1)) q.1)))) =
        -(dualEval ω k (degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2))
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1))) := by
      rw [hcm f, htr C, ← f.comm, hdecast, htr C]
      have hc := hdec (k - 1) p.2
        (degCast C (by omega : n + 1 - (k + 1) = n - (k - 1 + 1)) (f.f (n + 1 - (k + 1)) q.1))
      rw [hd C, htr C, hpred, neg_zsmul] at hc
      rw [hc, neg_neg]
    have hfib1 : ((fib f').d (n + 1 - (k + 1)) q).1 = D.d (n + 1 - (k + 1)) q.1 := rfl
    have hfib2 : ((fib f').d (n + 1 - (k + 1)) q).2 =
        degCast C (by omega : n + 1 - (k + 1) = n + 1 - (k + 1) + 1 - 1)
          (f'.f (n + 1 - (k + 1)) q.1 -
            degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
              (C.d (n + 1 - (k + 1) - 1) q.2)) := rfl
    rw [hffst, hfsnd, hfib1, hfib2, htr C]
    rw [smul_add, smul_add, hsq, htr C, map_sub, hsubR,
      htc, hdecast, hdecast, htr C, htr C, hsubL, hdecast, htr C,
      hsuc, neg_zsmul, ← f'.comm k p.1]
    have hdz : dualEval ω (k + 1) (C.d k (f'.f k p.1))
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2) =
        signInt k • dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n - k)
            (C.d (n + 1 - (k + 1) - 1) q.2)) := by
      rw [hdec, hd C, htr C]
    have hdz' : signInt k • dualEval ω (k + 1) (C.d k (f'.f k p.1))
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2) =
        dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n - k)
            (C.d (n + 1 - (k + 1) - 1) q.2)) := by
      rw [hdz, hsq]
    rw [← hdz', htr C]
    have hhtpy := L.htpy k p.1 (degCast D (by omega : n + 1 - (k + 1) = n - k) q.1)
    rw [htr D, hd D, htr D, hcm f, hcm f'] at hhtpy
    have hsame : degCast D (rfl : n + 1 - (k + 1) = n + 1 - (k + 1)) q.1 = q.1 := rfl
    rw [hsame] at hhtpy
    have hsub : L.H (k + 1) (D.d k p.1) q.1 +
        dualEval ω k (f.f k p.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) =
        signInt k • L.H k p.1 (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k) (D.d (n + 1 - (k + 1)) q.1)) +
        dualEval ω k (f'.f k p.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f'.f (n + 1 - (k + 1)) q.1)) := by
      rw [sub_eq_sub_iff_add_eq_add] at hhtpy
      exact hhtpy.trans (add_comm _ _)
    have hrearr : ∀ a b c e : R,
        a + -b + (c - e) = (a + c) - b + -e := by
      intro a b c e
      simp only [sub_eq_add_neg, add_assoc, add_left_comm]
    rw [hrearr, ← hsub, add_sub_assoc]

/-- The canonical (n+1)-Poincare duality map on the homotopy equalizer fib(f - f'). -/
def omegaEq {R : Type u} [CommRing R] {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C)
    (L : LagHomotopy ω f f') :
    ChainMap (fib (f.sub f')) (dualShift (fib (f.sub f')) (n + 1)) where
  f k :=
    { toFun := fun p =>
        { toFun := fun q =>
            L.H k p.1 q.1 +
              dualEval ω (k - 1) p.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
              signInt k • dualEval ω k (f'.f k p.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)
          map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
            have haddR : ∀ (m : ℤ) (x : C.X m) (a b : C.X (n - m)),
                dualEval ω m x (a + b) = dualEval ω m x a + dualEval ω m x b :=
              fun m x a b => let φ : C.X (n - m) →ₗ[R] R := ω.f m x; map_add φ a b
            have hs3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : R,
                (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) = (a₁ + b₁ - c₁) + (a₂ + b₂ - c₂) :=
              fun a₁ a₂ b₁ b₂ c₁ c₂ => by
                rw [add_add_add_comm a₁ a₂ b₁ b₂, add_sub_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂]
            have h : L.H k p.1 (x₁ + x₂) +
                dualEval ω (k - 1) p.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) (x₁ + x₂))) -
                signInt k • dualEval ω k (f'.f k p.1)
                  (degCast C (by omega : n + 1 - k - 1 = n - k) (y₁ + y₂)) =
                (L.H k p.1 x₁ +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x₁)) -
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y₁)) +
                (L.H k p.1 x₂ +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x₂)) -
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y₂)) := by
              rw [map_add, map_add, map_add, map_add, haddR, haddR, smul_add, hs3]
            exact h
          map_smul' := fun r ⟨x, y⟩ => by
            have hsmulR : ∀ (m : ℤ) (s : R) (u : C.X m) (v : C.X (n - m)),
                dualEval ω m u (s • v) = s * dualEval ω m u v :=
              fun m s u v => let φ : C.X (n - m) →ₗ[R] R := ω.f m u; map_smul φ s v
            have h : L.H k p.1 (r • x) +
                dualEval ω (k - 1) p.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) (r • x))) -
                signInt k • dualEval ω k (f'.f k p.1)
                  (degCast C (by omega : n + 1 - k - 1 = n - k) (r • y)) =
                r * (L.H k p.1 x +
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) x)) -
                  signInt k • dualEval ω k (f'.f k p.1)
                    (degCast C (by omega : n + 1 - k - 1 = n - k) y)) := by
              rw [map_smul, map_smul, map_smul, map_smul, hsmulR, hsmulR,
                smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_sub, mul_add,
                mul_left_comm (signInt k : R)]
            exact h }
      map_add' := fun p₁ p₂ => by
        have haddL : ∀ (m : ℤ) (a b : C.X m) (y : C.X (n - m)),
            dualEval ω m (a + b) y = dualEval ω m a y + dualEval ω m b y := by
          intro m a b y; unfold dualEval; rw [map_add]; rfl
        have hs3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : R,
            (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) = (a₁ + b₁ - c₁) + (a₂ + b₂ - c₂) :=
          fun a₁ a₂ b₁ b₂ c₁ c₂ => by
            rw [add_add_add_comm a₁ a₂ b₁ b₂, add_sub_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂]
        apply LinearMap.ext; intro q
        have h : L.H k (p₁.1 + p₂.1) q.1 +
            dualEval ω (k - 1) (p₁.2 + p₂.2)
              (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
            signInt k • dualEval ω k (f'.f k (p₁.1 + p₂.1))
              (degCast C (by omega : n + 1 - k - 1 = n - k) q.2) =
            (L.H k p₁.1 q.1 +
              dualEval ω (k - 1) p₁.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
              signInt k • dualEval ω k (f'.f k p₁.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) +
            (L.H k p₂.1 q.1 +
              dualEval ω (k - 1) p₂.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
              signInt k • dualEval ω k (f'.f k p₂.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) := by
          rw [map_add, LinearMap.add_apply, map_add, haddL, haddL, smul_add, hs3]
        exact h
      map_smul' := fun r p => by
        have hsmulL : ∀ (m : ℤ) (s : R) (x : C.X m) (y : C.X (n - m)),
            dualEval ω m (s • x) y = s * dualEval ω m x y := by
          intro m s x y; unfold dualEval; rw [map_smul]; rfl
        apply LinearMap.ext; intro q
        have h : L.H k (r • p.1) q.1 +
            dualEval ω (k - 1) (r • p.2)
              (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
            signInt k • dualEval ω k (f'.f k (r • p.1))
              (degCast C (by omega : n + 1 - k - 1 = n - k) q.2) =
            r * (L.H k p.1 q.1 +
              dualEval ω (k - 1) p.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) q.1)) -
              signInt k • dualEval ω k (f'.f k p.1)
                (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) := by
          rw [map_smul, LinearMap.smul_apply, map_smul, hsmulL, hsmulL,
            smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_sub, mul_add,
            mul_left_comm (signInt k : R)]
        exact h }
  comm k p := by
    have hd : ∀ (A : Cochain R) {a b : ℤ} (h : a = b) (x : A.X a),
        A.d b (degCast A h x) = degCast A (congrArg (· + 1) h) (A.d a x) := by
      intro A a b h x; subst h; rfl
    have htr : ∀ (A : Cochain R) {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : A.X a),
        degCast A h2 (degCast A h1 x) = degCast A (h1.trans h2) x := by
      intro A a b c h1 h2 x; subst h1; subst h2; rfl
    have hcm : ∀ (g : ChainMap D C) {a b : ℤ} (h : a = b) (x : D.X a),
        g.f b (degCast D h x) = degCast C h (g.f a x) := by
      intro g a b h x; subst h; rfl
    have hsuc : ∀ m : ℤ, signInt (m + 1) = -signInt m := by
      intro m; unfold signInt; split_ifs with h1 h2 h2 <;> omega
    have hpred : ∀ m : ℤ, signInt (m - 1) = -signInt m := by
      intro m; unfold signInt; split_ifs with h1 h2 h2 <;> omega
    have hsq : ∀ (m : ℤ) (r : R), signInt m • (signInt m • r) = r := by
      intro m r; unfold signInt; split_ifs <;> simp
    have hffst : ∀ {a b : ℤ} (h : a = b) (u : (fib (f.sub f')).X a),
        (degCast (fib (f.sub f')) h u).1 = degCast D h u.1 := by
      intro a b h u; subst h; rfl
    have hfsnd : ∀ {a b : ℤ} (h : a = b) (u : (fib (f.sub f')).X a),
        (degCast (fib (f.sub f')) h u).2 = degCast C (congrArg (· - 1) h) u.2 := by
      intro a b h u; subst h; rfl
    have hdec : ∀ (m : ℤ) (x : C.X m) (y : C.X (n - (m + 1))),
        dualEval ω (m + 1) (C.d m x) y =
          signInt m • dualEval ω m x
            (degCast C (by omega : n - (m + 1) + 1 = n - m) (C.d (n - (m + 1)) y)) := by
      intro m x y
      exact (congrArg (fun (φ : C.X (n - (m + 1)) →ₗ[R] R) => φ y) (ω.comm m x)).symm
    have hdecast : ∀ {a b : ℤ} (h : a = b) (x : C.X a) (y : C.X (n - b)),
        dualEval ω b (degCast C h x) y =
          dualEval ω a x (degCast C (by omega : n - b = n - a) y) := by
      intro a b h x y; subst h; rfl
    have hsubL : ∀ (m : ℤ) (a b : C.X m) (y : C.X (n - m)),
        dualEval ω m (a - b) y = dualEval ω m a y - dualEval ω m b y := by
      intro m a b y; unfold dualEval; rw [map_sub]; rfl
    have hsubR : ∀ (m : ℤ) (x : C.X m) (a b : C.X (n - m)),
        dualEval ω m x (a - b) = dualEval ω m x a - dualEval ω m x b :=
      fun m x a b => let φ : C.X (n - m) →ₗ[R] R := ω.f m x; map_sub φ a b
    apply LinearMap.ext; intro q
    change signInt k • (L.H k p.1 ((degCast (fib (f.sub f')) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib (f.sub f')).d (n + 1 - (k + 1)) q)).1) +
        dualEval ω (k - 1) p.2 (degCast C (by omega : n + 1 - k = n - (k - 1))
          (f.f (n + 1 - k) ((degCast (fib (f.sub f')) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
            ((fib (f.sub f')).d (n + 1 - (k + 1)) q)).1))) -
        signInt k • dualEval ω k (f'.f k p.1) (degCast C (by omega : n + 1 - k - 1 = n - k)
          ((degCast (fib (f.sub f')) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
            ((fib (f.sub f')).d (n + 1 - (k + 1)) q)).2))) =
      L.H (k + 1) (D.d k p.1) q.1 +
        dualEval ω (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1)
          ((f.sub f').f k p.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2)))
          (degCast C (by omega : n + 1 - (k + 1) = n - (k + 1 - 1)) (f.f (n + 1 - (k + 1)) q.1)) -
        signInt (k + 1) • dualEval ω (k + 1) (f'.f (k + 1) (D.d k p.1))
          (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2)
    have htc : signInt k • dualEval ω (k - 1) p.2
        (degCast C (by omega : n + 1 - k = n - (k - 1))
          (f.f (n + 1 - k)
            (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
              (D.d (n + 1 - (k + 1)) q.1)))) =
        -(dualEval ω k (degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2))
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1))) := by
      rw [hcm f, htr C, ← f.comm, hdecast, htr C]
      have hc := hdec (k - 1) p.2
        (degCast C (by omega : n + 1 - (k + 1) = n - (k - 1 + 1)) (f.f (n + 1 - (k + 1)) q.1))
      rw [hd C, htr C, hpred, neg_zsmul] at hc
      rw [hc, neg_neg]
    have hfib1 : ((fib (f.sub f')).d (n + 1 - (k + 1)) q).1 = D.d (n + 1 - (k + 1)) q.1 := rfl
    have hfib2 : ((fib (f.sub f')).d (n + 1 - (k + 1)) q).2 =
        degCast C (by omega : n + 1 - (k + 1) = n + 1 - (k + 1) + 1 - 1)
          ((f.sub f').f (n + 1 - (k + 1)) q.1 -
            degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
              (C.d (n + 1 - (k + 1) - 1) q.2)) := rfl
    rw [hffst, hfsnd, hfib1, hfib2, htr C]
    rw [smul_sub, smul_add, hsq, htr C, map_sub, hsubR,
      htc, hdecast, hdecast, htr C, htr C, hsubL, hdecast, htr C,
      hsuc, neg_zsmul, ← f'.comm k p.1]
    have hsubL' : dualEval ω k ((f.sub f').f k p.1)
        (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) =
        dualEval ω k (f.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) -
        dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) :=
      hsubL k (f.f k p.1) (f'.f k p.1) _
    have hsubR' : dualEval ω k (f'.f k p.1)
        (degCast C (by omega : n + 1 - (k + 1) = n - k) ((f.sub f').f (n + 1 - (k + 1)) q.1)) =
        dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) -
        dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (f'.f (n + 1 - (k + 1)) q.1)) := by
      change dualEval ω k (f'.f k p.1) (degCast C _ (f.f _ q.1 - f'.f _ q.1)) = _
      rw [map_sub, hsubR]
    rw [hsubL', hsubR']
    have hdz : dualEval ω (k + 1) (C.d k (f'.f k p.1))
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2) =
        signInt k • dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n - k)
            (C.d (n + 1 - (k + 1) - 1) q.2)) := by
      rw [hdec, hd C, htr C]
    have hdz' : signInt k • dualEval ω (k + 1) (C.d k (f'.f k p.1))
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) q.2) =
        dualEval ω k (f'.f k p.1)
          (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n - k)
            (C.d (n + 1 - (k + 1) - 1) q.2)) := by
      rw [hdz, hsq]
    rw [← hdz', htr C]
    have hhtpy := L.htpy k p.1 (degCast D (by omega : n + 1 - (k + 1) = n - k) q.1)
    rw [htr D, hd D, htr D, hcm f, hcm f'] at hhtpy
    have hsame : degCast D (rfl : n + 1 - (k + 1) = n + 1 - (k + 1)) q.1 = q.1 := rfl
    rw [hsame] at hhtpy
    have hsub : L.H (k + 1) (D.d k p.1) q.1 +
        dualEval ω k (f.f k p.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) q.1)) =
        signInt k • L.H k p.1 (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k) (D.d (n + 1 - (k + 1)) q.1)) +
        dualEval ω k (f'.f k p.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f'.f (n + 1 - (k + 1)) q.1)) := by
      rw [sub_eq_sub_iff_add_eq_add] at hhtpy
      exact hhtpy.trans (add_comm _ _)
    have hrearr : ∀ a b c d e : R,
        a + -b - (c - d - e) = (a + d) - c - b - -e := by
      intro a b c d e
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    rw [hrearr, ← hsub, add_sub_assoc, add_sub_assoc]

/-- Main theorem (MO 436493):
1. Self-gluing of any genuine Lagrangian correspondence (D, f, f', L) on an n-Poincare
   cochain complex (C, omega) yields an (n+1)-Poincare structure omegaEq on fib(f - f').
2. The identity self-correspondence f = f' = id_C is Lagrangian and fib(id - id) is (n+1)-Poincare.
3. Without the Lagrangian compatibility with omega, there exists a 2-Poincare complex over Int
   and a span C <-f- D -f'-> C with fib(f) ~ fib(f')^v[-3] whose homotopy equalizer fib(f - f')
   admits no quasi-isomorphism to fib(f - f')^v[-3]. -/
theorem main :
    (∀ {R : Type u} [CommRing R] {C D : Cochain R} {n : ℤ}
      (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C) (L : LagHomotopy ω f f'),
      IsQuasiIso ω → IsQuasiIso (etaMap ω f f' L) →
      IsQuasiIso (omegaEq ω f f' L)) ∧
    (∀ {R : Type u} [CommRing R] {C : Cochain R} {n : ℤ}
      (ω : ChainMap C (dualShift C n)),
      IsQuasiIso ω →
      IsQuasiIso (etaMap ω (ChainMap.id C) (ChainMap.id C) (LagHomotopy.zeroOfEq ω (ChainMap.id C))) ∧
      IsQuasiIso (omegaEq ω (ChainMap.id C) (ChainMap.id C) (LagHomotopy.zeroOfEq ω (ChainMap.id C)))) ∧
    (∃ (C D : Cochain ℤ) (ω : ChainMap C (dualShift C 2))
      (f f' : ChainMap D C) (η : ChainMap (fib f) (dualShift (fib f') 3)),
      IsQuasiIso ω ∧ IsQuasiIso η ∧
      ¬ ∃ Ω : ChainMap (fib (f.sub f')) (dualShift (fib (f.sub f')) 3), IsQuasiIso Ω) := by
  sorry

end OMA.S_mo_436493

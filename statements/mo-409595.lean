/-
Formalization of MathOverflow 409595 (Alexander Braverman):
"Quantum groups at small roots of 1"

We formalize Lusztig's divided-power quantum group U_ζ^Lus(sl_2) at a primitive
4th root of unity ζ (ζ² = -1, corresponding to q = ζ² = -1) over an arbitrary
field k of characteristic 0, together with:
  1. Classical finite-dimensional U(sl_2)-modules V(a) and the Lusztig Frobenius
     pullback L(2a) = Fr*(V(a)) (even-weight / K² = 1 block), plus the odd-weight
     Steinberg simples L(2a+1) = L(1) ⊗ Fr*(V(a)) (K² = -1 block);
  2. Irreducibility, pairwise non-isomorphism, and full faithfulness of Fr* on
     Hom between irreducibles;
  3. Non-semisimplicity and non-equivalence of Fr*: explicit non-split Weyl and
     dual-Weyl extensions 0 → L(2(a-1)) → Δ(2a) → L(2a) → 0 and
     0 → L(2(a+1)) → ∇(2a+2) → L(2a) → 0;
  4. Complete determination of Yoneda Ext¹ between all irreducibles:
     - In the Lusztig Frobenius block:
         dim_k Ext¹(L(2a), L(2b)) = 1 if |a - b| = 1, and 0 otherwise,
       with every extension for |a - b| = 1 equivalent to a unique scalar
       multiple of the canonical Weyl / dual-Weyl extension;
     - For any Steinberg simple L(2a+1): all Ext¹ with any simple module vanish.
-/

import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_409595

/-!
## 1. Characteristic Zero and Finite-Dimensional Vector Space Primitives
-/

/-- Characteristic zero over a field k: every positive natural number is nonzero in k. -/
def IsCharZeroField (k : Type) [Field k] : Prop :=
  ∀ n : Nat, ((n + 1 : Nat) : k) ≠ 0

/-- Pointwise vector addition on k^n. -/
def vAdd {k : Type} [Field k] {n : Nat} (u v : Fin n → k) : Fin n → k :=
  fun i => u i + v i

/-- Pointwise vector subtraction on k^n. -/
def vSub {k : Type} [Field k] {n : Nat} (u v : Fin n → k) : Fin n → k :=
  fun i => u i - v i

/-- Pointwise scalar multiplication on k^n. -/
def vSmul {k : Type} [Field k] {n : Nat} (c : k) (v : Fin n → k) : Fin n → k :=
  fun i => c * v i

/-- k-linearity of a map between coordinate vector spaces k^m → k^n. -/
def IsKLinear {k : Type} [Field k] {m n : Nat}
    (f : (Fin m → k) → (Fin n → k)) : Prop :=
  (∀ u v, f (vAdd u v) = vAdd (f u) (f v)) ∧
  (∀ c v, f (vSmul c v) = vSmul c (f v))

/-- Alternating sign (-1)^a in a field k. -/
def altSign {k : Type} [Field k] (a : Nat) : k :=
  if a % 2 = 0 then 1 else -1

/-!
## 2. Classical U(sl_2) Modules and Irreducible Representations V(a)
-/

/-- A finite-dimensional representation of U(sl_2) on k^n. -/
structure Sl2Mod (k : Type) [Field k] (n : Nat) where
  opE : (Fin n → k) → (Fin n → k)
  opF : (Fin n → k) → (Fin n → k)
  opH : (Fin n → k) → (Fin n → k)
  linE : IsKLinear opE
  linF : IsKLinear opF
  linH : IsKLinear opH
  rel_EF : ∀ v, vSub (opE (opF v)) (opF (opE v)) = opH v
  rel_HE : ∀ v, vSub (opH (opE v)) (opE (opH v)) = vSmul (1 + 1) (opE v)
  rel_HF : ∀ v, vSub (opH (opF v)) (opF (opH v)) = vSmul (-(1 + 1)) (opF v)

/-- A U(sl_2)-module homomorphism. -/
structure Sl2Hom {k : Type} [Field k] {m n : Nat}
    (M : Sl2Mod k m) (N : Sl2Mod k n) where
  toFun : (Fin m → k) → (Fin n → k)
  lin : IsKLinear toFun
  commE : ∀ v, toFun (M.opE v) = N.opE (toFun v)
  commF : ∀ v, toFun (M.opF v) = N.opF (toFun v)
  commH : ∀ v, toFun (M.opH v) = N.opH (toFun v)

/-- Raising operator e on the classical (a+1)-dimensional sl_2-irrep V(a).
    In basis v_0, ..., v_a: e(v_r) = (a - r + 1) v_{r-1}, so
    (e v)_i = (a - i) * v_{i+1} for i < a. -/
def sl2IrrepE (k : Type) [Field k] (a : Nat) (v : Fin (a + 1) → k) : Fin (a + 1) → k :=
  fun i =>
    if h : i.val + 1 < a + 1 then
      ((a - i.val : Nat) : k) * v ⟨i.val + 1, h⟩
    else 0

/-- Lowering operator f on V(a): f(v_r) = (r + 1) v_{r+1}, so
    (f v)_i = i * v_{i-1} for i > 0. -/
def sl2IrrepF (k : Type) [Field k] (a : Nat) (v : Fin (a + 1) → k) : Fin (a + 1) → k :=
  fun i =>
    if h : 0 < i.val then
      ((i.val : Nat) : k) * v ⟨i.val - 1, by omega⟩
    else 0

/-- Cartan operator h on V(a): h(v_r) = (a - 2r) v_r. -/
def sl2IrrepH (k : Type) [Field k] (a : Nat) (v : Fin (a + 1) → k) : Fin (a + 1) → k :=
  fun i => (((a : Nat) : k) - (1 + 1) * ((i.val : Nat) : k)) * v i

/-- Predicate asserting that M is the classical (a+1)-dimensional irreducible U(sl_2)-module V(a). -/
def IsSl2Irrep {k : Type} [Field k] (a : Nat) (M : Sl2Mod k (a + 1)) : Prop :=
  (∀ v, M.opE v = sl2IrrepE k a v) ∧
  (∀ v, M.opF v = sl2IrrepF k a v) ∧
  (∀ v, M.opH v = sl2IrrepH k a v)

/-!
## 3. Lusztig Divided-Power Quantum Group U_ζ^Lus(sl_2) at ζ² = -1 (q = -1)
-/

/-- A finite-dimensional module over Lusztig's divided-power quantum group
    U_ζ^Lus(sl_2) at a primitive 4th root of unity ζ (ζ² = -1, q = ζ² = -1),
    with generators E, F, E^(2), F^(2), K, K⁻¹, and Cartan operator H = K²[E^(2), F^(2)]. -/
structure LusMod (k : Type) [Field k] (ζ : k) (n : Nat) where
  opE : (Fin n → k) → (Fin n → k)
  opF : (Fin n → k) → (Fin n → k)
  opE2 : (Fin n → k) → (Fin n → k)
  opF2 : (Fin n → k) → (Fin n → k)
  opK : (Fin n → k) → (Fin n → k)
  opKinv : (Fin n → k) → (Fin n → k)
  opH : (Fin n → k) → (Fin n → k)
  linE : IsKLinear opE
  linF : IsKLinear opF
  linE2 : IsKLinear opE2
  linF2 : IsKLinear opF2
  linK : IsKLinear opK
  linKinv : IsKLinear opKinv
  linH : IsKLinear opH
  rel_KKinv : ∀ v, opK (opKinv v) = v
  rel_KinvK : ∀ v, opKinv (opK v) = v
  rel_K4 : ∀ v, opK (opK (opK (opK v))) = v
  rel_E_sq : ∀ v, opE (opE v) = fun _ => 0
  rel_F_sq : ∀ v, opF (opF v) = fun _ => 0
  rel_KE : ∀ v, opK (opE v) = vSmul (-1) (opE (opK v))
  rel_KF : ∀ v, opK (opF v) = vSmul (-1) (opF (opK v))
  rel_KE2 : ∀ v, opK (opE2 v) = opE2 (opK v)
  rel_KF2 : ∀ v, opK (opF2 v) = opF2 (opK v)
  rel_EF : ∀ v, vSmul ((1 + 1) * ζ) (vSub (opE (opF v)) (opF (opE v))) =
                vSub (opK v) (opKinv v)
  rel_E2E : ∀ v, opE2 (opE v) = opE (opE2 v)
  rel_F2F : ∀ v, opF2 (opF v) = opF (opF2 v)
  rel_E2F : ∀ v, vSmul (1 + 1) (vSub (opE2 (opF v)) (opF (opE2 v))) =
                 vSmul (-1) (vAdd (opK (opE v)) (opKinv (opE v)))
  rel_F2E : ∀ v, vSmul (1 + 1) (vSub (opF2 (opE v)) (opE (opF2 v))) =
                 vAdd (opF (opK v)) (opF (opKinv v))
  rel_H_def : ∀ v, opH v = opK (opK (vSub (opE2 (opF2 v)) (opF2 (opE2 v))))
  rel_HE2 : ∀ v, vSub (opH (opE2 v)) (opE2 (opH v)) = vSmul (1 + 1) (opE2 v)
  rel_HF2 : ∀ v, vSub (opH (opF2 v)) (opF2 (opH v)) = vSmul (-(1 + 1)) (opF2 v)
  rel_HE : ∀ v, vSmul (1 + 1) (vSub (opH (opE v)) (opE (opH v))) =
                vAdd (opE v) (opK (opK (opE v)))
  rel_HF : ∀ v, vSmul (1 + 1) (vSub (opH (opF v)) (opF (opH v))) =
                vSmul (-1) (vAdd (opF v) (opK (opK (opF v))))

/-- A U_ζ^Lus(sl_2)-module homomorphism. -/
structure LusHom {k : Type} [Field k] {ζ : k} {m n : Nat}
    (M : LusMod k ζ m) (N : LusMod k ζ n) where
  toFun : (Fin m → k) → (Fin n → k)
  lin : IsKLinear toFun
  commE : ∀ v, toFun (M.opE v) = N.opE (toFun v)
  commF : ∀ v, toFun (M.opF v) = N.opF (toFun v)
  commE2 : ∀ v, toFun (M.opE2 v) = N.opE2 (toFun v)
  commF2 : ∀ v, toFun (M.opF2 v) = N.opF2 (toFun v)
  commK : ∀ v, toFun (M.opK v) = N.opK (toFun v)
  commKinv : ∀ v, toFun (M.opKinv v) = N.opKinv (toFun v)
  commH : ∀ v, toFun (M.opH v) = N.opH (toFun v)

/-- Isomorphism of U_ζ^Lus(sl_2)-modules. -/
def LusIso {k : Type} [Field k] {ζ : k} {m n : Nat}
    (M : LusMod k ζ m) (N : LusMod k ζ n) : Prop :=
  ∃ (f : LusHom M N) (g : LusHom N M),
    (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y)

/-- A U_ζ^Lus(sl_2)-submodule of M is a k-linear subspace closed under all seven generators. -/
def IsLusSubmod {k : Type} [Field k] {ζ : k} {n : Nat}
    (M : LusMod k ζ n) (W : (Fin n → k) → Prop) : Prop :=
  W (fun _ => 0) ∧
  (∀ u v, W u → W v → W (vAdd u v)) ∧
  (∀ c v, W v → W (vSmul c v)) ∧
  (∀ v, W v → W (M.opE v)) ∧
  (∀ v, W v → W (M.opF v)) ∧
  (∀ v, W v → W (M.opE2 v)) ∧
  (∀ v, W v → W (M.opF2 v)) ∧
  (∀ v, W v → W (M.opK v)) ∧
  (∀ v, W v → W (M.opKinv v)) ∧
  (∀ v, W v → W (M.opH v))

/-- Irreducibility (simplicity) of a U_ζ^Lus(sl_2)-module: nonzero dimension and no
    proper nonzero submodules. -/
def IsIrredLusMod {k : Type} [Field k] {ζ : k} {n : Nat}
    (M : LusMod k ζ n) : Prop :=
  0 < n ∧
  ∀ W, IsLusSubmod M W → (∀ v, W v → v = fun _ => 0) ∨ (∀ v, W v)

/-!
## 4. Lusztig Frobenius Pullback L(2a), Steinberg Simples L(2a+1), and Canonical Extensions
-/

/-- Predicate asserting that M is the Lusztig Frobenius pullback L(2a) = Fr*(V(a))
    in the even-weight (K² = 1) block. -/
def IsFrobPullback {k : Type} [Field k] {ζ : k} (a : Nat)
    (M : LusMod k ζ (a + 1)) : Prop :=
  (∀ v, M.opE v = fun _ => 0) ∧
  (∀ v, M.opF v = fun _ => 0) ∧
  (∀ v, M.opE2 v = sl2IrrepE k a v) ∧
  (∀ v, M.opF2 v = sl2IrrepF k a v) ∧
  (∀ v, M.opK v = vSmul (altSign a) v) ∧
  (∀ v, M.opKinv v = vSmul (altSign a) v) ∧
  (∀ v, M.opH v = sl2IrrepH k a v)

/-- Explicit operators for the odd-weight Steinberg simple module
    L(2a+1) = L(1) ⊗ Fr*(V(a)) on k^(2*(a+1)), indexed by s*(a+1) + r (s ∈ {0, 1}). -/
def stOpE {k : Type} [Field k] (a : Nat) (v : Fin (2 * (a + 1)) → k) : Fin (2 * (a + 1)) → k :=
  fun p =>
    if h : p.val < a + 1 then v ⟨a + 1 + p.val, by omega⟩ else 0

def stOpF {k : Type} [Field k] (a : Nat) (v : Fin (2 * (a + 1)) → k) : Fin (2 * (a + 1)) → k :=
  fun p =>
    if h : a + 1 ≤ p.val then v ⟨p.val - (a + 1), by omega⟩ else 0

def stOpE2 {k : Type} [Field k] (a : Nat) (v : Fin (2 * (a + 1)) → k) : Fin (2 * (a + 1)) → k :=
  fun p =>
    if h : p.val < a + 1 then
      sl2IrrepE k a (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩
    else
      sl2IrrepE k a (fun r => v ⟨a + 1 + r.val, by omega⟩) ⟨p.val - (a + 1), by omega⟩

def stOpF2 {k : Type} [Field k] (a : Nat) (v : Fin (2 * (a + 1)) → k) : Fin (2 * (a + 1)) → k :=
  fun p =>
    if h : p.val < a + 1 then
      -(sl2IrrepF k a (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩)
    else
      -(sl2IrrepF k a (fun r => v ⟨a + 1 + r.val, by omega⟩) ⟨p.val - (a + 1), by omega⟩)

def stOpK {k : Type} [Field k] (ζ : k) (a : Nat) (v : Fin (2 * (a + 1)) → k) :
    Fin (2 * (a + 1)) → k :=
  fun p => (if p.val < a + 1 then ζ else -ζ) * v p

def stOpKinv {k : Type} [Field k] (ζ : k) (a : Nat) (v : Fin (2 * (a + 1)) → k) :
    Fin (2 * (a + 1)) → k :=
  fun p => (if p.val < a + 1 then -ζ else ζ) * v p

def stOpH {k : Type} [Field k] (a : Nat) (v : Fin (2 * (a + 1)) → k) : Fin (2 * (a + 1)) → k :=
  fun p =>
    if h : p.val < a + 1 then
      sl2IrrepH k a (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩
    else
      sl2IrrepH k a (fun r => v ⟨a + 1 + r.val, by omega⟩) ⟨p.val - (a + 1), by omega⟩

/-- Predicate asserting that M is the odd-weight Steinberg simple module L(2a+1). -/
def IsSteinbergIrrep {k : Type} [Field k] {ζ : k} (a : Nat)
    (M : LusMod k ζ (2 * (a + 1))) : Prop :=
  (∀ v, M.opE v = stOpE a v) ∧
  (∀ v, M.opF v = stOpF a v) ∧
  (∀ v, M.opE2 v = stOpE2 a v) ∧
  (∀ v, M.opF2 v = stOpF2 a v) ∧
  (∀ v, M.opK v = stOpK ζ a v) ∧
  (∀ v, M.opKinv v = stOpKinv ζ a v) ∧
  (∀ v, M.opH v = stOpH a v)

/-!
## 5. Short Exact Sequences, Splitting, Extension Equivalence (Yoneda Ext¹), and Weyl Extensions
-/

/-- A short exact sequence 0 → A → M → B → 0 of U_ζ^Lus(sl_2)-modules. -/
structure LusSES {k : Type} [Field k] {ζ : k} {nA nM nB : Nat}
    (A : LusMod k ζ nA) (M : LusMod k ζ nM) (B : LusMod k ζ nB) where
  ι : LusHom A M
  π : LusHom M B
  ι_inj : ∀ x y, ι.toFun x = ι.toFun y → x = y
  π_surj : ∀ y, ∃ x, π.toFun x = y
  exact : ∀ m, π.toFun m = (fun _ => 0) ↔ ∃ a, ι.toFun a = m

/-- A short exact sequence splits if π admits a U_ζ^Lus(sl_2)-linear right inverse. -/
def Splits {k : Type} [Field k] {ζ : k} {nA nM nB : Nat}
    {A : LusMod k ζ nA} {M : LusMod k ζ nM} {B : LusMod k ζ nB}
    (S : LusSES A M B) : Prop :=
  ∃ s : LusHom B M, ∀ b, S.π.toFun (s.toFun b) = b

/-- Yoneda equivalence of two extensions of B by A. -/
def ExtEquiv {k : Type} [Field k] {ζ : k} {nA nM1 nM2 nB : Nat}
    {A : LusMod k ζ nA} {M1 : LusMod k ζ nM1} {M2 : LusMod k ζ nM2} {B : LusMod k ζ nB}
    (S1 : LusSES A M1 B) (S2 : LusSES A M2 B) : Prop :=
  ∃ (f : LusHom M1 M2) (g : LusHom M2 M1),
    (∀ x, g.toFun (f.toFun x) = x) ∧
    (∀ y, f.toFun (g.toFun y) = y) ∧
    (∀ a, f.toFun (S1.ι.toFun a) = S2.ι.toFun a) ∧
    (∀ m, S2.π.toFun (f.toFun m) = S1.π.toFun m)

/-- Canonical Weyl cocycle (φ_E, φ_F) : V(a) → V(a-1) for a ≥ 1, scaled by lam ∈ k:
    φ_E(v_r) = -lam * (-1)^a * w_{r-1} (r ≥ 1), φ_F(v_r) = lam * w_r (r < a). -/
def weylCocycleE {k : Type} [Field k] (a : Nat) (lam : k)
    (v : Fin (a + 1) → k) : Fin a → k :=
  fun i => -(lam * altSign a) * v ⟨i.val + 1, by omega⟩

def weylCocycleF {k : Type} [Field k] (a : Nat) (lam : k)
    (v : Fin (a + 1) → k) : Fin a → k :=
  fun i => lam * v ⟨i.val, by omega⟩

/-- Canonical dual-Weyl cocycle (φ_E, φ_F) : V(a) → V(a+1), scaled by lam ∈ k:
    φ_E(v_r) = lam * (a + 1 - r) * w_r, φ_F(v_r) = lam * (-1)^a * (r + 1) * w_{r+1}. -/
def dualWeylCocycleE {k : Type} [Field k] (a : Nat) (lam : k)
    (v : Fin (a + 1) → k) : Fin (a + 2) → k :=
  fun i =>
    if h : i.val < a + 1 then
      lam * ((a + 1 - i.val : Nat) : k) * v ⟨i.val, h⟩
    else 0

def dualWeylCocycleF {k : Type} [Field k] (a : Nat) (lam : k)
    (v : Fin (a + 1) → k) : Fin (a + 2) → k :=
  fun i =>
    if h : 0 < i.val then
      lam * altSign a * ((i.val : Nat) : k) * v ⟨i.val - 1, by omega⟩
    else 0

/-- Predicate asserting that E is the canonical extension of L(2a) by L(2b)
    with cocycle (φ_E, φ_F) on k^((b+1) + (a+1)), equipped with canonical ι and π. -/
def IsCocycleExt {k : Type} [Field k] {ζ : k} (a b : Nat)
    (phiE phiF : (Fin (a + 1) → k) → (Fin (b + 1) → k))
    {LA : LusMod k ζ (a + 1)} {LB : LusMod k ζ (b + 1)}
    (M : LusMod k ζ ((b + 1) + (a + 1))) (S : LusSES LB M LA) : Prop :=
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opE v p = if h : p.val < b + 1 then phiE (fun r => v ⟨b + 1 + r.val, by omega⟩) ⟨p.val, h⟩ else 0) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opF v p = if h : p.val < b + 1 then phiF (fun r => v ⟨b + 1 + r.val, by omega⟩) ⟨p.val, h⟩ else 0) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opE2 v p = if h : p.val < b + 1 then sl2IrrepE k b (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩
                 else sl2IrrepE k a (fun r => v ⟨b + 1 + r.val, by omega⟩) ⟨p.val - (b + 1), by omega⟩) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opF2 v p = if h : p.val < b + 1 then sl2IrrepF k b (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩
                 else sl2IrrepF k a (fun r => v ⟨b + 1 + r.val, by omega⟩) ⟨p.val - (b + 1), by omega⟩) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opK v p = (if p.val < b + 1 then altSign b else altSign a) * v p) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opKinv v p = (if p.val < b + 1 then altSign b else altSign a) * v p) ∧
  (∀ v (p : Fin ((b + 1) + (a + 1))),
    M.opH v p = if h : p.val < b + 1 then sl2IrrepH k b (fun r => v ⟨r.val, by omega⟩) ⟨p.val, h⟩
                else sl2IrrepH k a (fun r => v ⟨b + 1 + r.val, by omega⟩) ⟨p.val - (b + 1), by omega⟩) ∧
  (∀ u (p : Fin ((b + 1) + (a + 1))),
    S.ι.toFun u p = if h : p.val < b + 1 then u ⟨p.val, h⟩ else 0) ∧
  (∀ v (r : Fin (a + 1)),
    S.π.toFun v r = v ⟨b + 1 + r.val, by omega⟩)

/-!
## 6. Main Theorem: Representation Theory and Complete Ext¹ of U_ζ^Lus(sl_2) at ζ² = -1
-/

theorem main :
    ∀ {k : Type} [Field k] (_ : IsCharZeroField k) (ζ : k), ζ * ζ = -1 →
    -- Existence of classical irreps V(a), Lusztig Frobenius pullbacks L(2a),
    -- and Steinberg simples L(2a+1)
    (∃ (V : ∀ a : Nat, Sl2Mod k (a + 1))
       (L : ∀ a : Nat, LusMod k ζ (a + 1))
       (St : ∀ a : Nat, LusMod k ζ (2 * (a + 1))),
      (∀ a, IsSl2Irrep a (V a)) ∧
      (∀ a, IsFrobPullback a (L a)) ∧
      (∀ a, IsSteinbergIrrep a (St a)) ∧
      -- Part 1: Irreducibility, pairwise non-isomorphism, and full faithfulness of Fr*
      (∀ a, IsIrredLusMod (L a)) ∧
      (∀ a, IsIrredLusMod (St a)) ∧
      (∀ a b, a ≠ b → ¬ LusIso (L a) (L b)) ∧
      (∀ a b, a ≠ b → ¬ LusIso (St a) (St b)) ∧
      (∀ a b, ¬ LusIso (L a) (St b)) ∧
      (∀ a b (f : LusHom (L a) (L b)),
        ∃ (g : Sl2Hom (V a) (V b)), ∀ v, f.toFun v = g.toFun v) ∧
      (∀ a b (g : Sl2Hom (V a) (V b)),
        ∃ (f : LusHom (L a) (L b)), ∀ v, f.toFun v = g.toFun v) ∧
      -- Part 2: Non-semisimplicity & non-equivalence of Fr* (Weyl & dual-Weyl extensions)
      (∀ (a : Nat) (lam : k),
        ∃ (M : LusMod k ζ ((a + 1) + (a + 2))) (S : LusSES (L a) M (L (a + 1))),
          IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam) (weylCocycleF (a + 1) lam) M S ∧
          (Splits S ↔ lam = 0)) ∧
      (∀ (a : Nat) (lam : k),
        ∃ (M : LusMod k ζ ((a + 2) + (a + 1))) (S : LusSES (L (a + 1)) M (L a)),
          IsCocycleExt a (a + 1) (dualWeylCocycleE a lam) (dualWeylCocycleF a lam) M S ∧
          (Splits S ↔ lam = 0)) ∧
      -- Part 3: Complete classification of Ext¹(L(2a), L(2b)) in the Lusztig Frobenius block
      (∀ (a b m : Nat) (M : LusMod k ζ m) (S : LusSES (L b) M (L a)),
        a ≠ b + 1 → b ≠ a + 1 → Splits S) ∧
      (∀ (a m : Nat) (M : LusMod k ζ m) (S : LusSES (L a) M (L (a + 1))),
        ∃ lam : k,
          (∀ (MW : LusMod k ζ ((a + 1) + (a + 2))) (SW : LusSES (L a) MW (L (a + 1))),
            IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam) (weylCocycleF (a + 1) lam) MW SW →
            ExtEquiv S SW) ∧
          (∀ lam' : k,
            (∃ (MW : LusMod k ζ ((a + 1) + (a + 2))) (SW : LusSES (L a) MW (L (a + 1))),
              IsCocycleExt (a + 1) a (weylCocycleE (a + 1) lam') (weylCocycleF (a + 1) lam') MW SW ∧
              ExtEquiv S SW) → lam' = lam)) ∧
      (∀ (a m : Nat) (M : LusMod k ζ m) (S : LusSES (L (a + 1)) M (L a)),
        ∃ lam : k,
          (∀ (MD : LusMod k ζ ((a + 2) + (a + 1))) (SD : LusSES (L (a + 1)) MD (L a)),
            IsCocycleExt a (a + 1) (dualWeylCocycleE a lam) (dualWeylCocycleF a lam) MD SD →
            ExtEquiv S SD) ∧
          (∀ lam' : k,
            (∃ (MD : LusMod k ζ ((a + 2) + (a + 1))) (SD : LusSES (L (a + 1)) MD (L a)),
              IsCocycleExt a (a + 1) (dualWeylCocycleE a lam') (dualWeylCocycleF a lam') MD SD ∧
              ExtEquiv S SD) → lam' = lam)) ∧
      -- Part 4: Steinberg block semisimplicity (all Ext¹ involving L(2a+1) vanish)
      (∀ (a b m : Nat) (M : LusMod k ζ m) (S : LusSES (St b) M (St a)), Splits S) ∧
      (∀ (a b m : Nat) (M : LusMod k ζ m) (S : LusSES (St b) M (L a)), Splits S) ∧
      (∀ (a b m : Nat) (M : LusMod k ζ m) (S : LusSES (L b) M (St a)), Splits S)) := by
  sorry

end OMA.S_mo_409595

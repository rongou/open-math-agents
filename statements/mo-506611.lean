import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Opposite

/-!
# Auslander-Reiten Translation of an Algebra as a Bimodule (MO 506611)

MathOverflow 506611 asks for an explicit description of the Auslander-Reiten translation tau(A)
of a connected non-semisimple finite-dimensional algebra A viewed as an A-A-bimodule, the
injective direct summand split off from the kernel of the bar-dual map
  phi : DA \otimes_k A \otimes_k DA -> DA \otimes_k DA,   phi(f \otimes a \otimes g) = f a \otimes g - f \otimes a g,
and the associated non-inner derivation A -> tau(A) given by a |-> a omega - omega a where
phi(omega) = mu(f) for the comultiplication mu : DA -> DA \otimes_k DA.

We formalize over any field K:
1. General Bar-Dual Derivation & Non-Innerness Criterion (arbitrary K-algebra A):
   - The comultiplication comul(f)(x, y) = f(x * y) is central in the A-A-bimodule of
     bilinear forms A ->_K A ->_K K.
   - For any A-A-bimodule M and bimodule homomorphism phi : M -> (A ->_K A ->_K K), whenever
     phi(omega) = comul(f), the commutator delta_omega(a) = a . omega - omega . a lands in
     ker(phi), satisfies the Leibniz derivation law delta_omega(a * b) = a . delta_omega(b) +
     delta_omega(a) . b, and is an inner derivation into ker(phi) if and only if there exists
     a central element omega' in M with phi(omega') = comul(f).
2. Explicit Structure for the Dual Numbers A = K[eps]/(eps^2):
   - Concrete K-algebra DualNum K = K[eps]/(eps^2), bar-dual bimodule BarMid K representing
     DA \otimes_K A \otimes_K DA, and the exact bar-dual map phiDualNum : BarMid K -> Bilin(A).
   - phiDualNum is an A-A-bimodule homomorphism.
   - Exact A-A-bimodule direct-sum decomposition ker(phiDualNum) = TauSub \oplus InjSub,
     where InjSub = DA \otimes_K (K . 1) \otimes_K DA is the 4-dimensional injective summand
     and TauSub is isomorphic to A as an A-A-bimodule via an explicit bimodule isomorphism
     tauMap : DualNum K -> BarMid K (so tau(A) ~= A).
   - For f0(a + b eps) = a (with f0(1) = 1 != 0 and f0(eps) = 0) and omega = e_1* \otimes eps \otimes e_0*,
     phiDualNum(omega) = comul(f0), the derivation delta_omega lands strictly in TauSub with
     delta_omega(eps) != 0, and delta_omega is non-inner in ker(phiDualNum).
-/

namespace OMA.S_mo_506611

/-- Comultiplication mu : DA -> Bilin_K(A, A) dual to algebra multiplication: mu(f)(x, y) = f(x * y). -/
def comul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (f : A →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K where
  toFun x :=
    { toFun := fun y => f (x * y)
      map_add' := fun y₁ y₂ => by rw [mul_add, map_add]
      map_smul' := fun c y => by rw [Algebra.mul_smul_comm, map_smul]; rfl }
  map_add' x₁ x₂ := by
    ext y
    change f ((x₁ + x₂) * y) = f (x₁ * y) + f (x₂ * y)
    rw [add_mul, map_add]
  map_smul' c x := by
    ext y
    change f ((c • x) * y) = c • f (x * y)
    rw [Algebra.smul_mul_assoc, map_smul]

/-- Left A-action on bilinear forms (representing DA \otimes_K DA): (a . B)(x, y) = B(x * a, y). -/
def leftActBilin {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : A) (B : A →ₗ[K] A →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K where
  toFun x := B (x * a)
  map_add' x₁ x₂ := by rw [add_mul, map_add]
  map_smul' c x := by rw [Algebra.smul_mul_assoc, map_smul]; rfl

/-- Right A-action on bilinear forms (representing DA \otimes_K DA): (B . a)(x, y) = B(x, a * y). -/
def rightActBilin {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (B : A →ₗ[K] A →ₗ[K] K) (a : A) : A →ₗ[K] A →ₗ[K] K where
  toFun x :=
    { toFun := fun y => B x (a * y)
      map_add' := fun y₁ y₂ => by rw [mul_add, map_add]
      map_smul' := fun c y => by rw [Algebra.mul_smul_comm, map_smul]; rfl }
  map_add' x₁ x₂ := by
    ext y
    change B (x₁ + x₂) (a * y) = B x₁ (a * y) + B x₂ (a * y)
    rw [map_add]
    rfl
  map_smul' c x := by
    ext y
    change B (c • x) (a * y) = c • B x (a * y)
    rw [map_smul]
    rfl

/-- Concrete dual numbers algebra K[eps]/(eps^2) over a field K. -/
structure DualNum (K : Type*) where
  re : K
  eps : K

instance instRingDualNum {K : Type*} [Field K] : Ring (DualNum K) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.eps + y.eps⟩
  neg x := ⟨-x.re, -x.eps⟩
  mul x y := ⟨x.re * y.re, x.re * y.eps + x.eps * y.re⟩
  add_assoc x y z := by
    cases x; cases y; cases z
    exact congrArg₂ DualNum.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := by
    cases x
    exact congrArg₂ DualNum.mk (zero_add _) (zero_add _)
  add_zero x := by
    cases x
    exact congrArg₂ DualNum.mk (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.re, n • x.eps⟩
  nsmul_zero x := by
    cases x
    exact congrArg₂ DualNum.mk (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := by
    cases x
    exact congrArg₂ DualNum.mk (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z x := ⟨z • x.re, z • x.eps⟩
  zsmul_zero' x := by
    cases x
    exact congrArg₂ DualNum.mk (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := by
    cases x
    exact congrArg₂ DualNum.mk (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := by
    cases x
    exact congrArg₂ DualNum.mk (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel x := by
    cases x
    exact congrArg₂ DualNum.mk (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := by
    cases x; cases y
    exact congrArg₂ DualNum.mk (add_comm _ _) (add_comm _ _)
  left_distrib x y z := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    refine congrArg₂ DualNum.mk (left_distrib a c e) ?_
    change a * (d + f) + b * (c + e) = (a * d + b * c) + (a * f + b * e)
    rw [mul_add, mul_add, add_assoc, add_left_comm (a * f), ← add_assoc]
  right_distrib x y z := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    refine congrArg₂ DualNum.mk (right_distrib a c e) ?_
    change (a + c) * f + (b + d) * e = (a * f + b * e) + (c * f + d * e)
    rw [add_mul, add_mul, add_assoc, add_left_comm (c * f), ← add_assoc]
  zero_mul x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk (zero_mul a) ?_
    change 0 * b + 0 * a = 0
    rw [zero_mul, zero_mul, add_zero]
  mul_zero x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk (mul_zero a) ?_
    change a * 0 + b * 0 = 0
    rw [mul_zero, mul_zero, add_zero]
  mul_assoc x y z := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    refine congrArg₂ DualNum.mk (mul_assoc a c e) ?_
    change a * c * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e)
    rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk (one_mul a) ?_
    change 1 * b + 0 * a = b
    rw [one_mul, zero_mul, add_zero]
  mul_one x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk (mul_one a) ?_
    change a * 0 + b * 1 = b
    rw [mul_zero, mul_one, zero_add]

instance instAlgebraDualNum {K : Type*} [Field K] : Algebra K (DualNum K) where
  smul c x := ⟨c * x.re, c * x.eps⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun c d => by
        refine congrArg₂ DualNum.mk rfl ?_
        change 0 = c * 0 + 0 * d
        rw [mul_zero, zero_mul, add_zero]
      map_zero' := rfl
      map_add' := fun c d => by
        refine congrArg₂ DualNum.mk rfl ?_
        change 0 = 0 + 0
        rw [add_zero] }
  commutes' c x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk (mul_comm c a) ?_
    change c * b + 0 * a = a * 0 + b * c
    rw [zero_mul, mul_zero, add_zero, zero_add, mul_comm]
  smul_def' c x := by
    rcases x with ⟨a, b⟩
    refine congrArg₂ DualNum.mk rfl ?_
    change c * b = c * b + 0 * a
    rw [zero_mul, add_zero]

/-- Coordinates of DA \otimes_K A \otimes_K DA for A = DualNum K in the basis
    e_i^* \otimes eps^j \otimes e_l^* (i, j, l in Fin 2). -/
abbrev BarMid (K : Type*) := Fin 2 → Fin 2 → Fin 2 → K

/-- Left action of DualNum K on BarMid K = DA \otimes_K A \otimes_K DA. -/
def leftActBar {K : Type*} [Field K] (a : DualNum K) (c : BarMid K) : BarMid K :=
  fun i j l =>
    if i = 0 then a.re * c 0 j l + a.eps * c 1 j l else a.re * c 1 j l

/-- Right action of DualNum K on BarMid K = DA \otimes_K A \otimes_K DA. -/
def rightActBar {K : Type*} [Field K] (c : BarMid K) (b : DualNum K) : BarMid K :=
  fun i j l =>
    if l = 0 then b.re * c i j 0 + b.eps * c i j 1 else b.re * c i j 1

/-- Linear functional for the dual basis element e_i^* on DualNum K. -/
def dualBasisLin {K : Type*} [Field K] (i : Fin 2) : DualNum K →ₗ[K] K where
  toFun x := if i = 0 then x.re else x.eps
  map_add' x y := by by_cases hi : i = 0 <;> simp [hi] <;> rfl
  map_smul' r x := by by_cases hi : i = 0 <;> simp [hi] <;> rfl

/-- Basis element eps^j of DualNum K (1 for j = 0, eps for j = 1). -/
def epsPow {K : Type*} [Field K] (j : Fin 2) : DualNum K :=
  if j = 0 then 1 else ⟨0, 1⟩

/-- Single basis term phi(e_i^* \otimes eps^j \otimes e_l^*) in Bilin_K(DualNum K, DualNum K):
    (x, y) |-> e_i^*(eps^j * x) e_l^*(y) - e_i^*(x) e_l^*(y * eps^j). -/
def phiTermLin {K : Type*} [Field K] (i j l : Fin 2) :
    DualNum K →ₗ[K] DualNum K →ₗ[K] K where
  toFun x :=
    { toFun := fun y =>
        dualBasisLin i (epsPow j * x) * dualBasisLin l y -
          dualBasisLin i x * dualBasisLin l (y * epsPow j)
      map_add' := fun y₁ y₂ => by
        rw [add_mul, map_add, map_add, mul_add, mul_add, add_sub_add_comm]
      map_smul' := fun r y => by
        rw [Algebra.smul_mul_assoc, map_smul, map_smul]
        simp only [smul_eq_mul, RingHom.id_apply]
        rw [mul_left_comm (dualBasisLin i (epsPow j * x)) r,
          mul_left_comm (dualBasisLin i x) r, ← mul_sub] }
  map_add' x₁ x₂ := by
    ext y
    change dualBasisLin i (epsPow j * (x₁ + x₂)) * dualBasisLin l y -
        dualBasisLin i (x₁ + x₂) * dualBasisLin l (y * epsPow j) =
      (dualBasisLin i (epsPow j * x₁) * dualBasisLin l y -
        dualBasisLin i x₁ * dualBasisLin l (y * epsPow j)) +
      (dualBasisLin i (epsPow j * x₂) * dualBasisLin l y -
        dualBasisLin i x₂ * dualBasisLin l (y * epsPow j))
    rw [mul_add, map_add, map_add, add_mul, add_mul, add_sub_add_comm]
  map_smul' r x := by
    ext y
    change dualBasisLin i (epsPow j * (r • x)) * dualBasisLin l y -
        dualBasisLin i (r • x) * dualBasisLin l (y * epsPow j) =
      r * (dualBasisLin i (epsPow j * x) * dualBasisLin l y -
        dualBasisLin i x * dualBasisLin l (y * epsPow j))
    rw [Algebra.mul_smul_comm, map_smul, map_smul]
    simp only [smul_eq_mul]
    rw [mul_assoc, mul_assoc, ← mul_sub]

/-- Exact bar-dual map phi : BarMid K -> Bilin_K(DualNum K, DualNum K)
    defined by phi(f \otimes a \otimes g)(x, y) = f(a * x) g(y) - f(x) g(y * a). -/
def phiDualNum {K : Type*} [Field K] (c : BarMid K) :
    DualNum K →ₗ[K] DualNum K →ₗ[K] K :=
  c 0 0 0 • phiTermLin 0 0 0 + c 0 0 1 • phiTermLin 0 0 1 +
  c 0 1 0 • phiTermLin 0 1 0 + c 0 1 1 • phiTermLin 0 1 1 +
  c 1 0 0 • phiTermLin 1 0 0 + c 1 0 1 • phiTermLin 1 0 1 +
  c 1 1 0 • phiTermLin 1 1 0 + c 1 1 1 • phiTermLin 1 1 1

/-- The 2-dimensional Auslander-Reiten summand tau(A) inside ker(phiDualNum). -/
def InTauSub {K : Type*} [Field K] (c : BarMid K) : Prop :=
  c 0 0 0 = 0 ∧ c 0 0 1 = 0 ∧ c 1 0 0 = 0 ∧ c 1 0 1 = 0 ∧ c 1 1 1 = 0 ∧ c 1 1 0 = c 0 1 1

/-- The 4-dimensional injective direct summand DA \otimes_K (K . 1) \otimes_K DA inside ker(phiDualNum). -/
def InInjSub {K : Type*} [Field K] (c : BarMid K) : Prop :=
  c 0 1 0 = 0 ∧ c 0 1 1 = 0 ∧ c 1 1 0 = 0 ∧ c 1 1 1 = 0

/-- Explicit A-A-bimodule isomorphism DualNum K -> TauSub K sending
    a + b eps |-> a (e_1* \otimes eps \otimes e_0* + e_0* \otimes eps \otimes e_1*) + b (e_0* \otimes eps \otimes e_0*). -/
def tauMap {K : Type*} [Field K] (x : DualNum K) : BarMid K :=
  fun i j l =>
    if j = 1 then
      if i = 0 ∧ l = 0 then x.eps
      else if (i = 1 ∧ l = 0) ∨ (i = 0 ∧ l = 1) then x.re
      else 0
    else 0

/-- Functional f0 in DA with f0(1) = 1 != 0 and f0(eps) = 0 (vanishing on rad A). -/
def f0DualNum {K : Type*} [Field K] : DualNum K →ₗ[K] K where
  toFun x := x.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit lift omega = e_1^* \otimes eps \otimes e_0^* in BarMid K satisfying phi(omega) = mu(f0). -/
def omegaDualNum {K : Type*} [Field K] : BarMid K :=
  fun i j l => if i = 1 ∧ j = 1 ∧ l = 0 then 1 else 0

/--
Main theorem for MO 506611:
1. General Bar-Dual Derivation & Non-Innerness Criterion (arbitrary K-algebra A):
   - comul(f) is central in Bilin_K(A, A) for every f in DA.
   - For any A-A-bimodule M and bimodule map phi : M -> Bilin_K(A, A) with phi(omega) = comul(f),
     delta_omega(a) = a . omega - omega . a lands in ker(phi), obeys the Leibniz derivation law,
     and is an inner derivation into ker(phi) iff there exists a central omega' in M with phi(omega') = comul(f).
2. Explicit Bimodule Structure & Non-Inner Derivation for A = K[eps]/(eps^2):
   - phiDualNum is an A-A-bimodule homomorphism.
   - Exact direct-sum decomposition ker(phiDualNum) = TauSub \oplus InjSub into A-A-subbimodules
     with TauSub \cap InjSub = 0, and tauMap : DualNum K -> BarMid K is an injective A-A-bimodule
     homomorphism with image exactly TauSub (establishing tau(A) ~= A).
   - f0DualNum(1) != 0, f0DualNum(eps) = 0, phiDualNum(omegaDualNum) = comul(f0DualNum),
     delta_{omegaDualNum} lands strictly in TauSub with delta_{omegaDualNum}(eps) != 0, and
     delta_{omegaDualNum} is not an inner derivation into ker(phiDualNum).
-/
theorem main :
    (∀ {K A : Type} [Field K] [Ring A] [Algebra K A] (f : A →ₗ[K] K) (a : A),
      leftActBilin a (comul f) = rightActBilin (comul f) a) ∧
    (∀ {K A M : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
      [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
      (φ : M →+ (A →ₗ[K] A →ₗ[K] K)),
      (∀ (a : A) (m : M), φ (a • m) = leftActBilin a (φ m)) →
      (∀ (a : A) (m : M), φ (MulOpposite.op a • m) = rightActBilin (φ m) a) →
      ∀ (f : A →ₗ[K] K) (ω : M), φ ω = comul f →
      (∀ a : A, φ (a • ω - MulOpposite.op a • ω) = 0) ∧
      (∀ a b : A,
        (a * b) • ω - MulOpposite.op (a * b) • ω =
          a • (b • ω - MulOpposite.op b • ω) +
            MulOpposite.op b • (a • ω - MulOpposite.op a • ω)) ∧
      ((∃ η : M, φ η = 0 ∧
          ∀ a : A, a • ω - MulOpposite.op a • ω = a • η - MulOpposite.op a • η) ↔
       (∃ ω' : M, φ ω' = comul f ∧ ∀ a : A, a • ω' = MulOpposite.op a • ω'))) ∧
    (∀ {K : Type} [Field K],
      (∀ (a : DualNum K) (c : BarMid K),
        phiDualNum (leftActBar a c) = leftActBilin a (phiDualNum c) ∧
        phiDualNum (rightActBar c a) = rightActBilin (phiDualNum c) a) ∧
      (∀ c : BarMid K,
        (InTauSub c → phiDualNum c = 0 ∧
          ∀ a : DualNum K, InTauSub (leftActBar a c) ∧ InTauSub (rightActBar c a)) ∧
        (InInjSub c → phiDualNum c = 0 ∧
          ∀ a : DualNum K, InInjSub (leftActBar a c) ∧ InInjSub (rightActBar c a)) ∧
        (InTauSub c → InInjSub c → c = 0) ∧
        (phiDualNum c = 0 →
          ∃ cτ cI : BarMid K, InTauSub cτ ∧ InInjSub cI ∧ c = cτ + cI)) ∧
      (Function.Injective (tauMap (K := K)) ∧
        (∀ x : DualNum K, InTauSub (tauMap x)) ∧
        (∀ c : BarMid K, InTauSub c → ∃ x : DualNum K, tauMap x = c) ∧
        (∀ a x : DualNum K,
          tauMap (a * x) = leftActBar a (tauMap x) ∧
          tauMap (x * a) = rightActBar (tauMap x) a)) ∧
      (f0DualNum (K := K) 1 ≠ 0 ∧
        f0DualNum (K := K) ⟨0, 1⟩ = 0 ∧
        phiDualNum (omegaDualNum (K := K)) = comul (f0DualNum (K := K)) ∧
        (∀ a : DualNum K,
          InTauSub (leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a)) ∧
        leftActBar (⟨0, 1⟩ : DualNum K) (omegaDualNum (K := K)) -
          rightActBar (omegaDualNum (K := K)) ⟨0, 1⟩ ≠ 0 ∧
        ¬ ∃ η : BarMid K, phiDualNum η = 0 ∧
          ∀ a : DualNum K,
            leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a =
              leftActBar a η - rightActBar η a)) := by
  sorry

end OMA.S_mo_506611

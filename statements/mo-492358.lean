import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_492358

/-!
# Endomorphism algebras `End_{U_q(sl_2)}(L(d)^{⊗ n})` (MO-492358)

We formalize the quantum group `U_q(sl_2)` over an arbitrary field `k` with a generic parameter
`q ∈ kˣ` (i.e., `q ≠ 0` and `q^(2m) ≠ 1` for all `m ≥ 1`), its `(d + 1)`-dimensional irreducible
type-1 representations `L(d)`, their `n`-fold tensor products `L(d)^{⊗ n}` via the Hopf algebra
coproduct `Δ`, and the centralizer endomorphism algebras
`A_{d,n} := End_{U_q(sl_2)}(L(d)^{⊗ n})`.

We establish:
1. **Schur's lemma & `A_{d,1}`**: `L(d)` is a `U_q(sl_2)`-module for every `d : Nat`, every
   `U_q(sl_2)`-endomorphism of `L(d)` is a scalar multiple of the identity (`A_{d,1} ≅ k`), and
   `Hom_{U_q(sl_2)}(L(d₁), L(d₂)) = 0` for `d₁ ≠ d₂`.
2. **Complete structure & single-generator presentation of `A_{d,2}`**: For every `d : Nat`,
   `A_{d,2}` is commutative, semisimple, and isomorphic as a `k`-algebra to `k^{d+1}` (so
   `dim_k A_{d,2} = d + 1`), realized by `d + 1` orthogonal central idempotents `p_0, ..., p_d`
   projecting onto the Clebsch–Gordan summands `L(2j) ⊆ L(d) ⊗ L(d)`. Moreover, refuting the
   naive lower bound of `d` algebra generators, `A_{d,2}` is generated as a `k`-algebra by the
   **single** central Casimir element `C_q ∈ A_{d,2}`, with minimal polynomial
   `∏_{j=0}^d (X - (q^{2j+1} + q^{-(2j+1)}))`.
3. **Generalized Temperley–Lieb subalgebra in `A_{d,n}` for all `d, n`**: For every `d : Nat`
   and `n ≥ 2`, the explicit `U_q(sl_2)`-equivariant cup-cap endomorphisms
   `e_0^(d), ..., e_{n-2}^(d) ∈ A_{d,n}` satisfy all Temperley–Lieb defining relations with loop
   parameter `[d + 1]_q`:
   `(e_i^(d))^2 = [d + 1]_q · e_i^(d)`,
   `e_i^(d) e_{i+1}^(d) e_i^(d) = e_i^(d)`, `e_{i+1}^(d) e_i^(d) e_{i+1}^(d) = e_{i+1}^(d)`,
   and `e_i^(d) e_j^(d) = e_j^(d) e_i^(d)` for `|i - j| ≥ 2`.
4. **Explicit bases for `A_{1,2} ≅ TL_2(q + q⁻¹)`, `A_{1,3} ≅ TL_3(q + q⁻¹)`, and `A_{2,2}`**:
   - `A_{1,2}` has `k`-basis `{1, e_0^(1)}` (dimension `2 = C_2`).
   - `A_{1,3}` has `k`-basis `{1, e_0^(1), e_1^(1), e_0^(1) e_1^(1), e_1^(1) e_0^(1)}`
     (dimension `5 = C_3`), establishing `A_{1,3} ≅ TL_3(q + q⁻¹)`.
   - `A_{2,2}` has `k`-basis `{1, e_0^(2), C_q}` (dimension `3`) satisfying
     `(e_0^(2))^2 = [3]_q e_0^(2)`, `C_q e_0^(2) = (q + q⁻¹) e_0^(2)`, and
     `(C_q - c_0)(C_q - c_2)(C_q - c_4) = 0`.
-/

/-- Generic quantum parameter: `q ≠ 0` and `q^(2m) ≠ 1` for all `m ≥ 1`. -/
def IsGenericQ {k : Type} [Field k] (q : k) : Prop :=
  q ≠ 0 ∧ ∀ m : Nat, 1 ≤ m → q ^ (2 * m) ≠ 1

/-- Integer power of a nonzero field element `q`. -/
def qPow {k : Type} [Field k] (q : k) : Int → k
  | Int.ofNat n => q ^ n
  | Int.negSucc n => q⁻¹ ^ (n + 1)

/-- Quantum integer `[n]_q = (q^n - q^{-n}) / (q - q^{-1})`. -/
def qInt {k : Type} [Field k] (q : k) (n : Nat) : k :=
  (q ^ n - q⁻¹ ^ n) * (q - q⁻¹)⁻¹

/-- Finite sum in a field over `Fin n`. -/
def finSum {k : Type} [Field k] : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 0
  | n + 1, f => f 0 + finSum (fun i : Fin n => f i.succ)

/-- Vector addition in `Fin dim → k`. -/
def vAdd {k : Type} [Field k] {dim : Nat} (u v : Fin dim → k) : Fin dim → k :=
  fun i => u i + v i

/-- Vector subtraction in `Fin dim → k`. -/
def vSub {k : Type} [Field k] {dim : Nat} (u v : Fin dim → k) : Fin dim → k :=
  fun i => u i - v i

/-- Scalar multiplication in `Fin dim → k`. -/
def vSmul {k : Type} [Field k] {dim : Nat} (c : k) (v : Fin dim → k) : Fin dim → k :=
  fun i => c * v i

/-- `k`-linearity of a map `(Fin m → k) → (Fin n → k)`. -/
def IsKLinear {k : Type} [Field k] {m n : Nat}
    (f : (Fin m → k) → (Fin n → k)) : Prop :=
  (∀ u v, f (vAdd u v) = vAdd (f u) (f v)) ∧
  (∀ c v, f (vSmul c v) = vSmul c (f v))

/-- A finite-dimensional representation of `U_q(sl_2)` over `k` with defining relations
    `K K⁻¹ = 1 = K⁻¹ K`, `K E K⁻¹ = q² E`, `K F K⁻¹ = q⁻² F`, and
    `(q - q⁻¹)(E F - F E) = K - K⁻¹`. -/
structure UqMod (k : Type) [Field k] (q : k) (dim : Nat) where
  opE : (Fin dim → k) → (Fin dim → k)
  opF : (Fin dim → k) → (Fin dim → k)
  opK : (Fin dim → k) → (Fin dim → k)
  opKinv : (Fin dim → k) → (Fin dim → k)
  linE : IsKLinear opE
  linF : IsKLinear opF
  linK : IsKLinear opK
  linKinv : IsKLinear opKinv
  rel_KKinv : ∀ v, opK (opKinv v) = v
  rel_KinvK : ∀ v, opKinv (opK v) = v
  rel_KE : ∀ v, opK (opE (opKinv v)) = vSmul (q ^ 2) (opE v)
  rel_KF : ∀ v, opK (opF (opKinv v)) = vSmul (q⁻¹ ^ 2) (opF v)
  rel_EF : ∀ v, vSmul (q - q⁻¹) (vSub (opE (opF v)) (opF (opE v))) =
    vSub (opK v) (opKinv v)

/-- A `U_q(sl_2)`-module homomorphism `M → N`. -/
structure UqHom {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) where
  toFun : (Fin m → k) → (Fin n → k)
  lin : IsKLinear toFun
  commE : ∀ v, toFun (M.opE v) = N.opE (toFun v)
  commF : ∀ v, toFun (M.opF v) = N.opF (toFun v)
  commK : ∀ v, toFun (M.opK v) = N.opK (toFun v)
  commKinv : ∀ v, toFun (M.opKinv v) = N.opKinv (toFun v)

/-- The endomorphism algebra `End_{U_q(sl_2)}(M)`. -/
abbrev UqEnd {k : Type} [Field k] {q : k} {m : Nat} (M : UqMod k q m) : Type :=
  UqHom M M

/-- Pointwise equality of `U_q(sl_2)`-module homomorphisms. -/
def UqHomEq {k : Type} [Field k] {q : k} {m n : Nat}
    {M : UqMod k q m} {N : UqMod k q n} (f g : UqHom M N) : Prop :=
  ∀ v, f.toFun v = g.toFun v

/-- Zero morphism in `Hom_{U_q(sl_2)}(M, N)`. -/
def uqZero {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) : UqHom M N :=
  { toFun := fun _ _ => 0
    lin := ⟨fun _ _ => funext (fun _ => (add_zero 0).symm),
            fun c _ => funext (fun _ => (mul_zero c).symm)⟩
    commE := fun _ => by
      have h0 : N.opE (fun _ => 0) = fun _ => 0 := by
        have h := N.linE.2 0 (fun _ => 0)
        have hzero : vSmul (0 : k) (fun _ : Fin n => (0 : k)) = fun _ => 0 :=
          funext (fun _ => zero_mul 0)
        rw [hzero] at h
        rw [h]
        exact funext (fun _ => zero_mul _)
      exact h0.symm
    commF := fun _ => by
      have h0 : N.opF (fun _ => 0) = fun _ => 0 := by
        have h := N.linF.2 0 (fun _ => 0)
        have hzero : vSmul (0 : k) (fun _ : Fin n => (0 : k)) = fun _ => 0 :=
          funext (fun _ => zero_mul 0)
        rw [hzero] at h
        rw [h]
        exact funext (fun _ => zero_mul _)
      exact h0.symm
    commK := fun _ => by
      have h0 : N.opK (fun _ => 0) = fun _ => 0 := by
        have h := N.linK.2 0 (fun _ => 0)
        have hzero : vSmul (0 : k) (fun _ : Fin n => (0 : k)) = fun _ => 0 :=
          funext (fun _ => zero_mul 0)
        rw [hzero] at h
        rw [h]
        exact funext (fun _ => zero_mul _)
      exact h0.symm
    commKinv := fun _ => by
      have h0 : N.opKinv (fun _ => 0) = fun _ => 0 := by
        have h := N.linKinv.2 0 (fun _ => 0)
        have hzero : vSmul (0 : k) (fun _ : Fin n => (0 : k)) = fun _ => 0 :=
          funext (fun _ => zero_mul 0)
        rw [hzero] at h
        rw [h]
        exact funext (fun _ => zero_mul _)
      exact h0.symm }

/-- Identity endomorphism in `End_{U_q(sl_2)}(M)`. -/
def uqId {k : Type} [Field k] {q : k} {m : Nat} (M : UqMod k q m) : UqEnd M :=
  { toFun := fun v => v
    lin := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    commE := fun _ => rfl
    commF := fun _ => rfl
    commK := fun _ => rfl
    commKinv := fun _ => rfl }

/-- Composition of `U_q(sl_2)`-module homomorphisms. -/
def uqComp {k : Type} [Field k] {q : k} {l m n : Nat}
    {L : UqMod k q l} {M : UqMod k q m} {N : UqMod k q n}
    (g : UqHom M N) (f : UqHom L M) : UqHom L N :=
  { toFun := fun v => g.toFun (f.toFun v)
    lin := ⟨fun u v => by dsimp only; rw [f.lin.1, g.lin.1],
            fun c v => by dsimp only; rw [f.lin.2, g.lin.2]⟩
    commE := fun v => by rw [f.commE, g.commE]
    commF := fun v => by rw [f.commF, g.commF]
    commK := fun v => by rw [f.commK, g.commK]
    commKinv := fun v => by rw [f.commKinv, g.commKinv] }

/-- Addition of `U_q(sl_2)`-module homomorphisms. -/
def uqAdd {k : Type} [Field k] {q : k} {m n : Nat}
    {M : UqMod k q m} {N : UqMod k q n} (f g : UqHom M N) : UqHom M N :=
  { toFun := fun v => vAdd (f.toFun v) (g.toFun v)
    lin := ⟨fun u v => by
              dsimp only; rw [f.lin.1, g.lin.1]
              funext i; dsimp only [vAdd]
              rw [add_assoc, add_assoc, ← add_assoc (f.toFun v i),
                add_comm (f.toFun v i) (g.toFun u i), add_assoc],
            fun c v => by
              dsimp only; rw [f.lin.2, g.lin.2]
              funext i; dsimp only [vAdd, vSmul]
              exact (mul_add c (f.toFun v i) (g.toFun v i)).symm⟩
    commE := fun v => by rw [f.commE, g.commE, N.linE.1]
    commF := fun v => by rw [f.commF, g.commF, N.linF.1]
    commK := fun v => by rw [f.commK, g.commK, N.linK.1]
    commKinv := fun v => by rw [f.commKinv, g.commKinv, N.linKinv.1] }

/-- Scalar multiplication of a `U_q(sl_2)`-module homomorphism. -/
def uqSmul {k : Type} [Field k] {q : k} {m n : Nat}
    {M : UqMod k q m} {N : UqMod k q n} (c : k) (f : UqHom M N) : UqHom M N :=
  { toFun := fun v => vSmul c (f.toFun v)
    lin := ⟨fun u v => by
              dsimp only; rw [f.lin.1]
              funext i; dsimp only [vAdd, vSmul]
              exact mul_add c (f.toFun u i) (f.toFun v i),
            fun a v => by
              dsimp only; rw [f.lin.2]
              funext i; dsimp only [vSmul]
              rw [← mul_assoc, mul_comm c a, mul_assoc]⟩
    commE := fun v => by rw [f.commE, N.linE.2]
    commF := fun v => by rw [f.commF, N.linF.2]
    commK := fun v => by rw [f.commK, N.linK.2]
    commKinv := fun v => by rw [f.commKinv, N.linKinv.2] }

/-- Finite sum of `U_q(sl_2)`-module homomorphisms. -/
def uqFinSum {k : Type} [Field k] {q : k} {m n : Nat}
    {M : UqMod k q m} {N : UqMod k q n} : ∀ {r : Nat}, (Fin r → UqHom M N) → UqHom M N
  | 0, _ => uqZero M N
  | r + 1, f => uqAdd (f 0) (uqFinSum (fun i : Fin r => f i.succ))

/-- Finite composition product of `U_q(sl_2)`-endomorphisms. -/
def uqFinProd {k : Type} [Field k] {q : k} {m : Nat}
    {M : UqMod k q m} : ∀ {r : Nat}, (Fin r → UqEnd M) → UqEnd M
  | 0, _ => uqId M
  | r + 1, f => uqComp (f 0) (uqFinProd (fun i : Fin r => f i.succ))

/-- Natural-number power of an endomorphism in `End_{U_q(sl_2)}(M)`. -/
def uqEndPow {k : Type} [Field k] {q : k} {m : Nat}
    {M : UqMod k q m} (T : UqEnd M) : Nat → UqEnd M
  | 0 => uqId M
  | r + 1 => uqComp T (uqEndPow T r)

/-- Polynomial evaluation `∑_{r=0}^{deg} a_r T^r` in `End_{U_q(sl_2)}(M)`. -/
def uqEvalPoly {k : Type} [Field k] {q : k} {m : Nat}
    {M : UqMod k q m} {deg : Nat} (coeffs : Fin (deg + 1) → k) (T : UqEnd M) : UqEnd M :=
  uqFinSum (fun r : Fin (deg + 1) => uqSmul (coeffs r) (uqEndPow T r.val))

/-- Action of `E` on the `(d + 1)`-dimensional irreducible module `L(d)`:
    `E(b_r) = [r]_q [d - r + 1]_q b_{r - 1}` (on coordinates, `(E v)_r = [r+1]_q [d-r]_q v_{r+1}`). -/
def irrepE {k : Type} [Field k] (q : k) (d : Nat) (v : Fin (d + 1) → k) : Fin (d + 1) → k :=
  fun r =>
    if h : r.val + 1 < d + 1 then
      qInt q (r.val + 1) * qInt q (d - r.val) * v ⟨r.val + 1, h⟩
    else
      0

/-- Action of `F` on `L(d)`: `F(b_r) = b_{r + 1}` for `r < d` (on coordinates, `(F v)_r = v_{r-1}`). -/
def irrepF {k : Type} [Field k] (d : Nat) (v : Fin (d + 1) → k) : Fin (d + 1) → k :=
  fun r =>
    if h : 0 < r.val then
      v ⟨r.val - 1, by omega⟩
    else
      0

/-- Action of `K` on `L(d)`: `K(b_r) = q^{d - 2r} b_r`. -/
def irrepK {k : Type} [Field k] (q : k) (d : Nat) (v : Fin (d + 1) → k) : Fin (d + 1) → k :=
  fun r => qPow q ((d : Int) - 2 * (r.val : Int)) * v r

/-- Action of `K⁻¹` on `L(d)`: `K⁻¹(b_r) = q^{2r - d} b_r`. -/
def irrepKinv {k : Type} [Field k] (q : k) (d : Nat) (v : Fin (d + 1) → k) : Fin (d + 1) → k :=
  fun r => qPow q (2 * (r.val : Int) - (d : Int)) * v r

/-- Flattening index `Fin m × Fin n → Fin (m * n)` via `i * n + j`. -/
def flatIdx {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩

/-- Left tensor-factor action `(A ⊗ id)` on `Fin (m * n) → k`. -/
def actLeft {k : Type} [Field k] {m n : Nat}
    (A : (Fin m → k) → (Fin m → k)) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  fun p =>
    if hn : 0 < n then
      let j : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn⟩
      let i : Fin m := ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩
      A (fun r : Fin m => v (flatIdx r j)) i
    else
      0

/-- Right tensor-factor action `(id ⊗ B)` on `Fin (m * n) → k`. -/
def actRight {k : Type} [Field k] {m n : Nat}
    (B : (Fin n → k) → (Fin n → k)) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  fun p =>
    if hn : 0 < n then
      let j : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn⟩
      let i : Fin m := ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩
      B (fun s : Fin n => v (flatIdx i s)) j
    else
      0

/-- Tensor product of operators `(A ⊗ B) = (A ⊗ id) ∘ (id ⊗ B)`. -/
def tensorOp {k : Type} [Field k] {m n : Nat}
    (A : (Fin m → k) → (Fin m → k)) (B : (Fin n → k) → (Fin n → k))
    (v : Fin (m * n) → k) : Fin (m * n) → k :=
  actLeft A (actRight B v)

/-- Coproduct action `Δ(E) = E ⊗ K + 1 ⊗ E` on `M ⊗ N`. -/
def tensorE {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  vAdd (tensorOp M.opE N.opK v) (actRight N.opE v)

/-- Coproduct action `Δ(F) = F ⊗ 1 + K⁻¹ ⊗ F` on `M ⊗ N`. -/
def tensorF {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  vAdd (actLeft M.opF v) (tensorOp M.opKinv N.opF v)

/-- Coproduct action `Δ(K) = K ⊗ K` on `M ⊗ N`. -/
def tensorK {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  tensorOp M.opK N.opK v

/-- Coproduct action `Δ(K⁻¹) = K⁻¹ ⊗ K⁻¹` on `M ⊗ N`. -/
def tensorKinv {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) (v : Fin (m * n) → k) : Fin (m * n) → k :=
  tensorOp M.opKinv N.opKinv v

/-- Shifted quantum Casimir eigenvalue on `L(m)`: `c_m = q^{m+1} + q^{-(m+1)}`. -/
def casimirVal {k : Type} [Field k] (q : k) (m : Nat) : k :=
  q ^ (m + 1) + q⁻¹ ^ (m + 1)

/-- Shifted quantum Casimir operator `C_q = (q - q⁻¹)² F E + q K + q⁻¹ K⁻¹` on a `U_q(sl_2)`-module. -/
def casimirFun {k : Type} [Field k] {q : k} {m : Nat}
    (M : UqMod k q m) (v : Fin m → k) : Fin m → k :=
  vAdd (vSmul ((q - q⁻¹) ^ 2) (M.opF (M.opE v)))
       (vAdd (vSmul q (M.opK v)) (vSmul q⁻¹ (M.opKinv v)))

/-- Invariant cup vector coefficient `a_r = (-1)^r q^{r(d - r - 1)}` for `u_d ∈ L(d) ⊗ L(d)`. -/
def cupCoeff {k : Type} [Field k] (q : k) (d r : Nat) : k :=
  ((-1 : k) ^ r) * qPow q ((r : Int) * ((d : Int) - (r : Int) - 1))

/-- Invariant cap functional coefficient `β_r = (-1)^r q^{d + r(r - 1 - d)}` for `φ_d : L(d) ⊗ L(d) → k`. -/
def capCoeff {k : Type} [Field k] (q : k) (d r : Nat) : k :=
  ((-1 : k) ^ r) * qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int)))

/-- Generalized Temperley–Lieb cup-cap operator `e^(d) : w ↦ φ_d(w) · u_d` on `L(d) ⊗ L(d)`. -/
def tlCapCupFun {k : Type} [Field k] (q : k) (d : Nat)
    (v : Fin ((d + 1) * (d + 1)) → k) : Fin ((d + 1) * (d + 1)) → k :=
  let scalar : k :=
    finSum (fun r : Fin (d + 1) =>
      capCoeff q d r.val * v (flatIdx r ⟨d - r.val, by omega⟩))
  fun p =>
    let i : Nat := p.val / (d + 1)
    let j : Nat := p.val % (d + 1)
    if i + j = d then
      scalar * cupCoeff q d i
    else
      0

/-- Left-associated dimension `(d + 1)^n` for `L(d)^{⊗ n}`:
    `dimPow d 0 = 1`, `dimPow d (n + 1) = dimPow d n * (d + 1)`. -/
def dimPow (d : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => dimPow d n * (d + 1)

/-- Embed an operator `A` acting on the adjacent pair `(i, i + 1)` of `L(d)^{⊗ n}`
    (where `i + 1 < n`), using the factorization
    `dimPow d n = dimPow d i * ((d + 1) * (d + 1)) * dimPow d (n - i - 2)` via digit extraction. -/
def localAdjOp {k : Type} [Field k] (d n i : Nat)
    (A : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (v : Fin (dimPow d n) → k) : Fin (dimPow d n) → k :=
  let B : Nat := dimPow d (n - i - 2)
  let pairDim : Nat := (d + 1) * (d + 1)
  fun p =>
    if 0 < B then
      let low : Nat := p.val % B
      let rest : Nat := p.val / B
      let mid : Nat := rest % pairDim
      let high : Nat := rest / pairDim
      let slice : Fin pairDim → k := fun qIdx =>
        if hIdx : (high * pairDim + qIdx.val) * B + low < dimPow d n then
          v ⟨(high * pairDim + qIdx.val) * B + low, hIdx⟩
        else
          0
      if hmid : mid < pairDim then
        A slice ⟨mid, hmid⟩
      else
        0
    else
      0

/-- Dimension-preserving characterization of `L(d)` as a `U_q(sl_2)`-module. -/
def IsIrrepMod {k : Type} [Field k] {q : k} (d : Nat) (M : UqMod k q (d + 1)) : Prop :=
  M.opE = irrepE q d ∧ M.opF = irrepF d ∧ M.opK = irrepK q d ∧ M.opKinv = irrepKinv q d

/-- Characterization of the tensor product `M ⊗ N` with the Hopf coproduct `Δ`. -/
def IsTensorMod {k : Type} [Field k] {q : k} {m n : Nat}
    (M : UqMod k q m) (N : UqMod k q n) (MN : UqMod k q (m * n)) : Prop :=
  MN.opE = tensorE M N ∧ MN.opF = tensorF M N ∧
  MN.opK = tensorK M N ∧ MN.opKinv = tensorKinv M N

/-- Trivial `1`-dimensional `U_q(sl_2)`-module `L(0)`. -/
def IsTrivialMod {k : Type} [Field k] {q : k} (M : UqMod k q 1) : Prop :=
  IsIrrepMod 0 M

/-- Characterization of the `n`-fold tensor power `L(d)^{⊗ n}`:
    `L(d)^{⊗ 0} = L(0)` and `L(d)^{⊗ (n + 1)} = L(d)^{⊗ n} ⊗ L(d)`. -/
def IsTensorPowMod {k : Type} [Field k] {q : k} (d : Nat) :
    ∀ (n : Nat), UqMod k q (dimPow d n) → Prop
  | 0, M => IsTrivialMod M
  | n + 1, M =>
      ∃ (Mprev : UqMod k q (dimPow d n)) (Md : UqMod k q (d + 1)),
        IsTensorPowMod d n Mprev ∧ IsIrrepMod d Md ∧ IsTensorMod Mprev Md M

/-- Main theorem for MO-492358: complete structural, generator, and Temperley–Lieb
    characterization of `A_{d,n} = End_{U_q(sl_2)}(L(d)^{⊗ n})` over any field `k`
    with generic `q ∈ kˣ`. -/
theorem main :
    ∀ (k : Type) [Field k] (q : k), IsGenericQ q →
      -- Part 1: Existence of `L(d)`, tensor products `L(d)^{⊗ n}`, and Schur's lemma
      (∀ d : Nat, ∃ L : UqMod k q (d + 1), IsIrrepMod d L) ∧
      (∀ (m n : Nat) (M : UqMod k q m) (N : UqMod k q n),
        ∃ MN : UqMod k q (m * n), IsTensorMod M N MN) ∧
      (∀ (d : Nat) (L : UqMod k q (d + 1)), IsIrrepMod d L →
        ∀ T : UqEnd L, ∃ c : k, UqHomEq T (uqSmul c (uqId L))) ∧
      (∀ (d₁ d₂ : Nat) (L₁ : UqMod k q (d₁ + 1)) (L₂ : UqMod k q (d₂ + 1)),
        IsIrrepMod d₁ L₁ → IsIrrepMod d₂ L₂ → d₁ ≠ d₂ →
        ∀ f : UqHom L₁ L₂, UqHomEq f (uqZero L₁ L₂)) ∧
      -- Part 2: Complete structure of `A_{d,2} ≅ k^{d+1}` and single-generator presentation
      -- via the central Casimir operator `C_q` (refuting the naive `d`-generator lower bound)
      (∀ (d : Nat) (Ld : UqMod k q (d + 1)) (L2 : UqMod k q ((d + 1) * (d + 1))),
        IsIrrepMod d Ld → IsTensorMod Ld Ld L2 →
        ∃ (C : UqEnd L2) (p : Fin (d + 1) → UqEnd L2),
          (∀ v, C.toFun v = casimirFun L2 v) ∧
          -- Complete orthogonal system of nonzero central idempotents
          (∀ i j : Fin (d + 1),
            UqHomEq (uqComp (p i) (p j)) (if i = j then p i else uqZero L2 L2)) ∧
          (UqHomEq (uqFinSum p) (uqId L2)) ∧
          (∀ i : Fin (d + 1), ¬ UqHomEq (p i) (uqZero L2 L2)) ∧
          -- Exact `k`-algebra isomorphism `A_{d,2} ≅ k^{d+1}` (commutative, dim `d + 1`)
          (∀ T : UqEnd L2, ∃ lam : Fin (d + 1) → k,
            UqHomEq T (uqFinSum (fun i => uqSmul (lam i) (p i))) ∧
            (∀ lam' : Fin (d + 1) → k,
              UqHomEq T (uqFinSum (fun i => uqSmul (lam' i) (p i))) → lam' = lam)) ∧
          (∀ S T : UqEnd L2, UqHomEq (uqComp S T) (uqComp T S)) ∧
          -- Single-generator presentation: every `T ∈ A_{d,2}` is a polynomial of degree ≤ d in `C`
          (∀ T : UqEnd L2, ∃ coeffs : Fin (d + 1) → k,
            UqHomEq T (uqEvalPoly coeffs C)) ∧
          -- Minimal polynomial of `C`: `∏_{j=0}^d (C - c_{2j} · id) = 0` and no lower degree vanishes
          (UqHomEq
            (uqFinProd (fun j : Fin (d + 1) =>
              uqAdd C (uqSmul (- casimirVal q (2 * j.val)) (uqId L2))))
            (uqZero L2 L2)) ∧
          (∀ coeffs : Fin (d + 1) → k,
            UqHomEq (uqEvalPoly coeffs C) (uqZero L2 L2) → ∀ r, coeffs r = 0)) ∧
      -- Part 3: Generalized Temperley–Lieb subalgebra `TL_n([d + 1]_q) → A_{d,n}` for all `d, n`
      (∀ (d n : Nat) (M : UqMod k q (dimPow d n)),
        IsTensorPowMod d n M →
        ∃ e : ∀ (i : Nat), i + 1 < n → UqEnd M,
          (∀ i hi v, (e i hi).toFun v = localAdjOp d n i (tlCapCupFun q d) v) ∧
          (∀ i hi, UqHomEq (uqComp (e i hi) (e i hi)) (uqSmul (qInt q (d + 1)) (e i hi))) ∧
          (∀ i (hi : i + 1 < n) (hi1 : i + 2 < n),
            UqHomEq (uqComp (e i hi) (uqComp (e (i + 1) hi1) (e i hi))) (e i hi) ∧
            UqHomEq (uqComp (e (i + 1) hi1) (uqComp (e i hi) (e (i + 1) hi1))) (e (i + 1) hi1)) ∧
          (∀ i j (hi : i + 1 < n) (hj : j + 1 < n),
            i + 2 ≤ j → UqHomEq (uqComp (e i hi) (e j hj)) (uqComp (e j hj) (e i hi)))) ∧
      -- Part 4: Explicit bases for `A_{1,2} ≅ TL_2(q + q⁻¹)`, `A_{1,3} ≅ TL_3(q + q⁻¹)`, and `A_{2,2}`
      ((∀ (M : UqMod k q (dimPow 1 2)), IsTensorPowMod 1 2 M →
        ∃ e0 : UqEnd M,
          (∀ v, e0.toFun v = localAdjOp 1 2 0 (tlCapCupFun q 1) v) ∧
          UqHomEq (uqComp e0 e0) (uqSmul (q + q⁻¹) e0) ∧
          (∀ T : UqEnd M, ∃ a b : k,
            UqHomEq T (uqAdd (uqSmul a (uqId M)) (uqSmul b e0)) ∧
            (∀ a' b' : k, UqHomEq T (uqAdd (uqSmul a' (uqId M)) (uqSmul b' e0)) →
              a' = a ∧ b' = b))) ∧
       (∀ (M : UqMod k q (dimPow 1 3)), IsTensorPowMod 1 3 M →
        ∃ (e0 e1 : UqEnd M),
          (∀ v, e0.toFun v = localAdjOp 1 3 0 (tlCapCupFun q 1) v) ∧
          (∀ v, e1.toFun v = localAdjOp 1 3 1 (tlCapCupFun q 1) v) ∧
          (∀ T : UqEnd M, ∃ c0 c1 c2 c3 c4 : k,
            let comb (a0 a1 a2 a3 a4 : k) : UqEnd M :=
              uqAdd (uqSmul a0 (uqId M))
                (uqAdd (uqSmul a1 e0)
                  (uqAdd (uqSmul a2 e1)
                    (uqAdd (uqSmul a3 (uqComp e0 e1)) (uqSmul a4 (uqComp e1 e0)))))
            UqHomEq T (comb c0 c1 c2 c3 c4) ∧
            (∀ a0 a1 a2 a3 a4 : k, UqHomEq T (comb a0 a1 a2 a3 a4) →
              a0 = c0 ∧ a1 = c1 ∧ a2 = c2 ∧ a3 = c3 ∧ a4 = c4))) ∧
       (∀ (M : UqMod k q (dimPow 2 2)), IsTensorPowMod 2 2 M →
        ∃ (e0 C : UqEnd M),
          (∀ v, e0.toFun v = localAdjOp 2 2 0 (tlCapCupFun q 2) v) ∧
          (∀ v, C.toFun v = casimirFun M v) ∧
          UqHomEq (uqComp e0 e0) (uqSmul (qInt q 3) e0) ∧
          UqHomEq (uqComp C e0) (uqSmul (casimirVal q 0) e0) ∧
          UqHomEq
            (uqComp (uqAdd C (uqSmul (- casimirVal q 0) (uqId M)))
              (uqComp (uqAdd C (uqSmul (- casimirVal q 2) (uqId M)))
                (uqAdd C (uqSmul (- casimirVal q 4) (uqId M)))))
            (uqZero M M) ∧
          (∀ T : UqEnd M, ∃ a b c : k,
            let comb (x y z : k) : UqEnd M :=
              uqAdd (uqSmul x (uqId M)) (uqAdd (uqSmul y e0) (uqSmul z C))
            UqHomEq T (comb a b c) ∧
            (∀ x y z : k, UqHomEq T (comb x y z) → x = a ∧ y = b ∧ z = c)))) := by
  sorry

end OMA.S_mo_492358

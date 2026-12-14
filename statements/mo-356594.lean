import Mathlib.Logic.Basic

/-!
# MathOverflow 356594: On a formula for the Auslander-Reiten translate

Let $A$ be a finite-rank free algebra over a commutative ring $R$ (in particular, a
finite-dimensional $k$-algebra), with enveloping algebra $A^e = A \otimes_R A^{\mathrm{op}}$,
dual bimodule $D(A) = \operatorname{Hom}_R(A, R)$, and Nakayama functors
$\nu_A(-) = D(A) \otimes_A (-)$ and $\nu_{A^e}(-) = D(A^e) \otimes_{A^e} (-)$.

We answer the question of whether $\nu_{A^e}(\Omega^2_{A^e}(A)) \otimes_A M$ admits a
tensor-free global formula for $\tau_A(M)$ in three parts:
1. **Exact bimodule Nakayama decomposition**: for every finite-rank free $R$-algebra $A$,
   every $R$-central $A$-$A$-bimodule $X$ (i.e. left $A^e$-module), and every left $A$-module $M$,
   there is a canonical $A$-module isomorphism
   $$\nu_{A^e}(X) \otimes_A M \;\xrightarrow{\;\sim\;}\; \nu_A\!\big(X \otimes_A \nu_A(M)\big).$$
2. **Global formula corollary**: whenever $X \otimes_A \nu_A(M) \cong Y \oplus P'$ as left
   $A$-modules (as for $X = \Omega^2_{A^e}(A)$ and $Y = \Omega^2_A(\nu_A(M))$), we obtain an
   $A$-module isomorphism
   $$\nu_{A^e}(X) \otimes_A M \;\xrightarrow{\;\sim\;}\; \nu_A(Y) \oplus \nu_A(P'),$$
   showing that the Nakayama functor $\nu_A$ appears **twice** ($\nu_A \circ \Omega^2_A \circ \nu_A(M)$)
   and the extra summand $\nu_A(P')$ is injective rather than projective.
3. **Concrete non-symmetric Frobenius witness**: on the $4$-dimensional selfinjective
   $\mathbb{F}_2$-algebra $A = \mathbb{F}_2(0 \rightleftarrows 1)/\mathrm{rad}^2$ (with
   non-trivial Nakayama automorphism $\sigma$ swapping $0 \leftrightarrow 1$, $\alpha \leftrightarrow \beta$
   and $D(A) \cong {}_1 A_\sigma$), for the simple module $S_0$ we have $\nu_A(S_0) \cong S_1$,
   $\nu_A(S_1) \cong S_0$, and $\nu_{A^e}(A) \otimes_A S_0 \cong S_0$, whereas $S_0 \not\cong S_1$
   as $A$-modules. Thus $\nu_{A^e}(X) \otimes_A M$ genuinely differs from $\nu_A(X \otimes_A M)$
   and $\tau_A(M)$ even for selfinjective algebras.
-/

namespace OMA.S_mo_356594

/-- A commutative ring presented by its carrier, operations, and ring axioms. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Sum over `Fin m` in a commutative ring. -/
def rFinSum (R : CommRingData) : ∀ {m : Nat}, (Fin m → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | m + 1, f => R.add (f ⟨0, Nat.zero_lt_succ m⟩) (rFinSum R (fun i => f i.succ))

/-- Standard basis vector `e_i` in `Fin d → R`. -/
def stdBasis (R : CommRingData) (d : Nat) (i : Fin d) : Fin d → R.Carrier :=
  fun j => if i = j then R.one else R.zero

/-- Pointwise addition on `Fin d → R`. -/
def vecAdd (R : CommRingData) {d : Nat} (u v : Fin d → R.Carrier) : Fin d → R.Carrier :=
  fun i => R.add (u i) (v i)

/-- Pointwise scalar multiplication on `Fin d → R`. -/
def vecSmul (R : CommRingData) {d : Nat} (r : R.Carrier) (u : Fin d → R.Carrier) :
    Fin d → R.Carrier :=
  fun i => R.mul r (u i)

/-- Standard pairing `⟨φ, u⟩ = ∑_i φ(i) · u(i)` on `Fin d → R`. -/
def vecPair (R : CommRingData) {d : Nat} (φ u : Fin d → R.Carrier) : R.Carrier :=
  rFinSum R (fun i => R.mul (φ i) (u i))

/-- Double pairing `⟨Λ, u ⊗ v⟩ = ∑_{i, j} Λ(i, j) · u(i) · v(j)` on `Fin d → Fin d → R`. -/
def matPair (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u v : Fin d → R.Carrier) : R.Carrier :=
  rFinSum R (fun i => rFinSum R (fun j => R.mul (Λ i j) (R.mul (u i) (v j))))

/--
A finite-rank free associative `R`-algebra `A` of rank `d`, with underlying `R`-module
`Fin d → R` and `R`-bilinear associative unital multiplication.
-/
structure FinFreeAlg (R : CommRingData) (d : Nat) where
  one : Fin d → R.Carrier
  mul : (Fin d → R.Carrier) → (Fin d → R.Carrier) → (Fin d → R.Carrier)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (vecAdd R b c) = vecAdd R (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (vecAdd R a b) c = vecAdd R (mul a c) (mul b c)
  mul_smul : ∀ r a b, mul a (vecSmul R r b) = vecSmul R r (mul a b)
  smul_mul : ∀ r a b, mul (vecSmul R r a) b = vecSmul R r (mul a b)

/-- Operations of a left `A`-module on a given carrier type `α`. -/
structure LeftAct (R : CommRingData) (d : Nat) (α : Type) where
  zero : α
  add : α → α → α
  lsmul : (Fin d → R.Carrier) → α → α

/-- Operations of a right `A`-module on a given carrier type `α`. -/
structure RightAct (R : CommRingData) (d : Nat) (α : Type) where
  zero : α
  add : α → α → α
  rsmul : α → (Fin d → R.Carrier) → α

/-- A left `A`-module structure on a specified carrier `α`. -/
structure LeftModOn {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (α : Type)
    extends LeftAct R d α where
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  lsmul_add : ∀ a x y, lsmul a (add x y) = add (lsmul a x) (lsmul a y)
  add_lsmul : ∀ a b x, lsmul (vecAdd R a b) x = add (lsmul a x) (lsmul b x)
  lsmul_zero : ∀ a, lsmul a zero = zero
  zero_lsmul : ∀ x, lsmul (fun _ => R.zero) x = zero
  lsmul_mul : ∀ a b x, lsmul (A.mul a b) x = lsmul a (lsmul b x)
  one_lsmul : ∀ x, lsmul A.one x = x

/-- A right `A`-module structure on a specified carrier `α`. -/
structure RightModOn {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (α : Type)
    extends RightAct R d α where
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  rsmul_add : ∀ x y a, rsmul (add x y) a = add (rsmul x a) (rsmul y a)
  add_rsmul : ∀ x a b, rsmul x (vecAdd R a b) = add (rsmul x a) (rsmul x b)
  rsmul_zero : ∀ a, rsmul zero a = zero
  zero_rsmul : ∀ x, rsmul x (fun _ => R.zero) = zero
  rsmul_mul : ∀ x a b, rsmul x (A.mul a b) = rsmul (rsmul x a) b
  rsmul_one : ∀ x, rsmul x A.one = x

/-- A bundled left `A`-module. -/
structure LeftMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) where
  Carrier : Type
  inst : LeftModOn A Carrier

/-- An `R`-central `A`-`A`-bimodule (equivalently, a left `A^e`-module for `A^e = A ⊗_R A^op`). -/
structure Bimod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  lsmul : (Fin d → R.Carrier) → Carrier → Carrier
  rsmul : Carrier → (Fin d → R.Carrier) → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  lsmul_add : ∀ a x y, lsmul a (add x y) = add (lsmul a x) (lsmul a y)
  add_lsmul : ∀ a b x, lsmul (vecAdd R a b) x = add (lsmul a x) (lsmul b x)
  lsmul_zero : ∀ a, lsmul a zero = zero
  zero_lsmul : ∀ x, lsmul (fun _ => R.zero) x = zero
  lsmul_mul : ∀ a b x, lsmul (A.mul a b) x = lsmul a (lsmul b x)
  one_lsmul : ∀ x, lsmul A.one x = x
  rsmul_add : ∀ x y a, rsmul (add x y) a = add (rsmul x a) (rsmul y a)
  add_rsmul : ∀ x a b, rsmul x (vecAdd R a b) = add (rsmul x a) (rsmul x b)
  rsmul_zero : ∀ a, rsmul zero a = zero
  zero_rsmul : ∀ x, rsmul x (fun _ => R.zero) = zero
  rsmul_mul : ∀ x a b, rsmul x (A.mul a b) = rsmul (rsmul x a) b
  rsmul_one : ∀ x, rsmul x A.one = x
  lr_assoc : ∀ a x b, lsmul a (rsmul x b) = rsmul (lsmul a x) b
  r_central : ∀ r x, lsmul (vecSmul R r A.one) x = rsmul x (vecSmul R r A.one)

/-- Underlying right `A`-action of an `A`-`A`-bimodule. -/
def Bimod.toRightAct {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) : RightAct R d X.Carrier where
  zero := X.zero
  add := X.add
  rsmul := X.rsmul

/-- Direct sum `M₁ ⊕ M₂` of two left `A`-modules (as `LeftAct`). -/
def DirectSumAct {R : CommRingData} {d : Nat} {α β : Type}
    (M₁ : LeftAct R d α) (M₂ : LeftAct R d β) : LeftAct R d (α × β) where
  zero := (M₁.zero, M₂.zero)
  add p q := (M₁.add p.1 q.1, M₂.add p.2 q.2)
  lsmul a p := (M₁.lsmul a p.1, M₂.lsmul a p.2)

/-- Left `A`-module isomorphism between two left `A`-actions. -/
structure LeftActIso {R : CommRingData} {d : Nat} {α β : Type}
    (M : LeftAct R d α) (N : LeftAct R d β) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_lsmul : ∀ a x, toFun (M.lsmul a x) = N.lsmul a (toFun x)

/-- Left `A`-action on the dual bimodule `D(A)`: `(a · φ)(u) = φ(u · a)`. -/
def daLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ : Fin d → R.Carrier) : Fin d → R.Carrier :=
  fun k => vecPair R φ (A.mul (stdBasis R d k) a)

/-- Right `A`-action on the dual bimodule `D(A)`: `(φ · b)(u) = φ(b · u)`. -/
def daRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ b : Fin d → R.Carrier) : Fin d → R.Carrier :=
  fun k => vecPair R φ (A.mul b (stdBasis R d k))

/-- Right `A`-action data on `D(A)`. -/
def daRightActData {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) :
    RightAct R d (Fin d → R.Carrier) where
  zero := fun _ => R.zero
  add := vecAdd R
  rsmul := daRightAct A

/-- Left `A^e`-action on `D(A^e)` (its `A`-`A`-bimodule structure): `(a · Λ · b)(u ⊗ v) = Λ(u a ⊗ b v)`. -/
def daeLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    Fin d → Fin d → R.Carrier :=
  fun i j => matPair R Λ (A.mul (stdBasis R d i) a) (A.mul b (stdBasis R d j))

/-- Right `A^e`-action on `D(A^e)` (used in `D(A^e) ⊗_{A^e} -`): `(Λ · (a ⊗ b^op))(u ⊗ v) = Λ(a u ⊗ v b)`. -/
def daeRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Λ : Fin d → Fin d → R.Carrier) (a b : Fin d → R.Carrier) :
    Fin d → Fin d → R.Carrier :=
  fun i j => matPair R Λ (A.mul a (stdBasis R d i)) (A.mul (stdBasis R d j) b)

/-- Equivalence relation defining the tensor product `N ⊗_A M` on formal finite sums. -/
inductive TensARel {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) :
    List (α × β) → List (α × β) → Prop
  | refl (l) : TensARel N M l l
  | symm {l₁ l₂} : TensARel N M l₁ l₂ → TensARel N M l₂ l₁
  | trans {l₁ l₂ l₃} : TensARel N M l₁ l₂ → TensARel N M l₂ l₃ → TensARel N M l₁ l₃
  | append_cong {l₁ l₂ r₁ r₂} :
      TensARel N M l₁ l₂ → TensARel N M r₁ r₂ → TensARel N M (l₁ ++ r₁) (l₂ ++ r₂)
  | append_comm (l₁ l₂) : TensARel N M (l₁ ++ l₂) (l₂ ++ l₁)
  | add_left (n₁ n₂ m) : TensARel N M [(N.add n₁ n₂, m)] [(n₁, m), (n₂, m)]
  | add_right (n m₁ m₂) : TensARel N M [(n, M.add m₁ m₂)] [(n, m₁), (n, m₂)]
  | zero_left (m) : TensARel N M [(N.zero, m)] []
  | zero_right (n) : TensARel N M [(n, M.zero)] []
  | act_bal (n a m) : TensARel N M [(N.rsmul n a, m)] [(n, M.lsmul a m)]

/-- Carrier of the tensor product `N ⊗_A M`. -/
def TensA {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) : Type :=
  Quot (TensARel N M)

/-- Pure tensor `n ⊗ m` in `N ⊗_A M`. -/
def tensAPure {R : CommRingData} {d : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (n : α) (m : β) : TensA N M :=
  Quot.mk (TensARel N M) [(n, m)]

/-- Equivalence relation defining `D(A^e) ⊗_{A^e} X` on formal finite sums. -/
inductive NuAeRel {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) :
    List ((Fin d → Fin d → R.Carrier) × X.Carrier) →
    List ((Fin d → Fin d → R.Carrier) × X.Carrier) → Prop
  | refl (l) : NuAeRel A X l l
  | symm {l₁ l₂} : NuAeRel A X l₁ l₂ → NuAeRel A X l₂ l₁
  | trans {l₁ l₂ l₃} : NuAeRel A X l₁ l₂ → NuAeRel A X l₂ l₃ → NuAeRel A X l₁ l₃
  | append_cong {l₁ l₂ r₁ r₂} :
      NuAeRel A X l₁ l₂ → NuAeRel A X r₁ r₂ → NuAeRel A X (l₁ ++ r₁) (l₂ ++ r₂)
  | append_comm (l₁ l₂) : NuAeRel A X (l₁ ++ l₂) (l₂ ++ l₁)
  | add_left (Λ₁ Λ₂ x) :
      NuAeRel A X [(fun i j => R.add (Λ₁ i j) (Λ₂ i j), x)] [(Λ₁, x), (Λ₂, x)]
  | add_right (Λ x₁ x₂) : NuAeRel A X [(Λ, X.add x₁ x₂)] [(Λ, x₁), (Λ, x₂)]
  | zero_left (x) : NuAeRel A X [(fun _ _ => R.zero, x)] []
  | zero_right (Λ) : NuAeRel A X [(Λ, X.zero)] []
  | act_bal (Λ a b x) :
      NuAeRel A X [(daeRightAct A Λ a b, x)] [(Λ, X.lsmul a (X.rsmul x b))]

/-- Carrier of the enveloping Nakayama functor `ν_{A^e}(X) = D(A^e) ⊗_{A^e} X`. -/
def NuAe {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) : Type :=
  Quot (NuAeRel A X)

/-- Pure tensor `Λ ⊗ x` in `ν_{A^e}(X)`. -/
def nuAePure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A}
    (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) : NuAe A X :=
  Quot.mk (NuAeRel A X) [(Λ, x)]

/--
Main theorem answering MathOverflow 356594:
1. **Exact bimodule Nakayama decomposition & global formula**: for every commutative ring `R`,
   every finite-rank free `R`-algebra `A`, every `R`-central `A`-`A`-bimodule `X`, and every left
   `A`-module `M`, the Nakayama functors `ν_A(N) = D(A) ⊗_A N`, `X ⊗_A N`, and `ν_{A^e}(X) ⊗_A M`
   carry genuine left `A`-module structures (compatible with the standard actions on pure tensors),
   and there is an `A`-module isomorphism
   `ν_{A^e}(X) ⊗_A M ≅ ν_A(X ⊗_A ν_A(M))`.
   Moreover, whenever `X ⊗_A ν_A(M) ≅ Y ⊕ P'` as left `A`-modules (as for `X = Ω^2_{A^e}(A)` and
   `Y = Ω^2_A(ν_A(M))`), we obtain `ν_{A^e}(X) ⊗_A M ≅ ν_A(Y) ⊕ ν_A(P')`.
2. **Concrete non-symmetric Frobenius witness**: there exists a 4-dimensional Frobenius
   `F_2`-algebra `A = F_2(0 ⇄ 1)/rad^2` with non-trivial Nakayama automorphism `σ` (`σ² = id`,
   `σ ≠ id`, `D(A) ≅ _1 A_σ`) and simple modules `S_0, S_1` such that `ν_A(S_0) ≅ S_1`,
   `ν_A(S_1) ≅ S_0`, and `ν_{A^e}(A) ⊗_A S_0 ≅ S_0`, whereas `¬ Nonempty (LeftActIso S_0 S_1)`,
   showing that `ν_{A^e}(X) ⊗_A M` genuinely differs from `ν_A(X ⊗_A M)` and `τ_A(M)` even when
   `A` is selfinjective.
-/
theorem main :
    (∀ (R : CommRingData) (d : Nat) (A : FinFreeAlg R d),
      ∃ (nuA : ∀ (M : LeftMod A), LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct))
        (bimodTens : ∀ (X : Bimod A) (M : LeftMod A), LeftModOn A (TensA X.toRightAct M.inst.toLeftAct))
        (nuAeRight : ∀ (X : Bimod A), RightModOn A (NuAe A X))
        (nuAeTens : ∀ (X : Bimod A) (M : LeftMod A),
          LeftModOn A (TensA (nuAeRight X).toRightAct M.inst.toLeftAct)),
        (∀ M a φ m,
          (nuA M).lsmul a (tensAPure φ m) = tensAPure (daLeftAct A a φ) m) ∧
        (∀ X M a x m,
          (bimodTens X M).lsmul a (tensAPure x m) = tensAPure (X.lsmul a x) m) ∧
        (∀ X Λ x b,
          (nuAeRight X).rsmul (nuAePure Λ x) b = nuAePure (daeLeftAct A A.one b Λ) x) ∧
        (∀ X M a Λ x m,
          (nuAeTens X M).lsmul a (tensAPure (nuAePure Λ x) m) =
            tensAPure (nuAePure (daeLeftAct A a A.one Λ) x) m) ∧
        (∀ (X : Bimod A) (M : LeftMod A),
          Nonempty (LeftActIso
            (nuAeTens X M).toLeftAct
            (nuA ⟨_, bimodTens X ⟨_, nuA M⟩⟩).toLeftAct)) ∧
        (∀ (X : Bimod A) (M Y P : LeftMod A),
          Nonempty (LeftActIso
            (bimodTens X ⟨_, nuA M⟩).toLeftAct
            (DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct)) →
          Nonempty (LeftActIso
            (nuAeTens X M).toLeftAct
            (DirectSumAct (nuA Y).toLeftAct (nuA P).toLeftAct)))) ∧
    (∃ (R : CommRingData) (A : FinFreeAlg R 4)
       (σ : (Fin 4 → R.Carrier) → (Fin 4 → R.Carrier))
       (F : (Fin 4 → R.Carrier) → (Fin 4 → R.Carrier))
       (regA : Bimod A)
       (S0 S1 : LeftMod A)
       (nuA : ∀ (M : LeftMod A), LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct))
       (nuAeA : RightModOn A (NuAe A regA))
       (nuAeATens : ∀ (M : LeftMod A), LeftModOn A (TensA nuAeA.toRightAct M.inst.toLeftAct)),
      (∀ a b, σ (A.mul a b) = A.mul (σ a) (σ b)) ∧
      (∀ a, σ (σ a) = a) ∧
      (∃ a, σ a ≠ a) ∧
      (∀ x y, F x = F y → x = y) ∧
      (∀ φ, ∃ x, F x = φ) ∧
      (∀ a x, F (A.mul a x) = daLeftAct A a (F x)) ∧
      (∀ x b, F (A.mul x (σ b)) = daRightAct A (F x) b) ∧
      (∃ h : regA.Carrier = (Fin 4 → R.Carrier),
        (∀ a x, cast h (regA.lsmul a x) = A.mul a (cast h x)) ∧
        (∀ x b, cast h (regA.rsmul x b) = A.mul (cast h x) b)) ∧
      (∀ M a φ m,
        (nuA M).lsmul a (tensAPure φ m) = tensAPure (daLeftAct A a φ) m) ∧
      (∀ Λ x b,
        nuAeA.rsmul (nuAePure Λ x) b = nuAePure (daeLeftAct A A.one b Λ) x) ∧
      (∀ M a Λ x m,
        (nuAeATens M).lsmul a (tensAPure (nuAePure Λ x) m) =
          tensAPure (nuAePure (daeLeftAct A a A.one Λ) x) m) ∧
      Nonempty (LeftActIso (nuA S0).toLeftAct S1.inst.toLeftAct) ∧
      Nonempty (LeftActIso (nuA S1).toLeftAct S0.inst.toLeftAct) ∧
      Nonempty (LeftActIso (nuAeATens S0).toLeftAct S0.inst.toLeftAct) ∧
      ¬ Nonempty (LeftActIso S0.inst.toLeftAct S1.inst.toLeftAct)) := by
  sorry

end OMA.S_mo_356594

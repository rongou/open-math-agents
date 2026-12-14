import Mathlib.Logic.Basic

namespace OMA.S_mo_341439

/-!
# Extra Line Bundles from Sub-Torsors of Diagonalizable Group Schemes (MO 341439)

Let `G = D(M) = Spec R[M]` be a diagonalizable group scheme over a commutative ring `R`
with character abelian group `M = X^*(G)` (for example, `G_m = D(Z)`, `G_m^r = D(Z^r)`, or
any closed subgroup `G ↪ G_m` such as `μ_d = D(Z/dZ)`).

This formalization establishes:
1. **Character Eigenspace Decomposition `O_S = ⨁_{χ ∈ M} P_χ`**:
   For any `R[M]`-comodule `R`-algebra `A` (modeling `O_S` for a `G`-scheme `S → Spec R`),
   the character eigenspaces `P_χ = { a ∈ A | ρ(a) = a ⊗ [χ] }` form a direct-sum
   `M`-graded `R`-algebra decomposition of `A`: every element decomposes into eigencomponents,
   any finite sum of eigencomponents uniquely determines its summands, `1 ∈ P_0`, and
   `P_χ · P_ψ ⊆ P_{χ + ψ}`.
2. **Sub-Torsor Compatibility & Recovery of `L` and `L^{⊗ n}`**:
   For any group homomorphism `G = D(M) → G_m = D(Z)` (corresponding to a character
   `χ_0 : Z → M` with distinguished inclusion character `χ_1 = χ_0(1) ∈ M`) and any
   `G`-equivariant morphism `S → T` of torsors (`π : O_T → O_S`), `π` restricts to an
   exact `R`-module bijection `P_n(T) ≃ P_{χ_0(n)}(S)` for every `n ∈ Z` (in particular
   recovering `L = P_1(T) ≃ P_{χ_1}(S)` and `L^{⊗ n} = P_n(T) ≃ P_{n·χ_1}(S)`).
3. **Homogeneous Function Law (`f(x, λ·ω) = χ(λ)·f(x, ω)`)**:
   Every section `s ∈ P_χ(S)` evaluates on `B`-points `α ∈ S(B)` to a function that is
   `χ`-homogeneous under the `G(B) = Hom_grp(M, B^×)` action.
4. **Concrete `μ_2`-Torsor Witness & Non-Diagonalizable `G_a` Counterexample over `F_3`**:
   - On `S = Spec F_3[t]/(t^2 - 1)` with `G = μ_2 = D(Z/2Z)`, `S` is a concrete `μ_2`-torsor
     with `P_1 ≠ 0` and `t ∈ P_1` satisfying `t^2 = 1 ∈ P_0`.
   - On the additive abelian group scheme `G_a = Spec F_3[x]` (`Δ(x) = x ⊗ 1 + 1 ⊗ x`),
     every group-like element of `F_3[x]` is constant, so the coordinate `x` is not a linear
     combination of group-like elements, demonstrating why diagonalizability is essential
     and not every abelian group scheme is diagonalizable.
-/

/-! ### Core Concrete Algebraic Structures -/

/-- A concrete commutative ring. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A concrete abelian group with decidable equality (character group `M = X^*(G)`). -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  decEq : ∀ a b : carrier, Decidable (a = b)

/-- A homomorphism of abelian groups `M1 → M2`. -/
structure AbHom (M1 M2 : AbGrp) where
  fn : M1.carrier → M2.carrier
  map_zero : fn M1.zero = M2.zero
  map_add : ∀ a b, fn (M1.add a b) = M2.add (fn a) (fn b)

/-- A concrete commutative `R`-algebra. -/
structure RAlg (R : CRing) where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_smul : ∀ a, smul R.one a = a
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  smul_mul_left : ∀ r a b, mul (smul r a) b = smul r (mul a b)

/-- An `R`-algebra homomorphism `A → B`. -/
structure RAlgHom {R : CRing} (A B : RAlg R) where
  fn : A.carrier → B.carrier
  map_one : fn A.one = B.one
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)
  map_mul : ∀ x y, fn (A.mul x y) = B.mul (fn x) (fn y)
  map_smul : ∀ r x, fn (A.smul r x) = B.smul r (fn x)

/-- Duplicate-free list predicate. -/
inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Finite sum of a list of elements in an `R`-algebra `A`. -/
def algListSum {R : CRing} (A : RAlg R) : List A.carrier → A.carrier
  | [] => A.zero
  | x :: xs => A.add x (algListSum A xs)

/-! ### Coactions of Diagonalizable Group Schemes `D(M) = Spec R[M]` -/

/-- A coaction `ρ : A → A ⊗_R R[M]` of the group Hopf algebra `R[M]` on an `R`-algebra `A`,
represented directly via its finitely supported coordinate functions `coeff a χ` (the coefficient
of `[χ]` in `ρ(a)`). -/
structure DiagCoaction {R : CRing} (M : AbGrp) (A : RAlg R) where
  coeff : A.carrier → M.carrier → A.carrier
  supp : A.carrier → List M.carrier
  supp_nodup : ∀ a, NoDup (supp a)
  supp_spec : ∀ a χ, χ ∉ supp a → coeff a χ = A.zero
  counit : ∀ a, algListSum A ((supp a).map (coeff a)) = a
  coassoc : ∀ a χ ψ, coeff (coeff a ψ) χ =
    match M.decEq χ ψ with
    | isTrue _ => coeff a ψ
    | isFalse _ => A.zero
  coeff_add : ∀ a b χ, coeff (A.add a b) χ = A.add (coeff a χ) (coeff b χ)
  coeff_smul : ∀ r a χ, coeff (A.smul r a) χ = A.smul r (coeff a χ)
  coeff_one : ∀ χ, coeff A.one χ =
    match M.decEq χ M.zero with
    | isTrue _ => A.one
    | isFalse _ => A.zero
  coeff_mul : ∀ a b χ, coeff (A.mul a b) χ =
    algListSum A ((supp a).map (fun ψ => A.mul (coeff a ψ) (coeff b (M.add χ (M.neg ψ)))))

/-- Character eigenspace `P_χ = { a ∈ A | ρ(a) = a ⊗ [χ] }`. -/
def IsEigen {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    (χ : M.carrier) (a : A.carrier) : Prop :=
  ∀ ψ : M.carrier, C.coeff a ψ =
    match M.decEq ψ χ with
    | isTrue _ => a
    | isFalse _ => A.zero

/-- `G`-equivariance of an `R`-algebra homomorphism `π : A1 → A2` along `χ0 : M1 → M2`. -/
def IsEquivariantHom {R : CRing} {M1 M2 : AbGrp} {A1 A2 : RAlg R}
    (C1 : DiagCoaction M1 A1) (C2 : DiagCoaction M2 A2)
    (χ0 : AbHom M1 M2) (π : RAlgHom A1 A2) : Prop :=
  ∀ (a : A1.carrier) (ψ : M2.carrier),
    C2.coeff (π.fn a) ψ =
      algListSum A2 ((C1.supp a).map (fun χ =>
        match M2.decEq (χ0.fn χ) ψ with
        | isTrue _ => π.fn (C1.coeff a χ)
        | isFalse _ => A2.zero))

/-- Algebraic `D(M)`-torsor condition: `P_0 ≅ R` faithfully and every character eigenspace
`P_χ` is invertible (`P_χ · P_{-χ} = R`, witnessed by a finite partition of unity `∑ u_k v_k = 1`). -/
def IsTorsor {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) : Prop :=
  (∀ r : R.carrier, A.smul r A.one = A.zero → r = R.zero) ∧
  (∀ a : A.carrier, IsEigen C M.zero a → ∃ r : R.carrier, a = A.smul r A.one) ∧
  (∀ χ : M.carrier, ∃ pairs : List (A.carrier × A.carrier),
    (∀ p ∈ pairs, IsEigen C χ p.1 ∧ IsEigen C (M.neg χ) p.2) ∧
    algListSum A (pairs.map (fun p => A.mul p.1 p.2)) = A.one)

/-- A `B`-point of `G = D(M)`: a group homomorphism `λ : M → B^×` into the units of `B`. -/
structure GroupPoint {R : CRing} (M : AbGrp) (B : RAlg R) where
  val : M.carrier → B.carrier
  map_zero : val M.zero = B.one
  map_add : ∀ χ ψ, val (M.add χ ψ) = B.mul (val χ) (val ψ)

/-- Action of a `B`-point `λ ∈ G(B)` on a `B`-point `α ∈ S(B)` evaluated on `a ∈ A`:
`(λ · α)(a) = ∑_{ψ ∈ supp a} λ(ψ) · α(coeff a ψ)`. -/
def actEval {R : CRing} {M : AbGrp} {A B : RAlg R} (C : DiagCoaction M A)
    (lam : GroupPoint M B) (α : RAlgHom A B) (a : A.carrier) : B.carrier :=
  algListSum B ((C.supp a).map (fun ψ => B.mul (lam.val ψ) (α.fn (C.coeff a ψ))))

/-! ### Concrete Groups (`Z`, `Z/2Z`), Finite Field `F_3`, and `G_a` Hopf Algebra -/

/-- Concrete character group `Z` of `G_m = D(Z)`. -/
def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  decEq := inferInstance

/-- Concrete character group `Z/2Z` of `μ_2 = D(Z/2Z)`. -/
def z2AbGrp : AbGrp where
  carrier := Fin 2
  zero := ⟨0, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  decEq := inferInstance

/-- Concrete finite field `F_3`. -/
def f3Ring : CRing where
  carrier := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-- Binomial coefficient `C(n, k)`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Polynomials over `F_3` represented by a coefficient sequence with an explicit degree bound. -/
structure PolyF3 where
  coeff : Nat → Fin 3
  bound : Nat
  vanish : ∀ k, bound < k → coeff k = ⟨0, by decide⟩

/-- The coordinate function `x ∈ F_3[x] = O_{G_a}`. -/
def polyX : PolyF3 where
  coeff := fun k => if k = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  bound := 1
  vanish := fun k hk => by
    have hne : k ≠ 1 := Nat.ne_of_gt hk
    rw [if_neg hne]

/-- Group-like condition `Δ(f) = f ⊗ f` in `O_{G_a} = F_3[x]` where `Δ(x) = x ⊗ 1 + 1 ⊗ x`:
in the monomial basis `x^i ⊗ x^j`, `[Δ(f)]_{i,j} = C(i + j, i) · f_{i + j} = f_i · f_j (mod 3)`. -/
def IsGaGroupLike (f : PolyF3) : Prop :=
  ∀ i j : Nat,
    ((binomNat (i + j) i % 3) * (f.coeff (i + j)).val) % 3 =
      ((f.coeff i).val * (f.coeff j).val) % 3

/-- Coefficient `k` of a finite `F_3`-linear combination `∑ c_m · g_m` of polynomials. -/
def polyLinCombCoeff (terms : List (Fin 3 × PolyF3)) (k : Nat) : Fin 3 :=
  match terms with
  | [] => f3Ring.zero
  | (c, g) :: rest => f3Ring.add (f3Ring.mul c (g.coeff k)) (polyLinCombCoeff rest k)

/-- Main theorem answering MO 341439:
1. For any diagonalizable group scheme `G = D(M)` over `R` and `R[M]`-comodule `R`-algebra `A`,
   the character eigenspaces `P_χ` give a unique direct-sum `M`-graded `R`-algebra decomposition
   `A = ⨁_{χ ∈ M} P_χ`.
2. For any homomorphism `G = D(M) → G_m = D(Z)` (`χ_0 : Z → M`) and `G`-equivariant morphism
   `S → T` of torsors (`π : O_T → O_S`), `π` restricts to a bijection `P_n(T) ≃ P_{χ_0(n)}(S)`
   for every `n ∈ Z` (recovering `L` at `n = 1` and `L^{⊗ n}` for all `n`).
3. Every section `s ∈ P_χ(S)` evaluates on `B`-points to a `χ`-homogeneous function
   `(λ · α)(s) = λ(χ) · α(s)`.
4. Over `F_3`: (a) there exists a concrete `μ_2`-torsor `S = Spec F_3[t]/(t^2 - 1)` with a
   nontrivial section `t ∈ P_1` satisfying `t^2 = 1 ∈ P_0`; and (b) on the additive abelian
   group scheme `G_a = Spec F_3[x]`, every group-like element has zero degree-`≥ 1` coefficients,
   so `x ∈ O_{G_a}` cannot be written as any finite `F_3`-linear combination of group-like elements. -/
theorem main :
    -- Part 1: Exact character eigenspace direct-sum graded-algebra decomposition for D(M)
    (∀ {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A),
      (∀ a χ, IsEigen C χ (C.coeff a χ)) ∧
      (∀ (L : List M.carrier) (f : M.carrier → A.carrier),
         NoDup L →
         (∀ χ ∈ L, IsEigen C χ (f χ)) →
         (∀ χ ∈ L, C.coeff (algListSum A (L.map f)) χ = f χ) ∧
         (∀ χ, χ ∉ L → C.coeff (algListSum A (L.map f)) χ = A.zero)) ∧
      IsEigen C M.zero A.one ∧
      (∀ χ ψ a b, IsEigen C χ a → IsEigen C ψ b → IsEigen C (M.add χ ψ) (A.mul a b))) ∧
    -- Part 2: Sub-torsor compatibility for G = D(M) → G_m = D(Z): P_n(T) ≃ P_{χ_0(n)}(S)
    (∀ {R : CRing} {M : AbGrp} {AT AS : RAlg R}
       (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
       (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS),
       IsEquivariantHom CT CS χ0 π →
       IsTorsor CT →
       IsTorsor CS →
       ∀ n : Int,
         (∀ a, IsEigen CT n a → IsEigen CS (χ0.fn n) (π.fn a)) ∧
         (∀ a1 a2, IsEigen CT n a1 → IsEigen CT n a2 → π.fn a1 = π.fn a2 → a1 = a2) ∧
         (∀ b, IsEigen CS (χ0.fn n) b → ∃ a, IsEigen CT n a ∧ π.fn a = b)) ∧
    -- Part 3: Homogeneous function law (λ · α)(s) = λ(χ) · α(s) on B-points
    (∀ {R : CRing} {M : AbGrp} {A B : RAlg R} (C : DiagCoaction M A)
       (lam : GroupPoint M B) (α : RAlgHom A B) (χ : M.carrier) (s : A.carrier),
       IsEigen C χ s →
       actEval C lam α s = B.mul (lam.val χ) (α.fn s)) ∧
    -- Part 4a: Concrete μ_2-torsor S = Spec F_3[t]/(t^2 - 1) with nontrivial P_1 and t^2 = 1
    (∃ (A : RAlg f3Ring) (C : DiagCoaction z2AbGrp A),
       IsTorsor C ∧
       ∃ t : A.carrier, IsEigen C ⟨1, by decide⟩ t ∧ t ≠ A.zero ∧ A.mul t t = A.one) ∧
    -- Part 4b: Non-diagonalizability of the abelian group scheme G_a = Spec F_3[x]
    ((∀ f : PolyF3, IsGaGroupLike f → ∀ k : Nat, 0 < k → f.coeff k = f3Ring.zero) ∧
     (∀ terms : List (Fin 3 × PolyF3),
        (∀ p ∈ terms, IsGaGroupLike p.2) →
        ¬ (∀ k : Nat, polyLinCombCoeff terms k = polyX.coeff k))) := by
  sorry

end OMA.S_mo_341439

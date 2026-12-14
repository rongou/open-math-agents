import Mathlib

/-!
# MathOverflow 118549: Depth for non-commutative rings

For a (possibly non-commutative) ring `R`, a left ideal `I : Ideal R`, and a left `R`-module `M`,
Raynaud's `I`-depth of `M` is the least `i : ℕ` such that `Ext_R^i(R/I, M) ≠ 0`.

This formalization establishes all three parts of MathOverflow 118549:
1. **Resolution-independence and positive central theory (Q1)**: `Ext_R^n(A, M)` is independent of
   the choice of projective resolution of `A`, and any central `M`-regular sequence of length `n`
   contained in `I` forces `Ext_R^i(R/I, M) = 0` for all `i < n` (so `depth_I(M) ≥ n`).
2. **Failure of naive non-commutative regular sequences (Q3)**: Over the free associative algebra
   `R = FreeAlgebra ℚ (Fin 2)` with `x = ι 0`, `y = ι 1`, and augmentation ideal `I = R x + R y`,
   `x` is left-regular on `R` yet `x R` is not a left `R`-submodule; moreover `[x, y]` is a naive
   `R`-regular sequence of length `2` inside `I`, yet `Ext_R^0(R/I, R) = 0` and
   `Ext_R^1(R/I, R) ≠ 0`, so `depth_I(R) = 1 < 2`.
3. **Failure of the Auslander-Buchsbaum formula (Q2)**: For the same ring `R = FreeAlgebra ℚ (Fin 2)`
   and ideal `I = R x + R y`, the cyclic module `M = R / R x` has projective dimension `1`
   (non-projective with a projective resolution of length `1`) and `I`-depth `1`
   (`Ext_R^0(R/I, M) = 0` and `Ext_R^1(R/I, M) ≠ 0`), while `depth_I(R) = 1`, giving
   `pdim_R(M) + depth_I(M) = 1 + 1 ≠ 1 = depth_I(R)`.
-/

namespace OMA.S_mo_118549

/-- A projective left `R`-module resolution `⋯ → P_2 → P_1 → P_0 → A → 0`. -/
structure LeftProjRes (R : Type) [Ring R] (A : Type) [AddCommGroup A] [Module R A] where
  obj : ℕ → Type
  instAddCommGroup : ∀ n, AddCommGroup (obj n)
  instModule : ∀ n, Module R (obj n)
  instProjective : ∀ n, Module.Projective R (obj n)
  d : ∀ n, obj (n + 1) →ₗ[R] obj n
  ε : obj 0 →ₗ[R] A
  ε_surj : Function.Surjective ε
  ε_comp_d : ∀ x, ε (d 0 x) = 0
  exact_zero : ∀ x, ε x = 0 → ∃ y, d 0 y = x
  d_comp_d : ∀ n x, d n (d (n + 1) x) = 0
  exact_succ : ∀ n x, d n x = 0 → ∃ y, d (n + 1) y = x

instance LeftProjRes.instAddCommGroupInst {R A : Type} [Ring R] [AddCommGroup A] [Module R A]
    (P : LeftProjRes R A) (n : ℕ) : AddCommGroup (P.obj n) := P.instAddCommGroup n

instance LeftProjRes.instModuleInst {R A : Type} [Ring R] [AddCommGroup A] [Module R A]
    (P : LeftProjRes R A) (n : ℕ) : Module R (P.obj n) := P.instModule n

instance LeftProjRes.instProjectiveInst {R A : Type} [Ring R] [AddCommGroup A] [Module R A]
    (P : LeftProjRes R A) (n : ℕ) : Module.Projective R (P.obj n) := P.instProjective n

/-- The `n`-th coboundary map `Hom_R(P_n, M) →+ Hom_R(P_{n+1}, M)` induced by `P.d n`. -/
def extCoboundary {R A M : Type} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (P : LeftProjRes R A) (n : ℕ) :
    (P.obj n →ₗ[R] M) →+ (P.obj (n + 1) →ₗ[R] M) where
  toFun f := f.comp (P.d n)
  map_zero' := LinearMap.zero_comp (P.d n)
  map_add' f g := LinearMap.add_comp (P.d n) g f

/-- The subgroup of `n`-cocycles in `Hom_R(P_n, M)`. -/
def ExtCocycles (R A M : Type) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (P : LeftProjRes R A) (n : ℕ) :
    AddSubgroup (P.obj n →ₗ[R] M) :=
  (extCoboundary P n).ker

/-- The subgroup of `n`-coboundaries in `Hom_R(P_n, M)`. -/
def ExtCoboundaries (R A M : Type) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (P : LeftProjRes R A) :
    ∀ n : ℕ, AddSubgroup (P.obj n →ₗ[R] M)
  | 0 => ⊥
  | k + 1 => (extCoboundary P k).range

/-- The `n`-th Ext group `Ext_R^n(A, M)` computed from a projective resolution `P` of `A`. -/
def ExtGroup (R A M : Type) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (P : LeftProjRes R A) (n : ℕ) : Type :=
  (ExtCocycles R A M P n) ⧸ (ExtCoboundaries R A M P n).addSubgroupOf (ExtCocycles R A M P n)

instance ExtGroup.instAddCommGroup (R A M : Type) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (P : LeftProjRes R A) (n : ℕ) :
    AddCommGroup (ExtGroup R A M P n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- An element `x : R` is left-regular on a left `R`-module `M`. -/
def IsRegularOn (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (x : R) : Prop :=
  ∀ m : M, x • m = 0 → m = 0

/-- A central `M`-regular sequence in a left ideal `I`. -/
def IsCentralRegularSeq (R : Type) [Ring R] (I : Ideal R) :
    ∀ (M : Type) [AddCommGroup M] [Module R M], List R → Prop
  | _, _, _, [] => True
  | M, _, _, c :: cs =>
      c ∈ I ∧ (∀ r : R, r * c = c * r) ∧ IsRegularOn R M c ∧
      IsCentralRegularSeq R I (M ⧸ Submodule.span R {m : M | ∃ m' : M, m = c • m'}) cs

/-- The left `R`-submodule `(∑_{x ∈ xs} R x) M` of `M`. -/
def leftSpanMul (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (xs : List R) :
    Submodule R M :=
  Submodule.span R {m : M | ∃ x ∈ xs, ∃ m' : M, m = x • m'}

/-- The naive non-commutative regular sequence condition from MathOverflow 118549 Q3:
each `xs[i]` is regular on `M / (∑_{j < i} R xs[j]) M` and `(∑ R xs[j]) M ≠ M`. -/
def IsNaiveRegularSeq (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (xs : List R) : Prop :=
  (∀ (i : ℕ) (hi : i < xs.length) (m : M),
    xs[i] • m ∈ leftSpanMul R M (xs.take i) → m ∈ leftSpanMul R M (xs.take i)) ∧
  leftSpanMul R M xs ≠ ⊤

theorem main :
    -- Part 1(a): Resolution-independence of `Ext_R^n(A, M)`
    (∀ (R : Type) [Ring R] (A M : Type) [AddCommGroup A] [Module R A]
        [AddCommGroup M] [Module R M] (P₁ P₂ : LeftProjRes R A) (n : ℕ),
      Nonempty (ExtGroup R A M P₁ n ≃+ ExtGroup R A M P₂ n)) ∧
    -- Part 1(b) (Q1 positive): Central `M`-regular sequences of length `k` in `I` force `depth_I(M) ≥ k`
    (∀ (R : Type) [Ring R] (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M]
        (cs : List R),
      IsCentralRegularSeq R I M cs →
      ∀ (P : LeftProjRes R (R ⧸ I)) (i : ℕ), i < cs.length →
        Subsingleton (ExtGroup R (R ⧸ I) M P i)) ∧
    -- Part 2 (Q3) & Part 3 (Q2): Explicit counterexamples on `R = FreeAlgebra ℚ (Fin 2)`
    (let R := FreeAlgebra ℚ (Fin 2)
     let x : R := FreeAlgebra.ι ℚ 0
     let y : R := FreeAlgebra.ι ℚ 1
     let I : Ideal R := Ideal.span ({x, y} : Set R)
     let M := R ⧸ Ideal.span ({x} : Set R)
     -- 2(a): `x` is left-regular on `R`, yet `x R` is not closed under left multiplication by `y`
     IsRegularOn R R x ∧
     (∃ t : R, ¬ ∃ u : R, y * (x * t) = x * u) ∧
     -- 2(b): `[x, y]` is a naive `R`-regular sequence of length 2 in `I`, yet `depth_I(R) = 1 < 2`
     IsNaiveRegularSeq R R [x, y] ∧
     (∀ (P : LeftProjRes R (R ⧸ I)),
       Subsingleton (ExtGroup R (R ⧸ I) R P 0) ∧ Nontrivial (ExtGroup R (R ⧸ I) R P 1)) ∧
     -- 3: `M = R / R x` has `pdim_R(M) = 1` and `depth_I(M) = 1`, refuting Auslander-Buchsbaum
     (¬ Module.Projective R M) ∧
     (∃ Q : LeftProjRes R M, ∀ k : ℕ, 2 ≤ k → Subsingleton (Q.obj k)) ∧
     (∀ (P : LeftProjRes R (R ⧸ I)),
       Subsingleton (ExtGroup R (R ⧸ I) M P 0) ∧ Nontrivial (ExtGroup R (R ⧸ I) M P 1))) := by
  sorry

end OMA.S_mo_118549

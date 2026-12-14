import Mathlib

namespace OMA.S_mo_255721

/-- Commutator `[T, a]` of a `k`-linear map `T : P →ₗ[k] Q` with scalar multiplication by `a : A`. -/
def diffOpCommutator (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    (a : A) (T : P →ₗ[k] Q) : P →ₗ[k] Q where
  toFun p := T (a • p) - a • T p
  map_add' p₁ p₂ := by
    simp [smul_add, map_add, sub_add_sub_comm]
  map_smul' c p := by
    simp [smul_algebra_smul_comm, map_smul, smul_sub]

/-- Grothendieck differential operators of order at most `n` between `A`-modules `P` and `Q`
over a base field `k`: order `0` is `A`-linearity, and order `n + 1` means `[T, a]` has order
at most `n` for every `a : A`. -/
def IsDiffOp (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q] :
    ℕ → (P →ₗ[k] Q) → Prop
  | 0, T => ∀ (a : A) (p : P), T (a • p) = a • T p
  | n + 1, T => ∀ a : A, IsDiffOp k A n (diffOpCommutator k A a T)

/-- Affine coordinate ring `A₀ = k[x, y] / (y^2 - x^3 + x)` of the smooth elliptic curve
`C : y^2 = x^3 - x` on the affine chart `U₀ = C \ {∞}`. -/
abbrev EllRing (k : Type*) [Field k] :=
  QuadraticAlgebra (Polynomial k) (Polynomial.X ^ 3 - Polynomial.X) 0

/-- The coordinate `x` in `A₀ = k[x, y] / (y^2 - x^3 + x)`. -/
noncomputable def ellX (k : Type*) [Field k] : EllRing k :=
  algebraMap (Polynomial k) (EllRing k) Polynomial.X

/-- The coordinate `y` in `A₀ = k[x, y] / (y^2 - x^3 + x)`. -/
noncomputable def ellY (k : Type*) [Field k] : EllRing k :=
  QuadraticAlgebra.omega

/-- Coordinate ring `A₀₁ = A₀[y⁻¹]` of the overlap `U₀ ∩ U₁ = C \ {∞, y = 0}`. -/
abbrev EllOverlap (k : Type*) [Field k] :=
  Localization.Away (ellY k)

/-- Image of the affine chart `U₀ = Spec(A₀)` inside `A₀₁ = A₀[y⁻¹]`. -/
noncomputable def ellChart0 (k : Type*) [Field k] : Subalgebra k (EllOverlap k) :=
  (IsScalarTower.toAlgHom k (EllRing k) (EllOverlap k)).range

/-- Coordinate ring `A₁ = k[x/y, 1/y] ⊆ A₀₁` of the second affine chart `U₁ = C \ {y = 0}`
covering the point at infinity `∞` of the elliptic curve `C : y^2 = x^3 - x`. -/
noncomputable def ellChart1 (k : Type*) [Field k] : Subalgebra k (EllOverlap k) :=
  Algebra.adjoin k
    {algebraMap (EllRing k) (EllOverlap k) (ellX k) * IsLocalization.Away.invSelf (ellY k),
      IsLocalization.Away.invSelf (ellY k)}

/-- Sections of the line bundle `E = O_C(2∞)` on `U₁`, given by `x · A₁ ⊆ A₀₁`
(since `x` has a pole of order `2` at `∞` and no zeros on `U₁`). -/
noncomputable def ellBundleE1 (k : Type*) [Field k] : Submodule k (EllOverlap k) :=
  (ellChart1 k).toSubmodule.map
    (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (ellX k)))

/-- Global sections `Γ(C, O_C(2∞)) = A₀ ∩ (x · A₁)` of `E = O_C(2∞)`. -/
noncomputable def ellGlobalSectionsE (k : Type*) [Field k] : Submodule k (EllOverlap k) :=
  (ellChart0 k).toSubmodule ⊓ ellBundleE1 k

/-- Global sections `Γ(C, O_C) = A₀ ∩ A₁` of the structure sheaf `F = O_C`. -/
noncomputable def ellGlobalSectionsF (k : Type*) [Field k] : Submodule k (EllOverlap k) :=
  (ellChart0 k).toSubmodule ⊓ (ellChart1 k).toSubmodule

/-- Global differential operators `T ∈ D(O_C(2∞), O_C)` on the elliptic curve `C`,
represented by their restriction to the dense open `U₀ ∩ U₁ = Spec(A₀₁)` preserving
sections on both charts `U₀` and `U₁`. -/
def IsEllGlobalDiffOp (k : Type*) [Field k] (T : EllOverlap k →ₗ[k] EllOverlap k) : Prop :=
  (∃ n : ℕ, IsDiffOp k (EllOverlap k) n T) ∧
  (∀ f ∈ ellChart0 k, T f ∈ ellChart0 k) ∧
  (∀ f ∈ ellBundleE1 k, T f ∈ ellChart1 k)

/-- Density of differential operators (MathOverflow 255721):
(1) In the affine case `X = A^r_k` (`char k = 0`), for trivial vector bundles `E = A^p` and
`F = A^q` and any finite-dimensional subspace `M ⊆ Γ(X, E)`, the restriction map
`D(E, F) → Hom_k(M, Γ(X, F))` is surjective.
(2) For general non-affine smooth varieties the restriction map is NOT surjective: on the smooth
projective elliptic curve `C : y^2 = x^3 - x` with `E = O_C(2∞)` and `F = O_C`, we have
`dim_k Γ(C, E) = 2`, `dim_k Γ(C, F) = 1`, yet every global differential operator
`T ∈ D(E, F)` is zero, so `D(E, F) → Hom_k(Γ(C, E), Γ(C, F))` fails to be surjective.
(3) Sufficient density criterion (Jacobson density): if a `k`-algebra `D` (such as `D(E, E)`)
acts irreducibly on a `k`-vector space `V` (such as `Γ(X, E)`) with `End_D(V) = k`, then
`D → Hom_k(M, V)` is surjective for every finite-dimensional subspace `M ⊆ V`. -/
theorem main :
    (∀ (k : Type) [Field k] [CharZero k] (r p q : ℕ)
      (M : Submodule k (Fin p → MvPolynomial (Fin r) k)) [Module.Finite k M]
      (L : M →ₗ[k] (Fin q → MvPolynomial (Fin r) k)),
      ∃ (T : (Fin p → MvPolynomial (Fin r) k) →ₗ[k] (Fin q → MvPolynomial (Fin r) k))
        (n : ℕ), IsDiffOp k (MvPolynomial (Fin r) k) n T ∧ ∀ m : M, T m.1 = L m) ∧
    (∀ (k : Type) [Field k] [CharZero k],
      Module.Finite k (ellGlobalSectionsE k) ∧
      Module.finrank k (ellGlobalSectionsE k) = 2 ∧
      Module.finrank k (ellGlobalSectionsF k) = 1 ∧
      (∀ T : EllOverlap k →ₗ[k] EllOverlap k, IsEllGlobalDiffOp k T → T = 0) ∧
      (∃ L : ellGlobalSectionsE k →ₗ[k] ellGlobalSectionsF k,
        ∀ T : EllOverlap k →ₗ[k] EllOverlap k, IsEllGlobalDiffOp k T →
          ∃ m : ellGlobalSectionsE k, T m.1 ≠ (L m).1)) ∧
    (∀ (k D V : Type) [Field k] [Ring D] [Algebra k D]
      [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V],
      IsSimpleModule D V →
      (∀ Φ : V →ₗ[D] V, ∃ c : k, ∀ v : V, Φ v = c • v) →
      ∀ (M : Submodule k V) [Module.Finite k M] (L : M →ₗ[k] V),
        ∃ d : D, ∀ m : M, d • m.1 = L m) := by
  sorry

end OMA.S_mo_255721

import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Hom

/-!
# Galois Cohomology and Levi Subgroups (MO 483877)

MathOverflow 483877 asks: for a field F and a smooth connected reductive F-group G with a
Levi subgroup M, under what assumptions is the map H^1(F, M) -> H^1(F, G) injective?

The answer is UNCONDITIONALLY YES over every field F, with no arithmetic restrictions on F:
choosing a parabolic F-subgroup P = M \ltimes U of G with Levi factor M, the map factors as
  H^1(F, M) -> H^1(F, P) -> H^1(F, G).
1. The semidirect projection r : P -> M is a Gamma-equivariant retraction (r \circ j = id_M),
   giving a left inverse on 1-cocycle classes, so H^1(F, M) -> H^1(F, P) is always injective.
2. For any 1-cocycle a in Z^1(Gamma, P), Serre twisting identifies the fiber of
   H^1(Gamma, P) -> H^1(Gamma, G) through [a] with ker(H^1(Gamma, {}_a P) -> H^1(Gamma, {}_a G)),
   which is trivial because every F-point of ({}_a G / {}_a P)(F) lifts to ({}_a G)(F)
   (Borel-Tits / Bruhat lifting for parabolic subgroups). Hence H^1(F, P) -> H^1(F, G) is
   injective, and therefore the composite H^1(F, M) -> H^1(F, G) is injective.
3. We also realize the concrete matrix case GL_2(K) with Borel B_2 = T_2 \ltimes U_2,
   explicit Bruhat surjectivity GL_2(K) ->> P^1(K), and additive Hilbert 90 for U_2 ~= G_a.
-/

namespace OMA.S_mo_483877

/-- A non-abelian 1-cocycle a : Gamma -> G for a Gamma-group (MulDistribMulAction Gamma G). -/
def IsCocycle {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G] (a : Γ → G) : Prop :=
  ∀ σ τ : Γ, a (σ * τ) = a σ * (σ • a τ)

/-- Two 1-cocycles a, b : Gamma -> G are cohomologous in H^1(Gamma, G). -/
def Cohomologous {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    (a b : Γ → G) : Prop :=
  ∃ g : G, ∀ σ : Γ, b σ = g⁻¹ * a σ * (σ • g)

/-- Gamma-equivariance of a group homomorphism f : M ->* P between Gamma-groups. -/
def IsEquivariant (Γ : Type*) {M P : Type*} [Group Γ] [Group M] [Group P]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P] (f : M →* P) : Prop :=
  ∀ σ : Γ, ∀ m : M, f (σ • m) = σ • f m

/-- Serre twisting of the Gamma-action on G by a 1-cocycle a : Gamma -> G:
    sigma *_a g = a(sigma) * (sigma . g) * a(sigma)^{-1}. -/
def twistedAct {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    (a : Γ → G) (σ : Γ) (g : G) : G :=
  a σ * (σ • g) * (a σ)⁻¹

/-- The Borel-Tits / Bruhat lifting property for the a-twisted pair ({}_a P, {}_a G):
    every Gamma-invariant coset g * iota(P) in ({}_a G / {}_a P)^Gamma lifts to a
    Gamma-fixed element g * iota(p0) in ({}_a G)^Gamma. -/
def HasBruhatLifting {Γ P G : Type*} [Group Γ] [Group P] [Group G]
    [MulDistribMulAction Γ G] (ι : P →* G) (a : Γ → P) : Prop :=
  ∀ g : G,
    (∀ σ : Γ, ∃ p : P, twistedAct (ι ∘ a) σ g = g * ι p) →
    ∃ p0 : P, ∀ σ : Γ, twistedAct (ι ∘ a) σ (g * ι p0) = g * ι p0

/-- Concrete 2 x 2 matrices over a field K. -/
structure Mat2 (K : Type*) where
  a : K
  b : K
  c : K
  d : K

/-- Matrix multiplication on 2 x 2 matrices. -/
def mat2Mul {K : Type*} [Field K] (X Y : Mat2 K) : Mat2 K :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Determinant of a 2 x 2 matrix. -/
def mat2Det {K : Type*} [Field K] (X : Mat2 K) : K :=
  X.a * X.d - X.b * X.c

/-- Membership in GL_2(K). -/
def IsGL2 {K : Type*} [Field K] (X : Mat2 K) : Prop :=
  mat2Det X ≠ 0

/-- Membership in the standard upper-triangular Borel subgroup B_2(K) <= GL_2(K). -/
def IsBorel2 {K : Type*} [Field K] (X : Mat2 K) : Prop :=
  X.c = 0 ∧ X.a ≠ 0 ∧ X.d ≠ 0

/-- Membership in the diagonal Levi torus T_2(K) <= B_2(K). -/
def IsTorus2 {K : Type*} [Field K] (X : Mat2 K) : Prop :=
  X.b = 0 ∧ X.c = 0 ∧ X.a ≠ 0 ∧ X.d ≠ 0

/-- Membership in the unipotent radical U_2(K) <= B_2(K). -/
def IsUnip2 {K : Type*} [Field K] (X : Mat2 K) : Prop :=
  X.a = 1 ∧ X.c = 0 ∧ X.d = 1

/-- The canonical Levi retraction B_2(K) -> T_2(K) forgetting the upper-right unipotent entry. -/
def borelProj {K : Type*} [Field K] (X : Mat2 K) : Mat2 K :=
  ⟨X.a, 0, 0, X.d⟩

/--
Main theorem for MO 483877:
1. Levi-to-parabolic injectivity: any Gamma-equivariant retraction r : P ->* M of j : M ->* P
   induces an injective map H^1(Gamma, M) -> H^1(Gamma, P).
2. Parabolic-to-ambient injectivity: if iota : P ->* G is injective and Gamma-equivariant and
   satisfies the Borel-Tits/Bruhat lifting property on the a-twist, then any 1-cocycle b in P
   whose image in G is cohomologous to iota o a is already cohomologous to a in P.
3. Master theorem: combining (1) and (2), H^1(Gamma, M) -> H^1(Gamma, G) is injective for
   every Levi subgroup M <= P <= G satisfying Bruhat lifting on twists.
4. Concrete GL_2(K) realization: B_2(K) = T_2(K) \ltimes U_2(K) with multiplicative Levi
   retraction borelProj, and Bruhat surjectivity GL_2(K) ->> P^1(K) over every field K.
5. Concrete additive Hilbert 90 for the unipotent radical U_2(K) ~= G_a(K) under any
   field involution when char(K) != 2.
-/
theorem main :
    (∀ {Γ M P : Type} [Group Γ] [Group M] [Group P]
        [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
        (j : M →* P) (r : P →* M),
      IsEquivariant Γ j →
      IsEquivariant Γ r →
      (∀ m : M, r (j m) = m) →
      ∀ a b : Γ → M, IsCocycle a → IsCocycle b →
        Cohomologous (j ∘ a) (j ∘ b) → Cohomologous a b) ∧
    (∀ {Γ P G : Type} [Group Γ] [Group P] [Group G]
        [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
        (ι : P →* G),
      Function.Injective ι →
      IsEquivariant Γ ι →
      ∀ a b : Γ → P, IsCocycle a → IsCocycle b →
        HasBruhatLifting ι a →
        Cohomologous (ι ∘ a) (ι ∘ b) → Cohomologous a b) ∧
    (∀ {Γ M P G : Type} [Group Γ] [Group M] [Group P] [Group G]
        [MulDistribMulAction Γ M] [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
        (j : M →* P) (r : P →* M) (ι : P →* G),
      Function.Injective ι →
      IsEquivariant Γ j →
      IsEquivariant Γ r →
      IsEquivariant Γ ι →
      (∀ m : M, r (j m) = m) →
      ∀ a b : Γ → M, IsCocycle a → IsCocycle b →
        HasBruhatLifting ι (j ∘ a) →
        Cohomologous ((ι.comp j) ∘ a) ((ι.comp j) ∘ b) → Cohomologous a b) ∧
    (∀ {K : Type} [Field K] [DecidableEq K],
      (∀ X Y : Mat2 K, IsBorel2 X → IsBorel2 Y →
        IsGL2 X ∧ IsTorus2 (borelProj X) ∧
          borelProj (mat2Mul X Y) = mat2Mul (borelProj X) (borelProj Y)) ∧
      (∀ T : Mat2 K, IsTorus2 T → IsBorel2 T ∧ borelProj T = T) ∧
      (∀ X : Mat2 K, IsBorel2 X →
        ∃ T U : Mat2 K, IsTorus2 T ∧ IsUnip2 U ∧ X = mat2Mul T U) ∧
      (∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
        ∃ g : Mat2 K, IsGL2 g ∧ g.a = x ∧ g.c = y)) ∧
    (∀ {K : Type} [Field K] (σ : K → K),
      (2 : K) ≠ 0 →
      (∀ x y : K, σ (x + y) = σ x + σ y) →
      (∀ x y : K, σ (x * y) = σ x * σ y) →
      σ 1 = 1 →
      (∀ x : K, σ (σ x) = x) →
      ∀ u : K, u + σ u = 0 → ∃ v : K, u = v - σ v) := by
  sorry

end OMA.S_mo_483877

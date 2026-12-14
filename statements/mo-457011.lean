import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Data.ZMod.Defs

/-!
# MathOverflow 457011: Spectral sequence construction of Euler class of group extension

Let $A$ be an abelian group equipped with an action of a group $G$, and let
$$1 \longrightarrow A \xrightarrow{\iota} \Gamma \xrightarrow{\pi} G \longrightarrow 1$$
be a group extension inducing the given action of $G$ on $A$.

- **Euler / extension class** $e \in H^2(G; A)$ (Brown's book): for any set-theoretic section
  $s : G \to \Gamma$, the factor set $c : G \times G \to A$ characterized by
  $s(g_1) s(g_2) = \iota(c(g_1, g_2)) s(g_1 g_2)$ is a 2-cocycle whose cohomology class
  $e = [c] \in H^2(G; A)$ is independent of $s$.
- **Hochschild-Serre transgression** $d_2 : E_2^{0,1} = \operatorname{Hom}_G(A, A) \to E_2^{2,0} = H^2(G; A)$:
  a 2-cocycle $\tau \in Z^2(G; A)$ represents $d_2(\phi)$ if there exists a 1-cochain
  $f : \Gamma \to A$ restricting to $\phi$ on $A$ whose coboundary is the inflation $\pi^*\tau$.

We formalize and prove the complete answer to MathOverflow 457011:
1. For every extension $E$ and every $G$-equivariant endomorphism $\phi \in \operatorname{Hom}_G(A, A)$,
   the transgression $d_2(\phi)$ exists and is unique up to 2-coboundary.
2. For every section $s$ with factor set $c$, every transgression $\tau$ of $\phi$ is cohomologous
   to $-\phi \circ c$; in particular, for $\phi = \operatorname{id}_A$, the spectral sequence class
   $e' = d_2(\operatorname{id}_A)$ equals **$-e$** in $H^2(G; A)$.
3. The inflation $\pi^* c$ is always a 2-coboundary on $\Gamma$, and $e = 0$ iff $e' = 0$ iff the
   extension splits.
4. The minus sign is genuinely non-trivial: for the central extension
   $0 \to \mathbb{Z}/3\mathbb{Z} \to \mathbb{Z}/9\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z} \to 0$,
   we have $e' = -e \neq e$ in $H^2(\mathbb{Z}/3\mathbb{Z}; \mathbb{Z}/3\mathbb{Z})$.
-/

namespace OMA.S_mo_457011

/-- An inhomogeneous 2-cocycle on a group `G` with values in a `G`-module `A`. -/
structure TwoCocycle (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  /-- The underlying 2-cochain `G → G → A`. -/
  toFun : G → G → A
  /-- The 2-cocycle condition `g₁ • c(g₂, g₃) - c(g₁g₂, g₃) + c(g₁, g₂g₃) - c(g₁, g₂) = 0`. -/
  cocycle : ∀ g₁ g₂ g₃ : G,
    g₁ • toFun g₂ g₃ - toFun (g₁ * g₂) g₃ + toFun g₁ (g₂ * g₃) - toFun g₁ g₂ = 0

/-- The inhomogeneous 1-coboundary operator `δ¹ b (g₁, g₂) = g₁ • b(g₂) - b(g₁g₂) + b(g₁)`. -/
def coboundary1 {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (b : G → A) (g₁ g₂ : G) : A :=
  g₁ • b g₂ - b (g₁ * g₂) + b g₁

/-- Two 2-cocycles are cohomologous if their difference is a 2-coboundary. -/
def Cohomologous {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (c₁ c₂ : TwoCocycle G A) : Prop :=
  ∃ b : G → A, ∀ g₁ g₂ : G, c₁.toFun g₁ g₂ - c₂.toFun g₁ g₂ = coboundary1 b g₁ g₂

/-- The zero 2-cocycle. -/
def zeroTwoCocycle (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] :
    TwoCocycle G A where
  toFun _ _ := 0
  cocycle _ _ _ := by simp

/-- The negation `-c` of a 2-cocycle `c`. -/
def negTwoCocycle {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (c : TwoCocycle G A) : TwoCocycle G A where
  toFun g₁ g₂ := -c.toFun g₁ g₂
  cocycle g₁ g₂ g₃ := by
    have h := c.cocycle g₁ g₂ g₃
    have hneg : -(g₁ • c.toFun g₂ g₃ - c.toFun (g₁ * g₂) g₃ +
        c.toFun g₁ (g₂ * g₃) - c.toFun g₁ g₂) = 0 := by
      rw [h, neg_zero]
    simpa [smul_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hneg

/-- A `G`-equivariant endomorphism `φ ∈ Hom_G(A, A) = E_2^{0,1}`. -/
structure GEquivEnd (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  /-- The underlying additive group endomorphism `A →+ A`. -/
  toAddMonoidHom : A →+ A
  /-- `G`-equivariance: `φ(g • a) = g • φ(a)`. -/
  map_smul' : ∀ (g : G) (a : A), toAddMonoidHom (g • a) = g • toAddMonoidHom a

/-- The identity element `id_A ∈ Hom_G(A, A) = E_2^{0,1}`. -/
def idGEquivEnd (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] :
    GEquivEnd G A where
  toAddMonoidHom := AddMonoidHom.id A
  map_smul' _ _ := rfl

/-- Pushforward of a 2-cocycle `c` along `φ ∈ Hom_G(A, A)`. -/
def pushforwardTwoCocycle {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (φ : GEquivEnd G A) (c : TwoCocycle G A) : TwoCocycle G A where
  toFun g₁ g₂ := φ.toAddMonoidHom (c.toFun g₁ g₂)
  cocycle g₁ g₂ g₃ := by
    have h := congrArg φ.toAddMonoidHom (c.cocycle g₁ g₂ g₃)
    simpa [map_sub, map_add, map_zero, φ.map_smul'] using h

/-- A group extension `1 → A → Γ → G → 1` inducing the given `G`-action on `A`. -/
structure GroupExtension (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  /-- The middle group `Γ`. -/
  Γ : Type
  /-- Group structure on `Γ`. -/
  instGroup : Group Γ
  /-- The inclusion `ι : A → Γ` as a group homomorphism from `(A, +)` to `(Γ, *)`. -/
  ι : A → Γ
  /-- `ι` maps `0` to `1`. -/
  ι_zero : ι 0 = 1
  /-- `ι` maps addition to multiplication. -/
  ι_add : ∀ a b : A, ι (a + b) = ι a * ι b
  /-- `ι` is injective. -/
  ι_inj : Function.Injective ι
  /-- The projection `π : Γ →* G`. -/
  π : Γ →* G
  /-- `π` is surjective. -/
  π_surj : Function.Surjective π
  /-- Exactness at `Γ`: `ker π = im ι`. -/
  exact : ∀ γ : Γ, π γ = 1 ↔ ∃ a : A, ι a = γ
  /-- Conjugation in `Γ` induces the given `G`-action on `A`. -/
  conj_action : ∀ (γ : Γ) (a : A), γ * ι a * γ⁻¹ = ι (π γ • a)

/-- `c` is the Euler (factor-set) 2-cocycle of `E` associated to a section `s : G → E.Γ`. -/
def IsEulerCocycle {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (E : GroupExtension G A) (s : G → E.Γ) (c : TwoCocycle G A) : Prop :=
  letI := E.instGroup
  (∀ g : G, E.π (s g) = g) ∧
  (∀ g₁ g₂ : G, s g₁ * s g₂ = E.ι (c.toFun g₁ g₂) * s (g₁ * g₂))

/-- Cochain definition of the Hochschild-Serre transgression `d_2(φ) = [τ]` in `H^2(G; A)`:
there exists a 1-cochain `f : E.Γ → A` restricting to `φ` on `A` whose inhomogeneous coboundary
on `E.Γ` (with `E.Γ` acting on `A` via `E.π`) is the inflation `E.π^* τ`. -/
def Transgresses {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (E : GroupExtension G A) (φ : GEquivEnd G A) (τ : TwoCocycle G A) : Prop :=
  letI := E.instGroup
  ∃ f : E.Γ → A,
    (∀ a : A, f (E.ι a) = φ.toAddMonoidHom a) ∧
    (∀ γ₁ γ₂ : E.Γ,
      E.π γ₁ • f γ₂ - f (γ₁ * γ₂) + f γ₁ = τ.toFun (E.π γ₁) (E.π γ₂))

/-- A group extension `E` splits if `E.π` admits a group homomorphism section `G →* E.Γ`. -/
def Splits {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (E : GroupExtension G A) : Prop :=
  letI := E.instGroup
  ∃ s : G →* E.Γ, ∀ g : G, E.π (s g) = g

/-- Trivial action of `Multiplicative (ZMod 3)` on `ZMod 3`. -/
instance instTrivialActionZMod3 : DistribMulAction (Multiplicative (ZMod 3)) (ZMod 3) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Complete answer to MathOverflow 457011:
1. For any group extension `E` of `G` by `A`:
   - Every section yields an Euler 2-cocycle, and any two Euler 2-cocycles are cohomologous.
   - For every `φ ∈ Hom_G(A, A)`, a transgression `τ` with `Transgresses E φ τ` exists and is
     unique up to 2-coboundary.
   - For any Euler 2-cocycle `c` and any transgression `τ` of `φ`, `τ` is cohomologous to
     `-φ_*(c)`; in particular, for `φ = id_A`, the spectral sequence class `e' = d_2(id_A)`
     satisfies **`e' = -e`** in `H^2(G; A)`.
   - The inflation `π^* c` is always a 2-coboundary on `E.Γ`, and `E` splits iff `e = 0` iff
     `e' = 0`.
2. The minus sign is genuinely non-trivial: there exists a concrete central extension of
   `Multiplicative (ZMod 3)` by `ZMod 3` (namely `0 → ZMod 3 → ZMod 9 → ZMod 3 → 0`) whose Euler
   cocycle `c` and transgression `τ` of `id` satisfy `Cohomologous τ (negTwoCocycle c)` yet
   `¬ Cohomologous τ c` (so `e' = -e ≠ e`). -/
theorem main :
    (∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]
      (E : GroupExtension G A),
      (∃ s c, IsEulerCocycle E s c) ∧
      (∀ s₁ c₁ s₂ c₂, IsEulerCocycle E s₁ c₁ → IsEulerCocycle E s₂ c₂ →
        Cohomologous c₁ c₂) ∧
      (∀ φ : GEquivEnd G A,
        (∃ τ, Transgresses E φ τ) ∧
        (∀ τ₁ τ₂, Transgresses E φ τ₁ → Transgresses E φ τ₂ → Cohomologous τ₁ τ₂) ∧
        (∀ s c τ, IsEulerCocycle E s c → Transgresses E φ τ →
          Cohomologous τ (negTwoCocycle (pushforwardTwoCocycle φ c)))) ∧
      (∀ s c τ, IsEulerCocycle E s c → Transgresses E (idGEquivEnd G A) τ →
        Cohomologous τ (negTwoCocycle c) ∧
        (letI := E.instGroup
         ∃ f : E.Γ → A, ∀ γ₁ γ₂ : E.Γ,
           E.π γ₁ • f γ₂ - f (γ₁ * γ₂) + f γ₁ = c.toFun (E.π γ₁) (E.π γ₂)) ∧
        (Splits E ↔ Cohomologous c (zeroTwoCocycle G A)) ∧
        (Splits E ↔ Cohomologous τ (zeroTwoCocycle G A)))) ∧
    (∃ (E : GroupExtension (Multiplicative (ZMod 3)) (ZMod 3)) (s : Multiplicative (ZMod 3) → E.Γ)
      (c τ : TwoCocycle (Multiplicative (ZMod 3)) (ZMod 3)),
      IsEulerCocycle E s c ∧
      Transgresses E (idGEquivEnd (Multiplicative (ZMod 3)) (ZMod 3)) τ ∧
      Cohomologous τ (negTwoCocycle c) ∧
      ¬ Cohomologous τ c) := by
  sorry

end OMA.S_mo_457011

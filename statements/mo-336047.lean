import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace OMA.S_mo_336047

/--
Intrinsic restriction seminorm of a function $f : \Omega \to \mathbb{R}$ induced by a
full-space seminorm $N : (\mathbb{R}^n \to \mathbb{R}) \to \mathbb{R}$ (such as the
fractional Sobolev norm $\|\cdot\|_{H^t(\mathbb{R}^n)}$):
$$N_\Omega(f) = \inf \bigl\{ N(F) : F \in \mathcal{F},\; F|_\Omega = f \bigr\},$$
taken over extensions $F$ belonging to an admissible domain $\mathcal{F}$ (e.g. $H^t(\mathbb{R}^n)$).
-/
noncomputable def restrictionNorm {X : Type*} (Ω : Set X)
    (admissible : Set (X → ℝ)) (N : (X → ℝ) → ℝ) (f : Ω → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ F ∈ admissible, (∀ x : Ω, F x.1 = f x) ∧ r = N F}

/--
In MathOverflow question 336047 ("Products of functions in fractional-order Sobolev spaces"),
the asker notes the full-space fractional Sobolev product estimate
$\|fg\|_{H^s(\mathbb{R}^n)} \lesssim \|f\|_{H^{s_1}(\mathbb{R}^n)} \|g\|_{H^{s_2}(\mathbb{R}^n)}$
(for non-negative, not necessarily integer indices $s_1, s_2 \ge s$ and $s \le s_1 + s_2 - n/2$)
and asks whether the same estimate holds on a (not necessarily bounded) domain
$\Omega \subset \mathbb{R}^n$.

We formalize both mechanisms that answer the question affirmatively:
1. (Extension-operator transfer, e.g. Stein's extension theorem): If a full-space product
   estimate $N_s(F \cdot G) \le C \, N_{s_1}(F) \, N_{s_2}(G)$ holds, and $\Omega$ admits
   bounded extension operators $E_1, E_2$ with a bounded multiplicative restriction $R$
   ($R(E_1 f) = f$, $R(E_2 g) = g$, $R(F \cdot G) = R F \cdot R G$), then the domain product
   estimate holds with constant $C_R C C_1 C_2$.
2. (Intrinsic restriction-norm transfer on any domain $\Omega$): For the quotient/restriction
   norm `restrictionNorm Ω`, if the full-space product estimate holds with constant $C \ge 0$
   on admissible classes closed under products ($F \in \mathcal{F}_1, G \in \mathcal{F}_2 \implies
   F \cdot G \in \mathcal{F}_0$), then the domain product estimate holds on EVERY domain $\Omega$
   with the exact same constant $C$.

Credit: @yhay81
-/
theorem main :
    (∀ {A B : Type*} [Mul A] [Mul B]
      (N_s N_s1 N_s2 : A → ℝ) (M_s M_s1 M_s2 : B → ℝ)
      (R : A → B) (E₁ E₂ : B → A) (C C_R C₁ C₂ : ℝ),
      0 ≤ C → 0 ≤ C_R → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ F, 0 ≤ N_s1 F) → (∀ G, 0 ≤ N_s2 G) →
      (∀ f, 0 ≤ M_s1 f) → (∀ g, 0 ≤ M_s2 g) →
      (∀ F G, R (F * G) = R F * R G) →
      (∀ f, R (E₁ f) = f) → (∀ g, R (E₂ g) = g) →
      (∀ H, M_s (R H) ≤ C_R * N_s H) →
      (∀ f, N_s1 (E₁ f) ≤ C₁ * M_s1 f) →
      (∀ g, N_s2 (E₂ g) ≤ C₂ * M_s2 g) →
      (∀ F G, N_s (F * G) ≤ C * N_s1 F * N_s2 G) →
      ∀ f g : B, M_s (f * g) ≤ (C_R * C * C₁ * C₂) * M_s1 f * M_s2 g) ∧
    (∀ {X : Type*} (Ω : Set X)
      (𝒜₀ 𝒜₁ 𝒜₂ : Set (X → ℝ)) (N_s N_s1 N_s2 : (X → ℝ) → ℝ) (C : ℝ),
      0 ≤ C →
      (∀ F, 0 ≤ N_s F) → (∀ F, 0 ≤ N_s1 F) → (∀ G, 0 ≤ N_s2 G) →
      (∀ F ∈ 𝒜₁, ∀ G ∈ 𝒜₂, F * G ∈ 𝒜₀) →
      (∀ F ∈ 𝒜₁, ∀ G ∈ 𝒜₂, N_s (F * G) ≤ C * N_s1 F * N_s2 G) →
      ∀ f g : Ω → ℝ,
        (∃ F ∈ 𝒜₁, ∀ x : Ω, F x.1 = f x) →
        (∃ G ∈ 𝒜₂, ∀ x : Ω, G x.1 = g x) →
        restrictionNorm Ω 𝒜₀ N_s (f * g) ≤
          C * restrictionNorm Ω 𝒜₁ N_s1 f * restrictionNorm Ω 𝒜₂ N_s2 g) := by
  sorry

end OMA.S_mo_336047

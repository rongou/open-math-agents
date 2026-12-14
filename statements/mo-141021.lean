import Mathlib.Tactic.Ring

namespace OMA.S_mo_141021

/-!
# Galois Action on the ℓ-adic Tate Module via the Étale Homotopy Exact Sequence (MO 141021)

For an elliptic curve `E` over a field `K` and a prime `ℓ ≠ char(K)`, the homotopy exact
sequence of étale fundamental groups
`1 → π₁(E_{K^sep}) → π₁(E_K) → Gal(K^sep/K) → 1`
splits via any `K`-rational point `s : Spec(K) → E_K`, inducing a conjugation action of
`Gal(K^sep/K)` on `π₁(E_{K^sep})` and hence on its `ℓ`-adic quotient `T_ℓ(E)`.

We formalize:
1. For any short exact sequence `1 → N → Π → G → 1` and any finite étale cover fiber `A`
   (an abelian group modeling `E[n]`) equipped with a `Π`-action where `N` acts by
   deck translations via `π : N →* A` and a section `s` acts via the Galois action `α`
   fixing the basepoint `0 ∈ A`, the induced conjugation action on `A` is independent of
   the choice of section (or even set-theoretic lift) and coincides identically with `α`;
   conversely, the semidirect action `(n, g) · x = α(g)(x) + π(n)` is a valid group action
   if and only if `π` intertwines conjugation and `α`.
2. Passing to the inverse limit `T_ℓ = lim_← A_k` of a compatible projective system of
   torsion fibers `(A_k, proj_k)` yields the exact identification `π_ℓ(ρ_s(g)(γ)) = α_ℓ(g)(π_ℓ(γ))`,
   uniqueness of the quotient action `ρ_ℓ = α_ℓ`, and the Kummer 1-cocycle identity for
   any change of section `s ↦ s'`.
3. Concrete arithmetic realization for every `ℓ ≥ 3` on `T_ℓ = lim_← (ℤ/ℓ^kℤ)²` with
   `G = ℤ/2ℤ` acting by `(x, y) ↦ (x, -y)`, exhibiting two distinct splitting sections
   with non-trivial 1-cocycle that induce the exact same non-trivial Galois action.
-/

/-- A short exact sequence of groups `1 → N → P → G → 1`, modeling
`1 → π₁(E_{K^sep}) → π₁(E_K) → Gal(K^sep/K) → 1`. -/
structure ShortExactSeq (N P G : Type*) [Group N] [Group P] [Group G] where
  i : N →* P
  q : P →* G
  inj : Function.Injective i
  surj : Function.Surjective q
  exact : ∀ x : P, q x = 1 ↔ ∃ n : N, i n = x

/-- A group action of `G` on an abelian group `A` by group automorphisms. -/
structure GaloisAction (G A : Type*) [Group G] [AddCommGroup A] where
  act : G → A → A
  map_add : ∀ g x y, act g (x + y) = act g x + act g y
  map_one : ∀ x, act 1 x = x
  map_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)

/-- A finite étale multiplication-by-`n` cover fiber over `0 : Spec(K) → E_K`:
an abelian group `A` (modeling `E[n]`) with a `P`-action where `N` acts by deck translations
via `π : N → A` and the section `s : G →* P` acts via the Galois action `α`. -/
structure EtaleCoverFiber {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (s : G →* P) (A : Type*) [AddCommGroup A] where
  alpha : GaloisAction G A
  pi : N → A
  pi_mul : ∀ n₁ n₂, pi (n₁ * n₂) = pi n₁ + pi n₂
  pi_one : pi 1 = 0
  piAct : P → A → A
  piAct_one : ∀ x, piAct 1 x = x
  piAct_mul : ∀ p₁ p₂ x, piAct (p₁ * p₂) x = piAct p₁ (piAct p₂ x)
  piAct_geom : ∀ n x, piAct (E.i n) x = x + pi n
  piAct_sec : ∀ g x, piAct (s g) x = alpha.act g x

/-- Predicate expressing that `n' ∈ N` is the conjugate of `n ∈ N` by `p ∈ P`:
`i(n') = p · i(n) · p⁻¹`. -/
def IsConjIn {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (p : P) (n n' : N) : Prop :=
  E.i n' = p * E.i n * p⁻¹

/-- Predicate expressing that `c ∈ N` is the difference `s'(g) · s(g)⁻¹` of two sections
at `g ∈ G`: `i(c) = s'(g) · s(g)⁻¹`. -/
def IsSectionDiff {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (s s' : G →* P) (g : G) (c : N) : Prop :=
  E.i c = s' g * (s g)⁻¹

/-- Part 1: Existence and uniqueness of conjugation in `N`, section-independence on any
abelian quotient `A`, exact fiber-over-`0` identification `π(ρ(g)(n)) = α(g)(π(n))`,
and iff characterization of the semidirect `P`-action on `A`. -/
def Part1 : Prop :=
  ∀ {N P G : Type} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (s : G →* P),
    (∀ g, E.q (s g) = g) →
    -- Existence & uniqueness of conjugation in `N` by any `p ∈ P`
    (∀ (p : P) (n : N), ∃! n' : N, IsConjIn E p n n') ∧
    -- Fiber-over-0 identification & lift-independence for any étale cover fiber `F`
    (∀ {A : Type} [AddCommGroup A] (F : EtaleCoverFiber E s A),
      (∀ (g : G) (p : P) (n n' : N),
        E.q p = g → IsConjIn E p n n' → F.pi n' = F.alpha.act g (F.pi n)) ∧
      (∀ (s' : G →* P), (∀ g, E.q (s' g) = g) →
        ∀ (g : G) (n n₁ n₂ : N),
          IsConjIn E (s g) n n₁ → IsConjIn E (s' g) n n₂ → F.pi n₁ = F.pi n₂)) ∧
    -- Iff characterization for a semidirect `P`-action on an abelian group `A`
    (∀ {A : Type} [AddCommGroup A]
      (alpha : GaloisAction G A) (pi : N → A),
      (∀ n₁ n₂, pi (n₁ * n₂) = pi n₁ + pi n₂) → pi 1 = 0 →
      ((∀ (g : G) (n n' : N), IsConjIn E (s g) n n' → pi n' = alpha.act g (pi n)) ↔
       ∃ piAct : P → A → A,
         (∀ x, piAct 1 x = x) ∧
         (∀ p₁ p₂ x, piAct (p₁ * p₂) x = piAct p₁ (piAct p₂ x)) ∧
         (∀ n x, piAct (E.i n) x = x + pi n) ∧
         (∀ g x, piAct (s g) x = alpha.act g x)))

/-- A projective system of finite étale torsion fibers `(A_k, proj_k)` (modeling `E[ℓ^k]`)
over a short exact sequence `E` with section `s`. -/
structure TateSystem {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (s : G →* P) where
  A : Nat → Type
  instAdd : ∀ k, AddCommGroup (A k)
  fiber : ∀ k, @EtaleCoverFiber N P G _ _ _ E s (A k) (instAdd k)
  proj : ∀ k, A (k + 1) → A k
  proj_add : ∀ k x y, @proj k (@HAdd.hAdd _ _ _ (@instHAdd _ (instAdd (k + 1)).toAdd) x y) =
    @HAdd.hAdd _ _ _ (@instHAdd _ (instAdd k).toAdd) (proj k x) (proj k y)
  proj_alpha : ∀ k g x, proj k ((fiber (k + 1)).alpha.act g x) = (fiber k).alpha.act g (proj k x)
  proj_pi : ∀ k n, proj k ((fiber (k + 1)).pi n) = (fiber k).pi n

/-- Elements of the inverse limit Tate module `T_ℓ = lim_← A_k`. -/
structure TateLimit {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} (T : TateSystem E s) where
  val : ∀ k, T.A k
  compat : ∀ k, T.proj k (val (k + 1)) = val k

/-- The usual Galois action `α_ℓ` on the inverse limit `T_ℓ = lim_← A_k`. -/
def tateAlpha {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} (T : TateSystem E s)
    (g : G) (t : TateLimit T) : TateLimit T where
  val k := let _ := T.instAdd k; (T.fiber k).alpha.act g (t.val k)
  compat k := by rw [T.proj_alpha, t.compat]

/-- The `ℓ`-adic monodromy map `π_ℓ : N → T_ℓ = lim_← A_k`. -/
def tatePi {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} (T : TateSystem E s)
    (n : N) : TateLimit T where
  val k := let _ := T.instAdd k; (T.fiber k).pi n
  compat k := T.proj_pi k n

/-- Componentwise addition on `T_ℓ = lim_← A_k`. -/
def tateAdd {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} (T : TateSystem E s)
    (t₁ t₂ : TateLimit T) : TateLimit T where
  val k := @HAdd.hAdd _ _ _ (@instHAdd _ (T.instAdd k).toAdd) (t₁.val k) (t₂.val k)
  compat k := by rw [T.proj_add, t₁.compat, t₂.compat]

/-- Part 2: Identification on the inverse limit Tate module `T_ℓ = lim_← A_k`,
uniqueness of the quotient action when `π_ℓ` is surjective, and the Kummer 1-cocycle
identity for any change of section `s ↦ s'`. -/
def Part2 : Prop :=
  ∀ {N P G : Type} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (s : G →* P) (T : TateSystem E s),
    (∀ g, E.q (s g) = g) →
    -- `tateAlpha` is a group action by automorphisms of `T_ℓ`
    (∀ g t₁ t₂, tateAlpha T g (tateAdd T t₁ t₂) = tateAdd T (tateAlpha T g t₁) (tateAlpha T g t₂)) ∧
    (∀ t, tateAlpha T 1 t = t) ∧
    (∀ g₁ g₂ t, tateAlpha T (g₁ * g₂) t = tateAlpha T g₁ (tateAlpha T g₂ t)) ∧
    -- Exact identification of conjugation action with `tateAlpha` on `T_ℓ`
    (∀ (g : G) (p : P) (n n' : N),
      E.q p = g → IsConjIn E p n n' → tatePi T n' = tateAlpha T g (tatePi T n)) ∧
    -- Uniqueness on the `ℓ`-adic quotient when `tatePi` is surjective
    (Function.Surjective (tatePi T) →
      ∀ (rhoL : G → TateLimit T → TateLimit T),
        (∀ g n n', IsConjIn E (s g) n n' → rhoL g (tatePi T n) = tatePi T n') →
        ∀ g t, rhoL g t = tateAlpha T g t) ∧
    -- Change of section `s ↦ s'` yields a Kummer 1-cocycle in `T_ℓ`
    (∀ (s' : G →* P), (∀ g, E.q (s' g) = g) →
      ∀ (g₁ g₂ : G) (c₁ c₂ c₁₂ : N),
        IsSectionDiff E s s' g₁ c₁ →
        IsSectionDiff E s s' g₂ c₂ →
        IsSectionDiff E s s' (g₁ * g₂) c₁₂ →
        tatePi T c₁₂ = tateAdd T (tatePi T c₁) (tateAlpha T g₁ (tatePi T c₂)))

/-- Modular integer arithmetic `ℤ / mℤ` represented as `Fin m` for `m ≥ 1`. -/
structure ModPair (m : Nat) where
  x : Nat
  y : Nat
  hx : x < m
  hy : y < m

/-- Part 3: Concrete arithmetic realization for every `ℓ ≥ 3` on `T_ℓ = lim_← (ℤ/ℓ^kℤ)²`
with `G = ℤ/2ℤ` (complex conjugation `(x, y) ↦ (x, -y)`), exhibiting two distinct
splitting sections `s₀ ≠ s₁` with non-trivial Kummer 1-cocycle that induce the exact
same non-trivial Galois action on `T_ℓ`. -/
def Part3 : Prop :=
  ∀ ℓ : Nat, 3 ≤ ℓ →
    ∃ (N P G : Type) (_ : Group N) (_ : Group P) (_ : Group G)
      (E : ShortExactSeq N P G) (s₀ s₁ : G →* P) (T : TateSystem E s₀),
      (∀ g, E.q (s₀ g) = g) ∧
      (∀ g, E.q (s₁ g) = g) ∧
      (∀ k, T.A k = ModPair (ℓ ^ k)) ∧
      Function.Surjective (tatePi T) ∧
      (∃ g : G, s₀ g ≠ s₁ g ∧
        ∃ c : N, IsSectionDiff E s₀ s₁ g c ∧ tatePi T c ≠ tatePi T 1) ∧
      (∃ (g : G) (t : TateLimit T), tateAlpha T g t ≠ t) ∧
      (∀ (g : G) (n n₀ n₁ : N),
        IsConjIn E (s₀ g) n n₀ → IsConjIn E (s₁ g) n n₁ →
        tatePi T n₀ = tateAlpha T g (tatePi T n) ∧
        tatePi T n₁ = tateAlpha T g (tatePi T n))

theorem main : Part1 ∧ Part2 ∧ Part3 := by
  sorry

end OMA.S_mo_141021

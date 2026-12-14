import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_472790

/-!
# Fourier approximation of the Cayley graph distance function (MathOverflow 472790)

We formalize quantitative Fourier and spectral approximation bounds for the word metric
`d(g)` on the Cayley graph of a finite group `G` with symmetric generating set `S`:

1. **General finite groups — Lipschitz property, Green's identity, Dirichlet energy, and
   diameter-mean sandwich**: The Cayley word distance `wordDist S` is symmetric,
   `1`-Lipschitz along every generator `s ∈ S`, has universal Dirichlet energy bound
   `dirichletEnergy S d ≤ |S| / 2`, and satisfies `d(g₀) / 2 ≤ mean(d)` for every `g₀ ∈ G`.
2. **General finite groups — spectral / irrep-subspace residual and variance bounds**:
   For any decomposition `d = f_low + f_high` into `L_S`-orthogonal subspaces (such as
   complementary sums of irreducible representations) where the high-frequency component
   has Laplacian lower bound `Λ > 0`, the `L²` residual error satisfies
   `‖d - f_low‖₂² ≤ |S| / (2 Λ)`. Taking `f_low` to be the trivial representation (the
   mean of `d`) yields the variance bound `Var(d) ≤ |S| / (2 λ₁)` in terms of the
   spectral gap `λ₁ > 0`.
3. **Finite cyclic groups — exact character Fourier analysis and low-frequency truncation**:
   On `Multiplicative (ZMod n)`, the characters `zmodChar n k` are exact eigenfunctions
   of the Cayley Laplacian with nonnegative real eigenvalues `zmodLaplacianEig n S k`,
   satisfy exact Fourier inversion and Plancherel identities for both `L²` norm and
   Dirichlet energy, and give the explicit low-frequency truncation bound
   `‖d - d_{< Λ}‖₂² ≤ |S| / (2 Λ)`.
4. **Sharpness on even cycles**: On `Multiplicative (ZMod (2 * m))` with `S = {1, -1}`
   (`m ≥ 1`), the universal Dirichlet energy bound is attained with exact equality
   `dirichletEnergy S d = |S| / 2`.
-/

/-- A finite subset `S` of a group `G` is a symmetric generating set if `S` is closed
under inversion and every element of `G` is a product of elements of `S`. -/
def IsSymmGen {G : Type*} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ (∀ g : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = g)

/-- The word metric (Cayley graph distance from `1` to `g`) with respect to `S`. -/
noncomputable def wordDist {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ w : List G, w.length = k ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g}

/-- The normalized `L²` norm squared of `f : G → ℂ` with respect to the uniform
probability measure on a finite group `G`. -/
noncomputable def l2NormSq {G : Type*} [Fintype G] (f : G → ℂ) : ℝ :=
  (∑ g : G, ‖f g‖ ^ 2) / (Fintype.card G : ℝ)

/-- The unnormalized Cayley graph Laplacian `(L_S f)(g) = ∑_{s ∈ S} (f(g) - f(g s))`. -/
def cayleyLaplacian {G : Type*} [Group G] (S : Finset G) (f : G → ℂ) (g : G) : ℂ :=
  ∑ s ∈ S, (f g - f (g * s))

/-- The normalized Dirichlet energy `(1 / (2 |G|)) ∑_{g ∈ G} ∑_{s ∈ S} ‖f(g s) - f(g)‖²`. -/
noncomputable def dirichletEnergy {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (f : G → ℂ) : ℝ :=
  (∑ g : G, ∑ s ∈ S, ‖f (g * s) - f g‖ ^ 2) / (2 * (Fintype.card G : ℝ))

/-- The `k`-th additive character of `ZMod n`, viewed on `Multiplicative (ZMod n)`. -/
noncomputable def zmodChar (n : ℕ) [NeZero n] (k : ZMod n)
    (g : Multiplicative (ZMod n)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((k.val * (Multiplicative.toAdd g).val : ℕ) : ℂ) / (n : ℂ))

/-- The `k`-th Fourier coefficient of `f : Multiplicative (ZMod n) → ℂ`. -/
noncomputable def zmodFourierCoeff (n : ℕ) [NeZero n]
    (f : Multiplicative (ZMod n) → ℂ) (k : ZMod n) : ℂ :=
  (∑ g : Multiplicative (ZMod n), f g * star (zmodChar n k g)) / (n : ℂ)

/-- The eigenvalue of `cayleyLaplacian S` on the character `zmodChar n k`. -/
noncomputable def zmodLaplacianEig (n : ℕ) [NeZero n]
    (S : Finset (Multiplicative (ZMod n))) (k : ZMod n) : ℝ :=
  ∑ s ∈ S, (1 - (zmodChar n k s).re)

theorem main :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G),
      IsSymmGen S →
      wordDist S 1 = 0 ∧
      (∀ g : G, wordDist S g⁻¹ = wordDist S g) ∧
      (∀ g : G, ∀ s ∈ S,
        |(wordDist S (g * s) : ℝ) - (wordDist S g : ℝ)| ≤ 1) ∧
      (∀ f : G → ℂ,
        dirichletEnergy S f =
          ((∑ g : G, star (f g) * cayleyLaplacian S f g) / (Fintype.card G : ℂ)).re) ∧
      dirichletEnergy S (fun g => (wordDist S g : ℂ)) ≤ (S.card : ℝ) / 2 ∧
      (∀ g₀ : G,
        (wordDist S g₀ : ℝ) / 2 ≤
          (∑ g : G, (wordDist S g : ℝ)) / (Fintype.card G : ℝ))) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G),
      IsSymmGen S →
      (∀ (f_low f_high : G → ℂ) (Λ : ℝ),
        0 < Λ →
        (∀ g : G, f_low g + f_high g = (wordDist S g : ℂ)) →
        ∑ g : G, star (f_low g) * cayleyLaplacian S f_high g = 0 →
        Λ * l2NormSq f_high ≤ dirichletEnergy S f_high →
        l2NormSq (fun g => (wordDist S g : ℂ) - f_low g) ≤ (S.card : ℝ) / (2 * Λ)) ∧
      (∀ (lam₁ : ℝ), 0 < lam₁ →
        (∀ h : G → ℂ, ∑ g : G, h g = 0 → lam₁ * l2NormSq h ≤ dirichletEnergy S h) →
        l2NormSq (fun g => (wordDist S g : ℂ) -
          Complex.ofReal ((∑ x : G, (wordDist S x : ℝ)) / (Fintype.card G : ℝ))) ≤
          (S.card : ℝ) / (2 * lam₁))) ∧
    (∀ (n : ℕ) [NeZero n] (S : Finset (Multiplicative (ZMod n))),
      IsSymmGen S →
      (∀ k : ZMod n, 0 ≤ zmodLaplacianEig n S k) ∧
      (∀ (k : ZMod n) (g : Multiplicative (ZMod n)),
        cayleyLaplacian S (zmodChar n k) g =
          Complex.ofReal (zmodLaplacianEig n S k) * zmodChar n k g) ∧
      (∀ (f : Multiplicative (ZMod n) → ℂ) (x : Multiplicative (ZMod n)),
        ∑ k : ZMod n, zmodFourierCoeff n f k * zmodChar n k x = f x) ∧
      (∀ f : Multiplicative (ZMod n) → ℂ,
        l2NormSq f = ∑ k : ZMod n, ‖zmodFourierCoeff n f k‖ ^ 2) ∧
      (∀ f : Multiplicative (ZMod n) → ℂ,
        dirichletEnergy S f =
          ∑ k : ZMod n, zmodLaplacianEig n S k * ‖zmodFourierCoeff n f k‖ ^ 2) ∧
      (∀ Λ : ℝ, 0 < Λ →
        l2NormSq (fun x : Multiplicative (ZMod n) =>
          (wordDist S x : ℂ) -
            ∑ k ∈ Finset.univ.filter (fun k => zmodLaplacianEig n S k < Λ),
              zmodFourierCoeff n (fun g => (wordDist S g : ℂ)) k * zmodChar n k x) ≤
          (S.card : ℝ) / (2 * Λ))) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m),
      letI : NeZero (2 * m) := ⟨by omega⟩
      let S : Finset (Multiplicative (ZMod (2 * m))) :=
        {Multiplicative.ofAdd (1 : ZMod (2 * m)), Multiplicative.ofAdd (-1 : ZMod (2 * m))}
      IsSymmGen S ∧
      dirichletEnergy S (fun g => (wordDist S g : ℂ)) = (S.card : ℝ) / 2) := by
  sorry

end OMA.S_mo_472790

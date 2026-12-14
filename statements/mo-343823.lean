import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Defs

/-!
# MathOverflow 343823: K-theoretic derivation of Bézout's theorem

Formalizes the algebraic K-theory behind Bézout's theorem on projective space $\mathbb{P}^n_R$
over an arbitrary commutative base ring $R$ (including $\operatorname{Spec}(\mathbb{Z})$),
together with the exact obstruction over $\operatorname{Spec}(\mathbb{Z})$:
1. Under the projective bundle formula $K_0(\mathbb{P}^n_R) \cong K_0(R)[h]/(h^{n+1})$ with
   hyperplane class $h = [\mathcal{O}_H] = 1 - [\mathcal{O}(-1)]$, the hypersurface class
   $[\mathcal{O}_{Y_d}] = 1 - (1 - h)^d$ satisfies $[\mathcal{O}_{Y_d}] \equiv d h \pmod{h^2}$
   and the $r$-fold complete intersection product satisfies
   $\prod_{i=1}^r [\mathcal{O}_{Y_{d_i}}] \equiv (\prod_{i=1}^r d_i) h^r \pmod{h^{r+1}}$
   (in particular Bézout's product formula for $r = n$ in $K_0(\mathbb{P}^n_R)$).
2. In the codimension filtration $F^k K_0(\mathbb{P}^n_R) = (h^k)$, any classes of complementary
   codimensions $p + q = n$ with leading degrees $\deg Y, \deg Z$ satisfy
   $[Y] \cdot [Z] \equiv (\deg Y \cdot \deg Z) h^n \pmod{h^{n+1}}$.
3. The sheaf Euler characteristic $\chi_n : K_0(\mathbb{P}^n_{\mathbb{Z}}) \to \mathbb{Z}$
   defined by $\chi_n(h^k) = 1$ ($0 \le k \le n$) is well-defined modulo $h^{n+1}$, recovers
   the Bézout product $\prod_{i=1}^n d_i$, recovers $\chi(\mathbb{P}^n, \mathcal{O}(-m)) = 0$
   for $1 \le m \le n$ and $(-1)^n$ for $m = n + 1$, and satisfies
   $\chi_n([\mathcal{O}_{Y_d}]) = 1 - (-1)^n \binom{d-1}{n}$ for $d \ge 1$.
4. Over $\mathbb{Z}$, $n$-fold positive-degree hypersurface products are nonzero in
   $K_0(\mathbb{P}^n_{\mathbb{Z}})$; however, for every $m \ge 1$, the free resolution
   $0 \to \mathbb{Z} \xrightarrow{\cdot m} \mathbb{Z} \to \mathbb{Z}/m\mathbb{Z} \to 0$ is exact
   (with $\mathbb{Z}/m\mathbb{Z}$ nontrivial for $m \ge 2$), forcing every additive $K_0$-invariant
   on finitely generated $\mathbb{Z}$-modules to vanish on all torsion summands, so
   $K_0(\mathbb{P}^n_{\mathbb{Z}})$ only detects generic-fiber degrees and kills vertical
   positive-characteristic intersections.
-/

namespace OMA.S_mo_343823

/-- Class of a degree-`d` hypersurface `1 - (1 - h)^d` in `K_0(P^n_R) ≅ R[h]/(h^(n+1))`. -/
noncomputable def hypClass {R : Type*} [CommRing R] (d : ℕ) : Polynomial R :=
  1 - (1 - Polynomial.X) ^ d

/-- Equality in `K_0(P^n_R) ≅ R[h]/(h^(n+1))`: congruence modulo `h^(n+1)`. -/
def k0Eq {R : Type*} [CommRing R] (n : ℕ) (p q : Polynomial R) : Prop :=
  Polynomial.X ^ (n + 1) ∣ (p - q)

/-- The `k`-th step `F^k = (h^k)` of the codimension filtration on `K_0(P^n_R)`. -/
def codimFiltration {R : Type*} [CommRing R] (k : ℕ) (p : Polynomial R) : Prop :=
  Polynomial.X ^ k ∣ p

/-- Sheaf Euler characteristic `χ_n : K_0(P^n_ℤ) → ℤ`, sending `h^k ↦ 1` for `0 ≤ k ≤ n`. -/
def eulerChar (n : ℕ) (p : Polynomial ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), p.coeff k

/-- Exactness of the standard free resolution `0 → ℤ →[·m] ℤ → ZMod m → 0`. -/
def isShortExactZMod (m : ℕ) : Prop :=
  Function.Injective (fun x : ℤ => (m : ℤ) * x) ∧
  Function.Surjective (Int.cast : ℤ → ZMod m) ∧
  ∀ x : ℤ, (x : ZMod m) = 0 ↔ ∃ y : ℤ, (m : ℤ) * y = x

/-- K-theoretic Bézout theorem on `P^n_R` over arbitrary commutative rings `R` and the
    torsion-vanishing obstruction over `Spec(ℤ)`. -/
theorem main :
    -- (1) Hypersurface leading term and complete-intersection / Bézout product in K_0(P^n_R)
    ((∀ {R : Type} [CommRing R] (d : ℕ),
        codimFiltration 2 (hypClass (R := R) d - (d : R) • Polynomial.X)) ∧
     (∀ {R : Type} [CommRing R] (r : ℕ) (d : Fin r → ℕ),
        k0Eq r (∏ i : Fin r, hypClass (R := R) (d i))
          ((∏ i : Fin r, (d i : R)) • Polynomial.X ^ r))) ∧
    -- (2) Codimension-filtration Bézout product for complementary codimensions p + q = n
    (∀ {R : Type} [CommRing R] (n p q : ℕ), p + q = n →
      ∀ (y z rY rZ : Polynomial R) (degY degZ : R),
        y = degY • Polynomial.X ^ p + rY → codimFiltration (p + 1) rY →
        z = degZ • Polynomial.X ^ q + rZ → codimFiltration (q + 1) rZ →
        k0Eq n (y * z) ((degY * degZ) • Polynomial.X ^ n)) ∧
    -- (3) Sheaf Euler characteristic on K_0(P^n_ℤ): well-definedness, Bézout, cohomology, hypersurface χ
    ((∀ (n : ℕ) (p q : Polynomial ℤ), k0Eq n p q → eulerChar n p = eulerChar n q) ∧
     (∀ (n : ℕ) (d : Fin n → ℕ),
        eulerChar n (∏ i : Fin n, hypClass (R := ℤ) (d i)) = ∏ i : Fin n, (d i : ℤ)) ∧
     (∀ (n m : ℕ), 1 ≤ m → m ≤ n → eulerChar n ((1 - Polynomial.X) ^ m) = 0) ∧
     (∀ (n : ℕ), eulerChar n ((1 - Polynomial.X) ^ (n + 1)) = (-1 : ℤ) ^ n) ∧
     (∀ (n d : ℕ), 1 ≤ d →
        eulerChar n (hypClass (R := ℤ) d) = 1 - (-1 : ℤ) ^ n * ((d - 1).choose n : ℤ))) ∧
    -- (4) Non-vanishing of positive-degree Bézout intersections vs. torsion-vanishing over Spec(ℤ)
    ((∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) →
        ¬ k0Eq n (∏ i : Fin n, hypClass (R := ℤ) (d i)) 0) ∧
     (∀ (m : ℕ), 0 < m → isShortExactZMod m) ∧
     (∀ (m : ℕ), 2 ≤ m → (0 : ZMod m) ≠ 1) ∧
     (∀ {G : Type} [AddCommGroup G] (φ : ℕ × List ℕ → G),
        (∀ r₁ r₂ ms₁ ms₂, φ (r₁ + r₂, ms₁ ++ ms₂) = φ (r₁, ms₁) + φ (r₂, ms₂)) →
        (∀ m : ℕ, 0 < m → φ (1, []) = φ (1, []) + φ (0, [m])) →
        ∀ (r : ℕ) (ms : List ℕ), (∀ m ∈ ms, 0 < m) → φ (r, ms) = φ (r, []))) := by
  sorry

end OMA.S_mo_343823

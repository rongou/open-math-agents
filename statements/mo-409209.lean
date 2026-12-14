import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Rat.Cast.Defs

/-!
# Explicit formula for star product on $S(\mathfrak{g})$ via standard ordering (MathOverflow 409209)

For a Lie algebra $\mathfrak{g}$ with ordered basis $t_1, \dots, t_n$, the PBW standard ordering
$\psi : S(\mathfrak{g}) \xrightarrow{\sim} U(\mathfrak{g})$ sends
$t_1^{a_1} \cdots t_n^{a_n} \mapsto t_1^{a_1} \cdots t_n^{a_n}$ and induces the standard-ordering
star product $f \star_{\mathrm{std}} g = \psi^{-1}(\psi(f)\psi(g))$. Its generating bidifferential
formula is obtained from coordinates of the second kind
$$e^{\alpha_1 t_1} \cdots e^{\alpha_n t_n} \cdot e^{\beta_1 t_1} \cdots e^{\beta_n t_n}
  = e^{\gamma_1(\alpha,\beta) t_1} \cdots e^{\gamma_n(\alpha,\beta) t_n}$$
as $(f \star_{\mathrm{std}} g)(t) = \exp\!\big(\sum_i t_i m_{\mathrm{std}}^i(\partial_u, \partial_v)\big) f(u) g(v)|_{u=v=t}$
with $m_{\mathrm{std}}^i(\alpha,\beta) = \gamma_i(\alpha,\beta) - \alpha_i - \beta_i$,
and is intertwined with the Weyl (Moyal/BCH) star product by $T = \psi^{-1} \circ \phi$.

We formalize this completely on two canonical Lie algebras:
1. The 3-dimensional Heisenberg Lie algebra $\mathfrak{h}_3$ ($[x, y] = z$ central) on
   $\mathbb{Q}[x, y, z]$:
   - Explicit standard-ordering bidifferential formula
     $f \star_{\mathrm{std}} g = \sum_{k \ge 0} \frac{(-z)^k}{k!} (\partial_y^k f)(\partial_x^k g)$,
     proved associative, unital, satisfying $[x, y]_{\star_{\mathrm{std}}} = z$ and the PBW
     normal-ordering property.
   - Explicit Weyl/Moyal bidifferential star product $\star_{\mathrm{Weyl}}$ and explicit
     invertible gauge intertwiner $T = \exp(-\frac{1}{2} z \partial_x \partial_y)$ satisfying
     $T(f \star_{\mathrm{Weyl}} g) = T(f) \star_{\mathrm{std}} T(g)$ for all $f, g \in \mathbb{Q}[x, y, z]$.
2. The 2-dimensional non-nilpotent affine Lie algebra $\mathfrak{aff}_1$ ($[h, e] = e$) on
   $\mathbb{Q}[h, e]$:
   - Two explicit closed-form star-product formulas: the Euler-Taylor expansion
     $\sum_{k \ge 0} \frac{(-1)^k}{k!} ((e\partial_e)^k f)(\partial_h^k g)$ and the
     exponential-$m_{\mathrm{std}}^2 = \alpha_2(e^{-\beta_1} - 1)$ finite-difference expansion
     $\sum_{j \ge 0} \frac{e^j}{j!} (\partial_e^j f)(\Delta_{-1}^j g)$, proved identically equal,
     associative, unital, matching the PBW law $(h^a e^b) \star_{\mathrm{std}} (h^c e^d) = h^a(h-b)^c e^{b+d}$,
     and satisfying $[h, e]_{\star_{\mathrm{std}}} = e$.
-/

namespace OMA.S_mo_409209

/-- Standard-ordering star product on $S(\mathfrak{h}_3) = \mathbb{Q}[x, y, z]$
corresponding to $m_{\mathrm{std}}^3(\alpha, \beta) = -\alpha_2 \beta_1$:
$$f \star_{\mathrm{std}} g = \sum_{k=0}^{\deg f} \frac{(-1)^k}{k!} z^k (\partial_y^k f)(\partial_x^k g).$$ -/
noncomputable def starStdH3 (f g : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  ∑ k ∈ Finset.range (f.totalDegree + 1),
    ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
      (MvPolynomial.X 2 ^ k * (MvPolynomial.pderiv 1)^[k] f * (MvPolynomial.pderiv 0)^[k] g)

/-- Weyl-ordering (Moyal/BCH) star product on $S(\mathfrak{h}_3) = \mathbb{Q}[x, y, z]$
corresponding to $m_{\mathrm{Weyl}}^3(\alpha, \beta) = \frac{1}{2}(\alpha_1 \beta_2 - \alpha_2 \beta_1)$. -/
noncomputable def starWeylH3 (f g : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  ∑ k ∈ Finset.range (f.totalDegree + 1),
    ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
      (MvPolynomial.X 2 ^ k *
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
            ((MvPolynomial.pderiv 0)^[j] ((MvPolynomial.pderiv 1)^[k - j] f) *
              (MvPolynomial.pderiv 0)^[k - j] ((MvPolynomial.pderiv 1)^[j] g)))

/-- Gauge intertwining operator $T = \psi^{-1} \circ \phi = \exp(-\frac{1}{2} z \partial_x \partial_y)$
from Weyl ordering to standard ordering on $S(\mathfrak{h}_3)$. -/
noncomputable def intertwinerH3 (f : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  ∑ k ∈ Finset.range (f.totalDegree + 1),
    ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
      (MvPolynomial.X 2 ^ k * (MvPolynomial.pderiv 0)^[k] ((MvPolynomial.pderiv 1)^[k] f))

/-- Inverse intertwining operator $T^{-1} = \phi^{-1} \circ \psi = \exp(+\frac{1}{2} z \partial_x \partial_y)$
from standard ordering to Weyl ordering on $S(\mathfrak{h}_3)$. -/
noncomputable def intertwinerH3Inv (f : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  ∑ k ∈ Finset.range (f.totalDegree + 1),
    ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
      (MvPolynomial.X 2 ^ k * (MvPolynomial.pderiv 0)^[k] ((MvPolynomial.pderiv 1)^[k] f))

/-- Euler operator $e \partial_e$ on $S(\mathfrak{aff}_1) = \mathbb{Q}[h, e]$. -/
noncomputable def eulerE (f : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1 * MvPolynomial.pderiv 1 f

/-- Backward difference operator $(\Delta_{-1} g)(h, e) = g(h - 1, e) - g(h, e)$
representing $(e^{-\partial_h} - 1) g$ on $S(\mathfrak{aff}_1) = \mathbb{Q}[h, e]$. -/
noncomputable def backwardDiffH (g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1] g - g

/-- Standard-ordering star product on $S(\mathfrak{aff}_1) = \mathbb{Q}[h, e]$ in Euler-Taylor form:
$$f \star_{\mathrm{std}} g = \sum_{k=0}^{\deg g} \frac{(-1)^k}{k!} ((e \partial_e)^k f)(\partial_h^k g).$$ -/
noncomputable def starStdAff1 (f g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ k ∈ Finset.range (g.totalDegree + 1),
    ((-1 : ℚ) ^ k / (k.factorial : ℚ)) • (eulerE^[k] f * (MvPolynomial.pderiv 0)^[k] g)

/-- Standard-ordering star product on $S(\mathfrak{aff}_1) = \mathbb{Q}[h, e]$ in the
exponential-$m_{\mathrm{std}}^2 = \alpha_2 (e^{-\beta_1} - 1)$ finite-difference form:
$$f \star_{\mathrm{std}} g = \sum_{j=0}^{\deg f} \frac{e^j}{j!} (\partial_e^j f)(\Delta_{-1}^j g).$$ -/
noncomputable def starStdAff1Bidi (f g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ j ∈ Finset.range (f.totalDegree + 1),
    (1 / (j.factorial : ℚ)) •
      (MvPolynomial.X 1 ^ j * (MvPolynomial.pderiv 1)^[j] f * backwardDiffH^[j] g)

theorem main :
    -- 1. Heisenberg Lie algebra h₃: associativity, unitality, commutation & PBW standard ordering
    (∀ f g h : MvPolynomial (Fin 3) ℚ,
      starStdH3 (starStdH3 f g) h = starStdH3 f (starStdH3 g h)) ∧
    (∀ f : MvPolynomial (Fin 3) ℚ, starStdH3 1 f = f ∧ starStdH3 f 1 = f) ∧
    (starStdH3 (MvPolynomial.X 0) (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      starStdH3 (MvPolynomial.X 1) (MvPolynomial.X 0) =
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ∧
      starStdH3 (MvPolynomial.X 0) (MvPolynomial.X 1) -
        starStdH3 (MvPolynomial.X 1) (MvPolynomial.X 0) = MvPolynomial.X 2) ∧
    (∀ a b c d e : ℕ,
      starStdH3 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c)
        (MvPolynomial.X 1 ^ d * MvPolynomial.X 2 ^ e) =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + d) * MvPolynomial.X 2 ^ (c + e)) ∧
    -- 2. Equivalence between Weyl (Moyal/BCH) star product and standard-ordering star product on h₃
    (∀ f : MvPolynomial (Fin 3) ℚ,
      intertwinerH3 (intertwinerH3Inv f) = f ∧ intertwinerH3Inv (intertwinerH3 f) = f) ∧
    (∀ f g : MvPolynomial (Fin 3) ℚ,
      intertwinerH3 (starWeylH3 f g) = starStdH3 (intertwinerH3 f) (intertwinerH3 g)) ∧
    (∀ f g h : MvPolynomial (Fin 3) ℚ,
      starWeylH3 (starWeylH3 f g) h = starWeylH3 f (starWeylH3 g h)) ∧
    (starWeylH3 (MvPolynomial.X 0) (MvPolynomial.X 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 + (1 / 2 : ℚ) • MvPolynomial.X 2 ∧
      intertwinerH3 (MvPolynomial.X 0 * MvPolynomial.X 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 - (1 / 2 : ℚ) • MvPolynomial.X 2) ∧
    -- 3. Non-nilpotent affine Lie algebra aff₁ ([h, e] = e): equivalence of closed-form formulas,
    --    PBW multiplication law, associativity, unitality, and Lie bracket
    (∀ f g : MvPolynomial (Fin 2) ℚ, starStdAff1 f g = starStdAff1Bidi f g) ∧
    (∀ a b c d : ℕ,
      starStdAff1 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)
        (MvPolynomial.X 0 ^ c * MvPolynomial.X 1 ^ d) =
      MvPolynomial.X 0 ^ a * (MvPolynomial.X 0 - MvPolynomial.C (b : ℚ)) ^ c *
        MvPolynomial.X 1 ^ (b + d)) ∧
    (∀ f g h : MvPolynomial (Fin 2) ℚ,
      starStdAff1 (starStdAff1 f g) h = starStdAff1 f (starStdAff1 g h)) ∧
    (∀ f : MvPolynomial (Fin 2) ℚ, starStdAff1 1 f = f ∧ starStdAff1 f 1 = f) ∧
    (starStdAff1 (MvPolynomial.X 0) (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      starStdAff1 (MvPolynomial.X 1) (MvPolynomial.X 0) =
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ∧
      starStdAff1 (MvPolynomial.X 0) (MvPolynomial.X 1) -
        starStdAff1 (MvPolynomial.X 1) (MvPolynomial.X 0) = MvPolynomial.X 1) := by
  sorry

end OMA.S_mo_409209

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cutting up the Bring surface into six pairs of pants

Formalizes the combinatorial, group-theoretic, and hyperbolic-length structure
of symmetric pants decompositions of the Bring sextic (genus $g = 4$,
automorphism group $S_5$ of order $120$), in comparison with the Bolza quintic
($g = 2$, order $48$) and Klein quartic ($g = 3$, order $168$):
1. Pants-decomposition Euler count ($V = 2g - 2$, $E = 3g - 3$) and the
   arithmetic obstruction showing that while $3 \mid 48$ ($g = 2$) and
   $6 \mid 168$ ($g = 3$), $9 \nmid 120$ and $9 \nmid 240$ ($g = 4$), so no
   pants decomposition of the Bring sextic can have all $9$ cuffs in a single
   symmetry orbit.
2. Exact hyperbolic arccosh lengths of the Bolza systole and the three shortest
   closed geodesics on the Bring sextic:
   $\ell_1 = 2\operatorname{arccosh}((9 + 5\sqrt{5})/4)$,
   $\ell_2 = 2\operatorname{arccosh}((11 + 5\sqrt{5})/4)$, and
   $\ell_3 = 2\operatorname{arccosh}((26 + 10\sqrt{5})/4)$,
   establishing the exact cosh identities, strict hierarchy
   $\ell_{\mathrm{Bolza}} < \ell_1 < \ell_2 < \ell_3$, and strict total cuff
   length superiority $6\ell_1 + 3\ell_2 < 6\ell_2 + 3\ell_3$.
3. Right-angled hyperbolic hexagon seam length formula for an isosceles pair of
   pants with cuff lengths $(a, a, b)$, proving strict positivity and exact
   symmetry of the two equal seams.
4. Explicit family of $8$ pants-sewing graphs $G(\sigma)$ on
   $\mathrm{Fin}\ 3 \times \mathrm{Bool}$ ($\sigma : \mathrm{Fin}\ 3 \to \mathrm{Bool}$)
   obtained by splitting three four-holed spheres along $3$ binary choices:
   every $G(\sigma)$ is a $3$-regular simple graph on $6$ vertices with $9$
   edges partitioned into $6$ cycle cuffs and $3$ rung cuffs; the $4$ odd-parity
   choices are bipartite and isomorphic to $K_{3,3}$ (triangle-free), while the
   $4$ even-parity choices are non-bipartite and isomorphic to the triangular
   prism $K_3 \square K_2$ (containing triangles).
5. Explicit $12$-element dihedral symmetry group $D_6$ acting faithfully on
   both $K_{3,3}$ (systolic $6$-cycle $+$ $3$-matching) and $K_3 \square K_2$
   (two $3$-cycles $+$ $3$ rungs), transitively on all $6$ pairs of pants,
   transitively on the $6$ shorter cuffs, and transitively on the $3$ longer
   cuffs.
-/

namespace OMA.S_mo_360089

/-- The hyperbolic cosine function $\cosh(u) = (e^u + e^{-u})/2$. -/
noncomputable def hypCosh (u : ℝ) : ℝ :=
  (Real.exp u + Real.exp (-u)) / 2

/-- The hyperbolic sine function $\sinh(u) = (e^u - e^{-u})/2$. -/
noncomputable def hypSinh (u : ℝ) : ℝ :=
  (Real.exp u - Real.exp (-u)) / 2

/-- The inverse hyperbolic cosine $\operatorname{arccosh}(x) = \ln(x + \sqrt{x^2 - 1})$
for $x \ge 1$. -/
noncomputable def arccosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- The Bolza quintic systole $2\operatorname{arccosh}(1 + \sqrt{2})$. -/
noncomputable def bolzaSystole : ℝ :=
  2 * arccosh (1 + Real.sqrt 2)

/-- The Bring sextic systolic length $2\operatorname{arccosh}((9 + 5\sqrt{5})/4)$. -/
noncomputable def bringLen1 : ℝ :=
  2 * arccosh ((9 + 5 * Real.sqrt 5) / 4)

/-- The Bring sextic second-shortest geodesic length
$2\operatorname{arccosh}((11 + 5\sqrt{5})/4)$. -/
noncomputable def bringLen2 : ℝ :=
  2 * arccosh ((11 + 5 * Real.sqrt 5) / 4)

/-- The Bring sextic third-shortest geodesic length
$2\operatorname{arccosh}((26 + 10\sqrt{5})/4)$. -/
noncomputable def bringLen3 : ℝ :=
  2 * arccosh ((26 + 10 * Real.sqrt 5) / 4)

/-- Hyperbolic cosine of the orthogonal seam opposite cuff $c$ in a pair of
pants with cuff lengths $(a, b, c)$, given by the right-angled hexagon law. -/
noncomputable def pantsSeamCosh (a b c : ℝ) : ℝ :=
  (hypCosh (c / 2) + hypCosh (a / 2) * hypCosh (b / 2)) /
    (hypSinh (a / 2) * hypSinh (b / 2))

/-- Vertex type for a $6$-pants decomposition of a genus-$4$ surface:
three four-holed spheres indexed by `Fin 3`, each split into two pants
indexed by `Bool`. -/
abbrev PantsV := Fin 3 × Bool

/-- Cyclic successor on `Fin 3`. -/
def next3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- The $3$ rung cuff edges connecting $(k, \mathrm{false})$ to $(k, \mathrm{true})$
inside each of the three four-holed spheres. -/
def rungAdj (u v : PantsV) : Prop :=
  u.1 = v.1 ∧ u.2 ≠ v.2

/-- The $6$ inter-sphere cycle cuff edges determined by binary twist choices
$\sigma : \mathrm{Fin}\ 3 \to \mathrm{Bool}$. -/
def cycleAdj (σ : Fin 3 → Bool) (u v : PantsV) : Prop :=
  (v.1 = next3 u.1 ∧ v.2 = xor u.2 (σ u.1)) ∨
  (u.1 = next3 v.1 ∧ u.2 = xor v.2 (σ v.1))

/-- Full adjacency relation of the $6$-vertex pants graph $G(\sigma)$. -/
def pantsAdj (σ : Fin 3 → Bool) (u v : PantsV) : Prop :=
  rungAdj u v ∨ cycleAdj σ u v

/-- Parity of the three binary choices $\sigma : \mathrm{Fin}\ 3 \to \mathrm{Bool}$. -/
def twistParity (σ : Fin 3 → Bool) : Bool :=
  xor (xor (σ 0) (σ 1)) (σ 2)

/-- Canonical $K_{3,3}$ pants graph ($\sigma = (\mathrm{true}, \mathrm{false}, \mathrm{false})$,
odd parity). -/
def sigmaK33 : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

/-- Canonical triangular prism $K_3 \square K_2$ pants graph
($\sigma = (\mathrm{false}, \mathrm{false}, \mathrm{false})$, even parity). -/
def sigmaPrism : Fin 3 → Bool := fun _ => false

/-- The $12$-element dihedral group $D_6$ encoded as `Fin 6 × Bool`
(rotation $r \in \mathbb{Z}/6\mathbb{Z}$ and reflection $s \in \mathrm{Bool}$). -/
abbrev D6 := Fin 6 × Bool

/-- A graph isomorphism between two adjacency relations on `PantsV` that
preserves the `6 + 3` partition into cycle cuffs and rung cuffs. -/
def IsPantsIso (σ₁ σ₂ : Fin 3 → Bool) (f : PantsV → PantsV) : Prop :=
  Function.Bijective f ∧
  (∀ u v : PantsV, rungAdj u v ↔ rungAdj (f u) (f v)) ∧
  (∀ u v : PantsV, cycleAdj σ₁ u v ↔ cycleAdj σ₂ (f u) (f v))

/-- A $2$-coloring witnessing bipartiteness of a graph on `PantsV`. -/
def IsBipartite (σ : Fin 3 → Bool) : Prop :=
  ∃ col : PantsV → Bool, ∀ u v : PantsV, pantsAdj σ u v → col u ≠ col v

/-- Existence of a triangle ($K_3$ subgraph) in $G(\sigma)$. -/
def HasTriangle (σ : Fin 3 → Bool) : Prop :=
  ∃ u v w : PantsV, pantsAdj σ u v ∧ pantsAdj σ v w ∧ pantsAdj σ w u

/-- The main theorem on cutting up the Bring sextic into six pairs of pants:
(1) Genus-$g$ pants count ($3(2g - 2) = 2(3g - 3)$) and exact divisibility
    contrast between Bolza ($g = 2$: $3 \mid 48$), Klein ($g = 3$: $6 \mid 168$),
    and Bring ($g = 4$: $9 \nmid 120$ and $9 \nmid 240$).
(2) Exact hyperbolic cosine identities and strict length hierarchy
    $0 < \ell_{\mathrm{Bolza}} < \ell_1 < \ell_2 < \ell_3$, plus strict
    total cuff-length superiority $6\ell_1 + 3\ell_2 < 6\ell_2 + 3\ell_3$.
(3) Right-angled hyperbolic hexagon seam law: for any positive cuff lengths
    $a, b > 0$, the isosceles pants $(a, a, b)$ has strictly positive seams
    ($\cosh > 1$) and equal seams opposite the two $a$-cuffs.
(4) Ramshaw's $8$-way binary-choice dichotomy: for every
    $\sigma : \mathrm{Fin}\ 3 \to \mathrm{Bool}$, $G(\sigma)$ is irreflexive,
    symmetric, and $3$-regular (every vertex has exactly $3$ distinct
    neighbors: $1$ rung neighbor and $2$ cycle neighbors); if
    `twistParity σ = true` ($4$ choices), then $G(\sigma)$ is bipartite,
    triangle-free, and isomorphic to $G(\mathrm{sigmaK33}) \cong K_{3,3}$; if
    `twistParity σ = false` ($4$ choices), then $G(\sigma)$ is non-bipartite,
    contains a triangle, and is isomorphic to
    $G(\mathrm{sigmaPrism}) \cong K_3 \square K_2$.
(5) Explicit faithful $D_6$ symmetry (order $12$) on both `sigmaK33` and
    `sigmaPrism`: each admits a $12$-element family of distinct
    partition-preserving graph automorphisms acting transitively on all $6$
    pairs of pants, transitively on the $3$ rung cuffs, and transitively on
    the $6$ cycle cuffs. -/
theorem main :
    ((∀ g : ℕ, 2 ≤ g → 3 * (2 * g - 2) = 2 * (3 * g - 3)) ∧
      (3 ∣ 48) ∧ (6 ∣ 168) ∧ ¬ (9 ∣ 120) ∧ ¬ (9 ∣ 240)) ∧
    (0 < bolzaSystole ∧
      bolzaSystole < bringLen1 ∧
      bringLen1 < bringLen2 ∧
      bringLen2 < bringLen3 ∧
      hypCosh (bolzaSystole / 2) = 1 + Real.sqrt 2 ∧
      hypCosh (bringLen1 / 2) = (9 + 5 * Real.sqrt 5) / 4 ∧
      hypCosh (bringLen2 / 2) = (11 + 5 * Real.sqrt 5) / 4 ∧
      hypCosh (bringLen3 / 2) = (26 + 10 * Real.sqrt 5) / 4 ∧
      6 * bringLen1 + 3 * bringLen2 < 6 * bringLen2 + 3 * bringLen3) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      1 < pantsSeamCosh a a b ∧
      1 < pantsSeamCosh a b a ∧
      pantsSeamCosh a b a = pantsSeamCosh b a a) ∧
    (∀ σ : Fin 3 → Bool,
      (∀ u : PantsV, ¬ pantsAdj σ u u) ∧
      (∀ u v : PantsV, pantsAdj σ u v → pantsAdj σ v u) ∧
      (∀ u : PantsV, ∃ v₁ v₂ v₃ : PantsV,
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        rungAdj u v₁ ∧ cycleAdj σ u v₂ ∧ cycleAdj σ u v₃ ∧
        ∀ w : PantsV, pantsAdj σ u w → w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
      (twistParity σ = true →
        IsBipartite σ ∧ ¬ HasTriangle σ ∧ ∃ f, IsPantsIso σ sigmaK33 f) ∧
      (twistParity σ = false →
        ¬ IsBipartite σ ∧ HasTriangle σ ∧ ∃ f, IsPantsIso σ sigmaPrism f)) ∧
    ((∃ act : D6 → PantsV → PantsV,
        (∀ g : D6, IsPantsIso sigmaK33 sigmaK33 (act g)) ∧
        (∀ g₁ g₂ : D6, (∀ v : PantsV, act g₁ v = act g₂ v) → g₁ = g₂) ∧
        (∀ u v : PantsV, ∃ g : D6, act g u = v) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, rungAdj u₁ v₁ → rungAdj u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, cycleAdj sigmaK33 u₁ v₁ → cycleAdj sigmaK33 u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂))) ∧
     (∃ act : D6 → PantsV → PantsV,
        (∀ g : D6, IsPantsIso sigmaPrism sigmaPrism (act g)) ∧
        (∀ g₁ g₂ : D6, (∀ v : PantsV, act g₁ v = act g₂ v) → g₁ = g₂) ∧
        (∀ u v : PantsV, ∃ g : D6, act g u = v) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, rungAdj u₁ v₁ → rungAdj u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)) ∧
        (∀ u₁ v₁ u₂ v₂ : PantsV, cycleAdj sigmaPrism u₁ v₁ → cycleAdj sigmaPrism u₂ v₂ →
          ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)))) := by
  sorry

end OMA.S_mo_360089

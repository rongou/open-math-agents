import Mathlib.Tactic.Ring

/-!
# Number of bitangents to convex polytopes (MathOverflow 331569)

Let $P_1, P_2 \subset \mathbb{R}^d$ be disjoint convex polytopes with $n$ vertices each.
A hyperplane $H$ is tangent to $P$ if $H$ contains at least one vertex of $P$ and all of $P$
lies in one closed half-space bounded by $H$. It is a bitangent to $(P_1, P_2)$ if it is
tangent to both and contains at least $d$ vertices in total; two bitangents are distinct if
they contain different subsets of vertices.

We formalize the complete concrete geometry over $\mathbb{Q}$ across dimensions $d = 2, 3, 4$
and general $d$:
1. **Exact $d = 2$ bound ($= 4$)**: For any two strictly separated vertex sets in $\mathbb{Q}^2$,
   at most $4$ distinct bitangent lines exist (any $5$ bitangents include a colliding pair with
   identical incidence sets), and two explicit disjoint squares realize all $4$.
2. **General-$d$ Minkowski-difference duality**: A nonzero normal $u \in \mathbb{Q}^d$ defines
   an inner (separating) bitangent of $(V_1, V_2)$ if and only if $u$ supports the Minkowski
   difference $V_1 - V_2$ at $0$.
3. **Dimension $d = 3$ ($\Omega(n)$ construction + pencil-tangency bound)**:
   Two explicit disjoint $n$-vertex parabolic polygons in $\mathbb{Q}^3$ admit $n - 1$
   bitangent planes with pairwise distinct $4$-vertex incidence sets; conversely, every
   bitangent plane containing $\ge 3$ vertices contains $\ge 2$ vertices of one polytope,
   and through any fixed axis separated from a vertex set $W \subset \mathbb{Q}^3$ there are
   at most $2$ distinct tangent planes to $W$.
4. **Dimension $d = 4$ ($\Omega(n^2)$ phase transition)**:
   For every $n \ge 2$, two explicit disjoint $n$-vertex convex polygons in $\mathbb{Q}^4$
   admit $(n - 1)^2$ bitangent hyperplanes, each containing $4 = d$ vertices ($2$ from each
   polytope), with pairwise distinct vertex incidence sets.
-/

namespace OMA.S_mo_331569

/-- Linear functional $a x + b y - c$ in $\mathbb{Q}^2$. -/
def eval2 (a b c : ℚ) (p : ℚ × ℚ) : ℚ :=
  a * p.1 + b * p.2 - c

/-- A line $a x + b y = c$ is tangent to $V \subseteq \mathbb{Q}^2$ on side `s`. -/
def IsTangent2 (V : ℚ × ℚ → Prop) (a b c : ℚ) (s : Bool) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧
  (∃ p, V p ∧ eval2 a b c p = 0) ∧
  (∀ p, V p → if s then eval2 a b c p ≤ 0 else 0 ≤ eval2 a b c p)

/-- A line $a x + b y = c$ is a bitangent to $(V_1, V_2)$ in $\mathbb{Q}^2$. -/
def IsBitangent2 (V₁ V₂ : ℚ × ℚ → Prop) (a b c : ℚ) (s₁ s₂ : Bool) : Prop :=
  IsTangent2 V₁ a b c s₁ ∧ IsTangent2 V₂ a b c s₂

/-- Vertices of the left square $[-2,-1] \times [0,1] \subset \mathbb{Q}^2$. -/
def leftSquare (p : ℚ × ℚ) : Prop :=
  p = (-2, 0) ∨ p = (-1, 0) ∨ p = (-1, 1) ∨ p = (-2, 1)

/-- Vertices of the right square $[1,2] \times [0,1] \subset \mathbb{Q}^2$. -/
def rightSquare (p : ℚ × ℚ) : Prop :=
  p = (1, 0) ∨ p = (2, 0) ∨ p = (2, 1) ∨ p = (1, 1)

/-- Four explicit bitangent lines to `leftSquare` and `rightSquare`. -/
def squareBitangent : Fin 4 → ℚ × ℚ × ℚ
  | ⟨0, _⟩ => (0, 1, 1)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (-1, 2, 1)
  | ⟨3, _⟩ => (1, 2, 1)

/-- Side signs for the four explicit square bitangents. -/
def squareBitangentSide : Fin 4 → Bool × Bool
  | ⟨0, _⟩ => (true, true)
  | ⟨1, _⟩ => (false, false)
  | ⟨2, _⟩ => (false, true)
  | ⟨3, _⟩ => (true, false)

/-- Standard inner product on $\mathbb{Q}^d$. -/
def dot : ∀ {d : ℕ}, (Fin d → ℚ) → (Fin d → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, u, v => u 0 * v 0 + dot (fun i => u i.succ) (fun i => v i.succ)

/-- A vector $u \in \mathbb{Q}^d$ is nonzero. -/
def IsNonzero {d : ℕ} (u : Fin d → ℚ) : Prop :=
  ∃ i : Fin d, u i ≠ 0

/-- An inner (separating) bitangent hyperplane $\langle u, x \rangle = c$ of $(V_1, V_2)$ in $\mathbb{Q}^d$. -/
def IsInnerBitangent {d : ℕ} (V₁ V₂ : (Fin d → ℚ) → Prop) (u : Fin d → ℚ) (c : ℚ) : Prop :=
  IsNonzero u ∧
  (∃ v, V₁ v ∧ dot u v = c) ∧
  (∀ v, V₁ v → dot u v ≤ c) ∧
  (∃ w, V₂ w ∧ dot u w = c) ∧
  (∀ w, V₂ w → c ≤ dot u w)

/-- A nonzero normal $u \in \mathbb{Q}^d$ supports the Minkowski difference $V_1 - V_2$ at $0$. -/
def SupportsMinkowskiDiffAtZero {d : ℕ} (V₁ V₂ : (Fin d → ℚ) → Prop) (u : Fin d → ℚ) : Prop :=
  IsNonzero u ∧
  (∃ v w, V₁ v ∧ V₂ w ∧ dot u (fun i => v i - w i) = 0) ∧
  (∀ v w, V₁ v → V₂ w → dot u (fun i => v i - w i) ≤ 0)

/-- Linear functional $a x + b y + c z - d$ in $\mathbb{Q}^3$. -/
def eval3 (a b c d : ℚ) (p : ℚ × ℚ × ℚ) : ℚ :=
  a * p.1 + b * p.2.1 + c * p.2.2 - d

/-- A plane $a x + b y + c z = d$ is tangent to $V \subseteq \mathbb{Q}^3$ on side `s`. -/
def IsTangent3 (V : ℚ × ℚ × ℚ → Prop) (a b c d : ℚ) (s : Bool) : Prop :=
  (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
  (∃ p, V p ∧ eval3 a b c d p = 0) ∧
  (∀ p, V p → if s then eval3 a b c d p ≤ 0 else 0 ≤ eval3 a b c d p)

/-- Lower parabolic $n$-gon vertices in $\mathbb{Q}^3$ ($z = 0$). -/
def v3 (k : ℕ) : ℚ × ℚ × ℚ :=
  ((k : ℚ) + 1, ((k : ℚ) + 1) * ((k : ℚ) + 1), 0)

/-- Upper parabolic $n$-gon vertices in $\mathbb{Q}^3$ ($z = 1$). -/
def w3 (k : ℕ) : ℚ × ℚ × ℚ :=
  ((k : ℚ) + 1, ((k : ℚ) + 1) * ((k : ℚ) + 1), 1)

/-- Explicit bitangent plane $y - (2i+3)x + (i+1)(i+2) = 0$ in $\mathbb{Q}^3$. -/
def plane3 (i : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (-(2 * (i : ℚ) + 3), 1, 0, -(((i : ℚ) + 1) * ((i : ℚ) + 2)))

/-- Linear functional $a_1 x_1 + a_2 x_2 + a_3 x_3 + a_4 x_4 + c$ in $\mathbb{Q}^4$. -/
def eval4 (a₁ a₂ a₃ a₄ c : ℚ) (p : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ :=
  a₁ * p.1.1 + a₂ * p.1.2 + a₃ * p.2.1 + a₄ * p.2.2 + c

/-- A hyperplane in $\mathbb{Q}^4$ is tangent to $V \subseteq \mathbb{Q}^4$ on side `s`. -/
def IsTangent4 (V : (ℚ × ℚ) × (ℚ × ℚ) → Prop) (a₁ a₂ a₃ a₄ c : ℚ) (s : Bool) : Prop :=
  (a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0 ∨ a₄ ≠ 0) ∧
  (∃ p, V p ∧ eval4 a₁ a₂ a₃ a₄ c p = 0) ∧
  (∀ p, V p → if s then eval4 a₁ a₂ a₃ a₄ c p ≤ 0 else 0 ≤ eval4 a₁ a₂ a₃ a₄ c p)

/-- First parabolic $n$-gon vertices in $\mathbb{Q}^4$ ($x_3 = x_4 = 0$). -/
def v4 (k : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (((k : ℚ) + 1, ((k : ℚ) + 1) * ((k : ℚ) + 1)), (0, 0))

/-- Second parabolic $n$-gon vertices in $\mathbb{Q}^4$ ($x_1 = x_2 = 0$). -/
def w4 (m : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ((0, 0), ((m : ℚ) + 1, ((m : ℚ) + 1) * ((m : ℚ) + 1)))

/-- Explicit bitangent hyperplane $H_{i,j}$ in $\mathbb{Q}^4$ with cleared denominators. -/
def hyper4 (i j : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) × ℚ :=
  let Di : ℚ := ((i : ℚ) + 1) * ((i : ℚ) + 2)
  let Dj : ℚ := ((j : ℚ) + 1) * ((j : ℚ) + 2)
  ((-(2 * (i : ℚ) + 3) * Dj, Dj), (-(2 * (j : ℚ) + 3) * Di, Di), Di * Dj)

theorem main :
    -- (1a) Exact d = 2 upper bound: any 5 bitangent lines to strictly separated sets collide
    (∀ (V₁ V₂ : ℚ × ℚ → Prop),
      (∀ p, V₁ p → p.1 < 0) →
      (∀ q, V₂ q → 0 < q.1) →
      ∀ (L : Fin 5 → ℚ × ℚ × ℚ) (S : Fin 5 → Bool × Bool),
        (∀ idx, IsBitangent2 V₁ V₂ (L idx).1 (L idx).2.1 (L idx).2.2 (S idx).1 (S idx).2) →
        ∃ i j : Fin 5, i ≠ j ∧
          ∀ p : ℚ × ℚ,
            eval2 (L i).1 (L i).2.1 (L i).2.2 p = 0 ↔
            eval2 (L j).1 (L j).2.1 (L j).2.2 p = 0) ∧
    -- (1b) Exact d = 2 lower bound: two disjoint squares realize 4 distinct bitangent lines
    ((∀ p, leftSquare p → p.1 < 0) ∧
     (∀ q, rightSquare q → 0 < q.1) ∧
     (∀ idx : Fin 4,
       IsBitangent2 leftSquare rightSquare
         (squareBitangent idx).1 (squareBitangent idx).2.1 (squareBitangent idx).2.2
         (squareBitangentSide idx).1 (squareBitangentSide idx).2) ∧
     (∀ i j : Fin 4, i ≠ j →
       ∃ p : ℚ × ℚ, (leftSquare p ∨ rightSquare p) ∧
         ¬ (eval2 (squareBitangent i).1 (squareBitangent i).2.1 (squareBitangent i).2.2 p = 0 ↔
            eval2 (squareBitangent j).1 (squareBitangent j).2.1 (squareBitangent j).2.2 p = 0))) ∧
    -- (2) General-d Minkowski-difference duality for inner bitangents
    (∀ (d : ℕ) (V₁ V₂ : (Fin d → ℚ) → Prop) (u : Fin d → ℚ),
      (∃ c : ℚ, IsInnerBitangent V₁ V₂ u c) ↔ SupportsMinkowskiDiffAtZero V₁ V₂ u) ∧
    -- (3a) Dimension d = 3: explicit Ω(n) bitangent planes (n - 1 distinct 4-vertex bitangents)
    (∀ n : ℕ, 2 ≤ n →
      let V₁ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = v3 k.1
      let V₂ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = w3 k.1
      (∀ p, V₁ p → p.2.2 = 0) ∧
      (∀ q, V₂ q → q.2.2 = 1) ∧
      (∀ i : Fin (n - 1),
        let H := plane3 i.1
        IsTangent3 V₁ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        IsTangent3 V₂ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 (i.1 + 1)) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 (i.1 + 1)) = 0 ∧
        v3 i.1 ≠ v3 (i.1 + 1) ∧ w3 i.1 ≠ w3 (i.1 + 1)) ∧
      (∀ i j : Fin (n - 1), i ≠ j →
        ∃ p : ℚ × ℚ × ℚ, V₁ p ∧
          ¬ (eval3 (plane3 i.1).1 (plane3 i.1).2.1 (plane3 i.1).2.2.1 (plane3 i.1).2.2.2 p = 0 ↔
             eval3 (plane3 j.1).1 (plane3 j.1).2.1 (plane3 j.1).2.2.1 (plane3 j.1).2.2.2 p = 0))) ∧
    -- (3b) Dimension d = 3 pencil-tangency bound: at most 2 tangent planes through a separated axis
    (∀ (W : ℚ × ℚ × ℚ → Prop),
      (∀ p, W p → 0 < p.1) →
      ∀ (P : Fin 3 → ℚ × ℚ) (S : Fin 3 → Bool),
        (∀ idx, IsTangent3 W (P idx).1 (P idx).2 0 0 (S idx)) →
        ∃ i j : Fin 3, i ≠ j ∧
          ∀ p : ℚ × ℚ × ℚ,
            eval3 (P i).1 (P i).2 0 0 p = 0 ↔ eval3 (P j).1 (P j).2 0 0 p = 0) ∧
    -- (3c) Dimension d = 3 pigeonhole: any 3 distinct vertices on a plane put >= 2 in V₁ or V₂
    (∀ (V₁ V₂ : ℚ × ℚ × ℚ → Prop) (p₁ p₂ p₃ : ℚ × ℚ × ℚ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (V₁ p₁ ∨ V₂ p₁) → (V₁ p₂ ∨ V₂ p₂) → (V₁ p₃ ∨ V₂ p₃) →
      (∃ x y, x ≠ y ∧ V₁ x ∧ V₁ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃)) ∨
      (∃ x y, x ≠ y ∧ V₂ x ∧ V₂ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃))) ∧
    -- (4) Dimension d = 4: explicit Ω(n²) bitangent hyperplanes ((n - 1)² distinct 4-vertex bitangents)
    (∀ n : ℕ, 2 ≤ n →
      let V₁ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ k : Fin n, p = v4 k.1
      let V₂ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ m : Fin n, p = w4 m.1
      (∀ p, V₁ p → 1 ≤ p.1.1) ∧
      (∀ q, V₂ q → q.1.1 = 0) ∧
      (∀ i j : Fin (n - 1),
        let H := hyper4 i.1 j.1
        IsTangent4 V₁ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        IsTangent4 V₂ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 i.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 (i.1 + 1)) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 j.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 (j.1 + 1)) = 0 ∧
        v4 i.1 ≠ v4 (i.1 + 1) ∧ w4 j.1 ≠ w4 (j.1 + 1)) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n - 1), (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
        ∃ p : (ℚ × ℚ) × (ℚ × ℚ), (V₁ p ∨ V₂ p) ∧
          ¬ (eval4 (hyper4 i₁.1 j₁.1).1.1 (hyper4 i₁.1 j₁.1).1.2
                   (hyper4 i₁.1 j₁.1).2.1.1 (hyper4 i₁.1 j₁.1).2.1.2 (hyper4 i₁.1 j₁.1).2.2 p = 0 ↔
             eval4 (hyper4 i₂.1 j₂.1).1.1 (hyper4 i₂.1 j₂.1).1.2
                   (hyper4 i₂.1 j₂.1).2.1.1 (hyper4 i₂.1 j₂.1).2.1.2 (hyper4 i₂.1 j₂.1).2.2 p = 0))) := by
  sorry

end OMA.S_mo_331569

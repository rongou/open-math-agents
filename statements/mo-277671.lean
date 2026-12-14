import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-!
# Transport tubes in a sphere

Formalizes the geometry of zero-cost line transport tubes in the unit sphere
$S^{d-1} \subset \mathbb{R}^d$ ($d \ge 2$, with $d = 3$ as the primary case):
1. Fewer than $d$ tubes cannot reduce the sphere diameter below $2$ (via an
   orthogonal unit direction for general $d$, and unconditionally for any $2$
   affine lines in $\mathbb{R}^3$).
2. The $d$ coordinate axes achieve exact sphere diameter $2\sqrt{(d-1)/d}$
   ($2\sqrt{2/3}$ in $\mathbb{R}^3$), attained by the antipodal corners
   $(\pm 1, \dots, \pm 1)/\sqrt{d}$.
3. For every $\varepsilon > 0$, there exist $3$ pairwise disjoint skew lines in
   $\mathbb{R}^3$ intersecting $S^2$ whose tube-assisted sphere diameter is at
   most $2\sqrt{2/3} + \varepsilon$.
4. Among all $d$-tuples of lines through the origin (unconditionally in
   $\mathbb{R}^3$, and for any dual-basis system in $\mathbb{R}^d$), mutually
   orthogonal coordinate axes are globally optimal: every arrangement has an
   antipodal pair at tube-assisted distance at least $2\sqrt{(d-1)/d}$.
-/

namespace OMA.S_mo_277671

/-- Euclidean dot product on $\mathbb{R}^d$. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm on $\mathbb{R}^d$. -/
def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  dot x x

/-- Euclidean distance between two points in $\mathbb{R}^d$. -/
noncomputable def eucDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (sqNorm (fun i => x i - y i))

/-- Membership in the unit sphere $S^{d-1} \subset \mathbb{R}^d$. -/
def onSphere {d : ℕ} (x : Fin d → ℝ) : Prop :=
  sqNorm x = 1

/-- An affine line (transport tube) $c + \mathbb{R} u$ in $\mathbb{R}^d$
with unit direction vector $u$. -/
structure Tube (d : ℕ) where
  base : Fin d → ℝ
  dir : Fin d → ℝ
  dir_unit : sqNorm dir = 1

/-- Membership of a point $p \in \mathbb{R}^d$ in a transport tube. -/
def Tube.Mem {d : ℕ} (L : Tube d) (p : Fin d → ℝ) : Prop :=
  ∃ t : ℝ, ∀ i : Fin d, p i = L.base i + t * L.dir i

/-- Orthogonal distance from a point $x \in \mathbb{R}^d$ to a transport tube. -/
noncomputable def ptTubeDist {d : ℕ} (x : Fin d → ℝ) (L : Tube d) : ℝ :=
  let diff : Fin d → ℝ := fun i => x i - L.base i
  let proj : ℝ := dot diff L.dir
  Real.sqrt (sqNorm (fun i => diff i - proj * L.dir i))

/-- A single step in a tube-assisted path using a family of $m$ tubes:
either a Euclidean walk of cost $\|a - b\|$, or a zero-cost teleport between
two points on the same tube $L_r$. -/
inductive Step {d m : ℕ} (L : Fin m → Tube d) : (Fin d → ℝ) → (Fin d → ℝ) → Type
  | walk (a b : Fin d → ℝ) : Step L a b
  | ride (r : Fin m) (a b : Fin d → ℝ) (ha : (L r).Mem a) (hb : (L r).Mem b) : Step L a b

/-- Euclidean cost of a single step (zero for a ride along a tube). -/
noncomputable def Step.cost {d m : ℕ} {L : Fin m → Tube d} {a b : Fin d → ℝ} : Step L a b → ℝ
  | .walk a b => eucDist a b
  | .ride _ _ _ _ _ => 0

/-- A finite sequence of walk and tube-ride steps from $x$ to $y$. -/
inductive TubePath {d m : ℕ} (L : Fin m → Tube d) : (Fin d → ℝ) → (Fin d → ℝ) → Type
  | nil (x : Fin d → ℝ) : TubePath L x x
  | cons {a b c : Fin d → ℝ} (s : Step L a b) (p : TubePath L b c) : TubePath L a c

/-- Total Euclidean length of a tube-assisted path. -/
noncomputable def TubePath.cost {d m : ℕ} {L : Fin m → Tube d} {a b : Fin d → ℝ} :
    TubePath L a b → ℝ
  | .nil _ => 0
  | .cons s p => s.cost + p.cost

/-- The $k$-th standard coordinate basis vector in $\mathbb{R}^d$. -/
def stdBasis {d : ℕ} (k : Fin d) : Fin d → ℝ :=
  fun i => if i = k then 1 else 0

/-- The $d$ standard coordinate axes through the origin in $\mathbb{R}^d$. -/
def coordAxes (d : ℕ) : Fin d → Tube d :=
  fun k =>
    { base := fun _ => 0
      dir := stdBasis k
      dir_unit := by
        simp [sqNorm, dot, stdBasis] }

/-- A tube through the origin with unit direction $u$. -/
def originTube {d : ℕ} (u : Fin d → ℝ) (hu : sqNorm u = 1) : Tube d :=
  { base := fun _ => 0, dir := u, dir_unit := hu }

/-- The main theorem on transport tubes in the unit sphere $S^{d-1} \subset \mathbb{R}^d$:
(1) General-$d$ orthogonal-direction lower bound: any unit vector orthogonal to
    all tube directions has antipodal tube-assisted distance at least $2$.
(2) Unconditional $\mathbb{R}^3$ impossibility for $2$ tubes: for any $2$ affine
    lines in $\mathbb{R}^3$, some antipodal pair on $S^2$ has tube-assisted
    distance at least $2$.
(3) Coordinate axes upper bound: for every $d \ge 2$ and all $x, y \in S^{d-1}$,
    the $d$ coordinate axes admit a tube-assisted path of cost at most
    $2\sqrt{(d-1)/d}$ (strictly less than $2$).
(4) Exact attainment for coordinate axes: for every $d \ge 2$, the antipodal
    corner pair $\pm(1,\dots,1)/\sqrt{d} \in S^{d-1}$ has distance
    $\sqrt{(d-1)/d}$ to every axis and every tube-assisted path between them
    has cost at least $2\sqrt{(d-1)/d}$ (in particular $2\sqrt{2/3}$ for $d = 3$).
(5) Disjoint $\varepsilon$-perturbed axes in $\mathbb{R}^3$: for every
    $\varepsilon > 0$, there exist $3$ pairwise disjoint affine lines in
    $\mathbb{R}^3$, each intersecting $S^2$, such that every $x, y \in S^2$ are
    connected by a tube-assisted path of cost at most $2\sqrt{2/3} + \varepsilon$.
(6) Unconditional $\mathbb{R}^3$ optimality of orthogonal axes among lines
    through the origin: for any $3$ unit directions $u_0, u_1, u_2 \in S^2$,
    some antipodal pair $(x, -x)$ on $S^2$ has every tube-assisted path of cost
    at least $2\sqrt{2/3}$.
(7) General-$d$ optimality among origin-centered lines with a dual basis: for
    any $d \ge 2$ and unit directions $u_i \in S^{d-1}$ admitting dual vectors
    $v_j$ with $\langle v_j, u_i \rangle = \delta_{ij}$, some antipodal pair
    $(x, -x)$ on $S^{d-1}$ has every tube-assisted path of cost at least
    $2\sqrt{(d-1)/d}$. -/
theorem main :
    (∀ (d m : ℕ) (L : Fin m → Tube d) (p : Fin d → ℝ),
      onSphere p → (∀ r : Fin m, dot (L r).dir p = 0) →
      ∀ γ : TubePath L p (fun i => -p i), 2 ≤ γ.cost) ∧
    (∀ (L : Fin 2 → Tube 3),
      ∃ p : Fin 3 → ℝ, onSphere p ∧
        ∀ γ : TubePath L p (fun i => -p i), 2 ≤ γ.cost) ∧
    (∀ (d : ℕ), 2 ≤ d →
      2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < 2 ∧
      ∀ x y : Fin d → ℝ, onSphere x → onSphere y →
        ∃ γ : TubePath (coordAxes d) x y,
          γ.cost ≤ 2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ))) ∧
    (∀ (d : ℕ), 2 ≤ d →
      let c : Fin d → ℝ := fun _ => 1 / Real.sqrt (d : ℝ)
      onSphere c ∧
      (∀ k : Fin d, ptTubeDist c (coordAxes d k) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ))) ∧
      (∀ γ : TubePath (coordAxes d) c (fun i => -c i),
        2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ γ.cost)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ L : Fin 3 → Tube 3,
        (∀ i j : Fin 3, i ≠ j → ∀ p : Fin 3 → ℝ, ¬ ((L i).Mem p ∧ (L j).Mem p)) ∧
        (∀ i : Fin 3, ∃ q : Fin 3 → ℝ, onSphere q ∧ (L i).Mem q) ∧
        (∀ x y : Fin 3 → ℝ, onSphere x → onSphere y →
          ∃ γ : TubePath L x y, γ.cost ≤ 2 * Real.sqrt (2 / 3 : ℝ) + ε)) ∧
    (∀ (u : Fin 3 → Fin 3 → ℝ) (hu : ∀ i : Fin 3, sqNorm (u i) = 1),
      ∃ x : Fin 3 → ℝ, onSphere x ∧
        ∀ γ : TubePath (fun i => originTube (u i) (hu i)) x (fun k => -x k),
          2 * Real.sqrt (2 / 3 : ℝ) ≤ γ.cost) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∀ (u v : Fin d → Fin d → ℝ) (hu : ∀ i : Fin d, sqNorm (u i) = 1),
        (∀ i j : Fin d, dot (v j) (u i) = if i = j then 1 else 0) →
        ∃ x : Fin d → ℝ, onSphere x ∧
          ∀ γ : TubePath (fun i => originTube (u i) (hu i)) x (fun k => -x k),
            2 * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ γ.cost) := by
  sorry

end OMA.S_mo_277671

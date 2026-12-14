import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The Distance Between Two Farthest Points on the Bolza Surface (mo-138244)

We formalize the exact hyperbolic geometry of the Bolza surface $M = \mathbb{H}^2 / G$ in
the Minkowski hyperboloid model $\mathbb{H}^2 = \{ (x, y, t) \in \mathbb{R}^{2,1} \mid
x^2 + y^2 - t^2 = -1,\; t > 0 \}$, where $\cosh d(p, q) = -\langle p, q \rangle$:

1. **Exact Bolza Fuchsian Group in $\mathrm{SO}^+(2, 1)$**: Using $q = \sqrt{2}$ and
   $s = \sqrt{2 + 2\sqrt{2}}$, we construct the four opposite-side-pairing hyperbolic
   translations $g_0, g_1, g_2, g_3 \in \mathrm{SO}^+(2, 1)$ of the regular hyperbolic
   octagon with interior angle $\pi/4$ (translation length $2r$ with $\cosh r = 1 + \sqrt{2}$),
   prove each preserves the Minkowski inner product, and prove the exact genus-2 surface
   group relation $a b' c d' a^{-1} (b')^{-1} c^{-1} (d')^{-1} = I_3$ (where $a = g_0$,
   $b' = g_1^{-1}$, $c = g_2$, $d' = g_3^{-1}$).
2. **Octagon Vertices and Orbit Identification**: Every vertex of the regular Bolza octagon
   lies on $\mathbb{H}^2 \cap D_o$ at distance $\cosh R = 3 + 2\sqrt{2}$ from the center
   $o = (0, 0, 1)$, and the side-pairings identify the vertices into the same $G$-orbit.
3. **Sharp Dirichlet Circumradius Theorem**: For every point $p \in \mathbb{H}^2$ in the
   Dirichlet fundamental domain $D_o$ centered at $o$, we prove
   $-\langle p, o \rangle \le 3 + 2\sqrt{2}$, with **equality if and only if** $p$ is one
   of the 8 vertices of the regular Bolza octagon.
4. **Antipodal Side-Midpoints**: The orthogonal side-midpoints $m_0 = (s, 0, 1 + \sqrt{2})$
   and $m_2 = (0, s, 1 + \sqrt{2})$ lie in $\mathbb{H}^2 \cap D_o$ at inradius distance
   $\cosh r = 1 + \sqrt{2}$ from $o$, and their mutual distance achieves the same
   circumradius value $-\langle m_0, m_2 \rangle = 3 + 2\sqrt{2} = -\langle o, v_0 \rangle$.
-/

namespace OMA.S_mo_138244

/-- Minkowski inner product $\langle u, v \rangle = u_0 v_0 + u_1 v_1 - u_2 v_2$ on $\mathbb{R}^{2,1}$. -/
def minkInner (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 - u 2 * v 2

/-- Upper sheet of the hyperboloid model $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$. -/
def onH2 (p : Fin 3 → ℝ) : Prop :=
  minkInner p p = -1 ∧ 0 < p 2

/-- $3 \times 3$ matrix multiplication over $\mathbb{R}$. -/
def mat3Mul (A B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- $3 \times 3$ matrix-vector product over $\mathbb{R}$. -/
def mat3Vec (A : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2

/-- $3 \times 3$ identity matrix. -/
def mat3Id : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then 1 else 0

/-- Origin (center of the regular Bolza octagon) $o = (0, 0, 1) \in \mathbb{H}^2$. -/
def bolzaOrigin : Fin 3 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Hyperbolic translation along the $x$-axis by $2r$ ($\cosh 2r = 5 + 4q$, $\sinh 2r = 2(1+q)s$). -/
def bolzaT (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 5 + 4 * q
  | 0, 2 => 2 * (1 + q) * s
  | 1, 1 => 1
  | 2, 0 => 2 * (1 + q) * s
  | 2, 2 => 5 + 4 * q
  | _, _ => 0

/-- Inverse hyperbolic translation along the $x$-axis by $-2r$. -/
def bolzaTInv (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 5 + 4 * q
  | 0, 2 => -(2 * (1 + q) * s)
  | 1, 1 => 1
  | 2, 0 => -(2 * (1 + q) * s)
  | 2, 2 => 5 + 4 * q
  | _, _ => 0

/-- Euclidean rotation by $\pi/4$ in the $(x, y)$-plane. -/
noncomputable def rot45 (q : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => q / 2
  | 0, 1 => -(q / 2)
  | 1, 0 => q / 2
  | 1, 1 => q / 2
  | 2, 2 => 1
  | _, _ => 0

/-- Euclidean rotation by $-\pi/4$ in the $(x, y)$-plane. -/
noncomputable def rot45Inv (q : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => q / 2
  | 0, 1 => q / 2
  | 1, 0 => -(q / 2)
  | 1, 1 => q / 2
  | 2, 2 => 1
  | _, _ => 0

/-- The four side-pairing generators $g_0, g_1, g_2, g_3 \in \mathrm{SO}^+(2,1)$ of the Bolza octagon. -/
noncomputable def bolzaGen (q s : ℝ) : Fin 4 → (Fin 3 → Fin 3 → ℝ)
  | 0 => bolzaT q s
  | 1 => mat3Mul (rot45 q) (mat3Mul (bolzaT q s) (rot45Inv q))
  | 2 => mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (bolzaT q s) (mat3Mul (rot45Inv q) (rot45Inv q))))
  | 3 => mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q)
          (mat3Mul (bolzaT q s) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q))))))

/-- Inverses $g_0^{-1}, g_1^{-1}, g_2^{-1}, g_3^{-1} \in \mathrm{SO}^+(2,1)$ of the four Bolza generators. -/
noncomputable def bolzaGenInv (q s : ℝ) : Fin 4 → (Fin 3 → Fin 3 → ℝ)
  | 0 => bolzaTInv q s
  | 1 => mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45Inv q))
  | 2 => mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (mat3Mul (rot45Inv q) (rot45Inv q))))
  | 3 => mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q)
          (mat3Mul (bolzaTInv q s) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q))))))

/-- Dirichlet fundamental octagon $D_o$ centered at $o = (0, 0, 1)$. -/
def inDirichlet (q s : ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 4,
    -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGen q s k) bolzaOrigin) ∧
    -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGenInv q s k) bolzaOrigin)

/-- Predicate characterizing the 8 vertices of the regular Bolza octagon. -/
def isBolzaVertex (q s : ℝ) (p : Fin 3 → ℝ) : Prop :=
  p 2 = 3 + 2 * q ∧
  ((|p 0| = (1 + q) * s ∧ |p 1| = s) ∨ (|p 0| = s ∧ |p 1| = (1 + q) * s))

/-- Canonical vertex $v_0 = ((1+q)s, s, 3+2q)$ of the Bolza octagon. -/
def bolzaV0 (q s : ℝ) : Fin 3 → ℝ
  | 0 => (1 + q) * s
  | 1 => s
  | 2 => 3 + 2 * q

/-- Side-midpoint $m_0 = (s, 0, 1+q)$ on the positive $x$-axis. -/
def bolzaM0 (q s : ℝ) : Fin 3 → ℝ
  | 0 => s
  | 1 => 0
  | 2 => 1 + q

/-- Orthogonal side-midpoint $m_2 = (0, s, 1+q)$ on the positive $y$-axis. -/
def bolzaM2 (q s : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => s
  | 2 => 1 + q

theorem main :
    ∀ (q s : ℝ), q ^ 2 = 2 → 0 < q → s ^ 2 = 2 + 2 * q → 0 < s →
      -- Part 1: Bolza side-pairings are SO^+(2,1) isometries satisfying the genus-2 surface relation
      ((∀ k : Fin 4, ∀ u v : Fin 3 → ℝ,
          minkInner (mat3Vec (bolzaGen q s k) u) (mat3Vec (bolzaGen q s k) v) = minkInner u v) ∧
       (∀ k : Fin 4,
          mat3Mul (bolzaGen q s k) (bolzaGenInv q s k) = mat3Id ∧
          mat3Mul (bolzaGenInv q s k) (bolzaGen q s k) = mat3Id) ∧
       (let a := bolzaGen q s 0
        let b' := bolzaGenInv q s 1
        let c := bolzaGen q s 2
        let d' := bolzaGenInv q s 3
        let aInv := bolzaGenInv q s 0
        let b'Inv := bolzaGen q s 1
        let cInv := bolzaGenInv q s 2
        let d'Inv := bolzaGen q s 3
        mat3Mul a (mat3Mul b' (mat3Mul c (mat3Mul d'
          (mat3Mul aInv (mat3Mul b'Inv (mat3Mul cInv d'Inv)))))) = mat3Id)) ∧
      -- Part 2: All 8 Bolza octagon vertices lie on H^2 ∩ D_o and are identified by side-pairings
      ((∀ p : Fin 3 → ℝ, isBolzaVertex q s p → onH2 p ∧ inDirichlet q s p) ∧
       isBolzaVertex q s (bolzaV0 q s) ∧
       isBolzaVertex q s (mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s)) ∧
       isBolzaVertex q s (mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s))) ∧
      -- Part 3: Global sharp circumradius theorem on the Dirichlet domain D_o
      (∀ p : Fin 3 → ℝ, onH2 p → inDirichlet q s p →
        -minkInner p bolzaOrigin ≤ 3 + 2 * q ∧
        (-minkInner p bolzaOrigin = 3 + 2 * q ↔ isBolzaVertex q s p)) ∧
      -- Part 4: Orthogonal side-midpoints achieve the same circumradius distance 3 + 2q
      (onH2 (bolzaM0 q s) ∧ inDirichlet q s (bolzaM0 q s) ∧
       onH2 (bolzaM2 q s) ∧ inDirichlet q s (bolzaM2 q s) ∧
       -minkInner (bolzaM0 q s) bolzaOrigin = 1 + q ∧
       -minkInner (bolzaM2 q s) bolzaOrigin = 1 + q ∧
       -minkInner (bolzaM0 q s) (bolzaM2 q s) = 3 + 2 * q ∧
       -minkInner (bolzaM0 q s) (bolzaM2 q s) = -minkInner bolzaOrigin (bolzaV0 q s)) := by
  sorry

end OMA.S_mo_138244

import Mathlib.Analysis.Real.Sqrt

/-!
# How big a box can you wrap with a given polygon?

Formalizes the core geometric bounds, explicit wrappings, and optimality
criteria for wrapping rectangular boxes and spheres with convex polygons:
1. Universal isoperimetric volume bound for wrapping a box $B(a, b, c)$ with a
   polygon of area $A$: $S(a, b, c) = 2(ab + bc + ca) \le A$ implies
   $V(a, b, c)^2 \le (A / 6)^3$, with equality iff $a = b = c = \sqrt{A / 6}$.
2. Explicit $45^\circ$-tilted square wrapping of the unit cube inside
   $Q = \{(x, y) \in \mathbb{R}^2 \mid |x| + |y| \le 2\}$ (side $2\sqrt{2}$,
   area $8 < 9$), covering the bottom face, all four side faces, and a
   four-triangle partition of the top face.
3. Thin-strip winding-wrap theorem (Demaine–Demaine–Lubiw): for any box
   $(a, b, c)$ and any $\varepsilon > 0$, an explicit thin rectangular strip
   covers all six faces with total area strictly less than $S(a, b, c) + \varepsilon$;
   dually, for any area $A > 0$ and $\varepsilon > 0$, a cube of volume
   strictly exceeding $(A / 6)\sqrt{A / 6} - \varepsilon$ can be wrapped within
   total strip area $A$.
4. Incenter minimax optimality for any triangle $(a, b, c)$: among all points
   with nonnegative side distances $a d_a + b d_b + c d_c = 2\Delta$, the
   minimum distance $\min(d_a, d_b, d_c)$ is at most the inradius $r = \Delta / s$,
   with equality iff $d_a = d_b = d_c = r$.
5. Triangle area-to-inradius gap: every triangle satisfies
   $\Delta \ge 3\sqrt{3}\, r^2$ (equality iff equilateral), while for every
   $M > 0$ there exists a skinny isosceles triangle with $\Delta > M r^2$.
-/

namespace OMA.S_mo_395954

/-- Surface area of a rectangular box with edge lengths $a, b, c$. -/
def boxSurface (a b c : ℝ) : ℝ :=
  2 * (a * b + b * c + c * a)

/-- Volume of a rectangular box with edge lengths $a, b, c$. -/
def boxVolume (a b c : ℝ) : ℝ :=
  a * b * c

/-- Membership in the $45^\circ$-tilted square $Q = \{(x, y) \mid |x| + |y| \le 2\}$
of side length $2\sqrt{2}$ and area $8$. -/
def inTiltedSquare (x y : ℝ) : Prop :=
  |x| + |y| ≤ 2

/-- Membership in the unfolded unit-cube net consisting of the bottom face
$[-1/2, 1/2]^2$, the four side faces, and the four top-face triangular flaps. -/
def inCubeNet (x y : ℝ) : Prop :=
  (|x| ≤ 1 / 2 ∧ |y| ≤ 1 / 2) ∨
  ((1 / 2 ≤ |x| ∧ |x| ≤ 3 / 2 ∧ |y| ≤ 1 / 2) ∨
   (1 / 2 ≤ |y| ∧ |y| ≤ 3 / 2 ∧ |x| ≤ 1 / 2)) ∨
  ((3 / 2 ≤ |x| ∧ |x| ≤ 2 ∧ |y| ≤ 2 - |x|) ∨
   (3 / 2 ≤ |y| ∧ |y| ≤ 2 ∧ |x| ≤ 2 - |y|))

/-- Total paper area of a thin strip of width $w$ making $N$ lateral turns
around perimeter $2(a + b)$ and $M$ passes (each with turnaround overlap $w^2$)
across each of the two $a \times b$ end caps. -/
def stripWrapArea (a b w : ℝ) (N M : ℕ) : ℝ :=
  2 * (a + b) * ((N : ℝ) * w) + 2 * ((M : ℝ) * (b * w + w ^ 2))

/-- Validity of a nondegenerate Euclidean triangle with side lengths $a, b, c$. -/
def IsTriangle (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < c + a ∧ c < a + b

/-- Semiperimeter $s = (a + b + c) / 2$ of a triangle. -/
noncomputable def semiperimeter (a b c : ℝ) : ℝ :=
  (a + b + c) / 2

/-- Heron area $\Delta = \sqrt{s(s - a)(s - b)(s - c)}$ of a triangle. -/
noncomputable def heronArea (a b c : ℝ) : ℝ :=
  let s := semiperimeter a b c
  Real.sqrt (s * (s - a) * (s - b) * (s - c))

/-- Inradius $r = \Delta / s$ of a triangle. -/
noncomputable def inradius (a b c : ℝ) : ℝ :=
  heronArea a b c / semiperimeter a b c

/-- The main theorem on box and sphere wrapping by convex polygons:
(1) Isoperimetric box-volume bound: for any $a, b, c, A > 0$ with
    `boxSurface a b c ≤ A`, `(boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3`, with
    equality iff $a = b = c = \sqrt{A / 6}$.
(2) Explicit $45^\circ$-tilted square wrapping of the unit cube: every point
    of the unfolded unit-cube net lies inside `inTiltedSquare` (whose side
    length $2\sqrt{2}$ has square area $8 < 9$), and every point $(u, v)$ of
    the top face $[-1/2, 1/2]^2$ is covered by one of the four triangular
    flaps via an explicit rigid folding map.
(3) Thin-strip winding wrap: for any box $a, b, c > 0$ and $\varepsilon > 0$,
    there exist $w > 0$ and $N, M \ge 1$ with $c \le N w$, $a \le M w$, and
    `stripWrapArea a b w N M < boxSurface a b c + ε`; dually, for any
    $A > 0$ and $\varepsilon > 0$, there exist a cube side $s > 0$, strip width
    $w > 0$, and $N, M \ge 1$ with $s \le N w$, $s \le M w$,
    `stripWrapArea s s w N M ≤ A`, and
    `(A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s`.
(4) Incenter minimax optimality: for any valid triangle $(a, b, c)$ and any
    $d_a, d_b, d_c \ge 0$ with $a d_a + b d_b + c d_c = 2 \cdot \mathrm{heronArea}\ a\ b\ c$,
    we have $\min d_a (\min d_b d_c) \le \mathrm{inradius}\ a\ b\ c$, with
    equality iff $d_a = d_b = d_c = \mathrm{inradius}\ a\ b\ c$.
(5) Area-to-inradius isoperimetric gap and skinny-triangle divergence: every
    valid triangle satisfies $3\sqrt{3} \cdot (\mathrm{inradius}\ a\ b\ c)^2 \le \mathrm{heronArea}\ a\ b\ c$
    (with equality iff $a = b = c$), and for every $M > 0$ there exists a valid
    triangle with $M \cdot (\mathrm{inradius}\ a\ b\ c)^2 < \mathrm{heronArea}\ a\ b\ c$. -/
theorem main :
    (∀ a b c A : ℝ, 0 < a → 0 < b → 0 < c → 0 < A → boxSurface a b c ≤ A →
      (boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3 ∧
      ((boxVolume a b c) ^ 2 = (A / 6) ^ 3 ↔
        a = Real.sqrt (A / 6) ∧ b = Real.sqrt (A / 6) ∧ c = Real.sqrt (A / 6))) ∧
    ((2 * Real.sqrt 2) ^ 2 = 8 ∧
      (∀ x y : ℝ, inCubeNet x y → inTiltedSquare x y) ∧
      (∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 / 2 →
        inCubeNet (2 - u) v ∨
        inCubeNet (-2 - u) v ∨
        inCubeNet u (2 - v) ∨
        inCubeNet u (-2 - v))) ∧
    ((∀ a b c ε : ℝ, 0 < a → 0 < b → 0 < c → 0 < ε →
        ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
          c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
          stripWrapArea a b w N M < boxSurface a b c + ε) ∧
      (∀ A ε : ℝ, 0 < A → 0 < ε →
        ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
          s ≤ (N : ℝ) * w ∧ s ≤ (M : ℝ) * w ∧
          stripWrapArea s s w N M ≤ A ∧
          (A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s)) ∧
    (∀ a b c d_a d_b d_c : ℝ, IsTriangle a b c →
      0 ≤ d_a → 0 ≤ d_b → 0 ≤ d_c →
      a * d_a + b * d_b + c * d_c = 2 * heronArea a b c →
      min d_a (min d_b d_c) ≤ inradius a b c ∧
      (min d_a (min d_b d_c) = inradius a b c ↔
        d_a = inradius a b c ∧ d_b = inradius a b c ∧ d_c = inradius a b c)) ∧
    ((∀ a b c : ℝ, IsTriangle a b c →
        3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c ∧
        (3 * Real.sqrt 3 * (inradius a b c) ^ 2 = heronArea a b c ↔ a = b ∧ b = c)) ∧
      (∀ M : ℝ, 0 < M →
        ∃ a b c : ℝ, IsTriangle a b c ∧ M * (inradius a b c) ^ 2 < heronArea a b c)) := by
  sorry

end OMA.S_mo_395954

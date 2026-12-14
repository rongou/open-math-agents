import Mathlib.Tactic.Ring

/-!
# Degree and Global Sections of a Determinant Divisor Along a Pencil (mo-358259)

Let `C` be a smooth projective curve of genus `g` carrying a base-point-free pencil `α`
of degree `p + 1` (equivalently a finite flat morphism `f : C → P^1` of degree `p + 1`).
Consider `pr : C × C_p → C`, `σ : C × C_p → C_{p+1}` given by `(x, ξ) ↦ x + ξ`,
a divisor `L_d` of degree `d` on `C` (such as `d x`), and the determinant divisor
`N_d = det(σ_* pr^* L_d)` on the symmetric product `C_{p+1}` (Ein–Lazarsfeld, Prop. 2.3).
Under flat base change along the embedding `i : |α| ≅ P^1 ↪ C_{p+1}`, one has
`i^* (σ_* pr^* L_d) ≅ f_* L_d`, a rank-`(p + 1)` vector bundle on `P^1`, and hence
`i^* N_d ≅ det(f_* L_d)`.

We formalize the complete solution to both parts of the question:

1. **Birkhoff–Grothendieck Riemann–Roch, Twisting, and Additive Shift (`Part1`)**:
   - Every rank-`r` split vector bundle `E = ⨁_{j=1}^r O_{P^1}(a_j)` satisfies
     `χ(P^1, E) = deg(det E) + r`.
   - Twisting by `O_{P^1}(m)` shifts `deg(det E(m)) = deg(det E) + r · m` and
     `χ(P^1, E(m)) = χ(P^1, E) + r · m`.
   - Point-twist additivity (`0 → f_* L → f_* L(x) → O_{f(x)} → 0`): adding a point
     increases `χ` and `deg(det)` by `1` while preserving rank, giving
     `deg(det f_* L_d) = d + deg(det f_* O_C)` for all `d ∈ Z`.

2. **Exact Degree Formula `deg(i^* N_d) = d - (g + p)` and Riemann–Hurwitz (`Part2`)**:
   - Combining Leray degeneration `χ(P^1, f_* L_d) = χ(C, L_d) = d + 1 - g` with
     Riemann–Roch on `P^1` yields `deg(i^* N_d) = d - (g + p)` (constant `-(g + p)`).
   - For the ramification degree `R` satisfying Riemann–Hurwitz
     `2 g - 2 = (p + 1) (-2) + R`, we have `R = 2 (g + p)` and
     `2 · deg(det f_* O_C) = -R`, matching the symmetric-product intersection
     `|α| · (d X_x - δ) = d - R / 2 = d - (g + p)`.

3. **Exact Cohomology `h^0(|α|, i^* N_d)` and `h^1(|α|, i^* N_d)` (`Part3`)**:
   - Since `i^* N_d ≅ O_{P^1}(d - g - p)`, its global section dimension is
     `d - g - p + 1` when `d ≥ g + p` and `0` when `d < g + p` (with `h^1 = 0`
     for `d ≥ g + p` and `h^1 = g + p - d - 1` for `d < g + p`).
   - Serre duality `h^1(E) = h^0(E^∨(-2))` holds for every rank-`r` bundle on `P^1`.
   - Exact thresholds: `i^* N_d` has a nonzero section iff `d ≥ g + p`, is trivial
     iff `d = g + p`, and is very ample on `P^1` iff `d ≥ g + p + 1`.

4. **Splitting Characterization, Regularity, and Canonical Examples (`Part4`)**:
   - For any rank-`r` bundle `E` on `P^1`, `h^1(E) = 0 ↔ ∀ j, -1 ≤ a_j`, and
     `h^1(E(-1)) = 0 ↔ ∀ j, 0 ≤ a_j` (global generation), which forces `deg(det E) ≥ 0`
     and `h^0(E) = deg(det E) + r`.
   - Hyperelliptic / degree-2 pencil (`p = 1`): if `f_* O_C` has a trivial summand `a_0 = 0`,
     then `a_1 = -(g + 1)` uniquely (`f_* O_C ≅ O_{P^1} ⊕ O_{P^1}(-g - 1)`).
   - Rational curve (`g = 0`, any degree `p + 1`): if `h^0(f_* O_{P^1}) = 1` and
     `h^1(f_* O_{P^1}) = 0`, then uniquely one summand is `0` and the remaining `p`
     summands are `-1` (`f_* O_{P^1} ≅ O_{P^1} ⊕ O_{P^1}(-1)^{\oplus p}`).
-/

namespace OMA.S_mo_358259

/-! ## Split Vector Bundles on `P^1` and Cohomology -/

def finIntSum : (r : Nat) → (Fin r → Int) → Int
  | 0, _ => 0
  | r + 1, f => finIntSum r (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨r, Nat.lt_succ_self r⟩

def posPart (z : Int) : Int :=
  if 0 ≤ z then z else 0

def lineH0 (a : Int) : Int :=
  posPart (a + 1)

def lineH1 (a : Int) : Int :=
  posPart (-a - 1)

structure P1Bundle (r : Nat) where
  splits : Fin r → Int

def detDeg {r : Nat} (E : P1Bundle r) : Int :=
  finIntSum r E.splits

def bundleH0 {r : Nat} (E : P1Bundle r) : Int :=
  finIntSum r (fun j => lineH0 (E.splits j))

def bundleH1 {r : Nat} (E : P1Bundle r) : Int :=
  finIntSum r (fun j => lineH1 (E.splits j))

def bundleChi {r : Nat} (E : P1Bundle r) : Int :=
  bundleH0 E - bundleH1 E

def bundleTwist {r : Nat} (E : P1Bundle r) (m : Int) : P1Bundle r :=
  ⟨fun j => E.splits j + m⟩

def bundleDual {r : Nat} (E : P1Bundle r) : P1Bundle r :=
  ⟨fun j => -E.splits j⟩

def lineBundle (deg : Int) : P1Bundle 1 :=
  ⟨fun _ => deg⟩

/-! ## Curve Pencil Pushforward Data (Flat Base Change `i^* σ_* pr^* L_d ≅ f_* L_d`) -/

def curveChi (g : Nat) (d : Int) : Int :=
  d + 1 - (g : Int)

def IsPencilPushforward (g p : Nat) (d : Int) (E : P1Bundle (p + 1)) : Prop :=
  bundleChi E = curveChi g d

def detLineBundle {r : Nat} (E : P1Bundle r) : P1Bundle 1 :=
  lineBundle (detDeg E)

/-! ## Part 1: Birkhoff–Grothendieck Riemann–Roch, Twisting, and Additive Shift -/

def Part1 : Prop :=
  (∀ (r : Nat) (E : P1Bundle r), bundleChi E = detDeg E + (r : Int)) ∧
  (∀ (r : Nat) (E : P1Bundle r) (m : Int),
    detDeg (bundleTwist E m) = detDeg E + (r : Int) * m ∧
    bundleChi (bundleTwist E m) = bundleChi E + (r : Int) * m) ∧
  (∀ (r : Nat) (E E' : P1Bundle r),
    bundleChi E' = bundleChi E + 1 → detDeg E' = detDeg E + 1) ∧
  (∀ (g p : Nat) (E0 Ed : P1Bundle (p + 1)) (d : Int),
    IsPencilPushforward g p 0 E0 →
    IsPencilPushforward g p d Ed →
    detDeg Ed = d + detDeg E0)

/-! ## Part 2: Exact Degree Formula `d - (g + p)` and Riemann–Hurwitz -/

def Part2 : Prop :=
  (∀ (g p : Nat) (d : Int) (E : P1Bundle (p + 1)),
    IsPencilPushforward g p d E →
    detDeg E = d - ((g : Int) + (p : Int))) ∧
  (∀ (g p : Nat) (E0 : P1Bundle (p + 1)) (R : Int),
    IsPencilPushforward g p 0 E0 →
    2 * (g : Int) - 2 = ((p + 1 : Nat) : Int) * (-2) + R →
    R = 2 * ((g : Int) + (p : Int)) ∧ 0 ≤ R ∧ 2 * detDeg E0 = -R) ∧
  (∀ (g p : Nat) (d R : Int) (E : P1Bundle (p + 1)),
    IsPencilPushforward g p d E →
    2 * (g : Int) - 2 = ((p + 1 : Nat) : Int) * (-2) + R →
    2 * detDeg (detLineBundle E) = 2 * d - R)

/-! ## Part 3: Exact Cohomology `h^0(|α|, i^* N_d)`, `h^1(|α|, i^* N_d)`, and Serre Duality -/

def Part3 : Prop :=
  (∀ (r : Nat) (E : P1Bundle r),
    bundleH1 E = bundleH0 (bundleTwist (bundleDual E) (-2))) ∧
  (∀ (g p : Nat) (d : Int) (E : P1Bundle (p + 1)),
    IsPencilPushforward g p d E →
    (((g : Int) + (p : Int) ≤ d →
        bundleH0 (detLineBundle E) = d - (g : Int) - (p : Int) + 1 ∧
        bundleH1 (detLineBundle E) = 0) ∧
     (d < (g : Int) + (p : Int) →
        bundleH0 (detLineBundle E) = 0 ∧
        bundleH1 (detLineBundle E) = (g : Int) + (p : Int) - d - 1))) ∧
  (∀ (g p : Nat) (d : Int) (E : P1Bundle (p + 1)),
    IsPencilPushforward g p d E →
    ((1 ≤ bundleH0 (detLineBundle E) ↔ (g : Int) + (p : Int) ≤ d) ∧
     (detDeg (detLineBundle E) = 0 ↔ d = (g : Int) + (p : Int)) ∧
     (1 ≤ detDeg (detLineBundle E) ↔ (g : Int) + (p : Int) + 1 ≤ d)))

/-! ## Part 4: Splitting Positivity, Regularity, and Unique Splittings -/

def Part4 : Prop :=
  (∀ (r : Nat) (E : P1Bundle r),
    (bundleH1 E = 0 ↔ ∀ j : Fin r, -1 ≤ E.splits j) ∧
    (bundleH1 (bundleTwist E (-1)) = 0 ↔ ∀ j : Fin r, 0 ≤ E.splits j)) ∧
  (∀ (r : Nat) (E : P1Bundle r),
    bundleH1 (bundleTwist E (-1)) = 0 →
    0 ≤ detDeg E ∧ bundleH0 E = detDeg E + (r : Int)) ∧
  (∀ (g : Nat) (E : P1Bundle 2),
    IsPencilPushforward g 1 0 E →
    E.splits ⟨0, by omega⟩ = 0 →
    E.splits ⟨1, by omega⟩ = -((g : Int) + 1)) ∧
  (∀ (p : Nat) (E : P1Bundle (p + 1)),
    bundleH0 E = 1 →
    bundleH1 E = 0 →
    ∃ i : Fin (p + 1), ∀ j : Fin (p + 1),
      E.splits j = if j = i then 0 else -1)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_358259

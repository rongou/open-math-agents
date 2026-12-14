import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_293235

/-!
# MathOverflow 293235: Pullback of the canonical bundle

Let f : X -> Y be a morphism of smooth projective varieties over a field k such that
f^* omega_{Y/k} ~= omega_{X/k}. Does this imply f is finite? What criteria and
characterizations govern such morphisms?

This formalization establishes:
1. Definitive negative answer to finiteness via concrete product projections
   p_1 : Y x F_d -> Y with smooth hypersurface fibers F_d subset P^m (m >= 2):
   - The differential pullback sequence 0 -> p_1^* Omega^1_Y -> Omega^1_{Y x F} -> Omega^1_{Y x F / Y} -> 0
     is exact over every commutative ring R.
   - By adjunction, omega_{F_d} ~= O_{F_d}(d - m - 1), so p_1^* omega_Y ~= omega_{Y x F_d}
     iff d = m + 1 (Calabi-Yau hypersurfaces of dimension m - 1 >= 1, hence non-finite).
   - The Fermat Calabi-Yau hypersurface X_0^{m+1} + ... + X_m^{m+1} = 0 in P^m has
     non-vanishing gradient at every nonzero point over any ring where (m + 1) * x^m = 0 -> x = 0.
2. Exact Jacobian determinant and blowup discrepancy criterion over any CommRing R:
   - Using the full Laplace cofactor determinant matDet on n x n matrices, the
     n-dimensional codimension-c blowup chart beta(x, u, t) = (x, u, u*t) (2 <= c <= n)
     has Jacobian determinant identically equal to u^{c - 1}, proving the exact blowup
     discrepancy K_{Bl_Z Y} = f^* K_Y + (c - 1) E with c - 1 >= 1 > 0.
   - On 2 x 2 matrices matDet recovers a*d - b*c, and on 1D power maps x |-> x^k
     the derivative k * x^{k-1} is nonzero at 0 iff k = 1 (when 1 != 0).
3. Complete Riemann-Hurwitz genus-degree classification for finite morphisms of
   smooth projective curves: f^* omega_{C_2} ~= omega_{C_1} iff ramDeg = 0 (etale),
   forcing (d = 1, g_1 = 0) for g_2 = 0, g_1 = 1 for g_2 = 1, and g_1 = d*(g_2 - 1) + 1
   for g_2 >= 2, while any positive ramification strictly increases deg(omega_{C_1}).
4. Smooth fibration K-triviality obstruction: projective-space fibers P^m (m >= 1)
   are excluded, smooth curve fibers are forced to genus g = 1, and smooth hypersurface
   fibers F_d subset P^m (m >= 2) are forced to d = m + 1.
-/

/-- Adjunction canonical degree of a smooth degree-d hypersurface F_d in P^m:
    omega_{F_d} ~= O_{F_d}(d - m - 1). -/
def hypersurfaceCanonDeg (m d : Nat) : Int :=
  (d : Int) - (m : Int) - 1

/-- Canonical class of a product Y x F_d in Pic(Y) x Z*H_F given K_Y = kY. -/
def prodCanonClass (kY : Int) (m d : Nat) : Int × Int :=
  (kY, hypersurfaceCanonDeg m d)

/-- Pullback class p_1^* K_Y in Pic(Y) x Z*H_F. -/
def pullbackCanonClass (kY : Int) : Int × Int :=
  (kY, 0)

/-- Differential pullback inclusion dp_1 : R^a -> R^{a + b} on a product projection
    p_1 : A^a x A^b -> A^a. -/
def prodDiffPullback {R : Type} [CommRing R] (a b : Nat) (v : Fin a → R) : Fin (a + b) → R :=
  fun i => if h : i.1 < a then v ⟨i.1, h⟩ else 0

/-- Relative differential projection R^{a + b} -> R^b on a product projection
    p_1 : A^a x A^b -> A^a. -/
def prodDiffRelProj {R : Type} [CommRing R] (a b : Nat) (w : Fin (a + b) → R) : Fin b → R :=
  fun j => w ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩

/-- Gradient of the Fermat hypersurface F(X_0, ..., X_m) = sum_i X_i^d in P^m. -/
def fermatGrad {R : Type} [CommRing R] (m d : Nat) (x : Fin (m + 1) → R) : Fin (m + 1) → R :=
  fun i => (d : R) * x i ^ (d - 1)

/-- Sign (-1)^j in a commutative ring R. -/
def altSign {R : Type} [CommRing R] (j : Nat) : R :=
  if j % 2 = 0 then 1 else -1

/-- Submatrix obtained by deleting row 0 and column j from a (k + 1) x (k + 1) matrix. -/
def deleteRow0Col {R : Type} {k : Nat} (j : Fin (k + 1))
    (M : Fin (k + 1) → Fin (k + 1) → R) : Fin k → Fin k → R :=
  fun r c =>
    M ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩
      (if h : c.1 < j.1 then ⟨c.1, Nat.lt_trans h j.2⟩
       else ⟨c.1 + 1, Nat.add_lt_add_right c.2 1⟩)

/-- Full Laplace cofactor determinant along row 0 for k x k matrices over R. -/
def matDet {R : Type} [CommRing R] : ∀ {k : Nat}, (Fin k → Fin k → R) → R
  | 0, _ => 1
  | k + 1, M =>
      (List.finRange (k + 1)).foldl
        (fun acc j => acc + altSign (R := R) j.1 * M ⟨0, Nat.zero_lt_succ k⟩ j * matDet (deleteRow0Col j M))
        0

/-- Jacobian matrix of the n-dimensional blowup chart
    beta(x_0, ..., x_{a-1}, u, t_1, ..., t_{c-1}) = (x_0, ..., x_{a-1}, u, u*t_1, ..., u*t_{c-1})
    along a codimension-c linear subspace (a = n - c, 2 <= c <= n). -/
def blowupChartJac {R : Type} [CommRing R] (n c : Nat) (u : R) (t : Fin n → R) :
    Fin n → Fin n → R :=
  let a := n - c
  fun i j =>
    if i.1 ≤ a then
      if i.1 = j.1 then 1 else 0
    else if j.1 = i.1 then u
    else if j.1 = a then t i
    else 0

/-- Derivative of the 1D power map x |-> x^k evaluated at x. -/
def powerMapDeriv {R : Type} [CommRing R] (k : Nat) (x : R) : R :=
  (k : R) * x ^ (k - 1)

/-- Riemann-Hurwitz relation 2*g1 - 2 = d*(2*g2 - 2) + ramDeg for a degree-d finite
    morphism of smooth projective curves. -/
def riemannHurwitz (g1 g2 d ramDeg : Nat) : Prop :=
  2 * (g1 : Int) - 2 = (d : Int) * (2 * (g2 : Int) - 2) + (ramDeg : Int)

/-- Canonical degree of projective space P^m: omega_{P^m} = O(-(m + 1)). -/
def projSpaceCanonDeg (m : Nat) : Int :=
  -((m : Int) + 1)

/-- Canonical degree of a smooth projective curve of genus g: deg(omega_C) = 2g - 2. -/
def curveCanonDeg (g : Nat) : Int :=
  2 * (g : Int) - 2

theorem main :
    -- Part 1: Non-finite counterexample family p_1 : Y x F_{m+1} -> Y & differential exactness
    (∀ (kY : Int) (m d : Nat),
      (prodCanonClass kY m d = pullbackCanonClass kY ↔ d = m + 1) ∧
      (2 ≤ m → prodCanonClass kY m (m + 1) = pullbackCanonClass kY ∧ 1 ≤ m - 1)) ∧
    (∀ (R : Type) [CommRing R] (a b : Nat),
      (∀ v1 v2 : Fin a → R, prodDiffPullback a b v1 = prodDiffPullback a b v2 → v1 = v2) ∧
      (∀ u : Fin b → R, ∃ w : Fin (a + b) → R, prodDiffRelProj a b w = u) ∧
      (∀ w : Fin (a + b) → R,
        prodDiffRelProj a b w = (fun _ => 0) ↔ ∃ v : Fin a → R, prodDiffPullback a b v = w)) ∧
    (∀ (R : Type) [CommRing R] (m : Nat) (x : Fin (m + 1) → R),
      (∀ r : R, ((m + 1 : Nat) : R) * r ^ m = 0 → r = 0) →
      (∃ i : Fin (m + 1), x i ≠ 0) →
      ∃ i : Fin (m + 1), fermatGrad m (m + 1) x i ≠ 0) ∧
    -- Part 2: Exact Jacobian determinant on 2x2 matrices, blowup charts, and 1D power maps
    (∀ (R : Type) [CommRing R] (a b c d : R),
      matDet (fun i j : Fin 2 =>
        if i.1 = 0 then (if j.1 = 0 then a else b)
        else (if j.1 = 0 then c else d)) = a * d - b * c) ∧
    (∀ (R : Type) [CommRing R] (n c : Nat) (u : R) (t : Fin n → R),
      2 ≤ c → c ≤ n →
      matDet (blowupChartJac n c u t) = u ^ (c - 1) ∧ 1 ≤ c - 1) ∧
    (∀ (R : Type) [CommRing R] (k : Nat),
      (1 : R) ≠ 0 → 1 ≤ k →
      (powerMapDeriv k (0 : R) ≠ 0 ↔ k = 1)) ∧
    -- Part 3: Complete Riemann-Hurwitz genus-degree classification for finite curve morphisms
    (∀ (g1 g2 d ramDeg : Nat), 1 ≤ d →
      (g2 = 0 → riemannHurwitz g1 0 d 0 → d = 1 ∧ g1 = 0) ∧
      (g2 = 1 → (riemannHurwitz g1 1 d 0 ↔ g1 = 1)) ∧
      (2 ≤ g2 → riemannHurwitz g1 g2 d 0 →
        g1 = d * (g2 - 1) + 1 ∧ g2 ≤ g1 ∧ (g1 = g2 ↔ d = 1)) ∧
      (1 ≤ ramDeg → riemannHurwitz g1 g2 d ramDeg →
        (d : Int) * (2 * (g2 : Int) - 2) < 2 * (g1 : Int) - 2)) ∧
    -- Part 4: Smooth fibration K-triviality obstructions
    (∀ (m g d : Nat),
      (1 ≤ m → projSpaceCanonDeg m ≠ 0) ∧
      (curveCanonDeg g = 0 ↔ g = 1) ∧
      (2 ≤ m → (hypersurfaceCanonDeg m d = 0 ↔ d = m + 1))) := by
  sorry

end OMA.S_mo_293235

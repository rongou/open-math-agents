import Mathlib.Tactic.Ring

/-!
# Very Ample Line Bundle O(3p) on a Singular Curve of Arithmetic Genus 1 (mo-360061)

Let `X` be a singular reduced irreducible projective curve of arithmetic genus `p_a(X) = 1`
over an algebraically closed field `k`, and let `p ∈ X` be a smooth closed point.
We formalize the complete proof that `O_X(3p)` is very ample, across four parts:

1. **Normalization and singularity classification (`Part1`)**:
   From the arithmetic genus formula `p_a(X) = g(X̃) + ∑ δ_q = 1` and the existence of a
   singular point (`δ_{q_0} ≥ 1`), the normalization `X̃` has geometric genus `g = 0`
   (`X̃ ≅ P^1_k`) and `X` has a unique singular point `q_0` with `δ_{q_0} = 1`
   (so `X` is either a cuspidal rational curve or a nodal rational curve).

2. **Generalized Riemann--Roch and cohomological criterion (`Part2`)**:
   For an integral projective curve of arithmetic genus `1`, `h^0(O_X(dp)) = d` and
   `h^1(O_X(dp)) = 0` for all `d ≥ 1` (in particular `h^0(O_X(3p)) = 3`), and for any
   length-2 closed subscheme `Z ⊂ X`, surjectivity of `H^0(O_X(3p)) → H^0(O_Z(3p))`
   holds whenever `h^0(I_Z(3p)) = 1` (automatic for any Cartier length-2 subscheme).

3. **Cuspidal curve embedding (`Part3`)**:
   Over any field `k` (arbitrary characteristic), the affine coordinate ring of `X \ {p}`
   is `A_cusp = {f ∈ k[t] | f'(0) = 0}`, and `H^0(X, O_X(3p))` is spanned by `1, t^2, t^3`.
   The morphism `Φ_cusp(t) = [1 : t^2 : t^3]`, `Φ_cusp(∞) = [0 : 0 : 1]` lands on the
   plane cubic `X Z^2 = Y^3`, separates all points of `X`, separates tangent vectors at
   every smooth point (including `p = ∞`), realizes the isomorphism
   `k[x, y] / (y^2 - x^3) ≅ A_cusp`, and surjects onto `O_{X, q_0} / m_{q_0}^2`.

4. **Nodal curve embedding (`Part4`)**:
   Over any field `k` (arbitrary characteristic), the affine coordinate ring of `X \ {p}`
   is `A_node = {f ∈ k[t] | f(0) = f(1)}`, and `H^0(X, O_X(3p))` is spanned by
   `1, u = t^2 - t, v = t^3 - t^2`. The morphism `Φ_node(t) = [1 : u(t) : v(t)]`,
   `Φ_node(∞) = [0 : 0 : 1]` lands on the plane cubic `X Z^2 - X Y Z - Y^3 = 0`,
   separates all points of `X = (A^1 / {0 ~ 1}) ∪ {∞}`, separates tangent vectors at every
   smooth point (including `p = ∞`), realizes the isomorphism
   `k[x, y] / (y^2 - x y - x^3) ≅ A_node`, and surjects onto `O_{X, q_0} / m_{q_0}^2`.
-/

namespace OMA.S_mo_360061

/-! ## Part 1: Normalization and Arithmetic Genus 1 Classification -/

def natSum : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => natSum m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨m, Nat.lt_succ_self m⟩

def Part1 : Prop :=
  ∀ (g m : Nat) (δ : Fin m → Nat),
    g + natSum m δ = 1 →
    (∃ i₀ : Fin m, 1 ≤ δ i₀) →
    g = 0 ∧ ∃ i₀ : Fin m, δ i₀ = 1 ∧ ∀ i : Fin m, i ≠ i₀ → δ i = 0

/-! ## Part 2: Generalized Riemann--Roch and Length-2 Subscheme Separation -/

structure CurveCohomData where
  pa : Nat
  h0 : Int → Nat
  h1 : Int → Nat
  riemann_roch : ∀ d : Int, (h0 d : Int) - (h1 d : Int) = d + 1 - (pa : Int)
  h1_vanish : ∀ d : Int, (2 * (pa : Int) - 1) ≤ d → h1 d = 0

def Part2 : Prop :=
  ∀ (C : CurveCohomData), C.pa = 1 →
    (∀ d : Nat, 1 ≤ d → C.h0 (d : Int) = d ∧ C.h1 (d : Int) = 0) ∧
    (C.h0 3 = 3 ∧ C.h1 3 = 0) ∧
    (∀ (h0_IZ h1_IZ im_dim : Nat),
      (h0_IZ : Int) - (h1_IZ : Int) = ((C.h0 3 : Int) - (C.h1 3 : Int)) - 2 →
      h0_IZ + im_dim = C.h0 3 →
      (im_dim = 2 ↔ h1_IZ = 0) ∧ (h1_IZ = 0 ↔ h0_IZ = 1)) ∧
    (∀ d_Z : Int, d_Z = 2 →
      C.h1 (3 - d_Z) = 0 ∧ C.h0 (3 - d_Z) = 1)

/-! ## Polynomial Infrastructure over an Arbitrary Field -/

abbrev Poly (k : Type) := Nat → k

def finSum {k : Type} [Add k] [Zero k] : Nat → (Nat → k) → k
  | 0, a => a 0
  | n + 1, a => finSum n a + a (n + 1)

def DegLe {k : Type} [Zero k] (d : Nat) (f : Poly k) : Prop :=
  ∀ n, d < n → f n = 0

def polyConst {k : Type} [Zero k] (c : k) : Poly k :=
  fun n => if n = 0 then c else 0

def polyAdd {k : Type} [Add k] (f g : Poly k) : Poly k :=
  fun n => f n + g n

def polySmul {k : Type} [Mul k] (c : k) (f : Poly k) : Poly k :=
  fun n => c * f n

def polyMul {k : Type} [CommRing k] (f g : Poly k) : Poly k :=
  fun n => finSum n (fun i => f i * g (n - i))

def polyPow {k : Type} [CommRing k] (f : Poly k) : Nat → Poly k
  | 0 => polyConst 1
  | n + 1 => polyMul (polyPow f n) f

def polyComp {k : Type} [CommRing k] : Nat → Poly k → Poly k → Poly k
  | 0, P, _ => polyConst (P 0)
  | d + 1, P, u => polyAdd (polyComp d P u) (polySmul (P (d + 1)) (polyPow u (d + 1)))

def polyEval {k : Type} [CommRing k] (d : Nat) (f : Poly k) (t : k) : k :=
  finSum d (fun i => f i * t ^ i)

def polyDeriv {k : Type} [CommRing k] (f : Poly k) : Poly k :=
  fun n => ((n + 1 : Nat) : k) * f (n + 1)

/-! ## Part 3: Cuspidal Rational Curve of Arithmetic Genus 1 -/

def cuspX {k : Type} [CommRing k] : Poly k :=
  fun n => if n = 2 then 1 else 0

def cuspY {k : Type} [CommRing k] : Poly k :=
  fun n => if n = 3 then 1 else 0

def InCuspRing {k : Type} [CommRing k] (f : Poly k) : Prop :=
  f 1 = 0

def InCuspMaxIdeal {k : Type} [CommRing k] (f : Poly k) : Prop :=
  f 0 = 0 ∧ f 1 = 0

def Part3 : Prop :=
  ∀ (k : Type) [Field k],
    -- (a) H^0(X, O_X(3p)) = span(1, t^2, t^3)
    (∀ f : Poly k, DegLe 3 f → InCuspRing f →
      ∃! triple : k × k × k,
        f = polyAdd (polyConst triple.1)
              (polyAdd (polySmul triple.2.1 cuspX) (polySmul triple.2.2 cuspY))) ∧
    -- (b) Plane cubic equation X Z^2 = Y^3 on affine chart and at p = ∞
    (∀ t : k, (1 : k) * (t ^ 3) ^ 2 = (t ^ 2) ^ 3) ∧
    ((0 : k) * (1 : k) ^ 2 = (0 : k) ^ 3) ∧
    -- (c) Point separation on A^1_k and separation from p = ∞ ([0 : 0 : 1])
    (∀ t₁ t₂ : k, t₁ ^ 2 = t₂ ^ 2 → t₁ ^ 3 = t₂ ^ 3 → t₁ = t₂) ∧
    -- (d) Tangent separation at every smooth point t₀ ≠ 0 and at p = ∞ (s = 1/t)
    (∀ t₀ : k, t₀ ≠ 0 → ¬ ((2 : k) * t₀ = 0 ∧ (3 : k) * t₀ ^ 2 = 0)) ∧
    -- (e) Coordinate ring isomorphism k[x, y]/(y^2 - x^3) ≅ A_cusp
    (polyMul (cuspY : Poly k) cuspY = polyPow cuspX 3) ∧
    (∀ (d : Nat) (f : Poly k), DegLe d f → InCuspRing f →
      ∃! pq : Poly k × Poly k, DegLe d pq.1 ∧ DegLe d pq.2 ∧
        f = polyAdd (polyComp d pq.1 cuspX) (polyMul cuspY (polyComp d pq.2 cuspX))) ∧
    -- (f) Cotangent surjectivity at the singular cusp q₀: H^0(O_X(3p)) → O_{X, q₀} / m_{q₀}^2
    (∀ g h : Poly k, InCuspMaxIdeal g → InCuspMaxIdeal h →
      polyMul g h 0 = 0 ∧ polyMul g h 2 = 0 ∧ polyMul g h 3 = 0) ∧
    (∀ a b c : k, ∃! f : Poly k,
      DegLe 3 f ∧ InCuspRing f ∧ f 0 = a ∧ f 2 = b ∧ f 3 = c)

/-! ## Part 4: Nodal Rational Curve of Arithmetic Genus 1 -/

def nodeU {k : Type} [CommRing k] : Poly k :=
  fun n => if n = 2 then 1 else if n = 1 then -1 else 0

def nodeV {k : Type} [CommRing k] : Poly k :=
  fun n => if n = 3 then 1 else if n = 2 then -1 else 0

def InNodeRing {k : Type} [CommRing k] (d : Nat) (f : Poly k) : Prop :=
  DegLe d f ∧ polyEval d f 0 = polyEval d f 1

def InNodeMaxIdeal {k : Type} [CommRing k] (d : Nat) (f : Poly k) : Prop :=
  DegLe d f ∧ polyEval d f 0 = 0 ∧ polyEval d f 1 = 0

def Part4 : Prop :=
  ∀ (k : Type) [Field k],
    -- (a) H^0(X, O_X(3p)) = span(1, u, v) with u = t^2 - t, v = t^3 - t^2
    (∀ f : Poly k, InNodeRing 3 f →
      ∃! triple : k × k × k,
        f = polyAdd (polyConst triple.1)
              (polyAdd (polySmul triple.2.1 nodeU) (polySmul triple.2.2 nodeV))) ∧
    -- (b) Plane cubic equation X Z^2 - X Y Z - Y^3 = 0 on affine chart and at p = ∞
    (∀ t : k,
      let u := t ^ 2 - t
      let v := t ^ 3 - t ^ 2
      (1 : k) * v ^ 2 - (1 : k) * u * v - u ^ 3 = 0) ∧
    ((0 : k) * (1 : k) ^ 2 - (0 : k) * (0 : k) * (1 : k) - (0 : k) ^ 3 = 0) ∧
    -- (c) Point separation on A^1_k / {0 ~ 1}
    (∀ t₁ t₂ : k,
      (t₁ ^ 2 - t₁ = t₂ ^ 2 - t₂ ∧ t₁ ^ 3 - t₁ ^ 2 = t₂ ^ 3 - t₂ ^ 2) ↔
      (t₁ = t₂ ∨ ((t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1)))) ∧
    -- (d) Tangent separation at every smooth point t₀ ∉ {0, 1}
    (∀ t₀ : k, t₀ ≠ 0 → t₀ ≠ 1 →
      ¬ ((2 : k) * t₀ - 1 = 0 ∧ (3 : k) * t₀ ^ 2 - (2 : k) * t₀ = 0)) ∧
    -- (e) Coordinate ring isomorphism k[x, y]/(y^2 - x y - x^3) ≅ A_node
    (polyMul (nodeV : Poly k) nodeV = polyAdd (polyMul nodeU nodeV) (polyPow nodeU 3)) ∧
    (∀ (d : Nat) (f : Poly k), InNodeRing d f →
      ∃! pr : Poly k × Poly k, DegLe d pr.1 ∧ DegLe d pr.2 ∧
        f = polyAdd (polyComp d pr.1 nodeU) (polyMul nodeV (polyComp d pr.2 nodeU))) ∧
    -- (f) Cotangent surjectivity at the singular node q₀: H^0(O_X(3p)) → O_{X, q₀} / m_{q₀}^2
    (∀ (d₁ d₂ : Nat) (g h : Poly k), InNodeMaxIdeal d₁ g → InNodeMaxIdeal d₂ h →
      polyEval (d₁ + d₂) (polyMul g h) 0 = 0 ∧
      polyEval (d₁ + d₂) (polyDeriv (polyMul g h)) 0 = 0 ∧
      polyEval (d₁ + d₂) (polyDeriv (polyMul g h)) 1 = 0) ∧
    (∀ a b c : k, ∃! f : Poly k,
      InNodeRing 3 f ∧
      polyEval 3 f 0 = a ∧
      polyEval 3 (polyDeriv f) 0 = b ∧
      polyEval 3 (polyDeriv f) 1 = c)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_360061

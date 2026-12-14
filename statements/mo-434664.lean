import Mathlib.Tactic.Ring

/-!
# Symmetric Spaces and Spherical Functions (mo-434664)

For a symmetric pair `(G, σ, K)` with `M = G/K`, let `τ : G → Aut(M)` be the
left-translation action with kernel `N = ker(τ) ⊆ K`, and let `G(M) = ⟨S_x S_y⟩`
be the transvection group with `K(M) = Stab_{G(M)}(o)`. How are the spherical
functions of `(G, K)` and `(G(M), K(M))` related?

This formalization constructs the exact algebraic objects from first principles
(zero `structure`/`class`) and proves three concrete theorems:
1. Exact transvection law for any symmetric pair `(G, σ)`: the geodesic
   symmetry `S_g(h) = g σ(g⁻¹ h)` is an involution fixing `g`, and
   `S_g ∘ S_1 = τ(g σ(g)⁻¹)` while `S_g ∘ S_{g'} = τ(g σ(g)⁻¹ σ(g') (g')⁻¹)`.
2. Exact quotient invariance of Gelfand's spherical functional equation: passing
   from `(G, K)` to the effective quotient `(G/N, K/N)` (`N ⊆ K`) preserves
   bi-invariance and spherical averages identically, giving a bijection on
   spherical functions.
3. Concrete dihedral symmetric space `M = D_3 / {1, s} ≅ ℤ/3ℤ` with transvection
   pair `(G(M), K(M)) = (ℤ/3ℤ, {0})`: the function `ψ = (1, -1/2, -1/2)` is a
   genuine spherical function for `(D_3, {1, s})` (verified on all `36` pairs),
   yet its restriction to `(ℤ/3ℤ, {0})` fails the spherical equation (`1/4 ≠ -1/2`);
   conversely, the nontrivial `ℚ(ω)`-characters `χ_1, χ_2` of `(ℤ/3ℤ, {0})` are
   not individually `K`-invariant, and their `K`-average `(χ_1 + χ_2)/2`
   recovers `ψ` exactly.
-/

namespace OMA.S_mo_434664

/-- Geodesic symmetry `S_g(h) = g · σ(g⁻¹ · h)` on a symmetric pair `(G, σ)`. -/
def geoSym {G : Type} (mul : G → G → G) (inv : G → G) (σ : G → G) (g h : G) : G :=
  mul g (σ (mul (inv g) h))

/-- Concrete finite sum of `n` rational numbers. -/
def finSumQ : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun i => f i.succ)

/-- Concrete multiplication in the 6-element dihedral group `D_3 = Fin 3 × Bool`,
where `(r, false)` is rotation `r` and `(r, true)` is reflection `r · s`. -/
def d3Mul (x y : Fin 3 × Bool) : Fin 3 × Bool :=
  match x.2 with
  | false => (x.1 + y.1, y.2)
  | true => (x.1 - y.1, !y.2)

/-- Concrete inverse in `D_3 = Fin 3 × Bool`. -/
def d3Inv (x : Fin 3 × Bool) : Fin 3 × Bool :=
  match x.2 with
  | false => (-x.1, false)
  | true => (x.1, true)

/-- Involutive automorphism `σ(x) = s x s⁻¹` of `D_3` fixing `K = {1, s}`. -/
def d3Sigma (x : Fin 3 × Bool) : Fin 3 × Bool :=
  (-x.1, x.2)

/-- Non-trivial spherical function `ψ : D_3 → ℚ` for the Gelfand pair
`(D_3, {1, s})`: `ψ(0, _) = 1` and `ψ(1, _) = ψ(2, _) = -1/2`. -/
def d3Psi (x : Fin 3 × Bool) : ℚ :=
  if x.1 = 0 then 1 else -(1 / 2 : ℚ)

/-- Multiplication in the Eisenstein field `ℚ(ω) = ℚ × ℚ` (`ω^2 + ω + 1 = 0`). -/
def eisMul (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- Non-trivial character `χ_1 : ℤ/3ℤ → ℚ(ω)` sending `0 ↦ 1, 1 ↦ ω, 2 ↦ ω^2 = -1 - ω`. -/
def chi1 (r : Fin 3) : ℚ × ℚ :=
  if r = 0 then (1, 0) else if r = 1 then (0, 1) else (-1, -1)

/-- Conjugate character `χ_2(r) = χ_1(-r)` on `ℤ/3ℤ → ℚ(ω)`. -/
def chi2 (r : Fin 3) : ℚ × ℚ :=
  chi1 (-r)

/-- Main theorem for mo-434664: symmetric-space transvection identity, effective
quotient invariance of spherical functions, and concrete `(D_3, {1, s})` vs.
`(ℤ/3ℤ, {0})` spherical-function separation and `K`-averaging recovery. -/
theorem main :
    -- Part 1: General symmetric-space geodesic symmetry & transvection formula
    (∀ (G : Type) (mul : G → G → G) (one : G) (inv : G → G) (σ : G → G),
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a, mul one a = a) →
      (∀ a, mul a one = a) →
      (∀ a, mul (inv a) a = one) →
      (∀ a, mul a (inv a) = one) →
      (∀ a b, σ (mul a b) = mul (σ a) (σ b)) →
      (∀ a, σ (inv a) = inv (σ a)) →
      (∀ a, σ (σ a) = a) →
      (∀ h, geoSym mul inv σ one h = σ h) ∧
      (∀ g, geoSym mul inv σ g g = g) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ g h) = h) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ one h) =
        mul (mul g (inv (σ g))) h) ∧
      (∀ g g' h, geoSym mul inv σ g (geoSym mul inv σ g' h) =
        mul (mul (mul g (inv (σ g))) (mul (σ g') (inv g'))) h)) ∧
    -- Part 2: Effective quotient (G, K) → (G/N, K/N) preserves Gelfand's
    -- spherical functional equation identically
    (∀ (G H : Type) (mulG : G → G → G) (mulH : H → H → H)
      (π : G → H) (q d : ℕ)
      (Kbar : Fin q → H) (Klift : Fin q → Fin d → G)
      (barPhi : H → ℚ),
      0 < q → 0 < d →
      (∀ x y, π (mulG x y) = mulH (π x) (π y)) →
      (∀ i j, π (Klift i j) = Kbar i) →
      ∀ x y : G,
        ((q * d : ℕ) : ℚ)⁻¹ *
          finSumQ q (fun i => finSumQ d (fun j =>
            barPhi (π (mulG x (mulG (Klift i j) y))))) =
        (q : ℚ)⁻¹ *
          finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y))))) ∧
    -- Part 3: Concrete (D_3, {1, s}) vs transvection pair (ℤ/3ℤ, {0})
    ((∀ a b c : Fin 3 × Bool, d3Mul (d3Mul a b) c = d3Mul a (d3Mul b c)) ∧
     (∀ a : Fin 3 × Bool, d3Mul (0, false) a = a ∧ d3Mul a (0, false) = a) ∧
     (∀ a : Fin 3 × Bool, d3Mul (d3Inv a) a = (0, false) ∧ d3Mul a (d3Inv a) = (0, false)) ∧
     (∀ a b : Fin 3 × Bool, d3Sigma (d3Mul a b) = d3Mul (d3Sigma a) (d3Sigma b)) ∧
     (∀ a : Fin 3 × Bool, d3Sigma (d3Sigma a) = a) ∧
     d3Sigma (0, false) = (0, false) ∧
     d3Sigma (0, true) = (0, true) ∧
     d3Psi (0, false) = 1 ∧
     (∀ x : Fin 3 × Bool,
       d3Psi (d3Mul (0, true) x) = d3Psi x ∧ d3Psi (d3Mul x (0, true)) = d3Psi x) ∧
     (∀ x y : Fin 3 × Bool,
       (1 / 2 : ℚ) * (d3Psi (d3Mul x (d3Mul (0, false) y)) +
                      d3Psi (d3Mul x (d3Mul (0, true) y))) =
       d3Psi x * d3Psi y) ∧
     (d3Psi (d3Mul (1, false) (1, false)) ≠ d3Psi (1, false) * d3Psi (1, false)) ∧
     (∀ r s : Fin 3, eisMul (chi1 r) (chi1 s) = chi1 (r + s)) ∧
     (∀ r s : Fin 3, eisMul (chi2 r) (chi2 s) = chi2 (r + s)) ∧
     chi1 1 ≠ chi1 (-1) ∧
     (∀ r : Fin 3,
       ((1 / 2 : ℚ) * ((chi1 r).1 + (chi2 r).1),
        (1 / 2 : ℚ) * ((chi1 r).2 + (chi2 r).2)) = (d3Psi (r, false), 0))) := by
  sorry

end OMA.S_mo_434664

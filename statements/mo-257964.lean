import Mathlib.Data.ZMod.Defs

namespace OMA.S_mo_257964

/-!
# The Steenrod Algebra of the Dihedral Group D_{2n}, n = 0 (mod 4) (mo-257964)

Reference: https://mathoverflow.net/questions/257964

For every positive integer `n` divisible by `4`, let `D_{2n} = <r, s | r^n = s^2 = 1, r s r = s>`
be the dihedral group of order `2n`. Its mod-2 cohomology ring is
`H*(D_{2n}; Z/2) ≅ Z/2[x, y, w] / (x y + x^2)` where `x, y ∈ H^1(D_{2n}; Z/2)` are dual to
the rotation `r` and reflection `s` (with `y = w_1(rho) = det(rho)` for the standard 2D
orthogonal representation `rho : D_{2n} -> O(2)`), and `w = w_2(rho) ∈ H^2(D_{2n}; Z/2)`
is the second Stiefel-Whitney class of `rho`, realized as the extension 2-cocycle of the
Pin^+(2) double cover central extension `1 -> Z/2 -> D_{4n} -> D_{2n} -> 1`.

Using inhomogeneous bar cochains and the mod-2 Bockstein homomorphism
`Sq^1 : H^2(D_{2n}; Z/2) -> H^3(D_{2n}; Z/2)` of `0 -> Z/2 -> Z/4 -> Z/2 -> 0`,
we establish for all `n > 0` with `4 | n`:
1. The dihedral group structure, presentation, and Pin^+(2) central extension defining `w`.
2. The cocycle conditions and the cohomology ring relation `x y + x^2 = 0` in `H^2(D_{2n}; Z/2)`.
3. The Steenrod square action `Sq^1(w) = w ∪ y = y ∪ w` in `H^3(D_{2n}; Z/2)`.
4. Nontriviality `Sq^1(w) ≠ 0` and refutation of the initial guess `Sq^1(w) = w ∪ x + w ∪ y`.
-/

/-- Elements of the dihedral group `D_{2n}` represented as `r^rot * s^refl`. -/
structure Dihedral (n : ℕ) where
  rot : Fin n
  refl : Bool

/-- Group multiplication on `D_{2n}` with `s * r = r^(-1) * s`. -/
def mulD {n : ℕ} (g₁ g₂ : Dihedral n) : Dihedral n :=
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) g₁.rot.isLt
  if g₁.refl then
    ⟨⟨(g₁.rot.val + (n - g₂.rot.val)) % n, Nat.mod_lt _ hn⟩, !g₂.refl⟩
  else
    ⟨⟨(g₁.rot.val + g₂.rot.val) % n, Nat.mod_lt _ hn⟩, g₂.refl⟩

/-- Identity element `1 ∈ D_{2n}`. -/
def oneD {n : ℕ} (hn : 0 < n) : Dihedral n :=
  ⟨⟨0, hn⟩, false⟩

/-- Group inverse on `D_{2n}`. -/
def invD {n : ℕ} (g : Dihedral n) : Dihedral n :=
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) g.rot.isLt
  if g.refl then
    g
  else
    ⟨⟨(n - g.rot.val) % n, Nat.mod_lt _ hn⟩, false⟩

/-- Rotation generator `r ∈ D_{2n}`. -/
def genR {n : ℕ} (hn : 0 < n) : Dihedral n :=
  ⟨⟨1 % n, Nat.mod_lt 1 hn⟩, false⟩

/-- Reflection generator `s ∈ D_{2n}`. -/
def genS {n : ℕ} (hn : 0 < n) : Dihedral n :=
  ⟨⟨0, hn⟩, true⟩

/-- Natural-number powers in `D_{2n}`. -/
def powD {n : ℕ} (hn : 0 < n) (g : Dihedral n) : ℕ → Dihedral n
  | 0 => oneD hn
  | k + 1 => mulD (powD hn g k) g

/-- Double-cover projection `D_{4n} -> D_{2n}` induced by `Pin^+(2) -> O(2)`. -/
def projD {n : ℕ} (hn : 0 < n) (g : Dihedral (2 * n)) : Dihedral n :=
  ⟨⟨g.rot.val % n, Nat.mod_lt _ hn⟩, g.refl⟩

/-- Central kernel inclusion `Z/2 -> D_{4n}` sending `1` to `r^n`. -/
def inclD {n : ℕ} (hn : 0 < n) (a : ZMod 2) : Dihedral (2 * n) :=
  ⟨⟨a.val * n, Nat.mul_lt_mul_of_pos_right a.isLt hn⟩, false⟩

/-- Standard set-theoretic section `D_{2n} -> D_{4n}` lifting `0 ≤ a < n` identically. -/
def secD {n : ℕ} (g : Dihedral n) : Dihedral (2 * n) :=
  ⟨⟨g.rot.val, by
    have h1 : g.rot.val < n := g.rot.isLt
    omega⟩, g.refl⟩

/-- First inhomogeneous coboundary `d^1 : C^1(G; Z/2) -> C^2(G; Z/2)`. -/
def d1 {G : Type} (mul : G → G → G) (b : G → ZMod 2) (g₁ g₂ : G) : ZMod 2 :=
  b g₂ - b (mul g₁ g₂) + b g₁

/-- Second inhomogeneous coboundary `d^2 : C^2(G; Z/2) -> C^3(G; Z/2)`. -/
def d2 {G : Type} (mul : G → G → G) (η : G → G → ZMod 2) (g₁ g₂ g₃ : G) : ZMod 2 :=
  η g₂ g₃ - η (mul g₁ g₂) g₃ + η g₁ (mul g₂ g₃) - η g₁ g₂

/-- Third inhomogeneous coboundary `d^3 : C^3(G; Z/2) -> C^4(G; Z/2)`. -/
def d3 {G : Type} (mul : G → G → G) (φ : G → G → G → ZMod 2) (g₁ g₂ g₃ g₄ : G) : ZMod 2 :=
  φ g₂ g₃ g₄ - φ (mul g₁ g₂) g₃ g₄ + φ g₁ (mul g₂ g₃) g₄ - φ g₁ g₂ (mul g₃ g₄) + φ g₁ g₂ g₃

/-- Predicate for 1-cocycles (homomorphisms into `Z/2`). -/
def IsCocycle1 {G : Type} (mul : G → G → G) (f : G → ZMod 2) : Prop :=
  ∀ g₁ g₂, d1 mul f g₁ g₂ = 0

/-- Predicate for 2-cocycles with trivial `Z/2` coefficients. -/
def IsCocycle2 {G : Type} (mul : G → G → G) (c : G → G → ZMod 2) : Prop :=
  ∀ g₁ g₂ g₃, d2 mul c g₁ g₂ g₃ = 0

/-- Predicate for 3-cocycles with trivial `Z/2` coefficients. -/
def IsCocycle3 {G : Type} (mul : G → G → G) (φ : G → G → G → ZMod 2) : Prop :=
  ∀ g₁ g₂ g₃ g₄, d3 mul φ g₁ g₂ g₃ g₄ = 0

/-- Cohomologous relation in `H^2(G; Z/2)`. -/
def Cohom2 {G : Type} (mul : G → G → G) (c₁ c₂ : G → G → ZMod 2) : Prop :=
  ∃ b : G → ZMod 2, ∀ g₁ g₂, c₁ g₁ g₂ - c₂ g₁ g₂ = d1 mul b g₁ g₂

/-- Cohomologous relation in `H^3(G; Z/2)`. -/
def Cohom3 {G : Type} (mul : G → G → G) (φ₁ φ₂ : G → G → G → ZMod 2) : Prop :=
  ∃ η : G → G → ZMod 2, ∀ g₁ g₂ g₃, φ₁ g₁ g₂ g₃ - φ₂ g₁ g₂ g₃ = d2 mul η g₁ g₂ g₃

/-- Cup product `C^1 x C^1 -> C^2`. -/
def cup11 {G : Type} (f₁ f₂ : G → ZMod 2) (g₁ g₂ : G) : ZMod 2 :=
  f₁ g₁ * f₂ g₂

/-- Cup product `C^2 x C^1 -> C^3`. -/
def cup21 {G : Type} (c : G → G → ZMod 2) (f : G → ZMod 2) (g₁ g₂ g₃ : G) : ZMod 2 :=
  c g₁ g₂ * f g₃

/-- Cup product `C^1 x C^2 -> C^3`. -/
def cup12 {G : Type} (f : G → ZMod 2) (c : G → G → ZMod 2) (g₁ g₂ g₃ : G) : ZMod 2 :=
  f g₁ * c g₂ g₃

/-- Integer coboundary of the canonical `{0, 1}`-lift of a `Z/2` 2-cochain. -/
def d2Int {G : Type} (mul : G → G → G) (c : G → G → ZMod 2) (g₁ g₂ g₃ : G) : ℤ :=
  ((c g₂ g₃).val : ℤ) - ((c (mul g₁ g₂) g₃).val : ℤ) +
    ((c g₁ (mul g₂ g₃)).val : ℤ) - ((c g₁ g₂).val : ℤ)

/-- First Steenrod square `Sq^1 : Z^2(G; Z/2) -> Z^3(G; Z/2)` via the mod-2 Bockstein. -/
def sq1 {G : Type} (mul : G → G → G) (c : G → G → ZMod 2) (g₁ g₂ g₃ : G) : ZMod 2 :=
  ((d2Int mul c g₁ g₂ g₃ / 2 : ℤ) : ZMod 2)

/-- The generator `x ∈ H^1(D_{2n}; Z/2)` dual to the rotation `r`. -/
def xClass {n : ℕ} (g : Dihedral n) : ZMod 2 :=
  (g.rot.val : ZMod 2)

/-- The generator `y ∈ H^1(D_{2n}; Z/2)` dual to the reflection `s` (equals `w_1(rho) = det(rho)`). -/
def yClass {n : ℕ} (g : Dihedral n) : ZMod 2 :=
  if g.refl then 1 else 0

/-- The second Stiefel-Whitney class `w = w_2(rho) ∈ H^2(D_{2n}; Z/2)` of the standard
representation `rho : D_{2n} -> O(2)`, given by the factor set of the Pin^+(2) double cover. -/
def wClass {n : ℕ} (g₁ g₂ : Dihedral n) : ZMod 2 :=
  if g₁.refl then
    if g₁.rot.val < g₂.rot.val then 1 else 0
  else
    if n ≤ g₁.rot.val + g₂.rot.val then 1 else 0

theorem main :
    ∀ (n : ℕ) (hn : 0 < n), 4 ∣ n →
    (∀ g₁ g₂ g₃ : Dihedral n, mulD (mulD g₁ g₂) g₃ = mulD g₁ (mulD g₂ g₃)) ∧
    (∀ g : Dihedral n, mulD (oneD hn) g = g ∧ mulD g (oneD hn) = g ∧
      mulD (invD g) g = oneD hn ∧ mulD g (invD g) = oneD hn) ∧
    (powD hn (genR hn) n = oneD hn ∧
      mulD (genS hn) (genS hn) = oneD hn ∧
      mulD (mulD (genR hn) (genS hn)) (genR hn) = genS hn) ∧
    (∀ g₁ g₂ : Dihedral (2 * n), projD hn (mulD g₁ g₂) = mulD (projD hn g₁) (projD hn g₂)) ∧
    (∀ a : ZMod 2, ∀ g : Dihedral (2 * n),
      mulD (inclD hn a) g = mulD g (inclD hn a) ∧ projD hn (inclD hn a) = oneD hn) ∧
    (∀ g : Dihedral n, projD hn (secD g) = g) ∧
    (∀ g₁ g₂ : Dihedral n,
      mulD (secD g₁) (secD g₂) = mulD (inclD hn (wClass g₁ g₂)) (secD (mulD g₁ g₂))) ∧
    (IsCocycle1 (@mulD n) xClass ∧ xClass (genR hn) = 1 ∧ xClass (genS hn) = 0) ∧
    (IsCocycle1 (@mulD n) yClass ∧ yClass (genR hn) = 0 ∧ yClass (genS hn) = 1) ∧
    (IsCocycle2 (@mulD n) wClass ∧ IsCocycle3 (@mulD n) (sq1 (@mulD n) wClass)) ∧
    (∀ g₁ g₂ g₃ : Dihedral n, 2 ∣ d2Int (@mulD n) wClass g₁ g₂ g₃) ∧
    Cohom2 (@mulD n) (fun g₁ g₂ => cup11 xClass yClass g₁ g₂ + cup11 xClass xClass g₁ g₂)
      (fun _ _ => 0) ∧
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup21 wClass yClass) ∧
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup12 yClass wClass) ∧
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (fun _ _ _ => 0) ∧
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass)
      (fun g₁ g₂ g₃ => cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃) := by
  sorry

end OMA.S_mo_257964

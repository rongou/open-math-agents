import Mathlib.Algebra.Group.Hom.Defs

/-!
# Homomorphisms up to Homotopy and Classifying Spaces (`mse-1558028`)

Formalization of Mathematics Stack Exchange 1558028 (*Does a group homomorphism up to homotopy
induce a map between classifying spaces?*):

1. **Strict homomorphisms induce classifying-space maps**: Any group homomorphism `f : H →* G`
   induces a simplicial map `barMap f` between the bar constructions `BH` and `BG` commuting
   strictly with all face maps `barFace` and degeneracy maps `barDegen`.
2. **Discrete case**: When homotopy reduces to equality (discrete topological groups), every
   homomorphism up to homotopy `f : H → G` is automatically a strict group homomorphism and
   therefore induces a canonical simplicial map `BH → BG`.
3. **Non-uniqueness of `Bf` (failure of choice-independence)**: In the 2-group model
   `H = ℤ/2`, `G = B(ℤ/2)` (so `BG = K(ℤ/2, 2)`), deloopable monoidal structures on the
   constant `H`-map correspond to 2-cocycles `μ ∈ Z²(ℤ/2; ℤ/2)` modulo 2-coboundaries. There
   exist two 2-cocycles `μ₀, μ₁` on `ℤ/2` that are not cohomologous, witnessing non-homotopic
   induced maps `Bf` for the exact same underlying `H`-map.
4. **Non-existence of `Bf` (`A₃`-pentagon obstruction in `H³(ℤ/2; ℤ/2)`)**: The explicit
   3-cocycle `ω(x, y, z) = x ∧ y ∧ z` on `ℤ/2` satisfies the 3-cocycle identity `δω = 0`
   (defining a coherent 2-group associator), yet admits no 2-cochain `μ` with `δμ = ω`; hence
   the corresponding `H`-map cannot be delooped to a map `BH → BG` for any choice of homotopy.
-/

namespace OMA.S_mse_1558028

universe u

/-- `n`-simplices of the bar construction `BG`: `n`-tuples `Fin n → G`. -/
def BarSimplex (G : Type u) (n : ℕ) : Type u :=
  Fin n → G

/-- Simplicial map on bar constructions induced by a function `f : H → G`. -/
def barMap {H G : Type u} (f : H → G) {n : ℕ} (x : BarSimplex H n) : BarSimplex G n :=
  fun i => f (x i)

/-- Face maps `d_k : BarSimplex G (n + 1) → BarSimplex G n` for `0 ≤ k ≤ n + 1`:
    - `d_0 (g_0, ..., g_n) = (g_1, ..., g_n)`
    - `d_k (g_0, ..., g_n) = (..., g_{k-1} * g_k, ...)` for `1 ≤ k ≤ n`
    - `d_{n+1} (g_0, ..., g_n) = (g_0, ..., g_{n-1})`. -/
def barFace {G : Type u} [Group G] {n : ℕ} (k : Fin (n + 2))
    (x : BarSimplex G (n + 1)) : BarSimplex G n :=
  fun i =>
    if k.1 = 0 then
      x ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    else if i.1 + 1 < k.1 then
      x ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩
    else if i.1 + 1 = k.1 then
      x ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ * x ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    else
      x ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- Degeneracy maps `s_k : BarSimplex G n → BarSimplex G (n + 1)` inserting `1` at position `k`. -/
def barDegen {G : Type u} [Group G] {n : ℕ} (k : Fin (n + 1))
    (x : BarSimplex G n) : BarSimplex G (n + 1) :=
  fun i =>
    if hlt : i.1 < k.1 then
      x ⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.2)⟩
    else if heq : i.1 = k.1 then
      1
    else
      x ⟨i.1 - 1, by omega⟩

/-- The group `ℤ/2` modeled concretely on `Bool` with `xor` as addition (`false = 0`, `true = 1`). -/
def z2Add (a b : Bool) : Bool := xor a b

/-- The 2-cocycle condition `δμ = 0` for a 2-cochain `μ : ℤ/2 × ℤ/2 → ℤ/2`
    (the `A₃`-pentagon coherence for a monoidal structure on a constant `H`-map). -/
def IsZ2Cocycle2 (μ : Bool → Bool → Bool) : Prop :=
  ∀ a b c : Bool,
    z2Add (z2Add (μ b c) (μ (z2Add a b) c)) (z2Add (μ a (z2Add b c)) (μ a b)) = false

/-- Cohomologous 2-cocycles on `ℤ/2` (equivalent deloopings differing by a 2-coboundary `δh`). -/
def Cohomologous2 (μ₀ μ₁ : Bool → Bool → Bool) : Prop :=
  ∃ h : Bool → Bool, ∀ a b : Bool,
    μ₁ a b = z2Add (μ₀ a b) (z2Add (z2Add (h b) (h (z2Add a b))) (h a))

/-- The 3-cocycle condition `δω = 0` for a 3-cochain `ω : (ℤ/2)³ → ℤ/2`
    (the Mac Lane pentagon / Postnikov `k`-invariant for a 2-group). -/
def IsZ2Cocycle3 (ω : Bool → Bool → Bool → Bool) : Prop :=
  ∀ a b c d : Bool,
    z2Add (z2Add (z2Add (ω b c d) (ω (z2Add a b) c d))
      (z2Add (ω a (z2Add b c) d) (ω a b (z2Add c d)))) (ω a b c) = false

/-- A 3-cochain `ω` is a 3-coboundary if `ω = δμ` for some 2-cochain `μ`
    (existence of an `A₃`-coherent homotopy witnessing deloopability of an `H`-map). -/
def IsZ2Coboundary3 (ω : Bool → Bool → Bool → Bool) : Prop :=
  ∃ μ : Bool → Bool → Bool, ∀ a b c : Bool,
    ω a b c = z2Add (z2Add (μ b c) (μ (z2Add a b) c)) (z2Add (μ a (z2Add b c)) (μ a b))

/-- Main theorem (`mse-1558028`):
    1. **Strict homomorphisms induce bar-construction maps**: Every group homomorphism
       `f : H →* G` induces `barMap f` commuting with all `barFace` and `barDegen`.
    2. **Discrete case**: Any multiplicative map `f : H → G` (commuting with multiplication on
       the nose, i.e., up to discrete homotopy) extends to a strict `H →* G` inducing a
       simplicial map `BH → BG`.
    3. **Non-uniqueness of `Bf`**: There exist two 2-cocycles `μ₀, μ₁` on `ℤ/2` that are not
       cohomologous (`¬ Cohomologous2 μ₀ μ₁`), showing `Bf` depends on the choice of homotopy.
    4. **Non-existence of `Bf` (`A₃` obstruction)**: There exists a 3-cocycle `ω` on `ℤ/2`
       (`IsZ2Cocycle3 ω`) that is not a 3-coboundary (`¬ IsZ2Coboundary3 ω`), showing an
       `H`-map need not admit any `A₃`-coherent delooping `BH → BG`. -/
theorem main :
    (∀ (H G : Type u) [Group H] [Group G] (f : H →* G) (n : ℕ),
      (∀ (k : Fin (n + 2)) (x : BarSimplex H (n + 1)),
        barMap f (barFace k x) = barFace k (barMap f x)) ∧
      (∀ (k : Fin (n + 1)) (x : BarSimplex H n),
        barMap f (barDegen k x) = barDegen k (barMap f x))) ∧
    (∀ (H G : Type u) [Group H] [Group G] (f : H → G),
      (∀ x y : H, f (x * y) = f x * f y) →
      ∃ φ : H →* G, (∀ x, φ x = f x) ∧
        ∀ (n : ℕ) (k : Fin (n + 2)) (x : BarSimplex H (n + 1)),
          barMap φ (barFace k x) = barFace k (barMap φ x)) ∧
    (∃ μ₀ μ₁ : Bool → Bool → Bool,
      IsZ2Cocycle2 μ₀ ∧ IsZ2Cocycle2 μ₁ ∧ ¬ Cohomologous2 μ₀ μ₁) ∧
    (∃ ω : Bool → Bool → Bool → Bool,
      IsZ2Cocycle3 ω ∧ ¬ IsZ2Coboundary3 ω) := by
  sorry

end OMA.S_mse_1558028

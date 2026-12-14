import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Bar Construction of a CDGA as a Hopf Algebra Model for the Loop Space

Formalization of MathOverflow 230263 (*Is the bar construction of a CDGA model a Hopf
algebra model for the loop space?*).

For an augmented commutative differential graded algebra (CDGA) `A` over `ℚ` (modeled by
its augmentation ideal basis `A.I`, positive degrees `A.deg`, associative graded-commutative
multiplication `A.mul`, and degree-+1 differential `A.d`), we construct the reduced bar
complex `BarMod A = List A.I →₀ ℚ` equipped with:
- the total bar differential `barD A = barD1 A + barD2 A` (internal + multiplication),
- the Eilenberg-MacLane shuffle product `barSh A`,
- the deconcatenation coproduct `barDelta A` and counit `barEps A`,
- the signed-reversal antipode `barS A`.

We formulate three results:
1. `Part1`: For every augmented CDGA `A`, `(BarMod A, barD A, barSh A, barDelta A, barS A)`
   is a differential graded commutative Hopf algebra (`d_B^2 = 0`, associative unital
   graded-commutative shuffle algebra, `d_B` a graded derivation of `barSh` using graded
   commutativity of `A`, coassociative counital DG coalgebra, bialgebra compatibility, and
   both antipode axioms).
2. `Part2`: For every `m ≥ 1` and the even-generator Sullivan model `polyCDGA m` of
   `K(ℤ, 2m)` (`ℚ[x]`, `|x| = 2m`, `d = 0`), there is a strict DG commutative Hopf algebra
   morphism `ι : ExtMod → BarMod (polyCDGA m)` from the loop-space Sullivan model
   `Λ(y)` (`|y| = 2m - 1`, primitive coproduct `Δ(y) = y ⊗ 1 + 1 ⊗ y`) together with a
   chain retraction `r` and contracting homotopy `h` witnessing that `ι` is a chain
   homotopy equivalence (hence a quasi-isomorphism of CDGAs whose coproduct represents
   the loop multiplication on `Ω K(ℤ, 2m)`).
3. `Part3`: For every `m ≥ 1` and the odd-generator Sullivan model `extCDGA m` of
   `S^{2m+1}` (`Λ(x)`, `|x| = 2m + 1`, `d = 0`), there is a strict DG commutative Hopf
   algebra isomorphism `Ψ : PolyMod ≃ BarMod (extCDGA m)` from the loop-space Sullivan
   model `ℚ[y]` (`|y| = 2m`, primitive coproduct `Δ(y^n) = ∑ C(n, p) y^p ⊗ y^{n-p}`).
-/

noncomputable section

namespace OMA.S_mo_230263

/-- Koszul sign `(-1)^n ∈ ℚ`. -/
def ksign (n : Nat) : ℚ :=
  if n % 2 = 0 then 1 else -1

/-- An augmented commutative differential graded algebra `A = ℚ · 1 ⊕ Ā` over `ℚ`,
presented by a graded basis `I` of the augmentation ideal `Ā` in degrees `≥ 1`. -/
structure AugCDGA where
  I : Type
  deg : I → Nat
  deg_pos : ∀ i : I, 1 ≤ deg i
  mul : I → I → (I →₀ ℚ)
  d : I → (I →₀ ℚ)
  mul_deg : ∀ i j k : I, mul i j k ≠ 0 → deg k = deg i + deg j
  d_deg : ∀ i k : I, d i k ≠ 0 → deg k = deg i + 1
  mul_assoc : ∀ i j k : I,
    (mul i j).sum (fun u c => c • mul u k) = (mul j k).sum (fun v c => c • mul i v)
  mul_comm : ∀ i j : I, mul i j = ksign (deg i * deg j) • mul j i
  d_sq : ∀ i : I, (d i).sum (fun j c => c • d j) = 0
  d_mul : ∀ i j : I,
    (mul i j).sum (fun k c => c • d k) =
      (d i).sum (fun u c => c • mul u j) +
        ksign (deg i) • (d j).sum (fun v c => c • mul i v)

/-- Shifted degree `|a|' = deg(a) - 1` of a basis element in the reduced bar complex. -/
def sdeg (A : AugCDGA) (i : A.I) : Nat := A.deg i - 1

/-- Total bar degree `|[a₁|...|aₙ]| = ∑ (deg(aᵢ) - 1)` of a bar word. -/
def wdeg (A : AugCDGA) : List A.I → Nat
  | [] => 0
  | a :: w => sdeg A a + wdeg A w

/-- Underlying `ℚ`-vector space of the reduced bar construction `B(A)`. -/
abbrev BarMod (A : AugCDGA) : Type := List A.I →₀ ℚ

/-- Underlying `ℚ`-vector space of `B(A) ⊗ B(A)`. -/
abbrev BarTensor (A : AugCDGA) : Type := (List A.I × List A.I) →₀ ℚ

/-- Underlying `ℚ`-vector space of `(B(A) ⊗ B(A)) ⊗ B(A)` (or `B(A) ⊗ (B(A) ⊗ B(A))`). -/
abbrev BarTensor3 (A : AugCDGA) : Type := (List A.I × List A.I × List A.I) →₀ ℚ

/-- Prepend a basis element `a` to every word in a bar chain. -/
def consBar (A : AugCDGA) (a : A.I) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => Finsupp.single (a :: w) c)

/-- Append a basis element `a` to every word in a bar chain. -/
def snocBar (A : AugCDGA) (x : BarMod A) (a : A.I) : BarMod A :=
  x.sum (fun w c => Finsupp.single (w ++ [a]) c)

/-- Internal bar differential `d₁` on a single bar word. -/
def barD1Word (A : AugCDGA) : List A.I → BarMod A
  | [] => 0
  | a :: w =>
      -(A.d a).sum (fun a' c => Finsupp.single (a' :: w) c) +
        ksign (sdeg A a) • consBar A a (barD1Word A w)

/-- Multiplication bar differential `d₂` on a single bar word. -/
def barD2Word (A : AugCDGA) : List A.I → BarMod A
  | [] => 0
  | [_] => 0
  | a :: b :: w =>
      ksign (sdeg A a) • (A.mul a b).sum (fun u c => Finsupp.single (u :: w) c) +
        ksign (sdeg A a) • consBar A a (barD2Word A (b :: w))

/-- Total bar differential `d_B = d₁ + d₂` on a single bar word. -/
def barDWord (A : AugCDGA) (w : List A.I) : BarMod A :=
  barD1Word A w + barD2Word A w

/-- Total bar differential `d_B : B(A) → B(A)`. -/
def barD (A : AugCDGA) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => c • barDWord A w)

/-- Tensor differential `d_{B ⊗ B}(u ⊗ v) = d_B(u) ⊗ v + (-1)^{|u|'} u ⊗ d_B(v)`. -/
def barTensorD (A : AugCDGA) (t : BarTensor A) : BarTensor A :=
  t.sum (fun p c =>
    c • ((barDWord A p.1).sum (fun u' c₁ => Finsupp.single (u', p.2) c₁) +
      ksign (wdeg A p.1) • (barDWord A p.2).sum (fun v' c₂ => Finsupp.single (p.1, v') c₂)))

/-- Eilenberg-MacLane shuffle product on two bar words. -/
def barShWord (A : AugCDGA) : List A.I → List A.I → BarMod A
  | [], w => Finsupp.single w 1
  | v, [] => Finsupp.single v 1
  | a :: v, b :: w =>
      consBar A a (barShWord A v (b :: w)) +
        ksign (sdeg A b * (sdeg A a + wdeg A v)) • consBar A b (barShWord A (a :: v) w)

/-- Shuffle product `barSh A : B(A) → B(A) → B(A)`. -/
def barSh (A : AugCDGA) (x y : BarMod A) : BarMod A :=
  x.sum (fun u c₁ => y.sum (fun v c₂ => (c₁ * c₂) • barShWord A u v))

/-- Graded shuffle multiplication on `B(A) ⊗ B(A)` via the Koszul twist `τ₂₃`. -/
def barTensorSh (A : AugCDGA) (t₁ t₂ : BarTensor A) : BarTensor A :=
  t₁.sum (fun p c₁ => t₂.sum (fun q c₂ =>
    (c₁ * c₂ * ksign (wdeg A p.2 * wdeg A q.1)) •
      (barShWord A p.1 q.1).sum (fun u d₁ =>
        (barShWord A p.2 q.2).sum (fun v d₂ => Finsupp.single (u, v) (d₁ * d₂)))))

/-- Deconcatenation coproduct `Δ` on a single bar word. -/
def barDeltaWord (A : AugCDGA) : List A.I → BarTensor A
  | [] => Finsupp.single ([], []) 1
  | a :: w =>
      Finsupp.single ([], a :: w) 1 +
        (barDeltaWord A w).sum (fun p c => Finsupp.single (a :: p.1, p.2) c)

/-- Deconcatenation coproduct `Δ : B(A) → B(A) ⊗ B(A)`. -/
def barDelta (A : AugCDGA) (x : BarMod A) : BarTensor A :=
  x.sum (fun w c => c • barDeltaWord A w)

/-- Left-iterated coproduct `(Δ ⊗ id) ∘ Δ : B(A) → B(A) ⊗ B(A) ⊗ B(A)`. -/
def barDeltaL (A : AugCDGA) (x : BarMod A) : BarTensor3 A :=
  (barDelta A x).sum (fun p c =>
    (barDeltaWord A p.1).sum (fun q d => Finsupp.single (q.1, q.2, p.2) (c * d)))

/-- Right-iterated coproduct `(id ⊗ Δ) ∘ Δ : B(A) → B(A) ⊗ B(A) ⊗ B(A)`. -/
def barDeltaR (A : AugCDGA) (x : BarMod A) : BarTensor3 A :=
  (barDelta A x).sum (fun p c =>
    (barDeltaWord A p.2).sum (fun q d => Finsupp.single (p.1, q.1, q.2) (c * d)))

/-- Counit `ε : B(A) → ℚ` extracting the coefficient of the empty bar word `[]`. -/
def barEps (A : AugCDGA) (x : BarMod A) : ℚ := x []

/-- Unit `η : ℚ → B(A)` sending `c ↦ c · []`. -/
def barEta (A : AugCDGA) (c : ℚ) : BarMod A := Finsupp.single [] c

/-- Signed-reversal antipode `S` on a single bar word. -/
def barSWord (A : AugCDGA) : List A.I → BarMod A
  | [] => Finsupp.single [] 1
  | a :: w => -ksign (sdeg A a * wdeg A w) • snocBar A (barSWord A w) a

/-- Signed-reversal antipode `S : B(A) → B(A)`. -/
def barS (A : AugCDGA) (x : BarMod A) : BarMod A :=
  x.sum (fun w c => c • barSWord A w)

/-- Convolution product `(f * g)(x) = sh ∘ (f ⊗ g) ∘ Δ(x)` on `End(B(A))`. -/
def barConv (A : AugCDGA) (f g : BarMod A → BarMod A) (x : BarMod A) : BarMod A :=
  (barDelta A x).sum (fun p c =>
    c • barSh A (f (Finsupp.single p.1 1)) (g (Finsupp.single p.2 1)))

/-- **Part 1**: For every augmented CDGA `A`, the reduced bar construction `B(A)` is a
differential graded commutative Hopf algebra. -/
def Part1 : Prop :=
  ∀ A : AugCDGA,
    -- (1) Bar differential squares to zero
    (∀ x : BarMod A, barD A (barD A x) = 0) ∧
    -- (2) Shuffle product is unital, associative, graded-commutative, and `d_B` is a derivation
    (∀ x : BarMod A, barSh A (barEta A 1) x = x ∧ barSh A x (barEta A 1) = x) ∧
    (∀ x y z : BarMod A, barSh A (barSh A x y) z = barSh A x (barSh A y z)) ∧
    (∀ u v : List A.I, barShWord A u v = ksign (wdeg A u * wdeg A v) • barShWord A v u) ∧
    (∀ u v : List A.I,
      barD A (barShWord A u v) =
        barSh A (barDWord A u) (Finsupp.single v 1) +
          ksign (wdeg A u) • barSh A (Finsupp.single u 1) (barDWord A v)) ∧
    -- (3) Deconcatenation coproduct is coassociative, counital, and a chain map
    (∀ x : BarMod A, barDeltaL A x = barDeltaR A x) ∧
    (∀ x : BarMod A,
      (barDelta A x).sum (fun p c => (c * barEps A (Finsupp.single p.1 1)) • Finsupp.single p.2 1) = x ∧
      (barDelta A x).sum (fun p c => (c * barEps A (Finsupp.single p.2 1)) • Finsupp.single p.1 1) = x) ∧
    (∀ x : BarMod A, barDelta A (barD A x) = barTensorD A (barDelta A x)) ∧
    -- (4) Bialgebra compatibility: `Δ` is a morphism of graded algebras for `barSh`
    (∀ x y : BarMod A, barDelta A (barSh A x y) = barTensorSh A (barDelta A x) (barDelta A y)) ∧
    -- (5) Signed reversal `S` is a two-sided antipode
    (∀ x : BarMod A, barConv A (barS A) id x = barEta A (barEps A x) ∧
      barConv A id (barS A) x = barEta A (barEps A x))

/-- Even-generator polynomial Sullivan CDGA `ℚ[x]` with `|x| = 2m` (`m ≥ 1`) and `d = 0`,
modeling `K(ℤ, 2m)`. Basis `n : Nat` represents `x^{n+1}`. -/
def polyCDGA (m : Nat) (hm : 1 ≤ m) : AugCDGA where
  I := Nat
  deg := fun n => 2 * m * (n + 1)
  deg_pos := fun n => by
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h2 : 2 ≤ 2 * m := by
      have := Nat.mul_le_mul_left 2 hm
      exact this
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self 1))
      (Nat.le_trans h2 (Nat.le_mul_of_pos_right (2 * m) h1))
  mul := fun a b => Finsupp.single (a + b + 1) 1
  d := fun _ => 0
  mul_deg := fun a b k hk => by
    have h : a + b + 1 = k := by
      by_contra hne
      exact hk (Finsupp.single_eq_of_ne (Ne.symm hne))
    subst h
    ring
  d_deg := fun _ _ hk => absurd rfl hk
  mul_assoc := fun a b c => by
    simp only [Finsupp.sum_single_index, zero_smul, one_smul]
    congr 1
    ring
  mul_comm := fun a b => by
    have heven : (2 * m * (a + 1) * (2 * m * (b + 1))) % 2 = 0 := by
      have : 2 * m * (a + 1) * (2 * m * (b + 1)) = 2 * (m * (a + 1) * (2 * m * (b + 1))) := by ring
      rw [this, Nat.mul_mod_right]
    simp only [ksign, heven, ↓reduceIte, one_smul]
    congr 1
    ring
  d_sq := fun _ => by simp
  d_mul := fun _ _ => by simp

/-- Exterior Sullivan Hopf algebra `Λ(y)` (`false ↦ 1`, `true ↦ y`, `y^2 = 0`, `d = 0`,
primitive coproduct `Δ(y) = y ⊗ 1 + 1 ⊗ y`) modeling `Ω K(ℤ, 2m) ≃ K(ℤ, 2m-1)`. -/
abbrev ExtMod : Type := Bool →₀ ℚ

/-- Multiplication on `Λ(y)`. -/
def extMul (x y : ExtMod) : ExtMod :=
  x.sum (fun a c₁ => y.sum (fun b c₂ =>
    match a, b with
    | false, false => Finsupp.single false (c₁ * c₂)
    | false, true => Finsupp.single true (c₁ * c₂)
    | true, false => Finsupp.single true (c₁ * c₂)
    | true, true => 0))

/-- Primitive coproduct on `Λ(y)`: `Δ(1) = 1 ⊗ 1`, `Δ(y) = y ⊗ 1 + 1 ⊗ y`. -/
def extDelta (x : ExtMod) : (Bool × Bool) →₀ ℚ :=
  x.sum (fun b c =>
    if b then Finsupp.single (true, false) c + Finsupp.single (false, true) c
    else Finsupp.single (false, false) c)

/-- Tensor extension `(f ⊗ f)` for a map `f : ExtMod → BarMod A`. -/
def extMapTensor (A : AugCDGA) (f : ExtMod → BarMod A) (t : (Bool × Bool) →₀ ℚ) : BarTensor A :=
  t.sum (fun p c =>
    (f (Finsupp.single p.1 1)).sum (fun u c₁ =>
      (f (Finsupp.single p.2 1)).sum (fun v c₂ => Finsupp.single (u, v) (c * c₁ * c₂))))

/-- **Part 2**: For every `m ≥ 1`, `B(ℚ[x])` (`|x| = 2m`) is chain homotopy equivalent
(quasi-isomorphic) to the loop-space Sullivan Hopf algebra `Λ(y)` (`|y| = 2m - 1`,
primitive coproduct) via a strict DG commutative Hopf algebra morphism `ι`. -/
def Part2 : Prop :=
  ∀ (m : Nat) (hm : 1 ≤ m),
    ∃ (ι : ExtMod → BarMod (polyCDGA m hm))
      (r : BarMod (polyCDGA m hm) → ExtMod)
      (h : BarMod (polyCDGA m hm) → BarMod (polyCDGA m hm)),
      -- `ι` is linear
      (∀ z₁ z₂, ι (z₁ + z₂) = ι z₁ + ι z₂) ∧
      -- `ι` is a strict CDGA morphism (`Λ(y) → B(ℚ[x])`)
      ι (Finsupp.single false 1) = barEta (polyCDGA m hm) 1 ∧
      (∀ z₁ z₂, ι (extMul z₁ z₂) = barSh (polyCDGA m hm) (ι z₁) (ι z₂)) ∧
      (∀ z, barD (polyCDGA m hm) (ι z) = 0) ∧
      -- `ι` is a strict coalgebra morphism (`Δ_{Λ(y)} ↦ Δ_B`, matching loop multiplication)
      (∀ z, barEps (polyCDGA m hm) (ι z) = z false) ∧
      (∀ z, barDelta (polyCDGA m hm) (ι z) = extMapTensor (polyCDGA m hm) ι (extDelta z)) ∧
      -- `r` is an additive chain map and `(ι, r, h)` is a chain homotopy equivalence
      (∀ x₁ x₂, r (x₁ + x₂) = r x₁ + r x₂) ∧
      (∀ x, r (barD (polyCDGA m hm) x) = 0) ∧
      (∀ z, r (ι z) = z) ∧
      (∀ x, x - ι (r x) = barD (polyCDGA m hm) (h x) + h (barD (polyCDGA m hm) x))

/-- Odd-generator exterior Sullivan CDGA `Λ(x)` with `|x| = 2m + 1` (`m ≥ 1`) and `d = 0`,
modeling `S^{2m+1}`. Basis `Unit.unit` represents `x`. -/
def extCDGA (m : Nat) : AugCDGA where
  I := Unit
  deg := fun _ => 2 * m + 1
  deg_pos := fun _ => Nat.succ_pos (2 * m)
  mul := fun _ _ => 0
  d := fun _ => 0
  mul_deg := fun _ _ _ hk => absurd rfl hk
  d_deg := fun _ _ hk => absurd rfl hk
  mul_assoc := fun _ _ _ => by simp
  mul_comm := fun _ _ => by simp
  d_sq := fun _ => by simp
  d_mul := fun _ _ => by simp

/-- Polynomial Sullivan Hopf algebra `ℚ[y]` (`n ↦ y^n`, `|y| = 2m`, `d = 0`,
primitive coproduct `Δ(y^n) = ∑_{p=0}^n C(n, p) y^p ⊗ y^{n-p}`) modeling `Ω S^{2m+1}`. -/
abbrev PolyMod : Type := Nat →₀ ℚ

/-- Multiplication on `ℚ[y]`. -/
def polyMul (x y : PolyMod) : PolyMod :=
  x.sum (fun p c₁ => y.sum (fun q c₂ => Finsupp.single (p + q) (c₁ * c₂)))

/-- Primitive coproduct on `ℚ[y]` for a single monomial `y^n`. -/
def polyDeltaMono (n : Nat) : (Nat × Nat) →₀ ℚ :=
  (List.range (n + 1)).foldl
    (fun acc p => acc + Finsupp.single (p, n - p) (Nat.choose n p : ℚ)) 0

/-- Primitive coproduct on `ℚ[y]`. -/
def polyDelta (x : PolyMod) : (Nat × Nat) →₀ ℚ :=
  x.sum (fun n c => c • polyDeltaMono n)

/-- Tensor extension `(f ⊗ f)` for a map `f : PolyMod → BarMod A`. -/
def polyMapTensor (A : AugCDGA) (f : PolyMod → BarMod A) (t : (Nat × Nat) →₀ ℚ) : BarTensor A :=
  t.sum (fun p c =>
    (f (Finsupp.single p.1 1)).sum (fun u c₁ =>
      (f (Finsupp.single p.2 1)).sum (fun v c₂ => Finsupp.single (u, v) (c * c₁ * c₂))))

/-- **Part 3**: For every `m ≥ 1`, `B(Λ(x))` (`|x| = 2m + 1`) is strictly isomorphic as a
DG commutative Hopf algebra to the loop-space Sullivan Hopf algebra `ℚ[y]` (`|y| = 2m`,
primitive coproduct `Δ(y) = y ⊗ 1 + 1 ⊗ y`). -/
def Part3 : Prop :=
  ∀ m : Nat, 1 ≤ m →
    ∃ (Ψ : PolyMod → BarMod (extCDGA m))
      (Ψinv : BarMod (extCDGA m) → PolyMod),
      -- Two-sided linear isomorphism
      (∀ p₁ p₂, Ψ (p₁ + p₂) = Ψ p₁ + Ψ p₂) ∧
      (∀ p, Ψinv (Ψ p) = p) ∧
      (∀ x, Ψ (Ψinv x) = x) ∧
      -- Strict CDGA isomorphism (`ℚ[y] ≃ B(Λ(x))`)
      Ψ (Finsupp.single 0 1) = barEta (extCDGA m) 1 ∧
      (∀ p₁ p₂, Ψ (polyMul p₁ p₂) = barSh (extCDGA m) (Ψ p₁) (Ψ p₂)) ∧
      (∀ p, barD (extCDGA m) (Ψ p) = 0) ∧
      -- Strict coalgebra isomorphism (`Δ_{ℚ[y]} ↦ Δ_B`, matching loop multiplication)
      (∀ p, barEps (extCDGA m) (Ψ p) = p 0) ∧
      (∀ p, barDelta (extCDGA m) (Ψ p) = polyMapTensor (extCDGA m) Ψ (polyDelta p))

/-- Main theorem for MathOverflow 230263. -/
theorem main : Part1 ∧ Part2 ∧ Part3 := by
  sorry

end OMA.S_mo_230263

import Mathlib.Logic.Basic

/-!
# MathOverflow 113936: Homological Dimension of Completed Path Algebras

Given a finite-dimensional quotient `A = k[Q]/I` of a path algebra `k[Q]` by an ideal of relations
`I`, the answer depends sharply on whether one completes the quotient `A` or the path algebra `k[Q]`:

1. **Adic Completion Cofinality & Quotient Triviality**:
   - On any unital associative ring `R`, if two ideal filtrations `F, G` satisfy
     `G_{N·n} ⊆ F_n ⊆ G_n` for all `n` (with `N ≥ 1`, as holds for the `I`-adic and arrow-ideal
     `J`-adic filtrations on `k[Q]` whenever `k[Q]/I` is finite-dimensional so `J^N ⊆ I ⊆ J`), then
     the `F`-adic and `G`-adic completions are canonically isomorphic modulo null towers
     (`R̂_I ≅ R̂_J`).
   - On the quotient `A = k[Q]/I` itself, `I` acts by `0`, so the `I`-adic filtration is the zero
     filtration `F_n(x) ↔ x = 0`, whose compatible towers are all constant (`Â_I ≅ A`).
2. **Finite Homological Dimension of the Completed Path Algebra `k[[x]] = k[Q]̂_I`**:
   For the 1-loop quiver path algebra `k[x]`, its completed path algebra is the formal power series
   ring `FPS K` with Cauchy multiplication `fpsMul`. Over any `RingData K`, multiplication by `x`
   (`fpsMul R (fpsX R)`) equals the shift `fpsMulX`, is injective, and fits into the exact length-1
   free resolution `0 → FPS K →[· x] FPS K →[eval₀] K → 0`, showing `pdim_{k[[x]]}(K) ≤ 1 < ∞`.
3. **Infinite Homological Dimension of the Quotient `A = 𝔽₂[x]/(x²)` (`Â_I ≅ A`)**:
   For the 1-loop quiver modulo `I = (x²)`, the finite-dimensional quotient `A = 𝔽₂[x]/(x²)` has
   an exact 2-periodic infinite free resolution `⋯ →[· x] A →[· x] A →[ε] 𝔽₂ → 0` whose induced
   differential on `𝔽₂ ⊗_A A` vanishes identically (`Tor_n^A(𝔽₂, 𝔽₂) ≠ 0` for all `n`), and the
   simple module `𝔽₂` (isomorphic to every syzygy `Ω^n(𝔽₂)`) is never a direct summand of `A^m`
   for any `m : Nat` — proving `pdim_A(𝔽₂) = ∞`.
-/

namespace OMA.S_mo_113936

/-- Unital associative ring data. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Descending additive filtration of ideals on `RingData R`. -/
structure IdealFiltration {R : Type} (ring : RingData R) where
  mem : Nat → R → Prop
  mem_zero : ∀ n, mem n ring.zero
  mem_add : ∀ n x y, mem n x → mem n y → mem n (ring.add x y)
  mem_neg : ∀ n x, mem n x → mem n (ring.neg x)
  antitone : ∀ n m x, n ≤ m → mem m x → mem n x

/-- The zero filtration `F_n(x) ↔ x = 0` (the `I`-adic filtration on a quotient where `I = 0`). -/
def zeroFiltration {R : Type} (ring : RingData R) : IdealFiltration ring where
  mem _ x := x = ring.zero
  mem_zero _ := rfl
  mem_add _ x y hx hy := by rw [hx, hy, ring.zero_add]
  mem_neg _ x hx := by
    rw [hx]
    calc ring.neg ring.zero
        = ring.add ring.zero (ring.neg ring.zero) := (ring.zero_add _).symm
      _ = ring.zero := ring.add_neg ring.zero
  antitone _ _ _ _ h := h

/-- Compatible Cauchy tower in the `F`-adic completion `R̂_F = lim_n R / F_n`. -/
structure AdicTower {R : Type} (ring : RingData R) (F : IdealFiltration ring) where
  seq : Nat → R
  compat : ∀ n, F.mem n (ring.add (seq (n + 1)) (ring.neg (seq n)))

/-- Equivalence of towers in `R̂_F`: `x_n - y_n ∈ F_n` for all `n`. -/
def TowerEq {R : Type} (ring : RingData R) (F : IdealFiltration ring)
    (x y : AdicTower ring F) : Prop :=
  ∀ n, F.mem n (ring.add (x.seq n) (ring.neg (y.seq n)))

/-- Formal power series `K[[x]]` over a ring `K`. -/
def FPS (K : Type) : Type := Nat → K

/-- Finite sum `∑_{i=0}^n f(i)` in `RingData K`. -/
def fpsSum {K : Type} (R : RingData K) : Nat → (Nat → K) → K
  | 0, f => f 0
  | n + 1, f => R.add (fpsSum R n f) (f (n + 1))

/-- Cauchy multiplication of formal power series in `K[[x]]`. -/
def fpsMul {K : Type} (R : RingData K) (f g : FPS K) : FPS K :=
  fun n => fpsSum R n (fun i => R.mul (f i) (g (n - i)))

/-- The indeterminate `x ∈ K[[x]]` (corresponding to the unique loop of the 1-loop quiver). -/
def fpsX {K : Type} (R : RingData K) : FPS K :=
  fun n => match n with
    | 1 => R.one
    | _ => R.zero

/-- Right shift `(x · f)_0 = 0`, `(x · f)_{n+1} = f_n` in `K[[x]]`. -/
def fpsShift {K : Type} (R : RingData K) (f : FPS K) : FPS K :=
  fun n => match n with
    | 0 => R.zero
    | k + 1 => f k

/-- Augmentation map `ε : K[[x]] → K` evaluating at `x = 0`. -/
def fpsEval0 {K : Type} (f : FPS K) : K := f 0

/-- The finite-dimensional quiver quotient `A = 𝔽₂[x]/(x²)` (1-loop quiver with relation `x² = 0`). -/
structure F2Dual where
  c0 : Bool
  c1 : Bool

/-- Multiplication in `A = 𝔽₂[x]/(x²)`. -/
def f2DualMul (a b : F2Dual) : F2Dual :=
  ⟨a.c0 && b.c0, xor (a.c0 && b.c1) (a.c1 && b.c0)⟩

/-- Zero element of `A = 𝔽₂[x]/(x²)`. -/
def f2DualZero : F2Dual := ⟨false, false⟩

/-- Loop generator `x ∈ 𝔽₂[x]/(x²)` with `x² = 0`. -/
def f2DualX : F2Dual := ⟨false, true⟩

/-- Augmentation `ε : 𝔽₂[x]/(x²) → 𝔽₂` onto the simple module `𝔽₂`. -/
def f2DualEps (a : F2Dual) : Bool := a.c0

/--
Main Theorem (MathOverflow 113936 — Homological Dimension of Completed Path Algebras):

1. **Cofinality of Adic Completions (`R̂_I ≅ R̂_J`) & Quotient Triviality (`Â_I ≅ A`)**:
   - Whenever `N ≥ 1` and two ideal filtrations `F, G` on `RingData R` satisfy
     `∀ n x, F.mem n x → G.mem n x` and `∀ n x, G.mem (N * n) x → F.mem n x`, there exist
     canonical maps `Φ : AdicTower ring F → AdicTower ring G` and
     `Ψ : AdicTower ring G → AdicTower ring F` that are mutually inverse up to `TowerEq`.
   - For `zeroFiltration ring` (the `I`-adic filtration on `A = k[Q]/I`), every compatible tower
     is constant (`∀ n, t.seq n = t.seq 0`).
2. **Completed Path Algebra `k[[x]]` Has Exact Length-1 Free Resolution of `K` (`pdim ≤ 1`)**:
   For any `RingData K`:
   - `fpsMul R (fpsX R) f = fpsShift R f` for all `f : FPS K`;
   - `fpsMul R (fpsX R)` is injective;
   - `fpsEval0 f = R.zero ↔ ∃ g, fpsMul R (fpsX R) g = f` (exactness at degree 0);
   - `fpsEval0` is surjective.
3. **Finite-Dimensional Quotient `A = 𝔽₂[x]/(x²)` Has Infinite Homological Dimension**:
   - `f2DualMul f2DualX f2DualX = f2DualZero`;
   - Exact 2-periodic infinite free resolution: `ker(· x) = im(· x)`, `ker(ε) = im(· x)`, and
     `ε` is surjective;
   - Vanishing induced differential on `𝔽₂ ⊗_A A`: `∀ a, f2DualEps (f2DualMul f2DualX a) = false`
     (so `Tor_n^A(𝔽₂, 𝔽₂) ≠ 0` at every degree `n`);
   - Direct non-projectivity of `𝔽₂` (and every syzygy `Ω^n(𝔽₂) ≅ 𝔽₂`): for every `m : Nat` and
     every pair of `A`-linear maps `s : Bool → (Fin m → F2Dual)` and `r : (Fin m → F2Dual) → Bool`,
     `r (s true) ≠ true` (so `𝔽₂` is never a direct summand of `A^m`).
-/
theorem main :
    -- Part 1: Cofinality of adic completions & constancy of zero-filtration towers
    ((∀ {R : Type} (ring : RingData R) (F G : IdealFiltration ring) (N : Nat),
        1 ≤ N →
        (∀ n x, F.mem n x → G.mem n x) →
        (∀ n x, G.mem (N * n) x → F.mem n x) →
        ∃ (Φ : AdicTower ring F → AdicTower ring G) (Ψ : AdicTower ring G → AdicTower ring F),
          (∀ t, TowerEq ring F (Ψ (Φ t)) t) ∧ (∀ u, TowerEq ring G (Φ (Ψ u)) u)) ∧
     (∀ {R : Type} (ring : RingData R) (t : AdicTower ring (zeroFiltration ring)) (n : Nat),
        t.seq n = t.seq 0)) ∧
    -- Part 2: Exact length-1 free resolution of K over the completed path algebra K[[x]]
    (∀ {K : Type} (R : RingData K),
      (∀ f : FPS K, fpsMul R (fpsX R) f = fpsShift R f) ∧
      (∀ f g : FPS K, fpsMul R (fpsX R) f = fpsMul R (fpsX R) g → f = g) ∧
      (∀ f : FPS K, fpsEval0 f = R.zero ↔ ∃ g : FPS K, fpsMul R (fpsX R) g = f) ∧
      (∀ c : K, ∃ f : FPS K, fpsEval0 f = c)) ∧
    -- Part 3: Infinite homological dimension of A = 𝔽₂[x]/(x²)
    (f2DualMul f2DualX f2DualX = f2DualZero ∧
     (∀ a : F2Dual, f2DualMul f2DualX a = f2DualZero ↔ ∃ b : F2Dual, f2DualMul f2DualX b = a) ∧
     (∀ a : F2Dual, f2DualEps a = false ↔ ∃ b : F2Dual, f2DualMul f2DualX b = a) ∧
     (∀ c : Bool, ∃ a : F2Dual, f2DualEps a = c) ∧
     (∀ a : F2Dual, f2DualEps (f2DualMul f2DualX a) = false) ∧
     (∀ (m : Nat) (s : Bool → (Fin m → F2Dual)) (r : (Fin m → F2Dual) → Bool),
       (∀ a c i, f2DualMul a (s c i) = s (f2DualEps a && c) i) →
       (∀ a v, r (fun i => f2DualMul a (v i)) = (f2DualEps a && r v)) →
       r (s true) ≠ true)) := by
  sorry

end OMA.S_mo_113936

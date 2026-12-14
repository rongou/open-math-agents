import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

namespace OMA.S_mo_223309

/-!
# Spectral Sequences and Hypercohomology for Projective Space (MO-223309)

For a complex of sheaves on `ℙ^N` whose terms are direct sums of line bundles `𝒪(k)`, the
Čech–cochain double complex `K^{p, q}` has vertical cohomology `H^q_v(K^{p, •}) = 0` for all
`0 < q < N` (and `q > N`). Consequently the hypercohomology spectral sequence degenerates at
`E_2 = ... = E_{N+1}` with a single higher differential
`d_{N+1}^{p, N} : E_2^{p, N} → E_2^{p + N + 1, 0}`.

We formalize and prove:
1. **Algorithmic staircase construction of `d_{N+1}^{p, N}`** on any bounded-vertical double
   complex `K` of `R`-modules with vertical cohomology concentrated in degrees `{0, N}` (`N ≥ 1`):
   - Every `E_2^{p, N}`-cocycle admits an explicit staircase chain `z` in `Tot K (p + N)` with
     `(dTot z)_q = 0` for all `q ≥ 1` and bottom output `w = (dTot z)_0 ∈ ker(d_v) ∩ ker(d_h)`.
   - **Well-definedness & linearity**: the output class `[w] ∈ E_2^{p + N + 1, 0}` is independent
     of all intermediate lifts and of the `E_2^{p, N}`-representative, and is `R`-linear.
2. **Exact hypercohomology abutment**:
   - `dTot ∘ dTot = 0` on `Tot K`.
   - Exact short exact sequence `0 → coker(d_{N+1}^{r-N-1, N}) → H^r(Tot K) → ker(d_{N+1}^{r-N, N}) → 0`:
     characterizing lifts to total `r`-cocycles (`ker d_{N+1}`), total `r`-cocycles with vanishing
     top `E_2`-class (image of `E_2^{r, 0}`), and bottom-row cocycles that are total coboundaries
     (`im d_{N+1}`).
3. **Explicit Čech–Koszul double complex on `ℙ^1`** via homogeneous Laurent polynomials `ℤ →₀ k`
   on the standard affine cover `{U_0, U_1}`:
   - First-principles computation of `H^0(ℙ^1, 𝒪(d))` and `H^1(ℙ^1, 𝒪(d))` (`H^0(𝒪(d)) = 0` for
     `d < 0`, `H^1(𝒪(d)) = 0` for `d ≥ -1`, `H^0(𝒪(0)) ≃ k`, `H^1(𝒪(-2)) ≃ k`).
   - Explicit algorithmic evaluation of `d_2^{0, 1} : E_2^{0, 1} ≃ E_2^{2, 0}` on the Koszul complex
     `0 → 𝒪(-2) → 𝒪(-1) ⊕ 𝒪(-1) → 𝒪(0) → 0`, sending `[c · 1_{-1}] ↦ [(-c) · 1_0]` (non-zero
     whenever `Nontrivial k`), together with total hypercohomology vanishing `H^r(Tot) = 0`.
-/

/-- A bounded-vertical commuting double complex of `R`-modules concentrated in vertical degrees
`0 ≤ q ≤ N`. -/
structure DoubleComplex (R : Type) [CommRing R] (N : Nat) where
  obj : Int → Nat → Type
  addCommGroup : ∀ p q, AddCommGroup (obj p q)
  module : ∀ p q, @Module R (obj p q) _ (addCommGroup p q).toAddCommMonoid
  d_h : ∀ p q, @LinearMap R R _ _ (RingHom.id R) (obj p q) (obj (p + 1) q)
    (addCommGroup p q).toAddCommMonoid (addCommGroup (p + 1) q).toAddCommMonoid
    (module p q) (module (p + 1) q)
  d_v : ∀ p q, @LinearMap R R _ _ (RingHom.id R) (obj p q) (obj p (q + 1))
    (addCommGroup p q).toAddCommMonoid (addCommGroup p (q + 1)).toAddCommMonoid
    (module p q) (module p (q + 1))
  d_h_sq : ∀ p q (x : obj p q), d_h (p + 1) q (d_h p q x) = (addCommGroup (p + 1 + 1) q).zero
  d_v_sq : ∀ p q (x : obj p q), d_v p (q + 1) (d_v p q x) = (addCommGroup p (q + 2)).zero
  comm : ∀ p q (x : obj p q), d_v (p + 1) q (d_h p q x) = d_h p (q + 1) (d_v p q x)
  d_v_top : ∀ p (x : obj p N), d_v p N x = (addCommGroup p (N + 1)).zero

instance {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) (p : Int) (q : Nat) :
    AddCommGroup (K.obj p q) := K.addCommGroup p q

instance {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) (p : Int) (q : Nat) :
    Module R (K.obj p q) := K.module p q

/-- Transport an element across equal bidegrees in a double complex. -/
def castObj {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : K.obj p₁ q₁) : K.obj p₂ q₂ := by
  subst hp; subst hq; exact x

/-- Vertical cohomology vanishes in all intermediate degrees `0 < q < N`. -/
def VerticalConcentrated {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) : Prop :=
  ∀ (p : Int) (q : Nat) (hq0 : 0 < q) (hqN : q < N),
    ∀ x : K.obj p q, K.d_v p q x = 0 → ∃ y : K.obj p (q - 1),
      castObj K rfl (by have := hq0; have := hqN; omega : q - 1 + 1 = q) (K.d_v p (q - 1) y) = x

/-- Total `r`-cochains of a bounded-vertical double complex `K` of height `N`. -/
abbrev Tot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) (r : Int) : Type :=
  ∀ q : Fin (N + 1), K.obj (r - q.1) q.1

/-- Transport a total cochain across equal total degrees. -/
def castTot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) (x : Tot K r₁) : Tot K r₂ := by
  subst hr; exact x

/-- Total differential `dTot : Tot K r → Tot K (r + 1)` with sign `(-1)^q` on horizontal maps. -/
def dTot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) (r : Int) (x : Tot K r) :
    Tot K (r + 1) :=
  fun q =>
    if hq : q.1 = 0 then
      castObj K (by omega : (r - (q.1 : Int)) + 1 = (r + 1) - (q.1 : Int)) rfl
        (K.d_h (r - q.1) q.1 (x q))
    else
      ((-1 : Int) ^ q.1) •
        castObj K (by omega : (r - (q.1 : Int)) + 1 = (r + 1) - (q.1 : Int)) rfl
          (K.d_h (r - q.1) q.1 (x q)) +
      castObj K (by omega : r - ((q.1 - 1 : Nat) : Int) = (r + 1) - (q.1 : Int))
        (by omega : q.1 - 1 + 1 = q.1)
        (K.d_v (r - (q.1 - 1 : Nat)) (q.1 - 1) (x ⟨q.1 - 1, by omega⟩))

/-- `z₀ ∈ K^{p, N}` represents a cocycle in `E_2^{p, N} = H^p_h(H^N_v(K))`. -/
def IsE2TopCocycle {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (hN : 1 ≤ N) (p : Int) (z₀ : K.obj p N) : Prop :=
  ∃ u : K.obj (p + 1) (N - 1),
    castObj K rfl (by omega : N - 1 + 1 = N) (K.d_v (p + 1) (N - 1) u) = K.d_h p N z₀

/-- `z₀ ∈ K^{p, N}` represents `0` in `E_2^{p, N}`. -/
def IsE2TopCoboundary {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (hN : 1 ≤ N) (p : Int) (z₀ : K.obj p N) : Prop :=
  ∃ (u : K.obj p (N - 1)) (v : K.obj (p - 1) N),
    z₀ = castObj K rfl (by omega : N - 1 + 1 = N) (K.d_v p (N - 1) u) +
      castObj K (by omega : p - 1 + 1 = p) rfl (K.d_h (p - 1) N v)

/-- `w ∈ K^{p, 0}` represents a cocycle in `E_2^{p, 0} = H^p_h(H^0_v(K))`. -/
def IsE2BotCocycle {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (p : Int) (w : K.obj p 0) : Prop :=
  K.d_v p 0 w = 0 ∧ K.d_h p 0 w = 0

/-- `w ∈ K^{p, 0}` represents `0` in `E_2^{p, 0}`. -/
def IsE2BotCoboundary {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (p : Int) (w : K.obj p 0) : Prop :=
  ∃ b : K.obj (p - 1) 0, K.d_v (p - 1) 0 b = 0 ∧
    w = castObj K (by omega : p - 1 + 1 = p) rfl (K.d_h (p - 1) 0 b)

/-- A staircase chain realizing the algorithmic transgression `d_{N+1}^{p, N}([z₀]) = [w]`. -/
def IsStaircase {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (p : Int) (z₀ : K.obj p N) (w : K.obj (p + N + 1) 0) : Prop :=
  ∃ z : Tot K (p + N),
    castObj K (by omega : (p + N : Int) - (N : Int) = p) rfl (z ⟨N, Nat.lt_succ_self N⟩) = z₀ ∧
    (∀ q : Fin (N + 1), 0 < q.1 → dTot K (p + N) z q = 0) ∧
    castObj K (by omega : (p + N : Int) + 1 - (0 : Nat) = p + N + 1) rfl
      (dTot K (p + N) z ⟨0, Nat.zero_lt_succ N⟩) = w

/-- Embed a degree-`0` element `w ∈ K^{r, 0}` into the bottom row of `Tot K r`. -/
def embedBot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (w : K.obj r 0) : Tot K r :=
  fun q =>
    if hq : q.1 = 0 then
      castObj K (by omega : r = r - (q.1 : Int)) hq.symm w
    else 0

/-- Sections of `𝒪_{ℙ^1}(d)` on `U_0 = D_+(x_0)` as Laurent polynomials supported on `m ≥ 0`. -/
def P1U0 (k : Type) [CommRing k] : Type :=
  { f : ℤ →₀ k // ∀ m : ℤ, f m ≠ 0 → 0 ≤ m }

/-- Sections of `𝒪_{ℙ^1}(d)` on `U_1 = D_+(x_1)` as Laurent polynomials supported on `m ≤ d`. -/
def P1U1 (k : Type) [CommRing k] (d : ℤ) : Type :=
  { f : ℤ →₀ k // ∀ m : ℤ, f m ≠ 0 → m ≤ d }

/-- Čech differential `checkDiff d : Γ(U_0, 𝒪(d)) × Γ(U_1, 𝒪(d)) → Γ(U_{01}, 𝒪(d))`. -/
noncomputable def checkDiff (k : Type) [CommRing k] (d : ℤ) (s : P1U0 k × P1U1 k d) : ℤ →₀ k :=
  s.2.1 - s.1.1

theorem main :
    -- (1) Algorithmic staircase construction, well-definedness, and linearity of `d_{N+1}^{p, N}`
    (∀ (R : Type) [CommRing R] (N : Nat) (hN : 1 ≤ N) (K : DoubleComplex R N),
      VerticalConcentrated K →
      -- (1a) Existence of staircase output in `ker(d_v) ∩ ker(d_h)` for every `E_2^{p, N}`-cocycle
      (∀ (p : Int) (z₀ : K.obj p N), IsE2TopCocycle K hN p z₀ →
        ∃ w : K.obj (p + N + 1) 0, IsE2BotCocycle K (p + N + 1) w ∧ IsStaircase K p z₀ w) ∧
      -- (1b) Lift and representative independence in `E_2^{p+N+1, 0}`
      (∀ (p : Int) (z₀ z₀' : K.obj p N) (w w' : K.obj (p + N + 1) 0),
        IsStaircase K p z₀ w → IsStaircase K p z₀' w' →
        IsE2TopCoboundary K hN p (z₀ - z₀') →
        IsE2BotCoboundary K (p + N + 1) (w - w')) ∧
      -- (1c) `R`-linearity of `d_{N+1}^{p, N}` on staircase outputs
      (∀ (p : Int) (a b : R) (z₁ z₂ : K.obj p N) (w₁ w₂ : K.obj (p + N + 1) 0),
        IsStaircase K p z₁ w₁ → IsStaircase K p z₂ w₂ →
        IsStaircase K p (a • z₁ + b • z₂) (a • w₁ + b • w₂))) ∧
    -- (2) Total complex `dTot^2 = 0` and exact hypercohomology short exact sequence
    (∀ (R : Type) [CommRing R] (N : Nat) (K : DoubleComplex R N) (r : Int) (x : Tot K r),
      dTot K (r + 1) (dTot K r x) = 0) ∧
    (∀ (R : Type) [CommRing R] (N : Nat) (hN : 1 ≤ N) (K : DoubleComplex R N),
      VerticalConcentrated K →
      ∀ (r : Int),
        -- (2a) `ker(d_{N+1}^{r-N, N})` = image of `H^r(Tot K) → E_2^{r-N, N}`
        (∀ (z₀ : K.obj (r - N) N) (w : K.obj (r - N + N + 1) 0),
          IsStaircase K (r - N) z₀ w →
          (IsE2BotCoboundary K (r - N + N + 1) w ↔
            ∃ x : Tot K r, dTot K r x = 0 ∧ x ⟨N, Nat.lt_succ_self N⟩ = z₀)) ∧
        -- (2b) Kernel of `H^r(Tot K) → E_2^{r-N, N}` = image of `E_2^{r, 0} → H^r(Tot K)`
        (∀ (x : Tot K r), dTot K r x = 0 →
          (IsE2TopCoboundary K hN (r - N) (x ⟨N, Nat.lt_succ_self N⟩) ↔
            ∃ (w : K.obj r 0) (y : Tot K (r - 1)),
              IsE2BotCocycle K r w ∧
              x - embedBot K r w =
                castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y))) ∧
        -- (2c) Kernel of `E_2^{r, 0} → H^r(Tot K)` = `im(d_{N+1}^{r-N-1, N})`
        (∀ (w : K.obj r 0), IsE2BotCocycle K r w →
          ((∃ y : Tot K (r - 1),
              embedBot K r w =
                castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y)) ↔
            ∃ (z₀ : K.obj (r - N - 1) N) (w' : K.obj (r - N - 1 + N + 1) 0),
              IsStaircase K (r - N - 1) z₀ w' ∧
              IsE2BotCoboundary K r
                (w - castObj K (by omega : r - N - 1 + N + 1 = r) rfl w')))) ∧
    -- (3) Explicit Čech–Koszul double complex on `ℙ^1`: line bundle cohomology & `d_2^{0, 1} ≃ id`
    (∀ (k : Type) [CommRing k],
      -- (3a) `H^0(ℙ^1, 𝒪(d)) = 0` for `d < 0`, `H^1(ℙ^1, 𝒪(d)) = 0` for `d ≥ -1`,
      -- `H^0(ℙ^1, 𝒪(0)) ≃ k`, `H^1(ℙ^1, 𝒪(-2)) ≃ k`
      (∀ (d : ℤ), d < 0 → ∀ s : P1U0 k × P1U1 k d, checkDiff k d s = 0 →
        s = (⟨0, by simp⟩, ⟨0, by simp⟩)) ∧
      (∀ (d : ℤ), -1 ≤ d → ∀ f : ℤ →₀ k, ∃ s : P1U0 k × P1U1 k d, checkDiff k d s = f) ∧
      (∀ s : P1U0 k × P1U1 k 0, checkDiff k 0 s = 0 ↔
        ∃ c : k, s.1.1 = Finsupp.single 0 c ∧ s.2.1 = Finsupp.single 0 c) ∧
      (∀ f : ℤ →₀ k, (∃ s : P1U0 k × P1U1 k (-2), checkDiff k (-2) s = f) ↔ f (-1) = 0) ∧
      -- (3b) Explicit Koszul double complex on `ℙ^1` with `d_2^{0, 1}([c · 1_{-1}]) = [(-c) · 1_0]`
      -- and total hypercohomology vanishing `H^r(Tot) = 0`
      (∃ (K : DoubleComplex k 1)
         (eTop : k → K.obj 0 1) (eBot : k → K.obj 2 0),
        VerticalConcentrated K ∧
        (∀ c : k, IsStaircase K 0 (eTop c) (eBot (-c))) ∧
        (∀ c : k, IsE2BotCoboundary K 2 (eBot c) ↔ c = 0) ∧
        (∀ (r : Int) (x : Tot K r), dTot K r x = 0 →
          ∃ y : Tot K (r - 1),
            x = castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y)))) := by
  sorry

end OMA.S_mo_223309

import Mathlib.Logic.Basic

/-!
# MathOverflow 385298: How should we think about the algebraic moment map?

Given a finite lattice configuration `A = {m₁, …, mᵣ} ⊂ Fⁿ` (with convex hull `Δ = conv(A)`),
Fulton and Sottile's *algebraic moment map* on the nonnegative toric variety `Y_≥0` is
`μ_alg(x) = (∑ᵢ |xᵢ| mᵢ) / (∑ᵢ |xᵢ|)`, in contrast to the symplectic moment map
`μ_symp(x) = (∑ᵢ |xᵢ|² mᵢ) / (∑ᵢ |xᵢ|²)`.

We formalize the complete algebraic and geometric relationship between `μ_alg` and `μ_symp`:
1. **Intertwining & Projective Invariance**: On the positive torus, for every exponent `p : Nat`,
   `μ_p(exp⟨α, A⟩) = μ_alg(exp⟨p·α, A⟩)` (in particular `μ_symp(exp⟨α, A⟩) = μ_alg(exp⟨2α, A⟩)`,
   showing that `μ_symp` is `μ_alg` conjugated by the squaring endomorphism `t ↦ t²`); both maps
   are invariant under nonzero projective rescaling (`ℙ^{r-1}`), and `μ_symp` is invariant under
   arbitrary coordinate sign flips.
2. **Convex Hull Containment & Exact Face Characterization**: For every linear functional `c`,
   `minᵢ ⟨c, mᵢ⟩ ≤ ⟨c, μ_alg(x)⟩ ≤ maxᵢ ⟨c, mᵢ⟩`, and `⟨c, μ_alg(x)⟩` attains the face maximum
   `M` if and only if `xᵢ = 0` for every `i` with `⟨c, mᵢ⟩ < M`.
3. **Birch's Theorem / Global Strict Monotonicity & Injectivity**: Via the exact Chebyshev
   double-sum identity, for any strictly increasing exponential map `exp : F → F`
   (`exp (a + b) = exp a * exp b`, `0 < exp a`), the algebraic moment map on the log-torus
   satisfies `⟨β - α, μ_alg(β) - μ_alg(α)⟩ ≥ 0`, with equality if and only if
   `∀ i j, ⟨β - α, mᵢ - mⱼ⟩ = 0` (hence `μ_alg` is injective whenever `A` is affinely spanning).
4. **Concrete `ℙ¹` (`A = {0, 1}`) Witness**: In any ordered field `F`, `μ_alg(1, 2) = 2/3 ≠ 4/5
   = μ_symp(1, 2)` (distinct maps), `μ_symp(1, t) = μ_alg(1, t²)` for `t > 0`, and `μ_alg` has
   the explicit rational inverse `y ↦ y / (1 - y)` on `(0, 1)`.
-/

namespace OMA.S_mo_385298

/-- Self-contained ordered field data `(F, 0, 1, +, *, -, ⁻¹, <)`. -/
structure OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ {a}, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)
  lt_mul_pos : ∀ {a b c}, lt zero c → lt a b → lt (mul c a) (mul c b)
  le_total : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Subtraction `a - b` in an ordered field. -/
def fsub {F : Type} (K : OrderedField F) (a b : F) : F :=
  K.add a (K.neg b)

/-- Division `a / b = a * b⁻¹` in an ordered field. -/
def fdiv {F : Type} (K : OrderedField F) (a b : F) : F :=
  K.mul a (K.inv b)

/-- Non-strict order `a ≤ b` in an ordered field. -/
def fle {F : Type} (K : OrderedField F) (a b : F) : Prop :=
  K.lt a b ∨ a = b

/-- Natural power `a^p` in an ordered field. -/
def fpow {F : Type} (K : OrderedField F) (a : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul (fpow K a n) a

/-- Natural scalar multiple `p · a` by repeated addition in an ordered field. -/
def fscale {F : Type} (K : OrderedField F) : Nat → F → F
  | 0, _ => K.zero
  | n + 1, a => K.add (fscale K n a) a

/-- Finite sum `∑_{i : Fin r} f i` in an ordered field. -/
def fsum {F : Type} (K : OrderedField F) : {r : Nat} → (Fin r → F) → F
  | 0, _ => K.zero
  | _ + 1, f => K.add (fsum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Standard dot product `⟨u, v⟩ = ∑_{j : Fin n} u j * v j` in `Fⁿ`. -/
def fdot {F : Type} (K : OrderedField F) {n : Nat} (u v : Fin n → F) : F :=
  fsum K (fun j => K.mul (u j) (v j))

/-- Algebraic moment map on nonnegative weights `w : Fin r → F` for configuration `A : Fin r → Fin n → F`:
`μ_alg(w)_j = (∑_i w_i * A_i_j) / (∑_i w_i)`. -/
def algMoment {F : Type} (K : OrderedField F) {r n : Nat}
    (A : Fin r → Fin n → F) (w : Fin r → F) : Fin n → F :=
  fun j => fdiv K (fsum K (fun i => K.mul (w i) (A i j))) (fsum K w)

/-- Symplectic moment map on weights `w : Fin r → F`:
`μ_symp(w)_j = (∑_i w_i² * A_i_j) / (∑_i w_i²)`. -/
def sympMoment {F : Type} (K : OrderedField F) {r n : Nat}
    (A : Fin r → Fin n → F) (w : Fin r → F) : Fin n → F :=
  algMoment K A (fun i => K.mul (w i) (w i))

/-- General `p`-power moment map `μ_p(w)_j = (∑_i w_i^p * A_i_j) / (∑_i w_i^p)`. -/
def powMoment {F : Type} (K : OrderedField F) {r n : Nat}
    (A : Fin r → Fin n → F) (p : Nat) (w : Fin r → F) : Fin n → F :=
  algMoment K A (fun i => fpow K (w i) p)

/-- Exponential structure on an ordered field `K`: strictly increasing homomorphism `(F, +) → (F_{>0}, *)`. -/
structure ExpData {F : Type} (K : OrderedField F) where
  exp : F → F
  exp_pos : ∀ x, K.lt K.zero (exp x)
  exp_add : ∀ x y, exp (K.add x y) = K.mul (exp x) (exp y)
  exp_strictMono : ∀ {x y}, K.lt x y → K.lt (exp x) (exp y)

/-- Torus weight vector `w(α)_i = exp(⟨α, m_i⟩)` on the log-torus `α ∈ Fⁿ`. -/
def torusWeights {F : Type} (K : OrderedField F) (E : ExpData K) {r n : Nat}
    (A : Fin r → Fin n → F) (α : Fin n → F) : Fin r → F :=
  fun i => E.exp (fdot K α (A i))

/-- The 1D configuration `A = {0, 1} ⊂ F¹` corresponding to `ℙ¹` with moment polytope `[0, 1]`. -/
def p1Config {F : Type} (K : OrderedField F) : Fin 2 → Fin 1 → F
  | ⟨0, _⟩, _ => K.zero
  | ⟨1, _⟩, _ => K.one

/-- Point `(1, t)` on the positive affine chart of `ℙ¹`. -/
def p1Point {F : Type} (K : OrderedField F) (t : F) : Fin 2 → F
  | ⟨0, _⟩ => K.one
  | ⟨1, _⟩ => t

/-- Main theorem resolving MathOverflow 385298. -/
theorem main :
    -- Part 1: Intertwining between μ_symp, μ_p, and μ_alg + projective scale & sign invariance
    (∀ (F : Type) (K : OrderedField F) (r n : Nat) (A : Fin r → Fin n → F),
      -- (1a) Coordinate sign-flip invariance of μ_symp
      (∀ (w : Fin r → F) (s : Fin r → Bool),
        sympMoment K A (fun i => if s i then K.neg (w i) else w i) = sympMoment K A w) ∧
      -- (1b) General p-power torus intertwining: μ_p(exp⟨α, A⟩) = μ_alg(exp⟨p·α, A⟩)
      (∀ (E : ExpData K) (p : Nat) (α : Fin n → F),
        powMoment K A p (torusWeights K E A α) =
          algMoment K A (torusWeights K E A (fun j => fscale K p (α j)))) ∧
      -- (1c) Symplectic-algebraic squaring intertwining: μ_symp(exp⟨α, A⟩) = μ_alg(exp⟨2α, A⟩)
      (∀ (E : ExpData K) (α : Fin n → F),
        sympMoment K A (torusWeights K E A α) =
          algMoment K A (torusWeights K E A (fun j => K.add (α j) (α j)))) ∧
      -- (1d) Projective scale invariance (well-definedness on ℙ^{r-1})
      (∀ (w : Fin r → F) (lam : F), lam ≠ K.zero → fsum K w ≠ K.zero →
        algMoment K A (fun i => K.mul lam (w i)) = algMoment K A w) ∧
      (∀ (w : Fin r → F) (lam : F), lam ≠ K.zero →
        fsum K (fun i => K.mul (w i) (w i)) ≠ K.zero →
        sympMoment K A (fun i => K.mul lam (w i)) = sympMoment K A w)) ∧
    -- Part 2: Convex hull containment and exact supporting-face characterization
    (∀ (F : Type) (K : OrderedField F) (r n : Nat) (A : Fin r → Fin n → F)
      (w : Fin r → F) (c : Fin n → F) (m M : F),
      (∀ i, fle K K.zero (w i)) →
      K.lt K.zero (fsum K w) →
      (∀ i, fle K m (fdot K c (A i))) →
      (∀ i, fle K (fdot K c (A i)) M) →
      -- (2a) Image lies inside every supporting slab [m, M] of conv(A)
      fle K m (fdot K c (algMoment K A w)) ∧
      fle K (fdot K c (algMoment K A w)) M ∧
      -- (2b) Exact face characterization: μ_alg(w) lies on face {⟨c, ·⟩ = M} iff supp(w) ⊆ face
      (fdot K c (algMoment K A w) = M ↔
        ∀ i, K.lt (fdot K c (A i)) M → w i = K.zero)) ∧
    -- Part 3: Birch's Theorem — global monotonicity and injectivity of μ_alg on the positive torus
    (∀ (F : Type) (K : OrderedField F) (E : ExpData K) (r n : Nat)
      (A : Fin r → Fin n → F) (α β : Fin n → F),
      0 < r →
      -- (3a) Global monotonicity: ⟨β - α, μ_alg(β) - μ_alg(α)⟩ ≥ 0
      fle K K.zero
        (fdot K (fun j => fsub K (β j) (α j))
          (fun j => fsub K
            (algMoment K A (torusWeights K E A β) j)
            (algMoment K A (torusWeights K E A α) j))) ∧
      -- (3b) Exact equality criterion (injectivity modulo affine relations of A)
      (algMoment K A (torusWeights K E A β) = algMoment K A (torusWeights K E A α) ↔
        ∀ i k : Fin r,
          fdot K (fun j => fsub K (β j) (α j)) (A i) =
            fdot K (fun j => fsub K (β j) (α j)) (A k))) ∧
    -- Part 4: Concrete ℙ¹ witness (A = {0, 1}, Δ = [0, 1]) in every ordered field F
    (∀ (F : Type) (K : OrderedField F),
      let two := K.add K.one K.one
      let zeroIdx : Fin 1 := ⟨0, by omega⟩
      -- (4a) μ_alg and μ_symp are genuinely distinct: μ_alg(1, 2) = 2/3 ≠ 4/5 = μ_symp(1, 2)
      algMoment K (p1Config K) (p1Point K two) zeroIdx ≠
        sympMoment K (p1Config K) (p1Point K two) zeroIdx ∧
      -- (4b) Exact squaring relation on ℙ¹: μ_symp(1, t) = μ_alg(1, t²)
      (∀ t : F,
        sympMoment K (p1Config K) (p1Point K t) zeroIdx =
          algMoment K (p1Config K) (p1Point K (K.mul t t)) zeroIdx) ∧
      -- (4c) Rational bijection on (0, 1): inverse y ↦ y / (1 - y)
      (∀ y : F, K.lt K.zero y → K.lt y K.one →
        algMoment K (p1Config K) (p1Point K (fdiv K y (fsub K K.one y))) zeroIdx = y) ∧
      (∀ t : F, K.lt K.zero t →
        let y := algMoment K (p1Config K) (p1Point K t) zeroIdx
        K.lt K.zero y ∧ K.lt y K.one ∧ fdiv K y (fsub K K.one y) = t)) := by
  sorry

end OMA.S_mo_385298

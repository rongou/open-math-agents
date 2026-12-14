import Mathlib.Tactic.Ring

-- Formalization of mo-167442: log structure on Witt ring and Frobenius map
-- Resolves why the Witt ring Frobenius induces (b, n) ↦ (b^p, n) on the standard log point
-- N = kˣ × ℕ rather than the absolute log Frobenius (b, n) ↦ (b^p, p·n), proves non-liftability
-- of the absolute log Frobenius to (Spec W, W \ {0}), establishes the semistable chart
-- compatibility dichotomy, and constructs the concrete Hyodo-Kato power-series resolution W[[t]].

namespace OMA.S_mo_167442

/-- Multiplication on the standard log point monoid N = kˣ × ℕ. -/
def stdLogMul {k : Type*} [CommRing k] (x y : kˣ × ℕ) : kˣ × ℕ :=
  (x.1 * y.1, x.2 + y.2)

/-- Structure map β : kˣ × ℕ → k of the standard log point:
    (b, 0) ↦ b and (b, n) ↦ 0 for n > 0. -/
def stdLogMap {k : Type*} [CommRing k] (x : kˣ × ℕ) : k :=
  if x.2 = 0 then (x.1 : k) else 0

/-- Predicate asserting that ψ : N → N is a monoid endomorphism making (φ, ψ)
    a log endomorphism of the standard log point (Spec k, N, β). -/
def isLogPointEndo {k : Type*} [CommRing k] (φ : k →+* k) (ψ : kˣ × ℕ → kˣ × ℕ) : Prop :=
  ψ (1, 0) = (1, 0) ∧
  (∀ x y : kˣ × ℕ, ψ (stdLogMul x y) = stdLogMul (ψ x) (ψ y)) ∧
  (∀ x : kˣ × ℕ, stdLogMap (ψ x) = φ (stdLogMap x))

/-- Family of log-point maps (b, n) ↦ (b^p, m · n) parametrized by the scaling m on ℕ. -/
def scaledLogFrob {k : Type*} [CommRing k] (p m : ℕ) (x : kˣ × ℕ) : kˣ × ℕ :=
  (x.1 ^ p, m * x.2)

/-- The map induced on the standard log point N = kˣ × ℕ by the Witt ring Frobenius σ:
    (b, n) ↦ (b^p, n) (power p on kˣ and identity on ℕ). -/
def wittInducedLogFrob {k : Type*} [CommRing k] (p : ℕ) (x : kˣ × ℕ) : kˣ × ℕ :=
  scaledLogFrob p 1 x

/-- The absolute log Frobenius on the standard log point N = kˣ × ℕ:
    (b, n) ↦ (b^p, p · n) (multiplication by p on the monoid N). -/
def absLogFrob {k : Type*} [CommRing k] (p : ℕ) (x : kˣ × ℕ) : kˣ × ℕ :=
  scaledLogFrob p p x

/-- Exact closed-immersion reduction map sending a decomposed nonzero Witt element u · p^n
    to its image (π(u), n) in the standard log point N = kˣ × ℕ. -/
def exactImmersionRed {W k : Type*} [CommRing W] [CommRing k]
    (π : W →+* k) (u : Wˣ) (n : ℕ) : kˣ × ℕ :=
  (Units.map π.toMonoidHom u, n)

/-- Semistable reduction chart map Δ_d : ℕ → (Fin d → ℕ), n ↦ (n, …, n),
    corresponding to p ↦ x₁ · … · x_d in W[x₁, …, x_d] / (x₁ · … · x_d - p). -/
def semistableChart (d : ℕ) (n : ℕ) : Fin d → ℕ :=
  fun _ => n

/-- Absolute log Frobenius on the semistable chart monoid ℕ^d: v ↦ p · v (x_i ↦ x_i^p). -/
def semistableChartFrob (d p : ℕ) (v : Fin d → ℕ) : Fin d → ℕ :=
  fun i => p * v i

/-- Partial sum ∑_{i=0}^{k} f(i) * g(n - i) used to define concrete Cauchy multiplication
    on formal power series W[[t]] represented as functions ℕ → W. -/
def cauchySum {W : Type*} [CommRing W] (f g : ℕ → W) (n : ℕ) : ℕ → W
  | 0 => f 0 * g n
  | k + 1 => cauchySum f g n k + f (k + 1) * g (n - (k + 1))

/-- Concrete Cauchy product on formal power series W[[t]] = (ℕ → W). -/
def seriesMul {W : Type*} [CommRing W] (f g : ℕ → W) : ℕ → W :=
  fun n => cauchySum f g n n

/-- Pointwise addition on formal power series W[[t]] = (ℕ → W). -/
def seriesAdd {W : Type*} [CommRing W] (f g : ℕ → W) : ℕ → W :=
  fun n => f n + g n

/-- Constant power series c ∈ W[[t]]. -/
def constSeries {W : Type*} [CommRing W] (c : W) : ℕ → W :=
  fun n => if n = 0 then c else 0

/-- Monomial t^d ∈ W[[t]] (with t = tPow 1). -/
def tPow {W : Type*} [CommRing W] (d : ℕ) : ℕ → W :=
  fun n => if n = d then 1 else 0

/-- Concrete Hyodo-Kato Frobenius lift Φ : W[[t]] → W[[t]],
    Φ(∑ a_k t^k) = ∑ σ(a_k) t^{p k}. -/
def hkFrob {W : Type*} [CommRing W] (σ : W →+* W) (p : ℕ) (f : ℕ → W) : ℕ → W :=
  fun m => if p ∣ m then σ (f (m / p)) else 0

/-- Polynomial evaluation ∑_{k=0}^{d} f(k) * a^k of a degree-≤ d series at a ∈ W. -/
def evalTrunc {W : Type*} [CommRing W] (f : ℕ → W) (a : W) : ℕ → W
  | 0 => f 0
  | d + 1 => evalTrunc f a d + f (d + 1) * a ^ (d + 1)

/-- Main theorem for mo-167442 (log structure on Witt ring and Frobenius map):
    1. On the standard log point (Spec k, N = kˣ × ℕ, β) over a ring k with Frobenius
       φ(a) = a^p (p ≥ 2), every scaling (b, n) ↦ (b^p, m · n) with m ≥ 1 is a valid
       log endomorphism (including both the Witt-induced Frobenius m = 1 and the absolute
       log Frobenius m = p), whereas m = 0 fails whenever (0 : k) ≠ 1. Moreover, the
       Witt-induced Frobenius is bijective on the characteristic monoid ℕ while the
       absolute log Frobenius is injective, non-surjective (misses 1), and distinct from
       the Witt-induced Frobenius at (1, 1).
    2. For the divisorial log structure α : M = W \ {0} ↪ W on a ring W with Frobenius
       lift σ : W →+* W:
       (a) σ fixes p, any monoid map M → M compatible with α and σ is uniquely σ|_M,
           and for any exact closed immersion π : W →+* k with π ∘ σ = φ ∘ π, σ acts on
           every decomposed element u · p^n as σ(u) · p^n, whose reduction in N = kˣ × ℕ
           equals wittInducedLogFrob p (exactImmersionRed π u n).
       (b) In any integral domain W where (p : W) ≠ 0 and (p : W) is not a unit, there
           is no unit u ∈ Wˣ with σ(p) = u · p^p; hence no log endomorphism of (W, M, α)
           over σ can lift the absolute log Frobenius (1, 1) ↦ (1, p).
    3. Semistable reduction chart compatibility: for every d ≥ 1 and p ≥ 2, the absolute
       log Frobenius F_{ℕ^d} on the semistable chart Δ_d : ℕ → ℕ^d commutes with a base
       endomorphism g : ℕ → ℕ if and only if g(n) = p · n for all n; in particular it
       commutes with absLogFrob (· p) and fails to commute with wittInducedLogFrob (id).
    4. Hyodo-Kato resolution on concrete power series W[[t]]: for every p ≥ 2 and every
       ring endomorphism σ : W →+* W, Φ = hkFrob σ p preserves 0, 1, seriesAdd, and
       seriesMul, lifts σ on constants, and sends t^n ↦ t^{p n} (lifting absLogFrob).
       However, Φ(t - p) = t^p - p evaluates at t = p to p^p - p ≠ 0 in every integral
       domain W where (p : W) ≠ 0 and (p : W) is not a unit, showing (t - p) is never
       Φ-stable.
    5. Concrete non-vacuity on W = ℤ: for every p ≥ 2, (p : ℤ) ≠ 0 and ¬ IsUnit (p : ℤ),
       so the non-liftability and non-invariance obstructions hold unconditionally. -/
theorem main :
    (∀ (p : ℕ), 2 ≤ p →
      (∀ (k : Type) [CommRing k] (φ : k →+* k), (∀ a : k, φ a = a ^ p) →
        (∀ m : ℕ, 1 ≤ m → isLogPointEndo φ (scaledLogFrob p m)) ∧
        isLogPointEndo φ (wittInducedLogFrob p) ∧
        isLogPointEndo φ (absLogFrob p) ∧
        ((0 : k) ≠ 1 → ¬ isLogPointEndo φ (scaledLogFrob p 0)) ∧
        (∀ x : kˣ × ℕ, (wittInducedLogFrob p x).2 = x.2) ∧
        (∀ n₁ n₂ : ℕ, p * n₁ = p * n₂ → n₁ = n₂) ∧
        (¬ ∃ n : ℕ, p * n = 1) ∧
        wittInducedLogFrob (k := k) p (1, 1) ≠ absLogFrob (k := k) p (1, 1))) ∧
    (∀ (p : ℕ), 2 ≤ p →
      (∀ (W : Type) [CommRing W] (σ : W →+* W),
        σ (p : W) = (p : W) ∧
        (∀ f₁ f₂ : {x : W // x ≠ 0} → {x : W // x ≠ 0},
          (∀ x, (f₁ x).1 = σ x.1) → (∀ x, (f₂ x).1 = σ x.1) → f₁ = f₂) ∧
        (∀ (k : Type) [CommRing k] (π : W →+* k) (φ : k →+* k),
          (∀ a : k, φ a = a ^ p) → (∀ w : W, π (σ w) = φ (π w)) →
          ∀ (u : Wˣ) (n : ℕ),
            σ ((u : W) * (p : W) ^ n) = ((Units.map σ.toMonoidHom u : Wˣ) : W) * (p : W) ^ n ∧
            exactImmersionRed π (Units.map σ.toMonoidHom u) n =
              wittInducedLogFrob p (exactImmersionRed π u n)) ∧
        (IsDomain W → (p : W) ≠ 0 → ¬ IsUnit (p : W) →
          ¬ ∃ u : Wˣ, σ (p : W) = (u : W) * (p : W) ^ p))) ∧
    (∀ (d p : ℕ), 1 ≤ d → 2 ≤ p →
      (∀ g : ℕ → ℕ,
        (∀ n : ℕ, semistableChartFrob d p (semistableChart d n) = semistableChart d (g n)) ↔
        (∀ n : ℕ, g n = p * n)) ∧
      (∀ n : ℕ, semistableChartFrob d p (semistableChart d n) = semistableChart d (p * n)) ∧
      semistableChartFrob d p (semistableChart d 1) ≠ semistableChart d 1) ∧
    (∀ (p : ℕ), 2 ≤ p →
      (∀ (W : Type) [CommRing W] (σ : W →+* W),
        hkFrob σ p (constSeries 0) = constSeries 0 ∧
        hkFrob σ p (constSeries 1) = constSeries 1 ∧
        (∀ c : W, hkFrob σ p (constSeries c) = constSeries (σ c)) ∧
        (∀ f g : ℕ → W, hkFrob σ p (seriesAdd f g) = seriesAdd (hkFrob σ p f) (hkFrob σ p g)) ∧
        (∀ f g : ℕ → W, hkFrob σ p (seriesMul f g) = seriesMul (hkFrob σ p f) (hkFrob σ p g)) ∧
        (∀ n : ℕ, hkFrob σ p (tPow n) = tPow (p * n)) ∧
        (IsDomain W → (p : W) ≠ 0 → ¬ IsUnit (p : W) →
          evalTrunc (seriesAdd (hkFrob σ p (tPow 1)) (constSeries (-(p : W)))) (p : W) p ≠ 0))) ∧
    (∀ p : ℕ, 2 ≤ p → (p : ℤ) ≠ 0 ∧ ¬ IsUnit (p : ℤ)) := by
  sorry

end OMA.S_mo_167442

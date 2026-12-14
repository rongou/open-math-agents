import Mathlib

/-!
# Easily representable classes under linear measurements

https://mathoverflow.net/questions/112758

The covering number counts internal nets, and its base-two logarithm is the metric entropy.
A measurement uses a finite prefix and the maximum of its coordinate distances. The sequence
can list any finite nonempty collection by repetition, or enumerate a countable collection.
The continuous Fourier example uses uniform distance on the source and the maximum of the
real and imaginary coordinate distances on each measured prefix.
-/

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_112758

noncomputable abbrev N {X : Type*} [MetricSpace X] (r : ℝ≥0) (F : Set X) :=
  Metric.coveringNumber r F

noncomputable def entropy {X : Type*} [MetricSpace X] (r : ℝ≥0) (F : Set X) : ℝ :=
  Real.logb 2 ((N r F).toNat : ℝ)

def sample {X Y : Type*} (L : ℕ → X → Y) (n : ℕ) (F : Set X) : Set (Fin n → Y) :=
  (fun x i => L i.val x) '' F

def qualifies {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (r d : ℝ≥0) (n : ℕ) : Prop :=
  r ≤ d ∧ N d F ≠ ⊤ ∧ N r (sample L n F) ≠ ⊤ ∧ entropy d F ≤ entropy r (sample L n F)

noncomputable def nu {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (r d : ℝ≥0) : ℕ :=
  sInf {n | qualifies L F r d n}

def Easy {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) : Prop :=
  ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ (∀ r, 2 * r ≤ d r) ∧
    Tendsto d (𝓝[>] 0) (𝓝 0) ∧
    ∀ B : ℝ≥0, 0 < B →
      (∀ᶠ r in 𝓝[>] 0, ∃ n, qualifies L F (B * r) (d r) n) ∧
      Tendsto (fun r => (nu L F (B * r) (d r) : ℝ) / entropy (d r) F)
        (𝓝[>] 0) (𝓝 0)

noncomputable abbrev CircleL2 (T : ℝ) [Fact (0 < T)] := Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

/-- Prefixes follow any enumeration of the integer frequencies, including zero-first order. -/
noncomputable def FourierL2 (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    ℕ → CircleL2 T → ℂ :=
  fun j f => fourierCoeff f (order j)

/-- A coefficient of a continuous function, recorded as its two real coordinates. -/
noncomputable def FourierUniform (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    ℕ → C(AddCircle T, ℂ) → ℝ × ℝ :=
  fun j f =>
    let c := fourierCoeff (f : AddCircle T → ℂ) (order j)
    (c.re, c.im)

/-- A finite prefix with infinitely many values suffices when its image is compact.
On nontrivial compact convex classes, continuous measurements therefore work exactly when
one coordinate is nonconstant. This gives a criterion for arbitrary or random collections,
applied to each realization of a random collection. On the circle, Fourier coefficients
separate continuous functions, and every infinite uniformly compact convex class is easy
for their prefixes. The source covering number is the minimum size of a net in uniform
distance, as specified by the pointwise bounds below. The L² version also holds. -/
theorem main :
    (∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (L : ℕ → X → Y) (F : Set X),
      IsCompact F → F.Infinite →
      (∃ n, IsCompact (sample L n F) ∧ (sample L n F).Infinite) → Easy L F) ∧
    (∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y),
      (∃ F : Set X, IsCompact F ∧ Convex ℝ F ∧ F.Infinite ∧
        Easy (fun i x => L i x) F) ↔ ∃ i x, L i x ≠ 0) ∧
    (∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℕ → X →ₗ[ℝ] Y) (F : Set X),
      IsCompact F → Convex ℝ F → F.Infinite → (∀ i, ContinuousOn (L i) F) →
      (Easy (fun i x => L i x) F ↔ ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y)) ∧
    (∀ (T : ℝ) [Fact (0 < T)] (r : ℝ≥0) (F : Set C(AddCircle T, ℂ)),
      N r F = ⨅ (A : Set C(AddCircle T, ℂ)) (_ : A ⊆ F)
        (_ : ∀ f ∈ F, ∃ g ∈ A, ∀ x : AddCircle T, dist (f x) (g x) ≤ (r : ℝ)), A.encard) ∧
    (∀ (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ),
      Function.Injective (fun f j => FourierUniform T order j f) ∧
      ∀ F : Set C(AddCircle T, ℂ),
        IsCompact F → Convex ℝ F → F.Infinite → Easy (FourierUniform T order) F) ∧
    (∀ (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) (F : Set (CircleL2 T)),
      IsCompact F → Convex ℝ F → F.Infinite → Easy (FourierL2 T order) F) := by
  sorry

end OMA.S_mo_112758

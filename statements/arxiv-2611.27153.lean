import Mathlib

/-!
# Isomorphic nonembeddings of Lorentz spaces under tensor products

Source: https://arxiv.org/abs/2611.27153
Credit: @meat-daemon-404

The Lorentz quasi-norm on `L_{p,q}(0, 1)` is
`‖f‖_{p,q} = (∫_0^1 [t^(1/p) f^*(t)]^q dt / t)^(1/q)`,
where `f^*` is the decreasing rearrangement of `|f|` (and similarly for `ℓ_{p,q}` on `ℕ`
with counting measure).

Question (arXiv:2611.27153): For `1 < p < ∞`, `1 ≤ q < ∞`, `p ≠ q`, does the isomorphic
nonembedding `ℓ_{p,q} ⊄ L_{p,q}(0, 1)` persist under projective tensoring with every
nonzero real Banach space `X`?
-/

namespace OMA.S_arxiv_2611_27153

open MeasureTheory

/-- The decreasing rearrangement `f^*(t) = inf {s ≥ 0 | μ({x | |f x| > s}) ≤ t}` of `|f|`
on a measure space `(Ω, μ)`. -/
noncomputable def decreasingRearrangement {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (t : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ μ {x : Ω | s < |f x|} ≤ ENNReal.ofReal t}

/-- The Lorentz `(p, q)` quasi-norm of `f : Ω → ℝ` over a domain `I ⊆ (0, ∞)`:
`(∫⁻ t in I, (t^(1/p) * f^*(t))^q / t dt)^(1/q)`. -/
noncomputable def lorentzQuasiNorm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Set ℝ) (p q : ℝ) (f : Ω → ℝ) : ENNReal :=
  (∫⁻ t : ℝ in I,
    ENNReal.ofReal (((t ^ (1 / p) * decreasingRearrangement μ f t) ^ q) / t)) ^ (1 / q)

/-- The projective tensor seminorm induced by a quasi-norm `ν` on a real vector space `E`
and the norm on a normed space `X`, evaluated on `u ∈ E ⊗[ℝ] X` (as an infimum over finite
representations `u = ∑ i, e_i ⊗ x_i`). -/
noncomputable def projTensorNorm {E X : Type} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (ν : E → ℝ) (u : TensorProduct ℝ E X) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (e : Fin n → E) (x : Fin n → X),
    u = ∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i) ∧
    r = ∑ i : Fin n, ν (e i) * ‖x i‖}

/-- The Lorentz sequence space `ℓ_{p,q}` as a subspace of `ℕ → ℝ` (with counting measure). -/
noncomputable def ellPQ (p q : ℝ) : Set (ℕ → ℝ) :=
  {a : ℕ → ℝ | lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) p q a ≠ ⊤}

/-- The Lorentz function space `L_{p,q}(0, 1)` as a set of measurable functions `(0, 1) → ℝ`
with finite Lorentz quasi-norm. -/
noncomputable def LPQUnit (p q : ℝ) : Set (Set.Ioo (0 : ℝ) 1 → ℝ) :=
  {f | Measurable f ∧
    lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) p q f ≠ ⊤}

theorem main :
    ∀ (p q : ℝ), 1 < p → 1 ≤ q → p ≠ q →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      Nontrivial X →
      ¬ ∃ (T : TensorProduct ℝ (ℕ → ℝ) X →ₗ[ℝ] TensorProduct ℝ (Set.Ioo (0 : ℝ) 1 → ℝ) X)
          (c C : ℝ), 0 < c ∧ c ≤ C ∧
        ∀ (n : ℕ) (a : Fin n → ℕ → ℝ) (x : Fin n → X),
          (∀ i, a i ∈ ellPQ p q) →
          let u := ∑ i : Fin n, TensorProduct.tmul ℝ (a i) (x i)
          c * projTensorNorm (fun f => (lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) p q f).toReal) u ≤
            projTensorNorm (fun f => (lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) p q f).toReal) (T u) ∧
          projTensorNorm (fun f => (lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) p q f).toReal) (T u) ≤
            C * projTensorNorm (fun f => (lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) p q f).toReal) u := by
  sorry

end OMA.S_arxiv_2611_27153

import Mathlib
/-! # Any approximation algorithms for self-avoiding walks?
Source: https://mathoverflow.net/questions/76857

Independent Bernoulli edge retention followed by N independent trials of
reachability gives an additive Monte Carlo estimate, with failure probability
at most 1/(4 N ε²). No relative-error guarantee is asserted. Nonedges in the
Sym2-indexed product are ignored. The estimator uses only the sampled graphs,
not the unknown exact probability.
-/
namespace OMA.S_mo_76857
open MeasureTheory ProbabilityTheory
noncomputable def hit {V : Type*} (H : SimpleGraph V) (x y : V) : ℝ := by
 classical
 exact if H.Reachable x y then 1 else 0
def retained {V : Type*} (G : SimpleGraph V) (ω : Sym2 V → Bool) : SimpleGraph V :=
 G ⊓ SimpleGraph.fromEdgeSet {e | ω e = true}
noncomputable def deletionLaw {V : Type*} [Fintype V]
 (p : Sym2 V → NNReal) (hp : ∀ e, p e ≤ 1) : Measure (Sym2 V → Bool) :=
 Measure.pi (fun e => (PMF.bernoulli (p e) (hp e)).toMeasure)
instance {V : Type*} [Fintype V] (p : Sym2 V → NNReal) (hp : ∀ e, p e ≤ 1) :
 IsProbabilityMeasure (deletionLaw p hp) := by unfold deletionLaw; infer_instance
theorem main :
 ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V)
 (p : Sym2 V → NNReal) (hp : ∀ e, p e ≤ 1)
 (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε),
 ((Measure.pi (fun _ : Fin N => deletionLaw p hp))
  ({ω | ε ≤ |(∑ i, hit (retained G (ω i)) x y) / (N : ℝ) -
 (∫ a, hit (retained G a) x y ∂deletionLaw p hp)|} : Set (Fin N → Sym2 V → Bool))) ≤
 ENNReal.ofReal (1 / (4 * (N : ℝ) * ε ^ 2)) := by sorry
end OMA.S_mo_76857

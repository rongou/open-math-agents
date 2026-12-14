import Mathlib

/-!
# Convergence of stopped Brownian motion

Source: https://mathoverflow.net/questions/79691
Credit: @isaiahadams7

The post asks:
'Suppose $B$, $B_n$ are Brownian motions, and write $B^s$ for $B$ stopped at the first time
equals $k$, say.  (Similarly $B^s_n$).

I know how to prove the following: if $B_n \to B$ uniformly on compacts in probability then
$B^s_n \to B^s$ uniformly on compacts in probability.

The proof is elementary but fiddly.  Can anyone provide me with a reference I can quote?'

The literal request is for a reference. `main` states the claim the asker wants to quote:
for standard real Brownian motions `B` and `B n` on one probability space and any level `k`,
uniform convergence on compacts in probability of `B n` to `B` implies the same for the
processes stopped at the first time they equal `k`.

Reading choices:
* Brownian motion is Mathlib's `ProbabilityTheory.IsBrownianReal` (standard, started at `0`,
  almost surely continuous paths), indexed by time `ℝ≥0`; all processes live on one
  probability space `(Ω, P)`. No joint law or filtration is assumed, as in the post.
* The sample space `Ω` is any type in `Type` with any probability measure `P`.
* The level `k` is an arbitrary real number.
* Stopping at the first time the path equals `k` is encoded pathwise by `stoppedAt`: the value
  at time `t` is `k` if the path has taken the value `k` at some time `s ≤ t`, and the path
  value at `t` otherwise. For continuous paths this is `X (min t τ)` with `τ` the first hitting
  time of `k` (and `X t` when `k` is never hit).
* Uniform convergence on compacts in probability of `Y n` to `Y` means: for every `T` and every
  `ε > 0`, `P (sup over t ≤ T of |Y n t - Y t| > ε) → 0`. The event is written as
  `∃ t ≤ T, ε < |Y n t ω - Y t ω|` and measured with `P` as an outer measure, so no
  measurability of the supremum is presupposed.
* The answer is read as yes: `main` is the implication itself.

Disclosure: the only answer, by Julien Berestycki, sketches a proof: the hitting times
converge in probability because Brownian motion exceeds `k` immediately after first hitting
it, and the stopped processes are then compared directly. The asker accepted this route in a
comment.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OMA.S_mo_79691

/-- The process `X` stopped at the first time it equals `k`: at time `t` it equals `k` if the
path has already taken the value `k` at some time `s ≤ t`, and `X t ω` otherwise. -/
noncomputable def stoppedAt {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  open Classical in
  if ∃ s ≤ t, X s ω = k then k else X t ω

/-- If Brownian motions `B n` converge to the Brownian motion `B` uniformly on compacts in
probability, then the processes stopped at the first hitting time of `k` also converge
uniformly on compacts in probability. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (Bn : ℕ → ℝ≥0 → Ω → ℝ) (k : ℝ),
    IsBrownianReal B P → (∀ n, IsBrownianReal (Bn n) P) →
    (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |Bn n t ω - B t ω|}) atTop (𝓝 0)) →
    ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T,
        ε < |stoppedAt (Bn n) k t ω - stoppedAt B k t ω|}) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_79691

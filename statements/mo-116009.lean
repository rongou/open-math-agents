import Mathlib

/-!
# Independence using reflecting Brownian motion

Question URL: https://mathoverflow.net/questions/116009
Answer URL: https://mathoverflow.net/a/131716
Asker: Sandrine
Answerer: Vincent Beffara

The question asks whether two processes (in particular, two Brownian motions) `X` and `Y`
whose absolute values `|X|` and `|Y|` are independent must themselves be independent.
As Vincent Beffara's answer shows, the answer is no: given any two independent Brownian
motions `B₁` and `B₂` on a probability space `(Ω, P)`, setting `X = B₁` and `Y = ±B₂`
(with the sign chosen so that `X 1` and `Y 1` have the same sign) yields two Brownian
motions `X` and `Y` such that `|X|` and `|Y|` are independent, while `X` and `Y` are not.
-/

namespace OMA.S_mo_116009

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B₁ B₂ : NNReal → Ω → ℝ),
      IsBrownianReal B₁ P →
      IsBrownianReal B₂ P →
      IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P →
      ∃ (X Y : NNReal → Ω → ℝ),
        IsBrownianReal X P ∧
        IsBrownianReal Y P ∧
        IndepFun (fun ω t => |X t ω|) (fun ω t => |Y t ω|) P ∧
        ¬ IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P := by
  sorry

end OMA.S_mo_116009

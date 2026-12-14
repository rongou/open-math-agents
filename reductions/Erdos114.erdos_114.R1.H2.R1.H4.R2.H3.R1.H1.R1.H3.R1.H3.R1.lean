import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3.R1.H3`
(circular-arc exterior coefficient lower bounds on `‖h_n(p)‖` and `‖γ_2(p)‖` for `0 < δ ≤ 173/200`).

Splits into two self-contained leaves:
* `H1`: Circular-arc exterior area bound (`f_s(z) = z(sz+1)/(z+s)` + `ExteriorAreaTheorem` +
  `Degree005/006/007` + `SmallLaurentRemainders`), giving:
  (a) directional lower bound `b*c - κ*gr*δ ≤ ⟪h_n(p), u⟫_ℝ` for unit-circle critical values
      of half-diameter `δ ≤ 173/200`;
  (b) closed-unit-disk Parseval bound `‖h_{2n}(Q)‖ ≤ H_n` from the universal length bound `hU`;
  (c) scaled closed-disk remainder bound `‖h_n(q) - (1/(2n)) ∑ q(ζ_i)‖ ≤ κ_n * r` for Cauchy's
      estimate along the Möbius flow.
* `H2`: Affine second-coefficient identity (`lem:affine-second-coefficient`) + Cauchy derivative
  bound on `η = deriv (β ↦ h_n(F_β^Q)) 0` on `|β| = 1/2`, deriving the lower bound on `‖γ_2(p)‖`
  from `H1`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1

open Polynomial MeasureTheory Set Complex Metric Erdos114
open scoped ENNReal Real InnerProductSpace

/-- Circular-arc directional lower bound on `h_n(p)`, closed-disk Parseval bound on `h_{2n}(Q)`,
and scaled closed-disk remainder bound on `h_n(q)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let b : ℝ := (1-1/(n:ℝ))/2
  let κ : ℝ := if n=5 then 9/50 else if n=6 then 27/100 else 9/25
  let H : ℝ := if n=5 then 1088/1000 else if n=6 then 1224/1000 else 1346/1000
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) → ∀ δ > (0:ℝ), δ ≤ 173/200 →
    ∀ x₀ y₀, p.derivative.IsRoot x₀ → p.derivative.IsRoot y₀ → ‖p.eval x₀ - p.eval y₀‖ = 2*δ →
    (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y → ‖p.eval x - p.eval y‖ ≤ 2*δ) →
    ∀ φ g, E p 1 φ g →
    let c := Real.sqrt (1-δ^2); let gr := 1/Real.sqrt (2*(1+c))
    let u : ℂ := ((p.eval x₀ + p.eval y₀)/2) / (c:ℂ)
    ‖u‖ = 1 ∧ b*c - κ*gr*δ ≤ ⟪iteratedDeriv n g 0 / (n.factorial:ℂ), u⟫_ℝ) ∧
  ((∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → lemniscateLength Q ≤ ENNReal.ofReal
      (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma b^2)) →
    ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n-1) = 0 →
    (∀ x, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) → ∀ φ g, E Q 1 φ g →
    ‖iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)‖ ≤ H) ∧
  (∀ (q : ℂ[X]) (c₀ : ℂ) (r ε : ℝ), q.Monic → q.natDegree = n → q.coeff (n-1) = 0 → 0 < r → 0 < ε →
    (∀ x, q.derivative.IsRoot x → ‖q.eval x - c₀‖ ≤ r) → ∀ φ g, E q ε φ g →
    ‖iteratedDeriv n g 0 / (n.factorial:ℂ) - (1/(2*(n:ℝ))) • (q.derivative.roots.map q.eval).sum‖ ≤ κ*r)

/-- Affine second-coefficient identity and Cauchy derivative bound for `‖γ_2(p)‖`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let b : ℝ := (1-1/(n:ℝ))/2
  let κ : ℝ := if n=5 then 9/50 else if n=6 then 27/100 else 9/25
  let H : ℝ := if n=5 then 1088/1000 else if n=6 then 1224/1000 else 1346/1000
  let C (g : ℂ → ℂ) := iteratedDeriv n g 0 / (n.factorial:ℂ)
  let M (q : ℂ[X]) := q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  (∀ Q : ℂ[X], M Q → (∀ x, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) → ∀ φ g, E Q 1 φ g →
    ‖iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)‖ ≤ H) →
  (∀ (q : ℂ[X]) (c₀ : ℂ) (r ε : ℝ), M q → 0 < r → 0 < ε →
    (∀ x, q.derivative.IsRoot x → ‖q.eval x - c₀‖ ≤ r) → ∀ φ g, E q ε φ g →
    ‖C g - (1/(2*(n:ℝ))) • (q.derivative.roots.map q.eval).sum‖ ≤ κ*r) →
  ∀ p : ℂ[X], M p → (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) → ∀ δ > (0:ℝ), δ ≤ 173/200 →
    ∀ x₀ y₀, p.derivative.IsRoot x₀ → p.derivative.IsRoot y₀ → ‖p.eval x₀ - p.eval y₀‖ = 2*δ →
    (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y → ‖p.eval x - p.eval y‖ ≤ 2*δ) →
    ∀ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g → F 0 = p →
      (∀ β ∈ ball (0:ℂ) (1/2), M (F β) ∧
        (∀ j, HasDerivAt (fun u => (F u).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
        E (F β) (1/2) (φF β) (gF β)) →
      let c := Real.sqrt (1-δ^2); let gr := 1/Real.sqrt (2*(1+c))
      let u : ℂ := ((p.eval x₀ + p.eval y₀)/2) / (c:ℂ)
      b*c - κ*gr*δ ≤ ⟪C g, u⟫_ℝ →
      let h2 := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
      let γ2 := ((b*(b+1)/2:ℝ):ℂ)*h2 - (b:ℂ)*deriv (fun β => C (gF β)) 0;
      -(b^2*(b-1)*(b+3)/4)*(c^2 - 2*κ*gr*δ*c/b) - δ^2*(b*((n-1:ℝ)/(2*n)+8*κ/3) + b*(b+1)/2*H) ≤ ‖γ2‖

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 n hn5 hn7 _E hU p hp hdp hcp hunit δ hδpos hδle ⟨x₀, y₀, hx₀, hy₀, hxy⟩ hdiam
    φ g F φF gF hExt hF0 hFall
  obtain ⟨harc, hparseval, hrem⟩ := h1 n hn5 hn7
  obtain ⟨hu_norm, hdir⟩ := harc p hp hdp hcp hunit δ hδpos hδle x₀ y₀ hx₀ hy₀ hxy hdiam φ g hExt
  have h1_le : (1 - 1 / (n : ℝ)) / 2 * Real.sqrt (1 - δ ^ 2) -
      (if n = 5 then (9 / 50 : ℝ) else if n = 6 then 27 / 100 else 9 / 25) *
        (1 / Real.sqrt (2 * (1 + Real.sqrt (1 - δ ^ 2)))) * δ ≤
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ := by
    have hin := real_inner_le_norm (iteratedDeriv n g 0 / (n.factorial : ℂ))
      (((p.eval x₀ + p.eval y₀) / 2) / (Real.sqrt (1 - δ ^ 2) : ℂ))
    rw [hu_norm, mul_one] at hin
    exact hdir.trans hin
  have h2_le := h2 n hn5 hn7
    (fun Q ⟨hQm, hQd, hQc⟩ => hparseval hU Q hQm hQd hQc)
    (fun q c₀ r ε ⟨hqm, hqd, hqc⟩ => hrem q c₀ r ε hqm hqd hqc)
    p ⟨hp, hdp, hcp⟩ hunit δ hδpos hδle x₀ y₀ hx₀ hy₀ hxy hdiam φ g F φF gF hExt hF0
    (fun β hβ => let ⟨hm, hd, hc, hder, hE⟩ := hFall β hβ; ⟨⟨hm, hd, hc⟩, hder, hE⟩) hdir
  exact ⟨max_le (norm_nonneg _) h1_le, max_le (norm_nonneg _) h2_le⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1

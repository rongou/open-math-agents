import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`: existence of exterior data and of the Möbius flow (leaf-3 `H3`), `5 ≤ n ≤ 7`.

* `H1`: a monic polynomial `q` of degree `n` whose critical values satisfy `‖q(x)‖ r^n ≤ 1` has
  exterior data on the disk of radius `r`: the exterior multiplier `φ` with `u^n q(φ(u)/u) = 1` and
  a square root `g` of its Jacobian `φ - u φ'`.  (Scale `q` by `r` and use the unit-disk
  exterior multiplier of Zhang, arXiv:2611.12830.)
* `H2`: the Möbius flow of a centered monic polynomial with critical values in the closed unit
  disk exists on the unit disk, and its critical values stay in the disk of radius `1/(1-1/2) = 2`
  for `|β| < 1/2`.
* `main`: `2 (1/2)^n ≤ 1`, so `H1` gives exterior data of radius `1/2` along the flow.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

open Polynomial Metric Set

/-- Exterior data on a disk of radius `r` when the critical values are at most `r^{-n}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → ∀ r : ℝ, 0 < r →
    (∀ x, q.derivative.IsRoot x → ‖q.eval x‖ * r^n ≤ 1) → ∃ φ g : ℂ → ℂ, E q r φ g

/-- The Möbius flow on the unit disk, with critical values at most `2` for `|β| < 1/2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
        ∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
      ∀ β ∈ ball (0:ℂ) (1/2), ∀ x, (F β).derivative.IsRoot x → ‖(F β).eval x‖ ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro hA hB n hn5 hn7 M E Q hQ hcv
  obtain ⟨hm, hd, hc⟩ := hQ
  obtain ⟨φ, g, hE⟩ := hA n hn5 hn7 Q hm hd 1 one_pos
    (fun x hx => by rw [one_pow, mul_one]; exact hcv x hx)
  obtain ⟨F, hF0, hFl, hcvF⟩ := hB n hn5 hn7 Q hm hd hc hcv
  have hex : ∀ β : ℂ, ∃ φ' g' : ℂ → ℂ, β ∈ ball (0:ℂ) (1/2) → E (F β) (1/2) φ' g' := by
    intro β
    by_cases hβ : β ∈ ball (0:ℂ) (1/2)
    · have hβ1 : β ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
      have hpow : (1/2:ℝ)^n ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      obtain ⟨φ', g', h⟩ := hA n hn5 hn7 (F β) (hFl β hβ1).1 (hFl β hβ1).2.1 (1/2) (by norm_num)
        (fun x hx => by
          have h2 := hcvF β hβ x hx
          nlinarith [norm_nonneg ((F β).eval x), pow_pos (by norm_num : (0:ℝ) < 1/2) n])
      exact ⟨φ', g', fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hβ⟩
  choose φF gF hEF using hex
  refine ⟨⟨φ, g, hE⟩, F, φF, gF, hF0, fun β hβ => ?_⟩
  have hβ1 : β ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
  obtain ⟨h1, h2, h3, h4⟩ := hFl β hβ1
  exact ⟨⟨h1, h2, h3⟩, h4, hEF β hβ⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

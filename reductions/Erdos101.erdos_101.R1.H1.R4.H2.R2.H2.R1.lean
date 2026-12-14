import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H2_R1

open MvPolynomial
open scoped Classical

/-- The local incidence problem asks how often a square interpolation
sample is singular. The triangular number is the dimension of the space
of bivariate polynomials of total degree at most d. Samples are ordered
and taken with replacement. -/
def H1 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ (D : Fin 4 → Finset ℝ) (f : ℝ → ℝ),
      (∀ i j, i ≠ j →
        (∀ x ∈ D i, ∀ y ∈ D j, x < y) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y < x)) →
      (Finset.univ.biUnion D).card ≤ n →
      (∀ m b : ℝ, ((Finset.univ.biUnion D).filter (fun t => f t = m*t+b)).card ≤ 4) →
      let sec := fun z : ℝ × ℝ =>
        let m := (f z.1 - f z.2) / (z.1 - z.2)
        (m, f z.1 - m*z.1)
      let table := fun i j => ((D i ×ˢ D j).image sec)
      κ * (n : ℝ)^2 ≤ ((table 0 1 ∩ table 2 3).card : ℝ) →
      let k := (d+1)*(d+2)/2
      let samples := Fintype.piFinset (fun _ : Fin k => D 0)
      ε * (n : ℝ)^k ≤ (samples.filter (fun u =>
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∀ i, eval ![f (u i), u i] F = 0)).card

/-- Interpolation sampling bound. At the first evaluation that fails
to lower the dimension of the surviving polynomial space, the sampled
point must be a zero of any fixed nonzero member of that space.
A union bound over the positions converts frequent failures into a
single curve with many zeros. -/
def H2 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (A : Finset ℝ) (f : ℝ → ℝ), A.card ≤ n →
      let k := (d+1)*(d+2)/2
      let samples := Fintype.piFinset (fun _ : Fin k => A)
      ε * (n : ℝ)^k ≤ (samples.filter (fun u =>
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∀ i, eval ![f (u i), u i] F = 0)).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ (A.filter (fun t => eval ![f t,t] F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2.H2 := by
  intro localBound sampling κ hκ
  obtain ⟨d, ε, hε, N, hlocal⟩ := localBound κ hκ
  obtain ⟨c, hc, hsample⟩ := sampling d ε hε
  refine ⟨d, c, hc, N, ?_⟩
  intro n hn D f hsep hsize hcap
  dsimp only
  intro hdense
  have hcard : (D 0).card ≤ n := by
    apply le_trans (Finset.card_le_card _) hsize
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ht⟩
  exact hsample n (D 0) f hcard (hlocal n hn D f hsep hsize hcap hdense)

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H2_R1

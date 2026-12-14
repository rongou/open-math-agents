import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2

/-! Weighted interpolation via hyperplane concentration and monomial coefficients. -/
namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/- A singular random matrix forces concentration of the row distribution on
some homogeneous hyperplane. The sample space retains the multiplicities. -/
def H1 : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (v : A → I → ℝ) (δ : ℝ), 0 < δ →
    δ * (Fintype.card A : ℝ) ^ Fintype.card I ≤
      (Finset.univ.filter (fun t : I → A =>
        (Matrix.of (fun i j => v (t i) j)).det = 0)).card →
    ∃ c : I → ℝ, c ≠ 0 ∧ δ / Fintype.card I * Fintype.card A ≤
      (Finset.univ.filter (fun a => ∑ j, c j * v a j = 0)).card

/- Realize a hyperplane functional on the rectangular monomial embedding
by a nonzero polynomial, with an explicit total degree bound. -/
def H2 : Prop :=
  ∀ (s : ℕ) (c : Fin s × Fin s → ℝ), c ≠ 0 →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * s ∧
      ∀ x : Fin 2 → ℝ, eval x F =
        ∑ j, c j * (x 0 ^ j.1.val * x 1 ^ j.2.val)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2.H2 := by
  classical
  intro hsample hpoly s hs δ hδ Q f _ h
  let I := Fin s × Fin s
  let v (q : {q // q ∈ Q}) (j : I) := f q.val 0 ^ j.1.val * f q.val 1 ^ j.2.val
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨c, hc, hn⟩ := hsample I {q // q ∈ Q} v δ hδ (by
    simpa [I, v] using h)
  obtain ⟨F, hF, hd, he⟩ := hpoly s c hc
  refine ⟨F, hF, hd, ?_⟩
  have hb := Finset.card_le_card_of_injOn (s := Finset.univ.filter
    (fun a : {q // q ∈ Q} => ∑ j, c j * v a j = 0))
    (t := Q.filter (fun q => eval (fun i => f q i) F = 0)) Subtype.val
    (by intro a ha; exact Finset.mem_filter.mpr ⟨a.property, (he _).trans (Finset.mem_filter.mp ha).2⟩)
    (by intro a _ b _ hab; exact Subtype.ext hab)
  exact (by simpa [I] using hn : δ / (s * s : ℕ) * Q.card ≤ _).trans (Nat.cast_le.mpr hb)

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1

import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H1_R1

open scoped Classical
open MvPolynomial

/- A positive fraction of fixed-length samples admit simultaneous interpolation. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ,
    ∀ (P : Finset (Fin 2 → ℝ)) (A : Fin 4 → Finset (Fin 2 → ℝ))
      (L : Finset (Fin 3 → ℝ)),
      let onLine := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
        l 0 * p 0 + l 1 * p 1 + l 2 = 0
      let canonical := fun l : Fin 3 → ℝ =>
        l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
      N ≤ P.card →
      P = Finset.univ.biUnion A →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i, η * (P.card : ℝ) ≤ (A i).card) →
      (∀ l, canonical l → (P.filter (onLine l)).card ≤ 4) →
      (∀ l ∈ L, canonical l ∧ ∀ i, ((A i).filter (onLine l)).card = 1) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (L.filter fun l => onLine l p).card) →
      η * (P.card : ℝ) ^ 2 ≤ L.card →
      let t := (d + 1) ^ 2 + 1
      α * (L.card : ℝ) ^ t ≤
        ((Finset.univ : Finset (Fin t → ↥L)).filter fun f =>
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ i, ∀ p ∈ P, onLine (f i).val p → eval p F = 0).card

/- Each unsuccessful extension cuts the dimension of the space of candidate
polynomials. A surviving tuple must therefore have a redundant extension.
Counting its possible positions bounds the number of surviving tuples. -/
def H2 : Prop :=
  ∀ (d : ℕ) (α : ℝ), 0 < α → ∃ β : ℝ, 0 < β ∧
    ∀ (L : Finset (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Finset (Fin 2 → ℝ)),
      let t := (d + 1) ^ 2 + 1
      L.Nonempty →
      α * (L.card : ℝ) ^ t ≤
        ((Finset.univ : Finset (Fin t → ↥L)).filter fun f =>
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ i, ∀ p ∈ S (f i).val, eval p F = 0).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        β * (L.card : ℝ) ≤ (L.filter fun l => ∀ p ∈ S l, eval p F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1.H1 := by
  classical
  intro hs hc η hη
  obtain ⟨d, α, hα, N, hs⟩ := hs η hη
  obtain ⟨β, hβ, hc⟩ := hc d α hα
  refine ⟨d, β * η, mul_pos hβ hη, max N 1, ?_⟩
  intro P A L onLine canonical hN hcover hdisj hsize hcap hrain hdeg hdense
  have hn : 0 < P.card := by omega
  have hl : 0 < (L.card : ℝ) := lt_of_lt_of_le (mul_pos hη (pow_pos (by exact_mod_cast hn) 2)) hdense
  let S := fun l : Fin 3 → ℝ => P.filter (onLine l)
  have hsample := hs P A L ((le_max_left N 1).trans hN) hcover hdisj hsize hcap hrain hdeg hdense
  obtain ⟨F, hF, hFd, hcount⟩ := hc L S (Finset.card_pos.mp (by exact_mod_cast hl))
    (by simpa [S, Finset.mem_filter, and_imp] using hsample)
  refine ⟨F, hF, hFd, ?_⟩
  have h := (mul_le_mul_of_nonneg_left hdense hβ.le).trans hcount
  simpa [S, Finset.mem_filter, and_imp, mul_assoc] using h

end OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H1_R1

import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1

open Finset
open scoped Classical

/-- Charge a corner to its base line. A four-point line has at most twelve
ordered bases, and distinct lines use disjoint pairs of points. -/
def H1 : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let F := fun l => S.filter (onL l)
    let linked := fun p q : ℝ × ℝ => ∃ l ∈ L, onL l p ∧ onL l q
    let T := S.filter fun p => p.1 ∉ D
    let corners := (T ×ˢ (T ×ˢ T)).filter fun z =>
      linked z.1 z.2.1 ∧ linked z.1 z.2.2 ∧ linked z.2.1 z.2.2 ∧
      (z.2.1.1-z.1.1)*(z.2.2.2-z.1.2) ≠ (z.2.2.1-z.1.1)*(z.2.1.2-z.1.2)
    let richBases := L.filter fun l =>
      α * S.card ≤ ((T.filter fun r => ∃ p ∈ T, ∃ q ∈ T,
        p ≠ q ∧ onL l p ∧ onL l q ∧ ¬ onL l r ∧ linked p r ∧ linked q r).card : ℝ)
    (∀ l ∈ L, (F l).card = 4) →
    (corners.card : ℝ) ≤ 12 * α * (S.card : ℝ)^3 + 12 * richBases.card * S.card

/-- Sparsity of selected lines admitting a positive density of off-line apexes. -/
def H2 : Prop :=
  ∀ ε α η : ℝ, 0 < α → 0 < η → 0 < ε → 35*(8*ε)^2 < 3 → ∃ B K : ℕ, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let F := fun l => S.filter (onL l)
    let t := ε*S.card+K
    let linked := fun p q : ℝ × ℝ => ∃ l ∈ L, onL l p ∧ onL l q
    let T := S.filter fun p => p.1 ∉ D
    let richBases := L.filter fun l =>
      α * S.card ≤ ((T.filter fun r => ∃ p ∈ T, ∃ q ∈ T,
        p ≠ q ∧ onL l p ∧ onL l q ∧ ¬ onL l r ∧ linked p r ∧ linked q r).card : ℝ)
    (∀ x : ℝ, (S.filter (fun q => q.1=x)).card ≤ 3) →
    (∀ x ∈ D, (S.filter (fun q => q.1=x)).card = 3) →
    (∀ m b : ℝ, (F (m,b)).card ≤ 4) →
    (∀ l ∈ L, (F l).card = 4) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ onL l q)).card = 1) →
    (∀ q ∈ S, q.1 ∈ D → t < ((L.filter (fun l => onL l q)).card : ℝ)) →
    (∃ M ⊆ L, (M : Set (ℝ × ℝ)).PairwiseDisjoint F ∧ t < 4*(M.card : ℝ)) →
    (∀ A ⊆ S, 5 ≤ A.card → ∀ M ⊆ L,
      8*(∑ l ∈ M, (A.filter (onL l)).card) ≤ 18*M.card+A.card^2) →
    (∀ u v : ℤ, ((u:ℝ),(v:ℝ)) ∈ S → (u:ℝ) ∈ D → u^3 ≠ v →
      (u^3-v).natAbs ≤ S.card^B → ∀ U : Finset ℤ,
      ∃ l ∈ L, onL l (u,v) ∧ (U.filter (fun (a : ℤ) => onL l ((a:ℝ),(a:ℝ)^3))).card < 3) →
    (richBases.card : ℝ) ≤ η * (S.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  intro count sparse ε δ hd he hs
  have ha : 0 < δ / 24 := by positivity
  obtain ⟨B,K,h⟩ := sparse ε (δ / 24) (δ / 24) ha ha he hs
  refine ⟨B,K,?_⟩
  intro S L D
  dsimp only
  intro cap full graphs four single high matching weight cubic
  have hb := h S L D cap full graphs four single high matching weight cubic
  have hc := count (δ / 24) ha S L D four
  exact hc.trans (by nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) S.card)])

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1

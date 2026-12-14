import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2

open Finset
open scoped Classical

/-- Count incidences by marked column and then by line. -/
def H1 : Prop :=
  ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ) (t : ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    0 ≤ t →
    (∀ x ∈ D, (S.filter (fun q => q.1=x)).card = 3) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ onL l q)).card = 1) →
    (∀ q ∈ S, q.1 ∈ D → t < ((L.filter (fun l => onL l q)).card : ℝ)) →
    3 * D.card * t ≤ (L.card : ℝ)

/-- Triangle removal applied to the edge-disjoint triangles on the three
unmarked points of each line. Collinear graph triangles all belong to the
original packing, so their number is only quadratic. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let linked := fun p q : ℝ × ℝ => ∃ l ∈ L, onL l p ∧ onL l q
    let T := S.filter fun p => p.1 ∉ D
    let corners := (T ×ˢ (T ×ˢ T)).filter fun z =>
      linked z.1 z.2.1 ∧ linked z.1 z.2.2 ∧ linked z.2.1 z.2.2 ∧
      (z.2.1.1-z.1.1)*(z.2.2.2-z.1.2) ≠ (z.2.2.1-z.1.1)*(z.2.1.2-z.1.2)
    N ≤ S.card →
    (∀ l ∈ L, (S.filter (onL l)).card = 4) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ onL l q)).card = 1) →
    η * (S.card : ℝ)^2 < L.card → δ * (S.card : ℝ)^3 < corners.card

/-- Geometric sparsity of noncollinear triangles with each side supported
on a selected line and all three vertices outside the marked columns. -/
def H3 : Prop :=
  ∀ ε δ : ℝ, 0 < δ → 0 < ε → 35*(8*ε)^2 < 3 → ∃ B K : ℕ, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let F := fun l => S.filter (onL l)
    let t := ε*S.card+K
    let linked := fun p q : ℝ × ℝ => ∃ l ∈ L, onL l p ∧ onL l q
    let T := S.filter fun p => p.1 ∉ D
    let corners := (T ×ˢ (T ×ˢ T)).filter fun z =>
      linked z.1 z.2.1 ∧ linked z.1 z.2.2 ∧ linked z.2.1 z.2.2 ∧
      (z.2.1.1-z.1.1)*(z.2.2.2-z.1.2) ≠ (z.2.2.1-z.1.1)*(z.2.1.2-z.1.2)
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
    (corners.card : ℝ) ≤ δ * (S.card : ℝ)^3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro count removal sparse ε pos small
  obtain ⟨δ, hd, N, many⟩ := removal (ε^2) (sq_pos_of_pos pos)
  obtain ⟨B,K,few⟩ := sparse ε δ hd pos small
  refine ⟨B,K+N,?_⟩
  intro S L D
  dsimp only
  intro cap full graphs four single rich matching weight cubic
  let t : ℝ := ε*S.card+(K+N : ℕ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hKN : (K : ℝ) ≤ (↑(K+N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K N
  have weak : ε*S.card+K ≤ t := by dsimp [t]; linarith
  obtain ⟨M,sub,dis,hm⟩ := matching
  have upper := few S L D cap full graphs four single
    (fun q hq hx => lt_of_le_of_lt weak (rich q hq hx))
    ⟨M,sub,dis,lt_of_le_of_lt weak hm⟩ weight cubic
  by_contra! bad
  change t < D.card at bad
  have bound := count S L D t ht full single rich
  have dsub : D ⊆ S.image Prod.fst := by
    intro x hx
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.filter (fun q => q.1=x)).card by rw [full x hx]; decide)
    exact mem_image.mpr ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have ds := (card_le_card dsub).trans card_image_le
  have nt : (N : ℝ) ≤ t := by dsimp [t]; push_cast; linarith [mul_nonneg pos.le (Nat.cast_nonneg S.card), Nat.cast_nonneg (α := ℝ) K]
  have hn : N ≤ S.card := by exact (le_of_lt (by exact_mod_cast (nt.trans_lt bad) : N < D.card)).trans ds
  have et : ε * S.card ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have dense : ε^2 * (S.card : ℝ)^2 < L.card := by
    have hprod := mul_self_le_mul_self (by positivity : 0 ≤ ε * (S.card : ℝ)) et
    have hdpos : 0 < (D.card : ℝ) := ht.trans_lt bad
    have tpos : 0 < t := by
      have spos : 0 < S.card := lt_of_lt_of_le (by exact_mod_cast hdpos) ds
      dsimp [t]
      positivity
    nlinarith [mul_lt_mul_of_pos_right bad tpos, mul_nonneg hdpos.le ht]
  exact (not_lt_of_ge upper) (many S L D hn four single dense)

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2

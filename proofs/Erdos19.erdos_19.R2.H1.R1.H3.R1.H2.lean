import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos19.erdos_19.R2.H1.R1.H3.lean (author @Cameron-Lyons)
-- Everything below is copied verbatim from that merged proof, with its final theorem renamed
-- from OMA.solution to OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H3; this step adds the (n, b.card) list hypothesis to that statement.

/-!
# Erdős-Faber-Lovász for linear spaces with five large blocks

We prove `OMA.R_Erdos19_erdos_19_R2_H1_R1.H3`, establishing that every finite complete linear space
on `Fin n` with exactly five large blocks (blocks of cardinality at least 3) admits a proper
`n`-edge-coloring.

The proof works uniformly for all orders `n` via matching extension and Vizing's theorem
(`VizingCore.vizing_theorem`):
1. Given a proper `m`-coloring of the five large blocks with color supports `S c` and edge-disjoint
   matchings `M c` in the 2-edge complement graph avoiding `S c`, if every vertex `v` satisfies
   `m ≤ ∑_{B ∋ v} (|B| - 1) + cov M v`, then the remaining 2-edge graph has maximum degree at most
   `n - m - 1`, so `VizingCore.vizing_theorem` colors it with the remaining `n - m` colors.
2. Every 5-vertex intersection graph falls into one of four structural branches:
   - Two vertex-disjoint non-edges (`B₀ ∩ B₁ = ∅` and `B₂ ∩ B₃ = ∅`): `m = 3` matching construction.
   - Three pairwise disjoint blocks (`B₀, B₁, B₂`) with `B₃ ∩ B₄ ≠ ∅`: `m = 3` when
     `(B₃ ∪ B₄) \ (B₀ ∪ B₁ ∪ B₂)` is nonempty, else an explicit `m = 4` indexed family.
   - One disjoint pair (`B₀ ∩ B₁ = ∅`) and `{B₁, B₂, B₃, B₄}` forming `K₄`: 23 canonical core
     patterns solved uniformly by indexed matching families and circle factorizations (`m = 4`).
   - All five large blocks pairwise intersecting (`K₅`): 5 intersection types solved uniformly by
     indexed matching families and circle factorizations (`m = 5`).
-/

namespace E19H3Proof

open Finset
open scoped Classical

section MatchFramework

/-- A family of `m` edge-disjoint matchings of 2-edges in the complement of `H_large`,
with color `c` avoiding vertex set `S c`. -/
structure MatchFamily {n m : ℕ} (H_large : Finset (Finset (Fin n))) (S : Fin m → Finset (Fin n)) where
  M : Fin m → Finset (Finset (Fin n))
  card_two : ∀ c, ∀ e ∈ M c, e.card = 2
  not_sub : ∀ c, ∀ e ∈ M c, ∀ B ∈ H_large, ¬ e ⊆ B
  avoids : ∀ c, ∀ e ∈ M c, Disjoint e (S c)
  is_match : ∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂
  edge_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)

/-- Whether vertex `v` is covered by matching `c`. -/
def isMatched {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily H_large S) (c : Fin m) (v : Fin n) : Prop :=
  ∃ e ∈ F.M c, v ∈ e

/-- Number of matchings covering vertex `v`. -/
noncomputable def cov {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun c => isMatched F c v)).card

/-- The empty matching family. -/
def emptyMF {n m : ℕ} (H_large : Finset (Finset (Fin n))) (S : Fin m → Finset (Fin n)) :
    MatchFamily H_large S where
  M := fun _ => ∅
  card_two := by simp
  not_sub := by simp
  avoids := by simp
  is_match := by simp
  edge_disj := by simp

lemma isMatched_emptyMF {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (c : Fin m) (v : Fin n) : ¬ isMatched (emptyMF H_large S) c v := by
  rintro ⟨e, he, _⟩; exact notMem_empty e he

/-- Insert one 2-edge `{u, v}` into color `c` of a matching family. -/
noncomputable def addEdge {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : MatchFamily H_large S) (c : Fin m) (u v : Fin n)
    (huv : u ≠ v)
    (hnotB : ∀ B ∈ H_large, ¬ (u ∈ B ∧ v ∈ B))
    (huS : u ∉ S c) (hvS : v ∉ S c)
    (huF : ¬ isMatched F c u) (hvF : ¬ isMatched F c v)
    (hnew : ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c') :
    MatchFamily H_large S where
  M := Function.update F.M c (insert ({u, v} : Finset (Fin n)) (F.M c))
  card_two := by
    intro c' e he
    by_cases hc : c' = c
    · subst hc; simp only [Function.update_self, mem_insert] at he
      rcases he with rfl | he
      · exact card_pair huv
      · exact F.card_two c' e he
    · simp only [Function.update_of_ne hc] at he
      exact F.card_two c' e he
  not_sub := by
    intro c' e he B hB
    by_cases hc : c' = c
    · subst hc; simp only [Function.update_self, mem_insert] at he
      rcases he with rfl | he
      · intro hsub
        exact hnotB B hB ⟨hsub (by simp), hsub (by simp)⟩
      · exact F.not_sub c' e he B hB
    · simp only [Function.update_of_ne hc] at he
      exact F.not_sub c' e he B hB
  avoids := by
    intro c' e he
    by_cases hc : c' = c
    · subst hc; simp only [Function.update_self, mem_insert] at he
      rcases he with rfl | he
      · rw [disjoint_left]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact F.avoids c' e he
    · simp only [Function.update_of_ne hc] at he
      exact F.avoids c' e he
  is_match := by
    intro c' e₁ h₁ e₂ h₂ hne
    by_cases hc : c' = c
    · subst hc
      simp only [Function.update_self, mem_insert] at h₁ h₂
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact (hne rfl).elim
      · rw [disjoint_left]
        intro x hx hx2
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact huF ⟨e₂, h₂, hx2⟩
        · exact hvF ⟨e₂, h₂, hx2⟩
      · rw [disjoint_right]
        intro x hx hx1
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact huF ⟨e₁, h₁, hx1⟩
        · exact hvF ⟨e₁, h₁, hx1⟩
      · exact F.is_match c' e₁ h₁ e₂ h₂ hne
    · simp only [Function.update_of_ne hc] at h₁ h₂
      exact F.is_match c' e₁ h₁ e₂ h₂ hne
  edge_disj := by
    intro c₁ c₂ hne
    rw [disjoint_left]
    intro e h₁ h₂
    by_cases hc1 : c₁ = c
    · subst hc1
      have hc2 : c₂ ≠ c₁ := hne.symm
      simp only [Function.update_self, mem_insert] at h₁
      simp only [Function.update_of_ne hc2] at h₂
      rcases h₁ with rfl | h₁
      · exact hnew c₂ h₂
      · exact Finset.disjoint_left.mp (F.edge_disj c₁ c₂ hne) h₁ h₂
    · simp only [Function.update_of_ne hc1] at h₁
      by_cases hc2 : c₂ = c
      · subst hc2
        simp only [Function.update_self, mem_insert] at h₂
        rcases h₂ with rfl | h₂
        · exact hnew c₁ h₁
        · exact Finset.disjoint_left.mp (F.edge_disj c₁ c₂ hne) h₁ h₂
      · simp only [Function.update_of_ne hc2] at h₂
        exact Finset.disjoint_left.mp (F.edge_disj c₁ c₂ hne) h₁ h₂

lemma isMatched_addEdge_iff {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : MatchFamily H_large S) (c : Fin m) (u v : Fin n)
    (huv hnotB huS hvS huF hvF hnew) (c' : Fin m) (x : Fin n) :
    isMatched (addEdge F c u v huv hnotB huS hvS huF hvF hnew) c' x ↔
      isMatched F c' x ∨ (c' = c ∧ (x = u ∨ x = v)) := by
  unfold isMatched addEdge
  dsimp only
  by_cases hc : c' = c
  · subst hc
    simp only [Function.update_self, mem_insert, true_and]
    constructor
    · rintro ⟨e, rfl | he, hx⟩
      · simp only [mem_insert, mem_singleton] at hx; exact Or.inr hx
      · exact Or.inl ⟨e, he, hx⟩
    · rintro (⟨e, he, hx⟩ | hx | hx)
      · exact ⟨e, Or.inr he, hx⟩
      · exact ⟨({u, v} : Finset (Fin n)), Or.inl rfl, by simp [hx]⟩
      · exact ⟨({u, v} : Finset (Fin n)), Or.inl rfl, by simp [hx]⟩
  · simp [Function.update_of_ne hc, hc]

lemma cov_addEdge_mono {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : MatchFamily H_large S) (c : Fin m) (u v : Fin n)
    (huv hnotB huS hvS huF hvF hnew) (x : Fin n) :
    cov F x ≤ cov (addEdge F c u v huv hnotB huS hvS huF hvF hnew) x := by
  apply Finset.card_le_card
  intro c' hc'
  rw [mem_filter] at hc' ⊢
  refine ⟨hc'.1, (isMatched_addEdge_iff ..).mpr (Or.inl hc'.2)⟩

lemma cov_addEdge_left {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : MatchFamily H_large S) (c : Fin m) (u v : Fin n)
    (huv hnotB huS hvS huF hvF hnew) :
    cov (addEdge F c u v huv hnotB huS hvS huF hvF hnew) u = cov F u + 1 := by
  have hsub : (univ.filter (fun c' => isMatched (addEdge F c u v huv hnotB huS hvS huF hvF hnew) c' u)) =
      insert c (univ.filter (fun c' => isMatched F c' u)) := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_insert, isMatched_addEdge_iff]
    tauto
  rw [cov, cov, hsub, card_insert_of_notMem]
  simp [huF]

lemma cov_addEdge_right {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : MatchFamily H_large S) (c : Fin m) (u v : Fin n)
    (huv hnotB huS hvS huF hvF hnew) :
    cov (addEdge F c u v huv hnotB huS hvS huF hvF hnew) v = cov F v + 1 := by
  have hsub : (univ.filter (fun c' => isMatched (addEdge F c u v huv hnotB huS hvS huF hvF hnew) c' v)) =
      insert c (univ.filter (fun c' => isMatched F c' v)) := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_insert, isMatched_addEdge_iff]
    tauto
  rw [cov, cov, hsub, card_insert_of_notMem]
  simp [hvF]

/-- Union of two vertex-disjoint (per color) and edge-disjoint (globally) matching families. -/
noncomputable def unionMF {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F₁ F₂ : MatchFamily H_large S)
    (hvdisj : ∀ c v, ¬ (isMatched F₁ c v ∧ isMatched F₂ c v))
    (hedisj : ∀ c₁ c₂, Disjoint (F₁.M c₁) (F₂.M c₂)) :
    MatchFamily H_large S where
  M := fun c => F₁.M c ∪ F₂.M c
  card_two := fun c e he => by
    rcases mem_union.mp he with h | h
    · exact F₁.card_two c e h
    · exact F₂.card_two c e h
  not_sub := fun c e he B hB => by
    rcases mem_union.mp he with h | h
    · exact F₁.not_sub c e h B hB
    · exact F₂.not_sub c e h B hB
  avoids := fun c e he => by
    rcases mem_union.mp he with h | h
    · exact F₁.avoids c e h
    · exact F₂.avoids c e h
  is_match := fun c e₁ h₁ e₂ h₂ hne => by
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact F₁.is_match c e₁ h₁ e₂ h₂ hne
    · rw [disjoint_left]; intro x hx1 hx2; exact hvdisj c x ⟨⟨e₁, h₁, hx1⟩, ⟨e₂, h₂, hx2⟩⟩
    · rw [disjoint_left]; intro x hx1 hx2; exact hvdisj c x ⟨⟨e₂, h₂, hx2⟩, ⟨e₁, h₁, hx1⟩⟩
    · exact F₂.is_match c e₁ h₁ e₂ h₂ hne
  edge_disj := fun c₁ c₂ hne => by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨F₁.edge_disj c₁ c₂ hne, hedisj c₁ c₂⟩, ⟨(hedisj c₂ c₁).symm, F₂.edge_disj c₁ c₂ hne⟩⟩

lemma isMatched_unionMF_iff {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F₁ F₂ : MatchFamily H_large S) (hvdisj) (hedisj)
    (c : Fin m) (v : Fin n) :
    isMatched (unionMF F₁ F₂ hvdisj hedisj) c v ↔ isMatched F₁ c v ∨ isMatched F₂ c v := by
  unfold isMatched unionMF; dsimp only
  constructor
  · rintro ⟨e, he, hv⟩
    rcases mem_union.mp he with h | h
    · exact Or.inl ⟨e, h, hv⟩
    · exact Or.inr ⟨e, h, hv⟩
  · rintro (⟨e, h, hv⟩ | ⟨e, h, hv⟩)
    · exact ⟨e, mem_union_left _ h, hv⟩
    · exact ⟨e, mem_union_right _ h, hv⟩

lemma cov_unionMF {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F₁ F₂ : MatchFamily H_large S) (hvdisj) (hedisj)
    (v : Fin n) :
    cov (unionMF F₁ F₂ hvdisj hedisj) v = cov F₁ v + cov F₂ v := by
  unfold cov
  have hu : univ.filter (fun c => isMatched (unionMF F₁ F₂ hvdisj hedisj) c v) =
      univ.filter (fun c => isMatched F₁ c v) ∪ univ.filter (fun c => isMatched F₂ c v) := by
    ext c; simp [isMatched_unionMF_iff]
  rw [hu, card_union_of_disjoint]
  rw [disjoint_left]
  intro c h1 h2
  exact hvdisj c v ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩

/-- Vizing glue: if `colL` properly `m`-colors `H_large = L.filter (3 ≤ ·.card)` with supports
`S c` and `F` is a `MatchFamily H_large S` satisfying the vertex coverage bound
`∀ v, m ≤ (∑ B ∈ H_large.filter (v ∈ ·), (B.card - 1)) + cov F v`, then `L` is `n`-colorable. -/
theorem color_of_matchFamily {n m : ℕ} (hm : m ≤ n)
    (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (colL : Finset (Fin n) → Fin m)
    (hcolL : ∀ A ∈ L.filter (fun a => 3 ≤ a.card), ∀ B ∈ L.filter (fun a => 3 ≤ a.card),
      A ≠ B → (A ∩ B).Nonempty → colL A ≠ colL B)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ A ∈ L.filter (fun a => 3 ≤ a.card), A ⊆ S (colL A))
    (F : MatchFamily (L.filter (fun a => 3 ≤ a.card)) S)
    (hcov_deg : ∀ v : Fin n,
      m ≤ (∑ B ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun B => v ∈ B), (B.card - 1)) + cov F v) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let H_large := L.filter (fun a => 3 ≤ a.card)
  let G_rem := (L.filter (fun e => e.card = 2)).filter (fun e => ∀ c : Fin m, e ∉ F.M c)
  have hG2 : ∀ e ∈ G_rem, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hdeg : ∀ v : Fin n, (G_rem.filter (fun e => v ∈ e)).card + 1 ≤ n - m := by
    intro v
    let pairOther (e : Finset (Fin n)) : Fin n :=
      if h : (e.erase v).Nonempty then h.choose else v
    have hpairOther_spec : ∀ e : Finset (Fin n), e.card = 2 → v ∈ e →
        pairOther e ∈ e.erase v ∧ e = {v, pairOther e} := by
      intro e he2 hve
      have her : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, he2]
      have hne : (e.erase v).Nonempty := card_pos.mp (by omega)
      have hmem : pairOther e ∈ e.erase v := by
        dsimp only [pairOther]; rw [dif_pos hne]; exact hne.choose_spec
      refine ⟨hmem, ?_⟩
      obtain ⟨w, hw⟩ := card_eq_one.mp her
      have heq_w : pairOther e = w := mem_singleton.mp (hw ▸ hmem)
      rw [heq_w]
      ext z
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · have : z ∈ e.erase v := mem_erase.mpr ⟨hzv, hz⟩
          rw [hw] at this; exact Or.inr (mem_singleton.mp this)
      · rintro (rfl | rfl)
        · exact hve
        · exact (mem_erase.mp (hw ▸ mem_singleton_self z)).2
    let N_rem := (G_rem.filter (fun e => v ∈ e)).image pairOther
    let Mcov := (univ : Finset (Fin m)).filter (fun c => isMatched F c v)
    let pickM (c : Fin m) : Fin n :=
      if h : isMatched F c v then pairOther h.choose else v
    let N_M := Mcov.image pickM
    let Iv := H_large.filter (fun B => v ∈ B)
    let N_L := Iv.biUnion (fun B => B.erase v)
    have hN_rem_card : N_rem.card = (G_rem.filter (fun e => v ∈ e)).card := by
      apply card_image_of_injOn
      intro e₁ h₁ e₂ h₂ heq
      have h1G := (mem_filter.mp h₁).1
      have h1v := (mem_filter.mp h₁).2
      have h2G := (mem_filter.mp h₂).1
      have h2v := (mem_filter.mp h₂).2
      have s1 := (hpairOther_spec e₁ (hG2 e₁ h1G) h1v).2
      have s2 := (hpairOther_spec e₂ (hG2 e₂ h2G) h2v).2
      rw [s1, s2, heq]
    have hN_M_card : N_M.card = cov F v := by
      change (Mcov.image pickM).card = Mcov.card
      apply card_image_of_injOn
      intro c₁ h₁ c₂ h₂ heq
      have hm1 : isMatched F c₁ v := (mem_filter.mp h₁).2
      have hm2 : isMatched F c₂ v := (mem_filter.mp h₂).2
      dsimp only [pickM] at heq
      rw [dif_pos hm1, dif_pos hm2] at heq
      have s1 := (hpairOther_spec hm1.choose (F.card_two c₁ _ hm1.choose_spec.1) hm1.choose_spec.2).2
      have s2 := (hpairOther_spec hm2.choose (F.card_two c₂ _ hm2.choose_spec.1) hm2.choose_spec.2).2
      have he_eq : hm1.choose = hm2.choose := by rw [s1, s2, heq]
      by_contra hne
      exact Finset.disjoint_left.mp (F.edge_disj c₁ c₂ hne) hm1.choose_spec.1 (he_eq ▸ hm2.choose_spec.1)
    have hN_L_card : N_L.card = ∑ B ∈ Iv, (B.card - 1) := by
      rw [card_biUnion]
      · refine sum_congr rfl fun B hB => card_erase_of_mem (mem_filter.mp hB).2
      · intro B₁ h₁ B₂ h₂ hne
        rw [Function.onFun, disjoint_left]
        intro w hw1 hw2
        have hB1 := (mem_filter.mp h₁).1
        have hB2 := (mem_filter.mp h₂).1
        have hv1 := (mem_filter.mp h₁).2
        have hv2 := (mem_filter.mp h₂).2
        have hwv := (mem_erase.mp hw1).1
        have h1L := (mem_filter.mp hB1).1
        have h2L := (mem_filter.mp hB2).1
        have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hv1, hv2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩
        have h2c : 2 ≤ (B₁ ∩ B₂).card := by
          calc 2 = ({v, w} : Finset (Fin n)).card := (card_pair hwv.symm).symm
            _ ≤ (B₁ ∩ B₂).card := card_le_card hsub
        have h1c := hlin B₁ h1L B₂ h2L hne
        omega
    have hdisj_rem_M : Disjoint N_rem N_M := by
      rw [disjoint_left]
      intro w hw1 hw2
      obtain ⟨e, he, rfl⟩ := mem_image.mp hw1
      obtain ⟨c, hc, hce⟩ := mem_image.mp hw2
      have hmc : isMatched F c v := (mem_filter.mp hc).2
      dsimp only [pickM] at hce
      rw [dif_pos hmc] at hce
      have heG := (mem_filter.mp he).1
      have hev := (mem_filter.mp he).2
      have s1 := (hpairOther_spec e (hG2 e heG) hev).2
      have s2 := (hpairOther_spec hmc.choose (F.card_two c _ hmc.choose_spec.1) hmc.choose_spec.2).2
      have heeq : e = hmc.choose := by rw [s1, s2, ← hce]
      exact (mem_filter.mp heG).2 c (heeq ▸ hmc.choose_spec.1)
    have hdisj_rem_L : Disjoint N_rem N_L := by
      rw [disjoint_left]
      intro w hw1 hw2
      obtain ⟨e, he, rfl⟩ := mem_image.mp hw1
      obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw2
      have heG := (mem_filter.mp he).1
      have hev := (mem_filter.mp he).2
      have heL := (mem_filter.mp (mem_filter.mp heG).1).1
      have he2 := hG2 e heG
      have s1 := (hpairOther_spec e he2 hev).2
      have hBL := (mem_filter.mp (mem_filter.mp hB).1).1
      have hB3 := (mem_filter.mp (mem_filter.mp hB).1).2
      have hvB := (mem_filter.mp hB).2
      have hne : e ≠ B := fun h => by rw [h] at he2; omega
      have hsub : e ⊆ e ∩ B := by
        rw [s1]; intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨by simp, hvB⟩
        · exact mem_inter.mpr ⟨by simp, (mem_erase.mp hwB).2⟩
      have h2c : 2 ≤ (e ∩ B).card := he2 ▸ card_le_card hsub
      have h1c := hlin e heL B hBL hne
      omega
    have hdisj_M_L : Disjoint N_M N_L := by
      rw [disjoint_left]
      intro w hw1 hw2
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hw1
      obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw2
      have hmc : isMatched F c v := (mem_filter.mp hc).2
      dsimp only [pickM] at hwB
      rw [dif_pos hmc] at hwB
      have s2 := (hpairOther_spec hmc.choose (F.card_two c _ hmc.choose_spec.1) hmc.choose_spec.2).2
      have hsub : hmc.choose ⊆ B := by
        rw [s2]; intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_filter.mp hB).2
        · exact (mem_erase.mp hwB).2
      exact F.not_sub c _ hmc.choose_spec.1 B (mem_filter.mp hB).1 hsub
    have hsub_erase : N_rem ∪ N_M ∪ N_L ⊆ univ.erase v := by
      intro w hw
      simp only [mem_union] at hw
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rcases hw with (hw | hw) | hw
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hw
        exact (mem_erase.mp (hpairOther_spec e (hG2 e (mem_filter.mp he).1) (mem_filter.mp he).2).1).1
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
        have hmc : isMatched F c v := (mem_filter.mp hc).2
        dsimp only [pickM]; rw [dif_pos hmc]
        exact (mem_erase.mp (hpairOther_spec hmc.choose (F.card_two c _ hmc.choose_spec.1) hmc.choose_spec.2).1).1
      · obtain ⟨B, _, hwB⟩ := mem_biUnion.mp hw
        exact (mem_erase.mp hwB).1
    have hcard_union : (N_rem ∪ N_M ∪ N_L).card = N_rem.card + N_M.card + N_L.card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_rem_L, hdisj_M_L⟩),
        card_union_of_disjoint hdisj_rem_M]
    have hle_n : N_rem.card + N_M.card + N_L.card ≤ n - 1 := by
      calc N_rem.card + N_M.card + N_L.card = (N_rem ∪ N_M ∪ N_L).card := hcard_union.symm
        _ ≤ (univ.erase v).card := card_le_card hsub_erase
        _ = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hcov_v := hcov_deg v
    have hnpos : 1 ≤ n := by have := v.2; omega
    rw [hN_rem_card, hN_M_card, hN_L_card] at hle_n
    dsimp only [Iv, H_large] at hle_n
    omega
  obtain ⟨colR, hcolR_prop, hcolR_full⟩ := OptMCVC.VizingCore.vizing_theorem (k := n - m) hG2
    (fun v => by convert hdeg v using 3; apply Finset.filter_congr_decidable)
  have hcolR_some : ∀ e ∈ G_rem, (colR e).isSome := fun e he => by
    have hmem : e ∈ G_rem.filter (fun e => (colR e).isSome) := by
      have h1 := hcolR_full ▸ he
      convert h1 using 1
      apply Finset.filter_congr_decidable
    exact (mem_filter.mp hmem).2
  let col : L → Fin n := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(colL e.1).1, by have := (colL e.1).2; omega⟩
    else if hM : ∃ c : Fin m, e.1 ∈ F.M c then
      ⟨(Classical.choose hM).1, by have := (Classical.choose hM).2; omega⟩
    else
      have heG : e.1 ∈ G_rem := mem_filter.mpr ⟨mem_filter.mpr ⟨e.2, by
        have := hsize e.1 e.2; omega⟩, fun c hc => hM ⟨c, hc⟩⟩
      ⟨m + ((colR e.1).get (hcolR_some e.1 heG)).1, by
        have := ((colR e.1).get (hcolR_some e.1 heG)).2; omega⟩
  refine ⟨col, ?_⟩
  intro A B hne ⟨v, hvAB⟩ heq
  have hvA : v ∈ A.1 := (mem_inter.mp hvAB).1
  have hvB : v ∈ B.1 := (mem_inter.mp hvAB).2
  have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card
  · rw [dif_pos hA3] at hval
    by_cases hB3 : 3 ≤ B.1.card
    · rw [dif_pos hB3] at hval
      exact hcolL A.1 (mem_filter.mpr ⟨A.2, hA3⟩) B.1 (mem_filter.mpr ⟨B.2, hB3⟩) hne_val ⟨v, hvAB⟩ (Fin.ext hval)
    · rw [dif_neg hB3] at hval
      by_cases hBM : ∃ c : Fin m, B.1 ∈ F.M c
      · rw [dif_pos hBM] at hval
        have hc : colL A.1 = Classical.choose hBM := Fin.ext hval
        have hvS : v ∈ S (Classical.choose hBM) := hc ▸ hS A.1 (mem_filter.mpr ⟨A.2, hA3⟩) hvA
        exact Finset.disjoint_left.mp (F.avoids _ _ (Classical.choose_spec hBM)) hvB hvS
      · rw [dif_neg hBM] at hval
        have := (colL A.1).2
        dsimp at hval; omega
  · rw [dif_neg hA3] at hval
    by_cases hAM : ∃ c : Fin m, A.1 ∈ F.M c
    · rw [dif_pos hAM] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hc : Classical.choose hAM = colL B.1 := Fin.ext hval
        have hvS : v ∈ S (Classical.choose hAM) := hc.symm ▸ hS B.1 (mem_filter.mpr ⟨B.2, hB3⟩) hvB
        exact Finset.disjoint_left.mp (F.avoids _ _ (Classical.choose_spec hAM)) hvA hvS
      · rw [dif_neg hB3] at hval
        by_cases hBM : ∃ c : Fin m, B.1 ∈ F.M c
        · rw [dif_pos hBM] at hval
          have hc : Classical.choose hAM = Classical.choose hBM := Fin.ext hval
          have hBmem : B.1 ∈ F.M (Classical.choose hAM) := hc ▸ Classical.choose_spec hBM
          exact Finset.disjoint_left.mp (F.is_match _ _ (Classical.choose_spec hAM) _ hBmem hne_val) hvA hvB
        · rw [dif_neg hBM] at hval
          have := (Classical.choose hAM).2
          dsimp at hval; omega
    · rw [dif_neg hAM] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have := (colL B.1).2
        dsimp at hval; omega
      · rw [dif_neg hB3] at hval
        by_cases hBM : ∃ c : Fin m, B.1 ∈ F.M c
        · rw [dif_pos hBM] at hval
          have := (Classical.choose hBM).2
          dsimp at hval; omega
        · rw [dif_neg hBM] at hval
          have hAG : A.1 ∈ G_rem := mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩,
            fun c hc => hAM ⟨c, hc⟩⟩
          have hBG : B.1 ∈ G_rem := mem_filter.mpr ⟨mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩,
            fun c hc => hBM ⟨c, hc⟩⟩
          have hAsome : (colR A.1).isSome := hcolR_some A.1 hAG
          have hBsome : (colR B.1).isSome := hcolR_some B.1 hBG
          dsimp at hval
          have hceq : (colR A.1).get hAsome = (colR B.1).get hBsome := Fin.ext (by omega)
          have hdisj := hcolR_prop.2 A.1 B.1 ((colR A.1).get hAsome)
            (Option.some_get hAsome).symm (hceq ▸ (Option.some_get hBsome).symm) hne_val
          exact Finset.disjoint_left.mp hdisj hvA hvB

end MatchFramework

section CircleFactorization

/-- Helper: `x ∈ insert a s` when `x = a`. -/
lemma mem_insert_self_of_eq {α : Type*} [DecidableEq α] {x a : α} {s : Finset α} (h : x = a) :
    x ∈ insert a s := h ▸ mem_insert_self a s

/-- Circle-method near-perfect matchings on `Fin z` for odd `z ≥ m`:
matching `c` pairs `(c + 1 + j) % z` with `(c + z - 1 - j) % z` for `j < (z - 1) / 2`,
leaving only vertex `c` uncovered. -/
noncomputable def circleOddMatch {z m : ℕ} (hodd : z % 2 = 1) (hmz : m ≤ z) (c : Fin m) :
    Finset (Finset (Fin z)) :=
  (Finset.range ((z - 1) / 2)).image (fun j =>
    ({⟨(c.1 + 1 + j) % z, Nat.mod_lt _ (by omega)⟩,
      ⟨(c.1 + z - 1 - j) % z, Nat.mod_lt _ (by omega)⟩} : Finset (Fin z)))

lemma circleOddMatch_props {z m : ℕ} (hodd : z % 2 = 1) (hmz : m ≤ z) :
    (∀ c, ∀ e ∈ circleOddMatch hodd hmz c, e.card = 2) ∧
    (∀ c, ∀ e₁ ∈ circleOddMatch hodd hmz c, ∀ e₂ ∈ circleOddMatch hodd hmz c,
      e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (circleOddMatch hodd hmz c₁) (circleOddMatch hodd hmz c₂)) ∧
    (∀ c (x : Fin z), (∃ e ∈ circleOddMatch hodd hmz c, x ∈ e) ↔ x.1 ≠ c.1) := by
  have hzpos : 0 < z := by omega
  have hsum_mod : ∀ (c : Fin m) (j : ℕ), j < (z - 1) / 2 →
      ((c.1 + 1 + j) % z + (c.1 + z - 1 - j) % z) % z = (2 * c.1) % z := by
    intro c j hj
    rw [← Nat.add_mod]
    have h1 : c.1 + 1 + j + (c.1 + z - 1 - j) = 2 * c.1 + z := by omega
    rw [h1, Nat.add_mod_right]
  have hne_end : ∀ (c : Fin m) (j : ℕ), j < (z - 1) / 2 →
      (c.1 + 1 + j) % z ≠ (c.1 + z - 1 - j) % z := by
    intro c j hj heq
    have h2 : (2 * ((c.1 + 1 + j) % z)) % z = (2 * c.1) % z := by
      have := hsum_mod c j hj
      rw [← heq, ← two_mul] at this
      exact this
    have h3 : (2 * (c.1 + 1 + j)) % z = (2 * c.1) % z := by
      rw [Nat.mul_mod, Nat.mod_mod] at h2
      rw [Nat.mul_mod]
      exact h2
    have h4 : (2 * c.1 + (2 * j + 2)) % z = (2 * c.1 + 0) % z := by
      simpa [show 2 * (c.1 + 1 + j) = 2 * c.1 + (2 * j + 2) by omega] using h3
    have h5 : (2 * j + 2) % z = 0 := by
      have hsub := Nat.modEq_iff_dvd.mp h4
      have h6 : (z : ℤ) ∣ -((2 * j + 2 : ℕ) : ℤ) := by
        simpa [Nat.cast_add] using hsub
      have h7 : z ∣ 2 * j + 2 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h6)
      exact Nat.mod_eq_zero_of_dvd h7
    have hlt : 2 * j + 2 < z := by omega
    rw [Nat.mod_eq_of_lt hlt] at h5
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    exact card_pair (fun h => hne_end c j (mem_range.mp hj) (congrArg Fin.val h))
  · intro c e₁ h₁ e₂ h₂ hne
    obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp h₁
    obtain ⟨j₂, hj₂, rfl⟩ := mem_image.mp h₂
    have hj1lt := mem_range.mp hj₁
    have hj2lt := mem_range.mp hj₂
    have hne_j : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    rw [disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    have hv1 : x.1 = (c.1 + 1 + j₁) % z ∨ x.1 = (c.1 + z - 1 - j₁) % z := by
      rcases hx₁ with rfl | rfl <;> simp
    have hv2 : x.1 = (c.1 + 1 + j₂) % z ∨ x.1 = (c.1 + z - 1 - j₂) % z := by
      rcases hx₂ with rfl | rfl <;> simp
    have hmod_eq : ∀ a b : ℕ, a < z → b < z → (c.1 + a) % z = (c.1 + b) % z → a = b := by
      intro a b ha hb h
      have hd := Nat.modEq_iff_dvd.mp h
      have hsub : (z : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
        have : ((c.1 + b : ℕ) : ℤ) - ((c.1 + a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by push_cast; ring
        rwa [this] at hd
      obtain ⟨k, hk⟩ := hsub
      have : k = 0 := by nlinarith
      subst this; omega
    have hrewrite : ∀ j < (z - 1) / 2, (c.1 + z - 1 - j) % z = (c.1 + (z - 1 - j)) % z := by
      intro j hj; congr 1; omega
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
    · have := hmod_eq (1 + j₁) (1 + j₂) (by omega) (by omega) (by
        rw [show c.1 + (1 + j₁) = c.1 + 1 + j₁ by omega,
            show c.1 + (1 + j₂) = c.1 + 1 + j₂ by omega, ← h1, ← h2])
      omega
    · rw [hrewrite j₂ hj2lt] at h2
      have := hmod_eq (1 + j₁) (z - 1 - j₂) (by omega) (by omega) (by
        rw [show c.1 + (1 + j₁) = c.1 + 1 + j₁ by omega, ← h1, ← h2])
      omega
    · rw [hrewrite j₁ hj1lt] at h1
      have := hmod_eq (z - 1 - j₁) (1 + j₂) (by omega) (by omega) (by
        rw [show c.1 + (1 + j₂) = c.1 + 1 + j₂ by omega, ← h1, ← h2])
      omega
    · rw [hrewrite j₁ hj1lt] at h1; rw [hrewrite j₂ hj2lt] at h2
      have := hmod_eq (z - 1 - j₁) (z - 1 - j₂) (by omega) (by omega) (by rw [← h1, ← h2])
      omega
  · intro c₁ c₂ hne
    rw [disjoint_left]
    intro e h₁ h₂
    obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp h₁
    obtain ⟨j₂, hj₂, heq⟩ := mem_image.mp h₂
    have hj1lt := mem_range.mp hj₁
    have hj2lt := mem_range.mp hj₂
    have hpair_sum : ∀ a b : Fin z, a ≠ b → ({a, b} : Finset (Fin z)).sum Fin.val = a.1 + b.1 :=
      fun a b hab => Finset.sum_pair hab
    have hs1 := hpair_sum ⟨(c₁.1 + 1 + j₁) % z, Nat.mod_lt _ hzpos⟩
      ⟨(c₁.1 + z - 1 - j₁) % z, Nat.mod_lt _ hzpos⟩ (fun h => hne_end c₁ j₁ hj1lt (congrArg Fin.val h))
    have hs2 := hpair_sum ⟨(c₂.1 + 1 + j₂) % z, Nat.mod_lt _ hzpos⟩
      ⟨(c₂.1 + z - 1 - j₂) % z, Nat.mod_lt _ hzpos⟩ (fun h => hne_end c₂ j₂ hj2lt (congrArg Fin.val h))
    have hsum_eq : (c₁.1 + 1 + j₁) % z + (c₁.1 + z - 1 - j₁) % z =
        (c₂.1 + 1 + j₂) % z + (c₂.1 + z - 1 - j₂) % z := by
      have := congrArg (fun s : Finset (Fin z) => s.sum Fin.val) heq
      rw [hs1, hs2] at this; exact this.symm
    have hmod : (2 * c₁.1) % z = (2 * c₂.1) % z := by
      rw [← hsum_mod c₁ j₁ hj1lt, ← hsum_mod c₂ j₂ hj2lt, hsum_eq]
    have hd := Nat.modEq_iff_dvd.mp hmod
    have hsub : (z : ℤ) ∣ 2 * ((c₂.1 : ℤ) - (c₁.1 : ℤ)) := by
      have : ((2 * c₂.1 : ℕ) : ℤ) - ((2 * c₁.1 : ℕ) : ℤ) = 2 * ((c₂.1 : ℤ) - (c₁.1 : ℤ)) := by push_cast; ring
      rwa [this] at hd
    have hcop : IsCoprime (z : ℤ) 2 := by
      have : Nat.Coprime z 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hodd
      exact Nat.isCoprime_iff_coprime.mpr this
    have hd2 : (z : ℤ) ∣ (c₂.1 : ℤ) - (c₁.1 : ℤ) := hcop.dvd_of_dvd_mul_left hsub
    obtain ⟨k, hk⟩ := hd2
    have hk0 : k = 0 := by nlinarith [c₁.2, c₂.2]
    subst hk0
    exact hne (Fin.ext (by omega))
  · intro c x
    constructor
    · rintro ⟨e, he, hx⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      have hjlt := mem_range.mp hj
      simp only [mem_insert, mem_singleton] at hx
      intro hxc
      have hmod_eq : ∀ a : ℕ, 0 < a → a < z → (c.1 + a) % z ≠ c.1 % z := by
        intro a ha1 ha2 h
        have hd := Nat.modEq_iff_dvd.mp h
        have hsub : (z : ℤ) ∣ -(a : ℤ) := by
          have : (c.1 : ℤ) - ((c.1 + a : ℕ) : ℤ) = -(a : ℤ) := by push_cast; ring
          rwa [this] at hd
        have : z ∣ a := Int.natCast_dvd_natCast.mp (dvd_neg.mp hsub)
        have := Nat.le_of_dvd ha1 this
        omega
      rcases hx with rfl | rfl
      · dsimp only at hxc
        exact hmod_eq (1 + j) (by omega) (by omega) (by
          rw [show c.1 + (1 + j) = c.1 + 1 + j by omega, hxc, Nat.mod_eq_of_lt (by omega)])
      · dsimp only at hxc
        exact hmod_eq (z - 1 - j) (by omega) (by omega) (by
          rw [show c.1 + (z - 1 - j) = c.1 + z - 1 - j by omega, hxc, Nat.mod_eq_of_lt (by omega)])
    · intro hne
      let d := (x.1 + z - c.1) % z
      have hdpos : 0 < d := by
        dsimp only [d]
        by_contra h0
        have h0' : (x.1 + z - c.1) % z = 0 := by omega
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0'
        have hxlt := x.2
        have hclt : c.1 < z := by omega
        have hsub : x.1 + z - c.1 + c.1 = x.1 + z := by omega
        have : q = 1 := by nlinarith
        subst this; omega
      have hdlt : d < z := Nat.mod_lt _ hzpos
      have hxd : (c.1 + d) % z = x.1 := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : c.1 + (x.1 + z - c.1) = x.1 + z := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      by_cases hle : d ≤ (z - 1) / 2
      · refine ⟨{⟨(c.1 + 1 + (d - 1)) % z, Nat.mod_lt _ hzpos⟩,
            ⟨(c.1 + z - 1 - (d - 1)) % z, Nat.mod_lt _ hzpos⟩},
          mem_image.mpr ⟨d - 1, mem_range.mpr (by omega), rfl⟩, ?_⟩
        apply mem_insert_self_of_eq
        apply Fin.ext
        dsimp only
        rw [show c.1 + 1 + (d - 1) = c.1 + d by omega, hxd]
      · refine ⟨{⟨(c.1 + 1 + (z - 1 - d)) % z, Nat.mod_lt _ hzpos⟩,
            ⟨(c.1 + z - 1 - (z - 1 - d)) % z, Nat.mod_lt _ hzpos⟩},
          mem_image.mpr ⟨z - 1 - d, mem_range.mpr (by omega), rfl⟩, ?_⟩
        apply mem_insert_of_mem
        rw [mem_singleton]
        apply Fin.ext
        dsimp only
        rw [show c.1 + z - 1 - (z - 1 - d) = c.1 + d by omega, hxd]

/-- Circle-method perfect matchings on `Fin z` for even `z ≥ m + 1`. -/
noncomputable def circleEvenMatch {z m : ℕ} (heven : z % 2 = 0) (hmz : m + 1 ≤ z) (c : Fin m) :
    Finset (Finset (Fin z)) :=
  have hodd : (z - 1) % 2 = 1 := by omega
  have hmz' : m ≤ z - 1 := by omega
  let emb : Fin (z - 1) ↪ Fin z := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  insert ({⟨c.1, by omega⟩, ⟨z - 1, by omega⟩} : Finset (Fin z))
    ((circleOddMatch hodd hmz' c).image (Finset.map emb))

lemma circleEvenMatch_props {z m : ℕ} (heven : z % 2 = 0) (hmz : m + 1 ≤ z) :
    (∀ c, ∀ e ∈ circleEvenMatch heven hmz c, e.card = 2) ∧
    (∀ c, ∀ e₁ ∈ circleEvenMatch heven hmz c, ∀ e₂ ∈ circleEvenMatch heven hmz c,
      e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (circleEvenMatch heven hmz c₁) (circleEvenMatch heven hmz c₂)) ∧
    (∀ c (x : Fin z), ∃ e ∈ circleEvenMatch heven hmz c, x ∈ e) := by
  have hodd : (z - 1) % 2 = 1 := by omega
  have hmz' : m ≤ z - 1 := by omega
  let emb : Fin (z - 1) ↪ Fin z := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  obtain ⟨h2, hm, hd, hcov⟩ := circleOddMatch_props hodd hmz'
  have hnot_last : ∀ c, ∀ e ∈ (circleOddMatch hodd hmz' c).image (Finset.map emb),
      (⟨z - 1, by omega⟩ : Fin z) ∉ e := by
    intro c e he hmem
    obtain ⟨e', _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, hy⟩ := mem_map.mp hmem
    have hy2 := y.2
    have := congrArg Fin.val hy
    change y.1 = z - 1 at this; omega
  have hnot_c : ∀ c, ∀ e ∈ (circleOddMatch hodd hmz' c).image (Finset.map emb),
      (⟨c.1, by omega⟩ : Fin z) ∉ e := by
    intro c e he hmem
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, hyeq⟩ := mem_map.mp hmem
    have hval : y.1 = c.1 := congrArg Fin.val hyeq
    exact ((hcov c y).mp ⟨e', he', hy⟩) hval
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e he
    rcases mem_insert.mp he with rfl | he
    · exact card_pair (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · obtain ⟨e', he', rfl⟩ := mem_image.mp he
      rw [card_map]; exact h2 c e' he'
  · intro c e₁ h₁ e₂ h₂ hne
    rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
    · exact (hne rfl).elim
    · rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact hnot_c c e₂ h₂ hx2
      · exact hnot_last c e₂ h₂ hx2
    · rw [disjoint_right]; intro x hx2 hx1
      simp only [mem_insert, mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · exact hnot_c c e₁ h₁ hx1
      · exact hnot_last c e₁ h₁ hx1
    · obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
      obtain ⟨e₂', he₂', rfl⟩ := mem_image.mp h₂
      have hne' : e₁' ≠ e₂' := fun h => hne (by subst h; rfl)
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨y₁, hy1, rfl⟩ := mem_map.mp hx1
      obtain ⟨y₂, hy2, heqy⟩ := mem_map.mp hx2
      have := emb.injective heqy; subst this
      exact Finset.disjoint_left.mp (hm c e₁' he₁' e₂' he₂' hne') hy1 hy2
  · intro c₁ c₂ hne
    rw [disjoint_left]; intro e h₁ h₂
    rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with h₂ | h₂
    · have hc1 : (⟨c₁.1, by omega⟩ : Fin z) ∈ ({⟨c₂.1, by omega⟩, ⟨z - 1, by omega⟩} : Finset (Fin z)) := by
        rw [← h₂]; exact mem_insert_self _ _
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at hc1
      rcases hc1 with h | h
      · exact hne (Fin.ext h)
      · omega
    · exact hnot_last c₂ _ h₂ (by simp)
    · subst h₂; exact hnot_last c₁ _ h₁ (by simp)
    · obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
      obtain ⟨e₂', he₂', heq⟩ := mem_image.mp h₂
      have : e₁' = e₂' := Finset.map_injective emb heq.symm
      subst this
      exact Finset.disjoint_left.mp (hd c₁ c₂ hne) he₁' he₂'
  · intro c x
    by_cases hx : x.1 = z - 1
    · refine ⟨{⟨c.1, by omega⟩, ⟨z - 1, by omega⟩}, mem_insert_self _ _, ?_⟩
      apply mem_insert_of_mem; rw [mem_singleton]; exact Fin.ext hx
    · by_cases hxc : x.1 = c.1
      · refine ⟨{⟨c.1, by omega⟩, ⟨z - 1, by omega⟩}, mem_insert_self _ _, ?_⟩
        exact mem_insert_self_of_eq (Fin.ext hxc)
      · let y : Fin (z - 1) := ⟨x.1, by omega⟩
        obtain ⟨e', he', hy⟩ := (hcov c y).mpr hxc
        refine ⟨e'.map emb, mem_insert_of_mem (mem_image_of_mem _ he'), ?_⟩
        exact mem_map.mpr ⟨y, hy, Fin.ext rfl⟩

/-- Extend a matching family on `V \ Z` to cover all of `Z` when `z ≥ m` is odd or `z ≥ m + 1` is even.
For odd `z ≥ m`, each color `c` pairs its unique uncovered `Z`-vertex with a supplied free vertex `w c ∈ V \ (Z ∪ S c)`. -/
noncomputable def circleZFamily {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n)) (Z : Finset (Fin n))
    (hZ_disj_B : ∀ B ∈ H_large, Disjoint Z B)
    (hZ_disj_S : ∀ c, Disjoint Z (S c))
    (w : Fin m → Fin n)
    (hw_notZ : ∀ c, w c ∉ Z)
    (hw_notS : ∀ c, w c ∉ S c)
    (hbig : (Z.card % 2 = 1 ∧ m ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ m + 1 ≤ Z.card)) :
    { F : MatchFamily H_large S //
      (∀ v ∈ Z, ∀ c, isMatched F c v) ∧
      (∀ c v, v ∉ Z → isMatched F c v → Z.card % 2 = 1 ∧ v = w c) ∧
      (∀ c, ∀ e ∈ F.M c, ∃ x ∈ e, x ∈ Z) } := by
  let z := Z.card
  let ez : Fin z ↪ Fin n := Z.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hez_mem : ∀ i : Fin z, ez i ∈ Z := fun i => (Z.equivFin.symm i).2
  have hez_surj : ∀ v ∈ Z, ∃ i : Fin z, ez i = v := fun v hv =>
    ⟨Z.equivFin ⟨v, hv⟩, congrArg Subtype.val (Z.equivFin.symm_apply_apply ⟨v, hv⟩)⟩
  by_cases hodd : Z.card % 2 = 1
  · have hmz : m ≤ z := by rcases hbig with ⟨_, h⟩ | ⟨he, _⟩; exact h; omega
    obtain ⟨h2, hm, hd, hcov⟩ := circleOddMatch_props hodd hmz
    let M : Fin m → Finset (Finset (Fin n)) := fun c =>
      insert ({ez ⟨c.1, by omega⟩, w c} : Finset (Fin n))
        ((circleOddMatch hodd hmz c).image (Finset.map ez))
    have hnot_nonZ_img : ∀ c, ∀ e ∈ (circleOddMatch hodd hmz c).image (Finset.map ez), ∀ x ∈ e, x ∈ Z := by
      intro c e he x hx
      obtain ⟨e', _, rfl⟩ := mem_image.mp he
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hez_mem i
    have hnot_w_img : ∀ c, ∀ e ∈ (circleOddMatch hodd hmz c).image (Finset.map ez), w c ∉ e :=
      fun c e he hw => hw_notZ c (hnot_nonZ_img c e he (w c) hw)
    have hnot_c_img : ∀ c, ∀ e ∈ (circleOddMatch hodd hmz c).image (Finset.map ez),
        ez ⟨c.1, by omega⟩ ∉ e := by
      intro c e he hmem
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      obtain ⟨i, hi, heqi⟩ := mem_map.mp hmem
      have : i = ⟨c.1, by omega⟩ := ez.injective heqi
      rw [this] at hi
      exact (hcov c ⟨c.1, by omega⟩).mp ⟨e', he', hi⟩ rfl
    let F : MatchFamily H_large S := {
      M := M
      card_two := fun c e he => by
        rcases mem_insert.mp he with rfl | he
        · exact card_pair (fun h => hw_notZ c (h ▸ hez_mem _))
        · obtain ⟨e', he', rfl⟩ := mem_image.mp he
          rw [card_map]; exact h2 c e' he'
      not_sub := fun c e he B hB hsub => by
        rcases mem_insert.mp he with rfl | he
        · exact Finset.disjoint_left.mp (hZ_disj_B B hB) (hez_mem ⟨c.1, by omega⟩) (hsub (by simp))
        · obtain ⟨e', he', rfl⟩ := mem_image.mp he
          obtain ⟨i, hi⟩ := card_pos.mp (by rw [h2 c e' he']; omega)
          exact Finset.disjoint_left.mp (hZ_disj_B B hB) (hez_mem i) (hsub (mem_map_of_mem ez hi))
      avoids := fun c e he => by
        rcases mem_insert.mp he with rfl | he
        · rw [disjoint_left]; intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.disjoint_left.mp (hZ_disj_S c) (hez_mem _)
          · exact hw_notS c
        · obtain ⟨e', _, rfl⟩ := mem_image.mp he
          rw [disjoint_left]; intro x hx
          obtain ⟨i, _, rfl⟩ := mem_map.mp hx
          exact Finset.disjoint_left.mp (hZ_disj_S c) (hez_mem i)
      is_match := fun c e₁ h₁ e₂ h₂ hne => by
        rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact hnot_c_img c e₂ h₂ hx2
          · exact hnot_w_img c e₂ h₂ hx2
        · rw [disjoint_right]; intro x hx2 hx1
          simp only [mem_insert, mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact hnot_c_img c e₁ h₁ hx1
          · exact hnot_w_img c e₁ h₁ hx1
        · obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
          obtain ⟨e₂', he₂', rfl⟩ := mem_image.mp h₂
          have hne' : e₁' ≠ e₂' := fun h => hne (by subst h; rfl)
          rw [disjoint_left]; intro x hx1 hx2
          obtain ⟨i₁, hi1, rfl⟩ := mem_map.mp hx1
          obtain ⟨i₂, hi2, heqi⟩ := mem_map.mp hx2
          have := ez.injective heqi; subst this
          exact Finset.disjoint_left.mp (hm c e₁' he₁' e₂' he₂' hne') hi1 hi2
      edge_disj := fun c₁ c₂ hne => by
        rw [disjoint_left]; intro e h₁ h₂
        rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with h₂ | h₂
        · have hmem : ez ⟨c₁.1, by omega⟩ ∈ ({ez ⟨c₂.1, by omega⟩, w c₂} : Finset (Fin n)) := by
            rw [← h₂]; exact mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact hne (Fin.ext (by simpa [Fin.ext_iff] using ez.injective h))
          · exact hw_notZ c₂ (h ▸ hez_mem ⟨c₁.1, by omega⟩)
        · exact hw_notZ c₁ (hnot_nonZ_img c₂ _ h₂ (w c₁) (by simp))
        · subst h₂; exact hw_notZ c₂ (hnot_nonZ_img c₁ _ h₁ (w c₂) (by simp))
        · obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
          obtain ⟨e₂', he₂', heq⟩ := mem_image.mp h₂
          have := Finset.map_injective ez heq.symm; subst this
          exact Finset.disjoint_left.mp (hd c₁ c₂ hne) he₁' he₂'
    }
    refine ⟨F, ?_, ?_, ?_⟩
    · intro v hv c
      obtain ⟨i, rfl⟩ := hez_surj v hv
      by_cases hic : i.1 = c.1
      · refine ⟨{ez ⟨c.1, by omega⟩, w c}, mem_insert_self _ _, ?_⟩
        exact mem_insert_self_of_eq (congrArg ez (Fin.ext hic))
      · obtain ⟨e', he', hi⟩ := (hcov c i).mpr hic
        exact ⟨e'.map ez, mem_insert_of_mem (mem_image_of_mem _ he'), mem_map_of_mem ez hi⟩
    · intro c v hvZ ⟨e, he, hve⟩
      rcases mem_insert.mp he with rfl | he
      · simp only [mem_insert, mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact (hvZ (hez_mem _)).elim
        · exact ⟨hodd, rfl⟩
      · obtain ⟨e', _, rfl⟩ := mem_image.mp he
        obtain ⟨i, _, rfl⟩ := mem_map.mp hve
        exact (hvZ (hez_mem i)).elim
    · intro c e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨ez ⟨c.1, by omega⟩, by simp, hez_mem _⟩
      · obtain ⟨e', he', rfl⟩ := mem_image.mp he
        obtain ⟨i, hi⟩ := card_pos.mp (by rw [h2 c e' he']; omega)
        exact ⟨ez i, mem_map_of_mem ez hi, hez_mem i⟩
  · have heven : Z.card % 2 = 0 := by omega
    have hmz : m + 1 ≤ z := by rcases hbig with ⟨ho, _⟩ | ⟨_, h⟩; omega; exact h
    obtain ⟨h2, hm, hd, hcov⟩ := circleEvenMatch_props heven hmz
    let F : MatchFamily H_large S := {
      M := fun c => (circleEvenMatch heven hmz c).image (Finset.map ez)
      card_two := fun c e he => by
        obtain ⟨e', he', rfl⟩ := mem_image.mp he
        rw [card_map]; exact h2 c e' he'
      not_sub := fun c e he B hB hsub => by
        obtain ⟨e', he', rfl⟩ := mem_image.mp he
        obtain ⟨i, hi⟩ := card_pos.mp (by rw [h2 c e' he']; omega)
        exact Finset.disjoint_left.mp (hZ_disj_B B hB) (hez_mem i) (hsub (mem_map_of_mem ez hi))
      avoids := fun c e he => by
        obtain ⟨e', _, rfl⟩ := mem_image.mp he
        rw [disjoint_left]; intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact Finset.disjoint_left.mp (hZ_disj_S c) (hez_mem i)
      is_match := fun c e₁ h₁ e₂ h₂ hne => by
        obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
        obtain ⟨e₂', he₂', rfl⟩ := mem_image.mp h₂
        have hne' : e₁' ≠ e₂' := fun h => hne (by subst h; rfl)
        rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i₁, hi1, rfl⟩ := mem_map.mp hx1
        obtain ⟨i₂, hi2, heqi⟩ := mem_map.mp hx2
        have := ez.injective heqi; subst this
        exact Finset.disjoint_left.mp (hm c e₁' he₁' e₂' he₂' hne') hi1 hi2
      edge_disj := fun c₁ c₂ hne => by
        rw [disjoint_left]; intro e h₁ h₂
        obtain ⟨e₁', he₁', rfl⟩ := mem_image.mp h₁
        obtain ⟨e₂', he₂', heq⟩ := mem_image.mp h₂
        have := Finset.map_injective ez heq.symm; subst this
        exact Finset.disjoint_left.mp (hd c₁ c₂ hne) he₁' he₂'
    }
    refine ⟨F, ?_, ?_, ?_⟩
    · intro v hv c
      obtain ⟨i, rfl⟩ := hez_surj v hv
      obtain ⟨e', he', hi⟩ := hcov c i
      exact ⟨e'.map ez, mem_image_of_mem _ he', mem_map_of_mem ez hi⟩
    · intro c v hvZ ⟨e, he, hve⟩
      obtain ⟨e', _, rfl⟩ := mem_image.mp he
      obtain ⟨i, _, rfl⟩ := mem_map.mp hve
      exact (hvZ (hez_mem i)).elim
    · intro c e he
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [h2 c e' he']; omega)
      exact ⟨ez i, mem_map_of_mem ez hi, hez_mem i⟩

end CircleFactorization

section ExplicitLists

/-- Build a `MatchFamily` from an explicit `Fin m → List (Fin n × Fin n)`. -/
noncomputable def mfOfPairs {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n))
    (L : Fin m → List (Fin n × Fin n))
    (hne : ∀ c, ∀ p ∈ L c, p.1 ≠ p.2)
    (hnotB : ∀ c, ∀ p ∈ L c, ∀ B ∈ H_large, ¬ (p.1 ∈ B ∧ p.2 ∈ B))
    (hav : ∀ c, ∀ p ∈ L c, p.1 ∉ S c ∧ p.2 ∉ S c)
    (hmatch : ∀ c, ∀ p ∈ L c, ∀ q ∈ L c,
      ({p.1, p.2} : Finset (Fin n)) ≠ {q.1, q.2} → Disjoint ({p.1, p.2} : Finset (Fin n)) {q.1, q.2})
    (hedisj : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ p ∈ L c₁, ∀ q ∈ L c₂,
      ({p.1, p.2} : Finset (Fin n)) ≠ {q.1, q.2}) :
    MatchFamily H_large S where
  M := fun c => (L c).toFinset.image (fun p => ({p.1, p.2} : Finset (Fin n)))
  card_two := fun c e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact card_pair (hne c p (List.mem_toFinset.mp hp))
  not_sub := fun c e he B hB hsub => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact hnotB c p (List.mem_toFinset.mp hp) B hB ⟨hsub (by simp), hsub (by simp)⟩
  avoids := fun c e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have ⟨h1, h2⟩ := hav c p (List.mem_toFinset.mp hp)
    rw [disjoint_left]; intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  is_match := fun c e₁ h₁ e₂ h₂ hne_e => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h₁
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h₂
    exact hmatch c p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hne_e
  edge_disj := fun c₁ c₂ hne_c => by
    rw [disjoint_left]; intro e h₁ h₂
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h₁
    obtain ⟨q, hq, heq⟩ := mem_image.mp h₂
    exact hedisj c₁ c₂ hne_c p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) heq.symm

lemma isMatched_mfOfPairs {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {L : Fin m → List (Fin n × Fin n)}
    (hne hnotB hav hmatch hedisj) (c : Fin m) (v : Fin n) :
    isMatched (mfOfPairs H_large S L hne hnotB hav hmatch hedisj) c v ↔
      ∃ p ∈ L c, v = p.1 ∨ v = p.2 := by
  unfold isMatched mfOfPairs; dsimp only
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    simp only [mem_insert, mem_singleton] at hv
    exact ⟨p, List.mem_toFinset.mp hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨{p.1, p.2}, mem_image_of_mem _ (List.mem_toFinset.mpr hp), ?_⟩
    simp only [mem_insert, mem_singleton]; exact hv

lemma cov_ge_of_isMatched_one {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily H_large S} {v : Fin n}
    (c : Fin m) (hc : isMatched F c v) : 1 ≤ cov F v :=
  Finset.card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩

lemma cov_ge_of_isMatched_two {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily H_large S} {v : Fin n}
    (c₁ c₂ : Fin m) (hne : c₁ ≠ c₂) (h1 : isMatched F c₁ v) (h2 : isMatched F c₂ v) :
    2 ≤ cov F v := by
  have hsub : ({c₁, c₂} : Finset (Fin m)) ⊆ univ.filter (fun c => isMatched F c v) := by
    intro c hc; simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  calc 2 = ({c₁, c₂} : Finset (Fin m)).card := (card_pair hne).symm
    _ ≤ cov F v := card_le_card hsub

lemma cov_eq_m_of_forall {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily H_large S} {v : Fin n}
    (hall : ∀ c : Fin m, isMatched F c v) : cov F v = m := by
  unfold cov
  have : univ.filter (fun c : Fin m => isMatched F c v) = univ := by
    ext c; simp [hall c]
  rw [this, card_univ, Fintype.card_fin]

/-- Helper for extracting distinct elements of a Finset by size. -/
lemma exists_two_of_card_ge_two {α : Type*} {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a b : α, a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < s.card)
  exact ⟨a, b, ha, hb, hab⟩

lemma exists_three_of_card_eq_three {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have h2 : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, c, hbc, hser⟩ := card_eq_two.mp h2
  have hba : b ≠ a := (mem_erase.mp (hser ▸ mem_insert_self b {c})).1
  have hca : c ≠ a := (mem_erase.mp (hser ▸ mem_insert_of_mem (mem_singleton_self c))).1
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  rw [← insert_erase ha, hser]

lemma exists_four_of_card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, hser⟩ := exists_three_of_card_eq_three h3
  have hba : b ≠ a := (mem_erase.mp (by rw [hser]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (mem_erase.mp (by rw [hser]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (mem_erase.mp (by rw [hser]; simp : d ∈ s.erase a)).1
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, hser]

lemma pair_ne_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h1 | h1 <;> rcases hd with h2 | h2 <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | (subst h1; exact Or.inl ⟨rfl, rfl⟩) | (subst h2; exact Or.inl ⟨rfl, rfl⟩) |
      (subst h1; exact Or.inr ⟨rfl, rfl⟩) | (subst h2; exact Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm a b

lemma ne_of_mem_notMem {α : Type*} (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∉ s) : a ≠ b :=
  fun h => hb (h ▸ ha)

lemma ne_of_notMem_mem {α : Type*} (s : Finset α) {a b : α} (ha : a ∉ s) (hb : b ∈ s) : a ≠ b :=
  fun h => ha (h.symm ▸ hb)

lemma card_sdiff_pair_ge {n : ℕ} {A B : Finset (Fin n)} (hA : 3 ≤ A.card)
    (hAB : (A ∩ B).card ≤ 1) : 2 ≤ (A \ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

lemma pair_Z_nonZ_ne_Z_Z {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ z₃ w : α} (hz1 : z₁ ∈ Z) (hz2 : z₂ ∈ Z) (hw : w ∉ Z) :
    ({z₁, z₂} : Finset α) ≠ {z₃, w} := by
  intro h
  have hwmem : w ∈ ({z₁, z₂} : Finset α) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at hwmem
  rcases hwmem with rfl | rfl <;> exact hw ‹_›

lemma pair_Z_nonZ_eq_iff {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ w₁ w₂ : α} (hz1 : z₁ ∈ Z) (hz2 : z₂ ∈ Z) (hw1 : w₁ ∉ Z) (hw2 : w₂ ∉ Z) :
    ({z₁, w₁} : Finset α) = {z₂, w₂} ↔ z₁ = z₂ ∧ w₁ = w₂ := by
  rw [pair_ne_iff]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact h
    · exact (hw2 (h1 ▸ hz1)).elim
  · exact Or.inl

lemma pair_disj_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [disjoint_left]; intro x hx1 hx2
  simp only [mem_insert, mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl

/-- Boolean checker verifying all 5 `MatchFamily` axioms on an indexed pair table `T : Fin m → List (Fin K × Fin K)`. -/
def checkIdxTable {m K : ℕ} (neRel goodEdge : Fin K → Fin K → Bool) (avoidsRel : Fin m → Fin K → Bool)
    (T : Fin m → List (Fin K × Fin K)) : Bool :=
  (List.finRange m).all (fun c =>
    (T c).all (fun p => neRel p.1 p.2 && goodEdge p.1 p.2 && avoidsRel c p.1 && avoidsRel c p.2) &&
    (T c).all (fun p => (T c).all (fun q =>
      (p == q) || (neRel p.1 q.1 && neRel p.1 q.2 && neRel p.2 q.1 && neRel p.2 q.2)))) &&
  (List.finRange m).all (fun c₁ => (List.finRange m).all (fun c₂ =>
    (c₁ == c₂) || (T c₁).all (fun p => (T c₂).all (fun q =>
      (neRel p.1 q.1 || neRel p.2 q.2) && (neRel p.1 q.2 || neRel p.2 q.1)))))

/-- Build a `MatchFamily` from an indexed pair table `T : Fin m → List (Fin K × Fin K)` whose
validity is discharged in one step by `decide` on `checkIdxTable`. -/
noncomputable def mfOfIdx {n m K : ℕ} (H_large : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n))
    (v : Fin K → Fin n)
    (neRel : Fin K → Fin K → Bool) (hneRel : ∀ a b, neRel a b = true → v a ≠ v b)
    (goodEdge : Fin K → Fin K → Bool) (hgoodEdge : ∀ a b, goodEdge a b = true → ∀ X ∈ H_large, ¬ (v a ∈ X ∧ v b ∈ X))
    (avoidsRel : Fin m → Fin K → Bool) (havoidsRel : ∀ c a, avoidsRel c a = true → v a ∉ S c)
    (T : Fin m → List (Fin K × Fin K))
    (hcheck : checkIdxTable neRel goodEdge avoidsRel T = true) :
    MatchFamily H_large S :=
  mfOfPairs H_large S (fun c => (T c).map (fun p => (v p.1, v p.2)))
    (by
      have h1 := (Bool.and_eq_true _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (List.all_eq_true.mp h1 c (List.mem_finRange c))
      have hp1 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hc).1 p hp
      simp only [Bool.and_eq_true] at hp1
      exact hneRel p.1 p.2 hp1.1.1.1)
    (by
      have h1 := (Bool.and_eq_true _ _).mp hcheck |>.1
      intro c r hr X hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (List.all_eq_true.mp h1 c (List.mem_finRange c))
      have hp1 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hc).1 p hp
      simp only [Bool.and_eq_true] at hp1
      exact hgoodEdge p.1 p.2 hp1.1.1.2 X hX)
    (by
      have h1 := (Bool.and_eq_true _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (List.all_eq_true.mp h1 c (List.mem_finRange c))
      have hp1 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hc).1 p hp
      simp only [Bool.and_eq_true] at hp1
      exact ⟨havoidsRel c p.1 hp1.1.2, havoidsRel c p.2 hp1.2⟩)
    (by
      have h1 := (Bool.and_eq_true _ _).mp hcheck |>.1
      intro c r₁ hr₁ r₂ hr₂ hne
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hpq : p ≠ q := fun h => hne (by subst h; rfl)
      have hc := (List.all_eq_true.mp h1 c (List.mem_finRange c))
      have hpqB := List.all_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hc).2 p hp) q hq
      have hfalse : (p == q) = false := beq_false_of_ne hpq
      simp only [hfalse, Bool.false_or, Bool.and_eq_true] at hpqB
      exact pair_disj_of_ne (hneRel _ _ hpqB.1.1.1) (hneRel _ _ hpqB.1.1.2)
        (hneRel _ _ hpqB.1.2) (hneRel _ _ hpqB.2))
    (by
      have h2 := (Bool.and_eq_true _ _).mp hcheck |>.2
      intro c₁ c₂ hne r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hc := List.all_eq_true.mp (List.all_eq_true.mp h2 c₁ (List.mem_finRange c₁)) c₂ (List.mem_finRange c₂)
      have hfalse : (c₁ == c₂) = false := beq_false_of_ne hne
      simp only [hfalse, Bool.false_or] at hc
      have hpqB := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpqB
      rw [pair_ne_iff] at heq
      rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rcases hpqB.1 with ha | hb
        · exact hneRel _ _ ha h1
        · exact hneRel _ _ hb h2'
      · rcases hpqB.2 with ha | hb
        · exact hneRel _ _ ha h1
        · exact hneRel _ _ hb h2')

lemma isMatched_mfOfIdx_iff {n m K : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Fin m) (x : Fin n) :
    isMatched (mfOfIdx H_large S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c x ↔
      ∃ p ∈ T c, x = v p.1 ∨ x = v p.2 := by
  dsimp only [mfOfIdx]; rw [isMatched_mfOfPairs]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hp, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨(v p.1, v p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩

lemma isMatched_mfOfIdx_of_any {n m K : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Fin m) (a : Fin K)
    (h : (T c).any (fun p => (p.1 == a) || (p.2 == a)) = true) :
    isMatched (mfOfIdx H_large S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c (v a) := by
  rw [isMatched_mfOfIdx_iff]
  obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, beq_iff_eq] at hpa
  refine ⟨p, hp, ?_⟩
  rcases hpa with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mfOfIdx_hit_subset {n m K : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {v : Fin K → Fin n}
    {neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck}
    (W : Finset (Fin n)) (inW : Fin K → Bool) (hinW : ∀ a, inW a = true → v a ∈ W)
    (hall : (List.finRange m).all (fun c => (T c).all (fun p => inW p.1 || inW p.2)) = true) :
    ∀ c, ∀ e ∈ (mfOfIdx H_large S v neRel hneRel goodEdge hgoodEdge avoidsRel havoidsRel T hcheck).M c,
      ∃ x ∈ e, x ∈ W := by
  intro c e he
  dsimp only [mfOfIdx, mfOfPairs] at he
  obtain ⟨r, hr, rfl⟩ := mem_image.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall c (List.mem_finRange c)) p hp
  rcases (Bool.or_eq_true _ _).mp h1 with h | h
  · exact ⟨v p.1, by simp, hinW p.1 h⟩
  · exact ⟨v p.2, by simp, hinW p.2 h⟩

/-- Helper: given four blocks `B : Fin 4 → Finset (Fin n)` with `H_large = univ.image B` and `B` injective,
the sum `∑ X ∈ H_large.filter (v ∈ ·), (X.card - 1)` equals `∑ i : Fin 4, if v ∈ B i then (B i).card - 1 else 0`. -/
lemma sum_deg_four {n : ℕ} (B : Fin 4 → Finset (Fin n)) (hBinj : Function.Injective B) (v : Fin n) :
    ∑ X ∈ ((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X), (X.card - 1) =
      ∑ i : Fin 4, if v ∈ B i then (B i).card - 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_image (fun i _ j _ h => hBinj h)]

end ExplicitLists

/-- Match every vertex of `U` into free vertices of `P` in color `c`, preserving all other colors
and leaving a precise count of remaining free vertices in `P`. -/
lemma matchInto {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily H_large S) (c : Fin m) (U P : Finset (Fin n))
    (hUP : Disjoint U P)
    (hnotB : ∀ u ∈ U, ∀ v ∈ P, ∀ X ∈ H_large, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c)
    (hPS : ∀ v ∈ P, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew : ∀ u ∈ U, ∀ v ∈ P, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hcard : U.card ≤ (P.filter (fun v => ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily H_large S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P, e = {u, v})) ∧
      (P.filter (fun v => ¬ isMatched F' c v)).card + U.card =
        (P.filter (fun v => ¬ isMatched F c v)).card := by
  induction U using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨F, fun _ _ h => h, by simp, fun _ _ _ => Iff.rfl, fun _ h => Or.inl h,
      fun _ _ h => Or.inl h, by simp⟩
  | @insert a U ha ih =>
    have haU : a ∈ insert a U := mem_insert_self a U
    have hPpos : 0 < (P.filter (fun v => ¬ isMatched F c v)).card := by
      rw [card_insert_of_notMem ha] at hcard; omega
    obtain ⟨b, hb⟩ := card_pos.mp hPpos
    have hbP : b ∈ P := (mem_filter.mp hb).1
    have hbF : ¬ isMatched F c b := (mem_filter.mp hb).2
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hUP haU (h ▸ hbP)
    let F1 := addEdge F c a b hab (hnotB a haU b hbP) (hUS a haU) (hPS b hbP) (hUF a haU) hbF (hnew a haU b hbP)
    have hPfilt : P.filter (fun v => ¬ isMatched F1 c v) = (P.filter (fun v => ¬ isMatched F c v)).erase b := by
      ext v
      simp only [F1, mem_filter, mem_erase, isMatched_addEdge_iff, true_and]
      constructor
      · rintro ⟨hvP, hnot⟩
        refine ⟨fun hvb => hnot (Or.inr (Or.inr hvb)), hvP, fun hm => hnot (Or.inl hm)⟩
      · rintro ⟨hvb, hvP, hnot⟩
        refine ⟨hvP, ?_⟩
        rintro (hm | rfl | rfl)
        · exact hnot hm
        · exact Finset.disjoint_left.mp hUP haU hvP
        · exact hvb rfl
    have hcard1 : U.card ≤ (P.filter (fun v => ¬ isMatched F1 c v)).card := by
      rw [hPfilt, card_erase_of_mem hb]
      rw [card_insert_of_notMem ha] at hcard; omega
    obtain ⟨F', hmono, hUcov, hother, honly, hedges, hrem⟩ := ih F1
      (disjoint_of_subset_left (subset_insert a U) hUP)
      (fun u hu v hv => hnotB u (mem_insert_of_mem hu) v hv)
      (fun u hu => hUS u (mem_insert_of_mem hu))
      (fun u hu hm => by
        rw [isMatched_addEdge_iff] at hm
        rcases hm with hm | ⟨_, rfl | rfl⟩
        · exact hUF u (mem_insert_of_mem hu) hm
        · exact ha hu
        · exact Finset.disjoint_left.mp hUP (mem_insert_of_mem hu) hbP)
      (fun u hu v hv c' hmem => by
        by_cases hc' : c' = c
        · subst hc'
          change ({u, v} : Finset (Fin n)) ∈ Function.update F.M c' (insert ({a, b} : Finset (Fin n)) (F.M c')) c' at hmem
          simp only [Function.update_self, mem_insert] at hmem
          rcases hmem with heq | hmem
          · rw [pair_ne_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha hu
            · exact Finset.disjoint_left.mp hUP (mem_insert_of_mem hu) hbP
          · exact hnew u (mem_insert_of_mem hu) v hv c' hmem
        · change ({u, v} : Finset (Fin n)) ∈ Function.update F.M c (insert ({a, b} : Finset (Fin n)) (F.M c)) c' at hmem
          simp only [Function.update_of_ne hc'] at hmem
          exact hnew u (mem_insert_of_mem hu) v hv c' hmem)
      hcard1
    refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' v hm; exact hmono c' v ((isMatched_addEdge_iff ..).mpr (Or.inl hm))
    · intro u hu
      rcases mem_insert.mp hu with hu | hu
      · subst hu; exact hmono c u ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
      · exact hUcov u hu
    · intro c' v hc'
      rw [hother c' v hc', isMatched_addEdge_iff]
      simp [hc']
    · intro v hv
      rcases honly v hv with h1 | hU | hP
      · rw [isMatched_addEdge_iff] at h1
        rcases h1 with hF | ⟨_, rfl | rfl⟩
        · exact Or.inl hF
        · exact Or.inr (Or.inl haU)
        · exact Or.inr (Or.inr hbP)
      · exact Or.inr (Or.inl (mem_insert_of_mem hU))
      · exact Or.inr (Or.inr hP)
    · intro c' e he
      rcases hedges c' e he with h1 | ⟨rfl, u, hu, v, hv, rfl⟩
      · by_cases hc' : c' = c
        · subst hc'
          dsimp only [F1, addEdge] at h1
          simp only [Function.update_self, mem_insert] at h1
          rcases h1 with rfl | hF
          · exact Or.inr ⟨rfl, a, haU, b, hbP, rfl⟩
          · exact Or.inl hF
        · dsimp only [F1, addEdge] at h1
          simp only [Function.update_of_ne hc'] at h1
          exact Or.inl h1
      · exact Or.inr ⟨rfl, u, mem_insert_of_mem hu, v, hv, rfl⟩
    · rw [card_insert_of_notMem ha]
      rw [hPfilt, card_erase_of_mem hb] at hrem
      omega

/-- Match `U` into `P₁` first, then `P₂` in color `c`. If any vertex of `P₁` remains unmatched
in color `c`, then `P₂` was completely untouched! -/
lemma matchIntoTwo {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily H_large S) (c : Fin m) (U P₁ P₂ : Finset (Fin n))
    (hUP1 : Disjoint U P₁) (hUP2 : Disjoint U P₂) (hP12 : Disjoint P₁ P₂)
    (hnotB1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ X ∈ H_large, ¬ (u ∈ X ∧ v ∈ X))
    (hnotB2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ X ∈ H_large, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c) (hP1S : ∀ v ∈ P₁, v ∉ S c) (hP2S : ∀ v ∈ P₂, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hnew2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ c' : Fin m, ({u, v} : Finset (Fin n)) ∉ F.M c')
    (hcard : U.card ≤ (P₁.filter (fun v => ¬ isMatched F c v)).card +
                      (P₂.filter (fun v => ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily H_large S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P₁ ∨ v ∈ P₂) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P₁ ∪ P₂, e = {u, v})) ∧
      ((∃ v ∈ P₁, ¬ isMatched F' c v) → ∀ w ∈ P₂, isMatched F' c w ↔ isMatched F c w) ∧
      ((∀ v ∈ P₁, ¬ isMatched F' c v) → P₁.Nonempty → U = ∅) := by
  let k := min U.card (P₁.filter (fun v => ¬ isMatched F c v)).card
  obtain ⟨U₁, hU₁sub, hU₁card⟩ := exists_subset_card_eq (Nat.min_le_left U.card (P₁.filter (fun v => ¬ isMatched F c v)).card)
  let U₂ := U \ U₁
  have hU₂sub : U₂ ⊆ U := sdiff_subset
  have hU₁₂disj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
  have hUcard : U₁.card + U₂.card = U.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hU₁sub
  obtain ⟨F₁, h1mono, h1cov, h1other, h1only, h1edges, h1rem⟩ := matchInto F c U₁ P₁
    (disjoint_of_subset_left hU₁sub hUP1)
    (fun u hu => hnotB1 u (hU₁sub hu))
    (fun u hu => hUS u (hU₁sub hu)) hP1S
    (fun u hu => hUF u (hU₁sub hu))
    (fun u hu => hnew1 u (hU₁sub hu))
    (by rw [hU₁card]; exact Nat.min_le_right _ _)
  have hP2_same : ∀ v ∈ P₂, isMatched F₁ c v ↔ isMatched F c v := by
    intro v hv
    constructor
    · intro hm
      rcases h1only v hm with h | hU1 | hP1
      · exact h
      · exact (Finset.disjoint_left.mp hUP2 (hU₁sub hU1) hv).elim
      · exact (Finset.disjoint_left.mp hP12 hP1 hv).elim
    · exact h1mono c v
  have hP2_filt : P₂.filter (fun v => ¬ isMatched F₁ c v) = P₂.filter (fun v => ¬ isMatched F c v) := by
    ext v; simp only [mem_filter]
    exact ⟨fun ⟨hv, h⟩ => ⟨hv, fun hm => h ((hP2_same v hv).mpr hm)⟩,
           fun ⟨hv, h⟩ => ⟨hv, fun hm => h ((hP2_same v hv).mp hm)⟩⟩
  have hU2_card : U₂.card ≤ (P₂.filter (fun v => ¬ isMatched F₁ c v)).card := by
    rw [hP2_filt]
    omega
  obtain ⟨F₂, h2mono, h2cov, h2other, h2only, h2edges, _⟩ := matchInto F₁ c U₂ P₂
    (disjoint_of_subset_left hU₂sub hUP2)
    (fun u hu => hnotB2 u (hU₂sub hu))
    (fun u hu => hUS u (hU₂sub hu)) hP2S
    (fun u hu hm => by
      rcases h1only u hm with hF | hU1 | hP1
      · exact hUF u (hU₂sub hu) hF
      · exact Finset.disjoint_left.mp hU₁₂disj hU1 hu
      · exact Finset.disjoint_left.mp hUP1 (hU₂sub hu) hP1)
    (fun u hu v hv c' hmem => by
      rcases h1edges c' _ hmem with hF | ⟨_, u', hu', v', hv', heq⟩
      · exact hnew2 u (hU₂sub hu) v hv c' hF
      · rw [pair_ne_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.mp hU₁₂disj hu' hu
        · exact Finset.disjoint_left.mp hUP1 (hU₂sub hu) hv')
    hU2_card
  have hP1_same : ∀ v ∈ P₁, isMatched F₂ c v ↔ isMatched F₁ c v := by
    intro v hv
    constructor
    · intro hm
      rcases h2only v hm with h | hU2 | hP2
      · exact h
      · exact (Finset.disjoint_left.mp hUP1 (hU₂sub hU2) hv).elim
      · exact (Finset.disjoint_left.mp hP12 hv hP2).elim
    · exact h2mono c v
  refine ⟨F₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' v hm; exact h2mono c' v (h1mono c' v hm)
  · intro u hu
    by_cases hu1 : u ∈ U₁
    · exact h2mono c u (h1cov u hu1)
    · exact h2cov u (mem_sdiff.mpr ⟨hu, hu1⟩)
  · intro c' v hc'; rw [h2other c' v hc', h1other c' v hc']
  · intro v hv
    rcases h2only v hv with h1 | hU2 | hP2
    · rcases h1only v h1 with hF | hU1 | hP1
      · exact Or.inl hF
      · exact Or.inr (Or.inl (hU₁sub hU1))
      · exact Or.inr (Or.inr (Or.inl hP1))
    · exact Or.inr (Or.inl (hU₂sub hU2))
    · exact Or.inr (Or.inr (Or.inr hP2))
  · intro c' e he
    rcases h2edges c' e he with h1 | ⟨rfl, u, hu, v, hv, rfl⟩
    · rcases h1edges c' e h1 with hF | ⟨rfl, u, hu, v, hv, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨rfl, u, hU₁sub hu, v, mem_union_left _ hv, rfl⟩
    · exact Or.inr ⟨rfl, u, hU₂sub hu, v, mem_union_right _ hv, rfl⟩
  · rintro ⟨v, hvP1, hvfree⟩ w hwP2
    have hvfree1 : ¬ isMatched F₁ c v := fun hm => hvfree (h2mono c v hm)
    have hpos : 0 < (P₁.filter (fun x => ¬ isMatched F₁ c x)).card :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hvP1, hvfree1⟩⟩
    have hU2_empty : U₂ = ∅ := by
      have : U₁.card = U.card := by omega
      exact card_eq_zero.mp (by omega)
    constructor
    · intro hm
      rcases h2only w hm with h1 | hU2 | hP2
      · exact (hP2_same w hwP2).mp h1
      · rw [hU2_empty] at hU2; exact (notMem_empty w hU2).elim
      · -- Wait: `h2only` can give `w ∈ P₂`, so inspect edges of `F₂` directly!
        obtain ⟨e, he, hwe⟩ := hm
        rcases h2edges c e he with h1 | ⟨_, u, hu, _, _, _⟩
        · exact (hP2_same w hwP2).mp ⟨e, h1, hwe⟩
        · rw [hU2_empty] at hu; exact (notMem_empty u hu).elim
    · exact fun hm => h2mono c w (h1mono c w hm)
  · intro hall hP1ne
    have hfilt_eq : P₁.filter (fun v => ¬ isMatched F₁ c v) = P₁.filter (fun v => ¬ isMatched F c v) := by
      ext v; simp only [mem_filter]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, fun hm => h (h1mono c v hm)⟩
      · rintro ⟨hv, _⟩; exact ⟨hv, fun hm => hall v hv (h2mono c v hm)⟩
    have hU1_zero : U₁.card = 0 := by rw [hfilt_eq] at h1rem; omega
    obtain ⟨v0, hv0⟩ := hP1ne
    have hv0F : ¬ isMatched F c v0 := fun hm => hall v0 hv0 (h2mono c v0 (h1mono c v0 hm))
    have hP1pos : 0 < (P₁.filter (fun v => ¬ isMatched F c v)).card :=
      card_pos.mpr ⟨v0, mem_filter.mpr ⟨hv0, hv0F⟩⟩
    exact card_eq_zero.mp (by omega)

/-- Helper: cardinality of `A \ (B ∪ C)` is at least `|A| - |A ∩ B| - |A ∩ C|`. -/
lemma card_sdiff_union_ge {α : Type*} [DecidableEq α] (A B C : Finset α) :
    A.card ≤ (A \ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card := by
  have h1 := Finset.card_sdiff_add_card_inter A (B ∪ C)
  have h2 : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := inter_union_distrib_left A B C
  have h3 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega

/-- Helper: cardinality of `A \ (B ∪ C ∪ D)` is at least `|A| - |A ∩ B| - |A ∩ C| - |A ∩ D|`. -/
lemma card_sdiff_union3_ge {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    A.card ≤ (A \ (B ∪ C ∪ D)).card + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card := by
  have h1 := Finset.card_sdiff_add_card_inter A (B ∪ C ∪ D)
  have h2 : A ∩ (B ∪ C ∪ D) = (A ∩ B) ∪ (A ∩ C) ∪ (A ∩ D) := by
    rw [inter_union_distrib_left, inter_union_distrib_left]
  have h3 := card_union_le ((A ∩ B) ∪ (A ∩ C)) (A ∩ D)
  have h4 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega


section PatternEngine

lemma exists_five_of_card_eq_five {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 5) :
    ∃ a b c d e : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      s = {a, b, c, d, e} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have h4 : (s.erase a).card = 4 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, hser⟩ := exists_four_of_card_eq_four h4
  have hba : b ≠ a := (mem_erase.mp (by rw [hser]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (mem_erase.mp (by rw [hser]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (mem_erase.mp (by rw [hser]; simp : d ∈ s.erase a)).1
  have hea : e ≠ a := (mem_erase.mp (by rw [hser]; simp : e ∈ s.erase a)).1
  refine ⟨a, b, c, d, e, hba.symm, hca.symm, hda.symm, hea.symm, hbc, hbd, hbe, hcd, hce, hde, ?_⟩
  rw [← insert_erase ha, hser]

lemma sum_deg_five {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B) (v : Fin n) :
    ∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1) =
      ∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_image (fun i _ j _ h => hBinj h)]

lemma sum_deg_five_ge_two_blocks {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card) (v : Fin n) (i j : Fin 5) (hij : i ≠ j)
    (hi : v ∈ B i) (hj : v ∈ B j) :
    4 ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hij, if_pos hi, if_pos hj] at hle
  have := hB3 i; have := hB3 j; omega

lemma sum_deg_five_ge_one_block {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (v : Fin n) (i : Fin 5) (hi : v ∈ B i) :
    (B i).card - 1 ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hle := Finset.single_le_sum (f := fun k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  simpa [hi] using hle

lemma sum_deg_five_ge_three_blocks {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card) (v : Fin n) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : v ∈ B i) (hj : v ∈ B j) (hk : v ∈ B k) :
    6 ≤ ∑ r : Fin 5, if v ∈ B r then (B r).card - 1 else 0 := by
  have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ univ := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (fun _ _ _ => Nat.zero_le _)
  have hi_not : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
  rw [Finset.sum_insert hi_not, Finset.sum_pair hjk, if_pos hi, if_pos hj, if_pos hk] at hle
  have := hB3 i; have := hB3 j; have := hB3 k; omega

lemma sum_deg_five_ge_two_blocks_exact {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (v : Fin n) (i j : Fin 5) (hij : i ≠ j) (hi : v ∈ B i) (hj : v ∈ B j) :
    ((B i).card - 1) + ((B j).card - 1) ≤ ∑ k : Fin 5, if v ∈ B k then (B k).card - 1 else 0 := by
  have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ := subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin 5 => if v ∈ B k then (B k).card - 1 else 0) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hij, if_pos hi, if_pos hj] at hle
  exact hle

lemma checkIdxTable_sublist_guard {m K : ℕ}
    {neRel goodEdge : Fin K → Fin K → Bool} {avoidsRel : Fin m → Fin K → Bool}
    {valid : Fin K → Bool}
    {T T' : Fin m → List (Fin K × Fin K)}
    (hsub : ∀ c, ∀ p ∈ T' c, p ∈ T c)
    (hval : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true)
    (hchk : checkIdxTable neRel goodEdge avoidsRel T = true) :
    checkIdxTable
      (fun a b => valid a && valid b && neRel a b)
      (fun a b => valid a && valid b && goodEdge a b)
      (fun c a => valid a && avoidsRel c a) T' = true := by
  unfold checkIdxTable at hchk ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk ⊢
  refine ⟨fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ => ?_⟩
  · have h1 := hchk.1 c hc
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
    · have hv := hval c p hp
      have hp1 := h1.1 p (hsub c p hp)
      exact ⟨⟨⟨⟨⟨hv.1, hv.2⟩, hp1.1.1.1⟩, ⟨⟨hv.1, hv.2⟩, hp1.1.1.2⟩⟩, ⟨hv.1, hp1.1.2⟩⟩, ⟨hv.2, hp1.2⟩⟩
    · cases hpq : (p == q)
      · have hv1 := hval c p hp; have hv2 := hval c q hq
        have h2 := h1.2 p (hsub c p hp) q (hsub c q hq)
        simp only [hpq, Bool.false_or, Bool.and_eq_true] at h2 ⊢
        exact ⟨⟨⟨⟨⟨hv1.1, hv2.1⟩, h2.1.1.1⟩, ⟨⟨hv1.1, hv2.2⟩, h2.1.1.2⟩⟩,
                ⟨⟨hv1.2, hv2.1⟩, h2.1.2⟩⟩, ⟨⟨hv1.2, hv2.2⟩, h2.2⟩⟩
      · simp [hpq]
  · cases heq : (c₁ == c₂)
    · have h2 := hchk.2 c₁ hc₁ c₂ hc₂
      simp only [heq, Bool.false_or, List.all_eq_true] at h2 ⊢
      intro p hp q hq
      have hv1 := hval c₁ p hp; have hv2 := hval c₂ q hq
      have hpq := h2 p (hsub c₁ p hp) q (hsub c₂ q hq)
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpq ⊢
      refine ⟨?_, ?_⟩
      · rcases hpq.1 with h | h
        · exact Or.inl ⟨⟨hv1.1, hv2.1⟩, h⟩
        · exact Or.inr ⟨⟨hv1.2, hv2.2⟩, h⟩
      · rcases hpq.2 with h | h
        · exact Or.inl ⟨⟨hv1.1, hv2.2⟩, h⟩
        · exact Or.inr ⟨⟨hv1.2, hv2.1⟩, h⟩
    · simp [heq]

lemma cov_ge_of_countP {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} {F : MatchFamily H_large S} {v : Fin n}
    (pred : Fin m → Bool) (hpred : ∀ c, pred c = true → isMatched F c v) :
    (List.finRange m).countP pred ≤ cov F v := by
  unfold cov
  have hsub : (univ.filter (fun c : Fin m => pred c = true)) ⊆ univ.filter (fun c => isMatched F c v) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact hpred c hc
  calc (List.finRange m).countP pred
      = ((List.finRange m).filter pred).length := by rw [List.countP_eq_length_filter]
    _ = ((List.finRange m).filter pred).toFinset.card := by
        rw [List.toFinset_card_of_nodup ((List.nodup_finRange m).filter pred)]
    _ = (univ.filter (fun c : Fin m => pred c = true)).card := by
        congr 1; ext c; simp [List.mem_filter]
    _ ≤ (univ.filter (fun c => isMatched F c v)).card := card_le_card hsub

lemma exists_enum_le_five {α : Type*} [DecidableEq α] (s : Finset α) (d : α) (hs : s.card ≤ 5) :
    ∃ zs : Fin 5 → α,
      (∀ r : Fin 5, r.1 < s.card → zs r ∈ s) ∧
      (∀ r t : Fin 5, r.1 < s.card → t.1 < s.card → r ≠ t → zs r ≠ zs t) ∧
      (∀ x ∈ s, ∃ r : Fin 5, r.1 < s.card ∧ x = zs r) := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · refine ⟨fun _ => d, fun r hr => by omega, fun r _ hr => by omega, fun x hx => ?_⟩
    rw [card_eq_zero.mp h0] at hx; exact (notMem_empty x hx).elim
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    refine ⟨![a, d, d, d, d], fun r hr => ?_, fun r t hr ht hne => ?_, fun x hx => ?_⟩
    · fin_cases r <;> simp_all
    · fin_cases r <;> fin_cases t <;> simp_all
    · exact ⟨0, by simp, mem_singleton.mp hx⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    refine ⟨![a, b, d, d, d], fun r hr => ?_, fun r t hr ht hne => ?_, fun x hx => ?_⟩
    · fin_cases r <;> simp_all
    · fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [hab], rfl⟩
      · exact ⟨1, by simp [hab], rfl⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_three_of_card_eq_three h3
    have hcard : ({a, b, c} : Finset α).card = 3 := h3
    refine ⟨![a, b, c, d, d], fun r hr => ?_, fun r t hr ht hne => ?_, fun x hx => ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  · obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := exists_four_of_card_eq_four h4
    have hcard : ({a, b, c, e} : Finset α).card = 4 := h4
    refine ⟨![a, b, c, e, d], fun r hr => ?_, fun r t hr ht hne => ?_, fun x hx => ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
  · obtain ⟨a, b, c, e, f, hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef, rfl⟩ := exists_five_of_card_eq_five h5
    have hcard : ({a, b, c, e, f} : Finset α).card = 5 := h5
    refine ⟨![a, b, c, e, f], fun r hr => ?_, fun r t hr ht hne => ?_, fun x hx => ?_⟩
    · rw [hcard] at hr; fin_cases r <;> simp_all
    · rw [hcard] at hr ht; fin_cases r <;> fin_cases t <;> simp_all [Ne.symm]
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩

lemma countP_fin5_eq_one_iff (p : Fin 5 → Bool) (i : Fin 5) (hi : p i = true) :
    ((List.finRange 5).countP p = 1) ↔ (∀ j : Fin 5, j ≠ i → p j = false) := by
  have hcard : (List.finRange 5).countP p = (univ.filter (fun j : Fin 5 => p j = true)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter p)]
    congr 1; ext j; simp [List.mem_filter]
  rw [hcard]
  have him : i ∈ univ.filter (fun j : Fin 5 => p j = true) := by simp [hi]
  constructor
  · intro h1 j hji
    obtain ⟨k, hk⟩ := card_eq_one.mp h1
    have hik : i = k := mem_singleton.mp (hk ▸ him)
    by_contra hne
    have hjt : p j = true := by cases h : p j <;> simp_all
    have hjk : j = k := mem_singleton.mp (hk ▸ mem_filter.mpr ⟨mem_univ j, hjt⟩)
    exact hji (hjk.trans hik.symm)
  · intro hall
    have heq : univ.filter (fun j : Fin 5 => p j = true) = {i} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hj; by_contra hji; rw [hall j hji] at hj; cases hj
      · rintro rfl; exact hi
    rw [heq, card_singleton]

lemma countP_fin5_pos_iff (p : Fin 5 → Bool) :
    1 ≤ (List.finRange 5).countP p ↔ ∃ i : Fin 5, p i = true := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]
  constructor
  · intro h; by_contra hall; push_neg at hall
    exact h (fun i _ => hall i)
  · rintro ⟨i, hi⟩ hall; have := hall i (List.mem_finRange i); simp [hi] at this

lemma countP_fin5_eq_two_of_only {p : Fin 5 → Bool} {i j : Fin 5} (hij : i ≠ j)
    (hi : p i = true) (hj : p j = true) (hother : ∀ k : Fin 5, k ≠ i → k ≠ j → p k = false) :
    (List.finRange 5).countP p = 2 := by
  have hcard : (List.finRange 5).countP p = (univ.filter (fun k : Fin 5 => p k = true)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter p)]
    congr 1; ext k; simp [List.mem_filter]
  rw [hcard]
  have heq : univ.filter (fun k : Fin 5 => p k = true) = {i, j} := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr hkj
        · rw [hother k hki hkj] at hk; cases hk
    · rintro (rfl | rfl) <;> assumption
  rw [heq, card_pair hij]

/- ### Generic `m = 4` Pattern Solver (for all 23 `chi4` patterns + `K23e_subB`) -/

def m4Mask (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (a : Fin (C + 10)) (i : Fin 5) : Bool :=
  if h : a.1 < C then maskCore ⟨a.1, h⟩ i
  else if a.1 < C + 5 then false
  else a.1 - (C + 5) == i.1

def m4Ne (C : ℕ) (caseBU : Fin 5 → Option (Fin C)) (a b : Fin (C + 10)) : Bool :=
  (a != b) &&
  (List.finRange 5).all (fun i =>
    match caseBU i with
    | none => true
    | some u => !((a.1 == u.1 && b.1 == C + 5 + i.1) || (b.1 == u.1 && a.1 == C + 5 + i.1)))

def m4Good (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (a b : Fin (C + 10)) : Bool :=
  (List.finRange 5).all (fun i => !(m4Mask C maskCore a i && m4Mask C maskCore b i))

def m4Avoids (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (c : Fin 4) (a : Fin (C + 10)) : Bool :=
  match c.1 with
  | 0 => !(m4Mask C maskCore a 0 || m4Mask C maskCore a 1)
  | 1 => !(m4Mask C maskCore a 2)
  | 2 => !(m4Mask C maskCore a 3)
  | _ => !(m4Mask C maskCore a 4)

def m4IsCoreIdx (C : ℕ) (caseBU : Fin 5 → Option (Fin C)) (a : Fin (C + 10)) : Bool :=
  if _h : a.1 < C + 5 then true
  else
    let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
    (caseBU i).isSome

def m4CoreList (C : ℕ) (caseBU : Fin 5 → Option (Fin C))
    (L : List (Fin (C + 10) × Fin (C + 10))) : List (Fin (C + 10) × Fin (C + 10)) :=
  L.filter (fun p => m4IsCoreIdx C caseBU p.1 && m4IsCoreIdx C caseBU p.2)

def m4InList (C : ℕ) (L : List (Fin (C + 10) × Fin (C + 10))) (a : Fin (C + 10)) : Bool :=
  L.any (fun p => p.1 == a || p.2 == a)

def m4CheckTable (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (caseBU : Fin 5 → Option (Fin C))
    (z : Fin 6) (T : Fin 4 → List (Fin (C + 10) × Fin (C + 10))) : Bool :=
  let coreSize (i : Fin 5) : ℕ := (List.finRange C).countP (fun a => maskCore a i)
  let degCore (a : Fin C) : ℕ := (List.finRange 5).countP (fun i => maskCore a i)
  let Tc (c : Fin 4) := m4CoreList C caseBU (T c)
  let okCheck := checkIdxTable (m4Ne C caseBU) (m4Good C maskCore) (m4Avoids C maskCore) T
  let okZRange := (List.finRange 4).all (fun c => (T c).all (fun p =>
    (!(C ≤ p.1.1 && p.1.1 < C + 5) || p.1.1 < C + z.1) &&
    (!(C ≤ p.2.1 && p.2.1 < C + 5) || p.2.1 < C + z.1)))
  let okZCov := (List.finRange 5).all (fun r => !(r.1 < z.1) ||
    (List.finRange 4).all (fun c => m4InList C (Tc c) ⟨C + r.1, by omega⟩))
  let okBU := (List.finRange 5).all (fun i =>
    match caseBU i with
    | none => true
    | some u => maskCore u i && (degCore u == 1) && (coreSize i == 3))
  let okSize := (List.finRange 5).all (fun i => 3 ≤ coreSize i) &&
                (List.finRange C).all (fun a => 1 ≤ degCore a) &&
                (List.finRange 4).all (fun c => (List.finRange C).any (fun a => m4Avoids C maskCore c ⟨a.1, by omega⟩))
  let okCore := (List.finRange C).all (fun a =>
    !(degCore a == 1) ||
    (List.finRange 5).all (fun i =>
      !(maskCore a i) ||
      (if coreSize i == 3 then
        match caseBU i with
        | some u =>
          if a == u then
            (List.finRange 4).any (fun c1 =>
              (List.finRange 4).any (fun c2 =>
                (c1 != c2) &&
                m4InList C (Tc c1) ⟨a.1, by omega⟩ &&
                m4InList C (Tc c2) ⟨C + 5 + i.1, by omega⟩))
          else
            2 ≤ (List.finRange 4).countP (fun c => m4InList C (Tc c) ⟨a.1, by omega⟩)
        | none =>
          2 ≤ (List.finRange 4).countP (fun c => m4InList C (Tc c) ⟨a.1, by omega⟩)
      else
        1 ≤ (List.finRange 4).countP (fun c => m4InList C (Tc c) ⟨a.1, by omega⟩))))
  let okOpt := (List.finRange 5).all (fun i =>
    !(coreSize i == 3 && (caseBU i).isNone) ||
    ((List.finRange 4).any (fun c => m4InList C (T c) ⟨C + 5 + i.1, by omega⟩) &&
     (List.finRange 4).all (fun c => (T c).all (fun p =>
       (!(p.1.1 == C + 5 + i.1) || m4IsCoreIdx C caseBU p.2) &&
       (!(p.2.1 == C + 5 + i.1) || m4IsCoreIdx C caseBU p.1)))))
  okCheck && okZRange && okZCov && okBU && okSize && okCore && okOpt

def m4CheckAll (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (caseBU : Fin 5 → Option (Fin C))
    (T : Fin 6 → Fin 4 → List (Fin (C + 10) × Fin (C + 10))) : Bool :=
  (List.finRange 6).all (fun z => m4CheckTable C maskCore caseBU z (T z))

private lemma solve_m4_pattern_step {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (core : Fin C → Fin n) (hCoreInj : Function.Injective core)
    (maskCore : Fin C → Fin 5 → Bool)
    (hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, maskCore a i = true ↔ core a ∈ B i)
    (hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core)
    (caseBU : Fin 5 → Option (Fin C))
    (z : Fin 6) (Tz : Fin 4 → List (Fin (C + 10) × Fin (C + 10)))
    (hTz : m4CheckTable C maskCore caseBU z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 4, isMatched F c (zs r)) ∧
      (∀ c : Fin 4, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ v : Fin n, (∃ i : Fin 5, v ∈ B i) →
        4 ≤ (∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0) + cov F v) := by
  let H_large := (univ : Finset (Fin 5)).image B
  let S : Fin 4 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3, B 4]
  let coreSet : Finset (Fin n) := univ.image core
  unfold m4CheckTable at hTz
  simp only [Bool.and_eq_true] at hTz
  obtain ⟨⟨⟨⟨⟨⟨hChk, hZRange⟩, hZCov⟩, hBU⟩, hSize⟩, hCoreCov⟩, hOptCov⟩ := hTz
  obtain ⟨⟨hSize3, hDegPos⟩, _hAvoidCore⟩ := hSize
  have hcoreSize : ∀ i : Fin 5, (B i ∩ coreSet).card = (List.finRange C).countP (fun a => maskCore a i) := by
    intro i
    have h1 : B i ∩ coreSet = (univ.filter (fun a : Fin C => maskCore a i = true)).image core := by
      ext v; simp only [mem_inter, coreSet, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hCoreMem a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hCoreMem a i).mp ha, a, rfl⟩
    rw [h1, card_image_of_injective _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hcoreSize_ge3 : ∀ i : Fin 5, 3 ≤ (B i ∩ coreSet).card := fun i => by
    rw [hcoreSize i]
    exact of_decide_eq_true (List.all_eq_true.mp hSize3 i (List.mem_finRange i))
  have hcore_in_some_B : ∀ a : Fin C, ∃ i : Fin 5, core a ∈ B i := fun a => by
    have hp := of_decide_eq_true (List.all_eq_true.mp hDegPos a (List.mem_finRange a))
    obtain ⟨i, hi⟩ := (countP_fin5_pos_iff (maskCore a)).mp hp
    exact ⟨i, (hCoreMem a i).mp hi⟩
  let active (i : Fin 5) : Bool := (caseBU i).isSome || ((B i).card == 4 && decide (B i \ coreSet).Nonempty)
  let keep (a : Fin (C + 10)) : Bool :=
    if _h : a.1 < C + 5 then true else active ⟨a.1 - (C + 5), by omega⟩
  let valid (a : Fin (C + 10)) : Bool :=
    if a.1 < C then true
    else if a.1 < C + 5 then decide (a.1 < C + z.1)
    else active ⟨a.1 - (C + 5), by omega⟩
  let T' : Fin 4 → List (Fin (C + 10) × Fin (C + 10)) :=
    fun c => (Tz c).filter (fun p => keep p.1 && keep p.2)
  have hT'sub : ∀ c, ∀ p ∈ T' c, p ∈ Tz c := fun c p hp => (List.mem_filter.mp hp).1
  have hT'val : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp2
    have hzr := List.all_eq_true.mp (List.all_eq_true.mp hZRange c (List.mem_finRange c)) p hp1
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hzr
    have mk : ∀ a : Fin (C + 10), keep a = true →
        ((C ≤ a.1 && a.1 < C + 5) = false ∨ decide (a.1 < C + z.1) = true) → valid a = true := by
      intro a hka hza
      dsimp only [valid, keep] at hka ⊢
      split_ifs with h1 h2
      · rfl
      · rcases hza with h | h
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega
        · exact h
      · rw [dif_neg h2] at hka; exact hka
    exact ⟨mk p.1 hp2.1 hzr.1, mk p.2 hp2.2 hzr.2⟩
  have hCoreSubT' : ∀ c, ∀ p ∈ m4CoreList C caseBU (Tz c), p ∈ T' c := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp2
    apply List.mem_filter.mpr; refine ⟨hp1, ?_⟩
    simp only [Bool.and_eq_true]
    have hle : ∀ a : Fin (C + 10), m4IsCoreIdx C caseBU a = true → keep a = true := by
      intro a ha; dsimp only [keep, m4IsCoreIdx] at ha ⊢
      by_cases hlt : a.1 < C + 5
      · rw [dif_pos hlt]
      · rw [dif_neg hlt] at ha ⊢; simp [active, ha]
    exact ⟨hle p.1 hp2.1, hle p.2 hp2.2⟩
  let phi (a : Fin (C + 10)) : Fin n :=
    if h1 : a.1 < C then core ⟨a.1, h1⟩
    else if h2 : a.1 < C + 5 then zs ⟨a.1 - C, by omega⟩
    else
      let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
      if h3 : (B i).card = 4 ∧ (B i \ coreSet).Nonempty then h3.2.choose
      else match caseBU i with
        | some u => core u
        | none => core ⟨0, hCpos⟩
  have hphi_core : ∀ a : Fin C, phi ⟨a.1, by omega⟩ = core a := fun a => by
    dsimp only [phi]; rw [dif_pos a.2]
  have hphi_z : ∀ r : Fin 5, phi ⟨C + r.1, by omega⟩ = zs r := fun r => by
    dsimp only [phi]; rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; dsimp only; omega
  have hphi_mem_iff : ∀ a : Fin (C + 10), valid a = true → ∀ i : Fin 5,
      m4Mask C maskCore a i = true ↔ phi a ∈ B i := by
    intro a hva i
    dsimp only [m4Mask, phi, valid] at hva ⊢
    by_cases h1 : a.1 < C
    · rw [dif_pos h1, dif_pos h1]; exact hCoreMem ⟨a.1, h1⟩ i
    · by_cases h2 : a.1 < C + 5
      · rw [if_neg h1, if_pos h2] at hva
        rw [dif_neg h1, if_pos h2, dif_neg h1, dif_pos h2]
        have hlt : a.1 < C + z.1 := of_decide_eq_true hva
        have hnot := hzZ ⟨a.1 - C, by omega⟩ (by dsimp only; omega) i
        simp [hnot]
      · rw [if_neg h1, if_neg h2] at hva
        rw [dif_neg h1, if_neg h2, dif_neg h1, dif_neg h2]
        set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
        have hj_eq : (a.1 - (C + 5) == i.1) = true ↔ j = i := by
          simp only [beq_iff_eq, Fin.ext_iff, j]
        rw [hj_eq]
        by_cases h3 : (B j).card = 4 ∧ (B j \ coreSet).Nonempty
        · rw [dif_pos h3]
          have hmem := mem_sdiff.mp h3.2.choose_spec
          constructor
          · rintro rfl; exact hmem.1
          · intro hbi; by_contra hji
            exact hmem.2 (hInterInCore j i hji (mem_inter.mpr ⟨hmem.1, hbi⟩))
        · rw [dif_neg h3]
          cases hbu : caseBU j with
          | none =>
            dsimp only [active] at hva; rw [hbu] at hva
            simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hva
            exact (h3 hva).elim
          | some u =>
            have hbu_ok := List.all_eq_true.mp hBU j (List.mem_finRange j)
            rw [hbu] at hbu_ok
            simp only [Bool.and_eq_true, beq_iff_eq] at hbu_ok
            constructor
            · rintro rfl; exact (hCoreMem u j).mp hbu_ok.1.1
            · intro hbi; by_contra hji
              have hfalse := (countP_fin5_eq_one_iff (maskCore u) j hbu_ok.1.1).mp hbu_ok.1.2 i (Ne.symm hji)
              have htrue := (hCoreMem u i).mpr hbi
              rw [hfalse] at htrue; cases htrue
  have hphi_in_some_B_of_nonZ : ∀ a : Fin (C + 10), valid a = true →
      (a.1 < C ∨ C + 5 ≤ a.1) → ∃ i : Fin 5, phi a ∈ B i := by
    intro a hva hor
    rcases hor with h1 | h2
    · obtain ⟨i, hi⟩ := hcore_in_some_B ⟨a.1, h1⟩
      exact ⟨i, by dsimp only [phi]; rw [dif_pos h1]; exact hi⟩
    · set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
      refine ⟨j, (hphi_mem_iff a hva j).mp ?_⟩
      dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]; simp [j]
  have hneRel : ∀ a b : Fin (C + 10),
      (valid a && valid b && m4Ne C caseBU a b) = true → phi a ≠ phi b := by
    intro a b hab
    simp only [Bool.and_eq_true] at hab
    obtain ⟨⟨hva, hvb⟩, hne⟩ := hab
    unfold m4Ne at hne
    simp only [Bool.and_eq_true, bne_iff_ne] at hne
    obtain ⟨hne_ab, hbu_ne⟩ := hne
    by_cases haZ : C ≤ a.1 ∧ a.1 < C + 5
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have hva' : a.1 < C + z.1 := by
          dsimp only [valid] at hva; rw [if_neg (by omega), if_pos haZ.2] at hva
          exact of_decide_eq_true hva
        have hvb' : b.1 < C + z.1 := by
          dsimp only [valid] at hvb; rw [if_neg (by omega), if_pos hbZ.2] at hvb
          exact of_decide_eq_true hvb
        dsimp only [phi]
        rw [dif_neg (by omega), dif_pos haZ.2, dif_neg (by omega), dif_pos hbZ.2]
        exact hzne ⟨a.1 - C, by omega⟩ ⟨b.1 - C, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (fun h => hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · obtain ⟨i, hi⟩ := hphi_in_some_B_of_nonZ b hvb (by omega)
        have ha_not : phi a ∉ B i := by
          have := (hphi_mem_iff a hva i).not
          dsimp only [m4Mask] at this; rw [dif_neg (by omega), if_pos haZ.2] at this
          simpa using this
        exact fun h => ha_not (h ▸ hi)
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · obtain ⟨i, hi⟩ := hphi_in_some_B_of_nonZ a hva (by omega)
        have hb_not : phi b ∉ B i := by
          have := (hphi_mem_iff b hvb i).not
          dsimp only [m4Mask] at this; rw [dif_neg (by omega), if_pos hbZ.2] at this
          simpa using this
        exact fun h => hb_not (h ▸ hi)
      · by_cases haC : a.1 < C
        · by_cases hbC : b.1 < C
          · dsimp only [phi]; rw [dif_pos haC, dif_pos hbC]
            intro h; exact hne_ab (Fin.ext (congrArg (fun x : Fin C => x.1) (hCoreInj h)))
          · set j : Fin 5 := ⟨b.1 - (C + 5), by omega⟩
            dsimp only [phi]; rw [dif_pos haC, dif_neg (by omega), dif_neg (by omega)]
            change core ⟨a.1, haC⟩ ≠ _
            split_ifs with h3
            · intro heq; exact (mem_sdiff.mp h3.2.choose_spec).2 (heq ▸ mem_image_of_mem core (mem_univ _))
            · cases hbu : caseBU j with
              | none =>
                dsimp only [valid] at hvb; rw [if_neg (by omega), if_neg (by omega)] at hvb
                dsimp only [active] at hvb; change ((caseBU j).isSome || _) = true at hvb
                rw [hbu] at hvb
                simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvb
                exact (h3 hvb).elim
              | some u =>
                intro heq
                have hu_eq : (⟨a.1, haC⟩ : Fin C) = u := hCoreInj heq
                have hno := List.all_eq_true.mp hbu_ne j (List.mem_finRange j)
                rw [hbu] at hno
                have ha_val : a.1 = u.1 := congrArg Fin.val hu_eq
                have hb_val : b.1 = C + 5 + j.1 := by dsimp only [j]; omega
                simp [ha_val, hb_val] at hno
        · by_cases hbC : b.1 < C
          · set i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
            dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hbC]
            split_ifs with h3
            · intro heq; exact (mem_sdiff.mp h3.2.choose_spec).2 (heq.symm ▸ mem_image_of_mem core (mem_univ _))
            · cases hbu : caseBU i with
              | none =>
                dsimp only [valid] at hva; rw [if_neg (by omega), if_neg (by omega)] at hva
                dsimp only [active] at hva; change ((caseBU i).isSome || _) = true at hva
                rw [hbu] at hva
                simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hva
                exact (h3 hva).elim
              | some u =>
                intro heq
                have hu_eq : u = ⟨b.1, hbC⟩ := hCoreInj heq
                have hno := List.all_eq_true.mp hbu_ne i (List.mem_finRange i)
                rw [hbu] at hno
                have hb_val : b.1 = u.1 := (congrArg Fin.val hu_eq).symm
                have ha_val : a.1 = C + 5 + i.1 := by dsimp only [i]; omega
                simp [hb_val, ha_val] at hno
          · set i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
            set j : Fin 5 := ⟨b.1 - (C + 5), by omega⟩
            have hij : i ≠ j := fun h => hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp [i, j] at this; omega))
            have hai : phi a ∈ B i := (hphi_mem_iff a hva i).mp (by
              dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]; simp [i])
            have hbi : phi b ∉ B i := (hphi_mem_iff b hvb i).not.mp (by
              dsimp only [m4Mask]; rw [dif_neg (by omega), if_neg (by omega)]
              simp [Fin.ext_iff, j, i] at hij ⊢; omega)
            exact fun h => hbi (h ▸ hai)
  have hgoodEdge : ∀ a b : Fin (C + 10),
      (valid a && valid b && m4Good C maskCore a b) = true →
      ∀ X ∈ H_large, ¬ (phi a ∈ X ∧ phi b ∈ X) := by
    intro a b hab X hX hboth
    simp only [Bool.and_eq_true] at hab
    obtain ⟨⟨hva, hvb⟩, hgood⟩ := hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    have hgi := List.all_eq_true.mp hgood i (List.mem_finRange i)
    have hma := (hphi_mem_iff a hva i).mpr hboth.1
    have hmb := (hphi_mem_iff b hvb i).mpr hboth.2
    simp [hma, hmb] at hgi
  have havoidsRel : ∀ c : Fin 4, ∀ a : Fin (C + 10),
      (valid a && m4Avoids C maskCore c a) = true → phi a ∉ S c := by
    intro c a ha
    simp only [Bool.and_eq_true] at ha
    obtain ⟨hva, hav⟩ := ha
    dsimp only [m4Avoids] at hav
    fin_cases c <;> dsimp only [S] at hav ⊢
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hav
      change phi a ∉ B 0 ∪ B 1; rw [mem_union, not_or]
      exact ⟨(fun h => by rw [(hphi_mem_iff a hva 0).mpr h] at hav; cases hav.1),
             (fun h => by rw [(hphi_mem_iff a hva 1).mpr h] at hav; cases hav.2)⟩
    · simp only [Bool.not_eq_true'] at hav
      exact fun h => by rw [(hphi_mem_iff a hva 2).mpr h] at hav; cases hav
    · simp only [Bool.not_eq_true'] at hav
      exact fun h => by rw [(hphi_mem_iff a hva 3).mpr h] at hav; cases hav
    · simp only [Bool.not_eq_true'] at hav
      exact fun h => by rw [(hphi_mem_iff a hva 4).mpr h] at hav; cases hav
  have hchk' := checkIdxTable_sublist_guard hT'sub hT'val hChk
  let F : MatchFamily H_large S :=
    mfOfIdx H_large S phi
      (fun a b => valid a && valid b && m4Ne C caseBU a b) hneRel
      (fun a b => valid a && valid b && m4Good C maskCore a b) hgoodEdge
      (fun c a => valid a && m4Avoids C maskCore c a) havoidsRel
      T' hchk'
  have hhit_core : ∀ c : Fin 4, ∀ a : Fin (C + 10),
      m4InList C (m4CoreList C caseBU (Tz c)) a = true → isMatched F c (phi a) := by
    intro c a ha
    obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp ha
    exact isMatched_mfOfIdx_of_any c a (List.any_eq_true.mpr ⟨p, hCoreSubT' c p hp, hpa⟩)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro r hr c
    have h1 := List.all_eq_true.mp hZCov r (List.mem_finRange r)
    simp only [hr, decide_true, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 c (List.mem_finRange c)
    rw [← hphi_z r]
    exact hhit_core c ⟨C + r.1, by omega⟩ h2
  · intro c v hvZ hvnotZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨p, hp, hpv⟩ := hm
    have hv := hT'val c p hp
    have hnot : ∀ a : Fin (C + 10), valid a = true → phi a ≠ v := by
      intro a hva heq
      by_cases hmid : C ≤ a.1 ∧ a.1 < C + 5
      · have hlt : a.1 < C + z.1 := by
          dsimp only [valid] at hva; rw [if_neg (by omega), if_pos hmid.2] at hva
          exact of_decide_eq_true hva
        have hpeq : phi a = zs ⟨a.1 - C, by omega⟩ := by
          dsimp only [phi]; rw [dif_neg (by omega), dif_pos hmid.2]
        exact hvnotZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) (heq.symm.trans hpeq)
      · obtain ⟨i, hi⟩ := hphi_in_some_B_of_nonZ a hva (by omega)
        exact hvZ i (heq ▸ hi)
    rcases hpv with rfl | rfl
    · exact hnot p.1 hv.1 rfl
    · exact hnot p.2 hv.2 rfl
  · intro v ⟨i, hvi⟩
    by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
    · obtain ⟨j, hji, hvj⟩ := htwo
      have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
    · push_neg at htwo
      have hge1 := sum_deg_five_ge_one_block B v i hvi
      by_cases h5 : 5 ≤ (B i).card
      · omega
      · by_cases hcore : v ∈ coreSet
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hcore
          have hma : maskCore a i = true := (hCoreMem a i).mpr hvi
          have hdeg1 : (List.finRange 5).countP (fun k => maskCore a k) = 1 :=
            (countP_fin5_eq_one_iff (maskCore a) i hma).mpr (fun j hji => by
              cases hj : maskCore a j
              · rfl
              · exact (htwo j hji ((hCoreMem a j).mp hj)).elim)
          have ha_ok := List.all_eq_true.mp hCoreCov a (List.mem_finRange a)
          simp only [hdeg1, beq_self_eq_true, Bool.not_true, Bool.false_or] at ha_ok
          have hai_ok := List.all_eq_true.mp ha_ok i (List.mem_finRange i)
          simp only [hma, Bool.not_true, Bool.false_or] at hai_ok
          by_cases hcs3 : (List.finRange C).countP (fun b => maskCore b i) = 3
          · simp only [hcs3, beq_self_eq_true, ↓reduceIte] at hai_ok
            cases hbu : caseBU i with
            | none =>
              rw [hbu] at hai_ok
              have h2 : 2 ≤ (List.finRange 4).countP (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hai_ok
              have hcov2 := cov_ge_of_countP (F := F) (v := core a)
                (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
                (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
            | some u =>
              rw [hbu] at hai_ok
              by_cases hau : a = u
              · subst hau; simp only [beq_self_eq_true, ↓reduceIte] at hai_ok
                obtain ⟨c1, _, hc1⟩ := List.any_eq_true.mp hai_ok
                obtain ⟨c2, _, hc2⟩ := List.any_eq_true.mp hc1
                simp only [Bool.and_eq_true, bne_iff_ne] at hc2
                have hm1 : isMatched F c1 (core a) := by
                  rw [← hphi_core a]; exact hhit_core c1 ⟨a.1, by omega⟩ hc2.1.2
                by_cases hcard4 : (B i).card = 4
                · have := cov_ge_of_isMatched_one c1 hm1; omega
                · have hcard3 : (B i).card = 3 := by have := hB3 i; omega
                  have hphi_sw : phi ⟨C + 5 + i.1, by omega⟩ = core a := by
                    dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega)]
                    have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
                    rw [hi_eq, dif_neg (by omega), hbu]
                  have hm2 : isMatched F c2 (core a) := by
                    rw [← hphi_sw]; exact hhit_core c2 ⟨C + 5 + i.1, by omega⟩ hc2.2
                  have := cov_ge_of_isMatched_two c1 c2 hc2.1.1 hm1 hm2; omega
              · have hne_au : (a == u) = false := beq_false_of_ne hau
                simp only [hne_au, Bool.false_eq_true, ↓reduceIte] at hai_ok
                have h2 : 2 ≤ (List.finRange 4).countP (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
                  of_decide_eq_true hai_ok
                have hcov2 := cov_ge_of_countP (F := F) (v := core a)
                  (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
                  (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
                have := hB3 i; omega
          · have hcs_ne : ((List.finRange C).countP (fun b => maskCore b i) == 3) = false := beq_false_of_ne hcs3
            simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte] at hai_ok
            have h1 : 1 ≤ (List.finRange 4).countP (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩) :=
              of_decide_eq_true hai_ok
            have hcov1 := cov_ge_of_countP (F := F) (v := core a)
              (fun c => m4InList C (m4CoreList C caseBU (Tz c)) ⟨a.1, by omega⟩)
              (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
            have hge4 : 4 ≤ (B i).card := by
              have hle := card_le_card (inter_subset_left (s₁ := B i) (s₂ := coreSet))
              have := hcoreSize_ge3 i; rw [hcoreSize i] at hle this; omega
            omega
        · have hv_sdiff : v ∈ B i \ coreSet := mem_sdiff.mpr ⟨hvi, hcore⟩
          have hne_sdiff : (B i \ coreSet).Nonempty := ⟨v, hv_sdiff⟩
          have hsum_card := Finset.card_sdiff_add_card_inter (B i) coreSet
          have hge3 := hcoreSize_ge3 i
          have hpos_sd : 1 ≤ (B i \ coreSet).card := card_pos.mpr hne_sdiff
          have hcard4 : (B i).card = 4 := by omega
          have hcs3 : (B i ∩ coreSet).card = 3 := by omega
          have hsd1 : (B i \ coreSet).card = 1 := by omega
          have hphi_v : phi ⟨C + 5 + i.1, by omega⟩ = v := by
            dsimp only [phi]; rw [dif_neg (by omega), dif_neg (by omega)]
            have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
            simp only [hi_eq, hcard4, hne_sdiff, and_self, ↓reduceDIte]
            obtain ⟨w, hw⟩ := card_eq_one.mp hsd1
            have h1 : hne_sdiff.choose = w := mem_singleton.mp (hw ▸ hne_sdiff.choose_spec)
            have h2 : v = w := mem_singleton.mp (hw ▸ hv_sdiff)
            exact h1.trans h2.symm
          have hcs3' : (List.finRange C).countP (fun b => maskCore b i) = 3 := by
            rw [← hcoreSize i]; exact hcs3
          cases hbu : caseBU i with
          | some u =>
            have hbu_ok := List.all_eq_true.mp hBU i (List.mem_finRange i)
            rw [hbu] at hbu_ok
            simp only [Bool.and_eq_true, beq_iff_eq] at hbu_ok
            have hu_ok := List.all_eq_true.mp hCoreCov u (List.mem_finRange u)
            simp only [hbu_ok.1.2, beq_self_eq_true, Bool.not_true, Bool.false_or] at hu_ok
            have hui_ok := List.all_eq_true.mp hu_ok i (List.mem_finRange i)
            simp only [hbu_ok.1.1, Bool.not_true, Bool.false_or, hcs3', beq_self_eq_true, ↓reduceIte, hbu] at hui_ok
            obtain ⟨c1, _, hc1⟩ := List.any_eq_true.mp hui_ok
            obtain ⟨c2, _, hc2⟩ := List.any_eq_true.mp hc1
            simp only [Bool.and_eq_true] at hc2
            have hm : isMatched F c2 v := by
              rw [← hphi_v]; exact hhit_core c2 ⟨C + 5 + i.1, by omega⟩ hc2.2
            have := cov_ge_of_isMatched_one c2 hm; omega
          | none =>
            have hopt_i := List.all_eq_true.mp hOptCov i (List.mem_finRange i)
            simp only [hcs3', beq_self_eq_true, hbu, Option.isNone_none, Bool.and_self,
                       Bool.not_true, Bool.false_or, Bool.and_eq_true] at hopt_i
            obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hopt_i.1
            obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp hc
            have hother := List.all_eq_true.mp (List.all_eq_true.mp hopt_i.2 c (List.mem_finRange c)) p hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hother
            have hact_i : active i = true := by
              dsimp only [active]; simp [hcard4, hne_sdiff]
            have hkeep_i : keep ⟨C + 5 + i.1, by omega⟩ = true := by
              dsimp only [keep]; rw [dif_neg (by omega)]
              have hi_eq : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
              rw [hi_eq]; exact hact_i
            have hle_k : ∀ a : Fin (C + 10), m4IsCoreIdx C caseBU a = true → keep a = true := by
              intro a ha; dsimp only [keep, m4IsCoreIdx] at ha ⊢
              by_cases hlt : a.1 < C + 5
              · rw [dif_pos hlt]
              · rw [dif_neg hlt] at ha ⊢; simp [active, ha]
            have hpT' : p ∈ T' c := by
              apply List.mem_filter.mpr; refine ⟨hp, ?_⟩
              simp only [Bool.and_eq_true]
              simp only [Bool.or_eq_true, beq_iff_eq] at hpa
              rcases hpa with h1 | h2
              · refine ⟨h1 ▸ hkeep_i, hle_k p.2 ?_⟩
                have hval1 : p.1.1 = C + 5 + i.1 := congrArg Fin.val h1
                rcases hother.1 with hf | ht
                · simp [hval1] at hf
                · exact ht
              · refine ⟨hle_k p.1 ?_, h2 ▸ hkeep_i⟩
                have hval2 : p.2.1 = C + 5 + i.1 := congrArg Fin.val h2
                rcases hother.2 with hf | ht
                · simp [hval2] at hf
                · exact ht
            have hm : isMatched F c v := by
              rw [← hphi_v]
              exact isMatched_mfOfIdx_of_any c ⟨C + 5 + i.1, by omega⟩ (List.any_eq_true.mpr ⟨p, hpT', hpa⟩)
            have := cov_ge_of_isMatched_one c hm; omega

lemma solve_m4_pattern {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (core : Fin C → Fin n) (hCoreInj : Function.Injective core)
    (maskCore : Fin C → Fin 5 → Bool)
    (hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, maskCore a i = true ↔ core a ∈ B i)
    (hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core)
    (caseBU : Fin 5 → Option (Fin C))
    (T : Fin 6 → Fin 4 → List (Fin (C + 10) × Fin (C + 10)))
    (hAll : m4CheckAll C maskCore caseBU T = true) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 5)).image B
  let S : Fin 4 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3, B 4]
  let V_S : Finset (Fin n) := B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4
  let Z : Finset (Fin n) := univ \ V_S
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i hvi
    apply (mem_sdiff.mp hv).2; dsimp only [V_S]
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hvi)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hvi)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvi))
    · exact mem_union_left _ (mem_union_right _ hvi)
    · exact mem_union_right _ hvi
  have hVS_or_Z : ∀ v : Fin n, v ∈ Z ∨ ∃ i : Fin 5, v ∈ B i := by
    intro v
    by_cases hv : v ∈ V_S
    · right; dsimp only [V_S] at hv; simp only [mem_union] at hv
      rcases hv with (((h | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    · exact Or.inl (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
  -- Helper: extract dummy w c ∈ V_S \ S c from m4CheckTable 0
  have hdummyW : ∃ w : Fin 4 → Fin n, (∀ c, w c ∉ Z) ∧ (∀ c, w c ∉ S c) := by
    have hT0 := List.all_eq_true.mp hAll 0 (List.mem_finRange 0)
    unfold m4CheckTable at hT0
    simp only [Bool.and_eq_true] at hT0
    have hDegPos := hT0.1.1.2.1.2
    have hAv := hT0.1.1.2.2
    have hex : ∀ c : Fin 4, ∃ v : Fin n, v ∉ Z ∧ v ∉ S c := by
      intro c
      have hc := List.all_eq_true.mp hAv c (List.mem_finRange c)
      obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
      refine ⟨core a, ?_, ?_⟩
      · intro hZ
        have hp := of_decide_eq_true (List.all_eq_true.mp hDegPos a (List.mem_finRange a))
        obtain ⟨i, hi⟩ := (countP_fin5_pos_iff (maskCore a)).mp hp
        exact hZ_notB (core a) hZ i ((hCoreMem a i).mp hi)
      · have hmk : ∀ i : Fin 5, m4Mask C maskCore ⟨a.1, by omega⟩ i = maskCore a i := fun i => by
          dsimp only [m4Mask]; rw [dif_pos a.2]
        dsimp only [m4Avoids] at ha
        fin_cases c <;> dsimp only [S] at ha ⊢
        · rw [hmk 0, hmk 1] at ha
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at ha
          change core a ∉ B 0 ∪ B 1; rw [mem_union, not_or]
          exact ⟨(fun h => by rw [(hCoreMem a 0).mpr h] at ha; cases ha.1),
                 (fun h => by rw [(hCoreMem a 1).mpr h] at ha; cases ha.2)⟩
        · rw [hmk 2] at ha; simp only [Bool.not_eq_true'] at ha
          exact fun h => by rw [(hCoreMem a 2).mpr h] at ha; cases ha
        · rw [hmk 3] at ha; simp only [Bool.not_eq_true'] at ha
          exact fun h => by rw [(hCoreMem a 3).mpr h] at ha; cases ha
        · rw [hmk 4] at ha; simp only [Bool.not_eq_true'] at ha
          exact fun h => by rw [(hCoreMem a 4).mpr h] at ha; cases ha
    exact ⟨fun c => (hex c).choose, fun c => (hex c).choose_spec.1, fun c => (hex c).choose_spec.2⟩
  by_cases hz5 : Z.card ≤ 5
  · obtain ⟨zs, hzs_mem, hzs_ne, hzs_surj⟩ := exists_enum_le_five Z (core ⟨0, hCpos⟩) hz5
    let zf : Fin 6 := ⟨Z.card, by omega⟩
    have hTz := List.all_eq_true.mp hAll zf (List.mem_finRange zf)
    obtain ⟨F, hF_Z, _, hF_VS⟩ := solve_m4_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
      hInterInCore caseBU zf (T zf) hTz zs (fun r hr => hZ_notB (zs r) (hzs_mem r hr)) hzs_ne
    refine ⟨F, fun v => ?_⟩
    rw [sum_deg_five B hBinj v]
    rcases hVS_or_Z v with hvZ | hvVS
    · obtain ⟨r, hr, rfl⟩ := hzs_surj v hvZ
      have hcov : cov F (zs r) = 4 := cov_eq_m_of_forall (hF_Z r hr)
      omega
    · exact hF_VS v hvVS
  · -- Z.card ≥ 6: if even, T 0 + circleZFamily Z; if odd, pick z0 ∈ Z, T 1 on z0 + circleZFamily (Z.erase z0)!
    obtain ⟨w, hw_notZ, hw_notS⟩ := hdummyW
    by_cases heven : Z.card % 2 = 0
    · have hT0 := List.all_eq_true.mp hAll 0 (List.mem_finRange 0)
      obtain ⟨F0, _, hF0_noZ, hF0_VS⟩ := solve_m4_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
        hInterInCore caseBU 0 (T 0) hT0 (fun _ => core ⟨0, hCpos⟩) (fun _ h => by omega) (fun _ _ h => by omega)
      have hZ_disj_B : ∀ X ∈ H_large, Disjoint Z X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact disjoint_left.mpr (fun v hv => hZ_notB v hv i)
      have hZ_disj_S : ∀ c : Fin 4, Disjoint Z (S c) := fun c =>
        disjoint_left.mpr (fun v hv => by fin_cases c <;> simp [S, hZ_notB v hv])
      have hbig : (Z.card % 2 = 1 ∧ 4 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 4 + 1 ≤ Z.card) := Or.inr ⟨heven, by omega⟩
      obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
      have hdisj : ∀ c : Fin 4, ∀ v : Fin n, ¬ (isMatched F0 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ : v ∈ Z
        · exact hF0_noZ c v (hZ_notB v hvZ) (fun _ h => by omega) h1
        · have := (hFZ_only c v hvZ h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 4, Disjoint (F0.M c₁) (FZ.M c₂) := fun c₁ c₂ =>
        disjoint_left.mpr (fun e he1 he2 => by
          obtain ⟨x, hx, hxZ⟩ := hFZ_hit c₂ e he2
          exact hF0_noZ c₁ x (hZ_notB x hxZ) (fun _ h => by omega) ⟨e, he1, hx⟩)
      refine ⟨unionMF F0 FZ hdisj hedisj, fun v => ?_⟩
      rw [sum_deg_five B hBinj v]
      rcases hVS_or_Z v with hvZ | hvVS
      · have hcov : cov (unionMF F0 FZ hdisj hedisj) v = 4 :=
          cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inr (hFZ_cov v hvZ c)))
        omega
      · have hmono : cov F0 v ≤ cov (unionMF F0 FZ hdisj hedisj) v := by
          unfold cov; apply card_le_card; intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF0_VS v hvVS; omega
    · -- Z.card ≥ 7, odd!
      obtain ⟨z0, hz0⟩ := card_pos.mp (by omega : 0 < Z.card)
      let Z' : Finset (Fin n) := Z.erase z0
      have hZ'card : Z'.card = Z.card - 1 := card_erase_of_mem hz0
      have hZ'even : Z'.card % 2 = 0 := by omega
      have hT1 := List.all_eq_true.mp hAll 1 (List.mem_finRange 1)
      let zs1 : Fin 5 → Fin n := fun _ => z0
      obtain ⟨F1, hF1_z0, hF1_noZ', hF1_VS⟩ := solve_m4_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
        hInterInCore caseBU 1 (T 1) hT1 zs1 (fun _ _ => hZ_notB z0 hz0) (fun r t hr ht hne => by
          have : r = t := Fin.ext (by omega); exact (hne this).elim)
      have hZ'_disj_B : ∀ X ∈ H_large, Disjoint Z' X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact disjoint_left.mpr (fun v hv => hZ_notB v (mem_of_mem_erase hv) i)
      have hZ'_disj_S : ∀ c : Fin 4, Disjoint Z' (S c) := fun c =>
        disjoint_left.mpr (fun v hv => by fin_cases c <;> simp [S, hZ_notB v (mem_of_mem_erase hv)])
      have hw_notZ' : ∀ c, w c ∉ Z' := fun c h => hw_notZ c (mem_of_mem_erase h)
      have hbig : (Z'.card % 2 = 1 ∧ 4 ≤ Z'.card) ∨ (Z'.card % 2 = 0 ∧ 4 + 1 ≤ Z'.card) := Or.inr ⟨hZ'even, by omega⟩
      obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large S Z' hZ'_disj_B hZ'_disj_S w hw_notZ' hw_notS hbig
      have hdisj : ∀ c : Fin 4, ∀ v : Fin n, ¬ (isMatched F1 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ' : v ∈ Z'
        · exact hF1_noZ' c v (hZ_notB v (mem_of_mem_erase hvZ'))
            (fun r _ => (mem_erase.mp hvZ').1) h1
        · have := (hFZ_only c v hvZ' h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 4, Disjoint (F1.M c₁) (FZ.M c₂) := fun c₁ c₂ =>
        disjoint_left.mpr (fun e he1 he2 => by
          obtain ⟨x, hx, hxZ'⟩ := hFZ_hit c₂ e he2
          exact hF1_noZ' c₁ x (hZ_notB x (mem_of_mem_erase hxZ'))
            (fun r _ => (mem_erase.mp hxZ').1) ⟨e, he1, hx⟩)
      refine ⟨unionMF F1 FZ hdisj hedisj, fun v => ?_⟩
      rw [sum_deg_five B hBinj v]
      rcases hVS_or_Z v with hvZ | hvVS
      · by_cases hv0 : v = z0
        · subst hv0
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 4 :=
            cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inl (hF1_z0 0 (by simp) c)))
          omega
        · have hvZ' : v ∈ Z' := mem_erase.mpr ⟨hv0, hvZ⟩
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 4 :=
            cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inr (hFZ_cov v hvZ' c)))
          omega
      · have hmono : cov F1 v ≤ cov (unionMF F1 FZ hdisj hedisj) v := by
          unfold cov; apply card_le_card; intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF1_VS v hvVS; omega


/- ### Generic `m = 5` Pattern Solver (for all 5 `K₅` types) -/

inductive M5Mode (C : ℕ) where
  | sw2Pair (u v : Fin C)
  | sw3Opt1 (u : Fin C)
  | opt2
  | opt1
  deriving DecidableEq

def m5Mask (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (a : Fin (C + 15)) (i : Fin 5) : Bool :=
  if h : a.1 < C then maskCore ⟨a.1, h⟩ i
  else if a.1 < C + 5 then false
  else if a.1 < C + 10 then a.1 - (C + 5) == i.1
  else a.1 - (C + 10) == i.1

def m5Ne (C : ℕ) (mode : Fin 5 → M5Mode C) (a b : Fin (C + 15)) : Bool :=
  (a != b) &&
  (List.finRange 5).all (fun i =>
    let s1 := C + 5 + i.1
    let s2 := C + 10 + i.1
    let badPair (x y : ℕ) : Bool := (a.1 == x && b.1 == y) || (b.1 == x && a.1 == y)
    match mode i with
    | .sw2Pair u v => !(badPair u.1 s1 || badPair v.1 s2 || badPair s1 s2)
    | .sw3Opt1 u => !(badPair u.1 s1 || badPair s1 s2)
    | .opt2 => !(badPair s1 s2)
    | .opt1 => true)

def m5Good (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (a b : Fin (C + 15)) : Bool :=
  (List.finRange 5).all (fun i => !(m5Mask C maskCore a i && m5Mask C maskCore b i))

def m5Avoids (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (c : Fin 5) (a : Fin (C + 15)) : Bool :=
  !(m5Mask C maskCore a c)

def m5IsCoreIdx (C : ℕ) (mode : Fin 5 → M5Mode C) (a : Fin (C + 15)) : Bool :=
  if a.1 < C + 5 then true
  else if h : a.1 < C + 10 then
    match mode ⟨a.1 - (C + 5), by omega⟩ with
    | .sw2Pair _ _ => true
    | .sw3Opt1 _ => true
    | _ => false
  else
    match mode ⟨a.1 - (C + 10), by omega⟩ with
    | .sw2Pair _ _ => true
    | _ => false

def m5CoreList (C : ℕ) (mode : Fin 5 → M5Mode C)
    (L : List (Fin (C + 15) × Fin (C + 15))) : List (Fin (C + 15) × Fin (C + 15)) :=
  L.filter (fun p => m5IsCoreIdx C mode p.1 && m5IsCoreIdx C mode p.2)

def m5InList (C : ℕ) (L : List (Fin (C + 15) × Fin (C + 15))) (a : Fin (C + 15)) : Bool :=
  L.any (fun p => p.1 == a || p.2 == a)

def m5CheckTable (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (T : Fin 5 → List (Fin (C + 15) × Fin (C + 15))) : Bool :=
  let coreSize (i : Fin 5) : ℕ := (List.finRange C).countP (fun a => maskCore a i)
  let degCore (a : Fin C) : ℕ := (List.finRange 5).countP (fun i => maskCore a i)
  let Tc (c : Fin 5) := m5CoreList C mode (T c)
  let okCheck := checkIdxTable (m5Ne C mode) (m5Good C maskCore) (m5Avoids C maskCore) T
  let okZRange := (List.finRange 5).all (fun c => (T c).all (fun p =>
    (!(C ≤ p.1.1 && p.1.1 < C + 5) || p.1.1 < C + z.1) &&
    (!(C ≤ p.2.1 && p.2.1 < C + 5) || p.2.1 < C + z.1)))
  let okZCov := (List.finRange 5).all (fun r => !(r.1 < z.1) ||
    (List.finRange 5).all (fun c => m5InList C (Tc c) ⟨C + r.1, by omega⟩))
  let okMode := (List.finRange 5).all (fun i =>
    match mode i with
    | .sw2Pair u v =>
      (u != v) && maskCore u i && (degCore u == 1) &&
      maskCore v i && (degCore v == 1) && (coreSize i == 3) &&
      (2 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨u.1, by omega⟩)) &&
      (2 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨v.1, by omega⟩)) &&
      (3 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨u.1, by omega⟩ || m5InList C (Tc c) ⟨C + 5 + i.1, by omega⟩)) &&
      (3 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨v.1, by omega⟩ || m5InList C (Tc c) ⟨C + 10 + i.1, by omega⟩)) &&
      (List.finRange 5).any (fun c1 => (List.finRange 5).any (fun c2 =>
        (c1 != c2) && m5InList C (Tc c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (Tc c2) ⟨C + 10 + i.1, by omega⟩))
    | .sw3Opt1 u =>
      maskCore u i && (degCore u == 1) && (coreSize i == 3) &&
      (2 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨u.1, by omega⟩)) &&
      (3 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨u.1, by omega⟩ || m5InList C (Tc c) ⟨C + 5 + i.1, by omega⟩)) &&
      (List.finRange 5).any (fun c1 => (List.finRange 5).any (fun c2 =>
        (c1 != c2) && m5InList C (Tc c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (T c2) ⟨C + 10 + i.1, by omega⟩)) &&
      (List.finRange 5).all (fun c => (T c).all (fun p =>
        (!(p.1.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.1)))
    | .opt2 =>
      (coreSize i == 3) &&
      (List.finRange 5).any (fun c1 => (List.finRange 5).any (fun c2 =>
        (c1 != c2) && m5InList C (T c1) ⟨C + 5 + i.1, by omega⟩ && m5InList C (T c2) ⟨C + 10 + i.1, by omega⟩)) &&
      (List.finRange 5).all (fun c => (T c).all (fun p =>
        (!(p.1.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.1) &&
        (!(p.1.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 10 + i.1) || m5IsCoreIdx C mode p.1)))
    | .opt1 =>
      (coreSize i == 4) &&
      (List.finRange 5).any (fun c => m5InList C (T c) ⟨C + 5 + i.1, by omega⟩) &&
      (List.finRange 5).all (fun c => (T c).all (fun p =>
        (!(p.1.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.2) &&
        (!(p.2.1 == C + 5 + i.1) || m5IsCoreIdx C mode p.1) &&
        (p.1.1 != C + 10 + i.1) && (p.2.1 != C + 10 + i.1))))
  let okCoreDeg := (List.finRange C).all (fun a =>
    (1 ≤ degCore a) &&
    -- Every deg-1 core vertex in block i must be one of the mode's named u/v!
    (!(degCore a == 1) ||
      (List.finRange 5).all (fun i => !(maskCore a i) ||
        match mode i with
        | .sw2Pair u v => (a == u) || (a == v)
        | .sw3Opt1 u => (a == u)
        | _ => false)) &&
    -- Every deg-2 core vertex between two coreSize==3 blocks needs cov >= 1 in Tc!
    (!(degCore a == 2) ||
      (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
        !(i != j && maskCore a i && maskCore a j && coreSize i == 3 && coreSize j == 3) ||
        (1 ≤ (List.finRange 5).countP (fun c => m5InList C (Tc c) ⟨a.1, by omega⟩))))))
  let okAvoid := (List.finRange 5).all (fun c =>
    (List.finRange C).any (fun a => m5Avoids C maskCore c ⟨a.1, by omega⟩))
  okCheck && okZRange && okZCov && okMode && okCoreDeg && okAvoid

def m5CheckAll (C : ℕ) (maskCore : Fin C → Fin 5 → Bool) (mode : Fin 5 → M5Mode C)
    (T : Fin 6 → Fin 5 → List (Fin (C + 15) × Fin (C + 15))) : Bool :=
  (List.finRange 6).all (fun z => m5CheckTable C maskCore mode z (T z))

private def m5Active1 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) : Bool :=
  match mode i with
  | .sw2Pair _ _ => true
  | .sw3Opt1 _ => true
  | .opt2 => ((B i).card == 4 || (B i).card == 5)
  | .opt1 => ((B i).card == 5)

private def m5Active2 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) : Bool :=
  match mode i with
  | .sw2Pair _ _ => true
  | .sw3Opt1 _ => ((B i).card == 4 || (B i).card == 5)
  | .opt2 => ((B i).card == 4 || (B i).card == 5)
  | .opt1 => false

private def m5Keep {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C)
    (a : Fin (C + 15)) : Bool :=
  if a.1 < C + 5 then true
  else if h : a.1 < C + 10 then m5Active1 B mode ⟨a.1 - (C + 5), by omega⟩
  else m5Active2 B mode ⟨a.1 - (C + 10), by omega⟩

private def m5Valid {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (a : Fin (C + 15)) : Bool :=
  if a.1 < C then true
  else if a.1 < C + 5 then decide (a.1 < C + z.1)
  else if h : a.1 < C + 10 then m5Active1 B mode ⟨a.1 - (C + 5), by omega⟩
  else m5Active2 B mode ⟨a.1 - (C + 10), by omega⟩

private noncomputable def m5X1 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n) (i : Fin 5) : Fin n :=
  if h : (B i \ univ.image core).Nonempty then h.choose else core ⟨0, hCpos⟩

private noncomputable def m5X2 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n) (i : Fin 5) : Fin n :=
  if h : ((B i \ univ.image core).erase (m5X1 hCpos B core i)).Nonempty then h.choose else m5X1 hCpos B core i

private noncomputable def m5Phi {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (a : Fin (C + 15)) : Fin n :=
  if h1 : a.1 < C then core ⟨a.1, h1⟩
  else if h2 : a.1 < C + 5 then zs ⟨a.1 - C, by omega⟩
  else if h3 : a.1 < C + 10 then
    let i : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
    match mode i with
    | .sw2Pair u _ => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B core i else core u
    | .sw3Opt1 u => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B core i else core u
    | .opt2 => m5X1 hCpos B core i
    | .opt1 => m5X1 hCpos B core i
  else
    let i : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
    match mode i with
    | .sw2Pair _ v => if (B i).card = 4 then m5X1 hCpos B core i else if (B i).card = 5 then m5X2 hCpos B core i else core v
    | .sw3Opt1 _ => if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i
    | .opt2 => if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i
    | .opt1 => core ⟨0, hCpos⟩

private lemma m5X1_spec {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n) (i : Fin 5)
    (h : (B i \ univ.image core).Nonempty) : m5X1 hCpos B core i ∈ B i \ univ.image core := by
  unfold m5X1; rw [dif_pos h]; exact h.choose_spec

private lemma m5X2_spec {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n) (i : Fin 5)
    (h2 : 2 ≤ (B i \ univ.image core).card) :
    m5X2 hCpos B core i ∈ B i \ univ.image core ∧ m5X2 hCpos B core i ≠ m5X1 hCpos B core i := by
  have h1 : (B i \ univ.image core).Nonempty := card_pos.mp (by omega)
  have her : ((B i \ univ.image core).erase (m5X1 hCpos B core i)).Nonempty := by
    apply card_pos.mp; rw [card_erase_of_mem (m5X1_spec hCpos B core i h1)]; omega
  unfold m5X2; rw [dif_pos her]
  exact ⟨mem_of_mem_erase her.choose_spec, (mem_erase.mp her.choose_spec).1⟩

private lemma m5_badPair_symm (a b x y : ℕ) :
    ((a == x && b == y) || (b == x && a == y)) = ((b == x && a == y) || (a == x && b == y)) :=
  Bool.or_comm _ _

private lemma m5Phi_s1 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (i : Fin 5) :
    m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ =
      match mode i with
      | .sw2Pair u _ => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B core i else core u
      | .sw3Opt1 u => if (B i).card = 4 ∨ (B i).card = 5 then m5X1 hCpos B core i else core u
      | .opt2 => m5X1 hCpos B core i
      | .opt1 => m5X1 hCpos B core i := by
  unfold m5Phi; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have hi : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Phi_s2 {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n)
    (mode : Fin 5 → M5Mode C) (zs : Fin 5 → Fin n) (i : Fin 5) :
    m5Phi hCpos B core mode zs ⟨C + 10 + i.1, by omega⟩ =
      match mode i with
      | .sw2Pair _ v => if (B i).card = 4 then m5X1 hCpos B core i else if (B i).card = 5 then m5X2 hCpos B core i else core v
      | .sw3Opt1 _ => if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i
      | .opt2 => if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i
      | .opt1 => core ⟨0, hCpos⟩ := by
  unfold m5Phi; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hi : (⟨C + 10 + i.1 - (C + 10), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Keep_s1 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) :
    m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = m5Active1 B mode i := by
  unfold m5Keep; dsimp only
  rw [if_neg (by omega), dif_pos (by omega)]
  have hi : (⟨C + 5 + i.1 - (C + 5), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5Keep_s2 {n C : ℕ} (B : Fin 5 → Finset (Fin n)) (mode : Fin 5 → M5Mode C) (i : Fin 5) :
    m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = m5Active2 B mode i := by
  unfold m5Keep; dsimp only
  rw [if_neg (by omega), dif_neg (by omega)]
  have hi : (⟨C + 10 + i.1 - (C + 10), by omega⟩ : Fin 5) = i := by ext; simp
  rw [hi]

private lemma m5_build_mf {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n))
    (core : Fin C → Fin n) (hCoreInj : Function.Injective core)
    (maskCore : Fin C → Fin 5 → Bool)
    (hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, maskCore a i = true ↔ core a ∈ B i)
    (hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core)
    (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (Tz : Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hTz : m5CheckTable C maskCore mode z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 5, isMatched F c (zs r)) ∧
      (∀ c : Fin 5, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ c : Fin 5, ∀ a : Fin (C + 15),
        m5InList C (m5CoreList C mode (Tz c)) a = true → isMatched F c (m5Phi hCpos B core mode zs a)) ∧
      (∀ c : Fin 5, ∀ a : Fin (C + 15),
        m5Keep B mode a = true → m5InList C (Tz c) a = true →
        (∀ p ∈ Tz c, (p.1.1 = a.1 → m5IsCoreIdx C mode p.2 = true) ∧
          (p.2.1 = a.1 → m5IsCoreIdx C mode p.1 = true)) →
        isMatched F c (m5Phi hCpos B core mode zs a)) := by
  let H_large := (univ : Finset (Fin 5)).image B
  let coreSet : Finset (Fin n) := univ.image core
  let phi := m5Phi hCpos B core mode zs
  let keep := m5Keep B mode
  let valid := m5Valid B mode z
  unfold m5CheckTable at hTz
  simp only [Bool.and_eq_true] at hTz
  obtain ⟨⟨⟨⟨⟨hChk, hZRange⟩, hZCov⟩, hMode⟩, hCoreDeg⟩, _hAvoid⟩ := hTz
  have hcoreSize : ∀ i : Fin 5, (B i ∩ coreSet).card = (List.finRange C).countP (fun a => maskCore a i) := by
    intro i
    have h1 : B i ∩ coreSet = (univ.filter (fun a : Fin C => maskCore a i = true)).image core := by
      ext v; simp only [mem_inter, coreSet, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hCoreMem a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hCoreMem a i).mp ha, a, rfl⟩
    rw [h1, card_image_of_injective _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hcore_in_some_B : ∀ a : Fin C, ∃ i : Fin 5, core a ∈ B i := fun a => by
    have ha := List.all_eq_true.mp hCoreDeg a (List.mem_finRange a)
    simp only [Bool.and_eq_true] at ha
    obtain ⟨i, hi⟩ := (countP_fin5_pos_iff (maskCore a)).mp (of_decide_eq_true ha.1.1)
    exact ⟨i, (hCoreMem a i).mp hi⟩
  have hx_only : ∀ i : Fin 5, ∀ x ∈ B i \ coreSet, x ∈ B i ∧ ∀ j : Fin 5, j ≠ i → x ∉ B j := by
    intro i x hx
    have ⟨hxi, hxnc⟩ := mem_sdiff.mp hx
    exact ⟨hxi, fun j hji hxj => hxnc (hInterInCore i j hji.symm (mem_inter.mpr ⟨hxi, hxj⟩))⟩
  let T' : Fin 5 → List (Fin (C + 15) × Fin (C + 15)) :=
    fun c => (Tz c).filter (fun p => keep p.1 && keep p.2)
  have hT'sub : ∀ c, ∀ p ∈ T' c, p ∈ Tz c := fun c p hp => (List.mem_filter.mp hp).1
  have hT'val : ∀ c, ∀ p ∈ T' c, valid p.1 = true ∧ valid p.2 = true := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp2
    have hzr := List.all_eq_true.mp (List.all_eq_true.mp hZRange c (List.mem_finRange c)) p hp1
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hzr
    have mk : ∀ a : Fin (C + 15), keep a = true →
        ((C ≤ a.1 && a.1 < C + 5) = false ∨ decide (a.1 < C + z.1) = true) → valid a = true := by
      intro a hka hza
      dsimp only [valid, keep, m5Valid, m5Keep] at hka ⊢
      by_cases h1 : a.1 < C
      · rw [if_pos h1]
      · by_cases h2 : a.1 < C + 5
        · rw [if_neg h1, if_pos h2]
          rcases hza with h | h
          · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega
          · exact h
        · rw [if_neg h1, if_neg h2]; rw [if_neg h2] at hka; exact hka
    exact ⟨mk p.1 hp2.1 hzr.1, mk p.2 hp2.2 hzr.2⟩
  have hle_k : ∀ a : Fin (C + 15), m5IsCoreIdx C mode a = true → keep a = true := by
    intro a ha; dsimp only [keep, m5Keep, m5IsCoreIdx] at ha ⊢
    by_cases h1 : a.1 < C + 5
    · rw [if_pos h1]
    · rw [if_neg h1] at ha ⊢
      by_cases h2 : a.1 < C + 10
      · rw [dif_pos h2] at ha ⊢; dsimp only [m5Active1]
        cases hm : mode ⟨a.1 - (C + 5), by omega⟩ <;> rw [hm] at ha <;> simp_all
      · rw [dif_neg h2] at ha ⊢; dsimp only [m5Active2]
        cases hm : mode ⟨a.1 - (C + 10), by omega⟩ <;> rw [hm] at ha <;> simp_all
  have hCoreSubT' : ∀ c, ∀ p ∈ m5CoreList C mode (Tz c), p ∈ T' c := by
    intro c p hp
    have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true] at hp2
    exact List.mem_filter.mpr ⟨hp1, by simp only [Bool.and_eq_true]; exact ⟨hle_k p.1 hp2.1, hle_k p.2 hp2.2⟩⟩
  have hphi_z : ∀ r : Fin 5, phi ⟨C + r.1, by omega⟩ = zs r := fun r => by
    dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; dsimp only; omega
  have hcs_mode : ∀ i : Fin 5,
      match mode i with
      | .sw2Pair u v =>
        u ≠ v ∧ maskCore u i = true ∧ (List.finRange 5).countP (fun k => maskCore u k) = 1 ∧
        maskCore v i = true ∧ (List.finRange 5).countP (fun k => maskCore v k) = 1 ∧
        (B i ∩ coreSet).card = 3
      | .sw3Opt1 u =>
        maskCore u i = true ∧ (List.finRange 5).countP (fun k => maskCore u k) = 1 ∧
        (B i ∩ coreSet).card = 3
      | .opt2 => (B i ∩ coreSet).card = 3
      | .opt1 => (B i ∩ coreSet).card = 4 := by
    intro i
    have hm := List.all_eq_true.mp hMode i (List.mem_finRange i)
    cases hmi : mode i with
    | sw2Pair u v =>
      rw [hmi] at hm; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm
      exact ⟨hm.1.1.1.1.1.1.1.1.1.1, hm.1.1.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.1.1.2,
             hm.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.2, by rw [hcoreSize i]; exact hm.1.1.1.1.1.2⟩
    | sw3Opt1 u =>
      rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨hm.1.1.1.1.1.1, hm.1.1.1.1.1.2, by rw [hcoreSize i]; exact hm.1.1.1.1.2⟩
    | opt2 =>
      rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [hcoreSize i]; exact hm.1.1
    | opt1 =>
      rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [hcoreSize i]; exact hm.1.1
  have hsd_card : ∀ i : Fin 5, (B i \ coreSet).card + (B i ∩ coreSet).card = (B i).card :=
    fun i => Finset.card_sdiff_add_card_inter (B i) coreSet
  have hphi_mem_iff : ∀ a : Fin (C + 15), valid a = true → ∀ i : Fin 5,
      m5Mask C maskCore a i = true ↔ phi a ∈ B i := by
    intro a hva i
    dsimp only [m5Mask, phi, m5Phi, valid, m5Valid] at hva ⊢
    by_cases h1 : a.1 < C
    · rw [dif_pos h1, dif_pos h1]; exact hCoreMem ⟨a.1, h1⟩ i
    · by_cases h2 : a.1 < C + 5
      · rw [if_neg h1, if_pos h2] at hva
        rw [dif_neg h1, if_pos h2, dif_neg h1, dif_pos h2]
        have hlt : a.1 < C + z.1 := of_decide_eq_true hva
        simp [hzZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) i]
      · by_cases h3 : a.1 < C + 10
        · rw [if_neg h1, if_neg h2, dif_pos h3] at hva
          rw [dif_neg h1, if_neg h2, if_pos h3, dif_neg h1, dif_neg h2, dif_pos h3]
          set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
          have hj_eq : (a.1 - (C + 5) == i.1) = true ↔ j = i := by simp only [beq_iff_eq, Fin.ext_iff, j]
          rw [hj_eq]
          have hcm := hcs_mode j
          cases hmj : mode j with
          | sw2Pair u v =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            split_ifs with h45
            · have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · exact ⟨fun h => h ▸ (hCoreMem u j).mp hcm.2.1, fun h => by
                by_contra hji
                have hf := (countP_fin5_eq_one_iff (maskCore u) j hcm.2.1).mp hcm.2.2.1 i (Ne.symm hji)
                rw [(hCoreMem u i).mpr h] at hf; cases hf⟩
          | sw3Opt1 u =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            split_ifs with h45
            · have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · exact ⟨fun h => h ▸ (hCoreMem u j).mp hcm.1, fun h => by
                by_contra hji
                have hf := (countP_fin5_eq_one_iff (maskCore u) j hcm.1).mp hcm.2.1 i (Ne.symm hji)
                rw [(hCoreMem u i).mpr h] at hf; cases hf⟩
          | opt2 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hva; rw [hmj] at hva
            simp only [Bool.or_eq_true, beq_iff_eq] at hva
            have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
            have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
            exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt1 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hva; rw [hmj] at hva
            simp only [beq_iff_eq] at hva
            have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
            have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
            exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
        · rw [if_neg h1, if_neg h2, dif_neg h3] at hva
          rw [dif_neg h1, if_neg h2, if_neg h3, dif_neg h1, dif_neg h2, dif_neg h3]
          set j : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
          have hj_eq : (a.1 - (C + 10) == i.1) = true ↔ j = i := by simp only [beq_iff_eq, Fin.ext_iff, j]
          rw [hj_eq]
          have hcm := hcs_mode j
          cases hmj : mode j with
          | sw2Pair u v =>
            rw [hmj] at hcm; dsimp only at hcm ⊢
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · by_cases h5 : (B j).card = 5
              · rw [if_neg h4, if_pos h5]
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
                have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B core j) hx2m
                exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
              · rw [if_neg h4, if_neg h5]
                exact ⟨fun h => h ▸ (hCoreMem v j).mp hcm.2.2.2.1, fun h => by
                  by_contra hji
                  have hf := (countP_fin5_eq_one_iff (maskCore v) j hcm.2.2.2.1).mp hcm.2.2.2.2.1 i (Ne.symm hji)
                  rw [(hCoreMem v i).mpr h] at hf; cases hf⟩
          | sw3Opt1 u =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hva; rw [hmj] at hva
            simp only [Bool.or_eq_true, beq_iff_eq] at hva
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · rw [if_neg h4]
              have h5 : (B j).card = 5 := by omega
              have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B core j) hx2m
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt2 =>
            rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hva; rw [hmj] at hva
            simp only [Bool.or_eq_true, beq_iff_eq] at hva
            by_cases h4 : (B j).card = 4
            · rw [if_pos h4]
              have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X1 hCpos B core j) (m5X1_spec hCpos B core j hne)
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
            · rw [if_neg h4]
              have h5 : (B j).card = 5 := by omega
              have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
              have ⟨hmem, hnot⟩ := hx_only j (m5X2 hCpos B core j) hx2m
              exact ⟨fun h => h ▸ hmem, fun h => by by_contra hji; exact hnot i (Ne.symm hji) h⟩
          | opt1 =>
            dsimp only [m5Active2] at hva; rw [hmj] at hva; cases hva
  have hphi_in_some_B : ∀ a : Fin (C + 15), valid a = true →
      (a.1 < C ∨ C + 5 ≤ a.1) → ∃ i : Fin 5, phi a ∈ B i := by
    intro a hva hor
    rcases hor with h1 | h2
    · obtain ⟨i, hi⟩ := hcore_in_some_B ⟨a.1, h1⟩
      exact ⟨i, by dsimp only [phi, m5Phi]; rw [dif_pos h1]; exact hi⟩
    · by_cases h3 : a.1 < C + 10
      · set j : Fin 5 := ⟨a.1 - (C + 5), by omega⟩
        refine ⟨j, (hphi_mem_iff a hva j).mp ?_⟩
        dsimp only [m5Mask]; rw [dif_neg (by omega), if_neg (by omega), if_pos h3]; simp [j]
      · set j : Fin 5 := ⟨a.1 - (C + 10), by omega⟩
        refine ⟨j, (hphi_mem_iff a hva j).mp ?_⟩
        dsimp only [m5Mask]; rw [dif_neg (by omega), if_neg (by omega), if_neg h3]; simp [j]
  have hneRel : ∀ a b : Fin (C + 15),
      (valid a && valid b && m5Ne C mode a b) = true → phi a ≠ phi b := by
    intro a b hab
    simp only [Bool.and_eq_true] at hab
    obtain ⟨⟨hva, hvb⟩, hne⟩ := hab
    unfold m5Ne at hne
    simp only [Bool.and_eq_true, bne_iff_ne] at hne
    obtain ⟨hne_ab, hmode_ne⟩ := hne
    by_cases haZ : C ≤ a.1 ∧ a.1 < C + 5
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · have hva' : a.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_pos haZ.2] at hva; exact of_decide_eq_true hva
        have hvb' : b.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hvb; rw [if_neg (by omega), if_pos hbZ.2] at hvb; exact of_decide_eq_true hvb
        dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos haZ.2, dif_neg (by omega), dif_pos hbZ.2]
        exact hzne ⟨a.1 - C, by omega⟩ ⟨b.1 - C, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (fun h => hne_ab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · obtain ⟨i, hi⟩ := hphi_in_some_B b hvb (by omega)
        have ha_not : phi a ∉ B i := (hphi_mem_iff a hva i).not.mp (by
          dsimp only [m5Mask]; rw [dif_neg (by omega), if_pos haZ.2]; simp)
        exact fun h => ha_not (h ▸ hi)
    · by_cases hbZ : C ≤ b.1 ∧ b.1 < C + 5
      · obtain ⟨i, hi⟩ := hphi_in_some_B a hva (by omega)
        have hb_not : phi b ∉ B i := (hphi_mem_iff b hvb i).not.mp (by
          dsimp only [m5Mask]; rw [dif_neg (by omega), if_pos hbZ.2]; simp)
        exact fun h => hb_not (h ▸ hi)
      · have hcore_vs_extra : ∀ (cIdx : Fin C) (eIdx : Fin (C + 15)),
            C + 5 ≤ eIdx.1 → valid eIdx = true →
            (∀ i : Fin 5,
              let s1 := C + 5 + i.1; let s2 := C + 10 + i.1
              let badPair (x y : ℕ) : Bool := (cIdx.1 == x && eIdx.1 == y) || (eIdx.1 == x && cIdx.1 == y)
              (match mode i with
              | .sw2Pair u v => !(badPair u.1 s1 || badPair v.1 s2 || badPair s1 s2)
              | .sw3Opt1 u => !(badPair u.1 s1 || badPair s1 s2)
              | .opt2 => !(badPair s1 s2)
              | .opt1 => true) = true) →
            core cIdx ≠ phi eIdx := by
          intro cIdx eIdx he hve hno
          dsimp only [phi, m5Phi, valid, m5Valid] at hve ⊢
          rw [if_neg (by omega), if_neg (by omega)] at hve
          rw [dif_neg (by omega), dif_neg (by omega)]
          by_cases h3 : eIdx.1 < C + 10
          · rw [dif_pos h3] at hve; rw [dif_pos h3]
            set j : Fin 5 := ⟨eIdx.1 - (C + 5), by omega⟩
            have hcm := hcs_mode j
            have hnoj := hno j
            have heval : eIdx.1 = C + 5 + j.1 := by dsimp [j]; omega
            cases hmj : mode j with
            | sw2Pair u v =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              split_ifs with h45
              · have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
                intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
              · intro h; have heq : cIdx = u := hCoreInj h
                have hcval : cIdx.1 = u.1 := congrArg Fin.val heq
                simp [hcval, heval] at hnoj
            | sw3Opt1 u =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              split_ifs with h45
              · have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
                intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
              · intro h; have heq : cIdx = u := hCoreInj h
                have hcval : cIdx.1 = u.1 := congrArg Fin.val heq
                simp [hcval, heval] at hnoj
            | opt2 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hve; rw [hmj] at hve
              simp only [Bool.or_eq_true, beq_iff_eq] at hve
              have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
            | opt1 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active1] at hve; rw [hmj] at hve
              simp only [beq_iff_eq] at hve
              have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
              intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
          · rw [dif_neg h3] at hve; rw [dif_neg h3]
            set j : Fin 5 := ⟨eIdx.1 - (C + 10), by omega⟩
            have hcm := hcs_mode j
            have hnoj := hno j
            have heval : eIdx.1 = C + 10 + j.1 := by dsimp [j]; omega
            cases hmj : mode j with
            | sw2Pair u v =>
              rw [hmj] at hcm hnoj; dsimp only at hcm hnoj ⊢
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
                intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
              · by_cases h5 : (B j).card = 5
                · rw [if_neg h4, if_pos h5]
                  have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
                  intro h; exact (mem_sdiff.mp hx2m).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
                · rw [if_neg h4, if_neg h5]
                  intro h; have heq : cIdx = v := hCoreInj h
                  have hcval : cIdx.1 = v.1 := congrArg Fin.val heq
                  simp [hcval, heval] at hnoj
            | sw3Opt1 u =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hve; rw [hmj] at hve
              simp only [Bool.or_eq_true, beq_iff_eq] at hve
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
                intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
              · rw [if_neg h4]
                have h5 : (B j).card = 5 := by omega
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
                intro h; exact (mem_sdiff.mp hx2m).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
            | opt2 =>
              rw [hmj] at hcm; dsimp only at hcm ⊢; dsimp only [m5Active2] at hve; rw [hmj] at hve
              simp only [Bool.or_eq_true, beq_iff_eq] at hve
              by_cases h4 : (B j).card = 4
              · rw [if_pos h4]
                have hne : (B j \ coreSet).Nonempty := card_pos.mp (by have := hsd_card j; omega)
                intro h; exact (mem_sdiff.mp (m5X1_spec hCpos B core j hne)).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
              · rw [if_neg h4]
                have h5 : (B j).card = 5 := by omega
                have ⟨hx2m, _⟩ := m5X2_spec hCpos B core j (by have := hsd_card j; dsimp only [coreSet] at *; omega)
                intro h; exact (mem_sdiff.mp hx2m).2 (h ▸ mem_image_of_mem core (mem_univ cIdx))
            | opt1 =>
              dsimp only [m5Active2] at hve; rw [hmj] at hve; cases hve
        by_cases haC : a.1 < C
        · by_cases hbC : b.1 < C
          · dsimp only [phi, m5Phi]; rw [dif_pos haC, dif_pos hbC]
            intro h; exact hne_ab (Fin.ext (congrArg (fun x : Fin C => x.1) (hCoreInj h)))
          · rw [show phi a = core ⟨a.1, haC⟩ by dsimp only [phi, m5Phi]; rw [dif_pos haC]]
            exact hcore_vs_extra ⟨a.1, haC⟩ b (by omega) hvb (fun i => List.all_eq_true.mp hmode_ne i (List.mem_finRange i))
        · by_cases hbC : b.1 < C
          · rw [show phi b = core ⟨b.1, hbC⟩ by dsimp only [phi, m5Phi]; rw [dif_pos hbC]]
            refine (hcore_vs_extra ⟨b.1, hbC⟩ a (by omega) hva (fun i => ?_)).symm
            have hi := List.all_eq_true.mp hmode_ne i (List.mem_finRange i)
            cases hmi : mode i
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1]; exact hi
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1, m5_badPair_symm b.1 a.1]; exact hi
            · rw [hmi] at hi; dsimp only at hi ⊢; rw [m5_badPair_symm b.1 a.1]; exact hi
            · rfl
          · let blk (x : Fin (C + 15)) : Fin 5 :=
              if h : x.1 < C + 10 then ⟨x.1 - (C + 5), by omega⟩ else ⟨x.1 - (C + 10), by omega⟩
            have hblk_mem : ∀ x : Fin (C + 15), C + 5 ≤ x.1 → valid x = true → phi x ∈ B (blk x) := by
              intro x hx hvx; refine (hphi_mem_iff x hvx (blk x)).mp ?_
              dsimp only [m5Mask, blk]; rw [dif_neg (by omega), if_neg (by omega)]
              by_cases hlt : x.1 < C + 10 <;> simp [hlt]
            have hblk_not : ∀ x : Fin (C + 15), C + 5 ≤ x.1 → valid x = true → ∀ j : Fin 5, j ≠ blk x → phi x ∉ B j := by
              intro x hx hvx j hj; refine (hphi_mem_iff x hvx j).not.mp ?_
              dsimp only [m5Mask, blk] at hj ⊢; rw [dif_neg (by omega), if_neg (by omega)]
              by_cases hlt : x.1 < C + 10
              · rw [dif_pos hlt] at hj; rw [if_pos hlt]; simp only [beq_iff_eq]
                intro heq; exact hj (Fin.ext heq.symm)
              · rw [dif_neg hlt] at hj; rw [if_neg hlt]; simp only [beq_iff_eq]
                intro heq; exact hj (Fin.ext heq.symm)
            by_cases hbe : blk a = blk b
            · set i : Fin 5 := blk a
              have hi := List.all_eq_true.mp hmode_ne i (List.mem_finRange i)
              have hpair : (a.1 = C + 5 + i.1 ∧ b.1 = C + 10 + i.1) ∨ (b.1 = C + 5 + i.1 ∧ a.1 = C + 10 + i.1) := by
                have ha15 := a.2; have hb15 := b.2
                dsimp only [i, blk] at hbe ⊢
                by_cases h1 : a.1 < C + 10 <;> by_cases h2 : b.1 < C + 10
                · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe
                  exact (hne_ab (Fin.ext (by omega))).elim
                · left; simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe ⊢; omega
                · right; simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe ⊢; omega
                · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hbe
                  exact (hne_ab (Fin.ext (by omega))).elim
              cases hmi : mode i with
              | opt1 =>
                rcases hpair with ⟨_, hb10⟩ | ⟨_, ha10⟩
                · dsimp only [valid, m5Valid] at hvb; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)] at hvb
                  have hj_eq : (⟨b.1 - (C + 10), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  rw [hj_eq] at hvb; dsimp only [m5Active2] at hvb; rw [hmi] at hvb; cases hvb
                · dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)] at hva
                  have hj_eq : (⟨a.1 - (C + 10), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  rw [hj_eq] at hva; dsimp only [m5Active2] at hva; rw [hmi] at hva; cases hva
              | sw2Pair u v =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
              | sw3Opt1 u =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
              | opt2 =>
                rw [hmi] at hi; dsimp only at hi
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
            · exact fun h => hblk_not b (by omega) hvb (blk a) hbe (h ▸ hblk_mem a (by omega) hva)
  have hgoodEdge : ∀ a b : Fin (C + 15),
      (valid a && valid b && m5Good C maskCore a b) = true →
      ∀ X ∈ H_large, ¬ (phi a ∈ X ∧ phi b ∈ X) := by
    intro a b hab X hX hboth
    simp only [Bool.and_eq_true] at hab
    obtain ⟨⟨hva, hvb⟩, hgood⟩ := hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    have hgi := List.all_eq_true.mp hgood i (List.mem_finRange i)
    simp [(hphi_mem_iff a hva i).mpr hboth.1, (hphi_mem_iff b hvb i).mpr hboth.2] at hgi
  have havoidsRel : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      (valid a && m5Avoids C maskCore c a) = true → phi a ∉ B c := by
    intro c a ha hmem
    simp only [Bool.and_eq_true] at ha
    obtain ⟨hva, hav⟩ := ha
    dsimp only [m5Avoids] at hav
    rw [(hphi_mem_iff a hva c).mpr hmem] at hav; cases hav
  have hchk' := checkIdxTable_sublist_guard hT'sub hT'val hChk
  let F : MatchFamily H_large B :=
    mfOfIdx H_large B phi
      (fun a b => valid a && valid b && m5Ne C mode a b) hneRel
      (fun a b => valid a && valid b && m5Good C maskCore a b) hgoodEdge
      (fun c a => valid a && m5Avoids C maskCore c a) havoidsRel
      T' hchk'
  have hhit_core : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      m5InList C (m5CoreList C mode (Tz c)) a = true → isMatched F c (phi a) := by
    intro c a ha
    obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp ha
    exact isMatched_mfOfIdx_of_any c a (List.any_eq_true.mpr ⟨p, hCoreSubT' c p hp, hpa⟩)
  have hhit_opt : ∀ c : Fin 5, ∀ a : Fin (C + 15),
      keep a = true → m5InList C (Tz c) a = true →
      (∀ p ∈ Tz c, (p.1.1 = a.1 → m5IsCoreIdx C mode p.2 = true) ∧
        (p.2.1 = a.1 → m5IsCoreIdx C mode p.1 = true)) →
      isMatched F c (phi a) := by
    intro c a hka ha hother
    obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp ha
    have hpT' : p ∈ T' c := by
      apply List.mem_filter.mpr; refine ⟨hp, ?_⟩
      simp only [Bool.and_eq_true]
      simp only [Bool.or_eq_true, beq_iff_eq] at hpa
      rcases hpa with h1 | h2
      · exact ⟨h1 ▸ hka, hle_k p.2 ((hother p hp).1 (congrArg Fin.val h1))⟩
      · exact ⟨hle_k p.1 ((hother p hp).2 (congrArg Fin.val h2)), h2 ▸ hka⟩
    exact isMatched_mfOfIdx_of_any c a (List.any_eq_true.mpr ⟨p, hpT', hpa⟩)
  refine ⟨F, ?_, ?_, hhit_core, hhit_opt⟩
  · intro r hr c
    have h1 := List.all_eq_true.mp hZCov r (List.mem_finRange r)
    simp only [hr, decide_true, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 c (List.mem_finRange c)
    rw [← hphi_z r]; exact hhit_core c ⟨C + r.1, by omega⟩ h2
  · intro c v hvZ hvnotZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨p, hp, hpv⟩ := hm
    have hv := hT'val c p hp
    have hnot : ∀ a : Fin (C + 15), valid a = true → phi a ≠ v := by
      intro a hva heq
      by_cases hmid : C ≤ a.1 ∧ a.1 < C + 5
      · have hlt : a.1 < C + z.1 := by
          dsimp only [valid, m5Valid] at hva; rw [if_neg (by omega), if_pos hmid.2] at hva; exact of_decide_eq_true hva
        have hpeq : phi a = zs ⟨a.1 - C, by omega⟩ := by
          dsimp only [phi, m5Phi]; rw [dif_neg (by omega), dif_pos hmid.2]
        exact hvnotZ ⟨a.1 - C, by omega⟩ (by dsimp; omega) (heq.symm.trans hpeq)
      · obtain ⟨i, hi⟩ := hphi_in_some_B a hva (by omega)
        exact hvZ i (heq ▸ hi)
    rcases hpv with rfl | rfl
    · exact hnot p.1 hv.1 rfl
    · exact hnot p.2 hv.2 rfl

private lemma m5_cov_pair_extra {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (core : Fin C → Fin n)
    (F : MatchFamily ((univ : Finset (Fin 5)).image B) B)
    (i : Fin 5) (v : Fin n) (hv_sd : v ∈ B i \ univ.image core)
    (hcs3 : (B i ∩ univ.image core).card = 3)
    (h45 : (B i).card = 4 ∨ (B i).card = 5)
    (c1 c2 : Fin 5) (hcne : c1 ≠ c2)
    (hm1 : isMatched F c1 (m5X1 hCpos B core i))
    (hm2 : isMatched F c2 (if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i)) :
    5 ≤ ((B i).card - 1) + cov F v := by
  have hsd : (B i \ univ.image core).card + (B i ∩ univ.image core).card = (B i).card :=
    Finset.card_sdiff_add_card_inter (B i) (univ.image core)
  have hne_sd : (B i \ univ.image core).Nonempty := ⟨v, hv_sd⟩
  rcases h45 with h4 | h5
  · have hsd1 : (B i \ univ.image core).card = 1 := by omega
    have hv_eq : m5X1 hCpos B core i = v := by
      obtain ⟨w, hw⟩ := card_eq_one.mp hsd1
      exact (mem_singleton.mp (hw ▸ m5X1_spec hCpos B core i hne_sd)).trans
        (mem_singleton.mp (hw ▸ hv_sd)).symm
    rw [if_pos h4, hv_eq] at hm2; rw [hv_eq] at hm1
    have := cov_ge_of_isMatched_two c1 c2 hcne hm1 hm2; omega
  · have hsd2 : (B i \ univ.image core).card = 2 := by omega
    have ⟨hx2m, hx2ne⟩ := m5X2_spec hCpos B core i (by omega)
    rw [if_neg (by omega)] at hm2
    have hpair_eq : B i \ univ.image core = {m5X1 hCpos B core i, m5X2 hCpos B core i} := by
      symm; apply eq_of_subset_of_card_le
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact m5X1_spec hCpos B core i hne_sd
        · exact hx2m
      · rw [card_pair hx2ne.symm, hsd2]
    rw [hpair_eq] at hv_sd; simp only [mem_insert, mem_singleton] at hv_sd
    rcases hv_sd with rfl | rfl
    · have := cov_ge_of_isMatched_one c1 hm1; omega
    · have := cov_ge_of_isMatched_one c2 hm2; omega

private lemma solve_m5_pattern_step {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (core : Fin C → Fin n) (hCoreInj : Function.Injective core)
    (maskCore : Fin C → Fin 5 → Bool)
    (hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, maskCore a i = true ↔ core a ∈ B i)
    (hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core)
    (mode : Fin 5 → M5Mode C)
    (z : Fin 6) (Tz : Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hTz : m5CheckTable C maskCore mode z Tz = true)
    (zs : Fin 5 → Fin n)
    (hzZ : ∀ r : Fin 5, r.1 < z.1 → ∀ i : Fin 5, zs r ∉ B i)
    (hzne : ∀ r t : Fin 5, r.1 < z.1 → t.1 < z.1 → r ≠ t → zs r ≠ zs t) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      (∀ r : Fin 5, r.1 < z.1 → ∀ c : Fin 5, isMatched F c (zs r)) ∧
      (∀ c : Fin 5, ∀ v : Fin n, (∀ i : Fin 5, v ∉ B i) →
        (∀ r : Fin 5, r.1 < z.1 → v ≠ zs r) → ¬ isMatched F c v) ∧
      (∀ v : Fin n, (∃ i : Fin 5, v ∈ B i) →
        5 ≤ (∑ i : Fin 5, if v ∈ B i then (B i).card - 1 else 0) + cov F v) := by
  obtain ⟨F, hF_Z, hF_noZ, hhit_core, hhit_opt⟩ :=
    m5_build_mf hCpos B core hCoreInj maskCore hCoreMem hInterInCore mode z Tz hTz zs hzZ hzne
  refine ⟨F, hF_Z, hF_noZ, ?_⟩
  let coreSet : Finset (Fin n) := univ.image core
  unfold m5CheckTable at hTz
  simp only [Bool.and_eq_true] at hTz
  obtain ⟨⟨⟨⟨⟨_hChk, _hZRange⟩, _hZCov⟩, hMode⟩, hCoreDeg⟩, _hAvoid⟩ := hTz
  have hcoreSize : ∀ i : Fin 5, (B i ∩ coreSet).card = (List.finRange C).countP (fun a => maskCore a i) := by
    intro i
    have h1 : B i ∩ coreSet = (univ.filter (fun a : Fin C => maskCore a i = true)).image core := by
      ext v; simp only [mem_inter, coreSet, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨hvB, a, rfl⟩; exact ⟨a, (hCoreMem a i).mpr hvB, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(hCoreMem a i).mp ha, a, rfl⟩
    rw [h1, card_image_of_injective _ hCoreInj, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C).filter _)]
    congr 1; ext a; simp [List.mem_filter]
  have hphi_core : ∀ a : Fin C, m5Phi hCpos B core mode zs ⟨a.1, by omega⟩ = core a := fun a => by
    unfold m5Phi; rw [dif_pos a.2]
  have hcs_mode : ∀ i : Fin 5,
      match mode i with
      | .sw2Pair _ _ => (B i ∩ coreSet).card = 3
      | .sw3Opt1 _ => (B i ∩ coreSet).card = 3
      | .opt2 => (B i ∩ coreSet).card = 3
      | .opt1 => (B i ∩ coreSet).card = 4 := by
    intro i
    have hm := List.all_eq_true.mp hMode i (List.mem_finRange i)
    cases hmi : mode i with
    | sw2Pair u v => rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1.1.1.1.2
    | sw3Opt1 u => rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1.1.1.2
    | opt2 => rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1
    | opt1 => rw [hmi] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hcoreSize i]; exact hm.1.1
  intro v ⟨i, hvi⟩
  by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
  · obtain ⟨j, hji, hvj⟩ := htwo
    by_cases hthree : ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ v ∈ B k
    · obtain ⟨k, hki, hkj, hvk⟩ := hthree
      have := sum_deg_five_ge_three_blocks B hB3 v i j k hji.symm hki.symm hkj.symm hvi hvj hvk; omega
    · push_neg at hthree
      have hsum2 := sum_deg_five_ge_two_blocks_exact B v i j hji.symm hvi hvj
      by_cases hbig : 4 ≤ (B i).card ∨ 4 ≤ (B j).card
      · have := hB3 i; have := hB3 j; omega
      · have hi3 : (B i).card = 3 := by have := hB3 i; omega
        have hj3 : (B j).card = 3 := by have := hB3 j; omega
        have hvcore : v ∈ coreSet := hInterInCore i j hji.symm (mem_inter.mpr ⟨hvi, hvj⟩)
        obtain ⟨a, _, rfl⟩ := mem_image.mp hvcore
        have hmai : maskCore a i = true := (hCoreMem a i).mpr hvi
        have hmaj : maskCore a j = true := (hCoreMem a j).mpr hvj
        have hdeg2 : (List.finRange 5).countP (fun k => maskCore a k) = 2 :=
          countP_fin5_eq_two_of_only hji.symm hmai hmaj (fun k hki hkj => by
            cases hk : maskCore a k
            · rfl
            · exact (hthree k hki hkj ((hCoreMem a k).mp hk)).elim)
        have hcsi3 : (List.finRange C).countP (fun b => maskCore b i) = 3 := by
          rw [← hcoreSize i]; have hcm := hcs_mode i; have hle := card_le_card (inter_subset_left (s₁ := B i) (s₂ := coreSet))
          cases hmi : mode i <;> rw [hmi] at hcm <;> omega
        have hcsj3 : (List.finRange C).countP (fun b => maskCore b j) = 3 := by
          rw [← hcoreSize j]; have hcm := hcs_mode j; have hle := card_le_card (inter_subset_left (s₁ := B j) (s₂ := coreSet))
          cases hmj : mode j <;> rw [hmj] at hcm <;> omega
        have ha_ok := List.all_eq_true.mp hCoreDeg a (List.mem_finRange a)
        simp only [Bool.and_eq_true] at ha_ok
        have hd2 := ha_ok.2
        simp only [hdeg2, beq_self_eq_true, Bool.not_true, Bool.false_or] at hd2
        have hij_ok := List.all_eq_true.mp (List.all_eq_true.mp hd2 i (List.mem_finRange i)) j (List.mem_finRange j)
        have hne_ij : (i != j) = true := bne_iff_ne.mpr hji.symm
        simp only [hne_ij, hmai, hmaj, hcsi3, hcsj3, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hij_ok
        have hcov1 := cov_ge_of_countP (F := F) (v := core a)
          (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
          (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
        have h1 := of_decide_eq_true hij_ok
        omega
  · push_neg at htwo
    have hge1 := sum_deg_five_ge_one_block B v i hvi
    by_cases h6 : 6 ≤ (B i).card
    · omega
    · have hcm := hcs_mode i
      have hmi_ok := List.all_eq_true.mp hMode i (List.mem_finRange i)
      by_cases hvcore : v ∈ coreSet
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hvcore
        have hma : maskCore a i = true := (hCoreMem a i).mpr hvi
        have hdeg1 : (List.finRange 5).countP (fun k => maskCore a k) = 1 :=
          (countP_fin5_eq_one_iff (maskCore a) i hma).mpr (fun j hji => by
            cases hj : maskCore a j
            · rfl
            · exact (htwo j hji ((hCoreMem a j).mp hj)).elim)
        have ha_ok := List.all_eq_true.mp hCoreDeg a (List.mem_finRange a)
        simp only [Bool.and_eq_true] at ha_ok
        have hd1 := ha_ok.1.2
        simp only [hdeg1, beq_self_eq_true, Bool.not_true, Bool.false_or] at hd1
        have hai := List.all_eq_true.mp hd1 i (List.mem_finRange i)
        simp only [hma, Bool.not_true, Bool.false_or] at hai
        cases hmi : mode i with
        | opt2 => rw [hmi] at hai; cases hai
        | opt1 => rw [hmi] at hai; cases hai
        | sw3Opt1 u =>
          rw [hmi] at hai hmi_ok
          have hau : a = u := of_decide_eq_true (by simpa using hai)
          subst hau; simp only [Bool.and_eq_true] at hmi_ok
          by_cases h3 : (B i).card = 3
          · have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = core a := by
              rw [m5Phi_s1, hmi]; dsimp only; rw [if_neg (by omega)]
            have h3c : 3 ≤ (List.finRange 5).countP (fun c =>
                m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩) :=
              of_decide_eq_true hmi_ok.1.1.2
            have hcov3 := cov_ge_of_countP (F := F) (v := core a)
              (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                        m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩)
              (fun c hc => by
                rcases (Bool.or_eq_true _ _).mp hc with h | h
                · rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ h
                · rw [← hphi_s1]; exact hhit_core c ⟨C + 5 + i.1, by omega⟩ h)
            omega
          · have h2c : 2 ≤ (List.finRange 5).countP (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
              of_decide_eq_true hmi_ok.1.1.1.2
            have hcov2 := cov_ge_of_countP (F := F) (v := core a)
              (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
              (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
            have := hB3 i; omega
        | sw2Pair u v' =>
          rw [hmi] at hai hmi_ok
          simp only [Bool.or_eq_true, beq_iff_eq] at hai
          simp only [Bool.and_eq_true] at hmi_ok
          rcases hai with rfl | rfl
          · by_cases h3 : (B i).card = 3
            · have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = core a := by
                rw [m5Phi_s1, hmi]; dsimp only; rw [if_neg (by omega)]
              have h3c : 3 ≤ (List.finRange 5).countP (fun c =>
                  m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                  m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.2
              have hcov3 := cov_ge_of_countP (F := F) (v := core a)
                (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                          m5InList C (m5CoreList C mode (Tz c)) ⟨C + 5 + i.1, by omega⟩)
                (fun c hc => by
                  rcases (Bool.or_eq_true _ _).mp hc with h | h
                  · rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ h
                  · rw [← hphi_s1]; exact hhit_core c ⟨C + 5 + i.1, by omega⟩ h)
              omega
            · have h2c : 2 ≤ (List.finRange 5).countP (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.1.1.2
              have hcov2 := cov_ge_of_countP (F := F) (v := core a)
                (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
                (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
          · by_cases h3 : (B i).card = 3
            · have hphi_s2 : m5Phi hCpos B core mode zs ⟨C + 10 + i.1, by omega⟩ = core a := by
                rw [m5Phi_s2, hmi]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
              have h3c : 3 ≤ (List.finRange 5).countP (fun c =>
                  m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                  m5InList C (m5CoreList C mode (Tz c)) ⟨C + 10 + i.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.2
              have hcov3 := cov_ge_of_countP (F := F) (v := core a)
                (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩ ||
                          m5InList C (m5CoreList C mode (Tz c)) ⟨C + 10 + i.1, by omega⟩)
                (fun c hc => by
                  rcases (Bool.or_eq_true _ _).mp hc with h | h
                  · rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ h
                  · rw [← hphi_s2]; exact hhit_core c ⟨C + 10 + i.1, by omega⟩ h)
              omega
            · have h2c : 2 ≤ (List.finRange 5).countP (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩) :=
                of_decide_eq_true hmi_ok.1.1.1.2
              have hcov2 := cov_ge_of_countP (F := F) (v := core a)
                (fun c => m5InList C (m5CoreList C mode (Tz c)) ⟨a.1, by omega⟩)
                (fun c hc => by rw [← hphi_core a]; exact hhit_core c ⟨a.1, by omega⟩ hc)
              have := hB3 i; omega
      · have hv_sd : v ∈ B i \ coreSet := mem_sdiff.mpr ⟨hvi, hvcore⟩
        have hne_sd : (B i \ coreSet).Nonempty := ⟨v, hv_sd⟩
        have hpos_sd : 1 ≤ (B i \ coreSet).card := card_pos.mpr hne_sd
        have hsd := Finset.card_sdiff_add_card_inter (B i) coreSet
        cases hmi : mode i with
        | opt1 =>
          rw [hmi] at hcm hmi_ok
          have hcard5 : (B i).card = 5 := by omega
          have hsd1 : (B i \ coreSet).card = 1 := by omega
          have hv_eq_x1 : m5X1 hCpos B core i = v := by
            obtain ⟨w, hw⟩ := card_eq_one.mp hsd1
            exact (mem_singleton.mp (hw ▸ m5X1_spec hCpos B core i hne_sd)).trans
              (mem_singleton.mp (hw ▸ hv_sd)).symm
          have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = v := by
            rw [m5Phi_s1, hmi]; exact hv_eq_x1
          simp only [Bool.and_eq_true] at hmi_ok
          obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hmi_ok.1.2
          have hka : m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = true := by
            rw [m5Keep_s1]; unfold m5Active1; rw [hmi]; simp [hcard5]
          have hm := hhit_opt c ⟨C + 5 + i.1, by omega⟩ hka hc (fun p hp => by
            have hpp := List.all_eq_true.mp (List.all_eq_true.mp hmi_ok.2 c (List.mem_finRange c)) p hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpp
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rcases hpp.1.1.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.1.1.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          rw [hphi_s1] at hm
          have := cov_ge_of_isMatched_one c hm; omega
        | sw2Pair u v' =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [Bool.and_eq_true] at hmi_ok
          obtain ⟨c1, _, hc1⟩ := List.any_eq_true.mp hmi_ok.2
          obtain ⟨c2, _, hc2⟩ := List.any_eq_true.mp hc1
          simp only [Bool.and_eq_true, bne_iff_ne] at hc2
          have hm1 := hhit_core c1 ⟨C + 5 + i.1, by omega⟩ hc2.1.2
          have hm2 := hhit_core c2 ⟨C + 10 + i.1, by omega⟩ hc2.2
          have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B core i := by
            rw [m5Phi_s1, hmi]; dsimp only; rw [if_pos h45]
          have hphi_s2 : m5Phi hCpos B core mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i) := by
            rw [m5Phi_s2, hmi]; dsimp only
            rcases h45 with h4 | h5
            · rw [if_pos h4, if_pos h4]
            · rw [if_neg (by omega), if_pos h5, if_neg (by omega)]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B core F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega
        | sw3Opt1 u =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [Bool.and_eq_true] at hmi_ok
          obtain ⟨c1, _, hc1⟩ := List.any_eq_true.mp hmi_ok.1.2
          obtain ⟨c2, _, hc2⟩ := List.any_eq_true.mp hc1
          simp only [Bool.and_eq_true, bne_iff_ne] at hc2
          have hm1 := hhit_core c1 ⟨C + 5 + i.1, by omega⟩ hc2.1.2
          have hka2 : m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = true := by
            rw [m5Keep_s2]; unfold m5Active2; rw [hmi]; simp [h45]
          have hm2 := hhit_opt c2 ⟨C + 10 + i.1, by omega⟩ hka2 hc2.2 (fun p hp => by
            have hpp := List.all_eq_true.mp (List.all_eq_true.mp hmi_ok.2 c2 (List.mem_finRange c2)) p hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpp
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rcases hpp.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B core i := by
            rw [m5Phi_s1, hmi]; dsimp only; rw [if_pos h45]
          have hphi_s2 : m5Phi hCpos B core mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i) := by
            rw [m5Phi_s2, hmi]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B core F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega
        | opt2 =>
          rw [hmi] at hcm hmi_ok
          have h45 : (B i).card = 4 ∨ (B i).card = 5 := by omega
          simp only [Bool.and_eq_true] at hmi_ok
          obtain ⟨c1, _, hc1⟩ := List.any_eq_true.mp hmi_ok.1.2
          obtain ⟨c2, _, hc2⟩ := List.any_eq_true.mp hc1
          simp only [Bool.and_eq_true, bne_iff_ne] at hc2
          have hka1 : m5Keep B mode ⟨C + 5 + i.1, by omega⟩ = true := by
            rw [m5Keep_s1]; unfold m5Active1; rw [hmi]; simp [h45]
          have hka2 : m5Keep B mode ⟨C + 10 + i.1, by omega⟩ = true := by
            rw [m5Keep_s2]; unfold m5Active2; rw [hmi]; simp [h45]
          have hm1 := hhit_opt c1 ⟨C + 5 + i.1, by omega⟩ hka1 hc2.1.2 (fun p hp => by
            have hpp := List.all_eq_true.mp (List.all_eq_true.mp hmi_ok.2 c1 (List.mem_finRange c1)) p hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpp
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rcases hpp.1.1.1 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.1.1.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hm2 := hhit_opt c2 ⟨C + 10 + i.1, by omega⟩ hka2 hc2.2 (fun p hp => by
            have hpp := List.all_eq_true.mp (List.all_eq_true.mp hmi_ok.2 c2 (List.mem_finRange c2)) p hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpp
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rcases hpp.1.2 with hf | ht
              · simp [h1] at hf
              · exact ht
            · rcases hpp.2 with hf | ht
              · simp [h2] at hf
              · exact ht)
          have hphi_s1 : m5Phi hCpos B core mode zs ⟨C + 5 + i.1, by omega⟩ = m5X1 hCpos B core i := by
            rw [m5Phi_s1, hmi]
          have hphi_s2 : m5Phi hCpos B core mode zs ⟨C + 10 + i.1, by omega⟩ =
              (if (B i).card = 4 then m5X1 hCpos B core i else m5X2 hCpos B core i) := by
            rw [m5Phi_s2, hmi]
          rw [hphi_s1] at hm1; rw [hphi_s2] at hm2
          have := m5_cov_pair_extra hCpos B core F i v hv_sd hcm h45 c1 c2 hc2.1.1 hm1 hm2; omega

lemma solve_m5_pattern {n C : ℕ} (hCpos : 0 < C)
    (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card)
    (core : Fin C → Fin n) (hCoreInj : Function.Injective core)
    (maskCore : Fin C → Fin 5 → Bool)
    (hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, maskCore a i = true ↔ core a ∈ B i)
    (hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core)
    (mode : Fin 5 → M5Mode C)
    (T : Fin 6 → Fin 5 → List (Fin (C + 15) × Fin (C + 15)))
    (hAll : m5CheckAll C maskCore mode T = true) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 5)).image B
  let V_S : Finset (Fin n) := B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4
  let Z : Finset (Fin n) := univ \ V_S
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i hvi
    apply (mem_sdiff.mp hv).2; dsimp only [V_S]
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hvi)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hvi)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvi))
    · exact mem_union_left _ (mem_union_right _ hvi)
    · exact mem_union_right _ hvi
  have hVS_or_Z : ∀ v : Fin n, v ∈ Z ∨ ∃ i : Fin 5, v ∈ B i := by
    intro v
    by_cases hv : v ∈ V_S
    · right; dsimp only [V_S] at hv; simp only [mem_union] at hv
      rcases hv with (((h | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    · exact Or.inl (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
  have hdummyW : ∃ w : Fin 5 → Fin n, (∀ c, w c ∉ Z) ∧ (∀ c, w c ∉ B c) := by
    have hT0 := List.all_eq_true.mp hAll 0 (List.mem_finRange 0)
    unfold m5CheckTable at hT0
    simp only [Bool.and_eq_true] at hT0
    have hCoreDeg := hT0.1.2
    have hAv := hT0.2
    have hex : ∀ c : Fin 5, ∃ v : Fin n, v ∉ Z ∧ v ∉ B c := by
      intro c
      have hc := List.all_eq_true.mp hAv c (List.mem_finRange c)
      obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
      refine ⟨core a, ?_, ?_⟩
      · intro hZ
        have hda := List.all_eq_true.mp hCoreDeg a (List.mem_finRange a)
        simp only [Bool.and_eq_true] at hda
        obtain ⟨i, hi⟩ := (countP_fin5_pos_iff (maskCore a)).mp (of_decide_eq_true hda.1.1)
        exact hZ_notB (core a) hZ i ((hCoreMem a i).mp hi)
      · intro hBc
        dsimp only [m5Avoids, m5Mask] at ha
        rw [dif_pos a.2, (hCoreMem a c).mpr hBc] at ha; cases ha
    exact ⟨fun c => (hex c).choose, fun c => (hex c).choose_spec.1, fun c => (hex c).choose_spec.2⟩
  by_cases hz5 : Z.card ≤ 5
  · obtain ⟨zs, hzs_mem, hzs_ne, hzs_surj⟩ := exists_enum_le_five Z (core ⟨0, hCpos⟩) hz5
    let zf : Fin 6 := ⟨Z.card, by omega⟩
    have hTz := List.all_eq_true.mp hAll zf (List.mem_finRange zf)
    obtain ⟨F, hF_Z, _, hF_VS⟩ := solve_m5_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
      hInterInCore mode zf (T zf) hTz zs (fun r hr => hZ_notB (zs r) (hzs_mem r hr)) hzs_ne
    refine ⟨F, fun v => ?_⟩
    rw [sum_deg_five B hBinj v]
    rcases hVS_or_Z v with hvZ | hvVS
    · obtain ⟨r, hr, rfl⟩ := hzs_surj v hvZ
      have hcov : cov F (zs r) = 5 := cov_eq_m_of_forall (hF_Z r hr)
      omega
    · exact hF_VS v hvVS
  · obtain ⟨w, hw_notZ, hw_notB⟩ := hdummyW
    by_cases heven : Z.card % 2 = 0
    · have hT0 := List.all_eq_true.mp hAll 0 (List.mem_finRange 0)
      obtain ⟨F0, _, hF0_noZ, hF0_VS⟩ := solve_m5_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
        hInterInCore mode 0 (T 0) hT0 (fun _ => core ⟨0, hCpos⟩) (fun _ h => by omega) (fun _ _ h => by omega)
      have hZ_disj_B : ∀ X ∈ H_large, Disjoint Z X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact disjoint_left.mpr (fun v hv => hZ_notB v hv i)
      have hZ_disj_S : ∀ c : Fin 5, Disjoint Z (B c) := fun c =>
        disjoint_left.mpr (fun v hv => hZ_notB v hv c)
      have hbig : (Z.card % 2 = 1 ∧ 5 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 5 + 1 ≤ Z.card) := Or.inr ⟨heven, by omega⟩
      obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large B Z hZ_disj_B hZ_disj_S w hw_notZ hw_notB hbig
      have hdisj : ∀ c : Fin 5, ∀ v : Fin n, ¬ (isMatched F0 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ : v ∈ Z
        · exact hF0_noZ c v (hZ_notB v hvZ) (fun _ h => by omega) h1
        · have := (hFZ_only c v hvZ h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 5, Disjoint (F0.M c₁) (FZ.M c₂) := fun c₁ c₂ =>
        disjoint_left.mpr (fun e he1 he2 => by
          obtain ⟨x, hx, hxZ⟩ := hFZ_hit c₂ e he2
          exact hF0_noZ c₁ x (hZ_notB x hxZ) (fun _ h => by omega) ⟨e, he1, hx⟩)
      refine ⟨unionMF F0 FZ hdisj hedisj, fun v => ?_⟩
      rw [sum_deg_five B hBinj v]
      rcases hVS_or_Z v with hvZ | hvVS
      · have hcov : cov (unionMF F0 FZ hdisj hedisj) v = 5 :=
          cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inr (hFZ_cov v hvZ c)))
        omega
      · have hmono : cov F0 v ≤ cov (unionMF F0 FZ hdisj hedisj) v := by
          unfold cov; apply card_le_card; intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F0 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF0_VS v hvVS; omega
    · obtain ⟨z0, hz0⟩ := card_pos.mp (by omega : 0 < Z.card)
      let Z' : Finset (Fin n) := Z.erase z0
      have hZ'card : Z'.card = Z.card - 1 := card_erase_of_mem hz0
      have hZ'even : Z'.card % 2 = 0 := by omega
      have hT1 := List.all_eq_true.mp hAll 1 (List.mem_finRange 1)
      let zs1 : Fin 5 → Fin n := fun _ => z0
      obtain ⟨F1, hF1_z0, hF1_noZ', hF1_VS⟩ := solve_m5_pattern_step hCpos B hB3 core hCoreInj maskCore hCoreMem
        hInterInCore mode 1 (T 1) hT1 zs1 (fun _ _ => hZ_notB z0 hz0) (fun r t hr ht hne => by
          have : r = t := Fin.ext (by omega); exact (hne this).elim)
      have hZ'_disj_B : ∀ X ∈ H_large, Disjoint Z' X := by
        intro X hX; obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact disjoint_left.mpr (fun v hv => hZ_notB v (mem_of_mem_erase hv) i)
      have hZ'_disj_S : ∀ c : Fin 5, Disjoint Z' (B c) := fun c =>
        disjoint_left.mpr (fun v hv => hZ_notB v (mem_of_mem_erase hv) c)
      have hw_notZ' : ∀ c, w c ∉ Z' := fun c h => hw_notZ c (mem_of_mem_erase h)
      have hbig : (Z'.card % 2 = 1 ∧ 5 ≤ Z'.card) ∨ (Z'.card % 2 = 0 ∧ 5 + 1 ≤ Z'.card) := Or.inr ⟨hZ'even, by omega⟩
      obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large B Z' hZ'_disj_B hZ'_disj_S w hw_notZ' hw_notB hbig
      have hdisj : ∀ c : Fin 5, ∀ v : Fin n, ¬ (isMatched F1 c v ∧ isMatched FZ c v) := by
        rintro c v ⟨h1, h2⟩
        by_cases hvZ' : v ∈ Z'
        · exact hF1_noZ' c v (hZ_notB v (mem_of_mem_erase hvZ'))
            (fun r _ => (mem_erase.mp hvZ').1) h1
        · have := (hFZ_only c v hvZ' h2).1; omega
      have hedisj : ∀ c₁ c₂ : Fin 5, Disjoint (F1.M c₁) (FZ.M c₂) := fun c₁ c₂ =>
        disjoint_left.mpr (fun e he1 he2 => by
          obtain ⟨x, hx, hxZ'⟩ := hFZ_hit c₂ e he2
          exact hF1_noZ' c₁ x (hZ_notB x (mem_of_mem_erase hxZ'))
            (fun r _ => (mem_erase.mp hxZ').1) ⟨e, he1, hx⟩)
      refine ⟨unionMF F1 FZ hdisj hedisj, fun v => ?_⟩
      rw [sum_deg_five B hBinj v]
      rcases hVS_or_Z v with hvZ | hvVS
      · by_cases hv0 : v = z0
        · subst hv0
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 5 :=
            cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inl (hF1_z0 0 (by simp) c)))
          omega
        · have hvZ' : v ∈ Z' := mem_erase.mpr ⟨hv0, hvZ⟩
          have hcov : cov (unionMF F1 FZ hdisj hedisj) v = 5 :=
            cov_eq_m_of_forall (fun c => (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr
              (Or.inr (hFZ_cov v hvZ' c)))
          omega
      · have hmono : cov F1 v ≤ cov (unionMF F1 FZ hdisj hedisj) v := by
          unfold cov; apply card_le_card; intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact (isMatched_unionMF_iff F1 FZ hdisj hedisj c v).mpr (Or.inl hc)
        have := hF1_VS v hvVS; omega

end PatternEngine

section PatternTables

def mask_O4_t0 (a : Fin 12) (i : Fin 5) : Bool :=
  let bits : Fin 12 → ℕ := ![30, 2, 2, 4, 4, 8, 8, 16, 16, 1, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O4_t0 : Fin 5 → Option (Fin 12) := ![some ⟨9, by decide⟩, some ⟨1, by decide⟩, some ⟨3, by decide⟩, some ⟨5, by decide⟩, some ⟨7, by decide⟩]
def tab_O4_t0 : Fin 6 → Fin 4 → List (Fin 22 × Fin 22)
  | 0, 0 => [(4, 5), (8, 3), (6, 7)]
  | 0, 1 => [(9, 1), (2, 10)]
  | 0, 2 => [(11, 8), (17, 4), (21, 19)]
  | 0, 3 => [(10, 18), (6, 2), (11, 20)]
  | 1, 0 => [(12, 8), (3, 6), (7, 4)]
  | 1, 1 => [(12, 2), (11, 8), (5, 1), (9, 6)]
  | 1, 2 => [(12, 4), (10, 18), (21, 11)]
  | 1, 3 => [(12, 17), (2, 10), (20, 19)]
  | 2, 0 => [(12, 13), (5, 4), (6, 3)]
  | 2, 1 => [(12, 8), (13, 1), (2, 9), (7, 6), (11, 20)]
  | 2, 2 => [(12, 19), (13, 10), (4, 8), (18, 21)]
  | 2, 3 => [(12, 17), (13, 11), (2, 10)]
  | 3, 0 => [(12, 13), (14, 4), (7, 6), (5, 3)]
  | 3, 1 => [(12, 14), (13, 8), (11, 21), (2, 6), (10, 20)]
  | 3, 2 => [(12, 19), (13, 14), (9, 8), (1, 11)]
  | 3, 3 => [(12, 10), (13, 4), (14, 18), (17, 2)]
  | 4, 0 => [(12, 15), (13, 14), (4, 7), (6, 3), (8, 5)]
  | 4, 1 => [(12, 14), (13, 15), (9, 21), (10, 2)]
  | 4, 2 => [(12, 13), (14, 15), (10, 1), (8, 11)]
  | 4, 3 => [(12, 2), (13, 20), (14, 11), (15, 19), (17, 18), (6, 4)]
  | 5, 0 => [(13, 16), (14, 15), (12, 5), (4, 8), (3, 7)]
  | 5, 1 => [(14, 12), (15, 16), (13, 8), (2, 20), (9, 1), (6, 7)]
  | 5, 2 => [(15, 13), (16, 12), (14, 21), (10, 19), (11, 2), (17, 4)]
  | 5, 3 => [(16, 14), (12, 13), (15, 10), (11, 6), (18, 4)]
lemma chk_O4_t0 : m4CheckAll 12 mask_O4_t0 caseBU_O4_t0 tab_O4_t0 = true := by decide

def mask_O4_t1 (a : Fin 11) (i : Fin 5) : Bool :=
  let bits : Fin 11 → ℕ := ![30, 2, 2, 5, 4, 8, 8, 16, 16, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O4_t1 : Fin 5 → Option (Fin 11) := ![some ⟨9, by decide⟩, some ⟨1, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨7, by decide⟩]
def tab_O4_t1 : Fin 6 → Fin 4 → List (Fin 21 × Fin 21)
  | 0, 0 => [(8, 6), (4, 7)]
  | 0, 1 => [(2, 10), (1, 5)]
  | 0, 2 => [(10, 17), (9, 20), (2, 8)]
  | 0, 3 => [(16, 19), (18, 6)]
  | 1, 0 => [(11, 6), (5, 8), (4, 7)]
  | 1, 1 => [(11, 1), (2, 9), (8, 6)]
  | 1, 2 => [(11, 20), (16, 18), (2, 10)]
  | 1, 3 => [(11, 10), (17, 19)]
  | 2, 0 => [(11, 12), (4, 6), (8, 5)]
  | 2, 1 => [(11, 9), (12, 5), (8, 1), (7, 2)]
  | 2, 2 => [(11, 20), (12, 1), (10, 2), (16, 18)]
  | 2, 3 => [(11, 19), (12, 6), (10, 17)]
  | 3, 0 => [(11, 12), (13, 4), (8, 5), (7, 6)]
  | 3, 1 => [(11, 13), (12, 9), (2, 19), (10, 1)]
  | 3, 2 => [(11, 17), (12, 13), (18, 8), (20, 2)]
  | 3, 3 => [(11, 16), (12, 6), (13, 10)]
  | 4, 0 => [(11, 12), (13, 14), (7, 6), (8, 5)]
  | 4, 1 => [(11, 14), (12, 13), (20, 9), (6, 10)]
  | 4, 2 => [(11, 13), (12, 14), (10, 4), (8, 2), (1, 9)]
  | 4, 3 => [(11, 16), (12, 19), (13, 18), (14, 17), (2, 10)]
  | 5, 0 => [(12, 15), (13, 14), (11, 8), (4, 5), (6, 7)]
  | 5, 1 => [(13, 11), (14, 15), (12, 19)]
  | 5, 2 => [(14, 12), (15, 11), (13, 1), (10, 2), (20, 18), (9, 8)]
  | 5, 3 => [(15, 13), (11, 12), (14, 16), (6, 2), (17, 10)]
lemma chk_O4_t1 : m4CheckAll 11 mask_O4_t1 caseBU_O4_t1 tab_O4_t1 = true := by decide

def mask_O4_t2 (a : Fin 10) (i : Fin 5) : Bool :=
  let bits : Fin 10 → ℕ := ![30, 2, 2, 5, 4, 9, 8, 16, 16, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O4_t2 : Fin 5 → Option (Fin 10) := ![some ⟨9, by decide⟩, some ⟨1, by decide⟩, some ⟨4, by decide⟩, some ⟨6, by decide⟩, some ⟨7, by decide⟩]
def tab_O4_t2 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20)
  | 0, 0 => [(8, 6), (7, 4)]
  | 0, 1 => [(1, 8), (2, 19), (9, 6)]
  | 0, 2 => [(15, 17)]
  | 0, 3 => [(16, 3), (2, 18)]
  | 1, 0 => [(10, 8), (6, 4)]
  | 1, 1 => [(10, 9), (7, 1), (8, 5)]
  | 1, 2 => [(10, 2), (15, 17), (19, 3)]
  | 1, 3 => [(10, 16), (18, 2)]
  | 2, 0 => [(10, 11), (8, 6), (7, 4)]
  | 2, 1 => [(10, 19), (11, 8), (2, 9), (1, 6)]
  | 2, 2 => [(10, 15), (11, 16), (2, 4)]
  | 2, 3 => [(10, 17), (11, 18)]
  | 3, 0 => [(10, 12), (11, 4), (8, 6)]
  | 3, 1 => [(10, 11), (12, 9), (2, 7)]
  | 3, 2 => [(10, 8), (11, 12), (19, 1)]
  | 3, 3 => [(10, 17), (11, 18), (12, 16), (15, 2)]
  | 4, 0 => [(10, 13), (11, 12), (7, 6), (8, 4)]
  | 4, 1 => [(10, 12), (11, 13), (8, 2), (18, 1)]
  | 4, 2 => [(10, 11), (12, 13), (9, 1), (19, 2)]
  | 4, 3 => [(10, 17), (11, 15), (12, 2), (13, 16)]
  | 5, 0 => [(11, 14), (12, 13), (10, 6), (8, 4)]
  | 5, 1 => [(12, 10), (13, 14), (11, 7), (9, 2), (18, 1)]
  | 5, 2 => [(13, 11), (14, 10), (12, 17), (8, 2), (15, 19)]
  | 5, 3 => [(14, 12), (10, 11), (13, 16)]
lemma chk_O4_t2 : m4CheckAll 10 mask_O4_t2 caseBU_O4_t2 tab_O4_t2 = true := by decide

def mask_O4_t3 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![30, 2, 2, 5, 4, 9, 8, 17, 16]
  (bits a >>> i.1) % 2 == 1
def caseBU_O4_t3 : Fin 5 → Option (Fin 9) := ![none, some ⟨1, by decide⟩, some ⟨4, by decide⟩, some ⟨6, by decide⟩, some ⟨8, by decide⟩]
def tab_O4_t3 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(6, 4)]
  | 0, 1 => [(2, 8), (1, 17)]
  | 0, 2 => [(2, 16), (15, 18)]
  | 0, 3 => [(14, 1)]
  | 1, 0 => [(9, 4)]
  | 1, 1 => [(9, 8), (1, 6), (14, 2)]
  | 1, 2 => [(9, 2), (18, 15)]
  | 1, 3 => [(9, 17), (2, 16)]
  | 2, 0 => [(9, 10)]
  | 2, 1 => [(9, 6), (10, 8), (14, 1)]
  | 2, 2 => [(9, 2), (10, 4), (1, 18)]
  | 2, 3 => [(9, 16), (10, 2), (15, 17)]
  | 3, 0 => [(9, 11), (10, 8), (6, 4)]
  | 3, 1 => [(9, 10), (11, 17), (1, 18), (14, 2)]
  | 3, 2 => [(9, 4), (10, 11), (2, 3)]
  | 3, 3 => [(9, 2), (10, 16), (11, 15)]
  | 4, 0 => [(9, 12), (10, 11), (8, 6)]
  | 4, 1 => [(9, 11), (10, 12), (14, 1)]
  | 4, 2 => [(9, 10), (11, 12), (18, 1), (4, 2)]
  | 4, 3 => [(9, 17), (10, 15), (11, 2), (12, 16)]
  | 5, 0 => [(10, 13), (11, 12), (9, 4), (8, 6)]
  | 5, 1 => [(11, 9), (12, 13), (10, 2), (14, 1)]
  | 5, 2 => [(12, 10), (13, 9), (11, 1), (2, 18)]
  | 5, 3 => [(13, 11), (9, 10), (12, 17), (16, 15)]
lemma chk_O4_t3 : m4CheckAll 9 mask_O4_t3 caseBU_O4_t3 tab_O4_t3 = true := by decide

def mask_O3tr_v0 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![29, 6, 10, 18, 4, 8, 16, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3tr_v0 : Fin 5 → Option (Fin 9) := ![some ⟨7, by decide⟩, none, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨6, by decide⟩]
def tab_O3tr_v0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(6, 4)]
  | 0, 1 => [(5, 7), (15, 6)]
  | 0, 2 => [(14, 18), (8, 1)]
  | 0, 3 => [(8, 16), (17, 1)]
  | 1, 0 => [(9, 6), (4, 5)]
  | 1, 1 => [(9, 8), (15, 5)]
  | 1, 2 => [(9, 7), (8, 18)]
  | 1, 3 => [(9, 17), (14, 16)]
  | 2, 0 => [(9, 10), (6, 5)]
  | 2, 1 => [(9, 7), (10, 8), (15, 5)]
  | 2, 2 => [(9, 4), (10, 7), (18, 1)]
  | 2, 3 => [(9, 8), (10, 16), (17, 14)]
  | 3, 0 => [(9, 10), (11, 6), (4, 5)]
  | 3, 1 => [(9, 11), (10, 5), (7, 2), (15, 6)]
  | 3, 2 => [(9, 18), (10, 11), (16, 8)]
  | 3, 3 => [(9, 8), (10, 14), (11, 17)]
  | 4, 0 => [(9, 11), (10, 12), (6, 5)]
  | 4, 1 => [(9, 10), (11, 12), (7, 18), (15, 5)]
  | 4, 2 => [(9, 12), (10, 11), (8, 4)]
  | 4, 3 => [(9, 8), (10, 17), (11, 14), (12, 16)]
  | 5, 0 => [(10, 13), (11, 12), (9, 6), (5, 4)]
  | 5, 1 => [(11, 9), (12, 13), (10, 8), (7, 18), (15, 5)]
  | 5, 2 => [(12, 10), (13, 9), (11, 4), (8, 1)]
  | 5, 3 => [(13, 11), (9, 10), (12, 17), (14, 16)]
lemma chk_O3tr_v0 : m4CheckAll 9 mask_O3tr_v0 caseBU_O3tr_v0 tab_O3tr_v0 = true := by decide

def mask_O3tr_t0 (a : Fin 10) (i : Fin 5) : Bool :=
  let bits : Fin 10 → ℕ := ![28, 6, 10, 18, 4, 8, 16, 1, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3tr_t0 : Fin 5 → Option (Fin 10) := ![some ⟨7, by decide⟩, none, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨6, by decide⟩]
def tab_O3tr_t0 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20)
  | 0, 0 => [(4, 6)]
  | 0, 1 => [(5, 7), (9, 6), (16, 8)]
  | 0, 2 => [(8, 19)]
  | 0, 3 => [(9, 18), (15, 17), (8, 1)]
  | 1, 0 => [(10, 6), (5, 4)]
  | 1, 1 => [(10, 7), (9, 18), (8, 6)]
  | 1, 2 => [(10, 8), (9, 19), (15, 3), (16, 4)]
  | 1, 3 => [(10, 17)]
  | 2, 0 => [(10, 11), (6, 4)]
  | 2, 1 => [(10, 5), (11, 9), (7, 19), (16, 8)]
  | 2, 2 => [(10, 17), (11, 15), (8, 1), (9, 3)]
  | 2, 3 => [(10, 8), (11, 18)]
  | 3, 0 => [(10, 12), (11, 6), (5, 4)]
  | 3, 1 => [(10, 11), (12, 7), (18, 9), (8, 19)]
  | 3, 2 => [(10, 15), (11, 12), (16, 4)]
  | 3, 3 => [(10, 8), (11, 9), (12, 17)]
  | 4, 0 => [(10, 13), (11, 12)]
  | 4, 1 => [(10, 11), (12, 13), (8, 5), (6, 9), (16, 7)]
  | 4, 2 => [(10, 12), (11, 13), (8, 19), (7, 4)]
  | 4, 3 => [(10, 9), (11, 15), (12, 17), (13, 18)]
  | 5, 0 => [(11, 14), (12, 13), (10, 4)]
  | 5, 1 => [(12, 10), (13, 14), (11, 5), (7, 6), (16, 8)]
  | 5, 2 => [(13, 11), (14, 10), (12, 19), (9, 4), (8, 3)]
  | 5, 3 => [(14, 12), (10, 11), (13, 8), (9, 18), (15, 17)]
lemma chk_O3tr_t0 : m4CheckAll 10 mask_O3tr_t0 caseBU_O3tr_t0 tab_O3tr_t0 = true := by decide

def mask_O3tr_t1 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![28, 6, 10, 18, 5, 8, 16, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3tr_t1 : Fin 5 → Option (Fin 9) := ![some ⟨7, by decide⟩, none, none, some ⟨5, by decide⟩, some ⟨6, by decide⟩]
def tab_O3tr_t1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(5, 6)]
  | 0, 1 => [(8, 17), (7, 18)]
  | 0, 2 => [(8, 1), (15, 4), (16, 3)]
  | 0, 3 => [(14, 2)]
  | 1, 0 => [(9, 5), (16, 6)]
  | 1, 1 => [(9, 7), (6, 17), (15, 8)]
  | 1, 2 => [(9, 8), (14, 18)]
  | 1, 3 => [(9, 4), (8, 1)]
  | 2, 0 => [(9, 10), (5, 6)]
  | 2, 1 => [(9, 18), (10, 7), (15, 5)]
  | 2, 2 => [(9, 14), (10, 8), (16, 3)]
  | 2, 3 => [(9, 8), (10, 17)]
  | 3, 0 => [(9, 11), (10, 6), (16, 5)]
  | 3, 1 => [(9, 10), (11, 8), (5, 7), (15, 6)]
  | 3, 2 => [(9, 18), (10, 11), (8, 1)]
  | 3, 3 => [(9, 17), (10, 14), (11, 4)]
  | 4, 0 => [(9, 10), (11, 12), (6, 5)]
  | 4, 1 => [(9, 11), (10, 12), (7, 6), (15, 5)]
  | 4, 2 => [(9, 12), (10, 11), (8, 18), (16, 3)]
  | 4, 3 => [(9, 14), (10, 8), (11, 17), (12, 4)]
  | 5, 0 => [(10, 13), (11, 12), (9, 5), (16, 6)]
  | 5, 1 => [(11, 9), (12, 13), (10, 7), (6, 17), (15, 8)]
  | 5, 2 => [(12, 10), (13, 9), (11, 8), (18, 4)]
  | 5, 3 => [(13, 11), (9, 10), (12, 14), (8, 1)]
lemma chk_O3tr_t1 : m4CheckAll 9 mask_O3tr_t1 caseBU_O3tr_t1 tab_O3tr_t1 = true := by decide

def mask_O3tr_t2 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![28, 6, 10, 18, 5, 9, 16, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3tr_t2 : Fin 5 → Option (Fin 8) := ![some ⟨7, by decide⟩, none, none, none, some ⟨6, by decide⟩]
def tab_O3tr_t2 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(15, 6)]
  | 0, 1 => [(6, 2), (7, 3), (14, 5)]
  | 0, 2 => [(13, 17)]
  | 0, 3 => [(16, 1)]
  | 1, 0 => [(8, 6)]
  | 1, 1 => [(8, 7), (14, 5), (16, 3)]
  | 1, 2 => [(8, 3), (13, 17)]
  | 1, 3 => [(8, 5), (15, 2)]
  | 2, 0 => [(8, 9), (15, 6)]
  | 2, 1 => [(8, 6), (9, 7), (14, 5), (16, 3)]
  | 2, 2 => [(8, 13), (9, 17)]
  | 2, 3 => [(8, 1), (9, 4)]
  | 3, 0 => [(8, 9), (10, 6)]
  | 3, 1 => [(8, 10), (9, 17), (14, 5), (16, 3)]
  | 3, 2 => [(8, 7), (9, 10), (15, 3)]
  | 3, 3 => [(8, 4), (9, 13), (10, 2)]
  | 4, 0 => [(8, 9), (10, 11), (15, 6)]
  | 4, 1 => [(8, 11), (9, 10), (6, 7), (14, 5), (16, 3)]
  | 4, 2 => [(8, 10), (9, 11), (17, 1)]
  | 4, 3 => [(8, 13), (9, 5), (10, 2), (11, 4)]
  | 5, 0 => [(9, 12), (10, 11), (8, 6)]
  | 5, 1 => [(10, 8), (11, 12), (9, 7), (14, 5), (16, 3)]
  | 5, 2 => [(11, 9), (12, 8), (10, 17), (15, 3)]
  | 5, 3 => [(12, 10), (8, 9), (11, 13)]
lemma chk_O3tr_t2 : m4CheckAll 8 mask_O3tr_t2 caseBU_O3tr_t2 tab_O3tr_t2 = true := by decide

def mask_O3tr_t3 (a : Fin 7) (i : Fin 5) : Bool :=
  let bits : Fin 7 → ℕ := ![28, 6, 10, 18, 5, 9, 17]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3tr_t3 : Fin 5 → Option (Fin 7) := ![none, none, none, none, none]
def tab_O3tr_t3 : Fin 6 → Fin 4 → List (Fin 17 × Fin 17)
  | 0, 0 => []
  | 0, 1 => [(15, 3), (16, 2)]
  | 0, 2 => [(13, 4), (14, 3)]
  | 0, 3 => [(12, 2)]
  | 1, 0 => [(7, 0)]
  | 1, 1 => [(7, 2), (13, 5), (15, 6)]
  | 1, 2 => [(7, 1), (14, 3), (16, 4)]
  | 1, 3 => [(7, 4), (12, 1)]
  | 2, 0 => [(7, 8)]
  | 2, 1 => [(7, 2), (8, 3), (13, 5), (15, 6)]
  | 2, 2 => [(7, 3), (8, 6), (12, 1), (16, 4)]
  | 2, 3 => [(7, 4), (8, 2), (14, 5)]
  | 3, 0 => [(7, 8), (9, 0)]
  | 3, 1 => [(7, 9), (8, 2), (12, 3), (13, 5), (15, 6)]
  | 3, 2 => [(7, 1), (8, 9), (14, 3), (16, 4)]
  | 3, 3 => [(7, 4), (8, 1), (9, 2)]
  | 4, 0 => [(7, 9), (8, 10)]
  | 4, 1 => [(7, 10), (8, 9), (12, 2), (13, 5), (15, 3)]
  | 4, 2 => [(7, 8), (9, 10), (14, 3), (16, 1)]
  | 4, 3 => [(7, 5), (8, 4), (9, 1), (10, 2)]
  | 5, 0 => [(8, 11), (9, 10), (7, 0)]
  | 5, 1 => [(9, 7), (10, 11), (8, 2), (12, 3)]
  | 5, 2 => [(10, 8), (11, 7), (9, 3), (13, 6), (16, 4)]
  | 5, 3 => [(11, 9), (7, 8), (10, 1), (14, 5), (15, 4)]
lemma chk_O3tr_t3 : m4CheckAll 7 mask_O3tr_t3 caseBU_O3tr_t3 tab_O3tr_t3 = true := by decide

def mask_O3in_p2_0 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![14, 18, 21, 24, 2, 4, 8, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_p2_0 : Fin 5 → Option (Fin 9) := ![some ⟨7, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨6, by decide⟩, none]
def tab_O3in_p2_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(6, 5)]
  | 0, 1 => [(7, 4), (8, 1), (18, 6)]
  | 0, 2 => [(14, 1)]
  | 0, 3 => [(15, 16), (8, 17)]
  | 1, 0 => [(9, 5), (18, 6)]
  | 1, 1 => [(9, 8), (7, 4), (6, 1)]
  | 1, 2 => [(9, 14)]
  | 1, 3 => [(9, 17), (15, 16), (8, 0)]
  | 2, 0 => [(9, 10), (6, 5)]
  | 2, 1 => [(9, 7), (10, 4), (18, 6)]
  | 2, 2 => [(9, 16), (10, 8)]
  | 2, 3 => [(9, 8), (10, 14), (15, 17)]
  | 3, 0 => [(9, 11), (10, 5), (18, 6)]
  | 3, 1 => [(9, 10), (11, 7), (4, 6)]
  | 3, 2 => [(9, 14), (10, 11), (15, 8)]
  | 3, 3 => [(9, 16), (10, 17), (11, 8)]
  | 4, 0 => [(9, 12), (10, 11), (5, 6)]
  | 4, 1 => [(9, 10), (11, 12), (4, 7), (18, 6)]
  | 4, 2 => [(9, 11), (10, 12), (16, 8)]
  | 4, 3 => [(9, 17), (10, 15), (11, 8), (12, 14)]
  | 5, 0 => [(10, 13), (11, 12), (9, 6), (5, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 7), (4, 17), (8, 3)]
  | 5, 2 => [(12, 10), (13, 9), (11, 8), (18, 4)]
  | 5, 3 => [(13, 11), (9, 10), (12, 16), (15, 14)]
lemma chk_O3in_p2_0 : m4CheckAll 9 mask_O3in_p2_0 caseBU_O3in_p2_0 tab_O3in_p2_0 = true := by decide

def mask_O3in_p2_1 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![14, 18, 21, 24, 2, 4, 9, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_p2_1 : Fin 5 → Option (Fin 8) := ![some ⟨7, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, none, none]
def tab_O3in_p2_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(5, 3)]
  | 0, 1 => [(7, 1), (16, 4), (17, 6)]
  | 0, 2 => [(15, 4)]
  | 0, 3 => [(13, 14)]
  | 1, 0 => [(8, 5)]
  | 1, 1 => [(8, 7), (16, 1), (17, 4)]
  | 1, 2 => [(8, 4), (13, 5)]
  | 1, 3 => [(8, 0), (14, 15)]
  | 2, 0 => [(8, 9), (5, 3)]
  | 2, 1 => [(8, 7), (9, 4), (16, 1), (17, 6)]
  | 2, 2 => [(8, 14), (9, 13)]
  | 2, 3 => [(8, 15), (9, 0)]
  | 3, 0 => [(8, 9), (10, 5)]
  | 3, 1 => [(8, 10), (9, 7), (16, 1), (17, 4)]
  | 3, 2 => [(8, 4), (9, 10), (15, 1)]
  | 3, 3 => [(8, 13), (9, 14), (10, 6)]
  | 4, 0 => [(8, 9), (10, 11), (5, 3)]
  | 4, 1 => [(8, 11), (9, 10), (4, 7), (16, 1), (17, 6)]
  | 4, 2 => [(8, 10), (9, 11)]
  | 4, 3 => [(8, 14), (9, 15), (10, 13), (11, 6)]
  | 5, 0 => [(9, 12), (10, 11), (8, 5)]
  | 5, 1 => [(10, 8), (11, 12), (9, 7), (16, 1), (17, 4)]
  | 5, 2 => [(11, 9), (12, 8), (10, 4)]
  | 5, 3 => [(12, 10), (8, 9), (11, 15), (14, 13)]
lemma chk_O3in_p2_1 : m4CheckAll 8 mask_O3in_p2_1 caseBU_O3in_p2_1 tab_O3in_p2_1 = true := by decide

def mask_O3in_0_0 (a : Fin 10) (i : Fin 5) : Bool :=
  let bits : Fin 10 → ℕ := ![14, 18, 20, 24, 2, 4, 8, 1, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_0_0 : Fin 5 → Option (Fin 10) := ![some ⟨7, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨6, by decide⟩, none]
def tab_O3in_0_0 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20)
  | 0, 0 => [(5, 6)]
  | 0, 1 => [(4, 9), (7, 18), (19, 8)]
  | 0, 2 => [(8, 1)]
  | 0, 3 => [(8, 17), (15, 16), (9, 0)]
  | 1, 0 => [(10, 5), (19, 6)]
  | 1, 1 => [(10, 4), (6, 8)]
  | 1, 2 => [(10, 9), (8, 16), (7, 17)]
  | 1, 3 => [(10, 15), (18, 9)]
  | 2, 0 => [(10, 11), (6, 5)]
  | 2, 1 => [(10, 9), (11, 4), (7, 6), (19, 8)]
  | 2, 2 => [(10, 8), (11, 9), (15, 4)]
  | 2, 3 => [(10, 18), (11, 17), (8, 16)]
  | 3, 0 => [(10, 12), (11, 6), (19, 5)]
  | 3, 1 => [(10, 11), (12, 9), (8, 3)]
  | 3, 2 => [(10, 8), (11, 12), (5, 4), (7, 2)]
  | 3, 3 => [(10, 18), (11, 15), (12, 16), (9, 17)]
  | 4, 0 => [(10, 11), (12, 13), (6, 5)]
  | 4, 1 => [(10, 12), (11, 13), (4, 8), (7, 3), (19, 6)]
  | 4, 2 => [(10, 13), (11, 12), (15, 16), (9, 2)]
  | 4, 3 => [(10, 8), (11, 18), (12, 9), (13, 17)]
  | 5, 0 => [(11, 14), (12, 13), (10, 6), (19, 5)]
  | 5, 1 => [(12, 10), (13, 14), (11, 7), (8, 4), (9, 3)]
  | 5, 2 => [(13, 11), (14, 10), (12, 5), (15, 1)]
  | 5, 3 => [(14, 12), (10, 11), (13, 16), (9, 18), (8, 17)]
lemma chk_O3in_0_0 : m4CheckAll 10 mask_O3in_0_0 caseBU_O3in_0_0 tab_O3in_0_0 = true := by decide

def mask_O3in_1_0 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![14, 18, 20, 24, 2, 5, 8, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_1_0 : Fin 5 → Option (Fin 9) := ![some ⟨7, by decide⟩, some ⟨4, by decide⟩, none, some ⟨6, by decide⟩, none]
def tab_O3in_1_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(16, 3), (18, 6)]
  | 0, 1 => [(7, 6), (4, 8)]
  | 0, 2 => []
  | 0, 3 => [(15, 14), (17, 8)]
  | 1, 0 => [(9, 6), (16, 3)]
  | 1, 1 => [(9, 8), (4, 7), (18, 6)]
  | 1, 2 => [(9, 14)]
  | 1, 3 => [(9, 15), (8, 17)]
  | 2, 0 => [(9, 10), (6, 2), (16, 3)]
  | 2, 1 => [(9, 7), (10, 4), (17, 1), (18, 8)]
  | 2, 2 => [(9, 8), (10, 14)]
  | 2, 3 => [(9, 15), (10, 8)]
  | 3, 0 => [(9, 11), (10, 6), (16, 3)]
  | 3, 1 => [(9, 10), (11, 4), (17, 8), (18, 7)]
  | 3, 2 => [(9, 7), (10, 11)]
  | 3, 3 => [(9, 15), (10, 8), (11, 14)]
  | 4, 0 => [(9, 12), (10, 11), (16, 3), (18, 6)]
  | 4, 1 => [(9, 11), (10, 12), (6, 7)]
  | 4, 2 => [(9, 10), (11, 12), (4, 8)]
  | 4, 3 => [(9, 8), (10, 15), (11, 17), (12, 14)]
  | 5, 0 => [(10, 13), (11, 12), (9, 6), (16, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 8), (4, 7), (18, 6)]
  | 5, 2 => [(12, 10), (13, 9), (11, 15)]
  | 5, 3 => [(13, 11), (9, 10), (12, 14), (8, 17)]
lemma chk_O3in_1_0 : m4CheckAll 9 mask_O3in_1_0 caseBU_O3in_1_0 tab_O3in_1_0 = true := by decide

def mask_O3in_2_0 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![14, 18, 20, 24, 2, 5, 9, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_2_0 : Fin 5 → Option (Fin 8) := ![some ⟨7, by decide⟩, some ⟨4, by decide⟩, none, none, none]
def tab_O3in_2_0 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(15, 3), (16, 2)]
  | 0, 1 => [(7, 4), (17, 6)]
  | 0, 2 => [(14, 5)]
  | 0, 3 => [(13, 0)]
  | 1, 0 => [(8, 2), (15, 3)]
  | 1, 1 => [(8, 4), (16, 1), (17, 6)]
  | 1, 2 => [(8, 7)]
  | 1, 3 => [(8, 0), (14, 13)]
  | 2, 0 => [(8, 9), (15, 3), (16, 2)]
  | 2, 1 => [(8, 7), (9, 4), (17, 6)]
  | 2, 2 => [(8, 14), (9, 13)]
  | 2, 3 => [(8, 5), (9, 6)]
  | 3, 0 => [(8, 10), (9, 2), (15, 3)]
  | 3, 1 => [(8, 9), (10, 4), (16, 1), (17, 6)]
  | 3, 2 => [(8, 4), (9, 10), (7, 1)]
  | 3, 3 => [(8, 13), (9, 14), (10, 5)]
  | 4, 0 => [(8, 9), (10, 11), (15, 3), (16, 2)]
  | 4, 1 => [(8, 11), (9, 10), (17, 4)]
  | 4, 2 => [(8, 10), (9, 11), (4, 7)]
  | 4, 3 => [(8, 13), (9, 14), (10, 6), (11, 0)]
  | 5, 0 => [(9, 12), (10, 11), (8, 2), (15, 3)]
  | 5, 1 => [(10, 8), (11, 12), (9, 4), (16, 1), (17, 6)]
  | 5, 2 => [(11, 9), (12, 8), (10, 7)]
  | 5, 3 => [(12, 10), (8, 9), (11, 14), (13, 0)]
lemma chk_O3in_2_0 : m4CheckAll 8 mask_O3in_2_0 caseBU_O3in_2_0 tab_O3in_2_0 = true := by decide

def mask_O3in_0_1 (a : Fin 10) (i : Fin 5) : Bool :=
  let bits : Fin 10 → ℕ := ![14, 18, 20, 24, 2, 4, 8, 17, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_0_1 : Fin 5 → Option (Fin 10) := ![some ⟨8, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨6, by decide⟩, none]
def tab_O3in_0_1 : Fin 6 → Fin 4 → List (Fin 20 × Fin 20)
  | 0, 0 => [(6, 5)]
  | 0, 1 => [(4, 8)]
  | 0, 2 => [(9, 16)]
  | 0, 3 => [(18, 15), (9, 17)]
  | 1, 0 => [(10, 5)]
  | 1, 1 => [(10, 4), (6, 8)]
  | 1, 2 => [(10, 9)]
  | 1, 3 => [(10, 15), (18, 17), (16, 9)]
  | 2, 0 => [(10, 11), (6, 5)]
  | 2, 1 => [(10, 4), (11, 8)]
  | 2, 2 => [(10, 15), (11, 9)]
  | 2, 3 => [(10, 9), (11, 17), (16, 18)]
  | 3, 0 => [(10, 12), (11, 5), (6, 2)]
  | 3, 1 => [(10, 11), (12, 8), (18, 9)]
  | 3, 2 => [(10, 17), (11, 12), (4, 2)]
  | 3, 3 => [(10, 16), (11, 15), (12, 9)]
  | 4, 0 => [(10, 13), (11, 12), (5, 6)]
  | 4, 1 => [(10, 11), (12, 13), (9, 6), (4, 7)]
  | 4, 2 => [(10, 12), (11, 13), (16, 8)]
  | 4, 3 => [(10, 9), (11, 18), (12, 17), (13, 15)]
  | 5, 0 => [(11, 14), (12, 13), (10, 6)]
  | 5, 1 => [(12, 10), (13, 14), (11, 9)]
  | 5, 2 => [(13, 11), (14, 10), (12, 4), (8, 5)]
  | 5, 3 => [(14, 12), (10, 11), (13, 17), (15, 18), (9, 16)]
lemma chk_O3in_0_1 : m4CheckAll 10 mask_O3in_0_1 caseBU_O3in_0_1 tab_O3in_0_1 = true := by decide

def mask_O3in_1_1 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![14, 18, 20, 24, 2, 5, 8, 17, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_1_1 : Fin 5 → Option (Fin 9) := ![some ⟨8, by decide⟩, some ⟨4, by decide⟩, none, some ⟨6, by decide⟩, none]
def tab_O3in_1_1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(16, 3)]
  | 0, 1 => [(8, 6)]
  | 0, 2 => [(14, 4)]
  | 0, 3 => [(17, 15)]
  | 1, 0 => [(9, 6), (16, 3)]
  | 1, 1 => [(9, 4), (8, 17)]
  | 1, 2 => [(9, 14), (15, 5)]
  | 1, 3 => [(9, 5)]
  | 2, 0 => [(9, 10), (16, 3)]
  | 2, 1 => [(9, 6), (10, 8)]
  | 2, 2 => [(9, 14), (10, 4)]
  | 2, 3 => [(9, 15), (10, 17)]
  | 3, 0 => [(9, 11), (10, 6), (16, 3)]
  | 3, 1 => [(9, 10), (11, 17)]
  | 3, 2 => [(9, 8), (10, 11), (4, 5)]
  | 3, 3 => [(9, 15), (10, 14), (11, 0)]
  | 4, 0 => [(9, 11), (10, 12), (6, 2), (16, 3)]
  | 4, 1 => [(9, 10), (11, 12), (4, 8)]
  | 4, 2 => [(9, 12), (10, 11)]
  | 4, 3 => [(9, 14), (10, 17), (11, 15), (12, 0)]
  | 5, 0 => [(10, 13), (11, 12), (9, 6), (16, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 4), (17, 8)]
  | 5, 2 => [(12, 10), (13, 9), (11, 14)]
  | 5, 3 => [(13, 11), (9, 10), (12, 15)]
lemma chk_O3in_1_1 : m4CheckAll 9 mask_O3in_1_1 caseBU_O3in_1_1 tab_O3in_1_1 = true := by decide

def mask_O3in_2_1 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![14, 18, 20, 24, 2, 5, 9, 17]
  (bits a >>> i.1) % 2 == 1
def caseBU_O3in_2_1 : Fin 5 → Option (Fin 8) := ![none, some ⟨4, by decide⟩, none, none, none]
def tab_O3in_2_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(15, 3), (16, 2)]
  | 0, 1 => [(4, 6), (13, 1)]
  | 0, 2 => []
  | 0, 3 => [(14, 5)]
  | 1, 0 => [(8, 3), (16, 2)]
  | 1, 1 => [(8, 4), (13, 1)]
  | 1, 2 => [(8, 2), (15, 1)]
  | 1, 3 => [(8, 6), (14, 5)]
  | 2, 0 => [(8, 9), (15, 3), (16, 2)]
  | 2, 1 => [(8, 4), (9, 7), (13, 1)]
  | 2, 2 => [(8, 5), (9, 14)]
  | 2, 3 => [(8, 0), (9, 6)]
  | 3, 0 => [(8, 10), (9, 3), (16, 2)]
  | 3, 1 => [(8, 9), (10, 4), (13, 1)]
  | 3, 2 => [(8, 4), (9, 10), (15, 1)]
  | 3, 3 => [(8, 6), (9, 14), (10, 5)]
  | 4, 0 => [(8, 11), (9, 10), (15, 3), (16, 2)]
  | 4, 1 => [(8, 10), (9, 11), (4, 6), (13, 1)]
  | 4, 2 => [(8, 9), (10, 11)]
  | 4, 3 => [(8, 14), (9, 6), (10, 5), (11, 0)]
  | 5, 0 => [(9, 12), (10, 11), (8, 2), (15, 3)]
  | 5, 1 => [(10, 8), (11, 12), (9, 4), (13, 1), (16, 7)]
  | 5, 2 => [(11, 9), (12, 8), (10, 4)]
  | 5, 3 => [(12, 10), (8, 9), (11, 14)]
lemma chk_O3in_2_1 : m4CheckAll 8 mask_O3in_2_1 caseBU_O3in_2_1 tab_O3in_2_1 = true := by decide

def mask_O2_sh_0 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![6, 10, 18, 13, 20, 24, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_sh_0 : Fin 5 → Option (Fin 8) := ![some ⟨6, by decide⟩, none, none, none, none]
def tab_O2_sh_0 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(15, 5), (16, 4)]
  | 0, 1 => [(6, 2), (7, 5), (17, 1)]
  | 0, 2 => [(7, 2), (14, 4)]
  | 0, 3 => [(13, 1)]
  | 1, 0 => [(8, 5), (16, 4)]
  | 1, 1 => [(8, 6), (7, 1), (14, 5)]
  | 1, 2 => [(8, 7), (13, 2), (17, 0)]
  | 1, 3 => [(8, 0), (15, 1)]
  | 2, 0 => [(8, 9), (15, 5), (16, 4)]
  | 2, 1 => [(8, 7), (9, 6), (14, 5), (17, 1)]
  | 2, 2 => [(8, 13), (9, 7)]
  | 2, 3 => [(8, 0), (9, 3)]
  | 3, 0 => [(8, 10), (9, 5), (16, 4)]
  | 3, 1 => [(8, 9), (10, 6), (14, 5), (17, 1)]
  | 3, 2 => [(8, 7), (9, 10), (15, 2)]
  | 3, 3 => [(8, 13), (9, 7), (10, 3)]
  | 4, 0 => [(8, 10), (9, 11), (15, 5), (16, 4)]
  | 4, 1 => [(8, 9), (10, 11), (14, 5), (17, 1)]
  | 4, 2 => [(8, 11), (9, 10), (6, 2), (7, 0)]
  | 4, 3 => [(8, 13), (9, 7), (10, 3), (11, 0)]
  | 5, 0 => [(9, 12), (10, 11), (8, 5), (16, 4)]
  | 5, 1 => [(10, 8), (11, 12), (9, 6), (14, 5), (17, 1)]
  | 5, 2 => [(11, 9), (12, 8), (10, 7), (15, 2)]
  | 5, 3 => [(12, 10), (8, 9), (11, 7), (13, 1)]
lemma chk_O2_sh_0 : m4CheckAll 8 mask_O2_sh_0 caseBU_O2_sh_0 tab_O2_sh_0 = true := by decide

def mask_O2_sh_1 (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![6, 10, 18, 13, 20, 24, 17, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_sh_1 : Fin 5 → Option (Fin 8) := ![some ⟨7, by decide⟩, none, none, none, none]
def tab_O2_sh_1 : Fin 6 → Fin 4 → List (Fin 18 × Fin 18)
  | 0, 0 => [(15, 5), (16, 4)]
  | 0, 1 => [(14, 5)]
  | 0, 2 => [(7, 2)]
  | 0, 3 => [(13, 0)]
  | 1, 0 => [(8, 5), (16, 4)]
  | 1, 1 => [(8, 7), (14, 5)]
  | 1, 2 => [(8, 2), (15, 6)]
  | 1, 3 => [(8, 0), (13, 1)]
  | 2, 0 => [(8, 9), (15, 5), (16, 4)]
  | 2, 1 => [(8, 7), (9, 2), (14, 5)]
  | 2, 2 => [(8, 2), (9, 13)]
  | 2, 3 => [(8, 3), (9, 0)]
  | 3, 0 => [(8, 10), (9, 5), (16, 4)]
  | 3, 1 => [(8, 9), (10, 7), (14, 5)]
  | 3, 2 => [(8, 13), (9, 10), (15, 2)]
  | 3, 3 => [(8, 3), (9, 1), (10, 0)]
  | 4, 0 => [(8, 10), (9, 11), (15, 5), (16, 4)]
  | 4, 1 => [(8, 9), (10, 11), (14, 5)]
  | 4, 2 => [(8, 11), (9, 10), (7, 2)]
  | 4, 3 => [(8, 13), (9, 3), (10, 1), (11, 0)]
  | 5, 0 => [(9, 12), (10, 11), (8, 4), (15, 5)]
  | 5, 1 => [(10, 8), (11, 12), (9, 7), (14, 5), (16, 2)]
  | 5, 2 => [(11, 9), (12, 8), (10, 13)]
  | 5, 3 => [(12, 10), (8, 9), (11, 0)]
lemma chk_O2_sh_1 : m4CheckAll 8 mask_O2_sh_1 caseBU_O2_sh_1 tab_O2_sh_1 = true := by decide

def mask_O2_pr_0 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![6, 10, 18, 12, 20, 24, 1, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_pr_0 : Fin 5 → Option (Fin 9) := ![some ⟨6, by decide⟩, none, none, none, none]
def tab_O2_pr_0 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(16, 5), (17, 4), (18, 3)]
  | 0, 1 => [(6, 5), (7, 2), (15, 8)]
  | 0, 2 => [(14, 4), (8, 2)]
  | 0, 3 => [(7, 3), (8, 0)]
  | 1, 0 => [(9, 3), (16, 5), (17, 4)]
  | 1, 1 => [(9, 7), (8, 2), (15, 5), (18, 1)]
  | 1, 2 => [(9, 8), (7, 0), (6, 4)]
  | 1, 3 => [(9, 14)]
  | 2, 0 => [(9, 10), (16, 5), (17, 4)]
  | 2, 1 => [(9, 8), (10, 6), (15, 7)]
  | 2, 2 => [(9, 7), (10, 8), (18, 0)]
  | 2, 3 => [(9, 14), (10, 7)]
  | 3, 0 => [(9, 11), (10, 4), (16, 5), (18, 3)]
  | 3, 1 => [(9, 10), (11, 8), (6, 5), (15, 7), (17, 2)]
  | 3, 2 => [(9, 7), (10, 11)]
  | 3, 3 => [(9, 14), (10, 7), (11, 3), (8, 0)]
  | 4, 0 => [(9, 10), (11, 12), (16, 5), (17, 4), (18, 3)]
  | 4, 1 => [(9, 12), (10, 11), (8, 1), (6, 2), (15, 5)]
  | 4, 2 => [(9, 11), (10, 12), (7, 2)]
  | 4, 3 => [(9, 8), (10, 14), (11, 7), (12, 3)]
  | 5, 0 => [(10, 13), (11, 12), (9, 3), (16, 5), (17, 4)]
  | 5, 1 => [(11, 9), (12, 13), (10, 8), (7, 5), (6, 2), (18, 1)]
  | 5, 2 => [(12, 10), (13, 9), (11, 14), (15, 4)]
  | 5, 3 => [(13, 11), (9, 10), (12, 7), (8, 0)]
lemma chk_O2_pr_0 : m4CheckAll 9 mask_O2_pr_0 caseBU_O2_pr_0 tab_O2_pr_0 = true := by decide

def mask_O2_pr_1 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![6, 10, 18, 12, 20, 24, 5, 1, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_pr_1 : Fin 5 → Option (Fin 9) := ![some ⟨7, by decide⟩, none, none, none, none]
def tab_O2_pr_1 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(17, 4), (18, 3)]
  | 0, 1 => [(8, 2), (7, 1), (15, 5)]
  | 0, 2 => [(14, 2)]
  | 0, 3 => [(8, 3)]
  | 1, 0 => [(9, 3), (17, 4)]
  | 1, 1 => [(9, 7), (8, 1), (15, 5)]
  | 1, 2 => [(9, 8), (18, 0)]
  | 1, 3 => [(9, 0), (14, 1)]
  | 2, 0 => [(9, 10), (17, 4), (18, 3)]
  | 2, 1 => [(9, 8), (10, 7), (15, 5)]
  | 2, 2 => [(9, 14), (10, 8)]
  | 2, 3 => [(9, 1), (10, 3)]
  | 3, 0 => [(9, 10), (11, 4), (18, 3)]
  | 3, 1 => [(9, 11), (10, 8), (7, 2), (15, 5)]
  | 3, 2 => [(9, 8), (10, 11)]
  | 3, 3 => [(9, 14), (10, 0), (11, 8), (17, 6)]
  | 4, 0 => [(9, 11), (10, 12), (17, 4), (18, 3)]
  | 4, 1 => [(9, 10), (11, 12), (15, 5)]
  | 4, 2 => [(9, 12), (10, 11), (7, 4), (8, 0)]
  | 4, 3 => [(9, 14), (10, 8), (11, 1), (12, 0)]
  | 5, 0 => [(10, 13), (11, 12), (9, 4), (18, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 8), (15, 5), (17, 2)]
  | 5, 2 => [(12, 10), (13, 9), (11, 7)]
  | 5, 3 => [(13, 11), (9, 10), (12, 8), (14, 0)]
lemma chk_O2_pr_1 : m4CheckAll 9 mask_O2_pr_1 caseBU_O2_pr_1 tab_O2_pr_1 = true := by decide

def mask_O2_pr_2 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![6, 10, 18, 12, 20, 24, 5, 9, 1]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_pr_2 : Fin 5 → Option (Fin 9) := ![some ⟨8, by decide⟩, none, none, none, none]
def tab_O2_pr_2 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(18, 3)]
  | 0, 1 => [(8, 2), (15, 5)]
  | 0, 2 => [(14, 4)]
  | 0, 3 => []
  | 1, 0 => [(9, 4), (18, 3)]
  | 1, 1 => [(9, 8), (15, 5)]
  | 1, 2 => [(9, 2), (14, 0)]
  | 1, 3 => [(9, 0)]
  | 2, 0 => [(9, 10), (18, 3)]
  | 2, 1 => [(9, 8), (10, 2), (15, 5)]
  | 2, 2 => [(9, 4), (10, 14)]
  | 2, 3 => [(9, 1), (10, 7)]
  | 3, 0 => [(9, 10), (11, 4), (18, 3)]
  | 3, 1 => [(9, 11), (10, 8), (15, 5)]
  | 3, 2 => [(9, 14), (10, 11)]
  | 3, 3 => [(9, 7), (10, 0), (11, 3)]
  | 4, 0 => [(9, 12), (10, 11), (18, 3)]
  | 4, 1 => [(9, 10), (11, 12), (8, 1), (15, 5)]
  | 4, 2 => [(9, 11), (10, 12)]
  | 4, 3 => [(9, 14), (10, 6), (11, 0), (12, 7)]
  | 5, 0 => [(10, 13), (11, 12), (9, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 8), (15, 5), (18, 1)]
  | 5, 2 => [(12, 10), (13, 9), (11, 8)]
  | 5, 3 => [(13, 11), (9, 10), (12, 14)]
lemma chk_O2_pr_2 : m4CheckAll 9 mask_O2_pr_2 caseBU_O2_pr_2 tab_O2_pr_2 = true := by decide

def mask_O2_pr_3 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![6, 10, 18, 12, 20, 24, 5, 9, 17]
  (bits a >>> i.1) % 2 == 1
def caseBU_O2_pr_3 : Fin 5 → Option (Fin 9) := ![none, none, none, none, none]
def tab_O2_pr_3 : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => []
  | 0, 1 => [(14, 1), (15, 5)]
  | 0, 2 => []
  | 0, 3 => []
  | 1, 0 => [(9, 4)]
  | 1, 1 => [(9, 5), (14, 1), (15, 7)]
  | 1, 2 => [(9, 2)]
  | 1, 3 => [(9, 3)]
  | 2, 0 => [(9, 10)]
  | 2, 1 => [(9, 8), (10, 7), (14, 1), (15, 5)]
  | 2, 2 => [(9, 6), (10, 4)]
  | 2, 3 => [(9, 0), (10, 6)]
  | 3, 0 => [(9, 10), (11, 3)]
  | 3, 1 => [(9, 11), (10, 7), (14, 1), (15, 5)]
  | 3, 2 => [(9, 2), (10, 11)]
  | 3, 3 => [(9, 1), (10, 6), (11, 0)]
  | 4, 0 => [(9, 12), (10, 11)]
  | 4, 1 => [(9, 10), (11, 12), (14, 1), (15, 5)]
  | 4, 2 => [(9, 11), (10, 12)]
  | 4, 3 => [(9, 7), (10, 6), (11, 3), (12, 1)]
  | 5, 0 => [(10, 13), (11, 12), (9, 5)]
  | 5, 1 => [(11, 9), (12, 13), (10, 1), (14, 2), (15, 5)]
  | 5, 2 => [(12, 10), (13, 9), (11, 0)]
  | 5, 3 => [(13, 11), (9, 10), (12, 3)]
lemma chk_O2_pr_3 : m4CheckAll 9 mask_O2_pr_3 caseBU_O2_pr_3 tab_O2_pr_3 = true := by decide

def mask_K23e_subB (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![28, 9, 17, 10, 18, 1, 2, 4, 4]
  (bits a >>> i.1) % 2 == 1
def caseBU_K23e_subB : Fin 5 → Option (Fin 9) := ![some ⟨5, by decide⟩, some ⟨6, by decide⟩, some ⟨7, by decide⟩, none, none]
def tab_K23e_subB : Fin 6 → Fin 4 → List (Fin 19 × Fin 19)
  | 0, 0 => [(17, 7), (18, 8)]
  | 0, 1 => []
  | 0, 2 => [(5, 8), (7, 6)]
  | 0, 3 => [(15, 14), (16, 1), (8, 3)]
  | 1, 0 => [(9, 7), (17, 8)]
  | 1, 1 => [(9, 6), (18, 1)]
  | 1, 2 => [(9, 5), (15, 8)]
  | 1, 3 => [(9, 8), (14, 16)]
  | 2, 0 => [(9, 10), (17, 7), (18, 8)]
  | 2, 1 => [(9, 6), (10, 5)]
  | 2, 2 => [(9, 7), (10, 15), (8, 14)]
  | 2, 3 => [(9, 8), (10, 16)]
  | 3, 0 => [(9, 11), (10, 7), (17, 8)]
  | 3, 1 => [(9, 10), (11, 6), (18, 1)]
  | 3, 2 => [(9, 16), (10, 11), (5, 8)]
  | 3, 3 => [(9, 15), (10, 14), (11, 8)]
  | 4, 0 => [(9, 11), (10, 12), (17, 7), (18, 8)]
  | 4, 1 => [(9, 10), (11, 12)]
  | 4, 2 => [(9, 12), (10, 11), (8, 5), (6, 7)]
  | 4, 3 => [(9, 14), (10, 15), (11, 8), (12, 16)]
  | 5, 0 => [(10, 13), (11, 12), (9, 7), (17, 8)]
  | 5, 1 => [(11, 9), (12, 13), (10, 6), (18, 1)]
  | 5, 2 => [(12, 10), (13, 9), (11, 8), (16, 5)]
  | 5, 3 => [(13, 11), (9, 10), (12, 14), (8, 15)]
lemma chk_K23e_subB : m4CheckAll 9 mask_K23e_subB caseBU_K23e_subB tab_K23e_subB = true := by decide

def mask_K5_T5 (a : Fin 11) (i : Fin 5) : Bool :=
  let bits : Fin 11 → ℕ := ![31, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16]
  (bits a >>> i.1) % 2 == 1
def mode_K5_T5 : Fin 5 → M5Mode 11 := ![.sw2Pair ⟨1, by decide⟩ ⟨2, by decide⟩, .sw2Pair ⟨3, by decide⟩ ⟨4, by decide⟩, .sw2Pair ⟨5, by decide⟩ ⟨6, by decide⟩, .sw2Pair ⟨7, by decide⟩ ⟨8, by decide⟩, .sw2Pair ⟨9, by decide⟩ ⟨10, by decide⟩]
def tab_K5_T5 : Fin 6 → Fin 5 → List (Fin 26 × Fin 26)
  | 0, 0 => [(19, 17), (20, 8), (4, 23)]
  | 0, 1 => [(24, 6), (16, 9), (25, 18), (7, 2)]
  | 0, 2 => [(22, 10), (3, 8)]
  | 0, 3 => [(10, 21), (5, 1), (6, 9)]
  | 0, 4 => [(2, 5), (7, 4), (3, 1)]
  | 1, 0 => [(11, 17), (8, 23), (19, 25)]
  | 1, 1 => [(11, 18), (20, 2), (6, 10), (16, 24)]
  | 1, 2 => [(11, 7), (22, 8), (1, 9)]
  | 1, 3 => [(11, 10), (1, 4), (21, 5), (9, 3)]
  | 1, 4 => [(11, 6), (7, 3), (2, 4), (8, 5)]
  | 2, 0 => [(11, 17), (12, 4), (8, 20), (6, 10), (18, 19)]
  | 2, 1 => [(11, 23), (12, 7), (9, 2), (16, 24)]
  | 2, 2 => [(11, 21), (12, 1), (9, 3), (10, 8)]
  | 2, 3 => [(11, 5), (12, 25), (1, 3), (6, 22)]
  | 2, 4 => [(11, 8), (12, 5), (4, 7), (2, 3)]
  | 3, 0 => [(11, 10), (12, 8), (13, 18), (20, 19)]
  | 3, 1 => [(11, 16), (12, 9), (13, 6), (7, 10), (2, 24)]
  | 3, 2 => [(11, 7), (12, 21), (13, 4), (8, 1), (25, 17)]
  | 3, 3 => [(11, 3), (12, 13), (9, 22), (1, 23), (5, 2)]
  | 3, 4 => [(11, 6), (12, 5), (13, 3), (2, 4)]
  | 4, 0 => [(11, 17), (12, 20), (13, 10), (14, 4), (23, 24)]
  | 4, 1 => [(11, 6), (12, 18), (13, 19), (14, 16), (2, 8)]
  | 4, 2 => [(11, 21), (12, 8), (13, 14), (25, 22), (9, 7)]
  | 4, 3 => [(11, 12), (13, 3), (14, 9), (5, 2), (4, 1), (10, 6)]
  | 4, 4 => [(11, 1), (12, 13), (14, 5), (6, 7), (3, 2)]
  | 5, 0 => [(12, 15), (13, 14), (11, 4), (23, 17), (10, 8), (19, 20)]
  | 5, 1 => [(13, 11), (14, 15), (12, 16), (25, 18), (24, 6)]
  | 5, 2 => [(14, 12), (15, 11), (13, 7), (9, 21), (3, 1), (22, 10)]
  | 5, 3 => [(15, 13), (11, 12), (14, 2), (9, 6), (1, 5)]
  | 5, 4 => [(11, 14), (12, 13), (15, 8), (7, 4), (5, 3), (2, 6)]
lemma chk_K5_T5 : m5CheckAll 11 mask_K5_T5 mode_K5_T5 tab_K5_T5 = true := by decide

def mask_K5_T3b (a : Fin 8) (i : Fin 5) : Bool :=
  let bits : Fin 8 → ℕ := ![7, 9, 17, 10, 18, 12, 20, 24]
  (bits a >>> i.1) % 2 == 1
def mode_K5_T3b : Fin 5 → M5Mode 8 := ![.opt2, .opt2, .opt2, .opt1, .opt1]
def tab_K5_T3b : Fin 6 → Fin 5 → List (Fin 23 × Fin 23)
  | 0, 0 => [(19, 7), (20, 3)]
  | 0, 1 => [(18, 5), (16, 2)]
  | 0, 2 => [(14, 2), (17, 3)]
  | 0, 3 => [(13, 6), (15, 2)]
  | 0, 4 => []
  | 1, 0 => [(8, 6), (14, 7), (15, 4)]
  | 1, 1 => [(8, 1), (20, 7)]
  | 1, 2 => [(8, 4), (18, 7), (17, 1)]
  | 1, 3 => [(8, 0), (13, 6)]
  | 1, 4 => [(8, 5), (19, 1), (16, 0)]
  | 2, 0 => [(8, 9), (14, 6), (15, 7), (17, 5)]
  | 2, 1 => [(8, 7), (9, 1), (18, 6)]
  | 2, 2 => [(8, 3), (9, 7), (19, 2)]
  | 2, 3 => [(8, 4), (9, 0), (20, 2)]
  | 2, 4 => [(8, 1), (9, 3), (13, 5), (16, 0)]
  | 3, 0 => [(8, 10), (9, 3), (14, 7), (15, 4), (16, 6), (17, 5)]
  | 3, 1 => [(8, 9), (10, 2), (18, 7), (20, 1)]
  | 3, 2 => [(8, 3), (9, 10), (13, 4)]
  | 3, 3 => [(8, 6), (9, 0), (10, 4), (19, 2)]
  | 3, 4 => [(8, 5), (9, 1), (10, 0)]
  | 4, 0 => [(8, 9), (10, 11), (14, 5), (15, 4), (16, 6)]
  | 4, 1 => [(8, 11), (9, 10), (13, 6), (20, 1), (17, 5)]
  | 4, 2 => [(8, 10), (9, 11), (18, 4), (19, 2)]
  | 4, 3 => [(8, 4), (9, 6), (10, 2), (11, 0)]
  | 4, 4 => [(8, 3), (9, 0), (10, 5), (11, 1)]
  | 5, 0 => [(9, 12), (10, 11), (8, 5), (14, 6), (15, 3)]
  | 5, 1 => [(10, 8), (11, 12), (9, 2), (13, 5), (16, 6)]
  | 5, 2 => [(11, 9), (12, 8), (10, 7), (19, 2)]
  | 5, 3 => [(12, 10), (8, 9), (11, 4), (20, 2), (17, 0)]
  | 5, 4 => [(8, 11), (9, 10), (12, 0), (18, 3)]
lemma chk_K5_T3b : m5CheckAll 8 mask_K5_T3b mode_K5_T3b tab_K5_T3b = true := by decide

def mask_K5_T2 (a : Fin 10) (i : Fin 5) : Bool :=
  let bits : Fin 10 → ℕ := ![3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
  (bits a >>> i.1) % 2 == 1
def mode_K5_T2 : Fin 5 → M5Mode 10 := ![.opt1, .opt1, .opt1, .opt1, .opt1]
def tab_K5_T2 : Fin 6 → Fin 5 → List (Fin 25 × Fin 25)
  | 0, 0 => [(16, 7), (18, 8)]
  | 0, 1 => [(15, 7)]
  | 0, 2 => []
  | 0, 3 => [(17, 3), (19, 4)]
  | 0, 4 => []
  | 1, 0 => [(10, 6)]
  | 1, 1 => [(10, 3)]
  | 1, 2 => [(10, 5), (16, 2), (19, 0)]
  | 1, 3 => [(10, 1), (15, 8), (17, 0)]
  | 1, 4 => [(10, 2), (18, 4)]
  | 2, 0 => [(10, 11), (16, 7), (18, 8), (19, 5)]
  | 2, 1 => [(10, 3), (11, 1), (15, 8)]
  | 2, 2 => [(10, 6), (11, 0)]
  | 2, 3 => [(10, 0), (11, 4)]
  | 2, 4 => [(10, 1), (11, 5), (17, 0)]
  | 3, 0 => [(10, 11), (12, 5), (16, 8)]
  | 3, 1 => [(10, 12), (11, 1), (15, 9), (19, 7)]
  | 3, 2 => [(10, 5), (11, 12), (18, 0)]
  | 3, 3 => [(10, 3), (11, 0), (12, 1)]
  | 3, 4 => [(10, 7), (11, 4), (12, 0), (17, 5)]
  | 4, 0 => [(10, 12), (11, 13)]
  | 4, 1 => [(10, 11), (12, 13), (15, 9), (19, 1)]
  | 4, 2 => [(10, 13), (11, 12)]
  | 4, 3 => [(10, 0), (11, 6), (12, 4), (13, 1), (17, 3)]
  | 4, 4 => [(10, 7), (11, 5), (12, 2), (13, 0), (16, 1), (18, 4)]
  | 5, 0 => [(11, 14), (12, 13), (10, 8)]
  | 5, 1 => [(12, 10), (13, 14), (11, 1), (18, 3)]
  | 5, 2 => [(13, 11), (14, 10), (12, 0), (15, 9)]
  | 5, 3 => [(14, 12), (10, 11), (13, 0), (16, 1), (17, 6), (19, 4)]
  | 5, 4 => [(10, 13), (11, 12), (14, 0)]
lemma chk_K5_T2 : m5CheckAll 10 mask_K5_T2 mode_K5_T2 tab_K5_T2 = true := by decide

def mask_K5_T4 (a : Fin 9) (i : Fin 5) : Bool :=
  let bits : Fin 9 → ℕ := ![15, 17, 18, 20, 24, 1, 2, 4, 8]
  (bits a >>> i.1) % 2 == 1
def mode_K5_T4 : Fin 5 → M5Mode 9 := ![.sw3Opt1 ⟨5, by decide⟩, .sw3Opt1 ⟨6, by decide⟩, .sw3Opt1 ⟨7, by decide⟩, .sw3Opt1 ⟨8, by decide⟩, .opt1]
def tab_K5_T4 : Fin 6 → Fin 5 → List (Fin 24 × Fin 24)
  | 0, 0 => [(17, 16), (18, 6)]
  | 0, 1 => [(5, 8), (19, 7)]
  | 0, 2 => [(6, 14), (22, 1)]
  | 0, 3 => [(6, 7), (20, 5), (21, 2)]
  | 0, 4 => [(7, 5), (15, 8)]
  | 1, 0 => [(9, 6), (21, 4), (18, 8)]
  | 1, 1 => [(9, 14), (8, 7)]
  | 1, 2 => [(9, 8), (5, 6), (20, 4), (22, 2)]
  | 1, 3 => [(9, 7), (19, 2)]
  | 1, 4 => [(9, 0), (16, 5), (15, 17)]
  | 2, 0 => [(9, 16), (10, 8), (6, 4), (22, 3)]
  | 2, 1 => [(9, 14), (10, 7), (8, 1)]
  | 2, 2 => [(9, 15), (10, 5), (19, 2)]
  | 2, 3 => [(9, 10), (20, 5), (21, 1), (18, 7)]
  | 2, 4 => [(9, 17), (10, 6), (5, 7)]
  | 3, 0 => [(9, 17), (10, 7), (11, 6), (20, 4)]
  | 3, 1 => [(9, 5), (10, 8), (11, 7), (19, 3)]
  | 3, 2 => [(9, 10), (11, 14), (8, 1), (22, 2)]
  | 3, 3 => [(9, 15), (10, 11), (21, 2), (18, 7)]
  | 3, 4 => [(9, 11), (10, 5), (6, 16)]
  | 4, 0 => [(9, 7), (10, 6), (11, 17), (12, 2)]
  | 4, 1 => [(9, 5), (10, 7), (11, 12), (19, 3), (21, 4), (22, 1), (18, 8)]
  | 4, 2 => [(9, 8), (10, 5), (11, 15), (12, 4)]
  | 4, 3 => [(9, 10), (11, 16), (12, 14)]
  | 4, 4 => [(9, 11), (10, 12), (8, 6), (20, 7)]
  | 5, 0 => [(10, 13), (11, 12), (9, 8), (16, 6), (20, 3)]
  | 5, 1 => [(11, 9), (12, 13), (10, 5), (19, 3), (21, 4)]
  | 5, 2 => [(12, 10), (13, 9), (11, 15), (14, 8), (22, 1)]
  | 5, 3 => [(13, 11), (9, 10), (12, 7), (5, 2), (18, 6)]
  | 5, 4 => [(9, 12), (10, 11), (13, 6), (17, 7)]
lemma chk_K5_T4 : m5CheckAll 9 mask_K5_T4 mode_K5_T4 tab_K5_T4 = true := by decide

def mask_K5_T3a (a : Fin 7) (i : Fin 5) : Bool :=
  let bits : Fin 7 → ℕ := ![7, 25, 1, 10, 18, 12, 20]
  (bits a >>> i.1) % 2 == 1
def mode_K5_T3a : Fin 5 → M5Mode 7 := ![.sw3Opt1 ⟨2, by decide⟩, .opt2, .opt2, .opt2, .opt2]
def tab_K5_T3a : Fin 6 → Fin 5 → List (Fin 22 × Fin 22)
  | 0, 0 => [(3, 6), (15, 4)]
  | 0, 1 => [(12, 6), (16, 5)]
  | 0, 2 => [(2, 4), (13, 1), (17, 3)]
  | 0, 3 => [(18, 2), (14, 4), (21, 0)]
  | 0, 4 => [(2, 5), (19, 3), (20, 0)]
  | 1, 0 => [(7, 6), (14, 4)]
  | 1, 1 => [(7, 2), (19, 1), (15, 6), (16, 5)]
  | 1, 2 => [(7, 3), (12, 4), (13, 1)]
  | 1, 3 => [(7, 4), (2, 6), (21, 0)]
  | 1, 4 => [(7, 5), (18, 2), (20, 0), (17, 3)]
  | 2, 0 => [(7, 4), (8, 5), (15, 6), (16, 3)]
  | 2, 1 => [(7, 2), (8, 6), (14, 1), (17, 5)]
  | 2, 2 => [(7, 3), (8, 12), (13, 1), (20, 4)]
  | 2, 3 => [(7, 8), (18, 6), (19, 4), (21, 2)]
  | 2, 4 => [(7, 5), (8, 0), (2, 3)]
  | 3, 0 => [(7, 8), (9, 4), (13, 6)]
  | 3, 1 => [(7, 12), (8, 9), (14, 1), (15, 6), (16, 5)]
  | 3, 2 => [(7, 9), (8, 2), (18, 1), (20, 4), (21, 3)]
  | 3, 3 => [(7, 6), (8, 0), (9, 2), (17, 4)]
  | 3, 4 => [(7, 5), (8, 3), (9, 0), (19, 2)]
  | 4, 0 => [(7, 8), (9, 10), (4, 5), (14, 3), (15, 6)]
  | 4, 1 => [(7, 2), (8, 10), (9, 6), (19, 1), (16, 5)]
  | 4, 2 => [(7, 9), (8, 2), (10, 3), (13, 1), (20, 4)]
  | 4, 3 => [(7, 10), (8, 9), (18, 6), (21, 0), (17, 4)]
  | 4, 4 => [(7, 5), (8, 3), (9, 12), (10, 0)]
  | 5, 0 => [(8, 11), (9, 10), (7, 5), (13, 6), (14, 3)]
  | 5, 1 => [(9, 7), (10, 11), (8, 2), (19, 1), (16, 5), (17, 6)]
  | 5, 2 => [(10, 8), (11, 7), (9, 2), (18, 1), (15, 4)]
  | 5, 3 => [(11, 9), (7, 8), (10, 6), (12, 4), (21, 0)]
  | 5, 4 => [(7, 10), (8, 9), (11, 3), (20, 0)]
lemma chk_K5_T3a : m5CheckAll 7 mask_K5_T3a mode_K5_T3a tab_K5_T3a = true := by decide

end PatternTables


section PatternMeta

def pos_O4_t0 : List (Fin 12 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (2, 1), (3, 2), (4, 2), (5, 3), (6, 3), (7, 4), (8, 4), (9, 0), (10, 0), (11, 0)]
def dp_O4_t0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
def ne_O4_t0 : List (Fin 12 × Fin 12) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (9, 11), (10, 11)]
def pos_O4_t1 : List (Fin 11 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (2, 1), (3, 0), (3, 2), (4, 2), (5, 3), (6, 3), (7, 4), (8, 4), (9, 0), (10, 0)]
def dp_O4_t1 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3), (0, 4)]
def ne_O4_t1 : List (Fin 11 × Fin 11) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (3, 4), (3, 9), (3, 10), (5, 6), (7, 8), (9, 10)]
def pos_O4_t2 : List (Fin 10 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (2, 1), (3, 0), (3, 2), (4, 2), (5, 0), (5, 3), (6, 3), (7, 4), (8, 4), (9, 0)]
def dp_O4_t2 : List (Fin 5 × Fin 5) := [(0, 1), (0, 4)]
def ne_O4_t2 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (3, 4), (3, 5), (3, 9), (5, 6), (5, 9), (7, 8)]
def pos_O4_t3 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (2, 1), (3, 0), (3, 2), (4, 2), (5, 0), (5, 3), (6, 3), (7, 0), (7, 4), (8, 4)]
def dp_O4_t3 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O4_t3 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (3, 4), (3, 5), (3, 7), (5, 6), (5, 7), (7, 8)]
def pos_O3tr_v0 : List (Fin 9 × Fin 5) := [(0, 0), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1), (2, 3), (3, 1), (3, 4), (4, 2), (5, 3), (6, 4), (7, 0), (8, 0)]
def dp_O3tr_v0 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O3tr_v0 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (7, 8)]
def pos_O3tr_t0 : List (Fin 10 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1), (2, 3), (3, 1), (3, 4), (4, 2), (5, 3), (6, 4), (7, 0), (8, 0), (9, 0)]
def dp_O3tr_t0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
def ne_O3tr_t0 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (7, 8), (7, 9), (8, 9)]
def pos_O3tr_t1 : List (Fin 9 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1), (2, 3), (3, 1), (3, 4), (4, 0), (4, 2), (5, 3), (6, 4), (7, 0), (8, 0)]
def dp_O3tr_t1 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3), (0, 4)]
def ne_O3tr_t1 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (4, 7), (4, 8), (7, 8)]
def pos_O3tr_t2 : List (Fin 8 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1), (2, 3), (3, 1), (3, 4), (4, 0), (4, 2), (5, 0), (5, 3), (6, 4), (7, 0)]
def dp_O3tr_t2 : List (Fin 5 × Fin 5) := [(0, 1), (0, 4)]
def ne_O3tr_t2 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (4, 5), (4, 7), (5, 7)]
def pos_O3tr_t3 : List (Fin 7 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1), (2, 3), (3, 1), (3, 4), (4, 0), (4, 2), (5, 0), (5, 3), (6, 0), (6, 4)]
def dp_O3tr_t3 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O3tr_t3 : List (Fin 7 × Fin 7) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
def pos_O3in_p2_0 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 0), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 2), (6, 3), (7, 0), (8, 0)]
def dp_O3in_p2_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3)]
def ne_O3in_p2_0 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (2, 8), (3, 6), (7, 8)]
def pos_O3in_p2_1 : List (Fin 8 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 0), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 2), (6, 0), (6, 3), (7, 0)]
def dp_O3in_p2_1 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O3in_p2_1 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (3, 6), (6, 7)]
def pos_O3in_0_0 : List (Fin 10 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 2), (6, 3), (7, 0), (8, 0), (9, 0)]
def dp_O3in_0_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
def ne_O3in_0_0 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (7, 8), (7, 9), (8, 9)]
def pos_O3in_1_0 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 0), (5, 2), (6, 3), (7, 0), (8, 0)]
def dp_O3in_1_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3), (0, 4)]
def ne_O3in_1_0 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (5, 7), (5, 8), (7, 8)]
def pos_O3in_2_0 : List (Fin 8 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 0), (5, 2), (6, 0), (6, 3), (7, 0)]
def dp_O3in_2_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 4)]
def ne_O3in_2_0 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (5, 6), (5, 7), (6, 7)]
def pos_O3in_0_1 : List (Fin 10 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 2), (6, 3), (7, 0), (7, 4), (8, 0), (9, 0)]
def dp_O3in_0_1 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3)]
def ne_O3in_0_1 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 6), (3, 7), (7, 8), (7, 9), (8, 9)]
def pos_O3in_1_1 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 0), (5, 2), (6, 3), (7, 0), (7, 4), (8, 0)]
def dp_O3in_1_1 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3)]
def ne_O3in_1_1 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 6), (3, 7), (5, 7), (5, 8), (7, 8)]
def pos_O3in_2_1 : List (Fin 8 × Fin 5) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (3, 3), (3, 4), (4, 1), (5, 0), (5, 2), (6, 0), (6, 3), (7, 0), (7, 4)]
def dp_O3in_2_1 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O3in_2_1 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 6), (3, 7), (5, 6), (5, 7), (6, 7)]
def pos_O2_sh_0 : List (Fin 8 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 0), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (7, 0)]
def dp_O2_sh_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 4)]
def ne_O2_sh_0 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (6, 7)]
def pos_O2_sh_1 : List (Fin 8 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 0), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (6, 4), (7, 0)]
def dp_O2_sh_1 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O2_sh_1 : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (5, 6), (6, 7)]
def pos_O2_pr_0 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (7, 0), (8, 0)]
def dp_O2_pr_0 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
def ne_O2_pr_0 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]
def pos_O2_pr_1 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (6, 2), (7, 0), (8, 0)]
def dp_O2_pr_1 : List (Fin 5 × Fin 5) := [(0, 1), (0, 3), (0, 4)]
def ne_O2_pr_1 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (6, 7), (6, 8), (7, 8)]
def pos_O2_pr_2 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (6, 2), (7, 0), (7, 3), (8, 0)]
def dp_O2_pr_2 : List (Fin 5 × Fin 5) := [(0, 1), (0, 4)]
def ne_O2_pr_2 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 3), (1, 5), (1, 7), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (6, 8), (7, 8)]
def pos_O2_pr_3 : List (Fin 9 × Fin 5) := [(0, 1), (0, 2), (1, 1), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3), (4, 2), (4, 4), (5, 3), (5, 4), (6, 0), (6, 2), (7, 0), (7, 3), (8, 0), (8, 4)]
def dp_O2_pr_3 : List (Fin 5 × Fin 5) := [(0, 1)]
def ne_O2_pr_3 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 3), (1, 5), (1, 7), (2, 4), (2, 5), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
def pos_K23e_subB : List (Fin 9 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 0), (1, 3), (2, 0), (2, 4), (3, 1), (3, 3), (4, 1), (4, 4), (5, 0), (6, 1), (7, 2), (8, 2)]
def dp_K23e_subB : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (1, 2)]
def ne_K23e_subB : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 6), (4, 6), (7, 8)]
def pos_K5_T5 : List (Fin 11 × Fin 5) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (2, 0), (3, 1), (4, 1), (5, 2), (6, 2), (7, 3), (8, 3), (9, 4), (10, 4)]
def dp_K5_T5 : List (Fin 5 × Fin 5) := []
def ne_K5_T5 : List (Fin 11 × Fin 11) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10)]
def pos_K5_T3b : List (Fin 8 × Fin 5) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 4), (3, 1), (3, 3), (4, 1), (4, 4), (5, 2), (5, 3), (6, 2), (6, 4), (7, 3), (7, 4)]
def dp_K5_T3b : List (Fin 5 × Fin 5) := []
def ne_K5_T3b : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (1, 7), (2, 4), (2, 6), (2, 7), (3, 4), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
def pos_K5_T2 : List (Fin 10 × Fin 5) := [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 3), (3, 0), (3, 4), (4, 1), (4, 2), (5, 1), (5, 3), (6, 1), (6, 4), (7, 2), (7, 3), (8, 2), (8, 4), (9, 3), (9, 4)]
def dp_K5_T2 : List (Fin 5 × Fin 5) := []
def ne_K5_T2 : List (Fin 10 × Fin 10) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
def pos_K5_T4 : List (Fin 9 × Fin 5) := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 4), (2, 1), (2, 4), (3, 2), (3, 4), (4, 3), (4, 4), (5, 0), (6, 1), (7, 2), (8, 3)]
def dp_K5_T4 : List (Fin 5 × Fin 5) := []
def ne_K5_T4 : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 6), (3, 4), (3, 7), (4, 8)]
def pos_K5_T3a : List (Fin 7 × Fin 5) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (1, 4), (2, 0), (3, 1), (3, 3), (4, 1), (4, 4), (5, 2), (5, 3), (6, 2), (6, 4)]
def dp_K5_T3a : List (Fin 5 × Fin 5) := []
def ne_K5_T3a : List (Fin 7 × Fin 7) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (4, 6), (5, 6)]

end PatternMeta

section Chi4Solver

lemma inter_eq_singleton_of_mem {α : Type*} [DecidableEq α] {A B : Finset α}
    (hlin : (A ∩ B).card ≤ 1) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) :
    A ∩ B = {x} := by
  symm; apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hxA, hxB⟩)
  · rw [card_singleton]; exact hlin

lemma mem_inter_unique {α : Type*} [DecidableEq α] {A B : Finset α}
    (hlin : (A ∩ B).card ≤ 1) {x y : α}
    (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∈ A) (hyB : y ∈ B) : y = x := by
  have heq := inter_eq_singleton_of_mem hlin hxA hxB
  exact mem_singleton.mp (heq ▸ mem_inter.mpr ⟨hyA, hyB⟩)

lemma exists_one_avoid {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) (a b : α) : ∃ x ∈ A, x ≠ a ∧ x ≠ b := by
  have hlt : ({a, b} : Finset α).card ≤ 2 := card_le_two
  have hpos : 0 < (A \ {a, b}).card := by
    have := card_sdiff_add_card_inter A ({a, b} : Finset α)
    have : (A ∩ {a, b}).card ≤ ({a, b} : Finset α).card := card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨hxA, hxn⟩ := mem_sdiff.mp hx
  simp only [mem_insert, mem_singleton, not_or] at hxn
  exact ⟨x, hxA, hxn.1, hxn.2⟩

lemma exists_two_avoid {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) (a : α) : ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ a ∧ y ≠ a := by
  have hpos : 2 ≤ (A \ {a}).card := by
    have := card_sdiff_add_card_inter A ({a} : Finset α)
    have : (A ∩ {a}).card ≤ 1 := by
      calc (A ∩ {a}).card ≤ ({a} : Finset α).card := card_le_card inter_subset_right
        _ = 1 := card_singleton a
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_of_card_ge_two hpos
  obtain ⟨hxA, hxa⟩ := mem_sdiff.mp hx
  obtain ⟨hyA, hya⟩ := mem_sdiff.mp hy
  exact ⟨x, y, hxA, hyA, hxy, mem_singleton.not.mp hxa, mem_singleton.not.mp hya⟩

lemma exists_three_in_block {α : Type*} [DecidableEq α] {A : Finset α}
    (h3 : 3 ≤ A.card) : ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨y, z, hy, hz, hyz, hyx, hzx⟩ := exists_two_avoid h3 x
  exact ⟨x, y, z, hx, hy, hz, hyx.symm, hzx.symm, hyz⟩

lemma core_from_pos_and_pairs {n C : ℕ}
    {B : Fin 5 → Finset (Fin n)}
    (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    {core : Fin C → Fin n} {mask : Fin C → Fin 5 → Bool}
    (posPairs : List (Fin C × Fin 5))
    (disjPairs : List (Fin 5 × Fin 5))
    (nePairs : List (Fin C × Fin C))
    (hdeg : (List.finRange C).all (fun a => (List.finRange 5).any (fun i => mask a i)) = true)
    (hpos_cov : (List.finRange C).all (fun a => (List.finRange 5).all (fun i =>
      !(mask a i) || posPairs.any (fun p => p.1 == a && p.2 == i))) = true)
    (hdisj_cov : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
      !(i.1 < j.1) || (List.finRange C).any (fun a => mask a i && mask a j) ||
      disjPairs.any (fun p => p.1 == i && p.2 == j))) = true)
    (hne_cov : (List.finRange C).all (fun a => (List.finRange C).all (fun b =>
      !(a.1 < b.1 && (List.finRange 5).any (fun i => mask a i && mask b i)) ||
      nePairs.any (fun p => p.1 == a && p.2 == b))) = true)
    (hpos_ok : ∀ p ∈ posPairs, core p.1 ∈ B p.2)
    (hdisj_ok : ∀ p ∈ disjPairs, Disjoint (B p.1) (B p.2))
    (hne_ok : ∀ p ∈ nePairs, core p.1 ≠ core p.2) :
    (Function.Injective core) ∧
    (∀ a : Fin C, ∀ i : Fin 5, mask a i = true ↔ core a ∈ B i) ∧
    (∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core) := by
  have hpos : ∀ a : Fin C, ∀ i : Fin 5, mask a i = true → core a ∈ B i := by
    intro a i hai
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpos_cov a (List.mem_finRange a)) i (List.mem_finRange i)
    simp only [hai, Bool.not_true, Bool.false_or] at h1
    obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
    have : p = (a, i) := Prod.ext hpeq.1 hpeq.2
    subst this; exact hpos_ok _ hp
  have hdisj : ∀ i j : Fin 5, i ≠ j → (∀ a : Fin C, ¬ (mask a i = true ∧ mask a j = true)) → Disjoint (B i) (B j) := by
    intro i j hij hno
    have aux : ∀ u v : Fin 5, u.1 < v.1 → (∀ a : Fin C, ¬ (mask a u = true ∧ mask a v = true)) → Disjoint (B u) (B v) := by
      intro u v huv hnouv
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdisj_cov u (List.mem_finRange u)) v (List.mem_finRange v)
      simp only [huv, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h2
      · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h1
        simp only [Bool.and_eq_true] at ha
        exact (hnouv a ha).elim
      · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h2
        simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
        have : p = (u, v) := Prod.ext hpeq.1 hpeq.2
        subst this; exact hdisj_ok _ hp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact aux i j hlt hno
    · exact (aux j i hgt (fun a ⟨h1, h2⟩ => hno a ⟨h2, h1⟩)).symm
  have hpair_ne : ∀ i : Fin 5, ∀ a b : Fin C, a ≠ b → mask a i = true → mask b i = true → core a ≠ core b := by
    intro i a b hab hai hbi
    have aux : ∀ u v : Fin C, u.1 < v.1 → mask u i = true → mask v i = true → core u ≠ core v := by
      intro u v huv hui hvi
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hne_cov u (List.mem_finRange u)) v (List.mem_finRange v)
      have hany : (List.finRange 5).any (fun k => mask u k && mask v k) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hui, hvi]⟩
      simp only [huv, decide_true, hany, Bool.and_self, Bool.not_true, Bool.false_or] at h1
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
      have : p = (u, v) := Prod.ext hpeq.1 hpeq.2
      subst this; exact hne_ok _ hp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact aux a b hlt hai hbi
    · exact (aux b a hgt hbi hai).symm
  have hdeg' : ∀ a : Fin C, ∃ i : Fin 5, mask a i = true := fun a => by
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg a (List.mem_finRange a))
    exact ⟨i, hi⟩
  have hCoreMem : ∀ a : Fin C, ∀ i : Fin 5, mask a i = true ↔ core a ∈ B i := by
    intro a i
    refine ⟨hpos a i, fun hai => ?_⟩
    cases hmi : mask a i
    · exfalso
      obtain ⟨j, haj⟩ := hdeg' a
      have hji : j ≠ i := fun h => by subst h; rw [hmi] at haj; cases haj
      by_cases hex : ∃ b : Fin C, mask b i = true ∧ mask b j = true
      · obtain ⟨b, hbi, hbj⟩ := hex
        have hba : b ≠ a := fun h => by subst h; rw [hmi] at hbi; cases hbi
        have hne := hpair_ne j a b hba.symm haj hbj
        exact hne (mem_inter_unique (hBlin i j hji.symm) (hpos b i hbi) (hpos b j hbj) hai (hpos a j haj))
      · push_neg at hex
        exact disjoint_left.mp (hdisj i j hji.symm (fun b ⟨h1, h2⟩ => hex b h1 h2)) hai (hpos a j haj)
    · rfl
  have hCoreInj : Function.Injective core := by
    intro a b hab
    by_contra hne
    obtain ⟨i, hai⟩ := hdeg' a
    have hbi : mask b i = true := (hCoreMem b i).mpr (hab ▸ hpos a i hai)
    exact hpair_ne i a b hne hai hbi hab
  have hInterInCore : ∀ i j : Fin 5, i ≠ j → B i ∩ B j ⊆ univ.image core := by
    intro i j hij x hx
    by_cases hex : ∃ a : Fin C, mask a i = true ∧ mask a j = true
    · obtain ⟨a, hai, haj⟩ := hex
      obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
      have heq := mem_inter_unique (hBlin i j hij) (hpos a i hai) (hpos a j haj) hxi hxj
      exact heq ▸ mem_image_of_mem core (mem_univ a)
    · push_neg at hex
      exact (disjoint_left.mp (hdisj i j hij (fun a ⟨h1, h2⟩ => hex a h1 h2)) (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim
  exact ⟨hCoreInj, hCoreMem, hInterInCore⟩

private lemma perm_m4_234 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (e : Equiv.Perm (Fin 5))
    (he0 : e 0 = 0) (he1 : e 1 = 1)
    (hres : ∃ F : MatchFamily ((univ : Finset (Fin 5)).image (B ∘ e)) ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image (B ∘ e)).filter (fun X => v ∈ X), (X.card - 1)) + cov F v) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨F, hF⟩ := hres
  have hH : (univ : Finset (Fin 5)).image (B ∘ e) = (univ : Finset (Fin 5)).image B := by
    ext X; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  let σ (c : Fin 4) : Fin 4 :=
    if h : c.1 = 0 then 0 else ⟨(e.symm ⟨c.1 + 1, by omega⟩).1 - 1, by omega⟩
  have hge2 : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → e.symm k = 2 ∨ e.symm k = 3 ∨ e.symm k = 4 := by
    intro k hk0 hk1
    have hne0 : e.symm k ≠ 0 := fun h => hk0 (by have := congrArg e h; rwa [Equiv.apply_symm_apply, he0] at this)
    have hne1 : e.symm k ≠ 1 := fun h => hk1 (by have := congrArg e h; rwa [Equiv.apply_symm_apply, he1] at this)
    have hlt := (e.symm k).2
    have h0' : (e.symm k).1 ≠ 0 := fun h => hne0 (Fin.ext h)
    have h1' : (e.symm k).1 ≠ 1 := fun h => hne1 (Fin.ext h)
    have : (e.symm k).1 = 2 ∨ (e.symm k).1 = 3 ∨ (e.symm k).1 = 4 := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hσ_spec : ∀ c : Fin 4,
      (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ c) =
      (![B 0 ∪ B 1, B 2, B 3, B 4] : Fin 4 → Finset (Fin n)) c := by
    intro c
    fin_cases c
    · simp [σ, he0, he1]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 1) = B 2
      rcases hge2 2 (by decide) (by decide) with h | h | h
      · have hσ1 : σ 1 = 1 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ1 : σ 1 = 2 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ1 : σ 1 = 3 := by ext; simp [σ, h]
        rw [hσ1]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 2) = B 3
      rcases hge2 3 (by decide) (by decide) with h | h | h
      · have hσ2 : σ 2 = 1 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ2 : σ 2 = 2 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ2 : σ 2 = 3 := by ext; simp [σ, h]
        rw [hσ2]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
    · change (![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)] : Fin 4 → Finset (Fin n)) (σ 3) = B 4
      rcases hge2 4 (by decide) (by decide) with h | h | h
      · have hσ3 : σ 3 = 1 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ3 : σ 3 = 2 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
      · have hσ3 : σ 3 = 3 := by ext; simp [σ, h]
        rw [hσ3]; dsimp; conv_lhs => rw [← h, Equiv.apply_symm_apply]
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have hgt : ∀ c : Fin 4, c.1 ≠ 0 → 2 ≤ (e.symm ⟨c.1 + 1, by omega⟩).1 := fun c hc => by
      rcases hge2 ⟨c.1 + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) with h | h | h <;> simp [h]
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso; dsimp only [σ] at hab; rw [dif_pos ha, dif_neg hb] at hab
      have := congrArg Fin.val hab; dsimp at this; have := hgt b hb; omega
    · exfalso; dsimp only [σ] at hab; rw [dif_neg ha, dif_pos hb] at hab
      have := congrArg Fin.val hab; dsimp at this; have := hgt a ha; omega
    · dsimp only [σ] at hab; rw [dif_neg ha, dif_neg hb] at hab
      have hval := congrArg Fin.val hab; dsimp at hval
      have hga := hgt a ha; have hgb := hgt b hb
      have heq : e.symm ⟨a.1 + 1, by omega⟩ = e.symm ⟨b.1 + 1, by omega⟩ := Fin.ext (by omega)
      have h2 := e.symm.injective heq
      have h3 := congrArg Fin.val h2; dsimp at h3; exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let F' : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4] :=
    { M := fun c => F.M (σ c)
      card_two := fun c x hx => F.card_two (σ c) x hx
      not_sub := fun c x hx E hE => F.not_sub (σ c) x hx E (hH.symm ▸ hE)
      avoids := fun c x hx => by rw [← hσ_spec c]; exact F.avoids (σ c) x hx
      is_match := fun c x hx y hy hne => F.is_match (σ c) x hx y hy hne
      edge_disj := fun c₁ c₂ hne => F.edge_disj (σ c₁) (σ c₂) (hσ_inj.ne hne) }
  refine ⟨F', fun v => ?_⟩
  have hcov : cov F' v = cov F v := by
    unfold cov
    refine card_bij (fun c _ => σ c) (fun c hc => ?_) (fun c₁ _ c₂ _ h => hσ_inj h) (fun c hc => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc
    · obtain ⟨c', rfl⟩ := hσ_surj c
      refine ⟨c', ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc
  rw [hcov, ← hH]
  exact hF v

private lemma exists_perm_234_sort (p : Fin 5 → Bool) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = 0 ∧ e 1 = 1 ∧
      (p (e 2) = false → p (e 3) = false ∧ p (e 4) = false) ∧
      (p (e 3) = false → p (e 4) = false) := by
  have hs23_2 : Equiv.swap (2 : Fin 5) 3 2 = 3 := by decide
  have hs23_3 : Equiv.swap (2 : Fin 5) 3 3 = 2 := by decide
  have hs23_4 : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
  have hs24_2 : Equiv.swap (2 : Fin 5) 4 2 = 4 := by decide
  have hs24_3 : Equiv.swap (2 : Fin 5) 4 3 = 3 := by decide
  have hs24_4 : Equiv.swap (2 : Fin 5) 4 4 = 2 := by decide
  have hs34_2 : Equiv.swap (3 : Fin 5) 4 2 = 2 := by decide
  have hs34_3 : Equiv.swap (3 : Fin 5) 4 3 = 4 := by decide
  have hs34_4 : Equiv.swap (3 : Fin 5) 4 4 = 3 := by decide
  have hc_2 : ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.swap 3 4)) 2 = 4 := by decide
  have hc_3 : ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.swap 3 4)) 3 = 2 := by decide
  have hc_4 : ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.swap 3 4)) 4 = 3 := by decide
  have hc2_2 : ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.swap 3 4)) 2 = 3 := by decide
  have hc2_3 : ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.swap 3 4)) 3 = 4 := by decide
  have hc2_4 : ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.swap 3 4)) 4 = 2 := by decide
  cases h2 : p 2 <;> cases h3 : p 3 <;> cases h4 : p 4
  · exact ⟨Equiv.refl _, rfl, rfl, fun _ => ⟨h3, h4⟩, fun _ => h4⟩
  · exact ⟨Equiv.swap 2 4, by decide, by decide, by simp [hs24_2, hs24_3, hs24_4, h2, h3, h4], by simp [hs24_3, hs24_4, h2, h3, h4]⟩
  · exact ⟨Equiv.swap 2 3, by decide, by decide, by simp [hs23_2, hs23_3, hs23_4, h2, h3, h4], by simp [hs23_3, hs23_4, h2, h3, h4]⟩
  · exact ⟨(Equiv.swap 2 4).trans (Equiv.swap 3 4), by decide, by decide, by simp [hc2_2, hc2_3, hc2_4, h2, h3, h4], by simp [hc2_3, hc2_4, h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩
  · exact ⟨Equiv.swap 3 4, by decide, by decide, by simp [hs34_2, hs34_3, hs34_4, h2, h3, h4], by simp [hs34_3, hs34_4, h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩
  · exact ⟨Equiv.refl _, rfl, rfl, by simp [h2, h3, h4], by simp [h2, h3, h4]⟩

-- Group 0: K23e_subB
lemma solve_K23e_subB {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h02 : Disjoint (B 0) (B 2)) (h12 : Disjoint (B 1) (B 2))
    (v0 : Fin n) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4)
    (h03 : (B 0 ∩ B 3).Nonempty) (h04 : (B 0 ∩ B 4).Nonempty)
    (h13 : (B 1 ∩ B 3).Nonempty) (h14 : (B 1 ∩ B 4).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p1, hp1⟩ := h03; obtain ⟨hp1_0, hp1_3⟩ := mem_inter.mp hp1
  obtain ⟨p2, hp2⟩ := h04; obtain ⟨hp2_0, hp2_4⟩ := mem_inter.mp hp2
  obtain ⟨p3, hp3⟩ := h13; obtain ⟨hp3_1, hp3_3⟩ := mem_inter.mp hp3
  obtain ⟨p4, hp4⟩ := h14; obtain ⟨hp4_1, hp4_4⟩ := mem_inter.mp hp4
  obtain ⟨q5, hq5, hq5_1, hq5_2⟩ := exists_one_avoid (hB3 0) p1 p2
  obtain ⟨q6, hq6, hq6_3, hq6_4⟩ := exists_one_avoid (hB3 1) p3 p4
  obtain ⟨q7, q8, hq7, hq8, hq78, hq7_0, hq8_0⟩ := exists_two_avoid (hB3 2) v0
  have hv0_not0 : v0 ∉ B 0 := disjoint_right.mp h02 hv0_2
  have hv0_not1 : v0 ∉ B 1 := disjoint_right.mp h12 hv0_2
  have hp1_nv0 : p1 ≠ v0 := fun h => hv0_not0 (h ▸ hp1_0)
  have hp2_nv0 : p2 ≠ v0 := fun h => hv0_not0 (h ▸ hp2_0)
  have hp3_nv0 : p3 ≠ v0 := fun h => hv0_not1 (h ▸ hp3_1)
  have hp4_nv0 : p4 ≠ v0 := fun h => hv0_not1 (h ▸ hp4_1)
  have hp12 : p1 ≠ p2 := fun h => hp1_nv0 (mem_inter_unique (hBlin 3 4 (by decide)) hv0_3 hv0_4 hp1_3 (h ▸ hp2_4))
  have hp34 : p3 ≠ p4 := fun h => hp3_nv0 (mem_inter_unique (hBlin 3 4 (by decide)) hv0_3 hv0_4 hp3_3 (h ▸ hp4_4))
  have hp13 : p1 ≠ p3 := fun h => disjoint_left.mp h01 hp1_0 (h ▸ hp3_1)
  have hp24 : p2 ≠ p4 := fun h => disjoint_left.mp h01 hp2_0 (h ▸ hp4_1)
  let core : Fin 9 → Fin n := ![v0, p1, p2, p3, p4, q5, q6, q7, q8]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K23e_subB)
    pos_K23e_subB dp_K23e_subB ne_K23e_subB (by decide) (by decide) (by decide) (by decide)
    (by simp [pos_K23e_subB, core]; repeat' (first | constructor | assumption))
    (by simp [dp_K23e_subB]; repeat' (first | constructor | assumption))
    (by simp [ne_K23e_subB, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
  exact solve_m4_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_K23e_subB hM hIC
    caseBU_K23e_subB tab_K23e_subB chk_K23e_subB

-- Group 1: O4
private lemma solve_chi4_O4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (fun i => decide (B 0 ∩ B i).Nonempty)
  refine perm_m4_234 B e he0 he1 ?_
  let B' := B ∘ e
  have hB'inj : Function.Injective B' := hBinj.comp e.injective
  have hB'3 : ∀ i, 3 ≤ (B' i).card := fun i => hB3 (e i)
  have hB'lin : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := fun i j hij => hBlin (e i) (e j) (e.injective.ne hij)
  have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
  have hv0' : ∀ i : Fin 5, i ≠ 0 → v0 ∈ B' i := fun i hi => by
    have hne : e i ≠ 0 := fun h => hi (e.injective (h.trans he0.symm))
    change v0 ∈ B (e i)
    match h : e i with
    | ⟨0, _⟩ => exact (hne h).elim
    | ⟨1, _⟩ => exact hv0_1
    | ⟨2, _⟩ => exact hv0_2
    | ⟨3, _⟩ => exact hv0_3
    | ⟨4, _⟩ => exact hv0_4
  have hv0_1' := hv0' 1 (by decide); have hv0_2' := hv0' 2 (by decide)
  have hv0_3' := hv0' 3 (by decide); have hv0_4' := hv0' 4 (by decide)
  have hv0_not0 : v0 ∉ B' 0 := disjoint_right.mp h01' hv0_1'
  obtain ⟨u1, w1, hu1, hw1, huw1, hu1v, hw1v⟩ := exists_two_avoid (hB'3 1) v0
  have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := fun i hf => by
    simp only [decide_eq_false_iff_not, not_nonempty_iff_eq_empty] at hf
    exact disjoint_iff_inter_eq_empty.mpr (by simpa [B', he0] using hf)
  have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := fun i ht => by
    simpa [B', he0] using of_decide_eq_true ht
  cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
  · have ⟨h3, h4⟩ := hs2 h2
    have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
    obtain ⟨u2, w2, hu2, hw2, huw2, hu2v, hw2v⟩ := exists_two_avoid (hB'3 2) v0
    obtain ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB'3 3) v0
    obtain ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
    obtain ⟨q9, q10, q11, hq9, hq10, hq11, h910, h911, h1011⟩ := exists_three_in_block (hB'3 0)
    let core : Fin 12 → Fin n := ![v0, u1, w1, u2, w2, u3, w3, u4, w4, q9, q10, q11]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O4_t0)
      pos_O4_t0 dp_O4_t0 ne_O4_t0 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O4_t0, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O4_t0]; repeat' (first | constructor | assumption))
      (by simp [ne_O4_t0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 12) B' hB'inj hB'3 core hI mask_O4_t0 hM hIC caseBU_O4_t0 tab_O4_t0 chk_O4_t0
  · obtain ⟨p3, hp3⟩ := hne_of_t 2 h2; obtain ⟨hp3_0, hp3_2⟩ := mem_inter.mp hp3
    have hp3v : p3 ≠ v0 := fun h => hv0_not0 (h ▸ hp3_0)
    obtain ⟨u2, hu2, hu2v, hu2p⟩ := exists_one_avoid (hB'3 2) v0 p3
    cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
    · have h4 := hs3 h3
      have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
      obtain ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB'3 3) v0
      obtain ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
      obtain ⟨q9, q10, hq9, hq10, h910, hq9p, hq10p⟩ := exists_two_avoid (hB'3 0) p3
      let core : Fin 11 → Fin n := ![v0, u1, w1, p3, u2, u3, w3, u4, w4, q9, q10]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O4_t1)
        pos_O4_t1 dp_O4_t1 ne_O4_t1 (by decide) (by decide) (by decide) (by decide)
        (by simp [pos_O4_t1, core]; repeat' (first | constructor | assumption))
        (by simp [dp_O4_t1]; repeat' (first | constructor | assumption))
        (by simp [ne_O4_t1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 11) B' hB'inj hB'3 core hI mask_O4_t1 hM hIC caseBU_O4_t1 tab_O4_t1 chk_O4_t1
    · obtain ⟨p5, hp5⟩ := hne_of_t 3 h3; obtain ⟨hp5_0, hp5_3⟩ := mem_inter.mp hp5
      have hp5v : p5 ≠ v0 := fun h => hv0_not0 (h ▸ hp5_0)
      have hp35 : p3 ≠ p5 := fun h => hp3v (mem_inter_unique (hB'lin 2 3 (by decide)) hv0_2' hv0_3' hp3_2 (h ▸ hp5_3))
      obtain ⟨u3, hu3, hu3v, hu3p⟩ := exists_one_avoid (hB'3 3) v0 p5
      cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
      · have hd04 := hdisj_of_f 4 h4
        obtain ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB'3 4) v0
        obtain ⟨q9, hq9, hq9_3, hq9_5⟩ := exists_one_avoid (hB'3 0) p3 p5
        let core : Fin 10 → Fin n := ![v0, u1, w1, p3, u2, p5, u3, u4, w4, q9]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O4_t2)
          pos_O4_t2 dp_O4_t2 ne_O4_t2 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O4_t2, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O4_t2]; repeat' (first | constructor | assumption))
          (by simp [ne_O4_t2, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 10) B' hB'inj hB'3 core hI mask_O4_t2 hM hIC caseBU_O4_t2 tab_O4_t2 chk_O4_t2
      · obtain ⟨p7, hp7⟩ := hne_of_t 4 h4; obtain ⟨hp7_0, hp7_4⟩ := mem_inter.mp hp7
        have hp7v : p7 ≠ v0 := fun h => hv0_not0 (h ▸ hp7_0)
        have hp37 : p3 ≠ p7 := fun h => hp3v (mem_inter_unique (hB'lin 2 4 (by decide)) hv0_2' hv0_4' hp3_2 (h ▸ hp7_4))
        have hp57 : p5 ≠ p7 := fun h => hp5v (mem_inter_unique (hB'lin 3 4 (by decide)) hv0_3' hv0_4' hp5_3 (h ▸ hp7_4))
        obtain ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB'3 4) v0 p7
        let core : Fin 9 → Fin n := ![v0, u1, w1, p3, u2, p5, u3, p7, u4]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O4_t3)
          pos_O4_t3 dp_O4_t3 ne_O4_t3 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O4_t3, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O4_t3]; repeat' (first | constructor | assumption))
          (by simp [ne_O4_t3, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O4_t3 hM hIC caseBU_O4_t3 tab_O4_t3 chk_O4_t3

-- Group 2: O3_tr
private lemma solve_chi4_O3tr {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∉ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∈ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  by_cases hv0_0 : v0 ∈ B 0
  · obtain ⟨p1, hp1⟩ := hK4 1 2 (by decide) (by decide) (by decide); obtain ⟨hp1_1, hp1_2⟩ := mem_inter.mp hp1
    obtain ⟨p2, hp2⟩ := hK4 1 3 (by decide) (by decide) (by decide); obtain ⟨hp2_1, hp2_3⟩ := mem_inter.mp hp2
    obtain ⟨p3, hp3⟩ := hK4 1 4 (by decide) (by decide) (by decide); obtain ⟨hp3_1, hp3_4⟩ := mem_inter.mp hp3
    have hp1v : p1 ≠ v0 := fun h => hv0_1 (h ▸ hp1_1)
    have hp2v : p2 ≠ v0 := fun h => hv0_1 (h ▸ hp2_1)
    have hp3v : p3 ≠ v0 := fun h => hv0_1 (h ▸ hp3_1)
    have hp12 : p1 ≠ p2 := fun h => hp1v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hp1_2 (h ▸ hp2_3))
    have hp13 : p1 ≠ p3 := fun h => hp1v (mem_inter_unique (hBlin 2 4 (by decide)) hv0_2 hv0_4 hp1_2 (h ▸ hp3_4))
    have hp23 : p2 ≠ p3 := fun h => hp2v (mem_inter_unique (hBlin 3 4 (by decide)) hv0_3 hv0_4 hp2_3 (h ▸ hp3_4))
    obtain ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB3 2) v0 p1
    obtain ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB3 3) v0 p2
    obtain ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB3 4) v0 p3
    obtain ⟨q7, q8, hq7, hq8, h78, hq7v, hq8v⟩ := exists_two_avoid (hB3 0) v0
    let core : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3tr_v0)
      pos_O3tr_v0 dp_O3tr_v0 ne_O3tr_v0 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O3tr_v0, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O3tr_v0]; repeat' (first | constructor | assumption))
      (by simp [ne_O3tr_v0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_O3tr_v0 hM hIC caseBU_O3tr_v0 tab_O3tr_v0 chk_O3tr_v0
  · obtain ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (fun i => decide (B 0 ∩ B i).Nonempty)
    refine perm_m4_234 B e he0 he1 ?_
    let B' := B ∘ e
    have hB'inj : Function.Injective B' := hBinj.comp e.injective
    have hB'3 : ∀ i, 3 ≤ (B' i).card := fun i => hB3 (e i)
    have hB'lin : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := fun i j hij => hBlin (e i) (e j) (e.injective.ne hij)
    have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
    have hK4' : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B' i ∩ B' j).Nonempty := fun i j hi hj hij =>
      hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm))) (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij)
    have hv0_0' : v0 ∉ B' 0 := by simpa [B', he0] using hv0_0
    have hv0_1' : v0 ∉ B' 1 := by simpa [B', he1] using hv0_1
    have hv0' : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → v0 ∈ B' i := fun i h0 h1 => by
      have he0' : e i ≠ 0 := fun h => h0 (e.injective (h.trans he0.symm))
      have he1' : e i ≠ 1 := fun h => h1 (e.injective (h.trans he1.symm))
      change v0 ∈ B (e i)
      match h : e i with
      | ⟨0, _⟩ => exact (he0' h).elim
      | ⟨1, _⟩ => exact (he1' h).elim
      | ⟨2, _⟩ => exact hv0_2
      | ⟨3, _⟩ => exact hv0_3
      | ⟨4, _⟩ => exact hv0_4
    have hv0_2' := hv0' 2 (by decide) (by decide); have hv0_3' := hv0' 3 (by decide) (by decide)
    have hv0_4' := hv0' 4 (by decide) (by decide)
    obtain ⟨p1, hp1⟩ := hK4' 1 2 (by decide) (by decide) (by decide); obtain ⟨hp1_1, hp1_2⟩ := mem_inter.mp hp1
    obtain ⟨p2, hp2⟩ := hK4' 1 3 (by decide) (by decide) (by decide); obtain ⟨hp2_1, hp2_3⟩ := mem_inter.mp hp2
    obtain ⟨p3, hp3⟩ := hK4' 1 4 (by decide) (by decide) (by decide); obtain ⟨hp3_1, hp3_4⟩ := mem_inter.mp hp3
    have hp1v : p1 ≠ v0 := fun h => hv0_1' (h ▸ hp1_1)
    have hp2v : p2 ≠ v0 := fun h => hv0_1' (h ▸ hp2_1)
    have hp3v : p3 ≠ v0 := fun h => hv0_1' (h ▸ hp3_1)
    have hp12 : p1 ≠ p2 := fun h => hp1v (mem_inter_unique (hB'lin 2 3 (by decide)) hv0_2' hv0_3' hp1_2 (h ▸ hp2_3))
    have hp13 : p1 ≠ p3 := fun h => hp1v (mem_inter_unique (hB'lin 2 4 (by decide)) hv0_2' hv0_4' hp1_2 (h ▸ hp3_4))
    have hp23 : p2 ≠ p3 := fun h => hp2v (mem_inter_unique (hB'lin 3 4 (by decide)) hv0_3' hv0_4' hp2_3 (h ▸ hp3_4))
    have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := fun i hf => by
      simp only [decide_eq_false_iff_not, not_nonempty_iff_eq_empty] at hf
      exact disjoint_iff_inter_eq_empty.mpr (by simpa [B', he0] using hf)
    have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := fun i ht => by
      simpa [B', he0] using of_decide_eq_true ht
    cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
    · have ⟨h3, h4⟩ := hs2 h2
      have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
      obtain ⟨u4, hu4, hu4v, hu4p⟩ := exists_one_avoid (hB'3 2) v0 p1
      obtain ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB'3 3) v0 p2
      obtain ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
      obtain ⟨q7, q8, q9, hq7, hq8, hq9, h78, h79, h89⟩ := exists_three_in_block (hB'3 0)
      let core : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O3tr_t0)
        pos_O3tr_t0 dp_O3tr_t0 ne_O3tr_t0 (by decide) (by decide) (by decide) (by decide)
        (by simp [pos_O3tr_t0, core]; repeat' (first | constructor | assumption))
        (by simp [dp_O3tr_t0]; repeat' (first | constructor | assumption))
        (by simp [ne_O3tr_t0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B' hB'inj hB'3 core hI mask_O3tr_t0 hM hIC caseBU_O3tr_t0 tab_O3tr_t0 chk_O3tr_t0
    · obtain ⟨u4, hu4⟩ := hne_of_t 2 h2; obtain ⟨hu4_0, hu4_2⟩ := mem_inter.mp hu4
      have hu4v : u4 ≠ v0 := fun h => hv0_0' (h ▸ hu4_0)
      have hu4p1 : u4 ≠ p1 := fun h => disjoint_left.mp h01' hu4_0 (h ▸ hp1_1)
      cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
      · have h4 := hs3 h3; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
        obtain ⟨u5, hu5, hu5v, hu5p⟩ := exists_one_avoid (hB'3 3) v0 p2
        obtain ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
        obtain ⟨q7, q8, hq7, hq8, h78, hq7u, hq8u⟩ := exists_two_avoid (hB'3 0) u4
        let core : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O3tr_t1)
          pos_O3tr_t1 dp_O3tr_t1 ne_O3tr_t1 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O3tr_t1, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O3tr_t1]; repeat' (first | constructor | assumption))
          (by simp [ne_O3tr_t1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O3tr_t1 hM hIC caseBU_O3tr_t1 tab_O3tr_t1 chk_O3tr_t1
      · obtain ⟨u5, hu5⟩ := hne_of_t 3 h3; obtain ⟨hu5_0, hu5_3⟩ := mem_inter.mp hu5
        have hu5v : u5 ≠ v0 := fun h => hv0_0' (h ▸ hu5_0)
        have hu5p2 : u5 ≠ p2 := fun h => disjoint_left.mp h01' hu5_0 (h ▸ hp2_1)
        have hu45 : u4 ≠ u5 := fun h => hu4v (mem_inter_unique (hB'lin 2 3 (by decide)) hv0_2' hv0_3' hu4_2 (h ▸ hu5_3))
        cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
        · have hd04 := hdisj_of_f 4 h4
          obtain ⟨u6, hu6, hu6v, hu6p⟩ := exists_one_avoid (hB'3 4) v0 p3
          obtain ⟨q7, hq7, hq7_4, hq7_5⟩ := exists_one_avoid (hB'3 0) u4 u5
          let core : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O3tr_t2)
            pos_O3tr_t2 dp_O3tr_t2 ne_O3tr_t2 (by decide) (by decide) (by decide) (by decide)
            (by simp [pos_O3tr_t2, core]; repeat' (first | constructor | assumption))
            (by simp [dp_O3tr_t2]; repeat' (first | constructor | assumption))
            (by simp [ne_O3tr_t2, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 8) B' hB'inj hB'3 core hI mask_O3tr_t2 hM hIC caseBU_O3tr_t2 tab_O3tr_t2 chk_O3tr_t2
        · obtain ⟨u6, hu6⟩ := hne_of_t 4 h4; obtain ⟨hu6_0, hu6_4⟩ := mem_inter.mp hu6
          have hu6v : u6 ≠ v0 := fun h => hv0_0' (h ▸ hu6_0)
          have hu6p3 : u6 ≠ p3 := fun h => disjoint_left.mp h01' hu6_0 (h ▸ hp3_1)
          have hu46 : u4 ≠ u6 := fun h => hu4v (mem_inter_unique (hB'lin 2 4 (by decide)) hv0_2' hv0_4' hu4_2 (h ▸ hu6_4))
          have hu56 : u5 ≠ u6 := fun h => hu5v (mem_inter_unique (hB'lin 3 4 (by decide)) hv0_3' hv0_4' hu5_3 (h ▸ hu6_4))
          let core : Fin 7 → Fin n := ![v0, p1, p2, p3, u4, u5, u6]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O3tr_t3)
            pos_O3tr_t3 dp_O3tr_t3 ne_O3tr_t3 (by decide) (by decide) (by decide) (by decide)
            (by simp [pos_O3tr_t3, core]; repeat' (first | constructor | assumption))
            (by simp [dp_O3tr_t3]; repeat' (first | constructor | assumption))
            (by simp [ne_O3tr_t3, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 7) B' hB'inj hB'3 core hI mask_O3tr_t3 hM hIC caseBU_O3tr_t3 tab_O3tr_t3 chk_O3tr_t3

-- Group 3: O3_in
private lemma solve_chi4_O3in_p2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4)
    (p2 : Fin n) (hp2_0 : p2 ∈ B 0) (hp2_2 : p2 ∈ B 2) (hp2_4 : p2 ∈ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p1, hp1⟩ := hK4 1 4 (by decide) (by decide) (by decide); obtain ⟨hp1_1, hp1_4⟩ := mem_inter.mp hp1
  obtain ⟨p3, hp3⟩ := hK4 3 4 (by decide) (by decide) (by decide); obtain ⟨hp3_3, hp3_4⟩ := mem_inter.mp hp3
  have hv0_not0 : v0 ∉ B 0 := disjoint_right.mp h01 hv0_1
  have hp1v : p1 ≠ v0 := fun h => hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := fun h => hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := fun h => hv0_4 (h ▸ hp3_4)
  have hp12 : p1 ≠ p2 := fun h => hp1v (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp1_1 (h ▸ hp2_2))
  have hp13 : p1 ≠ p3 := fun h => hp1v (mem_inter_unique (hBlin 1 3 (by decide)) hv0_1 hv0_3 hp1_1 (h ▸ hp3_3))
  have hp23 : p2 ≠ p3 := fun h => hp2v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hp2_2 (h ▸ hp3_3))
  obtain ⟨u4, hu4, hu4v, hu4p1⟩ := exists_one_avoid (hB3 1) v0 p1
  obtain ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
  by_cases h03 : (B 0 ∩ B 3).Nonempty
  · obtain ⟨u6, hu6⟩ := h03; obtain ⟨hu6_0, hu6_3⟩ := mem_inter.mp hu6
    have hu6v : u6 ≠ v0 := fun h => hv0_not0 (h ▸ hu6_0)
    have hu6p2 : u6 ≠ p2 := fun h => hu6v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 (h ▸ hp2_2) hu6_3)
    have hu6p3 : u6 ≠ p3 := fun h => hu6p2 (mem_inter_unique (hBlin 0 4 (by decide)) hp2_0 hp2_4 hu6_0 (h ▸ hp3_4))
    obtain ⟨q7, hq7, hq7_2, hq7_6⟩ := exists_one_avoid (hB3 0) p2 u6
    let core : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_p2_1)
      pos_O3in_p2_1 dp_O3in_p2_1 ne_O3in_p2_1 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O3in_p2_1, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O3in_p2_1]; repeat' (first | constructor | assumption))
      (by simp [ne_O3in_p2_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_O3in_p2_1 hM hIC caseBU_O3in_p2_1 tab_O3in_p2_1 chk_O3in_p2_1
  · have hd03 : Disjoint (B 0) (B 3) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h03)
    obtain ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
    obtain ⟨q7, q8, hq7, hq8, h78, hq7p, hq8p⟩ := exists_two_avoid (hB3 0) p2
    let core : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_p2_0)
      pos_O3in_p2_0 dp_O3in_p2_0 ne_O3in_p2_0 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O3in_p2_0, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O3in_p2_0]; repeat' (first | constructor | assumption))
      (by simp [ne_O3in_p2_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_O3in_p2_0 hM hIC caseBU_O3in_p2_0 tab_O3in_p2_0 chk_O3in_p2_0

private lemma solve_chi4_O3in_plain {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4)
    (p1 p2 p3 : Fin n) (hp1_1 : p1 ∈ B 1) (hp1_4 : p1 ∈ B 4)
    (hp2_2 : p2 ∈ B 2) (hp2_4 : p2 ∈ B 4) (hp2_not0 : p2 ∉ B 0)
    (hp3_3 : p3 ∈ B 3) (hp3_4 : p3 ∈ B 4) (hp3_not0 : p3 ∉ B 0)
    (h23ord : (B 0 ∩ B 2).Nonempty ∨ ¬ (B 0 ∩ B 3).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  have hv0_not0 : v0 ∉ B 0 := disjoint_right.mp h01 hv0_1
  have hp1_not0 : p1 ∉ B 0 := disjoint_right.mp h01 hp1_1
  have hp1v : p1 ≠ v0 := fun h => hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := fun h => hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := fun h => hv0_4 (h ▸ hp3_4)
  have hp12 : p1 ≠ p2 := fun h => hp1v (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp1_1 (h ▸ hp2_2))
  have hp13 : p1 ≠ p3 := fun h => hp1v (mem_inter_unique (hBlin 1 3 (by decide)) hv0_1 hv0_3 hp1_1 (h ▸ hp3_3))
  have hp23 : p2 ≠ p3 := fun h => hp2v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hp2_2 (h ▸ hp3_3))
  obtain ⟨u4, hu4, hu4v, hu4p1⟩ := exists_one_avoid (hB3 1) v0 p1
  by_cases h04 : (B 0 ∩ B 4).Nonempty
  · obtain ⟨q7, hq7⟩ := h04; obtain ⟨hq7_0, hq7_4⟩ := mem_inter.mp hq7
    have hq7_1 : q7 ≠ p1 := fun h => hp1_not0 (h ▸ hq7_0)
    have hq7_2 : q7 ≠ p2 := fun h => hp2_not0 (h ▸ hq7_0)
    have hq7_3 : q7 ≠ p3 := fun h => hp3_not0 (h ▸ hq7_0)
    by_cases h02 : (B 0 ∩ B 2).Nonempty
    · obtain ⟨u5, hu5⟩ := h02; obtain ⟨hu5_0, hu5_2⟩ := mem_inter.mp hu5
      have hu5v : u5 ≠ v0 := fun h => hv0_not0 (h ▸ hu5_0)
      have hu5p2 : u5 ≠ p2 := fun h => hp2_not0 (h ▸ hu5_0)
      have hu5q7 : u5 ≠ q7 := fun h => hu5p2 (mem_inter_unique (hBlin 2 4 (by decide)) hp2_2 hp2_4 hu5_2 (h ▸ hq7_4))
      by_cases h03 : (B 0 ∩ B 3).Nonempty
      · obtain ⟨u6, hu6⟩ := h03; obtain ⟨hu6_0, hu6_3⟩ := mem_inter.mp hu6
        have hu6v : u6 ≠ v0 := fun h => hv0_not0 (h ▸ hu6_0)
        have hu6p3 : u6 ≠ p3 := fun h => hp3_not0 (h ▸ hu6_0)
        have hu6q7 : u6 ≠ q7 := fun h => hu6p3 (mem_inter_unique (hBlin 3 4 (by decide)) hp3_3 hp3_4 hu6_3 (h ▸ hq7_4))
        have hu56 : u5 ≠ u6 := fun h => hu5v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hu5_2 (h ▸ hu6_3))
        let core : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_2_1)
          pos_O3in_2_1 dp_O3in_2_1 ne_O3in_2_1 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O3in_2_1, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O3in_2_1]; repeat' (first | constructor | assumption))
          (by simp [ne_O3in_2_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_O3in_2_1 hM hIC caseBU_O3in_2_1 tab_O3in_2_1 chk_O3in_2_1
      · have hd03 : Disjoint (B 0) (B 3) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h03)
        obtain ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
        obtain ⟨q8, hq8, hq8_5, hq8_7⟩ := exists_one_avoid (hB3 0) u5 q7
        let core : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_1_1)
          pos_O3in_1_1 dp_O3in_1_1 ne_O3in_1_1 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O3in_1_1, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O3in_1_1]; repeat' (first | constructor | assumption))
          (by simp [ne_O3in_1_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_O3in_1_1 hM hIC caseBU_O3in_1_1 tab_O3in_1_1 chk_O3in_1_1
    · have h03 : ¬ (B 0 ∩ B 3).Nonempty := h23ord.resolve_left h02
      have hd02 : Disjoint (B 0) (B 2) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h02)
      have hd03 : Disjoint (B 0) (B 3) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h03)
      obtain ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
      obtain ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
      obtain ⟨q8, q9, hq8, hq9, h89, hq8_7, hq9_7⟩ := exists_two_avoid (hB3 0) q7
      let core : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_0_1)
        pos_O3in_0_1 dp_O3in_0_1 ne_O3in_0_1 (by decide) (by decide) (by decide) (by decide)
        (by simp [pos_O3in_0_1, core]; repeat' (first | constructor | assumption))
        (by simp [dp_O3in_0_1]; repeat' (first | constructor | assumption))
        (by simp [ne_O3in_0_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B hBinj hB3 core hI mask_O3in_0_1 hM hIC caseBU_O3in_0_1 tab_O3in_0_1 chk_O3in_0_1
  · have hd04 : Disjoint (B 0) (B 4) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h04)
    by_cases h02 : (B 0 ∩ B 2).Nonempty
    · obtain ⟨u5, hu5⟩ := h02; obtain ⟨hu5_0, hu5_2⟩ := mem_inter.mp hu5
      have hu5v : u5 ≠ v0 := fun h => hv0_not0 (h ▸ hu5_0)
      have hu5p2 : u5 ≠ p2 := fun h => hp2_not0 (h ▸ hu5_0)
      by_cases h03 : (B 0 ∩ B 3).Nonempty
      · obtain ⟨u6, hu6⟩ := h03; obtain ⟨hu6_0, hu6_3⟩ := mem_inter.mp hu6
        have hu6v : u6 ≠ v0 := fun h => hv0_not0 (h ▸ hu6_0)
        have hu6p3 : u6 ≠ p3 := fun h => hp3_not0 (h ▸ hu6_0)
        have hu56 : u5 ≠ u6 := fun h => hu5v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hu5_2 (h ▸ hu6_3))
        obtain ⟨q7, hq7, hq7_5, hq7_6⟩ := exists_one_avoid (hB3 0) u5 u6
        let core : Fin 8 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_2_0)
          pos_O3in_2_0 dp_O3in_2_0 ne_O3in_2_0 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O3in_2_0, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O3in_2_0]; repeat' (first | constructor | assumption))
          (by simp [ne_O3in_2_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_O3in_2_0 hM hIC caseBU_O3in_2_0 tab_O3in_2_0 chk_O3in_2_0
      · have hd03 : Disjoint (B 0) (B 3) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h03)
        obtain ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
        obtain ⟨q7, q8, hq7, hq8, h78, hq7_5, hq8_5⟩ := exists_two_avoid (hB3 0) u5
        let core : Fin 9 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8]
        have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_1_0)
          pos_O3in_1_0 dp_O3in_1_0 ne_O3in_1_0 (by decide) (by decide) (by decide) (by decide)
          (by simp [pos_O3in_1_0, core]; repeat' (first | constructor | assumption))
          (by simp [dp_O3in_1_0]; repeat' (first | constructor | assumption))
          (by simp [ne_O3in_1_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
        exact solve_m4_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_O3in_1_0 hM hIC caseBU_O3in_1_0 tab_O3in_1_0 chk_O3in_1_0
    · have h03 : ¬ (B 0 ∩ B 3).Nonempty := h23ord.resolve_left h02
      have hd02 : Disjoint (B 0) (B 2) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h02)
      have hd03 : Disjoint (B 0) (B 3) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h03)
      obtain ⟨u5, hu5, hu5v, hu5p2⟩ := exists_one_avoid (hB3 2) v0 p2
      obtain ⟨u6, hu6, hu6v, hu6p3⟩ := exists_one_avoid (hB3 3) v0 p3
      obtain ⟨q7, q8, q9, hq7, hq8, hq9, h78, h79, h89⟩ := exists_three_in_block (hB3 0)
      let core : Fin 10 → Fin n := ![v0, p1, p2, p3, u4, u5, u6, q7, q8, q9]
      have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O3in_0_0)
        pos_O3in_0_0 dp_O3in_0_0 ne_O3in_0_0 (by decide) (by decide) (by decide) (by decide)
        (by simp [pos_O3in_0_0, core]; repeat' (first | constructor | assumption))
        (by simp [dp_O3in_0_0]; repeat' (first | constructor | assumption))
        (by simp [ne_O3in_0_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
      exact solve_m4_pattern (by decide : 0 < 10) B hBinj hB3 core hI mask_O3in_0_0 hM hIC caseBU_O3in_0_0 tab_O3in_0_0 chk_O3in_0_0

private lemma solve_chi4_O3in {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p1, hp1⟩ := hK4 1 4 (by decide) (by decide) (by decide); obtain ⟨hp1_1, hp1_4⟩ := mem_inter.mp hp1
  obtain ⟨p2, hp2⟩ := hK4 2 4 (by decide) (by decide) (by decide); obtain ⟨hp2_2, hp2_4⟩ := mem_inter.mp hp2
  obtain ⟨p3, hp3⟩ := hK4 3 4 (by decide) (by decide) (by decide); obtain ⟨hp3_3, hp3_4⟩ := mem_inter.mp hp3
  by_cases hp2_0 : p2 ∈ B 0
  · exact solve_chi4_O3in_p2 B hBinj hB3 hBlin h01 hK4 v0 hv0_1 hv0_2 hv0_3 hv0_4 p2 hp2_0 hp2_2 hp2_4
  · by_cases hp3_0 : p3 ∈ B 0
    · let e : Equiv.Perm (Fin 5) := Equiv.swap 2 3
      have he0 : e 0 = 0 := by decide
      have he1 : e 1 = 1 := by decide
      have he2 : e 2 = 3 := by decide
      have he3 : e 3 = 2 := by decide
      have he4 : e 4 = 4 := by decide
      refine perm_m4_234 B e he0 he1 ?_
      exact solve_chi4_O3in_p2 (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
        (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
        (by dsimp; rw [he0, he1]; exact h01)
        (fun i j hi hj hij => hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm)))
          (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
        v0 (by dsimp; rw [he1]; exact hv0_1) (by dsimp; rw [he2]; exact hv0_3)
        (by dsimp; rw [he3]; exact hv0_2) (by dsimp; rw [he4]; exact hv0_4)
        p3 (by dsimp; rw [he0]; exact hp3_0) (by dsimp; rw [he2]; exact hp3_3) (by dsimp; rw [he4]; exact hp3_4)
    · by_cases h02 : (B 0 ∩ B 2).Nonempty
      · exact solve_chi4_O3in_plain B hBinj hB3 hBlin h01 v0 hv0_1 hv0_2 hv0_3 hv0_4
          p1 p2 p3 hp1_1 hp1_4 hp2_2 hp2_4 hp2_0 hp3_3 hp3_4 hp3_0 (Or.inl h02)
      · by_cases h03 : (B 0 ∩ B 3).Nonempty
        · let e : Equiv.Perm (Fin 5) := Equiv.swap 2 3
          have he0 : e 0 = 0 := by decide
          have he1 : e 1 = 1 := by decide
          have he2 : e 2 = 3 := by decide
          have he3 : e 3 = 2 := by decide
          have he4 : e 4 = 4 := by decide
          refine perm_m4_234 B e he0 he1 ?_
          exact solve_chi4_O3in_plain (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
            (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
            (by dsimp; rw [he0, he1]; exact h01)
            v0 (by dsimp; rw [he1]; exact hv0_1) (by dsimp; rw [he2]; exact hv0_3)
            (by dsimp; rw [he3]; exact hv0_2) (by dsimp; rw [he4]; exact hv0_4)
            p1 p3 p2 (by dsimp; rw [he1]; exact hp1_1) (by dsimp; rw [he4]; exact hp1_4)
            (by dsimp; rw [he2]; exact hp3_3) (by dsimp; rw [he4]; exact hp3_4) (by dsimp; rw [he0]; exact hp3_0)
            (by dsimp; rw [he3]; exact hp2_2) (by dsimp; rw [he4]; exact hp2_4) (by dsimp; rw [he0]; exact hp2_0)
            (Or.inl (by dsimp; rw [he0, he2]; exact h03))
        · exact solve_chi4_O3in_plain B hBinj hB3 hBlin h01 v0 hv0_1 hv0_2 hv0_3 hv0_4
            p1 p2 p3 hp1_1 hp1_4 hp2_2 hp2_4 hp2_0 hp3_3 hp3_4 hp3_0 (Or.inr h03)

-- Group 4: O2
private lemma solve_chi4_O2_sh {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k))
    (p3 : Fin n) (hp3_0 : p3 ∈ B 0) (hp3_2 : p3 ∈ B 2) (hp3_3 : p3 ∈ B 3) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p0, hp0⟩ := hK4 1 2 (by decide) (by decide) (by decide); obtain ⟨hp0_1, hp0_2⟩ := mem_inter.mp hp0
  obtain ⟨p1, hp1⟩ := hK4 1 3 (by decide) (by decide) (by decide); obtain ⟨hp1_1, hp1_3⟩ := mem_inter.mp hp1
  obtain ⟨p2, hp2⟩ := hK4 1 4 (by decide) (by decide) (by decide); obtain ⟨hp2_1, hp2_4⟩ := mem_inter.mp hp2
  obtain ⟨p4, hp4⟩ := hK4 2 4 (by decide) (by decide) (by decide); obtain ⟨hp4_2, hp4_4⟩ := mem_inter.mp hp4
  obtain ⟨p5, hp5⟩ := hK4 3 4 (by decide) (by decide) (by decide); obtain ⟨hp5_3, hp5_4⟩ := mem_inter.mp hp5
  have hp01 : p0 ≠ p1 := fun h => hno3 p0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp0_1, hp0_2, h ▸ hp1_3⟩
  have hp02 : p0 ≠ p2 := fun h => hno3 p0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp0_1, hp0_2, h ▸ hp2_4⟩
  have hp12 : p1 ≠ p2 := fun h => hno3 p1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp1_1, hp1_3, h ▸ hp2_4⟩
  have hp03 : p0 ≠ p3 := fun h => hno3 p0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp0_1, hp0_2, h ▸ hp3_3⟩
  have hp04 : p0 ≠ p4 := fun h => hno3 p0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp0_1, hp0_2, h ▸ hp4_4⟩
  have hp34 : p3 ≠ p4 := fun h => hno3 p3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp3_2, hp3_3, h ▸ hp4_4⟩
  have hp13 : p1 ≠ p3 := fun h => hno3 p1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp1_1, h ▸ hp3_2, hp1_3⟩
  have hp15 : p1 ≠ p5 := fun h => hno3 p1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp1_1, hp1_3, h ▸ hp5_4⟩
  have hp35 : p3 ≠ p5 := fun h => hno3 p3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp3_2, hp3_3, h ▸ hp5_4⟩
  have hp24 : p2 ≠ p4 := fun h => hno3 p2 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp2_1, h ▸ hp4_2, hp2_4⟩
  have hp25 : p2 ≠ p5 := fun h => hno3 p2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp2_1, h ▸ hp5_3, hp2_4⟩
  have hp45 : p4 ≠ p5 := fun h => hno3 p4 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp4_2, h ▸ hp5_3, hp4_4⟩
  by_cases h04 : (B 0 ∩ B 4).Nonempty
  · obtain ⟨q6, hq6⟩ := h04; obtain ⟨hq6_0, hq6_4⟩ := mem_inter.mp hq6
    have hq6_2 : q6 ≠ p2 := fun h => disjoint_left.mp h01 hq6_0 (h ▸ hp2_1)
    have hq6_3 : q6 ≠ p3 := fun h => hno3 p3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hp3_2, hp3_3, h ▸ hq6_4⟩
    have hq6_4' : q6 ≠ p4 := fun h => hq6_3 (mem_inter_unique (hBlin 0 2 (by decide)) hp3_0 hp3_2 hq6_0 (h ▸ hp4_2))
    have hq6_5 : q6 ≠ p5 := fun h => hq6_3 (mem_inter_unique (hBlin 0 3 (by decide)) hp3_0 hp3_3 hq6_0 (h ▸ hp5_3))
    obtain ⟨q7, hq7, hq7_3, hq7_6⟩ := exists_one_avoid (hB3 0) p3 q6
    let core : Fin 8 → Fin n := ![p0, p1, p2, p3, p4, p5, q6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O2_sh_1)
      pos_O2_sh_1 dp_O2_sh_1 ne_O2_sh_1 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O2_sh_1, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O2_sh_1]; repeat' (first | constructor | assumption))
      (by simp [ne_O2_sh_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_O2_sh_1 hM hIC caseBU_O2_sh_1 tab_O2_sh_1 chk_O2_sh_1
  · have hd04 : Disjoint (B 0) (B 4) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h04)
    obtain ⟨q6, q7, hq6, hq7, h67, hq6_3, hq7_3⟩ := exists_two_avoid (hB3 0) p3
    let core : Fin 8 → Fin n := ![p0, p1, p2, p3, p4, p5, q6, q7]
    have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_O2_sh_0)
      pos_O2_sh_0 dp_O2_sh_0 ne_O2_sh_0 (by decide) (by decide) (by decide) (by decide)
      (by simp [pos_O2_sh_0, core]; repeat' (first | constructor | assumption))
      (by simp [dp_O2_sh_0]; repeat' (first | constructor | assumption))
      (by simp [ne_O2_sh_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
    exact solve_m4_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_O2_sh_0 hM hIC caseBU_O2_sh_0 tab_O2_sh_0 chk_O2_sh_0

private lemma solve_chi4_O2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p3, hp3⟩ := hK4 2 3 (by decide) (by decide) (by decide); obtain ⟨hp3_2, hp3_3⟩ := mem_inter.mp hp3
  obtain ⟨p4, hp4⟩ := hK4 2 4 (by decide) (by decide) (by decide); obtain ⟨hp4_2, hp4_4⟩ := mem_inter.mp hp4
  obtain ⟨p5, hp5⟩ := hK4 3 4 (by decide) (by decide) (by decide); obtain ⟨hp5_3, hp5_4⟩ := mem_inter.mp hp5
  by_cases h30 : p3 ∈ B 0
  · exact solve_chi4_O2_sh B hBinj hB3 hBlin h01 hK4 hno3 p3 h30 hp3_2 hp3_3
  · by_cases h40 : p4 ∈ B 0
    · let e : Equiv.Perm (Fin 5) := Equiv.swap 3 4
      have he0 : e 0 = 0 := by decide
      have he1 : e 1 = 1 := by decide
      have he2 : e 2 = 2 := by decide
      have he3 : e 3 = 4 := by decide
      refine perm_m4_234 B e he0 he1 ?_
      exact solve_chi4_O2_sh (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
        (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
        (by dsimp; rw [he0, he1]; exact h01)
        (fun i j hi hj hij => hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm)))
          (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
        (fun v i j k hi hj hk hij hik hjk => hno3 v (e i) (e j) (e k)
          (fun h => hi (e.injective (h.trans he0.symm))) (fun h => hj (e.injective (h.trans he0.symm)))
          (fun h => hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk))
        p4 (by dsimp; rw [he0]; exact h40) (by dsimp; rw [he2]; exact hp4_2) (by dsimp; rw [he3]; exact hp4_4)
    · by_cases h50 : p5 ∈ B 0
      · let e : Equiv.Perm (Fin 5) := Equiv.swap 2 4
        have he0 : e 0 = 0 := by decide
        have he1 : e 1 = 1 := by decide
        have he2 : e 2 = 4 := by decide
        have he3 : e 3 = 3 := by decide
        refine perm_m4_234 B e he0 he1 ?_
        exact solve_chi4_O2_sh (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
          (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
          (by dsimp; rw [he0, he1]; exact h01)
          (fun i j hi hj hij => hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm)))
            (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
          (fun v i j k hi hj hk hij hik hjk => hno3 v (e i) (e j) (e k)
            (fun h => hi (e.injective (h.trans he0.symm))) (fun h => hj (e.injective (h.trans he0.symm)))
            (fun h => hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk))
          p5 (by dsimp; rw [he0]; exact h50) (by dsimp; rw [he2]; exact hp5_4) (by dsimp; rw [he3]; exact hp5_3)
      · obtain ⟨e, he0, he1, hs2, hs3⟩ := exists_perm_234_sort (fun i => decide (B 0 ∩ B i).Nonempty)
        refine perm_m4_234 B e he0 he1 ?_
        let B' := B ∘ e
        have hB'inj : Function.Injective B' := hBinj.comp e.injective
        have hB'3 : ∀ i, 3 ≤ (B' i).card := fun i => hB3 (e i)
        have hB'lin : ∀ i j, i ≠ j → (B' i ∩ B' j).card ≤ 1 := fun i j hij => hBlin (e i) (e j) (e.injective.ne hij)
        have h01' : Disjoint (B' 0) (B' 1) := by simpa [B', he0, he1] using h01
        have hK4' : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B' i ∩ B' j).Nonempty := fun i j hi hj hij =>
          hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm))) (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij)
        have hno3' : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B' i ∧ v ∈ B' j ∧ v ∈ B' k) :=
          fun v i j k hi hj hk hij hik hjk => hno3 v (e i) (e j) (e k)
            (fun h => hi (e.injective (h.trans he0.symm))) (fun h => hj (e.injective (h.trans he0.symm)))
            (fun h => hk (e.injective (h.trans he0.symm))) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        have hno_inter0 : ∀ (i j : Fin 5) (v : Fin n), i ≠ 0 → j ≠ 0 → i ≠ 1 → j ≠ 1 → i ≠ j → v ∈ B' i → v ∈ B' j → v ∉ B' 0 := by
          intro i j v hi0 hj0 hi1 hj1 hij hvi hvj hv0
          have hei0 : e i ≠ 0 := fun h => hi0 (e.injective (h.trans he0.symm))
          have hej0 : e j ≠ 0 := fun h => hj0 (e.injective (h.trans he0.symm))
          have hei1 : e i ≠ 1 := fun h => hi1 (e.injective (h.trans he1.symm))
          have hej1 : e j ≠ 1 := fun h => hj1 (e.injective (h.trans he1.symm))
          have heij : e i ≠ e j := e.injective.ne hij
          have hv0' : v ∈ B 0 := by simpa [B', he0] using hv0
          have hvi' : v ∈ B (e i) := hvi
          have hvj' : v ∈ B (e j) := hvj
          generalize ha : e i = a at hei0 hei1 heij hvi'
          generalize hb : e j = b at hej0 hej1 heij hvj'
          fin_cases a <;> fin_cases b <;>
            first | exact hei0 rfl | exact hei1 rfl | exact hej0 rfl | exact hej1 rfl | exact heij rfl
                  | exact h30 (mem_inter_unique (hBlin 2 3 (by decide)) hp3_2 hp3_3 hvi' hvj' ▸ hv0')
                  | exact h30 (mem_inter_unique (hBlin 2 3 (by decide)) hp3_2 hp3_3 hvj' hvi' ▸ hv0')
                  | exact h40 (mem_inter_unique (hBlin 2 4 (by decide)) hp4_2 hp4_4 hvi' hvj' ▸ hv0')
                  | exact h40 (mem_inter_unique (hBlin 2 4 (by decide)) hp4_2 hp4_4 hvj' hvi' ▸ hv0')
                  | exact h50 (mem_inter_unique (hBlin 3 4 (by decide)) hp5_3 hp5_4 hvi' hvj' ▸ hv0')
                  | exact h50 (mem_inter_unique (hBlin 3 4 (by decide)) hp5_3 hp5_4 hvj' hvi' ▸ hv0')
        obtain ⟨q0, hq0⟩ := hK4' 1 2 (by decide) (by decide) (by decide); obtain ⟨hq0_1, hq0_2⟩ := mem_inter.mp hq0
        obtain ⟨q1, hq1⟩ := hK4' 1 3 (by decide) (by decide) (by decide); obtain ⟨hq1_1, hq1_3⟩ := mem_inter.mp hq1
        obtain ⟨q2, hq2⟩ := hK4' 1 4 (by decide) (by decide) (by decide); obtain ⟨hq2_1, hq2_4⟩ := mem_inter.mp hq2
        obtain ⟨q3, hq3⟩ := hK4' 2 3 (by decide) (by decide) (by decide); obtain ⟨hq3_2, hq3_3⟩ := mem_inter.mp hq3
        obtain ⟨q4, hq4⟩ := hK4' 2 4 (by decide) (by decide) (by decide); obtain ⟨hq4_2, hq4_4⟩ := mem_inter.mp hq4
        obtain ⟨q5, hq5⟩ := hK4' 3 4 (by decide) (by decide) (by decide); obtain ⟨hq5_3, hq5_4⟩ := mem_inter.mp hq5
        have hq01 : q0 ≠ q1 := fun h => hno3' q0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq0_1, hq0_2, h ▸ hq1_3⟩
        have hq02 : q0 ≠ q2 := fun h => hno3' q0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq0_1, hq0_2, h ▸ hq2_4⟩
        have hq12 : q1 ≠ q2 := fun h => hno3' q1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq1_1, hq1_3, h ▸ hq2_4⟩
        have hq03 : q0 ≠ q3 := fun h => hno3' q0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq0_1, hq0_2, h ▸ hq3_3⟩
        have hq04 : q0 ≠ q4 := fun h => hno3' q0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq0_1, hq0_2, h ▸ hq4_4⟩
        have hq34 : q3 ≠ q4 := fun h => hno3' q3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq3_2, hq3_3, h ▸ hq4_4⟩
        have hq13 : q1 ≠ q3 := fun h => hno3' q1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq1_1, h ▸ hq3_2, hq1_3⟩
        have hq15 : q1 ≠ q5 := fun h => hno3' q1 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq1_1, hq1_3, h ▸ hq5_4⟩
        have hq35 : q3 ≠ q5 := fun h => hno3' q3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq3_2, hq3_3, h ▸ hq5_4⟩
        have hq24 : q2 ≠ q4 := fun h => hno3' q2 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq2_1, h ▸ hq4_2, hq2_4⟩
        have hq25 : q2 ≠ q5 := fun h => hno3' q2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq2_1, h ▸ hq5_3, hq2_4⟩
        have hq45 : q4 ≠ q5 := fun h => hno3' q4 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq4_2, h ▸ hq5_3, hq4_4⟩
        have hdisj_of_f : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = false → Disjoint (B' 0) (B' i) := fun i hf => by
          simp only [decide_eq_false_iff_not, not_nonempty_iff_eq_empty] at hf
          exact disjoint_iff_inter_eq_empty.mpr (by simpa [B', he0] using hf)
        have hne_of_t : ∀ i : Fin 5, decide (B 0 ∩ B (e i)).Nonempty = true → (B' 0 ∩ B' i).Nonempty := fun i ht => by
          simpa [B', he0] using of_decide_eq_true ht
        cases h2 : decide (B 0 ∩ B (e 2)).Nonempty
        · have ⟨h3, h4⟩ := hs2 h2
          have hd02 := hdisj_of_f 2 h2; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
          obtain ⟨r6, r7, r8, hr6, hr7, hr8, h67, h68, h78⟩ := exists_three_in_block (hB'3 0)
          let core : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
          have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O2_pr_0)
            pos_O2_pr_0 dp_O2_pr_0 ne_O2_pr_0 (by decide) (by decide) (by decide) (by decide)
            (by simp [pos_O2_pr_0, core]; repeat' (first | constructor | assumption))
            (by simp [dp_O2_pr_0]; repeat' (first | constructor | assumption))
            (by simp [ne_O2_pr_0, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
          exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O2_pr_0 hM hIC caseBU_O2_pr_0 tab_O2_pr_0 chk_O2_pr_0
        · obtain ⟨r6, hr6⟩ := hne_of_t 2 h2; obtain ⟨hr6_0, hr6_2⟩ := mem_inter.mp hr6
          have hr6_q0 : r6 ≠ q0 := fun h => disjoint_left.mp h01' hr6_0 (h ▸ hq0_1)
          have hr6_q3 : r6 ≠ q3 := fun h => hno_inter0 2 3 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hq3_3) hr6_0
          have hr6_q4 : r6 ≠ q4 := fun h => hno_inter0 2 4 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hq4_4) hr6_0
          cases h3 : decide (B 0 ∩ B (e 3)).Nonempty
          · have h4 := hs3 h3; have hd03 := hdisj_of_f 3 h3; have hd04 := hdisj_of_f 4 h4
            obtain ⟨r7, r8, hr7, hr8, h78, hr7_6, hr8_6⟩ := exists_two_avoid (hB'3 0) r6
            let core : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
            have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O2_pr_1)
              pos_O2_pr_1 dp_O2_pr_1 ne_O2_pr_1 (by decide) (by decide) (by decide) (by decide)
              (by simp [pos_O2_pr_1, core]; repeat' (first | constructor | assumption))
              (by simp [dp_O2_pr_1]; repeat' (first | constructor | assumption))
              (by simp [ne_O2_pr_1, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
            exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O2_pr_1 hM hIC caseBU_O2_pr_1 tab_O2_pr_1 chk_O2_pr_1
          · obtain ⟨r7, hr7⟩ := hne_of_t 3 h3; obtain ⟨hr7_0, hr7_3⟩ := mem_inter.mp hr7
            have hr7_q1 : r7 ≠ q1 := fun h => disjoint_left.mp h01' hr7_0 (h ▸ hq1_1)
            have hr7_q3 : r7 ≠ q3 := fun h => hno_inter0 2 3 r7 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq3_2) hr7_3 hr7_0
            have hr7_q5 : r7 ≠ q5 := fun h => hno_inter0 3 4 r7 (by decide) (by decide) (by decide) (by decide) (by decide) hr7_3 (h ▸ hq5_4) hr7_0
            have hr67 : r6 ≠ r7 := fun h => hno_inter0 2 3 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hr7_3) hr6_0
            cases h4 : decide (B 0 ∩ B (e 4)).Nonempty
            · have hd04 := hdisj_of_f 4 h4
              obtain ⟨r8, hr8, hr8_6, hr8_7⟩ := exists_one_avoid (hB'3 0) r6 r7
              let core : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
              have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O2_pr_2)
                pos_O2_pr_2 dp_O2_pr_2 ne_O2_pr_2 (by decide) (by decide) (by decide) (by decide)
                (by simp [pos_O2_pr_2, core]; repeat' (first | constructor | assumption))
                (by simp [dp_O2_pr_2]; repeat' (first | constructor | assumption))
                (by simp [ne_O2_pr_2, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
              exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O2_pr_2 hM hIC caseBU_O2_pr_2 tab_O2_pr_2 chk_O2_pr_2
            · obtain ⟨r8, hr8⟩ := hne_of_t 4 h4; obtain ⟨hr8_0, hr8_4⟩ := mem_inter.mp hr8
              have hr8_q2 : r8 ≠ q2 := fun h => disjoint_left.mp h01' hr8_0 (h ▸ hq2_1)
              have hr8_q4 : r8 ≠ q4 := fun h => hno_inter0 2 4 r8 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq4_2) hr8_4 hr8_0
              have hr8_q5 : r8 ≠ q5 := fun h => hno_inter0 3 4 r8 (by decide) (by decide) (by decide) (by decide) (by decide) (h ▸ hq5_3) hr8_4 hr8_0
              have hr68 : r6 ≠ r8 := fun h => hno_inter0 2 4 r6 (by decide) (by decide) (by decide) (by decide) (by decide) hr6_2 (h ▸ hr8_4) hr6_0
              have hr78 : r7 ≠ r8 := fun h => hno_inter0 3 4 r7 (by decide) (by decide) (by decide) (by decide) (by decide) hr7_3 (h ▸ hr8_4) hr7_0
              let core : Fin 9 → Fin n := ![q0, q1, q2, q3, q4, q5, r6, r7, r8]
              have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hB'lin (core := core) (mask := mask_O2_pr_3)
                pos_O2_pr_3 dp_O2_pr_3 ne_O2_pr_3 (by decide) (by decide) (by decide) (by decide)
                (by simp [pos_O2_pr_3, core]; repeat' (first | constructor | assumption))
                (by simp [dp_O2_pr_3]; repeat' (first | constructor | assumption))
                (by simp [ne_O2_pr_3, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
              exact solve_m4_pattern (by decide : 0 < 9) B' hB'inj hB'3 core hI mask_O2_pr_3 hM hIC caseBU_O2_pr_3 tab_O2_pr_3 chk_O2_pr_3

lemma solve_chi4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hK4 : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2, B 3, B 4],
      ∀ v : Fin n, 4 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  by_cases h4 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
  · obtain ⟨v0, h1, h2, h3, h4'⟩ := h4
    exact solve_chi4_O4 B hBinj hB3 hBlin h01 v0 h1 h2 h3 h4'
  · by_cases h3tr : ∃ v0 : Fin n, v0 ∉ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
    · obtain ⟨v0, h1, h2, h3, h4'⟩ := h3tr
      exact solve_chi4_O3tr B hBinj hB3 hBlin h01 hK4 v0 h1 h2 h3 h4'
    · by_cases h3in4 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∈ B 3 ∧ v0 ∉ B 4
      · obtain ⟨v0, h1, h2, h3, h4'⟩ := h3in4
        exact solve_chi4_O3in B hBinj hB3 hBlin h01 hK4 v0 h1 h2 h3 h4'
      · by_cases h3in3 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∈ B 2 ∧ v0 ∉ B 3 ∧ v0 ∈ B 4
        · obtain ⟨v0, h1, h2, h3, h4'⟩ := h3in3
          let e : Equiv.Perm (Fin 5) := Equiv.swap 3 4
          have he0 : e 0 = 0 := by decide
          have he1 : e 1 = 1 := by decide
          have he2 : e 2 = 2 := by decide
          have he3 : e 3 = 4 := by decide
          have he4 : e 4 = 3 := by decide
          refine perm_m4_234 B e he0 he1 ?_
          exact solve_chi4_O3in (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
            (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
            (by dsimp; rw [he0, he1]; exact h01)
            (fun i j hi hj hij => hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm)))
              (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
            v0 (by dsimp; rw [he1]; exact h1) (by dsimp; rw [he2]; exact h2)
            (by dsimp; rw [he3]; exact h4') (by dsimp; rw [he4]; exact h3)
        · by_cases h3in2 : ∃ v0 : Fin n, v0 ∈ B 1 ∧ v0 ∉ B 2 ∧ v0 ∈ B 3 ∧ v0 ∈ B 4
          · obtain ⟨v0, h1, h2, h3, h4'⟩ := h3in2
            let e : Equiv.Perm (Fin 5) := Equiv.swap 2 4
            have he0 : e 0 = 0 := by decide
            have he1 : e 1 = 1 := by decide
            have he2 : e 2 = 4 := by decide
            have he3 : e 3 = 3 := by decide
            have he4 : e 4 = 2 := by decide
            refine perm_m4_234 B e he0 he1 ?_
            exact solve_chi4_O3in (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
              (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
              (by dsimp; rw [he0, he1]; exact h01)
              (fun i j hi hj hij => hK4 (e i) (e j) (fun h => hi (e.injective (h.trans he0.symm)))
                (fun h => hj (e.injective (h.trans he0.symm))) (e.injective.ne hij))
              v0 (by dsimp; rw [he1]; exact h1) (by dsimp; rw [he2]; exact h4')
              (by dsimp; rw [he3]; exact h3) (by dsimp; rw [he4]; exact h2)
          · refine solve_chi4_O2 B hBinj hB3 hBlin h01 hK4 (fun v i j k hi hj hk hij hik hjk ⟨hvi, hvj, hvk⟩ => ?_)
            have h3le : 3 ≤ (if v ∈ B 1 then 1 else 0) + (if v ∈ B 2 then 1 else 0) +
                (if v ∈ B 3 then 1 else 0) + (if v ∈ B 4 then 1 else 0) := by
              have hsum : ∑ x ∈ ({1, 2, 3, 4} : Finset (Fin 5)), (if v ∈ B x then 1 else 0) =
                  (if v ∈ B 1 then 1 else 0) + (if v ∈ B 2 then 1 else 0) +
                  (if v ∈ B 3 then 1 else 0) + (if v ∈ B 4 then 1 else 0) := by
                rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]; ring
              rw [← hsum]
              have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ {1, 2, 3, 4} := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> fin_cases x <;> simp_all
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Fin 5 => if v ∈ B x then 1 else 0) hsub (fun _ _ _ => Nat.zero_le _)
              rw [sum_insert (by simp [hij, hik]), sum_pair hjk, if_pos hvi, if_pos hvj, if_pos hvk] at hle
              omega
            by_cases h1 : v ∈ B 1 <;> by_cases h2 : v ∈ B 2 <;> by_cases h3 : v ∈ B 3 <;> by_cases h4' : v ∈ B 4
            · exact h4 ⟨v, h1, h2, h3, h4'⟩
            · exact h3in4 ⟨v, h1, h2, h3, h4'⟩
            · exact h3in3 ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · exact h3in2 ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · exact h3tr ⟨v, h1, h2, h3, h4'⟩
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le
            · simp [h1, h2, h3, h4'] at h3le

end Chi4Solver

section K5Solver

private lemma perm_m5_result {n : ℕ} (B : Fin 5 → Finset (Fin n)) (e : Equiv.Perm (Fin 5))
    (hres : ∃ F : MatchFamily ((univ : Finset (Fin 5)).image (B ∘ e)) (B ∘ e),
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image (B ∘ e)).filter (fun X => v ∈ X), (X.card - 1)) + cov F v) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨F, hF⟩ := hres
  have hH : (univ : Finset (Fin 5)).image (B ∘ e) = (univ : Finset (Fin 5)).image B := by
    ext X; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  let F' : MatchFamily ((univ : Finset (Fin 5)).image B) B :=
    { M := fun c => F.M (e.symm c)
      card_two := fun c x hx => F.card_two (e.symm c) x hx
      not_sub := fun c x hx E hE => F.not_sub (e.symm c) x hx E (hH.symm ▸ hE)
      avoids := fun c x hx => by
        have := F.avoids (e.symm c) x hx
        simpa [Function.comp_apply] using this
      is_match := fun c x hx y hy hne => F.is_match (e.symm c) x hx y hy hne
      edge_disj := fun c₁ c₂ hne => F.edge_disj (e.symm c₁) (e.symm c₂) (e.symm.injective.ne hne) }
  refine ⟨F', fun v => ?_⟩
  have hcov : cov F' v = cov F v := by
    unfold cov
    refine card_bij (fun c _ => e.symm c) (fun c hc => ?_) (fun c₁ _ c₂ _ h => e.symm.injective h) (fun c hc => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc
    · refine ⟨e c, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      simpa [F', isMatched] using hc
  rw [hcov, ← hH]
  exact hF v

private lemma solve_K5_T5 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (v0 : Fin n) (hv0 : ∀ i : Fin 5, v0 ∈ B i) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  have hv0_0 := hv0 0; have hv0_1 := hv0 1; have hv0_2 := hv0 2; have hv0_3 := hv0 3; have hv0_4 := hv0 4
  obtain ⟨u0, w0, hu0, hw0, huw0, hu0v, hw0v⟩ := exists_two_avoid (hB3 0) v0
  obtain ⟨u1, w1, hu1, hw1, huw1, hu1v, hw1v⟩ := exists_two_avoid (hB3 1) v0
  obtain ⟨u2, w2, hu2, hw2, huw2, hu2v, hw2v⟩ := exists_two_avoid (hB3 2) v0
  obtain ⟨u3, w3, hu3, hw3, huw3, hu3v, hw3v⟩ := exists_two_avoid (hB3 3) v0
  obtain ⟨u4, w4, hu4, hw4, huw4, hu4v, hw4v⟩ := exists_two_avoid (hB3 4) v0
  let core : Fin 11 → Fin n := ![v0, u0, w0, u1, w1, u2, w2, u3, w3, u4, w4]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K5_T5)
    pos_K5_T5 dp_K5_T5 ne_K5_T5 (by decide) (by decide) (by decide) (by decide)
    (by simp [pos_K5_T5, core]; repeat' (first | constructor | assumption))
    (by simp [dp_K5_T5])
    (by simp [ne_K5_T5, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 11) B hBinj hB3 core hI mask_K5_T5 hM hIC mode_K5_T5 tab_K5_T5 chk_K5_T5

private lemma solve_K5_T4 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∈ B 3) (hv0_4 : v0 ∉ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p1, hp1⟩ := hK5 0 4 (by decide); obtain ⟨hp1_0, hp1_4⟩ := mem_inter.mp hp1
  obtain ⟨p2, hp2⟩ := hK5 1 4 (by decide); obtain ⟨hp2_1, hp2_4⟩ := mem_inter.mp hp2
  obtain ⟨p3, hp3⟩ := hK5 2 4 (by decide); obtain ⟨hp3_2, hp3_4⟩ := mem_inter.mp hp3
  obtain ⟨p4, hp4⟩ := hK5 3 4 (by decide); obtain ⟨hp4_3, hp4_4⟩ := mem_inter.mp hp4
  obtain ⟨q0, hq0, hq0_v0, hq0_p1⟩ := exists_one_avoid (hB3 0) v0 p1
  obtain ⟨q1, hq1, hq1_v0, hq1_p2⟩ := exists_one_avoid (hB3 1) v0 p2
  obtain ⟨q2, hq2, hq2_v0, hq2_p3⟩ := exists_one_avoid (hB3 2) v0 p3
  obtain ⟨q3, hq3, hq3_v0, hq3_p4⟩ := exists_one_avoid (hB3 3) v0 p4
  have hp1v : p1 ≠ v0 := fun h => hv0_4 (h ▸ hp1_4)
  have hp2v : p2 ≠ v0 := fun h => hv0_4 (h ▸ hp2_4)
  have hp3v : p3 ≠ v0 := fun h => hv0_4 (h ▸ hp3_4)
  have hp4v : p4 ≠ v0 := fun h => hv0_4 (h ▸ hp4_4)
  have hp12 : p1 ≠ p2 := fun h => hp1v (mem_inter_unique (hBlin 0 1 (by decide)) hv0_0 hv0_1 hp1_0 (h ▸ hp2_1))
  have hp13 : p1 ≠ p3 := fun h => hp1v (mem_inter_unique (hBlin 0 2 (by decide)) hv0_0 hv0_2 hp1_0 (h ▸ hp3_2))
  have hp14 : p1 ≠ p4 := fun h => hp1v (mem_inter_unique (hBlin 0 3 (by decide)) hv0_0 hv0_3 hp1_0 (h ▸ hp4_3))
  have hp23 : p2 ≠ p3 := fun h => hp2v (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp2_1 (h ▸ hp3_2))
  have hp24 : p2 ≠ p4 := fun h => hp2v (mem_inter_unique (hBlin 1 3 (by decide)) hv0_1 hv0_3 hp2_1 (h ▸ hp4_3))
  have hp34 : p3 ≠ p4 := fun h => hp3v (mem_inter_unique (hBlin 2 3 (by decide)) hv0_2 hv0_3 hp3_2 (h ▸ hp4_3))
  let core : Fin 9 → Fin n := ![v0, p1, p2, p3, p4, q0, q1, q2, q3]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K5_T4)
    pos_K5_T4 dp_K5_T4 ne_K5_T4 (by decide) (by decide) (by decide) (by decide)
    (by simp [pos_K5_T4, core]; repeat' (first | constructor | assumption))
    (by simp [dp_K5_T4])
    (by simp [ne_K5_T4, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 9) B hBinj hB3 core hI mask_K5_T4 hM hIC mode_K5_T4 tab_K5_T4 chk_K5_T4

private lemma solve_K5_T3a {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 v1 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∉ B 3) (hv0_4 : v0 ∉ B 4)
    (hv1_0 : v1 ∈ B 0) (hv1_3 : v1 ∈ B 3) (hv1_4 : v1 ∈ B 4) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  have hv10 : v1 ≠ v0 := fun h => hv0_3 (h ▸ hv1_3)
  have hv1_1 : v1 ∉ B 1 := fun h => hv10 (mem_inter_unique (hBlin 0 1 (by decide)) hv0_0 hv0_1 hv1_0 h)
  have hv1_2 : v1 ∉ B 2 := fun h => hv10 (mem_inter_unique (hBlin 0 2 (by decide)) hv0_0 hv0_2 hv1_0 h)
  obtain ⟨q0, hq0, hq0_v0, hq0_v1⟩ := exists_one_avoid (hB3 0) v0 v1
  obtain ⟨p13, hp13⟩ := hK5 1 3 (by decide); obtain ⟨hp13_1, hp13_3⟩ := mem_inter.mp hp13
  obtain ⟨p14, hp14⟩ := hK5 1 4 (by decide); obtain ⟨hp14_1, hp14_4⟩ := mem_inter.mp hp14
  obtain ⟨p23, hp23⟩ := hK5 2 3 (by decide); obtain ⟨hp23_2, hp23_3⟩ := mem_inter.mp hp23
  obtain ⟨p24, hp24⟩ := hK5 2 4 (by decide); obtain ⟨hp24_2, hp24_4⟩ := mem_inter.mp hp24
  have hp13_v0 : p13 ≠ v0 := fun h => hv0_3 (h ▸ hp13_3)
  have hp13_v1 : p13 ≠ v1 := fun h => hv1_1 (h ▸ hp13_1)
  have hp14_v0 : p14 ≠ v0 := fun h => hv0_4 (h ▸ hp14_4)
  have hp14_v1 : p14 ≠ v1 := fun h => hv1_1 (h ▸ hp14_1)
  have hp23_v0 : p23 ≠ v0 := fun h => hv0_3 (h ▸ hp23_3)
  have hp23_v1 : p23 ≠ v1 := fun h => hv1_2 (h ▸ hp23_2)
  have hp24_v0 : p24 ≠ v0 := fun h => hv0_4 (h ▸ hp24_4)
  have hp24_v1 : p24 ≠ v1 := fun h => hv1_2 (h ▸ hp24_2)
  have hp1314 : p13 ≠ p14 := fun h => hp13_v1 (mem_inter_unique (hBlin 3 4 (by decide)) hv1_3 hv1_4 hp13_3 (h ▸ hp14_4))
  have hp2324 : p23 ≠ p24 := fun h => hp23_v1 (mem_inter_unique (hBlin 3 4 (by decide)) hv1_3 hv1_4 hp23_3 (h ▸ hp24_4))
  have hp1323 : p13 ≠ p23 := fun h => hp13_v0 (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp13_1 (h ▸ hp23_2))
  have hp1424 : p14 ≠ p24 := fun h => hp14_v0 (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp14_1 (h ▸ hp24_2))
  let core : Fin 7 → Fin n := ![v0, v1, q0, p13, p14, p23, p24]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K5_T3a)
    pos_K5_T3a dp_K5_T3a ne_K5_T3a (by decide) (by decide) (by decide) (by decide)
    (by simp [pos_K5_T3a, core]; repeat' (first | constructor | assumption))
    (by simp [dp_K5_T3a])
    (by simp [ne_K5_T3a, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 7) B hBinj hB3 core hI mask_K5_T3a hM hIC mode_K5_T3a tab_K5_T3a chk_K5_T3a

private lemma solve_K5_T3b {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (v0 v7 : Fin n) (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_3 : v0 ∉ B 3) (hv0_4 : v0 ∉ B 4)
    (hv7_3 : v7 ∈ B 3) (hv7_4 : v7 ∈ B 4) (hv7_0 : v7 ∉ B 0) (hv7_1 : v7 ∉ B 1) (hv7_2 : v7 ∉ B 2) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p03, hp03⟩ := hK5 0 3 (by decide); obtain ⟨hp03_0, hp03_3⟩ := mem_inter.mp hp03
  obtain ⟨p04, hp04⟩ := hK5 0 4 (by decide); obtain ⟨hp04_0, hp04_4⟩ := mem_inter.mp hp04
  obtain ⟨p13, hp13⟩ := hK5 1 3 (by decide); obtain ⟨hp13_1, hp13_3⟩ := mem_inter.mp hp13
  obtain ⟨p14, hp14⟩ := hK5 1 4 (by decide); obtain ⟨hp14_1, hp14_4⟩ := mem_inter.mp hp14
  obtain ⟨p23, hp23⟩ := hK5 2 3 (by decide); obtain ⟨hp23_2, hp23_3⟩ := mem_inter.mp hp23
  obtain ⟨p24, hp24⟩ := hK5 2 4 (by decide); obtain ⟨hp24_2, hp24_4⟩ := mem_inter.mp hp24
  have h03_v0 : p03 ≠ v0 := fun h => hv0_3 (h ▸ hp03_3)
  have h04_v0 : p04 ≠ v0 := fun h => hv0_4 (h ▸ hp04_4)
  have h13_v0 : p13 ≠ v0 := fun h => hv0_3 (h ▸ hp13_3)
  have h14_v0 : p14 ≠ v0 := fun h => hv0_4 (h ▸ hp14_4)
  have h23_v0 : p23 ≠ v0 := fun h => hv0_3 (h ▸ hp23_3)
  have h24_v0 : p24 ≠ v0 := fun h => hv0_4 (h ▸ hp24_4)
  have h03_v7 : p03 ≠ v7 := fun h => hv7_0 (h ▸ hp03_0)
  have h04_v7 : p04 ≠ v7 := fun h => hv7_0 (h ▸ hp04_0)
  have h13_v7 : p13 ≠ v7 := fun h => hv7_1 (h ▸ hp13_1)
  have h14_v7 : p14 ≠ v7 := fun h => hv7_1 (h ▸ hp14_1)
  have h23_v7 : p23 ≠ v7 := fun h => hv7_2 (h ▸ hp23_2)
  have h24_v7 : p24 ≠ v7 := fun h => hv7_2 (h ▸ hp24_2)
  have h0304 : p03 ≠ p04 := fun h => h03_v7 (mem_inter_unique (hBlin 3 4 (by decide)) hv7_3 hv7_4 hp03_3 (h ▸ hp04_4))
  have h1314 : p13 ≠ p14 := fun h => h13_v7 (mem_inter_unique (hBlin 3 4 (by decide)) hv7_3 hv7_4 hp13_3 (h ▸ hp14_4))
  have h2324 : p23 ≠ p24 := fun h => h23_v7 (mem_inter_unique (hBlin 3 4 (by decide)) hv7_3 hv7_4 hp23_3 (h ▸ hp24_4))
  have h0313 : p03 ≠ p13 := fun h => h03_v0 (mem_inter_unique (hBlin 0 1 (by decide)) hv0_0 hv0_1 hp03_0 (h ▸ hp13_1))
  have h0323 : p03 ≠ p23 := fun h => h03_v0 (mem_inter_unique (hBlin 0 2 (by decide)) hv0_0 hv0_2 hp03_0 (h ▸ hp23_2))
  have h1323 : p13 ≠ p23 := fun h => h13_v0 (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp13_1 (h ▸ hp23_2))
  have h0414 : p04 ≠ p14 := fun h => h04_v0 (mem_inter_unique (hBlin 0 1 (by decide)) hv0_0 hv0_1 hp04_0 (h ▸ hp14_1))
  have h0424 : p04 ≠ p24 := fun h => h04_v0 (mem_inter_unique (hBlin 0 2 (by decide)) hv0_0 hv0_2 hp04_0 (h ▸ hp24_2))
  have h1424 : p14 ≠ p24 := fun h => h14_v0 (mem_inter_unique (hBlin 1 2 (by decide)) hv0_1 hv0_2 hp14_1 (h ▸ hp24_2))
  let core : Fin 8 → Fin n := ![v0, p03, p04, p13, p14, p23, p24, v7]
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K5_T3b)
    pos_K5_T3b dp_K5_T3b ne_K5_T3b (by decide) (by decide) (by decide) (by decide)
    (by simp [pos_K5_T3b, core]; repeat' (first | constructor | assumption))
    (by simp [dp_K5_T3b])
    (by simp [ne_K5_T3b, core]; repeat' (first | constructor | assumption | exact Ne.symm (by assumption)))
  exact solve_m5_pattern (by decide : 0 < 8) B hBinj hB3 core hI mask_K5_T3b hM hIC mode_K5_T3b tab_K5_T3b chk_K5_T3b

private lemma solve_K5_T2 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty)
    (hno3 : ∀ v : Fin n, ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ¬ (v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  obtain ⟨p01, hp01⟩ := hK5 0 1 (by decide); obtain ⟨hp01_0, hp01_1⟩ := mem_inter.mp hp01
  obtain ⟨p02, hp02⟩ := hK5 0 2 (by decide); obtain ⟨hp02_0, hp02_2⟩ := mem_inter.mp hp02
  obtain ⟨p03, hp03⟩ := hK5 0 3 (by decide); obtain ⟨hp03_0, hp03_3⟩ := mem_inter.mp hp03
  obtain ⟨p04, hp04⟩ := hK5 0 4 (by decide); obtain ⟨hp04_0, hp04_4⟩ := mem_inter.mp hp04
  obtain ⟨p12, hp12⟩ := hK5 1 2 (by decide); obtain ⟨hp12_1, hp12_2⟩ := mem_inter.mp hp12
  obtain ⟨p13, hp13⟩ := hK5 1 3 (by decide); obtain ⟨hp13_1, hp13_3⟩ := mem_inter.mp hp13
  obtain ⟨p14, hp14⟩ := hK5 1 4 (by decide); obtain ⟨hp14_1, hp14_4⟩ := mem_inter.mp hp14
  obtain ⟨p23, hp23⟩ := hK5 2 3 (by decide); obtain ⟨hp23_2, hp23_3⟩ := mem_inter.mp hp23
  obtain ⟨p24, hp24⟩ := hK5 2 4 (by decide); obtain ⟨hp24_2, hp24_4⟩ := mem_inter.mp hp24
  obtain ⟨p34, hp34⟩ := hK5 3 4 (by decide); obtain ⟨hp34_3, hp34_4⟩ := mem_inter.mp hp34
  let core : Fin 10 → Fin n := ![p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
  have hpos_ok : ∀ p ∈ pos_K5_T2, core p.1 ∈ B p.2 := by
    simp [pos_K5_T2, core]; repeat' (first | constructor | assumption)
  have hpos : ∀ a : Fin 10, ∀ i : Fin 5, mask_K5_T2 a i = true → core a ∈ B i := fun a i hai => by
    have hcov : (List.finRange 10).all (fun a => (List.finRange 5).all (fun i =>
      !(mask_K5_T2 a i) || pos_K5_T2.any (fun p => p.1 == a && p.2 == i))) = true := by decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov a (List.mem_finRange a)) i (List.mem_finRange i)
    simp only [hai, Bool.not_true, Bool.false_or] at h1
    obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
    have : p = (a, i) := Prod.ext hpeq.1 hpeq.2
    subst this; exact hpos_ok _ hp
  have ⟨hI, hM, hIC⟩ := core_from_pos_and_pairs hBlin (core := core) (mask := mask_K5_T2)
    pos_K5_T2 dp_K5_T2 ne_K5_T2 (by decide) (by decide) (by decide) (by decide) hpos_ok
    (by simp [dp_K5_T2])
    (fun p hp hEq => by
      have hex : ne_K5_T2.all (fun p => (List.finRange 5).any (fun i =>
        (List.finRange 5).any (fun j => (List.finRange 5).any (fun k =>
          i != j && i != k && j != k && mask_K5_T2 p.1 i && mask_K5_T2 p.1 j && mask_K5_T2 p.2 k)))) = true := by decide
      have h1 := List.all_eq_true.mp hex p hp
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h1
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hi
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hj
      simp only [Bool.and_eq_true, bne_iff_ne] at hk
      exact hno3 (core p.1) i j k hk.1.1.1.1.1 hk.1.1.1.1.2 hk.1.1.1.2
        ⟨hpos p.1 i hk.1.1.2, hpos p.1 j hk.1.2, hEq ▸ hpos p.2 k hk.2⟩)
  exact solve_m5_pattern (by decide : 0 < 10) B hBinj hB3 core hI mask_K5_T2 hM hIC mode_K5_T2 tab_K5_T2 chk_K5_T2

lemma solve_K5 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) B,
      ∀ v : Fin n, 5 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  by_cases h5 : ∃ v0 : Fin n, ∀ i : Fin 5, v0 ∈ B i
  · obtain ⟨v0, hv0⟩ := h5
    exact solve_K5_T5 B hBinj hB3 hBlin v0 hv0
  · by_cases h4 : ∃ v0 : Fin n, ∃ k : Fin 5, v0 ∉ B k ∧ ∀ i : Fin 5, i ≠ k → v0 ∈ B i
    · obtain ⟨v0, k, hnk, hmk⟩ := h4
      let e : Equiv.Perm (Fin 5) := Equiv.swap k 4
      refine perm_m5_result B e ?_
      apply solve_K5_T4 (B ∘ e) (hBinj.comp e.injective) (fun i => hB3 (e i))
        (fun i j hij => hBlin (e i) (e j) (e.injective.ne hij))
        (fun i j hij => hK5 (e i) (e j) (e.injective.ne hij)) v0
      · exact hmk (e 0) (fun h => by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 1) (fun h => by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 2) (fun h => by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · exact hmk (e 3) (fun h => by have := e.injective (h.trans (by simp [e] : k = e 4)); exact absurd this (by decide))
      · simpa [e] using hnk
    · by_cases h3 : ∃ v0 : Fin n, ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v0 ∈ B i ∧ v0 ∈ B j ∧ v0 ∈ B k
      · obtain ⟨v0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩ := h3
        have hrem : (univ \ ({i, j, k} : Finset (Fin 5))).card = 2 := by
          have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ univ := subset_univ _
          rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
          have hi_not : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
          rw [card_insert_of_notMem hi_not, card_pair hjk]
        obtain ⟨r, s, hrs, hreq⟩ := card_eq_two.mp hrem
        have hr_mem : r ∈ univ \ ({i, j, k} : Finset (Fin 5)) := by rw [hreq]; simp
        have hs_mem : s ∈ univ \ ({i, j, k} : Finset (Fin 5)) := by rw [hreq]; simp
        have hri : r ≠ i := fun h => (mem_sdiff.mp hr_mem).2 (by simp [h])
        have hrj : r ≠ j := fun h => (mem_sdiff.mp hr_mem).2 (by simp [h])
        have hrk : r ≠ k := fun h => (mem_sdiff.mp hr_mem).2 (by simp [h])
        have hsi : s ≠ i := fun h => (mem_sdiff.mp hs_mem).2 (by simp [h])
        have hsj : s ≠ j := fun h => (mem_sdiff.mp hs_mem).2 (by simp [h])
        have hsk : s ≠ k := fun h => (mem_sdiff.mp hs_mem).2 (by simp [h])
        let f : Fin 5 → Fin 5 := ![i, j, k, r, s]
        have hfinj : Function.Injective f := by
          intro a b hab; fin_cases a <;> fin_cases b <;>
            simp [f] at hab ⊢ <;>
            first | exact absurd hab hij | exact absurd hab hik | exact absurd hab hjk |
                    exact absurd hab hri.symm | exact absurd hab hrj.symm | exact absurd hab hrk.symm |
                    exact absurd hab hsi.symm | exact absurd hab hsj.symm | exact absurd hab hsk.symm |
                    exact absurd hab hrs | exact absurd hab hij.symm | exact absurd hab hik.symm |
                    exact absurd hab hjk.symm | exact absurd hab hri | exact absurd hab hrj |
                    exact absurd hab hrk | exact absurd hab hsi | exact absurd hab hsj |
                    exact absurd hab hsk | exact absurd hab hrs.symm
        let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        have hv0_not_r : v0 ∉ B r := fun hvr => by
          by_cases hvs : v0 ∈ B s
          · exact h5 ⟨v0, fun t => by
              have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
              fin_cases a <;> simpa [e, f] using (by assumption)⟩
          · exact h4 ⟨v0, s, hvs, fun t hts => by
              have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
              fin_cases a
              · simpa [e, f] using hvi
              · simpa [e, f] using hvj
              · simpa [e, f] using hvk
              · simpa [e, f] using hvr
              · exact (hts (by simp [e, f])).elim⟩
        have hv0_not_s : v0 ∉ B s := fun hvs =>
          h4 ⟨v0, r, hv0_not_r, fun t htr => by
            have ht := e.surjective t; obtain ⟨a, rfl⟩ := ht
            fin_cases a
            · simpa [e, f] using hvi
            · simpa [e, f] using hvj
            · simpa [e, f] using hvk
            · exact (htr (by simp [e, f])).elim
            · simpa [e, f] using hvs⟩
        obtain ⟨p, hp⟩ := hK5 r s hrs
        obtain ⟨hpr, hps⟩ := mem_inter.mp hp
        by_cases hpi : p ∈ B i
        · refine perm_m5_result B e ?_
          exact solve_K5_T3a (B ∘ e) (hBinj.comp e.injective) (fun a => hB3 (e a))
            (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab))
            (fun a b hab => hK5 (e a) (e b) (e.injective.ne hab))
            v0 p hvi hvj hvk hv0_not_r hv0_not_s hpi hpr hps
        · by_cases hpj : p ∈ B j
          · let e' : Equiv.Perm (Fin 5) := (Equiv.swap 0 1).trans e
            have he0 : e' 0 = j := by change f (Equiv.swap (0 : Fin 5) 1 0) = j; rw [show Equiv.swap (0 : Fin 5) 1 0 = 1 by decide]; rfl
            have he1 : e' 1 = i := by change f (Equiv.swap (0 : Fin 5) 1 1) = i; rw [show Equiv.swap (0 : Fin 5) 1 1 = 0 by decide]; rfl
            have he2 : e' 2 = k := by change f (Equiv.swap (0 : Fin 5) 1 2) = k; rw [show Equiv.swap (0 : Fin 5) 1 2 = 2 by decide]; rfl
            have he3 : e' 3 = r := by change f (Equiv.swap (0 : Fin 5) 1 3) = r; rw [show Equiv.swap (0 : Fin 5) 1 3 = 3 by decide]; rfl
            have he4 : e' 4 = s := by change f (Equiv.swap (0 : Fin 5) 1 4) = s; rw [show Equiv.swap (0 : Fin 5) 1 4 = 4 by decide]; rfl
            refine perm_m5_result B e' ?_
            exact solve_K5_T3a (B ∘ e') (hBinj.comp e'.injective) (fun a => hB3 (e' a))
              (fun a b hab => hBlin (e' a) (e' b) (e'.injective.ne hab))
              (fun a b hab => hK5 (e' a) (e' b) (e'.injective.ne hab))
              v0 p (by dsimp; rw [he0]; exact hvj) (by dsimp; rw [he1]; exact hvi) (by dsimp; rw [he2]; exact hvk)
              (by dsimp; rw [he3]; exact hv0_not_r) (by dsimp; rw [he4]; exact hv0_not_s)
              (by dsimp; rw [he0]; exact hpj) (by dsimp; rw [he3]; exact hpr) (by dsimp; rw [he4]; exact hps)
          · by_cases hpk : p ∈ B k
            · let e' : Equiv.Perm (Fin 5) := (Equiv.swap 0 2).trans e
              have he0 : e' 0 = k := by change f (Equiv.swap (0 : Fin 5) 2 0) = k; rw [show Equiv.swap (0 : Fin 5) 2 0 = 2 by decide]; rfl
              have he1 : e' 1 = j := by change f (Equiv.swap (0 : Fin 5) 2 1) = j; rw [show Equiv.swap (0 : Fin 5) 2 1 = 1 by decide]; rfl
              have he2 : e' 2 = i := by change f (Equiv.swap (0 : Fin 5) 2 2) = i; rw [show Equiv.swap (0 : Fin 5) 2 2 = 0 by decide]; rfl
              have he3 : e' 3 = r := by change f (Equiv.swap (0 : Fin 5) 2 3) = r; rw [show Equiv.swap (0 : Fin 5) 2 3 = 3 by decide]; rfl
              have he4 : e' 4 = s := by change f (Equiv.swap (0 : Fin 5) 2 4) = s; rw [show Equiv.swap (0 : Fin 5) 2 4 = 4 by decide]; rfl
              refine perm_m5_result B e' ?_
              exact solve_K5_T3a (B ∘ e') (hBinj.comp e'.injective) (fun a => hB3 (e' a))
                (fun a b hab => hBlin (e' a) (e' b) (e'.injective.ne hab))
                (fun a b hab => hK5 (e' a) (e' b) (e'.injective.ne hab))
                v0 p (by dsimp; rw [he0]; exact hvk) (by dsimp; rw [he1]; exact hvj) (by dsimp; rw [he2]; exact hvi)
                (by dsimp; rw [he3]; exact hv0_not_r) (by dsimp; rw [he4]; exact hv0_not_s)
                (by dsimp; rw [he0]; exact hpk) (by dsimp; rw [he3]; exact hpr) (by dsimp; rw [he4]; exact hps)
            · refine perm_m5_result B e ?_
              exact solve_K5_T3b (B ∘ e) (hBinj.comp e.injective) (fun a => hB3 (e a))
                (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab))
                (fun a b hab => hK5 (e a) (e b) (e.injective.ne hab))
                v0 p hvi hvj hvk hv0_not_r hv0_not_s hpr hps hpi hpj hpk
      · push_neg at h3
        exact solve_K5_T2 B hBinj hB3 hBlin hK5 (fun v i j k hij hik hjk ⟨hi, hj, hk⟩ => h3 v i j k hij hik hjk hi hj hk)

end K5Solver

section K23eSolver

lemma solve_K23e_subA {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h02 : Disjoint (B 0) (B 2)) (h12 : Disjoint (B 1) (B 2))
    (p34 : Fin n) (hp34_3 : p34 ∈ B 3) (hp34_4 : p34 ∈ B 4)
    (hp34_0 : p34 ∉ B 0) (hp34_1 : p34 ∉ B 1) (hp34_2 : p34 ∉ B 2)
    (h03 : (B 0 ∩ B 3).Nonempty) (h04 : (B 0 ∩ B 4).Nonempty)
    (h13 : (B 1 ∩ B 3).Nonempty) (h14 : (B 1 ∩ B 4).Nonempty)
    (h23 : (B 2 ∩ B 3).Nonempty) (h24 : (B 2 ∩ B 4).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1 ∪ B 2, B 3, B 4],
      ∀ v : Fin n, 3 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 5)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1 ∪ B 2, B 3, B 4]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, Matrix.cons_val_zero, Fin.zero_eta, mem_union, not_or]
      exact ⟨⟨hZ_notB v hv 0, hZ_notB v hv 1⟩, hZ_notB v hv 2⟩
    · simpa [S] using hZ_notB v hv 3
    · simpa [S] using hZ_notB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact hZ_notB z hz i hzE
  -- Key sizes: |B 3| >= 4, |B 4| >= 4, and for i in {0,1,2}, |B i \ (B 3 u B 4)| <= 1 when |B i| = 3!
  obtain ⟨p03, hp03⟩ := h03; obtain ⟨hp03_0, hp03_3⟩ := mem_inter.mp hp03
  obtain ⟨p04, hp04⟩ := h04; obtain ⟨hp04_0, hp04_4⟩ := mem_inter.mp hp04
  obtain ⟨p13, hp13⟩ := h13; obtain ⟨hp13_1, hp13_3⟩ := mem_inter.mp hp13
  obtain ⟨p14, hp14⟩ := h14; obtain ⟨hp14_1, hp14_4⟩ := mem_inter.mp hp14
  obtain ⟨p23, hp23⟩ := h23; obtain ⟨hp23_2, hp23_3⟩ := mem_inter.mp hp23
  obtain ⟨p24, hp24⟩ := h24; obtain ⟨hp24_2, hp24_4⟩ := mem_inter.mp hp24
  have hB3_ge4 : 4 ≤ (B 3).card := by
    have hsub : ({p03, p13, p23, p34} : Finset (Fin n)) ⊆ B 3 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h01' : p03 ≠ p13 := fun h => disjoint_left.mp h01 hp03_0 (h ▸ hp13_1)
    have h02' : p03 ≠ p23 := fun h => disjoint_left.mp h02 hp03_0 (h ▸ hp23_2)
    have h12' : p13 ≠ p23 := fun h => disjoint_left.mp h12 hp13_1 (h ▸ hp23_2)
    have h0p : p03 ≠ p34 := fun h => hp34_0 (h ▸ hp03_0)
    have h1p : p13 ≠ p34 := fun h => hp34_1 (h ▸ hp13_1)
    have h2p : p23 ≠ p34 := fun h => hp34_2 (h ▸ hp23_2)
    calc 4 = ({p03, p13, p23, p34} : Finset (Fin n)).card := by
          rw [card_insert_of_notMem (by simp [h01', h02', h0p]),
              card_insert_of_notMem (by simp [h12', h1p]),
              card_pair h2p]
      _ ≤ (B 3).card := card_le_card hsub
  have hB4_ge4 : 4 ≤ (B 4).card := by
    have hsub : ({p04, p14, p24, p34} : Finset (Fin n)) ⊆ B 4 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h01' : p04 ≠ p14 := fun h => disjoint_left.mp h01 hp04_0 (h ▸ hp14_1)
    have h02' : p04 ≠ p24 := fun h => disjoint_left.mp h02 hp04_0 (h ▸ hp24_2)
    have h12' : p14 ≠ p24 := fun h => disjoint_left.mp h12 hp14_1 (h ▸ hp24_2)
    have h0p : p04 ≠ p34 := fun h => hp34_0 (h ▸ hp04_0)
    have h1p : p14 ≠ p34 := fun h => hp34_1 (h ▸ hp14_1)
    have h2p : p24 ≠ p34 := fun h => hp34_2 (h ▸ hp24_2)
    calc 4 = ({p04, p14, p24, p34} : Finset (Fin n)).card := by
          rw [card_insert_of_notMem (by simp [h01', h02', h0p]),
              card_insert_of_notMem (by simp [h12', h1p]),
              card_pair h2p]
      _ ≤ (B 4).card := card_le_card hsub
  have hp034 : p03 ≠ p04 := fun h => hp34_0 (mem_inter_unique (hBlin 3 4 (by decide)) hp34_3 hp34_4 hp03_3 (h ▸ hp04_4) ▸ hp03_0)
  have hp134 : p13 ≠ p14 := fun h => hp34_1 (mem_inter_unique (hBlin 3 4 (by decide)) hp34_3 hp34_4 hp13_3 (h ▸ hp14_4) ▸ hp13_1)
  have hp234 : p23 ≠ p24 := fun h => hp34_2 (mem_inter_unique (hBlin 3 4 (by decide)) hp34_3 hp34_4 hp23_3 (h ▸ hp24_4) ▸ hp23_2)
  have hB0m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 3 (by decide))
  have hB1m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 3 (by decide))
  have hB0m4 : 2 ≤ (B 0 \ B 4).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 4 (by decide))
  have hB1m4 : 2 ≤ (B 1 \ B 4).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 4 (by decide))
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 4 (by decide))
  -- Step 1: cover Z with F1 such that F1 never touches B 1 in M 1, never touches B 0 u B 2 in M 2, and every edge hits Z!
  have hF1 : ∃ F1 : MatchFamily H_large S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0 ∪ B 2, ¬ isMatched F1 2 v) := by
    by_cases hz0 : Z.card = 0
    · refine ⟨emptyMF H_large S, ?_, by simp [emptyMF], by simp [emptyMF, isMatched], by simp [emptyMF, isMatched]⟩
      intro v hv; rw [card_eq_zero.mp hz0] at hv; exact (notMem_empty v hv).elim
    · by_cases hz1 : Z.card = 1
      · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
        have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
        obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (B 0 \ B 3).card)
        obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (B 1 \ B 4).card)
        have hw1_0 : w1 ∈ B 0 := (mem_sdiff.mp hw1).1; have hw1_3 : w1 ∉ B 3 := (mem_sdiff.mp hw1).2
        have hw2_1 : w2 ∈ B 1 := (mem_sdiff.mp hw2).1; have hw2_4 : w2 ∉ B 4 := (mem_sdiff.mp hw2).2
        have hp34_notZ : p34 ∉ Z := fun h => hZ_notB p34 h 3 hp34_3
        have hw1_notZ : w1 ∉ Z := fun h => hZ_notB w1 h 0 hw1_0
        have hw2_notZ : w2 ∉ Z := fun h => hZ_notB w2 h 1 hw2_1
        have hp34_notS0 : p34 ∉ S 0 := by simp [S, hp34_0, hp34_1, hp34_2]
        have hp34_ne_w1 : p34 ≠ w1 := fun h => hp34_0 (h ▸ hw1_0)
        have hp34_ne_w2 : p34 ≠ w2 := fun h => hp34_1 (h ▸ hw2_1)
        have hw1_ne_w2 : w1 ≠ w2 := fun h => disjoint_left.mp h01 hw1_0 (h ▸ hw2_1)
        let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, p34)], [(z0, w1)], [(z0, w2)] ]
        let F1 := mfOfPairs H_large S L
          (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;>
              exact ne_of_mem_notMem Z hz0Z (by assumption))
          (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;>
              exact hnot_H_Z z0 hz0Z _ E hE)
          (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
              · exact ⟨hZ_notS z0 hz0Z 0, hp34_notS0⟩
              · exact ⟨hZ_notS z0 hz0Z 1, by simpa [S] using hw1_3⟩
              · exact ⟨hZ_notS z0 hz0Z 2, by simpa [S] using hw2_4⟩)
          (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
          (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
                simp [L] at hp hq; subst hp; subst hq
                rw [pair_Z_nonZ_eq_iff hz0Z hz0Z (by assumption) (by assumption)] at heq
                first | exact hp34_ne_w1 heq.2 | exact hp34_ne_w1 heq.2.symm
                      | exact hp34_ne_w2 heq.2 | exact hp34_ne_w2 heq.2.symm
                      | exact hw1_ne_w2 heq.2 | exact hw1_ne_w2 heq.2.symm))
        refine ⟨F1, ?_, ?_, ?_, ?_⟩
        · intro v hv c; rw [hZeq, mem_singleton] at hv; subst hv
          rw [isMatched_mfOfPairs]; fin_cases c <;> simp [L]
        · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          have hp' := List.mem_toFinset.mp hp
          fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, hz0Z⟩
        · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
          simp [L] at hp; subst hp; rcases hv' with rfl | rfl
          · exact hZ_notB v hz0Z 1 hv
          · exact disjoint_left.mp h01 hw1_0 hv
        · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
          simp [L] at hp; subst hp; rcases hv' with rfl | rfl
          · rcases mem_union.mp hv with h | h; exact hZ_notB v hz0Z 0 h; exact hZ_notB v hz0Z 2 h
          · rcases mem_union.mp hv with h | h; exact disjoint_left.mp h01 h hw2_1; exact disjoint_left.mp h12 hw2_1 h
      · by_cases hz2 : Z.card = 2
        · obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
          have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
          have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
          obtain ⟨a1, b1, ha1, hb1, hab1⟩ := exists_two_of_card_ge_two hB0m3
          obtain ⟨a2, b2, ha2, hb2, hab2⟩ := exists_two_of_card_ge_two hB1m4
          have ha1_0 := (mem_sdiff.mp ha1).1; have ha1_3 := (mem_sdiff.mp ha1).2
          have hb1_0 := (mem_sdiff.mp hb1).1; have hb1_3 := (mem_sdiff.mp hb1).2
          have ha2_1 := (mem_sdiff.mp ha2).1; have ha2_4 := (mem_sdiff.mp ha2).2
          have hb2_1 := (mem_sdiff.mp hb2).1; have hb2_4 := (mem_sdiff.mp hb2).2
          have h1notZ : ∀ x ∈ B 0, x ∉ Z := fun x hx hZ => hZ_notB x hZ 0 hx
          have h2notZ : ∀ x ∈ B 1, x ∉ Z := fun x hx hZ => hZ_notB x hZ 1 hx
          have hdisj01_ne : ∀ x ∈ B 0, ∀ y ∈ B 1, x ≠ y := fun x hx y hy h => disjoint_left.mp h01 hx (h ▸ hy)
          let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
          let F1 := mfOfPairs H_large S L
            (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
                · exact hz01
                · exact ne_of_mem_notMem Z hz0Z (h1notZ a1 ha1_0)
                · exact ne_of_mem_notMem Z hz1Z (h1notZ b1 hb1_0)
                · exact ne_of_mem_notMem Z hz0Z (h2notZ a2 ha2_1)
                · exact ne_of_mem_notMem Z hz1Z (h2notZ b2 hb2_1))
            (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
                first | exact hnot_H_Z z0 hz0Z _ E hE | exact hnot_H_Z z1 hz1Z _ E hE)
            (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
                · exact ⟨hZ_notS z0 hz0Z 0, hZ_notS z1 hz1Z 0⟩
                · exact ⟨hZ_notS z0 hz0Z 1, by simpa [S] using ha1_3⟩
                · exact ⟨hZ_notS z1 hz1Z 1, by simpa [S] using hb1_3⟩
                · exact ⟨hZ_notS z0 hz0Z 2, by simpa [S] using ha2_4⟩
                · exact ⟨hZ_notS z1 hz1Z 2, by simpa [S] using hb2_4⟩)
            (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
                rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
                  apply pair_disj_of_ne <;> first
                    | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
                    | exact ne_of_mem_notMem Z (by assumption) (h1notZ _ (by assumption))
                    | exact ne_of_notMem_mem Z (h1notZ _ (by assumption)) (by assumption)
                    | exact ne_of_mem_notMem Z (by assumption) (h2notZ _ (by assumption))
                    | exact ne_of_notMem_mem Z (h2notZ _ (by assumption)) (by assumption)))
            (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
                  simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                  all_goals first
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h1notZ _ (by assumption)) heq
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h1notZ _ (by assumption)) heq.symm
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h2notZ _ (by assumption)) heq
                    | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (h2notZ _ (by assumption)) heq.symm
                    | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (h1notZ _ (by assumption)) (h2notZ _ (by assumption))] at heq
                       exact hdisj01_ne _ (by assumption) _ (by assumption) heq.2)
                    | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (h2notZ _ (by assumption)) (h1notZ _ (by assumption))] at heq
                       exact hdisj01_ne _ (by assumption) _ (by assumption) heq.2.symm)))
          refine ⟨F1, ?_, ?_, ?_, ?_⟩
          · intro v hv c; rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv
            rw [isMatched_mfOfPairs]; rcases hv with rfl | rfl <;> fin_cases c <;> simp [L]
          · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
            have hp' := List.mem_toFinset.mp hp
            fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
              first | exact ⟨z0, mem_insert_self _ _, hz0Z⟩ | exact ⟨z1, mem_insert_self _ _, hz1Z⟩
          · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
            simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact hZ_notB v hz0Z 1 hv
            · exact disjoint_left.mp h01 ha1_0 hv
            · exact hZ_notB v hz1Z 1 hv
            · exact disjoint_left.mp h01 hb1_0 hv
          · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
            simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
            · rcases mem_union.mp hv with h | h; exact hZ_notB v hz0Z 0 h; exact hZ_notB v hz0Z 2 h
            · rcases mem_union.mp hv with h | h; exact disjoint_left.mp h01 h ha2_1; exact disjoint_left.mp h12 ha2_1 h
            · rcases mem_union.mp hv with h | h; exact hZ_notB v hz1Z 0 h; exact hZ_notB v hz1Z 2 h
            · rcases mem_union.mp hv with h | h; exact disjoint_left.mp h01 h hb2_1; exact disjoint_left.mp h12 hb2_1 h
        · -- |Z| >= 3: circleZFamily with w = ![p34, w1, w2]!
          obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (B 0 \ B 3).card)
          obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (B 1 \ B 4).card)
          have hw1_0 := (mem_sdiff.mp hw1).1; have hw1_3 := (mem_sdiff.mp hw1).2
          have hw2_1 := (mem_sdiff.mp hw2).1; have hw2_4 := (mem_sdiff.mp hw2).2
          let w : Fin 3 → Fin n := ![p34, w1, w2]
          have hZ_disj_B : ∀ X ∈ H_large, Disjoint Z X := by
            intro X hX; obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact disjoint_left.mpr (fun v hv => hZ_notB v hv i)
          have hZ_disj_S : ∀ c : Fin 3, Disjoint Z (S c) := fun c => disjoint_left.mpr (fun v hv => hZ_notS v hv c)
          have hw_notZ : ∀ c : Fin 3, w c ∉ Z := fun c h => by
            fin_cases c
            · exact hZ_notB p34 h 3 hp34_3
            · exact hZ_notB w1 h 0 hw1_0
            · exact hZ_notB w2 h 1 hw2_1
          have hw_notS : ∀ c : Fin 3, w c ∉ S c := fun c => by
            fin_cases c
            · simp [w, S, hp34_0, hp34_1, hp34_2]
            · simpa [w, S] using hw1_3
            · simpa [w, S] using hw2_4
          have hbig : (Z.card % 2 = 1 ∧ 3 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 3 + 1 ≤ Z.card) := by omega
          obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
          refine ⟨FZ, hFZ_cov, hFZ_hit, ?_, ?_⟩
          · intro v hv hm
            have hvZ : v ∉ Z := fun h => hZ_notB v h 1 hv
            have heq := (hFZ_only 1 v hvZ hm).2
            dsimp [w] at heq; subst heq; exact disjoint_left.mp h01 hw1_0 hv
          · intro v hv hm
            have hvZ : v ∉ Z := fun h => by
              rcases mem_union.mp hv with h0 | h2; exact hZ_notB v h 0 h0; exact hZ_notB v h 2 h2
            have heq := (hFZ_only 2 v hvZ hm).2
            dsimp [w] at heq; subst heq
            rcases mem_union.mp hv with h0 | h2; exact disjoint_left.mp h01 h0 hw2_1; exact disjoint_left.mp h12 hw2_1 h2
  obtain ⟨F1, hF1_Z, hF1_hitZ, hF1_noB1, hF1_noB02⟩ := hF1
  -- Step 2: define U0, U1, U2 (the ONLY vertices in V_S needing cov >= 1!)
  let U0 : Finset (Fin n) := (if (B 0).card = 3 then B 0 \ (B 3 ∪ B 4) else ∅).filter (fun v => cov F1 v = 0)
  let U1 : Finset (Fin n) := (if (B 1).card = 3 then B 1 \ (B 3 ∪ B 4) else ∅).filter (fun v => cov F1 v = 0)
  let U2 : Finset (Fin n) := (if (B 2).card = 3 then B 2 \ (B 3 ∪ B 4) else ∅).filter (fun v => cov F1 v = 0)
  have hU_card1 : ∀ (i : Fin 5) (a b : Fin n), a ∈ B i → b ∈ B i → a ∈ B 3 → b ∈ B 4 → a ≠ b →
      ((if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).filter (fun v => cov F1 v = 0)).card ≤ 1 := by
    intro i a b ha hb ha3 hb4 hab
    calc ((if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).filter (fun v => cov F1 v = 0)).card
        ≤ (if (B i).card = 3 then B i \ (B 3 ∪ B 4) else ∅).card := card_le_card (filter_subset _ _)
      _ ≤ 1 := by
        split_ifs with h3
        · have hsub : ({a, b} : Finset (Fin n)) ⊆ B i ∩ (B 3 ∪ B 4) := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_inter.mpr ⟨ha, mem_union_left _ ha3⟩
            · exact mem_inter.mpr ⟨hb, mem_union_right _ hb4⟩
          have h2 : 2 ≤ (B i ∩ (B 3 ∪ B 4)).card := by rw [← card_pair hab]; exact card_le_card hsub
          have := Finset.card_sdiff_add_card_inter (B i) (B 3 ∪ B 4); omega
        · simp
  have hU0_le1 : U0.card ≤ 1 := hU_card1 0 p03 p04 hp03_0 hp04_0 hp03_3 hp04_4 hp034
  have hU1_le1 : U1.card ≤ 1 := hU_card1 1 p13 p14 hp13_1 hp14_1 hp13_3 hp14_4 hp134
  have hU2_le1 : U2.card ≤ 1 := hU_card1 2 p23 p24 hp23_2 hp24_2 hp23_3 hp24_4 hp234
  have hU0_sub : ∀ u ∈ U0, u ∈ B 0 ∧ u ∉ B 1 ∧ u ∉ B 2 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; obtain ⟨hu', hc0⟩ := mem_filter.mp hu
    split_ifs at hu' with h3
    · obtain ⟨h0, h34⟩ := mem_sdiff.mp hu'; simp only [mem_union, not_or] at h34
      refine ⟨h0, disjoint_left.mp h01 h0, disjoint_left.mp h02 h0, h34.1, h34.2, fun c hm => ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (notMem_empty u hu').elim
  have hU1_sub : ∀ u ∈ U1, u ∈ B 1 ∧ u ∉ B 0 ∧ u ∉ B 2 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; obtain ⟨hu', hc0⟩ := mem_filter.mp hu
    split_ifs at hu' with h3
    · obtain ⟨h1, h34⟩ := mem_sdiff.mp hu'; simp only [mem_union, not_or] at h34
      refine ⟨h1, disjoint_right.mp h01 h1, disjoint_left.mp h12 h1, h34.1, h34.2, fun c hm => ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (notMem_empty u hu').elim
  have hU2_sub : ∀ u ∈ U2, u ∈ B 2 ∧ u ∉ B 0 ∧ u ∉ B 1 ∧ u ∉ B 3 ∧ u ∉ B 4 ∧ ∀ c, ¬ isMatched F1 c u := by
    intro u hu; obtain ⟨hu', hc0⟩ := mem_filter.mp hu
    split_ifs at hu' with h3
    · obtain ⟨h2, h34⟩ := mem_sdiff.mp hu'; simp only [mem_union, not_or] at h34
      refine ⟨h2, disjoint_right.mp h02 h2, disjoint_right.mp h12 h2, h34.1, h34.2, fun c hm => ?_⟩
      have := cov_ge_of_isMatched_one c hm; omega
    · exact (notMem_empty u hu').elim
  -- Step 2a: Match U0 into B 1 \ B 3 in color 1!
  obtain ⟨F2, h2_mono, h2_cov, h2_other, h2_only, h2_edges, _⟩ :=
    matchInto F1 1 U0 (B 1 \ B 3)
      (disjoint_left.mpr fun u hu hv => (hU0_sub u hu).2.1 (mem_sdiff.mp hv).1)
      (fun u hu v hv X hX ⟨huX, hvX⟩ => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hX; have hU := hU0_sub u hu; have hv1 := (mem_sdiff.mp hv).1
        fin_cases k
        · exact disjoint_left.mp h01 hvX hv1
        · exact hU.2.1 huX
        · exact hU.2.2.1 huX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (fun u hu => by simpa [S] using (hU0_sub u hu).2.2.2.1)
      (fun v hv => by simpa [S] using (mem_sdiff.mp hv).2)
      (fun u hu => (hU0_sub u hu).2.2.2.2.2 1)
      (fun u hu _ _ c' he => (hU0_sub u hu).2.2.2.2.2 c' ⟨_, he, by simp⟩)
      (by have : (B 1 \ B 3).filter (fun v => ¬ isMatched F1 1 v) = B 1 \ B 3 :=
            filter_true_of_mem fun v hv => hF1_noB1 v (mem_sdiff.mp hv).1
          rw [this]; omega)
  -- Step 2b: Match U1 into (B 2 \ B 4) \ U2 in color 2!
  let P1 : Finset (Fin n) := (B 2 \ B 4) \ U2
  have hP1_free : (P1.filter (fun v => ¬ isMatched F2 2 v)) = P1 :=
    filter_true_of_mem fun v hv hm =>
      hF1_noB02 v (mem_union_right _ (mem_sdiff.mp (mem_sdiff.mp hv).1).1) ((h2_other 2 v (by decide)).mp hm)
  have hP1_card : U1.card ≤ P1.card := by
    have hU2_sub24 : U2 ⊆ B 2 \ B 4 := fun x hx => mem_sdiff.mpr ⟨(hU2_sub x hx).1, (hU2_sub x hx).2.2.2.2.1⟩
    rw [show P1.card = (B 2 \ B 4).card - U2.card from card_sdiff_of_subset hU2_sub24]; omega
  obtain ⟨F3, h3_mono, h3_cov, h3_other, h3_only, h3_edges, _⟩ :=
    matchInto F2 2 U1 P1
      (disjoint_left.mpr fun u hu hv => (hU1_sub u hu).2.2.1 (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
      (fun u hu v hv X hX ⟨huX, hvX⟩ => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hX; have hU := hU1_sub u hu
        have hv2 := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
        fin_cases k
        · exact hU.2.1 huX
        · exact disjoint_left.mp h12 hvX hv2
        · exact hU.2.2.1 huX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (fun u hu => by simpa [S] using (hU1_sub u hu).2.2.2.2.1)
      (fun v hv => by simpa [S] using (mem_sdiff.mp (mem_sdiff.mp hv).1).2)
      (fun u hu hm => (hU1_sub u hu).2.2.2.2.2 2 ((h2_other 2 u (by decide)).mp hm))
      (fun u hu v hv c' he => by
        rcases h2_edges c' _ he with h1 | ⟨_, u0, hu0, v0, hv0, heq⟩
        · exact (hU1_sub u hu).2.2.2.2.2 c' ⟨_, h1, by simp⟩
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hU0_sub u hu0).2.1 (hU1_sub u hu).1
          · exact disjoint_left.mp h02 (hU0_sub v hu0).1 (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
      (by rw [hP1_free]; exact hP1_card)
  -- Step 2c: Match U2 into B 0 \ B 4 in color 2!
  have hB0m4_free : (B 0 \ B 4).filter (fun v => ¬ isMatched F3 2 v) = B 0 \ B 4 :=
    filter_true_of_mem fun v hv hm => by
      rcases h3_only v hm with h2 | hU1' | hP1'
      · exact hF1_noB02 v (mem_union_left _ (mem_sdiff.mp hv).1) ((h2_other 2 v (by decide)).mp h2)
      · exact (hU1_sub v hU1').2.1 (mem_sdiff.mp hv).1
      · exact disjoint_left.mp h02 (mem_sdiff.mp hv).1 (mem_sdiff.mp (mem_sdiff.mp hP1').1).1
  obtain ⟨F4, h4_mono, h4_cov, _, _, _, _⟩ :=
    matchInto F3 2 U2 (B 0 \ B 4)
      (disjoint_left.mpr fun u hu hv => (hU2_sub u hu).2.1 (mem_sdiff.mp hv).1)
      (fun u hu v hv X hX ⟨huX, hvX⟩ => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hX; have hU := hU2_sub u hu; have hv0 := (mem_sdiff.mp hv).1
        fin_cases k
        · exact hU.2.1 huX
        · exact hU.2.2.1 huX
        · exact disjoint_left.mp h02 hv0 hvX
        · exact hU.2.2.2.1 huX
        · exact hU.2.2.2.2.1 huX)
      (fun u hu => by simpa [S] using (hU2_sub u hu).2.2.2.2.1)
      (fun v hv => by simpa [S] using (mem_sdiff.mp hv).2)
      (fun u hu hm => by
        rcases h3_only u hm with h2 | hU1' | hP1'
        · exact (hU2_sub u hu).2.2.2.2.2 2 ((h2_other 2 u (by decide)).mp h2)
        · exact (hU1_sub u hU1').2.2.1 (hU2_sub u hu).1
        · exact (mem_sdiff.mp hP1').2 hu)
      (fun u hu v hv c' he => by
        rcases h3_edges c' _ he with h2 | ⟨_, u1, hu1, v1, hv1, heq⟩
        · rcases h2_edges c' _ h2 with h1 | ⟨_, u0, hu0, v0, hv0, heq⟩
          · exact (hU2_sub u hu).2.2.2.2.2 c' ⟨_, h1, by simp⟩
          · rw [pair_ne_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hU0_sub u hu0).2.2.1 (hU2_sub u hu).1
            · exact disjoint_left.mp h12 (mem_sdiff.mp hv0).1 (hU2_sub u hu).1
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hU1_sub u hu1).2.2.1 (hU2_sub u hu).1
          · exact (mem_sdiff.mp hv1).2 hu)
      (by rw [hB0m4_free]; omega)
  -- Final verification for all v : Fin n!
  refine ⟨F4, fun v => ?_⟩
  rw [sum_deg_five B hBinj v]
  have hmono14 : ∀ c x, isMatched F1 c x → isMatched F4 c x := fun c x h =>
    h4_mono c x (h3_mono c x (h2_mono c x h))
  have hcov_mono : cov F1 v ≤ cov F4 v := by
    unfold cov; apply card_le_card; intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact hmono14 c v hc
  by_cases hvZ : v ∈ Z
  · have hcov3 : cov F4 v = 3 := cov_eq_m_of_forall (fun c => hmono14 c v (hF1_Z v hvZ c))
    omega
  · have hvVS : ∃ i : Fin 5, v ∈ B i := by
      by_contra hnone; push_neg at hnone
      apply hvZ; refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
      simp only [mem_union, not_or]
      exact ⟨⟨⟨⟨hnone 0, hnone 1⟩, hnone 2⟩, hnone 3⟩, hnone 4⟩
    obtain ⟨i, hvi⟩ := hvVS
    by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
    · obtain ⟨j, hji, hvj⟩ := htwo
      have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
    · push_neg at htwo
      have h1 := sum_deg_five_ge_one_block B v i hvi
      by_cases h4 : 4 ≤ (B i).card
      · omega
      · have h3 : (B i).card = 3 := by have := hB3 i; omega
        by_cases hc0 : cov F1 v = 0
        · fin_cases i
          · change (B 0).card = 3 at h3; change v ∈ B 0 at hvi; change (B 0).card - 1 ≤ _ at h1
            have hvU0 : v ∈ U0 := mem_filter.mpr ⟨by
              rw [if_pos h3]
              exact mem_sdiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_mono 1 v (h3_mono 1 v (h2_cov v hvU0))
            have := cov_ge_of_isMatched_one 1 hm; omega
          · change (B 1).card = 3 at h3; change v ∈ B 1 at hvi; change (B 1).card - 1 ≤ _ at h1
            have hvU1 : v ∈ U1 := mem_filter.mpr ⟨by
              rw [if_pos h3]
              exact mem_sdiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_mono 2 v (h3_cov v hvU1)
            have := cov_ge_of_isMatched_one 2 hm; omega
          · change (B 2).card = 3 at h3; change v ∈ B 2 at hvi; change (B 2).card - 1 ≤ _ at h1
            have hvU2 : v ∈ U2 := mem_filter.mpr ⟨by
              rw [if_pos h3]
              exact mem_sdiff.mpr ⟨hvi, by simp [htwo 3 (by decide), htwo 4 (by decide)]⟩, hc0⟩
            have hm := h4_cov v hvU2
            have := cov_ge_of_isMatched_one 2 hm; omega
          · change (B 3).card = 3 at h3; omega
          · change (B 4).card = 3 at h3; omega
        · omega

end K23eSolver

section TwoDisjointM3

private lemma pick_two_priority {α : Type*} [DecidableEq α] (P Q : Finset α)
    (hdisj : Disjoint P Q) (hcard : 2 ≤ P.card + Q.card) :
    ∃ a b : α, a ≠ b ∧ a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧
      (P.card ≤ 2 → ∀ x ∈ P, x = a ∨ x = b) ∧
      (2 ≤ P.card → a ∈ P ∧ b ∈ P) ∧
      (P.card = 1 → (a ∈ P ∧ b ∈ Q) ∨ (b ∈ P ∧ a ∈ Q)) := by
  by_cases h2 : 2 ≤ P.card
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_two_of_card_ge_two h2
    refine ⟨a, b, hab, mem_union_left _ ha, mem_union_left _ hb, ?_, fun _ => ⟨ha, hb⟩, fun h => by omega⟩
    intro hle x hx
    have hpeq : P = {a, b} := by
      symm; apply eq_of_subset_of_card_le
      · exact insert_subset ha (singleton_subset_iff.mpr hb)
      · rw [card_pair hab]; omega
    rw [hpeq] at hx; simpa using hx
  · by_cases h1 : P.card = 1
    · obtain ⟨a, hPeq⟩ := card_eq_one.mp h1
      have ha : a ∈ P := hPeq ▸ mem_singleton_self a
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Q.card)
      have hab : a ≠ b := fun h => disjoint_left.mp hdisj ha (h ▸ hb)
      refine ⟨a, b, hab, mem_union_left _ ha, mem_union_right _ hb, ?_, fun h => by omega, fun _ => Or.inl ⟨ha, hb⟩⟩
      intro _ x hx; rw [hPeq, mem_singleton] at hx; exact Or.inl hx
    · have h0 : P = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨a, b, ha, hb, hab⟩ := exists_two_of_card_ge_two (by omega : 2 ≤ Q.card)
      refine ⟨a, b, hab, mem_union_right _ ha, mem_union_right _ hb, ?_, fun h => by omega, fun h => by omega⟩
      intro _ x hx; rw [h0] at hx; exact (notMem_empty x hx).elim

private lemma two_disj_sdiff_pair_identity {α : Type*} [DecidableEq α]
    (B0 B1 B2 B3 B4 : Finset α)
    (h01 : Disjoint B0 B1) (h23 : Disjoint B2 B3)
    (hB3_2 : 3 ≤ B2.card) (hB3_3 : 3 ≤ B3.card)
    (hl20 : (B2 ∩ B0).card ≤ 1) (hl21 : (B2 ∩ B1).card ≤ 1)
    (hl30 : (B3 ∩ B0).card ≤ 1) (hl31 : (B3 ∩ B1).card ≤ 1) :
    2 + (B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3)).card ≤
      ((B2 ∪ B3) \ (B0 ∪ B1 ∪ B4)).card + (B4 ∩ (B2 ∪ B3)).card := by
  have hsingle : ∀ (C : Finset α), 3 ≤ C.card → (C ∩ B0).card ≤ 1 → (C ∩ B1).card ≤ 1 →
      1 + (C ∩ (B0 ∪ B1) ∩ B4).card ≤ (C \ (B0 ∪ B1 ∪ B4)).card + (C ∩ B4).card := by
    intro C hC hl0 hl1
    have h1 := Finset.card_sdiff_add_card_inter C (B0 ∪ B1 ∪ B4)
    have h2 : C ∩ (B0 ∪ B1 ∪ B4) = (C ∩ (B0 ∪ B1)) ∪ (C ∩ B4) := inter_union_distrib_left C (B0 ∪ B1) B4
    have h3 := card_union_add_card_inter (C ∩ (B0 ∪ B1)) (C ∩ B4)
    have h4 : (C ∩ (B0 ∪ B1)) ∩ (C ∩ B4) = C ∩ (B0 ∪ B1) ∩ B4 := by ext x; simp; tauto
    have h5 : (C ∩ (B0 ∪ B1)).card ≤ 2 := by
      rw [inter_union_distrib_left]; have := card_union_le (C ∩ B0) (C ∩ B1); omega
    rw [h2] at h1; rw [h4] at h3; omega
  have hC2 := hsingle B2 hB3_2 hl20 hl21
  have hC3 := hsingle B3 hB3_3 hl30 hl31
  have hP0 : ((B2 ∪ B3) \ (B0 ∪ B1 ∪ B4)).card =
      (B2 \ (B0 ∪ B1 ∪ B4)).card + (B3 \ (B0 ∪ B1 ∪ B4)).card := by
    rw [union_sdiff_distrib, card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset h23)]
  have hS : (B4 ∩ (B2 ∪ B3)).card = (B2 ∩ B4).card + (B3 ∩ B4).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h23),
        inter_comm B4 B2, inter_comm B4 B3]
  have hT : (B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3)).card =
      (B2 ∩ (B0 ∪ B1) ∩ B4).card + (B3 ∩ (B0 ∪ B1) ∩ B4).card := by
    have heq : B4 ∩ (B0 ∪ B1) ∩ (B2 ∪ B3) = (B2 ∩ (B0 ∪ B1) ∩ B4) ∪ (B3 ∩ (B0 ∪ B1) ∩ B4) := by
      ext x; simp; tauto
    have hdisj : Disjoint (B2 ∩ (B0 ∪ B1) ∩ B4) (B3 ∩ (B0 ∪ B1) ∩ B4) :=
      Disjoint.mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left) h23
    rw [heq, card_union_of_disjoint hdisj]
  omega

private lemma two_disj_Q2_identity {α : Type*} [DecidableEq α]
    (Bi B2 B3 B4 : Finset α)
    (h23 : Disjoint B2 B3) (hBi3 : Bi.card = 3) (hB2_3 : 3 ≤ B2.card) (hB3_3 : 3 ≤ B3.card) :
    (Bi \ (B2 ∪ B3 ∪ B4)).card + 3 ≤ ((B2 ∪ B3) \ (Bi ∪ B4)).card + (B4 ∩ (B2 ∪ B3)).card := by
  have hAi := Finset.card_sdiff_add_card_inter Bi (B2 ∪ B3 ∪ B4)
  have hAi2 : Bi ∩ (B2 ∪ B3 ∪ B4) = (Bi ∩ (B2 ∪ B3)) ∪ (Bi ∩ B4) := inter_union_distrib_left Bi (B2 ∪ B3) B4
  have hAi3 := card_union_add_card_inter (Bi ∩ (B2 ∪ B3)) (Bi ∩ B4)
  have hAi4 : (Bi ∩ (B2 ∪ B3)) ∩ (Bi ∩ B4) = Bi ∩ (B2 ∪ B3) ∩ B4 := by ext x; simp; tauto
  have hsingle : ∀ (C : Finset α), 3 ≤ C.card →
      3 + (C ∩ Bi ∩ B4).card ≤ (C \ (Bi ∪ B4)).card + (C ∩ Bi).card + (C ∩ B4).card := by
    intro C hC
    have h1 := Finset.card_sdiff_add_card_inter C (Bi ∪ B4)
    have h2 : C ∩ (Bi ∪ B4) = (C ∩ Bi) ∪ (C ∩ B4) := inter_union_distrib_left C Bi B4
    have h3 := card_union_add_card_inter (C ∩ Bi) (C ∩ B4)
    have h4 : (C ∩ Bi) ∩ (C ∩ B4) = C ∩ Bi ∩ B4 := by ext x; simp; tauto
    rw [h2] at h1; rw [h4] at h3; omega
  have hC2 := hsingle B2 hB2_3
  have hC3 := hsingle B3 hB3_3
  have hQ2 : ((B2 ∪ B3) \ (Bi ∪ B4)).card = (B2 \ (Bi ∪ B4)).card + (B3 \ (Bi ∪ B4)).card := by
    rw [union_sdiff_distrib, card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset h23)]
  have hI : (Bi ∩ (B2 ∪ B3)).card = (B2 ∩ Bi).card + (B3 ∩ Bi).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h23),
        inter_comm Bi B2, inter_comm Bi B3]
  have hS : (B4 ∩ (B2 ∪ B3)).card = (B2 ∩ B4).card + (B3 ∩ B4).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h23),
        inter_comm B4 B2, inter_comm B4 B3]
  have hT : (Bi ∩ (B2 ∪ B3) ∩ B4).card = (B2 ∩ Bi ∩ B4).card + (B3 ∩ Bi ∩ B4).card := by
    have heq : Bi ∩ (B2 ∪ B3) ∩ B4 = (B2 ∩ Bi ∩ B4) ∪ (B3 ∩ Bi ∩ B4) := by ext x; simp; tauto
    have hdisj : Disjoint (B2 ∩ Bi ∩ B4) (B3 ∩ Bi ∩ B4) :=
      Disjoint.mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left) h23
    rw [heq, card_union_of_disjoint hdisj]
  rw [hAi2] at hAi; rw [hAi4] at hAi3
  omega

private lemma two_disj_z2_mf {n : ℕ} (H_large : Finset (Finset (Fin n))) (S : Fin 3 → Finset (Fin n))
    (Z : Finset (Fin n)) (z0 z1 a1 b1 a2 b2 : Fin n)
    (hz01 : z0 ≠ z1) (hab1 : a1 ≠ b1) (hab2 : a2 ≠ b2)
    (hz0Z : z0 ∈ Z) (hz1Z : z1 ∈ Z)
    (ha1Z : a1 ∉ Z) (hb1Z : b1 ∉ Z) (ha2Z : a2 ∉ Z) (hb2Z : b2 ∉ Z)
    (hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c)
    (ha1S : a1 ∉ S 1) (hb1S : b1 ∉ S 1) (ha2S : a2 ∉ S 2) (hb2S : b2 ∉ S 2)
    (ha2_ne1 : a2 ≠ a1 ∧ a2 ≠ b1) (hb2_ne1 : b2 ≠ a1 ∧ b2 ≠ b1)
    (hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E)) :
    ∃ F1 : MatchFamily H_large S,
      (∀ v, isMatched F1 0 v ↔ v = z0 ∨ v = z1) ∧
      (∀ v, isMatched F1 1 v ↔ v = z0 ∨ v = a1 ∨ v = z1 ∨ v = b1) ∧
      (∀ v, isMatched F1 2 v ↔ v = z0 ∨ v = a2 ∨ v = z1 ∨ v = b2) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) := by
  let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
  let F1 := mfOfPairs H_large S L
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact hz01
        · exact ne_of_mem_notMem Z hz0Z ha1Z
        · exact ne_of_mem_notMem Z hz1Z hb1Z
        · exact ne_of_mem_notMem Z hz0Z ha2Z
        · exact ne_of_mem_notMem Z hz1Z hb2Z)
    (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
        first | exact hnot_H_Z z0 hz0Z _ E hE | exact hnot_H_Z z1 hz1Z _ E hE)
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact ⟨hZ_notS z0 hz0Z 0, hZ_notS z1 hz1Z 0⟩
        · exact ⟨hZ_notS z0 hz0Z 1, ha1S⟩
        · exact ⟨hZ_notS z1 hz1Z 1, hb1S⟩
        · exact ⟨hZ_notS z0 hz0Z 2, ha2S⟩
        · exact ⟨hZ_notS z1 hz1Z 2, hb2S⟩)
    (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
          apply pair_disj_of_ne <;> first
            | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
            | exact ne_of_mem_notMem Z (by assumption) (by assumption)
            | exact ne_of_notMem_mem Z (by assumption) (by assumption)))
    (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
          simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          all_goals first
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (by assumption) heq
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (by assumption) heq.symm
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (by assumption) (by assumption)] at heq
               first | exact ha2_ne1.1 heq.2.symm | exact ha2_ne1.2 heq.2.symm
                     | exact hb2_ne1.1 heq.2.symm | exact hb2_ne1.2 heq.2.symm
                     | exact ha2_ne1.1 heq.2 | exact ha2_ne1.2 heq.2
                     | exact hb2_ne1.1 heq.2 | exact hb2_ne1.2 heq.2)))
  refine ⟨F1, ?_, ?_, ?_, ?_⟩
  · intro v; rw [isMatched_mfOfPairs]; simp [L]
  · intro v; rw [isMatched_mfOfPairs]; simp [L]; tauto
  · intro v; rw [isMatched_mfOfPairs]; simp [L]; tauto
  · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have hp' := List.mem_toFinset.mp hp; fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
      first | exact ⟨z0, mem_insert_self _ _, hz0Z⟩ | exact ⟨z1, mem_insert_self _ _, hz1Z⟩

private lemma two_disj_step1_z2 {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3))
    (hz2 : (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)).card = 2) :
    let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 5)).image B
    let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
    let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
    let A : Fin 5 → Finset (Fin n) :=
      ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
        B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
    let X : Fin 5 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
    ∃ F1 : MatchFamily H_large S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      ((X 4).filter (fun v => cov F1 v = 0)).card ≤
        (((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched F1 0 v)).card +
        (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched F1 1 v)).card ∧
      ((∀ i : Fin 5, (i = 0 ∨ i = 1) → ((X i).filter (fun v => cov F1 v = 0)).Nonempty →
          (((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 1) ∧
       (∀ i : Fin 5, (i = 2 ∨ i = 3) → ((X i).filter (fun v => cov F1 v = 0)).Nonempty →
          (((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 1 ∨
          ((((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
           (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧
           ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)))) := by
  intro H_large S Z A X
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · change v ∉ B 0 ∪ B 1; simp only [mem_union, not_or]; exact ⟨hZ_notB v hv 0, hZ_notB v hv 1⟩
    · change v ∉ B 2 ∪ B 3; simp only [mem_union, not_or]; exact ⟨hZ_notB v hv 2, hZ_notB v hv 3⟩
    · change v ∉ B 4; exact hZ_notB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact hZ_notB z hz i hzE
  have hB0m23 : 1 ≤ (B 0 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 0) (B 2) (B 3); have := hB3 0
    have := hBlin 0 2 (by decide); have := hBlin 0 3 (by decide); omega
  have hB1m23 : 1 ≤ (B 1 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 1) (B 2) (B 3); have := hB3 1
    have := hBlin 1 2 (by decide); have := hBlin 1 3 (by decide); omega
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 4 (by decide))
  have hB3m4 : 2 ≤ (B 3 \ B 4).card := card_sdiff_pair_ge (hB3 3) (hBlin 3 4 (by decide))
  have hP01_ge : (X 4).Nonempty → (X 4).card + 1 ≤
      ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).card + ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card := by
    intro hne
    have hB4_3 : (B 4).card = 3 := by
      obtain ⟨x, hx⟩ := hne; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
    have hX4eq : X 4 = A 4 := by dsimp only [X]; rw [if_pos hB4_3]
    have h1 := two_disj_sdiff_pair_identity (B 0) (B 1) (B 2) (B 3) (B 4) h01 h23 (hB3 2) (hB3 3)
      (hBlin 2 0 (by decide)) (hBlin 2 1 (by decide)) (hBlin 3 0 (by decide)) (hBlin 3 1 (by decide))
    have h2 := two_disj_sdiff_pair_identity (B 2) (B 3) (B 0) (B 1) (B 4) h23 h01 (hB3 0) (hB3 1)
      (hBlin 0 2 (by decide)) (hBlin 0 3 (by decide)) (hBlin 1 2 (by decide)) (hBlin 1 3 (by decide))
    have ht_eq : (B 4 ∩ (B 2 ∪ B 3) ∩ (B 0 ∪ B 1)).card = (B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3)).card := by
      congr 1; ext x; simp; tauto
    have hA4 := Finset.card_sdiff_add_card_inter (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
    have hA4_u : B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) = (B 4 ∩ (B 0 ∪ B 1)) ∪ (B 4 ∩ (B 2 ∪ B 3)) := by
      ext x; simp; tauto
    have hA4_c := card_union_add_card_inter (B 4 ∩ (B 0 ∪ B 1)) (B 4 ∩ (B 2 ∪ B 3))
    have hA4_i : (B 4 ∩ (B 0 ∪ B 1)) ∩ (B 4 ∩ (B 2 ∪ B 3)) = B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3) := by
      ext x; simp; tauto
    rw [hA4_u] at hA4; rw [hA4_i] at hA4_c; rw [hX4eq]
    change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card + 1 ≤ _
    omega
  have hX4_sub_A4 : X 4 ⊆ A 4 := by dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA4_notB : ∀ x ∈ A 4, x ∈ B 4 ∧ x ∉ B 0 ∧ x ∉ B 1 ∧ x ∉ B 2 ∧ x ∉ B 3 := by
    intro x hx; change x ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hx
    simp only [mem_sdiff, mem_union, not_or] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
  change Z = {z0, z1} at hZeq
  have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
  have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
  let Q1_pool : Finset (Fin n) := (B 0 ∪ B 1) \ (B 2 ∪ B 3)
  have hQ1_ge2 : 2 ≤ Q1_pool.card := by
    have heq : Q1_pool = (B 0 \ (B 2 ∪ B 3)) ∪ (B 1 \ (B 2 ∪ B 3)) := union_sdiff_distrib (B 0) (B 1) (B 2 ∪ B 3)
    rw [heq, card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset h01)]; omega
  have hX4_disj_Q1 : Disjoint (X 4) Q1_pool := disjoint_left.mpr fun x hx hq => by
    have hA := hA4_notB x (hX4_sub_A4 hx)
    rcases mem_union.mp (mem_sdiff.mp hq).1 with h0 | h1; exact hA.2.1 h0; exact hA.2.2.1 h1
  obtain ⟨a1, b1, hab1, ha1_m, hb1_m, h1_cov, h1_big, _⟩ :=
    pick_two_priority (X 4) Q1_pool hX4_disj_Q1 (by omega)
  let P2_pri : Finset (Fin n) := (X 0 ∪ X 1) \ {a1, b1}
  let Q2_pool : Finset (Fin n) := (B 2 ∪ B 3) \ B 4
  have hQ2_ge4 : 4 ≤ Q2_pool.card := by
    have heq : Q2_pool = (B 2 \ B 4) ∪ (B 3 \ B 4) := union_sdiff_distrib (B 2) (B 3) (B 4)
    rw [heq, card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset h23)]; omega
  have hX01_sub : ∀ x ∈ X 0 ∪ X 1, (x ∈ B 0 ∨ x ∈ B 1) ∧ x ∉ B 2 ∧ x ∉ B 3 ∧ x ∉ B 4 := by
    intro x hx; rcases mem_union.mp hx with h0 | h1
    · dsimp only [X] at h0; split_ifs at h0 with hc
      · change x ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4) at h0; simp only [mem_sdiff, mem_union, not_or] at h0
        exact ⟨Or.inl h0.1, h0.2.1.1, h0.2.1.2, h0.2.2⟩
      · exact (notMem_empty x h0).elim
    · dsimp only [X] at h1; split_ifs at h1 with hc
      · change x ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4) at h1; simp only [mem_sdiff, mem_union, not_or] at h1
        exact ⟨Or.inr h1.1, h1.2.1.1, h1.2.1.2, h1.2.2⟩
      · exact (notMem_empty x h1).elim
  have hP2_disj_Q2 : Disjoint P2_pri Q2_pool := disjoint_left.mpr fun x hx hq => by
    have h := hX01_sub x (mem_sdiff.mp hx).1
    rcases mem_union.mp (mem_sdiff.mp hq).1 with h2 | h3; exact h.2.1 h2; exact h.2.2.1 h3
  obtain ⟨a2, b2, hab2, ha2_m, hb2_m, h2_cov, h2_big, _⟩ :=
    pick_two_priority P2_pri Q2_pool hP2_disj_Q2 (by omega)
  have h1_props : ∀ v ∈ X 4 ∪ Q1_pool, v ∉ Z ∧ v ∉ S 1 ∧ v ∉ B 2 ∧ v ∉ B 3 := by
    intro v hv; rcases mem_union.mp hv with h | h
    · have hA := hA4_notB v (hX4_sub_A4 h)
      exact ⟨fun hZ => hZ_notB v hZ 4 hA.1, by change v ∉ B 2 ∪ B 3; simp [hA.2.2.2.1, hA.2.2.2.2], hA.2.2.2.1, hA.2.2.2.2⟩
    · obtain ⟨h01v, h23v⟩ := mem_sdiff.mp h
      have hnotZ : v ∉ Z := fun hZ => by rcases mem_union.mp h01v with h0 | h1; exact hZ_notB v hZ 0 h0; exact hZ_notB v hZ 1 h1
      simp only [mem_union, not_or] at h23v
      exact ⟨hnotZ, by change v ∉ B 2 ∪ B 3; simp [h23v.1, h23v.2], h23v.1, h23v.2⟩
  have h2_props : ∀ v ∈ P2_pri ∪ Q2_pool, v ∉ Z ∧ v ∉ S 2 ∧ v ≠ a1 ∧ v ≠ b1 := by
    intro v hv; rcases mem_union.mp hv with h | h
    · obtain ⟨hx01, hnab⟩ := mem_sdiff.mp h; have hsub := hX01_sub v hx01
      have hnotZ : v ∉ Z := fun hZ => by rcases hsub.1 with h0 | h1; exact hZ_notB v hZ 0 h0; exact hZ_notB v hZ 1 h1
      simp only [mem_insert, mem_singleton, not_or] at hnab
      exact ⟨hnotZ, by change v ∉ B 4; exact hsub.2.2.2, hnab.1, hnab.2⟩
    · obtain ⟨h23v, h4v⟩ := mem_sdiff.mp h
      have hnotZ : v ∉ Z := fun hZ => by rcases mem_union.mp h23v with h2 | h3; exact hZ_notB v hZ 2 h2; exact hZ_notB v hZ 3 h3
      have hna1 : v ≠ a1 := fun heq => by
        subst heq; rcases mem_union.mp h23v with h2 | h3; exact (h1_props v ha1_m).2.2.1 h2; exact (h1_props v ha1_m).2.2.2 h3
      have hnb1 : v ≠ b1 := fun heq => by
        subst heq; rcases mem_union.mp h23v with h2 | h3; exact (h1_props v hb1_m).2.2.1 h2; exact (h1_props v hb1_m).2.2.2 h3
      exact ⟨hnotZ, by change v ∉ B 4; exact h4v, hna1, hnb1⟩
  obtain ⟨F1, hM0, hM1, hM2, hF1_hit⟩ := two_disj_z2_mf H_large S Z z0 z1 a1 b1 a2 b2
    hz01 hab1 hab2 hz0Z hz1Z
    (h1_props a1 ha1_m).1 (h1_props b1 hb1_m).1 (h2_props a2 ha2_m).1 (h2_props b2 hb2_m).1
    hZ_notS (h1_props a1 ha1_m).2.1 (h1_props b1 hb1_m).2.1 (h2_props a2 ha2_m).2.1 (h2_props b2 hb2_m).2.1
    ⟨(h2_props a2 ha2_m).2.2.1, (h2_props a2 ha2_m).2.2.2⟩
    ⟨(h2_props b2 hb2_m).2.2.1, (h2_props b2 hb2_m).2.2.2⟩ hnot_H_Z
  have hM0_no : ∀ v, v ∉ Z → ¬ isMatched F1 0 v := fun v hvZ hm => by
    rcases (hM0 v).mp hm with rfl | rfl; exact hvZ hz0Z; exact hvZ hz1Z
  have hX4_cov_le2 : (X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x := fun hle x hx => by
    rcases h1_cov hle x hx with rfl | rfl
    · exact cov_ge_of_isMatched_one 1 ((hM1 x).mpr (Or.inr (Or.inl rfl)))
    · exact cov_ge_of_isMatched_one 1 ((hM1 x).mpr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨F1, ?_, hF1_hit, ?_, ?_, ?_⟩
  · intro v hv c; rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> fin_cases c
    · exact (hM0 v).mpr (Or.inl rfl)
    · exact (hM1 v).mpr (Or.inl rfl)
    · exact (hM2 v).mpr (Or.inl rfl)
    · exact (hM0 v).mpr (Or.inr rfl)
    · exact (hM1 v).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (hM2 v).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · by_cases hle2 : (X 4).card ≤ 2
    · have hemp : (X 4).filter (fun v => cov F1 v = 0) = ∅ := filter_eq_empty_iff.mpr fun x hx h0 => by
        have := hX4_cov_le2 hle2 x hx; omega
      rw [hemp]; simp
    · obtain ⟨ha1X, hb1X⟩ := h1_big (by omega)
      have hX4ne : (X 4).Nonempty := ⟨a1, ha1X⟩
      have hU4_le : ((X 4).filter (fun v => cov F1 v = 0)).card ≤ (X 4).card - 2 := by
        have ha1c : 1 ≤ cov F1 a1 := cov_ge_of_isMatched_one 1 ((hM1 a1).mpr (Or.inr (Or.inl rfl)))
        have hb1c : 1 ≤ cov F1 b1 := cov_ge_of_isMatched_one 1 ((hM1 b1).mpr (Or.inr (Or.inr (Or.inr rfl))))
        have hsub : (X 4).filter (fun v => cov F1 v = 0) ⊆ ((X 4).erase a1).erase b1 := fun x hx =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega,
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩⟩
        calc _ ≤ (((X 4).erase a1).erase b1).card := card_le_card hsub
          _ = (X 4).card - 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab1.symm, hb1X⟩), card_erase_of_mem ha1X]; omega
      have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched F1 0 v) =
          (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem fun v hv => hM0_no v fun hZ => by
        rcases mem_union.mp (mem_sdiff.mp hv).1 with h2 | h3; exact hZ_notB v hZ 2 h2; exact hZ_notB v hZ 3 h3
      have hP1_all : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched F1 1 v) =
          (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4) := filter_true_of_mem fun v hv hm => by
        rcases (hM1 v).mp hm with rfl | rfl | rfl | rfl
        · rcases mem_union.mp (mem_sdiff.mp hv).1 with h0 | h1; exact hZ_notB v hz0Z 0 h0; exact hZ_notB v hz0Z 1 h1
        · exact (mem_sdiff.mp hv).2 (mem_union_right _ (hA4_notB v (hX4_sub_A4 ha1X)).1)
        · rcases mem_union.mp (mem_sdiff.mp hv).1 with h0 | h1; exact hZ_notB v hz1Z 0 h0; exact hZ_notB v hz1Z 1 h1
        · exact (mem_sdiff.mp hv).2 (mem_union_right _ (hA4_notB v (hX4_sub_A4 hb1X)).1)
      rw [hP0_all, hP1_all]; have := hP01_ge hX4ne; omega
  · intro i hi ⟨u, hu⟩
    have huX : u ∈ X 0 ∪ X 1 := by
      rcases hi with rfl | rfl; exact mem_union_left _ (mem_filter.mp hu).1; exact mem_union_right _ (mem_filter.mp hu).1
    have huc0 : cov F1 u = 0 := (mem_filter.mp hu).2
    have hu_not1 : u ≠ a1 ∧ u ≠ b1 :=
      ⟨fun h => by subst h; have := cov_ge_of_isMatched_one 1 ((hM1 u).mpr (Or.inr (Or.inl rfl))); omega,
       fun h => by subst h; have := cov_ge_of_isMatched_one 1 ((hM1 u).mpr (Or.inr (Or.inr (Or.inr rfl)))); omega⟩
    have huP2 : u ∈ P2_pri := mem_sdiff.mpr ⟨huX, by simp [hu_not1.1, hu_not1.2]⟩
    have hP2_ge3 : 3 ≤ P2_pri.card := by
      by_contra hlt
      rcases h2_cov (by omega) u huP2 with rfl | rfl
      · have := cov_ge_of_isMatched_one 2 ((hM2 u).mpr (Or.inr (Or.inl rfl))); omega
      · have := cov_ge_of_isMatched_one 2 ((hM2 u).mpr (Or.inr (Or.inr (Or.inr rfl)))); omega
    obtain ⟨ha2P, hb2P⟩ := h2_big (by omega)
    have hemp : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v) = ∅ :=
      filter_eq_empty_iff.mpr fun v hv hm => by
        rcases (hM2 v).mp hm with rfl | rfl | rfl | rfl
        · rcases mem_union.mp (mem_sdiff.mp hv).1 with h2 | h3; exact hZ_notB v hz0Z 2 h2; exact hZ_notB v hz0Z 3 h3
        · exact disjoint_left.mp hP2_disj_Q2 ha2P (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4)⟩)
        · rcases mem_union.mp (mem_sdiff.mp hv).1 with h2 | h3; exact hZ_notB v hz1Z 2 h2; exact hZ_notB v hz1Z 3 h3
        · exact disjoint_left.mp hP2_disj_Q2 hb2P (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4)⟩)
    rw [hemp]; simp
  · intro i _ _; right
    refine ⟨?_, hM0_no, hX4_cov_le2⟩
    have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v) ⊆ {a2, b2} := fun v hv => by
      have hv1 := (mem_filter.mp hv).1; have hm := (mem_filter.mp hv).2
      rcases (hM2 v).mp hm with rfl | rfl | rfl | rfl
      · exact (by rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v hz0Z 0 h0; exact hZ_notB v hz0Z 1 h1 : False).elim
      · exact mem_insert_self _ _
      · exact (by rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v hz1Z 0 h0; exact hZ_notB v hz1Z 1 h1 : False).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans card_le_two

private lemma two_disj_step1 {n : ℕ} (B : Fin 5 → Finset (Fin n))
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3)) :
    let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 5)).image B
    let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
    let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
    let A : Fin 5 → Finset (Fin n) :=
      ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
        B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
    let X : Fin 5 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
    ∃ F1 : MatchFamily H_large S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) ∧
      -- P0/P1 free bound for covering U4 = X 4.filter (cov F1 = 0):
      ((X 4).filter (fun v => cov F1 v = 0)).card ≤
        (((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched F1 0 v)).card +
        (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched F1 1 v)).card ∧
      -- M2 non-Z touches for Q2 (i in {0,1} vs i in {2,3}):
      ((∀ i : Fin 5, (i = 0 ∨ i = 1) → ((X i).filter (fun v => cov F1 v = 0)).Nonempty →
          (((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 1) ∧
       (∀ i : Fin 5, (i = 2 ∨ i = 3) → ((X i).filter (fun v => cov F1 v = 0)).Nonempty →
          (((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 1 ∨
          ((((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
           (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧
           ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)))) := by
  intro H_large S Z A X
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · change v ∉ B 0 ∪ B 1; simp only [mem_union, not_or]; exact ⟨hZ_notB v hv 0, hZ_notB v hv 1⟩
    · change v ∉ B 2 ∪ B 3; simp only [mem_union, not_or]; exact ⟨hZ_notB v hv 2, hZ_notB v hv 3⟩
    · change v ∉ B 4; exact hZ_notB v hv 4
  have hnot_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact hZ_notB z hz i hzE
  have hB0m23 : 1 ≤ (B 0 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 0) (B 2) (B 3); have := hB3 0
    have := hBlin 0 2 (by decide); have := hBlin 0 3 (by decide); omega
  have hB1m23 : 1 ≤ (B 1 \ (B 2 ∪ B 3)).card := by
    have := card_sdiff_union_ge (B 1) (B 2) (B 3); have := hB3 1
    have := hBlin 1 2 (by decide); have := hBlin 1 3 (by decide); omega
  have hB2m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have := card_sdiff_union_ge (B 2) (B 0) (B 1); have := hB3 2
    have := hBlin 2 0 (by decide); have := hBlin 2 1 (by decide); omega
  have hB1m4 : 2 ≤ (B 1 \ B 4).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 4 (by decide))
  have hB2m4 : 2 ≤ (B 2 \ B 4).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 4 (by decide))
  have hB3m4 : 2 ≤ (B 3 \ B 4).card := card_sdiff_pair_ge (hB3 3) (hBlin 3 4 (by decide))
  -- Triple-saving bound: |P0| + |P1| >= |X 4| + 1 whenever X 4 is nonempty (and >= 0 always)!
  have hP01_ge : (X 4).Nonempty → (X 4).card + 1 ≤
      ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).card + ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card := by
    intro hne
    have hB4_3 : (B 4).card = 3 := by
      obtain ⟨x, hx⟩ := hne; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
    have hX4eq : X 4 = A 4 := by dsimp only [X]; rw [if_pos hB4_3]
    have h1 := two_disj_sdiff_pair_identity (B 0) (B 1) (B 2) (B 3) (B 4) h01 h23 (hB3 2) (hB3 3)
      (hBlin 2 0 (by decide)) (hBlin 2 1 (by decide)) (hBlin 3 0 (by decide)) (hBlin 3 1 (by decide))
    have h2 := two_disj_sdiff_pair_identity (B 2) (B 3) (B 0) (B 1) (B 4) h23 h01 (hB3 0) (hB3 1)
      (hBlin 0 2 (by decide)) (hBlin 0 3 (by decide)) (hBlin 1 2 (by decide)) (hBlin 1 3 (by decide))
    have ht_eq : (B 4 ∩ (B 2 ∪ B 3) ∩ (B 0 ∪ B 1)).card = (B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3)).card := by
      congr 1; ext x; simp; tauto
    have hA4 := Finset.card_sdiff_add_card_inter (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
    have hA4_u : B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) = (B 4 ∩ (B 0 ∪ B 1)) ∪ (B 4 ∩ (B 2 ∪ B 3)) := by
      ext x; simp; tauto
    have hA4_c := card_union_add_card_inter (B 4 ∩ (B 0 ∪ B 1)) (B 4 ∩ (B 2 ∪ B 3))
    have hA4_i : (B 4 ∩ (B 0 ∪ B 1)) ∩ (B 4 ∩ (B 2 ∪ B 3)) = B 4 ∩ (B 0 ∪ B 1) ∩ (B 2 ∪ B 3) := by
      ext x; simp; tauto
    rw [hA4_u] at hA4; rw [hA4_i] at hA4_c; rw [hX4eq]
    change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card + 1 ≤ _
    omega
  have hX4_sub_A4 : X 4 ⊆ A 4 := by dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA4_notB : ∀ x ∈ A 4, x ∈ B 4 ∧ x ∉ B 0 ∧ x ∉ B 1 ∧ x ∉ B 2 ∧ x ∉ B 3 := by
    intro x hx; change x ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hx
    simp only [mem_sdiff, mem_union, not_or] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  -- Helper: pick w0 (in X 4 if nonempty, else B 2 \ (B 0 u B 1)), w1 in B 0 \ (B 2 u B 3), w2 in B 1 \ B 4!
  have hw_pick : ∃ w0 w1 w2 : Fin n,
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      w0 ∉ Z ∧ w1 ∉ Z ∧ w2 ∉ Z ∧
      w0 ∉ S 0 ∧ w1 ∉ S 1 ∧ w2 ∉ S 2 ∧
      ((X 4).Nonempty → w0 ∈ X 4) := by
    obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (B 0 \ (B 2 ∪ B 3)).card)
    obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (B 1 \ B 4).card)
    have hw1_0 := (mem_sdiff.mp hw1).1; have hw1_23 := (mem_sdiff.mp hw1).2
    have hw2_1 := (mem_sdiff.mp hw2).1; have hw2_4 := (mem_sdiff.mp hw2).2
    have hw12 : w1 ≠ w2 := fun h => disjoint_left.mp h01 hw1_0 (h ▸ hw2_1)
    have hw1Z : w1 ∉ Z := fun h => hZ_notB w1 h 0 hw1_0
    have hw2Z : w2 ∉ Z := fun h => hZ_notB w2 h 1 hw2_1
    have hw1S : w1 ∉ S 1 := by simpa [S] using hw1_23
    have hw2S : w2 ∉ S 2 := by simpa [S] using hw2_4
    by_cases hX4 : (X 4).Nonempty
    · obtain ⟨w0, hw0⟩ := hX4
      have hA := hA4_notB w0 (hX4_sub_A4 hw0)
      refine ⟨w0, w1, w2, fun h => hA.2.1 (h ▸ hw1_0), fun h => hA.2.2.1 (h ▸ hw2_1), hw12,
        fun h => hZ_notB w0 h 4 hA.1, hw1Z, hw2Z,
        by simp [S, hA.2.1, hA.2.2.1], hw1S, hw2S, fun _ => hw0⟩
    · obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 1)).card)
      have hw0_2 := (mem_sdiff.mp hw0).1; have hw0_01 := (mem_sdiff.mp hw0).2
      simp only [mem_union, not_or] at hw0_01
      refine ⟨w0, w1, w2, fun h => hw0_01.1 (h ▸ hw1_0), fun h => hw0_01.2 (h ▸ hw2_1), hw12,
        fun h => hZ_notB w0 h 2 hw0_2, hw1Z, hw2Z,
        by simp [S, hw0_01.1, hw0_01.2], hw1S, hw2S, fun h => (hX4 h).elim⟩
  by_cases hz0 : Z.card = 0
  · refine ⟨emptyMF H_large S, ?_, by simp [emptyMF], ?_, ?_, ?_⟩
    · intro v hv; rw [card_eq_zero.mp hz0] at hv; exact (notMem_empty v hv).elim
    · have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched (emptyMF H_large S) 0 v) =
          (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := by simp [emptyMF, isMatched]
      have hP1_all : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched (emptyMF H_large S) 1 v) =
          (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4) := by simp [emptyMF, isMatched]
      rw [hP0_all, hP1_all]
      by_cases hX4 : (X 4).Nonempty
      · have hle : ((X 4).filter (fun v => cov (emptyMF H_large S) v = 0)).card ≤ (X 4).card := card_le_card (filter_subset _ _)
        have := hP01_ge hX4; omega
      · rw [not_nonempty_iff_eq_empty.mp hX4]; simp
    · intro i _ _; simp [emptyMF, isMatched]
    · intro i _ _; left; simp [emptyMF, isMatched]
  · by_cases hz1 : Z.card = 1
    · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
      have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
      obtain ⟨w0, w1, w2, h01w, h02w, h12w, hw0Z, hw1Z, hw2Z, hw0S, hw1S, hw2S, hw0X4⟩ := hw_pick
      let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, w0)], [(z0, w1)], [(z0, w2)] ]
      let F1 := mfOfPairs H_large S L
        (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact ne_of_mem_notMem Z hz0Z (by assumption))
        (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact hnot_H_Z z0 hz0Z _ E hE)
        (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact ⟨hZ_notS z0 hz0Z _, by assumption⟩)
        (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
        (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
              simp [L] at hp hq; subst hp; subst hq
              rw [pair_Z_nonZ_eq_iff hz0Z hz0Z (by assumption) (by assumption)] at heq
              first | exact h01w heq.2 | exact h01w heq.2.symm
                    | exact h02w heq.2 | exact h02w heq.2.symm
                    | exact h12w heq.2 | exact h12w heq.2.symm))
      have hF1_only : ∀ (c : Fin 3) (v : Fin n), v ∉ Z → isMatched F1 c v → v = ![w0, w1, w2] c := by
        intro c v hvZ hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv⟩ := hm
        fin_cases c <;> simp [L] at hp <;> subst hp <;> rcases hv with rfl | rfl <;> first | exact (hvZ hz0Z).elim | rfl
      refine ⟨F1, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv c; rw [hZeq, mem_singleton] at hv; subst hv
        rw [isMatched_mfOfPairs]; fin_cases c <;> simp [L]
      · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        have hp' := List.mem_toFinset.mp hp; fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, hz0Z⟩
      · by_cases hX4 : (X 4).Nonempty
        · have hw0_mem := hw0X4 hX4
          have hw0_cov : 1 ≤ cov F1 w0 := cov_ge_of_isMatched_one 0 (by rw [isMatched_mfOfPairs]; simp [L])
          have hU4_le : ((X 4).filter (fun v => cov F1 v = 0)).card ≤ (X 4).card - 1 := by
            have hsub : (X 4).filter (fun v => cov F1 v = 0) ⊆ (X 4).erase w0 := fun x hx =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            calc _ ≤ ((X 4).erase w0).card := card_le_card hsub
              _ = (X 4).card - 1 := card_erase_of_mem hw0_mem
          have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched F1 0 v) =
              (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem fun v hv hm => by
            have hvZ : v ∉ Z := fun h => by
              rcases mem_union.mp (mem_sdiff.mp hv).1 with h2 | h3; exact hZ_notB v h 2 h2; exact hZ_notB v h 3 h3
            have heq := hF1_only 0 v hvZ hm; dsimp at heq; subst heq
            exact (mem_sdiff.mp hv).2 (mem_union_right _ (hA4_notB v (hX4_sub_A4 hw0_mem)).1)
          have hP1_ge : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card - 1 ≤
              (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched F1 1 v)).card := by
            have h1 := Finset.card_filter_add_card_filter_not (s := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)) (p := fun v => isMatched F1 1 v)
            have hsub : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => isMatched F1 1 v) ⊆ {w1} := fun v hv => by
              have hv1 := (mem_filter.mp hv).1
              have hvZ : v ∉ Z := fun h => by
                rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v h 0 h0; exact hZ_notB v h 1 h1
              exact mem_singleton.mpr (by simpa using hF1_only 1 v hvZ (mem_filter.mp hv).2)
            have hc := card_le_card hsub; rw [card_singleton] at hc; omega
          rw [hP0_all]; have := hP01_ge hX4; omega
        · rw [not_nonempty_iff_eq_empty.mp hX4]; simp
      · intro i _ _
        have hsub : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v) ⊆ {w2} := fun v hv => by
          have hv1 := (mem_filter.mp hv).1
          have hvZ : v ∉ Z := fun h => by
            rcases mem_union.mp (mem_sdiff.mp hv1).1 with h2 | h3; exact hZ_notB v h 2 h2; exact hZ_notB v h 3 h3
          exact mem_singleton.mpr (by simpa using hF1_only 2 v hvZ (mem_filter.mp hv).2)
        calc _ ≤ ({w2} : Finset (Fin n)).card := card_le_card hsub
          _ = 1 := card_singleton w2
      · intro i _ _; left
        have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched F1 2 v) ⊆ {w2} := fun v hv => by
          have hv1 := (mem_filter.mp hv).1
          have hvZ : v ∉ Z := fun h => by
            rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v h 0 h0; exact hZ_notB v h 1 h1
          exact mem_singleton.mpr (by simpa using hF1_only 2 v hvZ (mem_filter.mp hv).2)
        calc _ ≤ ({w2} : Finset (Fin n)).card := card_le_card hsub
          _ = 1 := card_singleton w2
    · by_cases hz2 : Z.card = 2
      · exact two_disj_step1_z2 B hB3 hBlin h01 h23 hz2
      · -- |Z| >= 3: circleZFamily with w = ![w0, w1, w2]!
        obtain ⟨w0, w1, w2, _, _, _, hw0Z, hw1Z, hw2Z, hw0S, hw1S, hw2S, hw0X4⟩ := hw_pick
        let w : Fin 3 → Fin n := ![w0, w1, w2]
        have hZ_disj_B : ∀ E ∈ H_large, Disjoint Z E := by
          intro E hE; obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact disjoint_left.mpr (fun v hv => hZ_notB v hv i)
        have hZ_disj_S : ∀ c : Fin 3, Disjoint Z (S c) := fun c => disjoint_left.mpr (fun v hv => hZ_notS v hv c)
        have hw_notZ : ∀ c : Fin 3, w c ∉ Z := fun c => by fin_cases c <;> assumption
        have hw_notS : ∀ c : Fin 3, w c ∉ S c := fun c => by fin_cases c <;> assumption
        have hbig : (Z.card % 2 = 1 ∧ 3 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 3 + 1 ≤ Z.card) := by omega
        obtain ⟨FZ, hFZ_cov, hFZ_only, hFZ_hit⟩ := circleZFamily H_large S Z hZ_disj_B hZ_disj_S w hw_notZ hw_notS hbig
        refine ⟨FZ, hFZ_cov, hFZ_hit, ?_, ?_, ?_⟩
        · by_cases hX4 : (X 4).Nonempty
          · have hw0_mem := hw0X4 hX4
            have hP0_all : ((B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)).filter (fun v => ¬ isMatched FZ 0 v) =
                (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4) := filter_true_of_mem fun v hv hm => by
              have hvZ : v ∉ Z := fun h => by
                rcases mem_union.mp (mem_sdiff.mp hv).1 with h2 | h3; exact hZ_notB v h 2 h2; exact hZ_notB v h 3 h3
              have heq := (hFZ_only 0 v hvZ hm).2; dsimp [w] at heq; subst heq
              exact (mem_sdiff.mp hv).2 (mem_union_right _ (hA4_notB v (hX4_sub_A4 hw0_mem)).1)
            have hP1_ge : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).card - 1 ≤
                (((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => ¬ isMatched FZ 1 v)).card := by
              have h1 := Finset.card_filter_add_card_filter_not (s := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)) (p := fun v => isMatched FZ 1 v)
              have hsub : ((B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)).filter (fun v => isMatched FZ 1 v) ⊆ {w1} := fun v hv => by
                have hv1 := (mem_filter.mp hv).1
                have hvZ : v ∉ Z := fun h => by
                  rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v h 0 h0; exact hZ_notB v h 1 h1
                exact mem_singleton.mpr (by simpa [w] using (hFZ_only 1 v hvZ (mem_filter.mp hv).2).2)
              have hc := card_le_card hsub; rw [card_singleton] at hc; omega
            have hU4_le : ((X 4).filter (fun v => cov FZ v = 0)).card ≤ (X 4).card := card_le_card (filter_subset _ _)
            rw [hP0_all]; have := hP01_ge hX4; omega
          · rw [not_nonempty_iff_eq_empty.mp hX4]; simp
        · intro i _ _
          have hsub : ((B 2 ∪ B 3) \ (B i ∪ B 4)).filter (fun v => isMatched FZ 2 v) ⊆ {w2} := fun v hv => by
            have hv1 := (mem_filter.mp hv).1
            have hvZ : v ∉ Z := fun h => by
              rcases mem_union.mp (mem_sdiff.mp hv1).1 with h2 | h3; exact hZ_notB v h 2 h2; exact hZ_notB v h 3 h3
            exact mem_singleton.mpr (by simpa [w] using (hFZ_only 2 v hvZ (mem_filter.mp hv).2).2)
          calc _ ≤ ({w2} : Finset (Fin n)).card := card_le_card hsub
            _ = 1 := card_singleton w2
        · intro i _ _; left
          have hsub : ((B 0 ∪ B 1) \ (B i ∪ B 4)).filter (fun v => isMatched FZ 2 v) ⊆ {w2} := fun v hv => by
            have hv1 := (mem_filter.mp hv).1
            have hvZ : v ∉ Z := fun h => by
              rcases mem_union.mp (mem_sdiff.mp hv1).1 with h0 | h1; exact hZ_notB v h 0 h0; exact hZ_notB v h 1 h1
            exact mem_singleton.mpr (by simpa [w] using (hFZ_only 2 v hvZ (mem_filter.mp hv).2).2)
          calc _ ≤ ({w2} : Finset (Fin n)).card := card_le_card hsub
            _ = 1 := card_singleton w2

-- Helper: match min(|U|, |V|) pairs between two disjoint sets U, V of completely uncovered vertices in color c
private lemma matchPairMin {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : MatchFamily H_large S) (c : Fin m) (U V : Finset (Fin n))
    (hUV : Disjoint U V)
    (hnotB : ∀ u ∈ U, ∀ v ∈ V, ∀ X ∈ H_large, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c) (hVS : ∀ v ∈ V, v ∉ S c)
    (hU0 : ∀ u ∈ U, ∀ c', ¬ isMatched F c' u)
    (hV0 : ∀ v ∈ V, ∀ c', ¬ isMatched F c' v) :
    ∃ F' : MatchFamily H_large S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ V) ∧
      ((U.filter (fun u => cov F' u = 0)) = ∅ ∨ (V.filter (fun v => cov F' v = 0)) = ∅) ∧
      ((U.filter (fun u => cov F' u = 0)).card + min U.card V.card ≤ U.card) ∧
      ((V.filter (fun v => cov F' v = 0)).card + min U.card V.card ≤ V.card) ∧
      ((U.filter (fun u => isMatched F' c u)).card = min U.card V.card) ∧
      ((V.filter (fun v => isMatched F' c v)).card = min U.card V.card) ∧
      (min U.card V.card = 0 → ∀ v, isMatched F' c v ↔ isMatched F c v) := by
  let k := min U.card V.card
  obtain ⟨U₁, hU₁sub, hU₁card⟩ := exists_subset_card_eq (Nat.min_le_left U.card V.card)
  have hVfree : V.filter (fun v => ¬ isMatched F c v) = V := filter_true_of_mem fun v hv => hV0 v hv c
  obtain ⟨F', hmono, hU₁cov, hother, honly, hedges, hrem⟩ := matchInto F c U₁ V
    (disjoint_of_subset_left hU₁sub hUV)
    (fun u hu => hnotB u (hU₁sub hu))
    (fun u hu => hUS u (hU₁sub hu)) hVS
    (fun u hu => hU0 u (hU₁sub hu) c)
    (fun u hu _ _ c' he => hU0 u (hU₁sub hu) c' ⟨_, he, by simp⟩)
    (by rw [hVfree, hU₁card]; exact Nat.min_le_right _ _)
  have hUfilt : (U.filter (fun u => isMatched F' c u)).card = k := by
    have heq : U.filter (fun u => isMatched F' c u) = U₁ := by
      ext u; simp only [mem_filter]
      constructor
      · rintro ⟨huU, ⟨e, he, hue⟩⟩
        rcases hedges c e he with hold | ⟨_, u', hu', v', hv', rfl⟩
        · exact (hU0 u huU c ⟨e, hold, hue⟩).elim
        · simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | rfl
          · exact hu'
          · exact (disjoint_left.mp hUV huU hv').elim
      · intro hu1; exact ⟨hU₁sub hu1, hU₁cov u hu1⟩
    rw [heq, hU₁card]
  have hVfilt : (V.filter (fun v => isMatched F' c v)).card = k := by
    have h1 := Finset.card_filter_add_card_filter_not (s := V) (p := fun v => isMatched F' c v)
    rw [hVfree] at hrem; dsimp only [k] at hU₁card ⊢; omega
  have hU_uncov : (U.filter (fun u => cov F' u = 0)).card + k ≤ U.card := by
    have hsub : U.filter (fun u => cov F' u = 0) ⊆ U \ U₁ := fun u hu => by
      obtain ⟨huU, hc0⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨huU, fun hu1 => ?_⟩
      have := cov_ge_of_isMatched_one c (hU₁cov u hu1); omega
    calc (U.filter (fun u => cov F' u = 0)).card + k
        ≤ (U \ U₁).card + U₁.card := by rw [hU₁card]; exact Nat.add_le_add_right (card_le_card hsub) _
      _ = U.card := card_sdiff_add_card_eq_card hU₁sub
  have hV_uncov : (V.filter (fun v => cov F' v = 0)).card + k ≤ V.card := by
    have hsub : V.filter (fun v => cov F' v = 0) ⊆ V.filter (fun v => ¬ isMatched F' c v) := fun v hv =>
      mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hv).2; omega⟩
    have h1 := Finset.card_filter_add_card_filter_not (s := V) (p := fun v => isMatched F' c v)
    have hc := card_le_card hsub; omega
  refine ⟨F', hmono, hother, fun v hv => by rcases honly v hv with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (hU₁sub h)); exact Or.inr (Or.inr h), ?_, hU_uncov, hV_uncov, hUfilt, hVfilt, ?_⟩
  · by_cases hle : U.card ≤ V.card
    · left; exact card_eq_zero.mp (by dsimp only [k] at hU_uncov; omega)
    · right; exact card_eq_zero.mp (by dsimp only [k] at hV_uncov; omega)
  · intro hk0 v
    have hU1e : U₁ = ∅ := card_eq_zero.mp (by rw [hU₁card]; exact hk0)
    constructor
    · intro hm; obtain ⟨e, he, hve⟩ := hm
      rcases hedges c e he with h | ⟨_, u, hu, _, _, _⟩
      · exact ⟨e, h, hve⟩
      · rw [hU1e] at hu; exact (notMem_empty u hu).elim
    · exact hmono c v

lemma solve_two_disjoint_m3 {n : ℕ} (B : Fin 5 → Finset (Fin n)) (hBinj : Function.Injective B)
    (hB3 : ∀ i : Fin 5, 3 ≤ (B i).card) (hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) (h23 : Disjoint (B 2) (B 3)) :
    ∃ F : MatchFamily ((univ : Finset (Fin 5)).image B) ![B 0 ∪ B 1, B 2 ∪ B 3, B 4],
      ∀ v : Fin n, 3 ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image B).filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
  let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 5)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2 ∪ B 3, B 4]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4)
  let A : Fin 5 → Finset (Fin n) :=
    ![B 0 \ (B 2 ∪ B 3 ∪ B 4), B 1 \ (B 2 ∪ B 3 ∪ B 4), B 2 \ (B 0 ∪ B 1 ∪ B 4),
      B 3 \ (B 0 ∪ B 1 ∪ B 4), B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)]
  let X : Fin 5 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 5, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hA_only : ∀ i : Fin 5, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Fin 5, j ≠ i → v ∉ B j := by
    intro i v hv; fin_cases i
    · change v ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4) at hv; simp only [mem_sdiff, mem_union, not_or] at hv
      refine ⟨hv.1, fun j hj => ?_⟩; fin_cases j
      · exact (hj rfl).elim
      · exact disjoint_left.mp h01 hv.1
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact hv.2.2
    · change v ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4) at hv; simp only [mem_sdiff, mem_union, not_or] at hv
      refine ⟨hv.1, fun j hj => ?_⟩; fin_cases j
      · exact disjoint_right.mp h01 hv.1
      · exact (hj rfl).elim
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact hv.2.2
    · change v ∈ B 2 \ (B 0 ∪ B 1 ∪ B 4) at hv; simp only [mem_sdiff, mem_union, not_or] at hv
      refine ⟨hv.1, fun j hj => ?_⟩; fin_cases j
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact (hj rfl).elim
      · exact disjoint_left.mp h23 hv.1
      · exact hv.2.2
    · change v ∈ B 3 \ (B 0 ∪ B 1 ∪ B 4) at hv; simp only [mem_sdiff, mem_union, not_or] at hv
      refine ⟨hv.1, fun j hj => ?_⟩; fin_cases j
      · exact hv.2.1.1
      · exact hv.2.1.2
      · exact disjoint_right.mp h23 hv.1
      · exact (hj rfl).elim
      · exact hv.2.2
    · change v ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) at hv; simp only [mem_sdiff, mem_union, not_or] at hv
      refine ⟨hv.1, fun j hj => ?_⟩; fin_cases j
      · exact hv.2.1.1.1
      · exact hv.2.1.1.2
      · exact hv.2.1.2
      · exact hv.2.2
      · exact (hj rfl).elim
  have hX_sub_A : ∀ i : Fin 5, X i ⊆ A i := fun i => by dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hnot_H_A : ∀ i : Fin 5, ∀ u ∈ A i, ∀ v : Fin n, v ∉ B i → ∀ E ∈ H_large, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (hA_only i u hu).2 k hki huE
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    disjoint_left.mpr fun v hvi hvj => (hA_only i v hvi).2 j hij.symm (hA_only j v hvj).1
  -- Step 1: cover Z!
  obtain ⟨F1, hF1_Z, _, hF1_U4_bound, hF1_M2_01, hF1_M2_23⟩ := two_disj_step1 B hB3 hBlin h01 h23
  -- Step 2a & 2b: cover U4 in M 0 (into P0) then M 1 (into P1)!
  let U4 : Finset (Fin n) := (X 4).filter (fun v => cov F1 v = 0)
  let P0 : Finset (Fin n) := (B 2 ∪ B 3) \ (B 0 ∪ B 1 ∪ B 4)
  let P1 : Finset (Fin n) := (B 0 ∪ B 1) \ (B 2 ∪ B 3 ∪ B 4)
  have hU4_free : ∀ u ∈ U4, ∀ c : Fin 3, ¬ isMatched F1 c u := fun u hu c hm => by
    have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega
  let k4a := min U4.card (P0.filter (fun v => ¬ isMatched F1 0 v)).card
  obtain ⟨U4a, hU4a_sub, hU4a_card⟩ := exists_subset_card_eq (Nat.min_le_left U4.card (P0.filter (fun v => ¬ isMatched F1 0 v)).card)
  let U4b : Finset (Fin n) := U4 \ U4a
  obtain ⟨F2a, h2a_mono, h2a_cov, h2a_other, h2a_only, h2a_edges, _⟩ :=
    matchInto F1 0 U4a P0
      (disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hv).2 (mem_union_right _ (hA_only 4 u (hX_sub_A 4 (mem_filter.mp (hU4a_sub hu)).1)).1))
      (fun u hu v hv => hnot_H_A 4 u (hX_sub_A 4 (mem_filter.mp (hU4a_sub hu)).1) v fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4))
      (fun u hu => by
        have hA := hA_only 4 u (hX_sub_A 4 (mem_filter.mp (hU4a_sub hu)).1)
        simp [S, hA.2 0 (by decide), hA.2 1 (by decide)])
      (fun v hv => by
        have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h; simp [S, h.1.1, h.1.2])
      (fun u hu => hU4_free u (hU4a_sub hu) 0)
      (fun u hu _ _ c' he => hU4_free u (hU4a_sub hu) c' ⟨_, he, by simp⟩)
      (by rw [hU4a_card]; exact Nat.min_le_right _ _)
  have hP1_same : P1.filter (fun v => ¬ isMatched F2a 1 v) = P1.filter (fun v => ¬ isMatched F1 1 v) := by
    ext v; simp only [mem_filter, h2a_other 1 v (by decide)]
  have hU4b_card : U4b.card ≤ (P1.filter (fun v => ¬ isMatched F2a 1 v)).card := by
    rw [hP1_same]
    have hsum : U4b.card + U4a.card = U4.card := card_sdiff_add_card_eq_card hU4a_sub
    change U4.card ≤ (P0.filter (fun v => ¬ isMatched F1 0 v)).card + (P1.filter (fun v => ¬ isMatched F1 1 v)).card at hF1_U4_bound
    omega
  obtain ⟨F2, h2_mono, h2_cov, h2_other, _, _, _⟩ :=
    matchInto F2a 1 U4b P1
      (disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hv).2 (mem_union_right _ (hA_only 4 u (hX_sub_A 4 (mem_filter.mp (mem_sdiff.mp hu).1).1)).1))
      (fun u hu v hv => hnot_H_A 4 u (hX_sub_A 4 (mem_filter.mp (mem_sdiff.mp hu).1).1) v fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4))
      (fun u hu => by
        have hA := hA_only 4 u (hX_sub_A 4 (mem_filter.mp (mem_sdiff.mp hu).1).1)
        simp [S, hA.2 2 (by decide), hA.2 3 (by decide)])
      (fun v hv => by
        have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h; simp [S, h.1.1, h.1.2])
      (fun u hu hm => hU4_free u (mem_sdiff.mp hu).1 1 ((h2a_other 1 u (by decide)).mp hm))
      (fun u hu _ _ c' he => by
        rcases h2a_edges c' _ he with h1 | ⟨_, u', hu', v', hv', heq⟩
        · exact hU4_free u (mem_sdiff.mp hu).1 c' ⟨_, h1, by simp⟩
        · rw [pair_ne_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (mem_sdiff.mp hu).2 hu'
          · exact (mem_sdiff.mp hv').2 (mem_union_right _ (hA_only 4 u (hX_sub_A 4 (mem_filter.mp (mem_sdiff.mp hu).1).1)).1))
      hU4b_card
  have hF2_M2 : ∀ v, isMatched F2 2 v ↔ isMatched F1 2 v := fun v => by
    rw [h2_other 2 v (by decide), h2a_other 2 v (by decide)]
  have hF2_M0_of_U4emp : U4 = ∅ → ∀ v, isMatched F2 0 v ↔ isMatched F1 0 v := fun hU4e v => by
    rw [h2_other 0 v (by decide)]
    have hU4ae : U4a = ∅ := subset_empty.mp (hU4e ▸ hU4a_sub)
    constructor
    · intro hm; obtain ⟨e, he, hve⟩ := hm
      rcases h2a_edges 0 e he with h1 | ⟨_, u, hu, _, _, _⟩
      · exact ⟨e, h1, hve⟩
      · rw [hU4ae] at hu; exact (notMem_empty u hu).elim
    · exact h2a_mono 0 v
  have hF2_X4 : ∀ v ∈ X 4, 1 ≤ cov F2 v := fun v hv => by
    by_cases hc0 : cov F1 v = 0
    · have hvU4 : v ∈ U4 := mem_filter.mpr ⟨hv, hc0⟩
      by_cases hva : v ∈ U4a
      · exact cov_ge_of_isMatched_one 0 (h2_mono 0 v (h2a_cov v hva))
      · exact cov_ge_of_isMatched_one 1 (h2_cov v (mem_sdiff.mpr ⟨hvU4, hva⟩))
    · have hle : cov F1 v ≤ cov F2 v := by
        unfold cov; apply card_le_card; intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact h2_mono c v (h2a_mono c v hc)
      omega
  -- Step 2c: match U2 vs U3 in M 0!
  let U2 : Finset (Fin n) := (X 2).filter (fun v => cov F2 v = 0)
  let U3 : Finset (Fin n) := (X 3).filter (fun v => cov F2 v = 0)
  obtain ⟨F3a, h3a_mono, h3a_other, _, h3a_emp, h3a_u2, h3a_u3, _, _, h3a_zero⟩ :=
    matchPairMin F2 0 U2 U3
      (Disjoint.mono ((filter_subset _ _).trans (hX_sub_A 2)) ((filter_subset _ _).trans (hX_sub_A 3)) (hA_disj 2 3 (by decide)))
      (fun u hu v hv => hnot_H_A 2 u (hX_sub_A 2 (mem_filter.mp hu).1) v ((hA_only 3 v (hX_sub_A 3 (mem_filter.mp hv).1)).2 2 (by decide)))
      (fun u hu => by have h := hA_only 2 u (hX_sub_A 2 (mem_filter.mp hu).1); simp [S, h.2 0 (by decide), h.2 1 (by decide)])
      (fun v hv => by have h := hA_only 3 v (hX_sub_A 3 (mem_filter.mp hv).1); simp [S, h.2 0 (by decide), h.2 1 (by decide)])
      (fun u hu c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega)
      (fun v hv c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hv).2; omega)
  -- Step 2d: match U0 vs U1 in M 1!
  let U0 : Finset (Fin n) := (X 0).filter (fun v => cov F3a v = 0)
  let U1 : Finset (Fin n) := (X 1).filter (fun v => cov F3a v = 0)
  obtain ⟨F3, h3_mono, h3_other, _, h3_emp, h3_u0, h3_u1, _, _, _⟩ :=
    matchPairMin F3a 1 U0 U1
      (Disjoint.mono ((filter_subset _ _).trans (hX_sub_A 0)) ((filter_subset _ _).trans (hX_sub_A 1)) (hA_disj 0 1 (by decide)))
      (fun u hu v hv => hnot_H_A 0 u (hX_sub_A 0 (mem_filter.mp hu).1) v ((hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).2 0 (by decide)))
      (fun u hu => by have h := hA_only 0 u (hX_sub_A 0 (mem_filter.mp hu).1); simp [S, h.2 2 (by decide), h.2 3 (by decide)])
      (fun v hv => by have h := hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1); simp [S, h.2 2 (by decide), h.2 3 (by decide)])
      (fun u hu c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega)
      (fun v hv c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hv).2; omega)
  -- Step 2e: match V01 vs V23 in M 2!
  let V01 : Finset (Fin n) := (X 0 ∪ X 1).filter (fun v => cov F3 v = 0)
  let V23 : Finset (Fin n) := (X 2 ∪ X 3).filter (fun v => cov F3 v = 0)
  have hF3_M2 : ∀ v, isMatched F3 2 v ↔ isMatched F1 2 v := fun v => by
    rw [h3_other 2 v (by decide), h3a_other 2 v (by decide), hF2_M2]
  obtain ⟨F4, h4_mono, h4_other, h4_only, h4_emp, h4_v01, h4_v23, h4_v01m, h4_v23m, _⟩ :=
    matchPairMin F3 2 V01 V23
      (disjoint_left.mpr fun v hv1 hv2 => by
        rcases mem_union.mp (mem_filter.mp hv1).1 with h0 | h1 <;>
        rcases mem_union.mp (mem_filter.mp hv2).1 with h2 | h3
        · exact disjoint_left.mp (hA_disj 0 2 (by decide)) (hX_sub_A 0 h0) (hX_sub_A 2 h2)
        · exact disjoint_left.mp (hA_disj 0 3 (by decide)) (hX_sub_A 0 h0) (hX_sub_A 3 h3)
        · exact disjoint_left.mp (hA_disj 1 2 (by decide)) (hX_sub_A 1 h1) (hX_sub_A 2 h2)
        · exact disjoint_left.mp (hA_disj 1 3 (by decide)) (hX_sub_A 1 h1) (hX_sub_A 3 h3))
      (fun u hu v hv => by
        rcases mem_union.mp (mem_filter.mp hu).1 with h0 | h1 <;>
        rcases mem_union.mp (mem_filter.mp hv).1 with h2 | h3
        · exact hnot_H_A 0 u (hX_sub_A 0 h0) v ((hA_only 2 v (hX_sub_A 2 h2)).2 0 (by decide))
        · exact hnot_H_A 0 u (hX_sub_A 0 h0) v ((hA_only 3 v (hX_sub_A 3 h3)).2 0 (by decide))
        · exact hnot_H_A 1 u (hX_sub_A 1 h1) v ((hA_only 2 v (hX_sub_A 2 h2)).2 1 (by decide))
        · exact hnot_H_A 1 u (hX_sub_A 1 h1) v ((hA_only 3 v (hX_sub_A 3 h3)).2 1 (by decide)))
      (fun u hu => by
        rcases mem_union.mp (mem_filter.mp hu).1 with h0 | h1
        · simpa [S] using (hA_only 0 u (hX_sub_A 0 h0)).2 4 (by decide)
        · simpa [S] using (hA_only 1 u (hX_sub_A 1 h1)).2 4 (by decide))
      (fun v hv => by
        rcases mem_union.mp (mem_filter.mp hv).1 with h2 | h3
        · simpa [S] using (hA_only 2 v (hX_sub_A 2 h2)).2 4 (by decide)
        · simpa [S] using (hA_only 3 v (hX_sub_A 3 h3)).2 4 (by decide))
      (fun u hu c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega)
      (fun v hv c hm => by have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hv).2; omega)
  have hmono14 : ∀ c v, isMatched F1 c v → isMatched F4 c v := fun c v h =>
    h4_mono c v (h3_mono c v (h3a_mono c v (h2_mono c v (h2a_mono c v h))))
  have hmono24 : ∀ c v, isMatched F2 c v → isMatched F4 c v := fun c v h =>
    h4_mono c v (h3_mono c v (h3a_mono c v h))
  -- Helper: finish once all X 0..X 3 are covered in F' extending F4!
  have hfinish : ∀ F' : MatchFamily H_large S,
      (∀ c v, isMatched F4 c v → isMatched F' c v) →
      (∀ i : Fin 5, ∀ v ∈ X i, 1 ≤ cov F' v) →
      ∃ F : MatchFamily H_large S,
        ∀ v : Fin n, 3 ≤ (∑ E ∈ H_large.filter (fun E => v ∈ E), (E.card - 1)) + cov F v := by
    intro F' hmono' hcovX
    refine ⟨F', fun v => ?_⟩
    rw [sum_deg_five B hBinj v]
    by_cases hvZ : v ∈ Z
    · have hcov3 : cov F' v = 3 := cov_eq_m_of_forall (fun c => hmono' c v (hmono14 c v (hF1_Z v hvZ c)))
      omega
    · have hvVS : ∃ i : Fin 5, v ∈ B i := by
        by_contra hnone; push_neg at hnone
        apply hvZ; refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
        simp only [mem_union, not_or]
        exact ⟨⟨⟨⟨hnone 0, hnone 1⟩, hnone 2⟩, hnone 3⟩, hnone 4⟩
      obtain ⟨i, hvi⟩ := hvVS
      by_cases htwo : ∃ j : Fin 5, j ≠ i ∧ v ∈ B j
      · obtain ⟨j, hji, hvj⟩ := htwo
        have := sum_deg_five_ge_two_blocks B hB3 v i j hji.symm hvi hvj; omega
      · push_neg at htwo
        have h1 := sum_deg_five_ge_one_block B v i hvi
        by_cases h4 : 4 ≤ (B i).card
        · omega
        · have h3 : (B i).card = 3 := by have := hB3 i; omega
          have hvA : v ∈ A i := by
            fin_cases i
            · change v ∈ B 0 \ (B 2 ∪ B 3 ∪ B 4); simp only [mem_sdiff, mem_union, not_or]
              exact ⟨hvi, ⟨htwo 2 (by decide), htwo 3 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 1 \ (B 2 ∪ B 3 ∪ B 4); simp only [mem_sdiff, mem_union, not_or]
              exact ⟨hvi, ⟨htwo 2 (by decide), htwo 3 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 2 \ (B 0 ∪ B 1 ∪ B 4); simp only [mem_sdiff, mem_union, not_or]
              exact ⟨hvi, ⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 3 \ (B 0 ∪ B 1 ∪ B 4); simp only [mem_sdiff, mem_union, not_or]
              exact ⟨hvi, ⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 4 (by decide)⟩
            · change v ∈ B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3); simp only [mem_sdiff, mem_union, not_or]
              exact ⟨hvi, ⟨⟨⟨htwo 0 (by decide), htwo 1 (by decide)⟩, htwo 2 (by decide)⟩, htwo 3 (by decide)⟩⟩
          have hvX : v ∈ X i := by dsimp only [X]; rw [if_pos h3]; exact hvA
          have := hcovX i v hvX; omega
  have hcov_mono_of : ∀ {F F' : MatchFamily H_large S}, (∀ c v, isMatched F c v → isMatched F' c v) → ∀ v, cov F v ≤ cov F' v := by
    intro F F' hm v; unfold cov; apply card_le_card; intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hm c v hc
  -- Step 2f / 2g: inspect whether V01_rem or V23_rem is nonempty!
  let W01 : Finset (Fin n) := V01.filter (fun v => cov F4 v = 0)
  let W23 : Finset (Fin n) := V23.filter (fun v => cov F4 v = 0)
  have hF4_other_cov : ∀ i : Fin 5, ∀ v ∈ X i, cov F4 v = 0 →
      ((i = 0 ∨ i = 1) → v ∈ W01) ∧ ((i = 2 ∨ i = 3) → v ∈ W23) := by
    intro i v hv hc0
    have hc3 : cov F3 v = 0 := by have := hcov_mono_of h4_mono v; omega
    constructor
    · rintro (rfl | rfl) <;> exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simp [hv], hc3⟩, hc0⟩
    · rintro (rfl | rfl) <;> exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simp [hv], hc3⟩, hc0⟩
  by_cases hW01 : W01.Nonempty
  · -- W23 = ∅! And W01 is wholly inside ONE of X 0 or X 1 (call it X i)!
    have hW23e : W23 = ∅ := h4_emp.resolve_left (nonempty_iff_ne_empty.mp hW01)
    have hex01 : ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ W01 ⊆ X i ∧ (B i).card = 3 := by
      obtain ⟨w, hw⟩ := hW01
      have hw3 : cov F3 w = 0 := (mem_filter.mp (mem_filter.mp hw).1).2
      have hw3a : cov F3a w = 0 := by have := hcov_mono_of h3_mono w; omega
      rcases mem_union.mp (mem_filter.mp (mem_filter.mp hw).1).1 with h0 | h1
      · have hU1e : U1.filter (fun v => cov F3 v = 0) = ∅ :=
          h3_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨h0, hw3a⟩, hw3⟩⟩)
        have hB0_3 : (B 0).card = 3 := by dsimp only [X] at h0; split_ifs at h0 with hc; exact hc; exact (notMem_empty w h0).elim
        refine ⟨0, Or.inl rfl, fun x hx => ?_, hB0_3⟩
        rcases mem_union.mp (mem_filter.mp (mem_filter.mp hx).1).1 with hx0 | hx1
        · exact hx0
        · exfalso; have hx3 := (mem_filter.mp (mem_filter.mp hx).1).2
          have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
          exact notMem_empty x (hU1e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨hx1, hx3a⟩, hx3⟩)
      · have hU0e : U0.filter (fun v => cov F3 v = 0) = ∅ :=
          h3_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨h1, hw3a⟩, hw3⟩⟩)
        have hB1_3 : (B 1).card = 3 := by dsimp only [X] at h1; split_ifs at h1 with hc; exact hc; exact (notMem_empty w h1).elim
        refine ⟨1, Or.inr rfl, fun x hx => ?_, hB1_3⟩
        rcases mem_union.mp (mem_filter.mp (mem_filter.mp hx).1).1 with hx0 | hx1
        · exfalso; have hx3 := (mem_filter.mp (mem_filter.mp hx).1).2
          have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
          exact notMem_empty x (hU0e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨hx0, hx3a⟩, hx3⟩)
        · exact hx1
    obtain ⟨i, hi01, hWsub, hBi3⟩ := hex01
    let Q2 : Finset (Fin n) := (B 2 ∪ B 3) \ (B i ∪ B 4)
    have hW_A : W01.card + min V01.card V23.card ≤ (A i).card := by
      have hV01_sub : V01 ⊆ X i := fun x hx => by
        rcases hi01 with rfl | rfl
        · rcases mem_union.mp (mem_filter.mp hx).1 with h0 | h1
          · exact h0
          · exfalso; obtain ⟨w, hw⟩ := hW01
            have hw0 : w ∈ X 0 := hWsub hw
            have hw3 : cov F3 w = 0 := (mem_filter.mp (mem_filter.mp hw).1).2
            have hw3a : cov F3a w = 0 := by have := hcov_mono_of h3_mono w; omega
            have hU1e : U1.filter (fun v => cov F3 v = 0) = ∅ :=
              h3_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨hw0, hw3a⟩, hw3⟩⟩)
            have hx3 := (mem_filter.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
            exact notMem_empty x (hU1e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨h1, hx3a⟩, hx3⟩)
        · rcases mem_union.mp (mem_filter.mp hx).1 with h0 | h1
          · exfalso; obtain ⟨w, hw⟩ := hW01
            have hw1 : w ∈ X 1 := hWsub hw
            have hw3 : cov F3 w = 0 := (mem_filter.mp (mem_filter.mp hw).1).2
            have hw3a : cov F3a w = 0 := by have := hcov_mono_of h3_mono w; omega
            have hU0e : U0.filter (fun v => cov F3 v = 0) = ∅ :=
              h3_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨hw1, hw3a⟩, hw3⟩⟩)
            have hx3 := (mem_filter.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
            exact notMem_empty x (hU0e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨h0, hx3a⟩, hx3⟩)
          · exact h1
      have hle : V01.card ≤ (A i).card := card_le_card (hV01_sub.trans (hX_sub_A i))
      change W01.card + min V01.card V23.card ≤ V01.card at h4_v01
      omega
    have hQ2_ge : (A i).card + 1 ≤ Q2.card := by
      have hid := two_disj_Q2_identity (B i) (B 2) (B 3) (B 4) h23 hBi3 (hB3 2) (hB3 3)
      have hs23 : (B 4 ∩ (B 2 ∪ B 3)).card ≤ 2 := by
        rw [inter_union_distrib_left]; have := card_union_le (B 4 ∩ B 2) (B 4 ∩ B 3)
        have := hBlin 4 2 (by decide); have := hBlin 4 3 (by decide); omega
      have hAeq : A i = B i \ (B 2 ∪ B 3 ∪ B 4) := by rcases hi01 with rfl | rfl <;> rfl
      rw [hAeq]; dsimp only [Q2]; omega
    have hF1_M2_le1 : (Q2.filter (fun v => isMatched F1 2 v)).card ≤ 1 := by
      apply hF1_M2_01 i hi01
      obtain ⟨w, hw⟩ := hW01
      have hw1 : cov F1 w = 0 := by have := hcov_mono_of hmono14 w; have := (mem_filter.mp hw).2; omega
      exact ⟨w, mem_filter.mpr ⟨hWsub hw, hw1⟩⟩
    have hQ2_m4 : (Q2.filter (fun v => isMatched F4 2 v)).card ≤ 1 + min V01.card V23.card := by
      have hsub : Q2.filter (fun v => isMatched F4 2 v) ⊆
          (Q2.filter (fun v => isMatched F1 2 v)) ∪ (V23.filter (fun v => isMatched F4 2 v)) := by
        intro v hv; obtain ⟨hvQ, hm4⟩ := mem_filter.mp hv
        rcases h4_only v hm4 with h3 | hV01 | hV23
        · exact mem_union_left _ (mem_filter.mpr ⟨hvQ, (hF3_M2 v).mp h3⟩)
        · exfalso; rcases mem_union.mp (mem_filter.mp hV01).1 with h0 | h1
          · rcases mem_union.mp (mem_sdiff.mp hvQ).1 with h2 | h3
            · exact (hA_only 0 v (hX_sub_A 0 h0)).2 2 (by decide) h2
            · exact (hA_only 0 v (hX_sub_A 0 h0)).2 3 (by decide) h3
          · rcases mem_union.mp (mem_sdiff.mp hvQ).1 with h2 | h3
            · exact (hA_only 1 v (hX_sub_A 1 h1)).2 2 (by decide) h2
            · exact (hA_only 1 v (hX_sub_A 1 h1)).2 3 (by decide) h3
        · exact mem_union_right _ (mem_filter.mpr ⟨hV23, hm4⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [h4_v23m] at hc; omega
    have hQ2_free : W01.card ≤ (Q2.filter (fun v => ¬ isMatched F4 2 v)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Q2) (p := fun v => isMatched F4 2 v)
      omega
    obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
      matchInto F4 2 W01 Q2
        (disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hv).2 (mem_union_left _ (hA_only i u (hX_sub_A i (hWsub hu))).1))
        (fun u hu v hv => hnot_H_A i u (hX_sub_A i (hWsub hu)) v fun hi' => (mem_sdiff.mp hv).2 (mem_union_left _ hi'))
        (fun u hu => by simpa [S] using (hA_only i u (hX_sub_A i (hWsub hu))).2 4 (by rcases hi01 with rfl | rfl <;> decide))
        (fun v hv => by simpa [S] using fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4))
        (fun u hu hm => by have := cov_ge_of_isMatched_one 2 hm; have := (mem_filter.mp hu).2; omega)
        (fun u hu v _ c' he => by have := cov_ge_of_isMatched_one c' ⟨{u, v}, he, mem_insert_self u {v}⟩; have := (mem_filter.mp hu).2; omega)
        hQ2_free
    refine hfinish F5 h5_mono fun k v hv => ?_
    by_cases hc4 : cov F4 v = 0
    · fin_cases k
      · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hF4_other_cov 0 v hv hc4).1 (Or.inl rfl)))
      · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hF4_other_cov 1 v hv hc4).1 (Or.inr rfl)))
      · exact (notMem_empty v (hW23e ▸ (hF4_other_cov 2 v hv hc4).2 (Or.inl rfl))).elim
      · exact (notMem_empty v (hW23e ▸ (hF4_other_cov 3 v hv hc4).2 (Or.inr rfl))).elim
      · have := hF2_X4 v hv; have := hcov_mono_of hmono24 v; omega
    · have := hcov_mono_of h5_mono v; omega
  · have hW01e : W01 = ∅ := not_nonempty_iff_eq_empty.mp hW01
    by_cases hW23 : W23.Nonempty
    · -- W23 is wholly inside ONE of X 2 or X 3 (call it X i, partner j = 5 - i)!
      have hex23 : ∃ i j : Fin 5, ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ W23 ⊆ X i ∧ (B i).card = 3 ∧
          W23.card + min U2.card U3.card + min V01.card V23.card ≤ (A i).card := by
        obtain ⟨w, hw⟩ := hW23
        have hw3 : cov F3 w = 0 := (mem_filter.mp (mem_filter.mp hw).1).2
        have hw3a : cov F3a w = 0 := by have := hcov_mono_of h3_mono w; omega
        have hw2 : cov F2 w = 0 := by have := hcov_mono_of h3a_mono w; omega
        rcases mem_union.mp (mem_filter.mp (mem_filter.mp hw).1).1 with h2 | h3
        · have hU3e : U3.filter (fun v => cov F3a v = 0) = ∅ :=
            h3a_emp.resolve_left (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨h2, hw2⟩, hw3a⟩⟩)
          have hB2_3 : (B 2).card = 3 := by dsimp only [X] at h2; split_ifs at h2 with hc; exact hc; exact (notMem_empty w h2).elim
          have hV23_sub : V23 ⊆ U2.filter (fun v => cov F3a v = 0) := fun x hx => by
            have hx3 := (mem_filter.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
            have hx2 : cov F2 x = 0 := by have := hcov_mono_of h3a_mono x; omega
            rcases mem_union.mp (mem_filter.mp hx).1 with h2' | h3'
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2', hx2⟩, hx3a⟩
            · exact (notMem_empty x (hU3e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨h3', hx2⟩, hx3a⟩)).elim
          have hle1 : V23.card ≤ (U2.filter (fun v => cov F3a v = 0)).card := card_le_card hV23_sub
          have hle2 : U2.card ≤ (A 2).card := card_le_card ((filter_subset _ _).trans (hX_sub_A 2))
          change W23.card + min V01.card V23.card ≤ V23.card at h4_v23
          exact ⟨2, 3, Or.inl ⟨rfl, rfl⟩, (filter_subset _ _).trans (hV23_sub.trans ((filter_subset _ _).trans (filter_subset _ _))), hB2_3, by omega⟩
        · have hU2e : U2.filter (fun v => cov F3a v = 0) = ∅ :=
            h3a_emp.resolve_right (nonempty_iff_ne_empty.mp ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨h3, hw2⟩, hw3a⟩⟩)
          have hB3_3 : (B 3).card = 3 := by dsimp only [X] at h3; split_ifs at h3 with hc; exact hc; exact (notMem_empty w h3).elim
          have hV23_sub : V23 ⊆ U3.filter (fun v => cov F3a v = 0) := fun x hx => by
            have hx3 := (mem_filter.mp hx).2
            have hx3a : cov F3a x = 0 := by have := hcov_mono_of h3_mono x; omega
            have hx2 : cov F2 x = 0 := by have := hcov_mono_of h3a_mono x; omega
            rcases mem_union.mp (mem_filter.mp hx).1 with h2' | h3'
            · exact (notMem_empty x (hU2e ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨h2', hx2⟩, hx3a⟩)).elim
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3', hx2⟩, hx3a⟩
          have hle1 : V23.card ≤ (U3.filter (fun v => cov F3a v = 0)).card := card_le_card hV23_sub
          have hle2 : U3.card ≤ (A 3).card := card_le_card ((filter_subset _ _).trans (hX_sub_A 3))
          change W23.card + min V01.card V23.card ≤ V23.card at h4_v23
          exact ⟨3, 2, Or.inr ⟨rfl, rfl⟩, (filter_subset _ _).trans (hV23_sub.trans ((filter_subset _ _).trans (filter_subset _ _))), hB3_3, by omega⟩
      obtain ⟨i, j, hij, hWsub, hBi3, hW_A⟩ := hex23
      let Q2 : Finset (Fin n) := (B 0 ∪ B 1) \ (B i ∪ B 4)
      have hQ2_id : (A i).card + 3 ≤ Q2.card + (B 4 ∩ (B 0 ∪ B 1)).card := by
        have hid := two_disj_Q2_identity (B i) (B 0) (B 1) (B 4) h01 hBi3 (hB3 0) (hB3 1)
        have hAeq : A i = B i \ (B 0 ∪ B 1 ∪ B 4) := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        rw [hAeq]; exact hid
      have hs01_le2 : (B 4 ∩ (B 0 ∪ B 1)).card ≤ 2 := by
        rw [inter_union_distrib_left]; have := card_union_le (B 4 ∩ B 0) (B 4 ∩ B 1)
        have := hBlin 4 0 (by decide); have := hBlin 4 1 (by decide); omega
      have hQ2_m4_sub : Q2.filter (fun v => isMatched F4 2 v) ⊆
          (Q2.filter (fun v => isMatched F1 2 v)) ∪ (V01.filter (fun v => isMatched F4 2 v)) := by
        intro v hv; obtain ⟨hvQ, hm4⟩ := mem_filter.mp hv
        rcases h4_only v hm4 with h3 | hV01 | hV23
        · exact mem_union_left _ (mem_filter.mpr ⟨hvQ, (hF3_M2 v).mp h3⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hV01, hm4⟩)
        · exfalso; rcases mem_union.mp (mem_filter.mp hV23).1 with h2 | h3
          · rcases mem_union.mp (mem_sdiff.mp hvQ).1 with h0 | h1
            · exact (hA_only 2 v (hX_sub_A 2 h2)).2 0 (by decide) h0
            · exact (hA_only 2 v (hX_sub_A 2 h2)).2 1 (by decide) h1
          · rcases mem_union.mp (mem_sdiff.mp hvQ).1 with h0 | h1
            · exact (hA_only 3 v (hX_sub_A 3 h3)).2 0 (by decide) h0
            · exact (hA_only 3 v (hX_sub_A 3 h3)).2 1 (by decide) h1
      have hV01m_le : (V01.filter (fun v => isMatched F4 2 v)).card ≤ min V01.card V23.card := le_of_eq h4_v01m
      have hQ2_m4_le : (Q2.filter (fun v => isMatched F4 2 v)).card ≤
          (Q2.filter (fun v => isMatched F1 2 v)).card + min V01.card V23.card := by
        have := (card_le_card hQ2_m4_sub).trans (card_union_le _ _); omega
      have hQ2_split := Finset.card_filter_add_card_filter_not (s := Q2) (p := fun v => isMatched F4 2 v)
      by_cases hfit : W23.card ≤ (Q2.filter (fun v => ¬ isMatched F4 2 v)).card
      · obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
          matchInto F4 2 W23 Q2
            (disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hv).2 (mem_union_left _ (hA_only i u (hX_sub_A i (hWsub hu))).1))
            (fun u hu v hv => hnot_H_A i u (hX_sub_A i (hWsub hu)) v fun hi' => (mem_sdiff.mp hv).2 (mem_union_left _ hi'))
            (fun u hu => by simpa [S] using (hA_only i u (hX_sub_A i (hWsub hu))).2 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
            (fun v hv => by simpa [S] using fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4))
            (fun u hu hm => by have := cov_ge_of_isMatched_one 2 hm; have := (mem_filter.mp hu).2; omega)
            (fun u hu v _ c' he => by have := cov_ge_of_isMatched_one c' ⟨{u, v}, he, mem_insert_self u {v}⟩; have := (mem_filter.mp hu).2; omega)
            hfit
        refine hfinish F5 h5_mono fun k v hv => ?_
        by_cases hc4 : cov F4 v = 0
        · fin_cases k
          · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 0 v hv hc4).1 (Or.inl rfl))).elim
          · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 1 v hv hc4).1 (Or.inr rfl))).elim
          · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hF4_other_cov 2 v hv hc4).2 (Or.inl rfl)))
          · exact cov_ge_of_isMatched_one 2 (h5_cov v ((hF4_other_cov 3 v hv hc4).2 (Or.inr rfl)))
          · have := hF2_X4 v hv; have := hcov_mono_of hmono24 v; omega
        · have := hcov_mono_of h5_mono v; omega
      · -- Q2 is short by 1! Forces z = 2 branch, k23 = 0, s01 = 2, U4 = ∅, M 0 untouched on V_S!
        have hne_i : ((X i).filter (fun v => cov F1 v = 0)).Nonempty := by
          obtain ⟨w, hw⟩ := hW23
          have hw1 : cov F1 w = 0 := by have := hcov_mono_of hmono14 w; have := (mem_filter.mp hw).2; omega
          exact ⟨w, mem_filter.mpr ⟨hWsub hw, hw1⟩⟩
        have hi23 : i = 2 ∨ i = 3 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
        have hbr := hF1_M2_23 i hi23 hne_i
        change (Q2.filter (fun v => isMatched F1 2 v)).card ≤ 1 ∨
            ((Q2.filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
             (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧ ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x)) at hbr
        have hright : (Q2.filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
            (∀ v, v ∉ Z → ¬ isMatched F1 0 v) ∧ ((X 4).card ≤ 2 → ∀ x ∈ X 4, 1 ≤ cov F1 x) :=
          hbr.resolve_left (fun hle1 => hfit (by omega))
        obtain ⟨hF1_le2, hM0_no, hX4_le2⟩ := hright
        have hk23_zero : min U2.card U3.card = 0 := by omega
        have hs01_eq2 : (B 4 ∩ (B 0 ∪ B 1)).card = 2 := by omega
        have hQ2_m1 : W23.card - 1 ≤ (Q2.filter (fun v => ¬ isMatched F4 2 v)).card := by omega
        have hX4_card_le1 : (X 4).card ≤ 1 := by
          dsimp only [X]; split_ifs with h43
          · have h1 := Finset.card_sdiff_add_card_inter (B 4) (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
            have hsub : B 4 ∩ (B 0 ∪ B 1) ⊆ B 4 ∩ (B 0 ∪ B 1 ∪ B 2 ∪ B 3) :=
              inter_subset_inter_left (subset_union_left.trans subset_union_left)
            have hle := card_le_card hsub
            change (B 4 \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card ≤ 1; omega
          · simp
        have hU4_emp : U4 = ∅ := filter_eq_empty_iff.mpr fun x hx h0 => by
          have := hX4_le2 (by omega) x hx; omega
        have hF4_M0_no : ∀ v, v ∉ Z → ¬ isMatched F4 0 v := fun v hvZ hm => by
          rw [h4_other 0 v (by decide), h3_other 0 v (by decide), h3a_zero hk23_zero, hF2_M0_of_U4emp hU4_emp] at hm
          exact hM0_no v hvZ hm
        -- Pick u0 ∈ W23 and v0 ∈ B j \ (B 0 u B 1), add {u0, v0} in M 0, then match W23.erase u0 into Q2 in M 2!
        obtain ⟨u0, hu0⟩ := hW23
        have hBj_m01 : 1 ≤ (B j \ (B 0 ∪ B 1)).card := by
          have := card_sdiff_union_ge (B j) (B 0) (B 1); have := hB3 j
          have := hBlin j 0 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          have := hBlin j 1 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide); omega
        obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (B j \ (B 0 ∪ B 1)).card)
        have hv0_j := (mem_sdiff.mp hv0).1; have hv0_01 := (mem_sdiff.mp hv0).2
        have hu0_A := hX_sub_A i (hWsub hu0)
        have hv0_notBi : v0 ∉ B i := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact disjoint_right.mp h23 hv0_j
          · exact disjoint_left.mp h23 hv0_j
        have hv0_notZ : v0 ∉ Z := fun hZ => hZ_notB v0 hZ j hv0_j
        have hu0_free4 : ∀ c : Fin 3, ¬ isMatched F4 c u0 := fun c hm => by
          have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu0).2; omega
        let F4b := addEdge F4 0 u0 v0
          (fun h => hv0_notBi (h ▸ (hA_only i u0 hu0_A).1))
          (hnot_H_A i u0 hu0_A v0 hv0_notBi)
          (by have h := hA_only i u0 hu0_A
              simp [S, h.2 0 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
                       h.2 1 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)])
          (by simpa [S] using hv0_01)
          (hu0_free4 0) (hF4_M0_no v0 hv0_notZ)
          (fun c' he => hu0_free4 c' ⟨_, he, by simp⟩)
        have hF4b_M2 : ∀ v, isMatched F4b 2 v ↔ isMatched F4 2 v := fun v => by
          rw [isMatched_addEdge_iff]; simp
        have hQ2_free' : (W23.erase u0).card ≤ (Q2.filter (fun v => ¬ isMatched F4b 2 v)).card := by
          have heq : Q2.filter (fun v => ¬ isMatched F4b 2 v) = Q2.filter (fun v => ¬ isMatched F4 2 v) := by
            ext v; simp only [mem_filter, hF4b_M2]
          rw [heq, card_erase_of_mem hu0]; exact hQ2_m1
        obtain ⟨F5, h5_mono, h5_cov, _, _, _, _⟩ :=
          matchInto F4b 2 (W23.erase u0) Q2
            (disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hv).2 (mem_union_left _ (hA_only i u (hX_sub_A i (hWsub (mem_of_mem_erase hu)))).1))
            (fun u hu v hv => hnot_H_A i u (hX_sub_A i (hWsub (mem_of_mem_erase hu))) v fun hi' => (mem_sdiff.mp hv).2 (mem_union_left _ hi'))
            (fun u hu => by simpa [S] using (hA_only i u (hX_sub_A i (hWsub (mem_of_mem_erase hu)))).2 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
            (fun v hv => by simpa [S] using fun h4 => (mem_sdiff.mp hv).2 (mem_union_right _ h4))
            (fun u hu hm => by
              rw [hF4b_M2] at hm
              have := cov_ge_of_isMatched_one 2 hm; have := (mem_filter.mp (mem_of_mem_erase hu)).2; omega)
            (fun u hu _ _ c' he => by
              have hu_free4 : ∀ c'', ¬ isMatched F4 c'' u := fun c'' hm => by
                have := cov_ge_of_isMatched_one c'' hm; have := (mem_filter.mp (mem_of_mem_erase hu)).2; omega
              have hne_u0 : u ≠ u0 := (mem_erase.mp hu).1
              have hne_v0 : u ≠ v0 := fun h => hv0_notBi (h ▸ (hA_only i u (hX_sub_A i (hWsub (mem_of_mem_erase hu)))).1)
              have hm4b : isMatched F4b c' u := ⟨_, he, by simp⟩
              rw [isMatched_addEdge_iff] at hm4b
              rcases hm4b with hm4 | ⟨_, h1 | h2⟩
              · exact hu_free4 c' hm4
              · exact hne_u0 h1
              · exact hne_v0 h2)
            hQ2_free'
        refine hfinish F5 (fun c v h => h5_mono c v ((isMatched_addEdge_iff ..).mpr (Or.inl h))) fun k v hv => ?_
        by_cases hc4 : cov F4 v = 0
        · fin_cases k
          · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 0 v hv hc4).1 (Or.inl rfl))).elim
          · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 1 v hv hc4).1 (Or.inr rfl))).elim
          · have hvW := (hF4_other_cov 2 v hv hc4).2 (Or.inl rfl)
            by_cases hvu : v = u0
            · subst hvu; exact cov_ge_of_isMatched_one 0 (h5_mono 0 v ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)))
            · exact cov_ge_of_isMatched_one 2 (h5_cov v (mem_erase.mpr ⟨hvu, hvW⟩))
          · have hvW := (hF4_other_cov 3 v hv hc4).2 (Or.inr rfl)
            by_cases hvu : v = u0
            · subst hvu; exact cov_ge_of_isMatched_one 0 (h5_mono 0 v ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)))
            · exact cov_ge_of_isMatched_one 2 (h5_cov v (mem_erase.mpr ⟨hvu, hvW⟩))
          · have := hF2_X4 v hv; have := hcov_mono_of hmono24 v; omega
        · have := hcov_mono_of (fun c x h => h5_mono c x ((isMatched_addEdge_iff ..).mpr (Or.inl h))) v; omega
    · -- Both W01 = ∅ and W23 = ∅: F4 already covers everything!
      have hW23e : W23 = ∅ := not_nonempty_iff_eq_empty.mp hW23
      refine hfinish F4 (fun _ _ h => h) fun k v hv => ?_
      by_cases hc4 : cov F4 v = 0
      · fin_cases k
        · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 0 v hv hc4).1 (Or.inl rfl))).elim
        · exact (notMem_empty v (hW01e ▸ (hF4_other_cov 1 v hv hc4).1 (Or.inr rfl))).elim
        · exact (notMem_empty v (hW23e ▸ (hF4_other_cov 2 v hv hc4).2 (Or.inl rfl))).elim
        · exact (notMem_empty v (hW23e ▸ (hF4_other_cov 3 v hv hc4).2 (Or.inr rfl))).elim
        · have := hF2_X4 v hv; have := hcov_mono_of hmono24 v; omega
      · omega

end TwoDisjointM3

section MainDispatch

private lemma color_of_perm_blocks {n m : ℕ} (hm : m ≤ n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (B : Fin 5 → Finset (Fin n)) (hHimg : (univ : Finset (Fin 5)).image B = L.filter (fun a => 3 ≤ a.card))
    (e : Equiv.Perm (Fin 5)) (col : Fin 5 → Fin m) (S : Fin m → Finset (Fin n))
    (hcol_disj : ∀ i j : Fin 5, i ≠ j → col i = col j → Disjoint (B (e i)) (B (e j)))
    (hS : ∀ i : Fin 5, B (e i) ⊆ S (col i))
    (F : MatchFamily ((univ : Finset (Fin 5)).image (B ∘ e)) S)
    (hFcov : ∀ v : Fin n, m ≤ (∑ X ∈ ((univ : Finset (Fin 5)).image (B ∘ e)).filter (fun X => v ∈ X), (X.card - 1)) + cov F v) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  let H_large := L.filter (fun a => 3 ≤ a.card)
  let B' : Fin 5 → Finset (Fin n) := B ∘ e
  have hB'img : (univ : Finset (Fin 5)).image B' = H_large := by
    dsimp only [H_large]; rw [← hHimg]; ext X; simp only [mem_image, mem_univ, true_and, B', Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by simpa using ha⟩⟩
  let idxOf (A : Finset (Fin n)) : Fin 5 :=
    if h : A ∈ H_large then (mem_image.mp (hB'img.symm ▸ h)).choose else 0
  have hidx_spec : ∀ A ∈ H_large, B' (idxOf A) = A := fun A hA => by
    dsimp only [idxOf]; rw [dif_pos hA]
    exact (mem_image.mp (hB'img.symm ▸ hA)).choose_spec.2
  let colL : Finset (Fin n) → Fin m := fun A => col (idxOf A)
  have hcolL : ∀ A ∈ H_large, ∀ C ∈ H_large, A ≠ C → (A ∩ C).Nonempty → colL A ≠ colL C := by
    intro A hA C hC hne hne_inter hceq
    have hidx_ne : idxOf A ≠ idxOf C := fun h => hne (by rw [← hidx_spec A hA, ← hidx_spec C hC, h])
    have hd := hcol_disj (idxOf A) (idxOf C) hidx_ne hceq
    obtain ⟨v, hv⟩ := hne_inter
    rw [← hidx_spec A hA, ← hidx_spec C hC] at hv
    exact disjoint_left.mp hd (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have hSL : ∀ A ∈ H_large, A ⊆ S (colL A) := fun A hA => by
    have h := hS (idxOf A); change B' (idxOf A) ⊆ S (colL A) at h; rwa [hidx_spec A hA] at h
  let F' : MatchFamily H_large S :=
    { M := F.M
      card_two := F.card_two
      not_sub := fun c e' he X hX => F.not_sub c e' he X (hB'img ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj }
  exact color_of_matchFamily hm L hsize hlin colL hcolL S hSL F' (fun v => by
    have h := hFcov v
    have hsum : (∑ X ∈ ((univ : Finset (Fin 5)).image (B ∘ e)).filter (fun X => v ∈ X), (X.card - 1)) =
        ∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1) := by rw [hB'img]
    rw [hsum] at h; exact h)

private lemma perm_from_four (i j k l : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j ∧ e 2 = k ∧ e 3 = l := by
  have hcard : ((univ : Finset (Fin 5)) \ {i, j, k, l}).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hij, hik, hil]),
        card_insert_of_notMem (by simp [hjk, hjl]), card_pair hkl]
  obtain ⟨r, hreq⟩ := card_eq_one.mp hcard
  have hr := mem_sdiff.mp (hreq ▸ mem_singleton_self r)
  simp only [mem_insert, mem_singleton, not_or] at hr
  let f : Fin 5 → Fin 5 := ![i, j, k, l, r]
  have hfinj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact absurd hab hij | exact absurd hab hij.symm
            | exact absurd hab hik | exact absurd hab hik.symm
            | exact absurd hab hil | exact absurd hab hil.symm
            | exact absurd hab hjk | exact absurd hab hjk.symm
            | exact absurd hab hjl | exact absurd hab hjl.symm
            | exact absurd hab hkl | exact absurd hab hkl.symm
            | exact absurd hab (Ne.symm hr.2.1) | exact absurd hab hr.2.1
            | exact absurd hab (Ne.symm hr.2.2.1) | exact absurd hab hr.2.2.1
            | exact absurd hab (Ne.symm hr.2.2.2.1) | exact absurd hab hr.2.2.2.1
            | exact absurd hab (Ne.symm hr.2.2.2.2) | exact absurd hab hr.2.2.2.2
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), rfl, rfl, rfl, rfl⟩

private lemma perm_from_three (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  have hcard : ((univ : Finset (Fin 5)) \ {i, j, k}).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]
  obtain ⟨r, s, hrs, hreq⟩ := card_eq_two.mp hcard
  have hr := mem_sdiff.mp (hreq ▸ mem_insert_self r {s})
  simp only [mem_insert, mem_singleton, not_or] at hr
  obtain ⟨e, h0, h1, h2, _⟩ := perm_from_four i j k r hij hik (Ne.symm hr.2.1) hjk (Ne.symm hr.2.2.1) (Ne.symm hr.2.2.2)
  exact ⟨e, h0, h1, h2⟩

private lemma perm_from_two (i j : Fin 5) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j := by
  have hcard : ((univ : Finset (Fin 5)) \ {i, j}).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < ((univ : Finset (Fin 5)) \ {i, j}).card)
  have hk' := mem_sdiff.mp hk; simp only [mem_insert, mem_singleton, not_or] at hk'
  obtain ⟨e, h0, h1, _⟩ := perm_from_three i j k hij (Ne.symm hk'.2.1) (Ne.symm hk'.2.2)
  exact ⟨e, h0, h1⟩

lemma solve_five_large_blocks {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcard5 : (L.filter (fun a => 3 ≤ a.card)).card = 5) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  let H_large := L.filter (fun a => 3 ≤ a.card)
  obtain ⟨B0, B1, B2, B3, B4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hHeq⟩ :=
    exists_five_of_card_eq_five hcard5
  let B : Fin 5 → Finset (Fin n) := ![B0, B1, B2, B3, B4]
  have hBinj : Function.Injective B := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [B] at hij <;>
      first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
            | exact (h02 hij).elim | exact (h02 hij.symm).elim
            | exact (h03 hij).elim | exact (h03 hij.symm).elim
            | exact (h04 hij).elim | exact (h04 hij.symm).elim
            | exact (h12 hij).elim | exact (h12 hij.symm).elim
            | exact (h13 hij).elim | exact (h13 hij.symm).elim
            | exact (h14 hij).elim | exact (h14 hij.symm).elim
            | exact (h23 hij).elim | exact (h23 hij.symm).elim
            | exact (h24 hij).elim | exact (h24 hij.symm).elim
            | exact (h34 hij).elim | exact (h34 hij.symm).elim
  have hHimg : (univ : Finset (Fin 5)).image B = H_large := by
    dsimp only [H_large]; rw [hHeq]; ext X
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [B]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hBmem : ∀ i : Fin 5, B i ∈ H_large := fun i => hHimg ▸ mem_image_of_mem B (mem_univ i)
  have hBL : ∀ i : Fin 5, B i ∈ L := fun i => (mem_filter.mp (hBmem i)).1
  have hB3 : ∀ i : Fin 5, 3 ≤ (B i).card := fun i => (mem_filter.mp (hBmem i)).2
  have hBlin : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).card ≤ 1 := fun i j hij =>
    hlin (B i) (hBL i) (B j) (hBL j) (fun h => hij (hBinj h))
  have hn5 : 5 ≤ n := by
    have h1 := card_sdiff_pair_ge (hB3 1) (hBlin 1 0 (by decide))
    have h2 : (B 0 ∪ B 1).card = (B 0).card + (B 1 \ B 0).card := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
    have h3 : (B 0 ∪ B 1).card ≤ n := by
      calc (B 0 ∪ B 1).card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by rw [card_univ, Fintype.card_fin]
    have := hB3 0; omega
  -- Case 1: Two vertex-disjoint non-edges!
  by_cases h2disj : ∃ i j k l : Fin 5,
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ Disjoint (B i) (B j) ∧ Disjoint (B k) (B l)
  · obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, hBij, hBkl⟩ := h2disj
    obtain ⟨e, he0, he1, he2, he3⟩ := perm_from_four i j k l hij hik hil hjk hjl hkl
    have hd01 : Disjoint (B (e 0)) (B (e 1)) := by rw [he0, he1]; exact hBij
    have hd23 : Disjoint (B (e 2)) (B (e 3)) := by rw [he2, he3]; exact hBkl
    obtain ⟨F, hFcov⟩ := solve_two_disjoint_m3 (B ∘ e) (hBinj.comp e.injective) (fun a => hB3 (e a))
      (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab)) hd01 hd23
    exact color_of_perm_blocks (by omega : 3 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 1, 2]
      ![B (e 0) ∪ B (e 1), B (e 2) ∪ B (e 3), B (e 4)]
      (fun a b hab hcol => by
        fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;>
          first | exact hd01 | exact hd01.symm | exact hd23 | exact hd23.symm)
      (fun a => by fin_cases a <;> simp [subset_union_left, subset_union_right]) F hFcov
  · -- Case 2: Three pairwise disjoint blocks (and no 2-matching of non-edges outside -> K_{2,3}+e)!
    by_cases h3disj : ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        Disjoint (B i) (B j) ∧ Disjoint (B i) (B k) ∧ Disjoint (B j) (B k)
    · obtain ⟨i, j, k, hij, hik, hjk, hBij, hBik, hBjk⟩ := h3disj
      obtain ⟨e, he0, he1, he2⟩ := perm_from_three i j k hij hik hjk
      let B' := B ∘ e
      have hd01 : Disjoint (B' 0) (B' 1) := by dsimp [B']; rw [he0, he1]; exact hBij
      have hd02 : Disjoint (B' 0) (B' 2) := by dsimp [B']; rw [he0, he2]; exact hBik
      have hd12 : Disjoint (B' 1) (B' 2) := by dsimp [B']; rw [he1, he2]; exact hBjk
      have hne_cross : ∀ a b : Fin 5, a ≠ b → (a = 3 ∨ a = 4 ∨ b = 3 ∨ b = 4) → (B' a ∩ B' b).Nonempty := by
        intro a b hab hor
        by_contra hnot
        have hd : Disjoint (B' a) (B' b) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
        -- Find a pair among {0, 1, 2} disjoint from {a, b}!
        have hex : ∃ u v : Fin 5, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ Disjoint (B' u) (B' v) := by
          fin_cases a <;> fin_cases b <;> simp at hab hor ⊢
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, hd12⟩
          · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, hd02⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
          · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, hd01⟩
        obtain ⟨u, v, huv, hua, hub, hva, hvb, hduv⟩ := hex
        exact h2disj ⟨e a, e b, e u, e v, e.injective.ne hab, e.injective.ne hua.symm, e.injective.ne hva.symm,
          e.injective.ne hub.symm, e.injective.ne hvb.symm, e.injective.ne huv, hd, hduv⟩
      obtain ⟨p34, hp34⟩ := hne_cross 3 4 (by decide) (Or.inl rfl)
      obtain ⟨hp34_3, hp34_4⟩ := mem_inter.mp hp34
      by_cases hp2 : p34 ∈ B' 2
      · obtain ⟨F, hFcov⟩ := solve_K23e_subB B' (hBinj.comp e.injective) (fun a => hB3 (e a))
          (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab)) hd01 hd02 hd12
          p34 hp2 hp34_3 hp34_4
          (hne_cross 0 3 (by decide) (by decide)) (hne_cross 0 4 (by decide) (by decide))
          (hne_cross 1 3 (by decide) (by decide)) (hne_cross 1 4 (by decide) (by decide))
        exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 2, 3]
          ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)]
          (fun a b hab hcol => by fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;> first | exact hd01 | exact hd01.symm)
          (fun a => by fin_cases a <;> simp [subset_union_left, subset_union_right]) F hFcov
      · by_cases hp1 : p34 ∈ B' 1
        · let e' : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans e
          have he'0 : e' 0 = e 0 := by change e (Equiv.swap (1 : Fin 5) 2 0) = e 0; rw [show Equiv.swap (1 : Fin 5) 2 0 = 0 by decide]
          have he'1 : e' 1 = e 2 := by change e (Equiv.swap (1 : Fin 5) 2 1) = e 2; rw [show Equiv.swap (1 : Fin 5) 2 1 = 2 by decide]
          have he'2 : e' 2 = e 1 := by change e (Equiv.swap (1 : Fin 5) 2 2) = e 1; rw [show Equiv.swap (1 : Fin 5) 2 2 = 1 by decide]
          have he'3 : e' 3 = e 3 := by change e (Equiv.swap (1 : Fin 5) 2 3) = e 3; rw [show Equiv.swap (1 : Fin 5) 2 3 = 3 by decide]
          have he'4 : e' 4 = e 4 := by change e (Equiv.swap (1 : Fin 5) 2 4) = e 4; rw [show Equiv.swap (1 : Fin 5) 2 4 = 4 by decide]
          obtain ⟨F, hFcov⟩ := solve_K23e_subB (B ∘ e') (hBinj.comp e'.injective) (fun a => hB3 (e' a))
            (fun a b hab => hBlin (e' a) (e' b) (e'.injective.ne hab))
            (by dsimp; rw [he'0, he'1]; exact hd02) (by dsimp; rw [he'0, he'2]; exact hd01) (by dsimp; rw [he'1, he'2]; exact hd12.symm)
            p34 (by dsimp; rw [he'2]; exact hp1) (by dsimp; rw [he'3]; exact hp34_3) (by dsimp; rw [he'4]; exact hp34_4)
            (by dsimp; rw [he'0, he'3]; exact hne_cross 0 3 (by decide) (by decide))
            (by dsimp; rw [he'0, he'4]; exact hne_cross 0 4 (by decide) (by decide))
            (by dsimp; rw [he'1, he'3]; exact hne_cross 2 3 (by decide) (by decide))
            (by dsimp; rw [he'1, he'4]; exact hne_cross 2 4 (by decide) (by decide))
          exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e' ![0, 0, 1, 2, 3]
            ![B (e' 0) ∪ B (e' 1), B (e' 2), B (e' 3), B (e' 4)]
            (fun a b hab hcol => by
              fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢
              · rw [he'0, he'1]; exact hd02
              · rw [he'0, he'1]; exact hd02.symm)
            (fun a => by fin_cases a <;> simp [subset_union_left, subset_union_right]) F hFcov
        · by_cases hp0 : p34 ∈ B' 0
          · let e' : Equiv.Perm (Fin 5) := (Equiv.swap 0 2).trans e
            have he'0 : e' 0 = e 2 := by change e (Equiv.swap (0 : Fin 5) 2 0) = e 2; rw [show Equiv.swap (0 : Fin 5) 2 0 = 2 by decide]
            have he'1 : e' 1 = e 1 := by change e (Equiv.swap (0 : Fin 5) 2 1) = e 1; rw [show Equiv.swap (0 : Fin 5) 2 1 = 1 by decide]
            have he'2 : e' 2 = e 0 := by change e (Equiv.swap (0 : Fin 5) 2 2) = e 0; rw [show Equiv.swap (0 : Fin 5) 2 2 = 0 by decide]
            have he'3 : e' 3 = e 3 := by change e (Equiv.swap (0 : Fin 5) 2 3) = e 3; rw [show Equiv.swap (0 : Fin 5) 2 3 = 3 by decide]
            have he'4 : e' 4 = e 4 := by change e (Equiv.swap (0 : Fin 5) 2 4) = e 4; rw [show Equiv.swap (0 : Fin 5) 2 4 = 4 by decide]
            obtain ⟨F, hFcov⟩ := solve_K23e_subB (B ∘ e') (hBinj.comp e'.injective) (fun a => hB3 (e' a))
              (fun a b hab => hBlin (e' a) (e' b) (e'.injective.ne hab))
              (by dsimp; rw [he'0, he'1]; exact hd12.symm) (by dsimp; rw [he'0, he'2]; exact hd02.symm) (by dsimp; rw [he'1, he'2]; exact hd01.symm)
              p34 (by dsimp; rw [he'2]; exact hp0) (by dsimp; rw [he'3]; exact hp34_3) (by dsimp; rw [he'4]; exact hp34_4)
              (by dsimp; rw [he'0, he'3]; exact hne_cross 2 3 (by decide) (by decide))
              (by dsimp; rw [he'0, he'4]; exact hne_cross 2 4 (by decide) (by decide))
              (by dsimp; rw [he'1, he'3]; exact hne_cross 1 3 (by decide) (by decide))
              (by dsimp; rw [he'1, he'4]; exact hne_cross 1 4 (by decide) (by decide))
            exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e' ![0, 0, 1, 2, 3]
              ![B (e' 0) ∪ B (e' 1), B (e' 2), B (e' 3), B (e' 4)]
              (fun a b hab hcol => by
                fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢
                · rw [he'0, he'1]; exact hd12.symm
                · rw [he'0, he'1]; exact hd12)
              (fun a => by fin_cases a <;> simp [subset_union_left, subset_union_right]) F hFcov
          · obtain ⟨F, hFcov⟩ := solve_K23e_subA B' (hBinj.comp e.injective) (fun a => hB3 (e a))
              (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab)) hd01 hd02 hd12
              p34 hp34_3 hp34_4 hp0 hp1 hp2
              (hne_cross 0 3 (by decide) (by decide)) (hne_cross 0 4 (by decide) (by decide))
              (hne_cross 1 3 (by decide) (by decide)) (hne_cross 1 4 (by decide) (by decide))
              (hne_cross 2 3 (by decide) (by decide)) (hne_cross 2 4 (by decide) (by decide))
            exact color_of_perm_blocks (by omega : 3 ≤ n) L hsize hlin B hHimg e ![0, 0, 0, 1, 2]
              ![B (e 0) ∪ B (e 1) ∪ B (e 2), B (e 3), B (e 4)]
              (fun a b hab hcol => by
                fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;>
                  first | exact hd01 | exact hd01.symm | exact hd02 | exact hd02.symm | exact hd12 | exact hd12.symm)
              (fun a => by
                fin_cases a
                · exact subset_union_left.trans subset_union_left
                · exact subset_union_right.trans subset_union_left
                · exact subset_union_right
                · exact Subset.rfl
                · exact Subset.rfl) F hFcov
    · -- Case 3: At least one disjoint pair (and complement is a star -> chi4)!
      by_cases h1disj : ∃ i j : Fin 5, i ≠ j ∧ Disjoint (B i) (B j)
      · obtain ⟨i, j, hij, hBij⟩ := h1disj
        -- Show either all disjoint pairs touch i, or all disjoint pairs touch j!
        have hstar : (∃ c d : Fin 5, c ≠ d ∧ Disjoint (B c) (B d) ∧
            ∀ a b : Fin 5, a ≠ c → b ≠ c → a ≠ b → (B a ∩ B b).Nonempty) := by
          by_cases h_i_center : ∀ a b : Fin 5, a ≠ i → b ≠ i → a ≠ b → (B a ∩ B b).Nonempty
          · exact ⟨i, j, hij, hBij, h_i_center⟩
          · push_neg at h_i_center
            obtain ⟨a, b, hai, hbi, hab, he⟩ := h_i_center
            have hBab : Disjoint (B a) (B b) := disjoint_iff_inter_eq_empty.mpr he
            -- Since ¬h2disj, {a, b} must intersect {i, j}; since a, b ≠ i, one of a, b equals j!
            have hj_eq : a = j ∨ b = j := by
              by_contra hno; push_neg at hno
              exact h2disj ⟨i, j, a, b, hij, hai.symm, hbi.symm, hno.1.symm, hno.2.symm, hab, hBij, hBab⟩
            -- Now show j is the star center!
            refine ⟨j, i, hij.symm, hBij.symm, fun u v huj hvj huv => ?_⟩
            by_contra hnot
            have hBuv : Disjoint (B u) (B v) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
            -- Pick k ≠ i, j with Disjoint (B j) (B k) from {a, b}:
            have hk_ex : ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ Disjoint (B j) (B k) := by
              rcases hj_eq with rfl | rfl
              · exact ⟨b, hbi, hab.symm, hBab⟩
              · exact ⟨a, hai, hab, hBab.symm⟩
            obtain ⟨k, hki, hkj, hBjk⟩ := hk_ex
            -- {u, v} must hit {i, j} (by ¬h2disj on (i, j) and (u, v)), and u, v ≠ j, so one of u, v is i!
            have hi_eq : u = i ∨ v = i := by
              by_contra hno; push_neg at hno
              exact h2disj ⟨i, j, u, v, hij, hno.1.symm, hno.2.symm, huj.symm, hvj.symm, huv, hBij, hBuv⟩
            -- Pick l ≠ i, j with Disjoint (B i) (B l) from {u, v}:
            have hl_ex : ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ Disjoint (B i) (B l) := by
              rcases hi_eq with rfl | rfl
              · exact ⟨v, huv.symm, hvj, hBuv⟩
              · exact ⟨u, huv, huj, hBuv.symm⟩
            obtain ⟨l, hli, hlj, hBil⟩ := hl_ex
            by_cases hkl : k = l
            · subst hkl; exact h3disj ⟨i, j, k, hij, hki.symm, hkj.symm, hBij, hBil, hBjk⟩
            · exact h2disj ⟨i, l, j, k, hli.symm, hij, hki.symm, hlj, Ne.symm hkl, hkj.symm, hBil, hBjk⟩
        obtain ⟨c, d, hcd, hBcd, hK4⟩ := hstar
        obtain ⟨e, he0, he1⟩ := perm_from_two c d hcd
        have hd01 : Disjoint (B (e 0)) (B (e 1)) := by rw [he0, he1]; exact hBcd
        obtain ⟨F, hFcov⟩ := solve_chi4 (B ∘ e) (hBinj.comp e.injective) (fun a => hB3 (e a))
          (fun a b hab => hBlin (e a) (e b) (e.injective.ne hab)) hd01
          (fun a b ha hb hab => hK4 (e a) (e b) (fun h => ha (e.injective (h.trans he0.symm)))
            (fun h => hb (e.injective (h.trans he0.symm))) (e.injective.ne hab))
        exact color_of_perm_blocks (by omega : 4 ≤ n) L hsize hlin B hHimg e ![0, 0, 1, 2, 3]
          ![B (e 0) ∪ B (e 1), B (e 2), B (e 3), B (e 4)]
          (fun a b hab hcol => by fin_cases a <;> fin_cases b <;> simp at hab hcol ⊢ <;> first | exact hd01 | exact hd01.symm)
          (fun a => by fin_cases a <;> simp [subset_union_left, subset_union_right]) F hFcov
      · -- Case 4: K_5!
        push_neg at h1disj
        have hK5 : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty := fun i j hij =>
          not_disjoint_iff_nonempty_inter.mp (h1disj i j hij)
        obtain ⟨F, hFcov⟩ := solve_K5 B hBinj hB3 hBlin hK5
        exact color_of_perm_blocks hn5 L hsize hlin B hHimg (Equiv.refl _) id B
          (fun a b hab hcol => (hab hcol).elim) (fun _ => Subset.rfl) F hFcov

end MainDispatch

end E19H3Proof

theorem OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H3 : OMA.R_Erdos19_erdos_19_R2_H1_R1.H3 := by
  intro n L _b hsize hlin _hcov hcard5 _hb _hb3 _hmax _hdef _hn _hd
  exact E19H3Proof.solve_five_large_blocks L hsize hlin hcard5

-- Step proof (proverF1i for @YevhenDiachenko0): drop the extra list hypothesis.
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1.H2 :=
  fun n L b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ => OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H3 n L b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

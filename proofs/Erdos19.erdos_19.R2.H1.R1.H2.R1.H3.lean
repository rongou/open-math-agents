import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos19.erdos_19.R2.H1.R1.H2.lean (author @Cameron-Lyons)
-- Everything below is copied verbatim from that merged proof, with its final theorem renamed
-- from OMA.solution to OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H2; this step adds the (n, b.card) list hypothesis to that statement.

/-!
# Erdős-Faber-Lovász for linear spaces with four large blocks

We prove `OMA.R_Erdos19_erdos_19_R2_H1_R1.H2`, establishing that every finite complete linear space
on `Fin n` with exactly four large blocks (blocks of cardinality at least 3) admits a proper
`n`-edge-coloring.

The proof works uniformly for all orders `n` via matching extension and Vizing's theorem
(`VizingCore.vizing_theorem`):
1. Given a proper `m`-coloring of the four large blocks with color supports `S c` and edge-disjoint
   matchings `M c` in the 2-edge complement graph avoiding `S c`, if every vertex `v` satisfies
   `m ≤ ∑_{B ∋ v} (|B| - 1) + cov M v`, then the remaining 2-edge graph has maximum degree at most
   `n - m - 1`, so `VizingCore.vizing_theorem` colors it with the remaining `n - m` colors.
2. If all four large blocks pairwise intersect (`K_4` intersection graph), they form either a
   4-star (Type I), a 3-star plus transversal (Type II), or six distinct pairwise intersections
   (Type III). Each type admits an explicit closed-form `m = 4` matching family using circle-method
   factorizations on the outside vertex set `Z`.
3. If two large blocks are disjoint (`B₀ ∩ B₁ = ∅`), assigning them the same color gives `m = 3`
   supports `S 0 = B₀ ∪ B₁`, `S 1 = B₂`, `S 2 = B₃`, where only `Z` (demand 3) and degree-1 vertices
   of size-3 blocks (demand 1) require coverage. A balanced 3-stage matching construction covers all
   demands with zero leftover deficit.
-/

namespace E19H2Proof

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

end E19H2Proof

namespace E19H2Proof

open Finset
open scoped Classical

section K4Cases

/-- Helper: build `F_Z` for `m = 4` when `Z.card ≤ 4` given two distinct free pool vertices
`q0 c, q1 c ∈ V \ (Z ∪ B c)` for each `c : Fin 4` (with `q0 0, q0 1, q0 2, q0 3` or explicit cross-distinctness).
Actually, for Types I, II, III we write `solveK4_type3`, `solveK4_type2`, `solveK4_type1` directly
using `mfOfPairs`, `circleZFamily`, and `unionMF`. -/

private def type3_ne (k : ℕ) (a b : Fin 11) : Bool :=
  if a.1 < 7 + k ∧ b.1 < 7 + k then
    if a == b then false
    else if a.1 == 6 then b.1 != 0
    else if b.1 == 6 then a.1 != 0
    else true
  else false

private def type3_good (k : ℕ) (a b : Fin 11) : Bool :=
  (a.1 < 7 + k && b.1 < 7 + k) && (7 ≤ a.1 || 7 ≤ b.1)

private def type3_avoids (k : ℕ) (c : Fin 4) (a : Fin 11) : Bool :=
  (a.1 < 7 + k) &&
  match a.1 with
  | 0 => c == 2 || c == 3
  | 1 => c == 1 || c == 3
  | 2 => c == 1 || c == 2
  | 3 => c == 0 || c == 3
  | 4 => c == 0 || c == 2
  | 5 => c == 0 || c == 1
  | 6 => c == 3
  | _ => true

private def type3_Tz1 : Fin 4 → List (Fin 11 × Fin 11) :=
  ![ [(7, 5)], [(7, 2)], [(7, 0)], [(7, 3)] ]

private def type3_Tz2 : Fin 4 → List (Fin 11 × Fin 11) :=
  ![ [(7, 8)], [(7, 1), (8, 2)], [(7, 0), (8, 4)], [(7, 3), (8, 1)] ]

private def type3_Tz3 : Fin 4 → List (Fin 11 × Fin 11) :=
  ![ [(8, 9), (7, 4)], [(7, 9), (8, 2)], [(7, 8), (9, 4)], [(7, 1), (8, 3), (9, 6)] ]

private def type3_Tz4 : Fin 4 → List (Fin 11 × Fin 11) :=
  ![ [(7, 8), (9, 4), (10, 5)], [(9, 10), (7, 1), (8, 2)], [(7, 9), (8, 0), (10, 4)], [(8, 10), (7, 3), (9, 1)] ]

private def type3_covZ (k : ℕ) (T : Fin 4 → List (Fin 11 × Fin 11)) : Bool :=
  (List.finRange 4).all (fun r => !(r.1 < k) ||
    (List.finRange 4).all (fun c => (T c).any (fun q => q.1.1 == 7 + r.1 || q.2.1 == 7 + r.1)))

private def type3_hitZ (k : ℕ) (T : Fin 4 → List (Fin 11 × Fin 11)) : Bool :=
  (List.finRange 4).all (fun c => (T c).all (fun q => (7 ≤ q.1.1 && q.1.1 < 7 + k) || (7 ≤ q.2.1 && q.2.1 < 7 + k)))

private def type3_coreOk (omitX2 : Bool) (k : ℕ) (T : Fin 4 → List (Fin 11 × Fin 11)) : Bool :=
  let ok (c : Fin 4) (a : Fin 11) : Bool :=
    (7 ≤ a.1 && a.1 < 7 + k) ||
    match c.1 with
    | 0 => a.1 < 6 && a.1 != 3
    | 1 => a.1 < 6 && a.1 != 5
    | 2 => a.1 < 6 && a.1 != 2
    | _ => omitX2 || (a.1 < 6 && a.1 != 0)
  (List.finRange 4).all (fun c => (T c).all (fun q => ok c q.1 && ok c q.2))

private lemma chk_t3_z1 : checkIdxTable (type3_ne 1) (type3_good 1) (type3_avoids 1) type3_Tz1 = true ∧
    type3_covZ 1 type3_Tz1 = true ∧ type3_hitZ 1 type3_Tz1 = true ∧ type3_coreOk false 1 type3_Tz1 = true := by decide

private lemma chk_t3_z2 : checkIdxTable (type3_ne 2) (type3_good 2) (type3_avoids 2) type3_Tz2 = true ∧
    type3_covZ 2 type3_Tz2 = true ∧ type3_hitZ 2 type3_Tz2 = true ∧ type3_coreOk false 2 type3_Tz2 = true := by decide

private lemma chk_t3_z3 : checkIdxTable (type3_ne 3) (type3_good 3) (type3_avoids 3) type3_Tz3 = true ∧
    type3_covZ 3 type3_Tz3 = true ∧ type3_hitZ 3 type3_Tz3 = true ∧ type3_coreOk true 3 type3_Tz3 = true := by decide

private lemma chk_t3_z4 : checkIdxTable (type3_ne 4) (type3_good 4) (type3_avoids 4) type3_Tz4 = true ∧
    type3_covZ 4 type3_Tz4 = true ∧ type3_hitZ 4 type3_Tz4 = true ∧ type3_coreOk false 4 type3_Tz4 = true := by decide

private lemma chk_t3_z3_t2 : (type3_Tz3 3).any (fun p => (p.1 == 6) || (p.2 == 6)) = true := by decide

private lemma type3_build_idx {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (Z : Finset (Fin n)) (p : Fin 6 → Fin n) (t2 : Fin n)
    (mkCore : Bool → MatchFamily ((univ : Finset (Fin 4)).image B) B)
    (xOpt : Fin 4 → Option (Fin n))
    (hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i)
    (hp_inj : Function.Injective p)
    (hp_notZ : ∀ a : Fin 6, p a ∉ Z)
    (hp_av : ∀ (c : Fin 4) (a : Fin 6),
      (match a.1 with | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
                      | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true →
      p a ∉ B c)
    (ht2_n3 : t2 ∉ B 3) (ht2_notZ : t2 ∉ Z) (ht2_ne_p : ∀ a : Fin 6, a.1 ≠ 0 → t2 ≠ p a)
    (ht2_eq : ∀ x, xOpt 2 = some x → t2 = x)
    (hcore_notZ : ∀ omitX2 c, ∀ e ∈ (mkCore omitX2).M c, ∀ v ∈ e, v ∉ Z)
    (hcore_cov : ∀ omitX2 (i : Fin 4) x, xOpt i = some x → (omitX2 = false ∨ i ≠ 2) → 1 ≤ cov (mkCore omitX2) x)
    (hcore_free_p : ∀ omitX2 (c : Fin 4) (a : Fin 6),
      (match c.1 with | 0 => a.1 != 3 | 1 => a.1 != 5 | 2 => a.1 != 2 | _ => a.1 != 0) = true →
      ¬ isMatched (mkCore omitX2) c (p a))
    (hcore_m3_empty : ∀ v, ¬ isMatched (mkCore true) 3 v)
    (hcov_suff : ∀ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched F c v) →
      (∀ i : Fin 4, ∀ x, xOpt i = some x → 1 ≤ cov F x) →
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v)
    (omitX2 : Bool) (k : ℕ) (zs : Fin 4 → Fin n)
    (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z)
    (hzne : ∀ r s : Fin 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
    (hZsub : ∀ v ∈ Z, ∃ r : Fin 4, r.1 < k ∧ v = zs r)
    (T : Fin 4 → List (Fin 11 × Fin 11))
    (hchk : checkIdxTable (type3_ne k) (type3_good k) (type3_avoids k) T = true)
    (hcovZ : type3_covZ k T = true)
    (hhitB : type3_hitZ k T = true)
    (hcoreB : type3_coreOk omitX2 k T = true)
    (hextra : omitX2 = true → (T 3).any (fun q => (q.1 == 6) || (q.2 == 6)) = true) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 4)).image B
  let mkV (a : Fin 11) : Fin n :=
    if h6 : a.1 < 6 then p ⟨a.1, h6⟩
    else if a.1 = 6 then t2
    else zs ⟨a.1 - 7, by omega⟩
  have hmkV_lt6 : ∀ a : Fin 11, (h : a.1 < 6) → mkV a = p ⟨a.1, h⟩ := fun a h => by dsimp only [mkV]; exact dif_pos h
  have hmkV_6 : mkV 6 = t2 := by dsimp only [mkV]; simp
  have hmkV_ge7 : ∀ a : Fin 11, 7 ≤ a.1 → mkV a = zs ⟨a.1 - 7, by omega⟩ := fun a h => by
    dsimp only [mkV]; rw [dif_neg (by omega), if_neg (by omega)]
  have hmkV_Z : ∀ a : Fin 11, 7 ≤ a.1 → a.1 < 7 + k → mkV a ∈ Z := fun a h1 h2 => by
    rw [hmkV_ge7 a h1]; exact hzZ ⟨a.1 - 7, by omega⟩ (by dsimp only; omega)
  have hmkV_notZ : ∀ a : Fin 11, a.1 < 7 → mkV a ∉ Z := fun a ha => by
    by_cases h6 : a.1 < 6
    · rw [hmkV_lt6 a h6]; exact hp_notZ ⟨a.1, h6⟩
    · have ha6 : a = 6 := Fin.ext (by omega); subst ha6; rw [hmkV_6]; exact ht2_notZ
  have hmkNe : ∀ a b : Fin 11, type3_ne k a b = true → mkV a ≠ mkV b := by
    intro a b hne
    dsimp only [type3_ne] at hne
    by_cases hab : a.1 < 7 + k ∧ b.1 < 7 + k
    · rw [if_pos hab] at hne
      by_cases heq : a = b
      · simp [heq] at hne
      · have hbeq : (a == b) = false := beq_false_of_ne heq
        rw [if_neg (by simp [hbeq])] at hne
        by_cases ha6 : a.1 = 6
        · rw [if_pos (by simp [ha6])] at hne
          have hne0 : b.1 ≠ 0 := by simpa using hne
          have hae : a = 6 := Fin.ext ha6
          subst hae
          by_cases hb7 : b.1 < 7
          · have hb6' : b.1 < 6 := by have : b.1 ≠ 6 := fun h => heq (Fin.ext h.symm); omega
            rw [hmkV_6, hmkV_lt6 b hb6']; exact ht2_ne_p ⟨b.1, hb6'⟩ (by dsimp only; exact hne0)
          · exact ne_of_notMem_mem Z (hmkV_notZ 6 (by decide)) (hmkV_Z b (by omega) hab.2)
        · rw [if_neg (by simp [ha6])] at hne
          by_cases hb6 : b.1 = 6
          · rw [if_pos (by simp [hb6])] at hne
            have hne0 : a.1 ≠ 0 := by simpa using hne
            have hbe : b = 6 := Fin.ext hb6
            subst hbe
            by_cases ha7 : a.1 < 7
            · have ha6' : a.1 < 6 := by omega
              rw [hmkV_6, hmkV_lt6 a ha6']; exact (ht2_ne_p ⟨a.1, ha6'⟩ (by dsimp only; exact hne0)).symm
            · exact ne_of_mem_notMem Z (hmkV_Z a (by omega) hab.1) (hmkV_notZ 6 (by decide))
          · by_cases ha7 : a.1 < 7 <;> by_cases hb7 : b.1 < 7
            · have ha6' : a.1 < 6 := by omega
              have hb6' : b.1 < 6 := by omega
              rw [hmkV_lt6 a ha6', hmkV_lt6 b hb6']
              exact hp_inj.ne (fun h => heq (Fin.ext (by simpa using congrArg Fin.val h)))
            · exact ne_of_notMem_mem Z (hmkV_notZ a ha7) (hmkV_Z b (by omega) hab.2)
            · exact ne_of_mem_notMem Z (hmkV_Z a (by omega) hab.1) (hmkV_notZ b hb7)
            · rw [hmkV_ge7 a (by omega), hmkV_ge7 b (by omega)]
              exact hzne ⟨a.1 - 7, by omega⟩ ⟨b.1 - 7, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                (fun h => heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · rw [if_neg hab] at hne; simp at hne
  have hmkGood : ∀ a b : Fin 11, type3_good k a b = true → ∀ X ∈ H_large, ¬ (mkV a ∈ X ∧ mkV b ∈ X) := by
    intro a b hg X hX
    simp only [type3_good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    rcases hg.2 with ha7 | hb7
    · exact fun ⟨h1, _⟩ => hZ_notB _ (hmkV_Z a ha7 hg.1.1) i h1
    · exact fun ⟨_, h2⟩ => hZ_notB _ (hmkV_Z b hb7 hg.1.2) i h2
  have hmkAv : ∀ c : Fin 4, ∀ a : Fin 11, type3_avoids k c a = true → mkV a ∉ B c := by
    intro c a hav
    simp only [type3_avoids, Bool.and_eq_true, decide_eq_true_eq] at hav
    by_cases ha6 : a.1 < 6
    · rw [hmkV_lt6 a ha6]
      have hcond := hav.2
      have hpa : (match a.1 with
        | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
        | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true := by
        rcases a with ⟨av, _⟩; dsimp only at ha6 hcond ⊢
        match av with
        | 0 => exact hcond | 1 => exact hcond | 2 => exact hcond
        | 3 => exact hcond | 4 => exact hcond | 5 => exact hcond
        | _ + 6 => omega
      exact hp_av c ⟨a.1, ha6⟩ hpa
    · by_cases ha7 : a.1 = 6
      · have hae : a = 6 := Fin.ext ha7; subst hae
        have hc3 : c = 3 := by simpa using hav.2
        subst hc3; rw [hmkV_6]; exact ht2_n3
      · exact hZ_notB _ (hmkV_Z a (by omega) hav.1) c
  let FZ := mfOfIdx H_large B mkV (type3_ne k) hmkNe (type3_good k) hmkGood (type3_avoids k) hmkAv T hchk
  have hhit : ∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z :=
    mfOfIdx_hit_subset Z (fun a => 7 ≤ a.1 && a.1 < 7 + k)
      (fun a ha => by simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact hmkV_Z a ha.1 ha.2) hhitB
  have hvdisj : ∀ c v, ¬ (isMatched (mkCore omitX2) c v ∧ isMatched FZ c v) := by
    intro c v ⟨h1, h2⟩
    rw [isMatched_mfOfIdx_iff] at h2
    obtain ⟨q, hq, hv'⟩ := h2
    dsimp only [type3_coreOk] at hcoreB
    have hok := List.all_eq_true.mp (List.all_eq_true.mp hcoreB c (List.mem_finRange c)) q hq
    have hstep : ∀ a : Fin 11,
        ((7 ≤ a.1 && a.1 < 7 + k) ||
          match c.1 with | 0 => a.1 < 6 && a.1 != 3 | 1 => a.1 < 6 && a.1 != 5
                         | 2 => a.1 < 6 && a.1 != 2 | _ => omitX2 || (a.1 < 6 && a.1 != 0)) = true →
        isMatched (mkCore omitX2) c (mkV a) → False := by
      intro a ha hm
      by_cases ha7 : 7 ≤ a.1 ∧ a.1 < 7 + k
      · exact hcore_notZ omitX2 c _ hm.choose_spec.1 (mkV a) hm.choose_spec.2 (hmkV_Z a ha7.1 ha7.2)
      · have hnot7 : (7 ≤ a.1 && a.1 < 7 + k) = false := by
          cases h : (7 ≤ a.1 && a.1 < 7 + k); rfl
          exfalso; apply ha7; simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
        rw [hnot7, Bool.false_or] at ha
        by_cases hspec : c = 3 ∧ omitX2 = true
        · rcases hspec with ⟨rfl, rfl⟩; exact hcore_m3_empty (mkV a) hm
        · have ha6 : a.1 < 6 := by
            rcases c with ⟨cv, hcv⟩
            match cv with
            | 0 => simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
            | 1 => simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
            | 2 => simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
            | 3 =>
              have ho : omitX2 = false := by cases omitX2; rfl; exact (hspec ⟨rfl, rfl⟩).elim
              rw [ho, Bool.false_or] at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
            | _ + 4 => omega
          rw [hmkV_lt6 a ha6] at hm
          apply hcore_free_p omitX2 c ⟨a.1, ha6⟩ _ hm
          rcases c with ⟨cv, hcv⟩
          match cv with
          | 0 => simp only [Bool.and_eq_true] at ha; exact ha.2
          | 1 => simp only [Bool.and_eq_true] at ha; exact ha.2
          | 2 => simp only [Bool.and_eq_true] at ha; exact ha.2
          | 3 =>
            have ho : omitX2 = false := by cases omitX2; rfl; exact (hspec ⟨rfl, rfl⟩).elim
            rw [ho, Bool.false_or] at ha; simp only [Bool.and_eq_true] at ha; exact ha.2
          | _ + 4 => omega
    simp only [Bool.and_eq_true] at hok
    rcases hv' with rfl | rfl
    · exact hstep q.1 hok.1 h1
    · exact hstep q.2 hok.2 h1
  have hedisj : ∀ c₁ c₂, Disjoint ((mkCore omitX2).M c₁) (FZ.M c₂) := by
    intro c₁ c₂; rw [disjoint_left]; intro e h1 h2
    obtain ⟨x, hx, hxZ⟩ := hhit c₂ e h2
    exact hcore_notZ omitX2 c₁ e h1 x hx hxZ
  refine ⟨unionMF (mkCore omitX2) FZ hvdisj hedisj, hcov_suff _ ?_ ?_⟩
  · intro v hv c
    rw [isMatched_unionMF_iff]; right
    obtain ⟨r, hr, rfl⟩ := hZsub v hv
    dsimp only [type3_covZ] at hcovZ
    have h1 := List.all_eq_true.mp hcovZ r (List.mem_finRange r)
    simp only [hr, decide_true, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 c (List.mem_finRange c)
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp h2
    rw [isMatched_mfOfIdx_iff]
    refine ⟨q, hq, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hqr
    have hz_eq : ∀ a : Fin 11, a.1 = 7 + r.1 → zs r = mkV a := fun a ha => by
      rw [hmkV_ge7 a (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rcases hqr with hq1 | hq2
    · exact Or.inl (hz_eq q.1 hq1)
    · exact Or.inr (hz_eq q.2 hq2)
  · intro i x hx
    rw [cov_unionMF]
    cases ho : omitX2
    · have := hcore_cov false i x hx (Or.inl rfl); omega
    · by_cases hi2 : i = 2
      · subst hi2
        have ht2eq : mkV 6 = x := by rw [hmkV_6]; exact ht2_eq x hx
        have hm : isMatched FZ 3 x := ht2eq ▸ isMatched_mfOfIdx_of_any 3 6 (hextra ho)
        have := cov_ge_of_isMatched_one 3 hm; omega
      · have := hcore_cov true i x hx (Or.inr hi2); omega

private lemma type3_mkCore_exists {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (p01 p02 p03 p12 p13 p23 : Fin n)
    (C : Finset (Fin n)) (A : Fin 4 → Finset (Fin n)) (Z : Finset (Fin n))
    (xOpt : Fin 4 → Option (Fin n))
    (hC_eq : C = {p01, p02, p03, p12, p13, p23})
    (hA_eq : ∀ i, A i = B i \ C)
    (hmem01 : p01 ∈ B 0 ∧ p01 ∈ B 1) (hmem03 : p03 ∈ B 0 ∧ p03 ∈ B 3)
    (hmem12 : p12 ∈ B 1 ∧ p12 ∈ B 2) (hmem23 : p23 ∈ B 2 ∧ p23 ∈ B 3)
    (hp01_n2 : p01 ∉ B 2) (hp01_n3 : p01 ∉ B 3)
    (hp03_n1 : p03 ∉ B 1) (hp03_n2 : p03 ∉ B 2)
    (hp12_n0 : p12 ∉ B 0) (hp12_n3 : p12 ∉ B 3)
    (hp23_n0 : p23 ∉ B 0) (hp23_n1 : p23 ∉ B 1)
    (hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j)
    (hxOpt_spec : ∀ i x, xOpt i = some x → x ∈ A i ∧ (B i).card = 4)
    (hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i)
    (hnot_in_H_of_A : ∀ i : Fin 4, ∀ u ∈ A i, ∀ w : Fin n, w ∉ B i →
      ∀ X ∈ (univ : Finset (Fin 4)).image B, ¬ (u ∈ X ∧ w ∈ X)) :
    ∃ mkCore : Bool → MatchFamily ((univ : Finset (Fin 4)).image B) B,
      (∀ omitX2 c, ∀ e ∈ (mkCore omitX2).M c, ∀ v ∈ e, v ∉ Z) ∧
      (∀ omitX2 (i : Fin 4) x, xOpt i = some x → (omitX2 = false ∨ i ≠ 2) → 1 ≤ cov (mkCore omitX2) x) ∧
      (∀ omitX2 c v, v ∈ C →
        (c = 0 → v ≠ p12) → (c = 1 → v ≠ p23) → (c = 2 → v ≠ p03) → (c = 3 → v ≠ p01) →
        ¬ isMatched (mkCore omitX2) c v) ∧
      (∀ v, ¬ isMatched (mkCore true) 3 v) := by
  let H_large := (univ : Finset (Fin 4)).image B
  let mkCoreL (omitX2 : Bool) (c : Fin 4) : List (Fin n × Fin n) :=
    match c.1 with
    | 0 => match xOpt 3 with | some x => [(x, p12)] | none => []
    | 1 => match xOpt 0 with | some x => [(x, p23)] | none => []
    | 2 => match xOpt 1 with | some x => [(x, p03)] | none => []
    | _ => if omitX2 then [] else match xOpt 2 with | some x => [(x, p01)] | none => []
  have hnotC : ∀ i x, xOpt i = some x → x ∉ C := fun i x h => by
    have h1 := (hxOpt_spec i x h).1; rw [hA_eq] at h1; exact (mem_sdiff.mp h1).2
  let mkCore (omitX2 : Bool) : MatchFamily H_large B :=
    mfOfPairs H_large B (mkCoreL omitX2)
      (by
        intro c p hp
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xOpt 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro hEq; dsimp only at hEq; exact hnotC 3 x h (by simp [hC_eq, hEq])
        · cases h : xOpt 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro hEq; dsimp only at hEq; exact hnotC 0 x h (by simp [hC_eq, hEq])
        · cases h : xOpt 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro hEq; dsimp only at hEq; exact hnotC 1 x h (by simp [hC_eq, hEq])
        · split_ifs at hp
          · simp at hp
          · cases h : xOpt 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; intro hEq; dsimp only at hEq; exact hnotC 2 x h (by simp [hC_eq, hEq]))
      (by
        intro c p hp X hX
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xOpt 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact hnot_in_H_of_A 3 x (hxOpt_spec 3 x h).1 p12 hp12_n3 X hX
        · cases h : xOpt 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact hnot_in_H_of_A 0 x (hxOpt_spec 0 x h).1 p23 hp23_n0 X hX
        · cases h : xOpt 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact hnot_in_H_of_A 1 x (hxOpt_spec 1 x h).1 p03 hp03_n1 X hX
        · split_ifs at hp
          · simp at hp
          · cases h : xOpt 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; exact hnot_in_H_of_A 2 x (hxOpt_spec 2 x h).1 p01 hp01_n2 X hX)
      (by
        intro c p hp
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xOpt 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hAi_only 3 x (hxOpt_spec 3 x h).1).2 0 (by decide), hp12_n0⟩
        · cases h : xOpt 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hAi_only 0 x (hxOpt_spec 0 x h).1).2 1 (by decide), hp23_n1⟩
        · cases h : xOpt 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hAi_only 1 x (hxOpt_spec 1 x h).1).2 2 (by decide), hp03_n2⟩
        · split_ifs at hp
          · simp at hp
          · cases h : xOpt 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; exact ⟨(hAi_only 2 x (hxOpt_spec 2 x h).1).2 3 (by decide), hp01_n3⟩)
      (by
        intro c p hp q hq hne
        fin_cases c <;> dsimp only [mkCoreL] at hp hq
        · cases h : xOpt 3 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · cases h : xOpt 0 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · cases h : xOpt 1 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · split_ifs at hp hq
          · simp at hp
          · cases h : xOpt 2 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim)
      (by
        intro c₁ c₂ hne p hp q hq heq
        let prev : Fin 4 → Fin 4 := ![3, 0, 1, 2]
        have hprev_inj : Function.Injective prev := by intro a b hab; fin_cases a <;> fin_cases b <;> simp [prev] at hab ⊢
        have hL_info : ∀ c r, r ∈ mkCoreL omitX2 c → r.1 ∈ A (prev c) ∧ r.2 ∈ C := by
          intro c r hr
          fin_cases c <;> dsimp only [mkCoreL] at hr
          · cases h : xOpt 3 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(hxOpt_spec 3 x h).1, by simp [hC_eq]⟩
          · cases h : xOpt 0 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(hxOpt_spec 0 x h).1, by simp [hC_eq]⟩
          · cases h : xOpt 1 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(hxOpt_spec 1 x h).1, by simp [hC_eq]⟩
          · split_ifs at hr
            · simp at hr
            · cases h : xOpt 2 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(hxOpt_spec 2 x h).1, by simp [hC_eq]⟩
        obtain ⟨hp1, hp2⟩ := hL_info c₁ p hp
        obtain ⟨hq1, hq2⟩ := hL_info c₂ q hq
        rw [pair_ne_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hAi_only (prev c₁) p.1 hp1).2 (prev c₂) (fun h => hne (hprev_inj h.symm)) (h1 ▸ (hAi_only (prev c₂) q.1 hq1).1)
        · rw [hA_eq] at hp1; exact (mem_sdiff.mp hp1).2 (h1 ▸ hq2))
  refine ⟨mkCore, ?_, ?_, ?_, ?_⟩
  · intro omitX2 c e he v hv hvZ
    dsimp only [mkCore, mfOfPairs] at he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have hp' := List.mem_toFinset.mp hp
    simp only [mem_insert, mem_singleton] at hv
    fin_cases c <;> dsimp only [mkCoreL] at hp'
    · cases h : xOpt 3 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZ_notB v hvZ 3 (hv ▸ (hAi_only 3 x (hxOpt_spec 3 x h).1).1)
        · exact hZ_notB v hvZ 1 (hv ▸ hmem12.1)
    · cases h : xOpt 0 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZ_notB v hvZ 0 (hv ▸ (hAi_only 0 x (hxOpt_spec 0 x h).1).1)
        · exact hZ_notB v hvZ 2 (hv ▸ hmem23.1)
    · cases h : xOpt 1 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZ_notB v hvZ 1 (hv ▸ (hAi_only 1 x (hxOpt_spec 1 x h).1).1)
        · exact hZ_notB v hvZ 0 (hv ▸ hmem03.1)
    · split_ifs at hp'
      · simp at hp'
      · cases h : xOpt 2 with
        | none => simp [h] at hp'
        | some x =>
          simp [h] at hp'; subst hp'
          rcases hv with hv | hv
          · exact hZ_notB v hvZ 2 (hv ▸ (hAi_only 2 x (hxOpt_spec 2 x h).1).1)
          · exact hZ_notB v hvZ 0 (hv ▸ hmem01.1)
  · intro omitX2 i x hx hok
    fin_cases i
    · change xOpt 0 = some x at hx
      apply cov_ge_of_isMatched_one 1
      dsimp only [mkCore]; rw [isMatched_mfOfPairs]
      exact ⟨(x, p23), by dsimp only [mkCoreL, Fin.val_one]; simp [hx], Or.inl rfl⟩
    · change xOpt 1 = some x at hx
      apply cov_ge_of_isMatched_one 2
      dsimp only [mkCore]; rw [isMatched_mfOfPairs]
      exact ⟨(x, p03), by dsimp only [mkCoreL, Fin.val_two]; simp [hx], Or.inl rfl⟩
    · change xOpt 2 = some x at hx
      have hfalse : omitX2 = false := hok.resolve_right (fun h => h rfl)
      apply cov_ge_of_isMatched_one 3
      dsimp only [mkCore]; rw [isMatched_mfOfPairs]
      exact ⟨(x, p01), by dsimp only [mkCoreL]; rw [if_neg (by simp [hfalse])]; simp [hx], Or.inl rfl⟩
    · change xOpt 3 = some x at hx
      apply cov_ge_of_isMatched_one 0
      dsimp only [mkCore]; rw [isMatched_mfOfPairs]
      exact ⟨(x, p12), by dsimp only [mkCoreL, Fin.val_zero]; simp [hx], Or.inl rfl⟩
  · intro omitX2 c v hvC h0 h1 h2 h3 hm
    dsimp only [mkCore] at hm; rw [isMatched_mfOfPairs] at hm
    obtain ⟨p, hp, hv⟩ := hm
    fin_cases c <;> dsimp only [mkCoreL] at hp
    · cases h : xOpt 3 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact hnotC 3 x h (hv ▸ hvC)
        · exact h0 rfl hv
    · cases h : xOpt 0 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact hnotC 0 x h (hv ▸ hvC)
        · exact h1 rfl hv
    · cases h : xOpt 1 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact hnotC 1 x h (hv ▸ hvC)
        · exact h2 rfl hv
    · split_ifs at hp
      · simp at hp
      · cases h : xOpt 2 with
        | none => simp [h] at hp
        | some x =>
          simp [h] at hp; subst hp
          rcases hv with hv | hv
          · dsimp only at hv; exact hnotC 2 x h (hv ▸ hvC)
          · exact h3 rfl hv
  · intro v hm; dsimp only [mkCore] at hm; rw [isMatched_mfOfPairs] at hm; dsimp only [mkCoreL] at hm; simp at hm

/-- **Type III (`K_4` with 6 distinct pairwise intersections, `m = 4`)**:
`B 0 ∩ B 1 = {p01}`, ..., `B 2 ∩ B 3 = {p23}`, all 6 distinct. -/
lemma solve_K4_type3 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hBinj : Function.Injective B)
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (p01 p02 p03 p12 p13 p23 : Fin n)
    (hp01 : p01 ∈ B 0 ∩ B 1) (hp02 : p02 ∈ B 0 ∩ B 2) (hp03 : p03 ∈ B 0 ∩ B 3)
    (hp12 : p12 ∈ B 1 ∩ B 2) (hp13 : p13 ∈ B 1 ∩ B 3) (hp23 : p23 ∈ B 2 ∩ B 3)
    (hno3 : ∀ v : Fin n, ¬ (∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 4)).image B
  -- All 6 intersection points are pairwise distinct and do not belong to the other 2 blocks!
  have hmem01 : p01 ∈ B 0 ∧ p01 ∈ B 1 := mem_inter.mp hp01
  have hmem02 : p02 ∈ B 0 ∧ p02 ∈ B 2 := mem_inter.mp hp02
  have hmem03 : p03 ∈ B 0 ∧ p03 ∈ B 3 := mem_inter.mp hp03
  have hmem12 : p12 ∈ B 1 ∧ p12 ∈ B 2 := mem_inter.mp hp12
  have hmem13 : p13 ∈ B 1 ∧ p13 ∈ B 3 := mem_inter.mp hp13
  have hmem23 : p23 ∈ B 2 ∧ p23 ∈ B 3 := mem_inter.mp hp23
  have hnot : ∀ (i j k : Fin 4) (v : Fin n), i ≠ j → i ≠ k → j ≠ k → v ∈ B i → v ∈ B j → v ∉ B k :=
    fun i j k v hij hik hjk hvi hvj hvk => hno3 v ⟨i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩
  have hp01_n2 : p01 ∉ B 2 := hnot 0 1 2 p01 (by decide) (by decide) (by decide) hmem01.1 hmem01.2
  have hp01_n3 : p01 ∉ B 3 := hnot 0 1 3 p01 (by decide) (by decide) (by decide) hmem01.1 hmem01.2
  have hp02_n1 : p02 ∉ B 1 := hnot 0 2 1 p02 (by decide) (by decide) (by decide) hmem02.1 hmem02.2
  have hp02_n3 : p02 ∉ B 3 := hnot 0 2 3 p02 (by decide) (by decide) (by decide) hmem02.1 hmem02.2
  have hp03_n1 : p03 ∉ B 1 := hnot 0 3 1 p03 (by decide) (by decide) (by decide) hmem03.1 hmem03.2
  have hp03_n2 : p03 ∉ B 2 := hnot 0 3 2 p03 (by decide) (by decide) (by decide) hmem03.1 hmem03.2
  have hp12_n0 : p12 ∉ B 0 := hnot 1 2 0 p12 (by decide) (by decide) (by decide) hmem12.1 hmem12.2
  have hp12_n3 : p12 ∉ B 3 := hnot 1 2 3 p12 (by decide) (by decide) (by decide) hmem12.1 hmem12.2
  have hp13_n0 : p13 ∉ B 0 := hnot 1 3 0 p13 (by decide) (by decide) (by decide) hmem13.1 hmem13.2
  have hp13_n2 : p13 ∉ B 2 := hnot 1 3 2 p13 (by decide) (by decide) (by decide) hmem13.1 hmem13.2
  have hp23_n0 : p23 ∉ B 0 := hnot 2 3 0 p23 (by decide) (by decide) (by decide) hmem23.1 hmem23.2
  have hp23_n1 : p23 ∉ B 1 := hnot 2 3 1 p23 (by decide) (by decide) (by decide) hmem23.1 hmem23.2
  -- Pairwise distinctness of the 6 points follows immediately from membership/non-membership!
  have d01_02 : p01 ≠ p02 := fun h => hp01_n2 (h ▸ hmem02.2)
  have d01_03 : p01 ≠ p03 := fun h => hp01_n3 (h ▸ hmem03.2)
  have d01_12 : p01 ≠ p12 := fun h => hp12_n0 (h ▸ hmem01.1)
  have d01_13 : p01 ≠ p13 := fun h => hp13_n0 (h ▸ hmem01.1)
  have d01_23 : p01 ≠ p23 := fun h => hp23_n0 (h ▸ hmem01.1)
  have d02_03 : p02 ≠ p03 := fun h => hp02_n3 (h ▸ hmem03.2)
  have d02_12 : p02 ≠ p12 := fun h => hp02_n1 (h ▸ hmem12.1)
  have d02_13 : p02 ≠ p13 := fun h => hp02_n1 (h ▸ hmem13.1)
  have d02_23 : p02 ≠ p23 := fun h => hp23_n0 (h ▸ hmem02.1)
  have d03_12 : p03 ≠ p12 := fun h => hp03_n1 (h ▸ hmem12.1)
  have d03_13 : p03 ≠ p13 := fun h => hp03_n1 (h ▸ hmem13.1)
  have d03_23 : p03 ≠ p23 := fun h => hp23_n0 (h ▸ hmem03.1)
  have d12_13 : p12 ≠ p13 := fun h => hp12_n3 (h ▸ hmem13.2)
  have d12_23 : p12 ≠ p23 := fun h => hp12_n3 (h ▸ hmem23.2)
  have d13_23 : p13 ≠ p23 := fun h => hp13_n2 (h ▸ hmem23.1)
  -- Define C and A i = B i \ C
  let C : Finset (Fin n) := {p01, p02, p03, p12, p13, p23}
  let A : Fin 4 → Finset (Fin n) := fun i => B i \ C
  have hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j := by
    intro i x hx
    obtain ⟨hxBi, hxC⟩ := mem_sdiff.mp hx
    refine ⟨hxBi, fun j hji hxBj => hxC ?_⟩
    have huniq : ∀ {a b : Fin 4} {q : Fin n}, a ≠ b → q ∈ B a ∩ B b → x ∈ B a → x ∈ B b → x = q :=
      fun {a b q} hab hq hxa hxb => card_le_one.mp (hBlin a b hab) x (mem_inter.mpr ⟨hxa, hxb⟩) q hq
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_eq_mk, ne_eq, not_true_eq_false] at hji <;>
      try exact (hji rfl).elim
    all_goals
      simp only [C, mem_insert, mem_singleton]
      first
      | exact Or.inl (huniq (by decide) hp01 hxBi hxBj)
      | exact Or.inl (huniq (by decide) hp01 hxBj hxBi)
      | exact Or.inr (Or.inl (huniq (by decide) hp02 hxBi hxBj))
      | exact Or.inr (Or.inl (huniq (by decide) hp02 hxBj hxBi))
      | exact Or.inr (Or.inr (Or.inl (huniq (by decide) hp03 hxBi hxBj)))
      | exact Or.inr (Or.inr (Or.inl (huniq (by decide) hp03 hxBj hxBi)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (huniq (by decide) hp12 hxBi hxBj))))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (huniq (by decide) hp12 hxBj hxBi))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (huniq (by decide) hp13 hxBi hxBj)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (huniq (by decide) hp13 hxBj hxBi)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (huniq (by decide) hp23 hxBi hxBj)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (huniq (by decide) hp23 hxBj hxBi)))))
  have hAi_card : ∀ i : Fin 4, (A i).card + 3 = (B i).card := by
    intro i
    have hsub : B i ∩ C = match i with
        | 0 => {p01, p02, p03}
        | 1 => {p01, p12, p13}
        | 2 => {p02, p12, p23}
        | 3 => {p03, p13, p23} := by
      fin_cases i <;> ext x <;> simp only [mem_inter, C, mem_insert, mem_singleton]
      · constructor
        · rintro ⟨hx0, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hp12_n0 hx0).elim
          · exact (hp13_n0 hx0).elim
          · exact (hp23_n0 hx0).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨hmem01.1, Or.inl rfl⟩
          · exact ⟨hmem02.1, Or.inr (Or.inl rfl)⟩
          · exact ⟨hmem03.1, Or.inr (Or.inr (Or.inl rfl))⟩
      · constructor
        · rintro ⟨hx1, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (hp02_n1 hx1).elim
          · exact (hp03_n1 hx1).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hp23_n1 hx1).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨hmem01.2, Or.inl rfl⟩
          · exact ⟨hmem12.1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact ⟨hmem13.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · constructor
        · rintro ⟨hx2, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact (hp01_n2 hx2).elim
          · exact Or.inl rfl
          · exact (hp03_n2 hx2).elim
          · exact Or.inr (Or.inl rfl)
          · exact (hp13_n2 hx2).elim
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hmem02.2, Or.inr (Or.inl rfl)⟩
          · exact ⟨hmem12.2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact ⟨hmem23.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      · constructor
        · rintro ⟨hx3, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact (hp01_n3 hx3).elim
          · exact (hp02_n3 hx3).elim
          · exact Or.inl rfl
          · exact (hp12_n3 hx3).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hmem03.2, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hmem13.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          · exact ⟨hmem23.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    have hcard_inter : (B i ∩ C).card = 3 := by
      rw [hsub]
      fin_cases i
      · rw [card_insert_of_notMem (by simp [d01_02, d01_03]), card_pair d02_03]
      · rw [card_insert_of_notMem (by simp [d01_12, d01_13]), card_pair d12_13]
      · rw [card_insert_of_notMem (by simp [d02_12, d02_23]), card_pair d12_23]
      · rw [card_insert_of_notMem (by simp [d03_13, d03_23]), card_pair d13_23]
    have h := Finset.card_sdiff_add_card_inter (B i) C
    dsimp only [A]; omega
  -- Optional unique element `x i` when `(B i).card = 4` (i.e. `(A i).card = 1`)
  let hasX (i : Fin 4) : Prop := (B i).card = 4
  let xOpt (i : Fin 4) : Option (Fin n) :=
    if h : hasX i then some (card_pos.mp (by have := hAi_card i; dsimp only [hasX] at h; omega : 0 < (A i).card)).choose else none
  have hxOpt_spec : ∀ i x, xOpt i = some x → x ∈ A i ∧ (B i).card = 4 := by
    intro i x hx
    dsimp only [xOpt] at hx
    split_ifs at hx with h
    injection hx with hxeq; subst hxeq
    exact ⟨(card_pos.mp (by have := hAi_card i; dsimp only [hasX] at h; omega : 0 < (A i).card)).choose_spec, h⟩
  have hxOpt_unique : ∀ i x, (B i).card = 4 → x ∈ A i → xOpt i = some x := by
    intro i x h4 hx
    have h1 : (A i).card = 1 := by have := hAi_card i; omega
    dsimp only [xOpt]; rw [dif_pos h4]
    congr 1
    exact card_le_one.mp (by omega) _ (card_pos.mp (by omega)).choose_spec _ hx
  -- Helper: any v ∈ A i with xOpt i = some v is not in C, not in any B j (j ≠ i), and distinct from A j (j ≠ i)
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i
    have h := (mem_sdiff.mp hv).2
    simp only [mem_union, not_or] at h
    fin_cases i
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hnot_in_H_of_Z : ∀ z ∈ Z, ∀ w : Fin n, ∀ X ∈ H_large, ¬ (z ∈ X ∧ w ∈ X) := by
    intro z hz w X hX ⟨hzX, _⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    exact hZ_notB z hz i hzX
  have hnot_in_H_of_A : ∀ i : Fin 4, ∀ u ∈ A i, ∀ w : Fin n, w ∉ B i → ∀ X ∈ H_large, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i u hu w hwBi X hX ⟨huX, hwX⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hX
    by_cases hji : j = i
    · subst hji; exact hwBi hwX
    · exact (hAi_only i u hu).2 j hji huX
  -- Coverage sufficiency lemma for Type III: only need Z covered 4 times, and each xOpt i = some x covered 1 time!
  have hcov_suff : ∀ F : MatchFamily H_large B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched F c v) →
      (∀ i : Fin 4, ∀ x, xOpt i = some x → 1 ≤ cov F x) →
      ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro F hFZ hFX v
    rw [sum_deg_four B hBinj v]
    by_cases hvZ : v ∈ Z
    · have hc := cov_eq_m_of_forall (hFZ v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by
        by_contra h; exact hvZ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      by_cases hvC : v ∈ C
      · -- Every vertex in C lies in two blocks, each of size ≥ 3, so sum ≥ 2 + 2 = 4!
        have h2 : ∃ i j : Fin 4, i ≠ j ∧ v ∈ B i ∧ v ∈ B j := by
          simp only [C, mem_insert, mem_singleton] at hvC
          rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, 1, by decide, hmem01.1, hmem01.2⟩
          · exact ⟨0, 2, by decide, hmem02.1, hmem02.2⟩
          · exact ⟨0, 3, by decide, hmem03.1, hmem03.2⟩
          · exact ⟨1, 2, by decide, hmem12.1, hmem12.2⟩
          · exact ⟨1, 3, by decide, hmem13.1, hmem13.2⟩
          · exact ⟨2, 3, by decide, hmem23.1, hmem23.2⟩
        obtain ⟨i, j, hij, hvi, hvj⟩ := h2
        have hsub : ({i, j} : Finset (Fin 4)) ⊆ univ := subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0) hsub
        rw [Finset.sum_pair hij, if_pos hvi, if_pos hvj] at hsum
        have hi3 := hB3 i; have hj3 := hB3 j
        omega
      · -- v ∈ A i for some i!
        have hex : ∃ i : Fin 4, v ∈ A i := by
          simp only [mem_union] at hvU
          rcases hvU with ((h | h) | h) | h
          · exact ⟨0, mem_sdiff.mpr ⟨h, hvC⟩⟩
          · exact ⟨1, mem_sdiff.mpr ⟨h, hvC⟩⟩
          · exact ⟨2, mem_sdiff.mpr ⟨h, hvC⟩⟩
          · exact ⟨3, mem_sdiff.mpr ⟨h, hvC⟩⟩
        obtain ⟨i, hvi⟩ := hex
        have hvBi : v ∈ B i := (hAi_only i v hvi).1
        have hsingle : (B i).card - 1 ≤ ∑ k : Fin 4, if v ∈ B k then (B k).card - 1 else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          rwa [if_pos hvBi] at this
        have hAi_pos : 1 ≤ (A i).card := card_pos.mpr ⟨v, hvi⟩
        have hBi4 : 4 ≤ (B i).card := by have := hAi_card i; omega
        by_cases h5 : 5 ≤ (B i).card
        · omega
        · have heq4 : (B i).card = 4 := by omega
          have hcv := hFX i v (hxOpt_unique i v heq4 hvi)
          omega
  obtain ⟨mkCore, hcore_notZ, hcore_cov, hcore_free, hcore_m3_empty⟩ :=
    type3_mkCore_exists B p01 p02 p03 p12 p13 p23 C A Z xOpt rfl (fun _ => rfl)
      hmem01 hmem03 hmem12 hmem23 hp01_n2 hp01_n3 hp03_n1 hp03_n2 hp12_n0 hp12_n3 hp23_n0 hp23_n1
      hAi_only hxOpt_spec hZ_notB hnot_in_H_of_A
  -- Now split by Z.card: 0, 1, 2, 3, 4, or ≥ 5!
  by_cases hz0 : Z.card = 0
  · refine ⟨mkCore false, hcov_suff _ ?_ (fun i x hx => hcore_cov false i x hx (Or.inl rfl))⟩
    intro v hv; have := card_pos.mpr ⟨v, hv⟩; omega
  -- Uniform indexed FZ combiner for z ∈ {1, 2, 3, 4}!
  obtain ⟨t2, ht2_n3, ht2_notZ, ht2_ne_C, ht2_eq⟩ : ∃ t2 : Fin n,
      t2 ∉ B 3 ∧ t2 ∉ Z ∧
      (∀ q ∈ ({p02, p03, p12, p13, p23} : Finset (Fin n)), t2 ≠ q) ∧
      (∀ x, xOpt 2 = some x → t2 = x) := by
    refine ⟨(xOpt 2).getD p01, ?_, ?_, ?_, fun x hx => by simp [hx]⟩
    · cases h : xOpt 2 with
      | none => exact hp01_n3
      | some x => exact (hAi_only 2 x (hxOpt_spec 2 x h).1).2 3 (by decide)
    · cases h : xOpt 2 with
      | none => exact fun hZ => hZ_notB p01 hZ 0 hmem01.1
      | some x => exact fun hZ => hZ_notB x hZ 2 (hAi_only 2 x (hxOpt_spec 2 x h).1).1
    · intro q hq
      cases h : xOpt 2 with
      | none =>
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact d01_02
        · exact d01_03
        · exact d01_12
        · exact d01_13
        · exact d01_23
      | some x =>
        intro hEq; subst hEq
        have hqC : x ∈ C := by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [C]
        exact (mem_sdiff.mp (hxOpt_spec 2 x h).1).2 hqC
  let pVec (a : Fin 6) : Fin n :=
    match a.1 with | 0 => p01 | 1 => p02 | 2 => p03 | 3 => p12 | 4 => p13 | _ => p23
  have hp_inj : Function.Injective pVec := by
    intro a b hab
    rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
    dsimp only [pVec] at hab
    match av, bv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
    | 0, 1 => exact (d01_02 hab).elim | 1, 0 => exact (d01_02 hab.symm).elim
    | 0, 2 => exact (d01_03 hab).elim | 2, 0 => exact (d01_03 hab.symm).elim
    | 0, 3 => exact (d01_12 hab).elim | 3, 0 => exact (d01_12 hab.symm).elim
    | 0, 4 => exact (d01_13 hab).elim | 4, 0 => exact (d01_13 hab.symm).elim
    | 0, 5 => exact (d01_23 hab).elim | 5, 0 => exact (d01_23 hab.symm).elim
    | 1, 2 => exact (d02_03 hab).elim | 2, 1 => exact (d02_03 hab.symm).elim
    | 1, 3 => exact (d02_12 hab).elim | 3, 1 => exact (d02_12 hab.symm).elim
    | 1, 4 => exact (d02_13 hab).elim | 4, 1 => exact (d02_13 hab.symm).elim
    | 1, 5 => exact (d02_23 hab).elim | 5, 1 => exact (d02_23 hab.symm).elim
    | 2, 3 => exact (d03_12 hab).elim | 3, 2 => exact (d03_12 hab.symm).elim
    | 2, 4 => exact (d03_13 hab).elim | 4, 2 => exact (d03_13 hab.symm).elim
    | 2, 5 => exact (d03_23 hab).elim | 5, 2 => exact (d03_23 hab.symm).elim
    | 3, 4 => exact (d12_13 hab).elim | 4, 3 => exact (d12_13 hab.symm).elim
    | 3, 5 => exact (d12_23 hab).elim | 5, 3 => exact (d12_23 hab.symm).elim
    | 4, 5 => exact (d13_23 hab).elim | 5, 4 => exact (d13_23 hab.symm).elim
    | _ + 6, _ | _, _ + 6 => omega
  have hp_notZ : ∀ a : Fin 6, pVec a ∉ Z := by
    rintro ⟨av, hav⟩ hZ; dsimp only [pVec] at hZ
    match av with
    | 0 => exact hZ_notB _ hZ 0 hmem01.1 | 1 => exact hZ_notB _ hZ 0 hmem02.1
    | 2 => exact hZ_notB _ hZ 0 hmem03.1 | 3 => exact hZ_notB _ hZ 1 hmem12.1
    | 4 => exact hZ_notB _ hZ 1 hmem13.1 | 5 => exact hZ_notB _ hZ 2 hmem23.1
    | _ + 6 => omega
  have hp_av : ∀ (c : Fin 4) (a : Fin 6),
      (match a.1 with | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
                      | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true →
      pVec a ∉ B c := by
    intro c a h
    fin_cases a <;> fin_cases c <;> dsimp only [pVec] at h ⊢ <;>
      first
      | exact absurd h (by decide)
      | exact hp01_n2 | exact hp01_n3 | exact hp02_n1 | exact hp02_n3
      | exact hp03_n1 | exact hp03_n2 | exact hp12_n0 | exact hp12_n3
      | exact hp13_n0 | exact hp13_n2 | exact hp23_n0 | exact hp23_n1
  have ht2_ne_p : ∀ a : Fin 6, a.1 ≠ 0 → t2 ≠ pVec a := by
    rintro ⟨av, hav⟩ h0; dsimp only [pVec] at h0 ⊢
    match av with
    | 0 => exact (h0 rfl).elim
    | 1 => exact ht2_ne_C p02 (by simp) | 2 => exact ht2_ne_C p03 (by simp)
    | 3 => exact ht2_ne_C p12 (by simp) | 4 => exact ht2_ne_C p13 (by simp)
    | 5 => exact ht2_ne_C p23 (by simp) | _ + 6 => omega
  have hcore_free_p : ∀ omitX2 (c : Fin 4) (a : Fin 6),
      (match c.1 with | 0 => a.1 != 3 | 1 => a.1 != 5 | 2 => a.1 != 2 | _ => a.1 != 0) = true →
      ¬ isMatched (mkCore omitX2) c (pVec a) := by
    intro omitX2 c a hok
    have hpC : pVec a ∈ C := by
      rcases a with ⟨av, hav⟩; dsimp only [pVec]
      match av with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [C]
      | _ + 6 => omega
    have hne : ∀ (b : Fin 6), a.1 ≠ b.1 → pVec a ≠ pVec b := fun b hab =>
      hp_inj.ne (fun h => hab (congrArg Fin.val h))
    apply hcore_free omitX2 c (pVec a) hpC
    · intro hc; subst hc; exact hne 3 (by simpa using hok)
    · intro hc; subst hc; exact hne 5 (by simpa using hok)
    · intro hc; subst hc; exact hne 2 (by simpa using hok)
    · intro hc; subst hc; exact hne 0 (by simpa using hok)
  have hbuild_idx := type3_build_idx B Z pVec t2 mkCore xOpt hZ_notB hp_inj hp_notZ hp_av
    ht2_n3 ht2_notZ ht2_ne_p ht2_eq hcore_notZ hcore_cov hcore_free_p hcore_m3_empty hcov_suff
  by_cases hz1 : Z.card = 1
  · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    exact hbuild_idx false 1 ![z0, p01, p01, p01]
      (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z)
      (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hr hs <;> first | omega | exact (hrs rfl).elim)
      (fun v hv => by rw [hZeq, mem_singleton] at hv; exact ⟨0, by omega, hv⟩)
      type3_Tz1 chk_t3_z1.1 chk_t3_z1.2.1 chk_t3_z1.2.2.1 chk_t3_z1.2.2.2 (by intro h; cases h)
  by_cases hz2 : Z.card = 2
  · obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    exact hbuild_idx false 2 ![z0, z1, p01, p01]
      (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z | exact hz1Z)
      (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm)
      (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
      type3_Tz2 chk_t3_z2.1 chk_t3_z2.2.1 chk_t3_z2.2.2.1 chk_t3_z2.2.2.2 (by intro h; cases h)
  by_cases hz3 : Z.card = 3
  · obtain ⟨z0, z1, z2, hz01, hz02, hz12, hZeq⟩ := exists_three_of_card_eq_three hz3
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    exact hbuild_idx true 3 ![z0, z1, z2, p01]
      (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z | exact hz1Z | exact hz2Z)
      (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz12 | exact hz12.symm)
      (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩)
      type3_Tz3 chk_t3_z3.1 chk_t3_z3.2.1 chk_t3_z3.2.2.1 chk_t3_z3.2.2.2 (fun _ => chk_t3_z3_t2)
  by_cases hz4 : Z.card = 4
  · obtain ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, hZeq⟩ := exists_four_of_card_eq_four hz4
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    have hz3Z : z3 ∈ Z := by rw [hZeq]; simp
    exact hbuild_idx false 4 ![z0, z1, z2, z3]
      (fun r _ => by fin_cases r; exact hz0Z; exact hz1Z; exact hz2Z; exact hz3Z)
      (fun r s _ _ hrs => by fin_cases r <;> fin_cases s <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> first
        | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
        | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
      (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩)
      type3_Tz4 chk_t3_z4.1 chk_t3_z4.2.1 chk_t3_z4.2.2.1 chk_t3_z4.2.2.2 (by intro h; cases h)
  · -- z ≥ 5: use circleZFamily with w = ![p13, p02, p01, p02]!
    have hbig : (Z.card % 2 = 1 ∧ 4 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 5 ≤ Z.card) := by omega
    let wZ (c : Fin 4) : Fin n := match c.1 with | 0 => p13 | 1 => p02 | 2 => p01 | _ => p02
    obtain ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily H_large B Z
      (fun X hX => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact disjoint_left.mpr fun v hv => hZ_notB v hv i)
      (fun c => disjoint_left.mpr fun v hv => hZ_notB v hv c)
      wZ
      (fun c hmem => by fin_cases c <;> dsimp only [wZ] at hmem
                        · exact hZ_notB p13 hmem 1 hmem13.1
                        · exact hZ_notB p02 hmem 0 hmem02.1
                        · exact hZ_notB p01 hmem 0 hmem01.1
                        · exact hZ_notB p02 hmem 0 hmem02.1)
      (fun c => by fin_cases c <;> dsimp only [wZ] <;> assumption)
      hbig
    have hvdisj : ∀ c v, ¬ (isMatched (mkCore false) c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      have hvnotZ : v ∉ Z := hcore_notZ false c _ h1.choose_spec.1 v h1.choose_spec.2
      obtain ⟨_, rfl⟩ := hFZ_out c v hvnotZ h2
      fin_cases c <;> dsimp only [wZ] at h1
      · exact hcore_free false 0 p13 (by simp [C]) (fun _ => d12_13.symm) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) h1
      · exact hcore_free false 1 p02 (by simp [C]) (by intro h; cases h) (fun _ => d02_23) (by intro h; cases h) (by intro h; cases h) h1
      · exact hcore_free false 2 p01 (by simp [C]) (by intro h; cases h) (by intro h; cases h) (fun _ => d01_03) (by intro h; cases h) h1
      · exact hcore_free false 3 p02 (by simp [C]) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun _ => d01_02.symm) h1
    have hedisj : ∀ c₁ c₂, Disjoint ((mkCore false).M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [disjoint_left]; intro e h1 h2
      obtain ⟨x, hx, hxZ⟩ := hFZ_hitZ c₂ e h2
      exact hcore_notZ false c₁ e h1 x hx hxZ
    refine ⟨unionMF (mkCore false) FZ hvdisj hedisj, hcov_suff _ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hFZ_cov v hv c)
    · intro i x hx; rw [cov_unionMF]; have := hcore_cov false i x hx (Or.inl rfl); omega

end K4Cases

end E19H2Proof

namespace E19H2Proof

open Finset
open scoped Classical

section K4Type2And1

private def idxHit10 (T : Fin 4 → List (Fin 10 × Fin 10)) (c : Fin 4) (a : Fin 10) : Bool :=
  (T c).any (fun q => (q.1 == a) || (q.2 == a))

private def type2Z_ne (k : ℕ) (a b : Fin 10) : Bool :=
  (a.1 < 6 + k && b.1 < 6 + k) && (a != b)

private def type2Z_good (k : ℕ) (a b : Fin 10) : Bool :=
  (a.1 < 6 + k && b.1 < 6 + k) && (6 ≤ a.1 || 6 ≤ b.1)

private def type2Z_avoids (k : ℕ) (c : Fin 4) (a : Fin 10) : Bool :=
  (a.1 < 6 + k) &&
  match a.1 with
  | 0 => c == 3
  | 1 => c == 1 || c == 2
  | 2 => c == 0 || c == 2
  | 3 => c == 0 || c == 1
  | 4 => c == 3
  | 5 => c == 3
  | _ => true

private def type2Z_T1 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(6, 2)], [(6, 3)], [(6, 1)], [(6, 0)] ]

private def type2Z_T2 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(6, 2), (7, 3)], [(6, 3), (7, 1)], [(6, 1), (7, 2)], [(6, 7)] ]

private def type2Z_T3 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(7, 8), (6, 2)], [(6, 8), (7, 3)], [(6, 7), (8, 1)], [(6, 0), (7, 4), (8, 5)] ]

private def type2Z_T4 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(6, 7), (8, 2), (9, 3)], [(8, 9), (6, 3), (7, 1)], [(6, 8), (7, 2), (9, 1)], [(7, 9), (6, 0), (8, 4)] ]

private def type2Z_covZ (k : ℕ) (T : Fin 4 → List (Fin 10 × Fin 10)) : Bool :=
  (List.finRange 4).all (fun r => !(r.1 < k) ||
    (List.finRange 4).all (fun c => (T c).any (fun q => q.1.1 == 6 + r.1 || q.2.1 == 6 + r.1)))

private def type2Z_hitZ (k : ℕ) (T : Fin 4 → List (Fin 10 × Fin 10)) : Bool :=
  (List.finRange 4).all (fun c => (T c).all (fun q => (6 ≤ q.1.1 && q.1.1 < 6 + k) || (6 ≤ q.2.1 && q.2.1 < 6 + k)))

private def type2Z_noA (T : Fin 4 → List (Fin 10 × Fin 10)) : Bool :=
  (List.finRange 4).all (fun c => (c == 3) || (T c).all (fun q => (q.1.1 != 4 && q.1.1 != 5) && (q.2.1 != 4 && q.2.1 != 5)))

private def type2Z_m3Ok (k : ℕ) (T : Fin 4 → List (Fin 10 × Fin 10)) : Bool :=
  let ok (a : Fin 10) : Bool :=
    (6 ≤ a.1 && a.1 < 6 + k) || (a.1 == 0) || (k == 4 && a.1 == 4) || (k == 3 && (a.1 == 4 || a.1 == 5))
  (T 3).all (fun q => ok q.1 && ok q.2)

private lemma chk_t2z_1 : checkIdxTable (type2Z_ne 1) (type2Z_good 1) (type2Z_avoids 1) type2Z_T1 = true ∧
    type2Z_covZ 1 type2Z_T1 = true ∧ type2Z_hitZ 1 type2Z_T1 = true ∧ type2Z_noA type2Z_T1 = true ∧ type2Z_m3Ok 1 type2Z_T1 = true := by decide

private lemma chk_t2z_2 : checkIdxTable (type2Z_ne 2) (type2Z_good 2) (type2Z_avoids 2) type2Z_T2 = true ∧
    type2Z_covZ 2 type2Z_T2 = true ∧ type2Z_hitZ 2 type2Z_T2 = true ∧ type2Z_noA type2Z_T2 = true ∧ type2Z_m3Ok 2 type2Z_T2 = true := by decide

private lemma chk_t2z_3 : checkIdxTable (type2Z_ne 3) (type2Z_good 3) (type2Z_avoids 3) type2Z_T3 = true ∧
    type2Z_covZ 3 type2Z_T3 = true ∧ type2Z_hitZ 3 type2Z_T3 = true ∧ type2Z_noA type2Z_T3 = true ∧ type2Z_m3Ok 3 type2Z_T3 = true := by decide

private lemma chk_t2z_4 : checkIdxTable (type2Z_ne 4) (type2Z_good 4) (type2Z_avoids 4) type2Z_T4 = true ∧
    type2Z_covZ 4 type2Z_T4 = true ∧ type2Z_hitZ 4 type2Z_T4 = true ∧ type2Z_noA type2Z_T4 = true ∧ type2Z_m3Ok 4 type2Z_T4 = true := by decide

private lemma chk_t2z_3_hits : idxHit10 type2Z_T3 3 4 = true ∧ idxHit10 type2Z_T3 3 5 = true := by decide
private lemma chk_t2z_4_hits : idxHit10 type2Z_T4 3 4 = true := by decide

private lemma type2_build_FZ {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (C : Finset (Fin n)) (A : Fin 4 → Finset (Fin n)) (Z : Finset (Fin n))
    (v0 p0 p1 p2 u0 u1 : Fin n)
    (hC_eq : C = {v0, p0, p1, p2})
    (hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i)
    (hC_notZ : ∀ v ∈ C, v ∉ Z)
    (hA_notZ : ∀ i : Fin 4, ∀ u ∈ A i, u ∉ Z)
    (hA_notC : ∀ i : Fin 4, ∀ u ∈ A i, u ∉ C)
    (hu0 : u0 ∈ A 0) (hu1 : u1 ∈ A 1)
    (hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j)
    (hv0_n3 : v0 ∉ B 3) (hp0_n1 : p0 ∉ B 1) (hp0_n2 : p0 ∉ B 2)
    (hp1_n0 : p1 ∉ B 0) (hp1_n2 : p1 ∉ B 2) (hp2_n0 : p2 ∉ B 0) (hp2_n1 : p2 ∉ B 1)
    (dv0_p0 : v0 ≠ p0) (dv0_p1 : v0 ≠ p1) (dv0_p2 : v0 ≠ p2)
    (dp01 : p0 ≠ p1) (dp02 : p0 ≠ p2) (dp12 : p1 ≠ p2)
    (k : ℕ) (hk : Z.card = k) (zs : Fin 4 → Fin n)
    (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z)
    (hzne : ∀ r s : Fin 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
    (hZsub : ∀ v ∈ Z, ∃ r : Fin 4, r.1 < k ∧ v = zs r)
    (T : Fin 4 → List (Fin 10 × Fin 10))
    (hchk : checkIdxTable (type2Z_ne k) (type2Z_good k) (type2Z_avoids k) T = true)
    (hcovZ : type2Z_covZ k T = true)
    (hhitZ : type2Z_hitZ k T = true)
    (hnoA : type2Z_noA T = true)
    (hm3Ok : type2Z_m3Ok k T = true)
    (h3hit : k = 3 → idxHit10 T 3 4 = true ∧ idxHit10 T 3 5 = true)
    (h4hit : k = 4 → idxHit10 T 3 4 = true) :
    ∃ FZ : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched FZ c v) ∧
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ i : Fin 4, ∀ u ∈ A i, ∀ c : Fin 4, c ≠ 3 → ¬ isMatched FZ c u) ∧
      (∀ u : Fin n, u ∉ Z → isMatched FZ 3 u →
        u = v0 ∨ (Z.card = 4 ∧ u = u0) ∨ (Z.card = 3 ∧ (u = u0 ∨ u = u1))) ∧
      (Z.card = 3 → isMatched FZ 3 u0 ∧ isMatched FZ 3 u1) ∧
      (Z.card = 4 → isMatched FZ 3 u0) := by
  let H_large := (univ : Finset (Fin 4)).image B
  let base6 (a : Fin 6) : Fin n :=
    match a.1 with | 0 => v0 | 1 => p0 | 2 => p1 | 3 => p2 | 4 => u0 | _ => u1
  have hbase6_notZ : ∀ a : Fin 6, base6 a ∉ Z := by
    rintro ⟨av, hav⟩; dsimp only [base6]
    match av with
    | 0 => exact hC_notZ v0 (by simp [hC_eq]) | 1 => exact hC_notZ p0 (by simp [hC_eq])
    | 2 => exact hC_notZ p1 (by simp [hC_eq]) | 3 => exact hC_notZ p2 (by simp [hC_eq])
    | 4 => exact hA_notZ 0 u0 hu0 | 5 => exact hA_notZ 1 u1 hu1
    | _ + 6 => omega
  have hbase6_inj : Function.Injective base6 := by
    have du0C : ∀ q ∈ C, q ≠ u0 := fun q hq h => hA_notC 0 u0 hu0 (h ▸ hq)
    have du1C : ∀ q ∈ C, q ≠ u1 := fun q hq h => hA_notC 1 u1 hu1 (h ▸ hq)
    have du01 : u0 ≠ u1 := fun h => (hAi_only 0 u0 hu0).2 1 (by decide) (h ▸ (hAi_only 1 u1 hu1).1)
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [base6] at hab <;>
      first
      | rfl
      | exact (dv0_p0 hab).elim | exact (dv0_p0 hab.symm).elim
      | exact (dv0_p1 hab).elim | exact (dv0_p1 hab.symm).elim
      | exact (dv0_p2 hab).elim | exact (dv0_p2 hab.symm).elim
      | exact (dp01 hab).elim | exact (dp01 hab.symm).elim
      | exact (dp02 hab).elim | exact (dp02 hab.symm).elim
      | exact (dp12 hab).elim | exact (dp12 hab.symm).elim
      | exact (du01 hab).elim | exact (du01 hab.symm).elim
      | exact (du0C _ (by simp [hC_eq]) hab).elim | exact (du0C _ (by simp [hC_eq]) hab.symm).elim
      | exact (du1C _ (by simp [hC_eq]) hab).elim | exact (du1C _ (by simp [hC_eq]) hab.symm).elim
  let mkV (a : Fin 10) : Fin n :=
    if h6 : a.1 < 6 then base6 ⟨a.1, h6⟩ else zs ⟨a.1 - 6, by omega⟩
  have hmkV_lt6 : ∀ a : Fin 10, (h : a.1 < 6) → mkV a = base6 ⟨a.1, h⟩ := fun a h => by dsimp only [mkV]; exact dif_pos h
  have hmkV_ge6 : ∀ a : Fin 10, 6 ≤ a.1 → mkV a = zs ⟨a.1 - 6, by omega⟩ := fun a h => by dsimp only [mkV]; exact dif_neg (by omega)
  have hmkV_Z : ∀ a : Fin 10, 6 ≤ a.1 → a.1 < 6 + k → mkV a ∈ Z := fun a h1 h2 => by
    rw [hmkV_ge6 a h1]; exact hzZ ⟨a.1 - 6, by omega⟩ (by dsimp only; omega)
  have hmkNe : ∀ a b : Fin 10, type2Z_ne k a b = true → mkV a ≠ mkV b := by
    intro a b hne
    simp only [type2Z_ne, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hne
    rcases hne with ⟨⟨ha, hb⟩, hab⟩
    by_cases ha6 : a.1 < 6 <;> by_cases hb6 : b.1 < 6
    · rw [hmkV_lt6 a ha6, hmkV_lt6 b hb6]
      exact hbase6_inj.ne (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [hmkV_lt6 a ha6]; exact ne_of_notMem_mem Z (hbase6_notZ ⟨a.1, ha6⟩) (hmkV_Z b (by omega) hb)
    · rw [hmkV_lt6 b hb6]; exact ne_of_mem_notMem Z (hmkV_Z a (by omega) ha) (hbase6_notZ ⟨b.1, hb6⟩)
    · rw [hmkV_ge6 a (by omega), hmkV_ge6 b (by omega)]
      exact hzne ⟨a.1 - 6, by omega⟩ ⟨b.1 - 6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  have hmkGood : ∀ a b : Fin 10, type2Z_good k a b = true → ∀ X ∈ H_large, ¬ (mkV a ∈ X ∧ mkV b ∈ X) := by
    intro a b hg X hX
    simp only [type2Z_good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    rcases hg.2 with ha6 | hb6
    · exact fun ⟨h1, _⟩ => hZ_notB _ (hmkV_Z a ha6 hg.1.1) i h1
    · exact fun ⟨_, h2⟩ => hZ_notB _ (hmkV_Z b hb6 hg.1.2) i h2
  have hmkAv : ∀ c : Fin 4, ∀ a : Fin 10, type2Z_avoids k c a = true → mkV a ∉ B c := by
    intro c a hav
    simp only [type2Z_avoids, Bool.and_eq_true, decide_eq_true_eq] at hav
    by_cases ha6 : a.1 < 6
    · rw [hmkV_lt6 a ha6]
      have hcond := hav.2
      have ha' : (⟨a.1, ha6⟩ : Fin 6).1 = a.1 := rfl
      have hsub : ∀ b : Fin 6, b.1 = a.1 → base6 b ∉ B c := by
        intro b hb
        rw [← hb] at hcond
        fin_cases b <;> fin_cases c <;> dsimp only [base6] at hcond ⊢ <;>
          first
          | exact absurd hcond (by decide)
          | exact hv0_n3 | exact hp0_n1 | exact hp0_n2 | exact hp1_n0 | exact hp1_n2
          | exact hp2_n0 | exact hp2_n1
          | exact (hAi_only 0 u0 hu0).2 3 (by decide)
          | exact (hAi_only 1 u1 hu1).2 3 (by decide)
      exact hsub ⟨a.1, ha6⟩ rfl
    · exact hZ_notB _ (hmkV_Z a (by omega) hav.1) c
  let FZ := mfOfIdx H_large B mkV (type2Z_ne k) hmkNe (type2Z_good k) hmkGood (type2Z_avoids k) hmkAv T hchk
  refine ⟨FZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv c
    obtain ⟨r, hr, rfl⟩ := hZsub v hv
    dsimp only [type2Z_covZ] at hcovZ
    have h1 := List.all_eq_true.mp hcovZ r (List.mem_finRange r)
    simp only [hr, decide_true, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 c (List.mem_finRange c)
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp h2
    rw [isMatched_mfOfIdx_iff]
    refine ⟨q, hq, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hqr
    have hz_eq : ∀ a : Fin 10, a.1 = 6 + r.1 → zs r = mkV a := fun a ha => by
      rw [hmkV_ge6 a (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rcases hqr with hq1 | hq2
    · exact Or.inl (hz_eq q.1 hq1)
    · exact Or.inr (hz_eq q.2 hq2)
  · exact mfOfIdx_hit_subset Z (fun a => 6 ≤ a.1 && a.1 < 6 + k)
      (fun a ha => by simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact hmkV_Z a ha.1 ha.2) hhitZ
  · intro i u hu c hc hm
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨q, hq, hu'⟩ := hm
    dsimp only [type2Z_noA] at hnoA
    have hc1 := List.all_eq_true.mp hnoA c (List.mem_finRange c)
    have hne3 : (c == 3) = false := beq_false_of_ne hc
    rw [hne3, Bool.false_or] at hc1
    have hqok := List.all_eq_true.mp hc1 q hq
    simp only [Bool.and_eq_true, bne_iff_ne] at hqok
    have hlt_q : q.1.1 < 6 + k ∧ q.2.1 < 6 + k := by
      have hchk' := hchk
      simp only [checkIdxTable, Bool.and_eq_true] at hchk'
      have hcOk := List.all_eq_true.mp hchk'.1 c (List.mem_finRange c)
      have hqOk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hcOk).1 q hq
      simp only [Bool.and_eq_true, type2Z_avoids, decide_eq_true_eq] at hqOk
      exact ⟨hqOk.1.2.1, hqOk.2.1⟩
    have hnotA : ∀ a : Fin 10, a.1 < 6 + k → a.1 ≠ 4 → a.1 ≠ 5 → mkV a ≠ u := by
      intro a halt h4 h5 heq
      by_cases ha6 : a.1 < 6
      · rw [hmkV_lt6 a ha6] at heq
        have ha4 : a.1 < 4 := by omega
        have hCmem : base6 ⟨a.1, ha6⟩ ∈ C := by
          rcases a with ⟨av, _⟩; dsimp only [base6] at ha4 ⊢
          match av with | 0 | 1 | 2 | 3 => simp [hC_eq] | _ + 4 => omega
        exact hA_notC i u hu (heq ▸ hCmem)
      · exact hA_notZ i u hu (heq ▸ hmkV_Z a (by omega) halt)
    rcases hu' with rfl | rfl
    · exact hnotA q.1 hlt_q.1 hqok.1.1 hqok.1.2 rfl
    · exact hnotA q.2 hlt_q.2 hqok.2.1 hqok.2.2 rfl
  · intro u huZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨q, hq, hu'⟩ := hm
    dsimp only [type2Z_m3Ok] at hm3Ok
    have hqok := List.all_eq_true.mp hm3Ok q hq
    simp only [Bool.and_eq_true] at hqok
    have hstep : ∀ a : Fin 10,
        ((6 ≤ a.1 && a.1 < 6 + k) || (a.1 == 0) || (k == 4 && a.1 == 4) || (k == 3 && (a.1 == 4 || a.1 == 5))) = true →
        u = mkV a → u = v0 ∨ (Z.card = 4 ∧ u = u0) ∨ (Z.card = 3 ∧ (u = u0 ∨ u = u1)) := by
      intro a ha heq; subst heq
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      rcases ha with ((⟨h1, h2⟩ | h0) | ⟨hk4, h4⟩) | ⟨hk3, h4 | h5⟩
      · exact (huZ (hmkV_Z a h1 h2)).elim
      · have ha0 : a = 0 := Fin.ext h0; subst ha0; exact Or.inl (by rw [hmkV_lt6 0 (by decide)]; rfl)
      · have ha4 : a = 4 := Fin.ext h4; subst ha4; exact Or.inr (Or.inl ⟨hk.trans hk4, by rw [hmkV_lt6 4 (by decide)]; rfl⟩)
      · have ha4 : a = 4 := Fin.ext h4; subst ha4; exact Or.inr (Or.inr ⟨hk.trans hk3, Or.inl (by rw [hmkV_lt6 4 (by decide)]; rfl)⟩)
      · have ha5 : a = 5 := Fin.ext h5; subst ha5; exact Or.inr (Or.inr ⟨hk.trans hk3, Or.inr (by rw [hmkV_lt6 5 (by decide)]; rfl)⟩)
    rcases hu' with hu1' | hu2'
    · exact hstep q.1 hqok.1 hu1'
    · exact hstep q.2 hqok.2 hu2'
  · intro h3
    have hk3 : k = 3 := hk.symm.trans h3
    obtain ⟨h4, h5⟩ := h3hit hk3
    have hu0eq : mkV 4 = u0 := by rw [hmkV_lt6 4 (by decide)]; rfl
    have hu1eq : mkV 5 = u1 := by rw [hmkV_lt6 5 (by decide)]; rfl
    exact ⟨hu0eq ▸ isMatched_mfOfIdx_of_any 3 4 h4, hu1eq ▸ isMatched_mfOfIdx_of_any 3 5 h5⟩
  · intro h4
    have hk4 : k = 4 := hk.symm.trans h4
    have hu0eq : mkV 4 = u0 := by rw [hmkV_lt6 4 (by decide)]; rfl
    exact hu0eq ▸ isMatched_mfOfIdx_of_any 3 4 (h4hit hk4)

private def type2C_blk (a : Fin 10) : Fin 4 := ⟨a.1 / 3, by omega⟩

private def type2C_ne (hasX3 : Bool) (hasW : Fin 3 → Bool) (a b : Fin 10) : Bool :=
  (hasX3 || (a.1 < 9 && b.1 < 9)) &&
  if type2C_blk a != type2C_blk b then true
  else if h : a.1 < 9 then
    hasW ⟨a.1 / 3, by omega⟩ && ((a.1 % 3 == 0 && b.1 % 3 == 2) || (a.1 % 3 == 2 && b.1 % 3 == 0))
  else false

private def type2C_good (hasX3 : Bool) (a b : Fin 10) : Bool :=
  (hasX3 || (a.1 < 9 && b.1 < 9)) && (type2C_blk a != type2C_blk b)

private def type2C_avoids (hasX3 : Bool) (c : Fin 4) (a : Fin 10) : Bool :=
  (hasX3 || a.1 < 9) && ((type2C_blk a).1 != c.1)

private def type2C_Tnone : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(3, 7)], [(1, 6)], [(0, 4)], [] ]

private def type2C_Tw1 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(3, 7), (9, 5)], [(1, 6)], [(0, 4)], [] ]

private def type2C_Tw2 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(3, 7)], [(1, 6), (9, 8)], [(0, 4)], [] ]

private def type2C_Tw0 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(3, 7)], [(1, 6)], [(0, 4), (9, 2)], [] ]

private def type2C_T111_z3 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(9, 6)], [(0, 6)], [(0, 3)], [] ]

private def type2C_T111_z4 : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(3, 6)], [(9, 6)], [(0, 3)], [] ]

private def type2C_T111_ot : Fin 4 → List (Fin 10 × Fin 10) :=
  ![ [(9, 6)], [(0, 6)], [(0, 3)], [(3, 6)] ]

private def type2C_baseHits (T : Fin 4 → List (Fin 10 × Fin 10)) : Bool :=
  idxHit10 T 2 0 && idxHit10 T 1 1 && idxHit10 T 0 3 && idxHit10 T 2 4 && idxHit10 T 1 6 && idxHit10 T 0 7

private lemma chk_t2c_none : checkIdxTable (type2C_ne false ![false, false, false]) (type2C_good false) (type2C_avoids false) type2C_Tnone = true ∧
    type2C_baseHits type2C_Tnone = true := by decide

private lemma chk_t2c_w1 : checkIdxTable (type2C_ne true ![false, true, false]) (type2C_good true) (type2C_avoids true) type2C_Tw1 = true ∧
    type2C_baseHits type2C_Tw1 = true ∧ idxHit10 type2C_Tw1 0 9 = true := by decide

private lemma chk_t2c_w2 : checkIdxTable (type2C_ne true ![false, false, true]) (type2C_good true) (type2C_avoids true) type2C_Tw2 = true ∧
    type2C_baseHits type2C_Tw2 = true ∧ idxHit10 type2C_Tw2 1 9 = true := by decide

private lemma chk_t2c_w0 : checkIdxTable (type2C_ne true ![true, false, false]) (type2C_good true) (type2C_avoids true) type2C_Tw0 = true ∧
    type2C_baseHits type2C_Tw0 = true ∧ idxHit10 type2C_Tw0 2 9 = true := by decide

private lemma chk_t2c_111_z3 : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_z3 = true ∧
    idxHit10 type2C_T111_z3 1 0 = true ∧ idxHit10 type2C_T111_z3 2 0 = true ∧ idxHit10 type2C_T111_z3 2 3 = true ∧
    idxHit10 type2C_T111_z3 0 6 = true ∧ idxHit10 type2C_T111_z3 1 6 = true ∧ idxHit10 type2C_T111_z3 0 9 = true := by decide

private lemma chk_t2c_111_z4 : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_z4 = true ∧
    idxHit10 type2C_T111_z4 2 0 = true ∧ idxHit10 type2C_T111_z4 0 3 = true ∧ idxHit10 type2C_T111_z4 2 3 = true ∧
    idxHit10 type2C_T111_z4 0 6 = true ∧ idxHit10 type2C_T111_z4 1 6 = true ∧ idxHit10 type2C_T111_z4 1 9 = true := by decide

private lemma chk_t2c_111_ot : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_ot = true ∧
    idxHit10 type2C_T111_ot 1 0 = true ∧ idxHit10 type2C_T111_ot 2 0 = true ∧ idxHit10 type2C_T111_ot 2 3 = true ∧
    idxHit10 type2C_T111_ot 3 3 = true ∧ idxHit10 type2C_T111_ot 0 6 = true ∧ idxHit10 type2C_T111_ot 1 6 = true ∧
    idxHit10 type2C_T111_ot 0 9 = true := by decide

private lemma type2_mkFc {n : ℕ} (B : Fin 4 → Finset (Fin n)) (A : Fin 4 → Finset (Fin n))
    (hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j)
    (hasX3 : Bool) (hasW : Fin 3 → Bool) (v : Fin 10 → Fin n)
    (hvA : ∀ a : Fin 10, (hasX3 = true ∨ a.1 < 9) → v a ∈ A (type2C_blk a))
    (hWne : ∀ i : Fin 3, hasW i = true → v ⟨3 * i.1, by omega⟩ ≠ v ⟨3 * i.1 + 2, by omega⟩)
    (T : Fin 4 → List (Fin 10 × Fin 10))
    (hchk : checkIdxTable (type2C_ne hasX3 hasW) (type2C_good hasX3) (type2C_avoids hasX3) T = true) :
    ∃ Fc : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      (∀ c, ∀ e ∈ Fc.M c, ∀ x ∈ e, ∃ i : Fin 4, x ∈ A i) ∧
      (∀ c a, idxHit10 T c a = true → isMatched Fc c (v a)) ∧
      (∀ c x, isMatched Fc c x → ∃ q ∈ T c, x = v q.1 ∨ x = v q.2) := by
  let H_large := (univ : Finset (Fin 4)).image B
  have hA_disj : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x ≠ y := by
    intro i j hij x hx y hy h; subst h; exact (hAi_only i x hx).2 j hij.symm (hAi_only j x hy).1
  have hne : ∀ a b : Fin 10, type2C_ne hasX3 hasW a b = true → v a ≠ v b := by
    intro a b h
    simp only [type2C_ne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hguard, hrest⟩
    have ha_ok : hasX3 = true ∨ a.1 < 9 := hguard.imp id (fun h => h.1)
    have hb_ok : hasX3 = true ∨ b.1 < 9 := hguard.imp id (fun h => h.2)
    by_cases hblk : type2C_blk a ≠ type2C_blk b
    · exact hA_disj _ _ hblk _ (hvA a ha_ok) _ (hvA b hb_ok)
    · push_neg at hblk
      have hbf : (type2C_blk a != type2C_blk b) = false := bne_eq_false_iff_eq.mpr hblk
      rw [if_neg (by simp [hbf])] at hrest
      split_ifs at hrest with ha9
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrest
      have hdiv : a.1 / 3 = b.1 / 3 := congrArg Fin.val hblk
      have hW := hWne ⟨a.1 / 3, by omega⟩ hrest.1
      rcases hrest.2 with ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩
      · convert hW using 2 <;> exact Fin.ext (by dsimp only; omega)
      · convert hW.symm using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hgood : ∀ a b : Fin 10, type2C_good hasX3 a b = true → ∀ X ∈ H_large, ¬ (v a ∈ X ∧ v b ∈ X) := by
    intro a b hg X hX ⟨haX, hbX⟩
    simp only [type2C_good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
    obtain ⟨k, _, rfl⟩ := mem_image.mp hX
    have haA := hvA a (hg.1.imp id (fun h => h.1))
    have hbA := hvA b (hg.1.imp id (fun h => h.2))
    by_cases hka : k = type2C_blk a
    · subst hka; exact (hAi_only _ _ hbA).2 _ hg.2 hbX
    · exact (hAi_only _ _ haA).2 _ hka haX
  have hav : ∀ c : Fin 4, ∀ a : Fin 10, type2C_avoids hasX3 c a = true → v a ∉ B c := by
    intro c a ha
    simp only [type2C_avoids, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ha
    exact (hAi_only _ _ (hvA a ha.1)).2 c (fun h => ha.2 (congrArg Fin.val h).symm)
  let Fc := mfOfIdx H_large B v (type2C_ne hasX3 hasW) hne (type2C_good hasX3) hgood (type2C_avoids hasX3) hav T hchk
  refine ⟨Fc, ?_, fun c a ha => isMatched_mfOfIdx_of_any c a ha, fun c x hm => (isMatched_mfOfIdx_iff c x).mp hm⟩
  intro c e he x hx
  dsimp only [Fc, mfOfIdx, mfOfPairs] at he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  have hp' := List.mem_toFinset.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  have hchk' := hchk
  simp only [checkIdxTable, Bool.and_eq_true] at hchk'
  have hcOk := List.all_eq_true.mp hchk'.1 c (List.mem_finRange c)
  have hqOk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hcOk).1 q hq
  simp only [Bool.and_eq_true, type2C_avoids, Bool.or_eq_true, decide_eq_true_eq] at hqOk
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨type2C_blk q.1, hvA q.1 hqOk.1.2.1⟩
  · exact ⟨type2C_blk q.2, hvA q.2 hqOk.2.1⟩

/-- **Type II (`K_4` 3-Star at `v0` plus transversal `B 3` hitting `B 0, B 1, B 2` at `p0, p1, p2`, `m = 4`)**. -/
lemma solve_K4_type2 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hBinj : Function.Injective B)
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (v0 p0 p1 p2 : Fin n)
    (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_n3 : v0 ∉ B 3)
    (hp0 : p0 ∈ B 0 ∩ B 3) (hp1 : p1 ∈ B 1 ∩ B 3) (hp2 : p2 ∈ B 2 ∩ B 3) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 4)).image B
  have hm0 : p0 ∈ B 0 ∧ p0 ∈ B 3 := mem_inter.mp hp0
  have hm1 : p1 ∈ B 1 ∧ p1 ∈ B 3 := mem_inter.mp hp1
  have hm2 : p2 ∈ B 2 ∧ p2 ∈ B 3 := mem_inter.mp hp2
  have dv0_p0 : v0 ≠ p0 := fun h => hv0_n3 (h ▸ hm0.2)
  have dv0_p1 : v0 ≠ p1 := fun h => hv0_n3 (h ▸ hm1.2)
  have dv0_p2 : v0 ≠ p2 := fun h => hv0_n3 (h ▸ hm2.2)
  have hp0_n1 : p0 ∉ B 1 := fun h => dv0_p0 (card_le_one.mp (hBlin 0 1 (by decide)) v0 (mem_inter.mpr ⟨hv0_0, hv0_1⟩) p0 (mem_inter.mpr ⟨hm0.1, h⟩))
  have hp0_n2 : p0 ∉ B 2 := fun h => dv0_p0 (card_le_one.mp (hBlin 0 2 (by decide)) v0 (mem_inter.mpr ⟨hv0_0, hv0_2⟩) p0 (mem_inter.mpr ⟨hm0.1, h⟩))
  have hp1_n0 : p1 ∉ B 0 := fun h => dv0_p1 (card_le_one.mp (hBlin 0 1 (by decide)) v0 (mem_inter.mpr ⟨hv0_0, hv0_1⟩) p1 (mem_inter.mpr ⟨h, hm1.1⟩))
  have hp1_n2 : p1 ∉ B 2 := fun h => dv0_p1 (card_le_one.mp (hBlin 1 2 (by decide)) v0 (mem_inter.mpr ⟨hv0_1, hv0_2⟩) p1 (mem_inter.mpr ⟨hm1.1, h⟩))
  have hp2_n0 : p2 ∉ B 0 := fun h => dv0_p2 (card_le_one.mp (hBlin 0 2 (by decide)) v0 (mem_inter.mpr ⟨hv0_0, hv0_2⟩) p2 (mem_inter.mpr ⟨h, hm2.1⟩))
  have hp2_n1 : p2 ∉ B 1 := fun h => dv0_p2 (card_le_one.mp (hBlin 1 2 (by decide)) v0 (mem_inter.mpr ⟨hv0_1, hv0_2⟩) p2 (mem_inter.mpr ⟨h, hm2.1⟩))
  have dp01 : p0 ≠ p1 := fun h => hp0_n1 (h ▸ hm1.1)
  have dp02 : p0 ≠ p2 := fun h => hp0_n2 (h ▸ hm2.1)
  have dp12 : p1 ≠ p2 := fun h => hp1_n2 (h ▸ hm2.1)
  let C : Finset (Fin n) := {v0, p0, p1, p2}
  let A : Fin 4 → Finset (Fin n) := fun i => B i \ C
  have hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j := by
    intro i x hx
    obtain ⟨hxBi, hxC⟩ := mem_sdiff.mp hx
    refine ⟨hxBi, fun j hji hxBj => hxC ?_⟩
    have huniq : ∀ {a b : Fin 4} {q : Fin n}, a ≠ b → q ∈ B a ∩ B b → x ∈ B a → x ∈ B b → x = q :=
      fun {a b q} hab hq hxa hxb => card_le_one.mp (hBlin a b hab) x (mem_inter.mpr ⟨hxa, hxb⟩) q hq
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_eq_mk, ne_eq, not_true_eq_false] at hji <;>
      try exact (hji rfl).elim
    all_goals
      simp only [C, mem_insert, mem_singleton]
      first
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_0, hv0_1⟩) hxBi hxBj)
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_0, hv0_1⟩) hxBj hxBi)
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_0, hv0_2⟩) hxBi hxBj)
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_0, hv0_2⟩) hxBj hxBi)
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_1, hv0_2⟩) hxBi hxBj)
      | exact Or.inl (huniq (by decide) (mem_inter.mpr ⟨hv0_1, hv0_2⟩) hxBj hxBi)
      | exact Or.inr (Or.inl (huniq (by decide) hp0 hxBi hxBj))
      | exact Or.inr (Or.inl (huniq (by decide) hp0 hxBj hxBi))
      | exact Or.inr (Or.inr (Or.inl (huniq (by decide) hp1 hxBi hxBj)))
      | exact Or.inr (Or.inr (Or.inl (huniq (by decide) hp1 hxBj hxBi)))
      | exact Or.inr (Or.inr (Or.inr (huniq (by decide) hp2 hxBi hxBj)))
      | exact Or.inr (Or.inr (Or.inr (huniq (by decide) hp2 hxBj hxBi)))
  have hA0_card : (A 0).card + 2 = (B 0).card := by
    have h : B 0 ∩ C = {v0, p0} := by
      ext x; simp only [mem_inter, C, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := Finset.card_sdiff_add_card_inter (B 0) C
    rw [h, card_pair dv0_p0] at hc; exact hc
  have hA1_card : (A 1).card + 2 = (B 1).card := by
    have h : B 1 ∩ C = {v0, p1} := by
      ext x; simp only [mem_inter, C, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := Finset.card_sdiff_add_card_inter (B 1) C
    rw [h, card_pair dv0_p1] at hc; exact hc
  have hA2_card : (A 2).card + 2 = (B 2).card := by
    have h : B 2 ∩ C = {v0, p2} := by
      ext x; simp only [mem_inter, C, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := Finset.card_sdiff_add_card_inter (B 2) C
    rw [h, card_pair dv0_p2] at hc; exact hc
  have hA3_card : (A 3).card + 3 = (B 3).card := by
    have h : B 3 ∩ C = {p0, p1, p2} := by
      ext x; simp only [mem_inter, C, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp_all
    have hc := Finset.card_sdiff_add_card_inter (B 3) C
    rw [h, card_insert_of_notMem (by simp [dp01, dp02]), card_pair dp12] at hc; exact hc
  -- Pick u0 ∈ A 0, u1 ∈ A 1, u2 ∈ A 2 (always exist since |B i| ≥ 3 -> |A i| ≥ 1!)
  obtain ⟨u0, hu0⟩ := card_pos.mp (by have := hB3 0; omega : 0 < (A 0).card)
  obtain ⟨u1, hu1⟩ := card_pos.mp (by have := hB3 1; omega : 0 < (A 1).card)
  obtain ⟨u2, hu2⟩ := card_pos.mp (by have := hB3 2; omega : 0 < (A 2).card)
  -- Pick optional second element w_i ∈ (A i).erase u_i when |A i| ≥ 2
  let secOpt (i : Fin 3) (ui : Fin n) (hui : ui ∈ A i.castSucc) : Option (Fin n) :=
    if h : 2 ≤ (A i.castSucc).card then
      some (card_pos.mp (by rw [card_erase_of_mem hui]; omega : 0 < ((A i.castSucc).erase ui).card)).choose
    else none
  let w0Opt := secOpt 0 u0 hu0
  let w1Opt := secOpt 1 u1 hu1
  let w2Opt := secOpt 2 u2 hu2
  have hsec_spec : ∀ (i : Fin 3) (ui : Fin n) (hui : ui ∈ A i.castSucc) (w : Fin n),
      secOpt i ui hui = some w → w ∈ A i.castSucc ∧ w ≠ ui ∧ 2 ≤ (A i.castSucc).card := by
    intro i ui hui w hw
    dsimp only [secOpt] at hw
    split_ifs at hw with h
    injection hw with heq; subst heq
    have hmem := (card_pos.mp (by rw [card_erase_of_mem hui]; omega : 0 < ((A i.castSucc).erase ui).card)).choose_spec
    exact ⟨(mem_erase.mp hmem).2, (mem_erase.mp hmem).1, h⟩
  have hsec_eq2 : ∀ (i : Fin 3) (ui : Fin n) (hui : ui ∈ A i.castSucc) (x : Fin n),
      (A i.castSucc).card = 2 → x ∈ A i.castSucc → x ≠ ui → secOpt i ui hui = some x := by
    intro i ui hui x h2 hx hne
    dsimp only [secOpt]; rw [dif_pos (by omega)]
    congr 1
    have hc1 : ((A i.castSucc).erase ui).card = 1 := by rw [card_erase_of_mem hui, h2]
    exact card_le_one.mp (by omega) _ (card_pos.mp (by omega)).choose_spec _ (mem_erase.mpr ⟨hne, hx⟩)
  -- Partner p_a i: if |A i| = 2 use w_i, else use u_i!
  let pa0 : Fin n := if (A 0).card = 2 then w0Opt.getD u0 else u0
  let pa1 : Fin n := if (A 1).card = 2 then w1Opt.getD u1 else u1
  let pa2 : Fin n := if (A 2).card = 2 then w2Opt.getD u2 else u2
  have hpa0_mem : pa0 ∈ A 0 := by
    dsimp only [pa0]; split_ifs with h
    · cases hw : w0Opt with
      | none => exact hu0
      | some w => exact (hsec_spec 0 u0 hu0 w hw).1
    · exact hu0
  have hpa1_mem : pa1 ∈ A 1 := by
    dsimp only [pa1]; split_ifs with h
    · cases hw : w1Opt with
      | none => exact hu1
      | some w => exact (hsec_spec 1 u1 hu1 w hw).1
    · exact hu1
  have hpa2_mem : pa2 ∈ A 2 := by
    dsimp only [pa2]; split_ifs with h
    · cases hw : w2Opt with
      | none => exact hu2
      | some w => exact (hsec_spec 2 u2 hu2 w hw).1
    · exact hu2
  -- Optional x3 when (B 3).card = 4 (i.e. (A 3).card = 1)
  let x3Opt : Option (Fin n) :=
    if h : (B 3).card = 4 then some (card_pos.mp (by omega : 0 < (A 3).card)).choose else none
  have hx3_spec : ∀ x, x3Opt = some x → x ∈ A 3 ∧ (B 3).card = 4 := by
    intro x hx; dsimp only [x3Opt] at hx
    split_ifs at hx with h
    injection hx with heq; subst heq
    exact ⟨(card_pos.mp (by omega : 0 < (A 3).card)).choose_spec, h⟩
  have hx3_uniq : ∀ x, (B 3).card = 4 → x ∈ A 3 → x3Opt = some x := by
    intro x h4 hx; dsimp only [x3Opt]; rw [dif_pos h4]; congr 1
    exact card_le_one.mp (by omega) _ (card_pos.mp (by omega)).choose_spec _ hx
  -- Helpers for disjointness of A 0, A 1, A 2, A 3, C, Z
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hnot_in_H_Z : ∀ z ∈ Z, ∀ w : Fin n, ∀ X ∈ H_large, ¬ (z ∈ X ∧ w ∈ X) := by
    intro z hz w X hX ⟨hzX, _⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact hZ_notB z hz i hzX
  have hnot_in_H_A : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, ∀ X ∈ H_large, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i j hij u hu w hw X hX ⟨huX, hwX⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hX
    by_cases hki : k = i
    · subst hki; exact (hAi_only j w hw).2 k hij hwX
    · exact (hAi_only i u hu).2 k hki huX
  have hA_disj : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, u ≠ w := by
    intro i j hij u hu w hw heq; subst heq
    exact (hAi_only i u hu).2 j hij.symm (hAi_only j u hw).1
  have hA_notZ : ∀ i : Fin 4, ∀ u ∈ A i, u ∉ Z := fun i u hu hZ => hZ_notB u hZ i (hAi_only i u hu).1
  have hC_notZ : ∀ v ∈ C, v ∉ Z := by
    intro v hv hZ; simp only [C, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hZ_notB v hZ 0 hv0_0
    · exact hZ_notB v hZ 0 hm0.1
    · exact hZ_notB v hZ 1 hm1.1
    · exact hZ_notB v hZ 2 hm2.1
  have hA_notC : ∀ i : Fin 4, ∀ u ∈ A i, u ∉ C := fun i u hu => (mem_sdiff.mp hu).2
  -- Step A: Build F_Z covering all of Z!
  -- Uses ONLY {p1,p2} in M0, {p0,p2} in M1, {p0,p1} in M2, and:
  --   z=0,2,even≥6: nothing in M3
  --   z=1,odd≥5: only v0 in M3
  --   z=4: only v0, u0 in M3
  --   z=3: only v0, u0, u1 in M3
  have hFZ_exists : ∃ FZ : MatchFamily H_large B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched FZ c v) ∧
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ i : Fin 4, ∀ u ∈ A i, ∀ c : Fin 4, c ≠ 3 → ¬ isMatched FZ c u) ∧
      (∀ u : Fin n, u ∉ Z → isMatched FZ 3 u →
        u = v0 ∨ (Z.card = 4 ∧ u = u0) ∨ (Z.card = 3 ∧ (u = u0 ∨ u = u1))) ∧
      (Z.card = 3 → isMatched FZ 3 u0 ∧ isMatched FZ 3 u1) ∧
      (Z.card = 4 → isMatched FZ 3 u0) := by
    have hbuildZ := type2_build_FZ B C A Z v0 p0 p1 p2 u0 u1 rfl hZ_notB hC_notZ hA_notZ hA_notC
      hu0 hu1 hAi_only hv0_n3 hp0_n1 hp0_n2 hp1_n0 hp1_n2 hp2_n0 hp2_n1 dv0_p0 dv0_p1 dv0_p2 dp01 dp02 dp12
    by_cases hz0 : Z.card = 0
    · refine ⟨emptyMF H_large B, ?_, by simp [emptyMF], fun _ _ _ _ _ => isMatched_emptyMF _ _,
        fun _ _ h => (isMatched_emptyMF _ _ h).elim, by omega, by omega⟩
      intro v hv; have := card_pos.mpr ⟨v, hv⟩; omega
    by_cases hz1 : Z.card = 1
    · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
      have hz0Z : z0 ∈ Z := hZeq ▸ by simp
      exact hbuildZ 1 hz1 ![z0, v0, v0, v0]
        (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z)
        (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hr hs <;> first | omega | exact (hrs rfl).elim)
        (fun v hv => by rw [hZeq, mem_singleton] at hv; exact ⟨0, by omega, hv⟩)
        type2Z_T1 chk_t2z_1.1 chk_t2z_1.2.1 chk_t2z_1.2.2.1 chk_t2z_1.2.2.2.1 chk_t2z_1.2.2.2.2 (by omega) (by omega)
    by_cases hz2 : Z.card = 2
    · obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
      have hz0Z : z0 ∈ Z := hZeq ▸ by simp
      have hz1Z : z1 ∈ Z := hZeq ▸ by simp
      exact hbuildZ 2 hz2 ![z0, z1, v0, v0]
        (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z | exact hz1Z)
        (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm)
        (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
        type2Z_T2 chk_t2z_2.1 chk_t2z_2.2.1 chk_t2z_2.2.2.1 chk_t2z_2.2.2.2.1 chk_t2z_2.2.2.2.2 (by omega) (by omega)
    by_cases hz3 : Z.card = 3
    · obtain ⟨z0, z1, z2, hz01, hz02, hz12, hZeq⟩ := exists_three_of_card_eq_three hz3
      have hz0Z : z0 ∈ Z := hZeq ▸ by simp
      have hz1Z : z1 ∈ Z := hZeq ▸ by simp
      have hz2Z : z2 ∈ Z := hZeq ▸ by simp
      exact hbuildZ 3 hz3 ![z0, z1, z2, v0]
        (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z | exact hz1Z | exact hz2Z)
        (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz12 | exact hz12.symm)
        (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩)
        type2Z_T3 chk_t2z_3.1 chk_t2z_3.2.1 chk_t2z_3.2.2.1 chk_t2z_3.2.2.2.1 chk_t2z_3.2.2.2.2 (fun _ => chk_t2z_3_hits) (by omega)
    by_cases hz4 : Z.card = 4
    · obtain ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, hZeq⟩ := exists_four_of_card_eq_four hz4
      have hz0Z : z0 ∈ Z := hZeq ▸ by simp
      have hz1Z : z1 ∈ Z := hZeq ▸ by simp
      have hz2Z : z2 ∈ Z := hZeq ▸ by simp
      have hz3Z : z3 ∈ Z := hZeq ▸ by simp
      exact hbuildZ 4 hz4 ![z0, z1, z2, z3]
        (fun r _ => by fin_cases r; exact hz0Z; exact hz1Z; exact hz2Z; exact hz3Z)
        (fun r s _ _ hrs => by fin_cases r <;> fin_cases s <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> first
          | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
          | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
        (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩)
        type2Z_T4 chk_t2z_4.1 chk_t2z_4.2.1 chk_t2z_4.2.2.1 chk_t2z_4.2.2.2.1 chk_t2z_4.2.2.2.2 (by omega) (fun _ => chk_t2z_4_hits)
    · have hbig : (Z.card % 2 = 1 ∧ 4 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 5 ≤ Z.card) := by omega
      let wZ (c : Fin 4) : Fin n := match c.1 with | 0 => p1 | 1 => p2 | 2 => p0 | _ => v0
      obtain ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily H_large B Z
        (fun X hX => by obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact disjoint_left.mpr fun v hv => hZ_notB v hv i)
        (fun c => disjoint_left.mpr fun v hv => hZ_notB v hv c)
        wZ
        (fun c => by fin_cases c <;> dsimp only [wZ] <;> exact hC_notZ _ (by simp [C]))
        (fun c => by fin_cases c <;> dsimp only [wZ] <;> assumption)
        hbig
      refine ⟨FZ, hFZ_cov, hFZ_hitZ, ?_, ?_, by omega, by omega⟩
      · intro i u hu c hc hm
        obtain ⟨_, rfl⟩ := hFZ_out c u (hA_notZ i u hu) hm
        fin_cases c <;> dsimp only [wZ] at hu ⊢ <;> first | exact (hc rfl).elim | exact hA_notC i _ hu (by simp [C])
      · intro u huZ hm
        obtain ⟨_, rfl⟩ := hFZ_out 3 u huZ hm
        exact Or.inl rfl
  obtain ⟨FZ, hFZ_cov, hFZ_hitZ, hFZ_noA, hFZ_M3, hFZ_z3, hFZ_z4⟩ := hFZ_exists
  -- Step B: Build F_core purely inside A 0 ∪ A 1 ∪ A 2 ∪ A 3 (disjoint from C and Z)!
  -- Notice: if x3 exists and |A 1| ≥ 2, add (x3, w1) to M0 (w1 ∈ A 1 \ {u1});
  --         if x3 exists and |A 1| = 1, |A 2| ≥ 2, add (x3, w2) to M1;
  --         if x3 exists and |A 1| = |A 2| = 1, |A 0| ≥ 2, add (x3, w0) to M2;
  --         if x3 exists and |A 0| = |A 1| = |A 2| = 1:
  --           z = 3: M0=[(x3,u2)], M1=[(u0,u2)], M2=[(u0,u1)], M3=[]
  --           z = 4: M0=[(u1,u2)], M1=[(x3,u2)], M2=[(u0,u1)], M3=[]
  --           else:  M0=[(x3,u2)], M1=[(u0,u2)], M2=[(u0,u1)], M3=[(u1,u2)]
  -- Helper: check coverage sufficiency for Type II!
  have hcov_suff : ∀ F : MatchFamily H_large B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched F c v) →
      ((A 0).card = 1 → 2 ≤ cov F u0) →
      ((A 1).card = 1 → 2 ≤ cov F u1) →
      ((A 2).card = 1 → 2 ≤ cov F u2) →
      ((A 0).card = 2 → 1 ≤ cov F u0 ∧ ∀ w, w0Opt = some w → 1 ≤ cov F w) →
      ((A 1).card = 2 → 1 ≤ cov F u1 ∧ ∀ w, w1Opt = some w → 1 ≤ cov F w) →
      ((A 2).card = 2 → 1 ≤ cov F u2 ∧ ∀ w, w2Opt = some w → 1 ≤ cov F w) →
      (∀ x, x3Opt = some x → 1 ≤ cov F x) →
      ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro F hZ' ha01 ha11 ha21 ha02 ha12 ha22 hx3' v
    rw [sum_deg_four B hBinj v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZ' v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by by_contra h; exact hvZ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      by_cases hvC : v ∈ C
      · have h2 : ∃ i j : Fin 4, i ≠ j ∧ v ∈ B i ∧ v ∈ B j := by
          simp only [C, mem_insert, mem_singleton] at hvC
          rcases hvC with rfl | rfl | rfl | rfl
          · exact ⟨0, 1, by decide, hv0_0, hv0_1⟩
          · exact ⟨0, 3, by decide, hm0.1, hm0.2⟩
          · exact ⟨1, 3, by decide, hm1.1, hm1.2⟩
          · exact ⟨2, 3, by decide, hm2.1, hm2.2⟩
        obtain ⟨i, j, hij, hvi, hvj⟩ := h2
        have hsum := Finset.sum_le_sum_of_subset (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
          (subset_univ ({i, j} : Finset (Fin 4)))
        rw [Finset.sum_pair hij, if_pos hvi, if_pos hvj] at hsum
        have := hB3 i; have := hB3 j; omega
      · have hsingle : ∀ i : Fin 4, v ∈ B i → (B i).card - 1 ≤ ∑ k : Fin 4, if v ∈ B k then (B k).card - 1 else 0 := by
          intro i hvi
          have := Finset.single_le_sum (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          rwa [if_pos hvi] at this
        simp only [mem_union] at hvU
        rcases hvU with ((h0 | h1) | h2) | h3
        · have hvA : v ∈ A 0 := mem_sdiff.mpr ⟨h0, hvC⟩
          have hs := hsingle 0 h0
          by_cases hc1 : (A 0).card = 1
          · have hveq : v = u0 := card_le_one.mp (by omega) v hvA u0 hu0
            subst hveq; have := ha01 hc1; omega
          · by_cases hc2 : (A 0).card = 2
            · by_cases hveq : v = u0
              · subst hveq; have := (ha02 hc2).1; omega
              · have := (ha02 hc2).2 v (hsec_eq2 0 u0 hu0 v hc2 hvA hveq); omega
            · have := card_pos.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 1 := mem_sdiff.mpr ⟨h1, hvC⟩
          have hs := hsingle 1 h1
          by_cases hc1 : (A 1).card = 1
          · have hveq : v = u1 := card_le_one.mp (by omega) v hvA u1 hu1
            subst hveq; have := ha11 hc1; omega
          · by_cases hc2 : (A 1).card = 2
            · by_cases hveq : v = u1
              · subst hveq; have := (ha12 hc2).1; omega
              · have := (ha12 hc2).2 v (hsec_eq2 1 u1 hu1 v hc2 hvA hveq); omega
            · have := card_pos.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 2 := mem_sdiff.mpr ⟨h2, hvC⟩
          have hs := hsingle 2 h2
          by_cases hc1 : (A 2).card = 1
          · have hveq : v = u2 := card_le_one.mp (by omega) v hvA u2 hu2
            subst hveq; have := ha21 hc1; omega
          · by_cases hc2 : (A 2).card = 2
            · by_cases hveq : v = u2
              · subst hveq; have := (ha22 hc2).1; omega
              · have := (ha22 hc2).2 v (hsec_eq2 2 u2 hu2 v hc2 hvA hveq); omega
            · have := card_pos.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 3 := mem_sdiff.mpr ⟨h3, hvC⟩
          have hs := hsingle 3 h3
          have hpos := card_pos.mpr ⟨v, hvA⟩
          by_cases h4 : (B 3).card = 4
          · have := hx3' v (hx3_uniq v h4 hvA); omega
          · omega
  -- Helper: finish from ANY `Fcore` whose edges are inside `A 0 ∪ A 1 ∪ A 2 ∪ A 3` and disjoint from FZ on M3!
  have hfinish : ∀ (Fcore : MatchFamily H_large B),
      (∀ c, ∀ e ∈ Fcore.M c, ∀ v ∈ e, ∃ i : Fin 4, v ∈ A i) →
      (∀ v, ¬ (isMatched Fcore 3 v ∧ isMatched FZ 3 v)) →
      ((A 0).card = 1 → 2 ≤ cov Fcore u0 + cov FZ u0) →
      ((A 1).card = 1 → 2 ≤ cov Fcore u1 + cov FZ u1) →
      ((A 2).card = 1 → 2 ≤ cov Fcore u2 + cov FZ u2) →
      ((A 0).card = 2 → 1 ≤ cov Fcore u0 ∧ ∀ w, w0Opt = some w → 1 ≤ cov Fcore w) →
      ((A 1).card = 2 → 1 ≤ cov Fcore u1 ∧ ∀ w, w1Opt = some w → 1 ≤ cov Fcore w) →
      ((A 2).card = 2 → 1 ≤ cov Fcore u2 ∧ ∀ w, w2Opt = some w → 1 ≤ cov Fcore w) →
      (∀ x, x3Opt = some x → 1 ≤ cov Fcore x) →
      ∃ F : MatchFamily H_large B,
        ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro Fcore hcoreA hdisj3 h01 h11 h21 h02 h12 h22 hx3'
    have hvdisj : ∀ c v, ¬ (isMatched Fcore c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      by_cases hc3 : c = 3
      · subst hc3; exact hdisj3 v ⟨h1, h2⟩
      · obtain ⟨i, hi⟩ := hcoreA c _ h1.choose_spec.1 v h1.choose_spec.2
        exact hFZ_noA i v hi c hc3 h2
    have hedisj : ∀ c₁ c₂, Disjoint (Fcore.M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [disjoint_left]; intro e h1 h2
      obtain ⟨x, hx, hxZ⟩ := hFZ_hitZ c₂ e h2
      obtain ⟨i, hi⟩ := hcoreA c₁ e h1 x hx
      exact hA_notZ i x hi hxZ
    refine ⟨unionMF Fcore FZ hvdisj hedisj, hcov_suff _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hFZ_cov v hv c)
    · intro h; rw [cov_unionMF]; exact h01 h
    · intro h; rw [cov_unionMF]; exact h11 h
    · intro h; rw [cov_unionMF]; exact h21 h
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h02 h).1; omega, fun w hw => by rw [cov_unionMF]; have := (h02 h).2 w hw; omega⟩
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h12 h).1; omega, fun w hw => by rw [cov_unionMF]; have := (h12 h).2 w hw; omega⟩
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h22 h).1; omega, fun w hw => by rw [cov_unionMF]; have := (h22 h).2 w hw; omega⟩
    · intro x hx; rw [cov_unionMF]; have := hx3' x hx; omega
  -- Helper: check cross-block pair non-equality
  have hpair_block_ne : ∀ {i₁ j₁ i₂ j₂ : Fin 4} {a b c d : Fin n},
      a ∈ A i₁ → b ∈ A j₁ → c ∈ A i₂ → d ∈ A j₂ →
      ({i₁, j₁} : Finset (Fin 4)) ≠ {i₂, j₂} →
      ({a, b} : Finset (Fin n)) ≠ {c, d} := by
    intro i₁ j₁ i₂ j₂ a b c d ha hb hc hd hne h
    rw [pair_ne_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi : i₁ = i₂ := by by_contra h'; exact hA_disj i₁ i₂ h' a ha a hc rfl
      have hj : j₁ = j₂ := by by_contra h'; exact hA_disj j₁ j₂ h' b hb b hd rfl
      exact hne (by subst hi; subst hj; rfl)
    · have hi : i₁ = j₂ := by by_contra h'; exact hA_disj i₁ j₂ h' a ha a hd rfl
      have hj : j₁ = i₂ := by by_contra h'; exact hA_disj j₁ i₂ h' b hb b hc rfl
      exact hne (by subst hi; subst hj; exact pair_comm _ _)
  -- Helper to verify `pa0, pa1, pa2` hit `w_i` when `(A i).card = 2`
  have hpa0_eq : ∀ w, (A 0).card = 2 → w0Opt = some w → pa0 = w := fun w h2 hw => by simp [pa0, h2, hw]
  have hpa1_eq : ∀ w, (A 1).card = 2 → w1Opt = some w → pa1 = w := fun w h2 hw => by simp [pa1, h2, hw]
  have hpa2_eq : ∀ w, (A 2).card = 2 → w2Opt = some w → pa2 = w := fun w h2 hw => by simp [pa2, h2, hw]
  have hpa0_eq_u : (A 0).card = 1 → pa0 = u0 := fun h1 => by simp [pa0, show (A 0).card ≠ 2 by omega]
  have hpa1_eq_u : (A 1).card = 1 → pa1 = u1 := fun h1 => by simp [pa1, show (A 1).card ≠ 2 by omega]
  have hpa2_eq_u : (A 2).card = 1 → pa2 = u2 := fun h1 => by simp [pa2, show (A 2).card ≠ 2 by omega]
  -- Case split on x3Opt and |A i| using certified `type2_mkFc`!
  let mkVC (w0 w1 w2 x3 : Fin n) (a : Fin 10) : Fin n :=
    match a.1 with
    | 0 => u0 | 1 => pa0 | 2 => w0 | 3 => u1 | 4 => pa1 | 5 => w1
    | 6 => u2 | 7 => pa2 | 8 => w2 | _ => x3
  have hmkVC_A : ∀ w0 w1 w2 x3 (hasX3 : Bool),
      w0 ∈ A 0 → w1 ∈ A 1 → w2 ∈ A 2 → (hasX3 = true → x3 ∈ A 3) →
      ∀ a : Fin 10, (hasX3 = true ∨ a.1 < 9) → mkVC w0 w1 w2 x3 a ∈ A (type2C_blk a) := by
    intro w0 w1 w2 x3 hasX3 hw0 hw1 hw2 hx3' a hok
    rcases a with ⟨av, hav⟩; dsimp only [mkVC, type2C_blk] at hok ⊢
    match av with
    | 0 => exact hu0 | 1 => exact hpa0_mem | 2 => exact hw0
    | 3 => exact hu1 | 4 => exact hpa1_mem | 5 => exact hw1
    | 6 => exact hu2 | 7 => exact hpa2_mem | 8 => exact hw2
    | 9 => exact hx3' (hok.resolve_right (by omega))
    | _ + 10 => omega
  have hfinish_base : ∀ (hasX3 : Bool) (hasW : Fin 3 → Bool) (w0 w1 w2 x3 : Fin n)
      (hw0 : w0 ∈ A 0) (hw1 : w1 ∈ A 1) (hw2 : w2 ∈ A 2) (hx3' : hasX3 = true → x3 ∈ A 3)
      (hWne : ∀ i : Fin 3, hasW i = true → mkVC w0 w1 w2 x3 ⟨3 * i.1, by omega⟩ ≠ mkVC w0 w1 w2 x3 ⟨3 * i.1 + 2, by omega⟩)
      (T : Fin 4 → List (Fin 10 × Fin 10))
      (hchk : checkIdxTable (type2C_ne hasX3 hasW) (type2C_good hasX3) (type2C_avoids hasX3) T = true)
      (hT3 : T 3 = [])
      (hbase : type2C_baseHits T = true)
      (hx3_ok : ∀ x, x3Opt = some x → ∃ c : Fin 4, x = x3 ∧ idxHit10 T c 9 = true),
      ∃ F : MatchFamily H_large B,
        ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro hasX3 hasW w0 w1 w2 x3 hw0 hw1 hw2 hx3' hWne T hchk hT3 hbase hx3_ok
    obtain ⟨Fc, hFcA, hFchit, hFcinv⟩ := type2_mkFc B A hAi_only hasX3 hasW (mkVC w0 w1 w2 x3)
      (hmkVC_A w0 w1 w2 x3 hasX3 hw0 hw1 hw2 hx3') hWne T hchk
    simp only [type2C_baseHits, Bool.and_eq_true] at hbase
    have hm20 : isMatched Fc 2 u0 := hFchit 2 0 hbase.1.1.1.1.1
    have hm11 : isMatched Fc 1 pa0 := hFchit 1 1 hbase.1.1.1.1.2
    have hm03 : isMatched Fc 0 u1 := hFchit 0 3 hbase.1.1.1.2
    have hm24 : isMatched Fc 2 pa1 := hFchit 2 4 hbase.1.1.2
    have hm16 : isMatched Fc 1 u2 := hFchit 1 6 hbase.1.2
    have hm07 : isMatched Fc 0 pa2 := hFchit 0 7 hbase.2
    refine hfinish Fc hFcA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v ⟨h1, _⟩; obtain ⟨q, hq, _⟩ := hFcinv 3 v h1; rw [hT3] at hq; cases hq
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide) ((hpa0_eq_u h1) ▸ hm11) hm20; omega
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 0 2 (by decide) hm03 ((hpa1_eq_u h1) ▸ hm24); omega
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide) ((hpa2_eq_u h1) ▸ hm07) hm16; omega
    · intro h2; exact ⟨cov_ge_of_isMatched_one 2 hm20, fun w hw => cov_ge_of_isMatched_one 1 ((hpa0_eq w h2 hw) ▸ hm11)⟩
    · intro h2; exact ⟨cov_ge_of_isMatched_one 0 hm03, fun w hw => cov_ge_of_isMatched_one 2 ((hpa1_eq w h2 hw) ▸ hm24)⟩
    · intro h2; exact ⟨cov_ge_of_isMatched_one 1 hm16, fun w hw => cov_ge_of_isMatched_one 0 ((hpa2_eq w h2 hw) ▸ hm07)⟩
    · intro x hx; obtain ⟨c, rfl, hhit⟩ := hx3_ok x hx; exact cov_ge_of_isMatched_one c (hFchit c 9 hhit)
  cases hx3 : x3Opt with
  | none =>
    exact hfinish_base false ![false, false, false] u0 u1 u2 u0 hu0 hu1 hu2 (fun h => by cases h)
      (fun i hi => by fin_cases i <;> simp at hi)
      type2C_Tnone chk_t2c_none.1 rfl chk_t2c_none.2 (fun _ h => by rw [hx3] at h; cases h)
  | some x3 =>
    have hx3A : x3 ∈ A 3 := (hx3_spec x3 hx3).1
    by_cases h1ge2 : 2 ≤ (A 1).card
    · cases hw1 : w1Opt with
      | none =>
        have h1' : 2 ≤ (A (1 : Fin 3).castSucc).card := h1ge2
        dsimp only [w1Opt, secOpt] at hw1; rw [dif_pos h1'] at hw1; cases hw1
      | some w1 =>
        obtain ⟨hw1A, hw1ne, _⟩ := hsec_spec 1 u1 hu1 w1 hw1
        exact hfinish_base true ![false, true, false] u0 w1 u2 x3 hu0 hw1A hu2 (fun _ => hx3A)
          (fun i hi => by fin_cases i <;> simp at hi; exact hw1ne.symm)
          type2C_Tw1 chk_t2c_w1.1 rfl chk_t2c_w1.2.1 (fun x hx => by rw [hx3] at hx; injection hx with h; exact ⟨0, h.symm, chk_t2c_w1.2.2⟩)
    by_cases h2ge2 : 2 ≤ (A 2).card
    · cases hw2 : w2Opt with
      | none =>
        have h2' : 2 ≤ (A (2 : Fin 3).castSucc).card := h2ge2
        dsimp only [w2Opt, secOpt] at hw2; rw [dif_pos h2'] at hw2; cases hw2
      | some w2 =>
        obtain ⟨hw2A, hw2ne, _⟩ := hsec_spec 2 u2 hu2 w2 hw2
        exact hfinish_base true ![false, false, true] u0 u1 w2 x3 hu0 hu1 hw2A (fun _ => hx3A)
          (fun i hi => by fin_cases i <;> simp at hi; exact hw2ne.symm)
          type2C_Tw2 chk_t2c_w2.1 rfl chk_t2c_w2.2.1 (fun x hx => by rw [hx3] at hx; injection hx with h; exact ⟨1, h.symm, chk_t2c_w2.2.2⟩)
    by_cases h0ge2 : 2 ≤ (A 0).card
    · cases hw0 : w0Opt with
      | none =>
        have h0' : 2 ≤ (A (0 : Fin 3).castSucc).card := h0ge2
        dsimp only [w0Opt, secOpt] at hw0; rw [dif_pos h0'] at hw0; cases hw0
      | some w0 =>
        obtain ⟨hw0A, hw0ne, _⟩ := hsec_spec 0 u0 hu0 w0 hw0
        exact hfinish_base true ![true, false, false] w0 u1 u2 x3 hw0A hu1 hu2 (fun _ => hx3A)
          (fun i hi => by fin_cases i <;> simp at hi; exact hw0ne.symm)
          type2C_Tw0 chk_t2c_w0.1 rfl chk_t2c_w0.2.1 (fun x hx => by rw [hx3] at hx; injection hx with h; exact ⟨2, h.symm, chk_t2c_w0.2.2⟩)
    · -- Here |A 0| = |A 1| = |A 2| = 1!
      have hW0 : ∀ i : Fin 3, (![false, false, false] : Fin 3 → Bool) i = true →
          mkVC u0 u1 u2 x3 ⟨3 * i.1, by omega⟩ ≠ mkVC u0 u1 u2 x3 ⟨3 * i.1 + 2, by omega⟩ :=
        fun i hi => by fin_cases i <;> simp at hi
      by_cases hz3 : Z.card = 3
      · obtain ⟨Fc, hFcA, hFchit, hFcinv⟩ := type2_mkFc B A hAi_only true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (fun _ => hx3A)) hW0 type2C_T111_z3 chk_t2c_111_z3.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, _⟩; obtain ⟨q, hq, _⟩ := hFcinv 3 v h1; cases hq
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide)
            (hFchit 1 0 chk_t2c_111_z3.2.1) (hFchit 2 0 chk_t2c_111_z3.2.2.1); omega
        · intro _; have h1 : 1 ≤ cov Fc u1 := cov_ge_of_isMatched_one 2 (hFchit 2 3 chk_t2c_111_z3.2.2.2.1)
          have h2 : 1 ≤ cov FZ u1 := cov_ge_of_isMatched_one 3 (hFZ_z3 hz3).2; omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (hFchit 0 6 chk_t2c_111_z3.2.2.2.2.1) (hFchit 1 6 chk_t2c_111_z3.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 0 (hFchit 0 9 chk_t2c_111_z3.2.2.2.2.2.2)
      by_cases hz4 : Z.card = 4
      · obtain ⟨Fc, hFcA, hFchit, hFcinv⟩ := type2_mkFc B A hAi_only true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (fun _ => hx3A)) hW0 type2C_T111_z4 chk_t2c_111_z4.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, _⟩; obtain ⟨q, hq, _⟩ := hFcinv 3 v h1; cases hq
        · intro _; have h1 : 1 ≤ cov Fc u0 := cov_ge_of_isMatched_one 2 (hFchit 2 0 chk_t2c_111_z4.2.1)
          have h2 : 1 ≤ cov FZ u0 := cov_ge_of_isMatched_one 3 (hFZ_z4 hz4); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 0 2 (by decide)
            (hFchit 0 3 chk_t2c_111_z4.2.2.1) (hFchit 2 3 chk_t2c_111_z4.2.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (hFchit 0 6 chk_t2c_111_z4.2.2.2.2.1) (hFchit 1 6 chk_t2c_111_z4.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 1 (hFchit 1 9 chk_t2c_111_z4.2.2.2.2.2.2)
      · obtain ⟨Fc, hFcA, hFchit, hFcinv⟩ := type2_mkFc B A hAi_only true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (fun _ => hx3A)) hW0 type2C_T111_ot chk_t2c_111_ot.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, h2⟩
          obtain ⟨q, hq, hv'⟩ := hFcinv 3 v h1
          have hqeq : q = (3, 6) := by
            have h3 : type2C_T111_ot 3 = [(3, 6)] := rfl
            rw [h3, List.mem_singleton] at hq; exact hq
          subst hqeq; dsimp only [mkVC] at hv'
          rcases hv' with hv' | hv'
          · rw [hv'] at h2
            rcases hFZ_M3 u1 (hA_notZ 1 u1 hu1) h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact hA_notC 1 u1 hu1 (by simp [C, h])
            · exact hz4 h
            · exact hz3 h
          · rw [hv'] at h2
            rcases hFZ_M3 u2 (hA_notZ 2 u2 hu2) h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact hA_notC 2 u2 hu2 (by simp [C, h])
            · exact hz4 h
            · exact hz3 h
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide)
            (hFchit 1 0 chk_t2c_111_ot.2.1) (hFchit 2 0 chk_t2c_111_ot.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 2 3 (by decide)
            (hFchit 2 3 chk_t2c_111_ot.2.2.2.1) (hFchit 3 3 chk_t2c_111_ot.2.2.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (hFchit 0 6 chk_t2c_111_ot.2.2.2.2.2.1) (hFchit 1 6 chk_t2c_111_ot.2.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 0 (hFchit 0 9 chk_t2c_111_ot.2.2.2.2.2.2.2)

private def type1_blk (a : Fin 16) : Fin 5 :=
  if h : a.1 < 12 then ⟨a.1 % 4, by omega⟩ else 4

private def type1_ne (k : ℕ) (a b : Fin 16) : Bool :=
  if a.1 < 12 + k ∧ b.1 < 12 + k then
    if type1_blk a != type1_blk b then true
    else if type1_blk a == 4 then a != b
    else ((a.1 / 4 == 1) && (b.1 / 4 != 1)) || ((b.1 / 4 == 1) && (a.1 / 4 != 1))
  else false

private def type1_good (k : ℕ) (a b : Fin 16) : Bool :=
  (a.1 < 12 + k && b.1 < 12 + k) && ((type1_blk a != type1_blk b) || (type1_blk a == 4))

private def type1_avoids (k : ℕ) (c : Fin 4) (a : Fin 16) : Bool :=
  (a.1 < 12 + k) && ((type1_blk a).1 != c.1)

private def prev4 : Fin 4 → Fin 4 := ![3, 0, 1, 2]

private def type1_T3 : Fin 4 → List (Fin 16 × Fin 16) :=
  ![ [(1, 10), (5, 3), (13, 14), (12, 7)],
     [(2, 11), (4, 6), (12, 14), (13, 0)],
     [(3, 8), (7, 5), (12, 13), (14, 1)],
     [(0, 9), (12, 2), (13, 6), (14, 4)] ]

private def type1_Tcore : Fin 4 → List (Fin 16 × Fin 16) :=
  ![ [(1, 10), (5, 6)], [(2, 11), (6, 7)], [(3, 8), (7, 4)], [(0, 9), (4, 5)] ]

private def type1_Tz1 : Fin 4 → List (Fin 16 × Fin 16) :=
  ![ [(12, 3)], [(12, 0)], [(12, 1)], [(12, 2)] ]

private def type1_Tz2 : Fin 4 → List (Fin 16 × Fin 16) :=
  ![ [(12, 13)], [(12, 0), (13, 4)], [(12, 1), (13, 5)], [(12, 2), (13, 6)] ]

private def type1_Tz4 : Fin 4 → List (Fin 16 × Fin 16) :=
  ![ [(12, 13), (14, 3), (15, 7)], [(14, 15), (12, 0), (13, 4)], [(12, 14), (13, 1), (15, 5)], [(13, 15), (12, 2), (14, 6)] ]

private lemma chk_t1_T3 : checkIdxTable (type1_ne 3) (type1_good 3) (type1_avoids 3) type1_T3 = true := by decide
private lemma chk_t1_Tcore : checkIdxTable (type1_ne 0) (type1_good 0) (type1_avoids 0) type1_Tcore = true := by decide
private lemma chk_t1_Tz1 : checkIdxTable (type1_ne 1) (type1_good 1) (type1_avoids 1) type1_Tz1 = true := by decide
private lemma chk_t1_Tz2 : checkIdxTable (type1_ne 2) (type1_good 2) (type1_avoids 2) type1_Tz2 = true := by decide
private lemma chk_t1_Tz4 : checkIdxTable (type1_ne 4) (type1_good 4) (type1_avoids 4) type1_Tz4 = true := by decide

private def type1_covZ (k : ℕ) (T : Fin 4 → List (Fin 16 × Fin 16)) : Bool :=
  (List.finRange 4).all (fun r => !(r.1 < k) ||
    (List.finRange 4).all (fun c => (T c).any (fun q => q.1.1 == 12 + r.1 || q.2.1 == 12 + r.1)))

private def type1_hitZ (k : ℕ) (T : Fin 4 → List (Fin 16 × Fin 16)) : Bool :=
  (List.finRange 4).all (fun c => (T c).all (fun q => (12 ≤ q.1.1 && q.1.1 < 12 + k) || (12 ≤ q.2.1 && q.2.1 < 12 + k)))

private def type1_outZ (k : ℕ) (T : Fin 4 → List (Fin 16 × Fin 16)) : Bool :=
  (List.finRange 4).all (fun c => (T c).all (fun q =>
    ((12 ≤ q.1.1 && q.1.1 < 12 + k) || (q.1.1 < 12 && q.1.1 % 4 == (prev4 c).1)) &&
    ((12 ≤ q.2.1 && q.2.1 < 12 + k) || (q.2.1 < 12 && q.2.1 % 4 == (prev4 c).1))))

private lemma chk_t1_z1_aux : type1_covZ 1 type1_Tz1 = true ∧ type1_hitZ 1 type1_Tz1 = true ∧ type1_outZ 1 type1_Tz1 = true := by decide
private lemma chk_t1_z2_aux : type1_covZ 2 type1_Tz2 = true ∧ type1_hitZ 2 type1_Tz2 = true ∧ type1_outZ 2 type1_Tz2 = true := by decide
private lemma chk_t1_z4_aux : type1_covZ 4 type1_Tz4 = true ∧ type1_hitZ 4 type1_Tz4 = true ∧ type1_outZ 4 type1_Tz4 = true := by decide

private def idxHit (T : Fin 4 → List (Fin 16 × Fin 16)) (c : Fin 4) (a : Fin 16) : Bool :=
  (T c).any (fun p => (p.1 == a) || (p.2 == a))

private lemma chk_t1_T3_hits :
    (List.finRange 4).all (fun c => idxHit type1_T3 c 12 && idxHit type1_T3 c 13 && idxHit type1_T3 c 14) = true ∧
    (idxHit type1_T3 1 0 && idxHit type1_T3 3 0 && idxHit type1_T3 1 4 && idxHit type1_T3 3 4 &&
     idxHit type1_T3 0 1 && idxHit type1_T3 2 1 && idxHit type1_T3 0 5 && idxHit type1_T3 2 5 &&
     idxHit type1_T3 1 2 && idxHit type1_T3 3 2 && idxHit type1_T3 1 6 && idxHit type1_T3 3 6 &&
     idxHit type1_T3 0 3 && idxHit type1_T3 2 3 && idxHit type1_T3 0 7 && idxHit type1_T3 2 7 &&
     idxHit type1_T3 2 8 && idxHit type1_T3 3 9 && idxHit type1_T3 0 10 && idxHit type1_T3 1 11) = true := by decide

private lemma chk_t1_Tcore_hits :
    (List.finRange 4).all (fun c => (type1_Tcore c).all (fun q => q.1.1 < 12 && q.2.1 < 12 &&
      (q.1.1 % 4 != (prev4 c).1) && (q.2.1 % 4 != (prev4 c).1))) = true ∧
    (idxHit type1_Tcore 2 8 && idxHit type1_Tcore 3 0 && idxHit type1_Tcore 2 4 && idxHit type1_Tcore 3 4 &&
     idxHit type1_Tcore 3 9 && idxHit type1_Tcore 0 1 && idxHit type1_Tcore 3 5 && idxHit type1_Tcore 0 5 &&
     idxHit type1_Tcore 0 10 && idxHit type1_Tcore 1 2 && idxHit type1_Tcore 0 6 && idxHit type1_Tcore 1 6 &&
     idxHit type1_Tcore 1 11 && idxHit type1_Tcore 2 3 && idxHit type1_Tcore 1 7 && idxHit type1_Tcore 2 7) = true := by decide

/-- **Type I (`K_4` 4-Star at `v0`, `m = 4`)**. -/
lemma solve_K4_type1 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hBinj : Function.Injective B)
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (v0 : Fin n) (hv0 : ∀ i : Fin 4, v0 ∈ B i) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  let H_large := (univ : Finset (Fin 4)).image B
  let A : Fin 4 → Finset (Fin n) := fun i => (B i).erase v0
  have hAi_card : ∀ i, (A i).card + 1 = (B i).card := fun i => card_erase_add_one (hv0 i)
  have hAi_ge2 : ∀ i, 2 ≤ (A i).card := fun i => by have := hB3 i; have := hAi_card i; omega
  have hAi_only : ∀ i : Fin 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Fin 4, j ≠ i → x ∉ B j := by
    intro i x hx
    obtain ⟨hxv0, hxBi⟩ := mem_erase.mp hx
    refine ⟨hxBi, fun j hji hxBj => hxv0 ?_⟩
    exact card_le_one.mp (hBlin i j hji.symm) x (mem_inter.mpr ⟨hxBi, hxBj⟩) v0 (mem_inter.mpr ⟨hv0 i, hv0 j⟩)
  have hA_disj : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, u ≠ w := by
    intro i j hij u hu w hw heq; subst heq
    exact (hAi_only i u hu).2 j hij.symm (hAi_only j u hw).1
  have hnot_in_H_A : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, ∀ X ∈ H_large, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i j hij u hu w hw X hX ⟨huX, hwX⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hX
    by_cases hki : k = i
    · subst hki; exact (hAi_only j w hw).2 k hij hwX
    · exact (hAi_only i u hu).2 k hki huX
  -- Pick u i, w i ∈ A i with u i ≠ w i, and optional 3rd element tOpt i when |A i| = 3
  have hex2 : ∀ i : Fin 4, ∃ a b : Fin n, a ∈ A i ∧ b ∈ A i ∧ a ≠ b :=
    fun i => exists_two_of_card_ge_two (hAi_ge2 i)
  let u : Fin 4 → Fin n := fun i => (hex2 i).choose
  let w : Fin 4 → Fin n := fun i => (hex2 i).choose_spec.choose
  have huA : ∀ i, u i ∈ A i := fun i => (hex2 i).choose_spec.choose_spec.1
  have hwA : ∀ i, w i ∈ A i := fun i => (hex2 i).choose_spec.choose_spec.2.1
  have huw : ∀ i, u i ≠ w i := fun i => (hex2 i).choose_spec.choose_spec.2.2
  let tOpt (i : Fin 4) : Option (Fin n) :=
    if h : (A i).card = 3 then
      some (card_pos.mp (by
        have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Finset (Fin n)).card = (A i).card :=
          Finset.card_sdiff_add_card_eq_card (insert_subset (huA i) (singleton_subset_iff.mpr (hwA i)))
        rw [card_pair (huw i)] at h1; omega : 0 < (A i \ {u i, w i}).card)).choose
    else none
  have htOpt_spec : ∀ i t, tOpt i = some t → t ∈ A i ∧ t ≠ u i ∧ t ≠ w i ∧ (A i).card = 3 := by
    intro i t ht; dsimp only [tOpt] at ht
    split_ifs at ht with h
    injection ht with heq; subst heq
    have hmem := (card_pos.mp (by
      have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Finset (Fin n)).card = (A i).card :=
        Finset.card_sdiff_add_card_eq_card (insert_subset (huA i) (singleton_subset_iff.mpr (hwA i)))
      rw [card_pair (huw i)] at h1; omega : 0 < (A i \ {u i, w i}).card)).choose_spec
    obtain ⟨htA, htnot⟩ := mem_sdiff.mp hmem
    simp only [mem_insert, mem_singleton, not_or] at htnot
    exact ⟨htA, htnot.1, htnot.2, h⟩
  have htOpt_uniq : ∀ i x, (A i).card = 3 → x ∈ A i → x ≠ u i → x ≠ w i → tOpt i = some x := by
    intro i x h3 hx hxu hxw; dsimp only [tOpt]; rw [dif_pos h3]; congr 1
    have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Finset (Fin n)).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (insert_subset (huA i) (singleton_subset_iff.mpr (hwA i)))
    rw [card_pair (huw i)] at h1
    exact card_le_one.mp (by omega) _ (card_pos.mp (by omega)).choose_spec _ (mem_sdiff.mpr ⟨hx, by simp [hxu, hxw]⟩)
  let p : Fin 4 → Fin n := fun i => (tOpt i).getD (u i)
  have hpA : ∀ i, p i ∈ A i := fun i => by
    dsimp only [p]; cases h : tOpt i with
    | none => exact huA i
    | some t => exact (htOpt_spec i t h).1
  have hp_ne_w : ∀ i, p i ≠ w i := fun i => by
    dsimp only [p]; cases h : tOpt i with
    | none => exact huw i
    | some t => exact (htOpt_spec i t h).2.2.1
  have hp_eq_u : ∀ i, (A i).card = 2 → p i = u i := fun i h2 => by
    dsimp only [p, tOpt]; rw [dif_neg (by omega)]; rfl
  have hp_eq_t : ∀ i t, tOpt i = some t → p i = t := fun i t ht => by simp [p, ht]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hnot_in_H_Z : ∀ z ∈ Z, ∀ x : Fin n, ∀ X ∈ H_large, ¬ (z ∈ X ∧ x ∈ X) := by
    intro z hz x X hX ⟨hzX, _⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact hZ_notB z hz i hzX
  have hA_notZ : ∀ i : Fin 4, ∀ x ∈ A i, x ∉ Z := fun i x hx hZ => hZ_notB x hZ i (hAi_only i x hx).1
  -- Coverage sufficiency for Type I!
  have hcov_suff : ∀ F : MatchFamily H_large B,
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched F c v) →
      (∀ i : Fin 4, (A i).card = 2 → 2 ≤ cov F (u i) ∧ 2 ≤ cov F (w i)) →
      (∀ i : Fin 4, (A i).card = 3 → 1 ≤ cov F (u i) ∧ 1 ≤ cov F (w i) ∧ 1 ≤ cov F (p i)) →
      ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro F hZ' hc2 hc3 v
    rw [sum_deg_four B hBinj v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZ' v hvZ); omega
    · by_cases hvv0 : v = v0
      · subst hvv0
        have hsum := Finset.sum_le_sum_of_subset (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
          (subset_univ ({0, 1} : Finset (Fin 4)))
        rw [Finset.sum_pair (by decide), if_pos (hv0 0), if_pos (hv0 1)] at hsum
        have := hB3 0; have := hB3 1; omega
      · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by by_contra h; exact hvZ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        have hex : ∃ i : Fin 4, v ∈ A i := by
          simp only [mem_union] at hvU
          rcases hvU with ((h | h) | h) | h
          · exact ⟨0, mem_erase.mpr ⟨hvv0, h⟩⟩
          · exact ⟨1, mem_erase.mpr ⟨hvv0, h⟩⟩
          · exact ⟨2, mem_erase.mpr ⟨hvv0, h⟩⟩
          · exact ⟨3, mem_erase.mpr ⟨hvv0, h⟩⟩
        obtain ⟨i, hvA⟩ := hex
        have hs : (B i).card - 1 ≤ ∑ k : Fin 4, if v ∈ B k then (B k).card - 1 else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          rwa [if_pos (hAi_only i v hvA).1] at this
        have hBi := hAi_card i
        have hge2 := hAi_ge2 i
        by_cases h2 : (A i).card = 2
        · have heq : A i = {u i, w i} := by
            apply Eq.symm; apply eq_of_subset_of_card_le
            · exact insert_subset (huA i) (singleton_subset_iff.mpr (hwA i))
            · rw [card_pair (huw i), h2]
          rw [heq] at hvA; simp only [mem_insert, mem_singleton] at hvA
          rcases hvA with rfl | rfl
          · have := (hc2 i h2).1; omega
          · have := (hc2 i h2).2; omega
        · by_cases h3 : (A i).card = 3
          · by_cases hvu : v = u i
            · subst hvu; have := (hc3 i h3).1; omega
            · by_cases hvw : v = w i
              · subst hvw; have := (hc3 i h3).2.1; omega
              · have ht := htOpt_uniq i v h3 hvA hvu hvw
                have hpv : p i = v := hp_eq_t i v ht
                have := (hc3 i h3).2.2; rw [hpv] at this; omega
          · omega
  -- Indexed table builder on 16 vertices: u 0..3 (0..3), w 0..3 (4..7), p 0..3 (8..11), zs 0..3 (12..15)
  let mkV (zs : Fin 4 → Fin n) : Fin 16 → Fin n :=
    ![u 0, u 1, u 2, u 3, w 0, w 1, w 2, w 3, p 0, p 1, p 2, p 3, zs 0, zs 1, zs 2, zs 3]
  have hmkV_A : ∀ zs (a : Fin 16) (h : a.1 < 12), mkV zs a ∈ A ⟨a.1 % 4, by omega⟩ := by
    intro zs a h; fin_cases a <;> dsimp [mkV] at h ⊢ <;> first | exact huA _ | exact hwA _ | exact hpA _ | omega
  have hmkV_Z : ∀ zs (k : ℕ) (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z) (a : Fin 16),
      12 ≤ a.1 → a.1 < 12 + k → mkV zs a ∈ Z := by
    intro zs k hzZ a h1 h2
    fin_cases a <;> dsimp [mkV] at h1 h2 ⊢ <;> first
      | omega | exact hzZ 0 (by omega) | exact hzZ 1 (by omega) | exact hzZ 2 (by omega) | exact hzZ 3 (by omega)
  have hmkNe : ∀ zs k (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z)
      (hzne : ∀ r s : Fin 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s),
      ∀ a b : Fin 16, type1_ne k a b = true → mkV zs a ≠ mkV zs b := by
    intro zs k hzZ hzne a b hne
    dsimp only [type1_ne] at hne
    split_ifs at hne with hab hblk h4
    · have hne_blk : type1_blk a ≠ type1_blk b := by simpa using hblk
      by_cases ha : a.1 < 12 <;> by_cases hb : b.1 < 12
      · have h1 := hmkV_A zs a ha; have h2 := hmkV_A zs b hb
        have hbi : (⟨a.1 % 4, by omega⟩ : Fin 4) ≠ ⟨b.1 % 4, by omega⟩ := fun h =>
          hne_blk (by dsimp only [type1_blk]; rw [dif_pos ha, dif_pos hb]; exact Fin.ext (by simpa [Fin.ext_iff] using h))
        exact hA_disj _ _ hbi _ h1 _ h2
      · exact ne_of_notMem_mem Z (hA_notZ _ _ (hmkV_A zs a ha)) (hmkV_Z zs k hzZ b (by omega) hab.2)
      · exact ne_of_mem_notMem Z (hmkV_Z zs k hzZ a (by omega) hab.1) (hA_notZ _ _ (hmkV_A zs b hb))
      · exfalso; apply hne_blk; dsimp only [type1_blk]; rw [dif_neg ha, dif_neg hb]
    · have ha12 : 12 ≤ a.1 := by
        by_contra hlt; push_neg at hlt; dsimp only [type1_blk] at h4; rw [dif_pos hlt] at h4
        have : a.1 % 4 = 4 := by simpa [Fin.ext_iff] using h4
        omega
      have hb12 : 12 ≤ b.1 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        rw [hbeq] at h4
        by_contra hlt; push_neg at hlt; dsimp only [type1_blk] at h4; rw [dif_pos hlt] at h4
        have : b.1 % 4 = 4 := by simpa [Fin.ext_iff] using h4
        omega
      have habne : a ≠ b := by simpa using hne
      have hmkz : ∀ x : Fin 16, 12 ≤ x.1 → mkV zs x = zs ⟨x.1 - 12, by omega⟩ := by
        intro x hx; fin_cases x <;> dsimp [mkV] at hx ⊢ <;> first | omega | rfl
      rw [hmkz a ha12, hmkz b hb12]
      exact hzne ⟨a.1 - 12, by omega⟩ ⟨b.1 - 12, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (fun h => habne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · have ha12 : a.1 < 12 := by
        by_contra hge; dsimp only [type1_blk] at h4; rw [dif_neg hge] at h4; simp at h4
      have hb12 : b.1 < 12 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        rw [hbeq] at h4
        by_contra hge; dsimp only [type1_blk] at h4; rw [dif_neg hge] at h4; simp at h4
      have hmod : a.1 % 4 = b.1 % 4 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        dsimp only [type1_blk] at hbeq; rw [dif_pos ha12, dif_pos hb12] at hbeq
        simpa [Fin.ext_iff] using hbeq
      have hdiv : (a.1 / 4 = 1 ∧ b.1 / 4 ≠ 1) ∨ (b.1 / 4 = 1 ∧ a.1 / 4 ≠ 1) := by simpa using hne
      have hmk_div : ∀ x : Fin 16, x.1 < 12 →
          (x.1 / 4 = 0 → mkV zs x = u ⟨x.1 % 4, by omega⟩) ∧
          (x.1 / 4 = 1 → mkV zs x = w ⟨x.1 % 4, by omega⟩) ∧
          (x.1 / 4 = 2 → mkV zs x = p ⟨x.1 % 4, by omega⟩) := by
        intro x hx; fin_cases x <;> dsimp [mkV] at hx ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;> intro hd <;> first | rfl | omega
      have hma := hmk_div a ha12; have hmb := hmk_div b hb12
      have hfeq : (⟨a.1 % 4, by omega⟩ : Fin 4) = ⟨b.1 % 4, by omega⟩ := Fin.ext hmod
      rcases hdiv with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
      · rw [hma.2.1 ha1]
        have : b.1 / 4 = 0 ∨ b.1 / 4 = 2 := by omega
        rcases this with hb0 | hb2
        · rw [hmb.1 hb0, ← hfeq]; exact (huw _).symm
        · rw [hmb.2.2 hb2, ← hfeq]; exact (hp_ne_w _).symm
      · rw [hmb.2.1 hb1]
        have : a.1 / 4 = 0 ∨ a.1 / 4 = 2 := by omega
        rcases this with ha0 | ha2
        · rw [hma.1 ha0, hfeq]; exact huw _
        · rw [hma.2.2 ha2, hfeq]; exact hp_ne_w _
  have hmkGood : ∀ zs k (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z),
      ∀ a b : Fin 16, type1_good k a b = true → ∀ X ∈ H_large, ¬ (mkV zs a ∈ X ∧ mkV zs b ∈ X) := by
    intro zs k hzZ a b hg X hX
    simp only [type1_good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hg
    by_cases ha : a.1 < 12
    · by_cases hb : b.1 < 12
      · have hne_blk : type1_blk a ≠ type1_blk b := by
          rcases hg.2 with h | h
          · exact h
          · dsimp only [type1_blk] at h; rw [dif_pos ha] at h; have := congrArg Fin.val h; dsimp at this; omega
        have hbi : (⟨a.1 % 4, by omega⟩ : Fin 4) ≠ ⟨b.1 % 4, by omega⟩ := fun h =>
          hne_blk (by dsimp only [type1_blk]; rw [dif_pos ha, dif_pos hb]; exact Fin.ext (by simpa [Fin.ext_iff] using h))
        exact hnot_in_H_A _ _ hbi _ (hmkV_A zs a ha) _ (hmkV_A zs b hb) X hX
      · intro ⟨h1, h2⟩; exact hnot_in_H_Z _ (hmkV_Z zs k hzZ b (by omega) hg.1.2) _ X hX ⟨h2, h1⟩
    · exact hnot_in_H_Z _ (hmkV_Z zs k hzZ a (by omega) hg.1.1) _ X hX
  have hmkAv : ∀ zs k (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z),
      ∀ c : Fin 4, ∀ a : Fin 16, type1_avoids k c a = true → mkV zs a ∉ B c := by
    intro zs k hzZ c a hav
    simp only [type1_avoids, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hav
    by_cases ha : a.1 < 12
    · have hne : c ≠ ⟨a.1 % 4, by omega⟩ := by
        dsimp only [type1_blk] at hav; rw [dif_pos ha] at hav
        intro h; exact hav.2 (congrArg Fin.val h).symm
      exact (hAi_only _ _ (hmkV_A zs a ha)).2 c hne
    · exact hZ_notB _ (hmkV_Z zs k hzZ a (by omega) hav.1) c
  -- Special case z = 3 (direct 16-edge mfOfIdx!)
  by_cases hz3 : Z.card = 3
  · obtain ⟨z0, z1, z2, hz01, hz02, hz12, hZeq⟩ := exists_three_of_card_eq_three hz3
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    let zs : Fin 4 → Fin n := ![z0, z1, z2, v0]
    have hzsZ : ∀ r : Fin 4, r.1 < 3 → zs r ∈ Z := by intro r hr; fin_cases r <;> dsimp [zs] at hr ⊢ <;> first | omega | assumption
    have hzsne : ∀ r s : Fin 4, r.1 < 3 → s.1 < 3 → r ≠ s → zs r ≠ zs s := by
      intro r s hr hs hrs; fin_cases r <;> fin_cases s <;> dsimp [zs] at hr hs ⊢ <;> first
        | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz12 | exact hz12.symm
    let F := mfOfIdx H_large B (mkV zs) (type1_ne 3) (hmkNe zs 3 hzsZ hzsne)
      (type1_good 3) (hmkGood zs 3 hzsZ) (type1_avoids 3) (hmkAv zs 3 hzsZ) type1_T3 chk_t1_T3
    have hT3_z := chk_t1_T3_hits.1
    have hT3_a := chk_t1_T3_hits.2
    simp only [Bool.and_eq_true] at hT3_a
    have hT3_m : ∀ c a, idxHit type1_T3 c a = true → isMatched F c (mkV zs a) :=
      fun c a h => isMatched_mfOfIdx_of_any c a h
    refine ⟨F, hcov_suff F ?_ ?_ ?_⟩
    · intro v hv c; rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv
      have hc := List.all_eq_true.mp hT3_z c (List.mem_finRange c)
      simp only [Bool.and_eq_true] at hc
      rcases hv with rfl | rfl | rfl
      · exact hT3_m c 12 hc.1.1
      · exact hT3_m c 13 hc.1.2
      · exact hT3_m c 14 hc.2
    · intro i _; fin_cases i
      · exact ⟨cov_ge_of_isMatched_two 1 3 (by decide) (hT3_m 1 0 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (hT3_m 3 0 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_two 1 3 (by decide) (hT3_m 1 4 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (hT3_m 3 4 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_two 0 2 (by decide) (hT3_m 0 1 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (hT3_m 2 1 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_two 0 2 (by decide) (hT3_m 0 5 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (hT3_m 2 5 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_two 1 3 (by decide) (hT3_m 1 2 hT3_a.1.1.1.1.1.1.1.1.1.1.1.2) (hT3_m 3 2 hT3_a.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_two 1 3 (by decide) (hT3_m 1 6 hT3_a.1.1.1.1.1.1.1.1.1.2) (hT3_m 3 6 hT3_a.1.1.1.1.1.1.1.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_two 0 2 (by decide) (hT3_m 0 3 hT3_a.1.1.1.1.1.1.1.2) (hT3_m 2 3 hT3_a.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_two 0 2 (by decide) (hT3_m 0 7 hT3_a.1.1.1.1.1.2) (hT3_m 2 7 hT3_a.1.1.1.1.2)⟩
    · intro i _; fin_cases i
      · exact ⟨cov_ge_of_isMatched_one 3 (hT3_m 3 0 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 1 (hT3_m 1 4 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 2 (hT3_m 2 8 hT3_a.1.1.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_one 0 (hT3_m 0 1 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 0 (hT3_m 0 5 hT3_a.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 3 (hT3_m 3 9 hT3_a.1.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_one 1 (hT3_m 1 2 hT3_a.1.1.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 1 (hT3_m 1 6 hT3_a.1.1.1.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 0 (hT3_m 0 10 hT3_a.1.2)⟩
      · exact ⟨cov_ge_of_isMatched_one 2 (hT3_m 2 3 hT3_a.1.1.1.1.1.1.2),
               cov_ge_of_isMatched_one 2 (hT3_m 2 7 hT3_a.1.1.1.1.2),
               cov_ge_of_isMatched_one 1 (hT3_m 1 11 hT3_a.2)⟩
  -- For all z ≠ 3: build 8-edge Fcore leaving A 3 free in M0, A 0 free in M1, A 1 free in M2, A 2 free in M3!
  let zs0 : Fin 4 → Fin n := fun _ => v0
  let Fcore := mfOfIdx H_large B (mkV zs0) (type1_ne 0) (hmkNe zs0 0 (by omega) (by omega))
    (type1_good 0) (hmkGood zs0 0 (by omega)) (type1_avoids 0) (hmkAv zs0 0 (by omega)) type1_Tcore chk_t1_Tcore
  have hTc_a := chk_t1_Tcore_hits.2
  simp only [Bool.and_eq_true] at hTc_a
  have hTc_m : ∀ c a, idxHit type1_Tcore c a = true → isMatched Fcore c (mkV zs0 a) :=
    fun c a h => isMatched_mfOfIdx_of_any c a h
  have hcore_notZ : ∀ c, ∀ e ∈ Fcore.M c, ∀ v ∈ e, v ∉ Z := by
    intro c e he v hv
    have hm : isMatched Fcore c v := ⟨e, he, hv⟩
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨q, hq, hv'⟩ := hm
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp chk_t1_Tcore_hits.1 c (List.mem_finRange c)) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
    rcases hv' with rfl | rfl
    · exact hA_notZ _ _ (hmkV_A zs0 q.1 h1.1.1.1)
    · exact hA_notZ _ _ (hmkV_A zs0 q.2 h1.1.1.2)
  have hcore_free : ∀ c : Fin 4, ∀ v ∈ A (prev4 c), ¬ isMatched Fcore c v := by
    intro c v hv hm
    rw [isMatched_mfOfIdx_iff] at hm
    obtain ⟨q, hq, hv'⟩ := hm
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp chk_t1_Tcore_hits.1 c (List.mem_finRange c)) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
    rcases hv' with rfl | rfl
    · exact hA_disj _ _ (fun h => h1.1.2 (congrArg Fin.val h).symm) _ hv _ (hmkV_A zs0 q.1 h1.1.1.1) rfl
    · exact hA_disj _ _ (fun h => h1.2 (congrArg Fin.val h).symm) _ hv _ (hmkV_A zs0 q.2 h1.1.1.2) rfl
  have hcore_c2 : ∀ i : Fin 4, (A i).card = 2 → 2 ≤ cov Fcore (u i) ∧ 2 ≤ cov Fcore (w i) := by
    intro i hi2; fin_cases i
    · exact ⟨cov_ge_of_isMatched_two 2 3 (by decide) (hp_eq_u 0 hi2 ▸ hTc_m 2 8 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (hTc_m 3 0 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_two 2 3 (by decide) (hTc_m 2 4 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (hTc_m 3 4 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.2)⟩
    · exact ⟨cov_ge_of_isMatched_two 3 0 (by decide) (hp_eq_u 1 hi2 ▸ hTc_m 3 9 hTc_a.1.1.1.1.1.1.1.1.1.1.1.2) (hTc_m 0 1 hTc_a.1.1.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_two 3 0 (by decide) (hTc_m 3 5 hTc_a.1.1.1.1.1.1.1.1.1.2) (hTc_m 0 5 hTc_a.1.1.1.1.1.1.1.1.2)⟩
    · exact ⟨cov_ge_of_isMatched_two 0 1 (by decide) (hp_eq_u 2 hi2 ▸ hTc_m 0 10 hTc_a.1.1.1.1.1.1.1.2) (hTc_m 1 2 hTc_a.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_two 0 1 (by decide) (hTc_m 0 6 hTc_a.1.1.1.1.1.2) (hTc_m 1 6 hTc_a.1.1.1.1.2)⟩
    · exact ⟨cov_ge_of_isMatched_two 1 2 (by decide) (hp_eq_u 3 hi2 ▸ hTc_m 1 11 hTc_a.1.1.1.2) (hTc_m 2 3 hTc_a.1.1.2),
             cov_ge_of_isMatched_two 1 2 (by decide) (hTc_m 1 7 hTc_a.1.2) (hTc_m 2 7 hTc_a.2)⟩
  have hcore_c3 : ∀ i : Fin 4, (A i).card = 3 → 1 ≤ cov Fcore (u i) ∧ 1 ≤ cov Fcore (w i) ∧ 1 ≤ cov Fcore (p i) := by
    intro i _; fin_cases i
    · exact ⟨cov_ge_of_isMatched_one 3 (hTc_m 3 0 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_one 3 (hTc_m 3 4 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_one 2 (hTc_m 2 8 hTc_a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1)⟩
    · exact ⟨cov_ge_of_isMatched_one 0 (hTc_m 0 1 hTc_a.1.1.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_one 0 (hTc_m 0 5 hTc_a.1.1.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_one 3 (hTc_m 3 9 hTc_a.1.1.1.1.1.1.1.1.1.1.1.2)⟩
    · exact ⟨cov_ge_of_isMatched_one 1 (hTc_m 1 2 hTc_a.1.1.1.1.1.1.2),
             cov_ge_of_isMatched_one 1 (hTc_m 1 6 hTc_a.1.1.1.1.2),
             cov_ge_of_isMatched_one 0 (hTc_m 0 10 hTc_a.1.1.1.1.1.1.1.2)⟩
    · exact ⟨cov_ge_of_isMatched_one 2 (hTc_m 2 3 hTc_a.1.1.2),
             cov_ge_of_isMatched_one 2 (hTc_m 2 7 hTc_a.2),
             cov_ge_of_isMatched_one 1 (hTc_m 1 11 hTc_a.1.1.1.2)⟩
  have hcombine : ∀ (FZ : MatchFamily H_large B),
      (∀ v ∈ Z, ∀ c : Fin 4, isMatched FZ c v) →
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) →
      (∀ c v, v ∉ Z → isMatched FZ c v → v ∈ A (prev4 c)) →
      ∃ F : MatchFamily H_large B,
        ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro FZ hZ' hhit hout
    have hvdisj : ∀ c v, ¬ (isMatched Fcore c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      exact hcore_free c v (hout c v (hcore_notZ c _ h1.choose_spec.1 v h1.choose_spec.2) h2) h1
    have hedisj : ∀ c₁ c₂, Disjoint (Fcore.M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [disjoint_left]; intro e h1 h2
      obtain ⟨x, hx, hxZ⟩ := hhit c₂ e h2
      exact hcore_notZ c₁ e h1 x hx hxZ
    refine ⟨unionMF Fcore FZ hvdisj hedisj, hcov_suff _ ?_ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hZ' v hv c)
    · intro i h2; rw [cov_unionMF, cov_unionMF]; have := hcore_c2 i h2; omega
    · intro i h3; rw [cov_unionMF, cov_unionMF, cov_unionMF]; have := hcore_c3 i h3; omega
  have hcombine_idx : ∀ (k : ℕ) (zs : Fin 4 → Fin n)
      (hzZ : ∀ r : Fin 4, r.1 < k → zs r ∈ Z)
      (hzne : ∀ r s : Fin 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
      (hZsub : ∀ v ∈ Z, ∃ r : Fin 4, r.1 < k ∧ v = zs r)
      (T : Fin 4 → List (Fin 16 × Fin 16))
      (hchk : checkIdxTable (type1_ne k) (type1_good k) (type1_avoids k) T = true)
      (hcovZ : type1_covZ k T = true)
      (hhitB : type1_hitZ k T = true)
      (houtB : type1_outZ k T = true),
      ∃ F : MatchFamily H_large B,
        ∀ v : Fin n, 4 ≤ (∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1)) + cov F v := by
    intro k zs hzZ hzne hZsub T hchk hcovZ hhitB houtB
    let FZ := mfOfIdx H_large B (mkV zs) (type1_ne k) (hmkNe zs k hzZ hzne)
      (type1_good k) (hmkGood zs k hzZ) (type1_avoids k) (hmkAv zs k hzZ) T hchk
    refine hcombine FZ ?_ ?_ ?_
    · intro v hv c
      obtain ⟨r, hr, rfl⟩ := hZsub v hv
      have h1 := List.all_eq_true.mp hcovZ r (List.mem_finRange r)
      simp only [hr, decide_true, Bool.not_true, Bool.false_or] at h1
      have h2 := List.all_eq_true.mp h1 c (List.mem_finRange c)
      obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp h2
      rw [isMatched_mfOfIdx_iff]
      refine ⟨q, hq, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hqr
      have hz_eq : ∀ a : Fin 16, a.1 = 12 + r.1 → zs r = mkV zs a := by
        intro a ha; fin_cases r <;> fin_cases a <;> dsimp [mkV] at ha ⊢ <;> first | omega | rfl
      rcases hqr with hq1 | hq2
      · exact Or.inl (hz_eq q.1 hq1)
      · exact Or.inr (hz_eq q.2 hq2)
    · exact mfOfIdx_hit_subset Z (fun a => 12 ≤ a.1 && a.1 < 12 + k)
        (fun a ha => by simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact hmkV_Z zs k hzZ a ha.1 ha.2) hhitB
    · intro c v hvZ hm
      rw [isMatched_mfOfIdx_iff] at hm
      obtain ⟨q, hq, hv'⟩ := hm
      dsimp only [type1_outZ] at houtB
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp houtB c (List.mem_finRange c)) q hq
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have hconv : ∀ (a : Fin 16), a.1 < 12 → a.1 % 4 = (prev4 c).1 → mkV zs a ∈ A (prev4 c) := by
        intro a ha hmod
        have hmem := hmkV_A zs a ha
        have heq : (⟨a.1 % 4, by omega⟩ : Fin 4) = prev4 c := Fin.ext hmod
        rwa [heq] at hmem
      rcases hv' with rfl | rfl
      · rcases h1.1 with ⟨h12, hk⟩ | ⟨h12, hmod⟩
        · exact (hvZ (hmkV_Z zs k hzZ q.1 h12 hk)).elim
        · exact hconv q.1 h12 (by simpa using hmod)
      · rcases h1.2 with ⟨h12, hk⟩ | ⟨h12, hmod⟩
        · exact (hvZ (hmkV_Z zs k hzZ q.2 h12 hk)).elim
        · exact hconv q.2 h12 (by simpa using hmod)
  by_cases hz0 : Z.card = 0
  · refine hcombine (emptyMF H_large B) ?_ (by simp [emptyMF]) (fun _ _ _ h => (isMatched_emptyMF _ _ h).elim)
    intro v hv; have := card_pos.mpr ⟨v, hv⟩; omega
  by_cases hz1 : Z.card = 1
  · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    exact hcombine_idx 1 ![z0, v0, v0, v0]
      (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z)
      (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hr hs <;> first | omega | exact (hrs rfl).elim)
      (fun v hv => by rw [hZeq, mem_singleton] at hv; exact ⟨0, by omega, hv⟩)
      type1_Tz1 chk_t1_Tz1 chk_t1_z1_aux.1 chk_t1_z1_aux.2.1 chk_t1_z1_aux.2.2
  by_cases hz2 : Z.card = 2
  · obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    exact hcombine_idx 2 ![z0, z1, v0, v0]
      (fun r hr => by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr ⊢ <;> first | omega | exact hz0Z | exact hz1Z)
      (fun r s hr hs hrs => by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm)
      (fun v hv => by rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
      type1_Tz2 chk_t1_Tz2 chk_t1_z2_aux.1 chk_t1_z2_aux.2.1 chk_t1_z2_aux.2.2
  by_cases hz4 : Z.card = 4
  · obtain ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, hZeq⟩ := exists_four_of_card_eq_four hz4
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    have hz3Z : z3 ∈ Z := by rw [hZeq]; simp
    exact hcombine_idx 4 ![z0, z1, z2, z3]
      (fun r _ => by fin_cases r; exact hz0Z; exact hz1Z; exact hz2Z; exact hz3Z)
      (fun r s _ _ hrs => by fin_cases r <;> fin_cases s <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> first
        | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
        | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
      (fun v hv => by
        rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩)
      type1_Tz4 chk_t1_Tz4 chk_t1_z4_aux.1 chk_t1_z4_aux.2.1 chk_t1_z4_aux.2.2
  · have hbig : (Z.card % 2 = 1 ∧ 4 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 5 ≤ Z.card) := by omega
    let wZ : Fin 4 → Fin n := ![u 3, u 0, u 1, u 2]
    obtain ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily H_large B Z
      (fun X hX => by obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact disjoint_left.mpr fun v hv => hZ_notB v hv i)
      (fun c => disjoint_left.mpr fun v hv => hZ_notB v hv c)
      wZ
      (fun c => by fin_cases c <;> dsimp [wZ] <;> exact hA_notZ _ _ (huA _))
      (fun c => by fin_cases c <;> dsimp [wZ] <;> exact (hAi_only _ _ (huA _)).2 _ (by decide))
      hbig
    refine hcombine FZ hFZ_cov hFZ_hitZ ?_
    intro c v hvZ hm
    obtain ⟨_, rfl⟩ := hFZ_out c v hvZ hm
    fin_cases c <;> exact huA _

/-- Unified `K_4` theorem: whenever all 4 large blocks pairwise intersect, an `m = 4` matching
family covers all vertex demands. -/
lemma solve_K4 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hBinj : Function.Injective B)
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hK4 : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) B,
      ∀ v : Fin n, 4 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  by_cases h4star : ∃ v0 : Fin n, ∀ i : Fin 4, v0 ∈ B i
  · obtain ⟨v0, hv0⟩ := h4star
    exact solve_K4_type1 B hBinj hB3 hBlin v0 hv0
  · by_cases h3star : ∃ v0 : Fin n, ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v0 ∈ B i ∧ v0 ∈ B j ∧ v0 ∈ B k
    · obtain ⟨v0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩ := h3star
      -- Find the unique 4th index l ∉ {i, j, k}
      have hex_l : ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
        have hsub : ({i, j, k} : Finset (Fin 4)).card < (univ : Finset (Fin 4)).card := by
          rw [card_insert_of_notMem (by simp [hij, hik]), card_pair hjk, card_univ, Fintype.card_fin]; omega
        obtain ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card hsub
        simp only [mem_insert, mem_singleton, not_or] at hl
        exact ⟨l, hl.1, hl.2.1, hl.2.2⟩
      obtain ⟨l, hli, hlj, hlk⟩ := hex_l
      have hvl : v0 ∉ B l := by
        intro hmem; apply h4star; refine ⟨v0, fun t => ?_⟩
        have hcov : ({i, j, k, l} : Finset (Fin 4)) = univ := by
          apply eq_of_subset_of_card_le (subset_univ _)
          rw [card_insert_of_notMem (by simp [hij, hik, hli.symm]),
              card_insert_of_notMem (by simp [hjk, hlj.symm]),
              card_pair hlk.symm, card_univ, Fintype.card_fin]
        have ht : t ∈ ({i, j, k, l} : Finset (Fin 4)) := hcov ▸ mem_univ t
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      -- Permute Fin 4 via e : Fin 4 ≃ Fin 4 sending 0↦i, 1↦j, 2↦k, 3↦l
      let f : Fin 4 → Fin 4 := ![i, j, k, l]
      have hfinj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;> first
          | rfl | exact (hij hab).elim | exact (hij hab.symm).elim
          | exact (hik hab).elim | exact (hik hab.symm).elim | exact (hjk hab).elim | exact (hjk hab.symm).elim
          | exact (hli hab).elim | exact (hli hab.symm).elim | exact (hlj hab).elim | exact (hlj hab.symm).elim
          | exact (hlk hab).elim | exact (hlk hab.symm).elim
      let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
      let B' : Fin 4 → Finset (Fin n) := B ∘ e
      have hB'inj : Function.Injective B' := hBinj.comp e.injective
      have hB'img : (univ : Finset (Fin 4)).image B' = (univ : Finset (Fin 4)).image B := by
        ext X; simp only [mem_image, mem_univ, true_and, B', Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by simpa using ha⟩⟩
      obtain ⟨p0, hp0⟩ := hK4 (e 0) (e 3) (fun h => by have := e.injective h; omega)
      obtain ⟨p1, hp1⟩ := hK4 (e 1) (e 3) (fun h => by have := e.injective h; omega)
      obtain ⟨p2, hp2⟩ := hK4 (e 2) (e 3) (fun h => by have := e.injective h; omega)
      have he_app : ∀ a, e a = f a := fun a => Equiv.ofBijective_apply _ _ a
      obtain ⟨F', hF'⟩ := solve_K4_type2 B' hB'inj (fun a => hB3 (e a))
        (fun a b hab => hBlin (e a) (e b) (fun h => hab (e.injective h)))
        v0 p0 p1 p2
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvi)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvj)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvk)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvl) hp0 hp1 hp2
      -- Transport MatchFamily along e.symm
      let F : MatchFamily ((univ : Finset (Fin 4)).image B) B := {
        M := fun c => F'.M (e.symm c)
        card_two := fun c => F'.card_two (e.symm c)
        not_sub := fun c he e' X hX => F'.not_sub (e.symm c) he e' X (hB'img.symm ▸ hX)
        avoids := fun c e' he' => by
          have := F'.avoids (e.symm c) e' he'
          simpa [B'] using this
        is_match := fun c => F'.is_match (e.symm c)
        edge_disj := fun c₁ c₂ hne => F'.edge_disj (e.symm c₁) (e.symm c₂) (fun h => hne (e.symm.injective h))
      }
      have hcov_eq : ∀ v, cov F v = cov F' v := fun v => by
        unfold cov
        refine Finset.card_bij (fun c _ => e.symm c) ?_ ?_ ?_
        · intro c hc; rw [mem_filter] at hc ⊢; exact ⟨mem_univ _, hc.2⟩
        · intro c₁ _ c₂ _ h; exact e.symm.injective h
        · intro c' hc'; rw [mem_filter] at hc'; exact ⟨e c', mem_filter.mpr ⟨mem_univ _, by simpa [F, isMatched] using hc'.2⟩, by simp⟩
      refine ⟨F, fun v => ?_⟩
      have h := hF' v
      rw [← hcov_eq v] at h
      rw [hB'img] at h
      exact h
    · -- No 3 blocks share a vertex: Type III!
      obtain ⟨p01, hp01⟩ := hK4 0 1 (by decide)
      obtain ⟨p02, hp02⟩ := hK4 0 2 (by decide)
      obtain ⟨p03, hp03⟩ := hK4 0 3 (by decide)
      obtain ⟨p12, hp12⟩ := hK4 1 2 (by decide)
      obtain ⟨p13, hp13⟩ := hK4 1 3 (by decide)
      obtain ⟨p23, hp23⟩ := hK4 2 3 (by decide)
      exact solve_K4_type3 B hBinj hB3 hBlin p01 p02 p03 p12 p13 p23 hp01 hp02 hp03 hp12 hp13 hp23
        (fun v h => h3star ⟨v, h⟩)

end K4Type2And1

end E19H2Proof


namespace E19H2Proof

open Finset
open scoped Classical

section DisjointPairM3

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

/-- **Disjoint-Pair Theorem (`m = 3`)**: When `B 0` and `B 1` are disjoint, assigning color `0`
to both `B 0` and `B 1` (`S = ![B 0 ∪ B 1, B 2, B 3]`) admits a `MatchFamily` covering all vertex
demands `∀ v, 3 ≤ ∑_{B ∋ v} (|B| - 1) + cov F v`. -/
private lemma disjoint_m3_step1_z2 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1))
    (hz2 : (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card = 2) :
    ∃ F1 : MatchFamily ((univ : Finset (Fin 4)).image B) ![B 0 ∪ B 1, B 2, B 3],
      (∀ v ∈ univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3), ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0, ¬ isMatched F1 2 v) ∧
      ((∃ x ∈ (if (B 3).card = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), cov F1 x = 0) → ∀ v ∈ B 0, ¬ isMatched F1 1 v) ∧
      ((∃ x ∈ (if (B 2).card = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), cov F1 x = 0) → ∀ v ∈ B 1, ¬ isMatched F1 2 v) ∧
      ((univ \ (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (fun v => isMatched F1 1 v)).card ≤ 2 ∧
      ((univ \ (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
      ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v) → (B 1 ∩ B 2).Nonempty →
        ∀ x ∈ (if (B 2).card = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), 1 ≤ cov F1 x) ∧
      ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v) → (B 0 ∩ B 3).Nonempty →
        ∀ x ∈ (if (B 3).card = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), 1 ≤ cov F1 x) := by
  let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 4)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : Fin 4 → Finset (Fin n) :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : Fin 4 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, Matrix.cons_val_zero, Fin.zero_eta, mem_union, not_or]
      exact ⟨hZ_notB v hv 0, hZ_notB v hv 1⟩
    · simpa [S] using hZ_notB v hv 2
    · simpa [S] using hZ_notB v hv 3
  have hnot_in_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    exact hZ_notB z hz i hzE
  have hA_only : ∀ i : Fin 4, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Fin 4, j ≠ i → v ∉ B j := by
    intro i v hv
    fin_cases i
    · obtain ⟨h0, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h0, fun j hj => ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact Finset.disjoint_left.mp h01 h0
      · exact h23.1
      · exact h23.2
    · obtain ⟨h1, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact Finset.disjoint_right.mp h01 h1
      · exact (hj rfl).elim
      · exact h23.1
      · exact h23.2
    · obtain ⟨h2, h013⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h013
      refine ⟨h2, fun j hj => ?_⟩
      fin_cases j
      · exact h013.1.1
      · exact h013.1.2
      · exact (hj rfl).elim
      · exact h013.2
    · obtain ⟨h3, h012⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h012
      refine ⟨h3, fun j hj => ?_⟩
      fin_cases j
      · exact h012.1.1
      · exact h012.1.2
      · exact h012.2
      · exact (hj rfl).elim
  have hX_sub_A : ∀ i : Fin 4, X i ⊆ A i := fun i => by
    dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA_notZ : ∀ i : Fin 4, ∀ v ∈ A i, v ∉ Z := fun i v hv hZ => hZ_notB v hZ i (hA_only i v hv).1
  have hA_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij; rw [disjoint_left]; intro v hvi hvj
    exact (hA_only i v hvi).2 j hij.symm (hA_only j v hvj).1
  have hnot_in_H_A_nonBi : ∀ i : Fin 4, ∀ u ∈ A i, ∀ v : Fin n, v ∉ B i → ∀ E ∈ H_large, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (hA_only i u hu).2 k hki huE
  -- Key cardinality lower bounds
  have hB0_m2 : 2 ≤ (B 0 \ B 2).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 2 (by decide))
  have hB1_m2 : 2 ≤ (B 1 \ B 2).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 2 (by decide))
  have hB0_m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 3 (by decide))
  have hB1_m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 3 (by decide))
  have hB2_m3 : 2 ≤ (B 2 \ B 3).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 3 (by decide))
  have hB3_m2 : 2 ≤ (B 3 \ B 2).card := card_sdiff_pair_ge (hB3 3) (hBlin 3 2 (by decide))
  have hB2_m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 1)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 1 (by decide); omega
  have hB3_m12 : 1 ≤ (B 3 \ (B 1 ∪ B 2)).card := by
    have h := card_sdiff_union_ge (B 3) (B 1) (B 2)
    have := hB3 3; have := hBlin 3 1 (by decide); have := hBlin 3 2 (by decide); omega
  have hB2_m03 : 1 ≤ (B 2 \ (B 0 ∪ B 3)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 3)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 3 (by decide); omega
  have hA0_pos : 1 ≤ (A 0).card := by
    have h := card_sdiff_union_ge (B 0) (B 2) (B 3)
    have := hB3 0; have := hBlin 0 2 (by decide); have := hBlin 0 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_zero]; omega
  have hA1_pos : 1 ≤ (A 1).card := by
    have h := card_sdiff_union_ge (B 1) (B 2) (B 3)
    have := hB3 1; have := hBlin 1 2 (by decide); have := hBlin 1 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega

  obtain ⟨z0, z1, hz01, hZeq⟩ := card_eq_two.mp hz2
  have hz0Z : z0 ∈ Z := by dsimp only [Z]; rw [hZeq]; simp
  have hz1Z : z1 ∈ Z := by dsimp only [Z]; rw [hZeq]; simp
  -- Pick a1, b1 from X 3 (prioritizing X 3) then B 0 \ B 2
  have hex1 : ∃ a1 b1 : Fin n, a1 ≠ b1 ∧
      a1 ∈ X 3 ∪ (B 0 \ B 2) ∧ b1 ∈ X 3 ∪ (B 0 \ B 2) ∧
      ((X 3).card ≤ 2 → ∀ x ∈ X 3, x = a1 ∨ x = b1) ∧
      (3 ≤ (X 3).card → a1 ∈ X 3 ∧ b1 ∈ X 3) := by
    by_cases hc : 2 ≤ (X 3).card
    · obtain ⟨a1, b1, ha1, hb1, hab⟩ := exists_two_of_card_ge_two hc
      refine ⟨a1, b1, hab, mem_union_left _ ha1, mem_union_left _ hb1, ?_, fun _ => ⟨ha1, hb1⟩⟩
      intro hle x hx
      have heq : X 3 = {a1, b1} := by
        apply Eq.symm; apply eq_of_subset_of_card_le
        · exact insert_subset ha1 (singleton_subset_iff.mpr hb1)
        · rw [card_pair hab]; omega
      rw [heq] at hx; simpa using hx
    · by_cases hc1 : (X 3).card = 1
      · obtain ⟨a1, ha1eq⟩ := card_eq_one.mp hc1
        have ha1 : a1 ∈ X 3 := ha1eq ▸ by simp
        obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < (B 0 \ B 2).card)
        have hab : a1 ≠ b1 := fun h => (hA_only 3 a1 (hX_sub_A 3 ha1)).2 0 (by decide) (h ▸ (mem_sdiff.mp hb1).1)
        refine ⟨a1, b1, hab, mem_union_left _ ha1, mem_union_right _ hb1, ?_, fun h => by omega⟩
        intro _ x hx; rw [ha1eq, mem_singleton] at hx; exact Or.inl hx
      · have hc0 : X 3 = ∅ := card_eq_zero.mp (by omega)
        obtain ⟨a1, b1, ha1, hb1, hab⟩ := exists_two_of_card_ge_two hB0_m2
        refine ⟨a1, b1, hab, mem_union_right _ ha1, mem_union_right _ hb1, ?_, fun h => by omega⟩
        intro _ x hx; rw [hc0] at hx; exact (notMem_empty x hx).elim
  obtain ⟨a1, b1, hab1, ha1_mem, hb1_mem, h1_cov, h1_big⟩ := hex1
  -- Pick a2, b2 from X 2 (prioritizing X 2) then B 1 \ B 3
  have hex2 : ∃ a2 b2 : Fin n, a2 ≠ b2 ∧
      a2 ∈ X 2 ∪ (B 1 \ B 3) ∧ b2 ∈ X 2 ∪ (B 1 \ B 3) ∧
      ((X 2).card ≤ 2 → ∀ x ∈ X 2, x = a2 ∨ x = b2) ∧
      (3 ≤ (X 2).card → a2 ∈ X 2 ∧ b2 ∈ X 2) := by
    by_cases hc : 2 ≤ (X 2).card
    · obtain ⟨a2, b2, ha2, hb2, hab⟩ := exists_two_of_card_ge_two hc
      refine ⟨a2, b2, hab, mem_union_left _ ha2, mem_union_left _ hb2, ?_, fun _ => ⟨ha2, hb2⟩⟩
      intro hle x hx
      have heq : X 2 = {a2, b2} := by
        apply Eq.symm; apply eq_of_subset_of_card_le
        · exact insert_subset ha2 (singleton_subset_iff.mpr hb2)
        · rw [card_pair hab]; omega
      rw [heq] at hx; simpa using hx
    · by_cases hc1 : (X 2).card = 1
      · obtain ⟨a2, ha2eq⟩ := card_eq_one.mp hc1
        have ha2 : a2 ∈ X 2 := ha2eq ▸ by simp
        obtain ⟨b2, hb2⟩ := card_pos.mp (by omega : 0 < (B 1 \ B 3).card)
        have hab : a2 ≠ b2 := fun h => (hA_only 2 a2 (hX_sub_A 2 ha2)).2 1 (by decide) (h ▸ (mem_sdiff.mp hb2).1)
        refine ⟨a2, b2, hab, mem_union_left _ ha2, mem_union_right _ hb2, ?_, fun h => by omega⟩
        intro _ x hx; rw [ha2eq, mem_singleton] at hx; exact Or.inl hx
      · have hc0 : X 2 = ∅ := card_eq_zero.mp (by omega)
        obtain ⟨a2, b2, ha2, hb2, hab⟩ := exists_two_of_card_ge_two hB1_m3
        refine ⟨a2, b2, hab, mem_union_right _ ha2, mem_union_right _ hb2, ?_, fun h => by omega⟩
        intro _ x hx; rw [hc0] at hx; exact (notMem_empty x hx).elim
  obtain ⟨a2, b2, hab2, ha2_mem, hb2_mem, h2_cov, h2_big⟩ := hex2
  have hpool1_props : ∀ v ∈ X 3 ∪ (B 0 \ B 2), v ∉ Z ∧ v ∉ B 2 ∧ v ∉ B 1 := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ⟨hA_notZ 3 v (hX_sub_A 3 hv), (hA_only 3 v (hX_sub_A 3 hv)).2 2 (by decide),
        (hA_only 3 v (hX_sub_A 3 hv)).2 1 (by decide)⟩
    · obtain ⟨hv0, hv2⟩ := mem_sdiff.mp hv
      exact ⟨fun hZ => hZ_notB v hZ 0 hv0, hv2, Finset.disjoint_left.mp h01 hv0⟩
  have hpool2_props : ∀ v ∈ X 2 ∪ (B 1 \ B 3), v ∉ Z ∧ v ∉ B 3 ∧ v ∉ B 0 := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ⟨hA_notZ 2 v (hX_sub_A 2 hv), (hA_only 2 v (hX_sub_A 2 hv)).2 3 (by decide),
        (hA_only 2 v (hX_sub_A 2 hv)).2 0 (by decide)⟩
    · obtain ⟨hv1, hv3⟩ := mem_sdiff.mp hv
      exact ⟨fun hZ => hZ_notB v hZ 1 hv1, hv3, Finset.disjoint_right.mp h01 hv1⟩
  have hpool12_disj : ∀ u ∈ X 3 ∪ (B 0 \ B 2), ∀ v ∈ X 2 ∪ (B 1 \ B 3), u ≠ v := by
    intro u hu v hv heq; subst heq
    rcases mem_union.mp hv with hv | hv
    · exact (hpool1_props u hu).2.1 (hA_only 2 u (hX_sub_A 2 hv)).1
    · exact (hpool1_props u hu).2.2 (mem_sdiff.mp hv).1
  let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
  let F1 := mfOfPairs H_large S L
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact hz01
        · exact ne_of_mem_notMem Z hz0Z (hpool1_props a1 ha1_mem).1
        · exact ne_of_mem_notMem Z hz1Z (hpool1_props b1 hb1_mem).1
        · exact ne_of_mem_notMem Z hz0Z (hpool2_props a2 ha2_mem).1
        · exact ne_of_mem_notMem Z hz1Z (hpool2_props b2 hb2_mem).1)
    (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
        first | exact hnot_in_H_Z z0 hz0Z _ E hE | exact hnot_in_H_Z z1 hz1Z _ E hE)
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact ⟨hZ_notS z0 hz0Z 0, hZ_notS z1 hz1Z 0⟩
        · exact ⟨hZ_notS z0 hz0Z 1, (hpool1_props a1 ha1_mem).2.1⟩
        · exact ⟨hZ_notS z1 hz1Z 1, (hpool1_props b1 hb1_mem).2.1⟩
        · exact ⟨hZ_notS z0 hz0Z 2, (hpool2_props a2 ha2_mem).2.1⟩
        · exact ⟨hZ_notS z1 hz1Z 2, (hpool2_props b2 hb2_mem).2.1⟩)
    (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
          apply pair_disj_of_ne <;> first
            | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
            | exact ne_of_mem_notMem Z (by assumption) (hpool1_props _ (by assumption)).1
            | exact ne_of_notMem_mem Z (hpool1_props _ (by assumption)).1 (by assumption)
            | exact ne_of_mem_notMem Z (by assumption) (hpool2_props _ (by assumption)).1
            | exact ne_of_notMem_mem Z (hpool2_props _ (by assumption)).1 (by assumption)))
    (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
          simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          all_goals
            first
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (hpool1_props _ (by assumption)).1 heq
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (hpool1_props _ (by assumption)).1 heq.symm
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (hpool2_props _ (by assumption)).1 heq
            | exact pair_Z_nonZ_ne_Z_Z hz0Z hz1Z (hpool2_props _ (by assumption)).1 heq.symm
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (hpool1_props _ (by assumption)).1 (hpool2_props _ (by assumption)).1] at heq
               exact hpool12_disj _ (by assumption) _ (by assumption) heq.2)
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (hpool2_props _ (by assumption)).1 (hpool1_props _ (by assumption)).1] at heq
               exact hpool12_disj _ (by assumption) _ (by assumption) heq.2.symm)))
  refine ⟨F1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv c; rw [hZeq] at hv; simp only [mem_insert, mem_singleton] at hv
    rw [isMatched_mfOfPairs]; rcases hv with rfl | rfl <;> fin_cases c <;>
      simp [L]
  · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have hp' := List.mem_toFinset.mp hp
    fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
      first | exact ⟨z0, mem_insert_self _ _, hz0Z⟩ | exact ⟨z1, mem_insert_self _ _, hz1Z⟩
  · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZ_notB v hz0Z 1 hv
    · exact (hpool1_props v ha1_mem).2.2 hv
    · exact hZ_notB v hz1Z 1 hv
    · exact (hpool1_props v hb1_mem).2.2 hv
  · intro v hv hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZ_notB v hz0Z 0 hv
    · exact (hpool2_props v ha2_mem).2.2 hv
    · exact hZ_notB v hz1Z 0 hv
    · exact (hpool2_props v hb2_mem).2.2 hv
  · rintro ⟨x, hx, hcov0⟩ v hv0 hm
    have h3le : 3 ≤ (X 3).card := by
      by_contra hlt
      have hor := h1_cov (by omega) x hx
      have h1 : isMatched F1 1 x := by
        rw [isMatched_mfOfPairs]
        rcases hor with rfl | rfl <;> simp [L]
      have := cov_ge_of_isMatched_one 1 h1; omega
    obtain ⟨ha1X, hb1X⟩ := h1_big h3le
    rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZ_notB v hz0Z 0 hv0
    · exact (hA_only 3 v (hX_sub_A 3 ha1X)).2 0 (by decide) hv0
    · exact hZ_notB v hz1Z 0 hv0
    · exact (hA_only 3 v (hX_sub_A 3 hb1X)).2 0 (by decide) hv0
  · rintro ⟨x, hx, hcov0⟩ v hv1 hm
    have h3le : 3 ≤ (X 2).card := by
      by_contra hlt
      have hor := h2_cov (by omega) x hx
      have h2 : isMatched F1 2 x := by
        rw [isMatched_mfOfPairs]
        rcases hor with rfl | rfl <;> simp [L]
      have := cov_ge_of_isMatched_one 2 h2; omega
    obtain ⟨ha2X, hb2X⟩ := h2_big h3le
    rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZ_notB v hz0Z 1 hv1
    · exact (hA_only 2 v (hX_sub_A 2 ha2X)).2 1 (by decide) hv1
    · exact hZ_notB v hz1Z 1 hv1
    · exact (hA_only 2 v (hX_sub_A 2 hb2X)).2 1 (by decide) hv1
  · have hsub : (univ \ Z).filter (fun v => isMatched F1 1 v) ⊆ {a1, b1} := by
      intro v hv; obtain ⟨hvZ, hm⟩ := mem_filter.mp hv
      have hvnotZ : v ∉ Z := (mem_sdiff.mp hvZ).2
      rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
      simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (hvnotZ hz0Z).elim
      · exact mem_insert_self _ _
      · exact (hvnotZ hz1Z).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    calc ((univ \ Z).filter (fun v => isMatched F1 1 v)).card ≤ ({a1, b1} : Finset (Fin n)).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  · have hsub : (univ \ Z).filter (fun v => isMatched F1 2 v) ⊆ {a2, b2} := by
      intro v hv; obtain ⟨hvZ, hm⟩ := mem_filter.mp hv
      have hvnotZ : v ∉ Z := (mem_sdiff.mp hvZ).2
      rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
      simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (hvnotZ hz0Z).elim
      · exact mem_insert_self _ _
      · exact (hvnotZ hz1Z).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    calc ((univ \ Z).filter (fun v => isMatched F1 2 v)).card ≤ ({a2, b2} : Finset (Fin n)).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  · intro _ h12 x hx
    have hB2eq : (B 2).card = 3 := by split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
    have hX2le : (X 2).card ≤ 2 := by
      obtain ⟨q, hq⟩ := h12
      have hsub : X 2 ⊆ B 2 \ {q} := fun v hv => mem_sdiff.mpr ⟨(hA_only 2 v (hX_sub_A 2 hv)).1,
        fun h => (hA_only 2 v (hX_sub_A 2 hv)).2 1 (by decide) (mem_singleton.mp h ▸ (mem_inter.mp hq).1)⟩
      have hc : (B 2 \ {q}).card = 2 := by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mp hq).2), card_singleton, hB2eq]
      calc (X 2).card ≤ (B 2 \ {q}).card := card_le_card hsub
        _ = 2 := hc
    have hor := h2_cov hX2le x hx
    apply cov_ge_of_isMatched_one 2
    rw [isMatched_mfOfPairs]
    rcases hor with rfl | rfl <;> simp [L]
  · intro _ h03 x hx
    have hB3eq : (B 3).card = 3 := by split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
    have hX3le : (X 3).card ≤ 2 := by
      obtain ⟨q, hq⟩ := h03
      have hsub : X 3 ⊆ B 3 \ {q} := fun v hv => mem_sdiff.mpr ⟨(hA_only 3 v (hX_sub_A 3 hv)).1,
        fun h => (hA_only 3 v (hX_sub_A 3 hv)).2 0 (by decide) (mem_singleton.mp h ▸ (mem_inter.mp hq).1)⟩
      have hc : (B 3 \ {q}).card = 2 := by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mp hq).2), card_singleton, hB3eq]
      calc (X 3).card ≤ (B 3 \ {q}).card := card_le_card hsub
        _ = 2 := hc
    have hor := h1_cov hX3le x hx
    apply cov_ge_of_isMatched_one 1
    rw [isMatched_mfOfPairs]
    rcases hor with rfl | rfl <;> simp [L]

private lemma disjoint_m3_step1 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) :
    ∃ F1 : MatchFamily ((univ : Finset (Fin 4)).image B) ![B 0 ∪ B 1, B 2, B 3],
      (∀ v ∈ univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3), ∀ c : Fin 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0, ¬ isMatched F1 2 v) ∧
      ((∃ x ∈ (if (B 3).card = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), cov F1 x = 0) → ∀ v ∈ B 0, ¬ isMatched F1 1 v) ∧
      ((∃ x ∈ (if (B 2).card = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), cov F1 x = 0) → ∀ v ∈ B 1, ¬ isMatched F1 2 v) ∧
      ((univ \ (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (fun v => isMatched F1 1 v)).card ≤ 2 ∧
      ((univ \ (univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (fun v => isMatched F1 2 v)).card ≤ 2 ∧
      ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v) → (B 1 ∩ B 2).Nonempty →
        ∀ x ∈ (if (B 2).card = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), 1 ≤ cov F1 x) ∧
      ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v) → (B 0 ∩ B 3).Nonempty →
        ∀ x ∈ (if (B 3).card = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), 1 ≤ cov F1 x) := by
  let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 4)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : Fin 4 → Finset (Fin n) :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : Fin 4 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, Matrix.cons_val_zero, Fin.zero_eta, mem_union, not_or]
      exact ⟨hZ_notB v hv 0, hZ_notB v hv 1⟩
    · simpa [S] using hZ_notB v hv 2
    · simpa [S] using hZ_notB v hv 3
  have hnot_in_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    exact hZ_notB z hz i hzE
  have hA_only : ∀ i : Fin 4, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Fin 4, j ≠ i → v ∉ B j := by
    intro i v hv
    fin_cases i
    · obtain ⟨h0, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h0, fun j hj => ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact Finset.disjoint_left.mp h01 h0
      · exact h23.1
      · exact h23.2
    · obtain ⟨h1, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact Finset.disjoint_right.mp h01 h1
      · exact (hj rfl).elim
      · exact h23.1
      · exact h23.2
    · obtain ⟨h2, h013⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h013
      refine ⟨h2, fun j hj => ?_⟩
      fin_cases j
      · exact h013.1.1
      · exact h013.1.2
      · exact (hj rfl).elim
      · exact h013.2
    · obtain ⟨h3, h012⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h012
      refine ⟨h3, fun j hj => ?_⟩
      fin_cases j
      · exact h012.1.1
      · exact h012.1.2
      · exact h012.2
      · exact (hj rfl).elim
  have hX_sub_A : ∀ i : Fin 4, X i ⊆ A i := fun i => by
    dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA_notZ : ∀ i : Fin 4, ∀ v ∈ A i, v ∉ Z := fun i v hv hZ => hZ_notB v hZ i (hA_only i v hv).1
  have hA_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij; rw [disjoint_left]; intro v hvi hvj
    exact (hA_only i v hvi).2 j hij.symm (hA_only j v hvj).1
  have hnot_in_H_A_nonBi : ∀ i : Fin 4, ∀ u ∈ A i, ∀ v : Fin n, v ∉ B i → ∀ E ∈ H_large, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (hA_only i u hu).2 k hki huE
  -- Key cardinality lower bounds
  have hB0_m2 : 2 ≤ (B 0 \ B 2).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 2 (by decide))
  have hB1_m2 : 2 ≤ (B 1 \ B 2).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 2 (by decide))
  have hB0_m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 3 (by decide))
  have hB1_m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 3 (by decide))
  have hB2_m3 : 2 ≤ (B 2 \ B 3).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 3 (by decide))
  have hB3_m2 : 2 ≤ (B 3 \ B 2).card := card_sdiff_pair_ge (hB3 3) (hBlin 3 2 (by decide))
  have hB2_m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 1)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 1 (by decide); omega
  have hB3_m12 : 1 ≤ (B 3 \ (B 1 ∪ B 2)).card := by
    have h := card_sdiff_union_ge (B 3) (B 1) (B 2)
    have := hB3 3; have := hBlin 3 1 (by decide); have := hBlin 3 2 (by decide); omega
  have hB2_m03 : 1 ≤ (B 2 \ (B 0 ∪ B 3)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 3)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 3 (by decide); omega
  have hA0_pos : 1 ≤ (A 0).card := by
    have h := card_sdiff_union_ge (B 0) (B 2) (B 3)
    have := hB3 0; have := hBlin 0 2 (by decide); have := hBlin 0 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_zero]; omega
  have hA1_pos : 1 ≤ (A 1).card := by
    have h := card_sdiff_union_ge (B 1) (B 2) (B 3)
    have := hB3 1; have := hBlin 1 2 (by decide); have := hBlin 1 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega

  by_cases hz0 : Z.card = 0
  · refine ⟨emptyMF H_large S, ?_, by simp [emptyMF],
      fun _ _ => isMatched_emptyMF _ _, fun _ _ => isMatched_emptyMF _ _,
      fun _ _ _ => isMatched_emptyMF _ _, fun _ _ _ => isMatched_emptyMF _ _,
      by rw [filter_eq_empty_iff.mpr fun _ _ => isMatched_emptyMF _ _]; simp,
      by rw [filter_eq_empty_iff.mpr fun _ _ => isMatched_emptyMF _ _]; simp, ?_, ?_⟩
    · intro v hv; have := card_pos.mpr ⟨v, hv⟩; dsimp only [Z] at hz0; omega
    · intro hall; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 3 \ (B 1 ∪ B 2)).card)
      exact (isMatched_emptyMF 1 v (hall v hv)).elim
    · intro hall; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 3)).card)
      exact (isMatched_emptyMF 2 v (hall v hv)).elim
  by_cases hz2 : Z.card = 2
  · exact disjoint_m3_step1_z2 B hB3 hBlin h01 hz2
  -- Remaining cases: z = 1, odd z ≥ 3, or even z ≥ 4!
  -- Choose w0, w1, w2 once for z = 1 and odd z ≥ 3
  have hex_w0 : ∃ w0 : Fin n, w0 ∈ (B 2 ∪ B 3) \ (B 0 ∪ B 1) ∧ ((X 2 ∪ X 3).Nonempty → w0 ∈ X 2 ∪ X 3) := by
    by_cases h : (X 2 ∪ X 3).Nonempty
    · refine ⟨h.choose, ?_, fun _ => h.choose_spec⟩
      rcases mem_union.mp h.choose_spec with h2 | h3
      · exact mem_sdiff.mpr ⟨mem_union_left _ (hA_only 2 _ (hX_sub_A 2 h2)).1,
          by simp [(hA_only 2 _ (hX_sub_A 2 h2)).2 0 (by decide), (hA_only 2 _ (hX_sub_A 2 h2)).2 1 (by decide)]⟩
      · exact mem_sdiff.mpr ⟨mem_union_right _ (hA_only 3 _ (hX_sub_A 3 h3)).1,
          by simp [(hA_only 3 _ (hX_sub_A 3 h3)).2 0 (by decide), (hA_only 3 _ (hX_sub_A 3 h3)).2 1 (by decide)]⟩
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 1)).card)
      exact ⟨v, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩, fun hne => (h hne).elim⟩
  obtain ⟨w0, hw0_W0, hw0_X23⟩ := hex_w0
  have hw0_notZ : w0 ∉ Z := fun hZ => by
    rcases mem_union.mp (mem_sdiff.mp hw0_W0).1 with h2 | h3
    · exact hZ_notB w0 hZ 2 h2
    · exact hZ_notB w0 hZ 3 h3
  have hw0_notS0 : w0 ∉ S 0 := (mem_sdiff.mp hw0_W0).2
  have hex_w1 : ∃ w1 : Fin n, w1 ∉ Z ∧ w1 ∉ S 1 ∧ w1 ≠ w0 ∧ w1 ∉ B 1 ∧
      ((X 3 |>.erase w0).Nonempty → w1 ∈ (X 3).erase w0) := by
    by_cases h : (X 3 |>.erase w0).Nonempty
    · have hm := h.choose_spec
      have hne := (mem_erase.mp hm).1
      have hX3 := (mem_erase.mp hm).2
      exact ⟨h.choose, hA_notZ 3 _ (hX_sub_A 3 hX3), (hA_only 3 _ (hX_sub_A 3 hX3)).2 2 (by decide), hne,
        (hA_only 3 _ (hX_sub_A 3 hX3)).2 1 (by decide), fun _ => hm⟩
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 0 \ B 2).card)
      obtain ⟨h0, h2⟩ := mem_sdiff.mp hv
      exact ⟨v, fun hZ => hZ_notB _ hZ 0 h0, h2,
        fun heq => hw0_notS0 (heq ▸ mem_union_left _ h0),
        Finset.disjoint_left.mp h01 h0, fun hne => (h hne).elim⟩
  obtain ⟨w1, hw1_props⟩ := hex_w1
  have hex_w2 : ∃ w2 : Fin n, w2 ∉ Z ∧ w2 ∉ S 2 ∧ w2 ≠ w0 ∧ w2 ≠ w1 ∧ w2 ∉ B 0 ∧
      ((X 2 |>.erase w0).Nonempty → w2 ∈ (X 2).erase w0) := by
    by_cases h : (X 2 |>.erase w0).Nonempty
    · have hm := h.choose_spec
      have hne := (mem_erase.mp hm).1
      have hX2 := (mem_erase.mp hm).2
      refine ⟨h.choose, hA_notZ 2 _ (hX_sub_A 2 hX2), (hA_only 2 _ (hX_sub_A 2 hX2)).2 3 (by decide), hne,
        fun heq => hw1_props.2.1 (heq ▸ (hA_only 2 _ (hX_sub_A 2 hX2)).1),
        (hA_only 2 _ (hX_sub_A 2 hX2)).2 0 (by decide), fun _ => hm⟩
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 1 \ B 3).card)
      obtain ⟨h1, h3⟩ := mem_sdiff.mp hv
      exact ⟨v, fun hZ => hZ_notB _ hZ 1 h1, h3,
        fun heq => hw0_notS0 (heq ▸ mem_union_right _ h1),
        fun heq => hw1_props.2.2.2.1 (heq ▸ h1),
        Finset.disjoint_right.mp h01 h1, fun hne => (h hne).elim⟩
  obtain ⟨w2, hw2_props⟩ := hex_w2
  -- Helper lemma for odd-z Step-1 properties given F1 where non-Z matched in c is subset of {w c}
  let w : Fin 3 → Fin n := ![w0, w1, w2]
  have hodd_finish : ∀ (F1 : MatchFamily H_large S),
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1 c v) →
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) →
      (∀ c : Fin 3, isMatched F1 c (w c)) →
      (∀ c : Fin 3, ∀ v, v ∉ Z → isMatched F1 c v → v = w c) →
      ∃ F1' : MatchFamily H_large S,
        (∀ v ∈ Z, ∀ c : Fin 3, isMatched F1' c v) ∧
        (∀ c, ∀ e ∈ F1'.M c, ∃ x ∈ e, x ∈ Z) ∧
        (∀ v ∈ B 1, ¬ isMatched F1' 1 v) ∧
        (∀ v ∈ B 0, ¬ isMatched F1' 2 v) ∧
        ((∃ x ∈ X 3, cov F1' x = 0) → ∀ v ∈ B 0, ¬ isMatched F1' 1 v) ∧
        ((∃ x ∈ X 2, cov F1' x = 0) → ∀ v ∈ B 1, ¬ isMatched F1' 2 v) ∧
        ((univ \ Z).filter (fun v => isMatched F1' 1 v)).card ≤ 2 ∧
        ((univ \ Z).filter (fun v => isMatched F1' 2 v)).card ≤ 2 ∧
        ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1' 1 v) → (B 1 ∩ B 2).Nonempty → ∀ x ∈ X 2, 1 ≤ cov F1' x) ∧
        ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1' 2 v) → (B 0 ∩ B 3).Nonempty → ∀ x ∈ X 3, 1 ≤ cov F1' x) := by
    intro F1 hZ' hhit hwm hout
    refine ⟨F1, hZ', hhit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv1 hm
      have := hout 1 v (fun hZ => hZ_notB v hZ 1 hv1) hm
      rw [this] at hv1; exact hw1_props.2.2.2.1 hv1
    · intro v hv0 hm
      have := hout 2 v (fun hZ => hZ_notB v hZ 0 hv0) hm
      rw [this] at hv0; exact hw2_props.2.2.2.2.1 hv0
    · rintro ⟨x, hx, hcov0⟩ v hv0 hm
      have hxne : x ≠ w0 := fun h => by
        have h0 := hwm 0; dsimp only [w, Matrix.cons_val_zero] at h0
        have := cov_ge_of_isMatched_one 0 (h.symm ▸ h0); omega
      have hw1X3 := hw1_props.2.2.2.2 ⟨x, mem_erase.mpr ⟨hxne, hx⟩⟩
      have hv1 := hout 1 v (fun hZ => hZ_notB v hZ 0 hv0) hm
      rw [hv1] at hv0; exact (hA_only 3 w1 (hX_sub_A 3 (mem_erase.mp hw1X3).2)).2 0 (by decide) hv0
    · rintro ⟨x, hx, hcov0⟩ v hv1 hm
      have hxne : x ≠ w0 := fun h => by
        have h0 := hwm 0; dsimp only [w, Matrix.cons_val_zero] at h0
        have := cov_ge_of_isMatched_one 0 (h.symm ▸ h0); omega
      have hw2X2 := hw2_props.2.2.2.2.2 ⟨x, mem_erase.mpr ⟨hxne, hx⟩⟩
      have hv2 := hout 2 v (fun hZ => hZ_notB v hZ 1 hv1) hm
      rw [hv2] at hv1; exact (hA_only 2 w2 (hX_sub_A 2 (mem_erase.mp hw2X2).2)).2 1 (by decide) hv1
    · have hsub : (univ \ Z).filter (fun v => isMatched F1 1 v) ⊆ {w1} := fun v hv =>
        mem_singleton.mpr (hout 1 v (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2)
      calc ((univ \ Z).filter (fun v => isMatched F1 1 v)).card ≤ ({w1} : Finset (Fin n)).card := card_le_card hsub
        _ ≤ 2 := by simp
    · have hsub : (univ \ Z).filter (fun v => isMatched F1 2 v) ⊆ {w2} := fun v hv =>
        mem_singleton.mpr (hout 2 v (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2)
      calc ((univ \ Z).filter (fun v => isMatched F1 2 v)).card ≤ ({w2} : Finset (Fin n)).card := card_le_card hsub
        _ ≤ 2 := by simp
    · intro hall h12 x hx
      have hw0_notX3 : w0 ∉ X 3 := by
        intro h3
        have hmem : w0 ∈ B 3 \ (B 1 ∪ B 2) := mem_sdiff.mpr ⟨(hA_only 3 w0 (hX_sub_A 3 h3)).1,
          by simp [(hA_only 3 w0 (hX_sub_A 3 h3)).2 1 (by decide), (hA_only 3 w0 (hX_sub_A 3 h3)).2 2 (by decide)]⟩
        exact hw1_props.2.2.1 (hout 1 w0 hw0_notZ (hall w0 hmem)).symm
      have hw0X2 : w0 ∈ X 2 := by
        rcases mem_union.mp (hw0_X23 ⟨x, mem_union_left _ hx⟩) with h2 | h3
        · exact h2
        · exact (hw0_notX3 h3).elim
      by_cases hxw0 : x = w0
      · exact cov_ge_of_isMatched_one 0 (hxw0 ▸ hwm 0)
      · have hB2eq : (B 2).card = 3 := by dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
        obtain ⟨q, hq⟩ := h12
        have hX2le : (X 2).card ≤ 2 := by
          have hsub : X 2 ⊆ B 2 \ {q} := fun v hv => mem_sdiff.mpr ⟨(hA_only 2 v (hX_sub_A 2 hv)).1,
            fun h => (hA_only 2 v (hX_sub_A 2 hv)).2 1 (by decide) (mem_singleton.mp h ▸ (mem_inter.mp hq).1)⟩
          have hc : (B 2 \ {q}).card = 2 := by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mp hq).2), card_singleton, hB2eq]
          calc (X 2).card ≤ (B 2 \ {q}).card := card_le_card hsub
            _ = 2 := hc
        have her_le : ((X 2).erase w0).card ≤ 1 := by rw [card_erase_of_mem hw0X2]; omega
        have hx_er : x ∈ (X 2).erase w0 := mem_erase.mpr ⟨hxw0, hx⟩
        have hw2_er := hw2_props.2.2.2.2.2 ⟨x, hx_er⟩
        have hx_eq : x = w2 := card_le_one.mp her_le x hx_er w2 hw2_er
        exact cov_ge_of_isMatched_one 2 (hx_eq ▸ hwm 2)
    · intro hall h03 x hx
      have hw0_notX2 : w0 ∉ X 2 := by
        intro h2
        have hmem : w0 ∈ B 2 \ (B 0 ∪ B 3) := mem_sdiff.mpr ⟨(hA_only 2 w0 (hX_sub_A 2 h2)).1,
          by simp [(hA_only 2 w0 (hX_sub_A 2 h2)).2 0 (by decide), (hA_only 2 w0 (hX_sub_A 2 h2)).2 3 (by decide)]⟩
        exact hw2_props.2.2.1 (hout 2 w0 hw0_notZ (hall w0 hmem)).symm
      have hw0X3 : w0 ∈ X 3 := by
        rcases mem_union.mp (hw0_X23 ⟨x, mem_union_right _ hx⟩) with h2 | h3
        · exact (hw0_notX2 h2).elim
        · exact h3
      by_cases hxw0 : x = w0
      · exact cov_ge_of_isMatched_one 0 (hxw0 ▸ hwm 0)
      · have hB3eq : (B 3).card = 3 := by dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty x hx).elim
        obtain ⟨q, hq⟩ := h03
        have hX3le : (X 3).card ≤ 2 := by
          have hsub : X 3 ⊆ B 3 \ {q} := fun v hv => mem_sdiff.mpr ⟨(hA_only 3 v (hX_sub_A 3 hv)).1,
            fun h => (hA_only 3 v (hX_sub_A 3 hv)).2 0 (by decide) (mem_singleton.mp h ▸ (mem_inter.mp hq).1)⟩
          have hc : (B 3 \ {q}).card = 2 := by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mp hq).2), card_singleton, hB3eq]
          calc (X 3).card ≤ (B 3 \ {q}).card := card_le_card hsub
            _ = 2 := hc
        have her_le : ((X 3).erase w0).card ≤ 1 := by rw [card_erase_of_mem hw0X3]; omega
        have hx_er : x ∈ (X 3).erase w0 := mem_erase.mpr ⟨hxw0, hx⟩
        have hw1_er := hw1_props.2.2.2.2 ⟨x, hx_er⟩
        have hx_eq : x = w1 := card_le_one.mp her_le x hx_er w1 hw1_er
        exact cov_ge_of_isMatched_one 1 (hx_eq ▸ hwm 1)
  by_cases hz1 : Z.card = 1
  · obtain ⟨z0, hZeq⟩ := card_eq_one.mp hz1
    have hz0Z : z0 ∈ Z := by rw [hZeq]; simp
    let L : Fin 3 → List (Fin n × Fin n) := ![ [(z0, w0)], [(z0, w1)], [(z0, w2)] ]
    let F1 := mfOfPairs H_large S L
      (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
          · exact ne_of_mem_notMem Z hz0Z hw0_notZ
          · exact ne_of_mem_notMem Z hz0Z hw1_props.1
          · exact ne_of_mem_notMem Z hz0Z hw2_props.1)
      (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact hnot_in_H_Z z0 hz0Z _ E hE)
      (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
          · exact ⟨hZ_notS z0 hz0Z 0, hw0_notS0⟩
          · exact ⟨hZ_notS z0 hz0Z 1, hw1_props.2.1⟩
          · exact ⟨hZ_notS z0 hz0Z 2, hw2_props.2.1⟩)
      (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
      (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
            simp [L] at hp hq; subst hp; subst hq
            first
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw0_notZ hw1_props.1] at heq; exact hw1_props.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw1_props.1 hw0_notZ] at heq; exact hw1_props.2.2.1 heq.2)
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw0_notZ hw2_props.1] at heq; exact hw2_props.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw2_props.1 hw0_notZ] at heq; exact hw2_props.2.2.1 heq.2)
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw1_props.1 hw2_props.1] at heq; exact hw2_props.2.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff hz0Z hz0Z hw2_props.1 hw1_props.1] at heq; exact hw2_props.2.2.2.1 heq.2)))
    refine hodd_finish F1 ?_ ?_ ?_ ?_
    · intro v hv c; rw [hZeq, mem_singleton] at hv; subst hv
      rw [isMatched_mfOfPairs]
      fin_cases c
      · exact ⟨(v, w0), by simp [L], Or.inl rfl⟩
      · exact ⟨(v, w1), by simp [L], Or.inl rfl⟩
      · exact ⟨(v, w2), by simp [L], Or.inl rfl⟩
    · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      have hp' := List.mem_toFinset.mp hp; fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, hz0Z⟩
    · intro c; rw [isMatched_mfOfPairs]
      fin_cases c
      · exact ⟨(z0, w0), by simp [L], Or.inr rfl⟩
      · exact ⟨(z0, w1), by simp [L], Or.inr rfl⟩
      · exact ⟨(z0, w2), by simp [L], Or.inr rfl⟩
    · intro c v hvZ hm; rw [isMatched_mfOfPairs] at hm; obtain ⟨p, hp, hv'⟩ := hm
      fin_cases c <;> simp [L] at hp <;> subst hp <;> rcases hv' with rfl | rfl <;>
        first | exact (hvZ hz0Z).elim | rfl
  · -- z ≥ 3: circleZFamily!
    have hbig : (Z.card % 2 = 1 ∧ 3 ≤ Z.card) ∨ (Z.card % 2 = 0 ∧ 4 ≤ Z.card) := by omega
    obtain ⟨F1, hF1_cov, hF1_out, hF1_hitZ⟩ := circleZFamily H_large S Z
      (fun E hE => by obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact disjoint_left.mpr fun v hv => hZ_notB v hv i)
      (fun c => disjoint_left.mpr fun v hv => hZ_notS v hv c)
      w
      (fun c => by fin_cases c; exact hw0_notZ; exact hw1_props.1; exact hw2_props.1)
      (fun c => by fin_cases c; exact hw0_notS0; exact hw1_props.2.1; exact hw2_props.2.1)
      hbig
    by_cases hodd : Z.card % 2 = 1
    · -- Note: in odd circleZFamily, `w c` is actually matched in color `c`!
      have hwm : ∀ c : Fin 3, isMatched F1 c (w c) := by
        intro c
        -- circleZFamily inserts `{ez c, w c}` into `F1.M c` when `Z.card % 2 = 1`!
        -- Wait: since `hF1_cov` gives all `z ∈ Z` matched, let's check directly by counting or parity:
        -- Actually, in `M c`, every edge either has 2 vertices in `Z` or 1 vertex in `Z` and `w c`.
        -- Since `Z.card` is odd and `F1.M c` is a matching covering all of `Z`, there MUST be an edge
        -- with 1 vertex in `Z` and 1 vertex outside `Z`, which by `hF1_out` MUST be `w c`!
        by_contra hnot
        have hallZ : ∀ e ∈ F1.M c, e ⊆ Z := by
          intro e he x hx
          by_contra hxZ
          obtain ⟨_, rfl⟩ := hF1_out c x hxZ ⟨e, he, hx⟩
          exact hnot ⟨e, he, hx⟩
        have hbiU : (F1.M c).biUnion id = Z := by
          ext x; simp only [mem_biUnion, id_eq]
          exact ⟨fun ⟨e, he, hx⟩ => hallZ e he hx, fun hx => hF1_cov x hx c⟩
        have hcardZ : Z.card = ∑ e ∈ F1.M c, e.card := by
          rw [← hbiU]
          exact card_biUnion (fun e₁ h₁ e₂ h₂ hne => F1.is_match c e₁ h₁ e₂ h₂ hne)
        have heven : Z.card = 2 * (F1.M c).card := by
          rw [hcardZ, Finset.sum_congr rfl (fun e he => F1.card_two c e he), sum_const, smul_eq_mul, mul_comm]
        omega
      exact hodd_finish F1 hF1_cov hF1_hitZ hwm (fun c v hvZ hm => (hF1_out c v hvZ hm).2)
    · -- Even z ≥ 4: F1 matches 0 vertices outside Z!
      have hno_out : ∀ c : Fin 3, ∀ v, v ∉ Z → ¬ isMatched F1 c v := fun c v hvZ hm =>
        hodd (hF1_out c v hvZ hm).1
      refine ⟨F1, hF1_cov, hF1_hitZ,
        fun v hv1 => hno_out 1 v (fun hZ => hZ_notB v hZ 1 hv1),
        fun v hv0 => hno_out 2 v (fun hZ => hZ_notB v hZ 0 hv0),
        fun _ v hv0 => hno_out 1 v (fun hZ => hZ_notB v hZ 0 hv0),
        fun _ v hv1 => hno_out 2 v (fun hZ => hZ_notB v hZ 1 hv1),
        by rw [filter_eq_empty_iff.mpr fun v hv => hno_out 1 v (mem_sdiff.mp hv).2]; simp,
        by rw [filter_eq_empty_iff.mpr fun v hv => hno_out 2 v (mem_sdiff.mp hv).2]; simp,
        ?_, ?_⟩
      · intro hall; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 3 \ (B 1 ∪ B 2)).card)
        exact (hno_out 1 v (fun hZ => hZ_notB v hZ 3 (mem_sdiff.mp hv).1) (hall v hv)).elim
      · intro hall; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 3)).card)
        exact (hno_out 2 v (fun hZ => hZ_notB v hZ 2 (mem_sdiff.mp hv).1) (hall v hv)).elim

lemma solve_disjoint_m3 {n : ℕ} (B : Fin 4 → Finset (Fin n))
    (hBinj : Function.Injective B)
    (hB3 : ∀ i, 3 ≤ (B i).card)
    (hBlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (h01 : Disjoint (B 0) (B 1)) :
    ∃ F : MatchFamily ((univ : Finset (Fin 4)).image B) ![B 0 ∪ B 1, B 2, B 3],
      ∀ v : Fin n, 3 ≤ (∑ X ∈ (((univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X)), (X.card - 1)) + cov F v := by
  let H_large : Finset (Finset (Fin n)) := (univ : Finset (Fin 4)).image B
  let S : Fin 3 → Finset (Fin n) := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Finset (Fin n) := univ \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : Fin 4 → Finset (Fin n) :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : Fin 4 → Finset (Fin n) := fun i => if (B i).card = 3 then A i else ∅
  have hZ_notB : ∀ v ∈ Z, ∀ i : Fin 4, v ∉ B i := by
    intro v hv i; have h := (mem_sdiff.mp hv).2; simp only [mem_union, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hZ_notS : ∀ v ∈ Z, ∀ c : Fin 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, Matrix.cons_val_zero, Fin.zero_eta, mem_union, not_or]
      exact ⟨hZ_notB v hv 0, hZ_notB v hv 1⟩
    · simpa [S] using hZ_notB v hv 2
    · simpa [S] using hZ_notB v hv 3
  have hnot_in_H_Z : ∀ z ∈ Z, ∀ y : Fin n, ∀ E ∈ H_large, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    exact hZ_notB z hz i hzE
  have hA_only : ∀ i : Fin 4, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Fin 4, j ≠ i → v ∉ B j := by
    intro i v hv
    fin_cases i
    · obtain ⟨h0, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h0, fun j hj => ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact Finset.disjoint_left.mp h01 h0
      · exact h23.1
      · exact h23.2
    · obtain ⟨h1, h23⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h23
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact Finset.disjoint_right.mp h01 h1
      · exact (hj rfl).elim
      · exact h23.1
      · exact h23.2
    · obtain ⟨h2, h013⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h013
      refine ⟨h2, fun j hj => ?_⟩
      fin_cases j
      · exact h013.1.1
      · exact h013.1.2
      · exact (hj rfl).elim
      · exact h013.2
    · obtain ⟨h3, h012⟩ := mem_sdiff.mp hv
      simp only [mem_union, not_or] at h012
      refine ⟨h3, fun j hj => ?_⟩
      fin_cases j
      · exact h012.1.1
      · exact h012.1.2
      · exact h012.2
      · exact (hj rfl).elim
  have hX_sub_A : ∀ i : Fin 4, X i ⊆ A i := fun i => by
    dsimp only [X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hA_notZ : ∀ i : Fin 4, ∀ v ∈ A i, v ∉ Z := fun i v hv hZ => hZ_notB v hZ i (hA_only i v hv).1
  have hA_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij; rw [disjoint_left]; intro v hvi hvj
    exact (hA_only i v hvi).2 j hij.symm (hA_only j v hvj).1
  have hnot_in_H_A_nonBi : ∀ i : Fin 4, ∀ u ∈ A i, ∀ v : Fin n, v ∉ B i → ∀ E ∈ H_large, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (hA_only i u hu).2 k hki huE
  -- Key cardinality lower bounds
  have hB0_m2 : 2 ≤ (B 0 \ B 2).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 2 (by decide))
  have hB1_m2 : 2 ≤ (B 1 \ B 2).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 2 (by decide))
  have hB0_m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (hBlin 0 3 (by decide))
  have hB1_m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (hBlin 1 3 (by decide))
  have hB2_m3 : 2 ≤ (B 2 \ B 3).card := card_sdiff_pair_ge (hB3 2) (hBlin 2 3 (by decide))
  have hB3_m2 : 2 ≤ (B 3 \ B 2).card := card_sdiff_pair_ge (hB3 3) (hBlin 3 2 (by decide))
  have hB2_m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 1)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 1 (by decide); omega
  have hB3_m12 : 1 ≤ (B 3 \ (B 1 ∪ B 2)).card := by
    have h := card_sdiff_union_ge (B 3) (B 1) (B 2)
    have := hB3 3; have := hBlin 3 1 (by decide); have := hBlin 3 2 (by decide); omega
  have hB2_m03 : 1 ≤ (B 2 \ (B 0 ∪ B 3)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 3)
    have := hB3 2; have := hBlin 2 0 (by decide); have := hBlin 2 3 (by decide); omega
  have hA0_pos : 1 ≤ (A 0).card := by
    have h := card_sdiff_union_ge (B 0) (B 2) (B 3)
    have := hB3 0; have := hBlin 0 2 (by decide); have := hBlin 0 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_zero]; omega
  have hA1_pos : 1 ≤ (A 1).card := by
    have h := card_sdiff_union_ge (B 1) (B 2) (B 3)
    have := hB3 1; have := hBlin 1 2 (by decide); have := hBlin 1 3 (by decide)
    dsimp only [A]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  -- Key counting inequalities: |X 3| ≤ |A 0| + |A 1| and |X 2| ≤ |A 0| + |A 1|
  have hX3_le_A01 : (X 3).card ≤ (A 0).card + (A 1).card := by
    dsimp only [X]
    split_ifs with h3
    · have h0 := card_sdiff_union_ge (B 0) (B 2) (B 3)
      have h1 := card_sdiff_union_ge (B 1) (B 2) (B 3)
      have hsub : (B 0 ∩ B 3) ∪ (B 1 ∩ B 3) ⊆ B 3 \ A 3 := by
        intro v hv
        rcases mem_union.mp hv with hv | hv
        · exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hA => (hA_only 3 v hA).2 0 (by decide) (mem_inter.mp hv).1⟩
        · exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hA => (hA_only 3 v hA).2 1 (by decide) (mem_inter.mp hv).1⟩
      have hdisj : Disjoint (B 0 ∩ B 3) (B 1 ∩ B 3) :=
        h01.mono inter_subset_left inter_subset_left
      have hA3sub : A 3 ⊆ B 3 := sdiff_subset
      have hc := card_sdiff_add_card_eq_card hA3sub
      have hle : (B 0 ∩ B 3).card + (B 1 ∩ B 3).card ≤ (B 3 \ A 3).card := by
        rw [← card_union_of_disjoint hdisj]; exact card_le_card hsub
      have := hB3 0; have := hB3 1
      have := hBlin 0 2 (by decide); have := hBlin 1 2 (by decide)
      dsimp only [A] at hc hle ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hc hle ⊢
      omega
    · simp
  have hX2_le_A01 : (X 2).card ≤ (A 0).card + (A 1).card := by
    dsimp only [X]
    split_ifs with h2
    · have h0 := card_sdiff_union_ge (B 0) (B 2) (B 3)
      have h1 := card_sdiff_union_ge (B 1) (B 2) (B 3)
      have hsub : (B 0 ∩ B 2) ∪ (B 1 ∩ B 2) ⊆ B 2 \ A 2 := by
        intro v hv
        rcases mem_union.mp hv with hv | hv
        · exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hA => (hA_only 2 v hA).2 0 (by decide) (mem_inter.mp hv).1⟩
        · exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hA => (hA_only 2 v hA).2 1 (by decide) (mem_inter.mp hv).1⟩
      have hdisj : Disjoint (B 0 ∩ B 2) (B 1 ∩ B 2) :=
        h01.mono inter_subset_left inter_subset_left
      have hA2sub : A 2 ⊆ B 2 := sdiff_subset
      have hc := card_sdiff_add_card_eq_card hA2sub
      have hle : (B 0 ∩ B 2).card + (B 1 ∩ B 2).card ≤ (B 2 \ A 2).card := by
        rw [← card_union_of_disjoint hdisj]; exact card_le_card hsub
      have := hB3 0; have := hB3 1
      have := hBlin 0 3 (by decide); have := hBlin 1 3 (by decide)
      dsimp only [A] at hc hle ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hc hle ⊢
      omega
    · simp
  -- Coverage sufficiency for m = 3
  have hcov_suff : ∀ F : MatchFamily H_large S,
      (∀ v ∈ Z, ∀ c : Fin 3, isMatched F c v) →
      (∀ i : Fin 4, ∀ v ∈ X i, 1 ≤ cov F v) →
      ∀ v : Fin n, 3 ≤ (∑ E ∈ H_large.filter (fun E => v ∈ E), (E.card - 1)) + cov F v := by
    intro F hZcov hXcov v
    rw [sum_deg_four B hBinj v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZcov v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by
        by_contra h; exact hvZ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hex : ∃ i : Fin 4, v ∈ B i := by
        simp only [mem_union] at hvU
        rcases hvU with ((h | h) | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      obtain ⟨i, hvi⟩ := hex
      by_cases hex2 : ∃ j : Fin 4, j ≠ i ∧ v ∈ B j
      · obtain ⟨j, hji, hvj⟩ := hex2
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
          (subset_univ ({i, j} : Finset (Fin 4)))
        rw [Finset.sum_pair hji.symm, if_pos hvi, if_pos hvj] at hsum
        have := hB3 i; have := hB3 j; omega
      · push_neg at hex2
        have hs : (B i).card - 1 ≤ ∑ k : Fin 4, if v ∈ B k then (B k).card - 1 else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 4 => if v ∈ B k then (B k).card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          rwa [if_pos hvi] at this
        by_cases h3 : (B i).card = 3
        · have hvA : v ∈ A i := by
            fin_cases i
            · exact mem_sdiff.mpr ⟨hvi, by simp [hex2 2 (by decide), hex2 3 (by decide)]⟩
            · exact mem_sdiff.mpr ⟨hvi, by simp [hex2 2 (by decide), hex2 3 (by decide)]⟩
            · exact mem_sdiff.mpr ⟨hvi, by simp [hex2 0 (by decide), hex2 1 (by decide), hex2 3 (by decide)]⟩
            · exact mem_sdiff.mpr ⟨hvi, by simp [hex2 0 (by decide), hex2 1 (by decide), hex2 2 (by decide)]⟩
          have hvX : v ∈ X i := by dsimp only [X]; rw [if_pos h3]; exact hvA
          have := hXcov i v hvX; omega
        · have := hB3 i; omega
  -- =========================================================================
  -- STEP 1: Build F1 covering all of Z with all 10 clean decoupling invariants!
  -- =========================================================================
  have hStep1 := disjoint_m3_step1 B hB3 hBlin h01
  obtain ⟨F1, hF1_Z, hF1_hitZ, hF1_M1_noB1, hF1_M2_noB0, hF1_M1_X3, hF1_M2_X2,
    hF1_M1_card, hF1_M2_card, hF1_M1_kill_X2, hF1_M2_kill_X3⟩ := hStep1
  -- =========================================================================
  -- STEP 2a: Match X3_rem into A 0 first, then A 1 in M 1 -> F2a
  -- =========================================================================
  let X3_rem := (X 3).filter (fun v => cov F1 v = 0)
  have hX3_rem_notM : ∀ u ∈ X3_rem, ∀ c : Fin 3, ¬ isMatched F1 c u := fun u hu c hm => by
    have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega
  have h2a_card : X3_rem.card ≤ ((A 0).filter (fun v => ¬ isMatched F1 1 v)).card +
                                ((A 1).filter (fun v => ¬ isMatched F1 1 v)).card := by
    by_cases hne : X3_rem.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hA0_all : (A 0).filter (fun v => ¬ isMatched F1 1 v) = A 0 :=
        filter_true_of_mem fun v hv => hF1_M1_X3 ⟨x0, by simpa [X, A] using (mem_filter.mp hx0).1, (mem_filter.mp hx0).2⟩ v (hA_only 0 v hv).1
      have hA1_all : (A 1).filter (fun v => ¬ isMatched F1 1 v) = A 1 :=
        filter_true_of_mem fun v hv => hF1_M1_noB1 v (hA_only 1 v hv).1
      rw [hA0_all, hA1_all]
      exact le_trans (card_filter_le _ _) hX3_le_A01
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  obtain ⟨F2a, h2a_mono, h2a_cov, h2a_other, h2a_only, h2a_edges, h2a_noA1, h2a_allA0⟩ :=
    matchIntoTwo F1 1 X3_rem (A 0) (A 1)
      (disjoint_of_subset_left ((filter_subset _ _).trans (hX_sub_A 3)) (hA_disj 3 0 (by decide)))
      (disjoint_of_subset_left ((filter_subset _ _).trans (hX_sub_A 3)) (hA_disj 3 1 (by decide)))
      (hA_disj 0 1 (by decide))
      (fun u hu v hv => hnot_in_H_A_nonBi 3 u (hX_sub_A 3 (mem_filter.mp hu).1) v ((hA_only 0 v hv).2 3 (by decide)))
      (fun u hu v hv => hnot_in_H_A_nonBi 3 u (hX_sub_A 3 (mem_filter.mp hu).1) v ((hA_only 1 v hv).2 3 (by decide)))
      (fun u hu => (hA_only 3 u (hX_sub_A 3 (mem_filter.mp hu).1)).2 2 (by decide))
      (fun v hv => (hA_only 0 v hv).2 2 (by decide))
      (fun v hv => (hA_only 1 v hv).2 2 (by decide))
      (fun u hu => hX3_rem_notM u hu 1)
      (fun u hu _ _ c' he => hX3_rem_notM u hu c' ⟨_, he, by simp⟩)
      (fun u hu _ _ c' he => hX3_rem_notM u hu c' ⟨_, he, by simp⟩)
      h2a_card
  -- =========================================================================
  -- STEP 2b: Match X2_rem into A 1 first, then A 0 in M 2 -> F2
  -- =========================================================================
  let X2_rem := (X 2).filter (fun v => cov F1 v = 0)
  have hX2_rem_notM : ∀ u ∈ X2_rem, ∀ c : Fin 3, ¬ isMatched F1 c u := fun u hu c hm => by
    have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega
  have hX2_rem_notM2a : ∀ u ∈ X2_rem, ∀ c : Fin 3, ¬ isMatched F2a c u := by
    intro u hu c hm
    by_cases hc : c = 1
    · subst hc
      rcases h2a_only u hm with h1 | hX3 | hA0 | hA1
      · exact hX2_rem_notM u hu 1 h1
      · exact Finset.disjoint_left.mp (hA_disj 2 3 (by decide)) (hX_sub_A 2 (mem_filter.mp hu).1) (hX_sub_A 3 (mem_filter.mp hX3).1)
      · exact Finset.disjoint_left.mp (hA_disj 2 0 (by decide)) (hX_sub_A 2 (mem_filter.mp hu).1) hA0
      · exact Finset.disjoint_left.mp (hA_disj 2 1 (by decide)) (hX_sub_A 2 (mem_filter.mp hu).1) hA1
    · exact hX2_rem_notM u hu c ((h2a_other c u hc).mp hm)
  have h2b_card : X2_rem.card ≤ ((A 1).filter (fun v => ¬ isMatched F2a 2 v)).card +
                                ((A 0).filter (fun v => ¬ isMatched F2a 2 v)).card := by
    by_cases hne : X2_rem.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hA1_all : (A 1).filter (fun v => ¬ isMatched F2a 2 v) = A 1 :=
        filter_true_of_mem fun v hv hm =>
          hF1_M2_X2 ⟨x0, by simpa [X, A] using (mem_filter.mp hx0).1, (mem_filter.mp hx0).2⟩ v (hA_only 1 v hv).1 ((h2a_other 2 v (by decide)).mp hm)
      have hA0_all : (A 0).filter (fun v => ¬ isMatched F2a 2 v) = A 0 :=
        filter_true_of_mem fun v hv hm =>
          hF1_M2_noB0 v (hA_only 0 v hv).1 ((h2a_other 2 v (by decide)).mp hm)
      rw [hA1_all, hA0_all, add_comm]
      exact le_trans (card_filter_le _ _) hX2_le_A01
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  obtain ⟨F2, h2b_mono, h2b_cov, h2b_other, h2b_only, h2b_edges, h2b_noA0, h2b_allA1⟩ :=
    matchIntoTwo F2a 2 X2_rem (A 1) (A 0)
      (disjoint_of_subset_left ((filter_subset _ _).trans (hX_sub_A 2)) (hA_disj 2 1 (by decide)))
      (disjoint_of_subset_left ((filter_subset _ _).trans (hX_sub_A 2)) (hA_disj 2 0 (by decide)))
      (hA_disj 1 0 (by decide))
      (fun u hu v hv => hnot_in_H_A_nonBi 2 u (hX_sub_A 2 (mem_filter.mp hu).1) v ((hA_only 1 v hv).2 2 (by decide)))
      (fun u hu v hv => hnot_in_H_A_nonBi 2 u (hX_sub_A 2 (mem_filter.mp hu).1) v ((hA_only 0 v hv).2 2 (by decide)))
      (fun u hu => (hA_only 2 u (hX_sub_A 2 (mem_filter.mp hu).1)).2 3 (by decide))
      (fun v hv => (hA_only 1 v hv).2 3 (by decide))
      (fun v hv => (hA_only 0 v hv).2 3 (by decide))
      (fun u hu => hX2_rem_notM2a u hu 2)
      (fun u hu _ _ c' he => hX2_rem_notM2a u hu c' ⟨_, he, by simp⟩)
      (fun u hu _ _ c' he => hX2_rem_notM2a u hu c' ⟨_, he, by simp⟩)
      h2b_card
  have hF2_mono1 : ∀ c v, isMatched F1 c v → isMatched F2 c v := fun c v h => h2b_mono c v (h2a_mono c v h)
  have hF2_covX3 : ∀ v ∈ X 3, 1 ≤ cov F2 v := by
    intro v hv
    by_cases hc : cov F1 v = 0
    · exact cov_ge_of_isMatched_one 1 (h2b_mono 1 v (h2a_cov v (mem_filter.mpr ⟨hv, hc⟩)))
    · have : cov F1 v ≤ cov F2 v := card_le_card fun c hc' =>
        mem_filter.mpr ⟨mem_univ _, hF2_mono1 c v (mem_filter.mp hc').2⟩
      omega
  have hF2_covX2 : ∀ v ∈ X 2, 1 ≤ cov F2 v := by
    intro v hv
    by_cases hc : cov F1 v = 0
    · exact cov_ge_of_isMatched_one 2 (h2b_cov v (mem_filter.mpr ⟨hv, hc⟩))
    · have : cov F1 v ≤ cov F2 v := card_le_card fun c hc' =>
        mem_filter.mpr ⟨mem_univ _, hF2_mono1 c v (mem_filter.mp hc').2⟩
      omega
  -- =========================================================================
  -- STEP 3a: Pair min(|U0|, |U1|) vertices of U0 with U1 in M 1 -> F3
  -- =========================================================================
  let U0 := (X 0).filter (fun v => cov F2 v = 0)
  let U1 := (X 1).filter (fun v => cov F2 v = 0)
  have hU0_notM : ∀ u ∈ U0, ∀ c : Fin 3, ¬ isMatched F2 c u := fun u hu c hm => by
    have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hu).2; omega
  have hU1_notM : ∀ v ∈ U1, ∀ c : Fin 3, ¬ isMatched F2 c v := fun v hv c hm => by
    have := cov_ge_of_isMatched_one c hm; have := (mem_filter.mp hv).2; omega
  let k := min U0.card U1.card
  obtain ⟨U0p, hU0p_sub, hU0p_card⟩ := exists_subset_card_eq (Nat.min_le_left U0.card U1.card)
  have hU1_filt : U1.filter (fun v => ¬ isMatched F2 1 v) = U1 :=
    filter_true_of_mem fun v hv => hU1_notM v hv 1
  obtain ⟨F3, h3_mono, h3_covU0p, h3_other, h3_only, h3_edges, h3_remU1⟩ :=
    matchInto F2 1 U0p U1
      ((hA_disj 0 1 (by decide)).mono (hU0p_sub.trans ((filter_subset _ _).trans (hX_sub_A 0)))
        ((filter_subset _ _).trans (hX_sub_A 1)))
      (fun u hu v hv => hnot_in_H_A_nonBi 0 u (hX_sub_A 0 (mem_filter.mp (hU0p_sub hu)).1) v
        ((hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).2 0 (by decide)))
      (fun u hu => (hA_only 0 u (hX_sub_A 0 (mem_filter.mp (hU0p_sub hu)).1)).2 2 (by decide))
      (fun v hv => (hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).2 2 (by decide))
      (fun u hu => hU0_notM u (hU0p_sub hu) 1)
      (fun u hu _ _ c' he => hU0_notM u (hU0p_sub hu) c' ⟨_, he, by simp⟩)
      (by rw [hU1_filt, hU0p_card]; exact Nat.min_le_right _ _)
  let R0 := U0 \ U0p
  let R1 := U1.filter (fun v => ¬ isMatched F3 1 v)
  have hR0_card : R0.card + k = U0.card := by
    rw [show k = U0p.card from hU0p_card.symm]; exact card_sdiff_add_card_eq_card hU0p_sub
  have hR1_card : R1.card + k = U1.card := by
    rw [hU1_filt, hU0p_card] at h3_remU1; exact h3_remU1
  have hR0_notM : ∀ u ∈ R0, ∀ c : Fin 3, ¬ isMatched F3 c u := by
    intro u hu c hm
    by_cases hc : c = 1
    · subst hc
      rcases h3_only u hm with h2 | hU0p | hU1
      · exact hU0_notM u (mem_sdiff.mp hu).1 1 h2
      · exact (mem_sdiff.mp hu).2 hU0p
      · exact Finset.disjoint_left.mp (hA_disj 0 1 (by decide))
          (hX_sub_A 0 (mem_filter.mp (mem_sdiff.mp hu).1).1) (hX_sub_A 1 (mem_filter.mp hU1).1)
    · exact hU0_notM u (mem_sdiff.mp hu).1 c ((h3_other c u hc).mp hm)
  have hR1_notM : ∀ v ∈ R1, ∀ c : Fin 3, ¬ isMatched F3 c v := by
    intro v hv c hm
    by_cases hc : c = 1
    · subst hc; exact (mem_filter.mp hv).2 hm
    · exact hU1_notM v (mem_filter.mp hv).1 c ((h3_other c v hc).mp hm)
  -- Helper: any extension F' of F3 that covers R0 and R1 finishes the whole theorem!
  have hfinish : ∀ F' : MatchFamily H_large S,
      (∀ c v, isMatched F3 c v → isMatched F' c v) →
      (∀ u ∈ R0, 1 ≤ cov F' u) →
      (∀ v ∈ R1, 1 ≤ cov F' v) →
      ∃ F : MatchFamily H_large S,
        ∀ v : Fin n, 3 ≤ (∑ E ∈ H_large.filter (fun E => v ∈ E), (E.card - 1)) + cov F v := by
    intro F' hF'_mono hR0cov hR1cov
    have hmono2 : ∀ c v, isMatched F2 c v → isMatched F' c v := fun c v h => hF'_mono c v (h3_mono c v h)
    have hcov2_le : ∀ v, cov F2 v ≤ cov F' v := fun v =>
      card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, hmono2 c v (mem_filter.mp hc).2⟩
    refine ⟨F', hcov_suff F' (fun v hv c => hmono2 c v (hF2_mono1 c v (hF1_Z v hv c))) ?_⟩
    intro i v hv
    fin_cases i
    · by_cases h0 : cov F2 v = 0
      · have hvU0 : v ∈ U0 := mem_filter.mpr ⟨hv, h0⟩
        by_cases hvp : v ∈ U0p
        · exact cov_ge_of_isMatched_one 1 (hF'_mono 1 v (h3_covU0p v hvp))
        · exact hR0cov v (mem_sdiff.mpr ⟨hvU0, hvp⟩)
      · have := hcov2_le v; omega
    · by_cases h0 : cov F2 v = 0
      · have hvU1 : v ∈ U1 := mem_filter.mpr ⟨hv, h0⟩
        by_cases hm3 : isMatched F3 1 v
        · exact cov_ge_of_isMatched_one 1 (hF'_mono 1 v hm3)
        · exact hR1cov v (mem_filter.mpr ⟨hvU1, hm3⟩)
      · have := hcov2_le v; omega
    · exact le_trans (hF2_covX2 v hv) (hcov2_le v)
    · exact le_trans (hF2_covX3 v hv) (hcov2_le v)
  -- =========================================================================
  -- STEP 3b: Finish R0 (if R0 ≠ ∅) or R1 (if R1 ≠ ∅)
  -- =========================================================================
  by_cases hR0ne : R0.Nonempty
  · have hR1eq : R1 = ∅ := card_eq_zero.mp (by have := card_pos.mpr hR0ne; dsimp only [k] at hR0_card hR1_card; omega)
    let P1 := (B 1 ∪ B 3) \ (B 0 ∪ B 2)
    have hU0ne : U0.Nonempty := hR0ne.mono sdiff_subset
    -- Since U0 ≠ ∅, some v ∈ A 0 is free in F2a color 1, so Step 2a touched 0 vertices of A 1 (hence B 1) in M 1!
    have hB1_free_F2 : ∀ v ∈ B 1, ¬ isMatched F2 1 v := by
      intro v hv1 hm
      have hm2a : isMatched F2a 1 v := (h2b_other 1 v (by decide)).mp hm
      rcases h2a_only v hm2a with h1 | hX3 | hA0 | hA1
      · exact hF1_M1_noB1 v hv1 h1
      · exact (hA_only 3 v (hX_sub_A 3 (mem_filter.mp hX3).1)).2 1 (by decide) hv1
      · exact (hA_only 0 v hA0).2 1 (by decide) hv1
      · obtain ⟨u0, hu0⟩ := hU0ne
        have hu0_free2a : ¬ isMatched F2a 1 u0 := fun h => hU0_notM u0 hu0 1 (h2b_mono 1 u0 h)
        exact hF1_M1_noB1 v hv1 ((h2a_noA1 ⟨u0, hX_sub_A 0 (mem_filter.mp hu0).1, hu0_free2a⟩ v hA1).mp hm2a)
    -- Every matched vertex of B 1 \ B 2 in F3 color 1 is in U1!
    have hB1m2_free_card : (B 1 \ B 2).card - U1.card ≤ (P1.filter (fun v => ¬ isMatched F3 1 v)).card := by
      have hsub1 : (B 1 \ B 2) \ U1 ⊆ P1.filter (fun v => ¬ isMatched F3 1 v) := by
        intro v hv
        obtain ⟨hv12, hvU1⟩ := mem_sdiff.mp hv
        obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv12
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hv1,
          by simp [Finset.disjoint_right.mp h01 hv1, hv2]⟩, fun hm => ?_⟩
        rcases h3_only v hm with h2 | hU0p | hU1
        · exact hB1_free_F2 v hv1 h2
        · exact (hA_only 0 v (hX_sub_A 0 (mem_filter.mp (hU0p_sub hU0p)).1)).2 1 (by decide) hv1
        · exact hvU1 hU1
      have hU1_sub : U1 ⊆ B 1 \ B 2 := fun v hv =>
        mem_sdiff.mpr ⟨(hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).1,
          (hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).2 2 (by decide)⟩
      calc (B 1 \ B 2).card - U1.card = ((B 1 \ B 2) \ U1).card := (card_sdiff_of_subset hU1_sub).symm
        _ ≤ (P1.filter (fun v => ¬ isMatched F3 1 v)).card := card_le_card hsub1
    -- Match R0a (of size min |R0| |free(P1)|) into P1 in color 1
    let t := min R0.card (P1.filter (fun v => ¬ isMatched F3 1 v)).card
    obtain ⟨R0a, hR0a_sub, hR0a_card⟩ := exists_subset_card_eq (Nat.min_le_left R0.card (P1.filter (fun v => ¬ isMatched F3 1 v)).card)
    obtain ⟨F4, h4_mono, h4_cov, h4_other, h4_only, _, h4_rem⟩ :=
      matchInto F3 1 R0a P1
        (disjoint_left.mpr fun u hu hP1 => (mem_sdiff.mp hP1).2 (mem_union_left _ (hA_only 0 u (hX_sub_A 0 (mem_filter.mp (mem_sdiff.mp (hR0a_sub hu)).1).1)).1))
        (fun u hu v hv => hnot_in_H_A_nonBi 0 u (hX_sub_A 0 (mem_filter.mp (mem_sdiff.mp (hR0a_sub hu)).1).1) v
          (fun h0 => (mem_sdiff.mp hv).2 (mem_union_left _ h0)))
        (fun u hu => (hA_only 0 u (hX_sub_A 0 (mem_filter.mp (mem_sdiff.mp (hR0a_sub hu)).1).1)).2 2 (by decide))
        (fun v hv h2 => (mem_sdiff.mp hv).2 (mem_union_right _ h2))
        (fun u hu => hR0_notM u (hR0a_sub hu) 1)
        (fun u hu _ _ c' he => hR0_notM u (hR0a_sub hu) c' ⟨_, he, by simp⟩)
        (by rw [hR0a_card]; exact Nat.min_le_right _ _)
    let R0b := R0 \ R0a
    by_cases hR0b_emp : R0b = ∅
    · refine hfinish F4 h4_mono ?_ (by rw [hR1eq]; simp)
      intro u hu
      have hu' : u ∈ R0a := by by_contra h; exact notMem_empty u (hR0b_emp ▸ mem_sdiff.mpr ⟨hu, h⟩)
      exact cov_ge_of_isMatched_one 1 (h4_cov u hu')
    · -- R0b is nonempty! Show |R0b| = 1, |U0| = 3, |B1 \ B2| = 2, X3_rem = ∅, X2_rem = ∅,
      -- and find free w ∈ (B 1 ∪ B 2) \ (B 0 ∪ B 3) in M 2!
      have hR0b_pos : 0 < R0b.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hR0b_emp)
      have hR0ab : R0b.card + R0a.card = R0.card := card_sdiff_add_card_eq_card hR0a_sub
      have hU0_le3 : U0.card ≤ 3 := by
        obtain ⟨u0, hu0⟩ := hU0ne
        have hB0_3 : (B 0).card = 3 := by
          have hx := (mem_filter.mp hu0).1; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty u0 hx).elim
        calc U0.card ≤ (B 0).card := card_le_card fun v hv => (hA_only 0 v (hX_sub_A 0 (mem_filter.mp hv).1)).1
          _ = 3 := hB0_3
      have hU0_eq3 : U0.card = 3 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hB1m2_eq2 : (B 1 \ B 2).card = 2 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hR0b_eq1 : R0b.card = 1 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hP1free_eq : (P1.filter (fun v => ¬ isMatched F3 1 v)).card = (B 1 \ B 2).card - U1.card := by
        dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      obtain ⟨u_last, hR0b_eq⟩ := card_eq_one.mp hR0b_eq1
      have hul_R0 : u_last ∈ R0 := (mem_sdiff.mp (hR0b_eq ▸ mem_singleton_self u_last)).1
      have hul_notR0a : u_last ∉ R0a := (mem_sdiff.mp (hR0b_eq ▸ mem_singleton_self u_last)).2
      have hB0_3 : (B 0).card = 3 := by
        obtain ⟨u0, hu0⟩ := hU0ne
        have hx := (mem_filter.mp hu0).1; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty u0 hx).elim
      have hU0_eq_A0 : U0 = A 0 := eq_of_subset_of_card_le ((filter_subset _ _).trans (hX_sub_A 0)) (by
        have : (A 0).card ≤ (B 0).card := card_le_card sdiff_subset; omega)
      have hA0_eq_B0 : A 0 = B 0 := eq_of_subset_of_card_le sdiff_subset (by rw [← hU0_eq_A0]; omega)
      have h02_disj : Disjoint (B 0) (B 2) := disjoint_left.mpr fun v hv0 =>
        (hA_only 0 v (hA0_eq_B0.symm ▸ hv0)).2 2 (by decide)
      have h03_disj : Disjoint (B 0) (B 3) := disjoint_left.mpr fun v hv0 =>
        (hA_only 0 v (hA0_eq_B0.symm ▸ hv0)).2 3 (by decide)
      -- Since ALL of A 0 = U0 is free in F2a color 1, Step 2a had X3_rem = ∅!
      have hX3_rem_emp : X3_rem = ∅ :=
        h2a_allA0 (fun v hv h => hU0_notM v (hU0_eq_A0.symm ▸ hv) 1 (h2b_mono 1 v h)) (card_pos.mp hA0_pos)
      -- Therefore ALL vertices of B 3 \ (B 1 ∪ B 2) are matched in F1 color 1!
      have hB3m12_all_F1 : ∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v := by
        intro v hv
        by_contra hnot
        have hvP1 : v ∈ P1 := mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hv).1, by
          simp only [mem_union, not_or]
          exact ⟨Finset.disjoint_right.mp h03_disj (mem_sdiff.mp hv).1, (not_or.mp (by simpa [mem_union] using (mem_sdiff.mp hv).2)).2⟩⟩
        have hvnotB1 : v ∉ B 1 := (not_or.mp (by simpa [mem_union] using (mem_sdiff.mp hv).2)).1
        have hvfree3 : ¬ isMatched F3 1 v := by
          intro hm3
          rcases h3_only v hm3 with hm2 | hU0p | hU1
          · have hm2a := (h2b_other 1 v (by decide)).mp hm2
            obtain ⟨e, he, hve⟩ := hm2a
            rcases h2a_edges 1 e he with h1 | ⟨_, u, hu, _, _, _⟩
            · exact hnot ⟨e, h1, hve⟩
            · rw [hX3_rem_emp] at hu; exact notMem_empty u hu
          · exact Finset.disjoint_left.mp h03_disj (hA_only 0 v (hX_sub_A 0 (mem_filter.mp (hU0p_sub hU0p)).1)).1 (mem_sdiff.mp hv).1
          · exact hvnotB1 (hA_only 1 v (hX_sub_A 1 (mem_filter.mp hU1).1)).1
        have hsub : insert v ((B 1 \ B 2) \ U1) ⊆ P1.filter (fun x => ¬ isMatched F3 1 x) := by
          refine insert_subset (mem_filter.mpr ⟨hvP1, hvfree3⟩) ?_
          intro x hx
          obtain ⟨hx12, hxU1⟩ := mem_sdiff.mp hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx12
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hx1,
            by simp [Finset.disjoint_right.mp h01 hx1, hx2]⟩, fun hm => ?_⟩
          rcases h3_only x hm with h2 | hU0p | hU1
          · exact hB1_free_F2 x hx1 h2
          · exact (hA_only 0 x (hX_sub_A 0 (mem_filter.mp (hU0p_sub hU0p)).1)).2 1 (by decide) hx1
          · exact hxU1 hU1
        have hvnot : v ∉ (B 1 \ B 2) \ U1 := fun h => hvnotB1 (mem_sdiff.mp (mem_sdiff.mp h).1).1
        have hU1_sub : U1 ⊆ B 1 \ B 2 := fun x hx =>
          mem_sdiff.mpr ⟨(hA_only 1 x (hX_sub_A 1 (mem_filter.mp hx).1)).1,
            (hA_only 1 x (hX_sub_A 1 (mem_filter.mp hx).1)).2 2 (by decide)⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hvnot, card_sdiff_of_subset hU1_sub] at hc
        omega
      -- Since |B 1 \ B 2| = 2 and |B 1| ≥ 3, (B 1 ∩ B 2).Nonempty!
      have h12_ne : (B 1 ∩ B 2).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (B 1) (B 2); have := hB3 1; omega)
      -- By hF1_M1_kill_X2, ALL of X 2 was ALREADY covered in F1, so X2_rem = ∅!
      have hX2_rem_emp : X2_rem = ∅ := filter_eq_empty_iff.mpr fun x hx h0 => by
        have := hF1_M1_kill_X2 hB3m12_all_F1 h12_ne x hx; omega
      -- Therefore M 2 in F4 equals M 2 in F1!
      have hM2_same : ∀ v, isMatched F4 2 v ↔ isMatched F1 2 v := by
        intro v
        rw [h4_other 2 v (by decide), h3_other 2 v (by decide)]
        constructor
        · intro hm2
          obtain ⟨e, he, hve⟩ := hm2
          rcases h2b_edges 2 e he with h2a | ⟨_, u, hu, _, _, _⟩
          · exact (h2a_other 2 v (by decide)).mp ⟨e, h2a, hve⟩
          · rw [hX2_rem_emp] at hu; exact (notMem_empty u hu).elim
        · exact hF2_mono1 2 v
      -- Now (B 1 ∪ B 2) \ B 3 has size ≥ 3, while F1 matched ≤ 2 non-Z vertices in M 2!
      let C2 := (B 1 ∪ B 2) \ B 3
      have hC2_card : 3 ≤ C2.card := by
        have heq : C2 = (B 1 \ B 3) ∪ (B 2 \ B 3) := union_sdiff_distrib (B 1) (B 2) (B 3)
        have hcu := card_union_add_card_inter (B 1 \ B 3) (B 2 \ B 3)
        have hinter : ((B 1 \ B 3) ∩ (B 2 \ B 3)).card ≤ (B 1 ∩ B 2).card :=
          card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_sdiff.mp (mem_inter.mp hx).2).1⟩
        have := hBlin 1 2 (by decide)
        rw [heq]; omega
      have hC2_sub_nonZ : C2 ⊆ univ \ Z := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hZ => by
        rcases mem_union.mp (mem_sdiff.mp hv).1 with h1 | h2
        · exact hZ_notB v hZ 1 h1
        · exact hZ_notB v hZ 2 h2⟩
      have hfree_pos : 0 < (C2.filter (fun v => ¬ isMatched F1 2 v)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := C2) (p := fun v => isMatched F1 2 v)
        have h2 : (C2.filter (fun v => isMatched F1 2 v)).card ≤ ((univ \ Z).filter (fun v => isMatched F1 2 v)).card :=
          card_le_card (filter_subset_filter _ hC2_sub_nonZ)
        dsimp only [Z] at h2; omega
      obtain ⟨w, hw⟩ := card_pos.mp hfree_pos
      have hwC2 : w ∈ C2 := (mem_filter.mp hw).1
      have hw_free4 : ¬ isMatched F4 2 w := fun hm => (mem_filter.mp hw).2 ((hM2_same w).mp hm)
      have hw_notB0 : w ∉ B 0 := fun h0 => by
        rcases mem_union.mp (mem_sdiff.mp hwC2).1 with h1 | h2
        · exact Finset.disjoint_left.mp h01 h0 h1
        · exact Finset.disjoint_left.mp h02_disj h0 h2
      have hul_A0 : u_last ∈ A 0 := hX_sub_A 0 (mem_filter.mp (mem_sdiff.mp hul_R0).1).1
      have hul_free4 : ∀ c : Fin 3, ¬ isMatched F4 c u_last := by
        intro c hm
        by_cases hc : c = 1
        · subst hc
          rcases h4_only u_last hm with h3 | hR0a | hP1
          · exact hR0_notM u_last hul_R0 1 h3
          · exact hul_notR0a hR0a
          · exact (mem_sdiff.mp hP1).2 (mem_union_left _ (hA_only 0 u_last hul_A0).1)
        · exact hR0_notM u_last hul_R0 c ((h4_other c u_last hc).mp hm)
      let F5 := addEdge F4 2 u_last w
        (fun h => hw_notB0 (h ▸ (hA_only 0 u_last hul_A0).1))
        (hnot_in_H_A_nonBi 0 u_last hul_A0 w hw_notB0)
        ((hA_only 0 u_last hul_A0).2 3 (by decide))
        (mem_sdiff.mp hwC2).2
        (hul_free4 2) hw_free4
        (fun c' he => hul_free4 c' ⟨_, he, by simp⟩)
      refine hfinish F5 (fun c v h => (isMatched_addEdge_iff ..).mpr (Or.inl (h4_mono c v h))) ?_ (by rw [hR1eq]; simp)
      intro u hu
      by_cases hua : u ∈ R0a
      · exact cov_ge_of_isMatched_one 1 ((isMatched_addEdge_iff ..).mpr (Or.inl (h4_cov u hua)))
      · have heq : u = u_last := mem_singleton.mp (hR0b_eq ▸ mem_sdiff.mpr ⟨hu, hua⟩)
        subst heq
        exact cov_ge_of_isMatched_one 2 ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
  · -- R0 = ∅!
    have hR0eq : R0 = ∅ := not_nonempty_iff_eq_empty.mp hR0ne
    by_cases hR1ne : R1.Nonempty
    · -- Symmetric case: R1 ≠ ∅ (and R0 = ∅, so U0p = U0, k = |U0| < |U1|)
      let P2 := (B 0 ∪ B 2) \ (B 1 ∪ B 3)
      have hU1ne : U1.Nonempty := hR1ne.mono (filter_subset _ _)
      -- Since U1 ≠ ∅, some v ∈ A 1 is free in F2 color 2, so Step 2b touched 0 vertices of A 0 (hence B 0) in M 2!
      have hB0_free_F2 : ∀ v ∈ B 0, ¬ isMatched F2 2 v := by
        intro v hv0 hm
        rcases h2b_only v hm with h2a | hX2 | hA1 | hA0
        · exact hF1_M2_noB0 v hv0 ((h2a_other 2 v (by decide)).mp h2a)
        · exact (hA_only 2 v (hX_sub_A 2 (mem_filter.mp hX2).1)).2 0 (by decide) hv0
        · exact (hA_only 1 v hA1).2 0 (by decide) hv0
        · obtain ⟨u1, hu1⟩ := hU1ne
          have h2a := (h2b_noA0 ⟨u1, hX_sub_A 1 (mem_filter.mp hu1).1, hU1_notM u1 hu1 2⟩ v hA0).mp hm
          exact hF1_M2_noB0 v hv0 ((h2a_other 2 v (by decide)).mp h2a)
      have hB0_free_F3 : ∀ v ∈ B 0, ¬ isMatched F3 2 v := fun v hv0 hm =>
        hB0_free_F2 v hv0 ((h3_other 2 v (by decide)).mp hm)
      have hB0m3_free_card : (B 0 \ B 3).card ≤ (P2.filter (fun v => ¬ isMatched F3 2 v)).card := by
        apply card_le_card
        intro v hv
        obtain ⟨hv0, hv3⟩ := mem_sdiff.mp hv
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hv0,
          by simp [Finset.disjoint_left.mp h01 hv0, hv3]⟩, hB0_free_F3 v hv0⟩
      -- Match R1a (of size min |R1| |free(P2)|) into P2 in color 2
      let t := min R1.card (P2.filter (fun v => ¬ isMatched F3 2 v)).card
      obtain ⟨R1a, hR1a_sub, hR1a_card⟩ := exists_subset_card_eq (Nat.min_le_left R1.card (P2.filter (fun v => ¬ isMatched F3 2 v)).card)
      obtain ⟨F4, h4_mono, h4_cov, h4_other, h4_only, _, _⟩ :=
        matchInto F3 2 R1a P2
          (disjoint_left.mpr fun u hu hP2 => (mem_sdiff.mp hP2).2 (mem_union_left _ (hA_only 1 u (hX_sub_A 1 (mem_filter.mp (mem_filter.mp (hR1a_sub hu)).1).1)).1))
          (fun u hu v hv => hnot_in_H_A_nonBi 1 u (hX_sub_A 1 (mem_filter.mp (mem_filter.mp (hR1a_sub hu)).1).1) v
            (fun h1 => (mem_sdiff.mp hv).2 (mem_union_left _ h1)))
          (fun u hu => (hA_only 1 u (hX_sub_A 1 (mem_filter.mp (mem_filter.mp (hR1a_sub hu)).1).1)).2 3 (by decide))
          (fun v hv h3 => (mem_sdiff.mp hv).2 (mem_union_right _ h3))
          (fun u hu => hR1_notM u (hR1a_sub hu) 2)
          (fun u hu _ _ c' he => hR1_notM u (hR1a_sub hu) c' ⟨_, he, by simp⟩)
          (by rw [hR1a_card]; exact Nat.min_le_right _ _)
      let R1b := R1 \ R1a
      by_cases hR1b_emp : R1b = ∅
      · refine hfinish F4 h4_mono (by rw [hR0eq]; simp) ?_
        intro v hv
        have hv' : v ∈ R1a := by by_contra h; exact notMem_empty v (hR1b_emp ▸ mem_sdiff.mpr ⟨hv, h⟩)
        exact cov_ge_of_isMatched_one 2 (h4_cov v hv')
      · -- R1b nonempty! Forces |U1| = 3, U0 = ∅, |B0 \ B3| = 2, X2_rem = ∅, X3_rem = ∅!
        have hR1b_pos : 0 < R1b.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hR1b_emp)
        have hR1ab : R1b.card + R1a.card = R1.card := card_sdiff_add_card_eq_card hR1a_sub
        have hU1_le3 : U1.card ≤ 3 := by
          obtain ⟨u1, hu1⟩ := hU1ne
          have hB1_3 : (B 1).card = 3 := by
            have hx := (mem_filter.mp hu1).1; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty u1 hx).elim
          calc U1.card ≤ (B 1).card := card_le_card fun v hv => (hA_only 1 v (hX_sub_A 1 (mem_filter.mp hv).1)).1
            _ = 3 := hB1_3
        have hU1_eq3 : U1.card = 3 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hU0_eq0 : U0.card = 0 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hU0p_emp : U0p = ∅ := card_eq_zero.mp (by omega)
        have hB0m3_eq2 : (B 0 \ B 3).card = 2 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hR1b_eq1 : R1b.card = 1 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hP2free_eq : (P2.filter (fun v => ¬ isMatched F3 2 v)).card = (B 0 \ B 3).card := by
          dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        obtain ⟨v_last, hR1b_eq⟩ := card_eq_one.mp hR1b_eq1
        have hvl_R1 : v_last ∈ R1 := (mem_sdiff.mp (hR1b_eq ▸ mem_singleton_self v_last)).1
        have hvl_notR1a : v_last ∉ R1a := (mem_sdiff.mp (hR1b_eq ▸ mem_singleton_self v_last)).2
        have hB1_3 : (B 1).card = 3 := by
          obtain ⟨u1, hu1⟩ := hU1ne
          have hx := (mem_filter.mp hu1).1; dsimp only [X] at hx; split_ifs at hx with h; exact h; exact (notMem_empty u1 hx).elim
        have hU1_eq_A1 : U1 = A 1 := eq_of_subset_of_card_le ((filter_subset _ _).trans (hX_sub_A 1)) (by
          have : (A 1).card ≤ (B 1).card := card_le_card sdiff_subset; omega)
        have hA1_eq_B1 : A 1 = B 1 := eq_of_subset_of_card_le sdiff_subset (by rw [← hU1_eq_A1]; omega)
        have h12_disj : Disjoint (B 1) (B 2) := disjoint_left.mpr fun v hv1 =>
          (hA_only 1 v (hA1_eq_B1.symm ▸ hv1)).2 2 (by decide)
        have h13_disj : Disjoint (B 1) (B 3) := disjoint_left.mpr fun v hv1 =>
          (hA_only 1 v (hA1_eq_B1.symm ▸ hv1)).2 3 (by decide)
        -- Since ALL of A 1 = U1 is free in F2 color 2, Step 2b had X2_rem = ∅!
        have hX2_rem_emp : X2_rem = ∅ :=
          h2b_allA1 (fun v hv => hU1_notM v (hU1_eq_A1.symm ▸ hv) 2) (card_pos.mp hA1_pos)
        -- Therefore ALL vertices of B 2 \ (B 0 ∪ B 3) are matched in F1 color 2!
        have hB2m03_all_F1 : ∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v := by
          intro v hv
          by_contra hnot
          have hvP2 : v ∈ P2 := mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hv).1, by
            simp only [mem_union, not_or]
            exact ⟨Finset.disjoint_right.mp h12_disj (mem_sdiff.mp hv).1, (not_or.mp (by simpa [mem_union] using (mem_sdiff.mp hv).2)).2⟩⟩
          have hvnotB0 : v ∉ B 0 := (not_or.mp (by simpa [mem_union] using (mem_sdiff.mp hv).2)).1
          have hvfree3 : ¬ isMatched F3 2 v := by
            intro hm3
            have hm2 := (h3_other 2 v (by decide)).mp hm3
            obtain ⟨e, he, hve⟩ := hm2
            rcases h2b_edges 2 e he with h2a | ⟨_, u, hu, _, _, _⟩
            · exact hnot ((h2a_other 2 v (by decide)).mp ⟨e, h2a, hve⟩)
            · rw [hX2_rem_emp] at hu; exact notMem_empty u hu
          have hsub : insert v (B 0 \ B 3) ⊆ P2.filter (fun x => ¬ isMatched F3 2 x) := by
            refine insert_subset (mem_filter.mpr ⟨hvP2, hvfree3⟩) ?_
            intro x hx
            obtain ⟨hx0, hx3⟩ := mem_sdiff.mp hx
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hx0,
              by simp [Finset.disjoint_left.mp h01 hx0, hx3]⟩, hB0_free_F3 x hx0⟩
          have hvnot : v ∉ B 0 \ B 3 := fun h => hvnotB0 (mem_sdiff.mp h).1
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hvnot] at hc
          omega
        -- Since |B 0 \ B 3| = 2 and |B 0| ≥ 3, (B 0 ∩ B 3).Nonempty!
        have h03_ne : (B 0 ∩ B 3).Nonempty := card_pos.mp (by
          have := card_sdiff_add_card_inter (B 0) (B 3); have := hB3 0; omega)
        -- By hF1_M2_kill_X3, ALL of X 3 was ALREADY covered in F1, so X3_rem = ∅!
        have hX3_rem_emp : X3_rem = ∅ := filter_eq_empty_iff.mpr fun x hx h0 => by
          have := hF1_M2_kill_X3 hB2m03_all_F1 h03_ne x hx; omega
        -- Therefore M 1 in F4 equals M 1 in F1 (since X3_rem = ∅ and U0p = ∅)!
        have hM1_same : ∀ v, isMatched F4 1 v ↔ isMatched F1 1 v := by
          intro v
          rw [h4_other 1 v (by decide)]
          constructor
          · intro hm3
            obtain ⟨e, he, hve⟩ := hm3
            rcases h3_edges 1 e he with h2 | ⟨_, u, hu, _, _, _⟩
            · have hm2a := (h2b_other 1 v (by decide)).mp ⟨e, h2, hve⟩
              obtain ⟨e', he', hve'⟩ := hm2a
              rcases h2a_edges 1 e' he' with h1 | ⟨_, u, hu, _, _, _⟩
              · exact ⟨e', h1, hve'⟩
              · rw [hX3_rem_emp] at hu; exact (notMem_empty u hu).elim
            · rw [hU0p_emp] at hu; exact (notMem_empty u hu).elim
          · exact fun h => h3_mono 1 v (hF2_mono1 1 v h)
        -- Now (B 0 ∪ B 3) \ B 2 has size ≥ 3, while F1 matched ≤ 2 non-Z vertices in M 1!
        let C1 := (B 0 ∪ B 3) \ B 2
        have hC1_card : 3 ≤ C1.card := by
          have heq : C1 = (B 0 \ B 2) ∪ (B 3 \ B 2) := union_sdiff_distrib (B 0) (B 3) (B 2)
          have hcu := card_union_add_card_inter (B 0 \ B 2) (B 3 \ B 2)
          have hinter : ((B 0 \ B 2) ∩ (B 3 \ B 2)).card ≤ (B 0 ∩ B 3).card :=
            card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_sdiff.mp (mem_inter.mp hx).2).1⟩
          have := hBlin 0 3 (by decide)
          rw [heq]; omega
        have hC1_sub_nonZ : C1 ⊆ univ \ Z := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hZ => by
          rcases mem_union.mp (mem_sdiff.mp hv).1 with h0 | h3
          · exact hZ_notB v hZ 0 h0
          · exact hZ_notB v hZ 3 h3⟩
        have hfree_pos : 0 < (C1.filter (fun v => ¬ isMatched F1 1 v)).card := by
          have h1 := Finset.card_filter_add_card_filter_not (s := C1) (p := fun v => isMatched F1 1 v)
          have h2 : (C1.filter (fun v => isMatched F1 1 v)).card ≤ ((univ \ Z).filter (fun v => isMatched F1 1 v)).card :=
            card_le_card (filter_subset_filter _ hC1_sub_nonZ)
          dsimp only [Z] at h2; omega
        obtain ⟨w, hw⟩ := card_pos.mp hfree_pos
        have hwC1 : w ∈ C1 := (mem_filter.mp hw).1
        have hw_free4 : ¬ isMatched F4 1 w := fun hm => (mem_filter.mp hw).2 ((hM1_same w).mp hm)
        have hw_notB1 : w ∉ B 1 := fun h1 => by
          rcases mem_union.mp (mem_sdiff.mp hwC1).1 with h0 | h3
          · exact Finset.disjoint_left.mp h01 h0 h1
          · exact Finset.disjoint_left.mp h13_disj h1 h3
        have hvl_A1 : v_last ∈ A 1 := hX_sub_A 1 (mem_filter.mp (mem_filter.mp hvl_R1).1).1
        have hvl_free4 : ∀ c : Fin 3, ¬ isMatched F4 c v_last := by
          intro c hm
          by_cases hc : c = 2
          · subst hc
            rcases h4_only v_last hm with h3 | hR1a | hP2
            · exact hR1_notM v_last hvl_R1 2 h3
            · exact hvl_notR1a hR1a
            · exact (mem_sdiff.mp hP2).2 (mem_union_left _ (hA_only 1 v_last hvl_A1).1)
          · exact hR1_notM v_last hvl_R1 c ((h4_other c v_last hc).mp hm)
        let F5 := addEdge F4 1 v_last w
          (fun h => hw_notB1 (h ▸ (hA_only 1 v_last hvl_A1).1))
          (hnot_in_H_A_nonBi 1 v_last hvl_A1 w hw_notB1)
          ((hA_only 1 v_last hvl_A1).2 2 (by decide))
          (mem_sdiff.mp hwC1).2
          (hvl_free4 1) hw_free4
          (fun c' he => hvl_free4 c' ⟨_, he, by simp⟩)
        refine hfinish F5 (fun c v h => (isMatched_addEdge_iff ..).mpr (Or.inl (h4_mono c v h))) (by rw [hR0eq]; simp) ?_
        intro v hv
        by_cases hva : v ∈ R1a
        · exact cov_ge_of_isMatched_one 2 ((isMatched_addEdge_iff ..).mpr (Or.inl (h4_cov v hva)))
        · have heq : v = v_last := mem_singleton.mp (hR1b_eq ▸ mem_sdiff.mpr ⟨hv, hva⟩)
          subst heq
          exact cov_ge_of_isMatched_one 1 ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    · -- Both R0 = ∅ and R1 = ∅: F3 already covers everything!
      have hR1eq : R1 = ∅ := not_nonempty_iff_eq_empty.mp hR1ne
      exact hfinish F3 (fun _ _ h => h) (by rw [hR0eq]; simp) (by rw [hR1eq]; simp)

end DisjointPairM3

end E19H2Proof

theorem OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H2 : OMA.R_Erdos19_erdos_19_R2_H1_R1.H2 := by
  intro n L b hsize hlin _hcov hcard4 hb hb3 _hmax _hdef _hn _hd
  open Finset in
  let H_large := L.filter (fun a => 3 ≤ a.card)
  obtain ⟨B0, B1, B2, B3, h01, h02, h03, h12, h13, h23, hHeq⟩ :=
    E19H2Proof.exists_four_of_card_eq_four hcard4
  let B : Fin 4 → Finset (Fin n) := ![B0, B1, B2, B3]
  have hBinj : Function.Injective B := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [B] at hij <;> first
      | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h12 hij).elim | exact (h12 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h23 hij).elim | exact (h23 hij.symm).elim
  have hHimg : (Finset.univ : Finset (Fin 4)).image B = H_large := by
    dsimp only [H_large]; rw [hHeq]; ext X
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [B]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hBmem : ∀ i : Fin 4, B i ∈ H_large := fun i => hHimg ▸ Finset.mem_image_of_mem B (Finset.mem_univ i)
  have hBL : ∀ i : Fin 4, B i ∈ L := fun i => (Finset.mem_filter.mp (hBmem i)).1
  have hB3 : ∀ i : Fin 4, 3 ≤ (B i).card := fun i => (Finset.mem_filter.mp (hBmem i)).2
  have hBlin : ∀ i j : Fin 4, i ≠ j → (B i ∩ B j).card ≤ 1 := fun i j hij =>
    hlin (B i) (hBL i) (B j) (hBL j) (fun h => hij (hBinj h))
  have hn5 : 5 ≤ n := by
    have h1 := E19H2Proof.card_sdiff_pair_ge (hB3 1) (hBlin 1 0 (by decide))
    have h2 : (B 0 ∪ B 1).card = (B 0).card + (B 1 \ B 0).card := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have h3 : (B 0 ∪ B 1).card ≤ n := by
      calc (B 0 ∪ B 1).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have := hB3 0; omega
  -- Split on whether any two large blocks are disjoint
  by_cases hdisj : ∃ i j : Fin 4, i ≠ j ∧ Disjoint (B i) (B j)
  · obtain ⟨i, j, hij, hBij⟩ := hdisj
    -- Find the two remaining indices k, l
    have hkl : ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      have hcard : ((Finset.univ : Finset (Fin 4)) \ {i, j}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
      obtain ⟨k, l, hkl, heq⟩ := Finset.card_eq_two.mp hcard
      have hk := Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self k {l})
      have hl := Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      exact ⟨k, l, hkl, hk.2.1, hk.2.2, hl.2.1, hl.2.2⟩
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := hkl
    let f : Fin 4 → Fin 4 := ![i, j, k, l]
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;> first
        | rfl | exact (hij hab).elim | exact (hij hab.symm).elim
        | exact (hkl hab).elim | exact (hkl hab.symm).elim
        | exact (hki hab).elim | exact (hki hab.symm).elim
        | exact (hkj hab).elim | exact (hkj hab.symm).elim
        | exact (hli hab).elim | exact (hli hab.symm).elim
        | exact (hlj hab).elim | exact (hlj hab.symm).elim
    let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    let B' : Fin 4 → Finset (Fin n) := B ∘ e
    have hB'inj : Function.Injective B' := hBinj.comp e.injective
    have hB'img : (Finset.univ : Finset (Fin 4)).image B' = H_large := by
      rw [← hHimg]; ext X; simp only [Finset.mem_image, Finset.mem_univ, true_and, B', Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by simpa using ha⟩⟩
    have he_app : ∀ a, e a = f a := fun a => Equiv.ofBijective_apply _ _ a
    have hB'01 : Disjoint (B' 0) (B' 1) := by
      dsimp only [B', Function.comp_apply]; rw [he_app 0, he_app 1]; exact hBij
    obtain ⟨F, hFcov⟩ := E19H2Proof.solve_disjoint_m3 B' hB'inj
      (fun a => hB3 (e a)) (fun a b hab => hBlin (e a) (e b) (fun h => hab (e.injective h)))
      hB'01
    let S : Fin 3 → Finset (Fin n) := ![B' 0 ∪ B' 1, B' 2, B' 3]
    let idxOf (A : Finset (Fin n)) : Fin 4 :=
      if h : A ∈ H_large then (Finset.mem_image.mp (hB'img.symm ▸ h)).choose else 0
    have hidx_spec : ∀ A ∈ H_large, B' (idxOf A) = A := fun A hA => by
      dsimp only [idxOf]; rw [dif_pos hA]
      exact (Finset.mem_image.mp (hB'img.symm ▸ hA)).choose_spec.2
    let col3 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    let colL : Finset (Fin n) → Fin 3 := fun A => col3 (idxOf A)
    have hcolL : ∀ A ∈ H_large, ∀ C ∈ H_large, A ≠ C → (A ∩ C).Nonempty → colL A ≠ colL C := by
      intro A hAmem C hCmem hne hne_inter hceq
      have hidx_ne : idxOf A ≠ idxOf C := fun h => hne (by rw [← hidx_spec A hAmem, ← hidx_spec C hCmem, h])
      dsimp only [colL] at hceq
      have hA := hidx_spec A hAmem; have hC := hidx_spec C hCmem
      generalize hi : idxOf A = ia at hidx_ne hceq hA
      generalize hj' : idxOf C = jc at hidx_ne hceq hC
      fin_cases ia <;> fin_cases jc <;> simp [col3] at hceq <;> try exact (hidx_ne rfl).elim
      · obtain ⟨v, hv⟩ := hne_inter
        rw [← hA, ← hC] at hv
        exact Finset.disjoint_left.mp hB'01 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
      · obtain ⟨v, hv⟩ := hne_inter
        rw [← hA, ← hC] at hv
        exact Finset.disjoint_right.mp hB'01 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    have hS : ∀ A ∈ H_large, A ⊆ S (colL A) := by
      intro A hA; dsimp only [colL]
      have hAeq := hidx_spec A hA
      generalize idxOf A = ia at hAeq ⊢
      rw [← hAeq]
      fin_cases ia <;> simp [col3, S, Finset.subset_union_left, Finset.subset_union_right]
    let F' : E19H2Proof.MatchFamily H_large S := {
      M := F.M
      card_two := F.card_two
      not_sub := fun c e' he X hX => F.not_sub c e' he X (hB'img ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj
    }
    exact E19H2Proof.color_of_matchFamily (by omega : 3 ≤ n) L hsize hlin colL hcolL S hS F'
      (fun v => by
        have h := hFcov v
        have hsum : (∑ X ∈ ((Finset.univ : Finset (Fin 4)).image B').filter (fun X => v ∈ X), (X.card - 1)) =
            ∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1) := by rw [hB'img]
        rw [hsum] at h; exact h)
  · -- All 4 large blocks pairwise intersect: K_4!
    push_neg at hdisj
    have hK4 : ∀ i j : Fin 4, i ≠ j → (B i ∩ B j).Nonempty := fun i j hij =>
      Finset.not_disjoint_iff_nonempty_inter.mp (hdisj i j hij)
    obtain ⟨F, hFcov⟩ := E19H2Proof.solve_K4 B hBinj hB3 hBlin hK4
    let idxOf (A : Finset (Fin n)) : Fin 4 :=
      if h : A ∈ H_large then (Finset.mem_image.mp (hHimg.symm ▸ h)).choose else 0
    have hidx_spec : ∀ A ∈ H_large, B (idxOf A) = A := fun A hA => by
      dsimp only [idxOf]; rw [dif_pos hA]
      exact (Finset.mem_image.mp (hHimg.symm ▸ hA)).choose_spec.2
    have hcolL : ∀ A ∈ H_large, ∀ C ∈ H_large, A ≠ C → (A ∩ C).Nonempty → idxOf A ≠ idxOf C := by
      intro A hAmem C hCmem hne _ heq
      exact hne (by rw [← hidx_spec A hAmem, ← hidx_spec C hCmem, heq])
    have hS : ∀ A ∈ H_large, A ⊆ B (idxOf A) := fun A hA => by rw [hidx_spec A hA]
    let F' : E19H2Proof.MatchFamily H_large B := {
      M := F.M
      card_two := F.card_two
      not_sub := fun c e' he X hX => F.not_sub c e' he X (hHimg ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj
    }
    exact E19H2Proof.color_of_matchFamily (by omega : 4 ≤ n) L hsize hlin idxOf hcolL B hS F'
      (fun v => by
        have h := hFcov v
        have hsum : (∑ X ∈ ((Finset.univ : Finset (Fin 4)).image B).filter (fun X => v ∈ X), (X.card - 1)) =
            ∑ X ∈ H_large.filter (fun X => v ∈ X), (X.card - 1) := by rw [hHimg]
        rw [hsum] at h; exact h)

-- Step proof (proverF1i for @YevhenDiachenko0): drop the extra list hypothesis.
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1.H3 :=
  fun n L b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ => OMA.rootSolution_Erdos19_erdos_19_R2_H1_R1_H2 n L b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

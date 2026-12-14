import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# Splitting the general Paley-17 gluing by the `L`-degree `k` of vertex `0`

Vertex `0` is adjacent exactly to `1..6`, so its `L`-neighbours are `L ∩ {1..6}`; they are pairwise
non-adjacent (`L` is triangle-free), so there are at most four of them, and at least two by hypothesis.
A permutation of `1..6` moves them to `1..k` and the other `6 - k` positions to `k+1..6`; it fixes `0`
and the Paley block `7..23`, so `L` becomes `{0..k} ∪ M` with `M = L ∩ {7..23}` of size `9 - k`.
`H1`, `H2`, `H3` are the cases `k = 2, 3, 4`. They use no degree or edge-count hypothesis.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-- Paley-17 gluing, vertex `0` with the two `L`-neighbours `1, 2`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 7 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False

/-- Paley-17 gluing, vertex `0` with the three `L`-neighbours `1, 2, 3`. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False

/-- Paley-17 gluing, vertex `0` with the four `L`-neighbours `1..4`. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False

lemma splitA (v : Fin 24) :
    (∃ i : Fin 7, v = Fin.castAdd 17 i) ∨ (∃ k : Fin 17, v = Fin.natAdd 7 k) := by
  by_cases h : v.val < 7
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitB2 (i : Fin 7) :
    (∃ j : Fin 3, i = Fin.castAdd 4 j) ∨ (∃ q : Fin 4, i = Fin.natAdd 3 q) := by
  by_cases h : i.val < 3
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 3, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitC2 (j : Fin 3) :
    (∃ a : Fin 1, j = Fin.castAdd 2 a) ∨ (∃ b : Fin 2, j = Fin.natAdd 1 b) := by
  by_cases h : j.val < 1
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitB3 (i : Fin 7) :
    (∃ j : Fin 4, i = Fin.castAdd 3 j) ∨ (∃ q : Fin 3, i = Fin.natAdd 4 q) := by
  by_cases h : i.val < 4
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitC3 (j : Fin 4) :
    (∃ a : Fin 1, j = Fin.castAdd 3 a) ∨ (∃ b : Fin 3, j = Fin.natAdd 1 b) := by
  by_cases h : j.val < 1
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitB4 (i : Fin 7) :
    (∃ j : Fin 5, i = Fin.castAdd 2 j) ∨ (∃ q : Fin 2, i = Fin.natAdd 5 q) := by
  by_cases h : i.val < 5
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 5, by omega⟩, Fin.ext (by simp; omega)⟩

lemma splitC4 (j : Fin 5) :
    (∃ a : Fin 1, j = Fin.castAdd 4 a) ∨ (∃ b : Fin 4, j = Fin.natAdd 1 b) := by
  by_cases h : j.val < 1
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Exactly 2 `L`-neighbours of `0`: move them to `1..2`. -/
lemma case2 (part : H1) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (adj0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (block : ∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true))
    (L : Finset (Fin 24)) (h0 : 0 ∈ L) (hcard : L.card = 10)
    (tri : ∀ S ⊆ L, ¬ G.IsNClique 3 S) (ind : ∀ S ⊆ Finset.univ \ L, ¬ Gᶜ.IsNClique 4 S)
    (h2 : (L.filter (G.Adj 0)).card = 2) : False := by
  classical
  set P := L.filter (G.Adj 0) with hPdef
  have memP (v : Fin 24) : v ∈ P ↔ v ∈ L ∧ 1 ≤ v.val ∧ v.val ≤ 6 := by
    rw [hPdef, Finset.mem_filter, adj0]
  set Q := (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)) \ P with hQdef
  have memQ (v : Fin 24) : v ∈ Q ↔ (1 ≤ v.val ∧ v.val ≤ 6) ∧ v ∉ L := by
    rw [hQdef, Finset.mem_sdiff, memP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun hL => hn ⟨hL, h⟩⟩
    · rintro ⟨h, hn⟩; exact ⟨h, fun hP => hn hP.1⟩
  have hQ : Q.card = 4 := by
    have hsub : P ⊆ Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ((memP v).mp hv).2
    have h6 : (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)).card = 6 := by decide
    rw [hQdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h6, h2]
  let first : Fin 1 ↪ Fin 24 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let enumP : Fin 2 ↪ Fin 24 :=
    (P.equivFinOfCardEq h2).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  have hPm (b : Fin 2) : enumP b ∈ P := ((P.equivFinOfCardEq h2).symm b).property
  let enumQ : Fin 4 ↪ Fin 24 :=
    (Q.equivFinOfCardEq hQ).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))
  have hQm (q : Fin 4) : enumQ q ∈ Q := ((Q.equivFinOfCardEq hQ).symm q).property
  let ident : Fin 17 ↪ Fin 24 :=
    ⟨fun k => Fin.natAdd 7 k, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; exact this)⟩
  have apart1 : Disjoint (Set.range first) (Set.range enumP) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 := ((memP _).mp (hPm b)).2.1
    rw [hb] at h1
    have hz : (first a).val = 0 := rfl
    omega
  let inner3 : Fin (1 + 2) ↪ Fin 24 := Fin.Embedding.append apart1
  have i3a (a : Fin 1) : inner3 (Fin.castAdd 2 a) = 0 := Fin.append_left first enumP a
  have i3b (b : Fin 2) : inner3 (Fin.natAdd 1 b) = enumP b := Fin.append_right first enumP b
  have inner3_low (j : Fin 3) : inner3 j = 0 ∨ inner3 j ∈ P := by
    rcases splitC2 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (i3a a)
    · exact Or.inr (by rw [i3b]; exact hPm b)
  have apart2 : Disjoint (Set.range inner3) (Set.range enumQ) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨j, rfl⟩ ⟨q, hq⟩
    have hQ' := (memQ _).mp (hq ▸ hQm q)
    rcases inner3_low j with h | h
    · rw [h] at hQ'; exact absurd hQ'.1.1 (by decide)
    · exact hQ'.2 ((memP _).mp h).1
  let inner7 : Fin (3 + 4) ↪ Fin 24 := Fin.Embedding.append apart2
  have i7a (j : Fin 3) : inner7 (Fin.castAdd 4 j) = inner3 j := Fin.append_left inner3 enumQ j
  have i7b (q : Fin 4) : inner7 (Fin.natAdd 3 q) = enumQ q := Fin.append_right inner3 enumQ q
  have inner7_small (i : Fin 7) : (inner7 i).val ≤ 6 := by
    rcases splitB2 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [i7a]
      rcases inner3_low j with h | h
      · rw [h]; decide
      · exact ((memP _).mp h).2.2
    · rw [i7b]; exact ((memQ _).mp (hQm q)).1.2
  have apart3 : Disjoint (Set.range inner7) (Set.range ident) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨k, hk⟩
    have h1 := inner7_small i
    rw [← hk] at h1
    have hz : (ident k).val = 7 + k.val := rfl
    omega
  let joined : Fin (7 + 17) ↪ Fin 24 := Fin.Embedding.append apart3
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have σl (i : Fin 7) : σ (Fin.castAdd 17 i) = inner7 i := Fin.append_left inner7 ident i
  have σr (k : Fin 17) : σ (Fin.natAdd 7 k) = Fin.natAdd 7 k := Fin.append_right inner7 ident k
  -- where σ sends each position
  have σhigh (v : Fin 24) (h : 7 ≤ v.val) : σ v = v := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hz : (Fin.castAdd 17 i).val = i.val := rfl
      have := i.isLt; omega
    · exact σr k
  have σzero : σ 0 = 0 := by
    have h : σ (Fin.castAdd 17 (Fin.castAdd 4 (Fin.castAdd 2 (0 : Fin 1)))) = 0 := by
      rw [σl, i7a, i3a]
    exact h
  have σP (v : Fin 24) (h1 : 1 ≤ v.val) (h2' : v.val ≤ 2) : σ v ∈ P := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB2 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rcases splitC2 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · have hz : (Fin.castAdd 17 (Fin.castAdd 4 (Fin.castAdd 2 a))).val = a.val := rfl
          have := a.isLt; omega
        · rw [σl, i7a, i3b]; exact hPm b
      · have hz : (Fin.castAdd 17 (Fin.natAdd 3 q)).val = 3 + q.val := rfl
        omega
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have σQ (v : Fin 24) (h3 : 3 ≤ v.val) (h6 : v.val ≤ 6) : σ v ∈ Q := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB2 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · have hz : (Fin.castAdd 17 (Fin.castAdd 4 j)).val = j.val := rfl
        have := j.isLt; omega
      · rw [σl, i7b]; exact hQm q
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have zero_of (v : Fin 24) (h : v.val = 0) : v = 0 := Fin.ext h
  let K := G.comap σ
  let embK : K ↪g G := SimpleGraph.Embedding.comap σ.toEmbedding G
  have iso : K ≃g G := SimpleGraph.Iso.comap σ G
  have hK' : K.CliqueFree 4 := hK.comap iso.toEmbedding.isContained
  have hI' : Kᶜ.CliqueFree 5 :=
    hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have adjK : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change G.Adj (σ 0) (σ v) ↔ _
    rw [σzero, adj0]
    by_cases hv0 : v.val = 0
    · rw [zero_of v hv0, σzero]
    by_cases hv2 : v.val ≤ 2
    · have := ((memP _).mp (σP v (by omega) hv2)).2
      constructor <;> intro _ <;> omega
    by_cases hv6 : v.val ≤ 6
    · have := ((memQ _).mp (σQ v (by omega) hv6)).1
      constructor <;> intro _ <;> omega
    · rw [σhigh v (by omega)]
  have blockK : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change G.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact block i j hij
  -- the part of L inside the Paley block
  let M := L.filter (fun v : Fin 24 => ¬ v.val < 7)
  have hMpos : ∀ v ∈ M, 7 ≤ v.val := by
    intro v hv; have := (Finset.mem_filter.mp hv).2; omega
  have hlow : L.filter (fun v : Fin 24 => v.val < 7) = insert 0 P := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, memP]
    constructor
    · rintro ⟨hL, h7⟩
      by_cases hv0 : v.val = 0
      · exact Or.inl (zero_of v hv0)
      · refine Or.inr ⟨hL, by omega, ?_⟩
        by_contra hgt
        have hnot : ¬ (G.Adj 0 v) := by rw [adj0]; omega
        -- 7 > v.val > 6 is impossible
        omega
    · rintro (rfl | ⟨hL, h1, h6⟩)
      · exact ⟨h0, by decide⟩
      · exact ⟨hL, by omega⟩
  have h0P : (0 : Fin 24) ∉ P := by
    intro h; have := ((memP _).mp h).2.1; exact absurd this (by decide)
  have hMcard : M.card = 7 := by
    have hc := Finset.card_filter_add_card_filter_not (s := L) (fun v : Fin 24 => v.val < 7)
    rw [hcard, hlow, Finset.card_insert_of_notMem h0P, h2] at hc
    change 2 + 1 + M.card = 10 at hc
    omega
  have triK : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply tri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    change σ v ∈ L
    rcases hS v hv with h | h
    · by_cases hv0 : v.val = 0
      · rw [zero_of v hv0, σzero]; exact h0
      · exact ((memP _).mp (σP v (by omega) (by omega))).1
    · rw [σhigh v (hMpos v h)]; exact (Finset.mem_filter.mp h).1
  have indK : ∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply ind (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨h3, hnM⟩ := hS v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    change σ v ∉ L
    by_cases h6 : v.val ≤ 6
    · exact ((memQ _).mp (σQ v h3 h6)).2
    · rw [σhigh v (by omega)]
      intro hL
      exact hnM (Finset.mem_filter.mpr ⟨hL, by omega⟩)
  exact part K hK' hI' adjK blockK M hMpos hMcard triK indK

/-- Exactly 3 `L`-neighbours of `0`: move them to `1..3`. -/
lemma case3 (part : H2) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (adj0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (block : ∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true))
    (L : Finset (Fin 24)) (h0 : 0 ∈ L) (hcard : L.card = 10)
    (tri : ∀ S ⊆ L, ¬ G.IsNClique 3 S) (ind : ∀ S ⊆ Finset.univ \ L, ¬ Gᶜ.IsNClique 4 S)
    (h2 : (L.filter (G.Adj 0)).card = 3) : False := by
  classical
  set P := L.filter (G.Adj 0) with hPdef
  have memP (v : Fin 24) : v ∈ P ↔ v ∈ L ∧ 1 ≤ v.val ∧ v.val ≤ 6 := by
    rw [hPdef, Finset.mem_filter, adj0]
  set Q := (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)) \ P with hQdef
  have memQ (v : Fin 24) : v ∈ Q ↔ (1 ≤ v.val ∧ v.val ≤ 6) ∧ v ∉ L := by
    rw [hQdef, Finset.mem_sdiff, memP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun hL => hn ⟨hL, h⟩⟩
    · rintro ⟨h, hn⟩; exact ⟨h, fun hP => hn hP.1⟩
  have hQ : Q.card = 3 := by
    have hsub : P ⊆ Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ((memP v).mp hv).2
    have h6 : (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)).card = 6 := by decide
    rw [hQdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h6, h2]
  let first : Fin 1 ↪ Fin 24 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let enumP : Fin 3 ↪ Fin 24 :=
    (P.equivFinOfCardEq h2).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  have hPm (b : Fin 3) : enumP b ∈ P := ((P.equivFinOfCardEq h2).symm b).property
  let enumQ : Fin 3 ↪ Fin 24 :=
    (Q.equivFinOfCardEq hQ).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))
  have hQm (q : Fin 3) : enumQ q ∈ Q := ((Q.equivFinOfCardEq hQ).symm q).property
  let ident : Fin 17 ↪ Fin 24 :=
    ⟨fun k => Fin.natAdd 7 k, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; exact this)⟩
  have apart1 : Disjoint (Set.range first) (Set.range enumP) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 := ((memP _).mp (hPm b)).2.1
    rw [hb] at h1
    have hz : (first a).val = 0 := rfl
    omega
  let inner3 : Fin (1 + 3) ↪ Fin 24 := Fin.Embedding.append apart1
  have i3a (a : Fin 1) : inner3 (Fin.castAdd 3 a) = 0 := Fin.append_left first enumP a
  have i3b (b : Fin 3) : inner3 (Fin.natAdd 1 b) = enumP b := Fin.append_right first enumP b
  have inner3_low (j : Fin 4) : inner3 j = 0 ∨ inner3 j ∈ P := by
    rcases splitC3 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (i3a a)
    · exact Or.inr (by rw [i3b]; exact hPm b)
  have apart2 : Disjoint (Set.range inner3) (Set.range enumQ) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨j, rfl⟩ ⟨q, hq⟩
    have hQ' := (memQ _).mp (hq ▸ hQm q)
    rcases inner3_low j with h | h
    · rw [h] at hQ'; exact absurd hQ'.1.1 (by decide)
    · exact hQ'.2 ((memP _).mp h).1
  let inner7 : Fin (4 + 3) ↪ Fin 24 := Fin.Embedding.append apart2
  have i7a (j : Fin 4) : inner7 (Fin.castAdd 3 j) = inner3 j := Fin.append_left inner3 enumQ j
  have i7b (q : Fin 3) : inner7 (Fin.natAdd 4 q) = enumQ q := Fin.append_right inner3 enumQ q
  have inner7_small (i : Fin 7) : (inner7 i).val ≤ 6 := by
    rcases splitB3 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [i7a]
      rcases inner3_low j with h | h
      · rw [h]; decide
      · exact ((memP _).mp h).2.2
    · rw [i7b]; exact ((memQ _).mp (hQm q)).1.2
  have apart3 : Disjoint (Set.range inner7) (Set.range ident) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨k, hk⟩
    have h1 := inner7_small i
    rw [← hk] at h1
    have hz : (ident k).val = 7 + k.val := rfl
    omega
  let joined : Fin (7 + 17) ↪ Fin 24 := Fin.Embedding.append apart3
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have σl (i : Fin 7) : σ (Fin.castAdd 17 i) = inner7 i := Fin.append_left inner7 ident i
  have σr (k : Fin 17) : σ (Fin.natAdd 7 k) = Fin.natAdd 7 k := Fin.append_right inner7 ident k
  -- where σ sends each position
  have σhigh (v : Fin 24) (h : 7 ≤ v.val) : σ v = v := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hz : (Fin.castAdd 17 i).val = i.val := rfl
      have := i.isLt; omega
    · exact σr k
  have σzero : σ 0 = 0 := by
    have h : σ (Fin.castAdd 17 (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 1)))) = 0 := by
      rw [σl, i7a, i3a]
    exact h
  have σP (v : Fin 24) (h1 : 1 ≤ v.val) (h2' : v.val ≤ 3) : σ v ∈ P := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB3 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rcases splitC3 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · have hz : (Fin.castAdd 17 (Fin.castAdd 3 (Fin.castAdd 3 a))).val = a.val := rfl
          have := a.isLt; omega
        · rw [σl, i7a, i3b]; exact hPm b
      · have hz : (Fin.castAdd 17 (Fin.natAdd 4 q)).val = 4 + q.val := rfl
        omega
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have σQ (v : Fin 24) (h3 : 4 ≤ v.val) (h6 : v.val ≤ 6) : σ v ∈ Q := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB3 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · have hz : (Fin.castAdd 17 (Fin.castAdd 3 j)).val = j.val := rfl
        have := j.isLt; omega
      · rw [σl, i7b]; exact hQm q
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have zero_of (v : Fin 24) (h : v.val = 0) : v = 0 := Fin.ext h
  let K := G.comap σ
  let embK : K ↪g G := SimpleGraph.Embedding.comap σ.toEmbedding G
  have iso : K ≃g G := SimpleGraph.Iso.comap σ G
  have hK' : K.CliqueFree 4 := hK.comap iso.toEmbedding.isContained
  have hI' : Kᶜ.CliqueFree 5 :=
    hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have adjK : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change G.Adj (σ 0) (σ v) ↔ _
    rw [σzero, adj0]
    by_cases hv0 : v.val = 0
    · rw [zero_of v hv0, σzero]
    by_cases hv2 : v.val ≤ 3
    · have := ((memP _).mp (σP v (by omega) hv2)).2
      constructor <;> intro _ <;> omega
    by_cases hv6 : v.val ≤ 6
    · have := ((memQ _).mp (σQ v (by omega) hv6)).1
      constructor <;> intro _ <;> omega
    · rw [σhigh v (by omega)]
  have blockK : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change G.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact block i j hij
  -- the part of L inside the Paley block
  let M := L.filter (fun v : Fin 24 => ¬ v.val < 7)
  have hMpos : ∀ v ∈ M, 7 ≤ v.val := by
    intro v hv; have := (Finset.mem_filter.mp hv).2; omega
  have hlow : L.filter (fun v : Fin 24 => v.val < 7) = insert 0 P := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, memP]
    constructor
    · rintro ⟨hL, h7⟩
      by_cases hv0 : v.val = 0
      · exact Or.inl (zero_of v hv0)
      · refine Or.inr ⟨hL, by omega, ?_⟩
        by_contra hgt
        have hnot : ¬ (G.Adj 0 v) := by rw [adj0]; omega
        -- 7 > v.val > 6 is impossible
        omega
    · rintro (rfl | ⟨hL, h1, h6⟩)
      · exact ⟨h0, by decide⟩
      · exact ⟨hL, by omega⟩
  have h0P : (0 : Fin 24) ∉ P := by
    intro h; have := ((memP _).mp h).2.1; exact absurd this (by decide)
  have hMcard : M.card = 6 := by
    have hc := Finset.card_filter_add_card_filter_not (s := L) (fun v : Fin 24 => v.val < 7)
    rw [hcard, hlow, Finset.card_insert_of_notMem h0P, h2] at hc
    change 3 + 1 + M.card = 10 at hc
    omega
  have triK : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply tri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    change σ v ∈ L
    rcases hS v hv with h | h
    · by_cases hv0 : v.val = 0
      · rw [zero_of v hv0, σzero]; exact h0
      · exact ((memP _).mp (σP v (by omega) (by omega))).1
    · rw [σhigh v (hMpos v h)]; exact (Finset.mem_filter.mp h).1
  have indK : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply ind (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨h3, hnM⟩ := hS v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    change σ v ∉ L
    by_cases h6 : v.val ≤ 6
    · exact ((memQ _).mp (σQ v h3 h6)).2
    · rw [σhigh v (by omega)]
      intro hL
      exact hnM (Finset.mem_filter.mpr ⟨hL, by omega⟩)
  exact part K hK' hI' adjK blockK M hMpos hMcard triK indK

/-- Exactly 4 `L`-neighbours of `0`: move them to `1..4`. -/
lemma case4 (part : H3) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (adj0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (block : ∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true))
    (L : Finset (Fin 24)) (h0 : 0 ∈ L) (hcard : L.card = 10)
    (tri : ∀ S ⊆ L, ¬ G.IsNClique 3 S) (ind : ∀ S ⊆ Finset.univ \ L, ¬ Gᶜ.IsNClique 4 S)
    (h2 : (L.filter (G.Adj 0)).card = 4) : False := by
  classical
  set P := L.filter (G.Adj 0) with hPdef
  have memP (v : Fin 24) : v ∈ P ↔ v ∈ L ∧ 1 ≤ v.val ∧ v.val ≤ 6 := by
    rw [hPdef, Finset.mem_filter, adj0]
  set Q := (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)) \ P with hQdef
  have memQ (v : Fin 24) : v ∈ Q ↔ (1 ≤ v.val ∧ v.val ≤ 6) ∧ v ∉ L := by
    rw [hQdef, Finset.mem_sdiff, memP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun hL => hn ⟨hL, h⟩⟩
    · rintro ⟨h, hn⟩; exact ⟨h, fun hP => hn hP.1⟩
  have hQ : Q.card = 2 := by
    have hsub : P ⊆ Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ((memP v).mp hv).2
    have h6 : (Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val ≤ 6)).card = 6 := by decide
    rw [hQdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h6, h2]
  let first : Fin 1 ↪ Fin 24 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let enumP : Fin 4 ↪ Fin 24 :=
    (P.equivFinOfCardEq h2).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  have hPm (b : Fin 4) : enumP b ∈ P := ((P.equivFinOfCardEq h2).symm b).property
  let enumQ : Fin 2 ↪ Fin 24 :=
    (Q.equivFinOfCardEq hQ).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))
  have hQm (q : Fin 2) : enumQ q ∈ Q := ((Q.equivFinOfCardEq hQ).symm q).property
  let ident : Fin 17 ↪ Fin 24 :=
    ⟨fun k => Fin.natAdd 7 k, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; exact this)⟩
  have apart1 : Disjoint (Set.range first) (Set.range enumP) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 := ((memP _).mp (hPm b)).2.1
    rw [hb] at h1
    have hz : (first a).val = 0 := rfl
    omega
  let inner3 : Fin (1 + 4) ↪ Fin 24 := Fin.Embedding.append apart1
  have i3a (a : Fin 1) : inner3 (Fin.castAdd 4 a) = 0 := Fin.append_left first enumP a
  have i3b (b : Fin 4) : inner3 (Fin.natAdd 1 b) = enumP b := Fin.append_right first enumP b
  have inner3_low (j : Fin 5) : inner3 j = 0 ∨ inner3 j ∈ P := by
    rcases splitC4 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (i3a a)
    · exact Or.inr (by rw [i3b]; exact hPm b)
  have apart2 : Disjoint (Set.range inner3) (Set.range enumQ) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨j, rfl⟩ ⟨q, hq⟩
    have hQ' := (memQ _).mp (hq ▸ hQm q)
    rcases inner3_low j with h | h
    · rw [h] at hQ'; exact absurd hQ'.1.1 (by decide)
    · exact hQ'.2 ((memP _).mp h).1
  let inner7 : Fin (5 + 2) ↪ Fin 24 := Fin.Embedding.append apart2
  have i7a (j : Fin 5) : inner7 (Fin.castAdd 2 j) = inner3 j := Fin.append_left inner3 enumQ j
  have i7b (q : Fin 2) : inner7 (Fin.natAdd 5 q) = enumQ q := Fin.append_right inner3 enumQ q
  have inner7_small (i : Fin 7) : (inner7 i).val ≤ 6 := by
    rcases splitB4 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [i7a]
      rcases inner3_low j with h | h
      · rw [h]; decide
      · exact ((memP _).mp h).2.2
    · rw [i7b]; exact ((memQ _).mp (hQm q)).1.2
  have apart3 : Disjoint (Set.range inner7) (Set.range ident) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨k, hk⟩
    have h1 := inner7_small i
    rw [← hk] at h1
    have hz : (ident k).val = 7 + k.val := rfl
    omega
  let joined : Fin (7 + 17) ↪ Fin 24 := Fin.Embedding.append apart3
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have σl (i : Fin 7) : σ (Fin.castAdd 17 i) = inner7 i := Fin.append_left inner7 ident i
  have σr (k : Fin 17) : σ (Fin.natAdd 7 k) = Fin.natAdd 7 k := Fin.append_right inner7 ident k
  -- where σ sends each position
  have σhigh (v : Fin 24) (h : 7 ≤ v.val) : σ v = v := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hz : (Fin.castAdd 17 i).val = i.val := rfl
      have := i.isLt; omega
    · exact σr k
  have σzero : σ 0 = 0 := by
    have h : σ (Fin.castAdd 17 (Fin.castAdd 2 (Fin.castAdd 4 (0 : Fin 1)))) = 0 := by
      rw [σl, i7a, i3a]
    exact h
  have σP (v : Fin 24) (h1 : 1 ≤ v.val) (h2' : v.val ≤ 4) : σ v ∈ P := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB4 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rcases splitC4 j with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · have hz : (Fin.castAdd 17 (Fin.castAdd 2 (Fin.castAdd 4 a))).val = a.val := rfl
          have := a.isLt; omega
        · rw [σl, i7a, i3b]; exact hPm b
      · have hz : (Fin.castAdd 17 (Fin.natAdd 5 q)).val = 5 + q.val := rfl
        omega
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have σQ (v : Fin 24) (h3 : 5 ≤ v.val) (h6 : v.val ≤ 6) : σ v ∈ Q := by
    rcases splitA v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases splitB4 i with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · have hz : (Fin.castAdd 17 (Fin.castAdd 2 j)).val = j.val := rfl
        have := j.isLt; omega
      · rw [σl, i7b]; exact hQm q
    · have hz : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      omega
  have zero_of (v : Fin 24) (h : v.val = 0) : v = 0 := Fin.ext h
  let K := G.comap σ
  let embK : K ↪g G := SimpleGraph.Embedding.comap σ.toEmbedding G
  have iso : K ≃g G := SimpleGraph.Iso.comap σ G
  have hK' : K.CliqueFree 4 := hK.comap iso.toEmbedding.isContained
  have hI' : Kᶜ.CliqueFree 5 :=
    hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have adjK : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change G.Adj (σ 0) (σ v) ↔ _
    rw [σzero, adj0]
    by_cases hv0 : v.val = 0
    · rw [zero_of v hv0, σzero]
    by_cases hv2 : v.val ≤ 4
    · have := ((memP _).mp (σP v (by omega) hv2)).2
      constructor <;> intro _ <;> omega
    by_cases hv6 : v.val ≤ 6
    · have := ((memQ _).mp (σQ v (by omega) hv6)).1
      constructor <;> intro _ <;> omega
    · rw [σhigh v (by omega)]
  have blockK : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change G.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact block i j hij
  -- the part of L inside the Paley block
  let M := L.filter (fun v : Fin 24 => ¬ v.val < 7)
  have hMpos : ∀ v ∈ M, 7 ≤ v.val := by
    intro v hv; have := (Finset.mem_filter.mp hv).2; omega
  have hlow : L.filter (fun v : Fin 24 => v.val < 7) = insert 0 P := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, memP]
    constructor
    · rintro ⟨hL, h7⟩
      by_cases hv0 : v.val = 0
      · exact Or.inl (zero_of v hv0)
      · refine Or.inr ⟨hL, by omega, ?_⟩
        by_contra hgt
        have hnot : ¬ (G.Adj 0 v) := by rw [adj0]; omega
        -- 7 > v.val > 6 is impossible
        omega
    · rintro (rfl | ⟨hL, h1, h6⟩)
      · exact ⟨h0, by decide⟩
      · exact ⟨hL, by omega⟩
  have h0P : (0 : Fin 24) ∉ P := by
    intro h; have := ((memP _).mp h).2.1; exact absurd this (by decide)
  have hMcard : M.card = 5 := by
    have hc := Finset.card_filter_add_card_filter_not (s := L) (fun v : Fin 24 => v.val < 7)
    rw [hcard, hlow, Finset.card_insert_of_notMem h0P, h2] at hc
    change 4 + 1 + M.card = 10 at hc
    omega
  have triK : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply tri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    change σ v ∈ L
    rcases hS v hv with h | h
    · by_cases hv0 : v.val = 0
      · rw [zero_of v hv0, σzero]; exact h0
      · exact ((memP _).mp (σP v (by omega) (by omega))).1
    · rw [σhigh v (hMpos v h)]; exact (Finset.mem_filter.mp h).1
  have indK : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply ind (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨h3, hnM⟩ := hS v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    change σ v ∉ L
    by_cases h6 : v.val ≤ 6
    · exact ((memQ _).mp (σQ v h3 h6)).2
    · rw [σhigh v (by omega)]
      intro hL
      exact hnM (Finset.mem_filter.mpr ⟨hL, by omega⟩)
  exact part K hK' hI' adjK blockK M hMpos hMcard triK indK

theorem main : H1 → H2 → H3 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro p2 p3 p4 G inst hK hI adj0 block L h0 hcard tri ind hdeg
  have hk4 : (L.filter (G.Adj 0)).card ≤ 4 := by
    by_contra hlt
    obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.exists_subset_card_eq (s := L.filter (G.Adj 0)) (n := 5) (by omega)
    apply hI T
    refine ⟨?_, hTcard⟩
    intro p hp q hq hpq
    rw [SimpleGraph.compl_adj]
    refine ⟨hpq, fun hadj => ?_⟩
    have hpP := Finset.mem_filter.mp (hTsub hp)
    have hqP := Finset.mem_filter.mp (hTsub hq)
    apply tri {0, p, q}
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact h0
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hpP.1
      rw [Finset.mem_singleton.mp hw]; exact hqP.1
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hpP.2, hqP.2, hadj⟩
  have hk : (L.filter (G.Adj 0)).card = 2 ∨ (L.filter (G.Adj 0)).card = 3 ∨
      (L.filter (G.Adj 0)).card = 4 := by omega
  rcases hk with h | h | h
  · exact case2 p2 G hK hI adj0 block L h0 hcard tri ind h
  · exact case3 p3 G hK hI adj0 block L h0 hcard tri ind h
  · exact case4 p4 G hK hI adj0 block L h0 hcard tri ind h

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

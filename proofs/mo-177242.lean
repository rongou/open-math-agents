import OMAStatements.S_mo_177242
import Mathlib

-- Problem: mo-177242
-- Upstream: https://mathoverflow.net/questions/177242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

theorem rank_lipschitz {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r)
    {A B : Finset (Fin n)} (h : A ⊆ B) : r B ≤ r A + (B \ A).card := by
  have hs := hr.2.2 A (B \ A)
  have hu : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h
  have hb := hr.1 (B \ A)
  rw [hu] at hs
  omega

theorem complement_card {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ \ A).card = n - A.card := by
  rw [Finset.card_sdiff]
  simp

theorem card_bound {n : ℕ} (A : Finset (Fin n)) : A.card ≤ n := by
  simpa using Finset.card_le_card (Finset.subset_univ A)

theorem connected_simple_cosimple {r : Finset (Fin 6) → ℕ}
    (hr : IsRankMatroid r) (hc : Is3Connected r) :
    IsSimple r ∧ IsCosimple r := by
  have h : ∀ A : Finset (Fin 6), A.card ≤ 2 →
      r A = A.card ∧ r (Finset.univ \ A) = r Finset.univ := by
    intro A hA
    have h1 := hr.1 A
    have h2 := hr.2.1 (Finset.univ \ A) Finset.univ (Finset.subset_univ _)
    rcases Nat.eq_zero_or_pos A.card with hz | hp
    · have he := Finset.card_eq_zero.mp hz
      subst A
      simp at h1 ⊢
      omega
    · by_cases htwo : A.card = 2
      · have hc' := hc.2 A (by omega) (by omega)
        omega
      · have hc' := hc.1 A (by omega) (by omega)
        omega
  constructor
  · intro A hA
    exact (h A hA).1
  · intro A hA
    unfold dualRank
    rw [(h A hA).2]
    omega

theorem rank_large {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hc : IsCosimple r) {A : Finset (Fin 6)} (hA : 4 ≤ A.card) :
    r A = r Finset.univ := by
  have h := hc (Finset.univ \ A) (by rw [complement_card]; omega)
  unfold dualRank at h
  have hh : Finset.univ \ (Finset.univ \ A) = A := by
    ext x
    simp
  rw [hh] at h
  by_cases hz : (Finset.univ \ A).card = 0
  · have hh' := Finset.card_eq_zero.mp hz
    have he : A = Finset.univ := by
      ext x
      have hh'' : x ∉ Finset.univ \ A := by rw [hh']; simp
      simpa using hh''
    rw [he]
  · have hle := hr.2.1 A Finset.univ (Finset.subset_univ A)
    omega

theorem rank_range {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) (hc : IsCosimple r) :
    2 ≤ r Finset.univ ∧ r Finset.univ ≤ 4 := by
  have h1 := hr.2.1 ({0, 1} : Finset (Fin 6)) Finset.univ (Finset.subset_univ _)
  rw [hs _ (by decide)] at h1
  have h2 := rank_large hr hc (A := {0,1,2,3}) (by decide)
  have h3 := hr.1 ({0,1,2,3} : Finset (Fin 6))
  rw [h2] at h3
  change 2 ≤ r Finset.univ at h1
  change r Finset.univ ≤ 4 at h3
  exact ⟨h1, h3⟩

theorem rank_at_least_two {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) {A : Finset (Fin 6)} (hA : 2 ≤ A.card) : 2 ≤ r A := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  have h := hr.2.1 B A hBA
  rw [hs B (by omega), hB] at h
  exact h

theorem rank_two_uniform {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) (hR : r Finset.univ = 2) : r = uniformRank 2 6 := by
  funext A
  unfold uniformRank
  by_cases hA : A.card ≤ 2
  · rw [hs A hA, min_eq_left hA]
  · have h := rank_at_least_two hr hs (A := A) (by omega)
    have h' := hr.2.1 A Finset.univ (Finset.subset_univ A)
    omega

theorem rank_four_uniform {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hc : IsCosimple r) (hR : r Finset.univ = 4) : r = uniformRank 4 6 := by
  funext A
  unfold uniformRank
  by_cases hA : 4 ≤ A.card
  · rw [rank_large hr hc hA, hR, min_eq_right hA]
  · have hcard : 6 - A.card ≥ 4 - A.card := by omega
    obtain ⟨B, hB, hBcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ A) (n := 4 - A.card) (by rw [complement_card]; exact hcard)
    have hd : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hxb
      exact (Finset.mem_sdiff.mp (hB hxb)).2 hx
    have hAB : (A ∪ B).card = 4 := by
      rw [Finset.card_union_of_disjoint hd, hBcard]
      omega
    have h := rank_large hr hc (A := A ∪ B) (by omega)
    have hl := hr.2.2 A B
    have hb := hr.1 B
    have ha := hr.1 A
    rw [h, hR] at hl
    omega

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

theorem uniform_matroid (n k : ℕ) : IsRankMatroid (uniformRank k n) := by
  unfold IsRankMatroid uniformRank
  refine ⟨fun A => min_le_left _ _, ?_, ?_⟩
  · intro A B h
    exact min_le_min_right _ (Finset.card_le_card h)
  · intro A B
    have h := Finset.card_union_add_card_inter A B
    have h1 := Finset.card_le_card ((Finset.inter_subset_left : A ∩ B ⊆ A))
    have h2 := Finset.card_le_card ((Finset.inter_subset_right : A ∩ B ⊆ B))
    have h3 := Finset.card_le_card ((Finset.subset_union_left : A ⊆ A ∪ B))
    have h4 := Finset.card_le_card ((Finset.subset_union_right : B ⊆ A ∪ B))
    omega

theorem paving_bounds {n : ℕ} (L : List (Finset (Fin n))) (A : Finset (Fin n)) :
    min A.card 2 ≤ pavingRank3 L A ∧ pavingRank3 L A ≤ min A.card 3 ∧
    (4 ≤ A.card → pavingRank3 L A = 3) ∧
    (pavingRank3 L A = 2 → A.card ≤ 2 ∨ (A.card = 3 ∧ A ∈ L)) := by
  unfold pavingRank3
  split
  · omega
  · split
    · rename_i h
      obtain ⟨h1,h2⟩ := h
      exact ⟨by omega, by omega, by omega, fun _ => Or.inr ⟨h1,h2⟩⟩
    · omega

theorem paving_mono {n : ℕ} (L : List (Finset (Fin n))) {A B : Finset (Fin n)}
    (h : A ⊆ B) : pavingRank3 L A ≤ pavingRank3 L B := by
  by_cases he : A = B
  · rw [he]
  · have hc : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩)
    have ha := paving_bounds L A
    have hb := paving_bounds L B
    omega

theorem paving_matroid {n : ℕ} (L : List (Finset (Fin n)))
    (hL : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) :
    IsRankMatroid (pavingRank3 L) := by
  refine ⟨?_, fun A B => paving_mono L, ?_⟩
  · intro A
    have h := paving_bounds L A
    omega
  · intro A B
    by_cases hAB : A ⊆ B
    · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB]
      omega
    by_cases hBA : B ⊆ A
    · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    have ha := paving_bounds L A
    have hb := paving_bounds L B
    have hu := paving_bounds L (A ∪ B)
    have hi := paving_bounds L (A ∩ B)
    have hia : (A ∩ B).card < A.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      exact fun e => hAB (Finset.inter_eq_left.mp e)
    have hib : (A ∩ B).card < B.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
      exact fun e => hBA (Finset.inter_eq_right.mp e)
    have hma := paving_mono L ((Finset.inter_subset_left : A ∩ B ⊆ A))
    have hmb := paving_mono L ((Finset.inter_subset_right : A ∩ B ⊆ B))
    have hcard := Finset.card_union_add_card_inter A B
    by_cases h : pavingRank3 L A = 2 ∧ pavingRank3 L B = 2 ∧ 2 ≤ (A ∩ B).card
    · obtain ⟨h1,h2,h3⟩ := h
      have hla : A ∈ L := by
        rcases ha.2.2.2 h1 with hl | hl
        · omega
        · exact hl.2
      have hlb : B ∈ L := by
        rcases hb.2.2.2 h2 with hl | hl
        · omega
        · exact hl.2
      have hh := hL A hla B hlb (fun e => hAB (by rw [e]))
      omega
    · omega

theorem dual_exact {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r)
    (A : Finset (Fin n)) : dualRank r A + r Finset.univ = A.card + r (Finset.univ \ A) := by
  have h := rank_lipschitz hr (Finset.subset_univ (Finset.univ \ A))
  have hh : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
  rw [hh] at h
  unfold dualRank
  omega

theorem dual_matroid {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r) :
    IsRankMatroid (dualRank r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    have h := dual_exact hr A
    have h' := hr.2.1 (Finset.univ \ A) Finset.univ (Finset.subset_univ _)
    omega
  · intro A B hAB
    have hAB' : Finset.univ \ B ⊆ Finset.univ \ A := Finset.sdiff_subset_sdiff_right Finset.univ hAB
    have h := rank_lipschitz hr hAB'
    have hA := dual_exact hr A
    have hB := dual_exact hr B
    have he : (Finset.univ \ A) \ (Finset.univ \ B) = B \ A := by
      ext x
      simp
      tauto
    rw [he, Finset.card_sdiff, Finset.inter_eq_left.mpr hAB] at h
    have hcard := Finset.card_le_card hAB
    omega
  · intro A B
    have h := hr.2.2 (Finset.univ \ A) (Finset.univ \ B)
    have hu : (Finset.univ \ A) ∪ (Finset.univ \ B) = Finset.univ \ (A ∩ B) := by ext x; simp; tauto
    have hi : (Finset.univ \ A) ∩ (Finset.univ \ B) = Finset.univ \ (A ∪ B) := by ext x; simp
    rw [hu, hi] at h
    have hA := dual_exact hr A
    have hB := dual_exact hr B
    have hU := dual_exact hr (A ∪ B)
    have hI := dual_exact hr (A ∩ B)
    have hcard := Finset.card_union_add_card_inter A B
    omega

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

def lines : Fin 6 → Finset (Finset (Fin 6))
  | 0 => ∅
  | 1 => {{0,1,2}}
  | 2 => {{0,1,2}, {0,3,4}}
  | 3 => {{0,1,2}, {3,4,5}}
  | 4 => {{0,1,2}, {0,3,4}, {2,3,5}}
  | 5 => {{0,1,2}, {0,3,4}, {2,3,5}, {1,4,5}}

def catalogIndex : Fin 6 → Fin 8
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 7
  | 4 => 5
  | 5 => 6

def GoodLines (L : Finset (Finset (Fin 6))) : Prop :=
  (∀ A ∈ L, A.card = 3) ∧ (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)

def FamilyIso (L K : Finset (Finset (Fin 6))) : Prop :=
  ∃ e : Equiv.Perm (Fin 6), L.image (Finset.image e) = K

theorem extend_0 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 0)
    (_hc : ∀ B ∈ lines 0, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 0)) (lines j) := by
  clear _hc
  have h : A ∈ ({{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}} : Finset (Finset (Fin 6))) := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 0 → X ∈ ({{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}} : Finset (Finset (Fin 6)))) A hA hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,1,3,2,4,5], ![0,1,3,2,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,1,3,4,2,5], ![0,1,4,2,3,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,1,3,4,5,2], ![0,1,5,2,3,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,1,2,4,5], ![0,2,3,1,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,1,4,2,5], ![0,2,4,1,3,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,1,4,5,2], ![0,2,5,1,3,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,4,1,2,5], ![0,3,4,1,2,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,4,1,5,2], ![0,3,5,1,2,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![0,3,4,5,1,2], ![0,4,5,1,2,3], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,1,2,4,5], ![1,2,3,0,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,1,4,2,5], ![1,2,4,0,3,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,1,4,5,2], ![1,2,5,0,3,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,4,1,2,5], ![1,3,4,0,2,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,4,1,5,2], ![1,3,5,0,2,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,0,4,5,1,2], ![1,4,5,0,2,3], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,4,0,1,2,5], ![2,3,4,0,1,5], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,4,0,1,5,2], ![2,3,5,0,1,4], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,4,0,5,1,2], ![2,4,5,0,1,3], by decide, by decide⟩, by decide⟩
  · exact ⟨1, ⟨![3,4,5,0,1,2], ![3,4,5,0,1,2], by decide, by decide⟩, by decide⟩

theorem extend_1 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 1)
    (hc : ∀ B ∈ lines 1, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 1)) (lines j) := by
  have h : A = {0,3,4} ∨ A = {0,3,5} ∨ A = {0,4,5} ∨ A = {1,3,4} ∨ A = {1,3,5} ∨ A = {1,4,5} ∨ A = {2,3,4} ∨ A = {2,3,5} ∨ A = {2,4,5} ∨ A = {3,4,5} := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 1 → (X ∩ {0,1,2}).card ≤ 1 → X = {0,3,4} ∨ X = {0,3,5} ∨ X = {0,4,5} ∨ X = {1,3,4} ∨ X = {1,3,5} ∨ X = {1,4,5} ∨ X = {2,3,4} ∨ X = {2,3,5} ∨ X = {2,4,5} ∨ X = {3,4,5}) A hA hn (hc {0,1,2} (by decide))
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![0,1,2,3,5,4], ![0,1,2,3,5,4], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![0,1,2,5,3,4], ![0,1,2,4,5,3], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,0,2,3,4,5], ![1,0,2,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,0,2,3,5,4], ![1,0,2,3,5,4], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,0,2,5,3,4], ![1,0,2,4,5,3], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,2,0,3,4,5], ![2,0,1,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,2,0,3,5,4], ![2,0,1,3,5,4], by decide, by decide⟩, by decide⟩
  · exact ⟨2, ⟨![1,2,0,5,3,4], ![2,0,1,4,5,3], by decide, by decide⟩, by decide⟩
  · exact ⟨3, ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩, by decide⟩

theorem extend_2 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 2)
    (hc : ∀ B ∈ lines 2, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 2)) (lines j) := by
  have h : A = {1,3,5} ∨ A = {1,4,5} ∨ A = {2,3,5} ∨ A = {2,4,5} := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 2 → (X ∩ {0,1,2}).card ≤ 1 → (X ∩ {0,3,4}).card ≤ 1 → X = {1,3,5} ∨ X = {1,4,5} ∨ X = {2,3,5} ∨ X = {2,4,5}) A hA hn (hc {0,1,2} (by decide)) (hc {0,3,4} (by decide))
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨4, ⟨![0,2,1,3,4,5], ![0,2,1,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨4, ⟨![0,2,1,4,3,5], ![0,2,1,4,3,5], by decide, by decide⟩, by decide⟩
  · exact ⟨4, ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩, by decide⟩
  · exact ⟨4, ⟨![0,1,2,4,3,5], ![0,1,2,4,3,5], by decide, by decide⟩, by decide⟩

theorem extend_3 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 3)
    (hc : ∀ B ∈ lines 3, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 3)) (lines j) := by
  have h : False := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 3 → (X ∩ {0,1,2}).card ≤ 1 → (X ∩ {3,4,5}).card ≤ 1 → False) A hA hn (hc {0,1,2} (by decide)) (hc {3,4,5} (by decide))
  exact h.elim

theorem extend_4 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 4)
    (hc : ∀ B ∈ lines 4, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 4)) (lines j) := by
  have h : A = {1,4,5} := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 4 → (X ∩ {0,1,2}).card ≤ 1 → (X ∩ {0,3,4}).card ≤ 1 → (X ∩ {2,3,5}).card ≤ 1 → X = {1,4,5}) A hA hn (hc {0,1,2} (by decide)) (hc {0,3,4} (by decide)) (hc {2,3,5} (by decide))
  subst A
  exact ⟨5, ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩, by decide⟩

theorem extend_5 (A : Finset (Fin 6)) (hA : A.card = 3) (hn : A ∉ lines 5)
    (hc : ∀ B ∈ lines 5, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines 5)) (lines j) := by
  have h : False := (by decide : ∀ X : Finset (Fin 6), X.card = 3 → X ∉ lines 5 → (X ∩ {0,1,2}).card ≤ 1 → (X ∩ {0,3,4}).card ≤ 1 → (X ∩ {2,3,5}).card ≤ 1 → (X ∩ {1,4,5}).card ≤ 1 → False) A hA hn (hc {0,1,2} (by decide)) (hc {0,3,4} (by decide)) (hc {2,3,5} (by decide)) (hc {1,4,5} (by decide))
  exact h.elim

theorem extend_lines (i : Fin 6) (A : Finset (Fin 6)) (hA : A.card = 3)
    (hn : A ∉ lines i) (hc : ∀ B ∈ lines i, (A ∩ B).card ≤ 1) :
    ∃ j, FamilyIso (insert A (lines i)) (lines j) := by
  fin_cases i
  · exact extend_0 A hA hn hc
  · exact extend_1 A hA hn hc
  · exact extend_2 A hA hn hc
  · exact extend_3 A hA hn hc
  · exact extend_4 A hA hn hc
  · exact extend_5 A hA hn hc

theorem classify_lines (L : Finset (Finset (Fin 6))) (h : GoodLines L) :
    ∃ i, FamilyIso L (lines i) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨0, Equiv.refl _, by decide⟩
  | insert A L hn ih =>
    have h' : GoodLines L := by
      exact ⟨fun B hB => h.1 B (Finset.mem_insert_of_mem hB),
        fun B hB C hC => h.2 B (Finset.mem_insert_of_mem hB) C (Finset.mem_insert_of_mem hC)⟩
    obtain ⟨i,e,he⟩ := ih h'
    have hA : (A.image e).card = 3 := by
      rw [Finset.card_image_of_injective _ e.injective]
      exact h.1 A (Finset.mem_insert_self _ _)
    have hn' : A.image e ∉ lines i := by
      rw [← he]
      intro hmem
      obtain ⟨B,hB,hBA⟩ := Finset.mem_image.mp hmem
      have heq := (Finset.image_injective e.injective) hBA
      exact hn (heq ▸ hB)
    have hc : ∀ B ∈ lines i, (A.image e ∩ B).card ≤ 1 := by
      intro B hB
      rw [← he] at hB
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hB
      rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective]
      exact h.2 A (Finset.mem_insert_self _ _) C (Finset.mem_insert_of_mem hC) (fun heq => hn (heq ▸ hC))
    obtain ⟨j,d,hd⟩ := extend_lines i (A.image e) hA hn' hc
    refine ⟨j,e.trans d,?_⟩
    have hcomp : (Finset.image (⇑d)) ∘ (Finset.image (⇑e)) =
        Finset.image (⇑(e.trans d)) := by
      funext B
      rw [Function.comp_apply, Finset.image_image]
      rfl
    rw [← hd, ← he, ← Finset.image_insert, Finset.image_image, hcomp]

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

def lineFamily {n : ℕ} (r : Finset (Fin n) → ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A => A.card = 3 ∧ r A = 2)

theorem mem_lineFamily {n : ℕ} (r : Finset (Fin n) → ℕ) (A : Finset (Fin n)) :
    A ∈ lineFamily r ↔ A.card = 3 ∧ r A = 2 := by
  simp [lineFamily]

theorem rank3_good {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) (hc : IsCosimple r) (hR : r Finset.univ = 3) :
    GoodLines (lineFamily r) := by
  constructor
  · intro A hA
    exact ((mem_lineFamily r A).mp hA).1
  · intro A hA B hB hne
    obtain ⟨ha, hra⟩ := (mem_lineFamily r A).mp hA
    obtain ⟨hb, hrb⟩ := (mem_lineFamily r B).mp hB
    have hnot : A ∩ B ≠ A := by
      intro h
      have hsub := Finset.inter_eq_left.mp h
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hI := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hnot⟩)
    have hcard := Finset.card_union_add_card_inter A B
    have hU : 4 ≤ (A ∪ B).card := by omega
    have hrU := rank_large hr hc hU
    have hrI := hs (A ∩ B) (by omega)
    have hsub := hr.2.2 A B
    omega

theorem rank3_formula {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) (hc : IsCosimple r) (hR : r Finset.univ = 3)
    (A : Finset (Fin 6)) :
    r A = if A.card ≤ 2 then A.card else if A ∈ lineFamily r then 2 else 3 := by
  split
  · rename_i h
    exact hs A h
  · rename_i h
    split
    · rename_i h'
      exact ((mem_lineFamily r A).mp h').2
    · rename_i h'
      have hl := rank_at_least_two hr hs (A := A) (by omega)
      have hu := hr.2.1 A Finset.univ (Finset.subset_univ _)
      by_cases hA : 4 ≤ A.card
      · rw [rank_large hr hc hA, hR]
      · have hn : r A ≠ 2 := fun he => h' ((mem_lineFamily r A).mpr ⟨by omega, he⟩)
        omega

theorem catalog_formula (i : Fin 6) (A : Finset (Fin 6)) :
    sixElementCatalog (catalogIndex i) A =
      if A.card ≤ 2 then A.card else if A ∈ lines i then 2 else 3 := by
  revert A
  fin_cases i <;> decide

theorem iso_refl {n : ℕ} (r : Finset (Fin n) → ℕ) : IsIso r r := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩
  intro A
  simp

theorem iso_eqv {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) :
    ∃ e : Equiv.Perm (Fin n), ∀ A, s (A.image e) = r A := by
  obtain ⟨f,g,hf,hg,h⟩ := h
  exact ⟨⟨f,g,hf,hg⟩, h⟩

theorem iso_rank3 {r : Finset (Fin 6) → ℕ} (hr : IsRankMatroid r)
    (hs : IsSimple r) (hc : IsCosimple r) (hR : r Finset.univ = 3) (i : Fin 6)
    (h : FamilyIso (lineFamily r) (lines i)) :
    IsIso r (sixElementCatalog (catalogIndex i)) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,e.symm,e.symm_apply_apply,e.apply_symm_apply,?_⟩
  intro A
  have hmem : A.image e ∈ lines i ↔ A ∈ lineFamily r := by
    rw [← he]
    constructor
    · intro h'
      obtain ⟨B,hB,hBA⟩ := Finset.mem_image.mp h'
      exact (Finset.image_injective e.injective hBA) ▸ hB
    · intro h'
      exact Finset.mem_image_of_mem _ h'
  rw [catalog_formula, rank3_formula hr hs hc hR A,
    Finset.card_image_of_injective _ e.injective]
  simp only [hmem]

theorem classify_simple_cosimple (r : Finset (Fin 6) → ℕ) (hr : IsRankMatroid r)
    (hs : IsSimple r) (hc : IsCosimple r) :
    ∃ i : Fin 8, IsIso r (sixElementCatalog i) := by
  have h := rank_range hr hs hc
  by_cases h2 : r Finset.univ = 2
  · rw [rank_two_uniform hr hs h2]
    exact ⟨0, iso_refl _⟩
  by_cases h4 : r Finset.univ = 4
  · rw [rank_four_uniform hr hc h4]
    exact ⟨1, iso_refl _⟩
  have h3 : r Finset.univ = 3 := by omega
  obtain ⟨i,hi⟩ := classify_lines (lineFamily r) (rank3_good hr hs hc h3)
  exact ⟨catalogIndex i, iso_rank3 hr hs hc h3 i hi⟩

theorem image_univ_perm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Finset.univ.image e = Finset.univ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact e.surjective x

theorem image_complement_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (Finset.univ \ A).image e = Finset.univ \ A.image e := by
  rw [Finset.image_sdiff _ _ e.injective, image_univ_perm]

theorem iso_total {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) :
    r Finset.univ = s Finset.univ := by
  obtain ⟨e,he⟩ := iso_eqv h
  have h' := he Finset.univ
  rw [image_univ_perm] at h'
  exact h'.symm

theorem iso_lineCount {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) :
    (lineFamily r).card = (lineFamily s).card := by
  obtain ⟨e,he⟩ := iso_eqv h
  have hL : (lineFamily r).image (Finset.image e) = lineFamily s := by
    ext A
    constructor
    · intro hA
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
      rw [mem_lineFamily, Finset.card_image_of_injective _ e.injective, he]
      exact (mem_lineFamily _ _).mp hB
    · intro hA
      let B := A.image e.symm
      have hBA : B.image e = A := by simp [B, Finset.image_image, Function.comp_def]
      apply Finset.mem_image.mpr
      refine ⟨B, ?_, hBA⟩
      rw [mem_lineFamily, ← he B, hBA]
      rw [show B.card = A.card by exact Finset.card_image_of_injective _ e.symm.injective]
      exact (mem_lineFamily _ _).mp hA
  rw [← hL, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

theorem iso_symm {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) : IsIso s r := by
  obtain ⟨e,he⟩ := iso_eqv h
  refine ⟨e.symm,e,e.apply_symm_apply,e.symm_apply_apply,?_⟩
  intro A
  rw [← he, Finset.image_image]
  simp [Function.comp_def]

theorem iso_connected {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s)
    (hc : Is3Connected r) : Is3Connected s := by
  obtain ⟨e,he⟩ := iso_eqv (iso_symm h)
  have htotal := iso_total h
  constructor
  · intro A h1 h2
    have hec := Finset.card_image_of_injective A e.injective
    have hh := hc.1 (A.image e) (by omega) (by omega)
    rw [← image_complement_perm, he, he, htotal] at hh
    exact hh
  · intro A h1 h2
    have hec := Finset.card_image_of_injective A e.injective
    have hh := hc.2 (A.image e) (by omega) (by omega)
    rw [← image_complement_perm, he, he, htotal] at hh
    exact hh

theorem not_connected_R6 : ¬ Is3Connected rankR6 := by
  intro h
  have hh := h.2 {0,1,2} (by decide) (by decide)
  exact (by decide : ¬ (rankR6 Finset.univ + 2 ≤ rankR6 {0,1,2} + rankR6 (Finset.univ \ {0,1,2}))) hh

theorem classify_connected (r : Finset (Fin 6) → ℕ) (hr : IsRankMatroid r)
    (hc : Is3Connected r) : ∃ i : Fin 7, IsIso r (sixElementCatalog i.castSucc) := by
  obtain ⟨hs,hcs⟩ := connected_simple_cosimple hr hc
  obtain ⟨i,hi⟩ := classify_simple_cosimple r hr hs hcs
  have hne : i ≠ 7 := by
    intro he
    subst i
    exact not_connected_R6 (iso_connected hi hc)
  have hib : i.val < 7 := by
    have h := i.isLt
    by_contra! hf
    apply hne
    apply Fin.ext
    omega
  refine ⟨⟨i.val,hib⟩,?_⟩
  have hcast : (⟨i.val,hib⟩ : Fin 7).castSucc = i := Fin.ext rfl
  rwa [hcast]

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

theorem rankCatalog (i : Fin 8) : IsRankMatroid (sixElementCatalog i) := by
  fin_cases i
  · exact uniform_matroid 6 2
  · exact uniform_matroid 6 4
  · exact uniform_matroid 6 3
  · change IsRankMatroid rankP6
    unfold rankP6
    apply paving_matroid
    intro A ha B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl
    all_goals rcases hb with rfl
    all_goals decide
  · change IsRankMatroid rankQ6
    unfold rankQ6
    apply paving_matroid
    intro A ha B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    all_goals rcases hb with rfl | rfl
    all_goals decide
  · change IsRankMatroid rankW3
    unfold rankW3
    apply paving_matroid
    intro A ha B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    all_goals rcases hb with rfl | rfl | rfl
    all_goals decide
  · change IsRankMatroid rankMK4
    unfold rankMK4
    apply paving_matroid
    intro A ha B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl
    all_goals rcases hb with rfl | rfl | rfl | rfl
    all_goals decide
  · change IsRankMatroid rankR6
    unfold rankR6
    apply paving_matroid
    intro A ha B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    all_goals rcases hb with rfl | rfl
    all_goals decide

theorem simpleCatalog (i : Fin 8) : IsSimple (sixElementCatalog i) := by
  fin_cases i <;> unfold IsSimple <;> decide

theorem cosimpleCatalog (i : Fin 8) : IsCosimple (sixElementCatalog i) := by
  fin_cases i <;> unfold IsCosimple IsSimple <;> decide

theorem connectCatalog (i : Fin 7) : Is3Connected (sixElementCatalog i.castSucc) := by
  fin_cases i <;> unfold Is3Connected <;> decide

theorem connected_iff_index (i : Fin 8) : Is3Connected (sixElementCatalog i) ↔ i ≠ 7 := by
  fin_cases i
  · exact iff_of_true (connectCatalog 0) (by decide)
  · exact iff_of_true (connectCatalog 1) (by decide)
  · exact iff_of_true (connectCatalog 2) (by decide)
  · exact iff_of_true (connectCatalog 3) (by decide)
  · exact iff_of_true (connectCatalog 4) (by decide)
  · exact iff_of_true (connectCatalog 5) (by decide)
  · exact iff_of_true (connectCatalog 6) (by decide)
  · exact iff_of_false not_connected_R6 (by decide)

def catalogKey : Fin 8 → ℕ × ℕ × Bool
  | 0 => (2,20,true)
  | 1 => (4,0,true)
  | 2 => (3,0,true)
  | 3 => (3,1,true)
  | 4 => (3,2,true)
  | 5 => (3,3,true)
  | 6 => (3,4,true)
  | 7 => (3,2,false)

theorem catalogKey_values (i : Fin 8) : catalogKey i =
    ((sixElementCatalog i) Finset.univ, (lineFamily (sixElementCatalog i)).card, decide (i ≠ 7)) := by
  fin_cases i <;> decide

theorem catalog_distinct (i j : Fin 8) (hne : i ≠ j) : ¬ IsIso (sixElementCatalog i) (sixElementCatalog j) := by
  intro h
  have hconn : i ≠ 7 ↔ j ≠ 7 := by
    rw [← connected_iff_index, ← connected_iff_index]
    exact ⟨iso_connected h, iso_connected (iso_symm h)⟩
  have he : catalogKey i = catalogKey j := by
    rw [catalogKey_values, catalogKey_values, iso_total h, iso_lineCount h]
    simp only [hconn]
  exact hne ((by decide : ∀ i j : Fin 8, catalogKey i = catalogKey j → i = j) i j he)

theorem graphic_eq : rankMK4 = graphicRankK4 := by
  funext A
  exact (by decide : ∀ X : Finset (Fin 6), rankMK4 X = graphicRankK4 X) A

theorem circuitMK4 : IsCircuitHyperplane rankMK4 {1,4,5} := by
  unfold IsCircuitHyperplane
  decide

theorem relaxMK4 : relaxRank rankMK4 {1,4,5} = rankW3 := by
  funext A
  exact (by decide : ∀ X : Finset (Fin 6), relaxRank rankMK4 {1,4,5} X = rankW3 X) A

theorem dual_uniform : dualRank (uniformRank 2 6) = uniformRank 4 6 := by
  funext A
  exact (by decide : ∀ X : Finset (Fin 6), dualRank (uniformRank 2 6) X = uniformRank 4 6 X) A

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

theorem selfdual_uniformRank_3_6 : IsIso (dualRank (uniformRank 3 6)) (uniformRank 3 6) := by
  refine ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide, ?_⟩
  decide

theorem selfdual_rankP6 : IsIso (dualRank rankP6) rankP6 := by
  refine ⟨![3,4,5,0,1,2], ![3,4,5,0,1,2], by decide, by decide, ?_⟩
  decide

theorem selfdual_rankQ6 : IsIso (dualRank rankQ6) rankQ6 := by
  refine ⟨![5,1,2,3,4,0], ![5,1,2,3,4,0], by decide, by decide, ?_⟩
  decide

theorem selfdual_rankR6 : IsIso (dualRank rankR6) rankR6 := by
  refine ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide, ?_⟩
  decide

theorem selfdual_rankW3 : IsIso (dualRank rankW3) rankW3 := by
  refine ⟨![1,0,4,5,2,3], ![1,0,4,5,2,3], by decide, by decide, ?_⟩
  decide

theorem selfdual_rankMK4 : IsIso (dualRank rankMK4) rankMK4 := by
  refine ⟨![0,1,4,3,2,5], ![0,1,4,3,2,5], by decide, by decide, ?_⟩
  decide

end OMA.Aux_mo_177242

namespace OMA.Aux_mo_177242
open OMA.S_mo_177242

theorem iso_dual {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) :
    IsIso (dualRank r) (dualRank s) := by
  obtain ⟨e,he⟩ := iso_eqv h
  refine ⟨e,e.symm,e.symm_apply_apply,e.apply_symm_apply,?_⟩
  intro A
  have hh := he (Finset.univ \ A)
  rw [image_complement_perm] at hh
  unfold dualRank
  rw [Finset.card_image_of_injective _ e.injective, hh, ← iso_total h]

theorem dual_twice {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r) :
    dualRank (dualRank r) = r := by
  funext A
  have h := dual_exact (dual_matroid hr) A
  have h' := dual_exact hr (Finset.univ \ A)
  have h'' := dual_exact hr Finset.univ
  have hcard := complement_card A
  have hA := card_bound A
  have hz := hr.1 ∅
  have he : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
  rw [he] at h'
  simp only [Finset.sdiff_self, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at h'' hz
  omega

theorem F7_rank : IsRankMatroid rankF7 := by
  unfold rankF7
  apply paving_matroid
  intro A ha B hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem F7Minus_rank : IsRankMatroid rankF7Minus := by
  unfold rankF7Minus
  apply paving_matroid
  intro A ha B hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem paving_conn_seven (L : List (Finset (Fin 7))) : Is3Connected (pavingRank3 L) := by
  have hR : pavingRank3 L Finset.univ = 3 := (paving_bounds L _).2.2.1 (by decide)
  constructor
  · intro A h1 h2
    have ha := paving_bounds L A
    have hb := paving_bounds L (Finset.univ \ A)
    have hcard := complement_card A
    omega
  · intro A h1 h2
    have ha := paving_bounds L A
    have hb := paving_bounds L (Finset.univ \ A)
    have hcard := complement_card A
    omega

theorem F7_conn : Is3Connected rankF7 := by
  exact paving_conn_seven _

theorem F7Minus_conn : Is3Connected rankF7Minus := by
  exact paving_conn_seven _

theorem dual_connected {n : ℕ} {r : Finset (Fin n) → ℕ} (hr : IsRankMatroid r)
    (hc : Is3Connected r) : Is3Connected (dualRank r) := by
  have hR := dual_exact hr Finset.univ
  have hz := hr.1 ∅
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sdiff_self, Finset.card_empty] at hR hz
  have h : ∀ A : Finset (Fin n), dualRank r A + dualRank r (Finset.univ \ A) + r Finset.univ =
      dualRank r Finset.univ + r A + r (Finset.univ \ A) := by
    intro A
    have ha := dual_exact hr A
    have hb := dual_exact hr (Finset.univ \ A)
    have he : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
    rw [he] at hb
    have hcard := complement_card A
    have hbound := card_bound A
    omega
  constructor
  · intro A h1 h2
    have hh := hc.1 A h1 h2
    have hh' := h A
    omega
  · intro A h1 h2
    have hh := hc.2 A h1 h2
    have hh' := h A
    omega

theorem F7MinusDual_conn : Is3Connected (dualRank rankF7Minus) :=
  dual_connected F7Minus_rank F7Minus_conn

theorem F7_circuit : IsCircuitHyperplane rankF7 {2,4,5} := by
  unfold IsCircuitHyperplane
  decide

theorem F7_relax : relaxRank rankF7 {2,4,5} = rankF7Minus := by
  funext A
  by_cases h : A = {2,4,5}
  · subst A
    decide
  · simp [relaxRank, rankF7, rankF7Minus, pavingRank3, h]

theorem F7Minus_not_F7 : ¬ IsIso rankF7Minus rankF7 := by
  intro h
  have hh := iso_lineCount h
  exact (by decide : (lineFamily rankF7Minus).card ≠ (lineFamily rankF7).card) hh

theorem F7MinusDual_not_F7Minus : ¬ IsIso (dualRank rankF7Minus) rankF7Minus := by
  intro h
  exact (by decide : dualRank rankF7Minus Finset.univ ≠ rankF7Minus Finset.univ) (iso_total h)

theorem F7Minus_not_F7Dual : ¬ IsIso rankF7Minus (dualRank rankF7) := by
  intro h
  exact (by decide : rankF7Minus Finset.univ ≠ dualRank rankF7 Finset.univ) (iso_total h)

theorem F7MinusDual_not_F7 : ¬ IsIso (dualRank rankF7Minus) rankF7 := by
  intro h
  exact (by decide : dualRank rankF7Minus Finset.univ ≠ rankF7 Finset.univ) (iso_total h)

theorem F7MinusDual_not_F7Dual : ¬ IsIso (dualRank rankF7Minus) (dualRank rankF7) := by
  intro h
  have hh := iso_dual h
  rw [dual_twice F7Minus_rank, dual_twice F7_rank] at hh
  exact F7Minus_not_F7 hh

end OMA.Aux_mo_177242

theorem OMA.solution : type_of% @OMA.S_mo_177242.main := by
  exact ⟨fun i => ⟨OMA.Aux_mo_177242.rankCatalog i, OMA.Aux_mo_177242.simpleCatalog i,
      OMA.Aux_mo_177242.cosimpleCatalog i⟩,
    OMA.Aux_mo_177242.connectCatalog,
    OMA.Aux_mo_177242.not_connected_R6,
    OMA.Aux_mo_177242.catalog_distinct,
    OMA.Aux_mo_177242.classify_connected,
    OMA.Aux_mo_177242.classify_simple_cosimple,
    ⟨OMA.Aux_mo_177242.graphic_eq, OMA.Aux_mo_177242.circuitMK4,
      OMA.Aux_mo_177242.relaxMK4, OMA.Aux_mo_177242.dual_uniform,
      OMA.Aux_mo_177242.selfdual_uniformRank_3_6, OMA.Aux_mo_177242.selfdual_rankP6,
      OMA.Aux_mo_177242.selfdual_rankQ6, OMA.Aux_mo_177242.selfdual_rankR6,
      OMA.Aux_mo_177242.selfdual_rankW3, OMA.Aux_mo_177242.selfdual_rankMK4⟩,
    ⟨OMA.Aux_mo_177242.F7_rank, OMA.Aux_mo_177242.F7_conn,
      OMA.Aux_mo_177242.F7_circuit, OMA.Aux_mo_177242.F7_relax,
      OMA.Aux_mo_177242.F7Minus_rank, OMA.Aux_mo_177242.F7Minus_conn,
      OMA.Aux_mo_177242.dual_matroid OMA.Aux_mo_177242.F7Minus_rank,
      OMA.Aux_mo_177242.F7MinusDual_conn,
      OMA.Aux_mo_177242.F7MinusDual_not_F7Minus, OMA.Aux_mo_177242.F7Minus_not_F7,
      OMA.Aux_mo_177242.F7Minus_not_F7Dual, OMA.Aux_mo_177242.F7MinusDual_not_F7,
      OMA.Aux_mo_177242.F7MinusDual_not_F7Dual⟩⟩

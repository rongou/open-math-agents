import OMAStatements.S_mo_186126
import Mathlib

namespace W227Corr

open Classical

open OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorSampling

variable {E : Type*}

theorem split_card (S : Finset (Finset E)) (P Q : Finset E → Prop) :
    (S.filter P).card = (S.filter fun T => P T ∧ Q T).card +
      (S.filter fun T => P T ∧ ¬ Q T).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter P) Q,
    Finset.filter_filter, Finset.filter_filter]

theorem split_card' (S : Finset (Finset E)) (P Q R1 R2 : Finset E → Prop) [DecidablePred P]
    [DecidablePred R1] [DecidablePred R2] (h1 : ∀ T, (P T ∧ ¬ Q T) ↔ R1 T)
    (h2 : ∀ T, (P T ∧ Q T) ↔ R2 T) :
    (S.filter P).card = (S.filter R2).card + (S.filter R1).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter P) Q,
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1; ext T; simp only [Finset.mem_filter, h2]
  · congr 1; ext T; simp only [Finset.mem_filter, h1]

theorem fits_cons_del (T : Finset E) (e : E) (r d : List E) :
    fits T r (e :: d) ↔ fits T r d ∧ ¬ e ∈ T := by
  unfold fits; simp only [List.mem_cons, forall_eq_or_imp]; tauto

theorem fits_cons_req (T : Finset E) (e : E) (r d : List E) :
    fits T (e :: r) d ↔ fits T r d ∧ e ∈ T := by
  unfold fits; simp only [List.mem_cons, forall_eq_or_imp]; tauto

theorem fits_append (T : Finset E) (a b r d : List E) :
    fits T (a ++ r) (b ++ d) ↔ fits T r d ∧ fits T a b := by
  unfold fits; simp only [List.mem_append]; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => h1 e (Or.inr he), fun e he => h2 e (Or.inr he)⟩,
      ⟨fun e he => h1 e (Or.inl he), fun e he => h2 e (Or.inl he)⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun e he => he.elim (h3 e) (h1 e), fun e he => he.elim (h4 e) (h2 e)⟩

theorem force_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((S.filter fun T => fits T [] d).card : ℤ)) :
    ∀ req del, force oracle req del = ((S.filter fun T => fits T req del).card : ℤ) := by
  intro req
  induction req with
  | nil => intro del; simp only [force]; exact h del
  | cons e req ih =>
    intro del
    simp only [force]
    rw [ih, ih, split_card' S (fun T => fits T req del) (fun T => e ∈ T)
      (fun T => fits T req (e :: del)) (fun T => fits T (e :: req) del)
      (fun T => (fits_cons_del T e req del).symm) (fun T => (fits_cons_req T e req del).symm)]
    push_cast; ring

theorem avoid_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((S.filter fun T => fits T [] d).card : ℤ)) :
    ∀ pats req del, avoid oracle pats req del =
      ((S.filter fun T => fits T req del ∧ ∀ p ∈ pats, ¬ fits T p.1 p.2).card : ℤ) := by
  intro pats
  induction pats with
  | nil =>
    intro req del
    simp only [avoid, force_eq S oracle h]
    congr 2; apply Finset.filter_congr; intro T _; simp
  | cons b rest ih =>
    intro req del
    simp only [avoid]
    rw [ih, ih, split_card' S (fun T => fits T req del ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)
      (fun T => fits T b.1 b.2)
      (fun T => fits T req del ∧ ∀ p ∈ b :: rest, ¬ fits T p.1 p.2)
      (fun T => fits T (b.1 ++ req) (b.2 ++ del) ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)
      (fun T => by simp only [List.mem_cons, forall_eq_or_imp]; tauto)
      (fun T => by rw [fits_append]; tauto)]
    push_cast; ring

theorem decode_spec [DecidableEq E] (CF : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hw : ∀ r d, ways r d = (CF.filter fun T => fits T r d).card) :
    ∀ es r d, (∀ T ∈ CF, ∀ e ∈ T, e ∈ es ∨ e ∈ r ∨ e ∈ d) →
      (∀ i < ways r d, decode ways es r d i ∈ CF ∧ fits (decode ways es r d i) r d) ∧
      (∀ i < ways r d, ∀ j < ways r d, decode ways es r d i = decode ways es r d j → i = j) := by
  intro es
  induction es with
  | nil =>
    intro r d hc
    have key : ∀ T ∈ CF.filter (fun T => fits T r d), T = r.toFinset := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨hT, h1, h2⟩ := hT
      ext e; rw [List.mem_toFinset]
      constructor
      · intro he
        rcases hc T hT e he with h | h | h
        · simp at h
        · exact h
        · exact absurd he (h2 e h)
      · exact h1 e
    have hle : ways r d ≤ 1 := by
      rw [hw]; exact Finset.card_le_one.2 fun a ha b hb => (key a ha).trans (key b hb).symm
    refine ⟨fun i hi => ?_, fun i hi j hj _ => by omega⟩
    rw [hw] at hi
    obtain ⟨T, hT⟩ := Finset.card_pos.1 (by omega : 0 < (CF.filter fun T => fits T r d).card)
    have := key T hT
    simp only [decode]
    rw [← this]; exact Finset.mem_filter.1 hT
  | cons e es ih =>
    intro r d hc
    have hc1 : ∀ T ∈ CF, ∀ x ∈ T, x ∈ es ∨ x ∈ r ∨ x ∈ e :: d := by
      intro T hT x hx
      rcases hc T hT x hx with h | h | h
      · rcases List.mem_cons.1 h with h | h
        · right; right; exact List.mem_cons.2 (Or.inl h)
        · left; exact h
      · right; left; exact h
      · right; right; exact List.mem_cons.2 (Or.inr h)
    have hc2 : ∀ T ∈ CF, ∀ x ∈ T, x ∈ es ∨ x ∈ e :: r ∨ x ∈ d := by
      intro T hT x hx
      rcases hc T hT x hx with h | h | h
      · rcases List.mem_cons.1 h with h | h
        · right; left; exact List.mem_cons.2 (Or.inl h)
        · left; exact h
      · right; left; exact List.mem_cons.2 (Or.inr h)
      · right; right; exact h
    obtain ⟨A1, B1⟩ := ih r (e :: d) hc1
    obtain ⟨A2, B2⟩ := ih (e :: r) d hc2
    have hsplit : ways r d = ways r (e :: d) + ways (e :: r) d := by
      rw [hw, hw, hw, split_card' CF (fun T => fits T r d) (fun T => e ∈ T)
        (fun T => fits T r (e :: d)) (fun T => fits T (e :: r) d)
        (fun T => (fits_cons_del T e r d).symm) (fun T => (fits_cons_req T e r d).symm), add_comm]
    have dec : ∀ i, decode ways (e :: es) r d i = if i < ways r (e :: d)
        then decode ways es r (e :: d) i
        else decode ways es (e :: r) d (i - ways r (e :: d)) := by
      intro i; rfl
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rw [dec]
      split_ifs with h
      · obtain ⟨m, f⟩ := A1 i h
        exact ⟨m, ((fits_cons_del _ _ _ _).1 f).1⟩
      · obtain ⟨m, f⟩ := A2 (i - ways r (e :: d)) (by omega)
        exact ⟨m, ((fits_cons_req _ _ _ _).1 f).1⟩
    · rw [dec, dec] at hij
      split_ifs at hij with h1 h2 h2
      · exact B1 i h1 j h2 hij
      · exfalso
        have f1 := ((fits_cons_del _ _ _ _).1 (A1 i h1).2).2
        have f2 := ((fits_cons_req _ _ _ _).1 (A2 (j - ways r (e :: d)) (by omega)).2).2
        rw [hij] at f1; exact f1 f2
      · exfalso
        have f1 := ((fits_cons_del _ _ _ _).1 (A1 j h2).2).2
        have f2 := ((fits_cons_req _ _ _ _).1 (A2 (i - ways r (e :: d)) (by omega)).2).2
        rw [← hij] at f1; exact f1 f2
      · have := B2 _ (by omega) _ (by omega) hij
        omega

end W227Corr

open Classical in
open OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
  OMA.S_mo_186126.CorridorSampling in
theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  have hor : ∀ d, ordinaryTreeCount r c d =
      (((trees r c).filter fun T => fits T [] d).card : ℤ) := by
    intro d
    unfold ordinaryTreeCount trees
    congr 2
    rw [Finset.filter_filter]
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, fits, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => (Finset.mem_sdiff.1 (h1 hx)).1, h2, fun e he heT => ?_⟩
      exact (Finset.mem_sdiff.1 (h1 heT)).2 (List.mem_toFinset.2 he)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x hx => Finset.mem_sdiff.2 ⟨h1 hx, fun hd => h3 x
        (List.mem_toFinset.1 hd) hx⟩, h2⟩
  have hpat : ∀ T ∈ trees r c, (∀ p ∈ patterns r c, ¬ fits T p.1 p.2) ↔ ¬ hasCorridor T := by
    intro T hT
    have hsub : T ⊆ gridEdges r c := by
      unfold trees at hT; exact Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
    have hg : ∀ v w, s(v, w) ∈ T → (grid r c).Adj v w := by
      intro v w h
      have := hsub h
      unfold gridEdges at this
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    rw [← not_iff_not]; push_neg
    try simp only [not_not]
    constructor
    · rintro ⟨p, hp, hf⟩
      unfold patterns at hp
      rw [List.mem_map] at hp
      obtain ⟨⟨v, a, b⟩, ht, rfl⟩ := hp
      rw [Finset.mem_toList, Finset.mem_filter] at ht
      have hop := ht.2
      refine ⟨v, a, b, hop, fun w => ?_⟩
      obtain ⟨h1, h2⟩ := hf
      simp only [pattern, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, List.not_mem_nil, or_false] at h1 h2
      rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro ⟨hw, hvw⟩
        by_contra hne
        push_neg at hne
        exact h2 _ ⟨w, ⟨hg v w hw, hne.1, hne.2⟩, rfl⟩ hw
      · rintro (rfl | rfl)
        · exact ⟨h1 _ (Or.inl rfl), (grid r c).ne_of_adj hop.1⟩
        · exact ⟨h1 _ (Or.inr rfl), (grid r c).ne_of_adj hop.2.1⟩
    · rintro ⟨v, a, b, hop, hadj⟩
      refine ⟨pattern v a b, ?_, ?_⟩
      · unfold patterns
        rw [List.mem_map]
        exact ⟨⟨v, a, b⟩, by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨by simp, hop⟩, rfl⟩
      · constructor
        · simp only [pattern, List.mem_cons, List.not_mem_nil, or_false]
          rintro e (rfl | rfl)
          · have := (hadj a).2 (Or.inl rfl)
            rw [edgeGraph, SimpleGraph.fromEdgeSet_adj] at this; exact this.1
          · have := (hadj b).2 (Or.inr rfl)
            rw [edgeGraph, SimpleGraph.fromEdgeSet_adj] at this; exact this.1
        · simp only [pattern, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          rintro e ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩ he
          have : (edgeGraph T).Adj v w := by
            rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]; exact ⟨he, (grid r c).ne_of_adj hw1⟩
          rcases (hadj w).1 this with h | h
          · exact hw2 h
          · exact hw3 h
  have part1 : ∀ required deleted : List (Edge r c),
      corridorCount r c required deleted =
        (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ) := by
    intro req del
    unfold corridorCount
    rw [W227Corr.avoid_eq (trees r c) _ hor]
    congr 2
    unfold corridorFreeTrees
    rw [Finset.filter_filter]
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, h1, h2⟩; exact ⟨hT, (hpat T hT).1 h2, h1⟩
    · rintro ⟨hT, h1, h2⟩; exact ⟨hT, h2, (hpat T hT).2 h1⟩
  refine ⟨part1, ?_⟩
  set ways : List (Edge r c) → List (Edge r c) → ℕ :=
    fun required deleted => (corridorCount r c required deleted).toNat with hways
  have hw : ∀ rq dl, ways rq dl = ((corridorFreeTrees r c).filter fun T => fits T rq dl).card := by
    intro rq dl; simp only [hways, part1, Int.toNat_natCast]
  have hcov : ∀ T ∈ corridorFreeTrees r c, ∀ e ∈ T,
      e ∈ (gridEdges r c).toList ∨ e ∈ ([] : List (Edge r c)) ∨ e ∈ ([] : List (Edge r c)) := by
    intro T hT e he
    left
    rw [Finset.mem_toList]
    unfold corridorFreeTrees trees at hT
    exact Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).1 he
  obtain ⟨A, B⟩ := W227Corr.decode_spec (corridorFreeTrees r c) ways hw _ [] [] hcov
  have hcard : ways [] [] = (corridorFreeTrees r c).card := by
    rw [hw]; congr 1; apply Finset.filter_true_of_mem; intro T _; simp [fits]
  let f : Fin (corridorFreeTrees r c).card → ↥(corridorFreeTrees r c) := fun i =>
    ⟨decode ways (gridEdges r c).toList [] [] i.val, (A i.val (by rw [hcard]; exact i.2)).1⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have := congrArg Subtype.val hij
    exact Fin.ext (B i.val (by rw [hcard]; exact i.2) j.val (by rw [hcard]; exact j.2) this)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  exact ⟨Equiv.ofBijective f hbij, fun i => rfl⟩

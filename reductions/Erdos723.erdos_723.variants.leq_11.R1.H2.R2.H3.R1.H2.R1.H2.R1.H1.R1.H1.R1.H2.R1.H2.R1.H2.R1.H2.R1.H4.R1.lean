import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Restrict the possible partners of two coordinates at the prescribed medium rows. -/
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- At the 3–6 point the four medium rows partition eight coordinates.
-- Disjoint heavy pairs alone restrict the partners of coordinates 1 and 7.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset
open scoped BigOperators

private abbrev P := Fin 111
private abbrev R := Fin 8 ⊕ Fin 72

private def A (M : R → P → Bool) (p : P) : Finset (Fin 8) :=
  univ.filter fun l : Fin 8 => M (.inl l) p = true

private def B (M : R → P → Bool) (p : P) : Finset (Fin 72) :=
  univ.filter fun l : Fin 72 => M (.inr l) p = true

private def E : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private def C : List (Fin 8 × Fin 8) :=
  (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst

private def heavyPair (i : Fin 16) : Finset (Fin 8) :=
  {C[i.val]!.1, C[i.val]!.2}

private def heavyPairFast : Fin 16 → Finset (Fin 8) :=
  ![{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},
    {2,3},{2,5},{2,6},{3,4},{3,7},{4,6},{5,7},{6,7}]

private def valid (M : R → P → Bool) (S : Finset P) : Prop :=
  S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
  (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
  (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
  (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
  (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
  (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 1

private def word (M : R → P → Bool) (S : Finset P) (e : Equiv.Perm (Fin 8)) : Nat :=
  let G (a b : Fin 8) := decide (b ≠ a ∧ ∃ p ∉ S, M (.inl (e a)) p = true ∧ M (.inl (e b)) p = true)
  (E.zipIdx.map fun ((a, b), i) => if G a b then 2 ^ i else 0).foldr Nat.lor 0


private def M4 : Finset (Finset (Fin 16)) := {{0, 12}, {3, 5}, {4, 11}, {6, 8}}

private def CaseAt56 (target : Finset (Finset (Fin 16))) : Prop :=
  ¬ ∃ M S, valid M S ∧
    word M S (Equiv.refl _) = 0x35a5807 ∧
    (∀ p ∉ S, (A M p).card = 3 → A M p = {2, 4, 7}) ∧
    ∃ (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (q p56 : P),
      (∀ i, A M (c i).val = heavyPair i) ∧
      (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
      q ∉ S ∧ A M q = {3, 5} ∧ (B M q).image r = {(0, 10), (2, 6), (3, 13), (4, 15)} ∧
      p56 ∉ S ∧ A M p56 = {5, 6} ∧
      (B M p56).image (fun b => ({(r b).1, (r b).2} : Finset (Fin 16))) = target

private lemma heavyPair_eq (i : Fin 16) : heavyPair i = heavyPairFast i := by
  fin_cases i <;> decide

private abbrev Coord := Fin 16
private abbrev Foot := Finset Coord
private def endpoints (r : Fin 72 → Coord × Coord) (b : Fin 72) : Foot := {(r b).1, (r b).2}
private def rem36 : Foot := {0,1,3,4,6,7,9,14}

private def PointUnique (M : R → P → Bool) : Prop :=
  ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m

private def Recorded (M : R → P → Bool) (S : Finset P) (c : Coord ≃ ↥S)
    (r : Fin 72 → Coord × Coord) : Prop :=
  ∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2

private lemma endpoint_ne {M : R → P → Bool} {S : Finset P}
    {c : Coord ≃ ↥S} {r : Fin 72 → Coord × Coord} (hr : Recorded M S c r)
    (hmed : ∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) (b : Fin 72) :
    (r b).1 ≠ (r b).2 := by
  intro heq
  have hsub : (S.filter fun p => M (.inr b) p) ⊆ {(c (r b).1).val} := by
    intro p hp
    obtain ⟨hpS, hbp⟩ := Finset.mem_filter.mp hp
    let i := c.symm ⟨p, hpS⟩
    have hci : (c i).val = p := by simp [i]
    have hbi : M (.inr b) (c i).val = true := by rwa [hci]
    have hieq : i = (r b).1 := by simpa [← heq] using (hr b i).mp hbi
    rw [← hci, hieq]
    simp
  have hl := Finset.card_le_card hsub
  rw [hmed b, Finset.card_singleton] at hl
  omega

private lemma edgeAt36 {M : R → P → Bool} {S : Finset P} {c : Coord ≃ ↥S}
    {r : Fin 72 → Coord × Coord} {p : P} (hPP : PointUnique M) (hr : Recorded M S c r)
    (hc : ∀ i, A M (c i).val = heavyPair i)
    (hmed : ∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2)
    (hp : p ∉ S) (hpA : A M p = {3,6}) (hcard : (B M p).card = 4) :
    (B M p).biUnion (endpoints r) = rem36 := by
  have hpair : (↑(B M p) : Set (Fin 72)).PairwiseDisjoint (endpoints r) := by
    intro b hb d hd hne
    change Disjoint (endpoints r b) (endpoints r d)
    rw [Finset.disjoint_left]
    intro i hi hj
    have hb0 : M (.inr b) (c i).val = true := (hr b i).mpr
      (by simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hi)
    have hd0 : M (.inr d) (c i).val = true := (hr d i).mpr
      (by simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hj)
    have hp0 : (c i).val ≠ p := fun he => hp (he ▸ (c i).2)
    exact hne (Sum.inr.inj (hPP _ _ hp0 (.inr b) (.inr d) hb0 (Finset.mem_filter.mp hb).2
      hd0 (Finset.mem_filter.mp hd).2))
  have hsub : (B M p).biUnion (endpoints r) ⊆ rem36 := by
    intro i hi
    obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hi
    have hb0 : M (.inr b) (c i).val = true := (hr b i).mpr
      (by simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hib)
    have hp0 : (c i).val ≠ p := fun he => hp (he ▸ (c i).2)
    have check : ∀ i : Coord, 3 ∉ heavyPairFast i → 6 ∉ heavyPairFast i → i ∈ rem36 := by decide
    apply check i
    · rw [← heavyPair_eq i, ← hc i]
      intro hh
      have hl : (3 : Fin 8) ∈ A M p := by rw [hpA]; simp
      cases hPP _ _ hp0 (.inl 3) (.inr b) (Finset.mem_filter.mp hh).2
        (Finset.mem_filter.mp hl).2 hb0 (Finset.mem_filter.mp hb).2
    · rw [← heavyPair_eq i, ← hc i]
      intro hh
      have hl : (6 : Fin 8) ∈ A M p := by rw [hpA]; simp
      cases hPP _ _ hp0 (.inl 6) (.inr b) (Finset.mem_filter.mp hh).2
        (Finset.mem_filter.mp hl).2 hb0 (Finset.mem_filter.mp hb).2
  apply Finset.eq_of_subset_of_card_le hsub
  have hsize : ((B M p).biUnion (endpoints r)).card = 8 := by
    rw [Finset.card_biUnion hpair]
    calc
      (∑ b ∈ B M p, (endpoints r b).card) = ∑ _b ∈ B M p, (2 : ℕ) := by
        exact Finset.sum_congr rfl (fun b _ => Finset.card_pair (endpoint_ne hr hmed b))
      _ = 8 := by rw [Finset.sum_const, smul_eq_mul, hcard]
  have hrem : rem36.card = 8 := by decide
  exact le_of_eq (hrem.trans hsize.symm)

private def LocalCheck (i : Coord) (opts : Finset Foot) : Prop :=
  ∀ j : Coord, j ∈ rem36 → i ≠ j → Disjoint (heavyPairFast i) (heavyPairFast j) →
    ({i,j} : Foot) ∈ opts

private lemma rowOptions {M : R → P → Bool} {S : Finset P} {c : Coord ≃ ↥S}
    {r : Fin 72 → Coord × Coord} {p : P} (hPP : PointUnique M) (hr : Recorded M S c r)
    (hc : ∀ i, A M (c i).val = heavyPair i)
    (hmed : ∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2)
    (hunion : (B M p).biUnion (endpoints r) = rem36)
    (i : Coord) (hi : i ∈ rem36) (opts : Finset Foot) (hcheck : LocalCheck i opts) :
    ∃ b ∈ B M p, endpoints r b ∈ opts := by
  rw [← hunion] at hi
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hi
  have he : ∃ j, i ≠ j ∧ endpoints r b = {i,j} := by
    change i ∈ ({(r b).1, (r b).2} : Foot) at hib
    simp only [Finset.mem_insert, Finset.mem_singleton] at hib
    rcases hib with h | h
    · exact ⟨(r b).2, fun e => endpoint_ne hr hmed b (h.symm.trans e), by simp [endpoints, h]⟩
    · exact ⟨(r b).1, fun e => endpoint_ne hr hmed b (e.symm.trans h), by
        rw [h]
        exact Finset.pair_comm (r b).1 (r b).2⟩
  obtain ⟨j, hij, hpair⟩ := he
  have hjb : j ∈ endpoints r b := by rw [hpair]; simp
  have hj : j ∈ rem36 := by
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨b, hb, hjb⟩
  have hdis : Disjoint (heavyPairFast i) (heavyPairFast j) := by
    rw [← heavyPair_eq i, ← heavyPair_eq j, ← hc i, ← hc j, Finset.disjoint_left]
    intro a hai haj
    have hci : M (.inr b) (c i).val = true := (hr b i).mpr
      (by simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hib)
    have hcj : M (.inr b) (c j).val = true := (hr b j).mpr
      (by simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hjb)
    have hne : (c i).val ≠ (c j).val := fun e => hij (c.injective (Subtype.ext e))
    cases hPP _ _ hne (.inl a) (.inr b) (Finset.mem_filter.mp hai).2
      (Finset.mem_filter.mp haj).2 hci hcj
  refine ⟨b, hb, ?_⟩
  rw [hpair]
  exact hcheck j hj hij hdis

private def Refined (first : Foot) : Prop :=
  ¬ ∃ M S, valid M S ∧ word M S (Equiv.refl _) = 0x35a5807 ∧
    (∀ p ∉ S, (A M p).card = 3 → A M p = {2, 4, 7}) ∧
    ∃ (c : Coord ≃ ↥S) (r : Fin 72 → Coord × Coord) (q t p : P),
      (∀ i, A M (c i).val = heavyPair i) ∧ Recorded M S c r ∧
      q ∉ S ∧ A M q = {3,5} ∧ (B M q).image r = {(0,10),(2,6),(3,13),(4,15)} ∧
      t ∉ S ∧ A M t = {5,6} ∧ (B M t).image (endpoints r) = M4 ∧
      p ∉ S ∧ A M p = {3,6} ∧
      (∃ b ∈ B M p, endpoints r b = first) ∧
      (∃ b ∈ B M p, endpoints r b ∈ ({{0,7},{3,7}} : Finset Foot))

def H1 : Prop := Refined {1,4}

def H2 : Prop := Refined {1,6}

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2
  change CaseAt56 M4
  rintro ⟨M, S, hval, hword, htri, c, r, q, t, hc, hr, hqS, hqA, hqB, htS, htA, htB⟩
  have hval' := hval
  obtain ⟨_, _, _, hmed, _, hOut, hLL, hPP, hle3, _⟩ := hval
  obtain ⟨p, ⟨hp3, hp6⟩, _⟩ := hLL (.inl 3) (.inl 6) (by decide)
  have ha3 : (3 : Fin 8) ∈ A M p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3⟩
  have ha6 : (6 : Fin 8) ∈ A M p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp6⟩
  have hpS : p ∉ S := by
    intro hpS
    let i := c.symm ⟨p, hpS⟩
    have he : (c i).val = p := by simp [i]
    have hA : A M p = heavyPairFast i := by rw [← he, hc, heavyPair_eq]
    have chk : ∀ i : Coord, ¬ ((3 : Fin 8) ∈ heavyPairFast i ∧ 6 ∈ heavyPairFast i) := by decide
    exact chk i ⟨hA ▸ ha3, hA ▸ ha6⟩
  have hpA : A M p = {3,6} := by
    have hsub : ({3,6} : Finset (Fin 8)) ⊆ A M p := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ha3
      · exact ha6
    have hnot : (A M p).card ≠ 3 := by
      intro h3
      have he := htri p hpS h3
      have hno : (3 : Fin 8) ∉ ({2,4,7} : Finset (Fin 8)) := by decide
      exact hno (he ▸ ha3)
    have hle := hle3 p hpS
    exact (Finset.eq_of_subset_of_card_le hsub (by
      have h2' : ({3,6} : Finset (Fin 8)).card = 2 := by decide
      omega)).symm
  have hcard : (B M p).card = 4 := by
    have h8 := hOut p hpS
    rw [hpA] at h8
    have h2' : ({3,6} : Finset (Fin 8)).card = 2 := by decide
    omega
  change PointUnique M at hPP
  change Recorded M S c r at hr
  have hu := edgeAt36 hPP hr hc hmed hpS hpA hcard
  have h1opt : LocalCheck 1 {{1,4},{1,6}} := by
    unfold LocalCheck
    decide
  have h7opt : LocalCheck 7 {{0,7},{3,7}} := by
    unfold LocalCheck
    decide
  obtain ⟨b, hb, hopt⟩ := rowOptions hPP hr hc hmed
    hu 1 (by decide) _ h1opt
  have h7 := rowOptions hPP hr hc hmed hu 7 (by decide) _ h7opt
  rcases Finset.mem_insert.mp hopt with hopt | hopt
  · exact h1 ⟨M, S, hval', hword, htri, c, r, q, t, p, hc, hr, hqS, hqA, hqB,
      htS, htA, htB, hpS, hpA, ⟨b, hb, hopt⟩, h7⟩
  · exact h2 ⟨M, S, hval', hword, htri, c, r, q, t, p, hc, hr, hqS, hqA, hqB,
      htS, htA, htB, hpS, hpA, ⟨b, hb, Finset.mem_singleton.mp hopt⟩, h7⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

open Finset

private theorem coversPairs
    {R P : Type} [Fintype R] [Fintype P] [DecidableEq P]
    (nR : Fintype.card R = 111) (nP : Fintype.card P = 111)
    (M : R → P → Bool)
    (size : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (rect : ∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true →
      M l q = true → M m q = true → p = q)
    (p q : P) (ne : p ≠ q) :
    ∃ l, M l p = true ∧ M l q = true := by
  classical
  let line l := univ.filter fun u => M l u = true
  let pairs l := (line l).powersetCard 2
  have dis : (↑(univ : Finset R) : Set R).PairwiseDisjoint pairs := by
    intro l _ m _ lm
    apply disjoint_left.mpr
    intro e el em
    obtain ⟨incl, card⟩ := mem_powersetCard.mp el
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp card
    have hit {i} (h : ({a,b} : Finset _) ⊆ line i) : M i a = true ∧ M i b = true :=
      ⟨(mem_filter.mp (h (by simp))).2, (mem_filter.mp (h (by simp))).2⟩
    have left := hit incl
    have right := hit (mem_powersetCard.mp em).1
    exact ab (rect l m lm a b left.1 right.1 left.2 right.2)
  let all := (univ : Finset P).powersetCard 2
  have sub : univ.biUnion pairs ⊆ all := by
    intro e he
    obtain ⟨l, _, hl⟩ := (mem_biUnion (s := univ) (t := pairs)).mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hl).2⟩
  have full : univ.biUnion pairs = all := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion dis]
    simp only [pairs, line, all, card_powersetCard, size, card_univ, nR, nP, sum_const, Nat.nsmul_eq_mul]
    decide
  have pq : ({p,q} : Finset _) ∈ all := mem_powersetCard.mpr ⟨subset_univ _, by simp [ne]⟩
  rw [← full] at pq
  obtain ⟨l, _, h⟩ := (mem_biUnion (s := univ) (t := pairs)).mp pq
  have hits := (mem_powersetCard.mp h).1
  exact ⟨l, (mem_filter.mp (hits (by simp))).2, (mem_filter.mp (hits (by simp))).2⟩

private def Packed (pattern : Finset Nat) : Prop :=
let P := Fin 19 ⊕ Fin 92
    let D := Fin 6 ⊕ Fin 37
    ∃ (T : D → P → Bool) (F : Finset (Finset P)),
      (∀ l, (univ.filter fun p => T l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, T l p = true → T m p = true → T l q = true → T m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => T (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T (.inr b) (.inl p) = true).card = 3) ∧
      (let A (p : P) := (univ.filter fun a : Fin 6 => T (.inl a) p = true).card
       let B (p : P) := (univ.filter fun b : Fin 37 => T (.inr b) p = true).card
       (∀ p : Fin 19, B (.inl p) + 2*A (.inl p) = 9) ∧
       (∀ p : Fin 92, B (.inr p) + 2*A (.inr p) = 4) ∧
       (∀ p : Fin 19, A (.inl p) ≤ 2)) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => T (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = pattern ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ p q : P, p ≠ q →
        (F.filter fun s => p ∈ s ∧ q ∈ s).card =
          if ∃ l : D, T l p = true ∧ T l q = true then 0 else 1)

def H1 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, (4 ≤ idx.val ∧ idx.val < 9) → ¬ (
    let P := Fin 19 ⊕ Fin 92
    let D := Fin 6 ⊕ Fin 37
    ∃ (T : D → P → Bool) (F : Finset (Finset P)),
      (∀ l, (univ.filter fun p => T l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, T l p = true → T m p = true → T l q = true → T m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => T (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T (.inr b) (.inl p) = true).card = 3) ∧
      (let A (p : P) := (univ.filter fun a : Fin 6 => T (.inl a) p = true).card
       let B (p : P) := (univ.filter fun b : Fin 37 => T (.inr b) p = true).card
       (∀ p : Fin 19, B (.inl p) + 2*A (.inl p) = 9) ∧
       (∀ p : Fin 92, B (.inr p) + 2*A (.inr p) = 4) ∧
       (∀ p : Fin 19, A (.inl p) ≤ 2)) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => T (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ p q : P, p ≠ q →
        (F.filter fun s => p ∈ s ∧ q ∈ s).card =
          if ∃ l : D, T l p = true ∧ T l q = true then 0 else 1))

def H2 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, 9 ≤ idx.val → ¬ (
    let P := Fin 19 ⊕ Fin 92
    let D := Fin 6 ⊕ Fin 37
    ∃ (T : D → P → Bool) (F : Finset (Finset P)),
      (∀ l, (univ.filter fun p => T l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, T l p = true → T m p = true → T l q = true → T m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => T (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T (.inr b) (.inl p) = true).card = 3) ∧
      (let A (p : P) := (univ.filter fun a : Fin 6 => T (.inl a) p = true).card
       let B (p : P) := (univ.filter fun b : Fin 37 => T (.inr b) p = true).card
       (∀ p : Fin 19, B (.inl p) + 2*A (.inl p) = 9) ∧
       (∀ p : Fin 92, B (.inr p) + 2*A (.inr p) = 4) ∧
       (∀ p : Fin 19, A (.inl p) ≤ 2)) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => T (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ p q : P, p ≠ q →
        (F.filter fun s => p ∈ s ∧ q ∈ s).card =
          if ∃ l : D, T l p = true ∧ T l q = true then 0 else 1))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by

  intro h1 h2 idx hi
  rintro ⟨M, size, rect, ha, hb, hc, hp, hq, hcap, pat⟩
  classical
  let emb : (Fin 6 ⊕ Fin 37) → (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
    Sum.elim Sum.inl (fun b => .inr (.inl b))
  let ce (c : Fin 68) : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) := .inr (.inr c)
  let block (c : Fin 68) := univ.filter fun p => M (ce c) p = true
  have mem (c : Fin 68) (p) : p ∈ block c ↔ M (ce c) p = true := by simp [block]
  have er : Function.Injective emb := by
    rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  have sep (l) (c) : emb l ≠ ce c := by cases l <;> simp [emb, ce]
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  suffices packed : Packed (patterns[idx.val]!).toFinset by
    by_cases half : idx.val < 9
    · exact h1 idx ⟨hi, half⟩ packed
    · exact h2 idx (by omega) packed
  refine ⟨fun l => M (emb l), univ.image block, fun l => size (emb l), ?_, ha, hb,
    ⟨hp, hq, hcap⟩, pat, ?_, ?_⟩
  · intro l m h
    exact rect _ _ (fun e => h (er e))
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨size (ce c), ?_⟩
    simpa only [mem] using hc c
  · intro p q diff
    let through := (univ.image block).filter fun s => p ∈ s ∧ q ∈ s
    change through.card = if ∃ l, M (emb l) p = true ∧ M (emb l) q = true then 0 else 1
    by_cases covered : ∃ l, M (emb l) p = true ∧ M (emb l) q = true
    · rw [if_pos covered, card_eq_zero]
      obtain ⟨l, lp, lq⟩ := covered
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨image, ps, qs⟩ := mem_filter.mp hs
      obtain ⟨c, _, rfl⟩ := mem_image.mp image
      exact diff (rect _ _ (sep l c) p q lp ((mem c p).mp ps) lq ((mem c q).mp qs))
    · rw [if_neg covered]
      obtain ⟨r, rp, rq⟩ := coversPairs (by simp) (by simp) M size rect p q diff
      rcases r with a | (b | c)
      · exact False.elim (covered ⟨.inl a, rp, rq⟩)
      · exact False.elim (covered ⟨.inr b, rp, rq⟩)
      · apply card_eq_one.mpr
        refine ⟨block c, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
        · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ c), (mem c p).mpr rp, (mem c q).mpr rq⟩
        · intro s hs
          obtain ⟨image, ps, qs⟩ := mem_filter.mp hs
          obtain ⟨d, _, rfl⟩ := mem_image.mp image
          by_cases dc : d = c
          · exact congrArg block dc
          · exact False.elim (diff (rect (ce d) (ce c) (by simpa [ce] using dc) p q
              ((mem d p).mp ps) rp ((mem d q).mp qs) rq))

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

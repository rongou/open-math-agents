import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2_H1_R1

open Finset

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
      F.card = 68 ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ s ∈ F, ∀ l p q, p ∈ s → q ∈ s → T l p = true → T l q = true → p = q) ∧
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∀ p q, p ∈ s → q ∈ s → p ∈ t → q ∈ t → p = q)

def H1 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, idx.val < 2 → ¬ (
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
      F.card = 68 ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ s ∈ F, ∀ l p q, p ∈ s → q ∈ s → T l p = true → T l q = true → p = q) ∧
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∀ p q, p ∈ s → q ∈ s → p ∈ t → q ∈ t → p = q))

def H2 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, (2 ≤ idx.val ∧ idx.val < 4) → ¬ (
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
      F.card = 68 ∧
      (∀ s ∈ F, s.card = 11 ∧ (univ.filter fun p : Fin 19 => Sum.inl p ∈ s).card = 1) ∧
      (∀ s ∈ F, ∀ l p q, p ∈ s → q ∈ s → T l p = true → T l q = true → p = q) ∧
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∀ p q, p ∈ s → q ∈ s → p ∈ t → q ∈ t → p = q))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2.H1 := by

  intro h1 h2 idx hi
  rintro ⟨M, size, rect, ha, hb, hc, hp, hq, hcap, pat⟩
  classical
  let emb : (Fin 6 ⊕ Fin 37) → (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
    Sum.elim Sum.inl (fun b => .inr (.inl b))
  let ce (c : Fin 68) : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) := .inr (.inr c)
  let block (c : Fin 68) := univ.filter fun p => M (ce c) p = true
  have mem (c : Fin 68) (p) : p ∈ block c ↔ M (ce c) p = true := by simp [block]
  have inj : Function.Injective block := by
    intro c d eq
    by_contra ne
    have sz : 1 < (block c).card := by change 1 < (univ.filter _).card; rw [size]; decide
    obtain ⟨p, hp', q, hq', diff⟩ := Finset.one_lt_card.mp sz
    exact diff (rect (ce c) (ce d) (by simpa [ce] using ne) p q
      ((mem c p).mp hp') ((mem d p).mp (eq ▸ hp'))
      ((mem c q).mp hq') ((mem d q).mp (eq ▸ hq')))
  have er : Function.Injective emb := by
    rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  have sep (l) (c) : emb l ≠ ce c := by cases l <;> simp [emb, ce]
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  suffices packed : Packed (patterns[idx.val]!).toFinset by
    by_cases half : idx.val < 2
    · exact h1 idx half packed
    · exact h2 idx ⟨by omega, hi⟩ packed
  refine ⟨fun l => M (emb l), univ.image block, fun l => size (emb l), ?_, ha, hb,
    ⟨hp, hq, hcap⟩, pat, ?_, ?_, ?_, ?_⟩
  · intro l m h
    exact rect _ _ (fun e => h (er e))
  · rw [Finset.card_image_of_injective _ inj]; simp
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨size (ce c), ?_⟩
    simpa only [mem] using hc c
  · intro s hs l p q ps qs lp lq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    exact rect _ _ (sep l c) p q lp ((mem c p).mp ps) lq ((mem c q).mp qs)
  · intro s hs t ht st p q ps qs pt qt
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ht
    exact rect (ce c) (ce d) (fun e => st (congrArg block (Sum.inr.inj (Sum.inr.inj e)))) p q
      ((mem c p).mp ps) ((mem d p).mp pt) ((mem c q).mp qs) ((mem d q).mp qt)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R2_H1_R1

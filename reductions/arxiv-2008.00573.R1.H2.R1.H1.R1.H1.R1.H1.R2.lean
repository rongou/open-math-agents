import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1

/-!
# Torus core case, split by digons, second version (repairs the first split R1)

Step H1 of the merged reduction arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1 asks for mirror cycle data
(on move 0 or move 2) for every core map on the torus. This file splits it three ways.

Why a second version: the first split (R1 of this step) asked, when every face has size at least 3,
for data on move 0 only. That hypothesis is false. A computer search found torus core maps with
70 edges (30 vertices, 40 faces of sizes 3 to 6, every parallel pair separating) that have no
move-0 data at all: two independent exhaustive cycle counts (197339 dual cycles, 36326 of them
non-separating, none with a mirror word). This is a computation, not a Lean proof. The same maps
do have move-2 data (64 cycles), so the either-move form below is not affected.

* Proved here (pair_data, unchanged): if two parallel primal edges y1, y2 of the same colour do not
  separate the map, they are move-2 data (Y = the two flags, rho = the swap; the arc clause is vacuous).
* H1: no such pair, and every face has size other than 2. Then there is data on move 0 or move 2.
* H2 (unchanged): no such pair, and some face has size 2 (a digon). Then there is data on move 0 or move 2.
  Exhaustive census to 17 edges: no counterexample to either. Both are special cases of the parent step,
  so neither can fail unless the parent step fails.

main: case on the pair; else case on a digon.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1_H1_R2

open OMA.S_arxiv_2008_00573 OMA.R_arxiv_2008_00573_R1_H2_R1 OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1

/-- Torus core maps with no face of size 2 and no non-separating parallel pair have mirror data on move 0 or move 2. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
  ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
  (∀ i, 0 < d i) → (∀ j, 0 < t j) →
  (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
  ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
  (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
  (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
  ¬ SameOrbit M.move {0, 1} a b) →
  (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
  ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
  (∀ j, t j ≠ 2) →
  (∀ y1 y2 : Flag e, s y1 = s y2 → ¬ SameOrbit M.move {2, 1} y1 y2 →
  SameOrbit M.move {2, 1} (M.move 0 y1) y2 → SameOrbit M.move {2, 1} (M.move 0 y2) y1 →
  M.move 2 (M.move 0 y1) ≠ y2 → ¬ ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 2 ∧
  ((c = y1 ∨ c = y2) ∨ (M.move 0 c = y1 ∨ M.move 0 c = y2) ∨
  (M.move 2 c = y1 ∨ M.move 2 c = y2) ∨
  (M.move 0 (M.move 2 c) = y1 ∨ M.move 0 (M.move 2 c) = y2)))) a b) →
  ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
  (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
  (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
  (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
  SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
  let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
  let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
  (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
  ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
  {a | R y a}.ncard = {a | R y' a}.ncard

/-- Torus core maps with a face of size 2 and no non-separating parallel pair have mirror data on move 0 or move 2. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
  ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
  (∀ i, 0 < d i) → (∀ j, 0 < t j) →
  (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
  ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
  (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
  (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
  ¬ SameOrbit M.move {0, 1} a b) →
  (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
  ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
  (∃ j, t j = 2) →
  (∀ y1 y2 : Flag e, s y1 = s y2 → ¬ SameOrbit M.move {2, 1} y1 y2 →
  SameOrbit M.move {2, 1} (M.move 0 y1) y2 → SameOrbit M.move {2, 1} (M.move 0 y2) y1 →
  M.move 2 (M.move 0 y1) ≠ y2 → ¬ ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 2 ∧
  ((c = y1 ∨ c = y2) ∨ (M.move 0 c = y1 ∨ M.move 0 c = y2) ∨
  (M.move 2 c = y1 ∨ M.move 2 c = y2) ∨
  (M.move 0 (M.move 2 c) = y1 ∨ M.move 0 (M.move 2 c) = y2)))) a b) →
  ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
  (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
  (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
  (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
  SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
  let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
  let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
  (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
  ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
  {a | R y a}.ncard = {a | R y' a}.ncard

open Classical in
/-- Two parallel edges that do not separate are mirror data on move 2 (Y = the two flags, rho = the swap). -/
theorem pair_data {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (y1 y2 : Flag e)
    (hc : s y1 = s y2)
    (hne : ¬ SameOrbit M.move {2, 1} y1 y2)
    (h12 : SameOrbit M.move {2, 1} (M.move 0 y1) y2)
    (h21 : SameOrbit M.move {2, 1} (M.move 0 y2) y1)
    (hk1 : M.move 2 (M.move 0 y1) ≠ y1 ∧ M.move 2 (M.move 0 y1) ≠ y2)
    (hk2 : M.move 2 (M.move 0 y2) ≠ y1 ∧ M.move 2 (M.move 0 y2) ≠ y2)
    (hcut : ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 2 ∧
      ((c = y1 ∨ c = y2) ∨ (M.move 0 c = y1 ∨ M.move 0 c = y2) ∨
        (M.move 2 c = y1 ∨ M.move 2 c = y2) ∨
        (M.move 0 (M.move 2 c) = y1 ∨ M.move 0 (M.move 2 c) = y2)))) a b) :
    ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
      (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
      (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
      (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
      SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
      let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
      let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
      (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
      ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
      {a | R y a}.ncard = {a | R y' a}.ncard := by
  have hy12 : y1 ≠ y2 := fun h => hne (h ▸ Relation.ReflTransGen.refl)
  have hsy : ∀ {a b : Flag e}, SameOrbit M.move {2, 1} a b → SameOrbit M.move {2, 1} b a :=
    fun h => sameOrbit_symm M.move M.involutive {2, 1} h
  have htr : ∀ {a b c : Flag e}, SameOrbit M.move {2, 1} a b → SameOrbit M.move {2, 1} b c →
      SameOrbit M.move {2, 1} a c := fun h h' => Relation.ReflTransGen.trans h h'
  have hbad1 : ¬ SameOrbit M.move {2, 1} (M.move 0 y1) y1 := fun h => hne (htr (hsy h) h12)
  have hbad2 : ¬ SameOrbit M.move {2, 1} (M.move 0 y2) y2 := fun h => hne (hsy (htr (hsy h) h21))
  have hr1 : (if y1 = y1 then y2 else y1) = y2 := if_pos rfl
  have hr2 : (if y2 = y1 then y2 else y1) = y1 := if_neg (Ne.symm hy12)
  refine ⟨2, 0, fun y => y = y1 ∨ y = y2, fun y => if y = y1 then y2 else y1, y1,
    Or.inr ⟨rfl, rfl⟩, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with rfl | rfl
    · refine ⟨rfl, Or.inr hr1, ?_, ?_⟩
      · show (if (if _ = _ then y2 else _) = _ then y2 else _) = _
        rw [if_pos rfl, if_neg (Ne.symm hy12)]
      · rintro (h | h)
        · exact hk1.1 h
        · exact hk1.2 h
    · refine ⟨hc.symm, Or.inl hr2, ?_, ?_⟩
      · show (if (if _ = y1 then _ else y1) = y1 then _ else y1) = _
        rw [if_neg (Ne.symm hy12), if_pos rfl]
      · rintro (h | h)
        · exact hk2.1 h
        · exact hk2.2 h
  · intro y y' hy hy' h
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · exact absurd h hne
    · exact absurd (hsy h) hne
    · rfl
  · intro y hy
    rcases hy with rfl | rfl
    · exact ⟨y2, Or.inr rfl, h12⟩
    · exact ⟨y1, Or.inl rfl, h21⟩
  · intro y y' hy hy' h
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd h hbad1
    · simp only [hr2]
      exact h12
    · simp only [hr2]
      exact h21
    · exact absurd h hbad2
  · dsimp only
    refine ⟨hcut, ?_⟩
    intro y y' hy hy' h
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · simp only at h
      exact absurd h hbad2
    · simp only [hr2] at h
      exact absurd h hbad1
    · rfl

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hnm M s hM hs hA hB hC
  have h4 : ∀ a, M.move 2 (M.move 0 a) ≠ a := by
    intro a h
    apply M.edgeOrbitSizeFour a
    rw [M.commute a]
    exact h
  by_cases hp : ∃ y1 y2 : Flag e, s y1 = s y2 ∧ ¬ SameOrbit M.move {2, 1} y1 y2 ∧
      SameOrbit M.move {2, 1} (M.move 0 y1) y2 ∧ SameOrbit M.move {2, 1} (M.move 0 y2) y1 ∧
      M.move 2 (M.move 0 y1) ≠ y2 ∧ ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 2 ∧
          ((c = y1 ∨ c = y2) ∨ (M.move 0 c = y1 ∨ M.move 0 c = y2) ∨
          (M.move 2 c = y1 ∨ M.move 2 c = y2) ∨
          (M.move 0 (M.move 2 c) = y1 ∨ M.move 0 (M.move 2 c) = y2)))) a b
  · obtain ⟨y1, y2, hc, hne, h12, h21, hk, hcut⟩ := hp
    have hk2 : M.move 2 (M.move 0 y2) ≠ y1 := by
      intro h
      apply hk
      rw [← h, ← M.commute y2, M.involutive 0, M.involutive 2]
    exact pair_data M s y1 y2 hc hne h12 h21 ⟨h4 y1, hk⟩ ⟨hk2, h4 y2⟩ hcut
  · have NP := fun y1 y2 a b c f g k => hp ⟨y1, y2, a, b, c, f, g, k⟩
    by_cases hdg : ∃ j, t j = 2
    · exact h2 e n m hn hm d t hd ht hsd hst hnm M s hM hs hA hB hC hdg NP
    · have hdg' : ∀ j, t j ≠ 2 := fun j hj => hdg ⟨j, hj⟩
      exact h1 e n m hn hm d t hd ht hsd hst hnm M s hM hs hA hB hC hdg' NP

end OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1_H1_R2

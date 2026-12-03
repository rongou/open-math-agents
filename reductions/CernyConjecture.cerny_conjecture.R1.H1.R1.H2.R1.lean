import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

/-!
# Short words with at most three image states

A bound on the number of pairs separated by a test word yields a sufficient
condition for the quadratic reset length. The remaining cases split at thirteen
states.
-/

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H2
-- Credit: @NicholasWierenga

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1

/-- The remaining cases on seven through twelve states. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → Fintype.card σ ≤ 12 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- In the large case exclude every rank-three word that fits the pair-count budget. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    13 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

section
variable {α σ : Type} [DecidableEq σ] (M : DFA α σ)

/- The shortest-pair and tripartite arguments adapt the merged reduction
CernyConjecture.cerny_conjecture.R1.H1.R1 by lukmon15. A whole word serves
as the test transition and its full length enters the estimate. -/

theorem pair_bound_word (hsync : M.IsSynchronizing) (p : List α) (pairs : Finset (Finset σ))
    (covers : ∀ x y, M.evalFrom x p ≠ M.evalFrom y p → {x, y} ∈ pairs) (x y : σ) :
    ∃ v : List α, M.evalFrom x v = M.evalFrom y v ∧ v.length ≤ pairs.card + p.length := by
  classical
  obtain ⟨r, z, hreset⟩ := hsync
  let P (k : ℕ) : Prop := ∃ v : List α, v.length = k ∧ M.evalFrom x v = M.evalFrom y v
  have hex : ∃ k, P k := ⟨r.length, r, rfl, (hreset x).trans (hreset y).symm⟩
  obtain ⟨v, hvlen, hmerge⟩ := Nat.find_spec hex
  have hmin : ∀ u : List α, M.evalFrom x u = M.evalFrom y u → v.length ≤ u.length := by
    intro u hu
    rw [hvlen]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  let pair (i : ℕ) : Finset σ := {M.evalFrom x (v.take i), M.evalFrom y (v.take i)}
  have hne : ∀ i < v.length, M.evalFrom x (v.take i) ≠ M.evalFrom y (v.take i) := by
    intro i hi heq
    have hl := hmin (v.take i) heq
    simp only [List.length_take, Nat.min_eq_left hi.le] at hl
    omega
  have hdist : ∀ i j : ℕ, i < j → j < v.length → pair i ≠ pair j := by
    intro i j hij hj heq
    have hxi : M.evalFrom x (v.take i) ∈ pair j := by
      rw [← heq]
      simp [pair]
    have hyi : M.evalFrom y (v.take i) ∈ pair j := by
      rw [← heq]
      simp [pair]
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxi hyi
    let u : List α := v.take i ++ v.drop j
    have hulen : u.length < v.length := by
      simp only [u, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (hij.trans hj).le]
      omega
    have hxu_eq_hyu : M.evalFrom x u = M.evalFrom y u := by
      have h1 : M.evalFrom (M.evalFrom x (v.take j)) (v.drop j) =
          M.evalFrom (M.evalFrom y (v.take j)) (v.drop j) := by
        rw [← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]
        exact hmerge
      simp only [u, DFA.evalFrom_of_append]
      rcases hxi with hxx | hxy <;> rcases hyi with hyx | hyy
      · exact absurd (hxx.trans hyx.symm) (hne i (hij.trans hj))
      · rw [hxx, hyy]; exact h1
      · rw [hxy, hyx]; exact h1.symm
      · exact absurd (hxy.trans hyy.symm) (hne i (hij.trans hj))
    have hl := hmin u hxu_eq_hyu
    omega
  have hinj : Set.InjOn pair ↑(Finset.range v.length) := by
    intro i hi j hj heq
    have hi' : i < v.length := Finset.mem_range.mp hi
    have hj' : j < v.length := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (hdist i j h hj')
    · exact h
    · exact absurd heq.symm (hdist j i h hi')
  have hmem : ∀ i ∈ Finset.range (v.length - p.length), pair i ∈ pairs := by
    intro i hi
    apply covers
    intro heq
    have hl := hmin (v.take i ++ p) (by simpa [DFA.evalFrom_of_append] using heq)
    have hi' := Finset.mem_range.mp hi
    simp only [List.length_append, List.length_take, Nat.min_eq_left (show i ≤ v.length by omega)] at hl
    omega
  have sub : Finset.range (v.length - p.length) ⊆ Finset.range v.length :=
    Finset.range_mono (Nat.sub_le _ _)
  have bound := Finset.card_le_card_of_injOn pair hmem (hinj.mono sub)
  rw [Finset.card_range] at bound
  exact ⟨v, hmerge, by omega⟩

theorem three_image_word_bound (hsync : M.IsSynchronizing) (p : List α) (x y z : σ)
    (rank : ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z)
    (pairs : Finset (Finset σ))
    (covers : ∀ i j, M.evalFrom i p ≠ M.evalFrom j p → {i, j} ∈ pairs) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 2 * pairs.card + 3 * p.length := by
  obtain ⟨u, hu, hlu⟩ := pair_bound_word M hsync p pairs covers x y
  obtain ⟨v, hv, hlv⟩ := pair_bound_word M hsync p pairs covers (M.evalFrom y u) (M.evalFrom z u)
  refine ⟨p ++ (u ++ v), ⟨M.evalFrom (M.evalFrom z u) v, fun q => ?_⟩, ?_⟩
  · simp only [DFA.evalFrom_of_append]
    rcases rank q with h | h | h
    · rw [h, hu, hv]
    · rw [h, hv]
    · rw [h]
  · simp only [List.length_append]
    omega

theorem square_of_three_image_word [Fintype σ] (hsync : M.IsSynchronizing) (p : List α) (x y z : σ)
    (rank : ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z)
    (hbudget : 2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  let A := Finset.univ.filter fun q => M.evalFrom q p = x
  let rest := Finset.univ.filter fun q => M.evalFrom q p ≠ x
  let B := rest.filter fun q => M.evalFrom q p = y
  let C := rest.filter fun q => M.evalFrom q p ≠ y
  have partition (q : σ) :
      (q ∈ A ∧ M.evalFrom q p = x) ∨ (q ∈ B ∧ M.evalFrom q p = y) ∨ (q ∈ C ∧ M.evalFrom q p = z) := by
    by_cases hx : M.evalFrom q p = x
    · exact Or.inl ⟨by simp [A, hx], hx⟩
    by_cases hy : M.evalFrom q p = y
    · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hy⟩, hy⟩)
    exact Or.inr (Or.inr ⟨by simp [C, rest, hx, hy], (rank q).resolve_left hx |>.resolve_left hy⟩)
  let cross := Finset.image₂ (fun (i j : σ) => ({i, j} : Finset σ))
  let pairs := cross A B ∪ cross B C ∪ cross C A
  have edge {S T : Finset σ} {i j : σ} (hi : i ∈ S) (hj : j ∈ T) : {i,j} ∈ cross S T :=
    Finset.mem_image₂.mpr ⟨i, hi, j, hj, rfl⟩
  have reverse {S T : Finset σ} {i j : σ} (hi : i ∈ T) (hj : j ∈ S) : {i,j} ∈ cross S T := by
    rw [Finset.pair_comm]
    exact edge hj hi
  have covers (i j : σ) (h : M.evalFrom i p ≠ M.evalFrom j p) : {i,j} ∈ pairs := by
    simp only [pairs, Finset.mem_union]
    rcases partition i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases partition j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩
    · exact (h (ei.trans ej.symm)).elim
    · exact Or.inl (Or.inl (edge hi hj))
    · exact Or.inr (reverse hi hj)
    · exact Or.inl (Or.inl (reverse hi hj))
    · exact (h (ei.trans ej.symm)).elim
    · exact Or.inl (Or.inr (edge hi hj))
    · exact Or.inr (edge hi hj)
    · exact Or.inl (Or.inr (reverse hi hj))
    · exact (h (ei.trans ej.symm)).elim
  obtain ⟨w, hw, hl⟩ := three_image_word_bound M hsync p x y z rank pairs covers
  have bound : pairs.card ≤ A.card * B.card + B.card * C.card + C.card * A.card := by
    have h₁ := Finset.card_union_le (cross A B) (cross B C)
    have h₂ := Finset.card_union_le (cross A B ∪ cross B C) (cross C A)
    have count (S T : Finset σ) : (cross S T).card ≤ S.card * T.card :=
      Finset.card_image₂_le _ _ _
    dsimp only [pairs]
    linarith only [h₁, h₂, count A B, count B C, count C A]
  have split₁ : A.card + rest.card = Fintype.card σ := by
    simpa [A, rest] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun q => M.evalFrom q p = x)
  have split₂ : B.card + C.card = rest.card :=
    Finset.card_filter_add_card_filter_not (s := rest) (fun q => M.evalFrom q p = y)
  have sum : (A.card : ℤ) + B.card + C.card = Fintype.card σ := by omega
  have edges : 3 * (A.card * B.card + B.card * C.card + C.card * A.card : ℕ) ≤ (Fintype.card σ)^2 := by
    zify
    rw [← sum]
    nlinarith only [sq_nonneg ((A.card : ℤ) - B.card), sq_nonneg ((B.card : ℤ) - C.card),
      sq_nonneg ((C.card : ℤ) - A.card)]
  refine ⟨w, hw, ?_⟩
  omega

end

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H2 := by
  intro small large α σ inst M hn hs hc hhard hno
  by_cases hsmall : Fintype.card σ ≤ 12
  · exact small M hn hsmall hs hc hhard hno
  have hlarge : 13 ≤ Fintype.card σ := by omega
  by_cases hword : ∃ p : List α,
      (2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2) ∧
      ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z
  · obtain ⟨p, hb, x, y, z, hr⟩ := hword
    classical
    exact square_of_three_image_word M hs p x y z hr hb
  · exact large M hlarge hs hc hhard hno (fun p hb hr ↦ hword ⟨p, hb, hr⟩)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1

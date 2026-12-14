import OMAStatements.S_arxiv_1810_03178

open OMA.S_arxiv_1810_03178
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03178.main := by
  classical
  intro n x y h
  have mx : Monotone (sorted x) := Tuple.monotone_sort x
  have my : Monotone (sorted y) := Tuple.monotone_sort y
  have permcard (z : Fin n → ℚ) (p : ℚ → Prop) [DecidablePred p] :
      (univ.filter (fun i => p (sorted z i))).card =
        (univ.filter (fun i => p (z i))).card := by
    apply card_equiv (Tuple.sort z)
    intro i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hs (i : Fin n) : sorted x i ≤ sorted y i := by
    let a := sorted y i
    have hy := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := a) my).2 (le_refl a)
    apply (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := a) mx).1
    rw [permcard y (· ≤ a)] at hy
    rw [permcard x (· ≤ a)]
    exact lt_of_lt_of_le hy (card_le_card (by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact (h j).trans hj))
  have fiber (a : ℚ) :
      (univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = a)).card ≤
        (univ.filter (fun i => x i = y i ∧ x i = a)).card := by
    let A := univ.filter (fun i => sorted x i < a)
    let B := univ.filter (fun i => sorted y i ≤ a)
    let C := univ.filter (fun i => x i < a)
    let D := univ.filter (fun i => y i ≤ a)
    have e1 : B \ A = univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = a) := by
      ext i
      simp [A, B]
      grind [hs i]
    have e2 : D \ C = univ.filter (fun i => x i = y i ∧ x i = a) := by
      ext i
      simp [C, D]
      grind [h i]
    rw [← e1, ← e2]
    by_cases he : (B \ A).Nonempty
    · obtain ⟨j, hj⟩ := he
      have hj' : sorted x j = sorted y j ∧ sorted x j = a := by
        rw [e1] at hj
        simpa using hj
      have hab : A ⊆ B := by
        intro i hi
        have hi' : sorted x i < a := by simpa [A] using hi
        have hij : i ≤ j := by
          by_contra hn
          have hh := mx (le_of_lt (lt_of_not_ge hn))
          grind
        have hm := my hij
        simp [B]
        grind
      have ha : A.card = C.card := permcard x (· < a)
      have hb : B.card = D.card := permcard y (· ≤ a)
      rw [card_sdiff_of_subset hab, ha, hb]
      exact le_card_sdiff C D
    · have hz : B \ A = ∅ := not_nonempty_iff_eq_empty.mp he
      simp [hz]
  let E := univ.filter (fun i => x i = y i)
  let F := univ.filter (fun i => sorted x i = sorted y i)
  let V := (univ.image x) ∪ (univ.image (sorted x))
  have hE : E.card = ∑ a ∈ V, (E.filter (fun i => x i = a)).card := by
    apply card_eq_sum_card_fiberwise
    intro i hi
    simp [V]
  have hF : F.card = ∑ a ∈ V, (F.filter (fun i => sorted x i = a)).card := by
    apply card_eq_sum_card_fiberwise
    intro i hi
    simp [V]
  have hEF : F.card ≤ E.card := by
    rw [hF, hE]
    apply sum_le_sum
    intro a ha
    simpa [E, F, filter_filter] using fiber a
  have heq1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = y i)
  have heq2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => sorted x i = sorted y i)
  have hnot1 (i : Fin n) : (¬ x i = y i) ↔ x i < y i := by
    grind [h i]
  have hnot2 (i : Fin n) : (¬ sorted x i = sorted y i) ↔ sorted x i < sorted y i := by
    grind [hs i]
  simp only [hnot1] at heq1
  simp only [hnot2] at heq2
  change E.card + _ = _ at heq1
  change F.card + _ = _ at heq2
  have hc : (univ.filter (fun i => x i < y i)).card ≤
      (univ.filter (fun i => sorted x i < sorted y i)).card := by omega
  refine ⟨hs, hc, ?_⟩
  intro hn
  have hd : 0 < (n : ℚ) - 2 := by
    have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  unfold tA
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum fun i _ => hs i) hd.le, ?_⟩
  intro hthree
  apply (div_lt_div_iff_of_pos_right hd).2
  apply sum_lt_sum (fun i _ => hs i)
  by_contra! hnone
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n-1, by omega⟩
  have hh : (univ.filter (fun i => sorted x i < sorted y i)) ⊆ {first, last} := by
    intro i hi
    have hi' : sorted x i < sorted y i := by simpa using hi
    have hout : ¬ (0 < i.val ∧ i.val + 1 < n) := by
      intro hin
      exact (hnone i (by simpa using hin)).not_gt hi'
    simp only [mem_insert, mem_singleton]
    have hb := i.isLt
    rcases (show i.val = 0 ∨ i.val = n-1 by omega) with hv | hv
    · left
      exact Fin.ext hv
    · right
      exact Fin.ext hv
  have hcc := (card_le_card hh).trans card_le_two
  omega

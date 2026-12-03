import OMAStatements.S_oeis_a329423

namespace OMA.R_oeis_a329423_R1
open OMA.S_oeis_a329423

private theorem bounded_composite (position label : ℕ → ℕ) (t : ℕ) :
    ∃ d, available position label t d ∧ ¬ d.Prime ∧ d ≤ 4*t + 6 := by
  let A := (Finset.range t).image label
  let B := (Finset.range (t+1)).image fun i => position i - position t
  let C := (Finset.range (2*t+2)).image fun j => 2*j+4
  have hA : A.card ≤ t := Finset.card_image_le.trans (by simp)
  have hB : B.card ≤ t+1 := Finset.card_image_le.trans (by simp)
  have hC : C.card = 2*t+2 := by
    dsimp [C]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    change 2*i+4 = 2*j+4 at h
    omega
  have hsub : ¬C ⊆ A ∪ B := by
    intro h
    have hc := Finset.card_le_card h
    have hab : (A ∪ B).card ≤ A.card+B.card := Finset.card_union_le _ _
    omega
  obtain ⟨d, hd, hused⟩ := Finset.not_subset.mp hsub
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hj' := Finset.mem_range.mp hj
  have np : ¬ (2*j+4).Prime := by
    intro h
    have hd : 2 ∣ 2*j+4 := ⟨j+2, by omega⟩
    rcases (Nat.dvd_prime h).mp hd with e | e <;> omega
  refine ⟨2*j+4, ?_, np, by omega⟩
  simp only [available, nextPosition, if_neg np]
  refine ⟨by omega, ?_, by omega, ?_⟩
  · intro i hi he
    exact hused (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hi, he⟩))
  · intro i hi he
    exact hused (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by omega), by omega⟩))

private theorem available_composite (pos lbl : ℕ → ℕ) (t : ℕ) :
    ∃ d, available pos lbl t d ∧ ¬ d.Prime := by
  obtain ⟨d, hd, hp, _⟩ := bounded_composite pos lbl t
  exact ⟨d, hd, hp⟩

private def availableB (pos lbl : ℕ → ℕ) (t d : ℕ) : Bool :=
  decide (1 < d) &&
    (List.range t).all (fun i => decide (lbl i ≠ d)) &&
    decide (0 < nextPosition (pos t) d) &&
    (List.range (t+1)).all (fun i => decide (pos i ≠ nextPosition (pos t) d))

private theorem availableB_iff (pos lbl : ℕ → ℕ) (t d : ℕ) :
    availableB pos lbl t d = true ↔ available pos lbl t d := by
  simp only [availableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    available, and_assoc]
  simp only [Nat.lt_succ_iff]

private def choice (pos lbl : ℕ → ℕ) (t : ℕ) : ℕ :=
  let P := (List.range (pos t)).filter fun d => availableB pos lbl t d && decide d.Prime
  let C := (List.range (4*t+7)).filter fun d => availableB pos lbl t d
  (P.max?).getD ((C.min?).getD 0)

private theorem choice_spec (pos lbl : ℕ → ℕ) (t : ℕ) :
    greedyChoice pos (Function.update lbl t (choice pos lbl t)) t := by
  let P := (List.range (pos t)).filter fun d => availableB pos lbl t d && decide d.Prime
  let C := (List.range (4*t+7)).filter fun d => availableB pos lbl t d
  have up (d) : available pos (Function.update lbl t (choice pos lbl t)) t d ↔
      available pos lbl t d := by
    unfold available
    exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne hi.ne]
  have p_mem (d) : d ∈ P ↔ available pos lbl t d ∧ d.Prime := by
    simp only [P, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, availableB_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hp := h.1.2.2.1
    simp only [nextPosition, if_pos h.2] at hp
    omega
  have c_mem (d) : d ∈ C ↔ d < 4*t+7 ∧ available pos lbl t d := by
    simp only [C, List.mem_filter, List.mem_range, availableB_iff]
  obtain ⟨d, hda, _, hdb⟩ := bounded_composite pos lbl t
  have cm := (c_mem d).mpr ⟨by omega, hda⟩
  simp only [greedyChoice, Function.update_self, up]
  rw [show choice pos lbl t = P.max?.getD (C.min?.getD 0) by rfl]
  cases hP : P.max? with
  | some p =>
    have hp := (p_mem _).mp (List.max?_mem hP)
    simp only [Option.getD_some]
    refine ⟨hp.1, ?_⟩
    rw [if_pos hp.2]
    intro x ha hx
    exact (List.max?_eq_some_iff.mp hP).2 x ((p_mem _).mpr ⟨ha, hx⟩)
  | none =>
    have noPrime (x) (hx : available pos lbl t x) : ¬x.Prime := by
      intro pr
      have hm := (p_mem _).mpr ⟨hx, pr⟩
      rw [List.max?_eq_none_iff.mp hP] at hm
      cases hm
    have ex : ∃ c, C.min? = some c := by
      cases hC : C.min? with
      | some c => exact ⟨c, rfl⟩
      | none =>
        rw [List.min?_eq_none_iff.mp hC] at cm
        cases cm
    obtain ⟨c, hc⟩ := ex
    have hm := (c_mem _).mp (List.min?_mem hc)
    simp only [Option.getD_none, hc, Option.getD_some]
    refine ⟨hm.2, ?_⟩
    rw [if_neg (noPrime _ hm.2)]
    refine ⟨noPrime, ?_⟩
    intro x hx
    by_cases hb : x < 4*t+7
    · exact (List.min?_eq_some_iff.mp hc).2 x ((c_mem _).mpr ⟨hb, hx⟩)
    · omega

/-- The finite trace after decisions at times 0 through n.
The next position is stored together with the previous positions and labels. -/
private def trace : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (Function.update (fun _ => 1) 1 2, fun _ => 1)
  | n + 1 =>
    let r := trace n
    let d := choice r.1 r.2 (n + 1)
    (Function.update r.1 (n + 2) (nextPosition (r.1 (n+1)) d),
     Function.update r.2 (n + 1) d)

private theorem trace_pos {i n m : ℕ} (hin : i ≤ n + 1) (hnm : n ≤ m) :
    (trace m).1 i = (trace n).1 i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    simp only [trace]
    rw [Function.update_of_ne (show i ≠ m + 2 by omega), ih]

private theorem trace_label {i n m : ℕ} (hin : i ≤ n) (hnm : n ≤ m) :
    (trace m).2 i = (trace n).2 i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    simp only [trace]
    rw [Function.update_of_ne (show i ≠ m + 1 by omega), ih]

private def pos (i : ℕ) := (trace i).1 i
private def lbl (i : ℕ) := (trace i).2 i

private theorem avail_ext {p l p' l' : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ≤ t, p i = p' i) (hl : ∀ i < t, l i = l' i) (d : ℕ) :
    available p l t d ↔ available p' l' t d := by
  unfold available
  rw [hp t le_rfl]
  exact and_congr_right fun _ => and_congr (forall₂_congr fun i hi => by rw [hl i hi])
    (and_congr_right fun _ => forall₂_congr fun i hi => by rw [hp i hi])

private theorem greedy_ext {p l p' l' : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ≤ t, p i = p' i) (hl : ∀ i ≤ t, l i = l' i) :
    greedyChoice p l t ↔ greedyChoice p' l' t := by
  have ha := avail_ext hp (fun i hi => hl _ hi.le)
  simp only [greedyChoice, ha, hl t le_rfl]

private theorem pos_zero : pos 0 = 1 := by decide
private theorem lbl_zero : lbl 0 = 1 := rfl

private theorem next_eq (t : ℕ) :
    pos (t+1) = nextPosition (pos t) (lbl t) := by
  cases t with
  | zero =>
    have h := trace_pos (i := 1) (n := 0) (m := 1) (by omega) (by omega)
    simp only [pos, lbl_zero]
    rw [h]
    decide
  | succ t =>
    have h := trace_pos (i := t+2) (n := t+1) (m := t+2) (by omega) (by omega)
    simp only [pos, lbl]
    rw [h]
    simp only [trace, Function.update_self,
      Function.update_of_ne (show t+1 ≠ t+2 by omega)]

private theorem greedy (t : ℕ) : greedyChoice pos lbl (t+1) := by
  apply (greedy_ext (p' := (trace (t+1)).1) (l' := (trace (t+1)).2) ?_ ?_).mpr
  · rw [show (trace (t+1)).1 = Function.update (trace t).1 (t+2)
        (nextPosition ((trace t).1 (t+1)) (choice (trace t).1 (trace t).2 (t+1))) by rfl]
    apply (greedy_ext (p' := (trace t).1) (l' := (trace (t+1)).2) ?_ (by intros; rfl)).mpr
    · exact choice_spec _ _ _
    · intro i hi
      rw [Function.update_of_ne (show i ≠ t+2 by omega)]
  · intro i hi
    exact (trace_pos (n := i) (m := t+1) (by omega) hi).symm
  · intro i hi
    exact (trace_label (n := i) (m := t+1) le_rfl hi).symm


private theorem turn_unique {p l p' l' : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ≤ t, p i = p' i) (hl : ∀ i < t, l i = l' i)
    (h : greedyChoice p l t) (h' : greedyChoice p' l' t) : l t = l' t := by
  have ha := avail_ext hp hl
  simp only [greedyChoice, ← ha] at h'
  unfold greedyChoice at h
  by_cases h₁ : (l t).Prime <;> by_cases h₂ : (l' t).Prime
  · exact le_antisymm ((if_pos h₂ ▸ h'.2) _ h.1 h₁) ((if_pos h₁ ▸ h.2) _ h'.1 h₂)
  · rw [if_neg h₂] at h'
    exact False.elim (h'.2.1 _ h.1 h₁)
  · rw [if_neg h₁] at h
    exact False.elim (h.2.1 _ h'.1 h₂)
  · rw [if_neg h₁] at h
    rw [if_neg h₂] at h'
    exact le_antisymm (h.2.2 _ h'.1) (h'.2.2 _ h.1)

private theorem trace_unique (p l : ℕ → ℕ) (p0 : p 0 = 1) (l0 : l 0 = 1)
    (step : ∀ t : ℕ, p (t+1) = nextPosition (p t) (l t))
    (rule : ∀ t : ℕ, greedyChoice p l (t+1)) :
    p = pos ∧ l = lbl := by
  have sync (t : ℕ) : (∀ i ≤ t+1, p i = pos i) ∧ (∀ i ≤ t, l i = lbl i) := by
    induction t with
    | zero =>
      refine ⟨?_, fun i hi => ?_⟩
      swap
      · have e : i = 0 := by omega
        simpa only [e, lbl_zero] using l0
      intro i hi
      by_cases e : i = 0
      · simpa only [e, pos_zero] using p0
      · have e' : i = 1 := by omega
        rw [e', step 0, next_eq 0, p0, l0, pos_zero, lbl_zero]
    | succ t ih =>
      have h := turn_unique ih.1 (fun i hi => ih.2 i (by omega)) (rule t) (greedy t)
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases e : i ≤ t+1
        · exact ih.1 i e
        · have e' : i = t+2 := by omega
          rw [e', step (t+1), next_eq (t+1), ih.1 _ le_rfl, h]
      · intro i hi
        by_cases e : i ≤ t
        · exact ih.2 i e
        · have e' : i = t+1 := by omega
          simpa only [e'] using h
  exact ⟨funext fun i => (sync i).1 i (by omega), funext fun i => (sync i).2 i le_rfl⟩

private theorem composite_bound {p l : ℕ → ℕ} {t : ℕ}
    (hl : greedyChoice p l t) (np : ¬ (l t).Prime) : l t ≤ 4*t+6 := by
  obtain ⟨d, hd, _, hbound⟩ := bounded_composite p l t
  have h := hl.2
  rw [if_neg np] at h
  exact (h.2 d hd).trans hbound

theorem pos_bound (t : ℕ) : pos t ≤ 2*t*t+4*t+1 := by
  induction t with
  | zero => simp [pos_zero]
  | succ t ih =>
    rw [show 2*(t+1)*(t+1)+4*(t+1)+1 = (2*t*t+4*t+1)+(4*t+6) by ring]
    rw [next_eq]
    unfold nextPosition
    by_cases prime : (lbl t).Prime
    · rw [if_pos prime]
      have h : pos t - lbl t ≤ pos t := Nat.sub_le _ _
      omega
    · rw [if_neg prime]
      obtain _ | k := t
      · rw [pos_zero, lbl_zero]
        decide
      · have h := composite_bound (greedy k) prime
        omega


/-- Visited positions of the bounded-search trajectory cover the positive integers. -/
def H1 : Prop := ∀ i : ℕ, 0 < i → ∃ t : ℕ, pos t = i

/-- Every prime occurs as a label in the bounded-search trajectory. -/
def H2 : Prop := ∀ d : ℕ, d.Prime → ∃ t : ℕ, lbl t = d

/-- Every composite occurs as a label in the bounded-search trajectory. -/
def H3 : Prop := ∀ d : ℕ, 1 < d → ¬ d.Prime → ∃ t : ℕ, lbl t = d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329423.main := by
  intro h1 h2 h3
  refine ⟨pos, lbl, pos_zero, lbl_zero, next_eq, greedy, h1, ?_⟩
  intro d hd
  by_cases e : d = 1
  · exact ⟨0, lbl_zero.trans e.symm⟩
  by_cases prime : d.Prime
  · exact h2 d prime
  exact h3 d (by omega) prime

/-- Coverage in the original relational formulation is equivalent to the three
coverage conditions for the bounded-search implementation. -/
theorem coverage_iff : (type_of% @OMA.S_oeis_a329423.main) ↔ (H1 ∧ H2 ∧ H3) := by
  constructor
  · rintro ⟨p, l, hp, hl, hs, hr, pcov, lcov⟩
    obtain ⟨rfl, rfl⟩ := trace_unique p l hp hl hs hr
    exact ⟨pcov, fun d hd => lcov d hd.pos, fun d hd _ => lcov d (by omega)⟩
  · rintro ⟨hp, ha, hb⟩
    exact main hp ha hb

end OMA.R_oeis_a329423_R1

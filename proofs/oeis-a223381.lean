import OMAStatements.S_oeis_a223381

namespace OMA.S_oeis_a223381

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance



noncomputable instance {R C K : ℕ} : DecidablePred (@Cond R C K) := Classical.decPred _


/-! ## Rows -/

/-- Some horizontal neighbor of entry j of the row r has its value. -/
def q0 (r : Fin 2 → Fin 3) (j : Fin 2) : Prop :=
  ∃ j' : Fin 2, (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ r j' = r j

/-- 1 when the row q exists and its entry j equals r j. -/
def q1 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (j : Fin 2) : ℕ :=
  match q with
  | none => 0
  | some p => if p j = r j then 1 else 0

/-- The condition on the row r with the row q above it and the row s below it: no entry has both
an equal horizontal neighbor and an equal vertical neighbor. -/
def q2 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  ∀ j, ¬ (q0 r j ∧ 0 < q1 q r j + q1 s r j)

instance (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (q2 q r s) := by
  unfold q2 q0; infer_instance

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def q3 {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@q3 R C K c) := fun x => by
  unfold q3; infer_instance

/-- The same for one row. -/
def q4 {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@q4 C K c) := fun r => by
  unfold q4; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def q5 {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma q6 {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < q5 c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold q5
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma q7 {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : q5 c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma q8 {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ q3 0 x := by
  unfold RowMajorNew q3
  simp only [Nat.not_lt_zero, false_or]

lemma q9 {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : q3 c f ↔ q4 c (f 0) := by
  constructor
  · intro H j u hu
    rcases H 0 j u hu with h | ⟨i', j', hb, he⟩
    · exact Or.inl h
    · right
      have hi : i' = 0 := Fin.fin_one_eq_zero i'
      subst hi
      rcases hb with hb | ⟨_, hj⟩
      · exact absurd hb (lt_irrefl _)
      · exact ⟨j', hj, he⟩
  · intro H i j u hu
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rcases H j u hu with h | ⟨j', hj, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, he⟩

lemma q10 {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    q3 c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      q4 c r ∧ q3 (q5 c r) h := by
  constructor
  · intro H
    refine ⟨fun j u hu => ?_, fun i j u hu => ?_⟩
    · rcases H 0 j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · exact Or.inl h1
      · right
        rcases hb with hb | ⟨rfl, hj⟩
        · exact absurd hb (Fin.not_lt_zero _)
        · exact ⟨j', hj, by simpa using he⟩
    · rcases H i.succ j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · left
        rw [q6]
        exact Or.inl h1
      · induction i' using Fin.cases with
        | zero =>
          left
          rw [q6]
          right
          refine ⟨j', ?_⟩
          simp only [Fin.cons_zero] at he
          rw [he]
        | succ i'' =>
          right
          refine ⟨i'', j', ?_, by simpa using he⟩
          rcases hb with hb | ⟨hb, hj⟩
          · exact Or.inl (Fin.succ_lt_succ_iff.mp hb)
          · exact Or.inr ⟨Fin.succ_injective _ hb, hj⟩
  · rintro ⟨H0, H⟩ i j u hu
    induction i using Fin.cases with
    | zero =>
      rcases H0 j u (by simpa using hu) with h1 | ⟨j', hj, he⟩
      · exact Or.inl h1
      · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, by simpa using he⟩
    | succ i =>
      rcases H i j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · rw [q6] at h1
        rcases h1 with h1 | ⟨j', hj'⟩
        · exact Or.inl h1
        · rcases Nat.lt_or_eq_of_le hj' with hlt | heq
          · rcases H0 j' u hlt with h2 | ⟨j'', _, he⟩
            · exact Or.inl h2
            · exact Or.inr ⟨0, j'', Or.inl (Fin.succ_pos _), by simpa using he⟩
          · exact Or.inr ⟨0, j', Or.inl (Fin.succ_pos _), by simpa using (Fin.ext heq).symm⟩
      · right
        refine ⟨i'.succ, j', ?_, by simpa using he⟩
        rcases hb with hb | ⟨rfl, hj⟩
        · exact Or.inl (Fin.succ_lt_succ_iff.mpr hb)
        · exact Or.inr ⟨rfl, hj⟩


/-! ## Rows with the row above and the row below -/

/-- The row above row i of g: q for the first row, g (i - 1) otherwise. -/
def q11 {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  match i with
  | ⟨0, _⟩ => q
  | ⟨k + 1, h⟩ => some (g ⟨k, Nat.lt_of_succ_lt h⟩)

/-- The row below row i of g, none for the last row. -/
def q12 {n : ℕ} (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

/-- Every row of g satisfies the condition with the rows above and below it; q is the row above
the first row. -/
def q13 {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) : Prop :=
  ∀ i, q2 (q11 q g i) (g i) (q12 g i)

instance {n : ℕ} (q : Option (Fin 2 → Fin 3)) : DecidablePred (@q13 n q) := fun g => by
  unfold q13; infer_instance

lemma q14 (q : Option (Fin 2 → Fin 3)) (g : Fin 1 → Fin 2 → Fin 3) :
    q13 q g ↔ q2 q (g 0) none := by
  constructor
  · intro h
    exact h 0
  · intro h i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact h

lemma q15 {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    q11 q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = q := rfl

lemma q16 {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3)
    (k : Fin (n + 1)) :
    q11 q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = q11 (some r) h k := by
  rcases k with ⟨_ | j, hk⟩ <;> rfl

lemma q17 {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    q12 (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = some (h 0) := by
  unfold q12
  rw [dif_pos (by simp)]
  rfl

lemma q18 {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) (k : Fin (n + 1)) :
    q12 (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = q12 h k := by
  unfold q12
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos (by simp; omega), dif_pos hk]
    rfl
  · rw [dif_neg (by simp; omega), dif_neg hk]

lemma q19 {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    q13 q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) ↔
      q2 q r (some (h 0)) ∧ q13 (some r) h := by
  unfold q13
  rw [Fin.forall_fin_succ]
  simp only [q15, q16, q17, q18,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Counting by the first row -/

/-- q20(n, q, r, c): arrays with n + 1 rows, first row r with the row q above it, every row
satisfying the condition, values introduced in row major order after the values below c. -/
def q20 (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
    (fun g => q13 q g ∧ q3 c g ∧ g 0 = r)).card

lemma q21 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    q20 0 q r c = if q2 q r none ∧ q4 c r then 1 else 0 := by
  unfold q20
  split_ifs with hr
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hf⟩
      funext i
      rw [Fin.fin_one_eq_zero i, hf]
    · rintro rfl
      exact ⟨(q14 q _).2 hr.1, (q9 c _).2 hr.2, rfl⟩
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hv, hR, h0⟩
    apply hr
    rw [← h0]
    exact ⟨(q14 q f).1 hv, (q9 c f).1 hR⟩

/-- Prepending the row r to an array with n + 1 rows. -/
def q22 (n : ℕ) (r : Fin 2 → Fin 3) :
    (Fin (n + 1) → Fin 2 → Fin 3) ↪ (Fin (n + 2) → Fin 2 → Fin 3) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma q23 (n : ℕ) (r : Fin 2 → Fin 3) (g : Fin (n + 1) → Fin 2 → Fin 3) :
    q22 n r g = Fin.cons r g := rfl

lemma q24 (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    q20 (n + 1) q r c = if q4 c r then
      ∑ s : Fin 2 → Fin 3, (if q2 q r (some s) then q20 n (some r) s (q5 c r) else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 2 → Fin 3)).filter
      (fun f => q13 q f ∧ q3 c f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
        (fun g => (q4 c r ∧ q2 q r (g 0)) ∧ q13 (some r) g ∧
          q3 (q5 c r) g)).map (q22 n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, q23]
    constructor
    · rintro ⟨hv, hR, h0⟩
      refine ⟨Fin.tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (Fin.tail f) := by
          rw [← h0]; exact (Fin.cons_self_tail f).symm
        rw [hf, q19] at hv
        rw [hf, q10] at hR
        exact ⟨⟨hR.1, hv.1⟩, hv.2, hR.2⟩
      · rw [← h0]; exact Fin.cons_self_tail f
    · rintro ⟨g, ⟨⟨h1, h2⟩, hg, hR⟩, rfl⟩
      exact ⟨(q19 q r g).2 ⟨h2, hg⟩, (q10 c r g).2 ⟨h1, hR⟩, by simp⟩
  unfold q20
  rw [e, Finset.card_map]
  split_ifs with hrc
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hrs
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hg⟩, h0⟩
        exact ⟨hg.1, hg.2, h0⟩
      · rintro ⟨hg, hR, h0⟩
        exact ⟨⟨⟨hrc, by rw [h0]; exact hrs⟩, hg, hR⟩, h0⟩
    · rw [Finset.card_eq_zero]
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_, h2⟩, _⟩, h0⟩
      exact hrs (by rw [← h0]; exact h2)
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, _⟩
    exact hrc h1

lemma q25 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i : Fin R) (j : Fin 2) :
    ((univ : Finset (Fin R)).filter
      (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j)).card =
      q1 (q11 none x i) (x i) j + q1 (q12 x i) (x i) j := by
  rw [Finset.card_filter]
  have split : ∀ i' : Fin R,
      (if (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j then 1 else 0) =
      (if i'.val + 1 = i.val ∧ x i' j = x i j then 1 else 0) +
        (if i.val + 1 = i'.val ∧ x i' j = x i j then 1 else 0) := by
    intro i'
    by_cases h1 : i'.val + 1 = i.val <;> by_cases h2 : i.val + 1 = i'.val <;>
      by_cases h3 : x i' j = x i j <;> simp [h1, h2, h3] <;> omega
  rw [Finset.sum_congr rfl (fun i' _ => split i'), Finset.sum_add_distrib]
  congr 1
  · rcases i with ⟨_ | k, hi⟩
    · refine Finset.sum_eq_zero (fun i' _ => ?_)
      rw [if_neg]
      rintro ⟨h1, _⟩
      simp at h1
    · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin R)]
      · simp [q11, q1]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp at h1 ⊢; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
  · by_cases hlt : i.val + 1 < R
    · rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin R)]
      · simp [q12, hlt, q1]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [q12, hlt, q1]
      · intro b _
        rw [if_neg]
        rintro ⟨h1, _⟩
        have := b.isLt
        omega

lemma q26 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i : Fin R) (j : Fin 2) :
    (∃ i' : Fin R, (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j) ↔
      0 < q1 (q11 none x i) (x i) j + q1 (q12 x i) (x i) j := by
  rw [← q25, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [Finset.mem_univ, true_and]

/-- No element has both an equal horizontal neighbor and an equal vertical neighbor. -/
def q27 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Prop :=
  ∀ i j, ¬ (q0 (x i) j ∧ ∃ i' : Fin R, (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j)

lemma q28 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : q27 x ↔ q13 none x := by
  unfold q27 q13 q2
  simp only [q26]

lemma q29 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Cond x ↔ q27 x := by
  constructor
  · intro hS i j ⟨⟨j', hj', ej⟩, ⟨i', hi', ei⟩⟩
    have h1 : eqNbr x (i, j') (i, j) := ⟨Or.inl ⟨rfl, hj'⟩, ej⟩
    have h2 : eqNbr x (i, j) (i', j) := ⟨Or.inr ⟨rfl, hi'.symm⟩, ei.symm⟩
    rcases hS (i, j') (i', j) (Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2))
      with h | h
    · simp only at h
      rw [h] at hi'
      omega
    · simp only at h
      rw [h] at hj'
      omega
  · intro hL p q hpq
    by_cases hp : q0 (x p.1) p.2
    · have key : ∀ q, Relation.ReflTransGen (eqNbr x) p q → q.1 = p.1 ∧ q0 (x q.1) q.2 := by
        intro q hq
        induction hq with
        | refl => exact ⟨rfl, hp⟩
        | @tail b c _ hbc ih =>
          obtain ⟨bi, bj⟩ := b
          obtain ⟨ci, cj⟩ := c
          obtain ⟨hb1, hbh⟩ := ih
          obtain ⟨hadj, he⟩ := hbc
          simp only at hb1 hbh hadj he ⊢
          rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
          · subst hr
            exact ⟨hb1, bj, hc, he⟩
          · subst hc
            exact absurd ⟨hbh, ci, hr.symm, he.symm⟩ (hL bi bj)
      exact Or.inl (key q hpq).1.symm
    · have key : ∀ q, Relation.ReflTransGen (eqNbr x) p q → q.2 = p.2 ∧ ¬ q0 (x q.1) q.2 := by
        intro q hq
        induction hq with
        | refl => exact ⟨rfl, hp⟩
        | @tail b c _ hbc ih =>
          obtain ⟨bi, bj⟩ := b
          obtain ⟨ci, cj⟩ := c
          obtain ⟨hb2, hbh⟩ := ih
          obtain ⟨hadj, he⟩ := hbc
          simp only at hb2 hbh hadj he ⊢
          rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
          · subst hr
            exact absurd ⟨cj, hc.symm, he.symm⟩ hbh
          · subst hc
            exact ⟨hb2, fun hch => hL ci bj ⟨hch, bi, hr, he⟩⟩
      exact Or.inr (key q hpq).1.symm

lemma q30 {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Cond x ↔ q13 none x := by
  rw [q29, q28]

/-! ## Kernel form of the transfer -/

lemma q31 {m : ℕ} (f : (Fin (m + 1) → Fin 3) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 3, f s = ∑ x : Fin 3, ∑ t : Fin m → Fin 3, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma q32 (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ s : Fin 2 → Fin 3, f s = ∑ x : Fin 3, ∑ y : Fin 3, f ![x, y] := by
  rw [q31]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [q31]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

lemma q33 (r : Fin 2 → Fin 3) : r = ![r 0, r 1] := by
  funext j
  fin_cases j <;> rfl

/-! Fast Boolean forms of the conditions for the kernel checks, tied to the definitions by
`decide` over all small cases. -/

/-- `q4 c r` as a Boolean. -/
def q34 (c : ℕ) (r : Fin 2 → Fin 3) : Bool :=
  decide ((r 0).val ≤ c) &&
    decide ((r 1).val ≤ max c ((r 0).val + 1))

/-- `q5 c r` by explicit maxima. -/
def q35 (c : ℕ) (r : Fin 2 → Fin 3) : ℕ :=
  max (max c ((r 0).val + 1)) ((r 1).val + 1)

/-- `q2 q r (some t)` as a Boolean. -/
def q36 (q : Option (Fin 2 → Fin 3)) (r t : Fin 2 → Fin 3) : Bool :=
  !((decide (r 1 = r 0)) && decide (0 < (match q with | none => 0 | some p => if p 0 = r 0 then 1 else 0) + (if t 0 = r 0 then 1 else 0))) &&
    !((decide (r 0 = r 1)) && decide (0 < (match q with | none => 0 | some p => if p 1 = r 1 then 1 else 0) + (if t 1 = r 1 then 1 else 0)))

/-- `q2 q r none` as a Boolean. -/
def q37 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) : Bool :=
  !((decide (r 1 = r 0)) && decide (0 < (match q with | none => 0 | some p => if p 0 = r 0 then 1 else 0))) &&
    !((decide (r 0 = r 1)) && decide (0 < (match q with | none => 0 | some p => if p 1 = r 1 then 1 else 0)))

lemma q38 : ∀ c : Fin 4, ∀ y1 y2 : Fin 3,
    decide (q4 c.val ![y1, y2]) = q34 c.val ![y1, y2] := by
  decide +kernel

lemma q39 : ∀ c : Fin 4, ∀ y1 y2 : Fin 3,
    q5 c.val ![y1, y2] = q35 c.val ![y1, y2] := by
  decide +kernel

lemma q40 : ∀ y1 y2 x y : Fin 3,
    decide (q2 none ![y1, y2] (some ![x, y])) = q36 none ![y1, y2] ![x, y] := by
  decide +kernel

lemma q41 : ∀ p1 p2 y1 y2 x y : Fin 3,
    decide (q2 (some ![p1, p2]) ![y1, y2] (some ![x, y])) =
      q36 (some ![p1, p2]) ![y1, y2] ![x, y] := by
  decide +kernel

lemma q42 : ∀ y1 y2 : Fin 3,
    decide (q2 none ![y1, y2] none) = q37 none ![y1, y2] := by
  decide +kernel

lemma q43 : ∀ p1 p2 y1 y2 : Fin 3,
    decide (q2 (some ![p1, p2]) ![y1, y2] none) = q37 (some ![p1, p2]) ![y1, y2] := by
  decide +kernel

lemma q44 (c : ℕ) (hc : c ≤ 3) (r : Fin 2 → Fin 3) : q4 c r ↔ q34 c r = true := by
  rw [q33 r, ← q38 ⟨c, by omega⟩, decide_eq_true_iff]

lemma q45 (c : ℕ) (hc : c ≤ 3) (r : Fin 2 → Fin 3) : q5 c r = q35 c r := by
  rw [q33 r]
  exact q39 ⟨c, by omega⟩ (r 0) (r 1)

lemma q46 (c : ℕ) (hc : c ≤ 3) (r : Fin 2 → Fin 3) : q35 c r ≤ 3 := by
  rw [← q45 c hc r]
  exact q7 c hc r

lemma q47 (q : Option (Fin 2 → Fin 3)) (r t : Fin 2 → Fin 3) : q2 q r (some t) ↔ q36 q r t = true := by
  rcases q with _ | p
  · rw [q33 r, q33 t, ← q40, decide_eq_true_iff]
  · rw [q33 p, q33 r, q33 t, ← q41, decide_eq_true_iff]

lemma q48 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) : q2 q r none ↔ q37 q r = true := by
  rcases q with _ | p
  · rw [q33 r, ← q42, decide_eq_true_iff]
  · rw [q33 p, q33 r, ← q43, decide_eq_true_iff]


/-- One step of the transfer, the rows below r enumerated entry by entry. -/
def q49 (g : Option (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → ℕ → ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  if q34 c r = true then
    ∑ x : Fin 3, ∑ y : Fin 3, (if q36 q r ![x, y] = true then g (some r) ![x, y] (q35 c r) else 0)
  else 0

lemma q50 (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) :
    q20 (n + 1) q r c = q49 (q20 n) q r c := by
  rw [q24, q32]
  unfold q49
  simp only [q44 c hc, q47, q45 c hc]

lemma q51 (g g' : Option (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → ℕ → ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ)
    (h : ∀ s, g (some r) s (q35 c r) = g' (some r) s (q35 c r)) : q49 g q r c = q49 g' q r c := by
  unfold q49
  simp only [h]

/-- q20(0) as a function. -/
def q52 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  if q37 q r = true ∧ q34 c r = true then 1 else 0

lemma q53 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) : q20 0 q r c = q52 q r c := by
  rw [q21]
  unfold q52
  simp only [q48, q44 c hc]

lemma q54 (c : ℕ) (hc : c ≤ 3) (r : Fin 2 → Fin 3) :
    ∀ p, some r = some p → ∀ j, (p j).val < q35 c r := by
  intro p hp j
  rw [← Option.some.inj hp, ← q45 c hc r]
  exact (q6 c r _).2 (Or.inr ⟨j, le_refl _⟩)

/-- q20(1, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def q55 : List (List (List ℕ)) :=
  [[[2, 2, 4, 4], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 4, 4, 4], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 4, 4]]]

/-- q20(1, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def q56 : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 4, 4, 4], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 4, 4]]], [[[0, 0, 0, 0], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 0, 0, 0], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 4, 4]]], [[[0, 0, 0, 0], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 4, 4, 4], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 0, 0, 0], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 4, 4]]], [[[2, 2, 4, 4], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 0, 0, 0], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 4, 4]]], [[[2, 2, 4, 4], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 0, 0, 0], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 4, 4, 4], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 0, 0]]], [[[2, 2, 4, 4], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 0, 0, 0], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 0, 0]]], [[[2, 2, 4, 4], [7, 7, 7, 7], [0, 0, 7, 7]], [[0, 7, 7, 7], [0, 4, 4, 4], [0, 7, 7, 7]], [[0, 0, 7, 7], [0, 0, 7, 7], [0, 0, 0, 0]]]]]

/-- q20(1) as a table. -/
def q57 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((q55.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((q56.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

/-- q20(2, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def q58 : List (List (List ℕ)) :=
  [[[11, 11, 22, 22], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 22, 22, 22], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 22, 22]]]

/-- q20(2, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def q59 : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 22, 22, 22], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 22, 22]]], [[[0, 0, 0, 0], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 0, 0, 0], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 22, 22]]], [[[0, 0, 0, 0], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 22, 22, 22], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 0, 0, 0], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 22, 22]]], [[[11, 11, 22, 22], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 0, 0, 0], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 22, 22]]], [[[11, 11, 22, 22], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 0, 0, 0], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 22, 22, 22], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 0, 0]]], [[[11, 11, 22, 22], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 0, 0, 0], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 0, 0]]], [[[11, 11, 22, 22], [46, 46, 46, 46], [0, 0, 46, 46]], [[0, 46, 46, 46], [0, 22, 22, 22], [0, 46, 46, 46]], [[0, 0, 46, 46], [0, 0, 46, 46], [0, 0, 0, 0]]]]]

/-- q20(2) as a table. -/
def q60 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((q58.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((q59.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

lemma q61 : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    q49 q52 none ![y1, y2] c.val = q57 none ![y1, y2] c.val := by
  decide +kernel

lemma q62 : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4, (p1.val < c.val ∧ p2.val < c.val) →
    q49 q52 (some ![p1, p2]) ![y1, y2] c.val = q57 (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma q63 : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    q49 q57 none ![y1, y2] c.val = q60 none ![y1, y2] c.val := by
  decide +kernel

lemma q64 : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4, (p1.val < c.val ∧ p2.val < c.val) →
    q49 q57 (some ![p1, p2]) ![y1, y2] c.val = q60 (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma q65 : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    q49 q60 none ![y1, y2] c.val + 10 * q57 none ![y1, y2] c.val =
      8 * q60 none ![y1, y2] c.val := by
  decide +kernel

lemma q66 : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4, (p1.val < c.val ∧ p2.val < c.val) →
    q49 q60 (some ![p1, p2]) ![y1, y2] c.val + 10 * q57 (some ![p1, p2]) ![y1, y2] c.val =
      8 * q60 (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma q67 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3)
    (hq : ∀ p, q = some p → ∀ j, (p j).val < c) :
    q20 1 q r c = q57 q r c := by
  rw [q50 _ q r c hc,
    q51 _ q52 q r c (fun s => q53 _ s _ (q46 c hc r))]
  rcases q with _ | p
  · rw [q33 r]
    exact q61 (r 0) (r 1) ⟨c, by omega⟩
  · rw [q33 p, q33 r]
    exact q62 (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩ ⟨hq p rfl 0, hq p rfl 1⟩

lemma q68 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3)
    (hq : ∀ p, q = some p → ∀ j, (p j).val < c) :
    q20 2 q r c = q60 q r c := by
  rw [show q20 2 q r c = q20 (1 + 1) q r c from rfl, q50 _ q r c hc,
    q51 _ q57 q r c
      (fun s => q67 _ s _ (q46 c hc r) (q54 c hc r))]
  rcases q with _ | p
  · rw [q33 r]
    exact q63 (r 0) (r 1) ⟨c, by omega⟩
  · rw [q33 p, q33 r]
    exact q64 (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩ ⟨hq p rfl 0, hq p rfl 1⟩

lemma q69 (n : ℕ) : ∀ (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ), c ≤ 3 →
    (∀ p, q = some p → ∀ j, (p j).val < c) →
    q20 (n + 3) q r c + 10 * q20 (n + 1) q r c = 8 * q20 (n + 2) q r c := by
  induction n with
  | zero =>
    intro q r c hc hq
    rw [show q20 (0 + 3) q r c = q20 (2 + 1) q r c from rfl, q50 2 q r c hc,
      q51 _ q60 q r c
        (fun s => q68 _ s _ (q46 c hc r) (q54 c hc r)),
      show q20 (0 + 1) q r c = q20 1 q r c from rfl, q67 q r c hc hq,
      show q20 (0 + 2) q r c = q20 2 q r c from rfl, q68 q r c hc hq]
    rcases q with _ | p
    · rw [q33 r]
      exact q65 (r 0) (r 1) ⟨c, by omega⟩
    · rw [q33 p, q33 r]
      exact q66 (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩ ⟨hq p rfl 0, hq p rfl 1⟩
  | succ n ih =>
    intro q r c hc hq
    rw [q50 (n + 3) q r c hc, q50 (n + 2) q r c hc, q50 (n + 1) q r c hc]
    unfold q49
    split_ifs with h
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs
      · exact ih _ _ _ (q46 c hc r) (q54 c hc r)
      · simp
    · simp

lemma q70 (n : ℕ) : a (n + 1) = ∑ r : Fin 2 → Fin 3, q20 (n) none r 0 := by
  unfold a q20
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr (fun f _ => ?_))
  rw [q30, q8, and_assoc]

lemma q71 (n : ℕ) : a (n + 4) + 10 * a (n + 2) = 8 * a (n + 3) := by
  rw [q70, q70, q70, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact q69 n none r 0 (by norm_num) (fun _ h => by cases h)

lemma q72 : a 1 = 2 := by
  rw [q70 0, q32]
  simp only [q21]
  decide +kernel

lemma q73 : a 2 = 9 := by
  have h : ∀ r, q20 1 none r 0 = q57 none r 0 := fun r => q67 none r 0 (by norm_num) (fun _ h => by cases h)
  rw [q70 1, q32]
  simp only [h]
  decide +kernel

lemma q74 : a 3 = 57 := by
  have h : ∀ r, q20 2 none r 0 = q60 none r 0 := fun r => q68 none r 0 (by norm_num) (fun _ h => by cases h)
  rw [q70 2, q32]
  simp only [h]
  decide +kernel

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = x(1 - x)(2 - 5x) / (1 - 8x + 10x^2). -/
theorem q75 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    (1 - 8 * X + 10 * X ^ 2) = X * (1 - X) * (2 - 5 * X) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - 8 * X + 10 * X ^ 2) = A - A * X ^ 1 * C 8 + A * X ^ 2 * C 10 := by
    rw [show (C (8 : ℚ) : ℚ⟦X⟧) = 8 from map_ofNat C 8,
      show (C (10 : ℚ) : ℚ⟦X⟧) = 10 from map_ofNat C 10]
    ring
  have e2 : (X * (1 - X) * (2 - 5 * X) : ℚ⟦X⟧) = X ^ 1 * C 2 - X ^ 2 * C 7 + X ^ 3 * C 5 := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2,
      show (C (5 : ℚ) : ℚ⟦X⟧) = 5 from map_ofNat C 5,
      show (C (7 : ℚ) : ℚ⟦X⟧) = 7 from map_ofNat C 7]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp [q72] <;> norm_num
  · simp [q72, q73] <;> norm_num
  · simp [q72, q73, q74] <;> norm_num
  · have h := q71 n
    
    have hq : (a (n + 4) : ℚ) + 10 * (a (n + 2) : ℚ) = 8 * (a (n + 3) : ℚ) := by exact_mod_cast h
    simp only [show ¬ (n + 4 = 0) by omega,
      if_false,
      if_true,
      show 1 ≤ n + 4 by omega,
      show n + 4 - 1 = n + 3 by omega,
      show ¬ (n + 3 = 0) by omega,
      show 2 ≤ n + 4 by omega,
      show n + 4 - 2 = n + 2 by omega,
      show ¬ (n + 2 = 0) by omega,
      show ¬ (n + 4 = 1) by omega,
      show ¬ (n + 4 = 2) by omega,
      show ¬ (n + 4 = 3) by omega]
    linear_combination hq

theorem q76 (b : ℕ → ℕ) (h2 : b 2 = 9) (h3 : b 3 = 57)
    (hr : ∀ n, b (n + 4) + 10 * b (n + 2) = 8 * b (n + 3)) :
    ∀ n : ℕ, 1 < n → (b n : ℝ) =
      (-(4 - Real.sqrt 6) ^ n * (-6 + Real.sqrt 6) + (4 + Real.sqrt 6) ^ n * (6 + Real.sqrt 6)) /
        40 := by
  have s2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 6 with hsdef
  set G : ℕ → ℝ := fun n => -(4 - s) ^ n * (-6 + s) + (4 + s) ^ n * (6 + s) with hG
  have Grec : ∀ n, G (n + 2) = 8 * G (n + 1) - 10 * G n := by
    intro n
    simp only [hG]
    have e1 : (4 - s) ^ 2 = 8 * (4 - s) - 10 := by linear_combination s2
    have e2 : (4 + s) ^ 2 = 8 * (4 + s) - 10 := by linear_combination s2
    rw [show (4 - s) ^ (n + 2) = (4 - s) ^ n * (4 - s) ^ 2 by ring,
      show (4 + s) ^ (n + 2) = (4 + s) ^ n * (4 + s) ^ 2 by ring, e1, e2]
    ring
  have G0 : G 0 = 12 := by simp only [hG]; ring
  have G1 : G 1 = 60 := by simp only [hG]; linear_combination 2 * s2
  have G2 : G 2 = 360 := by
    rw [show G 2 = G (0 + 2) from rfl, Grec, show G (0 + 1) = G 1 from rfl, G1, G0]; norm_num
  have G3 : G 3 = 2280 := by
    rw [show G 3 = G (1 + 2) from rfl, Grec, show G (1 + 1) = G 2 from rfl, G2, G1]; norm_num
  have key : ∀ k, (b (k + 2) : ℝ) * 40 = G (k + 2) ∧ (b (k + 3) : ℝ) * 40 = G (k + 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h2, G2]; norm_num
      · rw [h3, G3]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hr k
      have hq : ((b (k + 4) : ℕ) : ℝ) + 10 * b (k + 2) = 8 * b (k + 3) := by exact_mod_cast h
      have hg := Grec (k + 2)
      rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 1 = k + 3 from rfl] at hg
      rw [show k + 1 + 3 = k + 4 from rfl, hg]
      linear_combination 40 * hq + 8 * ih.2 - 10 * ih.1
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [eq_div_iff (by norm_num)]
  exact (key k).1

/-- Barker's closed form. -/
theorem q77 : ∀ n : ℕ, 1 < n → (a n : ℝ) =
      (-(4 - Real.sqrt 6) ^ n * (-6 + Real.sqrt 6) + (4 + Real.sqrt 6) ^ n * (6 + Real.sqrt 6)) /
        40 :=
  q76 a q73 q74 q71

/-- Both of Barker's conjectures. -/
theorem q78 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 8 * X + 10 * X ^ 2) = X * (1 - X) * (2 - 5 * X) ∧
    ∀ n : ℕ, 1 < n → (a n : ℝ) =
      (-(4 - Real.sqrt 6) ^ n * (-6 + Real.sqrt 6) + (4 + Real.sqrt 6) ^ n * (6 + Real.sqrt 6)) /
        40 :=
  ⟨q75, q77⟩

/-- Controls: the entry's terms a(1..10), from the recurrence and the first values. -/
theorem q79 : a 1 = 2 ∧ a 2 = 9 ∧ a 3 = 57 ∧ a 4 = 366 ∧ a 5 = 2358 ∧ a 6 = 15204 ∧ a 7 = 98052 ∧ a 8 = 632376 ∧ a 9 = 4078488 ∧ a 10 = 26304144 := by
  have r0 := q71 0; have r1 := q71 1; have r2 := q71 2; have r3 := q71 3; have r4 := q71 4; have r5 := q71 5; have r6 := q71 6
  have h1 := q72; have h2 := q73; have h3 := q74
  norm_num at r0 r1 r2 r3 r4 r5 r6
  omega

end OMA.S_oeis_a223381

theorem OMA.solution : type_of% @OMA.S_oeis_a223381.main :=
  OMA.S_oeis_a223381.q78

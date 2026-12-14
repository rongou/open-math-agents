import OMAStatements.S_oeis_a198474

namespace OMA.S_oeis_a198474

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance



instance {R C K : ℕ} : DecidablePred (@Cond R C K) := fun x => by
  unfold Cond; infer_instance


/-! ## Rows -/

/-- The number of horizontal neighbors of entry j of the row r with an equal value. -/
def bs (r : Fin 2 → Fin 3) (j : Fin 2) : ℕ :=
  ((univ : Finset (Fin 2)).filter
    (fun j' => (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ r j' = r j)).card

/-- 1 when the row q exists and its entry j is equal to r j. -/
def co (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (j : Fin 2) : ℕ :=
  match q with
  | none => 0
  | some p => if p j = r j then 1 else 0

/-- The condition on the row r with the row q above it and the row s below it. -/
def ce (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  ∀ j, (bs r j + co q r j + co s r j) % 2 = 1

instance (q : Option (Fin 2 → Fin 3)) (s : Option (Fin 2 → Fin 3)) : DecidablePred (fun r => ce q r s) :=
  fun r => by unfold ce; infer_instance

instance (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (ce q r s) := by
  unfold ce; infer_instance

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def ai {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@ai R C K c) := fun x => by
  unfold ai; infer_instance

/-- The same for one row. -/
def cg {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@cg C K c) := fun r => by
  unfold cg; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def bu {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma bt {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < bu c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold bu
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma bv {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : bu c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma cd {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ ai 0 x := by
  unfold RowMajorNew ai
  simp only [Nat.not_lt_zero, false_or]

lemma ak {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : ai c f ↔ cg c (f 0) := by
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

lemma aj {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    ai c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      cg c r ∧ ai (bu c r) h := by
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
        rw [bt]
        exact Or.inl h1
      · induction i' using Fin.cases with
        | zero =>
          left
          rw [bt]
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
      · rw [bt] at h1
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
def ca {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  match i with
  | ⟨0, _⟩ => q
  | ⟨k + 1, h⟩ => some (g ⟨k, Nat.lt_of_succ_lt h⟩)

/-- The row below row i of g, none for the last row. -/
def bw {n : ℕ} (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

/-- Every row of g satisfies the condition with the rows above and below it; q is the row above
the first row. -/
def am {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) : Prop :=
  ∀ i, ce (ca q g i) (g i) (bw g i)

instance {n : ℕ} (q : Option (Fin 2 → Fin 3)) : DecidablePred (@am n q) := fun g => by
  unfold am; infer_instance

lemma cq (q : Option (Fin 2 → Fin 3)) (g : Fin 1 → Fin 2 → Fin 3) :
    am q g ↔ ce q (g 0) none := by
  constructor
  · intro h
    exact h 0
  · intro h i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact h

lemma cc {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    ca q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = q := rfl

lemma cb {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3)
    (k : Fin (n + 1)) :
    ca q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = ca (some r) h k := by
  rcases k with ⟨_ | j, hk⟩ <;> rfl

lemma bz {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    bw (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = some (h 0) := by
  unfold bw
  rw [dif_pos (by simp)]
  rfl

lemma bx {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) (k : Fin (n + 1)) :
    bw (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = bw h k := by
  unfold bw
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos (by simp; omega), dif_pos hk]
    rfl
  · rw [dif_neg (by simp; omega), dif_neg hk]

lemma cp {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    am q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) ↔
      ce q r (some (h 0)) ∧ am (some r) h := by
  unfold am
  rw [Fin.forall_fin_succ]
  simp only [cc, cb, bz, bx,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Counting by the first row -/

/-- W(n, q, r, c): arrays with n + 1 rows, first row r with the row q above it, every row
satisfying the condition, values introduced in row major order after the values below c. -/
def W (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
    (fun g => am q g ∧ ai c g ∧ g 0 = r)).card

lemma ay (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W 0 q r c = if ce q r none ∧ cg c r then 1 else 0 := by
  unfold W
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
      exact ⟨(cq q _).2 hr.1, (ak c _).2 hr.2, rfl⟩
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hv, hR, h0⟩
    apply hr
    rw [← h0]
    exact ⟨(cq q f).1 hv, (ak c f).1 hR⟩

/-- Prepending the row r to an array with n + 1 rows. -/
def bq (n : ℕ) (r : Fin 2 → Fin 3) :
    (Fin (n + 1) → Fin 2 → Fin 3) ↪ (Fin (n + 2) → Fin 2 → Fin 3) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma br (n : ℕ) (r : Fin 2 → Fin 3) (g : Fin (n + 1) → Fin 2 → Fin 3) :
    bq n r g = Fin.cons r g := rfl

lemma aw (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) q r c = if cg c r then
      ∑ s : Fin 2 → Fin 3, (if ce q r (some s) then W n (some r) s (bu c r) else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 2 → Fin 3)).filter
      (fun f => am q f ∧ ai c f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
        (fun g => (cg c r ∧ ce q r (g 0)) ∧ am (some r) g ∧
          ai (bu c r) g)).map (bq n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, br]
    constructor
    · rintro ⟨hv, hR, h0⟩
      refine ⟨Fin.tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (Fin.tail f) := by
          rw [← h0]; exact (Fin.cons_self_tail f).symm
        rw [hf, cp] at hv
        rw [hf, aj] at hR
        exact ⟨⟨hR.1, hv.1⟩, hv.2, hR.2⟩
      · rw [← h0]; exact Fin.cons_self_tail f
    · rintro ⟨g, ⟨⟨h1, h2⟩, hg, hR⟩, rfl⟩
      exact ⟨(cp q r g).2 ⟨h2, hg⟩, (aj c r g).2 ⟨h1, hR⟩, by simp⟩
  unfold W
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

lemma cr {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i : Fin R) (j : Fin 2) :
    ((univ : Finset (Fin R)).filter
      (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j)).card =
      co (ca none x i) (x i) j + co (bw x i) (x i) j := by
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
      · simp [ca, co]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp at h1 ⊢; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
  · by_cases hlt : i.val + 1 < R
    · rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin R)]
      · simp [bw, hlt, co]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [bw, hlt, co]
      · intro b _
        rw [if_neg]
        rintro ⟨h1, _⟩
        have := b.isLt
        omega

lemma bp {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Cond x ↔ am none x := by
  unfold Cond am ce eqNbrs
  simp only [cr, bs, Nat.add_assoc]

/-! ## Kernel form of the transfer -/

lemma ci {m : ℕ} (f : (Fin (m + 1) → Fin 3) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 3, f s = ∑ x : Fin 3, ∑ t : Fin m → Fin 3, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma cj (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ s : Fin 2 → Fin 3, f s = ∑ x : Fin 3, ∑ y : Fin 3, f ![x, y] := by
  rw [ci]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [ci]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

lemma ch (r : Fin 2 → Fin 3) : r = ![r 0, r 1] := by
  funext j
  fin_cases j <;> rfl

/-- One step of the transfer, the rows below r enumerated entry by entry. -/
def T (g : Option (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → ℕ → ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  if cg c r then
    ∑ x : Fin 3, ∑ y : Fin 3, (if ce q r (some ![x, y]) then g (some r) ![x, y] (bu c r) else 0)
  else 0

lemma ax (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) q r c = T (W n) q r c := by
  rw [aw, T, cj]

lemma al (g g' : Option (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → ℕ → ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ)
    (h : ∀ s, g (some r) s (bu c r) = g' (some r) s (bu c r)) : T g q r c = T g' q r c := by
  unfold T
  simp only [h]

/-- W(0) as a function. -/
def ao (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ := if ce q r none ∧ cg c r then 1 else 0

lemma az : W 0 = ao := by
  funext q r c
  exact ay q r c

/-- W(1, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def aa : List (List (List ℕ)) :=
  [[[1, 1, 2, 2], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 2, 2, 2], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 2, 2]]]

/-- W(1, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def ae : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 2, 2, 2], [0, 1, 1, 1]], [[0, 0, 0, 0], [0, 0, 1, 1], [0, 0, 2, 2]]], [[[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [0, 0, 0, 0], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 0, 0], [0, 0, 2, 2]]], [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 2, 2, 2], [0, 0, 0, 0]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 1, 1], [0, 0, 2, 2]]], [[[1, 1, 2, 2], [0, 0, 0, 0], [0, 0, 1, 1]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 1, 1], [0, 0, 0, 0], [0, 0, 2, 2]]], [[[1, 1, 2, 2], [1, 1, 1, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 0, 0, 0], [0, 2, 2, 2], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 0, 0], [0, 0, 0, 0]]], [[[1, 1, 2, 2], [0, 0, 0, 0], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 0, 0, 0], [0, 1, 1, 1]], [[0, 0, 0, 0], [0, 0, 1, 1], [0, 0, 0, 0]]], [[[1, 1, 2, 2], [1, 1, 1, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [0, 2, 2, 2], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]]]

/-- W(1) as a table. -/
def ck (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((aa.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((ae.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

/-- W(2, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def ab : List (List (List ℕ)) :=
  [[[3, 3, 6, 6], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 6, 6, 6], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 6, 6]]]

/-- W(2, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def af : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 6, 6, 6], [0, 1, 1, 1]], [[0, 0, 0, 0], [0, 0, 1, 1], [0, 0, 6, 6]]], [[[0, 0, 0, 0], [5, 5, 5, 5], [0, 0, 0, 0]], [[0, 1, 1, 1], [0, 0, 0, 0], [0, 1, 1, 1]], [[0, 0, 1, 1], [0, 0, 0, 0], [0, 0, 6, 6]]], [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 5, 5]], [[0, 1, 1, 1], [0, 6, 6, 6], [0, 0, 0, 0]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 5, 5, 5], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 1, 1], [0, 0, 6, 6]]], [[[3, 3, 6, 6], [0, 0, 0, 0], [0, 0, 1, 1]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 1, 1], [0, 0, 0, 0], [0, 0, 6, 6]]], [[[3, 3, 6, 6], [1, 1, 1, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 5, 5, 5]], [[0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 1, 1]], [[0, 0, 0, 0], [0, 6, 6, 6], [0, 1, 1, 1]], [[0, 0, 5, 5], [0, 0, 0, 0], [0, 0, 0, 0]]], [[[3, 3, 6, 6], [0, 0, 0, 0], [0, 0, 1, 1]], [[0, 1, 1, 1], [0, 0, 0, 0], [0, 1, 1, 1]], [[0, 0, 0, 0], [0, 0, 5, 5], [0, 0, 0, 0]]], [[[3, 3, 6, 6], [1, 1, 1, 1], [0, 0, 0, 0]], [[0, 1, 1, 1], [0, 6, 6, 6], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]]]

/-- W(2) as a table. -/
def cl (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((ab.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((af.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

/-- W(3, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def ac : List (List (List ℕ)) :=
  [[[7, 7, 14, 14], [5, 5, 5, 5], [0, 0, 5, 5]], [[0, 5, 5, 5], [0, 14, 14, 14], [0, 5, 5, 5]], [[0, 0, 5, 5], [0, 0, 5, 5], [0, 0, 14, 14]]]

/-- W(3, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def ag : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 14, 14, 14], [0, 5, 5, 5]], [[0, 0, 0, 0], [0, 0, 5, 5], [0, 0, 14, 14]]], [[[0, 0, 0, 0], [9, 9, 9, 9], [0, 0, 0, 0]], [[0, 5, 5, 5], [0, 0, 0, 0], [0, 5, 5, 5]], [[0, 0, 5, 5], [0, 0, 0, 0], [0, 0, 14, 14]]], [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 9, 9]], [[0, 5, 5, 5], [0, 14, 14, 14], [0, 0, 0, 0]], [[0, 0, 5, 5], [0, 0, 5, 5], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [5, 5, 5, 5], [0, 0, 5, 5]], [[0, 9, 9, 9], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 5, 5], [0, 0, 14, 14]]], [[[7, 7, 14, 14], [0, 0, 0, 0], [0, 0, 5, 5]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 5, 5], [0, 0, 0, 0], [0, 0, 14, 14]]], [[[7, 7, 14, 14], [5, 5, 5, 5], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 9, 9, 9]], [[0, 0, 5, 5], [0, 0, 5, 5], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [5, 5, 5, 5], [0, 0, 5, 5]], [[0, 0, 0, 0], [0, 14, 14, 14], [0, 5, 5, 5]], [[0, 0, 9, 9], [0, 0, 0, 0], [0, 0, 0, 0]]], [[[7, 7, 14, 14], [0, 0, 0, 0], [0, 0, 5, 5]], [[0, 5, 5, 5], [0, 0, 0, 0], [0, 5, 5, 5]], [[0, 0, 0, 0], [0, 0, 9, 9], [0, 0, 0, 0]]], [[[7, 7, 14, 14], [5, 5, 5, 5], [0, 0, 0, 0]], [[0, 5, 5, 5], [0, 14, 14, 14], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]]]

/-- W(3) as a table. -/
def cm (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((ac.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((ag.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

/-- W(4, none, r, c) for c <= 3, nested by the entries of r and then c. -/
def ad : List (List (List ℕ)) :=
  [[[19, 19, 38, 38], [9, 9, 9, 9], [0, 0, 9, 9]], [[0, 9, 9, 9], [0, 38, 38, 38], [0, 9, 9, 9]], [[0, 0, 9, 9], [0, 0, 9, 9], [0, 0, 38, 38]]]

/-- W(4, some p, r, c) for c <= 3, nested by the entries of p, of r, and then c. -/
def ah : List (List (List (List (List ℕ)))) :=
  [[[[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 38, 38, 38], [0, 9, 9, 9]], [[0, 0, 0, 0], [0, 0, 9, 9], [0, 0, 38, 38]]], [[[0, 0, 0, 0], [29, 29, 29, 29], [0, 0, 0, 0]], [[0, 9, 9, 9], [0, 0, 0, 0], [0, 9, 9, 9]], [[0, 0, 9, 9], [0, 0, 0, 0], [0, 0, 38, 38]]], [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 29, 29]], [[0, 9, 9, 9], [0, 38, 38, 38], [0, 0, 0, 0]], [[0, 0, 9, 9], [0, 0, 9, 9], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [9, 9, 9, 9], [0, 0, 9, 9]], [[0, 29, 29, 29], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 9, 9], [0, 0, 38, 38]]], [[[19, 19, 38, 38], [0, 0, 0, 0], [0, 0, 9, 9]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 9, 9], [0, 0, 0, 0], [0, 0, 38, 38]]], [[[19, 19, 38, 38], [9, 9, 9, 9], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 29, 29, 29]], [[0, 0, 9, 9], [0, 0, 9, 9], [0, 0, 0, 0]]]], [[[[0, 0, 0, 0], [9, 9, 9, 9], [0, 0, 9, 9]], [[0, 0, 0, 0], [0, 38, 38, 38], [0, 9, 9, 9]], [[0, 0, 29, 29], [0, 0, 0, 0], [0, 0, 0, 0]]], [[[19, 19, 38, 38], [0, 0, 0, 0], [0, 0, 9, 9]], [[0, 9, 9, 9], [0, 0, 0, 0], [0, 9, 9, 9]], [[0, 0, 0, 0], [0, 0, 29, 29], [0, 0, 0, 0]]], [[[19, 19, 38, 38], [9, 9, 9, 9], [0, 0, 0, 0]], [[0, 9, 9, 9], [0, 38, 38, 38], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]]]

/-- W(4) as a table. -/
def cn (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  match q with
  | none => ((ad.getD (r 0).val []).getD (r 1).val []).getD c 0
  | some p => ((((ah.getD (p 0).val []).getD (p 1).val []).getD (r 0).val []).getD (r 1).val []).getD c 0

lemma be : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T ao none ![y1, y2] c.val = ck none ![y1, y2] c.val := by
  decide +kernel

lemma bj : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T ao (some ![p1, p2]) ![y1, y2] c.val = ck (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma bf : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T ck none ![y1, y2] c.val = cl none ![y1, y2] c.val := by
  decide +kernel

lemma bk : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T ck (some ![p1, p2]) ![y1, y2] c.val = cl (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma bg : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cl none ![y1, y2] c.val = cm none ![y1, y2] c.val := by
  decide +kernel

lemma bl : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cl (some ![p1, p2]) ![y1, y2] c.val = cm (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma bh : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cm none ![y1, y2] c.val = cn none ![y1, y2] c.val := by
  decide +kernel

lemma bm : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cm (some ![p1, p2]) ![y1, y2] c.val = cn (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma bi : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cn none ![y1, y2] c.val + 16 * ck none ![y1, y2] c.val =
      9 * cm none ![y1, y2] c.val := by
  decide +kernel

lemma bn : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T cn (some ![p1, p2]) ![y1, y2] c.val + 16 * ck (some ![p1, p2]) ![y1, y2] c.val =
      9 * cm (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

lemma ap (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) :
    W 1 q r c = ck q r c := by
  rw [ax, az]
  rcases q with _ | p
  · rw [ch r]
    exact be (r 0) (r 1) ⟨c, by omega⟩
  · rw [ch p, ch r]
    exact bj (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩

lemma aq (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) :
    W 2 q r c = cl q r c := by
  rw [show W 2 q r c = W (1 + 1) q r c from rfl, ax,
    al _ ck q r c (fun s => ap _ s _ (bv c hc r))]
  rcases q with _ | p
  · rw [ch r]
    exact bf (r 0) (r 1) ⟨c, by omega⟩
  · rw [ch p, ch r]
    exact bk (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩

lemma ar (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) :
    W 3 q r c = cm q r c := by
  rw [show W 3 q r c = W (2 + 1) q r c from rfl, ax,
    al _ cl q r c (fun s => aq _ s _ (bv c hc r))]
  rcases q with _ | p
  · rw [ch r]
    exact bg (r 0) (r 1) ⟨c, by omega⟩
  · rw [ch p, ch r]
    exact bl (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩

lemma au (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) :
    W 4 q r c = cn q r c := by
  rw [show W 4 q r c = W (3 + 1) q r c from rfl, ax,
    al _ cm q r c (fun s => ar _ s _ (bv c hc r))]
  rcases q with _ | p
  · rw [ch r]
    exact bh (r 0) (r 1) ⟨c, by omega⟩
  · rw [ch p, ch r]
    exact bm (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩

lemma av (n : ℕ) : ∀ (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ), c ≤ 3 →
    W (n + 5) q r c + 16 * W (n + 1) q r c = 9 * W (n + 3) q r c := by
  induction n with
  | zero =>
    intro q r c hc
    rw [show W (0 + 5) q r c = W (4 + 1) q r c from rfl, ax 4 q r c,
      al _ cn q r c (fun s => au _ s _ (bv c hc r)),
      show W (0 + 1) q r c = W 1 q r c from rfl, ap q r c hc,
      show W (0 + 3) q r c = W 3 q r c from rfl, ar q r c hc]
    rcases q with _ | p
    · rw [ch r]
      exact bi (r 0) (r 1) ⟨c, by omega⟩
    · rw [ch p, ch r]
      exact bn (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩
  | succ n ih =>
    intro q r c hc
    rw [ax (n + 5), ax (n + 3), ax (n + 1)]
    unfold T
    split_ifs with h
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs
      · exact ih _ _ _ (bv c hc r)
      · simp
    · simp

lemma ba (n : ℕ) : a (n + 1) = ∑ r : Fin 2 → Fin 3, W (2 * n + 1) none r 0 := by
  unfold a W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr (fun f _ => ?_))
  rw [bp, cd, and_assoc]

lemma bc (n : ℕ) : a (n + 3) + 16 * a (n + 1) = 9 * a (n + 2) := by
  rw [ba (n + 2), ba (n + 1), ba n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  exact av (2 * n) none r 0 (by norm_num)

lemma bb : a 1 = 2 := by
  have h : ∀ r, W 1 none r 0 = ck none r 0 := fun r => ap none r 0 (by norm_num)
  rw [ba 0, cj]
  simp only [h]
  decide +kernel

lemma bd : a 2 = 12 := by
  have h : ∀ r, W 3 none r 0 = cm none r 0 := fun r => ar none r 0 (by norm_num)
  rw [ba 1, cj]
  simp only [h]
  decide +kernel

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = 2x(1 - 3x) / (1 - 9x + 16x^2). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    (1 - 9 * X + 16 * X ^ 2) = 2 * X * (1 - 3 * X) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - 9 * X + 16 * X ^ 2) = A - A * X ^ 1 * C 9 + A * X ^ 2 * C 16 := by
    rw [show (C (9 : ℚ) : ℚ⟦X⟧) = 9 from map_ofNat C 9,
      show (C (16 : ℚ) : ℚ⟦X⟧) = 16 from map_ofNat C 16]
    ring
  have e2 : (2 * X * (1 - 3 * X) : ℚ⟦X⟧) = X ^ 1 * C 2 - X ^ 2 * C 6 := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2,
      show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat C 6]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | n
  · simp
  · simp [bb] <;> norm_num
  · simp [bb, bd] <;> norm_num
  · have h := bc n
    
    have hq : (a (n + 3) : ℚ) + 16 * (a (n + 1) : ℚ) = 9 * (a (n + 2) : ℚ) := by exact_mod_cast h
    simp only [show ¬ (n + 3 = 0) by omega,
      if_false,
      if_true,
      show 1 ≤ n + 3 by omega,
      show n + 3 - 1 = n + 2 by omega,
      show ¬ (n + 2 = 0) by omega,
      show 2 ≤ n + 3 by omega,
      show n + 3 - 2 = n + 1 by omega,
      show ¬ (n + 1 = 0) by omega,
      show ¬ (n + 3 = 1) by omega,
      show ¬ (n + 3 = 2) by omega]
    linear_combination hq

theorem cf (b : ℕ → ℕ) (h1 : b 1 = 2) (h2 : b 2 = 12)
    (hr : ∀ n, b (n + 3) + 16 * b (n + 1) = 9 * b (n + 2)) :
    ∀ n : ℕ, 1 ≤ n → (b n : ℝ) =
      (2 ^ (-4 - (n : ℤ)) * ((9 - Real.sqrt 17) ^ n * (-5 + 3 * Real.sqrt 17) +
        (9 + Real.sqrt 17) ^ n * (5 + 3 * Real.sqrt 17))) / Real.sqrt 17 := by
  have s2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 17 with hsdef
  set G : ℕ → ℝ := fun n => (9 - s) ^ n * (-5 + 3 * s) + (9 + s) ^ n * (5 + 3 * s) with hG
  have Grec : ∀ n, G (n + 2) = 18 * G (n + 1) - 64 * G n := by
    intro n
    simp only [hG]
    have e1 : (9 - s) ^ 2 = 18 * (9 - s) - 64 := by linear_combination s2
    have e2 : (9 + s) ^ 2 = 18 * (9 + s) - 64 := by linear_combination s2
    rw [show (9 - s) ^ (n + 2) = (9 - s) ^ n * (9 - s) ^ 2 by ring,
      show (9 + s) ^ (n + 2) = (9 + s) ^ n * (9 + s) ^ 2 by ring, e1, e2]
    ring
  have G0 : G 0 = 6 * s := by simp only [hG]; ring
  have G1 : G 1 = 64 * s := by simp only [hG]; linear_combination 0 * s2
  have key : ∀ k, (b (k + 1) : ℝ) * 2 ^ (k + 5) * s = G (k + 1) ∧
      (b (k + 2) : ℝ) * 2 ^ (k + 6) * s = G (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h1, G1]; push_cast; ring
      · rw [h2, Grec, G1, G0]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hr k
      have hq : ((b (k + 3) : ℕ) : ℝ) + 16 * b (k + 1) = 9 * b (k + 2) := by exact_mod_cast h
      have hg := Grec (k + 1)
      rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at hg
      rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 6 = k + 7 from rfl, hg]
      linear_combination (2 ^ (k + 7) * s) * hq + 18 * ih.2 - 64 * ih.1
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have hz : (2 : ℝ) ^ (-4 - ((k + 1 : ℕ) : ℤ)) = 1 / 2 ^ (k + 5) := by
    rw [show -4 - ((k + 1 : ℕ) : ℤ) = -((k + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  show (b (k + 1) : ℝ) = (2 ^ (-4 - ((k + 1 : ℕ) : ℤ)) * G (k + 1)) / s
  rw [hz, ← hk]
  field_simp

/-- Barker's closed form. -/
theorem bo : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (2 ^ (-4 - (n : ℤ)) * ((9 - Real.sqrt 17) ^ n * (-5 + 3 * Real.sqrt 17) +
        (9 + Real.sqrt 17) ^ n * (5 + 3 * Real.sqrt 17))) / Real.sqrt 17 :=
  cf a bb bd bc

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 9 * X + 16 * X ^ 2) = 2 * X * (1 - 3 * X) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (2 ^ (-4 - (n : ℤ)) * ((9 - Real.sqrt 17) ^ n * (-5 + 3 * Real.sqrt 17) +
        (9 + Real.sqrt 17) ^ n * (5 + 3 * Real.sqrt 17))) / Real.sqrt 17 :=
  ⟨gf, bo⟩

end OMA.S_oeis_a198474

theorem OMA.solution : type_of% @OMA.S_oeis_a198474.main :=
  OMA.S_oeis_a198474.conjecture

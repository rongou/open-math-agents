import OMAStatements.S_oeis_a398693

namespace OMA.S_oeis_a398693.Proof

open OMA.S_oeis_a398693

/-! ### Section 1: Columns, Rows, Prefix Sums, Conjugation, Meet, Join -/

def col {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun x => j ≤ x)).card

def pref {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, row p i

lemma dom_iff_pref {n : ℕ} (p q : Nat.Partition n) :
    Dom p q ↔ ∀ k, pref p k ≤ pref q k := Iff.rfl

lemma col_anti {n : ℕ} (p : Nat.Partition n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    col p j₂ ≤ col p j₁ := by
  unfold col
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro x
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (le_trans h h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma col_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : n < j) :
    col p j = 0 := by
  unfold col
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx
  have hle : x ≤ n := by
    have := Multiset.le_sum_of_mem hx
    rw [p.parts_sum] at this
    exact this
  omega

lemma row_eq_card_col {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    row p i = ((Finset.Icc 1 n).filter (fun j => i < col p j)).card := rfl

lemma le_row_iff_lt_col {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    j ≤ row p i ↔ i < col p j := by
  have hmem : ∀ x ∈ Finset.Icc 1 n, i < col p x → ∀ y ∈ Finset.Icc 1 x, i < col p y := by
    intro x _ hx y hy
    have hxy : y ≤ x := (Finset.mem_Icc.mp hy).2
    exact lt_of_lt_of_le hx (col_anti p hxy)
  constructor
  · intro hle
    by_contra hnot
    have hsub : (Finset.Icc 1 n).filter (fun x => i < col p x) ⊆ Finset.Ico 1 j := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
      refine ⟨hx.1.1, ?_⟩
      by_contra hge
      push_neg at hge
      exact hnot (lt_of_lt_of_le hx.2 (col_anti p hge))
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    rw [row_eq_card_col] at hle
    omega
  · intro hlt
    have hsub : Finset.Icc 1 j ⊆ (Finset.Icc 1 n).filter (fun x => i < col p x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1, le_trans hx.2 hjn⟩, lt_of_lt_of_le hlt (col_anti p hx.2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    rw [row_eq_card_col]
    omega

lemma row_le_n {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  rw [row_eq_card_col]
  calc ((Finset.Icc 1 n).filter (fun j => i < col p j)).card
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by rw [Nat.card_Icc]; omega

lemma le_row_iff_lt_col' {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hj1 : 1 ≤ j) :
    j ≤ row p i ↔ i < col p j := by
  by_cases hjn : j ≤ n
  · exact le_row_iff_lt_col p hj1 hjn
  · push_neg at hjn
    have h1 : ¬ (j ≤ row p i) := by have := row_le_n p i; omega
    have h2 : ¬ (i < col p j) := by rw [col_eq_zero_of_gt p hjn]; omega
    exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

lemma row_anti {n : ℕ} (p : Nat.Partition n) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    row p i₂ ≤ row p i₁ := by
  rw [row_eq_card_col, row_eq_card_col]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt h hj.2⟩

lemma card_parts_le_n {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have hgen : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.card ≤ s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
      have hih : s.card ≤ s.sum := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      omega
  have := hgen p.parts (fun x hx => p.parts_pos hx)
  rw [p.parts_sum] at this
  exact this

lemma col_le_n {n : ℕ} (p : Nat.Partition n) (j : ℕ) : col p j ≤ n := by
  unfold col
  exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (card_parts_le_n p)

lemma row_eq_zero_of_ge {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : n ≤ i) :
    row p i = 0 := by
  rw [row_eq_card_col, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have := col_le_n p j
  omega

lemma sum_col_eq_n {n : ℕ} (p : Nat.Partition n) :
    ∑ j ∈ Finset.Icc 1 n, col p j = n := by
  have hsum : ∀ s : Multiset ℕ, (∀ x ∈ s, x ≤ n) →
      ∑ j ∈ Finset.Icc 1 n, (s.filter (fun x => j ≤ x)).card = s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.filter_cons, Multiset.sum_cons]
      have hsub : ∑ j ∈ Finset.Icc 1 n,
          ((if j ≤ a then ({a} : Multiset ℕ) else 0) + s.filter (fun x => j ≤ x)).card =
          ∑ j ∈ Finset.Icc 1 n, ((if j ≤ a then 1 else 0) + (s.filter (fun x => j ≤ x)).card) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Multiset.card_add]
        split_ifs <;> simp
      rw [hsub, Finset.sum_add_distrib, ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
      have ha : a ≤ n := hs a (Multiset.mem_cons_self a s)
      have h1 : ∑ j ∈ Finset.Icc 1 n, (if j ≤ a then 1 else 0) = a := by
        rw [← Finset.card_filter]
        have heq : (Finset.Icc 1 n).filter (fun j => j ≤ a) = Finset.Icc 1 a := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      rw [h1]
  have hle : ∀ x ∈ p.parts, x ≤ n := fun x hx => by
    have := Multiset.le_sum_of_mem hx
    rw [p.parts_sum] at this
    exact this
  simpa [col, p.parts_sum] using hsum p.parts hle

lemma pref_n_eq {n : ℕ} (p : Nat.Partition n) : pref p n = n := by
  unfold pref
  have h1 : ∑ i ∈ Finset.range n, row p i =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 n, if i < col p j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [row_eq_card_col, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ j ∈ Finset.Icc 1 n,
      (∑ i ∈ Finset.range n, if i < col p j then 1 else 0) = col p j := by
    intro j _
    rw [← Finset.card_filter]
    have hle : col p j ≤ n := col_le_n p j
    have heq : (Finset.range n).filter (fun i => i < col p j) = Finset.range (col p j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  rw [Finset.sum_congr rfl h2, sum_col_eq_n]

lemma pref_eq_n_of_ge {n : ℕ} (p : Nat.Partition n) {k : ℕ} (hk : n ≤ k) : pref p k = n := by
  have h1 : pref p k = pref p n + ∑ i ∈ Finset.Ico n k, row p i := by
    unfold pref
    rw [← Finset.sum_range_add_sum_Ico _ hk]
  rw [h1, pref_n_eq]
  have h2 : ∑ i ∈ Finset.Ico n k, row p i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact row_eq_zero_of_ge p (Finset.mem_Ico.mp hi).1
  omega

lemma pref_succ {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    pref p (k + 1) = pref p k + row p k := by
  unfold pref
  exact Finset.sum_range_succ _ k

lemma pref_zero {n : ℕ} (p : Nat.Partition n) : pref p 0 = 0 := rfl

lemma pref_le_n {n : ℕ} (p : Nat.Partition n) (k : ℕ) : pref p k ≤ n := by
  by_cases hk : k ≤ n
  · calc pref p k = ∑ i ∈ Finset.range k, row p i := rfl
      _ ≤ ∑ i ∈ Finset.range n, row p i := Finset.sum_le_sum_of_subset (Finset.range_mono hk)
      _ = n := pref_n_eq p
  · rw [pref_eq_n_of_ge p (le_of_not_ge hk)]

lemma pref_mono {n : ℕ} (p : Nat.Partition n) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    pref p k₁ ≤ pref p k₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma pref_concave {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    pref p k + pref p (k + 2) ≤ 2 * pref p (k + 1) := by
  rw [pref_succ p (k + 1), pref_succ p k]
  have h := row_anti p (show k ≤ k + 1 by omega)
  omega

lemma row_eq_pref_sub {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    row p k = pref p (k + 1) - pref p k := by
  rw [pref_succ]; omega

lemma parts_count_eq_col_sub {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : 1 ≤ j) :
    p.parts.count j = col p j - col p (j + 1) := by
  unfold col
  have h : (p.parts.filter (fun x => j ≤ x)).card =
      p.parts.count j + (p.parts.filter (fun x => j + 1 ≤ x)).card := by
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.filter_cons, Multiset.count_cons, Multiset.card_add]
      by_cases h1 : j = a
      · subst h1
        have hlt : ¬ (j + 1 ≤ j) := by omega
        simp [hlt, ih]; omega
      · by_cases h2 : j ≤ a
        · have h3 : j + 1 ≤ a := by omega
          simp [h1, h2, h3, ih]; omega
        · have h3 : ¬ (j + 1 ≤ a) := by omega
          simp [h1, h2, h3, ih]
  omega

lemma col_eq_card_row {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : 1 ≤ j) :
    col p j = ((Finset.range n).filter (fun i => j ≤ row p i)).card := by
  have heq : (Finset.range n).filter (fun i => j ≤ row p i) = Finset.range (col p j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, le_row_iff_lt_col' p hj]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (col_le_n p j), h⟩⟩
  rw [heq, Finset.card_range]

lemma ext_of_row {n : ℕ} {p q : Nat.Partition n} (h : ∀ i, row p i = row q i) : p = q := by
  ext j
  by_cases hj : j = 0
  · subst hj
    have hp : p.parts.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h0 => Nat.lt_irrefl 0 (p.parts_pos h0))
    have hq : q.parts.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h0 => Nat.lt_irrefl 0 (q.parts_pos h0))
    rw [hp, hq]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    rw [parts_count_eq_col_sub p hj1, parts_count_eq_col_sub q hj1]
    have hc : ∀ m, 1 ≤ m → col p m = col q m := fun m hm => by
      rw [col_eq_card_row p hm, col_eq_card_row q hm]
      simp_rw [h]
    rw [hc j hj1, hc (j + 1) (by omega)]

lemma ext_of_pref {n : ℕ} {p q : Nat.Partition n} (h : ∀ k, pref p k = pref q k) : p = q :=
  ext_of_row (fun i => by rw [row_eq_pref_sub, row_eq_pref_sub, h, h])

lemma dom_refl {n : ℕ} (p : Nat.Partition n) : Dom p p := fun _ => le_rfl

lemma dom_trans {n : ℕ} {p q r : Nat.Partition n} (h1 : Dom p q) (h2 : Dom q r) : Dom p r :=
  fun k => le_trans (h1 k) (h2 k)

lemma dom_antisymm {n : ℕ} {p q : Nat.Partition n} (h1 : Dom p q) (h2 : Dom q p) : p = q :=
  ext_of_pref (fun k => le_antisymm (h1 k) (h2 k))

/-- Construct a partition of `n` from an antitone function `f : ℕ → ℕ` summing to `n` on `range n`. -/
def ofFun {n : ℕ} (f : ℕ → ℕ) (hanti : ∀ i₁ i₂, i₁ ≤ i₂ → f i₂ ≤ f i₁)
    (hsum : ∑ i ∈ Finset.range n, f i = n) : Nat.Partition n where
  parts := ((Finset.range n).val.map f).filter (0 < ·)
  parts_pos := by
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  parts_sum := by
    have h1 : (((Finset.range n).val.map f).filter (0 < ·)).sum =
        ((Finset.range n).val.map f).sum := by
      clear hsum hanti
      induction (Finset.range n).val using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.filter_cons, Multiset.sum_cons]
        by_cases ha : 0 < f a
        · simp [ha, ih]
        · have h0 : f a = 0 := by omega
          simp [ha, h0, ih]
    rw [h1]
    exact hsum

lemma col_ofFun {n : ℕ} (f : ℕ → ℕ) (hanti : ∀ i₁ i₂, i₁ ≤ i₂ → f i₂ ≤ f i₁)
    (hsum : ∑ i ∈ Finset.range n, f i = n) {j : ℕ} (hj : 1 ≤ j) :
    col (ofFun f hanti hsum) j = ((Finset.range n).filter (fun i => j ≤ f i)).card := by
  unfold col ofFun
  simp only
  have h1 : (((Finset.range n).val.map f).filter (0 < ·)).filter (j ≤ ·) =
      ((Finset.range n).val.map f).filter (j ≤ ·) := by
    rw [Multiset.filter_filter]
    congr 1; funext x
    exact propext ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le (by omega) h⟩⟩
  rw [h1, Multiset.filter_map, Multiset.card_map]
  rfl

lemma row_ofFun {n : ℕ} (f : ℕ → ℕ) (hanti : ∀ i₁ i₂, i₁ ≤ i₂ → f i₂ ≤ f i₁)
    (hsum : ∑ i ∈ Finset.range n, f i = n) (i : ℕ) :
    row (ofFun f hanti hsum) i = if i < n then f i else 0 := by
  have hfn : ∀ k < n, f k ≤ n := fun k hk => by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    omega
  rw [row_eq_card_col]
  split_ifs with hi
  · have heq : (Finset.Icc 1 n).filter (fun j => i < col (ofFun f hanti hsum) j) =
        Finset.Icc 1 (f i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, _⟩, hlt⟩
        refine ⟨hj1, ?_⟩
        rw [col_ofFun f hanti hsum hj1] at hlt
        by_contra hnot
        push_neg at hnot
        have hsub : (Finset.range n).filter (fun k => j ≤ f k) ⊆ Finset.range i := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          by_contra hge
          push_neg at hge
          have := hanti _ _ hge
          omega
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        omega
      · rintro ⟨hj1, hjf⟩
        refine ⟨⟨hj1, le_trans hjf (hfn i hi)⟩, ?_⟩
        rw [col_ofFun f hanti hsum hj1]
        have hsub : Finset.range (i + 1) ⊆ (Finset.range n).filter (fun k => j ≤ f k) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          exact ⟨by omega, le_trans hjf (hanti _ _ (by omega))⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        omega
    rw [heq, Nat.card_Icc]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [col_ofFun f hanti hsum hj1]
    have : ((Finset.range n).filter (fun k => j ≤ f k)).card ≤ n := by
      calc _ ≤ (Finset.range n).card := Finset.card_filter_le _ _
        _ = n := Finset.card_range n
    omega

/-- Construct a partition of `n` from a list of positive nonincreasing integers summing to `n`. -/
def ofList {n : ℕ} (L : List ℕ) (hanti : L.Pairwise (· ≥ ·))
    (hsum : L.sum = n) : Nat.Partition n :=
  ofFun (fun i => L.getD i 0)
    (by
      intro i₁ i₂ hle
      have hget : ∀ (M : List ℕ), M.Pairwise (· ≥ ·) → ∀ a b, a ≤ b → M.getD b 0 ≤ M.getD a 0 := by
        intro M hM
        induction M with
        | nil => intro _ _ _; simp
        | cons x xs ih =>
          rw [List.pairwise_cons] at hM
          intro a b hab
          cases a with
          | zero =>
            cases b with
            | zero => simp
            | succ b' =>
              simp only [List.getD_cons_zero, List.getD_cons_succ]
              by_cases hb : b' < xs.length
              · rw [List.getD_eq_getElem _ _ hb]
                exact hM.1 _ (List.getElem_mem hb)
              · rw [List.getD_eq_default _ _ (le_of_not_gt hb)]
                exact Nat.zero_le _
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              simp only [List.getD_cons_succ]
              exact ih hM.2 a' b' (Nat.le_of_succ_le_succ hab)
      exact hget L hanti i₁ i₂ hle)
    (by
      have hlen_zero : ∀ i ≥ n, L.getD i 0 = 0 := by
        intro i hi
        by_cases hlt : i < L.length
        · -- if all elements before i are >= L[i] > 0, sum >= (i+1) * L[i]
          by_contra hne
          have hpos : 1 ≤ L[i] := by
            rw [List.getD_eq_getElem _ _ hlt] at hne; omega
          have hsum_ge : ∀ (M : List ℕ), M.Pairwise (· ≥ ·) → ∀ k (hk : k < M.length),
              (k + 1) * M[k] ≤ M.sum := by
            intro M hM
            induction M with
            | nil => intro k hk; simp at hk
            | cons x xs ih =>
              rw [List.pairwise_cons] at hM
              intro k hk
              cases k with
              | zero => simp
              | succ k' =>
                simp only [List.getElem_cons_succ, List.sum_cons]
                have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
                have h1 := ih hM.2 k' hk'
                have h2 : xs[k'] ≤ x := hM.1 _ (List.getElem_mem hk')
                nlinarith
          have := hsum_ge L hanti i hlt
          nlinarith
        · exact List.getD_eq_default _ _ (le_of_not_gt hlt)
      have hlist_sum : ∀ (M : List ℕ) (m : ℕ), (∀ i ≥ m, M.getD i 0 = 0) →
          ∑ i ∈ Finset.range m, M.getD i 0 = M.sum := by
        intro M
        induction M with
        | nil => intro m _; simp
        | cons x xs ih =>
          intro m hm
          cases m with
          | zero =>
            have hx : x = 0 := hm 0 (le_rfl)
            have hxs : xs.sum = 0 := by
              rw [← ih 0 (fun i _ => hm (i + 1) (Nat.zero_le _))]; simp
            simp [hx, hxs]
          | succ m' =>
            rw [Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
            rw [ih m' (fun i hi => hm (i + 1) (Nat.succ_le_succ hi)), add_comm]
      rw [hlist_sum L n hlen_zero, hsum])

lemma row_ofList {n : ℕ} (L : List ℕ) (hanti : L.Pairwise (· ≥ ·))
    (hsum : L.sum = n) (i : ℕ) :
    row (ofList L hanti hsum) i = L.getD i 0 := by
  unfold ofList
  rw [row_ofFun]
  split_ifs with hi
  · rfl
  · push_neg at hi
    by_cases hlt : i < L.length
    · have hsum_ge : ∀ (M : List ℕ), M.Pairwise (· ≥ ·) → ∀ k (hk : k < M.length),
          (k + 1) * M[k] ≤ M.sum := by
        intro M hM
        induction M with
        | nil => intro k hk; simp at hk
        | cons x xs ih =>
          rw [List.pairwise_cons] at hM
          intro k hk
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.getElem_cons_succ, List.sum_cons]
            have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
            have h1 := ih hM.2 k' hk'
            have h2 : xs[k'] ≤ x := hM.1 _ (List.getElem_mem hk')
            nlinarith
      have h1 := hsum_ge L hanti i hlt
      by_cases h0 : L[i] = 0
      · rw [List.getD_eq_getElem L 0 hlt, h0]
      · exfalso
        have hpos : 1 ≤ L[i] := Nat.pos_of_ne_zero h0
        have : n + 1 ≤ (i + 1) * L[i] := by nlinarith
        omega
    · rw [List.getD_eq_default _ _ (le_of_not_gt hlt)]

/-- Conjugate (transpose) partition. -/
def conj {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  ofFun (fun j => col p (j + 1))
    (fun _ _ h => col_anti p (Nat.add_le_add_right h 1))
    (by
      have h1 : ∑ j ∈ Finset.range n, col p (j + 1) = ∑ j ∈ Finset.Icc 1 n, col p j := by
        apply Finset.sum_nbij' (· + 1) (· - 1)
        · intro a ha; simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega
        · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
        · intro a _; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb; omega
        · intro _ _; rfl
      rw [h1, sum_col_eq_n])

lemma row_conj {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    row (conj p) j = col p (j + 1) := by
  unfold conj
  rw [row_ofFun]
  split_ifs with hj
  · rfl
  · rw [col_eq_zero_of_gt p (by omega)]

lemma col_conj {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : 1 ≤ i) :
    col (conj p) i = row p (i - 1) := by
  rw [col_eq_card_row (conj p) hi, row_eq_card_col]
  apply Finset.card_nbij' (· + 1) (· - 1)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, row_conj] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, row_conj] at hj ⊢
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1]
    exact ⟨by omega, by omega⟩
  · intro a _; dsimp only; omega
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
    dsimp only; omega

lemma conj_conj {n : ℕ} (p : Nat.Partition n) : conj (conj p) = p := by
  apply ext_of_row
  intro i
  rw [row_conj, col_conj p (by omega)]
  simp

lemma pref_conj_eq_sum_min {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    pref (conj p) k = ∑ i ∈ Finset.range n, min (row p i) k := by
  unfold pref
  have h1 : ∑ j ∈ Finset.range k, row (conj p) j =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range n, if j + 1 ≤ row p i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [row_conj, col_eq_card_row p (by omega), Finset.card_filter]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  have heq : (Finset.range k).filter (fun j => j + 1 ≤ row p i) = Finset.range (min (row p i) k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [heq, Finset.card_range]

lemma pref_conj_le_dual {n : ℕ} (p : Nat.Partition n) (k m : ℕ) :
    pref (conj p) k ≤ m * k + (n - pref p m) := by
  rw [pref_conj_eq_sum_min]
  by_cases hm : m ≤ n
  · have hsplit : ∑ i ∈ Finset.range n, min (row p i) k =
        (∑ i ∈ Finset.range m, min (row p i) k) + ∑ i ∈ Finset.Ico m n, min (row p i) k :=
      (Finset.sum_range_add_sum_Ico _ hm).symm
    have h1 : ∑ i ∈ Finset.range m, min (row p i) k ≤ m * k := by
      calc ∑ i ∈ Finset.range m, min (row p i) k
          ≤ ∑ _i ∈ Finset.range m, k := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = m * k := by simp
    have h2 : ∑ i ∈ Finset.Ico m n, min (row p i) k ≤ ∑ i ∈ Finset.Ico m n, row p i :=
      Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    have h3 : pref p m + ∑ i ∈ Finset.Ico m n, row p i = n := by
      unfold pref
      rw [Finset.sum_range_add_sum_Ico _ hm]
      exact pref_n_eq p
    omega
  · push_neg at hm
    have h1 : ∑ i ∈ Finset.range n, min (row p i) k ≤ n * k := by
      calc ∑ i ∈ Finset.range n, min (row p i) k
          ≤ ∑ _i ∈ Finset.range n, k := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = n * k := by simp
    have h2 : n * k ≤ m * k := Nat.mul_le_mul_right k (le_of_lt hm)
    omega

lemma pref_conj_eq_dual {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    pref (conj p) k = col p (k + 1) * k + (n - pref p (col p (k + 1))) := by
  rw [pref_conj_eq_sum_min]
  set m := col p (k + 1)
  have hm : m ≤ n := col_le_n p (k + 1)
  have hsplit : ∑ i ∈ Finset.range n, min (row p i) k =
      (∑ i ∈ Finset.range m, min (row p i) k) + ∑ i ∈ Finset.Ico m n, min (row p i) k :=
    (Finset.sum_range_add_sum_Ico _ hm).symm
  have h1 : ∑ i ∈ Finset.range m, min (row p i) k = m * k := by
    have : ∀ i ∈ Finset.range m, min (row p i) k = k := by
      intro i hi
      have hlt : i < col p (k + 1) := Finset.mem_range.mp hi
      have hge : k + 1 ≤ row p i := (le_row_iff_lt_col' p (by omega)).mpr hlt
      omega
    rw [Finset.sum_congr rfl this]; simp
  have h2 : ∑ i ∈ Finset.Ico m n, min (row p i) k = ∑ i ∈ Finset.Ico m n, row p i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hge : m ≤ i := (Finset.mem_Ico.mp hi).1
    have hle : row p i ≤ k := by
      by_contra hgt
      have hgt' : k + 1 ≤ row p i := by omega
      have hlt : i < col p (k + 1) := (le_row_iff_lt_col' p (by omega)).mp hgt'
      change m ≤ i at hge
      dsimp only [m] at hge
      omega
    omega
  have h3 : pref p m + ∑ i ∈ Finset.Ico m n, row p i = n := by
    unfold pref
    rw [Finset.sum_range_add_sum_Ico _ hm]
    exact pref_n_eq p
  omega

lemma dom_conj_iff {n : ℕ} (p q : Nat.Partition n) :
    Dom (conj q) (conj p) ↔ Dom p q := by
  have fwd : ∀ a b : Nat.Partition n, Dom a b → Dom (conj b) (conj a) := by
    intro a b hab k
    rw [dom_iff_pref] at hab
    have h1 := pref_conj_le_dual b k (col a (k + 1))
    have h2 := pref_conj_eq_dual a k
    have h3 := hab (col a (k + 1))
    have h4 := pref_le_n a (col a (k + 1))
    have h5 := pref_le_n b (col a (k + 1))
    change pref (conj b) k ≤ pref (conj a) k
    omega
  exact ⟨fun h => by simpa [conj_conj] using fwd (conj q) (conj p) h, fwd p q⟩

/-- Dominance meet via pointwise minimum of prefix sums. -/
def meet {n : ℕ} (p q : Nat.Partition n) : Nat.Partition n :=
  ofFun (fun i => min (pref p (i + 1)) (pref q (i + 1)) - min (pref p i) (pref q i))
    (by
      intro i₁ i₂ hle
      have hstep : ∀ k,
          min (pref p (k + 2)) (pref q (k + 2)) - min (pref p (k + 1)) (pref q (k + 1)) ≤
          min (pref p (k + 1)) (pref q (k + 1)) - min (pref p k) (pref q k) := by
        intro k
        have hp1 := pref_mono p (Nat.le_succ k)
        have hp2 := pref_mono p (Nat.le_succ (k + 1))
        have hq1 := pref_mono q (Nat.le_succ k)
        have hq2 := pref_mono q (Nat.le_succ (k + 1))
        have hpc := pref_concave p k
        have hqc := pref_concave q k
        omega
      have hdiff : ∀ d k,
          min (pref p (k + d + 1)) (pref q (k + d + 1)) - min (pref p (k + d)) (pref q (k + d)) ≤
          min (pref p (k + 1)) (pref q (k + 1)) - min (pref p k) (pref q k) := by
        intro d
        induction d with
        | zero => intro k; simp
        | succ d ih =>
          intro k
          have h1 := hstep (k + d)
          have h2 := ih k
          have heq1 : k + (d + 1) = k + d + 1 := by omega
          have heq2 : k + d + 1 + 1 = k + d + 2 := by omega
          simp only [heq1, heq2]
          omega
      have h' := hdiff (i₂ - i₁) i₁
      have heq : i₁ + (i₂ - i₁) = i₂ := Nat.add_sub_of_le hle
      rwa [heq] at h')
    (by
      have htele : ∀ m,
          ∑ i ∈ Finset.range m, (min (pref p (i + 1)) (pref q (i + 1)) - min (pref p i) (pref q i)) =
          min (pref p m) (pref q m) := by
        intro m
        induction m with
        | zero => simp [pref_zero]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hp := pref_mono p (Nat.le_succ m)
          have hq := pref_mono q (Nat.le_succ m)
          have hle : min (pref p m) (pref q m) ≤ min (pref p (m + 1)) (pref q (m + 1)) :=
            le_min (le_trans (min_le_left _ _) hp) (le_trans (min_le_right _ _) hq)
          exact Nat.add_sub_of_le hle
      rw [htele, pref_n_eq, pref_n_eq, min_self])

lemma pref_meet {n : ℕ} (p q : Nat.Partition n) (k : ℕ) :
    pref (meet p q) k = min (pref p k) (pref q k) := by
  by_cases hk : k ≤ n
  · induction k with
    | zero => simp [pref_zero]
    | succ k ih =>
      rw [pref_succ, ih (by omega)]
      unfold meet
      rw [row_ofFun]
      have hlt : k < n := by omega
      simp only [hlt, ↓reduceIte]
      have hp := pref_mono p (Nat.le_succ k)
      have hq := pref_mono q (Nat.le_succ k)
      have hle : min (pref p k) (pref q k) ≤ min (pref p (k + 1)) (pref q (k + 1)) :=
        le_min (le_trans (min_le_left _ _) hp) (le_trans (min_le_right _ _) hq)
      exact Nat.add_sub_of_le hle
  · push_neg at hk
    rw [pref_eq_n_of_ge _ (le_of_lt hk), pref_eq_n_of_ge _ (le_of_lt hk),
        pref_eq_n_of_ge _ (le_of_lt hk), min_self]

lemma isMeet_meet {n : ℕ} (p q : Nat.Partition n) : IsMeet p q (meet p q) := by
  refine ⟨fun k => ?_, fun k => ?_, fun u hup huq k => ?_⟩
  · change pref (meet p q) k ≤ pref p k
    rw [pref_meet]; exact min_le_left _ _
  · change pref (meet p q) k ≤ pref q k
    rw [pref_meet]; exact min_le_right _ _
  · change pref u k ≤ pref (meet p q) k
    rw [pref_meet]; exact le_min (hup k) (huq k)

lemma isMeet_iff {n : ℕ} (p q m : Nat.Partition n) : IsMeet p q m ↔ m = meet p q := by
  constructor
  · intro hm
    exact dom_antisymm ((isMeet_meet p q).2.2 m hm.1 hm.2.1)
      (hm.2.2 (meet p q) (isMeet_meet p q).1 (isMeet_meet p q).2.1)
  · rintro rfl; exact isMeet_meet p q

def join {n : ℕ} (p q : Nat.Partition n) : Nat.Partition n :=
  conj (meet (conj p) (conj q))

lemma isJoin_join {n : ℕ} (p q : Nat.Partition n) : IsJoin p q (join p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← dom_conj_iff, join, conj_conj]
    exact (isMeet_meet (conj p) (conj q)).1
  · rw [← dom_conj_iff, join, conj_conj]
    exact (isMeet_meet (conj p) (conj q)).2.1
  · intro u hpu hqu
    rw [← dom_conj_iff, join, conj_conj]
    exact (isMeet_meet (conj p) (conj q)).2.2 (conj u)
      ((dom_conj_iff p u).mpr hpu) ((dom_conj_iff q u).mpr hqu)

lemma isJoin_iff {n : ℕ} (p q j : Nat.Partition n) : IsJoin p q j ↔ j = join p q := by
  constructor
  · intro hj
    exact dom_antisymm (hj.2.2 (join p q) (isJoin_join p q).1 (isJoin_join p q).2.1)
      ((isJoin_join p q).2.2 j hj.1 hj.2.1)
  · rintro rfl; exact isJoin_join p q

lemma meet_comm {n : ℕ} (p q : Nat.Partition n) : meet p q = meet q p := by
  apply ext_of_pref; intro k; rw [pref_meet, pref_meet, min_comm]

lemma join_comm {n : ℕ} (p q : Nat.Partition n) : join p q = join q p := by
  unfold join; rw [meet_comm]

lemma meet_eq_left {n : ℕ} {p q : Nat.Partition n} (h : Dom p q) : meet p q = p := by
  apply ext_of_pref; intro k; rw [pref_meet]; exact min_eq_left (h k)

lemma meet_eq_right {n : ℕ} {p q : Nat.Partition n} (h : Dom q p) : meet p q = q := by
  rw [meet_comm]; exact meet_eq_left h

lemma join_eq_left {n : ℕ} {p q : Nat.Partition n} (h : Dom q p) : join p q = p := by
  unfold join
  rw [meet_eq_left ((dom_conj_iff q p).mpr h), conj_conj]

lemma join_eq_right {n : ℕ} {p q : Nat.Partition n} (h : Dom p q) : join p q = q := by
  rw [join_comm]; exact join_eq_left h

lemma isCong_iff {n : ℕ} (θ : Setoid (Nat.Partition n)) :
    IsCong θ ↔ ∀ a b c, θ a b → θ (join a c) (join b c) ∧ θ (meet a c) (meet b c) := by
  constructor
  · intro h a b c hab
    have := h a b c (join a c) (join b c) hab
    have h1 := this.1 (isJoin_join a c) (isJoin_join b c)
    have h2 := (h a b c (meet a c) (meet b c) hab).2 (isMeet_meet a c) (isMeet_meet b c)
    exact ⟨h1, h2⟩
  · intro h a b c x y hab
    refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
    · rw [(isJoin_iff a c x).mp hx, (isJoin_iff b c y).mp hy]
      exact (h a b c hab).1
    · rw [(isMeet_iff a c x).mp hx, (isMeet_iff b c y).mp hy]
      exact (h a b c hab).2

lemma cong_meet_both {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a b c d : Nat.Partition n} (h1 : θ a b) (h2 : θ c d) :
    θ (meet a c) (meet b d) := by
  have h' := (isCong_iff θ).mp hθ
  have s1 := (h' a b c h1).2
  have s2 := (h' c d b h2).2
  rw [meet_comm c b, meet_comm d b] at s2
  exact θ.trans s1 s2

lemma cong_join_both {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a b c d : Nat.Partition n} (h1 : θ a b) (h2 : θ c d) :
    θ (join a c) (join b d) := by
  have h' := (isCong_iff θ).mp hθ
  have s1 := (h' a b c h1).1
  have s2 := (h' c d b h2).1
  rw [join_comm c b, join_comm d b] at s2
  exact θ.trans s1 s2

lemma cong_convex {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a x b : Nat.Partition n} (hax : Dom a x) (hxb : Dom x b) (hab : θ a b) :
    θ a x := by
  have h1 := ((isCong_iff θ).mp hθ a b x hab).2
  rw [meet_eq_left hax, meet_eq_right hxb] at h1
  exact h1

lemma cong_convex_pair {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a x y b : Nat.Partition n} (hax : Dom a x) (hxb : Dom x b)
    (hay : Dom a y) (hyb : Dom y b) (hab : θ a b) : θ x y :=
  θ.trans (θ.symm (cong_convex hθ hax hxb hab)) (cong_convex hθ hay hyb hab)

/-- Join of two congruences as `EqvGen` of their union. -/
def congSup {n : ℕ} (θ₁ θ₂ : Setoid (Nat.Partition n)) : Setoid (Nat.Partition n) where
  r a b := Relation.EqvGen (fun x y => θ₁ x y ∨ θ₂ x y) a b
  iseqv := Relation.EqvGen.is_equivalence _

lemma isCong_congSup {n : ℕ} {θ₁ θ₂ : Setoid (Nat.Partition n)}
    (h1 : IsCong θ₁) (h2 : IsCong θ₂) : IsCong (congSup θ₁ θ₂) := by
  rw [isCong_iff]
  intro a b c hab
  induction hab with
  | rel x y hxy =>
    cases hxy with
    | inl h =>
      exact ⟨Relation.EqvGen.rel _ _ (Or.inl ((isCong_iff θ₁).mp h1 x y c h).1),
             Relation.EqvGen.rel _ _ (Or.inl ((isCong_iff θ₁).mp h1 x y c h).2)⟩
    | inr h =>
      exact ⟨Relation.EqvGen.rel _ _ (Or.inr ((isCong_iff θ₂).mp h2 x y c h).1),
             Relation.EqvGen.rel _ _ (Or.inr ((isCong_iff θ₂).mp h2 x y c h).2)⟩
  | refl x => exact ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩
  | symm _ _ _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, Relation.EqvGen.symm _ _ ih.2⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    exact ⟨Relation.EqvGen.trans _ _ _ ih1.1 ih2.1, Relation.EqvGen.trans _ _ _ ih1.2 ih2.2⟩

/-- Custom chain predicate for `EqvGen` conversion. -/
def RelChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => R x y ∧ RelChain R (y :: xs)

lemma relChain_append {α : Type*} {R : α → α → Prop} {L1 L2 : List α} :
    RelChain R L1 → RelChain R L2 →
    (∀ x y, L1.getLast? = some x → L2.head? = some y → R x y) →
    RelChain R (L1 ++ L2) := by
  induction L1 with
  | nil => intro _ h2 _; exact h2
  | cons a as ih =>
    intro h1 h2 hlink
    cases as with
    | nil =>
      cases L2 with
      | nil => trivial
      | cons b bs =>
        exact ⟨hlink a b rfl rfl, h2⟩
    | cons a' as' =>
      refine ⟨h1.1, ih h1.2 h2 (fun x y hx hy => hlink x y ?_ hy)⟩
      simpa using hx

lemma relChain_reverse {α : Type*} {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    {L : List α} (h : RelChain R L) : RelChain R L.reverse := by
  induction L with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      rw [List.reverse_cons]
      apply relChain_append (ih h.2) (show RelChain R [a] from trivial)
      intro x y hx hy
      rw [List.getLast?_reverse] at hx
      simp only [List.head?_cons, Option.some.injEq] at hx hy
      subst hx; subst hy
      exact hsym a b h.1

/-- Funayama-Nakayama: distributivity of `Con(L_n)` in the form needed for `MeetIrr`. -/
lemma congSup_inf_eq_of_inf_le {n : ℕ} {θ α β : Setoid (Nat.Partition n)}
    (hθ : IsCong θ) (hα : IsCong α) (hβ : IsCong β)
    (hle : ∀ x y, α x y → β x y → θ x y) :
    congSup θ α ⊓ congSup θ β = θ := by
  have hChain : ∀ (γ₁ γ₂ : Setoid (Nat.Partition n)), IsCong γ₁ → IsCong γ₂ →
      ∀ a b, Dom a b → congSup γ₁ γ₂ a b →
      ∀ (R : Nat.Partition n → Nat.Partition n → Prop),
        (∀ x, R x x) →
        (∀ x y z, R x y → R y z → R x z) →
        (∀ u v, Dom a u → Dom u v → Dom v b → (γ₁ u v ∨ γ₂ u v) → R u v) →
        R a b := by
    intro γ₁ γ₂ hγ₁ hγ₂ a b hab hrel R hRrefl hRtrans hRstep
    have hList : ∀ x y, congSup γ₁ γ₂ x y →
        ∃ L : List (Nat.Partition n), L ≠ [] ∧ L.head? = some x ∧ L.getLast? = some y ∧
          RelChain (fun p q => γ₁ p q ∨ γ₂ p q) L := by
      intro x y hxy
      induction hxy with
      | rel u v huv =>
        exact ⟨[u, v], by simp, rfl, rfl, ⟨huv, trivial⟩⟩
      | refl u =>
        exact ⟨[u], by simp, rfl, rfl, trivial⟩
      | symm u v _ ih =>
        rcases ih with ⟨L, hne, hhd, htl, hch⟩
        refine ⟨L.reverse, by simp [hne], ?_, ?_, ?_⟩
        · rw [List.head?_reverse]; exact htl
        · rw [List.getLast?_reverse]; exact hhd
        · exact relChain_reverse (fun _ _ hpq => hpq.imp γ₁.symm γ₂.symm) hch
      | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with ⟨L1, hne1, hhd1, htl1, hch1⟩
        rcases ih2 with ⟨L2, hne2, hhd2, htl2, hch2⟩
        cases L2 with
        | nil => exact (hne2 rfl).elim
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hhd2
          subst hhd2
          refine ⟨L1 ++ ys, by simp [hne1], ?_, ?_, ?_⟩
          · rw [List.head?_append_of_ne_nil _ hne1]; exact hhd1
          · cases ys with
            | nil =>
              simp only [List.append_nil]
              simp only [List.getLast?_singleton, Option.some.injEq] at htl2
              rw [htl1, htl2]
            | cons z zs =>
              rw [List.getLast?_append_of_ne_nil _ (by simp)]
              simpa using htl2
          · cases ys with
            | nil => simpa using hch1
            | cons z zs =>
              apply relChain_append hch1 hch2.2
              intro p q hp hq
              rw [htl1, Option.some.injEq] at hp
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hp; subst hq
              exact hch2.1
    rcases hList a b hrel with ⟨L, hne, hhd, htl, hch⟩
    have hRec : ∀ (M : List (Nat.Partition n)) (cur : Nat.Partition n),
        Dom a cur → Dom cur b →
        M ≠ [] →
        (∀ x, M.head? = some x → Dom (meet (join x a) b) cur) →
        RelChain (fun p q => γ₁ p q ∨ γ₂ p q) M →
        M.getLast? = some b →
        R cur b := by
      intro M
      induction M with
      | nil => intro _ _ _ hne; exact (hne rfl).elim
      | cons x xs ih =>
        intro cur hac hcb _ hhead hchain hlast
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          have hxb : x = b := hlast
          subst hxb
          have h1 : meet (join x a) x = x := by
            rw [join_eq_left hab, meet_eq_left (dom_refl x)]
          have h2 : Dom x cur := by
            have := hhead x rfl
            rwa [h1] at this
          rw [dom_antisymm hcb h2]
          exact hRrefl x
        | cons y ys =>
          have hxy : γ₁ x y ∨ γ₂ x y := hchain.1
          set px := meet (join x a) b
          set py := meet (join y a) b
          set nxt := join cur py
          have hpx_le : Dom px cur := hhead x rfl
          have hpy_a : Dom a py :=
            (isMeet_meet _ _).2.2 a (isJoin_join y a).2.1 hab
          have hpy_b : Dom py b := (isMeet_meet _ _).2.1
          have hcur_nxt : Dom cur nxt := (isJoin_join cur py).1
          have hnxt_b : Dom nxt b := (isJoin_join cur py).2.2 b hcb hpy_b
          have hstep_rel : γ₁ cur nxt ∨ γ₂ cur nxt := by
            have hpx_py : γ₁ px py ∨ γ₂ px py := by
              cases hxy with
              | inl h =>
                have h1 := ((isCong_iff γ₁).mp hγ₁ x y a h).1
                exact Or.inl ((isCong_iff γ₁).mp hγ₁ _ _ b h1).2
              | inr h =>
                have h1 := ((isCong_iff γ₂).mp hγ₂ x y a h).1
                exact Or.inr ((isCong_iff γ₂).mp hγ₂ _ _ b h1).2
            have heq : join cur px = cur := join_eq_left hpx_le
            cases hpx_py with
            | inl h =>
              have h2 := ((isCong_iff γ₁).mp hγ₁ px py cur h).1
              rw [join_comm px cur, join_comm py cur, heq] at h2
              exact Or.inl h2
            | inr h =>
              have h2 := ((isCong_iff γ₂).mp hγ₂ px py cur h).1
              rw [join_comm px cur, join_comm py cur, heq] at h2
              exact Or.inr h2
          have hR1 : R cur nxt := hRstep cur nxt hac hcur_nxt hnxt_b hstep_rel
          have hR2 : R nxt b := ih nxt (dom_trans hac hcur_nxt) hnxt_b (by simp)
            (fun y' hy' => by
              simp only [List.head?_cons, Option.some.injEq] at hy'
              subst hy'
              exact (isJoin_join cur py).2.1)
            hchain.2
            (by simpa using hlast)
          exact hRtrans cur nxt b hR1 hR2
    exact hRec L a (dom_refl a) hab hne
      (fun x hx => by
        rw [hhd, Option.some.injEq] at hx
        subst hx
        rw [join_eq_left (dom_refl a), meet_eq_left hab]
        exact dom_refl a)
      hch htl
  ext x y
  constructor
  · rintro ⟨h1, h2⟩
    -- Pass to [a, b] = [meet x y, join x y]
    set a := meet x y
    set b := join x y
    have hax : Dom a x := (isMeet_meet x y).1
    have hay : Dom a y := (isMeet_meet x y).2.1
    have hxb : Dom x b := (isJoin_join x y).1
    have hyb : Dom y b := (isJoin_join x y).2.1
    have hab : Dom a b := dom_trans hax hxb
    have hα_ab : congSup θ α a b := by
      have hsup := isCong_congSup hθ hα
      have s1 := ((isCong_iff _).mp hsup x y x h1).2
      rw [meet_eq_left (dom_refl x), meet_comm y x] at s1
      have s2 := ((isCong_iff _).mp hsup x y y h1).1
      rw [join_eq_left (dom_refl y)] at s2
      exact (congSup θ α).trans ((congSup θ α).symm s1) ((congSup θ α).trans h1 ((congSup θ α).symm s2))
    have hβ_ab : congSup θ β a b := by
      have hsup := isCong_congSup hθ hβ
      have s1 := ((isCong_iff _).mp hsup x y x h2).2
      rw [meet_eq_left (dom_refl x), meet_comm y x] at s1
      have s2 := ((isCong_iff _).mp hsup x y y h2).1
      rw [join_eq_left (dom_refl y)] at s2
      exact (congSup θ β).trans ((congSup θ β).symm s1) ((congSup θ β).trans h2 ((congSup θ β).symm s2))
    have hθ_ab : θ a b := by
      apply hChain θ α hθ hα a b hab hα_ab (fun p q => θ p q) θ.refl (fun _ _ _ => θ.trans)
      intro u v hau huv hvb huv_rel
      cases huv_rel with
      | inl h => exact h
      | inr hα_uv =>
        have hβ_uv : congSup θ β u v :=
          cong_convex_pair (isCong_congSup hθ hβ) hau (dom_trans huv hvb) (dom_trans hau huv) hvb hβ_ab
        apply hChain θ β hθ hβ u v huv hβ_uv (fun p q => θ p q) θ.refl (fun _ _ _ => θ.trans)
        intro p q hup hpq hqv hpq_rel
        cases hpq_rel with
        | inl h => exact h
        | inr hβ_pq =>
          have hα_pq : α p q :=
            cong_convex_pair hα hup (dom_trans hpq hqv) (dom_trans hup hpq) hqv hα_uv
          exact hle p q hα_pq hβ_pq
    exact cong_convex_pair hθ hax hxb hay hyb hθ_ab
  · intro h
    exact ⟨Relation.EqvGen.rel _ _ (Or.inl h), Relation.EqvGen.rel _ _ (Or.inl h)⟩

lemma meetPrime_of_meetIrr {n : ℕ} {θ α β : Setoid (Nat.Partition n)}
    (hθ : IsCong θ) (hirr : MeetIrr θ) (hα : IsCong α) (hβ : IsCong β)
    (hle : ∀ x y, α x y → β x y → θ x y) :
    (∀ x y, α x y → θ x y) ∨ (∀ x y, β x y → θ x y) := by
  have heq := congSup_inf_eq_of_inf_le hθ hα hβ hle
  rcases hirr.2 (congSup θ α) (congSup θ β)
      (isCong_congSup hθ hα) (isCong_congSup hθ hβ) heq with h1 | h2
  · left
    intro x y hxy
    have : congSup θ α x y := Relation.EqvGen.rel _ _ (Or.inr hxy)
    rwa [h1] at this
  · right
    intro x y hxy
    have : congSup θ β x y := Relation.EqvGen.rel _ _ (Or.inr hxy)
    rwa [h2] at this

/-! ### Helper constructors for explicit partitions -/

lemma pref_ofList_eq_sum_take {n : ℕ} (L : List ℕ) (hanti : L.Pairwise (· ≥ ·))
    (hsum : L.sum = n) (m : ℕ) :
    pref (ofList L hanti hsum) m = (L.take m).sum := by
  unfold pref
  have hgen : ∀ (M : List ℕ) (k : ℕ), ∑ i ∈ Finset.range k, M.getD i 0 = (M.take k).sum := by
    intro M
    induction M with
    | nil => intro k; simp
    | cons x xs ih =>
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
        rw [ih k', add_comm]
  simp_rw [row_ofList]
  exact hgen L m

def mkPart {n : ℕ} (L : List ℕ) (k : ℕ)
    (hanti : L.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x)
    (hsum : L.sum + k = n) : Nat.Partition n :=
  ofList (L ++ List.replicate k 1)
    (by
      rw [List.pairwise_append]
      refine ⟨hanti, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at hb
      rw [hb.2]
      exact hpos a ha)
    (by simp [hsum])

lemma row_mkPart {n : ℕ} (L : List ℕ) (k : ℕ)
    (hanti : L.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum + k = n) (i : ℕ) :
    row (mkPart L k hanti hpos hsum) i =
      if i < L.length then L.getD i 0 else if i < L.length + k then 1 else 0 := by
  unfold mkPart
  rw [row_ofList]
  by_cases h1 : i < L.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h1,
        List.getD_eq_getElem _ _ h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < L.length + k
    · simp only [h2, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (le_of_not_gt h1), List.getElem_replicate]
    · simp only [h2, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp; omega)]

lemma pref_mkPart {n : ℕ} (L : List ℕ) (k : ℕ)
    (hanti : L.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum + k = n) (m : ℕ) :
    pref (mkPart L k hanti hpos hsum) m =
      if m ≤ L.length then (L.take m).sum else L.sum + min (m - L.length) k := by
  unfold mkPart
  rw [pref_ofList_eq_sum_take]
  by_cases hm : m ≤ L.length
  · simp only [hm, ↓reduceIte, List.take_append_of_le_length hm]
  · simp only [hm, ↓reduceIte, List.take_append, List.take_of_length_le (le_of_not_ge hm),
               List.sum_append, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]

/-! ### Section 2: `phiTop`, `phiBot`, `thetaN`, Disjointness, Exact Cardinality -/

def phiTop {n : ℕ} (p : Nat.Partition n) : ℕ × ℕ × (ℕ → ℕ) :=
  (min (pref p 1) (n - 5), min (pref p 2) (n - 3), fun k => pref p (k + 3))

def phiBot {n : ℕ} (p : Nat.Partition n) : ℕ × ℕ × (ℕ → ℕ) :=
  phiTop (conj p)

def PhiLe {n : ℕ} (p q : Nat.Partition n) : Prop :=
  min (pref p 1) (n - 5) ≤ min (pref q 1) (n - 5) ∧
  min (pref p 2) (n - 3) ≤ min (pref q 2) (n - 3) ∧
  ∀ k, 3 ≤ k → pref p k ≤ pref q k

lemma phiTop_eq_iff {n : ℕ} (p q : Nat.Partition n) :
    phiTop p = phiTop q ↔ PhiLe p q ∧ PhiLe q p := by
  unfold phiTop PhiLe
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have h3' : ∀ k, 3 ≤ k → pref p k = pref q k := fun k hk => by
      have := congr_fun h3 (k - 3)
      have heq : k - 3 + 3 = k := by omega
      rwa [heq] at this
    exact ⟨⟨le_of_eq h1, le_of_eq h2, fun k hk => le_of_eq (h3' k hk)⟩,
           ⟨le_of_eq h1.symm, le_of_eq h2.symm, fun k hk => le_of_eq (h3' k hk).symm⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    refine Prod.ext (le_antisymm a1 b1) (Prod.ext (le_antisymm a2 b2) ?_)
    funext k
    exact le_antisymm (a3 (k + 3) (by omega)) (b3 (k + 3) (by omega))

lemma pref_succ_ge_of_lt_n {n : ℕ} (p : Nat.Partition n) (k : ℕ) (hlt : pref p k < n) :
    pref p k + 1 ≤ pref p (k + 1) := by
  have hrow : 1 ≤ row p k := by
    by_contra h0
    have hr : row p k = 0 := by omega
    have hge : ∀ i ≥ k, row p i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hr ▸ row_anti p hi)
    by_cases hkn : k ≤ n
    · have hsum : pref p n = pref p k := by
        unfold pref
        rw [← Finset.sum_range_add_sum_Ico _ hkn]
        have hz : ∑ i ∈ Finset.Ico k n, row p i = 0 :=
          Finset.sum_eq_zero (fun i hi => hge i (Finset.mem_Ico.mp hi).1)
        omega
      rw [pref_n_eq] at hsum; omega
    · rw [pref_eq_n_of_ge p (le_of_not_ge hkn)] at hlt; omega
  rw [pref_succ]; omega

lemma pref_step1 {n : ℕ} (p : Nat.Partition n) : pref p 1 < n → pref p 1 + 1 ≤ pref p 2 :=
  pref_succ_ge_of_lt_n p 1

lemma pref_step2 {n : ℕ} (p : Nat.Partition n) : pref p 2 < n → pref p 2 + 1 ≤ pref p 3 :=
  pref_succ_ge_of_lt_n p 2

lemma pref_step3 {n : ℕ} (p : Nat.Partition n) : pref p 3 < n → pref p 3 + 1 ≤ pref p 4 :=
  pref_succ_ge_of_lt_n p 3

lemma pref_step4 {n : ℕ} (p : Nat.Partition n) : pref p 4 < n → pref p 4 + 1 ≤ pref p 5 :=
  pref_succ_ge_of_lt_n p 4

lemma pref_conc0 {n : ℕ} (p : Nat.Partition n) : pref p 2 ≤ 2 * pref p 1 := by
  have h := pref_concave p 0
  rw [pref_zero] at h
  change 0 + pref p 2 ≤ 2 * pref p 1 at h
  omega

lemma pref_conc1 {n : ℕ} (p : Nat.Partition n) : pref p 1 + pref p 3 ≤ 2 * pref p 2 := by
  simpa using pref_concave p 1

lemma pref_conc2 {n : ℕ} (p : Nat.Partition n) : pref p 2 + pref p 4 ≤ 2 * pref p 3 := by
  simpa using pref_concave p 2

lemma pref_ge_n_of_eq {n : ℕ} (p : Nat.Partition n) {m k : ℕ} (hm : pref p m = n) (hmk : m ≤ k) :
    pref p k = n := by
  have h1 := pref_le_n p k
  have h2 := pref_mono p hmk
  omega

lemma pref_basic_bounds {n : ℕ} (p : Nat.Partition n) :
    pref p 1 ≤ pref p 2 ∧ pref p 2 ≤ pref p 3 ∧ pref p 3 ≤ pref p 4 ∧ pref p 4 ≤ pref p 5 ∧
    pref p 5 ≤ n :=
  ⟨pref_mono p (by omega), pref_mono p (by omega), pref_mono p (by omega),
   pref_mono p (by omega), pref_le_n p 5⟩

lemma dom_ofList2 {n : ℕ} (p : Nat.Partition n) (x0 x1 : ℕ)
    (ha : [x0, x1].Pairwise (· ≥ ·)) (hs : ([x0, x1] : List ℕ).sum = n) :
    Dom p (ofList [x0, x1] ha hs) ↔ pref p 1 ≤ x0 := by
  constructor
  · intro hdom
    have d1 := hdom 1; change pref p 1 ≤ pref (ofList _ ha hs) 1 at d1
    rw [pref_ofList_eq_sum_take] at d1; simp at d1; omega
  · intro h1 k
    change pref p k ≤ pref (ofList _ ha hs) k; rw [pref_ofList_eq_sum_take]
    match k with
    | 0 => simp [pref_zero]
    | 1 => simp; omega
    | k + 2 =>
      rw [List.take_of_length_le (by simp), hs]; exact pref_le_n p (k + 2)

lemma dom_ofList3 {n : ℕ} (p : Nat.Partition n) (x0 x1 x2 : ℕ)
    (ha : [x0, x1, x2].Pairwise (· ≥ ·)) (hs : ([x0, x1, x2] : List ℕ).sum = n) :
    Dom p (ofList [x0, x1, x2] ha hs) ↔ pref p 1 ≤ x0 ∧ pref p 2 ≤ x0 + x1 := by
  constructor
  · intro hdom
    have d1 := hdom 1; have d2 := hdom 2
    change pref p 1 ≤ pref (ofList _ ha hs) 1 at d1
    change pref p 2 ≤ pref (ofList _ ha hs) 2 at d2
    rw [pref_ofList_eq_sum_take] at d1 d2; simp at d1 d2; omega
  · rintro ⟨h1, h2⟩ k
    change pref p k ≤ pref (ofList _ ha hs) k; rw [pref_ofList_eq_sum_take]
    match k with
    | 0 => simp [pref_zero]
    | 1 => simp; omega
    | 2 => simp; omega
    | k + 3 =>
      rw [List.take_of_length_le (by simp), hs]; exact pref_le_n p (k + 3)

lemma dom_ofList4 {n : ℕ} (p : Nat.Partition n) (x0 x1 x2 x3 : ℕ)
    (ha : [x0, x1, x2, x3].Pairwise (· ≥ ·)) (hs : ([x0, x1, x2, x3] : List ℕ).sum = n) :
    Dom p (ofList [x0, x1, x2, x3] ha hs) ↔
      pref p 1 ≤ x0 ∧ pref p 2 ≤ x0 + x1 ∧ pref p 3 ≤ x0 + x1 + x2 := by
  constructor
  · intro hdom
    have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
    change pref p 1 ≤ pref (ofList _ ha hs) 1 at d1
    change pref p 2 ≤ pref (ofList _ ha hs) 2 at d2
    change pref p 3 ≤ pref (ofList _ ha hs) 3 at d3
    rw [pref_ofList_eq_sum_take] at d1 d2 d3; simp at d1 d2 d3; omega
  · rintro ⟨h1, h2, h3⟩ k
    change pref p k ≤ pref (ofList _ ha hs) k; rw [pref_ofList_eq_sum_take]
    match k with
    | 0 => simp [pref_zero]
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | k + 4 =>
      rw [List.take_of_length_le (by simp), hs]; exact pref_le_n p (k + 4)

lemma dom_ofList5 {n : ℕ} (p : Nat.Partition n) (x0 x1 x2 x3 x4 : ℕ)
    (ha : [x0, x1, x2, x3, x4].Pairwise (· ≥ ·)) (hs : ([x0, x1, x2, x3, x4] : List ℕ).sum = n) :
    Dom p (ofList [x0, x1, x2, x3, x4] ha hs) ↔
      pref p 1 ≤ x0 ∧ pref p 2 ≤ x0 + x1 ∧ pref p 3 ≤ x0 + x1 + x2 ∧
      pref p 4 ≤ x0 + x1 + x2 + x3 := by
  constructor
  · intro hdom
    have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3; have d4 := hdom 4
    change pref p 1 ≤ pref (ofList _ ha hs) 1 at d1
    change pref p 2 ≤ pref (ofList _ ha hs) 2 at d2
    change pref p 3 ≤ pref (ofList _ ha hs) 3 at d3
    change pref p 4 ≤ pref (ofList _ ha hs) 4 at d4
    rw [pref_ofList_eq_sum_take] at d1 d2 d3 d4; simp at d1 d2 d3 d4; omega
  · rintro ⟨h1, h2, h3, h4⟩ k
    change pref p k ≤ pref (ofList _ ha hs) k; rw [pref_ofList_eq_sum_take]
    match k with
    | 0 => simp [pref_zero]
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | 4 => simp; omega
    | k + 5 =>
      rw [List.take_of_length_le (by simp), hs]; exact pref_le_n p (k + 5)

lemma exists_U_top {n : ℕ} (hn : 13 ≤ n) (q : Nat.Partition n) :
    ∃ U : Nat.Partition n, ∀ p, PhiLe p q ↔ Dom p U := by
  have hqb := pref_basic_bounds q
  by_cases h2 : pref q 2 < n - 3
  · refine ⟨q, fun p => ?_⟩
    have hpb := pref_basic_bounds p
    constructor
    · rintro ⟨h1, h2p, h3p⟩ k
      have hs1p := pref_step1 p; have hs1q := pref_step1 q
      match k with
      | 0 => simp [pref_zero]
      | 1 => change pref p 1 ≤ pref q 1; omega
      | 2 => change pref p 2 ≤ pref q 2; omega
      | k + 3 => exact h3p (k + 3) (by omega)
    · intro hdom
      exact ⟨min_le_min_right _ (hdom 1), min_le_min_right _ (hdom 2), fun k _ => hdom k⟩
  · have hq2_ge : n - 3 ≤ pref q 2 := by omega
    have hs2q := pref_step2 q
    have hs3q := pref_step3 q
    have hs4q := pref_step4 q
    have hc2q := pref_conc2 q
    by_cases hq1 : n - 5 ≤ pref q 1
    · by_cases hq3_n : pref q 3 = n
      · refine ⟨ofList [n] (by simp) (by simp), fun p => ?_⟩
        constructor
        · intro _ k
          change pref p k ≤ pref (ofList [n] _ _) k
          rw [pref_ofList_eq_sum_take]
          cases k with
          | zero => simp [pref_zero]
          | succ k' => simp; exact pref_le_n p (k' + 1)
        · intro _
          refine ⟨by omega, by omega, fun k hk => ?_⟩
          rw [pref_ge_n_of_eq q hq3_n hk]; exact pref_le_n p k
      · by_cases hq3_1 : pref q 3 = n - 1
        · have hq4 : pref q 4 = n := by omega
          let U : Nat.Partition n := ofList [n - 3, 1, 1, 1] (by simp; omega) (by simp; omega)
          refine ⟨U, fun p => ?_⟩
          rw [dom_ofList4]
          have hpb := pref_basic_bounds p
          have hs1p := pref_step1 p; have hs2p := pref_step2 p
          constructor
          · rintro ⟨_, _, h3p⟩
            have := h3p 3 (by omega)
            omega
          · rintro ⟨hp1, hp2, hp3⟩
            refine ⟨by omega, by omega, fun k hk => ?_⟩
            by_cases hk3 : k = 3
            · subst hk3; omega
            · rw [pref_ge_n_of_eq q hq4 (by omega)]; exact pref_le_n p k
        · have hq3_2 : pref q 3 = n - 2 := by omega
          have hq4 : pref q 4 = n - 1 := by omega
          have hq5 : pref q 5 = n := by omega
          let U : Nat.Partition n := ofList [n - 4, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
          refine ⟨U, fun p => ?_⟩
          rw [dom_ofList5]
          have hpb := pref_basic_bounds p
          have hs1p := pref_step1 p; have hs2p := pref_step2 p
          constructor
          · rintro ⟨_, _, h3p⟩
            have := h3p 3 (by omega); have := h3p 4 (by omega)
            omega
          · rintro ⟨hp1, hp2, hp3, hp4⟩
            refine ⟨by omega, by omega, fun k hk => ?_⟩
            by_cases hk3 : k = 3
            · subst hk3; omega
            · by_cases hk4 : k = 4
              · subst hk4; omega
              · rw [pref_ge_n_of_eq q hq5 (by omega)]; exact pref_le_n p k
    · set a := pref q 1
      have ha_lt : a < n - 5 := by omega
      have h2a : n - 3 ≤ 2 * a := by have := pref_conc0 q; omega
      by_cases hq3_n : pref q 3 = n
      · by_cases ha_half : n ≤ 2 * a
        · let U : Nat.Partition n := ofList [a, n - a] (by simp; omega) (by simp; omega)
          refine ⟨U, fun p => ?_⟩
          rw [dom_ofList2]
          constructor
          · rintro ⟨hp1, _, _⟩; omega
          · intro hp1
            refine ⟨by omega, by omega, fun k hk => ?_⟩
            rw [pref_ge_n_of_eq q hq3_n hk]; exact pref_le_n p k
        · let U : Nat.Partition n := ofList [a, a, n - 2 * a] (by simp; omega) (by simp; omega)
          refine ⟨U, fun p => ?_⟩
          rw [dom_ofList3]
          have hc0p := pref_conc0 p
          constructor
          · rintro ⟨hp1, _, _⟩; omega
          · rintro ⟨hp1, _⟩
            refine ⟨by omega, by omega, fun k hk => ?_⟩
            rw [pref_ge_n_of_eq q hq3_n hk]; exact pref_le_n p k
      · by_cases hq3_1 : pref q 3 = n - 1
        · have hq4 : pref q 4 = n := by omega
          by_cases ha_ge : n - 2 ≤ 2 * a
          · let U : Nat.Partition n := ofList [a, n - 2 - a, 1, 1] (by simp; omega) (by simp; omega)
            refine ⟨U, fun p => ?_⟩
            rw [dom_ofList4]
            have hpb := pref_basic_bounds p; have hs2p := pref_step2 p
            constructor
            · rintro ⟨hp1, _, h3p⟩
              have := h3p 3 (by omega); omega
            · rintro ⟨hp1, _, hp3⟩
              refine ⟨by omega, by omega, fun k hk => ?_⟩
              by_cases hk3 : k = 3
              · subst hk3; omega
              · rw [pref_ge_n_of_eq q hq4 (by omega)]; exact pref_le_n p k
          · refine ⟨q, fun p => ?_⟩
            have hc0p := pref_conc0 p
            constructor
            · rintro ⟨hp1, _, h3p⟩ k
              match k with
              | 0 => simp [pref_zero]
              | 1 => change pref p 1 ≤ pref q 1; omega
              | 2 => change pref p 2 ≤ pref q 2; omega
              | k + 3 => exact h3p (k + 3) (by omega)
            · intro hdom
              exact ⟨min_le_min_right _ (hdom 1), min_le_min_right _ (hdom 2), fun k _ => hdom k⟩
        · have hq3_2 : pref q 3 = n - 2 := by omega
          refine ⟨q, fun p => ?_⟩
          have hpb := pref_basic_bounds p; have hs2p := pref_step2 p
          constructor
          · rintro ⟨hp1, _, h3p⟩ k
            have := h3p 3 (by omega)
            match k with
            | 0 => simp [pref_zero]
            | 1 => change pref p 1 ≤ pref q 1; omega
            | 2 => change pref p 2 ≤ pref q 2; omega
            | k + 3 => exact h3p (k + 3) (by omega)
          · intro hdom
            exact ⟨min_le_min_right _ (hdom 1), min_le_min_right _ (hdom 2), fun k _ => hdom k⟩

lemma isCong_ker_phiTop {n : ℕ} (hn : 13 ≤ n) : IsCong (Setoid.ker (@phiTop n)) := by
  rw [isCong_iff]
  intro a b c hab
  change phiTop a = phiTop b at hab
  constructor
  · change phiTop (join a c) = phiTop (join b c)
    rw [phiTop_eq_iff]
    have hiff : ∀ q, PhiLe (join a c) q ↔ PhiLe (join b c) q := fun q => by
      rcases exists_U_top hn q with ⟨U, hU⟩
      rw [hU, hU]
      have hja : Dom (join a c) U ↔ Dom a U ∧ Dom c U :=
        ⟨fun h => ⟨dom_trans (isJoin_join a c).1 h, dom_trans (isJoin_join a c).2.1 h⟩,
         fun h => (isJoin_join a c).2.2 U h.1 h.2⟩
      have hjb : Dom (join b c) U ↔ Dom b U ∧ Dom c U :=
        ⟨fun h => ⟨dom_trans (isJoin_join b c).1 h, dom_trans (isJoin_join b c).2.1 h⟩,
         fun h => (isJoin_join b c).2.2 U h.1 h.2⟩
      rw [hja, hjb, ← hU a, ← hU b]
      have hab_iff : PhiLe a q ↔ PhiLe b q := by
        rw [phiTop_eq_iff] at hab
        constructor
        · rintro ⟨x1, x2, x3⟩
          exact ⟨le_trans hab.2.1 x1, le_trans hab.2.2.1 x2, fun k hk => le_trans (hab.2.2.2 k hk) (x3 k hk)⟩
        · rintro ⟨x1, x2, x3⟩
          exact ⟨le_trans hab.1.1 x1, le_trans hab.1.2.1 x2, fun k hk => le_trans (hab.1.2.2 k hk) (x3 k hk)⟩
      rw [hab_iff]
    have hrefl : ∀ x : Nat.Partition n, PhiLe x x := fun _ => ⟨le_rfl, le_rfl, fun _ _ => le_rfl⟩
    exact ⟨(hiff (join b c)).mpr (hrefl _), (hiff (join a c)).mp (hrefl _)⟩
  · change phiTop (meet a c) = phiTop (meet b c)
    unfold phiTop at hab ⊢
    simp only [Prod.mk.injEq, pref_meet] at hab ⊢
    refine ⟨by omega, by omega, funext (fun k => by rw [congr_fun hab.2.2 k])⟩

def dualSetoid {n : ℕ} (θ : Setoid (Nat.Partition n)) : Setoid (Nat.Partition n) where
  r a b := θ (conj a) (conj b)
  iseqv := ⟨fun _ => θ.refl _, fun h => θ.symm h, fun h1 h2 => θ.trans h1 h2⟩

lemma isCong_dual {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ) :
    IsCong (dualSetoid θ) := by
  rw [isCong_iff] at hθ ⊢
  intro a b c hab
  change θ (conj a) (conj b) at hab
  have h1 := hθ (conj a) (conj b) (conj c) hab
  constructor
  · change θ (conj (join a c)) (conj (join b c))
    unfold join
    rw [conj_conj, conj_conj]
    exact h1.2
  · change θ (conj (meet a c)) (conj (meet b c))
    have hm : ∀ x y : Nat.Partition n, conj (meet x y) = join (conj x) (conj y) := fun x y => by
      unfold join; rw [conj_conj, conj_conj]
    rw [hm a c, hm b c]
    exact h1.1

lemma isCong_ker_phiBot {n : ℕ} (hn : 13 ≤ n) : IsCong (Setoid.ker (@phiBot n)) := by
  have heq : Setoid.ker (@phiBot n) = dualSetoid (Setoid.ker (@phiTop n)) := by
    ext a b; rfl
  rw [heq]
  exact isCong_dual (isCong_ker_phiTop hn)

lemma pref_conj_two_le_eight_of_pref_two_ge {n : ℕ} (p : Nat.Partition n)
    (h2 : n - 3 ≤ pref p 2) : pref (conj p) 2 ≤ 8 := by
  have hcol1 : col p 1 ≤ 5 := by
    by_contra hgt
    have hr : ∀ i < 6, 1 ≤ row p i := fun i hi => (le_row_iff_lt_col' p (by omega)).mpr (by omega)
    have h6_sum : pref p 6 = pref p 2 + (row p 2 + row p 3 + row p 4 + row p 5) := by
      rw [pref_succ p 5, pref_succ p 4, pref_succ p 3, pref_succ p 2]; omega
    have := hr 2 (by omega); have := hr 3 (by omega)
    have := hr 4 (by omega); have := hr 5 (by omega)
    have := pref_le_n p 6
    omega
  have hcol2 : col p 2 ≤ 3 := by
    by_contra hgt
    have hr2 : 2 ≤ row p 2 := (le_row_iff_lt_col' p (by omega)).mpr (by omega)
    have hr3 : 2 ≤ row p 3 := (le_row_iff_lt_col' p (by omega)).mpr (by omega)
    have h4_sum : pref p 4 = pref p 2 + row p 2 + row p 3 := by
      rw [pref_succ p 3, pref_succ p 2]
    have := pref_le_n p 4
    omega
  rw [pref_succ (conj p) 1, pref_succ (conj p) 0, pref_zero, row_conj, row_conj]
  simp only [Nat.zero_add, Nat.reduceAdd]
  omega

lemma eq_of_phiTop_eq_of_pref_two_lt {n : ℕ} (hn : 13 ≤ n) {a b : Nat.Partition n}
    (hab : phiTop a = phiTop b) (ha : pref a 2 < n - 3) : a = b := by
  rw [phiTop_eq_iff] at hab
  have hab1 := hab.1.1; have hba1 := hab.2.1
  have hab2 := hab.1.2.1; have hba2 := hab.2.2.1
  have ha_b := pref_basic_bounds a; have hb_b := pref_basic_bounds b
  have hs1a := pref_step1 a; have hs1b := pref_step1 b
  apply ext_of_pref
  intro k
  match k with
  | 0 => simp [pref_zero]
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    exact le_antisymm (hab.1.2.2 (k + 3) (by omega)) (hab.2.2.2 (k + 3) (by omega))

lemma disjoint_phiTop_phiBot {n : ℕ} (hn : 13 ≤ n) {a b c : Nat.Partition n}
    (hab : phiTop a = phiTop b) (hbc : phiBot b = phiBot c) :
    a = b ∨ b = c := by
  by_cases h2 : pref b 2 < n - 3
  · left
    exact (eq_of_phiTop_eq_of_pref_two_lt hn hab.symm h2).symm
  · right
    have hcb : pref (conj b) 2 < n - 3 := by
      have := pref_conj_two_le_eight_of_pref_two_ge b (by omega)
      omega
    have hconj : conj b = conj c := eq_of_phiTop_eq_of_pref_two_lt hn hbc hcb
    have := congr_arg conj hconj
    simpa [conj_conj] using this

/-- The optimal meet-irreducible congruence `θ_n = ker(phiTop) ∨ ker(phiBot)`. -/
def thetaN {n : ℕ} (hn : 13 ≤ n) : Setoid (Nat.Partition n) where
  r a b := phiTop a = phiTop b ∨ phiBot a = phiBot b
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.imp Eq.symm Eq.symm,
     fun h1 h2 => by
       rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
       · exact Or.inl (h1.trans h2)
       · rcases disjoint_phiTop_phiBot hn h1 h2 with rfl | rfl
         · exact Or.inr h2
         · exact Or.inl h1
       · rcases disjoint_phiTop_phiBot hn h2.symm h1.symm with hzy | hyx
         · exact Or.inr (hzy ▸ h1)
         · exact Or.inl (hyx ▸ h2)
       · exact Or.inr (h1.trans h2)⟩

lemma isCong_thetaN {n : ℕ} (hn : 13 ≤ n) : IsCong (thetaN hn) := by
  rw [isCong_iff]
  intro a b c hab
  cases hab with
  | inl h =>
    have h' := (isCong_iff _).mp (isCong_ker_phiTop hn) a b c h
    exact ⟨Or.inl h'.1, Or.inl h'.2⟩
  | inr h =>
    have h' := (isCong_iff _).mp (isCong_ker_phiBot hn) a b c h
    exact ⟨Or.inr h'.1, Or.inr h'.2⟩

/-! ### Section 3: Eight Small Congruences `h₁..h₈` and Upper Bound -/

lemma isCong_ker_of_threshold_U {n : ℕ} (m c : ℕ) (U : Nat.Partition n)
    (hU : ∀ p, pref p m < c ↔ Dom p U) :
    IsCong (Setoid.ker (fun p : Nat.Partition n => decide (c ≤ pref p m))) := by
  rw [isCong_iff]
  intro a b d hab
  change decide (c ≤ pref a m) = decide (c ≤ pref b m) at hab
  have hiff : c ≤ pref a m ↔ c ≤ pref b m := by
    simpa [decide_eq_decide] using hab
  constructor
  · change decide (c ≤ pref (join a d) m) = decide (c ≤ pref (join b d) m)
    rw [decide_eq_decide]
    have hnot : pref (join a d) m < c ↔ pref (join b d) m < c := by
      rw [hU, hU]
      have hja : Dom (join a d) U ↔ Dom a U ∧ Dom d U :=
        ⟨fun h => ⟨dom_trans (isJoin_join a d).1 h, dom_trans (isJoin_join a d).2.1 h⟩,
         fun h => (isJoin_join a d).2.2 U h.1 h.2⟩
      have hjb : Dom (join b d) U ↔ Dom b U ∧ Dom d U :=
        ⟨fun h => ⟨dom_trans (isJoin_join b d).1 h, dom_trans (isJoin_join b d).2.1 h⟩,
         fun h => (isJoin_join b d).2.2 U h.1 h.2⟩
      rw [hja, hjb, ← hU a, ← hU b]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by by_contra hc; exact absurd (hiff.mpr (by omega)) (by omega), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by by_contra hc; exact absurd (hiff.mp (by omega)) (by omega), h2⟩
    constructor
    · intro h; by_contra hc; exact absurd (hnot.mpr (by omega)) (by omega)
    · intro h; by_contra hc; exact absurd (hnot.mp (by omega)) (by omega)
  · change decide (c ≤ pref (meet a d) m) = decide (c ≤ pref (meet b d) m)
    rw [decide_eq_decide, pref_meet, pref_meet]
    simp only [le_min_iff]
    rw [hiff]

lemma isCong_pref_one_ge {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    IsCong (Setoid.ker (fun p : Nat.Partition n => decide (n - k + 1 ≤ pref p 1))) := by
  let U : Nat.Partition n := ofList [n - k, k] (by simp; omega) (by simp; omega)
  apply isCong_ker_of_threshold_U 1 (n - k + 1) U
  intro p
  rw [dom_ofList2]
  omega

lemma isCong_pref_two_ge_n {n : ℕ} (hn : 13 ≤ n) :
    IsCong (Setoid.ker (fun p : Nat.Partition n => decide (n ≤ pref p 2))) := by
  let U : Nat.Partition n := ofList [n - 2, 1, 1] (by simp; omega) (by simp; omega)
  apply isCong_ker_of_threshold_U 2 n U
  intro p
  rw [dom_ofList3]
  have hpb := pref_basic_bounds p; have hs1 := pref_step1 p
  omega

/-- Helper `h7` (5 classes, codomain `Fin 5`). -/
def h7 {n : ℕ} (p : Nat.Partition n) : Fin 5 :=
  if n - 3 ≤ pref p 1 then
    if n - 1 ≤ pref p 2 then 4 else 3
  else
    if n - 1 ≤ pref p 2 then 2
    else if n ≤ pref p 3 then 1
    else 0

lemma isCong_h7 {n : ℕ} (hn : 13 ≤ n) : IsCong (Setoid.ker (@h7 n)) := by
  let mkey (p : Nat.Partition n) : Bool × Bool × Bool :=
    (decide (n - 3 ≤ pref p 1), decide (n - 1 ≤ pref p 2), decide (n ≤ pref p 3))
  have hmkey_eq : ∀ a b : Nat.Partition n, h7 a = h7 b ↔ mkey a = mkey b := by
    -- Show mkey p is a function of h7 p and vice versa (linear time!)
    have hf : ∀ p : Nat.Partition n, mkey p =
        match h7 p with
        | 0 => (false, false, false)
        | 1 => (false, false, true)
        | 2 => (false, true, true)
        | 3 => (true, false, false)
        | 4 => (true, true, true) := by
      intro p
      have hpb := pref_basic_bounds p
      have hs1 := pref_step1 p; have hs2 := pref_step2 p; have hc1 := pref_conc1 p
      unfold h7 mkey
      split_ifs <;> simp <;> omega
    intro a b
    constructor
    · intro h; rw [hf a, hf b, h]
    · intro h
      rw [hf a, hf b] at h
      generalize h7 a = ca at h ⊢
      generalize h7 b = cb at h ⊢
      fin_cases ca <;> fin_cases cb <;> simp_all
  let U0 : Nat.Partition n := ofList [n - 4, 2, 1, 1] (by simp; omega) (by simp; omega)
  let U1 : Nat.Partition n := ofList [n - 4, 2, 2]    (by simp; omega) (by simp; omega)
  let U2 : Nat.Partition n := ofList [n - 4, 4]       (by simp; omega) (by simp; omega)
  let U3 : Nat.Partition n := ofList [n - 3, 1, 1, 1] (by simp; omega) (by simp; omega)
  have hU_eq : ∀ a b : Nat.Partition n, h7 a = h7 b ↔
      (Dom a U0 ↔ Dom b U0) ∧ (Dom a U1 ↔ Dom b U1) ∧
      (Dom a U2 ↔ Dom b U2) ∧ (Dom a U3 ↔ Dom b U3) := by
    let ukey (p : Nat.Partition n) : Bool × Bool × Bool × Bool :=
      (decide (pref p 1 ≤ n - 4 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1),
       decide (pref p 1 ≤ n - 4 ∧ pref p 2 ≤ n - 2),
       decide (pref p 1 ≤ n - 4),
       decide (pref p 1 ≤ n - 3 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1))
    have huf : ∀ p : Nat.Partition n, ukey p =
        match h7 p with
        | 0 => (true, true, true, true)
        | 1 => (false, true, true, false)
        | 2 => (false, false, true, false)
        | 3 => (false, false, false, true)
        | 4 => (false, false, false, false) := by
      intro p
      have hpb := pref_basic_bounds p
      have hs1 := pref_step1 p; have hs2 := pref_step2 p; have hc1 := pref_conc1 p
      unfold h7 ukey
      split_ifs <;> simp <;> omega
    have hdom_iff : ∀ a b : Nat.Partition n, ukey a = ukey b ↔
        (Dom a U0 ↔ Dom b U0) ∧ (Dom a U1 ↔ Dom b U1) ∧
        (Dom a U2 ↔ Dom b U2) ∧ (Dom a U3 ↔ Dom b U3) := by
      intro a b
      have d0 : ∀ p, Dom p U0 ↔ pref p 1 ≤ n - 4 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1 := fun p => by
        rw [dom_ofList4]; omega
      have d1 : ∀ p, Dom p U1 ↔ pref p 1 ≤ n - 4 ∧ pref p 2 ≤ n - 2 := fun p => by
        rw [dom_ofList3]; omega
      have d2 : ∀ p, Dom p U2 ↔ pref p 1 ≤ n - 4 := fun p => by
        rw [dom_ofList2]
      have d3 : ∀ p, Dom p U3 ↔ pref p 1 ≤ n - 3 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1 := fun p => by
        rw [dom_ofList4]; omega
      rw [d0, d0, d1, d1, d2, d2, d3, d3]
      unfold ukey
      simp only [Prod.mk.injEq, decide_eq_decide]
    intro a b
    rw [← hdom_iff]
    constructor
    · intro h; rw [huf a, huf b, h]
    · intro h
      rw [huf a, huf b] at h
      generalize h7 a = ca at h ⊢
      generalize h7 b = cb at h ⊢
      fin_cases ca <;> fin_cases cb <;> simp_all
  rw [isCong_iff]
  intro a b c hab
  change h7 a = h7 b at hab
  constructor
  · change h7 (join a c) = h7 (join b c)
    rw [hU_eq] at hab ⊢
    have hj : ∀ U : Nat.Partition n,
        (Dom (join a c) U ↔ Dom a U ∧ Dom c U) ∧ (Dom (join b c) U ↔ Dom b U ∧ Dom c U) :=
      fun U => ⟨⟨fun h => ⟨dom_trans (isJoin_join a c).1 h, dom_trans (isJoin_join a c).2.1 h⟩,
                 fun h => (isJoin_join a c).2.2 U h.1 h.2⟩,
                ⟨fun h => ⟨dom_trans (isJoin_join b c).1 h, dom_trans (isJoin_join b c).2.1 h⟩,
                 fun h => (isJoin_join b c).2.2 U h.1 h.2⟩⟩
    exact ⟨by rw [(hj U0).1, (hj U0).2, hab.1],
           by rw [(hj U1).1, (hj U1).2, hab.2.1],
           by rw [(hj U2).1, (hj U2).2, hab.2.2.1],
           by rw [(hj U3).1, (hj U3).2, hab.2.2.2]⟩
  · change h7 (meet a c) = h7 (meet b c)
    rw [hmkey_eq] at hab ⊢
    unfold mkey at hab ⊢
    simp only [Prod.mk.injEq, decide_eq_decide, pref_meet, le_min_iff] at hab ⊢
    exact ⟨by rw [hab.1], by rw [hab.2.1], by rw [hab.2.2]⟩

/-- Helper `h8` (12 classes, codomain `Fin 12`). -/
def h8 {n : ℕ} (p : Nat.Partition n) : Fin 12 :=
  if n - 4 ≤ pref p 1 then
    if n ≤ pref p 3 then 11
    else if n - 1 ≤ pref p 3 then 10
    else 9
  else if n - 5 ≤ pref p 1 then
    if n ≤ pref p 3 then 8
    else if n - 1 ≤ pref p 3 then
      if n - 2 ≤ pref p 2 then 7 else 6
    else 5
  else
    if n - 2 ≤ pref p 2 then
      if n ≤ pref p 3 then 4 else 3
    else if n ≤ pref p 3 then 2
    else if n ≤ pref p 4 then 1
    else 0

lemma h8_spec {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) :
    match h8 p with
    | 0  => pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 2 ∧ pref p 4 ≤ n - 1
    | 1  => pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 1 ∧ pref p 4 = n
    | 2  => pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 = n ∧ pref p 4 = n
    | 3  => pref p 1 ≤ n - 6 ∧ pref p 2 = n - 2 ∧ pref p 3 = n - 1 ∧ pref p 4 = n
    | 4  => pref p 1 ≤ n - 6 ∧ n - 2 ≤ pref p 2 ∧ pref p 3 = n ∧ pref p 4 = n
    | 5  => pref p 1 = n - 5 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 2 ∧ pref p 4 ≤ n - 1
    | 6  => pref p 1 = n - 5 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 = n - 1 ∧ pref p 4 = n
    | 7  => pref p 1 = n - 5 ∧ pref p 2 = n - 2 ∧ pref p 3 = n - 1 ∧ pref p 4 = n
    | 8  => pref p 1 = n - 5 ∧ n - 2 ≤ pref p 2 ∧ pref p 3 = n ∧ pref p 4 = n
    | 9  => pref p 1 = n - 4 ∧ pref p 2 = n - 3 ∧ pref p 3 = n - 2 ∧ pref p 4 = n - 1
    | 10 => (pref p 1 = n - 4 ∨ pref p 1 = n - 3) ∧ pref p 2 = n - 2 ∧ pref p 3 = n - 1 ∧ pref p 4 = n
    | 11 => n - 4 ≤ pref p 1 ∧ n - 2 ≤ pref p 2 ∧ pref p 3 = n ∧ pref p 4 = n := by
  have hpb := pref_basic_bounds p
  have hs1 := pref_step1 p; have hs2 := pref_step2 p; have hs3 := pref_step3 p
  have hc1 := pref_conc1 p; have hc2 := pref_conc2 p
  unfold h8
  split_ifs <;> dsimp only <;> omega

def h8_ukey {n : ℕ} (p : Nat.Partition n) (i : Fin 11) : Bool :=
  match i with
  | 0  => decide (pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 2 ∧ pref p 4 ≤ n - 1)
  | 1  => decide (pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 1)
  | 2  => decide (pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 3)
  | 3  => decide (pref p 1 ≤ n - 6 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1)
  | 4  => decide (pref p 1 ≤ n - 6)
  | 5  => decide (pref p 1 ≤ n - 5 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 2 ∧ pref p 4 ≤ n - 1)
  | 6  => decide (pref p 1 ≤ n - 5 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 1)
  | 7  => decide (pref p 1 ≤ n - 5 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1)
  | 8  => decide (pref p 1 ≤ n - 5)
  | 9  => decide (pref p 1 ≤ n - 4 ∧ pref p 2 ≤ n - 3 ∧ pref p 3 ≤ n - 2 ∧ pref p 4 ≤ n - 1)
  | 10 => decide (pref p 1 ≤ n - 3 ∧ pref p 2 ≤ n - 2 ∧ pref p 3 ≤ n - 1)

def h8_utable (c : Fin 12) (i : Fin 11) : Bool :=
  match c, i with
  | 0,  _ => true
  | 1,  0 => false | 1,  5 => false | 1,  9 => false | 1,  _ => true
  | 2,  2 => true  | 2,  4 => true  | 2,  8 => true  | 2,  _ => false
  | 3,  3 => true  | 3,  4 => true  | 3,  7 => true  | 3,  8 => true | 3, 10 => true | 3, _ => false
  | 4,  4 => true  | 4,  8 => true  | 4,  _ => false
  | 5,  5 => true  | 5,  6 => true  | 5,  7 => true  | 5,  8 => true | 5, 9 => true | 5, 10 => true | 5, _ => false
  | 6,  6 => true  | 6,  7 => true  | 6,  8 => true  | 6, 10 => true | 6, _ => false
  | 7,  7 => true  | 7,  8 => true  | 7, 10 => true  | 7,  _ => false
  | 8,  8 => true  | 8,  _ => false
  | 9,  9 => true  | 9, 10 => true  | 9,  _ => false
  | 10, 10 => true | 10, _ => false
  | 11, _ => false

lemma h8_ukey_eq_lo {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) (i : Fin 11) (hi : i.1 < 6) :
    h8_ukey p i = h8_utable (h8 p) i := by
  have hspec := h8_spec hn p
  generalize h8 p = c at hspec ⊢
  fin_cases i <;> try (simp at hi)
  all_goals
    (fin_cases c <;>
      (dsimp only [h8_ukey, h8_utable] at hspec ⊢;
       first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)))

lemma h8_ukey_eq_hi {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) (i : Fin 11) (hi : 6 ≤ i.1) :
    h8_ukey p i = h8_utable (h8 p) i := by
  have hspec := h8_spec hn p
  generalize h8 p = c at hspec ⊢
  fin_cases i <;> try (simp at hi)
  all_goals
    (fin_cases c <;>
      (dsimp only [h8_ukey, h8_utable] at hspec ⊢;
       first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)))

lemma h8_utable_inj : Function.Injective h8_utable := by
  decide

lemma h8_join_eq {n : ℕ} (hn : 13 ≤ n) (a b c : Nat.Partition n) (hab : h8 a = h8 b) :
    h8 (join a c) = h8 (join b c) := by
  classical
  let U0  : Nat.Partition n := ofList [n - 6, 3, 1, 1, 1] (by simp; omega) (by simp; omega)
  let U1  : Nat.Partition n := ofList [n - 6, 3, 2, 1]    (by simp; omega) (by simp; omega)
  let U2  : Nat.Partition n := ofList [n - 6, 3, 3]       (by simp; omega) (by simp; omega)
  let U3  : Nat.Partition n := ofList [n - 6, 4, 1, 1]    (by simp; omega) (by simp; omega)
  let U4  : Nat.Partition n := ofList [n - 6, 6]          (by simp; omega) (by simp; omega)
  let U5  : Nat.Partition n := ofList [n - 5, 2, 1, 1, 1] (by simp; omega) (by simp; omega)
  let U6  : Nat.Partition n := ofList [n - 5, 2, 2, 1]    (by simp; omega) (by simp; omega)
  let U7  : Nat.Partition n := ofList [n - 5, 3, 1, 1]    (by simp; omega) (by simp; omega)
  let U8  : Nat.Partition n := ofList [n - 5, 5]          (by simp; omega) (by simp; omega)
  let U9  : Nat.Partition n := ofList [n - 4, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
  let U10 : Nat.Partition n := ofList [n - 3, 1, 1, 1]    (by simp; omega) (by simp; omega)
  have huf : ∀ p : Nat.Partition n, h8_ukey p = h8_utable (h8 p) := fun p =>
    funext (fun i => if h : i.1 < 6 then h8_ukey_eq_lo hn p i h else h8_ukey_eq_hi hn p i (by omega))
  have hdom : ∀ p : Nat.Partition n, ∀ i : Fin 11,
      h8_ukey p i = decide (Dom p (match i with
        | 0 => U0 | 1 => U1 | 2 => U2 | 3 => U3 | 4 => U4 | 5 => U5
        | 6 => U6 | 7 => U7 | 8 => U8 | 9 => U9 | 10 => U10)) := by
    intro p i
    fin_cases i
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList5]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList4]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList3]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList4]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList2]
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList5]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList4]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList4]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList2]
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList5]; omega
    · dsimp only [h8_ukey]; rw [decide_eq_decide, dom_ofList4]; omega
  apply h8_utable_inj
  rw [← huf (join a c), ← huf (join b c)]
  funext i
  rw [hdom (join a c) i, hdom (join b c) i, decide_eq_decide]
  set U := match i with
    | 0 => U0 | 1 => U1 | 2 => U2 | 3 => U3 | 4 => U4 | 5 => U5
    | 6 => U6 | 7 => U7 | 8 => U8 | 9 => U9 | 10 => U10
  have hja : Dom (join a c) U ↔ Dom a U ∧ Dom c U :=
    ⟨fun h => ⟨dom_trans (isJoin_join a c).1 h, dom_trans (isJoin_join a c).2.1 h⟩,
     fun h => (isJoin_join a c).2.2 U h.1 h.2⟩
  have hjb : Dom (join b c) U ↔ Dom b U ∧ Dom c U :=
    ⟨fun h => ⟨dom_trans (isJoin_join b c).1 h, dom_trans (isJoin_join b c).2.1 h⟩,
     fun h => (isJoin_join b c).2.2 U h.1 h.2⟩
  have hab_U : Dom a U ↔ Dom b U := by
    have h1 := hdom a i; have h2 := hdom b i
    have h3 : h8_ukey a i = h8_ukey b i := by rw [huf a, huf b, hab]
    rw [h1, h2] at h3
    exact decide_eq_decide.mp h3
  rw [hja, hjb, hab_U]

def h8_mtable (c : Fin 12) : Bool × Bool × Bool × Bool × Bool × Bool :=
  match c with
  | 0  => (false, false, false, false, false, false)
  | 1  => (false, false, false, false, false, true)
  | 2  => (false, false, false, true,  false, true)
  | 3  => (false, false, true,  false, false, true)
  | 4  => (false, false, true,  true,  false, true)
  | 5  => (false, true,  false, false, false, false)
  | 6  => (false, true,  false, false, true,  true)
  | 7  => (false, true,  true,  false, true,  true)
  | 8  => (false, true,  true,  true,  true,  true)
  | 9  => (true,  true,  false, false, false, false)
  | 10 => (true,  true,  true,  false, true,  true)
  | 11 => (true,  true,  true,  true,  true,  true)

lemma h8_mtable_inj : Function.Injective h8_mtable := by
  decide

def h8_mkey {n : ℕ} (p : Nat.Partition n) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (decide (n - 4 ≤ pref p 1),
   decide (n - 5 ≤ pref p 1),
   decide (n - 2 ≤ pref p 2),
   decide (n ≤ pref p 3),
   decide (n - 5 ≤ pref p 1 ∧ n - 1 ≤ pref p 3),
   decide (n ≤ pref p 4))

lemma h8_mkey_eq_lo {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) (hc : (h8 p).1 < 6) :
    h8_mkey p = h8_mtable (h8 p) := by
  have hspec := h8_spec hn p
  generalize h : h8 p = c at hspec hc ⊢
  fin_cases c <;> try (exfalso; omega)
  all_goals
    (dsimp only [h8_mkey, h8_mtable] at hspec ⊢;
     simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not];
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

lemma h8_mkey_eq_hi {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) (hc : 6 ≤ (h8 p).1) :
    h8_mkey p = h8_mtable (h8 p) := by
  have hspec := h8_spec hn p
  generalize h : h8 p = c at hspec hc ⊢
  fin_cases c <;> try (exfalso; omega)
  all_goals
    (dsimp only [h8_mkey, h8_mtable] at hspec ⊢;
     simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not];
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

lemma h8_meet_eq {n : ℕ} (hn : 13 ≤ n) (a b c : Nat.Partition n) (hab : h8 a = h8 b) :
    h8 (meet a c) = h8 (meet b c) := by
  have hf : ∀ p : Nat.Partition n, h8_mkey p = h8_mtable (h8 p) := fun p =>
    if h : (h8 p).1 < 6 then h8_mkey_eq_lo hn p h else h8_mkey_eq_hi hn p (by omega)
  have hm : h8_mkey a = h8_mkey b := by rw [hf a, hf b, hab]
  apply h8_mtable_inj
  rw [← hf (meet a c), ← hf (meet b c)]
  unfold h8_mkey at hm ⊢
  simp only [Prod.mk.injEq, decide_eq_decide, pref_meet, le_min_iff] at hm ⊢
  refine ⟨by rw [hm.1], by rw [hm.2.1], by rw [hm.2.2.1], by rw [hm.2.2.2.1], ?_, by rw [hm.2.2.2.2.2]⟩
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨hm.2.1.mp h1, h2⟩, ⟨(hm.2.2.2.2.1.mp ⟨h1, h3⟩).2, h4⟩⟩,
         fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨hm.2.1.mpr h1, h2⟩, ⟨(hm.2.2.2.2.1.mpr ⟨h1, h3⟩).2, h4⟩⟩⟩

lemma isCong_h8 {n : ℕ} (hn : 13 ≤ n) : IsCong (Setoid.ker (@h8 n)) :=
  (isCong_iff _).mpr (fun a b c hab => ⟨h8_join_eq hn a b c hab, h8_meet_eq hn a b c hab⟩)

/-- Separation: `ker phiTop ⊓ ker h1 ⊓ ... ⊓ ker h8 = ⊥`. -/
lemma eq_of_phiTop_and_h_eq {n : ℕ} (hn : 13 ≤ n) {a b : Nat.Partition n}
    (htop : phiTop a = phiTop b)
    (h1 : decide (n ≤ pref a 1) = decide (n ≤ pref b 1))
    (h2 : decide (n - 1 ≤ pref a 1) = decide (n - 1 ≤ pref b 1))
    (h3 : decide (n ≤ pref a 2) = decide (n ≤ pref b 2))
    (h4 : decide (n - 2 ≤ pref a 1) = decide (n - 2 ≤ pref b 1))
    (h5 : decide (n - 3 ≤ pref a 1) = decide (n - 3 ≤ pref b 1))
    (h6 : decide (n - 4 ≤ pref a 1) = decide (n - 4 ≤ pref b 1))
    (hh7 : h7 a = h7 b)
    (hh8 : h8 a = h8 b) : a = b := by
  rw [phiTop_eq_iff] at htop
  rw [decide_eq_decide] at h1 h2 h3 h4 h5 h6
  have ha_b := pref_basic_bounds a; have hb_b := pref_basic_bounds b
  have hs1a := pref_step1 a; have hs1b := pref_step1 b
  have hs2a := pref_step2 a; have hs2b := pref_step2 b
  have hc1a := pref_conc1 a; have hc1b := pref_conc1 b
  have hp1 : pref a 1 = pref b 1 := by
    have := htop.1.1; have := htop.2.1; omega
  have hp3 : ∀ k, 3 ≤ k → pref a k = pref b k := fun k hk =>
    le_antisymm (htop.1.2.2 k hk) (htop.2.2.2 k hk)
  have h7_2 : n - 1 ≤ pref a 2 ↔ n - 1 ≤ pref b 2 := by
    have hf : ∀ p : Nat.Partition n, decide (n - 1 ≤ pref p 2) =
        match h7 p with | 2 => true | 4 => true | _ => false := fun p => by
      unfold h7; split_ifs <;> simp <;> omega
    have h1' := hf a; have h2' := hf b; rw [hh7] at h1'
    exact decide_eq_decide.mp (h1'.trans h2'.symm)
  have h8_2 : n - 2 ≤ pref a 2 ↔ n - 2 ≤ pref b 2 := by
    have hf : ∀ p : Nat.Partition n, decide (n - 2 ≤ pref p 2) =
        match h8 p with
        | 3 => true | 4 => true | 7 => true | 8 => true | 10 => true | 11 => true | _ => false := by
      intro p
      have hpb := pref_basic_bounds p
      have hs1 := pref_step1 p; have hs2 := pref_step2 p; have hc1 := pref_conc1 p
      unfold h8; split_ifs <;> simp <;> omega
    have h1' := hf a; have h2' := hf b; rw [hh8] at h1'
    exact decide_eq_decide.mp (h1'.trans h2'.symm)
  have hp2 : pref a 2 = pref b 2 := by
    have hm1 := htop.1.2.1; have hm2 := htop.2.2.1
    omega
  apply ext_of_pref
  intro k
  match k with
  | 0 => simp [pref_zero]
  | 1 => exact hp1
  | 2 => exact hp2
  | k + 3 => exact hp3 (k + 3) (by omega)

lemma nat_card_quotient_le_of_ker_le {n : ℕ} {α : Type*} [Fintype α]
    {θ : Setoid (Nat.Partition n)} (f : Nat.Partition n → α)
    (hle : ∀ a b, f a = f b → θ a b) :
    Nat.card (Quotient θ) ≤ Fintype.card α := by
  have hsurj : Function.Surjective (fun x : Set.range f => Quotient.mk θ x.2.choose) := by
    intro q
    induction q using Quotient.ind with
    | _ p =>
      refine ⟨⟨f p, ⟨p, rfl⟩⟩, Quotient.sound (hle _ _ ?_)⟩
      exact (⟨p, rfl⟩ : f p ∈ Set.range f).choose_spec
  have h1 : Nat.card (Quotient θ) ≤ Nat.card (Set.range f) :=
    Nat.card_le_card_of_surjective _ hsurj
  have h2 : Nat.card (Set.range f) ≤ Nat.card α :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := α)] at h2
  exact le_trans h1 h2

lemma thetaN_le_or_card_le_12 {n : ℕ} (hn : 13 ≤ n)
    {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ) (hirr : MeetIrr θ) :
    (∀ a b, thetaN hn a b → θ a b) ∨ Nat.card (Quotient θ) ≤ 12 := by
  have hHalf : ∀ (σ : Setoid (Nat.Partition n)), IsCong σ → MeetIrr σ →
      (∀ a b, phiTop a = phiTop b → σ a b) ∨ Nat.card (Quotient σ) ≤ 12 := by
    intro σ hσ hσ_irr
    let c1 := Setoid.ker (fun p : Nat.Partition n => decide (n ≤ pref p 1))
    let c2 := Setoid.ker (fun p : Nat.Partition n => decide (n - 1 ≤ pref p 1))
    let c3 := Setoid.ker (fun p : Nat.Partition n => decide (n ≤ pref p 2))
    let c4 := Setoid.ker (fun p : Nat.Partition n => decide (n - 2 ≤ pref p 1))
    let c5 := Setoid.ker (fun p : Nat.Partition n => decide (n - 3 ≤ pref p 1))
    let c6 := Setoid.ker (fun p : Nat.Partition n => decide (n - 4 ≤ pref p 1))
    let c7 := Setoid.ker (@h7 n)
    let c8 := Setoid.ker (@h8 n)
    let ct := Setoid.ker (@phiTop n)
    have hc1 : IsCong c1 := by
      have heq : n - 1 + 1 = n := by omega
      simpa [c1, heq] using isCong_pref_one_ge (n := n) 1 (by omega) (by omega)
    have hc2 : IsCong c2 := by
      have heq : n - 2 + 1 = n - 1 := by omega
      simpa [c2, heq] using isCong_pref_one_ge (n := n) 2 (by omega) (by omega)
    have hc3 : IsCong c3 := isCong_pref_two_ge_n hn
    have hc4 : IsCong c4 := by
      have heq : n - 3 + 1 = n - 2 := by omega
      simpa [c4, heq] using isCong_pref_one_ge (n := n) 3 (by omega) (by omega)
    have hc5 : IsCong c5 := by
      have heq : n - 4 + 1 = n - 3 := by omega
      simpa [c5, heq] using isCong_pref_one_ge (n := n) 4 (by omega) (by omega)
    have hc6 : IsCong c6 := by
      have heq : n - 5 + 1 = n - 4 := by omega
      simpa [c6, heq] using isCong_pref_one_ge (n := n) 5 (by omega) (by omega)
    have hc7 : IsCong c7 := isCong_h7 hn
    have hc8 : IsCong c8 := isCong_h8 hn
    have hct : IsCong ct := isCong_ker_phiTop hn
    have hInfCong : ∀ {α β : Setoid (Nat.Partition n)}, IsCong α → IsCong β → IsCong (α ⊓ β) := by
      intro α β hα hβ
      rw [isCong_iff] at hα hβ ⊢
      intro a b c ⟨h1, h2⟩
      exact ⟨⟨(hα a b c h1).1, (hβ a b c h2).1⟩, ⟨(hα a b c h1).2, (hβ a b c h2).2⟩⟩
    have hbot : ∀ a b, (ct ⊓ (c1 ⊓ (c2 ⊓ (c3 ⊓ (c4 ⊓ (c5 ⊓ (c6 ⊓ (c7 ⊓ c8)))))))) a b → σ a b := by
      rintro a b ⟨ht, h1, h2, h3, h4, h5, h6, hh7, hh8⟩
      have heq := eq_of_phiTop_and_h_eq hn ht h1 h2 h3 h4 h5 h6 hh7 hh8
      subst heq
      exact σ.refl a
    rcases meetPrime_of_meetIrr hσ hσ_irr hct
      (hInfCong hc1 (hInfCong hc2 (hInfCong hc3 (hInfCong hc4 (hInfCong hc5 (hInfCong hc6 (hInfCong hc7 hc8)))))))
      (fun a b h1 h2 => hbot a b ⟨h1, h2⟩) with h | h
    · exact Or.inl h
    · right
      rcases meetPrime_of_meetIrr hσ hσ_irr hc1
        (hInfCong hc2 (hInfCong hc3 (hInfCong hc4 (hInfCong hc5 (hInfCong hc6 (hInfCong hc7 hc8))))))
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h1 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h1) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc2
        (hInfCong hc3 (hInfCong hc4 (hInfCong hc5 (hInfCong hc6 (hInfCong hc7 hc8)))))
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h2 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h2) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc3
        (hInfCong hc4 (hInfCong hc5 (hInfCong hc6 (hInfCong hc7 hc8))))
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h3 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h3) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc4
        (hInfCong hc5 (hInfCong hc6 (hInfCong hc7 hc8)))
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h4 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h4) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc5
        (hInfCong hc6 (hInfCong hc7 hc8))
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h5 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h5) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc6 (hInfCong hc7 hc8)
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h6 | h
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h6) (by decide)
      rcases meetPrime_of_meetIrr hσ hσ_irr hc7 hc8
        (fun a b h1 h2 => h a b ⟨h1, h2⟩) with h7' | h8'
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h7') (by decide)
      · exact le_trans (nat_card_quotient_le_of_ker_le _ h8') (by decide)
  have hDualIrr : MeetIrr (dualSetoid θ) := by
    refine ⟨?_, ?_⟩
    · intro htop
      apply hirr.1
      ext a b
      have : dualSetoid θ (conj a) (conj b) := by rw [htop]; trivial
      change θ (conj (conj a)) (conj (conj b)) at this
      rw [conj_conj, conj_conj] at this
      exact ⟨fun _ => trivial, fun _ => this⟩
    · intro α β hα hβ heq
      have h1 : dualSetoid α ⊓ dualSetoid β = θ := by
        ext a b
        have := Setoid.ext_iff.mp heq (conj a) (conj b)
        change (α (conj a) (conj b) ∧ β (conj a) (conj b)) ↔ θ (conj (conj a)) (conj (conj b)) at this
        rw [conj_conj, conj_conj] at this
        exact this
      rcases hirr.2 (dualSetoid α) (dualSetoid β) (isCong_dual hα) (isCong_dual hβ) h1 with h | h
      · left; ext a b
        have := Setoid.ext_iff.mp h (conj a) (conj b)
        change α (conj (conj a)) (conj (conj b)) ↔ θ (conj a) (conj b) at this
        rw [conj_conj, conj_conj] at this
        exact this
      · right; ext a b
        have := Setoid.ext_iff.mp h (conj a) (conj b)
        change β (conj (conj a)) (conj (conj b)) ↔ θ (conj a) (conj b) at this
        rw [conj_conj, conj_conj] at this
        exact this
  have hDualCard : Nat.card (Quotient (dualSetoid θ)) = Nat.card (Quotient θ) := by
    apply Nat.card_congr
    refine
      { toFun := Quotient.lift (fun p => Quotient.mk θ (conj p)) (fun _ _ h => Quotient.sound h)
        invFun := Quotient.lift (fun p => Quotient.mk (dualSetoid θ) (conj p))
          (fun a b h => Quotient.sound (by change θ (conj (conj a)) (conj (conj b)); simpa [conj_conj] using h))
        left_inv := fun q => by induction q using Quotient.ind with | _ p => simp [conj_conj]
        right_inv := fun q => by induction q using Quotient.ind with | _ p => simp [conj_conj] }
  rcases hHalf θ hθ hirr with htop | hle
  · rcases hHalf (dualSetoid θ) (isCong_dual hθ) hDualIrr with hbot | hle
    · left
      intro a b hab
      rcases hab with h | h
      · exact htop a b h
      · have := hbot (conj a) (conj b) (by simpa [phiBot, conj_conj] using h)
        change θ (conj (conj a)) (conj (conj b)) at this
        rw [conj_conj, conj_conj] at this
        exact this
    · right; rwa [← hDualCard]
  · right; exact hle

/-! ### Section 4: Exact Quotient Cardinality of `thetaN` and Lower Bound `≥ 12` -/

def IsNonMaxTop {n : ℕ} (p : Nat.Partition n) : Prop :=
  (n - 5 ≤ pref p 1 ∧ n - 3 ≤ pref p 2 ∧ pref p 3 = n ∧ pref p 1 < n) ∨
  (n - 5 ≤ pref p 1 ∧ n - 3 ≤ pref p 2 ∧ pref p 3 = n - 1 ∧ pref p 1 < n - 3) ∨
  (n - 5 ≤ pref p 1 ∧ n - 3 ≤ pref p 2 ∧ pref p 3 = n - 2 ∧ pref p 1 < n - 4) ∨
  (pref p 1 < n - 5 ∧ n - 3 ≤ pref p 2 ∧ pref p 3 = n ∧ pref p 2 < min n (2 * pref p 1)) ∨
  (pref p 1 < n - 5 ∧ n - 3 ≤ pref p 2 ∧ pref p 3 = n - 1 ∧ pref p 2 < min (n - 2) (2 * pref p 1))

def IsMaxTop {n : ℕ} (p : Nat.Partition n) : Prop := ¬ IsNonMaxTop p

lemma pref_two_ge_of_isNonMaxTop {n : ℕ} {p : Nat.Partition n} (h : IsNonMaxTop p) :
    n - 3 ≤ pref p 2 := by
  rcases h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> exact h2

lemma eq_of_phiTop_eq_of_isMaxTop {n : ℕ} (hn : 13 ≤ n) {p q : Nat.Partition n}
    (hphi : phiTop p = phiTop q) (hp : IsMaxTop p) (hq : IsMaxTop q) : p = q := by
  by_cases h2 : pref p 2 < n - 3
  · exact eq_of_phiTop_eq_of_pref_two_lt hn hphi h2
  · rw [phiTop_eq_iff] at hphi
    have hp_b := pref_basic_bounds p; have hq_b := pref_basic_bounds q
    have hs1p := pref_step1 p; have hs1q := pref_step1 q
    have hs2p := pref_step2 p; have hs2q := pref_step2 q
    have hc0p := pref_conc0 p; have hc0q := pref_conc0 q
    have hc1p := pref_conc1 p; have hc1q := pref_conc1 q
    have hm1a := hphi.1.1; have hm1b := hphi.2.1
    have hm2a := hphi.1.2.1; have hm2b := hphi.2.2.1
    have h3 : ∀ k, 3 ≤ k → pref p k = pref q k := fun k hk =>
      le_antisymm (hphi.1.2.2 k hk) (hphi.2.2.2 k hk)
    have hs3 := h3 3 (by omega)
    have hnot : ∀ r : Nat.Partition n, IsMaxTop r →
        (n - 5 ≤ pref r 1 → n - 3 ≤ pref r 2 → pref r 3 = n → pref r 1 = n) ∧
        (n - 5 ≤ pref r 1 → n - 3 ≤ pref r 2 → pref r 3 = n - 1 → n - 3 ≤ pref r 1) ∧
        (n - 5 ≤ pref r 1 → n - 3 ≤ pref r 2 → pref r 3 = n - 2 → n - 4 ≤ pref r 1) ∧
        (pref r 1 < n - 5 → n - 3 ≤ pref r 2 → pref r 3 = n → min n (2 * pref r 1) ≤ pref r 2) ∧
        (pref r 1 < n - 5 → n - 3 ≤ pref r 2 → pref r 3 = n - 1 → min (n - 2) (2 * pref r 1) ≤ pref r 2) := by
      intro r hr
      have hrb := pref_basic_bounds r
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a b c; by_contra hne; exact hr (Or.inl ⟨a, b, c, by omega⟩)
      · intro a b c; by_contra hlt; exact hr (Or.inr (Or.inl ⟨a, b, c, by omega⟩))
      · intro a b c; by_contra hlt; exact hr (Or.inr (Or.inr (Or.inl ⟨a, b, c, by omega⟩)))
      · intro a b c; by_contra hlt; exact hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, by omega⟩))))
      · intro a b c; by_contra hlt; exact hr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, by omega⟩))))
    have hp' := hnot p hp; have hq' := hnot q hq
    clear hnot
    have hp1q1 : pref p 1 = pref q 1 := by
      by_cases h1 : n - 5 ≤ pref p 1
      · have hq1 : n - 5 ≤ pref q 1 := by clear hp' hq' hp hq; omega
        have hp2 : n - 3 ≤ pref p 2 := by clear hp' hq' hp hq; omega
        have hq2 : n - 3 ≤ pref q 2 := by clear hp' hq' hp hq; omega
        by_cases c3 : pref p 3 = n
        · have := hp'.1 h1 hp2 c3; have := hq'.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
          clear hp' hq' hp hq; omega
        · by_cases c4 : pref p 3 = n - 1
          · have := hp'.2.1 h1 hp2 c4; have := hq'.2.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
            clear hp' hq' hp hq; omega
          · have c5 : pref p 3 = n - 2 := by clear hp' hq' hp hq; omega
            have := hp'.2.2.1 h1 hp2 c5; have := hq'.2.2.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
            clear hp' hq' hp hq; omega
      · clear hp' hq' hp hq; omega
    have hp2q2 : pref p 2 = pref q 2 := by
      have hp2 : n - 3 ≤ pref p 2 := by clear hp' hq' hp hq; omega
      have hq2 : n - 3 ≤ pref q 2 := by clear hp' hq' hp hq; omega
      by_cases h1 : n - 5 ≤ pref p 1
      · have hq1 : n - 5 ≤ pref q 1 := by clear hp' hq' hp hq; omega
        by_cases c3 : pref p 3 = n
        · have := hp'.1 h1 hp2 c3; have := hq'.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
          clear hp' hq' hp hq; omega
        · by_cases c4 : pref p 3 = n - 1
          · have := hp'.2.1 h1 hp2 c4; have := hq'.2.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
            clear hp' hq' hp hq; omega
          · have c5 : pref p 3 = n - 2 := by clear hp' hq' hp hq; omega
            have := hp'.2.2.1 h1 hp2 c5; have := hq'.2.2.1 hq1 hq2 (by clear hp' hq' hp hq; omega)
            clear hp' hq' hp hq; omega
      · have hp1lt : pref p 1 < n - 5 := by clear hp' hq' hp hq; omega
        have hq1lt : pref q 1 < n - 5 := by clear hp' hq' hp hq; omega
        by_cases c3 : pref p 3 = n
        · have := hp'.2.2.2.1 hp1lt hp2 c3; have := hq'.2.2.2.1 hq1lt hq2 (by clear hp' hq' hp hq; omega)
          clear hp' hq' hp hq; omega
        · by_cases c4 : pref p 3 = n - 1
          · have := hp'.2.2.2.2 hp1lt hp2 c4; have := hq'.2.2.2.2 hq1lt hq2 (by clear hp' hq' hp hq; omega)
            clear hp' hq' hp hq; omega
          · clear hp' hq' hp hq; omega
    apply ext_of_pref
    intro k
    match k with
    | 0 => simp [pref_zero]
    | 1 => exact hp1q1
    | 2 => exact hp2q2
    | k + 3 => exact h3 (k + 3) (by omega)

lemma exists_isMaxTop_phiTop_eq {n : ℕ} (hn : 13 ≤ n) (p : Nat.Partition n) :
    ∃ q : Nat.Partition n, phiTop p = phiTop q ∧ IsMaxTop q := by
  by_cases hmax : IsMaxTop p
  · exact ⟨p, rfl, hmax⟩
  · have hnm : IsNonMaxTop p := Classical.not_not.mp hmax
    have hpb := pref_basic_bounds p
    have hs2 := pref_step2 p; have hs3 := pref_step3 p; have hs4 := pref_step4 p
    have hc0 := pref_conc0 p; have hc2 := pref_conc2 p
    rcases hnm with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
    · let q : Nat.Partition n := ofList [n] (by simp) (by simp)
      refine ⟨q, ?_, ?_⟩
      · rw [phiTop_eq_iff]
        have hq1 : pref q 1 = n := by rw [pref_ofList_eq_sum_take]; simp
        have hq2 : pref q 2 = n := by rw [pref_ofList_eq_sum_take]; simp
        have hqk : ∀ k, 3 ≤ k → pref q k = n := fun k hk => by
          rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp
        exact ⟨⟨by omega, by omega, fun k hk => by rw [hqk k hk]; exact pref_le_n p k⟩,
               ⟨by omega, by omega, fun k hk => by rw [hqk k hk, pref_ge_n_of_eq p h3 hk]⟩⟩
      · intro hbad
        have hq1 : pref q 1 = n := by rw [pref_ofList_eq_sum_take]; simp
        have hq3 : pref q 3 = n := by rw [pref_ofList_eq_sum_take]; simp
        rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · have hp4 : pref p 4 = n := by omega
      let q : Nat.Partition n := ofList [n - 3, 1, 1, 1] (by simp; omega) (by simp; omega)
      have hq1 : pref q 1 = n - 3 := by rw [pref_ofList_eq_sum_take]; simp
      have hq2 : pref q 2 = n - 2 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hq3 : pref q 3 = n - 1 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hqk : ∀ k, 4 ≤ k → pref q k = n := fun k hk => by
        rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp; omega
      refine ⟨q, ?_, ?_⟩
      · rw [phiTop_eq_iff]
        refine ⟨⟨by omega, by omega, fun k hk => ?_⟩, ⟨by omega, by omega, fun k hk => ?_⟩⟩
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · rw [hqk k (by omega)]; exact pref_le_n p k
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · rw [hqk k (by omega), pref_ge_n_of_eq p hp4 (by omega)]
      · intro hbad
        rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · have hp4 : pref p 4 = n - 1 := by omega
      have hp5 : pref p 5 = n := by omega
      let q : Nat.Partition n := ofList [n - 4, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
      have hq1 : pref q 1 = n - 4 := by rw [pref_ofList_eq_sum_take]; simp
      have hq2 : pref q 2 = n - 3 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hq3 : pref q 3 = n - 2 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hq4 : pref q 4 = n - 1 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hqk : ∀ k, 5 ≤ k → pref q k = n := fun k hk => by
        rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp; omega
      refine ⟨q, ?_, ?_⟩
      · rw [phiTop_eq_iff]
        refine ⟨⟨by omega, by omega, fun k hk => ?_⟩, ⟨by omega, by omega, fun k hk => ?_⟩⟩
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · by_cases hk4 : k = 4
            · subst hk4; omega
            · rw [hqk k (by omega)]; exact pref_le_n p k
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · by_cases hk4 : k = 4
            · subst hk4; omega
            · rw [hqk k (by omega), pref_ge_n_of_eq p hp5 (by omega)]
      · intro hbad
        rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · set a := pref p 1
      by_cases ha_half : n ≤ 2 * a
      · let q : Nat.Partition n := ofList [a, n - a] (by simp; omega) (by simp; omega)
        have hq1 : pref q 1 = a := by rw [pref_ofList_eq_sum_take]; simp
        have hq2 : pref q 2 = n := by rw [pref_ofList_eq_sum_take]; simp; omega
        have hqk : ∀ k, 3 ≤ k → pref q k = n := fun k hk => by
          rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp; omega
        refine ⟨q, ?_, ?_⟩
        · rw [phiTop_eq_iff]
          exact ⟨⟨by omega, by omega, fun k hk => by rw [hqk k hk]; exact pref_le_n p k⟩,
                 ⟨by omega, by omega, fun k hk => by rw [hqk k hk, pref_ge_n_of_eq p h3 hk]⟩⟩
        · intro hbad
          have hq3 := hqk 3 (by omega)
          rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      · let q : Nat.Partition n := ofList [a, a, n - 2 * a] (by simp; omega) (by simp; omega)
        have hq1 : pref q 1 = a := by rw [pref_ofList_eq_sum_take]; simp
        have hq2 : pref q 2 = 2 * a := by rw [pref_ofList_eq_sum_take]; simp; omega
        have hqk : ∀ k, 3 ≤ k → pref q k = n := fun k hk => by
          rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp; omega
        refine ⟨q, ?_, ?_⟩
        · rw [phiTop_eq_iff]
          exact ⟨⟨by omega, by omega, fun k hk => by rw [hqk k hk]; exact pref_le_n p k⟩,
                 ⟨by omega, by omega, fun k hk => by rw [hqk k hk, pref_ge_n_of_eq p h3 hk]⟩⟩
        · intro hbad
          have hq3 := hqk 3 (by omega)
          rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · set a := pref p 1
      have hp4 : pref p 4 = n := by omega
      have h2a : n - 2 ≤ 2 * a := by omega
      let q : Nat.Partition n := ofList [a, n - 2 - a, 1, 1] (by simp; omega) (by simp; omega)
      have hq1 : pref q 1 = a := by rw [pref_ofList_eq_sum_take]; simp
      have hq2 : pref q 2 = n - 2 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hq3 : pref q 3 = n - 1 := by rw [pref_ofList_eq_sum_take]; simp; omega
      have hqk : ∀ k, 4 ≤ k → pref q k = n := fun k hk => by
        rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp; omega)]; simp; omega
      refine ⟨q, ?_, ?_⟩
      · rw [phiTop_eq_iff]
        refine ⟨⟨by omega, by omega, fun k hk => ?_⟩, ⟨by omega, by omega, fun k hk => ?_⟩⟩
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · rw [hqk k (by omega)]; exact pref_le_n p k
        · by_cases hk3 : k = 3
          · subst hk3; omega
          · rw [hqk k (by omega), pref_ge_n_of_eq p hp4 (by omega)]
      · intro hbad
        rcases hbad with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega

def mk15 {n : ℕ} (hn : 13 ≤ n) (i : Fin 15) : Nat.Partition n :=
  match i with
  | 0  => ofList [n - 1, 1]          (by simp; omega) (by simp; omega)
  | 1  => ofList [n - 2, 2]          (by simp; omega) (by simp; omega)
  | 2  => ofList [n - 2, 1, 1]       (by simp; omega) (by simp; omega)
  | 3  => ofList [n - 3, 3]          (by simp; omega) (by simp; omega)
  | 4  => ofList [n - 3, 2, 1]       (by simp; omega) (by simp; omega)
  | 5  => ofList [n - 4, 4]          (by simp; omega) (by simp; omega)
  | 6  => ofList [n - 4, 3, 1]       (by simp; omega) (by simp; omega)
  | 7  => ofList [n - 4, 2, 2]       (by simp; omega) (by simp; omega)
  | 8  => ofList [n - 5, 5]          (by simp; omega) (by simp; omega)
  | 9  => ofList [n - 5, 4, 1]       (by simp; omega) (by simp; omega)
  | 10 => ofList [n - 5, 3, 2]       (by simp; omega) (by simp; omega)
  | 11 => ofList [n - 4, 2, 1, 1]    (by simp; omega) (by simp; omega)
  | 12 => ofList [n - 5, 3, 1, 1]    (by simp; omega) (by simp; omega)
  | 13 => ofList [n - 5, 2, 2, 1]    (by simp; omega) (by simp; omega)
  | 14 => ofList [n - 5, 2, 1, 1, 1] (by simp; omega) (by simp; omega)

def key15 (n : ℕ) (i : Fin 15) : ℕ × ℕ × ℕ :=
  match i with
  | 0  => (n - 1, n,     n)
  | 1  => (n - 2, n,     n)
  | 2  => (n - 2, n - 1, n)
  | 3  => (n - 3, n,     n)
  | 4  => (n - 3, n - 1, n)
  | 5  => (n - 4, n,     n)
  | 6  => (n - 4, n - 1, n)
  | 7  => (n - 4, n - 2, n)
  | 8  => (n - 5, n,     n)
  | 9  => (n - 5, n - 1, n)
  | 10 => (n - 5, n - 2, n)
  | 11 => (n - 4, n - 2, n - 1)
  | 12 => (n - 5, n - 2, n - 1)
  | 13 => (n - 5, n - 3, n - 1)
  | 14 => (n - 5, n - 3, n - 2)

lemma hkey15 {n : ℕ} (hn : 13 ≤ n) (i : Fin 15) :
    (pref (mk15 hn i) 1, pref (mk15 hn i) 2, pref (mk15 hn i) 3) = key15 n i := by
  fin_cases i <;>
    (dsimp only [mk15, key15]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq];
     exact ⟨by simp <;> omega, by simp <;> omega, by simp <;> omega⟩)

def inv15 (n : ℕ) (t : ℕ × ℕ × ℕ) : Fin 15 :=
  match n - t.1, n - t.2.1, n - t.2.2 with
  | 1, 0, 0 => 0
  | 2, 0, 0 => 1
  | 2, 1, 0 => 2
  | 3, 0, 0 => 3
  | 3, 1, 0 => 4
  | 4, 0, 0 => 5
  | 4, 1, 0 => 6
  | 4, 2, 0 => 7
  | 5, 0, 0 => 8
  | 5, 1, 0 => 9
  | 5, 2, 0 => 10
  | 4, 2, 1 => 11
  | 5, 2, 1 => 12
  | 5, 3, 1 => 13
  | _, _, _ => 14

lemma hinv15 {n : ℕ} (hn : 13 ≤ n) (i : Fin 15) :
    inv15 n (pref (mk15 hn i) 1, pref (mk15 hn i) 2, pref (mk15 hn i) 3) = i := by
  rw [hkey15 hn i]
  have e1 : n - (n - 1) = 1 := by omega
  have e2 : n - (n - 2) = 2 := by omega
  have e3 : n - (n - 3) = 3 := by omega
  have e4 : n - (n - 4) = 4 := by omega
  have e5 : n - (n - 5) = 5 := by omega
  have e0 : n - n = 0 := Nat.sub_self n
  fin_cases i <;> (dsimp only [inv15, key15]; simp only [e0, e1, e2, e3, e4, e5]; rfl)

lemma h15_ge {n : ℕ} (hn : 13 ≤ n) (i : Fin 15) : n - 5 ≤ pref (mk15 hn i) 1 := by
  have hk := congr_arg Prod.fst (hkey15 hn i)
  dsimp only at hk
  rw [hk]
  fin_cases i <;> (dsimp only [key15]; omega)

lemma h15_nonMax {n : ℕ} (hn : 13 ≤ n) (i : Fin 15) : IsNonMaxTop (mk15 hn i) := by
  have hk := hkey15 hn i
  have h1 : pref (mk15 hn i) 1 = (key15 n i).1 := congr_arg Prod.fst hk
  have h2 : pref (mk15 hn i) 2 = (key15 n i).2.1 := congr_arg (fun t => t.2.1) hk
  have h3 : pref (mk15 hn i) 3 = (key15 n i).2.2 := congr_arg (fun t => t.2.2) hk
  rw [IsNonMaxTop, h1, h2, h3]
  fin_cases i
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inl (by dsimp [key15]; omega)
  · exact Or.inr (Or.inl (by dsimp [key15]; omega))
  · exact Or.inr (Or.inl (by dsimp [key15]; omega))
  · exact Or.inr (Or.inl (by dsimp [key15]; omega))
  · exact Or.inr (Or.inr (Or.inl (by dsimp [key15]; omega)))

/-- Exact count of `IsNonMaxTop`: `2 * n - 4 + (if n % 2 = 0 then 1 else 0)`. -/
lemma card_isNonMaxTop {n : ℕ} (hn : 13 ≤ n) :
    Nat.card {p : Nat.Partition n // IsNonMaxTop p} = 2 * n - 4 + if n % 2 = 0 then 1 else 0 := by
  classical
  let I1 := Finset.Icc ((n + 1) / 2) (n - 6)
  let I2 := Finset.Icc (n / 2) (n - 6)
  let I3 := Finset.Icc ((n - 1) / 2) (n - 6)
  let T := Fin 15 ⊕ I1 ⊕ I2 ⊕ I3 ⊕ I3
  let toP : T → Nat.Partition n := fun x =>
    match x with
    | Sum.inl i => mk15 hn i
    | Sum.inr (Sum.inl ⟨a, ha⟩) =>
      have ha' := Finset.mem_Icc.mp ha
      ofList [a, n - a - 1, 1] (by simp; omega) (by simp; omega)
    | Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)) =>
      have ha' := Finset.mem_Icc.mp ha
      ofList [a, n - a - 2, 2] (by simp; omega) (by simp; omega)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))) =>
      have ha' := Finset.mem_Icc.mp ha
      ofList [a, n - a - 3, 3] (by simp; omega) (by simp; omega)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, ha⟩))) =>
      have ha' := Finset.mem_Icc.mp ha
      ofList [a, n - 3 - a, 2, 1] (by simp; omega) (by simp; omega)
  have hmem : ∀ x : T, IsNonMaxTop (toP x) := by
    intro x
    rcases x with i | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨a, ha⟩⟩⟩⟩
    · exact h15_nonMax hn i
    · have ha' := Finset.mem_Icc.mp ha
      have h1 : pref (toP (Sum.inr (Sum.inl ⟨a, ha⟩))) 1 = a := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp
      have h2 : pref (toP (Sum.inr (Sum.inl ⟨a, ha⟩))) 2 = n - 1 := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      have h3 : pref (toP (Sum.inr (Sum.inl ⟨a, ha⟩))) 3 = n := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h3, by omega⟩)))
    · have ha' := Finset.mem_Icc.mp ha
      have h1 : pref (toP (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))) 1 = a := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp
      have h2 : pref (toP (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))) 2 = n - 2 := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      have h3 : pref (toP (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))) 3 = n := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h3, by omega⟩)))
    · have ha' := Finset.mem_Icc.mp ha
      have h1 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))))) 1 = a := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp
      have h2 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))))) 2 = n - 3 := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      have h3 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))))) 3 = n := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h3, by omega⟩)))
    · have ha' := Finset.mem_Icc.mp ha
      have h1 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, ha⟩))))) 1 = a := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp
      have h2 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, ha⟩))))) 2 = n - 3 := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      have h3 : pref (toP (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, ha⟩))))) 3 = n - 1 := by
        dsimp only [toP]; rw [pref_ofList_eq_sum_take]; simp; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h3, by omega⟩)))
  -- Uniqueness of IsNonMaxTop partition from (pref p 1, pref p 2, pref p 3)
  have huniq : ∀ p q : Nat.Partition n, IsNonMaxTop p → IsNonMaxTop q →
      pref p 1 = pref q 1 → pref p 2 = pref q 2 → pref p 3 = pref q 3 → p = q := by
    intro p q hp hq e1 e2 e3
    have hpb := pref_basic_bounds p; have hqb := pref_basic_bounds q
    have hs3p := pref_step3 p; have hs3q := pref_step3 q
    have hs4p := pref_step4 p; have hs4q := pref_step4 q
    have hc2p := pref_conc2 p; have hc2q := pref_conc2 q
    have h3ge : n - 2 ≤ pref p 3 := by
      have := pref_two_ge_of_isNonMaxTop hp
      have := pref_step2 p
      omega
    have he4 : pref p 4 = pref q 4 := by
      by_cases h3n : pref p 3 = n
      · omega
      · by_cases h3_1 : pref p 3 = n - 1
        · omega
        · have : pref p 3 = n - 2 := by omega
          have : pref p 2 = n - 3 := by
            have := pref_two_ge_of_isNonMaxTop hp; have := pref_step2 p; omega
          omega
    have he5 : pref p 5 = n ∧ pref q 5 = n := by omega
    apply ext_of_pref
    intro k
    match k with
    | 0 => simp [pref_zero]
    | 1 => exact e1
    | 2 => exact e2
    | 3 => exact e3
    | 4 => exact he4
    | k + 5 => rw [pref_ge_n_of_eq p he5.1 (by omega), pref_ge_n_of_eq q he5.2 (by omega)]
  -- Show f : T → {p // IsNonMaxTop p} is bijective
  let f : T → {p : Nat.Partition n // IsNonMaxTop p} := fun x => ⟨toP x, hmem x⟩
  have hkey_toP : ∀ x : T, (pref (toP x) 1, pref (toP x) 2, pref (toP x) 3) =
      match x with
      | Sum.inl i => (pref (mk15 hn i) 1, pref (mk15 hn i) 2, pref (mk15 hn i) 3)
      | Sum.inr (Sum.inl ⟨a, _⟩) => (a, n - 1, n)
      | Sum.inr (Sum.inr (Sum.inl ⟨a, _⟩)) => (a, n - 2, n)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, _⟩))) => (a, n - 3, n)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, _⟩))) => (a, n - 3, n - 1) := by
    intro x
    rcases x with i | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨a, ha⟩⟩⟩⟩
    · rfl
    · have ha' := Finset.mem_Icc.mp ha
      dsimp only [toP]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · have ha' := Finset.mem_Icc.mp ha
      dsimp only [toP]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · have ha' := Finset.mem_Icc.mp ha
      dsimp only [toP]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · have ha' := Finset.mem_Icc.mp ha
      dsimp only [toP]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hp : toP x = toP y := congr_arg Subtype.val hxy
      have htriple : (pref (toP x) 1, pref (toP x) 2, pref (toP x) 3) =
                     (pref (toP y) 1, pref (toP y) 2, pref (toP y) 3) := by rw [hp]
      rw [hkey_toP x, hkey_toP y] at htriple
      rcases x with i | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨⟨a, ha⟩ | ⟨a, ha⟩⟩⟩⟩ <;>
      rcases y with j | ⟨⟨b, hb⟩ | ⟨⟨b, hb⟩ | ⟨⟨b, hb⟩ | ⟨b, hb⟩⟩⟩⟩
      · dsimp only at htriple; have hi := hinv15 hn i; have hj := hinv15 hn j; rw [htriple] at hi; rw [← hi, hj]
      all_goals
        try (dsimp only at htriple; have hge := h15_ge hn i; have hb' := Finset.mem_Icc.mp hb; simp only [Prod.mk.injEq] at htriple; omega)
        try (dsimp only at htriple; have hge := h15_ge hn j; have ha' := Finset.mem_Icc.mp ha; simp only [Prod.mk.injEq] at htriple; omega)
        try (dsimp only at htriple; simp only [Prod.mk.injEq] at htriple;
             have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb;
             first | (have : a = b := htriple.1; subst this; rfl) | omega)
    · rintro ⟨p, hp⟩
      have hpb := pref_basic_bounds p
      have hs1 := pref_step1 p; have hs2 := pref_step2 p
      have hc0 := pref_conc0 p; have hc1 := pref_conc1 p
      rcases hp with ⟨h1, h2, h3, h1lt⟩ | ⟨h1, h2, h3, h1lt⟩ | ⟨h1, h2, h3, h1lt⟩ | ⟨h1, h2, h3, h2lt⟩ | ⟨h1, h2, h3, h2lt⟩
      · have hcase : ∃ i : Fin 15, (pref (mk15 hn i) 1, pref (mk15 hn i) 2, pref (mk15 hn i) 3) = (pref p 1, pref p 2, n) := by
          by_cases e1 : pref p 1 = n - 1
          · exact ⟨0, by rw [hkey15 hn 0]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
          · by_cases e2 : pref p 1 = n - 2
            · by_cases f2 : pref p 2 = n
              · exact ⟨1, by rw [hkey15 hn 1]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
              · exact ⟨2, by rw [hkey15 hn 2]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
            · by_cases e3 : pref p 1 = n - 3
              · by_cases f2 : pref p 2 = n
                · exact ⟨3, by rw [hkey15 hn 3]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                · exact ⟨4, by rw [hkey15 hn 4]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
              · by_cases e4 : pref p 1 = n - 4
                · by_cases f2 : pref p 2 = n
                  · exact ⟨5, by rw [hkey15 hn 5]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                  · by_cases f3 : pref p 2 = n - 1
                    · exact ⟨6, by rw [hkey15 hn 6]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                    · exact ⟨7, by rw [hkey15 hn 7]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                · by_cases f2 : pref p 2 = n
                  · exact ⟨8, by rw [hkey15 hn 8]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                  · by_cases f3 : pref p 2 = n - 1
                    · exact ⟨9, by rw [hkey15 hn 9]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
                    · exact ⟨10, by rw [hkey15 hn 10]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
        rcases hcase with ⟨i, hi⟩
        simp only [Prod.mk.injEq] at hi
        exact ⟨Sum.inl i, Subtype.ext (huniq _ _ (hmem (Sum.inl i)) (Or.inl ⟨h1, h2, h3, h1lt⟩) hi.1 hi.2.1 (by rw [hi.2.2, h3]))⟩
      · have hcase : ∃ i : Fin 15, (pref (mk15 hn i) 1, pref (mk15 hn i) 2, pref (mk15 hn i) 3) = (pref p 1, pref p 2, n - 1) := by
          by_cases e4 : pref p 1 = n - 4
          · exact ⟨11, by rw [hkey15 hn 11]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
          · by_cases f2 : pref p 2 = n - 2
            · exact ⟨12, by rw [hkey15 hn 12]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
            · exact ⟨13, by rw [hkey15 hn 13]; dsimp [key15]; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩⟩
        rcases hcase with ⟨i, hi⟩
        simp only [Prod.mk.injEq] at hi
        exact ⟨Sum.inl i, Subtype.ext (huniq _ _ (hmem (Sum.inl i)) (Or.inr (Or.inl ⟨h1, h2, h3, h1lt⟩)) hi.1 hi.2.1 (by rw [hi.2.2, h3]))⟩
      · have hi := hkey15 hn 14
        dsimp [key15] at hi
        simp only [Prod.mk.injEq] at hi
        exact ⟨Sum.inl 14, Subtype.ext (huniq _ _ (hmem (Sum.inl 14)) (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h1lt⟩))) (by dsimp only; rw [hi.1]; omega) (by dsimp only; rw [hi.2.1]; omega) (by dsimp only; rw [hi.2.2, h3]))⟩
      · by_cases f1 : pref p 2 = n - 1
        · have ha : pref p 1 ∈ I1 := Finset.mem_Icc.mpr (by omega)
          let x : T := Sum.inr (Sum.inl ⟨pref p 1, ha⟩)
          have hx := hkey_toP x; dsimp only [x] at hx; simp only [Prod.mk.injEq] at hx
          exact ⟨x, Subtype.ext (huniq _ _ (hmem x) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h2lt⟩)))) hx.1 (by dsimp only; rw [hx.2.1, f1]) (by dsimp only; rw [hx.2.2, h3]))⟩
        · by_cases f2 : pref p 2 = n - 2
          · have ha : pref p 1 ∈ I2 := Finset.mem_Icc.mpr (by omega)
            let x : T := Sum.inr (Sum.inr (Sum.inl ⟨pref p 1, ha⟩))
            have hx := hkey_toP x; dsimp only [x] at hx; simp only [Prod.mk.injEq] at hx
            exact ⟨x, Subtype.ext (huniq _ _ (hmem x) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h2lt⟩)))) hx.1 (by dsimp only; rw [hx.2.1, f2]) (by dsimp only; rw [hx.2.2, h3]))⟩
          · have ha : pref p 1 ∈ I3 := Finset.mem_Icc.mpr (by omega)
            let x : T := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨pref p 1, ha⟩)))
            have hx := hkey_toP x; dsimp only [x] at hx; simp only [Prod.mk.injEq] at hx
            exact ⟨x, Subtype.ext (huniq _ _ (hmem x) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h2lt⟩)))) hx.1 (by dsimp only; rw [hx.2.1]; omega) (by dsimp only; rw [hx.2.2, h3]))⟩
      · have ha : pref p 1 ∈ I3 := Finset.mem_Icc.mpr (by omega)
        let x : T := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨pref p 1, ha⟩)))
        have hx := hkey_toP x; dsimp only [x] at hx; simp only [Prod.mk.injEq] at hx
        exact ⟨x, Subtype.ext (huniq _ _ (hmem x) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h2lt⟩)))) hx.1 (by dsimp only; rw [hx.2.1]; omega) (by dsimp only; rw [hx.2.2, h3]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, I1, I2, I3, Nat.card_Icc]
  split_ifs <;> omega

lemma card_quotient_thetaN {n : ℕ} (hn : 13 ≤ n) :
    ((Nat.card (Quotient (thetaN hn)) : ℕ) : ℤ) =
      (Fintype.card (Nat.Partition n) : ℤ) - 4 * n + 7 - (-1) ^ n := by
  classical
  let IsMaxBoth (p : Nat.Partition n) : Prop := IsMaxTop p ∧ IsMaxTop (conj p)
  -- Show Quotient (thetaN hn) ≃ {p // IsMaxBoth p}
  have hex : ∀ p : Nat.Partition n, ∃ q : Nat.Partition n, thetaN hn p q ∧ IsMaxBoth q := by
    intro p
    by_cases hp : IsMaxTop p
    · by_cases hpc : IsMaxTop (conj p)
      · exact ⟨p, (thetaN hn).refl p, ⟨hp, hpc⟩⟩
      · rcases exists_isMaxTop_phiTop_eq hn (conj p) with ⟨q', hphi', hq'⟩
        have hq'2 : n - 3 ≤ pref q' 2 := by
          have hnm : IsNonMaxTop (conj p) := Classical.not_not.mp hpc
          have hcp2 := pref_two_ge_of_isNonMaxTop hnm
          rw [phiTop_eq_iff] at hphi'
          have := hphi'.1.2.1; have := hphi'.2.2.1; omega
        have hq_max : IsMaxTop (conj q') := fun hbad => by
          have := pref_two_ge_of_isNonMaxTop hbad
          have := pref_conj_two_le_eight_of_pref_two_ge q' hq'2
          omega
        refine ⟨conj q', Or.inr ?_, ⟨hq_max, by simpa [conj_conj] using hq'⟩⟩
        change phiTop (conj p) = phiTop (conj (conj q'))
        rwa [conj_conj]
    · rcases exists_isMaxTop_phiTop_eq hn p with ⟨q, hphi, hq⟩
      have hq2 : n - 3 ≤ pref q 2 := by
        have hnm : IsNonMaxTop p := Classical.not_not.mp hp
        have hp2 := pref_two_ge_of_isNonMaxTop hnm
        rw [phiTop_eq_iff] at hphi
        have := hphi.1.2.1; have := hphi.2.2.1; omega
      have hqc_max : IsMaxTop (conj q) := fun hbad => by
        have := pref_two_ge_of_isNonMaxTop hbad
        have := pref_conj_two_le_eight_of_pref_two_ge q hq2
        omega
      exact ⟨q, Or.inl hphi, ⟨hq, hqc_max⟩⟩
  have huniq : ∀ p q : Nat.Partition n, thetaN hn p q → IsMaxBoth p → IsMaxBoth q → p = q := by
    intro p q hpq hp hq
    rcases hpq with h | h
    · exact eq_of_phiTop_eq_of_isMaxTop hn h hp.1 hq.1
    · have := eq_of_phiTop_eq_of_isMaxTop hn h hp.2 hq.2
      have := congr_arg conj this
      simpa [conj_conj] using this
  have hq_card : Nat.card (Quotient (thetaN hn)) = Nat.card {p : Nat.Partition n // IsMaxBoth p} := by
    apply Nat.card_congr
    refine
      { toFun := Quotient.lift (fun p => ⟨(hex p).choose, (hex p).choose_spec.2⟩)
          (fun a b hab => Subtype.ext (huniq _ _
            ((thetaN hn).trans ((thetaN hn).symm (hex a).choose_spec.1)
              ((thetaN hn).trans hab (hex b).choose_spec.1))
            (hex a).choose_spec.2 (hex b).choose_spec.2))
        invFun := fun x => Quotient.mk (thetaN hn) x.1
        left_inv := fun q => by
          induction q using Quotient.ind with
          | _ p => exact Quotient.sound ((thetaN hn).symm (hex p).choose_spec.1)
        right_inv := fun x => Subtype.ext (huniq _ _ ((thetaN hn).symm (hex x.1).choose_spec.1)
          (hex x.1).choose_spec.2 x.2) }
  -- Partition all of Nat.Partition n into IsMaxBoth ⊕ IsNonMaxTop ⊕ IsNonMaxTop(conj)
  have hdisj : ∀ p : Nat.Partition n, ¬ (IsNonMaxTop p ∧ IsNonMaxTop (conj p)) := by
    rintro p ⟨h1, h2⟩
    have := pref_two_ge_of_isNonMaxTop h1
    have := pref_two_ge_of_isNonMaxTop h2
    have := pref_conj_two_le_eight_of_pref_two_ge p (by omega)
    omega
  have hconj_card : Nat.card {p : Nat.Partition n // IsNonMaxTop (conj p)} =
      Nat.card {p : Nat.Partition n // IsNonMaxTop p} := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨conj x.1, x.2⟩
        invFun := fun x => ⟨conj x.1, by simpa [conj_conj] using x.2⟩
        left_inv := fun x => Subtype.ext (conj_conj x.1)
        right_inv := fun x => Subtype.ext (conj_conj x.1) }
  have hsum_card : Nat.card {p : Nat.Partition n // IsMaxBoth p} +
      Nat.card {p : Nat.Partition n // IsNonMaxTop p} +
      Nat.card {p : Nat.Partition n // IsNonMaxTop (conj p)} =
      Fintype.card (Nat.Partition n) := by
    have heq : Nat.Partition n ≃
        ({p : Nat.Partition n // IsMaxBoth p} ⊕
         {p : Nat.Partition n // IsNonMaxTop p} ⊕
         {p : Nat.Partition n // IsNonMaxTop (conj p)}) :=
      { toFun := fun p =>
          if h1 : IsNonMaxTop p then Sum.inr (Sum.inl ⟨p, h1⟩)
          else if h2 : IsNonMaxTop (conj p) then Sum.inr (Sum.inr ⟨p, h2⟩)
          else Sum.inl ⟨p, ⟨h1, h2⟩⟩
        invFun := fun s =>
          match s with
          | Sum.inl x => x.1
          | Sum.inr (Sum.inl x) => x.1
          | Sum.inr (Sum.inr x) => x.1
        left_inv := fun p => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with ⟨p, h1, h2⟩ | ⟨⟨p, h1⟩ | ⟨p, h2⟩⟩
          · dsimp only; rw [dif_neg h1, dif_neg h2]
          · dsimp only; rw [dif_pos h1]
          · dsimp only; rw [dif_neg (fun h1 => hdisj p ⟨h1, h2⟩), dif_pos h2] }
    have hc := Nat.card_congr heq
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum] at hc ⊢
    omega
  rw [hq_card]
  have h1 := card_isNonMaxTop hn
  rw [hconj_card] at hsum_card
  have hpow : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) % 2 = 0 := by omega
      rw [if_pos this, ← two_mul, pow_mul]; norm_num
    · have : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [if_neg this, pow_add, pow_mul]; norm_num
  rw [hpow]
  split_ifs at h1 ⊢ <;> omega

/-- At least 12 distinct classes in `Quotient (thetaN hn)` for `n ≥ 13`. -/
lemma twelve_le_card_quotient_thetaN {n : ℕ} (hn : 13 ≤ n) :
    12 ≤ Nat.card (Quotient (thetaN hn)) := by
  let w : Fin 12 → Nat.Partition n := fun i =>
    match i with
    | 0  => ofList [n] (by simp) (by simp)
    | 1  => mkPart [] n (by simp) (by simp) (by simp)
    | 2  => ofList [n - 7, 3, 2, 1, 1]       (by simp; omega) (by simp; omega)
    | 3  => ofList [n - 7, 2, 2, 2, 1]       (by simp; omega) (by simp; omega)
    | 4  => ofList [n - 7, 3, 1, 1, 1, 1]    (by simp; omega) (by simp; omega)
    | 5  => ofList [n - 7, 2, 2, 1, 1, 1]    (by simp; omega) (by simp; omega)
    | 6  => ofList [n - 7, 2, 1, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
    | 7  => ofList [n - 7, 1, 1, 1, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
    | 8  => ofList [n - 6, 2, 2, 2]          (by simp; omega) (by simp; omega)
    | 9  => ofList [n - 6, 2, 2, 1, 1]       (by simp; omega) (by simp; omega)
    | 10 => ofList [n - 6, 2, 1, 1, 1, 1]    (by simp; omega) (by simp; omega)
    | 11 => ofList [n - 6, 1, 1, 1, 1, 1, 1] (by simp; omega) (by simp; omega)
  have h12 : ∀ i j : Fin 12, thetaN hn (w i) (w j) → i = j := by
    -- Compute (pref (w i) 1, pref (w i) 2, pref (w i) 3, pref (w i) 4)
    have hp : ∀ i : Fin 12, (pref (w i) 1, pref (w i) 2, pref (w i) 3, pref (w i) 4) =
        match i with
        | 0  => (n,     n,     n,     n)
        | 1  => (1,     2,     3,     4)
        | 2  => (n - 7, n - 4, n - 2, n - 1)
        | 3  => (n - 7, n - 5, n - 3, n - 1)
        | 4  => (n - 7, n - 4, n - 3, n - 2)
        | 5  => (n - 7, n - 5, n - 3, n - 2)
        | 6  => (n - 7, n - 5, n - 4, n - 3)
        | 7  => (n - 7, n - 6, n - 5, n - 4)
        | 8  => (n - 6, n - 4, n - 2, n)
        | 9  => (n - 6, n - 4, n - 2, n - 1)
        | 10 => (n - 6, n - 4, n - 3, n - 2)
        | 11 => (n - 6, n - 5, n - 4, n - 3) := by
      intro i
      fin_cases i
      · dsimp only [w]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq]; exact ⟨by simp, by simp, by simp, by simp⟩
      · dsimp only [w]; simp only [pref_mkPart, List.length_nil, List.sum_nil, Prod.mk.injEq]; exact ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      all_goals
        (dsimp only [w]; simp only [pref_ofList_eq_sum_take, Prod.mk.injEq];
         exact ⟨by simp <;> omega, by simp <;> omega, by simp <;> omega, by simp <;> omega⟩)
    let inv12 : ℕ × ℕ × ℕ × ℕ → Fin 12 := fun t =>
      match n - t.1, n - t.2.1, n - t.2.2.1, n - t.2.2.2 with
      | 0, 0, 0, 0 => 0
      | 7, 4, 2, 1 => 2
      | 7, 5, 3, 1 => 3
      | 7, 4, 3, 2 => 4
      | 7, 5, 3, 2 => 5
      | 7, 5, 4, 3 => 6
      | 7, 6, 5, 4 => 7
      | 6, 4, 2, 0 => 8
      | 6, 4, 2, 1 => 9
      | 6, 4, 3, 2 => 10
      | 6, 5, 4, 3 => 11
      | _, _, _, _ => 1
    have hinv12 : ∀ i : Fin 12, inv12 (pref (w i) 1, pref (w i) 2, pref (w i) 3, pref (w i) 4) = i := by
      intro i; rw [hp i]
      have e0 : n - n = 0 := Nat.sub_self n
      have e1 : n - (n - 1) = 1 := by omega
      have e2 : n - (n - 2) = 2 := by omega
      have e3 : n - (n - 3) = 3 := by omega
      have e4 : n - (n - 4) = 4 := by omega
      have e5 : n - (n - 5) = 5 := by omega
      have e6 : n - (n - 6) = 6 := by omega
      have e7 : n - (n - 7) = 7 := by omega
      fin_cases i
      · dsimp only [inv12]; simp only [e0]; rfl
      · dsimp only [inv12]
        have h1 : n - 1 ≠ 0 ∧ n - 1 ≠ 6 ∧ n - 1 ≠ 7 := by omega
        split <;> first | rfl | omega
      all_goals
        (dsimp only [inv12]; simp only [e0, e1, e2, e3, e4, e5, e6, e7]; rfl)
    -- For i ≥ 2, pref (w i) 2 ≤ n - 4 < n - 3 AND pref (conj (w i)) 2 ≤ 9 < n - 3!
    have hconj2 : ∀ i : Fin 12, 2 ≤ i.1 → pref (conj (w i)) 2 ≤ 9 := by
      intro i hi
      -- pref (conj p) 2 = col p 1 + col p 2 = ∑_{k < n} min (row p k) 2
      have hlen : ∀ (L : List ℕ) (ha : L.Pairwise (· ≥ ·)) (hs : L.sum = n),
          pref (conj (ofList L ha hs)) 2 ≤ (L.map (fun x => min x 2)).sum := by
        intro L ha hs
        rw [pref_conj_eq_sum_min]
        simp_rw [row_ofList]
        have hgen : ∀ (M : List ℕ) (m : ℕ), ∑ k ∈ Finset.range m, min (M.getD k 0) 2 ≤
            (M.map (fun x => min x 2)).sum := by
          intro M
          induction M with
          | nil => intro m; simp
          | cons x xs ih =>
            intro m
            cases m with
            | zero => simp
            | succ m' =>
              rw [Finset.sum_range_succ']
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons]
              have := ih m'
              omega
        exact hgen L n
      fin_cases i <;> try (simp at hi)
      all_goals
        (dsimp only [w]; apply le_trans (hlen _ _ _); simp <;> omega)
    intro i j hij
    -- If w i = w j then their 4-tuples agree so i = j
    have heq_imp : w i = w j → i = j := fun heq => by
      have ht : (pref (w i) 1, pref (w i) 2, pref (w i) 3, pref (w i) 4) =
                (pref (w j) 1, pref (w j) 2, pref (w j) 3, pref (w j) 4) := by rw [heq]
      have hi := hinv12 i; have hj := hinv12 j; rw [ht] at hi; rw [← hi, hj]
    apply heq_imp
    -- Show w i and w j have no non-singleton thetaN relation with distinct elements of w
    rcases hij with htop | hbot
    · by_cases hi2 : pref (w i) 2 < n - 3
      · exact eq_of_phiTop_eq_of_pref_two_lt hn htop hi2
      · -- Only i = 0 has pref (w i) 2 ≥ n - 3!
        have hi0 : i = 0 := by
          have hpi := hp i
          fin_cases i
          · rfl
          all_goals
            (simp only [Prod.mk.injEq] at hpi hi2; omega)
        subst hi0
        -- And w 0 = [n] has pref (w 0) 3 = n!
        rw [phiTop_eq_iff] at htop
        have h3 := le_antisymm (htop.1.2.2 3 (by omega)) (htop.2.2.2 3 (by omega))
        have h0 := hp 0; simp only [Prod.mk.injEq] at h0
        have hj0 : j = 0 := by
          have hj := hp j
          fin_cases j
          · rfl
          all_goals
            (simp only [Prod.mk.injEq] at hj h3; omega)
        rw [hj0]
    · by_cases hi2 : pref (conj (w i)) 2 < n - 3
      · have := eq_of_phiTop_eq_of_pref_two_lt hn hbot hi2
        have := congr_arg conj this
        simpa [conj_conj] using this
      · -- Only i = 1 (all 1s) has pref (conj (w i)) 2 ≥ n - 3! (w 0 has conj = [1^n], pref 2 = 2!)
        have hi1 : i = 1 := by
          by_cases h0 : i = 0
          · subst h0
            have h02 : pref (w 0) 2 = n := by have := hp 0; simp at this; omega
            have := pref_conj_two_le_eight_of_pref_two_ge (w 0) (by omega)
            omega
          · by_cases h1 : i = 1
            · exact h1
            · have := hconj2 i (by omega); omega
        subst hi1
        -- conj (w 1) = [n], so phiTop (conj (w 1)) has pref 3 = n, forcing pref (conj (w j)) 3 = n
        -- whereas for j ≠ 1, pref (conj (w j)) 2 < n - 3 so conj (w 1) = conj (w j) impossible!
        have hj1 : j = 1 := by
          by_contra hne
          have hj2 : pref (conj (w j)) 2 < n - 3 := by
            by_cases h0 : j = 0
            · subst h0
              have h02 : pref (w 0) 2 = n := by have := hp 0; simp at this; omega
              have := pref_conj_two_le_eight_of_pref_two_ge (w 0) (by omega)
              omega
            · have := hconj2 j (by omega); omega
          have := eq_of_phiTop_eq_of_pref_two_lt hn hbot.symm hj2
          have := congr_arg conj this
          simp only [conj_conj] at this
          exact hne (heq_imp this.symm).symm
        rw [hj1]
  have hinj : Function.Injective (fun i : Fin 12 => Quotient.mk (thetaN hn) (w i)) :=
    fun i j h => h12 i j (Quotient.exact h)
  have hc := Nat.card_le_card_of_injective _ hinj
  simpa using hc

/-! ### Section 5: `MeetIrr (thetaN hn)` via Brylawski Covers and Uniform Perspectivity -/

def IsCover {n : ℕ} (u v : Nat.Partition n) : Prop :=
  Dom u v ∧ u ≠ v ∧ ∀ w, Dom u w → Dom w v → w = u ∨ w = v

def IsTypeH {n : ℕ} (u v : Nat.Partition n) : Prop :=
  ∃ m, 1 ≤ m ∧ pref v m = pref u m + 1 ∧ ∀ k, k ≠ m → pref v k = pref u k

lemma exists_cover_of_gt {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)}
    (hθ : IsCong θ) (hle : ∀ a b, thetaN hn a b → θ a b) (hne : θ ≠ thetaN hn) :
    ∃ u v : Nat.Partition n, IsCover u v ∧ θ u v ∧ ¬ thetaN hn u v := by
  have hex_ab : ∃ a b : Nat.Partition n, θ a b ∧ ¬ thetaN hn a b := by
    by_contra hall
    push_neg at hall
    apply hne
    ext a b
    exact ⟨fun h => hall a b h, fun h => hle a b h⟩
  rcases hex_ab with ⟨a, b, hab_θ, hab_not⟩
  set x0 := meet a b
  set y0 := join a b
  have hdom0 : Dom x0 y0 := dom_trans (isMeet_meet a b).1 (isJoin_join a b).1
  have hθ0 : θ x0 y0 := by
    have s1 := ((isCong_iff θ).mp hθ a b a hab_θ).2
    rw [meet_eq_left (dom_refl a), meet_comm b a] at s1
    have s2 := ((isCong_iff θ).mp hθ a b b hab_θ).1
    rw [join_eq_left (dom_refl b)] at s2
    exact θ.trans (θ.symm s1) (θ.trans hab_θ (θ.symm s2))
  have hnot0 : ¬ thetaN hn x0 y0 := fun h =>
    hab_not (cong_convex_pair (isCong_thetaN hn) (isMeet_meet a b).1 (isJoin_join a b).1
      (isMeet_meet a b).2.1 (isJoin_join a b).2.1 h)
  -- Strong induction on gap D(x, y) = ∑ k < n + 1, (pref y k - pref x k)
  let gap (x y : Nat.Partition n) : ℕ := ∑ k ∈ Finset.range (n + 1), (pref y k - pref x k)
  have hgap_lt : ∀ x z y : Nat.Partition n, Dom x z → Dom z y → z ≠ x → z ≠ y →
      gap x z < gap x y ∧ gap z y < gap x y := by
    intro x z y hxz hzy hzx hzy_ne
    have hsplit : gap x z + gap z y = gap x y := by
      unfold gap
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have h1 := hxz k; have h2 := hzy k
      change pref x k ≤ pref z k at h1
      change pref z k ≤ pref y k at h2
      omega
    have hpos1 : 0 < gap x z := by
      by_contra h0
      have hsum0 : gap x z = 0 := by omega
      apply hzx
      apply ext_of_pref
      intro k
      by_cases hk : k ≤ n
      · have := Finset.sum_eq_zero_iff.mp hsum0 k (Finset.mem_range.mpr (by omega))
        have h1 := hxz k; change pref x k ≤ pref z k at h1; omega
      · rw [pref_eq_n_of_ge z (by omega), pref_eq_n_of_ge x (by omega)]
    have hpos2 : 0 < gap z y := by
      by_contra h0
      have hsum0 : gap z y = 0 := by omega
      apply hzy_ne
      apply ext_of_pref
      intro k
      by_cases hk : k ≤ n
      · have := Finset.sum_eq_zero_iff.mp hsum0 k (Finset.mem_range.mpr (by omega))
        have h2 := hzy k; change pref z k ≤ pref y k at h2; omega
      · rw [pref_eq_n_of_ge z (by omega), pref_eq_n_of_ge y (by omega)]
    omega
  have hind : ∀ d : ℕ, ∀ x y : Nat.Partition n, gap x y = d →
      Dom x y → θ x y → ¬ thetaN hn x y →
      ∃ u v : Nat.Partition n, IsCover u v ∧ θ u v ∧ ¬ thetaN hn u v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x y hd hxy hθxy hnotxy
      have hne_xy : x ≠ y := fun h => hnotxy (h ▸ (thetaN hn).refl x)
      by_cases hcov : ∀ w, Dom x w → Dom w y → w = x ∨ w = y
      · exact ⟨x, y, ⟨hxy, hne_xy, hcov⟩, hθxy, hnotxy⟩
      · push_neg at hcov
        rcases hcov with ⟨z, hxz, hzy, hzx, hzy_ne⟩
        have hlt := hgap_lt x z y hxz hzy hzx hzy_ne
        have hθxz : θ x z := cong_convex hθ hxz hzy hθxy
        have hθzy : θ z y := θ.trans (θ.symm hθxz) hθxy
        by_cases h1 : thetaN hn x z
        · have h2 : ¬ thetaN hn z y := fun h2 => hnotxy ((thetaN hn).trans h1 h2)
          exact ih (gap z y) (by omega) z y rfl hzy hθzy h2
        · exact ih (gap x z) (by omega) x z rfl hxz hθxz h1
  exact hind (gap x0 y0) x0 y0 rfl hdom0 hθ0 hnot0

/-- Move 1 box from row `l` up to row `i` (`i < l`). -/
def moveBox {n : ℕ} (u : Nat.Partition n) (i l : ℕ) (hil : i < l)
    (hi : i = 0 ∨ row u i + 1 ≤ row u (i - 1))
    (hl : row u (l + 1) < row u l) : Nat.Partition n :=
  ofFun (fun k => if k = i then row u i + 1 else if k = l then row u l - 1 else row u k)
    (by
      have hstep : ∀ k,
          (if k + 1 = i then row u i + 1 else if k + 1 = l then row u l - 1 else row u (k + 1)) ≤
          (if k = i then row u i + 1 else if k = l then row u l - 1 else row u k) := by
        intro k
        have ha := row_anti u (show k ≤ k + 1 by omega)
        by_cases h1 : k + 1 = i
        · have hne1 : k ≠ i := by omega
          have hne2 : k ≠ l := by omega
          simp only [h1, hne1, hne2, ↓reduceIte]
          rcases hi with rfl | hi'
          · omega
          · have hk : k = i - 1 := by omega
            rw [hk]; exact hi'
        · by_cases h2 : k + 1 = l
          · have hne2 : k ≠ l := by omega
            have hli : l ≠ i := by omega
            simp only [h1, h2, hne2, hli, ↓reduceIte]
            by_cases h3 : k = i
            · simp only [h3, ↓reduceIte]
              have := row_anti u (le_of_lt hil); omega
            · simp only [h3, ↓reduceIte]
              have := row_anti u (show k ≤ l by omega); omega
          · simp only [h1, h2, ↓reduceIte]
            by_cases h3 : k = i
            · simp only [h3, ↓reduceIte]; subst h3; omega
            · by_cases h4 : k = l
              · have hli : l ≠ i := by omega
                simp only [h3, h4, hli, ↓reduceIte]; subst h4; omega
              · simp only [h3, h4, ↓reduceIte]; exact ha
      intro a b hab
      have hdiff : ∀ d k,
          (if k + d = i then row u i + 1 else if k + d = l then row u l - 1 else row u (k + d)) ≤
          (if k = i then row u i + 1 else if k = l then row u l - 1 else row u k) := by
        intro d
        induction d with
        | zero => intro k; simp
        | succ d ih =>
          intro k
          have h1 := hstep (k + d)
          have h2 := ih k
          have heq : k + (d + 1) = k + d + 1 := by omega
          simp only [heq]
          omega
      have h' := hdiff (b - a) a
      have heq : a + (b - a) = b := Nat.add_sub_of_le hab
      rwa [heq] at h')
    (by
      have hln : l < n := by
        by_contra hge
        have := row_eq_zero_of_ge u (show n ≤ l by omega)
        omega
      have hin : i < n := by omega
      have h1 : ∀ k ∈ Finset.range n,
          (if k = i then row u i + 1 else if k = l then row u l - 1 else row u k) +
          (if k = l then 1 else 0) = row u k + (if k = i then 1 else 0) := by
        intro k _
        split_ifs <;> subst_vars <;> omega
      have hsum := Finset.sum_congr rfl h1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
      have hi_sum : ∑ k ∈ Finset.range n, (if k = i then 1 else 0) = 1 := by
        simp [Finset.mem_range.mpr hin]
      have hl_sum : ∑ k ∈ Finset.range n, (if k = l then 1 else 0) = 1 := by
        simp [Finset.mem_range.mpr hln]
      have hu_sum : ∑ k ∈ Finset.range n, row u k = n := pref_n_eq u
      omega)

lemma row_moveBox {n : ℕ} (u : Nat.Partition n) (i l : ℕ) (hil : i < l)
    (hi : i = 0 ∨ row u i + 1 ≤ row u (i - 1)) (hl : row u (l + 1) < row u l) (k : ℕ) :
    row (moveBox u i l hil hi hl) k =
      if k = i then row u i + 1 else if k = l then row u l - 1 else row u k := by
  have hln : l < n := by
    by_contra hge
    have := row_eq_zero_of_ge u (show n ≤ l by omega)
    omega
  unfold moveBox
  rw [row_ofFun]
  by_cases hkn : k < n
  · rw [if_pos hkn]
  · rw [if_neg hkn]
    have hge : n ≤ k := by omega
    rw [if_neg (by omega), if_neg (by omega), row_eq_zero_of_ge u hge]

lemma pref_moveBox {n : ℕ} (u : Nat.Partition n) (i l : ℕ) (hil : i < l)
    (hi : i = 0 ∨ row u i + 1 ≤ row u (i - 1)) (hl : row u (l + 1) < row u l) (k : ℕ) :
    pref (moveBox u i l hil hi hl) k =
      if i + 1 ≤ k ∧ k ≤ l then pref u k + 1 else pref u k := by
  induction k with
  | zero => simp [pref_zero]
  | succ k ih =>
    rw [pref_succ, pref_succ, ih, row_moveBox]
    split_ifs <;> subst_vars <;> omega

/-- Brylawski's cover theorem: every cover `u ≺ v` is either Type H or conjugate of Type H. -/
lemma cover_typeH_or_typeV {n : ℕ} {u v : Nat.Partition n} (hcov : IsCover u v) :
    IsTypeH u v ∨ IsTypeH (conj v) (conj u) := by
  classical
  rcases hcov with ⟨hdom, hne, hmin⟩
  have hex_lt : ∃ k, pref u k < pref v k := by
    by_contra hall
    push_neg at hall
    exact hne (ext_of_pref (fun k => le_antisymm (hdom k) (hall k)))
  set m0 := Nat.find hex_lt
  have hm0_lt : pref u m0 < pref v m0 := Nat.find_spec hex_lt
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0
    have hm0 : m0 = 0 := by omega
    rw [hm0, pref_zero, pref_zero] at hm0_lt
    omega
  set i := m0 - 1
  have hm0_eq : m0 = i + 1 := by omega
  have hpre_eq : ∀ k ≤ i, pref u k = pref v k := fun k hk =>
    le_antisymm (hdom k) (le_of_not_gt (Nat.find_min hex_lt (show k < m0 by omega)))
  have hi_cond : i = 0 ∨ row u i + 1 ≤ row u (i - 1) := by
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      have e1 := hpre_eq i (le_rfl)
      have e2 := hpre_eq (i - 1) (by omega)
      have hu_i : pref u (i + 1) = pref u i + row u i := pref_succ u i
      have hv_i : pref v (i + 1) = pref v i + row v i := pref_succ v i
      have hu_p : pref u i = pref u (i - 1) + row u (i - 1) := by
        have h := pref_succ u (i - 1); rw [show i - 1 + 1 = i by omega] at h; exact h
      have hv_p : pref v i = pref v (i - 1) + row v (i - 1) := by
        have h := pref_succ v (i - 1); rw [show i - 1 + 1 = i by omega] at h; exact h
      have ha_v : row v i ≤ row v (i - 1) := row_anti v (by omega)
      rw [hm0_eq] at hm0_lt
      omega
  have hex_end : ∃ k, i < k ∧ pref u k = pref v k := by
    have hin : i < n := by
      by_contra hge
      rw [hm0_eq, pref_eq_n_of_ge u (by omega), pref_eq_n_of_ge v (by omega)] at hm0_lt
      omega
    exact ⟨n, hin, by rw [pref_n_eq, pref_n_eq]⟩
  set kend := Nat.find hex_end
  have hkend_spec : i < kend ∧ pref u kend = pref v kend := Nat.find_spec hex_end
  have hkend_ge : i + 2 ≤ kend := by
    by_contra hlt
    have heq : kend = i + 1 := by omega
    have h1 := hkend_spec.2
    rw [heq, ← hm0_eq] at h1
    omega
  set l := kend - 1
  have hkend_eq : kend = l + 1 := by omega
  have hil : i < l := by omega
  have hmid_lt : ∀ t, i + 1 ≤ t → t ≤ l → pref u t < pref v t := by
    intro t ht1 ht2
    have hlt_kend : t < kend := by omega
    have hnot := Nat.find_min hex_end hlt_kend
    have hle := hdom t
    change pref u t ≤ pref v t at hle
    have hne_t : pref u t ≠ pref v t := fun heq => hnot ⟨by omega, heq⟩
    omega
  have hl_cond : row u (l + 1) < row u l := by
    have hlt_l := hmid_lt l (by omega) (le_rfl)
    have heq_l1 : pref u (l + 1) = pref v (l + 1) := hkend_eq ▸ hkend_spec.2
    have hle_l2 : pref u (l + 2) ≤ pref v (l + 2) := hdom (l + 2)
    have hu1 := pref_succ u l; have hv1 := pref_succ v l
    have hu2 : pref u (l + 2) = pref u (l + 1) + row u (l + 1) := pref_succ u (l + 1)
    have hv2 : pref v (l + 2) = pref v (l + 1) + row v (l + 1) := pref_succ v (l + 1)
    have hav := row_anti v (show l ≤ l + 1 by omega)
    omega
  -- Construct w = moveBox u i l; since u < w ≤ v and IsCover u v, we get w = v!
  let w := moveBox u i l hil hi_cond hl_cond
  have huw : Dom u w := fun k => by
    change pref u k ≤ pref w k; rw [pref_moveBox]; split_ifs <;> omega
  have hwv : Dom w v := fun k => by
    change pref w k ≤ pref v k; rw [pref_moveBox]
    split_ifs with h
    · have := hmid_lt k h.1 h.2; omega
    · exact hdom k
  have hwu : w ≠ u := fun heq => by
    have := congr_arg (fun p => pref p (i + 1)) heq
    rw [pref_moveBox] at this
    simp [show i + 1 ≤ l by omega] at this
  have hwv_eq : w = v := (hmin w huw hwv).resolve_left hwu
  by_cases hli : l = i + 1
  · left
    refine ⟨i + 1, by omega, ?_, ?_⟩
    · rw [← hwv_eq, pref_moveBox]; simp [hli]
    · intro k hk
      rw [← hwv_eq, pref_moveBox]
      rw [if_neg (by omega)]
  · -- l ≥ i + 2: show all rows row u t (i ≤ t ≤ l) are equal!
    right
    have heq_rows : ∀ t, i ≤ t → t ≤ l → row u t = row u i := by
      have hrl : row u l = row u i := by
        by_contra hne_rl
        have hlt_rl : row u l < row u i := lt_of_le_of_ne (row_anti u (le_of_lt hil)) hne_rl
        have hex_drop : ∃ r, i ≤ r ∧ row u (r + 1) < row u i := by
          have hex_k : ∃ k, i < k ∧ row u k < row u i := ⟨l, hil, hlt_rl⟩
          set k0 := Nat.find hex_k
          have hk0 : i < k0 ∧ row u k0 < row u i := Nat.find_spec hex_k
          refine ⟨k0 - 1, by omega, ?_⟩
          rw [show k0 - 1 + 1 = k0 by omega]
          exact hk0.2
        set r := Nat.find hex_drop
        have hr_spec : i ≤ r ∧ row u (r + 1) < row u i := Nat.find_spec hex_drop
        have hr_lt_l : r < l := by
          by_contra hge
          have h1 := Nat.find_min hex_drop (show l - 1 < r by omega)
          have h2 : l - 1 + 1 = l := by omega
          exact h1 ⟨by omega, by rwa [h2]⟩
        have hr_eq : row u r = row u i := by
          by_cases hri : r = i
          · rw [hri]
          · have hmin_r := Nat.find_min hex_drop (show r - 1 < r by omega)
            have hle := row_anti u (show i ≤ r by omega)
            have heq : r - 1 + 1 = r := by omega
            by_contra hne'
            exact hmin_r ⟨by omega, by rw [heq]; omega⟩
        by_cases hri : r = i
        · have hi1_cond : i + 1 = 0 ∨ row u (i + 1) + 1 ≤ row u (i + 1 - 1) := by
            right; simp only [Nat.add_sub_cancel]; rw [hri] at hr_spec; omega
          let w' := moveBox u (i + 1) l (by omega) hi1_cond hl_cond
          have huw' : Dom u w' := fun k => by
            change pref u k ≤ pref w' k; rw [pref_moveBox]; split_ifs <;> omega
          have hw'v : Dom w' v := fun k => by
            change pref w' k ≤ pref v k; rw [← hwv_eq, pref_moveBox, pref_moveBox]
            split_ifs <;> omega
          rcases hmin w' huw' hw'v with heq | heq
          · have := congr_arg (fun p => pref p l) heq
            rw [pref_moveBox] at this
            simp [show i + 1 + 1 ≤ l by omega] at this
          · have := congr_arg (fun p => pref p (i + 1)) heq
            rw [← hwv_eq, pref_moveBox, pref_moveBox] at this
            rw [if_neg (by omega), if_pos (by omega)] at this; omega
        · let w' := moveBox u i r (by omega) hi_cond (by omega)
          have huw' : Dom u w' := fun k => by
            change pref u k ≤ pref w' k; rw [pref_moveBox]; split_ifs <;> omega
          have hw'v : Dom w' v := fun k => by
            change pref w' k ≤ pref v k; rw [← hwv_eq, pref_moveBox, pref_moveBox]
            split_ifs <;> omega
          rcases hmin w' huw' hw'v with heq | heq
          · have := congr_arg (fun p => pref p (i + 1)) heq
            rw [pref_moveBox] at this
            simp [show i + 1 ≤ r by omega] at this
          · have := congr_arg (fun p => pref p l) heq
            rw [← hwv_eq, pref_moveBox, pref_moveBox] at this
            rw [if_neg (by omega), if_pos (by omega)] at this; omega
      intro t ht1 ht2
      have h1 := row_anti u ht1
      have h2 := row_anti u ht2
      omega
    -- Now c = row u i = row u l ≥ 1, and v = moveBox u i l
    set c := row u i
    have hc_pos : 1 ≤ c := by have := heq_rows l (le_of_lt hil) (le_rfl); omega
    have hrow_v : ∀ t, row v t = if t = i then c + 1 else if t = l then c - 1 else row u t := fun t => by
      rw [← hwv_eq, row_moveBox]
      have := heq_rows l (le_of_lt hil) (le_rfl)
      split_ifs <;> omega
    have hln : l < n := by
      by_contra hge
      have := row_eq_zero_of_ge u (show n ≤ l by omega)
      omega
    have hcol_diff : ∀ j, 1 ≤ j →
        col u j = if j = c then col v j + 1 else if j = c + 1 then col v j - 1 else col v j := by
      intro j hj
      rw [col_eq_card_row u hj, col_eq_card_row v hj]
      have hrl : row u l = c := heq_rows l (le_of_lt hil) (le_rfl)
      by_cases hjc : j = c
      · subst hjc
        simp only [↓reduceIte]
        have heq_set : (Finset.range n).filter (fun t => c ≤ row u t) =
            insert l ((Finset.range n).filter (fun t => c ≤ row v t)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hrow_v]
          constructor
          · rintro ⟨htn, hct⟩
            by_cases htl : t = l
            · exact Or.inl htl
            · right; refine ⟨htn, ?_⟩; split_ifs <;> subst_vars <;> omega
          · rintro (rfl | ⟨htn, hct⟩)
            · exact ⟨hln, by omega⟩
            · refine ⟨htn, ?_⟩; split_ifs at hct <;> subst_vars <;> omega
        have hl_not : l ∉ (Finset.range n).filter (fun t => c ≤ row v t) := by
          simp only [Finset.mem_filter, hrow_v]
          have : l ≠ i := by omega
          simp [this]; omega
        rw [heq_set, Finset.card_insert_of_notMem hl_not]
      · by_cases hjc1 : j = c + 1
        · subst hjc1
          have hne' : ¬ (c + 1 = c) := by omega
          simp only [hne', ↓reduceIte]
          have heq_set : (Finset.range n).filter (fun t => c + 1 ≤ row v t) =
              insert i ((Finset.range n).filter (fun t => c + 1 ≤ row u t)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hrow_v]
            constructor
            · rintro ⟨htn, hct⟩
              by_cases hti : t = i
              · exact Or.inl hti
              · right; refine ⟨htn, ?_⟩; split_ifs at hct <;> subst_vars <;> omega
            · rintro (rfl | ⟨htn, hct⟩)
              · exact ⟨by omega, by simp⟩
              · refine ⟨htn, ?_⟩; split_ifs <;> subst_vars <;> omega
          have hi_not : i ∉ (Finset.range n).filter (fun t => c + 1 ≤ row u t) := by
            simp only [Finset.mem_filter]; omega
          rw [heq_set, Finset.card_insert_of_notMem hi_not]
          omega
        · simp only [hjc, hjc1, ↓reduceIte]
          congr 1; ext t
          simp only [Finset.mem_filter, hrow_v]
          constructor <;> (rintro ⟨htn, hjt⟩; refine ⟨htn, ?_⟩; split_ifs at * <;> subst_vars <;> omega)
    have hcol_c1_pos : 1 ≤ col v (c + 1) := by
      rw [col_eq_card_row v (by omega)]
      have hi_mem : i ∈ (Finset.range n).filter (fun t => c + 1 ≤ row v t) := by
        simp only [Finset.mem_filter, Finset.mem_range, hrow_v]; exact ⟨by omega, by simp⟩
      exact Finset.card_pos.mpr ⟨i, hi_mem⟩
    have hpref_conj : ∀ k, pref (conj u) k = if k = c then pref (conj v) k + 1 else pref (conj v) k := by
      intro k
      induction k with
      | zero => simp [pref_zero]; omega
      | succ k ih =>
        rw [pref_succ, pref_succ, ih, row_conj, row_conj, hcol_diff (k + 1) (by omega)]
        by_cases hkc : k = c
        · rw [if_pos hkc, hkc, if_neg (by omega), if_pos rfl, if_neg (by omega)]
          omega
        · rw [if_neg hkc]
          by_cases hk1c : k + 1 = c
          · rw [if_pos hk1c, if_pos hk1c]; omega
          · rw [if_neg hk1c, if_neg hk1c, if_neg (by omega)]
    refine ⟨c, hc_pos, ?_, ?_⟩
    · rw [hpref_conj c]; simp
    · intro k hk; rw [hpref_conj k]; simp [hk]

/-! ### Uniform Perspectivity Reduction to `e1` -/

def e1 {n : ℕ} (hn : 13 ≤ n) : Nat.Partition n × Nat.Partition n :=
  (mkPart [5, 3, 2] (n - 10) (by simp) (by simp) (by simp; omega),
   mkPart [5, 4]    (n - 9)  (by simp) (by simp) (by simp; omega))

def e0 {n : ℕ} (hn : 13 ≤ n) : Nat.Partition n × Nat.Partition n :=
  (ofList [n - 7, 2, 2, 2, 1] (by simp; omega) (by simp; omega),
   ofList [n - 7, 3, 2, 1, 1] (by simp; omega) (by simp; omega))

def partP {n : ℕ} (b : ℕ) (hb1 : 6 ≤ b) (hb2 : b ≤ n - 6) : Nat.Partition n × Nat.Partition n :=
  (mkPart [b, 2, 2, 2] (n - b - 6) (by simp; omega) (by simp; omega) (by simp; omega),
   mkPart [b, 3, 2]    (n - b - 5) (by simp; omega) (by simp; omega) (by simp; omega))

def partC {n : ℕ} (a : ℕ) (ha1 : 4 ≤ a) (ha2 : a ≤ n - 5) : Nat.Partition n × Nat.Partition n :=
  (mkPart [a, 3, 2] (n - a - 5) (by simp; omega) (by simp; omega) (by simp; omega),
   mkPart [a, 4]    (n - a - 4) (by simp; omega) (by simp; omega) (by simp; omega))

def partH1 {n : ℕ} (t : ℕ) (ht1 : 3 ≤ t) (ht2 : t ≤ n - 2) : Nat.Partition n × Nat.Partition n :=
  (mkPart [t, 2] (n - t - 2) (by simp; omega) (by simp; omega) (by simp; omega),
   mkPart [t + 1] (n - t - 1) (by simp) (by simp) (by simp; omega))

lemma col_mkPart_eq {n : ℕ} (L : List ℕ) (k : ℕ)
    (hanti : L.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum + k = n)
    {j : ℕ} (hj : 1 ≤ j) :
    col (mkPart L k hanti hpos hsum) j =
      if j = 1 then L.length + k else (L.filter (fun x => decide (j ≤ x))).length := by
  rw [col_eq_card_row _ hj]
  have hlen : L.length + k ≤ n := by
    have hL : L.length ≤ L.sum := by
      clear hanti hsum
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.sum_cons]
        have hx := hpos x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
        omega
    omega
  by_cases hj1 : j = 1
  · subst hj1
    simp only [↓reduceIte]
    have heq : (Finset.range n).filter (fun i => 1 ≤ row (mkPart L k hanti hpos hsum) i) =
        Finset.range (L.length + k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, row_mkPart]
      constructor
      · rintro ⟨_, h1⟩
        split_ifs at h1 <;> omega
      · intro hi
        refine ⟨by omega, ?_⟩
        by_cases h1 : i < L.length
        · rw [if_pos h1, List.getD_eq_getElem _ _ h1]
          exact hpos _ (List.getElem_mem h1)
        · rw [if_neg h1, if_pos hi]
    rw [heq, Finset.card_range]
  · simp only [hj1, ↓reduceIte]
    have hsub : (Finset.range n).filter (fun i => j ≤ row (mkPart L k hanti hpos hsum) i) =
        (Finset.range L.length).filter (fun i => j ≤ L.getD i 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, row_mkPart]
      constructor
      · rintro ⟨_, h1⟩
        split_ifs at h1 with hlt hlt2
        · exact ⟨hlt, h1⟩
        · omega
        · omega
      · rintro ⟨hlt, h1⟩
        refine ⟨by omega, ?_⟩
        rw [if_pos hlt]; exact h1
    rw [hsub]
    have hcard_gen : ∀ M : List ℕ,
        ((Finset.range M.length).filter (fun i => j ≤ M.getD i 0)).card =
        (M.filter (fun x => decide (j ≤ x))).length := by
      intro M
      induction M with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, List.filter_cons, Finset.card_filter, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, ← Finset.card_filter, ih]
        by_cases hxj : j ≤ x
        · simp [hxj, Nat.add_comm]
        · simp [hxj]
    exact hcard_gen L

lemma conj_e1_eq_e0 {n : ℕ} (hn : 13 ≤ n) :
    conj (e1 hn).1 = (e0 hn).2 ∧ conj (e1 hn).2 = (e0 hn).1 := by
  constructor
  · apply ext_of_row
    intro i
    rw [row_conj, e1, e0, col_mkPart_eq _ _ _ _ _ (by omega), row_ofList]
    match i with
    | 0 => simp; omega
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | i + 5 =>
      simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_nil]
      have hne : i + 5 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil]
      have h5 : ¬ (i + 5 + 1 ≤ 5) := by omega
      have h3 : ¬ (i + 5 + 1 ≤ 3) := by omega
      have h2 : ¬ (i + 5 + 1 ≤ 2) := by omega
      simp [h5, h3, h2]
  · apply ext_of_row
    intro i
    rw [row_conj, e1, e0, col_mkPart_eq _ _ _ _ _ (by omega), row_ofList]
    match i with
    | 0 => simp; omega
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | i + 5 =>
      simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_nil]
      have hne : i + 5 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil]
      have h5 : ¬ (i + 5 + 1 ≤ 5) := by omega
      have h4 : ¬ (i + 5 + 1 ≤ 4) := by omega
      simp [h5, h4]

lemma not_thetaN_e1 {n : ℕ} (hn : 13 ≤ n) : ¬ thetaN hn (e1 hn).1 (e1 hn).2 := by
  rintro (htop | hbot)
  · rw [phiTop_eq_iff] at htop
    have h1 := htop.1.2.1; have h2 := htop.2.2.1
    have hp1 : pref (e1 hn).1 2 = 8 := by unfold e1; rw [pref_mkPart]; simp
    have hp2 : pref (e1 hn).2 2 = 9 := by unfold e1; rw [pref_mkPart]; simp
    omega
  · unfold phiBot at hbot
    rw [(conj_e1_eq_e0 hn).1, (conj_e1_eq_e0 hn).2, phiTop_eq_iff] at hbot
    have h1 := hbot.1.2.2 3 (by omega); have h2 := hbot.2.2.2 3 (by omega)
    have hp1 : pref (e0 hn).1 3 = n - 3 := by unfold e0; rw [pref_ofList_eq_sum_take]; simp; omega
    have hp2 : pref (e0 hn).2 3 = n - 2 := by unfold e0; rw [pref_ofList_eq_sum_take]; simp; omega
    omega

lemma cong_meet_step {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (w : Nat.Partition n) {a b a' b' : Nat.Partition n} (hab : θ a b)
    (ha : meet a w = a') (hb : meet b w = b') : θ a' b' := by
  rw [← ha, ← hb]
  exact ((isCong_iff θ).mp hθ a b w hab).2

lemma cong_join_step {n : ℕ} {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (w : Nat.Partition n) {a b a' b' : Nat.Partition n} (hab : θ a b)
    (ha : join a w = a') (hb : join b w = b') : θ a' b' := by
  rw [← ha, ← hb]
  exact ((isCong_iff θ).mp hθ a b w hab).1

lemma join_eq_of_isJoin {n : ℕ} {a b r : Nat.Partition n}
    (ha : Dom a r) (hb : Dom b r) (hmin : ∀ u, Dom a u → Dom b u → Dom r u) :
    join a b = r :=
  ((isJoin_iff a b r).mp ⟨ha, hb, hmin⟩).symm

lemma meet_eq_of_pref {n : ℕ} {a b r : Nat.Partition n}
    (h : ∀ k, min (pref a k) (pref b k) = pref r k) : meet a b = r :=
  ext_of_pref (fun k => by rw [pref_meet, h k])

/-- Step `P(b) → C(b - 2)` for `7 ≤ b ≤ n - 7`. -/
lemma P_step_to_C {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {b : ℕ} (hb1 : 7 ≤ b) (hb2 : b ≤ n - 7)
    (hP : θ (partP b (by omega) (by omega)).1 (partP b (by omega) (by omega)).2) :
    θ (partC (b - 2) (by omega) (by omega)).1 (partC (b - 2) (by omega) (by omega)).2 := by
  -- Step 1: meet with w1 = [b - 3, 4, 4, 2] + 1^{n - b - 7}
  let w1 : Nat.Partition n := mkPart [b - 3, 4, 4, 2] (n - b - 7) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  let a1 : Nat.Partition n := mkPart [b - 3, 4, 3, 2] (n - b - 6) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  let b1 : Nat.Partition n := mkPart [b - 3, 4, 4]    (n - b - 5) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  have h1 : θ a1 b1 := cong_meet_step hθ w1 hP
    (meet_eq_of_pref (fun k => by
      dsimp only [partP, w1, a1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [partP, w1, b1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
  -- Step 2: join with w2 = [b - 2, 3, 3, 3] + 1^{n - b - 7}
  let w2 : Nat.Partition n := mkPart [b - 2, 3, 3, 3] (n - b - 7) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  let a2 : Nat.Partition n := w2
  let b2 : Nat.Partition n := mkPart [b - 2, 4, 3, 2] (n - b - 7) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  have h2 : θ a2 b2 := cong_join_step hθ w2 h1
    (join_eq_right (fun k => by
      change pref a1 k ≤ pref w2 k; dsimp only [a1, w2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref b1 k ≤ pref b2 k; dsimp only [b1, b2]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun k => by
        change pref w2 k ≤ pref b2 k; dsimp only [w2, b2]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun u hbu hwu k => by
        change pref b2 k ≤ pref u k
        have hb3 := hbu 3; change pref b1 3 ≤ pref u 3 at hb3
        have hw1 := hwu 1; change pref w2 1 ≤ pref u 1 at hw1
        have hw4 := hwu 4; change pref w2 4 ≤ pref u 4 at hw4
        have hc1 := pref_conc1 u
        dsimp only [b1, w2] at hb3 hw1 hw4
        rw [pref_mkPart] at hb3 hw1 hw4
        dsimp only [b2]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hw1 ⊢; omega
        | 2 => simp at hb3 hw1 ⊢; omega
        | 3 => simp at hb3 ⊢; omega
        | 4 => simp at hw4 ⊢; omega
        | k + 5 =>
          have hwk := hwu (k + 5); change pref w2 (k + 5) ≤ pref u (k + 5) at hwk
          dsimp only [w2] at hwk; rw [pref_mkPart] at hwk
          simp at hwk ⊢; omega))
  -- Step 3: meet with w3 = [b + 1] + 1^{n - b - 1}
  let w3 : Nat.Partition n := mkPart [b + 1] (n - b - 1) (by simp) (by simp <;> omega) (by simp <;> omega)
  exact cong_meet_step hθ w3 h2
    (meet_eq_of_pref (fun k => by
      dsimp only [a2, w2, w3, partC]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b2, w3, partC]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))

/-- Step `C(a) → P(a + 1)` for `6 ≤ a ≤ n - 8`. -/
lemma C_step_to_P {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a : ℕ} (ha1 : 6 ≤ a) (ha2 : a ≤ n - 8)
    (hC : θ (partC a (by omega) (by omega)).1 (partC a (by omega) (by omega)).2) :
    θ (partP (a + 1) (by omega) (by omega)).1 (partP (a + 1) (by omega) (by omega)).2 := by
  let w : Nat.Partition n := (partP (a + 1) (by omega) (by omega)).1
  exact cong_join_step hθ w hC
    (join_eq_right (fun k => by
      change pref (partC a _ _).1 k ≤ pref w k; dsimp only [partC, w, partP]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref (partC a _ _).2 k ≤ pref (partP (a + 1) _ _).2 k
        dsimp only [partC, partP]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun k => by
        change pref w k ≤ pref (partP (a + 1) _ _).2 k
        dsimp only [w, partP]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun u hcu hwu k => by
        change pref (partP (a + 1) _ _).2 k ≤ pref u k
        have hc2 := hcu 2; change pref (partC a _ _).2 2 ≤ pref u 2 at hc2
        have hw1 := hwu 1; change pref w 1 ≤ pref u 1 at hw1
        have hw4 := hwu 4; change pref w 4 ≤ pref u 4 at hw4
        have hconc := pref_conc2 u
        dsimp only [partC, w, partP] at hc2 hw1 hw4
        rw [pref_mkPart] at hc2 hw1 hw4
        dsimp only [partP]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hw1 ⊢; omega
        | 2 => simp at hc2 ⊢; omega
        | 3 => simp at hc2 hw4 ⊢; omega
        | 4 => simp at hw4 ⊢; omega
        | k + 5 =>
          have hwk := hwu (k + 5); change pref w (k + 5) ≤ pref u (k + 5) at hwk
          dsimp only [w, partP] at hwk; rw [pref_mkPart] at hwk
          simp at hwk ⊢; omega))

lemma partC_congr {n a b : ℕ} {ha1 : 4 ≤ a} {ha2 : a ≤ n - 5}
    {hb1 : 4 ≤ b} {hb2 : b ≤ n - 5} (h : a = b) :
    partC a ha1 ha2 = partC b hb1 hb2 := by
  subst h; rfl

/-- `C(a) → e1` for ALL `5 ≤ a ≤ n - 7`. -/
lemma C_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {a : ℕ} (ha1 : 5 ≤ a) (ha2 : a ≤ n - 7)
    (hC : θ (partC a (by omega) (by omega)).1 (partC a (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  -- First prove for 5 ≤ a ≤ n - 8 by induction on a - 5
  have hlow : ∀ d : ℕ, ∀ hd : d + 5 ≤ n - 8,
      θ (partC (d + 5) (by omega) (by omega)).1 (partC (d + 5) (by omega) (by omega)).2 →
      θ (e1 hn).1 (e1 hn).2 := by
    intro d
    induction d with
    | zero =>
      intro _ hCa
      exact hCa
    | succ d ih =>
      intro hd_le hCa
      have hP := C_step_to_P hn hθ (by omega) (by omega) hCa
      have hC' := P_step_to_C hn hθ (by omega) (by omega) hP
      have hC'' : θ (partC (d + 5) (by omega) (by omega)).1 (partC (d + 5) (by omega) (by omega)).2 := by
        rwa [partC_congr (b := d + 5) (hb1 := by omega) (hb2 := by omega) (by omega)] at hC'
      exact ih (by omega) hC''
  by_cases htop : a ≤ n - 8
  · have hC' : θ (partC (a - 5 + 5) (by omega) (by omega)).1 (partC (a - 5 + 5) (by omega) (by omega)).2 := by
      rwa [partC_congr (b := a - 5 + 5) (hb1 := by omega) (hb2 := by omega) (by omega)] at hC
    exact hlow (a - 5) (by omega) hC'
  · -- a = n - 7: 4-step reduction to C(n - 8) (which IS e1 when n = 13!)
    have haeq : a = n - 7 := by omega
    subst haeq
    let w1 : Nat.Partition n := ofList [n - 6, 2, 2, 2] (by simp <;> omega) (by simp <;> omega)
    let b1 : Nat.Partition n := ofList [n - 6, 3, 2, 1] (by simp <;> omega) (by simp <;> omega)
    have h1 : θ w1 b1 := cong_join_step hθ w1 hC
      (join_eq_right (fun k => by
        change pref (partC (n - 7) _ _).1 k ≤ pref w1 k
        dsimp only [partC, w1]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
      (join_eq_of_isJoin
        (fun k => by
          change pref (partC (n - 7) _ _).2 k ≤ pref b1 k
          dsimp only [partC, b1]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 | 4 => simp <;> omega
          | k + 5 => rw [List.take_of_length_le (by simp)]; simp <;> omega)
        (fun k => by
          change pref w1 k ≤ pref b1 k
          dsimp only [w1, b1]; rw [pref_ofList_eq_sum_take, pref_ofList_eq_sum_take]
          match k with
          | 0 | 1 | 2 | 3 | 4 => simp <;> omega
          | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega)
        (fun u hcu hwu k => by
          change pref b1 k ≤ pref u k
          have hc2 := hcu 2; change pref (partC (n - 7) _ _).2 2 ≤ pref u 2 at hc2
          have hw1 := hwu 1; change pref w1 1 ≤ pref u 1 at hw1
          have hw4 := hwu 4; change pref w1 4 ≤ pref u 4 at hw4
          have hconc := pref_conc2 u
          dsimp only [partC, w1] at hc2 hw1 hw4
          rw [pref_mkPart] at hc2; rw [pref_ofList_eq_sum_take] at hw1 hw4
          dsimp only [b1]; rw [pref_ofList_eq_sum_take]
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp at hw1 ⊢; omega
          | 2 => simp at hc2 ⊢; omega
          | 3 => simp at hc2 hw4 ⊢; omega
          | k + 4 =>
            have hwk := hwu (k + 4); change pref w1 (k + 4) ≤ pref u (k + 4) at hwk
            dsimp only [w1] at hwk; rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp)] at hwk
            rw [List.take_of_length_le (by simp)]; simp at hwk ⊢; omega))
    let w2 : Nat.Partition n := ofList [n - 9, 4, 4, 1] (by simp <;> omega) (by simp <;> omega)
    let a2 : Nat.Partition n := ofList [n - 9, 4, 3, 2] (by simp <;> omega) (by simp <;> omega)
    have h2 : θ a2 w2 := cong_meet_step hθ w2 h1
      (meet_eq_of_pref (fun k => by
        dsimp only [w1, w2, a2]; simp only [pref_ofList_eq_sum_take]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega))
      (meet_eq_of_pref (fun k => by
        dsimp only [b1, w2]; simp only [pref_ofList_eq_sum_take]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega))
    let w3 : Nat.Partition n := ofList [n - 8, 3, 3, 2] (by simp <;> omega) (by simp <;> omega)
    let b3 : Nat.Partition n := ofList [n - 8, 4, 3, 1] (by simp <;> omega) (by simp <;> omega)
    have h3 : θ w3 b3 := cong_join_step hθ w3 h2
      (join_eq_right (fun k => by
        change pref a2 k ≤ pref w3 k; dsimp only [a2, w3]; simp only [pref_ofList_eq_sum_take]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega))
      (join_eq_of_isJoin
        (fun k => by
          change pref w2 k ≤ pref b3 k; dsimp only [w2, b3]; simp only [pref_ofList_eq_sum_take]
          match k with
          | 0 | 1 | 2 | 3 | 4 => simp <;> omega
          | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega)
        (fun k => by
          change pref w3 k ≤ pref b3 k; dsimp only [w3, b3]; simp only [pref_ofList_eq_sum_take]
          match k with
          | 0 | 1 | 2 | 3 | 4 => simp <;> omega
          | k + 5 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega)
        (fun u h2u h3u k => by
          change pref b3 k ≤ pref u k
          have hp3 := h2u 3; change pref w2 3 ≤ pref u 3 at hp3
          have hq1 := h3u 1; change pref w3 1 ≤ pref u 1 at hq1
          have hq4 := h3u 4; change pref w3 4 ≤ pref u 4 at hq4
          have hconc := pref_conc1 u
          dsimp only [w2, w3] at hp3 hq1 hq4
          rw [pref_ofList_eq_sum_take] at hp3 hq1 hq4
          dsimp only [b3]; rw [pref_ofList_eq_sum_take]
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp at hq1 ⊢; omega
          | 2 => simp at hp3 hq1 ⊢; omega
          | 3 => simp at hp3 ⊢; omega
          | k + 4 =>
            have hqk := h3u (k + 4); change pref w3 (k + 4) ≤ pref u (k + 4) at hqk
            dsimp only [w3] at hqk; rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp)] at hqk
            rw [List.take_of_length_le (by simp)]; simp at hqk ⊢; omega))
    let w4 : Nat.Partition n := ofList [n - 5, 1, 1, 1, 1, 1] (by simp <;> omega) (by simp <;> omega)
    have h4 : θ (partC (n - 8) (by omega) (by omega)).1 (partC (n - 8) (by omega) (by omega)).2 :=
      cong_meet_step hθ w4 h3
        (meet_eq_of_pref (fun k => by
          dsimp only [w3, w4, partC]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp <;> omega
          | k + 7 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega))
        (meet_eq_of_pref (fun k => by
          dsimp only [b3, w4, partC]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp <;> omega
          | k + 7 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega))
    have h4' : θ (partC (n - 8 - 5 + 5) (by omega) (by omega)).1 (partC (n - 8 - 5 + 5) (by omega) (by omega)).2 := by
      rwa [partC_congr (b := n - 8 - 5 + 5) (hb1 := by omega) (hb2 := by omega) (by omega)] at h4
    exact hlow (n - 8 - 5) (by omega) h4'

/-- `e0 → e1` uniformly for all `n ≥ 13`. -/
lemma e0_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (he0 : θ (e0 hn).1 (e0 hn).2) : θ (e1 hn).1 (e1 hn).2 := by
  by_cases hn13 : n = 13
  · subst hn13
    let w : Nat.Partition 13 := (e1 (by omega)).2
    exact cong_meet_step hθ w he0
      (meet_eq_of_pref (fun k => by
        dsimp only [e0, e1, w]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
      (meet_eq_of_pref (fun k => by
        dsimp only [e0, e1, w]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
  · have hn14 : 14 ≤ n := by omega
    have hP_eq : (partP (n - 7) (by omega) (by omega)).1 = (e0 hn).1 ∧
                 (partP (n - 7) (by omega) (by omega)).2 = (e0 hn).2 := by
      constructor
      · apply ext_of_pref; intro k; dsimp only [partP, e0]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega
      · apply ext_of_pref; intro k; dsimp only [partP, e0]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega
    rw [← hP_eq.1, ← hP_eq.2] at he0
    have hC := P_step_to_C hn hθ (by omega) (le_rfl) he0
    exact C_forces_e1 hn hθ (by omega) (by omega) hC

/-- `M2(7) = C(4) → e1` uniformly for all `n ≥ 13`. -/
lemma M2_7_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (hM : θ (partC 4 (by omega) (by omega)).1 (partC 4 (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  let w1 : Nat.Partition n := mkPart [4, 3, 3, 3] (n - 13) (by simp) (by simp) (by simp <;> omega)
  let b1 : Nat.Partition n := mkPart [4, 4, 3, 2] (n - 13) (by simp) (by simp) (by simp <;> omega)
  have h1 : θ w1 b1 := cong_join_step hθ w1 hM
    (join_eq_right (fun k => by
      change pref (partC 4 _ _).1 k ≤ pref w1 k; dsimp only [partC, w1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref (partC 4 _ _).2 k ≤ pref b1 k; dsimp only [partC, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun k => by
        change pref w1 k ≤ pref b1 k; dsimp only [w1, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun u hcu hwu k => by
        change pref b1 k ≤ pref u k
        have hc2 := hcu 2; change pref (partC 4 _ _).2 2 ≤ pref u 2 at hc2
        have hw1 := hwu 1; change pref w1 1 ≤ pref u 1 at hw1
        have hw4 := hwu 4; change pref w1 4 ≤ pref u 4 at hw4
        have hconc := pref_conc2 u
        dsimp only [partC, w1] at hc2 hw1 hw4
        rw [pref_mkPart] at hc2 hw1 hw4
        dsimp only [b1]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hw1 ⊢; omega
        | 2 => simp at hc2 ⊢; omega
        | 3 => simp at hc2 hw4 ⊢; omega
        | 4 => simp at hw4 ⊢; omega
        | k + 5 =>
          have hwk := hwu (k + 5); change pref w1 (k + 5) ≤ pref u (k + 5) at hwk
          dsimp only [w1] at hwk; rw [pref_mkPart] at hwk
          simp at hwk ⊢; omega))
  let w2 : Nat.Partition n := mkPart [9] (n - 9) (by simp) (by simp) (by simp <;> omega)
  let a2 : Nat.Partition n := mkPart [4, 3, 3, 2] (n - 12) (by simp) (by simp) (by simp <;> omega)
  let b2 : Nat.Partition n := mkPart [4, 4, 3]    (n - 11) (by simp) (by simp) (by simp <;> omega)
  have h2 : θ a2 b2 := cong_meet_step hθ w2 h1
    (meet_eq_of_pref (fun k => by
      dsimp only [w1, w2, a2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b1, w2, b2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
  let w3 : Nat.Partition n := mkPart [6, 2, 2, 2] (n - 12) (by simp) (by simp) (by simp <;> omega)
  let b3 : Nat.Partition n := mkPart [6, 3, 2]    (n - 11) (by simp) (by simp) (by simp <;> omega)
  have h3 : θ w3 b3 := cong_join_step hθ w3 h2
    (join_eq_right (fun k => by
      change pref a2 k ≤ pref w3 k; dsimp only [a2, w3]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref b2 k ≤ pref b3 k; dsimp only [b2, b3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun k => by
        change pref w3 k ≤ pref b3 k; dsimp only [w3, b3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun u h2u h3u k => by
        change pref b3 k ≤ pref u k
        have hp3 := h2u 3; change pref b2 3 ≤ pref u 3 at hp3
        have hq1 := h3u 1; change pref w3 1 ≤ pref u 1 at hq1
        have hq4 := h3u 4; change pref w3 4 ≤ pref u 4 at hq4
        have hconc := pref_conc1 u
        dsimp only [b2, w3] at hp3 hq1 hq4
        rw [pref_mkPart] at hp3 hq1 hq4
        dsimp only [b3]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hq1 ⊢; omega
        | 2 => simp at hp3 hq1 ⊢; omega
        | 3 => simp at hp3 ⊢; omega
        | 4 => simp at hq4 ⊢; omega
        | k + 5 =>
          have hqk := h3u (k + 5); change pref w3 (k + 5) ≤ pref u (k + 5) at hqk
          dsimp only [w3] at hqk; rw [pref_mkPart] at hqk
          simp at hqk ⊢; omega))
  exact cong_meet_step hθ (e1 hn).2 h3
    (meet_eq_of_pref (fun k => by
      dsimp only [w3, e1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b3, e1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))

/-- `H1(n - 6) → e1`. -/
lemma H1_n6_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (hH : θ (partH1 (n - 6) (by omega) (by omega)).1 (partH1 (n - 6) (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  let z : Nat.Partition n := ofList [n - 6, 2, 2, 1, 1] (by simp <;> omega) (by simp <;> omega)
  let b1 : Nat.Partition n := ofList [n - 5, 2, 1, 1, 1] (by simp <;> omega) (by simp <;> omega)
  have h1 : θ z b1 := cong_join_step hθ z hH
    (join_eq_right (fun k => by
      change pref (partH1 (n - 6) _ _).1 k ≤ pref z k
      dsimp only [partH1, z]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
      | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref (partH1 (n - 6) _ _).2 k ≤ pref b1 k
        dsimp only [partH1, b1]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega)
      (fun k => by
        change pref z k ≤ pref b1 k
        dsimp only [z, b1]; simp only [pref_ofList_eq_sum_take]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp <;> omega)
      (fun u hhu hzu k => by
        change pref b1 k ≤ pref u k
        have hp1 := hhu 1; change pref (partH1 (n - 6) _ _).2 1 ≤ pref u 1 at hp1
        have hq3 := hzu 3; change pref z 3 ≤ pref u 3 at hq3
        have hq4 := hzu 4; change pref z 4 ≤ pref u 4 at hq4
        have hq5 := hzu 5; change pref z 5 ≤ pref u 5 at hq5
        have hc1 := pref_conc1 u
        dsimp only [partH1, z] at hp1 hq3 hq4 hq5
        rw [pref_mkPart] at hp1; rw [pref_ofList_eq_sum_take] at hq3 hq4 hq5
        dsimp only [b1]; rw [pref_ofList_eq_sum_take]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hp1 ⊢; omega
        | 2 => simp at hp1 hq3 ⊢; omega
        | 3 => simp at hq3 ⊢; omega
        | 4 => simp at hq4 ⊢; omega
        | k + 5 =>
          have hqk := hzu (k + 5); change pref z (k + 5) ≤ pref u (k + 5) at hqk
          dsimp only [z] at hqk; rw [pref_ofList_eq_sum_take, List.take_of_length_le (by simp)] at hqk
          rw [List.take_of_length_le (by simp)]; simp at hqk ⊢; omega))
  have h2 : θ (partC (n - 7) (by omega) (by omega)).1 (partC (n - 7) (by omega) (by omega)).2 :=
    cong_meet_step hθ (partC (n - 7) (by omega) (by omega)).2 h1
      (meet_eq_of_pref (fun k => by
        dsimp only [z, partC]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
      (meet_eq_of_pref (fun k => by
        dsimp only [b1, partC]; simp only [pref_ofList_eq_sum_take, pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => rw [List.take_of_length_le (by simp)]; simp <;> omega))
  exact C_forces_e1 hn hθ (by omega) (le_rfl) h2

/-- `H1(4) → e1`. -/
lemma H1_4_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (hH : θ (partH1 4 (by omega) (by omega)).1 (partH1 4 (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  let z1 : Nat.Partition n := mkPart [4, 4, 4] (n - 12) (by simp) (by simp) (by simp <;> omega)
  let b1 : Nat.Partition n := mkPart [5, 4, 3] (n - 12) (by simp) (by simp) (by simp <;> omega)
  have h1 : θ z1 b1 := cong_join_step hθ z1 hH
    (join_eq_right (fun k => by
      change pref (partH1 4 _ _).1 k ≤ pref z1 k; dsimp only [partH1, z1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref (partH1 4 _ _).2 k ≤ pref b1 k; dsimp only [partH1, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 => simp <;> omega
        | k + 4 => simp <;> omega)
      (fun k => by
        change pref z1 k ≤ pref b1 k; dsimp only [z1, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 => simp <;> omega
        | k + 4 => simp <;> omega)
      (fun u hhu hzu k => by
        change pref b1 k ≤ pref u k
        have hp1 := hhu 1; change pref (partH1 4 _ _).2 1 ≤ pref u 1 at hp1
        have hq3 := hzu 3; change pref z1 3 ≤ pref u 3 at hq3
        have hc1 := pref_conc1 u
        dsimp only [partH1, z1] at hp1 hq3
        rw [pref_mkPart] at hp1 hq3
        dsimp only [b1]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hp1 ⊢; omega
        | 2 => simp at hp1 hq3 ⊢; omega
        | 3 => simp at hq3 ⊢; omega
        | k + 4 =>
          have hqk := hzu (k + 4); change pref z1 (k + 4) ≤ pref u (k + 4) at hqk
          dsimp only [z1] at hqk; rw [pref_mkPart] at hqk
          simp at hqk ⊢; omega))
  let w2 : Nat.Partition n := mkPart [5, 4, 2] (n - 11) (by simp) (by simp) (by simp <;> omega)
  let a2 : Nat.Partition n := mkPart [4, 4, 3] (n - 11) (by simp) (by simp) (by simp <;> omega)
  have h2 : θ a2 w2 := cong_meet_step hθ w2 h1
    (meet_eq_of_pref (fun k => by
      dsimp only [z1, w2, a2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b1, w2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))
  let z3 : Nat.Partition n := (e1 hn).1
  let a3 : Nat.Partition n := mkPart [5, 3, 3] (n - 11) (by simp) (by simp) (by simp <;> omega)
  have h3 : θ a3 w2 := cong_join_step hθ z3 h2
    (join_eq_of_isJoin
      (fun k => by
        change pref a2 k ≤ pref a3 k; dsimp only [a2, a3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 => simp <;> omega
        | k + 4 => simp <;> omega)
      (fun k => by
        change pref z3 k ≤ pref a3 k; dsimp only [z3, e1, a3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 => simp <;> omega
        | k + 4 => simp <;> omega)
      (fun u h2u h3u k => by
        change pref a3 k ≤ pref u k
        have hp2 := h2u 2; change pref a2 2 ≤ pref u 2 at hp2
        have hp3 := h2u 3; change pref a2 3 ≤ pref u 3 at hp3
        have hq1 := h3u 1; change pref z3 1 ≤ pref u 1 at hq1
        dsimp only [a2, z3, e1] at hp2 hp3 hq1
        rw [pref_mkPart] at hp2 hp3 hq1
        dsimp only [a3]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hq1 ⊢; omega
        | 2 => simp at hp2 ⊢; omega
        | 3 => simp at hp3 ⊢; omega
        | k + 4 =>
          have hpk := h2u (k + 4); change pref a2 (k + 4) ≤ pref u (k + 4) at hpk
          dsimp only [a2] at hpk; rw [pref_mkPart] at hpk
          simp at hpk ⊢; omega))
    (join_eq_left (fun k => by
      change pref z3 k ≤ pref w2 k; dsimp only [z3, e1, w2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))
  exact cong_meet_step hθ (e1 hn).2 h3
    (meet_eq_of_pref (fun k => by
      dsimp only [a3, e1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [w2, e1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 => simp <;> omega
      | k + 4 => simp <;> omega))

/-- `H1(3) → e1`. -/
lemma H1_3_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    (hH : θ (partH1 3 (by omega) (by omega)).1 (partH1 3 (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  let z1 : Nat.Partition n := mkPart [3, 3, 3, 3] (n - 12) (by simp) (by simp) (by simp <;> omega)
  let b1 : Nat.Partition n := mkPart [4, 3, 3, 2] (n - 12) (by simp) (by simp) (by simp <;> omega)
  have h1 : θ z1 b1 := cong_join_step hθ z1 hH
    (join_eq_right (fun k => by
      change pref (partH1 3 _ _).1 k ≤ pref z1 k; dsimp only [partH1, z1]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref (partH1 3 _ _).2 k ≤ pref b1 k; dsimp only [partH1, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun k => by
        change pref z1 k ≤ pref b1 k; dsimp only [z1, b1]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 => simp <;> omega
        | k + 5 => simp <;> omega)
      (fun u hhu hzu k => by
        change pref b1 k ≤ pref u k
        have hp1 := hhu 1; change pref (partH1 3 _ _).2 1 ≤ pref u 1 at hp1
        have hq4 := hzu 4; change pref z1 4 ≤ pref u 4 at hq4
        have hc1 := pref_conc1 u; have hc2 := pref_conc2 u
        have hc3 : pref u 3 + pref u 5 ≤ 2 * pref u 4 := by
          have := row_anti u (show 3 ≤ 4 by omega)
          rw [pref_succ u 4, pref_succ u 3] at *; omega
        dsimp only [partH1, z1] at hp1 hq4
        rw [pref_mkPart] at hp1 hq4
        dsimp only [b1]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hp1 ⊢; omega
        | 2 => simp at hp1 hq4 ⊢; omega
        | 3 => simp at hp1 hq4 ⊢; omega
        | 4 => simp at hq4 ⊢; omega
        | k + 5 =>
          have hqk := hzu (k + 5); change pref z1 (k + 5) ≤ pref u (k + 5) at hqk
          dsimp only [z1] at hqk; rw [pref_mkPart] at hqk
          simp at hqk ⊢; omega))
  let w2 : Nat.Partition n := mkPart [8] (n - 8) (by simp) (by simp) (by simp <;> omega)
  let a2 : Nat.Partition n := mkPart [3, 3, 3, 2] (n - 11) (by simp) (by simp) (by simp <;> omega)
  let b2 : Nat.Partition n := mkPart [4, 3, 3]    (n - 10) (by simp) (by simp) (by simp <;> omega)
  have h2 : θ a2 b2 := cong_meet_step hθ w2 h1
    (meet_eq_of_pref (fun k => by
      dsimp only [z1, w2, a2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b1, w2, b2]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | k + 5 => simp <;> omega))
  let z3 : Nat.Partition n := mkPart [5, 2, 2, 2, 2] (n - 13) (by simp) (by simp) (by simp <;> omega)
  let b3 : Nat.Partition n := mkPart [5, 3, 2, 2]    (n - 12) (by simp) (by simp) (by simp <;> omega)
  have h3 : θ z3 b3 := cong_join_step hθ z3 h2
    (join_eq_right (fun k => by
      change pref a2 k ≤ pref z3 k; dsimp only [a2, z3]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
      | k + 6 => simp <;> omega))
    (join_eq_of_isJoin
      (fun k => by
        change pref b2 k ≤ pref b3 k; dsimp only [b2, b3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => simp <;> omega)
      (fun k => by
        change pref z3 k ≤ pref b3 k; dsimp only [z3, b3]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => simp <;> omega)
      (fun u h2u h3u k => by
        change pref b3 k ≤ pref u k
        have hp3 := h2u 3; change pref b2 3 ≤ pref u 3 at hp3
        have hq1 := h3u 1; change pref z3 1 ≤ pref u 1 at hq1
        have hq4 := h3u 4; change pref z3 4 ≤ pref u 4 at hq4
        have hq5 := h3u 5; change pref z3 5 ≤ pref u 5 at hq5
        have hc1 := pref_conc1 u; have hc2 := pref_conc2 u
        have hc3 : pref u 3 + pref u 5 ≤ 2 * pref u 4 := by
          have := row_anti u (show 3 ≤ 4 by omega)
          rw [pref_succ u 4, pref_succ u 3] at *; omega
        dsimp only [b2, z3] at hp3 hq1 hq4 hq5
        rw [pref_mkPart] at hp3 hq1 hq4 hq5
        dsimp only [b3]; rw [pref_mkPart]
        match k with
        | 0 => simp [pref_zero]
        | 1 => simp at hq1 ⊢; omega
        | 2 => simp at hp3 hq1 ⊢; omega
        | 3 => simp at hp3 ⊢; omega
        | 4 => simp at hp3 hq5 ⊢; omega
        | 5 => simp at hq5 ⊢; omega
        | k + 6 =>
          have hqk := h3u (k + 6); change pref z3 (k + 6) ≤ pref u (k + 6) at hqk
          dsimp only [z3] at hqk; rw [pref_mkPart] at hqk
          simp at hqk ⊢; omega))
  let w4 : Nat.Partition n := mkPart [4, 4, 4] (n - 12) (by simp) (by simp) (by simp <;> omega)
  let a4 : Nat.Partition n := mkPart [4, 3, 2, 2, 2] (n - 13) (by simp) (by simp) (by simp <;> omega)
  let b4 : Nat.Partition n := mkPart [4, 4, 2, 2] (n - 12) (by simp) (by simp) (by simp <;> omega)
  have h4 : θ a4 b4 := cong_meet_step hθ w4 h3
    (meet_eq_of_pref (fun k => by
      dsimp only [z3, w4, a4]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
      | k + 6 => simp <;> omega))
    (meet_eq_of_pref (fun k => by
      dsimp only [b3, w4, b4]; simp only [pref_mkPart]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
      | k + 6 => simp <;> omega))
  have h5 : θ (partC 4 (by omega) (by omega)).1 (partC 4 (by omega) (by omega)).2 :=
    cong_meet_step hθ (partC 4 (by omega) (by omega)).2 h4
      (meet_eq_of_pref (fun k => by
        dsimp only [a4, partC]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => simp <;> omega))
      (meet_eq_of_pref (fun k => by
        dsimp only [b4, partC]; simp only [pref_mkPart]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
        | k + 6 => simp <;> omega))
  exact M2_7_forces_e1 hn hθ h5

/-- `H1(t) → e1` uniformly for all `3 ≤ t ≤ n - 6`. -/
lemma H1_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {t : ℕ} (ht1 : 3 ≤ t) (ht2 : t ≤ n - 6)
    (hH : θ (partH1 t (by omega) (by omega)).1 (partH1 t (by omega) (by omega)).2) :
    θ (e1 hn).1 (e1 hn).2 := by
  by_cases htn6 : t = n - 6
  · subst htn6; exact H1_n6_forces_e1 hn hθ hH
  · by_cases ht5 : 5 ≤ t
    · let z : Nat.Partition n := mkPart [t, 3, 3] (n - t - 6) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      let b1 : Nat.Partition n := mkPart [t + 1, 3, 2] (n - t - 6) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      have h1 : θ z b1 := cong_join_step hθ z hH
        (join_eq_right (fun k => by
          change pref (partH1 t _ _).1 k ≤ pref z k; dsimp only [partH1, z]; simp only [pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 => simp <;> omega
          | k + 4 => simp <;> omega))
        (join_eq_of_isJoin
          (fun k => by
            change pref (partH1 t _ _).2 k ≤ pref b1 k; dsimp only [partH1, b1]; simp only [pref_mkPart]
            match k with
            | 0 | 1 | 2 | 3 => simp <;> omega
            | k + 4 => simp <;> omega)
          (fun k => by
            change pref z k ≤ pref b1 k; dsimp only [z, b1]; simp only [pref_mkPart]
            match k with
            | 0 | 1 | 2 | 3 => simp <;> omega
            | k + 4 => simp <;> omega)
          (fun u hhu hzu k => by
            change pref b1 k ≤ pref u k
            have hp1 := hhu 1; change pref (partH1 t _ _).2 1 ≤ pref u 1 at hp1
            have hq3 := hzu 3; change pref z 3 ≤ pref u 3 at hq3
            have hc1 := pref_conc1 u
            dsimp only [partH1, z] at hp1 hq3
            rw [pref_mkPart] at hp1 hq3
            dsimp only [b1]; rw [pref_mkPart]
            match k with
            | 0 => simp [pref_zero]
            | 1 => simp at hp1 ⊢; omega
            | 2 => simp at hp1 hq3 ⊢; omega
            | 3 => simp at hq3 ⊢; omega
            | k + 4 =>
              have hqk := hzu (k + 4); change pref z (k + 4) ≤ pref u (k + 4) at hqk
              dsimp only [z] at hqk; rw [pref_mkPart] at hqk
              simp at hqk ⊢; omega))
      have h2 : θ (partC t (by omega) (by omega)).1 (partC t (by omega) (by omega)).2 :=
        cong_meet_step hθ (partC t (by omega) (by omega)).2 h1
          (meet_eq_of_pref (fun k => by
            dsimp only [z, partC]; simp only [pref_mkPart]
            match k with
            | 0 | 1 | 2 | 3 => simp <;> omega
            | k + 4 => simp <;> omega))
          (meet_eq_of_pref (fun k => by
            dsimp only [b1, partC]; simp only [pref_mkPart]
            match k with
            | 0 | 1 | 2 | 3 => simp <;> omega
            | k + 4 => simp <;> omega))
      exact C_forces_e1 hn hθ ht5 (by omega) h2
    · by_cases ht4 : t = 4
      · subst ht4; exact H1_4_forces_e1 hn hθ hH
      · have ht3 : t = 3 := by omega
        subst ht3; exact H1_3_forces_e1 hn hθ hH

/-- Any Type H cover at `m = 2` with `7 ≤ pref u 2 ≤ n - 4` forces `e1`. -/
lemma m2_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {u v : Nat.Partition n} (hv2 : pref v 2 = pref u 2 + 1)
    (hother : ∀ k, k ≠ 2 → pref v k = pref u k)
    (ht1 : 7 ≤ pref u 2) (ht2 : pref u 2 ≤ n - 4) (huv : θ u v) :
    θ (e1 hn).1 (e1 hn).2 := by
  set t := pref u 2
  set a := t - 3
  -- row u 2 ≥ 2 (if row u 2 ≤ 1, then row v 2 = 0 so row v 3 = 0, forcing pref u 3 = n = t + 1, impossible!)
  have hu3_ge : t + 2 ≤ pref u 3 := by
    have hv3 : pref v 3 = pref u 3 := hother 3 (by omega)
    have hv4 : pref v 4 = pref u 4 := hother 4 (by omega)
    have hcv := pref_conc2 v
    have hsu := pref_step2 u
    have hbu := pref_basic_bounds u
    have hs3v := pref_step3 v
    -- If pref u 3 = t + 1, then pref v 3 = t + 1 = pref v 2, so row v 2 = 0, hence pref v 3 = n!
    by_contra hlt
    have heq3 : pref u 3 = t + 1 := by omega
    have hrv2 : row v 2 = 0 := by rw [row_eq_pref_sub, hv3, hv2]; omega
    have hge_zero : ∀ i ≥ 2, row v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hrv2 ▸ row_anti v hi)
    have hvn : pref v n = pref v 2 := by
      unfold pref
      rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ n by omega)]
      have hz : ∑ i ∈ Finset.Ico 2 n, row v i = 0 :=
        Finset.sum_eq_zero (fun i hi => hge_zero i (Finset.mem_Ico.mp hi).1)
      omega
    rw [pref_n_eq] at hvn
    omega
  -- Step 1: meet with w = (partC a).2 = [a, 4] + 1^{n - t - 1}
  let w : Nat.Partition n := (partC a (by omega) (by omega)).2
  let a1 : Nat.Partition n := meet u w
  let b1 : Nat.Partition n := meet v w
  have h1 : θ a1 b1 := ((isCong_iff θ).mp hθ u v w huv).2
  -- Step 2: join with z = [a, 3] + 1^{n - t}
  let z : Nat.Partition n := mkPart [a, 3] (n - t) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  have h2 : θ (partC a (by omega) (by omega)).1 (partC a (by omega) (by omega)).2 :=
    cong_join_step hθ z h1
      (join_eq_of_isJoin
        (fun k => by
          change pref a1 k ≤ pref (partC a _ _).1 k
          dsimp only [a1, w, partC]; rw [pref_meet, pref_mkPart, pref_mkPart]
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp <;> omega
          | 2 => simp <;> omega
          | 3 => simp <;> omega
          | k + 4 => simp <;> omega)
        (fun k => by
          change pref z k ≤ pref (partC a _ _).1 k
          dsimp only [z, partC]; simp only [pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 => simp <;> omega
          | k + 4 => simp <;> omega)
        (fun x hax hzx k => by
          change pref (partC a _ _).1 k ≤ pref x k
          have ha2 := hax 2; change pref a1 2 ≤ pref x 2 at ha2
          have ha3 := hax 3; change pref a1 3 ≤ pref x 3 at ha3
          have hz1 := hzx 1; change pref z 1 ≤ pref x 1 at hz1
          dsimp only [a1, w, z, partC] at ha2 ha3 hz1 ⊢
          rw [pref_meet, pref_mkPart] at ha2 ha3
          rw [pref_mkPart] at hz1 ⊢
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp at hz1 ⊢; omega
          | 2 => simp at ha2 ⊢; omega
          | 3 => simp at ha3 ⊢; omega
          | k + 4 =>
            have hstep : ∀ d : ℕ, min n (t + 2 + d) ≤ pref x (3 + d) := by
              intro d
              induction d with
              | zero => simp at ha3 ⊢; omega
              | succ d ih =>
                by_cases hfull : pref x (3 + d) = n
                · have := pref_ge_n_of_eq x hfull (show 3 + d ≤ 3 + (d + 1) by omega); omega
                · have hlt : pref x (3 + d) < n := lt_of_le_of_ne (pref_le_n x (3 + d)) hfull
                  have hst := pref_succ_ge_of_lt_n x (3 + d) hlt
                  rw [show 3 + d + 1 = 3 + (d + 1) by omega] at hst; omega
            have hst := hstep (k + 1)
            rw [show 3 + (k + 1) = k + 4 by omega] at hst
            simp <;> omega))
      (join_eq_of_isJoin
        (fun k => by
          change pref b1 k ≤ pref (partC a _ _).2 k
          exact (isMeet_meet v w).2.1 k)
        (fun k => by
          change pref z k ≤ pref (partC a _ _).2 k
          dsimp only [z, partC]; simp only [pref_mkPart]
          match k with
          | 0 | 1 | 2 | 3 => simp <;> omega
          | k + 4 => simp <;> omega)
        (fun x hbx hzx k => by
          change pref (partC a _ _).2 k ≤ pref x k
          have hb2 := hbx 2; change pref b1 2 ≤ pref x 2 at hb2
          have hz1 := hzx 1; change pref z 1 ≤ pref x 1 at hz1
          dsimp only [b1, w, z, partC] at hb2 hz1 ⊢
          rw [pref_meet, pref_mkPart] at hb2
          rw [pref_mkPart] at hz1 ⊢
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp at hz1 ⊢; omega
          | 2 => simp at hb2 ⊢; omega
          | k + 3 =>
            have hstep : ∀ d : ℕ, min n (t + 1 + d) ≤ pref x (2 + d) := by
              intro d
              induction d with
              | zero => simp at hb2 ⊢; omega
              | succ d ih =>
                by_cases hfull : pref x (2 + d) = n
                · have := pref_ge_n_of_eq x hfull (show 2 + d ≤ 2 + (d + 1) by omega); omega
                · have hlt : pref x (2 + d) < n := lt_of_le_of_ne (pref_le_n x (2 + d)) hfull
                  have hst := pref_succ_ge_of_lt_n x (2 + d) hlt
                  rw [show 2 + d + 1 = 2 + (d + 1) by omega] at hst; omega
            have hst := hstep (k + 1)
            rw [show 2 + (k + 1) = k + 3 by omega] at hst
            simp <;> omega))
  by_cases ha4 : a = 4
  · have h2' : θ (partC 4 (by omega) (by omega)).1 (partC 4 (by omega) (by omega)).2 := by
      rwa [partC_congr (hb1 := by omega) (hb2 := by omega) ha4] at h2
    exact M2_7_forces_e1 hn hθ h2'
  · exact C_forces_e1 hn hθ (by omega) (by omega) h2

/-- Core helper for Type H covers at `m ≥ 3` with `B' = row u' (m - 1) ≥ 2`. -/
lemma m3_B2_core_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {m : ℕ} (hm3 : 3 ≤ m) {u' v' : Nat.Partition n}
    (hvm' : pref v' m = pref u' m + 1) (hoth' : ∀ k, k ≠ m → pref v' k = pref u' k)
    (hB' : 2 ≤ row u' (m - 1))
    (hguard : m = 3 → row u' 2 = 2 → pref u' 2 ≠ n - 3 ∧ pref u' 2 ≠ 6)
    (huv' : θ u' v') : θ (e1 hn).1 (e1 hn).2 := by
  set B' := row u' (m - 1)
  have hrm'_pos : 1 ≤ row u' m := by
    have hle := pref_mono v' (show m ≤ m + 1 by omega)
    rw [hvm', hoth' (m + 1) (by omega), pref_succ u' m] at hle; omega
  have hrm2'_ge : B' + 1 ≤ row u' (m - 2) := by
    have hv_a := row_anti v' (show m - 2 ≤ m - 1 by omega)
    have hr1 : row v' (m - 2) = row u' (m - 2) := by
      rw [row_eq_pref_sub, row_eq_pref_sub, hoth' (m - 2) (by omega),
          hoth' (m - 2 + 1) (by omega)]
    have hr2 : row v' (m - 1) = B' + 1 := by
      rw [row_eq_pref_sub, show m - 1 + 1 = m by omega, hvm', hoth' (m - 1) (by omega)]
      have hpm := pref_succ u' (m - 1); rw [show m - 1 + 1 = m by omega] at hpm; omega
    omega
  have hsum_ge : (m - 1) * (B' + 1) ≤ pref u' (m - 1) := by
    unfold pref
    calc (m - 1) * (B' + 1) = ∑ _i ∈ Finset.range (m - 1), (B' + 1) := by simp
      _ ≤ ∑ i ∈ Finset.range (m - 1), row u' i := Finset.sum_le_sum (fun i hi =>
          le_trans hrm2'_ge (row_anti u' (by have := Finset.mem_range.mp hi; omega)))
  set A0 := pref u' (m - 1) - (m - 2) * B'
  have hA0_ge : B' + m - 1 ≤ A0 := by
    have : (m - 2) * B' + (B' + m - 1) ≤ (m - 1) * (B' + 1) := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      have hbm : B' + m - 1 = B' + (m - 2) + 1 := by omega
      rw [hm2, hbm]; nlinarith
    omega
  have hA0B_le : A0 + B' ≤ n - 4 := by
    have hpm : pref u' (m - 1) + B' + 1 ≤ n := by
      have h1 : pref u' (m + 1) ≤ n := pref_le_n u' (m + 1)
      have h2 : pref u' (m + 1) = pref u' m + row u' m := pref_succ u' m
      have h3 : pref u' m = pref u' (m - 1) + B' := by
        have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
      omega
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      have hB'_eq : B' = row u' 2 := rfl
      have hsum3 : 2 * (B' + 1) ≤ pref u' 2 := hsum_ge
      have hA03 : A0 = pref u' 2 - B' := by dsimp only [A0]; simp
      have hpm3 : pref u' 2 + B' + 1 ≤ n := hpm
      by_cases hB2' : B' = 2
      · have hg := (hguard rfl (hB'_eq ▸ hB2')).1; omega
      · omega
    · have hm4 : 4 ≤ m := by omega
      have : 2 * B' ≤ (m - 2) * B' := Nat.mul_le_mul_right B' (by omega)
      omega
  have hA0B_ge7 : 7 ≤ A0 + B' := by
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      have hB'_eq : B' = row u' 2 := rfl
      have hsum3 : 2 * (B' + 1) ≤ pref u' 2 := hsum_ge
      have hA03 : A0 = pref u' 2 - B' := by dsimp only [A0]; simp
      by_cases hB2' : B' = 2
      · have hg := (hguard rfl (hB'_eq ▸ hB2')).2; omega
      · omega
    · omega
  let fz : ℕ → ℕ := fun i => if i = 0 then A0 else if i < m then B' else row u' i
  have hfz_anti : ∀ i₁ i₂, i₁ ≤ i₂ → fz i₂ ≤ fz i₁ := by
    intro i₁ i₂ hle
    dsimp only [fz]
    have hrm_le : row u' m ≤ B' := row_anti u' (by omega)
    split_ifs <;> try omega
    · exact le_trans (row_anti u' (show m - 1 ≤ i₂ by omega)) (by omega)
    · exact le_trans (row_anti u' (show m ≤ i₂ by omega)) hrm_le
    · exact row_anti u' hle
  have hfz_sum : ∑ i ∈ Finset.range n, fz i = n := by
    have hmn : m < n := by
      by_contra hge; have := row_eq_zero_of_ge u' (show n ≤ m by omega); omega
    rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ n by omega)]
    have hleft : ∑ i ∈ Finset.range m, fz i = pref u' m := by
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ m by omega)]
      have h0 : ∑ i ∈ Finset.range 1, fz i = A0 := by simp [fz]
      have hmid : ∑ i ∈ Finset.Ico 1 m, fz i = (m - 1) * B' := by
        have : ∀ i ∈ Finset.Ico 1 m, fz i = B' := fun i hi => by
          have := Finset.mem_Ico.mp hi; simp [fz, show i ≠ 0 by omega, this.2]
        rw [Finset.sum_congr rfl this]; simp [Nat.card_Ico]
      have hpm : pref u' m = pref u' (m - 1) + B' := by
        have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
      have hmul : (m - 1) * B' = (m - 2) * B' + B' := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, Nat.add_mul, one_mul]
      omega
    have hright : ∑ i ∈ Finset.Ico m n, fz i = ∑ i ∈ Finset.Ico m n, row u' i :=
      Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_Ico.mp hi).1; simp [fz, show i ≠ 0 by omega, show ¬ (i < m) by omega])
    rw [hleft, hright]
    unfold pref; rw [Finset.sum_range_add_sum_Ico _ (show m ≤ n by omega)]
    exact pref_n_eq u'
  let z : Nat.Partition n := ofFun fz hfz_anti hfz_sum
  have hpref_z : ∀ k, pref z k =
      if k = 0 then 0 else if k ≤ m then A0 + (k - 1) * B' else pref u' k := by
    intro k
    have hmn : m < n := by
      by_contra hge; have := row_eq_zero_of_ge u' (show n ≤ m by omega); omega
    induction k with
    | zero => simp [pref_zero]
    | succ k ih =>
      rw [pref_succ, ih]
      have hrz : row z k = fz k := by
        unfold z; rw [row_ofFun]
        split_ifs with hkn
        · rfl
        · dsimp only [fz]
          rw [if_neg (by omega), if_neg (by omega), row_eq_zero_of_ge u' (by omega)]
      rw [hrz]
      by_cases hk0 : k = 0
      · subst hk0; simp [fz, show 1 ≤ m by omega]
      · by_cases hkm : k + 1 ≤ m
        · have hfz_k : fz k = B' := by simp [fz, hk0, show k < m by omega]
          rw [hfz_k]
          simp only [hk0, show k ≤ m by omega, hkm, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                     ↓reduceIte, Nat.add_sub_cancel]
          have : k * B' = (k - 1) * B' + B' := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul]
          omega
        · have hfz_k : fz k = row u' k := by simp [fz, hk0, show ¬ (k < m) by omega]
          rw [hfz_k]
          simp only [hk0, hkm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hkeq : k = m
          · rw [hkeq, if_pos (le_rfl), pref_succ u' m]
            have hpm : pref u' m = pref u' (m - 1) + B' := by
              have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
            have hmul : (m - 1) * B' = (m - 2) * B' + B' := by
              conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          · rw [if_neg (by omega), pref_succ u' k]
  have hjv_1 : 1 = 0 ∨ row z 1 + 1 ≤ row z (1 - 1) := by
    right
    have hmn : m < n := by
      by_contra hge; have := row_eq_zero_of_ge u' (show n ≤ m by omega); omega
    unfold z; rw [row_ofFun, row_ofFun]
    simp only [Nat.sub_self, show 0 < n by omega, show 1 < n by omega, ↓reduceIte, fz,
               show (1 : ℕ) ≠ 0 by omega, show 1 < m by omega]
    omega
  have hjv_m : row z (m + 1) < row z m := by
    have hrv_anti := row_anti v' (show m ≤ m + 1 by omega)
    have hr_vm : row v' m = row u' m - 1 := by
      rw [row_eq_pref_sub, hoth' (m + 1) (by omega), hvm', pref_succ u' m]; omega
    have hr_vm1 : row v' (m + 1) = row u' (m + 1) := by
      rw [row_eq_pref_sub, row_eq_pref_sub, hoth' (m + 1) (by omega), hoth' (m + 2) (by omega)]
    have hmn : m < n := by
      by_contra hge; have := row_eq_zero_of_ge u' (show n ≤ m by omega); omega
    have hrz_m : row z m = row u' m := by
      unfold z; rw [row_ofFun]; simp [hmn, fz, show m ≠ 0 by omega]
    have hrz_m1 : row z (m + 1) = row u' (m + 1) := by
      unfold z; rw [row_ofFun]
      split_ifs with hlt
      · simp [fz, show m + 1 ≠ 0 by omega, show ¬ (m + 1 < m) by omega]
      · rw [row_eq_zero_of_ge u' (by omega)]
    omega
  let jv : Nat.Partition n := moveBox z 1 m (by omega) hjv_1 hjv_m
  have hjoin : θ z jv := cong_join_step hθ z huv'
    (join_eq_right (fun k => by
      change pref u' k ≤ pref z k; rw [hpref_z]
      by_cases hk0 : k = 0
      · subst hk0; simp [pref_zero]
      · by_cases hkm : k ≤ m
        · rw [if_neg hk0, if_pos hkm]
          have htail : (m - k) * B' ≤ ∑ i ∈ Finset.Ico k m, row u' i := by
            calc (m - k) * B' = ∑ _i ∈ Finset.Ico k m, B' := by simp [Nat.card_Ico]
              _ ≤ ∑ i ∈ Finset.Ico k m, row u' i := Finset.sum_le_sum (fun i hi =>
                  row_anti u' (by have := (Finset.mem_Ico.mp hi).2; omega))
          have hsp : pref u' k + ∑ i ∈ Finset.Ico k m, row u' i = pref u' m := by
            unfold pref; exact Finset.sum_range_add_sum_Ico _ hkm
          have hpm : pref u' m = pref u' (m - 1) + B' := by
            have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
          have hmul1 : (m - 1) * B' = (m - 2) * B' + B' := by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
            rw [Nat.add_mul, one_mul]
          have hmul2 : (k - 1) * B' + (m - k) * B' = (m - 1) * B' := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · rw [if_neg hk0, if_neg hkm]))
    (join_eq_of_isJoin
      (fun k => by
        change pref v' k ≤ pref jv k; dsimp only [jv]; rw [pref_moveBox, hpref_z]
        by_cases hk0 : k = 0
        · subst hk0; simp [pref_zero]
        · by_cases hkm : k ≤ m
          · rw [if_neg hk0, if_pos hkm]
            by_cases hk1 : k = 1
            · subst hk1; rw [hoth' 1 (by omega)]; simp
              have htail : (m - 2) * B' ≤ ∑ i ∈ Finset.Ico 1 (m - 1), row u' i := by
                calc (m - 2) * B' = ∑ _i ∈ Finset.Ico 1 (m - 1), B' := by simp [Nat.card_Ico]; congr 1; omega
                  _ ≤ ∑ i ∈ Finset.Ico 1 (m - 1), row u' i := Finset.sum_le_sum (fun i hi =>
                      row_anti u' (by have := (Finset.mem_Ico.mp hi).2; omega))
              have hsp : pref u' 1 + ∑ i ∈ Finset.Ico 1 (m - 1), row u' i = pref u' (m - 1) := by
                unfold pref; exact Finset.sum_range_add_sum_Ico _ (by omega)
              omega
            · rw [if_pos (by omega)]
              by_cases hkeq : k = m
              · rw [hkeq, hvm']
                have hpm : pref u' m = pref u' (m - 1) + B' := by
                  have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
                have hmul1 : (m - 1) * B' = (m - 2) * B' + B' := by
                  conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
                  rw [Nat.add_mul, one_mul]
                omega
              · rw [hoth' k hkeq]
                have htail : (m - k) * B' ≤ ∑ i ∈ Finset.Ico k m, row u' i := by
                  calc (m - k) * B' = ∑ _i ∈ Finset.Ico k m, B' := by simp [Nat.card_Ico]
                    _ ≤ ∑ i ∈ Finset.Ico k m, row u' i := Finset.sum_le_sum (fun i hi =>
                        row_anti u' (by have := (Finset.mem_Ico.mp hi).2; omega))
                have hsp : pref u' k + ∑ i ∈ Finset.Ico k m, row u' i = pref u' m := by
                  unfold pref; exact Finset.sum_range_add_sum_Ico _ hkm
                have hpm : pref u' m = pref u' (m - 1) + B' := by
                  have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
                have hmul1 : (m - 1) * B' = (m - 2) * B' + B' := by
                  conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
                  rw [Nat.add_mul, one_mul]
                have hmul2 : (k - 1) * B' + (m - k) * B' = (m - 1) * B' := by
                  rw [← Nat.add_mul]; congr 1; omega
                omega
          · rw [if_neg hk0, if_neg hkm, if_neg (by omega), hoth' k (by omega)])
      (fun k => by
        change pref z k ≤ pref jv k; dsimp only [jv]; rw [pref_moveBox]; split_ifs <;> omega)
      (fun x hvx hzx k => by
        change pref jv k ≤ pref x k; dsimp only [jv]; rw [pref_moveBox]
        by_cases hmid : 2 ≤ k ∧ k ≤ m
        · rw [if_pos hmid]
          by_contra hlt
          have hxk : pref x k ≤ A0 + (k - 1) * B' := by
            rw [hpref_z, if_neg (by omega), if_pos hmid.2] at hlt; omega
          have hx1 : A0 ≤ pref x 1 := by
            have hx1' := hzx 1; change pref z 1 ≤ pref x 1 at hx1'
            rw [hpref_z] at hx1'; simp [show 1 ≤ m by omega] at hx1'; omega
          have hxm : A0 + (m - 1) * B' + 1 ≤ pref x m := by
            have hxm' := hvx m; change pref v' m ≤ pref x m at hxm'
            have hpm : pref u' m = pref u' (m - 1) + B' := by
              have hps := pref_succ u' (m - 1); rwa [show m - 1 + 1 = m by omega] at hps
            have hmul1 : (m - 1) * B' = (m - 2) * B' + B' := by
              conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          have hrx_le : row x (k - 1) ≤ B' := by
            by_contra hgt
            have hge_B1 : B' + 1 ≤ row x (k - 1) := by omega
            have hsum_ge : (k - 1) * (B' + 1) ≤ ∑ i ∈ Finset.Ico 1 k, row x i := by
              calc (k - 1) * (B' + 1) = ∑ _i ∈ Finset.Ico 1 k, (B' + 1) := by simp [Nat.card_Ico]
                _ ≤ ∑ i ∈ Finset.Ico 1 k, row x i := Finset.sum_le_sum (fun i hi =>
                    le_trans hge_B1 (row_anti x (by have := (Finset.mem_Ico.mp hi).2; omega)))
            have hsp : pref x 1 + ∑ i ∈ Finset.Ico 1 k, row x i = pref x k := by
              unfold pref; exact Finset.sum_range_add_sum_Ico _ (by omega)
            have : (k - 1) * (B' + 1) = (k - 1) * B' + (k - 1) := by rw [Nat.mul_add, mul_one]
            omega
          have htail_le : ∑ i ∈ Finset.Ico k m, row x i ≤ (m - k) * B' := by
            calc ∑ i ∈ Finset.Ico k m, row x i
                ≤ ∑ _i ∈ Finset.Ico k m, B' := Finset.sum_le_sum (fun i hi =>
                    le_trans (row_anti x (by have := (Finset.mem_Ico.mp hi).1; omega)) hrx_le)
              _ = (m - k) * B' := by simp [Nat.card_Ico]
          have hsp : pref x k + ∑ i ∈ Finset.Ico k m, row x i = pref x m := by
            unfold pref; exact Finset.sum_range_add_sum_Ico _ hmid.2
          have hmul2 : (k - 1) * B' + (m - k) * B' = (m - 1) * B' := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · rw [if_neg hmid]; exact hzx k))
  let w : Nat.Partition n := mkPart [A0, B' + 1] (n - A0 - B' - 1) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
  have hm_step : θ (meet z w) (meet jv w) := ((isCong_iff θ).mp hθ z jv w hjoin).2
  have hmv2 : pref (meet jv w) 2 = pref (meet z w) 2 + 1 := by
    rw [pref_meet, pref_meet, pref_moveBox, hpref_z, pref_mkPart]
    simp [show 2 ≤ m by omega]
  have hmoth : ∀ k, k ≠ 2 → pref (meet jv w) k = pref (meet z w) k := by
    intro k hk
    rw [pref_meet, pref_meet, pref_moveBox, hpref_z, pref_mkPart]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · have hk3 : 3 ≤ k := by omega
        by_cases hkm : k ≤ m
        · simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [if_pos (by omega), if_neg hk0, if_pos hkm, if_neg (by omega)]
          have hle1 : B' + 1 + (k - 2) ≤ (k - 1) * B' := by
            have hmul : (k - 1) * B' = B' + (k - 2) * B' := by
              conv_lhs => rw [show k - 1 = 1 + (k - 2) by omega]
              rw [Nat.add_mul, one_mul]
            have hge2 : (k - 2) * 2 ≤ (k - 2) * B' := Nat.mul_le_mul_left (k - 2) hB'
            omega
          omega
        · rw [if_neg (by omega)]
  have hm2_val : pref (meet z w) 2 = A0 + B' := by
    rw [pref_meet, hpref_z, pref_mkPart]
    simp [show 2 ≤ m by omega]
  exact m2_forces_e1 hn hθ hmv2 hmoth (by omega) (by omega) hm_step

/-- Any Type H cover `(u, v) ∉ thetaN` forces `e1`. -/
lemma typeH_forces_e1 {n : ℕ} (hn : 13 ≤ n) {θ : Setoid (Nat.Partition n)} (hθ : IsCong θ)
    {u v : Nat.Partition n} (hH : IsTypeH u v) (hnot : ¬ thetaN hn u v) (huv : θ u v) :
    θ (e1 hn).1 (e1 hn).2 := by
  rcases hH with ⟨m, hm1, hvm, hother⟩
  -- Note row v (m - 1) = row u (m - 1) + 1, row v m = row u m - 1, other rows equal!
  have hrow_v : ∀ i, row v i =
      if i = m - 1 then row u (m - 1) + 1 else if i = m then row u m - 1 else row u i := by
    intro i
    rw [row_eq_pref_sub v i, row_eq_pref_sub u i]
    by_cases h1 : i = m - 1
    · rw [h1, if_pos rfl]
      have heq : m - 1 + 1 = m := by omega
      rw [heq, hvm, hother (m - 1) (by omega)]
      have hpm := pref_succ u (m - 1); rw [heq] at hpm
      have := pref_mono u (show m - 1 ≤ m by omega)
      omega
    · by_cases h2 : i = m
      · rw [h2, if_neg (by omega), if_pos rfl]
        rw [hother (m + 1) (by omega), hvm]
        have hpm := pref_succ u m
        have hle : pref v m ≤ pref v (m + 1) := pref_mono v (by omega)
        rw [hvm, hother (m + 1) (by omega)] at hle
        omega
      · rw [hother (i + 1) (by omega), hother i (by omega)]
        simp [h1, h2]
  have hrm_pos : 1 ≤ row u m := by
    have hle : pref v m ≤ pref v (m + 1) := pref_mono v (by omega)
    rw [hvm, hother (m + 1) (by omega), pref_succ u m] at hle
    omega
  -- Helper: if row u (m - 1) = 2 (so v moves 1 box from col ≤ 2 to col 3), check phiBot!
  have hconj_row_eq : ∀ (r : ℕ), row u (m - 1) = r →
      (∀ j, 1 ≤ j → col v j = if j = r + 1 then col u j + 1 else if j = row u m then col u j - 1 else col u j) := by
    intro r hr j hj
    have hrm_le : row u m ≤ r := hr ▸ row_anti u (by omega)
    have hmn : m < n := by
      by_contra hge
      have := row_eq_zero_of_ge u (show n ≤ m by omega); omega
    rw [col_eq_card_row v hj, col_eq_card_row u hj]
    by_cases h1 : j = r + 1
    · subst h1
      simp only [↓reduceIte]
      have heq : (Finset.range n).filter (fun i => r + 1 ≤ row v i) =
          insert (m - 1) ((Finset.range n).filter (fun i => r + 1 ≤ row u i)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hrow_v]
        constructor
        · rintro ⟨hin, hi⟩
          by_cases him : i = m - 1
          · exact Or.inl him
          · right; refine ⟨hin, ?_⟩; split_ifs at hi <;> subst_vars <;> omega
        · rintro (rfl | ⟨hin, hi⟩)
          · exact ⟨by omega, by simp [hr]⟩
          · refine ⟨hin, ?_⟩; split_ifs <;> subst_vars <;> omega
      have hnot_in : m - 1 ∉ (Finset.range n).filter (fun i => r + 1 ≤ row u i) := by
        simp only [Finset.mem_filter]; omega
      rw [heq, Finset.card_insert_of_notMem hnot_in]
    · by_cases h2 : j = row u m
      · subst h2
        simp only [h1, ↓reduceIte]
        have heq : (Finset.range n).filter (fun i => row u m ≤ row u i) =
            insert m ((Finset.range n).filter (fun i => row u m ≤ row v i)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hrow_v]
          constructor
          · rintro ⟨hin, hi⟩
            by_cases him : i = m
            · exact Or.inl him
            · right; refine ⟨hin, ?_⟩; split_ifs <;> subst_vars <;> omega
          · rintro (rfl | ⟨hin, hi⟩)
            · exact ⟨hmn, le_rfl⟩
            · refine ⟨hin, ?_⟩; split_ifs at hi <;> subst_vars <;> omega
        have hnot_in : m ∉ (Finset.range n).filter (fun i => row u m ≤ row v i) := by
          simp only [Finset.mem_filter, hrow_v]
          have : m ≠ m - 1 := by omega
          simp [this]; omega
        rw [heq, Finset.card_insert_of_notMem hnot_in]; omega
      · simp only [h1, h2, ↓reduceIte]
        congr 1; ext i; simp only [Finset.mem_filter, hrow_v]
        constructor <;> (rintro ⟨hin, hi⟩; refine ⟨hin, ?_⟩; split_ifs at * <;> subst_vars <;> omega)
  have hphiBot_of_col3 : row u (m - 1) ≤ 2 → 2 ≤ row u m → n - 3 ≤ pref (conj v) 2 → thetaN hn u v := by
    intro hle2 hrm2 hcv2
    right
    unfold phiBot
    rw [phiTop_eq_iff]
    set r := row u (m - 1)
    have hcd := hconj_row_eq r rfl
    have hrm_le : row u m ≤ r := row_anti u (by omega)
    have hcol_ge4 : ∀ j, 4 ≤ j → col v j = col u j := fun j hj => by
      rw [hcd j (by omega)]; split_ifs <;> omega
    have hpref_ge3 : ∀ k, 3 ≤ k → pref (conj v) k = pref (conj u) k := by
      intro k hk
      have h3 : pref (conj v) 3 = pref (conj u) 3 := by
        rw [pref_succ, pref_succ, pref_succ, pref_zero, pref_succ, pref_succ, pref_succ, pref_zero]
        simp only [row_conj, Nat.zero_add, Nat.reduceAdd]
        have c1 := hcd 1 (by omega); have c2 := hcd 2 (by omega); have c3 := hcd 3 (by omega)
        have hrm_pos_col : 1 ≤ col u (row u m) := by
          rw [col_eq_card_row u hrm_pos]
          have hmn : m < n := by
            by_contra hge; have := row_eq_zero_of_ge u (show n ≤ m by omega); omega
          exact Finset.card_pos.mpr ⟨m, by simp [hmn]⟩
        have hr2 : r = 2 := by omega
        have hrm2' : row u m = 2 := by omega
        simp only [hr2, hrm2', Nat.reduceAdd, OfNat.one_ne_ofNat, ↓reduceIte,
                   show (2 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 2 by decide] at c1 c2 c3 hrm_pos_col
        omega
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk3 : k + 1 = 3
        · rw [hk3]; exact h3
        · rw [pref_succ, pref_succ, ih (by omega), row_conj, row_conj, hcol_ge4 (k + 1) (by omega)]
    have hdom_c : Dom (conj v) (conj u) := (dom_conj_iff u v).mpr (fun k => by
      change pref u k ≤ pref v k
      by_cases hkm : k = m
      · rw [hkm, hvm]; omega
      · rw [hother k hkm])
    have hc1_eq : min (pref (conj u) 1) (n - 5) = min (pref (conj v) 1) (n - 5) := by
      have : pref (conj v) 1 = pref (conj u) 1 := by
        rw [pref_succ, pref_zero, pref_succ, pref_zero, row_conj, row_conj, hcd 1 (by omega)]
        simp [show r ≠ 0 by omega, show 1 ≠ row u m by omega]
      rw [this]
    refine ⟨⟨by omega, ?_, fun k hk => le_of_eq (hpref_ge3 k hk).symm⟩,
            ⟨by omega, ?_, fun k hk => le_of_eq (hpref_ge3 k hk)⟩⟩
    · have := hdom_c 2; change pref (conj v) 2 ≤ pref (conj u) 2 at this; omega
    · have := hdom_c 2; change pref (conj v) 2 ≤ pref (conj u) 2 at this; omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    set t := pref u 1
    have ht_le : t ≤ n - 6 := by
      by_contra hgt
      apply hnot; left; rw [phiTop_eq_iff]
      refine ⟨⟨by omega, by rw [hother 2 (by omega)], fun k hk => le_of_eq (hother k (by omega)).symm⟩,
              ⟨by omega, by rw [hother 2 (by omega)], fun k hk => le_of_eq (hother k (by omega))⟩⟩
    have hru1_ge2 : 2 ≤ row u 1 := by
      by_contra hlt
      have hr1 : row u 1 = 1 := by omega
      have hrv1 : row v 1 = 0 := by rw [hrow_v 1]; simp [hr1]
      have hge0 : ∀ i ≥ 1, row v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hrv1 ▸ row_anti v hi)
      have hvn : pref v n = pref v 1 := by
        unfold pref; rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n by omega)]
        have hz : ∑ i ∈ Finset.Ico 1 n, row v i = 0 :=
          Finset.sum_eq_zero (fun i hi => hge0 i (Finset.mem_Ico.mp hi).1)
        omega
      rw [pref_n_eq] at hvn; omega
    have ht_ge3 : 3 ≤ t := by
      by_contra hlt
      have hr0 : row u 0 ≤ 2 := by rw [row_eq_pref_sub, pref_zero]; simp only [Nat.zero_add]; omega
      have hcv2 : n - 3 ≤ pref (conj v) 2 := by
        rw [pref_conj_eq_sum_min]
        have hsum_eq : ∑ i ∈ Finset.range n, row v i = n := pref_n_eq v
        have hle : ∑ i ∈ Finset.range n, row v i ≤ (∑ i ∈ Finset.range n, min (row v i) 2) + 1 := by
          have h0 : row v 0 ≤ min (row v 0) 2 + 1 := by rw [hrow_v 0]; simp <;> omega
          have hrest : ∀ i ∈ Finset.Ico 1 n, row v i ≤ min (row v i) 2 := fun i hi => by
            have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
            have hrv1 : row v 1 ≤ 1 := by
              rw [hrow_v 1]; simp
              have := row_anti u (show 0 ≤ 1 by omega); omega
            have := row_anti v hi1
            omega
          rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n by omega),
              ← Finset.sum_range_add_sum_Ico (fun i => min (row v i) 2) (show 1 ≤ n by omega)]
          have h1 := Finset.sum_le_sum hrest
          simp only [Finset.sum_range_one]
          omega
        omega
      exact hnot (hphiBot_of_col3 hr0 hru1_ge2 hcv2)
    -- Meet (u, v) with w = [t + 1] + 1^{n - t - 1} -> partH1 t!
    let w : Nat.Partition n := (partH1 t (by omega) (by omega)).2
    have hH1 : θ (partH1 t (by omega) (by omega)).1 (partH1 t (by omega) (by omega)).2 :=
      cong_meet_step hθ w huv
        (meet_eq_of_pref (fun k => by
          dsimp only [w, partH1]; simp only [pref_mkPart]
          have hu2 : t + 2 ≤ pref u 2 := by rw [pref_succ u 1]; omega
          have hstep : ∀ d : ℕ, min n (t + 2 + d) ≤ pref u (2 + d) := by
            intro d; induction d with
            | zero => simp <;> omega
            | succ d ih =>
              by_cases hfull : pref u (2 + d) = n
              · have := pref_ge_n_of_eq u hfull (show 2 + d ≤ 2 + (d + 1) by omega); omega
              · have hst := pref_succ_ge_of_lt_n u (2 + d) (lt_of_le_of_ne (pref_le_n u _) hfull)
                rw [show 2 + d + 1 = 2 + (d + 1) by omega] at hst; omega
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp <;> omega
          | k + 2 =>
            have hst := hstep k; rw [show 2 + k = k + 2 by omega] at hst
            simp; split_ifs <;> omega))
        (meet_eq_of_pref (fun k => by
          dsimp only [w, partH1]; rw [pref_mkPart]
          have hv2 : t + 2 ≤ pref v 2 := by rw [hother 2 (by omega), pref_succ u 1]; omega
          have hstep : ∀ d : ℕ, min n (t + 2 + d) ≤ pref v (2 + d) := by
            intro d; induction d with
            | zero => simp <;> omega
            | succ d ih =>
              by_cases hfull : pref v (2 + d) = n
              · have := pref_ge_n_of_eq v hfull (show 2 + d ≤ 2 + (d + 1) by omega); omega
              · have hst := pref_succ_ge_of_lt_n v (2 + d) (lt_of_le_of_ne (pref_le_n v _) hfull)
                rw [show 2 + d + 1 = 2 + (d + 1) by omega] at hst; omega
          match k with
          | 0 => simp [pref_zero]
          | 1 => simp <;> omega
          | k + 2 =>
            have hst := hstep k; rw [show 2 + k = k + 2 by omega] at hst
            simp <;> omega))
    exact H1_forces_e1 hn hθ ht_ge3 ht_le hH1
  · by_cases hm_eq2 : m = 2
    · subst hm_eq2
      have ht_le : pref u 2 ≤ n - 4 := by
        by_contra hgt
        apply hnot; left; rw [phiTop_eq_iff]
        refine ⟨⟨by rw [hother 1 (by omega)], by omega, fun k hk => le_of_eq (hother k (by omega)).symm⟩,
                ⟨by rw [hother 1 (by omega)], by omega, fun k hk => le_of_eq (hother k (by omega))⟩⟩
      have hru2_ge2 : 2 ≤ row u 2 := by
        by_contra hlt
        have hr2 : row u 2 = 1 := by omega
        have hrv2 : row v 2 = 0 := by rw [hrow_v 2]; simp [hr2]
        have hge0 : ∀ i ≥ 2, row v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hrv2 ▸ row_anti v hi)
        have hvn : pref v n = pref v 2 := by
          unfold pref; rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ n by omega)]
          have hz : ∑ i ∈ Finset.Ico 2 n, row v i = 0 :=
            Finset.sum_eq_zero (fun i hi => hge0 i (Finset.mem_Ico.mp hi).1)
          omega
        rw [pref_n_eq] at hvn; omega
      have ht_ge7 : 7 ≤ pref u 2 := by
        by_contra hlt
        have hru1_le2 : row u 1 ≤ 2 := by
          have hv_anti := row_anti v (show 0 ≤ 1 by omega)
          rw [hrow_v 0, hrow_v 1] at hv_anti; simp at hv_anti
          have hp2 : pref u 2 = row u 0 + row u 1 := by
            rw [pref_succ u 1, pref_succ u 0, pref_zero]; omega
          omega
        have hru0_le4 : row u 0 ≤ 4 := by
          have hp2 : pref u 2 = row u 0 + row u 1 := by
            rw [pref_succ u 1, pref_succ u 0, pref_zero]; omega
          have := row_anti u (show 1 ≤ 2 by omega)
          omega
        have hcv2 : n - 3 ≤ pref (conj v) 2 := by
          rw [pref_conj_eq_sum_min]
          have hsum_eq : ∑ i ∈ Finset.range n, row v i = n := pref_n_eq v
          have hle : ∑ i ∈ Finset.range n, row v i ≤ (∑ i ∈ Finset.range n, min (row v i) 2) + 3 := by
            have h0 : row v 0 ≤ min (row v 0) 2 + 2 := by rw [hrow_v 0]; simp <;> omega
            have h1 : row v 1 ≤ min (row v 1) 2 + 1 := by rw [hrow_v 1]; simp <;> omega
            have hrest : ∀ i ∈ Finset.Ico 2 n, row v i ≤ min (row v i) 2 := fun i hi => by
              have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
              have hrv2 : row v 2 ≤ 1 := by
                rw [hrow_v 2]; simp
                have := row_anti u (show 1 ≤ 2 by omega); omega
              have := row_anti v hi2; omega
            rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ n by omega),
                ← Finset.sum_range_add_sum_Ico (fun i => min (row v i) 2) (show 2 ≤ n by omega)]
            have hr := Finset.sum_le_sum hrest
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            omega
          omega
        exact hnot (hphiBot_of_col3 hru1_le2 hru2_ge2 hcv2)
      exact m2_forces_e1 hn hθ hvm hother ht_ge7 ht_le huv
    · -- m ≥ 3!
      have hm3 : 3 ≤ m := by omega
      set B := row u (m - 1)
      have hB_pos : 1 ≤ B := le_trans hrm_pos (row_anti u (by omega))
      by_cases hB1 : B = 1
      · -- B = 1: row u (m - 1) = 1, row u m = 1, row v m = 0 -> pref u m = n - 1, pref v m = n!
        have hrm1 : row u m = 1 := by have := row_anti u (show m - 1 ≤ m by omega); omega
        have hrv_m : row v m = 0 := by rw [hrow_v m]; simp [show m ≠ m - 1 by omega, hrm1]
        have hge0 : ∀ i ≥ m, row v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hrv_m ▸ row_anti v hi)
        have hmn : m ≤ n := by
          by_contra hgt
          have := row_eq_zero_of_ge u (show n ≤ m by omega); omega
        have hvm_n : pref v m = n := by
          have h1 : pref v n = pref v m := by
            unfold pref; rw [← Finset.sum_range_add_sum_Ico _ hmn]
            have hz : ∑ i ∈ Finset.Ico m n, row v i = 0 :=
              Finset.sum_eq_zero (fun i hi => hge0 i (Finset.mem_Ico.mp hi).1)
            omega
          rw [pref_n_eq] at h1; omega
        have h2m_le : 2 * m ≤ n := by
          have hrm2 : 2 ≤ row u (m - 2) := by
            have hv_a := row_anti v (show m - 2 ≤ m - 1 by omega)
            rw [hrow_v (m - 2), hrow_v (m - 1)] at hv_a
            simp [show m - 2 ≠ m - 1 by omega, show m - 2 ≠ m by omega] at hv_a
            omega
          have hsum_ge : 2 * (m - 1) ≤ pref u (m - 1) := by
            unfold pref
            calc 2 * (m - 1) = ∑ _i ∈ Finset.range (m - 1), 2 := by simp [mul_comm]
              _ ≤ ∑ i ∈ Finset.range (m - 1), row u i := Finset.sum_le_sum (fun i hi => by
                  have := Finset.mem_range.mp hi
                  exact le_trans hrm2 (row_anti u (by omega)))
          have hp_m : pref u m = pref u (m - 1) + 1 := by
            have hps := pref_succ u (m - 1); rw [show m - 1 + 1 = m by omega] at hps; omega
          omega
        -- Join (u, v) with z = [n - m] + 1^m -> ([n - m] + 1^m, [n - m, 2] + 1^{m - 2}) = conj(H1(m))!
        let z : Nat.Partition n := mkPart [n - m] m (by simp) (by simp <;> omega) (by simp <;> omega)
        let b1 : Nat.Partition n := mkPart [n - m, 2] (m - 2) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
        have hjoin : θ z b1 := cong_join_step hθ z huv
          (join_eq_right (fun k => by
            change pref u k ≤ pref z k; dsimp only [z]; rw [pref_mkPart]
            have h1 : pref u (m - 1) = n - 2 := by
              have hps := pref_succ u (m - 1); rw [show m - 1 + 1 = m by omega] at hps; omega
            have hstep_back : ∀ k ≤ m - 1, pref u k ≤ n - m + (k - 1) := by
              intro k hk
              by_cases hk0 : k = 0
              · subst hk0; simp [pref_zero]
              · have htail : m - 1 - k ≤ ∑ i ∈ Finset.Ico k (m - 1), row u i := by
                  calc m - 1 - k = ∑ _i ∈ Finset.Ico k (m - 1), 1 := by simp [Nat.card_Ico]
                    _ ≤ ∑ i ∈ Finset.Ico k (m - 1), row u i := Finset.sum_le_sum (fun i hi => by
                        have := (Finset.mem_Ico.mp hi).2
                        exact le_trans (by omega) (row_anti u (by omega)))
                have hsp : pref u k + ∑ i ∈ Finset.Ico k (m - 1), row u i = pref u (m - 1) := by
                  unfold pref; exact Finset.sum_range_add_sum_Ico _ hk
                omega
            match k with
            | 0 => simp [pref_zero]
            | k + 1 =>
              by_cases hk : k + 1 ≤ m - 1
              · have := hstep_back (k + 1) hk; simp; split_ifs <;> omega
              · by_cases hkm : k + 1 = m
                · subst hkm; simp; split_ifs <;> omega
                · have := pref_le_n u (k + 1); simp; split_ifs <;> omega))
          (join_eq_of_isJoin
            (fun k => by
              change pref v k ≤ pref b1 k; dsimp only [b1]; rw [pref_mkPart]
              have h1 : pref v (m - 1) = n - 2 := by
                rw [hother (m - 1) (by omega)]
                have hps := pref_succ u (m - 1); rw [show m - 1 + 1 = m by omega] at hps; omega
              have hstep_back : ∀ k ≤ m - 1, pref v k ≤ n - m + (k - 1) := by
                intro k hk
                by_cases hk0 : k = 0
                · subst hk0; simp [pref_zero]
                · have htail : m - 1 - k ≤ ∑ i ∈ Finset.Ico k (m - 1), row v i := by
                    calc m - 1 - k = ∑ _i ∈ Finset.Ico k (m - 1), 1 := by simp [Nat.card_Ico]
                      _ ≤ ∑ i ∈ Finset.Ico k (m - 1), row v i := Finset.sum_le_sum (fun i hi => by
                          have hi2 := (Finset.mem_Ico.mp hi).2
                          have hrv_ge : 1 ≤ row v (m - 1) := by rw [hrow_v (m - 1)]; simp <;> omega
                          exact le_trans hrv_ge (row_anti v (by omega)))
                  have hsp : pref v k + ∑ i ∈ Finset.Ico k (m - 1), row v i = pref v (m - 1) := by
                    unfold pref; exact Finset.sum_range_add_sum_Ico _ hk
                  omega
              match k with
              | 0 => simp [pref_zero]
              | 1 => have := hstep_back 1 (by omega); simp <;> omega
              | k + 2 =>
                by_cases hk : k + 2 ≤ m - 1
                · have := hstep_back (k + 2) hk; simp; split_ifs <;> omega
                · have := pref_le_n v (k + 2); simp; split_ifs <;> omega)
            (fun k => by
              change pref z k ≤ pref b1 k; dsimp only [z, b1]; simp only [pref_mkPart]
              match k with
              | 0 | 1 | 2 => simp <;> omega
              | k + 3 => simp <;> omega)
            (fun x hvx hzx k => by
              change pref b1 k ≤ pref x k
              have hx1 := hzx 1; change pref z 1 ≤ pref x 1 at hx1
              have hxm := hvx m; change pref v m ≤ pref x m at hxm
              dsimp only [z] at hx1; rw [pref_mkPart] at hx1
              have hx2 : n - m + 2 ≤ pref x 2 := by
                by_contra hlt
                have hrx1 : row x 1 ≤ 1 := by rw [row_eq_pref_sub]; simp only [Nat.reduceAdd]; simp at hx1; omega
                have hsum_tail : ∑ i ∈ Finset.Ico 2 m, row x i ≤ m - 2 := by
                  calc ∑ i ∈ Finset.Ico 2 m, row x i
                      ≤ ∑ _i ∈ Finset.Ico 2 m, 1 := Finset.sum_le_sum (fun i hi =>
                          le_trans (row_anti x (by have := (Finset.mem_Ico.mp hi).1; omega)) hrx1)
                    _ = m - 2 := by simp [Nat.card_Ico]
                have hsp : pref x 2 + ∑ i ∈ Finset.Ico 2 m, row x i = pref x m := by
                  unfold pref; exact Finset.sum_range_add_sum_Ico _ (by omega)
                omega
              have hstep : ∀ d : ℕ, min n (n - m + 2 + d) ≤ pref x (2 + d) := by
                intro d; induction d with
                | zero => simp <;> omega
                | succ d ih =>
                  by_cases hfull : pref x (2 + d) = n
                  · have := pref_ge_n_of_eq x hfull (show 2 + d ≤ 2 + (d + 1) by omega); omega
                  · have hst := pref_succ_ge_of_lt_n x (2 + d) (lt_of_le_of_ne (pref_le_n x _) hfull)
                    rw [show 2 + d + 1 = 2 + (d + 1) by omega] at hst; omega
              dsimp only [b1]; rw [pref_mkPart]
              match k with
              | 0 => simp [pref_zero]
              | 1 => simp at hx1 ⊢; omega
              | k + 2 =>
                have hst := hstep k; rw [show 2 + k = k + 2 by omega] at hst
                simp; split_ifs <;> omega))
        -- Now conj z = (partH1 m).2 and conj b1 = (partH1 m).1!
        have hconj_H1 : conj (partH1 m (by omega) (by omega)).1 = b1 ∧
                        conj (partH1 m (by omega) (by omega)).2 = z := by
          constructor
          · apply ext_of_row; intro i
            dsimp only [partH1, b1]
            rw [row_conj, col_mkPart_eq _ _ _ _ _ (by omega), row_mkPart]
            match i with
            | 0 => simp <;> omega
            | 1 => simp [show 2 ≤ m by omega]
            | i + 2 =>
              simp only [List.length_cons, List.length_nil]
              have hne : i + 2 + 1 ≠ 1 := by omega
              simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil]
              by_cases hilt : i + 2 < m
              · have h1 : i + 2 + 1 ≤ m := by omega
                have h2 : ¬ (i + 2 + 1 ≤ 2) := by omega
                simp [h1, h2, show ¬ (i + 2 < 2) by omega, show i + 2 < 2 + (m - 2) by omega]
              · have h1 : ¬ (i + 2 + 1 ≤ m) := by omega
                have h2 : ¬ (i + 2 + 1 ≤ 2) := by omega
                simp [h1, h2, show ¬ (i + 2 < 2) by omega, show ¬ (i + 2 < 2 + (m - 2)) by omega]
          · apply ext_of_row; intro i
            dsimp only [partH1, z]
            rw [row_conj, col_mkPart_eq _ _ _ _ _ (by omega), row_mkPart]
            match i with
            | 0 => simp <;> omega
            | i + 1 =>
              simp only [List.length_cons, List.length_nil]
              have hne : i + 1 + 1 ≠ 1 := by omega
              simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil]
              by_cases hilt : i + 1 < 1 + m
              · have h1 : i + 1 + 1 ≤ m + 1 := by omega
                simp [h1, show ¬ (i + 1 < 1) by omega, hilt]
              · have h1 : ¬ (i + 1 + 1 ≤ m + 1) := by omega
                simp [h1, show ¬ (i + 1 < 1) by omega, hilt]
        -- Apply H1_forces_e1 to dualSetoid θ!
        have hdual_H1 : dualSetoid θ (partH1 m (by omega) (by omega)).1 (partH1 m (by omega) (by omega)).2 := by
          change θ (conj _) (conj _)
          rw [hconj_H1.1, hconj_H1.2]
          exact θ.symm hjoin
        have hdual_e1 : dualSetoid θ (e1 hn).1 (e1 hn).2 :=
          H1_forces_e1 hn (isCong_dual hθ) hm3 (by omega) hdual_H1
        change θ (conj (e1 hn).1) (conj (e1 hn).2) at hdual_e1
        rw [(conj_e1_eq_e0 hn).1, (conj_e1_eq_e0 hn).2] at hdual_e1
        exact e0_forces_e1 hn hθ (θ.symm hdual_e1)
      · -- B ≥ 2!
        have hB2 : 2 ≤ B := by omega
        -- Check the two guard conditions for (u, v):
        by_cases hspec : m = 3 ∧ B = 2 ∧ pref u 2 = n - 3
        · -- Meet (u, v) with flattest 3-row partition w3 = [q + 1]^r ++ [q]^{3 - r}!
          rcases hspec with ⟨rfl, hB_eq, hu2_eq⟩
          have hB_eq' : row u 2 = 2 := hB_eq
          have hu3_eq : pref u 3 = n - 1 := by
            have hps := pref_succ u 2; simp only [Nat.reduceAdd] at hps; omega
          have hv3_eq : pref v 3 = n := by omega
          set q := n / 3
          set r := n % 3
          have hq4 : 4 ≤ q := by omega
          have hqr : 3 * q + r = n := by omega
          let L3 : List ℕ := if r = 0 then [q, q, q] else if r = 1 then [q + 1, q, q] else [q + 1, q + 1, q]
          let w3 : Nat.Partition n := ofList L3
            (by dsimp only [L3]; split_ifs <;> (simp <;> omega))
            (by dsimp only [L3]; split_ifs <;> (simp <;> omega))
          have hw3_2 : pref w3 2 = n - q := by
            dsimp only [w3, L3]; split_ifs <;> (rw [pref_ofList_eq_sum_take]; simp <;> omega)
          have hw3_3 : pref w3 3 = n := by
            dsimp only [w3, L3]; split_ifs <;> (rw [pref_ofList_eq_sum_take]; simp <;> omega)
          have huv3 : θ (meet u w3) (meet v w3) := ((isCong_iff θ).mp hθ u v w3 huv).2
          have hvm3 : pref (meet v w3) 3 = pref (meet u w3) 3 + 1 := by
            rw [pref_meet, pref_meet, hw3_3]; omega
          have hoth3 : ∀ k, k ≠ 3 → pref (meet v w3) k = pref (meet u w3) k := fun k hk => by
            rw [pref_meet, pref_meet, hother k hk]
          have hB3 : row (meet u w3) 2 = q - 1 := by
            rw [row_eq_pref_sub]; simp only [Nat.reduceAdd]; rw [pref_meet, pref_meet, hw3_2, hw3_3]; omega
          exact m3_B2_core_forces_e1 hn hθ (by omega) hvm3 hoth3
            (by change 2 ≤ row (meet u w3) 2; omega)
            (fun _ h => by omega) huv3
        · -- Check why (m = 3 ∧ B = 2 ∧ pref u 2 = 6) is impossible (it lies in ker phiBot!)
          have hguard : m = 3 → row u 2 = 2 → pref u 2 ≠ n - 3 ∧ pref u 2 ≠ 6 := by
            intro hm_3 hB_2
            refine ⟨fun h => hspec ⟨hm_3, by dsimp only [B]; rw [hm_3]; exact hB_2, h⟩, fun h6 => ?_⟩
            subst hm_3
            have hB_eq : B = 2 := hB_2
            have hru1_ge3 : 3 ≤ row u 1 := by
              have hva := row_anti v (show 1 ≤ 2 by omega)
              rw [hrow_v 1, hrow_v 2] at hva; simp at hva; omega
            have hru01 : row u 0 + row u 1 = 6 := by
              rw [pref_succ u 1, pref_succ u 0, pref_zero] at h6; omega
            have hru0_3 : row u 0 = 3 := by have := row_anti u (show 0 ≤ 1 by omega); omega
            have hru1_3 : row u 1 = 3 := by omega
            have hrv_le3 : ∀ i, row v i ≤ 3 := fun i => by
              have h0 : row v 0 = 3 := by rw [hrow_v 0]; simp <;> omega
              exact h0 ▸ row_anti v (Nat.zero_le i)
            have hrv3_le1 : row v 3 ≤ 1 := by
              rw [hrow_v 3]; simp
              have := row_anti u (show 2 ≤ 3 by omega); omega
            have hcv2 : n - 3 ≤ pref (conj v) 2 := by
              rw [pref_conj_eq_sum_min]
              have hsum_eq : ∑ i ∈ Finset.range n, row v i = n := pref_n_eq v
              have hle : ∑ i ∈ Finset.range n, row v i ≤ (∑ i ∈ Finset.range n, min (row v i) 2) + 3 := by
                have h0 : row v 0 ≤ min (row v 0) 2 + 1 := by have := hrv_le3 0; omega
                have h1 : row v 1 ≤ min (row v 1) 2 + 1 := by have := hrv_le3 1; omega
                have h2 : row v 2 ≤ min (row v 2) 2 + 1 := by have := hrv_le3 2; omega
                have hrest : ∀ i ∈ Finset.Ico 3 n, row v i ≤ min (row v i) 2 := fun i hi => by
                  have := row_anti v (Finset.mem_Ico.mp hi).1; omega
                rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ n by omega),
                    ← Finset.sum_range_add_sum_Ico (fun i => min (row v i) 2) (show 3 ≤ n by omega)]
                have hr := Finset.sum_le_sum hrest
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
                omega
              omega
            have hru3_eq2 : row u 3 = 2 := by
              by_contra hne
              have hr3 : row u 3 = 1 := by have := row_anti u (show 2 ≤ 3 by omega); omega
              have hrv3 : row v 3 = 0 := by rw [hrow_v 3]; simp [hr3]
              have hge0 : ∀ i ≥ 3, row v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hrv3 ▸ row_anti v hi)
              have hvn : pref v n = pref v 3 := by
                unfold pref; rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ n by omega)]
                have hz : ∑ i ∈ Finset.Ico 3 n, row v i = 0 :=
                  Finset.sum_eq_zero (fun i hi => hge0 i (Finset.mem_Ico.mp hi).1)
                omega
              rw [pref_n_eq] at hvn
              have hv3 : pref v 3 = 9 := by rw [hvm, pref_succ u 2]; omega
              omega
            exact hnot (hphiBot_of_col3 (by omega) (by omega) hcv2)
          exact m3_B2_core_forces_e1 hn hθ hm3 hvm hother hB2 hguard huv

lemma meetIrr_thetaN {n : ℕ} (hn : 13 ≤ n) : MeetIrr (thetaN hn) := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply not_thetaN_e1 hn
    rw [htop]; trivial
  · intro θ₁ θ₂ h1 h2 hinf
    by_contra hboth
    push_neg at hboth
    have hle1 : ∀ a b, thetaN hn a b → θ₁ a b := fun a b h => by
      rw [← hinf] at h; exact h.1
    have hle2 : ∀ a b, thetaN hn a b → θ₂ a b := fun a b h => by
      rw [← hinf] at h; exact h.2
    have hforce : ∀ (θ : Setoid (Nat.Partition n)), IsCong θ →
        (∀ a b, thetaN hn a b → θ a b) → θ ≠ thetaN hn → θ (e1 hn).1 (e1 hn).2 := by
      intro θ hθ hle hne
      rcases exists_cover_of_gt hn hθ hle hne with ⟨u, v, hcov, huv, hnot⟩
      rcases cover_typeH_or_typeV hcov with hH | hV
      · exact typeH_forces_e1 hn hθ hH hnot huv
      · have hnot_dual : ¬ thetaN hn (conj v) (conj u) := fun h => by
          apply hnot
          rcases h with h | h
          · exact Or.inr (by simpa [phiBot] using h.symm)
          · exact Or.inl (by simpa [phiBot, conj_conj] using h.symm)
        have hdual_e1 : dualSetoid θ (e1 hn).1 (e1 hn).2 :=
          typeH_forces_e1 hn (isCong_dual hθ) hV hnot_dual (by
            change θ (conj (conj v)) (conj (conj u))
            rw [conj_conj, conj_conj]; exact θ.symm huv)
        change θ (conj (e1 hn).1) (conj (e1 hn).2) at hdual_e1
        rw [(conj_e1_eq_e0 hn).1, (conj_e1_eq_e0 hn).2] at hdual_e1
        exact e0_forces_e1 hn hθ (θ.symm hdual_e1)
    have he1_1 : θ₁ (e1 hn).1 (e1 hn).2 := hforce θ₁ h1 hle1 hboth.1
    have he1_2 : θ₂ (e1 hn).1 (e1 hn).2 := hforce θ₂ h2 hle2 hboth.2
    have he1_inf : (θ₁ ⊓ θ₂) (e1 hn).1 (e1 hn).2 := ⟨he1_1, he1_2⟩
    rw [hinf] at he1_inf
    exact not_thetaN_e1 hn he1_inf

theorem main_proof :
    ∀ n : ℕ, 13 ≤ n →
      IsGreatest {k : ℤ | ∃ θ : Setoid (Nat.Partition n), IsCong θ ∧ MeetIrr θ ∧
          ((Nat.card (Quotient θ) : ℕ) : ℤ) = k}
        ((Fintype.card (Nat.Partition n) : ℤ) - 4 * n + 7 - (-1) ^ n) := by
  intro n hn
  constructor
  · exact ⟨thetaN hn, isCong_thetaN hn, meetIrr_thetaN hn, card_quotient_thetaN hn⟩
  · rintro k ⟨θ, hθ, hirr, rfl⟩
    rw [← card_quotient_thetaN hn]
    have h12 := twelve_le_card_quotient_thetaN hn
    rcases thetaN_le_or_card_le_12 hn hθ hirr with hle | hcard12
    · have hsurj : Function.Surjective
          (Quotient.lift (Quotient.mk θ) (fun a b h => Quotient.sound (hle a b h)) :
            Quotient (thetaN hn) → Quotient θ) := by
        intro q
        induction q using Quotient.ind with
        | _ p => exact ⟨Quotient.mk (thetaN hn) p, rfl⟩
      have hcard := Nat.card_le_card_of_surjective _ hsurj
      exact Int.ofNat_le.mpr hcard
    · exact Int.ofNat_le.mpr (le_trans hcard12 h12)

end OMA.S_oeis_a398693.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a398693.main :=
  OMA.S_oeis_a398693.Proof.main_proof

import OMAStatements.S_mo_393003

namespace OMA.S_mo_393003

private theorem height_prefix (i : ℕ) (w v : List ℕ) (q : ℕ) (hq : q ≤ w.length) :
    height i (w ++ v) q = height i w q := by
  simp [height, List.take_append, Nat.sub_eq_zero_of_le hq]

private theorem height_add (i : ℕ) (w v : List ℕ) (q : ℕ) :
    height i (w ++ v) (w.length + q) = height i w w.length + height i v q := by
  simp [height, List.take_append, List.take_of_length_le (by simp : (w.map (increment i)).length ≤ w.length+q)]

private theorem height_snoc (i : ℕ) (w : List ℕ) (a : ℕ) :
    height i (w ++ [a]) ((w ++ [a]).length) = height i w w.length + increment i a := by
  simpa [height, List.take_length] using height_add i w [a] 1

private theorem signature_append (i : ℕ) (x y : List (ℕ × ℕ)) (p n : List ℕ) :
    signature i (x ++ y) p n =
      signature i y (signature i x p n).1 (signature i x p n).2 := by
  induction x generalizing p n with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨j, a⟩
    simp only [List.cons_append, signature]
    split
    · exact ih _ _
    · split
      · cases p <;> apply ih
      · exact ih _ _

private theorem openPositions_snoc (i : ℕ) (w : List ℕ) (a : ℕ) :
    openPositions i (w ++ [a]) =
      signature i [(w.length,a)] (openPositions i w).1 (openPositions i w).2 := by
  simp [openPositions, List.zipIdx_append, signature_append]

private def Valid (i : ℕ) (w p n : List ℕ) : Prop :=
  height i w w.length = (p.length : ℤ) - n.length ∧
  (∀ q ≤ w.length, -(n.length : ℤ) ≤ height i w q) ∧
  (∀ k, n.head? = some k →
    stepInFirstMinimum i w k ∧ height i w (k+1) = -(n.length : ℤ)) ∧
  (∀ k, p.getLast? = some k →
    stepOutOfLastMinimum i w k ∧ height i w k = -(n.length : ℤ))

private theorem stableMin {i : ℕ} {w p n : List ℕ} (h : Valid i w p n)
    (a : ℕ) (p' : List ℕ)
    (hend : height i w w.length + increment i a = (p'.length : ℤ) - n.length)
    (hpos : ∀ k, p'.getLast? = some k →
      p.getLast? = some k ∨ (k = w.length ∧ height i w w.length = -(n.length : ℤ))) :
    Valid i (w ++ [a]) p' n := by
  have hlength : (w ++ [a]).length = w.length+1 := by simp
  have hfinal := height_snoc i w a
  have hlow : -(n.length : ℤ) ≤ height i (w ++ [a]) ((w ++ [a]).length) := by
    rw [hfinal, hend]
    omega
  refine ⟨hfinal.trans hend, ?_, ?_, ?_⟩
  · intro q hq
    by_cases ho : q ≤ w.length
    · rw [height_prefix _ _ _ _ ho]
      exact h.2.1 q ho
    · have : q = (w ++ [a]).length := by omega
      rwa [this]
  · intro k hk
    obtain ⟨⟨hklen, hneg, hmin, hfirst⟩, he⟩ := h.2.2.1 k hk
    have hkp : k+1 ≤ w.length := by omega
    have he' := height_prefix i w [a] (k+1) hkp
    refine ⟨⟨by omega, he'.trans_lt hneg, ?_, ?_⟩, he'.trans he⟩
    · intro q hq
      by_cases ho : q ≤ w.length
      · rw [he', height_prefix _ _ _ _ ho]
        exact hmin q ho
      · have : q = (w ++ [a]).length := by omega
        rw [he', he, this]
        exact hlow
    · intro q hq
      rw [he', height_prefix _ _ _ _ (by omega)]
      exact hfirst q hq
  · intro k hk
    have hnon : 0 < p'.length := by
      cases p' with
      | nil => simp at hk
      | cons x xs => simp
    have hhigh : -(n.length : ℤ) < height i (w ++ [a]) ((w ++ [a]).length) := by
      rw [hfinal, hend]
      omega
    rcases hpos k hk with ho | ⟨rfl, he⟩
    · obtain ⟨⟨hklen, hmin, hlast⟩, he⟩ := h.2.2.2 k ho
      have he' := height_prefix i w [a] k (by omega)
      refine ⟨⟨by omega, ?_, ?_⟩, he'.trans he⟩
      · intro q hq
        by_cases hq' : q ≤ w.length
        · rw [he', height_prefix _ _ _ _ hq']
          exact hmin q hq'
        · have : q = (w ++ [a]).length := by omega
          rw [he', he, this]
          exact hlow
      · intro q hkq hq
        by_cases hq' : q ≤ w.length
        · rw [he', height_prefix _ _ _ _ hq']
          exact hlast q hkq hq'
        · have : q = (w ++ [a]).length := by omega
          rw [he', he, this]
          exact hhigh
    · have he' := height_prefix i w [a] w.length (by omega)
      refine ⟨⟨by omega, ?_, ?_⟩, he'.trans he⟩
      · intro q hq
        rw [he', he]
        by_cases hq' : q ≤ w.length
        · rw [height_prefix _ _ _ _ hq']
          exact h.2.1 q hq'
        · have : q = (w ++ [a]).length := by omega
          rwa [this]
      · intro q hq hq'
        have : q = (w ++ [a]).length := by omega
        rw [he', he, this]
        exact hhigh

private theorem deeperMin {i : ℕ} {w n : List ℕ} (h : Valid i w [] n) (a : ℕ)
    (ha : increment i a = -1) : Valid i (w ++ [a]) [] (w.length :: n) := by
  have hlength : (w ++ [a]).length = w.length+1 := by simp
  have hf := height_snoc i w a
  rw [h.1, ha] at hf
  have he : height i (w ++ [a]) ((w ++ [a]).length) = -((w.length :: n).length : ℤ) := by
    simp only [List.length_nil, Nat.cast_zero, zero_sub] at hf
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega
  refine ⟨by simpa using he, ?_, ?_, by simp⟩
  · intro q hq
    by_cases hq' : q ≤ w.length
    · rw [height_prefix _ _ _ _ hq']
      have hh := h.2.1 q hq'
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · rw [show q = (w ++ [a]).length by omega, he]
  · intro k hk
    simp only [List.head?_cons, Option.some.injEq] at hk
    subst k
    refine ⟨⟨by omega, by rw [← hlength, he]; simp; omega, ?_, ?_⟩, ?_⟩
    · intro q hq
      rw [← hlength, he]
      by_cases hq' : q ≤ w.length
      · rw [height_prefix _ _ _ _ hq']
        have := h.2.1 q hq'
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · rw [show q = (w ++ [a]).length by omega, he]
    · intro q hq
      rw [← hlength, he, height_prefix _ _ _ _ hq]
      have := h.2.1 q hq
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · rw [← hlength, he]

private theorem openPositions_valid (i : ℕ) (w : List ℕ) :
    Valid i w (openPositions i w).1 (openPositions i w).2 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [openPositions, signature, List.zipIdx_nil, List.map_nil]
    simp [Valid, height]
  | append_singleton w a ih =>
    rw [openPositions_snoc]
    generalize he : openPositions i w = s at *
    rcases s with ⟨p,n⟩
    simp only at ih
    simp only [signature]
    by_cases ha : a = i
    · simp only [ha, ↓reduceIte, signature]
      apply stableMin ih
      · rw [ih.1]
        simp only [increment, ha, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · intro k hk
        cases p with
        | nil =>
          right
          simp only [List.getLast?_singleton, Option.some.injEq] at hk
          exact ⟨hk.symm, by simpa using ih.1⟩
        | cons b ps =>
          exact Or.inl (by simpa using hk)
    · simp only [ha, ↓reduceIte]
      by_cases hb : a = i+1
      · simp only [hb, ↓reduceIte]
        cases p with
        | nil =>
          simp only [signature]
          exact deeperMin ih _ (by simp [increment, ha, hb])
        | cons b ps =>
          simp only [signature]
          apply stableMin ih
          · rw [ih.1]
            simp only [increment, ha, hb, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
            omega
          · intro k hk
            cases ps with
            | nil => simp at hk
            | cons c cs => exact Or.inl (by simpa using hk)
      · simp only [hb, ↓reduceIte, signature]
        apply stableMin ih
        · simpa [increment, ha, hb] using ih.1
        · exact fun _ h => Or.inl h

private theorem unique_in {i : ℕ} {w : List ℕ} {p q : ℕ}
    (hp : stepInFirstMinimum i w p) (hq : stepInFirstMinimum i w q) : p = q := by
  rcases hp with ⟨hp, _, hpm, hpf⟩
  rcases hq with ⟨hq, _, hqm, hqf⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_ge (hpm (q+1) (by omega))) (hqf (p+1) (by omega))
  · exact (not_lt_of_ge (hqm (p+1) (by omega))) (hpf (q+1) (by omega))

private theorem unique_out {i : ℕ} {w : List ℕ} {p q : ℕ}
    (hp : stepOutOfLastMinimum i w p) (hq : stepOutOfLastMinimum i w q) : p = q := by
  rcases hp with ⟨hp, hpm, hpf⟩
  rcases hq with ⟨hq, hqm, hqf⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_ge (hqm p (by omega))) (hpf q h (by omega))
  · exact (not_lt_of_ge (hpm q (by omega))) (hqf p h (by omega))

private theorem agreement (i : ℕ) (w : List ℕ) (p : ℕ) :
    (stepInFirstMinimum i w p ↔ (openPositions i w).2.head? = some p) ∧
    (stepOutOfLastMinimum i w p ↔ (openPositions i w).1.getLast? = some p) := by
  have h := openPositions_valid i w
  generalize openPositions i w = s at *
  rcases s with ⟨pos, neg⟩
  refine ⟨⟨?_, fun hp => (h.2.2.1 p hp).1⟩, ⟨?_, fun hp => (h.2.2.2 p hp).1⟩⟩
  · intro hp
    cases neg with
    | nil =>
      have := h.2.1 (p+1) (by have := hp.1; omega)
      have := hp.2.1
      simp at *
      omega
    | cons q qs =>
      have hq := (h.2.2.1 q rfl).1
      rw [unique_in hq hp]
      rfl
  · intro hp
    cases hopt : pos.getLast? with
    | none =>
      have hzero : pos = [] := List.getLast?_eq_none_iff.mp hopt
      have habs := hp.2.2 w.length hp.1 (by omega)
      have hmin := h.2.1 p (by have := hp.1; omega)
      have hend := h.1
      simp [hzero] at hend
      change -(neg.length : ℤ) ≤ height i w p at hmin
      omega
    | some q =>
      exact congrArg some (unique_out ((h.2.2.2 q hopt).1) hp)

end OMA.S_mo_393003

namespace OMA.S_mo_393003

private def columnWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j : ℕ) : List ℕ :=
  (List.range (μ.colLen j)).map (fun r => T r j)

private def columns (μ : YoungDiagram) : List ℕ := (List.range (μ.rowLen 0)).reverse

private def columnsWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (js : List ℕ) :
    List ℕ := js.flatMap (columnWord T)

private theorem columnLength {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j : ℕ) :
    (columnWord T j).length = μ.colLen j := by simp [columnWord]

private theorem columnGet {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j r : ℕ)
    (hr : r < (columnWord T j).length) : (columnWord T j)[r] = T r j := by
  simp [columnWord]

private theorem block_find {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (js : List ℕ)
    (p : ℕ) (hp : p < (columnsWord T js).length) :
    ∃ before j after r, js = before ++ j :: after ∧ r < μ.colLen j ∧
      p = (columnsWord T before).length + r := by
  induction js generalizing p with
  | nil => simp [columnsWord] at hp
  | cons j js ih =>
    change p < (columnWord T j ++ columnsWord T js).length at hp
    by_cases hl : p < (columnWord T j).length
    · exact ⟨[], j, js, p, rfl, by simpa [columnLength] using hl, by simp [columnsWord]⟩
    · have hr : p - (columnWord T j).length < (columnsWord T js).length := by
        simp only [List.length_append] at hp
        omega
      rcases ih _ hr with ⟨before,k,after,r,hjs,hr,he⟩
      refine ⟨j :: before, k, after, r, by simp [hjs], hr, ?_⟩
      change p = (columnWord T j ++ columnsWord T before).length + r
      simp only [List.length_append]
      omega

private theorem columnNumber {μ : YoungDiagram} {pre post : List ℕ} {j : ℕ}
    (he : columns μ = pre ++ j :: post) : j = μ.rowLen 0 - 1 - pre.length := by
  have hlength : (columns μ).length = μ.rowLen 0 := by simp [columns]
  have hlt : pre.length < (columns μ).length := by simp [he]
  have hget : (columns μ)[pre.length]? = some j := by
    simp [he, List.getElem?_append_right]
  have helem : (columns μ)[pre.length] = μ.rowLen 0 - 1 - pre.length := by
    simp [columns, List.getElem_reverse]
  rw [List.getElem?_eq_getElem hlt, helem] at hget
  exact (Option.some.inj hget).symm

private theorem columnBefore {μ : YoungDiagram} {pre post : List ℕ} {j : ℕ}
    (he : columns μ = pre ++ j :: post) : ∀ k ∈ pre, j < k := by
  intro k hk
  obtain ⟨a,b,hab⟩ := List.append_of_mem hk
  have h1 := columnNumber he
  have h2 := columnNumber (pre := a) (post := b ++ j :: post)
    (by simp [he, hab, List.append_assoc] : columns μ = a ++ k :: (b ++ j :: post))
  simp only [hab, List.length_append, List.length_cons] at h1
  have hlen : (columns μ).length = μ.rowLen 0 := by simp [columns]
  rw [he, hab] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  omega

private theorem columnAfter {μ : YoungDiagram} {pre post : List ℕ} {j : ℕ}
    (he : columns μ = pre ++ j :: post) : ∀ k ∈ post, k < j := by
  intro k hk
  obtain ⟨a,b,hab⟩ := List.append_of_mem hk
  have h1 := columnNumber he
  have h2 := columnNumber (pre := pre ++ j :: a) (post := b)
    (by simp [he, hab, List.append_assoc] : columns μ = (pre ++ j :: a) ++ k :: b)
  simp only [List.length_append, List.length_cons] at h2
  have hlen : (columns μ).length = μ.rowLen 0 := by simp [columns]
  rw [he, hab] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  omega

private theorem beforeLast {μ : YoungDiagram} {pre post : List ℕ} {j : ℕ}
    (he : columns μ = pre ++ j :: post) (h : j+1 < μ.rowLen 0) :
    ∃ a, pre = a ++ [j+1] := by
  have h1 := columnNumber he
  cases pre using List.reverseRecOn with
  | nil => simp at h1; omega
  | append_singleton a k =>
    have h2 := columnNumber (pre := a) (post := j :: post)
      (by simpa [List.append_assoc] using he)
    have hlen : (columns μ).length = μ.rowLen 0 := by simp [columns]
    rw [he] at hlen
    simp only [List.length_append, List.length_nil, List.length_cons, zero_add] at hlen h1
    exact ⟨a, by congr 2; omega⟩

private theorem afterFirst {μ : YoungDiagram} {pre post : List ℕ} {j : ℕ}
    (he : columns μ = pre ++ j :: post) (h : 0 < j) :
    ∃ a, post = (j-1) :: a := by
  have h1 := columnNumber he
  have hlen : (columns μ).length = μ.rowLen 0 := by simp [columns]
  rw [he] at hlen
  cases post with
  | nil => simp at hlen; omega
  | cons k a =>
    have h2 := columnNumber (pre := pre ++ [j]) (post := a)
      (by simpa [List.append_assoc] using he)
    simp only [List.length_append, List.length_nil, List.length_cons, zero_add] at h2 hlen
    exact ⟨a, by congr 1; omega⟩

private theorem height_succ_get (i : ℕ) (w : List ℕ) (p : ℕ) (hp : p < w.length) :
    height i w (p+1) = height i w p + increment i w[p] := by
  unfold height
  rw [List.take_succ_eq_append_getElem hp, List.map_append, List.sum_append]
  simp

private theorem height_plateau {i : ℕ} {w : List ℕ} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.length)
    (hz : ∀ k, a ≤ k → ∀ hk : k < b, increment i (w.get ⟨k, by omega⟩) = 0) :
    height i w b = height i w a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hi := ih (by omega) (fun k hk hk' => hz k hk (by omega))
    have h0 : increment i (w[b]'(by omega)) = 0 := hz b hab (by omega)
    rw [height_succ_get i w b (by omega), h0, add_zero, hi]

private theorem firstLabel {i : ℕ} {w : List ℕ} {p : ℕ} (h : stepInFirstMinimum i w p) :
    w[p]'h.1 = i+1 := by
  have hh := h.2.2.2 p le_rfl
  rw [height_succ_get _ _ _ h.1] at hh
  by_contra hn
  by_cases he : w[p]'h.1 = i <;> simp [increment, he, hn] at hh

private theorem lastLabel {i : ℕ} {w : List ℕ} {p : ℕ} (h : stepOutOfLastMinimum i w p) :
    w[p]'h.1 = i := by
  have hh := h.2.2 (p+1) (by omega) (by have := h.1; omega)
  rw [height_succ_get _ _ _ h.1] at hh
  by_contra hn
  by_cases he : w[p]'h.1 = i+1 <;> simp [increment, he, hn] at hh

private theorem getOfBlock {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j : ℕ)
    (L R : List ℕ) (r : ℕ) (hr : r < μ.colLen j)
    (h : L.length+r < (L ++ columnWord T j ++ R).length) :
    (L ++ columnWord T j ++ R)[L.length+r] = T r j := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h, List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have hs : r < (columnWord T j).length := by simpa [columnLength]
  rw [List.getElem?_append_left hs, List.getElem?_eq_getElem hs, columnGet]

private theorem heightOfBlock {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j : ℕ) (L R : List ℕ) (r : ℕ) (hr : r ≤ μ.colLen j) :
    height i (L ++ columnWord T j ++ R) (L.length+r) =
      height i L L.length + height i (columnWord T j) r := by
  rw [List.append_assoc, height_add, height_prefix _ _ _ _ (by simpa [columnLength])]

end OMA.S_mo_393003

namespace OMA.S_mo_393003

private def changeCell {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r j v : ℕ) (hm : (r,j) ∈ μ)
    (left : ∀ k < j, T r k ≤ v)
    (right : ∀ k > j, (r,k) ∈ μ → v ≤ T r k)
    (above : ∀ k < r, T k j < v)
    (below : ∀ k > r, (k,j) ∈ μ → v < T k j) : SemistandardYoungTableau μ where
  entry a b := if (a,b) = (r,j) then v else T a b
  row_weak' := by
    intro a b c hbc hc
    split_ifs with hb hcc hcc
    · simp only [Prod.mk.injEq] at hb hcc
      omega
    · simp only [Prod.mk.injEq] at hb
      rcases hb with ⟨rfl,rfl⟩
      exact right c hbc hc
    · simp only [Prod.mk.injEq] at hcc
      rcases hcc with ⟨rfl,rfl⟩
      exact left b hbc
    · exact T.row_weak hbc hc
  col_strict' := by
    intro a b c hab hb
    split_ifs with ha hbb hbb
    · simp only [Prod.mk.injEq] at ha hbb
      omega
    · simp only [Prod.mk.injEq] at ha
      rcases ha with ⟨rfl,rfl⟩
      exact below b hab hb
    · simp only [Prod.mk.injEq] at hbb
      rcases hbb with ⟨rfl,rfl⟩
      exact above a hab
    · exact T.col_strict hab hb
  zeros' := by
    intro a b hab
    split_ifs with he
    · rw [he] at hab
      exact (hab hm).elim
    · exact T.zeros hab

private theorem word_split {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {pre post : List ℕ} {j : ℕ} (h : columns μ = pre ++ j :: post) :
    pathWord T = columnsWord T pre ++ columnWord T j ++ columnsWord T post := by
  change columnsWord T (columns μ) = _
  simp [h, columnsWord, List.append_assoc]

private theorem replace_reading {μ : YoungDiagram} (T T' : SemistandardYoungTableau μ)
    {pre post : List ℕ} {j r v : ℕ}
    (hc : columns μ = pre ++ j :: post) (hr : r < μ.colLen j)
    (hentry : ∀ a b, T' a b = if (a,b) = (r,j) then v else T a b) :
    pathWord T' = (pathWord T).set ((columnsWord T pre).length+r) v := by
  have hother (k : ℕ) (hk : k ≠ j) : columnWord T' k = columnWord T k := by
    unfold columnWord
    apply List.map_congr_left
    intro a _
    simp [hentry, hk]
  have hpre : columnsWord T' pre = columnsWord T pre := by
    exact List.flatMap_congr (fun k hk => hother k (by have := columnBefore hc k hk; omega))
  have hpost : columnsWord T' post = columnsWord T post := by
    exact List.flatMap_congr (fun k hk => hother k (by have := columnAfter hc k hk; omega))
  have hm : columnWord T' j = (columnWord T j).set r v := by
    apply List.ext_getElem
    · simp [columnLength]
    · intro k hk hk'
      rw [columnGet, List.getElem_set]
      simp [hentry, eq_comm, columnGet]
  rw [word_split T' hc, word_split T hc, hpre, hpost, hm]
  simp only [List.append_assoc]
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ (by simpa [columnLength])]

private theorem increment_eq_zero (i a : ℕ) (h1 : a ≠ i) (h2 : a ≠ i+1) :
    increment i a = 0 := by simp [increment, h1, h2]

private theorem column_prefix_zero {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j r : ℕ) (hr : r ≤ μ.colLen j) (he : ∀ k < r, T k j < i) :
    height i (columnWord T j) r = 0 := by
  have h := height_plateau (i := i) (w := columnWord T j) (a := 0) (b := r)
    (by omega) (by simpa [columnLength]) (fun k _ hk => by
      have hkc : k < (columnWord T j).length := by rw [columnLength]; omega
      change increment i ((columnWord T j)[k]'hkc) = 0
      rw [columnGet]
      have := he k hk
      exact increment_eq_zero _ _ (by omega) (by omega))
  simpa [height] using h

private theorem column_tail_zero {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j r : ℕ) (hr : r < μ.colLen j) (he : ∀ k, r < k → k < μ.colLen j → i+1 < T k j) :
    height i (columnWord T j) (columnWord T j).length = height i (columnWord T j) (r+1) := by
  apply height_plateau (by simpa [columnLength] using hr) le_rfl
  intro k hkr hk
  change increment i ((columnWord T j)[k]) = 0
  rw [columnGet]
  have := he k (by omega) (by simpa [columnLength] using hk)
  exact increment_eq_zero _ _ (by omega) (by omega)

private theorem column_height_plus {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j r : ℕ) (hr : r < μ.colLen j) (he : T r j = i) :
    height i (columnWord T j) (r+1) = height i (columnWord T j) r + 1 := by
  rw [height_succ_get i (columnWord T j) r (by simpa [columnLength]), columnGet, he]
  simp [increment]

private theorem column_height_minus {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j r : ℕ) (hr : r < μ.colLen j) (he : T r j = i+1) :
    height i (columnWord T j) (r+1) = height i (columnWord T j) r - 1 := by
  rw [height_succ_get _ _ _ (by simpa [columnLength] using hr), columnGet, he]
  simp [increment, show i+1 ≠ i by omega, sub_eq_add_neg]

end OMA.S_mo_393003

namespace OMA.S_mo_393003

private theorem increase_case {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i p : ℕ) (hp : stepOutOfLastMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p (i+1) := by
  have hbound : p < (columnsWord T (columns μ)).length := hp.1
  obtain ⟨pre,j,post,r,hcols,hr,hpidx⟩ := block_find T _ p hbound
  let w := pathWord T
  let L := columnsWord T pre
  let R := columnsWord T post
  have hw : w = L ++ columnWord T j ++ R := word_split T hcols
  have hidx : p = L.length+r := hpidx
  have hm : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hval : T r j = i := by
    have hh := lastLabel hp
    have he : w[p]'hp.1 = T r j := by
      apply Option.some.inj
      have hlt : p < w.length := hp.1
      rw [← List.getElem?_eq_getElem hlt, hw, hidx,
        List.getElem?_eq_getElem (by simpa only [← hw, ← hidx] using hlt), getOfBlock _ _ _ _ _ hr]
    exact he.symm.trans hh
  have no_below (hbelow : (r+1,j) ∈ μ) : T (r+1) j ≠ i+1 := by
    intro he
    have hr' := YoungDiagram.mem_iff_lt_colLen.mp hbelow
    have hp' : p+1 < w.length := by
      rw [hw,hidx]
      simp only [List.length_append, columnLength]
      omega
    have hc : w[p+1]'hp' = i+1 := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hp', hw, hidx, Nat.add_assoc]
      rw [List.getElem?_eq_getElem (by
        simp only [List.length_append, columnLength]; omega), getOfBlock _ _ _ _ _ hr', he]
    have ha : w[p]'hp.1 = i := lastLabel hp
    have hstep : height i w (p+1) = height i w p + 1 := by
      rw [height_succ_get i w p hp.1, ha]
      simp [increment]
    have hstep' : height i w (p+1+1) = height i w (p+1) + (-1) := by
      rw [height_succ_get i w (p+1) hp', hc]
      simp [increment]
    have hend : p+1+1 ≤ (pathWord T).length := Nat.succ_le_of_lt hp'
    have hmin := hp.2.2 (p+1+1) (by omega) hend
    change height i w p < height i w (p+1+1) at hmin
    rw [hstep', hstep] at hmin
    omega
  have below (k : ℕ) (hk : r < k) (hmk : (k,j) ∈ μ) : i+1 < T k j := by
    have hc := μ.up_left_mem (show r+1 ≤ k by omega) le_rfl hmk
    have hs := T.col_strict (show r < r+1 by omega) hc
    have hb := no_below hc
    have hmon := T.col_weak (show r+1 ≤ k by omega) hmk
    omega
  have no_right (hcell : (r,j+1) ∈ μ) : T r (j+1) ≠ i := by
    intro he
    have hrR := YoungDiagram.mem_iff_lt_colLen.mp hcell
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r) le_rfl hcell)
    obtain ⟨pre',hpre⟩ := beforeLast hcols hj
    let LL := columnsWord T pre'
    let C := columnWord T (j+1)
    let D := columnWord T j
    have hL : L = LL ++ C := by simp [L, LL, C, hpre, columnsWord]
    have hw' : w = LL ++ C ++ (D ++ R) := by simpa [D, hL, List.append_assoc] using hw
    have hz : height i D r = 0 := by
      apply column_prefix_zero T _ _ _ (by omega)
      intro k hk
      have hs := T.col_strict hk hm
      omega
    have hplus := column_height_plus T i (j+1) r hrR he
    have htail := column_tail_zero T i (j+1) r hrR (fun k hkr hkl => by
      have hc : (k,j+1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hkl
      have hbl := μ.up_left_mem (show r+1 ≤ k by omega) (show j≤j+1 by omega) hc
      have hf : (r+1,j+1) ∈ μ := μ.up_left_mem (show r+1 ≤ k by omega) le_rfl hc
      have ha := below (r+1) (by omega) hbl
      have hb := T.row_weak (show j<j+1 by omega) hf
      have hmon := T.col_weak (show r+1≤k by omega) hc
      omega)
    have hq : height i w (LL.length+r) = height i LL LL.length + height i C r := by
      rw [hw']
      exact heightOfBlock T i (j+1) LL (D++R) r (by omega)
    have hpheight : height i w p = height i LL LL.length + height i C C.length := by
      rw [hidx, hw, heightOfBlock T i j L R r (by omega), hz, add_zero, hL,
        List.length_append, height_add]
    have hqbound : LL.length+r ≤ w.length := by
      rw [hw']
      simp only [List.length_append, C, columnLength]
      omega
    have hmin := hp.2.1 (LL.length+r) hqbound
    change height i w p ≤ height i w (LL.length+r) at hmin
    change height i C C.length = height i C (r+1) at htail
    change height i C (r+1) = height i C r + 1 at hplus
    omega
  have right (k : ℕ) (hk : j < k) (hcell : (r,k) ∈ μ) : i+1 ≤ T r k := by
    have hc := μ.up_left_mem le_rfl (show j+1 ≤ k by omega) hcell
    have hn := no_right hc
    have hrw := T.row_weak (show j < j+1 by omega) hc
    have hmon := T.row_weak_of_le (show j+1 ≤ k by omega) hcell
    omega
  let T' := changeCell T r j (i+1) hm
    (fun k hk => by have := T.row_weak hk hm; omega) right
    (fun k hk => by have := T.col_strict hk hm; omega) below
  exact ⟨T', by rw [hidx]; exact replace_reading T T' hcols hr (fun _ _ => rfl)⟩

private theorem decrease_case {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i p : ℕ) (hp : stepInFirstMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p i := by
  have hbound : p < (columnsWord T (columns μ)).length := hp.1
  obtain ⟨pre,j,post,r,hcols,hr,hpidx⟩ := block_find T _ p hbound
  let w := pathWord T
  let L := columnsWord T pre
  let R := columnsWord T post
  have hw : w = L ++ columnWord T j ++ R := word_split T hcols
  have hidx : p = L.length+r := hpidx
  have hm : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hval : T r j = i+1 := by
    have hh := firstLabel hp
    have he : w[p]'hp.1 = T r j := by
      apply Option.some.inj
      have hlt : p < w.length := hp.1
      rw [← List.getElem?_eq_getElem hlt, hw, hidx,
        List.getElem?_eq_getElem (by simpa only [← hw, ← hidx] using hlt), getOfBlock _ _ _ _ _ hr]
    exact he.symm.trans hh
  have no_above (hpos : 0 < r) : T (r-1) j ≠ i := by
    intro he
    have hp' : L.length+(r-1) < w.length := lt_of_le_of_lt (by omega : L.length+(r-1) ≤ p) hp.1
    have hr' : r-1 < μ.colLen j := by omega
    have hc : w[L.length+(r-1)]'hp' = i := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hp', hw, List.getElem?_eq_getElem
        (by simpa only [← hw] using hp'), getOfBlock _ _ _ _ _ hr', he]
    have ha : w[p]'hp.1 = i+1 := firstLabel hp
    have hstep : height i w (p+1) = height i w p + (-1) := by
      rw [height_succ_get i w p hp.1, ha]
      simp [increment]
    have hstep' : height i w p = height i w (L.length+(r-1)) + 1 := by
      have hh := height_succ_get i w (L.length+(r-1)) hp'
      rw [hc, show L.length + (r-1) + 1 = p by omega] at hh
      simpa [increment] using hh
    have hmin := hp.2.2.2 (L.length+(r-1)) (by omega)
    change height i w (p+1) < height i w (L.length+(r-1)) at hmin
    rw [hstep, hstep'] at hmin
    omega
  have above (k : ℕ) (hk : k < r) : T k j < i := by
    have hs := T.col_strict (show r-1 < r by omega) hm
    have hc := μ.up_left_mem (show r-1≤r by omega) le_rfl hm
    have hmon := T.col_weak (show k≤r-1 by omega) hc
    have hn := no_above (by omega)
    omega
  have no_left (hj : 0 < j) : T r (j-1) ≠ i+1 := by
    intro he
    have hml := μ.up_left_mem le_rfl (show j-1≤j by omega) hm
    have hrL := YoungDiagram.mem_iff_lt_colLen.mp hml
    obtain ⟨post',hpost⟩ := afterFirst hcols hj
    let RR := columnsWord T post'
    let C := columnWord T j
    let D := columnWord T (j-1)
    have hR : R = D ++ RR := by simp [R, RR, D, hpost, columnsWord]
    have hw' : w = L ++ C ++ (D ++ RR) := by simpa [C, hR, List.append_assoc] using hw
    have hz : height i D r = 0 := by
      apply column_prefix_zero T _ _ _ (by omega)
      intro k hk
      have hm' := μ.up_left_mem (show k≤r by omega) le_rfl hm
      have hrw := T.row_weak (show j-1<j by omega) hm'
      have ha := above k hk
      omega
    have hminus := column_height_minus T i (j-1) r hrL he
    have htail := column_tail_zero T i j r hr (fun k hkr hkl => by
      have := T.col_strict hkr (YoungDiagram.mem_iff_lt_colLen.mpr hkl)
      omega)
    have hpheight : height i w (p+1) = height i L L.length + height i C (r+1) := by
      rw [hidx, Nat.add_assoc, hw]
      exact heightOfBlock T i j L R (r+1) (by omega)
    have hq : height i w (L.length+C.length+(r+1)) =
        height i L L.length + height i C C.length + height i D (r+1) := by
      rw [hw']
      have h := heightOfBlock T i (j-1) (L++C) RR (r+1) (by omega)
      simpa only [List.append_assoc, List.length_append, height_add] using h
    have hqbound : L.length+C.length+(r+1) ≤ w.length := by
      rw [hw']
      simp only [List.length_append, D, columnLength]
      omega
    have hmin := hp.2.2.1 (L.length+C.length+(r+1)) hqbound
    change height i w (p+1) ≤ height i w (L.length+C.length+(r+1)) at hmin
    change height i C C.length = height i C (r+1) at htail
    change height i D (r+1) = height i D r - 1 at hminus
    omega
  have left (k : ℕ) (hk : k < j) : T r k ≤ i := by
    have hn := no_left (by omega)
    have hs := T.row_weak (show j-1<j by omega) hm
    have hc := μ.up_left_mem le_rfl (show j-1≤j by omega) hm
    have hmon := T.row_weak_of_le (show k≤j-1 by omega) hc
    omega
  let T' := changeCell T r j i hm left
    (fun k hk hm' => by have := T.row_weak hk hm'; omega)
    above (fun k hk hm' => by have := T.col_strict hk hm'; omega)
  exact ⟨T', by rw [hidx]; exact replace_reading T T' hcols hr (fun _ _ => rfl)⟩

end OMA.S_mo_393003

open OMA.S_mo_393003

theorem OMA.solution : type_of% @OMA.S_mo_393003.main := by
  exact ⟨agreement, fun _ T i p => ⟨decrease_case T i p, increase_case T i p⟩⟩

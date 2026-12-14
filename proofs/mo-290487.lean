import OMAStatements.S_mo_290487

/- References:
FindStat, Equidistribution of the number of occurrences of a vincular pattern, and a simpler vincular pattern (2018), https://mathoverflow.net/questions/290487
FindStat, Simion–Schmidt map, https://www.findstat.org/MapsDatabase/Mp00068
FindStat, Inverse Kreweras complement, https://www.findstat.org/MapsDatabase/Mp00089
-/

-- Problem: mo-290487 (statement written in this run, statements/mo-290487.lean)
-- Credit: @julianibarz

open OMA.S_mo_290487
namespace Mo290487

def Good (n : ℕ) (w : Word) : Prop := w.Perm (List.range' 1 n)

lemma entry_at {w : Word} {i : ℕ} (hi : i < w.length) : entry w i = w[i] := by
  simp [entry, getElem?_pos, hi]

lemma good_length {w : Word} {n : ℕ} (h : Good n w) : w.length = n := by
  simpa using h.length_eq

lemma good_nodup {w : Word} {n : ℕ} (h : Good n w) : w.Nodup := by
  exact h.nodup_iff.mpr List.nodup_range'

lemma mem_wordRange {n a : ℕ} : a ∈ List.range' 1 n ↔ 1 ≤ a ∧ a ≤ n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨a - 1, by omega, by omega⟩

lemma good_mem {w : Word} {n a : ℕ} (h : Good n w) : a ∈ w ↔ 1 ≤ a ∧ a ≤ n := by
  rw [h.mem_iff, mem_wordRange]

lemma entry_mem {w : Word} {i : ℕ} (hi : i < w.length) : entry w i ∈ w := by
  rw [entry_at hi]
  exact List.getElem_mem _

lemma entry_of_mem {w : Word} {a : ℕ} (ha : a ∈ w) :
    ∃ i < w.length, entry w i = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i, hi, entry_at hi⟩

lemma entry_inj {w : Word} (h : w.Nodup) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (e : entry w i = entry w j) : i = j := by
  rw [entry_at hi, entry_at hj] at e
  exact (List.Nodup.getElem_inj_iff h).mp e

lemma leftMin_true {w : Word} {i : ℕ} :
    leftMin w i = true ↔ ∀ j < i, entry w i < entry w j := by
  simp [leftMin]

def wordOf {n : ℕ} (π : Equiv.Perm (Fin n)) : Word := List.ofFn fun i => (π i).val + 1

lemma wordOf_entry {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (wordOf π) i = (π i).val + 1 := by
  rw [entry_at (by simp [wordOf])]
  simp [wordOf]

lemma good_wordOf {n : ℕ} (π : Equiv.Perm (Fin n)) : Good n (wordOf π) := by
  have hn : (wordOf π).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j h
    apply π.injective
    apply Fin.ext
    change (π i).val + 1 = (π j).val + 1 at h
    omega
  unfold Good
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range').mpr
  intro a
  rw [mem_wordRange]
  constructor
  · intro ha
    rcases entry_of_mem ha with ⟨i, hi, he⟩
    have hi' : i < n := by simpa [wordOf] using hi
    rw [wordOf_entry π ⟨i, hi'⟩] at he
    have hlt := (π ⟨i, hi'⟩).isLt
    omega
  · intro ha
    let a' : Fin n := ⟨a - 1, by omega⟩
    let i := π.symm a'
    have h := entry_mem (w := wordOf π) (i := i.val) (by simp [wordOf])
    rw [wordOf_entry π i, show π i = a' by simp [i]] at h
    have ha' : a'.val + 1 = a := by dsimp [a']; omega
    rwa [ha'] at h

noncomputable def wordEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ {w : Word // Good n w} :=
  Equiv.ofBijective (fun π => ⟨wordOf π, good_wordOf π⟩) (by
    constructor
    · intro π ρ h
      ext i
      have e := congrArg (fun w : {w : Word // Good n w} => entry w.1 i.val) h
      change entry (wordOf π) i.val = entry (wordOf ρ) i.val at e
      rw [wordOf_entry π i, wordOf_entry ρ i] at e
      omega
    · rintro ⟨w, hw⟩
      let f : Fin n → Fin n := fun i =>
        ⟨entry w i.val - 1, by
          have hi := i.isLt
          have hh := good_length hw
          have h := (good_mem hw).mp (entry_mem (show i.val < w.length by omega))
          omega⟩
      have hf : Function.Injective f := by
        intro i j h
        have hi : i.val < w.length := by rw [good_length hw]; exact i.isLt
        have hj : j.val < w.length := by rw [good_length hw]; exact j.isLt
        have ei := (good_mem hw).mp (entry_mem hi)
        have ej := (good_mem hw).mp (entry_mem hj)
        have he : entry w i.val - 1 = entry w j.val - 1 := congrArg Fin.val h
        exact Fin.ext (entry_inj (good_nodup hw) hi hj (by omega))
      let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
      refine ⟨π, Subtype.ext ?_⟩
      change wordOf π = w
      apply List.ext_getElem
      · simpa [wordOf] using (good_length hw).symm
      · intro i hi hj
        have hi' : i < n := by simpa [wordOf] using hi
        rw [← entry_at hi, ← entry_at hj, wordOf_entry π ⟨i, hi'⟩]
        change entry w i - 1 + 1 = entry w i
        have he := (good_mem hw).mp (entry_mem hj)
        omega)

end Mo290487
namespace Mo290487

/- The Simion–Schmidt map sorts the values in its holes in descending order. -/

def holes (w : Word) : List ℕ := (positions w).filter fun i => !(leftMin w i)

def holeValues (w : Word) : List ℕ := (holes w).map (entry w)

def filled (w : Word) : List ℕ := (holeValues w).mergeSort fun a b => a ≥ b

def rank (l : List ℕ) (i : ℕ) : ℕ := (l.filter (· < i)).length

lemma holes_mem {w : Word} {i : ℕ} :
    i ∈ holes w ↔ i < w.length ∧ leftMin w i = false := by
  simp [holes, positions]

lemma positions_sorted (w : Word) : (positions w).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa [positions] using hij

lemma holes_sorted (w : Word) : (holes w).Pairwise (· < ·) :=
  List.Pairwise.sublist List.filter_sublist (positions_sorted w)

lemma rank_get {l : List ℕ} (hs : l.Pairwise (· < ·)) {i : ℕ} (hi : i ∈ l) :
    ∃ h : rank l i < l.length, l[rank l i] = i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp hi with rfl | hi
    · have hzero : l.filter (· < i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have e := hs.1 b hb
        simp [show ¬ b < i by omega]
      simp [rank, hzero]
    · have ha := hs.1 i hi
      obtain ⟨h, e⟩ := ih hs.2 hi
      have h' : rank (a :: l) i = rank l i + 1 := by simp [rank, ha]
      refine ⟨by simp [h']; omega, ?_⟩
      simp [h', e]

lemma rank_lt_of_lt {l : List ℕ} (hs : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (hij : i < j) :
    rank l i < rank l j := by
  obtain ⟨hi', ei⟩ := rank_get hs hi
  obtain ⟨hj', ej⟩ := rank_get hs hj
  by_contra! hn
  rcases lt_or_eq_of_le hn with h | h
  · have hh := List.pairwise_iff_getElem.mp hs _ _ hj' hi' h
    omega
  · have ee : l[rank l i] = l[rank l j] := by grind
    omega

lemma filled_perm (w : Word) : (filled w).Perm (holeValues w) :=
  List.mergeSort_perm _ _

lemma filled_length (w : Word) : (filled w).length = (holes w).length := by
  rw [(filled_perm w).length_eq]
  simp [holeValues]

lemma filled_sorted (w : Word) : (filled w).Pairwise (· ≥ ·) := by
  unfold filled
  simpa only [decide_eq_true_eq] using (List.pairwise_mergeSort
    (le := fun (a b : ℕ) => decide (a ≥ b))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (holeValues w))

lemma fill_length (w : Word) : (simionSchmidt w).length = w.length := by
  simp [simionSchmidt, positions]

lemma fill_entry {w : Word} {i : ℕ} (hi : i < w.length) :
    entry (simionSchmidt w) i =
      if leftMin w i then entry w i else entry (filled w) (rank (holes w) i) := by
  rw [entry_at (by simpa [fill_length] using hi)]
  simp [simionSchmidt, positions, filled, holeValues, holes, rank]

lemma fill_entry_record {w : Word} {i : ℕ} (hi : i < w.length)
    (hr : leftMin w i = true) : entry (simionSchmidt w) i = entry w i := by
  rw [fill_entry hi]
  simp [hr]

lemma fill_entry_hole {w : Word} {i : ℕ} (hi : i ∈ holes w) :
    entry (simionSchmidt w) i = entry (filled w) (rank (holes w) i) := by
  rw [holes_mem] at hi
  rw [fill_entry hi.1]
  simp [hi.2]

lemma fill_hole_mem {w : Word} {i : ℕ} (hi : i ∈ holes w) :
    entry (simionSchmidt w) i ∈ filled w := by
  rw [fill_entry_hole hi]
  obtain ⟨h, _⟩ := rank_get (holes_sorted w) hi
  apply entry_mem
  simpa [filled_length] using h

lemma fill_hole_anti {w : Word} {i j : ℕ} (hi : i ∈ holes w)
    (hj : j ∈ holes w) (hij : i < j) :
    entry (simionSchmidt w) j ≤ entry (simionSchmidt w) i := by
  rw [fill_entry_hole hi, fill_entry_hole hj]
  obtain ⟨hi', _⟩ := rank_get (holes_sorted w) hi
  obtain ⟨hj', _⟩ := rank_get (holes_sorted w) hj
  have hi'' : rank (holes w) i < (filled w).length := by simpa [filled_length] using hi'
  have hj'' : rank (holes w) j < (filled w).length := by simpa [filled_length] using hj'
  rw [entry_at hi'', entry_at hj'']
  exact List.pairwise_iff_getElem.mp (filled_sorted w) _ _ _ _
    (rank_lt_of_lt (holes_sorted w) hi hj hij)

lemma filled_nodup {w : Word} {n : ℕ} (hw : Good n w) : (filled w).Nodup := by
  apply (filled_perm w).nodup_iff.mpr
  apply (List.nodup_map_iff_inj_on ((holes_sorted w).imp fun h => ne_of_lt h)).mpr
  intro i hi j hj h
  exact entry_inj (good_nodup hw) (holes_mem.mp hi).1 (holes_mem.mp hj).1 h

lemma simion_good {w : Word} {n : ℕ} (hw : Good n w) : Good n (simionSchmidt w) := by
  have hnodup : (simionSchmidt w).Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j e
    have hi : i.val < w.length := by simpa [fill_length] using i.isLt
    have hj : j.val < w.length := by simpa [fill_length] using j.isLt
    have he : entry (simionSchmidt w) i.val = entry (simionSchmidt w) j.val := by
      change (simionSchmidt w)[i.val] = (simionSchmidt w)[j.val] at e
      simpa only [entry_at i.isLt, entry_at j.isLt] using e
    apply Fin.ext
    cases hri : leftMin w i.val <;> cases hrj : leftMin w j.val
    · have hii := holes_mem.mpr ⟨hi, hri⟩
      have hjj := holes_mem.mpr ⟨hj, hrj⟩
      rw [fill_entry_hole hii, fill_entry_hole hjj] at he
      obtain ⟨hi', ei⟩ := rank_get (holes_sorted w) hii
      obtain ⟨hj', ej⟩ := rank_get (holes_sorted w) hjj
      have rr := entry_inj (filled_nodup hw) (by simpa [filled_length] using hi')
        (by simpa [filled_length] using hj') he
      grind
    · have hii := holes_mem.mpr ⟨hi, hri⟩
      have hmem := fill_hole_mem hii
      rw [he, fill_entry_record hj hrj, (filled_perm w).mem_iff, holeValues,
        List.mem_map] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      have hjk := entry_inj (good_nodup hw) (holes_mem.mp hk).1 hj heq
      subst k
      simp [(holes_mem.mp hk).2] at hrj
    · have hjj := holes_mem.mpr ⟨hj, hrj⟩
      have hmem := fill_hole_mem hjj
      rw [← he, fill_entry_record hi hri, (filled_perm w).mem_iff, holeValues,
        List.mem_map] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      have hik := entry_inj (good_nodup hw) (holes_mem.mp hk).1 hi heq
      subst k
      simp [(holes_mem.mp hk).2] at hri
    · rw [fill_entry_record hi hri, fill_entry_record hj hrj] at he
      exact entry_inj (good_nodup hw) hi hj he
  have hsub : ∀ a ∈ simionSchmidt w, a ∈ w := by
    intro a ha
    obtain ⟨i, hi, hi'⟩ := entry_of_mem ha
    have hiw : i < w.length := by simpa [fill_length] using hi
    cases hr : leftMin w i
    · have hm := fill_hole_mem (holes_mem.mpr ⟨hiw, hr⟩)
      rw [hi', (filled_perm w).mem_iff, holeValues, List.mem_map] at hm
      obtain ⟨j, hj, rfl⟩ := hm
      exact entry_mem (holes_mem.mp hj).1
    · rw [fill_entry_record hiw hr] at hi'
      rw [← hi']
      exact entry_mem hiw
  have hcard := Finset.eq_of_subset_of_card_le
    (s := (simionSchmidt w).toFinset) (t := w.toFinset) (by intro a ha; simpa using hsub a (by simpa using ha))
    (by rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (good_nodup hw),
      fill_length])
  apply List.Perm.trans _ hw
  apply (List.perm_ext_iff_of_nodup hnodup (good_nodup hw)).mpr
  intro a
  simpa using Finset.ext_iff.mp hcard a

end Mo290487
namespace Mo290487

lemma good_of_nodup_mem {w : Word} {n : ℕ} (hn : w.Nodup)
    (hm : ∀ a, a ∈ w ↔ 1 ≤ a ∧ a ≤ n) : Good n w := by
  unfold Good
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range').mpr
  intro a
  rw [hm, mem_wordRange]

lemma map_entry_positions (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem
  · simp [positions]
  · intro i h _
    simp [positions, entry_at (by simpa [positions] using h : i < w.length)]

lemma filter_positions_by_entry (w : Word) (p : ℕ → Bool) :
    ((positions w).filter fun i => p (entry w i)).length = (w.filter p).length := by
  rw [← List.length_map (f := entry w)]
  change ((positions w).filter (p ∘ entry w) |>.map (entry w)).length = _
  rw [← List.filter_map, map_entry_positions]

lemma filter_range'_interval (n a b : ℕ) :
    ((List.range' 1 n).filter fun x => a < x && x < b).length =
      ((Finset.Ioo a b) ∩ Finset.Icc 1 n).card := by
  let l := (List.range' 1 n).filter fun x => a < x && x < b
  have hnd : l.Nodup := List.Nodup.filter _ List.nodup_range'
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [l]
  omega

lemma filter_range'_gt (n a : ℕ) :
    ((List.range' 1 n).filter fun x => decide (a < x)).length = n - a := by
  let l := (List.range' 1 n).filter fun x => decide (a < x)
  have hnd : l.Nodup := List.Nodup.filter _ List.nodup_range'
  rw [← List.toFinset_card_of_nodup hnd]
  rw [show l.toFinset = Finset.Ioc a n by
    ext x
    simp [l]
    omega]
  exact Nat.card_Ioc a n

lemma sum_bool_length {α : Type} (l : List α) (p : α → Bool) :
    (l.map fun i => if p i then (1 : ℕ) else 0).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a <;> simp [ha, ih, Nat.add_comm]

lemma anchoredTwo_formula {w : Word} {n : ℕ} (hw : Good n w) :
    anchoredTwo w = if entry w 0 < entry w 1 then n - entry w 1 else 0 := by
  have hn := good_length hw
  unfold anchoredTwo
  by_cases h : entry w 0 < entry w 1
  · rw [if_pos h]
    have eq : (fun k => 1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k) =
        (fun k => decide (entry w 1 < entry w k)) := by
      funext k
      cases k with
      | zero => simp [show ¬ entry w 1 < entry w 0 by omega]
      | succ k =>
        cases k with
        | zero => simp
        | succ k => simp [h]
    rw [eq, filter_positions_by_entry w (fun a => decide (entry w 1 < a))]
    rw [((List.Perm.filter _ hw).length_eq), filter_range'_gt]
  · rw [if_neg h]
    simp [h]

def index (w : Word) (a : ℕ) : ℕ := w.idxOf a

lemma index_lt {w : Word} {a : ℕ} (ha : a ∈ w) : index w a < w.length := by
  exact List.idxOf_lt_length_iff.mpr ha

lemma entry_index {w : Word} {a : ℕ} (ha : a ∈ w) : entry w (index w a) = a := by
  rw [entry_at (index_lt ha)]
  exact List.getElem_idxOf (index_lt ha)

lemma index_entry {w : Word} (hw : w.Nodup) {i : ℕ} (hi : i < w.length) :
    index w (entry w i) = i :=
  entry_inj hw (index_lt (entry_mem hi)) hi (entry_index (entry_mem hi))

lemma index_injective {w : Word} {a b : ℕ} (ha : a ∈ w) (hb : b ∈ w)
    (e : index w a = index w b) : a = b := by
  rw [← entry_index ha, ← entry_index hb, e]

lemma cycle_length (w : Word) : (invKreweras w).length = w.length := by
  simp [invKreweras, positions]

def shifted (n i : ℕ) : ℕ := (i + 1) % n + 1

lemma shifted_of_lt {n i : ℕ} (hi : i + 1 < n) : shifted n i = i + 2 := by
  simp [shifted, Nat.mod_eq_of_lt hi]

lemma shifted_at_end {n i : ℕ} (hi : i + 1 = n) : shifted n i = 1 := by
  simp [shifted, hi]

lemma shifted_mem {n i : ℕ} (hi : i < n) : 1 ≤ shifted n i ∧ shifted n i ≤ n := by
  have hm := Nat.mod_lt (i + 1) (show 0 < n by omega)
  unfold shifted
  omega

lemma shifted_inj {n i j : ℕ} (hi : i < n) (hj : j < n)
    (e : shifted n i = shifted n j) : i = j := by
  rcases lt_or_eq_of_le (show i + 1 ≤ n by omega) with h | h <;>
    rcases lt_or_eq_of_le (show j + 1 ≤ n by omega) with h' | h'
  · rw [shifted_of_lt h, shifted_of_lt h'] at e
    omega
  · rw [shifted_of_lt h, shifted_at_end h'] at e
    omega
  · rw [shifted_at_end h, shifted_of_lt h'] at e
    omega
  · omega

lemma shifted_surj {n a : ℕ} (ha : 1 ≤ a ∧ a ≤ n) :
    ∃ i < n, shifted n i = a := by
  by_cases h : a = 1
  · exact ⟨n - 1, by omega, (shifted_at_end (by omega)).trans h.symm⟩
  · exact ⟨a - 2, by omega, (shifted_of_lt (by omega)).trans (by omega)⟩

lemma cycle_entry {w : Word} {i : ℕ} (hi : i < w.length) :
    entry (invKreweras w) i = index w (shifted w.length i) + 1 := by
  rw [entry_at (by simpa [cycle_length] using hi)]
  simp [invKreweras, positions, shifted, index]

lemma cycle_good {w : Word} {n : ℕ} (hw : Good n w) : Good n (invKreweras w) := by
  have hwl := good_length hw
  apply good_of_nodup_mem
  · apply List.nodup_iff_injective_get.mpr
    intro i j e
    have hi : i.val < w.length := by simpa [cycle_length] using i.isLt
    have hj : j.val < w.length := by simpa [cycle_length] using j.isLt
    have he : entry (invKreweras w) i.val = entry (invKreweras w) j.val := by
      change (invKreweras w)[i.val] = (invKreweras w)[j.val] at e
      simpa only [entry_at i.isLt, entry_at j.isLt] using e
    rw [cycle_entry hi, cycle_entry hj] at he
    have e' : index w (shifted w.length i.val) = index w (shifted w.length j.val) := by omega
    have hh := index_injective ((good_mem hw).mpr (by simpa [hwl] using shifted_mem hi))
      ((good_mem hw).mpr (by simpa [hwl] using shifted_mem hj)) e'
    exact Fin.ext (shifted_inj hi hj hh)
  · intro a
    constructor
    · intro ha
      obtain ⟨i, hi, he⟩ := entry_of_mem ha
      rw [cycle_length] at hi
      rw [cycle_entry hi] at he
      have h := index_lt ((good_mem hw).mpr (by simpa [hwl] using shifted_mem hi))
      rw [hwl] at h he
      omega
    · intro ha
      let b := entry w (a - 1)
      have hib : a - 1 < w.length := by omega
      have hb := (good_mem hw).mp (entry_mem hib)
      obtain ⟨i, hi, hei⟩ := shifted_surj hb
      rw [← hwl] at hi hei
      have hmem := entry_mem (w := invKreweras w) (i := i) (by simpa [cycle_length] using hi)
      rw [cycle_entry hi, hei, index_entry (good_nodup hw) hib,
        show a - 1 + 1 = a by omega] at hmem
      exact hmem

lemma is_record_at_small {w : Word} {n i a : ℕ} (hw : Good n w)
    (hi : i < w.length) (he : entry w i = a)
    (h : ∀ j < i, ¬ entry w j < a) : leftMin w i = true := by
  apply leftMin_true.mpr
  intro j hj
  have hne : entry w j ≠ entry w i := fun e =>
    (ne_of_lt hj) (entry_inj (good_nodup hw) (by omega) hi e)
  have hh := h j hj
  omega

end Mo290487
namespace Mo290487

lemma bool_true_of_not_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

/- Only the locations of 1 and 2 are needed to evaluate the two transformed statistics. -/

lemma index_one_fill {n : ℕ} {w : Word} (hw : Good n w) (hn : 0 < n) :
    index (simionSchmidt w) 1 = index w 1 := by
  have hmem := (good_mem (a := 1) hw).mpr (by omega)
  have hlt := index_lt hmem
  have hrec := is_record_at_small hw hlt (entry_index hmem) (by
    intro j hj
    have hh := (good_mem hw).mp (entry_mem (show j < w.length by omega))
    omega)
  have ez := (fill_entry_record hlt hrec).trans (entry_index hmem)
  have e := index_entry (good_nodup (simion_good hw)) (i := index w 1)
    (by simpa [fill_length] using hlt)
  rw [ez] at e
  exact e

lemma hole_after_one {n : ℕ} {w : Word} (hw : Good n w) (hn : 0 < n) {i : ℕ}
    (hi : i < w.length) (hi' : index w 1 < i) : i ∈ holes w := by
  refine holes_mem.mpr ⟨hi, ?_⟩
  by_contra h
  have hlt := leftMin_true.mp (bool_true_of_not_false h) _ hi'
  rw [entry_index ((good_mem hw).mpr (by omega : 1 ≤ 1 ∧ 1 ≤ n))] at hlt
  have hh := (good_mem hw).mp (entry_mem hi)
  omega

lemma index_two_fill {n : ℕ} {w : Word} (hw : Good n w) (hn : 2 ≤ n) :
    (index w 2 < index w 1 ∧ index (simionSchmidt w) 2 = index w 2) ∨
      (index w 1 < index w 2 ∧ index (simionSchmidt w) 2 + 1 = n) := by
  let z := simionSchmidt w
  have hz := simion_good hw
  have hnl := good_length hw
  have ha := (good_mem (a := 1) hw).mpr (by omega)
  have hb := (good_mem (a := 2) hw).mpr (by omega)
  have hbz := (good_mem (a := 2) hz).mpr (by omega)
  have hbzlt : index z 2 < z.length := index_lt hbz
  have hblt := index_lt hb
  have hne : index w 1 ≠ index w 2 := fun e => by
    have := index_injective ha hb e
    omega
  by_cases h : index w 2 < index w 1
  · refine Or.inl ⟨h, ?_⟩
    have hrec := is_record_at_small hw hblt (entry_index hb) (by
      intro j hj hj'
      have hjlt : j < w.length := by omega
      have hj1 := (good_mem hw).mp (entry_mem hjlt)
      have eq : entry w j = 1 := by omega
      have ee := entry_inj (good_nodup hw) hjlt (index_lt ha) (eq.trans (entry_index ha).symm)
      omega)
    have he := (fill_entry_record hblt hrec).trans (entry_index hb)
    have e := index_entry (good_nodup hz) (i := index w 2)
      (by simpa [z, fill_length] using hblt)
    change index z (entry z (index w 2)) = index w 2 at e
    rw [show entry z (index w 2) = 2 from he] at e
    exact e
  · refine Or.inr ⟨by omega, ?_⟩
    have hlast : n - 1 < w.length := by omega
    have hlast' : index w 1 < n - 1 := by omega
    have hhlast := hole_after_one hw (by omega) hlast hlast'
    have hbhole : index z 2 ∈ holes w := by
      have hlt : index z 2 < w.length := by simpa [z, fill_length] using hbzlt
      refine holes_mem.mpr ⟨hlt, ?_⟩
      by_contra hrec
      have hval := (fill_entry_record hlt (bool_true_of_not_false hrec)).symm
      change entry w (index z 2) = entry z (index z 2) at hval
      rw [entry_index hbz] at hval
      have e := entry_inj (good_nodup hw) hlt hblt (hval.trans (entry_index hb).symm)
      have hh := hole_after_one hw (by omega) hblt (by omega : index w 1 < index w 2)
      rw [← e] at hh
      exact hrec (holes_mem.mp hh).2
    change index z 2 + 1 = n
    have hl : z.length = n := good_length hz
    by_contra! neq
    have hm := fill_hole_anti hbhole hhlast (by omega : index z 2 < n - 1)
    change entry z (n - 1) ≤ entry z (index z 2) at hm
    rw [entry_index hbz] at hm
    have hlastz : n - 1 < z.length := by omega
    have hv : 1 ≤ entry z (n - 1) ∧ entry z (n - 1) ≤ n :=
      (good_mem hz).mp (entry_mem hlastz)
    rcases (show entry z (n - 1) = 1 ∨ entry z (n - 1) = 2 by omega) with h1 | h2
    · have e := index_entry (good_nodup hz) hlastz
      change index z (entry z (n - 1)) = n - 1 at e
      rw [h1, index_one_fill hw (by omega)] at e
      omega
    · have e := index_entry (good_nodup hz) hlastz
      change index z (entry z (n - 1)) = n - 1 at e
      rw [h2] at e
      omega

lemma hole_after_two {n : ℕ} {w : Word} (hw : Good n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i < w.length) (hs : index w 2 < i) (ht : i ≠ index w 1) :
    i ∈ holes w := by
  refine holes_mem.mpr ⟨hi, ?_⟩
  by_contra h
  have hlt := leftMin_true.mp (bool_true_of_not_false h) _ hs
  rw [entry_index ((good_mem hw).mpr (by omega : 1 ≤ 2 ∧ 2 ≤ n))] at hlt
  have hh := (good_mem hw).mp (entry_mem hi)
  have e : entry w i = 1 := by omega
  have hh' := index_entry (good_nodup hw) hi
  rw [e] at hh'
  exact ht hh'.symm

lemma right_second {n : ℕ} {w : Word} (hw : Good n w) (hn : 0 < n) :
    (rightStats w).2.1 = n - index w 1 := by
  let z := simionSchmidt w
  let v := invKreweras z
  let t := index w 1
  have hz := simion_good hw
  have hv := cycle_good hz
  have hzlen : z.length = n := good_length hz
  have hvlen : v.length = n := good_length hv
  have hwlen := good_length hw
  have ht : index z 1 = t := index_one_fill hw hn
  have het (i : ℕ) (hi : i < n) : entry v i = index z (shifted n i) + 1 := by
    rw [← hzlen] at hi
    rw [cycle_entry hi, hzlen]
  have hformula (i : ℕ) (hi : i < n) :
      ((positions v).all fun j => j ≤ i || entry v i > entry v j) =
        decide (t < entry v i) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      positions, List.mem_range, hvlen]
    constructor
    · intro ha
      have hl : n - 1 < n := by omega
      have he := het (n - 1) hl
      rw [shifted_at_end (by omega : n - 1 + 1 = n), ht] at he
      rcases ha (n - 1) hl with h | h
      · have e : i = n - 1 := by omega
        rw [e, he]
        omega
      · omega
    · intro he j hj
      by_cases hij : j ≤ i
      · exact Or.inl hij
      · refine Or.inr ?_
        have hei := het i hi
        have hej := het j hj
        have hpi : i + 1 < n := by omega
        have hpi' := shifted_of_lt hpi
        rcases lt_or_eq_of_le (show j + 1 ≤ n by omega) with hpj | hpj
        · have hpj' := shifted_of_lt hpj
          let x := index z (i + 2)
          let y := index z (j + 2)
          have hx : x < z.length := index_lt ((good_mem hz).mpr (by omega : 1 ≤ i + 2 ∧ i + 2 ≤ n))
          have hy : y < z.length := index_lt ((good_mem hz).mpr (by omega : 1 ≤ j + 2 ∧ j + 2 ≤ n))
          rw [hpi'] at hei
          rw [hpj'] at hej
          change entry v i = x + 1 at hei
          change entry v j = y + 1 at hej
          have hne : x ≠ t := by
            intro h
            have r := index_injective ((good_mem hz).mpr (by omega : 1 ≤ i + 2 ∧ i + 2 ≤ n))
              ((good_mem hz).mpr (by omega : 1 ≤ 1 ∧ 1 ≤ n)) (h.trans ht.symm)
            omega
          have hxt : t < x := by omega
          by_contra! h
          have hxy : x < y := by
            have r : x ≠ y := by
              intro e
              have h' := index_injective ((good_mem hz).mpr (by omega : 1 ≤ i + 2 ∧ i + 2 ≤ n))
                ((good_mem hz).mpr (by omega : 1 ≤ j + 2 ∧ j + 2 ≤ n)) e
              omega
            omega
          have hoy := hole_after_one hw hn (by omega : y < w.length) (by omega : index w 1 < y)
          have hox := hole_after_one hw hn (by omega : x < w.length) hxt
          have dec := fill_hole_anti hox hoy hxy
          change entry z y ≤ entry z x at dec
          rw [entry_index ((good_mem hz).mpr (by omega : 1 ≤ j + 2 ∧ j + 2 ≤ n)),
            entry_index ((good_mem hz).mpr (by omega : 1 ≤ i + 2 ∧ i + 2 ≤ n))] at dec
          omega
        · rw [shifted_at_end hpj, ht] at hej
          have hne : entry v i ≠ entry v j := fun e =>
            hij (by rw [entry_inj (good_nodup hv) (by omega : i < v.length)
              (by omega : j < v.length) e])
          omega
  change ((positions v).filter fun i => (positions v).all
    fun j => j ≤ i || entry v i > entry v j).length = n - t
  rw [List.filter_congr (fun i hi => hformula i (by simpa [positions, hvlen] using hi)),
    filter_positions_by_entry v (fun a => decide (t < a)), (List.Perm.filter _ hv).length_eq, filter_range'_gt]

end Mo290487
namespace Mo290487

lemma anchoredOne_zero {w : Word} (hw : w.length < 3) : anchoredOne w = 0 := by
  unfold anchoredOne
  have eq : ((positions w).map fun j =>
        ((positions w).filter fun k => 0 < j && j < k &&
          entry w 0 < entry w j && entry w j < entry w k).length) =
      (positions w).map (fun _ => (0 : ℕ)) := by
    apply List.map_congr_left
    intro j hj
    have hj' : j < w.length := by simpa [positions] using hj
    suffices e : (positions w).filter (fun k => 0 < j && j < k &&
        entry w 0 < entry w j && entry w j < entry w k) = [] by simp [e]
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have hk' : k < w.length := by simpa [positions] using hk
    intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    omega
  rw [eq]
  simp

lemma right_first {n : ℕ} {w : Word} (hw : Good n w) :
    (rightStats w).1 = index w 1 - index w 2 - 1 := by
  let z := simionSchmidt w
  let v := invKreweras z
  let s := index w 2
  let t := index w 1
  have hz : Good n z := simion_good hw
  have hv : Good n v := cycle_good hz
  have hwlen := good_length hw
  have hzlen : z.length = n := good_length hz
  have hvlen : v.length = n := good_length hv
  change anchoredOne v = t - s - 1
  by_cases hn : 2 ≤ n
  swap
  · rw [anchoredOne_zero (by omega : v.length < 3)]
    have hl : t ≤ w.length := List.idxOf_le_length ..
    omega
  have ht : index z 1 = t := index_one_fill hw (by omega)
  have het (i : ℕ) (hi : i < n) : entry v i = index z (shifted n i) + 1 := by
    rw [← hzlen] at hi
    rw [cycle_entry hi, hzlen]
  have he0 := het 0 (by omega)
  rw [shifted_of_lt (by omega : 0 + 1 < n)] at he0
  change entry v 0 = index z 2 + 1 at he0
  have helast := het (n - 1) (by omega)
  rw [shifted_at_end (by omega : n - 1 + 1 = n), ht] at helast
  rcases index_two_fill hw hn with ⟨hs, eh⟩ | ⟨hs, eh⟩
  swap
  · rw [show t - s - 1 = 0 by exact Nat.sub_eq_zero_of_le (by omega : t - s ≤ 1)]
    have ee : entry v 0 = n := he0.trans eh
    unfold anchoredOne
    have e : ((positions v).map fun j =>
          ((positions v).filter fun k => 0 < j && j < k &&
            entry v 0 < entry v j && entry v j < entry v k).length) =
        (positions v).map (fun _ => (0 : ℕ)) := by
      apply List.map_congr_left
      intro j hj
      have hm := (good_mem hv).mp (entry_mem (by simpa [positions] using hj : j < v.length))
      suffices hh : (positions v).filter (fun k => 0 < j && j < k &&
          entry v 0 < entry v j && entry v j < entry v k) = [] by simp [hh]
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      simp [ee, not_lt_of_ge hm.2]
    rw [e]
    simp
  have hst : s < t := hs
  rw [eh] at he0
  change entry v 0 = s + 1 at he0
  let p : ℕ → Bool := fun a => s + 1 < a && a < t + 1
  have hfilter (j : ℕ) (hj : j < n) :
      ((positions v).filter fun k => 0 < j && j < k &&
        entry v 0 < entry v j && entry v j < entry v k) =
      (positions v).filter (fun k => p (entry v j) && k == n - 1) := by
    apply List.filter_congr
    intro k hk
    have hk' : k < n := by simpa [positions, hvlen] using hk
    rw [Bool.eq_iff_iff]
    simp only [p, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨hjpos, hjk⟩, h0j⟩, hjk'⟩
      have hlast : k = n - 1 := by
        by_contra! hne
        have ej := het j hj
        have ek := het k hk'
        rw [shifted_of_lt (by omega : j + 1 < n)] at ej
        rw [shifted_of_lt (by omega : k + 1 < n)] at ek
        let x := index z (j + 2)
        let y := index z (k + 2)
        change entry v j = x + 1 at ej
        change entry v k = y + 1 at ek
        have hx := (good_mem hz).mpr (by omega : 1 ≤ j + 2 ∧ j + 2 ≤ n)
        have hy := (good_mem hz).mpr (by omega : 1 ≤ k + 2 ∧ k + 2 ≤ n)
        have hxlt : x < z.length := index_lt hx
        have hylt : y < z.length := index_lt hy
        have hne' (b : ℕ) (hb : 2 ≤ b) (hm : b ∈ z) : index z b ≠ t := by
          intro e
          have ee := index_injective hm ((good_mem hz).mpr (by omega : 1 ≤ 1 ∧ 1 ≤ n))
            (e.trans ht.symm)
          omega
        have hox := hole_after_two hw hn (by omega : x < w.length)
          (by omega : index w 2 < x) (hne' (j + 2) (by omega) hx)
        have hoy := hole_after_two hw hn (by omega : y < w.length)
          (by omega : index w 2 < y) (hne' (k + 2) (by omega) hy)
        have dec := fill_hole_anti hox hoy (by omega : x < y)
        change entry z y ≤ entry z x at dec
        rw [entry_index hx, entry_index hy] at dec
        omega
      rw [hlast, helast] at hjk'
      exact ⟨⟨by omega, by omega⟩, hlast⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      have hjpos : 0 < j := by
        by_contra! hn'
        have eq : j = 0 := by omega
        rw [eq, he0] at h1
        omega
      refine ⟨⟨⟨hjpos, ?_⟩, by omega⟩, by omega⟩
      by_contra! h
      have h' : j = n - 1 := by omega
      rw [h', helast] at h2
      omega
  have hsingle : ((positions v).filter fun k => k == n - 1) = [n - 1] := by
    have hm : n - 1 ∈ positions v := by simp [positions, hvlen]; omega
    let l := (positions v).filter fun k => k == n - 1
    change l = [n - 1]
    have hall (a : ℕ) : a ∈ l ↔ a = n - 1 := by
      constructor
      · simp [l]
      · rintro rfl
        simpa [l] using hm
    have hnd : l.Nodup := List.Nodup.filter _ List.nodup_range
    cases hl : l with
    | nil => have e := (hall (n - 1)).mpr rfl; simp [hl] at e
    | cons a tail =>
      have ea := (hall a).mp (by simp [hl])
      subst a
      have etail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons b bs =>
          have eb := (hall b).mp (by simp [hl])
          subst b
          simp [hl] at hnd
      simp [etail]
  unfold anchoredOne
  calc
    _ = ((positions v).map fun j => if p (entry v j) then 1 else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [hfilter j (by simpa [positions, hvlen] using hj)]
      cases p (entry v j) <;> simp [hsingle]
    _ = (v.filter p).length := by
      rw [sum_bool_length]
      exact filter_positions_by_entry v p
    _ = t - s - 1 := by
      rw [(List.Perm.filter p hv).length_eq]
      have htlt : t < n := by
        have hh := index_lt ((good_mem (a := 1) hw).mpr (by omega))
        omega
      change ((List.range' 1 n).filter
        (fun a => s + 1 < a && a < t + 1)).length = _
      rw [filter_range'_interval]
      rw [show Finset.Ioo (s+1) (t+1) ∩ Finset.Icc 1 n = Finset.Ioo (s+1) (t+1) by
        ext a
        simp
        omega, Nat.card_Ioo]
      omega

end Mo290487
namespace Mo290487

/- A marked succession can be contracted and restored after its predecessor. -/

def Adj (a b : ℕ) : List ℕ → Prop
  | [] => False
  | x :: xs => (x = a ∧ xs.head? = some b) ∨ Adj a b xs

lemma adj_split {a b : ℕ} {w : Word} :
    Adj a b w ↔ ∃ l r, w = l ++ a :: b :: r := by
  induction w with
  | nil => simp [Adj]
  | cons x xs ih =>
    constructor
    · intro h
      change (x = a ∧ xs.head? = some b) ∨ Adj a b xs at h
      rcases h with ⟨rfl, e⟩ | h
      · cases xs with
        | nil => simp at e
        | cons z zs =>
          have e' : z = b := by simpa using e
          subst z
          exact ⟨[], zs, rfl⟩
      · obtain ⟨l, r, e⟩ := ih.mp h
        exact ⟨x :: l, r, by simp [e]⟩
    · rintro ⟨l, r, e⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        exact Or.inl ⟨e.1, by simp [e.2]⟩
      | cons y l =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact Or.inr (ih.mpr ⟨l, r, e.2⟩)

lemma adj_consecutive {a b : ℕ} {w : Word} (hw : w.Nodup) (ha : a ∈ w) (hb : b ∈ w) :
    Adj a b w ↔ index w b = index w a + 1 := by
  constructor
  · intro h
    obtain ⟨l, r, rfl⟩ := adj_split.mp h
    have h1 : l.length < (l ++ a :: b :: r).length := by simp
    have h2 : l.length + 1 < (l ++ a :: b :: r).length := by simp
    have e1 : entry (l ++ a :: b :: r) l.length = a := by
      rw [entry_at h1, List.getElem_append_right (by rfl)]
      simp
    have e2 : entry (l ++ a :: b :: r) (l.length+1) = b := by
      rw [entry_at h2, List.getElem_append_right (by omega)]
      simp
    have ee1 := index_entry hw h1
    have ee2 := index_entry hw h2
    rw [e1] at ee1
    rw [e2] at ee2
    omega
  · intro h
    let i := index w a
    have hi : i < w.length := index_lt ha
    have hj : i + 1 < w.length := h ▸ index_lt hb
    have hdrop : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
    have htail : w.drop i = a :: b :: w.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons hi]
      change w[i] :: w.drop (i+1) = _
      rw [List.drop_eq_getElem_cons hj]
      have ee : entry w (i + 1) = b := by
        have e : i + 1 = index w b := h.symm
        rw [e, entry_index hb]
      rw [← entry_at hi, entry_index ha, ← entry_at hj, ee]
    exact adj_split.mpr ⟨w.take i, w.drop (i + 2), hdrop.trans (congrArg _ htail)⟩

def insertAfter (a b : ℕ) (w : Word) : Word :=
  w.flatMap (fun c => if c = a then [c,b] else [c])

lemma insertAfter_split {a b : ℕ} {l r : Word} (ha : a ∉ l) (hb : a ∉ r) :
    insertAfter a b (l ++ a :: r) = l ++ a :: b :: r := by
  have he (s : Word) (hs : a ∉ s) :
      s.flatMap (fun c => if c = a then [c,b] else [c]) = s := by
    induction s with
    | nil => rfl
    | cons c cs ih =>
      have h' : c ≠ a := by aesop
      have hs' : a ∉ cs := by aesop
      simp [h', ih hs']
  simp [insertAfter, List.flatMap_append, he l ha, he r hb]

lemma adj_insert_other (l r : Word) {a b p x : ℕ}
    (ha : a ≠ p) (ha' : a ≠ x) :
    Adj a b (l ++ p :: x :: r) ↔ Adj a b (l ++ p :: r) := by
  induction l with
  | nil => simp [Adj, Ne.symm ha, Ne.symm ha']
  | cons c l ih =>
    have e : (l ++ p :: x :: r).head? = (l ++ p :: r).head? := by cases l <;> rfl
    simp [Adj, e, ih]

def wordOn (v : Finset ℕ) (w : Word) : Prop :=
  w.Nodup ∧ w.toFinset = v

def markOk (a : Finset ℕ) (w : Word) : Prop :=
  ∀ x ∈ a, Adj (x - 1) x w

def deleteValues (a : Finset ℕ) (w : Word) : Word :=
  w.filter fun x => decide (x ∉ a)

lemma wordOn_omit {v : Finset ℕ} {w : Word} (hw : wordOn v w) (a : Finset ℕ) :
    wordOn (v \ a) (deleteValues a w) := by
  refine ⟨List.Nodup.filter _ hw.1, ?_⟩
  ext x
  simp [deleteValues, ← hw.2]

lemma omit_erase {a : Finset ℕ} {x : ℕ} (hx : x ∈ a) (w : Word) :
    deleteValues (a.erase x) (deleteValues {x} w) = deleteValues a w := by
  unfold deleteValues
  rw [List.filter_filter]
  apply List.filter_congr
  intro y hy
  by_cases h : y = x
  · subst y
    simp [hx]
  · simp [h]

lemma restore_deletion {x : ℕ} {l r : Word}
    (hl : x ∉ l) (hr : x ∉ r) (hp : x - 1 ≠ x) :
    deleteValues {x} (l ++ (x-1) :: x :: r) = l ++ (x-1) :: r := by
  have e (s : Word) (hs : x ∉ s) : deleteValues {x} s = s :=
    List.filter_eq_self.mpr (by intro y hy; simp; aesop)
  have hl' := e l hl
  have hr' := e r hr
  simp only [deleteValues, Finset.mem_singleton, decide_not] at hl' hr' ⊢
  rw [List.filter_append, hl']
  simp [hp, hr']

lemma restore_unique {x : ℕ} {w : Word} (hw : w.Nodup) (ha : Adj (x-1) x w) :
    insertAfter (x-1) x (deleteValues {x} w) = w := by
  obtain ⟨l, r, rfl⟩ := adj_split.mp ha
  have h := List.nodup_append.mp hw
  have h' := List.nodup_cons.mp h.2.1
  have h'' := List.nodup_cons.mp h'.2
  have hxl : x ∉ l := fun hl => h.2.2 x hl x (by simp) rfl
  have hpl : x-1 ∉ l := fun hl => h.2.2 (x-1) hl (x-1) (by simp) rfl
  have hp : x - 1 ≠ x := by
    intro he
    exact h'.1 (by simp [he])
  rw [restore_deletion hxl h''.1 hp, insertAfter_split hpl (by simpa using (fun hr => h'.1 (by simp [hr])))]

lemma mark_erase_of_mark {a : Finset ℕ} {x : ℕ} {w : Word}
    (hw : w.Nodup) (hm : markOk a w) (hx : x ∈ a) (hmax : ∀ y ∈ a, y ≤ x)
    (hpos : 1 < x) : markOk (a.erase x) (deleteValues {x} w) := by
  obtain ⟨l, r, rfl⟩ := adj_split.mp (hm x hx)
  have h := List.nodup_append.mp hw
  have h' := List.nodup_cons.mp h.2.1
  have h'' := List.nodup_cons.mp h'.2
  have hxl : x ∉ l := fun hl => h.2.2 x hl x (by simp) rfl
  rw [restore_deletion hxl h''.1 (by omega)]
  intro y hy
  obtain ⟨hyne, hy'⟩ := Finset.mem_erase.mp hy
  have hle := hmax y hy'
  exact (adj_insert_other l r (by omega) (by omega)).mp (hm y hy')

lemma mark_extension {a v : Finset ℕ} {x : ℕ} {u : Word}
    (hmax : ∀ y ∈ a, y ≤ x) (hxv : x ∈ v)
    (hpv : x - 1 ∈ v) (hpos : 1 < x)
    (hu : wordOn (v.erase x) u) (hm : markOk (a.erase x) u) :
    wordOn v (insertAfter (x-1) x u) ∧ markOk a (insertAfter (x-1) x u) ∧
      deleteValues {x} (insertAfter (x-1) x u) = u := by
  have hpm : x - 1 ∈ u := by
    rw [← List.mem_toFinset, hu.2]
    exact Finset.mem_erase.mpr ⟨by omega, hpv⟩
  have hxm : x ∉ u := by
    rw [← List.mem_toFinset, hu.2]
    simp
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hpm
  have hnodup := List.nodup_append.mp hu.1
  have hsep := List.nodup_cons.mp hnodup.2.1
  have hpl : x-1 ∉ l := fun hl => hnodup.2.2 (x-1) hl (x-1) (by simp) rfl
  have hxl : x ∉ l := fun hl => hxm (List.mem_append.mpr (Or.inl hl))
  have hxr : x ∉ r := fun hr => hxm (List.mem_append.mpr (Or.inr (by simp [hr])))
  rw [insertAfter_split hpl hsep.1]
  refine ⟨⟨?_, ?_⟩, ?_, restore_deletion hxl hxr (by omega)⟩
  · simp only [List.nodup_append, List.nodup_cons]
    refine ⟨hnodup.1, ⟨by simp [hsep.1, show x-1 ≠ x by omega], hxr, hsep.2⟩, ?_⟩
    intro a ha b hb e
    subst b
    simp only [List.mem_cons] at hb
    rcases hb with h | h | h
    · exact hpl (h ▸ ha)
    · exact hxl (h ▸ ha)
    · exact hnodup.2.2 a ha a (by simp [h]) rfl
  · ext z
    have hz := Finset.ext_iff.mp hu.2 z
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_erase] at hz ⊢
    by_cases h : z = x
    · simpa [h] using hxv
    · simp [h] at hz ⊢
      tauto
  · intro y hy
    by_cases he : y = x
    · subst y
      exact adj_split.mpr ⟨l, r, rfl⟩
    · have hy' : y ∈ a.erase x := Finset.mem_erase.mpr ⟨he, hy⟩
      have hle := hmax y hy
      exact (adj_insert_other l r (by omega) (by omega)).mpr (hm y hy')

lemma unique_expansion (a v : Finset ℕ) (u : Word)
    (ha : ∀ x ∈ a, x ∈ v ∧ x - 1 ∈ v ∧ 1 < x)
    (hu : wordOn (v \ a) u) :
    ∃! w : Word, wordOn v w ∧ markOk a w ∧ deleteValues a w = u := by
  induction a using Finset.strongInductionOn generalizing v with
  | _ a ih =>
    by_cases h : a.Nonempty
    · let x := a.max' h
      have hx : x ∈ a := Finset.max'_mem _ _
      have hmax : ∀ y ∈ a, y ≤ x := fun y hy => Finset.le_max' _ _ hy
      have hp := ha x hx
      have hsmall : a.erase x ⊂ a := Finset.erase_ssubset hx
      have ha' : ∀ y ∈ a.erase x, y ∈ v.erase x ∧ y - 1 ∈ v.erase x ∧ 1 < y := by
        intro y hy
        obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
        have hle := hmax y hy'
        have he := ha y hy'
        exact ⟨Finset.mem_erase.mpr ⟨hne, he.1⟩,
          Finset.mem_erase.mpr ⟨by omega, he.2.1⟩, he.2.2⟩
      have hset : v.erase x \ a.erase x = v \ a := by
        ext z
        by_cases hz : z = x <;> simp [hz, hx]
      obtain ⟨u', hu', huniq⟩ := ih (a.erase x) hsmall (v.erase x) ha'
        (by simpa [hset] using hu)
      have he := mark_extension hmax hp.1 hp.2.1 hp.2.2 hu'.1 hu'.2.1
      refine ⟨_, ⟨he.1, he.2.1, ?_⟩, ?_⟩
      · rw [← omit_erase hx, he.2.2, hu'.2.2]
      · intro w hw
        have hword := wordOn_omit hw.1 ({x} : Finset ℕ)
        have hword' : wordOn (v.erase x) (deleteValues {x} w) := by
          rw [show v.erase x = v \ {x} by ext z; simp [and_comm]]
          exact hword
        have hmarks := mark_erase_of_mark hw.1.1 hw.2.1 hx hmax hp.2.2
        have hkeep : deleteValues (a.erase x) (deleteValues {x} w) = u := by rw [omit_erase hx, hw.2.2]
        have hsame := huniq _ ⟨hword', hmarks, hkeep⟩
        rw [← hsame, restore_unique hw.1.1 (hw.2.1 x hx)]
    · have h' : a = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst a
      have hh (w : Word) : deleteValues ∅ w = w := by simp [deleteValues]
      refine ⟨u, ⟨by simpa using hu, by simp [markOk], hh u⟩, ?_⟩
      intro w hw
      simpa [hh] using hw.2.2

end Mo290487
namespace Mo290487

def recordValues (cmp : ℕ → ℕ → Bool) (pre : Word) : Word → Word
  | [] => []
  | a :: as =>
    let rest := recordValues cmp (a :: pre) as
    if pre.all (cmp a) then a :: rest else rest

lemma entry_cons_succ (a : ℕ) (w : Word) (i : ℕ) :
    entry (a :: w) (i + 1) = entry w i := by simp [entry]

lemma entry_cons_zero (a : ℕ) (w : Word) : entry (a :: w) 0 = a := by simp [entry]

lemma records_filter (cmp : ℕ → ℕ → Bool) (pre w : Word) :
    (((positions w).filter fun i => pre.all (cmp (entry w i)) &&
      (List.range i).all (fun j => cmp (entry w i) (entry w j))).map (entry w)) =
      recordValues cmp pre w := by
  induction w generalizing pre with
  | nil => rfl
  | cons a w ih =>
    have erange : positions (a :: w) = 0 :: (positions w).map (· + 1) := by
      simp [positions, List.range_succ_eq_map]
    rw [erange, List.filter_cons]
    simp only [entry_cons_zero, List.range_zero, List.all_nil, Bool.and_true,
      recordValues]
    have ee : (((positions w).map (· + 1)).filter fun i =>
        pre.all (cmp (entry (a :: w) i)) &&
        (List.range i).all (fun j => cmp (entry (a :: w) i) (entry (a :: w) j))).map
        (entry (a :: w)) = recordValues cmp (a :: pre) w := by
      rw [List.filter_map, List.map_map, ← ih]
      let p : ℕ → Bool := fun i => pre.all (cmp (entry (a :: w) i)) &&
        (List.range i).all (fun j => cmp (entry (a :: w) i) (entry (a :: w) j))
      let q : ℕ → Bool := fun i => (a :: pre).all (cmp (entry w i)) &&
        (List.range i).all (fun j => cmp (entry w i) (entry w j))
      have ep : p ∘ (· + 1) = q := by
        funext i
        simp [p, q, Function.comp_def, List.range_succ_eq_map, entry_cons_succ,
          entry_cons_zero, Nat.succ_eq_add_one, Bool.and_left_comm, Bool.and_assoc]
      change List.map (entry (a :: w) ∘ (· + 1)) (List.filter (p ∘ (· + 1)) (positions w)) =
        List.map (entry w) (List.filter q (positions w))
      rw [ep]
      rfl
    cases h : pre.all (cmp a) <;> simp [ee, entry_cons_zero]

lemma left_records_length (w : Word) :
    (leftStats w).2.2.2 = (recordValues (fun a b => a < b) [] w).length := by
  rw [← records_filter]
  simp [leftStats]
  rfl

lemma records_delete_aux (cmp : ℕ → ℕ → Bool) (A : Finset ℕ)
    (trans : ∀ {a b c : ℕ}, cmp a b = false → cmp b c = false → cmp a c = false)
    (pre w : Word)
    (hpre : ∀ a ∈ pre, ∃ b ∈ pre, b ∉ A ∧ (a = b ∨ cmp a b = false))
    (hw : ∀ l r a, w = l ++ a :: r → a ∈ A → ∃ b ∈ l ++ pre, cmp a b = false) :
    recordValues cmp (deleteValues A pre) (deleteValues A w) = recordValues cmp pre w := by
  induction w generalizing pre with
  | nil => rfl
  | cons a w ih =>
    have htest : (deleteValues A pre).all (cmp a) = pre.all (cmp a) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, deleteValues, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h b hb
        obtain ⟨c, hc, hc', e⟩ := hpre b hb
        specialize h c ⟨hc, hc'⟩
        rcases e with rfl | e
        · exact h
        · cases hab : cmp a b
          · simp [trans hab e] at h
          · rfl
      · exact fun h b hb => h b hb.1
    have htail (l r : Word) (x : ℕ) (e : w = l ++ x :: r) (hx : x ∈ A) :
        ∃ b ∈ l ++ a :: pre, cmp x b = false := by
      obtain ⟨b, hb, hf⟩ := hw (a :: l) r x (by simp [e]) hx
      exact ⟨b, by simpa [List.mem_append, or_left_comm] using hb, hf⟩
    by_cases ha : a ∈ A
    · obtain ⟨b, hb, hf⟩ := hw [] w a rfl ha
      simp only [List.nil_append] at hb
      have hno : pre.all (cmp a) = false := by
        cases h : pre.all (cmp a)
        · rfl
        · simp [List.all_eq_true.mp h b hb] at hf
      have hh := ih (a :: pre) (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · obtain ⟨d, hd, hd', hd''⟩ := hpre b hb
          exact ⟨d, by simp [hd], hd', Or.inr (hd''.elim (fun e => e ▸ hf) (trans hf))⟩
        · obtain ⟨d, hd, hd', hh⟩ := hpre c hc
          exact ⟨d, by simp [hd], hd', hh⟩) htail
      simpa [recordValues, hno, deleteValues, ha] using hh
    · have hh := ih (a :: pre) (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨c, by simp, ha, Or.inl rfl⟩
        · obtain ⟨d, hd, hd', hdd⟩ := hpre c hc
          exact ⟨d, by simp [hd], hd', hdd⟩) htail
      have hstep (u : Word) : deleteValues A (a :: u) = a :: deleteValues A u := by
        simp [deleteValues, ha]
      rw [hstep, recordValues, htest, ← hstep, hh, recordValues]

lemma records_delete (cmp : ℕ → ℕ → Bool) (A : Finset ℕ)
    (trans : ∀ {a b c : ℕ}, cmp a b = false → cmp b c = false → cmp a c = false)
    (w : Word)
    (hw : ∀ l r a, w = l ++ a :: r → a ∈ A → ∃ b ∈ l, cmp a b = false) :
    recordValues cmp [] (deleteValues A w) = recordValues cmp [] w := by
  have h := records_delete_aux cmp A trans [] w (by simp) (by simpa using hw)
  exact h

lemma deleted_marks_earlier {A : Finset ℕ} {w : Word} (hw : w.Nodup)
    (hm : markOk A w) (l r : Word) (a : ℕ) (h : w = l ++ a :: r) (ha : a ∈ A) :
    a - 1 ∈ l := by
  have adj := hm a ha
  obtain ⟨l', r', e'⟩ := adj_split.mp adj
  subst w
  have hl : l.length < (l ++ a :: r).length := by simp
  have hl' : l'.length + 1 < (l ++ a :: r).length := by rw [e']; simp
  have hget {p s : Word} (b : ℕ) : entry (p ++ b :: s) p.length = b := by
    rw [entry_at (by simp), List.getElem_append_right (by rfl)]
    simp
  have e : entry (l ++ a :: r) (l'.length + 1) = a := by
    rw [e', entry_at (by simp), List.getElem_append_right (by omega)]
    simp
  have hlength := entry_inj hw hl' hl (e.trans (hget a).symm)
  have hpos : l'.length < l.length := by omega
  have ee : entry (l ++ a :: r) l'.length = a - 1 := by rw [e', hget]
  rw [entry_at (by omega : l'.length < (l ++ a :: r).length),
    List.getElem_append_left hpos] at ee
  rw [← ee]
  exact List.getElem_mem _

lemma left_records_delete {A : Finset ℕ} {w : Word} (hw : w.Nodup) (hm : markOk A w) :
    (leftStats w).2.2.2 = (recordValues (fun a b => a < b) [] (deleteValues A w)).length := by
  rw [left_records_length, records_delete]
  · intro a b c
    simp only [decide_eq_false_iff_not]
    omega
  · intro l r a h ha
    exact ⟨a - 1, deleted_marks_earlier hw hm l r a h ha, by simp⟩

end Mo290487
namespace Mo290487

/- In the inverse word, a mark prescribes both a value and its slot. -/

def Fits : List (Option ℕ) → Word → Prop
  | [], [] => True
  | o :: os, a :: as => (o = none ∨ o = some a) ∧ Fits os as
  | _, _ => False

lemma fits_length {m : List (Option ℕ)} {v : Word} (h : Fits m v) :
    v.length = m.length := by
  induction m generalizing v with
  | nil => cases v <;> simp_all [Fits]
  | cons o os ih =>
    cases v with
    | nil => simp [Fits] at h
    | cons a as =>
      exact congrArg Nat.succ (ih h.2)

lemma fits_some {m : List (Option ℕ)} {v : Word} (h : Fits m v) {i x : ℕ}
    (he : m[i]? = some (some x)) : entry v i = x := by
  induction m generalizing v i with
  | nil => simp at he
  | cons o os ih =>
    cases v with
    | nil => simp [Fits] at h
    | cons a as =>
      cases i with
      | zero =>
        simp at he
        subst o
        rcases h.1 with h' | h'
        · simp at h'
        · simpa [entry_cons_zero, eq_comm] using h'
      | succ i =>
        exact ih h.2 (by simpa using he)

lemma fits_of_spec {m : List (Option ℕ)} {v : Word} (hl : v.length = m.length)
    (h : ∀ i x, m[i]? = some (some x) → entry v i = x) : Fits m v := by
  induction m generalizing v with
  | nil => cases v <;> simp_all [Fits]
  | cons o os ih =>
    cases v with
    | nil => simp at hl
    | cons a as =>
      refine ⟨?_, ih (by simpa using hl) ?_⟩
      · cases o with
        | none => exact Or.inl rfl
        | some x =>
          have e := h 0 x (by simp)
          exact Or.inr (by simpa [entry_cons_zero, eq_comm] using e)
      · intro i x he
        simpa [entry_cons_succ] using h (i+1) x (by simpa using he)

lemma fits_mark_mem {m : List (Option ℕ)} {v : Word} (h : Fits m v) {x : ℕ}
    (hx : x ∈ m.filterMap id) : x ∈ v := by
  obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
  change o = some x at hox
  subst o
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ho
  have he : m[i]? = some (some x) := by rw [getElem?_pos m i hi, e]
  have hv : i < v.length := by rw [fits_length h]; exact hi
  have hmem := entry_mem hv
  rwa [fits_some h he] at hmem

def marks (m : List (Option ℕ)) := (m.filterMap id).toFinset

lemma marks_cons_none (m : List (Option ℕ)) : marks (none :: m) = marks m := rfl

lemma marks_cons_some (x : ℕ) (m : List (Option ℕ)) :
    marks (some x :: m) = insert x (marks m) := by simp [marks]

lemma maskUnique (m : List (Option ℕ)) (u : Word)
    (hu : u.Nodup) (hm : (m.filterMap id).Nodup)
    (hd : ∀ x ∈ u, x ∉ marks m)
    (hl : m.length = u.length + (m.filterMap id).length) :
    ∃! v : Word, v.Perm (u ++ m.filterMap id) ∧ Fits m v ∧ deleteValues (marks m) v = u := by
  induction m generalizing u with
  | nil =>
    have e : u = [] := by simpa using hl.symm
    subst u
    refine ⟨[], ⟨by simp, trivial, rfl⟩, ?_⟩
    intro v hv
    simpa using hv.1
  | cons o m ih =>
    cases o with
    | none =>
      cases u with
      | nil =>
        simp only [List.length_cons, List.length_nil, zero_add] at hl
        have hle : ((none :: m).filterMap id).length ≤ m.length := List.length_filterMap_le id m
        omega
      | cons x u =>
        have hx : x ∉ marks m := hd x (by simp)
        have hd' : ∀ y ∈ u, y ∉ marks m := fun y hy => hd y (by simp [hy])
        obtain ⟨v, hv, huniq⟩ := ih u (List.nodup_cons.mp hu).2 (by simpa using hm) hd'
          (by change m.length + 1 = u.length + 1 + (m.filterMap id).length at hl; omega)
        refine ⟨x :: v, ⟨by simpa using hv.1.cons x, ⟨Or.inl rfl, hv.2.1⟩, ?_⟩, ?_⟩
        · rw [marks_cons_none]
          have hstep : deleteValues (marks m) (x :: v) = x :: deleteValues (marks m) v :=
            by simp [deleteValues, hx]
          rw [hstep, hv.2.2]
        · rintro (_ | a) hw
          · simp [Fits] at hw
          rename_i w
          have hnodup : (a :: w).Nodup := hw.1.nodup_iff.mpr (by
            simp only [List.nodup_append]
            exact ⟨hu, hm, fun z hz y hy e => hd z hz (by simpa [marks, e] using hy)⟩)
          have haq : a ∉ marks m := fun ha => (List.nodup_cons.mp hnodup).1
            (fits_mark_mem hw.2.1.2 (by simpa [marks] using ha))
          have hdel := hw.2.2
          rw [marks_cons_none] at hdel
          have hstep : deleteValues (marks m) (a :: w) = a :: deleteValues (marks m) w :=
            by simp [deleteValues, haq]
          rw [hstep, List.cons.injEq] at hdel
          obtain ⟨rfl, hdel⟩ := hdel
          have hwperm : w.Perm (u ++ m.filterMap id) := by simpa using hw.1
          rw [huniq w ⟨hwperm, hw.2.1.2, hdel⟩]
    | some x =>
      have hmx : x ∉ marks m := by simpa [marks] using (List.nodup_cons.mp hm).1
      have hu' : x ∉ u := fun h => hd x h (by simp [marks_cons_some])
      have hd' : ∀ y ∈ u, y ∉ marks m := fun y hy hm' => hd y hy (by simp [marks_cons_some, hm'])
      obtain ⟨v, hv, huniq⟩ := ih u hu (List.nodup_cons.mp hm).2 hd'
        (by change m.length + 1 = u.length + ((m.filterMap id).length + 1) at hl; omega)
      have hdis : ∀ {w : Word}, x ∉ w →
          deleteValues (insert x (marks m)) w = deleteValues (marks m) w := by
        intro w hw
        apply List.filter_congr
        intro y hy
        have h : y ≠ x := by aesop
        simp [h]
      have hnot : x ∉ u ++ m.filterMap id := by
        intro h
        rcases List.mem_append.mp h with h | h
        · exact hu' h
        · exact hmx (List.mem_toFinset.mpr h)
      have hn : x ∉ v := fun h => hnot (hv.1.mem_iff.mp h)
      have perm : (x :: v).Perm (u ++ (x :: m.filterMap id)) :=
        (hv.1.cons x).trans (List.perm_middle.symm)
      refine ⟨x :: v, ⟨perm, ⟨Or.inr rfl, hv.2.1⟩, ?_⟩, ?_⟩
      · rw [marks_cons_some]
        have hstep : deleteValues (insert x (marks m)) (x :: v) =
            deleteValues (insert x (marks m)) v := by simp [deleteValues]
        rw [hstep, hdis hn, hv.2.2]
      · rintro (_ | a) hw
        · simp [Fits] at hw
        rename_i w
        have e : x = a := by simpa using hw.2.1.1
        subst a
        have hwp : w.Perm (u ++ m.filterMap id) :=
          List.Perm.cons_inv (hw.1.trans List.perm_middle)
        have hxw : x ∉ w := fun h => by
          exact hnot (hwp.mem_iff.mp h)
        have hdel := hw.2.2
        rw [marks_cons_some] at hdel
        have hstep : deleteValues (insert x (marks m)) (x :: w) =
            deleteValues (insert x (marks m)) w := by simp [deleteValues]
        rw [hstep, hdis hxw] at hdel
        rw [huniq w ⟨hwp, hw.2.1.2, hdel⟩]

def slots (n : ℕ) (A : Finset ℕ) : List (Option ℕ) :=
  (List.range n).map fun i => if i ∈ A then some i else none

lemma slots_lookup (n : ℕ) (A : Finset ℕ) {i : ℕ} (hi : i < n) :
    (slots n A)[i]? = some (if i ∈ A then some i else none) := by
  rw [getElem?_pos _ _ (by simpa [slots] using hi)]
  simp [slots]

lemma slots_marks (n : ℕ) (A : Finset ℕ) :
    (slots n A).filterMap id = (List.range n).filter fun i => decide (i ∈ A) := by
  simp only [slots, List.filterMap_map, Function.comp_def, id_eq]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a ∈ A <;> simp [h, ih]

lemma slots_marks_set (n : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range n) :
    marks (slots n A) = A := by
  unfold marks
  rw [slots_marks]
  ext a
  have h : a ∈ A → a < n := by
    intro ha
    simpa using hA ha
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun ha => ⟨h ha, ha⟩⟩

lemma slots_fits {n : ℕ} {A : Finset ℕ} {v : Word} (hl : v.length = n) :
    Fits (slots n A) v ↔ ∀ i ∈ A, i < n → entry v i = i := by
  constructor
  · intro h i hi hi'
    exact fits_some h (by simp [slots_lookup n A hi', hi])
  · intro h
    apply fits_of_spec (by simp [slots, hl])
    intro i x he
    have hi : i < n := by
      by_contra! hh
      have hi' : (slots n A).length ≤ i := by simpa [slots] using hh
      rw [getElem?_neg (slots n A) i (by omega : ¬ i < (slots n A).length)] at he
      cases he
    rw [slots_lookup n A hi] at he
    by_cases e : i ∈ A
    · simp [e] at he
      exact (h i e hi).trans he
    · simp [e] at he

end Mo290487
namespace Mo290487

/- Relabel the retained inverse positions using the location of 1. -/

def flip (n t x : ℕ) : ℕ := if x < t then n + 1 - t + x else n + 1 - x

def unflip (n t y : ℕ) : ℕ := if n + 1 - t < y then y - (n + 1 - t) else n + 1 - y

lemma flip_mem {n t x : ℕ} (ht : 1 ≤ t ∧ t ≤ n) (hx : 1 ≤ x ∧ x ≤ n) :
    1 ≤ flip n t x ∧ flip n t x ≤ n := by
  unfold flip
  split <;> omega

lemma unflip_mem {n t y : ℕ} (hy : 1 ≤ y ∧ y ≤ n) :
    1 ≤ unflip n t y ∧ unflip n t y ≤ n := by
  unfold unflip
  split <;> omega

lemma unflip_flip {n t x : ℕ} (ht : 1 ≤ t ∧ t ≤ n) (hx : 1 ≤ x ∧ x ≤ n) :
    unflip n t (flip n t x) = x := by
  unfold flip unflip
  split <;> split <;> omega

lemma flip_unflip {n t y : ℕ} (ht : 1 ≤ t ∧ t ≤ n) (hy : 1 ≤ y ∧ y ≤ n) :
    flip n t (unflip n t y) = y := by
  unfold flip unflip
  split <;> split <;> omega

lemma flip_injOn {n t : ℕ} (ht : 1 ≤ t ∧ t ≤ n) :
    Set.InjOn (flip n t) (↑(Finset.Icc 1 n) : Set ℕ) := by
  intro x hx y hy h
  have h1 := unflip_flip ht (by simpa using hx)
  have h2 := unflip_flip ht (by simpa using hy)
  rw [h] at h1
  exact h1.symm.trans h2

lemma unflip_injOn {n t : ℕ} (ht : 1 ≤ t ∧ t ≤ n) :
    Set.InjOn (unflip n t) (↑(Finset.Icc 1 n) : Set ℕ) := by
  intro x hx y hy h
  have h1 := flip_unflip ht (by simpa using hx)
  have h2 := flip_unflip ht (by simpa using hy)
  rw [h] at h1
  exact h1.symm.trans h2

lemma flip_image_compl {n t : ℕ} {A : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hA : A ⊆ Finset.Icc 1 n) :
    ((Finset.Icc 1 n \ A).image (flip n t)) =
      Finset.Icc 1 n \ A.image (flip n t) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
    refine ⟨flip_mem ht hx, ?_⟩
    rintro ⟨z, hz, he⟩
    have h := flip_injOn ht (by simpa using hx) (by simpa using hA hz) he.symm
    exact hxa (by simpa [h] using hz)
  · rintro ⟨hy, ha⟩
    refine ⟨unflip n t y, ⟨unflip_mem (t := t) hy, ?_⟩, flip_unflip ht hy⟩
    intro hm
    exact ha ⟨_, hm, flip_unflip ht hy⟩

lemma wordOn_map {V : Finset ℕ} {w : Word} {f : ℕ → ℕ}
    (hw : wordOn V w) (hf : Set.InjOn f (↑V : Set ℕ)) : wordOn (V.image f) (w.map f) := by
  refine ⟨(List.nodup_map_iff_inj_on hw.1).mpr ?_, ?_⟩
  · intro x hx y hy h
    apply hf _ _ h
    · simpa [← hw.2] using hx
    · simpa [← hw.2] using hy
  · ext x
    simp [← hw.2]

lemma flip_wordOn {n t : ℕ} {A : Finset ℕ} {w : Word}
    (ht : 1 ≤ t ∧ t ≤ n) (hA : A ⊆ Finset.Icc 1 n)
    (hw : wordOn (Finset.Icc 1 n \ A) w) :
    wordOn (Finset.Icc 1 n \ A.image (flip n t)) (w.map (flip n t)) := by
  rw [← flip_image_compl ht hA]
  apply wordOn_map hw
  intro x hx y hy h
  exact flip_injOn ht (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) h

lemma flip_cmp {n t a b : ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hta : t < a) :
    flip n t a < flip n t b ↔ b < a := by
  unfold flip
  split <;> split <;> omega

lemma flip_records_rec {n t : ℕ} (ht : 1 ≤ t ∧ t ≤ n) {pre w : Word}
    (hp : t ∈ pre) (hpre : ∀ a ∈ pre, 1 ≤ a ∧ a ≤ n)
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    recordValues (fun a b => a < b) (pre.map (flip n t)) (w.map (flip n t)) =
      (recordValues (fun a b => a > b) pre w).map (flip n t) := by
  induction w generalizing pre with
  | nil => rfl
  | cons a as ih =>
    have ha := hw a (by simp)
    have he : ((pre.map (flip n t)).all (fun b => flip n t a < b)) =
        pre.all (fun b => a > b) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
      by_cases e : t < a
      · exact ⟨fun h b hb => (flip_cmp ht ha (hpre b hb) e).mp (h b hb),
          fun h b hb => (flip_cmp ht ha (hpre b hb) e).mpr (h b hb)⟩
      · constructor
        · intro h
          have he := h t hp
          simp [flip] at he
          split at he <;> omega
        · intro h
          exact (e (h t hp)).elim
    have hh := ih (pre := a :: pre) (by simp [hp])
      (by intro b hb; rcases List.mem_cons.mp hb with rfl | hb; exact ha; exact hpre b hb)
      (fun b hb => hw b (by simp [hb]))
    rw [List.map_cons, recordValues, recordValues, he]
    have hh' : recordValues (fun a b => a < b) (flip n t a :: pre.map (flip n t))
          (as.map (flip n t)) = _ := hh
    rw [hh']
    split <;> rfl

lemma flip_records {n t : ℕ} (ht : 1 ≤ t ∧ t ≤ n) {w : Word}
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    recordValues (fun a b => a < b) [] ((t :: w).map (flip n t)) =
      (recordValues (fun a b => a > b) [] (t :: w)).map (flip n t) := by
  have h := flip_records_rec ht (pre := [t]) (w := w) (by simp)
    (by simpa using ht) hw
  have h' : recordValues (fun a b => a < b) [flip n t t] (w.map (flip n t)) =
      (recordValues (fun a b => a > b) [t] w).map (flip n t) := h
  simp only [List.map_cons, recordValues, List.all_nil, if_true, h']

end Mo290487
namespace Mo290487

def firstStats (w : Word) : ℕ × ℕ × ℕ :=
  ((leftStats w).1, (leftStats w).2.1, (leftStats w).2.2.2)

def invStats (n : ℕ) (v : Word) : ℕ × ℕ × ℕ :=
  (entry v 0 - entry v 1 - 1, n + 1 - entry v 0,
    (recordValues (fun a b => a > b) [] v).length)

noncomputable def leftMarks (n : ℕ) (w : Word) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 n).filter fun a => Adj (a - 1) a w

def fixedMarks (n : ℕ) (v : Word) : Finset ℕ :=
  (Finset.range n).filter (fun i => entry v i = i)

lemma inverse_word_entry {n : ℕ} (π : Equiv.Perm (Fin n)) {a : ℕ}
    (ha : a < n) : entry (wordOf π.symm) a = index (wordOf π) (a + 1) + 1 := by
  let i : Fin n := ⟨a, ha⟩
  let j := π.symm i
  have he : entry (wordOf π) j.val = a + 1 := by
    rw [wordOf_entry π j, show π j = i by simp [j]]
  have hj : j.val < (wordOf π).length := by simp [wordOf]
  have hre := index_entry (good_nodup (good_wordOf π)) hj
  rw [he] at hre
  rw [hre]
  exact wordOf_entry π.symm i

lemma fixedMarks_spec {n : ℕ} {v : Word} (hv : Good n v) :
    fixedMarks n v ⊆ Finset.Icc 1 (n - 1) := by
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hj, he⟩
  have hlt := Finset.mem_range.mp hj
  have hpos := (good_mem hv).mp (entry_mem (by rw [good_length hv]; exact hlt))
  rw [he] at hpos
  exact Finset.mem_Icc.mpr (by omega)

lemma wordRange_map (n : ℕ) : (List.range n).map (· + 1) = List.range' 1 n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Nat.add_comm]

lemma right_fourth_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (rightStats (wordOf π)).2.2.2 =
      (recordValues (fun a b => a > b) [] (wordOf π.symm)).length := by
  let w := wordOf π
  let v := wordOf π.symm
  have hw : Good n w := good_wordOf π
  have hv : Good n v := good_wordOf π.symm
  have hwlen := good_length hw
  have hvlen := good_length hv
  let p : ℕ → Bool := fun a =>
    (List.range (a-1)).all fun j => entry v j < entry v (a-1)
  have he (i : ℕ) (hi : i < w.length) :
      ((positions w).all fun j => j ≤ i || entry w i < entry w j) =
      p (entry w i) := by
    let a := entry w i
    have ha := (good_mem hw).mp (entry_mem hi)
    have hia : index w a = i := index_entry (good_nodup hw) hi
    have hvia : entry v (a - 1) = i + 1 := by
      have e := inverse_word_entry π (a := a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega, hia] at e
      exact e
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, positions,
      List.mem_range, p]
    change (∀ j < w.length, j ≤ i ∨ a < entry w j) ↔
      ∀ j < a - 1, entry v j < entry v (a - 1)
    rw [hvia]
    constructor
    · intro h j hj
      have hjw : j + 1 ∈ w := (good_mem hw).mpr (by omega)
      have hlt := index_lt hjw
      have he := entry_index hjw
      rcases h _ hlt with hle | hgt
      · have hne := index_injective hjw (entry_mem hi)
        have e : entry v j = index w (j+1) + 1 := inverse_word_entry π (by omega)
        rw [e]
        by_contra! r
        have ee : index w (j + 1) = index w a := by omega
        have ee' := hne ee
        change j + 1 = a at ee'
        omega
      · omega
    · intro h j hj
      by_cases hj' : j ≤ i
      · exact Or.inl hj'
      · refine Or.inr ?_
        have hb := (good_mem hw).mp (entry_mem hj)
        have hidx := index_entry (good_nodup hw) hj
        have hneq : entry w j ≠ a := fun eq =>
          hj' (le_of_eq (entry_inj (good_nodup hw) hj hi eq))
        by_contra! hba
        have e := h (entry w j - 1) (by omega)
        rw [inverse_word_entry π (by omega : entry w j - 1 < n),
          show entry w j - 1 + 1 = entry w j by omega, hidx] at e
        omega
  change ((positions w).filter fun i => (positions w).all
    fun j => j ≤ i || entry w i < entry w j).length = _
  rw [List.filter_congr (fun i hi => he i (by simpa [positions] using hi)),
    filter_positions_by_entry w p, (List.Perm.filter p hw).length_eq]
  rw [← wordRange_map, List.filter_map, List.length_map, ← records_filter]
  change _ = ((positions v).filter _ |>.map (entry v)).length
  simp only [List.length_map, List.all_nil, Bool.true_and, positions, hvlen]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  simp [p, v]

lemma right_base_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ((rightStats (wordOf π)).1, (rightStats (wordOf π)).2.1,
      (rightStats (wordOf π)).2.2.2) = invStats n (wordOf π.symm) := by
  let w := wordOf π
  let v := wordOf π.symm
  have hw : Good n w := good_wordOf π
  have hv : Good n v := good_wordOf π.symm
  have e0 : entry v 0 = index w 1 + 1 := inverse_word_entry π hn
  have hright := right_first hw
  have h2 := right_second hw hn
  have h4 := right_fourth_inverse π
  change _ = (entry v 0 - entry v 1 - 1, n + 1 - entry v 0, _)
  rw [hright, h2, h4, e0]
  by_cases h : 1 < n
  · have e1 : entry v 1 = index w 2 + 1 := inverse_word_entry π h
    rw [e1]
    have h1 : index w 1 - index w 2 - 1 = index w 1 + 1 - (index w 2 + 1) - 1 := by omega
    have h2' : n - index w 1 = n + 1 - (index w 1 + 1) := by omega
    rw [h1, h2']
  · have hh := index_lt ((good_mem (a := 1) hw).mpr (by omega))
    rw [good_length hw] at hh
    have hzero : index w 1 = 0 := by omega
    simp [hzero]

lemma right_mark_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (rightStats (wordOf π)).2.2.1 = (fixedMarks n (wordOf π.symm)).card := by
  let w := wordOf π
  let v := wordOf π.symm
  have hw : Good n w := good_wordOf π
  have hv : Good n v := good_wordOf π.symm
  have eq (i : ℕ) (hi : i + 1 < n) :
      entry w i = i + 2 ↔ entry v (i + 1) = i + 1 := by
    have hit : i < w.length := by rw [good_length hw]; omega
    have ha := (good_mem (a := i+2) hw).mpr (by omega)
    have hentry := index_entry (good_nodup hw) hit
    have hidx : entry v (i + 1) = index w (i + 2) + 1 := inverse_word_entry π hi
    constructor
    · intro h
      rw [h] at hentry
      rw [hidx, hentry]
    · intro h
      have e : index w (i+2) = i := by omega
      simpa [e] using entry_index ha
  change ((positions w).filter (fun i => entry w i == i + 2)).length = _
  have nd : (positions w).Nodup := List.nodup_range
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  apply Finset.card_bij (fun i _ => i+1)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, positions, List.mem_range, beq_iff_eq] at hi
    have hm := (good_mem hw).mp (entry_mem hi.1)
    rw [hi.2] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (eq i (by omega)).mp hi.2⟩
  · intro a _ b _ h
    omega
  · intro j hj
    have ht := Finset.mem_filter.mp hj
    have hl := Finset.mem_range.mp ht.1
    have hp := Finset.mem_Icc.mp (fixedMarks_spec hv hj)
    have e : j - 1 + 1 = j := by omega
    refine ⟨j-1, ?_, e⟩
    simp only [List.mem_toFinset, List.mem_filter, positions, List.mem_range, beq_iff_eq]
    refine ⟨by rw [good_length hw]; omega, (eq (j-1) (by omega)).mpr ?_⟩
    rw [e]
    exact ht.2

lemma left_marks_count {n : ℕ} {w : Word} (hw : Good n w) :
    (leftStats w).2.2.1 = (leftMarks n w).card := by
  classical
  have hn := good_length hw
  change ((positions w).filter (fun i => i + 1 < w.length &&
    entry w (i + 1) == entry w i + 1)).length = _
  have nd : (positions w).Nodup := List.nodup_range
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  let f : ℕ → ℕ := fun i => entry w (i + 1)
  have hf (i : ℕ) (hi :
      i ∈ ((positions w).filter (fun j => j + 1 < w.length &&
        entry w (j + 1) == entry w j + 1)).toFinset) :
      i + 1 < w.length ∧ f i = entry w i + 1 := by
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hi
    exact hi.2
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    obtain ⟨hl, he⟩ := hf i hi
    have hj : i < w.length := by omega
    have hm : 1 ≤ f i ∧ f i ≤ n := (good_mem hw).mp (entry_mem hl)
    have hb := (good_mem hw).mp (entry_mem hj)
    have hdiff : f i - 1 = entry w i := by omega
    have hadj : Adj (f i - 1) (f i) w := by
      rw [hdiff]
      apply (adj_consecutive (good_nodup hw) (entry_mem hj) (entry_mem hl)).mpr
      rw [index_entry (good_nodup hw) hl,
        index_entry (good_nodup hw) hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hadj⟩
  · intro i hi j hj e
    have eq := entry_inj (good_nodup hw) (hf i hi).1 (hf j hj).1 e
    omega
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hab := Finset.mem_Icc.mp ha'.1
    have h1 := (good_mem (a := a-1) hw).mpr (by omega)
    have h2 := (good_mem (a := a) hw).mpr (by omega)
    let i := index w (a-1)
    have hi := index_lt h1
    have hnext : index w a = i + 1 := (adj_consecutive (good_nodup hw) h1 h2).mp ha'.2
    have hilt := index_lt h2
    have e1 : entry w i = a - 1 := entry_index h1
    have e2 : entry w (i + 1) = a := by rw [← hnext, entry_index h2]
    refine ⟨i, ?_, e2⟩
    simp [positions, e1, e2, show i+1 < w.length by omega, show i < w.length from hi,
      show a-1+1=a by omega]

end Mo290487
namespace Mo290487

lemma good_iff_wordOn {n : ℕ} {w : Word} : Good n w ↔ wordOn (Finset.Icc 1 n) w := by
  constructor
  · intro h
    refine ⟨good_nodup h, ?_⟩
    ext a
    simpa using (good_mem (a := a) h)
  · rintro ⟨hn, hs⟩
    apply good_of_nodup_mem hn
    intro a
    rw [← List.mem_toFinset, hs, Finset.mem_Icc]

lemma fixed_iff {n : ℕ} {v : Word} {B : Finset ℕ} (hv : Good n v) :
    B ⊆ fixedMarks n v ↔ Fits (slots n B) v ∧ B ⊆ Finset.range n := by
  rw [slots_fits (good_length hv)]
  constructor
  · intro h
    exact ⟨fun i hi _ => (Finset.mem_filter.mp (h hi)).2,
      fun _ hi => (Finset.mem_filter.mp (h hi)).1⟩
  · rintro ⟨h, hr⟩ i hi
    exact Finset.mem_filter.mpr ⟨hr hi, h i hi (Finset.mem_range.mp (hr hi))⟩

lemma leftMarks_iff {n : ℕ} {w : Word} {A : Finset ℕ} :
    A ⊆ leftMarks n w ↔ markOk A w ∧ A ⊆ Finset.Icc 2 n := by
  classical
  unfold leftMarks
  exact ⟨fun h => ⟨fun _ hx => (Finset.mem_filter.mp (h hx)).2,
      fun _ hx => (Finset.mem_filter.mp (h hx)).1⟩,
    fun ⟨h, hA⟩ _ hx => Finset.mem_filter.mpr ⟨hA hx, h _ hx⟩⟩

lemma fixed_expand {n : ℕ} {B : Finset ℕ} {u : Word}
    (hB : B ⊆ Finset.Icc 1 (n-1)) (hB' : B ⊆ Finset.range n)
    (hu : wordOn (Finset.Icc 1 n \ B) u) :
    ∃! v : Word, Good n v ∧ B ⊆ fixedMarks n v ∧ deleteValues B v = u := by
  let m := slots n B
  let b := m.filterMap id
  have hm : b.Nodup := by
    change ((slots n B).filterMap id).Nodup
    rw [slots_marks]
    exact List.Nodup.filter _ List.nodup_range
  have hms : b.toFinset = B := slots_marks_set n hB'
  have hbsub : B ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hB hx)
    exact Finset.mem_Icc.mpr (by omega)
  have hp : (u ++ b).Perm (List.range' 1 n) := by
    have hd : (u ++ b).Nodup := by
      refine List.nodup_append.mpr ⟨hu.1, hm, ?_⟩
      intro x hx y hy he
      subst y
      have h1 : x ∈ Finset.Icc 1 n \ B := by rw [← hu.2]; simpa
      have h2 : x ∈ B := by rw [← hms]; simpa
      exact (Finset.mem_sdiff.mp h1).2 h2
    apply good_of_nodup_mem hd
    intro x
    simp only [List.mem_append]
    rw [← List.mem_toFinset, hu.2, ← List.mem_toFinset, hms, Finset.mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact Finset.mem_Icc.mp h
      · exact Finset.mem_Icc.mp (hbsub h)
    · intro h
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨Finset.mem_Icc.mpr h, hb⟩
  obtain ⟨v, hv, huniq⟩ := maskUnique m u hu.1 hm (by
    intro x hx
    have h : x ∈ Finset.Icc 1 n \ B := by rw [← hu.2]; simpa
    change x ∉ b.toFinset
    rw [hms]
    exact (Finset.mem_sdiff.mp h).2) (by
      have e : n = u.length + b.length := by simpa using hp.length_eq.symm
      change m.length = u.length + b.length
      rw [← e]
      simp [m, slots])
  have hgood : Good n v := hv.1.trans hp
  refine ⟨v, ⟨hgood, (fixed_iff hgood).mpr ⟨hv.2.1, hB'⟩, ?_⟩, ?_⟩
  · have h := hv.2.2
    change deleteValues b.toFinset v = u at h
    rwa [hms] at h
  · intro v' hv'
    exact huniq _ ⟨hv'.1.trans hp.symm, ((fixed_iff hv'.1).mp hv'.2.1).1, by
      change deleteValues b.toFinset v' = _
      rw [hms]
      exact hv'.2.2⟩

lemma fixed_before {n : ℕ} {B : Finset ℕ} {v : Word} (hv : Good n v)
    (hB : B ⊆ fixedMarks n v) (l r : Word) (a : ℕ) (he : v = l ++ a :: r)
    (ha : a ∈ B) : ∃ b ∈ l, a ≤ b := by
  have ha' := Finset.mem_filter.mp (hB ha)
  have hain := Finset.mem_range.mp ha'.1
  have hal : a < v.length := by rw [good_length hv]; exact hain
  have e : index v a = a := by
    have h := index_entry (good_nodup hv) hal
    rwa [ha'.2] at h
  have hpart : l.length < v.length := by rw [he]; simp
  have eq : entry v l.length = a := by
    rw [he, entry_at (by simp), List.getElem_append_right (by rfl)]
    simp
  have elen := index_entry (good_nodup hv) hpart
  rw [eq, e] at elen
  have hapos := Finset.mem_Icc.mp (fixedMarks_spec hv (hB ha))
  by_contra! h
  have hn : l.Nodup := (List.nodup_append.mp (he ▸ good_nodup hv)).1
  have hsub : l.toFinset ⊆ Finset.Icc 1 (a - 1) := by
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    have hl := h b hb'
    have hval : b ∈ v := by rw [he]; simp [hb']
    have hpos := (good_mem hv).mp hval
    exact Finset.mem_Icc.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn, Nat.card_Icc] at hcard
  omega

lemma fixed_records_delete {n : ℕ} {B : Finset ℕ} {v : Word} (hv : Good n v)
    (hB : B ⊆ fixedMarks n v) :
    recordValues (fun a b => a > b) [] (deleteValues B v) =
      recordValues (fun a b => a > b) [] v := by
  apply records_delete
  · intro a b c
    simp only [decide_eq_false_iff_not]
    omega
  · intro l r a he ha
    obtain ⟨b, hb, hle⟩ := fixed_before hv hB l r a he ha
    exact ⟨b, hb, by simp [not_lt_of_ge hle]⟩

lemma deleteValues_head {A : Finset ℕ} {w : Word} (h : entry w 0 ∉ A) :
    entry (deleteValues A w) 0 = entry w 0 := by
  cases w with
  | nil => rfl
  | cons a as => simp [deleteValues, entry, show a ∉ A from h]

lemma deleteValues_second {A : Finset ℕ} {w : Word}
    (h : entry w 0 ∉ A) (h' : entry w 1 ∉ A) :
    entry (deleteValues A w) 1 = entry w 1 := by
  cases w with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => have ha : a ∉ A := h; simp [deleteValues, entry, ha]
    | cons b bs =>
      have ha : a ∉ A := h
      have hb : b ∉ A := h'
      simp [deleteValues, entry, ha, hb]

lemma map_head {w : Word} {f : ℕ → ℕ} (h : 0 < w.length) :
    entry (w.map f) 0 = f (entry w 0) := by
  cases w <;> simp_all [entry]

lemma map_second {w : Word} {f : ℕ → ℕ} (h : 1 < w.length) :
    entry (w.map f) 1 = f (entry w 1) := by
  rw [entry_at h, entry_at (by simpa using h), List.getElem_map]

lemma left_head_not_mark {n : ℕ} {A : Finset ℕ} {w : Word} (hw : Good n w)
    (hA : A ⊆ leftMarks n w) : entry w 0 ∉ A := by
  intro ha
  obtain ⟨hm, hsub⟩ := leftMarks_iff.mp hA
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub ha)
  have hp : entry w 0 - 1 ∈ w := (good_mem hw).mpr (by omega)
  have hh : 0 < w.length := by rw [good_length hw]; omega
  have htop := entry_mem hh
  have e := (adj_consecutive (good_nodup hw) hp htop).mp (hm _ ha)
  rw [index_entry (good_nodup hw) hh] at e
  omega

lemma fixed_head_not_mark {n : ℕ} {B : Finset ℕ} {v : Word} (hv : Good n v)
    (hB : B ⊆ fixedMarks n v) : entry v 0 ∉ B := by
  intro ha
  obtain ⟨hl, he⟩ := Finset.mem_filter.mp (hB ha)
  have hlt := Finset.mem_range.mp hl
  have h0 : 0 < v.length := by rw [good_length hv]; omega
  have hp := (good_mem hv).mp (entry_mem h0)
  have hlt' : entry v 0 < v.length := by rw [good_length hv]; exact hlt
  have ee := entry_inj (good_nodup hv) hlt' h0 he
  omega

lemma left_second_case {n : ℕ} {A : Finset ℕ} {w : Word} (hw : Good n w)
    (hA : A ⊆ leftMarks n w) (h2 : 1 < n) :
    (entry w 1 ∈ A ↔ entry w 0 + 1 ∈ A) ∧
      (entry w 0 + 1 ∈ A → entry w 1 = entry w 0 + 1) := by
  let a := entry w 0
  let b := entry w 1
  have ha : 0 < w.length := by rw [good_length hw]; omega
  have hb : 1 < w.length := by rw [good_length hw]; omega
  obtain ⟨hm, hsub⟩ := leftMarks_iff.mp hA
  have eq (x : ℕ) (hx : x ∈ A) :
      index w x = index w (x-1) + 1 := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub hx)
    exact (adj_consecutive (good_nodup hw) ((good_mem hw).mpr (by omega))
      ((good_mem hw).mpr (by omega))).mp (hm x hx)
  have hforward : b ∈ A → b = a + 1 := by
    intro ht
    have eb := eq b ht
    have ib : index w b = 1 := index_entry (good_nodup hw) hb
    have e0 : index w (b-1) = 0 := by omega
    have hm' := (good_mem (a := b-1) hw).mpr (by
      obtain ⟨h, h'⟩ := Finset.mem_Icc.mp (hsub ht)
      omega)
    have ee := entry_index hm'
    rw [e0] at ee
    change a = b-1 at ee
    have hp := (good_mem (a := b) hw).mp (entry_mem hb)
    omega
  have hback : a + 1 ∈ A → b = a + 1 := by
    intro ht
    have eb := eq (a+1) ht
    rw [Nat.add_sub_cancel, show index w a = 0 from index_entry (good_nodup hw) ha] at eb
    have hm' := (good_mem (a := a+1) hw).mpr (Finset.mem_Icc.mp (hsub ht) |> fun h => by omega)
    have ee := entry_index hm'
    rw [show index w (a+1) = 1 by omega] at ee
    exact ee
  change (b ∈ A ↔ a+1 ∈ A) ∧ _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hback⟩
  · rwa [← hforward h]
  · rwa [hback h]

lemma fixed_second_case {n : ℕ} {B : Finset ℕ} {v : Word} (hv : Good n v)
    (hB : B ⊆ fixedMarks n v) (h2 : 1 < n) :
    (entry v 1 ∈ B ↔ 1 ∈ B) ∧ (1 ∈ B → entry v 1 = 1) := by
  have hfix : ∀ i ∈ B, i < v.length ∧ entry v i = i := by
    intro i hi
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp (hB hi)
    exact ⟨by rw [good_length hv]; exact Finset.mem_range.mp hm, he⟩
  refine ⟨⟨?_, fun h => (hfix 1 h).2.symm ▸ h⟩, fun h => (hfix 1 h).2⟩
  intro h
  obtain ⟨hl, he⟩ := hfix (entry v 1) h
  have eq := entry_inj (good_nodup hv) hl (by rw [good_length hv]; omega) he
  exact eq ▸ h

end Mo290487
namespace Mo290487

abbrev LeftMarked (n k : ℕ) :=
  {p : Word × Finset ℕ // Good n p.1 ∧ p.2 ⊆ leftMarks n p.1 ∧ p.2.card = k}

abbrev RightMarked (n k : ℕ) :=
  {p : Word × Finset ℕ // Good n p.1 ∧ p.2 ⊆ fixedMarks n p.1 ∧ p.2.card = k}

/- A pair is matched when the marked sets and the retained words are related by relabeling. -/

def Matched {n k : ℕ} (l : LeftMarked n k) (r : RightMarked n k) : Prop :=
  let t := entry r.1.1 0
  l.1.2 = r.1.2.image (flip n t) ∧
    deleteValues l.1.2 l.1.1 = (deleteValues r.1.2 r.1.1).map (flip n t)

lemma valid_left_marks {n t : ℕ} {B : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hB : B ⊆ Finset.Icc 1 (n-1)) : B.image (flip n t) ⊆ Finset.Icc 2 n := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have h := Finset.mem_Icc.mp (hB hx)
  apply Finset.mem_Icc.mpr
  unfold flip
  split <;> omega

lemma valid_fixed_marks {n t : ℕ} {A : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hA : A ⊆ Finset.Icc 2 n) : A.image (unflip n t) ⊆ Finset.Icc 1 (n-1) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_Icc.mp (hA hy)
  apply Finset.mem_Icc.mpr
  unfold unflip
  split <;> omega

lemma image_flip_unflip {n t : ℕ} {A : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hA : A ⊆ Finset.Icc 1 n) : (A.image (unflip n t)).image (flip n t) = A := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun y hy => flip_unflip ht (Finset.mem_Icc.mp (hA hy))) |>.trans
    Finset.image_id

lemma image_unflip_flip {n t : ℕ} {B : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hB : B ⊆ Finset.Icc 1 n) : (B.image (flip n t)).image (unflip n t) = B := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun x hx => unflip_flip ht (Finset.mem_Icc.mp (hB hx))) |>.trans
    Finset.image_id

lemma unflip_wordOn {n t : ℕ} {A : Finset ℕ} {w : Word}
    (ht : 1 ≤ t ∧ t ≤ n) (hA : A ⊆ Finset.Icc 1 n)
    (hw : wordOn (Finset.Icc 1 n \ A) w) :
    wordOn (Finset.Icc 1 n \ A.image (unflip n t)) (w.map (unflip n t)) := by
  have h := wordOn_map hw (f := unflip n t) (fun x hx y hy e =>
    unflip_injOn ht (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) e)
  convert h using 1
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, ha⟩
    refine ⟨flip n t x, ⟨flip_mem ht hx, ?_⟩, unflip_flip ht hx⟩
    intro h
    exact ha ⟨_, h, unflip_flip ht hx⟩
  · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
    refine ⟨unflip_mem (t := t) hy, ?_⟩
    rintro ⟨z, hz, he⟩
    have e := unflip_injOn ht (hA hz) (Finset.mem_Icc.mpr hy) he
    exact hya (e ▸ hz)

lemma flip_unflip_word {n t : ℕ} {w : Word} (ht : 1 ≤ t ∧ t ≤ n)
    (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    (w.map (unflip n t)).map (flip n t) = w := by
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left fun x hx => flip_unflip ht (h x hx)
    _ = w := List.map_id w

lemma unflip_flip_word {n t : ℕ} {w : Word} (ht : 1 ≤ t ∧ t ≤ n)
    (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    (w.map (flip n t)).map (unflip n t) = w := by
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left fun x hx => unflip_flip ht (h x hx)
    _ = w := List.map_id w

lemma deleteValues_mem_word {n : ℕ} {w : Word} (hw : Good n w) (A : Finset ℕ)
    (x : ℕ) (hx : x ∈ deleteValues A w) : 1 ≤ x ∧ x ≤ n :=
  (good_mem hw).mp (List.mem_filter.mp hx).1

lemma deleteValues_nonempty {w : Word} {A : Finset ℕ} (h : 0 < w.length)
    (ha : entry w 0 ∉ A) : 0 < (deleteValues A w).length := by
  cases w with
  | nil => simp at h
  | cons x xs => have hh : x ∉ A := ha; simp [deleteValues, hh]

lemma matched_head {n k : ℕ} (hn : 0 < n) {l : LeftMarked n k} {r : RightMarked n k}
    (h : Matched l r) : entry l.1.1 0 = n + 1 - entry r.1.1 0 := by
  have hL := left_head_not_mark l.2.1 l.2.2.1
  have hR := fixed_head_not_mark r.2.1 r.2.2.1
  have hlt : 0 < r.1.1.length := by rw [good_length r.2.1]; exact hn
  have h' := congrArg (fun w => entry w 0) h.2
  rw [deleteValues_head hL, map_head (deleteValues_nonempty hlt hR),
    deleteValues_head hR] at h'
  simpa [flip] using h'

lemma matching_left {n k : ℕ} (hn : 0 < n) (r : RightMarked n k) :
    ∃! l : LeftMarked n k, Matched l r := by
  let v := r.1.1
  let B := r.1.2
  let t := entry v 0
  let A := B.image (flip n t)
  let u := (deleteValues B v).map (flip n t)
  have hv := r.2.1
  have ht : 1 ≤ t ∧ t ≤ n := by
    apply (good_mem hv).mp
    exact entry_mem (by rw [good_length hv]; exact hn)
  have hB := r.2.2.1.trans (fixedMarks_spec hv)
  have hB' : B ⊆ Finset.Icc 1 n := fun x hx => by
    have e := Finset.mem_Icc.mp (hB hx)
    exact Finset.mem_Icc.mpr (by omega)
  have hA := valid_left_marks ht hB
  have hu : wordOn (Finset.Icc 1 n \ A) u :=
    flip_wordOn ht hB' (wordOn_omit (good_iff_wordOn.mp hv) B)
  have hA' : ∀ x ∈ A, x ∈ Finset.Icc 1 n ∧ x - 1 ∈ Finset.Icc 1 n ∧ 1 < x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (hA hx)
    exact ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega), by omega⟩
  obtain ⟨w, hw, huniq⟩ := unique_expansion A (Finset.Icc 1 n) u hA' hu
  let hl : LeftMarked n k := ⟨(w,A), good_iff_wordOn.mpr hw.1,
    leftMarks_iff.mpr ⟨hw.2.1, hA⟩, (Finset.card_image_of_injOn
      (fun x hx y hy e => flip_injOn ht (hB' hx) (hB' hy) e)).trans r.2.2.2⟩
  refine ⟨hl, ⟨rfl, hw.2.2⟩, ?_⟩
  intro l hl'
  have he : l.1.2 = A := hl'.1
  have hw' : l.1.1 = w := huniq l.1.1 ⟨good_iff_wordOn.mp l.2.1,
    by rw [← he]; exact (leftMarks_iff.mp l.2.2.1).1,
    by rw [← he]; exact hl'.2⟩
  exact Subtype.ext (Prod.ext hw' he)

lemma matching_right {n k : ℕ} (hn : 0 < n) (l : LeftMarked n k) :
    ∃! r : RightMarked n k, Matched l r := by
  let w := l.1.1
  let A := l.1.2
  let a := entry w 0
  let t := n + 1 - a
  let B := A.image (unflip n t)
  let u := (deleteValues A w).map (unflip n t)
  have hw := l.2.1
  have hwl : 0 < w.length := by rw [good_length hw]; exact hn
  have ha : 1 ≤ a ∧ a ≤ n := (good_mem hw).mp (entry_mem hwl)
  have ht : 1 ≤ t ∧ t ≤ n := by dsimp [t]; omega
  have ht' : n + 1 - t = a := by dsimp [t]; omega
  have hA := (leftMarks_iff.mp l.2.2.1).2
  have hA' : A ⊆ Finset.Icc 1 n := fun x hx => by
    have e := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr (by omega)
  have hB : B ⊆ Finset.Icc 1 (n - 1) := valid_fixed_marks ht hA
  have hBr : B ⊆ Finset.range n := fun x hx => by
    have e := Finset.mem_Icc.mp (hB hx)
    exact Finset.mem_range.mpr (by omega)
  have hu : wordOn (Finset.Icc 1 n \ B) u :=
    unflip_wordOn ht hA' (wordOn_omit (good_iff_wordOn.mp hw) A)
  obtain ⟨v, hv, huniq⟩ := fixed_expand hB hBr hu
  let hr : RightMarked n k := ⟨(v,B), hv.1, hv.2.1, (Finset.card_image_of_injOn
    (fun x hx y hy e => unflip_injOn ht (hA' hx) (hA' hy) e)).trans l.2.2.2⟩
  have hhead : entry v 0 = t := by
    have e := congrArg (fun w => entry w 0) hv.2.2
    have hL := left_head_not_mark hw l.2.2.1
    have hl : 0 < (deleteValues A w).length := deleteValues_nonempty hwl hL
    change entry (deleteValues B v) 0 = entry ((deleteValues A w).map (unflip n t)) 0 at e
    rw [deleteValues_head (fixed_head_not_mark hv.1 hv.2.1), map_head hl,
      deleteValues_head hL] at e
    change _ = unflip n t a at e
    rw [e]
    simp [unflip, ht']
    omega
  refine ⟨hr, ?_, ?_⟩
  · change A = B.image (flip n (entry v 0)) ∧
      deleteValues A w = (deleteValues B v).map (flip n (entry v 0))
    rw [hhead, hv.2.2]
    exact ⟨(image_flip_unflip ht hA').symm,
      (flip_unflip_word ht (deleteValues_mem_word hw A)).symm⟩
  · intro r hm
    have eh := matched_head hn hm
    have e : entry r.1.1 0 = t := by
      have hh := (good_mem r.2.1).mp
        (entry_mem (w := r.1.1) (by rw [good_length r.2.1]; exact hn))
      change a = n + 1 - entry r.1.1 0 at eh
      dsimp [t]
      omega
    have hR := r.2.2.1.trans (fixedMarks_spec r.2.1)
    have hR' : r.1.2 ⊆ Finset.Icc 1 n := fun x hx => by
      have e := Finset.mem_Icc.mp (hR hx)
      exact Finset.mem_Icc.mpr (by omega)
    have hmb := hm.1
    change A = r.1.2.image (flip n (entry r.1.1 0)) at hmb
    rw [e] at hmb
    have hBe : r.1.2 = B := by
      change r.1.2 = A.image (unflip n t)
      rw [hmb, image_unflip_flip ht hR']
    have hmw := hm.2
    change deleteValues A w = (deleteValues r.1.2 r.1.1).map (flip n (entry r.1.1 0)) at hmw
    rw [e] at hmw
    have hdel : deleteValues r.1.2 r.1.1 = u := by
      change _ = (deleteValues A w).map (unflip n t)
      rw [hmw, unflip_flip_word ht (deleteValues_mem_word r.2.1 r.1.2)]
    have heq := huniq r.1.1 ⟨r.2.1, by rw [← hBe]; exact r.2.2.1,
      by rw [← hBe]; exact hdel⟩
    exact Subtype.ext (Prod.ext heq hBe)

noncomputable def markedEquiv {n k : ℕ} (hn : 0 < n) : LeftMarked n k ≃ RightMarked n k where
  toFun l := Classical.choose (matching_right hn l)
  invFun r := Classical.choose (matching_left hn r)
  left_inv l := ((Classical.choose_spec (matching_left hn _)).2 l
    (Classical.choose_spec (matching_right hn l)).1).symm
  right_inv r := ((Classical.choose_spec (matching_right hn _)).2 r
    (Classical.choose_spec (matching_left hn r)).1).symm

lemma markedEquiv_match {n k : ℕ} (hn : 0 < n) (l : LeftMarked n k) :
    Matched l (markedEquiv hn l) :=
  (Classical.choose_spec (matching_right hn l)).1

end Mo290487
namespace Mo290487

lemma two_kept_length {v : Word} {B : Finset ℕ} (h : 1 < v.length)
    (h0 : entry v 0 ∉ B) (h1 : entry v 1 ∉ B) : 1 < (deleteValues B v).length := by
  cases v with
  | nil => simp at h
  | cons a v =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have ha : a ∉ B := h0
      have hb : b ∉ B := h1
      simp [deleteValues, ha, hb]

lemma mark_one_iff {n t : ℕ} {B : Finset ℕ} (ht : 1 ≤ t ∧ t ≤ n)
    (hB : B ⊆ Finset.Icc 1 (n - 1)) (htB : t ∉ B) :
    n + 1 - t + 1 ∈ B.image (flip n t) ↔ 1 ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    have hx' := Finset.mem_Icc.mp (hB hx)
    unfold flip at he
    split at he
    · have eq : x = 1 := by omega
      exact eq ▸ hx
    · omega
  · intro hx
    have h : 1 < t := by
      by_contra! h
      have e : t = 1 := by omega
      exact htB (e.symm ▸ hx)
    exact ⟨1, hx, by simp [flip, h]⟩

lemma matched_stats {n k : ℕ} (hn : 0 < n) {l : LeftMarked n k} {r : RightMarked n k}
    (h : Matched l r) : firstStats l.1.1 = invStats n r.1.1 := by
  let w := l.1.1
  let v := r.1.1
  let A := l.1.2
  let B := r.1.2
  let a := entry w 0
  let t := entry v 0
  let u := deleteValues B v
  have hw : Good n w := l.2.1
  have hv : Good n v := r.2.1
  have hA := l.2.2.1
  have hB := r.2.2.1
  have h0 : 0 < v.length := by rw [good_length hv]; exact hn
  have ht : 1 ≤ t ∧ t ≤ n := (good_mem hv).mp (entry_mem h0)
  have ha : a = n + 1 - t := matched_head hn h
  have hLa := left_head_not_mark hw hA
  have hRt := fixed_head_not_mark hv hB
  have hmarks : A = B.image (flip n t) := h.1
  have hwords : deleteValues A w = u.map (flip n t) := h.2
  have hr : (leftStats w).2.2.2 = (recordValues (fun a b => a > b) [] v).length := by
    rw [left_records_delete (good_nodup hw) (leftMarks_iff.mp hA).1, hwords,
      ← fixed_records_delete hv hB]
    change _ = (recordValues (fun a b => a > b) [] u).length
    have hup : 0 < u.length := deleteValues_nonempty h0 hRt
    have hue : entry u 0 = t := deleteValues_head hRt
    have hum := deleteValues_mem_word hv B
    cases eu : u with
    | nil => simp [eu] at hup
    | cons x xs =>
      have ex : x = t := by simpa [eu, entry_cons_zero] using hue
      subst x
      rw [flip_records ht (fun y hy => hum y (by change y ∈ u; rw [eu]; simp [hy])), List.length_map]
  have hq : anchoredTwo w = t - entry v 1 - 1 := by
    rw [anchoredTwo_formula hw]
    by_cases h2 : 1 < n
    · have hvm := fixed_second_case hv hB h2
      have hwm := left_second_case hw hA h2
      have htest : a + 1 ∈ A ↔ 1 ∈ B := by
        rw [ha, hmarks]
        exact mark_one_iff ht (hB.trans (fixedMarks_spec hv)) hRt
      by_cases hb : 1 ∈ B
      · have eb := hvm.2 hb
        have ew := hwm.2 (htest.mpr hb)
        change entry w 1 = a + 1 at ew
        rw [eb, ew, if_pos (by omega : entry w 0 < a + 1)]
        omega
      · have hb' : entry v 1 ∉ B := fun h' => hb (hvm.1.mp h')
        have hw' : entry w 1 ∉ A := fun h' => hb (htest.mp (hwm.1.mp h'))
        have hul : 1 < u.length :=
          two_kept_length (by rw [good_length hv]; exact h2) hRt hb'
        have ev := congrArg (fun w => entry w 1) hwords
        rw [deleteValues_second hLa hw', map_second hul,
          show entry u 1 = entry v 1 from deleteValues_second hRt hb'] at ev
        rw [ev]
        have hs : 1 ≤ entry v 1 ∧ entry v 1 ≤ n :=
          (good_mem hv).mp (entry_mem (by rw [good_length hv]; exact h2))
        have hne : entry v 1 ≠ t := fun e => by
          have := entry_inj (good_nodup hv) (by rw [good_length hv]; exact h2) h0 e
          omega
        change (if a < flip n t (entry v 1) then n - flip n t (entry v 1) else 0) = _
        unfold flip
        split <;> (split <;> omega)
    · have hnt : t = 1 := by omega
      have han : entry w 0 = 1 := by
        change a = 1
        omega
      have hwl : w.length ≤ 1 := by rw [good_length hw]; omega
      have hz : entry w 1 = 0 := by
        rw [entry, getElem?_neg w 1 (by omega : ¬ 1 < w.length)]
        rfl
      simp [hnt, han, hz]
  change (anchoredTwo w, a, (leftStats w).2.2.2) =
    (t - entry v 1 - 1, n+1-t, (recordValues (fun a b => a > b) [] v).length)
  rw [hq, ha, hr]

end Mo290487
namespace Mo290487

open scoped BigOperators

abbrev Triple := ℕ × ℕ × ℕ

noncomputable def chooseSet {β : Type} [Fintype β] (s : β → Triple) (m : β → Finset ℕ)
    (z : Triple) (k : ℕ) : Finset (Sigma fun _ : β => Finset ℕ) :=
  (Finset.univ.filter fun p => s p = z).sigma (fun p => (m p).powersetCard k)

lemma chooseSet_card {β : Type} [Fintype β] (s : β → Triple) (m : β → Finset ℕ)
    (z : Triple) (k : ℕ) :
    (chooseSet s m z k).card = ∑ p ∈ Finset.univ.filter (fun p => s p = z), (m p).card.choose k := by
  classical
  simp [chooseSet, Finset.card_sigma, Finset.card_powersetCard]

noncomputable def choiceEquiv {β : Type} [Fintype β] {n k : ℕ}
    (e : β ≃ {w : Word // Good n w}) (s : Word → Triple) (m : Word → Finset ℕ) (z : Triple) :
    (chooseSet (fun p => s (e p).1) (fun p => m (e p).1) z k) ≃
      {p : {d : Word × Finset ℕ // Good n d.1 ∧ d.2 ⊆ m d.1 ∧ d.2.card = k} //
        s p.1.1 = z} := by
  classical
  let xSet := chooseSet (fun p => s (e p).1) (fun p => m (e p).1) z k
  have spec (p : β) (A : Finset ℕ) : (⟨p, A⟩ : Sigma fun _ : β => Finset ℕ) ∈ xSet ↔
      s (e p).1 = z ∧ A ⊆ m (e p).1 ∧ A.card = k := by
    simp [xSet, chooseSet, Finset.mem_sigma, Finset.mem_powersetCard]
  refine Equiv.ofBijective (fun p : xSet => ?_) ⟨?_, ?_⟩
  · have h := (spec p.1.1 p.1.2).mp p.2
    exact ⟨⟨((e p.1.1).1, p.1.2), (e p.1.1).2, h.2⟩, h.1⟩
  · rintro ⟨⟨p,A⟩, hA⟩ ⟨⟨q,B⟩, hB⟩ h
    apply Subtype.ext
    have hw := congrArg (fun d => d.1.1.1) h
    have hab := congrArg (fun d => d.1.1.2) h
    have e' : p = q := e.injective (Subtype.ext hw)
    subst q
    have hab' : A = B := hab
    subst B
    rfl
  · rintro ⟨⟨⟨w,A⟩, hw, ha⟩, he⟩
    let p := e.symm ⟨w,hw⟩
    have hpp : (e p).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)
    refine ⟨⟨⟨p,A⟩, (spec p A).mpr ?_⟩, ?_⟩
    · rw [hpp]
      exact ⟨he, ha⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext hpp rfl))

noncomputable def inverseWordEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {w : Word // Good n w} :=
  (Equiv.mk (fun (p : Equiv.Perm (Fin n)) => p.symm) (fun p => p.symm)
    (fun _ => rfl) (fun _ => rfl)).trans (wordEquiv n)

lemma same_choices {n : ℕ} (hn : 0 < n) (z : Triple) (k : ℕ) :
    (chooseSet (fun p : Equiv.Perm (Fin n) => firstStats (wordOf p))
      (fun p => leftMarks n (wordOf p)) z k).card =
    (chooseSet (fun p : Equiv.Perm (Fin n) => invStats n (wordOf p.symm))
      (fun p => fixedMarks n (wordOf p.symm)) z k).card := by
  classical
  let eL := choiceEquiv (k := k) (wordEquiv n) firstStats (leftMarks n) z
  let eR := choiceEquiv (k := k) (inverseWordEquiv n) (invStats n) (fixedMarks n) z
  let e := Equiv.subtypeEquiv (markedEquiv (k := k) hn)
    (p := fun l : LeftMarked n k => firstStats l.1.1 = z)
    (q := fun r : RightMarked n k => invStats n r.1.1 = z)
    (fun l => by rw [matched_stats hn (markedEquiv_match hn l)])
  have h := Fintype.card_congr (eL.trans (e.trans eR.symm))
  have hl (p : Equiv.Perm (Fin n)) : ((wordEquiv n) p).1 = wordOf p := rfl
  have hr (p : Equiv.Perm (Fin n)) : ((inverseWordEquiv n) p).1 = wordOf p.symm := rfl
  simpa only [Fintype.card_coe, hl, hr] using h

/- Subsets of size k give the coefficients after substituting 1 + X for X. -/

lemma card_of_binomial_transform {β : Type} [Fintype β]
    (s s' : β → Triple) (m m' : β → Finset ℕ) (z : Triple)
    (h : ∀ k, (chooseSet s m z k).card = (chooseSet s' m' z k).card) (k : ℕ) :
    (Finset.univ.filter fun p => s p = z ∧ (m p).card = k).card =
      (Finset.univ.filter fun p => s' p = z ∧ (m' p).card = k).card := by
  classical
  let S := Finset.univ.filter (fun p => s p = z)
  let T := Finset.univ.filter (fun p => s' p = z)
  have eq (j : ℕ) :
      ∑ p ∈ S, (m p).card.choose j = ∑ p ∈ T, (m' p).card.choose j := by
    simpa only [S, T, chooseSet_card] using h j
  let X : Polynomial ℤ := Polynomial.X
  have hshift : (∑ p ∈ S, (1 + X) ^ (m p).card) =
      ∑ p ∈ T, (1 + X) ^ (m' p).card := by
    ext j
    simp only [X, Polynomial.finsetSum_coeff, Polynomial.coeff_one_add_X_pow]
    exact_mod_cast eq j
  have e := congrArg (fun P : Polynomial ℤ => P.comp (X - 1)) hshift
  have hu : (∑ p ∈ S, X ^ (m p).card) = ∑ p ∈ T, X ^ (m' p).card := by
    have hcancel : 1 + (X - 1) = X := by ring
    simpa only [Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, show X.comp (X-1) = X-1 from Polynomial.X_comp, hcancel] using e
  have hk := congrArg (fun P : Polynomial ℤ => P.coeff k) hu
  simp only [X, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hk
  have hs : (∑ p ∈ S, if (m p).card = k then (1 : ℤ) else 0) =
      ∑ p ∈ T, if (m' p).card = k then (1 : ℤ) else 0 := by
    simpa [eq_comm] using hk
  have hs' : (∑ p ∈ S, if (m p).card = k then (1 : ℕ) else 0) =
      ∑ p ∈ T, if (m' p).card = k then (1 : ℕ) else 0 := by exact_mod_cast hs
  simpa [Finset.sum_boole, Finset.filter_filter, S, T] using hs'

lemma count_distribution {α : Type} [DecidableEq α] (n : ℕ) (f : Word → α) (a : α) :
    (distribution n f).count a =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p => f (wordOf p) = a).card := by
  classical
  change ((Finset.univ : Finset (Equiv.Perm (Fin n))).val.map (fun p => f (wordOf p))).count a = _
  rw [Multiset.count_map]
  change ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p => a = f (wordOf p)).card = _
  congr 1
  ext p
  simp [eq_comm]

lemma four_distributions {n : ℕ} (hn : 0 < n) : distribution n leftStats = distribution n rightStats := by
  classical
  apply Multiset.ext.mpr
  intro q
  let z : Triple := (q.1, q.2.1, q.2.2.2)
  let k := q.2.2.1
  rw [count_distribution, count_distribution]
  have main_eq := card_of_binomial_transform
    (fun p : Equiv.Perm (Fin n) => firstStats (wordOf p))
    (fun p => invStats n (wordOf p.symm))
    (fun p => leftMarks n (wordOf p)) (fun p => fixedMarks n (wordOf p.symm))
    z (same_choices hn z) k
  convert main_eq using 2
  · ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← left_marks_count (good_wordOf p)]
    simp only [firstStats, z, k, Prod.mk.injEq]
    rcases leftStats (wordOf p) with ⟨a,b,c,d⟩
    rcases q with ⟨a',b',c',d'⟩
    simp
    tauto
  · ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← right_mark_inverse p,
      ← right_base_inverse p hn, z, k, Prod.mk.injEq]
    rcases rightStats (wordOf p) with ⟨a,b,c,d⟩
    rcases q with ⟨a',b',c',d'⟩
    simp
    tauto

end Mo290487

theorem OMA.solution : type_of% @OMA.S_mo_290487.main := by
  constructor
  · intro n
    by_cases h : 0 < n
    · have e := congrArg (Multiset.map (fun p : ℕ × ℕ × ℕ × ℕ => p.1))
        (Mo290487.four_distributions h)
      simpa only [distribution, Multiset.map_map, Function.comp_def, leftStats, rightStats] using e
    · have hn : n = 0 := by omega
      subst n
      simp [distribution, anchoredTwo, anchoredOne, invKreweras, simionSchmidt, positions]
  · exact fun _ h => Mo290487.four_distributions h

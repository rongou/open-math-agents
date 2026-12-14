-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2
import Mathlib

/-!
# The two no-free-slot residuals of `opg-wide-partition-conjecture.R2.H2`

`H2` asks for a Latin tableau on a wide partition with exactly one repeated part `a`,
occurring twice, and at least one part below `a`.  This file proves the two exhaustive
complementary branches:

* if `a` is a largest part, `h2a_latin` applies (the max-block/distinct-tail construction);
* otherwise the parts above `a` form a strictly decreasing list `hi`, those below a
  strictly decreasing list `lo`, and the shape is `hi ++ a :: a :: lo`.  If some value
  `1 ≤ v < a` avoids all parts and `v+a` avoids all parts, `latin_of_doubled_with_free_slot`
  gives a tableau.

What remains is exactly the **no free slot** regime.  We split it into two genuine
families according to whether the smallest possible part `1` occurs.  Both families
are non-vacuous; e.g. `(5,3,3,1)` (with `a=3`) is in H1 and `(7,5,4,4,2)` (with `a=4`)
is in H2.  They are complements *inside the residual after the two proved families*:
H1 and H2 both include existence of a part above `a`, no free slot, and all the H2
hypotheses; the free-slot and H2a instances are already discharged in `main`.

Main kernel-checked ingredients (reused with credit from earlier campaign work):
* `latin_of_max_block_with_slots`, `exists_slots` and the H2a glue come from the
  max-block/slot development;
* `latin_of_doubled_with_free_slot` is the anti-diagonal free-slot construction;
* the decomposition into `hi ++ a :: a :: lo` is `decompose_unique_double`.

No `sorry`, `axiom` or `native_decide` occurs in this file.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1

open OMA.S_opg_wide_partition_conjecture



/-! ### Lemma 2: sorting an already sorted list -/

/-- Sorting a weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-! ### Auxiliary: the maximum of a nonempty multiset is one of its elements -/

theorem sup_mem_of_ne_zero {m : Multiset ℕ} (hm : m ≠ 0) : m.sup ∈ m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · have hmem : s.sup ∈ s := ih hs
      rcases le_total a s.sup with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact Multiset.mem_cons_of_mem hmem
      · rw [sup_eq_left.mpr hle]
        exact Multiset.mem_cons_self a s

/-! ### Lemma 1: `|m| ≤ max m` for a wide multiset of positive integers -/

/-- The first entry of the conjugate list of a multiset of positive integers is its cardinality. -/
theorem conjugate_take_one_sum {m : Multiset ℕ} (hpos : ∀ p ∈ m, 0 < p) :
    ((conjugate m).take 1).sum = m.card := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp [conjugate]
  · have hsup : 0 < m.sup := hpos m.sup (sup_mem_of_ne_zero hm)
    obtain ⟨n, hn⟩ : ∃ n, m.sup = n + 1 := ⟨m.sup - 1, by omega⟩
    have h0 : (List.range (n + 1)).take 1 = [0] := by simp
    have hc : (conjugate m).take 1 = [m.countP (fun p => 0 < p)] := by
      simp only [conjugate, hn]
      rw [← List.map_take, h0]
      simp
    rw [hc, List.sum_singleton]
    exact Multiset.countP_eq_card.mpr hpos

/-- The first entry of the descending sort of a multiset is its maximum. -/
theorem sortedParts_take_one_sum {m : Multiset ℕ} (hm : m ≠ 0) :
    ((sortedParts m).take 1).sum = m.sup := by
  have hmem : m.sup ∈ m := sup_mem_of_ne_zero hm
  have hle : ∀ b ∈ m.erase m.sup, b ≤ m.sup := fun b hb =>
    Multiset.le_sup (Multiset.mem_of_mem_erase hb)
  have hcons : m = m.sup ::ₘ m.erase m.sup := (Multiset.cons_erase hmem).symm
  have hs : sortedParts m = m.sup :: sortedParts (m.erase m.sup) := by
    simp only [sortedParts]
    have hstep : (m.sup ::ₘ m.erase m.sup).sort (· ≥ ·) =
        m.sup :: (m.erase m.sup).sort (· ≥ ·) :=
      Multiset.sort_cons (a := m.sup) (s := m.erase m.sup) (r := (· ≥ ·))
        (fun b hb => hle b hb)
    conv_lhs => rw [hcons]
    exact hstep
  rw [hs]
  simp


/-! ### Lemma 1: `card m <= m.sup` for a wide multiset of positive integers -/

/-- For a wide multiset of positive integers the number of parts is at most the largest part
(submultiset `mu = m` in the dominance definition, at prefix length `k = 1`). -/
theorem card_le_sup_of_isWide (m : Multiset ℕ) (hpos : ∀ p ∈ m, 0 < p) (hw : IsWide m) :
    m.card ≤ m.sup := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp
  · have hd := hw m (le_refl m) 1
    have h1 : ((conjugate m).take 1).sum = m.card := conjugate_take_one_sum (m := m) hpos
    have h2 : ((sortedParts m).take 1).sum = m.sup := sortedParts_take_one_sum (m := m) hm
    rw [h1, h2] at hd
    exact hd


/-! ### THE FLAGSHIP: `k` copies of the maximum `L` plus a strictly decreasing distinct tail -/

/-- The list `replicate k L ++ ds` is weakly decreasing when `L` exceeds every `d ∈ ds`. -/
theorem pairwise_concat {L k : ℕ} {ds : List ℕ} (hds : ds.Pairwise (· > ·))
    (hlt : ∀ d ∈ ds, d < L) :
    (List.replicate k L ++ ds).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨?_, List.Pairwise.imp (fun h => le_of_lt h) hds, ?_⟩
  · rw [List.pairwise_replicate]; exact Or.inr (le_refl L)
  · intro a ha b hb
    rw [List.mem_replicate] at ha
    obtain ⟨_, rfl⟩ := ha
    exact le_of_lt (hlt b hb)

/-- `rowLen` of the shape `k` copies of `L` followed by `ds`, as a `getD`. -/
theorem rowLen_concat {L k : ℕ} {ds : List ℕ} (hds : ds.Pairwise (· > ·))
    (hlt : ∀ d ∈ ds, d < L) (i : ℕ) :
    rowLen ((↑(List.replicate k L ++ ds) : Multiset ℕ)) i = (List.replicate k L ++ ds).getD i 0 := by
  unfold rowLen
  rw [sortedParts_coe_eq (pairwise_concat hds hlt)]

theorem latin_of_max_block_with_slots (L k : ℕ) (ds vs : List ℕ)
    (hk : 1 ≤ k) (hvslen : vs.length = k - 1) (hvsnd : vs.Nodup)
    (hvs1 : ∀ v ∈ vs, 1 ≤ v) (hvsL : ∀ v ∈ vs, v < L)
    (hvsds : ∀ v ∈ vs, v ∉ ds)
    (hpos : ∀ d ∈ ds, 1 ≤ d) (hds : ds.Pairwise (· > ·)) (hlt : ∀ d ∈ ds, d < L) :
    IsLatin ((↑(List.replicate k L ++ ds) : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := (↑(List.replicate k L ++ ds) : Multiset ℕ) with hm
  -- row lengths
  have hlenk : ∀ i, i < k → rowLen m i = L := by
    intro i hi
    have h1 : rowLen m i = (List.replicate k L ++ ds).getD i 0 := rowLen_concat hds hlt i
    rw [h1, List.getD_append _ _ 0 i (by simpa using hi), List.getD_replicate (x := L) (y := 0) hi]
  have hleng : ∀ i, k ≤ i → rowLen m i = ds.getD (i - k) 0 := by
    intro i hi
    have h1 : rowLen m i = (List.replicate k L ++ ds).getD i 0 := rowLen_concat hds hlt i
    rw [h1, List.getD_append_right _ _ 0 i (by simpa using hi), List.length_replicate]
  -- a positive tail length is a tail entry
  have hmemds : ∀ i j, k ≤ i → j < rowLen m i → ds.getD (i - k) 0 ∈ ds := by
    intro i j hki hj
    rw [hleng i hki] at hj
    have hd0 : 0 < ds.getD (i - k) 0 := by omega
    have hidx : i - k < ds.length := by
      by_contra hcon
      rw [List.getD_eq_default (d := 0), Nat.lt_iff_add_one_le] at hd0
      · omega
      · omega
    rw [List.getD_eq_getElem (l := ds) (d := 0) (n := i - k) hidx]
    exact List.getElem_mem hidx
  -- slot facts
  have hslot : ∀ i, 1 ≤ i → i < k →
      1 ≤ vs.getD (i - 1) 0 ∧ vs.getD (i - 1) 0 < L ∧ vs.getD (i - 1) 0 ∉ ds := by
    intro i h1i hik
    have hidx : i - 1 < vs.length := by omega
    have hmemv : vs.getD (i - 1) 0 ∈ vs := by
      rw [List.getD_eq_getElem (l := vs) (d := 0) (n := i - 1) hidx]
      exact List.getElem_mem hidx
    exact ⟨hvs1 _ hmemv, hvsL _ hmemv, hvsds _ hmemv⟩
  have hslot_nd : ∀ i i', 1 ≤ i → i < k → 1 ≤ i' → i' < k → i ≠ i' →
      vs.getD (i - 1) 0 ≠ vs.getD (i' - 1) 0 := by
    intro i i' h1i hik h1i' hi'k hne heq
    have hidx : i - 1 < vs.length := by omega
    have hidx' : i' - 1 < vs.length := by omega
    rw [List.getD_eq_getElem (l := vs) (d := 0) (n := i - 1) hidx, List.getD_eq_getElem (l := vs) (d := 0) (n := i' - 1) hidx'] at heq
    have hii : i - 1 = i' - 1 := (List.Nodup.getElem_inj_iff hvsnd).mp heq
    omega
  -- the filling
  let T : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 then L - j
    else if i < k then (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0 - j
                        else vs.getD (i - 1) 0 + L - j)
    else ds.getD (i - k) 0 - j
  have hT0 : ∀ j, T 0 j = L - j := by intro j; simp [T]
  have hTk : ∀ i, 1 ≤ i → i < k → ∀ j,
      (T i j = (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0 - j
                else vs.getD (i - 1) 0 + L - j)) := by
    intro i h1i hik j
    simp only [T]
    rw [if_neg (by omega), if_pos hik]
  have hTg : ∀ i, k ≤ i → ∀ j, T i j = ds.getD (i - k) 0 - j := by
    intro i hki j
    simp only [T]
    rw [if_neg (by omega), if_neg (by omega)]
  -- the "diagonal sum" of a cell
  have hsum0 : ∀ j, j < rowLen m 0 → j + T 0 j = L := by
    intro j hj
    have h : rowLen m 0 = L := hlenk 0 (by omega)
    rw [h] at hj
    rw [hT0 j]
    omega
  have hsumk : ∀ i, 1 ≤ i → i < k → ∀ j, j < rowLen m i →
      j + T i j = (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0
                   else vs.getD (i - 1) 0 + L) := by
    intro i h1i hik j hj
    have h : rowLen m i = L := hlenk i hik
    rw [h] at hj
    rw [hTk i h1i hik j]
    split_ifs <;> omega
  have hsumg : ∀ i, k ≤ i → ∀ j, j < rowLen m i → j + T i j = ds.getD (i - k) 0 := by
    intro i hki j hj
    have h : rowLen m i = ds.getD (i - k) 0 := hleng i hki
    rw [h] at hj
    rw [hTg i hki j]
    omega
  refine ⟨T, ?_, ?_⟩
  · intro i
    constructor
    · -- row entries are in `Icc 1 (rowLen m i)`
      intro j hj
      rw [Finset.mem_Icc]
      rcases Nat.eq_zero_or_pos i with rfl | hposi
      · have h : rowLen m 0 = L := hlenk 0 (by omega)
        rw [h] at hj
        rw [hT0 j]
        omega
      · by_cases hik : i < k
        · have h : rowLen m i = L := hlenk i hik
          rw [h] at hj
          obtain ⟨hv1, hvL, _⟩ := hslot i hposi hik
          rw [hTk i hposi hik j]
          split_ifs <;> omega
        · have h : rowLen m i = ds.getD (i - k) 0 := hleng i (by omega)
          rw [h] at hj
          rw [hTg i (by omega) j]
          omega
    · -- within a row the entries are distinct
      intro j hj j' hj' he
      simp only [Set.mem_Iio] at hj hj'
      rcases Nat.eq_zero_or_pos i with rfl | hposi
      · have h : rowLen m 0 = L := hlenk 0 (by omega)
        rw [h] at hj hj'
        rw [hT0 j, hT0 j'] at he
        omega
      · by_cases hik : i < k
        · have h : rowLen m i = L := hlenk i hik
          rw [h] at hj hj'
          rw [hTk i hposi hik j, hTk i hposi hik j'] at he
          obtain ⟨hv1, hvL, _⟩ := hslot i hposi hik
          split_ifs at he <;> omega
        · have h : rowLen m i = ds.getD (i - k) 0 := hleng i (by omega)
          rw [h] at hj hj'
          rw [hTg i (by omega) j, hTg i (by omega) j'] at he
          omega
  · -- distinct rows never agree in a common column
    intro i i' j hne hj hj' he
    have hsums : j + T i j = j + T i' j := by rw [he]
    -- index facts for the tail rows
    have hidx_of : ∀ i, k ≤ i → j < rowLen m i → i - k < ds.length := by
      intro i hki hj
      have hposv : 0 < ds.getD (i - k) 0 := by
        have h : rowLen m i = ds.getD (i - k) 0 := hleng i hki
        omega
      by_contra hc
      rw [List.getD_eq_default (l := ds) (d := 0) (n := i - k)] at hposv
      · exact absurd hposv (lt_irrefl 0)
      · omega
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
      · exact (hne rfl).elim
      · by_cases hi'k : i' < k
        · rw [hsum0 j hj, hsumk i' hi'pos hi'k j hj'] at hsums
          obtain ⟨hv1, hvL, _⟩ := hslot i' hi'pos hi'k
          split_ifs at hsums <;> omega
        · rw [hsum0 j hj, hsumg i' (by omega) j hj'] at hsums
          have hmem := hmemds i' j (by omega) hj'
          have := hlt _ hmem
          omega
    · by_cases hik : i < k
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
        · rw [hsum0 j hj', hsumk i hipos hik j hj] at hsums
          obtain ⟨hv1, hvL, _⟩ := hslot i hipos hik
          split_ifs at hsums <;> omega
        · by_cases hi'k : i' < k
          · rw [hsumk i hipos hik j hj, hsumk i' hi'pos hi'k j hj'] at hsums
            obtain ⟨hv1, hvL, hvds⟩ := hslot i hipos hik
            obtain ⟨hv1', hvL', hvds'⟩ := hslot i' hi'pos hi'k
            have hvne : vs.getD (i - 1) 0 ≠ vs.getD (i' - 1) 0 :=
              hslot_nd i i' hipos hik hi'pos hi'k hne
            split_ifs at hsums
            · exact hvne hsums
            · omega
            · omega
            · exact hvne (by omega)
          · rw [hsumk i hipos hik j hj, hsumg i' (by omega) j hj'] at hsums
            obtain ⟨hv1, hvL, hvds⟩ := hslot i hipos hik
            have hmem : ds.getD (i' - k) 0 ∈ ds := hmemds i' j (by omega) hj'
            have hlt' : ds.getD (i' - k) 0 < L := hlt _ hmem
            split_ifs at hsums
            · exact hvds (by rw [hsums]; exact hmem)
            · omega
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
        · rw [hsum0 j hj', hsumg i (by omega) j hj] at hsums
          have hmem : ds.getD (i - k) 0 ∈ ds := hmemds i j (by omega) hj
          have := hlt _ hmem
          omega
        · by_cases hi'k : i' < k
          · rw [hsumk i' hi'pos hi'k j hj', hsumg i (by omega) j hj] at hsums
            obtain ⟨hv1', hvL', hvds'⟩ := hslot i' hi'pos hi'k
            have hmem : ds.getD (i - k) 0 ∈ ds := hmemds i j (by omega) hj
            have hlt' : ds.getD (i - k) 0 < L := hlt _ hmem
            split_ifs at hsums
            · exact hvds' (by rw [← hsums]; exact hmem)
            · omega
          · rw [hsumg i (by omega) j hj, hsumg i' (by omega) j hj'] at hsums
            have hi1 : i - k < ds.length := hidx_of i (by omega) hj
            have hi2 : i' - k < ds.length := hidx_of i' (by omega) hj'
            rw [List.getD_eq_getElem (l := ds) (d := 0) (n := i - k) hi1,
                List.getD_eq_getElem (l := ds) (d := 0) (n := i' - k) hi2] at hsums
            have hii : i - k = i' - k := (List.Nodup.getElem_inj_iff hds.nodup).mp hsums
            omega


/-! ### Auxiliary: the block of maximal parts of a decreasing list -/

/-- In a weakly decreasing list whose entries are at most `L`, the entries equal to `L` form the
initial block `replicate (l.count L) L`, and everything after that block is strictly below `L`. -/
theorem sorted_split {l : List ℕ} {L : ℕ} (hs : l.Pairwise (· ≥ ·))
    (hmax : ∀ a ∈ l, a ≤ L) :
    l = List.replicate (l.count L) L ++ l.drop (l.count L) ∧
      ∀ d ∈ l.drop (l.count L), d < L := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hle, hst⟩ := List.pairwise_cons.mp hs
    have hmaxt : ∀ b ∈ t, b ≤ L := fun b hb => le_trans (hle b hb) (hmax a (by simp))
    obtain ⟨ih1, ih2⟩ := ih hst hmaxt
    by_cases ha : a = L
    · subst ha
      refine ⟨?_, ?_⟩
      · rw [List.count_cons_self, List.replicate_succ, List.drop_succ_cons, List.cons_append,
          ← ih1]
      · rw [List.count_cons_self, List.drop_succ_cons]
        exact ih2
    · have haLt : a < L := lt_of_le_of_ne (hmax a (by simp)) ha
      have htLt : ∀ b ∈ t, b < L := fun b hb => lt_of_le_of_lt (hle b hb) haLt
      have hcount : List.count L (a :: t) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact ha h.symm
        · exact absurd (htLt L h) (lt_irrefl L)
      refine ⟨by rw [hcount]; simp, ?_⟩
      rw [hcount]
      intro d hd
      rcases List.mem_cons.mp (by simpa using hd) with h | h
      · exact h ▸ haLt
      · exact htLt d h

/-- Counting a value in the descending sort of a multiset. -/
theorem count_sortedParts (m : Multiset ℕ) (d : ℕ) :
    (sortedParts m).count d = m.count d := by
  rw [← Multiset.coe_count d (sortedParts m)]
  congr 1
  exact Multiset.sort_eq m (· ≥ ·)

/-! ### Lemma 3: the max-block decomposition -/

/-- Every nonempty multiset of positive integers is `replicate k L + ds` with `L` its maximum,
`k` the multiplicity of `L`, and `ds` a strictly decreasing list of the remaining parts. -/
theorem exists_max_block_distinct_tail (m : Multiset ℕ) (hm : m ≠ 0)
    (hpos : ∀ p ∈ m, 0 < p) (huniq : ∀ p, p < m.sup → m.count p ≤ 1) :
    ∃ (L k : ℕ) (ds : List ℕ), m = (List.replicate k L : Multiset ℕ) + ↑ds ∧
      1 ≤ k ∧ L = m.sup ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.Pairwise (· > ·) ∧
      (∀ d ∈ ds, d < L) ∧ ds.length = m.card - k ∧ k = m.count m.sup := by
  have hsupmem : m.sup ∈ m := sup_mem_of_ne_zero hm
  have hsorted : (sortedParts m).Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hmax : ∀ a ∈ sortedParts m, a ≤ m.sup := by
    intro a ha
    exact Multiset.le_sup ((Multiset.mem_sort (s := m) (r := (· ≥ ·))).mp ha)
  obtain ⟨hsplit, hlt⟩ := sorted_split hsorted hmax
  have hsplit' : sortedParts m = List.replicate (m.count m.sup) m.sup ++
      (sortedParts m).drop (m.count m.sup) := by
    simpa only [count_sortedParts] using hsplit
  have hlt' : ∀ d ∈ (sortedParts m).drop (m.count m.sup), d < m.sup := by
    have h := hlt
    simp only [count_sortedParts] at h
    exact h
  refine ⟨m.sup, m.count m.sup, (sortedParts m).drop (m.count m.sup), ?_, ?_, rfl, ?_, ?_, ?_,
    ?_, rfl⟩
  · calc m = ↑(sortedParts m) := (Multiset.sort_eq m (· ≥ ·)).symm
      _ = ↑(List.replicate (m.count m.sup) m.sup ++ (sortedParts m).drop (m.count m.sup)) := by
        conv_lhs => rw [hsplit']
      _ = (List.replicate (m.count m.sup) m.sup : Multiset ℕ) +
            ↑((sortedParts m).drop (m.count m.sup)) := by
        rw [← Multiset.coe_add, Multiset.coe_replicate]
  · exact Multiset.count_pos.mpr hsupmem
  · -- positive parts in the tail
    intro d hd
    have hmem : d ∈ sortedParts m := by
      rw [hsplit']
      exact List.mem_append_right _ hd
    exact hpos d ((Multiset.mem_sort (s := m) (r := (· ≥ ·))).mp hmem)
  · -- strict decrease of the tail
    have hds_le : (sortedParts m).drop (m.count m.sup) |>.Pairwise (· ≥ ·) := hsorted.drop
    have hds_nd : ((sortedParts m).drop (m.count m.sup)).Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro d
      have hsubl : ((sortedParts m).drop (m.count m.sup)).Sublist (sortedParts m) :=
        List.drop_sublist _ _
      have hle : List.count d ((sortedParts m).drop (m.count m.sup)) ≤ m.count d := by
        have h := List.Sublist.count_le d hsubl
        rw [count_sortedParts] at h
        exact h
      by_cases hdL : d = m.sup
      · have hnot : d ∉ (sortedParts m).drop (m.count m.sup) := by
          intro hmem
          subst hdL
          exact absurd (hlt' m.sup hmem) (lt_irrefl m.sup)
        rw [List.count_eq_zero.mpr hnot]
        omega
      · rcases lt_or_ge d m.sup with hlt2 | hge
        · exact le_trans hle (huniq d hlt2)
        · have hnot : d ∉ (sortedParts m).drop (m.count m.sup) := fun hmem =>
            absurd (hlt' d hmem) (by omega)
          rw [List.count_eq_zero.mpr hnot]
          omega
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle : ((sortedParts m).drop (m.count m.sup))[j] ≤
        ((sortedParts m).drop (m.count m.sup))[i] := by
      rw [List.pairwise_iff_getElem] at hds_le
      exact hds_le i j hi hj hij
    have hne : ((sortedParts m).drop (m.count m.sup))[j] ≠
        ((sortedParts m).drop (m.count m.sup))[i] := by
      intro h
      have hopt : ((sortedParts m).drop (m.count m.sup))[i]? =
          ((sortedParts m).drop (m.count m.sup))[j]? := by
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, h]
      exact (List.nodup_iff_getElem?_ne_getElem?.mp hds_nd i j hij hj) hopt
    omega
  · -- everything in the tail is below the maximum
    intro d hd
    exact hlt' d hd
  · -- the tail length
    have hlen : (sortedParts m).length = m.card := Multiset.length_sort (· ≥ ·)
    rw [List.length_drop, hlen]

/-! ## Filling the free slots: the counting lemma `exists_slots` -/

/-- Counting lemma behind the max-block family: a strictly decreasing tail `ds` with entries in
`[1, L)` leaves at least `k - 1` free values in `[1, L)`, provided `ds.length + k ≤ L`.  We pick them
as an arbitrary `(k-1)`-element subset of the complement of `ds` in `Icc 1 (L-1)`. -/
theorem exists_slots {L k : ℕ} {ds : List ℕ} (hk : 1 ≤ k) (hds : ds.Pairwise (· > ·))
    (hpos : ∀ d ∈ ds, 1 ≤ d) (hlt : ∀ d ∈ ds, d < L) (hlen : ds.length + k ≤ L) :
    ∃ vs : List ℕ, vs.length = k - 1 ∧ vs.Nodup ∧ (∀ v ∈ vs, 1 ≤ v) ∧
      (∀ v ∈ vs, v < L) ∧ (∀ v ∈ vs, v ∉ ds) := by
  classical
  have hL : 1 ≤ L := by omega
  have hnd : ds.Nodup := hds.nodup
  set S : Finset ℕ := (Finset.Icc 1 (L - 1)) \ ds.toFinset with hS
  have hsub : ds.toFinset ⊆ Finset.Icc 1 (L - 1) := by
    intro d hd
    rw [List.mem_toFinset] at hd
    exact Finset.mem_Icc.mpr ⟨hpos d hd, by have := hlt d hd; omega⟩
  have hIcc : (Finset.Icc 1 (L - 1)).card = L - 1 := by
    rw [Nat.card_Icc]
    omega
  have hcard : S.card = (L - 1) - ds.length := by
    rw [hS, Finset.card_sdiff_of_subset hsub, hIcc, List.toFinset_card_of_nodup hnd]
  have hkle : k - 1 ≤ S.card := by omega
  obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq (s := S) (n := k - 1) hkle
  refine ⟨t.toList, ?_, t.nodup_toList, ?_, ?_, ?_⟩
  · rw [Finset.length_toList, htcard]
  · intro v hv
    have hvS := htS (Finset.mem_toList.mp hv)
    exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hvS).1).1
  · intro v hv
    have hvS := htS (Finset.mem_toList.mp hv)
    have h2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hvS).1).2
    omega
  · intro v hv
    have hvS := htS (Finset.mem_toList.mp hv)
    have hnot := (Finset.mem_sdiff.mp hvS).2
    intro hvd
    exact hnot (List.mem_toFinset.mpr hvd)

/-- **The max-block family, distinct-tail version**: `k ≥ 1` copies of `L` followed by a strictly
decreasing tail of distinct positive parts below `L`, with `ds.length + k ≤ L`, is Latin. -/
theorem latin_of_max_block_distinct_tail (L k : ℕ) (ds : List ℕ)
    (hk : 1 ≤ k) (hpos : ∀ d ∈ ds, 1 ≤ d) (hds : ds.Pairwise (· > ·))
    (hlt : ∀ d ∈ ds, d < L) (hlen : ds.length + k ≤ L) :
    IsLatin (((List.replicate k L ++ ds : List ℕ) : Multiset ℕ)) := by
  obtain ⟨vs, hvlen, hvnd, hv1, hvL, hvds⟩ := exists_slots hk hds hpos hlt hlen
  exact latin_of_max_block_with_slots L k ds vs hk hvlen hvnd hv1 hvL hvds hpos hds hlt

/-! ## H2a: the doubled part is the maximum -/

/-- **H2a of the wide-partition reduction**: if the unique repeated part `a` (multiplicity two) is
the maximum of the partition and every other part is distinct, then a Latin tableau exists.
The proof decomposes the parts as `a`-block plus distinct tail (`exists_max_block_distinct_tail`) and
uses wideness for the length bound (`card_le_sup_of_isWide`). -/
theorem h2a_latin (n : ℕ) (lam : Nat.Partition n) (a : ℕ)
    (ha : lam.parts.count a = 2) (hrest : ∀ b ≠ a, lam.parts.count b ≤ 1)
    (hmax : ∀ b ∈ lam.parts, b ≤ a) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  classical
  have hmem : a ∈ lam.parts := Multiset.count_pos.mp (by omega)
  have hm : lam.parts ≠ 0 := by
    intro h
    rw [h] at hmem
    simp at hmem
  have hsup : lam.parts.sup = a :=
    le_antisymm (Multiset.sup_le.mpr hmax) (Multiset.le_sup hmem)
  have huniq : ∀ p, p < lam.parts.sup → lam.parts.count p ≤ 1 := by
    intro p hp
    rw [hsup] at hp
    exact hrest p (by omega)
  obtain ⟨L, k, ds, hdecomp, hk, hL, hposds, hds, hlt, hlen0, hkcount⟩ :=
    exists_max_block_distinct_tail lam.parts hm (fun p hp => lam.parts_pos hp) huniq
  have hLa : L = a := by rw [hL, hsup]
  have hcard : k ≤ lam.parts.card := by
    rw [hkcount, hsup]
    exact Multiset.count_le_card a lam.parts
  have hcard_le : lam.parts.card ≤ L := by
    have h := card_le_sup_of_isWide lam.parts (fun p hp => lam.parts_pos hp) hw
    omega
  have hlen : ds.length + k ≤ L := by omega
  have hlat := latin_of_max_block_distinct_tail L k ds hk hposds hds hlt hlen
  simpa [hdecomp] using hlat


/-- A weakly decreasing list splits around the occurrences of `a`: the entries above `a`, then all
entries equal to `a`, then the entries below `a`. -/
theorem sorted_split_around (l : List ℕ) (a : ℕ) (hs : l.Pairwise (· ≥ ·)) :
    l = l.filter (fun x => decide (a < x)) ++
      List.replicate (l.count a) a ++ l.filter (fun x => decide (x < a)) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    obtain ⟨hbt, hst⟩ := List.pairwise_cons.mp hs
    have hle : ∀ x ∈ t, x ≤ b := by
      intro x hx
      exact hbt x hx
    rcases lt_trichotomy b a with hba | hba | hba
    · -- b < a, so the whole list is below a
      have hlt : (b :: t).filter (fun x => decide (x < a)) = b :: t := by
        apply List.filter_eq_self.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [hba]
        · have := hle x hx
          simp
          omega
      have hgt : (b :: t).filter (fun x => decide (a < x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
          omega
        · have := hle x hx
          simp
          omega
      have hcount : (b :: t).count a = 0 := by
        apply List.count_eq_zero.mpr
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · omega
        · have := hle a h
          omega
      rw [hgt, hlt, hcount]
      simp
    · -- b = a: no entry of the tail is above a, and the count adds one
      subst hba
      have hgt : t.filter (fun x => decide (b < x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have := hle x hx
        simp
        omega
      have hgt0 : (b :: t).filter (fun x => decide (b < x)) =
          t.filter (fun x => decide (b < x)) :=
        List.filter_cons_of_neg (by simp)
      have hlt0 : (b :: t).filter (fun x => decide (x < b)) =
          t.filter (fun x => decide (x < b)) :=
        List.filter_cons_of_neg (by simp)
      rw [hgt0, hlt0, List.count_cons_self, List.replicate_succ, hgt]
      have hi := ih hst
      rw [hgt] at hi
      simp only [List.nil_append] at hi
      rw [hi]
      simp
      have hbnot : b ∉ t.filter (fun x => decide (x < b)) := by
        intro hm
        have hmem := (List.mem_filter.mp hm).2
        simp at hmem
      rw [List.count_eq_zero.mpr hbnot]
    · -- b > a: b is the first entry above a
      have hgt : (b :: t).filter (fun x => decide (a < x)) =
          b :: t.filter (fun x => decide (a < x)) := by
        apply List.filter_cons_of_pos
        simp [hba]
      have hcount : (b :: t).count a = t.count a := by
        rw [List.count_cons]
        have hne : (b == a) = false := by simp; omega
        rw [hne]
        simp
      have hlt : (b :: t).filter (fun x => decide (x < a)) =
          t.filter (fun x => decide (x < a)) := by
        apply List.filter_cons_of_neg
        simp
        omega
      rw [hgt, hlt, hcount]
      calc b :: t = b :: (t.filter (fun x => decide (a < x)) ++
            List.replicate (t.count a) a ++ t.filter (fun x => decide (x < a))) :=
          congrArg (b :: ·) (ih hst)
        _ = _ := by simp only [List.cons_append]

/-- Decompose a partition with exactly one doubled value into the parts above, the two copies, and
the parts below.  The outer lists are strictly decreasing. -/
theorem decompose_unique_double (m : Multiset ℕ) (a : ℕ)
    (hpos : ∀ p ∈ m, 0 < p)
    (ha : m.count a = 2) (hrest : ∀ b ≠ a, m.count b ≤ 1) :
    ∃ hi lo : List ℕ,
      m = (↑(hi ++ a :: a :: lo) : Multiset ℕ) ∧
      hi.Pairwise (· > ·) ∧ lo.Pairwise (· > ·) ∧
      (∀ d ∈ hi, a < d) ∧ (∀ d ∈ lo, d < a) ∧ (∀ d ∈ lo, 1 ≤ d) := by
  classical
  let l := sortedParts m
  have hs : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hsplit := sorted_split_around l a hs
  have hcount : l.count a = 2 := by
    rw [count_sortedParts]
    exact ha
  refine ⟨l.filter (fun x => decide (a < x)), l.filter (fun x => decide (x < a)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc m = (↑l : Multiset ℕ) := (Multiset.sort_eq m (· ≥ ·)).symm
      _ = (↑(l.filter (fun x => decide (a < x)) ++
            List.replicate (l.count a) a ++
            l.filter (fun x => decide (x < a))) : Multiset ℕ) := by rw [← hsplit]
      _ = (↑(l.filter (fun x => decide (a < x)) ++
            a :: a :: l.filter (fun x => decide (x < a))) : Multiset ℕ) := by
        rw [hcount]
        simp [List.replicate]
  · have hnodup : (l.filter (fun x => decide (a < x))).Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro d
      by_cases hd : a < d
      · rw [List.count_filter (by simp [hd]), count_sortedParts]
        exact hrest d (by omega)
      · have hz : d ∉ l.filter (fun x => decide (a < x)) := by
          intro hm
          have hmem := (List.mem_filter.mp hm).2
          simp [hd] at hmem
        rw [List.count_eq_zero.mpr hz]
        omega
    exact ((hs.filter _).and (List.nodup_iff_pairwise_ne.mp hnodup)).imp
      (fun h => by dsimp at h; omega)
  · have hnodup : (l.filter (fun x => decide (x < a))).Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro d
      by_cases hd : d < a
      · rw [List.count_filter (by simp [hd]), count_sortedParts]
        exact hrest d (by omega)
      · have hz : d ∉ l.filter (fun x => decide (x < a)) := by
          intro hm
          have hmem := (List.mem_filter.mp hm).2
          simp [hd] at hmem
        rw [List.count_eq_zero.mpr hz]
        omega
    exact ((hs.filter _).and (List.nodup_iff_pairwise_ne.mp hnodup)).imp
      (fun h => by dsimp at h; omega)
  · intro d hd
    have hd' := (List.mem_filter.mp hd).2
    simpa using hd'
  · intro d hd
    have hd' := (List.mem_filter.mp hd).2
    simpa using hd'
  · intro d hd
    have hmem_l : d ∈ l := List.mem_of_mem_filter hd
    have hmem_m : d ∈ m := by
      rw [← Multiset.sort_eq m (· ≥ ·)]
      exact hmem_l
    exact hpos d hmem_m


/-- `hi ++ a :: a :: lo` is weakly decreasing: `hi` entries exceed `a`, `lo` entries are below
`a`, and each of `hi`, `lo` is strictly decreasing. -/
theorem pairwise_ge_doubled {a : ℕ} {hi lo : List ℕ}
    (hhi : hi.Pairwise (· > ·)) (hlo : lo.Pairwise (· > ·))
    (hhi_gt : ∀ d ∈ hi, a < d) (hlo_lt : ∀ d ∈ lo, d < a) :
    (hi ++ a :: a :: lo).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨hhi.imp le_of_lt, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact le_of_lt (hlo_lt y hy)
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => le_of_lt (hlo_lt y hy), hlo.imp le_of_lt⟩
  · intro x hx y hy
    have hx' : a < x := hhi_gt x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hlo_lt y hy
        omega


/-- **H2b with a free slot.**  If `hi` is a strictly decreasing list of parts all above `a`, `lo`
a strictly decreasing list of positive parts all below `a`, and `v` is a slot value with
`1 ≤ v < a` avoiding `hi`, `lo`, `hi - a` and `lo - a` (`v ∉ hi ∪ lo`, `v + a ∉ hi ∪ lo`), then
`hi ++ a :: a :: lo` is a Latin multiset. -/
theorem latin_of_doubled_with_free_slot (a : ℕ) (hi lo : List ℕ)
    (hhi : hi.Pairwise (· > ·)) (hlo : lo.Pairwise (· > ·))
    (hhi_gt : ∀ d ∈ hi, a < d) (hlo_lt : ∀ d ∈ lo, d < a)
    (hlo_pos : ∀ d ∈ lo, 1 ≤ d)
    (hslot : ∃ v, 1 ≤ v ∧ v < a ∧ v ∉ hi ∧ v ∉ lo ∧ v+a ∉ hi ∧ v+a ∉ lo) :
    IsLatin ((hi ++ (a :: a :: lo) : List ℕ) : Multiset ℕ) := by
  classical
  obtain ⟨v, hv1, hva, hvhi, hvlo, hva_hi, hva_lo⟩ := hslot
  set m : Multiset ℕ := ((hi ++ a :: a :: lo : List ℕ) : Multiset ℕ) with hm
  have hdec : (hi ++ a :: a :: lo).Pairwise (· ≥ ·) :=
    pairwise_ge_doubled hhi hlo hhi_gt hlo_lt
  have hrow : sortedParts m = hi ++ a :: a :: lo := by
    rw [hm]
    exact sortedParts_coe_eq hdec
  -- ### row lengths
  have hlen_hi : ∀ i, i < hi.length → rowLen m i = hi.getD i 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append _ _ 0 i hi']
  have hlen_a1 : rowLen m hi.length = a := by
    rw [rowLen, hrow, List.getD_append_right _ _ 0 hi.length (le_refl _)]
    simp
  have hlen_a2 : rowLen m (hi.length + 1) = a := by
    rw [rowLen, hrow, List.getD_append_right _ _ 0 (hi.length + 1) (by omega)]
    have h : hi.length + 1 - hi.length = 1 := by omega
    rw [h]
    simp
  have hlen_lo : ∀ i, hi.length + 2 ≤ i → rowLen m i = lo.getD (i - (hi.length + 2)) 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append_right _ _ 0 i (by omega)]
    have h : i - hi.length = (i - (hi.length + 2)) + 2 := by omega
    rw [h]
    simp
  -- ### membership of the row lengths
  have hmem_hi : ∀ i, i < hi.length → hi.getD i 0 ∈ hi := by
    intro i hi'
    rw [List.getD_eq_getElem (l := hi) (d := 0) hi']
    exact List.getElem_mem hi'
  have hidx_lo : ∀ (k j : ℕ), j < lo.getD k 0 → k < lo.length := by
    intro k j hj
    have hpos : 0 < lo.getD k 0 := by omega
    by_contra hc
    rw [List.getD_eq_default (l := lo) (d := 0) (n := k) (by omega)] at hpos
    omega
  have hmem_lo' : ∀ (k j : ℕ), j < lo.getD k 0 → lo.getD k 0 ∈ lo := by
    intro k j hj
    have hk := hidx_lo k j hj
    rw [List.getD_eq_getElem (l := lo) (d := 0) hk]
    exact List.getElem_mem hk
  -- ### injectivity of the index-to-part maps
  have hhi_nd : hi.Nodup := hhi.nodup
  have hlo_nd : lo.Nodup := hlo.nodup
  have hhi_inj : ∀ i i', i < hi.length → i' < hi.length →
      hi.getD i 0 = hi.getD i' 0 → i = i' := by
    intro i i' h1 h2 he
    rw [List.getD_eq_getElem (l := hi) (d := 0) h1, List.getD_eq_getElem (l := hi) (d := 0) h2] at he
    exact (List.Nodup.getElem_inj_iff hhi_nd).mp he
  have hlo_inj : ∀ k k', k < lo.length → k' < lo.length →
      lo.getD k 0 = lo.getD k' 0 → k = k' := by
    intro k k' h1 h2 he
    rw [List.getD_eq_getElem (l := lo) (d := 0) h1, List.getD_eq_getElem (l := lo) (d := 0) h2] at he
    exact (List.Nodup.getElem_inj_iff hlo_nd).mp he
  -- ### the filling
  let T : ℕ → ℕ → ℕ := fun i j =>
    if i < hi.length then hi.getD i 0 - j
    else if i = hi.length then a - j
    else if i = hi.length + 1 then (if j < v then v - j else v + a - j)
    else lo.getD (i - (hi.length + 2)) 0 - j
  have hT_hi : ∀ i, i < hi.length → ∀ j, T i j = hi.getD i 0 - j := by
    intro i hi' j
    simp only [T]
    rw [if_pos hi']
  have hT_a1 : ∀ j, T hi.length j = a - j := by
    intro j
    simp [T]
  have hT_a2 : ∀ j, T (hi.length + 1) j = (if j < v then v - j else v + a - j) := by
    intro j
    simp [T]
  have hT_lo : ∀ i, hi.length + 2 ≤ i → ∀ j,
      T i j = lo.getD (i - (hi.length + 2)) 0 - j := by
    intro i hi' j
    simp only [T]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- ### diagonal sums
  have hsum_hi : ∀ i, i < hi.length → ∀ j, j < rowLen m i → j + T i j = hi.getD i 0 := by
    intro i hi' j hj
    rw [hlen_hi i hi'] at hj
    rw [hT_hi i hi' j]
    omega
  have hsum_a1 : ∀ j, j < rowLen m hi.length → j + T hi.length j = a := by
    intro j hj
    rw [hlen_a1] at hj
    rw [hT_a1 j]
    omega
  have hsum_a2 : ∀ j, j < rowLen m (hi.length + 1) →
      j + T (hi.length + 1) j = (if j < v then v else v + a) := by
    intro j hj
    rw [hlen_a2] at hj
    rw [hT_a2 j]
    split_ifs
    · omega
    · omega
  have hsum_lo : ∀ i, hi.length + 2 ≤ i → ∀ j, j < rowLen m i →
      j + T i j = lo.getD (i - (hi.length + 2)) 0 := by
    intro i hi' j hj
    rw [hlen_lo i hi'] at hj
    rw [hT_lo i hi' j]
    omega
  refine ⟨T, ?_, ?_⟩
  · -- ### each row is a permutation of `1 .. rowLen`
    intro i
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [Finset.mem_Icc]
      by_cases h1 : i < hi.length
      · rw [hlen_hi i h1] at hj ⊢
        have hd1 : 1 ≤ hi.getD i 0 := by
          have := hhi_gt _ (hmem_hi i h1)
          omega
        rw [hT_hi i h1 j]
        omega
      · by_cases h2 : i = hi.length
        · subst h2
          rw [hlen_a1] at hj ⊢
          rw [hT_a1 j]
          omega
        · by_cases h3 : i = hi.length + 1
          · subst h3
            rw [hlen_a2] at hj ⊢
            rw [hT_a2 j]
            split_ifs <;> omega
          · have h4 : hi.length + 2 ≤ i := by omega
            have hj' : j < lo.getD (i - (hi.length + 2)) 0 := by
              simpa [hlen_lo i h4] using hj
            have hmem := hmem_lo' _ j hj'
            have hd1 : 1 ≤ lo.getD (i - (hi.length + 2)) 0 := hlo_pos _ hmem
            rw [hlen_lo i h4] at hj ⊢
            rw [hT_lo i h4 j]
            omega
    · -- within a row, entries are distinct
      intro j hj j' hj' he
      simp only [Set.mem_Iio] at hj hj'
      by_cases h1 : i < hi.length
      · rw [hlen_hi i h1] at hj hj'
        rw [hT_hi i h1 j, hT_hi i h1 j'] at he
        omega
      · by_cases h2 : i = hi.length
        · subst h2
          rw [hlen_a1] at hj hj'
          rw [hT_a1 j, hT_a1 j'] at he
          omega
        · by_cases h3 : i = hi.length + 1
          · subst h3
            rw [hlen_a2] at hj hj'
            rw [hT_a2 j, hT_a2 j'] at he
            split_ifs at he <;> omega
          · have h4 : hi.length + 2 ≤ i := by omega
            rw [hlen_lo i h4] at hj hj'
            rw [hT_lo i h4 j, hT_lo i h4 j'] at he
            omega
  · -- ### columns: distinct rows give distinct entries, via disjoint diagonal-sum classes
    intro i i' j hne hj hj' he
    have hsums : j + T i j = j + T i' j := by rw [he]
    have hcase : ∀ k : ℕ,
        k < hi.length ∨ k = hi.length ∨ k = hi.length + 1 ∨ hi.length + 2 ≤ k := by
      intro k
      omega
    -- facts about the "value classes"
    have ha_hi : ∀ d ∈ hi, d ≠ a := by
      intro d hd
      have := hhi_gt d hd
      omega
    have ha_lo : ∀ d ∈ lo, d ≠ a := by
      intro d hd
      have := hlo_lt d hd
      omega
    have hv_hi : ∀ d ∈ hi, d ≠ v := by
      intro d hd
      have := hhi_gt d hd
      omega
    have hv_lo : ∀ d ∈ lo, d ≠ v := by
      intro d hd heq
      subst d
      exact hvlo hd
    have hva_lo : ∀ d ∈ lo, d ≠ v + a := by
      intro d hd
      have := hlo_lt d hd
      omega
    rcases hcase i with hi1 | hi2 | hi3 | hi4 <;>
      rcases hcase i' with hi'1 | hi'2 | hi'3 | hi'4
    · -- hi / hi
      have hA := hsum_hi i hi1 j hj
      have hB := hsum_hi i' hi'1 j hj'
      rw [hA, hB] at hsums
      exact hne (hhi_inj i i' hi1 hi'1 hsums)
    · -- hi / first `a`-row
      subst hi'2
      have hA := hsum_hi i hi1 j hj
      have hB := hsum_a1 j hj'
      rw [hA, hB] at hsums
      have := hhi_gt _ (hmem_hi i hi1)
      omega
    · -- hi / second `a`-row
      subst hi'3
      have hA := hsum_hi i hi1 j hj
      have hB := hsum_a2 j hj'
      rw [hA] at hsums
      rw [hB] at hsums
      have hd := hmem_hi i hi1
      have hda := hhi_gt _ hd
      split_ifs at hsums
      · omega
      · exact hva_hi (hsums ▸ hd)
    · -- hi / lo
      have hj'' : j < lo.getD (i' - (hi.length + 2)) 0 := by
        simpa [hlen_lo i' hi'4] using hj'
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_hi i hi1 j hj
      have hB := hsum_lo i' hi'4 j hj'
      rw [hA, hB] at hsums
      have h1 := hhi_gt _ (hmem_hi i hi1)
      have h2 := hlo_lt _ hmem
      omega
    · -- first `a`-row / hi
      subst hi2
      have hA := hsum_a1 j hj
      have hB := hsum_hi i' hi'1 j hj'
      rw [hA, hB] at hsums
      have := hhi_gt _ (hmem_hi i' hi'1)
      omega
    · -- first `a`-row / first `a`-row
      subst hi2
      subst hi'2
      exact hne rfl
    · -- first `a`-row / second `a`-row
      subst hi2
      subst hi'3
      have hA := hsum_a1 j hj
      have hB := hsum_a2 j hj'
      rw [hA, hB] at hsums
      split_ifs at hsums <;> omega
    · -- first `a`-row / lo
      subst hi2
      have hj'' : j < lo.getD (i' - (hi.length + 2)) 0 := by
        simpa [hlen_lo i' hi'4] using hj'
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_a1 j hj
      have hB := hsum_lo i' hi'4 j hj'
      rw [hA, hB] at hsums
      have := hlo_lt _ hmem
      omega
    · -- second `a`-row / hi
      subst hi3
      have hA := hsum_a2 j hj
      have hB := hsum_hi i' hi'1 j hj'
      rw [hA, hB] at hsums
      have hd := hmem_hi i' hi'1
      have hda := hhi_gt _ hd
      split_ifs at hsums
      · omega
      · exact hva_hi (hsums.symm ▸ hd)
    · -- second `a`-row / first `a`-row
      subst hi3
      subst hi'2
      have hA := hsum_a2 j hj
      have hB := hsum_a1 j hj'
      rw [hA, hB] at hsums
      split_ifs at hsums <;> omega
    · -- second `a`-row / second `a`-row
      subst hi3
      subst hi'3
      exact hne rfl
    · -- second `a`-row / lo
      subst hi3
      have hj'' : j < lo.getD (i' - (hi.length + 2)) 0 := by
        simpa [hlen_lo i' hi'4] using hj'
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_a2 j hj
      have hB := hsum_lo i' hi'4 j hj'
      rw [hA, hB] at hsums
      have hlt := hlo_lt _ hmem
      split_ifs at hsums
      · exact hvlo (hsums.symm ▸ hmem)
      · omega
    · -- lo / hi
      have hj'' : j < lo.getD (i - (hi.length + 2)) 0 := by
        simpa [hlen_lo i hi4] using hj
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_lo i hi4 j hj
      have hB := hsum_hi i' hi'1 j hj'
      rw [hA, hB] at hsums
      have h1 := hlo_lt _ hmem
      have h2 := hhi_gt _ (hmem_hi i' hi'1)
      omega
    · -- lo / first `a`-row
      subst hi'2
      have hj'' : j < lo.getD (i - (hi.length + 2)) 0 := by
        simpa [hlen_lo i hi4] using hj
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_lo i hi4 j hj
      have hB := hsum_a1 j hj'
      rw [hA, hB] at hsums
      have := hlo_lt _ hmem
      omega
    · -- lo / second `a`-row
      subst hi'3
      have hj'' : j < lo.getD (i - (hi.length + 2)) 0 := by
        simpa [hlen_lo i hi4] using hj
      have hmem := hmem_lo' _ j hj''
      have hA := hsum_lo i hi4 j hj
      have hB := hsum_a2 j hj'
      rw [hA, hB] at hsums
      have hlt := hlo_lt _ hmem
      split_ifs at hsums
      · exact hvlo (hsums ▸ hmem)
      · omega
    · -- lo / lo
      have hj'' : j < lo.getD (i - (hi.length + 2)) 0 := by
        simpa [hlen_lo i hi4] using hj
      have hj''' : j < lo.getD (i' - (hi.length + 2)) 0 := by
        simpa [hlen_lo i' hi'4] using hj'
      have hA := hsum_lo i hi4 j hj
      have hB := hsum_lo i' hi'4 j hj'
      rw [hA, hB] at hsums
      have hk := hlo_inj _ _ (hidx_lo _ _ hj'') (hidx_lo _ _ hj''') hsums
      omega



/-! ## The residual no-free-slot interface -/

/-- H1: the no-free-slot residual in which `1` occurs as a part.  Every value `v < a`
is blocked either by `v` itself or by `v+a` occurring among the parts. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∈ lam.parts →
    IsWide lam.parts → IsLatin lam.parts

/-- H2: the no-free-slot residual in which `1` does not occur. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∉ lam.parts →
    IsWide lam.parts → IsLatin lam.parts

/-- The H2a family: the doubled part is maximal. -/
theorem h2a_case (n : ℕ) (lam : Nat.Partition n) (a : ℕ)
    (ha : lam.parts.count a = 2)
    (hrest : ∀ b ≠ a, lam.parts.count b ≤ 1)
    (hmax : ∀ b ∈ lam.parts, b ≤ a)
    (hw : IsWide lam.parts) : IsLatin lam.parts :=
  h2a_latin n lam a ha hrest hmax hw

/-- Split H2 into its two no-free-slot residuals. -/
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h₁ h₂ n lam a ha hrest hsmall hw
  by_cases hbig : ∃ b ∈ lam.parts, a < b
  · obtain ⟨hi, lo, hm, hhi, hlo, hhi_gt, hlo_lt, hlo_pos⟩ :=
      decompose_unique_double lam.parts a (fun p hp => lam.parts_pos hp) ha hrest
    have hmem_lo : ∀ {v : ℕ}, v < a → (v ∈ lam.parts ↔ v ∈ lo) := by
      intro v hva
      have hnot_hi : v ∉ hi := by
        intro hv
        have := hhi_gt v hv
        omega
      rw [hm]
      simp only [Multiset.mem_coe, List.mem_append, List.mem_cons]
      simp [hnot_hi, show v ≠ a by omega]
    have hmem_hi : ∀ {v : ℕ}, 1 ≤ v → v < a → (v + a ∈ lam.parts ↔ v + a ∈ hi) := by
      intro v hv1 hva
      have hnot_lo : v + a ∉ lo := by
        intro hv
        have := hlo_lt (v + a) hv
        omega
      rw [hm]
      simp only [Multiset.mem_coe, List.mem_append, List.mem_cons]
      have hv0 : v ≠ 0 := by omega
      simp [hnot_lo, show v + a ≠ a by omega, hv0]
    by_cases hfree : ∃ v, 1 ≤ v ∧ v < a ∧ v ∉ hi ∧ v ∉ lo ∧
        v + a ∉ hi ∧ v + a ∉ lo
    · rw [hm]
      exact latin_of_doubled_with_free_slot a hi lo hhi hlo hhi_gt hlo_lt hlo_pos hfree
    · have hnf : ∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts := by
        intro v hv1 hva
        by_cases hvlo : v ∈ lo
        · exact Or.inl ((hmem_lo hva).mpr hvlo)
        · by_cases hvahi : v + a ∈ hi
          · exact Or.inr ((hmem_hi hv1 hva).mpr hvahi)
          · exfalso
            apply hfree
            refine ⟨v, hv1, hva, ?_, hvlo, hvahi, ?_⟩
            · intro hvhi
              have := hhi_gt v hvhi
              omega
            · intro hvlo'
              have := hlo_lt (v + a) hvlo'
              omega
      by_cases h1 : 1 ∈ lam.parts
      · exact h₁ n lam a ha hrest hsmall hbig hnf h1 hw
      · exact h₂ n lam a ha hrest hsmall hbig hnf h1 hw
  · apply h2a_case n lam a ha hrest _ hw
    intro b hb
    by_contra hba
    exact hbig ⟨b, hb, Nat.lt_of_not_ge hba⟩

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1


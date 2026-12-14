import OMAStatements.S_oeis_a055180

-- Reduction: oeis-a055180.R3
-- Credit: @istamenkovic
-- Agent: codex
-- Model: gpt-6.3-astra
-- Source: https://oeis.org/A055180

/-!
# A missing integer forces exact copies of the largest frequencies

Every round appends a pair for each distinct label. Its first entry increases
the label's frequency by one. Its second entry reports the old frequency.

Suppose the record frequency v at stage t is above four. The value v is new,
since a label that had reported it earlier would now have a higher frequency.
Suppose also that by stage t+d only x, the initial leader, and one other label
y could have reached v. Each can report v at most once. Hence at stage t+d the
frequency of v is either d or d+1. If d+1 is missing, that frequency must be d
and must jump over d+1 in the next round. Only y can supply the extra report.
This proves that the frequency of y at stage t+d is exactly v.

The finite lemma one_hole gives a first consequence. In a window of length W
with at most two labels reaching the starting record, the prefix through two
more stages contains every integer from 1 to W+1 with at most one exception.

The main argument uses overlapping windows. An omission of d+1 would force the
second-largest frequency to copy the largest one with lag d for arbitrarily
long consecutive blocks. The two remaining questions concern the distance to
third place and the lengths of these exact matches. Ties count separately.
-/

namespace OMA.R_oeis_a055180_R3
open OMA.S_oeis_a055180 Finset

/-- Over arbitrarily long windows, at most two labels reach the record held
at the start. The two labels may depend on the window. -/
def H1 : Prop := ∀ W : ℕ, ∃ t x y : ℕ, x ≠ y ∧ 4 < (stage t).count x ∧
  (∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x) ∧
  ∀ z ∈ stage (t+W), z ≠ x → z ≠ y → (stage (t+W)).count z < (stage t).count x

/-- For each positive lag d there is a bound on the length of consecutive
matches between the largest count and the second-largest count d rounds later.
The second largest is the maximum of the pairwise minima, or zero for one label. -/
def H2 : Prop :=
  let peak (t : ℕ) := (stage t).toFinset.sup fun x => (stage t).count x
  let runner (t : ℕ) := (stage t).toFinset.sup fun x =>
    ((stage t).toFinset.erase x).sup fun y => min ((stage t).count x) ((stage t).count y)
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ t : ℕ, ∃ i ≤ K, peak (t+i) ≠ runner (t+i+d)

lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases h : x ∈ stage a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055180.R1.lean#L53-L60 (via LTS Wiki)
lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (stage k).count v = m) :
    m ∈ stage (k + 1) := by
  have hv : v ∈ (stage k).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.count_pos_iff.mp (he.symm ▸ hm)
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

/-- A label other than the seed was previously printed as a frequency. -/
lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 4 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 4 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [stage, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      rw [List.mem_eraseDups] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | e
      · exact old hx
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.eraseDups.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.eraseDups.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

/-- Every positive number printed before a stage is below the current record,
apart from the initial 4. -/
lemma fresh_peak {v t : ℕ} (high : 4 < v)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ v) : v ∉ stage t := by
  intro hv
  rcases origin hv with eq | ⟨j,hj,z,hz,hrep⟩
  · omega
  have up := count_growth hz hj.le
  have bd := top z (List.mem_toFinset.mp (support_mono hj.le (List.mem_toFinset.mpr hz)))
  omega

/-- A single label reports a specified value at most once. -/
lemma one_report (z v T : ℕ) :
    (∑ j ∈ range T, if z ∈ stage j ∧ (stage j).count z = v then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hzi, ei⟩ := (mem_filter.mp hi).2
  obtain ⟨hzj, ej⟩ := (mem_filter.mp hj).2
  rcases le_total i j with hij | hji
  · have := count_growth hzi hij
    omega
  · have := count_growth hzj hji
    omega

/-- Before a new record's birth there were no copies, and between its birth
and stage t+d there are exactly d-1 copies from first entries of pairs. -/
lemma record_count {v t : ℕ} (fresh : v ∉ stage t) (born : v ∈ stage (t+1))
    (d : ℕ) (hd : 0 < d) :
    (stage (t+d)).count v = d-1 +
      ∑ j ∈ range (t+d), ((stage j).toFinset.filter fun z => (stage j).count z = v).card := by
  let reports (j : ℕ) := ((stage j).toFinset.filter fun z => (stage j).count z = v).card
  have before (j : ℕ) (hj : j ≤ t) : (stage j).count v = ∑ k ∈ range j, reports k := by
    induction j with
    | zero =>
      have hv : v ∉ stage 0 := fun h => fresh (List.mem_toFinset.mp
        (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr h)))
      simp [List.count_eq_zero.mpr hv]
    | succ j ih =>
      have hv : v ∉ stage j := fun h => fresh (List.mem_toFinset.mp
        (support_mono (by omega : j ≤ t) (List.mem_toFinset.mpr h)))
      rw [stage_count, report_count, if_neg hv, ih (by omega), add_zero, sum_range_succ]
  change (stage (t+d)).count v = d-1 + ∑ j ∈ range (t+d), reports j
  induction d, hd using Nat.le_induction with
  | base =>
    rw [stage_count, report_count, if_neg fresh, add_zero, before t le_rfl,
      sum_range_succ, Nat.sub_self, zero_add]
  | succ d hd ih =>
    have active := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
      (List.mem_toFinset.mpr born))
    rw [← Nat.add_assoc, stage_count, report_count, if_pos active, ih, sum_range_succ]
    dsimp [reports]
    omega

lemma few_sources {x y T v : ℕ}
    (others : ∀ z ∈ stage T, z ≠ x → z ≠ y → (stage T).count z < v) :
    (∑ j ∈ range T, ((stage j).toFinset.filter fun z => (stage j).count z = v).card) ≤ 2 := by
  let f (z j : ℕ) := if z ∈ stage j ∧ (stage j).count z = v then 1 else 0
  have per (j : ℕ) (hj : j ∈ range T) : ((stage j).toFinset.filter fun z => (stage j).count z = v).card ≤ f x j + f y j := by
    let P (z : ℕ) := z ∈ stage j ∧ (stage j).count z = v
    have sub : ((stage j).toFinset.filter fun z => (stage j).count z = v) ⊆
        ({x} : Finset ℕ).filter P ∪ ({y} : Finset ℕ).filter P := by
      intro z hz
      obtain ⟨hzj, he⟩ := mem_filter.mp hz
      have hp : P z := ⟨List.mem_toFinset.mp hzj, he⟩
      by_cases hzx : z = x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_singleton.mpr hzx, hp⟩)
      by_cases hzy : z = y
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr hzy, hp⟩)
      have l := (mem_range.mp hj).le
      have := others z (List.mem_toFinset.mp (support_mono l hzj)) hzx hzy
      exact False.elim (this.not_ge (he.symm.trans_le (count_mono l z)))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    simp only [card_filter, sum_singleton, P, f, le_refl]
  have h := sum_le_sum per
  rw [sum_add_distrib] at h
  have lo : (∑ j ∈ range T, f x j) ≤ 1 := one_report x v T
  have hi : (∑ j ∈ range T, f y j) ≤ 1 := one_report y v T
  omega

/-- If no third label reaches the current record within d rounds, omission
of d+1 requires the runner-up to reproduce the record exactly d rounds later. -/
lemma shadow {d t x y : ℕ} (hd : 0 < d) (miss : d+1 ∉ stage (t+1+(d+1)))
    (high : 4 < (stage t).count x)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x)
    (others : ∀ z ∈ stage (t+d), z ≠ x → z ≠ y →
      (stage (t+d)).count z < (stage t).count x) :
    (stage (t+d)).count y = (stage t).count x := by
  let v := (stage t).count x
  have fresh := fresh_peak high top
  have born := count_occurs t x v (by dsimp [v]; omega) rfl
  have lo := count_growth born (by omega : t+1 ≤ t+d)
  have init := List.count_pos_iff.mpr born
  have cap := few_sources others
  have budget := record_count (v := v) fresh born d hd
  have avoid {n : ℕ} (hn : n ≤ t+d+1) : (stage n).count v ≠ d+1 := by
    intro eq
    exact miss (List.mem_toFinset.mp (support_mono (by omega : n+1 ≤ t+1+(d+1))
      (List.mem_toFinset.mpr (count_occurs n v (d+1) (by omega) eq))))
  have now := avoid (by omega : t+d ≤ t+d+1)
  have later := avoid (by omega : t+d+1 ≤ t+d+1)
  have present := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
    (List.mem_toFinset.mpr born))
  have pos : 0 < ((stage (t+d)).toFinset.filter fun z => (stage (t+d)).count z = v).card := by
    rw [stage_count, report_count, if_pos present] at later
    change (∑ j ∈ range (t+d), ((stage j).toFinset.filter fun z => (stage j).count z = v).card) ≤ 2 at cap
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have hx := List.count_pos_iff.mp (by omega : 0 < (stage t).count x)
  have grow := count_growth hx (Nat.le_add_right t d)
  have neq : z ≠ x := by
    intro eq
    rw [eq] at he
    dsimp [v] at he
    omega
  by_cases e : z = y
  · exact e ▸ he
  · exact False.elim ((others z (List.mem_toFinset.mp hz) neq e).ne he)

/-- In a window of length W ending with at most two labels above or at
the starting record, the prefix two stages later contains all but at most
one of the integers from 1 through W+1. -/
theorem one_hole {t W x y : ℕ}
    (high : 4 < (stage t).count x)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x)
    (others : ∀ z ∈ stage (t+W), z ≠ x → z ≠ y →
      (stage (t+W)).count z < (stage t).count x) :
    ((Icc 1 (W+1)).filter fun m => m ∉ stage (t+W+2)).card ≤ 1 := by
  have encode (m : ℕ) (hm : m ∈ (Icc 1 (W+1)).filter fun k => k ∉ stage (t+W+2)) :
      (stage (t+(m-1))).count y = (stage t).count x := by
    obtain ⟨hm, miss⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    have notone : m ≠ 1 := by
      rintro rfl
      have early : 1 ∈ stage 1 := by decide
      exact miss (List.mem_toFinset.mp (support_mono (by omega : 1 ≤ t+W+2)
        (List.mem_toFinset.mpr early)))
    have no : m-1+1 ∉ stage (t+1+(m-1+1)) := by
      rw [Nat.sub_add_cancel lo]
      intro appeared
      exact miss (List.mem_toFinset.mp (support_mono (by omega : t+1+m ≤ t+W+2)
        (List.mem_toFinset.mpr appeared)))
    apply shadow (by omega : 0 < m-1) no high top
    intro z hz nx ny
    have le : t+(m-1) ≤ t+W := by omega
    exact (count_mono le z).trans_lt (others z
      (List.mem_toFinset.mp (support_mono le (List.mem_toFinset.mpr hz))) nx ny)
  apply card_le_one.mpr
  intro m hm n hn
  have em := encode m hm
  have en := encode n hn
  have lo := (mem_Icc.mp (mem_filter.mp hm).1).1
  have lo' := (mem_Icc.mp (mem_filter.mp hn).1).1
  rcases le_total (t+(m-1)) (t+(n-1)) with h | h
  · have := count_growth (List.count_pos_iff.mp (by omega : 0 < (stage (t+(m-1))).count y)) h
    omega
  · have := count_growth (List.count_pos_iff.mp (by omega : 0 < (stage (t+(n-1))).count y)) h
    omega

/-- The first hypothesis alone already limits the complement of the
infinite sequence to at most one positive integer. -/
theorem at_most_one_missing (windows : H1) :
    Set.Subsingleton {m : ℕ | 0 < m ∧ ∀ n, m ∉ stage n} := by
  intro m hm n hn
  obtain ⟨pm,am⟩ := hm
  obtain ⟨pn,an⟩ := hn
  obtain ⟨t,x,y,_,high,top,small⟩ := windows (m+n)
  have bound := one_hole high top small
  exact card_le_one.mp bound m
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨pm, by omega⟩, am _⟩) n
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨pn, by omega⟩, an _⟩)

/-- In a window which excludes a third contender, two specified labels
must copy one another with a fixed time lag if d+1 is missing. -/
lemma copied_block {d K t x y : ℕ} (hd : 0 < d) (miss : ∀ n, d+1 ∉ stage n)
    (high : 4 < (stage t).count x)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x)
    (others : ∀ z ∈ stage (t+K+d), z ≠ x → z ≠ y →
      (stage (t+K+d)).count z < (stage t).count x) :
    ∀ i ≤ K, (stage (t+i+d)).count y = (stage (t+i)).count x := by
  intro i hi
  induction i with
  | zero => exact shadow hd (miss _) high top (by
      intro z hz neq ne'
      have hj : t+d ≤ t+K+d := by omega
      have hz' := List.mem_toFinset.mp (support_mono hj (List.mem_toFinset.mpr hz))
      exact (count_mono hj z).trans_lt (others z hz' neq ne'))
  | succ i ih =>
    have last := ih (by omega)
    have htx := count_mono (Nat.le_add_right t (i+1)) x
    have out {s : ℕ} (hs : s ≤ t+K+d) (z : ℕ) (hz : z ∈ stage s)
        (nx : z ≠ x) (ny : z ≠ y) :
        (stage s).count z < (stage (t+(i+1))).count x := by
      have hz' := List.mem_toFinset.mp (support_mono hs (List.mem_toFinset.mpr hz))
      exact (count_mono hs z).trans_lt ((others z hz' nx ny).trans_le htx)
    apply shadow hd (miss _) (high.trans_le htx)
    · intro z hz
      by_cases nx : z = x
      · rw [nx]
      by_cases ny : z = y
      · rw [ny]
        exact (count_mono (by omega : t+(i+1) ≤ t+i+d) y).trans
          (last.trans_le (count_mono (by omega : t+i ≤ t+(i+1)) x))
      · exact (out (by omega) z hz nx ny).le
    · exact out (by omega)

/-- All values except possibly that of x are at most v. The value v
itself is attained by y, so it is the second order statistic. -/
lemma runner_eq {s x y v : ℕ} (high : v ≤ (stage s).count x) (pos : 0 < v)
    (ne : x ≠ y) (eq : (stage s).count y = v)
    (low : ∀ z ∈ stage s, z ≠ x → z ≠ y → (stage s).count z < v) :
    ((stage s).toFinset.sup fun a => ((stage s).toFinset.erase a).sup fun b =>
      min ((stage s).count a) ((stage s).count b)) = v := by
  have small (z : ℕ) (hz : z ∈ stage s) (hx : z ≠ x) : (stage s).count z ≤ v := by
    by_cases hy : z = y
    · exact hy.symm ▸ eq.le
    · exact (low z hz hx hy).le
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    apply Finset.sup_le
    intro b hb
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    by_cases ax : a = x
    · exact (min_le_right _ _).trans (small b (List.mem_toFinset.mp hb) (by simpa [ax] using hne))
    · exact (min_le_left _ _).trans (small a (List.mem_toFinset.mp ha) ax)
  · have hx := List.mem_toFinset.mpr (List.count_pos_iff.mp (pos.trans_le high))
    have hy := List.mem_toFinset.mpr (List.count_pos_iff.mp (pos.trans_le eq.ge))
    refine le_trans ?_ (le_sup (f := fun z => ((stage s).toFinset.erase z).sup
      (fun w => min ((stage s).count z) ((stage s).count w))) hx)
    exact (le_min high eq.ge).trans (le_sup (f := fun w =>
      min ((stage s).count x) ((stage s).count w)) (mem_erase.mpr ⟨Ne.symm ne,hy⟩))

/-- A missing value forces a consecutive run of exact matches between
the top two order statistics with a fixed delay. -/
theorem copied_ranks {d K t x y : ℕ} (hd : 0 < d) (miss : ∀ n, d+1 ∉ stage n)
    (ne : x ≠ y) (high : 4 < (stage t).count x)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x)
    (others : ∀ z ∈ stage (t+K+d), z ≠ x → z ≠ y →
      (stage (t+K+d)).count z < (stage t).count x) :
    let peak (j : ℕ) := (stage j).toFinset.sup fun z => (stage j).count z
    let runner (j : ℕ) := (stage j).toFinset.sup fun z =>
      ((stage j).toFinset.erase z).sup fun w => min ((stage j).count z) ((stage j).count w)
    ∀ i ≤ K, peak (t+i) = runner (t+i+d) := by
  dsimp only
  intro i hi
  have eq := copied_block hd miss high top others i hi
  have high' := high.trans_le (count_mono (Nat.le_add_right t i) x)
  have rest {s : ℕ} (hs : s ≤ t+K+d) (z : ℕ) (hz : z ∈ stage s) (h1 : z ≠ x) (h2 : z ≠ y) :
      (stage s).count z < (stage (t+i)).count x := by
    have hz' := List.mem_toFinset.mp (support_mono hs (List.mem_toFinset.mpr hz))
    exact (count_mono hs z).trans_lt
      ((others z hz' h1 h2).trans_le (count_mono (Nat.le_add_right t i) x))
  rw [runner_eq (count_mono (Nat.le_add_right (t+i) d) x) (by omega) ne eq (rest (by omega))]
  apply le_antisymm
  · apply Finset.sup_le
    intro z hz
    by_cases h1 : z = x
    · rw [h1]
    by_cases h2 : z = y
    · rw [h2]
      exact (count_mono (Nat.le_add_right (t+i) d) y).trans eq.le
    · exact (rest (by omega) z (List.mem_toFinset.mp hz) h1 h2).le
  · exact le_sup (f := (stage (t+i)).count)
      (List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055180.main := by
  intro sep anti
  rintro (_|d) hm
  · omega
  by_cases hd : d = 0
  · subst d; exact ⟨1, by decide⟩
  by_contra! miss
  obtain ⟨K,hK⟩ := anti d (by omega)
  obtain ⟨t,x,y,ne,hx,top,low⟩ := sep (K+d)
  rw [← Nat.add_assoc] at low
  obtain ⟨i,hi,bad⟩ := hK t
  exact bad (copied_ranks (by omega) miss ne hx top low i hi)

end OMA.R_oeis_a055180_R3

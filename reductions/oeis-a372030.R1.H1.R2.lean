import OMAReductions.R_oeis_a372030_R1

-- Reduction oeis-a372030.R1.H1.R2 of step oeis-a372030.R1.H1
-- Credit: @sn31122

/-!
# The translate argument for `oeis-a372030.R1.H1`

Suppose (the H1-world) `0 < v`, every `w > v` occurs and `v` does not. Let `u` be the least omitted
value. The effective frontier at time `2k` is
`G k = sInf {m | 0 < m ∧ m occurs ∧ m ∉ terms (k - 1)}`; a *hit* is an even term `a (2i) = G i`.

Proved here (no hypotheses beyond the H1-world):
* `frontier_spec`, `frontier_le_even`, `frontier_mono`: `G k` is a genuine least element,
  `G k ≤ a (2k)`, and `G` is nondecreasing.
* **Lemma A** `frontier_value_is_hit`: every frontier value `G j` is later taken by an even term
  `a (2i)` with `G i = G j` (odd terms overshoot the frontier).
* **Lemma T** `translate_exclusion`: if `w` is omitted and the parent `n` has `w < G n < a n + w`,
  then by blocking `a n + w` occurs before index `2n`, but it is never a frontier value, hence never
  a hit. (The classical translate `y ↦ y + u` of a hit `y = a (2i')` with `G (2i') < y + u` is the
  case `n = 2i'`, `w = u`.)
* **Counting** `window_count`: on every value window `[A, B)`, the hits-or-omitted values and the
  forced translates are disjoint, so their numbers add up to at most `B - A`.

The reduction: `H1` (all values up to 400 occur, a finite computation) forces `u > 400`. On the
transient window `W = [⌈5u/3⌉, 2u)`, `H2` says hits or omitted values fill more than `3/8` of `W`,
and `H3` says forced translates fill at least `5/8` of `W`. Together they exceed `|W|`,
contradicting `window_count`. Numerically (counterfactual greedy with `V` forbidden, `u ≤ 10^6`,
`V = {u}` and many multi-element `V`), the hit density on `W` is about `0.54` (minimum `0.447`
for `u > 200`) and the forced-translate density is about `0.85` (minimum `0.700`).
-/

namespace OMA.R_oeis_a372030_R1_H1_R2

open OMA.S_oeis_a372030

/-! ## Basic infrastructure (copied from `reductions/oeis-a372030.R1.H1.R1.lean`) -/

private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

private lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

private lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

private lemma list_mem_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma choose_set_nonempty (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    ({m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m}).Nonempty := by
  refine ⟨L.foldr max 0 + 1, ?_⟩
  have h1 : 0 < L.foldr max 0 + 1 := by omega
  have h2 : L.foldr max 0 + 1 ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; omega
  have h3 : 0 < op (L.foldr max 0 + 1) (L.getD (n - 1) 0) := by
    unfold op; omega
  have h4 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; unfold op at this; omega
  have h5 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ≠ L.foldr max 0 + 1 := by
    unfold op; omega
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma choose_spec (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    let m := choose L n
    0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
    op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m :=
  Nat.sInf_mem (choose_set_nonempty L n hy)

private lemma choose_min {L : List ℕ} {n v : ℕ} (hy : 0 < L.getD (n - 1) 0)
    (hv_pos : 0 < v) (hv_not : v ∉ L) (hv_lt : v < choose L n) :
    v + L.getD (n - 1) 0 ∈ L := by
  by_contra hnot
  have hmem : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m} := by
    refine ⟨hv_pos, hv_not, ?_, hnot, ?_⟩
    · unfold op; omega
    · unfold op; omega
  have hle : choose L n ≤ v := Nat.sInf_le hmem
  omega

private lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      omega
    · simp [terms]
  | succ k ih =>
    rcases ih with ⟨hpos, hnodup⟩
    have hlen : k < (terms k).length := by rw [terms_length]; omega
    have hy : 0 < (terms k).getD k 0 := hpos _ (getD_mem_of_lt hlen)
    have hspec := choose_spec (terms k) (k + 1) (by simpa using hy)
    rcases hspec with ⟨hm_pos, hm_not, hop_pos, hop_not, hne⟩
    simp only [terms]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxR
      · exact hpos x hxL
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
        rcases hxR with rfl | rfl
        · exact hm_pos
        · simpa using hop_pos
    · rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true]
        exact ⟨fun h => hne (by simpa using h.symm), not_false⟩
      · intro x hxL y hyR heq
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyR
        rcases hyR with rfl | rfl
        · exact hm_not hxL
        · exact hop_not hxL

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [a_eq_terms_getD hn (by omega : n ≤ 2 * n + 1)]
  have hlen : n - 1 < (terms n).length := by rw [terms_length]; omega
  exact (terms_pos_nodup n).1 _ (getD_mem_of_lt hlen)

private lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  let k := max i j
  rw [a_eq_terms_getD hi' (by omega : i ≤ 2 * k + 1),
      a_eq_terms_getD hj' (by omega : j ≤ 2 * k + 1)] at hij
  have hil : i - 1 < (terms k).length := by rw [terms_length]; omega
  have hjl : j - 1 < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hij
  have heq : (⟨i - 1, hil⟩ : Fin (terms k).length) = ⟨j - 1, hjl⟩ :=
    (List.nodup_iff_injective_getElem.mp (terms_pos_nodup k).2) hij
  have hval : i - 1 = j - 1 := congrArg Fin.val heq
  omega

private lemma a_even_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k) = choose (terms (k - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_terms_getD (k := m + 1) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) - 1 = (terms m).length := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma a_recurrence {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) = a (2 * k) + a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_even_eq_choose hk]
  rw [a_eq_terms_getD (n := 2 * (m + 1) + 1) (k := m + 1) (by omega) (by omega)]
  rw [a_eq_terms_getD (n := m + 1) (k := m) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) + 1 - 1 = (terms m).length + 1 := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [op]

private lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ a j = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < 2 * k + 1 := by rw [← terms_length k]; exact hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_terms_getD (n := i + 1) (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨j, hj1, hj2, rfl⟩
    rw [a_eq_terms_getD hj1 hj2]
    exact getD_mem_of_lt (by rw [terms_length]; omega)

private lemma greedy_alternative {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2 * k)) :
    ∃ j, 1 ≤ j ∧ j < 2 * k ∧ (a j = v ∨ a j = v + a k) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
  by_cases hmem : v ∈ terms u
  · obtain ⟨j, hj, hle, he⟩ := mem_terms_iff.mp hmem
    exact ⟨j, hj, by omega, Or.inl he⟩
  have hy := a_eq_terms_getD (n := u + 1) (k := u) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hy
  rw [a_even_eq_choose hk, Nat.add_sub_cancel] at hlt
  have hx := choose_min (L := terms u) (n := u + 1)
    (by rw [Nat.add_sub_cancel, ← hy]; exact a_pos hk) hv hmem hlt
  simp only [Nat.add_sub_cancel, ← hy] at hx
  obtain ⟨j, hj, hle, he⟩ := mem_terms_iff.mp hx
  exact ⟨j, hj, by omega, Or.inr he⟩

/-- `terms` is monotone for membership. -/
private lemma terms_mono {j k x : ℕ} (hjk : j ≤ k) (hx : x ∈ terms j) : x ∈ terms k := by
  obtain ⟨t, ht1, ht2, rfl⟩ := mem_terms_iff.mp hx
  exact mem_terms_iff.mpr ⟨t, ht1, by omega, rfl⟩

/-- An even term is not among the earlier terms. -/
private lemma even_not_mem {k : ℕ} (hk : 1 ≤ k) : a (2 * k) ∉ terms (k - 1) := by
  intro h
  obtain ⟨t, ht1, ht2, he⟩ := mem_terms_iff.mp h
  have := a_injOn (show 1 ≤ t from ht1) (show 1 ≤ 2 * k by omega) he
  omega

/-! ## The effective frontier

In the H1-world (`0 < v`, every `w > v` occurs, `v` omitted), the effective frontier at time `2k` is
`G k = sInf {m | 0 < m ∧ m occurs ∧ m ∉ terms (k - 1)}`, the least occurring value not among
`a 1, ..., a (2k-1)`. -/

/-- The frontier set is nonempty in the H1-world, so `G k` is its least element. -/
theorem frontier_spec {v : ℕ} (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) (k : ℕ) :
    let g := sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (k - 1)}
    0 < g ∧ (∃ n : ℕ, 0 < n ∧ a n = g) ∧ g ∉ terms (k - 1) ∧
      ∀ m : ℕ, 0 < m → (∃ n : ℕ, 0 < n ∧ a n = m) → m < g → m ∈ terms (k - 1) := by
  intro g
  have hne : ({m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (k - 1)}).Nonempty := by
    refine ⟨(terms (k - 1)).foldr max 0 + v + 1, by omega, hcov _ (by omega), fun h => ?_⟩
    have := list_mem_le_foldr_max h
    omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m hm hocc hlt => ?_⟩
  by_contra hnot
  have := Nat.sInf_le (show m ∈ {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (k - 1)}
    from ⟨hm, hocc, hnot⟩)
  exact absurd hlt (not_lt.mpr this)

/-- `G k ≤ a (2k)`: the even term is an occurring value outside `terms (k - 1)`. -/
theorem frontier_le_even {k : ℕ} (hk : 1 ≤ k) :
    sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (k - 1)} ≤ a (2 * k) :=
  Nat.sInf_le ⟨a_pos (by omega), ⟨2 * k, by omega, rfl⟩, even_not_mem hk⟩

/-- The frontier is nondecreasing. -/
theorem frontier_mono {v : ℕ} (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) {j k : ℕ} (hjk : j ≤ k) :
    sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (j - 1)} ≤
      sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (k - 1)} := by
  obtain ⟨h1, h2, h3, -⟩ := frontier_spec hcov k
  exact Nat.sInf_le ⟨h1, h2, fun h => h3 (terms_mono (by omega) h)⟩

/-- **Lemma A** (every frontier value is a hit): in the H1-world, the frontier value `G j` is later
taken by an even term `a (2i)` with `i ≥ j`, at a time when it is still the frontier (`G i = G j`). -/
theorem frontier_value_is_hit {v : ℕ} (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ i : ℕ, j ≤ i ∧
      a (2 * i) = sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (j - 1)} ∧
      sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} =
        sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (j - 1)} := by
  set y := sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (j - 1)} with hy
  obtain ⟨hpos, ⟨t, ht, hat⟩, hnot, -⟩ := frontier_spec hcov j
  have ht2 : 2 * j ≤ t := by
    by_contra hlt
    exact hnot (mem_terms_iff.mpr ⟨t, ht, by omega, hat⟩)
  set i := t / 2 with hi
  have hji : j ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hGi_le : sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} ≤ y := by
    refine Nat.sInf_le ⟨hpos, ⟨t, ht, hat⟩, fun h => ?_⟩
    obtain ⟨s, hs1, hs2, hse⟩ := mem_terms_iff.mp h
    have := a_injOn (show 1 ≤ s from hs1) (show 1 ≤ t from ht) (hse.trans hat.symm)
    omega
  have hGi_ge := frontier_mono hcov hji
  have hGi : sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} = y :=
    le_antisymm hGi_le hGi_ge
  have hteven : t = 2 * i := by
    rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · omega
    · have hti : t = 2 * i + 1 := by omega
      have hrec := a_recurrence hi1
      have hle := frontier_le_even hi1
      have hpos' := a_pos hi1
      rw [← hti, hat] at hrec
      omega
  exact ⟨i, hji, by rw [← hteven, hat], hGi⟩

/-- **Lemma T** (translate exclusion), in the general form used here: if `w` is omitted and the
parent `n` has `w < G n < a n + w`, then `a n + w` occurs before index `2n` (blocking), yet it is
never a frontier value, hence never a hit. -/
theorem translate_exclusion {v : ℕ} (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w)
    {w n : ℕ} (hn : 1 ≤ n) (hw : 0 < w) (hwo : ∀ j : ℕ, 0 < j → a j ≠ w)
    (hwG : w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)})
    (hGy : sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < a n + w) :
    (∃ j : ℕ, 0 < j ∧ a j = a n + w) ∧
      ∀ i : ℕ, 1 ≤ i →
        sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (i - 1)} ≠ a n + w := by
  have hlt : w < a (2 * n) := lt_of_lt_of_le hwG (frontier_le_even hn)
  obtain ⟨j, hj1, hj2, hj⟩ := greedy_alternative hn (by omega) hlt
  have hjv : a j = a n + w := by
    rcases hj with h | h
    · exact absurd h (hwo j (by omega))
    · omega
  refine ⟨⟨j, by omega, hjv⟩, fun i hi hGi => ?_⟩
  by_cases hin : i ≤ n
  · have := frontier_mono hcov hin
    omega
  · obtain ⟨-, -, hnot, -⟩ := frontier_spec hcov i
    exact hnot (by rw [hGi]; exact mem_terms_iff.mpr ⟨j, hj1, by omega, hjv⟩)

/-- **Counting**: on any value window `[A, B)`, the hits-or-omitted values and the forced translates
are disjoint, so their counts add up to at most `B - A`. -/
theorem window_count {v : ℕ} (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) (A B : ℕ) :
    ({y : ℕ | A ≤ y ∧ y < B ∧
        ((∃ i : ℕ, 1 ≤ i ∧ a (2 * i) = y ∧
          sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} = y) ∨
         ∀ n : ℕ, 0 < n → a n ≠ y)} : Set ℕ).ncard +
    ({y : ℕ | A ≤ y ∧ y < B ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard ≤ B - A := by
  set S₁ := ({y : ℕ | A ≤ y ∧ y < B ∧
        ((∃ i : ℕ, 1 ≤ i ∧ a (2 * i) = y ∧
          sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} = y) ∨
         ∀ n : ℕ, 0 < n → a n ≠ y)} : Set ℕ) with hS₁
  set S₂ := ({y : ℕ | A ≤ y ∧ y < B ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ) with hS₂
  have hsub₁ : S₁ ⊆ Set.Ico A B := fun y hy => ⟨hy.1, hy.2.1⟩
  have hsub₂ : S₂ ⊆ Set.Ico A B := fun y hy => ⟨hy.1, hy.2.1⟩
  have hfin : (Set.Ico A B).Finite := Set.finite_Ico A B
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨-, -, hy₁⟩ ⟨-, -, w, n, hn, hw, hwo, hwG, hGy, rfl⟩
    obtain ⟨hocc, hnf⟩ := translate_exclusion hcov hn hw hwo hwG hGy
    rcases hy₁ with ⟨i, hi, -, hGi⟩ | hom
    · exact hnf i hi hGi
    · obtain ⟨j, hj, hje⟩ := hocc
      exact hom j hj hje
  have hcard : (S₁ ∪ S₂).ncard = S₁.ncard + S₂.ncard :=
    Set.ncard_union_eq hdisj (hfin.subset hsub₁) (hfin.subset hsub₂)
  have hle : (S₁ ∪ S₂).ncard ≤ (Set.Ico A B).ncard :=
    Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) hfin
  have hIco : (Set.Ico A B).ncard = B - A := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
  omega

/-! ## The hypotheses

Throughout, the H1-world is: `0 < v`, every `w > v` occurs, `v` never occurs; `u` is the least
omitted value; `G k` is the effective frontier above. The transient window is
`W = [⌈5u/3⌉, 2u)` (in Lean `(5 * u + 2) / 3 ≤ y ∧ y < 2 * u`), of size `2u - ⌈5u/3⌉`. -/

/-- Small values occur: every positive integer up to 400 is a term (a finite computation). -/
def H1 : Prop := ∀ x : ℕ, 0 < x → x ≤ 400 → ∃ n : ℕ, 0 < n ∧ a n = x

/-- Hit density on the transient window: in the H1-world with least omitted value `u > 400`,
more than 3/8 of `W` are hits (`a (2i) = G i = y`) or omitted values. -/
def H2 : Prop :=
  ∀ v u : ℕ, 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    3 * (2 * u - (5 * u + 2) / 3) <
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ((∃ i : ℕ, 1 ≤ i ∧ a (2 * i) = y ∧
          sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} = y) ∨
         ∀ n : ℕ, 0 < n → a n ≠ y)} : Set ℕ).ncard

/-- Forced-translate density on the transient window: in the H1-world with least omitted value
`u > 400`, at least 5/8 of `W` are forced translates `y = a n + w` (`w` omitted, `w < G n < y`). -/
def H3 : Prop :=
  ∀ v u : ℕ, 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    5 * (2 * u - (5 * u + 2) / 3) ≤
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a372030_R1.H1 := by
  intro hsmall hhit hforced v hv hcov
  by_contra hmiss
  have hvo : ∀ n : ℕ, 0 < n → a n ≠ v := fun n hn he => hmiss ⟨n, hn, he⟩
  have hex : ∃ w : ℕ, 0 < w ∧ ∀ n : ℕ, 0 < n → a n ≠ w := ⟨v, hv, hvo⟩
  classical
  obtain ⟨hu0, huo⟩ := Nat.find_spec hex
  have humin : ∀ w : ℕ, 0 < w → w < Nat.find hex → ∃ n : ℕ, 0 < n ∧ a n = w := by
    intro w hw hlt
    by_contra h
    push Not at h
    exact Nat.find_min hex hlt ⟨hw, h⟩
  have hu400 : 400 < Nat.find hex := by
    by_contra hle
    obtain ⟨n, hn, he⟩ := hsmall _ hu0 (by omega)
    exact huo n hn he
  have e2 := hhit v _ hv hcov hvo hu0 huo humin hu400
  have e3 := hforced v _ hv hcov hvo hu0 huo humin hu400
  have hc := window_count hcov ((5 * Nat.find hex + 2) / 3) (2 * Nat.find hex)
  omega

end OMA.R_oeis_a372030_R1_H1_R2

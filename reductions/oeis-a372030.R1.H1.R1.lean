import OMAReductions.R_oeis_a372030_R1

-- Reduction oeis-a372030.R1.H1.R1 of step oeis-a372030.R1.H1
-- Credit: @sn31122

/-!
# Reduction of `oeis-a372030.R1.H1`: frontier crossing and above-frontier non-occupancy

In `OMA.R_oeis_a372030_R1.H1`, we wish to refute that there exists `v > 0` such that every
integer strictly above `v` occurs in `a`, while `v` itself is omitted.

For each `k ≥ 1`, the frontier above `v` at time `2*k` is the least `m > v` not in `terms (k - 1)`.
This file proves the basic frontier infrastructure and an unconditional asymptotic theorem
(`parent_ratio_frontier`): for every `v` and every `N ≥ 1`, there exist arbitrarily late `k`
with `(N - 1) * frontier(v, k) ≤ N * a k` (i.e. `limsup a k / frontier(v, k) ≥ 1`).

The remaining gap to refute `v ∉ range a` splits into two hypotheses:
* `H1`: under full coverage above `v` and omission of `v`, arbitrarily late parents reach within
  additive distance `v` of the frontier (`frontier(v, k) ≤ a k + v`).
* `H2`: once parents reach within `v` of the frontier arbitrarily late, `a k + v` cannot always
  already occur in `terms (k - 1)`.
-/

namespace OMA.R_oeis_a372030_R1_H1_R1

open OMA.S_oeis_a372030

lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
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

lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

lemma a_one : a 1 = 1 := by
  rw [a_eq_terms_getD (k := 0) (by omega) (by omega)]
  rfl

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

lemma terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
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

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [a_eq_terms_getD hn (by omega : n ≤ 2 * n + 1)]
  have hlen : n - 1 < (terms n).length := by rw [terms_length]; omega
  exact (terms_pos_nodup n).1 _ (getD_mem_of_lt hlen)

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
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

lemma a_even_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k) = choose (terms (k - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_terms_getD (k := m + 1) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) - 1 = (terms m).length := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma a_recurrence {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) = a (2 * k) + a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_even_eq_choose hk]
  rw [a_eq_terms_getD (n := 2 * (m + 1) + 1) (k := m + 1) (by omega) (by omega)]
  rw [a_eq_terms_getD (n := m + 1) (k := m) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) + 1 - 1 = (terms m).length + 1 := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [op]

lemma mem_terms_iff {k x : ℕ} :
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

lemma eventually_large (B : ℕ) : ∃ K ≥ 1, ∀ n ≥ K, B ≤ a n := by
  have hfin : ({n : ℕ | 1 ≤ n ∧ a n < B}).Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iio B).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact fun i hi j hj => a_injOn hi.1 hj.1
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K + 1, by omega, fun n hn => ?_⟩
  by_contra! h
  have := hK (show n ∈ {n : ℕ | 1 ≤ n ∧ a n < B} from ⟨by omega, h⟩)
  omega

lemma greedy_alternative {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2 * k)) :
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

lemma blocked_before {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2 * k))
    (hmiss : ∀ n, 1 ≤ n → a n ≠ v) :
    ∃ j, 1 ≤ j ∧ j < 2 * k ∧ a j = v + a k := by
  obtain ⟨j, hj, hl, he⟩ := greedy_alternative hk hv hlt
  exact ⟨j, hj, hl, he.resolve_left (hmiss j hj)⟩

/-- For any `v` and `k`, there exists a least integer above `v` absent from `terms (k - 1)`. -/
lemma frontier_exists (v k : ℕ) :
    ∃ m : ℕ, v < m ∧ m ∉ terms (k - 1) ∧ ∀ m' : ℕ, v < m' → m' < m → m' ∈ terms (k - 1) := by
  classical
  have hex : ∃ m : ℕ, v < m ∧ m ∉ terms (k - 1) := by
    refine ⟨(terms (k - 1)).foldr max 0 + v + 1, by omega, fun hm => ?_⟩
    have := list_mem_le_foldr_max hm
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m' hm' hlt => ?_⟩
  by_contra hnot
  exact Nat.find_min hex hlt ⟨hm', hnot⟩

lemma frontier_mono {v k₁ k₂ m₁ m₂ : ℕ} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hm₂ : v < m₂) (hmin₁ : ∀ m' : ℕ, v < m' → m' < m₁ → m' ∈ terms (k₁ - 1))
    (hnot₂ : m₂ ∉ terms (k₂ - 1)) : m₁ ≤ m₂ := by
  by_contra! hlt
  have hmem₁ := hmin₁ m₂ hm₂ hlt
  obtain ⟨j, hj1, hj2, he⟩ := mem_terms_iff.mp hmem₁
  exact hnot₂ (mem_terms_iff.mpr ⟨j, hj1, by omega, he⟩)

lemma frontier_le_two_mul_add {v k m : ℕ} (hk : 1 ≤ k) (hmv : v < m)
    (hmin : ∀ m' : ℕ, v < m' → m' < m → m' ∈ terms (k - 1)) : m ≤ 2 * k + v := by
  have hsub : Finset.Ioo v m ⊆ (terms (k - 1)).toFinset := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    exact List.mem_toFinset.mpr (hmin x hx.1 hx.2)
  have hcard : (Finset.Ioo v m).card ≤ (terms (k - 1)).toFinset.card := Finset.card_le_card hsub
  have hlen : (terms (k - 1)).toFinset.card ≤ 2 * k - 1 := by
    have h1 := List.toFinset_card_le (terms (k - 1))
    rw [terms_length] at h1
    omega
  rw [Nat.card_Ioo] at hcard
  omega

/-- Above a finite threshold, every positive value `≤ v` that ever occurs is already in
`terms (k - 1)`, and every omitted positive value `≤ v` is blocked at `a k`. -/
theorem stabilization_below (v : ℕ) :
    ∃ K ≥ 1, ∀ k ≥ K,
      (∀ x : ℕ, 0 < x → x ≤ v → (∃ n : ℕ, 0 < n ∧ a n = x) → x ∈ terms (k - 1)) ∧
      (∀ w : ℕ, 0 < w → w ≤ v → (∀ n : ℕ, 0 < n → a n ≠ w) → w + a k ∈ terms (k - 1)) := by
  classical
  let thr (x : ℕ) : ℕ :=
    if hx : 0 < x then
      if h : ∃ n : ℕ, 0 < n ∧ a n = x then Nat.find h + 1
      else Classical.choose (OMA.R_oeis_a372030_R1.blocking hx (by
        rintro ⟨n, hn, rfl⟩
        exact h ⟨n, hn, rfl⟩)) + 1
    else 0
  refine ⟨max 1 ((Finset.range (v + 1)).sup thr), le_max_left .., fun k hk => ⟨?_, ?_⟩⟩
  · intro x hx hxv hocc
    have hle : thr x ≤ k :=
      (Finset.le_sup (f := thr) (Finset.mem_range.mpr (by omega))).trans ((le_max_right ..).trans hk)
    simp only [thr, dif_pos hx, dif_pos hocc] at hle
    obtain ⟨hn, he⟩ := Nat.find_spec hocc
    exact mem_terms_iff.mpr ⟨Nat.find hocc, hn, by omega, he⟩
  · intro w hw hwv hmiss
    have hocc : ¬ ∃ n : ℕ, 0 < n ∧ a n = w := fun ⟨n, hn, he⟩ => hmiss n hn he
    have hle : thr w ≤ k :=
      (Finset.le_sup (f := thr) (Finset.mem_range.mpr (by omega))).trans ((le_max_right ..).trans hk)
    simp only [thr, dif_pos hw, dif_neg hocc] at hle
    have hspec := Classical.choose_spec (OMA.R_oeis_a372030_R1.blocking hw (by
      rintro ⟨n, hn, rfl⟩
      exact hocc ⟨n, hn, rfl⟩))
    have hk1 : 1 ≤ k := (le_max_left ..).trans hk
    have hres := hspec (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1] at hres

/-- Eventually `a (2 * k)` is at least the frontier above `v` at time `2 * k`. -/
theorem frontier_le_even (v : ℕ) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ m : ℕ, v < m →
      (∀ m' : ℕ, v < m' → m' < m → m' ∈ terms (k - 1)) → m ≤ a (2 * k) := by
  obtain ⟨K, hK, hstab⟩ := stabilization_below v
  refine ⟨K, hK, fun k hk m hmv hmin => ?_⟩
  have hk1 : 1 ≤ k := hK.trans hk
  by_contra! hlt
  have hmem : a (2 * k) ∈ terms (k - 1) := by
    by_cases hv : a (2 * k) ≤ v
    · exact (hstab k hk).1 (a (2 * k)) (a_pos (by omega)) hv ⟨2 * k, by omega, rfl⟩
    · exact hmin (a (2 * k)) (by omega) hlt
  obtain ⟨j, hj1, hj2, he⟩ := mem_terms_iff.mp hmem
  have hinj := a_injOn hj1 (show 1 ≤ 2 * k by omega) he
  omega

/-- If every value above `v` occurs, then arbitrarily late even terms equal the frontier above `v`. -/
theorem frontier_hits_even (v : ℕ) (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) :
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ v < a (2 * k) ∧ a (2 * k) ∉ terms (k - 1) ∧
      ∀ m' : ℕ, v < m' → m' < a (2 * k) → m' ∈ terms (k - 1) := by
  obtain ⟨K₀, hK₀, heven⟩ := frontier_le_even v
  intro K
  let l := max K K₀
  have hl1 : 1 ≤ l := hK₀.trans (le_max_right ..)
  obtain ⟨m, hmv, hmnot, hmin⟩ := frontier_exists v l
  obtain ⟨i, hi, him⟩ := hcov m hmv
  have h2l : 2 * l ≤ i := by
    by_contra! hlt
    exact hmnot (mem_terms_iff.mpr ⟨i, hi, by omega, him⟩)
  let k := i / 2
  have hkl : l ≤ k := by dsimp [k]; omega
  have hk0 : K₀ ≤ k := (le_max_right ..).trans hkl
  have hk1 : 1 ≤ k := hK₀.trans hk0
  obtain ⟨m', hm'v, hm'not, hm'min⟩ := frontier_exists v k
  have hmm' : m ≤ m' := frontier_mono hl1 hkl hm'v hmin hm'not
  have hm'e : m' ≤ a (2 * k) := heven k hk0 m' hm'v hm'min
  have hi_even : i = 2 * k := by
    rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
    · omega
    · have hkt : k = t := by dsimp [k]; omega
      have hrec := a_recurrence (k := k) hk1
      have hpos := a_pos hk1
      have hlt : m < a (2 * k + 1) := by omega
      rw [show 2 * k + 1 = i by omega, him] at hlt
      omega
  have ha2k : a (2 * k) = m := by rw [← hi_even, him]
  have hm_eq : m' = m := by omega
  refine ⟨k, (le_max_left ..).trans hkl, hk1, ?_, ?_, ?_⟩
  · rw [ha2k]; exact hmv
  · rw [ha2k]; subst hm_eq; exact hm'not
  · rw [ha2k, ← hm_eq]; exact hm'min

/-- If every value above `v` occurs, the frontier above `v` tends to infinity. -/
theorem frontier_diverges (v B : ℕ) (hcov : ∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ m : ℕ, v < m → m ∉ terms (k - 1) → B ≤ m := by
  classical
  let idx (w : ℕ) : ℕ := if h : ∃ n : ℕ, 0 < n ∧ a n = w then Nat.find h else 0
  refine ⟨max 1 ((Finset.Ioc v B).sup idx + 1), le_max_left .., fun k hk m hmv hmnot => ?_⟩
  by_contra! hlt
  have hmem : m ∈ Finset.Ioc v B := Finset.mem_Ioc.mpr ⟨hmv, by omega⟩
  have hle : idx m ≤ (Finset.Ioc v B).sup idx := Finset.le_sup hmem
  have hsup : (Finset.Ioc v B).sup idx + 1 ≤ k := (le_max_right 1 _).trans hk
  have hex := hcov m hmv
  have hfind : Nat.find hex = idx m := by simp only [idx, dif_pos hex]
  obtain ⟨hn, he⟩ := Nat.find_spec hex
  have hk' : Nat.find hex + 1 ≤ k := by omega
  exact hmnot (mem_terms_iff.mpr ⟨Nat.find hex, hn, by omega, he⟩)

private lemma clipped_sum_lower {g : ℕ → ℕ} (hg : Function.Injective g) (n : ℕ) :
    n * n ≤ 2 * (∑ i ∈ Finset.range n, min (g i) n) + n := by
  have minsum (s : Finset ℕ) (h : s.card ≤ n) :
      s.card * s.card ≤ 2 * (∑ x ∈ s, min x n) + s.card := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert x s hx ih =>
      have hn : x ∉ s := fun h => (Nat.lt_irrefl x) (hx x h)
      have hc : s.card ≤ x := by
        have hs : s ⊆ Finset.range x := fun y hy => Finset.mem_range.mpr (hx y hy)
        simpa using Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hn] at h ⊢
      rw [Finset.sum_insert hn]
      have hs : s.card ≤ n := by omega
      have hm := le_min hc hs
      have := ih hs
      nlinarith
  have hc : ((Finset.range n).image g).card = n := by
    simp [Finset.card_image_of_injective _ hg]
  simpa [hc, Finset.sum_image hg.injOn] using minsum ((Finset.range n).image g) hc.le

private lemma envelope_obstruction {g : ℕ → ℕ} (hg : Function.Injective g) (D : ℕ)
    (hu : ∀ n, 50 * g n ≤ 63 * n + D)
    (hr : ∀ k, g (2 * k) + g k ≤ g (2 * k + 1) + D) : False := by
  let E := 52 * D + 130
  let m := 10 * E + 1000
  let S (k : ℕ) := ∑ i ∈ Finset.range k, min (g i) (20 * m)
  let P (k : ℕ) := ∑ i ∈ Finset.range k, g i
  have upper (k : ℕ) : 50 * (S (2 * k) + P k) + 126 * k + 130 * m * (k - 9 * m)
      ≤ 126 * (k * k) + E * k := by
    induction k with
    | zero => simp [S, P]
    | succ k ih =>
      have he : S (2 * (k + 1)) = S (2 * k) + min (g (2 * k)) (20 * m) + min (g (2 * k + 1)) (20 * m) := by
        dsimp [S]
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have he' : P (k + 1) = P k + g k := Finset.sum_range_succ _ _
      rw [he, he']
      have hodd := hu (2 * k + 1)
      have hrec := hr k
      have heven := min_le_left (g (2 * k)) (20 * m)
      by_cases h : k < 9 * m
      · have ho := min_le_left (g (2 * k + 1)) (20 * m)
        have h0 : k - 9 * m = 0 := by omega
        have h1 : k + 1 - 9 * m = 0 := Nat.sub_eq_zero_of_le h
        rw [h0, mul_zero, add_zero] at ih
        rw [h1, mul_zero, add_zero]
        dsimp [E] at ih ⊢
        nlinarith only [ih, hodd, hrec, heven, ho]
      · have ho := min_le_right (g (2 * k + 1)) (20 * m)
        have heq : k + 1 - 9 * m = (k - 9 * m) + 1 := by omega
        rw [heq]
        have hk : 1130 * m ≤ 126 * k := by omega
        dsimp [E] at ih ⊢
        nlinarith only [ih, hodd, hrec, heven, ho, hk]
  have h1 : (20 * m) * (20 * m) ≤ 2 * S (20 * m) + 20 * m := clipped_sum_lower hg _
  have hle : (∑ i ∈ Finset.range (10 * m), min (g i) (10 * m)) ≤ P (10 * m) :=
    Finset.sum_le_sum (fun _ _ => min_le_left _ _)
  have h2 := clipped_sum_lower hg (10 * m)
  have h3 := upper (10 * m)
  rw [show 2 * (10 * m) = 20 * m by omega, show 10 * m - 9 * m = m by omega] at h3
  have hf : 30 * m * m ≤ 10 * E * m := by nlinarith only [h1, h2, hle, h3]
  dsimp [m] at hf
  nlinarith

/-- Unconditionally, `a n` exceeds `1.26 * n + C` arbitrarily late. -/
theorem envelope_lower_bound (D K : ℕ) : ∃ n ≥ K, 1 ≤ n ∧ 63 * n + D < 50 * a n := by
  by_contra! h
  let g (n : ℕ) : ℕ := if n = 0 then 0 else a n
  have hg : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    split_ifs at hij with hi hj hj
    · omega
    · have := a_pos (show 1 ≤ j by omega); omega
    · have := a_pos (show 1 ≤ i by omega); omega
    · exact a_injOn (show 1 ≤ i by omega) (show 1 ≤ j by omega) hij
  let C := D + 50 * (Finset.range (K + 1)).sup a + 100
  have hu : ∀ n, 50 * g n ≤ 63 * n + C := by
    intro n
    dsimp [g]
    split_ifs with hn
    · omega
    · by_cases hkn : K ≤ n
      · have := h n hkn (by omega); omega
      · have := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : n < K + 1))
        dsimp [C]; omega
  have hr : ∀ k, g (2 * k) + g k ≤ g (2 * k + 1) + C := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [g, a_one]
    · have := a_recurrence (k := k) (by omega)
      dsimp [g]
      have h1 : 2 * k ≠ 0 := by omega
      rw [if_neg h1, if_neg hk]
      omega
  exact envelope_obstruction hg C hu hr

private lemma sum_two_pow_ico (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (2 : ℝ) ^ j = (2 : ℝ) ^ b - (2 : ℝ) ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega), pow_succ]
    ring

private lemma dyadic_even_sum_le (R d : ℕ) (hR : 2 ≤ R) :
    ∑ j ∈ Finset.Ico R (R + d), (a (2 * (2 ^ j - 1)) : ℝ) ≤ (a (2 ^ (R + d) - 1) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hpow : 4 ≤ 2 ^ (R + d) := by
      have : 2 ^ 2 ≤ 2 ^ (R + d) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hrec := a_recurrence (k := 2 ^ (R + d) - 1) (by omega)
    have hidx : 2 * (2 ^ (R + d) - 1) + 1 = 2 ^ (R + d + 1) - 1 := by
      rw [pow_succ]; omega
    rw [hidx] at hrec
    have hnat : a (2 ^ (R + d) - 1) + a (2 * (2 ^ (R + d) - 1)) = a (2 ^ (R + d + 1) - 1) := by
      omega
    have hcast : (a (2 ^ (R + d) - 1) : ℝ) + (a (2 * (2 ^ (R + d) - 1)) : ℝ) =
        (a (2 ^ (R + d + 1) - 1) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Unconditionally, for every `v` and every `N ≥ 1`, arbitrarily late parents reach at least
`(N - 1) / N` of the frontier above `v`. -/
theorem parent_ratio_frontier (v : ℕ) :
    ∀ N : ℕ, 1 ≤ N → ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧
      ∃ m : ℕ, v < m ∧ m ∉ terms (k - 1) ∧
        (∀ m' : ℕ, v < m' → m' < m → m' ∈ terms (k - 1)) ∧
        (N - 1) * m ≤ N * a k := by
  classical
  intro N hN K
  let F (k : ℕ) : ℕ := Nat.find (frontier_exists v k)
  have hF_spec (k : ℕ) :
      v < F k ∧ F k ∉ terms (k - 1) ∧ ∀ m' : ℕ, v < m' → m' < F k → m' ∈ terms (k - 1) := by
    have hs := Nat.find_spec (frontier_exists v k)
    exact hs
  obtain ⟨K0, hK0, heven⟩ := frontier_le_even v
  let M0 := max K K0 + v + 2
  have hM0_K : K ≤ M0 := by dsimp [M0]; omega
  have hM0_K0 : K0 ≤ M0 := by dsimp [M0]; omega
  have hM0_1 : 1 ≤ M0 := by dsimp [M0]; omega
  by_cases hlow : ∃ k : ℕ, M0 ≤ k ∧ F k ≤ k - M0
  · obtain ⟨k, hMk, hFk⟩ := hlow
    have hnot : ¬ ∀ j ∈ Finset.Icc M0 k, a j < F j := by
      intro hall
      have hsub : (Finset.Icc M0 k).image a ⊆ Finset.range (F k) := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_Icc] at hj
        have hFj := hall j (Finset.mem_Icc.mpr hj)
        have hmono : F j ≤ F k :=
          frontier_mono (hM0_1.trans hj.1) hj.2 (hF_spec k).1
            (hF_spec j).2.2 (hF_spec k).2.1
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn a ↑(Finset.Icc M0 k) := by
        intro i hi j hj he
        rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
        exact a_injOn (hM0_1.trans hi.1) (hM0_1.trans hj.1) he
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range] at hcard
      omega
    push Not at hnot
    obtain ⟨j, hj, hFj⟩ := hnot
    rw [Finset.mem_Icc] at hj
    refine ⟨j, hM0_K.trans hj.1, hM0_1.trans hj.1, F j, (hF_spec j).1, (hF_spec j).2.1,
      (hF_spec j).2.2, ?_⟩
    have : (N - 1) * F j ≤ N * F j := Nat.mul_le_mul_right _ (by omega)
    exact this.trans (Nat.mul_le_mul_left _ hFj)
  · push Not at hlow
    let R0 := 2 * M0 + v + 2
    have hR0_2 : 2 ≤ R0 := by dsimp [R0]; omega
    let q : ℕ → ℝ := fun r => (F (2 ^ r - 1) : ℝ) / (2 : ℝ) ^ r
    have hq_bounds (r : ℕ) (hr : R0 ≤ r) : (1 / 2 : ℝ) ≤ q r ∧ q r ≤ 3 := by
      have h2r : R0 < 2 ^ r := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hr)
      have hkM : M0 ≤ 2 ^ r - 1 := by dsimp [R0] at h2r; omega
      have hFl := hlow (2 ^ r - 1) hkM
      have hFu := frontier_le_two_mul_add (by omega : 1 ≤ 2 ^ r - 1) (hF_spec (2 ^ r - 1)).1
        (hF_spec (2 ^ r - 1)).2.2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hhalf : (2 : ℝ) ^ r ≤ 2 * (F (2 ^ r - 1) : ℝ) := by
        have hnat : 2 ^ r ≤ 2 * F (2 ^ r - 1) := by dsimp [R0] at h2r; omega
        exact_mod_cast hnat
      have hthree : (F (2 ^ r - 1) : ℝ) ≤ 3 * (2 : ℝ) ^ r := by
        have hnat : F (2 ^ r - 1) ≤ 3 * 2 ^ r := by dsimp [R0] at h2r; omega
        exact_mod_cast hnat
      dsimp [q]
      constructor
      · rw [le_div_iff₀ hpow_pos]; linarith
      · rw [div_le_iff₀ hpow_pos]; linarith
    let S : ℕ → ℝ := fun R => sInf (q '' Set.Ici R)
    have hS_ne (R : ℕ) : (q '' Set.Ici R).Nonempty := ⟨q R, R, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hS_bdd (R : ℕ) : BddBelow (q '' Set.Ici R) :=
      ⟨0, fun _ ⟨r, _, he⟩ => he ▸ by dsimp [q]; positivity⟩
    have hS_bounds (R : ℕ) (hR : R0 ≤ R) : (1 / 2 : ℝ) ≤ S R ∧ S R ≤ 3 := by
      constructor
      · apply le_csInf (hS_ne R)
        rintro _ ⟨r, hr, rfl⟩
        exact (hq_bounds r (hR.trans hr)).1
      · exact (csInf_le (hS_bdd R) ⟨R, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (hq_bounds R hR).2
    let L : ℝ := sSup (S '' Set.Ici R0)
    have hL_ne : (S '' Set.Ici R0).Nonempty := ⟨S R0, R0, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hL_bdd : BddAbove (S '' Set.Ici R0) :=
      ⟨3, fun _ ⟨R, hR, he⟩ => he ▸ (hS_bounds R hR).2⟩
    have hL_bounds : (1 / 2 : ℝ) ≤ L ∧ L ≤ 3 :=
      ⟨(hS_bounds R0 le_rfl).1.trans (le_csSup hL_bdd ⟨R0, Set.mem_Ici.mpr le_rfl, rfl⟩),
        csSup_le hL_ne (fun _ ⟨R, hR, he⟩ => he ▸ (hS_bounds R hR).2)⟩
    let ε : ℝ := 1 / (12 * (N : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    have hLlt : L - ε < L := by linarith
    obtain ⟨_, ⟨R1, hR1, rfl⟩, hSR1⟩ := (lt_csSup_iff hL_bdd hL_ne).mp hLlt
    rw [Set.mem_Ici] at hR1
    have hq_lower (j : ℕ) (hj : R1 ≤ j) : L - ε < q j :=
      hSR1.trans_le (csInf_le (hS_bdd R1) ⟨j, hj, rfl⟩)
    let R2 := R1 + 12 * N + 4
    have hR2 : R1 ≤ R2 := by dsimp [R2]; omega
    have hSR2_lt : S R2 < L + ε :=
      (le_csSup hL_bdd ⟨R2, hR1.trans hR2, rfl⟩).trans_lt (by linarith)
    obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := (csInf_lt_iff (hS_bdd R2) (hS_ne R2)).mp hSR2_lt
    rw [Set.mem_Ici] at hr
    have hR1r : R1 ≤ r := hR2.trans hr
    have hR0r : R0 ≤ r := hR1.trans hR1r
    have hr2 : R0 < 2 ^ r := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hR0r)
    have hkr_M : M0 ≤ 2 ^ r - 1 := by dsimp [R0] at hr2; omega
    have hsum_F : ∑ j ∈ Finset.Ico R1 r, (F (2 ^ j - 1) : ℝ) ≤ (a (2 ^ r - 1) : ℝ) := by
      have hterm : ∑ j ∈ Finset.Ico R1 r, (F (2 ^ j - 1) : ℝ) ≤
          ∑ j ∈ Finset.Ico R1 r, (a (2 * (2 ^ j - 1)) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hj2 : R0 < 2 ^ j := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by decide) (hR1.trans hj.1))
        have hjK0 : K0 ≤ 2 ^ j - 1 := by
          have : M0 ≤ 2 ^ j - 1 := by dsimp [R0] at hj2; omega
          omega
        exact_mod_cast heven (2 ^ j - 1) hjK0 (F (2 ^ j - 1)) (hF_spec _).1 (hF_spec _).2.2
      have hdy := dyadic_even_sum_le R1 (r - R1) (hR0_2.trans hR1)
      rw [Nat.add_sub_cancel' hR1r] at hdy
      exact hterm.trans hdy
    have hsum_low : (L - ε) * ((2 : ℝ) ^ r - (2 : ℝ) ^ R1) ≤ ∑ j ∈ Finset.Ico R1 r, (F (2 ^ j - 1) : ℝ) := by
      rw [← sum_two_pow_ico R1 r hR1r, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hqj := hq_lower j hj.1
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      dsimp [q] at hqj
      rw [lt_div_iff₀ h2j] at hqj
      exact hqj.le
    have ha_low : (L - ε) * ((2 : ℝ) ^ r - (2 : ℝ) ^ R1) ≤ (a (2 ^ r - 1) : ℝ) :=
      hsum_low.trans hsum_F
    have hF_up : (F (2 ^ r - 1) : ℝ) < (L + ε) * (2 : ℝ) ^ r := by
      have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      dsimp [q] at hqr
      rwa [div_lt_iff₀ h2r] at hqr
    have hpow_gap : (2 : ℝ) ^ R1 ≤ ε * (2 : ℝ) ^ r := by
      have hnat1 : 12 * N < 2 ^ (12 * N + 4) :=
        Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
      have hreal1 : 12 * (N : ℝ) ≤ (2 : ℝ) ^ (12 * N + 4) := by exact_mod_cast hnat1.le
      have hpow_le : (2 : ℝ) ^ R2 ≤ (2 : ℝ) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have hR2eq : (2 : ℝ) ^ R2 = (2 : ℝ) ^ R1 * (2 : ℝ) ^ (12 * N + 4) := by
        dsimp [R2]; rw [Nat.add_assoc, pow_add]
      have h2R1 : (0 : ℝ) ≤ (2 : ℝ) ^ R1 := by positivity
      have hmul : (2 : ℝ) ^ R1 * (12 * (N : ℝ)) ≤ (2 : ℝ) ^ R1 * (2 : ℝ) ^ (12 * N + 4) :=
        mul_le_mul_of_nonneg_left hreal1 h2R1
      rw [← hR2eq] at hmul
      have hmul2 : (2 : ℝ) ^ R1 * (12 * (N : ℝ)) ≤ (2 : ℝ) ^ r := hmul.trans hpow_le
      dsimp [ε]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 12 * (N : ℝ))]
      exact hmul2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hεle : ε ≤ 1 / 12 := by
      dsimp [ε]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hLme : 0 ≤ L - ε := by linarith [hL_bounds.1, hεle]
    have ha_low2 : (L - ε) * (1 - ε) * (2 : ℝ) ^ r ≤ (a (2 ^ r - 1) : ℝ) := by
      have h1 : (1 - ε) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r - (2 : ℝ) ^ R1 := by linarith
      exact (mul_le_mul_of_nonneg_left h1 hLme).trans' (by linarith) |>.trans ha_low
    have hkey : ((N : ℝ) - 1) * (L + ε) ≤ (N : ℝ) * ((L - ε) * (1 - ε)) := by
      have hNe : (N : ℝ) * ε = 1 / 12 := by dsimp [ε]; field_simp
      nlinarith [hL_bounds.1, hL_bounds.2, hN1, hεpos, hNe, mul_nonneg (by positivity : 0 ≤ (N : ℝ)) (mul_self_nonneg ε)]
    have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hNm1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hreal_ineq : ((N : ℝ) - 1) * (F (2 ^ r - 1) : ℝ) ≤ (N : ℝ) * (a (2 ^ r - 1) : ℝ) := by
      have h1 : ((N : ℝ) - 1) * (F (2 ^ r - 1) : ℝ) ≤ ((N : ℝ) - 1) * (L + ε) * (2 : ℝ) ^ r := by
        nlinarith [hF_up, hNm1_nn]
      have h2 : (N : ℝ) * ((L - ε) * (1 - ε)) * (2 : ℝ) ^ r ≤ (N : ℝ) * (a (2 ^ r - 1) : ℝ) := by
        nlinarith [ha_low2, hN_nn]
      have h3 : ((N : ℝ) - 1) * (L + ε) * (2 : ℝ) ^ r ≤ (N : ℝ) * ((L - ε) * (1 - ε)) * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hkey h2r_nn
      linarith
    have hnat_ineq : (N - 1) * F (2 ^ r - 1) ≤ N * a (2 ^ r - 1) := by
      have hcast : (((N - 1) * F (2 ^ r - 1) : ℕ) : ℝ) ≤ ((N * a (2 ^ r - 1) : ℕ) : ℝ) := by
        push_cast [hN]
        exact hreal_ineq
      exact_mod_cast hcast
    exact ⟨2 ^ r - 1, hM0_K.trans hkr_M, hM0_1.trans hkr_M, F (2 ^ r - 1), (hF_spec _).1,
      (hF_spec _).2.1, (hF_spec _).2.2, hnat_ineq⟩

/-- Under the counterfactual hypothesis that every value above `v` occurs while `v`
itself is omitted, arbitrarily late parents reach within `v` of the frontier above `v`. -/
def H1 : Prop :=
  ∀ v : ℕ, 0 < v →
    (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)

/-- Under the same omission hypothesis, once parents reach within `v` of the frontier
above `v` arbitrarily late, `a k + v` cannot always already occur before index `2*k`. -/
def H2 : Prop :=
  ∀ v : ℕ, 0 < v →
    (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1.H1 := by
  intro h1 h2 v hv hcov
  by_contra hmiss
  push Not at hmiss
  have hreach := h1 v hv hcov hmiss
  have hunused := h2 v hv hcov hmiss hreach
  have hnotmem : ¬ (v ∈ a '' Set.Ioi 0) := by
    rintro ⟨n, hn, rfl⟩
    exact hmiss n hn rfl
  obtain ⟨K, hK⟩ := OMA.R_oeis_a372030_R1.blocking hv hnotmem
  obtain ⟨k, hk, hk1, hnot⟩ := hunused (K + 1)
  exact hnot (by
    have hmem := hK (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1, Nat.add_comm] at hmem)

end OMA.R_oeis_a372030_R1_H1_R1

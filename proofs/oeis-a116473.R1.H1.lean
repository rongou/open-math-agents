import OMAReductions.R_oeis_a116473_R1

-- Step oeis-a116473.R1.H1: hypothesis H1 of reduction oeis-a116473.R1
-- Credit: @sdphadke
-- H1 := ∀ w b t : ℕ, 0 < b → b ≤ w → 0 < t →   ∃ μ : YoungDiagram, μ.rowLen 1 = b ∧ μ.colLen 0 = t+1 ∧     2*numSub μ+t*b*(b+1)=2*(w+1)*(1+t*b)
--
-- PLAN (verified by brute force for w<=6, b<=w, t<=4): witness is the
-- three-parameter shape mu = ofRowLens ([w, b] ++ List.replicate (t-1) 1),
-- i.e. rows (w, b, 1^(t-1)). Subdiagrams nu <= mu correspond bijectively to
-- triples (i,j,k) with i in [0,w], j in [0,min(b,i)], k in [0,t-1] and
-- j=0 -> k=0, via nu = ofRowLens ([i,j] ++ replicate k 1). Hence
--   numSub mu = (w+1) + t * (b*(b+1)/2 + (w-b)*b),
-- and 2*numSub + t*b*(b+1) = 2*(w+1)*(1+t*b) follows by pure algebra
-- (key identity: b*(b+1) + (w-b)*b = b*(w+1)).
-- The counting bijection + Finset card computation is the remaining work;
-- see NOTES.md (campaign run 18:54 Dec 3) for the full plan and API notes.
-- Reduction file reconstructed locally byte-identical to upstream main
-- (oid 5648104dacb04ce0f725672d171367003ec6c02c); it is NOT in the pinned
-- checkout (9097e2f).

open YoungDiagram

namespace OMA

/-- Sortedness of the witness row list. -/
theorem sorted_witness (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) :
    (([w, b] ++ List.replicate (t - 1) 1 : List ℕ)).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · simp [hbw]
  · simp
  · intro x hx y hy
    rw [List.mem_replicate] at hy
    obtain ⟨-, rfl⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hb.trans_le hbw
    · exact hb

/-- The witness diagram. -/
noncomputable def witness (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) : YoungDiagram :=
  YoungDiagram.ofRowLens ([w, b] ++ List.replicate (t - 1) 1)
    (sorted_witness w b t hb hbw)

theorem witness_rowLen_one (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) :
    (witness w b t hb hbw).rowLen 1 = b := by
  have h1 : (1 : ℕ) < ([w, b] ++ List.replicate (t - 1) 1).length := by simp
  simp only [witness]
  rw [YoungDiagram.rowLen_ofRowLens ⟨1, h1⟩]
  simp

theorem witness_colLen_zero (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t) :
    (witness w b t hb hbw).colLen 0 = t + 1 := by
  have hpos : ∀ x ∈ ([w, b] ++ List.replicate (t - 1) 1 : List ℕ), 0 < x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hx
    rcases hx with (rfl | rfl) | ⟨-, rfl⟩
    · omega
    · exact hb
    · exact Nat.one_pos
  have hlen := YoungDiagram.rowLens_length_ofRowLens
    (w := [w, b] ++ List.replicate (t - 1) 1)
    (hw := sorted_witness w b t hb hbw) hpos
  simp only [witness]
  rw [← YoungDiagram.length_rowLens, hlen]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem rowLen_mono_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) :
    ν.rowLen i ≤ μ.rowLen i := by
  by_contra hc
  have hlt : μ.rowLen i < ν.rowLen i := Nat.lt_of_not_ge hc
  have hmem : (i, μ.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  have hmem' := h hmem
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem'
  exact lt_irrefl _ hmem'

theorem colLen_mono_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (j : ℕ) :
    ν.colLen j ≤ μ.colLen j := by
  by_contra hc
  have hlt : μ.colLen j < ν.colLen j := Nat.lt_of_not_ge hc
  have hmem : (μ.colLen j, j) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have hmem' := h hmem
  rw [YoungDiagram.mem_iff_lt_colLen] at hmem'
  exact lt_irrefl _ hmem'

theorem rowLen_eq_zero_of_notMem {μ : YoungDiagram} {m : ℕ} (h : (m, 0) ∉ μ) :
    μ.rowLen m = 0 := by
  by_contra hc
  have hmem : (m, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hc)
  exact h hmem

theorem witness_rowLen_zero (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) :
    (witness w b t hb hbw).rowLen 0 = w := by
  have h1 : (0 : ℕ) < ([w, b] ++ List.replicate (t - 1) 1).length := by simp
  simp only [witness]
  rw [YoungDiagram.rowLen_ofRowLens ⟨0, h1⟩]
  simp

theorem witness_rowLen_of_ge_two (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w)
    (ht : 0 < t) {m : ℕ} (hm : 2 ≤ m) (hmt : m < t + 1) :
    (witness w b t hb hbw).rowLen m = 1 := by
  have hlen : ([w, b] ++ List.replicate (t - 1) 1).length = t + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  have h1 : m < ([w, b] ++ List.replicate (t - 1) 1).length := by rw [hlen]; exact hmt
  simp only [witness]
  rw [YoungDiagram.rowLen_ofRowLens ⟨m, h1⟩]
  show ([w, b] ++ List.replicate (t - 1) 1)[m]'(by rw [hlen]; exact hmt) = 1
  rw [List.getElem_append_right (by simpa using hm)]
  have hlt : m - [w, b].length < (List.replicate (t - 1) 1).length := by
    simp only [List.length_replicate, List.length_cons, List.length_nil]
    omega
  exact List.getElem_replicate hlt

/-- Sortedness of a subdiagram's row list. -/
theorem sorted_triple {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0) :
    (([i, j] ++ List.replicate k 1 : List ℕ)).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · simp [hji]
  · simp
  · intro x hx y hy
    rw [List.mem_replicate] at hy
    obtain ⟨hk, rfl⟩ := hy
    have hj : 0 < j := Nat.pos_of_ne_zero (fun h => hk (hjk h))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hj.trans_le hji
    · exact hj

/-- The subdiagram with row lengths `[i, j] ++ replicate k 1`, when valid;
    `⊥` otherwise (junk value, never used on the index finset). -/
noncomputable def subDiag (i j k : ℕ) : YoungDiagram :=
  if h : j ≤ i ∧ (j = 0 → k = 0) then
    YoungDiagram.ofRowLens ([i, j] ++ List.replicate k 1) (sorted_triple h.1 h.2)
  else ⊥

theorem subDiag_eq_ofRowLens {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0) :
    subDiag i j k = YoungDiagram.ofRowLens ([i, j] ++ List.replicate k 1)
      (sorted_triple hji hjk) := by
  unfold subDiag
  rw [dif_pos (⟨hji, hjk⟩ : j ≤ i ∧ (j = 0 → k = 0))]

theorem subDiag_rowLen_zero {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0) :
    (subDiag i j k).rowLen 0 = i := by
  have h1 : (0 : ℕ) < ([i, j] ++ List.replicate k 1).length := by simp
  rw [subDiag_eq_ofRowLens hji hjk, YoungDiagram.rowLen_ofRowLens ⟨0, h1⟩]
  simp

theorem subDiag_rowLen_one {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0) :
    (subDiag i j k).rowLen 1 = j := by
  have h1 : (1 : ℕ) < ([i, j] ++ List.replicate k 1).length := by simp
  rw [subDiag_eq_ofRowLens hji hjk, YoungDiagram.rowLen_ofRowLens ⟨1, h1⟩]
  simp

theorem subDiag_colLen_zero {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0)
    (hj : 0 < j) : (subDiag i j k).colLen 0 = 2 + k := by
  have hpos : ∀ x ∈ ([i, j] ++ List.replicate k 1 : List ℕ), 0 < x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hx
    rcases hx with (rfl | rfl) | ⟨-, rfl⟩
    · exact hj.trans_le hji
    · exact hj
    · exact Nat.one_pos
  rw [subDiag_eq_ofRowLens hji hjk, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_length_ofRowLens hpos]
  simp only [List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]

/-- The `m`-th entry of a triple row list, for `2 ≤ m < 2 + k`, is `1`. -/
theorem getElem_triple {i j k m : ℕ} (hm : 2 ≤ m) (hml : m < 2 + k) :
    ([i, j] ++ List.replicate k 1)[m]'(by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega) = 1 := by
  rw [List.getElem_append_right (by simpa using hm)]
  simp [List.getElem_replicate]

/-- Row lengths of a subdiagram past row 1. -/
theorem subDiag_rowLen_of_ge_two {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    (subDiag i j k).rowLen m = if m < 2 + k then 1 else 0 := by
  by_cases hmk : m < 2 + k
  · rw [if_pos hmk, subDiag_eq_ofRowLens hji hjk]
    have h1 : m < ([i, j] ++ List.replicate k 1).length := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega
    rw [YoungDiagram.rowLen_ofRowLens ⟨m, h1⟩]
    show ([i, j] ++ List.replicate k 1)[m]'(by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega) = 1
    exact getElem_triple hm hmk
  · rw [if_neg hmk]
    apply rowLen_eq_zero_of_notMem
    intro hmem
    rw [subDiag_eq_ofRowLens hji hjk, YoungDiagram.mem_ofRowLens] at hmem
    obtain ⟨h1, -⟩ := hmem
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at h1
    omega

/-- The index finset of triples `(i, j, k)` parametrizing subdiagrams. -/
noncomputable def tripleFinset (w b t : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Finset.range (w + 1)).sigma fun i =>
    (Finset.range (min b i + 1)).sigma fun j =>
      if j = 0 then ({0} : Finset ℕ) else Finset.range t

theorem mem_tripleFinset {w b t i j k : ℕ} :
    ⟨i, j, k⟩ ∈ tripleFinset w b t ↔
      i ≤ w ∧ j ≤ min b i ∧ (j = 0 → k = 0) ∧ (j ≠ 0 → k < t) := by
  simp only [tripleFinset, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hi, hj, hk⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hj0
      rw [if_pos hj0] at hk
      exact Finset.mem_singleton.mp hk
    · intro hjne
      rw [if_neg hjne] at hk
      exact Finset.mem_range.mp hk
  · rintro ⟨hi, hj, hk0, hkt⟩
    refine ⟨by omega, by omega, ?_⟩
    by_cases hj0 : j = 0
    · rw [if_pos hj0]
      exact Finset.mem_singleton.mpr (hk0 hj0)
    · rw [if_neg hj0]
      exact Finset.mem_range.mpr (hkt hj0)

theorem card_tripleFinset (w b t : ℕ) :
    (tripleFinset w b t).card = (w + 1) + t * ∑ i ∈ Finset.range (w + 1), min b i := by
  have hinner : ∀ i : ℕ, ((Finset.range (min b i + 1)).sigma
      (fun j => if j = 0 then ({0} : Finset ℕ) else Finset.range t)).card
      = 1 + min b i * t := by
    intro i
    rw [Finset.card_sigma, Finset.sum_range_succ']
    simp [Finset.sum_const, Finset.card_range]
    omega
  simp only [tripleFinset]
  rw [Finset.card_sigma]
  simp only [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul]
  simp [nsmul_eq_mul, Nat.mul_comm]

theorem two_sum_min {w b : ℕ} (hbw : b ≤ w) :
    2 * ∑ i ∈ Finset.range (w + 1), min b i = b * (b + 1) + 2 * (w - b) * b := by
  induction w with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbw
    subst hb0
    simp
  | succ n ih =>
    by_cases hb : b ≤ n
    · rw [Finset.sum_range_succ]
      have hmin : min b (n + 1) = b := Nat.min_eq_left (by omega)
      rw [hmin, Nat.mul_add, ih hb]
      have hsub : n + 1 - b = (n - b) + 1 := by omega
      rw [hsub]
      ring
    · have hb' : b = n + 1 := by omega
      subst hb'
      have hsum : ∑ i ∈ Finset.range (n + 1 + 1), min (n + 1) i
          = ∑ i ∈ Finset.range (n + 1 + 1), i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact Nat.min_eq_right (by omega)
      rw [hsum]
      have h2 := Finset.sum_range_id_mul_two (n + 1 + 1)
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      simp only [Nat.add_sub_cancel] at h2
      rw [Nat.mul_comm, Nat.mul_comm (n + 1)]
      exact h2

theorem subDiag_le_witness (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t)
    {p : Σ _ : ℕ, Σ _ : ℕ, ℕ} (hp : p ∈ tripleFinset w b t) :
    subDiag p.1 p.2.1 p.2.2 ≤ witness w b t hb hbw := by
  obtain ⟨i, j, k⟩ := p
  dsimp only
  rw [mem_tripleFinset] at hp
  obtain ⟨hi, hj, hk0, hkt⟩ := hp
  have hji : j ≤ i := le_trans hj (Nat.min_le_right b i)
  have hk : k < t := by
    by_cases hj0 : j = 0
    · rw [hk0 hj0]; exact ht
    · exact hkt hj0
  rw [SetLike.le_def]
  intro c hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
  rcases Nat.lt_or_ge c.1 2 with hr | hr
  · interval_cases c.1
    · rw [subDiag_rowLen_zero hji hk0] at hc
      rw [witness_rowLen_zero]
      exact lt_of_lt_of_le hc hi
    · rw [subDiag_rowLen_one hji hk0] at hc
      rw [witness_rowLen_one]
      exact lt_of_lt_of_le hc (le_trans hj (Nat.min_le_left b i))
  · rw [subDiag_rowLen_of_ge_two hji hk0 hr] at hc
    by_cases hmk : c.1 < 2 + k
    · rw [if_pos hmk] at hc
      have hc2 : c.2 = 0 := by omega
      rw [hc2]
      have hw1 : (witness w b t hb hbw).rowLen c.1 = 1 :=
        witness_rowLen_of_ge_two w b t hb hbw ht hr (by omega)
      rw [hw1]
      exact Nat.one_pos
    · rw [if_neg hmk] at hc
      exact absurd hc (Nat.not_lt_zero _)

theorem exists_subDiag_of_le (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t)
    {ν : YoungDiagram} (hν : ν ≤ witness w b t hb hbw) :
    ∃ i j k, ⟨i, j, k⟩ ∈ tripleFinset w b t ∧ ν = subDiag i j k := by
  have hi : ν.rowLen 0 ≤ w := by
    have h := rowLen_mono_of_le hν 0
    rwa [witness_rowLen_zero] at h
  have hj : ν.rowLen 1 ≤ b := by
    have h := rowLen_mono_of_le hν 1
    rwa [witness_rowLen_one] at h
  have hji : ν.rowLen 1 ≤ ν.rowLen 0 :=
    YoungDiagram.rowLen_anti ν 0 1 (Nat.zero_le 1)
  have hcol : ν.colLen 0 ≤ t + 1 := by
    have h := colLen_mono_of_le hν 0
    rwa [witness_colLen_zero w b t hb hbw ht] at h
  set k := if ν.rowLen 1 = 0 then 0 else ν.colLen 0 - 2 with hk_def
  have hk0 : ν.rowLen 1 = 0 → k = 0 := by
    intro h0
    rw [hk_def, if_pos h0]
  have hk : k ≤ t - 1 := by
    by_cases h0 : ν.rowLen 1 = 0
    · have hkk := hk0 h0; omega
    · rw [hk_def, if_neg h0]
      omega
  have hcolk : ν.rowLen 1 ≠ 0 → ν.colLen 0 = 2 + k := by
    intro hne
    have h1 : 1 < ν.colLen 0 := by
      have hmem : (1, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact YoungDiagram.mem_iff_lt_colLen.mp hmem
    rw [hk_def, if_neg hne]
    omega
  have hrow : ∀ r, ν.rowLen r = (subDiag (ν.rowLen 0) (ν.rowLen 1) k).rowLen r := by
    intro r
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r
      · rw [subDiag_rowLen_zero hji hk0]
      · rw [subDiag_rowLen_one hji hk0]
    · rw [subDiag_rowLen_of_ge_two hji hk0 hr]
      by_cases hmk : r < 2 + k
      · rw [if_pos hmk]
        by_cases hj0 : ν.rowLen 1 = 0
        · rw [hk0 hj0] at hmk
          omega
        · have hcol0 : ν.colLen 0 = 2 + k := hcolk hj0
          have hpos : 0 < ν.rowLen r := by
            have hmem : (r, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
            exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
          have hle : ν.rowLen r ≤ 1 := by
            have h := rowLen_mono_of_le hν r
            rw [witness_rowLen_of_ge_two w b t hb hbw ht hr (by omega)] at h
            exact h
          omega
      · rw [if_neg hmk]
        apply rowLen_eq_zero_of_notMem
        intro hmem
        rw [YoungDiagram.mem_iff_lt_colLen] at hmem
        by_cases hj0 : ν.rowLen 1 = 0
        · have hcol1 : ν.colLen 0 ≤ 1 := by
            by_contra hc
            have hc' : 1 < ν.colLen 0 := Nat.lt_of_not_ge hc
            have hmem1 : (1, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
            have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem1
            rw [hj0] at hlt
            exact absurd hlt (Nat.not_lt_zero 0)
          omega
        · have hcol0 : ν.colLen 0 = 2 + k := hcolk hj0
          omega
  have hνeq : ν = subDiag (ν.rowLen 0) (ν.rowLen 1) k := by
    apply SetLike.ext
    intro c
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow c.1]
  refine ⟨ν.rowLen 0, ν.rowLen 1, k, ?_, hνeq⟩
  rw [mem_tripleFinset]
  refine ⟨hi, Nat.le_min.mpr ⟨hj, hji⟩, hk0, ?_⟩
  intro hne
  omega

/-- Remaining: the subdiagram count of the witness.
    Target form (avoids division): 2 * numSub (witness w b t hb hbw)
      = 2 * (w + 1) + t * (b * (b + 1) + 2 * (w - b) * b).
    Proof outline: bijection with the Finset
      T = (range (w+1)).sigma (fun i => (range (min b i + 1)).sigma
            (fun j => if j = 0 then ({0} : Finset ℕ) else range t)),
    via (i,j,k) ↦ ofRowLens ([i,j] ++ replicate k 1); card T =
      (w+1) + t * Σ_{i ∈ range (w+1)} min b i, and
      2 * Σ_{i ∈ range (w+1)} min b i = b*(b+1) + 2*(w-b)*b for b ≤ w
      (induction on w; base is the Gauss sum Finset.sum_range_id_mul_two).
    Forward-map bounds use YoungDiagram.rowLen_mono / colLen mono and
    rowLen_anti; the inverse is (ν.rowLen 0, ν.rowLen 1, ν.colLen 0 - 2);
    injectivity follows since k = (ofRowLens ...).colLen 0 - 2 in all cases. -/
theorem witness_numSub_twice (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t) :
    2 * OMA.S_oeis_a116473.numSub (witness w b t hb hbw)
      = 2 * (w + 1) + t * (b * (b + 1) + 2 * (w - b) * b) := by
  classical
  have hset : {ν : YoungDiagram | ν ≤ witness w b t hb hbw}
      = ↑((tripleFinset w b t).image (fun p => subDiag p.1 p.2.1 p.2.2)) := by
    ext ν
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hν
      obtain ⟨i, j, k, hmem, rfl⟩ := exists_subDiag_of_le w b t hb hbw ht hν
      exact ⟨⟨i, j, k⟩, hmem, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact subDiag_le_witness w b t hb hbw ht hp
  show 2 * Set.ncard {ν : YoungDiagram | ν ≤ witness w b t hb hbw} = _
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, card_tripleFinset]
  · have h2 := two_sum_min hbw
    calc 2 * ((w + 1) + t * ∑ i ∈ Finset.range (w + 1), min b i)
        = 2 * (w + 1) + t * (2 * ∑ i ∈ Finset.range (w + 1), min b i) := by ring
      _ = 2 * (w + 1) + t * (b * (b + 1) + 2 * (w - b) * b) := by rw [h2]
  · intro p hp q hq hsub
    rw [Finset.mem_coe] at hp hq
    obtain ⟨i, j, k⟩ := p
    obtain ⟨i', j', k'⟩ := q
    rw [mem_tripleFinset] at hp hq
    obtain ⟨hi, hj, hk0, hkt⟩ := hp
    obtain ⟨hi', hj', hk0', hkt'⟩ := hq
    have hji : j ≤ i := le_trans hj (Nat.min_le_right b i)
    have hji' : j' ≤ i' := le_trans hj' (Nat.min_le_right b i')
    dsimp only at hsub
    have hi_eq : i = i' := by
      have h1 := subDiag_rowLen_zero hji hk0
      have h2 := subDiag_rowLen_zero hji' hk0'
      rw [hsub] at h1
      rw [h2] at h1
      exact h1.symm
    have hj_eq : j = j' := by
      have h1 := subDiag_rowLen_one hji hk0
      have h2 := subDiag_rowLen_one hji' hk0'
      rw [hsub] at h1
      rw [h2] at h1
      exact h1.symm
    have hk_eq : k = k' := by
      by_cases hj0 : j = 0
      · rw [hk0 hj0, hk0' (hj_eq.symm.trans hj0)]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hj'pos : 0 < j' := by rw [← hj_eq]; exact hjpos
        have h1 := subDiag_colLen_zero hji hk0 hjpos
        have h2 := subDiag_colLen_zero hji' hk0' hj'pos
        rw [hsub] at h1
        rw [h2] at h1
        omega
    subst hi_eq
    subst hj_eq
    subst hk_eq
    rfl

end OMA

theorem OMA.solution : OMA.R_oeis_a116473_R1.H1 := by
  intro w b t hb hbw ht
  refine ⟨OMA.witness w b t hb hbw, OMA.witness_rowLen_one w b t hb hbw,
    OMA.witness_colLen_zero w b t hb hbw ht, ?_⟩
  have hcount := OMA.witness_numSub_twice w b t hb hbw ht
  have hkey : b * (b + 1) + (w - b) * b = b * (w + 1) := by
    rw [show (w - b) * b = b * (w - b) from Nat.mul_comm _ _, ← Nat.mul_add]
    congr 1
    omega
  have e3 : t * b * (b + 1) = t * (b * (b + 1)) := by ring
  have e2 : 2 * (w + 1) * (1 + t * b) = 2 * (w + 1) + 2 * t * (b * (w + 1)) := by ring
  rw [e2, e3, hcount, ← hkey]
  ring

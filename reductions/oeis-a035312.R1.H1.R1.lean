import OMAReductions.R_oeis_a035312_R1

/-!
# Reducing the fixed-column estimate to three counts in the Zorach triangle

Reduction oeis-a035312.R1.H1.R1. Credit: @Eloitor.

Write a r = T r 0. At a first failure of a linear bound a n ≤ B = C(n+1),
every candidate in [1,B] has an old witness. The first K trial positions
block less than B/4 candidates. At any trial position k, old columns
j ≥ 4k+6 block at most B/2^(k+3), hence at most B/4 in total. H1 concerns
only the remaining region, and suffices for the linear bound.

We also get an unconditional bound. For K depending on n with 2^K ≥ B,
each old entry can block at most one candidate across all k ≥ K, since
successive trial positions are separated by at least 2^k. Taking
C = max (2^17) n makes the number of old cells at most B/2, proving
a n ≤ n(n+1) for n ≥ 2^17. This handles the initial part of any larger
linear envelope without H1.

If m occurs, all hits in the statement are confined to a finite prefix.
Otherwise, charge each hit to its old row. In column zero the drop forces
an earlier failed greedy trial (H2). In positive columns, after a finite
prefix only strictly earlier witnesses can occur. H3 concerns repeated
witnesses along a progression. Removing these leaves disjoint translates,
giving ordinary density zero in both cases.

For A selected starts, the cube of their translated weight is at most
1728 |A|² by a geometric decomposition. The linear envelope gives a lower
bound L²/C for the cube of total weight, yielding the desired estimate.

The recurrence and doubling lemmas are from @UlteriorAI's parent reduction.
-/

open OMA.S_oeis_a035312 Finset
open scoped Classical

namespace OMA.R_oeis_a035312_R1_H1_R1

variable {T : ℕ → ℕ → ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a035312.R1.lean#L27-L31 (via LTS Wiki)
private theorem row_add (h : IsZorach T) {r k : ℕ} (hk : k ≤ r) :
    T (r+1) (k+1) = T (r+1) k + T r k := by
  have hr := (h (r+1)).2.2
  rw [hr (k+1) (by omega), rowFrom, ← hr k (by omega)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a035312.R1.lean#L91-L97 (via LTS Wiki)
private theorem column_double (h : IsZorach T) {r j : ℕ} (hj : j+1 ≤ r) :
    T r j * 2 ≤ T (r+1) (j+2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [row_add h (show j+1 ≤ s+1 by omega), row_add h (show j ≤ s+1 by omega),
    row_add h (show j ≤ s by omega)]
  change T (s+1) j * 2 ≤ _
  omega

lemma shift (h : IsZorach T) (s j d : ℕ) (hj : j+2*d ≤ s+d) :
    T s j * 2^d ≤ T (s+d) (j+2*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_succ 2 d, ← Nat.add_assoc j, ← Nat.add_assoc s]
    exact (Nat.mul_le_mul_right 2 (ih (by omega))).trans (column_double h (by omega))

lemma row_inj (h : IsZorach T) (s t j k : ℕ) (hj : j ≤ s) (hk : k ≤ t)
    (e : T s j = T t k) : s = t := by
  rcases lt_trichotomy s t with lt | eq | gt
  · exact ((h t).1.2 k hk s lt j hj (((h t).2.2 k hk).symm.trans e.symm)).elim
  · exact eq
  · exact ((h s).1.2 j hj t gt k hk (((h s).2.2 j hj).symm.trans e)).elim

lemma entry_pos (h : IsZorach T) (s j : ℕ) (hj : j ≤ s) : 0 < T s j := by
  induction j with
  | zero => exact (h s).1.1
  | succ j ih =>
    rw [(h s).2.2 _ hj, rowFrom, ← (h s).2.2 j (by omega)]
    exact (ih (by omega)).trans_le (Nat.le_add_right _ _)

lemma row_lt (h : IsZorach T) (s j k : ℕ) (hj : j < k) (hk : k ≤ s) : T s j < T s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step : T s k < T s (k+1) := by
      rw [(h s).2.2 _ hk, rowFrom, ← (h s).2.2 k (by omega)]
      exact Nat.lt_add_of_pos_right (entry_pos h _ _ (by omega))
    rcases (show j ≤ k by omega).lt_or_eq with lt | rfl
    · exact (ih lt (by omega)).trans step
    · exact step

lemma cell_inj (h : IsZorach T) {s t j k : ℕ} (hj : j ≤ s) (hk : k ≤ t)
    (e : T s j = T t k) : s = t ∧ j = k := by
  obtain rfl := row_inj h s t j k hj hk e
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j k with lt | eq | gt
  · exact ((row_lt h s j k lt hk).ne e).elim
  · exact eq
  · exact ((row_lt h s k j gt hj).ne e.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a035312.R1.lean#L50-L55 (via LTS Wiki)
lemma translate (T : ℕ → ℕ → ℕ) (n x k : ℕ) :
  rowFrom T n x k = x + rowFrom T n 0 k := by
  induction k with
  | zero => simp [rowFrom]
  | succ k ih => simp only [rowFrom, ih, Nat.add_assoc]

/-- Counting only the tail of old columns. -/
lemma far_count (h : IsZorach T) (n X d : ℕ) :
    let cells := ((range n) ×ˢ (range n)).filter fun p => p.2 ≤ p.1 ∧ T p.1 p.2 ≤ X
    (cells.filter fun p => 2*d ≤ p.2).card ≤ X / 2^d := by
  intro cells
  let far := cells.filter fun p => 2*d ≤ p.2
  have far_le : far.card ≤ (Icc 1 (X / 2^d)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => T (p.1-d) (p.2-2*d))
    · rintro ⟨s,j⟩ hp
      obtain ⟨hp,hj⟩ := mem_filter.mp hp
      obtain ⟨-,hs,hx⟩ := mem_filter.mp hp
      change 2*d ≤ j at hj
      change j ≤ s at hs
      change T s j ≤ X at hx
      apply mem_Icc.mpr
      refine ⟨entry_pos h _ _ (by dsimp; omega), (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
      have hh := shift h (s-d) (j-2*d) d (by omega)
      rw [Nat.sub_add_cancel (by omega : d ≤ s), Nat.sub_add_cancel hj] at hh
      exact hh.trans hx
    · rintro ⟨s,j⟩ hp ⟨t,k⟩ hq e
      simp only [far, cells, mem_coe, mem_filter, mem_product, mem_range] at hp hq
      change T (s-d) (j-2*d) = T (t-d) (k-2*d) at e
      obtain ⟨a,b⟩ := cell_inj h (by omega) (by omega) e
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at far_le
  exact far_le

/-- Uniform count of old small cells. Strip off the first 2d columns.
In the rest, the map to a cell d rows up and 2d columns left is injective
and divides the upper bound by at least 2^d. -/
lemma old_count (h : IsZorach T) (n X d : ℕ) :
    let cells := ((range n) ×ˢ (range n)).filter fun p => p.2 ≤ p.1 ∧ T p.1 p.2 ≤ X
    cells.card ≤ n * (2*d) + X / 2^d := by
  intro cells
  let far := cells.filter fun p => 2*d ≤ p.2
  have far_le : far.card ≤ X / 2^d := far_count h n X d
  have cover : cells ⊆ ((range n) ×ˢ range (2*d)) ∪ far := by
    intro p hp
    by_cases hj : 2*d ≤ p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hj⟩)
    · exact mem_union_left _ (mem_product.mpr
        ⟨(mem_product.mp (mem_filter.mp hp).1).1,mem_range.mpr (by omega)⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  rw [card_product, card_range, card_range] at hc
  exact hc.trans (Nat.add_le_add le_rfl far_le)

lemma trial_bound (h : IsZorach T) {n B : ℕ} (prev : ∀ i < n, T i 0 ≤ B)
    {r x k : ℕ} (hr : r ≤ n) (hx : x ≤ B) (hk : k ≤ r) :
    rowFrom T r x k ≤ 2^k * B := by
  induction k generalizing r x with
  | zero => simpa [rowFrom] using hx
  | succ k ih =>
    rw [rowFrom, (h (r-1)).2.2 k (by omega), pow_succ, Nat.mul_right_comm, Nat.mul_two]
    exact Nat.add_le_add (ih hr hx (by omega))
      (ih (by omega) (prev _ (by omega)) (by omega))

/-- The obstructions at each shallow position have distinct old witnesses. -/
lemma shallow_count (h : IsZorach T) {n B : ℕ} (prev : ∀ i < n, T i 0 ≤ B)
    (k d : ℕ) :
    ((Icc 1 B).filter fun x => k ≤ n ∧ ∃ i < n, ∃ j ≤ i, rowFrom T n x k = T i j).card
      ≤ n * (2*d) + (2^k * B) / 2^d := by
  let cells := ((range n) ×ˢ (range n)).filter fun p => p.2 ≤ p.1 ∧ T p.1 p.2 ≤ 2^k * B
  refine le_trans ?_ (show cells.card ≤ _ from old_count h n (2^k * B) d)
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => T p.1 p.2 - rowFrom T n 0 k)
  intro x hx
  obtain ⟨hx,hk,i,hi,j,hj,e⟩ := mem_filter.mp hx
  refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by dsimp; omega)⟩,
    hj, ?_⟩, ?_⟩
  · rw [← e]
    exact trial_bound h prev le_rfl (mem_Icc.mp hx).2 hk
  · rw [translate] at e
    dsimp
    omega

lemma floor_pow (h : IsZorach T) (n k : ℕ) (hk : k ≤ n) : 2^k ≤ T n k := by
  induction k generalizing n with
  | zero => exact (h n).1.1
  | succ k ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [row_add h (by omega), pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _ (by omega)) (ih _ (by omega))

lemma trial_gap (h : IsZorach T) (n x y k l : ℕ) (hxy : x < y+2^k) (hk : k < l)
    (hl : l ≤ n) : rowFrom T n x k < rowFrom T n y l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [rowFrom]
    rcases (show k ≤ l by omega).lt_or_eq with lt | rfl
    · exact (ih lt (by omega)).trans_le (Nat.le_add_right _ _)
    · have hstep := floor_pow h (n-1) k (by omega)
      rw [translate T n x, translate T n y]
      omega

lemma used_count (T : ℕ → ℕ → ℕ) (n : ℕ) :
    2 * ((range n).biUnion fun i => (range (i+1)).image (T i)).card ≤ n*(n+1) := by
  refine le_trans (Nat.mul_le_mul_left 2 card_biUnion_le) ?_
  have hi : ∑ i ∈ range n, ((range (i+1)).image (T i)).card ≤ ∑ i ∈ range n, (i+1) := by
    exact sum_le_sum fun i _ => card_image_le.trans (card_range _).le
  refine le_trans (Nat.mul_le_mul_left 2 hi) ?_
  have eq := sum_range_id_mul_two (n+1)
  rw [sum_range_succ', Nat.add_sub_cancel] at eq
  rw [Nat.mul_comm 2, Nat.mul_comm n]
  omega

/-- For trial columns beyond the width of the window on a log scale,
each old entry can obstruct at most one candidate, across all positions. -/
lemma spaced_count (h : IsZorach T) (n B K : ℕ) (wide : B ≤ 2^K) :
    2 * ((Icc 1 B).filter fun x =>
      ∃ k, K ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, j < 4*k+6 ∧ rowFrom T n x k = T i j).card
      ≤ n*(n+1) := by
  let A := (Icc 1 B).filter fun x =>
    ∃ k, K ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, j < 4*k+6 ∧ rowFrom T n x k = T i j
  let U := (range n).biUnion fun i => (range (i+1)).image (T i)
  have pick : ∀ x ∈ A, ∃ k, K ≤ k ∧ k ≤ n ∧ rowFrom T n x k ∈ U := by
    intro x hx
    obtain ⟨-,k,hk,hkn,i,hi,j,hj,-,e⟩ := mem_filter.mp hx
    exact ⟨k,hk,hkn,mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr
      ⟨j,mem_range.mpr (by omega),e.symm⟩⟩⟩
  choose! f hf using pick
  have cmp (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hlt : f x < f y) :
      rowFrom T n x (f x) < rowFrom T n y (f y) := by
    have hu := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hp := (mem_Icc.mp (mem_filter.mp hy).1).1
    have hw := wide.trans (Nat.pow_le_pow_right (by decide) (hf x hx).1)
    exact trial_gap h n x y (f x) (f y) (by omega) hlt (hf y hy).2.1
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (used_count T n)
  apply card_le_card_of_injOn (fun x => rowFrom T n x (f x))
  · exact fun x hx => (hf x hx).2.2
  · intro x hx y hy e
    change rowFrom T n x (f x) = rowFrom T n y (f y) at e
    rcases lt_trichotomy (f x) (f y) with lt | eq | gt
    · exact ((cmp x y hx hy lt).ne e).elim
    · rw [eq, translate T n x, translate T n y] at e
      omega
    · exact ((cmp y x hy hx gt).ne e.symm).elim

lemma very_far (h : IsZorach T) {n B : ℕ} (prev : ∀ i < n, T i 0 ≤ B)
    (k : ℕ) :
    ((Icc 1 B).filter fun x => k ≤ n ∧ ∃ i < n, ∃ j ≤ i, 4*k+6 ≤ j ∧
      rowFrom T n x k = T i j).card ≤ B / 2^(k+3) := by
  let cells := ((range n) ×ˢ (range n)).filter fun p => p.2 ≤ p.1 ∧ T p.1 p.2 ≤ 2^k * B
  let far := cells.filter fun p => 2*(k+(k+3)) ≤ p.2
  have count : far.card ≤ B / 2^(k+3) := by
    have hc : far.card ≤ 2^k * B / 2^(k+(k+3)) := far_count h n (2^k * B) (k+(k+3))
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)] at hc
    exact hc
  refine le_trans ?_ count
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => T p.1 p.2 - rowFrom T n 0 k)
  intro x hx
  obtain ⟨hx,hk,i,hi,j,hj,hf,e⟩ := mem_filter.mp hx
  refine ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,
    mem_range.mpr (by dsimp; omega)⟩,hj, ?_⟩,by dsimp; omega⟩, ?_⟩
  · rw [← e]
    exact trial_bound h prev le_rfl (mem_Icc.mp hx).2 hk
  · rw [translate] at e
    dsimp
    omega

lemma geometric (B N : ℕ) :
    4 * (∑ k ∈ range N, B / 2^(k+3)) + B / 2^N ≤ B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_add 2 N 3, pow_succ 2 N, ← Nat.div_div_eq_div_mul B (2^N) (2^3),
      ← Nat.div_div_eq_div_mul B (2^N) 2]
    norm_num
    have hh : 4 * (B / 2^N / 8) + B / 2^N / 2 ≤ B / 2^N := by
      generalize B / 2^N = x
      omega
    omega

/-- Shallow trial positions use less than a quarter of the proposed window. -/
lemma budget {K C : ℕ} (hK : 1 ≤ K) (hC : 80*K^2 ≤ C) (n : ℕ) :
    let B := C*(n+1)
    let d := K+K+3
    4 * (K * (n * (2*d) + 2^K*B / 2^d)) < B := by
  intro B d
  have pos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have rows : 8 * (K * (n*(2*d))) < B := by
    calc
      _ = 16 * K * d * n := by ring
      _ ≤ 16 * K * (5*K) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [d]; omega))
      _ = 80 * K^2 * n := by ring
      _ ≤ C*n := Nat.mul_le_mul_right _ hC
      _ < B := by unfold B; rw [Nat.mul_succ]; omega
  have tail : 8 * (K * (2^K * B / 2^d)) ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^K)
    calc
      _ = 2^K * K * 8 * (2^K * B / 2^d) := by ring
      _ ≤ 2^K * 2^K * 8 * (2^K * B / 2^d) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
      _ = 2^d * (2^K * B / 2^d) := by unfold d; rw [pow_add, pow_add]; rfl
      _ ≤ _ := Nat.mul_div_le _ _
  rw [Nat.mul_add K]
  omega

lemma envelope_step (h : IsZorach T) (n K C : ℕ) (hK : 1 ≤ K) (hC : 80*K^2 ≤ C)
    (prev : ∀ i < n, T i 0 ≤ C*(n+1))
    (deep : let B := C*(n+1)
            2 * ((Icc 1 B).filter fun x =>
              ∃ k, K ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, j < 4*k+6 ∧ rowFrom T n x k = T i j).card ≤ B) :
    T n 0 ≤ C*(n+1) := by
  let B := C*(n+1)
  let d := K+K+3
  let bad (k : ℕ) := (Icc 1 B).filter fun x =>
    k ≤ n ∧ ∃ i < n, ∃ j ≤ i, rowFrom T n x k = T i j
  let late := (Icc 1 B).filter fun x =>
    ∃ k, K ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, j < 4*k+6 ∧ rowFrom T n x k = T i j
  have small : ((range K).biUnion bad).card ≤ K * (n*(2*d) + 2^K*B / 2^d) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _k ∈ range K, (n*(2*d) + 2^K*B / 2^d) := by
        apply sum_le_sum
        intro k hk
        refine (shallow_count h prev k d).trans (Nat.add_le_add le_rfl ?_)
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (mem_range.mp hk).le))
      _ = _ := by simp
  let remote (k : ℕ) := (Icc 1 B).filter fun x =>
    k ≤ n ∧ ∃ i < n, ∃ j ≤ i, 4*k+6 ≤ j ∧ rowFrom T n x k = T i j
  have hr : 4 * ((range (n+1)).biUnion remote).card ≤ B := by
    have hh : ((range (n+1)).biUnion remote).card ≤ ∑ k ∈ range (n+1), B / 2^(k+3) :=
      card_biUnion_le.trans (sum_le_sum (fun k _ => very_far h prev k))
    exact (Nat.mul_le_mul_left 4 hh).trans
      ((Nat.le_add_right _ _).trans (geometric B (n+1)))
  by_contra! big
  have cover : Icc 1 B ⊆ (range K).biUnion bad ∪ late ∪ (range (n+1)).biUnion remote := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have fail := (h n).2.1 x (hi.trans_lt big)
    unfold Admissible at fail
    have hf := fun ha => fail ⟨lo,ha⟩
    change ¬ (∀ k ≤ n, ∀ i < n, ∀ j ≤ i, rowFrom T n x k ≠ T i j) at hf
    push Not at hf
    obtain ⟨k,hk,i,hi,j,hj,e⟩ := hf
    rcases lt_or_ge k K with lt | ge
    · apply mem_union_left
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨k,mem_range.mpr lt,mem_filter.mpr ⟨hx,hk,i,hi,j,hj,e⟩⟩)
    · rcases lt_or_ge j (4*k+6) with near | far
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,k,ge,hk,i,hi,j,hj,near,e⟩))
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_filter.mpr ⟨hx,hk,i,hi,j,hj,far,e⟩⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hu := card_union_le ((range K).biUnion bad) late
  rw [Nat.card_Icc] at hc
  have hlate : 2 * late.card ≤ B := deep
  have hs : 4 * (K * (n*(2*d) + 2^K*B / 2^d)) < B := budget hK hC n
  omega

lemma enough_room (d : ℕ) (hd : 17 ≤ d) : 80*((d+1)*2)^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith [Nat.mul_le_mul_right d hd]

/-- Unconditional quadratic bound, improving the cubic bound of the
parent reduction. In particular T n 0 ≤ n(n+1) for n ≥ 2^17. -/
theorem quadratic_start (h : IsZorach T) (n : ℕ) :
    T n 0 ≤ max (2^17) n * (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let C := max (2^17) n
    let d := Nat.log 2 C
    let K := (d+1)*2
    have hc : 2^17 ≤ C := le_max_left _ _
    have hn : n ≤ C := le_max_right _ _
    have hd : 17 ≤ d := Nat.le_log_of_pow_le (by decide) hc
    have hb : 80*K^2 ≤ C :=
      (enough_room d hd).trans (Nat.pow_log_le_self 2 (show C ≠ 0 by omega))
    have wide : C*(n+1) ≤ 2^K := by
      have hh : C < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) C
      unfold K
      rw [pow_mul, sq]
      exact Nat.mul_le_mul hh.le (by omega)
    apply envelope_step h n K C (by unfold K; omega) hb
    · intro i hi
      exact (ih i hi).trans (Nat.mul_le_mul
        (max_le hc (hi.le.trans hn)) (Nat.add_le_add_right hi.le 1))
    · exact (spaced_count h n _ K wide).trans (Nat.mul_le_mul_right _ hn)

/-- Only deep rejections are counted, even at the first possible failure
of a linear envelope. No condition on the translated first column. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∃ K C : ℕ, 1 ≤ K ∧ 80*K^2 ≤ C ∧
    ∀ n : ℕ, C < max (2^17) n → (∀ i < n, T i 0 ≤ C*(i+1)) →
      let B := C*(n+1)
      2 * ((Icc 1 B).filter fun x =>
        ∃ k, K ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, j < 4*k+6 ∧ rowFrom T n x k = T i j).card ≤ B

lemma linear (deep : H1) (h : IsZorach T) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, T n 0 ≤ C*(n+1) := by
  obtain ⟨K,C,hK,hC,hd⟩ := deep T h
  refine ⟨C,lt_of_lt_of_le (by positivity) hC,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : max (2^17) n ≤ C
    · exact (quadratic_start h n).trans (Nat.mul_le_mul_right _ small)
    · apply envelope_step h n K C hK hC _ (hd n (by omega) ih)
      intro i hi
      exact (ih i hi).trans (Nat.mul_le_mul_left _ (by omega))

/-- Weights below a geometric cutoff have a geometric sum. -/
lemma small_mass (w : ℕ → ℝ) (hw : ∀ x, w x = ((2 : ℝ)^Nat.log 8 x)⁻¹) (d : ℕ) :
    ∑ x ∈ range (8^d), w x ≤ 4 * (4:ℝ)^d := by
  induction d with
  | zero => norm_num [hw]
  | succ d ih =>
    have step : ∑ i ∈ range (7*8^d), w (8^d+i) ≤ 7 * (4:ℝ)^d := by
      calc
        _ ≤ ∑ _i ∈ range (7*8^d), ((2:ℝ)^d)⁻¹ := by
          apply sum_le_sum
          intro i _
          rw [hw]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
            (Nat.le_log_of_pow_le (by decide) (Nat.le_add_right _ _)))
        _ = _ := by
          rw [sum_const,card_range,nsmul_eq_mul, ← div_eq_mul_inv, div_eq_iff (by positivity)]
          push_cast
          rw [mul_assoc, ← mul_pow]
          norm_num
    rw [show (8:ℕ)^(d+1) = 8^d + 7*8^d by ring, sum_range_add, pow_succ]
    linarith [show 0 ≤ (4:ℝ)^d by positivity]

lemma cube_bound (w : ℕ → ℝ) (hw : ∀ x, w x = ((2 : ℝ)^Nat.log 8 x)⁻¹)
    (A : Finset ℕ) :
    (∑ x ∈ A, w x)^3 ≤ 1728 * (A.card : ℝ)^2 := by
  by_cases ha : A.card = 0
  · simp [card_eq_zero.mp ha]
  let d := Nat.log 8 A.card
  have pos (x : ℕ) : 0 ≤ w x := by rw [hw]; positivity
  have small : ∑ x ∈ A.filter (· < 8^d), w x ≤ 4 * (4:ℝ)^d := by
    refine le_trans ?_ (small_mass w hw d)
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun x _ _ => pos x)
  have large : ∑ x ∈ A.filter (fun x => ¬ x < 8^d), w x ≤ 8 * (4:ℝ)^d := by
    calc
      _ ≤ ∑ _x ∈ A, ((2:ℝ)^d)⁻¹ := by
        refine le_trans (sum_le_sum (g := fun _ => ((2:ℝ)^d)⁻¹) ?_) ?_
        · intro x hx
          rw [hw]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
            (Nat.le_log_of_pow_le (by decide) (le_of_not_gt (mem_filter.mp hx).2)))
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
          mul_assoc, ← mul_pow, mul_comm (8:ℝ)]
        norm_num
        exact_mod_cast (show A.card ≤ 8^d*8 from by
          rw [← pow_succ]; exact (Nat.lt_pow_succ_log_self (by decide) _).le)
  have lim : ∑ x ∈ A, w x ≤ 12 * (4:ℝ)^d := by
    rw [← sum_filter_add_sum_filter_not A (· < 8^d)]
    linarith
  calc
    _ ≤ (12 * (4:ℝ)^d)^3 := pow_le_pow_left₀ (sum_nonneg (fun x _ => pos x)) lim _
    _ = 1728 * ((8:ℝ)^d)^2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul, ← pow_mul (8:ℝ), Nat.mul_comm d, pow_mul]
      norm_num
    _ ≤ _ := by
      have hh : (8:ℝ)^d ≤ A.card := by exact_mod_cast Nat.pow_log_le_self 8 ha
      gcongr

lemma mass_lower (w : ℕ → ℝ) (hw : ∀ x, w x = ((2 : ℝ)^Nat.log 8 x)⁻¹)
    {C L : ℕ} (hC : 0 < C) (hL : 0 < L) (bound : ∀ n : ℕ, T n 0 ≤ C*(n+1)) :
    (L:ℝ)^2 ≤ C * (∑ r ∈ range L, w (T r 0))^3 := by
  let d := Nat.log 8 (C*L)
  let S := ∑ r ∈ range L, w (T r 0)
  have nonneg : 0 ≤ S := sum_nonneg fun r _ => by rw [hw]; positivity
  have sm : (L:ℝ) ≤ S * 2^d := by
    calc
      _ = ∑ _r ∈ range L, (1:ℝ) := by simp
      _ ≤ ∑ r ∈ range L, w (T r 0) * 2^d := by
        apply sum_le_sum
        intro r hr
        have hle : T r 0 ≤ C*L :=
          (bound r).trans (Nat.mul_le_mul_left _ (mem_range.mp hr))
        rw [hw, inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Nat.log_monotone hle)
      _ = _ := by rw [← sum_mul]
  have dp : ((2:ℝ)^d)^3 ≤ (C:ℝ)*L := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    exact_mod_cast Nat.pow_log_le_self 8 (show C*L ≠ 0 by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ))
  calc
    _ = (L:ℝ)^3 := by ring
    _ ≤ (S * 2^d)^3 := pow_le_pow_left₀ (by positivity) sm _
    _ = S^3 * (2^d)^3 := by rw [mul_pow]
    _ ≤ S^3 * (C*L) := mul_le_mul_of_nonneg_left dp (by positivity)
    _ = (C:ℝ)*S^3*L := by ring

/-- A deterministic transfer, uniform over every subset of rows. -/
lemma transfer (h : IsZorach T) (m L C : ℕ) (hC : 0 < C) (hL : 0 < L)
    (bound : ∀ n : ℕ, T n 0 ≤ C*(n+1)) (A : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ x, w x = ((2 : ℝ)^Nat.log 8 x)⁻¹)
    (ε : ℝ) (he : 0 < ε) (q : ℕ) (hq : 1728 * (C:ℝ) ≤ ε^3 * (q:ℝ)^2)
    (ha : q*A.card ≤ L) :
    ∑ r ∈ A, w (m+T r 0) ≤ ε * ∑ r ∈ range L, w (T r 0) := by
  have inj : Function.Injective (fun r => m + T r 0) := by
    intro r s e
    exact row_inj h r s 0 0 (by omega) (by omega) (Nat.add_left_cancel e)
  have top := cube_bound w hw (A.image (fun r => m + T r 0))
  rw [card_image_of_injective _ inj, sum_image inj.injOn] at top
  have bot := mass_lower (T:=T) w hw hC hL bound
  have hp : (0:ℝ) < q := by
    by_contra! hq'
    have hz : (q:ℝ) = 0 := le_antisymm hq' (by positivity)
    rw [hz] at hq
    have hc : (0:ℝ) < C := by positivity
    nlinarith
  have ca : (q:ℝ)*A.card ≤ L := by exact_mod_cast ha
  have pos : 0 ≤ ∑ r ∈ range L, w (T r 0) :=
    sum_nonneg fun r _ => by rw [hw]; positivity
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ)^2)
  calc
    _ ≤ (q:ℝ)^2 * (1728 * (A.card : ℝ)^2) := mul_le_mul_of_nonneg_left top (by positivity)
    _ = 1728 * ((q:ℝ)*A.card)^2 := by ring
    _ ≤ 1728 * (L:ℝ)^2 := by gcongr
    _ ≤ 1728 * (C * (∑ r ∈ range L, w (T r 0))^3) := by gcongr
    _ = 1728 * (C:ℝ) * (∑ r ∈ range L, w (T r 0))^3 := by ring
    _ ≤ (ε^3 * (q:ℝ)^2) * (∑ r ∈ range L, w (T r 0))^3 := by gcongr
    _ = _ := by ring

/-- For a permanently missing m, count fresh trial starts exactly m
below the chosen start that are blocked somewhere past column zero. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 0 < m →
    (∀ i j, j ≤ i → T i j ≠ m) →
    let blocked (s : ℕ) := m < T s 0 ∧
      (∀ i < s, ∀ j ≤ i, T i j ≠ T s 0 - m) ∧
      ∃ k, 1 ≤ k ∧ k ≤ s ∧ ∃ i < s, ∃ j ≤ i, T s k = m + T i j
    ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ L ≥ N, q * ((range L).filter blocked).card ≤ L

/-- For positive old columns only, bound repetitions along some stride.
Each witness is an old cell whose downward translate is a later start.
The later start has no time cutoff. -/
def H3 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 0 < m →
    (∀ i j, j ≤ i → T i j ≠ m) → ∀ j : ℕ, 0 < j →
    let P (s : ℕ) := j ≤ s ∧ ∃ r > s, T s j = m + T r 0
    ∀ K : ℕ, 0 < K → ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ L ≥ N,
      K * ((range L).filter fun s => P s ∧ ∃ i, 1 ≤ i ∧ i ≤ K ∧ P (s+i*d)).card ≤ L

/-- Once rows with a repeat are removed, K translates pack disjointly
in a slightly longer interval. The stride can depend on K. -/
lemma pack (P : ℕ → Prop) (K d L : ℕ) (_hd : 0 < d) (hl : K*d ≤ L)
    (rare : K * ((range L).filter fun s => P s ∧ ∃ i, 1 ≤ i ∧ i ≤ K ∧ P (s+i*d)).card ≤ L) :
    K * ((range L).filter P).card ≤ 3 * L := by
  let clean := (range L).filter fun s => P s ∧ ¬ ∃ i, 1 ≤ i ∧ i ≤ K ∧ P (s+i*d)
  let dirty := (range L).filter fun s => P s ∧ ∃ i, 1 ≤ i ∧ i ≤ K ∧ P (s+i*d)
  have no (s t i l : ℕ) (hs : s ∈ clean) (ht : t ∈ clean)
      (hi : i < K) (lt : l < i) (e : s+i*d = t+l*d) : False := by
    have eq : s+(i-l)*d = t := by
      have hh := Nat.mul_le_mul_right d lt.le
      rw [Nat.sub_mul]
      omega
    exact (mem_filter.mp hs).2.2 ⟨i-l, by omega, by omega, eq.symm ▸ (mem_filter.mp ht).2.1⟩
  have hc : ((range K) ×ˢ clean).card ≤ (range (L+K*d)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2+p.1*d)
    · rintro ⟨i,s⟩ hp
      obtain ⟨hi,hs⟩ := mem_product.mp hp
      exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le
        (mem_range.mp (mem_filter.mp hs).1) (Nat.mul_le_mul_right _ (mem_range.mp hi).le))
    · rintro ⟨i,s⟩ hp ⟨l,t⟩ hq e
      obtain ⟨hi,hs⟩ := mem_product.mp hp
      obtain ⟨hl,ht⟩ := mem_product.mp hq
      change s+i*d = t+l*d at e
      rcases lt_trichotomy i l with lt | rfl | gt
      · exact (no t s l i ht hs (mem_range.mp hl) lt e.symm).elim
      · exact Prod.ext rfl (Nat.add_right_cancel e)
      · exact (no s t i l hs ht (mem_range.mp hi) gt e).elim
  rw [card_product, card_range, card_range] at hc
  have cover : (range L).filter P ⊆ clean ∪ dirty := by
    intro s hs
    obtain ⟨hl,hp⟩ := mem_filter.mp hs
    by_cases hr : ∃ i, 1 ≤ i ∧ i ≤ K ∧ P (s+i*d)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,hp,hr⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,hp,hr⟩)
  have le := Nat.mul_le_mul_left K ((card_le_card cover).trans (card_union_le _ _))
  rw [Nat.mul_add] at le
  change K * dirty.card ≤ L at rare
  omega

lemma earlier_block (h : IsZorach T) {s r m : ℕ} (hm : 0 < m)
    (hs : s ≤ r) (he : T s 0 = m + T r 0) :
    m < T s 0 ∧ (∀ i < s, ∀ j ≤ i, T i j ≠ T s 0 - m) ∧
    ∃ k, 1 ≤ k ∧ k ≤ s ∧ ∃ i < s, ∃ j ≤ i, T s k = m + T i j := by
  have fresh (i : ℕ) (hi : i < s) (j : ℕ) (hj : j ≤ i) : T i j ≠ T r 0 := by
    intro e
    have := row_inj h i r j 0 hj (by omega) e
    omega
  have pos := (h r).1.1
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi j hj
    rw [show T s 0 - m = T r 0 by omega]
    exact fresh i hi j hj
  have fail := (h s).2.1 (T r 0) (by omega)
  have hf : ¬ (∀ k ≤ s, ∀ i < s, ∀ j ≤ i, rowFrom T s (T r 0) k ≠ T i j) :=
    fun ha => fail ⟨pos,ha⟩
  push Not at hf
  obtain ⟨k,hk,i,hi,j,hj,e⟩ := hf
  have kp : 1 ≤ k := by
    by_contra! hz
    rw [show k = 0 by omega, rowFrom] at e
    exact fresh i hi j hj e.symm
  refine ⟨k,kp,hk,i,hi,j,hj,?_⟩
  rw [(h s).2.2 k hk, translate]
  rw [translate] at e
  omega

lemma strict_late (h : IsZorach T) (m : ℕ) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ j, 0 < j → j ≤ r → T r j ≠ m+T r 0 := by
  have inj : Function.Injective (fun r => T r 0) :=
    fun r s e => row_inj h r s 0 0 (by omega) (by omega) e
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 inj.nat_tendsto_atTop (m+1))
  refine ⟨n+1, ?_⟩
  rintro (_|r) hr j pos hj eq
  · omega
  have ht := hn r (by omega)
  change m+1 ≤ T r 0 at ht
  have e : T (r+1) 1 = T (r+1) 0 + T r 0 := row_add h (by omega)
  rcases (show 1 ≤ j by omega).lt_or_eq with lt | rfl
  · have := row_lt h _ _ _ lt hj
    omega
  · omega

lemma sparse (drops : H2) (repeats : H3) (h : IsZorach T) (m : ℕ) (hm : 0 < m)
    (j q : ℕ) (hq : 0 < q) :
    let hit (r : ℕ) : Prop := (¬ ∃ s ≤ r, ∃ k ≤ s, T s k = m) ∧
      ∃ s ≤ r, j ≤ s ∧ T s j = m + T r 0
    ∃ N : ℕ, ∀ L ≥ N, q * (((range L).filter hit).filter (N ≤ ·)).card ≤ L := by
  intro hit
  by_cases seen : ∃ i k, k ≤ i ∧ T i k = m
  · obtain ⟨i,k,hk,e⟩ := seen
    refine ⟨i, fun L _ => ?_⟩
    have empty : ((range L).filter hit).filter (i ≤ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨hr,hi⟩ := mem_filter.mp hr
      exact (mem_filter.mp hr).2.1 ⟨i,hi,k,hk,e⟩
    simp [empty]
  push Not at seen
  have charge (P : ℕ → Prop) (N : ℕ)
      (step : ∀ r ≥ N, hit r → ∃ s ≤ r, P s ∧ T s j = m+T r 0)
      (count : ∀ L ≥ N, q * ((range L).filter P).card ≤ L) :
      ∃ M : ℕ, ∀ L ≥ M, q * (((range L).filter hit).filter (M ≤ ·)).card ≤ L := by
    refine ⟨N, ?_⟩
    intro L hL
    let A := ((range L).filter hit).filter (N ≤ ·)
    have witness : ∀ r ∈ A, ∃ s, s < L ∧ P s ∧ T s j = m+T r 0 := by
      intro r hr
      obtain ⟨hr,hn⟩ := mem_filter.mp hr
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      obtain ⟨s,hs,hp,e⟩ := step r hn hh
      exact ⟨s,hs.trans_lt (mem_range.mp hr),hp,e⟩
    choose! f hf using witness
    refine le_trans (Nat.mul_le_mul_left q ?_) (count L hL)
    apply card_le_card_of_injOn f
    · exact fun r hr => mem_filter.mpr ⟨mem_range.mpr (hf r hr).1,(hf r hr).2.1⟩
    · intro r hr u hu eq
      have e := (hf r hr).2.2
      rw [eq, (hf u hu).2.2] at e
      exact row_inj h r u 0 0 (by omega) (by omega) (Nat.add_left_cancel e.symm)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨N,hN⟩ := drops T h m hm seen q hq
    let blocked (s : ℕ) := m < T s 0 ∧
      (∀ i < s, ∀ j ≤ i, T i j ≠ T s 0 - m) ∧
      ∃ k, 1 ≤ k ∧ k ≤ s ∧ ∃ i < s, ∃ j ≤ i, T s k = m + T i j
    refine charge blocked N ?_ ?count
    case count =>
      intro L hl
      convert hN L hl using 1
      congr 2
      ext
      simp [blocked]
    intro r _ hh
    obtain ⟨s,hs,-,e⟩ := hh.2
    exact ⟨s,hs,earlier_block h hm hs e,e⟩
  · let P (s : ℕ) := j ≤ s ∧ ∃ r > s, T s j = m + T r 0
    obtain ⟨N,hN⟩ := strict_late h m
    obtain ⟨d,hd,M,hM⟩ := repeats T h m hm seen j hj (3*q) (by omega)
    refine charge P (N+M+3*q*d) ?_ ?_
    · intro r hr hh
      obtain ⟨s,hs,js,e⟩ := hh.2
      have gt : s < r := hs.lt_of_ne (by
        rintro rfl
        exact hN _ (by omega) j hj js e)
      exact ⟨s,hs,⟨js,r,gt,e⟩,e⟩
    · intro L hl
      have estimate := pack P (3*q) d L hd (by omega) (by
        convert hM L (by omega) using 1
        congr 2
        ext
        simp [P])
      rw [Nat.mul_assoc] at estimate
      omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a035312_R1.H1 := by
  intro deep drops repeats T h m hm j w mass seen hit ε he
  obtain ⟨C,hC,hb⟩ := linear deep h
  obtain ⟨q,hq⟩ := exists_nat_gt (1728 * (C:ℝ) / ε^3 + 1)
  have cq : 1 < (q:ℝ) := lt_of_le_of_lt (by
    linarith [show 0 ≤ 1728 * (C:ℝ) / ε^3 by positivity]) hq
  have target : 1728 * (C:ℝ) ≤ ε^3 * (q:ℝ)^2 := by
    have le : 1728 * (C:ℝ) / ε^3 ≤ (q:ℝ)^2 := by nlinarith
    rw [mul_comm (ε^3)]
    exact (div_le_iff₀ (by positivity)).mp le
  have pq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  obtain ⟨N,hN⟩ := sparse drops repeats h m hm j q pq
  let f (r : ℕ) := w (m + T r 0)
  have hw (x : ℕ) : 0 ≤ w x := by dsimp [w]; positivity
  refine ⟨∑ r ∈ range N, f r, ?_⟩
  intro L
  let A := @Finset.filter ℕ hit (fun _ => Classical.propDecidable _) (range L)
  change ∑ r ∈ A, f r ≤ _
  rw [← sum_filter_add_sum_filter_not A (N ≤ ·)]
  apply add_le_add
  · by_cases hl : N ≤ L ∧ 0 < L
    · refine transfer h m L C hC hl.2 hb _ w (fun _ => rfl) ε he q target ?_
      convert hN L hl.1 using 1
      congr 2
      ext
      simp [A, hit, seen]
    · have empty : A.filter (N ≤ ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨hr,hn⟩ := mem_filter.mp hr
        simp only [A, mem_filter, mem_range] at hr
        omega
      rw [empty, sum_empty]
      exact mul_nonneg he.le (sum_nonneg fun r _ => hw _)
  · exact sum_le_sum_of_subset_of_nonneg
      (fun r hr => mem_range.mpr (lt_of_not_ge (mem_filter.mp hr).2)) (fun _ _ _ => hw _)

end OMA.R_oeis_a035312_R1_H1_R1

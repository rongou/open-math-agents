import OMAReductions.R_oeis_a340630_R1

/-! ===================== LIBRARY (copy from here into the proof file) ===================== -/

namespace A340630Lib
open Finset OMA.S_oeis_a340630

/-- Closed-form neighborhood sum of the grid `g` restricted to `n × n` (indices in ℕ). -/
def nb (n : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  g i j + (if 0 < i then g (i - 1) j else 0) + (if i + 1 < n then g (i + 1) j else 0)
    + (if 0 < j then g i (j - 1) else 0) + (if j + 1 < n then g i (j + 1) else 0)

/-- The `Fin n` grid obtained from `g : ℕ → ℕ → ℕ`. -/
def toGrid (n : ℕ) (g : ℕ → ℕ → ℕ) : Fin n → Fin n → ℕ := fun a b => g a.val b.val

theorem sum_pt {n : ℕ} (c : Prop) [Decidable c] (a b : ℕ) (F : ℕ → ℕ → ℕ) :
    (∑ q : Fin n × Fin n, if c ∧ q.1.val = a ∧ q.2.val = b then F q.1.val q.2.val else 0)
      = if c ∧ a < n ∧ b < n then F a b else 0 := by
  by_cases h : c ∧ a < n ∧ b < n
  · rw [if_pos h, Finset.sum_eq_single ((⟨a, h.2.1⟩, ⟨b, h.2.2⟩) : Fin n × Fin n)]
    · simp [h.1]
    · intro q _ hq
      rw [if_neg]
      rintro ⟨_, h1, h2⟩
      exact hq (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    rintro ⟨hc, h1, h2⟩
    exact h ⟨hc, h1 ▸ q.1.isLt, h2 ▸ q.2.isLt⟩

set_option maxHeartbeats 4000000 in
/-- Master evaluation lemma: no `Finset.filter` downstream. -/
theorem nsum_eq (n : ℕ) (g : ℕ → ℕ → ℕ) (p : Fin n × Fin n) :
    neighborhoodSum (toGrid n g) p = nb n g p.1.val p.2.val := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  unfold neighborhoodSum vonNeumann toGrid
  rw [Finset.sum_filter]
  have key : ∀ q : Fin n × Fin n,
      (if Nat.dist i q.1.val + Nat.dist j q.2.val ≤ 1 then g q.1.val q.2.val else 0) =
        (if i < n ∧ q.1.val = i ∧ q.2.val = j then g q.1.val q.2.val else 0)
        + (if 0 < i ∧ q.1.val = i - 1 ∧ q.2.val = j then g q.1.val q.2.val else 0)
        + (if i + 1 < n ∧ q.1.val = i + 1 ∧ q.2.val = j then g q.1.val q.2.val else 0)
        + (if 0 < j ∧ q.1.val = i ∧ q.2.val = j - 1 then g q.1.val q.2.val else 0)
        + (if j + 1 < n ∧ q.1.val = i ∧ q.2.val = j + 1 then g q.1.val q.2.val else 0) := by
    intro q
    have := q.1.isLt
    have := q.2.isLt
    unfold Nat.dist
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, sum_pt]
  unfold nb
  split_ifs <;> omega

theorem gridSum_eq (n : ℕ) (g : ℕ → ℕ → ℕ) :
    gridSum (toGrid n g) = ∑ i ∈ range n, ∑ j ∈ range n, g i j := by
  unfold gridSum toGrid
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, g i j.val)]
  exact Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (g i) n)

/-! ### Explicit cell lemmas (all 9 positions; boundary given by equations so `omega` closes) -/

theorem nb_interior {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : 0 < i) (h2 : i + 1 < n)
    (h3 : 0 < j) (h4 : j + 1 < n) :
    nb n g i j = g i j + g (i - 1) j + g (i + 1) j + g i (j - 1) + g i (j + 1) := by
  unfold nb; rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]

theorem nb_top {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : i = 0) (h2 : i + 1 < n)
    (h3 : 0 < j) (h4 : j + 1 < n) :
    nb n g i j = g i j + g (i + 1) j + g i (j - 1) + g i (j + 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_bottom {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : 0 < i) (h2 : i + 1 = n)
    (h3 : 0 < j) (h4 : j + 1 < n) :
    nb n g i j = g i j + g (i - 1) j + g i (j - 1) + g i (j + 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_left {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : 0 < i) (h2 : i + 1 < n)
    (h3 : j = 0) (h4 : j + 1 < n) :
    nb n g i j = g i j + g (i - 1) j + g (i + 1) j + g i (j + 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_right {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : 0 < i) (h2 : i + 1 < n)
    (h3 : 0 < j) (h4 : j + 1 = n) :
    nb n g i j = g i j + g (i - 1) j + g (i + 1) j + g i (j - 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_corner_tl {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : i = 0) (h3 : j = 0) (h : 1 < n) :
    nb n g i j = g i j + g (i + 1) j + g i (j + 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_corner_tr {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h1 : i = 0) (h4 : j + 1 = n) (h : 1 < n) :
    nb n g i j = g i j + g (i + 1) j + g i (j - 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_corner_bl {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h2 : i + 1 = n) (h3 : j = 0) (h : 1 < n) :
    nb n g i j = g i j + g (i - 1) j + g i (j + 1) := by
  unfold nb; split_ifs <;> omega

theorem nb_corner_br {n : ℕ} (g : ℕ → ℕ → ℕ) {i j : ℕ} (h2 : i + 1 = n) (h4 : j + 1 = n)
    (h : 1 < n) :
    nb n g i j = g i j + g (i - 1) j + g i (j - 1) := by
  unfold nb; split_ifs <;> omega

/-! ### Double counting: `∑ nb + (four boundary lines) = 5 * gridSum` -/

theorem shift_down (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (m + 1), if 0 < i then f (i - 1) else 0) + f m = ∑ i ∈ range (m + 1), f i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp

theorem shift_up (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (m + 1), if i + 1 < m + 1 then f (i + 1) else 0) + f 0
      = ∑ i ∈ range (m + 1), f i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' f]
  simp only [lt_self_iff_false, if_false, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (by simp at hi; omega)]

theorem ite_sum {m : ℕ} (c : Prop) [Decidable c] (f : ℕ → ℕ) :
    (∑ j ∈ range m, if c then f j else 0) = if c then ∑ j ∈ range m, f j else 0 := by
  split_ifs <;> simp

/-- Boundary weight: the four boundary lines (corners counted twice). -/
def bdry (n : ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  (∑ j ∈ range n, g 0 j) + (∑ j ∈ range n, g (n - 1) j)
    + (∑ i ∈ range n, g i 0) + (∑ i ∈ range n, g i (n - 1))

/-- Sparse 1D boundary sum evaluator: reduces `∑ j ∈ range n, f j` to `(L.map f).sum`
for any duplicate-free list `L` of active indices `< n` (`omega` closes `L.Nodup` & bounds!). -/
theorem sum_range_of_nodup_list {n : ℕ} (f : ℕ → ℕ) (L : List ℕ)
    (hnodup : L.Nodup) (hlt : ∀ x ∈ L, x < n)
    (hzero : ∀ j < n, j ∉ L → f j = 0) :
    (∑ j ∈ range n, f j) = (L.map f).sum := by
  have hsub : L.toFinset ⊆ range n := by
    intro x hx
    exact Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  rw [← Finset.sum_subset hsub]
  · clear hsub hlt hzero
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.nodup_cons] at hnodup
      rw [List.toFinset_cons, Finset.sum_insert (by simp [hnodup.1]), List.map_cons,
        List.sum_cons, ih hnodup.2]
  · intro j hj hnot
    exact hzero j (Finset.mem_range.mp hj) (fun hm => hnot (List.mem_toFinset.mpr hm))

theorem double_count (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ → ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, nb n g i j) + bdry n g
      = 5 * ∑ i ∈ range n, ∑ j ∈ range n, g i j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold nb bdry
  simp only [Finset.sum_add_distrib, ite_sum, Nat.add_sub_cancel]
  have hB := shift_down m (fun i => ∑ j ∈ range (m + 1), g i j)
  have hC := shift_up m (fun i => ∑ j ∈ range (m + 1), g i j)
  have hD : (∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if 0 < j then g i (j - 1) else 0)
      + (∑ i ∈ range (m + 1), g i m) = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), g i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => shift_down m (g i))
  have hE : (∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if j + 1 < m + 1 then g i (j + 1) else 0)
      + (∑ i ∈ range (m + 1), g i 0) = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), g i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => shift_up m (g i))
  omega

/-! ### Ceiling arithmetic -/

theorem le_ceil_of {n G : ℕ} (h : 10 * G + n ^ 2 ≤ n ^ 4 + 23) :
    G ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  rcases Nat.eq_zero_or_pos G with hG | hG
  · omega
  have h1 : G - 1 < Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
    rw [Nat.lt_ceil, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10)]
    have hq : (10 * G + n ^ 2 : ℚ) ≤ (n : ℚ) ^ 4 + 23 := by exact_mod_cast h
    have hc : ((G - 1 : ℕ) : ℚ) = (G : ℚ) - 1 := by
      rw [Nat.cast_sub hG]; simp
    rw [hc]
    linarith
  omega

/-! ### Injectivity helpers -/

theorem inj_of_decode {n : ℕ} (g : ℕ → ℕ → ℕ) (dec : ℕ → ℕ × ℕ)
    (hdec : ∀ i j, i < n → j < n → dec (nb n g i j) = (i, j)) :
    ∀ i j i' j', i < n → j < n → i' < n → j' < n → nb n g i j = nb n g i' j' →
      i = i' ∧ j = j' := by
  intro i j i' j' hi hj hi' hj' he
  have h1 := hdec i j hi hj
  have h2 := hdec i' j' hi' hj'
  rw [he, h2] at h1
  exact ⟨(Prod.ext_iff.mp h1).1.symm, (Prod.ext_iff.mp h1).2.symm⟩

/-- Lee-block pattern: `nb = 5 * K + r` with `r < 5`, and `(K, r)` determines the cell. -/
theorem inj_of_block {n : ℕ} (g : ℕ → ℕ → ℕ) (K r : ℕ → ℕ → ℕ)
    (hS : ∀ i j, i < n → j < n → nb n g i j = 5 * K i j + r i j)
    (hr : ∀ i j, i < n → j < n → r i j < 5)
    (hKr : ∀ i j i' j', i < n → j < n → i' < n → j' < n → K i j = K i' j' → r i j = r i' j' →
      i = i' ∧ j = j') :
    ∀ i j i' j', i < n → j < n → i' < n → j' < n → nb n g i j = nb n g i' j' →
      i = i' ∧ j = j' := by
  intro i j i' j' hi hj hi' hj' he
  have e1 := hS i j hi hj
  have e2 := hS i' j' hi' hj'
  have r1 := hr i j hi hj
  have r2 := hr i' j' hi' hj'
  exact hKr i j i' j' hi hj hi' hj' (by omega) (by omega)

/-- Shifted Lee-block pattern: `nb = h + 5 * K + r` with a constant offset `h` and `r < 5`. -/
theorem inj_of_block_shift {n : ℕ} (g : ℕ → ℕ → ℕ) (h : ℕ) (K r : ℕ → ℕ → ℕ)
    (hS : ∀ i j, i < n → j < n → nb n g i j = h + 5 * K i j + r i j)
    (hr : ∀ i j, i < n → j < n → r i j < 5)
    (hKr : ∀ i j i' j', i < n → j < n → i' < n → j' < n → K i j = K i' j' → r i j = r i' j' →
      i = i' ∧ j = j') :
    ∀ i j i' j', i < n → j < n → i' < n → j' < n → nb n g i j = nb n g i' j' →
      i = i' ∧ j = j' := by
  intro i j i' j' hi hj hi' hj' he
  have e1 := hS i j hi hj
  have e2 := hS i' j' hi' hj'
  have r1 := hr i j hi hj
  have r2 := hr i' j' hi' hj'
  exact hKr i j i' j' hi hj hi' hj' (by omega) (by omega)

/-- `nb` is additive in the grid. -/
theorem nb_add (n : ℕ) (g1 g2 : ℕ → ℕ → ℕ) (i j : ℕ) :
    nb n (fun a b => g1 a b + g2 a b) i j = nb n g1 i j + nb n g2 i j := by
  simp only [nb]; split_ifs <;> omega

/-- Division decoding by a variable modulus `K` (omega cannot do this itself). -/
theorem decode_lin {K a b : ℕ} (hb : b < K) : (a * K + b) / K = a ∧ (a * K + b) % K = b := by
  have hK : 0 < K := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Row-major index with variable width `m` is injective. -/
theorem idx_inj {m a t a' t' : ℕ} (ht : t < m) (ht' : t' < m) (h : a * m + t = a' * m + t') :
    a = a' ∧ t = t' := by
  have h1 := (decode_lin (a := a) ht).1
  have h2 := (decode_lin (a := a') ht')
  rw [h] at h1
  have ha : a = a' := by rw [← h1, h2.1]
  subst ha
  exact ⟨rfl, by omega⟩

/-- Row-major index bound with variable width `m`. -/
theorem idx_lt {m a t A : ℕ} (ha : a < A) (ht : t < m) : a * m + t < A * m := by
  have : (a + 1) * m ≤ A * m := Nat.mul_le_mul_right m ha
  nlinarith

/-! ### Main assembly -/

/-- Everything reduces to three ℕ-level facts about `nb n g` on `range n × range n`. -/
theorem assemble (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hinj : ∀ i j i' j', i < n → j < n → i' < n → j' < n → nb n g i j = nb n g i' j' →
      i = i' ∧ j = j')
    (hmem : ∀ i j, i < n → j < n → nb n g i j ∈ T)
    (hbound : 2 * (∑ x ∈ T, x) + 2 * bdry n g + n ^ 2 ≤ n ^ 4 + 23) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  refine ⟨toGrid n g, ?_, ?_⟩
  · intro p q hpq
    simp only [nsum_eq] at hpq
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ p.1.isLt p.2.isLt q.1.isLt q.2.isLt hpq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · apply le_ceil_of
    rw [gridSum_eq]
    have hdc := double_count n hn g
    have hS : (∑ i ∈ range n, ∑ j ∈ range n, nb n g i j) ≤ ∑ x ∈ T, x := by
      rw [← Finset.sum_product' (range n) (range n) (fun i j => nb n g i j)]
      rw [← Finset.sum_image (f := fun x => x) (g := fun p : ℕ × ℕ => nb n g p.1 p.2)]
      · apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact hmem _ _ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
      · intro p hp q hq hpq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        obtain ⟨h3, h4⟩ := Finset.mem_product.mp hq
        obtain ⟨e1, e2⟩ := hinj _ _ _ _ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
          (Finset.mem_range.mp h3) (Finset.mem_range.mp h4) hpq
        exact Prod.ext e1 e2
    omega

/-- Specialisation to sums forming (a subset of) `range (n^2)`: only `2 * bdry ≤ 23` remains. -/
theorem assemble_range (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ → ℕ)
    (hinj : ∀ i j i' j', i < n → j < n → i' < n → j' < n → nb n g i j = nb n g i' j' →
      i = i' ∧ j = j')
    (hlt : ∀ i j, i < n → j < n → nb n g i j < n ^ 2)
    (hbound : 2 * bdry n g ≤ 23) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  apply assemble n hn g (range (n ^ 2)) hinj (fun i j hi hj => Finset.mem_range.mpr (hlt i j hi hj))
  have h := Finset.sum_range_id_mul_two (n ^ 2)
  have h2 : n ^ 2 * (n ^ 2 - 1) + n ^ 2 = n ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    calc n ^ 2 * (n ^ 2 - 1) + n ^ 2 = n ^ 2 * (n ^ 2 - 1 + 1) := by ring
      _ = n ^ 4 := by rw [Nat.sub_add_cancel this]; ring
  omega

end A340630Lib
/-! ### Rank & Shifted-Block Frame Completion (zero interior K formulas needed!)
Copy this section right after `A340630Lib` in `proofs/oeis-a340630.R1.H1.lean` or `H2.lean`.
No double-quote characters, zero sorry, zero warnings. -/

namespace A340630Rank
open Finset OMA.S_oeis_a340630 A340630Lib

/-- Standard 5×5 Lee base tile `f0` of weight 10. -/
def f0 (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 4 then 1 else if a = 1 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then 1 else
  if a = 1 ∧ b = 4 then 2 else if a = 2 ∧ b = 1 then 1 else if a = 3 ∧ b = 2 then 3 else
  if a = 3 ∧ b = 4 then 1 else 0

/-- Torus neighborhood sum table `T` of `f0`. -/
def T (a b : ℕ) : ℕ :=
  if a = 0 then (if b = 0 then 2 else if b = 1 then 1 else if b = 2 then 0 else if b = 3 then 1 else 3)
  else if a = 1 then (if b = 0 then 4 else if b = 1 then 3 else if b = 2 then 1 else if b = 3 then 2 else 4)
  else if a = 2 then (if b = 0 then 2 else if b = 1 then 2 else if b = 2 then 4 else if b = 3 then 0 else 3)
  else if a = 3 then (if b = 0 then 1 else if b = 1 then 4 else if b = 2 then 3 else if b = 3 then 4 else 1)
  else (if b = 0 then 0 else if b = 1 then 0 else if b = 2 then 3 else if b = 3 then 0 else 2)

theorem tile_local_fin : ∀ a b : Fin 5,
    f0 a.val b.val + f0 ((a.val + 4) % 5) b.val + f0 ((a.val + 1) % 5) b.val
      + f0 a.val ((b.val + 4) % 5) + f0 a.val ((b.val + 1) % 5) = T a.val b.val := by
  decide

theorem T_lt_fin : ∀ a b : Fin 5, T a.val b.val < 5 := by decide

theorem T_lt {a b : ℕ} (ha : a < 5) (hb : b < 5) : T a b < 5 :=
  T_lt_fin ⟨a, ha⟩ ⟨b, hb⟩

/-- Phase-shifted periodic tile `tile du dv i j = f0 ((i + du) % 5) ((j + dv) % 5)`. -/
def tile (du dv i j : ℕ) : ℕ := f0 ((i + du) % 5) ((j + dv) % 5)

/-- Phase-shifted local sum residue `Tres du dv i j = T ((i + du) % 5) ((j + dv) % 5) < 5`. -/
def Tres (du dv i j : ℕ) : ℕ := T ((i + du) % 5) ((j + dv) % 5)

theorem Tres_lt (du dv i j : ℕ) : Tres du dv i j < 5 :=
  T_lt (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

/-- If `gF` agrees with `tile du dv` on the 5-cell cross around an interior `(i, j)`,
then `nb n gF i j = Tres du dv i j`. -/
theorem nb_eq_Tres_of_local {n du dv i j : ℕ} {gF : ℕ → ℕ → ℕ}
    (h1 : 0 < i) (h2 : i + 1 < n) (h3 : 0 < j) (h4 : j + 1 < n)
    (e0 : gF i j = tile du dv i j)
    (e1 : gF (i - 1) j = tile du dv (i - 1) j)
    (e2 : gF (i + 1) j = tile du dv (i + 1) j)
    (e3 : gF i (j - 1) = tile du dv i (j - 1))
    (e4 : gF i (j + 1) = tile du dv i (j + 1)) :
    nb n gF i j = Tres du dv i j := by
  rw [nb_interior _ h1 h2 h3 h4, e0, e1, e2, e3, e4]
  unfold tile Tres
  have m1 : (i - 1 + du) % 5 = ((i + du) % 5 + 4) % 5 := by omega
  have m2 : (i + 1 + du) % 5 = ((i + du) % 5 + 1) % 5 := by omega
  have m3 : (j - 1 + dv) % 5 = ((j + dv) % 5 + 4) % 5 := by omega
  have m4 : (j + 1 + dv) % 5 = ((j + dv) % 5 + 1) % 5 := by omega
  rw [m1, m2, m3, m4]
  exact tile_local_fin ⟨(i + du) % 5, Nat.mod_lt _ (by norm_num)⟩
    ⟨(j + dv) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Quantifier-free coverage test: is `(i, j)` in the closed 1-ball of a protected Lee center? -/
def isCov (du dv : ℕ) (P : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if (i + du + 2 * (j + dv)) % 5 = 0 then P i j
  else if (i + du + 2 * (j + dv)) % 5 = 1 then decide (0 < i) && P (i - 1) j
  else if (i + du + 2 * (j + dv)) % 5 = 4 then P (i + 1) j
  else if (i + du + 2 * (j + dv)) % 5 = 2 then decide (0 < j) && P i (j - 1)
  else P i (j + 1)

/-- Candidate center row of `(i, j)` in the `(du, dv)` Lee lattice. -/
def cenI (du dv i j : ℕ) : ℕ :=
  if (i + du + 2 * (j + dv)) % 5 = 1 then i - 1
  else if (i + du + 2 * (j + dv)) % 5 = 4 then i + 1 else i

/-- Candidate center column of `(i, j)` in the `(du, dv)` Lee lattice. -/
def cenJ (du dv i j : ℕ) : ℕ :=
  if (i + du + 2 * (j + dv)) % 5 = 2 then j - 1
  else if (i + du + 2 * (j + dv)) % 5 = 3 then j + 1 else j

/-- Patch grid adding `val a b` at protected centers `P a b = true` and `0` elsewhere. -/
def patch (P : ℕ → ℕ → Bool) (val : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  if P a b = true then val a b else 0

theorem patch_eq_zero_of_not_in {n du dv : ℕ} {P : ℕ → ℕ → Bool}
    (hP : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    {a b : ℕ} (h : ¬ (0 < a ∧ a + 1 < n ∧ 0 < b ∧ b + 1 < n ∧ (a + du + 2 * (b + dv)) % 5 = 0))
    (val : ℕ → ℕ → ℕ) :
    patch P val a b = 0 := by
  unfold patch
  cases hp : P a b
  · rfl
  · exact False.elim (h (hP a b hp))

/-- Boundary sum is unchanged by any patch on strictly interior centers. -/
theorem bdry_add_patch {n du dv : ℕ} {P : ℕ → ℕ → Bool} (gF val : ℕ → ℕ → ℕ)
    (hP : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0) :
    bdry n (fun a b => gF a b + patch P val a b) = bdry n gF := by
  unfold bdry
  have h1 : ∀ j ∈ range n, gF 0 j + patch P val 0 j = gF 0 j := by
    intro j _; rw [patch_eq_zero_of_not_in hP (by omega)]; omega
  have h2 : ∀ j ∈ range n, gF (n - 1) j + patch P val (n - 1) j = gF (n - 1) j := by
    intro j _; rw [patch_eq_zero_of_not_in hP (by omega)]; omega
  have h3 : ∀ i ∈ range n, gF i 0 + patch P val i 0 = gF i 0 := by
    intro i _; rw [patch_eq_zero_of_not_in hP (by omega)]; omega
  have h4 : ∀ i ∈ range n, gF i (n - 1) + patch P val i (n - 1) = gF i (n - 1) := by
    intro i _; rw [patch_eq_zero_of_not_in hP (by omega)]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    Finset.sum_congr rfl h4]

/-- Exact neighborhood sum of a center patch: `val (cenI, cenJ)` on covered cells, `0` on uncovered! -/
theorem nb_patch {n du dv : ℕ} {P : ℕ → ℕ → Bool} (val : ℕ → ℕ → ℕ)
    (hP : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    {i j : ℕ} :
    nb n (patch P val) i j =
      if isCov du dv P i j = true then val (cenI du dv i j) (cenJ du dv i j) else 0 := by
  have z0 : (i + du + 2 * (j + dv)) % 5 ≠ 0 → patch P val i j = 0 := fun h =>
    patch_eq_zero_of_not_in hP (by omega) val
  have z1 : ¬ (0 < i ∧ (i + du + 2 * (j + dv)) % 5 = 1) →
      (if 0 < i then patch P val (i - 1) j else 0) = 0 := by
    intro h; split_ifs with hi
    · exact patch_eq_zero_of_not_in hP (by omega) val
    · rfl
  have z2 : (i + du + 2 * (j + dv)) % 5 ≠ 4 →
      (if i + 1 < n then patch P val (i + 1) j else 0) = 0 := by
    intro h; split_ifs with hi
    · exact patch_eq_zero_of_not_in hP (by omega) val
    · rfl
  have z3 : ¬ (0 < j ∧ (i + du + 2 * (j + dv)) % 5 = 2) →
      (if 0 < j then patch P val i (j - 1) else 0) = 0 := by
    intro h; split_ifs with hj
    · exact patch_eq_zero_of_not_in hP (by omega) val
    · rfl
  have z4 : (i + du + 2 * (j + dv)) % 5 ≠ 3 →
      (if j + 1 < n then patch P val i (j + 1) else 0) = 0 := by
    intro h; split_ifs with hj
    · exact patch_eq_zero_of_not_in hP (by omega) val
    · rfl
  unfold nb isCov cenI cenJ
  have hr : (i + du + 2 * (j + dv)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (i + du + 2 * (j + dv)) % 5 = 0 ∨ (i + du + 2 * (j + dv)) % 5 = 1 ∨
      (i + du + 2 * (j + dv)) % 5 = 4 ∨ (i + du + 2 * (j + dv)) % 5 = 2 ∨
      (i + du + 2 * (j + dv)) % 5 = 3) with h | h | h | h | h
  · simp only [h, ↓reduceIte, z1 (by omega), z2 (by omega), z3 (by omega), z4 (by omega), add_zero]
    unfold patch; rfl
  · simp only [h, (by decide : (1 = 0) = False), ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      z0 (by omega), z2 (by omega), z3 (by omega), z4 (by omega), zero_add, add_zero]
    by_cases hi : 0 < i
    · simp [hi, patch]
    · simp [hi]
  · simp only [h, (by decide : (4 = 0) = False), (by decide : (4 = 1) = False), ↓reduceIte,
      z0 (by omega), z1 (by omega), z3 (by omega), z4 (by omega), zero_add, add_zero]
    cases hp : P (i + 1) j
    · simp [patch, hp]
    · have hin := (hP (i + 1) j hp).2.1
      have hi1 : i + 1 < n := by omega
      simp [patch, hp, hi1]
  · simp only [h, (by decide : (2 = 0) = False), (by decide : (2 = 1) = False),
      (by decide : (2 = 4) = False), ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      z0 (by omega), z1 (by omega), z2 (by omega), z4 (by omega), zero_add, add_zero]
    by_cases hj : 0 < j
    · simp [hj, patch]
    · simp [hj]
  · simp only [h, (by decide : (3 = 0) = False), (by decide : (3 = 1) = False),
      (by decide : (3 = 4) = False), (by decide : (3 = 2) = False), ↓reduceIte,
      z0 (by omega), z1 (by omega), z2 (by omega), z3 (by omega), zero_add]
    cases hp : P i (j + 1)
    · simp [patch, hp]
    · have hjn := (hP i (j + 1) hp).2.2.2.1
      have hj1 : j + 1 < n := by omega
      simp [patch, hp, hj1]

/-- When `isCov du dv P i j = true`, `(cenI, cenJ)` satisfies `P = true`. -/
theorem cen_mem_of_isCov {du dv i j : ℕ} {P : ℕ → ℕ → Bool}
    (hc : isCov du dv P i j = true) :
    P (cenI du dv i j) (cenJ du dv i j) = true := by
  unfold isCov at hc
  unfold cenI cenJ
  have hr : (i + du + 2 * (j + dv)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (i + du + 2 * (j + dv)) % 5 = 0 ∨ (i + du + 2 * (j + dv)) % 5 = 1 ∨
      (i + du + 2 * (j + dv)) % 5 = 4 ∨ (i + du + 2 * (j + dv)) % 5 = 2 ∨
      (i + du + 2 * (j + dv)) % 5 = 3) with h | h | h | h | h <;>
    simp_all

/-- Rectangular margin helper: if every protected center lies in `[M, n - M)` (`M ≥ 2`) and
`gF = tile du dv` on `[M - 2, n - (M - 2))²`, then every covered cell has `nb n gF = Tres`! -/
theorem cov_base_of_margin {n du dv M : ℕ} {P : ℕ → ℕ → Bool} {gF : ℕ → ℕ → ℕ}
    (hM : 2 ≤ M)
    (hP_box : ∀ ci cj, P ci cj = true →
      M ≤ ci ∧ ci + M < n ∧ M ≤ cj ∧ cj + M < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    (hgF : ∀ a b, M - 2 ≤ a → a + (M - 2) < n → M - 2 ≤ b → b + (M - 2) < n →
      gF a b = tile du dv a b)
    {i j : ℕ} (hc : isCov du dv P i j = true) :
    nb n gF i j = Tres du dv i j := by
  have hcen := hP_box _ _ (cen_mem_of_isCov hc)
  have hbounds : M - 1 ≤ i ∧ i + (M - 1) < n ∧ M - 1 ≤ j ∧ j + (M - 1) < n := by
    unfold isCov at hc
    unfold cenI cenJ at hcen
    have hr : (i + du + 2 * (j + dv)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : (i + du + 2 * (j + dv)) % 5 = 0 ∨ (i + du + 2 * (j + dv)) % 5 = 1 ∨
        (i + du + 2 * (j + dv)) % 5 = 4 ∨ (i + du + 2 * (j + dv)) % 5 = 2 ∨
        (i + du + 2 * (j + dv)) % 5 = 3) with h | h | h | h | h <;>
      simp_all <;> omega
  exact nb_eq_Tres_of_local (by omega) (by omega) (by omega) (by omega)
    (hgF _ _ (by omega) (by omega) (by omega) (by omega))
    (hgF _ _ (by omega) (by omega) (by omega) (by omega))
    (hgF _ _ (by omega) (by omega) (by omega) (by omega))
    (hgF _ _ (by omega) (by omega) (by omega) (by omega))
    (hgF _ _ (by omega) (by omega) (by omega) (by omega))

/-- Within the same Lee cross, `Tres` separates all 5 cells. -/
def cenIr (a b : ℕ) : ℕ :=
  if (a + 2 * b) % 5 = 1 then (a + 4) % 5 else if (a + 2 * b) % 5 = 4 then (a + 1) % 5 else a
def cenJr (a b : ℕ) : ℕ :=
  if (a + 2 * b) % 5 = 2 then (b + 4) % 5 else if (a + 2 * b) % 5 = 3 then (b + 1) % 5 else b

theorem cross_sep_fin : ∀ a b a' b' : Fin 5,
    cenIr a.val b.val = cenIr a'.val b'.val → cenJr a.val b.val = cenJr a'.val b'.val →
      T a.val b.val = T a'.val b'.val →
      (a.val + 2 * b.val) % 5 = (a'.val + 2 * b'.val) % 5 := by
  decide

theorem same_cross_inj {du dv i j i' j' : ℕ} {P : ℕ → ℕ → Bool}
    (hc : isCov du dv P i j = true) (hc' : isCov du dv P i' j' = true)
    (hI : cenI du dv i j = cenI du dv i' j')
    (hJ : cenJ du dv i j = cenJ du dv i' j')
    (hT : Tres du dv i j = Tres du dv i' j') :
    i = i' ∧ j = j' := by
  have pos1 : (i + du + 2 * (j + dv)) % 5 = 1 → 0 < i := by
    intro h; unfold isCov at hc; simp [h] at hc; exact hc.1
  have pos2 : (i + du + 2 * (j + dv)) % 5 = 2 → 0 < j := by
    intro h; unfold isCov at hc; simp [h] at hc; exact hc.1
  have pos1' : (i' + du + 2 * (j' + dv)) % 5 = 1 → 0 < i' := by
    intro h; unfold isCov at hc'; simp [h] at hc'; exact hc'.1
  have pos2' : (i' + du + 2 * (j' + dv)) % 5 = 2 → 0 < j' := by
    intro h; unfold isCov at hc'; simp [h] at hc'; exact hc'.1
  have mI : (cenI du dv i j + du) % 5 = cenIr ((i + du) % 5) ((j + dv) % 5) := by
    unfold cenI cenIr; split_ifs <;> omega
  have mJ : (cenJ du dv i j + dv) % 5 = cenJr ((i + du) % 5) ((j + dv) % 5) := by
    unfold cenJ cenJr; split_ifs <;> omega
  have mI' : (cenI du dv i' j' + du) % 5 = cenIr ((i' + du) % 5) ((j' + dv) % 5) := by
    unfold cenI cenIr; split_ifs <;> omega
  have mJ' : (cenJ du dv i' j' + dv) % 5 = cenJr ((i' + du) % 5) ((j' + dv) % 5) := by
    unfold cenJ cenJr; split_ifs <;> omega
  have hres : ((i + du) % 5 + 2 * ((j + dv) % 5)) % 5 =
      ((i' + du) % 5 + 2 * ((j' + dv) % 5)) % 5 :=
    cross_sep_fin ⟨(i + du) % 5, Nat.mod_lt _ (by norm_num)⟩
      ⟨(j + dv) % 5, Nat.mod_lt _ (by norm_num)⟩
      ⟨(i' + du) % 5, Nat.mod_lt _ (by norm_num)⟩
      ⟨(j' + dv) % 5, Nat.mod_lt _ (by norm_num)⟩
      (by rw [← mI, ← mI', hI]) (by rw [← mJ, ← mJ', hJ]) hT
  have hr_eq : (i + du + 2 * (j + dv)) % 5 = (i' + du + 2 * (j' + dv)) % 5 := by omega
  unfold cenI at hI
  unfold cenJ at hJ
  rw [hr_eq] at hI hJ
  split_ifs at hI hJ <;> omega

/-! ### Exact Cardinality Identity `U_set.card + 5 * I_set.card = n ^ 2` -/

def I_set (n : ℕ) (P : ℕ → ℕ → Bool) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter (fun c => P c.1 c.2 = true)

def C_set (n du dv : ℕ) (P : ℕ → ℕ → Bool) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter (fun p => isCov du dv P p.1 p.2 = true)

def U_set (n du dv : ℕ) (P : ℕ → ℕ → Bool) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter (fun p => isCov du dv P p.1 p.2 = false)

def crossPt (ci cj d : ℕ) : ℕ × ℕ :=
  if d = 0 then (ci, cj)
  else if d = 1 then (ci + 1, cj)
  else if d = 4 then (ci - 1, cj)
  else if d = 2 then (ci, cj + 1)
  else (ci, cj - 1)

theorem card_C_eq_five_mul_I {n du dv : ℕ} {P : ℕ → ℕ → Bool}
    (hP : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0) :
    (C_set n du dv P).card = 5 * (I_set n P).card := by
  have hbij : (I_set n P ×ˢ range 5).card = (C_set n du dv P).card := by
    apply Finset.card_bij (fun x _ => crossPt x.1.1 x.1.2 x.2)
    · rintro ⟨⟨ci, cj⟩, d⟩ hx
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hx
      have hp := (Finset.mem_filter.mp hc).2
      have hin := hP ci cj hp
      have hd5 : d < 5 := Finset.mem_range.mp hd
      simp only [C_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl | rfl
      · simp only [crossPt, ↓reduceIte]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; rw [if_pos hin.2.2.2.2]; exact hp
      · simp only [crossPt, (by decide : (1 = 0) = False), ↓reduceIte]
        have hr : (ci + 1 + du + 2 * (cj + dv)) % 5 = 1 := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, hp]
      · simp only [crossPt, (by decide : (4 = 0) = False), (by decide : (4 = 1) = False), ↓reduceIte]
        have hr : (ci - 1 + du + 2 * (cj + dv)) % 5 = 4 := by omega
        have heq : ci - 1 + 1 = ci := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, heq, hp]
      · simp only [crossPt, (by decide : (2 = 0) = False), (by decide : (2 = 1) = False),
          (by decide : (2 = 4) = False), ↓reduceIte]
        have hr : (ci + du + 2 * (cj + 1 + dv)) % 5 = 2 := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, hp]
      · simp only [crossPt, (by decide : (3 = 0) = False), (by decide : (3 = 1) = False),
          (by decide : (3 = 4) = False), (by decide : (3 = 2) = False), ↓reduceIte]
        have hr : (ci + du + 2 * (cj - 1 + dv)) % 5 = 3 := by omega
        have heq : cj - 1 + 1 = cj := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, heq, hp]
    · rintro ⟨⟨ci, cj⟩, d⟩ hx ⟨⟨ci', cj'⟩, d'⟩ hx' heq
      have hp := hP ci cj (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hp' := hP ci' cj' (Finset.mem_filter.mp (Finset.mem_product.mp hx').1).2
      have hd : d < 5 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
      have hd' : d' < 5 := Finset.mem_range.mp (Finset.mem_product.mp hx').2
      unfold crossPt at heq
      dsimp only at heq ⊢
      have h1 := (Prod.ext_iff.mp heq).1
      have h2 := (Prod.ext_iff.mp heq).2
      split_ifs at h1 h2
      all_goals (refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> (simp only; omega))
    · rintro ⟨i, j⟩ hp
      obtain ⟨hij, hc⟩ := Finset.mem_filter.mp hp
      dsimp only at hij hc
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have hi' : i < n := Finset.mem_range.mp hi
      have hj' : j < n := Finset.mem_range.mp hj
      have hcp := cen_mem_of_isCov hc
      have hin := hP _ _ hcp
      refine ⟨((cenI du dv i j, cenJ du dv i j), (i + du + 2 * (j + dv)) % 5), ?_, ?_⟩
      · simp only [I_set, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, hcp⟩, Nat.mod_lt _ (by norm_num)⟩
      · have hr : (i + du + 2 * (j + dv)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        unfold isCov at hc
        unfold crossPt cenI cenJ
        rcases (by omega : (i + du + 2 * (j + dv)) % 5 = 0 ∨ (i + du + 2 * (j + dv)) % 5 = 1 ∨
            (i + du + 2 * (j + dv)) % 5 = 4 ∨ (i + du + 2 * (j + dv)) % 5 = 2 ∨
            (i + du + 2 * (j + dv)) % 5 = 3) with h | h | h | h | h <;>
          simp_all <;> omega
  rw [← hbij, Finset.card_product, Finset.card_range, Nat.mul_comm]

theorem card_U_add_five_mul_I {n du dv : ℕ} {P : ℕ → ℕ → Bool}
    (hP : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0) :
    (U_set n du dv P).card + 5 * (I_set n P).card = n ^ 2 := by
  rw [← card_C_eq_five_mul_I hP]
  have hdisj : Disjoint (U_set n du dv P) (C_set n du dv P) := by
    rw [Finset.disjoint_left]
    intro p hpU hpC
    have h1 := (Finset.mem_filter.mp hpU).2
    have h2 := (Finset.mem_filter.mp hpC).2
    rw [h1] at h2; cases h2
  have hunion : U_set n du dv P ∪ C_set n du dv P = range n ×ˢ range n := by
    ext p
    simp only [U_set, C_set, Finset.mem_union, Finset.mem_filter]
    cases isCov du dv P p.1 p.2 <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product, Finset.card_range]
  ring

/-! ### 1D Rank-Gap Decomposition (`x_k = 5 * k + #{j < u : b_j ≤ k}`) -/

theorem card_filter_lt_orderEmb {S : Finset ℕ} (j : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl j)).card = j.val := by
  let e := S.orderEmbOfFin rfl
  have himg : Finset.image e (Finset.Iio j) = S.filter (· < e j) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl i, e.lt_iff_lt.mpr hi⟩
    · rintro ⟨hx, hlt⟩
      have hmem : x ∈ Finset.image e Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]; exact hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨i, e.lt_iff_lt.mp hlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

/-- Closed-form gap-5 block starts in `range N \ S` when `∀ x ∈ S, #(S < x) % 5 = x % 5`! -/
theorem gap5_blocks {S : Finset ℕ} {N m : ℕ}
    (hcard : S.card + 5 * m = N)
    (hrank : ∀ x ∈ S, (S.filter (· < x)).card % 5 = x % 5) :
    ∃ x_blk : Fin m → ℕ,
      (∀ k : Fin m, ∀ r < 5, x_blk k + r < N) ∧
      (∀ k : Fin m, ∀ r < 5, x_blk k + r ∉ S) ∧
      (∀ k₁ k₂ : Fin m, ∀ r₁ < 5, ∀ r₂ < 5, x_blk k₁ + r₁ = x_blk k₂ + r₂ →
        k₁ = k₂ ∧ r₁ = r₂) := by
  let u := S.card
  let e : Fin u ↪o ℕ := S.orderEmbOfFin rfl
  have hs_ge : ∀ j : Fin u, j.val ≤ e j := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ := e.lt_iff_lt.mpr (by simp [Fin.lt_def])
      have := ih (by omega)
      simp only at this ⊢
      omega
  have hs_mod : ∀ j : Fin u, (e j) % 5 = j.val % 5 := by
    intro j
    have h1 := hrank (e j) (Finset.orderEmbOfFin_mem S rfl j)
    rw [card_filter_lt_orderEmb j] at h1
    exact h1.symm
  let b : ℕ → ℕ := fun j => if hj : j < u then (e ⟨j, hj⟩ - j) / 5 else 0
  have hb_eq : ∀ j : Fin u, e j = j.val + 5 * b j.val := by
    intro j
    have hge := hs_ge j
    have hmd := hs_mod j
    simp only [b, j.isLt, ↓reduceDIte, Fin.eta]
    omega
  have hb_step : ∀ j, j + 1 < u → b j ≤ b (j + 1) := by
    intro j hj
    have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ := e.lt_iff_lt.mpr (by simp [Fin.lt_def])
    have e1 := hb_eq ⟨j, by omega⟩
    have e2 := hb_eq ⟨j + 1, hj⟩
    simp only at e1 e2
    omega
  have hb_mono : ∀ i j, i ≤ j → j < u → b i ≤ b j := by
    intro i j hij hju
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hb_step j hju)
  let cnt : ℕ → ℕ := fun k => ((range u).filter (fun j => b j ≤ k)).card
  refine ⟨fun k => 5 * k.val + cnt k.val, ?_, ?_, ?_⟩
  · intro k r hr
    have hcnt : cnt k.val ≤ u := (Finset.card_filter_le (range u) _).trans (by simp)
    have hk : k.val < m := k.isLt
    dsimp only
    omega
  · intro k r hr hmem
    have hmem' : 5 * k.val + cnt k.val + r ∈ Finset.image e Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hmem
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmem'
    rw [hb_eq j₀] at hj₀
    by_cases hbk : b j₀.val ≤ k.val
    · have hsub1 : range (j₀.val + 1) ⊆ (range u).filter (fun j => b j ≤ k.val) := by
        intro i hi
        have hi' : i ≤ j₀.val := by simp at hi; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (hb_mono i j₀.val hi' j₀.isLt).trans hbk⟩
      have hge1 : j₀.val + 1 ≤ cnt k.val := by
        have := Finset.card_le_card hsub1
        simpa using this
      omega
    · have hsub2 : (range u).filter (fun j => b j ≤ k.val) ⊆ range j₀.val := by
        intro i hi
        obtain ⟨hiu, hib⟩ := Finset.mem_filter.mp hi
        rw [Finset.mem_range]
        by_contra hni
        have hji : j₀.val ≤ i := by omega
        exact hbk ((hb_mono j₀.val i hji (Finset.mem_range.mp hiu)).trans hib)
      have hle2 : cnt k.val ≤ j₀.val := by
        have := Finset.card_le_card hsub2
        simpa using this
      omega
  · intro k₁ k₂ r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have hcnt_mono : ∀ a c, a ≤ c → cnt a ≤ cnt c := by
      intro a c hac
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hiu, hia⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiu, hia.trans hac⟩
    rcases lt_trichotomy k₁.val k₂.val with hlt | heqk | hgt
    · have := hcnt_mono k₁.val k₂.val (by omega)
      omega
    · rw [heqk] at heq
      exact ⟨Fin.ext heqk, by omega⟩
    · have := hcnt_mono k₂.val k₁.val (by omega)
      omega

/-! ### Master Frame Completion Theorem (`assemble_from_SU`) -/

/-- Master Frame Completion Theorem:
Give ONLY the frame grid `gF : ℕ → ℕ → ℕ`, phase `(du, dv)`, and protected center mask `P`.
No interior block-quotient formula `K` is needed at all! -/
theorem assemble_from_SU (n : ℕ) (hn : 0 < n) (du dv : ℕ)
    (P : ℕ → ℕ → Bool) (gF : ℕ → ℕ → ℕ)
    (hP_in : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    (hP_base : ∀ i j, i < n → j < n → isCov du dv P i j = true →
      nb n gF i j = Tres du dv i j)
    (hU_inj : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov du dv P i j = false → isCov du dv P i' j' = false →
      nb n gF i j = nb n gF i' j' → i = i' ∧ j = j')
    (hU_lt : ∀ i j, i < n → j < n → isCov du dv P i j = false → nb n gF i j < n ^ 2)
    (hSU_rank : ∀ x ∈ (U_set n du dv P).image (fun p => nb n gF p.1 p.2),
      (((U_set n du dv P).image (fun p => nb n gF p.1 p.2)).filter (· < x)).card % 5 = x % 5)
    (hbdry : 2 * bdry n gF ≤ 23) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  classical
  let SU := (U_set n du dv P).image (fun p => nb n gF p.1 p.2)
  have hSU_card : SU.card = (U_set n du dv P).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hp1
    obtain ⟨hqi, hqj⟩ := Finset.mem_product.mp hq1
    obtain ⟨e1, e2⟩ := hU_inj p.1 p.2 q.1 q.2 (Finset.mem_range.mp hpi)
      (Finset.mem_range.mp hpj) (Finset.mem_range.mp hqi) (Finset.mem_range.mp hqj) hp2 hq2 hpq
    exact Prod.ext e1 e2
  have hSU_lt : ∀ x ∈ SU, x < n ^ 2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hp1
    exact hU_lt p.1 p.2 (Finset.mem_range.mp hpi) (Finset.mem_range.mp hpj) hp2
  have htot : SU.card + 5 * (I_set n P).card = n ^ 2 := by
    rw [hSU_card]; exact card_U_add_five_mul_I hP_in
  obtain ⟨x_blk, hx_lt, hx_notMem, hx_inj⟩ := gap5_blocks htot hSU_rank
  let eqI : ↥(I_set n P) ≃ Fin (I_set n P).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (I_set n P))
  let val : ℕ → ℕ → ℕ := fun a b =>
    if hmem : (a, b) ∈ I_set n P then x_blk (eqI ⟨(a, b), hmem⟩) else 0
  let g : ℕ → ℕ → ℕ := fun a b => gF a b + patch P val a b
  have hnb_cov : ∀ i j, i < n → j < n → ∀ hc : isCov du dv P i j = true,
      ∃ k : Fin (I_set n P).card,
        (eqI.symm k).1 = (cenI du dv i j, cenJ du dv i j) ∧
        nb n g i j = x_blk k + Tres du dv i j := by
    intro i j hi hj hc
    have hcp := cen_mem_of_isCov hc
    have hin := hP_in _ _ hcp
    have hmemI : (cenI du dv i j, cenJ du dv i j) ∈ I_set n P := by
      simp only [I_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hin.2.1.trans_le (Nat.le_refl n) |> fun _ => by omega, by omega⟩, hcp⟩
    let k := eqI ⟨(cenI du dv i j, cenJ du dv i j), hmemI⟩
    refine ⟨k, by simp [k], ?_⟩
    rw [nb_add, hP_base i j hi hj hc, nb_patch val hP_in, if_pos hc]
    simp only [val, hmemI, ↓reduceDIte, k]
    omega
  have hnb_uncov : ∀ i j, isCov du dv P i j = false → nb n g i j = nb n gF i j := by
    intro i j hc
    rw [nb_add, nb_patch val hP_in, if_neg (by simp [hc]), add_zero]
  have hmem_SU : ∀ i j, i < n → j < n → isCov du dv P i j = false → nb n gF i j ∈ SU := by
    intro i j hi hj hc
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hc⟩, rfl⟩
  apply assemble_range n hn g
  · intro i j i' j' hi hj hi' hj' heq
    cases hc : isCov du dv P i j <;> cases hc' : isCov du dv P i' j'
    · rw [hnb_uncov i j hc, hnb_uncov i' j' hc'] at heq
      exact hU_inj i j i' j' hi hj hi' hj' hc hc' heq
    · obtain ⟨k', _, hk'⟩ := hnb_cov i' j' hi' hj' hc'
      rw [hnb_uncov i j hc, hk'] at heq
      exact False.elim (hx_notMem k' _ (Tres_lt du dv i' j') (heq ▸ hmem_SU i j hi hj hc))
    · obtain ⟨k, _, hk⟩ := hnb_cov i j hi hj hc
      rw [hk, hnb_uncov i' j' hc'] at heq
      exact False.elim (hx_notMem k _ (Tres_lt du dv i j) (heq.symm ▸ hmem_SU i' j' hi' hj' hc'))
    · obtain ⟨k, hck, hk⟩ := hnb_cov i j hi hj hc
      obtain ⟨k', hck', hk'⟩ := hnb_cov i' j' hi' hj' hc'
      rw [hk, hk'] at heq
      obtain ⟨rfl, hTeq⟩ := hx_inj k k' _ (Tres_lt du dv i j) _ (Tres_lt du dv i' j') heq
      rw [hck'] at hck
      exact same_cross_inj hc hc' (Prod.ext_iff.mp hck).1.symm (Prod.ext_iff.mp hck).2.symm hTeq
  · intro i j hi hj
    cases hc : isCov du dv P i j
    · rw [hnb_uncov i j hc]; exact hU_lt i j hi hj hc
    · obtain ⟨k, _, hk⟩ := hnb_cov i j hi hj hc
      rw [hk]; exact hx_lt k _ (Tres_lt du dv i j)
  · rw [bdry_add_patch gF val hP_in]; exact hbdry

/-! ### Specialization 1: Complete Shifted 5-Blocks (`assemble_shifted_frame`)
Zero sorting, zero `rk`, zero counting of `U` or `I`! -/

theorem su_rank_of_shifted_blocks {SU : Finset ℕ} {h : ℕ}
    (h_low : ∀ r < h, r ∈ SU)
    (h_blk : ∀ v ∈ SU, h ≤ v → ∀ r < 5, h + 5 * ((v - h) / 5) + r ∈ SU) :
    ∀ x ∈ SU, (SU.filter (· < x)).card % 5 = x % 5 := by
  intro x hx
  by_cases hxh : x < h
  · have heq : SU.filter (· < x) = range x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hy => hy.2, fun hy => ⟨h_low y (by omega), hy⟩⟩
    rw [heq, Finset.card_range]
  · let q := (x - h) / 5
    let r₀ := (x - h) % 5
    have hx_eq : x = h + 5 * q + r₀ := by omega
    have hr₀ : r₀ < 5 := Nat.mod_lt _ (by norm_num)
    let Q_lt := (SU.filter (fun y => h ≤ y ∧ (y - h) / 5 < q)).image (fun y => (y - h) / 5)
    let A := range h
    let B := SU.filter (fun y => h ≤ y ∧ (y - h) / 5 < q)
    let C := (range r₀).image (fun r => h + 5 * q + r)
    have hpart : SU.filter (· < x) = A ∪ (B ∪ C) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, A, B, C, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hy, hlt⟩
        by_cases hyh : y < h
        · exact Or.inl hyh
        · by_cases hyq : (y - h) / 5 < q
          · exact Or.inr (Or.inl ⟨hy, by omega, hyq⟩)
          · have hqe : (y - h) / 5 = q := by omega
            exact Or.inr (Or.inr ⟨(y - h) % 5, by omega, by omega⟩)
      · rintro (hy | ⟨hy, hyh, hyq⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨h_low y hy, by omega⟩
        · exact ⟨hy, by omega⟩
        · exact ⟨h_blk x hx (by omega) r (by omega), by omega⟩
    have hdAB : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro y hyA hyBC
      simp only [A, B, C, Finset.mem_range, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image] at hyA hyBC
      rcases hyBC with ⟨_, hyh, _⟩ | ⟨r, _, rfl⟩ <;> omega
    have hdBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro y hyB hyC
      simp only [B, C, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hyB hyC
      obtain ⟨r, hr, rfl⟩ := hyC
      have : (h + 5 * q + r - h) / 5 = q := by omega
      omega
    have hB_card : B.card = 5 * Q_lt.card := by
      have hbij : (Q_lt ×ˢ range 5).card = B.card := by
        apply Finset.card_bij (fun p _ => h + 5 * p.1 + p.2)
        · rintro ⟨q', r⟩ hp
          obtain ⟨hq', hr⟩ := Finset.mem_product.mp hp
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq'
          obtain ⟨hyS, hyh, hyq⟩ := Finset.mem_filter.mp hy
          have hr5 : r < 5 := Finset.mem_range.mp hr
          exact Finset.mem_filter.mpr ⟨h_blk y hyS hyh r hr5, by omega, by omega⟩
        · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
          have hr₁ : r₁ < 5 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
          have hr₂ : r₂ < 5 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
          exact Prod.ext (by omega) (by omega)
        · intro y hyB
          obtain ⟨hyS, hyh, hyq⟩ := Finset.mem_filter.mp hyB
          refine ⟨((y - h) / 5, (y - h) % 5), ?_, by omega⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨y, hyB, rfl⟩,
            Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
      rw [← hbij, Finset.card_product, Finset.card_range, Nat.mul_comm]
    have hC_card : C.card = r₀ := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
    rw [hpart, Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hdBC,
      Finset.card_range, hB_card, hC_card]
    omega

/-- Top-level Shifted 5-Block Frame Theorem:
Uncovered cells hit `{0 .. n^2 % 5 - 1}` plus complete shifted 5-blocks `{h + 5q .. h + 5q + 4}`! -/
theorem assemble_shifted_frame (n : ℕ) (hn : 0 < n) (du dv : ℕ)
    (P : ℕ → ℕ → Bool) (gF : ℕ → ℕ → ℕ)
    (hP_in : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    (hP_base : ∀ i j, i < n → j < n → isCov du dv P i j = true →
      nb n gF i j = Tres du dv i j)
    (hU_inj : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov du dv P i j = false → isCov du dv P i' j' = false →
      nb n gF i j = nb n gF i' j' → i = i' ∧ j = j')
    (hU_lt : ∀ i j, i < n → j < n → isCov du dv P i j = false → nb n gF i j < n ^ 2)
    (h_low : ∀ r < (n ^ 2) % 5,
      ∃ i j, i < n ∧ j < n ∧ isCov du dv P i j = false ∧ nb n gF i j = r)
    (h_blk : ∀ i j, i < n → j < n → isCov du dv P i j = false → (n ^ 2) % 5 ≤ nb n gF i j →
      ∀ r < 5, ∃ i' j', i' < n ∧ j' < n ∧ isCov du dv P i' j' = false ∧
        nb n gF i' j' = (n ^ 2) % 5 + 5 * ((nb n gF i j - (n ^ 2) % 5) / 5) + r)
    (hbdry : 2 * bdry n gF ≤ 23) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  apply assemble_from_SU n hn du dv P gF hP_in hP_base hU_inj hU_lt _ hbdry
  apply su_rank_of_shifted_blocks (h := (n ^ 2) % 5)
  · intro r hr
    obtain ⟨i, j, hi, hj, hc, heq⟩ := h_low r hr
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hc⟩, heq⟩
  · intro v hv hvh r hr
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp1, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp1
    obtain ⟨i', j', hi', hj', hc', heq⟩ := h_blk i j (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hc hvh r hr
    exact Finset.mem_image.mpr ⟨(i', j'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_range.mpr hj'⟩, hc'⟩, heq⟩

/-! ### Specialization 2: Explicit Rank Function (`assemble_rank_frame`) -/

/-- Top-level Rank-Criterion Frame Theorem (handles staggered/interleaved bands!):
Give `rk : ℕ → ℕ → ℕ` on uncovered cells bijecting `U_set` with `range u` (`rk < rk' → nb < nb'`)
and `nb % 5 = rk % 5`! -/
theorem assemble_rank_frame (n : ℕ) (hn : 0 < n) (du dv u : ℕ)
    (P : ℕ → ℕ → Bool) (gF rk : ℕ → ℕ → ℕ)
    (hP_in : ∀ ci cj, P ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + du + 2 * (cj + dv)) % 5 = 0)
    (hP_base : ∀ i j, i < n → j < n → isCov du dv P i j = true →
      nb n gF i j = Tres du dv i j)
    (hrk_lt : ∀ i j, i < n → j < n → isCov du dv P i j = false → rk i j < u)
    (hrk_surj : ∀ k < u, ∃ i j, i < n ∧ j < n ∧ isCov du dv P i j = false ∧ rk i j = k)
    (hrk_inj : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov du dv P i j = false → isCov du dv P i' j' = false →
      rk i j = rk i' j' → i = i' ∧ j = j')
    (hrk_mono : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov du dv P i j = false → isCov du dv P i' j' = false →
      rk i j < rk i' j' → nb n gF i j < nb n gF i' j')
    (hrk_mod : ∀ i j, i < n → j < n → isCov du dv P i j = false →
      nb n gF i j % 5 = rk i j % 5)
    (hU_lt : ∀ i j, i < n → j < n → isCov du dv P i j = false → nb n gF i j < n ^ 2)
    (hbdry : 2 * bdry n gF ≤ 23) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  have hU_inj : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov du dv P i j = false → isCov du dv P i' j' = false →
      nb n gF i j = nb n gF i' j' → i = i' ∧ j = j' := by
    intro i j i' j' hi hj hi' hj' hc hc' heq
    rcases lt_trichotomy (rk i j) (rk i' j') with hlt | hrkeq | hgt
    · have := hrk_mono i j i' j' hi hj hi' hj' hc hc' hlt; omega
    · exact hrk_inj i j i' j' hi hj hi' hj' hc hc' hrkeq
    · have := hrk_mono i' j' i j hi' hj' hi hj hc' hc hgt; omega
  apply assemble_from_SU n hn du dv P gF hP_in hP_base hU_inj hU_lt _ hbdry
  intro x hx
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp1, hc⟩ := Finset.mem_filter.mp hp
  dsimp only at hp1 hc ⊢
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp1
  have hi' : i < n := Finset.mem_range.mp hi
  have hj' : j < n := Finset.mem_range.mp hj
  have hcard_eq : (((U_set n du dv P).image (fun p => nb n gF p.1 p.2)).filter
      (· < nb n gF i j)).card = rk i j := by
    let Ult := (U_set n du dv P).filter (fun p => rk p.1 p.2 < rk i j)
    let Slt := ((U_set n du dv P).image (fun p => nb n gF p.1 p.2)).filter (· < nb n gF i j)
    have h1 : Ult.card = Slt.card := by
      apply Finset.card_bij (fun p _ => nb n gF p.1 p.2)
      · intro p hpU
        obtain ⟨hpS, hprk⟩ := Finset.mem_filter.mp hpU
        obtain ⟨hpp, hpc⟩ := Finset.mem_filter.mp hpS
        obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hpp
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpS, rfl⟩, ?_⟩
        exact hrk_mono p.1 p.2 i j (Finset.mem_range.mp hpi) (Finset.mem_range.mp hpj) hi' hj'
          hpc hc hprk
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hpS₁, _⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hpS₂, _⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hpp₁, hpc₁⟩ := Finset.mem_filter.mp hpS₁
        obtain ⟨hpp₂, hpc₂⟩ := Finset.mem_filter.mp hpS₂
        obtain ⟨hpi₁, hpj₁⟩ := Finset.mem_product.mp hpp₁
        obtain ⟨hpi₂, hpj₂⟩ := Finset.mem_product.mp hpp₂
        obtain ⟨e1, e2⟩ := hU_inj p₁.1 p₁.2 p₂.1 p₂.2 (Finset.mem_range.mp hpi₁)
          (Finset.mem_range.mp hpj₁) (Finset.mem_range.mp hpi₂) (Finset.mem_range.mp hpj₂)
          hpc₁ hpc₂ heq
        exact Prod.ext e1 e2
      · intro y hy
        obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hyS
        obtain ⟨hpp, hpc⟩ := Finset.mem_filter.mp hpS
        obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hpp
        have hprk : rk p.1 p.2 < rk i j := by
          rcases lt_trichotomy (rk p.1 p.2) (rk i j) with h | h | h
          · exact h
          · obtain ⟨e1, e2⟩ := hrk_inj p.1 p.2 i j (Finset.mem_range.mp hpi)
              (Finset.mem_range.mp hpj) hi' hj' hpc hc h
            rw [e1, e2] at hylt; omega
          · have := hrk_mono i j p.1 p.2 hi' hj' (Finset.mem_range.mp hpi)
              (Finset.mem_range.mp hpj) hc hpc h
            omega
        exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hprk⟩, rfl⟩
    have h2 : Ult.card = (range (rk i j)).card := by
      apply Finset.card_bij (fun p _ => rk p.1 p.2)
      · intro p hpU
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hpU).2
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hpS₁, _⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hpS₂, _⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hpp₁, hpc₁⟩ := Finset.mem_filter.mp hpS₁
        obtain ⟨hpp₂, hpc₂⟩ := Finset.mem_filter.mp hpS₂
        obtain ⟨hpi₁, hpj₁⟩ := Finset.mem_product.mp hpp₁
        obtain ⟨hpi₂, hpj₂⟩ := Finset.mem_product.mp hpp₂
        obtain ⟨e1, e2⟩ := hrk_inj p₁.1 p₁.2 p₂.1 p₂.2 (Finset.mem_range.mp hpi₁)
          (Finset.mem_range.mp hpj₁) (Finset.mem_range.mp hpi₂) (Finset.mem_range.mp hpj₂)
          hpc₁ hpc₂ heq
        exact Prod.ext e1 e2
      · intro k hk
        have hkl : k < rk i j := Finset.mem_range.mp hk
        obtain ⟨wi, wj, hwi, hwj, hwc, hwrk⟩ :=
          hrk_surj k (lt_trans hkl (hrk_lt i j hi' hj' hc))
        refine ⟨(wi, wj), ?_, hwrk⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hwi, Finset.mem_range.mpr hwj⟩, hwc⟩,
          hwrk ▸ hkl⟩
    rw [← h1, h2, Finset.card_range]
  rw [hcard_eq, hrk_mod i j hi' hj' hc]

/-! ### Specialization 3: Monotone Band Decomposition (`su_rank_of_bands`)
Glues arbitrary disjoint bands (5-blocks, 10-cell interleaved strips, corner/midpoint clusters)
with ZERO global rank counting! -/

theorem su_rank_of_bands {SU : Finset ℕ} {h : ℕ} (band : ℕ → ℕ)
    (h_low : ∀ r < h, r ∈ SU)
    (h_mono : ∀ x ∈ SU, ∀ y ∈ SU, h ≤ x → x < y → band x ≤ band y)
    (h_card5 : ∀ b ∈ (SU.filter (h ≤ ·)).image band,
      (SU.filter (fun y => h ≤ y ∧ band y = b)).card % 5 = 0)
    (h_local : ∀ x ∈ SU, h ≤ x →
      (SU.filter (fun y => h ≤ y ∧ band y = band x ∧ y < x)).card % 5 = (x + 5 - h) % 5) :
    ∀ x ∈ SU, (SU.filter (· < x)).card % 5 = x % 5 := by
  intro x hx
  by_cases hxh : x < h
  · have heq : SU.filter (· < x) = range x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hy => hy.2, fun hy => ⟨h_low y (by omega), hy⟩⟩
    rw [heq, Finset.card_range]
  · let A := range h
    let B := SU.filter (fun y => h ≤ y ∧ band y < band x)
    let C := SU.filter (fun y => h ≤ y ∧ band y = band x ∧ y < x)
    have hpart : SU.filter (· < x) = A ∪ (B ∪ C) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, A, B, C, Finset.mem_range]
      constructor
      · rintro ⟨hy, hlt⟩
        by_cases hyh : y < h
        · exact Or.inl hyh
        · have hle := h_mono y hy x hx (by omega) hlt
          rcases eq_or_lt_of_le hle with heqb | hltb
          · exact Or.inr (Or.inr ⟨hy, by omega, heqb, hlt⟩)
          · exact Or.inr (Or.inl ⟨hy, by omega, hltb⟩)
      · rintro (hy | ⟨hy, hyh, hltb⟩ | ⟨hy, _, _, hlt⟩)
        · exact ⟨h_low y hy, by omega⟩
        · refine ⟨hy, ?_⟩
          by_contra hge
          rcases eq_or_lt_of_le (show x ≤ y by omega) with rfl | hxlt
          · omega
          · have := h_mono x hx y hy (by omega) hxlt; omega
        · exact ⟨hy, hlt⟩
    have hdAB : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro y hyA hyBC
      simp only [A, B, C, Finset.mem_range, Finset.mem_union, Finset.mem_filter] at hyA hyBC
      rcases hyBC with ⟨_, hyh, _⟩ | ⟨_, hyh, _⟩ <;> omega
    have hdBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro y hyB hyC
      simp only [B, C, Finset.mem_filter] at hyB hyC
      omega
    have hB_mod : B.card % 5 = 0 := by
      let Bs := B.image band
      have hfib : B = Bs.biUnion (fun b => SU.filter (fun y => h ≤ y ∧ band y = b)) := by
        ext y
        simp only [B, Bs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hy, hyh, hltb⟩
          exact ⟨band y, ⟨y, ⟨hy, hyh, hltb⟩, rfl⟩, hy, hyh, rfl⟩
        · rintro ⟨b, ⟨z, ⟨hz, hzh, hzb⟩, rfl⟩, hy, hyh, hyb⟩
          exact ⟨hy, hyh, hyb ▸ hzb⟩
      have hdisj : (Bs : Set ℕ).PairwiseDisjoint
          (fun b => SU.filter (fun y => h ≤ y ∧ band y = b)) := by
        intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.2.symm.trans hy₂.2.2)
      rw [hfib, Finset.card_biUnion hdisj]
      apply Nat.dvd_iff_mod_eq_zero.mp
      apply Finset.dvd_sum
      intro b hb
      apply Nat.dvd_iff_mod_eq_zero.mpr
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hzS, hzh, _⟩ := Finset.mem_filter.mp hzB
      exact h_card5 (band z) (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hzh⟩, rfl⟩)
    have hC_mod : C.card % 5 = (x + 5 - h) % 5 := h_local x hx (by omega)
    rw [hpart, Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hdBC,
      Finset.card_range]
    omega

end A340630Rank

/-! Auto-generated & machine-checked finite gadgets for A340630 universal construction.
Uses O(log N) binary decision trees + O(N^2) canonical bucket rank so decide runs in <2s.
Zero double-quote characters, zero sorry, standard decide proofs only. -/

namespace A340630Gadgets

def f0g (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 4 then 1 else if a = 1 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then 1 else
  if a = 1 ∧ b = 4 then 2 else if a = 2 ∧ b = 1 then 1 else if a = 3 ∧ b = 2 then 3 else
  if a = 3 ∧ b = 4 then 1 else 0

def Tg (a b : ℕ) : ℕ :=
  if a = 0 then (if b = 0 then 2 else if b = 1 then 1 else if b = 2 then 0 else if b = 3 then 1 else 3)
  else if a = 1 then (if b = 0 then 4 else if b = 1 then 3 else if b = 2 then 1 else if b = 3 then 2 else 4)
  else if a = 2 then (if b = 0 then 2 else if b = 1 then 2 else if b = 2 then 4 else if b = 3 then 0 else 3)
  else if a = 3 then (if b = 0 then 1 else if b = 1 then 4 else if b = 2 then 3 else if b = 3 then 4 else 1)
  else (if b = 0 then 0 else if b = 1 then 0 else if b = 2 then 3 else if b = 3 then 0 else 2)

def tplMat8 (k r c : ℕ) : ℕ :=
  if k = 0 then
    if r = 0 then (if c = 1 then 3 else if c = 2 then 1 else if c = 4 then 1 else if c = 6 then 3 else 0)
    else if r = 1 then (if c = 0 then 2 else if c = 3 then 3 else if c = 6 then 1 else 0)
    else if r = 2 then (if c = 0 then 3 else if c = 2 then 2 else if c = 5 then 2 else if c = 6 then 1 else 0)
    else if r = 3 then (if c = 0 then 1 else if c = 2 then 5 else if c = 3 then 1 else if c = 5 then 2 else if c = 7 then 1 else 0)
    else if r = 4 then (if c = 0 then 1 else if c = 1 then 1 else if c = 2 then 1 else if c = 5 then 3 else if c = 6 then 2 else 0)
    else if r = 5 then (if c = 1 then 1 else if c = 3 then 3 else if c = 7 then 3 else 0)
    else if r = 6 then (if c = 0 then 2 else if c = 3 then 1 else if c = 4 then 1 else if c = 5 then 5 else 0)
    else (if c = 0 then 3 else if c = 1 then 1 else if c = 2 then 1 else if c = 3 then 1 else 0)
  else if k = 1 then
    if r = 0 then (if c = 1 then 3 else if c = 3 then 1 else if c = 6 then 3 else 0)
    else if r = 1 then (0)
    else if r = 2 then (if c = 2 then 2 else 0)
    else if r = 3 then (if c = 0 then 1 else if c = 2 then 3 else if c = 4 then 4 else if c = 5 then 1 else 0)
    else if r = 4 then (if c = 0 then 1 else if c = 2 then 1 else 0)
    else if r = 5 then (if c = 1 then 3 else if c = 3 then 1 else if c = 4 then 1 else if c = 6 then 3 else 0)
    else if r = 6 then (if c = 3 then 1 else 0)
    else (if c = 3 then 2 else 0)
  else if k = 2 then
    if r = 0 then (if c = 1 then 3 else if c = 3 then 3 else if c = 6 then 3 else 0)
    else if r = 1 then (if c = 4 then 3 else 0)
    else if r = 2 then (if c = 1 then 2 else if c = 2 then 3 else if c = 3 then 1 else if c = 5 then 2 else if c = 6 then 2 else 0)
    else if r = 3 then (if c = 0 then 2 else if c = 2 then 2 else if c = 4 then 1 else if c = 5 then 2 else 0)
    else if r = 4 then (if c = 0 then 1 else if c = 2 then 3 else if c = 4 then 2 else if c = 6 then 2 else 0)
    else if r = 5 then (if c = 1 then 3 else if c = 3 then 2 else if c = 6 then 1 else if c = 7 then 4 else 0)
    else if r = 6 then (if c = 1 then 2 else if c = 3 then 4 else if c = 5 then 2 else 0)
    else (if c = 1 then 4 else if c = 3 then 1 else if c = 5 then 3 else if c = 6 then 2 else 0)
  else if k = 3 then
    if r = 0 then (if c = 1 then 3 else if c = 3 then 1 else if c = 6 then 3 else 0)
    else if r = 1 then (if c = 4 then 2 else if c = 5 then 2 else if c = 6 then 1 else 0)
    else if r = 2 then (if c = 2 then 2 else if c = 3 then 2 else 0)
    else if r = 3 then (if c = 0 then 1 else if c = 2 then 2 else if c = 3 then 1 else if c = 4 then 2 else if c = 5 then 1 else if c = 7 then 2 else 0)
    else if r = 4 then (if c = 0 then 1 else if c = 1 then 1 else if c = 2 then 2 else if c = 4 then 3 else if c = 5 then 2 else 0)
    else if r = 5 then (if c = 1 then 1 else if c = 3 then 2 else if c = 4 then 3 else if c = 7 then 3 else 0)
    else if r = 6 then (if c = 0 then 2 else if c = 3 then 1 else if c = 4 then 2 else if c = 5 then 2 else if c = 6 then 2 else 0)
    else (if c = 0 then 3 else if c = 1 then 1 else if c = 2 then 1 else if c = 3 then 1 else if c = 5 then 2 else if c = 6 then 2 else 0)
  else 0

def tplGrid (k li lj : ℕ) : ℕ :=
  if 8 ≤ li ∧ li < 16 ∧ 6 ≤ lj ∧ lj < 14 then tplMat8 k (li - 8) (lj - 6)
  else f0g (li % 5) (lj % 5)

def tplCrossSum (k li lj : ℕ) : ℕ :=
  tplGrid k li lj + tplGrid k (li - 1) lj + tplGrid k (li + 1) lj
    + tplGrid k li (lj - 1) + tplGrid k li (lj + 1)

def tplCenI (li lj : ℕ) : ℕ :=
  if (li + 2 * lj) % 5 = 1 then li - 1 else if (li + 2 * lj) % 5 = 4 then li + 1 else li
def tplCenJ (li lj : ℕ) : ℕ :=
  if (li + 2 * lj) % 5 = 2 then lj - 1 else if (li + 2 * lj) % 5 = 3 then lj + 1 else lj
def isTplActCen (ci cj : ℕ) : Bool :=
  decide (6 ≤ ci ∧ ci ≤ 17 ∧ 4 ≤ cj ∧ cj ≤ 15 ∧ (ci + 2 * cj) % 5 = 0)

theorem tpl_exterior_no_leak : ∀ k : Fin 4, ∀ li lj : Fin 25,
    2 ≤ li.val → li.val ≤ 22 → 2 ≤ lj.val → lj.val ≤ 22 →
    isTplActCen (tplCenI li.val lj.val) (tplCenJ li.val lj.val) = false →
    tplCrossSum k.val li.val lj.val = Tg (li.val % 5) (lj.val % 5) := by decide

def tplCentersList : List (ℕ × ℕ) := [(6, 7), (6, 12), (7, 4), (7, 9), (7, 14), (8, 6), (8, 11), (9, 8), (9, 13), (10, 5), (10, 10), (10, 15), (11, 7), (11, 12), (12, 4), (12, 9), (12, 14), (13, 6), (13, 11), (14, 8), (14, 13), (15, 5), (15, 10), (15, 15), (16, 7), (16, 12), (17, 4), (17, 9), (17, 14)]
def tplCenAt (idx : ℕ) : ℕ × ℕ := tplCentersList.getD idx (0, 0)

def tplMnList (k : ℕ) : List ℕ :=
  if k = 0 then [0, 0, 0, 1, 0, 1, 1, 3, 1, 2, 2, 0, 4, 3, 0, 3, 2, 1, 4, 2, 1, 2, 3, 0, 2, 0, 0, 0, 0]
  else if k = 1 then [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  else if k = 2 then [0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 3, 0, 4, 2, 0, 3, 2, 1, 3, 5, 2, 0, 4, 0, 2, 2, 0, 0, 0]
  else [0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 3, 0, 2, 1, 0, 5, 2, 1, 5, 2, 2, 2, 4, 0, 2, 2, 0, 0, 0]
def tplHmissList (k : ℕ) : List ℕ :=
  if k = 0 then [5, 5, 5, 5, 5, 2, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5]
  else if k = 1 then [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 5, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5]
  else if k = 2 then [5, 5, 5, 1, 5, 5, 5, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5]
  else [5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 4, 5, 5, 4, 5, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5]
def tplMn (k idx : ℕ) : ℕ := (tplMnList k).getD idx 0
def tplHmiss (k idx : ℕ) : ℕ := (tplHmissList k).getD idx 5
def tplCrossPt (ci cj d : ℕ) : ℕ × ℕ :=
  if d = 0 then (ci, cj) else if d = 1 then (ci + 1, cj) else if d = 4 then (ci - 1, cj)
  else if d = 2 then (ci, cj + 1) else (ci, cj - 1)

theorem tpl_centers_spec : ∀ k : Fin 4, ∀ idx : Fin 29,
    tplMn k.val idx.val ≤ 5 ∧ tplHmiss k.val idx.val ≤ 5 ∧ tplHmiss k.val idx.val ≠ 0 ∧
    (∀ d : Fin 5,
      let p := tplCrossPt (tplCenAt idx.val).1 (tplCenAt idx.val).2 d.val
      tplMn k.val idx.val ≤ tplCrossSum k.val p.1 p.2 ∧
      tplCrossSum k.val p.1 p.2 < tplMn k.val idx.val + 6 ∧
      tplCrossSum k.val p.1 p.2 ≠ tplMn k.val idx.val + tplHmiss k.val idx.val) ∧
    (∀ d1 d2 : Fin 5,
      let p1 := tplCrossPt (tplCenAt idx.val).1 (tplCenAt idx.val).2 d1.val
      let p2 := tplCrossPt (tplCenAt idx.val).1 (tplCenAt idx.val).2 d2.val
      tplCrossSum k.val p1.1 p1.2 = tplCrossSum k.val p2.1 p2.2 → d1 = d2) := by decide

def univB (x : ℕ) : ℕ :=
  if x < 112 then if x < 56 then if x < 28 then if x < 14 then (if x < 7 then (if x < 3 then (if x < 1 then 0
  else (if x < 2 then 0 else 0)) else (if x < 5 then (if x < 4 then 0 else 0) else (if x < 6 then 0 else 0)))
  else (if x < 10 then (if x < 8 then 0 else (if x < 9 then 201 else 148)) else (if x < 12 then (if x < 11
  then 217 else 213) else (if x < 13 then 0 else 225)))) else (if x < 21 then (if x < 17 then (if x < 15 then
  17 else (if x < 16 then 18 else 47)) else (if x < 19 then (if x < 18 then 16 else 0) else (if x < 20 then
  212 else 19))) else (if x < 24 then (if x < 22 then 34 else (if x < 23 then 188 else 0)) else (if x < 26
  then (if x < 25 then 0 else 258) else (if x < 27 then 30 else 219)))) else if x < 42 then (if x < 35 then
  (if x < 31 then (if x < 29 then 0 else (if x < 30 then 0 else 0)) else (if x < 33 then (if x < 32 then 481
  else 141) else (if x < 34 then 0 else 0))) else (if x < 38 then (if x < 36 then 0 else (if x < 37 then 0
  else 0)) else (if x < 40 then (if x < 39 then 0 else 0) else (if x < 41 then 0 else 0)))) else (if x < 49
  then (if x < 45 then (if x < 43 then 0 else (if x < 44 then 0 else 28)) else (if x < 47 then (if x < 46 then
  40 else 47) else (if x < 48 then 64 else 0))) else (if x < 52 then (if x < 50 then 156 else (if x < 51 then
  36 else 126)) else (if x < 54 then (if x < 53 then 134 else 93) else (if x < 55 then 0 else 460)))) else if
  x < 84 then if x < 70 then (if x < 63 then (if x < 59 then (if x < 57 then 166 else (if x < 58 then 296 else
  128)) else (if x < 61 then (if x < 60 then 153 else 0) else (if x < 62 then 81 else 99))) else (if x < 66
  then (if x < 64 then 7 else (if x < 65 then 0 else 0)) else (if x < 68 then (if x < 67 then 0 else 214) else
  (if x < 69 then 261 else 177)))) else (if x < 77 then (if x < 73 then (if x < 71 then 0 else (if x < 72 then
  0 else 0)) else (if x < 75 then (if x < 74 then 0 else 0) else (if x < 76 then 0 else 0))) else (if x < 80
  then (if x < 78 then 0 else (if x < 79 then 0 else 0)) else (if x < 82 then (if x < 81 then 13 else 15) else
  (if x < 83 then 308 else 320)))) else if x < 98 then (if x < 91 then (if x < 87 then (if x < 85 then 0 else
  (if x < 86 then 73 else 30)) else (if x < 89 then (if x < 88 then 60 else 41) else (if x < 90 then 453 else
  0))) else (if x < 94 then (if x < 92 then 59 else (if x < 93 then 241 else 83)) else (if x < 96 then (if x <
  95 then 21 else 78) else (if x < 97 then 0 else 30)))) else (if x < 105 then (if x < 101 then (if x < 99
  then 54 else (if x < 100 then 158 else 0)) else (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104
  then 408 else 367))) else (if x < 108 then (if x < 106 then 66 else (if x < 107 then 0 else 0)) else (if x <
  110 then (if x < 109 then 0 else 0) else (if x < 111 then 0 else 0)))) else if x < 168 then if x < 140 then
  if x < 126 then (if x < 119 then (if x < 115 then (if x < 113 then 0 else (if x < 114 then 0 else 0)) else
  (if x < 117 then (if x < 116 then 0 else 103) else (if x < 118 then 284 else 296))) else (if x < 122 then
  (if x < 120 then 246 else (if x < 121 then 0 else 14)) else (if x < 124 then (if x < 123 then 27 else 190)
  else (if x < 125 then 20 else 293)))) else (if x < 133 then (if x < 129 then (if x < 127 then 0 else (if x <
  128 then 41 else 108)) else (if x < 131 then (if x < 130 then 87 else 165) else (if x < 132 then 12 else
  0))) else (if x < 136 then (if x < 134 then 163 else (if x < 135 then 229 else 106)) else (if x < 138 then
  (if x < 137 then 0 else 0) else (if x < 139 then 0 else 228)))) else if x < 154 then (if x < 147 then (if x
  < 143 then (if x < 141 then 387 else (if x < 142 then 48 else 0)) else (if x < 145 then (if x < 144 then 0
  else 0) else (if x < 146 then 0 else 0))) else (if x < 150 then (if x < 148 then 0 else (if x < 149 then 0
  else 69)) else (if x < 152 then (if x < 151 then 127 else 23) else (if x < 153 then 194 else 5)))) else (if
  x < 161 then (if x < 157 then (if x < 155 then 196 else (if x < 156 then 102 else 293)) else (if x < 159
  then (if x < 158 then 0 else 329) else (if x < 160 then 0 else 131))) else (if x < 164 then (if x < 162 then
  0 else (if x < 163 then 0 else 0)) else (if x < 166 then (if x < 165 then 0 else 0) else (if x < 167 then 0
  else 0)))) else if x < 196 then if x < 182 then (if x < 175 then (if x < 171 then (if x < 169 then 0 else
  (if x < 170 then 83 else 62)) else (if x < 173 then (if x < 172 then 53 else 85) else (if x < 174 then 42
  else 394))) else (if x < 178 then (if x < 176 then 174 else (if x < 177 then 70 else 95)) else (if x < 180
  then (if x < 179 then 52 else 61) else (if x < 181 then 63 else 91)))) else (if x < 189 then (if x < 185
  then (if x < 183 then 97 else (if x < 184 then 121 else 0)) else (if x < 187 then (if x < 186 then 0 else 0)
  else (if x < 188 then 0 else 0))) else (if x < 192 then (if x < 190 then 31 else (if x < 191 then 46 else
  55)) else (if x < 194 then (if x < 193 then 54 else 79) else (if x < 195 then 26 else 116)))) else if x <
  210 then (if x < 203 then (if x < 199 then (if x < 197 then 0 else (if x < 198 then 106 else 140)) else (if
  x < 201 then (if x < 200 then 0 else 0) else (if x < 202 then 0 else 0))) else (if x < 206 then (if x < 204
  then 253 else (if x < 205 then 0 else 0)) else (if x < 208 then (if x < 207 then 0 else 0) else (if x < 209
  then 0 else 286)))) else (if x < 217 then (if x < 213 then (if x < 211 then 251 else (if x < 212 then 230
  else 231)) else (if x < 215 then (if x < 214 then 249 else 240) else (if x < 216 then 263 else 244))) else
  (if x < 220 then (if x < 218 then 287 else (if x < 219 then 255 else 84)) else (if x < 222 then (if x < 221
  then 74 else 36) else (if x < 223 then 1 else 150))))

def P0g (n ci cj : ℕ) : Bool :=
  decide (4 ≤ ci ∧ ci + 4 < n ∧ 4 ≤ cj ∧ cj + 4 < n ∧ (ci + 2 * cj) % 5 = 0)
def isCov0g (n i j : ℕ) : Bool :=
  if (i + 2 * j) % 5 = 0 then P0g n i j
  else if (i + 2 * j) % 5 = 1 then decide (0 < i) && P0g n (i - 1) j
  else if (i + 2 * j) % 5 = 4 then P0g n (i + 1) j
  else if (i + 2 * j) % 5 = 2 then decide (0 < j) && P0g n i (j - 1)
  else P0g n i (j + 1)

def inB2P0g (n i j : ℕ) : Bool :=
  if (i + 2 * j) % 5 = 0 then P0g n i j
  else if (i + 2 * j) % 5 = 1 then (decide (0 < i) && P0g n (i - 1) j) || P0g n i (j + 2) || (decide (0 < j) && P0g n (i + 1) (j - 1))
  else if (i + 2 * j) % 5 = 2 then (decide (1 < i) && P0g n (i - 2) j) || (decide (0 < j) && P0g n i (j - 1)) || P0g n (i + 1) (j + 1)
  else if (i + 2 * j) % 5 = 3 then (decide (0 < i ∧ 0 < j) && P0g n (i - 1) (j - 1)) || P0g n i (j + 1) || P0g n (i + 2) j
  else (decide (0 < i) && P0g n (i - 1) (j + 1)) || (decide (1 < j) && P0g n i (j - 2)) || P0g n (i + 1) j

def isDiag4g (n i j : ℕ) : Bool :=
  decide ((i = 1 ∧ j = 1) ∨ (i = 1 ∧ j + 2 = n) ∨ (i + 2 = n ∧ j = 1) ∨ (i + 2 = n ∧ j + 2 = n))
def isBot12g (n i j : ℕ) : Bool :=
  decide ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j + 1 = n) ∨ (i + 1 = n ∧ j = 0) ∨ (i + 1 = n ∧ j + 1 = n) ∨
          (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j + 1 = n) ∨ (i = 0 ∧ j + 2 = n) ∨
          (i + 2 = n ∧ j = 0) ∨ (i + 1 = n ∧ j = 1) ∨ (i + 2 = n ∧ j + 1 = n) ∨ (i + 1 = n ∧ j + 2 = n))
def isFremg (n i j : ℕ) : Bool :=
  decide (0 < i ∧ i + 1 < n ∧ 0 < j ∧ j + 1 < n) && !(isDiag4g n i j) && !(inB2P0g n i j)
def keyIdg (n i j : ℕ) : ℕ :=
  if i < 6 ∧ j < 6 then 6 * i + j
  else if i < 6 ∧ n - 6 ≤ j then 36 + 6 * i + (n - 1 - j)
  else if n - 6 ≤ i ∧ j < 6 then 72 + 6 * (n - 1 - i) + j
  else if n - 6 ≤ i ∧ n - 6 ≤ j then 108 + 6 * (n - 1 - i) + (n - 1 - j)
  else if i < 4 then 144 + 5 * i + (j % 5)
  else if n - 4 ≤ i then 164 + 5 * (n - 1 - i) + (j % 5)
  else if j < 4 then 184 + 5 * j + (i % 5)
  else 204 + 5 * (n - 1 - j) + (i % 5)
def gCg (n i j : ℕ) : ℕ := if isFremg n i j = true then univB (keyIdg n i j) else 0
def nbg (n : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  g i j + (if 0 < i then g (i - 1) j else 0) + (if i + 1 < n then g (i + 1) j else 0)
    + (if 0 < j then g i (j - 1) else 0) + (if j + 1 < n then g i (j + 1) else 0)
def repAt (n0 : ℕ) (idx : ℕ) : ℕ :=
  if idx < 7 then idx else if idx < 12 then 3 + idx else n0 - 19 + idx

def sortedC_0 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then 1
  else (if x < 2 then 5 else 13)) else (if x < 4 then 14 else (if x < 5 then 15 else 23))) else (if x < 9 then
  (if x < 7 then 28 else (if x < 8 then 30 else 31)) else (if x < 11 then (if x < 10 then 40 else 41) else (if
  x < 12 then 42 else 46)))) else (if x < 20 then (if x < 16 then (if x < 14 then 47 else (if x < 15 then 52
  else 53)) else (if x < 18 then (if x < 17 then 54 else 55) else (if x < 19 then 58 else 59))) else (if x <
  23 then (if x < 21 then 62 else (if x < 22 then 64 else 66)) else (if x < 25 then (if x < 24 then 69 else
  73) else (if x < 26 then 79 else 81)))) else if x < 41 then (if x < 34 then (if x < 30 then (if x < 28 then
  82 else (if x < 29 then 83 else 85)) else (if x < 32 then (if x < 31 then 86 else 91) else (if x < 33 then
  93 else 103))) else (if x < 37 then (if x < 35 then 104 else (if x < 36 then 116 else 117)) else (if x < 39
  then (if x < 38 then 124 else 127) else (if x < 40 then 131 else 148)))) else (if x < 48 then (if x < 44
  then (if x < 42 then 155 else (if x < 43 then 156 else 161)) else (if x < 46 then (if x < 45 then 162 else
  163) else (if x < 47 then 172 else 176))) else (if x < 51 then (if x < 49 then 182 else (if x < 50 then 184
  else 186)) else (if x < 53 then (if x < 52 then 187 else 188) else (if x < 54 then 189 else 194)))) else if
  x < 82 then if x < 68 then (if x < 61 then (if x < 58 then (if x < 56 then 201 else (if x < 57 then 203 else
  212)) else (if x < 59 then 213 else (if x < 60 then 214 else 217))) else (if x < 64 then (if x < 62 then 222
  else (if x < 63 then 225 else 228)) else (if x < 66 then (if x < 65 then 229 else 230) else (if x < 67 then
  231 else 233)))) else (if x < 75 then (if x < 71 then (if x < 69 then 241 else (if x < 70 then 245 else
  246)) else (if x < 73 then (if x < 72 then 248 else 249) else (if x < 74 then 251 else 253))) else (if x <
  78 then (if x < 76 then 256 else (if x < 77 then 258 else 262)) else (if x < 80 then (if x < 79 then 263
  else 264) else (if x < 81 then 265 else 269)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x <
  83 then 270 else (if x < 84 then 275 else 277)) else (if x < 87 then (if x < 86 then 279 else 281) else (if
  x < 88 then 283 else 284))) else (if x < 92 then (if x < 90 then 285 else (if x < 91 then 286 else 288))
  else (if x < 94 then (if x < 93 then 291 else 293) else (if x < 95 then 294 else 296)))) else (if x < 103
  then (if x < 99 then (if x < 97 then 298 else (if x < 98 then 300 else 302)) else (if x < 101 then (if x <
  100 then 303 else 304) else (if x < 102 then 306 else 308))) else (if x < 106 then (if x < 104 then 309 else
  (if x < 105 then 312 else 313)) else (if x < 108 then (if x < 107 then 320 else 321) else (if x < 109 then
  326 else 327)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if
  x < 111 then 329 else (if x < 112 then 335 else 346)) else (if x < 114 then 359 else (if x < 115 then 360
  else 366))) else (if x < 119 then (if x < 117 then 372 else (if x < 118 then 378 else 384)) else (if x < 121
  then (if x < 120 then 388 else 393) else (if x < 122 then 395 else 396)))) else (if x < 130 then (if x < 126
  then (if x < 124 then 397 else (if x < 125 then 398 else 400)) else (if x < 128 then (if x < 127 then 403
  else 407) else (if x < 129 then 408 else 409))) else (if x < 133 then (if x < 131 then 414 else (if x < 132
  then 417 else 418)) else (if x < 135 then (if x < 134 then 424 else 426) else (if x < 136 then 430 else
  432)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 433 else (if x < 139 then
  442 else 454)) else (if x < 142 then (if x < 141 then 460 else 465) else (if x < 143 then 467 else 478)))
  else (if x < 147 then (if x < 145 then 479 else (if x < 146 then 480 else 481)) else (if x < 149 then (if x
  < 148 then 483 else 486) else (if x < 150 then 501 else 512)))) else (if x < 158 then (if x < 154 then (if x
  < 152 then 527 else (if x < 153 then 530 else 535)) else (if x < 156 then (if x < 155 then 543 else 546)
  else (if x < 157 then 551 else 573))) else (if x < 161 then (if x < 159 then 576 else (if x < 160 then 580
  else 584)) else (if x < 163 then (if x < 162 then 588 else 597) else (if x < 164 then 604 else 609)))) else
  if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 623 else (if x < 167 then
  625 else 632)) else (if x < 169 then 634 else (if x < 170 then 637 else 652))) else (if x < 174 then (if x <
  172 then 658 else (if x < 173 then 667 else 669)) else (if x < 176 then (if x < 175 then 684 else 690) else
  (if x < 177 then 692 else 696)))) else (if x < 185 then (if x < 181 then (if x < 179 then 698 else (if x <
  180 then 714 else 758)) else (if x < 183 then (if x < 182 then 768 else 779) else (if x < 184 then 786 else
  791))) else (if x < 188 then (if x < 186 then 804 else (if x < 187 then 816 else 826)) else (if x < 190 then
  (if x < 189 then 849 else 854) else (if x < 191 then 859 else 863)))) else if x < 206 then (if x < 199 then
  (if x < 195 then (if x < 193 then 873 else (if x < 194 then 902 else 920)) else (if x < 197 then (if x < 196
  then 926 else 956) else (if x < 198 then 958 else 976))) else (if x < 202 then (if x < 200 then 981 else (if
  x < 201 then 997 else 1001)) else (if x < 204 then (if x < 203 then 1009 else 1018) else (if x < 205 then
  1021 else 1024)))) else (if x < 213 then (if x < 209 then (if x < 207 then 1030 else (if x < 208 then 1057
  else 1150)) else (if x < 211 then (if x < 210 then 1200 else 1201) else (if x < 212 then 1202 else 1203)))
  else (if x < 216 then (if x < 214 then 1204 else (if x < 215 then 1205 else 1206)) else (if x < 218 then (if
  x < 217 then 1207 else 1208) else (if x < 219 then 1209 else 1210))))

def cellRank_0 (x : ℕ) : ℕ :=
  if x < 180 then if x < 90 then if x < 45 then if x < 22 then if x < 11 then (if x < 5 then (if x < 2 then
  (if x < 1 then 0 else 0) else (if x < 3 then 55 else (if x < 4 then 40 else 60))) else (if x < 8 then (if x
  < 6 then 58 else (if x < 7 then 38 else 23)) else (if x < 9 then 38 else (if x < 10 then 5 else 54)))) else
  (if x < 16 then (if x < 13 then (if x < 12 then 1 else 54) else (if x < 14 then 21 else (if x < 15 then 13
  else 9))) else (if x < 19 then (if x < 17 then 6 else (if x < 18 then 0 else 0)) else (if x < 20 then 0 else
  (if x < 21 then 134 else 115)))) else if x < 33 then (if x < 27 then (if x < 24 then (if x < 23 then 160
  else 166) else (if x < 25 then 157 else (if x < 26 then 141 else 123))) else (if x < 30 then (if x < 28 then
  107 else (if x < 29 then 169 else 61)) else (if x < 31 then 162 else (if x < 32 then 86 else 124)))) else
  (if x < 39 then (if x < 36 then (if x < 34 then 89 else (if x < 35 then 68 else 34)) else (if x < 37 then 49
  else (if x < 38 then 0 else 62))) else (if x < 42 then (if x < 40 then 139 else (if x < 41 then 145 else
  79)) else (if x < 43 then 148 else (if x < 44 then 117 else 173)))) else if x < 67 then if x < 56 then (if x
  < 50 then (if x < 47 then (if x < 46 then 177 else 188) else (if x < 48 then 132 else (if x < 49 then 186
  else 152))) else (if x < 53 then (if x < 51 then 159 else (if x < 52 then 92 else 125)) else (if x < 54 then
  167 else (if x < 55 then 150 else 170)))) else (if x < 61 then (if x < 58 then (if x < 57 then 42 else 57)
  else (if x < 59 then 179 else (if x < 60 then 104 else 143))) else (if x < 64 then (if x < 62 then 81 else
  (if x < 63 then 111 else 67)) else (if x < 65 then 109 else (if x < 66 then 67 else 133)))) else if x < 78
  then (if x < 72 then (if x < 69 then (if x < 68 then 0 else 110) else (if x < 70 then 0 else (if x < 71 then
  32 else 135))) else (if x < 75 then (if x < 73 then 161 else (if x < 74 then 207 else 191)) else (if x < 76
  then 140 else (if x < 77 then 76 else 199)))) else (if x < 84 then (if x < 81 then (if x < 79 then 172 else
  (if x < 80 then 87 else 127)) else (if x < 82 then 0 else (if x < 83 then 39 else 0))) else (if x < 87 then
  (if x < 85 then 39 else (if x < 86 then 0 else 0)) else (if x < 88 then 0 else (if x < 89 then 0 else 0))))
  else if x < 135 then if x < 112 then if x < 101 then (if x < 95 then (if x < 92 then (if x < 91 then 0 else
  121) else (if x < 93 then 112 else (if x < 94 then 189 else 26))) else (if x < 98 then (if x < 96 then 146
  else (if x < 97 then 195 else 181)) else (if x < 99 then 114 else (if x < 100 then 0 else 0)))) else (if x <
  106 then (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104 then 0 else (if x < 105 then 0 else
  0))) else (if x < 109 then (if x < 107 then 0 else (if x < 108 then 0 else 0)) else (if x < 110 then 0 else
  (if x < 111 then 0 else 158)))) else if x < 123 then (if x < 117 then (if x < 114 then (if x < 113 then 155
  else 59) else (if x < 115 then 12 else (if x < 116 then 178 else 99))) else (if x < 120 then (if x < 118
  then 35 else (if x < 119 then 0 else 0)) else (if x < 121 then 0 else (if x < 122 then 0 else 0)))) else (if
  x < 129 then (if x < 126 then (if x < 124 then 0 else (if x < 125 then 0 else 0)) else (if x < 127 then 0
  else (if x < 128 then 0 else 0))) else (if x < 132 then (if x < 130 then 78 else (if x < 131 then 180 else
  197)) else (if x < 133 then 73 else (if x < 134 then 8 else 48)))) else if x < 157 then if x < 146 then (if
  x < 140 then (if x < 137 then (if x < 136 then 105 else 85) else (if x < 138 then 0 else (if x < 139 then 0
  else 0))) else (if x < 143 then (if x < 141 then 0 else (if x < 142 then 0 else 0)) else (if x < 144 then 0
  else (if x < 145 then 0 else 0)))) else (if x < 151 then (if x < 148 then (if x < 147 then 0 else 0) else
  (if x < 149 then 0 else (if x < 150 then 185 else 183))) else (if x < 154 then (if x < 152 then 90 else (if
  x < 153 then 12 else 71)) else (if x < 155 then 52 else (if x < 156 then 35 else 0)))) else if x < 168 then
  (if x < 162 then (if x < 159 then (if x < 158 then 0 else 0) else (if x < 160 then 0 else (if x < 161 then 0
  else 0))) else (if x < 165 then (if x < 163 then 0 else (if x < 164 then 0 else 0)) else (if x < 166 then 0
  else (if x < 167 then 0 else 78)))) else (if x < 174 then (if x < 171 then (if x < 169 then 180 else (if x <
  170 then 206 else 73)) else (if x < 172 then 17 else (if x < 173 then 41 else 84))) else (if x < 177 then
  (if x < 175 then 0 else (if x < 176 then 0 else 0)) else (if x < 178 then 0 else (if x < 179 then 0 else
  0)))) else if x < 270 then if x < 225 then if x < 202 then if x < 191 then (if x < 185 then (if x < 182 then
  (if x < 181 then 0 else 0) else (if x < 183 then 0 else (if x < 184 then 0 else 0))) else (if x < 188 then
  (if x < 186 then 0 else (if x < 187 then 69 else 205)) else (if x < 189 then 196 else (if x < 190 then 65
  else 16)))) else (if x < 196 then (if x < 193 then (if x < 192 then 94 else 97) else (if x < 194 then 113
  else (if x < 195 then 0 else 0))) else (if x < 199 then (if x < 197 then 0 else (if x < 198 then 0 else 0))
  else (if x < 200 then 0 else (if x < 201 then 0 else 0)))) else if x < 213 then (if x < 207 then (if x < 204
  then (if x < 203 then 0 else 0) else (if x < 205 then 0 else (if x < 206 then 91 else 203))) else (if x <
  210 then (if x < 208 then 200 else (if x < 209 then 66 else 25)) else (if x < 211 then 100 else (if x < 212
  then 163 else 120)))) else (if x < 219 then (if x < 216 then (if x < 214 then 74 else (if x < 215 then 0
  else 0)) else (if x < 217 then 0 else (if x < 218 then 0 else 0))) else (if x < 222 then (if x < 220 then 0
  else (if x < 221 then 0 else 0)) else (if x < 223 then 0 else (if x < 224 then 0 else 75)))) else if x < 247
  then if x < 236 then (if x < 230 then (if x < 227 then (if x < 226 then 184 else 204) else (if x < 228 then
  72 else (if x < 229 then 16 else 165))) else (if x < 233 then (if x < 231 then 151 else (if x < 232 then 46
  else 0)) else (if x < 234 then 0 else (if x < 235 then 0 else 0)))) else (if x < 241 then (if x < 238 then
  (if x < 237 then 0 else 0) else (if x < 239 then 0 else (if x < 240 then 0 else 0))) else (if x < 244 then
  (if x < 242 then 0 else (if x < 243 then 0 else 91)) else (if x < 245 then 208 else (if x < 246 then 198
  else 66)))) else if x < 258 then (if x < 252 then (if x < 249 then (if x < 248 then 128 else 190) else (if x
  < 250 then 201 else (if x < 251 then 137 else 22))) else (if x < 255 then (if x < 253 then 0 else (if x <
  254 then 0 else 0)) else (if x < 256 then 0 else (if x < 257 then 0 else 0)))) else (if x < 264 then (if x <
  261 then (if x < 259 then 0 else (if x < 260 then 0 else 0)) else (if x < 262 then 0 else (if x < 263 then
  119 else 193))) else (if x < 267 then (if x < 265 then 202 else (if x < 266 then 63 else 7)) else (if x <
  268 then 156 else (if x < 269 then 176 else 56)))) else if x < 315 then if x < 292 then if x < 281 then (if
  x < 275 then (if x < 272 then (if x < 271 then 0 else 0) else (if x < 273 then 0 else (if x < 274 then 0
  else 0))) else (if x < 278 then (if x < 276 then 31 else (if x < 277 then 0 else 0)) else (if x < 279 then 0
  else (if x < 280 then 0 else 0)))) else (if x < 286 then (if x < 283 then (if x < 282 then 0 else 171) else
  (if x < 284 then 136 else (if x < 285 then 45 else 19))) else (if x < 289 then (if x < 287 then 126 else (if
  x < 288 then 142 else 118)) else (if x < 290 then 37 else (if x < 291 then 0 else 80)))) else if x < 303
  then (if x < 297 then (if x < 294 then (if x < 293 then 0 else 80) else (if x < 295 then 43 else (if x < 296
  then 50 else 14))) else (if x < 300 then (if x < 298 then 50 else (if x < 299 then 93 else 0)) else (if x <
  301 then 96 else (if x < 302 then 47 else 108)))) else (if x < 309 then (if x < 306 then (if x < 304 then 10
  else (if x < 305 then 24 else 44)) else (if x < 307 then 131 else (if x < 308 then 64 else 129))) else (if x
  < 312 then (if x < 310 then 153 else (if x < 311 then 101 else 103)) else (if x < 313 then 101 else (if x <
  314 then 147 else 98)))) else if x < 338 then if x < 326 then (if x < 320 then (if x < 317 then (if x < 316
  then 53 else 154) else (if x < 318 then 168 else (if x < 319 then 182 else 149))) else (if x < 323 then (if
  x < 321 then 138 else (if x < 322 then 27 else 3)) else (if x < 324 then 0 else (if x < 325 then 30 else
  18)))) else (if x < 332 then (if x < 329 then (if x < 327 then 122 else (if x < 328 then 174 else 175)) else
  (if x < 330 then 164 else (if x < 331 then 51 else 116))) else (if x < 335 then (if x < 333 then 82 else (if
  x < 334 then 83 else 77)) else (if x < 336 then 144 else (if x < 337 then 194 else 187)))) else if x < 349
  then (if x < 343 then (if x < 340 then (if x < 339 then 192 else 130) else (if x < 341 then 36 else (if x <
  342 then 0 else 0))) else (if x < 346 then (if x < 344 then 0 else (if x < 345 then 2 else 4)) else (if x <
  347 then 102 else (if x < 348 then 106 else 20)))) else (if x < 355 then (if x < 352 then (if x < 350 then
  28 else (if x < 351 then 20 else 15)) else (if x < 353 then 29 else (if x < 354 then 11 else 29))) else (if
  x < 358 then (if x < 356 then 70 else (if x < 357 then 95 else 88)) else (if x < 359 then 33 else (if x <
  360 then 0 else 0))))

def rankTag_0 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then
  423 else (if x < 2 then 104 else 1344)) else (if x < 4 then 1322 else (if x < 5 then 1345 else 102))) else
  (if x < 9 then (if x < 7 then 1016 else (if x < 8 then 1266 else 300)) else (if x < 11 then (if x < 10 then
  1015 else 1303) else (if x < 12 then 204 else 301)))) else (if x < 20 then (if x < 16 then (if x < 14 then
  1014 else (if x < 15 then 219 else 202)) else (if x < 18 then (if x < 17 then 303 else 302) else (if x < 19
  then 1325 else 1285))) else (if x < 23 then (if x < 21 then 201 else (if x < 22 then 1013 else 1251)) else
  (if x < 25 then (if x < 24 then 100 else 1304) else (if x < 26 then 304 else 1094)))) else if x < 41 then
  (if x < 34 then (if x < 30 then (if x < 28 then 1321 else (if x < 29 then 200 else 203)) else (if x < 32
  then (if x < 31 then 1324 else 222) else (if x < 33 then 1070 else 1358))) else (if x < 37 then (if x < 35
  then 1035 else (if x < 36 then 316 else 1340)) else (if x < 39 then (if x < 38 then 1289 else 101) else (if
  x < 40 then 121 else 1003)))) else (if x < 48 then (if x < 44 then (if x < 42 then 307 else (if x < 43 then
  1056 else 217)) else (if x < 46 then (if x < 45 then 1305 else 1284) else (if x < 47 then 1231 else 1301)))
  else (if x < 51 then (if x < 49 then 305 else (if x < 50 then 1036 else 218)) else (if x < 53 then (if x <
  52 then 205 else 311) else (if x < 54 then 214 else 103)))) else if x < 82 then if x < 68 then (if x < 61
  then (if x < 58 then (if x < 56 then 1002 else (if x < 57 then 1269 else 1057)) else (if x < 59 then 1005
  else (if x < 60 then 1113 else 1004))) else (if x < 64 then (if x < 62 then 108 else (if x < 63 then 1038
  else 1265)) else (if x < 66 then (if x < 65 then 1307 else 402) else (if x < 67 then 403 else 116)))) else
  (if x < 75 then (if x < 71 then (if x < 69 then 1034 else (if x < 70 then 417 else 1355)) else (if x < 73
  then (if x < 72 then 306 else 404) else (if x < 74 then 401 else 324))) else (if x < 78 then (if x < 76 then
  419 else (if x < 77 then 1076 else 209)) else (if x < 80 then (if x < 79 then 416 else 1041) else (if x < 81
  then 216 else 1061)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x < 83 then 207 else (if x <
  84 then 208 else 312)) else (if x < 87 then (if x < 86 then 315 else 1031) else (if x < 88 then 1079 else
  1357))) else (if x < 92 then (if x < 90 then 1033 else (if x < 91 then 400 else 418)) else (if x < 94 then
  (if x < 93 then 1051 else 1298) else (if x < 95 then 308 else 1356)))) else (if x < 103 then (if x < 99 then
  (if x < 97 then 1300 else (if x < 98 then 313 else 213)) else (if x < 101 then (if x < 100 then 1116 else
  309) else (if x < 102 then 211 else 1346))) else (if x < 106 then (if x < 104 then 210 else (if x < 105 then
  1059 else 310)) else (if x < 108 then (if x < 107 then 1347 else 106) else (if x < 109 then 1302 else
  115)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if x < 111
  then 119 else (if x < 112 then 1062 else 1092)) else (if x < 114 then 318 else (if x < 115 then 1098 else
  1021))) else (if x < 119 then (if x < 117 then 206 else (if x < 118 then 1043 else 1288)) else (if x < 121
  then (if x < 120 then 1262 else 319) else (if x < 122 then 1091 else 1326)))) else (if x < 130 then (if x <
  126 then (if x < 124 then 105 else (if x < 125 then 1032 else 1052)) else (if x < 128 then (if x < 127 then
  1286 else 1080) else (if x < 129 then 1247 else 1308))) else (if x < 133 then (if x < 131 then 1339 else (if
  x < 132 then 1306 else 112)) else (if x < 135 then (if x < 134 then 117 else 1020) else (if x < 136 then
  1071 else 1283)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 1250 else (if x <
  139 then 1320 else 1039)) else (if x < 142 then (if x < 141 then 1075 else 1025) else (if x < 143 then 1287
  else 1060))) else (if x < 147 then (if x < 145 then 1335 else (if x < 146 then 1040 else 1095)) else (if x <
  149 then (if x < 148 then 212 else 1042) else (if x < 150 then 1319 else 1054)))) else (if x < 158 then (if
  x < 154 then (if x < 152 then 1230 else (if x < 153 then 114 else 1309)) else (if x < 156 then (if x < 155
  then 1316 else 1112) else (if x < 157 then 1267 else 1024))) else (if x < 161 then (if x < 159 then 1111
  else (if x < 160 then 1050 else 1022)) else (if x < 163 then (if x < 162 then 1072 else 109) else (if x <
  164 then 314 else 1329)))) else if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x <
  166 then 1229 else (if x < 167 then 1023 else 1053)) else (if x < 169 then 1317 else (if x < 170 then 107
  else 1055))) else (if x < 174 then (if x < 172 then 1282 else (if x < 173 then 1078 else 1044)) else (if x <
  176 then (if x < 175 then 1327 else 1328) else (if x < 177 then 1268 else 110)))) else (if x < 185 then (if
  x < 181 then (if x < 179 then 1115 else (if x < 180 then 1058 else 411)) else (if x < 183 then (if x < 182
  then 1097 else 1318) else (if x < 184 then 405 else 414))) else (if x < 188 then (if x < 186 then 410 else
  (if x < 187 then 113 else 1337)) else (if x < 190 then (if x < 189 then 111 else 1093) else (if x < 191 then
  1248 else 1074)))) else if x < 206 then (if x < 199 then (if x < 195 then (if x < 193 then 1338 else (if x <
  194 then 1263 else 1336)) else (if x < 197 then (if x < 196 then 1096 else 407) else (if x < 198 then 1131
  else 1245))) else (if x < 202 then (if x < 200 then 1077 else (if x < 201 then 408 else 1249)) else (if x <
  204 then (if x < 203 then 1264 else 413) else (if x < 205 then 409 else 412)))) else (if x < 213 then (if x
  < 209 then (if x < 207 then 406 else (if x < 208 then 1073 else 1244)) else (if x < 211 then (if x < 210
  then 0 else 0) else (if x < 212 then 0 else 0))) else (if x < 216 then (if x < 214 then 0 else (if x < 215
  then 0 else 0)) else (if x < 218 then (if x < 217 then 0 else 0) else (if x < 219 then 0 else 0))))

def sortedC_1 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then 5
  else (if x < 2 then 13 else 14)) else (if x < 4 then 15 else (if x < 5 then 23 else 28))) else (if x < 9
  then (if x < 7 then 30 else (if x < 8 then 31 else 40)) else (if x < 11 then (if x < 10 then 41 else 42)
  else (if x < 12 then 46 else 47)))) else (if x < 20 then (if x < 16 then (if x < 14 then 53 else (if x < 15
  then 54 else 55)) else (if x < 18 then (if x < 17 then 58 else 59) else (if x < 19 then 62 else 64))) else
  (if x < 23 then (if x < 21 then 69 else (if x < 22 then 73 else 74)) else (if x < 25 then (if x < 24 then 79
  else 81) else (if x < 26 then 82 else 83)))) else if x < 41 then (if x < 34 then (if x < 30 then (if x < 28
  then 85 else (if x < 29 then 86 else 103)) else (if x < 32 then (if x < 31 then 104 else 116) else (if x <
  33 then 117 else 121))) else (if x < 37 then (if x < 35 then 127 else (if x < 36 then 131 else 135)) else
  (if x < 39 then (if x < 38 then 145 else 148) else (if x < 40 then 155 else 156)))) else (if x < 48 then (if
  x < 44 then (if x < 42 then 162 else (if x < 43 then 163 else 173)) else (if x < 46 then (if x < 45 then 174
  else 179) else (if x < 47 then 182 else 184))) else (if x < 51 then (if x < 49 then 188 else (if x < 50 then
  194 else 200)) else (if x < 53 then (if x < 52 then 201 else 209) else (if x < 54 then 212 else 213)))) else
  if x < 82 then if x < 68 then (if x < 61 then (if x < 58 then (if x < 56 then 214 else (if x < 57 then 216
  else 217)) else (if x < 59 then 221 else (if x < 60 then 222 else 225))) else (if x < 64 then (if x < 62
  then 228 else (if x < 63 then 229 else 230)) else (if x < 66 then (if x < 65 then 231 else 232) else (if x <
  67 then 233 else 241)))) else (if x < 75 then (if x < 71 then (if x < 69 then 246 else (if x < 70 then 248
  else 249)) else (if x < 73 then (if x < 72 then 251 else 253) else (if x < 74 then 255 else 258))) else (if
  x < 78 then (if x < 76 then 262 else (if x < 77 then 264 else 269)) else (if x < 80 then (if x < 79 then 271
  else 272) else (if x < 81 then 275 else 277)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x <
  83 then 279 else (if x < 84 then 283 else 284)) else (if x < 87 then (if x < 86 then 285 else 286) else (if
  x < 88 then 294 else 295))) else (if x < 92 then (if x < 90 then 296 else (if x < 91 then 300 else 303))
  else (if x < 94 then (if x < 93 then 304 else 308) else (if x < 95 then 312 else 313)))) else (if x < 103
  then (if x < 99 then (if x < 97 then 314 else (if x < 98 then 318 else 320)) else (if x < 101 then (if x <
  100 then 321 else 322) else (if x < 102 then 326 else 327))) else (if x < 106 then (if x < 104 then 329 else
  (if x < 105 then 335 else 337)) else (if x < 108 then (if x < 107 then 342 else 359) else (if x < 109 then
  360 else 366)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if
  x < 111 then 372 else (if x < 112 then 378 else 393)) else (if x < 114 then 396 else (if x < 115 then 397
  else 402))) else (if x < 119 then (if x < 117 then 403 else (if x < 118 then 407 else 408)) else (if x < 121
  then (if x < 120 then 414 else 417) else (if x < 122 then 418 else 422)))) else (if x < 130 then (if x < 126
  then (if x < 124 then 424 else (if x < 125 then 425 else 426)) else (if x < 128 then (if x < 127 then 427
  else 442) else (if x < 129 then 454 else 460))) else (if x < 133 then (if x < 131 then 465 else (if x < 132
  then 467 else 474)) else (if x < 135 then (if x < 134 then 478 else 480) else (if x < 136 then 481 else
  486)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 492 else (if x < 139 then
  493 else 512)) else (if x < 142 then (if x < 141 then 515 else 528) else (if x < 143 then 530 else 551)))
  else (if x < 147 then (if x < 145 then 558 else (if x < 146 then 563 else 573)) else (if x < 149 then (if x
  < 148 then 579 else 581) else (if x < 150 then 584 else 592)))) else (if x < 158 then (if x < 154 then (if x
  < 152 then 597 else (if x < 153 then 603 else 604)) else (if x < 156 then (if x < 155 then 608 else 609)
  else (if x < 157 then 611 else 614))) else (if x < 161 then (if x < 159 then 620 else (if x < 160 then 625
  else 630)) else (if x < 163 then (if x < 162 then 632 else 637) else (if x < 164 then 652 else 656)))) else
  if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 661 else (if x < 167 then
  667 else 669)) else (if x < 169 then 681 else (if x < 170 then 684 else 689))) else (if x < 174 then (if x <
  172 then 696 else (if x < 173 then 698 else 703)) else (if x < 176 then (if x < 175 then 704 else 710) else
  (if x < 177 then 714 else 723)))) else (if x < 185 then (if x < 181 then (if x < 179 then 730 else (if x <
  180 then 737 else 744)) else (if x < 183 then (if x < 182 then 768 else 778) else (if x < 184 then 807 else
  816))) else (if x < 188 then (if x < 186 then 837 else (if x < 187 then 846 else 849)) else (if x < 190 then
  (if x < 189 then 850 else 854) else (if x < 191 then 863 else 873)))) else if x < 206 then (if x < 199 then
  (if x < 195 then (if x < 193 then 877 else (if x < 194 then 883 else 884)) else (if x < 197 then (if x < 196
  then 891 else 926) else (if x < 198 then 945 else 956))) else (if x < 202 then (if x < 200 then 958 else (if
  x < 201 then 963 else 964)) else (if x < 204 then (if x < 203 then 969 else 981) else (if x < 205 then 988
  else 993)))) else (if x < 213 then (if x < 209 then (if x < 207 then 1021 else (if x < 208 then 1026 else
  1027)) else (if x < 211 then (if x < 210 then 1030 else 1044) else (if x < 212 then 1057 else 1072))) else
  (if x < 216 then (if x < 214 then 1093 else (if x < 215 then 1099 else 1143)) else (if x < 218 then (if x <
  217 then 1200 else 1201) else (if x < 219 then 1202 else 1203))))

def cellRank_1 (x : ℕ) : ℕ :=
  if x < 180 then if x < 90 then if x < 45 then if x < 22 then if x < 11 then (if x < 5 then (if x < 2 then
  (if x < 1 then 0 else 0) else (if x < 3 then 51 else (if x < 4 then 38 else 57))) else (if x < 8 then (if x
  < 6 then 54 else (if x < 7 then 34 else 20)) else (if x < 9 then 34 else (if x < 10 then 4 else 49)))) else
  (if x < 16 then (if x < 13 then (if x < 12 then 0 else 0) else (if x < 14 then 19 else (if x < 15 then 12
  else 8))) else (if x < 19 then (if x < 17 then 5 else (if x < 18 then 0 else 0)) else (if x < 20 then 0 else
  (if x < 21 then 125 else 109)))) else if x < 33 then (if x < 27 then (if x < 24 then (if x < 23 then 149
  else 159) else (if x < 25 then 146 else (if x < 26 then 130 else 114))) else (if x < 30 then (if x < 28 then
  99 else (if x < 29 then 162 else 59)) else (if x < 31 then 151 else (if x < 32 then 150 else 52)))) else (if
  x < 39 then (if x < 36 then (if x < 34 then 85 else (if x < 35 then 67 else 30)) else (if x < 37 then 47
  else (if x < 38 then 0 else 60))) else (if x < 42 then (if x < 40 then 128 else (if x < 41 then 134 else
  76)) else (if x < 43 then 136 else (if x < 44 then 111 else 167)))) else if x < 67 then if x < 56 then (if x
  < 50 then (if x < 47 then (if x < 46 then 171 else 187) else (if x < 48 then 121 else (if x < 49 then 184
  else 142))) else (if x < 53 then (if x < 51 then 126 else (if x < 52 then 158 else 141)) else (if x < 54
  then 161 else (if x < 55 then 139 else 163)))) else (if x < 61 then (if x < 58 then (if x < 57 then 40 else
  53) else (if x < 59 then 176 else (if x < 60 then 94 else 133))) else (if x < 64 then (if x < 62 then 77
  else (if x < 63 then 104 else 66)) else (if x < 65 then 102 else (if x < 66 then 66 else 123)))) else if x <
  78 then (if x < 72 then (if x < 69 then (if x < 68 then 0 else 103) else (if x < 70 then 103 else (if x < 71
  then 58 else 144))) else (if x < 75 then (if x < 73 then 177 else (if x < 74 then 211 else 190)) else (if x
  < 76 then 129 else (if x < 77 then 74 else 203)))) else (if x < 84 then (if x < 81 then (if x < 79 then 166
  else (if x < 80 then 83 else 117)) else (if x < 82 then 0 else (if x < 83 then 35 else 0))) else (if x < 87
  then (if x < 85 then 35 else (if x < 86 then 0 else 0)) else (if x < 88 then 0 else (if x < 89 then 0 else
  0)))) else if x < 135 then if x < 112 then if x < 101 then (if x < 95 then (if x < 92 then (if x < 91 then
  36 else 115) else (if x < 93 then 157 else (if x < 94 then 189 else 24))) else (if x < 98 then (if x < 96
  then 135 else (if x < 97 then 196 else 181)) else (if x < 99 then 108 else (if x < 100 then 0 else 0))))
  else (if x < 106 then (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104 then 0 else (if x < 105
  then 0 else 0))) else (if x < 109 then (if x < 107 then 0 else (if x < 108 then 0 else 0)) else (if x < 110
  then 0 else (if x < 111 then 106 else 185)))) else if x < 123 then (if x < 117 then (if x < 114 then (if x <
  113 then 183 else 55) else (if x < 115 then 11 else (if x < 116 then 172 else 91))) else (if x < 120 then
  (if x < 118 then 31 else (if x < 119 then 0 else 0)) else (if x < 121 then 0 else (if x < 122 then 0 else
  0)))) else (if x < 129 then (if x < 126 then (if x < 124 then 0 else (if x < 125 then 0 else 0)) else (if x
  < 127 then 0 else (if x < 128 then 0 else 22))) else (if x < 132 then (if x < 130 then 105 else (if x < 131
  then 213 else 199)) else (if x < 133 then 71 else (if x < 134 then 7 else 46)))) else if x < 157 then if x <
  146 then (if x < 140 then (if x < 137 then (if x < 136 then 95 else 82) else (if x < 138 then 0 else (if x <
  139 then 0 else 0))) else (if x < 143 then (if x < 141 then 0 else (if x < 142 then 0 else 0)) else (if x <
  144 then 0 else (if x < 145 then 0 else 0)))) else (if x < 151 then (if x < 148 then (if x < 147 then 0 else
  0) else (if x < 149 then 96 else (if x < 150 then 210 else 207))) else (if x < 154 then (if x < 152 then 86
  else (if x < 153 then 11 else 69)) else (if x < 155 then 48 else (if x < 156 then 31 else 0)))) else if x <
  168 then (if x < 162 then (if x < 159 then (if x < 158 then 0 else 0) else (if x < 160 then 0 else (if x <
  161 then 0 else 0))) else (if x < 165 then (if x < 163 then 0 else (if x < 164 then 0 else 0)) else (if x <
  166 then 0 else (if x < 167 then 22 else 105)))) else (if x < 174 then (if x < 171 then (if x < 169 then 212
  else (if x < 170 then 209 else 71)) else (if x < 172 then 15 else (if x < 173 then 39 else 81))) else (if x
  < 177 then (if x < 175 then 0 else (if x < 176 then 0 else 0)) else (if x < 178 then 0 else (if x < 179 then
  0 else 0)))) else if x < 270 then if x < 225 then if x < 202 then if x < 191 then (if x < 185 then (if x <
  182 then (if x < 181 then 0 else 0) else (if x < 183 then 0 else (if x < 184 then 0 else 0))) else (if x <
  188 then (if x < 186 then 0 else (if x < 187 then 97 else 179)) else (if x < 189 then 198 else (if x < 190
  then 63 else 14)))) else (if x < 196 then (if x < 193 then (if x < 192 then 87 else 90) else (if x < 194
  then 107 else (if x < 195 then 0 else 0))) else (if x < 199 then (if x < 197 then 0 else (if x < 198 then 0
  else 0)) else (if x < 200 then 0 else (if x < 201 then 0 else 0)))) else if x < 213 then (if x < 207 then
  (if x < 204 then (if x < 203 then 0 else 0) else (if x < 205 then 0 else (if x < 206 then 0 else 178))) else
  (if x < 210 then (if x < 208 then 175 else (if x < 209 then 64 else 23)) else (if x < 211 then 92 else (if x
  < 212 then 153 else 112)))) else (if x < 219 then (if x < 216 then (if x < 214 then 72 else (if x < 215 then
  0 else 0)) else (if x < 217 then 0 else (if x < 218 then 0 else 0))) else (if x < 222 then (if x < 220 then
  0 else (if x < 221 then 0 else 0)) else (if x < 223 then 0 else (if x < 224 then 0 else 73)))) else if x <
  247 then if x < 236 then (if x < 230 then (if x < 227 then (if x < 226 then 180 else 206) else (if x < 228
  then 70 else (if x < 229 then 23 else 168))) else (if x < 233 then (if x < 231 then 197 else (if x < 232
  then 112 else 72)) else (if x < 234 then 0 else (if x < 235 then 0 else 0)))) else (if x < 241 then (if x <
  238 then (if x < 237 then 0 else 0) else (if x < 239 then 0 else (if x < 240 then 0 else 0))) else (if x <
  244 then (if x < 242 then 0 else (if x < 243 then 0 else 73)) else (if x < 245 then 195 else (if x < 246
  then 200 else 70)))) else if x < 258 then (if x < 252 then (if x < 249 then (if x < 248 then 118 else 194)
  else (if x < 250 then 202 else (if x < 251 then 182 else 0))) else (if x < 255 then (if x < 253 then 0 else
  (if x < 254 then 0 else 0)) else (if x < 256 then 0 else (if x < 257 then 0 else 0)))) else (if x < 264 then
  (if x < 261 then (if x < 259 then 0 else (if x < 260 then 0 else 0)) else (if x < 262 then 0 else (if x <
  263 then 138 else 214))) else (if x < 267 then (if x < 265 then 208 else (if x < 266 then 61 else 6)) else
  (if x < 268 then 143 else (if x < 269 then 188 else 88)))) else if x < 315 then if x < 292 then if x < 281
  then (if x < 275 then (if x < 272 then (if x < 271 then 45 else 0) else (if x < 273 then 0 else (if x < 274
  then 0 else 0))) else (if x < 278 then (if x < 276 then 0 else (if x < 277 then 0 else 33)) else (if x < 279
  then 33 else (if x < 280 then 0 else 78)))) else (if x < 286 then (if x < 283 then (if x < 282 then 122 else
  205) else (if x < 284 then 165 else (if x < 285 then 42 else 17))) else (if x < 289 then (if x < 287 then
  116 else (if x < 288 then 131 else 145)) else (if x < 290 then 37 else (if x < 291 then 132 else 44)))) else
  if x < 303 then (if x < 297 then (if x < 294 then (if x < 293 then 140 else 44) else (if x < 295 then 0 else
  (if x < 296 then 56 else 43))) else (if x < 300 then (if x < 298 then 43 else (if x < 299 then 147 else 79))
  else (if x < 301 then 164 else (if x < 302 then 137 else 101)))) else (if x < 309 then (if x < 306 then (if
  x < 304 then 9 else (if x < 305 then 21 else 41)) else (if x < 307 then 120 else (if x < 308 then 62 else
  193))) else (if x < 312 then (if x < 310 then 204 else (if x < 311 then 170 else 173)) else (if x < 313 then
  160 else (if x < 314 then 100 else 65)))) else if x < 338 then if x < 326 then (if x < 320 then (if x < 317
  then (if x < 316 then 174 else 152) else (if x < 318 then 156 else (if x < 319 then 201 else 154))) else (if
  x < 323 then (if x < 321 then 127 else (if x < 322 then 25 else 2)) else (if x < 324 then 0 else (if x < 325
  then 28 else 16)))) else (if x < 332 then (if x < 329 then (if x < 327 then 113 else (if x < 328 then 169
  else 215)) else (if x < 330 then 155 else (if x < 331 then 148 else 110))) else (if x < 335 then (if x < 333
  then 50 else (if x < 334 then 80 else 75)) else (if x < 336 then 124 else (if x < 337 then 192 else 186))))
  else if x < 349 then (if x < 343 then (if x < 340 then (if x < 339 then 191 else 119) else (if x < 341 then
  32 else (if x < 342 then 0 else 0))) else (if x < 346 then (if x < 344 then 0 else (if x < 345 then 1 else
  3)) else (if x < 347 then 93 else (if x < 348 then 98 else 18)))) else (if x < 355 then (if x < 352 then (if
  x < 350 then 26 else (if x < 351 then 18 else 13)) else (if x < 353 then 27 else (if x < 354 then 10 else
  10))) else (if x < 358 then (if x < 356 then 68 else (if x < 357 then 89 else 84)) else (if x < 359 then 29
  else (if x < 360 then 0 else 0))))

def rankTag_1 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then
  104 else (if x < 2 then 1344 else 1322)) else (if x < 4 then 1345 else (if x < 5 then 102 else 1016))) else
  (if x < 9 then (if x < 7 then 1266 else (if x < 8 then 300 else 1015)) else (if x < 11 then (if x < 10 then
  1303 else 204) else (if x < 12 then 301 else 1014)))) else (if x < 20 then (if x < 16 then (if x < 14 then
  202 else (if x < 15 then 303 else 302)) else (if x < 18 then (if x < 17 then 1325 else 1285) else (if x < 19
  then 201 else 1013))) else (if x < 23 then (if x < 21 then 100 else (if x < 22 then 1304 else 421)) else (if
  x < 25 then (if x < 24 then 304 else 1094) else (if x < 26 then 1321 else 200)))) else if x < 41 then (if x
  < 34 then (if x < 30 then (if x < 28 then 203 else (if x < 29 then 1324 else 1358)) else (if x < 32 then (if
  x < 31 then 1035 else 316) else (if x < 33 then 1340 else 224))) else (if x < 37 then (if x < 35 then 101
  else (if x < 36 then 121 else 1090)) else (if x < 39 then (if x < 38 then 1289 else 1003) else (if x < 40
  then 307 else 1056)))) else (if x < 48 then (if x < 44 then (if x < 42 then 1305 else (if x < 43 then 1284
  else 219)) else (if x < 46 then (if x < 45 then 216 else 1270) else (if x < 47 then 305 else 1036))) else
  (if x < 51 then (if x < 49 then 311 else (if x < 50 then 103 else 207)) else (if x < 53 then (if x < 52 then
  1002 else 1032) else (if x < 54 then 1057 else 1005)))) else if x < 82 then if x < 68 then (if x < 61 then
  (if x < 58 then (if x < 56 then 1113 else (if x < 57 then 218 else 1004)) else (if x < 59 then 1070 else (if
  x < 60 then 108 else 1038))) else (if x < 64 then (if x < 62 then 1265 else (if x < 63 then 1307 else 402))
  else (if x < 66 then (if x < 65 then 403 else 213) else (if x < 67 then 116 else 1034)))) else (if x < 75
  then (if x < 71 then (if x < 69 then 1355 else (if x < 70 then 306 else 404)) else (if x < 73 then (if x <
  72 then 401 else 324) else (if x < 74 then 419 else 1076))) else (if x < 78 then (if x < 76 then 209 else
  (if x < 77 then 1041 else 1061)) else (if x < 80 then (if x < 79 then 1280 else 1299) else (if x < 81 then
  208 else 312)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x < 83 then 315 else (if x < 84
  then 1079 else 1357)) else (if x < 87 then (if x < 86 then 1033 else 400) else (if x < 88 then 308 else
  1269))) else (if x < 92 then (if x < 90 then 1356 else (if x < 91 then 313 else 1116)) else (if x < 94 then
  (if x < 93 then 309 else 1346) else (if x < 95 then 1059 else 310)))) else (if x < 103 then (if x < 99 then
  (if x < 97 then 415 else (if x < 98 then 417 else 1347)) else (if x < 101 then (if x < 100 then 106 else
  212) else (if x < 102 then 1302 else 115))) else (if x < 106 then (if x < 104 then 119 else (if x < 105 then
  1062 else 416)) else (if x < 108 then (if x < 107 then 1110 else 318) else (if x < 109 then 1098 else
  1021)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if x < 111
  then 206 else (if x < 112 then 1043 else 319)) else (if x < 114 then 1326 else (if x < 115 then 105 else
  1091))) else (if x < 119 then (if x < 117 then 1286 else (if x < 118 then 1080 else 1247)) else (if x < 121
  then (if x < 120 then 1339 else 1306) else (if x < 122 then 112 else 1281)))) else (if x < 130 then (if x <
  126 then (if x < 124 then 117 else (if x < 125 then 1335 else 1020)) else (if x < 128 then (if x < 127 then
  1050 else 1320) else (if x < 129 then 1039 else 1075))) else (if x < 133 then (if x < 131 then 1025 else (if
  x < 132 then 1287 else 1290)) else (if x < 135 then (if x < 134 then 1060 else 1040) else (if x < 136 then
  1095 else 1042)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 1301 else (if x <
  139 then 1262 else 1054)) else (if x < 142 then (if x < 141 then 215 else 1052) else (if x < 143 then 114
  else 1267))) else (if x < 147 then (if x < 145 then 1071 else (if x < 146 then 1288 else 1024)) else (if x <
  149 then (if x < 148 then 1298 else 205) else (if x < 150 then 1022 else 1031)))) else (if x < 158 then (if
  x < 154 then (if x < 152 then 109 else (if x < 153 then 1316 else 314)) else (if x < 156 then (if x < 155
  then 1319 else 1329) else (if x < 157 then 1317 else 1092))) else (if x < 161 then (if x < 159 then 1051
  else (if x < 160 then 1023 else 211)) else (if x < 163 then (if x < 162 then 1053 else 107) else (if x < 164
  then 1055 else 1300)))) else if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166
  then 1283 else (if x < 167 then 1078 else 1044)) else (if x < 169 then 1229 else (if x < 170 then 1327 else
  1310))) else (if x < 174 then (if x < 172 then 110 else (if x < 173 then 1115 else 210)) else (if x < 176
  then (if x < 175 then 214 else 408) else (if x < 177 then 1058 else 1072)))) else (if x < 185 then (if x <
  181 then (if x < 179 then 413 else (if x < 180 then 412 else 414)) else (if x < 183 then (if x < 182 then
  1097 else 1250) else (if x < 184 then 1112 else 113))) else (if x < 188 then (if x < 186 then 1111 else (if
  x < 187 then 1337 else 111)) else (if x < 190 then (if x < 189 then 1268 else 1093) else (if x < 191 then
  1074 else 1338)))) else if x < 206 then (if x < 199 then (if x < 195 then (if x < 193 then 1336 else (if x <
  194 then 1308 else 1248)) else (if x < 197 then (if x < 196 then 1244 else 1096) else (if x < 198 then 1230
  else 407))) else (if x < 202 then (if x < 200 then 1131 else (if x < 201 then 1245 else 1318)) else (if x <
  204 then (if x < 203 then 1249 else 1077) else (if x < 205 then 1309 else 1282)))) else (if x < 213 then (if
  x < 209 then (if x < 207 then 409 else (if x < 208 then 405 else 1264)) else (if x < 211 then (if x < 210
  then 406 else 410) else (if x < 212 then 1073 else 411))) else (if x < 216 then (if x < 214 then 1130 else
  (if x < 215 then 1263 else 1328)) else (if x < 218 then (if x < 217 then 0 else 0) else (if x < 219 then 0
  else 0))))

def sortedC_2 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then 5
  else (if x < 2 then 12 else 13)) else (if x < 4 then 14 else (if x < 5 then 15 else 23))) else (if x < 9
  then (if x < 7 then 28 else (if x < 8 then 30 else 31)) else (if x < 11 then (if x < 10 then 40 else 41)
  else (if x < 12 then 42 else 46)))) else (if x < 20 then (if x < 16 then (if x < 14 then 47 else (if x < 15
  then 53 else 54)) else (if x < 18 then (if x < 17 then 55 else 58) else (if x < 19 then 59 else 62))) else
  (if x < 23 then (if x < 21 then 63 else (if x < 22 then 64 else 69)) else (if x < 25 then (if x < 24 then 73
  else 79) else (if x < 26 then 81 else 82)))) else if x < 41 then (if x < 34 then (if x < 30 then (if x < 28
  then 83 else (if x < 29 then 85 else 86)) else (if x < 32 then (if x < 31 then 95 else 103) else (if x < 33
  then 104 else 105))) else (if x < 37 then (if x < 35 then 116 else (if x < 36 then 117 else 119)) else (if x
  < 39 then (if x < 38 then 127 else 131) else (if x < 40 then 133 else 135)))) else (if x < 48 then (if x <
  44 then (if x < 42 then 148 else (if x < 43 then 150 else 153)) else (if x < 46 then (if x < 45 then 155
  else 156) else (if x < 47 then 162 else 163))) else (if x < 51 then (if x < 49 then 182 else (if x < 50 then
  184 else 188)) else (if x < 53 then (if x < 52 then 194 else 201) else (if x < 54 then 210 else 212)))) else
  if x < 82 then if x < 68 then (if x < 61 then (if x < 58 then (if x < 56 then 213 else (if x < 57 then 214
  else 217)) else (if x < 59 then 222 else (if x < 60 then 225 else 228))) else (if x < 64 then (if x < 62
  then 230 else (if x < 63 then 231 else 233)) else (if x < 66 then (if x < 65 then 237 else 241) else (if x <
  67 then 244 else 246)))) else (if x < 75 then (if x < 71 then (if x < 69 then 248 else (if x < 70 then 249
  else 250)) else (if x < 73 then (if x < 72 then 251 else 253) else (if x < 74 then 258 else 264))) else (if
  x < 78 then (if x < 76 then 268 else (if x < 77 then 269 else 270)) else (if x < 80 then (if x < 79 then 273
  else 275) else (if x < 81 then 277 else 279)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x <
  83 then 283 else (if x < 84 then 284 else 285)) else (if x < 87 then (if x < 86 then 286 else 294) else (if
  x < 88 then 296 else 300))) else (if x < 92 then (if x < 90 then 301 else (if x < 91 then 303 else 304))
  else (if x < 94 then (if x < 93 then 305 else 308) else (if x < 95 then 312 else 313)))) else (if x < 103
  then (if x < 99 then (if x < 97 then 316 else (if x < 98 then 320 else 321)) else (if x < 101 then (if x <
  100 then 326 else 327) else (if x < 102 then 329 else 330))) else (if x < 106 then (if x < 104 then 334 else
  (if x < 105 then 335 else 349)) else (if x < 108 then (if x < 107 then 359 else 360) else (if x < 109 then
  366 else 367)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if
  x < 111 then 372 else (if x < 112 then 374 else 378)) else (if x < 114 then 385 else (if x < 115 then 390
  else 392))) else (if x < 119 then (if x < 117 then 393 else (if x < 118 then 396 else 397)) else (if x < 121
  then (if x < 120 then 402 else 403) else (if x < 122 then 405 else 406)))) else (if x < 130 then (if x < 126
  then (if x < 124 then 407 else (if x < 125 then 408 else 414)) else (if x < 128 then (if x < 127 then 417
  else 418) else (if x < 129 then 424 else 426))) else (if x < 133 then (if x < 131 then 437 else (if x < 132
  then 442 else 454)) else (if x < 135 then (if x < 134 then 457 else 460) else (if x < 136 then 465 else
  478)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 480 else (if x < 139 then
  481 else 486)) else (if x < 142 then (if x < 141 then 492 else 497) else (if x < 143 then 500 else 512)))
  else (if x < 147 then (if x < 145 then 516 else (if x < 146 then 528 else 530)) else (if x < 149 then (if x
  < 148 then 531 else 544) else (if x < 150 then 564 else 573)))) else (if x < 158 then (if x < 154 then (if x
  < 152 then 574 else (if x < 153 then 581 else 584)) else (if x < 156 then (if x < 155 then 597 else 604)
  else (if x < 157 then 608 else 609))) else (if x < 161 then (if x < 159 then 614 else (if x < 160 then 625
  else 632)) else (if x < 163 then (if x < 162 then 637 else 638) else (if x < 164 then 640 else 643)))) else
  if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 651 else (if x < 167 then
  652 else 661)) else (if x < 169 then 667 else (if x < 170 then 669 else 677))) else (if x < 174 then (if x <
  172 then 687 else (if x < 173 then 695 else 696)) else (if x < 176 then (if x < 175 then 697 else 698) else
  (if x < 177 then 711 else 714)))) else (if x < 185 then (if x < 181 then (if x < 179 then 723 else (if x <
  180 then 735 else 756)) else (if x < 183 then (if x < 182 then 761 else 763) else (if x < 184 then 765 else
  767))) else (if x < 188 then (if x < 186 then 768 else (if x < 187 then 770 else 781)) else (if x < 190 then
  (if x < 189 then 799 else 801) else (if x < 191 then 807 else 816)))) else if x < 206 then (if x < 199 then
  (if x < 195 then (if x < 193 then 821 else (if x < 194 then 822 else 836)) else (if x < 197 then (if x < 196
  then 846 else 849) else (if x < 198 then 854 else 863))) else (if x < 202 then (if x < 200 then 873 else (if
  x < 201 then 918 else 926)) else (if x < 204 then (if x < 203 then 947 else 956) else (if x < 205 then 965
  else 981)))) else (if x < 213 then (if x < 209 then (if x < 207 then 997 else (if x < 208 then 1003 else
  1017)) else (if x < 211 then (if x < 210 then 1021 else 1026) else (if x < 212 then 1057 else 1143))) else
  (if x < 216 then (if x < 214 then 1181 else (if x < 215 then 1200 else 1201)) else (if x < 218 then (if x <
  217 then 1202 else 1203) else (if x < 219 then 1204 else 1205))))

def cellRank_2 (x : ℕ) : ℕ :=
  if x < 180 then if x < 90 then if x < 45 then if x < 22 then if x < 11 then (if x < 5 then (if x < 2 then
  (if x < 1 then 0 else 0) else (if x < 3 then 52 else (if x < 4 then 41 else 57))) else (if x < 8 then (if x
  < 6 then 55 else (if x < 7 then 37 else 22)) else (if x < 9 then 37 else (if x < 10 then 5 else 51)))) else
  (if x < 16 then (if x < 13 then (if x < 12 then 0 else 22) else (if x < 14 then 21 else (if x < 15 then 13
  else 9))) else (if x < 19 then (if x < 17 then 6 else (if x < 18 then 0 else 0)) else (if x < 20 then 0 else
  (if x < 21 then 129 else 108)))) else if x < 33 then (if x < 27 then (if x < 24 then (if x < 23 then 153
  else 159) else (if x < 25 then 150 else (if x < 26 then 135 else 118))) else (if x < 30 then (if x < 28 then
  98 else (if x < 29 then 161 else 58)) else (if x < 31 then 154 else (if x < 32 then 103 else 78)))) else (if
  x < 39 then (if x < 36 then (if x < 34 then 84 else (if x < 35 then 65 else 32)) else (if x < 37 then 49
  else (if x < 38 then 0 else 59))) else (if x < 42 then (if x < 40 then 132 else (if x < 41 then 137 else
  74)) else (if x < 43 then 139 else (if x < 44 then 112 else 169)))) else if x < 67 then if x < 56 then (if x
  < 50 then (if x < 47 then (if x < 46 then 173 else 196) else (if x < 48 then 127 else (if x < 49 then 191
  else 146))) else (if x < 53 then (if x < 51 then 171 else (if x < 52 then 163 else 145)) else (if x < 54
  then 160 else (if x < 55 then 143 else 166)))) else (if x < 61 then (if x < 58 then (if x < 57 then 45 else
  54) else (if x < 59 then 177 else (if x < 60 then 94 else 136))) else (if x < 64 then (if x < 62 then 76
  else (if x < 63 then 104 else 63)) else (if x < 65 then 100 else (if x < 66 then 63 else 128)))) else if x <
  78 then (if x < 72 then (if x < 69 then (if x < 68 then 0 else 101) else (if x < 70 then 105 else (if x < 71
  then 111 else 176))) else (if x < 75 then (if x < 73 then 178 else (if x < 74 then 211 else 198)) else (if x
  < 76 then 134 else (if x < 77 then 73 else 205)))) else (if x < 84 then (if x < 81 then (if x < 79 then 168
  else (if x < 80 then 82 else 123)) else (if x < 82 then 0 else (if x < 83 then 38 else 0))) else (if x < 87
  then (if x < 85 then 38 else (if x < 86 then 0 else 0)) else (if x < 88 then 0 else (if x < 89 then 0 else
  43)))) else if x < 135 then if x < 112 then if x < 101 then (if x < 95 then (if x < 92 then (if x < 91 then
  40 else 119) else (if x < 93 then 158 else (if x < 94 then 197 else 25))) else (if x < 98 then (if x < 96
  then 138 else (if x < 97 then 201 else 185)) else (if x < 99 then 107 else (if x < 100 then 0 else 0))))
  else (if x < 106 then (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104 then 0 else (if x < 105
  then 0 else 0))) else (if x < 109 then (if x < 107 then 0 else (if x < 108 then 0 else 0)) else (if x < 110
  then 0 else (if x < 111 then 75 else 151)))) else if x < 123 then (if x < 117 then (if x < 114 then (if x <
  113 then 190 else 56) else (if x < 115 then 12 else (if x < 116 then 175 else 90))) else (if x < 120 then
  (if x < 118 then 34 else (if x < 119 then 0 else 0)) else (if x < 121 then 0 else (if x < 122 then 0 else
  0)))) else (if x < 129 then (if x < 126 then (if x < 124 then 0 else (if x < 125 then 0 else 0)) else (if x
  < 127 then 0 else (if x < 128 then 0 else 0))) else (if x < 132 then (if x < 130 then 0 else (if x < 131
  then 180 else 172)) else (if x < 133 then 71 else (if x < 134 then 8 else 48)))) else if x < 157 then if x <
  146 then (if x < 140 then (if x < 137 then (if x < 136 then 95 else 81) else (if x < 138 then 0 else (if x <
  139 then 0 else 0))) else (if x < 143 then (if x < 141 then 0 else (if x < 142 then 0 else 0)) else (if x <
  144 then 0 else (if x < 145 then 0 else 0)))) else (if x < 151 then (if x < 148 then (if x < 147 then 0 else
  0) else (if x < 149 then 114 else (if x < 150 then 187 else 210))) else (if x < 154 then (if x < 152 then 85
  else (if x < 153 then 12 else 68)) else (if x < 155 then 50 else (if x < 156 then 34 else 0)))) else if x <
  168 then (if x < 162 then (if x < 159 then (if x < 158 then 0 else 0) else (if x < 160 then 0 else (if x <
  161 then 0 else 0))) else (if x < 165 then (if x < 163 then 0 else (if x < 164 then 0 else 0)) else (if x <
  166 then 0 else (if x < 167 then 0 else 0)))) else (if x < 174 then (if x < 171 then (if x < 169 then 179
  else (if x < 170 then 184 else 71)) else (if x < 172 then 16 else (if x < 173 then 44 else 80))) else (if x
  < 177 then (if x < 175 then 0 else (if x < 176 then 0 else 0)) else (if x < 178 then 0 else (if x < 179 then
  0 else 0)))) else if x < 270 then if x < 225 then if x < 202 then if x < 191 then (if x < 185 then (if x <
  182 then (if x < 181 then 0 else 0) else (if x < 183 then 0 else (if x < 184 then 0 else 0))) else (if x <
  188 then (if x < 186 then 0 else (if x < 187 then 66 else 181)) else (if x < 189 then 203 else (if x < 190
  then 61 else 15)))) else (if x < 196 then (if x < 193 then (if x < 192 then 86 else 88) else (if x < 194
  then 106 else (if x < 195 then 0 else 0))) else (if x < 199 then (if x < 197 then 0 else (if x < 198 then 0
  else 0)) else (if x < 200 then 0 else (if x < 201 then 0 else 0)))) else if x < 213 then (if x < 207 then
  (if x < 204 then (if x < 203 then 0 else 0) else (if x < 205 then 0 else (if x < 206 then 130 else 208)))
  else (if x < 210 then (if x < 208 then 206 else (if x < 209 then 62 else 24)) else (if x < 211 then 91 else
  (if x < 212 then 155 else 116)))) else (if x < 219 then (if x < 216 then (if x < 214 then 72 else (if x <
  215 then 0 else 0)) else (if x < 217 then 0 else (if x < 218 then 0 else 0))) else (if x < 222 then (if x <
  220 then 0 else (if x < 221 then 0 else 0)) else (if x < 223 then 0 else (if x < 224 then 42 else 121))))
  else if x < 247 then if x < 236 then (if x < 230 then (if x < 227 then (if x < 226 then 213 else 209) else
  (if x < 228 then 69 else (if x < 229 then 8 else 148))) else (if x < 233 then (if x < 231 then 149 else (if
  x < 232 then 81 else 0)) else (if x < 234 then 0 else (if x < 235 then 0 else 0)))) else (if x < 241 then
  (if x < 238 then (if x < 237 then 0 else 0) else (if x < 239 then 0 else (if x < 240 then 0 else 0))) else
  (if x < 244 then (if x < 242 then 0 else (if x < 243 then 0 else 114)) else (if x < 245 then 187 else (if x
  < 246 then 207 else 85)))) else if x < 258 then (if x < 252 then (if x < 249 then (if x < 248 then 124 else
  194) else (if x < 250 then 189 else (if x < 251 then 109 else 0))) else (if x < 255 then (if x < 253 then 0
  else (if x < 254 then 0 else 0)) else (if x < 256 then 0 else (if x < 257 then 0 else 0)))) else (if x < 264
  then (if x < 261 then (if x < 259 then 0 else (if x < 260 then 0 else 0)) else (if x < 262 then 0 else (if x
  < 263 then 0 else 174))) else (if x < 267 then (if x < 265 then 170 else (if x < 266 then 60 else 7)) else
  (if x < 268 then 141 else (if x < 269 then 162 else 0)))) else if x < 315 then if x < 292 then if x < 281
  then (if x < 275 then (if x < 272 then (if x < 271 then 0 else 0) else (if x < 273 then 20 else (if x < 274
  then 0 else 20))) else (if x < 278 then (if x < 276 then 0 else (if x < 277 then 0 else 0)) else (if x < 279
  then 0 else (if x < 280 then 1 else 0)))) else (if x < 286 then (if x < 283 then (if x < 282 then 96 else
  142) else (if x < 284 then 167 else (if x < 285 then 47 else 18))) else (if x < 289 then (if x < 287 then
  120 else (if x < 288 then 102 else 89)) else (if x < 290 then 0 else (if x < 291 then 144 else 64)))) else
  if x < 303 then (if x < 297 then (if x < 294 then (if x < 293 then 133 else 64) else (if x < 295 then 39
  else (if x < 296 then 30 else 0))) else (if x < 300 then (if x < 298 then 122 else (if x < 299 then 92 else
  36)) else (if x < 301 then 113 else (if x < 302 then 140 else 99)))) else (if x < 309 then (if x < 306 then
  (if x < 304 then 10 else (if x < 305 then 23 else 46)) else (if x < 307 then 126 else (if x < 308 then 33
  else 192))) else (if x < 312 then (if x < 310 then 202 else (if x < 311 then 193 else 165)) else (if x < 313
  then 182 else (if x < 314 then 115 else 70)))) else if x < 338 then if x < 326 then (if x < 320 then (if x <
  317 then (if x < 316 then 147 else 186) else (if x < 318 then 204 else (if x < 319 then 188 else 156))) else
  (if x < 323 then (if x < 321 then 131 else (if x < 322 then 26 else 3)) else (if x < 324 then 0 else (if x <
  325 then 29 else 17)))) else (if x < 332 then (if x < 329 then (if x < 327 then 117 else (if x < 328 then
  164 else 212)) else (if x < 330 then 157 else (if x < 331 then 152 else 110))) else (if x < 335 then (if x <
  333 then 77 else (if x < 334 then 79 else 53)) else (if x < 336 then 183 else (if x < 337 then 200 else
  195)))) else if x < 349 then (if x < 343 then (if x < 340 then (if x < 339 then 199 else 125) else (if x <
  341 then 35 else (if x < 342 then 0 else 0))) else (if x < 346 then (if x < 344 then 0 else (if x < 345 then
  2 else 4)) else (if x < 347 then 93 else (if x < 348 then 97 else 19)))) else (if x < 355 then (if x < 352
  then (if x < 350 then 27 else (if x < 351 then 19 else 14)) else (if x < 353 then 28 else (if x < 354 then
  11 else 27))) else (if x < 358 then (if x < 356 then 67 else (if x < 357 then 87 else 83)) else (if x < 359
  then 31 else (if x < 360 then 0 else 0))))

def rankTag_2 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then
  104 else (if x < 2 then 1279 else 1344)) else (if x < 4 then 1322 else (if x < 5 then 1345 else 102))) else
  (if x < 9 then (if x < 7 then 1016 else (if x < 8 then 1266 else 300)) else (if x < 11 then (if x < 10 then
  1015 else 1303) else (if x < 12 then 204 else 301)))) else (if x < 20 then (if x < 16 then (if x < 14 then
  1014 else (if x < 15 then 202 else 303)) else (if x < 18 then (if x < 17 then 302 else 1325) else (if x < 19
  then 1285 else 201))) else (if x < 23 then (if x < 21 then 221 else (if x < 22 then 1013 else 100)) else (if
  x < 25 then (if x < 24 then 1304 else 304) else (if x < 26 then 1094 else 1321)))) else if x < 41 then (if x
  < 34 then (if x < 30 then (if x < 28 then 200 else (if x < 29 then 203 else 1324)) else (if x < 32 then (if
  x < 31 then 218 else 1358) else (if x < 33 then 1035 else 1307))) else (if x < 37 then (if x < 35 then 316
  else (if x < 36 then 1340 else 1299)) else (if x < 39 then (if x < 38 then 101 else 121) else (if x < 40
  then 217 else 1090)))) else (if x < 48 then (if x < 44 then (if x < 42 then 1003 else (if x < 43 then 424
  else 1089)) else (if x < 46 then (if x < 45 then 307 else 1056) else (if x < 47 then 1305 else 1284))) else
  (if x < 51 then (if x < 49 then 305 else (if x < 50 then 1036 else 311)) else (if x < 53 then (if x < 52
  then 103 else 1002) else (if x < 54 then 209 else 1057)))) else if x < 82 then if x < 68 then (if x < 61
  then (if x < 58 then (if x < 56 then 1005 else (if x < 57 then 1113 else 1004)) else (if x < 59 then 108
  else (if x < 60 then 1038 else 1265))) else (if x < 64 then (if x < 62 then 402 else (if x < 63 then 403
  else 116)) else (if x < 66 then (if x < 65 then 216 else 1034) else (if x < 67 then 417 else 1355)))) else
  (if x < 75 then (if x < 71 then (if x < 69 then 306 else (if x < 70 then 404 else 213)) else (if x < 73 then
  (if x < 72 then 401 else 324) else (if x < 74 then 1076 else 1041))) else (if x < 78 then (if x < 76 then
  1110 else (if x < 77 then 1061 else 207)) else (if x < 80 then (if x < 79 then 1032 else 208) else (if x <
  81 then 312 else 315)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x < 83 then 1079 else (if x
  < 84 then 1357 else 1033)) else (if x < 87 then (if x < 86 then 400 else 308) else (if x < 88 then 1356 else
  313))) else (if x < 92 then (if x < 90 then 1288 else (if x < 91 then 1116 else 309)) else (if x < 94 then
  (if x < 93 then 1298 else 1346) else (if x < 95 then 1059 else 310)))) else (if x < 103 then (if x < 99 then
  (if x < 97 then 1281 else (if x < 98 then 1347 else 106)) else (if x < 101 then (if x < 100 then 1302 else
  115) else (if x < 102 then 119 else 1287))) else (if x < 106 then (if x < 104 then 1031 else (if x < 105
  then 1062 else 1069)) else (if x < 108 then (if x < 107 then 318 else 1098) else (if x < 109 then 1021 else
  1250)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if x < 111
  then 206 else (if x < 112 then 1070 else 1043)) else (if x < 114 then 1300 else (if x < 115 then 415 else
  212))) else (if x < 119 then (if x < 117 then 319 else (if x < 118 then 1326 else 105)) else (if x < 121
  then (if x < 120 then 1091 else 1286) else (if x < 122 then 419 else 1297)))) else (if x < 130 then (if x <
  126 then (if x < 124 then 1080 else (if x < 125 then 1247 else 1339)) else (if x < 128 then (if x < 127 then
  1306 else 112) else (if x < 129 then 117 else 1020))) else (if x < 133 then (if x < 131 then 418 else (if x
  < 132 then 1320 else 1039)) else (if x < 135 then (if x < 134 then 215 else 1075) else (if x < 136 then 1025
  else 1060)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 1040 else (if x < 139
  then 1095 else 1042)) else (if x < 142 then (if x < 141 then 1301 else 1267) else (if x < 143 then 1282 else
  1054))) else (if x < 147 then (if x < 145 then 1290 else (if x < 146 then 1052 else 114)) else (if x < 149
  then (if x < 148 then 214 else 1229) else (if x < 150 then 1230 else 1024)))) else (if x < 158 then (if x <
  154 then (if x < 152 then 1111 else (if x < 153 then 205 else 1022)) else (if x < 156 then (if x < 155 then
  109 else 314) else (if x < 157 then 1319 else 1329))) else (if x < 161 then (if x < 159 then 1092 else (if x
  < 160 then 1023 else 1053)) else (if x < 163 then (if x < 162 then 107 else 1268) else (if x < 164 then 1051
  else 1327)))) else if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 210
  else (if x < 167 then 1055 else 1283)) else (if x < 169 then 1078 else (if x < 170 then 1044 else 1264)))
  else (if x < 174 then (if x < 172 then 1050 else (if x < 173 then 1131 else 110)) else (if x < 176 then (if
  x < 175 then 1263 else 1115) else (if x < 177 then 1071 else 1058)))) else (if x < 185 then (if x < 181 then
  (if x < 179 then 1072 else (if x < 180 then 411 else 1130)) else (if x < 183 then (if x < 182 then 412 else
  211) else (if x < 184 then 1335 else 406))) else (if x < 188 then (if x < 186 then 1097 else (if x < 187
  then 1316 else 410)) else (if x < 190 then (if x < 189 then 1318 else 1249) else (if x < 191 then 1112 else
  113)))) else if x < 206 then (if x < 199 then (if x < 195 then (if x < 193 then 1308 else (if x < 194 then
  1310 else 1248)) else (if x < 197 then (if x < 196 then 1337 else 111) else (if x < 198 then 1093 else
  1074))) else (if x < 202 then (if x < 200 then 1338 else (if x < 201 then 1336 else 1096)) else (if x < 204
  then (if x < 203 then 1309 else 407) else (if x < 205 then 1317 else 1077)))) else (if x < 213 then (if x <
  209 then (if x < 207 then 408 else (if x < 208 then 1245 else 413)) else (if x < 211 then (if x < 210 then
  409 else 405) else (if x < 212 then 1073 else 1328))) else (if x < 216 then (if x < 214 then 414 else (if x
  < 215 then 0 else 0)) else (if x < 218 then (if x < 217 then 0 else 0) else (if x < 219 then 0 else 0))))

def sortedC_3 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then 5
  else (if x < 2 then 13 else 14)) else (if x < 4 then 15 else (if x < 5 then 23 else 28))) else (if x < 9
  then (if x < 7 then 30 else (if x < 8 then 31 else 36)) else (if x < 11 then (if x < 10 then 40 else 41)
  else (if x < 12 then 42 else 46)))) else (if x < 20 then (if x < 16 then (if x < 14 then 47 else (if x < 15
  then 48 else 53)) else (if x < 18 then (if x < 17 then 54 else 55) else (if x < 19 then 58 else 59))) else
  (if x < 23 then (if x < 21 then 62 else (if x < 22 then 64 else 69)) else (if x < 25 then (if x < 24 then 73
  else 79) else (if x < 26 then 81 else 82)))) else if x < 41 then (if x < 34 then (if x < 30 then (if x < 28
  then 83 else (if x < 29 then 85 else 86)) else (if x < 32 then (if x < 31 then 97 else 103) else (if x < 33
  then 104 else 116))) else (if x < 37 then (if x < 35 then 117 else (if x < 36 then 124 else 127)) else (if x
  < 39 then (if x < 38 then 131 else 137) else (if x < 40 then 148 else 149)))) else (if x < 48 then (if x <
  44 then (if x < 42 then 151 else (if x < 43 then 155 else 156)) else (if x < 46 then (if x < 45 then 162
  else 163) else (if x < 47 then 167 else 182))) else (if x < 51 then (if x < 49 then 184 else (if x < 50 then
  188 else 192)) else (if x < 53 then (if x < 52 then 194 else 198) else (if x < 54 then 201 else 202)))) else
  if x < 82 then if x < 68 then (if x < 61 then (if x < 58 then (if x < 56 then 212 else (if x < 57 then 213
  else 214)) else (if x < 59 then 217 else (if x < 60 then 218 else 222))) else (if x < 64 then (if x < 62
  then 224 else (if x < 63 then 225 else 228)) else (if x < 66 then (if x < 65 then 229 else 230) else (if x <
  67 then 231 else 233)))) else (if x < 75 then (if x < 71 then (if x < 69 then 240 else (if x < 70 then 241
  else 246)) else (if x < 73 then (if x < 72 then 248 else 249) else (if x < 74 then 251 else 253))) else (if
  x < 78 then (if x < 76 then 258 else (if x < 77 then 259 else 261)) else (if x < 80 then (if x < 79 then 262
  else 264) else (if x < 81 then 266 else 269)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x <
  83 then 270 else (if x < 84 then 271 else 272)) else (if x < 87 then (if x < 86 then 275 else 277) else (if
  x < 88 then 279 else 280))) else (if x < 92 then (if x < 90 then 283 else (if x < 91 then 284 else 286))
  else (if x < 94 then (if x < 93 then 292 else 294) else (if x < 95 then 296 else 299)))) else (if x < 103
  then (if x < 99 then (if x < 97 then 300 else (if x < 98 then 303 else 304)) else (if x < 101 then (if x <
  100 then 308 else 311) else (if x < 102 then 312 else 313))) else (if x < 106 then (if x < 104 then 320 else
  (if x < 105 then 321 else 323)) else (if x < 108 then (if x < 107 then 325 else 326) else (if x < 109 then
  327 else 329)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if
  x < 111 then 331 else (if x < 112 then 335 else 359)) else (if x < 114 then 360 else (if x < 115 then 362
  else 366))) else (if x < 119 then (if x < 117 then 378 else (if x < 118 then 384 else 391)) else (if x < 121
  then (if x < 120 then 393 else 394) else (if x < 122 then 396 else 397)))) else (if x < 130 then (if x < 126
  then (if x < 124 then 399 else (if x < 125 then 403 else 407)) else (if x < 128 then (if x < 127 then 408
  else 414) else (if x < 129 then 417 else 418))) else (if x < 133 then (if x < 131 then 424 else (if x < 132
  then 426 else 435)) else (if x < 135 then (if x < 134 then 442 else 453) else (if x < 136 then 454 else
  458)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 460 else (if x < 139 then
  465 else 467)) else (if x < 142 then (if x < 141 then 470 else 478) else (if x < 143 then 480 else 481)))
  else (if x < 147 then (if x < 145 then 484 else (if x < 146 then 486 else 492)) else (if x < 149 then (if x
  < 148 then 508 else 512) else (if x < 150 then 526 else 529)))) else (if x < 158 then (if x < 154 then (if x
  < 152 then 530 else (if x < 153 then 541 else 551)) else (if x < 156 then (if x < 155 then 559 else 573)
  else (if x < 157 then 578 else 581))) else (if x < 161 then (if x < 159 then 583 else (if x < 160 then 584
  else 585)) else (if x < 163 then (if x < 162 then 597 else 601) else (if x < 164 then 604 else 608)))) else
  if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 625 else (if x < 167 then
  637 else 649)) else (if x < 169 then 652 else (if x < 170 then 656 else 661))) else (if x < 174 then (if x <
  172 then 662 else (if x < 173 then 667 else 669)) else (if x < 176 then (if x < 175 then 684 else 696) else
  (if x < 177 then 698 else 714)))) else (if x < 185 then (if x < 181 then (if x < 179 then 738 else (if x <
  180 then 749 else 755)) else (if x < 183 then (if x < 182 then 762 else 766) else (if x < 184 then 768 else
  776))) else (if x < 188 then (if x < 186 then 789 else (if x < 187 then 807 else 814)) else (if x < 190 then
  (if x < 189 then 816 else 846) else (if x < 191 then 849 else 862)))) else if x < 206 then (if x < 199 then
  (if x < 195 then (if x < 193 then 863 else (if x < 194 then 873 else 897)) else (if x < 197 then (if x < 196
  then 926 else 956) else (if x < 198 then 958 else 964))) else (if x < 202 then (if x < 200 then 981 else (if
  x < 201 then 993 else 997)) else (if x < 204 then (if x < 203 then 998 else 1019) else (if x < 205 then 1026
  else 1028)))) else (if x < 213 then (if x < 209 then (if x < 207 then 1029 else (if x < 208 then 1030 else
  1060)) else (if x < 211 then (if x < 210 then 1141 else 1143) else (if x < 212 then 1155 else 1200))) else
  (if x < 216 then (if x < 214 then 1201 else (if x < 215 then 1202 else 1203)) else (if x < 218 then (if x <
  217 then 1204 else 1205) else (if x < 219 then 1206 else 1207))))

def cellRank_3 (x : ℕ) : ℕ :=
  if x < 180 then if x < 90 then if x < 45 then if x < 22 then if x < 11 then (if x < 5 then (if x < 2 then
  (if x < 1 then 0 else 0) else (if x < 3 then 53 else (if x < 4 then 39 else 58))) else (if x < 8 then (if x
  < 6 then 56 else (if x < 7 then 36 else 22)) else (if x < 9 then 36 else (if x < 10 then 4 else 51)))) else
  (if x < 16 then (if x < 13 then (if x < 12 then 0 else 36) else (if x < 14 then 21 else (if x < 15 then 13
  else 9))) else (if x < 19 then (if x < 17 then 5 else (if x < 18 then 0 else 0)) else (if x < 20 then 0 else
  (if x < 21 then 131 else 115)))) else if x < 33 then (if x < 27 then (if x < 24 then (if x < 23 then 159
  else 165) else (if x < 25 then 155 else (if x < 26 then 138 else 122))) else (if x < 30 then (if x < 28 then
  104 else (if x < 29 then 166 else 60)) else (if x < 31 then 161 else (if x < 32 then 114 else 110)))) else
  (if x < 39 then (if x < 36 then (if x < 34 then 41 else (if x < 35 then 69 else 32)) else (if x < 37 then 48
  else (if x < 38 then 0 else 62))) else (if x < 42 then (if x < 40 then 135 else (if x < 41 then 142 else
  79)) else (if x < 43 then 145 else (if x < 44 then 116 else 173)))) else if x < 67 then if x < 56 then (if x
  < 50 then (if x < 47 then (if x < 46 then 175 else 190) else (if x < 48 then 129 else (if x < 49 then 188
  else 151))) else (if x < 53 then (if x < 51 then 167 else (if x < 52 then 76 else 80)) else (if x < 54 then
  54 else (if x < 55 then 148 else 168)))) else (if x < 61 then (if x < 58 then (if x < 57 then 43 else 55)
  else (if x < 59 then 177 else (if x < 60 then 101 else 141))) else (if x < 64 then (if x < 62 then 81 else
  (if x < 63 then 111 else 67)) else (if x < 65 then 108 else (if x < 66 then 67 else 130)))) else if x < 78
  then (if x < 72 then (if x < 69 then (if x < 68 then 0 else 109) else (if x < 70 then 67 else (if x < 71
  then 61 else 0))) else (if x < 75 then (if x < 73 then 92 else (if x < 74 then 171 else 192)) else (if x <
  76 then 137 else (if x < 77 then 75 else 199)))) else (if x < 84 then (if x < 81 then (if x < 79 then 172
  else (if x < 80 then 89 else 125)) else (if x < 82 then 0 else (if x < 83 then 37 else 0))) else (if x < 87
  then (if x < 85 then 37 else (if x < 86 then 0 else 0)) else (if x < 88 then 0 else (if x < 89 then 37 else
  0)))) else if x < 135 then if x < 112 then if x < 101 then (if x < 95 then (if x < 92 then (if x < 91 then 0
  else 0) else (if x < 93 then 147 else (if x < 94 then 180 else 25))) else (if x < 98 then (if x < 96 then
  143 else (if x < 97 then 195 else 183)) else (if x < 99 then 113 else (if x < 100 then 0 else 0)))) else (if
  x < 106 then (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104 then 0 else (if x < 105 then 0
  else 0))) else (if x < 109 then (if x < 107 then 0 else (if x < 108 then 0 else 0)) else (if x < 110 then 0
  else (if x < 111 then 77 else 178)))) else if x < 123 then (if x < 117 then (if x < 114 then (if x < 113
  then 186 else 57) else (if x < 115 then 12 else (if x < 116 then 176 else 97))) else (if x < 120 then (if x
  < 118 then 33 else (if x < 119 then 0 else 0)) else (if x < 121 then 0 else (if x < 122 then 0 else 0))))
  else (if x < 129 then (if x < 126 then (if x < 124 then 0 else (if x < 125 then 0 else 0)) else (if x < 127
  then 0 else (if x < 128 then 0 else 0))) else (if x < 132 then (if x < 130 then 95 else (if x < 131 then 203
  else 197)) else (if x < 133 then 73 else (if x < 134 then 7 else 47)))) else if x < 157 then if x < 146 then
  (if x < 140 then (if x < 137 then (if x < 136 then 102 else 87) else (if x < 138 then 0 else (if x < 139
  then 0 else 0))) else (if x < 143 then (if x < 141 then 0 else (if x < 142 then 0 else 0)) else (if x < 144
  then 0 else (if x < 145 then 0 else 0)))) else (if x < 151 then (if x < 148 then (if x < 147 then 0 else 0)
  else (if x < 149 then 68 else (if x < 150 then 185 else 204))) else (if x < 154 then (if x < 152 then 91
  else (if x < 153 then 12 else 71)) else (if x < 155 then 49 else (if x < 156 then 33 else 0)))) else if x <
  168 then (if x < 162 then (if x < 159 then (if x < 158 then 0 else 0) else (if x < 160 then 0 else (if x <
  161 then 0 else 0))) else (if x < 165 then (if x < 163 then 0 else (if x < 164 then 0 else 0)) else (if x <
  166 then 0 else (if x < 167 then 0 else 95)))) else (if x < 174 then (if x < 171 then (if x < 169 then 202
  else (if x < 170 then 207 else 73)) else (if x < 172 then 17 else (if x < 173 then 42 else 86))) else (if x
  < 177 then (if x < 175 then 0 else (if x < 176 then 0 else 0)) else (if x < 178 then 0 else (if x < 179 then
  0 else 0)))) else if x < 270 then if x < 225 then if x < 202 then if x < 191 then (if x < 185 then (if x <
  182 then (if x < 181 then 0 else 0) else (if x < 183 then 0 else (if x < 184 then 0 else 0))) else (if x <
  188 then (if x < 186 then 8 else (if x < 187 then 88 else 208)) else (if x < 189 then 196 else (if x < 190
  then 65 else 16)))) else (if x < 196 then (if x < 193 then (if x < 192 then 93 else 96) else (if x < 194
  then 112 else (if x < 195 then 0 else 0))) else (if x < 199 then (if x < 197 then 0 else (if x < 198 then 0
  else 0)) else (if x < 200 then 0 else (if x < 201 then 0 else 0)))) else if x < 213 then (if x < 207 then
  (if x < 204 then (if x < 203 then 0 else 0) else (if x < 205 then 0 else (if x < 206 then 105 else 181)))
  else (if x < 210 then (if x < 208 then 201 else (if x < 209 then 66 else 24)) else (if x < 211 then 98 else
  (if x < 212 then 163 else 119)))) else (if x < 219 then (if x < 216 then (if x < 214 then 74 else (if x <
  215 then 0 else 0)) else (if x < 217 then 0 else (if x < 218 then 0 else 0))) else (if x < 222 then (if x <
  220 then 0 else (if x < 221 then 0 else 0)) else (if x < 223 then 0 else (if x < 224 then 0 else 0)))) else
  if x < 247 then if x < 236 then (if x < 230 then (if x < 227 then (if x < 226 then 184 else 182) else (if x
  < 228 then 72 else (if x < 229 then 12 else 162))) else (if x < 233 then (if x < 231 then 49 else (if x <
  232 then 33 else 0)) else (if x < 234 then 0 else (if x < 235 then 0 else 0)))) else (if x < 241 then (if x
  < 238 then (if x < 237 then 0 else 0) else (if x < 239 then 0 else (if x < 240 then 0 else 0))) else (if x <
  244 then (if x < 242 then 0 else (if x < 243 then 0 else 100)) else (if x < 245 then 209 else (if x < 246
  then 205 else 73)))) else if x < 258 then (if x < 252 then (if x < 249 then (if x < 248 then 126 else 144)
  else (if x < 250 then 156 else (if x < 251 then 0 else 0))) else (if x < 255 then (if x < 253 then 0 else
  (if x < 254 then 0 else 0)) else (if x < 256 then 0 else (if x < 257 then 0 else 0)))) else (if x < 264 then
  (if x < 261 then (if x < 259 then 0 else (if x < 260 then 0 else 0)) else (if x < 262 then 14 else (if x <
  263 then 152 else 211))) else (if x < 267 then (if x < 265 then 206 else (if x < 266 then 63 else 6)) else
  (if x < 268 then 153 else (if x < 269 then 106 else 38)))) else if x < 315 then if x < 292 then if x < 281
  then (if x < 275 then (if x < 272 then (if x < 271 then 0 else 0) else (if x < 273 then 0 else (if x < 274
  then 0 else 0))) else (if x < 278 then (if x < 276 then 0 else (if x < 277 then 30 else 0)) else (if x < 279
  then 0 else (if x < 280 then 0 else 83)))) else (if x < 286 then (if x < 283 then (if x < 282 then 140 else
  200) else (if x < 284 then 170 else (if x < 285 then 45 else 19))) else (if x < 289 then (if x < 287 then
  124 else (if x < 288 then 139 else 117)) else (if x < 290 then 35 else (if x < 291 then 134 else 0)))) else
  if x < 303 then (if x < 297 then (if x < 294 then (if x < 293 then 120 else 0) else (if x < 295 then 46 else
  (if x < 296 then 50 else 40))) else (if x < 300 then (if x < 298 then 0 else (if x < 299 then 136 else 84))
  else (if x < 301 then 169 else (if x < 302 then 146 else 107)))) else (if x < 309 then (if x < 306 then (if
  x < 304 then 10 else (if x < 305 then 23 else 44)) else (if x < 307 then 128 else (if x < 308 then 64 else
  191))) else (if x < 312 then (if x < 310 then 187 else (if x < 311 then 160 else 150)) else (if x < 313 then
  149 else (if x < 314 then 59 else 123)))) else if x < 338 then if x < 326 then (if x < 320 then (if x < 317
  then (if x < 316 then 158 else 179) else (if x < 318 then 154 else (if x < 319 then 198 else 164))) else (if
  x < 323 then (if x < 321 then 133 else (if x < 322 then 26 else 2)) else (if x < 324 then 0 else (if x < 325
  then 29 else 18)))) else (if x < 332 then (if x < 329 then (if x < 327 then 121 else (if x < 328 then 174
  else 210)) else (if x < 330 then 132 else (if x < 331 then 157 else 52))) else (if x < 335 then (if x < 333
  then 82 else (if x < 334 then 85 else 78)) else (if x < 336 then 118 else (if x < 337 then 194 else 189))))
  else if x < 349 then (if x < 343 then (if x < 340 then (if x < 339 then 193 else 127) else (if x < 341 then
  34 else (if x < 342 then 0 else 0))) else (if x < 346 then (if x < 344 then 0 else (if x < 345 then 1 else
  3)) else (if x < 347 then 99 else (if x < 348 then 103 else 20)))) else (if x < 355 then (if x < 352 then
  (if x < 350 then 27 else (if x < 351 then 20 else 15)) else (if x < 353 then 28 else (if x < 354 then 11
  else 20))) else (if x < 358 then (if x < 356 then 70 else (if x < 357 then 94 else 90)) else (if x < 359
  then 31 else (if x < 360 then 0 else 0))))

def rankTag_3 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then
  104 else (if x < 2 then 1344 else 1322)) else (if x < 4 then 1345 else (if x < 5 then 102 else 1016))) else
  (if x < 9 then (if x < 7 then 1266 else (if x < 8 then 300 else 422)) else (if x < 11 then (if x < 10 then
  1015 else 1303) else (if x < 12 then 204 else 301)))) else (if x < 20 then (if x < 16 then (if x < 14 then
  1014 else (if x < 15 then 1261 else 202)) else (if x < 18 then (if x < 17 then 303 else 302) else (if x < 19
  then 1325 else 1285))) else (if x < 23 then (if x < 21 then 201 else (if x < 22 then 1013 else 100)) else
  (if x < 25 then (if x < 24 then 1304 else 304) else (if x < 26 then 1094 else 1321)))) else if x < 41 then
  (if x < 34 then (if x < 30 then (if x < 28 then 200 else (if x < 29 then 203 else 1324)) else (if x < 32
  then (if x < 31 then 223 else 1358) else (if x < 33 then 1035 else 316))) else (if x < 37 then (if x < 35
  then 1340 else (if x < 36 then 1289 else 101)) else (if x < 39 then (if x < 38 then 121 else 1269) else (if
  x < 40 then 1003 else 219)))) else (if x < 48 then (if x < 44 then (if x < 42 then 1033 else (if x < 43 then
  307 else 1056)) else (if x < 46 then (if x < 45 then 1305 else 1284) else (if x < 47 then 217 else 305)))
  else (if x < 51 then (if x < 49 then 1036 else (if x < 50 then 311 else 218)) else (if x < 53 then (if x <
  52 then 103 else 206) else (if x < 54 then 1002 else 1053)))) else if x < 82 then if x < 68 then (if x < 61
  then (if x < 58 then (if x < 56 then 1057 else (if x < 57 then 1005 else 1113)) else (if x < 59 then 1004
  else (if x < 60 then 212 else 108))) else (if x < 64 then (if x < 62 then 1070 else (if x < 63 then 1038
  else 1265)) else (if x < 66 then (if x < 65 then 1307 else 402) else (if x < 67 then 403 else 116)))) else
  (if x < 75 then (if x < 71 then (if x < 69 then 415 else (if x < 70 then 1034 else 1355)) else (if x < 73
  then (if x < 72 then 306 else 404) else (if x < 74 then 401 else 324))) else (if x < 78 then (if x < 76 then
  1076 else (if x < 77 then 1051 else 1110)) else (if x < 80 then (if x < 79 then 209 else 1041) else (if x <
  81 then 1052 else 1061)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x < 83 then 207 else (if
  x < 84 then 1280 else 1299)) else (if x < 87 then (if x < 86 then 208 else 312) else (if x < 88 then 315
  else 417))) else (if x < 92 then (if x < 90 then 1079 else (if x < 91 then 1357 else 400)) else (if x < 94
  then (if x < 93 then 1072 else 308) else (if x < 95 then 1356 else 416)))) else (if x < 103 then (if x < 99
  then (if x < 97 then 313 else (if x < 98 then 1116 else 309)) else (if x < 101 then (if x < 100 then 1346
  else 1243) else (if x < 102 then 1059 else 310))) else (if x < 106 then (if x < 104 then 1347 else (if x <
  105 then 106 else 418)) else (if x < 108 then (if x < 107 then 1268 else 1302) else (if x < 109 then 115
  else 119)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if x <
  111 then 1032 else (if x < 112 then 1062 else 318)) else (if x < 114 then 1098 else (if x < 115 then 1031
  else 1021))) else (if x < 119 then (if x < 117 then 1043 else (if x < 118 then 1288 else 1335)) else (if x <
  121 then (if x < 120 then 319 else 215) else (if x < 122 then 1326 else 105)))) else (if x < 130 then (if x
  < 126 then (if x < 124 then 213 else (if x < 125 then 1286 else 1080)) else (if x < 128 then (if x < 127
  then 1247 else 1339) else (if x < 129 then 1306 else 112))) else (if x < 133 then (if x < 131 then 117 else
  (if x < 132 then 1020 else 1329)) else (if x < 135 then (if x < 134 then 1320 else 1290) else (if x < 136
  then 1039 else 1298)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 1075 else
  (if x < 139 then 1025 else 1287)) else (if x < 142 then (if x < 141 then 1281 else 1060) else (if x < 143
  then 1040 else 1095))) else (if x < 147 then (if x < 145 then 1248 else (if x < 146 then 1042 else 1301))
  else (if x < 149 then (if x < 148 then 1092 else 1054) else (if x < 150 then 211 else 210)))) else (if x <
  158 then (if x < 154 then (if x < 152 then 114 else (if x < 153 then 1262 else 1267)) else (if x < 156 then
  (if x < 155 then 1317 else 1024) else (if x < 157 then 1249 else 205))) else (if x < 161 then (if x < 159
  then 214 else (if x < 160 then 1022 else 1310)) else (if x < 163 then (if x < 162 then 109 else 1229) else
  (if x < 164 then 314 else 1319)))) else if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then
  (if x < 166 then 1023 else (if x < 167 then 107 else 1050)) else (if x < 169 then 1055 else (if x < 170 then
  1300 else 1283))) else (if x < 174 then (if x < 172 then 1073 else (if x < 173 then 1078 else 1044)) else
  (if x < 176 then (if x < 175 then 1327 else 110) else (if x < 177 then 1115 else 1058)))) else (if x < 185
  then (if x < 181 then (if x < 179 then 1111 else (if x < 180 then 1316 else 1093)) else (if x < 183 then (if
  x < 182 then 413 else 409) else (if x < 184 then 1097 else 414))) else (if x < 188 then (if x < 186 then 410
  else (if x < 187 then 1112 else 1309)) else (if x < 190 then (if x < 189 then 113 else 1337) else (if x <
  191 then 111 else 1308)))) else if x < 206 then (if x < 199 then (if x < 195 then (if x < 193 then 1074 else
  (if x < 194 then 1338 else 1336)) else (if x < 197 then (if x < 196 then 1096 else 407) else (if x < 198
  then 1131 else 1318))) else (if x < 202 then (if x < 200 then 1077 else (if x < 201 then 1282 else 408))
  else (if x < 204 then (if x < 203 then 411 else 1130) else (if x < 205 then 405 else 1245)))) else (if x <
  213 then (if x < 209 then (if x < 207 then 1264 else (if x < 208 then 406 else 412)) else (if x < 211 then
  (if x < 210 then 1244 else 1328) else (if x < 212 then 1263 else 0))) else (if x < 216 then (if x < 214 then
  0 else (if x < 215 then 0 else 0)) else (if x < 218 then (if x < 217 then 0 else 0) else (if x < 219 then 0
  else 0))))

def sortedC_4 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then 5
  else (if x < 2 then 13 else 14)) else (if x < 4 then 15 else (if x < 5 then 23 else 28))) else (if x < 9
  then (if x < 7 then 30 else (if x < 8 then 31 else 40)) else (if x < 11 then (if x < 10 then 41 else 42)
  else (if x < 12 then 46 else 47)))) else (if x < 20 then (if x < 16 then (if x < 14 then 53 else (if x < 15
  then 54 else 55)) else (if x < 18 then (if x < 17 then 58 else 59) else (if x < 19 then 61 else 62))) else
  (if x < 23 then (if x < 21 then 64 else (if x < 22 then 69 else 70)) else (if x < 25 then (if x < 24 then 73
  else 78) else (if x < 26 then 79 else 81)))) else if x < 41 then (if x < 34 then (if x < 30 then (if x < 28
  then 82 else (if x < 29 then 83 else 84)) else (if x < 32 then (if x < 31 then 85 else 86) else (if x < 33
  then 103 else 104))) else (if x < 37 then (if x < 35 then 107 else (if x < 36 then 113 else 116)) else (if x
  < 39 then (if x < 38 then 117 else 127) else (if x < 40 then 131 else 134)))) else (if x < 48 then (if x <
  44 then (if x < 42 then 148 else (if x < 43 then 155 else 156)) else (if x < 46 then (if x < 45 then 162
  else 163) else (if x < 47 then 177 else 179))) else (if x < 51 then (if x < 49 then 180 else (if x < 50 then
  182 else 184)) else (if x < 53 then (if x < 52 then 188 else 194) else (if x < 54 then 201 else 207)))) else
  if x < 82 then if x < 68 then (if x < 61 then (if x < 58 then (if x < 56 then 212 else (if x < 57 then 213
  else 214)) else (if x < 59 then 217 else (if x < 60 then 222 else 223))) else (if x < 64 then (if x < 62
  then 225 else (if x < 63 then 228 else 229)) else (if x < 66 then (if x < 65 then 230 else 231) else (if x <
  67 then 233 else 235)))) else (if x < 75 then (if x < 71 then (if x < 69 then 241 else (if x < 70 then 246
  else 248)) else (if x < 73 then (if x < 72 then 249 else 251) else (if x < 74 then 252 else 253))) else (if
  x < 78 then (if x < 76 then 258 else (if x < 77 then 262 else 264)) else (if x < 80 then (if x < 79 then 269
  else 270) else (if x < 81 then 277 else 279)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x <
  83 then 283 else (if x < 84 then 284 else 285)) else (if x < 87 then (if x < 86 then 286 else 287) else (if
  x < 88 then 294 else 295))) else (if x < 92 then (if x < 90 then 296 else (if x < 91 then 297 else 300))
  else (if x < 94 then (if x < 93 then 303 else 304) else (if x < 95 then 307 else 308)))) else (if x < 103
  then (if x < 99 then (if x < 97 then 312 else (if x < 98 then 313 else 316)) else (if x < 101 then (if x <
  100 then 320 else 321) else (if x < 102 then 324 else 326))) else (if x < 106 then (if x < 104 then 327 else
  (if x < 105 then 329 else 335)) else (if x < 108 then (if x < 107 then 336 else 339) else (if x < 109 then
  347 else 359)))) else if x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if
  x < 111 then 360 else (if x < 112 then 366 else 372)) else (if x < 114 then 378 else (if x < 115 then 385
  else 387))) else (if x < 119 then (if x < 117 then 393 else (if x < 118 then 396 else 397)) else (if x < 121
  then (if x < 120 then 403 else 407) else (if x < 122 then 408 else 414)))) else (if x < 130 then (if x < 126
  then (if x < 124 then 417 else (if x < 125 then 418 else 424)) else (if x < 128 then (if x < 127 then 426
  else 430) else (if x < 129 then 431 else 438))) else (if x < 133 then (if x < 131 then 440 else (if x < 132
  then 442 else 454)) else (if x < 135 then (if x < 134 then 455 else 460) else (if x < 136 then 465 else
  467)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 478 else (if x < 139 then
  480 else 481)) else (if x < 142 then (if x < 141 then 486 else 488) else (if x < 143 then 491 else 492)))
  else (if x < 147 then (if x < 145 then 506 else (if x < 146 then 507 else 509)) else (if x < 149 then (if x
  < 148 then 512 else 525) else (if x < 150 then 530 else 538)))) else (if x < 158 then (if x < 154 then (if x
  < 152 then 551 else (if x < 153 then 552 else 563)) else (if x < 156 then (if x < 155 then 572 else 573)
  else (if x < 157 then 581 else 584))) else (if x < 161 then (if x < 159 then 588 else (if x < 160 then 595
  else 597)) else (if x < 163 then (if x < 162 then 604 else 607) else (if x < 164 then 608 else 609)))) else
  if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then 625 else (if x < 167 then
  632 else 637)) else (if x < 169 then 652 else (if x < 170 then 661 else 667))) else (if x < 174 then (if x <
  172 then 669 else (if x < 173 then 684 else 696)) else (if x < 176 then (if x < 175 then 698 else 700) else
  (if x < 177 then 709 else 712)))) else (if x < 185 then (if x < 181 then (if x < 179 then 714 else (if x <
  180 then 754 else 759)) else (if x < 183 then (if x < 182 then 764 else 768) else (if x < 184 then 773 else
  775))) else (if x < 188 then (if x < 186 then 780 else (if x < 187 then 807 else 816)) else (if x < 190 then
  (if x < 189 then 829 else 844) else (if x < 191 then 846 else 849)))) else if x < 206 then (if x < 199 then
  (if x < 195 then (if x < 193 then 850 else (if x < 194 then 854 else 860)) else (if x < 197 then (if x < 196
  then 863 else 873) else (if x < 198 then 880 else 883))) else (if x < 202 then (if x < 200 then 887 else (if
  x < 201 then 926 else 958)) else (if x < 204 then (if x < 203 then 981 else 997) else (if x < 205 then 1008
  else 1014)))) else (if x < 213 then (if x < 209 then (if x < 207 then 1021 else (if x < 208 then 1026 else
  1030)) else (if x < 211 then (if x < 210 then 1031 else 1057) else (if x < 212 then 1066 else 1128))) else
  (if x < 216 then (if x < 214 then 1143 else (if x < 215 then 1200 else 1201)) else (if x < 218 then (if x <
  217 then 1202 else 1203) else (if x < 219 then 1204 else 1205))))

def cellRank_4 (x : ℕ) : ℕ :=
  if x < 180 then if x < 90 then if x < 45 then if x < 22 then if x < 11 then (if x < 5 then (if x < 2 then
  (if x < 1 then 0 else 0) else (if x < 3 then 53 else (if x < 4 then 41 else 58))) else (if x < 8 then (if x
  < 6 then 56 else (if x < 7 then 38 else 21)) else (if x < 9 then 38 else (if x < 10 then 4 else 52)))) else
  (if x < 16 then (if x < 13 then (if x < 12 then 0 else 4) else (if x < 14 then 20 else (if x < 15 then 12
  else 8))) else (if x < 19 then (if x < 17 then 5 else (if x < 18 then 0 else 0)) else (if x < 20 then 0 else
  (if x < 21 then 126 else 111)))) else if x < 33 then (if x < 27 then (if x < 24 then (if x < 23 then 157
  else 165) else (if x < 25 then 155 else (if x < 26 then 135 else 118))) else (if x < 30 then (if x < 28 then
  100 else (if x < 29 then 167 else 59)) else (if x < 31 then 160 else (if x < 32 then 145 else 40)))) else
  (if x < 39 then (if x < 36 then (if x < 34 then 84 else (if x < 35 then 68 else 33)) else (if x < 37 then 50
  else (if x < 38 then 0 else 61))) else (if x < 42 then (if x < 40 then 132 else (if x < 41 then 138 else
  77)) else (if x < 43 then 140 else (if x < 44 then 113 else 171)))) else if x < 67 then if x < 56 then (if x
  < 50 then (if x < 47 then (if x < 46 then 173 else 191) else (if x < 48 then 124 else (if x < 49 then 187
  else 149))) else (if x < 53 then (if x < 51 then 124 else (if x < 52 then 142 else 94)) else (if x < 54 then
  166 else (if x < 55 then 147 else 168)))) else (if x < 61 then (if x < 58 then (if x < 57 then 43 else 55)
  else (if x < 59 then 178 else (if x < 60 then 96 else 137))) else (if x < 64 then (if x < 62 then 78 else
  (if x < 63 then 105 else 66)) else (if x < 65 then 103 else (if x < 66 then 66 else 125)))) else if x < 78
  then (if x < 72 then (if x < 69 then (if x < 68 then 0 else 104) else (if x < 70 then 125 else (if x < 71
  then 0 else 127))) else (if x < 75 then (if x < 73 then 158 else (if x < 74 then 210 else 195)) else (if x <
  76 then 134 else (if x < 77 then 75 else 202)))) else (if x < 84 then (if x < 81 then (if x < 79 then 170
  else (if x < 80 then 82 else 120)) else (if x < 82 then 0 else (if x < 83 then 39 else 0))) else (if x < 87
  then (if x < 85 then 39 else (if x < 86 then 0 else 0)) else (if x < 88 then 0 else (if x < 89 then 0 else
  0)))) else if x < 135 then if x < 112 then if x < 101 then (if x < 95 then (if x < 92 then (if x < 91 then 0
  else 154) else (if x < 93 then 162 else (if x < 94 then 193 else 26))) else (if x < 98 then (if x < 96 then
  139 else (if x < 97 then 200 else 182)) else (if x < 99 then 110 else (if x < 100 then 0 else 0)))) else (if
  x < 106 then (if x < 103 then (if x < 102 then 0 else 0) else (if x < 104 then 0 else (if x < 105 then 0
  else 0))) else (if x < 109 then (if x < 107 then 0 else (if x < 108 then 0 else 0)) else (if x < 110 then 46
  else (if x < 111 then 129 else 205)))) else if x < 123 then (if x < 117 then (if x < 114 then (if x < 113
  then 186 else 57) else (if x < 115 then 11 else (if x < 116 then 174 else 92))) else (if x < 120 then (if x
  < 118 then 36 else (if x < 119 then 0 else 0)) else (if x < 121 then 0 else (if x < 122 then 0 else 0))))
  else (if x < 129 then (if x < 126 then (if x < 124 then 0 else (if x < 125 then 0 else 0)) else (if x < 127
  then 0 else (if x < 128 then 0 else 0))) else (if x < 132 then (if x < 130 then 130 else (if x < 131 then
  184 else 201)) else (if x < 133 then 72 else (if x < 134 then 7 else 49)))) else if x < 157 then if x < 146
  then (if x < 140 then (if x < 137 then (if x < 136 then 97 else 81) else (if x < 138 then 0 else (if x < 139
  then 0 else 0))) else (if x < 143 then (if x < 141 then 0 else (if x < 142 then 0 else 0)) else (if x < 144
  then 0 else (if x < 145 then 0 else 0)))) else (if x < 151 then (if x < 148 then (if x < 147 then 0 else 29)
  else (if x < 149 then 101 else (if x < 150 then 212 else 207))) else (if x < 154 then (if x < 152 then 85
  else (if x < 153 then 11 else 70)) else (if x < 155 then 51 else (if x < 156 then 36 else 0)))) else if x <
  168 then (if x < 162 then (if x < 159 then (if x < 158 then 0 else 0) else (if x < 160 then 0 else (if x <
  161 then 0 else 0))) else (if x < 165 then (if x < 163 then 0 else (if x < 164 then 0 else 0)) else (if x <
  166 then 0 else (if x < 167 then 0 else 108)))) else (if x < 174 then (if x < 171 then (if x < 169 then 179
  else (if x < 170 then 208 else 72)) else (if x < 172 then 15 else (if x < 173 then 42 else 80))) else (if x
  < 177 then (if x < 175 then 0 else (if x < 176 then 0 else 0)) else (if x < 178 then 0 else (if x < 179 then
  0 else 0)))) else if x < 270 then if x < 225 then if x < 202 then if x < 191 then (if x < 185 then (if x <
  182 then (if x < 181 then 0 else 0) else (if x < 183 then 0 else (if x < 184 then 0 else 0))) else (if x <
  188 then (if x < 186 then 0 else (if x < 187 then 0 else 185)) else (if x < 189 then 177 else (if x < 190
  then 64 else 14)))) else (if x < 196 then (if x < 193 then (if x < 192 then 87 else 91) else (if x < 194
  then 109 else (if x < 195 then 0 else 0))) else (if x < 199 then (if x < 197 then 0 else (if x < 198 then 0
  else 0)) else (if x < 200 then 0 else (if x < 201 then 0 else 0)))) else if x < 213 then (if x < 207 then
  (if x < 204 then (if x < 203 then 0 else 0) else (if x < 205 then 0 else (if x < 206 then 86 else 183)))
  else (if x < 210 then (if x < 208 then 203 else (if x < 209 then 65 else 25)) else (if x < 211 then 93 else
  (if x < 212 then 161 else 116)))) else (if x < 219 then (if x < 216 then (if x < 214 then 74 else (if x <
  215 then 0 else 0)) else (if x < 217 then 0 else (if x < 218 then 0 else 0))) else (if x < 222 then (if x <
  220 then 0 else (if x < 221 then 0 else 0)) else (if x < 223 then 0 else (if x < 224 then 0 else 107))))
  else if x < 247 then if x < 236 then (if x < 230 then (if x < 227 then (if x < 226 then 209 else 206) else
  (if x < 228 then 71 else (if x < 229 then 15 else 146))) else (if x < 233 then (if x < 231 then 150 else (if
  x < 232 then 0 else 0)) else (if x < 234 then 0 else (if x < 235 then 0 else 0)))) else (if x < 241 then (if
  x < 238 then (if x < 237 then 0 else 0) else (if x < 239 then 0 else (if x < 240 then 0 else 0))) else (if x
  < 244 then (if x < 242 then 0 else (if x < 243 then 0 else 0)) else (if x < 245 then 197 else (if x < 246
  then 176 else 64)))) else if x < 258 then (if x < 252 then (if x < 249 then (if x < 248 then 121 else 194)
  else (if x < 250 then 188 else (if x < 251 then 148 else 0))) else (if x < 255 then (if x < 253 then 0 else
  (if x < 254 then 0 else 0)) else (if x < 256 then 0 else (if x < 257 then 0 else 0)))) else (if x < 264 then
  (if x < 261 then (if x < 259 then 0 else (if x < 260 then 0 else 0)) else (if x < 262 then 0 else (if x <
  263 then 115 else 189))) else (if x < 267 then (if x < 265 then 204 else (if x < 266 then 62 else 6)) else
  (if x < 268 then 151 else (if x < 269 then 192 else 88)))) else if x < 315 then if x < 292 then if x < 281
  then (if x < 275 then (if x < 272 then (if x < 271 then 47 else 24) else (if x < 273 then 0 else (if x < 274
  then 18 else 0))) else (if x < 278 then (if x < 276 then 0 else (if x < 277 then 0 else 0)) else (if x < 279
  then 0 else (if x < 280 then 0 else 0)))) else (if x < 286 then (if x < 283 then (if x < 282 then 98 else
  199) else (if x < 284 then 169 else (if x < 285 then 45 else 17))) else (if x < 289 then (if x < 287 then
  119 else (if x < 288 then 136 else 153)) else (if x < 290 then 60 else (if x < 291 then 152 else 73)))) else
  if x < 303 then (if x < 297 then (if x < 294 then (if x < 293 then 133 else 67) else (if x < 295 then 22
  else (if x < 296 then 0 else 35))) else (if x < 300 then (if x < 298 then 22 else (if x < 299 then 0 else
  34)) else (if x < 301 then 114 else (if x < 302 then 143 else 102)))) else (if x < 309 then (if x < 306 then
  (if x < 304 then 9 else (if x < 305 then 23 else 44)) else (if x < 307 then 123 else (if x < 308 then 63
  else 198))) else (if x < 312 then (if x < 310 then 211 else (if x < 311 then 180 else 181)) else (if x < 313
  then 175 else (if x < 314 then 90 else 54)))) else if x < 338 then if x < 326 then (if x < 320 then (if x <
  317 then (if x < 316 then 141 else 90) else (if x < 318 then 106 else (if x < 319 then 144 else 163))) else
  (if x < 323 then (if x < 321 then 131 else (if x < 322 then 27 else 2)) else (if x < 324 then 0 else (if x <
  325 then 31 else 16)))) else (if x < 332 then (if x < 329 then (if x < 327 then 117 else (if x < 328 then
  172 else 213)) else (if x < 330 then 164 else (if x < 331 then 156 else 112))) else (if x < 335 then (if x <
  333 then 79 else (if x < 334 then 48 else 76)) else (if x < 336 then 128 else (if x < 337 then 159 else
  190)))) else if x < 349 then (if x < 343 then (if x < 340 then (if x < 339 then 196 else 122) else (if x <
  341 then 37 else (if x < 342 then 0 else 0))) else (if x < 346 then (if x < 344 then 0 else (if x < 345 then
  1 else 3)) else (if x < 347 then 95 else (if x < 348 then 99 else 19)))) else (if x < 355 then (if x < 352
  then (if x < 350 then 28 else (if x < 351 then 19 else 13)) else (if x < 353 then 30 else (if x < 354 then
  10 else 13))) else (if x < 358 then (if x < 356 then 69 else (if x < 357 then 89 else 83)) else (if x < 359
  then 32 else (if x < 360 then 0 else 0))))

def rankTag_4 (x : ℕ) : ℕ :=
  if x < 110 then if x < 55 then if x < 27 then if x < 13 then (if x < 6 then (if x < 3 then (if x < 1 then
  104 else (if x < 2 then 1344 else 1322)) else (if x < 4 then 1345 else (if x < 5 then 102 else 1016))) else
  (if x < 9 then (if x < 7 then 1266 else (if x < 8 then 300 else 1015)) else (if x < 11 then (if x < 10 then
  1303 else 204) else (if x < 12 then 301 else 1014)))) else (if x < 20 then (if x < 16 then (if x < 14 then
  202 else (if x < 15 then 303 else 302)) else (if x < 18 then (if x < 17 then 1325 else 1285) else (if x < 19
  then 220 else 201))) else (if x < 23 then (if x < 21 then 1013 else (if x < 22 then 100 else 217)) else (if
  x < 25 then (if x < 24 then 1304 else 1271) else (if x < 26 then 304 else 1094)))) else if x < 41 then (if x
  < 34 then (if x < 30 then (if x < 28 then 1321 else (if x < 29 then 200 else 420)) else (if x < 32 then (if
  x < 31 then 203 else 1324) else (if x < 33 then 1358 else 1035))) else (if x < 37 then (if x < 35 then 1299
  else (if x < 36 then 219 else 316)) else (if x < 39 then (if x < 38 then 1340 else 101) else (if x < 40 then
  121 else 1032)))) else (if x < 48 then (if x < 44 then (if x < 42 then 1003 else (if x < 43 then 307 else
  1056)) else (if x < 46 then (if x < 45 then 1305 else 1284) else (if x < 47 then 1109 else 1270))) else (if
  x < 51 then (if x < 49 then 208 else (if x < 50 then 305 else 1036)) else (if x < 53 then (if x < 52 then
  311 else 103) else (if x < 54 then 1002 else 213)))) else if x < 82 then if x < 68 then (if x < 61 then (if
  x < 58 then (if x < 56 then 1057 else (if x < 57 then 1005 else 1113)) else (if x < 59 then 1004 else (if x
  < 60 then 108 else 1289))) else (if x < 64 then (if x < 62 then 1038 else (if x < 63 then 1265 else 1307))
  else (if x < 66 then (if x < 65 then 402 else 403) else (if x < 67 then 116 else 216)))) else (if x < 75
  then (if x < 71 then (if x < 69 then 1034 else (if x < 70 then 1355 else 306)) else (if x < 73 then (if x <
  72 then 404 else 401) else (if x < 74 then 1291 else 324))) else (if x < 78 then (if x < 76 then 1076 else
  (if x < 77 then 209 else 1041)) else (if x < 80 then (if x < 79 then 1061 else 207) else (if x < 81 then 312
  else 315)))) else if x < 96 then (if x < 89 then (if x < 85 then (if x < 83 then 1079 else (if x < 84 then
  1357 else 1033)) else (if x < 87 then (if x < 86 then 400 else 418) else (if x < 88 then 308 else 1269)))
  else (if x < 92 then (if x < 90 then 1356 else (if x < 91 then 212 else 313)) else (if x < 94 then (if x <
  93 then 1116 else 309) else (if x < 95 then 1052 else 1346)))) else (if x < 103 then (if x < 99 then (if x <
  97 then 1059 else (if x < 98 then 310 else 1281)) else (if x < 101 then (if x < 100 then 1347 else 106) else
  (if x < 102 then 415 else 1302))) else (if x < 106 then (if x < 104 then 115 else (if x < 105 then 119 else
  1062)) else (if x < 108 then (if x < 107 then 1317 else 419) else (if x < 109 then 416 else 318)))) else if
  x < 165 then if x < 137 then if x < 123 then (if x < 116 then (if x < 113 then (if x < 111 then 1098 else
  (if x < 112 then 1021 else 206)) else (if x < 114 then 1043 else (if x < 115 then 1300 else 1262))) else (if
  x < 119 then (if x < 117 then 319 else (if x < 118 then 1326 else 105)) else (if x < 121 then (if x < 120
  then 1286 else 1080) else (if x < 122 then 1247 else 1339)))) else (if x < 130 then (if x < 126 then (if x <
  124 then 1306 else (if x < 125 then 112 else 117)) else (if x < 128 then (if x < 127 then 1020 else 1071)
  else (if x < 129 then 1335 else 1110))) else (if x < 133 then (if x < 131 then 1129 else (if x < 132 then
  1320 else 1039)) else (if x < 135 then (if x < 134 then 215 else 1075) else (if x < 136 then 1025 else
  1287)))) else if x < 151 then (if x < 144 then (if x < 140 then (if x < 138 then 1060 else (if x < 139 then
  1040 else 1095)) else (if x < 142 then (if x < 141 then 1042 else 214) else (if x < 143 then 1051 else
  1301))) else (if x < 147 then (if x < 145 then 1318 else (if x < 146 then 1031 else 1229)) else (if x < 149
  then (if x < 148 then 1054 else 1250) else (if x < 150 then 114 else 1230)))) else (if x < 158 then (if x <
  154 then (if x < 152 then 1267 else (if x < 153 then 1290 else 1288)) else (if x < 156 then (if x < 155 then
  1091 else 1024) else (if x < 157 then 205 else 1022))) else (if x < 161 then (if x < 159 then 1072 else (if
  x < 160 then 1336 else 109)) else (if x < 163 then (if x < 162 then 314 else 1092) else (if x < 164 then
  1319 else 1329)))) else if x < 192 then if x < 178 then (if x < 171 then (if x < 168 then (if x < 166 then
  1023 else (if x < 167 then 1053 else 107)) else (if x < 169 then 1055 else (if x < 170 then 1283 else
  1078))) else (if x < 174 then (if x < 172 then 1044 else (if x < 173 then 1327 else 110)) else (if x < 176
  then (if x < 175 then 1115 else 211) else (if x < 177 then 1245 else 407)))) else (if x < 185 then (if x <
  181 then (if x < 179 then 1058 else (if x < 180 then 411 else 1310)) else (if x < 183 then (if x < 182 then
  210 else 1097) else (if x < 184 then 413 else 1130))) else (if x < 188 then (if x < 186 then 412 else (if x
  < 187 then 1112 else 113)) else (if x < 190 then (if x < 189 then 1249 else 1263) else (if x < 191 then 1337
  else 111)))) else if x < 206 then (if x < 199 then (if x < 195 then (if x < 193 then 1268 else (if x < 194
  then 1093 else 1248)) else (if x < 197 then (if x < 196 then 1074 else 1338) else (if x < 198 then 1244 else
  1308))) else (if x < 202 then (if x < 200 then 1282 else (if x < 201 then 1096 else 1131)) else (if x < 204
  then (if x < 203 then 1077 else 408) else (if x < 205 then 1264 else 1111)))) else (if x < 213 then (if x <
  209 then (if x < 207 then 409 else (if x < 208 then 405 else 406)) else (if x < 211 then (if x < 210 then
  414 else 1073) else (if x < 212 then 1309 else 410))) else (if x < 216 then (if x < 214 then 1328 else (if x
  < 215 then 0 else 0)) else (if x < 218 then (if x < 217 then 0 else 0) else (if x < 219 then 0 else 0))))

def sortedC (r0 k : ℕ) : ℕ :=
  if r0 = 0 then sortedC_0 k else if r0 = 1 then sortedC_1 k else if r0 = 2 then sortedC_2 k
  else if r0 = 3 then sortedC_3 k else sortedC_4 k
def cellRank (r0 ab : ℕ) : ℕ :=
  if r0 = 0 then cellRank_0 ab else if r0 = 1 then cellRank_1 ab else if r0 = 2 then cellRank_2 ab
  else if r0 = 3 then cellRank_3 ab else cellRank_4 ab
def rankTag (r0 k : ℕ) : ℕ :=
  if r0 = 0 then rankTag_0 k else if r0 = 1 then rankTag_1 k else if r0 = 2 then rankTag_2 k
  else if r0 = 3 then rankTag_3 k else rankTag_4 k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sortedC_strict_mono : ∀ r0 : Fin 5, ∀ k : Fin 219,
    1 ≤ sortedC r0.val 0 ∧ sortedC r0.val k.val < sortedC r0.val (k.val + 1) := by decide

def cellSpecOk (r0 a b : ℕ) : Bool :=
  let n0 := 60 + r0
  let ri := repAt n0 a; let rj := repAt n0 b
  let cv := nbg n0 (gCg n0) ri rj
  if isCov0g n0 ri rj then true
  else if isBot12g n0 ri rj then decide (cv = 0)
  else
    let rk := cellRank r0 (19 * a + b)
    let tg := rankTag r0 rk
    decide (rk < 220 ∧ cv = sortedC r0 rk ∧ cv ≤ 1181 ∧ (
      (1000 ≤ tg ∧ tg = 1000 + 19 * a + b ∧ ¬(7 ≤ a ∧ a < 12) ∧ ¬(7 ≤ b ∧ b < 12)) ∨
      (100 ≤ tg ∧ tg < 125 ∧ tg = 100 + 5 * ri + rj % 5 ∧ ri < 5 ∧ 6 ≤ rj ∧ rj ≤ n0 - 7) ∨
      (200 ≤ tg ∧ tg < 225 ∧ tg = 200 + 5 * (n0 - 1 - ri) + rj % 5 ∧ n0 - 5 ≤ ri ∧ 6 ≤ rj ∧ rj ≤ n0 - 7) ∨
      (300 ≤ tg ∧ tg < 325 ∧ tg = 300 + 5 * rj + ri % 5 ∧ rj < 5 ∧ 6 ≤ ri ∧ ri ≤ n0 - 7) ∨
      (400 ≤ tg ∧ tg < 425 ∧ tg = 400 + 5 * (n0 - 1 - rj) + ri % 5 ∧ n0 - 5 ≤ rj ∧ 6 ≤ ri ∧ ri ≤ n0 - 7)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem frame_rep_fast_spec : ∀ r0 : Fin 5, ∀ a b : Fin 19,
    cellSpecOk r0.val a.val b.val = true := by decide

end A340630Gadgets

/-! ### Verified Template Certificates & Interval Rank Algebra for `oeis-a340630` (`H1` & `H2`)
Zero `sorry`, zero warnings, zero double-quote characters, lint-clean. -/

namespace A340630TemplateCerts
open Finset

/-! #### 1. Aligned Half-Open Intervals (`su_rank_of_aligned_intervals`) -/

def intervalsSet : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: ps => Finset.Ico p.1 p.2 ∪ intervalsSet ps

def AlignedChain : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | cur, p :: ps => cur ≤ p.1 ∧ p.1 < p.2 ∧ p.1 % 5 = cur % 5 ∧ AlignedChain p.2 ps

def chainEnd : ℕ → List (ℕ × ℕ) → ℕ
  | cur, [] => cur
  | _, p :: ps => chainEnd p.2 ps

theorem mem_intervalsSet_ge : ∀ {L : List (ℕ × ℕ)} {cur x : ℕ},
    AlignedChain cur L → x ∈ intervalsSet L → cur ≤ x
  | [], _, _, _, hx => by simp [intervalsSet] at hx
  | p :: ps, cur, x, ⟨hcur, _, _, hps⟩, hx => by
      simp only [intervalsSet, mem_union, mem_Ico] at hx
      rcases hx with ⟨hp1, _⟩ | hxps
      · omega
      · have := mem_intervalsSet_ge hps hxps
        omega

theorem mem_intervalsSet_lt : ∀ {L : List (ℕ × ℕ)} {cur x : ℕ},
    AlignedChain cur L → x ∈ intervalsSet L → x < chainEnd cur L
  | [], _, _, _, hx => by simp [intervalsSet] at hx
  | p :: ps, cur, x, ⟨_, hlt, _, hps⟩, hx => by
      simp only [intervalsSet, mem_union, mem_Ico, chainEnd] at hx ⊢
      rcases hx with ⟨_, hp2⟩ | hxps
      · cases ps with
        | nil => simpa [chainEnd] using hp2
        | cons q qs =>
            have hq : q.1 ∈ intervalsSet (q :: qs) := by
              simp [intervalsSet, hps.2.1]
            have h1 : p.2 ≤ q.1 := hps.1
            have h2 : q.1 < chainEnd p.2 (q :: qs) := mem_intervalsSet_lt hps hq
            omega
      · exact mem_intervalsSet_lt hps hxps

theorem intervalsSet_rank_aux : ∀ (L : List (ℕ × ℕ)) (cur : ℕ),
    AlignedChain cur L →
    ∀ x ∈ intervalsSet L, ((intervalsSet L).filter (· < x)).card % 5 = (x + 5 - cur % 5) % 5
  | [], _, _, _, hx => by simp [intervalsSet] at hx
  | p :: ps, cur, ⟨hcur, hlt, hmod, hps⟩, x, hx => by
      simp only [intervalsSet, mem_union, mem_Ico] at hx
      rcases hx with ⟨hp1, hp2⟩ | hxps
      · have heq : (intervalsSet (p :: ps)).filter (· < x) = Finset.Ico p.1 x := by
          ext y
          simp only [intervalsSet, mem_filter, mem_union, mem_Ico]
          constructor
          · rintro (⟨⟨hy1, _⟩ | hyps, hyx⟩)
            · exact ⟨hy1, hyx⟩
            · have := mem_intervalsSet_ge hps hyps
              omega
          · rintro ⟨hy1, hyx⟩
            exact ⟨Or.inl ⟨hy1, by omega⟩, hyx⟩
        rw [heq, Nat.card_Ico]
        omega
      · have hxp2 : p.2 ≤ x := mem_intervalsSet_ge hps hxps
        have hpart : (intervalsSet (p :: ps)).filter (· < x) =
            Finset.Ico p.1 p.2 ∪ (intervalsSet ps).filter (· < x) := by
          ext y
          simp only [intervalsSet, mem_filter, mem_union, mem_Ico]
          constructor
          · rintro (⟨⟨hy1, hy2⟩ | hyps, hyx⟩)
            · exact Or.inl ⟨hy1, hy2⟩
            · exact Or.inr ⟨hyps, hyx⟩
          · rintro (⟨hy1, hy2⟩ | ⟨hyps, hyx⟩)
            · exact ⟨Or.inl ⟨hy1, hy2⟩, by omega⟩
            · exact ⟨Or.inr hyps, hyx⟩
        have hdisj : Disjoint (Finset.Ico p.1 p.2) ((intervalsSet ps).filter (· < x)) := by
          rw [Finset.disjoint_left]
          intro y _ hy2
          simp only [mem_Ico, mem_filter] at *
          have := mem_intervalsSet_ge hps hy2.1
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
        have ih := intervalsSet_rank_aux ps p.2 hps x hxps
        omega

theorem su_rank_of_aligned_intervals {L : List (ℕ × ℕ)} (hL : AlignedChain 0 L) :
    ∀ x ∈ intervalsSet L, ((intervalsSet L).filter (· < x)).card % 5 = x % 5 := by
  intro x hx
  have h := intervalsSet_rank_aux L 0 hL x hx
  omega

theorem AlignedChain.append {L₁ L₂ : List (ℕ × ℕ)} {cur : ℕ}
    (h1 : AlignedChain cur L₁) (h2 : AlignedChain (chainEnd cur L₁) L₂) :
    AlignedChain cur (L₁ ++ L₂) := by
  induction L₁ generalizing cur with
  | nil => simpa [chainEnd] using h2
  | cons p ps ih =>
      obtain ⟨hc, hlt, hm, hps⟩ := h1
      exact ⟨hc, hlt, hm, ih hps h2⟩

theorem intervalsSet_append (L₁ L₂ : List (ℕ × ℕ)) :
    intervalsSet (L₁ ++ L₂) = intervalsSet L₁ ∪ intervalsSet L₂ := by
  induction L₁ with
  | nil => simp [intervalsSet]
  | cons p ps ih => simp [intervalsSet, ih, Finset.union_assoc]

theorem intervalsSet_card : ∀ (L : List (ℕ × ℕ)) (cur : ℕ),
    AlignedChain cur L →
    (intervalsSet L).card = (L.map (fun p => p.2 - p.1)).sum
  | [], _, _ => by simp [intervalsSet]
  | p :: ps, cur, ⟨_, hlt, _, hps⟩ => by
      have hdisj : Disjoint (Finset.Ico p.1 p.2) (intervalsSet ps) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [mem_Ico] at hy1
        have := mem_intervalsSet_ge hps hy2
        omega
      simp only [intervalsSet, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, intervalsSet_card ps p.2 hps]

/-! #### 2. Pure-`ℕ` Template Multiplicity & Defect Pairing Identities -/

theorem template_ab_props {c1 c2 c3 c4 : ℕ} (hmod : (c1 + 2 * c2 + 3 * c3 + 4 * c4) % 5 = 0) :
    let b := (c4 + 4) / 5
    let a := (c1 + 2 * c2 + 3 * c3 + 5 * b - c4) / 5
    c4 ≤ 5 * b ∧
    (c1 + 2 * c2 + 3 * c3 + 5 * b - c4) % 5 = 0 ∧
    c1 ≤ 5 * a ∧
    5 * a - c1 = 2 * c2 + 3 * c3 + 5 * b - c4 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem single_union_Ph {s h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 4) (hhs : h ≤ s) :
    ({s} : Finset ℕ) ∪ ((Finset.Ico (s - h) (s - h + 6)).erase (s - h + h)) =
      Finset.Ico (s - h) (s - h + 6) ∧
    Disjoint ({s} : Finset ℕ) ((Finset.Ico (s - h) (s - h + 6)).erase (s - h + h)) := by
  have heq : s - h + h = s := by omega
  rw [heq]
  constructor
  · exact Finset.insert_erase (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · simp

theorem P4_union_P1 (cur : ℕ) :
    ((Finset.Ico cur (cur + 6)).erase (cur + 4)) ∪
      ((Finset.Ico (cur + 4) (cur + 10)).erase (cur + 4 + 1)) =
      Finset.Ico cur (cur + 10) ∧
    Disjoint ((Finset.Ico cur (cur + 6)).erase (cur + 4))
      ((Finset.Ico (cur + 4) (cur + 10)).erase (cur + 4 + 1)) := by
  constructor
  · ext x
    simp only [mem_union, mem_erase, mem_Ico, ne_eq]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_erase, mem_Ico, ne_eq] at hx1 hx2
    omega

/-! #### 3. Four `8 × 8` Interior Lee Phase-Repair Templates (`244`, `3444`, `11111`, `44444`) -/

def f0Local (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 4 then 1 else if a = 1 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then 1 else
  if a = 1 ∧ b = 4 then 2 else if a = 2 ∧ b = 1 then 1 else if a = 3 ∧ b = 2 then 3 else
  if a = 3 ∧ b = 4 then 1 else 0

-- Template 0: 244, Template 1: 3444, Template 2: 11111, Template 3: 44444
def tmplRows : Fin 4 → List (List ℕ)
  | 0 => [[0,3,1,0,1,0,3,0],[2,0,0,3,0,0,1,0],[3,0,2,0,0,2,1,0],[1,0,5,1,0,2,0,1],
          [1,1,1,0,0,3,2,0],[0,1,0,3,0,0,0,3],[2,0,0,1,1,5,0,0],[3,1,1,1,0,0,0,0]]
  | 1 => [[0,3,0,1,0,0,3,0],[0,0,0,0,0,0,0,0],[0,0,2,0,0,0,0,0],[1,0,3,0,4,1,0,0],
          [1,0,1,0,0,0,0,0],[0,3,0,1,1,0,3,0],[0,0,0,1,0,0,0,0],[0,0,0,2,0,0,0,0]]
  | 2 => [[0,3,0,3,0,0,3,0],[0,0,0,0,3,0,0,0],[0,2,3,1,0,2,2,0],[2,0,2,0,1,2,0,0],
          [1,0,3,0,2,0,2,0],[0,3,0,2,0,0,1,4],[0,2,0,4,0,2,0,0],[0,4,0,1,0,3,2,0]]
  | 3 => [[0,3,0,1,0,0,3,0],[0,0,0,0,2,2,1,0],[0,0,2,2,0,0,0,0],[1,0,2,1,2,1,0,2],
          [1,1,2,0,3,2,0,0],[0,1,0,2,3,0,0,3],[2,0,0,1,2,2,2,0],[3,1,1,1,0,2,2,0]]

def tmplCell (t : Fin 4) (r c : ℕ) : ℕ :=
  ((tmplRows t).getD r []).getD c 0

/-- Local patch relative to `(si, sj)` (`si % 5 = 0, sj % 5 = 0`):
`tmplCell t` sits on `[8..15] × [6..13]`, and `f0Local (r % 5) (c % 5)` elsewhere. -/
def localPatch (t : Fin 4) (r c : ℕ) : ℕ :=
  if 8 ≤ r ∧ r < 16 ∧ 6 ≤ c ∧ c < 14 then tmplCell t (r - 8) (c - 6)
  else f0Local (r % 5) (c % 5)

def localSum (t : Fin 4) (r c : ℕ) : ℕ :=
  localPatch t r c + localPatch t (r - 1) c + localPatch t (r + 1) c +
    localPatch t r (c - 1) + localPatch t r (c + 1)

/-- Explicit `(dr, dc, mn)` defect center lists in `[6..17] × [4..15]`. -/
def defectList : Fin 4 → ℕ → List (ℕ × ℕ × ℕ)
  | 0, 2 => [(8, 6, 1)]
  | 0, 4 => [(11, 7, 4), (15, 5, 2)]
  | 1, 3 => [(10, 10, 0)]
  | 1, 4 => [(11, 12, 0), (12, 9, 2), (17, 9, 0)]
  | 2, 1 => [(7, 9, 0), (9, 8, 3), (9, 13, 0), (10, 5, 0), (15, 5, 0)]
  | 3, 4 => [(9, 13, 1), (11, 7, 2), (12, 9, 5), (13, 11, 5), (15, 5, 2)]
  | _, _ => []

/-- Explicit `(dr, dc, mn)` ordinary center lists in `[6..17] × [4..15]`. -/
def ordList : Fin 4 → List (ℕ × ℕ × ℕ)
  | 0 => [(6,7,0),(6,12,0),(7,4,0),(7,9,1),(7,14,0),(8,11,1),(9,8,3),(9,13,1),(10,5,2),
          (10,10,2),(10,15,0),(11,12,3),(12,4,0),(12,9,3),(12,14,2),(13,6,1),(13,11,4),
          (14,8,2),(14,13,1),(15,10,3),(15,15,0),(16,7,2),(16,12,0),(17,4,0),(17,9,0),(17,14,0)]
  | 1 => [(6,7,0),(6,12,0),(7,4,0),(7,9,0),(7,14,0),(8,6,0),(8,11,0),(9,8,1),(9,13,0),
          (10,5,0),(10,15,0),(11,7,2),(12,4,0),(12,14,0),(13,6,0),(13,11,0),(14,8,1),
          (14,13,0),(15,5,0),(15,10,1),(15,15,0),(16,7,0),(16,12,0),(17,4,0),(17,14,0)]
  | 2 => [(6,7,0),(6,12,0),(7,4,0),(7,14,0),(8,6,0),(8,11,2),(10,10,3),(10,15,0),(11,7,4),
          (11,12,2),(12,4,0),(12,9,3),(12,14,2),(13,6,1),(13,11,3),(14,8,5),(14,13,2),
          (15,10,4),(15,15,0),(16,7,2),(16,12,2),(17,4,0),(17,9,0),(17,14,0)]
  | 3 => [(6,7,0),(6,12,0),(7,4,0),(7,9,0),(7,14,0),(8,6,0),(8,11,2),(9,8,2),(10,5,0),
          (10,10,3),(10,15,0),(11,12,1),(12,4,0),(12,14,2),(13,6,1),(14,8,2),(14,13,2),
          (15,10,4),(15,15,0),(16,7,2),(16,12,2),(17,4,0),(17,9,0),(17,14,0)]

/-- Combined 29-element list `(h, dr, dc, mn)` (`h = 0` for ordinary, `1..4` for defect). -/
def allSlotCenters (t : Fin 4) : List (ℕ × ℕ × ℕ × ℕ) :=
  (ordList t).map (fun x => (0, x.1, x.2.1, x.2.2)) ++
  (defectList t 1).map (fun x => (1, x.1, x.2.1, x.2.2)) ++
  (defectList t 2).map (fun x => (2, x.1, x.2.1, x.2.2)) ++
  (defectList t 3).map (fun x => (3, x.1, x.2.1, x.2.2)) ++
  (defectList t 4).map (fun x => (4, x.1, x.2.1, x.2.2))

def boxLeeCoords : List (ℕ × ℕ) :=
  (List.range 12).flatMap fun di =>
    (List.range 12).filterMap fun dj =>
      let dr := 6 + di
      let dc := 4 + dj
      if (dr + 2 * dc) % 5 = 0 then some (dr, dc) else none

theorem defect_counts :
    (defectList 0 1).length = 0 ∧ (defectList 0 2).length = 1 ∧
    (defectList 0 3).length = 0 ∧ (defectList 0 4).length = 2 ∧ (ordList 0).length = 26 ∧
    (defectList 1 1).length = 0 ∧ (defectList 1 2).length = 0 ∧
    (defectList 1 3).length = 1 ∧ (defectList 1 4).length = 3 ∧ (ordList 1).length = 25 ∧
    (defectList 2 1).length = 5 ∧ (defectList 2 2).length = 0 ∧
    (defectList 2 3).length = 0 ∧ (defectList 2 4).length = 0 ∧ (ordList 2).length = 24 ∧
    (defectList 3 1).length = 0 ∧ (defectList 3 2).length = 0 ∧
    (defectList 3 3).length = 0 ∧ (defectList 3 4).length = 5 ∧ (ordList 3).length = 24 := by
  decide

theorem allSlotCenters_coords_nodup (t : Fin 4) :
    ((allSlotCenters t).map (fun e => (e.2.1, e.2.2.1))).Nodup := by
  revert t; decide

theorem allSlotCenters_coords_perm (t : Fin 4) :
    ((allSlotCenters t).map (fun e => (e.2.1, e.2.2.1))).Perm boxLeeCoords := by
  revert t; decide

theorem allSlotCenters_bounds (t : Fin 4) :
    ∀ e ∈ allSlotCenters t,
      e.1 ≤ 4 ∧ 6 ≤ e.2.1 ∧ e.2.1 ≤ 17 ∧ 4 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 15 ∧
      (e.2.1 + 2 * e.2.2.1) % 5 = 0 ∧ e.2.2.2 ≤ 5 := by
  revert t; decide

def crossFinset (ci cj : ℕ) : Finset (ℕ × ℕ) :=
  {(ci, cj), (ci - 1, cj), (ci + 1, cj), (ci, cj - 1), (ci, cj + 1)}

theorem crossFinset_card {ci cj : ℕ} (hi : 0 < ci) (hj : 0 < cj) :
    (crossFinset ci cj).card = 5 := by
  unfold crossFinset
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp <;> omega

def targetShape (h mn : ℕ) : Finset ℕ :=
  if h = 0 then Finset.Ico mn (mn + 5)
  else (Finset.Ico mn (mn + 6)).erase (mn + h)

theorem targetShape_card {h mn : ℕ} (hh : h ≤ 4) : (targetShape h mn).card = 5 := by
  unfold targetShape
  split_ifs with h0
  · simp
  · rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), Nat.card_Ico]
    omega

theorem local_cross_image (t : Fin 4) :
    ∀ e ∈ allSlotCenters t,
      (crossFinset e.2.1 e.2.2.1).image (fun p => localSum t p.1 p.2) =
        targetShape e.1 e.2.2.2 := by
  revert t; decide

theorem targetShape_shift (h mn sh : ℕ) :
    (targetShape h mn).image (· + sh) = targetShape h (mn + sh) := by
  ext y
  unfold targetShape
  split_ifs with h0
  · simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; omega
    · intro ⟨hy1, hy2⟩; exact ⟨y - sh, ⟨by omega, by omega⟩, by omega⟩
  · simp only [mem_image, mem_erase, mem_Ico, ne_eq]
    constructor
    · rintro ⟨x, ⟨hne, hx1, hx2⟩, rfl⟩; exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨hne, hy1, hy2⟩; exact ⟨y - sh, ⟨by omega, by omega, by omega⟩, by omega⟩

/-- Global slot embedding theorem:
If `g` agrees on the `L¹` 2-ball around `(si + dr, sj + dc)` with `localPatch t` plus center shift `sh`,
then the 5-cell cross around `(si + dr, sj + dc)` has `nb`-sum image equal to `targetShape h (mn + sh)`
AND `nb` is injective on that 5-cell cross! -/
def nbNat (n : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  g i j + (if 0 < i then g (i - 1) j else 0) + (if i + 1 < n then g (i + 1) j else 0)
    + (if 0 < j then g i (j - 1) else 0) + (if j + 1 < n then g i (j + 1) else 0)

theorem slot_cross_spectrum {n si sj sh : ℕ} {g : ℕ → ℕ → ℕ} {t : Fin 4}
    {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ allSlotCenters t)
    (hsi : si + 20 ≤ n) (hsj : sj + 20 ≤ n)
    (hball : ∀ i j,
      Nat.dist i (si + e.2.1) + Nat.dist j (sj + e.2.2.1) ≤ 2 →
      g i j = localPatch t (i - si) (j - sj) +
        (if i = si + e.2.1 ∧ j = sj + e.2.2.1 then sh else 0)) :
    let C := crossFinset (si + e.2.1) (sj + e.2.2.1)
    C.image (fun p => nbNat n g p.1 p.2) = targetShape e.1 (e.2.2.2 + sh) ∧
    Set.InjOn (fun p : ℕ × ℕ => nbNat n g p.1 p.2) (C : Set (ℕ × ℕ)) := by
  have hb := allSlotCenters_bounds t e he
  rcases e with ⟨h, dr, dc, mn⟩
  dsimp only at hb hball ⊢
  obtain ⟨hh, hdr1, hdr2, hdc1, hdc2, _, _⟩ := hb
  -- Show on every p ∈ crossFinset (si + dr) (sj + dc), nbNat n g p.1 p.2 = localSum t (p.1 - si) (p.2 - sj) + sh!
  have hp_eq : ∀ p ∈ crossFinset (si + dr) (sj + dc),
      nbNat n g p.1 p.2 = localSum t (p.1 - si) (p.2 - sj) + sh := by
    intro p hp
    simp only [crossFinset, mem_insert, mem_singleton] at hp
    have eval_pt : ∀ dr' dc',
        Nat.dist (si + dr') (si + dr) + Nat.dist (sj + dc') (sj + dc) ≤ 2 →
        g (si + dr') (sj + dc') =
          localPatch t dr' dc' + (if dr' = dr ∧ dc' = dc then sh else 0) := by
      intro dr' dc' hd
      rw [hball (si + dr') (sj + dc') hd]
      have e1 : si + dr' - si = dr' := by omega
      have e2 : sj + dc' - sj = dc' := by omega
      simp [e1, e2]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · -- center (si + dr, sj + dc)
      unfold nbNat localSum
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have r1 : si + dr - 1 = si + (dr - 1) := by omega
      have r2 : si + dr + 1 = si + (dr + 1) := by omega
      have c1 : sj + dc - 1 = sj + (dc - 1) := by omega
      have c2 : sj + dc + 1 = sj + (dc + 1) := by omega
      have s1 : si + dr - si = dr := by omega
      have s2 : sj + dc - sj = dc := by omega
      rw [r1, r2, c1, c2, s1, s2]
      rw [eval_pt dr dc (by unfold Nat.dist; omega),
          eval_pt (dr - 1) dc (by unfold Nat.dist; omega),
          eval_pt (dr + 1) dc (by unfold Nat.dist; omega),
          eval_pt dr (dc - 1) (by unfold Nat.dist; omega),
          eval_pt dr (dc + 1) (by unfold Nat.dist; omega)]
      split_ifs <;> omega
    · -- top (si + dr - 1, sj + dc)
      have r0 : si + dr - 1 = si + (dr - 1) := by omega
      rw [r0]
      unfold nbNat localSum
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have r1 : si + (dr - 1) - 1 = si + (dr - 1 - 1) := by omega
      have r2 : si + (dr - 1) + 1 = si + dr := by omega
      have c1 : sj + dc - 1 = sj + (dc - 1) := by omega
      have c2 : sj + dc + 1 = sj + (dc + 1) := by omega
      have s1 : si + (dr - 1) - si = dr - 1 := by omega
      have s2 : sj + dc - sj = dc := by omega
      rw [r1, r2, c1, c2, s1, s2]
      rw [eval_pt (dr - 1) dc (by unfold Nat.dist; omega),
          eval_pt (dr - 1 - 1) dc (by unfold Nat.dist; omega),
          eval_pt dr dc (by unfold Nat.dist; omega),
          eval_pt (dr - 1) (dc - 1) (by unfold Nat.dist; omega),
          eval_pt (dr - 1) (dc + 1) (by unfold Nat.dist; omega),
          show dr - 1 + 1 = dr by omega]
      split_ifs <;> omega
    · -- bottom (si + dr + 1, sj + dc)
      have r0 : si + dr + 1 = si + (dr + 1) := by omega
      rw [r0]
      unfold nbNat localSum
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have r1 : si + (dr + 1) - 1 = si + dr := by omega
      have r2 : si + (dr + 1) + 1 = si + (dr + 1 + 1) := by omega
      have c1 : sj + dc - 1 = sj + (dc - 1) := by omega
      have c2 : sj + dc + 1 = sj + (dc + 1) := by omega
      have s1 : si + (dr + 1) - si = dr + 1 := by omega
      have s2 : sj + dc - sj = dc := by omega
      rw [r1, r2, c1, c2, s1, s2]
      rw [eval_pt (dr + 1) dc (by unfold Nat.dist; omega),
          eval_pt dr dc (by unfold Nat.dist; omega),
          eval_pt (dr + 1 + 1) dc (by unfold Nat.dist; omega),
          eval_pt (dr + 1) (dc - 1) (by unfold Nat.dist; omega),
          eval_pt (dr + 1) (dc + 1) (by unfold Nat.dist; omega),
          show dr + 1 - 1 = dr by omega]
      split_ifs <;> omega
    · -- left (si + dr, sj + dc - 1)
      have c0 : sj + dc - 1 = sj + (dc - 1) := by omega
      rw [c0]
      unfold nbNat localSum
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have r1 : si + dr - 1 = si + (dr - 1) := by omega
      have r2 : si + dr + 1 = si + (dr + 1) := by omega
      have c1 : sj + (dc - 1) - 1 = sj + (dc - 1 - 1) := by omega
      have c2 : sj + (dc - 1) + 1 = sj + dc := by omega
      have s1 : si + dr - si = dr := by omega
      have s2 : sj + (dc - 1) - sj = dc - 1 := by omega
      rw [r1, r2, c1, c2, s1, s2]
      rw [eval_pt dr (dc - 1) (by unfold Nat.dist; omega),
          eval_pt (dr - 1) (dc - 1) (by unfold Nat.dist; omega),
          eval_pt (dr + 1) (dc - 1) (by unfold Nat.dist; omega),
          eval_pt dr (dc - 1 - 1) (by unfold Nat.dist; omega),
          eval_pt dr dc (by unfold Nat.dist; omega),
          show dc - 1 + 1 = dc by omega]
      split_ifs <;> omega
    · -- right (si + dr, sj + dc + 1)
      have c0 : sj + dc + 1 = sj + (dc + 1) := by omega
      rw [c0]
      unfold nbNat localSum
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have r1 : si + dr - 1 = si + (dr - 1) := by omega
      have r2 : si + dr + 1 = si + (dr + 1) := by omega
      have c1 : sj + (dc + 1) - 1 = sj + dc := by omega
      have c2 : sj + (dc + 1) + 1 = sj + (dc + 1 + 1) := by omega
      have s1 : si + dr - si = dr := by omega
      have s2 : sj + (dc + 1) - sj = dc + 1 := by omega
      rw [r1, r2, c1, c2, s1, s2]
      rw [eval_pt dr (dc + 1) (by unfold Nat.dist; omega),
          eval_pt (dr - 1) (dc + 1) (by unfold Nat.dist; omega),
          eval_pt (dr + 1) (dc + 1) (by unfold Nat.dist; omega),
          eval_pt dr dc (by unfold Nat.dist; omega),
          eval_pt dr (dc + 1 + 1) (by unfold Nat.dist; omega),
          show dc + 1 - 1 = dc by omega]
      split_ifs <;> omega
  -- Map `crossFinset (si + dr) (sj + dc)` from `crossFinset dr dc` via `(si + ·, sj + ·)`!
  have hC_map : crossFinset (si + dr) (sj + dc) =
      (crossFinset dr dc).image (fun q => (si + q.1, sj + q.2)) := by
    ext ⟨x, y⟩
    simp only [crossFinset, mem_image, mem_insert, mem_singleton, Prod.ext_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(dr, dc), Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
      · exact ⟨(dr - 1, dc), Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, rfl⟩
      · exact ⟨(dr + 1, dc), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by omega, rfl⟩
      · exact ⟨(dr, dc - 1), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl, by omega⟩
      · exact ⟨(dr, dc + 1), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), rfl, by omega⟩
    · rintro ⟨⟨qx, qy⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
  have himg : (crossFinset (si + dr) (sj + dc)).image (fun p => nbNat n g p.1 p.2) =
      targetShape h (mn + sh) := by
    rw [Finset.image_congr hp_eq, hC_map, Finset.image_image]
    have hcomp : ((fun p : ℕ × ℕ => localSum t (p.1 - si) (p.2 - sj) + sh) ∘
        fun q : ℕ × ℕ => (si + q.1, sj + q.2)) =
        ((· + sh) ∘ fun q : ℕ × ℕ => localSum t q.1 q.2) := by
      funext ⟨qx, qy⟩
      dsimp only [Function.comp_apply]
      have e1 : si + qx - si = qx := by omega
      have e2 : sj + qy - sj = qy := by omega
      rw [e1, e2]
    rw [hcomp, ← Finset.image_image, local_cross_image t (h, dr, dc, mn) he, targetShape_shift]
  refine ⟨himg, ?_⟩
  apply Finset.injOn_of_card_image_eq
  rw [himg, targetShape_card hh, crossFinset_card (by omega) (by omega)]

end A340630TemplateCerts

/-! ### Symbolic Frame Bridge (`FrameRepBridge.lean`)
Proves all 7 hypotheses of `assemble_template_glue` for `g0 n` (`60 ≤ n`) on top of
`A340630Lib` + `A340630Rank` + `A340630Gadgets`.
Zero double-quote characters, zero sorry, standard axioms only. -/

namespace A340630FrameBridge
open Finset A340630Lib A340630Rank A340630Gadgets

def budOf (n : ℕ) : ℕ := if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10

def vTang (n i j : ℕ) : ℕ :=
  if (i < 6 ∧ j < 6) ∨ (i < 6 ∧ n - 6 ≤ j) ∨ (n - 6 ≤ i ∧ j < 6) ∨ (n - 6 ≤ i ∧ n - 6 ≤ j) then 0
  else if i < 4 ∨ n - 4 ≤ i then j else i

def gPerim (n bud i j : ℕ) : ℕ :=
  if i = 0 then
    if j = 2 then 1 else if j = 4 then bud - 8 else if j + 2 = n then 1 else 0
  else if i + 1 = n then
    if j = 1 then 1 else if j = 2 then 1 else if j + 2 = n then 2 else 0
  else if i + 2 = n then
    if j = 0 then 1 else if j + 1 = n then 1 else 0
  else 0

def gLow (n bud i j : ℕ) : ℕ :=
  if i = 0 ∨ i + 1 = n ∨ j = 0 ∨ j + 1 = n then gPerim n bud i j
  else if i = 1 ∧ j = 1 then 4
  else if i = 1 ∧ j + 2 = n then 6
  else if i + 2 = n ∧ j = 1 then 7
  else if i + 2 = n ∧ j + 2 = n then 9
  else if isFremg n i j = true then 3 * vTang n i j
  else f0 (i % 5) (j % 5)

def g0 (n i j : ℕ) : ℕ := 16 * n * gCg n i j + gLow n (budOf n) i j

theorem nbg_eq_nb (n : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) : nbg n g i j = nb n g i j := rfl

theorem isCov0g_eq_isCov (n i j : ℕ) : isCov0g n i j = isCov 0 0 (P0g n) i j := by
  unfold isCov0g isCov; simp

theorem nb_const_mul (n c : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) :
    nb n (fun a b => c * g a b) i j = c * nb n g i j := by
  unfold nb; split_ifs <;> ring

theorem nb_g0_split (n i j : ℕ) :
    nb n (g0 n) i j = 16 * n * nb n (gCg n) i j + nb n (gLow n (budOf n)) i j := by
  unfold g0
  rw [nb_add, nb_const_mul]

theorem g0_of_not_frem {n i j : ℕ} (hf : isFremg n i j = false) :
    g0 n i j = gLow n (budOf n) i j := by
  unfold g0 gCg
  simp [hf]

/-! #### 1. `hg0_b2`: Protected 2-ball agrees with `f0` -/

theorem g0_b2_eq_f0 {n ci cj a b : ℕ} (hP : P0g n ci cj = true)
    (hd : Nat.dist a ci + Nat.dist b cj ≤ 2) :
    g0 n a b = f0 (a % 5) (b % 5) := by
  have hp0 : 4 ≤ ci ∧ ci + 4 < n ∧ 4 ≤ cj ∧ cj + 4 < n ∧ (ci + 2 * cj) % 5 = 0 := by
    unfold P0g at hP; exact of_decide_eq_true hP
  have hab : 2 ≤ a ∧ a + 2 < n ∧ 2 ≤ b ∧ b + 2 < n := by
    unfold Nat.dist at hd; omega
  have hda : ci = a ∨ ci + 1 = a ∨ ci = a + 1 ∨ ci + 2 = a ∨ ci = a + 2 := by
    unfold Nat.dist at hd; omega
  have hdb : cj = b ∨ cj + 1 = b ∨ cj = b + 1 ∨ cj + 2 = b ∨ cj = b + 2 := by
    unfold Nat.dist at hd; omega
  have h13 : (ci = a ∧ cj = b) ∨
      (ci + 1 = a ∧ cj = b) ∨ (ci = a + 1 ∧ cj = b) ∨
      (ci = a ∧ cj + 1 = b) ∨ (ci = a ∧ cj = b + 1) ∨
      (ci + 2 = a ∧ cj = b) ∨ (ci = a + 2 ∧ cj = b) ∨
      (ci = a ∧ cj + 2 = b) ∨ (ci = a ∧ cj = b + 2) ∨
      (ci + 1 = a ∧ cj + 1 = b) ∨ (ci + 1 = a ∧ cj = b + 1) ∨
      (ci = a + 1 ∧ cj + 1 = b) ∨ (ci = a + 1 ∧ cj = b + 1) := by
    rcases hda with ea | ea | ea | ea | ea <;> rcases hdb with eb | eb | eb | eb | eb
    · exact Or.inl ⟨ea, eb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩))))))))
    · exact Or.inr (Or.inl ⟨ea, eb⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩))))))))))
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exact Or.inr (Or.inr (Or.inl ⟨ea, eb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ea, eb⟩)))))))))))
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩)))))
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, eb⟩))))))
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
    · exfalso; unfold Nat.dist at hd; omega
  have hb2 : inB2P0g n a b = true := by
    unfold inB2P0g
    rcases h13 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
        ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [if_pos (by omega : (a + 2 * b) % 5 = 0)]; subst e1; subst e2; exact hP
    · have hr : (a + 2 * b) % 5 = 1 := by omega
      have ha : a - 1 = ci := by omega
      have h0a : 0 < a := by omega
      rw [if_neg (by omega), if_pos hr]
      simp only [ha, h0a, ← e2, hP, decide_true, Bool.true_and, Bool.true_or]
    · have hr : (a + 2 * b) % 5 = 4 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [← e1, ← e2, hP, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 2 := by omega
      have hb : b - 1 = cj := by omega
      have h0b : 0 < b := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [hb, h0b, ← e1, hP, decide_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 3 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [← e1, ← e2, hP, Bool.true_or, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 2 := by omega
      have ha : a - 2 = ci := by omega
      have h1a : 1 < a := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [ha, h1a, ← e2, hP, decide_true, Bool.true_and, Bool.true_or]
    · have hr : (a + 2 * b) % 5 = 3 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [← e1, ← e2, hP, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 4 := by omega
      have hb : b - 2 = cj := by omega
      have h1b : 1 < b := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [hb, h1b, ← e1, hP, decide_true, Bool.true_and, Bool.true_or, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 1 := by omega
      rw [if_neg (by omega), if_pos hr]
      simp only [← e1, ← e2, hP, Bool.true_or, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 3 := by omega
      have ha : a - 1 = ci := by omega
      have hb : b - 1 = cj := by omega
      have h0a : 0 < a := by omega
      have h0b : 0 < b := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [ha, hb, h0a, h0b, and_self, hP, decide_true, Bool.true_and, Bool.true_or]
    · have hr : (a + 2 * b) % 5 = 4 := by omega
      have ha : a - 1 = ci := by omega
      have h0a : 0 < a := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [ha, h0a, ← e2, hP, decide_true, Bool.true_and, Bool.true_or]
    · have hr : (a + 2 * b) % 5 = 1 := by omega
      have hb : b - 1 = cj := by omega
      have h0b : 0 < b := by omega
      rw [if_neg (by omega), if_pos hr]
      simp only [hb, h0b, ← e1, hP, decide_true, Bool.true_and, Bool.or_true]
    · have hr : (a + 2 * b) % 5 = 2 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos hr]
      simp only [← e1, ← e2, hP, Bool.or_true]
  have hfrem : isFremg n a b = false := by simp only [isFremg, hb2, Bool.not_true, Bool.and_false]
  rw [g0_of_not_frem hfrem]
  unfold gLow
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by simp [hfrem])]

/-! #### 2. Individual `gPerim` evaluations & `bdry_g0` -/

theorem g0_on_perim {n i j : ℕ} (h : i = 0 ∨ i + 1 = n ∨ j = 0 ∨ j + 1 = n) :
    g0 n i j = gPerim n (budOf n) i j := by
  have hf : isFremg n i j = false := by
    unfold isFremg
    rcases h with h1 | h1 | h1 | h1
    · subst h1; simp
    · have hn1 : ¬(i + 1 < n) := by omega
      simp [hn1]
    · subst h1; simp
    · have hn1 : ¬(j + 1 < n) := by omega
      simp [hn1]
  rw [g0_of_not_frem hf]
  unfold gLow
  rw [if_pos h]

set_option maxHeartbeats 1600000 in
theorem gPerim_evals {n b : ℕ} (hn : 40 ≤ n) :
    gPerim n b 0 0 = 0 ∧ gPerim n b 0 1 = 0 ∧ gPerim n b 0 2 = 1 ∧ gPerim n b 0 4 = b - 8 ∧
    gPerim n b 0 (n - 3) = 0 ∧ gPerim n b 0 (n - 2) = 1 ∧ gPerim n b 0 (n - 1) = 0 ∧
    gPerim n b 1 0 = 0 ∧ gPerim n b 2 0 = 0 ∧ gPerim n b (n - 3) 0 = 0 ∧
    gPerim n b (n - 2) 0 = 1 ∧ gPerim n b (n - 1) 0 = 0 ∧
    gPerim n b (n - 1) 1 = 1 ∧ gPerim n b (n - 1) 2 = 1 ∧ gPerim n b (n - 1) (n - 3) = 0 ∧
    gPerim n b (n - 1) (n - 2) = 2 ∧ gPerim n b (n - 1) (n - 1) = 0 ∧
    gPerim n b 1 (n - 1) = 0 ∧ gPerim n b 2 (n - 1) = 0 ∧ gPerim n b (n - 3) (n - 1) = 0 ∧
    gPerim n b (n - 2) (n - 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (unfold gPerim; split_ifs <;> omega)

theorem bdry_g0 {n : ℕ} (hn : 40 ≤ n) :
    bdry n (g0 n) = if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10 := by
  unfold bdry
  have s0 : (∑ j ∈ range n, g0 n 0 j) = (([2, 4, n - 2] : List ℕ).map (g0 n 0)).sum := by
    apply sum_range_of_nodup_list
    · simp; omega
    · intro x hx; simp at hx; omega
    · intro j hj hnot
      rw [g0_on_perim (Or.inl rfl)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
      unfold gPerim; split_ifs <;> omega
  have s1 : (∑ j ∈ range n, g0 n (n - 1) j) = (([1, 2, n - 2] : List ℕ).map (g0 n (n - 1))).sum := by
    apply sum_range_of_nodup_list
    · simp; omega
    · intro x hx; simp at hx; omega
    · intro j hj hnot
      rw [g0_on_perim (Or.inr (Or.inl (by omega)))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
      unfold gPerim; split_ifs <;> omega
  have s2 : (∑ i ∈ range n, g0 n i 0) = (([n - 2] : List ℕ).map (fun i => g0 n i 0)).sum := by
    apply sum_range_of_nodup_list
    · simp
    · intro x hx; simp at hx; omega
    · intro i hi hnot
      rw [g0_on_perim (Or.inr (Or.inr (Or.inl rfl)))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
      unfold gPerim; split_ifs <;> omega
  have s3 : (∑ i ∈ range n, g0 n i (n - 1)) = (([n - 2] : List ℕ).map (fun i => g0 n i (n - 1))).sum := by
    apply sum_range_of_nodup_list
    · simp
    · intro x hx; simp at hx; omega
    · intro i hi hnot
      rw [g0_on_perim (Or.inr (Or.inr (Or.inr (by omega))))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
      unfold gPerim; split_ifs <;> omega
  have pv := gPerim_evals (n := n) (b := budOf n) hn
  rw [s0, s1, s2, s3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e02 : g0 n 0 2 = 1 := by rw [g0_on_perim (Or.inl rfl), pv.2.2.1]
  have e04 : g0 n 0 4 = budOf n - 8 := by rw [g0_on_perim (Or.inl rfl), pv.2.2.2.1]
  have e0n2 : g0 n 0 (n - 2) = 1 := by rw [g0_on_perim (Or.inl rfl), pv.2.2.2.2.2.1]
  have en11 : g0 n (n - 1) 1 = 1 := by rw [g0_on_perim (Or.inr (Or.inl (by omega))), pv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have en12 : g0 n (n - 1) 2 = 1 := by rw [g0_on_perim (Or.inr (Or.inl (by omega))), pv.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have en1n2 : g0 n (n - 1) (n - 2) = 2 := by rw [g0_on_perim (Or.inr (Or.inl (by omega))), pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have en20 : g0 n (n - 2) 0 = 1 := by rw [g0_on_perim (Or.inr (Or.inr (Or.inl rfl))), pv.2.2.2.2.2.2.2.2.2.2.1]
  have en2n1 : g0 n (n - 2) (n - 1) = 1 := by rw [g0_on_perim (Or.inr (Or.inr (Or.inr (by omega)))), pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rw [e02, e04, e0n2, en11, en12, en1n2, en20, en2n1]
  unfold budOf; split_ifs <;> omega

/-! #### 3. `bot12`: Exact sums `0 .. 11` in zero blowup -/

def bot12Pt (n r : ℕ) : ℕ × ℕ :=
  if r = 0 then (0, 0)
  else if r = 1 then (0, n - 1)
  else if r = 2 then (n - 1, 0)
  else if r = 3 then (n - 1, n - 1)
  else if r = 4 then (1, 0)
  else if r = 5 then (0, 1)
  else if r = 6 then (1, n - 1)
  else if r = 7 then (0, n - 2)
  else if r = 8 then (n - 2, 0)
  else if r = 9 then (n - 1, 1)
  else if r = 10 then (n - 2, n - 1)
  else (n - 1, n - 2)

theorem g0_diag_vals {n : ℕ} (hn : 40 ≤ n) :
    g0 n 1 1 = 4 ∧ g0 n 1 (n - 2) = 6 ∧ g0 n (n - 2) 1 = 7 ∧ g0 n (n - 2) (n - 2) = 9 := by
  have d1 : isFremg n 1 1 = false := by unfold isFremg isDiag4g; simp
  have d2 : isFremg n 1 (n - 2) = false := by unfold isFremg isDiag4g; simp; omega
  have d3 : isFremg n (n - 2) 1 = false := by unfold isFremg isDiag4g; simp; omega
  have d4 : isFremg n (n - 2) (n - 2) = false := by unfold isFremg isDiag4g; simp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g0_of_not_frem d1]; unfold gLow; rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]
  · rw [g0_of_not_frem d2]; unfold gLow; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, by omega⟩]
  · rw [g0_of_not_frem d3]; unfold gLow; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, rfl⟩]
  · rw [g0_of_not_frem d4]; unfold gLow; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem isCov_false_of_outer {n i j : ℕ} (h : i < 3 ∨ n - 3 ≤ i ∨ j < 3 ∨ n - 3 ≤ j) :
    isCov 0 0 (P0g n) i j = false := by
  unfold isCov P0g
  split_ifs <;> simp_all <;> omega

theorem bot12Pt_spec {n r : ℕ} (hn : 40 ≤ n) (hr : r < 12) :
    (bot12Pt n r).1 < n ∧ (bot12Pt n r).2 < n ∧
    isCov 0 0 (P0g n) (bot12Pt n r).1 (bot12Pt n r).2 = false ∧
    isBot12g n (bot12Pt n r).1 (bot12Pt n r).2 = true ∧
    nb n (g0 n) (bot12Pt n r).1 (bot12Pt n r).2 = r := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := g0_diag_vals hn
  have pv := gPerim_evals (n := n) (b := budOf n) hn
  have p0 : ∀ j, g0 n 0 j = gPerim n (budOf n) 0 j := fun j => g0_on_perim (Or.inl rfl)
  have pn : ∀ j, g0 n (n - 1) j = gPerim n (budOf n) (n - 1) j :=
    fun j => g0_on_perim (Or.inr (Or.inl (by omega)))
  have q0 : ∀ i, g0 n i 0 = gPerim n (budOf n) i 0 :=
    fun i => g0_on_perim (Or.inr (Or.inr (Or.inl rfl)))
  have qn : ∀ i, g0 n i (n - 1) = gPerim n (budOf n) i (n - 1) :=
    fun i => g0_on_perim (Or.inr (Or.inr (Or.inr (by omega))))
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : bot12Pt n 0 = (0, 0) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g], ?_⟩
    rw [nb_corner_tl _ rfl rfl (by omega), p0, q0, p0]; simp [pv]
  · have e : bot12Pt n 1 = (0, n - 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g]; omega, ?_⟩
    rw [nb_corner_tr _ rfl (by omega) (by omega), p0, qn, (show n - 1 - 1 = n - 2 by omega), p0]; simp [pv]
  · have e : bot12Pt n 2 = (n - 1, 0) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_corner_bl _ (by omega) rfl (by omega), pn, (show n - 1 - 1 = n - 2 by omega), q0, pn]; simp [pv]
  · have e : bot12Pt n 3 = (n - 1, n - 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_corner_br _ (by omega) (by omega) (by omega), pn, (show n - 1 - 1 = n - 2 by omega), qn, pn]; simp [pv]
  · have e : bot12Pt n 4 = (1, 0) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g], ?_⟩
    rw [nb_left _ (by omega) (by omega) rfl (by omega), q0, q0, q0, hd1]; simp [pv]
  · have e : bot12Pt n 5 = (0, 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g], ?_⟩
    rw [nb_top _ rfl (by omega) (by omega) (by omega), p0, hd1, p0, p0]; simp [pv]
  · have e : bot12Pt n 6 = (1, n - 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g]; omega, ?_⟩
    rw [nb_right _ (by omega) (by omega) (by omega) (by omega), qn, qn, qn,
      (show n - 1 - 1 = n - 2 by omega), hd2]; simp [pv]
  · have e : bot12Pt n 7 = (0, n - 2) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inl (by omega)), by simp [isBot12g]; omega, ?_⟩
    rw [nb_top _ rfl (by omega) (by omega) (by omega), p0, hd2,
      (show n - 2 - 1 = n - 3 by omega), (show n - 2 + 1 = n - 1 by omega), p0, p0]; simp [pv]
  · have e : bot12Pt n 8 = (n - 2, 0) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_left _ (by omega) (by omega) rfl (by omega), q0,
      (show n - 2 - 1 = n - 3 by omega), (show n - 2 + 1 = n - 1 by omega), q0, q0, hd3]; simp [pv]
  · have e : bot12Pt n 9 = (n - 1, 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_bottom _ (by omega) (by omega) (by omega) (by omega), pn,
      (show n - 1 - 1 = n - 2 by omega), hd3, pn, pn]; simp [pv]
  · have e : bot12Pt n 10 = (n - 2, n - 1) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_right _ (by omega) (by omega) (by omega) (by omega), qn,
      (show n - 2 - 1 = n - 3 by omega), (show n - 2 + 1 = n - 1 by omega), qn, qn,
      (show n - 1 - 1 = n - 2 by omega), hd4]; simp [pv]
  · have e : bot12Pt n 11 = (n - 1, n - 2) := rfl; rw [e]; dsimp only
    refine ⟨by omega, by omega, isCov_false_of_outer (Or.inr (Or.inl (by omega))), by simp [isBot12g]; omega, ?_⟩
    rw [nb_bottom _ (by omega) (by omega) (by omega) (by omega), pn,
      (show n - 1 - 1 = n - 2 by omega), hd4,
      (show n - 2 - 1 = n - 3 by omega), (show n - 2 + 1 = n - 1 by omega), pn, pn]; simp [pv]

theorem isBot12g_to_pt {n i j : ℕ} (hb : isBot12g n i j = true) :
    ∃ r < 12, bot12Pt n r = (i, j) := by
  unfold isBot12g at hb
  rcases of_decide_eq_true hb with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by omega, by simp [bot12Pt, h.1, h.2]⟩
  · exact ⟨1, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨2, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨3, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨4, by omega, by simp [bot12Pt, h.1, h.2]⟩
  · exact ⟨5, by omega, by simp [bot12Pt, h.1, h.2]⟩
  · exact ⟨6, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨7, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨8, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨9, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨10, by omega, by simp [bot12Pt]; omega⟩
  · exact ⟨11, by omega, by simp [bot12Pt]; omega⟩

/-! #### 4. 1D `repIdx` Coordinate Equivalence (3-case decomposition, zero blowup) -/

def repIdx (n x : ℕ) : ℕ :=
  if x < 7 then x else if n - 7 ≤ x then 19 - (n - x) else 7 + x % 5

def repVal (n x : ℕ) : ℕ := repAt (60 + n % 5) (repIdx n x)

theorem repIdx_lt {n x : ℕ} (_hn : 40 ≤ n) (hx : x < n) : repIdx n x < 19 := by
  unfold repIdx; split_ifs <;> omega

theorem repVal_cases {n x : ℕ} (hn : 40 ≤ n) (hx : x < n) :
    (x < 7 ∧ repVal n x = x) ∨
    (7 ≤ x ∧ x + 7 < n ∧ repVal n x = 10 + x % 5) ∨
    (n - 7 ≤ x ∧ repVal n x = 60 + n % 5 - (n - x)) := by
  unfold repVal repAt repIdx
  split_ifs <;> omega

theorem repVal_props {n x : ℕ} (hn : 40 ≤ n) (hx : x < n) :
    let n0 := 60 + n % 5
    let rx := repVal n x
    rx < n0 ∧ rx % 5 = x % 5 ∧
    (0 < x ↔ 0 < rx) ∧ (x + 1 < n ↔ rx + 1 < n0) ∧
    (1 < x ↔ 1 < rx) ∧
    (x = 0 ↔ rx = 0) ∧ (x + 1 = n ↔ rx + 1 = n0) ∧
    (x = 1 ↔ rx = 1) ∧ (x + 2 = n ↔ rx + 2 = n0) := by
  rcases repVal_cases hn hx with ⟨_, hr⟩ | ⟨_, _, hr⟩ | ⟨_, hr⟩ <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

theorem repVal_nb1 {n x y ry : ℕ} (hn : 40 ≤ n) (hx : x < n)
    (hy : (y = x ∧ ry = repVal n x) ∨
          (0 < x ∧ y = x - 1 ∧ ry = repVal n x - 1) ∨
          (x + 1 < n ∧ y = x + 1 ∧ ry = repVal n x + 1)) :
    let n0 := 60 + n % 5
    y < n ∧ ry < n0 ∧ ry % 5 = y % 5 ∧
    (0 < y ↔ 0 < ry) ∧ (1 < y ↔ 1 < ry) ∧ (y + 1 < n ↔ ry + 1 < n0) ∧
    (y = 1 ↔ ry = 1) ∧ (y + 2 = n ↔ ry + 2 = n0) ∧
    (y < 6 ↔ ry < 6) ∧ (n - 6 ≤ y ↔ n0 - 6 ≤ ry) ∧
    (n - 6 ≤ y → n - 1 - y = n0 - 1 - ry) ∧
    (y < 4 ↔ ry < 4) ∧ (n - 4 ≤ y ↔ n0 - 4 ≤ ry) ∧
    (n - 4 ≤ y → n - 1 - y = n0 - 1 - ry) := by
  rcases repVal_cases hn hx with ⟨_, hr⟩ | ⟨_, _, hr⟩ | ⟨_, hr⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, fun _ => by omega, by omega, by omega, fun _ => by omega⟩

theorem repVal_nb2 {n x y ry z rz : ℕ} (hn : 40 ≤ n) (hx : x < n)
    (hy : (y = x ∧ ry = repVal n x) ∨
          (0 < x ∧ y = x - 1 ∧ ry = repVal n x - 1) ∨
          (x + 1 < n ∧ y = x + 1 ∧ ry = repVal n x + 1))
    (hz : (z = y ∧ rz = ry) ∨
          (0 < y ∧ z = y - 1 ∧ rz = ry - 1) ∨
          (1 < y ∧ z = y - 2 ∧ rz = ry - 2) ∨
          (z = y + 1 ∧ rz = ry + 1) ∨
          (z = y + 2 ∧ rz = ry + 2)) :
    let n0 := 60 + n % 5
    rz % 5 = z % 5 ∧ ((4 ≤ z ∧ z + 4 < n) ↔ (4 ≤ rz ∧ rz + 4 < n0)) := by
  rcases repVal_cases hn hx with ⟨_, hr⟩ | ⟨_, _, hr⟩ | ⟨_, hr⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases hz with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨by omega, by omega⟩

theorem P0g_eq_rep {n i j u ru v rv z1 rz1 z2 rz2 : ℕ} (hn : 40 ≤ n) (hi : i < n) (hj : j < n)
    (hu : (u = i ∧ ru = repVal n i) ∨ (0 < i ∧ u = i - 1 ∧ ru = repVal n i - 1) ∨
          (i + 1 < n ∧ u = i + 1 ∧ ru = repVal n i + 1))
    (hv : (v = j ∧ rv = repVal n j) ∨ (0 < j ∧ v = j - 1 ∧ rv = repVal n j - 1) ∨
          (j + 1 < n ∧ v = j + 1 ∧ rv = repVal n j + 1))
    (hz1 : (z1 = u ∧ rz1 = ru) ∨ (0 < u ∧ z1 = u - 1 ∧ rz1 = ru - 1) ∨
           (1 < u ∧ z1 = u - 2 ∧ rz1 = ru - 2) ∨ (z1 = u + 1 ∧ rz1 = ru + 1) ∨
           (z1 = u + 2 ∧ rz1 = ru + 2))
    (hz2 : (z2 = v ∧ rz2 = rv) ∨ (0 < v ∧ z2 = v - 1 ∧ rz2 = rv - 1) ∨
           (1 < v ∧ z2 = v - 2 ∧ rz2 = rv - 2) ∨ (z2 = v + 1 ∧ rz2 = rv + 1) ∨
           (z2 = v + 2 ∧ rz2 = rv + 2)) :
    P0g n z1 z2 = P0g (60 + n % 5) rz1 rz2 := by
  have q1 := repVal_nb2 hn hi hu hz1
  have q2 := repVal_nb2 hn hj hv hz2
  unfold P0g
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem inB2P0g_of_mid4 {n u v : ℕ} (hn : 40 ≤ n)
    (hu : 4 ≤ u ∧ u + 4 < n) (hv : 4 ≤ v ∧ v + 4 < n) :
    inB2P0g n u v = true := by
  have p_mk : ∀ ci cj, 4 ≤ ci → ci + 4 < n → 4 ≤ cj → cj + 4 < n → (ci + 2 * cj) % 5 = 0 →
      P0g n ci cj = true := by
    intro ci cj h1 h2 h3 h4 h5; unfold P0g; exact decide_eq_true ⟨h1, h2, h3, h4, h5⟩
  unfold inB2P0g
  rcases (by omega : (u + 2 * v) % 5 = 0 ∨ (u + 2 * v) % 5 = 1 ∨ (u + 2 * v) % 5 = 2 ∨
      (u + 2 * v) % 5 = 3 ∨ (u + 2 * v) % 5 = 4) with hr | hr | hr | hr | hr
  · rw [if_pos hr]; exact p_mk u v hu.1 hu.2 hv.1 hv.2 hr
  · rw [if_neg (by omega), if_pos hr]
    by_cases h5 : 5 ≤ u
    · have hp := p_mk (u - 1) v (by omega) (by omega) hv.1 hv.2 (by omega)
      have h0 : 0 < u := by omega
      simp only [h0, hp, decide_true, Bool.true_and, Bool.true_or]
    · by_cases hv6 : v + 6 < n
      · have hp := p_mk u (v + 2) hu.1 hu.2 (by omega) (by omega) (by omega)
        simp only [hp, Bool.or_true, Bool.true_or]
      · have hp := p_mk (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have h0 : 0 < v := by omega
        simp only [h0, hp, decide_true, Bool.true_and, Bool.or_true]
  · rw [if_neg (by omega), if_neg (by omega), if_pos hr]
    by_cases h5 : 5 ≤ v
    · have hp := p_mk u (v - 1) hu.1 hu.2 (by omega) (by omega) (by omega)
      have h0 : 0 < v := by omega
      simp only [h0, hp, decide_true, Bool.true_and, Bool.or_true, Bool.true_or]
    · by_cases hu6 : 6 ≤ u
      · have hp := p_mk (u - 2) v (by omega) (by omega) hv.1 hv.2 (by omega)
        have h1 : 1 < u := by omega
        simp only [h1, hp, decide_true, Bool.true_and, Bool.true_or]
      · have hp := p_mk (u + 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        simp only [hp, Bool.or_true]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hr]
    by_cases h5 : 5 ≤ u ∧ 5 ≤ v
    · have hp := p_mk (u - 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h0u : 0 < u := by omega
      have h0v : 0 < v := by omega
      simp only [h0u, h0v, and_self, hp, decide_true, Bool.true_and, Bool.true_or]
    · by_cases hv5 : v + 5 < n
      · have hp := p_mk u (v + 1) hu.1 hu.2 (by omega) (by omega) (by omega)
        simp only [hp, Bool.or_true, Bool.true_or]
      · have hp := p_mk (u + 2) v (by omega) (by omega) hv.1 hv.2 (by omega)
        simp only [hp, Bool.or_true]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases hu5 : u + 5 < n
    · have hp := p_mk (u + 1) v (by omega) (by omega) hv.1 hv.2 (by omega)
      simp only [hp, Bool.or_true]
    · by_cases hv6 : 6 ≤ v
      · have hp := p_mk u (v - 2) hu.1 hu.2 (by omega) (by omega) (by omega)
        have h1 : 1 < v := by omega
        simp only [h1, hp, decide_true, Bool.true_and, Bool.or_true, Bool.true_or]
      · have hp := p_mk (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have h0 : 0 < u := by omega
        simp only [h0, hp, decide_true, Bool.true_and, Bool.true_or]

theorem frem_on_frame4 {n u v : ℕ} (hn : 40 ≤ n) (hu : u < n) (hv : v < n)
    (hf : isFremg n u v = true) :
    u < 4 ∨ n - 4 ≤ u ∨ v < 4 ∨ n - 4 ≤ v := by
  by_contra h
  have hmid : 4 ≤ u ∧ u + 4 < n ∧ 4 ≤ v ∧ v + 4 < n := by omega
  have hb2 := inB2P0g_of_mid4 hn ⟨hmid.1, hmid.2.1⟩ ⟨hmid.2.2.1, hmid.2.2.2⟩
  unfold isFremg at hf
  simp only [hb2, Bool.not_true, Bool.and_false, Bool.false_eq_true] at hf

theorem eq_of_lt6_mod5 {u ru : ℕ} (hm : u % 5 = ru % 5)
    (h0 : 0 < u ↔ 0 < ru) (h6 : u < 6 ↔ ru < 6) (h : ru < 6) : u = ru := by
  omega

theorem keyIdg_eq_of_facts {n n0 u ru v rv : ℕ}
    (hfr4 : u < 4 ∨ n - 4 ≤ u ∨ v < 4 ∨ n - 4 ≤ v)
    (eu_mod : u % 5 = ru % 5) (ev_mod : v % 5 = rv % 5)
    (eu0 : 0 < u ↔ 0 < ru) (ev0 : 0 < v ↔ 0 < rv)
    (c_u6 : u < 6 ↔ ru < 6) (c_u6n : n - 6 ≤ u ↔ n0 - 6 ≤ ru)
    (c_u4 : u < 4 ↔ ru < 4) (c_u4n : n - 4 ≤ u ↔ n0 - 4 ≤ ru)
    (c_v6 : v < 6 ↔ rv < 6) (c_v6n : n - 6 ≤ v ↔ n0 - 6 ≤ rv)
    (c_v4 : v < 4 ↔ rv < 4)
    (e1 : n - 6 ≤ v → n - 1 - v = n0 - 1 - rv)
    (e2 : n - 6 ≤ u → n - 1 - u = n0 - 1 - ru)
    (e3 : n - 4 ≤ u → n - 1 - u = n0 - 1 - ru)
    (e4 : n - 4 ≤ v → n - 1 - v = n0 - 1 - rv) :
    keyIdg n u v = keyIdg n0 ru rv := by
  have eu6 : ru < 6 → u = ru := eq_of_lt6_mod5 eu_mod eu0 c_u6
  have ev6 : rv < 6 → v = rv := eq_of_lt6_mod5 ev_mod ev0 c_v6
  unfold keyIdg
  simp only [c_u6, c_u6n, c_u4, c_u4n, c_v6, c_v6n, c_v4]
  rw [eu_mod, ev_mod]
  split_ifs with k1 k2 k3 k4 k5 k6 k7
  · rw [eu6 k1.1, ev6 k1.2]
  · rw [eu6 k2.1, e1 (c_v6n.mpr k2.2)]
  · rw [e2 (c_u6n.mpr k3.1), ev6 k3.2]
  · rw [e2 (c_u6n.mpr k4.1), e1 (c_v6n.mpr k4.2)]
  · rw [eu6 (lt_trans k5 (by decide))]
  · rw [e3 (c_u4n.mpr k6)]
  · rw [ev6 (lt_trans k7 (by decide))]
  · have hv4 : n - 4 ≤ v := by
      rcases hfr4 with h | h | h | h
      · exact absurd (c_u4.mp h) k5
      · exact absurd (c_u4n.mp h) k6
      · exact absurd (c_v4.mp h) k7
      · exact h
    rw [e4 hv4]

set_option maxHeartbeats 1000000 in
theorem gCg_eq_rep {n i j u ru v rv : ℕ} (hn : 40 ≤ n) (hi : i < n) (hj : j < n)
    (hu : (u = i ∧ ru = repVal n i) ∨ (0 < i ∧ u = i - 1 ∧ ru = repVal n i - 1) ∨
          (i + 1 < n ∧ u = i + 1 ∧ ru = repVal n i + 1))
    (hv : (v = j ∧ rv = repVal n j) ∨ (0 < j ∧ v = j - 1 ∧ rv = repVal n j - 1) ∨
          (j + 1 < n ∧ v = j + 1 ∧ rv = repVal n j + 1)) :
    isFremg n u v = isFremg (60 + n % 5) ru rv ∧
    gCg n u v = gCg (60 + n % 5) ru rv := by
  have su := repVal_nb1 hn hi hu
  have sv := repVal_nb1 hn hj hv
  have hmod : (u + 2 * v) % 5 = (ru + 2 * rv) % 5 := by omega
  have hd4 : isDiag4g n u v = isDiag4g (60 + n % 5) ru rv := by
    unfold isDiag4g
    simp only [su.2.2.2.2.2.2.1, su.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.1]
  have hb2 : inB2P0g n u v = inB2P0g (60 + n % 5) ru rv := by
    unfold inB2P0g
    rw [hmod]
    have e00 := P0g_eq_rep hn hi hj hu hv (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have ep10 := P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨rfl, rfl⟩)
    have ep20 := P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨rfl, rfl⟩)
    have e0p1 := P0g_eq_rep hn hi hj hu hv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have e0p2 := P0g_eq_rep hn hi hj hu hv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    have ep1p1 := P0g_eq_rep hn hi hj hu hv
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have em10 : (decide (0 < u) && P0g n (u - 1) v) =
        (decide (0 < ru) && P0g (60 + n % 5) (ru - 1) rv) := by
      by_cases h0 : 0 < u
      · have hr0 : 0 < ru := su.2.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inl ⟨h0, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)]
      · have hr0 : ¬(0 < ru) := fun hr => h0 (su.2.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    have em20 : (decide (1 < u) && P0g n (u - 2) v) =
        (decide (1 < ru) && P0g (60 + n % 5) (ru - 2) rv) := by
      by_cases h1 : 1 < u
      · have hr1 : 1 < ru := su.2.2.2.2.1.mp h1
        simp only [h1, hr1, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩))) (Or.inl ⟨rfl, rfl⟩)]
      · have hr1 : ¬(1 < ru) := fun hr => h1 (su.2.2.2.2.1.mpr hr)
        simp only [h1, hr1, decide_false, Bool.false_and]
    have e0m1 : (decide (0 < v) && P0g n u (v - 1)) =
        (decide (0 < rv) && P0g (60 + n % 5) ru (rv - 1)) := by
      by_cases h0 : 0 < v
      · have hr0 : 0 < rv := sv.2.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))]
      · have hr0 : ¬(0 < rv) := fun hr => h0 (sv.2.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    have e0m2 : (decide (1 < v) && P0g n u (v - 2)) =
        (decide (1 < rv) && P0g (60 + n % 5) ru (rv - 2)) := by
      by_cases h1 : 1 < v
      · have hr1 : 1 < rv := sv.2.2.2.2.1.mp h1
        simp only [h1, hr1, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩)))]
      · have hr1 : ¬(1 < rv) := fun hr => h1 (sv.2.2.2.2.1.mpr hr)
        simp only [h1, hr1, decide_false, Bool.false_and]
    have em1p1 : (decide (0 < u) && P0g n (u - 1) (v + 1)) =
        (decide (0 < ru) && P0g (60 + n % 5) (ru - 1) (rv + 1)) := by
      by_cases h0 : 0 < u
      · have hr0 : 0 < ru := su.2.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
      · have hr0 : ¬(0 < ru) := fun hr => h0 (su.2.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    have ep1m1 : (decide (0 < v) && P0g n (u + 1) (v - 1)) =
        (decide (0 < rv) && P0g (60 + n % 5) (ru + 1) (rv - 1)) := by
      by_cases h0 : 0 < v
      · have hr0 : 0 < rv := sv.2.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))]
      · have hr0 : ¬(0 < rv) := fun hr => h0 (sv.2.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    have em1m1 : (decide (0 < u ∧ 0 < v) && P0g n (u - 1) (v - 1)) =
        (decide (0 < ru ∧ 0 < rv) && P0g (60 + n % 5) (ru - 1) (rv - 1)) := by
      by_cases h0 : 0 < u ∧ 0 < v
      · have hr0 : 0 < ru ∧ 0 < rv := ⟨su.2.2.2.1.mp h0.1, sv.2.2.2.1.mp h0.2⟩
        simp only [h0, hr0, and_self, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj hu hv (Or.inr (Or.inl ⟨h0.1, rfl, rfl⟩))
          (Or.inr (Or.inl ⟨h0.2, rfl, rfl⟩))]
      · have hr0 : ¬(0 < ru ∧ 0 < rv) := fun hr => h0 ⟨su.2.2.2.1.mpr hr.1, sv.2.2.2.1.mpr hr.2⟩
        simp only [h0, hr0, decide_false, Bool.false_and]
    rw [e00, ep10, ep20, e0p1, e0p2, ep1p1, em10, em20, e0m1, e0m2, em1p1, ep1m1, em1m1]
  have hfrem : isFremg n u v = isFremg (60 + n % 5) ru rv := by
    unfold isFremg
    rw [hd4, hb2]
    have hbnd : decide (0 < u ∧ u + 1 < n ∧ 0 < v ∧ v + 1 < n) =
        decide (0 < ru ∧ ru + 1 < 60 + n % 5 ∧ 0 < rv ∧ rv + 1 < 60 + n % 5) := by
      simp only [su.2.2.2.1, su.2.2.2.2.2.1, sv.2.2.2.1, sv.2.2.2.2.2.1]
    rw [hbnd]
  have hgC : gCg n u v = gCg (60 + n % 5) ru rv := by
    unfold gCg
    by_cases hF : isFremg n u v = true
    · have hFr : isFremg (60 + n % 5) ru rv = true := hfrem.symm.trans hF
      rw [if_pos hF, if_pos hFr]
      congr 1
      exact keyIdg_eq_of_facts (frem_on_frame4 hn su.1 sv.1 hF)
        su.2.2.1.symm sv.2.2.1.symm su.2.2.2.1 sv.2.2.2.1
        su.2.2.2.2.2.2.2.2.1 su.2.2.2.2.2.2.2.2.2.1
        su.2.2.2.2.2.2.2.2.2.2.2.1 su.2.2.2.2.2.2.2.2.2.2.2.2.1
        sv.2.2.2.2.2.2.2.2.1 sv.2.2.2.2.2.2.2.2.2.1
        sv.2.2.2.2.2.2.2.2.2.2.2.1
        sv.2.2.2.2.2.2.2.2.2.2.1 su.2.2.2.2.2.2.2.2.2.2.1
        su.2.2.2.2.2.2.2.2.2.2.2.2.2 sv.2.2.2.2.2.2.2.2.2.2.2.2.2
    · have hFr : ¬(isFremg (60 + n % 5) ru rv = true) := fun hr => hF (hfrem.trans hr)
      rw [if_neg hF, if_neg hFr]
  exact ⟨hfrem, hgC⟩

theorem rep_master {n i j : ℕ} (hn : 40 ≤ n) (hi : i < n) (hj : j < n) :
    let n0 := 60 + n % 5
    let ri := repVal n i
    let rj := repVal n j
    isCov 0 0 (P0g n) i j = isCov0g n0 ri rj ∧
    isBot12g n i j = isBot12g n0 ri rj ∧
    nb n (gCg n) i j = nbg n0 (gCg n0) ri rj := by
  have pi := repVal_props hn hi
  have pj := repVal_props hn hj
  refine ⟨?_, ?_, ?_⟩
  · rw [← isCov0g_eq_isCov]
    unfold isCov0g
    have hm : (i + 2 * j) % 5 = (repVal n i + 2 * repVal n j) % 5 := by omega
    rw [hm]
    have e00 := P0g_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have ep10 := P0g_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨rfl, rfl⟩)
    have e0p1 := P0g_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have em10 : (decide (0 < i) && P0g n (i - 1) j) =
        (decide (0 < repVal n i) && P0g (60 + n % 5) (repVal n i - 1) (repVal n j)) := by
      by_cases h0 : 0 < i
      · have hr0 : 0 < repVal n i := pi.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (Or.inr (Or.inl ⟨h0, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)]
      · have hr0 : ¬(0 < repVal n i) := fun hr => h0 (pi.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    have e0m1 : (decide (0 < j) && P0g n i (j - 1)) =
        (decide (0 < repVal n j) && P0g (60 + n % 5) (repVal n i) (repVal n j - 1)) := by
      by_cases h0 : 0 < j
      · have hr0 : 0 < repVal n j := pj.2.2.1.mp h0
        simp only [h0, hr0, decide_true, Bool.true_and,
          P0g_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))]
      · have hr0 : ¬(0 < repVal n j) := fun hr => h0 (pj.2.2.1.mpr hr)
        simp only [h0, hr0, decide_false, Bool.false_and]
    rw [e00, ep10, e0p1, em10, e0m1]
  · unfold isBot12g
    simp only [pi.2.2.2.2.2.1, pi.2.2.2.2.2.2.1, pi.2.2.2.2.2.2.2.1, pi.2.2.2.2.2.2.2.2,
               pj.2.2.2.2.2.1, pj.2.2.2.2.2.2.1, pj.2.2.2.2.2.2.2.1, pj.2.2.2.2.2.2.2.2]
  · unfold nb nbg
    have c0 := (gCg_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).2
    have c1 : (if 0 < i then gCg n (i - 1) j else 0) =
        (if 0 < repVal n i then gCg (60 + n % 5) (repVal n i - 1) (repVal n j) else 0) := by
      by_cases h : 0 < i
      · rw [if_pos h, if_pos (pi.2.2.1.mp h)]
        exact (gCg_eq_rep hn hi hj (Or.inr (Or.inl ⟨h, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).2
      · rw [if_neg h, if_neg (fun hr => h (pi.2.2.1.mpr hr))]
    have c2 : (if i + 1 < n then gCg n (i + 1) j else 0) =
        (if repVal n i + 1 < 60 + n % 5 then gCg (60 + n % 5) (repVal n i + 1) (repVal n j) else 0) := by
      by_cases h : i + 1 < n
      · rw [if_pos h, if_pos (pi.2.2.2.1.mp h)]
        exact (gCg_eq_rep hn hi hj (Or.inr (Or.inr ⟨h, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).2
      · rw [if_neg h, if_neg (fun hr => h (pi.2.2.2.1.mpr hr))]
    have c3 : (if 0 < j then gCg n i (j - 1) else 0) =
        (if 0 < repVal n j then gCg (60 + n % 5) (repVal n i) (repVal n j - 1) else 0) := by
      by_cases h : 0 < j
      · rw [if_pos h, if_pos (pj.2.2.1.mp h)]
        exact (gCg_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨h, rfl, rfl⟩))).2
      · rw [if_neg h, if_neg (fun hr => h (pj.2.2.1.mpr hr))]
    have c4 : (if j + 1 < n then gCg n i (j + 1) else 0) =
        (if repVal n j + 1 < 60 + n % 5 then gCg (60 + n % 5) (repVal n i) (repVal n j + 1) else 0) := by
      by_cases h : j + 1 < n
      · rw [if_pos h, if_pos (pj.2.2.2.1.mp h)]
        exact (gCg_eq_rep hn hi hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨h, rfl, rfl⟩))).2
      · rw [if_neg h, if_neg (fun hr => h (pj.2.2.2.1.mpr hr))]
    rw [c0, c1, c2, c3, c4]

/-! #### 5. `sortedC` Injectivity & Strip `gLow` Gap `≥ 15` (modular bounds, zero blowup) -/

theorem sortedC_lt_of_lt {r0 : Fin 5} {k1 k2 : ℕ} (h12 : k1 < k2) (h2 : k2 < 220) :
    sortedC r0.val k1 < sortedC r0.val k2 := by
  induction k2 with
  | zero => omega
  | succ m ih =>
    have hstep := (sortedC_strict_mono r0 ⟨m, by omega⟩).2
    rcases eq_or_lt_of_le (show k1 ≤ m by omega) with rfl | hlt
    · exact hstep
    · exact lt_trans (ih hlt (by omega)) hstep

theorem sortedC_inj {r0 : Fin 5} {k1 k2 : ℕ} (h1 : k1 < 220) (h2 : k2 < 220)
    (heq : sortedC r0.val k1 = sortedC r0.val k2) : k1 = k2 := by
  rcases lt_trichotomy k1 k2 with h | h | h
  · have := sortedC_lt_of_lt (r0 := r0) h h2; omega
  · exact h
  · have := sortedC_lt_of_lt (r0 := r0) h h1; omega

theorem f0_le_three (a b : ℕ) : f0 a b ≤ 3 := by
  unfold f0; split_ifs <;> omega

theorem gPerim_le_two {n bud a b : ℕ} (hbud : bud ≤ 10) : gPerim n bud a b ≤ 2 := by
  unfold gPerim; split_ifs <;> omega

theorem vTang_le_n {n a b : ℕ} (ha : a < n) (hb : b < n) : vTang n a b ≤ n := by
  unfold vTang; split_ifs <;> omega

theorem gLow_le {n bud a b : ℕ} (hbud : bud ≤ 10) (ha : a < n) (hb : b < n) :
    gLow n bud a b ≤ 3 * n + 9 := by
  have h1 := f0_le_three (a % 5) (b % 5)
  have h2 := gPerim_le_two (n := n) (a := a) (b := b) hbud
  have h3 := vTang_le_n ha hb
  unfold gLow
  split_ifs <;> omega

theorem nb_gLow_le {n bud i j : ℕ} (hbud : bud ≤ 10) (hi : i < n) (hj : j < n) :
    nb n (gLow n bud) i j ≤ 15 * n + 45 := by
  unfold nb
  have h0 := gLow_le (n := n) hbud hi hj
  have h1 : (if 0 < i then gLow n bud (i - 1) j else 0) ≤ 3 * n + 9 := by
    by_cases h : 0 < i
    · rw [if_pos h]; exact gLow_le hbud (by omega) hj
    · rw [if_neg h]; omega
  have h2 : (if i + 1 < n then gLow n bud (i + 1) j else 0) ≤ 3 * n + 9 := by
    by_cases h : i + 1 < n
    · rw [if_pos h]; exact gLow_le hbud h hj
    · rw [if_neg h]; omega
  have h3 : (if 0 < j then gLow n bud i (j - 1) else 0) ≤ 3 * n + 9 := by
    by_cases h : 0 < j
    · rw [if_pos h]; exact gLow_le hbud hi (by omega)
    · rw [if_neg h]; omega
  have h4 : (if j + 1 < n then gLow n bud i (j + 1) else 0) ≤ 3 * n + 9 := by
    by_cases h : j + 1 < n
    · rw [if_pos h]; exact gLow_le hbud hi h
    · rw [if_neg h]; omega
  omega

theorem gPerim_mid_col_zero {n bud u v : ℕ} (hv : 5 ≤ v ∧ v ≤ n - 6) :
    gPerim n bud u v = 0 := by
  unfold gPerim; split_ifs <;> omega

theorem gPerim_mid_row_zero {n bud u v : ℕ} (hu : 5 ≤ u ∧ u ≤ n - 6) :
    gPerim n bud u v = 0 := by
  unfold gPerim; split_ifs <;> omega

theorem gLow_of_mid_col_not_frem {n bud u v : ℕ} (hn : 40 ≤ n)
    (hu : 0 < u ∧ u + 1 < n) (hv : 5 ≤ v ∧ v ≤ n - 6) (hf : isFremg n u v = false) :
    gLow n bud u v = f0 (u % 5) (v % 5) := by
  unfold gLow
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by simp [hf])]

theorem gLow_of_mid_row_not_frem {n bud u v : ℕ} (hn : 40 ≤ n)
    (hu : 5 ≤ u ∧ u ≤ n - 6) (hv : 0 < v ∧ v + 1 < n) (hf : isFremg n u v = false) :
    gLow n bud u v = f0 (u % 5) (v % 5) := by
  unfold gLow
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by simp [hf])]

def stripFremPtOk (n0 u v u0 v0 : ℕ) (horiz : Bool) : Bool :=
  (isFremg n0 u v == isFremg n0 u0 v0) &&
  (if isFremg n0 u0 v0 then
    if horiz then decide ((u < 4 ∨ n0 - 4 ≤ u) ∧ 6 ≤ v ∧ v < n0 - 6)
    else decide ((v < 4 ∨ n0 - 4 ≤ v) ∧ 6 ≤ u ∧ u < n0 - 6)
   else true)

def stripCrossOk (r0 a b : ℕ) : Bool :=
  let n0 := 60 + r0
  let ri := repAt n0 a; let rj := repAt n0 b
  if isCov0g n0 ri rj || isBot12g n0 ri rj then true
  else
    let tg := rankTag r0 (cellRank r0 (19 * a + b))
    if 1000 ≤ tg then true
    else if tg < 300 then
      let rj0 := 10 + rj % 5
      stripFremPtOk n0 ri rj ri rj0 true &&
      (if 0 < ri then stripFremPtOk n0 (ri - 1) rj (ri - 1) rj0 true else true) &&
      (if ri + 1 < n0 then stripFremPtOk n0 (ri + 1) rj (ri + 1) rj0 true else true) &&
      stripFremPtOk n0 ri (rj - 1) ri (rj0 - 1) true &&
      stripFremPtOk n0 ri (rj + 1) ri (rj0 + 1) true &&
      (isFremg n0 ri rj0 ||
       (decide (0 < ri) && isFremg n0 (ri - 1) rj0) ||
       (decide (ri + 1 < n0) && isFremg n0 (ri + 1) rj0) ||
       isFremg n0 ri (rj0 - 1) || isFremg n0 ri (rj0 + 1))
    else
      let ri0 := 10 + ri % 5
      stripFremPtOk n0 ri rj ri0 rj false &&
      stripFremPtOk n0 (ri - 1) rj (ri0 - 1) rj false &&
      stripFremPtOk n0 (ri + 1) rj (ri0 + 1) rj false &&
      (if 0 < rj then stripFremPtOk n0 ri (rj - 1) ri0 (rj - 1) false else true) &&
      (if rj + 1 < n0 then stripFremPtOk n0 ri (rj + 1) ri0 (rj + 1) false else true) &&
      (isFremg n0 ri0 rj || isFremg n0 (ri0 - 1) rj || isFremg n0 (ri0 + 1) rj ||
       (decide (0 < rj) && isFremg n0 ri0 (rj - 1)) ||
       (decide (rj + 1 < n0) && isFremg n0 ri0 (rj + 1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem strip_cross_spec : ∀ r0 : Fin 5, ∀ a b : Fin 19,
    stripCrossOk r0.val a.val b.val = true := by decide

theorem gLow_horiz_pt {n bud u ru v1 rv1 v2 rv2 v0 : ℕ}
    (hn : 40 ≤ n) (hu : u < n) (hru : ru < 60 + n % 5)
    (hu_eq : (u = 0 ↔ ru = 0) ∧ (u + 1 = n ↔ ru + 1 = 60 + n % 5) ∧
             (u < 4 ↔ ru < 4) ∧ (n - 4 ≤ u ↔ 60 + n % 5 - 4 ≤ ru) ∧ u % 5 = ru % 5)
    (hv1 : 5 ≤ v1 ∧ v1 ≤ n - 6) (hv2 : 5 ≤ v2 ∧ v2 ≤ n - 6)
    (hv_mod : v1 % 5 = v2 % 5) (hv_le : v1 + 5 ≤ v2)
    (hf1 : isFremg n u v1 = isFremg (60 + n % 5) ru rv1)
    (hf2 : isFremg n u v2 = isFremg (60 + n % 5) ru rv2)
    (hpt1 : stripFremPtOk (60 + n % 5) ru rv1 ru v0 true = true ∧ rv1 % 5 = v1 % 5 ∧
            (v1 < 6 ↔ rv1 < 6) ∧ (n - 6 ≤ v1 ↔ 60 + n % 5 - 6 ≤ rv1))
    (hpt2 : stripFremPtOk (60 + n % 5) ru rv2 ru v0 true = true ∧
            (v2 < 6 ↔ rv2 < 6) ∧ (n - 6 ≤ v2 ↔ 60 + n % 5 - 6 ≤ rv2)) :
    (isFremg (60 + n % 5) ru v0 = false → gLow n bud u v1 = gLow n bud u v2) ∧
    (isFremg (60 + n % 5) ru v0 = true → gLow n bud u v1 + 15 ≤ gLow n bud u v2) := by
  unfold stripFremPtOk at hpt1 hpt2
  obtain ⟨hp1, _, _, _⟩ := hpt1
  obtain ⟨hp2, _, _⟩ := hpt2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  have heqF1 : isFremg n u v1 = isFremg (60 + n % 5) ru v0 := hf1.trans hp1.1
  have heqF2 : isFremg n u v2 = isFremg (60 + n % 5) ru v0 := hf2.trans hp2.1
  constructor
  · intro hF0
    have z1 := heqF1.trans hF0
    have z2 := heqF2.trans hF0
    by_cases hper : u = 0 ∨ u + 1 = n
    · have p1 : u = 0 ∨ u + 1 = n ∨ v1 = 0 ∨ v1 + 1 = n :=
        hper.elim Or.inl (fun h => Or.inr (Or.inl h))
      have p2 : u = 0 ∨ u + 1 = n ∨ v2 = 0 ∨ v2 + 1 = n :=
        hper.elim Or.inl (fun h => Or.inr (Or.inl h))
      unfold gLow
      rw [if_pos p1, if_pos p2, gPerim_mid_col_zero hv1, gPerim_mid_col_zero hv2]
    · have hu_in : 0 < u ∧ u + 1 < n := by omega
      rw [gLow_of_mid_col_not_frem hn hu_in hv1 z1, gLow_of_mid_col_not_frem hn hu_in hv2 z2, hv_mod]
  · intro hF1
    have t1 := heqF1.trans hF1
    have t2 := heqF2.trans hF1
    have hcond1 := hp1.2
    have hcond2 := hp2.2
    simp only [hF1, ↓reduceIte, decide_eq_true_eq] at hcond1 hcond2
    have hv1_mid : 6 ≤ v1 ∧ v1 < n - 6 := by omega
    have hv2_mid : 6 ≤ v2 ∧ v2 < n - 6 := by omega
    have hu_in : 0 < u ∧ u + 1 < n := by
      unfold isFremg at t1; simp only [Bool.and_eq_true, decide_eq_true_eq] at t1; omega
    have hu_side : u < 4 ∨ n - 4 ≤ u := by omega
    have gl1 : gLow n bud u v1 = 3 * v1 := by
      unfold gLow vTang
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos t1, if_neg (by omega), if_pos hu_side]
    have gl2 : gLow n bud u v2 = 3 * v2 := by
      unfold gLow vTang
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos t2, if_neg (by omega), if_pos hu_side]
    rw [gl1, gl2]; omega

theorem gLow_vert_pt {n bud u1 ru1 u2 ru2 v rv u0 : ℕ}
    (hn : 40 ≤ n) (hv : v < n) (hrv : rv < 60 + n % 5)
    (hv_eq : (v = 0 ↔ rv = 0) ∧ (v + 1 = n ↔ rv + 1 = 60 + n % 5) ∧
             (v < 4 ↔ rv < 4) ∧ (n - 4 ≤ v ↔ 60 + n % 5 - 4 ≤ rv) ∧ v % 5 = rv % 5)
    (hu1 : 5 ≤ u1 ∧ u1 ≤ n - 6) (hu2 : 5 ≤ u2 ∧ u2 ≤ n - 6)
    (hu_mod : u1 % 5 = u2 % 5) (hu_le : u1 + 5 ≤ u2)
    (hf1 : isFremg n u1 v = isFremg (60 + n % 5) ru1 rv)
    (hf2 : isFremg n u2 v = isFremg (60 + n % 5) ru2 rv)
    (hpt1 : stripFremPtOk (60 + n % 5) ru1 rv u0 rv false = true ∧ ru1 % 5 = u1 % 5 ∧
            (u1 < 6 ↔ ru1 < 6) ∧ (n - 6 ≤ u1 ↔ 60 + n % 5 - 6 ≤ ru1))
    (hpt2 : stripFremPtOk (60 + n % 5) ru2 rv u0 rv false = true ∧
            (u2 < 6 ↔ ru2 < 6) ∧ (n - 6 ≤ u2 ↔ 60 + n % 5 - 6 ≤ ru2)) :
    (isFremg (60 + n % 5) u0 rv = false → gLow n bud u1 v = gLow n bud u2 v) ∧
    (isFremg (60 + n % 5) u0 rv = true → gLow n bud u1 v + 15 ≤ gLow n bud u2 v) := by
  unfold stripFremPtOk at hpt1 hpt2
  obtain ⟨hp1, _, _, _⟩ := hpt1
  obtain ⟨hp2, _, _⟩ := hpt2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  have heqF1 : isFremg n u1 v = isFremg (60 + n % 5) u0 rv := hf1.trans hp1.1
  have heqF2 : isFremg n u2 v = isFremg (60 + n % 5) u0 rv := hf2.trans hp2.1
  constructor
  · intro hF0
    have z1 := heqF1.trans hF0
    have z2 := heqF2.trans hF0
    by_cases hper : v = 0 ∨ v + 1 = n
    · have p1 : u1 = 0 ∨ u1 + 1 = n ∨ v = 0 ∨ v + 1 = n :=
        hper.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
      have p2 : u2 = 0 ∨ u2 + 1 = n ∨ v = 0 ∨ v + 1 = n :=
        hper.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
      unfold gLow
      rw [if_pos p1, if_pos p2, gPerim_mid_row_zero hu1, gPerim_mid_row_zero hu2]
    · have hv_in : 0 < v ∧ v + 1 < n := by omega
      rw [gLow_of_mid_row_not_frem hn hu1 hv_in z1, gLow_of_mid_row_not_frem hn hu2 hv_in z2, hu_mod]
  · intro hF1
    have t1 := heqF1.trans hF1
    have t2 := heqF2.trans hF1
    have hcond1 := hp1.2
    have hcond2 := hp2.2
    simp only [hF1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond1 hcond2
    have hu1_mid : 6 ≤ u1 ∧ u1 < n - 6 := by omega
    have hu2_mid : 6 ≤ u2 ∧ u2 < n - 6 := by omega
    have hv_in : 0 < v ∧ v + 1 < n := by
      unfold isFremg at t1; simp only [Bool.and_eq_true, decide_eq_true_eq] at t1; omega
    have hv_not_tb : ¬(u1 < 4 ∨ n - 4 ≤ u1) ∧ ¬(u2 < 4 ∨ n - 4 ≤ u2) := ⟨by omega, by omega⟩
    have gl1 : gLow n bud u1 v = 3 * u1 := by
      unfold gLow vTang
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos t1, if_neg (by omega), if_neg hv_not_tb.1]
    have gl2 : gLow n bud u2 v = 3 * u2 := by
      unfold gLow vTang
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos t2, if_neg (by omega), if_neg hv_not_tb.2]
    rw [gl1, gl2]; omega

theorem sum5_gap {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : ℕ}
    {fa fb fc fd fe : Bool}
    (ha : (fa = false → a1 = a2) ∧ (fa = true → a1 + 15 ≤ a2))
    (hb : (fb = false → b1 = b2) ∧ (fb = true → b1 + 15 ≤ b2))
    (hc : (fc = false → c1 = c2) ∧ (fc = true → c1 + 15 ≤ c2))
    (hd : (fd = false → d1 = d2) ∧ (fd = true → d1 + 15 ≤ d2))
    (he : (fe = false → e1 = e2) ∧ (fe = true → e1 + 15 ≤ e2))
    (hor : (fa || fb || fc || fd || fe) = true) :
    (a1 + b1 + c1 + d1 + e1) + 15 ≤ a2 + b2 + c2 + d2 + e2 := by
  cases fa <;> cases fb <;> cases fc <;> cases fd <;> cases fe <;> simp_all <;> omega



theorem sub1_eq_iff {a b n n0 : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a - 1 < n ↔ a - 1 < n) ∧
    ((a = 1 ↔ b = 1) → (a - 1 = 0 ↔ b - 1 = 0)) ∧
    (a < n → b < n0 → (a - 1 + 1 = n ↔ b - 1 + 1 = n0)) := by
  refine ⟨Iff.rfl, fun _ => by omega, fun _ _ => by omega⟩

theorem add1_eq_iff {a b n n0 : ℕ} (h2 : a + 2 = n ↔ b + 2 = n0) :
    (a + 1 = 0 ↔ b + 1 = 0) ∧ (a + 1 + 1 = n ↔ b + 1 + 1 = n0) := by
  omega

theorem strip_coord_facts {n x1 x2 : ℕ} (hn : 40 ≤ n)
    (hx1 : 6 ≤ x1 ∧ x1 ≤ n - 7) (hx2 : 6 ≤ x2 ∧ x2 ≤ n - 7)
    (hmod : x1 % 5 = x2 % 5) (hlt : x1 < x2) :
    x1 < n ∧ x2 < n ∧ x1 + 5 ≤ x2 ∧
    0 < x1 ∧ x1 + 1 < n ∧ 0 < x2 ∧ x2 + 1 < n ∧
    (5 ≤ x1 ∧ x1 ≤ n - 6) ∧ (5 ≤ x2 ∧ x2 ≤ n - 6) ∧
    (5 ≤ x1 - 1 ∧ x1 - 1 ≤ n - 6) ∧ (5 ≤ x2 - 1 ∧ x2 - 1 ≤ n - 6) ∧
    (5 ≤ x1 + 1 ∧ x1 + 1 ≤ n - 6) ∧ (5 ≤ x2 + 1 ∧ x2 + 1 ≤ n - 6) ∧
    (x1 - 1) % 5 = (x2 - 1) % 5 ∧ (x1 - 1) + 5 ≤ x2 - 1 ∧
    (x1 + 1) % 5 = (x2 + 1) % 5 ∧ (x1 + 1) + 5 ≤ x2 + 1 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 1600000 in
theorem nb_gLow_horiz_gap {n bud i j1 j2 : ℕ} (hn : 40 ≤ n) (hi : i < n)
    (hj1 : 6 ≤ j1 ∧ j1 ≤ n - 7) (hj2 : 6 ≤ j2 ∧ j2 ≤ n - 7)
    (hmod : j1 % 5 = j2 % 5) (hlt : j1 < j2)
    (hcov1 : isCov 0 0 (P0g n) i j1 = false) (hb1 : isBot12g n i j1 = false)
    (hcov2 : isCov 0 0 (P0g n) i j2 = false) (hb2 : isBot12g n i j2 = false)
    (htg1 : let r0 := n % 5; let a := repIdx n i; let b1 := repIdx n j1
            rankTag r0 (cellRank r0 (19 * a + b1)) < 300)
    (htg2 : let r0 := n % 5; let a := repIdx n i; let b2 := repIdx n j2
            rankTag r0 (cellRank r0 (19 * a + b2)) < 300) :
    nb n (gLow n bud) i j1 + 15 ≤ nb n (gLow n bud) i j2 := by
  obtain ⟨hj1_lt, hj2_lt, hj_step, hj1_pos, hj1_p1, hj2_pos, hj2_p1,
    hj1_56, hj2_56, hj1m_56, hj2m_56, hj1p_56, hj2p_56,
    hmod_m, hstep_m, hmod_p, hstep_p⟩ := strip_coord_facts hn hj1 hj2 hmod hlt
  let r0 : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩
  let a : Fin 19 := ⟨repIdx n i, repIdx_lt hn hi⟩
  let b1 : Fin 19 := ⟨repIdx n j1, repIdx_lt hn hj1_lt⟩
  let b2 : Fin 19 := ⟨repIdx n j2, repIdx_lt hn hj2_lt⟩
  have rm1 := rep_master hn hi hj1_lt
  have rm2 := rep_master hn hi hj2_lt
  have sc1 := strip_cross_spec r0 a b1
  have sc2 := strip_cross_spec r0 a b2
  unfold stripCrossOk at sc1 sc2
  have hcov1_f : isCov0g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b1.val) = false :=
    rm1.1.symm.trans hcov1
  have hbot1_f : isBot12g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b1.val) = false :=
    rm1.2.1.symm.trans hb1
  have hcov2_f : isCov0g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b2.val) = false :=
    rm2.1.symm.trans hcov2
  have hbot2_f : isBot12g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b2.val) = false :=
    rm2.2.1.symm.trans hb2
  have lt300_1 : rankTag r0.val (cellRank r0.val (19 * a.val + b1.val)) < 300 := htg1
  have not1000_1 : ¬(1000 ≤ rankTag r0.val (cellRank r0.val (19 * a.val + b1.val))) :=
    fun h => absurd (lt_of_le_of_lt h lt300_1) (by decide)
  have lt300_2 : rankTag r0.val (cellRank r0.val (19 * a.val + b2.val)) < 300 := htg2
  have not1000_2 : ¬(1000 ≤ rankTag r0.val (cellRank r0.val (19 * a.val + b2.val))) :=
    fun h => absurd (lt_of_le_of_lt h lt300_2) (by decide)
  simp only [hcov1_f, hbot1_f, hcov2_f, hbot2_f, not1000_1, lt300_1, not1000_2, lt300_2,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at sc1 sc2
  have pj1 := repVal_props hn hj1_lt
  have pj2 := repVal_props hn hj2_lt
  have hrj0_1 : 10 + (repVal n j1) % 5 = 10 + j1 % 5 := by rw [pj1.2.1]
  have hrj0_2 : 10 + (repVal n j2) % 5 = 10 + j1 % 5 := by rw [pj2.2.1, ← hmod]
  dsimp only [r0, a, b1, b2] at sc1 sc2
  have eq_ri : repAt (60 + n % 5) (repIdx n i) = repVal n i := rfl
  have eq_rj1 : repAt (60 + n % 5) (repIdx n j1) = repVal n j1 := rfl
  have eq_rj2 : repAt (60 + n % 5) (repIdx n j2) = repVal n j2 := rfl
  rw [eq_ri, eq_rj1, hrj0_1] at sc1
  rw [eq_ri, eq_rj2, hrj0_2] at sc2
  have pi := repVal_props hn hi
  have s_0 := repVal_nb1 hn hi (Or.inl ⟨rfl, rfl⟩)
  have s_j1_0 := repVal_nb1 hn hj1_lt (Or.inl ⟨rfl, rfl⟩)
  have s_j1_m := repVal_nb1 hn hj1_lt (Or.inr (Or.inl ⟨hj1_pos, rfl, rfl⟩))
  have s_j1_p := repVal_nb1 hn hj1_lt (Or.inr (Or.inr ⟨hj1_p1, rfl, rfl⟩))
  have s_j2_0 := repVal_nb1 hn hj2_lt (Or.inl ⟨rfl, rfl⟩)
  have s_j2_m := repVal_nb1 hn hj2_lt (Or.inr (Or.inl ⟨hj2_pos, rfl, rfl⟩))
  have s_j2_p := repVal_nb1 hn hj2_lt (Or.inr (Or.inr ⟨hj2_p1, rfl, rfl⟩))
  unfold nb
  rw [if_pos hj1_pos, if_pos hj1_p1, if_pos hj2_pos, if_pos hj2_p1]
  have tA := gLow_horiz_pt (bud := bud) hn hi pi.1
    ⟨pi.2.2.2.2.2.1, pi.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pi.2.1.symm⟩
    hj1_56 hj2_56 hmod hj_step
    (gCg_eq_rep hn hi hj1_lt (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).1
    (gCg_eq_rep hn hi hj2_lt (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).1
    ⟨sc1.1.1.1.1.1, pj1.2.1, s_j1_0.2.2.2.2.2.2.2.2.1, s_j1_0.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.1.1.1.1, s_j2_0.2.2.2.2.2.2.2.2.1, s_j2_0.2.2.2.2.2.2.2.2.2.1⟩
  have tD := gLow_horiz_pt (bud := bud) hn hi pi.1
    ⟨pi.2.2.2.2.2.1, pi.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pi.2.1.symm⟩
    hj1m_56 hj2m_56 hmod_m hstep_m
    (gCg_eq_rep hn hi hj1_lt (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hj1_pos, rfl, rfl⟩))).1
    (gCg_eq_rep hn hi hj2_lt (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨hj2_pos, rfl, rfl⟩))).1
    ⟨sc1.1.1.2, s_j1_m.2.2.1, s_j1_m.2.2.2.2.2.2.2.2.1, s_j1_m.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.1.2, s_j2_m.2.2.2.2.2.2.2.2.1, s_j2_m.2.2.2.2.2.2.2.2.2.1⟩
  have tE := gLow_horiz_pt (bud := bud) hn hi pi.1
    ⟨pi.2.2.2.2.2.1, pi.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pi.2.1.symm⟩
    hj1p_56 hj2p_56 hmod_p hstep_p
    (gCg_eq_rep hn hi hj1_lt (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨hj1_p1, rfl, rfl⟩))).1
    (gCg_eq_rep hn hi hj2_lt (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨hj2_p1, rfl, rfl⟩))).1
    ⟨sc1.1.2, s_j1_p.2.2.1, s_j1_p.2.2.2.2.2.2.2.2.1, s_j1_p.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.2, s_j2_p.2.2.2.2.2.2.2.2.1, s_j2_p.2.2.2.2.2.2.2.2.2.1⟩
  have tB : ((decide (0 < repVal n i) && isFremg (60 + n % 5) (repVal n i - 1) (10 + j1 % 5)) = false →
      (if 0 < i then gLow n bud (i - 1) j1 else 0) = (if 0 < i then gLow n bud (i - 1) j2 else 0)) ∧
      ((decide (0 < repVal n i) && isFremg (60 + n % 5) (repVal n i - 1) (10 + j1 % 5)) = true →
      (if 0 < i then gLow n bud (i - 1) j1 else 0) + 15 ≤ (if 0 < i then gLow n bud (i - 1) j2 else 0)) := by
    by_cases h0 : 0 < i
    · have hr0 : 0 < repVal n i := pi.2.2.1.mp h0
      have sm := repVal_nb1 hn hi (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))
      have sb := sub1_eq_iff (n := n) (n0 := 60 + n % 5) h0 hr0
      have sc1B := sc1.1.1.1.1.2; rw [if_pos hr0] at sc1B
      have sc2B := sc2.1.1.1.1.2; rw [if_pos hr0] at sc2B
      have q := gLow_horiz_pt (bud := bud) hn sm.1 sm.2.1
        ⟨sb.2.1 pi.2.2.2.2.2.2.2.1, sb.2.2 hi pi.1, sm.2.2.2.2.2.2.2.2.2.2.2.1, sm.2.2.2.2.2.2.2.2.2.2.2.2.1, sm.2.2.1.symm⟩
        hj1_56 hj2_56 hmod hj_step
        (gCg_eq_rep hn hi hj1_lt (Or.inr (Or.inl ⟨h0, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
        (gCg_eq_rep hn hi hj2_lt (Or.inr (Or.inl ⟨h0, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
        ⟨sc1B, pj1.2.1, s_j1_0.2.2.2.2.2.2.2.2.1, s_j1_0.2.2.2.2.2.2.2.2.2.1⟩
        ⟨sc2B, s_j2_0.2.2.2.2.2.2.2.2.1, s_j2_0.2.2.2.2.2.2.2.2.2.1⟩
      simp only [h0, hr0, decide_true, Bool.true_and, ↓reduceIte]; exact ⟨q.1, q.2⟩
    · have hr0 : ¬(0 < repVal n i) := fun hr => h0 (pi.2.2.1.mpr hr)
      exact ⟨fun _ => by rw [if_neg h0, if_neg h0], fun h => by simp only [hr0, decide_false, Bool.false_and, Bool.false_eq_true] at h⟩
  have tC : ((decide (repVal n i + 1 < 60 + n % 5) && isFremg (60 + n % 5) (repVal n i + 1) (10 + j1 % 5)) = false →
      (if i + 1 < n then gLow n bud (i + 1) j1 else 0) = (if i + 1 < n then gLow n bud (i + 1) j2 else 0)) ∧
      ((decide (repVal n i + 1 < 60 + n % 5) && isFremg (60 + n % 5) (repVal n i + 1) (10 + j1 % 5)) = true →
      (if i + 1 < n then gLow n bud (i + 1) j1 else 0) + 15 ≤ (if i + 1 < n then gLow n bud (i + 1) j2 else 0)) := by
    by_cases h1 : i + 1 < n
    · have hr1 : repVal n i + 1 < 60 + n % 5 := pi.2.2.2.1.mp h1
      have sp := repVal_nb1 hn hi (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))
      have sa := add1_eq_iff pi.2.2.2.2.2.2.2.2
      have sc1C := sc1.1.1.1.2; rw [if_pos hr1] at sc1C
      have sc2C := sc2.1.1.1.2; rw [if_pos hr1] at sc2C
      have q := gLow_horiz_pt (bud := bud) hn h1 sp.2.1
        ⟨sa.1, sa.2, sp.2.2.2.2.2.2.2.2.2.2.2.1, sp.2.2.2.2.2.2.2.2.2.2.2.2.1, sp.2.2.1.symm⟩
        hj1_56 hj2_56 hmod hj_step
        (gCg_eq_rep hn hi hj1_lt (Or.inr (Or.inr ⟨h1, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
        (gCg_eq_rep hn hi hj2_lt (Or.inr (Or.inr ⟨h1, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
        ⟨sc1C, pj1.2.1, s_j1_0.2.2.2.2.2.2.2.2.1, s_j1_0.2.2.2.2.2.2.2.2.2.1⟩
        ⟨sc2C, s_j2_0.2.2.2.2.2.2.2.2.1, s_j2_0.2.2.2.2.2.2.2.2.2.1⟩
      simp only [h1, hr1, decide_true, Bool.true_and, ↓reduceIte]; exact ⟨q.1, q.2⟩
    · have hr1 : ¬(repVal n i + 1 < 60 + n % 5) := fun hr => h1 (pi.2.2.2.1.mpr hr)
      exact ⟨fun _ => by rw [if_neg h1, if_neg h1], fun h => by simp only [hr1, decide_false, Bool.false_and, Bool.false_eq_true] at h⟩
  exact sum5_gap tA tB tC tD tE sc1.2

set_option maxHeartbeats 1600000 in
theorem nb_gLow_vert_gap {n bud i1 i2 j : ℕ} (hn : 40 ≤ n) (hj : j < n)
    (hi1 : 6 ≤ i1 ∧ i1 ≤ n - 7) (hi2 : 6 ≤ i2 ∧ i2 ≤ n - 7)
    (hmod : i1 % 5 = i2 % 5) (hlt : i1 < i2)
    (hcov1 : isCov 0 0 (P0g n) i1 j = false) (hb1 : isBot12g n i1 j = false)
    (hcov2 : isCov 0 0 (P0g n) i2 j = false) (hb2 : isBot12g n i2 j = false)
    (htg1 : let r0 := n % 5; let a1 := repIdx n i1; let b := repIdx n j
            300 ≤ rankTag r0 (cellRank r0 (19 * a1 + b)) ∧
            rankTag r0 (cellRank r0 (19 * a1 + b)) < 1000)
    (htg2 : let r0 := n % 5; let a2 := repIdx n i2; let b := repIdx n j
            300 ≤ rankTag r0 (cellRank r0 (19 * a2 + b)) ∧
            rankTag r0 (cellRank r0 (19 * a2 + b)) < 1000) :
    nb n (gLow n bud) i1 j + 15 ≤ nb n (gLow n bud) i2 j := by
  obtain ⟨hi1_lt, hi2_lt, hi_step, hi1_pos, hi1_p1, hi2_pos, hi2_p1,
    hi1_56, hi2_56, hi1m_56, hi2m_56, hi1p_56, hi2p_56,
    hmod_m, hstep_m, hmod_p, hstep_p⟩ := strip_coord_facts hn hi1 hi2 hmod hlt
  let r0 : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩
  let a1 : Fin 19 := ⟨repIdx n i1, repIdx_lt hn hi1_lt⟩
  let a2 : Fin 19 := ⟨repIdx n i2, repIdx_lt hn hi2_lt⟩
  let b : Fin 19 := ⟨repIdx n j, repIdx_lt hn hj⟩
  have rm1 := rep_master hn hi1_lt hj
  have rm2 := rep_master hn hi2_lt hj
  have sc1 := strip_cross_spec r0 a1 b
  have sc2 := strip_cross_spec r0 a2 b
  unfold stripCrossOk at sc1 sc2
  have hcov1_f : isCov0g (60 + r0.val) (repAt (60 + r0.val) a1.val) (repAt (60 + r0.val) b.val) = false :=
    rm1.1.symm.trans hcov1
  have hbot1_f : isBot12g (60 + r0.val) (repAt (60 + r0.val) a1.val) (repAt (60 + r0.val) b.val) = false :=
    rm1.2.1.symm.trans hb1
  have hcov2_f : isCov0g (60 + r0.val) (repAt (60 + r0.val) a2.val) (repAt (60 + r0.val) b.val) = false :=
    rm2.1.symm.trans hcov2
  have hbot2_f : isBot12g (60 + r0.val) (repAt (60 + r0.val) a2.val) (repAt (60 + r0.val) b.val) = false :=
    rm2.2.1.symm.trans hb2
  have not1000_1 : ¬(1000 ≤ rankTag r0.val (cellRank r0.val (19 * a1.val + b.val))) :=
    fun h => Nat.lt_irrefl 1000 (lt_of_le_of_lt h htg1.2)
  have not300_1 : ¬(rankTag r0.val (cellRank r0.val (19 * a1.val + b.val)) < 300) :=
    fun h => Nat.lt_irrefl 300 (lt_of_le_of_lt htg1.1 h)
  have not1000_2 : ¬(1000 ≤ rankTag r0.val (cellRank r0.val (19 * a2.val + b.val))) :=
    fun h => Nat.lt_irrefl 1000 (lt_of_le_of_lt h htg2.2)
  have not300_2 : ¬(rankTag r0.val (cellRank r0.val (19 * a2.val + b.val)) < 300) :=
    fun h => Nat.lt_irrefl 300 (lt_of_le_of_lt htg2.1 h)
  simp only [hcov1_f, hbot1_f, hcov2_f, hbot2_f, not1000_1, not300_1, not1000_2, not300_2,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at sc1 sc2
  have pi1 := repVal_props hn hi1_lt
  have pi2 := repVal_props hn hi2_lt
  have hri0_1 : 10 + (repVal n i1) % 5 = 10 + i1 % 5 := by rw [pi1.2.1]
  have hri0_2 : 10 + (repVal n i2) % 5 = 10 + i1 % 5 := by rw [pi2.2.1, ← hmod]
  dsimp only [r0, a1, a2, b] at sc1 sc2
  have eq_rj : repAt (60 + n % 5) (repIdx n j) = repVal n j := rfl
  have eq_ri1 : repAt (60 + n % 5) (repIdx n i1) = repVal n i1 := rfl
  have eq_ri2 : repAt (60 + n % 5) (repIdx n i2) = repVal n i2 := rfl
  rw [eq_ri1, eq_rj, hri0_1] at sc1
  rw [eq_ri2, eq_rj, hri0_2] at sc2
  have pj := repVal_props hn hj
  have s_0 := repVal_nb1 hn hj (Or.inl ⟨rfl, rfl⟩)
  have s_i1_0 := repVal_nb1 hn hi1_lt (Or.inl ⟨rfl, rfl⟩)
  have s_i1_m := repVal_nb1 hn hi1_lt (Or.inr (Or.inl ⟨hi1_pos, rfl, rfl⟩))
  have s_i1_p := repVal_nb1 hn hi1_lt (Or.inr (Or.inr ⟨hi1_p1, rfl, rfl⟩))
  have s_i2_0 := repVal_nb1 hn hi2_lt (Or.inl ⟨rfl, rfl⟩)
  have s_i2_m := repVal_nb1 hn hi2_lt (Or.inr (Or.inl ⟨hi2_pos, rfl, rfl⟩))
  have s_i2_p := repVal_nb1 hn hi2_lt (Or.inr (Or.inr ⟨hi2_p1, rfl, rfl⟩))
  unfold nb
  rw [if_pos hi1_pos, if_pos hi1_p1, if_pos hi2_pos, if_pos hi2_p1]
  have tA := gLow_vert_pt (bud := bud) hn hj pj.1
    ⟨pj.2.2.2.2.2.1, pj.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pj.2.1.symm⟩
    hi1_56 hi2_56 hmod hi_step
    (gCg_eq_rep hn hi1_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).1
    (gCg_eq_rep hn hi2_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).1
    ⟨sc1.1.1.1.1.1, pi1.2.1, s_i1_0.2.2.2.2.2.2.2.2.1, s_i1_0.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.1.1.1.1, s_i2_0.2.2.2.2.2.2.2.2.1, s_i2_0.2.2.2.2.2.2.2.2.2.1⟩
  have tB := gLow_vert_pt (bud := bud) hn hj pj.1
    ⟨pj.2.2.2.2.2.1, pj.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pj.2.1.symm⟩
    hi1m_56 hi2m_56 hmod_m hstep_m
    (gCg_eq_rep hn hi1_lt hj (Or.inr (Or.inl ⟨hi1_pos, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
    (gCg_eq_rep hn hi2_lt hj (Or.inr (Or.inl ⟨hi2_pos, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
    ⟨sc1.1.1.1.1.2, s_i1_m.2.2.1, s_i1_m.2.2.2.2.2.2.2.2.1, s_i1_m.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.1.1.1.2, s_i2_m.2.2.2.2.2.2.2.2.1, s_i2_m.2.2.2.2.2.2.2.2.2.1⟩
  have tC := gLow_vert_pt (bud := bud) hn hj pj.1
    ⟨pj.2.2.2.2.2.1, pj.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.1, s_0.2.2.2.2.2.2.2.2.2.2.2.2.1, pj.2.1.symm⟩
    hi1p_56 hi2p_56 hmod_p hstep_p
    (gCg_eq_rep hn hi1_lt hj (Or.inr (Or.inr ⟨hi1_p1, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
    (gCg_eq_rep hn hi2_lt hj (Or.inr (Or.inr ⟨hi2_p1, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)).1
    ⟨sc1.1.1.1.2, s_i1_p.2.2.1, s_i1_p.2.2.2.2.2.2.2.2.1, s_i1_p.2.2.2.2.2.2.2.2.2.1⟩
    ⟨sc2.1.1.1.2, s_i2_p.2.2.2.2.2.2.2.2.1, s_i2_p.2.2.2.2.2.2.2.2.2.1⟩
  have tD : ((decide (0 < repVal n j) && isFremg (60 + n % 5) (10 + i1 % 5) (repVal n j - 1)) = false →
      (if 0 < j then gLow n bud i1 (j - 1) else 0) = (if 0 < j then gLow n bud i2 (j - 1) else 0)) ∧
      ((decide (0 < repVal n j) && isFremg (60 + n % 5) (10 + i1 % 5) (repVal n j - 1)) = true →
      (if 0 < j then gLow n bud i1 (j - 1) else 0) + 15 ≤ (if 0 < j then gLow n bud i2 (j - 1) else 0)) := by
    by_cases h0 : 0 < j
    · have hr0 : 0 < repVal n j := pj.2.2.1.mp h0
      have sm := repVal_nb1 hn hj (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))
      have sb := sub1_eq_iff (n := n) (n0 := 60 + n % 5) h0 hr0
      have sc1D := sc1.1.1.2; rw [if_pos hr0] at sc1D
      have sc2D := sc2.1.1.2; rw [if_pos hr0] at sc2D
      have q := gLow_vert_pt (bud := bud) hn sm.1 sm.2.1
        ⟨sb.2.1 pj.2.2.2.2.2.2.2.1, sb.2.2 hj pj.1, sm.2.2.2.2.2.2.2.2.2.2.2.1, sm.2.2.2.2.2.2.2.2.2.2.2.2.1, sm.2.2.1.symm⟩
        hi1_56 hi2_56 hmod hi_step
        (gCg_eq_rep hn hi1_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))).1
        (gCg_eq_rep hn hi2_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨h0, rfl, rfl⟩))).1
        ⟨sc1D, pi1.2.1, s_i1_0.2.2.2.2.2.2.2.2.1, s_i1_0.2.2.2.2.2.2.2.2.2.1⟩
        ⟨sc2D, s_i2_0.2.2.2.2.2.2.2.2.1, s_i2_0.2.2.2.2.2.2.2.2.2.1⟩
      simp only [h0, hr0, decide_true, Bool.true_and, ↓reduceIte]; exact ⟨q.1, q.2⟩
    · have hr0 : ¬(0 < repVal n j) := fun hr => h0 (pj.2.2.1.mpr hr)
      exact ⟨fun _ => by rw [if_neg h0, if_neg h0], fun h => by simp only [hr0, decide_false, Bool.false_and, Bool.false_eq_true] at h⟩
  have tE : ((decide (repVal n j + 1 < 60 + n % 5) && isFremg (60 + n % 5) (10 + i1 % 5) (repVal n j + 1)) = false →
      (if j + 1 < n then gLow n bud i1 (j + 1) else 0) = (if j + 1 < n then gLow n bud i2 (j + 1) else 0)) ∧
      ((decide (repVal n j + 1 < 60 + n % 5) && isFremg (60 + n % 5) (10 + i1 % 5) (repVal n j + 1)) = true →
      (if j + 1 < n then gLow n bud i1 (j + 1) else 0) + 15 ≤ (if j + 1 < n then gLow n bud i2 (j + 1) else 0)) := by
    by_cases h1 : j + 1 < n
    · have hr1 : repVal n j + 1 < 60 + n % 5 := pj.2.2.2.1.mp h1
      have sp := repVal_nb1 hn hj (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))
      have sa := add1_eq_iff pj.2.2.2.2.2.2.2.2
      have sc1E := sc1.1.2; rw [if_pos hr1] at sc1E
      have sc2E := sc2.1.2; rw [if_pos hr1] at sc2E
      have q := gLow_vert_pt (bud := bud) hn h1 sp.2.1
        ⟨sa.1, sa.2, sp.2.2.2.2.2.2.2.2.2.2.2.1, sp.2.2.2.2.2.2.2.2.2.2.2.2.1, sp.2.2.1.symm⟩
        hi1_56 hi2_56 hmod hi_step
        (gCg_eq_rep hn hi1_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))).1
        (gCg_eq_rep hn hi2_lt hj (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))).1
        ⟨sc1E, pi1.2.1, s_i1_0.2.2.2.2.2.2.2.2.1, s_i1_0.2.2.2.2.2.2.2.2.2.1⟩
        ⟨sc2E, s_i2_0.2.2.2.2.2.2.2.2.1, s_i2_0.2.2.2.2.2.2.2.2.2.1⟩
      simp only [h1, hr1, decide_true, Bool.true_and, ↓reduceIte]; exact ⟨q.1, q.2⟩
    · have hr1 : ¬(repVal n j + 1 < 60 + n % 5) := fun hr => h1 (pj.2.2.2.1.mpr hr)
      exact ⟨fun _ => by rw [if_neg h1, if_neg h1], fun h => by simp only [hr1, decide_false, Bool.false_and, Bool.false_eq_true] at h⟩
  exact sum5_gap tA tB tC tD tE sc1.2

/-! #### 6. Master Pairwise Gap & Exported Theorems for `assemble_template_glue` -/

theorem repIdx_corner_inj {n x1 x2 : ℕ} (hn : 40 ≤ n) (hx1 : x1 < n) (hx2 : x2 < n)
    (hnot : ¬(7 ≤ repIdx n x1 ∧ repIdx n x1 < 12))
    (heq : repIdx n x1 = repIdx n x2) : x1 = x2 := by
  unfold repIdx at hnot heq
  split_ifs at hnot heq <;> omega

theorem repVal_strip_range {n x : ℕ} (hn : 40 ≤ n) (hx : x < n)
    (hr : 6 ≤ repVal n x ∧ repVal n x ≤ 60 + n % 5 - 7) :
    6 ≤ x ∧ x ≤ n - 7 := by
  rcases repVal_cases hn hx with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

theorem repVal_edge_eq {n x1 x2 : ℕ} (hn : 40 ≤ n) (hx1 : x1 < n) (hx2 : x2 < n)
    (hside : repVal n x1 < 5 ∨ 60 + n % 5 - 5 ≤ repVal n x1)
    (heq : repVal n x1 = repVal n x2) : x1 = x2 := by
  rcases repVal_cases hn hx1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    rcases repVal_cases hn hx2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

theorem rest_cell_bounds {n i j : ℕ} (hn : 60 ≤ n) (hi : i < n) (hj : j < n)
    (hcov : isCov 0 0 (P0g n) i j = false) (hbot : isBot12g n i j = false) :
    1 ≤ nb n (gCg n) i j ∧ nb n (gCg n) i j ≤ 1181 ∧
    25 ≤ nb n (g0 n) i j ∧ nb n (g0 n) i j ≤ 19000 * n := by
  have rm := rep_master (by omega) hi hj
  let r0 : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩
  let a : Fin 19 := ⟨repIdx n i, repIdx_lt (by omega) hi⟩
  let b : Fin 19 := ⟨repIdx n j, repIdx_lt (by omega) hj⟩
  have cs := frame_rep_fast_spec r0 a b
  unfold cellSpecOk at cs
  have hc0 : isCov0g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b.val) = false :=
    rm.1.symm.trans hcov
  have hb0 : isBot12g (60 + r0.val) (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b.val) = false :=
    rm.2.1.symm.trans hbot
  simp only [hc0, hb0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at cs
  have hmono0 := (sortedC_strict_mono r0 ⟨0, by omega⟩).1
  have hge1 : 1 ≤ sortedC r0.val (cellRank r0.val (19 * a.val + b.val)) := by
    rcases Nat.eq_zero_or_pos (cellRank r0.val (19 * a.val + b.val)) with h0 | hpos
    · rw [h0]; exact hmono0
    · have hlt := sortedC_lt_of_lt (r0 := r0) hpos cs.1
      omega
  have hc_eq : nb n (gCg n) i j = nbg (60 + r0.val) (gCg (60 + r0.val))
      (repAt (60 + r0.val) a.val) (repAt (60 + r0.val) b.val) := rm.2.2
  have hc_lo : 1 ≤ nb n (gCg n) i j := by rw [hc_eq, cs.2.1]; exact hge1
  have hc_hi : nb n (gCg n) i j ≤ 1181 := by rw [hc_eq]; exact cs.2.2.1
  have hlow_hi : nb n (gLow n (budOf n)) i j ≤ 15 * n + 45 :=
    nb_gLow_le (by unfold budOf; split_ifs <;> omega) hi hj
  have hsplit := nb_g0_split n i j
  refine ⟨hc_lo, hc_hi, ?_, ?_⟩
  · have : 16 * n * 1 ≤ 16 * n * nb n (gCg n) i j := Nat.mul_le_mul_left (16 * n) hc_lo
    omega
  · have : 16 * n * nb n (gCg n) i j ≤ 16 * n * 1181 := Nat.mul_le_mul_left (16 * n) hc_hi
    omega

set_option maxHeartbeats 4000000 in
theorem rest_pair_dichotomy {n i1 j1 i2 j2 : ℕ} (hn : 60 ≤ n)
    (hi1 : i1 < n) (hj1 : j1 < n) (hi2 : i2 < n) (hj2 : j2 < n)
    (hcov1 : isCov 0 0 (P0g n) i1 j1 = false) (hb1 : isBot12g n i1 j1 = false)
    (hcov2 : isCov 0 0 (P0g n) i2 j2 = false) (hb2 : isBot12g n i2 j2 = false)
    (hne : ¬(i1 = i2 ∧ j1 = j2)) :
    nb n (g0 n) i1 j1 + 15 ≤ nb n (g0 n) i2 j2 ∨
    nb n (g0 n) i2 j2 + 15 ≤ nb n (g0 n) i1 j1 := by
  have sp1 := nb_g0_split n i1 j1
  have sp2 := nb_g0_split n i2 j2
  have l1 := nb_gLow_le (bud := budOf n) (by unfold budOf; split_ifs <;> omega) hi1 hj1
  have l2 := nb_gLow_le (bud := budOf n) (by unfold budOf; split_ifs <;> omega) hi2 hj2
  rcases lt_trichotomy (nb n (gCg n) i1 j1) (nb n (gCg n) i2 j2) with hlt | heqC | hgt
  · left
    have hdiff : 16 * n * (nb n (gCg n) i1 j1 + 1) ≤ 16 * n * nb n (gCg n) i2 j2 :=
      Nat.mul_le_mul_left (16 * n) hlt
    nlinarith
  · -- Same C_val: extract canonical rank & tag!
    have hmul_eq : 16 * n * nb n (gCg n) i1 j1 = 16 * n * nb n (gCg n) i2 j2 := by rw [heqC]
    rw [hmul_eq] at sp1
    have rm1 := rep_master (by omega) hi1 hj1
    have rm2 := rep_master (by omega) hi2 hj2
    let r0 : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩
    let a1 : Fin 19 := ⟨repIdx n i1, repIdx_lt (by omega) hi1⟩
    let b1 : Fin 19 := ⟨repIdx n j1, repIdx_lt (by omega) hj1⟩
    let a2 : Fin 19 := ⟨repIdx n i2, repIdx_lt (by omega) hi2⟩
    let b2 : Fin 19 := ⟨repIdx n j2, repIdx_lt (by omega) hj2⟩
    have cs1 := frame_rep_fast_spec r0 a1 b1
    have cs2 := frame_rep_fast_spec r0 a2 b2
    unfold cellSpecOk at cs1 cs2
    have hc01 : isCov0g (60 + r0.val) (repAt (60 + r0.val) a1.val) (repAt (60 + r0.val) b1.val) = false :=
      rm1.1.symm.trans hcov1
    have hb01 : isBot12g (60 + r0.val) (repAt (60 + r0.val) a1.val) (repAt (60 + r0.val) b1.val) = false :=
      rm1.2.1.symm.trans hb1
    have hc02 : isCov0g (60 + r0.val) (repAt (60 + r0.val) a2.val) (repAt (60 + r0.val) b2.val) = false :=
      rm2.1.symm.trans hcov2
    have hb02 : isBot12g (60 + r0.val) (repAt (60 + r0.val) a2.val) (repAt (60 + r0.val) b2.val) = false :=
      rm2.2.1.symm.trans hb2
    simp only [hc01, hb01, hc02, hb02, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at cs1 cs2
    have hrk_eq : cellRank r0.val (19 * a1.val + b1.val) = cellRank r0.val (19 * a2.val + b2.val) := by
      apply sortedC_inj (r0 := r0) cs1.1 cs2.1
      rw [← cs1.2.1, ← cs2.2.1]
      exact rm1.2.2.symm.trans (heqC.trans rm2.2.2)
    have htg_eq : rankTag r0.val (cellRank r0.val (19 * a1.val + b1.val)) =
        rankTag r0.val (cellRank r0.val (19 * a2.val + b2.val)) := by rw [hrk_eq]
    have d1 := cs1.2.2.2
    have d2 := cs2.2.2.2
    rw [← htg_eq] at d2
    have pi1 : repVal n i1 < 60 + n % 5 ∧ (repVal n i1) % 5 = i1 % 5 ∧ True :=
      ⟨(repVal_props (by omega) hi1).1, (repVal_props (by omega) hi1).2.1, trivial⟩
    have pj1 : repVal n j1 < 60 + n % 5 ∧ (repVal n j1) % 5 = j1 % 5 ∧ True :=
      ⟨(repVal_props (by omega) hj1).1, (repVal_props (by omega) hj1).2.1, trivial⟩
    have pi2 : repVal n i2 < 60 + n % 5 ∧ (repVal n i2) % 5 = i2 % 5 ∧ True :=
      ⟨(repVal_props (by omega) hi2).1, (repVal_props (by omega) hi2).2.1, trivial⟩
    have pj2 : repVal n j2 < 60 + n % 5 ∧ (repVal n j2) % 5 = j2 % 5 ∧ True :=
      ⟨(repVal_props (by omega) hj2).1, (repVal_props (by omega) hj2).2.1, trivial⟩
    rcases d1 with c1 | c1 | c1 | c1 | c1
    · -- Unique corner!
      rcases d2 with c2 | c2 | c2 | c2 | c2 <;> try omega
      have hab : a1.val = a2.val ∧ b1.val = b2.val := by
        have := a1.isLt; have := b1.isLt; have := a2.isLt; have := b2.isLt; omega
      have ei := repIdx_corner_inj (by omega) hi1 hi2 c1.2.2.1 hab.1
      have ej := repIdx_corner_inj (by omega) hj1 hj2 c1.2.2.2 hab.2
      exact False.elim (hne ⟨ei, ej⟩)
    · -- TOP strip!
      rcases d2 with c2 | c2 | c2 | c2 | c2 <;> try omega
      have hri_eq : repVal n i1 = repVal n i2 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have m1 : (repAt (60 + n % 5) (repIdx n j1)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have m2 : (repAt (60 + n % 5) (repIdx n j2)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        unfold repVal; omega
      have hi_eq : i1 = i2 := repVal_edge_eq (by omega) hi1 hi2 (Or.inl c1.2.2.2.1) hri_eq
      subst hi_eq
      have hj_mod : j1 % 5 = j2 % 5 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have rj_mod : (repVal n j1) % 5 = (repVal n j2) % 5 := by unfold repVal; omega
        omega
      have hj1_rng := repVal_strip_range (by omega) hj1 ⟨c1.2.2.2.2.1, c1.2.2.2.2.2⟩
      have hj2_rng := repVal_strip_range (by omega) hj2 ⟨c2.2.2.2.2.1, c2.2.2.2.2.2⟩
      rcases lt_trichotomy j1 j2 with hltj | rfl | hgtj
      · left
        have hg := nb_gLow_horiz_gap (bud := budOf n) (by omega) hi1 hj1_rng hj2_rng hj_mod hltj
          hcov1 hb1 hcov2 hb2 (by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega)
          (by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega)
        omega
      · exact False.elim (hne ⟨rfl, rfl⟩)
      · right
        have hg := nb_gLow_horiz_gap (bud := budOf n) (by omega) hi1 hj2_rng hj1_rng hj_mod.symm hgtj
          hcov2 hb2 hcov1 hb1 (by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega)
          (by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega)
        omega
    · -- BOT strip!
      rcases d2 with c2 | c2 | c2 | c2 | c2 <;> try omega
      have hri_eq : repVal n i1 = repVal n i2 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have m1 : (repAt (60 + n % 5) (repIdx n j1)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have m2 : (repAt (60 + n % 5) (repIdx n j2)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have l1' := pi1.1; have l2' := pi2.1
        unfold repVal at l1' l2' ⊢; omega
      have hi_eq : i1 = i2 := repVal_edge_eq (by omega) hi1 hi2 (Or.inr c1.2.2.2.1) hri_eq
      subst hi_eq
      have hj_mod : j1 % 5 = j2 % 5 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have rj_mod : (repVal n j1) % 5 = (repVal n j2) % 5 := by unfold repVal; omega
        omega
      have hj1_rng := repVal_strip_range (by omega) hj1 ⟨c1.2.2.2.2.1, c1.2.2.2.2.2⟩
      have hj2_rng := repVal_strip_range (by omega) hj2 ⟨c2.2.2.2.2.1, c2.2.2.2.2.2⟩
      rcases lt_trichotomy j1 j2 with hltj | rfl | hgtj
      · left
        have hg := nb_gLow_horiz_gap (bud := budOf n) (by omega) hi1 hj1_rng hj2_rng hj_mod hltj
          hcov1 hb1 hcov2 hb2 (by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega)
          (by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega)
        omega
      · exact False.elim (hne ⟨rfl, rfl⟩)
      · right
        have hg := nb_gLow_horiz_gap (bud := budOf n) (by omega) hi1 hj2_rng hj1_rng hj_mod.symm hgtj
          hcov2 hb2 hcov1 hb1 (by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega)
          (by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega)
        omega
    · -- LEFT strip!
      rcases d2 with c2 | c2 | c2 | c2 | c2 <;> try omega
      have hrj_eq : repVal n j1 = repVal n j2 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have m1 : (repAt (60 + n % 5) (repIdx n i1)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have m2 : (repAt (60 + n % 5) (repIdx n i2)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        unfold repVal; omega
      have hj_eq : j1 = j2 := repVal_edge_eq (by omega) hj1 hj2 (Or.inl c1.2.2.2.1) hrj_eq
      subst hj_eq
      have hi_mod : i1 % 5 = i2 % 5 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have ri_mod : (repVal n i1) % 5 = (repVal n i2) % 5 := by unfold repVal; omega
        omega
      have hi1_rng := repVal_strip_range (by omega) hi1 ⟨c1.2.2.2.2.1, c1.2.2.2.2.2⟩
      have hi2_rng := repVal_strip_range (by omega) hi2 ⟨c2.2.2.2.2.1, c2.2.2.2.2.2⟩
      rcases lt_trichotomy i1 i2 with hlti | rfl | hgti
      · left
        have hg := nb_gLow_vert_gap (bud := budOf n) (by omega) hj1 hi1_rng hi2_rng hi_mod hlti
          hcov1 hb1 hcov2 hb2 ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega⟩
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega⟩
        omega
      · exact False.elim (hne ⟨rfl, rfl⟩)
      · right
        have hg := nb_gLow_vert_gap (bud := budOf n) (by omega) hj1 hi2_rng hi1_rng hi_mod.symm hgti
          hcov2 hb2 hcov1 hb1
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega⟩
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega⟩
        omega
    · -- RIGHT strip!
      rcases d2 with c2 | c2 | c2 | c2 | c2 <;> try omega
      have hrj_eq : repVal n j1 = repVal n j2 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have m1 : (repAt (60 + n % 5) (repIdx n i1)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have m2 : (repAt (60 + n % 5) (repIdx n i2)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        have l1' := pj1.1; have l2' := pj2.1
        unfold repVal at l1' l2' ⊢; omega
      have hj_eq : j1 = j2 := repVal_edge_eq (by omega) hj1 hj2 (Or.inr c1.2.2.2.1) hrj_eq
      subst hj_eq
      have hi_mod : i1 % 5 = i2 % 5 := by
        dsimp only [r0, a1, b1, a2, b2] at c1 c2
        have ri_mod : (repVal n i1) % 5 = (repVal n i2) % 5 := by unfold repVal; omega
        omega
      have hi1_rng := repVal_strip_range (by omega) hi1 ⟨c1.2.2.2.2.1, c1.2.2.2.2.2⟩
      have hi2_rng := repVal_strip_range (by omega) hi2 ⟨c2.2.2.2.2.1, c2.2.2.2.2.2⟩
      rcases lt_trichotomy i1 i2 with hlti | rfl | hgti
      · left
        have hg := nb_gLow_vert_gap (bud := budOf n) (by omega) hj1 hi1_rng hi2_rng hi_mod hlti
          hcov1 hb1 hcov2 hb2 ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega⟩
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega⟩
        omega
      · exact False.elim (hne ⟨rfl, rfl⟩)
      · right
        have hg := nb_gLow_vert_gap (bud := budOf n) (by omega) hj1 hi2_rng hi1_rng hi_mod.symm hgti
          hcov2 hb2 hcov1 hb1
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 htg_eq ⊢; omega⟩
          ⟨by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega, by dsimp only [r0, a1, a2, b1, b2] at c1 ⊢; omega⟩
        omega
  · right
    have hdiff : 16 * n * (nb n (gCg n) i2 j2 + 1) ≤ 16 * n * nb n (gCg n) i1 j1 :=
      Nat.mul_le_mul_left (16 * n) hgt
    nlinarith

/-! #### 7. Exact 7 Hypotheses Matching `assemble_template_glue` (#86) -/

theorem g0_bot12_lt12 {n i j : ℕ} (hn : 40 ≤ n) (hb : isBot12g n i j = true) :
    nb n (g0 n) i j < 12 := by
  obtain ⟨r, hr, hpt⟩ := isBot12g_to_pt hb
  have hsp := (bot12Pt_spec (n := n) hn hr).2.2.2.2
  rw [(Prod.ext_iff.mp hpt).1, (Prod.ext_iff.mp hpt).2] at hsp
  dsimp only at hsp
  omega

theorem g0_U0_inj {n : ℕ} (hn : 60 ≤ n) :
    ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov 0 0 (P0g n) i j = false → isCov 0 0 (P0g n) i' j' = false →
      nb n (g0 n) i j = nb n (g0 n) i' j' → i = i' ∧ j = j' := by
  intro i j i' j' hi hj hi' hj' hc hc' heq
  cases hb : isBot12g n i j <;> cases hb' : isBot12g n i' j'
  · by_contra hne
    have hdic := rest_pair_dichotomy hn hi hj hi' hj' hc hb hc' hb' hne
    omega
  · have h1 := (rest_cell_bounds hn hi hj hc hb).2.2.1
    have h2 := g0_bot12_lt12 (by omega) hb'
    omega
  · have h1 := g0_bot12_lt12 (by omega) hb
    have h2 := (rest_cell_bounds hn hi' hj' hc' hb').2.2.1
    omega
  · obtain ⟨r, hr, hpt⟩ := isBot12g_to_pt hb
    obtain ⟨r', hr', hpt'⟩ := isBot12g_to_pt hb'
    have hn40 : 40 ≤ n := by omega
    have s1 := (bot12Pt_spec (n := n) hn40 hr).2.2.2.2
    have s2 := (bot12Pt_spec (n := n) hn40 hr').2.2.2.2
    rw [(Prod.ext_iff.mp hpt).1, (Prod.ext_iff.mp hpt).2] at s1
    rw [(Prod.ext_iff.mp hpt').1, (Prod.ext_iff.mp hpt').2] at s2
    dsimp only at s1 s2
    have hrr : r = r' := by omega
    subst hrr
    rw [hpt] at hpt'
    exact Prod.ext_iff.mp hpt'

theorem g0_bot12_exists {n : ℕ} (hn : 40 ≤ n) :
    ∀ r < 12, ∃ i j, i < n ∧ j < n ∧ isCov 0 0 (P0g n) i j = false ∧ nb n (g0 n) i j = r := by
  intro r hr
  obtain ⟨h1, h2, h3, _, h5⟩ := bot12Pt_spec hn hr
  exact ⟨(bot12Pt n r).1, (bot12Pt n r).2, h1, h2, h3, h5⟩

theorem g0_rest_lo {n : ℕ} (hn : 60 ≤ n) :
    ∀ i j, i < n → j < n → isCov 0 0 (P0g n) i j = false →
      12 ≤ nb n (g0 n) i j → 25 ≤ nb n (g0 n) i j := by
  intro i j hi hj hc h12
  cases hb : isBot12g n i j
  · exact (rest_cell_bounds hn hi hj hc hb).2.2.1
  · have := g0_bot12_lt12 (by omega) hb; omega

theorem g0_rest_hi {n : ℕ} (hn : 60 ≤ n) :
    ∀ i j, i < n → j < n → isCov 0 0 (P0g n) i j = false →
      nb n (g0 n) i j ≤ 19000 * n := by
  intro i j hi hj hc
  cases hb : isBot12g n i j
  · exact (rest_cell_bounds hn hi hj hc hb).2.2.2
  · have := g0_bot12_lt12 (by omega) hb; omega

theorem g0_rest_gap {n : ℕ} (hn : 60 ≤ n) :
    ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov 0 0 (P0g n) i j = false → isCov 0 0 (P0g n) i' j' = false →
      12 ≤ nb n (g0 n) i j → nb n (g0 n) i j < nb n (g0 n) i' j' →
      nb n (g0 n) i j + 15 ≤ nb n (g0 n) i' j' := by
  intro i j i' j' hi hj hi' hj' hc hc' h12 hlt
  have hb : isBot12g n i j = false := by
    cases h : isBot12g n i j
    · rfl
    · have := g0_bot12_lt12 (by omega) h; omega
  have hb' : isBot12g n i' j' = false := by
    cases h : isBot12g n i' j'
    · rfl
    · have := g0_bot12_lt12 (by omega) h; omega
  have hne : ¬(i = i' ∧ j = j') := by rintro ⟨rfl, rfl⟩; omega
  rcases rest_pair_dichotomy hn hi hj hi' hj' hc hb hc' hb' hne with hgap | hgap
  · exact hgap
  · omega

end A340630FrameBridge

/-! ### Global Template-Repair Glue (`assemble_template_glue`)
Connects `A340630Lib` + `A340630Rank` + `A340630Gadgets` + `A340630TemplateCerts`.
Zero double-quote characters, zero sorry, zero warnings. -/

namespace A340630Glue
open Finset OMA.S_oeis_a340630 A340630Lib A340630Rank A340630Gadgets A340630TemplateCerts

theorem P0g_in {n ci cj : ℕ} (hp : P0g n ci cj = true) :
    0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 := by
  unfold P0g at hp
  simp only [decide_eq_true_eq, Nat.add_zero] at hp ⊢
  exact ⟨by omega, by omega, by omega, by omega, hp.2.2.2.2⟩

theorem P0g_box4 {n ci cj : ℕ} (hp : P0g n ci cj = true) :
    4 ≤ ci ∧ ci + 4 < n ∧ 4 ≤ cj ∧ cj + 4 < n ∧ (ci + 2 * cj) % 5 = 0 := by
  unfold P0g at hp
  simpa only [decide_eq_true_eq] using hp

theorem g0_cov_eq_Tres {n : ℕ} {g0 : ℕ → ℕ → ℕ}
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5))
    {i j : ℕ} (hc : isCov 0 0 (P0g n) i j = true) :
    nb n g0 i j = Tres 0 0 i j := by
  have hcp := cen_mem_of_isCov hc
  have hbox := P0g_box4 hcp
  set ci := cenI 0 0 i j
  set cj := cenJ 0 0 i j
  have hdist1 : Nat.dist i ci + Nat.dist j cj ≤ 1 ∧ 3 ≤ i ∧ i + 3 < n ∧ 3 ≤ j ∧ j + 3 < n := by
    unfold isCov at hc
    have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hci : ci = cenI 0 0 i j := rfl
    have hcj : cj = cenJ 0 0 i j := rfl
    unfold cenI at hci
    unfold cenJ at hcj
    unfold Nat.dist
    simp only [Nat.add_zero] at hc hci hcj hbox
    rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
        (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
      simp_all <;> omega
  apply nb_eq_Tres_of_local (du := 0) (dv := 0) (by omega) (by omega) (by omega) (by omega)
  · simpa [tile] using hg0_b2 ci cj i j hcp (by unfold Nat.dist at *; omega)
  · simpa [tile] using hg0_b2 ci cj (i - 1) j hcp (by unfold Nat.dist at *; omega)
  · simpa [tile] using hg0_b2 ci cj (i + 1) j hcp (by unfold Nat.dist at *; omega)
  · simpa [tile] using hg0_b2 ci cj i (j - 1) hcp (by unfold Nat.dist at *; omega)
  · simpa [tile] using hg0_b2 ci cj i (j + 1) hcp (by unfold Nat.dist at *; omega)

theorem cross_Tres_sum_fin : ∀ a b : Fin 5,
    (a.val + 2 * b.val) % 5 = 0 →
    T a.val b.val + T ((a.val + 1) % 5) b.val + T ((a.val + 4) % 5) b.val +
      T a.val ((b.val + 1) % 5) + T a.val ((b.val + 4) % 5) = 10 := by
  decide

theorem cross_Tres_sum {ci cj : ℕ} (hi : 0 < ci) (hj : 0 < cj) (hlee : (ci + 2 * cj) % 5 = 0) :
    (∑ d ∈ range 5, Tres 0 0 (crossPt ci cj d).1 (crossPt ci cj d).2) = 10 := by
  have hr5 : range 5 = ({0, 1, 4, 2, 3} : Finset ℕ) := by decide
  rw [hr5]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [crossPt, ↓reduceIte, (by decide : (1 = 0) = False), (by decide : (4 = 0) = False),
    (by decide : (4 = 1) = False), (by decide : (2 = 0) = False), (by decide : (2 = 1) = False),
    (by decide : (2 = 4) = False), (by decide : (3 = 0) = False), (by decide : (3 = 1) = False),
    (by decide : (3 = 4) = False), (by decide : (3 = 2) = False), Tres, Nat.add_zero]
  have e1 : (ci + 1) % 5 = (ci % 5 + 1) % 5 := by omega
  have e2 : (ci - 1) % 5 = (ci % 5 + 4) % 5 := by omega
  have e3 : (cj + 1) % 5 = (cj % 5 + 1) % 5 := by omega
  have e4 : (cj - 1) % 5 = (cj % 5 + 4) % 5 := by omega
  rw [e1, e2, e3, e4]
  have hmod : (ci % 5 + 2 * (cj % 5)) % 5 = 0 := by omega
  have := cross_Tres_sum_fin ⟨ci % 5, Nat.mod_lt _ (by norm_num)⟩
    ⟨cj % 5, Nat.mod_lt _ (by norm_num)⟩ hmod
  dsimp only at this
  omega

theorem sum_C_set_mod5 {n : ℕ} {g0 : ℕ → ℕ → ℕ}
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5)) :
    (∑ p ∈ C_set n 0 0 (P0g n), nb n g0 p.1 p.2) % 5 = 0 := by
  have hP := fun ci cj h => P0g_in (n := n) (ci := ci) (cj := cj) h
  have hbij : (∑ x ∈ I_set n (P0g n) ×ˢ range 5,
      Tres 0 0 (crossPt x.1.1 x.1.2 x.2).1 (crossPt x.1.1 x.1.2 x.2).2) =
      ∑ p ∈ C_set n 0 0 (P0g n), nb n g0 p.1 p.2 := by
    apply Finset.sum_bij (fun x _ => crossPt x.1.1 x.1.2 x.2)
    · rintro ⟨⟨ci, cj⟩, d⟩ hx
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hx
      have hp := (Finset.mem_filter.mp hc).2
      dsimp only at hp
      have hin := hP ci cj hp
      have hd5 : d < 5 := Finset.mem_range.mp hd
      simp only [C_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl | rfl
      · simp only [crossPt, ↓reduceIte]
        have hl : (ci + 2 * cj) % 5 = 0 := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hl, hp]
      · simp only [crossPt, (by decide : (1 = 0) = False), ↓reduceIte]
        have hr : (ci + 1 + 2 * cj) % 5 = 1 := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, hp]
      · simp only [crossPt, (by decide : (4 = 0) = False), (by decide : (4 = 1) = False), ↓reduceIte]
        have hr : (ci - 1 + 2 * cj) % 5 = 4 := by omega
        have heq : ci - 1 + 1 = ci := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, heq, hp]
      · simp only [crossPt, (by decide : (2 = 0) = False), (by decide : (2 = 1) = False),
          (by decide : (2 = 4) = False), ↓reduceIte]
        have hr : (ci + 2 * (cj + 1)) % 5 = 2 := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, hp]
      · simp only [crossPt, (by decide : (3 = 0) = False), (by decide : (3 = 1) = False),
          (by decide : (3 = 4) = False), (by decide : (3 = 2) = False), ↓reduceIte]
        have hr : (ci + 2 * (cj - 1)) % 5 = 3 := by omega
        have heq : cj - 1 + 1 = cj := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold isCov; simp [hr, heq, hp]
    · rintro ⟨⟨ci, cj⟩, d⟩ hx ⟨⟨ci', cj'⟩, d'⟩ hx' heq
      have hp := hP ci cj (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hp' := hP ci' cj' (Finset.mem_filter.mp (Finset.mem_product.mp hx').1).2
      have hd : d < 5 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
      have hd' : d' < 5 := Finset.mem_range.mp (Finset.mem_product.mp hx').2
      unfold crossPt at heq
      dsimp only at heq ⊢
      have h1 := (Prod.ext_iff.mp heq).1
      have h2 := (Prod.ext_iff.mp heq).2
      split_ifs at h1 h2
      all_goals (refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> (simp only; omega))
    · rintro ⟨i, j⟩ hp
      obtain ⟨hij, hc⟩ := Finset.mem_filter.mp hp
      dsimp only at hij hc
      have hcp := cen_mem_of_isCov hc
      have hin := hP _ _ hcp
      refine ⟨((cenI 0 0 i j, cenJ 0 0 i j), (i + 2 * j) % 5), ?_, ?_⟩
      · simp only [I_set, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, hcp⟩, Nat.mod_lt _ (by norm_num)⟩
      · have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        unfold isCov at hc
        unfold crossPt cenI cenJ
        simp only [Nat.add_zero] at hc ⊢
        rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
            (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
          simp_all <;> omega
    · rintro ⟨⟨ci, cj⟩, d⟩ hx
      dsimp only
      have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      dsimp only at hp
      have hin := hP ci cj hp
      have hd5 : d < 5 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
      have hc : isCov 0 0 (P0g n) (crossPt ci cj d).1 (crossPt ci cj d).2 = true := by
        have hl : (ci + 2 * cj) % 5 = 0 := by omega
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl | rfl
        · simp only [crossPt, ↓reduceIte]; unfold isCov; simp [hl, hp]
        · simp only [crossPt, (by decide : (1 = 0) = False), ↓reduceIte]
          have hr : (ci + 1 + 2 * cj) % 5 = 1 := by omega
          unfold isCov; simp [hr, hp]
        · simp only [crossPt, (by decide : (4 = 0) = False), (by decide : (4 = 1) = False), ↓reduceIte]
          have hr : (ci - 1 + 2 * cj) % 5 = 4 := by omega
          have heq : ci - 1 + 1 = ci := by omega
          unfold isCov; simp [hr, heq, hp]
        · simp only [crossPt, (by decide : (2 = 0) = False), (by decide : (2 = 1) = False),
            (by decide : (2 = 4) = False), ↓reduceIte]
          have hr : (ci + 2 * (cj + 1)) % 5 = 2 := by omega
          unfold isCov; simp [hr, hp]
        · simp only [crossPt, (by decide : (3 = 0) = False), (by decide : (3 = 1) = False),
            (by decide : (3 = 4) = False), (by decide : (3 = 2) = False), ↓reduceIte]
          have hr : (ci + 2 * (cj - 1)) % 5 = 3 := by omega
          have heq : cj - 1 + 1 = cj := by omega
          unfold isCov; simp [hr, heq, hp]
      exact (g0_cov_eq_Tres hg0_b2 hc).symm
  rw [← hbij, Finset.sum_product]
  have h10' : ∀ c ∈ I_set n (P0g n),
      (∑ d ∈ range 5, Tres 0 0 (crossPt c.1 c.2 d).1 (crossPt c.1 c.2 d).2) = 10 := by
    intro ⟨ci, cj⟩ hc
    have hin := hP ci cj (Finset.mem_filter.mp hc).2
    exact cross_Tres_sum hin.1 hin.2.2.1 (by simpa using hin.2.2.2.2)
  rw [Finset.sum_congr rfl h10', Finset.sum_const, smul_eq_mul]
  omega

theorem isCov_P0g_interior {n i j : ℕ} (hi1 : 5 ≤ i) (hi2 : i + 5 < n)
    (hj1 : 5 ≤ j) (hj2 : j + 5 < n) :
    isCov 0 0 (P0g n) i j = true := by
  unfold isCov P0g
  simp only [Nat.add_zero]
  have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
      (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
    simp [h] <;> omega

theorem U0_card_le {n : ℕ} (hn : 20 ≤ n) :
    (U_set n 0 0 (P0g n)).card ≤ 20 * n := by
  have hP := fun ci cj h => P0g_in (n := n) (ci := ci) (cj := cj) h
  have hsub : Finset.Ico 5 (n - 5) ×ˢ Finset.Ico 5 (n - 5) ⊆ C_set n 0 0 (P0g n) := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Ico] at hi hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, isCov_P0g_interior hi.1 (by omega) hj.1 (by omega)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_product, Nat.card_Ico] at hle
  have htot : (U_set n 0 0 (P0g n)).card + (C_set n 0 0 (P0g n)).card = n ^ 2 := by
    rw [card_C_eq_five_mul_I hP]
    have := card_U_add_five_mul_I hP
    omega
  have hn10 : n - 5 - 5 = n - 10 := by omega
  rw [hn10] at hle
  have hsq : (n - 10) * (n - 10) + 20 * n ≥ n ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  omega

theorem sum_U0_add_bdry_mod5 {n : ℕ} (hn : 0 < n) {g0 : ℕ → ℕ → ℕ}
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5)) :
    ((∑ p ∈ U_set n 0 0 (P0g n), nb n g0 p.1 p.2) + bdry n g0) % 5 = 0 := by
  have hdc := double_count n hn g0
  rw [← Finset.sum_product' (range n) (range n) (fun i j => nb n g0 i j)] at hdc
  have hdisj : Disjoint (U_set n 0 0 (P0g n)) (C_set n 0 0 (P0g n)) := by
    rw [Finset.disjoint_left]
    intro p hpU hpC
    have h1 := (Finset.mem_filter.mp hpU).2
    have h2 := (Finset.mem_filter.mp hpC).2
    rw [h1] at h2; cases h2
  have hunion : U_set n 0 0 (P0g n) ∪ C_set n 0 0 (P0g n) = range n ×ˢ range n := by
    ext p
    simp only [U_set, C_set, Finset.mem_union, Finset.mem_filter]
    cases isCov 0 0 (P0g n) p.1 p.2 <;> simp
  rw [← hunion, Finset.sum_union hdisj] at hdc
  have hC := sum_C_set_mod5 hg0_b2
  omega

theorem tri_add_bdry_mod5 {n u0 b : ℕ}
    (hu : u0 % 5 = (n ^ 2) % 5)
    (hb : b = if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10) :
    (u0 * (u0 - 1) / 2 + b) % 5 = 0 := by
  have h2 : 2 * (u0 * (u0 - 1) / 2) = u0 * (u0 - 1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd u0 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by rw [← two_mul]; ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      simp only [Nat.add_sub_cancel]
      ring
  have htri : (2 * (u0 * (u0 - 1) / 2 + b)) % 5 = 0 := by
    rw [Nat.left_distrib, h2, Nat.add_mod, Nat.mul_mod u0 (u0 - 1) 5]
    have hsq : (n ^ 2) % 5 = ((n % 5) * (n % 5)) % 5 := by rw [pow_two, Nat.mul_mod]
    have hm1 : u0 = 0 ∨ (u0 - 1) % 5 = (u0 % 5 + 4) % 5 := by omega
    have hn5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
      hn | hn | hn | hn | hn
    all_goals
      simp [hn] at hsq hb
      rw [hsq] at hu
      rcases hm1 with rfl | hm
      · simp at hu ⊢ <;> omega
      · rw [hm, hu, hb]
  omega

end A340630Glue
namespace A340630Glue
open Finset OMA.S_oeis_a340630 A340630Lib A340630Rank A340630Gadgets A340630TemplateCerts

def slotEntry (t : Fin 4) (idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (allSlotCenters t).getD idx (0, 0, 0, 0)

def findSlotIdxAux : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | e :: es, dr, dc, acc =>
      if e.2.1 = dr ∧ e.2.2.1 = dc then acc else findSlotIdxAux es dr dc (acc + 1)

def findSlotIdx (t : Fin 4) (dr dc : ℕ) : ℕ :=
  findSlotIdxAux (allSlotCenters t) dr dc 0

def ordLen (t : Fin 4) : ℕ :=
  if t = 0 then 26 else if t = 1 then 25 else 24

theorem slotEntry_mem (t : Fin 4) (idx : Fin 29) :
    slotEntry t idx.val ∈ allSlotCenters t := by
  revert t idx; decide

theorem findSlotIdx_entry (t : Fin 4) (idx : Fin 29) :
    findSlotIdx t (slotEntry t idx.val).2.1 (slotEntry t idx.val).2.2.1 = idx.val := by
  revert t idx; decide

theorem findSlotIdx_of_box_fin (t : Fin 4) (dr dc : Fin 20) :
    decide (6 ≤ dr.val → dr.val ≤ 17 → 4 ≤ dc.val → dc.val ≤ 15 →
      (dr.val + 2 * dc.val) % 5 = 0 →
      findSlotIdx t dr.val dc.val < 29 ∧
      (slotEntry t (findSlotIdx t dr.val dc.val)).2.1 = dr.val ∧
      (slotEntry t (findSlotIdx t dr.val dc.val)).2.2.1 = dc.val) = true := by
  revert t dr dc; decide

theorem findSlotIdx_of_box (t : Fin 4) {dr dc : ℕ}
    (hdr1 : 6 ≤ dr) (hdr2 : dr ≤ 17) (hdc1 : 4 ≤ dc) (hdc2 : dc ≤ 15)
    (hlee : (dr + 2 * dc) % 5 = 0) :
    findSlotIdx t dr dc < 29 ∧
    (slotEntry t (findSlotIdx t dr dc)).2.1 = dr ∧
    (slotEntry t (findSlotIdx t dr dc)).2.2.1 = dc := by
  have h := of_decide_eq_true (findSlotIdx_of_box_fin t ⟨dr, by omega⟩ ⟨dc, by omega⟩)
  exact h hdr1 hdr2 hdc1 hdc2 hlee

theorem slotEntry_roles :
    (∀ idx : Fin 29, idx.val < 26 → (slotEntry 0 idx.val).1 = 0) ∧
    (slotEntry 0 26).1 = 2 ∧ (slotEntry 0 27).1 = 4 ∧ (slotEntry 0 28).1 = 4 ∧
    (∀ idx : Fin 29, idx.val < 25 → (slotEntry 1 idx.val).1 = 0) ∧
    (slotEntry 1 25).1 = 3 ∧ (slotEntry 1 26).1 = 4 ∧ (slotEntry 1 27).1 = 4 ∧ (slotEntry 1 28).1 = 4 ∧
    (∀ idx : Fin 29, idx.val < 24 → (slotEntry 2 idx.val).1 = 0) ∧
    (∀ idx : Fin 29, 24 ≤ idx.val → (slotEntry 2 idx.val).1 = 1) ∧
    (∀ idx : Fin 29, idx.val < 24 → (slotEntry 3 idx.val).1 = 0) ∧
    (∀ idx : Fin 29, 24 ≤ idx.val → (slotEntry 3 idx.val).1 = 4) := by
  decide

/-- Sorted `SU0` properties: first 12 elements are `0..11`, remaining have `≥ 25`, `≤ 19000*n`,
adjacent gap `≥ 15`, and mod-5 defect counts satisfy `(c1 + 2c2 + 3c3 + 4c4) % 5 = 0`! -/
theorem su0_sorted_props {n : ℕ} {SU0 : Finset ℕ}
    (hcard_mod : SU0.card % 5 = (n ^ 2) % 5)
    (hsum_mod : ∀ b, b = (if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10) →
      ((∑ x ∈ SU0, x) + b) % 5 = 0)
    (hbot : ∀ r < 12, r ∈ SU0)
    (hlo : ∀ x ∈ SU0, 12 ≤ x → 25 ≤ x)
    (hhi : ∀ x ∈ SU0, x ≤ 19000 * n)
    (hgap : ∀ x ∈ SU0, ∀ y ∈ SU0, 12 ≤ x → x < y → x + 15 ≤ y) :
    12 ≤ SU0.card ∧
    (let u0 := SU0.card
     let e : Fin u0 ↪o ℕ := SU0.orderEmbOfFin rfl
     let hj : Fin u0 → ℕ := fun j => if j.val < 12 then 0 else (e j + 5 - j.val % 5) % 5
     let D : ℕ → Finset (Fin u0) := fun h => Finset.univ.filter (fun j => 12 ≤ j.val ∧ hj j = h)
     (∀ j : Fin u0, j.val < 12 → e j = j.val) ∧
     (∀ j : Fin u0, 12 ≤ j.val → 25 ≤ e j ∧ e j ≤ 19000 * n) ∧
     (∀ j1 j2 : Fin u0, 12 ≤ j1.val → j1 < j2 → e j1 + 15 ≤ e j2) ∧
     (∀ j : Fin u0, hj j < 5 ∧ (j.val + hj j) % 5 = (e j) % 5) ∧
     ((D 1).card + 2 * (D 2).card + 3 * (D 3).card + 4 * (D 4).card) % 5 = 0) := by
  have hsub12 : range 12 ⊆ SU0 := fun r hr => hbot r (Finset.mem_range.mp hr)
  have hu12 : 12 ≤ SU0.card := by
    have := Finset.card_le_card hsub12
    simpa using this
  refine ⟨hu12, ?_⟩
  set u0 := SU0.card
  set e : Fin u0 ↪o ℕ := SU0.orderEmbOfFin rfl
  set hj : Fin u0 → ℕ := fun j => if j.val < 12 then 0 else (e j + 5 - j.val % 5) % 5
  set D : ℕ → Finset (Fin u0) := fun h => Finset.univ.filter (fun j => 12 ≤ j.val ∧ hj j = h)
  have he_lt12 : ∀ j : Fin u0, j.val < 12 → e j = j.val := by
    intro j hj12
    have hcard_lt := card_filter_lt_orderEmb (S := SU0) j
    have he12 : e j < 12 := by
      by_contra hge
      have hsub : range 12 ⊆ SU0.filter (· < e j) := by
        intro r hr
        exact Finset.mem_filter.mpr ⟨hbot r (Finset.mem_range.mp hr),
          lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, hcard_lt] at hle
      omega
    have hfilt : SU0.filter (· < e j) = range (e j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hbot r (by omega), h⟩⟩
    rw [hfilt, Finset.card_range] at hcard_lt
    exact hcard_lt
  have he_ge12 : ∀ j : Fin u0, 12 ≤ j.val → 25 ≤ e j ∧ e j ≤ 19000 * n := by
    intro j hj12
    have hj_gt11 : (⟨11, by omega⟩ : Fin u0) < j := Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hj12)
    have h11 : e ⟨11, by omega⟩ = 11 := he_lt12 ⟨11, by omega⟩ (show (11 : ℕ) < 12 by norm_num)
    have hgt : 11 < e j := h11 ▸ e.lt_iff_lt.mpr hj_gt11
    have hmem := Finset.orderEmbOfFin_mem SU0 rfl j
    exact ⟨hlo (e j) hmem (by omega), hhi (e j) hmem⟩
  have he_gap : ∀ j1 j2 : Fin u0, 12 ≤ j1.val → j1 < j2 → e j1 + 15 ≤ e j2 := by
    intro j1 j2 hj1 hlt
    have h25 := (he_ge12 j1 hj1).1
    exact hgap (e j1) (Finset.orderEmbOfFin_mem SU0 rfl j1)
      (e j2) (Finset.orderEmbOfFin_mem SU0 rfl j2) (by omega) (e.lt_iff_lt.mpr hlt)
  have hhj_mod : ∀ j : Fin u0, hj j < 5 ∧ (j.val + hj j) % 5 = (e j) % 5 := by
    intro j
    by_cases h12 : j.val < 12
    · have hej := he_lt12 j h12
      simp [hj, h12, hej]
    · have h25 := (he_ge12 j (by omega)).1
      simp only [hj, h12, ↓reduceIte]
      exact ⟨Nat.mod_lt _ (by norm_num), by omega⟩
  refine ⟨he_lt12, he_ge12, he_gap, hhj_mod, ?_⟩
  -- Sum over Fin u0 modulo 5!
  have hsum_SU0 : ∑ x ∈ SU0, x = ∑ j : Fin u0, e j := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ SU0 (rfl : SU0.card = u0)]
    exact Finset.sum_image (fun _ _ _ _ h => e.injective h)
  have hmod_sum : (∑ j : Fin u0, e j) % 5 = (∑ j : Fin u0, (j.val + hj j)) % 5 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := Finset.univ) (f := fun j : Fin u0 => j.val + hj j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact ((hhj_mod j).2).symm
  have hsum_j : ∑ j : Fin u0, j.val = u0 * (u0 - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) u0, Finset.sum_range_id]
  have hsum_hj : ∑ j : Fin u0, hj j =
      (D 1).card + 2 * (D 2).card + 3 * (D 3).card + 4 * (D 4).card := by
    have h0 : ∀ h ∈ ({1, 2, 3, 4} : Finset ℕ),
        ∑ j ∈ D h, hj j = h * (D h).card := by
      intro h _
      have hcongr : ∀ j ∈ D h, hj j = h := fun j hjD => (Finset.mem_filter.mp hjD).2.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hsplit : ∑ j : Fin u0, hj j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin u0 => hj j ≠ 0), hj j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin u0 => hj j ≠ 0)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin u0 => ¬ hj j ≠ 0), hj j = 0 := by
        apply Finset.sum_eq_zero
        intro j hjz
        have := (Finset.mem_filter.mp hjz).2
        omega
      omega
    have hunionD : Finset.univ.filter (fun j : Fin u0 => hj j ≠ 0) =
        D 1 ∪ (D 2 ∪ (D 3 ∪ D 4)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, Finset.mem_union]
      have hlt5 := (hhj_mod j).1
      have hlt12_z : j.val < 12 → hj j = 0 := fun h => by simp [hj, h]
      constructor
      · intro hne
        have h12 : 12 ≤ j.val := by by_contra h; exact hne (hlt12_z (by omega))
        omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
    have hd1 : Disjoint (D 1) (D 2 ∪ (D 3 ∪ D 4)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd2 : Disjoint (D 2) (D 3 ∪ D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd3 : Disjoint (D 3) (D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    rw [hsplit, hunionD, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
      h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide)]
    ring
  let b := if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10
  have h1 := hsum_mod b rfl
  have h2 := tri_add_bdry_mod5 hcard_mod (rfl : b = _)
  rw [hsum_SU0] at h1
  rw [Finset.sum_add_distrib, hsum_j, hsum_hj] at hmod_sum
  dsimp only
  change ((D 1).card + 2 * (D 2).card + 3 * (D 3).card + 4 * (D 4).card) % 5 = 0
  omega

end A340630Glue
namespace A340630Glue
open Finset OMA.S_oeis_a340630 A340630Lib A340630Rank A340630Gadgets A340630TemplateCerts

def slotTmpl (c2 c3 a s : ℕ) : Fin 4 :=
  if s < c2 then 0 else if s < c2 + c3 then 1 else if s < c2 + c3 + a then 2 else 3

def ordMaskSet (c2 c3 a b : ℕ) : Finset ℕ :=
  (range (c2 + c3 + a + b)).biUnion (fun s =>
    (range (ordLen (slotTmpl c2 c3 a s))).image (fun idx => 29 * s + idx))

theorem ordMaskSet_lt {c2 c3 a b m : ℕ} (hm : m ∈ ordMaskSet c2 c3 a b) :
    m < 29 * (c2 + c3 + a + b) := by
  simp only [ordMaskSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hm
  obtain ⟨s, hs, idx, hidx, rfl⟩ := hm
  have h29 : ordLen (slotTmpl c2 c3 a s) ≤ 26 := by
    unfold ordLen; split_ifs <;> omega
  omega

theorem ordMaskSet_card (c2 c3 a b : ℕ) :
    (ordMaskSet c2 c3 a b).card = 26 * c2 + 25 * c3 + 24 * a + 24 * b := by
  unfold ordMaskSet
  have hdisj : ((range (c2 + c3 + a + b)) : Set ℕ).PairwiseDisjoint
      (fun s => (range (ordLen (slotTmpl c2 c3 a s))).image (fun idx => 29 * s + idx)) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [Finset.mem_image, Finset.mem_range] at hm₁ hm₂
    obtain ⟨i₁, hi₁, rfl⟩ := hm₁
    obtain ⟨i₂, hi₂, heq⟩ := hm₂
    have l₁ : ordLen (slotTmpl c2 c3 a s₁) ≤ 26 := by unfold ordLen; split_ifs <;> omega
    have l₂ : ordLen (slotTmpl c2 c3 a s₂) ≤ 26 := by unfold ordLen; split_ifs <;> omega
    omega
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ s ∈ range (c2 + c3 + a + b),
      ((range (ordLen (slotTmpl c2 c3 a s))).image (fun idx => 29 * s + idx)).card =
        ordLen (slotTmpl c2 c3 a s) := by
    intro s _
    rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]
  rw [Finset.sum_congr rfl hterm]
  have hp1 : range (c2 + c3 + a + b) =
      Ico 0 c2 ∪ (Ico c2 (c2 + c3) ∪ (Ico (c2 + c3) (c2 + c3 + a) ∪
        Ico (c2 + c3 + a) (c2 + c3 + a + b))) := by
    ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have d1 : Disjoint (Ico 0 c2) (Ico c2 (c2 + c3) ∪ (Ico (c2 + c3) (c2 + c3 + a) ∪
      Ico (c2 + c3 + a) (c2 + c3 + a + b))) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_Ico, Finset.mem_union] at h1 h2; omega
  have d2 : Disjoint (Ico c2 (c2 + c3)) (Ico (c2 + c3) (c2 + c3 + a) ∪
      Ico (c2 + c3 + a) (c2 + c3 + a + b)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_Ico, Finset.mem_union] at h1 h2; omega
  have d3 : Disjoint (Ico (c2 + c3) (c2 + c3 + a))
      (Ico (c2 + c3 + a) (c2 + c3 + a + b)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hp1, Finset.sum_union d1, Finset.sum_union d2, Finset.sum_union d3]
  have s1 : ∑ s ∈ Ico 0 c2, ordLen (slotTmpl c2 c3 a s) = 26 * c2 := by
    have hc : ∀ s ∈ Ico 0 c2, ordLen (slotTmpl c2 c3 a s) = 26 := by
      intro s hs; rw [Finset.mem_Ico] at hs; unfold slotTmpl; rw [if_pos hs.2]; decide
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]; omega
  have s2 : ∑ s ∈ Ico c2 (c2 + c3), ordLen (slotTmpl c2 c3 a s) = 25 * c3 := by
    have hc : ∀ s ∈ Ico c2 (c2 + c3), ordLen (slotTmpl c2 c3 a s) = 25 := by
      intro s hs; rw [Finset.mem_Ico] at hs; unfold slotTmpl
      rw [if_neg (by omega), if_pos hs.2]; decide
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : c2 + c3 - c2 = c3 := by omega
    rw [this]; omega
  have s3 : ∑ s ∈ Ico (c2 + c3) (c2 + c3 + a), ordLen (slotTmpl c2 c3 a s) = 24 * a := by
    have hc : ∀ s ∈ Ico (c2 + c3) (c2 + c3 + a), ordLen (slotTmpl c2 c3 a s) = 24 := by
      intro s hs; rw [Finset.mem_Ico] at hs; unfold slotTmpl
      rw [if_neg (by omega), if_neg (by omega), if_pos hs.2]; decide
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : c2 + c3 + a - (c2 + c3) = a := by omega
    rw [this]; omega
  have s4 : ∑ s ∈ Ico (c2 + c3 + a) (c2 + c3 + a + b), ordLen (slotTmpl c2 c3 a s) = 24 * b := by
    have hc : ∀ s ∈ Ico (c2 + c3 + a) (c2 + c3 + a + b), ordLen (slotTmpl c2 c3 a s) = 24 := by
      intro s hs; rw [Finset.mem_Ico] at hs; unfold slotTmpl
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; decide
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : c2 + c3 + a + b - (c2 + c3 + a) = b := by omega
    rw [this]; omega
  rw [s1, s2, s3, s4]
  omega

/-- 4-stage spectrum set `S_all = S_bot ∪ S_frame ∪ S_pair ∪ S_ord`:
proves upper bound, exact cardinality, and `(S_all.filter (· < x)).card % 5 = x % 5`! -/
def segOf {u0 : ℕ} (e : Fin u0 ↪o ℕ) (hj : Fin u0 → ℕ) (j : Fin u0) : Finset ℕ :=
  if hj j = 0 then Ico (e j) (e j + 1) else Ico (e j - hj j) (e j - hj j + 6)

theorem su_four_piece_props {u0 : ℕ} (M_hi surplus tot : ℕ) (hu12 : 13 ≤ u0)
    (e : Fin u0 ↪o ℕ) (hj : Fin u0 → ℕ) (ordMask : Finset ℕ)
    (_he_lt12 : ∀ j : Fin u0, j.val < 12 → e j = j.val)
    (he_ge12 : ∀ j : Fin u0, 12 ≤ j.val → 25 ≤ e j ∧ e j ≤ M_hi)
    (he_gap : ∀ j1 j2 : Fin u0, 12 ≤ j1.val → j1 < j2 → e j1 + 15 ≤ e j2)
    (hhj_mod : ∀ j : Fin u0, hj j < 5 ∧ (j.val + hj j) % 5 = (e j) % 5)
    (hord_lt : ∀ m ∈ ordMask, m < 29 * tot) :
    let jL : Fin u0 := ⟨u0 - 1, by omega⟩
    let r_last := if hj jL = 0 then e jL + 1 else e jL - hj jL + 6
    let cur_pair := r_last + 10
    let cur_ord := cur_pair + 10 * surplus
    let F12 := Finset.univ.filter (fun j : Fin u0 => 12 ≤ j.val)
    let S_bot := range 12
    let S_frame := F12.biUnion (segOf e hj)
    let S_pair := (range surplus).biUnion (fun q => Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10))
    let S_ord := ordMask.biUnion (fun m => Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5))
    let S_all := S_bot ∪ (S_frame ∪ (S_pair ∪ S_ord))
    let D := fun h => Finset.univ.filter (fun j : Fin u0 => 12 ≤ j.val ∧ hj j = h)
    (∀ x ∈ S_all, x < M_hi + 16 + 10 * surplus + 145 * tot) ∧
    S_all.card = u0 + 5 * ((D 1).card + (D 2).card + (D 3).card + (D 4).card) +
      10 * surplus + 5 * ordMask.card ∧
    (∀ x ∈ S_all, (S_all.filter (· < x)).card % 5 = x % 5) := by
  dsimp only
  set jL : Fin u0 := ⟨u0 - 1, by omega⟩
  set r_last := if hj jL = 0 then e jL + 1 else e jL - hj jL + 6
  set cur_pair := r_last + 10
  set cur_ord := cur_pair + 10 * surplus
  set F12 := Finset.univ.filter (fun j : Fin u0 => 12 ≤ j.val)
  set S_bot := range 12
  set S_frame := F12.biUnion (segOf e hj)
  set S_pair := (range surplus).biUnion (fun q => Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10))
  set S_ord := ordMask.biUnion (fun m => Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5))
  set S_all := S_bot ∪ (S_frame ∪ (S_pair ∪ S_ord))
  set D := fun h => Finset.univ.filter (fun j : Fin u0 => 12 ≤ j.val ∧ hj j = h)
  have hjL12 : 12 ≤ jL.val := show 12 ≤ u0 - 1 by omega
  have hr_last_lb : 25 ≤ r_last := by
    have h25 := (he_ge12 jL hjL12).1
    have hhL := (hhj_mod jL).1
    dsimp only [r_last]; split_ifs <;> omega
  have hcp_eq : cur_pair = r_last + 10 := rfl
  have hco_eq : cur_ord = cur_pair + 10 * surplus := rfl
  have hS_bot_card : S_bot.card = 12 := Finset.card_range 12
  have hseg_bounds : ∀ j : Fin u0, 12 ≤ j.val → ∀ y ∈ segOf e hj j, 21 ≤ y ∧ y < r_last := by
    intro j hj12 y hy
    have h25 := he_ge12 j hj12
    have hh5 := (hhj_mod j).1
    have hle_jL : j ≤ jL := Fin.le_def.mpr (show j.val ≤ u0 - 1 by omega)
    rcases eq_or_lt_of_le hle_jL with rfl | hlt
    · unfold segOf at hy; simp only [r_last]
      split_ifs at hy ⊢ <;> (rw [Finset.mem_Ico] at hy; omega)
    · have hgap := he_gap j jL hj12 hlt
      have hhL := (hhj_mod jL).1
      unfold segOf at hy; simp only [r_last]
      split_ifs at hy ⊢ <;> (rw [Finset.mem_Ico] at hy; omega)
  have hseg_order : ∀ j1 j2 : Fin u0, 12 ≤ j1.val → j1 < j2 →
      ∀ y1 ∈ segOf e hj j1, ∀ y2 ∈ segOf e hj j2, y1 < y2 := by
    intro j1 j2 hj12 hlt y1 hy1 y2 hy2
    have hgap := he_gap j1 j2 hj12 hlt
    have hj2_12 : 12 ≤ j2.val := by have := Fin.lt_def.mp hlt; omega
    have h25_1 := (he_ge12 j1 hj12).1
    have h25_2 := (he_ge12 j2 hj2_12).1
    have hh1 := (hhj_mod j1).1
    have hh2 := (hhj_mod j2).1
    unfold segOf at hy1 hy2
    split_ifs at hy1 hy2 <;> (rw [Finset.mem_Ico] at hy1 hy2; omega)
  have hr_last_hi : r_last ≤ M_hi + 6 := by
    have := (he_ge12 jL hjL12).2
    simp only [r_last]; split_ifs <;> omega
  have hr_last_mod : r_last % 5 = u0 % 5 := by
    have hm := (hhj_mod jL).2
    have h25 := (he_ge12 jL hjL12).1
    have hhL := (hhj_mod jL).1
    have hjLv : jL.val = u0 - 1 := rfl
    rw [hjLv] at hm
    simp only [r_last]
    split_ifs with hz
    · rw [hz] at hm; omega
    · omega
  -- Range bounds on the 4 stages:
  have hb_bot : ∀ y ∈ S_bot, y < 12 := fun y hy => Finset.mem_range.mp hy
  have hb_frame : ∀ y ∈ S_frame, 21 ≤ y ∧ y < r_last := by
    intro y hy
    obtain ⟨j, hjF, hyj⟩ := Finset.mem_biUnion.mp hy
    exact hseg_bounds j (Finset.mem_filter.mp hjF).2 y hyj
  have hb_pair : ∀ y ∈ S_pair, cur_pair ≤ y ∧ y < cur_ord := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp hy
    rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hyq
    exact ⟨by omega, by omega⟩
  have hb_ord : ∀ y ∈ S_ord, cur_ord ≤ y ∧ y < cur_ord + 145 * tot := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp hy
    have hmlt := hord_lt m hm
    rw [Finset.mem_Ico] at hym
    exact ⟨by omega, by omega⟩
  -- Pairwise disjointness of the 4 stages:
  have d_bot_rest : Disjoint S_bot (S_frame ∪ (S_pair ∪ S_ord)) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    have := hb_bot y hy1
    rcases Finset.mem_union.mp hy2 with hf | hp_o
    · have := (hb_frame y hf).1; omega
    · rcases Finset.mem_union.mp hp_o with hp | ho
      · have := (hb_pair y hp).1; omega
      · have := (hb_ord y ho).1; omega
  have d_frame_rest : Disjoint S_frame (S_pair ∪ S_ord) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    have := (hb_frame y hy1).2
    rcases Finset.mem_union.mp hy2 with hp | ho
    · have := (hb_pair y hp).1; omega
    · have := (hb_ord y ho).1; omega
  have d_pair_ord : Disjoint S_pair S_ord := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    have := (hb_pair y hy1).2
    have := (hb_ord y hy2).1
    omega
  -- Fiberwise disjointness inside S_frame, S_pair, S_ord:
  have d_seg : ∀ (A : Finset (Fin u0)), A ⊆ F12 → (A : Set (Fin u0)).PairwiseDisjoint (segOf e hj) := by
    intro A hA j1 hj1 j2 hj2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · have := hseg_order j1 j2 (Finset.mem_filter.mp (hA hj1)).2 hlt y hy1 y hy2; omega
    · exact hne rfl
    · have := hseg_order j2 j1 (Finset.mem_filter.mp (hA hj2)).2 hgt y hy2 y hy1; omega
  have d_pair_fib : ∀ (Q : Finset ℕ), (Q : Set ℕ).PairwiseDisjoint
      (fun q => Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10)) := by
    intro Q q1 _ q2 _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro y hy1 hy2
    rw [Finset.mem_Ico] at hy1 hy2; omega
  have d_ord_fib : ∀ (M : Finset ℕ), (M : Set ℕ).PairwiseDisjoint
      (fun m => Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5)) := by
    intro M m1 _ m2 _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro y hy1 hy2
    rw [Finset.mem_Ico] at hy1 hy2; omega
  have hseg_card : ∀ j : Fin u0, 12 ≤ j.val →
      (segOf e hj j).card = if hj j = 0 then 1 else 6 := by
    intro j hj12
    have h25 := (he_ge12 j hj12).1
    have hh5 := (hhj_mod j).1
    unfold segOf
    split_ifs <;> (rw [Nat.card_Ico]; omega)
  have hF12_card : F12.card = u0 - 12 := by
    have hbij : F12.card = (Ico 12 u0).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hjF; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hjF).2, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hS_frame_card : S_frame.card = (u0 - 12) +
      5 * ((D 1).card + (D 2).card + (D 3).card + (D 4).card) := by
    rw [Finset.card_biUnion (d_seg F12 Subset.rfl)]
    have hcongr : ∀ j ∈ F12, (segOf e hj j).card = 1 + (if hj j = 0 then 0 else 5) := by
      intro j hjF
      rw [hseg_card j (Finset.mem_filter.mp hjF).2]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.mul_one, hF12_card]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not F12 (fun j => hj j ≠ 0)]
    have hz : ∑ j ∈ F12.filter (fun j => ¬ hj j ≠ 0), (if hj j = 0 then 0 else 5) = 0 := by
      apply Finset.sum_eq_zero; intro j hjz; have := (Finset.mem_filter.mp hjz).2; simp_all
    have hnz : ∀ j ∈ F12.filter (fun j => hj j ≠ 0), (if hj j = 0 then 0 else 5) = 5 := by
      intro j hjz; have := (Finset.mem_filter.mp hjz).2; simp [this]
    rw [hz, add_zero, Finset.sum_congr rfl hnz, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    have hunionD : F12.filter (fun j => hj j ≠ 0) = D 1 ∪ (D 2 ∪ (D 3 ∪ D 4)) := by
      ext j; simp only [F12, D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := (hhj_mod j).1
      omega
    have hd1 : Disjoint (D 1) (D 2 ∪ (D 3 ∪ D 4)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd2 : Disjoint (D 2) (D 3 ∪ D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd3 : Disjoint (D 3) (D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    rw [hunionD, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3]
    omega
  have hS_pair_card : S_pair.card = 10 * surplus := by
    rw [Finset.card_biUnion (d_pair_fib _)]
    have hc : ∀ q ∈ range surplus, (Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10)).card = 10 :=
      fun _ _ => by rw [Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hS_ord_card : S_ord.card = 5 * ordMask.card := by
    rw [Finset.card_biUnion (d_ord_fib _)]
    have hc : ∀ m ∈ ordMask, (Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5)).card = 5 :=
      fun _ _ => by rw [Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Upper bound
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := hb_bot x h1; omega
    · rcases Finset.mem_union.mp h2 with h2 | h3
      · have := (hb_frame x h2).2; omega
      · rcases Finset.mem_union.mp h3 with h3 | h4
        · have := (hb_pair x h3).2; omega
        · have := (hb_ord x h4).2; omega
  · -- (b) Exact cardinality
    rw [Finset.card_union_of_disjoint d_bot_rest, Finset.card_union_of_disjoint d_frame_rest,
      Finset.card_union_of_disjoint d_pair_ord, hS_bot_card, hS_frame_card,
      hS_pair_card, hS_ord_card]
    dsimp only [D]
    omega
  · -- (c) Exact rank mod 5
    intro x hx
    rcases Finset.mem_union.mp hx with hx_bot | hx_rest
    · have hfilt : S_all.filter (· < x) = range x := by
        ext y; simp only [S_all, S_bot, Finset.mem_filter, Finset.mem_union, Finset.mem_range]
        have hx12 := hb_bot x hx_bot
        constructor
        · rintro ⟨_, hyx⟩; exact hyx
        · intro hyx; exact ⟨Or.inl (by omega), hyx⟩
      rw [hfilt, Finset.card_range]
    · rcases Finset.mem_union.mp hx_rest with hx_frame | hx_po
      · obtain ⟨j₀, hj₀F, hxj₀⟩ := Finset.mem_biUnion.mp hx_frame
        have hj₀12 : 12 ≤ j₀.val := (Finset.mem_filter.mp hj₀F).2
        let Flt := F12.filter (· < j₀)
        let C₀ := (segOf e hj j₀).filter (· < x)
        have hpart : S_all.filter (· < x) = S_bot ∪ (Flt.biUnion (segOf e hj) ∪ C₀) := by
          ext y
          simp only [S_all, S_frame, Flt, C₀, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
          have hxr := (hseg_bounds j₀ hj₀12 x hxj₀)
          constructor
          · rintro ⟨hyS, hyx⟩
            rcases hyS with hb | ⟨j, hjF, hyj⟩ | hp | ho
            · exact Or.inl hb
            · rcases lt_trichotomy j j₀ with hlt | rfl | hgt
              · exact Or.inr (Or.inl ⟨j, ⟨hjF, hlt⟩, hyj⟩)
              · exact Or.inr (Or.inr ⟨hyj, hyx⟩)
              · have := hseg_order j₀ j hj₀12 hgt x hxj₀ y hyj; omega
            · have := (hb_pair y hp).1; omega
            · have := (hb_ord y ho).1; omega
          · rintro (hb | ⟨j, ⟨hjF, hlt⟩, hyj⟩ | ⟨hyj₀, hyx⟩)
            · have := hb_bot y hb; exact ⟨Or.inl hb, by omega⟩
            · exact ⟨Or.inr (Or.inl ⟨j, hjF, hyj⟩),
                hseg_order j j₀ (Finset.mem_filter.mp hjF).2 hlt y hyj x hxj₀⟩
            · exact ⟨Or.inr (Or.inl ⟨j₀, hj₀F, hyj₀⟩), hyx⟩
        have dA : Disjoint S_bot (Flt.biUnion (segOf e hj) ∪ C₀) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          have := hb_bot y hy1
          rcases Finset.mem_union.mp hy2 with h1 | h2
          · obtain ⟨j, hjF, hyj⟩ := Finset.mem_biUnion.mp h1
            have := (hseg_bounds j (Finset.mem_filter.mp (Finset.mem_filter.mp hjF).1).2 y hyj).1
            omega
          · have := (hseg_bounds j₀ hj₀12 y (Finset.mem_filter.mp h2).1).1; omega
        have dB : Disjoint (Flt.biUnion (segOf e hj)) C₀ := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          obtain ⟨j, hjF, hyj⟩ := Finset.mem_biUnion.mp hy1
          obtain ⟨hjF12, hlt⟩ := Finset.mem_filter.mp hjF
          have := hseg_order j j₀ (Finset.mem_filter.mp hjF12).2 hlt y hyj y (Finset.mem_filter.mp hy2).1
          omega
        have hFlt_mod : (Flt.biUnion (segOf e hj)).card % 5 = (j₀.val - 12) % 5 := by
          rw [Finset.card_biUnion (d_seg Flt (Finset.filter_subset _ _)), Finset.sum_nat_mod]
          have h1mod : ∀ j ∈ Flt, (segOf e hj j).card % 5 = 1 := by
            intro j hjF
            rw [hseg_card j (Finset.mem_filter.mp (Finset.mem_filter.mp hjF).1).2]
            split_ifs <;> rfl
          rw [Finset.sum_congr rfl h1mod, Finset.sum_const, smul_eq_mul, Nat.mul_one]
          have hbij : Flt.card = (Ico 12 j₀.val).card := by
            apply Finset.card_bij (fun j _ => j.val)
            · intro j hjF
              obtain ⟨hjF12, hlt⟩ := Finset.mem_filter.mp hjF
              exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hjF12).2, hlt⟩
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro k hk; rw [Finset.mem_Ico] at hk
              refine ⟨⟨k, lt_trans hk.2 j₀.isLt⟩, ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, hk.2⟩
          rw [hbij, Nat.card_Ico]
        have hC₀_mod : (12 + (j₀.val - 12) + C₀.card) % 5 = x % 5 := by
          have h25 := (he_ge12 j₀ hj₀12).1
          have hhm := hhj_mod j₀
          simp only [C₀, segOf] at hxj₀ ⊢
          split_ifs at hxj₀ with hz
          · simp only [hz, ↓reduceIte]
            rw [Finset.mem_Ico] at hxj₀
            have heq : (Ico (e j₀) (e j₀ + 1)).filter (· < x) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
              omega
            rw [heq, Finset.card_empty]; rw [hz] at hhm; omega
          · simp only [hz, ↓reduceIte]
            rw [Finset.mem_Ico] at hxj₀
            have heq : (Ico (e j₀ - hj j₀) (e j₀ - hj j₀ + 6)).filter (· < x) =
                Ico (e j₀ - hj j₀) x := by
              ext y; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
            rw [heq, Nat.card_Ico]; omega
        rw [hpart, Finset.card_union_of_disjoint dA, Finset.card_union_of_disjoint dB,
          hS_bot_card]
        omega
      · rcases Finset.mem_union.mp hx_po with hx_pair | hx_ord
        · obtain ⟨q₀, hq₀, hxq₀⟩ := Finset.mem_biUnion.mp hx_pair
          rw [Finset.mem_range] at hq₀; rw [Finset.mem_Ico] at hxq₀
          let P_lt := (range q₀).biUnion (fun q => Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10))
          let P_cur := Ico (cur_pair + 10 * q₀) x
          have hpart : S_all.filter (· < x) = (S_bot ∪ S_frame) ∪ (P_lt ∪ P_cur) := by
            ext y
            simp only [S_all, P_lt, P_cur, Finset.mem_filter, Finset.mem_union,
              Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨hyS, hyx⟩
              rcases hyS with hb | hf | hp | ho
              · exact Or.inl (Or.inl hb)
              · exact Or.inl (Or.inr hf)
              · obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp hp
                rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hyq
                rcases lt_trichotomy q q₀ with hlt | rfl | hgt
                · exact Or.inr (Or.inl ⟨q, hlt, hyq⟩)
                · exact Or.inr (Or.inr ⟨hyq.1, hyx⟩)
                · omega
              · have := (hb_ord y ho).1; omega
            · rintro ((hb | hf) | ⟨q, hlt, hyq⟩ | hyc)
              · have := hb_bot y hb; exact ⟨Or.inl hb, by omega⟩
              · have := (hb_frame y hf).2; exact ⟨Or.inr (Or.inl hf), by omega⟩
              · exact ⟨Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr
                  ⟨q, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr hyq⟩))), by omega⟩
              · exact ⟨Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr
                  ⟨q₀, Finset.mem_range.mpr hq₀, Finset.mem_Ico.mpr ⟨hyc.1, by omega⟩⟩))), hyc.2⟩
          have d1 : Disjoint (S_bot ∪ S_frame) (P_lt ∪ P_cur) := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have hlt_r : y < r_last := by
              rcases Finset.mem_union.mp hy1 with hb | hf
              · have := hb_bot y hb; omega
              · exact (hb_frame y hf).2
            rcases Finset.mem_union.mp hy2 with h1 | h2
            · obtain ⟨q, _, hyq⟩ := Finset.mem_biUnion.mp h1; rw [Finset.mem_Ico] at hyq; omega
            · rw [Finset.mem_Ico] at h2; omega
          have d2 : Disjoint P_lt P_cur := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp hy1
            rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hyq hy2; omega
          have d_bf : Disjoint S_bot S_frame := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have := hb_bot y hy1; have := (hb_frame y hy2).1; omega
          have hPlt_card : P_lt.card = 10 * q₀ := by
            rw [Finset.card_biUnion (d_pair_fib _)]
            have hc : ∀ q ∈ range q₀, (Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10)).card = 10 :=
              fun _ _ => by rw [Nat.card_Ico]; omega
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
          rw [hpart, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d_bf,
            Finset.card_union_of_disjoint d2, hS_bot_card, hS_frame_card, hPlt_card,
            Nat.card_Ico]
          omega
        · obtain ⟨m₀, hm₀, hxm₀⟩ := Finset.mem_biUnion.mp hx_ord
          rw [Finset.mem_Ico] at hxm₀
          let M_lt := (ordMask.filter (· < m₀)).biUnion (fun m => Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5))
          let M_cur := Ico (cur_ord + 5 * m₀) x
          have hpart : S_all.filter (· < x) =
              (S_bot ∪ (S_frame ∪ S_pair)) ∪ (M_lt ∪ M_cur) := by
            ext y
            simp only [S_all, M_lt, M_cur, Finset.mem_filter, Finset.mem_union,
              Finset.mem_biUnion, Finset.mem_Ico]
            constructor
            · rintro ⟨hyS, hyx⟩
              rcases hyS with hb | hf | hp | ho
              · exact Or.inl (Or.inl hb)
              · exact Or.inl (Or.inr (Or.inl hf))
              · exact Or.inl (Or.inr (Or.inr hp))
              · obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp ho
                rw [Finset.mem_Ico] at hym
                rcases lt_trichotomy m m₀ with hlt | rfl | hgt
                · exact Or.inr (Or.inl ⟨m, ⟨hm, hlt⟩, hym⟩)
                · exact Or.inr (Or.inr ⟨hym.1, hyx⟩)
                · omega
            · rintro ((hb | hf | hp) | ⟨m, ⟨hm, hlt⟩, hym⟩ | hyc)
              · have := hb_bot y hb; exact ⟨Or.inl hb, by omega⟩
              · have := (hb_frame y hf).2; exact ⟨Or.inr (Or.inl hf), by omega⟩
              · have := (hb_pair y hp).2; exact ⟨Or.inr (Or.inr (Or.inl hp)), by omega⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Finset.mem_biUnion.mpr
                  ⟨m, hm, Finset.mem_Ico.mpr hym⟩))), by omega⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Finset.mem_biUnion.mpr
                  ⟨m₀, hm₀, Finset.mem_Ico.mpr ⟨hyc.1, by omega⟩⟩))), hyc.2⟩
          have d1 : Disjoint (S_bot ∪ (S_frame ∪ S_pair)) (M_lt ∪ M_cur) := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have hlt_c : y < cur_ord := by
              rcases Finset.mem_union.mp hy1 with hb | hfp
              · have := hb_bot y hb; omega
              · rcases Finset.mem_union.mp hfp with hf | hp
                · have := (hb_frame y hf).2; omega
                · exact (hb_pair y hp).2
            rcases Finset.mem_union.mp hy2 with h1 | h2
            · obtain ⟨m, _, hym⟩ := Finset.mem_biUnion.mp h1; rw [Finset.mem_Ico] at hym; omega
            · rw [Finset.mem_Ico] at h2; omega
          have d2 : Disjoint M_lt M_cur := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp hy1
            obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hm
            rw [Finset.mem_Ico] at hym hy2; omega
          have d_bfp1 : Disjoint S_bot (S_frame ∪ S_pair) := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have := hb_bot y hy1
            rcases Finset.mem_union.mp hy2 with hf | hp
            · have := (hb_frame y hf).1; omega
            · have := (hb_pair y hp).1; omega
          have d_fp : Disjoint S_frame S_pair := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have := (hb_frame y hy1).2; have := (hb_pair y hy2).1; omega
          have hMlt_card : M_lt.card = 5 * (ordMask.filter (· < m₀)).card := by
            rw [Finset.card_biUnion (d_ord_fib _)]
            have hc : ∀ m ∈ ordMask.filter (· < m₀),
                (Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5)).card = 5 :=
              fun _ _ => by rw [Nat.card_Ico]; omega
            rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          rw [hpart, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d_bfp1,
            Finset.card_union_of_disjoint d_fp, Finset.card_union_of_disjoint d2,
            hS_bot_card, hS_frame_card, hS_pair_card, hMlt_card, Nat.card_Ico]
          omega

end A340630Glue
namespace A340630Glue
open Finset OMA.S_oeis_a340630 A340630Lib A340630Rank A340630Gadgets A340630TemplateCerts

theorem lee_dist_ge_three_zero {a b c d : ℕ}
    (h1 : (a + 2 * b) % 5 = 0) (h2 : (c + 2 * d) % 5 = 0) (hne : ¬ (a = c ∧ b = d)) :
    3 ≤ Nat.dist a c + Nat.dist b d := by
  by_contra hlt
  unfold Nat.dist at hlt
  rcases Nat.le_total a c with hac | hac <;> rcases Nat.le_total b d with hbd | hbd <;>
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hac
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hbd
    subst hk hm
    have hk2 : k ≤ 2 := by omega
    have hm2 : m ≤ 2 := by omega
    interval_cases k <;> interval_cases m <;> omega

theorem slot_sep {x y q r q' r' dx dy ex ey : ℕ}
    (hx : x = 5 + 15 * q' + dx) (hy : y = 5 + 15 * r' + dy)
    (h1 : 6 ≤ dx) (h2 : dx ≤ 17) (h3 : 4 ≤ dy) (h4 : dy ≤ 15)
    (h5 : 6 ≤ ex) (h6 : ex ≤ 17) (h7 : 4 ≤ ey) (h8 : ey ≤ 15)
    (hd : Nat.dist x (5 + 15 * q + ex) + Nat.dist y (5 + 15 * r + ey) ≤ 2) :
    q' = q ∧ r' = r := by
  unfold Nat.dist at hd
  constructor
  · rcases lt_trichotomy q' q with h | h | h
    · omega
    · exact h
    · omega
  · rcases lt_trichotomy r' r with h | h | h
    · omega
    · exact h
    · omega

/-! #### Slot geometry: all slot data are top-level definitions so that the
huge frame/rank data never leaks into the geometric arguments. -/

def siOf (W s : ℕ) : ℕ := 5 + 15 * (s / W)
def sjOf (W s : ℕ) : ℕ := 5 + 15 * (s % W)
def slotOf (W x y : ℕ) : ℕ := ((x - 11) / 15) * W + ((y - 9) / 15)

def inSlotBoxOf (W tot x y : ℕ) : Bool :=
  decide (11 ≤ x ∧ 9 ≤ y ∧ (x - 11) % 15 < 12 ∧ (y - 9) % 15 < 12 ∧
    (x - 11) / 15 < W ∧ (y - 9) / 15 < W ∧ slotOf W x y < tot)

def gFOf (W tot c2 c3 a : ℕ) (sh : ℕ → ℕ → ℕ) (g0 : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  if inSlotBoxOf W tot x y = true then
    localPatch (slotTmpl c2 c3 a (slotOf W x y)) (6 + (x - 11) % 15) (4 + (y - 9) % 15) +
      (if ((6 + (x - 11) % 15) + 2 * (4 + (y - 9) % 15)) % 5 = 0 then
        sh (slotOf W x y)
          (findSlotIdx (slotTmpl c2 c3 a (slotOf W x y)) (6 + (x - 11) % 15) (4 + (y - 9) % 15))
      else 0)
  else g0 x y

def POf (n W tot ci cj : ℕ) : Bool := P0g n ci cj && !(inSlotBoxOf W tot ci cj)

theorem siOf_mod5 (W s : ℕ) : siOf W s % 5 = 0 := by unfold siOf; omega
theorem sjOf_mod5 (W s : ℕ) : sjOf W s % 5 = 0 := by unfold sjOf; omega

theorem siOf_le {n W tot s : ℕ} (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) (hs : s < tot) :
    5 ≤ siOf W s ∧ siOf W s + 50 ≤ n ∧ 5 ≤ sjOf W s ∧ sjOf W s + 50 ≤ n := by
  have hsr : s / W < W := (Nat.div_lt_iff_lt_mul hW_pos).mpr (lt_of_lt_of_le hs htot_WW)
  have hsc : s % W < W := Nat.mod_lt s hW_pos
  have hW15 : 15 * W ≤ n - 40 := by omega
  unfold siOf sjOf
  omega

theorem slot_enc {W tot : ℕ} (hW_pos : 0 < W) (htot_WW : tot ≤ W * W) :
    ∀ s < tot, ∀ dr dc, 6 ≤ dr → dr ≤ 17 → 4 ≤ dc → dc ≤ 15 →
      inSlotBoxOf W tot (siOf W s + dr) (sjOf W s + dc) = true ∧
      slotOf W (siOf W s + dr) (sjOf W s + dc) = s ∧
      6 + (siOf W s + dr - 11) % 15 = dr ∧
      4 + (sjOf W s + dc - 9) % 15 = dc := by
  intro s hs dr dc hdr1 hdr2 hdc1 hdc2
  have hsr : s / W < W := (Nat.div_lt_iff_lt_mul hW_pos).mpr (lt_of_lt_of_le hs htot_WW)
  have hsc : s % W < W := Nat.mod_lt s hW_pos
  have ex : siOf W s + dr - 11 = (s / W) * 15 + (dr - 6) := by unfold siOf; omega
  have ey : sjOf W s + dc - 9 = (s % W) * 15 + (dc - 4) := by unfold sjOf; omega
  have dx := decode_lin (K := 15) (a := s / W) (b := dr - 6) (by omega)
  have dy := decode_lin (K := 15) (a := s % W) (b := dc - 4) (by omega)
  rw [← ex] at dx
  rw [← ey] at dy
  have hs_eq : (s / W) * W + s % W = s := by
    have := Nat.div_add_mod s W
    rw [Nat.mul_comm] at this
    exact this
  have hslot : slotOf W (siOf W s + dr) (sjOf W s + dc) = s := by
    unfold slotOf; rw [dx.1, dy.1, hs_eq]
  refine ⟨?_, hslot, by omega, by omega⟩
  unfold inSlotBoxOf
  rw [hslot]
  simp only [decide_eq_true_eq, dx.1, dx.2, dy.1, dy.2]
  unfold siOf sjOf
  exact ⟨by omega, by omega, by omega, by omega, hsr, hsc, hs⟩

theorem slot_dec {n W tot x y : ℕ} (hW : W = (n - 40) / 15)
    (hbox : inSlotBoxOf W tot x y = true) :
    slotOf W x y < tot ∧ 6 ≤ 6 + (x - 11) % 15 ∧ 6 + (x - 11) % 15 ≤ 17 ∧
    4 ≤ 4 + (y - 9) % 15 ∧ 4 + (y - 9) % 15 ≤ 15 ∧
    x = siOf W (slotOf W x y) + (6 + (x - 11) % 15) ∧
    y = sjOf W (slotOf W x y) + (4 + (y - 9) % 15) ∧
    5 ≤ siOf W (slotOf W x y) ∧ siOf W (slotOf W x y) + 50 ≤ n ∧
    5 ≤ sjOf W (slotOf W x y) ∧ sjOf W (slotOf W x y) + 50 ≤ n := by
  unfold inSlotBoxOf at hbox
  simp only [decide_eq_true_eq] at hbox
  obtain ⟨hx11, hy9, hxm, hym, hxd, hyd, hst⟩ := hbox
  have ds := decode_lin (K := W) (a := (x - 11) / 15) (b := (y - 9) / 15) hyd
  have hW15 : 15 * W ≤ n - 40 := by omega
  have e1 : slotOf W x y / W = (x - 11) / 15 := by unfold slotOf; exact ds.1
  have e2 : slotOf W x y % W = (y - 9) / 15 := by unfold slotOf; exact ds.2
  unfold siOf sjOf
  rw [e1, e2]
  refine ⟨hst, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

theorem mem_slot_range {tot s : ℕ} {idx : Fin 29}
    (hp : (s, idx) ∈ range tot ×ˢ (Finset.univ : Finset (Fin 29))) : s < tot := by
  rw [Finset.mem_product] at hp
  exact Finset.mem_range.mp hp.1

theorem slot_mem_range {tot s : ℕ} (idx : Fin 29) (hs : s < tot) :
    (s, idx) ∈ range tot ×ˢ (Finset.univ : Finset (Fin 29)) :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs, Finset.mem_univ _⟩

theorem cov_dist1 {P : ℕ → ℕ → Bool} {n i j : ℕ} (hc : isCov 0 0 P i j = true)
    (hbox : 4 ≤ cenI 0 0 i j ∧ cenI 0 0 i j + 4 < n ∧ 4 ≤ cenJ 0 0 i j ∧ cenJ 0 0 i j + 4 < n) :
    Nat.dist i (cenI 0 0 i j) + Nat.dist j (cenJ 0 0 i j) ≤ 1 ∧
      3 ≤ i ∧ i + 3 < n ∧ 3 ≤ j ∧ j + 3 < n := by
  unfold isCov at hc
  unfold cenI cenJ at hbox ⊢
  unfold Nat.dist
  simp only [Nat.add_zero] at hc hbox ⊢
  have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
      (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
    simp_all <;> omega

theorem gFOf_out {W tot c2 c3 a : ℕ} {sh : ℕ → ℕ → ℕ} {g0 : ℕ → ℕ → ℕ} {x y : ℕ}
    (h : inSlotBoxOf W tot x y = false) : gFOf W tot c2 c3 a sh g0 x y = g0 x y := by
  unfold gFOf
  rw [h]
  simp

theorem gFOf_in {W tot c2 c3 a : ℕ} {sh : ℕ → ℕ → ℕ} {g0 : ℕ → ℕ → ℕ} {x y : ℕ}
    (h : inSlotBoxOf W tot x y = true) :
    gFOf W tot c2 c3 a sh g0 x y =
      localPatch (slotTmpl c2 c3 a (slotOf W x y)) (6 + (x - 11) % 15) (4 + (y - 9) % 15) +
      (if ((6 + (x - 11) % 15) + 2 * (4 + (y - 9) % 15)) % 5 = 0 then
        sh (slotOf W x y)
          (findSlotIdx (slotTmpl c2 c3 a (slotOf W x y)) (6 + (x - 11) % 15) (4 + (y - 9) % 15))
      else 0) := by
  unfold gFOf
  rw [if_pos h]

theorem P0g_slot {n W tot s : ℕ} (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) (hs : s < tot) {dr dc : ℕ}
    (h1 : 6 ≤ dr) (h2 : dr ≤ 17) (h3 : 4 ≤ dc) (h4 : dc ≤ 15) (hl : (dr + 2 * dc) % 5 = 0) :
    P0g n (siOf W s + dr) (sjOf W s + dc) = true := by
  have hsb := siOf_le hW hW_pos htot_WW hs
  have m1 := siOf_mod5 W s
  have m2 := sjOf_mod5 W s
  unfold P0g
  simp only [decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem POf_in {n W tot ci cj : ℕ} (hp : POf n W tot ci cj = true) :
    0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 := by
  unfold POf at hp
  simp only [Bool.and_eq_true] at hp
  exact P0g_in hp.1

theorem bdry_gFOf {n W tot c2 c3 a : ℕ} (hW : W = (n - 40) / 15)
    (sh : ℕ → ℕ → ℕ) (g0 : ℕ → ℕ → ℕ) :
    bdry n (gFOf W tot c2 c3 a sh g0) = bdry n g0 := by
  have hnot : ∀ x y, (x = 0 ∨ x = n - 1 ∨ y = 0 ∨ y = n - 1) →
      inSlotBoxOf W tot x y = false := by
    intro x y hxy
    cases hb : inSlotBoxOf W tot x y
    · rfl
    · have hd := slot_dec hW hb
      omega
  have e : ∀ x y, (x = 0 ∨ x = n - 1 ∨ y = 0 ∨ y = n - 1) →
      gFOf W tot c2 c3 a sh g0 x y = g0 x y :=
    fun x y h => gFOf_out (hnot x y h)
  unfold bdry
  rw [Finset.sum_congr rfl (fun j _ => e 0 j (Or.inl rfl)),
    Finset.sum_congr rfl (fun j _ => e (n - 1) j (Or.inr (Or.inl rfl))),
    Finset.sum_congr rfl (fun i _ => e i 0 (Or.inr (Or.inr (Or.inl rfl)))),
    Finset.sum_congr rfl (fun i _ => e i (n - 1) (Or.inr (Or.inr (Or.inr rfl))))]

theorem POf_base {n W tot c2 c3 a : ℕ} (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) (sh : ℕ → ℕ → ℕ) {g0 : ℕ → ℕ → ℕ}
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5)) :
    ∀ i j, i < n → j < n → isCov 0 0 (POf n W tot) i j = true →
      nb n (gFOf W tot c2 c3 a sh g0) i j = Tres 0 0 i j := by
  intro i j _ _ hc
  have hcp := cen_mem_of_isCov hc
  unfold POf at hcp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcp
  obtain ⟨hcp0, hnotBox⟩ := hcp
  have hbox4 := P0g_box4 hcp0
  have hdist1 := cov_dist1 hc ⟨hbox4.1, hbox4.2.1, hbox4.2.2.1, hbox4.2.2.2.1⟩
  set ci := cenI 0 0 i j with hci_def
  set cj := cenJ 0 0 i j with hcj_def
  have hgF_b2 : ∀ x y, Nat.dist x ci + Nat.dist y cj ≤ 2 →
      gFOf W tot c2 c3 a sh g0 x y = f0 (x % 5) (y % 5) := by
    intro x y hd2
    have hg0_xy := hg0_b2 ci cj x y hcp0 hd2
    cases hb : inSlotBoxOf W tot x y
    · rw [gFOf_out hb, hg0_xy]
    · rw [gFOf_in hb]
      obtain ⟨hs, hdr1, hdr2, hdc1, hdc2, hx_eq, hy_eq, -⟩ := slot_dec hW hb
      have m1 := siOf_mod5 W (slotOf W x y)
      have m2 := sjOf_mod5 W (slotOf W x y)
      have hnot_mat8 : ¬ (8 ≤ 6 + (x - 11) % 15 ∧ 6 + (x - 11) % 15 < 16 ∧
          6 ≤ 4 + (y - 9) % 15 ∧ 4 + (y - 9) % 15 < 14) := by
        intro hm8
        have hci_dr : 6 ≤ ci - siOf W (slotOf W x y) ∧ ci - siOf W (slotOf W x y) ≤ 17 ∧
            4 ≤ cj - sjOf W (slotOf W x y) ∧ cj - sjOf W (slotOf W x y) ≤ 15 ∧
            ci = siOf W (slotOf W x y) + (ci - siOf W (slotOf W x y)) ∧
            cj = sjOf W (slotOf W x y) + (cj - sjOf W (slotOf W x y)) := by
          unfold Nat.dist at hd2; omega
        have henc := (slot_enc hW_pos htot_WW (slotOf W x y) hs _ _ hci_dr.1 hci_dr.2.1
          hci_dr.2.2.1 hci_dr.2.2.2.1).1
        rw [← hci_dr.2.2.2.2.1, ← hci_dr.2.2.2.2.2] at henc
        rw [henc] at hnotBox
        cases hnotBox
      have hnot_lee : ((6 + (x - 11) % 15) + 2 * (4 + (y - 9) % 15)) % 5 ≠ 0 := by
        intro hlee
        have hxy_lee : (x + 2 * y) % 5 = 0 := by omega
        have hne : ¬ (x = ci ∧ y = cj) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hb
          rw [hb] at hnotBox
          cases hnotBox
        have h3 := lee_dist_ge_three_zero hxy_lee hbox4.2.2.2.2 hne
        omega
      unfold localPatch
      rw [if_neg hnot_mat8, if_neg hnot_lee, Nat.add_zero]
      have mx : (6 + (x - 11) % 15) % 5 = x % 5 := by omega
      have my : (4 + (y - 9) % 15) % 5 = y % 5 := by omega
      rw [mx, my]
      rfl
  apply nb_eq_Tres_of_local (du := 0) (dv := 0) (by omega) (by omega) (by omega) (by omega)
  · simpa [tile] using hgF_b2 i j (by unfold Nat.dist at *; omega)
  · simpa [tile] using hgF_b2 (i - 1) j (by unfold Nat.dist at *; omega)
  · simpa [tile] using hgF_b2 (i + 1) j (by unfold Nat.dist at *; omega)
  · simpa [tile] using hgF_b2 i (j - 1) (by unfold Nat.dist at *; omega)
  · simpa [tile] using hgF_b2 i (j + 1) (by unfold Nat.dist at *; omega)

set_option maxHeartbeats 800000 in
theorem gFOf_slot_spectrum {n W tot c2 c3 a : ℕ} (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) (sh : ℕ → ℕ → ℕ) {g0 : ℕ → ℕ → ℕ}
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5)) :
    ∀ s < tot, ∀ idx : Fin 29,
      (crossFinset (siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1)
          (sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1)).image
          (fun p => nb n (gFOf W tot c2 c3 a sh g0) p.1 p.2) =
        targetShape (slotEntry (slotTmpl c2 c3 a s) idx.val).1
          ((slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.2 + sh s idx.val) := by
  intro s hs idx
  have hec_mem := slotEntry_mem (slotTmpl c2 c3 a s) idx
  have hb_ec := allSlotCenters_bounds _ _ hec_mem
  have hsb := siOf_le hW hW_pos htot_WW hs
  have m1 := siOf_mod5 W s
  have m2 := sjOf_mod5 W s
  have hsi20 : siOf W s + 20 ≤ n := by omega
  have hsj20 : sjOf W s + 20 ≤ n := by omega
  have hball : ∀ x y,
      Nat.dist x (siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1) +
        Nat.dist y (sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1) ≤ 2 →
      gFOf W tot c2 c3 a sh g0 x y =
        localPatch (slotTmpl c2 c3 a s) (x - siOf W s) (y - sjOf W s) +
        (if x = siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 ∧
            y = sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1
          then sh s idx.val else 0) := by
    intro x y hd2
    by_cases hin_own : 6 ≤ x - siOf W s ∧ x - siOf W s ≤ 17 ∧ 4 ≤ y - sjOf W s ∧
        y - sjOf W s ≤ 15 ∧ siOf W s ≤ x ∧ sjOf W s ≤ y
    · have hx_eq : x = siOf W s + (x - siOf W s) := by omega
      have hy_eq : y = sjOf W s + (y - sjOf W s) := by omega
      have henc := slot_enc hW_pos htot_WW s hs (x - siOf W s) (y - sjOf W s) hin_own.1
        hin_own.2.1 hin_own.2.2.1 hin_own.2.2.2.1
      rw [← hx_eq, ← hy_eq] at henc
      obtain ⟨hbox, hslot, hdr, hdc⟩ := henc
      rw [gFOf_in hbox, hslot, hdr, hdc]
      by_cases hcenter : x = siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 ∧
          y = sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1
      · rw [if_pos hcenter]
        have hdr_eq : x - siOf W s = (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 := by omega
        have hdc_eq : y - sjOf W s = (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1 := by omega
        rw [hdr_eq, hdc_eq, if_pos hb_ec.2.2.2.2.2.1, findSlotIdx_entry (slotTmpl c2 c3 a s) idx]
      · rw [if_neg hcenter]
        have hnot_lee : ((x - siOf W s) + 2 * (y - sjOf W s)) % 5 ≠ 0 := by
          intro hlee
          have hne : ¬ (x - siOf W s = (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 ∧
              y - sjOf W s = (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1) := by omega
          have h3 := lee_dist_ge_three_zero hlee hb_ec.2.2.2.2.2.1 hne
          unfold Nat.dist at h3 hd2
          omega
        rw [if_neg hnot_lee]
    · have hbox_false : inSlotBoxOf W tot x y = false := by
        cases hb : inSlotBoxOf W tot x y
        · rfl
        · exfalso
          obtain ⟨hs', hdr1, hdr2, hdc1, hdc2, hx_eq, hy_eq, -⟩ := slot_dec hW hb
          have hsep := slot_sep (q := s / W) (r := s % W)
            (ex := (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1)
            (ey := (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1)
            (by unfold siOf at hx_eq; exact hx_eq) (by unfold sjOf at hy_eq; exact hy_eq)
            hdr1 hdr2 hdc1 hdc2 hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1 hb_ec.2.2.2.2.1
            (by unfold siOf sjOf at hd2; exact hd2)
          have hss : slotOf W x y = s := by
            have e1 := Nat.div_add_mod (slotOf W x y) W
            have e2 := Nat.div_add_mod s W
            rw [hsep.1, hsep.2] at e1
            omega
          rw [hss] at hx_eq hy_eq
          exact hin_own ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rw [gFOf_out hbox_false]
      have hcenter_false : ¬ (x = siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 ∧
          y = sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1) := by
        rintro ⟨h1, h2⟩
        exact hin_own ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rw [if_neg hcenter_false, Nat.add_zero]
      have hcp0 := P0g_slot (n := n) hW hW_pos htot_WW hs hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1
        hb_ec.2.2.2.2.1 hb_ec.2.2.2.2.2.1
      rw [hg0_b2 _ _ x y hcp0 hd2]
      unfold localPatch
      have hnot_m8 : ¬ (8 ≤ x - siOf W s ∧ x - siOf W s < 16 ∧ 6 ≤ y - sjOf W s ∧
          y - sjOf W s < 14) := by
        unfold Nat.dist at hd2; omega
      rw [if_neg hnot_m8]
      have hx_ge : siOf W s ≤ x := by unfold Nat.dist at hd2; omega
      have hy_ge : sjOf W s ≤ y := by unfold Nat.dist at hd2; omega
      have mx : (x - siOf W s) % 5 = x % 5 := by omega
      have my : (y - sjOf W s) % 5 = y % 5 := by omega
      rw [mx, my]
      rfl
  exact (slot_cross_spectrum hec_mem hsi20 hsj20 hball).1

theorem gFOf_nb_border {n W tot c2 c3 a : ℕ} (hW : W = (n - 40) / 15)
    (sh : ℕ → ℕ → ℕ) (g0 : ℕ → ℕ → ℕ) :
    ∀ i j, (i < 5 ∨ n - 5 ≤ i ∨ j < 5 ∨ n - 5 ≤ j) →
      nb n (gFOf W tot c2 c3 a sh g0) i j = nb n g0 i j := by
  intro i j hborder
  have hno_box : ∀ x y, Nat.dist x i + Nat.dist y j ≤ 1 → inSlotBoxOf W tot x y = false := by
    intro x y hd1
    cases hb : inSlotBoxOf W tot x y
    · rfl
    · have hdec := slot_dec hW hb
      unfold Nat.dist at hd1
      omega
  unfold nb
  rw [gFOf_out (hno_box i j (by unfold Nat.dist; omega))]
  have e1 : (if 0 < i then gFOf W tot c2 c3 a sh g0 (i - 1) j else 0) =
      (if 0 < i then g0 (i - 1) j else 0) := by
    by_cases h : 0 < i
    · rw [if_pos h, if_pos h]; exact gFOf_out (hno_box (i - 1) j (by unfold Nat.dist; omega))
    · rw [if_neg h, if_neg h]
  have e2 : (if i + 1 < n then gFOf W tot c2 c3 a sh g0 (i + 1) j else 0) =
      (if i + 1 < n then g0 (i + 1) j else 0) := by
    by_cases h : i + 1 < n
    · rw [if_pos h, if_pos h]; exact gFOf_out (hno_box (i + 1) j (by unfold Nat.dist; omega))
    · rw [if_neg h, if_neg h]
  have e3 : (if 0 < j then gFOf W tot c2 c3 a sh g0 i (j - 1) else 0) =
      (if 0 < j then g0 i (j - 1) else 0) := by
    by_cases h : 0 < j
    · rw [if_pos h, if_pos h]; exact gFOf_out (hno_box i (j - 1) (by unfold Nat.dist; omega))
    · rw [if_neg h, if_neg h]
  have e4 : (if j + 1 < n then gFOf W tot c2 c3 a sh g0 i (j + 1) else 0) =
      (if j + 1 < n then g0 i (j + 1) else 0) := by
    by_cases h : j + 1 < n
    · rw [if_pos h, if_pos h]; exact gFOf_out (hno_box i (j + 1) (by unfold Nat.dist; omega))
    · rw [if_neg h, if_neg h]
  rw [e1, e2, e3, e4]

theorem isCov_POf {n W tot i j : ℕ} :
    isCov 0 0 (POf n W tot) i j =
      (isCov 0 0 (P0g n) i j && !(inSlotBoxOf W tot (cenI 0 0 i j) (cenJ 0 0 i j))) := by
  unfold isCov cenI cenJ POf
  simp only [Nat.add_zero]
  have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
      (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
    simp [h, Bool.and_assoc]

theorem mem_cross_cen {P : ℕ → ℕ → Bool} {i j : ℕ} (hc : isCov 0 0 P i j = true) :
    (i, j) ∈ crossFinset (cenI 0 0 i j) (cenJ 0 0 i j) := by
  have hr : (i + 2 * j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold isCov at hc
  unfold crossFinset cenI cenJ
  simp only [Nat.add_zero, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hc ⊢
  rcases (by omega : (i + 2 * j) % 5 = 0 ∨ (i + 2 * j) % 5 = 1 ∨
      (i + 2 * j) % 5 = 4 ∨ (i + 2 * j) % 5 = 2 ∨ (i + 2 * j) % 5 = 3) with h | h | h | h | h <;>
    simp_all <;> omega

theorem isCov_cross {P : ℕ → ℕ → Bool} {ci cj x y : ℕ} (hci : 0 < ci) (hcj : 0 < cj)
    (hl : (ci + 2 * cj) % 5 = 0) (hx : (x, y) ∈ crossFinset ci cj) :
    isCov 0 0 P x y = P ci cj ∧ x ≤ ci + 1 ∧ y ≤ cj + 1 := by
  unfold crossFinset at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hx
  unfold isCov
  simp only [Nat.add_zero]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst x y
  · simp [hl]
  · have hr : (ci - 1 + 2 * cj) % 5 = 4 := by omega
    have he : ci - 1 + 1 = ci := by omega
    refine ⟨?_, by omega, by omega⟩
    simp [hr, he]
  · have hr : (ci + 1 + 2 * cj) % 5 = 1 := by omega
    refine ⟨?_, by omega, by omega⟩
    simp [hr]
  · have hr : (ci + 2 * (cj - 1)) % 5 = 3 := by omega
    have he : cj - 1 + 1 = cj := by omega
    refine ⟨?_, by omega, by omega⟩
    simp [hr, he]
  · have hr : (ci + 2 * (cj + 1)) % 5 = 2 := by omega
    refine ⟨?_, by omega, by omega⟩
    simp [hr]

theorem U_set_POf_decomp {n W tot : ℕ} (c2 c3 a : ℕ) (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) :
    U_set n 0 0 (POf n W tot) = U_set n 0 0 (P0g n) ∪
      (range tot ×ˢ (Finset.univ : Finset (Fin 29))).biUnion (fun p : ℕ × Fin 29 =>
        crossFinset (siOf W p.1 + (slotEntry (slotTmpl c2 c3 a p.1) p.2.val).2.1)
          (sjOf W p.1 + (slotEntry (slotTmpl c2 c3 a p.1) p.2.val).2.2.1)) := by
  ext ⟨i, j⟩
  rw [Finset.mem_union, Finset.mem_biUnion]
  simp only [U_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, hj⟩, hcovP⟩
    cases hc0 : isCov 0 0 (P0g n) i j
    · exact Or.inl ⟨⟨hi, hj⟩, rfl⟩
    · right
      have hbox : inSlotBoxOf W tot (cenI 0 0 i j) (cenJ 0 0 i j) = true := by
        rw [isCov_POf, hc0] at hcovP
        simpa using hcovP
      have hcp0 := cen_mem_of_isCov hc0
      have hlee0 := (P0g_box4 hcp0).2.2.2.2
      obtain ⟨hs, hdr1, hdr2, hdc1, hdc2, hci_eq, hcj_eq, -⟩ := slot_dec hW hbox
      have m1 := siOf_mod5 W (slotOf W (cenI 0 0 i j) (cenJ 0 0 i j))
      have m2 := sjOf_mod5 W (slotOf W (cenI 0 0 i j) (cenJ 0 0 i j))
      have hdr_lee : ((6 + (cenI 0 0 i j - 11) % 15) + 2 * (4 + (cenJ 0 0 i j - 9) % 15)) % 5 = 0 := by
        omega
      obtain ⟨hidx_lt, he1, he2⟩ := findSlotIdx_of_box
        (slotTmpl c2 c3 a (slotOf W (cenI 0 0 i j) (cenJ 0 0 i j))) hdr1 hdr2 hdc1 hdc2 hdr_lee
      refine ⟨(slotOf W (cenI 0 0 i j) (cenJ 0 0 i j),
        ⟨findSlotIdx (slotTmpl c2 c3 a (slotOf W (cenI 0 0 i j) (cenJ 0 0 i j)))
          (6 + (cenI 0 0 i j - 11) % 15) (4 + (cenJ 0 0 i j - 9) % 15), hidx_lt⟩), ?_, ?_⟩
      · exact ⟨hs, Finset.mem_univ _⟩
      · dsimp only
        rw [he1, he2, ← hci_eq, ← hcj_eq]
        exact mem_cross_cen hc0
  · rintro (⟨⟨hi, hj⟩, hc0⟩ | ⟨⟨s, idx⟩, hp, hcross⟩)
    · refine ⟨⟨hi, hj⟩, ?_⟩
      rw [isCov_POf, hc0]
      rfl
    · have hs : s < tot := hp.1
      dsimp only at hcross
      have hb_ec := allSlotCenters_bounds _ _ (slotEntry_mem (slotTmpl c2 c3 a s) idx)
      have hsb := siOf_le hW hW_pos htot_WW hs
      have m1 := siOf_mod5 W s
      have m2 := sjOf_mod5 W s
      have henc := (slot_enc hW_pos htot_WW s hs _ _ hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1
        hb_ec.2.2.2.2.1).1
      have hcp0 := P0g_slot (n := n) hW hW_pos htot_WW hs hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1
        hb_ec.2.2.2.2.1 hb_ec.2.2.2.2.2.1
      have hlee : (siOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.1 +
          2 * (sjOf W s + (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.1)) % 5 = 0 := by
        have := hb_ec.2.2.2.2.2.1
        omega
      obtain ⟨hcov, hxi, hyj⟩ := isCov_cross (P := POf n W tot) (by omega) (by omega) hlee hcross
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hcov]
      unfold POf
      rw [hcp0, henc]
      rfl

theorem U_set_POf_card {n W tot : ℕ} (c2 c3 a : ℕ) (hW : W = (n - 40) / 15) (hW_pos : 0 < W)
    (htot_WW : tot ≤ W * W) :
    (U_set n 0 0 (POf n W tot)).card = (U_set n 0 0 (P0g n)).card + 145 * tot := by
  have hP_in : ∀ ci cj, POf n W tot ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 :=
    fun ci cj h => POf_in h
  have hP0_in : ∀ ci cj, P0g n ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 :=
    fun ci cj h => P0g_in h
  have hUP_tot := card_U_add_five_mul_I hP_in
  have hU0_tot := card_U_add_five_mul_I hP0_in
  have hI_split : I_set n (P0g n) = I_set n (POf n W tot) ∪
      (I_set n (P0g n)).filter (fun c => inSlotBoxOf W tot c.1 c.2 = true) := by
    ext ⟨ci, cj⟩
    simp only [I_set, POf, Finset.mem_union, Finset.mem_filter]
    cases hb : inSlotBoxOf W tot ci cj <;> simp [hb]
  have hI_disj : Disjoint (I_set n (POf n W tot))
      ((I_set n (P0g n)).filter (fun c => inSlotBoxOf W tot c.1 c.2 = true)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    unfold POf at h1
    rw [h2] at h1
    simp at h1
  have hAct_card : ((I_set n (P0g n)).filter (fun c => inSlotBoxOf W tot c.1 c.2 = true)).card =
      29 * tot := by
    have hbij : (range tot ×ˢ (Finset.univ : Finset (Fin 29))).card =
        ((I_set n (P0g n)).filter (fun c => inSlotBoxOf W tot c.1 c.2 = true)).card := by
      apply Finset.card_bij (fun p _ =>
        (siOf W p.1 + (slotEntry (slotTmpl c2 c3 a p.1) p.2.val).2.1,
          sjOf W p.1 + (slotEntry (slotTmpl c2 c3 a p.1) p.2.val).2.2.1))
      · rintro ⟨s, idx⟩ hp
        have hs : s < tot := mem_slot_range hp
        have hb_ec := allSlotCenters_bounds _ _ (slotEntry_mem (slotTmpl c2 c3 a s) idx)
        have hsb := siOf_le hW hW_pos htot_WW hs
        have henc := (slot_enc hW_pos htot_WW s hs _ _ hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1
          hb_ec.2.2.2.2.1).1
        have hcp0 := P0g_slot (n := n) hW hW_pos htot_WW hs hb_ec.2.1 hb_ec.2.2.1 hb_ec.2.2.2.1
          hb_ec.2.2.2.2.1 hb_ec.2.2.2.2.2.1
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hcp0⟩, henc⟩
      · rintro ⟨s1, idx1⟩ hp1 ⟨s2, idx2⟩ hp2 heq
        have hs1 : s1 < tot := mem_slot_range hp1
        have hs2 : s2 < tot := mem_slot_range hp2
        have hb1 := allSlotCenters_bounds _ _ (slotEntry_mem (slotTmpl c2 c3 a s1) idx1)
        have hb2 := allSlotCenters_bounds _ _ (slotEntry_mem (slotTmpl c2 c3 a s2) idx2)
        have e1 := slot_enc hW_pos htot_WW s1 hs1 _ _ hb1.2.1 hb1.2.2.1 hb1.2.2.2.1 hb1.2.2.2.2.1
        have e2 := slot_enc hW_pos htot_WW s2 hs2 _ _ hb2.2.1 hb2.2.2.1 hb2.2.2.2.1 hb2.2.2.2.2.1
        obtain ⟨hx, hy⟩ := Prod.ext_iff.mp heq
        dsimp only at hx hy
        have hs_eq : s1 = s2 := by
          rw [← e1.2.1, ← e2.2.1, hx, hy]
        rw [← hs_eq] at hx hy
        rw [← hs_eq]
        have hdr_eq : (slotEntry (slotTmpl c2 c3 a s1) idx1.val).2.1 =
            (slotEntry (slotTmpl c2 c3 a s1) idx2.val).2.1 := by omega
        have hdc_eq : (slotEntry (slotTmpl c2 c3 a s1) idx1.val).2.2.1 =
            (slotEntry (slotTmpl c2 c3 a s1) idx2.val).2.2.1 := by omega
        have hi_eq : idx1.val = idx2.val := by
          rw [← findSlotIdx_entry (slotTmpl c2 c3 a s1) idx1,
            ← findSlotIdx_entry (slotTmpl c2 c3 a s1) idx2, hdr_eq, hdc_eq]
        exact Prod.ext rfl (Fin.ext hi_eq)
      · rintro ⟨ci, cj⟩ hc
        obtain ⟨hcI, hbox⟩ := Finset.mem_filter.mp hc
        have hcp0 := (Finset.mem_filter.mp hcI).2
        dsimp only at hcp0 hbox
        have hlee0 := (P0g_box4 hcp0).2.2.2.2
        obtain ⟨hs, hdr1, hdr2, hdc1, hdc2, hci_eq, hcj_eq, -⟩ := slot_dec hW hbox
        have m1 := siOf_mod5 W (slotOf W ci cj)
        have m2 := sjOf_mod5 W (slotOf W ci cj)
        have hdr_lee : ((6 + (ci - 11) % 15) + 2 * (4 + (cj - 9) % 15)) % 5 = 0 := by omega
        obtain ⟨hidx_lt, he1, he2⟩ :=
          findSlotIdx_of_box (slotTmpl c2 c3 a (slotOf W ci cj)) hdr1 hdr2 hdc1 hdc2 hdr_lee
        refine ⟨(slotOf W ci cj, ⟨findSlotIdx (slotTmpl c2 c3 a (slotOf W ci cj))
          (6 + (ci - 11) % 15) (4 + (cj - 9) % 15), hidx_lt⟩),
          slot_mem_range _ hs, ?_⟩
        dsimp only
        rw [he1, he2, ← hci_eq, ← hcj_eq]
    rw [← hbij, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Nat.mul_comm]
  have hI_card : (I_set n (P0g n)).card = (I_set n (POf n W tot)).card + 29 * tot := by
    rw [hI_split, Finset.card_union_of_disjoint hI_disj, hAct_card]
  omega

end A340630Glue
namespace A340630Glue
open Finset OMA.S_oeis_a340630 A340630Lib A340630Rank A340630Gadgets A340630TemplateCerts

theorem ordLen_0 : ordLen 0 = 26 := by decide
theorem ordLen_1 : ordLen 1 = 25 := by decide
theorem ordLen_2 : ordLen 2 = 24 := by decide
theorem ordLen_3 : ordLen 3 = 24 := by decide

theorem slotTmpl_0 {c2 c3 a s : ℕ} (h : s < c2) : slotTmpl c2 c3 a s = 0 := by
  unfold slotTmpl; rw [if_pos h]

theorem slotTmpl_1 {c2 c3 a s : ℕ} (h1 : ¬ s < c2) (h2 : s < c2 + c3) :
    slotTmpl c2 c3 a s = 1 := by
  unfold slotTmpl; rw [if_neg h1, if_pos h2]

theorem slotTmpl_2 {c2 c3 a s : ℕ} (h1 : ¬ s < c2) (h2 : ¬ s < c2 + c3) (h3 : s < c2 + c3 + a) :
    slotTmpl c2 c3 a s = 2 := by
  unfold slotTmpl; rw [if_neg h1, if_neg h2, if_pos h3]

theorem slotTmpl_3 {c2 c3 a s : ℕ} (h1 : ¬ s < c2) (h2 : ¬ s < c2 + c3)
    (h3 : ¬ s < c2 + c3 + a) : slotTmpl c2 c3 a s = 3 := by
  unfold slotTmpl; rw [if_neg h1, if_neg h2, if_neg h3]

theorem slotEntry_ord_role : ∀ t : Fin 4, ∀ idx : Fin 29,
    idx.val < ordLen t → (slotEntry t idx.val).1 = 0 := by
  decide

theorem slotEntry_mn_le (t : Fin 4) (idx : Fin 29) : (slotEntry t idx.val).2.2.2 ≤ 5 :=
  (allSlotCenters_bounds t _ (slotEntry_mem t idx)).2.2.2.2.2.2

set_option maxHeartbeats 1600000 in
/-- Master Template-Repair Glue Theorem: any frame `g0` satisfying the 7 local
boundary/separation hypotheses at `26000 ≤ n` yields a valid `n × n` grid with
`gridSum M ≤ ⌈(n^4 - n^2 + 14) / 10⌉`. -/
theorem assemble_template_glue (n : ℕ) (hn : 26000 ≤ n) (g0 : ℕ → ℕ → ℕ)
    (hg0_b2 : ∀ ci cj a b, P0g n ci cj = true → Nat.dist a ci + Nat.dist b cj ≤ 2 →
      g0 a b = f0 (a % 5) (b % 5))
    (hbdry : bdry n g0 = if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10)
    (hU0_inj : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov 0 0 (P0g n) i j = false → isCov 0 0 (P0g n) i' j' = false →
      nb n g0 i j = nb n g0 i' j' → i = i' ∧ j = j')
    (hbot12 : ∀ r < 12, ∃ i j, i < n ∧ j < n ∧
      isCov 0 0 (P0g n) i j = false ∧ nb n g0 i j = r)
    (hrest_lo : ∀ i j, i < n → j < n → isCov 0 0 (P0g n) i j = false →
      12 ≤ nb n g0 i j → 25 ≤ nb n g0 i j)
    (hrest_hi : ∀ i j, i < n → j < n → isCov 0 0 (P0g n) i j = false →
      nb n g0 i j ≤ 19000 * n)
    (hrest_gap : ∀ i j i' j', i < n → j < n → i' < n → j' < n →
      isCov 0 0 (P0g n) i j = false → isCov 0 0 (P0g n) i' j' = false →
      12 ≤ nb n g0 i j → nb n g0 i j < nb n g0 i' j' →
      nb n g0 i j + 15 ≤ nb n g0 i' j') :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) := by
  classical
  have hP0 : ∀ ci cj, P0g n ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 :=
    fun ci cj h => P0g_in h
  -- Step 1: the frame spectrum `SU0` on the uncovered set `U0`.
  have hU0_injOn : Set.InjOn (fun p : ℕ × ℕ => nb n g0 p.1 p.2)
      (U_set n 0 0 (P0g n) : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    obtain ⟨hpp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqp, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hpp
    obtain ⟨hqi, hqj⟩ := Finset.mem_product.mp hqp
    obtain ⟨e1, e2⟩ := hU0_inj p.1 p.2 q.1 q.2 (Finset.mem_range.mp hpi)
      (Finset.mem_range.mp hpj) (Finset.mem_range.mp hqi) (Finset.mem_range.mp hqj) hpc hqc hpq
    exact Prod.ext e1 e2
  have hU0_ge : n ≤ (U_set n 0 0 (P0g n)).card := by
    have hrow0 : (range n).image (fun j => (0, j)) ⊆ U_set n 0 0 (P0g n) := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩, ?_⟩
      show isCov 0 0 (P0g n) 0 j = false
      cases hc : isCov 0 0 (P0g n) 0 j
      · rfl
      · have h4 := (P0g_box4 (cen_mem_of_isCov hc)).1
        unfold cenI at h4
        split_ifs at h4 <;> omega
    have hle := Finset.card_le_card hrow0
    rwa [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),
      Finset.card_range] at hle
  have hU0_tot : (U_set n 0 0 (P0g n)).card + 5 * (I_set n (P0g n)).card = n ^ 2 :=
    card_U_add_five_mul_I hP0
  have hU0_le : (U_set n 0 0 (P0g n)).card ≤ 20 * n := U0_card_le (by omega)
  set SU0 := (U_set n 0 0 (P0g n)).image (fun p => nb n g0 p.1 p.2) with hSU0_def
  have hSU0_card : SU0.card = (U_set n 0 0 (P0g n)).card := Finset.card_image_of_injOn hU0_injOn
  have hSU0_mod : SU0.card % 5 = (n ^ 2) % 5 := by omega
  have hSU0_sum_mod : ∀ b, b = (if n % 5 = 2 ∨ n % 5 = 3 then 9 else 10) →
      ((∑ x ∈ SU0, x) + b) % 5 = 0 := by
    intro b hb
    have hs : (∑ x ∈ SU0, x) = ∑ p ∈ U_set n 0 0 (P0g n), nb n g0 p.1 p.2 :=
      Finset.sum_image hU0_injOn
    rw [hs, hb, ← hbdry]
    exact sum_U0_add_bdry_mod5 (by omega) hg0_b2
  have hmemU0 : ∀ i j, i < n → j < n → isCov 0 0 (P0g n) i j = false →
      nb n g0 i j ∈ SU0 := fun i j hi hj hc =>
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hc⟩, rfl⟩
  have hSU0_cases : ∀ x ∈ SU0, ∃ i j, i < n ∧ j < n ∧ isCov 0 0 (P0g n) i j = false ∧
      nb n g0 i j = x := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨hpp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpi, hpj⟩ := Finset.mem_product.mp hpp
    exact ⟨p.1, p.2, Finset.mem_range.mp hpi, Finset.mem_range.mp hpj, hpc, hpx⟩
  have hSU0_bot : ∀ r < 12, r ∈ SU0 := by
    intro r hr
    obtain ⟨i, j, hi, hj, hc, heq⟩ := hbot12 r hr
    rw [← heq]
    exact hmemU0 i j hi hj hc
  have hSU0_lo : ∀ x ∈ SU0, 12 ≤ x → 25 ≤ x := by
    intro x hx hx12
    obtain ⟨i, j, hi, hj, hc, rfl⟩ := hSU0_cases x hx
    exact hrest_lo i j hi hj hc hx12
  have hSU0_hi : ∀ x ∈ SU0, x ≤ 19000 * n := by
    intro x hx
    obtain ⟨i, j, hi, hj, hc, rfl⟩ := hSU0_cases x hx
    exact hrest_hi i j hi hj hc
  have hSU0_gap : ∀ x ∈ SU0, ∀ y ∈ SU0, 12 ≤ x → x < y → x + 15 ≤ y := by
    intro x hx y hy hx12 hxy
    obtain ⟨i, j, hi, hj, hc, rfl⟩ := hSU0_cases x hx
    obtain ⟨i', j', hi', hj', hc', rfl⟩ := hSU0_cases y hy
    exact hrest_gap i j i' j' hi hj hi' hj' hc hc' hx12 hxy
  obtain ⟨-, hsorted⟩ :=
    su0_sorted_props hSU0_mod hSU0_sum_mod hSU0_bot hSU0_lo hSU0_hi hSU0_gap
  obtain ⟨he_lt12, he_ge12, he_gap, hhj_mod, hc_mod⟩ := hsorted
  set u0 := SU0.card with hu0_def
  have hu13 : 13 ≤ u0 := by omega
  have hu0_le : u0 ≤ 20 * n := by omega
  set e : Fin u0 ↪o ℕ := SU0.orderEmbOfFin rfl with he_def
  set hj : Fin u0 → ℕ := fun j => if j.val < 12 then 0 else (e j + 5 - j.val % 5) % 5
    with hhj_def
  set D : ℕ → Finset (Fin u0) := fun h => Finset.univ.filter (fun j => 12 ≤ j.val ∧ hj j = h)
    with hD_def
  have he_lt12' : ∀ j : Fin u0, j.val < 12 → e j = j.val := he_lt12
  have he_ge12' : ∀ j : Fin u0, 12 ≤ j.val → 25 ≤ e j ∧ e j ≤ 19000 * n := he_ge12
  have he_gap' : ∀ j1 j2 : Fin u0, 12 ≤ j1.val → j1 < j2 → e j1 + 15 ≤ e j2 := he_gap
  have hhj_mod' : ∀ j : Fin u0, hj j < 5 ∧ (j.val + hj j) % 5 = (e j) % 5 := hhj_mod
  set c1 := (D 1).card with hc1_def
  set c2 := (D 2).card with hc2_def
  set c3 := (D 3).card with hc3_def
  set c4 := (D 4).card with hc4_def
  have hc_mod' : (c1 + 2 * c2 + 3 * c3 + 4 * c4) % 5 = 0 := hc_mod
  have hc_sum_le : c1 + c2 + c3 + c4 ≤ u0 := by
    have hd1 : Disjoint (D 1) (D 2 ∪ (D 3 ∪ D 4)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd2 : Disjoint (D 2) (D 3 ∪ D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hd3 : Disjoint (D 3) (D 4) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp [D] at h1 h2; omega
    have hle := Finset.card_le_univ (D 1 ∪ (D 2 ∪ (D 3 ∪ D 4)))
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Fintype.card_fin] at hle
    omega
  -- Step 2: template multiplicities.
  set b := (c4 + 4) / 5 with hb_def
  set a := (c1 + 2 * c2 + 3 * c3 + 5 * b - c4) / 5 with ha_def
  set surplus := 5 * a - c1 with hsurp_def
  set tot := c2 + c3 + a + b with htot_def
  have hc4_le : c4 ≤ 5 * b := by omega
  have hc1_le : c1 ≤ 5 * a := by omega
  have hsurp_eq : surplus = 2 * c2 + 3 * c3 + 5 * b - c4 := by omega
  have hsurp_le : surplus ≤ 60 * n + 4 := by omega
  have htot_le : tot ≤ 32 * n + 2 := by omega
  set W := (n - 40) / 15 with hW_def
  have hW_pos : 0 < W := by omega
  have htot_WW : tot ≤ W * W := by
    have hW_big : 1600 ≤ W := by omega
    have hsq : 1600 * W ≤ W * W := Nat.mul_le_mul hW_big (le_refl W)
    omega
  -- Step 3: the four-piece target spectrum `S_all`.
  set jL : Fin u0 := ⟨u0 - 1, by omega⟩ with hjL_def
  have hjL12 : 12 ≤ jL.val := show 12 ≤ u0 - 1 by omega
  set r_last := if hj jL = 0 then e jL + 1 else e jL - hj jL + 6 with hr_last_def
  set cur_pair := r_last + 10 with hcp_def
  set cur_ord := cur_pair + 10 * surplus with hco_def
  have hr_last_lb : 25 ≤ r_last := by
    have h25 := (he_ge12' jL hjL12).1
    have hhL := (hhj_mod' jL).1
    rw [hr_last_def]
    split_ifs <;> omega
  have hcur_pair_lb : 35 ≤ cur_pair := by omega
  obtain ⟨hS_all_lt_raw, hS_all_card_raw, hS_all_rank_raw⟩ :=
    su_four_piece_props (19000 * n) surplus tot hu13 e hj (ordMaskSet c2 c3 a b)
      he_lt12' he_ge12' he_gap' hhj_mod' (fun m hm => ordMaskSet_lt hm)
  set F12 := Finset.univ.filter (fun j : Fin u0 => 12 ≤ j.val) with hF12_def
  set S_bot := range 12 with hS_bot_def
  set S_frame := F12.biUnion (segOf e hj) with hS_frame_def
  set S_pair := (range surplus).biUnion
    (fun q => Ico (cur_pair + 10 * q) (cur_pair + 10 * q + 10)) with hS_pair_def
  set S_ord := (ordMaskSet c2 c3 a b).biUnion
    (fun m => Ico (cur_ord + 5 * m) (cur_ord + 5 * m + 5)) with hS_ord_def
  set S_all := S_bot ∪ (S_frame ∪ (S_pair ∪ S_ord)) with hS_all_def
  have hS_all_lt' : ∀ x ∈ S_all, x < 19000 * n + 16 + 10 * surplus + 145 * tot :=
    hS_all_lt_raw
  have hS_all_card' : S_all.card = u0 + 5 * (c1 + c2 + c3 + c4) + 10 * surplus +
      5 * (ordMaskSet c2 c3 a b).card := hS_all_card_raw
  have hS_all_rank : ∀ x ∈ S_all, (S_all.filter (· < x)).card % 5 = x % 5 :=
    hS_all_rank_raw
  have hS_all_lt : ∀ x ∈ S_all, x < n ^ 2 := by
    intro x hx
    have h1 := hS_all_lt' x hx
    have hsq : 26000 * n ≤ n ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hn (le_refl n)
    omega
  have hS_all_card : S_all.card = u0 + 145 * tot := by
    rw [hS_all_card', ordMaskSet_card]
    omega
  -- Step 4: target start of every template center `(s, idx)`.
  let p1Target : ℕ → ℕ := fun p1 =>
    if hp : p1 < c1 then e ((D 1).orderEmbOfFin rfl ⟨p1, hp⟩) - 1
    else cur_pair + 10 * (p1 - c1) + 4
  let p4Target : ℕ → ℕ := fun p4 =>
    if hp : p4 < c4 then e ((D 4).orderEmbOfFin rfl ⟨p4, hp⟩) - 4
    else cur_pair + 10 * (p4 - c4)
  let targetStart : ℕ → ℕ → ℕ := fun s idx =>
    if idx < ordLen (slotTmpl c2 c3 a s) then cur_ord + 5 * (29 * s + idx)
    else if hs2 : s < c2 then
      if idx = 26 then e ((D 2).orderEmbOfFin rfl ⟨s, hs2⟩) - 2
      else p4Target (2 * s + (idx - 27))
    else if hs3 : s < c2 + c3 then
      if idx = 25 then e ((D 3).orderEmbOfFin rfl ⟨s - c2, by omega⟩) - 3
      else p4Target (2 * c2 + 3 * (s - c2) + (idx - 26))
    else if s < c2 + c3 + a then
      p1Target (5 * (s - (c2 + c3)) + (idx - 24))
    else
      p4Target (2 * c2 + 3 * c3 + 5 * (s - (c2 + c3 + a)) + (idx - 24))
  have hreq_ge25 : ∀ (h : ℕ) (k : Fin (D h).card), 25 ≤ e ((D h).orderEmbOfFin rfl k) := by
    intro h k
    have hmem := Finset.orderEmbOfFin_mem (D h) rfl k
    exact (he_ge12' _ (Finset.mem_filter.mp hmem).2.1).1
  have hsub_ge : ∀ {m : ℕ} (k : ℕ), 25 ≤ m → k ≤ 4 → 21 ≤ m - k := fun k h1 h2 => by omega
  have hp1_ge : ∀ p, 21 ≤ p1Target p := by
    intro p
    dsimp only [p1Target]
    split_ifs with hp
    · exact hsub_ge 1 (hreq_ge25 1 _) (by norm_num)
    · omega
  have hp4_ge : ∀ p, 21 ≤ p4Target p := by
    intro p
    dsimp only [p4Target]
    split_ifs with hp
    · exact hsub_ge 4 (hreq_ge25 4 _) (by norm_num)
    · omega
  have hts_ge21 : ∀ s idx, 21 ≤ targetStart s idx := by
    intro s idx
    dsimp only [targetStart]
    by_cases h0 : idx < ordLen (slotTmpl c2 c3 a s)
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases hs2 : s < c2
      · rw [dif_pos hs2]
        by_cases hi : idx = 26
        · rw [if_pos hi]; exact hsub_ge 2 (hreq_ge25 2 _) (by norm_num)
        · rw [if_neg hi]; exact hp4_ge _
      · rw [dif_neg hs2]
        by_cases hs3 : s < c2 + c3
        · rw [dif_pos hs3]
          by_cases hi : idx = 25
          · rw [if_pos hi]; exact hsub_ge 3 (hreq_ge25 3 _) (by norm_num)
          · rw [if_neg hi]; exact hp4_ge _
        · rw [dif_neg hs3]
          by_cases hsa : s < c2 + c3 + a
          · rw [if_pos hsa]; exact hp1_ge _
          · rw [if_neg hsa]; exact hp4_ge _
  -- The shift table `sh` is made opaque from here on.
  obtain ⟨sh, hmn_sh⟩ : ∃ sh : ℕ → ℕ → ℕ, ∀ s (idx : Fin 29),
      (slotEntry (slotTmpl c2 c3 a s) idx.val).2.2.2 + sh s idx.val = targetStart s idx.val :=
    ⟨fun s idx => targetStart s idx - (slotEntry (slotTmpl c2 c3 a s) idx).2.2.2, fun s idx => by
      have hts := hts_ge21 s idx.val
      have hmn := slotEntry_mn_le (slotTmpl c2 c3 a s) idx
      dsimp only
      omega⟩
  -- Step 5: geometry of the repaired grid.
  have hP_in : ∀ ci cj, POf n W tot ci cj = true →
      0 < ci ∧ ci + 1 < n ∧ 0 < cj ∧ cj + 1 < n ∧ (ci + 0 + 2 * (cj + 0)) % 5 = 0 :=
    fun ci cj h => POf_in h
  have hP_base := POf_base (c2 := c2) (c3 := c3) (a := a) hW_def hW_pos htot_WW sh hg0_b2
  have hbdry_gF : bdry n (gFOf W tot c2 c3 a sh g0) = bdry n g0 := bdry_gFOf hW_def sh g0
  have hSlot_spectrum :=
    gFOf_slot_spectrum (c2 := c2) (c3 := c3) (a := a) hW_def hW_pos htot_WW sh hg0_b2
  have hnb_on_U0 : ∀ p ∈ U_set n 0 0 (P0g n),
      nb n (gFOf W tot c2 c3 a sh g0) p.1 p.2 = nb n g0 p.1 p.2 := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hpp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, hj_r⟩ := Finset.mem_product.mp hpp
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' : j < n := Finset.mem_range.mp hj_r
    have hpc' : isCov 0 0 (P0g n) i j = false := hpc
    have hborder : i < 5 ∨ n - 5 ≤ i ∨ j < 5 ∨ n - 5 ≤ j := by
      by_contra hnb
      have hc_true := isCov_P0g_interior (n := n) (i := i) (j := j)
        (by omega) (by omega) (by omega) (by omega)
      rw [hpc'] at hc_true
      cases hc_true
    exact gFOf_nb_border hW_def sh g0 i j hborder
  have hU_decomp := U_set_POf_decomp (n := n) (tot := tot) c2 c3 a hW_def hW_pos htot_WW
  have hU_card : (U_set n 0 0 (POf n W tot)).card = u0 + 145 * tot := by
    rw [U_set_POf_card (n := n) (tot := tot) c2 c3 a hW_def hW_pos htot_WW]
    omega
  -- Step 6: the image of `U_set` under the repaired neighbourhood sums is exactly `S_all`.
  set SU := (U_set n 0 0 (POf n W tot)).image
    (fun p => nb n (gFOf W tot c2 c3 a sh g0) p.1 p.2) with hSU_def
  set R := (range tot ×ˢ (Finset.univ : Finset (Fin 29))).biUnion (fun p : ℕ × Fin 29 =>
    targetShape (slotEntry (slotTmpl c2 c3 a p.1) p.2.val).1 (targetStart p.1 p.2.val))
    with hR_def
  have hSU_img_decomp : SU = SU0 ∪ R := by
    rw [hSU_def, hU_decomp, Finset.image_union, Finset.biUnion_image, hSU0_def, hR_def]
    refine congrArg₂ (fun X Y => X ∪ Y) ?_ ?_
    · exact Finset.image_congr hnb_on_U0
    · apply Finset.biUnion_congr rfl
      rintro ⟨s, idx⟩ hp
      dsimp only
      rw [hSlot_spectrum s (mem_slot_range hp) idx, hmn_sh s idx]
  have hroles := slotEntry_roles
  have hR_of : ∀ s < tot, ∀ idx : Fin 29, ∀ y ∈ targetShape
      (slotEntry (slotTmpl c2 c3 a s) idx.val).1 (targetStart s idx.val), y ∈ SU0 ∪ R := by
    intro s hs idx y hy
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨(s, idx), slot_mem_range idx hs, hy⟩))
  have hts_ord : ∀ s idx, idx < ordLen (slotTmpl c2 c3 a s) →
      targetStart s idx = cur_ord + 5 * (29 * s + idx) := by
    intro s idx h
    dsimp only [targetStart]
    rw [if_pos h]
  have hD_mem : ∀ (h : ℕ) (k : Fin (D h).card),
      12 ≤ ((D h).orderEmbOfFin rfl k).val ∧ hj ((D h).orderEmbOfFin rfl k) = h :=
    fun h k => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (D h) rfl k)).2
  have hD_surj : ∀ (h : ℕ) (j : Fin u0), j ∈ D h →
      ∃ k : Fin (D h).card, (D h).orderEmbOfFin rfl k = j := by
    intro h j hjD
    have hr : j ∈ Set.range ((D h).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hjD
    exact hr
  have hframe_mem : ∀ (j : Fin u0), 12 ≤ j.val → hj j ≠ 0 →
      ∀ y ∈ Ico (e j - hj j) (e j - hj j + 6), y ∈ S_all := by
    intro j hj12 hz y hy
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj12⟩, ?_⟩
    unfold segOf
    rw [if_neg hz]
    exact hy
  have hdef_mem : ∀ (h : ℕ) (k : Fin (D h).card), 1 ≤ h → h ≤ 4 →
      ∀ y ∈ targetShape h (e ((D h).orderEmbOfFin rfl k) - h), y ∈ S_all := by
    intro h k h1 h4 y hy
    obtain ⟨hj12, hhj⟩ := hD_mem h k
    have hne : h ≠ 0 := by omega
    rw [targetShape, if_neg hne] at hy
    have hy' := (Finset.mem_erase.mp hy).2
    apply hframe_mem _ hj12 (by rw [hhj]; exact hne)
    rw [hhj]
    exact hy'
  have hpair_mem : ∀ q < surplus, ∀ y, cur_pair + 10 * q ≤ y → y < cur_pair + 10 * q + 10 →
      y ∈ S_all := by
    intro q hq y h1 h2
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
      (Finset.mem_union.mpr (Or.inl ?_)))))
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
  have hp4_mem : ∀ p < 2 * c2 + 3 * c3 + 5 * b, ∀ y ∈ targetShape 4 (p4Target p), y ∈ S_all := by
    intro p hp y hy
    dsimp only [p4Target] at hy
    split_ifs at hy with hpc
    · exact hdef_mem 4 ⟨p, hpc⟩ (by norm_num) (by norm_num) y hy
    · rw [targetShape, if_neg (by norm_num)] at hy
      have hy' := Finset.mem_Ico.mp (Finset.mem_erase.mp hy).2
      exact hpair_mem (p - c4) (by omega) y hy'.1 (by omega)
  have hp1_mem : ∀ p < 5 * a, ∀ y ∈ targetShape 1 (p1Target p), y ∈ S_all := by
    intro p hp y hy
    dsimp only [p1Target] at hy
    split_ifs at hy with hpc
    · exact hdef_mem 1 ⟨p, hpc⟩ (by norm_num) (by norm_num) y hy
    · rw [targetShape, if_neg (by norm_num)] at hy
      have hy' := Finset.mem_Ico.mp (Finset.mem_erase.mp hy).2
      exact hpair_mem (p - c1) (by omega) y (by omega) (by omega)
  have hp1_hit : ∀ p1 < 5 * a, ∃ s < tot, ∃ idx : Fin 29,
      (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 1 ∧ targetStart s idx.val = p1Target p1 := by
    intro p1 hp1
    have ht : slotTmpl c2 c3 a (c2 + c3 + p1 / 5) = 2 :=
      slotTmpl_2 (by omega) (by omega) (by omega)
    refine ⟨c2 + c3 + p1 / 5, by omega, ⟨24 + p1 % 5, by omega⟩, ?_, ?_⟩
    · rw [ht]
      exact hroles.2.2.2.2.2.2.2.2.2.2.1 ⟨24 + p1 % 5, by omega⟩ (show 24 ≤ 24 + p1 % 5 by omega)
    · dsimp only [targetStart]
      rw [if_neg (by rw [ht, ordLen_2]; omega), dif_neg (by omega), dif_neg (by omega),
        if_pos (by omega)]
      congr 1
      omega
  have hp4_hit : ∀ p4 < 2 * c2 + 3 * c3 + 5 * b, ∃ s < tot, ∃ idx : Fin 29,
      (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 4 ∧ targetStart s idx.val = p4Target p4 := by
    intro p4 hp4
    by_cases hA : p4 < 2 * c2
    · have ht : slotTmpl c2 c3 a (p4 / 2) = 0 := slotTmpl_0 (by omega)
      refine ⟨p4 / 2, by omega, ⟨27 + p4 % 2, by omega⟩, ?_, ?_⟩
      · rw [ht]
        rcases (by omega : p4 % 2 = 0 ∨ p4 % 2 = 1) with hm | hm
        · have h27 : 27 + p4 % 2 = 27 := by omega
          simp only [h27]
          exact hroles.2.2.1
        · have h28 : 27 + p4 % 2 = 28 := by omega
          simp only [h28]
          exact hroles.2.2.2.1
      · dsimp only [targetStart]
        rw [if_neg (by rw [ht, ordLen_0]; omega), dif_pos (by omega), if_neg (by omega)]
        congr 1
        omega
    · by_cases hB : p4 < 2 * c2 + 3 * c3
      · have ht : slotTmpl c2 c3 a (c2 + (p4 - 2 * c2) / 3) = 1 :=
          slotTmpl_1 (by omega) (by omega)
        refine ⟨c2 + (p4 - 2 * c2) / 3, by omega, ⟨26 + (p4 - 2 * c2) % 3, by omega⟩, ?_, ?_⟩
        · rw [ht]
          rcases (by omega : (p4 - 2 * c2) % 3 = 0 ∨ (p4 - 2 * c2) % 3 = 1 ∨
              (p4 - 2 * c2) % 3 = 2) with hm | hm | hm
          · have h' : 26 + (p4 - 2 * c2) % 3 = 26 := by omega
            simp only [h']
            exact hroles.2.2.2.2.2.2.1
          · have h' : 26 + (p4 - 2 * c2) % 3 = 27 := by omega
            simp only [h']
            exact hroles.2.2.2.2.2.2.2.1
          · have h' : 26 + (p4 - 2 * c2) % 3 = 28 := by omega
            simp only [h']
            exact hroles.2.2.2.2.2.2.2.2.1
        · dsimp only [targetStart]
          rw [if_neg (by rw [ht, ordLen_1]; omega), dif_neg (by omega), dif_pos (by omega),
            if_neg (by omega)]
          congr 1
          omega
      · have ht : slotTmpl c2 c3 a (c2 + c3 + a + (p4 - (2 * c2 + 3 * c3)) / 5) = 3 :=
          slotTmpl_3 (by omega) (by omega) (by omega)
        refine ⟨c2 + c3 + a + (p4 - (2 * c2 + 3 * c3)) / 5, by omega,
          ⟨24 + (p4 - (2 * c2 + 3 * c3)) % 5, by omega⟩, ?_, ?_⟩
        · rw [ht]
          exact hroles.2.2.2.2.2.2.2.2.2.2.2.2 ⟨24 + (p4 - (2 * c2 + 3 * c3)) % 5, by omega⟩
            (show 24 ≤ 24 + (p4 - (2 * c2 + 3 * c3)) % 5 by omega)
        · dsimp only [targetStart]
          rw [if_neg (by rw [ht, ordLen_3]; omega), dif_neg (by omega), dif_neg (by omega),
            if_neg (by omega)]
          congr 1
          omega
  have hSU_eq : SU = S_all := by
    rw [hSU_img_decomp]
    ext x
    constructor
    · -- LHS ⊆ S_all
      intro hx
      rcases Finset.mem_union.mp hx with hxU0 | hxCross
      · have himg : Finset.image e Finset.univ = SU0 := Finset.image_orderEmbOfFin_univ SU0 rfl
        have hmem_e : x ∈ Finset.image e Finset.univ := by rw [himg]; exact hxU0
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem_e
        by_cases hj12 : j.val < 12
        · rw [he_lt12' j hj12]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr hj12))
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have h25 := (he_ge12' j (by omega)).1
          have hh5 := (hhj_mod' j).1
          unfold segOf
          split_ifs <;> (rw [Finset.mem_Ico]; omega)
      · obtain ⟨⟨s, idx⟩, hp, hxt⟩ := Finset.mem_biUnion.mp hxCross
        have hs : s < tot := mem_slot_range hp
        have hidx := idx.isLt
        dsimp only at hxt
        by_cases hord : idx.val < ordLen (slotTmpl c2 c3 a s)
        · rw [slotEntry_ord_role _ idx hord, hts_ord s idx.val hord, targetShape,
            if_pos rfl] at hxt
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
            (Finset.mem_union.mpr (Or.inr ?_)))))
          refine Finset.mem_biUnion.mpr ⟨29 * s + idx.val, ?_, hxt⟩
          exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs,
            Finset.mem_image.mpr ⟨idx.val, Finset.mem_range.mpr hord, rfl⟩⟩
        · by_cases hs2 : s < c2
          · have ht0 : slotTmpl c2 c3 a s = 0 := slotTmpl_0 hs2
            have hidx_ge : 26 ≤ idx.val := by rw [ht0, ordLen_0] at hord; omega
            by_cases hi26 : idx.val = 26
            · have hh2 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 2 := by
                rw [ht0, hi26]; exact hroles.2.1
              have hts : targetStart s idx.val = e ((D 2).orderEmbOfFin rfl ⟨s, hs2⟩) - 2 := by
                dsimp only [targetStart]; rw [if_neg hord, dif_pos hs2, if_pos hi26]
              rw [hh2, hts] at hxt
              exact hdef_mem 2 ⟨s, hs2⟩ (by norm_num) (by norm_num) x hxt
            · have hh4 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 4 := by
                rw [ht0]
                rcases (by omega : idx.val = 27 ∨ idx.val = 28) with h | h <;> rw [h]
                · exact hroles.2.2.1
                · exact hroles.2.2.2.1
              have hts : targetStart s idx.val = p4Target (2 * s + (idx.val - 27)) := by
                dsimp only [targetStart]; rw [if_neg hord, dif_pos hs2, if_neg hi26]
              rw [hh4, hts] at hxt
              exact hp4_mem _ (by omega) x hxt
          · by_cases hs3 : s < c2 + c3
            · have ht1 : slotTmpl c2 c3 a s = 1 := slotTmpl_1 hs2 hs3
              have hidx_ge : 25 ≤ idx.val := by rw [ht1, ordLen_1] at hord; omega
              by_cases hi25 : idx.val = 25
              · have hh3 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 3 := by
                  rw [ht1, hi25]; exact hroles.2.2.2.2.2.1
                have hts : targetStart s idx.val =
                    e ((D 3).orderEmbOfFin rfl ⟨s - c2, by omega⟩) - 3 := by
                  dsimp only [targetStart]; rw [if_neg hord, dif_neg hs2, dif_pos hs3, if_pos hi25]
                rw [hh3, hts] at hxt
                exact hdef_mem 3 _ (by norm_num) (by norm_num) x hxt
              · have hh4 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 4 := by
                  rw [ht1]
                  rcases (by omega : idx.val = 26 ∨ idx.val = 27 ∨ idx.val = 28) with h | h | h <;>
                    rw [h]
                  · exact hroles.2.2.2.2.2.2.1
                  · exact hroles.2.2.2.2.2.2.2.1
                  · exact hroles.2.2.2.2.2.2.2.2.1
                have hts : targetStart s idx.val =
                    p4Target (2 * c2 + 3 * (s - c2) + (idx.val - 26)) := by
                  dsimp only [targetStart]; rw [if_neg hord, dif_neg hs2, dif_pos hs3, if_neg hi25]
                rw [hh4, hts] at hxt
                exact hp4_mem _ (by omega) x hxt
            · by_cases hsa : s < c2 + c3 + a
              · have ht2 : slotTmpl c2 c3 a s = 2 := slotTmpl_2 hs2 hs3 hsa
                have hidx_ge : 24 ≤ idx.val := by rw [ht2, ordLen_2] at hord; omega
                have hh1 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 1 := by
                  rw [ht2]; exact hroles.2.2.2.2.2.2.2.2.2.2.1 idx hidx_ge
                have hts : targetStart s idx.val = p1Target (5 * (s - (c2 + c3)) + (idx.val - 24)) := by
                  dsimp only [targetStart]; rw [if_neg hord, dif_neg hs2, dif_neg hs3, if_pos hsa]
                rw [hh1, hts] at hxt
                exact hp1_mem _ (by omega) x hxt
              · have ht3 : slotTmpl c2 c3 a s = 3 := slotTmpl_3 hs2 hs3 hsa
                have hidx_ge : 24 ≤ idx.val := by rw [ht3, ordLen_3] at hord; omega
                have hh4 : (slotEntry (slotTmpl c2 c3 a s) idx.val).1 = 4 := by
                  rw [ht3]; exact hroles.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx_ge
                have hts : targetStart s idx.val =
                    p4Target (2 * c2 + 3 * c3 + 5 * (s - (c2 + c3 + a)) + (idx.val - 24)) := by
                  dsimp only [targetStart]; rw [if_neg hord, dif_neg hs2, dif_neg hs3, if_neg hsa]
                rw [hh4, hts] at hxt
                exact hp4_mem _ (by omega) x hxt
    · -- S_all ⊆ LHS
      intro hx
      rcases Finset.mem_union.mp hx with hxBot | hxRest
      · exact Finset.mem_union.mpr (Or.inl (hSU0_bot x (Finset.mem_range.mp hxBot)))
      · rcases Finset.mem_union.mp hxRest with hxFrame | hxPO
        · obtain ⟨j, hjF, hxj⟩ := Finset.mem_biUnion.mp hxFrame
          have hj12 : 12 ≤ j.val := (Finset.mem_filter.mp hjF).2
          by_cases hxe : x = e j
          · rw [hxe]
            exact Finset.mem_union.mpr (Or.inl (Finset.orderEmbOfFin_mem SU0 rfl j))
          · have hh5 := (hhj_mod' j).1
            have h25 := (he_ge12' j hj12).1
            have hhz : hj j ≠ 0 := by
              intro hz
              unfold segOf at hxj
              rw [if_pos hz, Finset.mem_Ico] at hxj
              omega
            unfold segOf at hxj
            rw [if_neg hhz] at hxj
            have hx_ts : x ∈ targetShape (hj j) (e j - hj j) := by
              rw [targetShape, if_neg hhz, show e j - hj j + hj j = e j by omega]
              exact Finset.mem_erase.mpr ⟨hxe, hxj⟩
            rcases (by omega : hj j = 1 ∨ hj j = 2 ∨ hj j = 3 ∨ hj j = 4) with h1 | h2 | h3 | h4
            · obtain ⟨k, hk⟩ := hD_surj 1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj12, h1⟩)
              have hkl := k.isLt
              obtain ⟨s, hs, idx, hrole, hts⟩ := hp1_hit k.val (by omega)
              apply hR_of s hs idx
              rw [hrole, hts]
              dsimp only [p1Target]
              rw [dif_pos (show k.val < c1 by omega)]
              rw [h1] at hx_ts
              have hk' : (D 1).orderEmbOfFin rfl ⟨k.val, (show k.val < c1 by omega)⟩ = j := hk
              rw [hk']
              exact hx_ts
            · obtain ⟨k, hk⟩ := hD_surj 2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj12, h2⟩)
              have hkl := k.isLt
              have hs2 : k.val < c2 := by omega
              have ht0 : slotTmpl c2 c3 a k.val = 0 := slotTmpl_0 hs2
              apply hR_of k.val (by omega) ⟨26, by norm_num⟩
              show x ∈ targetShape (slotEntry (slotTmpl c2 c3 a k.val) 26).1 (targetStart k.val 26)
              have hrole : (slotEntry (slotTmpl c2 c3 a k.val) 26).1 = 2 := by
                rw [ht0]; exact hroles.2.1
              have hts : targetStart k.val 26 = e j - 2 := by
                dsimp only [targetStart]
                rw [if_neg (by rw [ht0, ordLen_0]; omega), dif_pos hs2, if_pos rfl]
                have hk' : (D 2).orderEmbOfFin rfl ⟨k.val, hs2⟩ = j := hk
                rw [hk']
              rw [hrole, hts]
              rw [h2] at hx_ts
              exact hx_ts
            · obtain ⟨k, hk⟩ := hD_surj 3 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj12, h3⟩)
              have hkl := k.isLt
              have hs3 : c2 + k.val < c2 + c3 := by omega
              have ht1 : slotTmpl c2 c3 a (c2 + k.val) = 1 := slotTmpl_1 (by omega) hs3
              apply hR_of (c2 + k.val) (by omega) ⟨25, by norm_num⟩
              show x ∈ targetShape (slotEntry (slotTmpl c2 c3 a (c2 + k.val)) 25).1
                (targetStart (c2 + k.val) 25)
              have hrole : (slotEntry (slotTmpl c2 c3 a (c2 + k.val)) 25).1 = 3 := by
                rw [ht1]; exact hroles.2.2.2.2.2.1
              have hts : targetStart (c2 + k.val) 25 = e j - 3 := by
                dsimp only [targetStart]
                rw [if_neg (by rw [ht1, ordLen_1]; omega), dif_neg (by omega), dif_pos hs3,
                  if_pos rfl]
                have hk' : ∀ (hm : c2 + k.val - c2 < (D 3).card),
                    (D 3).orderEmbOfFin rfl ⟨c2 + k.val - c2, hm⟩ = j := by
                  intro hm
                  rw [← hk]
                  congr 1
                  exact Fin.ext (show c2 + k.val - c2 = k.val by omega)
                rw [hk']
              rw [hrole, hts]
              rw [h3] at hx_ts
              exact hx_ts
            · obtain ⟨k, hk⟩ := hD_surj 4 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj12, h4⟩)
              have hkl := k.isLt
              obtain ⟨s, hs, idx, hrole, hts⟩ := hp4_hit k.val (by omega)
              apply hR_of s hs idx
              rw [hrole, hts]
              dsimp only [p4Target]
              rw [dif_pos (show k.val < c4 by omega)]
              rw [h4] at hx_ts
              have hk' : (D 4).orderEmbOfFin rfl ⟨k.val, (show k.val < c4 by omega)⟩ = j := hk
              rw [hk']
              exact hx_ts
        · rcases Finset.mem_union.mp hxPO with hxPair | hxOrd
          · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hxPair
            rw [Finset.mem_range] at hq
            rw [← (P4_union_P1 (cur_pair + 10 * q)).1] at hxq
            rcases Finset.mem_union.mp hxq with hx4 | hx1
            · obtain ⟨s, hs, idx, hrole, hts⟩ := hp4_hit (c4 + q) (by omega)
              apply hR_of s hs idx
              rw [hrole, hts]
              dsimp only [p4Target]
              rw [dif_neg (by omega), show c4 + q - c4 = q by omega, targetShape,
                if_neg (by norm_num)]
              exact hx4
            · obtain ⟨s, hs, idx, hrole, hts⟩ := hp1_hit (c1 + q) (by omega)
              apply hR_of s hs idx
              rw [hrole, hts]
              dsimp only [p1Target]
              rw [dif_neg (by omega), show c1 + q - c1 = q by omega, targetShape,
                if_neg (by norm_num)]
              exact hx1
          · obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hxOrd
            simp only [ordMaskSet, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_image] at hm
            obtain ⟨s, hs, idxv, hidxv, rfl⟩ := hm
            have hidx29 : idxv < 29 := by
              have : ordLen (slotTmpl c2 c3 a s) ≤ 26 := by unfold ordLen; split_ifs <;> omega
              omega
            apply hR_of s hs ⟨idxv, hidx29⟩
            show x ∈ targetShape (slotEntry (slotTmpl c2 c3 a s) idxv).1 (targetStart s idxv)
            rw [slotEntry_ord_role _ ⟨idxv, hidx29⟩ hidxv, hts_ord s idxv hidxv, targetShape,
              if_pos rfl]
            exact hxm
  -- Step 7: pigeonhole injectivity and final assembly.
  have hU_injOn : Set.InjOn (fun p : ℕ × ℕ => nb n (gFOf W tot c2 c3 a sh g0) p.1 p.2)
      (U_set n 0 0 (POf n W tot) : Set (ℕ × ℕ)) := by
    apply Finset.injOn_of_card_image_eq
    change SU.card = (U_set n 0 0 (POf n W tot)).card
    rw [hSU_eq, hS_all_card, hU_card]
  apply assemble_from_SU n (by omega) 0 0 (POf n W tot) (gFOf W tot c2 c3 a sh g0) hP_in hP_base
  · intro i j i' j' hi hj_r hi' hj_r' hc hc' heq
    have hp : (i, j) ∈ U_set n 0 0 (POf n W tot) := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj_r⟩, hc⟩
    have hq : (i', j') ∈ U_set n 0 0 (POf n W tot) := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_range.mpr hj_r'⟩, hc'⟩
    have := hU_injOn hp hq heq
    exact ⟨(Prod.ext_iff.mp this).1, (Prod.ext_iff.mp this).2⟩
  · intro i j hi hj_r hc
    have hmem : nb n (gFOf W tot c2 c3 a sh g0) i j ∈ SU := Finset.mem_image.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_range.mpr hj_r⟩, hc⟩, rfl⟩
    rw [hSU_eq] at hmem
    exact hS_all_lt _ hmem
  · change ∀ x ∈ SU, (SU.filter (· < x)).card % 5 = x % 5
    rw [hSU_eq]
    exact hS_all_rank
  · rw [hbdry_gF, hbdry]
    split_ifs <;> omega

end A340630Glue

/-! ### Final assembly: the universal construction for all `n ≥ 26000`. -/

namespace A340630Final
open OMA.S_oeis_a340630

theorem main_grid (n : ℕ) (hn : 26000 ≤ n) :
    ∃ M : Fin n → Fin n → ℕ, IsValidGrid M ∧
      gridSum M ≤ Nat.ceil (((n : ℚ) ^ 4 - (n : ℚ) ^ 2 + 14) / 10) :=
  A340630Glue.assemble_template_glue n hn (A340630FrameBridge.g0 n)
    (fun _ _ _ _ hP hd => A340630FrameBridge.g0_b2_eq_f0 hP hd)
    (A340630FrameBridge.bdry_g0 (by omega))
    (A340630FrameBridge.g0_U0_inj (by omega))
    (A340630FrameBridge.g0_bot12_exists (by omega))
    (A340630FrameBridge.g0_rest_lo (by omega))
    (A340630FrameBridge.g0_rest_hi (by omega))
    (A340630FrameBridge.g0_rest_gap (by omega))

end A340630Final

theorem OMA.solution : OMA.R_oeis_a340630_R1.H2 :=
  ⟨26000, fun n hn _ _ => A340630Final.main_grid n (by omega)⟩

import OMAReductions.R_oeis_a188788_R1

-- Step oeis-a188788.R1.H1: (1 - x)^5 A(x) = numerator, i.e. the fifth difference of A188788
-- vanishes from index 9 on and equals the stated numerator below it.
-- Proof: every leaf of the walk enumeration `extend` contributes a product of four factors
-- ((n : ℤ) - span).toNat; all spans are at most 4 (checked by the kernel on the finite walk tree,
-- `allOK`), so for n ≥ 4 each leaf is a polynomial of degree 4 in n and its fifth difference is 0.
-- The fifth difference is linear, so it vanishes on the whole sum (induction on the walk depth).
-- The values n ≤ 8 are checked by the kernel.
-- Written by @poyih (Claude Code, claude-opus-5-5).

open OMA.S_oeis_a188788

namespace OMA.Step_oeis_a188788_R1_H1

/-- The fifth forward difference of `f` vanishes at every `k ≥ 4`. -/
def EvQ (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (f (k + 5) : ℤ) - 5 * (f (k + 4) : ℤ) + 10 * (f (k + 3) : ℤ) - 10 * (f (k + 2) : ℤ)
      + 5 * (f (k + 1) : ℤ) - (f k : ℤ) = 0

/-- The span of coordinate `i` of a visited list, exactly as in `translations`. -/
def spanI (v : List Point) (i : ℕ) : ℤ :=
  v.foldl (fun a p => max a (coord p i)) 0 - v.foldl (fun a p => min a (coord p i)) 0

/-- Every coordinate span of a leaf is at most 4. -/
def leafOK (v : List Point) : Bool :=
  (List.range 4).all fun i => decide (spanI v i ≤ 4)

/-- `leafOK` holds at every leaf of the enumeration tree of `extend` (independent of `n`). -/
def allOK : ℕ → ℕ → Point → List Point → Bool
  | 0, _, _, v => leafOK v
  | m + 1, h, p, v =>
    ((List.range h).all fun i =>
        (decide (shift p 1 i ∈ v) || allOK m h (shift p 1 i) (shift p 1 i :: v)) &&
        (decide (shift p (-1) i ∈ v) || allOK m h (shift p (-1) i) (shift p (-1) i :: v))) &&
      (decide (4 ≤ h) || (decide (shift p 1 h ∈ v) ||
        allOK m (h + 1) (shift p 1 h) (shift p 1 h :: v)))

theorem EvQ_of_eq {f g : ℕ → ℕ} (e : f = g) (hg : EvQ g) : EvQ f := by
  subst e
  exact hg

theorem EvQ_zero : EvQ (fun _ => 0) := by
  intro k hk
  simp

theorem EvQ_add {f g : ℕ → ℕ} (hf : EvQ f) (hg : EvQ g) : EvQ (fun n => f n + g n) := by
  intro k hk
  have h1 := hf k hk
  have h2 := hg k hk
  simp only [Nat.cast_add]
  linarith

theorem EvQ_const_mul (c : ℕ) {f : ℕ → ℕ} (hf : EvQ f) : EvQ (fun n => c * f n) := by
  intro k hk
  have h1 := hf k hk
  simp only [Nat.cast_mul]
  linear_combination (c : ℤ) * h1

theorem EvQ_sum (s : Finset ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ i ∈ s, EvQ (F i)) :
    EvQ (fun n => ∑ i ∈ s, F i n) := by
  intro k hk
  have h : ∑ i ∈ s, ((F i (k + 5) : ℤ) - 5 * (F i (k + 4) : ℤ) + 10 * (F i (k + 3) : ℤ)
      - 10 * (F i (k + 2) : ℤ) + 5 * (F i (k + 1) : ℤ) - (F i k : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi => hF i hi k hk
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  simp only [Nat.cast_sum, Finset.mul_sum]
  first
    | linarith
    | exact h
    | (simp only [← Finset.mul_sum] at h ⊢; linarith)

theorem EvQ_ite_zero (P : Prop) [Decidable P] (f : ℕ → ℕ) (hf : ¬P → EvQ f) :
    EvQ (fun n => if P then 0 else f n) := by
  intro k hk
  by_cases hP : P
  · have e : ∀ n, (if P then 0 else f n) = 0 := fun n => if_pos hP
    simp [e]
  · have e : ∀ n, (if P then 0 else f n) = f n := fun n => if_neg hP
    simp only [e]
    exact hf hP k hk

theorem EvQ_ite_const (P : Prop) [Decidable P] (f : ℕ → ℕ) (hf : P → EvQ f) :
    EvQ (fun n => if P then f n else 0) := by
  intro k hk
  by_cases hP : P
  · have e : ∀ n, (if P then f n else 0) = f n := fun n => if_pos hP
    simp only [e]
    exact hf hP k hk
  · have e : ∀ n, (if P then f n else 0) = 0 := fun n => if_neg hP
    simp [e]

/-- A leaf: for `n ≥ 4` the translation count is a product of four linear factors. -/
theorem EvQ_translations (v : List Point) (hv : leafOK v = true) :
    EvQ (fun n => translations n v) := by
  have hs : ∀ i, i < 4 → spanI v i ≤ 4 := by
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
  have key : ∀ n : ℕ, 4 ≤ n →
      (translations n v : ℤ) = ∏ i ∈ Finset.range 4, ((n : ℤ) - spanI v i) := by
    intro n hn
    unfold translations
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hsi : spanI v i ≤ 4 := hs i (Finset.mem_range.mp hi)
    have h0 : (0 : ℤ) ≤ (n : ℤ) - spanI v i := by omega
    exact Int.toNat_of_nonneg h0
  intro k hk
  show (translations (k + 5) v : ℤ) - 5 * (translations (k + 4) v : ℤ)
      + 10 * (translations (k + 3) v : ℤ) - 10 * (translations (k + 2) v : ℤ)
      + 5 * (translations (k + 1) v : ℤ) - (translations k v : ℤ) = 0
  rw [key (k + 5) (by omega), key (k + 4) (by omega), key (k + 3) (by omega),
    key (k + 2) (by omega), key (k + 1) (by omega), key k hk]
  first
    | (simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; ring1)
    | (simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add,
        Nat.cast_ofNat]; ring1)
    | (norm_num [Finset.prod_range_succ]; ring1)
    | (simp [Finset.prod_range_succ]; ring1)

/-- Induction on the walk depth: the fifth difference vanishes on the whole enumeration. -/
theorem extend_Ev : ∀ (m h : ℕ) (p : Point) (v : List Point), allOK m h p v = true →
    EvQ (fun n => extend n m h p v) := by
  intro m
  induction m with
  | zero =>
    intro h p v hok
    have hv : leafOK v = true := hok
    have e : (fun n => extend n 0 h p v) = fun n => translations n v := by
      funext n
      rfl
    exact EvQ_of_eq e (EvQ_translations v hv)
  | succ m ih =>
    intro h p v hok
    have hok' := hok
    simp only [allOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at hok'
    obtain ⟨hA, hB⟩ := hok'
    have e : (fun n => extend n (m + 1) h p v) = fun n =>
        (∑ i ∈ Finset.range h,
          ((if shift p 1 i ∈ v then 0 else extend n m h (shift p 1 i) (shift p 1 i :: v)) +
            (if shift p (-1) i ∈ v then 0
              else extend n m h (shift p (-1) i) (shift p (-1) i :: v)))) +
        (if h < 4 then 2 * (4 - h) *
            (if shift p 1 h ∈ v then 0 else extend n m (h + 1) (shift p 1 h) (shift p 1 h :: v))
          else 0) := by
      funext n
      rfl
    refine EvQ_of_eq e ?_
    apply EvQ_add
    · apply EvQ_sum
      intro i hi
      have hx := hA i (Finset.mem_range.mp hi)
      apply EvQ_add
      · apply EvQ_ite_zero
        intro hq
        apply ih
        tauto
      · apply EvQ_ite_zero
        intro hq
        apply ih
        tauto
    · apply EvQ_ite_const
      intro h4
      apply EvQ_const_mul
      apply EvQ_ite_zero
      intro hq
      apply ih
      have h4' : ¬ 4 ≤ h := by omega
      tauto

end OMA.Step_oeis_a188788_R1_H1

open OMA.Step_oeis_a188788_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a188788_R1.H1 := by
  intro n
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> decide +kernel
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have hok : allOK 4 0 (0, 0, 0, 0) [(0, 0, 0, 0)] = true := by decide +kernel
    have hEv := extend_Ev 4 0 (0, 0, 0, 0) [(0, 0, 0, 0)] hok (j + 4) (by omega)
    have hnum : numerator (j + 9) = 0 := by
      unfold numerator
      split_ifs <;> omega
    have hlag : ∀ d : ℕ, d ≤ 5 →
        lag d (j + 9) = OMA.S_oeis_a188788.sequence (j + 9 - d) := by
      intro d hd
      unfold lag
      rw [if_pos (show d ≤ j + 9 by omega)]
    rw [hlag 0 (by norm_num), hlag 1 (by norm_num), hlag 2 (by norm_num), hlag 3 (by norm_num),
      hlag 4 (by norm_num), hlag 5 le_rfl, hnum]
    have i0 : j + 9 - 0 = j + 4 + 5 := by omega
    have i1 : j + 9 - 1 = j + 4 + 4 := by omega
    have i2 : j + 9 - 2 = j + 4 + 3 := by omega
    have i3 : j + 9 - 3 = j + 4 + 2 := by omega
    have i4 : j + 9 - 4 = j + 4 + 1 := by omega
    have i5 : j + 9 - 5 = j + 4 := by omega
    rw [i0, i1, i2, i3, i4, i5]
    exact hEv

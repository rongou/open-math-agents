import OMAReductions.R_Erdos1135_erdos_1135_R3

/-!
For the shortcut map an injective orbit visits [0,8192^r) at most
3 * 6561^r times. At length 13r the parity mass controls the words
with more than 8r odd steps. The other words have small endpoints,
which are distinct along such an orbit. Summing over shells shows
that both the reciprocals and the inverse slopes are summable.

For related discussion of reciprocal sums, see MathOverflow 513539.

The two remaining questions concern divergence of an explicit series
and divisibility for a finite set of residues at each possible period.
The kernel checks descent through 100000 in the relevant classes and
excludes periods with fewer than 971 odd steps above that cutoff.

Parity counting and the approach to short periods are adapted from
@ubuwaits, Erdos1135.erdos_1135.R2, with sources marked below.
-/

-- Reduction Erdos1135.erdos_1135.R3.H1.R2 of step Erdos1135.erdos_1135.R3.H1
-- Credit: @Eloitor

namespace OMA.R_Erdos1135_erdos_1135_R3_H1_R2

open Function Finset CollatzConjecture

/-- Divergence test for the inverse slopes of the parity prefixes. -/
def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 100000 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 243 ∉ ([10, 91] : List ℕ) →
    n % 2187 ∉ ([1162, 1333, 1891, 2062] : List ℕ) →
    ¬ Summable (fun k : ℕ => (2 : ℝ) ^ k /
      3 ^ ((range k).filter fun i => T^[i] n % 2 = 1).card)

/-- A finite divisibility test at each period. A residue r determines
both the slope and the intercept. If the congruence permits a fixed
point, its quotient on division by 2^k is uniquely determined. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ k : ℕ, ∀ r : Fin (2 ^ k),
    let s := ((range k).filter fun i => T^[i] r.val % 2 = 1).card
    let D := 2 ^ k - 3 ^ s
    let b := T^[k] r.val
    r.val % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) →
    971 ≤ s → 3 ^ s < 2 ^ k → 2 ^ k * 100000 ^ s ≤ 300001 ^ s →
    r.val ≤ b → D ∣ b - r.val → 2 ^ k * ((b - r.val) / D) + r.val ≤ 100000

section Counting

variable {T : ℕ → ℕ} {oddCount : ℕ → ℕ → ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1135.erdos_1135.R2.lean#L380-L386 (via LTS Wiki)
lemma count_last
    (hcdef : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card) (k n : ℕ) : oddCount (k + 1) n = oddCount k n + T^[k] n % 2 := by
  simp only [hcdef, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem, h]
    exact fun hi => (lt_irrefl k) (mem_range.mp (mem_filter.mp hi).1)
  · rw [show T^[k] n % 2 = 0 by omega, Nat.add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1135.erdos_1135.R2.lean#L388-L392 (via LTS Wiki)
lemma count_first
    (hcdef : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card) (k n : ℕ) : oddCount (k + 1) n = n % 2 + oddCount k (T n) := by
  induction k with
  | zero => rw [count_last hcdef]; simp [hcdef]
  | succ k ih => rw [count_last hcdef, ih, iterate_succ_apply, count_last hcdef k (T n), Nat.add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1135.erdos_1135.R2.lean#L396-L420 (via LTS Wiki)
lemma lift_word
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hcdef : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card) (k n q : ℕ) :
    oddCount k (2 ^ k * q + n) = oddCount k n ∧
    T^[k] (2 ^ k * q + n) = 3 ^ oddCount k n * q + T^[k] n := by
  have first (v n : ℕ) : T (2 * v + n) = 3 ^ (n % 2) * v + T n := by
    by_cases h : n % 2 = 0
    · simp [hT, Nat.add_mod, h]
      omega
    · have h1 : n % 2 = 1 := by omega
      simp [hT, h1]
      omega
  induction k generalizing n q with
  | zero => simp [hcdef]
  | succ k ih =>
    have hre : 2 ^ (k + 1) * q + n = 2 * (2 ^ k * q) + n := by ring
    have hstep : T (2 ^ (k + 1) * q + n) = 2 ^ k * (3 ^ (n % 2) * q) + T n := by
      rw [hre, first]
      ring
    have hpar : (2 ^ (k + 1) * q + n) % 2 = n % 2 := by rw [hre]; omega
    obtain ⟨hc, hv⟩ := ih (T n) (3 ^ (n % 2) * q)
    constructor
    · rw [count_first hcdef, count_first hcdef k n, hpar, hstep, hc]
    · rw [iterate_succ_apply, hstep, hv, iterate_succ_apply T k n, count_first hcdef, pow_add]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1135.erdos_1135.R2.lean#L422-L432 (via LTS Wiki)
lemma lift_mass
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hcdef : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card) (k n : ℕ) :
    2 ^ oddCount (k + 1) n + 2 ^ oddCount (k + 1) (2 ^ k + n) = 3 * 2 ^ oddCount k n := by
  obtain ⟨hc, hv⟩ := lift_word hT hcdef k n 1
  simp only [mul_one] at hc hv
  rw [count_last hcdef, count_last hcdef, hc, hv, pow_add, pow_add]
  have hodd : 3 ^ oddCount k n % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
  · rw [show (3 ^ oddCount k n + T^[k] n) % 2 = 1 by omega, h]; ring
  · rw [show (3 ^ oddCount k n + T^[k] n) % 2 = 0 by omega, h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1135.erdos_1135.R2.lean#L435-L444 (via LTS Wiki)
lemma parity_mass
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hcdef : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card) (k : ℕ) : (∑ n ∈ range (2 ^ k), 2 ^ oddCount k n) = 3 ^ k := by
  induction k with
  | zero => simp [hcdef]
  | succ k ih =>
    rw [pow_succ (2 : ℕ), Nat.mul_two, sum_range_add, ← sum_add_distrib]
    calc
      _ = ∑ n ∈ range (2 ^ k), 3 * 2 ^ oddCount k n := sum_congr rfl (fun i _ => lift_mass hT hcdef k i)
      _ = _ := by rw [← mul_sum, ih, pow_succ]; ring

/-- The additions from all the odd steps cost strictly less than one
extra copy of the slope numerator after division by the denominator. -/
lemma endpoint_bound
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (k n : ℕ) :
    2 ^ k * T^[k] n ≤ 3 ^ oddCount k n * (n + 2 ^ k) := by
  induction k with
  | zero => simp [hc]
  | succ k ih =>
    have step : 2 * T (T^[k] n) ≤ 3 ^ (T^[k] n % 2) * T^[k] n + 1 := by
      generalize T^[k] n = v
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp only [hT, h] <;> norm_num <;> omega
    rw [iterate_succ_apply', count_last hc, pow_add 3]
    let a := 3 ^ (T^[k] n % 2)
    let b := 3 ^ oddCount k n
    have hab : 1 ≤ b * a := by dsimp [a, b]; exact Nat.succ_le_of_lt (by positivity)
    calc
      _ = 2 ^ k * (2 * T (T^[k] n)) := by ring
      _ ≤ 2 ^ k * (a * T^[k] n + 1) := Nat.mul_le_mul_left _ step
      _ = a * (2 ^ k * T^[k] n) + 2 ^ k * 1 := by ring
      _ ≤ a * (b * (n + 2 ^ k)) + 2 ^ k * (b * a) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ hab)
      _ = b * a * (n + 2 ^ (k + 1)) := by ring

/-- In a block with many odd steps, charge the starting value to the
parity mass. Otherwise charge the endpoint to a much shorter interval.
Both charges are injective even when the visits are far apart in time. -/
lemma visit_bound
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (n r : ℕ) (S : Finset ℕ) (hi : Injective (fun i : ℕ => T^[i] n))
    (hb : ∀ i ∈ S, T^[i] n < 8192 ^ r) :
    S.card ≤ 3 * 6561 ^ r := by
  let k := 13 * r
  let x := fun i : ℕ => T^[i] n
  let P := fun i => 8 * r < oddCount k (x i)
  let A := S.filter P
  let B := S.filter (fun i => ¬ P i)
  have he : 8192 ^ r = 2 ^ k := by dsimp [k]; rw [pow_mul]; rfl
  have ha : A.image x ⊆ range (2 ^ k) := by
    intro m hm
    obtain ⟨i, hiA, rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (he ▸ hb i (mem_filter.mp hiA).1)
  have large : A.card ≤ 6561 ^ r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (8*r) by positivity)
    calc
      _ = ∑ _m ∈ A.image x, 2 ^ (8*r) := by
        rw [sum_const, card_image_of_injective _ hi, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ m ∈ A.image x, 2 ^ oddCount k m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨i, hiA, rfl⟩ := mem_image.mp hm
        exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (mem_filter.mp hiA).2)
      _ ≤ ∑ m ∈ range (2 ^ k), 2 ^ oddCount k m :=
        sum_le_sum_of_subset_of_nonneg ha (by simp)
      _ = 3 ^ k := parity_mass hT hc k
      _ ≤ 2 ^ (8*r) * 6561 ^ r := by
        dsimp [k]
        rw [pow_mul, pow_mul 2, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  have small : B.card ≤ 2 * 6561 ^ r := by
    let y := fun i => x (k + i)
    have hy : Injective y := fun i j h => Nat.add_left_cancel (hi h)
    have sub : B.image y ⊆ range (2 * 6561 ^ r) := by
      intro m hm
      obtain ⟨i, hiB, rfl⟩ := mem_image.mp hm
      have hx : x i < 2 ^ k := he ▸ hb i (mem_filter.mp hiB).1
      have hc' : oddCount k (x i) ≤ 8*r := le_of_not_gt (mem_filter.mp hiB).2
      have hm' : 3 ^ oddCount k (x i) ≤ 6561 ^ r := by
        exact (Nat.pow_le_pow_right (by decide) hc').trans_eq (by rw [pow_mul]; rfl)
      apply mem_range.mpr
      dsimp [y, x]
      rw [iterate_add_apply]
      apply Nat.lt_of_mul_lt_mul_left
      calc
        2 ^ k * T^[k] (x i) ≤ _ := endpoint_bound hT hc k (x i)
        _ ≤ 6561 ^ r * (x i + 2 ^ k) := Nat.mul_le_mul_right _ hm'
        _ < 6561 ^ r * (2 ^ k + 2 ^ k) :=
          Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hx _) (by positivity)
        _ = 2 ^ k * (2 * 6561 ^ r) := by ring
    simpa only [card_range, card_image_of_injective _ hy] using card_le_card sub
  have split : A.card + B.card = S.card := card_filter_add_card_filter_not P
  omega

end Counting

/-- The bound on visits gives a geometric majorant on successive shells.
The constant is uniform in the orbit and in the finite set of times. -/
lemma shell_sum (x : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (hv : ∀ r (S : Finset ℕ), (∀ i ∈ S, x i < 8192 ^ r) → S.card ≤ 3 * 6561 ^ r)
    (r : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, x i < 8192 ^ r) :
    ∑ i ∈ S, (x i : ℝ)⁻¹ ≤ 100000 * (1 - (6561 / 8192 : ℝ) ^ r) := by
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := hs i hi
      simp only [pow_zero] at this
      exact Nat.not_lt_of_le (hx i) this
    simp [he]
  | succ r ih =>
    let P := fun i => x i < 8192 ^ r
    let B := S.filter (fun i => ¬ P i)
    have hcard : (B.card : ℝ) ≤ 3 * (6561 : ℝ) ^ (r + 1) := by
      exact_mod_cast hv (r + 1) B (fun i hi => hs i (mem_filter.mp hi).1)
    have hlarge : ∑ i ∈ B, (x i : ℝ)⁻¹ ≤ 3 * 6561 * (6561 / 8192 : ℝ) ^ r := by
      calc
        _ ≤ ∑ _i ∈ B, ((8192 : ℝ) ^ r)⁻¹ := by
          apply sum_le_sum
          intro i hi
          have hi' : 8192 ^ r ≤ x i := le_of_not_gt (mem_filter.mp hi).2
          exact inv_anti₀ (by positivity) (by exact_mod_cast hi')
        _ = (B.card : ℝ) * ((8192 : ℝ) ^ r)⁻¹ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (6561 : ℝ) ^ (r + 1)) * ((8192 : ℝ) ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by rw [div_pow]; ring
    have hsmall := ih (S.filter P) (fun i hi => (mem_filter.mp hi).2)
    rw [← sum_filter_add_sum_filter_not S P]
    refine (add_le_add hsmall hlarge).trans ?_
    rw [pow_succ]
    linarith [show 0 ≤ (6561 / 8192 : ℝ) ^ r by positivity]

lemma reciprocal_sum (x : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (hv : ∀ r (S : Finset ℕ), (∀ i ∈ S, x i < 8192 ^ r) → S.card ≤ 3 * 6561 ^ r) :
    Summable (fun i => (x i : ℝ)⁻¹) := by
  apply summable_of_sum_le (c := 100000) (fun i => by dsimp; positivity)
  intro S
  let r := S.sup x
  have hs : ∀ i ∈ S, x i < 8192 ^ r :=
    fun i hi => lt_of_le_of_lt (le_sup (f := x) hi) (Nat.lt_pow_self (by decide))
  refine (shell_sum x hx hv r S hs).trans ?_
  linarith [show 0 ≤ (6561 / 8192 : ℝ) ^ r by positivity]

/-- The inverse of the linear part, times the current value, increases
by a factor of at most exp(1/x) at a visit to x. -/
lemma slope_product (x o : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (ho : o 0 = 0) (hs : ∀ i, o (i+1) = o i + x i % 2)
    (ht : ∀ i, 2 * x (i+1) ≤ 3 ^ (x i % 2) * (x i + 1)) (k : ℕ) :
    (x k : ℝ) * ((2 : ℝ) ^ k / 3 ^ o k) ≤
      (x 0 : ℝ) * Real.exp (∑ i ∈ range k, (x i : ℝ)⁻¹) := by
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    have hp : (0 : ℝ) < x k := by exact_mod_cast hx k
    have hc : (x k : ℝ) + 1 ≤ x k * Real.exp (x k : ℝ)⁻¹ := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x k : ℝ)⁻¹) hp.le
      rw [mul_add, mul_inv_cancel₀ hp.ne', mul_one, add_comm] at h
      exact h
    have step : 2 * (x (k+1) : ℝ) ≤ 3 ^ (x k % 2) * ((x k : ℝ) + 1) := by
      exact_mod_cast ht k
    rw [hs, pow_add, pow_succ, sum_range_succ, Real.exp_add, ← mul_assoc (x 0 : ℝ)]
    calc
      _ = (2 * (x (k+1) : ℝ)) * (2 ^ k / (3 ^ o k * 3 ^ (x k % 2))) := by ring
      _ ≤ (3 ^ (x k % 2) * ((x k : ℝ) + 1)) * (2 ^ k / (3 ^ o k * 3 ^ (x k % 2))) :=
        mul_le_mul_of_nonneg_right step (by positivity)
      _ = ((x k : ℝ) + 1) * (2 ^ k / 3 ^ o k) := by field_simp
      _ ≤ (x k * Real.exp (x k : ℝ)⁻¹) * (2 ^ k / 3 ^ o k) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((x k : ℝ) * (2 ^ k / 3 ^ o k)) * Real.exp (x k : ℝ)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

/-- An injective accelerated trajectory has summable inverse slopes. -/
lemma slope_sum {T : ℕ → ℕ} {oddCount : ℕ → ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, oddCount k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (n : ℕ) (hx : ∀ i : ℕ, 0 < T^[i] n) (hi : Injective (fun i : ℕ => T^[i] n)) :
    Summable (fun k : ℕ => (2 : ℝ) ^ k / 3 ^ oddCount k n) := by
  let x := fun i : ℕ => T^[i] n
  let f := fun i => (x i : ℝ)⁻¹
  have hf : Summable f := reciprocal_sum x hx (fun r S => visit_bound hT hc n r S hi)
  have ht (i : ℕ) : 2 * x (i+1) ≤ 3 ^ (x i % 2) * (x i + 1) := by
    change 2 * T^[i+1] n ≤ _
    rw [iterate_succ_apply', hT]
    change 2 * (if x i % 2 = 0 then x i / 2 else (3 * x i + 1) / 2) ≤ _
    rcases Nat.mod_two_eq_zero_or_one (x i) with h | h <;> rw [h] <;> norm_num <;> omega
  have h0 : oddCount 0 n = 0 := by simp [hc]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
    (hf.mul_left ((x 0 : ℝ) * Real.exp (∑' i, f i)))
  intro k
  have h := slope_product x (fun j => oddCount j n) hx h0 (fun j => count_last hc j n) ht k
  have hsum : ∑ i ∈ range k, (x i : ℝ)⁻¹ ≤ ∑' i, f i :=
    hf.sum_le_tsum _ (fun i _ => by positivity)
  have hp : (0 : ℝ) < x k := by exact_mod_cast hx k
  change _ ≤ _ * (x k : ℝ)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos1135.erdos_1135.R2.lean#L264-L271 (via LTS Wiki)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
lemma finite_certificate (T : ℕ → ℕ)
    (hT : T = fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) :
    ∀ q : Fin 391, ∀ b ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ),
      let n := 256 * q.val + b
      n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
      ∃ j : Fin 130, T^[j.val] n < n := by
  subst T
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos1135.erdos_1135.R2.lean#L273-L277 (via LTS Wiki)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
lemma power_gap : ∀ s : Fin 971,
    300001 ^ s.val < 2 ^ ((3 ^ s.val).log2 + 1) * 100000 ^ s.val := by
  decide +kernel

section Periods

variable {T : ℕ → ℕ} {o : ℕ → ℕ → ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos1135.erdos_1135.R2.lean#L240-L262 (via LTS Wiki)
/-- Squeeze the possible multiplier of a cycle lying above B. -/
lemma slope_window
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, o k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (B y : ℕ) (hl : ∀ i : ℕ, B ≤ T^[i] y) (k : ℕ) :
    3 ^ o k y * y ≤ 2 ^ k * T^[k] y ∧
    (2 ^ k * T^[k] y) * B ^ o k y ≤ (3 * B + 1) ^ o k y * y := by
  induction k with
  | zero => simp [hc]
  | succ k ih =>
    let v := T^[k] y
    have step : 2 * T v = if v % 2 = 1 then 3 * v + 1 else v := by
      rw [hT]
      split_ifs <;> omega
    rw [iterate_succ_apply', count_last hc, pow_succ 2, Nat.mul_assoc (2^k) 2, step]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · simp only [show T^[k] y % 2 = 0 from h, h, Nat.zero_ne_one, if_false, Nat.add_zero]
      exact ih
    · simp only [show T^[k] y % 2 = 1 from h, h, if_true, pow_succ]
      constructor
      · calc
          _ = 3 * (3 ^ o k y * y) := by ring
          _ ≤ 3 * (2 ^ k * v) := Nat.mul_le_mul_left _ ih.1
          _ ≤ 2 ^ k * (3 * v + 1) := by
            rw [mul_left_comm 3 (2 ^ k) v]
            exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      · have hv : B ≤ v := hl k
        have hmul : (3 * v + 1) * B ≤ (3 * B + 1) * v := by nlinarith
        calc
          _ = (2 ^ k * B ^ o k y) * ((3 * v + 1) * B) := by ring
          _ ≤ (2 ^ k * B ^ o k y) * ((3 * B + 1) * v) := Nat.mul_le_mul_left _ hmul
          _ = (3 * B + 1) * ((2 ^ k * v) * B ^ o k y) := by ring
          _ ≤ (3 * B + 1) * ((3 * B + 1) ^ o k y * y) := Nat.mul_le_mul_left _ ih.2
          _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos1135.erdos_1135.R2.lean#L279-L308 (via LTS Wiki)
lemma period_bounds
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, o k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (k y : ℕ) (hk : 0 < k) (hl : ∀ i : ℕ, 100000 < T^[i] y) (hf : T^[k] y = y) :
    971 ≤ o k y ∧ 3 ^ o k y < 2 ^ k ∧ 2 ^ k * 100000 ^ o k y ≤ 300001 ^ o k y := by
  obtain ⟨hlow, hhigh⟩ := slope_window hT hc 100000 y (fun i => (hl i).le) k
  rw [hf] at hlow
  rw [hf, mul_right_comm] at hhigh
  have hy : 100000 < y := hl 0
  have hp : 0 < y := by omega
  have hu : 2 ^ k * 100000 ^ o k y ≤ 300001 ^ o k y :=
    le_of_mul_le_mul_right hhigh hp
  have hle := le_of_mul_le_mul_right hlow hp
  have hlt : 3 ^ o k y < 2 ^ k := by
    have h3 : 3 ^ o k y % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2 : 2 ^ k % 2 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [pow_succ]
    omega
  refine ⟨?_, hlt, hu⟩
  by_contra! hsmall
  have hg := power_gap ⟨o k y, hsmall⟩
  have hlog := (Nat.log2_lt (by positivity : 3 ^ o k y ≠ 0)).mpr hlt
  have hpow : 2 ^ ((3 ^ o k y).log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlog
  exact (not_lt_of_ge hu) (lt_of_lt_of_le hg (Nat.mul_le_mul_right _ hpow))

/-- The minimum of a shortcut cycle must also survive the parent's
ordinary-step sieve. The intermediate odd outputs only increase. -/
lemma shortcut_floor
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (m y : ℕ) (hmin : ∀ i : ℕ, m ≤ T^[i] y) (j : ℕ) :
    m ≤ collatzStep^[j] y := by
  induction j using Nat.strong_induction_on generalizing y with
  | h j ih =>
    have hy : m ≤ y := hmin 0
    have hnext (i : ℕ) : m ≤ T^[i] (T y) := hmin (i + 1)
    cases j with
    | zero => exact hy
    | succ j =>
      by_cases he : y % 2 = 0
      · have ht : collatzStep y = T y := by simp [hT, collatzStep, Nat.even_iff, he]
        rw [iterate_succ_apply, ht]
        exact ih j (by omega) _ hnext
      · have ht : collatzStep y = 3 * y + 1 := by simp [collatzStep, Nat.even_iff, he]
        cases j with
        | zero => change m ≤ collatzStep y; rw [ht]; omega
        | succ j =>
          have he' : (3 * y + 1) % 2 = 0 := by omega
          have ht' : collatzStep (collatzStep y) = T y := by
            rw [ht]
            simp [collatzStep, Nat.even_iff, he', hT, he]
          rw [iterate_succ_apply, iterate_succ_apply, ht']
          exact ih j (by omega) _ hnext

lemma exclude_minimum (h2 : H2)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (hc : ∀ k n, o k n = ((range k).filter fun i => T^[i] n % 2 = 1).card)
    (k y : ℕ) (hk : 0 < k) (hy : 100000 < y) (hf : T^[k] y = y)
    (hmin : ∀ i : ℕ, y ≤ T^[i] y) : False := by
  obtain ⟨hs, hlt, hu⟩ := period_bounds hT hc k y hk (fun i => hy.trans_le (hmin i)) hf
  have hres : y % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) := by
    by_contra hn
    obtain ⟨j, hj⟩ := OMA.R_Erdos1135_erdos_1135_R3.forward_descent (n := y) (by omega) hn
    exact (shortcut_floor hT y y hmin j).not_gt hj
  let r : Fin (2 ^ k) := ⟨y % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  let q := y / 2 ^ k
  have hyq : 2 ^ k * q + r.val = y := Nat.div_add_mod y _
  obtain ⟨hcount, hvalue⟩ := lift_word hT hc k r.val q
  rw [hyq] at hcount
  rw [hyq, hf, ← hcount] at hvalue
  have hsk : o k y ≤ k := by rw [hc]; exact (card_filter_le _ _).trans_eq (card_range _)
  have he : r.val % 256 = y % 256 :=
    Nat.mod_mod_of_dvd _ (show 2 ^ 8 ∣ 2 ^ k from pow_dvd_pow 2 (by omega))
  let D := 2 ^ k - 3 ^ o k y
  have hD : 0 < D := Nat.sub_pos_of_lt hlt
  have hb : T^[k] r.val = D * q + r.val := by
    have hcq : 2 ^ k * q = D * q + 3 ^ o k y * q := by
      rw [← add_mul, Nat.sub_add_cancel hlt.le]
    omega
  have hsub : T^[k] r.val - r.val = D * q := by omega
  have hdiv : D ∣ T^[k] r.val - r.val := ⟨q, hsub⟩
  have heq : T = fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := funext hT
  unfold H2 at h2
  rw [← heq] at h2
  have test := h2 k r
  dsimp only at test
  rw [← hc, ← hcount] at test
  have result := test (he ▸ hres) hs hlt hu (by omega) hdiv
  change 2 ^ k * ((T^[k] r.val - r.val) / D) + r.val ≤ 100000 at result
  rw [hsub, Nat.mul_div_cancel_left _ hD, hyq] at result
  exact hy.not_ge result

end Periods

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3.H1 := by
  classical
  intro h1 h2 n hn h27 h256 h243 h2187
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let o := fun k m : ℕ => ((range k).filter fun i => T^[i] m % 2 = 1).card
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  have hc : ∀ k m, o k m = ((range k).filter fun i => T^[i] m % 2 = 1).card := fun _ _ => rfl
  by_contra hno
  have stay (i : ℕ) : n ≤ T^[i] n := by
    obtain ⟨j, hj⟩ := OMA.R_Erdos1135_erdos_1135_R3.accelerated_iterate T hT n i
    exact le_of_not_gt (fun h => hno ⟨j, hj.trans_lt h⟩)
  have hn' : 100000 < n := by
    by_contra! hsmall
    let q : Fin 391 := ⟨n / 256, by omega⟩
    have test := finite_certificate T rfl q (n % 256) h256
    have he : 256 * q.val + n % 256 = n := Nat.div_add_mod n _
    dsimp only at test
    rw [he] at test
    obtain ⟨j, hj⟩ := test h27
    exact (stay j.val).not_gt hj
  have rep : ¬ Injective (fun i : ℕ => T^[i] n) := by
    intro hi
    exact h1 n hn' h27 h256 h243 h2187
      (slope_sum hT hc n (fun i => (Nat.zero_lt_of_lt hn).trans_le (stay i)) hi)
  have collision : ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
    unfold Injective at rep
    push Not at rep
    obtain ⟨i, j, heq, hne⟩ := rep
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := collision
  let k := j - i
  let z := T^[i] n
  have hf : T^[k] z = z := by
    dsimp [z, k]
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]
  have hex : ∃ y : ℕ, ∃ t : ℕ, T^[t] z = y := ⟨z, 0, rfl⟩
  let y := Nat.find hex
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  change T^[t] z = y at ht
  have hy : 100000 < y := by
    rw [← ht]
    exact hn'.trans_le (by rw [show z = T^[i] n from rfl, ← iterate_add_apply]; exact stay _)
  have hfix : T^[k] y = y := by
    rw [← ht, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hf]
  have hmin (u : ℕ) : y ≤ T^[u] y :=
    Nat.find_min' hex ⟨u + t, by rw [iterate_add_apply, ht]⟩
  exact exclude_minimum h2 hT hc k y (Nat.sub_pos_of_lt hij) hy hfix hmin

end OMA.R_Erdos1135_erdos_1135_R3_H1_R2

import OMAStatements.S_mo_330321

open Filter Topology BigOperators

namespace MO330321Dev

/-! ## Section 0: Helper numeric bounds -/

private lemma nat_succ_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast at *
    linarith

private lemma nat_succ_mul_half_pow_le_one (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n) ≤ 1 := by
  have h := nat_succ_le_two_pow n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div, inv_pow]
  calc ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹
      ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
        gcongr; simpa using h
    _ = 1 := mul_inv_cancel₀ hpos.ne'

private lemma summable_half_pow : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-! ## Section 1: 1D Convergent Power Series `Conv1` = ℂ{x} -/

def HasRadius1 (f : PowerSeries ℂ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ C

lemma hasRadius1_zero : HasRadius1 0 := ⟨0, 1, le_rfl, one_pos, fun _ => by simp⟩

lemma hasRadius1_one : HasRadius1 1 :=
  ⟨1, 1, zero_le_one, one_pos, fun n => by
    rw [PowerSeries.coeff_one]; split_ifs <;> simp⟩

lemma hasRadius1_C (c : ℂ) : HasRadius1 (PowerSeries.C c) :=
  ⟨‖c‖, 1, norm_nonneg c, one_pos, fun n => by
    rw [PowerSeries.coeff_C]; split_ifs <;> simp⟩

lemma hasRadius1_X : HasRadius1 PowerSeries.X :=
  ⟨1, 1, zero_le_one, one_pos, fun n => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩

lemma hasRadius1_neg {f : PowerSeries ℂ} (hf : HasRadius1 f) : HasRadius1 (-f) := by
  obtain ⟨C, r, hC, hr, h⟩ := hf
  exact ⟨C, r, hC, hr, fun n => by simpa using h n⟩

lemma hasRadius1_add {f g : PowerSeries ℂ} (hf : HasRadius1 f) (hg : HasRadius1 g) :
    HasRadius1 (f + g) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := hf
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min r₁ r₂, add_nonneg hC₁ hC₂, lt_min hr₁ hr₂, fun n => ?_⟩
  have hr : 0 ≤ min r₁ r₂ := (lt_min hr₁ hr₂).le
  rw [map_add]
  calc ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * (min r₁ r₂) ^ n
      ≤ (‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖) * (min r₁ r₂) ^ n := by
        gcongr; exact norm_add_le _ _
    _ = ‖PowerSeries.coeff n f‖ * (min r₁ r₂) ^ n + ‖PowerSeries.coeff n g‖ * (min r₁ r₂) ^ n :=
        add_mul _ _ _
    _ ≤ ‖PowerSeries.coeff n f‖ * r₁ ^ n + ‖PowerSeries.coeff n g‖ * r₂ ^ n := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ C₁ + C₂ := add_le_add (h₁ n) (h₂ n)

lemma hasRadius1_mul {f g : PowerSeries ℂ} (hf : HasRadius1 f) (hg : HasRadius1 g) :
    HasRadius1 (f * g) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := hf
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ := hg
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨C₁ * C₂, r / 2, mul_nonneg hC₁ hC₂, by positivity, fun n => ?_⟩
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)]
  have hbound : ‖∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖ *
      (r / 2) ^ n ≤ ((n + 1 : ℕ) : ℝ) * (C₁ * C₂) * (1 / 2 : ℝ) ^ n := by
    calc ‖∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖ *
            (r / 2) ^ n
        ≤ (∑ k ∈ Finset.range (n + 1),
            ‖PowerSeries.coeff k f‖ * ‖PowerSeries.coeff (n - k) g‖) * (r / 2) ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      _ = ∑ k ∈ Finset.range (n + 1),
            ‖PowerSeries.coeff k f‖ * ‖PowerSeries.coeff (n - k) g‖ * (r / 2) ^ n :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (C₁ * C₂) * (1 / 2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hrpow : (r / 2) ^ n = r ^ k * r ^ (n - k) * (1 / 2 : ℝ) ^ n := by
            rw [div_eq_mul_one_div, mul_pow, ← pow_add, Nat.add_sub_cancel' hkn]
          rw [hrpow]
          have ha : ‖PowerSeries.coeff k f‖ * r ^ k ≤ C₁ :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) k)
              (norm_nonneg _)).trans (h₁ k)
          have hb : ‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k) ≤ C₂ :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_right _ _) (n - k))
              (norm_nonneg _)).trans (h₂ (n - k))
          calc ‖PowerSeries.coeff k f‖ * ‖PowerSeries.coeff (n - k) g‖ *
                (r ^ k * r ^ (n - k) * (1 / 2 : ℝ) ^ n)
              = (‖PowerSeries.coeff k f‖ * r ^ k) *
                (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k)) * (1 / 2 : ℝ) ^ n := by ring
            _ ≤ C₁ * C₂ * (1 / 2 : ℝ) ^ n := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * (C₁ * C₂) * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ‖∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖ *
          (r / 2) ^ n
      ≤ ((n + 1 : ℕ) : ℝ) * (C₁ * C₂) * (1 / 2 : ℝ) ^ n := hbound
    _ = (C₁ * C₂) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by ring
    _ ≤ (C₁ * C₂) * 1 := by gcongr; exact nat_succ_mul_half_pow_le_one n
    _ = C₁ * C₂ := mul_one _

def conv1Subring : Subring (PowerSeries ℂ) where
  carrier := {f | HasRadius1 f}
  zero_mem' := hasRadius1_zero
  one_mem' := hasRadius1_one
  add_mem' := hasRadius1_add
  neg_mem' := hasRadius1_neg
  mul_mem' := hasRadius1_mul

abbrev Conv1 := conv1Subring

/-! ## Section 2: 2D Convergent Power Series `Conv2` = ℂ{x, y} -/

abbrev PS2 := PowerSeries (PowerSeries ℂ)

/-- The `(i, j)`-th coefficient (for `x^i * y^j`) of `f : PS2`. -/
noncomputable def c2 (f : PS2) (i j : ℕ) : ℂ :=
  PowerSeries.coeff i (PowerSeries.coeff j f)

lemma c2_ext {f g : PS2} (h : ∀ i j, c2 f i j = c2 g i j) : f = g := by
  ext j i; exact h i j

noncomputable def mk2 (a : ℕ → ℕ → ℂ) : PS2 :=
  PowerSeries.mk fun j => PowerSeries.mk fun i => a i j

@[simp] lemma c2_mk2 (a : ℕ → ℕ → ℂ) (i j : ℕ) : c2 (mk2 a) i j = a i j := by
  simp [c2, mk2]

@[simp] lemma c2_zero (i j : ℕ) : c2 0 i j = 0 := by simp [c2]

@[simp] lemma c2_one (i j : ℕ) : c2 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp only [c2, PowerSeries.coeff_one]
  split_ifs with h1 h2 h3
  · subst h1; simp [PowerSeries.coeff_one, h2.1]
  · subst h1; simp only [PowerSeries.coeff_one]; split_ifs with hi
    · exact absurd ⟨hi, rfl⟩ h2
    · rfl
  · exact absurd h3.2 h1
  · simp

@[simp] lemma c2_add (f g : PS2) (i j : ℕ) : c2 (f + g) i j = c2 f i j + c2 g i j := by
  simp [c2]

@[simp] lemma c2_sub (f g : PS2) (i j : ℕ) : c2 (f - g) i j = c2 f i j - c2 g i j := by
  simp [c2]

@[simp] lemma c2_neg (f : PS2) (i j : ℕ) : c2 (-f) i j = -c2 f i j := by simp [c2]

lemma c2_mul (f g : PS2) (i j : ℕ) :
    c2 (f * g) i j =
      ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
        c2 f a b * c2 g (i - a) (j - b) := by
  simp only [c2]
  rw [PowerSeries.coeff_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b₁ b₂ => (PowerSeries.coeff i) ((PowerSeries.coeff b₁) f * (PowerSeries.coeff b₂) g))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a₁ a₂ => PowerSeries.coeff a₁ (PowerSeries.coeff b f) *
      PowerSeries.coeff a₂ (PowerSeries.coeff (j - b) g))]

def HasRadius2 (f : PS2) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ i j, ‖c2 f i j‖ * r ^ (i + j) ≤ C

lemma hasRadius2_zero : HasRadius2 0 := ⟨0, 1, le_rfl, one_pos, fun _ _ => by simp⟩

lemma hasRadius2_one : HasRadius2 1 :=
  ⟨1, 1, zero_le_one, one_pos, fun i j => by rw [c2_one]; split_ifs <;> simp⟩

lemma hasRadius2_neg {f : PS2} (hf : HasRadius2 f) : HasRadius2 (-f) := by
  obtain ⟨C, r, hC, hr, h⟩ := hf
  exact ⟨C, r, hC, hr, fun i j => by simpa using h i j⟩

lemma hasRadius2_add {f g : PS2} (hf : HasRadius2 f) (hg : HasRadius2 g) :
    HasRadius2 (f + g) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := hf
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min r₁ r₂, add_nonneg hC₁ hC₂, lt_min hr₁ hr₂, fun i j => ?_⟩
  have hr : 0 ≤ min r₁ r₂ := (lt_min hr₁ hr₂).le
  rw [c2_add]
  calc ‖c2 f i j + c2 g i j‖ * (min r₁ r₂) ^ (i + j)
      ≤ (‖c2 f i j‖ + ‖c2 g i j‖) * (min r₁ r₂) ^ (i + j) := by
        gcongr; exact norm_add_le _ _
    _ = ‖c2 f i j‖ * (min r₁ r₂) ^ (i + j) + ‖c2 g i j‖ * (min r₁ r₂) ^ (i + j) := add_mul _ _ _
    _ ≤ ‖c2 f i j‖ * r₁ ^ (i + j) + ‖c2 g i j‖ * r₂ ^ (i + j) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ C₁ + C₂ := add_le_add (h₁ i j) (h₂ i j)

lemma hasRadius2_mul {f g : PS2} (hf : HasRadius2 f) (hg : HasRadius2 g) :
    HasRadius2 (f * g) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := hf
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ := hg
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨C₁ * C₂, r / 2, mul_nonneg hC₁ hC₂, by positivity, fun i j => ?_⟩
  rw [c2_mul]
  have hterm : ∀ b ∈ Finset.range (j + 1), ∀ a ∈ Finset.range (i + 1),
      ‖c2 f a b * c2 g (i - a) (j - b)‖ * (r / 2) ^ (i + j) ≤
        (C₁ * C₂) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    intro b hb a ha
    have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hrpow : (r / 2) ^ (i + j) =
        r ^ (a + b) * r ^ (i - a + (j - b)) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
      have hexp : a + b + (i - a + (j - b)) = i + j := by omega
      rw [div_eq_mul_one_div, mul_pow, ← pow_add, hexp, pow_add (1 / 2 : ℝ) i j]
    rw [norm_mul, hrpow]
    have ha' : ‖c2 f a b‖ * r ^ (a + b) ≤ C₁ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) _)
        (norm_nonneg _)).trans (h₁ a b)
    have hb' : ‖c2 g (i - a) (j - b)‖ * r ^ (i - a + (j - b)) ≤ C₂ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_right _ _) _)
        (norm_nonneg _)).trans (h₂ (i - a) (j - b))
    calc ‖c2 f a b‖ * ‖c2 g (i - a) (j - b)‖ *
          (r ^ (a + b) * r ^ (i - a + (j - b)) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j))
        = (‖c2 f a b‖ * r ^ (a + b)) *
          (‖c2 g (i - a) (j - b)‖ * r ^ (i - a + (j - b))) *
          ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by ring
      _ ≤ C₁ * C₂ * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by gcongr
  calc ‖∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
          c2 f a b * c2 g (i - a) (j - b)‖ * (r / 2) ^ (i + j)
      ≤ (∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
          ‖c2 f a b * c2 g (i - a) (j - b)‖) * (r / 2) ^ (i + j) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)
    _ = ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
          ‖c2 f a b * c2 g (i - a) (j - b)‖ * (r / 2) ^ (i + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
    _ ≤ ∑ _b ∈ Finset.range (j + 1), ∑ _a ∈ Finset.range (i + 1),
          (C₁ * C₂) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => hterm b hb a ha
    _ = (C₁ * C₂) * (((i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i) *
          (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C₁ * C₂) * 1 * 1 := by
        gcongr
        · exact nat_succ_mul_half_pow_le_one i
        · exact nat_succ_mul_half_pow_le_one j
    _ = C₁ * C₂ := by ring

def conv2Subring : Subring PS2 where
  carrier := {f | HasRadius2 f}
  zero_mem' := hasRadius2_zero
  one_mem' := hasRadius2_one
  add_mem' := hasRadius2_add
  neg_mem' := hasRadius2_neg
  mul_mem' := hasRadius2_mul

abbrev Conv2 := conv2Subring

noncomputable def X2 : PS2 := PowerSeries.C PowerSeries.X
noncomputable def Y2 : PS2 := PowerSeries.X
noncomputable def C2 (c : ℂ) : PS2 := PowerSeries.C (PowerSeries.C c)

@[simp] lemma c2_X2 (i j : ℕ) : c2 X2 i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  simp only [c2, X2, PowerSeries.coeff_C]
  split_ifs with h1 h2 h3
  · subst h1; simp [PowerSeries.coeff_X, h2.1]
  · subst h1; simp only [PowerSeries.coeff_X]; split_ifs with hi
    · exact absurd ⟨hi, rfl⟩ h2
    · rfl
  · exact absurd h3.2 h1
  · simp

@[simp] lemma c2_Y2 (i j : ℕ) : c2 Y2 i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  simp only [c2, Y2, PowerSeries.coeff_X]
  split_ifs with h1 h2 h3
  · subst h1; simp [PowerSeries.coeff_one, h2.1]
  · subst h1; simp only [PowerSeries.coeff_one]; split_ifs with hi
    · exact absurd ⟨hi, rfl⟩ h2
    · rfl
  · exact absurd h3.2 h1
  · simp

@[simp] lemma c2_C2 (c : ℂ) (i j : ℕ) : c2 (C2 c) i j = if i = 0 ∧ j = 0 then c else 0 := by
  simp only [c2, C2, PowerSeries.coeff_C]
  split_ifs with h1 h2 h3
  · subst h1; simp [PowerSeries.coeff_C, h2.1]
  · subst h1; simp only [PowerSeries.coeff_C]; split_ifs with hi
    · exact absurd ⟨hi, rfl⟩ h2
    · rfl
  · exact absurd h3.2 h1
  · simp

lemma hasRadius2_X2 : HasRadius2 X2 :=
  ⟨1, 1, zero_le_one, one_pos, fun i j => by rw [c2_X2]; split_ifs <;> simp⟩

lemma hasRadius2_Y2 : HasRadius2 Y2 :=
  ⟨1, 1, zero_le_one, one_pos, fun i j => by rw [c2_Y2]; split_ifs <;> simp⟩

lemma hasRadius2_C2 (c : ℂ) : HasRadius2 (C2 c) :=
  ⟨‖c‖, 1, norm_nonneg c, one_pos, fun i j => by rw [c2_C2]; split_ifs <;> simp⟩

/-! ## Section 3: Weighted ℓ¹ Norm and Weierstrass Division & Preparation -/

def Summable2 (f : PS2) (r₁ r₂ : ℝ) : Prop :=
  Summable (fun p : ℕ × ℕ => ‖c2 f p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2)

noncomputable def norm2 (f : PS2) (r₁ r₂ : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ‖c2 f p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2

lemma summable2_of_bound {f : PS2} {C r r₁ r₂ : ℝ} (_hC : 0 ≤ C) (hr : 0 < r)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlt1 : r₁ < r) (hlt2 : r₂ < r)
    (hb : ∀ i j, ‖c2 f i j‖ * r ^ (i + j) ≤ C) :
    Summable2 f r₁ r₂ := by
  have hsum1 : Summable (fun i : ℕ => (r₁ / r) ^ i) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hlt1)
  have hsum2 : Summable (fun j : ℕ => (r₂ / r) ^ j) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hlt2)
  have hprod : Summable (fun p : ℕ × ℕ => C * ((r₁ / r) ^ p.1 * (r₂ / r) ^ p.2)) :=
    (hsum1.mul_of_nonneg hsum2 (fun _ => by positivity) (fun _ => by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hprod
  have hpow : r₁ ^ p.1 * r₂ ^ p.2 = r ^ (p.1 + p.2) * ((r₁ / r) ^ p.1 * (r₂ / r) ^ p.2) := by
    rw [pow_add, div_pow, div_pow]
    field_simp [hr.ne']
  calc ‖c2 f p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2
      = (‖c2 f p.1 p.2‖ * r ^ (p.1 + p.2)) * ((r₁ / r) ^ p.1 * (r₂ / r) ^ p.2) := by
        rw [mul_assoc, hpow]; ring
    _ ≤ C * ((r₁ / r) ^ p.1 * (r₂ / r) ^ p.2) := by gcongr; exact hb p.1 p.2

lemma summable2_hasRadius2 {f : PS2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Summable2 f r₁ r₂) : HasRadius2 f := by
  refine ⟨norm2 f r₁ r₂, min r₁ r₂, tsum_nonneg (fun _ => by positivity), lt_min hr₁ hr₂,
    fun i j => ?_⟩
  have hle : ‖c2 f i j‖ * (min r₁ r₂) ^ (i + j) ≤ ‖c2 f i j‖ * r₁ ^ i * r₂ ^ j := by
    rw [pow_add, ← mul_assoc]
    have hmin_nn : 0 ≤ min r₁ r₂ := (lt_min hr₁ hr₂).le
    gcongr
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact hle.trans (hf.le_tsum (i, j) (fun _ _ => by positivity))

lemma norm2_nonneg (f : PS2) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ norm2 f r₁ r₂ :=
  tsum_nonneg fun _ => by positivity

lemma coeff_le_norm2 {f : PS2} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hf : Summable2 f r₁ r₂) (i j : ℕ) :
    ‖c2 f i j‖ * r₁ ^ i * r₂ ^ j ≤ norm2 f r₁ r₂ :=
  hf.le_tsum (i, j) (fun _ _ => by positivity)

lemma summable2_neg {f : PS2} {r₁ r₂ : ℝ} (hf : Summable2 f r₁ r₂) :
    Summable2 (-f) r₁ r₂ := by
  simpa [Summable2] using hf

lemma norm2_neg (f : PS2) (r₁ r₂ : ℝ) : norm2 (-f) r₁ r₂ = norm2 f r₁ r₂ := by
  simp [norm2]

lemma summable2_mul {f g : PS2} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hf : Summable2 f r₁ r₂) (hg : Summable2 g r₁ r₂) :
    Summable2 (f * g) r₁ r₂ ∧ norm2 (f * g) r₁ r₂ ≤ norm2 f r₁ r₂ * norm2 g r₁ r₂ := by
  let af : ℕ × ℕ → ℝ := fun p => ‖c2 f p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2
  let bg : ℕ × ℕ → ℝ := fun p => ‖c2 g p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2
  have hfin_bound : ∀ S : Finset (ℕ × ℕ),
      ∑ p ∈ S, ‖c2 (f * g) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 ≤ norm2 f r₁ r₂ * norm2 g r₁ r₂ := by
    intro S
    let M := S.sup Prod.fst + 1
    let N := S.sup Prod.snd + 1
    have hSsub : S ⊆ Finset.range M ×ˢ Finset.range N := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
    have h1 : ∑ p ∈ S, ‖c2 (f * g) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 ≤
        ∑ p ∈ Finset.range M ×ˢ Finset.range N, ‖c2 (f * g) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)
    have h2 : ∑ p ∈ Finset.range M ×ˢ Finset.range N, ‖c2 (f * g) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 ≤
        ∑ p ∈ Finset.range M ×ˢ Finset.range N,
          ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
            af q * bg (p.1 - q.1, p.2 - q.2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [c2_mul]
      calc ‖∑ b ∈ Finset.range (p.2 + 1), ∑ a ∈ Finset.range (p.1 + 1),
              c2 f a b * c2 g (p.1 - a) (p.2 - b)‖ * r₁ ^ p.1 * r₂ ^ p.2
          ≤ (∑ b ∈ Finset.range (p.2 + 1), ∑ a ∈ Finset.range (p.1 + 1),
              ‖c2 f a b * c2 g (p.1 - a) (p.2 - b)‖) * r₁ ^ p.1 * r₂ ^ p.2 := by
            gcongr
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ b ∈ Finset.range (p.2 + 1), ∑ a ∈ Finset.range (p.1 + 1),
              af (a, b) * bg (p.1 - a, p.2 - b) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hai : a ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hbj : b ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            have hr1 : r₁ ^ p.1 = r₁ ^ a * r₁ ^ (p.1 - a) := by
              rw [← pow_add, Nat.add_sub_cancel' hai]
            have hr2 : r₂ ^ p.2 = r₂ ^ b * r₂ ^ (p.2 - b) := by
              rw [← pow_add, Nat.add_sub_cancel' hbj]
            simp only [af, bg, norm_mul, hr1, hr2]; ring
        _ = ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
              af q * bg (p.1 - q.1, p.2 - q.2) := by
            rw [Finset.sum_product, Finset.sum_comm]
    have h3 : ∑ p ∈ Finset.range M ×ˢ Finset.range N,
          ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
            af q * bg (p.1 - q.1, p.2 - q.2) ≤
        (∑ q ∈ Finset.range M ×ˢ Finset.range N, af q) *
        (∑ q' ∈ Finset.range M ×ˢ Finset.range N, bg q') := by
      rw [Finset.sum_mul_sum]
      let Ssig := (Finset.range M ×ˢ Finset.range N).sigma
        (fun p => Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1))
      have hsig_eq : ∑ p ∈ Finset.range M ×ˢ Finset.range N,
          ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
            af q * bg (p.1 - q.1, p.2 - q.2) =
          ∑ x ∈ Ssig, af x.2 * bg (x.1.1 - x.2.1, x.1.2 - x.2.2) := by
        rw [Finset.sum_sigma]
      let f_inj : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
        fun x => (x.2, (x.1.1 - x.2.1, x.1.2 - x.2.2))
      have hinj : Set.InjOn f_inj (Ssig : Set _) := by
        intro x hx y hy hxy
        rcases Finset.mem_sigma.mp hx with ⟨_, hq⟩
        rcases Finset.mem_sigma.mp hy with ⟨_, hq'⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_product.mp hq' with ⟨hq1', hq2'⟩
        simp only [Finset.mem_range] at hq1 hq2 hq1' hq2'
        simp only [f_inj, Prod.mk.injEq] at hxy
        have hx2 : x.2 = y.2 := hxy.1
        have hx11 : x.1.1 = y.1.1 := by have := congrArg Prod.fst hx2; omega
        have hx12 : x.1.2 = y.1.2 := by have := congrArg Prod.snd hx2; omega
        exact Sigma.ext (Prod.ext hx11 hx12) (heq_of_eq hx2)
      have himg : Ssig.image f_inj ⊆ (Finset.range M ×ˢ Finset.range N) ×ˢ (Finset.range M ×ˢ Finset.range N) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hp, hq⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        simp only [f_inj, Finset.mem_product, Finset.mem_range] at *
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [hsig_eq]
      calc ∑ x ∈ Ssig, af x.2 * bg (x.1.1 - x.2.1, x.1.2 - x.2.2)
          = ∑ y ∈ Ssig.image f_inj, af y.1 * bg y.2 :=
            (Finset.sum_image (f := fun y : (ℕ × ℕ) × (ℕ × ℕ) => af y.1 * bg y.2) hinj).symm
        _ ≤ ∑ y ∈ (Finset.range M ×ˢ Finset.range N) ×ˢ (Finset.range M ×ˢ Finset.range N),
              af y.1 * bg y.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
        _ = ∑ i ∈ Finset.range M ×ˢ Finset.range N, ∑ j ∈ Finset.range M ×ˢ Finset.range N,
              af i * bg j := Finset.sum_product _ _ _
    have h4 : (∑ q ∈ Finset.range M ×ˢ Finset.range N, af q) *
        (∑ q' ∈ Finset.range M ×ˢ Finset.range N, bg q') ≤
        norm2 f r₁ r₂ * norm2 g r₁ r₂ := by
      have hf' : ∑ q ∈ Finset.range M ×ˢ Finset.range N, af q ≤ norm2 f r₁ r₂ :=
        hf.sum_le_tsum _ (fun _ _ => by positivity)
      have hg' : ∑ q' ∈ Finset.range M ×ˢ Finset.range N, bg q' ≤ norm2 g r₁ r₂ :=
        hg.sum_le_tsum _ (fun _ _ => by positivity)
      exact mul_le_mul hf' hg' (Finset.sum_nonneg fun _ _ => by positivity) (norm2_nonneg f hr₁ hr₂)
    exact ((h1.trans h2).trans h3).trans h4
  have hsum : Summable2 (f * g) r₁ r₂ :=
    summable_of_sum_le (fun _ => by positivity) hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-- Shift operator `Q0 d u`: extracts quotient by `y^d`, `(Q0 d u)_{i,j} = u_{i, j+d}`. -/
noncomputable def Q0 (d : ℕ) (u : PS2) : PS2 :=
  mk2 fun i j => c2 u i (j + d)

/-- Truncation operator `R0 d u`: extracts remainder mod `y^d`. -/
noncomputable def R0 (d : ℕ) (u : PS2) : PS2 :=
  mk2 fun i j => if j < d then c2 u i j else 0

lemma c2_Y2_pow_mul (d : ℕ) (q : PS2) (i j : ℕ) :
    c2 (Y2 ^ d * q) i j = if d ≤ j then c2 q i (j - d) else 0 := by
  induction d generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, c2_mul]
    have hY : ∀ b ∈ Finset.range (j + 1), ∀ a ∈ Finset.range (i + 1),
        c2 Y2 a b * c2 (Y2 ^ k * q) (i - a) (j - b) =
        if a = 0 ∧ b = 1 then c2 (Y2 ^ k * q) i (j - 1) else 0 := by
      intro b _ a _
      rw [c2_Y2]
      split_ifs with h
      · simp [h.1, h.2]
      · simp
    calc ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
            c2 Y2 a b * c2 (Y2 ^ k * q) (i - a) (j - b)
        = ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
            if a = 0 ∧ b = 1 then c2 (Y2 ^ k * q) i (j - 1) else 0 :=
          Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => hY b hb a ha
      _ = if 1 ≤ j then c2 (Y2 ^ k * q) i (j - 1) else 0 := by
          split_ifs with hj
          · rw [Finset.sum_eq_single 1]
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro a _ ha; simp [ha]
              · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
            · intro b _ hb; simp [hb]
            · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
          · refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a _ => ?_
            have : b ≠ 1 := by
              have := Finset.mem_range.mp hb; omega
            simp [this]
      _ = if k + 1 ≤ j then c2 q i (j - (k + 1)) else 0 := by
          split_ifs with h1 h2 h3
          · rw [ih (j - 1), if_pos (by omega), Nat.sub_sub, add_comm]
          · rw [ih (j - 1), if_neg (by omega)]
          · omega
          · rfl

lemma c2_Y2_pow (d i j : ℕ) : c2 (Y2 ^ d) i j = if i = 0 ∧ j = d then 1 else 0 := by
  have h := c2_Y2_pow_mul d 1 i j
  rw [mul_one] at h
  rw [h, c2_one]
  by_cases h1 : i = 0 ∧ j = d
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · rw [if_neg h1]
    split_ifs with h2 h3
    · exfalso; apply h1; omega
    · rfl
    · rfl

lemma split_Q0_R0 (d : ℕ) (u : PS2) : Y2 ^ d * Q0 d u + R0 d u = u := by
  apply c2_ext; intro i j
  rw [c2_add, c2_Y2_pow_mul]
  simp only [Q0, R0, c2_mk2]
  split_ifs with h1 h2 h3
  · omega
  · rw [Nat.sub_add_cancel h1, add_zero]
  · rw [zero_add]
  · omega

lemma summable2_Q0 {u : PS2} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (d : ℕ)
    (hu : Summable2 u r₁ r₂) :
    Summable2 (Q0 d u) r₁ r₂ ∧ r₂ ^ d * norm2 (Q0 d u) r₁ r₂ ≤ norm2 u r₁ r₂ := by
  let emb : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + d)
  have hemb_inj : Function.Injective emb := by
    intro p q h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Nat.add_right_cancel h.2)
  have hcomp : Summable (fun p : ℕ × ℕ => (‖c2 u p.1 (p.2 + d)‖ * r₁ ^ p.1 * r₂ ^ p.2) * r₂ ^ d) := by
    have := hu.comp_injective hemb_inj
    refine this.congr fun p => ?_
    change ‖c2 u p.1 (p.2 + d)‖ * r₁ ^ p.1 * r₂ ^ (p.2 + d) = _
    rw [pow_add]; ring
  have hq : Summable2 (Q0 d u) r₁ r₂ := by
    have := hcomp.mul_right ((r₂ ^ d)⁻¹)
    refine this.congr fun p => ?_
    simp only [Q0, c2_mk2]
    have hpos : r₂ ^ d ≠ 0 := (pow_pos hr₂ d).ne'
    field_simp [hpos]
  refine ⟨hq, ?_⟩
  rw [norm2, ← tsum_mul_left]
  have hle : (∑' p : ℕ × ℕ, r₂ ^ d * (‖c2 (Q0 d u) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2)) =
      ∑' p : ℕ × ℕ, ‖c2 u (emb p).1 (emb p).2‖ * r₁ ^ (emb p).1 * r₂ ^ (emb p).2 := by
    refine tsum_congr fun p => ?_
    simp only [Q0, c2_mk2, emb, pow_add]; ring
  rw [hle]
  exact tsum_comp_le_tsum_of_inj hu (fun _ => by positivity) hemb_inj

/-- Given `f` and `g` with `HasRadius2`, where `g` has order `d` in `y` at `x = 0` with `c2 g 0 d = 1`,
there exist radii `r₁, r₂ > 0` such that `f` and `g - Y2^d` are `Summable2` and
`norm2 (g - Y2^d) r₁ r₂ ≤ r₂^d / 2`. -/
lemma exists_weierstrass_radii {f g : PS2} (hf : HasRadius2 f) (hg : HasRadius2 g) {d : ℕ}
    (hvan : ∀ j < d, c2 g 0 j = 0) (hlead : c2 g 0 d = 1) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      Summable2 f r₁ r₂ ∧
      Summable2 (g - Y2 ^ d) r₁ r₂ ∧
      norm2 (g - Y2 ^ d) r₁ r₂ ≤ r₂ ^ d / 2 := by
  obtain ⟨Cf, rf, hCf, hrf, hfb⟩ := hf
  obtain ⟨Cg, rg, hCg, hrg, hgb⟩ := hg
  let r0 := min (min rf rg) 1
  have hr0 : 0 < r0 := lt_min (lt_min hrf hrg) one_pos
  have hr0_le_rf : r0 ≤ rf := (min_le_left _ _).trans (min_le_left _ _)
  have hr0_le_rg : r0 ≤ rg := (min_le_left _ _).trans (min_le_right _ _)
  have hgb0 : ∀ i j, ‖c2 g i j‖ * r0 ^ (i + j) ≤ Cg := fun i j =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr0_le_rg _) (norm_nonneg _)).trans (hgb i j)
  -- Choose r₂ so that the i = 0 tail sum (j ≥ d + 1) is ≤ r₂^d / 4
  let r₂ := min (r0 / 2) (r0 ^ (d + 1) / (8 * (Cg + 1)))
  have hr₂ : 0 < r₂ := lt_min (by positivity) (by positivity)
  have hr₂_le_half : r₂ ≤ r0 / 2 := min_le_left _ _
  have hr₂_lt_r0 : r₂ < r0 := hr₂_le_half.trans_lt (half_lt_self hr0)
  -- Choose r₁ so that the i ≥ 1 sum is ≤ r₂^d / 4
  let r₁ := min (r0 / 2) (r0 * r₂ ^ d / (16 * (Cg + 1)))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_le_half : r₁ ≤ r0 / 2 := min_le_left _ _
  have hr₁_lt_r0 : r₁ < r0 := hr₁_le_half.trans_lt (half_lt_self hr0)
  have hsf : Summable2 f r₁ r₂ :=
    summable2_of_bound hCf hrf hr₁ hr₂ (hr₁_lt_r0.trans_le hr0_le_rf) (hr₂_lt_r0.trans_le hr0_le_rf) hfb
  have hsh : Summable2 (g - Y2 ^ d) r₁ r₂ := by
    refine summable2_of_bound (C := Cg + 1) (r := r0) (by linarith) hr0 hr₁ hr₂ hr₁_lt_r0 hr₂_lt_r0 (fun i j => ?_)
    rw [c2_sub, c2_Y2_pow]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp only [hlead, sub_self, norm_zero, zero_mul]
      linarith
    · rw [sub_zero]
      exact (hgb0 i j).trans (by linarith)
  refine ⟨r₁, r₂, hr₁, hr₂, hsf, hsh, ?_⟩
  -- Bound norm2 (g - Y2^d) r₁ r₂ by splitting into i = 0 (j ≥ d + 1) and i ≥ 1
  have hfin : ∀ S : Finset (ℕ × ℕ),
      ∑ p ∈ S, ‖c2 (g - Y2 ^ d) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 ≤ r₂ ^ d / 2 := by
    intro S
    let M := S.sup Prod.fst + 1
    let N := S.sup Prod.snd + d + 2
    have hsub : S ⊆ Finset.range M ×ˢ Finset.range N := by
      intro p hp
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)
      · have := Finset.le_sup (f := Prod.snd) hp; omega
    calc ∑ p ∈ S, ‖c2 (g - Y2 ^ d) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2
        ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range N,
            ‖c2 (g - Y2 ^ d) p.1 p.2‖ * r₁ ^ p.1 * r₂ ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
            ‖c2 (g - Y2 ^ d) i j‖ * r₁ ^ i * r₂ ^ j := Finset.sum_product _ _ _
      _ = (∑ j ∈ Finset.range N, ‖c2 (g - Y2 ^ d) 0 j‖ * r₁ ^ 0 * r₂ ^ j) +
          (∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.range N,
            ‖c2 (g - Y2 ^ d) i j‖ * r₁ ^ i * r₂ ^ j) := by
          have hM : 0 < M := Nat.succ_pos _
          have hsplitM : Finset.range M = insert 0 (Finset.Ico 1 M) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsplitM, Finset.sum_insert (by simp)]
      _ ≤ r₂ ^ d / 4 + r₂ ^ d / 4 := by
          apply add_le_add
          · -- Part 1: i = 0, terms vanish for j ≤ d
            have hterm0 : ∀ j ∈ Finset.range N,
                ‖c2 (g - Y2 ^ d) 0 j‖ * r₁ ^ 0 * r₂ ^ j ≤
                  if d + 1 ≤ j then Cg * (r₂ / r0) ^ j else 0 := by
              intro j _
              rw [c2_sub, c2_Y2_pow, pow_zero, mul_one]
              by_cases hjd : j < d
              · have h2 : ¬ (d + 1 ≤ j) := by omega
                simp [hvan j hjd, hjd.ne, h2]
              · by_cases hjeq : j = d
                · subst hjeq
                  simp [hlead]
                · have hge : d + 1 ≤ j := by omega
                  have h1 : ¬ (0 = 0 ∧ j = d) := by omega
                  rw [if_neg h1, sub_zero, if_pos hge]
                  have h0 := hgb0 0 j
                  rw [zero_add] at h0
                  have hr0j : r0 ^ j ≠ 0 := (pow_pos hr0 j).ne'
                  rw [div_pow]
                  calc ‖c2 g 0 j‖ * r₂ ^ j
                      = (‖c2 g 0 j‖ * r0 ^ j) * (r₂ ^ j / r0 ^ j) := by field_simp [hr0j]
                    _ ≤ Cg * (r₂ ^ j / r0 ^ j) := by gcongr
            calc ∑ j ∈ Finset.range N, ‖c2 (g - Y2 ^ d) 0 j‖ * r₁ ^ 0 * r₂ ^ j
                ≤ ∑ j ∈ Finset.range N, if d + 1 ≤ j then Cg * (r₂ / r0) ^ j else 0 :=
                  Finset.sum_le_sum hterm0
              _ ≤ ∑' k : ℕ, Cg * (r₂ / r0) ^ (k + (d + 1)) := by
                  have hsum_k : Summable (fun k : ℕ => Cg * (r₂ / r0) ^ (k + (d + 1))) := by
                    have hgeom := summable_geometric_of_lt_one (by positivity)
                      ((div_lt_one hr0).mpr hr₂_lt_r0)
                    exact (hgeom.mul_left ((r₂ / r0) ^ (d + 1))).mul_left Cg |>.congr
                      (fun k => by rw [pow_add]; ring)
                  have hsplit : ∑ j ∈ Finset.range N, (if d + 1 ≤ j then Cg * (r₂ / r0) ^ j else 0) =
                      ∑ k ∈ Finset.range (N - (d + 1)), Cg * (r₂ / r0) ^ (k + (d + 1)) := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
                    refine Finset.sum_bij (fun j _ => j - (d + 1)) ?_ ?_ ?_ ?_
                    · intro j hj
                      rw [Finset.mem_filter, Finset.mem_range] at hj
                      exact Finset.mem_range.mpr (by omega)
                    · intro j₁ hj₁ j₂ hj₂ h
                      rw [Finset.mem_filter] at hj₁ hj₂
                      omega
                    · intro k hk
                      rw [Finset.mem_range] at hk
                      refine ⟨k + (d + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
                    · intro j hj
                      rw [Finset.mem_filter] at hj
                      rw [Nat.sub_add_cancel hj.2]
                  rw [hsplit]
                  exact hsum_k.sum_le_tsum _ (fun _ _ => by positivity)
              _ = Cg * (r₂ / r0) ^ (d + 1) * (∑' k : ℕ, (r₂ / r0) ^ k) := by
                  rw [← tsum_mul_left]
                  refine tsum_congr fun k => ?_
                  rw [pow_add]; ring
              _ ≤ Cg * (r₂ / r0) ^ (d + 1) * 2 := by
                  rw [tsum_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr₂_lt_r0)]
                  gcongr
                  have hq : r₂ / r0 ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 2)]
                    linarith
                  have h1q : (1 / 2 : ℝ) ≤ 1 - r₂ / r0 := by linarith
                  rw [inv_le_comm₀ (by linarith) (by norm_num)]
                  simpa [one_div] using h1q
              _ ≤ r₂ ^ d / 4 := by
                  have hr2_bound : r₂ ≤ r0 ^ (d + 1) / (8 * (Cg + 1)) := min_le_right _ _
                  have hpos8 : (0 : ℝ) < 8 * (Cg + 1) := by positivity
                  have hstep : 8 * (Cg + 1) * r₂ ≤ r0 ^ (d + 1) := by
                    have := (le_div_iff₀ hpos8).mp hr2_bound
                    linarith
                  rw [div_pow, pow_succ r₂ d]
                  have hr0d1 : (0 : ℝ) < r0 ^ (d + 1) := pow_pos hr0 (d + 1)
                  have hcalc : Cg * (r₂ ^ d * r₂ / r0 ^ (d + 1)) * 2 =
                      (2 * Cg * r₂ ^ d * r₂) / r0 ^ (d + 1) := by ring
                  rw [hcalc, div_le_div_iff₀ hr0d1 (by norm_num : (0 : ℝ) < 4)]
                  nlinarith [pow_nonneg hr₂.le d, hr₂]
          · -- Part 2: i ≥ 1
            have hterm1 : ∀ i ∈ Finset.Ico 1 M, ∀ j ∈ Finset.range N,
                ‖c2 (g - Y2 ^ d) i j‖ * r₁ ^ i * r₂ ^ j ≤
                  Cg * (r₁ / r0) ^ i * (r₂ / r0) ^ j := by
              intro i hi j _
              have hi1 : i ≠ 0 := by
                have := (Finset.mem_Ico.mp hi).1; omega
              rw [c2_sub, c2_Y2_pow, if_neg (fun h => hi1 h.1), sub_zero]
              have h0 := hgb0 i j
              have hr0ij : r0 ^ (i + j) ≠ 0 := (pow_pos hr0 (i + j)).ne'
              rw [div_pow, div_pow]
              calc ‖c2 g i j‖ * r₁ ^ i * r₂ ^ j
                  = (‖c2 g i j‖ * r0 ^ (i + j)) * ((r₁ ^ i / r0 ^ i) * (r₂ ^ j / r0 ^ j)) := by
                    rw [pow_add]; field_simp [hr0.ne']
                _ ≤ Cg * ((r₁ ^ i / r0 ^ i) * (r₂ ^ j / r0 ^ j)) := by gcongr
                _ = Cg * (r₁ ^ i / r0 ^ i) * (r₂ ^ j / r0 ^ j) := by ring
            have hsum_j : ∑ j ∈ Finset.range N, (r₂ / r0) ^ j ≤ 2 := by
              have hgeom := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr₂_lt_r0)
              calc ∑ j ∈ Finset.range N, (r₂ / r0) ^ j
                  ≤ ∑' j : ℕ, (r₂ / r0) ^ j := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
                _ = (1 - r₂ / r0)⁻¹ := tsum_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr₂_lt_r0)
                _ ≤ 2 := by
                    have hq : r₂ / r0 ≤ 1 / 2 := by
                      rw [div_le_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 2)]; linarith
                    rw [inv_le_comm₀ (by linarith) (by norm_num)]
                    norm_num; linarith
            have hsum_i : ∑ i ∈ Finset.Ico 1 M, (r₁ / r0) ^ i ≤ 2 * (r₁ / r0) := by
              have hgeom := summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr₁_lt_r0)
              have hshift : ∑ i ∈ Finset.Ico 1 M, (r₁ / r0) ^ i =
                  (r₁ / r0) * ∑ k ∈ Finset.range (M - 1), (r₁ / r0) ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
                · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
                · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
                · intro k hk; rw [Finset.mem_range] at hk
                  exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro i hi; rw [Finset.mem_Ico] at hi
                  rw [← pow_succ', Nat.sub_add_cancel hi.1]
              rw [hshift]
              have hle2 : ∑ k ∈ Finset.range (M - 1), (r₁ / r0) ^ k ≤ 2 := by
                calc ∑ k ∈ Finset.range (M - 1), (r₁ / r0) ^ k
                    ≤ ∑' k : ℕ, (r₁ / r0) ^ k := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
                  _ = (1 - r₁ / r0)⁻¹ := tsum_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr₁_lt_r0)
                  _ ≤ 2 := by
                      have hq : r₁ / r0 ≤ 1 / 2 := by
                        rw [div_le_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 2)]; linarith
                      rw [inv_le_comm₀ (by linarith) (by norm_num)]
                      norm_num; linarith
              calc (r₁ / r0) * ∑ k ∈ Finset.range (M - 1), (r₁ / r0) ^ k
                  ≤ (r₁ / r0) * 2 := by gcongr
                _ = 2 * (r₁ / r0) := mul_comm _ _
            calc ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.range N,
                    ‖c2 (g - Y2 ^ d) i j‖ * r₁ ^ i * r₂ ^ j
                ≤ ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.range N,
                    Cg * (r₁ / r0) ^ i * (r₂ / r0) ^ j :=
                  Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm1 i hi j hj
              _ = Cg * (∑ i ∈ Finset.Ico 1 M, (r₁ / r0) ^ i) *
                    (∑ j ∈ Finset.range N, (r₂ / r0) ^ j) := by
                  rw [Finset.mul_sum (s := Finset.Ico 1 M), Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
              _ ≤ Cg * (2 * (r₁ / r0)) * 2 := by
                  gcongr
              _ = 4 * Cg * (r₁ / r0) := by ring
              _ ≤ r₂ ^ d / 4 := by
                  have hr1_bound : r₁ ≤ r0 * r₂ ^ d / (16 * (Cg + 1)) := min_le_right _ _
                  have hpos16 : (0 : ℝ) < 16 * (Cg + 1) := by positivity
                  have hstep : 16 * (Cg + 1) * r₁ ≤ r0 * r₂ ^ d := by
                    have := (le_div_iff₀ hpos16).mp hr1_bound; linarith
                  rw [mul_div_assoc', div_le_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 4)]
                  nlinarith
      _ = r₂ ^ d / 2 := by ring
  exact hsh.tsum_le_of_sum_le hfin

/-- **Weierstrass Division Theorem (existence)** in `PS2` preserving `HasRadius2`! -/
theorem weierstrass_division_exists {f g : PS2} (hf : HasRadius2 f) (hg : HasRadius2 g) {d : ℕ}
    (hvan : ∀ j < d, c2 g 0 j = 0) (hlead : c2 g 0 d = 1) :
    ∃ q r : PS2, HasRadius2 q ∧ HasRadius2 r ∧
      (∀ i j, d ≤ j → c2 r i j = 0) ∧
      f = q * g + r := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hsf, hsh, hnh⟩ := exists_weierstrass_radii hf hg hvan hlead
  let h := g - Y2 ^ d
  let T : PS2 → PS2 := fun v => -(Q0 d v * h)
  let seq : ℕ → PS2 := fun n => T^[n] f
  have hseq_bound : ∀ n : ℕ, Summable2 (seq n) r₁ r₂ ∧
      norm2 (seq n) r₁ r₂ ≤ (1 / 2 : ℝ) ^ n * norm2 f r₁ r₂ := by
    intro n
    induction n with
    | zero =>
      simp only [seq, Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hsf, le_rfl⟩
    | succ k ih =>
      have hsucc : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k f
      rw [hsucc]
      obtain ⟨hsk, hnk⟩ := ih
      obtain ⟨hsq, hnq⟩ := summable2_Q0 hr₁.le hr₂ d hsk
      obtain ⟨hsm, hnm⟩ := summable2_mul hr₁.le hr₂.le hsq hsh
      refine ⟨summable2_neg hsm, ?_⟩
      rw [norm2_neg]
      have hr2d : 0 < r₂ ^ d := pow_pos hr₂ d
      have hq_le : norm2 (Q0 d (seq k)) r₁ r₂ ≤ norm2 (seq k) r₁ r₂ / r₂ ^ d := by
        rw [le_div_iff₀ hr2d, mul_comm]; exact hnq
      calc norm2 (Q0 d (seq k) * h) r₁ r₂
          ≤ norm2 (Q0 d (seq k)) r₁ r₂ * norm2 h r₁ r₂ := hnm
        _ ≤ (norm2 (seq k) r₁ r₂ / r₂ ^ d) * (r₂ ^ d / 2) :=
            mul_le_mul hq_le hnh (norm2_nonneg _ hr₁.le hr₂.le)
              (div_nonneg (norm2_nonneg _ hr₁.le hr₂.le) hr2d.le)
        _ = (1 / 2 : ℝ) * norm2 (seq k) r₁ r₂ := by field_simp [hr2d.ne']
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * norm2 f r₁ r₂) := by gcongr
        _ = (1 / 2 : ℝ) ^ (k + 1) * norm2 f r₁ r₂ := by rw [pow_succ']; ring
  -- Summability of each coefficient series `n ↦ c2 (seq n) i j`
  have hcoeff_sum : ∀ i j, Summable (fun n : ℕ => c2 (seq n) i j) := by
    intro i j
    have hpos : 0 < r₁ ^ i * r₂ ^ j := by positivity
    refine Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n * (norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j)))
      (summable_half_pow.mul_right _) (fun n => ?_)
    have hc := coeff_le_norm2 hr₁.le hr₂.le (hseq_bound n).1 i j
    have hb := (hseq_bound n).2
    rw [mul_assoc] at hc
    have hle : ‖c2 (seq n) i j‖ ≤ (1 / 2 : ℝ) ^ n * norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j) := by
      rw [le_div_iff₀ hpos]
      exact hc.trans hb
    simpa [mul_div_assoc] using hle
  let u : PS2 := mk2 fun i j => ∑' n : ℕ, c2 (seq n) i j
  -- Show `u` has `HasRadius2`
  have hu_rad : HasRadius2 u := by
    refine ⟨2 * norm2 f r₁ r₂, min r₁ r₂, by linarith [norm2_nonneg f hr₁.le hr₂.le], lt_min hr₁ hr₂,
      fun i j => ?_⟩
    have hmin : (min r₁ r₂) ^ (i + j) ≤ r₁ ^ i * r₂ ^ j := by
      rw [pow_add]
      have hmn : 0 ≤ min r₁ r₂ := (lt_min hr₁ hr₂).le
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hpos : 0 < r₁ ^ i * r₂ ^ j := by positivity
    have htsum_norm : ‖∑' n : ℕ, c2 (seq n) i j‖ ≤
        2 * norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j) := by
      have hsnorm : Summable (fun n : ℕ => ‖c2 (seq n) i j‖) := (hcoeff_sum i j).norm
      have hdom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j))) :=
        summable_half_pow.mul_right _
      calc ‖∑' n : ℕ, c2 (seq n) i j‖
          ≤ ∑' n : ℕ, ‖c2 (seq n) i j‖ := norm_tsum_le_tsum_norm hsnorm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j)) := by
            refine hsnorm.tsum_le_tsum (fun n => ?_) hdom
            have hc := coeff_le_norm2 hr₁.le hr₂.le (hseq_bound n).1 i j
            rw [mul_assoc] at hc
            have hle : ‖c2 (seq n) i j‖ ≤ (1 / 2 : ℝ) ^ n * norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j) := by
              rw [le_div_iff₀ hpos]; exact hc.trans (hseq_bound n).2
            simpa [mul_div_assoc] using hle
        _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j)) := tsum_mul_right
        _ = 2 * norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j) := by rw [tsum_half_pow]; ring
    simp only [u, c2_mk2]
    calc ‖∑' n : ℕ, c2 (seq n) i j‖ * (min r₁ r₂) ^ (i + j)
        ≤ (2 * norm2 f r₁ r₂ / (r₁ ^ i * r₂ ^ j)) * (r₁ ^ i * r₂ ^ j) :=
          mul_le_mul htsum_norm hmin (pow_nonneg (lt_min hr₁ hr₂).le _)
            (div_nonneg (mul_nonneg zero_le_two (norm2_nonneg f hr₁.le hr₂.le)) hpos.le)
      _ = 2 * norm2 f r₁ r₂ := div_mul_cancel₀ _ hpos.ne'
  -- Show `u + Q0 d u * h = f` coefficientwise by telescoping!
  have hfixed : u + Q0 d u * h = f := by
    apply c2_ext; intro i j
    rw [c2_add, c2_mul]
    have hprod_tsum : ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
        c2 (Q0 d u) a b * c2 h (i - a) (j - b) =
        -(∑' n : ℕ, c2 (seq (n + 1)) i j) := by
      have hinner : ∀ b ∈ Finset.range (j + 1), ∀ a ∈ Finset.range (i + 1),
          c2 (Q0 d u) a b * c2 h (i - a) (j - b) =
          ∑' n : ℕ, (c2 (seq n) a (b + d) * c2 h (i - a) (j - b)) := by
        intro b _ a _
        simp only [Q0, u, c2_mk2]
        rw [tsum_mul_right]
      calc ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
              c2 (Q0 d u) a b * c2 h (i - a) (j - b)
          = ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
              ∑' n : ℕ, (c2 (seq n) a (b + d) * c2 h (i - a) (j - b)) :=
            Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => hinner b hb a ha
        _ = ∑ b ∈ Finset.range (j + 1), ∑' n : ℕ,
              ∑ a ∈ Finset.range (i + 1), c2 (seq n) a (b + d) * c2 h (i - a) (j - b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Summable.tsum_finsetSum]
            intro a _
            exact (hcoeff_sum a (b + d)).mul_right _
        _ = ∑' n : ℕ, ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
              c2 (seq n) a (b + d) * c2 h (i - a) (j - b) := by
            rw [Summable.tsum_finsetSum]
            intro b _
            exact summable_sum fun a _ => (hcoeff_sum a (b + d)).mul_right _
        _ = ∑' n : ℕ, -(c2 (seq (n + 1)) i j) := by
            refine tsum_congr fun n => ?_
            have hstep : seq (n + 1) = -(Q0 d (seq n) * h) := Function.iterate_succ_apply' T n f
            rw [hstep, c2_neg, neg_neg, c2_mul]
            simp [Q0]
        _ = -(∑' n : ℕ, c2 (seq (n + 1)) i j) := tsum_neg
    rw [hprod_tsum]
    simp only [u, c2_mk2]
    have hsplit : ∑' n : ℕ, c2 (seq n) i j = c2 (seq 0) i j + ∑' n : ℕ, c2 (seq (n + 1)) i j :=
      (hcoeff_sum i j).tsum_eq_zero_add
    rw [hsplit]
    change c2 f i j + (∑' n : ℕ, c2 (seq (n + 1)) i j) + -(∑' n : ℕ, c2 (seq (n + 1)) i j) = c2 f i j
    ring
  -- Extract q = Q0 d u, r = R0 d u
  have hq_rad : HasRadius2 (Q0 d u) := by
    obtain ⟨Cu, ru, hCu, hru, hub⟩ := hu_rad
    refine ⟨Cu / ru ^ d, ru, by positivity, hru, fun i j => ?_⟩
    simp only [Q0, c2_mk2]
    rw [le_div_iff₀ (pow_pos hru d)]
    have := hub i (j + d)
    have hexp : i + (j + d) = i + j + d := by omega
    rw [hexp, pow_add] at this
    linarith
  have hr_rad : HasRadius2 (R0 d u) := by
    obtain ⟨Cu, ru, hCu, hru, hub⟩ := hu_rad
    refine ⟨Cu, ru, hCu, hru, fun i j => ?_⟩
    simp only [R0, c2_mk2]
    split_ifs
    · exact hub i j
    · simpa using hCu
  refine ⟨Q0 d u, R0 d u, hq_rad, hr_rad, fun i j hj => ?_, ?_⟩
  · simp [R0, Nat.not_lt.mpr hj]
  · calc f = u + Q0 d u * h := hfixed.symm
      _ = (Y2 ^ d * Q0 d u + R0 d u) + Q0 d u * (g - Y2 ^ d) := by rw [split_Q0_R0]
      _ = Q0 d u * g + R0 d u := by ring

/-- **Weierstrass Division Uniqueness** (purely formal in `PS2`!). -/
theorem weierstrass_division_unique {g q₁ q₂ r₁ r₂ : PS2} {d : ℕ}
    (hvan : ∀ j < d, c2 g 0 j = 0) (hlead : c2 g 0 d ≠ 0)
    (hr₁ : ∀ i j, d ≤ j → c2 r₁ i j = 0)
    (hr₂ : ∀ i j, d ≤ j → c2 r₂ i j = 0)
    (heq : q₁ * g + r₁ = q₂ * g + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  suffices hq : q₁ = q₂ by
    refine ⟨hq, ?_⟩
    subst hq
    exact add_left_cancel heq
  -- Put q = q₁ - q₂, r = r₂ - r₁, so q * g = r with c2 r i j = 0 for j ≥ d.
  -- Prove c2 q i j = 0 by strong induction on i, then on j!
  let q := q₁ - q₂
  let r := r₂ - r₁
  have hqr : q * g = r := by
    have : (q₁ - q₂) * g = r₂ - r₁ := by
      calc (q₁ - q₂) * g = (q₁ * g + r₁) - q₂ * g - r₁ := by ring
        _ = (q₂ * g + r₂) - q₂ * g - r₁ := by rw [heq]
        _ = r₂ - r₁ := by ring
    exact this
  have hrz : ∀ i j, d ≤ j → c2 r i j = 0 := fun i j hj => by
    simp [r, hr₁ i j hj, hr₂ i j hj]
  have hqz : ∀ i j, c2 q i j = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ihi =>
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        have h0 := hrz i (j + d) (Nat.le_add_left d j)
        rw [← hqr, c2_mul] at h0
        -- In the double sum for c2 (q * g) i (j + d):
        -- Any term with a < i has c2 q a b = 0 by ihi.
        -- For a = i: term is c2 q i b * c2 g 0 (j + d - b).
        -- If b < j: c2 q i b = 0 by ihj.
        -- If b > j: j + d - b < d, so c2 g 0 (j + d - b) = 0 by hvan.
        -- Only (a = i, b = j) survives, giving c2 q i j * c2 g 0 d = 0!
        have hsum_eq : ∑ b ∈ Finset.range (j + d + 1), ∑ a ∈ Finset.range (i + 1),
            c2 q a b * c2 g (i - a) (j + d - b) = c2 q i j * c2 g 0 d := by
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro a ha hne
              have hai : a < i := by
                have := Finset.mem_range.mp ha; omega
              simp [ihi a hai j]
            · intro hi_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi_not
          · intro b hb hne
            refine Finset.sum_eq_zero fun a ha => ?_
            have hai_le : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            by_cases hlt : a < i
            · simp [ihi a hlt b]
            · have haeq : a = i := by omega
              subst haeq
              rw [Nat.sub_self]
              by_cases hbj : b < j
              · simp [ihj b hbj]
              · have hgt : j < b := by omega
                have hrem : j + d - b < d := by
                  have : b ≤ j + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
                  omega
                simp [hvan _ hrem]
          · intro hj_not; exact absurd (Finset.mem_range.mpr (by omega)) hj_not
        rw [hsum_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_right hlead
  have hsub : q₁ - q₂ = 0 := c2_ext fun i j => by simpa [q] using hqz i j
  exact sub_eq_zero.mp hsub

/-- **Unit criterion in `Conv2`** (special case `d = 0` of Weierstrass Division!). -/
lemma isUnit_conv2_iff (g : Conv2) : IsUnit g ↔ c2 g.1 0 0 ≠ 0 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    intro h0
    have h1 : c2 (a.1 * b.1) 0 0 = 1 := by
      have : (a * b).1 = 1 := congrArg Subtype.val hab
      simpa using congrArg (fun x => c2 x 0 0) this
    rw [c2_mul] at h1
    simp [h0] at h1
  · intro h0
    let c := c2 g.1 0 0
    let g' : PS2 := C2 c⁻¹ * g.1
    have hg'_rad : HasRadius2 g' := hasRadius2_mul (hasRadius2_C2 c⁻¹) g.2
    have hg'_lead : c2 g' 0 0 = 1 := by
      simp only [g', c2_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, c2_C2,
        and_self, ↓reduceIte]
      exact inv_mul_cancel₀ h0
    obtain ⟨q, r, hq_rad, _, hr0, hdiv⟩ :=
      weierstrass_division_exists hasRadius2_one hg'_rad (d := 0) (fun _ h => by omega) hg'_lead
    have hr_zero : r = 0 := c2_ext fun i j => hr0 i j (Nat.zero_le j)
    rw [hr_zero, add_zero] at hdiv
    let inv_el : Conv2 := ⟨q * C2 c⁻¹, hasRadius2_mul hq_rad (hasRadius2_C2 c⁻¹)⟩
    have hmul : g * inv_el = 1 := by
      apply Subtype.ext
      change g.1 * (q * C2 c⁻¹) = 1
      calc g.1 * (q * C2 c⁻¹) = q * (C2 c⁻¹ * g.1) := by ring
        _ = 1 := hdiv.symm
    exact isUnit_iff_exists_inv.mpr ⟨inv_el, hmul⟩

/-- **Weierstrass Preparation Theorem** in `Conv2`! -/
theorem weierstrass_preparation {g : Conv2} {d : ℕ}
    (hvan : ∀ j < d, c2 g.1 0 j = 0) (hlead : c2 g.1 0 d ≠ 0) :
    ∃ u W : Conv2, IsUnit u ∧
      (∀ i j, d < j → c2 W.1 i j = 0) ∧
      (∀ i, c2 W.1 i d = if i = 0 then 1 else 0) ∧
      (∀ j < d, c2 W.1 0 j = 0) ∧
      g = u * W := by
  let c := c2 g.1 0 d
  let g' : PS2 := C2 c⁻¹ * g.1
  have hg'_rad : HasRadius2 g' := hasRadius2_mul (hasRadius2_C2 c⁻¹) g.2
  have hg'_van : ∀ j < d, c2 g' 0 j = 0 := by
    intro j hj
    simp only [g', c2_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [c2_C2]
    split_ifs with h
    · rw [h.2, Nat.sub_zero, hvan j hj, mul_zero]
    · rw [zero_mul]
  have hg'_lead : c2 g' 0 d = 1 := by
    simp only [g', c2_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
    rw [Finset.sum_eq_single 0]
    · simp only [c2_C2, and_self, ↓reduceIte, Nat.sub_zero]
      exact inv_mul_cancel₀ hlead
    · intro b _ hb; simp [c2_C2, hb]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0
  have hYpow_rad : HasRadius2 (Y2 ^ d) := conv2Subring.pow_mem hasRadius2_Y2 d
  obtain ⟨q, r, hq_rad, hr_rad, hr_deg, hdiv⟩ :=
    weierstrass_division_exists hYpow_rad hg'_rad hg'_van hg'_lead
  -- Evaluate at x = 0: for j < d, 0 = c2 (q * g' + r) 0 j = c2 r 0 j;
  -- for j = d, 1 = c2 q 0 0 * c2 g' 0 d + c2 r 0 d = c2 q 0 0.
  have hqg_0 : ∀ j < d, c2 (q * g') 0 j = 0 := by
    intro j hj
    rw [c2_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
    have hrem : j - b < d := by omega
    rw [hg'_van _ hrem, mul_zero]
  have hr_0 : ∀ j < d, c2 r 0 j = 0 := by
    intro j hj
    have h := congrArg (fun x => c2 x 0 j) hdiv
    rw [c2_Y2_pow, if_neg (by omega), c2_add, hqg_0 j hj, zero_add] at h
    exact h.symm
  have hq_00 : c2 q 0 0 = 1 := by
    have h := congrArg (fun x => c2 x 0 d) hdiv
    rw [c2_Y2_pow, if_pos ⟨rfl, rfl⟩, c2_add, hr_deg 0 d le_rfl, add_zero, c2_mul] at h
    rw [Finset.sum_eq_single 0] at h
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.sub_zero,
        hg'_lead, mul_one] at h
      exact h.symm
    · intro b hb_mem hb
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_mem)
      have hrem : d - b < d := by omega
      rw [hg'_van _ hrem, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0
  let q_c : Conv2 := ⟨q, hq_rad⟩
  have hq_unit : IsUnit q_c := (isUnit_conv2_iff q_c).mpr (by rw [hq_00]; exact one_ne_zero)
  obtain ⟨qu, hqu⟩ := hq_unit
  let c_c : Conv2 := ⟨C2 c, hasRadius2_C2 c⟩
  have hc_unit : IsUnit c_c := (isUnit_conv2_iff c_c).mpr (by simpa [c_c] using hlead)
  let W : Conv2 := ⟨Y2 ^ d - r, hasRadius2_add hYpow_rad (hasRadius2_neg hr_rad)⟩
  let u : Conv2 := c_c * (qu⁻¹ : Conv2ˣ)
  refine ⟨u, W, hc_unit.mul (Units.isUnit _), ?_, ?_, ?_, ?_⟩
  · intro i j hj
    simp only [W, c2_sub, c2_Y2_pow, hr_deg i j hj.le, sub_zero]
    rw [if_neg (fun h => by omega)]
  · intro i
    simp only [W, c2_sub, c2_Y2_pow, hr_deg i d le_rfl, sub_zero, and_true]
  · intro j hj
    simp only [W, c2_sub, c2_Y2_pow, hr_0 j hj, sub_zero]
    rw [if_neg (fun h => by omega)]
  · -- Show g = c_c * qu⁻¹ * W, equivalently q_c * (C2 c⁻¹ * g) = W
    have h1 : q_c * ⟨g', hg'_rad⟩ = W := by
      apply Subtype.ext
      change q * g' = Y2 ^ d - r
      calc q * g' = (q * g' + r) - r := by ring
        _ = Y2 ^ d - r := by rw [← hdiv]
    have h2 : ⟨g', hg'_rad⟩ = (qu⁻¹ : Conv2ˣ) * W := by
      calc (⟨g', hg'_rad⟩ : Conv2) = (qu⁻¹ : Conv2ˣ) * (q_c * ⟨g', hg'_rad⟩) := by
            rw [← mul_assoc, ← hqu, Units.inv_mul, one_mul]
        _ = (qu⁻¹ : Conv2ˣ) * W := by rw [h1]
    have h3 : c_c * ⟨g', hg'_rad⟩ = g := by
      apply Subtype.ext
      change C2 c * (C2 c⁻¹ * g.1) = g.1
      have hcc : C2 c * C2 c⁻¹ = 1 := by
        apply c2_ext; intro i j
        rw [c2_mul, c2_one]
        by_cases h : i = 0 ∧ j = 0
        · rcases h with ⟨rfl, rfl⟩
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, c2_C2,
            and_self, ↓reduceIte]
          exact mul_inv_cancel₀ hlead
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
          rw [c2_C2, c2_C2]
          by_cases hab : a = 0 ∧ b = 0
          · rcases hab with ⟨rfl, rfl⟩
            have hne : ¬ (i - 0 = 0 ∧ j - 0 = 0) := by simpa using h
            rw [if_pos ⟨rfl, rfl⟩, if_neg hne, mul_zero]
          · rw [if_neg hab, zero_mul]
      rw [← mul_assoc, hcc, one_mul]
    calc g = c_c * ⟨g', hg'_rad⟩ := h3.symm
      _ = c_c * ((qu⁻¹ : Conv2ˣ) * W) := by rw [h2]
      _ = u * W := by simp [u, mul_assoc]

/-! ## Section 4: `Conv1` DVR/UFD, Polynomial Embedding, Shear, and `Conv2` UFD -/

/-- Embed `Conv1` into `Conv2` as functions of `x` alone (constant in `y`). -/
noncomputable def embed12 : Conv1 →+* Conv2 where
  toFun f := ⟨PowerSeries.C f.1, by
    obtain ⟨C, r, hC, hr, hb⟩ := f.2
    refine ⟨C, r, hC, hr, fun i j => ?_⟩
    simp only [c2, PowerSeries.coeff_C]
    split_ifs with hj
    · subst hj; simpa using hb i
    · simpa using hC⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' f g := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' f g := by apply Subtype.ext; simp

lemma c2_embed12 (f : Conv1) (i j : ℕ) :
    c2 (embed12 f).1 i j = if j = 0 then PowerSeries.coeff i f.1 else 0 := by
  simp only [c2, embed12, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_C]
  split_ifs <;> simp

/-- Unit criterion in `Conv1`: `f` is a unit iff `coeff 0 f ≠ 0`. -/
lemma isUnit_conv1_iff (f : Conv1) : IsUnit f ↔ PowerSeries.coeff 0 f.1 ≠ 0 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩ h0
    have h1 : PowerSeries.coeff 0 (a.1 * b.1) = 1 := by
      have : (a * b).1 = 1 := congrArg Subtype.val hab
      simpa using congrArg (PowerSeries.coeff 0) this
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h1
    simp [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    simp [h0] at h1
  · intro h0
    have h2 : IsUnit (embed12 f) := by
      rw [isUnit_conv2_iff, c2_embed12, if_pos rfl]
      exact h0
    obtain ⟨u, hu⟩ := h2
    -- Extract the j = 0 slice of u⁻¹!
    let g1 : PowerSeries ℂ := PowerSeries.coeff 0 (u⁻¹ : Conv2ˣ).1.1
    have hg1_rad : HasRadius1 g1 := by
      obtain ⟨C, r, hC, hr, hb⟩ := (u⁻¹ : Conv2ˣ).1.2
      exact ⟨C, r, hC, hr, fun n => by simpa [g1, c2] using hb n 0⟩
    let g : Conv1 := ⟨g1, hg1_rad⟩
    have hmul : f * g = 1 := by
      apply Subtype.ext; ext n
      have heq : (embed12 f).1 * (u⁻¹ : Conv2ˣ).1.1 = 1 := by
        change (embed12 f * (u⁻¹ : Conv2ˣ).1).1 = 1
        rw [← hu, Units.mul_inv]; rfl
      have hc := congrArg (fun x => c2 x n 0) heq
      rw [c2_mul, c2_one] at hc
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        c2_embed12, ↓reduceIte, and_true] at hc
      change PowerSeries.coeff n (f.1 * g1) = PowerSeries.coeff n 1
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f.1 * PowerSeries.coeff b g1)]
      exact hc
    exact isUnit_iff_exists_inv.mpr ⟨g, hmul⟩

noncomputable def X1 : Conv1 := ⟨PowerSeries.X, hasRadius1_X⟩

lemma X1_prime : Prime X1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x : Conv1 => PowerSeries.coeff 1 x.1) h0
    simp [X1] at this
  · rw [isUnit_conv1_iff]; simp [X1]
  · intro a b hab
    obtain ⟨c, hc⟩ := hab
    have h0 : PowerSeries.coeff 0 (a.1 * b.1) = 0 := by
      have hval : a.1 * b.1 = X1.1 * c.1 := congrArg Subtype.val hc
      rw [hval, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      simp [X1]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · left
      let q : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) a.1
      have hq_rad : HasRadius1 q := by
        obtain ⟨C, r, hC, hr, hb'⟩ := a.2
        refine ⟨C / r, r, by positivity, hr, fun n => ?_⟩
        rw [le_div_iff₀ hr]
        have := hb' (n + 1)
        rw [pow_succ] at this
        simpa [q, mul_assoc] using this
      refine ⟨⟨q, hq_rad⟩, ?_⟩
      apply Subtype.ext; ext n
      cases n with
      | zero =>
        change PowerSeries.coeff 0 a.1 = PowerSeries.coeff 0 (PowerSeries.X * q)
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, ha]
      | succ k =>
        change PowerSeries.coeff (k + 1) a.1 = PowerSeries.coeff (k + 1) (PowerSeries.X * q)
        rw [PowerSeries.coeff_succ_X_mul]
        simp [q]
    · right
      let q : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) b.1
      have hq_rad : HasRadius1 q := by
        obtain ⟨C, r, hC, hr, hb'⟩ := b.2
        refine ⟨C / r, r, by positivity, hr, fun n => ?_⟩
        rw [le_div_iff₀ hr]
        have := hb' (n + 1)
        rw [pow_succ] at this
        simpa [q, mul_assoc] using this
      refine ⟨⟨q, hq_rad⟩, ?_⟩
      apply Subtype.ext; ext n
      cases n with
      | zero =>
        change PowerSeries.coeff 0 b.1 = PowerSeries.coeff 0 (PowerSeries.X * q)
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, hb]
      | succ k =>
        change PowerSeries.coeff (k + 1) b.1 = PowerSeries.coeff (k + 1) (PowerSeries.X * q)
        rw [PowerSeries.coeff_succ_X_mul]
        simp [q]

lemma conv1_eq_X1_pow_mul_unit {f : Conv1} (hf : f ≠ 0) :
    ∃ (k : ℕ) (u : Conv1), IsUnit u ∧ f = X1 ^ k * u := by
  have hex : ∃ n, PowerSeries.coeff n f.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf; apply Subtype.ext; ext n; exact hall n
  classical
  let k := Nat.find hex
  have hk_ne : PowerSeries.coeff k f.1 ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ m < k, PowerSeries.coeff m f.1 = 0 := fun m hm => by
    by_contra h; exact Nat.find_min hex hm h
  let u1 : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + k) f.1
  have hu_rad : HasRadius1 u1 := by
    obtain ⟨C, r, hC, hr, hb⟩ := f.2
    refine ⟨C / r ^ k, r, by positivity, hr, fun n => ?_⟩
    rw [le_div_iff₀ (pow_pos hr k)]
    have := hb (n + k)
    rw [pow_add] at this
    simpa [u1, mul_assoc] using this
  let u : Conv1 := ⟨u1, hu_rad⟩
  have hu_unit : IsUnit u := (isUnit_conv1_iff u).mpr (by simpa [u, u1] using hk_ne)
  refine ⟨k, u, hu_unit, ?_⟩
  apply Subtype.ext; ext n
  change PowerSeries.coeff n f.1 = PowerSeries.coeff n (PowerSeries.X ^ k * u1)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (PowerSeries.X ^ k) * PowerSeries.coeff b u1)]
  by_cases hnk : n < k
  · rw [hk_lt n hnk]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a < k := by have := Finset.mem_range.mp ha; omega
    rw [PowerSeries.coeff_X_pow, if_neg ha'.ne, zero_mul]
  · have hge : k ≤ n := Nat.not_lt.mp hnk
    rw [Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
      simp [u1, Nat.sub_add_cancel hge]
    · intro b _ hb
      rw [PowerSeries.coeff_X_pow, if_neg hb, zero_mul]
    · intro hk_not; exact absurd (Finset.mem_range.mpr (by omega)) hk_not

instance : UniqueFactorizationMonoid Conv1 := by
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro a ha
  obtain ⟨k, u, hu, rfl⟩ := conv1_eq_X1_pow_mul_unit ha
  refine ⟨Multiset.replicate k X1, fun b hb => ?_, ?_⟩
  · rw [Multiset.eq_of_mem_replicate hb]; exact X1_prime
  · rw [Multiset.prod_replicate]
    obtain ⟨u', rfl⟩ := hu
    exact ⟨u', rfl⟩

/-- Embed `Polynomial Conv1` into `Conv2` (sending `Polynomial.X ↦ Y2`). -/
noncomputable def polyToConv2 : Polynomial Conv1 →+* Conv2 :=
  Polynomial.eval₂RingHom embed12 ⟨Y2, hasRadius2_Y2⟩

lemma c2_polyToConv2 (P : Polynomial Conv1) (i j : ℕ) :
    c2 (polyToConv2 P).1 i j = PowerSeries.coeff i (P.coeff j).1 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial n a =>
    have hval : (polyToConv2 (Polynomial.monomial n a)).1 = (embed12 a).1 * Y2 ^ n := by
      simp [polyToConv2, Polynomial.eval₂_monomial]
    rw [hval, mul_comm, c2_Y2_pow_mul, c2_embed12, Polynomial.coeff_monomial]
    by_cases hnj : n = j
    · subst hnj; simp
    · rw [if_neg hnj]
      split_ifs with h1 h2
      · omega
      · rfl
      · simp

lemma polyToConv2_injective : Function.Injective polyToConv2 := by
  intro P Q h
  ext j i
  have := congrArg (fun x : Conv2 => c2 x.1 i j) h
  simpa [c2_polyToConv2] using this

/-- Any `W : Conv2` with `∀ i j, d < j → c2 W.1 i j = 0` comes from a polynomial in `Conv1[y]`
of degree `≤ d`. -/
lemma exists_poly_of_deg_le (W : Conv2) (d : ℕ) (hdeg : ∀ i j, d < j → c2 W.1 i j = 0) :
    ∃ P : Polynomial Conv1, P.natDegree ≤ d ∧ polyToConv2 P = W := by
  let coeffFn : ℕ → Conv1 := fun j =>
    ⟨PowerSeries.coeff j W.1, by
      obtain ⟨C, r, hC, hr, hb⟩ := W.2
      refine ⟨C / r ^ j, r, by positivity, hr, fun i => ?_⟩
      rw [le_div_iff₀ (pow_pos hr j)]
      have := hb i j
      rw [pow_add] at this
      simpa [c2, mul_assoc] using this⟩
  let P : Polynomial Conv1 := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (coeffFn j)
  refine ⟨P, ?_, ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [if_neg (by omega)]
  · apply Subtype.ext; apply c2_ext; intro i j
    rw [c2_polyToConv2]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hjd : j ≤ d
    · rw [Finset.sum_eq_single j]
      · simp [coeffFn, c2]
      · intro k _ hkj; simp [hkj]
      · intro hj_not; exact absurd (Finset.mem_range.mpr (by omega)) hj_not
    · rw [hdeg i j (by omega)]
      have h0 : ∑ k ∈ Finset.range (d + 1), (if k = j then coeffFn k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk
        rw [if_neg (by omega)]
      rw [h0]; simp

/-- A polynomial `P ∈ Conv1[y]` is a Weierstrass polynomial of degree `d`: monic of degree `d`,
and all lower coefficients vanish at `x = 0`. -/
def IsWeierstrass (P : Polynomial Conv1) (d : ℕ) : Prop :=
  P.Monic ∧ P.natDegree = d ∧ ∀ j < d, PowerSeries.coeff 0 (P.coeff j).1 = 0

lemma isWeierstrass_c2_van {P : Polynomial Conv1} {d : ℕ} (hP : IsWeierstrass P d) :
    ∀ j < d, c2 (polyToConv2 P).1 0 j = 0 := fun j hj => by
  rw [c2_polyToConv2]; exact hP.2.2 j hj

lemma isWeierstrass_c2_lead {P : Polynomial Conv1} {d : ℕ} (hP : IsWeierstrass P d) :
    c2 (polyToConv2 P).1 0 d = 1 := by
  rw [c2_polyToConv2, ← hP.2.1]
  have : P.coeff P.natDegree = 1 := hP.1.leadingCoeff
  rw [this]; simp

/-- Key divisibility descent: if `P` is Weierstrass of degree `d` and `Q ∈ Conv1[y]`,
then `polyToConv2 P ∣ polyToConv2 Q` in `Conv2` iff `P ∣ Q` in `Conv1[y]`. -/
lemma weierstrass_dvd_iff {P Q : Polynomial Conv1} {d : ℕ} (hP : IsWeierstrass P d) :
    polyToConv2 P ∣ polyToConv2 Q ↔ P ∣ Q := by
  constructor
  · rintro ⟨q₂, hq₂⟩
    let q₁ := Q /ₘ P
    let r₁ := Q %ₘ P
    have hdiv₁ : Q = P * q₁ + r₁ := by
      rw [add_comm]; exact (Polynomial.modByMonic_add_div Q P).symm
    have hr₁_deg : ∀ i j, d ≤ j → c2 (polyToConv2 r₁).1 i j = 0 := by
      intro i j hj
      rw [c2_polyToConv2]
      by_cases hr0 : r₁ = 0
      · simp [hr0]
      · have hlt : r₁.degree < P.degree := Polynomial.degree_modByMonic_lt Q hP.1
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hP.1.ne_zero,
          hP.2.1, Nat.cast_lt] at hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have heq : q₂.1 * (polyToConv2 P).1 + 0 = (polyToConv2 q₁).1 * (polyToConv2 P).1 + (polyToConv2 r₁).1 := by
      rw [add_zero, mul_comm q₂.1, ← conv2Subring.coe_mul, ← hq₂, hdiv₁, map_add, map_mul]
      simp [mul_comm]
    have huniq := weierstrass_division_unique (isWeierstrass_c2_van hP)
      (by rw [isWeierstrass_c2_lead hP]; exact one_ne_zero)
      (fun _ _ _ => c2_zero _ _) hr₁_deg heq
    have hr₁_zero : r₁ = 0 := polyToConv2_injective (by
      rw [map_zero]; apply Subtype.ext; exact huniq.2.symm)
    rw [hr₁_zero, add_zero] at hdiv₁
    exact ⟨q₁, hdiv₁⟩
  · rintro ⟨q, rfl⟩
    exact ⟨polyToConv2 q, map_mul polyToConv2 P q⟩

/-- Every prime (irreducible) Weierstrass polynomial in `Conv1[y]` stays prime in `Conv2`! -/
lemma prime_polyToConv2_of_isWeierstrass {P : Polynomial Conv1} {d : ℕ}
    (hP : IsWeierstrass P d) (hprime : Prime P) : Prime (polyToConv2 P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exact hprime.ne_zero (polyToConv2_injective (by simpa using h0))
  · rw [isUnit_conv2_iff]
    have hd : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.1 (hP.2.1.trans hd_eq)
      exact hprime.not_isUnit (hP1 ▸ isUnit_one)
    simp [isWeierstrass_c2_van hP 0 hd]
  · intro a b hab
    have hlead1 : c2 (polyToConv2 P).1 0 d = 1 := isWeierstrass_c2_lead hP
    obtain ⟨qa, ra, hqa_rad, hra_rad, hra_deg, ha_div⟩ :=
      weierstrass_division_exists a.2 (polyToConv2 P).2 (isWeierstrass_c2_van hP) hlead1
    obtain ⟨qb, rb, hqb_rad, hrb_rad, hrb_deg, hb_div⟩ :=
      weierstrass_division_exists b.2 (polyToConv2 P).2 (isWeierstrass_c2_van hP) hlead1
    obtain ⟨Ra, _, hRa⟩ := exists_poly_of_deg_le ⟨ra, hra_rad⟩ d (fun i j hj => hra_deg i j hj.le)
    obtain ⟨Rb, _, hRb⟩ := exists_poly_of_deg_le ⟨rb, hrb_rad⟩ d (fun i j hj => hrb_deg i j hj.le)
    have ha_eq : a = ⟨qa, hqa_rad⟩ * polyToConv2 P + polyToConv2 Ra := by
      apply Subtype.ext; rw [hRa]; exact ha_div
    have hb_eq : b = ⟨qb, hqb_rad⟩ * polyToConv2 P + polyToConv2 Rb := by
      apply Subtype.ext; rw [hRb]; exact hb_div
    have hdvd_prod : polyToConv2 P ∣ polyToConv2 (Ra * Rb) := by
      rw [map_mul]
      obtain ⟨c, hc⟩ := hab
      refine ⟨c - (⟨qa, hqa_rad⟩ * ⟨qb, hqb_rad⟩ * polyToConv2 P +
          ⟨qa, hqa_rad⟩ * polyToConv2 Rb + ⟨qb, hqb_rad⟩ * polyToConv2 Ra), ?_⟩
      calc polyToConv2 Ra * polyToConv2 Rb
          = a * b - polyToConv2 P * (⟨qa, hqa_rad⟩ * ⟨qb, hqb_rad⟩ * polyToConv2 P +
              ⟨qa, hqa_rad⟩ * polyToConv2 Rb + ⟨qb, hqb_rad⟩ * polyToConv2 Ra) := by
            rw [ha_eq, hb_eq]; ring
        _ = polyToConv2 P * c - polyToConv2 P * (⟨qa, hqa_rad⟩ * ⟨qb, hqb_rad⟩ * polyToConv2 P +
              ⟨qa, hqa_rad⟩ * polyToConv2 Rb + ⟨qb, hqb_rad⟩ * polyToConv2 Ra) := by rw [hc]
        _ = _ := by ring
    rw [weierstrass_dvd_iff hP] at hdvd_prod
    rcases hprime.dvd_or_dvd hdvd_prod with hRa_dvd | hRb_dvd
    · left
      rw [← weierstrass_dvd_iff hP] at hRa_dvd
      obtain ⟨t, ht⟩ := hRa_dvd
      exact ⟨⟨qa, hqa_rad⟩ + t, by rw [ha_eq, ht]; ring⟩
    · right
      rw [← weierstrass_dvd_iff hP] at hRb_dvd
      obtain ⟨t, ht⟩ := hRb_dvd
      exact ⟨⟨qb, hqb_rad⟩ + t, by rw [hb_eq, ht]; ring⟩

/-- Evaluation at `x = 0` on `Conv1` (constant term ring hom `Conv1 →+* ℂ`). -/
noncomputable def evalZero1 : Conv1 →+* ℂ where
  toFun f := PowerSeries.coeff 0 f.1
  map_one' := by simp
  map_mul' f g := by
    change PowerSeries.coeff 0 (f.1 * g.1) = _
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  map_zero' := by simp
  map_add' f g := by simp

/-- Any factor of a Weierstrass polynomial in `Conv1[y]` is associated to a Weierstrass polynomial! -/
lemma isWeierstrass_of_dvd {P Q : Polynomial Conv1} {d : ℕ}
    (hP : IsWeierstrass P d) (hQ : Q ∣ P) :
    ∃ (u : Conv1) (Q' : Polynomial Conv1), IsUnit u ∧ Q = Polynomial.C u * Q' ∧
      IsWeierstrass Q' Q'.natDegree := by
  obtain ⟨R, hPR⟩ := hQ
  have hlead_mul : Q.leadingCoeff * R.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hPR, hP.1.leadingCoeff]
  have hu : IsUnit Q.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨R.leadingCoeff, hlead_mul⟩
  obtain ⟨u, hu_eq⟩ := hu
  let Q' : Polynomial Conv1 := Polynomial.C (u⁻¹ : Conv1ˣ).1 * Q
  have hQ_eq : Q = Polynomial.C u.1 * Q' := by
    simp only [Q', ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hQ'_monic : Q'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (Units.ne_zero _),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, ← hu_eq, Units.inv_mul]
  have hQ'_dvd : Q' ∣ P := by
    refine ⟨Polynomial.C u.1 * R, ?_⟩
    rw [hPR, hQ_eq]; ring
  obtain ⟨R', hPR'⟩ := hQ'_dvd
  -- Map to ℂ[y] via evalZero1: (map Q') * (map R') = map P = X^d
  have hmapP : P.map evalZero1 = Polynomial.X ^ d := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    by_cases hjd : j < d
    · rw [if_neg hjd.ne]; exact hP.2.2 j hjd
    · by_cases hjeq : j = d
      · subst hjeq
        rw [if_pos rfl, ← hP.2.1]
        have hlc : P.coeff P.natDegree = 1 := hP.1.leadingCoeff
        rw [hlc, map_one]
      · rw [if_neg hjeq]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.2.1]; omega), map_zero]
  have hmap_dvd : Q'.map evalZero1 ∣ Polynomial.X ^ d := by
    refine ⟨R'.map evalZero1, ?_⟩
    rw [← Polynomial.map_mul, ← hPR', hmapP]
  have hQ'_map_monic : (Q'.map evalZero1).Monic := hQ'_monic.map evalZero1
  obtain ⟨k, _, hQ'_map_eq⟩ := (dvd_prime_pow Polynomial.prime_X d).mp hmap_dvd
  -- Wait: Associated (Q'.map evalZero1) (X^k) and both are monic, so equal!
  have hQ'_eq_Xk : Q'.map evalZero1 = Polynomial.X ^ k := by
    obtain ⟨v, hv⟩ := hQ'_map_eq
    have hv_lead : (Q'.map evalZero1).leadingCoeff * (v : Polynomial ℂ).leadingCoeff =
        (Polynomial.X ^ k : Polynomial ℂ).leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, hv]
    have hv_deg : (v : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit v.isUnit
    have hv1 : (v : Polynomial ℂ) = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg]
      have hvlc : (v : Polynomial ℂ).leadingCoeff = 1 := by
        simpa [hQ'_map_monic.leadingCoeff] using hv_lead
      have hv0 : (v : Polynomial ℂ).coeff 0 = 1 := by
        rw [← hv_deg]; exact hvlc
      rw [hv0, map_one]
    simpa [hv1] using hv
  have hk_deg : Q'.natDegree = k := by
    have h1 : (Q'.map evalZero1).natDegree = Q'.natDegree := hQ'_monic.natDegree_map evalZero1
    rw [hQ'_eq_Xk, Polynomial.natDegree_X_pow] at h1
    exact h1.symm
  refine ⟨u.1, Q', Units.isUnit u, hQ_eq, hQ'_monic, rfl, fun j hj => ?_⟩
  have := congrArg (fun p => p.coeff j) hQ'_eq_Xk
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg (by omega)] at this
  exact this

/-! ### Shear automorphism `(x, y) ↦ (x + λ y, y)` on `PS2` and `Conv2` -/

/-- Formal shear on `PS2`: `(shearPS λ f)(x, y) = f(x + λ y, y)`. -/
noncomputable def shearPS (lam : ℂ) (f : PS2) : PS2 :=
  mk2 fun i j => ∑ m ∈ Finset.range (j + 1), (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f (i + m) (j - m)

lemma c2_shearPS (lam : ℂ) (f : PS2) (i j : ℕ) :
    c2 (shearPS lam f) i j =
      ∑ m ∈ Finset.range (j + 1), (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f (i + m) (j - m) := by
  simp [shearPS]

lemma hasRadius2_shearPS (lam : ℂ) {f : PS2} (hf : HasRadius2 f) :
    HasRadius2 (shearPS lam f) := by
  obtain ⟨C, r, hC, hr, hb⟩ := hf
  let r' := r / (1 + ‖lam‖)
  have hr' : 0 < r' := by positivity
  refine ⟨C, r', hC, hr', fun i j => ?_⟩
  rw [c2_shearPS]
  have h1 : ‖∑ m ∈ Finset.range (j + 1), (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f (i + m) (j - m)‖ ≤
      ∑ m ∈ Finset.range (j + 1), (Nat.choose (i + j) m : ℝ) * ‖lam‖ ^ m * (C / r ^ (i + j)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hch : (Nat.choose (i + m) i : ℝ) ≤ (Nat.choose (i + j) m : ℝ) := by
      have hsym : Nat.choose (i + m) i = Nat.choose (i + m) m := by
        rw [← Nat.choose_symm_add, add_comm]
      rw [hsym]
      exact Nat.cast_le.mpr (Nat.choose_le_choose m (by omega))
    have hcf : ‖c2 f (i + m) (j - m)‖ ≤ C / r ^ (i + j) := by
      rw [le_div_iff₀ (pow_pos hr (i + j))]
      have hexp : i + m + (j - m) = i + j := by omega
      rw [← hexp]
      exact hb (i + m) (j - m)
    gcongr
  have hbinom : ∑ m ∈ Finset.range (j + 1), (Nat.choose (i + j) m : ℝ) * ‖lam‖ ^ m ≤
      (1 + ‖lam‖) ^ (i + j) := by
    rw [add_comm (1 : ℝ) ‖lam‖, add_pow]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (i + j + 1) :=
      Finset.range_mono (by omega)
    calc ∑ m ∈ Finset.range (j + 1), (Nat.choose (i + j) m : ℝ) * ‖lam‖ ^ m
        = ∑ m ∈ Finset.range (j + 1), ‖lam‖ ^ m * (1 : ℝ) ^ (i + j - m) * (Nat.choose (i + j) m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => by simp; ring
      _ ≤ ∑ m ∈ Finset.range (i + j + 1), ‖lam‖ ^ m * (1 : ℝ) ^ (i + j - m) * (Nat.choose (i + j) m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hpos_r : 0 < r ^ (i + j) := pow_pos hr (i + j)
  have hpos_lam : 0 < (1 + ‖lam‖) ^ (i + j) := by positivity
  calc ‖∑ m ∈ Finset.range (j + 1), (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f (i + m) (j - m)‖ * r' ^ (i + j)
      ≤ (∑ m ∈ Finset.range (j + 1), (Nat.choose (i + j) m : ℝ) * ‖lam‖ ^ m * (C / r ^ (i + j))) * r' ^ (i + j) := by
        gcongr
    _ = (∑ m ∈ Finset.range (j + 1), (Nat.choose (i + j) m : ℝ) * ‖lam‖ ^ m) * (C / r ^ (i + j)) * r' ^ (i + j) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + ‖lam‖) ^ (i + j) * (C / r ^ (i + j)) * r' ^ (i + j) := by gcongr
    _ = C := by
        simp only [r', div_pow]
        field_simp [hpos_r.ne', hpos_lam.ne']

lemma shearPS_zero_arg (f : PS2) : shearPS 0 f = f := by
  apply c2_ext; intro i j
  rw [c2_shearPS, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [zero_pow hm]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

lemma shearPS_add (lam : ℂ) (f g : PS2) : shearPS lam (f + g) = shearPS lam f + shearPS lam g := by
  apply c2_ext; intro i j
  simp [c2_shearPS, mul_add, Finset.sum_add_distrib]

lemma shearPS_one (lam : ℂ) : shearPS lam 1 = 1 := by
  apply c2_ext; intro i j
  rw [c2_shearPS, c2_one]
  by_cases h : i = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [c2_one]
    split_ifs with h1
    · exfalso; apply h; omega
    · simp

/-- Polynomial truncation of `f : PS2` up to total degree `N`, as an element of `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def truncMv (N : ℕ) (f : PS2) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    MvPolynomial.C (c2 f i j) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

private lemma C_mul_X0_pow_mul_X1_pow (c : ℂ) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b]) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one, mul_one]
  refine congrArg (fun d => MvPolynomial.monomial d c) ?_
  ext k; fin_cases k <;> simp

lemma coeff_truncMv (N : ℕ) (f : PS2) (i j : ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (truncMv N f) =
      if i ≤ N ∧ j ≤ N then c2 f i j else 0 := by
  simp only [truncMv, MvPolynomial.coeff_sum]
  simp_rw [C_mul_X0_pow_mul_X1_pow, MvPolynomial.coeff_monomial]
  by_cases h : i ≤ N ∧ j ≤ N
  · rw [if_pos h, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro heq
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
        simp at this; exact hb this
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro heq
      have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
      simp at this; exact ha this
    · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg]
    intro heq
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
    simp at h0 h1
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    exact h ⟨by omega, by omega⟩

/-- Ring homomorphism on `MvPolynomial (Fin 2) ℂ` sending `X 0 ↦ X 0 + lam * X 1`, `X 1 ↦ X 1`. -/
noncomputable def shearMv (lam : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1, MvPolynomial.X 1]

lemma coeff_shearMv_truncMv (lam : ℂ) (f : PS2) (N i j : ℕ) (hij : i + j ≤ N) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam (truncMv N f)) =
      c2 (shearPS lam f) i j := by
  simp only [truncMv, map_sum, MvPolynomial.coeff_sum, map_mul, map_pow, shearMv,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ a b,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
        (MvPolynomial.C (c2 f a b) * (MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1) ^ a *
          MvPolynomial.X 1 ^ b) =
      if i ≤ a ∧ a + b = i + j then (Nat.choose a i : ℂ) * lam ^ (a - i) * c2 f a b else 0 := by
    intro a b
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hmon : ∀ k ∈ Finset.range (a + 1),
        MvPolynomial.C (c2 f a b) *
          (MvPolynomial.X (0 : Fin 2) ^ k * (MvPolynomial.C lam * MvPolynomial.X (1 : Fin 2)) ^ (a - k) *
            ((a.choose k : ℕ) : MvPolynomial (Fin 2) ℂ)) *
          MvPolynomial.X (1 : Fin 2) ^ b =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, a - k + b])
          ((a.choose k : ℂ) * lam ^ (a - k) * c2 f a b) := by
      intro k _
      have hcast : ((a.choose k : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (a.choose k : ℂ) := by simp
      rw [hcast, mul_pow, ← map_pow]
      have hrearr : MvPolynomial.C (c2 f a b) *
            (MvPolynomial.X (0 : Fin 2) ^ k * (MvPolynomial.C (lam ^ (a - k)) * MvPolynomial.X (1 : Fin 2) ^ (a - k)) *
              MvPolynomial.C (a.choose k : ℂ)) * MvPolynomial.X (1 : Fin 2) ^ b =
          MvPolynomial.C ((a.choose k : ℂ) * lam ^ (a - k) * c2 f a b) *
            MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ (a - k + b) := by
        rw [map_mul, map_mul, pow_add]; ring
      rw [hrearr, C_mul_X0_pow_mul_X1_pow]
    have hsum_eq : ∑ k ∈ Finset.range (a + 1),
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
          (MvPolynomial.C (c2 f a b) *
            (MvPolynomial.X (0 : Fin 2) ^ k * (MvPolynomial.C lam * MvPolynomial.X (1 : Fin 2)) ^ (a - k) *
              ((a.choose k : ℕ) : MvPolynomial (Fin 2) ℂ)) *
            MvPolynomial.X (1 : Fin 2) ^ b) =
        ∑ k ∈ Finset.range (a + 1),
          MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, a - k + b])
              ((a.choose k : ℂ) * lam ^ (a - k) * c2 f a b)) :=
      Finset.sum_congr rfl fun k hk => by rw [hmon k hk]
    rw [hsum_eq]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases h : i ≤ a ∧ a + b = i + j
    · rw [if_pos h, Finset.sum_eq_single i]
      · rw [if_pos]
        ext t; fin_cases t
        · simp
        · change a - i + b = j; omega
      · intro k _ hk
        rw [if_neg]
        intro heq; have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq; simp at this; exact hk this
      · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg]
      intro heq
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
      have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
      simp at h0 h1
      have hka := Finset.mem_range.mp hk
      exact h ⟨by omega, by omega⟩
  simp_rw [hterm]
  rw [c2_shearPS]
  have hinner : ∀ a ∈ Finset.range (N + 1),
      (∑ b ∈ Finset.range (N + 1),
        if i ≤ a ∧ a + b = i + j then (a.choose i : ℂ) * lam ^ (a - i) * c2 f a b else 0) =
      if i ≤ a ∧ a ≤ i + j then (a.choose i : ℂ) * lam ^ (a - i) * c2 f a (i + j - a) else 0 := by
    intro a _
    by_cases ha : i ≤ a ∧ a ≤ i + j
    · rw [if_pos ha, Finset.sum_eq_single (i + j - a)]
      · rw [if_pos ⟨ha.1, by omega⟩]
      · intro b _ hb; rw [if_neg]; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun a _ => a - i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    exact Finset.mem_range.mpr (by omega)
  · intro a₁ ha₁ a₂ ha₂ h
    rw [Finset.mem_filter] at ha₁ ha₂; omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨i + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    have h1 : i + (a - i) = a := by omega
    have h2 : i + j - a = j - (a - i) := by omega
    rw [h1, h2]

lemma coeff_mul_truncMv (N i j : ℕ) (hij : i + j ≤ N) (f g : PS2) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (truncMv N f * truncMv N g) =
      c2 (f * g) i j := by
  have h1 : truncMv N f * truncMv N g =
      ∑ a₁ ∈ Finset.range (N + 1), ∑ b₁ ∈ Finset.range (N + 1),
      ∑ a₂ ∈ Finset.range (N + 1), ∑ b₂ ∈ Finset.range (N + 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a₁ + a₂, b₁ + b₂])
          (c2 f a₁ b₁ * c2 g a₂ b₂) := by
    unfold truncMv
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [C_mul_X0_pow_mul_X1_pow, C_mul_X0_pow_mul_X1_pow, MvPolynomial.monomial_mul]
    refine congrArg (fun d => MvPolynomial.monomial d (c2 f a₁ b₁ * c2 g a₂ b₂)) ?_
    ext k; fin_cases k <;> simp
  rw [h1]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [c2_mul]
  have hstep : ∀ a₁ ∈ Finset.range (N + 1), ∀ b₁ ∈ Finset.range (N + 1),
      (∑ a₂ ∈ Finset.range (N + 1), ∑ b₂ ∈ Finset.range (N + 1),
        if Finsupp.equivFunOnFinite.symm ![a₁ + a₂, b₁ + b₂] =
           Finsupp.equivFunOnFinite.symm ![i, j] then c2 f a₁ b₁ * c2 g a₂ b₂ else 0) =
      if a₁ ≤ i ∧ b₁ ≤ j then c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) else 0 := by
    intro a₁ _ b₁ _
    by_cases h : a₁ ≤ i ∧ b₁ ≤ j
    · rw [if_pos h, Finset.sum_eq_single (i - a₁)]
      · rw [Finset.sum_eq_single (j - b₁)]
        · rw [if_pos]
          ext k; fin_cases k <;> simp <;> omega
        · intro b₂ _ hb₂; rw [if_neg]; intro heq
          have := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq; simp at this; omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        rw [if_neg]; intro heq
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq; simp at this; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      rw [if_neg]; intro heq
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
      have h1' := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
      simp at h0 h1'; exact h ⟨by omega, by omega⟩
  rw [Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun b₁ hb₁ => hstep a₁ ha₁ b₁ hb₁]
  rw [Finset.sum_comm]
  have houter : ∀ b₁ ∈ Finset.range (N + 1),
      (∑ a₁ ∈ Finset.range (N + 1),
        if a₁ ≤ i ∧ b₁ ≤ j then c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) else 0) =
      if b₁ ≤ j then ∑ a₁ ∈ Finset.range (i + 1), c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) else 0 := by
    intro b₁ _
    by_cases hb : b₁ ≤ j
    · rw [if_pos hb]
      have : ∑ a₁ ∈ Finset.range (N + 1),
          (if a₁ ≤ i ∧ b₁ ≤ j then c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) else 0) =
          ∑ a₁ ∈ (Finset.range (N + 1)).filter (· ≤ i), c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) := by
        simp [hb, Finset.sum_ite]
      rw [this]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · rw [if_neg hb]
      refine Finset.sum_eq_zero fun a₁ _ => by simp [hb]
  rw [Finset.sum_congr rfl houter]
  have : (∑ b₁ ∈ Finset.range (N + 1),
      if b₁ ≤ j then ∑ a₁ ∈ Finset.range (i + 1), c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) else 0) =
      ∑ b₁ ∈ (Finset.range (N + 1)).filter (· ≤ j),
        ∑ a₁ ∈ Finset.range (i + 1), c2 f a₁ b₁ * c2 g (i - a₁) (j - b₁) := by
    simp [Finset.sum_ite]
  rw [this]; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Notice that `shearMv lam (truncMv N (f * g))` and `shearMv lam (truncMv N f * truncMv N g)`
have the SAME coefficients at all `(i, j)` with `i + j ≤ N`! -/
lemma coeff_shearMv_eq_of_coeff_eq (lam : ℂ) (P Q : MvPolynomial (Fin 2) ℂ) (N : ℕ)
    (h : ∀ a b, a + b ≤ N →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) P =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Q)
    (i j : ℕ) (hij : i + j ≤ N) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam P) =
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam Q) := by
  suffices h0 : ∀ R : MvPolynomial (Fin 2) ℂ,
      (∀ a b, a + b ≤ N → MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) R = 0) →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam R) = 0 by
    have := h0 (P - Q) (fun a b hab => by rw [MvPolynomial.coeff_sub, h a b hab, sub_self])
    rw [map_sub, MvPolynomial.coeff_sub, sub_eq_zero] at this
    exact this
  intro R hR
  rw [MvPolynomial.as_sum R, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_gt : N < d 0 + d 1 := by
    by_contra hle
    have hmem : MvPolynomial.coeff d R ≠ 0 := Finsupp.mem_support_iff.mp hd
    have hdeq : d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by
      ext k; fin_cases k <;> simp
    rw [hdeq] at hmem
    exact hmem (hR (d 0) (d 1) (by omega))
  rw [MvPolynomial.monomial_eq, map_mul]
  have hprod : (Finsupp.prod d fun k e => MvPolynomial.X k ^ e : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [hprod, map_mul, map_pow, map_pow]
  simp only [shearMv, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_pow, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hka : k ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : (((d 0).choose k : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C ((d 0).choose k : ℂ) := by simp
  rw [hcast, mul_pow, ← map_pow]
  have hrearr : MvPolynomial.C (MvPolynomial.coeff d R) *
        (MvPolynomial.X (0 : Fin 2) ^ k * (MvPolynomial.C (lam ^ (d 0 - k)) * MvPolynomial.X (1 : Fin 2) ^ (d 0 - k)) *
          MvPolynomial.C ((d 0).choose k : ℂ) * MvPolynomial.X (1 : Fin 2) ^ (d 1)) =
      MvPolynomial.C (((d 0).choose k : ℂ) * lam ^ (d 0 - k) * MvPolynomial.coeff d R) *
        MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ (d 0 - k + d 1) := by
    rw [map_mul, map_mul, pow_add]; ring
  rw [hrearr, C_mul_X0_pow_mul_X1_pow, MvPolynomial.coeff_monomial, if_neg]
  intro heq
  have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
  have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
  simp at h0 h1
  omega

lemma shearPS_mul (lam : ℂ) (f g : PS2) : shearPS lam (f * g) = shearPS lam f * shearPS lam g := by
  apply c2_ext; intro i j
  let N := i + j
  rw [← coeff_shearMv_truncMv lam (f * g) N i j le_rfl]
  have h1 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam (truncMv N (f * g))) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) (shearMv lam (truncMv N f * truncMv N g)) := by
    refine coeff_shearMv_eq_of_coeff_eq lam _ _ N (fun a b hab => ?_) i j le_rfl
    rw [coeff_truncMv, if_pos ⟨by omega, by omega⟩, coeff_mul_truncMv N a b hab f g]
  rw [h1, map_mul]
  have h2 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
      (shearMv lam (truncMv N f) * shearMv lam (truncMv N g)) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
      (truncMv N (shearPS lam f) * truncMv N (shearPS lam g)) := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hsum : pq.1 + pq.2 = Finsupp.equivFunOnFinite.symm ![i, j] :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hp_sum : pq.1 0 + pq.1 1 ≤ N := by
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) hsum
      have h1' := congrArg (fun x : Fin 2 →₀ ℕ => x 1) hsum
      simp at h0 h1'; omega
    have hq_sum : pq.2 0 + pq.2 1 ≤ N := by
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) hsum
      have h1' := congrArg (fun x : Fin 2 →₀ ℕ => x 1) hsum
      simp at h0 h1'; omega
    have hp_eq : pq.1 = Finsupp.equivFunOnFinite.symm ![pq.1 0, pq.1 1] := by
      ext k; fin_cases k <;> simp
    have hq_eq : pq.2 = Finsupp.equivFunOnFinite.symm ![pq.2 0, pq.2 1] := by
      ext k; fin_cases k <;> simp
    rw [hp_eq, hq_eq, coeff_shearMv_truncMv lam f N _ _ hp_sum,
      coeff_shearMv_truncMv lam g N _ _ hq_sum,
      coeff_truncMv, coeff_truncMv,
      if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  rw [h2, coeff_mul_truncMv N i j le_rfl]

lemma shearPS_comp (lam₁ lam₂ : ℂ) (f : PS2) :
    shearPS lam₁ (shearPS lam₂ f) = shearPS (lam₁ + lam₂) f := by
  apply c2_ext; intro i j
  let N := i + j
  rw [← coeff_shearMv_truncMv lam₁ (shearPS lam₂ f) N i j le_rfl]
  have h1 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
      (shearMv lam₁ (truncMv N (shearPS lam₂ f))) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i, j])
      (shearMv lam₁ (shearMv lam₂ (truncMv N f))) := by
    refine coeff_shearMv_eq_of_coeff_eq lam₁ _ _ N (fun a b hab => ?_) i j le_rfl
    rw [coeff_truncMv, if_pos ⟨by omega, by omega⟩, coeff_shearMv_truncMv lam₂ f N a b hab]
  rw [h1]
  have hcomp : (shearMv lam₁).comp (shearMv lam₂) = shearMv (lam₁ + lam₂) := by
    apply MvPolynomial.algHom_ext
    intro k; fin_cases k
    · change shearMv lam₁ (shearMv lam₂ (MvPolynomial.X 0)) = shearMv (lam₁ + lam₂) (MvPolynomial.X 0)
      simp only [shearMv, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    · change shearMv lam₁ (shearMv lam₂ (MvPolynomial.X 1)) = shearMv (lam₁ + lam₂) (MvPolynomial.X 1)
      simp [shearMv]
  have h2 : shearMv lam₁ (shearMv lam₂ (truncMv N f)) = shearMv (lam₁ + lam₂) (truncMv N f) :=
    congrArg (fun φ => φ (truncMv N f)) hcomp
  rw [h2, coeff_shearMv_truncMv (lam₁ + lam₂) f N i j le_rfl]

/-- The shear ring automorphism on `Conv2`: `(x, y) ↦ (x + lam * y, y)`. -/
noncomputable def shear (lam : ℂ) : Conv2 ≃+* Conv2 where
  toFun f := ⟨shearPS lam f.1, hasRadius2_shearPS lam f.2⟩
  invFun f := ⟨shearPS (-lam) f.1, hasRadius2_shearPS (-lam) f.2⟩
  left_inv f := by apply Subtype.ext; change shearPS (-lam) (shearPS lam f.1) = f.1
                   rw [shearPS_comp, neg_add_cancel, shearPS_zero_arg]
  right_inv f := by apply Subtype.ext; change shearPS lam (shearPS (-lam) f.1) = f.1
                    rw [shearPS_comp, add_neg_cancel, shearPS_zero_arg]
  map_mul' f g := by apply Subtype.ext; exact shearPS_mul lam f.1 g.1
  map_add' f g := by apply Subtype.ext; exact shearPS_add lam f.1 g.1

/-- For any nonzero `f : Conv2`, there exists `lam : ℂ` such that `(shear lam f)(0, y) ≠ 0`,
i.e., `∃ d, (∀ j < d, c2 (shear lam f).1 0 j = 0) ∧ c2 (shear lam f).1 0 d ≠ 0`. -/
lemma exists_shear_regular {f : Conv2} (hf : f ≠ 0) :
    ∃ (lam : ℂ) (d : ℕ),
      (∀ j < d, c2 (shear lam f).1 0 j = 0) ∧ c2 (shear lam f).1 0 d ≠ 0 := by
  have hex : ∃ n : ℕ, ∃ i ≤ n, c2 f.1 i (n - i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf; apply Subtype.ext; apply c2_ext; intro i j
    have := hall (i + j) i (Nat.le_add_right i j)
    simpa [Nat.add_sub_cancel_left] using this
  classical
  let d := Nat.find hex
  obtain ⟨i₀, hi₀_le, hi₀_ne⟩ := Nat.find_spec hex
  have hmin : ∀ a b, a + b < d → c2 f.1 a b = 0 := by
    intro a b hab
    have hnot := Nat.find_min hex hab
    push Not at hnot
    have := hnot a (Nat.le_add_right a b)
    simpa [Nat.add_sub_cancel_left] using this
  let P : Polynomial ℂ := ∑ m ∈ Finset.range (d + 1), Polynomial.monomial m (c2 f.1 m (d - m))
  have hP_ne : P ≠ 0 := by
    intro hP0
    have := congrArg (fun p => p.coeff i₀) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i₀] at this
    · simp only [↓reduceIte] at this; exact hi₀_ne this
    · intro m _ hm; simp [hm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hP_eval : P.eval lam ≠ 0 := by
    intro hev
    exact hlam (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev))
  refine ⟨lam, d, fun j hj => ?_, ?_⟩
  · change c2 (shearPS lam f.1) 0 j = 0
    rw [c2_shearPS]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [zero_add, hmin m (j - m) (by omega), mul_zero]
  · change c2 (shearPS lam f.1) 0 d ≠ 0
    rw [c2_shearPS]
    have heq : (∑ m ∈ Finset.range (d + 1),
        (Nat.choose (0 + m) 0 : ℂ) * lam ^ m * c2 f.1 (0 + m) (d - m)) = P.eval lam := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    rw [heq]; exact hP_eval

/-- Same for TWO nonzero elements `A, B : Conv2`: one `lam : ℂ` makes BOTH regular in `y`! -/
lemma exists_shear_regular_two {A B : Conv2} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (lam : ℂ) (dA dB : ℕ),
      (∀ j < dA, c2 (shear lam A).1 0 j = 0) ∧ c2 (shear lam A).1 0 dA ≠ 0 ∧
      (∀ j < dB, c2 (shear lam B).1 0 j = 0) ∧ c2 (shear lam B).1 0 dB ≠ 0 := by
  have hexA : ∃ n : ℕ, ∃ i ≤ n, c2 A.1 i (n - i) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hA; apply Subtype.ext; apply c2_ext; intro i j
    simpa [Nat.add_sub_cancel_left] using hall (i + j) i (Nat.le_add_right i j)
  have hexB : ∃ n : ℕ, ∃ i ≤ n, c2 B.1 i (n - i) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hB; apply Subtype.ext; apply c2_ext; intro i j
    simpa [Nat.add_sub_cancel_left] using hall (i + j) i (Nat.le_add_right i j)
  classical
  let dA := Nat.find hexA
  let dB := Nat.find hexB
  obtain ⟨iA, hiA_le, hiA_ne⟩ := Nat.find_spec hexA
  obtain ⟨iB, hiB_le, hiB_ne⟩ := Nat.find_spec hexB
  have hminA : ∀ a b, a + b < dA → c2 A.1 a b = 0 := fun a b hab => by
    have hnot := Nat.find_min hexA hab; push Not at hnot
    simpa [Nat.add_sub_cancel_left] using hnot a (Nat.le_add_right a b)
  have hminB : ∀ a b, a + b < dB → c2 B.1 a b = 0 := fun a b hab => by
    have hnot := Nat.find_min hexB hab; push Not at hnot
    simpa [Nat.add_sub_cancel_left] using hnot a (Nat.le_add_right a b)
  let PA : Polynomial ℂ := ∑ m ∈ Finset.range (dA + 1), Polynomial.monomial m (c2 A.1 m (dA - m))
  let PB : Polynomial ℂ := ∑ m ∈ Finset.range (dB + 1), Polynomial.monomial m (c2 B.1 m (dB - m))
  have hPA_ne : PA ≠ 0 := by
    intro h0; have := congrArg (fun p => p.coeff iA) h0
    simp only [PA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single iA] at this
    · simp only [↓reduceIte] at this; exact hiA_ne this
    · intro m _ hm; simp [hm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hPB_ne : PB ≠ 0 := by
    intro h0; have := congrArg (fun p => p.coeff iB) h0
    simp only [PB, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single iB] at this
    · simp only [↓reduceIte] at this; exact hiB_ne this
    · intro m _ hm; simp [hm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset (PA * PB).roots.toFinset
  have hAB_eval : (PA * PB).eval lam ≠ 0 := by
    intro hev
    exact hlam (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hPA_ne hPB_ne)).mpr hev))
  rw [Polynomial.eval_mul] at hAB_eval
  have hPA_ev : PA.eval lam ≠ 0 := left_ne_zero_of_mul hAB_eval
  have hPB_ev : PB.eval lam ≠ 0 := right_ne_zero_of_mul hAB_eval
  refine ⟨lam, dA, dB, fun j hj => ?_, ?_, fun j hj => ?_, ?_⟩
  · change c2 (shearPS lam A.1) 0 j = 0; rw [c2_shearPS]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := Finset.mem_range.mp hm; rw [zero_add, hminA m (j - m) (by omega), mul_zero]
  · change c2 (shearPS lam A.1) 0 dA ≠ 0; rw [c2_shearPS]
    have heq : (∑ m ∈ Finset.range (dA + 1),
        (Nat.choose (0 + m) 0 : ℂ) * lam ^ m * c2 A.1 (0 + m) (dA - m)) = PA.eval lam := by
      simp only [PA, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    rw [heq]; exact hPA_ev
  · change c2 (shearPS lam B.1) 0 j = 0; rw [c2_shearPS]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := Finset.mem_range.mp hm; rw [zero_add, hminB m (j - m) (by omega), mul_zero]
  · change c2 (shearPS lam B.1) 0 dB ≠ 0; rw [c2_shearPS]
    have heq : (∑ m ∈ Finset.range (dB + 1),
        (Nat.choose (0 + m) 0 : ℂ) * lam ^ m * c2 B.1 (0 + m) (dB - m)) = PB.eval lam := by
      simp only [PB, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    rw [heq]; exact hPB_ev

/-- **`Conv2` = ℂ{x, y} is a Unique Factorization Domain!** -/
instance : UniqueFactorizationMonoid Conv2 := by
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro f hf
  obtain ⟨lam, d, hvan, hlead⟩ := exists_shear_regular hf
  obtain ⟨u, W, hu, hW_deg, hW_lead, hW_van, hshear⟩ := weierstrass_preparation hvan hlead
  obtain ⟨P, hP_deg_le, hPW⟩ := exists_poly_of_deg_le W d hW_deg
  have hP_weier : IsWeierstrass P d := by
    have hPd_coeff : P.coeff d = 1 := by
      apply Subtype.ext; ext i
      have := congrArg (fun x : Conv2 => c2 x.1 i d) hPW
      rw [c2_polyToConv2, hW_lead i] at this
      simpa [PowerSeries.coeff_one] using this
    have hP_natDeg : P.natDegree = d := by
      refine le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hPd_coeff]; exact one_ne_zero
    refine ⟨?_, hP_natDeg, fun j hj => ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_natDeg, hPd_coeff]
    · have := congrArg (fun x : Conv2 => c2 x.1 0 j) hPW
      rw [c2_polyToConv2, hW_van j hj] at this
      exact this
  have hP_ne : P ≠ 0 := hP_weier.1.ne_zero
  -- Factor P into primes in the UFD `Polynomial Conv1`
  obtain ⟨S, hS_prime, hS_assoc⟩ :=
    (UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance) P hP_ne
  -- Convert each prime factor `p ∈ S` into a Weierstrass prime `p'`, which stays prime in `Conv2`,
  -- then pull back by `(shear lam).symm`!
  have hS_weier : ∀ p ∈ S, ∃ p' : Polynomial Conv1,
      Associated p p' ∧ IsWeierstrass p' p'.natDegree ∧ Prime p' := by
    intro p hp
    have hdvd : p ∣ P := by
      obtain ⟨v, hv⟩ := hS_assoc
      have := Multiset.dvd_prod hp
      rw [← hv]; exact dvd_mul_of_dvd_left this _
    obtain ⟨c, p', hc_unit, hp_eq, hp'_w⟩ := isWeierstrass_of_dvd hP_weier hdvd
    have hassoc : Associated p p' := by
      obtain ⟨cu, rfl⟩ := hc_unit
      have hcu : IsUnit (Polynomial.C (cu⁻¹ : Conv1ˣ).1 : Polynomial Conv1) :=
        (Units.isUnit cu⁻¹).map Polynomial.C.toMonoidHom
      refine ⟨hcu.unit, ?_⟩
      simp only [IsUnit.unit_spec, hp_eq]
      calc Polynomial.C cu.1 * p' * Polynomial.C (cu⁻¹ : Conv1ˣ).1
          = Polynomial.C (cu.1 * (cu⁻¹ : Conv1ˣ).1) * p' := by rw [map_mul]; ring
        _ = p' := by rw [Units.mul_inv, map_one, one_mul]
    exact ⟨p', hassoc, hp'_w, (hassoc.prime_iff).mp (hS_prime p hp)⟩
  -- Build the list of primes in Conv2 by induction on Multiset S
  have hprod_conv2 : ∃ T : Multiset Conv2, (∀ q ∈ T, Prime q) ∧ Associated T.prod (polyToConv2 P) := by
    suffices ∀ (M : Multiset (Polynomial Conv1)),
        (∀ p ∈ M, ∃ p' : Polynomial Conv1, Associated p p' ∧ IsWeierstrass p' p'.natDegree ∧ Prime p') →
        ∃ T : Multiset Conv2, (∀ q ∈ T, Prime q) ∧ Associated T.prod (polyToConv2 M.prod) by
      obtain ⟨T, hT_prime, hT_assoc⟩ := this S hS_weier
      refine ⟨T, hT_prime, hT_assoc.trans ?_⟩
      exact hS_assoc.map polyToConv2.toMonoidHom
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      intro _; exact ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), by simp⟩
    | cons a s ih =>
      intro hM
      obtain ⟨a', ha_assoc, ha'_w, ha'_prime⟩ := hM a (Multiset.mem_cons_self a s)
      obtain ⟨T, hT_prime, hT_assoc⟩ := ih fun p hp => hM p (Multiset.mem_cons_of_mem hp)
      refine ⟨polyToConv2 a' ::ₘ T, ?_, ?_⟩
      · intro q hq
        rcases Multiset.mem_cons.mp hq with rfl | hqT
        · exact prime_polyToConv2_of_isWeierstrass ha'_w ha'_prime
        · exact hT_prime q hqT
      · rw [Multiset.prod_cons, Multiset.prod_cons, map_mul]
        exact (ha_assoc.symm.map polyToConv2.toMonoidHom).mul_mul hT_assoc
  obtain ⟨T, hT_prime, hT_assoc⟩ := hprod_conv2
  let σinv := (shear lam).symm
  refine ⟨T.map σinv, fun q hq => ?_, ?_⟩
  · rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    exact (MulEquiv.prime_iff σinv.toMulEquiv).mpr (hT_prime q₀ hq₀)
  · have hmap : (T.map σinv).prod = σinv T.prod := (map_multiset_prod σinv.toMonoidHom T).symm
    rw [hmap]
    have h1 : Associated (T.prod) (shear lam f) := by
      rw [hshear, ← hPW]
      obtain ⟨uu, rfl⟩ := hu
      exact hT_assoc.trans ⟨uu, by rw [mul_comm]⟩
    have h2 := h1.map σinv.toMonoidHom
    simpa [σinv] using h2

/-! ## Section 5: Formal Derivatives, Key Lemma A, and Finite Codimension -/

/-- Constant embedding `ℂ →+* Conv1`. -/
noncomputable def C1Hom : ℂ →+* Conv1 where
  toFun c := ⟨PowerSeries.C c, hasRadius1_C c⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

lemma coeff_C1Hom (c : ℂ) (n : ℕ) : PowerSeries.coeff n (C1Hom c).1 = if n = 0 then c else 0 := by
  simp [C1Hom, PowerSeries.coeff_C]

/-- Formal derivative on `Conv1`. -/
noncomputable def d1 (f : Conv1) : Conv1 :=
  ⟨PowerSeries.mk fun n => ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f.1, by
    obtain ⟨C, r, hC, hr, hb⟩ := f.2
    refine ⟨C / r, r / 2, by positivity, by positivity, fun n => ?_⟩
    simp only [PowerSeries.coeff_mk, norm_mul, Complex.norm_natCast]
    have hpow : (r / 2) ^ n = r ^ (n + 1) / r * (1 / 2 : ℝ) ^ n := by
      rw [div_eq_mul_one_div, mul_pow, pow_succ, mul_div_cancel_right₀ _ hr.ne']
    rw [hpow]
    calc ((n + 1 : ℕ) : ℝ) * ‖PowerSeries.coeff (n + 1) f.1‖ * (r ^ (n + 1) / r * (1 / 2 : ℝ) ^ n)
        = (‖PowerSeries.coeff (n + 1) f.1‖ * r ^ (n + 1)) / r *
          (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by ring
      _ ≤ (C / r) * 1 := by
          gcongr
          · exact hb (n + 1)
          · exact nat_succ_mul_half_pow_le_one n
      _ = C / r := mul_one _⟩

@[simp] lemma coeff_d1 (f : Conv1) (n : ℕ) :
    PowerSeries.coeff n (d1 f).1 = ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f.1 := by
  simp [d1]

lemma d1_zero : d1 0 = 0 := by apply Subtype.ext; ext n; simp
lemma d1_one : d1 1 = 0 := by apply Subtype.ext; ext n; simp [PowerSeries.coeff_one]
lemma d1_C1 (c : ℂ) : d1 (C1Hom c) = 0 := by apply Subtype.ext; ext n; simp [coeff_C1Hom]
lemma d1_X1 : d1 X1 = 1 := by
  apply Subtype.ext; ext n
  by_cases hn : n = 0 <;> simp [hn, X1, PowerSeries.coeff_X, PowerSeries.coeff_one]
lemma d1_add (f g : Conv1) : d1 (f + g) = d1 f + d1 g := by
  apply Subtype.ext; ext n; simp [mul_add]
lemma d1_neg (f : Conv1) : d1 (-f) = -d1 f := by
  apply Subtype.ext; ext n; simp
lemma d1_sub (f g : Conv1) : d1 (f - g) = d1 f - d1 g := by
  rw [sub_eq_add_neg, d1_add, d1_neg, ← sub_eq_add_neg]

lemma d1_mul (f g : Conv1) : d1 (f * g) = d1 f * g + f * d1 g := by
  apply Subtype.ext; ext n
  simp only [coeff_d1, Subring.coe_add, Subring.coe_mul, map_add]
  simp only [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f.1 * PowerSeries.coeff b g.1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (d1 f).1 * PowerSeries.coeff b g.1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f.1 * PowerSeries.coeff b (d1 g).1)]
  simp only [coeff_d1]
  -- Split LHS into k * a_k * b_{n+1-k} + (n+1-k) * a_k * b_{n+1-k}
  have hlhs : ((n + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range (n + 2),
      PowerSeries.coeff k f.1 * PowerSeries.coeff (n + 1 - k) g.1 =
      (∑ k ∈ Finset.range (n + 2), (k : ℂ) * PowerSeries.coeff k f.1 * PowerSeries.coeff (n + 1 - k) g.1) +
      (∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℂ) * PowerSeries.coeff k f.1 * PowerSeries.coeff (n + 1 - k) g.1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : (k : ℂ) + ((n + 1 - k : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hk'
    calc ((n + 1 : ℕ) : ℂ) * (PowerSeries.coeff k f.1 * PowerSeries.coeff (n + 1 - k) g.1)
        = ((k : ℂ) + ((n + 1 - k : ℕ) : ℂ)) * (PowerSeries.coeff k f.1 * PowerSeries.coeff (n + 1 - k) g.1) := by
          rw [hadd]
      _ = _ := by ring
  rw [hlhs]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : n + 1 - (k + 1) = n - k := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : n + 1 - k = n - k + 1 := by omega
    rw [this]; ring

lemma d1_pow (f : Conv1) (k : ℕ) : d1 (f ^ k) = C1Hom (k : ℂ) * f ^ (k - 1) * d1 f := by
  induction k with
  | zero => simp [d1_one]
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [pow_succ, d1_mul, ih]
      have hcast : C1Hom ((m' + 1 + 1 : ℕ) : ℂ) = C1Hom ((m' + 1 : ℕ) : ℂ) + 1 := by
        push_cast; rw [map_add, map_one]
      rw [hcast]
      have hpow : f ^ (m' + 1) = f ^ m' * f := pow_succ f m'
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      ring

/-- If `f, g : Conv1`, `g ≠ 0`, and `d1 f * g = f * d1 g`, then `f = C1 c * g` for some `c : ℂ`. -/
lemma conv1_const_of_quot_deriv_eq_zero {f g : Conv1} (hg : g ≠ 0) (hd : d1 f * g = f * d1 g) :
    ∃ c : ℂ, f = C1Hom c * g := by
  obtain ⟨k, u, hu, rfl⟩ := conv1_eq_X1_pow_mul_unit hg
  obtain ⟨uu, rfl⟩ := hu
  set h : Conv1 := f * (uu⁻¹ : Conv1ˣ).1
  have hf_eq : f = h * uu.1 := by simp [h, mul_assoc]
  -- Substitute f = h * uu into hd and simplify to X1 * d1 h = C1Hom k * h!
  have h1 : d1 (h * uu.1) * (X1 ^ k * uu.1) = (h * uu.1) * d1 (X1 ^ k * uu.1) := by
    rw [← hf_eq]; exact hd
  rw [d1_mul h uu.1, d1_mul (X1 ^ k) uu.1] at h1
  have h2 : d1 h * X1 ^ k * (uu.1 * uu.1) = h * d1 (X1 ^ k) * (uu.1 * uu.1) := by
    linear_combination h1
  have hu2 : uu.1 * uu.1 ≠ 0 := mul_ne_zero (Units.ne_zero uu) (Units.ne_zero uu)
  have h3 : d1 h * X1 ^ k = h * d1 (X1 ^ k) := mul_right_cancel₀ hu2 h2
  have hXd : X1 * d1 h = C1Hom (k : ℂ) * h := by
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, d1_one, mul_zero, Nat.cast_zero, map_zero, zero_mul] at h3 ⊢
      rw [h3, mul_zero]
    | succ m =>
      rw [d1_pow, d1_X1, mul_one, Nat.add_sub_cancel] at h3
      have h4 : (X1 * d1 h) * X1 ^ m = (C1Hom ((m + 1 : ℕ) : ℂ) * h) * X1 ^ m := by
        calc (X1 * d1 h) * X1 ^ m = d1 h * (X1 ^ m * X1) := by ring
          _ = d1 h * X1 ^ (m + 1) := by rw [pow_succ]
          _ = h * (C1Hom ((m + 1 : ℕ) : ℂ) * X1 ^ m) := h3
          _ = (C1Hom ((m + 1 : ℕ) : ℂ) * h) * X1 ^ m := by ring
      exact mul_right_cancel₀ (pow_ne_zero m X1_prime.ne_zero) h4
  -- Compare coefficients of X1 * d1 h = C1Hom k * h!
  have hcoeff : ∀ n : ℕ, n ≠ k → PowerSeries.coeff n h.1 = 0 := by
    intro n hnk
    have hc := congrArg (fun x : Conv1 => PowerSeries.coeff n x.1) hXd
    have hrhs : PowerSeries.coeff n (C1Hom (k : ℂ) * h).1 = (k : ℂ) * PowerSeries.coeff n h.1 := by
      change PowerSeries.coeff n (PowerSeries.C (k : ℂ) * h.1) = _
      rw [PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      have hlhs : PowerSeries.coeff 0 (X1 * d1 h).1 = 0 := by
        change PowerSeries.coeff 0 (PowerSeries.X * (d1 h).1) = 0
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      rw [hlhs, hrhs] at hc
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ne.symm hnk)
      exact (mul_eq_zero.mp hc.symm).resolve_left hk0
    | succ m =>
      have hlhs : PowerSeries.coeff (m + 1) (X1 * d1 h).1 = ((m + 1 : ℕ) : ℂ) * PowerSeries.coeff (m + 1) h.1 := by
        change PowerSeries.coeff (m + 1) (PowerSeries.X * (d1 h).1) = _
        rw [PowerSeries.coeff_succ_X_mul, coeff_d1]
      rw [hlhs, hrhs] at hc
      have hdiff : (((m + 1 : ℕ) : ℂ) - (k : ℂ)) * PowerSeries.coeff (m + 1) h.1 = 0 := by
        linear_combination hc
      have hne : (((m + 1 : ℕ) : ℂ) - (k : ℂ)) ≠ 0 := by
        intro heq
        have : ((m + 1 : ℕ) : ℂ) = (k : ℂ) := sub_eq_zero.mp heq
        exact hnk (Nat.cast_injective this)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
  let c := PowerSeries.coeff k h.1
  have hh_eq : h = C1Hom c * X1 ^ k := by
    apply Subtype.ext; ext n
    change PowerSeries.coeff n h.1 = PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hnk : n = k
    · subst hnk; simp [c]
    · rw [if_neg hnk, mul_zero, hcoeff n hnk]
  refine ⟨c, ?_⟩
  rw [hf_eq, hh_eq]; ring

/-- Formal partial derivatives on `PS2` and `Conv2`. -/
noncomputable def pxPS (f : PS2) : PS2 :=
  mk2 fun i j => ((i + 1 : ℕ) : ℂ) * c2 f (i + 1) j

noncomputable def pyPS (f : PS2) : PS2 :=
  mk2 fun i j => ((j + 1 : ℕ) : ℂ) * c2 f i (j + 1)

@[simp] lemma c2_pxPS (f : PS2) (i j : ℕ) :
    c2 (pxPS f) i j = ((i + 1 : ℕ) : ℂ) * c2 f (i + 1) j := by simp [pxPS]

@[simp] lemma c2_pyPS (f : PS2) (i j : ℕ) :
    c2 (pyPS f) i j = ((j + 1 : ℕ) : ℂ) * c2 f i (j + 1) := by simp [pyPS]

lemma hasRadius2_pxPS {f : PS2} (hf : HasRadius2 f) : HasRadius2 (pxPS f) := by
  obtain ⟨C, r, hC, hr, hb⟩ := hf
  refine ⟨C / r, r / 2, by positivity, by positivity, fun i j => ?_⟩
  rw [c2_pxPS, norm_mul, Complex.norm_natCast]
  have hpow : (r / 2) ^ (i + j) = r ^ (i + 1 + j) / r * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    have hexp : i + 1 + j = (i + j) + 1 := by omega
    rw [hexp, pow_succ, mul_div_cancel_right₀ _ hr.ne', div_eq_mul_one_div, mul_pow, pow_add (1 / 2 : ℝ)]
  rw [hpow]
  have hj : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ((i + 1 : ℕ) : ℝ) * ‖c2 f (i + 1) j‖ * (r ^ (i + 1 + j) / r * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j))
      = (‖c2 f (i + 1) j‖ * r ^ (i + 1 + j)) / r * (((i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i) * (1 / 2 : ℝ) ^ j := by ring
    _ ≤ (C / r) * 1 * 1 := by
        gcongr
        · exact hb (i + 1) j
        · exact nat_succ_mul_half_pow_le_one i
    _ = C / r := by ring

lemma hasRadius2_pyPS {f : PS2} (hf : HasRadius2 f) : HasRadius2 (pyPS f) := by
  obtain ⟨C, r, hC, hr, hb⟩ := hf
  refine ⟨C / r, r / 2, by positivity, by positivity, fun i j => ?_⟩
  rw [c2_pyPS, norm_mul, Complex.norm_natCast]
  have hpow : (r / 2) ^ (i + j) = r ^ (i + (j + 1)) / r * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    have hexp : i + (j + 1) = (i + j) + 1 := by omega
    rw [hexp, pow_succ, mul_div_cancel_right₀ _ hr.ne', div_eq_mul_one_div, mul_pow, pow_add (1 / 2 : ℝ)]
  rw [hpow]
  have hi : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ((j + 1 : ℕ) : ℝ) * ‖c2 f i (j + 1)‖ * (r ^ (i + (j + 1)) / r * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j))
      = (‖c2 f i (j + 1)‖ * r ^ (i + (j + 1))) / r * (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ i := by ring
    _ ≤ (C / r) * 1 * 1 := by
        gcongr
        · exact hb i (j + 1)
        · exact nat_succ_mul_half_pow_le_one j
    _ = C / r := by ring

noncomputable def px (f : Conv2) : Conv2 := ⟨pxPS f.1, hasRadius2_pxPS f.2⟩
noncomputable def py (f : Conv2) : Conv2 := ⟨pyPS f.1, hasRadius2_pyPS f.2⟩

lemma px_add (f g : Conv2) : px (f + g) = px f + px g := by
  apply Subtype.ext; apply c2_ext; intro i j; simp [px, mul_add]
lemma py_add (f g : Conv2) : py (f + g) = py f + py g := by
  apply Subtype.ext; apply c2_ext; intro i j; simp [py, mul_add]
lemma px_neg (f : Conv2) : px (-f) = -px f := by
  apply Subtype.ext; apply c2_ext; intro i j; simp [px]
lemma py_neg (f : Conv2) : py (-f) = -py f := by
  apply Subtype.ext; apply c2_ext; intro i j; simp [py]
lemma px_sub (f g : Conv2) : px (f - g) = px f - px g := by
  rw [sub_eq_add_neg, px_add, px_neg, ← sub_eq_add_neg]
lemma py_sub (f g : Conv2) : py (f - g) = py f - py g := by
  rw [sub_eq_add_neg, py_add, py_neg, ← sub_eq_add_neg]
lemma px_zero : px 0 = 0 := by apply Subtype.ext; apply c2_ext; intro i j; simp [px]
lemma py_zero : py 0 = 0 := by apply Subtype.ext; apply c2_ext; intro i j; simp [py]
lemma px_one : px 1 = 0 := by apply Subtype.ext; apply c2_ext; intro i j; simp [px]
lemma py_one : py 1 = 0 := by apply Subtype.ext; apply c2_ext; intro i j; simp [py]

lemma px_mul (f g : Conv2) : px (f * g) = px f * g + f * px g := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pxPS (f.1 * g.1)) i j = c2 (pxPS f.1 * g.1 + f.1 * pxPS g.1) i j
  rw [c2_pxPS, c2_add, c2_mul, c2_mul, c2_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [c2_pxPS]
  have hlhs : ((i + 1 : ℕ) : ℂ) * ∑ a ∈ Finset.range (i + 2), c2 f.1 a b * c2 g.1 (i + 1 - a) (j - b) =
      (∑ a ∈ Finset.range (i + 2), (a : ℂ) * c2 f.1 a b * c2 g.1 (i + 1 - a) (j - b)) +
      (∑ a ∈ Finset.range (i + 2), ((i + 1 - a : ℕ) : ℂ) * c2 f.1 a b * c2 g.1 (i + 1 - a) (j - b)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hadd : (a : ℂ) + ((i + 1 - a : ℕ) : ℂ) = ((i + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le ha'
    calc ((i + 1 : ℕ) : ℂ) * (c2 f.1 a b * c2 g.1 (i + 1 - a) (j - b))
        = ((a : ℂ) + ((i + 1 - a : ℕ) : ℂ)) * (c2 f.1 a b * c2 g.1 (i + 1 - a) (j - b)) := by rw [hadd]
      _ = _ := by ring
  rw [hlhs]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : i + 1 - (a + 1) = i - a := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have : i + 1 - a = i - a + 1 := by omega
    rw [this]; ring

lemma py_mul (f g : Conv2) : py (f * g) = py f * g + f * py g := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pyPS (f.1 * g.1)) i j = c2 (pyPS f.1 * g.1 + f.1 * pyPS g.1) i j
  rw [c2_pyPS, c2_add, c2_mul, c2_mul, c2_mul]
  have hlhs : ((j + 1 : ℕ) : ℂ) * ∑ b ∈ Finset.range (j + 2),
        ∑ a ∈ Finset.range (i + 1), c2 f.1 a b * c2 g.1 (i - a) (j + 1 - b) =
      (∑ b ∈ Finset.range (j + 2),
        ∑ a ∈ Finset.range (i + 1), (b : ℂ) * c2 f.1 a b * c2 g.1 (i - a) (j + 1 - b)) +
      (∑ b ∈ Finset.range (j + 2),
        ∑ a ∈ Finset.range (i + 1), ((j + 1 - b : ℕ) : ℂ) * c2 f.1 a b * c2 g.1 (i - a) (j + 1 - b)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hadd : (b : ℂ) + ((j + 1 - b : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hb'
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ((j + 1 : ℕ) : ℂ) * (c2 f.1 a b * c2 g.1 (i - a) (j + 1 - b))
        = ((b : ℂ) + ((j + 1 - b : ℕ) : ℂ)) * (c2 f.1 a b * c2 g.1 (i - a) (j + 1 - b)) := by rw [hadd]
      _ = _ := by ring
  rw [hlhs]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have : j + 1 - (b + 1) = j - b := by omega
    simp [c2_pyPS, this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a _ => ?_
    have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have : j + 1 - b = j - b + 1 := by omega
    simp only [c2_pyPS, this]; ring

private lemma succ_mul_choose_aux (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  by_cases hkn : k ≤ n
  · apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    calc (n + 1) * n.choose k * (k.factorial * (n - k).factorial)
        = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
      _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by
          rw [Nat.factorial_succ]
      _ = (k + 1) * (n + 1).choose (k + 1) * (k.factorial * (n - k).factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]

lemma px_shear (lam : ℂ) (f : Conv2) : px (shear lam f) = shear lam (px f) := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pxPS (shearPS lam f.1)) i j = c2 (shearPS lam (pxPS f.1)) i j
  rw [c2_pxPS, c2_shearPS, c2_shearPS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [c2_pxPS]
  have hch : (i + 1) * Nat.choose (i + 1 + m) (i + 1) = (i + m + 1) * Nat.choose (i + m) i := by
    have h1 := succ_mul_choose_aux (i + m) i
    have heq : i + m + 1 = i + 1 + m := by omega
    rw [heq] at h1
    linarith
  have hchC : ((i + 1 : ℕ) : ℂ) * (Nat.choose (i + 1 + m) (i + 1) : ℂ) =
      ((i + m + 1 : ℕ) : ℂ) * (Nat.choose (i + m) i : ℂ) := by exact_mod_cast hch
  have heq : i + 1 + m = i + m + 1 := by omega
  rw [heq] at hchC ⊢
  calc ((i + 1 : ℕ) : ℂ) * ((Nat.choose (i + m + 1) (i + 1) : ℂ) * lam ^ m * c2 f.1 (i + m + 1) (j - m))
      = (((i + 1 : ℕ) : ℂ) * (Nat.choose (i + m + 1) (i + 1) : ℂ)) * lam ^ m * c2 f.1 (i + m + 1) (j - m) := by ring
    _ = (((i + m + 1 : ℕ) : ℂ) * (Nat.choose (i + m) i : ℂ)) * lam ^ m * c2 f.1 (i + m + 1) (j - m) := by rw [hchC]
    _ = _ := by ring

lemma py_shear (lam : ℂ) (f : Conv2) :
    py (shear lam f) = shear lam (py f) + ⟨C2 lam, hasRadius2_C2 lam⟩ * shear lam (px f) := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pyPS (shearPS lam f.1)) i j =
    c2 (shearPS lam (pyPS f.1) + C2 lam * shearPS lam (pxPS f.1)) i j
  rw [c2_pyPS, c2_add, c2_shearPS, c2_shearPS]
  have hCmul : c2 (C2 lam * shearPS lam (pxPS f.1)) i j = lam * c2 (shearPS lam (pxPS f.1)) i j := by
    rw [c2_mul, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [c2_C2]
      · intro a _ ha; simp [c2_C2, ha]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
    · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [c2_C2, hb]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  rw [hCmul, c2_shearPS, Finset.mul_sum, Finset.mul_sum]
  -- Split LHS: (j + 1) = (j + 1 - m) + m
  have hsplit : ∑ m ∈ Finset.range (j + 1 + 1),
        ((j + 1 : ℕ) : ℂ) * ((Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f.1 (i + m) (j + 1 - m)) =
      (∑ m ∈ Finset.range (j + 1 + 1),
        ((j + 1 - m : ℕ) : ℂ) * (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f.1 (i + m) (j + 1 - m)) +
      (∑ m ∈ Finset.range (j + 1 + 1),
        (m : ℂ) * (Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f.1 (i + m) (j + 1 - m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hadd : ((j + 1 - m : ℕ) : ℂ) + (m : ℂ) = ((j + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hm'
    calc ((j + 1 : ℕ) : ℂ) * ((Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f.1 (i + m) (j + 1 - m))
        = (((j + 1 - m : ℕ) : ℂ) + (m : ℂ)) *
          ((Nat.choose (i + m) i : ℂ) * lam ^ m * c2 f.1 (i + m) (j + 1 - m)) := by rw [hadd]
      _ = _ := by ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have : j + 1 - m = j - m + 1 := by omega
    rw [this, c2_pyPS]; ring
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : j + 1 - (m + 1) = j - m := by omega
    rw [hsub, c2_pxPS]
    have hch : (m + 1) * Nat.choose (i + (m + 1)) i = (i + m + 1) * Nat.choose (i + m) i := by
      have hsym1 : Nat.choose (i + (m + 1)) i = Nat.choose (i + m + 1) (m + 1) := by
        rw [Nat.choose_symm_add, add_assoc]
      have hsym2 : Nat.choose (i + m) i = Nat.choose (i + m) m := by
        rw [← Nat.choose_symm_add, add_comm]
      rw [hsym1, hsym2]
      exact (succ_mul_choose_aux (i + m) m).symm
    have hchC : ((m + 1 : ℕ) : ℂ) * (Nat.choose (i + (m + 1)) i : ℂ) =
        ((i + m + 1 : ℕ) : ℂ) * (Nat.choose (i + m) i : ℂ) := by exact_mod_cast hch
    have heq : i + (m + 1) = i + m + 1 := by omega
    rw [heq] at hchC ⊢
    rw [pow_succ']
    calc ((m + 1 : ℕ) : ℂ) * (Nat.choose (i + m + 1) i : ℂ) * (lam * lam ^ m) * c2 f.1 (i + m + 1) (j - m)
        = (((m + 1 : ℕ) : ℂ) * (Nat.choose (i + m + 1) i : ℂ)) * (lam * lam ^ m) * c2 f.1 (i + m + 1) (j - m) := by ring
      _ = (((i + m + 1 : ℕ) : ℂ) * (Nat.choose (i + m) i : ℂ)) * (lam * lam ^ m) * c2 f.1 (i + m + 1) (j - m) := by rw [hchC]
      _ = _ := by ring

/-- Termwise `x`-derivative of a polynomial in `Conv1[y]`. -/
noncomputable def polyDx (P : Polynomial Conv1) : Polynomial Conv1 :=
  ∑ j ∈ P.support, Polynomial.monomial j (d1 (P.coeff j))

lemma coeff_polyDx (P : Polynomial Conv1) (j : ℕ) : (polyDx P).coeff j = d1 (P.coeff j) := by
  simp only [polyDx, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd hj hnot
  · have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [h0, d1_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : k ≠ j := fun h => hj (h ▸ hk)
    simp [this]

lemma px_polyToConv2 (P : Polynomial Conv1) : px (polyToConv2 P) = polyToConv2 (polyDx P) := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pxPS (polyToConv2 P).1) i j = c2 (polyToConv2 (polyDx P)).1 i j
  rw [c2_pxPS, c2_polyToConv2, c2_polyToConv2, coeff_polyDx, coeff_d1]

lemma py_polyToConv2 (P : Polynomial Conv1) :
    py (polyToConv2 P) = polyToConv2 (Polynomial.derivative P) := by
  apply Subtype.ext; apply c2_ext; intro i j
  change c2 (pyPS (polyToConv2 P).1) i j = c2 (polyToConv2 (Polynomial.derivative P)).1 i j
  rw [c2_pyPS, c2_polyToConv2, c2_polyToConv2, Polynomial.coeff_derivative]
  have hcast : ((j : Conv1) + 1).1 = PowerSeries.C ((j + 1 : ℕ) : ℂ) := by
    rw [Subring.coe_add, OneMemClass.coe_one, SubringClass.coe_natCast,
      ← Nat.cast_add_one, ← map_natCast (PowerSeries.C (R := ℂ))]
  rw [Subring.coe_mul, hcast, mul_comm (P.coeff (j + 1)).1, PowerSeries.coeff_C_mul]

/-! ### Key Lemma A: if prime `h` divides `px H` and `py H` and `H(0,0) = 0`, then `h ∣ H` -/

abbrev K1 := FractionRing Conv1

/-- Formal derivative on `K1 = FractionRing Conv1`. -/
noncomputable def dK1 (x : K1) : K1 :=
  Localization.liftOn x (fun a b =>
    Localization.mk (d1 a * b.1 - a * d1 b.1) (b * b)) (by
    intro a₁ a₂ b₁ b₂ h
    rw [Localization.r_iff_exists] at h
    obtain ⟨c, hc⟩ := h
    have hmul : a₁ * b₂.1 = a₂ * b₁.1 := by
      have hc0 : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
      have : c.1 * (a₁ * b₂.1) = c.1 * (a₂ * b₁.1) := by
        linear_combination hc
      exact mul_left_cancel₀ hc0 this
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    have hd := congrArg d1 hmul
    rw [d1_mul, d1_mul] at hd
    -- Goal: (d1 a₁ * b₁ - a₁ * d1 b₁) * (b₂ * b₂) = (d1 a₂ * b₂ - a₂ * d1 b₂) * (b₁ * b₁)
    linear_combination (b₁.1 * b₂.1) * hd - (d1 b₁.1 * b₂.1 + b₁.1 * d1 b₂.1) * hmul)

lemma dK1_mk (a : Conv1) (b : nonZeroDivisors Conv1) :
    dK1 (Localization.mk a b) = Localization.mk (d1 a * b.1 - a * d1 b.1) (b * b) :=
  Localization.liftOn_mk _ _ _ _

lemma dK1_algebraMap (a : Conv1) : dK1 (algebraMap Conv1 K1 a) = algebraMap Conv1 K1 (d1 a) := by
  change dK1 (Localization.mk a 1) = Localization.mk (d1 a) 1
  rw [dK1_mk]
  simp [d1_one]

lemma dK1_zero : dK1 0 = 0 := by
  have : (0 : K1) = algebraMap Conv1 K1 0 := (map_zero _).symm
  rw [this, dK1_algebraMap, d1_zero, map_zero]

lemma dK1_one : dK1 1 = 0 := by
  have : (1 : K1) = algebraMap Conv1 K1 1 := (map_one _).symm
  rw [this, dK1_algebraMap, d1_one, map_zero]

lemma dK1_add (x y : K1) : dK1 (x + y) = dK1 x + dK1 y := by
  refine Localization.induction_on₂ x y ?_
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Localization.add_mk, dK1_mk, dK1_mk, dK1_mk, Localization.add_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, d1_add, d1_mul]
  ring

lemma dK1_neg (x : K1) : dK1 (-x) = -dK1 x := by
  have h := dK1_add x (-x)
  rw [add_neg_cancel, dK1_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma dK1_sub (x y : K1) : dK1 (x - y) = dK1 x - dK1 y := by
  rw [sub_eq_add_neg, dK1_add, dK1_neg, ← sub_eq_add_neg]

lemma dK1_mul (x y : K1) : dK1 (x * y) = dK1 x * y + x * dK1 y := by
  refine Localization.induction_on₂ x y ?_
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Localization.mk_mul, dK1_mk, dK1_mk, dK1_mk, Localization.mk_mul, Localization.mk_mul,
    Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, d1_mul]
  ring

lemma dK1_eq_zero_iff_const (x : K1) (hx : dK1 x = 0) :
    ∃ c : ℂ, x = algebraMap Conv1 K1 (C1Hom c) := by
  refine Localization.induction_on x ?_ hx
  rintro ⟨a, b⟩ h
  rw [dK1_mk] at h
  have h0 : (0 : K1) = Localization.mk 0 1 := Localization.mk_zero 1 |>.symm
  rw [h0, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨c, hc⟩ := h
  simp only [OneMemClass.coe_one, one_mul, mul_zero, Submonoid.coe_mul] at hc
  have hsub : d1 a * b.1 - a * d1 b.1 = 0 :=
    (mul_eq_zero.mp hc).resolve_left (nonZeroDivisors.ne_zero c.2)
  have hd : d1 a * b.1 = a * d1 b.1 := sub_eq_zero.mp hsub
  obtain ⟨z, hz⟩ := conv1_const_of_quot_deriv_eq_zero (nonZeroDivisors.ne_zero b.2) hd
  refine ⟨z, ?_⟩
  change Localization.mk a b = Localization.mk (C1Hom z) 1
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [hz, mul_comm]⟩

/-- Termwise `dK1`-derivative of a polynomial in `K1[T]`. -/
noncomputable def polyDK1 (P : Polynomial K1) : Polynomial K1 :=
  ∑ j ∈ P.support, Polynomial.monomial j (dK1 (P.coeff j))

lemma coeff_polyDK1 (P : Polynomial K1) (j : ℕ) : (polyDK1 P).coeff j = dK1 (P.coeff j) := by
  simp only [polyDK1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd hj hnot
  · have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [h0, dK1_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : k ≠ j := fun h => hj (h ▸ hk)
    simp [this]

lemma polyDK1_add (P Q : Polynomial K1) : polyDK1 (P + Q) = polyDK1 P + polyDK1 Q := by
  ext j; simp [coeff_polyDK1, dK1_add]

lemma polyDK1_mul (P Q : Polynomial K1) :
    polyDK1 (P * Q) = polyDK1 P * Q + P * polyDK1 Q := by
  ext j
  simp only [coeff_polyDK1, Polynomial.coeff_add, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => dK1 (P.coeff a) * Q.coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * dK1 (Q.coeff b))]
  -- dK1 distributes over Finset.sum
  have hd_sum : ∀ (s : Finset ℕ) (f : ℕ → K1), dK1 (∑ k ∈ s, f k) = ∑ k ∈ s, dK1 (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [dK1_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, dK1_add, ih]
  rw [hd_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [dK1_mul]

lemma polyDK1_map (P : Polynomial Conv1) :
    polyDK1 (P.map (algebraMap Conv1 K1)) = (polyDx P).map (algebraMap Conv1 K1) := by
  ext j
  simp [coeff_polyDK1, Polynomial.coeff_map, coeff_polyDx, dK1_algebraMap]

lemma polyDK1_C (a : K1) : polyDK1 (Polynomial.C a) = Polynomial.C (dK1 a) := by
  ext j; simp only [coeff_polyDK1, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact dK1_zero

/-- Core algebraic step of Key Lemma A: if `W ∈ Conv1[y]` is a prime Weierstrass polynomial of
degree `d ≥ 1`, `r ∈ Conv1[y]` has `r.natDegree < d` (or `r = 0`), and
`W ∣ W.derivative * polyDx r - polyDx W * r.derivative`, then `r` is a constant `C (C1Hom c)`. -/
lemma weierstrass_const_of_wronskian_dvd {W r : Polynomial Conv1} {d : ℕ}
    (hW : IsWeierstrass W d) (hW_prime : Prime W)
    (hr_deg : r = 0 ∨ r.natDegree < d)
    (hdvd : W ∣ W.derivative * polyDx r - polyDx W * r.derivative) :
    ∃ c : ℂ, r = Polynomial.C (C1Hom c) := by
  let ι : Conv1 →+* K1 := algebraMap Conv1 K1
  let WK : Polynomial K1 := W.map ι
  let rK : Polynomial K1 := r.map ι
  have hW_irred : Irreducible W := hW_prime.irreducible
  have hWK_monic : WK.Monic := hW.1.map ι
  have hWK_deg : WK.natDegree = d := (hW.1.natDegree_map ι).trans hW.2.1
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeq : d = 0 := by omega
    have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW.1 (hW.2.1.trans hdeq)
    exact hW_prime.not_isUnit (hW1 ▸ isUnit_one)
  -- WK is irreducible in K1[y] by Gauss's lemma!
  have hWK_irred : Irreducible WK :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hW.1.isPrimitive).mp hW_irred
  have : Fact (Irreducible WK) := ⟨hWK_irred⟩
  let mkL : Polynomial K1 →+* AdjoinRoot WK := AdjoinRoot.mk WK
  have hWK_deriv_ne : mkL WK.derivative ≠ 0 := by
    intro h0
    have hdvd_d : WK ∣ WK.derivative := (AdjoinRoot.mk_eq_zero).mp h0
    have hdeg_pos : WK.derivative ≠ 0 := by
      intro hdz
      have hlc : WK.derivative.coeff (d - 1) = (d : K1) := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd_pos, ← hWK_deg]
        have : WK.coeff WK.natDegree = 1 := hWK_monic.leadingCoeff
        rw [this, one_mul, hWK_deg, ← Nat.cast_add_one, Nat.sub_add_cancel hd_pos]
      rw [hdz, Polynomial.coeff_zero] at hlc
      have hd0 : (d : K1) ≠ 0 := by
        have hchar : CharZero K1 := ⟨fun a b h => by
          have hC : (a : Conv1) = (b : Conv1) := by
            apply IsFractionRing.injective Conv1 K1
            simpa using h
          have h0 := congrArg (fun x : Conv1 => PowerSeries.coeff 0 x.1) hC
          simpa using h0⟩
        exact Nat.cast_ne_zero.mpr hd_pos.ne'
      exact hd0 hlc.symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd_d hdeg_pos
    have hlt : WK.derivative.natDegree < WK.natDegree := by
      have : WK.derivative.natDegree ≤ WK.natDegree - 1 := Polynomial.natDegree_derivative_le WK
      omega
    omega
  -- Define derivation DL : AdjoinRoot WK → AdjoinRoot WK on representatives via Quotient.liftOn!
  let α : AdjoinRoot WK := -(mkL (polyDK1 WK)) / mkL WK.derivative
  let δ : Polynomial K1 → AdjoinRoot WK := fun p => mkL (polyDK1 p) + mkL p.derivative * α
  have hδ_add : ∀ p q, δ (p + q) = δ p + δ q := fun p q => by
    simp only [δ, polyDK1_add, map_add]; ring
  have hδ_mul : ∀ p q, δ (p * q) = δ p * mkL q + mkL p * δ q := fun p q => by
    simp only [δ, polyDK1_mul, Polynomial.derivative_mul, map_add, map_mul]; ring
  have hδ_WK : δ WK = 0 := by
    simp only [δ, α]
    have hne := hWK_deriv_ne
    field_simp [hne]
    ring
  -- Lift δ to DL : AdjoinRoot WK → AdjoinRoot WK
  let DL : AdjoinRoot WK → AdjoinRoot WK := fun x =>
    Quotient.liftOn x δ (by
      intro p q hpq
      have hmem : p - q ∈ Ideal.span {WK} := Ideal.Quotient.eq.mp (Quotient.sound hpq)
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨s, hs⟩ := hmem
      have hp_eq : p = q + WK * s := eq_add_of_sub_eq' hs
      rw [hp_eq, hδ_add, hδ_mul, hδ_WK, zero_mul, zero_add]
      have hmk0 : mkL WK = 0 := AdjoinRoot.mk_self
      rw [hmk0, zero_mul, add_zero])
  have hDL_mk : ∀ p : Polynomial K1, DL (mkL p) = δ p := fun _ => rfl
  have hDL_add : ∀ x y : AdjoinRoot WK, DL (x + y) = DL x + DL y := by
    intro x y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_add, hDL_mk, hDL_mk, hDL_mk, hδ_add]
  have hDL_mul : ∀ x y : AdjoinRoot WK, DL (x * y) = DL x * y + x * DL y := by
    intro x y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, hDL_mk, hDL_mk, hDL_mk, hδ_mul]
  have hDL_zero : DL 0 = 0 := by
    have : (0 : AdjoinRoot WK) = mkL 0 := (map_zero mkL).symm
    rw [this, hDL_mk]
    simp [δ, polyDK1, Polynomial.derivative_zero]
  have hDL_C : ∀ a : K1, DL (algebraMap K1 (AdjoinRoot WK) a) = algebraMap K1 (AdjoinRoot WK) (dK1 a) := by
    intro a
    change DL (mkL (Polynomial.C a)) = mkL (Polynomial.C (dK1 a))
    rw [hDL_mk]
    simp [δ, polyDK1_C, Polynomial.derivative_C]
  have hDL_sum : ∀ (s : Finset ℕ) (f : ℕ → AdjoinRoot WK), DL (∑ k ∈ s, f k) = ∑ k ∈ s, DL (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [hDL_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hDL_add, ih]
  -- Prove DL (mkL rK) = 0 from hdvd!
  have hDL_rK : DL (mkL rK) = 0 := by
    rw [hDL_mk]
    have hdvdK : WK ∣ WK.derivative * polyDK1 rK - polyDK1 WK * rK.derivative := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q.map ι, ?_⟩
      have hmap := congrArg (Polynomial.map ι) hq
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        ← Polynomial.derivative_map, ← Polynomial.derivative_map, ← polyDK1_map, ← polyDK1_map] at hmap
      exact hmap
    have hmk0 : mkL (WK.derivative * polyDK1 rK - polyDK1 WK * rK.derivative) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hdvdK
    rw [map_sub, map_mul, map_mul] at hmk0
    simp only [δ, α]
    have hne := hWK_deriv_ne
    field_simp [hne]
    linear_combination hmk0
  -- Prove DL (mkL rK ^ n) = 0 for all n!
  have hDL_rK_pow : ∀ n : ℕ, DL (mkL rK ^ n) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      have : (1 : AdjoinRoot WK) = algebraMap K1 (AdjoinRoot WK) 1 := (map_one _).symm
      rw [this, hDL_C, dK1_one, map_zero]
    | succ k ih =>
      rw [pow_succ, hDL_mul, ih, hDL_rK, zero_mul, mul_zero, add_zero]
  -- Now apply DL to the minimal polynomial P of (mkL rK) over K1!
  let x : AdjoinRoot WK := mkL rK
  have hx_int : IsIntegral K1 x := by
    have : Module.Finite K1 (AdjoinRoot WK) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hWK_monic.ne_zero).basis
    exact Algebra.IsIntegral.isIntegral (R := K1) x
  let P : Polynomial K1 := minpoly K1 x
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_irred : Irreducible P := minpoly.irreducible hx_int
  have hP_eval : Polynomial.aeval x P = 0 := minpoly.aeval K1 x
  -- Compute DL (aeval x P) = aeval x (polyDK1 P)
  have hDL_aeval : Polynomial.aeval x (polyDK1 P) = 0 := by
    have h1 : DL (Polynomial.aeval x P) = 0 := by rw [hP_eval, hDL_zero]
    have h2 : Polynomial.aeval x P = ∑ j ∈ P.support, algebraMap K1 (AdjoinRoot WK) (P.coeff j) * x ^ j := by
      have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
      rw [Polynomial.aeval_eq_sum_range, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
      · intro j _ hj; rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
    have h3 : DL (Polynomial.aeval x P) = ∑ j ∈ P.support, algebraMap K1 (AdjoinRoot WK) (dK1 (P.coeff j)) * x ^ j := by
      rw [h2, hDL_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hDL_mul, hDL_C, hDL_rK_pow, mul_zero, add_zero]
    have h4 : Polynomial.aeval x (polyDK1 P) = ∑ j ∈ P.support, algebraMap K1 (AdjoinRoot WK) (dK1 (P.coeff j)) * x ^ j := by
      simp only [polyDK1, map_sum, Polynomial.aeval_monomial]
    rw [h4, ← h3, h1]
  -- Since P is monic, (polyDK1 P).degree < P.degree, so polyDK1 P = 0!
  have hP_dk0 : polyDK1 P = 0 := by
    have hdvdP : P ∣ polyDK1 P := minpoly.dvd K1 x hDL_aeval
    by_contra hne
    have hle : P.natDegree ≤ (polyDK1 P).natDegree := Polynomial.natDegree_le_of_dvd hdvdP hne
    have hlt : (polyDK1 P).natDegree < P.natDegree := by
      have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hx_int
      refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_polyDK1]
      by_cases hmeq : m = P.natDegree
      · subst hmeq
        have hlc : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
        rw [hlc, dK1_one]
      · have hgt : P.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, dK1_zero]
    omega
  -- Every coefficient of P lies in ℂ!
  have hcoeff_const : ∀ j : ℕ, ∃ c : ℂ, P.coeff j = ι (C1Hom c) := fun j =>
    dK1_eq_zero_iff_const (P.coeff j) (by
      have := congrArg (fun q : Polynomial K1 => q.coeff j) hP_dk0
      simpa [coeff_polyDK1] using this)
  let cfn : ℕ → ℂ := fun j => Classical.choose (hcoeff_const j)
  have hcfn : ∀ j, P.coeff j = ι (C1Hom (cfn j)) := fun j => Classical.choose_spec (hcoeff_const j)
  let P₀ : Polynomial ℂ := ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (cfn j)
  have hP_eq_map : P = P₀.map (ι.comp C1Hom) := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ P.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hcfn j]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hsum0 : ∑ k ∈ Finset.range (P.natDegree + 1), (if k = j then cfn k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk; rw [if_neg (by omega)]
      rw [hsum0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hP₀_deg : P₀.natDegree = P.natDegree := by
    have hinj : Function.Injective (ι.comp C1Hom) := by
      have hi1 : Function.Injective ι := IsFractionRing.injective Conv1 K1
      have hi2 : Function.Injective C1Hom := fun a b h => by
        have := congrArg (fun x : Conv1 => PowerSeries.coeff 0 x.1) h
        simpa [coeff_C1Hom] using this
      exact hi1.comp hi2
    rw [hP_eq_map, Polynomial.natDegree_map_eq_of_injective hinj]
  have hP₀_pos : 0 < P₀.degree := by
    have hpos : 0 < P.natDegree := minpoly.natDegree_pos hx_int
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hP₀_deg; simp at hP₀_deg; omega),
      hP₀_deg]
    exact_mod_cast hpos
  -- Since ℂ is algebraically closed, P₀ has a root c ∈ ℂ!
  obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root P₀ (ne_of_gt hP₀_pos)
  have hdvd_lin0 : Polynomial.X - Polynomial.C c ∣ P₀ := Polynomial.dvd_iff_isRoot.mpr hc_root
  have hdvd_lin : Polynomial.X - Polynomial.C (ι (C1Hom c)) ∣ P := by
    obtain ⟨q₀, hq₀⟩ := hdvd_lin0
    refine ⟨q₀.map (ι.comp C1Hom), ?_⟩
    rw [hP_eq_map, hq₀, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  -- Since P is irreducible and (X - C (ι (C1Hom c))) is monic of degree 1 (not a unit),
  -- P is associated to (X - C (ι (C1Hom c))), hence x = algebraMap K1 L (ι (C1Hom c))!
  have hlin_not_unit : ¬ IsUnit (Polynomial.X - Polynomial.C (ι (C1Hom c))) := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    exact one_ne_zero hdeg0
  obtain ⟨q, hPq⟩ := hdvd_lin
  have hq_unit : IsUnit q := (hP_irred.isUnit_or_isUnit hPq).resolve_left hlin_not_unit
  have hlin_eval : Polynomial.aeval x (Polynomial.X - Polynomial.C (ι (C1Hom c))) = 0 := by
    have hmul0 : Polynomial.aeval x (Polynomial.X - Polynomial.C (ι (C1Hom c))) *
        Polynomial.aeval x q = 0 := by
      rw [← map_mul, ← hPq]; exact hP_eval
    obtain ⟨qu, hqu⟩ := hq_unit.map (Polynomial.aeval x).toMonoidHom
    change qu.1 = Polynomial.aeval x q at hqu
    calc Polynomial.aeval x (Polynomial.X - Polynomial.C (ι (C1Hom c)))
        = Polynomial.aeval x (Polynomial.X - Polynomial.C (ι (C1Hom c))) * (qu.1 * (qu⁻¹ : (AdjoinRoot WK)ˣ).1) := by
          rw [Units.mul_inv, mul_one]
      _ = (Polynomial.aeval x (Polynomial.X - Polynomial.C (ι (C1Hom c))) * Polynomial.aeval x q) *
            (qu⁻¹ : (AdjoinRoot WK)ˣ).1 := by rw [hqu]; ring
      _ = 0 := by rw [hmul0, zero_mul]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hlin_eval
  -- hlin_eval : mkL rK = mkL (Polynomial.C (ι (C1Hom c)))
  have hdiff_zero : mkL (rK - Polynomial.C (ι (C1Hom c))) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr hlin_eval
  have hWK_dvd_diff : WK ∣ rK - Polynomial.C (ι (C1Hom c)) := AdjoinRoot.mk_eq_zero.mp hdiff_zero
  have hdiff_eq_zero : rK - Polynomial.C (ι (C1Hom c)) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hWK_dvd_diff hne
    have hlt : (rK - Polynomial.C (ι (C1Hom c))).natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · rcases hr_deg with rfl | hlt'
        · simp [rK, hd_pos]
        · exact lt_of_le_of_lt Polynomial.natDegree_map_le hlt'
      · simp [hd_pos]
    omega
  have hrK_eq : rK = Polynomial.C (ι (C1Hom c)) := sub_eq_zero.mp hdiff_eq_zero
  refine ⟨c, ?_⟩
  have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
    Polynomial.map_injective ι (IsFractionRing.injective Conv1 K1)
  apply hinj
  change rK = (Polynomial.C (C1Hom c)).map ι
  rw [hrK_eq, Polynomial.map_C]

/-- **Key Lemma A**: If `h : Conv2` is prime, `H : Conv2` vanishes at `(0, 0)`, and
`h ∣ px H` and `h ∣ py H`, then `h ∣ H`. -/
theorem dvd_of_dvd_px_py {h H : Conv2} (hh : Prime h) (hH0 : c2 H.1 0 0 = 0)
    (hpx : h ∣ px H) (hpy : h ∣ py H) : h ∣ H := by
  obtain ⟨lam, d, hvan, hlead⟩ := exists_shear_regular hh.ne_zero
  let h' := shear lam h
  let H' := shear lam H
  have hh'_prime : Prime h' := (MulEquiv.prime_iff (shear lam).toMulEquiv).mpr hh
  have hH'0 : c2 H'.1 0 0 = 0 := by
    change c2 (shearPS lam H.1) 0 0 = 0
    simp [c2_shearPS, hH0]
  have hh'_px : h' ∣ px H' := by
    rw [px_shear]
    obtain ⟨q, hq⟩ := hpx
    exact ⟨shear lam q, by rw [hq, map_mul]⟩
  have hh'_py : h' ∣ py H' := by
    rw [py_shear]
    obtain ⟨qx, hqx⟩ := hpx
    obtain ⟨qy, hqy⟩ := hpy
    refine ⟨shear lam qy + ⟨C2 lam, hasRadius2_C2 lam⟩ * shear lam qx, ?_⟩
    rw [hqx, hqy, map_mul, map_mul]; ring
  -- Apply Weierstrass Preparation to h' = u * W
  obtain ⟨u, Wc, hu, hW_deg, hW_lead, hW_van, hh'_eq⟩ := weierstrass_preparation hvan hlead
  change h' = u * Wc at hh'_eq
  obtain ⟨W, hW_deg_le, hPW⟩ := exists_poly_of_deg_le Wc d hW_deg
  have hW_weier : IsWeierstrass W d := by
    have hWd : W.coeff d = 1 := by
      apply Subtype.ext; ext i
      have := congrArg (fun x : Conv2 => c2 x.1 i d) hPW
      rw [c2_polyToConv2, hW_lead i] at this
      simpa [PowerSeries.coeff_one] using this
    have hWn : W.natDegree = d := le_antisymm hW_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hWd]; exact one_ne_zero))
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hWn, hWd], hWn, fun j hj => ?_⟩
    have := congrArg (fun x : Conv2 => c2 x.1 0 j) hPW
    rw [c2_polyToConv2, hW_van j hj] at this; exact this
  have hWc_prime : Prime (polyToConv2 W) := by
    rw [hPW]
    obtain ⟨uu, rfl⟩ := hu
    have hassoc : Associated Wc h' := ⟨uu, by rw [hh'_eq, mul_comm]⟩
    exact hassoc.prime_iff.mpr hh'_prime
  have hW_prime : Prime W := by
    refine ⟨fun h0 => hWc_prime.ne_zero (by rw [h0, map_zero]),
      fun huW => hWc_prime.not_isUnit (huW.map polyToConv2.toMonoidHom), fun a b hab => ?_⟩
    have h2 : polyToConv2 W ∣ polyToConv2 a * polyToConv2 b := by
      rw [← map_mul]; exact (weierstrass_dvd_iff hW_weier).mpr hab
    rcases hWc_prime.dvd_or_dvd h2 with ha | hb
    · exact Or.inl ((weierstrass_dvd_iff hW_weier).mp ha)
    · exact Or.inr ((weierstrass_dvd_iff hW_weier).mp hb)
  have hW_px : polyToConv2 W ∣ px H' := by
    rw [hPW]; exact dvd_trans ⟨u, by rw [hh'_eq, mul_comm]⟩ hh'_px
  have hW_py : polyToConv2 W ∣ py H' := by
    rw [hPW]; exact dvd_trans ⟨u, by rw [hh'_eq, mul_comm]⟩ hh'_py
  -- Weierstrass division of H' by polyToConv2 W: H' = q * W + r
  obtain ⟨qPS, rPS, hq_rad, hr_rad, hr_deg, hdiv⟩ :=
    weierstrass_division_exists H'.2 (polyToConv2 W).2 (isWeierstrass_c2_van hW_weier)
      (isWeierstrass_c2_lead hW_weier)
  obtain ⟨r, _, hr_eq⟩ := exists_poly_of_deg_le ⟨rPS, hr_rad⟩ d (fun i j hj => hr_deg i j hj.le)
  have hr_natDeg : r = 0 ∨ r.natDegree < d := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      by_contra hge
      have hge' : d ≤ r.natDegree := Nat.not_lt.mp hge
      have hlc_ne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
      have hex_i : ∃ i, PowerSeries.coeff i (r.coeff r.natDegree).1 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hlc_ne; apply Subtype.ext; ext i; exact hall i
      obtain ⟨i, hi⟩ := hex_i
      have hc := congrArg (fun x : Conv2 => c2 x.1 i r.natDegree) hr_eq
      rw [c2_polyToConv2] at hc
      exact hi (hc.trans (hr_deg i r.natDegree hge'))
  let q : Conv2 := ⟨qPS, hq_rad⟩
  have hH'_eq : H' = q * polyToConv2 W + polyToConv2 r := by
    apply Subtype.ext; rw [hr_eq]; exact hdiv
  -- Differentiate H' = q * W + r and eliminate q!
  have hW_dvd_wronsk : polyToConv2 W ∣
      polyToConv2 (W.derivative * polyDx r - polyDx W * r.derivative) := by
    have hpx_eq : px H' = px q * polyToConv2 W + q * polyToConv2 (polyDx W) + polyToConv2 (polyDx r) := by
      rw [hH'_eq, px_add, px_mul, px_polyToConv2, px_polyToConv2]
    have hpy_eq : py H' = py q * polyToConv2 W + q * polyToConv2 W.derivative + polyToConv2 r.derivative := by
      rw [hH'_eq, py_add, py_mul, py_polyToConv2, py_polyToConv2]
    obtain ⟨ax, hax⟩ := hW_px
    obtain ⟨ay, hay⟩ := hW_py
    rw [map_sub, map_mul, map_mul]
    refine ⟨polyToConv2 W.derivative * (ax - px q) - polyToConv2 (polyDx W) * (ay - py q), ?_⟩
    linear_combination -polyToConv2 W.derivative * (hax.symm.trans hpx_eq) +
      polyToConv2 (polyDx W) * (hay.symm.trans hpy_eq)
  have hW_dvd_wronsk_poly : W ∣ W.derivative * polyDx r - polyDx W * r.derivative :=
    (weierstrass_dvd_iff hW_weier).mp hW_dvd_wronsk
  obtain ⟨c, hr_const⟩ := weierstrass_const_of_wronskian_dvd hW_weier hW_prime hr_natDeg hW_dvd_wronsk_poly
  -- Evaluate H' = q * W + C c at (0, 0): since H'(0,0) = 0 and W(0,0) = 0, c = 0!
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeq : d = 0 := by omega
    have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW_weier.1 (hW_weier.2.1.trans hdeq)
    exact hW_prime.not_isUnit (hW1 ▸ isUnit_one)
  have hW00 : c2 (polyToConv2 W).1 0 0 = 0 := isWeierstrass_c2_van hW_weier 0 hd_pos
  have hc0 : c = 0 := by
    have h0 := congrArg (fun x : Conv2 => c2 x.1 0 0) hH'_eq
    rw [hH'0] at h0
    change 0 = c2 (q.1 * (polyToConv2 W).1 + (polyToConv2 r).1) 0 0 at h0
    rw [c2_add, c2_mul, hr_const, c2_polyToConv2, Polynomial.coeff_C_zero, coeff_C1Hom] at h0
    simp [hW00] at h0
    exact h0.symm
  have hr0 : r = 0 := by rw [hr_const, hc0, map_zero, map_zero]
  have hW_dvd_H' : polyToConv2 W ∣ H' := ⟨q, by rw [hH'_eq, hr0, map_zero, add_zero, mul_comm]⟩
  have hh'_dvd_H' : h' ∣ H' := by
    obtain ⟨uu, rfl⟩ := hu
    obtain ⟨t, ht⟩ := hW_dvd_H'
    refine ⟨(uu⁻¹ : Conv2ˣ).1 * t, ?_⟩
    rw [ht, hh'_eq, ← hPW]; ring_nf
    calc polyToConv2 W * t = (uu.1 * (uu⁻¹ : Conv2ˣ).1) * (polyToConv2 W * t) := by
          rw [Units.mul_inv, one_mul]
      _ = _ := by ring
  obtain ⟨t, ht⟩ := hh'_dvd_H'
  refine ⟨(shear lam).symm t, ?_⟩
  have := congrArg (shear lam).symm ht
  simpa [h', H'] using this

/-- **No prime `h : Conv2` divides BOTH `px h` and `py h`!** -/
lemma not_dvd_px_and_py_self {h : Conv2} (hh : Prime h) : ¬ (h ∣ px h ∧ h ∣ py h) := by
  rintro ⟨hpx, hpy⟩
  obtain ⟨lam, d, hvan, hlead⟩ := exists_shear_regular hh.ne_zero
  let h' := shear lam h
  have hh'_prime : Prime h' := (MulEquiv.prime_iff (shear lam).toMulEquiv).mpr hh
  have hh'_py : h' ∣ py h' := by
    rw [py_shear]
    obtain ⟨qx, hqx⟩ := hpx
    obtain ⟨qy, hqy⟩ := hpy
    refine ⟨shear lam qy + ⟨C2 lam, hasRadius2_C2 lam⟩ * shear lam qx, ?_⟩
    rw [hqx, hqy, map_mul, map_mul]; ring
  obtain ⟨u, Wc, hu, hW_deg, hW_lead, hW_van, hh'_eq⟩ := weierstrass_preparation hvan hlead
  change h' = u * Wc at hh'_eq
  obtain ⟨W, hW_deg_le, hPW⟩ := exists_poly_of_deg_le Wc d hW_deg
  have hW_weier : IsWeierstrass W d := by
    have hWd : W.coeff d = 1 := by
      apply Subtype.ext; ext i
      have := congrArg (fun x : Conv2 => c2 x.1 i d) hPW
      rw [c2_polyToConv2, hW_lead i] at this
      simpa [PowerSeries.coeff_one] using this
    have hWn : W.natDegree = d := le_antisymm hW_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hWd]; exact one_ne_zero))
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hWn, hWd], hWn, fun j hj => ?_⟩
    have := congrArg (fun x : Conv2 => c2 x.1 0 j) hPW
    rw [c2_polyToConv2, hW_van j hj] at this; exact this
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeq : d = 0 := by omega
    have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW_weier.1 (hW_weier.2.1.trans hdeq)
    have hWc1 : Wc = 1 := by rw [← hPW, hW1, map_one]
    rw [hWc1, mul_one] at hh'_eq
    exact hh'_prime.not_isUnit (hh'_eq ▸ hu)
  -- From h' = u * W and h' ∣ py h' = py u * W + u * py W, get W ∣ u * py W, hence W ∣ py W!
  have hW_dvd_pyW : polyToConv2 W ∣ py (polyToConv2 W) := by
    obtain ⟨t, ht⟩ := hh'_py
    rw [hh'_eq, ← hPW, py_mul] at ht
    obtain ⟨uu, rfl⟩ := hu
    refine ⟨(uu⁻¹ : Conv2ˣ).1 * (uu.1 * t - py uu.1), ?_⟩
    have h1 : uu.1 * py (polyToConv2 W) = polyToConv2 W * (uu.1 * t - py uu.1) := by
      linear_combination ht
    calc py (polyToConv2 W) = (uu⁻¹ : Conv2ˣ).1 * (uu.1 * py (polyToConv2 W)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (uu⁻¹ : Conv2ˣ).1 * (polyToConv2 W * (uu.1 * t - py uu.1)) := by rw [h1]
      _ = _ := by ring
  rw [py_polyToConv2, weierstrass_dvd_iff hW_weier] at hW_dvd_pyW
  have hWd_ne : W.derivative ≠ 0 := by
    intro h0
    have hlc : W.derivative.coeff (d - 1) = C1Hom (d : ℂ) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd_pos, ← hW_weier.2.1]
      have : W.coeff W.natDegree = 1 := hW_weier.1.leadingCoeff
      rw [this, one_mul, hW_weier.2.1]
      apply Subtype.ext; ext i
      rw [Subring.coe_add, OneMemClass.coe_one, SubringClass.coe_natCast,
        ← Nat.cast_add_one, Nat.sub_add_cancel hd_pos, ← map_natCast (PowerSeries.C (R := ℂ))]
      rfl
    rw [h0, Polynomial.coeff_zero] at hlc
    have hc0 := congrArg (fun x : Conv1 => PowerSeries.coeff 0 x.1) hlc
    simp only [ZeroMemClass.coe_zero, map_zero, coeff_C1Hom, ↓reduceIte] at hc0
    exact Nat.cast_ne_zero.mpr hd_pos.ne' hc0.symm
  have hle := Polynomial.natDegree_le_of_dvd hW_dvd_pyW hWd_ne
  have hlt : W.derivative.natDegree < W.natDegree := by
    have hnd := hW_weier.2.1
    have := Polynomial.natDegree_derivative_le W; omega
  omega

private lemma polyToConv2_C (a : Conv1) : polyToConv2 (Polynomial.C a) = embed12 a :=
  Polynomial.eval₂_C embed12 ⟨Y2, hasRadius2_Y2⟩

/-- **Finite Codimension Theorem**: If `A, B : Conv2` have no common prime factor,
then there exists `M : ℕ` such that every monomial `X2^i * Y2^j` with `i + j ≥ M` lies
in the ideal `(A, B)` of `Conv2`. -/
theorem exists_ideal_contains_pow_of_coprime {A B : Conv2}
    (hcop : ∀ p : Conv2, Prime p → ¬ (p ∣ A ∧ p ∣ B)) :
    ∃ M : ℕ, ∀ i j : ℕ, M ≤ i + j →
      ∃ u w : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ i * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j =
        u * A + w * B := by
  by_cases hAu : IsUnit A
  · obtain ⟨u, rfl⟩ := hAu
    exact ⟨0, fun i j _ => ⟨⟨X2, hasRadius2_X2⟩ ^ i * ⟨Y2, hasRadius2_Y2⟩ ^ j * (u⁻¹ : Conv2ˣ).1, 0,
      by simp [mul_assoc]⟩⟩
  by_cases hBu : IsUnit B
  · obtain ⟨u, rfl⟩ := hBu
    exact ⟨0, fun i j _ => ⟨0, ⟨X2, hasRadius2_X2⟩ ^ i * ⟨Y2, hasRadius2_Y2⟩ ^ j * (u⁻¹ : Conv2ˣ).1,
      by simp [mul_assoc]⟩⟩
  have hAne : A ≠ 0 := by
    intro hA0
    by_cases hB0 : B = 0
    · exact hcop ⟨Y2, hasRadius2_Y2⟩ (by
        have hY : (⟨Y2, hasRadius2_Y2⟩ : Conv2) = polyToConv2 Polynomial.X := by
          apply Subtype.ext; simp [polyToConv2]
        rw [hY]
        exact prime_polyToConv2_of_isWeierstrass
          ⟨Polynomial.monic_X, Polynomial.natDegree_X, fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; simp⟩ Polynomial.prime_X) ⟨by simp [hA0], by simp [hB0]⟩
    · obtain ⟨S, hSp, hSa⟩ := (UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance) B hB0
      have hSne : S ≠ 0 := by
        intro hS0; rw [hS0, Multiset.prod_zero] at hSa
        exact hBu (hSa.isUnit_iff.mp isUnit_one)
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hSne
      have hpB : p ∣ B := by
        obtain ⟨v, hv⟩ := hSa
        rw [← hv]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hp) _
      exact hcop p (hSp p hp) ⟨by simp [hA0], hpB⟩
  have hBne : B ≠ 0 := by
    intro hB0
    obtain ⟨S, hSp, hSa⟩ := (UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance) A hAne
    have hSne : S ≠ 0 := by
      intro hS0; rw [hS0, Multiset.prod_zero] at hSa
      exact hAu (hSa.isUnit_iff.mp isUnit_one)
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hSne
    have hpA : p ∣ A := by
      obtain ⟨v, hv⟩ := hSa
      rw [← hv]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hp) _
    exact hcop p (hSp p hp) ⟨hpA, by simp [hB0]⟩
  -- Shear both A and B simultaneously!
  obtain ⟨lam, dA, dB, hvanA, hleadA, hvanB, hleadB⟩ := exists_shear_regular_two hAne hBne
  let A' := shear lam A
  let B' := shear lam B
  have hcop' : ∀ p : Conv2, Prime p → ¬ (p ∣ A' ∧ p ∣ B') := by
    intro p hp ⟨hpA, hpB⟩
    apply hcop ((shear lam).symm p) ((MulEquiv.prime_iff (shear lam).symm.toMulEquiv).mpr hp)
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := hpA; refine ⟨(shear lam).symm q, ?_⟩
      have := congrArg (shear lam).symm hq; simpa [A'] using this
    · obtain ⟨q, hq⟩ := hpB; refine ⟨(shear lam).symm q, ?_⟩
      have := congrArg (shear lam).symm hq; simpa [B'] using this
  obtain ⟨uA, WAc, huA, hWA_deg, hWA_lead, hWA_van, hA'_eq⟩ := weierstrass_preparation hvanA hleadA
  obtain ⟨uB, WBc, huB, hWB_deg, hWB_lead, hWB_van, hB'_eq⟩ := weierstrass_preparation hvanB hleadB
  change A' = uA * WAc at hA'_eq
  change B' = uB * WBc at hB'_eq
  obtain ⟨WA, hWA_deg_le, hPWA⟩ := exists_poly_of_deg_le WAc dA hWA_deg
  obtain ⟨WB, hWB_deg_le, hPWB⟩ := exists_poly_of_deg_le WBc dB hWB_deg
  have hWA_w : IsWeierstrass WA dA := by
    have hcoeff : WA.coeff dA = 1 := by
      apply Subtype.ext; ext i
      have := congrArg (fun x : Conv2 => c2 x.1 i dA) hPWA
      rw [c2_polyToConv2, hWA_lead i] at this; simpa [PowerSeries.coeff_one] using this
    have hnd : WA.natDegree = dA := le_antisymm hWA_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcoeff], hnd, fun j hj => ?_⟩
    have := congrArg (fun x : Conv2 => c2 x.1 0 j) hPWA
    rw [c2_polyToConv2, hWA_van j hj] at this; exact this
  have hWB_w : IsWeierstrass WB dB := by
    have hcoeff : WB.coeff dB = 1 := by
      apply Subtype.ext; ext i
      have := congrArg (fun x : Conv2 => c2 x.1 i dB) hPWB
      rw [c2_polyToConv2, hWB_lead i] at this; simpa [PowerSeries.coeff_one] using this
    have hnd : WB.natDegree = dB := le_antisymm hWB_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcoeff], hnd, fun j hj => ?_⟩
    have := congrArg (fun x : Conv2 => c2 x.1 0 j) hPWB
    rw [c2_polyToConv2, hWB_van j hj] at this; exact this
  -- WA and WB are coprime in K1[y]!
  let ι : Conv1 →+* K1 := algebraMap Conv1 K1
  have hcop_K : IsCoprime (WA.map ι) (WB.map ι) := by
    classical
    let G := EuclideanDomain.gcd (WA.map ι) (WB.map ι)
    by_cases hG_unit : IsUnit G
    · have hab := EuclideanDomain.gcd_eq_gcd_ab (WA.map ι) (WB.map ι)
      obtain ⟨gu, hgu⟩ := hG_unit
      refine ⟨(gu⁻¹ : (Polynomial K1)ˣ).1 * EuclideanDomain.gcdA (WA.map ι) (WB.map ι),
        (gu⁻¹ : (Polynomial K1)ˣ).1 * EuclideanDomain.gcdB (WA.map ι) (WB.map ι), ?_⟩
      calc (gu⁻¹ : (Polynomial K1)ˣ).1 * EuclideanDomain.gcdA (WA.map ι) (WB.map ι) * WA.map ι +
            (gu⁻¹ : (Polynomial K1)ˣ).1 * EuclideanDomain.gcdB (WA.map ι) (WB.map ι) * WB.map ι
          = (gu⁻¹ : (Polynomial K1)ˣ).1 * (WA.map ι * EuclideanDomain.gcdA (WA.map ι) (WB.map ι) +
              WB.map ι * EuclideanDomain.gcdB (WA.map ι) (WB.map ι)) := by ring
        _ = (gu⁻¹ : (Polynomial K1)ˣ).1 * G := by rw [← hab]
        _ = 1 := by rw [← hgu, Units.inv_mul]
    · exfalso
      have hG_ne : G ≠ 0 := by
        intro h0
        have hWA0 : WA.map ι = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        exact (hWA_w.1.map ι).ne_zero hWA0
      -- Take an irreducible factor qK of G in K1[y]!
      obtain ⟨qK, hqK_irred, hqK_dvd_G⟩ := WfDvdMonoid.exists_irreducible_factor hG_unit hG_ne
      have hqK_dvd_WA : qK ∣ WA.map ι := dvd_trans hqK_dvd_G (EuclideanDomain.gcd_dvd_left _ _)
      have hqK_dvd_WB : qK ∣ WB.map ι := dvd_trans hqK_dvd_G (EuclideanDomain.gcd_dvd_right _ _)
      -- Pull back qK to a prime factor p of WA in Conv1[y] using Gauss's lemma / UFD!
      obtain ⟨SA, hSA_p, hSA_a⟩ :=
        (UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance) WA hWA_w.1.ne_zero
      have hqK_dvd_prod : qK ∣ (SA.map (Polynomial.map ι)).prod := by
        have hmap_a : Associated (SA.map (Polynomial.map ι)).prod (WA.map ι) := by
          change Associated (SA.map (Polynomial.mapRingHom ι).toMonoidHom).prod
            ((Polynomial.mapRingHom ι).toMonoidHom WA)
          rw [← map_multiset_prod (Polynomial.mapRingHom ι).toMonoidHom SA]
          exact hSA_a.map (Polynomial.mapRingHom ι).toMonoidHom
        exact hmap_a.dvd_iff_dvd_right.mpr hqK_dvd_WA
      have hqK_prime : Prime qK := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqK_irred
      have hms_dvd : ∀ (T : Multiset (Polynomial K1)), qK ∣ T.prod → ∃ t ∈ T, qK ∣ t := by
        intro T
        induction T using Multiset.induction_on with
        | empty => intro h1; exact absurd (isUnit_of_dvd_one h1) hqK_prime.not_isUnit
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro h
          rcases hqK_prime.dvd_or_dvd h with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨t, ht, hqt⟩ := ih hs
            exact ⟨t, Multiset.mem_cons_of_mem ht, hqt⟩
      obtain ⟨pK, hpK_mem, hqK_dvd_pK⟩ := hms_dvd _ hqK_dvd_prod
      rcases Multiset.mem_map.mp hpK_mem with ⟨p, hp_mem, rfl⟩
      have hp_dvd_WA : p ∣ WA := by
        obtain ⟨v, hv⟩ := hSA_a; rw [← hv]
        exact dvd_mul_of_dvd_left (Multiset.dvd_prod hp_mem) _
      obtain ⟨cp, p', hcp_u, hp_eq, hp'_w⟩ := isWeierstrass_of_dvd hWA_w hp_dvd_WA
      have hp'_prime : Prime p' := by
        obtain ⟨cu, rfl⟩ := hcp_u
        have hassoc : Associated p p' := by
          have hcu : IsUnit (Polynomial.C (cu⁻¹ : Conv1ˣ).1 : Polynomial Conv1) :=
            (Units.isUnit cu⁻¹).map Polynomial.C.toMonoidHom
          refine ⟨hcu.unit, ?_⟩
          simp only [IsUnit.unit_spec, hp_eq]
          calc Polynomial.C cu.1 * p' * Polynomial.C (cu⁻¹ : Conv1ˣ).1
              = Polynomial.C (cu.1 * (cu⁻¹ : Conv1ˣ).1) * p' := by rw [map_mul]; ring
            _ = p' := by rw [Units.mul_inv, map_one, one_mul]
        exact hassoc.prime_iff.mp (hSA_p p hp_mem)
      have hp'K_irred : Irreducible (p'.map ι) :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp'_w.1.isPrimitive).mp
          hp'_prime.irreducible
      have hqK_dvd_p'K : qK ∣ p'.map ι := by
        have : p.map ι = Polynomial.C (ι cp) * p'.map ι := by
          rw [hp_eq, Polynomial.map_mul, Polynomial.map_C]
        rw [this] at hqK_dvd_pK
        have hcp_uK : IsUnit (Polynomial.C (ι cp)) :=
          (hcp_u.map ι.toMonoidHom).map Polynomial.C.toMonoidHom
        obtain ⟨uK, huK⟩ := hcp_uK
        obtain ⟨t, ht⟩ := hqK_dvd_pK
        refine ⟨(uK⁻¹ : (Polynomial K1)ˣ).1 * t, ?_⟩
        calc p'.map ι = (uK⁻¹ : (Polynomial K1)ˣ).1 * (uK.1 * p'.map ι) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (uK⁻¹ : (Polynomial K1)ˣ).1 * (qK * t) := by rw [huK, ht]
          _ = _ := by ring
      have hp'K_dvd_qK : p'.map ι ∣ qK := by
        obtain ⟨t, ht⟩ := hqK_dvd_p'K
        have ht_u : IsUnit t := (hp'K_irred.isUnit_or_isUnit ht).resolve_left hqK_prime.not_isUnit
        obtain ⟨tu, rfl⟩ := ht_u
        exact ⟨(tu⁻¹ : (Polynomial K1)ˣ).1, by rw [ht, mul_assoc, Units.mul_inv, mul_one]⟩
      have hp'K_dvd_WB : p'.map ι ∣ WB.map ι := dvd_trans hp'K_dvd_qK hqK_dvd_WB
      have hp'_dvd_WB : p' ∣ WB :=
        (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K1 hp'_w.1.isPrimitive).mpr hp'K_dvd_WB
      have hp'_dvd_WA : p' ∣ WA := by
        obtain ⟨t, ht⟩ := hp_dvd_WA
        exact ⟨Polynomial.C cp * t, by rw [ht, hp_eq]; ring⟩
      -- Now polyToConv2 p' is prime in Conv2 and divides BOTH A' and B'!
      have hp'_conv2_prime : Prime (polyToConv2 p') := prime_polyToConv2_of_isWeierstrass hp'_w hp'_prime
      have hp'_dvd_A' : polyToConv2 p' ∣ A' := by
        rw [hA'_eq, ← hPWA]
        exact dvd_mul_of_dvd_right ((weierstrass_dvd_iff hp'_w).mpr hp'_dvd_WA) uA
      have hp'_dvd_B' : polyToConv2 p' ∣ B' := by
        rw [hB'_eq, ← hPWB]
        exact dvd_mul_of_dvd_right ((weierstrass_dvd_iff hp'_w).mpr hp'_dvd_WB) uB
      exact hcop' (polyToConv2 p') hp'_conv2_prime ⟨hp'_dvd_A', hp'_dvd_B'⟩
  -- Bézout in K1[y]: U0 * WA.map ι + V0 * WB.map ι = 1; clear denominators to get X1^k ∈ (A', B')!
  obtain ⟨U0, V0, hUV0⟩ := hcop_K
  -- Clear denominators of all coefficients of U0 and V0
  have hclear : ∀ Q : Polynomial K1, ∃ (den : Conv1) (Q1 : Polynomial Conv1),
      den ≠ 0 ∧ Q1.map ι = Polynomial.C (ι den) * Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨d1', p1, hd1', hp1⟩ := ihp
      obtain ⟨d2', q1, hd2', hq1⟩ := ihq
      refine ⟨d1' * d2', Polynomial.C d2' * p1 + Polynomial.C d1' * q1, mul_ne_zero hd1' hd2', ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp1, hq1, map_mul]
      ring
    | monomial n a =>
      refine Localization.induction_on a ?_
      rintro ⟨num, den⟩
      refine ⟨den.1, Polynomial.monomial n num, nonZeroDivisors.ne_zero den.2, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      change ι num = ι den.1 * Localization.mk num den
      change Localization.mk num 1 = Localization.mk den.1 1 * Localization.mk num den
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
  obtain ⟨dU, U1, hdU, hU1⟩ := hclear U0
  obtain ⟨dV, V1, hdV, hV1⟩ := hclear V0
  let c1 : Conv1 := dU * dV
  have hc1_ne : c1 ≠ 0 := mul_ne_zero hdU hdV
  have hbez_poly : Polynomial.C dV * U1 * WA + Polynomial.C dU * V1 * WB = Polynomial.C c1 := by
    apply Polynomial.map_injective ι (IsFractionRing.injective Conv1 K1)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU1, hV1, c1, map_mul]
    calc Polynomial.C (ι dV) * (Polynomial.C (ι dU) * U0) * WA.map ι +
          Polynomial.C (ι dU) * (Polynomial.C (ι dV) * V0) * WB.map ι
        = Polynomial.C (ι dU) * Polynomial.C (ι dV) * (U0 * WA.map ι + V0 * WB.map ι) := by ring
      _ = Polynomial.C (ι dU) * Polynomial.C (ι dV) * 1 := by rw [hUV0]
      _ = Polynomial.C (ι dU) * Polynomial.C (ι dV) := mul_one _
  obtain ⟨k, uc1, huc1, hc1_eq⟩ := conv1_eq_X1_pow_mul_unit hc1_ne
  obtain ⟨uc1u, rfl⟩ := huc1
  -- Embed into Conv2: X2^k ∈ (A', B')!
  have hX2_mem : ∃ u1 w1 : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ k = u1 * A' + w1 * B' := by
    have hX1_embed : embed12 X1 = ⟨X2, hasRadius2_X2⟩ := by
      apply Subtype.ext; rfl
    have hmap := congrArg polyToConv2 hbez_poly
    simp only [map_add, map_mul, polyToConv2_C, hc1_eq, map_pow, hX1_embed] at hmap
    obtain ⟨uAu, rfl⟩ := huA
    obtain ⟨uBu, rfl⟩ := huB
    let invc : Conv2 := embed12 (uc1u⁻¹ : Conv1ˣ).1
    have hmul_invc : invc * embed12 uc1u.1 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨invc * (embed12 dV * polyToConv2 U1) * (uAu⁻¹ : Conv2ˣ).1,
      invc * (embed12 dU * polyToConv2 V1) * (uBu⁻¹ : Conv2ˣ).1, ?_⟩
    have hA'_w : polyToConv2 WA = (uAu⁻¹ : Conv2ˣ).1 * A' := by
      rw [hA'_eq, ← hPWA, ← mul_assoc, Units.inv_mul, one_mul]
    have hB'_w : polyToConv2 WB = (uBu⁻¹ : Conv2ˣ).1 * B' := by
      rw [hB'_eq, ← hPWB, ← mul_assoc, Units.inv_mul, one_mul]
    have h1 : (embed12 dV * polyToConv2 U1) * polyToConv2 WA +
        (embed12 dU * polyToConv2 V1) * polyToConv2 WB =
        (⟨X2, hasRadius2_X2⟩ : Conv2) ^ k * embed12 uc1u.1 := hmap
    calc (⟨X2, hasRadius2_X2⟩ : Conv2) ^ k
        = (⟨X2, hasRadius2_X2⟩ : Conv2) ^ k * (embed12 uc1u.1 * invc) := by
          rw [mul_comm (embed12 uc1u.1) invc, hmul_invc, mul_one]
      _ = invc * ((⟨X2, hasRadius2_X2⟩ : Conv2) ^ k * embed12 uc1u.1) := by ring
      _ = invc * ((embed12 dV * polyToConv2 U1) * polyToConv2 WA +
            (embed12 dU * polyToConv2 V1) * polyToConv2 WB) := by rw [← h1]
      _ = _ := by rw [hA'_w, hB'_w]; ring
  -- Also Y2^dA = polyToConv2 WA - (terms divisible by X2), so Y2^(k * dA) ∈ (A', X2^k) ⊆ (A', B')!
  have hYdA_split : ∃ qX : Conv2, (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ dA =
      polyToConv2 WA + (⟨X2, hasRadius2_X2⟩ : Conv2) * qX := by
    have hdiff_x0 : ∀ j, c2 ((⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ dA - polyToConv2 WA).1 0 j = 0 := by
      intro j
      change c2 (Y2 ^ dA - (polyToConv2 WA).1) 0 j = 0
      rw [c2_sub, c2_Y2_pow]
      by_cases hjd : j < dA
      · rw [if_neg (by omega), isWeierstrass_c2_van hWA_w j hjd, sub_self]
      · by_cases hjeq : j = dA
        · subst hjeq; rw [if_pos ⟨rfl, rfl⟩, isWeierstrass_c2_lead hWA_w, sub_self]
        · rw [if_neg (by omega), c2_polyToConv2,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hWA_w.2.1]; omega)]
          simp
    let diff : Conv2 := (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ dA - polyToConv2 WA
    let qPS : PS2 := mk2 fun i j => c2 diff.1 (i + 1) j
    have hq_rad : HasRadius2 qPS := by
      obtain ⟨C, r, hC, hr, hb⟩ := diff.2
      refine ⟨C / r, r, by positivity, hr, fun i j => ?_⟩
      simp only [qPS, c2_mk2]
      rw [le_div_iff₀ hr]
      have := hb (i + 1) j
      have hexp : i + 1 + j = (i + j) + 1 := by omega
      rw [hexp, pow_succ] at this
      linarith
    refine ⟨⟨qPS, hq_rad⟩, ?_⟩
    apply Subtype.ext; apply c2_ext; intro i j
    have hXmul : c2 (X2 * qPS) i j = if 1 ≤ i then c2 qPS (i - 1) j else 0 := by
      rw [c2_mul]
      rw [Finset.sum_eq_single 0]
      · by_cases hi : 1 ≤ i
        · rw [if_pos hi, Finset.sum_eq_single 1]
          · simp [c2_X2]
          · intro a _ ha; simp [c2_X2, ha]
          · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
        · rw [if_neg hi]
          refine Finset.sum_eq_zero fun a ha => ?_
          have : a ≠ 1 := by have := Finset.mem_range.mp ha; omega
          simp [c2_X2, this]
      · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [c2_X2, hb]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
    change c2 (Y2 ^ dA) i j = c2 ((polyToConv2 WA).1 + X2 * qPS) i j
    rw [c2_add, hXmul]
    cases i with
    | zero =>
      rw [if_neg (by omega), add_zero]
      have h0 := hdiff_x0 j
      change c2 (Y2 ^ dA) 0 j - c2 (polyToConv2 WA).1 0 j = 0 at h0
      exact sub_eq_zero.mp h0
    | succ i' =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, qPS, c2_mk2, diff]
      change c2 (Y2 ^ dA) (i' + 1) j = c2 (polyToConv2 WA).1 (i' + 1) j +
        (c2 (Y2 ^ dA) (i' + 1) j - c2 (polyToConv2 WA).1 (i' + 1) j)
      ring
  -- Raise Y2^dA = W + X2 * qX to the k-th power: Y2^(k * dA) ∈ (W, X2^k) ⊆ (A', B')!
  have hY2_mem : ∃ u2 w2 : Conv2, (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (k * dA) = u2 * A' + w2 * B' := by
    obtain ⟨qX, hqX⟩ := hYdA_split
    obtain ⟨u1, w1, huw1⟩ := hX2_mem
    obtain ⟨uAu, rfl⟩ := huA
    have hA'_w : polyToConv2 WA = (uAu⁻¹ : Conv2ˣ).1 * A' := by
      rw [hA'_eq, ← hPWA, ← mul_assoc, Units.inv_mul, one_mul]
    -- Show by induction on m: (W + X2 * qX)^m = (multiple of W) + (X2 * qX)^m!
    have hpow_split : ∀ m : ℕ, ∃ t : Conv2,
        (polyToConv2 WA + (⟨X2, hasRadius2_X2⟩ : Conv2) * qX) ^ m =
        t * polyToConv2 WA + ((⟨X2, hasRadius2_X2⟩ : Conv2) * qX) ^ m := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨t * (polyToConv2 WA + ⟨X2, hasRadius2_X2⟩ * qX) + (⟨X2, hasRadius2_X2⟩ * qX) ^ n, ?_⟩
        rw [pow_succ, ht, pow_succ]; ring
    obtain ⟨t, ht⟩ := hpow_split k
    have hpowY : (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (k * dA) =
        (polyToConv2 WA + (⟨X2, hasRadius2_X2⟩ : Conv2) * qX) ^ k := by
      rw [mul_comm, pow_mul, hqX]
    rw [hpowY, ht, mul_pow, huw1, hA'_w]
    refine ⟨t * (uAu⁻¹ : Conv2ˣ).1 + u1 * qX ^ k, w1 * qX ^ k, ?_⟩
    ring
  -- Therefore EVERY monomial X2^i * Y2^j with i + j ≥ k + k * dA lies in (A', B')!
  let M := k + k * dA
  have hmem_sheared : ∀ a b : ℕ, M ≤ a + b →
      ∃ u w : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b =
        u * A' + w * B' := by
    intro a b hab
    obtain ⟨u1, w1, huw1⟩ := hX2_mem
    obtain ⟨u2, w2, huw2⟩ := hY2_mem
    by_cases hak : k ≤ a
    · refine ⟨(⟨X2, hasRadius2_X2⟩ : Conv2) ^ (a - k) * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b * u1,
        (⟨X2, hasRadius2_X2⟩ : Conv2) ^ (a - k) * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b * w1, ?_⟩
      calc (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b
          = (⟨X2, hasRadius2_X2⟩ : Conv2) ^ (a - k) * (⟨X2, hasRadius2_X2⟩ : Conv2) ^ k *
              (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b := by rw [← pow_add, Nat.sub_add_cancel hak]
        _ = (⟨X2, hasRadius2_X2⟩ : Conv2) ^ (a - k) * (u1 * A' + w1 * B') *
              (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b := by rw [huw1]
        _ = _ := by ring
    · have hbk : k * dA ≤ b := by omega
      refine ⟨(⟨X2, hasRadius2_X2⟩ : Conv2) ^ a * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (b - k * dA) * u2,
        (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (b - k * dA) * w2, ?_⟩
      calc (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ b
          = (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a *
              ((⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (b - k * dA) * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (k * dA)) := by
            rw [← pow_add, Nat.sub_add_cancel hbk]
        _ = (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a *
              ((⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (b - k * dA) * (u2 * A' + w2 * B')) := by rw [huw2]
        _ = _ := by ring
  -- Pull back from (A', B') to (A, B) via (shear lam).symm!
  -- Note: shear lam X2 = X2 + lam * Y2 and shear lam Y2 = Y2,
  -- so (shear lam).symm ((X2 + (-lam)*Y2)^i * Y2^j) = X2^i * Y2^j? Wait:
  -- shear lam (X2^i * Y2^j) = (X2 + lam * Y2)^i * Y2^j = ∑ c_m X2^m Y2^(i+j-m), each of degree i+j ≥ M!
  have hshear_X2 : shear lam ⟨X2, hasRadius2_X2⟩ =
      ⟨X2, hasRadius2_X2⟩ + ⟨C2 lam, hasRadius2_C2 lam⟩ * ⟨Y2, hasRadius2_Y2⟩ := by
    apply Subtype.ext; apply c2_ext; intro i j
    change c2 (shearPS lam X2) i j = c2 (X2 + C2 lam * Y2) i j
    rw [c2_shearPS, c2_add, c2_X2, c2_mul]
    have hCY : c2 (C2 lam * Y2) i j = if i = 0 ∧ j = 1 then lam else 0 := by
      rw [c2_mul, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [c2_C2, c2_Y2]
        · intro a _ ha; simp [c2_C2, ha]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
      · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [c2_C2, hb]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
    rw [← c2_mul, hCY]
    by_cases h1 : i = 1 ∧ j = 0
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : i = 0 ∧ j = 1
      · rcases h2 with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m hm hne
          have : m = 0 := by have := Finset.mem_range.mp hm; omega
          subst this; simp
        · intro h1'; exact absurd (Finset.mem_range.mpr (by omega)) h1'
      · rw [if_neg h1, if_neg h2, add_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [c2_X2, if_neg]
        · ring
        · intro ⟨ha, hb⟩
          have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          by_cases hm0 : m = 0
          · exact h1 ⟨by omega, by omega⟩
          · exact h2 ⟨by omega, by omega⟩
  have hshear_Y2 : shear lam ⟨Y2, hasRadius2_Y2⟩ = ⟨Y2, hasRadius2_Y2⟩ := by
    apply Subtype.ext; apply c2_ext; intro i j
    change c2 (shearPS lam Y2) i j = c2 Y2 i j
    rw [c2_shearPS, c2_Y2]
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m hm hne
        have : m = 1 := by have := Finset.mem_range.mp hm; omega
        subst this; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [c2_Y2, if_neg]
      · ring
      · intro ⟨ha, hb⟩
        have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact h ⟨by omega, by omega⟩
  refine ⟨M, fun i j hij => ?_⟩
  have hpow_sheared : ∃ u' w' : Conv2,
      shear lam ((⟨X2, hasRadius2_X2⟩ : Conv2) ^ i * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j) =
        u' * A' + w' * B' := by
    rw [map_mul, map_pow, map_pow, hshear_X2, hshear_Y2, add_pow, Finset.sum_mul]
    -- Each summand m ∈ range (i + 1) is a multiple of X2^m * Y2^(i - m + j), with m + (i - m + j) = i + j ≥ M!
    have hterm : ∀ m ∈ Finset.range (i + 1), ∃ um wm : Conv2,
        (⟨X2, hasRadius2_X2⟩ : Conv2) ^ m *
          ((⟨C2 lam, hasRadius2_C2 lam⟩ : Conv2) * ⟨Y2, hasRadius2_Y2⟩) ^ (i - m) *
          (i.choose m : Conv2) * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j = um * A' + wm * B' := by
      intro m hm
      have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      obtain ⟨um0, wm0, huw0⟩ := hmem_sheared m (i - m + j) (by omega)
      let c_fac : Conv2 := (⟨C2 lam, hasRadius2_C2 lam⟩ : Conv2) ^ (i - m) * (i.choose m : Conv2)
      refine ⟨c_fac * um0, c_fac * wm0, ?_⟩
      calc (⟨X2, hasRadius2_X2⟩ : Conv2) ^ m *
            ((⟨C2 lam, hasRadius2_C2 lam⟩ : Conv2) * ⟨Y2, hasRadius2_Y2⟩) ^ (i - m) *
            (i.choose m : Conv2) * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j
          = c_fac * ((⟨X2, hasRadius2_X2⟩ : Conv2) ^ m * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (i - m + j)) := by
            rw [mul_pow, pow_add]; simp only [c_fac]; ring
        _ = c_fac * (um0 * A' + wm0 * B') := by rw [huw0]
        _ = _ := by ring
    choose ufn wfn hfn using hterm
    refine ⟨∑ m ∈ Finset.range (i + 1), if h : m ∈ Finset.range (i + 1) then ufn m h else 0,
      ∑ m ∈ Finset.range (i + 1), if h : m ∈ Finset.range (i + 1) then wfn m h else 0, ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [dif_pos hm]
    exact hfn m hm
  obtain ⟨u', w', huw'⟩ := hpow_sheared
  refine ⟨(shear lam).symm u', (shear lam).symm w', ?_⟩
  have := congrArg (shear lam).symm huw'
  simpa [A', B'] using this

lemma px_pow (f : Conv2) (k : ℕ) : px (f ^ k) = (k : Conv2) * f ^ (k - 1) * px f := by
  induction k with
  | zero => simp [px_one]
  | succ m ih =>
    cases m with
    | zero =>
      change px (f ^ 1) = ((1 : ℕ) : Conv2) * f ^ 0 * px f
      rw [pow_one, pow_zero, Nat.cast_one, one_mul, one_mul]
    | succ m' =>
      rw [pow_succ, px_mul, ih]
      simp only [Nat.succ_sub_one]
      push_cast
      rw [pow_succ]; ring

lemma py_pow (f : Conv2) (k : ℕ) : py (f ^ k) = (k : Conv2) * f ^ (k - 1) * py f := by
  induction k with
  | zero => simp [py_one]
  | succ m ih =>
    cases m with
    | zero =>
      change py (f ^ 1) = ((1 : ℕ) : Conv2) * f ^ 0 * py f
      rw [pow_one, pow_zero, Nat.cast_one, one_mul, one_mul]
    | succ m' =>
      rw [pow_succ, py_mul, ih]
      simp only [Nat.succ_sub_one]
      push_cast
      rw [pow_succ]; ring

lemma px_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Conv2) :
    px (∏ k ∈ s, f k) = ∑ k ∈ s, px (f k) * ∏ j ∈ s.erase k, f j := by
  induction s using Finset.induction_on with
  | empty => simp [px_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, px_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]; ring

lemma py_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Conv2) :
    py (∏ k ∈ s, f k) = ∑ k ∈ s, py (f k) * ∏ j ∈ s.erase k, f j := by
  induction s using Finset.induction_on with
  | empty => simp [py_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, py_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]; ring

/-- **Jacobian Coprimality after Dividing out Repeated Prime Factors**:
Given `H = u * ∏ k : Fin r, P k ^ e k` with `0 < r`, `u` a unit, `P k` pairwise non-associated
primes in `Conv2`, and `e k ≥ 1`, let `D = ∏ P k ^ (e k - 1)` and `R = ∏ P k`.
Then `px H = D * A1` and `py H = D * B1` where `A1, B1` have no common prime factor, hence
`(A1, B1)` contains all monomials of total degree `≥ M`. -/
theorem coprime_jacobian_div_D {r : ℕ} (hr : 0 < r) (u : Conv2) (hu : IsUnit u)
    (P : Fin r → Conv2) (hP : ∀ k, Prime (P k))
    (hP_nonassoc : ∀ k₁ k₂, Associated (P k₁) (P k₂) → k₁ = k₂)
    (e : Fin r → ℕ) (he : ∀ k, 1 ≤ e k) :
    let D : Conv2 := ∏ k : Fin r, P k ^ (e k - 1)
    let H : Conv2 := u * ∏ k : Fin r, P k ^ e k
    ∃ (A1 B1 : Conv2) (M : ℕ),
      px H = D * A1 ∧ py H = D * B1 ∧
      ∀ i j : ℕ, M ≤ i + j →
        ∃ a b : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ i * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j =
          a * A1 + b * B1 := by
  intro D H
  let R : Conv2 := ∏ k : Fin r, P k
  let Romit : Fin r → Conv2 := fun k => ∏ j ∈ Finset.univ.erase k, P j
  let A1 : Conv2 := px u * R + u * ∑ k : Fin r, (e k : Conv2) * px (P k) * Romit k
  let B1 : Conv2 := py u * R + u * ∑ k : Fin r, (e k : Conv2) * py (P k) * Romit k
  have hDR : D * R = ∏ k : Fin r, P k ^ e k := by
    simp only [D, R, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (he k)]
  have hD_split : ∀ k : Fin r,
      P k ^ (e k - 1) * ∏ j ∈ Finset.univ.erase k, P j ^ e j = D * Romit k := by
    intro k
    have hprod_erase : ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        (∏ j ∈ Finset.univ.erase k, P j ^ (e j - 1)) * Romit k := by
      simp only [Romit, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_succ, Nat.sub_add_cancel (he j)]
    rw [hprod_erase, ← mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => P j ^ (e j - 1)) (Finset.mem_univ k)]
  have hpxH : px H = D * A1 := by
    change px (u * ∏ k : Fin r, P k ^ e k) = D * A1
    rw [px_mul, px_finset_prod, ← hDR]
    have hsum : ∑ k : Fin r, px (P k ^ e k) * ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        D * ∑ k : Fin r, (e k : Conv2) * px (P k) * Romit k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [px_pow]
      linear_combination ((e k : Conv2) * px (P k)) * hD_split k
    rw [hsum]; simp only [A1]; ring
  have hpyH : py H = D * B1 := by
    change py (u * ∏ k : Fin r, P k ^ e k) = D * B1
    rw [py_mul, py_finset_prod, ← hDR]
    have hsum : ∑ k : Fin r, py (P k ^ e k) * ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        D * ∑ k : Fin r, (e k : Conv2) * py (P k) * Romit k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [py_pow]
      linear_combination ((e k : Conv2) * py (P k)) * hD_split k
    rw [hsum]; simp only [B1]; ring
  have hcop : ∀ h : Conv2, Prime h → ¬ (h ∣ A1 ∧ h ∣ B1) := by
    intro h hh ⟨hA1, hB1⟩
    by_cases hex : ∃ k : Fin r, h ∣ P k
    · obtain ⟨k, hk⟩ := hex
      have hassoc : Associated h (P k) := by
        obtain ⟨v, hv⟩ := hk
        have hv_u : IsUnit v := (hP k).irreducible.isUnit_or_isUnit hv |>.resolve_left hh.not_isUnit
        obtain ⟨vu, rfl⟩ := hv_u
        exact ⟨vu, hv.symm⟩
      have hhR : h ∣ R := dvd_trans hk (Finset.dvd_prod_of_mem P (Finset.mem_univ k))
      have hh_other : ∀ j ∈ Finset.univ.erase k, h ∣ (e j : Conv2) * px (P j) * Romit j := by
        intro j hj
        have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ k⟩
        exact dvd_mul_of_dvd_right (dvd_trans hk (Finset.dvd_prod_of_mem P hkj)) _
      have hh_other_y : ∀ j ∈ Finset.univ.erase k, h ∣ (e j : Conv2) * py (P j) * Romit j := by
        intro j hj
        have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ k⟩
        exact dvd_mul_of_dvd_right (dvd_trans hk (Finset.dvd_prod_of_mem P hkj)) _
      have hterm_x : h ∣ u * ((e k : Conv2) * px (P k) * Romit k) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => (e j : Conv2) * px (P j) * Romit j) (Finset.mem_univ k)
        have hrest : h ∣ px u * R + u * ∑ j ∈ Finset.univ.erase k, (e j : Conv2) * px (P j) * Romit j :=
          dvd_add (dvd_mul_of_dvd_right hhR _) (dvd_mul_of_dvd_right (Finset.dvd_sum hh_other) _)
        have hsum_eq : A1 = (px u * R + u * ∑ j ∈ Finset.univ.erase k, (e j : Conv2) * px (P j) * Romit j) +
            u * ((e k : Conv2) * px (P k) * Romit k) := by
          simp only [A1]; rw [← hsplit]; ring
        rw [hsum_eq] at hA1
        exact (dvd_add_right hrest).mp hA1
      have hterm_y : h ∣ u * ((e k : Conv2) * py (P k) * Romit k) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => (e j : Conv2) * py (P j) * Romit j) (Finset.mem_univ k)
        have hrest : h ∣ py u * R + u * ∑ j ∈ Finset.univ.erase k, (e j : Conv2) * py (P j) * Romit j :=
          dvd_add (dvd_mul_of_dvd_right hhR _) (dvd_mul_of_dvd_right (Finset.dvd_sum hh_other_y) _)
        have hsum_eq : B1 = (py u * R + u * ∑ j ∈ Finset.univ.erase k, (e j : Conv2) * py (P j) * Romit j) +
            u * ((e k : Conv2) * py (P k) * Romit k) := by
          simp only [B1]; rw [← hsplit]; ring
        rw [hsum_eq] at hB1
        exact (dvd_add_right hrest).mp hB1
      have hnu : ¬ h ∣ u := fun hdu => hh.not_isUnit (isUnit_of_dvd_unit hdu hu)
      have hne_u : IsUnit (e k : Conv2) := by
        rw [isUnit_conv2_iff]
        have h0 : c2 ((e k : Conv2) : PS2) 0 0 = (e k : ℂ) := by
          change c2 ((e k : ℕ) : PS2) 0 0 = (e k : ℂ)
          have hC : ((e k : ℕ) : PS2) = C2 (e k : ℂ) := by
            simp only [C2, map_natCast]
          rw [hC, c2_C2]; simp
        rw [h0]
        exact Nat.cast_ne_zero.mpr (by have := he k; omega)
      have hnek : ¬ h ∣ (e k : Conv2) := fun hd => hh.not_isUnit (isUnit_of_dvd_unit hd hne_u)
      have hnRomit : ¬ h ∣ Romit k := by
        intro hd
        obtain ⟨j, hj, hhj⟩ := (hh.dvd_finsetProd_iff P).mp hd
        have hassoc_j : Associated h (P j) := by
          obtain ⟨v, hv⟩ := hhj
          have hv_u : IsUnit v := (hP j).irreducible.isUnit_or_isUnit hv |>.resolve_left hh.not_isUnit
          obtain ⟨vu, rfl⟩ := hv_u
          exact ⟨vu, hv.symm⟩
        exact (Finset.ne_of_mem_erase hj) (hP_nonassoc k j (hassoc.symm.trans hassoc_j)).symm
      have hpx_dvd : h ∣ px (P k) := by
        rcases hh.dvd_or_dvd hterm_x with h1 | h2
        · exact absurd h1 hnu
        · rcases hh.dvd_or_dvd h2 with h3 | h4
          · rcases hh.dvd_or_dvd h3 with h5 | h6
            · exact absurd h5 hnek
            · exact h6
          · exact absurd h4 hnRomit
      have hpy_dvd : h ∣ py (P k) := by
        rcases hh.dvd_or_dvd hterm_y with h1 | h2
        · exact absurd h1 hnu
        · rcases hh.dvd_or_dvd h2 with h3 | h4
          · rcases hh.dvd_or_dvd h3 with h5 | h6
            · exact absurd h5 hnek
            · exact h6
          · exact absurd h4 hnRomit
      exact not_dvd_px_and_py_self (hP k) ⟨hassoc.dvd_iff_dvd_left.mp hpx_dvd, hassoc.dvd_iff_dvd_left.mp hpy_dvd⟩
    · push Not at hex
      have hpx_H : h ∣ px H := by rw [hpxH]; exact dvd_mul_of_dvd_right hA1 D
      have hpy_H : h ∣ py H := by rw [hpyH]; exact dvd_mul_of_dvd_right hB1 D
      have hH0 : c2 H.1 0 0 = 0 := by
        let k0 : Fin r := ⟨0, hr⟩
        have hP0_0 : c2 (P k0).1 0 0 = 0 := by
          by_contra hne
          exact (hP k0).not_isUnit ((isUnit_conv2_iff (P k0)).mpr hne)
        have hPk0_dvd : P k0 ∣ H := by
          refine dvd_mul_of_dvd_right ?_ u
          have : P k0 ∣ P k0 ^ e k0 := dvd_pow_self (P k0) (by have := he k0; omega)
          exact dvd_trans this (Finset.dvd_prod_of_mem (fun k => P k ^ e k) (Finset.mem_univ k0))
        obtain ⟨q, hq⟩ := hPk0_dvd
        have h0 := congrArg (fun x : Conv2 => c2 x.1 0 0) hq
        change c2 H.1 0 0 = c2 ((P k0).1 * q.1) 0 0 at h0
        rw [h0, c2_mul]; simp [hP0_0]
      have hhH : h ∣ H := dvd_of_dvd_px_py hh hH0 hpx_H hpy_H
      have hnu : ¬ h ∣ u := fun hdu => hh.not_isUnit (isUnit_of_dvd_unit hdu hu)
      have hhprod : h ∣ ∏ k : Fin r, P k ^ e k := (hh.dvd_or_dvd hhH).resolve_left hnu
      obtain ⟨k, _, hhk⟩ := (hh.dvd_finsetProd_iff (fun k => P k ^ e k)).mp hhprod
      exact hex k (hh.dvd_of_dvd_pow hhk)
  obtain ⟨M, hM⟩ := exists_ideal_contains_pow_of_coprime hcop
  exact ⟨A1, B1, M, hpxH, hpyH, hM⟩

/-! ## Section 6: Formal Composition, Order Decomposition, Moser Vector Field, ODE Flow, and Inverse -/

/-- `f : PS2` vanishes to total order at least `m`: `c2 f i j = 0` for all `i + j < m`. -/
def HasOrderAtLeast (f : PS2) (m : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < m → c2 f i j = 0

lemma hasOrderAtLeast_zero_order (f : PS2) : HasOrderAtLeast f 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

lemma hasOrderAtLeast_zero_ps (m : ℕ) : HasOrderAtLeast 0 m :=
  fun _ _ _ => c2_zero _ _

lemma hasOrderAtLeast_mono {f : PS2} {m n : ℕ} (hmn : m ≤ n) (hf : HasOrderAtLeast f n) :
    HasOrderAtLeast f m :=
  fun i j hij => hf i j (lt_of_lt_of_le hij hmn)

lemma hasOrderAtLeast_add {f g : PS2} {m : ℕ} (hf : HasOrderAtLeast f m) (hg : HasOrderAtLeast g m) :
    HasOrderAtLeast (f + g) m :=
  fun i j hij => by rw [c2_add, hf i j hij, hg i j hij, add_zero]

lemma hasOrderAtLeast_neg {f : PS2} {m : ℕ} (hf : HasOrderAtLeast f m) :
    HasOrderAtLeast (-f) m :=
  fun i j hij => by rw [c2_neg, hf i j hij, neg_zero]

lemma hasOrderAtLeast_sub {f g : PS2} {m : ℕ} (hf : HasOrderAtLeast f m) (hg : HasOrderAtLeast g m) :
    HasOrderAtLeast (f - g) m :=
  fun i j hij => by rw [c2_sub, hf i j hij, hg i j hij, sub_zero]

lemma hasOrderAtLeast_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PS2) (m : ℕ)
    (hf : ∀ k ∈ s, HasOrderAtLeast (f k) m) : HasOrderAtLeast (∑ k ∈ s, f k) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero_ps m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasOrderAtLeast_add (hf a (Finset.mem_insert_self a s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma hasOrderAtLeast_mul {f g : PS2} {m n : ℕ} (hf : HasOrderAtLeast f m) (hg : HasOrderAtLeast g n) :
    HasOrderAtLeast (f * g) (m + n) := by
  intro i j hij
  rw [c2_mul]
  refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases h1 : a + b < m
  · rw [hf a b h1, zero_mul]
  · rw [hg (i - a) (j - b) (by omega), mul_zero]

lemma hasOrderAtLeast_one_iff (f : PS2) : HasOrderAtLeast f 1 ↔ c2 f 0 0 = 0 := by
  constructor
  · intro h; exact h 0 0 (by omega)
  · intro h i j hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj; exact h

lemma hasOrderAtLeast_pow {f : PS2} {m : ℕ} (hf : HasOrderAtLeast f m) (k : ℕ) :
    HasOrderAtLeast (f ^ k) (k * m) := by
  induction k with
  | zero => simpa using hasOrderAtLeast_zero_order 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasOrderAtLeast_mul ih hf

lemma hasOrderAtLeast_pxPS {f : PS2} {m : ℕ} (hf : HasOrderAtLeast f (m + 1)) :
    HasOrderAtLeast (pxPS f) m := by
  intro i j hij
  rw [c2_pxPS, hf (i + 1) j (by omega), mul_zero]

lemma hasOrderAtLeast_pyPS {f : PS2} {m : ℕ} (hf : HasOrderAtLeast f (m + 1)) :
    HasOrderAtLeast (pyPS f) m := by
  intro i j hij
  rw [c2_pyPS, hf i (j + 1) (by omega), mul_zero]

lemma c2_X2_pow (d i j : ℕ) : c2 (X2 ^ d) i j = if i = d ∧ j = 0 then 1 else 0 := by
  induction d generalizing i j with
  | zero =>
    simp only [pow_zero, c2_one]
  | succ k ih =>
    rw [pow_succ, c2_mul]
    rw [Finset.sum_eq_single 0]
    · by_cases hi : k ≤ i
      · rw [Finset.sum_eq_single k]
        · rw [ih k 0, if_pos ⟨rfl, rfl⟩, one_mul, Nat.sub_zero, c2_X2]
          by_cases h : i = k + 1 ∧ j = 0
          · rcases h with ⟨rfl, rfl⟩; simp
          · rw [if_neg h, if_neg]; omega
        · intro a _ ha; rw [ih a 0, if_neg (by omega), zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg (by omega)]
        refine Finset.sum_eq_zero fun a ha => ?_
        have : a < k := by have := Finset.mem_range.mp ha; omega
        rw [ih a 0, if_neg (by omega), zero_mul]
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ih a b, if_neg (by omega), zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

lemma c2_X2_pow_mul_Y2_pow (a b i j : ℕ) :
    c2 (X2 ^ a * Y2 ^ b) i j = if i = a ∧ j = b then 1 else 0 := by
  rw [c2_mul, Finset.sum_eq_single 0]
  · by_cases hia : a ≤ i
    · rw [Finset.sum_eq_single a]
      · rw [c2_X2_pow, if_pos ⟨rfl, rfl⟩, one_mul, Nat.sub_zero, c2_Y2_pow]
        by_cases h : i = a ∧ j = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [if_neg h, if_neg]; omega
      · intro p _ hp; rw [c2_X2_pow, if_neg (by omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun p hp => ?_
      have : p < a := by have := Finset.mem_range.mp hp; omega
      rw [c2_X2_pow, if_neg (by omega), zero_mul]
  · intro q _ hq
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [c2_X2_pow, if_neg (by omega), zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

/-- Ring hom `ℂ →+* PS2` embedding constants into `PS2`. -/
noncomputable def C2Hom : ℂ →+* PS2 :=
  PowerSeries.C.comp PowerSeries.C

lemma C2Hom_apply (c : ℂ) : C2Hom c = C2 c := rfl

lemma c2_C2_mul (c : ℂ) (f : PS2) (i j : ℕ) : c2 (C2 c * f) i j = c * c2 f i j := by
  rw [c2_mul, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [c2_C2]
    · intro a _ ha; simp [c2_C2, ha]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
  · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [c2_C2, hb]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

lemma c2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PS2) (i j : ℕ) :
    c2 (∑ k ∈ s, f k) i j = ∑ k ∈ s, c2 (f k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, c2_add, ih]

lemma c2_mul_congr_le {f₁ f₂ g₁ g₂ : PS2} {N : ℕ}
    (hf : ∀ a b, a + b ≤ N → c2 f₁ a b = c2 f₂ a b)
    (hg : ∀ a b, a + b ≤ N → c2 g₁ a b = c2 g₂ a b) :
    ∀ i j, i + j ≤ N → c2 (f₁ * g₁) i j = c2 (f₂ * g₂) i j := by
  intro i j hij
  rw [c2_mul, c2_mul]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [hf a b (by omega), hg (i - a) (j - b) (by omega)]

lemma c2_pow_congr_le {f₁ f₂ : PS2} {N : ℕ}
    (hf : ∀ a b, a + b ≤ N → c2 f₁ a b = c2 f₂ a b) (k : ℕ) :
    ∀ i j, i + j ≤ N → c2 (f₁ ^ k) i j = c2 (f₂ ^ k) i j := by
  induction k with
  | zero => intro i j _; rfl
  | succ k ih =>
    intro i j hij
    rw [pow_succ, pow_succ]
    exact c2_mul_congr_le ih hf i j hij

lemma c2_mul_congr_le_of_vanish {f₁ f₂ g₁ g₂ : PS2} {N : ℕ}
    (hf1 : c2 f₁ 0 0 = 0) (hf2 : c2 f₂ 0 0 = 0)
    (hg1 : c2 g₁ 0 0 = 0) (hg2 : c2 g₂ 0 0 = 0)
    (hf : ∀ a b, a + b < N → c2 f₁ a b = c2 f₂ a b)
    (hg : ∀ a b, a + b < N → c2 g₁ a b = c2 g₂ a b) :
    ∀ i j, i + j ≤ N → c2 (f₁ * g₁) i j = c2 (f₂ * g₂) i j := by
  intro i j hij
  rw [c2_mul, c2_mul]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩; rw [hf1, hf2, zero_mul, zero_mul]
  · by_cases h1 : a = i ∧ b = j
    · rcases h1 with ⟨rfl, rfl⟩; simp [hg1, hg2]
    · rw [hf a b (by omega), hg (i - a) (j - b) (by omega)]

/-- Formal composition of `f : PS2` with `(g1, g2) : PS2 × PS2` (intended when `g1(0,0) = g2(0,0) = 0`). -/
noncomputable def compPS (f g1 g2 : PS2) : PS2 :=
  mk2 fun i j =>
    ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
      c2 f a b * c2 (g1 ^ a * g2 ^ b) i j

@[simp] lemma c2_compPS (f g1 g2 : PS2) (i j : ℕ) :
    c2 (compPS f g1 g2) i j =
      ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        c2 f a b * c2 (g1 ^ a * g2 ^ b) i j := by
  simp [compPS]

lemma c2_compPS_eq_sum_of_le {f g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0)
    {N i j : ℕ} (hij : i + j ≤ N) :
    c2 (compPS f g1 g2) i j =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        c2 f a b * c2 (g1 ^ a * g2 ^ b) i j := by
  rw [c2_compPS]
  have hvan : ∀ a b, i + j < a + b → c2 (g1 ^ a * g2 ^ b) i j = 0 := by
    intro a b hab
    have hord : HasOrderAtLeast (g1 ^ a * g2 ^ b) (a + b) := by
      have h1 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g1).mpr hg1) a
      have h2 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g2).mpr hg2) b
      simpa using hasOrderAtLeast_mul h1 h2
    exact hord i j hab
  symm
  rw [← Finset.sum_subset (Finset.range_mono (by omega : i + j + 1 ≤ N + 1))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : i + j + 1 ≤ N + 1))]
    intro b _ hb
    have hgt : i + j < b := by rw [Finset.mem_range] at hb; omega
    rw [hvan a b (by omega), mul_zero]
  · intro a _ ha
    have hgt : i + j < a := by rw [Finset.mem_range] at ha; omega
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hvan a b (by omega), mul_zero]

lemma hasOrderAtLeast_compPS {f g1 g2 : PS2} {m : ℕ}
    (hf : HasOrderAtLeast f m) (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0) :
    HasOrderAtLeast (compPS f g1 g2) m := by
  intro i j hij
  rw [c2_compPS]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a + b < m
  · rw [hf a b hab, zero_mul]
  · have hord : HasOrderAtLeast (g1 ^ a * g2 ^ b) (a + b) := by
      have h1 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g1).mpr hg1) a
      have h2 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g2).mpr hg2) b
      simpa using hasOrderAtLeast_mul h1 h2
    rw [hord i j (by omega), mul_zero]

lemma c2_compPS_congr_lt {f g1 g2 h1 h2 : PS2} {N : ℕ}
    (hf : HasOrderAtLeast f 2)
    (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0)
    (hh1 : c2 h1 0 0 = 0) (hh2 : c2 h2 0 0 = 0)
    (heq1 : ∀ a b, a + b < N → c2 g1 a b = c2 h1 a b)
    (heq2 : ∀ a b, a + b < N → c2 g2 a b = c2 h2 a b) :
    ∀ i j, i + j ≤ N → c2 (compPS f g1 g2) i j = c2 (compPS f h1 h2) i j := by
  intro i j hij
  rw [c2_compPS, c2_compPS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a + b < 2
  · rw [hf a b hab, zero_mul, zero_mul]
  · congr 1
    have hpow1_lt : ∀ k p q, p + q < N → c2 (g1 ^ k) p q = c2 (h1 ^ k) p q := by
      intro k p q hpq
      cases N with
      | zero => omega
      | succ M =>
        exact c2_pow_congr_le (N := M) (fun x y hxy => heq1 x y (by omega)) k p q (by omega)
    have hpow2_lt : ∀ k p q, p + q < N → c2 (g2 ^ k) p q = c2 (h2 ^ k) p q := by
      intro k p q hpq
      cases N with
      | zero => omega
      | succ M =>
        exact c2_pow_congr_le (N := M) (fun x y hxy => heq2 x y (by omega)) k p q (by omega)
    have hpow_van : ∀ (x : PS2) (k : ℕ), c2 x 0 0 = 0 → 1 ≤ k → c2 (x ^ k) 0 0 = 0 := by
      intro x k hx hk
      have := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff x).mpr hx) k
      exact this 0 0 (by simp; omega)
    by_cases ha : 1 ≤ a
    · by_cases hb : 1 ≤ b
      · exact c2_mul_congr_le_of_vanish (hpow_van g1 a hg1 ha) (hpow_van h1 a hh1 ha)
          (hpow_van g2 b hg2 hb) (hpow_van h2 b hh2 hb)
          (hpow1_lt a) (hpow2_lt b) i j hij
      · have hb0 : b = 0 := by omega
        subst hb0; simp only [pow_zero, mul_one]
        have ha2 : 2 ≤ a := by omega
        have haeq : a = (a - 1) + 1 := by omega
        rw [haeq, pow_succ, pow_succ]
        exact c2_mul_congr_le_of_vanish (hpow_van g1 (a - 1) hg1 (by omega))
          (hpow_van h1 (a - 1) hh1 (by omega)) hg1 hh1
          (hpow1_lt (a - 1)) heq1 i j hij
    · have ha0 : a = 0 := by omega
      subst ha0; simp only [pow_zero, one_mul]
      have hb2 : 2 ≤ b := by omega
      have hbeq : b = (b - 1) + 1 := by omega
      rw [hbeq, pow_succ, pow_succ]
      exact c2_mul_congr_le_of_vanish (hpow_van g2 (b - 1) hg2 (by omega))
        (hpow_van h2 (b - 1) hh2 (by omega)) hg2 hh2
        (hpow2_lt (b - 1)) heq2 i j hij

/-- Evaluate `MvPolynomial (Fin 2) ℂ` at `(g1, g2) : PS2 × PS2`. -/
noncomputable def evalMvPS (g1 g2 : PS2) : MvPolynomial (Fin 2) ℂ →+* PS2 :=
  MvPolynomial.eval₂Hom C2Hom ![g1, g2]

lemma evalMvPS_C (g1 g2 : PS2) (c : ℂ) : evalMvPS g1 g2 (MvPolynomial.C c) = C2 c := by
  simp [evalMvPS, C2Hom, C2]

lemma evalMvPS_X0 (g1 g2 : PS2) : evalMvPS g1 g2 (MvPolynomial.X 0) = g1 := by
  simp [evalMvPS]

lemma evalMvPS_X1 (g1 g2 : PS2) : evalMvPS g1 g2 (MvPolynomial.X 1) = g2 := by
  simp [evalMvPS]

lemma evalMvPS_truncMv (N : ℕ) (f g1 g2 : PS2) :
    evalMvPS g1 g2 (truncMv N f) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        C2 (c2 f a b) * g1 ^ a * g2 ^ b := by
  unfold truncMv
  simp only [map_sum, map_mul, map_pow, evalMvPS_C, evalMvPS_X0, evalMvPS_X1]

lemma c2_evalMvPS_truncMv_eq_compPS {f g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0)
    {N i j : ℕ} (hij : i + j ≤ N) :
    c2 (evalMvPS g1 g2 (truncMv N f)) i j = c2 (compPS f g1 g2) i j := by
  rw [evalMvPS_truncMv, c2_compPS_eq_sum_of_le hg1 hg2 hij]
  rw [c2_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [c2_finset_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, c2_C2_mul]

lemma c2_evalMvPS_eq_of_coeff_eq {g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0)
    (P Q : MvPolynomial (Fin 2) ℂ) (N : ℕ)
    (hPQ : ∀ a b, a + b ≤ N →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) P =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Q)
    (i j : ℕ) (hij : i + j ≤ N) :
    c2 (evalMvPS g1 g2 P) i j = c2 (evalMvPS g1 g2 Q) i j := by
  suffices hzero : ∀ R : MvPolynomial (Fin 2) ℂ,
      (∀ a b, a + b ≤ N → MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) R = 0) →
      c2 (evalMvPS g1 g2 R) i j = 0 by
    have h := hzero (P - Q) (fun a b hab => by rw [MvPolynomial.coeff_sub, hPQ a b hab, sub_self])
    rw [map_sub, c2_sub] at h
    exact sub_eq_zero.mp h
  intro R hR
  rw [R.as_sum, map_sum, c2_finset_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdeq : d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by
    ext k; fin_cases k <;> simp
  have hmon : evalMvPS g1 g2 (MvPolynomial.monomial d (MvPolynomial.coeff d R)) =
      C2 (MvPolynomial.coeff d R) * (g1 ^ (d 0) * g2 ^ (d 1)) := by
    have hdecomp : MvPolynomial.monomial d (MvPolynomial.coeff d R) =
        MvPolynomial.C (MvPolynomial.coeff d R) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
      rw [C_mul_X0_pow_mul_X1_pow, ← hdeq]
    rw [hdecomp, map_mul, map_mul, map_pow, map_pow, evalMvPS_C, evalMvPS_X0, evalMvPS_X1, mul_assoc]
  rw [hmon, c2_C2_mul]
  by_cases hle : d 0 + d 1 ≤ N
  · have hc0 : MvPolynomial.coeff d R = 0 := by rw [hdeq]; exact hR (d 0) (d 1) hle
    rw [hc0, zero_mul]
  · have hord : HasOrderAtLeast (g1 ^ (d 0) * g2 ^ (d 1)) (d 0 + d 1) := by
      have h1 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g1).mpr hg1) (d 0)
      have h2 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff g2).mpr hg2) (d 1)
      simpa using hasOrderAtLeast_mul h1 h2
    rw [hord i j (by omega), mul_zero]

lemma compPS_add (f1 f2 g1 g2 : PS2) : compPS (f1 + f2) g1 g2 = compPS f1 g1 g2 + compPS f2 g1 g2 := by
  apply c2_ext; intro i j
  simp only [c2_compPS, c2_add, add_mul, Finset.sum_add_distrib]

lemma compPS_sub (f1 f2 g1 g2 : PS2) : compPS (f1 - f2) g1 g2 = compPS f1 g1 g2 - compPS f2 g1 g2 := by
  apply c2_ext; intro i j
  simp only [c2_compPS, c2_sub, sub_mul, Finset.sum_sub_distrib]

lemma compPS_zero (g1 g2 : PS2) : compPS 0 g1 g2 = 0 := by
  apply c2_ext; intro i j; simp

lemma compPS_C2 (c : ℂ) (g1 g2 : PS2) : compPS (C2 c) g1 g2 = C2 c := by
  apply c2_ext; intro i j
  rw [c2_compPS, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [c2_C2, c2_one]
    · intro b _ hb; simp [c2_C2, hb]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [c2_C2, ha]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma compPS_one (g1 g2 : PS2) : compPS 1 g1 g2 = 1 := by
  have : (1 : PS2) = C2 1 := by simp [C2]
  rw [this, compPS_C2]

lemma compPS_X2 {g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) : compPS X2 g1 g2 = g1 := by
  apply c2_ext; intro i j
  rw [c2_compPS]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [c2_X2, hg1]
  · rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp [c2_X2]
      · intro b _ hb; simp [c2_X2, hb]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [c2_X2, ha]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma compPS_Y2 {g1 g2 : PS2} (hg2 : c2 g2 0 0 = 0) : compPS Y2 g1 g2 = g2 := by
  apply c2_ext; intro i j
  rw [c2_compPS]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [c2_Y2, hg2]
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp [c2_Y2]
      · intro b _ hb; simp [c2_Y2, hb]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [c2_Y2, ha]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma compPS_id (f : PS2) : compPS f X2 Y2 = f := by
  apply c2_ext; intro i j
  rw [c2_compPS]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [c2_X2_pow_mul_Y2_pow]
    · intro b _ hb; simp [c2_X2_pow_mul_Y2_pow, hb.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [c2_X2_pow_mul_Y2_pow, ha.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma compPS_mul {f1 f2 g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0) :
    compPS (f1 * f2) g1 g2 = compPS f1 g1 g2 * compPS f2 g1 g2 := by
  apply c2_ext; intro i j
  let N := i + j
  have h1 : c2 (compPS (f1 * f2) g1 g2) i j = c2 (evalMvPS g1 g2 (truncMv N (f1 * f2))) i j :=
    (c2_evalMvPS_truncMv_eq_compPS hg1 hg2 (le_refl N)).symm
  have h2 : c2 (evalMvPS g1 g2 (truncMv N (f1 * f2))) i j =
      c2 (evalMvPS g1 g2 (truncMv N f1 * truncMv N f2)) i j := by
    refine c2_evalMvPS_eq_of_coeff_eq hg1 hg2 _ _ N (fun a b hab => ?_) i j (le_refl N)
    rw [coeff_truncMv, if_pos ⟨by omega, by omega⟩, coeff_mul_truncMv N a b hab]
  have h3 : c2 (evalMvPS g1 g2 (truncMv N f1 * truncMv N f2)) i j =
      c2 (evalMvPS g1 g2 (truncMv N f1) * evalMvPS g1 g2 (truncMv N f2)) i j := by
    rw [map_mul]
  have h4 : c2 (evalMvPS g1 g2 (truncMv N f1) * evalMvPS g1 g2 (truncMv N f2)) i j =
      c2 (compPS f1 g1 g2 * compPS f2 g1 g2) i j :=
    c2_mul_congr_le
      (fun a b hab => c2_evalMvPS_truncMv_eq_compPS hg1 hg2 hab)
      (fun a b hab => c2_evalMvPS_truncMv_eq_compPS hg1 hg2 hab) i j (le_refl N)
  rw [h1, h2, h3, h4]

lemma compPS_pow {f g1 g2 : PS2} (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0) (k : ℕ) :
    compPS (f ^ k) g1 g2 = (compPS f g1 g2) ^ k := by
  induction k with
  | zero => simp [compPS_one]
  | succ k ih => rw [pow_succ, pow_succ, compPS_mul hg1 hg2, ih]

lemma compPS_assoc {f g1 g2 h1 h2 : PS2}
    (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0)
    (hh1 : c2 h1 0 0 = 0) (hh2 : c2 h2 0 0 = 0) :
    compPS (compPS f g1 g2) h1 h2 = compPS f (compPS g1 h1 h2) (compPS g2 h1 h2) := by
  have hgh1 : c2 (compPS g1 h1 h2) 0 0 = 0 :=
    (hasOrderAtLeast_one_iff _).mp (hasOrderAtLeast_compPS ((hasOrderAtLeast_one_iff g1).mpr hg1) hh1 hh2)
  have hgh2 : c2 (compPS g2 h1 h2) 0 0 = 0 :=
    (hasOrderAtLeast_one_iff _).mp (hasOrderAtLeast_compPS ((hasOrderAtLeast_one_iff g2).mpr hg2) hh1 hh2)
  apply c2_ext; intro i j
  let N := i + j
  -- Rewrite LHS via evalMvPS h1 h2 (truncMv N (compPS f g1 g2))
  have hlhs1 : c2 (compPS (compPS f g1 g2) h1 h2) i j =
      c2 (evalMvPS h1 h2 (truncMv N (compPS f g1 g2))) i j :=
    (c2_evalMvPS_truncMv_eq_compPS hh1 hh2 (le_refl N)).symm
  -- Build polynomial P = eval₂Hom C ![truncMv N g1, truncMv N g2] (truncMv N f)
  let compPoly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![truncMv N g1, truncMv N g2] (truncMv N f)
  -- Show evalMvPS X2 Y2 P has coeff a b = MvPolynomial.coeff (a, b) P!
  have heval_id : ∀ Q : MvPolynomial (Fin 2) ℂ, ∀ a b,
      c2 (evalMvPS X2 Y2 Q) a b = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d c =>
      intro a b
      have hdeq : d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by ext k; fin_cases k <;> simp
      have hdecomp : MvPolynomial.monomial d c =
          MvPolynomial.C c * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
        rw [C_mul_X0_pow_mul_X1_pow, ← hdeq]
      rw [hdecomp, map_mul, map_mul, map_pow, map_pow, evalMvPS_C, evalMvPS_X0, evalMvPS_X1,
        mul_assoc, c2_C2_mul, ← hdecomp, MvPolynomial.coeff_monomial, c2_X2_pow_mul_Y2_pow]
      by_cases h : a = d 0 ∧ b = d 1
      · rw [if_pos h, mul_one, if_pos]
        ext k; fin_cases k <;> simp [h.1, h.2]
      · rw [if_neg h, mul_zero, if_neg]
        intro heq
        have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
        have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
        simp at h0 h1; exact h ⟨h0.symm, h1.symm⟩
    | add p q ihp ihq =>
      intro a b; rw [map_add, c2_add, MvPolynomial.coeff_add, ihp, ihq]
  -- Show evalMvPS h1 h2 (eval₂Hom C ![Q1, Q2] P) = evalMvPS (evalMvPS h1 h2 Q1) (evalMvPS h1 h2 Q2) P
  have heval_comp : ∀ (P Q1 Q2 : MvPolynomial (Fin 2) ℂ) (k1 k2 : PS2),
      evalMvPS k1 k2 (MvPolynomial.eval₂Hom MvPolynomial.C ![Q1, Q2] P) =
        evalMvPS (evalMvPS k1 k2 Q1) (evalMvPS k1 k2 Q2) P := by
    intro P Q1 Q2 k1 k2
    induction P using MvPolynomial.induction_on with
    | C c => simp [evalMvPS_C]
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p idx ih =>
      simp only [map_mul, ih]
      fin_cases idx <;> simp [evalMvPS_X0, evalMvPS_X1]
  -- Show compPoly agrees with truncMv N (compPS f g1 g2) on all a + b ≤ N!
  have hcompPoly_eq : ∀ a b, a + b ≤ N →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) (truncMv N (compPS f g1 g2)) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) compPoly := by
    intro a b hab
    rw [coeff_truncMv, if_pos ⟨by omega, by omega⟩, ← heval_id compPoly a b]
    change c2 (compPS f g1 g2) a b =
      c2 (evalMvPS X2 Y2 (MvPolynomial.eval₂Hom MvPolynomial.C ![truncMv N g1, truncMv N g2] (truncMv N f))) a b
    rw [heval_comp, evalMvPS_truncMv, c2_compPS_eq_sum_of_le hg1 hg2 hab, c2_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [c2_finset_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc, c2_C2_mul]
    congr 1
    have hg1_eq : ∀ x y, x + y ≤ N → c2 (evalMvPS X2 Y2 (truncMv N g1)) x y = c2 g1 x y := by
      intro x y hxy; rw [heval_id, coeff_truncMv, if_pos ⟨by omega, by omega⟩]
    have hg2_eq : ∀ x y, x + y ≤ N → c2 (evalMvPS X2 Y2 (truncMv N g2)) x y = c2 g2 x y := by
      intro x y hxy; rw [heval_id, coeff_truncMv, if_pos ⟨by omega, by omega⟩]
    exact (c2_mul_congr_le (c2_pow_congr_le hg1_eq p) (c2_pow_congr_le hg2_eq q) a b hab).symm
  -- Combine!
  rw [hlhs1, c2_evalMvPS_eq_of_coeff_eq hh1 hh2 _ _ N hcompPoly_eq i j (le_refl N)]
  change c2 (evalMvPS h1 h2 (MvPolynomial.eval₂Hom MvPolynomial.C ![truncMv N g1, truncMv N g2] (truncMv N f))) i j = _
  rw [heval_comp, evalMvPS_truncMv, c2_compPS_eq_sum_of_le hgh1 hgh2 (le_refl N), c2_finset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [c2_finset_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, c2_C2_mul]
  congr 1
  exact c2_mul_congr_le
    (c2_pow_congr_le (fun a b hab => c2_evalMvPS_truncMv_eq_compPS hh1 hh2 hab) p)
    (c2_pow_congr_le (fun a b hab => c2_evalMvPS_truncMv_eq_compPS hh1 hh2 hab) q) i j (le_refl N)

/-- Weighted `ℓ¹` norm bound for `g` vanishing at `(0, 0)`: `norm2 g ρ ρ ≤ 8 * C * ρ / r` for `0 < ρ ≤ r / 4`. -/
lemma norm2_le_of_vanish {g : PS2} {C r ρ : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r / 4)
    (hg0 : c2 g 0 0 = 0)
    (hb : ∀ i j, ‖c2 g i j‖ * r ^ (i + j) ≤ C) :
    Summable2 g ρ ρ ∧ norm2 g ρ ρ ≤ 8 * C * ρ / r := by
  have hρ_lt : ρ < r := by linarith
  have hsumm : Summable2 g ρ ρ := summable2_of_bound hC hr hρ hρ hρ_lt hρ_lt hb
  refine ⟨hsumm, ?_⟩
  have hq : 2 * ρ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
  have hterm : ∀ i j, ‖c2 g i j‖ * ρ ^ i * ρ ^ j ≤ (2 * C * ρ / r) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by
    intro i j
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; rw [hg0, norm_zero, zero_mul, zero_mul]; positivity
    · have hij : 1 ≤ i + j := by omega
      have h1 : ‖c2 g i j‖ * ρ ^ i * ρ ^ j =
          (‖c2 g i j‖ * r ^ (i + j)) * ((2 * ρ / r) ^ (i + j) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j)) := by
        rw [mul_assoc, ← pow_add, ← pow_add (1 / 2 : ℝ), ← mul_pow]
        have : 2 * ρ / r * (1 / 2 : ℝ) = ρ / r := by ring
        rw [this, div_pow]
        field_simp [hr.ne']
      rw [h1]
      have hpow_le : (2 * ρ / r) ^ (i + j) ≤ 2 * ρ / r := by
        have hpos : 0 ≤ 2 * ρ / r := by positivity
        have hle1 : 2 * ρ / r ≤ 1 := by linarith
        calc (2 * ρ / r) ^ (i + j) = (2 * ρ / r) ^ ((i + j - 1) + 1) := by rw [Nat.sub_add_cancel hij]
          _ = (2 * ρ / r) ^ (i + j - 1) * (2 * ρ / r) := pow_succ _ _
          _ ≤ 1 * (2 * ρ / r) := mul_le_mul_of_nonneg_right (pow_le_one₀ hpos hle1) hpos
          _ = 2 * ρ / r := one_mul _
      calc (‖c2 g i j‖ * r ^ (i + j)) * ((2 * ρ / r) ^ (i + j) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j))
          ≤ C * ((2 * ρ / r) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j)) := by
            gcongr; exact hb i j
        _ = (2 * C * ρ / r) * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) := by ring
  have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := fun K =>
    le_trans (summable_half_pow.sum_le_tsum (Finset.range K) (fun _ _ => by positivity))
      (le_of_eq tsum_half_pow)
  refine hsumm.tsum_le_of_sum_le fun S => ?_
  let M := S.sup Prod.fst + 1
  let N := S.sup Prod.snd + 1
  have hsub : S ⊆ Finset.range M ×ˢ Finset.range N := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
  calc ∑ p ∈ S, ‖c2 g p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2
      ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range N, ‖c2 g p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range N, (2 * C * ρ / r) * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) :=
        Finset.sum_le_sum fun p _ => hterm p.1 p.2
    _ = (2 * C * ρ / r) * ((∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i) * (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C * ρ / r) * (2 * 2) := by
        gcongr
        · exact hgeom M
        · exact hgeom N
    _ = 8 * C * ρ / r := by ring

lemma summable2_pow {g : PS2} {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hg : Summable2 g r1 r2) (k : ℕ) :
    Summable2 (g ^ k) r1 r2 ∧ norm2 (g ^ k) r1 r2 ≤ (norm2 g r1 r2) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : Summable2 (1 : PS2) r1 r2 := by
      refine summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp => ?_
      have hne : p ≠ (0, 0) := Finset.notMem_singleton.mp hp
      have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp [c2_one, hnot]
    refine ⟨h1, ?_⟩
    have hn1 : norm2 (1 : PS2) r1 r2 = 1 := by
      unfold norm2
      rw [tsum_eq_single (0, 0)]
      · simp [c2_one]
      · intro p hp
        have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [c2_one, hnot]
    rw [hn1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hs, hle⟩ := ih
    have hm := summable2_mul hr1 hr2 hs hg
    refine ⟨hm.1, le_trans hm.2 (mul_le_mul_of_nonneg_right hle (norm2_nonneg g hr1 hr2))⟩

lemma summable2_add {f g : PS2} {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hf : Summable2 f r1 r2) (hg : Summable2 g r1 r2) :
    Summable2 (f + g) r1 r2 ∧ norm2 (f + g) r1 r2 ≤ norm2 f r1 r2 + norm2 g r1 r2 := by
  have hle : ∀ p : ℕ × ℕ, ‖c2 (f + g) p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2 ≤
      ‖c2 f p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2 + ‖c2 g p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2 := by
    intro p
    rw [c2_add]
    have h1 := norm_add_le (c2 f p.1 p.2) (c2 g p.1 p.2)
    have h2 : 0 ≤ r1 ^ p.1 * r2 ^ p.2 := mul_nonneg (pow_nonneg hr1 _) (pow_nonneg hr2 _)
    calc ‖c2 f p.1 p.2 + c2 g p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2
        = ‖c2 f p.1 p.2 + c2 g p.1 p.2‖ * (r1 ^ p.1 * r2 ^ p.2) := by ring
      _ ≤ (‖c2 f p.1 p.2‖ + ‖c2 g p.1 p.2‖) * (r1 ^ p.1 * r2 ^ p.2) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hs : Summable2 (f + g) r1 r2 :=
    Summable.of_nonneg_of_le (fun p => by positivity) hle (hf.add hg)
  refine ⟨hs, ?_⟩
  unfold norm2
  calc ∑' p : ℕ × ℕ, ‖c2 (f + g) p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2
      ≤ ∑' p : ℕ × ℕ, (‖c2 f p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2 + ‖c2 g p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2) :=
        hs.tsum_le_tsum hle (hf.add hg)
    _ = (∑' p : ℕ × ℕ, ‖c2 f p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2) +
        (∑' p : ℕ × ℕ, ‖c2 g p.1 p.2‖ * r1 ^ p.1 * r2 ^ p.2) := hf.tsum_add hg

lemma coeff_mul_pow_le_norm2 {f : PS2} {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hf : Summable2 f r1 r2) (i j : ℕ) :
    ‖c2 f i j‖ * r1 ^ i * r2 ^ j ≤ norm2 f r1 r2 :=
  hf.le_tsum (i, j) fun _ _ => by positivity

lemma hasRadius2_compPS {f g1 g2 : PS2} (hf : HasRadius2 f) (hg1 : HasRadius2 g1) (hg2 : HasRadius2 g2)
    (hg10 : c2 g1 0 0 = 0) (hg20 : c2 g2 0 0 = 0) :
    HasRadius2 (compPS f g1 g2) := by
  obtain ⟨Cf, rf, hCf, hrf, hbf⟩ := hf
  obtain ⟨C1, r1, hC1, hr1, hb1⟩ := hg1
  obtain ⟨C2', r2, hC2, hr2, hb2⟩ := hg2
  let Cg := max C1 C2' + 1
  let rg := min r1 r2
  have hCg : 0 < Cg := by positivity
  have hrg : 0 < rg := lt_min hr1 hr2
  have hbg1 : ∀ i j, ‖c2 g1 i j‖ * rg ^ (i + j) ≤ Cg := fun i j =>
    calc ‖c2 g1 i j‖ * rg ^ (i + j) ≤ ‖c2 g1 i j‖ * r1 ^ (i + j) := by
          gcongr; exact min_le_left _ _
      _ ≤ C1 := hb1 i j
      _ ≤ Cg := by simp [Cg]; linarith [le_max_left C1 C2']
  have hbg2 : ∀ i j, ‖c2 g2 i j‖ * rg ^ (i + j) ≤ Cg := fun i j =>
    calc ‖c2 g2 i j‖ * rg ^ (i + j) ≤ ‖c2 g2 i j‖ * r2 ^ (i + j) := by
          gcongr; exact min_le_right _ _
      _ ≤ C2' := hb2 i j
      _ ≤ Cg := by simp [Cg]; linarith [le_max_right C1 C2']
  let ρ := min (rg / 4) (rf * rg / (16 * Cg))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ rg / 4 := min_le_left _ _
  have hρf : 8 * Cg * ρ / rg ≤ rf / 2 := by
    have hle : ρ ≤ rf * rg / (16 * Cg) := min_le_right _ _
    rw [div_le_iff₀ hrg]
    calc 8 * Cg * ρ ≤ 8 * Cg * (rf * rg / (16 * Cg)) := by gcongr
      _ = rf / 2 * rg := by field_simp [hCg.ne']; ring
  obtain ⟨hs1, hn1⟩ := norm2_le_of_vanish hCg.le hrg hρ hρr hg10 hbg1
  obtain ⟨hs2, hn2⟩ := norm2_le_of_vanish hCg.le hrg hρ hρr hg20 hbg2
  have hn1' : norm2 g1 ρ ρ ≤ rf / 2 := le_trans hn1 hρf
  have hn2' : norm2 g2 ρ ρ ≤ rf / 2 := le_trans hn2 hρf
  refine ⟨4 * Cf, ρ, by positivity, hρ, fun i j => ?_⟩
  rw [c2_compPS]
  have hsum_le : ‖∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
      c2 f a b * c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j) ≤
      ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        ‖c2 f a b‖ * (‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j)) := by
    calc _ ≤ (∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
              ‖c2 f a b * c2 (g1 ^ a * g2 ^ b) i j‖) * ρ ^ (i + j) := by
            gcongr
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ = ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
            ‖c2 f a b‖ * (‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [norm_mul, mul_assoc]
  refine le_trans hsum_le ?_
  have hterm : ∀ a b, ‖c2 f a b‖ * (‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j)) ≤
      Cf * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by
    intro a b
    obtain ⟨hsa, hna⟩ := summable2_pow hρ.le hρ.le hs1 a
    obtain ⟨hsb, hnb⟩ := summable2_pow hρ.le hρ.le hs2 b
    have hprod := summable2_mul hρ.le hρ.le hsa hsb
    have hcoeff : ‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j) ≤ (rf / 2) ^ (a + b) := by
      have h1 := coeff_mul_pow_le_norm2 hρ.le hρ.le hprod.1 i j
      rw [mul_assoc, ← pow_add] at h1
      calc ‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j)
          ≤ norm2 (g1 ^ a * g2 ^ b) ρ ρ := h1
        _ ≤ norm2 (g1 ^ a) ρ ρ * norm2 (g2 ^ b) ρ ρ := hprod.2
        _ ≤ (norm2 g1 ρ ρ) ^ a * (norm2 g2 ρ ρ) ^ b :=
            mul_le_mul hna hnb (norm2_nonneg _ hρ.le hρ.le) (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) a)
        _ ≤ (rf / 2) ^ a * (rf / 2) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn1' a)
              (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn2' b)
              (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) b) (by positivity)
        _ = (rf / 2) ^ (a + b) := (pow_add _ _ _).symm
    calc ‖c2 f a b‖ * (‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j))
        ≤ ‖c2 f a b‖ * (rf / 2) ^ (a + b) := mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
      _ = (‖c2 f a b‖ * rf ^ (a + b)) * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by
          rw [div_eq_mul_one_div, mul_pow, pow_add (1 / 2 : ℝ)]; ring
      _ ≤ Cf * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by gcongr; exact hbf a b
  have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := fun K =>
    le_trans (summable_half_pow.sum_le_tsum (Finset.range K) (fun _ _ => by positivity))
      (le_of_eq tsum_half_pow)
  calc ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        ‖c2 f a b‖ * (‖c2 (g1 ^ a * g2 ^ b) i j‖ * ρ ^ (i + j))
      ≤ ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          Cf * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = Cf * ((∑ a ∈ Finset.range (i + j + 1), (1 / 2 : ℝ) ^ a) *
              (∑ b ∈ Finset.range (i + j + 1), (1 / 2 : ℝ) ^ b)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ Cf * (2 * 2) := by
        gcongr
        · exact hgeom _
        · exact hgeom _
    _ = 4 * Cf := by ring

/-- Ring hom `Conv2 →+* Conv2` given by formal composition with `(g1, g2)` vanishing at `(0, 0)`. -/
noncomputable def comp2Hom (g1 g2 : Conv2) (hg1 : c2 g1.1 0 0 = 0) (hg2 : c2 g2.1 0 0 = 0) :
    Conv2 →+* Conv2 where
  toFun f := ⟨compPS f.1 g1.1 g2.1, hasRadius2_compPS f.2 g1.2 g2.2 hg1 hg2⟩
  map_one' := Subtype.ext (compPS_one g1.1 g2.1)
  map_mul' _ _ := Subtype.ext (compPS_mul hg1 hg2)
  map_zero' := Subtype.ext (compPS_zero g1.1 g2.1)
  map_add' f1 f2 := Subtype.ext (compPS_add f1.1 f2.1 g1.1 g2.1)

/-! ### Formal Chain Rule for `compPS` along a `C¹` family -/

lemma hasDerivAt_c2_mul {A B A' B' : ℝ → PS2} {t : ℝ}
    (hA : ∀ a b, HasDerivAt (fun u => c2 (A u) a b) (c2 (A' t) a b) t)
    (hB : ∀ a b, HasDerivAt (fun u => c2 (B u) a b) (c2 (B' t) a b) t)
    (i j : ℕ) :
    HasDerivAt (fun u => c2 (A u * B u) i j) (c2 (A' t * B t + A t * B' t) i j) t := by
  have heq : (fun u => c2 (A u * B u) i j) =
      fun u => ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
        c2 (A u) a b * c2 (B u) (i - a) (j - b) := by
    ext u; exact c2_mul (A u) (B u) i j
  rw [heq]
  have hderiv : HasDerivAt
      (fun u => ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
        c2 (A u) a b * c2 (B u) (i - a) (j - b))
      (∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
        (c2 (A' t) a b * c2 (B t) (i - a) (j - b) + c2 (A t) a b * c2 (B' t) (i - a) (j - b))) t :=
    HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun a _ => (hA a b).mul (hB (i - a) (j - b))
  refine hderiv.congr_deriv ?_
  rw [c2_add, c2_mul, c2_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_add_distrib

lemma hasDerivAt_c2_pow {A A' : ℝ → PS2} {t : ℝ}
    (hA : ∀ a b, HasDerivAt (fun u => c2 (A u) a b) (c2 (A' t) a b) t)
    (k i j : ℕ) :
    HasDerivAt (fun u => c2 (A u ^ k) i j)
      (c2 (C2 (k : ℂ) * (A t ^ (k - 1) * A' t)) i j) t := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    have h0 : C2 (0 : ℂ) = 0 := by simp [C2]
    rw [h0, zero_mul, c2_zero]
    exact hasDerivAt_const t (c2 1 i j)
  | succ k ih =>
    have h1 : (fun u => c2 (A u ^ (k + 1)) i j) = fun u => c2 (A u ^ k * A u) i j := by
      ext u; rw [pow_succ]
    rw [h1]
    let Dk : ℝ → PS2 := fun u => C2 (k : ℂ) * (A u ^ (k - 1) * A' u)
    have hmul := hasDerivAt_c2_mul (A := fun u => A u ^ k) (B := A) (A' := Dk) (B' := A') ih hA i j
    refine hmul.congr_deriv ?_
    cases k with
    | zero =>
      simp only [Dk, pow_zero, Nat.cast_zero, Nat.zero_add, Nat.sub_self, Nat.cast_one, one_mul]
      have h0 : C2 (0 : ℂ) = 0 := by simp [C2]
      have h1' : C2 (1 : ℂ) = 1 := by simp [C2]
      rw [h0, h1', zero_mul, zero_mul, zero_add, one_mul]
    | succ m =>
      simp only [Dk, Nat.succ_sub_one]
      have hcast : C2 (((m + 1 + 1 : ℕ) : ℂ)) = C2 ((m + 1 : ℕ) : ℂ) + 1 := by
        push_cast; simp [C2]
      rw [hcast]
      congr 1
      have hpow : A t ^ (m + 1) = A t ^ m * A t := pow_succ _ m
      rw [hpow]; ring

lemma hasDerivAt_c2_compPS_fixed {f : PS2} {ψ1 ψ2 ψ1' ψ2' : ℝ → PS2} {t : ℝ}
    (hψ1_0 : c2 (ψ1 t) 0 0 = 0) (hψ2_0 : c2 (ψ2 t) 0 0 = 0)
    (hψ1'_0 : c2 (ψ1' t) 0 0 = 0) (hψ2'_0 : c2 (ψ2' t) 0 0 = 0)
    (hψ1 : ∀ a b, HasDerivAt (fun u => c2 (ψ1 u) a b) (c2 (ψ1' t) a b) t)
    (hψ2 : ∀ a b, HasDerivAt (fun u => c2 (ψ2 u) a b) (c2 (ψ2' t) a b) t)
    (i j : ℕ) :
    HasDerivAt (fun u => c2 (compPS f (ψ1 u) (ψ2 u)) i j)
      (c2 (compPS (pxPS f) (ψ1 t) (ψ2 t) * ψ1' t + compPS (pyPS f) (ψ1 t) (ψ2 t) * ψ2' t) i j) t := by
  have heq : (fun u => c2 (compPS f (ψ1 u) (ψ2 u)) i j) =
      fun u => ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        c2 f a b * c2 (ψ1 u ^ a * ψ2 u ^ b) i j := by
    ext u; exact c2_compPS f (ψ1 u) (ψ2 u) i j
  rw [heq]
  have hterm : ∀ a b, HasDerivAt (fun u => c2 f a b * c2 (ψ1 u ^ a * ψ2 u ^ b) i j)
      (c2 f a b * c2 (C2 (a : ℂ) * (ψ1 t ^ (a - 1) * ψ1' t) * ψ2 t ^ b +
        ψ1 t ^ a * (C2 (b : ℂ) * (ψ2 t ^ (b - 1) * ψ2' t))) i j) t := fun a b =>
    (hasDerivAt_c2_mul
      (A := fun u => ψ1 u ^ a) (B := fun u => ψ2 u ^ b)
      (A' := fun u => C2 (a : ℂ) * (ψ1 u ^ (a - 1) * ψ1' u))
      (B' := fun u => C2 (b : ℂ) * (ψ2 u ^ (b - 1) * ψ2' u))
      (hasDerivAt_c2_pow hψ1 a) (hasDerivAt_c2_pow hψ2 b) i j).const_mul (c2 f a b)
  have hderiv := HasDerivAt.fun_sum (u := Finset.range (i + j + 1)) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.range (i + j + 1)) fun b _ => hterm a b
  refine hderiv.congr_deriv ?_
  -- Helper to swap 4 nested finite sums
  have hswap4 : ∀ (s1 s2 s3 s4 : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ),
      (∑ x ∈ s1, ∑ y ∈ s2, ∑ z ∈ s3, ∑ w ∈ s4, F x y z w) =
      (∑ z ∈ s3, ∑ w ∈ s4, ∑ x ∈ s1, ∑ y ∈ s2, F x y z w) := by
    intro s1 s2 s3 s4 F
    calc ∑ x ∈ s1, ∑ y ∈ s2, ∑ z ∈ s3, ∑ w ∈ s4, F x y z w
        = ∑ x ∈ s1, ∑ z ∈ s3, ∑ y ∈ s2, ∑ w ∈ s4, F x y z w :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z ∈ s3, ∑ x ∈ s1, ∑ y ∈ s2, ∑ w ∈ s4, F x y z w := Finset.sum_comm
      _ = ∑ z ∈ s3, ∑ x ∈ s1, ∑ w ∈ s4, ∑ y ∈ s2, F x y z w :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z ∈ s3, ∑ w ∈ s4, ∑ x ∈ s1, ∑ y ∈ s2, F x y z w :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
  -- Expand RHS: c2 (compPS (pxPS f) * ψ1' + compPS (pyPS f) * ψ2') i j
  have hprod_expand : ∀ (g h : PS2),
      c2 (compPS g (ψ1 t) (ψ2 t) * h) i j =
        ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          c2 g a b * c2 (ψ1 t ^ a * ψ2 t ^ b * h) i j := by
    intro g h
    rw [c2_mul]
    have hinner : ∀ q ∈ Finset.range (j + 1), ∀ p ∈ Finset.range (i + 1),
        c2 (compPS g (ψ1 t) (ψ2 t)) p q * c2 h (i - p) (j - q) =
        ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          c2 g a b * (c2 (ψ1 t ^ a * ψ2 t ^ b) p q * c2 h (i - p) (j - q)) := by
      intro q hq p hp
      have hp' : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hq' : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [c2_compPS_eq_sum_of_le hψ1_0 hψ2_0 (by omega : p + q ≤ i + j), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    calc ∑ q ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (i + 1),
          c2 (compPS g (ψ1 t) (ψ2 t)) p q * c2 h (i - p) (j - q)
        = ∑ q ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (i + 1),
          ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
            c2 g a b * (c2 (ψ1 t ^ a * ψ2 t ^ b) p q * c2 h (i - p) (j - q)) :=
          Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => hinner q hq p hp
      _ = ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          ∑ q ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (i + 1),
            c2 g a b * (c2 (ψ1 t ^ a * ψ2 t ^ b) p q * c2 h (i - p) (j - q)) :=
          hswap4 _ _ _ _ _
      _ = ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          c2 g a b * c2 (ψ1 t ^ a * ψ2 t ^ b * h) i j := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [c2_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  rw [c2_add, hprod_expand (pxPS f) (ψ1' t), hprod_expand (pyPS f) (ψ2' t)]
  -- Split LHS sum into x-part and y-part
  have hlhs_split :
      (∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        c2 f a b * c2 (C2 (a : ℂ) * (ψ1 t ^ (a - 1) * ψ1' t) * ψ2 t ^ b +
          ψ1 t ^ a * (C2 (b : ℂ) * (ψ2 t ^ (b - 1) * ψ2' t))) i j) =
      (∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        (a : ℂ) * c2 f a b * c2 (ψ1 t ^ (a - 1) * ψ2 t ^ b * ψ1' t) i j) +
      (∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
        (b : ℂ) * c2 f a b * c2 (ψ1 t ^ a * ψ2 t ^ (b - 1) * ψ2' t) i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : C2 (a : ℂ) * (ψ1 t ^ (a - 1) * ψ1' t) * ψ2 t ^ b =
        C2 (a : ℂ) * (ψ1 t ^ (a - 1) * ψ2 t ^ b * ψ1' t) := by ring
    have h2 : ψ1 t ^ a * (C2 (b : ℂ) * (ψ2 t ^ (b - 1) * ψ2' t)) =
        C2 (b : ℂ) * (ψ1 t ^ a * ψ2 t ^ (b - 1) * ψ2' t) := by ring
    rw [h1, h2, c2_add, c2_C2_mul, c2_C2_mul]; ring
  rw [hlhs_split]
  congr 1
  · -- x-part: drop a = 0 on LHS, drop a = i + j on RHS (since ψ1^(i+j) * ψ1' has order ≥ i + j + 1!)
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_range_succ]
    have htop0 : ∑ b ∈ Finset.range (i + j + 1),
        c2 (pxPS f) (i + j) b * c2 (ψ1 t ^ (i + j) * ψ2 t ^ b * ψ1' t) i j = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hord1 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff _).mpr hψ1_0) (i + j)
      have hord2 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff _).mpr hψ2_0) b
      have hord3 := (hasOrderAtLeast_one_iff _).mpr hψ1'_0
      have hord := hasOrderAtLeast_mul (hasOrderAtLeast_mul hord1 hord2) hord3
      rw [hord i j (by simp), mul_zero]
    rw [htop0, add_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Nat.succ_sub_one, c2_pxPS]
  · -- y-part: drop b = 0 on LHS, drop b = i + j on RHS
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    have htop0 : c2 (pyPS f) a (i + j) * c2 (ψ1 t ^ a * ψ2 t ^ (i + j) * ψ2' t) i j = 0 := by
      have hord1 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff _).mpr hψ1_0) a
      have hord2 := hasOrderAtLeast_pow ((hasOrderAtLeast_one_iff _).mpr hψ2_0) (i + j)
      have hord3 := (hasOrderAtLeast_one_iff _).mpr hψ2'_0
      have hord := hasOrderAtLeast_mul (hasOrderAtLeast_mul hord1 hord2) hord3
      rw [hord i j (by simp), mul_zero]
    rw [htop0, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Nat.succ_sub_one, c2_pyPS]

/-- **Formal Chain Rule for linear homotopy `F u = F0 + u * (F1 - F0)` composed with `(ψ1 u, ψ2 u)`**. -/
lemma hasDerivAt_c2_compPS_homotopy {F0 F1 : PS2} {ψ1 ψ2 ψ1' ψ2' : ℝ → PS2} {t : ℝ}
    (hψ1_0 : c2 (ψ1 t) 0 0 = 0) (hψ2_0 : c2 (ψ2 t) 0 0 = 0)
    (hψ1'_0 : c2 (ψ1' t) 0 0 = 0) (hψ2'_0 : c2 (ψ2' t) 0 0 = 0)
    (hψ1 : ∀ a b, HasDerivAt (fun u => c2 (ψ1 u) a b) (c2 (ψ1' t) a b) t)
    (hψ2 : ∀ a b, HasDerivAt (fun u => c2 (ψ2 u) a b) (c2 (ψ2' t) a b) t)
    (i j : ℕ) :
    let Ft (u : ℝ) : PS2 := F0 + C2 (u : ℂ) * (F1 - F0)
    HasDerivAt (fun u => c2 (compPS (Ft u) (ψ1 u) (ψ2 u)) i j)
      (c2 (compPS (F1 - F0) (ψ1 t) (ψ2 t) +
        compPS (pxPS (Ft t)) (ψ1 t) (ψ2 t) * ψ1' t +
        compPS (pyPS (Ft t)) (ψ1 t) (ψ2 t) * ψ2' t) i j) t := by
  intro Ft
  have hcomp_eq : ∀ u : ℝ,
      c2 (compPS (Ft u) (ψ1 u) (ψ2 u)) i j =
        c2 (compPS F0 (ψ1 u) (ψ2 u)) i j + (u : ℂ) * c2 (compPS (F1 - F0) (ψ1 u) (ψ2 u)) i j := by
    intro u
    have hF : compPS (Ft u) (ψ1 u) (ψ2 u) =
        compPS F0 (ψ1 u) (ψ2 u) + C2 (u : ℂ) * compPS (F1 - F0) (ψ1 u) (ψ2 u) := by
      simp only [Ft, compPS_add]
      congr 1
      apply c2_ext; intro p q
      rw [c2_compPS, c2_C2_mul, c2_compPS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [c2_C2_mul, mul_assoc]
    rw [hF, c2_add, c2_C2_mul]
  have hfun : (fun u => c2 (compPS (Ft u) (ψ1 u) (ψ2 u)) i j) =
      fun u => c2 (compPS F0 (ψ1 u) (ψ2 u)) i j + (u : ℂ) * c2 (compPS (F1 - F0) (ψ1 u) (ψ2 u)) i j :=
    funext hcomp_eq
  rw [hfun]
  have hd0 := hasDerivAt_c2_compPS_fixed (f := F0) hψ1_0 hψ2_0 hψ1'_0 hψ2'_0 hψ1 hψ2 i j
  have hd1 := hasDerivAt_c2_compPS_fixed (f := F1 - F0) hψ1_0 hψ2_0 hψ1'_0 hψ2'_0 hψ1 hψ2 i j
  have hdu : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have htot := hd0.add (hdu.mul hd1)
  refine htot.congr_deriv ?_
  have hpxF : pxPS (Ft t) = pxPS F0 + C2 (t : ℂ) * pxPS (F1 - F0) := by
    apply c2_ext; intro p q
    simp only [Ft, c2_pxPS, c2_add, c2_C2_mul]; ring
  have hpyF : pyPS (Ft t) = pyPS F0 + C2 (t : ℂ) * pyPS (F1 - F0) := by
    apply c2_ext; intro p q
    simp only [Ft, c2_pyPS, c2_add, c2_C2_mul]; ring
  have hcomp_C2_mul : ∀ (c : ℂ) (g : PS2),
      compPS (C2 c * g) (ψ1 t) (ψ2 t) = C2 c * compPS g (ψ1 t) (ψ2 t) := by
    intro c g; apply c2_ext; intro p q
    rw [c2_compPS, c2_C2_mul, c2_compPS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [c2_C2_mul, mul_assoc]
  rw [hpxF, hpyF, compPS_add, compPS_add, hcomp_C2_mul, hcomp_C2_mul]
  have halg : compPS (F1 - F0) (ψ1 t) (ψ2 t) +
      (compPS (pxPS F0) (ψ1 t) (ψ2 t) + C2 (t : ℂ) * compPS (pxPS (F1 - F0)) (ψ1 t) (ψ2 t)) * ψ1' t +
      (compPS (pyPS F0) (ψ1 t) (ψ2 t) + C2 (t : ℂ) * compPS (pyPS (F1 - F0)) (ψ1 t) (ψ2 t)) * ψ2' t =
      (compPS (pxPS F0) (ψ1 t) (ψ2 t) * ψ1' t + compPS (pyPS F0) (ψ1 t) (ψ2 t) * ψ2' t) +
      (compPS (F1 - F0) (ψ1 t) (ψ2 t) +
        C2 (t : ℂ) * (compPS (pxPS (F1 - F0)) (ψ1 t) (ψ2 t) * ψ1' t +
          compPS (pyPS (F1 - F0)) (ψ1 t) (ψ2 t) * ψ2' t)) := by ring
  simp only [halg, c2_add, c2_C2_mul, one_mul]

/-! ### Order Decomposition (`decompose_high_order`) -/

/-- Any `h : Conv2` with `HasOrderAtLeast h.1 (M + 2)` decomposes as
`h = ∑ a : Fin (M + 1), q a * X2^a * Y2^(M - a)` where each `q a : Conv2` has `HasOrderAtLeast (q a).1 2`. -/
lemma decompose_high_order (M : ℕ) {h : Conv2} (hh : HasOrderAtLeast h.1 (M + 2)) :
    ∃ q : Fin (M + 1) → Conv2,
      (∀ a : Fin (M + 1), HasOrderAtLeast (q a).1 2) ∧
      h = ∑ a : Fin (M + 1), q a * (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 *
            (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M - a.1) := by
  let qPS : Fin (M + 1) → PS2 := fun a =>
    if a.1 < M then
      mk2 fun i j => if i = 0 then c2 h.1 a.1 (j + (M - a.1)) else 0
    else
      mk2 fun i j => c2 h.1 (i + M) j
  have hq_rad : ∀ a : Fin (M + 1), HasRadius2 (qPS a) := by
    intro a
    obtain ⟨C, r, hC, hr, hb⟩ := h.2
    refine ⟨C / r ^ M, r, by positivity, hr, fun i j => ?_⟩
    simp only [qPS]
    split_ifs with hlt
    · simp only [c2_mk2]
      split_ifs with hi0
      · subst hi0
        rw [le_div_iff₀ (pow_pos hr M)]
        have hexp : 0 + j + M = a.1 + (j + (M - a.1)) := by omega
        calc ‖c2 h.1 a.1 (j + (M - a.1))‖ * r ^ (0 + j) * r ^ M
            = ‖c2 h.1 a.1 (j + (M - a.1))‖ * r ^ (a.1 + (j + (M - a.1))) := by
              rw [mul_assoc, ← pow_add, hexp]
          _ ≤ C := hb _ _
      · rw [norm_zero, zero_mul]; positivity
    · simp only [c2_mk2]
      rw [le_div_iff₀ (pow_pos hr M)]
      have hexp : i + j + M = (i + M) + j := by omega
      calc ‖c2 h.1 (i + M) j‖ * r ^ (i + j) * r ^ M
          = ‖c2 h.1 (i + M) j‖ * r ^ ((i + M) + j) := by rw [mul_assoc, ← pow_add, hexp]
        _ ≤ C := hb _ _
  let q : Fin (M + 1) → Conv2 := fun a => ⟨qPS a, hq_rad a⟩
  have hq_ord : ∀ a : Fin (M + 1), HasOrderAtLeast (q a).1 2 := by
    intro a i j hij
    change c2 (qPS a) i j = 0
    simp only [qPS]
    split_ifs with hlt
    · simp only [c2_mk2]
      split_ifs with hi0
      · exact hh a.1 (j + (M - a.1)) (by omega)
      · rfl
    · simp only [c2_mk2]
      exact hh (i + M) j (by omega)
  refine ⟨q, hq_ord, ?_⟩
  apply Subtype.ext; apply c2_ext; intro i j
  have hcoe : (∑ a : Fin (M + 1), q a * (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 *
      (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M - a.1)).1 =
      ∑ a : Fin (M + 1), qPS a * (X2 ^ a.1 * Y2 ^ (M - a.1)) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (q a).1 * X2 ^ a.1 * Y2 ^ (M - a.1) = qPS a * (X2 ^ a.1 * Y2 ^ (M - a.1))
    rw [mul_assoc]
  rw [hcoe, c2_finset_sum]
  -- Evaluate c2 (f * (X2^k * Y2^l)) i j = if k ≤ i ∧ l ≤ j then c2 f (i - k) (j - l) else 0
  have hmul_mon : ∀ (f : PS2) (k l : ℕ),
      c2 (f * (X2 ^ k * Y2 ^ l)) i j = if k ≤ i ∧ l ≤ j then c2 f (i - k) (j - l) else 0 := by
    intro f k l
    rw [c2_mul]
    by_cases hkl : k ≤ i ∧ l ≤ j
    · rw [if_pos hkl, Finset.sum_eq_single (j - l)]
      · rw [Finset.sum_eq_single (i - k)]
        · rw [c2_X2_pow_mul_Y2_pow, if_pos ⟨by omega, by omega⟩, mul_one]
        · intro a ha hne
          have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [c2_X2_pow_mul_Y2_pow, if_neg (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro b hb hne
        have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        refine Finset.sum_eq_zero fun a _ => by rw [c2_X2_pow_mul_Y2_pow, if_neg (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hkl]
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
      have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [c2_X2_pow_mul_Y2_pow, if_neg (by omega), mul_zero]
  by_cases hiM : i < M
  · let a0 : Fin (M + 1) := ⟨i, by omega⟩
    rw [Finset.sum_eq_single a0]
    · rw [hmul_mon]
      by_cases hj : M - i ≤ j
      · rw [if_pos ⟨le_refl i, hj⟩]
        simp only [qPS, a0, hiM, ↓reduceIte, c2_mk2, Nat.sub_self, Nat.sub_add_cancel hj]
      · rw [if_neg (by omega)]
        exact hh i j (by omega)
    · intro a _ ha
      rw [hmul_mon]
      split_ifs with hle
      · simp only [qPS]
        split_ifs with haM
        · simp only [c2_mk2]
          rw [if_neg]
          intro hsub0; apply ha; ext; simp only [a0]; omega
        · omega
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ a0) hnot
  · let aM : Fin (M + 1) := ⟨M, by omega⟩
    rw [Finset.sum_eq_single aM]
    · rw [hmul_mon, if_pos ⟨by omega, by simp [aM]⟩]
      simp only [qPS, aM, lt_irrefl, ↓reduceIte, c2_mk2, Nat.sub_self, Nat.sub_zero,
        Nat.sub_add_cancel (Nat.not_lt.mp hiM)]
    · intro a _ ha
      rw [hmul_mon]
      split_ifs with hle
      · have haM : a.1 < M := by have := a.2; have : a.1 ≠ M := fun h => ha (Fin.ext h); omega
        simp only [qPS, haM, ↓reduceIte, c2_mk2]
        rw [if_neg]; omega
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ aM) hnot

/-! ### Section 6c: Polynomial Matrix Inversion & Moser Vector Field -/

/-- Helper bound: for `0 ≤ q ≤ 1/2`, `∑_{a,b < K, a+b ≥ 2} q^(a+b) ≤ 9 * q^2`. -/
private lemma sum_pow_ge_two_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (K : ℕ) :
    ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if 2 ≤ a + b then q ^ (a + b) else 0) ≤
      9 * q ^ 2 := by
  have hgeom_q : ∀ N : ℕ, ∑ k ∈ Finset.range N, q ^ k ≤ 2 := fun N =>
    calc ∑ k ∈ Finset.range N, q ^ k
        ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hq0 hq k
      _ ≤ 2 := le_trans (summable_half_pow.sum_le_tsum (Finset.range N) (fun _ _ => by positivity))
          (le_of_eq tsum_half_pow)
  have htail : ∑ k ∈ Finset.range K, (if 2 ≤ k then q ^ k else 0) ≤ 2 * q ^ 2 := by
    cases K with
    | zero => simp; positivity
    | succ K1 =>
      rw [Finset.sum_range_succ']
      rw [if_neg (by omega : ¬ (2 ≤ 0)), add_zero]
      cases K1 with
      | zero => simp; positivity
      | succ K2 =>
        rw [Finset.sum_range_succ']
        have h1 : ¬ (2 ≤ 0 + 1) := by omega
        rw [if_neg h1, add_zero]
        have hrew : ∑ k ∈ Finset.range K2, (if 2 ≤ k + 1 + 1 then q ^ (k + 1 + 1) else 0) =
            q ^ 2 * ∑ k ∈ Finset.range K2, q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [if_pos (by omega), pow_add]; ring
        rw [hrew]
        calc q ^ 2 * ∑ k ∈ Finset.range K2, q ^ k ≤ q ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left (hgeom_q K2) (sq_nonneg q)
          _ = 2 * q ^ 2 := mul_comm _ _
  have hpt : ∀ a b : ℕ, (if 2 ≤ a + b then q ^ (a + b) else 0) ≤
      (if 2 ≤ a then q ^ a else 0) * q ^ b + q ^ a * (if 2 ≤ b then q ^ b else 0) +
      (if a = 1 ∧ b = 1 then q ^ 2 else 0) := by
    intro a b
    by_cases hab : 2 ≤ a + b
    · rw [if_pos hab]
      by_cases ha : 2 ≤ a
      · rw [if_pos ha, ← pow_add]
        have h1 : 0 ≤ q ^ a * (if 2 ≤ b then q ^ b else 0) := by split_ifs <;> positivity
        have h2 : 0 ≤ (if a = 1 ∧ b = 1 then q ^ 2 else 0) := by split_ifs <;> positivity
        linarith
      · by_cases hb : 2 ≤ b
        · rw [if_pos hb, ← pow_add]
          have h1 : 0 ≤ (if 2 ≤ a then q ^ a else 0) * q ^ b := by rw [if_neg ha, zero_mul]
          have h2 : 0 ≤ (if a = 1 ∧ b = 1 then q ^ 2 else 0) := by split_ifs <;> positivity
          linarith
        · have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          subst ha1; subst hb1
          simp only [Nat.reduceAdd, Nat.not_ofNat_le_one, ↓reduceIte, zero_mul, mul_zero,
            and_self, zero_add, le_refl]
    · rw [if_neg hab]
      have h1 : 0 ≤ (if 2 ≤ a then q ^ a else 0) * q ^ b := by split_ifs <;> positivity
      have h2 : 0 ≤ q ^ a * (if 2 ≤ b then q ^ b else 0) := by split_ifs <;> positivity
      have h3 : 0 ≤ (if a = 1 ∧ b = 1 then q ^ 2 else 0) := by split_ifs <;> positivity
      linarith
  have h11 : ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if a = 1 ∧ b = 1 then q ^ 2 else 0) ≤ q ^ 2 := by
    by_cases hK : 1 < K
    · rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp [hb]
        · intro hnot; exact absurd (Finset.mem_range.mpr hK) hnot
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hnot; exact absurd (Finset.mem_range.mpr hK) hnot
    · have h0 : ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if a = 1 ∧ b = 1 then q ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
        have : a < 1 := by have := Finset.mem_range.mp ha; omega
        rw [if_neg (by omega)]
      rw [h0]; positivity
  calc ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if 2 ≤ a + b then q ^ (a + b) else 0)
      ≤ ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
          ((if 2 ≤ a then q ^ a else 0) * q ^ b + q ^ a * (if 2 ≤ b then q ^ b else 0) +
            (if a = 1 ∧ b = 1 then q ^ 2 else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if 2 ≤ a then q ^ a else 0) * q ^ b) +
        (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, q ^ a * (if 2 ≤ b then q ^ b else 0)) +
        (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if a = 1 ∧ b = 1 then q ^ 2 else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ a ∈ Finset.range K, (if 2 ≤ a then q ^ a else 0)) * (∑ b ∈ Finset.range K, q ^ b) +
        (∑ a ∈ Finset.range K, q ^ a) * (∑ b ∈ Finset.range K, (if 2 ≤ b then q ^ b else 0)) +
        (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if a = 1 ∧ b = 1 then q ^ 2 else 0)) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    _ ≤ (2 * q ^ 2) * 2 + 2 * (2 * q ^ 2) + q ^ 2 := by
        have hnon1 : 0 ≤ ∑ a ∈ Finset.range K, (if 2 ≤ a then q ^ a else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hnon2 : 0 ≤ ∑ b ∈ Finset.range K, q ^ b :=
          Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _
        have hmul1 : (∑ a ∈ Finset.range K, (if 2 ≤ a then q ^ a else 0)) * (∑ b ∈ Finset.range K, q ^ b) ≤
            (2 * q ^ 2) * 2 := mul_le_mul htail (hgeom_q K) hnon2 (by positivity)
        have hmul2 : (∑ a ∈ Finset.range K, q ^ a) * (∑ b ∈ Finset.range K, (if 2 ≤ b then q ^ b else 0)) ≤
            2 * (2 * q ^ 2) := mul_le_mul (hgeom_q K) htail hnon1 (by positivity)
        linarith
    _ = 9 * q ^ 2 := by ring

private lemma norm2_half_radius {f : PS2} {Cf rf R : ℝ}
    (hCf : 0 ≤ Cf) (hrf : 0 < rf) (hR : 0 < R) (hRrf : R ≤ rf / 2)
    (hbf : ∀ i j, ‖c2 f i j‖ * rf ^ (i + j) ≤ Cf) :
    Summable2 f R R ∧ norm2 f R R ≤ 4 * Cf := by
  have hsumm : Summable2 f R R := summable2_of_bound hCf hrf hR hR (by linarith) (by linarith) hbf
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun S => ?_⟩
  let K1 := S.sup Prod.fst + 1
  let K2 := S.sup Prod.snd + 1
  have hsub : S ⊆ Finset.range K1 ×ˢ Finset.range K2 := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
  have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := fun K =>
    le_trans (summable_half_pow.sum_le_tsum _ fun _ _ => by positivity) (le_of_eq tsum_half_pow)
  calc ∑ p ∈ S, ‖c2 f p.1 p.2‖ * R ^ p.1 * R ^ p.2
      ≤ ∑ p ∈ Finset.range K1 ×ˢ Finset.range K2, ‖c2 f p.1 p.2‖ * R ^ p.1 * R ^ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ Finset.range K1 ×ˢ Finset.range K2, Cf * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc ‖c2 f p.1 p.2‖ * R ^ p.1 * R ^ p.2
            = ‖c2 f p.1 p.2‖ * R ^ (p.1 + p.2) := by rw [mul_assoc, ← pow_add]
          _ ≤ ‖c2 f p.1 p.2‖ * (rf / 2) ^ (p.1 + p.2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRrf _) (norm_nonneg _)
          _ = (‖c2 f p.1 p.2‖ * rf ^ (p.1 + p.2)) * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
              rw [div_eq_mul_one_div, mul_pow, pow_add (1 / 2 : ℝ)]; ring
          _ ≤ Cf * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by gcongr; exact hbf p.1 p.2
    _ = Cf * ((∑ i ∈ Finset.range K1, (1 / 2 : ℝ) ^ i) * (∑ j ∈ Finset.range K2, (1 / 2 : ℝ) ^ j)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ Cf * (2 * 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hgeom K1) (hgeom K2) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) hCf
    _ = 4 * Cf := by ring

/-- Polynomial Neumann series inverse of `I + t * E` for a matrix `E` of order-`≥ 2` germs in `Conv2`. -/
private lemma neumann_inv_matrix {M : ℕ} (E : Fin (M + 1) → Fin (M + 1) → Conv2)
    (hE_ord : ∀ a b, HasOrderAtLeast (E a b).1 2)
    {C0 r0 : ℝ} (hC0 : 0 < C0) (hr0 : 0 < r0)
    (hbE : ∀ a b i j, ‖c2 (E a b).1 i j‖ * r0 ^ (i + j) ≤ C0) :
    ∃ (Kinv : ℝ → Fin (M + 1) → Fin (M + 1) → PS2) (rE : ℝ),
      0 < rE ∧ rE ≤ r0 / 4 ∧
      (∀ a b i j, Continuous (fun t : ℝ => c2 (Kinv t a b) i j)) ∧
      (∀ (t : ℝ) (a c : Fin (M + 1)),
        ∑ b : Fin (M + 1), Kinv t a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) =
          if a = c then (1 : PS2) else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b i j, ‖c2 (Kinv t a b) i j‖ * rE ^ (i + j) ≤ 2) := by
  let Epow : ℕ → Fin (M + 1) → Fin (M + 1) → Conv2 := fun k =>
    Nat.recOn k
      (fun a b => if a = b then 1 else 0)
      (fun _ prev a b => ∑ c : Fin (M + 1), prev a c * E c b)
  have hEpow_zero : ∀ a b, Epow 0 a b = if a = b then 1 else 0 := fun _ _ => rfl
  have hEpow_succ : ∀ k a b, Epow (k + 1) a b = ∑ c : Fin (M + 1), Epow k a c * E c b := fun _ _ _ => rfl
  have hEpow_ord : ∀ k a b, HasOrderAtLeast (Epow k a b).1 (2 * k) := by
    intro k
    induction k with
    | zero => intro a b; simpa using hasOrderAtLeast_zero_order _
    | succ k ih =>
      intro a b
      rw [hEpow_succ, AddSubmonoidClass.coe_finsetSum]
      refine hasOrderAtLeast_finset_sum Finset.univ _ (2 * (k + 1)) fun c _ => ?_
      change HasOrderAtLeast ((Epow k a c).1 * (E c b).1) (2 * (k + 1))
      have hmul := hasOrderAtLeast_mul (ih a c) (hE_ord c b)
      have heq : 2 * k + 2 = 2 * (k + 1) := by omega
      rwa [heq] at hmul
  let rE : ℝ := min (r0 / 4) (r0 / (16 * C0 * ((M + 1 : ℕ) : ℝ)))
  have hrE : 0 < rE := lt_min (by positivity) (by positivity)
  have hrE_r0 : rE ≤ r0 / 4 := min_le_left _ _
  have hnormE : ∀ a b, Summable2 (E a b).1 rE rE ∧ norm2 (E a b).1 rE rE ≤ 1 / (2 * ((M + 1 : ℕ) : ℝ)) := by
    intro a b
    have hE0 : c2 (E a b).1 0 0 = 0 := hE_ord a b 0 0 (by omega)
    obtain ⟨hs, hn⟩ := norm2_le_of_vanish hC0.le hr0 hrE hrE_r0 hE0 (hbE a b)
    refine ⟨hs, le_trans hn ?_⟩
    have hle : rE ≤ r0 / (16 * C0 * ((M + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hr0]
    calc 8 * C0 * rE ≤ 8 * C0 * (r0 / (16 * C0 * ((M + 1 : ℕ) : ℝ))) := by gcongr
      _ = 1 / (2 * ((M + 1 : ℕ) : ℝ)) * r0 := by field_simp [hC0.ne', hMpos.ne']; ring
  have hnormEpow : ∀ k a b, Summable2 (Epow k a b).1 rE rE ∧ norm2 (Epow k a b).1 rE rE ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [hEpow_zero, pow_zero]
      by_cases hab : a = b
      · rw [if_pos hab]
        have := summable2_pow hrE.le hrE.le (hnormE a b).1 0
        simpa using this
      · rw [if_neg hab]
        refine ⟨summable_of_ne_finset_zero (s := ∅) fun p _ => by simp, ?_⟩
        change norm2 (0 : PS2) rE rE ≤ 1
        have : norm2 (0 : PS2) rE rE = 0 := by unfold norm2; simp
        rw [this]; norm_num
    | succ k ih =>
      intro a b
      rw [hEpow_succ, AddSubmonoidClass.coe_finsetSum]
      have hterm : ∀ c : Fin (M + 1),
          Summable2 ((Epow k a c).1 * (E c b).1) rE rE ∧
          norm2 ((Epow k a c).1 * (E c b).1) rE rE ≤ (1 / 2 : ℝ) ^ k * (1 / (2 * ((M + 1 : ℕ) : ℝ))) := by
        intro c
        have hm := summable2_mul hrE.le hrE.le (ih a c).1 (hnormE c b).1
        refine ⟨hm.1, le_trans hm.2 (mul_le_mul (ih a c).2 (hnormE c b).2 (norm2_nonneg _ hrE.le hrE.le) (by positivity))⟩
      have hsum_s : ∀ s : Finset (Fin (M + 1)),
          Summable2 (∑ c ∈ s, (Epow k a c).1 * (E c b).1) rE rE ∧
          norm2 (∑ c ∈ s, (Epow k a c).1 * (E c b).1) rE rE ≤
            ∑ c ∈ s, norm2 ((Epow k a c).1 * (E c b).1) rE rE := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          refine ⟨summable_of_ne_finset_zero (s := ∅) fun p _ => by simp, ?_⟩
          have : norm2 (0 : PS2) rE rE = 0 := by unfold norm2; simp
          rw [this]
        | insert x s hx ihs =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          have ha' := summable2_add hrE.le hrE.le (hterm x).1 ihs.1
          exact ⟨ha'.1, le_trans ha'.2 (add_le_add (le_refl _) ihs.2)⟩
      obtain ⟨hs, hn⟩ := hsum_s Finset.univ
      refine ⟨hs, le_trans hn ?_⟩
      calc ∑ c : Fin (M + 1), norm2 ((Epow k a c).1 * (E c b).1) rE rE
          ≤ ∑ _c : Fin (M + 1), (1 / 2 : ℝ) ^ k * (1 / (2 * ((M + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun c _ => (hterm c).2
        _ = ((M + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / (2 * ((M + 1 : ℕ) : ℝ)))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
            have hMpos : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [pow_succ]; field_simp [hMpos]
  let Kinv : ℝ → Fin (M + 1) → Fin (M + 1) → PS2 := fun t a b =>
    mk2 fun i j => ∑ k ∈ Finset.range (i + j + 1), (-(t : ℂ)) ^ k * c2 (Epow k a b).1 i j
  have hKinv_cont : ∀ a b i j, Continuous (fun t : ℝ => c2 (Kinv t a b) i j) := by
    intro a b i j
    have : (fun t : ℝ => c2 (Kinv t a b) i j) =
        fun t : ℝ => ∑ k ∈ Finset.range (i + j + 1), (-(t : ℂ)) ^ k * c2 (Epow k a b).1 i j := by
      ext t; simp [Kinv]
    rw [this]
    exact continuous_finsetSum _ fun k _ => ((Complex.continuous_ofReal.neg).pow k).mul continuous_const
  have hKinv_id : ∀ (t : ℝ) (a c : Fin (M + 1)),
      ∑ b : Fin (M + 1), Kinv t a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) =
        if a = c then (1 : PS2) else 0 := by
    intro t a c
    apply c2_ext; intro i j
    let N := i + j
    let KN : Fin (M + 1) → Fin (M + 1) → PS2 := fun x y =>
      ∑ k ∈ Finset.range (N + 1), C2 ((-(t : ℂ)) ^ k) * (Epow k x y).1
    have hK_eq_KN : ∀ x y p q, p + q ≤ N → c2 (Kinv t x y) p q = c2 (KN x y) p q := by
      intro x y p q hpq
      simp only [Kinv, c2_mk2, KN, c2_finset_sum, c2_C2_mul]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : p + q + 1 ≤ N + 1))]
      intro k _ hk
      have hgt : p + q < k := by rw [Finset.mem_range] at hk; omega
      rw [hEpow_ord k x y p q (by omega), mul_zero]
    rw [c2_finset_sum]
    have hreplace : ∑ b : Fin (M + 1), c2 (Kinv t a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1)) i j =
        ∑ b : Fin (M + 1), c2 (KN a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1)) i j :=
      Finset.sum_congr rfl fun b _ =>
        c2_mul_congr_le (hK_eq_KN a b) (fun _ _ _ => rfl) i j (le_refl N)
    rw [hreplace, ← c2_finset_sum]
    have htel : (∑ b : Fin (M + 1), KN a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1)) =
        (if a = c then (1 : PS2) else 0) - C2 ((-(t : ℂ)) ^ (N + 1)) * (Epow (N + 1) a c).1 := by
      have hsplit : (∑ b : Fin (M + 1), KN a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1)) =
          KN a c + ∑ b : Fin (M + 1), KN a b * (C2 (t : ℂ) * (E b c).1) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ c) hnot
      rw [hsplit]
      have h2nd : (∑ b : Fin (M + 1), KN a b * (C2 (t : ℂ) * (E b c).1)) =
          - ∑ k ∈ Finset.range (N + 1), C2 ((-(t : ℂ)) ^ (k + 1)) * (Epow (k + 1) a c).1 := by
        have h1 : (∑ b : Fin (M + 1), KN a b * (C2 (t : ℂ) * (E b c).1)) =
            ∑ b : Fin (M + 1), ∑ k ∈ Finset.range (N + 1),
              C2 ((-(t : ℂ)) ^ k) * (Epow k a b).1 * (C2 (t : ℂ) * (E b c).1) := by
          refine Finset.sum_congr rfl fun b _ => ?_; simp only [KN, Finset.sum_mul]
        rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow_c : C2 ((-(t : ℂ)) ^ k) * C2 (t : ℂ) = - C2 ((-(t : ℂ)) ^ (k + 1)) := by
          have : (-(t : ℂ)) ^ k * (t : ℂ) = - ((-(t : ℂ)) ^ (k + 1)) := by rw [pow_succ]; ring
          change C2Hom ((-(t : ℂ)) ^ k) * C2Hom (t : ℂ) = - C2Hom ((-(t : ℂ)) ^ (k + 1))
          rw [← map_mul, this, map_neg]
        rw [hEpow_succ, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc C2 ((-(t : ℂ)) ^ k) * (Epow k a b).1 * (C2 (t : ℂ) * (E b c).1)
            = (C2 ((-(t : ℂ)) ^ k) * C2 (t : ℂ)) * ((Epow k a b).1 * (E b c).1) := by ring
          _ = (- C2 ((-(t : ℂ)) ^ (k + 1))) * ((Epow k a b).1 * (E b c).1) := by rw [hpow_c]
          _ = - (C2 ((-(t : ℂ)) ^ (k + 1)) * ((Epow k a b).1 * (E b c).1)) := by ring
      rw [h2nd]
      let g : ℕ → PS2 := fun k => C2 ((-(t : ℂ)) ^ k) * (Epow k a c).1
      have htel_sum : (∑ k ∈ Finset.range (N + 1), g k) + (- ∑ k ∈ Finset.range (N + 1), g (k + 1)) =
          g 0 - g (N + 1) := by
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
      change (∑ k ∈ Finset.range (N + 1), g k) + (- ∑ k ∈ Finset.range (N + 1), g (k + 1)) = _
      rw [htel_sum]
      have hg0 : g 0 = if a = c then (1 : PS2) else 0 := by
        simp only [g, pow_zero, hEpow_zero]
        have h1 : C2 (1 : ℂ) = 1 := by simp [C2]
        rw [h1, one_mul]; split_ifs <;> rfl
      rw [hg0]
    rw [htel, c2_sub, c2_C2_mul, hEpow_ord (N + 1) a c i j (by omega), mul_zero, sub_zero]
  have hKinv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b i j,
      ‖c2 (Kinv t a b) i j‖ * rE ^ (i + j) ≤ 2 := by
    intro t ht a b i j
    simp only [Kinv, c2_mk2]
    have ht_norm : ‖-(t : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    calc ‖∑ k ∈ Finset.range (i + j + 1), (-(t : ℂ)) ^ k * c2 (Epow k a b).1 i j‖ * rE ^ (i + j)
        ≤ (∑ k ∈ Finset.range (i + j + 1), ‖(-(t : ℂ)) ^ k * c2 (Epow k a b).1 i j‖) * rE ^ (i + j) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ k ∈ Finset.range (i + j + 1), ‖-(t : ℂ)‖ ^ k * (‖c2 (Epow k a b).1 i j‖ * rE ^ (i + j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow, mul_assoc]
      _ ≤ ∑ k ∈ Finset.range (i + j + 1), (1 : ℝ) * (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul (pow_le_one₀ (norm_nonneg _) ht_norm) ?_ (by positivity) zero_le_one
          have h1 := coeff_mul_pow_le_norm2 hrE.le hrE.le (hnormEpow k a b).1 i j
          rw [mul_assoc, ← pow_add] at h1
          exact le_trans h1 (hnormEpow k a b).2
      _ = ∑ k ∈ Finset.range (i + j + 1), (1 / 2 : ℝ) ^ k := by simp
      _ ≤ 2 := le_trans (summable_half_pow.sum_le_tsum _ fun _ _ => by positivity) (le_of_eq tsum_half_pow)
  exact ⟨Kinv, rE, hrE, hrE_r0, hKinv_cont, hKinv_id, hKinv_bound⟩

/-- **Moser Vector Field Existence (Polynomial Neumann Matrix Inversion)**:
Given `A0, B0, δA, δB, C : Conv2` and `M : ℕ` where every degree-`M` monomial lies in `(A0, B0)`
and `δA, δB, C` vanish to order `≥ M + 2`, there exist `v1, v2 : ℝ → PS2` such that:
1. Every coefficient `t ↦ c2 (v_r t) i j` is continuous on `ℝ`.
2. `HasOrderAtLeast (v1 t) 2` and `HasOrderAtLeast (v2 t) 2` for all `t : ℝ`.
3. `v1 t * (A0 + t * δA) + v2 t * (B0 + t * δB) + C = 0` in `PS2` for all `t : ℝ`.
4. Uniform radius bound on `t ∈ [0, 1]`. -/
lemma moser_vector_field {A0 B0 δA δB C : Conv2} {M : ℕ}
    (hspan : ∀ a : Fin (M + 1), ∃ u w : Conv2,
      (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M - a.1) = u * A0 + w * B0)
    (hδA : HasOrderAtLeast δA.1 (M + 2))
    (hδB : HasOrderAtLeast δB.1 (M + 2))
    (hC : HasOrderAtLeast C.1 (M + 2)) :
    ∃ (v1 v2 : ℝ → PS2) (Mv R : ℝ),
      1 ≤ Mv ∧ 0 < R ∧
      (∀ i j, Continuous (fun t : ℝ => c2 (v1 t) i j)) ∧
      (∀ i j, Continuous (fun t : ℝ => c2 (v2 t) i j)) ∧
      (∀ t : ℝ, HasOrderAtLeast (v1 t) 2 ∧ HasOrderAtLeast (v2 t) 2) ∧
      (∀ t : ℝ, v1 t * (A0.1 + C2 (t : ℂ) * δA.1) + v2 t * (B0.1 + C2 (t : ℂ) * δB.1) + C.1 = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
        ‖c2 (v1 t) i j‖ * R ^ (i + j) ≤ Mv ∧ ‖c2 (v2 t) i j‖ * R ^ (i + j) ≤ Mv) := by
  let mon : Fin (M + 1) → Conv2 := fun a =>
    (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M - a.1)
  choose u w huw using hspan
  -- For each a, decompose u a * δA + w a * δB = ∑ b, E a b * mon b with E a b of order ≥ 2
  have hE_ex : ∀ a : Fin (M + 1), ∃ Ea : Fin (M + 1) → Conv2,
      (∀ b, HasOrderAtLeast (Ea b).1 2) ∧
      u a * δA + w a * δB = ∑ b : Fin (M + 1), Ea b * mon b := by
    intro a
    have hord : HasOrderAtLeast (u a * δA + w a * δB).1 (M + 2) := by
      change HasOrderAtLeast ((u a).1 * δA.1 + (w a).1 * δB.1) (M + 2)
      refine hasOrderAtLeast_add ?_ ?_
      · simpa using hasOrderAtLeast_mul (hasOrderAtLeast_zero_order (u a).1) hδA
      · simpa using hasOrderAtLeast_mul (hasOrderAtLeast_zero_order (w a).1) hδB
    obtain ⟨Ea, hEa_ord, hEa_eq⟩ := decompose_high_order M hord
    refine ⟨Ea, hEa_ord, ?_⟩
    rw [hEa_eq]; refine Finset.sum_congr rfl fun b _ => by simp only [mon]; ring
  choose E hE_ord hE_eq using hE_ex
  -- Decompose -C = ∑ a, q a * mon a with q a of order ≥ 2
  obtain ⟨q, hq_ord, hq_eq⟩ := decompose_high_order M (h := -C) (hasOrderAtLeast_neg hC)
  have hq_eq' : -C = ∑ a : Fin (M + 1), q a * mon a := by
    rw [hq_eq]; refine Finset.sum_congr rfl fun a _ => by simp only [mon]; ring
  -- Choose common radius r0 > 0 and bound C0 > 0 for E, q, u, w
  have hfin_rad : ∃ (C0 r0 : ℝ), 0 < C0 ∧ 0 < r0 ∧
      (∀ a b, ∀ i j, ‖c2 (E a b).1 i j‖ * r0 ^ (i + j) ≤ C0) ∧
      (∀ a, ∀ i j, ‖c2 (q a).1 i j‖ * r0 ^ (i + j) ≤ C0) ∧
      (∀ a, ∀ i j, ‖c2 (u a).1 i j‖ * r0 ^ (i + j) ≤ C0) ∧
      (∀ a, ∀ i j, ‖c2 (w a).1 i j‖ * r0 ^ (i + j) ≤ C0) := by
    classical
    have hex : ∀ f : Conv2, ∃ Cr : ℝ × ℝ, 0 < Cr.1 ∧ 0 < Cr.2 ∧ ∀ i j, ‖c2 f.1 i j‖ * Cr.2 ^ (i + j) ≤ Cr.1 := by
      intro f; obtain ⟨Cf, rf, hCf, hrf, hbf⟩ := f.2
      exact ⟨(Cf + 1, rf), by linarith, hrf, fun i j => (hbf i j).trans (by linarith)⟩
    let S : Finset Conv2 :=
      ((Finset.univ : Finset (Fin (M + 1) × Fin (M + 1))).image fun p => E p.1 p.2) ∪
      ((Finset.univ : Finset (Fin (M + 1))).image q) ∪
      ((Finset.univ : Finset (Fin (M + 1))).image u) ∪
      ((Finset.univ : Finset (Fin (M + 1))).image w)
    choose fn hfn1 hfn2 hfn3 using hex
    have hS_ne : S.Nonempty := ⟨q ⟨0, Nat.succ_pos M⟩, by simp [S]⟩
    let C0 : ℝ := S.sup' hS_ne (fun f => (fn f).1)
    let r0 : ℝ := S.inf' hS_ne (fun f => (fn f).2)
    have hC0 : 0 < C0 := lt_of_lt_of_le (hfn1 _) (Finset.le_sup' (fun f => (fn f).1) hS_ne.choose_spec)
    have hr0 : 0 < r0 := (Finset.lt_inf'_iff hS_ne).mpr fun f _ => hfn2 f
    have hb_mem : ∀ f ∈ S, ∀ i j, ‖c2 f.1 i j‖ * r0 ^ (i + j) ≤ C0 := fun f hf i j =>
      calc ‖c2 f.1 i j‖ * r0 ^ (i + j)
          ≤ ‖c2 f.1 i j‖ * (fn f).2 ^ (i + j) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (Finset.inf'_le (fun g => (fn g).2) hf) _) (norm_nonneg _)
        _ ≤ (fn f).1 := hfn3 f i j
        _ ≤ C0 := Finset.le_sup' (fun g => (fn g).1) hf
    refine ⟨C0, r0, hC0, hr0, ?_, ?_, ?_, ?_⟩
    · intro a b; exact hb_mem (E a b) (by simp [S])
    · intro a; exact hb_mem (q a) (by simp [S])
    · intro a; exact hb_mem (u a) (by simp [S])
    · intro a; exact hb_mem (w a) (by simp [S])
  obtain ⟨C0, r0, hC0, hr0, hbE, hbq, hbu, hbw⟩ := hfin_rad
  obtain ⟨Kinv, rE, hrE, hrE_r0, hKinv_cont, hKinv_id, hKinv_bound⟩ :=
    neumann_inv_matrix E hE_ord hC0 hr0 hbE
  -- Define v1, v2 : ℝ → PS2
  let v1 : ℝ → PS2 := fun t => ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), (q a).1 * Kinv t a b * (u b).1
  let v2 : ℝ → PS2 := fun t => ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), (q a).1 * Kinv t a b * (w b).1
  -- Continuity of v1, v2 coefficients
  have hcont_mul_left : ∀ (f : PS2) (g : ℝ → PS2),
      (∀ p q, Continuous fun t => c2 (g t) p q) → ∀ i j, Continuous fun t => c2 (f * g t) i j := by
    intro f g hg i j
    have : (fun t => c2 (f * g t) i j) =
        fun t => ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1), c2 f a b * c2 (g t) (i - a) (j - b) := by
      ext t; exact c2_mul f (g t) i j
    rw [this]
    exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      continuous_const.mul (hg (i - a) (j - b))
  have hcont_mul_right : ∀ (g : ℝ → PS2) (f : PS2),
      (∀ p q, Continuous fun t => c2 (g t) p q) → ∀ i j, Continuous fun t => c2 (g t * f) i j := by
    intro g f hg i j
    have : (fun t => c2 (g t * f) i j) = fun t => c2 (f * g t) i j := by ext t; rw [mul_comm]
    rw [this]; exact hcont_mul_left f g hg i j
  have hv1_cont : ∀ i j, Continuous (fun t : ℝ => c2 (v1 t) i j) := by
    intro i j
    have : (fun t : ℝ => c2 (v1 t) i j) =
        fun t => ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), c2 ((q a).1 * Kinv t a b * (u b).1) i j := by
      ext t; simp only [v1, c2_finset_sum]
    rw [this]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      hcont_mul_right _ (u b).1 (hcont_mul_left (q a).1 (fun t => Kinv t a b) (hKinv_cont a b)) i j
  have hv2_cont : ∀ i j, Continuous (fun t : ℝ => c2 (v2 t) i j) := by
    intro i j
    have : (fun t : ℝ => c2 (v2 t) i j) =
        fun t => ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), c2 ((q a).1 * Kinv t a b * (w b).1) i j := by
      ext t; simp only [v2, c2_finset_sum]
    rw [this]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      hcont_mul_right _ (w b).1 (hcont_mul_left (q a).1 (fun t => Kinv t a b) (hKinv_cont a b)) i j
  -- Order ≥ 2 of v1 t, v2 t
  have hv_ord : ∀ t : ℝ, HasOrderAtLeast (v1 t) 2 ∧ HasOrderAtLeast (v2 t) 2 := by
    intro t; refine ⟨?_, ?_⟩
    · refine hasOrderAtLeast_finset_sum _ _ 2 fun a _ => hasOrderAtLeast_finset_sum _ _ 2 fun b _ => ?_
      rw [mul_assoc]; simpa using hasOrderAtLeast_mul (hq_ord a) (hasOrderAtLeast_zero_order _)
    · refine hasOrderAtLeast_finset_sum _ _ 2 fun a _ => hasOrderAtLeast_finset_sum _ _ 2 fun b _ => ?_
      rw [mul_assoc]; simpa using hasOrderAtLeast_mul (hq_ord a) (hasOrderAtLeast_zero_order _)
  -- Homological equation: v1 t * At + v2 t * Bt + C = 0
  have hv_hom : ∀ t : ℝ, v1 t * (A0.1 + C2 (t : ℂ) * δA.1) + v2 t * (B0.1 + C2 (t : ℂ) * δB.1) + C.1 = 0 := by
    intro t
    let At : PS2 := A0.1 + C2 (t : ℂ) * δA.1
    let Bt : PS2 := B0.1 + C2 (t : ℂ) * δB.1
    have huw_t : ∀ b : Fin (M + 1), (u b).1 * At + (w b).1 * Bt =
        ∑ c : Fin (M + 1), ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) * (mon c).1 := by
      intro b
      have h1 : (u b).1 * A0.1 + (w b).1 * B0.1 = (mon b).1 := by
        have := congrArg Subtype.val (huw b).symm; exact this
      have h2 : (u b).1 * δA.1 + (w b).1 * δB.1 = ∑ c : Fin (M + 1), (E b c).1 * (mon c).1 := by
        have := congrArg Subtype.val (hE_eq b)
        simpa [AddSubmonoidClass.coe_finsetSum] using this
      have h3 : (u b).1 * At + (w b).1 * Bt = (mon b).1 + C2 (t : ℂ) * ∑ c : Fin (M + 1), (E b c).1 * (mon c).1 := by
        calc (u b).1 * At + (w b).1 * Bt
            = ((u b).1 * A0.1 + (w b).1 * B0.1) + C2 (t : ℂ) * ((u b).1 * δA.1 + (w b).1 * δB.1) := by
              simp only [At, Bt]; ring
          _ = (mon b).1 + C2 (t : ℂ) * ∑ c : Fin (M + 1), (E b c).1 * (mon c).1 := by rw [h1, h2]
      rw [h3, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro hnot; exact absurd (Finset.mem_univ b) hnot
      · refine Finset.sum_congr rfl fun c _ => by ring
    have hsum_eq : v1 t * At + v2 t * Bt = -C.1 := by
      calc v1 t * At + v2 t * Bt
          = ∑ a : Fin (M + 1), (q a).1 * ∑ b : Fin (M + 1), Kinv t a b * ((u b).1 * At + (w b).1 * Bt) := by
            simp only [v1, v2, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin (M + 1), (q a).1 * ∑ b : Fin (M + 1), Kinv t a b *
              ∑ c : Fin (M + 1), ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) * (mon c).1 := by
            refine Finset.sum_congr rfl fun a _ => congrArg ((q a).1 * ·) ?_
            exact Finset.sum_congr rfl fun b _ => congrArg (Kinv t a b * ·) (huw_t b)
        _ = ∑ a : Fin (M + 1), (q a).1 * ∑ c : Fin (M + 1),
              (∑ b : Fin (M + 1), Kinv t a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1)) * (mon c).1 := by
            refine Finset.sum_congr rfl fun a _ => congrArg ((q a).1 * ·) ?_
            have h1 : ∀ b, Kinv t a b * ∑ c : Fin (M + 1),
                ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) * (mon c).1 =
                ∑ c : Fin (M + 1), Kinv t a b * ((if b = c then (1 : PS2) else 0) + C2 (t : ℂ) * (E b c).1) * (mon c).1 :=
              fun b => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a : Fin (M + 1), (q a).1 * (mon a).1 := by
            refine Finset.sum_congr rfl fun a _ => congrArg ((q a).1 * ·) ?_
            simp_rw [hKinv_id t a]
            rw [Finset.sum_eq_single a]
            · simp
            · intro c _ hc; simp [hc.symm]
            · intro hnot; exact absurd (Finset.mem_univ a) hnot
        _ = -C.1 := by
            have := congrArg Subtype.val hq_eq'.symm
            simpa [AddSubmonoidClass.coe_finsetSum] using this
    change v1 t * At + v2 t * Bt + C.1 = 0
    rw [hsum_eq, neg_add_cancel]
  -- Uniform radius bound for v1 t, v2 t on t ∈ [0, 1] at R := rE / 2!
  let R : ℝ := rE / 2
  have hR : 0 < R := half_pos hrE
  have hR_le_r0 : R ≤ r0 / 2 := calc R = rE / 2 := rfl
    _ ≤ r0 / 2 := by linarith
  let Mv : ℝ := ((M + 1 : ℕ) : ℝ) ^ 2 * (128 * C0 ^ 2) + 1
  have hMv : 1 ≤ Mv := by
    have : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * (128 * C0 ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have hv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      ‖c2 (v1 t) i j‖ * R ^ (i + j) ≤ Mv ∧ ‖c2 (v2 t) i j‖ * R ^ (i + j) ≤ Mv := by
    intro t ht i j
    have hbound_triple : ∀ (f : Fin (M + 1) → Conv2),
        (∀ b p q, ‖c2 (f b).1 p q‖ * r0 ^ (p + q) ≤ C0) →
        ‖c2 (∑ a : Fin (M + 1), ∑ b : Fin (M + 1), (q a).1 * Kinv t a b * (f b).1) i j‖ * R ^ (i + j) ≤ Mv := by
      intro f hbf
      rw [c2_finset_sum]
      calc ‖∑ a : Fin (M + 1), c2 (∑ b : Fin (M + 1), (q a).1 * Kinv t a b * (f b).1) i j‖ * R ^ (i + j)
          ≤ (∑ a : Fin (M + 1), ∑ b : Fin (M + 1), ‖c2 ((q a).1 * Kinv t a b * (f b).1) i j‖) * R ^ (i + j) :=
            mul_le_mul_of_nonneg_right
              (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => by rw [c2_finset_sum]; exact norm_sum_le _ _))
              (pow_nonneg hR.le _)
        _ = ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), ‖c2 ((q a).1 * Kinv t a b * (f b).1) i j‖ * R ^ (i + j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
        _ ≤ ∑ _a : Fin (M + 1), ∑ _b : Fin (M + 1), (128 * C0 ^ 2) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            obtain ⟨hsq, hnq⟩ := norm2_half_radius hC0.le hr0 hR hR_le_r0 (hbq a)
            obtain ⟨hsK, hnK⟩ := norm2_half_radius (by norm_num : (0 : ℝ) ≤ 2) hrE hR (le_refl R) (hKinv_bound t ht a b)
            obtain ⟨hsf, hnf⟩ := norm2_half_radius hC0.le hr0 hR hR_le_r0 (hbf b)
            have hm1 := summable2_mul hR.le hR.le hsq hsK
            have hm2 := summable2_mul hR.le hR.le hm1.1 hsf
            have hcoeff := coeff_mul_pow_le_norm2 hR.le hR.le hm2.1 i j
            rw [mul_assoc, ← pow_add] at hcoeff
            calc ‖c2 ((q a).1 * Kinv t a b * (f b).1) i j‖ * R ^ (i + j)
                ≤ norm2 ((q a).1 * Kinv t a b * (f b).1) R R := hcoeff
              _ ≤ norm2 ((q a).1 * Kinv t a b) R R * norm2 (f b).1 R R := hm2.2
              _ ≤ (norm2 (q a).1 R R * norm2 (Kinv t a b) R R) * norm2 (f b).1 R R :=
                  mul_le_mul_of_nonneg_right hm1.2 (norm2_nonneg _ hR.le hR.le)
              _ ≤ (4 * C0 * (4 * 2)) * (4 * C0) :=
                  mul_le_mul
                    (mul_le_mul hnq hnK (norm2_nonneg _ hR.le hR.le) (by linarith))
                    hnf (norm2_nonneg _ hR.le hR.le) (by nlinarith)
              _ = 128 * C0 ^ 2 := by ring
        _ = ((M + 1 : ℕ) : ℝ) ^ 2 * (128 * C0 ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ Mv := by simp only [Mv]; linarith
    exact ⟨hbound_triple u hbu, hbound_triple w hbw⟩
  exact ⟨v1, v2, Mv, R, hMv, hR, hv1_cont, hv2_cont, hv_ord, hv_hom, hv_bound⟩

/-! ### Section 6d: Degree-Recursive ODE Flow, Moser's Trick, and Holomorphic Inverse -/

/-- Degree-recursive ODE solution: given `v1, v2 : ℝ → PS2` continuous coefficientwise,
`psiPair v1 v2 N t` is the degree-`N` polynomial truncation of the flow `ψ'(t) = v(t) ∘ ψ(t)`, `ψ(0) = id`. -/
noncomputable def psiPair (v1 v2 : ℝ → PS2) : ℕ → (ℝ → PS2 × PS2)
  | 0 => fun _ => (0, 0)
  | 1 => fun _ => (X2, Y2)
  | N + 2 =>
    let prev := psiPair v1 v2 (N + 1)
    fun t =>
      (mk2 fun i j => if i + j = N + 2 then
          ∫ u in (0 : ℝ)..t, c2 (compPS (v1 u) (prev u).1 (prev u).2) i j
        else c2 (prev t).1 i j,
       mk2 fun i j => if i + j = N + 2 then
          ∫ u in (0 : ℝ)..t, c2 (compPS (v2 u) (prev u).1 (prev u).2) i j
        else c2 (prev t).2 i j)

lemma psiPair_zero_gt (v1 v2 : ℝ → PS2) :
    ∀ N t i j, N < i + j → c2 (psiPair v1 v2 N t).1 i j = 0 ∧ c2 (psiPair v1 v2 N t).2 i j = 0 := by
  intro N
  induction N with
  | zero => intro t i j _; simp [psiPair]
  | succ N ih =>
    cases N with
    | zero =>
      intro t i j hij
      simp only [psiPair, c2_X2, c2_Y2]
      exact ⟨if_neg (by omega), if_neg (by omega)⟩
    | succ M =>
      intro t i j hij
      simp only [psiPair, c2_mk2, if_neg (by omega : ¬ (i + j = M + 2))]
      exact ih t i j (by omega)

lemma psiPair_stable (v1 v2 : ℝ → PS2) :
    ∀ M N, N ≤ M → ∀ t i j, i + j ≤ N →
      c2 (psiPair v1 v2 M t).1 i j = c2 (psiPair v1 v2 N t).1 i j ∧
      c2 (psiPair v1 v2 M t).2 i j = c2 (psiPair v1 v2 N t).2 i j := by
  intro M
  induction M with
  | zero =>
    intro N hNM _ _ _ _; have hN0 : N = 0 := by omega
    subst hN0; exact ⟨rfl, rfl⟩
  | succ K ih =>
    intro N hNM t i j hij
    by_cases hEq : N = K + 1
    · subst hEq; exact ⟨rfl, rfl⟩
    · have hNK : N ≤ K := by omega
      cases K with
      | zero =>
        have hN0 : N = 0 := by omega
        subst hN0
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst hi; subst hj
        simp [psiPair, c2_X2, c2_Y2]
      | succ K' =>
        simp only [psiPair, c2_mk2, if_neg (by omega : ¬ (i + j = K' + 2))]
        exact ih N hNK t i j hij

/-- **Degree-Recursive ODE Flow + Convergence**:
Given continuous vector field `v1, v2 : ℝ → PS2` of order `≥ 2` with uniform radius bound on `[0, 1]`,
there exist `ψ1, ψ2 : ℝ → PS2` such that:
1. `ψ1 0 = X2`, `ψ2 0 = Y2`, and `ψ1 t - X2`, `ψ2 t - Y2` have order `≥ 2` for all `t : ℝ`.
2. `HasDerivAt (fun u => c2 (ψ_r u) i j) (c2 (compPS (v_r t) (ψ1 t) (ψ2 t)) i j) t` for all `i, j, t`.
3. `HasRadius2 (ψ1 1)` and `HasRadius2 (ψ2 1)`. -/
theorem moser_ode_flow {v1 v2 : ℝ → PS2} {Mv R : ℝ}
    (hMv : 1 ≤ Mv) (hR : 0 < R)
    (hv1_cont : ∀ i j, Continuous (fun t : ℝ => c2 (v1 t) i j))
    (hv2_cont : ∀ i j, Continuous (fun t : ℝ => c2 (v2 t) i j))
    (hv_ord : ∀ t : ℝ, HasOrderAtLeast (v1 t) 2 ∧ HasOrderAtLeast (v2 t) 2)
    (hv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      ‖c2 (v1 t) i j‖ * R ^ (i + j) ≤ Mv ∧ ‖c2 (v2 t) i j‖ * R ^ (i + j) ≤ Mv) :
    ∃ ψ1 ψ2 : ℝ → PS2,
      ψ1 0 = X2 ∧ ψ2 0 = Y2 ∧
      (∀ t : ℝ, HasOrderAtLeast (ψ1 t - X2) 2 ∧ HasOrderAtLeast (ψ2 t - Y2) 2) ∧
      (∀ i j t, HasDerivAt (fun u => c2 (ψ1 u) i j) (c2 (compPS (v1 t) (ψ1 t) (ψ2 t)) i j) t) ∧
      (∀ i j t, HasDerivAt (fun u => c2 (ψ2 u) i j) (c2 (compPS (v2 t) (ψ1 t) (ψ2 t)) i j) t) ∧
      HasRadius2 (ψ1 1) ∧ HasRadius2 (ψ2 1) := by
  let ψ1 : ℝ → PS2 := fun t => mk2 fun i j => c2 (psiPair v1 v2 (i + j) t).1 i j
  let ψ2 : ℝ → PS2 := fun t => mk2 fun i j => c2 (psiPair v1 v2 (i + j) t).2 i j
  have hψ_eq_pair : ∀ N t i j, i + j ≤ N →
      c2 (ψ1 t) i j = c2 (psiPair v1 v2 N t).1 i j ∧
      c2 (ψ2 t) i j = c2 (psiPair v1 v2 N t).2 i j := by
    intro N t i j hij
    simp only [ψ1, ψ2, c2_mk2]
    exact ⟨(psiPair_stable v1 v2 N (i + j) hij t i j (le_refl _)).1.symm,
      (psiPair_stable v1 v2 N (i + j) hij t i j (le_refl _)).2.symm⟩
  -- Helper: continuity of c2 (compPS (v u) (g1 u) (g2 u)) i j when v, g1, g2 are continuous coefficientwise
  have hcont_mul : ∀ (A B : ℝ → PS2),
      (∀ p q, Continuous fun t => c2 (A t) p q) → (∀ p q, Continuous fun t => c2 (B t) p q) →
      ∀ i j, Continuous fun t => c2 (A t * B t) i j := by
    intro A B hA hB i j
    have : (fun t => c2 (A t * B t) i j) =
        fun t => ∑ b ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (i + 1),
          c2 (A t) a b * c2 (B t) (i - a) (j - b) := by ext t; exact c2_mul (A t) (B t) i j
    rw [this]
    exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      (hA a b).mul (hB (i - a) (j - b))
  have hcont_pow : ∀ (A : ℝ → PS2), (∀ p q, Continuous fun t => c2 (A t) p q) →
      ∀ k i j, Continuous fun t => c2 (A t ^ k) i j := by
    intro A hA k
    induction k with
    | zero => intro i j; simpa using continuous_const
    | succ k ih => intro i j; simpa only [pow_succ] using hcont_mul (fun t => A t ^ k) A ih hA i j
  have hcont_comp : ∀ (v g1 g2 : ℝ → PS2),
      (∀ p q, Continuous fun t => c2 (v t) p q) →
      (∀ p q, Continuous fun t => c2 (g1 t) p q) →
      (∀ p q, Continuous fun t => c2 (g2 t) p q) →
      ∀ i j, Continuous fun t => c2 (compPS (v t) (g1 t) (g2 t)) i j := by
    intro v g1 g2 hv hg1 hg2 i j
    have : (fun t => c2 (compPS (v t) (g1 t) (g2 t)) i j) =
        fun t => ∑ a ∈ Finset.range (i + j + 1), ∑ b ∈ Finset.range (i + j + 1),
          c2 (v t) a b * c2 (g1 t ^ a * g2 t ^ b) i j := by ext t; exact c2_compPS _ _ _ i j
    rw [this]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hv a b).mul (hcont_mul _ _ (hcont_pow g1 hg1 a) (hcont_pow g2 hg2 b) i j)
  -- Continuity of psiPair v1 v2 N by induction on N!
  have hpair_cont : ∀ N i j,
      Continuous (fun t : ℝ => c2 (psiPair v1 v2 N t).1 i j) ∧
      Continuous (fun t : ℝ => c2 (psiPair v1 v2 N t).2 i j) := by
    intro N
    induction N with
    | zero => intro i j; exact ⟨continuous_const, continuous_const⟩
    | succ N ih =>
      cases N with
      | zero => intro i j; exact ⟨continuous_const, continuous_const⟩
      | succ M =>
        intro i j
        have hc1 := hcont_comp v1 (fun t => (psiPair v1 v2 (M + 1) t).1) (fun t => (psiPair v1 v2 (M + 1) t).2)
          hv1_cont (fun p q => (ih p q).1) (fun p q => (ih p q).2) i j
        have hc2 := hcont_comp v2 (fun t => (psiPair v1 v2 (M + 1) t).1) (fun t => (psiPair v1 v2 (M + 1) t).2)
          hv2_cont (fun p q => (ih p q).1) (fun p q => (ih p q).2) i j
        have hint_cont : ∀ (f : ℝ → ℂ), Continuous f → Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, f u) := by
          intro f hf
          refine continuous_iff_continuousAt.mpr fun t => ?_
          exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
            hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt
        constructor
        · by_cases h : i + j = M + 2
          · simpa [psiPair, h] using hint_cont _ hc1
          · simpa [psiPair, h] using (ih i j).1
        · by_cases h : i + j = M + 2
          · simpa [psiPair, h] using hint_cont _ hc2
          · simpa [psiPair, h] using (ih i j).2
  -- Property 1: ψ(0) = (X2, Y2) and ψ(t) - (X2, Y2) has order ≥ 2
  have hψ_ord : ∀ t : ℝ, HasOrderAtLeast (ψ1 t - X2) 2 ∧ HasOrderAtLeast (ψ2 t - Y2) 2 := by
    intro t
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [c2_sub, (hψ_eq_pair 1 t i j (by omega)).1]
      simp [psiPair]
    · rw [c2_sub, (hψ_eq_pair 1 t i j (by omega)).2]
      simp [psiPair]
  have hψ00 : ∀ t, c2 (ψ1 t) 0 0 = 0 ∧ c2 (ψ2 t) 0 0 = 0 := by
    intro t
    have h1 := (hψ_ord t).1 0 0 (by omega)
    have h2 := (hψ_ord t).2 0 0 (by omega)
    rw [c2_sub, c2_X2] at h1; simp at h1
    rw [c2_sub, c2_Y2] at h2; simp at h2
    exact ⟨h1, h2⟩
  have hpair00 : ∀ N t, c2 (psiPair v1 v2 N t).1 0 0 = 0 ∧ c2 (psiPair v1 v2 N t).2 0 0 = 0 := by
    intro N t
    have h := hψ_eq_pair N t 0 0 (Nat.zero_le N)
    exact ⟨h.1.symm.trans (hψ00 t).1, h.2.symm.trans (hψ00 t).2⟩
  have hψ_init : ψ1 0 = X2 ∧ ψ2 0 = Y2 := by
    constructor <;> apply c2_ext <;> intro i j
    · by_cases hij : i + j < 2
      · exact sub_eq_zero.mp ((hψ_ord 0).1 i j hij)
      · have hge : 2 ≤ i + j := by omega
        obtain ⟨M, hM⟩ : ∃ M, i + j = M + 2 := ⟨i + j - 2, by omega⟩
        simp only [ψ1, c2_mk2, hM, psiPair, ↓reduceIte, intervalIntegral.integral_same]
        rw [c2_X2, if_neg (by omega)]
    · by_cases hij : i + j < 2
      · exact sub_eq_zero.mp ((hψ_ord 0).2 i j hij)
      · have hge : 2 ≤ i + j := by omega
        obtain ⟨M, hM⟩ : ∃ M, i + j = M + 2 := ⟨i + j - 2, by omega⟩
        simp only [ψ2, c2_mk2, hM, psiPair, ↓reduceIte, intervalIntegral.integral_same]
        rw [c2_Y2, if_neg (by omega)]
  -- Key agreement: for i + j ≤ N + 1, compPS (v_r u) (psiPair N u) = compPS (v_r u) (ψ u) at (i, j)
  have hcomp_agree : ∀ N u i j, i + j ≤ N + 1 →
      c2 (compPS (v1 u) (psiPair v1 v2 N u).1 (psiPair v1 v2 N u).2) i j =
        c2 (compPS (v1 u) (ψ1 u) (ψ2 u)) i j ∧
      c2 (compPS (v2 u) (psiPair v1 v2 N u).1 (psiPair v1 v2 N u).2) i j =
        c2 (compPS (v2 u) (ψ1 u) (ψ2 u)) i j := by
    intro N u i j hij
    refine ⟨c2_compPS_congr_lt (hv_ord u).1 (hpair00 N u).1 (hpair00 N u).2 (hψ00 u).1 (hψ00 u).2
        (fun a b hab => (hψ_eq_pair N u a b (by omega)).1.symm)
        (fun a b hab => (hψ_eq_pair N u a b (by omega)).2.symm) i j hij,
      c2_compPS_congr_lt (hv_ord u).2 (hpair00 N u).1 (hpair00 N u).2 (hψ00 u).1 (hψ00 u).2
        (fun a b hab => (hψ_eq_pair N u a b (by omega)).1.symm)
        (fun a b hab => (hψ_eq_pair N u a b (by omega)).2.symm) i j hij⟩
  -- Integral formula for i + j ≥ 2 (using psiPair N for any N ≥ i + j - 1!)
  have hψ_int_eq : ∀ N t i j, 2 ≤ i + j → i + j ≤ N + 1 →
      c2 (ψ1 t) i j = ∫ u in (0 : ℝ)..t, c2 (compPS (v1 u) (psiPair v1 v2 N u).1 (psiPair v1 v2 N u).2) i j ∧
      c2 (ψ2 t) i j = ∫ u in (0 : ℝ)..t, c2 (compPS (v2 u) (psiPair v1 v2 N u).1 (psiPair v1 v2 N u).2) i j := by
    intro N t i j hge hle
    obtain ⟨M, hM⟩ : ∃ M, i + j = M + 2 := ⟨i + j - 2, by omega⟩
    have h1 : c2 (ψ1 t) i j = ∫ u in (0 : ℝ)..t, c2 (compPS (v1 u) (psiPair v1 v2 (M + 1) u).1 (psiPair v1 v2 (M + 1) u).2) i j := by
      simp only [ψ1, c2_mk2, hM, psiPair, ↓reduceIte]
    have h2 : c2 (ψ2 t) i j = ∫ u in (0 : ℝ)..t, c2 (compPS (v2 u) (psiPair v1 v2 (M + 1) u).1 (psiPair v1 v2 (M + 1) u).2) i j := by
      simp only [ψ2, c2_mk2, hM, psiPair, ↓reduceIte]
    refine ⟨h1.trans (intervalIntegral.integral_congr fun u _ => ?_),
      h2.trans (intervalIntegral.integral_congr fun u _ => ?_)⟩
    · exact (hcomp_agree (M + 1) u i j (by omega)).1.trans (hcomp_agree N u i j hle).1.symm
    · exact (hcomp_agree (M + 1) u i j (by omega)).2.trans (hcomp_agree N u i j hle).2.symm
  -- Property 2: HasDerivAt for all i, j, t
  have hψ_deriv1 : ∀ i j t, HasDerivAt (fun u => c2 (ψ1 u) i j) (c2 (compPS (v1 t) (ψ1 t) (ψ2 t)) i j) t := by
    intro i j t
    by_cases hij : i + j < 2
    · have hconst : (fun u => c2 (ψ1 u) i j) = fun _ => c2 X2 i j := by
        ext u; exact sub_eq_zero.mp ((hψ_ord u).1 i j hij)
      rw [hconst, hasOrderAtLeast_compPS (hv_ord t).1 (hψ00 t).1 (hψ00 t).2 i j hij]
      exact hasDerivAt_const t (c2 X2 i j)
    · have hge : 2 ≤ i + j := by omega
      let N := i + j - 1
      have hfun : (fun u => c2 (ψ1 u) i j) =
          fun u => ∫ s in (0 : ℝ)..u, c2 (compPS (v1 s) (psiPair v1 v2 N s).1 (psiPair v1 v2 N s).2) i j := by
        ext u; exact (hψ_int_eq N u i j hge (by omega)).1
      rw [hfun, ← (hcomp_agree N t i j (by omega)).1]
      have hcont := hcont_comp v1 (fun s => (psiPair v1 v2 N s).1) (fun s => (psiPair v1 v2 N s).2)
        hv1_cont (fun p q => (hpair_cont N p q).1) (fun p q => (hpair_cont N p q).2) i j
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hψ_deriv2 : ∀ i j t, HasDerivAt (fun u => c2 (ψ2 u) i j) (c2 (compPS (v2 t) (ψ1 t) (ψ2 t)) i j) t := by
    intro i j t
    by_cases hij : i + j < 2
    · have hconst : (fun u => c2 (ψ2 u) i j) = fun _ => c2 Y2 i j := by
        ext u; exact sub_eq_zero.mp ((hψ_ord u).2 i j hij)
      rw [hconst, hasOrderAtLeast_compPS (hv_ord t).2 (hψ00 t).1 (hψ00 t).2 i j hij]
      exact hasDerivAt_const t (c2 Y2 i j)
    · have hge : 2 ≤ i + j := by omega
      let N := i + j - 1
      have hfun : (fun u => c2 (ψ2 u) i j) =
          fun u => ∫ s in (0 : ℝ)..u, c2 (compPS (v2 s) (psiPair v1 v2 N s).1 (psiPair v1 v2 N s).2) i j := by
        ext u; exact (hψ_int_eq N u i j hge (by omega)).2
      rw [hfun, ← (hcomp_agree N t i j (by omega)).2]
      have hcont := hcont_comp v2 (fun s => (psiPair v1 v2 N s).1) (fun s => (psiPair v1 v2 N s).2)
        hv2_cont (fun p q => (hpair_cont N p q).1) (fun p q => (hpair_cont N p q).2) i j
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  -- Property 3: 10-line direct induction for S N ρ t ≤ 4 * ρ on t ∈ [0, 1]!
  let ρ : ℝ := min (R / 8) (R ^ 2 / (144 * Mv))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hq_le : 4 * ρ / R ≤ 1 / 2 := by
    have h1 : ρ ≤ R / 8 := min_le_left _ _
    rw [div_le_iff₀ hR]; linarith
  have hρ_quad : 288 * Mv * ρ ^ 2 / R ^ 2 ≤ 2 * ρ := by
    have h1 : ρ ≤ R ^ 2 / (144 * Mv) := min_le_right _ _
    have hMv_pos : 0 < Mv := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    calc 288 * Mv * ρ ^ 2 = (288 * Mv * ρ) * ρ := by ring
      _ ≤ (288 * Mv * (R ^ 2 / (144 * Mv))) * ρ := by gcongr
      _ = 2 * ρ * R ^ 2 := by field_simp [hMv_pos.ne']; ring
  let S : ℕ → ℝ → ℝ := fun N t =>
    ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ Finset.range (n + 1),
      (‖c2 (ψ1 t) p (n - p)‖ + ‖c2 (ψ2 t) p (n - p)‖)) * ρ ^ n
  have hS_bound : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, S N t ≤ 4 * ρ := by
    intro N
    induction N with
    | zero =>
      intro t _
      simp only [S, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
      positivity
    | succ N ih =>
      intro t ht
      cases N with
      | zero =>
        -- N + 1 = 1: S 1 t = 2 * ρ ≤ 4 * ρ
        simp only [S, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
        have h10 : c2 (ψ1 t) 1 0 = 1 := by
          have := (hψ_ord t).1 1 0 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact sub_eq_zero.mp this
        have h01 : c2 (ψ1 t) 0 1 = 0 := by
          have := (hψ_ord t).1 0 1 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact this
        have g10 : c2 (ψ2 t) 1 0 = 0 := by
          have := (hψ_ord t).2 1 0 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact this
        have g01 : c2 (ψ2 t) 0 1 = 1 := by
          have := (hψ_ord t).2 0 1 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact sub_eq_zero.mp this
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, h10, h01, g10, g01, norm_one, norm_zero]
        linarith
      | succ K =>
        -- Split S (K + 2) t into n = 1 (which is 2 * ρ) + sum over n ∈ Icc 2 (K + 2)
        have hIcc_split : Finset.Icc 1 (K + 2) = insert 1 (Finset.Icc 2 (K + 2)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 (K + 2) := by simp
        have hn1_val : (∑ p ∈ Finset.range 2, (‖c2 (ψ1 t) p (1 - p)‖ + ‖c2 (ψ2 t) p (1 - p)‖)) * ρ ^ 1 = 2 * ρ := by
          have h10 : c2 (ψ1 t) 1 0 = 1 := by
            have := (hψ_ord t).1 1 0 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact sub_eq_zero.mp this
          have h01 : c2 (ψ1 t) 0 1 = 0 := by
            have := (hψ_ord t).1 0 1 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact this
          have g10 : c2 (ψ2 t) 1 0 = 0 := by
            have := (hψ_ord t).2 1 0 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact this
          have g01 : c2 (ψ2 t) 0 1 = 1 := by
            have := (hψ_ord t).2 0 1 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact sub_eq_zero.mp this
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.sub_zero, Nat.sub_self, h10, h01, g10, g01, norm_one, norm_zero, pow_one]
          ring
        simp only [S, hIcc_split, Finset.sum_insert h1_notmem, hn1_val]
        -- Bound the n ∈ Icc 2 (K + 2) sum by 2 * ρ via integral over u ∈ [0, 1]!
        let g1 : ℝ → PS2 := fun u => (psiPair v1 v2 (K + 1) u).1
        let g2 : ℝ → PS2 := fun u => (psiPair v1 v2 (K + 1) u).2
        -- For every u ∈ [0, 1], norm2 (g1 u) ρ ρ ≤ 4 * ρ and norm2 (g2 u) ρ ρ ≤ 4 * ρ!
        have hg_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            Summable2 (g1 u) ρ ρ ∧ norm2 (g1 u) ρ ρ ≤ 4 * ρ ∧
            Summable2 (g2 u) ρ ρ ∧ norm2 (g2 u) ρ ρ ≤ 4 * ρ := by
          intro u hu
          let box : Finset (ℕ × ℕ) := Finset.range (K + 2) ×ˢ Finset.range (K + 2)
          have hsupp1 : ∀ p : ℕ × ℕ, p ∉ box → ‖c2 (g1 u) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 = 0 := by
            intro p hp
            have hgt : K + 1 < p.1 + p.2 := by
              simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
              omega
            rw [(psiPair_zero_gt v1 v2 (K + 1) u p.1 p.2 hgt).1, norm_zero, zero_mul, zero_mul]
          have hsupp2 : ∀ p : ℕ × ℕ, p ∉ box → ‖c2 (g2 u) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 = 0 := by
            intro p hp
            have hgt : K + 1 < p.1 + p.2 := by
              simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
              omega
            rw [(psiPair_zero_gt v1 v2 (K + 1) u p.1 p.2 hgt).2, norm_zero, zero_mul, zero_mul]
          have hs1 : Summable2 (g1 u) ρ ρ := summable_of_ne_finset_zero hsupp1
          have hs2 : Summable2 (g2 u) ρ ρ := summable_of_ne_finset_zero hsupp2
          have hsum_le_S : ∀ (which : Bool),
              ∑ p ∈ box, ‖c2 (if which then g1 u else g2 u) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 ≤ S (K + 1) u := by
            intro which
            -- Rewrite sum over box as sum over n ∈ Icc 1 (K + 1) of p ≤ n (dropping p = (0,0) and p.1+p.2 > K+1)
            let diag : Finset (ℕ × ℕ) := (Finset.Icc 1 (K + 1)).biUnion fun n =>
              (Finset.range (n + 1)).image fun p => (p, n - p)
            have hbox_eq : ∑ p ∈ box, ‖c2 (if which then g1 u else g2 u) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 =
                ∑ p ∈ diag, ‖c2 (if which then g1 u else g2 u) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 := by
              refine Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl) |>.symm
              · simp only [diag, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
                rcases hp with ⟨n, ⟨_, hn2⟩, a, ha, rfl⟩
                simp only [box, Finset.mem_product, Finset.mem_range]; omega
              · simp only [Finset.mem_sdiff, diag, Finset.mem_biUnion, Finset.mem_Icc,
                  Finset.mem_image, Finset.mem_range] at hp
                by_cases h0 : p.1 = 0 ∧ p.2 = 0
                · rcases h0 with ⟨h1, h2⟩
                  rw [h1, h2]
                  cases which
                  · simp [g2, (hpair00 (K + 1) u).2]
                  · simp [g1, (hpair00 (K + 1) u).1]
                · by_cases hgt : K + 1 < p.1 + p.2
                  · cases which
                    · simp [g2, (psiPair_zero_gt v1 v2 (K + 1) u p.1 p.2 hgt).2]
                    · simp [g1, (psiPair_zero_gt v1 v2 (K + 1) u p.1 p.2 hgt).1]
                  · exfalso; apply hp.2
                    exact ⟨p.1 + p.2, ⟨by omega, by omega⟩, p.1, by omega, Prod.ext rfl (by omega)⟩
            rw [hbox_eq]
            have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (K + 1) : Set ℕ)
                (fun n => (Finset.range (n + 1)).image fun p => (p, n - p)) := by
              intro n1 _ n2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
              rcases hx1 with ⟨a1, ha1, rfl⟩; rcases hx2 with ⟨a2, ha2, heq⟩
              simp only [Prod.mk.injEq] at heq; omega
            rw [Finset.sum_biUnion hdisj]
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := Finset.mem_Icc.mp hn
            rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).1), Finset.sum_mul]
            refine Finset.sum_le_sum fun p hp => ?_
            have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hadd : p + (n - p) = n := Nat.add_sub_of_le hp'
            rw [mul_assoc, ← pow_add, hadd]
            have hψ_pair := hψ_eq_pair (K + 1) u p (n - p) (by omega)
            cases which
            · simp only [Bool.false_eq_true, ↓reduceIte, g2, ← hψ_pair.2]
              have : 0 ≤ ‖c2 (ψ1 u) p (n - p)‖ := norm_nonneg _
              nlinarith [pow_nonneg hρ.le n]
            · simp only [↓reduceIte, g1, ← hψ_pair.1]
              have : 0 ≤ ‖c2 (ψ2 u) p (n - p)‖ := norm_nonneg _
              nlinarith [pow_nonneg hρ.le n]
          refine ⟨hs1, ?_, hs2, ?_⟩
          · unfold norm2; rw [tsum_eq_sum hsupp1]
            exact le_trans (by simpa using hsum_le_S true) (ih u hu)
          · unfold norm2; rw [tsum_eq_sum hsupp2]
            exact le_trans (by simpa using hsum_le_S false) (ih u hu)
        -- Pointwise bound on integrand at u ∈ [0, 1]
        let Fint : ℝ → ℝ := fun u =>
          ∑ n ∈ Finset.Icc 2 (K + 2),
            (∑ p ∈ Finset.range (n + 1),
              (‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ +
               ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖)) * ρ ^ n
        have hFint_cont : Continuous Fint := by
          refine continuous_finsetSum _ fun n _ => (continuous_finsetSum _ fun p _ => ?_).mul continuous_const
          refine Continuous.add ?_ ?_
          · exact (hcont_comp v1 g1 g2 hv1_cont (fun a b => (hpair_cont (K + 1) a b).1)
              (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm
          · exact (hcont_comp v2 g1 g2 hv2_cont (fun a b => (hpair_cont (K + 1) a b).1)
              (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm
        have hFint_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, Fint u ≤ 2 * ρ := by
          intro u hu
          obtain ⟨hs1, hn1, hs2, hn2⟩ := hg_norm u hu
          have hbound_one : ∀ (v : PS2), HasOrderAtLeast v 2 →
              (∀ a b, ‖c2 v a b‖ * R ^ (a + b) ≤ Mv) →
              ∑ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v (g1 u) (g2 u)) p (n - p)‖) * ρ ^ n ≤
                  144 * Mv * ρ ^ 2 / R ^ 2 := by
            intro v hv_o hv_b
            have hstep1 : ∑ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v (g1 u) (g2 u)) p (n - p)‖) * ρ ^ n ≤
                ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                    ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                      ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n := by
              have hpt_le : ∀ n ∈ Finset.Icc 2 (K + 2),
                  (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v (g1 u) (g2 u)) p (n - p)‖) * ρ ^ n ≤
                  ∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                    (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n) := by
                intro n hn
                have hn' := Finset.mem_Icc.mp hn
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun p hp => ?_
                have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                have hadd : p + (n - p) = n := Nat.add_sub_of_le hp'
                rw [c2_compPS_eq_sum_of_le (hpair00 (K + 1) u).1 (hpair00 (K + 1) u).2 (by omega : p + (n - p) ≤ K + 2)]
                calc ‖∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                        c2 v a b * c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n
                    ≤ (∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                        ‖c2 v a b * c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖) * ρ ^ n := by
                      gcongr
                      exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                  _ = ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                        (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
                      rw [norm_mul, mul_assoc]
                      by_cases hab : 2 ≤ a + b
                      · rw [if_pos hab]
                      · rw [if_neg hab, hv_o a b (by omega), norm_zero, zero_mul]
              refine le_trans (Finset.sum_le_sum hpt_le) ?_
              -- Swap the 4 sums!
              have hswap_inner : ∀ n ∈ Finset.Icc 2 (K + 2),
                  (∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                    (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n)) =
                  ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                    ∑ p ∈ Finset.range (n + 1),
                      (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n) := by
                intro n _
                calc _ = ∑ a ∈ Finset.range (K + 3), ∑ p ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (K + 3),
                          (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n) :=
                      Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
              rw [Finset.sum_congr rfl hswap_inner, Finset.sum_comm]
              refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
            refine le_trans hstep1 ?_
            -- Bound each (a, b) term by Mv * (4 * ρ / R) ^ (a + b)
            have hab_le : ∀ a b,
                (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                  (∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                    ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n) ≤
                Mv * (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) := by
              intro a b
              by_cases hab : 2 ≤ a + b
              · rw [if_pos hab, if_pos hab]
                obtain ⟨hsa, hna⟩ := summable2_pow hρ.le hρ.le hs1 a
                obtain ⟨hsb, hnb⟩ := summable2_pow hρ.le hρ.le hs2 b
                have hm := summable2_mul hρ.le hρ.le hsa hsb
                let diag2 : Finset (ℕ × ℕ) := (Finset.Icc 2 (K + 2)).biUnion fun n =>
                  (Finset.range (n + 1)).image fun p => (p, n - p)
                have hdisj2 : Set.PairwiseDisjoint (Finset.Icc 2 (K + 2) : Set ℕ)
                    (fun n => (Finset.range (n + 1)).image fun p => (p, n - p)) := by
                  intro n1 _ n2 _ hne
                  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
                  simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
                  rcases hx1 with ⟨a1, ha1, rfl⟩; rcases hx2 with ⟨a2, ha2, heq⟩
                  simp only [Prod.mk.injEq] at heq; omega
                have hsum_le_norm2 :
                    ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                      ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n ≤
                    norm2 (g1 u ^ a * g2 u ^ b) ρ ρ := by
                  have heq_diag : ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                        ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n =
                      ∑ x ∈ diag2, ‖c2 (g1 u ^ a * g2 u ^ b) x.1 x.2‖ * ρ ^ x.1 * ρ ^ x.2 := by
                    rw [Finset.sum_biUnion hdisj2]
                    refine Finset.sum_congr rfl fun n _ => ?_
                    rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).1)]
                    refine Finset.sum_congr rfl fun p hp => ?_
                    have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hp']
                  rw [heq_diag]
                  exact hm.1.sum_le_tsum diag2 fun _ _ => by positivity
                have hnorm_ab : norm2 (g1 u ^ a * g2 u ^ b) ρ ρ ≤ (4 * ρ) ^ (a + b) :=
                  calc norm2 (g1 u ^ a * g2 u ^ b) ρ ρ
                      ≤ norm2 (g1 u ^ a) ρ ρ * norm2 (g2 u ^ b) ρ ρ := hm.2
                    _ ≤ (norm2 (g1 u) ρ ρ) ^ a * (norm2 (g2 u) ρ ρ) ^ b :=
                        mul_le_mul hna hnb (norm2_nonneg _ hρ.le hρ.le) (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) a)
                    _ ≤ (4 * ρ) ^ a * (4 * ρ) ^ b :=
                        mul_le_mul (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn1 a)
                          (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn2 b)
                          (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) b) (by positivity)
                    _ = (4 * ρ) ^ (a + b) := (pow_add _ _ _).symm
                calc ‖c2 v a b‖ * ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                        ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n
                    ≤ ‖c2 v a b‖ * (4 * ρ) ^ (a + b) :=
                      mul_le_mul_of_nonneg_left (le_trans hsum_le_norm2 hnorm_ab) (norm_nonneg _)
                  _ = (‖c2 v a b‖ * R ^ (a + b)) * (4 * ρ / R) ^ (a + b) := by
                      rw [div_pow]; field_simp [hR.ne']
                  _ ≤ Mv * (4 * ρ / R) ^ (a + b) :=
                      mul_le_mul_of_nonneg_right (hv_b a b) (by positivity)
              · rw [if_neg hab, if_neg hab, zero_mul, mul_zero]
            calc ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                    ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                      ‖c2 (g1 u ^ a * g2 u ^ b) p (n - p)‖ * ρ ^ n
                ≤ ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                    Mv * (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) :=
                  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab_le a b
              _ = Mv * ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                    (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
              _ ≤ Mv * (9 * (4 * ρ / R) ^ 2) :=
                  mul_le_mul_of_nonneg_left (sum_pow_ge_two_le (by positivity) hq_le (K + 3)) (by linarith)
              _ = 144 * Mv * ρ ^ 2 / R ^ 2 := by ring
          have hFsplit : Fint u =
              (∑ n ∈ Finset.Icc 2 (K + 2), (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖) * ρ ^ n) +
              (∑ n ∈ Finset.Icc 2 (K + 2), (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖) * ρ ^ n) := by
            simp only [Fint, Finset.sum_add_distrib, add_mul]
          rw [hFsplit]
          have hb1 := hbound_one (v1 u) (hv_ord u).1 (fun a b => (hv_bound u hu a b).1)
          have hb2 := hbound_one (v2 u) (hv_ord u).2 (fun a b => (hv_bound u hu a b).2)
          have hdouble : 144 * Mv * ρ ^ 2 / R ^ 2 + 144 * Mv * ρ ^ 2 / R ^ 2 = 288 * Mv * ρ ^ 2 / R ^ 2 := by ring
          linarith
        -- Now pull the finite sum inside ∫ u in 0..1, Fint u ≤ 2 * ρ!
        have htail_le : ∑ n ∈ Finset.Icc 2 (K + 2),
            (∑ p ∈ Finset.range (n + 1), (‖c2 (ψ1 t) p (n - p)‖ + ‖c2 (ψ2 t) p (n - p)‖)) * ρ ^ n ≤
            ∫ u in (0 : ℝ)..1, Fint u := by
          have hint_term : ∀ n ∈ Finset.Icc 2 (K + 2), ∀ p ∈ Finset.range (n + 1),
              ‖c2 (ψ1 t) p (n - p)‖ + ‖c2 (ψ2 t) p (n - p)‖ ≤
              ∫ u in (0 : ℝ)..1, (‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ +
                ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖) := by
            intro n hn p hp
            have hn' := Finset.mem_Icc.mp hn
            have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hadd : p + (n - p) = n := Nat.add_sub_of_le hp'
            obtain ⟨h1, h2⟩ := hψ_int_eq (K + 1) t p (n - p) (by omega) (by omega)
            have hc1 := (hcont_comp v1 g1 g2 hv1_cont (fun a b => (hpair_cont (K + 1) a b).1)
              (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm
            have hc2 := (hcont_comp v2 g1 g2 hv2_cont (fun a b => (hpair_cont (K + 1) a b).1)
              (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm
            have hnorm_int : ∀ (f : ℝ → ℂ), Continuous f →
                ‖∫ u in (0 : ℝ)..t, f u‖ ≤ ∫ u in (0 : ℝ)..1, ‖f u‖ := by
              intro f hf
              have hstep1 := intervalIntegral.norm_integral_le_integral_norm ht.1 (f := f) (μ := MeasureTheory.volume)
              have hstep2 : (∫ u in (0 : ℝ)..t, ‖f u‖) + (∫ u in t..1, ‖f u‖) = ∫ u in (0 : ℝ)..1, ‖f u‖ :=
                intervalIntegral.integral_add_adjacent_intervals (hf.norm.intervalIntegrable 0 t)
                  (hf.norm.intervalIntegrable t 1)
              have hstep3 : 0 ≤ ∫ u in t..1, ‖f u‖ :=
                intervalIntegral.integral_nonneg ht.2 fun _ _ => norm_nonneg _
              linarith
            have hb1 : ‖c2 (ψ1 t) p (n - p)‖ ≤ ∫ u in (0 : ℝ)..1, ‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ := by
              rw [h1]
              exact hnorm_int _ (hcont_comp v1 g1 g2 hv1_cont (fun a b => (hpair_cont (K + 1) a b).1)
                (fun a b => (hpair_cont (K + 1) a b).2) p (n - p))
            have hb2 : ‖c2 (ψ2 t) p (n - p)‖ ≤ ∫ u in (0 : ℝ)..1, ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖ := by
              rw [h2]
              exact hnorm_int _ (hcont_comp v2 g1 g2 hv2_cont (fun a b => (hpair_cont (K + 1) a b).1)
                (fun a b => (hpair_cont (K + 1) a b).2) p (n - p))
            rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
            linarith
          calc ∑ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), (‖c2 (ψ1 t) p (n - p)‖ + ‖c2 (ψ2 t) p (n - p)‖)) * ρ ^ n
              ≤ ∑ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), ∫ u in (0 : ℝ)..1,
                  (‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ +
                   ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖)) * ρ ^ n := by
                refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
                  (Finset.sum_le_sum fun p hp => hint_term n hn p hp) (by positivity)
            _ = ∫ u in (0 : ℝ)..1, Fint u := by
                have hinner_int : ∀ n ∈ Finset.Icc 2 (K + 2),
                    (∑ p ∈ Finset.range (n + 1), ∫ u in (0 : ℝ)..1,
                      (‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ +
                       ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖)) * ρ ^ n =
                    ∫ u in (0 : ℝ)..1,
                      (∑ p ∈ Finset.range (n + 1),
                        (‖c2 (compPS (v1 u) (g1 u) (g2 u)) p (n - p)‖ +
                         ‖c2 (compPS (v2 u) (g1 u) (g2 u)) p (n - p)‖)) * ρ ^ n := by
                  intro n _
                  rw [← intervalIntegral.integral_finsetSum fun p _ => ?_, ← intervalIntegral.integral_mul_const]
                  exact ((hcont_comp v1 g1 g2 hv1_cont (fun a b => (hpair_cont (K + 1) a b).1)
                    (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm.add
                    (hcont_comp v2 g1 g2 hv2_cont (fun a b => (hpair_cont (K + 1) a b).1)
                    (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm).intervalIntegrable 0 1
                rw [Finset.sum_congr rfl hinner_int, ← intervalIntegral.integral_finsetSum]
                intro n _
                exact ((continuous_finsetSum _ fun p _ =>
                  (hcont_comp v1 g1 g2 hv1_cont (fun a b => (hpair_cont (K + 1) a b).1)
                    (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm.add
                  (hcont_comp v2 g1 g2 hv2_cont (fun a b => (hpair_cont (K + 1) a b).1)
                    (fun a b => (hpair_cont (K + 1) a b).2) p (n - p)).norm).mul continuous_const).intervalIntegrable 0 1
        have hint_le_2rho : ∫ u in (0 : ℝ)..1, Fint u ≤ 2 * ρ := by
          have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
            (hFint_cont.intervalIntegrable 0 1) ((continuous_const (y := 2 * ρ)).intervalIntegrable 0 1) hFint_le
          simpa using hmono
        linarith
  -- Deduce HasRadius2 (ψ1 1) and HasRadius2 (ψ2 1)!
  have hrad1 : HasRadius2 (ψ1 1) := by
    refine ⟨4 * ρ, ρ, by positivity, hρ, fun i j => ?_⟩
    by_cases h0 : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; rw [(hψ00 1).1, norm_zero, zero_mul]; positivity
    · have h1 : ‖c2 (ψ1 1) i j‖ * ρ ^ (i + j) ≤ S (i + j) 1 := by
        have hmem_n : i + j ∈ Finset.Icc 1 (i + j) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
        have hmem_p : i ∈ Finset.range (i + j + 1) := Finset.mem_range.mpr (by omega)
        have hinner : ‖c2 (ψ1 1) i j‖ ≤ ∑ p ∈ Finset.range (i + j + 1),
            (‖c2 (ψ1 1) p (i + j - p)‖ + ‖c2 (ψ2 1) p (i + j - p)‖) := by
          have hle_single := Finset.single_le_sum (f := fun p => ‖c2 (ψ1 1) p (i + j - p)‖ + ‖c2 (ψ2 1) p (i + j - p)‖)
            (fun _ _ => by positivity) hmem_p
          simp only [Nat.add_sub_cancel_left] at hle_single
          linarith [norm_nonneg (c2 (ψ2 1) i j)]
        have houter := Finset.single_le_sum
          (f := fun n => (∑ p ∈ Finset.range (n + 1), (‖c2 (ψ1 1) p (n - p)‖ + ‖c2 (ψ2 1) p (n - p)‖)) * ρ ^ n)
          (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hmem_n
        exact le_trans (mul_le_mul_of_nonneg_right hinner (by positivity)) houter
      exact le_trans h1 (hS_bound (i + j) 1 ⟨by norm_num, le_refl _⟩)
  have hrad2 : HasRadius2 (ψ2 1) := by
    refine ⟨4 * ρ, ρ, by positivity, hρ, fun i j => ?_⟩
    by_cases h0 : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; rw [(hψ00 1).2, norm_zero, zero_mul]; positivity
    · have h1 : ‖c2 (ψ2 1) i j‖ * ρ ^ (i + j) ≤ S (i + j) 1 := by
        have hmem_n : i + j ∈ Finset.Icc 1 (i + j) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
        have hmem_p : i ∈ Finset.range (i + j + 1) := Finset.mem_range.mpr (by omega)
        have hinner : ‖c2 (ψ2 1) i j‖ ≤ ∑ p ∈ Finset.range (i + j + 1),
            (‖c2 (ψ1 1) p (i + j - p)‖ + ‖c2 (ψ2 1) p (i + j - p)‖) := by
          have hle_single := Finset.single_le_sum (f := fun p => ‖c2 (ψ1 1) p (i + j - p)‖ + ‖c2 (ψ2 1) p (i + j - p)‖)
            (fun _ _ => by positivity) hmem_p
          simp only [Nat.add_sub_cancel_left] at hle_single
          linarith [norm_nonneg (c2 (ψ1 1) i j)]
        have houter := Finset.single_le_sum
          (f := fun n => (∑ p ∈ Finset.range (n + 1), (‖c2 (ψ1 1) p (n - p)‖ + ‖c2 (ψ2 1) p (n - p)‖)) * ρ ^ n)
          (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hmem_n
        exact le_trans (mul_le_mul_of_nonneg_right hinner (by positivity)) houter
      exact le_trans h1 (hS_bound (i + j) 1 ⟨by norm_num, le_refl _⟩)
  exact ⟨ψ1, ψ2, hψ_init.1, hψ_init.2, hψ_ord, hψ_deriv1, hψ_deriv2, hrad1, hrad2⟩

/-- **Holomorphic Moser's Trick in `Conv2`**:
If `px F0 = D * A0`, `py F0 = D * B0`, `px (F1 - F0) = D * δA`, `py (F1 - F0) = D * δB`,
`F1 - F0 = D * C`, every degree-`M` monomial lies in `(A0, B0)`, and `δA, δB, C` vanish to
order `≥ M + 2`, then there exists `(ψ1, ψ2) : Conv2 × Conv2` with `ψ1 = X2 + O(2)`,
`ψ2 = Y2 + O(2)` such that `compPS F1.1 ψ1.1 ψ2.1 = F0.1`. -/
theorem moser_trick {F0 F1 D A0 B0 δA δB C : Conv2} {M : ℕ}
    (hpx0 : px F0 = D * A0) (hpy0 : py F0 = D * B0)
    (hpxd : px (F1 - F0) = D * δA) (hpyd : py (F1 - F0) = D * δB)
    (hdiff : F1 - F0 = D * C)
    (hspan : ∀ a : Fin (M + 1), ∃ u w : Conv2,
      (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M - a.1) = u * A0 + w * B0)
    (hδA : HasOrderAtLeast δA.1 (M + 2))
    (hδB : HasOrderAtLeast δB.1 (M + 2))
    (hC : HasOrderAtLeast C.1 (M + 2)) :
    ∃ ψ1 ψ2 : Conv2,
      HasOrderAtLeast (ψ1.1 - X2) 2 ∧ HasOrderAtLeast (ψ2.1 - Y2) 2 ∧
      compPS F1.1 ψ1.1 ψ2.1 = F0.1 := by
  obtain ⟨v1, v2, Mv, R, hMv, hR, hv1_c, hv2_c, hv_ord, hv_hom, hv_bd⟩ :=
    moser_vector_field hspan hδA hδB hC
  obtain ⟨ψ1, ψ2, hψ1_0, hψ2_0, hψ_ord, hψ_d1, hψ_d2, hrad1, hrad2⟩ :=
    moser_ode_flow hMv hR hv1_c hv2_c hv_ord hv_bd
  refine ⟨⟨ψ1 1, hrad1⟩, ⟨ψ2 1, hrad2⟩, (hψ_ord 1).1, (hψ_ord 1).2, ?_⟩
  let Ft : ℝ → PS2 := fun u => F0.1 + C2 (u : ℂ) * (F1.1 - F0.1)
  have hψ00 : ∀ t, c2 (ψ1 t) 0 0 = 0 ∧ c2 (ψ2 t) 0 0 = 0 := by
    intro t
    have h1 := (hψ_ord t).1 0 0 (by omega); rw [c2_sub, c2_X2] at h1; simp at h1
    have h2 := (hψ_ord t).2 0 0 (by omega); rw [c2_sub, c2_Y2] at h2; simp at h2
    exact ⟨h1, h2⟩
  have hconst_coeff : ∀ i j, c2 (compPS (Ft 1) (ψ1 1) (ψ2 1)) i j = c2 (compPS (Ft 0) (ψ1 0) (ψ2 0)) i j := by
    intro i j
    have hderiv0 : ∀ t : ℝ, HasDerivAt (fun u => c2 (compPS (Ft u) (ψ1 u) (ψ2 u)) i j) 0 t := by
      intro t
      let ψ1' : ℝ → PS2 := fun u => compPS (v1 u) (ψ1 u) (ψ2 u)
      let ψ2' : ℝ → PS2 := fun u => compPS (v2 u) (ψ1 u) (ψ2 u)
      have hψ1'_0 : c2 (ψ1' t) 0 0 = 0 :=
        hasOrderAtLeast_compPS (hv_ord t).1 (hψ00 t).1 (hψ00 t).2 0 0 (by omega)
      have hψ2'_0 : c2 (ψ2' t) 0 0 = 0 :=
        hasOrderAtLeast_compPS (hv_ord t).2 (hψ00 t).1 (hψ00 t).2 0 0 (by omega)
      have hd := hasDerivAt_c2_compPS_homotopy (F0 := F0.1) (F1 := F1.1)
        (hψ00 t).1 (hψ00 t).2 hψ1'_0 hψ2'_0 (fun a b => hψ_d1 a b t) (fun a b => hψ_d2 a b t) i j
      refine hd.congr_deriv ?_
      -- Show the derivative inside c2 is 0 via compPS of the homological equation!
      have hhom_F : (F1.1 - F0.1) + pxPS (Ft t) * v1 t + pyPS (Ft t) * v2 t = 0 := by
        have hpxF : pxPS (Ft t) = D.1 * (A0.1 + C2 (t : ℂ) * δA.1) := by
          have h1 : pxPS F0.1 = D.1 * A0.1 := congrArg Subtype.val hpx0
          have h2 : pxPS (F1.1 - F0.1) = D.1 * δA.1 := congrArg Subtype.val hpxd
          have h3 : pxPS (Ft t) = pxPS F0.1 + C2 (t : ℂ) * pxPS (F1.1 - F0.1) := by
            apply c2_ext; intro p q; simp only [Ft, c2_pxPS, c2_add, c2_C2_mul]; ring
          rw [h3, h1, h2]; ring
        have hpyF : pyPS (Ft t) = D.1 * (B0.1 + C2 (t : ℂ) * δB.1) := by
          have h1 : pyPS F0.1 = D.1 * B0.1 := congrArg Subtype.val hpy0
          have h2 : pyPS (F1.1 - F0.1) = D.1 * δB.1 := congrArg Subtype.val hpyd
          have h3 : pyPS (Ft t) = pyPS F0.1 + C2 (t : ℂ) * pyPS (F1.1 - F0.1) := by
            apply c2_ext; intro p q; simp only [Ft, c2_pyPS, c2_add, c2_C2_mul]; ring
          rw [h3, h1, h2]; ring
        have hCeq : F1.1 - F0.1 = D.1 * C.1 := congrArg Subtype.val hdiff
        rw [hpxF, hpyF, hCeq]
        calc D.1 * C.1 + D.1 * (A0.1 + C2 (t : ℂ) * δA.1) * v1 t + D.1 * (B0.1 + C2 (t : ℂ) * δB.1) * v2 t
            = D.1 * (v1 t * (A0.1 + C2 (t : ℂ) * δA.1) + v2 t * (B0.1 + C2 (t : ℂ) * δB.1) + C.1) := by ring
          _ = D.1 * 0 := by rw [hv_hom t]
          _ = 0 := mul_zero _
      have hcomp_zero : compPS (F1.1 - F0.1) (ψ1 t) (ψ2 t) +
          compPS (pxPS (Ft t)) (ψ1 t) (ψ2 t) * ψ1' t +
          compPS (pyPS (Ft t)) (ψ1 t) (ψ2 t) * ψ2' t = 0 := by
        simp only [ψ1', ψ2']
        rw [← compPS_mul (hψ00 t).1 (hψ00 t).2, ← compPS_mul (hψ00 t).1 (hψ00 t).2,
          ← compPS_add, ← compPS_add, hhom_F, compPS_zero]
      rw [hcomp_zero, c2_zero]
    exact is_const_of_deriv_eq_zero (fun t => (hderiv0 t).differentiableAt)
      (fun t => (hderiv0 t).deriv) 1 0
  apply c2_ext; intro i j
  have h := hconst_coeff i j
  have hFt1 : Ft 1 = F1.1 := by
    simp only [Ft, Complex.ofReal_one]
    have h1 : C2 (1 : ℂ) = 1 := by simp [C2]
    rw [h1, one_mul]; ring
  have hFt0 : Ft 0 = F0.1 := by
    simp only [Ft, Complex.ofReal_zero]
    have h0 : C2 (0 : ℂ) = 0 := by simp [C2]
    rw [h0, zero_mul, add_zero]
  rw [hFt1, hFt0, hψ1_0, hψ2_0, compPS_id] at h
  exact h

/-! ### Holomorphic Inverse in `Conv2` (15-line degree recursion + `S N ≤ 4 * ρ`) -/

/-- Degree-`N` polynomial truncation of the formal right inverse of `(X2 + h1, Y2 + h2)`. -/
noncomputable def phiPair (h1 h2 : PS2) : ℕ → PS2 × PS2
  | 0 => (0, 0)
  | 1 => (X2, Y2)
  | N + 2 =>
    let prev := phiPair h1 h2 (N + 1)
    (mk2 fun i j => if i + j = N + 2 then -c2 (compPS h1 prev.1 prev.2) i j else c2 prev.1 i j,
     mk2 fun i j => if i + j = N + 2 then -c2 (compPS h2 prev.1 prev.2) i j else c2 prev.2 i j)

lemma phiPair_zero_gt (h1 h2 : PS2) :
    ∀ N i j, N < i + j → c2 (phiPair h1 h2 N).1 i j = 0 ∧ c2 (phiPair h1 h2 N).2 i j = 0 := by
  intro N
  induction N with
  | zero => intro i j _; simp [phiPair]
  | succ N ih =>
    cases N with
    | zero => intro i j hij; simp only [phiPair, c2_X2, c2_Y2]; exact ⟨if_neg (by omega), if_neg (by omega)⟩
    | succ M =>
      intro i j hij
      simp only [phiPair, c2_mk2, if_neg (by omega : ¬ (i + j = M + 2))]
      exact ih i j (by omega)

lemma phiPair_stable (h1 h2 : PS2) :
    ∀ M N, N ≤ M → ∀ i j, i + j ≤ N →
      c2 (phiPair h1 h2 M).1 i j = c2 (phiPair h1 h2 N).1 i j ∧
      c2 (phiPair h1 h2 M).2 i j = c2 (phiPair h1 h2 N).2 i j := by
  intro M
  induction M with
  | zero =>
    intro N hNM _ _ _; have hN0 : N = 0 := by omega
    subst hN0; exact ⟨rfl, rfl⟩
  | succ K ih =>
    intro N hNM i j hij
    by_cases hEq : N = K + 1
    · subst hEq; exact ⟨rfl, rfl⟩
    · have hNK : N ≤ K := by omega
      cases K with
      | zero =>
        have hN0 : N = 0 := by omega
        subst hN0
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst hi; subst hj; simp [phiPair, c2_X2, c2_Y2]
      | succ K' =>
        simp only [phiPair, c2_mk2, if_neg (by omega : ¬ (i + j = K' + 2))]
        exact ih N hNK i j hij

/-- **Right inverse in `Conv2`** for `(ψ1, ψ2) = (X2 + h1, Y2 + h2)` with `h1, h2` of order `≥ 2`. -/
lemma conv2_right_inverse {ψ1 ψ2 : Conv2}
    (h1 : HasOrderAtLeast (ψ1.1 - X2) 2) (h2 : HasOrderAtLeast (ψ2.1 - Y2) 2) :
    ∃ φ1 φ2 : Conv2,
      HasOrderAtLeast (φ1.1 - X2) 2 ∧ HasOrderAtLeast (φ2.1 - Y2) 2 ∧
      compPS ψ1.1 φ1.1 φ2.1 = X2 ∧ compPS ψ2.1 φ1.1 φ2.1 = Y2 := by
  let k1 : PS2 := ψ1.1 - X2
  let k2 : PS2 := ψ2.1 - Y2
  have hk1_rad : HasRadius2 k1 := conv2Subring.sub_mem ψ1.2 hasRadius2_X2
  have hk2_rad : HasRadius2 k2 := conv2Subring.sub_mem ψ2.2 hasRadius2_Y2
  obtain ⟨C1, r1, hC1, hr1, hb1⟩ := hk1_rad
  obtain ⟨C2', r2, hC2, hr2, hb2⟩ := hk2_rad
  let Mv : ℝ := max C1 C2' + 1
  let R : ℝ := min r1 r2
  have hMv : 1 ≤ Mv := by
    have : 0 ≤ max C1 C2' := le_trans hC1 (le_max_left C1 C2')
    simp only [Mv]; linarith
  have hR : 0 < R := lt_min hr1 hr2
  have hbk1 : ∀ a b, ‖c2 k1 a b‖ * R ^ (a + b) ≤ Mv := fun a b =>
    calc ‖c2 k1 a b‖ * R ^ (a + b) ≤ ‖c2 k1 a b‖ * r1 ^ (a + b) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (min_le_left _ _) _) (norm_nonneg _)
      _ ≤ C1 := hb1 a b
      _ ≤ Mv := by simp only [Mv]; linarith [le_max_left C1 C2']
  have hbk2 : ∀ a b, ‖c2 k2 a b‖ * R ^ (a + b) ≤ Mv := fun a b =>
    calc ‖c2 k2 a b‖ * R ^ (a + b) ≤ ‖c2 k2 a b‖ * r2 ^ (a + b) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (min_le_right _ _) _) (norm_nonneg _)
      _ ≤ C2' := hb2 a b
      _ ≤ Mv := by simp only [Mv]; linarith [le_max_right C1 C2']
  let φ1PS : PS2 := mk2 fun i j => c2 (phiPair k1 k2 (i + j)).1 i j
  let φ2PS : PS2 := mk2 fun i j => c2 (phiPair k1 k2 (i + j)).2 i j
  have hφ_eq : ∀ N i j, i + j ≤ N →
      c2 φ1PS i j = c2 (phiPair k1 k2 N).1 i j ∧ c2 φ2PS i j = c2 (phiPair k1 k2 N).2 i j := by
    intro N i j hij
    simp only [φ1PS, φ2PS, c2_mk2]
    exact ⟨(phiPair_stable k1 k2 N (i + j) hij i j (le_refl _)).1.symm,
      (phiPair_stable k1 k2 N (i + j) hij i j (le_refl _)).2.symm⟩
  have hφ_ord : HasOrderAtLeast (φ1PS - X2) 2 ∧ HasOrderAtLeast (φ2PS - Y2) 2 := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [c2_sub, (hφ_eq 1 i j (by omega)).1]; simp [phiPair]
    · rw [c2_sub, (hφ_eq 1 i j (by omega)).2]; simp [phiPair]
  have hφ00 : c2 φ1PS 0 0 = 0 ∧ c2 φ2PS 0 0 = 0 := by
    have h1' := hφ_ord.1 0 0 (by omega); rw [c2_sub, c2_X2] at h1'; simp at h1'
    have h2' := hφ_ord.2 0 0 (by omega); rw [c2_sub, c2_Y2] at h2'; simp at h2'
    exact ⟨h1', h2'⟩
  have hpair00 : ∀ N, c2 (phiPair k1 k2 N).1 0 0 = 0 ∧ c2 (phiPair k1 k2 N).2 0 0 = 0 := by
    intro N; have h := hφ_eq N 0 0 (Nat.zero_le N)
    exact ⟨h.1.symm.trans hφ00.1, h.2.symm.trans hφ00.2⟩
  have hcomp_agree : ∀ N i j, i + j ≤ N + 1 →
      c2 (compPS k1 (phiPair k1 k2 N).1 (phiPair k1 k2 N).2) i j = c2 (compPS k1 φ1PS φ2PS) i j ∧
      c2 (compPS k2 (phiPair k1 k2 N).1 (phiPair k1 k2 N).2) i j = c2 (compPS k2 φ1PS φ2PS) i j := by
    intro N i j hij
    exact ⟨c2_compPS_congr_lt h1 (hpair00 N).1 (hpair00 N).2 hφ00.1 hφ00.2
        (fun a b hab => (hφ_eq N a b (by omega)).1.symm)
        (fun a b hab => (hφ_eq N a b (by omega)).2.symm) i j hij,
      c2_compPS_congr_lt h2 (hpair00 N).1 (hpair00 N).2 hφ00.1 hφ00.2
        (fun a b hab => (hφ_eq N a b (by omega)).1.symm)
        (fun a b hab => (hφ_eq N a b (by omega)).2.symm) i j hij⟩
  -- Formal inverse identity: compPS ψ1 φ1 φ2 = X2 and compPS ψ2 φ1 φ2 = Y2
  have hinv1 : compPS ψ1.1 φ1PS φ2PS = X2 := by
    have hsplit : ψ1.1 = X2 + k1 := by simp only [k1]; ring
    rw [hsplit, compPS_add, compPS_X2 hφ00.1]
    apply c2_ext; intro i j
    rw [c2_add]
    by_cases hij : i + j < 2
    · rw [hasOrderAtLeast_compPS h1 hφ00.1 hφ00.2 i j hij, add_zero]
      exact sub_eq_zero.mp (hφ_ord.1 i j hij)
    · obtain ⟨M, hM⟩ : ∃ M, i + j = M + 2 := ⟨i + j - 2, by omega⟩
      have hφ_def : c2 φ1PS i j = -c2 (compPS k1 (phiPair k1 k2 (M + 1)).1 (phiPair k1 k2 (M + 1)).2) i j := by
        simp only [φ1PS, c2_mk2, hM, phiPair, ↓reduceIte]
      rw [hφ_def, (hcomp_agree (M + 1) i j (by omega)).1, neg_add_cancel, c2_X2, if_neg (by omega)]
  have hinv2 : compPS ψ2.1 φ1PS φ2PS = Y2 := by
    have hsplit : ψ2.1 = Y2 + k2 := by simp only [k2]; ring
    rw [hsplit, compPS_add, compPS_Y2 hφ00.2]
    apply c2_ext; intro i j
    rw [c2_add]
    by_cases hij : i + j < 2
    · rw [hasOrderAtLeast_compPS h2 hφ00.1 hφ00.2 i j hij, add_zero]
      exact sub_eq_zero.mp (hφ_ord.2 i j hij)
    · obtain ⟨M, hM⟩ : ∃ M, i + j = M + 2 := ⟨i + j - 2, by omega⟩
      have hφ_def : c2 φ2PS i j = -c2 (compPS k2 (phiPair k1 k2 (M + 1)).1 (phiPair k1 k2 (M + 1)).2) i j := by
        simp only [φ2PS, c2_mk2, hM, phiPair, ↓reduceIte]
      rw [hφ_def, (hcomp_agree (M + 1) i j (by omega)).2, neg_add_cancel, c2_Y2, if_neg (by omega)]
  -- Convergence: S N ≤ 4 * ρ by induction on N!
  let ρ : ℝ := min (R / 8) (R ^ 2 / (144 * Mv))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hq_le : 4 * ρ / R ≤ 1 / 2 := by
    have h1' : ρ ≤ R / 8 := min_le_left _ _
    rw [div_le_iff₀ hR]; linarith
  have hρ_quad : 288 * Mv * ρ ^ 2 / R ^ 2 ≤ 2 * ρ := by
    have h1' : ρ ≤ R ^ 2 / (144 * Mv) := min_le_right _ _
    have hMv_pos : 0 < Mv := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    calc 288 * Mv * ρ ^ 2 = (288 * Mv * ρ) * ρ := by ring
      _ ≤ (288 * Mv * (R ^ 2 / (144 * Mv))) * ρ := by gcongr
      _ = 2 * ρ * R ^ 2 := by field_simp [hMv_pos.ne']; ring
  let S : ℕ → ℝ := fun N =>
    ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ Finset.range (n + 1),
      (‖c2 φ1PS p (n - p)‖ + ‖c2 φ2PS p (n - p)‖)) * ρ ^ n
  have hS_bound : ∀ N : ℕ, S N ≤ 4 * ρ := by
    intro N
    induction N with
    | zero => simp only [S, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]; positivity
    | succ N ih =>
      cases N with
      | zero =>
        simp only [S, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
        have h10 : c2 φ1PS 1 0 = 1 := by
          have := hφ_ord.1 1 0 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact sub_eq_zero.mp this
        have h01 : c2 φ1PS 0 1 = 0 := by
          have := hφ_ord.1 0 1 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact this
        have g10 : c2 φ2PS 1 0 = 0 := by
          have := hφ_ord.2 1 0 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact this
        have g01 : c2 φ2PS 0 1 = 1 := by
          have := hφ_ord.2 0 1 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact sub_eq_zero.mp this
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, h10, h01, g10, g01, norm_one, norm_zero]
        linarith
      | succ K =>
        have hIcc_split : Finset.Icc 1 (K + 2) = insert 1 (Finset.Icc 2 (K + 2)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 (K + 2) := by simp
        have hn1_val : (∑ p ∈ Finset.range 2, (‖c2 φ1PS p (1 - p)‖ + ‖c2 φ2PS p (1 - p)‖)) * ρ ^ 1 = 2 * ρ := by
          have h10 : c2 φ1PS 1 0 = 1 := by
            have := hφ_ord.1 1 0 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact sub_eq_zero.mp this
          have h01 : c2 φ1PS 0 1 = 0 := by
            have := hφ_ord.1 0 1 (by omega); rw [c2_sub, c2_X2] at this; simp at this; exact this
          have g10 : c2 φ2PS 1 0 = 0 := by
            have := hφ_ord.2 1 0 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact this
          have g01 : c2 φ2PS 0 1 = 1 := by
            have := hφ_ord.2 0 1 (by omega); rw [c2_sub, c2_Y2] at this; simp at this; exact sub_eq_zero.mp this
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.sub_zero, Nat.sub_self, h10, h01, g10, g01, norm_one, norm_zero, pow_one]
          ring
        simp only [S, hIcc_split, Finset.sum_insert h1_notmem, hn1_val]
        let g1 : PS2 := (phiPair k1 k2 (K + 1)).1
        let g2 : PS2 := (phiPair k1 k2 (K + 1)).2
        let box : Finset (ℕ × ℕ) := Finset.range (K + 2) ×ˢ Finset.range (K + 2)
        have hsupp1 : ∀ p : ℕ × ℕ, p ∉ box → ‖c2 g1 p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 = 0 := by
          intro p hp
          have hgt : K + 1 < p.1 + p.2 := by
            simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp; omega
          rw [(phiPair_zero_gt k1 k2 (K + 1) p.1 p.2 hgt).1, norm_zero, zero_mul, zero_mul]
        have hsupp2 : ∀ p : ℕ × ℕ, p ∉ box → ‖c2 g2 p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 = 0 := by
          intro p hp
          have hgt : K + 1 < p.1 + p.2 := by
            simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp; omega
          rw [(phiPair_zero_gt k1 k2 (K + 1) p.1 p.2 hgt).2, norm_zero, zero_mul, zero_mul]
        have hs1 : Summable2 g1 ρ ρ := summable_of_ne_finset_zero hsupp1
        have hs2 : Summable2 g2 ρ ρ := summable_of_ne_finset_zero hsupp2
        have hsum_le_S : ∀ (which : Bool),
            ∑ p ∈ box, ‖c2 (if which then g1 else g2) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 ≤ S (K + 1) := by
          intro which
          let diag : Finset (ℕ × ℕ) := (Finset.Icc 1 (K + 1)).biUnion fun n =>
            (Finset.range (n + 1)).image fun p => (p, n - p)
          have hbox_eq : ∑ p ∈ box, ‖c2 (if which then g1 else g2) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 =
              ∑ p ∈ diag, ‖c2 (if which then g1 else g2) p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 := by
            refine (Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl)).symm
            · simp only [diag, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
              rcases hp with ⟨n, ⟨_, hn2⟩, a, ha, rfl⟩
              simp only [box, Finset.mem_product, Finset.mem_range]; omega
            · simp only [Finset.mem_sdiff, diag, Finset.mem_biUnion, Finset.mem_Icc,
                Finset.mem_image, Finset.mem_range] at hp
              by_cases h0 : p.1 = 0 ∧ p.2 = 0
              · rcases h0 with ⟨ha, hb⟩; rw [ha, hb]
                cases which
                · simp [g2, (hpair00 (K + 1)).2]
                · simp [g1, (hpair00 (K + 1)).1]
              · by_cases hgt : K + 1 < p.1 + p.2
                · cases which
                  · simp [g2, (phiPair_zero_gt k1 k2 (K + 1) p.1 p.2 hgt).2]
                  · simp [g1, (phiPair_zero_gt k1 k2 (K + 1) p.1 p.2 hgt).1]
                · exfalso; apply hp.2
                  exact ⟨p.1 + p.2, ⟨by omega, by omega⟩, p.1, by omega, Prod.ext rfl (by omega)⟩
          rw [hbox_eq]
          have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (K + 1) : Set ℕ)
              (fun n => (Finset.range (n + 1)).image fun p => (p, n - p)) := by
            intro n1 _ n2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
            rcases hx1 with ⟨a1, ha1, rfl⟩; rcases hx2 with ⟨a2, ha2, heq⟩
            simp only [Prod.mk.injEq] at heq; omega
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_Icc.mp hn
          rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).1), Finset.sum_mul]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hp']
          have hφp := hφ_eq (K + 1) p (n - p) (by omega)
          cases which
          · simp only [Bool.false_eq_true, ↓reduceIte, g2, ← hφp.2]
            nlinarith [norm_nonneg (c2 φ1PS p (n - p)), pow_nonneg hρ.le n]
          · simp only [↓reduceIte, g1, ← hφp.1]
            nlinarith [norm_nonneg (c2 φ2PS p (n - p)), pow_nonneg hρ.le n]
        have hn1 : norm2 g1 ρ ρ ≤ 4 * ρ := by
          unfold norm2; rw [tsum_eq_sum hsupp1]; exact le_trans (by simpa using hsum_le_S true) ih
        have hn2 : norm2 g2 ρ ρ ≤ 4 * ρ := by
          unfold norm2; rw [tsum_eq_sum hsupp2]; exact le_trans (by simpa using hsum_le_S false) ih
        have hbound_one : ∀ (v : PS2), HasOrderAtLeast v 2 → (∀ a b, ‖c2 v a b‖ * R ^ (a + b) ≤ Mv) →
            ∑ n ∈ Finset.Icc 2 (K + 2),
              (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v g1 g2) p (n - p)‖) * ρ ^ n ≤
                144 * Mv * ρ ^ 2 / R ^ 2 := by
          intro v hv_o hv_b
          have hstep1 : ∑ n ∈ Finset.Icc 2 (K + 2),
              (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v g1 g2) p (n - p)‖) * ρ ^ n ≤
              ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                  ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                    ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n := by
            have hpt_le : ∀ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS v g1 g2) p (n - p)‖) * ρ ^ n ≤
                ∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n) := by
              intro n hn; have hn' := Finset.mem_Icc.mp hn
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
              have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              rw [c2_compPS_eq_sum_of_le (hpair00 (K + 1)).1 (hpair00 (K + 1)).2 (by omega : p + (n - p) ≤ K + 2)]
              calc ‖∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                      c2 v a b * c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n
                  ≤ (∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                      ‖c2 v a b * c2 (g1 ^ a * g2 ^ b) p (n - p)‖) * ρ ^ n := by
                    gcongr
                    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                _ = ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                      (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
                    rw [norm_mul, mul_assoc]
                    by_cases hab : 2 ≤ a + b
                    · rw [if_pos hab]
                    · rw [if_neg hab, hv_o a b (by omega), norm_zero, zero_mul]
            refine le_trans (Finset.sum_le_sum hpt_le) ?_
            have hswap_inner : ∀ n ∈ Finset.Icc 2 (K + 2),
                (∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n)) =
                ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  ∑ p ∈ Finset.range (n + 1),
                    (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n) := by
              intro n _
              calc _ = ∑ a ∈ Finset.range (K + 3), ∑ p ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (K + 3),
                        (if 2 ≤ a + b then ‖c2 v a b‖ else 0) * (‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n) :=
                    Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [Finset.sum_congr rfl hswap_inner, Finset.sum_comm]
            refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
          refine le_trans hstep1 ?_
          have hab_le : ∀ a b,
              (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                (∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                  ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n) ≤
              Mv * (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) := by
            intro a b
            by_cases hab : 2 ≤ a + b
            · rw [if_pos hab, if_pos hab]
              obtain ⟨hsa, hna⟩ := summable2_pow hρ.le hρ.le hs1 a
              obtain ⟨hsb, hnb⟩ := summable2_pow hρ.le hρ.le hs2 b
              have hm := summable2_mul hρ.le hρ.le hsa hsb
              let diag2 : Finset (ℕ × ℕ) := (Finset.Icc 2 (K + 2)).biUnion fun n =>
                (Finset.range (n + 1)).image fun p => (p, n - p)
              have hdisj2 : Set.PairwiseDisjoint (Finset.Icc 2 (K + 2) : Set ℕ)
                  (fun n => (Finset.range (n + 1)).image fun p => (p, n - p)) := by
                intro n1 _ n2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
                rcases hx1 with ⟨a1, ha1, rfl⟩; rcases hx2 with ⟨a2, ha2, heq⟩
                simp only [Prod.mk.injEq] at heq; omega
              have hsum_le_norm2 :
                  ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                    ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n ≤ norm2 (g1 ^ a * g2 ^ b) ρ ρ := by
                have heq_diag : ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                      ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n =
                    ∑ x ∈ diag2, ‖c2 (g1 ^ a * g2 ^ b) x.1 x.2‖ * ρ ^ x.1 * ρ ^ x.2 := by
                  rw [Finset.sum_biUnion hdisj2]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).1)]
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hp']
                rw [heq_diag]; exact hm.1.sum_le_tsum diag2 fun _ _ => by positivity
              have hnorm_ab : norm2 (g1 ^ a * g2 ^ b) ρ ρ ≤ (4 * ρ) ^ (a + b) :=
                calc norm2 (g1 ^ a * g2 ^ b) ρ ρ
                    ≤ norm2 (g1 ^ a) ρ ρ * norm2 (g2 ^ b) ρ ρ := hm.2
                  _ ≤ (norm2 g1 ρ ρ) ^ a * (norm2 g2 ρ ρ) ^ b :=
                      mul_le_mul hna hnb (norm2_nonneg _ hρ.le hρ.le) (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) a)
                  _ ≤ (4 * ρ) ^ a * (4 * ρ) ^ b :=
                      mul_le_mul (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn1 a)
                        (pow_le_pow_left₀ (norm2_nonneg _ hρ.le hρ.le) hn2 b)
                        (pow_nonneg (norm2_nonneg _ hρ.le hρ.le) b) (by positivity)
                  _ = (4 * ρ) ^ (a + b) := (pow_add _ _ _).symm
              calc ‖c2 v a b‖ * ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                      ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n
                  ≤ ‖c2 v a b‖ * (4 * ρ) ^ (a + b) :=
                    mul_le_mul_of_nonneg_left (le_trans hsum_le_norm2 hnorm_ab) (norm_nonneg _)
                _ = (‖c2 v a b‖ * R ^ (a + b)) * (4 * ρ / R) ^ (a + b) := by rw [div_pow]; field_simp [hR.ne']
                _ ≤ Mv * (4 * ρ / R) ^ (a + b) := mul_le_mul_of_nonneg_right (hv_b a b) (by positivity)
            · rw [if_neg hab, if_neg hab, zero_mul, mul_zero]
          calc ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                (if 2 ≤ a + b then ‖c2 v a b‖ else 0) *
                  ∑ n ∈ Finset.Icc 2 (K + 2), ∑ p ∈ Finset.range (n + 1),
                    ‖c2 (g1 ^ a * g2 ^ b) p (n - p)‖ * ρ ^ n
              ≤ ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  Mv * (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab_le a b
            _ = Mv * ∑ a ∈ Finset.range (K + 3), ∑ b ∈ Finset.range (K + 3),
                  (if 2 ≤ a + b then (4 * ρ / R) ^ (a + b) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            _ ≤ Mv * (9 * (4 * ρ / R) ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_pow_ge_two_le (by positivity) hq_le (K + 3)) (by linarith)
            _ = 144 * Mv * ρ ^ 2 / R ^ 2 := by ring
        -- Rewrite ‖c2 φ1PS p (n - p)‖ = ‖c2 (compPS k1 g1 g2) p (n - p)‖ for 2 ≤ n ≤ K + 2!
        have heq_norm : ∑ n ∈ Finset.Icc 2 (K + 2),
            (∑ p ∈ Finset.range (n + 1), (‖c2 φ1PS p (n - p)‖ + ‖c2 φ2PS p (n - p)‖)) * ρ ^ n =
            (∑ n ∈ Finset.Icc 2 (K + 2), (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS k1 g1 g2) p (n - p)‖) * ρ ^ n) +
            (∑ n ∈ Finset.Icc 2 (K + 2), (∑ p ∈ Finset.range (n + 1), ‖c2 (compPS k2 g1 g2) p (n - p)‖) * ρ ^ n) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn' := Finset.mem_Icc.mp hn
          rw [← add_mul, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have hadd : p + (n - p) = n := Nat.add_sub_of_le hp'
          obtain ⟨M, hM⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
          have h1_def : c2 φ1PS p (n - p) = -c2 (compPS k1 g1 g2) p (n - p) := by
            have hd : c2 φ1PS p (n - p) = -c2 (compPS k1 (phiPair k1 k2 (M + 1)).1 (phiPair k1 k2 (M + 1)).2) p (n - p) := by
              simp only [φ1PS, c2_mk2]
              rw [hadd, hM]
              simp only [phiPair, c2_mk2]
              rw [if_pos (by omega)]
            rw [hd, (hcomp_agree (M + 1) p (n - p) (by omega)).1, (hcomp_agree (K + 1) p (n - p) (by omega)).1]
          have h2_def : c2 φ2PS p (n - p) = -c2 (compPS k2 g1 g2) p (n - p) := by
            have hd : c2 φ2PS p (n - p) = -c2 (compPS k2 (phiPair k1 k2 (M + 1)).1 (phiPair k1 k2 (M + 1)).2) p (n - p) := by
              simp only [φ2PS, c2_mk2]
              rw [hadd, hM]
              simp only [phiPair, c2_mk2]
              rw [if_pos (by omega)]
            rw [hd, (hcomp_agree (M + 1) p (n - p) (by omega)).2, (hcomp_agree (K + 1) p (n - p) (by omega)).2]
          rw [h1_def, h2_def, norm_neg, norm_neg]
        rw [heq_norm]
        have hb1' := hbound_one k1 h1 hbk1
        have hb2' := hbound_one k2 h2 hbk2
        have hdouble : 144 * Mv * ρ ^ 2 / R ^ 2 + 144 * Mv * ρ ^ 2 / R ^ 2 = 288 * Mv * ρ ^ 2 / R ^ 2 := by ring
        linarith
  have hrad1 : HasRadius2 φ1PS := by
    refine ⟨4 * ρ, ρ, by positivity, hρ, fun i j => ?_⟩
    by_cases h0 : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; rw [hφ00.1, norm_zero, zero_mul]; positivity
    · have hmem_n : i + j ∈ Finset.Icc 1 (i + j) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have hmem_p : i ∈ Finset.range (i + j + 1) := Finset.mem_range.mpr (by omega)
      have hinner : ‖c2 φ1PS i j‖ ≤ ∑ p ∈ Finset.range (i + j + 1),
          (‖c2 φ1PS p (i + j - p)‖ + ‖c2 φ2PS p (i + j - p)‖) := by
        have hle := Finset.single_le_sum (f := fun p => ‖c2 φ1PS p (i + j - p)‖ + ‖c2 φ2PS p (i + j - p)‖)
          (fun _ _ => by positivity) hmem_p
        simp only [Nat.add_sub_cancel_left] at hle; linarith [norm_nonneg (c2 φ2PS i j)]
      have houter := Finset.single_le_sum
        (f := fun n => (∑ p ∈ Finset.range (n + 1), (‖c2 φ1PS p (n - p)‖ + ‖c2 φ2PS p (n - p)‖)) * ρ ^ n)
        (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hmem_n
      exact le_trans (mul_le_mul_of_nonneg_right hinner (by positivity)) (le_trans houter (hS_bound (i + j)))
  have hrad2 : HasRadius2 φ2PS := by
    refine ⟨4 * ρ, ρ, by positivity, hρ, fun i j => ?_⟩
    by_cases h0 : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; rw [hφ00.2, norm_zero, zero_mul]; positivity
    · have hmem_n : i + j ∈ Finset.Icc 1 (i + j) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have hmem_p : i ∈ Finset.range (i + j + 1) := Finset.mem_range.mpr (by omega)
      have hinner : ‖c2 φ2PS i j‖ ≤ ∑ p ∈ Finset.range (i + j + 1),
          (‖c2 φ1PS p (i + j - p)‖ + ‖c2 φ2PS p (i + j - p)‖) := by
        have hle := Finset.single_le_sum (f := fun p => ‖c2 φ1PS p (i + j - p)‖ + ‖c2 φ2PS p (i + j - p)‖)
          (fun _ _ => by positivity) hmem_p
        simp only [Nat.add_sub_cancel_left] at hle; linarith [norm_nonneg (c2 φ1PS i j)]
      have houter := Finset.single_le_sum
        (f := fun n => (∑ p ∈ Finset.range (n + 1), (‖c2 φ1PS p (n - p)‖ + ‖c2 φ2PS p (n - p)‖)) * ρ ^ n)
        (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hmem_n
      exact le_trans (mul_le_mul_of_nonneg_right hinner (by positivity)) (le_trans houter (hS_bound (i + j)))
  exact ⟨⟨φ1PS, hrad1⟩, ⟨φ2PS, hrad2⟩, hφ_ord.1, hφ_ord.2, hinv1, hinv2⟩

/-- **Two-sided holomorphic inverse and `Conv2 ≃+* Conv2` ring automorphism** for any
`(ψ1, ψ2) : Conv2 × Conv2` tangent to the identity (`ψ1 = X2 + O(2)`, `ψ2 = Y2 + O(2)`). -/
theorem conv2_inverse {ψ1 ψ2 : Conv2}
    (h1 : HasOrderAtLeast (ψ1.1 - X2) 2) (h2 : HasOrderAtLeast (ψ2.1 - Y2) 2) :
    ∃ φ1 φ2 : Conv2,
      HasOrderAtLeast (φ1.1 - X2) 2 ∧ HasOrderAtLeast (φ2.1 - Y2) 2 ∧
      compPS ψ1.1 φ1.1 φ2.1 = X2 ∧ compPS ψ2.1 φ1.1 φ2.1 = Y2 ∧
      compPS φ1.1 ψ1.1 ψ2.1 = X2 ∧ compPS φ2.1 ψ1.1 ψ2.1 = Y2 := by
  obtain ⟨φ1, φ2, hφ1, hφ2, hr1, hr2⟩ := conv2_right_inverse h1 h2
  obtain ⟨χ1, χ2, hχ1, hχ2, hl1, hl2⟩ := conv2_right_inverse hφ1 hφ2
  have hψ1_0 : c2 ψ1.1 0 0 = 0 := by
    have := h1 0 0 (by omega); rw [c2_sub, c2_X2] at this; simpa using this
  have hψ2_0 : c2 ψ2.1 0 0 = 0 := by
    have := h2 0 0 (by omega); rw [c2_sub, c2_Y2] at this; simpa using this
  have hφ1_0 : c2 φ1.1 0 0 = 0 := by
    have := hφ1 0 0 (by omega); rw [c2_sub, c2_X2] at this; simpa using this
  have hφ2_0 : c2 φ2.1 0 0 = 0 := by
    have := hφ2 0 0 (by omega); rw [c2_sub, c2_Y2] at this; simpa using this
  have hχ1_0 : c2 χ1.1 0 0 = 0 := by
    have := hχ1 0 0 (by omega); rw [c2_sub, c2_X2] at this; simpa using this
  have hχ2_0 : c2 χ2.1 0 0 = 0 := by
    have := hχ2 0 0 (by omega); rw [c2_sub, c2_Y2] at this; simpa using this
  -- χ = ψ by associativity: χ = id ∘ χ = (ψ ∘ φ) ∘ χ = ψ ∘ (φ ∘ χ) = ψ ∘ id = ψ!
  have hχ1_eq : χ1.1 = ψ1.1 := by
    calc χ1.1 = compPS X2 χ1.1 χ2.1 := (compPS_X2 hχ1_0).symm
      _ = compPS (compPS ψ1.1 φ1.1 φ2.1) χ1.1 χ2.1 := by rw [hr1]
      _ = compPS ψ1.1 (compPS φ1.1 χ1.1 χ2.1) (compPS φ2.1 χ1.1 χ2.1) :=
          compPS_assoc hφ1_0 hφ2_0 hχ1_0 hχ2_0
      _ = compPS ψ1.1 X2 Y2 := by rw [hl1, hl2]
      _ = ψ1.1 := compPS_id ψ1.1
  have hχ2_eq : χ2.1 = ψ2.1 := by
    calc χ2.1 = compPS Y2 χ1.1 χ2.1 := (compPS_Y2 hχ2_0).symm
      _ = compPS (compPS ψ2.1 φ1.1 φ2.1) χ1.1 χ2.1 := by rw [hr2]
      _ = compPS ψ2.1 (compPS φ1.1 χ1.1 χ2.1) (compPS φ2.1 χ1.1 χ2.1) :=
          compPS_assoc hφ1_0 hφ2_0 hχ1_0 hχ2_0
      _ = compPS ψ2.1 X2 Y2 := by rw [hl1, hl2]
      _ = ψ2.1 := compPS_id ψ2.1
  rw [hχ1_eq, hχ2_eq] at hl1 hl2
  exact ⟨φ1, φ2, hφ1, hφ2, hr1, hr2, hl1, hl2⟩

/-- Ring automorphism `Conv2 ≃+* Conv2` induced by `(ψ1, ψ2) = (X2 + O(2), Y2 + O(2))`. -/
noncomputable def comp2Equiv {ψ1 ψ2 : Conv2}
    (h1 : HasOrderAtLeast (ψ1.1 - X2) 2) (h2 : HasOrderAtLeast (ψ2.1 - Y2) 2) :
    Conv2 ≃+* Conv2 :=
  let hinv := conv2_inverse h1 h2
  let φ1 : Conv2 := Classical.choose hinv
  let φ2 : Conv2 := Classical.choose (Classical.choose_spec hinv)
  let hspec := Classical.choose_spec (Classical.choose_spec hinv)
  have hψ1_0 : c2 ψ1.1 0 0 = 0 := by
    have := h1 0 0 (by omega); rw [c2_sub, c2_X2] at this; simpa using this
  have hψ2_0 : c2 ψ2.1 0 0 = 0 := by
    have := h2 0 0 (by omega); rw [c2_sub, c2_Y2] at this; simpa using this
  have hφ1_0 : c2 φ1.1 0 0 = 0 := by
    have h : c2 (φ1.1 - X2) 0 0 = 0 := hspec.1 0 0 (by omega)
    rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h
    exact h
  have hφ2_0 : c2 φ2.1 0 0 = 0 := by
    have h : c2 (φ2.1 - Y2) 0 0 = 0 := hspec.2.1 0 0 (by omega)
    rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h
    exact h
  { toFun := comp2Hom ψ1 ψ2 hψ1_0 hψ2_0
    invFun := comp2Hom φ1 φ2 hφ1_0 hφ2_0
    left_inv := fun f => by
      apply Subtype.ext
      change compPS (compPS f.1 ψ1.1 ψ2.1) φ1.1 φ2.1 = f.1
      rw [compPS_assoc hψ1_0 hψ2_0 hφ1_0 hφ2_0, hspec.2.2.1, hspec.2.2.2.1, compPS_id]
    right_inv := fun f => by
      apply Subtype.ext
      change compPS (compPS f.1 φ1.1 φ2.1) ψ1.1 ψ2.1 = f.1
      rw [compPS_assoc hφ1_0 hφ2_0 hψ1_0 hψ2_0, hspec.2.2.2.2.1, hspec.2.2.2.2.2, compPS_id]
    map_mul' := (comp2Hom ψ1 ψ2 hψ1_0 hψ2_0).map_mul'
    map_add' := (comp2Hom ψ1 ψ2 hψ1_0 hψ2_0).map_add' }

/-! ## Section 7a: Algebraic Algebraization Theorem in `Conv2` -/

/-- Ring hom embedding `MvPolynomial (Fin 2) ℂ` into `Conv2`. -/
noncomputable def C2ConvHom : ℂ →+* Conv2 where
  toFun c := ⟨C2 c, hasRadius2_C2 c⟩
  map_one' := Subtype.ext (by simp [C2])
  map_mul' a b := Subtype.ext (map_mul C2Hom a b)
  map_zero' := Subtype.ext (by simp [C2])
  map_add' a b := Subtype.ext (map_add C2Hom a b)

noncomputable def mvToConv2 : MvPolynomial (Fin 2) ℂ →+* Conv2 :=
  MvPolynomial.eval₂Hom C2ConvHom ![⟨X2, hasRadius2_X2⟩, ⟨Y2, hasRadius2_Y2⟩]

lemma val_mvToConv2 (P : MvPolynomial (Fin 2) ℂ) : (mvToConv2 P).1 = evalMvPS X2 Y2 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvToConv2, C2ConvHom, evalMvPS_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, Subring.coe_add, ihp, ihq]
  | mul_X p idx ih =>
    rw [map_mul, map_mul, Subring.coe_mul, ih]
    fin_cases idx <;> simp [mvToConv2, evalMvPS_X0, evalMvPS_X1]

lemma c2_evalMvPS_X2_Y2 (Q : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    c2 (evalMvPS X2 Y2 Q) a b = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    have hdeq : d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by ext k; fin_cases k <;> simp
    have hdecomp : MvPolynomial.monomial d c =
        MvPolynomial.C c * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
      rw [C_mul_X0_pow_mul_X1_pow, ← hdeq]
    rw [hdecomp, map_mul, map_mul, map_pow, map_pow, evalMvPS_C, evalMvPS_X0, evalMvPS_X1,
      mul_assoc, c2_C2_mul, ← hdecomp, MvPolynomial.coeff_monomial, c2_X2_pow_mul_Y2_pow]
    by_cases h : a = d 0 ∧ b = d 1
    · rw [if_pos h, mul_one, if_pos]
      ext k; fin_cases k <;> simp [h.1, h.2]
    · rw [if_neg h, mul_zero, if_neg]
      intro heq
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq
      have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
      simp at h0 h1; exact h ⟨h0.symm, h1.symm⟩
  | add p q ihp ihq => rw [map_add, c2_add, MvPolynomial.coeff_add, ihp, ihq]

lemma compPS_evalMvPS_X2_Y2 (P : MvPolynomial (Fin 2) ℂ) {g1 g2 : PS2}
    (hg1 : c2 g1 0 0 = 0) (hg2 : c2 g2 0 0 = 0) :
    compPS (evalMvPS X2 Y2 P) g1 g2 = evalMvPS g1 g2 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalMvPS_C, compPS_C2]
  | add p q ihp ihq => rw [map_add, map_add, compPS_add, ihp, ihq]
  | mul_X p idx ih =>
    rw [map_mul, map_mul, compPS_mul hg1 hg2, ih]
    fin_cases idx <;> simp [evalMvPS_X0, evalMvPS_X1, compPS_X2 hg1, compPS_Y2 hg2]

lemma hasOrderAtLeast_truncMv_sub (L : ℕ) (h : Conv2) :
    HasOrderAtLeast ((mvToConv2 (truncMv L h.1)).1 - h.1) (L + 1) := by
  intro i j hij
  rw [c2_sub, val_mvToConv2, c2_evalMvPS_X2_Y2, coeff_truncMv, if_pos ⟨by omega, by omega⟩, sub_self]

lemma hasOrderAtLeast_finset_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → Conv2) (m : ℕ)
    (hab : ∀ k ∈ s, HasOrderAtLeast ((a k).1 - (b k).1) m) :
    HasOrderAtLeast ((∏ k ∈ s, a k).1 - (∏ k ∈ s, b k).1) m := by
  induction s using Finset.induction_on with
  | empty => simp [hasOrderAtLeast_zero_ps]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Subring.coe_mul, Subring.coe_mul]
    have hsplit : (a x).1 * (∏ k ∈ s, a k).1 - (b x).1 * (∏ k ∈ s, b k).1 =
        ((a x).1 - (b x).1) * (∏ k ∈ s, a k).1 + (b x).1 * ((∏ k ∈ s, a k).1 - (∏ k ∈ s, b k).1) := by
      ring
    rw [hsplit]
    refine hasOrderAtLeast_add ?_ ?_
    · simpa using hasOrderAtLeast_mul (hab x (Finset.mem_insert_self x s)) (hasOrderAtLeast_zero_order _)
    · simpa using hasOrderAtLeast_mul (hasOrderAtLeast_zero_order _)
        (ih fun k hk => hab k (Finset.mem_insert_of_mem hk))

/-- Prime-power factorization in `Conv2` with pairwise non-associated primes and positive exponents. -/
private lemma conv2_prime_power_factorization {f0 : Conv2} (hf0 : f0 ≠ 0) (hnu : ¬ IsUnit f0) :
    ∃ (r : ℕ) (_ : 0 < r) (u : Conv2) (g : Fin r → Conv2) (e : Fin r → ℕ),
      IsUnit u ∧ (∀ k, Prime (g k)) ∧
      (∀ k₁ k₂, Associated (g k₁) (g k₂) → k₁ = k₂) ∧
      (∀ k, 1 ≤ e k) ∧ f0 = u * ∏ k : Fin r, g k ^ e k := by
  classical
  -- Strong induction on Multiset.card for prime multisets!
  have hms : ∀ (n : ℕ) (S : Multiset Conv2), S.card = n → (∀ p ∈ S, Prime p) →
      ∃ (r : ℕ) (u : Conv2) (g : Fin r → Conv2) (e : Fin r → ℕ),
        IsUnit u ∧ (∀ k, Prime (g k)) ∧
        (∀ k₁ k₂, Associated (g k₁) (g k₂) → k₁ = k₂) ∧
        (∀ k, 1 ≤ e k) ∧ S.prod = u * ∏ k : Fin r, g k ^ e k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard hSp
      by_cases hS0 : S = 0
      · subst hS0
        exact ⟨0, 1, Fin.elim0, Fin.elim0, isUnit_one, fun k => k.elim0, fun k => k.elim0,
          fun k => k.elim0, by simp⟩
      · obtain ⟨p, hpS⟩ := Multiset.exists_mem_of_ne_zero hS0
        have hp_prime : Prime p := hSp p hpS
        let Sp : Multiset Conv2 := S.filter (fun q => Associated p q)
        let Sr : Multiset Conv2 := S.filter (fun q => ¬ Associated p q)
        have hS_split : S = Sp + Sr := (Multiset.filter_add_not (fun q => Associated p q) S).symm
        have hp_in_Sp : p ∈ Sp := Multiset.mem_filter.mpr ⟨hpS, Associated.refl p⟩
        have hSp_ne : Sp ≠ 0 := fun h0 => by rw [h0] at hp_in_Sp; exact Multiset.notMem_zero p hp_in_Sp
        have hSp_pos : 1 ≤ Sp.card := Nat.succ_le_of_lt (Multiset.card_pos.mpr hSp_ne)
        have hSr_lt : Sr.card < n := by
          have := congrArg Multiset.card hS_split
          rw [hcard, Multiset.card_add] at this
          omega
        -- Show Sp.prod = u_p * p ^ Sp.card for some unit u_p
        have hSp_prod : ∀ T : Multiset Conv2, (∀ q ∈ T, Associated p q) →
            ∃ up : Conv2, IsUnit up ∧ T.prod = up * p ^ T.card := by
          intro T
          induction T using Multiset.induction_on with
          | empty => intro _; exact ⟨1, isUnit_one, by simp⟩
          | cons q T ihT =>
            intro hT
            obtain ⟨up, hup, hTp⟩ := ihT fun x hx => hT x (Multiset.mem_cons_of_mem hx)
            obtain ⟨vq, hvq⟩ := hT q (Multiset.mem_cons_self q T)
            refine ⟨vq.1 * up, (Units.isUnit vq).mul hup, ?_⟩
            rw [Multiset.prod_cons, Multiset.card_cons, hTp, ← hvq, pow_succ]; ring
        obtain ⟨up, hup, hSp_eq⟩ := hSp_prod Sp fun q hq => (Multiset.mem_filter.mp hq).2
        obtain ⟨r', u', g', e', hu', hg'_p, hg'_na, he', hSr_eq⟩ :=
          ih Sr.card hSr_lt Sr rfl fun q hq => hSp q (Multiset.mem_filter.mp hq).1
        -- No g' k is associated to p!
        have hp_not_g' : ∀ k : Fin r', ¬ Associated p (g' k) := by
          intro k hassoc
          have hg'_dvd : g' k ∣ Sr.prod := by
            rw [hSr_eq]
            have h1 : g' k ∣ g' k ^ e' k := dvd_pow_self (g' k) (by have := he' k; omega)
            exact dvd_mul_of_dvd_right (dvd_trans h1 (Finset.dvd_prod_of_mem (fun j => g' j ^ e' j) (Finset.mem_univ k))) u'
          have hp_dvd : p ∣ Sr.prod := hassoc.dvd_iff_dvd_left.mpr hg'_dvd
          have hms_dvd : ∀ T : Multiset Conv2, p ∣ T.prod → ∃ q ∈ T, p ∣ q := by
            intro T
            induction T using Multiset.induction_on with
            | empty => intro h1; exact absurd (isUnit_of_dvd_one h1) hp_prime.not_isUnit
            | cons a s ihs =>
              rw [Multiset.prod_cons]; intro h
              rcases hp_prime.dvd_or_dvd h with ha | hs
              · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
              · obtain ⟨q, hq, hpq⟩ := ihs hs; exact ⟨q, Multiset.mem_cons_of_mem hq, hpq⟩
          obtain ⟨q, hqSr, hpq⟩ := hms_dvd Sr hp_dvd
          have hq_prime : Prime q := hSp q (Multiset.mem_filter.mp hqSr).1
          have hp_assoc_q : Associated p q := by
            obtain ⟨v, hv⟩ := hpq
            have hvu : IsUnit v := (hq_prime.irreducible.isUnit_or_isUnit hv).resolve_left hp_prime.not_isUnit
            obtain ⟨vu, rfl⟩ := hvu
            exact ⟨vu, hv.symm⟩
          exact (Multiset.mem_filter.mp hqSr).2 hp_assoc_q
        refine ⟨r' + 1, up * u', Fin.cons p g', Fin.cons Sp.card e', hup.mul hu', ?_, ?_, ?_, ?_⟩
        · intro k; refine Fin.cases hp_prime hg'_p k
        · intro k₁ k₂
          refine Fin.cases ?_ (fun j₁ => ?_) k₁
          · refine Fin.cases (fun _ => rfl) (fun j₂ h12 => ?_) k₂
            exact absurd h12 (hp_not_g' j₂)
          · refine Fin.cases (fun h12 => ?_) (fun j₂ h12 => ?_) k₂
            · exact absurd h12.symm (hp_not_g' j₁)
            · exact congrArg Fin.succ (hg'_na j₁ j₂ h12)
        · intro k; refine Fin.cases hSp_pos he' k
        · rw [hS_split, Multiset.prod_add, hSp_eq, hSr_eq, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]; ring
  obtain ⟨S, hSp, hSa⟩ := (UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance) f0 hf0
  obtain ⟨r, u1, g, e, hu1, hg_p, hg_na, he, hS_eq⟩ := hms S.card S rfl hSp
  obtain ⟨v0, hv0⟩ := hSa
  have hf0_eq : f0 = (v0.1 * u1) * ∏ k : Fin r, g k ^ e k := by
    rw [← hv0, hS_eq]; ring
  have hu_unit : IsUnit (v0.1 * u1) := (Units.isUnit v0).mul hu1
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hf0_eq
    exact hnu (hf0_eq ▸ hu_unit)
  exact ⟨r, hr, v0.1 * u1, g, e, hu_unit, hg_p, hg_na, he, hf0_eq⟩

/-- Permutation matching for equal products of primes when the first list is pairwise non-associated. -/
private lemma prime_finset_prod_perm {r : ℕ} (a b : Fin r → Conv2)
    (ha : ∀ k, Prime (a k)) (hb : ∀ k, Prime (b k))
    (ha_nonassoc : ∀ k₁ k₂, Associated (a k₁) (a k₂) → k₁ = k₂)
    (heq : ∏ k : Fin r, a k = ∏ k : Fin r, b k) :
    ∃ σ : Fin r ≃ Fin r, ∀ k, Associated (a k) (b (σ k)) := by
  have hex : ∀ k : Fin r, ∃ j : Fin r, Associated (a k) (b j) := by
    intro k
    have hdvd : a k ∣ ∏ j : Fin r, b j := by
      rw [← heq]; exact Finset.dvd_prod_of_mem a (Finset.mem_univ k)
    obtain ⟨j, _, haj⟩ := ((ha k).dvd_finsetProd_iff b).mp hdvd
    obtain ⟨v, hv⟩ := haj
    have hvu : IsUnit v := ((hb j).irreducible.isUnit_or_isUnit hv).resolve_left (ha k).not_isUnit
    obtain ⟨vu, rfl⟩ := hvu
    exact ⟨j, vu, hv.symm⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun k₁ k₂ h12 =>
    ha_nonassoc k₁ k₂ ((hf k₁).trans (h12 ▸ (hf k₂).symm))
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- Partial derivative factorization of `w * ∏ P k ^ e k` after factoring out `D = ∏ P k ^ (e k - 1)`. -/
private lemma px_py_mul_prod_pow {r : ℕ} (w : Conv2) (P : Fin r → Conv2) (e : Fin r → ℕ)
    (he : ∀ k, 1 ≤ e k) :
    let D : Conv2 := ∏ k : Fin r, P k ^ (e k - 1)
    let R : Conv2 := ∏ k : Fin r, P k
    let Romit : Fin r → Conv2 := fun k => ∏ j ∈ Finset.univ.erase k, P j
    w * ∏ k : Fin r, P k ^ e k = D * (w * R) ∧
    px (w * ∏ k : Fin r, P k ^ e k) = D * (px w * R + w * ∑ k : Fin r, (e k : Conv2) * px (P k) * Romit k) ∧
    py (w * ∏ k : Fin r, P k ^ e k) = D * (py w * R + w * ∑ k : Fin r, (e k : Conv2) * py (P k) * Romit k) := by
  intro D R Romit
  have hDR : D * R = ∏ k : Fin r, P k ^ e k := by
    simp only [D, R, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => by rw [← pow_succ, Nat.sub_add_cancel (he k)]
  have hD_split : ∀ k : Fin r, P k ^ (e k - 1) * ∏ j ∈ Finset.univ.erase k, P j ^ e j = D * Romit k := by
    intro k
    have hprod_erase : ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        (∏ j ∈ Finset.univ.erase k, P j ^ (e j - 1)) * Romit k := by
      simp only [Romit, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by rw [← pow_succ, Nat.sub_add_cancel (he j)]
    rw [hprod_erase, ← mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => P j ^ (e j - 1)) (Finset.mem_univ k)]
  refine ⟨by rw [← hDR]; ring, ?_, ?_⟩
  · rw [px_mul, px_finset_prod, ← hDR]
    have hsum : ∑ k : Fin r, px (P k ^ e k) * ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        D * ∑ k : Fin r, (e k : Conv2) * px (P k) * Romit k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [px_pow]; linear_combination ((e k : Conv2) * px (P k)) * hD_split k
    rw [hsum]; ring
  · rw [py_mul, py_finset_prod, ← hDR]
    have hsum : ∑ k : Fin r, py (P k ^ e k) * ∏ j ∈ Finset.univ.erase k, P j ^ e j =
        D * ∑ k : Fin r, (e k : Conv2) * py (P k) * Romit k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [py_pow]; linear_combination ((e k : Conv2) * py (P k)) * hD_split k
    rw [hsum]; ring

/-- **Algebraization Theorem in `Conv2`**: Every convergent power series germ `f : Conv2` equals
`P(g1, g2)` for some polynomial `P : MvPolynomial (Fin 2) ℂ` and convergent coordinate change
`(g1, g2) = (X2 + O(2), Y2 + O(2))`. -/
theorem every_conv2_algebraizable (f : Conv2) :
    ∃ (P : MvPolynomial (Fin 2) ℂ) (g1 g2 : Conv2),
      HasOrderAtLeast (g1.1 - X2) 2 ∧ HasOrderAtLeast (g2.1 - Y2) 2 ∧
      f.1 = evalMvPS g1.1 g2.1 P := by
  let c : ℂ := c2 f.1 0 0
  let f0 : Conv2 := f - ⟨C2 c, hasRadius2_C2 c⟩
  have hf_eq : f = f0 + ⟨C2 c, hasRadius2_C2 c⟩ := by simp [f0]
  by_cases hf0_zero : f0 = 0
  · refine ⟨MvPolynomial.C c, ⟨X2, hasRadius2_X2⟩, ⟨Y2, hasRadius2_Y2⟩,
      by simp [hasOrderAtLeast_zero_ps], by simp [hasOrderAtLeast_zero_ps], ?_⟩
    rw [evalMvPS_C]
    have : f = ⟨C2 c, hasRadius2_C2 c⟩ := by rw [hf_eq, hf0_zero, zero_add]
    exact congrArg Subtype.val this
  have hf0_nu : ¬ IsUnit f0 := by
    intro hu
    have h0 := (isUnit_conv2_iff f0).mp hu
    have hc0 : c2 f0.1 0 0 = 0 := by
      change c2 (f.1 - C2 c) 0 0 = 0
      rw [c2_sub, c2_C2]; simp [c]
    exact h0 hc0
  -- Factor f0 = u * ∏ k : Fin r, g k ^ e k with 0 < r, pairwise non-associated primes g k
  obtain ⟨r, hr, u, g, e, hu, hg_p, hg_na, he, hf0_fac⟩ :=
    conv2_prime_power_factorization hf0_zero hf0_nu
  -- Finite codimension M_k for (px (g k), py (g k)) of each prime g k
  have hMk_ex : ∀ k : Fin r, ∃ M : ℕ, ∀ i j : ℕ, M ≤ i + j →
      ∃ a b : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ i * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j =
        a * px (g k) + b * py (g k) := by
    intro k
    refine exists_ideal_contains_pow_of_coprime fun h hh ⟨hpx, hpy⟩ => ?_
    have hg0 : c2 (g k).1 0 0 = 0 := by
      by_contra hne; exact (hg_p k).not_isUnit ((isUnit_conv2_iff (g k)).mpr hne)
    have hhg : h ∣ g k := dvd_of_dvd_px_py hh hg0 hpx hpy
    obtain ⟨v, hv⟩ := hhg
    have hvu : IsUnit v := ((hg_p k).irreducible.isUnit_or_isUnit hv).resolve_left hh.not_isUnit
    obtain ⟨vu, rfl⟩ := hvu
    have hassoc : Associated h (g k) := ⟨vu, hv.symm⟩
    exact not_dvd_px_and_py_self (hg_p k) ⟨hassoc.dvd_iff_dvd_left.mp hpx, hassoc.dvd_iff_dvd_left.mp hpy⟩
  choose Mk hMk using hMk_ex
  -- Finite codimension MR for (px R, py R) where R = ∏ k, g k
  let R : Conv2 := ∏ k : Fin r, g k
  have hMR_ex : ∃ MR : ℕ, ∀ i j : ℕ, MR ≤ i + j →
      ∃ a b : Conv2, (⟨X2, hasRadius2_X2⟩ : Conv2) ^ i * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ j =
        a * px R + b * py R := by
    obtain ⟨A1, B1, MR, hpxR, hpyR, hMR⟩ :=
      coprime_jacobian_div_D hr 1 isUnit_one g hg_p hg_na (fun _ => 1) (fun _ => le_refl 1)
    have hD1 : (∏ k : Fin r, g k ^ (1 - 1)) = 1 := by simp
    have hH : (1 : Conv2) * ∏ k : Fin r, g k ^ 1 = R := by simp [R]
    rw [hD1, hH, one_mul] at hpxR hpyR
    rw [← hpxR, ← hpyR] at hMR
    exact ⟨MR, hMR⟩
  obtain ⟨MR, hMR⟩ := hMR_ex
  -- Choose common truncation degree L ≥ max MR (sup Mk) + 2
  let L : ℕ := max MR (Finset.univ.sup Mk) + 2
  let Ppoly : Fin r → MvPolynomial (Fin 2) ℂ := fun k => truncMv L (g k).1
  let gtilde : Fin r → Conv2 := fun k => mvToConv2 (Ppoly k)
  -- Step 1: Each gtilde k is prime (equivalent to g k via Moser's trick with D = 1!)
  have hgtilde_prime : ∀ k : Fin r, Prime (gtilde k) := by
    intro k
    have hMkL : Mk k + 3 ≤ L + 1 := by
      have hle : Mk k ≤ Finset.univ.sup Mk := Finset.le_sup (f := Mk) (Finset.mem_univ k)
      have hle2 : Finset.univ.sup Mk ≤ max MR (Finset.univ.sup Mk) := le_max_right _ _
      omega
    have hord_diff : HasOrderAtLeast ((gtilde k - g k).1) (Mk k + 3) :=
      hasOrderAtLeast_mono hMkL (hasOrderAtLeast_truncMv_sub L (g k))
    have hspan_k : ∀ a : Fin (Mk k + 1), ∃ a0 b0 : Conv2,
        (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (Mk k - a.1) =
          a0 * px (g k) + b0 * py (g k) :=
      fun a => hMk k a.1 (Mk k - a.1) (by omega)
    obtain ⟨ψ1, ψ2, hψ1, hψ2, hcomp⟩ := moser_trick (F0 := g k) (F1 := gtilde k) (D := 1)
      (A0 := px (g k)) (B0 := py (g k)) (δA := px (gtilde k - g k)) (δB := py (gtilde k - g k))
      (C := gtilde k - g k) (M := Mk k)
      (one_mul _).symm (one_mul _).symm (one_mul _).symm (one_mul _).symm (one_mul _).symm
      hspan_k (hasOrderAtLeast_pxPS hord_diff) (hasOrderAtLeast_pyPS hord_diff)
      (hasOrderAtLeast_mono (by omega) hord_diff)
    let Eqv := comp2Equiv hψ1 hψ2
    have hEqv_eq : Eqv (gtilde k) = g k := Subtype.ext hcomp
    exact (MulEquiv.prime_iff Eqv.toMulEquiv).mp (hEqv_eq.symm ▸ hg_p k)
  -- Step 2: Rtilde = ∏ gtilde k is equivalent to R via Moser's trick with D = 1!
  let Rtilde : Conv2 := ∏ k : Fin r, gtilde k
  have hR_ord : HasOrderAtLeast ((Rtilde - R).1) (MR + 3) := by
    have hMRL : MR + 3 ≤ L + 1 := by
      have hle : MR ≤ max MR (Finset.univ.sup Mk) := le_max_left _ _
      omega
    refine hasOrderAtLeast_mono hMRL ?_
    exact hasOrderAtLeast_finset_prod_sub Finset.univ gtilde g (L + 1)
      fun k _ => hasOrderAtLeast_truncMv_sub L (g k)
  have hspan_R : ∀ a : Fin (MR + 1), ∃ a0 b0 : Conv2,
      (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (MR - a.1) =
        a0 * px R + b0 * py R :=
    fun a => hMR a.1 (MR - a.1) (by omega)
  obtain ⟨ψR1, ψR2, hψR1, hψR2, hcompR⟩ := moser_trick (F0 := R) (F1 := Rtilde) (D := 1)
    (A0 := px R) (B0 := py R) (δA := px (Rtilde - R)) (δB := py (Rtilde - R))
    (C := Rtilde - R) (M := MR)
    (one_mul _).symm (one_mul _).symm (one_mul _).symm (one_mul _).symm (one_mul _).symm
    hspan_R (hasOrderAtLeast_pxPS hR_ord) (hasOrderAtLeast_pyPS hR_ord)
    (hasOrderAtLeast_mono (by omega) hR_ord)
  let E1 : Conv2 ≃+* Conv2 := comp2Equiv hψR1 hψR2
  have hE1_Rtilde : E1 Rtilde = R := Subtype.ext hcompR
  have hE1_symm_R : E1.symm R = Rtilde := by
    have := congrArg E1.symm hE1_Rtilde
    simpa using this.symm
  -- Match primes E1.symm (g k) with gtilde (σ k)!
  have hprod_eq : ∏ k : Fin r, E1.symm (g k) = ∏ k : Fin r, gtilde k := by
    rw [← map_prod E1.symm g Finset.univ]; exact hE1_symm_R
  have hg1_p : ∀ k, Prime (E1.symm (g k)) := fun k =>
    (MulEquiv.prime_iff E1.symm.toMulEquiv).mpr (hg_p k)
  have hg1_na : ∀ k₁ k₂, Associated (E1.symm (g k₁)) (E1.symm (g k₂)) → k₁ = k₂ := by
    intro k₁ k₂ hassoc
    have hmap := hassoc.map E1.toMonoidHom
    change Associated (E1 (E1.symm (g k₁))) (E1 (E1.symm (g k₂))) at hmap
    simp only [RingEquiv.apply_symm_apply] at hmap
    exact hg_na k₁ k₂ hmap
  obtain ⟨σ, hσ⟩ := prime_finset_prod_perm (fun k => E1.symm (g k)) gtilde hg1_p hgtilde_prime hg1_na hprod_eq
  have hgtilde_na : ∀ j₁ j₂, Associated (gtilde j₁) (gtilde j₂) → j₁ = j₂ := by
    intro j₁ j₂ h12
    have hk : σ.symm j₁ = σ.symm j₂ :=
      hg1_na (σ.symm j₁) (σ.symm j₂)
        ((hσ (σ.symm j₁)).trans (by simpa using h12.trans (by simpa using (hσ (σ.symm j₂)).symm)))
    exact σ.symm.injective hk
  -- Express H := E1.symm f0 = utilde * ∏ j, gtilde j ^ e' j with utilde a unit!
  let H : Conv2 := E1.symm f0
  let e' : Fin r → ℕ := fun j => e (σ.symm j)
  have he' : ∀ j, 1 ≤ e' j := fun j => he (σ.symm j)
  have hv_ex : ∀ k : Fin r, ∃ v : Conv2ˣ, E1.symm (g k) = v.1 * gtilde (σ k) := by
    intro k
    obtain ⟨v, hv⟩ := (hσ k).symm
    exact ⟨v, by rw [← hv, mul_comm]⟩
  choose v hv using hv_ex
  let utilde : Conv2 := E1.symm u * ∏ k : Fin r, (v k).1 ^ e k
  have hutilde_unit : IsUnit utilde := by
    refine (hu.map E1.symm.toMonoidHom).mul ?_
    have h1 : ∀ s : Finset (Fin r), IsUnit (∏ k ∈ s, (v k).1 ^ e k) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact ((Units.isUnit (v a)).pow (e a)).mul ih
    exact h1 Finset.univ
  have hH_fac : H = utilde * ∏ j : Fin r, gtilde j ^ e' j := by
    have h1 : H = E1.symm u * ∏ k : Fin r, E1.symm (g k) ^ e k := by
      change E1.symm f0 = _
      rw [hf0_fac, map_mul, map_prod]
      congr 1; refine Finset.prod_congr rfl fun k _ => map_pow E1.symm (g k) (e k)
    have h2 : ∏ k : Fin r, E1.symm (g k) ^ e k =
        (∏ k : Fin r, (v k).1 ^ e k) * ∏ k : Fin r, gtilde (σ k) ^ e k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by rw [hv k, mul_pow]
    have h3 : ∏ k : Fin r, gtilde (σ k) ^ e k = ∏ j : Fin r, gtilde j ^ e' j := by
      refine Fintype.prod_equiv σ _ _ fun k => ?_
      simp [e']
    rw [h1, h2, h3]; simp only [utilde]; ring
  -- Step 3: Apply coprime_jacobian_div_D to H, truncate utilde, and apply moser_trick with D!
  obtain ⟨A1, B1, M1, hpxH, hpyH, hM1⟩ :=
    coprime_jacobian_div_D hr utilde hutilde_unit gtilde hgtilde_prime hgtilde_na e' he'
  rw [← hH_fac] at hpxH hpyH
  let D : Conv2 := ∏ j : Fin r, gtilde j ^ (e' j - 1)
  let L1 : ℕ := M1 + 2
  let Qpoly : MvPolynomial (Fin 2) ℂ := truncMv L1 utilde.1
  let Q : Conv2 := mvToConv2 Qpoly
  let G0poly : MvPolynomial (Fin 2) ℂ := Qpoly * ∏ j : Fin r, Ppoly j ^ e' j
  let G0 : Conv2 := mvToConv2 G0poly
  have hG0_fac : G0 = Q * ∏ j : Fin r, gtilde j ^ e' j := by
    simp only [G0, G0poly, Q, map_mul, map_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ => map_pow mvToConv2 (Ppoly j) (e' j)
  let δu : Conv2 := Q - utilde
  have hδu_ord : HasOrderAtLeast δu.1 (M1 + 3) := hasOrderAtLeast_truncMv_sub L1 utilde
  have hG0_sub_H : G0 - H = δu * ∏ j : Fin r, gtilde j ^ e' j := by
    rw [hG0_fac, hH_fac]; simp only [δu]; ring
  obtain ⟨hdiff_D, hpx_D, hpy_D⟩ := px_py_mul_prod_pow δu gtilde e' he'
  rw [← hG0_sub_H] at hdiff_D hpx_D hpy_D
  let Rtilde' : Conv2 := ∏ j : Fin r, gtilde j
  let Romit : Fin r → Conv2 := fun k => ∏ j ∈ Finset.univ.erase k, gtilde j
  let δA : Conv2 := px δu * Rtilde' + δu * ∑ k : Fin r, (e' k : Conv2) * px (gtilde k) * Romit k
  let δB : Conv2 := py δu * Rtilde' + δu * ∑ k : Fin r, (e' k : Conv2) * py (gtilde k) * Romit k
  let Cm : Conv2 := δu * Rtilde'
  have hδA_ord : HasOrderAtLeast δA.1 (M1 + 2) := by
    change HasOrderAtLeast ((px δu).1 * Rtilde'.1 + δu.1 * (∑ k : Fin r, (e' k : Conv2) * px (gtilde k) * Romit k).1) (M1 + 2)
    refine hasOrderAtLeast_add ?_ ?_
    · simpa [px] using hasOrderAtLeast_mul (hasOrderAtLeast_pxPS hδu_ord) (hasOrderAtLeast_zero_order Rtilde'.1)
    · simpa using hasOrderAtLeast_mul (hasOrderAtLeast_mono (by omega) hδu_ord) (hasOrderAtLeast_zero_order _)
  have hδB_ord : HasOrderAtLeast δB.1 (M1 + 2) := by
    change HasOrderAtLeast ((py δu).1 * Rtilde'.1 + δu.1 * (∑ k : Fin r, (e' k : Conv2) * py (gtilde k) * Romit k).1) (M1 + 2)
    refine hasOrderAtLeast_add ?_ ?_
    · simpa [py] using hasOrderAtLeast_mul (hasOrderAtLeast_pyPS hδu_ord) (hasOrderAtLeast_zero_order Rtilde'.1)
    · simpa using hasOrderAtLeast_mul (hasOrderAtLeast_mono (by omega) hδu_ord) (hasOrderAtLeast_zero_order _)
  have hCm_ord : HasOrderAtLeast Cm.1 (M1 + 2) := by
    change HasOrderAtLeast (δu.1 * Rtilde'.1) (M1 + 2)
    simpa using hasOrderAtLeast_mul (hasOrderAtLeast_mono (by omega) hδu_ord) (hasOrderAtLeast_zero_order _)
  have hspan_1 : ∀ a : Fin (M1 + 1), ∃ a0 b0 : Conv2,
      (⟨X2, hasRadius2_X2⟩ : Conv2) ^ a.1 * (⟨Y2, hasRadius2_Y2⟩ : Conv2) ^ (M1 - a.1) =
        a0 * A1 + b0 * B1 :=
    fun a => hM1 a.1 (M1 - a.1) (by omega)
  obtain ⟨ψ21, ψ22, hψ21, hψ22, hcomp2⟩ := moser_trick (F0 := H) (F1 := G0) (D := D)
    (A0 := A1) (B0 := B1) (δA := δA) (δB := δB) (C := Cm) (M := M1)
    hpxH hpyH hpx_D hpy_D hdiff_D hspan_1 hδA_ord hδB_ord hCm_ord
  -- Step 4: Compose (ψ21, ψ22) with (ψR1, ψR2) and add c back!
  have hψR1_0 : c2 ψR1.1 0 0 = 0 := by
    have h := hψR1 0 0 (by omega); rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h; exact h
  have hψR2_0 : c2 ψR2.1 0 0 = 0 := by
    have h := hψR2 0 0 (by omega); rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h; exact h
  have hψ21_0 : c2 ψ21.1 0 0 = 0 := by
    have h := hψ21 0 0 (by omega); rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h; exact h
  have hψ22_0 : c2 ψ22.1 0 0 = 0 := by
    have h := hψ22 0 0 (by omega); rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h; exact h
  let g1 : Conv2 := ⟨compPS ψ21.1 ψR1.1 ψR2.1, hasRadius2_compPS ψ21.2 ψR1.2 ψR2.2 hψR1_0 hψR2_0⟩
  let g2 : Conv2 := ⟨compPS ψ22.1 ψR1.1 ψR2.1, hasRadius2_compPS ψ22.2 ψR1.2 ψR2.2 hψR1_0 hψR2_0⟩
  have hg1_ord : HasOrderAtLeast (g1.1 - X2) 2 := by
    have hsplit : g1.1 - X2 = (ψR1.1 - X2) + compPS (ψ21.1 - X2) ψR1.1 ψR2.1 := by
      change compPS ψ21.1 ψR1.1 ψR2.1 - X2 = _
      rw [compPS_sub, compPS_X2 hψR1_0]; ring
    rw [hsplit]
    exact hasOrderAtLeast_add hψR1 (hasOrderAtLeast_compPS hψ21 hψR1_0 hψR2_0)
  have hg2_ord : HasOrderAtLeast (g2.1 - Y2) 2 := by
    have hsplit : g2.1 - Y2 = (ψR2.1 - Y2) + compPS (ψ22.1 - Y2) ψR1.1 ψR2.1 := by
      change compPS ψ22.1 ψR1.1 ψR2.1 - Y2 = _
      rw [compPS_sub, compPS_Y2 hψR2_0]; ring
    rw [hsplit]
    exact hasOrderAtLeast_add hψR2 (hasOrderAtLeast_compPS hψ22 hψR1_0 hψR2_0)
  have hg1_0 : c2 g1.1 0 0 = 0 := by
    have h := hg1_ord 0 0 (by omega); rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h; exact h
  have hg2_0 : c2 g2.1 0 0 = 0 := by
    have h := hg2_ord 0 0 (by omega); rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h; exact h
  refine ⟨G0poly + MvPolynomial.C c, g1, g2, hg1_ord, hg2_ord, ?_⟩
  rw [map_add, evalMvPS_C, ← compPS_evalMvPS_X2_Y2 G0poly hg1_0 hg2_0, ← val_mvToConv2 G0poly]
  have hcomp_f0 : compPS G0.1 g1.1 g2.1 = f0.1 := by
    calc compPS G0.1 g1.1 g2.1
        = compPS (compPS G0.1 ψ21.1 ψ22.1) ψR1.1 ψR2.1 :=
          (compPS_assoc hψ21_0 hψ22_0 hψR1_0 hψR2_0).symm
      _ = compPS H.1 ψR1.1 ψR2.1 := by rw [hcomp2]
      _ = (E1 H).1 := rfl
      _ = f0.1 := by simp [H]
  rw [hcomp_f0]
  exact congrArg Subtype.val hf_eq

/-! ## Section 7b: `AnalyticAt ↔ Conv2` Bridge and Full Algebraization Theorem -/

/-- Evaluation of a convergent two-variable power series `a : Conv2` at `z : ℂ × ℂ`. -/
noncomputable def eval2 (a : Conv2) (z : ℂ × ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, c2 a.1 p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2

/-- Ring hom evaluating `MvPolynomial (Fin 2) ℂ` at `(g1, g2) : Conv2 × Conv2`. -/
noncomputable def evalMvConv2 (g1 g2 : Conv2) : MvPolynomial (Fin 2) ℂ →+* Conv2 :=
  MvPolynomial.eval₂Hom C2ConvHom ![g1, g2]

lemma val_evalMvConv2 (g1 g2 : Conv2) (P : MvPolynomial (Fin 2) ℂ) :
    (evalMvConv2 g1 g2 P).1 = evalMvPS g1.1 g2.1 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalMvConv2, C2ConvHom, evalMvPS_C]
  | add p q ihp ihq => rw [map_add, map_add, Subring.coe_add, ihp, ihq]
  | mul_X p idx ih =>
    rw [map_mul, map_mul, Subring.coe_mul, ih]
    fin_cases idx <;> simp [evalMvConv2, evalMvPS_X0, evalMvPS_X1]

lemma summable_eval2_norm {a : Conv2} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hb : ∀ i j, ‖c2 a.1 i j‖ * r ^ (i + j) ≤ C) {z : ℂ × ℂ} (hz : ‖z‖ < r) :
    Summable (fun p : ℕ × ℕ => ‖c2 a.1 p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2‖) := by
  let s : ℝ := (‖z‖ + r) / 2
  have hs : 0 < s := by have := norm_nonneg z; dsimp only [s]; linarith
  have hzs : ‖z‖ ≤ s := by dsimp only [s]; linarith
  have hsr : s < r := by dsimp only [s]; linarith
  have hs2 : Summable2 a.1 s s := summable2_of_bound hC hr hs hs hsr hsr hb
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hs2
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖z.1‖ ≤ s := le_trans (norm_fst_le z) hzs
  have h2 : ‖z.2‖ ≤ s := le_trans (norm_snd_le z) hzs
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 _) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) h2 _) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _))

lemma eval2_zero_pt (a : Conv2) : eval2 a 0 = c2 a.1 0 0 := by
  unfold eval2
  rw [tsum_eq_single (0, 0)]
  · simp
  · intro p hp
    have hor : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
    rcases hor with h1 | h2
    · simp [zero_pow h1]
    · simp [zero_pow h2]

lemma eval2_C2 (c : ℂ) (z : ℂ × ℂ) : eval2 (C2ConvHom c) z = c := by
  unfold eval2
  rw [tsum_eq_single (0, 0)]
  · change c2 (C2 c) 0 0 * z.1 ^ 0 * z.2 ^ 0 = c
    simp [c2_C2]
  · intro p hp
    have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
    change c2 (C2 c) p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2 = 0
    simp [c2_C2, hnot]

lemma eval2_add_eventually (a b : Conv2) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), eval2 (a + b) z = eval2 a z + eval2 b z := by
  obtain ⟨Ca, ra, hCa, hra, hba⟩ := a.2
  obtain ⟨Cb, rb, hCb, hrb, hbb⟩ := b.2
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ × ℂ) (lt_min hra hrb)) fun z hz => ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  show eval2 (a + b) z = eval2 a z + eval2 b z
  have hsa := (summable_eval2_norm hCa hra hba (lt_of_lt_of_le hz (min_le_left _ _))).of_norm
  have hsb := (summable_eval2_norm hCb hrb hbb (lt_of_lt_of_le hz (min_le_right _ _))).of_norm
  unfold eval2
  rw [← hsa.tsum_add hsb]
  refine tsum_congr fun p => ?_
  change c2 (a.1 + b.1) p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2 = _
  rw [c2_add]; ring

lemma eval2_mul_eventually (a b : Conv2) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), eval2 (a * b) z = eval2 a z * eval2 b z := by
  obtain ⟨Ca, ra, hCa, hra, hba⟩ := a.2
  obtain ⟨Cb, rb, hCb, hrb, hbb⟩ := b.2
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ × ℂ) (lt_min hra hrb)) fun z hz => ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  show eval2 (a * b) z = eval2 a z * eval2 b z
  have hna := summable_eval2_norm hCa hra hba (lt_of_lt_of_le hz (min_le_left _ _))
  have hnb := summable_eval2_norm hCb hrb hbb (lt_of_lt_of_le hz (min_le_right _ _))
  let fa : ℕ × ℕ → ℂ := fun p => c2 a.1 p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2
  let fb : ℕ × ℕ → ℂ := fun q => c2 b.1 q.1 q.2 * z.1 ^ q.1 * z.2 ^ q.2
  have hprod_norm : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => ‖fa pq.1 * fb pq.2‖) := by
    have hmul := hna.mul_of_nonneg hnb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact hmul.congr fun pq => (norm_mul (fa pq.1) (fb pq.2)).symm
  have hprod : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => fa pq.1 * fb pq.2) := hprod_norm.of_norm
  have hmul_eq : eval2 a z * eval2 b z = ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), fa pq.1 * fb pq.2 :=
    tsum_mul_tsum_of_summable_norm hna hnb
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
  let eqv := Equiv.sigmaFiberEquiv φ
  have hprod_sig : Summable (fun p : (r : ℕ × ℕ) × { pq // φ pq = r } => fa (eqv p).1 * fb (eqv p).2) :=
    eqv.summable_iff.mpr hprod
  have hfib : (∑' r : ℕ × ℕ, ∑' pq : { pq // φ pq = r }, fa pq.1.1 * fb pq.1.2) =
      ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), fa pq.1 * fb pq.2 :=
    (hprod_sig.tsum_sigma).symm.trans (eqv.tsum_eq (fun pq => fa pq.1 * fb pq.2))
  rw [hmul_eq, ← hfib]
  unfold eval2
  symm
  refine tsum_congr fun r => ?_
  -- Identify the fiber { pq // φ pq = r } with Finset.range (r.2 + 1) ×ˢ Finset.range (r.1 + 1)!
  let S : Finset (ℕ × ℕ) := Finset.range (r.2 + 1) ×ˢ Finset.range (r.1 + 1)
  let e : S ≃ { pq // φ pq = r } :=
    { toFun := fun x =>
        ⟨((x.1.2, x.1.1), (r.1 - x.1.2, r.2 - x.1.1)), by
          have hx := Finset.mem_product.mp x.2
          have h1 : x.1.2 ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx.2)
          have h2 : x.1.1 ≤ r.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx.1)
          exact Prod.ext (Nat.add_sub_of_le h1) (Nat.add_sub_of_le h2)⟩
      invFun := fun y =>
        ⟨(y.1.1.2, y.1.1.1), by
          have hy : y.1.1.1 + y.1.2.1 = r.1 ∧ y.1.1.2 + y.1.2.2 = r.2 := Prod.mk.inj y.2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun y => by
        have hy : y.1.1.1 + y.1.2.1 = r.1 ∧ y.1.1.2 + y.1.2.2 = r.2 := Prod.mk.inj y.2
        apply Subtype.ext
        exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
  rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
  have hattach : (∑ x ∈ S.attach, fa (e x).1.1 * fb (e x).1.2) =
      ∑ x ∈ S, fa (x.2, x.1) * fb (r.1 - x.2, r.2 - x.1) :=
    Finset.sum_attach (s := S) (f := fun x => fa (x.2, x.1) * fb (r.1 - x.2, r.2 - x.1))
  rw [hattach]
  simp only [S, Finset.sum_product, fa, fb]
  change (∑ q ∈ Finset.range (r.2 + 1), ∑ p ∈ Finset.range (r.1 + 1),
      c2 a.1 p q * z.1 ^ p * z.2 ^ q * (c2 b.1 (r.1 - p) (r.2 - q) * z.1 ^ (r.1 - p) * z.2 ^ (r.2 - q))) =
    c2 (a.1 * b.1) r.1 r.2 * z.1 ^ r.1 * z.2 ^ r.2
  rw [c2_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq' : q ≤ r.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  calc c2 a.1 p q * z.1 ^ p * z.2 ^ q * (c2 b.1 (r.1 - p) (r.2 - q) * z.1 ^ (r.1 - p) * z.2 ^ (r.2 - q))
      = c2 a.1 p q * c2 b.1 (r.1 - p) (r.2 - q) * (z.1 ^ p * z.1 ^ (r.1 - p)) * (z.2 ^ q * z.2 ^ (r.2 - q)) := by ring
    _ = c2 a.1 p q * c2 b.1 (r.1 - p) (r.2 - q) * z.1 ^ r.1 * z.2 ^ r.2 := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hp', Nat.add_sub_of_le hq']

lemma eval2_evalMvConv2_eventually (P : MvPolynomial (Fin 2) ℂ) (g1 g2 : Conv2) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      eval2 (evalMvConv2 g1 g2 P) z = MvPolynomial.eval ![eval2 g1 z, eval2 g2 z] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine Filter.Eventually.of_forall fun z => ?_
    simp [evalMvConv2, eval2_C2]
  | add p q ihp ihq =>
    have hadd := eval2_add_eventually (evalMvConv2 g1 g2 p) (evalMvConv2 g1 g2 q)
    filter_upwards [hadd, ihp, ihq] with z h1 h2 h3
    rw [map_add, map_add, h1, h2, h3]
  | mul_X p idx ih =>
    have hmul := eval2_mul_eventually (evalMvConv2 g1 g2 p) (evalMvConv2 g1 g2 (MvPolynomial.X idx))
    filter_upwards [hmul, ih] with z h1 h2
    rw [map_mul, map_mul, h1, h2]
    fin_cases idx <;> simp [evalMvConv2]

/-- Continuous multilinear map sending `v : Fin n → ℂ × ℂ` to `(∏_{k < i} (v k).1) * (∏_{k ≥ i} (v k).2)`. -/
noncomputable def monomMLM (n i : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    fun k => if k.1 < i then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

lemma monomMLM_apply_const (n i : ℕ) (hi : i ≤ n) (z : ℂ × ℂ) :
    monomMLM n i (fun _ => z) = z.1 ^ i * z.2 ^ (n - i) := by
  simp only [monomMLM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have h1 : (∏ k : Fin n, (if k.1 < i then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ) z) =
      ∏ k : Fin n, if k.1 < i then z.1 else z.2 := by
    refine Finset.prod_congr rfl fun k _ => by split_ifs <;> rfl
  rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter fun k : Fin n => k.1 < i).card = i := by
    have heq : (Finset.univ.filter fun k : Fin n => k.1 < i) =
        (Finset.range i).attach.image fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hi⟩ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hk; exact ⟨k.1, hk, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  have hcard2 : (Finset.univ.filter fun k : Fin n => ¬ k.1 < i).card = n - i := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k => k.1 < i)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [hcard1, hcard2]

lemma norm_monomMLM_le (n i : ℕ) : ‖monomMLM n i‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  simp only [one_mul, monomMLM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
  split_ifs
  · exact norm_fst_le (v k)
  · exact norm_snd_le (v k)

/-- Formal multilinear power series associated to `a : Conv2`. -/
noncomputable def conv2Series (a : Conv2) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n => ∑ i ∈ Finset.range (n + 1), c2 a.1 i (n - i) • monomMLM n i

lemma conv2_hasFPowerSeriesOnBall (a : Conv2) :
    ∃ r : NNReal, 0 < r ∧ HasFPowerSeriesOnBall (eval2 a) (conv2Series a) 0 r := by
  obtain ⟨C, r, hC, hr, hb⟩ := a.2
  let s : NNReal := ⟨r / 2, by positivity⟩
  have hs_pos : (0 : NNReal) < s := by
    change (0 : ℝ) < r / 2; positivity
  have hs_val : (s : ℝ) = r / 2 := rfl
  have hr_le : (s : ENNReal) ≤ (conv2Series a).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound (conv2Series a) C (r := s) fun n => ?_
    calc ‖conv2Series a n‖ * (s : ℝ) ^ n
        ≤ (∑ i ∈ Finset.range (n + 1), ‖c2 a.1 i (n - i) • monomMLM n i‖) * (r / 2) ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ (∑ i ∈ Finset.range (n + 1), ‖c2 a.1 i (n - i)‖) * (r / 2) ^ n := by
          gcongr with i _
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomMLM_le n i)
      _ = ∑ i ∈ Finset.range (n + 1), (‖c2 a.1 i (n - i)‖ * r ^ (i + (n - i))) * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.add_sub_of_le hi', div_eq_mul_one_div, mul_pow]; ring
      _ ≤ ∑ _i ∈ Finset.range (n + 1), C * (1 / 2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i (n - i)) (by positivity)
      _ = C * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
          simp [Finset.sum_const, Finset.card_range]; ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (nat_succ_mul_half_pow_le_one n) hC
      _ = C := mul_one _
  refine ⟨s, hs_pos, ⟨hr_le, by exact_mod_cast hs_pos, fun {y} hy => ?_⟩⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < r := by
    have h1 : ‖y‖ < (s : ℝ) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy
      exact_mod_cast hy
    linarith
  have hna := summable_eval2_norm hC hr hb hy_lt
  have hsum_all := hna.of_norm
  -- Group eval2 a y by total degree n = p.1 + p.2 via Equiv.sigmaFiberEquiv!
  let φ : ℕ × ℕ → ℕ := fun q => q.1 + q.2
  let eqv := Equiv.sigmaFiberEquiv φ
  have hsig : Summable (fun p : (n : ℕ) × { q // φ q = n } =>
      c2 a.1 (eqv p).1 (eqv p).2 * y.1 ^ (eqv p).1 * y.2 ^ (eqv p).2) :=
    eqv.summable_iff.mpr hsum_all
  have hfib_summ : Summable (fun n : ℕ => ∑' p : { q // φ q = n },
      c2 a.1 p.1.1 p.1.2 * y.1 ^ p.1.1 * y.2 ^ p.1.2) :=
    hsig.sigma
  have hfib_eq : ∀ n : ℕ,
      (∑' p : { q // φ q = n }, c2 a.1 p.1.1 p.1.2 * y.1 ^ p.1.1 * y.2 ^ p.1.2) =
      conv2Series a n (fun _ => y) := by
    intro n
    let e : Finset.range (n + 1) ≃ { q // φ q = n } :=
      { toFun := fun i => ⟨(i.1, n - i.1), Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))⟩
        invFun := fun p => ⟨p.1.1, Finset.mem_range.mpr (by have : p.1.1 + p.1.2 = n := p.2; omega)⟩
        left_inv := fun i => Subtype.ext rfl
        right_inv := fun p => by
          have hp : p.1.1 + p.1.2 = n := p.2
          apply Subtype.ext
          exact Prod.ext rfl (by dsimp; omega) }
    rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    have hattach : (∑ i ∈ (Finset.range (n + 1)).attach,
        c2 a.1 (e i).1.1 (e i).1.2 * y.1 ^ (e i).1.1 * y.2 ^ (e i).1.2) =
        ∑ i ∈ Finset.range (n + 1), c2 a.1 i (n - i) * y.1 ^ i * y.2 ^ (n - i) :=
      Finset.sum_attach (s := Finset.range (n + 1)) (f := fun i => c2 a.1 i (n - i) * y.1 ^ i * y.2 ^ (n - i))
    rw [hattach]
    simp only [conv2Series, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [monomMLM_apply_const n i hi' y, mul_assoc]
  have hsum_n : HasSum (fun n : ℕ => conv2Series a n (fun _ => y)) (eval2 a y) := by
    have htsum : (∑' n : ℕ, conv2Series a n (fun _ => y)) = eval2 a y := by
      simp_rw [← hfib_eq]
      exact (hsig.tsum_sigma).symm.trans (eqv.tsum_eq (fun q : ℕ × ℕ => c2 a.1 q.1 q.2 * y.1 ^ q.1 * y.2 ^ q.2))
    rw [← htsum]
    exact (hfib_summ.congr hfib_eq).hasSum
  exact hsum_n

lemma conv2_eval_analyticAt (a : Conv2) : AnalyticAt ℂ (eval2 a) 0 := by
  obtain ⟨r, _, hfp⟩ := conv2_hasFPowerSeriesOnBall a
  exact hfp.analyticAt

lemma conv2_hasFDerivAt_zero (a : Conv2) :
    HasFDerivAt (eval2 a)
      (c2 a.1 1 0 • ContinuousLinearMap.fst ℂ ℂ ℂ + c2 a.1 0 1 • ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
  obtain ⟨r, _, hfp⟩ := conv2_hasFPowerSeriesOnBall a
  have hd := hfp.hasFPowerSeriesAt.hasFDerivAt
  have hmap : continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) ℂ (conv2Series a 1) =
      c2 a.1 1 0 • ContinuousLinearMap.fst ℂ ℂ ℂ + c2 a.1 0 1 • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, continuousMultilinearCurryFin1_apply, conv2Series, sum_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsnoc : (Fin.snoc 0 z : Fin 1 → ℂ × ℂ) = fun _ => z := by
      funext k; fin_cases k; rfl
    have h0 : monomMLM 1 0 (fun _ => z) = z.2 := by simpa using monomMLM_apply_const 1 0 (by omega) z
    have h1 : monomMLM 1 1 (fun _ => z) = z.1 := by simpa using monomMLM_apply_const 1 1 (le_refl 1) z
    rw [hsnoc, h0, h1]; ring
  rwa [hmap] at hd

/-- Extract a convergent two-variable power series `a : Conv2` representing any `AnalyticAt ℂ f 0`. -/
lemma analyticAt_to_conv2 {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ a : Conv2, ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f z = eval2 a z := by
  obtain ⟨p, r, hfp⟩ := hf
  obtain ⟨s, hs0, hsr⟩ : ∃ s : NNReal, 0 < s ∧ (s : ENNReal) < r := by
    have hlt := ENNReal.lt_iff_exists_nnreal_btwn.mp hfp.r_pos
    rcases hlt with ⟨s, hs0, hsr⟩
    exact ⟨s, by exact_mod_cast hs0, hsr⟩
  have hs_lt_rad : (s : ENNReal) < p.radius := lt_of_lt_of_le hsr hfp.r_le
  have hsumm_p : Summable (fun n : ℕ => ‖p n‖ * (s : ℝ) ^ n) :=
    p.summable_norm_mul_pow hs_lt_rad
  let C : ℝ := ∑' n : ℕ, ‖p n‖ * (s : ℝ) ^ n
  have hC : 0 ≤ C := tsum_nonneg fun n => by positivity
  have hp_bound : ∀ n : ℕ, ‖p n‖ * (s : ℝ) ^ n ≤ C := fun n =>
    hsumm_p.le_tsum n fun m _ => by positivity
  -- Define Taylor coefficients c_f i j by expanding p (i + j) on basis vectors (1, 0) and (0, 1)
  let eVec : ∀ n, Finset (Fin n) → (Fin n → ℂ × ℂ) := fun n S k => if k ∈ S then (1, 0) else (0, 1)
  let c_f : ℕ → ℕ → ℂ := fun i j =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i),
      p (i + j) (eVec (i + j) S)
  have hrad_f : HasRadius2 (mk2 c_f) := by
    refine ⟨C, (s : ℝ) / 2, hC, by have : (0 : ℝ) < s := hs0; positivity, fun i j => ?_⟩
    rw [c2_mk2]
    have heVec_norm : ∀ (n : ℕ) (S : Finset (Fin n)) (k : Fin n), ‖eVec n S k‖ = 1 := by
      intro n S k; simp only [eVec]; split_ifs <;> simp [Prod.norm_def]
    have hterm_le : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i),
        ‖p (i + j) (eVec (i + j) S)‖ ≤ ‖p (i + j)‖ := by
      intro S _
      have hle := (p (i + j)).le_opNorm (eVec (i + j) S)
      simp only [heVec_norm, Finset.prod_const_one, mul_one] at hle
      exact hle
    have hcard_le : ((Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i)).card ≤ 2 ^ (i + j) := by
      calc _ ≤ (Finset.univ : Finset (Finset (Fin (i + j)))).card := Finset.card_filter_le _ _
        _ = 2 ^ (i + j) := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    calc ‖c_f i j‖ * ((s : ℝ) / 2) ^ (i + j)
        ≤ (∑ S ∈ (Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i),
            ‖p (i + j) (eVec (i + j) S)‖) * ((s : ℝ) / 2) ^ (i + j) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ (((Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i)).card * ‖p (i + j)‖) *
            ((s : ℝ) / 2) ^ (i + j) := by
          gcongr
          calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i),
                ‖p (i + j) (eVec (i + j) S)‖
              ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin (i + j)))).filter (fun S => S.card = i), ‖p (i + j)‖ :=
                Finset.sum_le_sum hterm_le
            _ = _ := by simp [Finset.sum_const]
      _ ≤ ((2 ^ (i + j) : ℕ) : ℝ) * ‖p (i + j)‖ * ((s : ℝ) / 2) ^ (i + j) := by
          gcongr
      _ = ‖p (i + j)‖ * (s : ℝ) ^ (i + j) := by
          push_cast; rw [div_pow]; field_simp
      _ ≤ C := hp_bound (i + j)
  let a : Conv2 := ⟨mk2 c_f, hrad_f⟩
  -- Key identity: p n (fun _ => z) = ∑ i ∈ range (n + 1), c_f i (n - i) * z.1^i * z.2^(n - i)!
  have hp_expand : ∀ (n : ℕ) (z : ℂ × ℂ),
      p n (fun _ => z) = ∑ i ∈ Finset.range (n + 1), c_f i (n - i) * z.1 ^ i * z.2 ^ (n - i) := by
    intro n z
    have hz_split : (fun _ : Fin n => z) = (fun _ : Fin n => z.1 • ((1 : ℂ), (0 : ℂ))) +
        (fun _ : Fin n => z.2 • ((0 : ℂ), (1 : ℂ))) := by
      ext k <;> simp
    have hadd := (p n).toMultilinearMap.map_add_univ (fun _ : Fin n => z.1 • ((1 : ℂ), (0 : ℂ)))
      (fun _ : Fin n => z.2 • ((0 : ℂ), (1 : ℂ)))
    have h1 : p n (fun _ => z) =
        ∑ S : Finset (Fin n), p n (fun k => if k ∈ S then z.1 • ((1 : ℂ), (0 : ℂ)) else z.2 • ((0 : ℂ), (1 : ℂ))) := by
      change (p n).toMultilinearMap (fun _ => z) = _
      rw [hz_split, hadd]
      refine Finset.sum_congr rfl fun S _ => rfl
    have h2 : ∀ S : Finset (Fin n),
        p n (fun k => if k ∈ S then z.1 • ((1 : ℂ), (0 : ℂ)) else z.2 • ((0 : ℂ), (1 : ℂ))) =
        p n (eVec n S) * z.1 ^ S.card * z.2 ^ (n - S.card) := by
      intro S
      have hsmul : (fun k : Fin n => if k ∈ S then z.1 • ((1 : ℂ), (0 : ℂ)) else z.2 • ((0 : ℂ), (1 : ℂ))) =
          fun k => (if k ∈ S then z.1 else z.2) • eVec n S k := by
        funext k; by_cases hk : k ∈ S <;> simp [hk, eVec]
      change (p n).toMultilinearMap _ = _
      rw [hsmul, MultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard1 : (Finset.univ.filter fun k : Fin n => k ∈ S).card = S.card := by
        congr 1; ext k; simp
      have hcard2 : (Finset.univ.filter fun k : Fin n => k ∉ S).card = n - S.card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k => k ∈ S)
        rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [hcard1, hcard2]
      change (z.1 ^ S.card * z.2 ^ (n - S.card)) * p n (eVec n S) = _
      ring
    rw [h1]
    simp_rw [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd_i : i + (n - i) = n := Nat.add_sub_of_le hi'
    have hsum_const : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
        p n (eVec n S) * z.1 ^ S.card * z.2 ^ (n - S.card)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i), p n (eVec n S)) *
          z.1 ^ i * z.2 ^ (n - i) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
    rw [hsum_const]
    have hcf : ∀ m, i + m = n →
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i), p n (eVec n S)) = c_f i m :=
      fun m hm => by subst hm; rfl
    rw [hcf (n - i) hadd_i]
  -- Compare f z and eval2 a z using conv2_hasFPowerSeriesOnBall + HasSum.unique!
  obtain ⟨ra, hra_pos, hfp_a⟩ := conv2_hasFPowerSeriesOnBall a
  have hmin_pos : (0 : ℝ) < min (s : ℝ) (ra : ℝ) := lt_min (by exact_mod_cast hs0) (by exact_mod_cast hra_pos)
  refine ⟨a, Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ × ℂ) hmin_pos) fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_eball_r : z ∈ Metric.eball (0 : ℂ × ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    have h1 : (‖z‖₊ : ℝ) < (s : ℝ) := lt_of_lt_of_le hz (min_le_left _ _)
    have h2 : (‖z‖₊ : ENNReal) < (s : ENNReal) := by exact_mod_cast h1
    exact lt_trans h2 hsr
  have hz_eball_ra : z ∈ Metric.eball (0 : ℂ × ℂ) (ra : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    have h1 : (‖z‖₊ : ℝ) < (ra : ℝ) := lt_of_lt_of_le hz (min_le_right _ _)
    exact_mod_cast h1
  have hhasSum_f : HasSum (fun n => p n (fun _ => z)) (f z) := by
    simpa using hfp.hasSum hz_eball_r
  have hhasSum_a : HasSum (fun n => conv2Series a n (fun _ => z)) (eval2 a z) := by
    simpa using hfp_a.hasSum hz_eball_ra
  have hseries_eq : (fun n => conv2Series a n (fun _ => z)) = (fun n => p n (fun _ => z)) := by
    ext n
    rw [hp_expand n z]
    simp only [conv2Series, sum_apply, smul_apply, smul_eq_mul, a, c2_mk2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [monomMLM_apply_const n i hi' z, mul_assoc]
  rw [hseries_eq] at hhasSum_a
  exact hhasSum_f.unique hhasSum_a

/-- **Main Theorem (Disproof of `OMA.S_mo_330321.main`)**:
Every germ `f : ℂ × ℂ → ℂ` analytic at `0` is locally equivalent via a holomorphic change of
coordinates at `0` (with invertible derivative at `0`) to a polynomial in two variables! -/
theorem every_analytic_isAlgebraizable (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ (g : ℂ × ℂ → ℂ × ℂ) (P : MvPolynomial (Fin 2) ℂ),
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ Function.Bijective (fderiv ℂ g 0) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f x = MvPolynomial.eval ![(g x).1, (g x).2] P := by
  obtain ⟨a, hfa⟩ := analyticAt_to_conv2 hf
  obtain ⟨P, g1, g2, hg1_ord, hg2_ord, ha_eq⟩ := every_conv2_algebraizable a
  have ha_conv : a = evalMvConv2 g1 g2 P := Subtype.ext (ha_eq.trans (val_evalMvConv2 g1 g2 P).symm)
  let g : ℂ × ℂ → ℂ × ℂ := fun z => (eval2 g1 z, eval2 g2 z)
  have hg_an : AnalyticAt ℂ g 0 := (conv2_eval_analyticAt g1).prod (conv2_eval_analyticAt g2)
  have hg1_00 : c2 g1.1 0 0 = 0 := by
    have h := hg1_ord 0 0 (by omega); rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h; exact h
  have hg2_00 : c2 g2.1 0 0 = 0 := by
    have h := hg2_ord 0 0 (by omega); rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h; exact h
  have hg1_10 : c2 g1.1 1 0 = 1 := by
    have h := hg1_ord 1 0 (by omega); rw [c2_sub, c2_X2, if_pos ⟨rfl, rfl⟩] at h; exact sub_eq_zero.mp h
  have hg1_01 : c2 g1.1 0 1 = 0 := by
    have h := hg1_ord 0 1 (by omega); rw [c2_sub, c2_X2, if_neg (by omega), sub_zero] at h; exact h
  have hg2_10 : c2 g2.1 1 0 = 0 := by
    have h := hg2_ord 1 0 (by omega); rw [c2_sub, c2_Y2, if_neg (by omega), sub_zero] at h; exact h
  have hg2_01 : c2 g2.1 0 1 = 1 := by
    have h := hg2_ord 0 1 (by omega); rw [c2_sub, c2_Y2, if_pos ⟨rfl, rfl⟩] at h; exact sub_eq_zero.mp h
  have hg_zero : g 0 = 0 := Prod.ext ((eval2_zero_pt g1).trans hg1_00) ((eval2_zero_pt g2).trans hg2_00)
  have hg_fderiv : HasFDerivAt g (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have hd1 := conv2_hasFDerivAt_zero g1
    have hd2 := conv2_hasFDerivAt_zero g2
    rw [hg1_10, hg1_01] at hd1
    rw [hg2_10, hg2_01] at hd2
    have hprod := hd1.prodMk hd2
    have hmap : ((1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        ((0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      apply ContinuousLinearMap.ext; intro z; apply Prod.ext <;> simp
    rwa [hmap] at hprod
  have hg_bij : Function.Bijective (fderiv ℂ g 0) := by
    rw [hg_fderiv.fderiv]
    exact Function.bijective_id
  have hpoly : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f x = MvPolynomial.eval ![(g x).1, (g x).2] P := by
    have hev := eval2_evalMvConv2_eventually P g1 g2
    filter_upwards [hfa, hev] with x hx1 hx2
    rw [hx1, ha_conv, hx2]
  exact ⟨g, P, hg_an, hg_zero, hg_bij, hpoly⟩

end MO330321Dev

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330321.main) := by
  rintro ⟨f, hf, hnot⟩
  exact hnot (MO330321Dev.every_analytic_isAlgebraizable f hf)

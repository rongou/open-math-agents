import OMAStatements.S_mse_69180

namespace OMA

open S_mse_69180

lemma tau_eq : tau = (1 + Real.sqrt 5) / 2 := rfl

lemma tau_sq : tau ^ 2 = tau + 1 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [tau_eq]
  nlinarith [h5]

lemma tau_pos : 0 < tau := by
  rw [tau_eq]
  have := Real.sqrt_nonneg 5
  linarith

lemma sqrt5_irrational : Irrational (Real.sqrt 5) :=
  Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)

lemma tau_lin {a b : ℚ} (h : (a : ℝ) + (b : ℝ) * tau = 0) : a = 0 ∧ b = 0 := by
  rw [tau_eq] at h
  have hb : b = 0 := by
    by_contra hb
    apply sqrt5_irrational
    refine ⟨-(2 * a + b) / b, ?_⟩
    push_cast
    field_simp
    nlinarith [h]
  subst hb
  simp at h
  exact ⟨by exact_mod_cast h, rfl⟩

lemma tau_inj {a b c d : ℚ} (h : (a : ℝ) + (b : ℝ) * tau = (c : ℝ) + (d : ℝ) * tau) :
    a = c ∧ b = d := by
  have h0 : ((a - c : ℚ) : ℝ) + ((b - d : ℚ) : ℝ) * tau = 0 := by
    push_cast
    linarith [h]
  obtain ⟨h1, h2⟩ := tau_lin h0
  constructor <;> linarith

lemma tau_inj_int {a b c d : ℤ}
    (h : (a : ℝ) + (b : ℝ) * tau = (c : ℝ) + (d : ℝ) * tau) : a = c ∧ b = d := by
  have h' : ((a : ℚ) : ℝ) + ((b : ℚ) : ℝ) * tau = ((c : ℚ) : ℝ) + ((d : ℚ) : ℝ) * tau := by
    push_cast
    exact h
  obtain ⟨h1, h2⟩ := tau_inj h'
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma tau_mul {a b c d : ℚ} :
    ((a : ℝ) + (b : ℝ) * tau) * ((c : ℝ) + (d : ℝ) * tau)
      = ((a * c + b * d : ℚ) : ℝ) + ((a * d + b * c + b * d : ℚ) : ℝ) * tau := by
  push_cast
  linear_combination ((b : ℝ) * (d : ℝ)) * tau_sq

/-- Decidable sign test for `A + B * sqrt 5` with integers `A, B`. -/
def posZ (A B : ℤ) : Bool :=
  if 0 ≤ B then (decide (0 < A) || decide (A * A < 5 * B * B))
  else (decide (0 < A) && decide (5 * B * B < A * A))

lemma posZ_correct {A B : ℤ} :
    posZ A B = true ↔ (0 : ℝ) < (A : ℝ) + (B : ℝ) * Real.sqrt 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsnn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold posZ
  by_cases hB : 0 ≤ B
  · rw [if_pos hB]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    constructor
    · rintro (hA | hA)
      · have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
        have hB' : (0 : ℝ) ≤ (B : ℝ) * Real.sqrt 5 :=
          mul_nonneg (by exact_mod_cast hB) hsnn
        linarith
      · have hA' : (A : ℝ) * (A : ℝ) < 5 * (B : ℝ) * (B : ℝ) := by
          exact_mod_cast hA
        have hBnn : (0 : ℝ) ≤ (B : ℝ) * Real.sqrt 5 :=
          mul_nonneg (by exact_mod_cast hB) hsnn
        have hsq : ((B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5)
            = 5 * (B : ℝ) * (B : ℝ) := by
          have := h5
          nlinarith [this]
        nlinarith [hsq, hBnn, sq_nonneg ((B : ℝ) * Real.sqrt 5 - (A : ℝ)),
          sq_nonneg ((B : ℝ) * Real.sqrt 5 + (A : ℝ))]
    · intro hpos
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨hA0, hA5⟩ := hcon
      have hA0' : (A : ℝ) ≤ 0 := by exact_mod_cast hA0
      have hA5' : (5 : ℝ) * (B : ℝ) * (B : ℝ) ≤ (A : ℝ) * (A : ℝ) := by
        exact_mod_cast hA5
      have hBnn : (0 : ℝ) ≤ (B : ℝ) * Real.sqrt 5 :=
        mul_nonneg (by exact_mod_cast hB) hsnn
      have hsq : ((B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5)
          = 5 * (B : ℝ) * (B : ℝ) := by nlinarith [h5]
      nlinarith [hsq, hBnn, hpos, hA0', hA5',
        sq_nonneg ((B : ℝ) * Real.sqrt 5 + (A : ℝ))]
  · rw [if_neg hB]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨hA, hA5⟩
      have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have hA5' : (5 : ℝ) * (B : ℝ) * (B : ℝ) < (A : ℝ) * (A : ℝ) := by
        exact_mod_cast hA5
      have hBlt : (B : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hB)
      have hBnn : (B : ℝ) * Real.sqrt 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hBlt) hsnn
      have hsq : ((B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5)
          = 5 * (B : ℝ) * (B : ℝ) := by nlinarith [h5]
      nlinarith [hsq, hBnn, hA',
        sq_nonneg ((B : ℝ) * Real.sqrt 5 + (A : ℝ)),
        sq_nonneg ((B : ℝ) * Real.sqrt 5 - (A : ℝ))]
    · intro hpos
      have hBlt : (B : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hB)
      have hBnn : (B : ℝ) * Real.sqrt 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hBlt) hsnn
      have hsq : ((B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5)
          = 5 * (B : ℝ) * (B : ℝ) := by nlinarith [h5]
      have hA' : (0 : ℝ) < (A : ℝ) := by linarith
      have hA5' : (5 : ℝ) * (B : ℝ) * (B : ℝ) < (A : ℝ) * (A : ℝ) := by
        nlinarith [hsq, hBnn, hpos, hA',
          sq_nonneg ((B : ℝ) * Real.sqrt 5 + (A : ℝ)),
          mul_neg_of_neg_of_pos hBlt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5))]
      constructor
      · exact_mod_cast hA'
      · exact_mod_cast hA5'

/-- Sign test for `a + b * tau`. -/
def posT (a b : ℤ) : Bool := posZ (2 * a + b) b

lemma posT_correct {a b : ℤ} :
    posT a b = true ↔ (0 : ℝ) < (a : ℝ) + (b : ℝ) * tau := by
  rw [posT, posZ_correct, tau_eq]
  constructor <;> intro h
  · have h' : ((2 * a + b : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 5 > 0 := h
    push_cast at h'
    linarith
  · have h' : ((2 * a + b : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 5 > 0 := by
      push_cast
      linarith
    exact h'

def sgnT (a b : ℤ) : ℤ :=
  if posT a b then 1 else if posT (-a) (-b) then -1 else 0

lemma neg_val {a b : ℤ} :
    ((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * tau = -((a : ℝ) + (b : ℝ) * tau) := by
  push_cast; ring

lemma sgnT_eq_one {a b : ℤ} : sgnT a b = 1 ↔ (0 : ℝ) < (a : ℝ) + (b : ℝ) * tau := by
  unfold sgnT
  by_cases h1 : posT a b = true
  · rw [if_pos h1]
    exact ⟨fun _ => posT_correct.mp h1, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : posT (-a) (-b) = true
    · rw [if_pos h2]
      constructor
      · intro h; exfalso; omega
      · intro hpos
        exfalso
        have hneg : (a : ℝ) + (b : ℝ) * tau < 0 := by
          have hh := posT_correct.mp h2
          rw [neg_val] at hh; linarith
        linarith
    · rw [if_neg h2]
      constructor
      · intro h; exfalso; omega
      · intro hpos; exact absurd (posT_correct.mpr hpos) h1

lemma sgnT_eq_neg_one {a b : ℤ} :
    sgnT a b = -1 ↔ (a : ℝ) + (b : ℝ) * tau < 0 := by
  unfold sgnT
  by_cases h1 : posT a b = true
  · rw [if_pos h1]
    constructor
    · intro h; exfalso; omega
    · intro hlt
      exfalso
      have hpos := posT_correct.mp h1
      linarith
  · rw [if_neg h1]
    by_cases h2 : posT (-a) (-b) = true
    · rw [if_pos h2]
      constructor
      · intro _
        have hh := posT_correct.mp h2
        rw [neg_val] at hh; linarith
      · intro _; rfl
    · rw [if_neg h2]
      constructor
      · intro h; exfalso; omega
      · intro hlt
        exfalso
        have hh : posT (-a) (-b) = true := by
          apply posT_correct.mpr
          rw [neg_val]; linarith
        exact h2 hh

lemma sgnT_eq_zero {a b : ℤ} :
    sgnT a b = 0 ↔ (a : ℝ) + (b : ℝ) * tau = 0 := by
  unfold sgnT
  by_cases h1 : posT a b = true
  · rw [if_pos h1]
    constructor
    · intro h; exfalso; omega
    · intro hz
      exfalso
      have hpos := posT_correct.mp h1
      linarith
  · rw [if_neg h1]
    by_cases h2 : posT (-a) (-b) = true
    · rw [if_pos h2]
      constructor
      · intro h; exfalso; omega
      · intro hz
        exfalso
        have hh := posT_correct.mp h2
        rw [neg_val] at hh; linarith
    · rw [if_neg h2]
      constructor
      · intro _
        have hn1 : ¬ (0 : ℝ) < (a : ℝ) + (b : ℝ) * tau :=
          fun hp => h1 (posT_correct.mpr hp)
        have hn2 : ¬ (0 : ℝ) < ((-a : ℤ) : ℝ) + ((-b : ℤ) : ℝ) * tau :=
          fun hp => h2 (posT_correct.mpr hp)
        rw [neg_val] at hn2
        linarith
      · intro _; rfl

lemma tau_mul_int {a b c d : ℤ} :
    ((a : ℝ) + (b : ℝ) * tau) * ((c : ℝ) + (d : ℝ) * tau)
      = ((a * c + b * d : ℤ) : ℝ) + ((a * d + b * c + b * d : ℤ) : ℝ) * tau := by
  push_cast
  linear_combination ((b : ℝ) * (d : ℝ)) * tau_sq

/-- Cross product on points. -/
def cr (a b : Point) : Point :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Dot product on points. -/
def dt (a b : Point) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma cr_zero : cr a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cr_one : cr a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cr_two : cr a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma cr_self (a : Point) : cr a a = 0 := by
  funext i
  fin_cases i <;> simp [cr_zero, cr_one, cr_two] <;> ring

lemma dt_cr_left (a b : Point) : dt a (cr a b) = 0 := by
  simp only [dt, cr_zero, cr_one, cr_two]; ring

lemma dt_cr_right (a b : Point) : dt b (cr a b) = 0 := by
  simp only [dt, cr_zero, cr_one, cr_two]; ring

lemma dt_lin_comb_cr (s t : ℝ) (d1 d2 : Point) :
    dt (s • d1 - t • d2) (cr d1 d2) = 0 := by
  simp only [dt, cr_zero, cr_one, cr_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma cr_smul_right (u v : Point) (t : ℝ) : cr u (t • v) = t • cr u v := by
  funext i
  fin_cases i <;> simp [cr] <;> ring

lemma cr_smul_left (u v : Point) (s : ℝ) : cr (s • u) v = s • cr u v := by
  funext i
  fin_cases i <;> simp [cr] <;> ring

lemma seg_param {a b x : Point} (hx : x ∈ segment ℝ a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • a + s • b := by
  rw [segment_eq_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, hs.1, hs.2, rfl⟩

lemma mem_seg_of_param {a b x : Point} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : x = (1 - s) • a + s • b) : x ∈ segment ℝ a b := by
  rw [segment_eq_image]
  exact ⟨s, ⟨hs0, hs1⟩, hx.symm⟩

lemma seg_comm' (a b : Point) : segment ℝ a b = segment ℝ b a := by
  rw [segment_eq_image, segment_eq_image]
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by module⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by module⟩

lemma coord_range {a b x : Point} (hx : x ∈ segment ℝ a b) (i : Fin 3) :
    (a i ≤ x i ∧ x i ≤ b i) ∨ (b i ≤ x i ∧ x i ≤ a i) := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_total (a i) (b i) with h | h
  · left
    have h1 : (0 : ℝ) ≤ s * (b i - a i) := mul_nonneg hs0 (by linarith)
    have h2 : s * (b i - a i) ≤ b i - a i := by
      have hm := mul_le_mul_of_nonneg_right hs1 (show (0:ℝ) ≤ b i - a i by linarith)
      linarith
    constructor <;> linarith
  · right
    have h3 : s * (b i - a i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    have hxform : (1 - s) * a i + s * b i = a i + s * (b i - a i) := by ring
    have h4 : (0 : ℝ) ≤ (1 - s) * (a i - b i) := mul_nonneg (by linarith) (by linarith)
    have heq : a i + s * (b i - a i) = b i + (1 - s) * (a i - b i) := by ring
    rw [hxform]
    constructor <;> linarith

lemma sub_param_eq {p1 p2 p3 p4 x : Point} {s t : ℝ}
    (h1 : x = (1 - s) • p1 + s • p2) (h2 : x = (1 - t) • p3 + t • p4) :
    p3 - p1 = s • (p2 - p1) - t • (p4 - p3) := by
  funext i
  have hi1 := congrFun h1 i
  have hi2 := congrFun h2 i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2 ⊢
  linarith

lemma det_ne_of_mem {p1 p2 p3 p4 x : Point}
    (hx1 : x ∈ segment ℝ p1 p2) (hx2 : x ∈ segment ℝ p3 p4) :
    dt (p3 - p1) (cr (p2 - p1) (p4 - p3)) = 0 := by
  obtain ⟨s, -, -, h1⟩ := seg_param hx1
  obtain ⟨t, -, -, h2⟩ := seg_param hx2
  rw [sub_param_eq h1 h2]
  exact dt_lin_comb_cr s t _ _

lemma exists_coord_ne {d : Point} (hd : d ≠ 0) : ∃ i, d i ≠ 0 := by
  by_contra h
  apply hd
  funext i
  rw [Pi.zero_apply]
  exact not_not.mp (fun hd0 => h ⟨i, hd0⟩)

lemma smul_of_cr_eq_zero {d1 d2 : Point} (hd1 : d1 ≠ 0) (hcr : cr d1 d2 = 0) :
    ∃ l : ℝ, d2 = l • d1 := by
  obtain ⟨i, hi⟩ := exists_coord_ne hd1
  refine ⟨d2 i / d1 i, ?_⟩
  have h0 := congrFun hcr 0
  have h1 := congrFun hcr 1
  have h2 := congrFun hcr 2
  simp only [cr_zero, cr_one, cr_two, Pi.zero_apply] at h0 h1 h2
  funext j
  fin_cases i <;> fin_cases j <;>
    simp at h0 h1 h2 hi ⊢ <;>
    field_simp <;>
    linarith [h0, h1, h2]

lemma not_mem_parallel {p1 p2 p3 p4 x : Point} (hd1 : p2 - p1 ≠ 0)
    (hcr : cr (p2 - p1) (p4 - p3) = 0) (hrcr : cr (p3 - p1) (p2 - p1) ≠ 0)
    (hx1 : x ∈ segment ℝ p1 p2) (hx2 : x ∈ segment ℝ p3 p4) : False := by
  apply hrcr
  obtain ⟨s, -, -, h1⟩ := seg_param hx1
  obtain ⟨t, -, -, h2⟩ := seg_param hx2
  obtain ⟨l, hl⟩ := smul_of_cr_eq_zero hd1 hcr
  rw [sub_param_eq h1 h2, hl]
  funext i
  fin_cases i <;> simp [cr] <;> ring

lemma incident_cross {w a b x : Point} (hcr : cr (a - w) (b - w) ≠ 0)
    (hx1 : x ∈ segment ℝ w a) (hx2 : x ∈ segment ℝ w b) : x = w := by
  obtain ⟨s, -, -, h1⟩ := seg_param hx1
  obtain ⟨t, -, -, h2⟩ := seg_param hx2
  have he : s • (a - w) = t • (b - w) := by
    funext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2 ⊢
    linarith
  obtain ⟨k, hk⟩ : ∃ k, cr (a - w) (b - w) k ≠ 0 := by
    by_contra hc
    apply hcr
    funext i
    rw [Pi.zero_apply]
    exact not_not.mp (fun hd0 => hc ⟨i, hd0⟩)
  have h0 : cr (a - w) (s • (a - w)) = cr (a - w) (t • (b - w)) := by rw [he]
  rw [cr_smul_right, cr_smul_right, cr_self, smul_zero] at h0
  have hk2 := congrFun h0 k
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hk2
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hk2.symm with h | h
    · exact h
    · exact absurd h hk
  rw [ht] at h2
  simpa using h2

lemma eq_of_mem_collinear {a b x y : Point}
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) (i : Fin 3)
    (hi : b i ≠ a i) (hxy : x i = y i) : x = y := by
  obtain ⟨s, -, -, h1⟩ := seg_param hx
  obtain ⟨t, -, -, h2⟩ := seg_param hy
  have hi1 := congrFun h1 i
  have hi2 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2
  rw [hi1, hi2] at hxy
  have hst : s = t := by
    have h0 : (s - t) * (b i - a i) = 0 := by linarith [hxy]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exfalso
      exact hi (by linarith [sub_eq_zero.mp h])
  rw [h1, h2, hst]

lemma collinear_touch {A W B x : Point} (i : Fin 3)
    (hAW : A i < W i) (hWB : W i < B i)
    (hx1 : x ∈ segment ℝ A W) (hx2 : x ∈ segment ℝ W B) : x = W := by
  have hr1 := coord_range hx1 i
  have hr2 := coord_range hx2 i
  have hxi : x i = W i := by
    rcases hr1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hr2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · linarith
      · linarith
    · linarith
  exact eq_of_mem_collinear hx1 (right_mem_segment ℝ A W) i (ne_of_gt hAW) hxi

lemma param_out_disjoint {p1 p2 p3 p4 x : Point} {i j : Fin 3}
    (hD : (p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i) ≠ 0)
    (hout : ((p3 - p1) i * (-(p4 - p3) j) - (p3 - p1) j * (-(p4 - p3) i)) /
              ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)) < 0 ∨
            1 < ((p3 - p1) i * (-(p4 - p3) j) - (p3 - p1) j * (-(p4 - p3) i)) /
              ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)) ∨
            ((p2 - p1) i * (p3 - p1) j - (p2 - p1) j * (p3 - p1) i) /
              ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)) < 0 ∨
            1 < ((p2 - p1) i * (p3 - p1) j - (p2 - p1) j * (p3 - p1) i) /
              ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)))
    (hx1 : x ∈ segment ℝ p1 p2) (hx2 : x ∈ segment ℝ p3 p4) : False := by
  obtain ⟨s, hs0, hs1, h1⟩ := seg_param hx1
  obtain ⟨t, ht0, ht1, h2⟩ := seg_param hx2
  have ei : s * (p2 - p1) i - t * (p4 - p3) i = (p3 - p1) i := by
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2 ⊢
    linarith
  have ej : s * (p2 - p1) j - t * (p4 - p3) j = (p3 - p1) j := by
    have hj1 := congrFun h1 j
    have hj2 := congrFun h2 j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj1 hj2 ⊢
    linarith
  have hsD : s * ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i))
      = (p3 - p1) i * (-(p4 - p3) j) - (p3 - p1) j * (-(p4 - p3) i) :=
    by linear_combination (-(p4 - p3) j) * ei + ((p4 - p3) i) * ej
  have htD : t * ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i))
      = (p2 - p1) i * (p3 - p1) j - (p2 - p1) j * (p3 - p1) i :=
    by linear_combination (-(p2 - p1) j) * ei + ((p2 - p1) i) * ej
  have hs_eq : s = ((p3 - p1) i * (-(p4 - p3) j) - (p3 - p1) j * (-(p4 - p3) i)) /
      ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)) := by
    rw [eq_div_iff hD]; exact hsD
  have ht_eq : t = ((p2 - p1) i * (p3 - p1) j - (p2 - p1) j * (p3 - p1) i) /
      ((p2 - p1) i * (-(p4 - p3) j) - (p2 - p1) j * (-(p4 - p3) i)) := by
    rw [eq_div_iff hD]; exact htD
  rcases hout with h | h | h | h
  · rw [hs_eq] at hs0; linarith
  · rw [hs_eq] at hs1; linarith
  · rw [ht_eq] at ht0; linarith
  · rw [ht_eq] at ht1; linarith

lemma cr_ne_of_mem {a b x : Point} (hx : x ∈ segment ℝ a b) : cr (b - a) (x - a) = 0 := by
  obtain ⟨s, -, -, h1⟩ := seg_param hx
  have e : x - a = s • (b - a) := by
    rw [h1]; module
  rw [e, cr_smul_right, cr_self, smul_zero]

def TAB : Array ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) := #[
  ((-4, -6), (0, 0), (0, 0)),
  ((5, 8), (-3, -5), (0, 0)),
  ((-3, -5), (1, 2), (2, 3)),
  ((-1, -1), (-3, -4), (0, -1)),
  ((-3, -5), (-1, -2), (-2, -3)),
  ((-3, -5), (0, 0), (-5, -8)),
  ((-2, -4), (0, 1), (-1, -2)),
  ((1, 2), (-1, -2), (-5, -8)),
  ((-2, -2), (1, 2), (1, 3)),
  ((1, 1), (-2, -3), (-2, -4)),
  ((1, 2), (3, 5), (0, 0)),
  ((5, 8), (3, 5), (0, 0)),
  ((1, 2), (-1, -1), (2, 4)),
  ((-2, -3), (1, 1), (-1, -2)),
  ((-1, -2), (-2, -3), (3, 5)),
  ((0, 0), (4, 6), (0, 0)),
  ((-2, -3), (0, 0), (-3, -5)),
  ((0, 0), (-1, -2), (3, 5)),
  ((-2, -3), (-3, -5), (-1, -2)),
  ((0, 1), (0, -1), (0, 1)),
  ((3, 5), (0, 0), (-5, -8)),
  ((-1, -2), (-4, -7), (-3, -5)),
  ((1, 2), (-2, -4), (0, 1)),
  ((-5, -8), (-2, -3), (-1, -1)),
  ((-2, -3), (-2, -3), (2, 3)),
  ((4, 6), (3, 5), (2, 3)),
  ((-1, -2), (-1, -1), (0, 0)),
  ((0, -1), (-2, -3), (-2, -3)),
  ((1, 2), (4, 6), (-2, -3)),
  ((-3, -4), (1, 1), (0, 0)),
  ((0, 0), (0, -1), (-1, -2)),
  ((-1, -1), (1, 2), (-2, -3)),
  ((1, 2), (1, 3), (0, 0)),
  ((3, 4), (1, 1), (0, 0)),
  ((-1, -2), (3, 5), (0, 0)),
  ((1, 2), (1, 2), (-5, -8)),
  ((2, 3), (2, 3), (2, 3)),
  ((1, 2), (-2, -3), (3, 5)),
  ((-4, -6), (-2, -2), (0, 0)),
  ((0, 0), (-2, -3), (-1, -2)),
  ((1, 1), (1, 2), (-2, -3)),
  ((-2, -3), (0, 0), (3, 5)),
  ((3, 5), (0, 0), (1, 2)),
  ((1, 2), (1, 2), (-1, -2)),
  ((1, 2), (2, 3), (-1, -1)),
  ((2, 3), (-3, -5), (-1, -2)),
  ((2, 4), (-1, -1), (-2, -3)),
  ((3, 5), (-1, -2), (-2, -3)),
  ((0, 0), (2, 3), (1, 2)),
  ((-2, -3), (2, 3), (-2, -3)),
  ((-1, -1), (0, 0), (5, 8)),
  ((0, 0), (1, 2), (3, 5)),
  ((1, 2), (-3, -5), (0, 0)),
  ((2, 3), (3, 5), (1, 2)),
  ((4, 6), (0, 0), (-6, -10)),
  ((1, 1), (0, 0), (1, 2)),
  ((-3, -5), (-3, -5), (-1, -1)),
]
def EDGES : List (ℕ × ℕ) := [
  (0, 21),
  (0, 24),
  (0, 26),
  (0, 43),
  (0, 53),
  (0, 49),
  (19, 45),
  (19, 53),
  (19, 52),
  (1, 22),
  (1, 25),
  (1, 27),
  (1, 44),
  (1, 54),
  (1, 50),
  (20, 46),
  (20, 54),
  (20, 53),
  (2, 23),
  (2, 26),
  (2, 28),
  (2, 45),
  (2, 55),
  (2, 51),
  (21, 47),
  (21, 55),
  (21, 54),
  (3, 24),
  (3, 27),
  (3, 29),
  (3, 46),
  (3, 56),
  (3, 52),
  (22, 48),
  (22, 56),
  (22, 55),
  (4, 25),
  (4, 28),
  (4, 30),
  (4, 47),
  (4, 38),
  (4, 53),
  (23, 49),
  (23, 38),
  (23, 56),
  (5, 26),
  (5, 29),
  (5, 31),
  (5, 48),
  (5, 39),
  (5, 54),
  (24, 50),
  (24, 39),
  (24, 38),
  (6, 27),
  (6, 30),
  (6, 32),
  (6, 49),
  (6, 40),
  (6, 55),
  (25, 51),
  (25, 40),
  (25, 39),
  (7, 28),
  (7, 31),
  (7, 33),
  (7, 50),
  (7, 41),
  (7, 56),
  (26, 52),
  (26, 41),
  (26, 40),
  (8, 29),
  (8, 32),
  (8, 34),
  (8, 51),
  (8, 42),
  (8, 38),
  (27, 53),
  (27, 42),
  (27, 41),
  (9, 30),
  (9, 33),
  (9, 35),
  (9, 52),
  (9, 43),
  (9, 39),
  (28, 54),
  (28, 43),
  (28, 42),
  (10, 31),
  (10, 34),
  (10, 36),
  (10, 53),
  (10, 44),
  (10, 40),
  (29, 55),
  (29, 44),
  (29, 43),
  (11, 32),
  (11, 35),
  (11, 37),
  (11, 54),
  (11, 45),
  (11, 41),
  (30, 56),
  (30, 45),
  (30, 44),
  (12, 33),
  (12, 36),
  (12, 19),
  (12, 55),
  (12, 46),
  (12, 42),
  (31, 38),
  (31, 46),
  (31, 45),
  (13, 34),
  (13, 37),
  (13, 20),
  (13, 56),
  (13, 47),
  (13, 43),
  (32, 39),
  (32, 47),
  (32, 46),
  (14, 35),
  (14, 19),
  (14, 21),
  (14, 38),
  (14, 48),
  (14, 44),
  (33, 40),
  (33, 48),
  (33, 47),
  (15, 36),
  (15, 20),
  (15, 22),
  (15, 39),
  (15, 49),
  (15, 45),
  (34, 41),
  (34, 49),
  (34, 48),
  (16, 37),
  (16, 21),
  (16, 23),
  (16, 40),
  (16, 50),
  (16, 46),
  (35, 42),
  (35, 50),
  (35, 49),
  (17, 19),
  (17, 22),
  (17, 24),
  (17, 41),
  (17, 51),
  (17, 47),
  (36, 43),
  (36, 51),
  (36, 50),
  (18, 20),
  (18, 23),
  (18, 25),
  (18, 42),
  (18, 52),
  (18, 48),
  (37, 44),
  (37, 52),
  (37, 51),
]
def PROTO_TAB : Array ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) := #[
  ((1, 0), (0, 0), (0, 0)),
  ((0, 1), (1, 0), (0, 0)),
  ((1, 1), (0, 0), (-1, 0)),
  ((1, 0), (1, 0), (0, 0)),
  ((1, 0), (0, 1), (0, 0)),
  ((1, 1), (1, 0), (0, 0)),
  ((0, 1), (1, 0), (1, -1)),
  ((2, -1), (0, 1), (2, -1)),
  ((0, 1), (0, 1), (2, -1)),
  ((-1, 1), (3, -1), (1, -1)),
  ((2, -1), (-1, 2), (0, 0)),
  ((-1, 2), (1, 1), (0, 0)),
  ((2, 0), (2, -1), (-3, 2)),
  ((-3, 3), (0, 0), (1, 0)),
  ((-3, 3), (2, -1), (0, 0)),
  ((-2, 2), (-2, 2), (2, 0)),
  ((5, -3), (1, 0), (0, 1)),
  ((5, -3), (2, -1), (2, 0)),
  ((-3, 2), (-3, 2), (5, -2)),
  ((-19, 11), (17, -10), (-28, 17)),
  ((-22, 14), (942, -582), (40, -24)),
  ((22, -14), (-40, 24), (942, -582)),
  ((10, -7), (0, 0), (5, -3)),
]
set_option maxHeartbeats 6400000 in
def MATS : Array (Fin 3 → Fin 3 → ℤ × ℤ) := #[
  ![![(-1, 1), (-1, 0), (0, 1)], ![(-1, 0), (0, -1), (1, -1)], ![(0, 1), (1, -1), (-1, 0)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, 1), (1, -1), (1, 0)], ![(1, -1), (1, 0), (0, 1)]],
  ![![(-1, 0), (0, -1), (1, -1)], ![(0, 1), (1, -1), (-1, 0)], ![(-1, 1), (-1, 0), (0, 1)]],
  ![![(-1, 0), (0, -1), (1, -1)], ![(0, 1), (1, -1), (-1, 0)], ![(1, -1), (1, 0), (0, -1)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(1, -1), (-1, 0), (0, 1)], ![(-1, 0), (0, 1), (-1, 1)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, -1), (-1, 1), (-1, 0)], ![(-1, 1), (-1, 0), (0, -1)]],
  ![![(0, -1), (-1, 1), (1, 0)], ![(1, -1), (1, 0), (0, -1)], ![(-1, 0), (0, -1), (1, -1)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(-1, 1), (1, 0), (0, 1)], ![(1, 0), (0, -1), (-1, 1)]],
  ![![(-1, 1), (-1, 0), (0, -1)], ![(1, 0), (0, 1), (1, -1)], ![(0, 1), (1, -1), (1, 0)]],
  ![![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)]],
  ![![(-1, 1), (-1, 0), (0, -1)], ![(1, 0), (0, 1), (1, -1)], ![(0, -1), (-1, 1), (-1, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(-1, 1), (-1, 0), (0, -1)], ![(1, 0), (0, 1), (1, -1)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(-1, 0), (0, 1), (-1, 1)], ![(0, -1), (1, -1), (-1, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(-1, 1), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (-1, 1)]],
  ![![(-1, 0), (0, 1), (-1, 1)], ![(0, 1), (-1, 1), (1, 0)], ![(-1, 1), (1, 0), (0, -1)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, 1), (1, -1), (1, 0)], ![(-1, 1), (-1, 0), (0, -1)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(1, 0), (0, -1), (1, -1)], ![(0, 1), (-1, 1), (1, 0)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(-1, 1), (1, 0), (0, -1)], ![(-1, 0), (0, 1), (-1, 1)]],
  ![![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(1, -1), (-1, 0), (0, 1)], ![(1, 0), (0, -1), (1, -1)]],
  ![![(-1, 1), (-1, 0), (0, 1)], ![(1, 0), (0, 1), (-1, 1)], ![(0, 1), (1, -1), (-1, 0)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(1, 0), (0, -1), (1, -1)], ![(0, -1), (1, -1), (-1, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(1, -1), (1, 0), (0, 1)], ![(-1, 0), (0, -1), (-1, 1)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(1, -1), (-1, 0), (0, -1)], ![(1, 0), (0, -1), (-1, 1)]],
  ![![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)]],
  ![![(-1, 0), (0, -1), (1, -1)], ![(0, -1), (-1, 1), (1, 0)], ![(-1, 1), (-1, 0), (0, 1)]],
  ![![(-1, 1), (-1, 0), (0, 1)], ![(1, 0), (0, 1), (-1, 1)], ![(0, -1), (-1, 1), (1, 0)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, 1), (-1, 1), (-1, 0)], ![(1, -1), (-1, 0), (0, -1)]],
  ![![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, -1), (1, -1), (1, 0)], ![(1, -1), (-1, 0), (0, -1)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(-1, 0), (0, 1), (-1, 1)], ![(0, 1), (-1, 1), (1, 0)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, -1), (1, -1), (1, 0)], ![(-1, 1), (1, 0), (0, 1)]],
  ![![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)], ![(2, 0), (0, 0), (0, 0)]],
  ![![(-1, 1), (1, 0), (0, 1)], ![(1, 0), (0, -1), (-1, 1)], ![(0, 1), (-1, 1), (-1, 0)]],
  ![![(-1, 0), (0, 1), (-1, 1)], ![(0, 1), (-1, 1), (1, 0)], ![(1, -1), (-1, 0), (0, 1)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, -1), (-1, 1), (-1, 0)], ![(1, -1), (1, 0), (0, 1)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, 1), (-1, 1), (-1, 0)], ![(-1, 1), (1, 0), (0, 1)]],
  ![![(-1, 0), (0, 1), (-1, 1)], ![(0, -1), (1, -1), (-1, 0)], ![(1, -1), (-1, 0), (0, 1)]],
  ![![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)], ![(2, 0), (0, 0), (0, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(1, -1), (1, 0), (0, 1)], ![(1, 0), (0, 1), (1, -1)]],
  ![![(0, -1), (-1, 1), (1, 0)], ![(1, -1), (1, 0), (0, -1)], ![(1, 0), (0, 1), (-1, 1)]],
  ![![(0, -1), (-1, 1), (1, 0)], ![(-1, 1), (-1, 0), (0, 1)], ![(-1, 0), (0, -1), (1, -1)]],
  ![![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)], ![(-2, 0), (0, 0), (0, 0)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(-1, 1), (1, 0), (0, 1)], ![(-1, 0), (0, 1), (1, -1)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(-1, 1), (1, 0), (0, -1)], ![(1, 0), (0, -1), (1, -1)]],
  ![![(-1, 1), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (-1, 1)], ![(0, -1), (-1, 1), (-1, 0)]],
  ![![(-1, 0), (0, 1), (-1, 1)], ![(0, -1), (1, -1), (-1, 0)], ![(-1, 1), (1, 0), (0, -1)]],
  ![![(-1, 1), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (-1, 1)], ![(0, 1), (1, -1), (1, 0)]],
  ![![(0, -1), (-1, 1), (1, 0)], ![(-1, 1), (-1, 0), (0, 1)], ![(1, 0), (0, 1), (-1, 1)]],
  ![![(-1, 1), (-1, 0), (0, 1)], ![(-1, 0), (0, -1), (1, -1)], ![(0, -1), (-1, 1), (1, 0)]],
  ![![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)], ![(-2, 0), (0, 0), (0, 0)]],
  ![![(0, 0), (0, 0), (-2, 0)], ![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (-2, 0), (0, 0)]],
  ![![(-1, 1), (1, 0), (0, 1)], ![(1, 0), (0, -1), (-1, 1)], ![(0, -1), (1, -1), (1, 0)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(1, -1), (-1, 0), (0, -1)], ![(-1, 0), (0, 1), (1, -1)]],
  ![![(0, 0), (0, 0), (-2, 0)], ![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)]],
]
def WIT : Array (ℕ × ℕ × ℤ × ℤ × ℤ) := #[
  (16, 0, 3, 5, 1),
  (2, 1, -1, -2, 1),
  (8, 2, -1, -2, 1),
  (7, 3, -3, -5, 1),
  (5, 4, -2, -4, 1),
  (2, 5, -1, -2, 1),
  (18, 6, 2, 3, 1),
  (17, 7, 2, 3, 1),
  (4, 8, -2, -2, 1),
  (12, 9, 2, 3, 1),
  (11, 8, 2, 3, 1),
  (16, 10, 3, 5, 1),
  (12, 1, 3, 5, 1),
  (10, 11, -3, -5, 1),
  (15, 8, 3, 5, 1),
  (7, 6, -2, -3, 1),
  (1, 12, 1, 1, 1),
  (10, 13, -3, -5, 1),
  (4, 14, -2, -4, 1),
  (2, 15, -1, -2, 1),
  (17, 16, -3, -5, 1),
  (4, 17, -4, -6, 1),
  (11, 1, -1, -2, 1),
  (2, 18, -1, -2, 1),
  (3, 19, -4, -6, 1),
  (12, 20, 3, 5, 1),
  (4, 4, -4, -6, 1),
  (8, 21, -1, -2, 1),
  (10, 22, 1, 1, 1),
  (17, 22, 2, 3, 1),
  (12, 23, -2, -3, 1),
  (12, 24, 1, 2, 1),
  (7, 25, -1, -2, 1),
  (4, 8, 2, 4, 1),
  (4, 5, 2, 4, 1),
  (11, 8, 1, 1, 1),
  (18, 26, 5, 8, 1),
  (11, 24, -2, -3, 1),
  (7, 2, -2, -3, 1),
  (0, 24, -6, -10, 1),
  (3, 11, 2, 2, 1),
  (4, 19, -4, -6, 1),
  (9, 27, 3, 5, 1),
  (0, 22, -2, -2, 1),
  (1, 28, -1, -2, 1),
  (3, 22, -4, -6, 1),
  (15, 29, -2, -3, 1),
  (11, 30, 1, 2, 1),
  (8, 30, 3, 5, 1),
  (7, 31, 3, 5, 1),
  (10, 32, -3, -5, 1),
  (0, 8, 4, 6, 1),
  (1, 12, 2, 3, 1),
  (8, 33, -1, -2, 1),
  (9, 29, 2, 3, 1),
  (5, 28, 0, -2, 1),
  (12, 4, -2, -3, 1),
  (8, 34, 1, 1, 1),
  (7, 3, -2, -3, 1),
  (12, 13, -2, -3, 1),
  (8, 35, 2, 3, 1),
  (7, 36, -3, -5, 1),
  (10, 30, -3, -5, 1),
  (1, 37, -3, -5, 1),
  (10, 17, 2, 3, 1),
  (18, 27, -3, -5, 1),
  (12, 38, 5, 8, 1),
  (3, 39, 6, 10, 1),
  (12, 40, 3, 5, 1),
  (3, 28, -2, -4, 1),
  (7, 41, -2, -3, 1),
  (2, 5, -1, -2, 1),
  (3, 30, -2, -2, 1),
  (15, 2, -1, -2, 1),
  (5, 10, 0, 2, 1),
  (3, 42, -2, -2, 1),
  (6, 43, -2, -4, 1),
  (17, 44, 2, 3, 1),
  (12, 29, -3, -5, 1),
  (15, 45, -2, -3, 1),
  (18, 31, 3, 5, 1),
  (7, 21, -1, -2, 1),
  (13, 6, -2, -3, 1),
  (5, 10, 2, 2, 1),
  (10, 11, 1, 2, 1),
  (3, 45, -2, -4, 1),
  (1, 12, -1, -1, 1),
  (17, 46, 3, 5, 1),
  (8, 0, 1, 2, 1),
  (7, 16, 3, 5, 1),
  (2, 35, 1, 2, 1),
  (0, 24, 2, 4, 1),
  (0, 47, 2, 4, 1),
  (1, 30, 1, 1, 1),
  (1, 37, 1, 1, 1),
  (8, 36, -1, -2, 1),
  (16, 10, -2, -3, 1),
  (11, 35, -1, -2, 1),
  (13, 11, -2, -3, 1),
  (5, 24, 2, 2, 1),
  (11, 30, -2, -3, 1),
  (10, 12, -3, -5, 1),
  (10, 39, -3, -5, 1),
  (10, 47, 3, 5, 1),
  (9, 12, -5, -8, 1),
  (5, 5, 2, 2, 1),
  (7, 10, -2, -3, 1),
  (10, 47, -1, -2, 1),
  (15, 18, -1, -2, 1),
  (4, 47, -2, -2, 1),
  (3, 22, 2, 2, 1),
  (0, 47, -2, -2, 1),
  (8, 48, -2, -3, 1),
  (0, 39, -2, -4, 1),
  (4, 4, 2, 4, 1),
  (1, 28, -2, -3, 1),
  (15, 49, 2, 3, 1),
  (8, 14, 1, 2, 1),
  (16, 40, 3, 5, 1),
  (12, 11, -3, -5, 1),
  (13, 35, 2, 3, 1),
  (3, 1, -4, -6, 1),
  (9, 15, -2, -3, 1),
  (12, 37, 2, 3, 1),
  (17, 6, 2, 3, 1),
  (7, 21, 2, 3, 1),
  (18, 36, -5, -8, 1),
  (18, 2, -2, -3, 1),
  (2, 49, 2, 4, 1),
  (5, 13, 2, 2, 1),
  (8, 34, 2, 3, 1),
  (16, 16, -3, -5, 1),
  (8, 33, -1, -2, 1),
  (9, 21, -2, -3, 1),
  (8, 29, 1, 2, 1),
  (2, 1, -1, -2, 1),
  (10, 17, -3, -5, 1),
  (17, 50, -3, -5, 1),
  (14, 51, 3, 5, 1),
  (2, 35, 1, 2, 1),
  (4, 8, -4, -6, 1),
  (8, 27, -2, -3, 1),
  (0, 8, -2, -4, 1),
  (2, 1, -1, -1, 1),
  (8, 16, 3, 5, 1),
  (10, 28, -2, -3, 1),
  (10, 34, -2, -3, 1),
  (9, 30, 2, 3, 1),
  (9, 11, 5, 8, 1),
  (4, 15, -2, -4, 1),
  (11, 22, -2, -3, 1),
  (12, 32, 5, 8, 1),
  (8, 52, -2, -3, 1),
  (4, 11, -2, -2, 1),
  (9, 37, 2, 3, 1),
  (0, 22, 2, 4, 1),
  (1, 28, 1, 2, 1),
  (0, 51, -2, -4, 1),
  (1, 12, 3, 5, 1),
  (7, 40, -2, -3, 1),
  (0, 39, 2, 4, 1),
  (4, 12, -2, -4, 1),
  (10, 34, 3, 5, 1),
  (3, 1, 2, 4, 1),
  (18, 44, -5, -8, 1),
  (12, 53, -3, -5, 1),
  (2, 18, -1, -2, 1),
  (14, 37, -3, -5, 1),
  (3, 54, -4, -6, 1),
  (2, 49, 1, 2, 1),
  (2, 2, 1, 2, 1),
]

noncomputable def castZ (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * tau

def tabEntry (n : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  TAB.getD n ((0, 0), (0, 0), (0, 0))

def ptZ (n : Fin 57) : Fin 3 → ℤ × ℤ :=
  ![ (tabEntry n.val).1, (tabEntry n.val).2.1, (tabEntry n.val).2.2 ]

noncomputable def pointN (n : Fin 57) : Point := fun i => castZ (ptZ n i)

def idxF (v : Vertex) : Fin 57 :=
  ⟨v.1.val * 19 + v.2.val, by
    have h1 := v.1.isLt
    have h2 := ZMod.val_lt v.2
    omega⟩

noncomputable def ptv (v : Vertex) : Point := pointN (idxF v)

lemma zmod_ext {a b : ZMod 19} (h : a.val = b.val) : a = b := Fin.ext h

lemma idxF_injective : Function.Injective idxF := by
  intro u v h
  have hval : u.1.val * 19 + u.2.val = v.1.val * 19 + v.2.val := by
    have := congrArg Fin.val h
    exact this
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  have hu2 := ZMod.val_lt u.2
  have hv2 := ZMod.val_lt v.2
  have h1 : u.1.val = v.1.val := by omega
  have h2 : u.2.val = v.2.val := by omega
  exact Prod.ext (Fin.ext h1) (zmod_ext h2)

set_option maxRecDepth 8192 in
lemma tab_nodup : ∀ i j : Fin 57, tabEntry i.val = tabEntry j.val → i = j := by decide

lemma pointN_injective : Function.Injective pointN := by
  intro n m h
  apply tab_nodup n m
  have hcoord : ∀ i : Fin 3, ptZ n i = ptZ m i := by
    intro i
    have hi := congrFun h i
    simp only [pointN, castZ] at hi
    obtain ⟨h1, h2⟩ := tau_inj_int hi
    exact Prod.ext h1 h2
  have e0 := hcoord 0
  have e1 := hcoord 1
  have e2 := hcoord 2
  simp only [ptZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two] at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

lemma ptv_injective : Function.Injective ptv :=
  pointN_injective.comp idxF_injective

lemma ptv_inLattice (v : Vertex) : inLattice (ptv v) := by
  intro i
  exact ⟨(ptZ (idxF v) i).1, (ptZ (idxF v) i).2, rfl⟩


/-- Elements of `ℤ(τ)` as coefficient pairs. -/
abbrev QT := ℤ × ℤ

noncomputable def castQT (x : QT) : ℝ := castZ x

def qaddQ (x y : QT) : QT := (x.1 + y.1, x.2 + y.2)
def qmulQ (x y : QT) : QT := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def qsubQ (x y : QT) : QT := (x.1 - y.1, x.2 - y.2)
def smulIntZ (m : ℤ) (x : QT) : QT := (m * x.1, m * x.2)

lemma castQT_add (x y : QT) : castQT (qaddQ x y) = castQT x + castQT y := by
  simp [castQT, castZ, qaddQ]; push_cast; ring

lemma castQT_sub (x y : QT) : castQT (qsubQ x y) = castQT x - castQT y := by
  simp [castQT, castZ, qsubQ]; push_cast; ring

lemma castQT_mul (x y : QT) : castQT (qmulQ x y) = castQT x * castQT y := by
  simp only [castQT, castZ, qmulQ]
  exact tau_mul_int.symm

lemma castQT_smulIntZ (m : ℤ) (x : QT) : castQT (smulIntZ m x) = (m : ℝ) * castQT x := by
  simp [castQT, castZ, smulIntZ]; push_cast; ring

lemma castQT_eq_zero {x : QT} (h : castQT x = 0) : x = (0, 0) := by
  have h0 : (x.1 : ℝ) + (x.2 : ℝ) * tau = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * tau := by
    simpa [castQT, castZ] using h
  obtain ⟨h1, h2⟩ := tau_inj_int h0
  exact Prod.ext h1 h2

lemma castQT_ne_zero {x : QT} (h : x ≠ (0, 0)) : castQT x ≠ 0 := by
  intro hc
  exact h (castQT_eq_zero hc)

noncomputable def castMatInt (M : Fin 3 → Fin 3 → QT) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => castQT (M i j)

noncomputable def castMat (M : Fin 3 → Fin 3 → QT) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • castMatInt M

def mulVecQ (M : Fin 3 → Fin 3 → QT) (x : Fin 3 → QT) : Fin 3 → QT :=
  fun i => qaddQ (qaddQ (qmulQ (M i 0) (x 0)) (qmulQ (M i 1) (x 1))) (qmulQ (M i 2) (x 2))

lemma castMatInt_mulVec (M : Fin 3 → Fin 3 → QT) (x : Fin 3 → QT) :
    (castMatInt M).mulVec (fun i => castQT (x i)) = fun i => castQT (mulVecQ M x i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, castMatInt, mulVecQ,
    castQT_add, castQT_mul]

def orthQ (M : Fin 3 → Fin 3 → QT) (i j : Fin 3) : QT :=
  qaddQ (qaddQ (qmulQ (M 0 i) (M 0 j)) (qmulQ (M 1 i) (M 1 j))) (qmulQ (M 2 i) (M 2 j))

lemma castMatInt_orth_entry (M : Fin 3 → Fin 3 → QT) (i j : Fin 3) :
    ((castMatInt M).transpose * (castMatInt M)) i j = castQT (orthQ M i j) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, castMatInt, orthQ,
    castQT_add, castQT_mul]

def matN (n : ℕ) : Fin 3 → Fin 3 → QT := MATS.getD n (fun _ _ => (0, 0))

def orthIntBool (M : Fin 3 → Fin 3 → QT) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    decide (orthQ M i j = if i = j then (4, 0) else (0, 0))

set_option maxRecDepth 8192 in
lemma mat_orth_decide : ∀ k : Fin 55, orthIntBool (matN k.val) = true := by decide

lemma orthIntBool_sound {M : Fin 3 → Fin 3 → QT} (h : orthIntBool M = true) :
    (castMat M).transpose * (castMat M) = 1 := by
  have hall : ∀ i ∈ List.finRange 3, ∀ j ∈ List.finRange 3,
      decide (orthQ M i j = if i = j then (4, 0) else (0, 0)) = true := by
    simpa [orthIntBool, List.all_eq_true] using h
  ext i j
  have hentry : ((castMatInt M).transpose * (castMatInt M)) i j = castQT (orthQ M i j) :=
    castMatInt_orth_entry M i j
  have hh := of_decide_eq_true (hall i (List.mem_finRange i) j (List.mem_finRange j))
  have hcast : ((castMat M).transpose * (castMat M)) i j
      = (1 / 4 : ℝ) * (((castMatInt M).transpose * (castMatInt M)) i j) := by
    simp [castMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, castMatInt]
    ring
  rw [hcast, hentry, hh]
  by_cases hij : i = j
  · subst hij
    simp [castQT, castZ]
  · simp [hij, castQT, castZ]

def tipZ : Fin 12 → Fin 3 → QT :=
  ![![(0, 1), (1, 0), (0, 0)], ![ (0, 0), (0, 1), (1, 0)], ![ (1, 0), (0, 0), (0, 1)],
    ![ (0, 1), (-1, 0), (0, 0)], ![ (0, 0), (0, 1), (-1, 0)], ![ (-1, 0), (0, 0), (0, 1)],
    ![ (0, -1), (1, 0), (0, 0)], ![ (0, 0), (0, -1), (1, 0)], ![ (1, 0), (0, 0), (0, -1)],
    ![ (0, -1), (-1, 0), (0, 0)], ![ (0, 0), (0, -1), (-1, 0)], ![ (-1, 0), (0, 0), (0, -1)]]

noncomputable def castVecZ (x : Fin 3 → QT) : Point := fun i => castQT (x i)

lemma redTips_castVecZ_tipZ (s : Fin 12) : redTips (castVecZ (tipZ s)) := by
  fin_cases s
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ])⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ])⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inr (Or.inr (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ])⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ])⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inr (Or.inl (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inr (Or.inr (by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]))⟩

lemma exists_tipZ_of_redTips {x : Point} (hx : redTips x) :
    ∃ s : Fin 12, x = castVecZ (tipZ s) := by
  obtain ⟨a, b, ha, hb, hform⟩ := hx
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · rcases hform with rfl | rfl | rfl
      · exact ⟨0, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨2, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
    · rcases hform with rfl | rfl | rfl
      · exact ⟨3, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨4, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨5, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
  · rcases hb with rfl | rfl
    · rcases hform with rfl | rfl | rfl
      · exact ⟨6, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨7, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨8, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
    · rcases hform with rfl | rfl | rfl
      · exact ⟨9, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨10, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩
      · exact ⟨11, by ext i; fin_cases i <;> simp [castVecZ, tipZ, castQT, castZ]⟩

def tipIntBool (M : Fin 3 → Fin 3 → QT) : Bool :=
  (List.finRange 12).all fun s => (List.finRange 12).any fun s' =>
    decide (∀ i : Fin 3, mulVecQ M (tipZ s) i = qmulQ (2, 0) (tipZ s' i))

set_option maxRecDepth 8192 in
lemma mat_tip_decide : ∀ k : Fin 55, tipIntBool (matN k.val) = true := by decide

lemma tipIntBool_sound {M : Fin 3 → Fin 3 → QT} (h : tipIntBool M = true) :
    ∀ x : Point, redTips x → redTips ((castMat M).mulVec x) := by
  intro x hx
  obtain ⟨s, rfl⟩ := exists_tipZ_of_redTips hx
  have hall : ∀ s ∈ List.finRange 12,
      (List.finRange 12).any (fun s' =>
        decide (∀ i : Fin 3, mulVecQ M (tipZ s) i = qmulQ (2, 0) (tipZ s' i))) = true := by
    simpa [tipIntBool, List.all_eq_true] using h
  obtain ⟨s', -, hs'⟩ := List.any_eq_true.mp (hall s (List.mem_finRange s))
  have hfun : mulVecQ M (tipZ s) = fun i => qmulQ (2, 0) (tipZ s' i) :=
    funext (of_decide_eq_true hs')
  have hmv : (castMat M).mulVec (castVecZ (tipZ s)) = castVecZ (tipZ s') := by
    show (castMat M).mulVec (fun i => castQT (tipZ s i)) = castVecZ (tipZ s')
    have h1 : (castMat M).mulVec (fun i => castQT (tipZ s i))
        = (1 / 2 : ℝ) • (fun i => castQT (mulVecQ M (tipZ s) i)) := by
      rw [castMat]
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, castMatInt, castQT_add, castQT_mul,
        mulVecQ, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hfun]
    funext i
    simp [castQT_mul, castQT, castZ, castVecZ, qmulQ, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmv]
  exact redTips_castVecZ_tipZ s'

def protoEntry (n : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  PROTO_TAB.getD n ((0, 0), (0, 0), (0, 0))

def protoZN (n : ℕ) : Fin 3 → ℤ × ℤ :=
  ![ (protoEntry n).1, (protoEntry n).2.1, (protoEntry n).2.2 ]

def protoZ (n : Fin 23) : Fin 3 → ℤ × ℤ := protoZN n.val

noncomputable def protoP (n : Fin 23) : Point := fun i => castZ (protoZ n i)

lemma protoP_mem : ∀ n : Fin 23, protoP n ∈ prototypes := by
  intro n
  fin_cases n
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inl ?_
    have he : protoEntry 0 = ((1, 0), (0, 0), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inl ?_)
    have he : protoEntry 1 = ((0, 1), (1, 0), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inl ?_))
    have he : protoEntry 2 = ((1, 1), (0, 0), (-1, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have he : protoEntry 3 = ((1, 0), (1, 0), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    have he : protoEntry 4 = ((1, 0), (0, 1), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    have he : protoEntry 5 = ((1, 1), (1, 0), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    have he : protoEntry 6 = ((0, 1), (1, 0), (1, -1)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    have he : protoEntry 7 = ((2, -1), (0, 1), (2, -1)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    have he : protoEntry 8 = ((0, 1), (0, 1), (2, -1)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    have he : protoEntry 9 = ((-1, 1), (3, -1), (1, -1)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    have he : protoEntry 10 = ((2, -1), (-1, 2), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
    have he : protoEntry 11 = ((-1, 2), (1, 1), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
    have he : protoEntry 12 = ((2, 0), (2, -1), (-3, 2)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))
    have he : protoEntry 13 = ((-3, 3), (0, 0), (1, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
    have he : protoEntry 14 = ((-3, 3), (2, -1), (0, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))
    have he : protoEntry 15 = ((-2, 2), (-2, 2), (2, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))
    have he : protoEntry 16 = ((5, -3), (1, 0), (0, 1)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    have he : protoEntry 17 = ((5, -3), (2, -1), (2, 0)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))
    have he : protoEntry 18 = ((-3, 2), (-3, 2), (5, -2)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
    have he : protoEntry 19 = ((-19, 11), (17, -10), (-28, 17)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))))
    have he : protoEntry 20 = ((-22, 14), (942, -582), (40, -24)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))))
    have he : protoEntry 21 = ((22, -14), (-40, 24), (942, -582)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring
  · simp only [prototypes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))))))))))))))
    have he : protoEntry 22 = ((10, -7), (0, 0), (5, -3)) := by decide
    ext i
    fin_cases i <;> simp [protoP, protoZ, protoZN, castZ, he] <;> ring

def ptZN (n : ℕ) : Fin 3 → ℤ × ℤ :=
  ![ (tabEntry n).1, (tabEntry n).2.1, (tabEntry n).2.2 ]

def ptQZ (n : ℕ) (k : Fin 3) : QT := ptZN n k

def protoQZ (n : ℕ) : Fin 3 → QT := fun k => protoZN n k

def findE : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 9999
  | (a, b) :: t, x, y => if a == x && b == y then 0 else findE t x y + 1

lemma findE_spec {l : List (ℕ × ℕ)} {x y : ℕ} (h : (x, y) ∈ l) :
    findE l x y < l.length ∧ l[findE l x y]? = some (x, y) := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    by_cases hab : (a == x && b == y) = true
    · obtain ⟨h1, h2⟩ : (a == x) = true ∧ (b == y) = true := by simpa using hab
      have hax : a = x := beq_iff_eq.mp h1
      have hby : b = y := beq_iff_eq.mp h2
      subst hax
      subst hby
      simp [findE, hab]
    · have hne : (a, b) ≠ (x, y) := by
        intro he
        apply hab
        rw [Prod.mk.injEq] at he
        simp [beq_iff_eq, he.1, he.2]
      have ht : (x, y) ∈ tl := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm hne
        · exact h1
      obtain ⟨hlt, hget⟩ := ih ht
      have hfe : findE ((a, b) :: tl) x y = findE tl x y + 1 := by
        show (if a == x && b == y then 0 else findE tl x y + 1) = findE tl x y + 1
        rw [if_neg hab]
      constructor
      · rw [hfe]
        simp only [List.length_cons]
        omega
      · rw [hfe]
        simp [List.getElem?_cons_succ, hget]

def edgeNB (i j : Fin 57) : Bool :=
  (i.val / 19 == 0 && j.val / 19 == 1 &&
    ((j.val % 19 + 19 - i.val % 19) % 19 == 2 || (j.val % 19 + 19 - i.val % 19) % 19 == 5 ||
     (j.val % 19 + 19 - i.val % 19) % 19 == 7)) ||
  (i.val / 19 == 0 && j.val / 19 == 2 &&
    ((j.val % 19 + 19 - i.val % 19) % 19 == 5 || (j.val % 19 + 19 - i.val % 19) % 19 == 15 ||
     (j.val % 19 + 19 - i.val % 19) % 19 == 11)) ||
  (i.val / 19 == 1 && j.val / 19 == 2 &&
    ((j.val % 19 + 19 - i.val % 19) % 19 == 7 || (j.val % 19 + 19 - i.val % 19) % 19 == 15 ||
     (j.val % 19 + 19 - i.val % 19) % 19 == 14))

instance (u v : Vertex) : Decidable (edge u v) := by
  unfold edge
  infer_instance

set_option maxRecDepth 8192 in
lemma edgeNB_mem : ∀ i j : Fin 57, edgeNB i j = true → (i.val, j.val) ∈ EDGES := by decide

set_option maxRecDepth 8192 in
lemma edge_iff_edgeNB : ∀ u v : Vertex, edge u v ↔ edgeNB (idxF u) (idxF v) = true := by decide

def edgeBoolE (e : ℕ) : Bool :=
  let ab := EDGES.getD e (0, 0)
  let w := WIT.getD e (0, 0, 0, 0, 1)
  (decide (w.1 < 23) && decide (w.2.1 < 55) && decide (0 < w.2.2.2.2) &&
   decide ((w.2.2.1, w.2.2.2.1) ≠ (0, 0)) &&
   decide (∀ k : Fin 3, smulIntZ (2 * w.2.2.2.2) (qsubQ (ptQZ ab.2 k) (ptQZ ab.1 k)) =
      qmulQ (w.2.2.1, w.2.2.2.1) (mulVecQ (matN w.2.1) (protoQZ w.1) k)))

set_option maxRecDepth 16384 in
lemma edgeBoolE_all : (List.finRange 171).all (fun e => edgeBoolE e.val) = true := by decide

lemma edgeBoolE_of_lt {e : ℕ} (he : e < 171) : edgeBoolE e = true :=
  List.all_eq_true.mp edgeBoolE_all ⟨e, he⟩ (List.mem_finRange _)

lemma castMat_mulVecQT (M : Fin 3 → Fin 3 → QT) (v : Fin 3 → QT) (k : Fin 3) :
    ((castMat M).mulVec (fun i => castQT (v i))) k
      = (1 / 2 : ℝ) * castQT (mulVecQ M v k) := by
  simp [castMat, castMatInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mulVecQ,
    castQT_add, castQT_mul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

set_option maxRecDepth 8192 in
lemma ptv_allowed {u v : Vertex} (huv : edge u v) : allowed (ptv v - ptv u) := by
  have hN : edgeNB (idxF u) (idxF v) = true := (edge_iff_edgeNB u v).mp huv
  have hmem : ((idxF u).val, (idxF v).val) ∈ EDGES := edgeNB_mem _ _ hN
  obtain ⟨helt, heget⟩ := findE_spec hmem
  have hlen : EDGES.length = 171 := rfl
  have he171 : findE EDGES (idxF u).val (idxF v).val < 171 := by
    rw [hlen] at helt
    exact helt
  have hab : EDGES.getD (findE EDGES (idxF u).val (idxF v).val) (0, 0)
      = ((idxF u).val, (idxF v).val) := by
    simp [List.getD, heget]
  have hh := edgeBoolE_of_lt he171
  simp only [edgeBoolE, Bool.and_eq_true, decide_eq_true_eq, hab] at hh
  have hp23 := hh.1.1.1.1
  have hm55 := hh.1.1.1.2
  have hcd := hh.1.1.2
  have hcne := hh.1.2
  have hcoord := hh.2
  set w := WIT.getD (findE EDGES (idxF u).val (idxF v).val) (0, 0, 0, 0, 1) with hwdef
  refine ⟨protoP ⟨w.1, hp23⟩, protoP_mem _, castMat (matN w.2.1), ?_, ?_,
    (w.2.2.1 : ℚ) / (w.2.2.2.2 : ℚ), (w.2.2.2.1 : ℚ) / (w.2.2.2.2 : ℚ), ?_, ?_⟩
  · exact orthIntBool_sound (mat_orth_decide ⟨w.2.1, hm55⟩)
  · exact tipIntBool_sound (mat_tip_decide ⟨w.2.1, hm55⟩)
  · have hcdR : ((w.2.2.2.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hcd.ne'
    have hne : ((w.2.2.1 : ℝ) + (w.2.2.2.1 : ℝ) * tau) ≠ 0 := castQT_ne_zero hcne
    have hrw : (w.2.2.1 : ℝ) / (w.2.2.2.2 : ℝ) + (w.2.2.2.1 : ℝ) / (w.2.2.2.2 : ℝ) * tau
        = ((w.2.2.1 : ℝ) + (w.2.2.2.1 : ℝ) * tau) / (w.2.2.2.2 : ℝ) := by ring
    push_cast
    rw [hrw]
    exact div_ne_zero hne hcdR
  · funext k
    have hcast : (2 * (w.2.2.2.2 : ℝ))
        * (castQT (ptQZ (idxF v).val k) - castQT (ptQZ (idxF u).val k))
        = ((w.2.2.1 : ℝ) + (w.2.2.2.1 : ℝ) * tau)
          * castQT (mulVecQ (matN w.2.1) (protoQZ w.1) k) := by
      have h := congrArg castQT (hcoord k)
      simp only [castQT_smulIntZ, castQT_sub, castQT_mul] at h
      have h2 : castQT (w.2.2.1, w.2.2.2.1)
          = (w.2.2.1 : ℝ) + (w.2.2.2.1 : ℝ) * tau := rfl
      rw [h2] at h
      push_cast at h
      exact h
    have hRHS : ((castMat (matN w.2.1)).mulVec (protoP ⟨w.1, hp23⟩)) k
        = (1 / 2 : ℝ) * castQT (mulVecQ (matN w.2.1) (protoQZ w.1) k) := by
      exact castMat_mulVecQT (matN w.2.1) (protoQZ w.1) k
    have hLHS : (ptv v - ptv u) k
        = castQT (ptQZ (idxF v).val k) - castQT (ptQZ (idxF u).val k) := by
      simp [ptv, pointN, ptZ, ptQZ, ptZN, castQT, castZ, Pi.sub_apply,
        Nat.mod_eq_of_lt (idxF v).isLt, Nat.mod_eq_of_lt (idxF u).isLt]
    have hcdR : ((w.2.2.2.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hcd.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS]
    push_cast
    field_simp
    linear_combination hcast

def qnegQ (x : QT) : QT := (-x.1, -x.2)

lemma castQT_negQ (x : QT) : castQT (qnegQ x) = -castQT x := by
  simp [castQT, castZ, qnegQ]; push_cast; ring

def subQ3 (x y : Fin 3 → QT) : Fin 3 → QT := fun k => qsubQ (x k) (y k)

def crQ (x y : Fin 3 → QT) : Fin 3 → QT :=
  ![qsubQ (qmulQ (x 1) (y 2)) (qmulQ (x 2) (y 1)),
    qsubQ (qmulQ (x 2) (y 0)) (qmulQ (x 0) (y 2)),
    qsubQ (qmulQ (x 0) (y 1)) (qmulQ (x 1) (y 0))]

def dtQ (x y : Fin 3 → QT) : QT :=
  qaddQ (qaddQ (qmulQ (x 0) (y 0)) (qmulQ (x 1) (y 1))) (qmulQ (x 2) (y 2))

def sgnQ (x : QT) : ℤ := sgnT x.1 x.2

lemma castVecZ_sub (x y : Fin 3 → QT) :
    castVecZ (subQ3 x y) = castVecZ x - castVecZ y := by
  funext k
  simp [castVecZ, subQ3, castQT_sub, Pi.sub_apply]

lemma castVecZ_cr (x y : Fin 3 → QT) :
    castVecZ (crQ x y) = cr (castVecZ x) (castVecZ y) := by
  funext k
  fin_cases k <;> simp [castVecZ, crQ, cr, castQT_sub, castQT_mul]

lemma castVecZ_dt (x y : Fin 3 → QT) :
    castQT (dtQ x y) = dt (castVecZ x) (castVecZ y) := by
  simp [dtQ, dt, castVecZ, castQT_add, castQT_mul]

lemma sgnQ_eq_one_iff {x : QT} : sgnQ x = 1 ↔ 0 < castQT x := sgnT_eq_one

lemma sgnQ_eq_neg_one_iff {x : QT} : sgnQ x = -1 ↔ castQT x < 0 := sgnT_eq_neg_one

lemma sgnQ_eq_zero_iff {x : QT} : sgnQ x = 0 ↔ castQT x = 0 := sgnT_eq_zero

lemma castQT_pos_of_sgnQ_eq_one {x : QT} (h : sgnQ x = 1) : 0 < castQT x :=
  sgnQ_eq_one_iff.mp h

lemma castQT_neg_of_sgnQ_eq_neg_one {x : QT} (h : sgnQ x = -1) : castQT x < 0 :=
  sgnQ_eq_neg_one_iff.mp h

lemma castQT_eq_zero_of_sgnQ_eq_zero {x : QT} (h : sgnQ x = 0) : castQT x = 0 :=
  sgnQ_eq_zero_iff.mp h

lemma castQT_ne_of_sgnQ_ne {x : QT} (h : sgnQ x ≠ 0) : castQT x ≠ 0 :=
  fun hc => h (sgnQ_eq_zero_iff.mpr hc)

lemma div_neg_of_sgn_pair {a b : QT}
    (h : (sgnQ a = 1 ∧ sgnQ b = -1) ∨ (sgnQ a = -1 ∧ sgnQ b = 1)) :
    castQT a / castQT b < 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact div_neg_of_pos_of_neg (castQT_pos_of_sgnQ_eq_one h1)
      (castQT_neg_of_sgnQ_eq_neg_one h2)
  · exact div_neg_of_neg_of_pos (castQT_neg_of_sgnQ_eq_neg_one h1)
      (castQT_pos_of_sgnQ_eq_one h2)

lemma one_lt_div_of_sgn_pair {a b : QT}
    (h : (sgnQ b = 1 ∧ sgnQ (qsubQ a b) = 1) ∨ (sgnQ b = -1 ∧ sgnQ (qsubQ a b) = -1)) :
    1 < castQT a / castQT b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb := castQT_pos_of_sgnQ_eq_one h1
    have h2' : 0 < castQT a - castQT b := by
      have hh := castQT_pos_of_sgnQ_eq_one h2
      rwa [castQT_sub] at hh
    exact (one_lt_div hb).mpr (by linarith)
  · have hb := castQT_neg_of_sgnQ_eq_neg_one h1
    have h2' : castQT a - castQT b < 0 := by
      have hh := castQT_neg_of_sgnQ_eq_neg_one h2
      rwa [castQT_sub] at hh
    have hb' : (0 : ℝ) < -castQT b := by linarith
    rw [← neg_div_neg_eq]
    apply (one_lt_div hb').mpr
    linarith

def sgnQT_ne (x : QT) : Bool := decide (sgnQ x ≠ 0)

def anyNe3 (v : Fin 3 → QT) : Bool :=
  sgnQT_ne (v 0) || sgnQT_ne (v 1) || sgnQT_ne (v 2)

def allZero3 (v : Fin 3 → QT) : Bool :=
  !sgnQT_ne (v 0) && !sgnQT_ne (v 1) && !sgnQT_ne (v 2)

lemma exists_sgnQ_ne_of_anyNe3 {v : Fin 3 → QT} (h : anyNe3 v = true) :
    ∃ k, sgnQ (v k) ≠ 0 := by
  unfold anyNe3 sgnQT_ne at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

lemma sgnQ_eq_zero_of_allZero3 {v : Fin 3 → QT} (h : allZero3 v = true) :
    ∀ k, sgnQ (v k) = 0 := by
  unfold allZero3 sgnQT_ne at h
  simp only [Bool.and_eq_true] at h
  have h0 : sgnQ (v 0) = 0 := by
    have hh : decide (sgnQ (v 0) ≠ 0) = false := by simpa using h.1.1
    exact not_not.mp (of_decide_eq_false hh)
  have h1 : sgnQ (v 1) = 0 := by
    have hh : decide (sgnQ (v 1) ≠ 0) = false := by simpa using h.1.2
    exact not_not.mp (of_decide_eq_false hh)
  have h2 : sgnQ (v 2) = 0 := by
    have hh : decide (sgnQ (v 2) ≠ 0) = false := by simpa using h.2
    exact not_not.mp (of_decide_eq_false hh)
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

lemma cr_eq_zero_of_allZero3 {x y : Fin 3 → QT} (h : allZero3 (crQ x y) = true) :
    cr (castVecZ x) (castVecZ y) = 0 := by
  rw [← castVecZ_cr]
  funext k
  simp only [castVecZ, Pi.zero_apply]
  exact castQT_eq_zero_of_sgnQ_eq_zero (sgnQ_eq_zero_of_allZero3 h k)

lemma cr_ne_of_anyNe3 {x y : Fin 3 → QT} (h : anyNe3 (crQ x y) = true) :
    cr (castVecZ x) (castVecZ y) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_sgnQ_ne_of_anyNe3 h
  intro h0
  have hk0 := congrFun h0 k
  rw [← castVecZ_cr] at hk0
  simp only [castVecZ, Pi.zero_apply] at hk0
  exact hk (sgnQ_eq_zero_iff.mpr hk0)

def ptQB (n : ℕ) : Fin 3 → QT := fun k => ptQZ n k

lemma ptv_castVecZ (v : Vertex) : ptv v = castVecZ (ptQB (idxF v).val) := by
  funext k
  simp [ptv, pointN, ptZ, castVecZ, ptQB, ptQZ, ptZN, castQT, castZ]

lemma edge_ne {u v : Vertex} (h : edge u v) : u ≠ v := by
  intro huv
  subst huv
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
  · exfalso; rw [h1] at h2; exact absurd h2 (by decide)
  · exfalso; rw [h1] at h2; exact absurd h2 (by decide)

lemma edge_findE_lt {u v : Vertex} (h : edge u v) :
    findE EDGES (idxF u).val (idxF v).val < 171 := by
  have hN : edgeNB (idxF u) (idxF v) = true := (edge_iff_edgeNB u v).mp h
  have hmem : ((idxF u).val, (idxF v).val) ∈ EDGES := edgeNB_mem _ _ hN
  obtain ⟨helt, -⟩ := findE_spec hmem
  have hlen : EDGES.length = 171 := rfl
  rwa [hlen] at helt

lemma edge_getD {u v : Vertex} (h : edge u v) :
    EDGES.getD (findE EDGES (idxF u).val (idxF v).val) (0, 0)
      = ((idxF u).val, (idxF v).val) := by
  have hN : edgeNB (idxF u) (idxF v) = true := (edge_iff_edgeNB u v).mp h
  have hmem : ((idxF u).val, (idxF v).val) ∈ EDGES := edgeNB_mem _ _ hN
  obtain ⟨-, heget⟩ := findE_spec hmem
  simp [List.getD, heget]

def edgeIdx (u v : Vertex) (h : edge u v) : Fin 171 :=
  ⟨findE EDGES (idxF u).val (idxF v).val, edge_findE_lt h⟩

def edgePts (e : Fin 171) : ℕ × ℕ := EDGES.getD e.val (0, 0)

lemma edgePts_edgeIdx {u v : Vertex} (h : edge u v) :
    edgePts (edgeIdx u v h) = ((idxF u).val, (idxF v).val) := edge_getD h

def negRatioB (N D : QT) : Bool :=
  (decide (sgnQ N = 1) && decide (sgnQ D = -1))
    || (decide (sgnQ N = -1) && decide (sgnQ D = 1))

def gt1RatioB (N D : QT) : Bool :=
  (decide (sgnQ D = 1) && decide (sgnQ (qsubQ N D) = 1))
    || (decide (sgnQ D = -1) && decide (sgnQ (qsubQ N D) = -1))

def outParamB (Ns Nt D : QT) : Bool :=
  negRatioB Ns D || gt1RatioB Ns D || negRatioB Nt D || gt1RatioB Nt D

lemma outParamB_spec {Ns Nt D : QT} (h : outParamB Ns Nt D = true) :
    castQT Ns / castQT D < 0 ∨ 1 < castQT Ns / castQT D ∨
      castQT Nt / castQT D < 0 ∨ 1 < castQT Nt / castQT D := by
  have key : ∀ N : QT, negRatioB N D = true → castQT N / castQT D < 0 := by
    intro N hN
    unfold negRatioB at hN
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hN
    exact div_neg_of_sgn_pair hN
  have key2 : ∀ N : QT, gt1RatioB N D = true → 1 < castQT N / castQT D := by
    intro N hN
    unfold gt1RatioB at hN
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hN
    exact one_lt_div_of_sgn_pair hN
  unfold outParamB at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · rcases (Bool.or_eq_true _ _).mp h with h | h
    · rcases (Bool.or_eq_true _ _).mp h with h | h
      · exact Or.inl (key _ h)
      · exact Or.inr (Or.inl (key2 _ h))
    · exact Or.inr (Or.inr (Or.inl (key _ h)))
  · exact Or.inr (Or.inr (Or.inr (key2 _ h)))

def det2Q (d1 d2 : Fin 3 → QT) (i j : Fin 3) : QT :=
  qsubQ (qmulQ (d1 i) (qnegQ (d2 j))) (qmulQ (d1 j) (qnegQ (d2 i)))

def numSQ (d1 d2 r : Fin 3 → QT) (i j : Fin 3) : QT :=
  qsubQ (qmulQ (r i) (qnegQ (d2 j))) (qmulQ (r j) (qnegQ (d2 i)))

def numTQ (d1 d2 r : Fin 3 → QT) (i j : Fin 3) : QT :=
  qsubQ (qmulQ (d1 i) (r j)) (qmulQ (d1 j) (r i))

def coplanarB (d1 d2 r : Fin 3 → QT) : Bool :=
  (List.finRange 3).any fun i => (List.finRange 3).any fun j =>
    sgnQT_ne (det2Q d1 d2 i j) && outParamB (numSQ d1 d2 r i j) (numTQ d1 d2 r i j) (det2Q d1 d2 i j)

lemma coplanarB_spec {d1 d2 r : Fin 3 → QT} (h : coplanarB d1 d2 r = true) :
    ∃ i j, sgnQ (det2Q d1 d2 i j) ≠ 0 ∧
      (castQT (numSQ d1 d2 r i j) / castQT (det2Q d1 d2 i j) < 0 ∨
       1 < castQT (numSQ d1 d2 r i j) / castQT (det2Q d1 d2 i j) ∨
       castQT (numTQ d1 d2 r i j) / castQT (det2Q d1 d2 i j) < 0 ∨
       1 < castQT (numTQ d1 d2 r i j) / castQT (det2Q d1 d2 i j)) := by
  unfold coplanarB at h
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  obtain ⟨j, -, hij⟩ := List.any_eq_true.mp hi
  simp only [Bool.and_eq_true] at hij
  obtain ⟨hD, hout⟩ := hij
  unfold sgnQT_ne at hD
  simp only [decide_eq_true_eq] at hD
  exact ⟨i, j, hD, outParamB_spec hout⟩

lemma cast_det2Q_real {A B C D : Fin 3 → QT} {i j : Fin 3} :
    castQT (det2Q (subQ3 B A) (subQ3 D C) i j)
      = (castVecZ B - castVecZ A) i * (-(castVecZ D - castVecZ C) j)
        - (castVecZ B - castVecZ A) j * (-(castVecZ D - castVecZ C) i) := by
  simp [det2Q, subQ3, castQT_sub, castQT_mul, castQT_negQ, castVecZ, Pi.sub_apply]

lemma cast_numSQ_real {A B C D : Fin 3 → QT} {i j : Fin 3} :
    castQT (numSQ (subQ3 B A) (subQ3 D C) (subQ3 C A) i j)
      = (castVecZ C - castVecZ A) i * (-(castVecZ D - castVecZ C) j)
        - (castVecZ C - castVecZ A) j * (-(castVecZ D - castVecZ C) i) := by
  simp [numSQ, subQ3, castQT_sub, castQT_mul, castQT_negQ, castVecZ, Pi.sub_apply]

lemma cast_numTQ_real {A B C D : Fin 3 → QT} {i j : Fin 3} :
    castQT (numTQ (subQ3 B A) (subQ3 D C) (subQ3 C A) i j)
      = (castVecZ B - castVecZ A) i * (castVecZ C - castVecZ A) j
        - (castVecZ B - castVecZ A) j * (castVecZ C - castVecZ A) i := by
  simp [numTQ, subQ3, castQT_sub, castQT_mul, castVecZ, Pi.sub_apply]

lemma disjoint_coplanar_false {A B C D : Fin 3 → QT} {x : Point}
    (h : coplanarB (subQ3 B A) (subQ3 D C) (subQ3 C A) = true)
    (hx1 : x ∈ segment ℝ (castVecZ A) (castVecZ B))
    (hx2 : x ∈ segment ℝ (castVecZ C) (castVecZ D)) : False := by
  obtain ⟨i, j, hD, hout⟩ := coplanarB_spec h
  have hDreal : (castVecZ B - castVecZ A) i * (-(castVecZ D - castVecZ C) j)
        - (castVecZ B - castVecZ A) j * (-(castVecZ D - castVecZ C) i) ≠ 0 := by
    have hh := castQT_ne_of_sgnQ_ne hD
    rwa [cast_det2Q_real] at hh
  rw [cast_numSQ_real, cast_numTQ_real, cast_det2Q_real] at hout
  exact param_out_disjoint hDreal hout hx1 hx2

def disjointB (A B C D : Fin 3 → QT) : Bool :=
  sgnQT_ne (dtQ (subQ3 C A) (crQ (subQ3 B A) (subQ3 D C)))
    || (allZero3 (crQ (subQ3 B A) (subQ3 D C)) && anyNe3 (crQ (subQ3 C A) (subQ3 B A)))
    || coplanarB (subQ3 B A) (subQ3 D C) (subQ3 C A)

lemma disjointB_spec {A B C D : Fin 3 → QT} (h : disjointB A B C D = true)
    (hne : castVecZ B - castVecZ A ≠ 0) {x : Point}
    (hx1 : x ∈ segment ℝ (castVecZ A) (castVecZ B))
    (hx2 : x ∈ segment ℝ (castVecZ C) (castVecZ D)) : False := by
  unfold disjointB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · -- skew: det ≠ 0
    unfold sgnQT_ne at h
    simp only [decide_eq_true_eq] at h
    have hdet : castQT (dtQ (subQ3 C A) (crQ (subQ3 B A) (subQ3 D C)))
        = dt (castVecZ C - castVecZ A)
            (cr (castVecZ B - castVecZ A) (castVecZ D - castVecZ C)) := by
      rw [castVecZ_dt, castVecZ_cr, castVecZ_sub, castVecZ_sub, castVecZ_sub]
    have hne0 := castQT_ne_of_sgnQ_ne h
    rw [hdet] at hne0
    exact hne0 (det_ne_of_mem hx1 hx2)
  · -- parallel
    simp only [Bool.and_eq_true] at h
    obtain ⟨hall, hany⟩ := h
    have hcr : cr (castVecZ B - castVecZ A) (castVecZ D - castVecZ C) = 0 := by
      have hh := cr_eq_zero_of_allZero3 (x := subQ3 B A) (y := subQ3 D C) hall
      simpa only [castVecZ_sub] using hh
    have hrcr : cr (castVecZ C - castVecZ A) (castVecZ B - castVecZ A) ≠ 0 := by
      have hh := cr_ne_of_anyNe3 (x := subQ3 C A) (y := subQ3 B A) hany
      simpa only [castVecZ_sub] using hh
    exact not_mem_parallel hne hcr hrcr hx1 hx2
  · exact disjoint_coplanar_false h hx1 hx2

def sameSignB (x y : QT) : Bool :=
  (decide (sgnQ x = 1) && decide (sgnQ y = 1))
    || (decide (sgnQ x = -1) && decide (sgnQ y = -1))

def oppSignB (x y : QT) : Bool :=
  (decide (sgnQ x = 1) && decide (sgnQ y = -1))
    || (decide (sgnQ x = -1) && decide (sgnQ y = 1))

def sharedB (W O1 O2 : Fin 3 → QT) : Bool :=
  anyNe3 (crQ (subQ3 O1 W) (subQ3 O2 W))
    || ((List.finRange 3).any fun i =>
          sameSignB (qsubQ (W i) (O1 i)) (qsubQ (O2 i) (W i)))

lemma sharedB_spec {W O1 O2 : Fin 3 → QT} (h : sharedB W O1 O2 = true) {x : Point}
    (hx1 : x ∈ segment ℝ (castVecZ W) (castVecZ O1))
    (hx2 : x ∈ segment ℝ (castVecZ W) (castVecZ O2)) : x = castVecZ W := by
  unfold sharedB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have hcr : cr (castVecZ O1 - castVecZ W) (castVecZ O2 - castVecZ W) ≠ 0 := by
      have hh := cr_ne_of_anyNe3 (x := subQ3 O1 W) (y := subQ3 O2 W) h
      simpa only [castVecZ_sub] using hh
    exact incident_cross hcr hx1 hx2
  · obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    unfold sameSignB at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    have e1 : castQT (qsubQ (W i) (O1 i)) = castVecZ W i - castVecZ O1 i := by
      simp [castQT_sub, castVecZ]
    have e2 : castQT (qsubQ (O2 i) (W i)) = castVecZ O2 i - castVecZ W i := by
      simp [castQT_sub, castVecZ]
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have g1 : castVecZ O1 i < castVecZ W i := by
        have hh := castQT_pos_of_sgnQ_eq_one h1
        rw [e1] at hh; linarith
      have g2 : castVecZ W i < castVecZ O2 i := by
        have hh := castQT_pos_of_sgnQ_eq_one h2
        rw [e2] at hh; linarith
      have hx1' : x ∈ segment ℝ (castVecZ O1) (castVecZ W) := by
        rw [seg_comm']; exact hx1
      exact collinear_touch i g1 g2 hx1' hx2
    · have g1 : castVecZ W i < castVecZ O1 i := by
        have hh := castQT_neg_of_sgnQ_eq_neg_one h1
        rw [e1] at hh; linarith
      have g2 : castVecZ O2 i < castVecZ W i := by
        have hh := castQT_neg_of_sgnQ_eq_neg_one h2
        rw [e2] at hh; linarith
      have hx2' : x ∈ segment ℝ (castVecZ O2) (castVecZ W) := by
        rw [seg_comm']; exact hx2
      exact collinear_touch i g2 g1 hx2' hx1

def vosB (A B W : Fin 3 → QT) : Bool :=
  anyNe3 (crQ (subQ3 B A) (subQ3 W A))
    || ((List.finRange 3).any fun i =>
          oppSignB (qsubQ (W i) (A i)) (qsubQ (B i) (W i)))

lemma vosB_spec {A B W : Fin 3 → QT} (h : vosB A B W = true) :
    castVecZ W ∉ segment ℝ (castVecZ A) (castVecZ B) := by
  intro hx
  have hcr := cr_ne_of_mem hx
  unfold vosB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have hh := cr_ne_of_anyNe3 (x := subQ3 B A) (y := subQ3 W A) h
    simp only [castVecZ_sub] at hh
    exact hh hcr
  · obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    unfold oppSignB at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hr := coord_range hx i
    have e1 : castQT (qsubQ (W i) (A i)) = castVecZ W i - castVecZ A i := by
      simp [castQT_sub, castVecZ]
    have e2 : castQT (qsubQ (B i) (W i)) = castVecZ B i - castVecZ W i := by
      simp [castQT_sub, castVecZ]
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have g1 : castVecZ A i < castVecZ W i := by
        have hh := castQT_pos_of_sgnQ_eq_one h1
        rw [e1] at hh; linarith
      have g2 : castVecZ B i < castVecZ W i := by
        have hh := castQT_neg_of_sgnQ_eq_neg_one h2
        rw [e2] at hh; linarith
      rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    · have g1 : castVecZ W i < castVecZ A i := by
        have hh := castQT_neg_of_sgnQ_eq_neg_one h1
        rw [e1] at hh; linarith
      have g2 : castVecZ W i < castVecZ B i := by
        have hh := castQT_pos_of_sgnQ_eq_one h2
        rw [e2] at hh; linarith
      rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

def pairB (e f : Fin 171) : Bool :=
  if (edgePts e).1 = (edgePts f).1 then
    sharedB (ptQB (edgePts e).1) (ptQB (edgePts e).2) (ptQB (edgePts f).2)
  else if (edgePts e).1 = (edgePts f).2 then
    sharedB (ptQB (edgePts e).1) (ptQB (edgePts e).2) (ptQB (edgePts f).1)
  else if (edgePts e).2 = (edgePts f).1 then
    sharedB (ptQB (edgePts e).2) (ptQB (edgePts e).1) (ptQB (edgePts f).2)
  else if (edgePts e).2 = (edgePts f).2 then
    sharedB (ptQB (edgePts e).2) (ptQB (edgePts e).1) (ptQB (edgePts f).1)
  else
    disjointB (ptQB (edgePts e).1) (ptQB (edgePts e).2)
      (ptQB (edgePts f).1) (ptQB (edgePts f).2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6400000 in
lemma pairB_all : ∀ e f : Fin 171, e < f → pairB e f = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6400000 in
lemma vosB_all : ∀ e : Fin 171, ∀ w : Fin 57,
    w.val ≠ (edgePts e).1 → w.val ≠ (edgePts e).2 →
    vosB (ptQB (edgePts e).1) (ptQB (edgePts e).2) (ptQB w.val) = true := by decide +kernel

-- Intersection is symmetric, so certify each unordered pair only once.
lemma clean_ordered (u v s t : Vertex) (huv : edge u v) (hst : edge s t)
    (hef : edgeIdx u v huv < edgeIdx s t hst) (x : Point)
    (hx1 : x ∈ segment ℝ (ptv u) (ptv v)) (hx2 : x ∈ segment ℝ (ptv s) (ptv t)) :
    ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ x = ptv w := by
    have hpair := pairB_all (edgeIdx u v huv) (edgeIdx s t hst) hef
    by_cases h1 : u = s
    · subst h1
      unfold pairB at hpair
      rw [edgePts_edgeIdx, edgePts_edgeIdx] at hpair
      dsimp only [] at hpair
      rw [if_pos rfl] at hpair
      refine ⟨u, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [ptv_castVecZ]
      apply sharedB_spec hpair
      · simpa only [ptv_castVecZ] using hx1
      · simpa only [ptv_castVecZ] using hx2
    · by_cases h2 : u = t
      · subst h2
        have hv1 : (idxF u).val ≠ (idxF s).val :=
          fun hv => h1 (idxF_injective (Fin.ext hv))
        unfold pairB at hpair
        rw [edgePts_edgeIdx, edgePts_edgeIdx] at hpair
        dsimp only [] at hpair
        rw [if_neg hv1, if_pos rfl] at hpair
        refine ⟨u, Or.inl rfl, Or.inr rfl, ?_⟩
        simp only [ptv_castVecZ]
        have hx2' : x ∈ segment ℝ (ptv u) (ptv s) := by
          rw [seg_comm']; exact hx2
        apply sharedB_spec hpair
        · simpa only [ptv_castVecZ] using hx1
        · simpa only [ptv_castVecZ] using hx2'
      · by_cases h3 : v = s
        · subst h3
          have hv1 : (idxF u).val ≠ (idxF v).val :=
            fun hv => h1 (idxF_injective (Fin.ext hv))
          have hv2 : (idxF u).val ≠ (idxF t).val :=
            fun hv => h2 (idxF_injective (Fin.ext hv))
          unfold pairB at hpair
          rw [edgePts_edgeIdx, edgePts_edgeIdx] at hpair
          dsimp only [] at hpair
          rw [if_neg hv1, if_neg hv2, if_pos rfl] at hpair
          refine ⟨v, Or.inr rfl, Or.inl rfl, ?_⟩
          simp only [ptv_castVecZ]
          have hx1' : x ∈ segment ℝ (ptv v) (ptv u) := by
            rw [seg_comm']; exact hx1
          apply sharedB_spec hpair
          · simpa only [ptv_castVecZ] using hx1'
          · simpa only [ptv_castVecZ] using hx2
        · by_cases h4 : v = t
          · subst h4
            have hv1 : (idxF u).val ≠ (idxF s).val :=
              fun hv => h1 (idxF_injective (Fin.ext hv))
            have hv2 : (idxF u).val ≠ (idxF v).val :=
              fun hv => h2 (idxF_injective (Fin.ext hv))
            have hv3 : (idxF v).val ≠ (idxF s).val :=
              fun hv => h3 (idxF_injective (Fin.ext hv))
            unfold pairB at hpair
            rw [edgePts_edgeIdx, edgePts_edgeIdx] at hpair
            dsimp only [] at hpair
            rw [if_neg hv1, if_neg hv2, if_neg hv3, if_pos rfl] at hpair
            refine ⟨v, Or.inr rfl, Or.inr rfl, ?_⟩
            simp only [ptv_castVecZ]
            have hx1' : x ∈ segment ℝ (ptv v) (ptv u) := by
              rw [seg_comm']; exact hx1
            have hx2' : x ∈ segment ℝ (ptv v) (ptv s) := by
              rw [seg_comm']; exact hx2
            apply sharedB_spec hpair
            · simpa only [ptv_castVecZ] using hx1'
            · simpa only [ptv_castVecZ] using hx2'
          · have hv1 : (idxF u).val ≠ (idxF s).val :=
              fun hv => h1 (idxF_injective (Fin.ext hv))
            have hv2 : (idxF u).val ≠ (idxF t).val :=
              fun hv => h2 (idxF_injective (Fin.ext hv))
            have hv3 : (idxF v).val ≠ (idxF s).val :=
              fun hv => h3 (idxF_injective (Fin.ext hv))
            have hv4 : (idxF v).val ≠ (idxF t).val :=
              fun hv => h4 (idxF_injective (Fin.ext hv))
            unfold pairB at hpair
            rw [edgePts_edgeIdx, edgePts_edgeIdx] at hpair
            dsimp only [] at hpair
            rw [if_neg hv1, if_neg hv2, if_neg hv3, if_neg hv4] at hpair
            have hne' : castVecZ (ptQB (idxF v).val) - castVecZ (ptQB (idxF u).val) ≠ 0 := by
              rw [← ptv_castVecZ, ← ptv_castVecZ]
              exact sub_ne_zero.mpr (fun hh =>
                (edge_ne huv) (ptv_injective hh).symm)
            exact (disjointB_spec hpair hne'
              (by simpa only [ptv_castVecZ] using hx1)
              (by simpa only [ptv_castVecZ] using hx2)).elim

lemma clean_ptv : clean ptv := by
  constructor
  · intro u v huv w hw
    by_contra hcon
    push_neg at hcon
    obtain ⟨hwu, hwv⟩ := hcon
    have hvos := vosB_all (edgeIdx u v huv) (idxF w)
      (fun hv => hwu (idxF_injective (Fin.ext (by simpa [edgePts_edgeIdx] using hv))))
      (fun hv => hwv (idxF_injective (Fin.ext (by simpa [edgePts_edgeIdx] using hv))))
    rw [edgePts_edgeIdx] at hvos
    have hnot := vosB_spec hvos
    simp only [ptv_castVecZ] at hw
    exact hnot hw
  · intro u v s t huv hst hne x hx1 hx2
    have hef : edgeIdx u v huv ≠ edgeIdx s t hst := by
      intro hh
      apply hne
      have hg : ((idxF u).val, (idxF v).val) = ((idxF s).val, (idxF t).val) := by
        have h1 := congrArg edgePts hh
        rwa [edgePts_edgeIdx, edgePts_edgeIdx] at h1
      have hus : u = s := idxF_injective (Fin.ext (congrArg Prod.fst hg))
      have hvt : v = t := idxF_injective (Fin.ext (congrArg Prod.snd hg))
      rw [hus, hvt]
    rcases lt_or_gt_of_ne hef with hlt | hgt
    · exact clean_ordered u v s t huv hst hlt x hx1 hx2
    · obtain ⟨w, hst', huv', hx⟩ := clean_ordered s t u v hst huv hgt x hx2 hx1
      exact ⟨w, huv', hst', hx⟩

theorem solution_proof : ∃ p : Vertex → Point, Function.Injective p ∧
    (∀ v, inLattice (p v)) ∧ (∀ u v, edge u v → allowed (p v - p u)) ∧ clean p :=
  ⟨ptv, ptv_injective, ptv_inLattice, fun u v huv => ptv_allowed huv, clean_ptv⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mse_69180.main := OMA.solution_proof

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2_H1_R1
open Real MvPolynomial Finset
open scoped BigOperators NNReal
namespace OMA.CRTW


theorem wt_zero {σ : Type*} (W : σ → ℕ) (c : ℕ) :
    ∀ m ∈ (0 : MvPolynomial σ ℝ).support, Finsupp.weight W m ≤ c := by
  intro m hm
  simp at hm

theorem wt_mono {σ : Type*} (W : σ → ℕ) {p : MvPolynomial σ ℝ} {a b : ℕ} (hab : a ≤ b)
    (hp : ∀ m ∈ p.support, Finsupp.weight W m ≤ a) :
    ∀ m ∈ p.support, Finsupp.weight W m ≤ b := fun m hm => (hp m hm).trans hab

theorem wt_add {σ : Type*} (W : σ → ℕ) {p q : MvPolynomial σ ℝ} {c : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight W m ≤ c)
    (hq : ∀ m ∈ q.support, Finsupp.weight W m ≤ c) :
    ∀ m ∈ (p + q).support, Finsupp.weight W m ≤ c := by
  classical
  intro m hm
  rcases mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem wt_mul {σ : Type*} (W : σ → ℕ) {p q : MvPolynomial σ ℝ} {a b : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight W m ≤ a)
    (hq : ∀ m ∈ q.support, Finsupp.weight W m ≤ b) :
    ∀ m ∈ (p * q).support, Finsupp.weight W m ≤ a + b := by
  classical
  intro m hm
  obtain ⟨m1, h1, m2, h2, rfl⟩ := mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [map_add]
  exact add_le_add (hp _ h1) (hq _ h2)

theorem wt_C {σ : Type*} (W : σ → ℕ) (a : ℝ) (c : ℕ) :
    ∀ m ∈ (C a : MvPolynomial σ ℝ).support, Finsupp.weight W m ≤ c := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_C] at hm
  by_cases h : 0 = m
  · subst h; simp
  · rw [if_neg h] at hm; exact absurd rfl hm

theorem wt_X {σ : Type*} (W : σ → ℕ) (v : σ) :
    ∀ m ∈ (X v : MvPolynomial σ ℝ).support, Finsupp.weight W m ≤ W v := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_X] at hm
  by_cases h : Finsupp.single v 1 = m
  · subst h; simp [Finsupp.weight_apply]
  · rw [if_neg h] at hm; exact absurd rfl hm

theorem wt_pow {σ : Type*} (W : σ → ℕ) {p : MvPolynomial σ ℝ} {a : ℕ}
    (hp : ∀ m ∈ p.support, Finsupp.weight W m ≤ a) (k : ℕ) :
    ∀ m ∈ (p ^ k).support, Finsupp.weight W m ≤ k * a := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact wt_C W 1 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact wt_mul W ih hp

theorem wt_prod {σ ι : Type*} (W : σ → ℕ) (s : Finset ι) (p : ι → MvPolynomial σ ℝ) (a : ι → ℕ)
    (hp : ∀ i ∈ s, ∀ m ∈ (p i).support, Finsupp.weight W m ≤ a i) :
    ∀ m ∈ (∏ i ∈ s, p i).support, Finsupp.weight W m ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact wt_C W 1 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact wt_mul W (hp i (mem_insert_self i s))
      (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem wt_sum {σ ι : Type*} (W : σ → ℕ) (s : Finset ι) (p : ι → MvPolynomial σ ℝ) (c : ℕ)
    (hp : ∀ i ∈ s, ∀ m ∈ (p i).support, Finsupp.weight W m ≤ c) :
    ∀ m ∈ (∑ i ∈ s, p i).support, Finsupp.weight W m ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact wt_zero W c
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact wt_add W (hp i (mem_insert_self i s))
      (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem wt_bind {σ τ : Type*} [Fintype σ] (W : σ → ℕ) (W' : τ → ℕ)
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ v, ∀ m ∈ (f v).support, Finsupp.weight W' m ≤ W v)
    (p : MvPolynomial σ ℝ) (c : ℕ) (hp : ∀ m ∈ p.support, Finsupp.weight W m ≤ c) :
    ∀ m ∈ (bind₁ f p).support, Finsupp.weight W' m ≤ c := by
  classical
  have h1 : bind₁ f p = ∑ d ∈ p.support, C (coeff d p) * ∏ i, f i ^ d i := by
    change aeval f p = _
    rw [aeval_def, eval₂_eq']
    rfl
  rw [h1]
  apply wt_sum
  intro d hd
  have h2 : Finsupp.weight W d = ∑ i, d i * W i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h3 := wt_mul W' (wt_C W' (coeff d p) 0)
    (wt_prod W' univ (fun i => f i ^ d i) (fun i => d i * W i)
      (fun i _ => wt_pow W' (hf i) (d i)))
  rw [zero_add, ← h2] at h3
  exact wt_mono W' (hp d hd) h3



theorem cl_mem (t : ℝ) : 0 ≤ max 0 (min 1 t) ∧ max 0 (min 1 t) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cl_lip (s t : ℝ) : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |s - t| := by
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  rw [abs_le]
  simp only [max_def, min_def]
  constructor <;> split_ifs <;> linarith

theorem cl_mono {s t : ℝ} (h : s ≤ t) : max 0 (min 1 s) ≤ max 0 (min 1 t) :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem cl_one {t : ℝ} (h : 1 ≤ t) : max 0 (min 1 t) = 1 := by
  rw [min_eq_left h]; exact max_eq_right zero_le_one

theorem cl_zero {t : ℝ} (h : t ≤ 0) : max 0 (min 1 t) = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

/-- the tent with index `κ` -/
theorem tau_mem (κ : ℕ) (t : ℝ) :
    0 ≤ max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)) ∧
    max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
  have h1 := cl_mem (4 * t - (κ : ℝ) + 1)
  have h2 := cl_mem (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)
  have h3 : max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)) ≤ max 0 (min 1 (4 * t - (κ : ℝ) + 1)) := by
    apply cl_mono; push_cast; linarith
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem tau_supp (κ : ℕ) (t : ℝ)
    (h : max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)) ≠ 0) :
    |(κ : ℝ) / 4 - t| ≤ 1 / 4 := by
  rw [abs_le]
  constructor
  · by_contra h1
    rw [not_le] at h1
    apply h
    rw [cl_one (by linarith), cl_one (by push_cast; linarith)]
    simp
  · by_contra h1
    rw [not_le] at h1
    apply h
    rw [cl_zero (by linarith), cl_zero (by push_cast; linarith)]
    simp

theorem tau_lip (κ : ℕ) (s t : ℝ) :
    |(max 0 (min 1 (4 * s - (κ : ℝ) + 1)) - max 0 (min 1 (4 * s - ((κ + 1 : ℕ) : ℝ) + 1))) -
      (max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)))| ≤
      8 * |s - t| := by
  have h1 := cl_lip (4 * s - (κ : ℝ) + 1) (4 * t - (κ : ℝ) + 1)
  have h2 := cl_lip (4 * s - ((κ + 1 : ℕ) : ℝ) + 1) (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)
  have e1 : 4 * s - (κ : ℝ) + 1 - (4 * t - (κ : ℝ) + 1) = 4 * (s - t) := by ring
  have e2 : 4 * s - ((κ + 1 : ℕ) : ℝ) + 1 - (4 * t - ((κ + 1 : ℕ) : ℝ) + 1) = 4 * (s - t) := by ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  rw [e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem tau_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ κ ∈ range 5, (max 0 (min 1 (4 * t - (κ : ℝ) + 1)) -
      max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1))) = 1 := by
  rw [sum_range_sub' (fun κ : ℕ => max 0 (min 1 (4 * t - (κ : ℝ) + 1)))]
  rw [cl_one (by push_cast; linarith), cl_zero (by push_cast; linarith)]
  simp

/-- the cutoff -/
theorem chi_mem (η t : ℝ) : 0 ≤ min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) ∧
    min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) ≤ 1 :=
  ⟨le_min (cl_mem _).1 (cl_mem _).1, (min_le_left _ _).trans (cl_mem _).2⟩

theorem chi_supp {η t : ℝ} (hη : 0 < η)
    (h : min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) ≠ 0) : 0 < t ∧ t < 1 := by
  constructor
  · by_contra h0
    rw [not_lt] at h0
    apply h
    rw [cl_zero (div_nonpos_of_nonpos_of_nonneg h0 hη.le)]
    exact min_eq_left (cl_mem _).1
  · by_contra h0
    rw [not_lt] at h0
    apply h
    rw [cl_zero (t := (1 - t) / η) (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
    exact min_eq_right (cl_mem _).1

theorem chi_one {η t : ℝ} (hη : 0 < η) (h0 : η ≤ t) (h1 : t ≤ 1 - η) :
    min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) = 1 := by
  rw [cl_one ((one_le_div hη).mpr h0), cl_one ((one_le_div hη).mpr (by linarith))]
  exact min_self 1

theorem chi_lip {η : ℝ} (hη : 0 < η) (s t : ℝ) :
    |min (max 0 (min 1 (s / η))) (max 0 (min 1 ((1 - s) / η))) -
      min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η)))| ≤ |s - t| / η := by
  have h1 := cl_lip (s / η) (t / η)
  have h2 := cl_lip ((1 - s) / η) ((1 - t) / η)
  have e1 : s / η - t / η = (s - t) / η := by ring
  have e2 : (1 - s) / η - (1 - t) / η = -((s - t) / η) := by ring
  rw [e1, abs_div, abs_of_pos hη] at h1
  rw [e2, abs_neg, abs_div, abs_of_pos hη] at h2
  generalize max 0 (min 1 (s / η)) = A at h1 ⊢
  generalize max 0 (min 1 (t / η)) = B at h1 ⊢
  generalize max 0 (min 1 ((1 - s) / η)) = A' at h2 ⊢
  generalize max 0 (min 1 ((1 - t) / η)) = B' at h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  simp only [min_def]
  constructor <;> split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]


/-- clamp to the unit interval -/
noncomputable def psi (η : ℝ) (κ : ℕ) (t : ℝ) : ℝ :=
  min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) *
    (max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1)))

theorem psi_mem (η : ℝ) (κ : ℕ) (t : ℝ) : 0 ≤ psi η κ t ∧ psi η κ t ≤ 1 := by
  have h1 := chi_mem η t
  have h2 := tau_mem κ t
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

theorem psi_supp {η : ℝ} (hη : 0 < η) (κ : ℕ) (t : ℝ) (h : psi η κ t ≠ 0) :
    (0 < t ∧ t < 1) ∧ |(κ : ℝ) / 4 - t| ≤ 1 / 4 := by
  unfold psi at h
  exact ⟨chi_supp hη (left_ne_zero_of_mul h), tau_supp κ t (right_ne_zero_of_mul h)⟩

theorem psi_lip {η : ℝ} (hη : 0 < η) (κ : ℕ) (s t : ℝ) :
    |psi η κ s - psi η κ t| ≤ (1 / η + 8) * |s - t| := by
  have h1 := chi_mem η s
  have h2 := tau_mem κ t
  have h3 := chi_lip hη s t
  have h4 := tau_lip κ s t
  have h5 := tau_mem κ s
  unfold psi
  generalize min (max 0 (min 1 (s / η))) (max 0 (min 1 ((1 - s) / η))) = A at h1 h3 ⊢
  generalize min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) = B at h3 ⊢
  generalize (max 0 (min 1 (4 * s - (κ : ℝ) + 1)) - max 0 (min 1 (4 * s - ((κ + 1 : ℕ) : ℝ) + 1))) = U at h4 h5 ⊢
  generalize (max 0 (min 1 (4 * t - (κ : ℝ) + 1)) - max 0 (min 1 (4 * t - ((κ + 1 : ℕ) : ℝ) + 1))) = V at h2 h4 ⊢
  have e : A * U - B * V = A * (U - V) + (A - B) * V := by ring
  have h6 : |A * (U - V)| ≤ 8 * |s - t| := by
    rw [abs_mul, abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans h4
  have h7 : |(A - B) * V| ≤ |s - t| / η := by
    rw [abs_mul, abs_of_nonneg h2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h2.2).trans h3
  rw [e]
  calc |A * (U - V) + (A - B) * V| ≤ |A * (U - V)| + |(A - B) * V| := abs_add_le _ _
    _ ≤ 8 * |s - t| + |s - t| / η := add_le_add h6 h7
    _ = (1 / η + 8) * |s - t| := by ring

theorem psi_sum (η : ℝ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ κ ∈ range 5, psi η κ t =
      min (max 0 (min 1 (t / η))) (max 0 (min 1 ((1 - t) / η))) := by
  unfold psi
  rw [← mul_sum, tau_sum t h0 h1, mul_one]


theorem tri_unique (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (z z' : Fin d → ℤ)
    (hz : φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))) ≠ 0)
    (hz' : φ (fun i => (z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))) ≠ 0) : z = z' := by
  have key : ∀ m : ℕ, ∀ i : Fin d, i.val < m → z i = z' i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have pre : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
          (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
        funext j
        apply ih
        have := j.isLt
        simp only [Fin.val_castLE]
        omega
      have h1 : |(z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz i
      have h2 : |(z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz' i
      rw [pre] at h1
      rw [abs_le] at h1 h2
      have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

theorem tri_le_one (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (h1 : ∀ x, φ x ≤ 1)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le)))) ≤ 1 := by
  by_cases h : ∃ z0 : Fin d → ℤ, φ (fun i => (z0 i : ℝ) - Pf i (fun j => z0 (j.castLE i.isLt.le))) ≠ 0
  · obtain ⟨z0, hz0⟩ := h
    rw [tsum_eq_single z0]
    · exact h1 _
    · intro z hz
      by_contra hne
      exact hz (tri_unique d Pf φ hs z z0 hne hz0)
  · have h' : ∀ z0 : Fin d → ℤ,
        φ (fun i => (z0 i : ℝ) - Pf i (fun j => z0 (j.castLE i.isLt.le))) = 0 := by
      intro z0
      by_contra hne
      exact h ⟨z0, hne⟩
    simp [h']

theorem tsum_head (d : ℕ) (f : (Fin (d + 1) → ℤ) → ℝ) (m : ℤ) (h : ∀ b, b 0 ≠ m → f b = 0) :
    (∑' b, f b) = ∑' z : Fin d → ℤ, f (Fin.cons m z) := by
  symm
  apply Function.Injective.tsum_eq (g := fun z : Fin d → ℤ => (Fin.cons m z : Fin (d + 1) → ℤ))
  · intro z z' hzz
    have := congrArg Fin.tail hzz
    simpa using this
  · intro b hb
    have hb0 : b 0 = m := by
      by_contra hne
      exact hb (h b hne)
    refine ⟨Fin.tail b, ?_⟩
    rw [← hb0]
    exact Fin.cons_self_tail b



theorem crt_lin (n : ℕ) (N : Fin n → ℕ) (hprime : ∀ i, (N i).Prime) (hinj : N.Injective) :
    ∃ a : Fin n → ℕ, ∀ u : ℕ, ∃ m : ℤ,
      (∑ i, (a i : ℝ) * ((u % N i : ℕ) : ℝ) / (N i : ℝ)) = m + (u : ℝ) / ((∏ i, N i : ℕ) : ℝ) := by
  classical
  have hM : ∀ i, N i * ∏ j ∈ univ.erase i, N j = ∏ j, N j := fun i =>
    mul_prod_erase univ N (mem_univ i)
  have hcop : ∀ i, Nat.Coprime (∏ j ∈ univ.erase i, N j) (N i) := by
    intro i
    apply Nat.Coprime.prod_left
    intro j hj
    exact (Nat.coprime_primes (hprime j) (hprime i)).mpr
      (fun h => (mem_erase.mp hj).1 (hinj h))
  choose a _ ha using fun i => Nat.exists_mul_mod_eq_one_of_coprime (hcop i) (hprime i).one_lt
  refine ⟨a, fun u => ?_⟩
  have hdiv : ∀ j, (N j : ℤ) ∣
      ((∑ i, a i * (u % N i) * ∏ l ∈ univ.erase i, N l : ℕ) : ℤ) - u := by
    intro j
    have : NeZero (N j) := ⟨(hprime j).ne_zero⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum, sub_eq_zero]
    simp only [Nat.cast_mul]
    rw [sum_eq_single j]
    · have h1 : ((a j : ZMod (N j)) * ((∏ l ∈ univ.erase j, N l : ℕ) : ZMod (N j))) = 1 := by
        have h2 := ZMod.natCast_mod ((∏ l ∈ univ.erase j, N l) * a j) (N j)
        rw [ha j, Nat.cast_one, Nat.cast_mul] at h2
        rw [mul_comm]
        exact h2.symm
      have h3 : ((u % N j : ℕ) : ZMod (N j)) = u := ZMod.natCast_mod u (N j)
      calc (a j : ZMod (N j)) * ((u % N j : ℕ) : ZMod (N j)) * ((∏ l ∈ univ.erase j, N l : ℕ) : ZMod (N j))
          = ((a j : ZMod (N j)) * ((∏ l ∈ univ.erase j, N l : ℕ) : ZMod (N j))) *
            ((u % N j : ℕ) : ZMod (N j)) := by ring
        _ = u := by rw [h1, one_mul, h3]
    · intro i _ hij
      have h0 : ((∏ l ∈ univ.erase i, N l : ℕ) : ZMod (N j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (dvd_prod_of_mem N (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩))
      rw [h0, mul_zero]
    · intro h
      exact absurd (mem_univ j) h
  have hQ : ((∏ i, N i : ℕ) : ℤ) ∣
      ((∑ i, a i * (u % N i) * ∏ l ∈ univ.erase i, N l : ℕ) : ℤ) - u := by
    rw [Nat.cast_prod]
    apply Fintype.prod_dvd_of_coprime _ hdiv
    intro i j hij
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hprime i) (hprime j)).mpr
      (fun h => hij (hinj h)))
  obtain ⟨m, hm⟩ := hQ
  refine ⟨m, ?_⟩
  have hQ0 : ((∏ i, N i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (prod_pos fun i _ => (hprime i).pos).ne'
  have h1 : (∑ i, (a i : ℝ) * ((u % N i : ℕ) : ℝ) / (N i : ℝ)) =
      ((∑ i, a i * (u % N i) * ∏ l ∈ univ.erase i, N l : ℕ) : ℝ) / ((∏ i, N i : ℕ) : ℝ) := by
    rw [Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro i _
    have hN0 : (N i : ℝ) ≠ 0 := by exact_mod_cast (hprime i).ne_zero
    rw [div_eq_div_iff hN0 hQ0, ← hM i]
    push_cast
    ring
  have h2 : ((∑ i, a i * (u % N i) * ∏ l ∈ univ.erase i, N l : ℕ) : ℝ) =
      u + ((∏ i, N i : ℕ) : ℝ) * m := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at this
    linarith
  rw [h1, h2]
  field_simp
  ring

theorem rho_bij (n : ℕ) (N : Fin n → ℕ) (hprime : ∀ i, (N i).Prime) (hinj : N.Injective)
    [NeZero (∏ i, N i)] :
    Function.Bijective (fun (u : ZMod (∏ i, N i)) (i : Fin n) =>
      (⟨u.val % N i, Nat.mod_lt _ (hprime i).pos⟩ : Fin (N i))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u u' h
    obtain ⟨a, ha⟩ := crt_lin n N hprime hinj
    obtain ⟨m, hm⟩ := ha u.val
    obtain ⟨m', hm'⟩ := ha u'.val
    have hmod : ∀ i, u.val % N i = u'.val % N i := fun i => Fin.ext_iff.mp (congrFun h i)
    have hQ0 : (0 : ℝ) < ((∏ i, N i : ℕ) : ℝ) := by
      exact_mod_cast prod_pos fun i _ => (hprime i).pos
    have e1 : (m : ℝ) + (u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ) =
        m' + (u'.val : ℝ) / ((∏ i, N i : ℕ) : ℝ) := by
      rw [← hm, ← hm']
      apply sum_congr rfl
      intro i _
      rw [hmod i]
    have e2 : ((u.val : ℝ) - u'.val) = ((∏ i, N i : ℕ) : ℝ) * (m' - m) := by
      field_simp at e1
      linarith
    have e3 : ((u.val : ℤ) - u'.val) = ((∏ i, N i : ℕ) : ℤ) * (m' - m) := by
      exact_mod_cast e2
    have h1 := ZMod.val_lt u
    have h2 := ZMod.val_lt u'
    have e4 : ((u.val : ℤ) - u'.val) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ e3.symm)
      rw [abs_lt]
      constructor <;> omega
    apply ZMod.val_injective
    omega
  · simp [ZMod.card, Fintype.card_pi]


set_option maxHeartbeats 1600000 in
theorem window_patch (s n : ℕ) (N : Fin n → ℕ) [NeZero (∏ i, N i)] (hs : 1 ≤ s)
    (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (hmono : Monotone w) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ s)
    (hP : ∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
      (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i})
    (hφ : ∀ z, φ z ∈ Set.Icc (0:ℝ) 1) (hsupp : ∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4)
    (hlip : LipschitzWith L φ)
    (a : Fin n → ℕ) (ha : ∀ u : ℕ, ∃ m : ℤ,
      (∑ i, (a i : ℝ) * ((u % N i : ℕ) : ℝ) / (N i : ℝ)) = m + (u : ℝ) / ((∏ i, N i : ℕ) : ℝ))
    (η : ℝ) (hη : 0 < η) (κ : ℕ) (Lψ : ℝ≥0) (hLψ : 1 / η + 8 ≤ (Lψ : ℝ)) :
    ∃ (w' : Fin (d+1) → ℕ) (P' : (i : Fin (d+1)) → MvPolynomial (Fin n ⊕ Fin i) ℝ)
      (φ' : (Fin (d+1) → ℝ) → ℝ), (∀ i, 1 ≤ w' i ∧ w' i ≤ s) ∧ Monotone w' ∧
      (∀ i, P' i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w' (j.castLE i.2.le)) ≤ w' i}) ∧
      (∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) ∧ (∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧
      LipschitzWith (L + Lψ) φ' ∧
      ∀ u : ZMod (∏ i, N i),
        (∑' b : Fin (d+1) → ℤ, φ' fun i => b i - aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j => (b (j.castLE i.2.le) : ℝ)) (P' i)) =
        psi η κ ((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) * ∑' z : Fin d → ℤ,
          φ (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ))
            (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i)) := by
  classical
  let lin : (k : ℕ) → MvPolynomial (Fin n ⊕ Fin k) ℝ :=
    fun k => ∑ j, C ((a j : ℝ) / N j) * X (Sum.inl j)
  let w' : Fin (d+1) → ℕ := Fin.cons 1 w
  let σ : (i : Fin d) → Unit ⊕ Fin i.val → MvPolynomial (Fin n ⊕ Fin (i.val + 1)) ℝ := fun i =>
    Sum.elim (fun _ : Unit => C ((∏ i, N i : ℕ) : ℝ) * (lin (i.val+1) + C (-1) * X (Sum.inr 0)))
      (fun j : Fin i.val => X (Sum.inr j.succ))
  let P' : (i : Fin (d+1)) → MvPolynomial (Fin n ⊕ Fin i) ℝ := fun i =>
    Fin.cases (motive := fun i : Fin (d+1) => MvPolynomial (Fin n ⊕ Fin i.val) ℝ)
      ((lin 0 + C (-((κ:ℝ)/4)) : MvPolynomial (Fin n ⊕ Fin 0) ℝ))
      (fun i => (bind₁ (σ i) (P i) : MvPolynomial (Fin n ⊕ Fin (i.val + 1)) ℝ)) i
  let φ' : (Fin (d+1) → ℝ) → ℝ := fun y => psi η κ ((κ:ℝ)/4 - y 0) * φ (fun i => y i.succ)
  have e0 : P' 0 = lin 0 + C (-((κ:ℝ)/4)) := rfl
  have es : ∀ i : Fin d, P' i.succ = bind₁ (σ i) (P i) := fun i => rfl
  have ew0 : w' 0 = 1 := rfl
  have ews : ∀ i : Fin d, w' i.succ = w i := fun i => rfl
  have hw' : ∀ i, 1 ≤ w' i ∧ w' i ≤ s := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [ew0]; exact ⟨le_rfl, hs⟩
    · rw [ews]; exact hw i
  have hlinwt : ∀ (k : ℕ) (W : Fin n ⊕ Fin k → ℕ), (∀ j, W (Sum.inl j) = 1) →
      ∀ m ∈ (lin k).support, Finsupp.weight W m ≤ 1 := by
    intro k W hW
    apply wt_sum
    intro j _
    have := wt_mul W (wt_C W ((a j : ℝ) / N j) 0) (wt_X W (Sum.inl j))
    rw [hW j, zero_add] at this
    exact this
  refine ⟨w', P', φ', hw', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [ew0]; exact (hw' j).1
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact absurd hij (not_le.mpr (Fin.succ_pos i))
      · rw [ews, ews]; exact hmono (Fin.succ_le_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mem_restrictSupport_iff]
      intro m hm
      rw [mem_coe, e0] at hm
      have := wt_add _ (hlinwt 0 (Sum.elim 1 fun j : Fin 0 => w' (j.castLE (Nat.zero_le _)))
        (fun j => rfl)) (wt_C _ (-((κ:ℝ)/4)) 1) m hm
      exact this
    · have hPi := hP i
      rw [mem_restrictSupport_iff] at hPi
      rw [mem_restrictSupport_iff]
      intro m hm
      rw [mem_coe, es] at hm
      let W' : Fin n ⊕ Fin (i.val + 1) → ℕ := Sum.elim 1 fun j => w' (j.castLE i.succ.2.le)
      have hσ : ∀ v, ∀ m ∈ (σ i v).support, Finsupp.weight W' m ≤
            (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le)) : Unit ⊕ Fin i.val → ℕ) v := by
        rintro (_ | j)
        · have h1 := wt_mul W' (wt_C W' (-1 : ℝ) 0) (wt_X W' (Sum.inr (0 : Fin (i.val + 1))))
          have h0 : 0 + W' (Sum.inr (0 : Fin (i.val + 1))) = 1 := by
            change 0 + w' 0 = 1
            rw [ew0]
          rw [h0] at h1
          have h2 := wt_mul W' (wt_C W' (((∏ i, N i : ℕ) : ℝ)) 0)
            (wt_add W' (hlinwt (i.val + 1) W' (fun j => rfl)) h1)
          rw [zero_add] at h2
          exact h2
        · exact wt_X W' (Sum.inr j.succ)
      exact wt_bind _ W' (σ i) hσ (P i) (w i) (fun m hm => hPi (mem_coe.mpr hm)) m hm
  · intro y
    exact ⟨mul_nonneg (psi_mem _ _ _).1 (hφ _).1, mul_le_one₀ (psi_mem _ _ _).2 (hφ _).1 (hφ _).2⟩
  · intro y hy i
    have hpsi : psi η κ ((κ:ℝ)/4 - y 0) ≠ 0 := left_ne_zero_of_mul hy
    have hphi : φ (fun i => y i.succ) ≠ 0 := right_ne_zero_of_mul hy
    refine Fin.cases ?_ (fun i => ?_) i
    · have := (psi_supp hη κ _ hpsi).2
      rwa [sub_sub_cancel] at this
    · exact hsupp _ hphi i
  · apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [Real.dist_eq, NNReal.coe_add]
    have h1 := psi_lip hη κ ((κ:ℝ)/4 - y 0) ((κ:ℝ)/4 - y' 0)
    have h2 := hlip.dist_le_mul (fun i => y i.succ) (fun i => y' i.succ)
    rw [Real.dist_eq] at h2
    have h3 : dist (fun i : Fin d => y i.succ) (fun i => y' i.succ) ≤ dist y y' :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist y y' i.succ
    have h4 : |y 0 - y' 0| ≤ dist y y' := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist y y' 0
    have e : (κ:ℝ)/4 - y 0 - ((κ:ℝ)/4 - y' 0) = -(y 0 - y' 0) := by ring
    rw [e, abs_neg] at h1
    have p1 := psi_mem η κ ((κ:ℝ)/4 - y' 0)
    have p2 := hφ (fun i => y i.succ)
    have hd0 : 0 ≤ dist y y' := dist_nonneg
    have hL0 : (0:ℝ) ≤ L := L.coe_nonneg
    have h5 : |psi η κ ((κ:ℝ)/4 - y 0) - psi η κ ((κ:ℝ)/4 - y' 0)| ≤ Lψ * dist y y' :=
      h1.trans (mul_le_mul hLψ h4 (abs_nonneg _) Lψ.coe_nonneg)
    have h6 : |φ (fun i => y i.succ) - φ (fun i => y' i.succ)| ≤ L * dist y y' :=
      h2.trans (mul_le_mul_of_nonneg_left h3 hL0)
    change |psi η κ ((κ:ℝ)/4 - y 0) * φ (fun i => y i.succ) -
      psi η κ ((κ:ℝ)/4 - y' 0) * φ (fun i => y' i.succ)| ≤ _
    have e2 : psi η κ ((κ:ℝ)/4 - y 0) * φ (fun i => y i.succ) -
        psi η κ ((κ:ℝ)/4 - y' 0) * φ (fun i => y' i.succ) =
        (psi η κ ((κ:ℝ)/4 - y 0) - psi η κ ((κ:ℝ)/4 - y' 0)) * φ (fun i => y i.succ) +
        psi η κ ((κ:ℝ)/4 - y' 0) * (φ (fun i => y i.succ) - φ (fun i => y' i.succ)) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p2.1, abs_of_nonneg p1.1]
    have h7 := mul_le_mul h5 p2.2 p2.1 (mul_nonneg Lψ.coe_nonneg hd0)
    have h8 := mul_le_mul p1.2 h6 (abs_nonneg _) zero_le_one
    linarith
  · intro u
    obtain ⟨m, hm⟩ := ha u.val
    have hQ0 : (0:ℝ) < ((∏ i, N i : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hu0 : 0 ≤ (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) := by positivity
    have hu1 : (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) < 1 :=
      (div_lt_one hQ0).mpr (by exact_mod_cast ZMod.val_lt u)
    have hlin : ∀ (k : ℕ) (g : Fin k → ℝ),
        aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ))) g) (lin k) =
          m + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) := by
      intro k g
      rw [← hm]
      simp only [lin, map_sum, map_mul, aeval_C, aeval_X, Sum.elim_inl]
      apply sum_congr rfl
      intro j _
      simp [div_mul_eq_mul_div]
    have hhead : ∀ b : Fin (d+1) → ℤ,
        (φ' fun i => b i - aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j => (b (j.castLE i.2.le) : ℝ)) (P' i)) =
        psi η κ (m + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) - b 0) *
          φ (fun i => (b i.succ : ℝ) - aeval (Sum.elim
            (fun _ => ((∏ i, N i : ℕ) : ℝ) * (m + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) - b 0))
            (fun j : Fin i.val => (b (j.castLE i.isLt.le).succ : ℝ))) (P i)) := by
      intro b
      change psi η κ ((κ:ℝ)/4 - ((b 0 : ℝ) - aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j : Fin 0 => (b (j.castLE (Nat.zero_le _)) : ℝ)) (P' 0))) *
        φ (fun i : Fin d => (b i.succ : ℝ) - aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j : Fin (i.val + 1) => (b (j.castLE i.succ.2.le) : ℝ)) (P' i.succ)) = _
      have hP0 : aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j : Fin 0 => (b (j.castLE (Nat.zero_le _)) : ℝ)) (P' 0) =
          m + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) - (κ:ℝ)/4 := by
        have h := hlin 0 (fun j : Fin 0 => (b (j.castLE (Nat.zero_le _)) : ℝ))
        change aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j : Fin 0 => (b (j.castLE (Nat.zero_le _)) : ℝ))
            (lin 0 + C (-((κ:ℝ)/4)) : MvPolynomial (Fin n ⊕ Fin 0) ℝ) = _
        rw [map_add, h, aeval_C]
        simp
        ring
      congr 1
      · congr 1
        rw [hP0]
        ring
      · congr 1
        funext i
        congr 1
        rw [es, aeval_bind₁]
        congr 1
        congr 1
        funext v
        rcases v with _ | j
        · simp only [σ, Sum.elim_inl, map_mul, map_add, aeval_C, aeval_X, hlin, Sum.elim_inr]
          simp
          left
          rfl
        · simp only [σ, Sum.elim_inr, aeval_X]
          rfl
    have hzero : ∀ b : Fin (d+1) → ℤ, b 0 ≠ m →
        (φ' fun i => b i - aeval (Sum.elim (fun j => (((u.val % N j : ℕ) : ℝ)))
          fun j => (b (j.castLE i.2.le) : ℝ)) (P' i)) = 0 := by
      intro b hb
      rw [hhead]
      have : psi η κ (m + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) - b 0) = 0 := by
        by_contra hne
        obtain ⟨⟨h1, h2⟩, _⟩ := psi_supp hη κ _ hne
        apply hb
        have h3 : |((m - b 0 : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; constructor <;> linarith
        have h4 : |m - b 0| < 1 := by exact_mod_cast h3
        have := Int.abs_lt_one_iff.mp h4
        omega
      rw [this, zero_mul]
    rw [tsum_head d _ m hzero, ← tsum_mul_left]
    apply tsum_congr
    intro z
    rw [hhead]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e1 : (m:ℝ) + (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) - m = (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) := by
      ring
    have e2 : ((∏ i, N i : ℕ) : ℝ) * ((u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ)) = u.val := by
      field_simp
    rw [e1, e2]

theorem count_low (Q : ℕ) [NeZero Q] (c : ℝ) (hc : 0 ≤ c) :
    ((univ.filter fun u : ZMod Q => (u.val : ℝ) < c).card : ℝ) ≤ c + 1 := by
  have h1 : (univ.filter fun u : ZMod Q => (u.val : ℝ) < c).card ≤
      (range ⌈c⌉₊).card := by
    apply card_le_card_of_injOn (fun u : ZMod Q => u.val)
    · intro u hu
      have hu' : (u.val : ℝ) < c := (mem_filter.mp hu).2
      apply mem_coe.mpr
      rw [mem_range]
      exact_mod_cast hu'.trans_le (Nat.le_ceil c)
    · intro u _ u' _ h
      exact ZMod.val_injective Q h
  rw [card_range] at h1
  have h2 := Nat.ceil_lt_add_one hc
  have h3 : ((univ.filter fun u : ZMod Q => (u.val : ℝ) < c).card : ℝ) ≤ (⌈c⌉₊ : ℝ) := by
    exact_mod_cast h1
  linarith

theorem count_high (Q : ℕ) [NeZero Q] (c : ℝ) (hc : 0 ≤ c) :
    ((univ.filter fun u : ZMod Q => (Q : ℝ) - (u.val : ℝ) < c).card : ℝ) ≤ c + 1 := by
  have h1 : (univ.filter fun u : ZMod Q => (Q : ℝ) - (u.val : ℝ) < c).card ≤
      (range ⌈c⌉₊).card := by
    apply card_le_card_of_injOn (fun u : ZMod Q => Q - u.val)
    · intro u hu
      have hu' : (Q : ℝ) - (u.val : ℝ) < c := (mem_filter.mp hu).2
      apply mem_coe.mpr
      rw [mem_range]
      have hlt := ZMod.val_lt u
      have : ((Q - u.val : ℕ) : ℝ) < (⌈c⌉₊ : ℝ) := by
        rw [Nat.cast_sub hlt.le]
        exact hu'.trans_le (Nat.le_ceil c)
      exact_mod_cast this
    · intro u _ u' _ h
      have h1 := ZMod.val_lt u
      have h2 := ZMod.val_lt u'
      apply ZMod.val_injective Q
      simp only at h
      omega
  rw [card_range] at h1
  have h2 := Nat.ceil_lt_add_one hc
  have h3 : ((univ.filter fun u : ZMod Q => (Q : ℝ) - (u.val : ℝ) < c).card : ℝ) ≤
      (⌈c⌉₊ : ℝ) := by
    exact_mod_cast h1
  linarith

/-- the mass lost by the cutoff -/
theorem cutoff_loss (Q : ℕ) [NeZero Q] (η : ℝ) (hη : 0 < η) :
    (𝔼 u : ZMod Q, (1 - min (max 0 (min 1 (((u.val : ℝ) / Q) / η)))
      (max 0 (min 1 ((1 - (u.val : ℝ) / Q) / η))))) ≤ 2 * η + 2 / Q := by
  classical
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hpt : ∀ u : ZMod Q, (1 - min (max 0 (min 1 (((u.val : ℝ) / Q) / η)))
      (max 0 (min 1 ((1 - (u.val : ℝ) / Q) / η)))) ≤
      (if (u.val : ℝ) < η * Q then (1 : ℝ) else 0) + (if (Q : ℝ) - (u.val : ℝ) < η * Q then 1 else 0) := by
    intro u
    have hm := chi_mem η ((u.val : ℝ) / Q)
    by_cases h1 : (u.val : ℝ) < η * Q
    · rw [if_pos h1]
      split_ifs <;> linarith [hm.1]
    · by_cases h2 : (Q : ℝ) - (u.val : ℝ) < η * Q
      · rw [if_neg h1, if_pos h2]
        linarith [hm.1]
      · rw [if_neg h1, if_neg h2]
        rw [not_lt] at h1 h2
        have e1 : η ≤ (u.val : ℝ) / Q := (le_div_iff₀ hQ0).mpr h1
        have e2 : (u.val : ℝ) / Q ≤ 1 - η := by
          rw [div_le_iff₀ hQ0]
          nlinarith
        rw [chi_one hη e1 e2]
        norm_num
  calc (𝔼 u : ZMod Q, (1 - min (max 0 (min 1 (((u.val : ℝ) / Q) / η)))
      (max 0 (min 1 ((1 - (u.val : ℝ) / Q) / η)))))
      ≤ 𝔼 u : ZMod Q, ((if (u.val : ℝ) < η * Q then (1 : ℝ) else 0) +
          (if (Q : ℝ) - (u.val : ℝ) < η * Q then 1 else 0)) :=
        expect_le_expect fun u _ => hpt u
    _ = ((univ.filter fun u : ZMod Q => (u.val : ℝ) < η * Q).card +
          (univ.filter fun u : ZMod Q => (Q : ℝ) - (u.val : ℝ) < η * Q).card) / Q := by
        rw [Fintype.expect_eq_sum_div_card, sum_add_distrib, ZMod.card]
        simp
    _ ≤ ((η * Q + 1) + (η * Q + 1)) / Q :=
        div_le_div_of_nonneg_right (add_le_add (count_low Q _ (by positivity))
          (count_high Q _ (by positivity))) hQ0.le
    _ = 2 * η + 2 / Q := by
        field_simp
        ring

end OMA.CRTW

open OMA.CRTW in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2_H1_R1.H4 := by
  intro s n N inst hs hprime hinj d w P φ L hmono hw hP hφ hsupp hlip G r hr hG hQ hin
  classical
  let Pf : ℕ → (Fin d → ℤ) → (Fin d → ℝ) := fun uv z i =>
    (z i : ℝ) - aeval (Sum.elim (fun _ : Unit => ((uv : ℕ) : ℝ))
      (fun j : Fin i.val => ((z (j.castLE i.isLt.le) : ℤ) : ℝ))) (P i)
  let SS : ℕ → ℝ := fun uv => ∑' z : Fin d → ℤ, φ (Pf uv z)
  obtain ⟨a, ha⟩ := crt_lin n N hprime hinj
  have hQ0 : (0:ℝ) < ((∏ i, N i : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have her : 1 ≤ exp r := one_le_exp hr
  have hern : exp (-r) = (exp r)⁻¹ := exp_neg r
  have hη : 0 < exp (-r) / 8 := by positivity
  have hLψ : 1 / (exp (-r) / 8) + 8 ≤ ((Real.toNNReal (16 * exp r) : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity), hern]
    have : 1 / ((exp r)⁻¹ / 8) = 8 * exp r := by field_simp
    rw [this]
    linarith
  -- the given chart value
  have hg0 : ∀ u : ZMod (∏ i, N i), 0 ≤ SS u.val :=
    fun u => tsum_nonneg fun z => (hφ _).1
  have hg1 : ∀ u : ZMod (∏ i, N i), (SS u.val) ≤ 1 := fun u =>
    tri_le_one d (fun i zz => aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (zz j : ℝ))) (P i)) φ
      (fun x => (hφ x).2) hsupp
  -- sum over the five windows
  have hsum : (∑ κ ∈ range 5, 𝔼 u : ZMod (∏ i, N i), G (fun i => u.val % N i) *
      (psi (exp (-r) / 8) κ ((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) * SS u.val)) =
      𝔼 u : ZMod (∏ i, N i), (G (fun i => u.val % N i) * SS u.val) *
        min (max 0 (min 1 (((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8))))
          (max 0 (min 1 ((1 - (u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8)))) := by
    rw [← expect_sum_comm]
    apply expect_congr rfl
    intro u _
    have hu0 : 0 ≤ (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) := by positivity
    have hu1 : (u.val:ℝ) / ((∏ i, N i : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hQ0).mpr (by exact_mod_cast (ZMod.val_lt u).le)
    rw [← psi_sum (exp (-r) / 8) _ hu0 hu1, mul_sum]
    apply sum_congr rfl
    intro κ _
    ring
  have hloss := cutoff_loss (∏ i, N i) (exp (-r) / 8) hη
  have hbig : exp (-r) / 2 - 4 * exp (-(r + 4)) ≤
      ∑ κ ∈ range 5, 𝔼 u : ZMod (∏ i, N i), G (fun i => u.val % N i) *
      (psi (exp (-r) / 8) κ ((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) * SS u.val) := by
    rw [hsum]
    have hpt : ∀ u : ZMod (∏ i, N i),
        (G (fun i => u.val % N i) * SS u.val) -
          2 * (1 - min (max 0 (min 1 (((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8))))
          (max 0 (min 1 ((1 - (u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8))))) ≤
        (G (fun i => u.val % N i) * SS u.val) *
        min (max 0 (min 1 (((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8))))
          (max 0 (min 1 ((1 - (u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8)))) := by
      intro u
      have h1 := abs_le.mp (hG (fun i => u.val % N i))
      have h2 := hg0 u
      have h3 := hg1 u
      have h4 := chi_mem (exp (-r) / 8) ((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ))
      generalize (SS u.val) = gg at h2 h3 ⊢
      generalize min (max 0 (min 1 (((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8))))
          (max 0 (min 1 ((1 - (u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) / (exp (-r) / 8)))) = cc at h4 ⊢
      generalize G (fun i => u.val % N i) = GG at h1 ⊢
      have h5 : GG * gg ≥ -2 := by nlinarith [h1.1, h1.2]
      have h6 : GG * gg ≤ 2 := by nlinarith [h1.1, h1.2]
      nlinarith [h4.1, h4.2]
    have h7 := expect_le_expect (s := univ) fun u _ => hpt u
    rw [expect_sub_distrib, ← mul_expect] at h7
    have h8 : 2 / ((∏ i, N i : ℕ) : ℝ) ≤ 2 * exp (-(r + 4)) := by
      rw [exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) hQ) (by norm_num)
    linarith
  -- pigeonhole
  have he : (2.7 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : exp (-(r + 3)) ≤ exp (-r) / 16 := by
    have : exp (-(r + 3)) = exp (-r) * (exp 1 ^ 3)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg, ← exp_add]; norm_num; ring_nf
    rw [this, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply inv_anti₀ (by norm_num)
    nlinarith [sq_nonneg (exp 1)]
  have h4 : exp (-(r + 4)) ≤ exp (-r) / 32 := by
    have : exp (-(r + 4)) = exp (-r) * (exp 1 ^ 4)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg, ← exp_add]; norm_num; ring_nf
    rw [this, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply inv_anti₀ (by norm_num)
    have : (7.29 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
    nlinarith
  obtain ⟨κ, -, hκ⟩ : ∃ κ ∈ range 5, exp (-(r + 3)) ≤
      𝔼 u : ZMod (∏ i, N i), G (fun i => u.val % N i) *
      (psi (exp (-r) / 8) κ ((u.val : ℝ) / ((∏ i, N i : ℕ) : ℝ)) * SS u.val) := by
    by_contra hcon
    push Not at hcon
    have h9 := sum_lt_sum_of_nonempty (s := range 5) (by simp) hcon
    rw [sum_const, card_range, nsmul_eq_mul] at h9
    have hpos := exp_pos (-r)
    have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5] at h9
    linarith
  obtain ⟨w', P', φ', hw', hmono', hP', hφ', hsupp', hlip', htsum⟩ :=
    window_patch s n N hs d w P φ L hmono hw hP hφ hsupp hlip a ha (exp (-r) / 8) hη κ
      (Real.toNNReal (16 * exp r)) hLψ
  refine ⟨w', P', φ', L + Real.toNNReal (16 * exp r), hw', hmono', hP', hφ', hsupp', hlip', ?_, ?_⟩
  · rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  · refine hκ.trans_eq ?_
    refine Fintype.expect_bijective (fun (u : ZMod (∏ i, N i)) (i : Fin n) =>
      (⟨u.val % N i, Nat.mod_lt _ (hprime i).pos⟩ : Fin (N i))) (rho_bij n N hprime hinj) _ _ ?_
    intro u
    rw [htsum u]

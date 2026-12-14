import OMAStatements.S_arxiv_2009_04977

open OMA.S_arxiv_2009_04977 Matrix Finset


/-- The kernel on natural number indices. -/
noncomputable def Kn (n a b : ℕ) : ℝ :=
  if a = b then tail n (b + 1) + (a : ℝ) / (n : ℝ)
  else if b < a then tail n (a + 1)
  else tail n (b + 1)

/-- The eigenvector on natural number indices, with m = n - i. -/
noncomputable def ψ (m c : ℕ) : ℝ :=
  if c < m then -1 / (m : ℝ) else if c = m then 1 else 0

lemma q1 (n : ℕ) (a b : Fin n) : K n a b = Kn n a b := by
  unfold K Kn
  simp only [Fin.ext_iff, Fin.lt_def]

lemma q2 (n i : ℕ) (hi : i ≤ n) (c : Fin n) : Ψ n i c = ψ (n - i) c := by
  unfold Ψ ψ
  rw [Nat.cast_sub hi]

lemma q3 (n j : ℕ) : 0 ≤ tail n j := by
  unfold tail
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro k _
  positivity

lemma q4 (n j : ℕ) (hj : j ≤ n) :
    tail n j = tail n (j + 1) + 1 / (n : ℝ) * (1 / (j : ℝ)) := by
  unfold tail
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hj, ← Finset.Icc_add_one_left_eq_Ioc]
  ring

lemma q5 (n : ℕ) : tail n (n + 1) = 0 := by
  unfold tail
  rw [Finset.Icc_eq_empty (by omega)]
  simp

lemma q6 (n a m : ℕ) (h : m ≤ a) :
    ∑ b ∈ range m, Kn n a b = (m : ℝ) * tail n (a + 1) := by
  rw [Finset.sum_congr rfl (g := fun _ => tail n (a + 1))]
  · simp
  · intro b hb
    have z2 := Finset.mem_range.mp hb
    unfold Kn
    rw [if_neg (by omega), if_pos (by omega)]

lemma q7 (n a : ℕ) (hn : 1 ≤ n) (m : ℕ) (z1 : a + 1 ≤ m) (hm : m ≤ n) :
    ∑ b ∈ range m, Kn n a b = (m : ℝ) * tail n (m + 1) + (m : ℝ) / (n : ℝ) := by
  have z4 : (n : ℝ) ≠ 0 := by positivity
  induction m, z1 using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, q6 n a a le_rfl]
    have h1 : Kn n a a = tail n (a + 1) + (a : ℝ) / (n : ℝ) := by
      unfold Kn; rw [if_pos rfl]
    rw [h1, q4 n (a + 1) hm]
    have : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
    ring
  | succ m z1 ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : Kn n a m = tail n (m + 1) := by
      unfold Kn; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, q4 n (m + 1) hm]
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
    ring

lemma q8 (n m : ℕ) (z3 : m < n) (f : ℕ → ℝ) :
    ∑ b ∈ range n, f b * ψ m b = (-1 / (m : ℝ)) * ∑ b ∈ range m, f b + f m := by
  have z5 : range (m + 1) ⊆ range n := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset z5, Finset.sum_range_succ, Finset.mul_sum]
  · congr 1
    · apply Finset.sum_congr rfl
      intro b hb
      have z2 := Finset.mem_range.mp hb
      unfold ψ
      rw [if_pos z2]
      ring
    · unfold ψ
      rw [if_neg (by omega), if_pos rfl]
      ring
  · intro b _ hb
    simp only [Finset.mem_range] at hb
    unfold ψ
    rw [if_neg (by omega), if_neg (by omega)]
    ring

lemma q9 (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) :
    K n *ᵥ Ψ n i = (1 - (i : ℝ) / (n : ℝ)) • Ψ n i := by
  have z4 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = n - i := ⟨_, rfl⟩
  have z7 : 1 ≤ m := by omega
  have z3 : m < n := by omega
  have z6 : (m : ℝ) ≠ 0 := by positivity
  have z0 : (1 - (i : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by
    rw [hm, Nat.cast_sub (by omega)]
    field_simp
  funext a
  have hL : (K n *ᵥ Ψ n i) a = ∑ b ∈ range n, Kn n a b * ψ m b := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => Kn n a b * ψ m b) n]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro b _
    show K n a b * Ψ n i b = _
    rw [q1, q2 n i (by omega), hm]
  rw [hL, q8 n m z3, Pi.smul_apply, smul_eq_mul, q2 n i (by omega), ← hm, z0]
  have ha := a.isLt
  rcases lt_trichotomy (a : ℕ) m with h | h | h
  · rw [q7 n a hn m h (by omega)]
    have h1 : Kn n a m = tail n (m + 1) := by
      unfold Kn; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1]
    unfold ψ
    rw [if_pos h]
    field_simp
    ring
  · rw [q6 n a m (by omega), h]
    have h1 : Kn n m m = tail n (m + 1) + (m : ℝ) / (n : ℝ) := by
      unfold Kn; rw [if_pos rfl]
    rw [h1]
    unfold ψ
    rw [if_neg (by omega), if_pos rfl]
    field_simp
    ring
  · rw [q6 n a m (by omega)]
    have h1 : Kn n a m = tail n (a + 1) := by
      unfold Kn; rw [if_neg (by omega), if_pos (by omega)]
    rw [h1]
    unfold ψ
    rw [if_neg (by omega), if_neg (by omega)]
    field_simp
    ring

lemma q10 (n : ℕ) (hn : 1 ≤ n) :
    K n *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
  have z4 : (n : ℝ) ≠ 0 := by positivity
  funext a
  have hL : (K n *ᵥ (fun _ => (1 : ℝ))) a = ∑ b ∈ range n, Kn n a b := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => Kn n a b) n]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro b _
    show K n a b * 1 = _
    rw [q1, mul_one]
  rw [hL, q7 n a hn n a.isLt le_rfl, q5]
  field_simp
  ring

lemma q11 (n : ℕ) : (K n)ᵀ = K n := by
  ext a b
  rw [Matrix.transpose_apply, q1, q1]
  unfold Kn
  rcases lt_trichotomy (a : ℕ) b with h | h | h
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]
  · rw [h]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

lemma q12 (n : ℕ) (μ β : ℝ) (u v : Fin n → ℝ) (hv : K n *ᵥ v = μ • v)
    (hu : K n *ᵥ u = β • u) (hne : μ ≠ β) : u ⬝ᵥ v = 0 := by
  have h1 : u ⬝ᵥ (K n *ᵥ v) = μ * (u ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have h2 : u ⬝ᵥ (K n *ᵥ v) = β * (u ⬝ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, q11, hu, smul_dotProduct,
      smul_eq_mul]
  have h3 : (μ - β) * (u ⬝ᵥ v) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h



theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04977.main := by
  intro n hn
  have z6 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, q10 n hn, q9 n hn, ?_⟩
  · intro a b
    unfold K
    split_ifs
    · exact add_nonneg (q3 _ _) (by positivity)
    · exact q3 _ _
    · exact q3 _ _
  · intro μ v z8 hv
    by_contra hcon
    push Not at hcon
    apply z8
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun c => if h : c < n then v ⟨c, h⟩ else 0 := ⟨_, rfl⟩
    have z2 : ∀ c : Fin n, v c = w c := by
      intro c
      rw [hw]
      simp
    -- the sum of the entries vanishes
    have z1 : ∑ c ∈ range n, w c = 0 := by
      have h := q12 n μ 1 (fun _ => (1 : ℝ)) v hv (by rw [q10 n hn, one_smul])
        (by have := hcon 0 (by omega); simpa using this)
      rw [← Fin.sum_univ_eq_sum_range w n]
      rw [← h]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro c _
      rw [z2, one_mul]
    -- each later entry is the mean of the earlier ones
    have z3 : ∀ m, 1 ≤ m → m < n → w m = (1 / (m : ℝ)) * ∑ c ∈ range m, w c := by
      intro m z12 z5
      have z7 : μ ≠ 1 - ((n - m : ℕ) : ℝ) / (n : ℝ) := hcon (n - m) (by omega)
      have h := q12 n μ _ (Ψ n (n - m)) v hv (q9 n hn (n - m) (by omega) (by omega)) z7
      have h2 : Ψ n (n - m) ⬝ᵥ v = ∑ c ∈ range n, w c * ψ m c := by
        rw [← Fin.sum_univ_eq_sum_range (fun c => w c * ψ m c) n]
        unfold dotProduct
        apply Finset.sum_congr rfl
        intro c _
        rw [z2, q2 n (n - m) (by omega), mul_comm]
        congr 2
        omega
      rw [h2, q8 n m z5] at h
      have z11 : (m : ℝ) ≠ 0 := by positivity
      linear_combination h
    have z0 : ∀ c, c < n → w c = w 0 := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro hc
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h]
        · rw [z3 c h hc, Finset.sum_congr rfl (g := fun _ => w 0)]
          · have z10 : (c : ℝ) ≠ 0 := by positivity
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
          · intro b hb
            have z4 := Finset.mem_range.mp hb
            exact ih b z4 (by omega)
    have z9 : w 0 = 0 := by
      rw [Finset.sum_congr rfl (g := fun _ => w 0)
        (fun b hb => z0 b (Finset.mem_range.mp hb))] at z1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at z1
      rcases mul_eq_zero.mp z1 with h | h
      · exact absurd h z6
      · exact h
    funext c
    rw [z2, z0 c c.isLt, z9]
    rfl

import OMAReductions.R_arxiv_2609_39917_R1

/-!
# arxiv-2609.39917.R1.H1: the case of at most one row

If the matrix is zero (in particular when there are no rows), every fiber is either empty or
contains the zero vector, so the weights sit on a single point. For one nonzero unimodular row
the entries lie in `{-1, 0, 1}`. A row with both signs, or with a zero entry next to a nonzero
one, has an infinite fiber over the mean. Otherwise the row is `σ (1, …, 1)` and the fiber over
`a` has `C(a σ + p, p)` points (stars and bars, `n = p + 1`). The logarithm of this count is
`∑_{j<p} log ((x + j + 1) / (j + 1))`, which lies below its tangent line at the mean; summing the
tangent bounds against the weights gives the claim.
-/

namespace OMA.W7_arxiv_2609_39917

open scoped BigOperators ENNReal

/-! ## Reduction to finite products -/

theorem reduce {ι : Type} (C : ι → ℝ≥0∞) (w : ι → ℝ) (c : ℝ≥0∞)
    (inst : Decidable (∃ a, 0 < w a ∧ C a = 0))
    (h : (∀ a, 0 < w a → C a ≠ 0) → ∀ s : Finset ι, ∏ a ∈ s, ENNReal.rpow (C a) (w a) ≤ c) :
    @ite ℝ≥0∞ (∃ a, 0 < w a ∧ C a = 0) inst 0
      (⨆ s : Finset ι, ∏ a ∈ s, ENNReal.rpow (C a) (w a)) ≤ c := by
  by_cases hex : ∃ a, 0 < w a ∧ C a = 0
  · rw [if_pos hex]; simp
  · rw [if_neg hex]
    push_neg at hex
    exact iSup_le (h fun a ha => hex a ha)

theorem point_mass {ι : Type} (C : ι → ℝ≥0∞) (w : ι → ℝ) (b' : ι)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : HasSum w 1) (hconc : ∀ a, 0 < w a → a = b')
    (hC : 1 ≤ C b') (s : Finset ι) :
    ∏ a ∈ s, ENNReal.rpow (C a) (w a) ≤ C b' := by
  classical
  have hle : w b' ≤ 1 := le_hasSum hw1 b' (fun a _ => hw0 a)
  have hf : ∀ a ∈ s, ENNReal.rpow (C a) (w a) ≤ if a = b' then C b' else 1 := by
    intro a _
    by_cases hab : a = b'
    · subst hab
      rw [if_pos rfl]
      calc ENNReal.rpow (C a) (w a) ≤ ENNReal.rpow (C a) 1 :=
            ENNReal.rpow_le_rpow_of_exponent_le hC hle
        _ = C a := ENNReal.rpow_one _
    · rw [if_neg hab]
      have h0 : w a = 0 := le_antisymm (not_lt.mp fun h => hab (hconc a h)) (hw0 a)
      rw [h0]
      exact (ENNReal.rpow_zero).le
  calc ∏ a ∈ s, ENNReal.rpow (C a) (w a) ≤ ∏ a ∈ s, (if a = b' then C b' else 1) :=
        Finset.prod_le_prod' hf
    _ ≤ C b' := by
        rw [Finset.prod_ite_eq']
        split_ifs
        · exact le_rfl
        · exact hC

theorem conc_mean {ι : Type} (w g : ι → ℝ) (b' : ι) (B : ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : HasSum w 1) (hconc : ∀ a, 0 < w a → a = b') (hg : HasSum (fun a => w a * g a) B) :
    B = g b' := by
  have hz : ∀ a, a ≠ b' → w a = 0 := fun a ha =>
    le_antisymm (not_lt.mp fun h => ha (hconc a h)) (hw0 a)
  have h1 : HasSum w (w b') := hasSum_single b' (fun a ha => hz a ha)
  have h1' : w b' = 1 := h1.unique hw1
  have h2 : HasSum (fun a => w a * g a) (w b' * g b') :=
    hasSum_single b' (fun a ha => by rw [hz a ha, zero_mul])
  rw [hg.unique h2, h1', one_mul]

/-! ## The tangent-line (Jensen) estimate -/

/-- The logarithm of the stars-and-bars count `C(x + p, p)`. -/
noncomputable def F (p : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p, Real.log ((x + j + 1) / (j + 1))

theorem F_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F p x := by
  apply Finset.sum_nonneg
  intro j _
  apply Real.log_nonneg
  rw [one_le_div (by positivity)]
  linarith

theorem F_tangent (p : ℕ) {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) :
    F p x ≤ F p B + (∑ j ∈ Finset.range p, 1 / (B + j + 1)) * (x - B) := by
  unfold F
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h1 : (0:ℝ) < x + j + 1 := by positivity
  have h2 : (0:ℝ) < B + j + 1 := by positivity
  have h3 : (0:ℝ) < j + 1 := by positivity
  rw [Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h3.ne']
  have h4 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h4
  have e : (x + j + 1) / (B + j + 1) - 1 = 1 / (B + j + 1) * (x - B) := by
    field_simp
    ring
  linarith

theorem jensen {ι : Type} (p : ℕ) (w k : ι → ℝ) (B : ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : HasSum w 1) (hk : HasSum (fun a => w a * k a) B) (hkpos : ∀ a, 0 < w a → 0 ≤ k a)
    (hB : 0 ≤ B) (s : Finset ι) : ∑ a ∈ s, w a * F p (k a) ≤ F p B := by
  set c := ∑ j ∈ Finset.range p, 1 / (B + j + 1)
  let g : ι → ℝ := fun a => w a * (F p B + c * (k a - B))
  have hg : HasSum g (F p B) := by
    have h3 := (hw1.mul_left (F p B - c * B)).add (hk.mul_left c)
    have e1 : (fun b => (F p B - c * B) * w b + c * (w b * k b)) = g := by
      funext a
      simp only [g]
      ring
    have e2 : (F p B - c * B) * 1 + c * B = F p B := by ring
    rw [e1, e2] at h3
    exact h3
  have hle : ∀ a, w a * F p (k a) ≤ g a := by
    intro a
    rcases (hw0 a).lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (F_tangent p (hkpos a h) hB) (hw0 a)
    · simp only [g, ← h, zero_mul, le_refl]
  have hgnn : ∀ a, 0 ≤ g a := by
    intro a
    rcases (hw0 a).lt_or_eq with h | h
    · exact le_trans (mul_nonneg (hw0 a) (F_nonneg p (hkpos a h))) (hle a)
    · simp only [g, ← h, zero_mul, le_refl]
  calc ∑ a ∈ s, w a * F p (k a) ≤ ∑ a ∈ s, g a := Finset.sum_le_sum fun a _ => hle a
    _ ≤ F p B := sum_le_hasSum s (fun a _ => hgnn a) hg

/-! ## Stars and bars -/

theorem log_choose (K : ℕ) : ∀ p : ℕ, Real.log ((p + K).choose p : ℝ) = F p K
  | 0 => by simp [F]
  | p + 1 => by
    have ih := log_choose K p
    have hC : (0:ℝ) < (p + K).choose p := by exact_mod_cast Nat.choose_pos (by omega)
    have hnat : (p + K + 1) * (p + K).choose p = (p + K + 1).choose (p + 1) * (p + 1) :=
      Nat.add_one_mul_choose_eq (p + K) p
    have e : ((p + 1 + K).choose (p + 1) : ℝ) =
        ((p + K).choose p : ℝ) * (((K:ℝ) + p + 1) / (p + 1)) := by
      have h2 : ((p + K + 1 : ℕ) : ℝ) * ((p + K).choose p : ℝ) =
          ((p + K + 1).choose (p + 1) : ℝ) * ((p + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [show p + 1 + K = p + K + 1 by ring, mul_div_assoc', eq_div_iff (by positivity)]
      push_cast at h2
      linear_combination -h2
    rw [e, Real.log_mul hC.ne' (by positivity), ih, F, F, Finset.sum_range_succ]

theorem choose_eq_exp (p K : ℕ) : ((p + K).choose p : ℝ) = Real.exp (F p K) := by
  have hC : (0:ℝ) < (p + K).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← log_choose K p, Real.exp_log hC]

theorem card_fiber (n K : ℕ) :
    ({y : Fin n → ℕ | ∑ i, y i = K} : Set (Fin n → ℕ)).encard = ((n + K - 1).choose K : ℕ) := by
  have e : ↥({y : Fin n → ℕ | ∑ i, y i = K} : Set (Fin n → ℕ)) ≃ Sym (Fin n) K :=
    (Sym.equivNatSumOfFintype (Fin n) K).symm
  rw [Set.encard, ENat.card_congr e, ENat.card_eq_coe_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_fin]

/-! ## Fiber counts -/

/-- The number of nonnegative integer points in a fiber. -/
noncomputable def cnt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : ℝ≥0∞ :=
  ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal

theorem cnt_top {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (f : ℕ → Fin n → ℕ)
    (hf : Function.Injective f) (hfa : ∀ t, M.mulVec (fun j => (f t j : ℤ)) = a) :
    cnt M a = ⊤ := by
  have hinf : ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).Infinite :=
    Set.infinite_of_injective_forall_mem hf hfa
  unfold cnt
  rw [Set.encard_eq_top_iff.mpr hinf]
  exact ENat.toENNReal_top

theorem cnt_empty {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (h : ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _) = ∅) : cnt M a = 0 := by
  unfold cnt
  rw [h, Set.encard_empty]
  exact ENat.toENNReal_zero

theorem cnt_one_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (y : Fin n → ℕ)
    (hy : M.mulVec (fun j => (y j : ℤ)) = a) : 1 ≤ cnt M a := by
  unfold cnt
  have h1 : 1 ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨y, hy⟩
  have h2 := ENat.toENNReal_le.mpr h1
  rwa [ENat.toENNReal_one] at h2

theorem mv0 {n : ℕ} (M : Matrix (Fin 1) (Fin n) ℤ) (v : Fin n → ℤ) :
    M.mulVec v 0 = ∑ i, M 0 i * v i := rfl

theorem sum_two {n : ℕ} (r : Fin n → ℤ) (j k : Fin n) (hjk : j ≠ k) (u v : ℕ) :
    ∑ i, r i * (((if i = j then u else if i = k then v else 0 : ℕ)) : ℤ) = r j * u + r k * v := by
  have h : ∀ i, r i * (((if i = j then u else if i = k then v else 0 : ℕ)) : ℤ) =
      (if i = j then r j * u else 0) + (if i = k then r k * v else 0) := by
    intro i
    by_cases h1 : i = j
    · subst h1
      simp [hjk]
    · by_cases h2 : i = k
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem fiber_sign {n : ℕ} (M : Matrix (Fin 1) (Fin n) ℤ) (σ : ℤ) (hσ : σ * σ = 1)
    (hM : ∀ j, M 0 j = 0 ∨ M 0 j = σ) (a : Fin 1 → ℤ) (ha : σ * a 0 < 0) :
    ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _) = ∅ := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  rw [mv0] at h0
  have hnn : 0 ≤ σ * ∑ j, M 0 j * (y j : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_nonneg
    intro j _
    rcases hM j with h1 | h1
    · rw [h1]; simp
    · rw [h1, ← mul_assoc, hσ, one_mul]; positivity
  rw [h0] at hnn
  linarith

theorem fiber_C {n : ℕ} (M : Matrix (Fin 1) (Fin n) ℤ) (σ : ℤ) (hσ : σ * σ = 1)
    (hM : ∀ j, M 0 j = σ) (a : Fin 1 → ℤ) :
    ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _) =
      {y | ((∑ i, y i : ℕ) : ℤ) = σ * a 0} := by
  ext y
  simp only [Set.mem_setOf_eq]
  have key : ∀ i : Fin 1, (M.mulVec (fun j => (y j : ℤ))) i = σ * ((∑ j, y j : ℕ) : ℤ) := by
    intro i
    rw [Subsingleton.elim i 0, mv0]
    simp only [hM, Nat.cast_sum, Finset.mul_sum]
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [key] at h0
    calc ((∑ j, y j : ℕ) : ℤ) = σ * (σ * ((∑ j, y j : ℕ) : ℤ)) := by
          rw [← mul_assoc, hσ, one_mul]
      _ = σ * a 0 := by rw [h0]
  · intro h
    funext i
    rw [key, h, ← mul_assoc, hσ, one_mul, Subsingleton.elim i 0]

theorem cnt_C {p : ℕ} (M : Matrix (Fin 1) (Fin (p + 1)) ℤ) (σ : ℤ) (hσ : σ * σ = 1)
    (hM : ∀ j, M 0 j = σ) (a : Fin 1 → ℤ) (ha : 0 ≤ σ * a 0) :
    cnt M a = (((p + (σ * a 0).toNat).choose p : ℕ) : ℝ≥0∞) := by
  unfold cnt
  rw [fiber_C M σ hσ hM a]
  have hset : ({y : Fin (p + 1) → ℕ | ((∑ i, y i : ℕ) : ℤ) = σ * a 0} : Set _) =
      {y | ∑ i, y i = (σ * a 0).toNat} := by
    ext y
    simp only [Set.mem_setOf_eq]
    omega
  rw [hset, card_fiber, ENat.toENNReal_coe, show p + 1 + (σ * a 0).toNat - 1 =
    p + (σ * a 0).toNat by omega, Nat.choose_symm_add]

/-! ## Rank of a nonzero matrix -/

theorem rank_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (hA : A ≠ 0) : A.rank ≠ 0 := by
  intro h
  apply hA
  have h1 : LinearMap.range A.mulVecLin = ⊥ :=
    (Submodule.finrank_eq_zero (S := LinearMap.range A.mulVecLin)).mp h
  rw [LinearMap.range_eq_bot] at h1
  ext i j
  have h2 := congrArg (fun f => f (Pi.single j 1) i) h1
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using h2

/-! ## The theorem -/

theorem solution_H1 : OMA.R_arxiv_2609_39917_R1.H1 := by
  intro m n hm M hU w b hw0 hw1 hwb
  refine reduce (cnt M) w (cnt M b) _ ?_
  intro hnz s
  have hne : ∀ a, 0 < w a → ∃ y : Fin n → ℕ, M.mulVec (fun j => (y j : ℤ)) = a := by
    intro a ha
    by_contra hcon
    push_neg at hcon
    exact hnz a ha (cnt_empty M a (Set.eq_empty_iff_forall_notMem.mpr hcon))
  by_cases hM0 : M = 0
  · -- the weights sit on `0`
    have hconc : ∀ a, 0 < w a → a = 0 := by
      intro a ha
      obtain ⟨y, hy⟩ := hne a ha
      rw [hM0, Matrix.zero_mulVec] at hy
      exact hy.symm
    have hb0 : b = 0 := by
      funext i
      have h1 := conc_mean w (fun a => (a i : ℝ)) 0 _ hw0 hw1 hconc (hwb i)
      simp only [Pi.zero_apply, Int.cast_zero] at h1
      exact_mod_cast h1
    have hC1 : 1 ≤ cnt M 0 := cnt_one_le M 0 0 (by rw [hM0, Matrix.zero_mulVec])
    subst hb0
    exact point_mass (cnt M) w 0 hw0 hw1 hconc hC1 s
  have hm1 : m = 1 := by
    rcases Nat.lt_or_ge m 1 with h | h
    · exfalso
      apply hM0
      ext i j
      exact absurd i.2 (by omega)
    · omega
  subst hm1
  -- the row has entries in `{-1, 0, 1}`
  have hMq : (M.map fun x : ℤ => (x : ℚ)) ≠ 0 := by
    intro h
    apply hM0
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  have hr : (M.map fun x : ℤ => (x : ℚ)).rank = 1 := by
    have h1 := Matrix.rank_le_height (M.map fun x : ℤ => (x : ℚ))
    have h2 := rank_ne_zero _ hMq
    omega
  rw [hr] at hU
  have hE : ∀ j, M 0 j = -1 ∨ M 0 j = 0 ∨ M 0 j = 1 := by
    intro j
    have h := hU ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
      ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
    rw [Matrix.det_fin_one] at h
    simp only [Matrix.submatrix_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h
  by_cases hA : ∃ j k, M 0 j = 1 ∧ M 0 k = -1
  · -- both signs: every fiber is infinite
    obtain ⟨j, k, hj, hk⟩ := hA
    have hjk : j ≠ k := by
      intro h
      rw [h] at hj
      rw [hj] at hk
      norm_num at hk
    have htop : cnt M b = ⊤ := by
      apply cnt_top M b
        (fun t i => if i = j then (b 0).toNat + t else if i = k then (-b 0).toNat + t else 0)
      · intro t1 t2 h
        have := congrFun h j
        simp at this
        omega
      · intro t
        funext i
        rw [Subsingleton.elim i 0, mv0, sum_two (M 0) j k hjk, hj, hk]
        push_cast
        omega
    rw [htop]
    exact le_top
  push_neg at hA
  obtain ⟨p0, hp0⟩ : ∃ p0, M 0 p0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hM0
    ext i j
    rw [Subsingleton.elim i 0]
    exact hcon j
  obtain ⟨σ, hσdef⟩ : ∃ σ, M 0 p0 = σ := ⟨_, rfl⟩
  have hσ : σ * σ = 1 := by
    rcases hE p0 with h | h | h
    · rw [← hσdef, h]; norm_num
    · exact absurd h hp0
    · rw [← hσdef, h]; norm_num
  have hsign : ∀ j, M 0 j = 0 ∨ M 0 j = σ := by
    intro j
    have h1 := hA p0 j
    have h2 := hA j p0
    rcases hE j with h | h | h
    · right
      rcases hE p0 with h' | h' | h'
      · rw [h, ← hσdef, h']
      · exact absurd h' hp0
      · exact absurd h (h1 h')
    · left
      exact h
    · right
      rcases hE p0 with h' | h' | h'
      · exact absurd h' (h2 h)
      · exact absurd h' hp0
      · rw [h, ← hσdef, h']
  have hpos : ∀ a, 0 < w a → 0 ≤ σ * a 0 := by
    intro a ha
    by_contra h
    push_neg at h
    exact hnz a ha (cnt_empty M a (fiber_sign M σ hσ hsign a h))
  have hk : HasSum (fun a => w a * ((σ * a 0 : ℤ) : ℝ)) ((σ * b 0 : ℤ) : ℝ) := by
    have h3 := (hwb 0).mul_left (σ : ℝ)
    have e1 : (fun a : Fin 1 → ℤ => (σ : ℝ) * (w a * (a 0 : ℝ))) =
        fun a => w a * ((σ * a 0 : ℤ) : ℝ) := by
      funext a
      push_cast
      ring
    have e2 : (σ : ℝ) * (b 0 : ℝ) = ((σ * b 0 : ℤ) : ℝ) := by push_cast; ring
    rw [e1, e2] at h3
    exact h3
  have hkpos : ∀ a, 0 < w a → (0:ℝ) ≤ ((σ * a 0 : ℤ) : ℝ) := fun a ha => by
    exact_mod_cast hpos a ha
  have hBR : (0:ℝ) ≤ ((σ * b 0 : ℤ) : ℝ) := hk.nonneg (fun a => by
    rcases (hw0 a).lt_or_eq with h | h
    · exact mul_nonneg (hw0 a) (hkpos a h)
    · rw [← h, zero_mul])
  have hB : 0 ≤ σ * b 0 := by exact_mod_cast hBR
  by_cases hZ : ∃ z, M 0 z = 0
  · -- a zero column next to a nonzero one: the fiber over the mean is infinite
    obtain ⟨z, hz⟩ := hZ
    have hzp : z ≠ p0 := fun h => hp0 (by rw [← h]; exact hz)
    have htop : cnt M b = ⊤ := by
      apply cnt_top M b (fun t i => if i = p0 then (σ * b 0).toNat else if i = z then t else 0)
      · intro t1 t2 h
        have := congrFun h z
        simpa [hzp] using this
      · intro t
        funext i
        rw [Subsingleton.elim i 0, mv0, sum_two (M 0) p0 z hzp.symm, hz,
          Int.toNat_of_nonneg hB, hσdef]
        linear_combination (b 0) * hσ
    rw [htop]
    exact le_top
  push_neg at hZ
  have hall : ∀ j, M 0 j = σ := fun j => (hsign j).resolve_left (hZ j)
  -- the row is `σ (1, …, 1)`
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by have := p0.2; omega⟩
  have hfac : ∀ a, ENNReal.rpow (cnt M a) (w a) =
      ENNReal.ofReal (Real.exp (w a * F p ((σ * a 0 : ℤ) : ℝ))) := by
    intro a
    rcases (hw0 a).lt_or_eq with h | h
    · have hpa := hpos a h
      have hcast : (((σ * a 0).toNat : ℕ) : ℝ) = ((σ * a 0 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpa
      rw [cnt_C M σ hσ hall a hpa, ← ENNReal.ofReal_natCast, choose_eq_exp, hcast]
      change ENNReal.ofReal _ ^ w a = _
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (hw0 a), ← Real.exp_mul, mul_comm]
    · rw [← h, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact ENNReal.rpow_zero
  have hCb : cnt M b = ENNReal.ofReal (Real.exp (F p ((σ * b 0 : ℤ) : ℝ))) := by
    have hcast : (((σ * b 0).toNat : ℕ) : ℝ) = ((σ * b 0 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hB
    rw [cnt_C M σ hσ hall b hB, ← ENNReal.ofReal_natCast, choose_eq_exp, hcast]
  calc ∏ a ∈ s, ENNReal.rpow (cnt M a) (w a)
        = ∏ a ∈ s, ENNReal.ofReal (Real.exp (w a * F p ((σ * a 0 : ℤ) : ℝ))) :=
          Finset.prod_congr rfl (fun a _ => hfac a)
    _ = ENNReal.ofReal (∏ a ∈ s, Real.exp (w a * F p ((σ * a 0 : ℤ) : ℝ))) :=
          (ENNReal.ofReal_prod_of_nonneg (fun a _ => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (Real.exp (∑ a ∈ s, w a * F p ((σ * a 0 : ℤ) : ℝ))) := by
          rw [Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (F p ((σ * b 0 : ℤ) : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (jensen p w (fun a => ((σ * a 0 : ℤ) : ℝ)) _ hw0 hw1 hk hkpos hBR s))
    _ = cnt M b := hCb.symm

end OMA.W7_arxiv_2609_39917

theorem OMA.solution : OMA.R_arxiv_2609_39917_R1.H1 := OMA.W7_arxiv_2609_39917.solution_H1

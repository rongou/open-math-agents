import OMAStatements.S_mo_333673

-- Reduction mo-333673.R1 of *Why* is Bombieri-Pila uniform?
-- Credit: @Pirat91
-- Proves the real-variable determinant bound (conjunct 2) outright and proves the uniform
-- Bombieri-Pila bound (conjunct 3) from Yomdin-Gromov parametrization (H1) and the uniform
-- Bezout intersection bound (H2).

namespace OMA.R_mo_333673_R1

open scoped BigOperators
open OMA.S_mo_333673

/-! ### Part 1: Real-variable determinant bound (Conjunct 2) -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {n m : ℕ} {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) (hm : m < n) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m f (Set.Ioo a b)) (Set.Ioo a b) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hopen.uniqueDiffOn
  have hd_within : DifferentiableWithinAt ℝ (iteratedDerivWithin m f (Set.Ioo a b))
      (Set.Ioo a b) x := hdiff x hx
  have hd_at : DifferentiableAt ℝ (iteratedDerivWithin m f (Set.Ioo a b)) x :=
    hd_within.differentiableAt (hopen.mem_nhds hx)
  have heq : iteratedDerivWithin m f (Set.Ioo a b) =ᶠ[nhds x] iteratedDeriv m f :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo a b, hopen.mem_nhds hx, fun y hy => iteratedDerivWithin_of_isOpen hopen hy⟩
  have hd_f : DifferentiableAt ℝ (iteratedDeriv m f) x := hd_at.congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd_f.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n m : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Ioo a b)) (hm : m ≤ n) :
    ContinuousOn (iteratedDeriv m f) (Set.Ioo a b) := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hc := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hopen.uniqueDiffOn
  exact hc.congr (fun y hy => (iteratedDerivWithin_of_isOpen hopen hy).symm)

private lemma hasDerivAt_det_updateCol {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (j : Fin s) (g g' : Fin s → ℝ → ℝ) (x : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (g' i x) x) :
    HasDerivAt (fun u => (M.updateCol j (fun i => g i u)).det)
      (M.updateCol j (fun i => g' i x)).det x := by
  have hfun : (fun u => (M.updateCol j (fun i => g i u)).det) =
      fun u => ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : ℝ) * (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g (σ j) u := by
    ext u
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ k : Fin s, (M.updateCol j (fun i => g i u)) (σ k) k =
        (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g (σ j) u := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Matrix.updateCol_ne hkj]
      · simp [Matrix.updateCol_self]
    rw [hprod, mul_assoc]
  have hval : (M.updateCol j (fun i => g' i x)).det =
      ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : ℝ) * (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g' (σ j) x := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ k : Fin s, (M.updateCol j (fun i => g' i x)) (σ k) k =
        (∏ k ∈ Finset.univ.erase j, M (σ k) k) * g' (σ j) x := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Matrix.updateCol_ne hkj]
      · simp [Matrix.updateCol_self]
    rw [hprod, mul_assoc]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  exact (hg (σ j)).const_mul _

private lemma det_column_mvt_pass {s : ℕ} {a b : ℝ} (k : ℕ) (hk : k + 1 ≤ s)
    (v : Fin s → Fin s → ℝ) (g g' : Fin s → ℝ → ℝ)
    (hdiff : ∀ i, ∀ x ∈ Set.Ioo a b, HasDerivAt (g i) (g' i x) x)
    (hcont : ∀ i, ContinuousOn (g i) (Set.Ioo a b))
    (t : Fin s → ℝ) (ht_mem : ∀ j : Fin s, k ≤ j.1 → t j ∈ Set.Ioo a b)
    (ht_mono : ∀ j₁ j₂ : Fin s, k ≤ j₁.1 → j₁ < j₂ → t j₁ < t j₂) :
    ∃ (c : ℝ) (t' : Fin s → ℝ),
      0 < c ∧ c ≤ (b - a) ^ (s - 1 - k) ∧
      (∀ j : Fin s, k + 1 ≤ j.1 → t' j ∈ Set.Ioo a b) ∧
      (∀ j₁ j₂ : Fin s, k + 1 ≤ j₁.1 → j₁ < j₂ → t' j₁ < t' j₂) ∧
      (Matrix.of fun i j : Fin s => if j.1 < k then v i j else g i (t j)).det =
        c * (Matrix.of fun i j : Fin s =>
          if j.1 < k then v i j
          else if j.1 = k then g i (t j)
          else g' i (t' j)).det := by
  suffices hstep : ∀ m : ℕ, k + 1 ≤ m → m ≤ s →
      ∃ (c : ℝ) (t' : Fin s → ℝ),
        0 < c ∧ c ≤ (b - a) ^ (s - m) ∧
        (∀ j : Fin s, m ≤ j.1 → t' j ∈ Set.Ioo (t ⟨j.1 - 1, by omega⟩) (t j)) ∧
        (Matrix.of fun i j : Fin s => if j.1 < k then v i j else g i (t j)).det =
          c * (Matrix.of fun i j : Fin s =>
            if j.1 < k then v i j
            else if j.1 < m then g i (t j)
            else g' i (t' j)).det by
    obtain ⟨c, t', hcpos, hcle, ht'_loc, hdet⟩ := hstep (k + 1) le_rfl hk
    refine ⟨c, t', hcpos, by rwa [show s - 1 - k = s - (k + 1) by omega], ?_, ?_, ?_⟩
    · intro j hj
      have hloc := ht'_loc j hj
      have hlo : a < t ⟨j.1 - 1, by omega⟩ := (ht_mem ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).1
      have hhi : t j < b := (ht_mem j (by omega)).2
      exact ⟨lt_trans hlo hloc.1, lt_trans hloc.2 hhi⟩
    · intro j₁ j₂ hj₁ hlt
      have h1 := ht'_loc j₁ hj₁
      have h2 := ht'_loc j₂ (by omega)
      have hmid : t j₁ ≤ t ⟨j₂.1 - 1, by omega⟩ := by
        by_cases heq : j₁.1 = j₂.1 - 1
        · have : j₁ = ⟨j₂.1 - 1, by omega⟩ := Fin.ext heq
          exact le_of_eq (congrArg t this)
        · exact le_of_lt (ht_mono j₁ ⟨j₂.1 - 1, by omega⟩ (by omega)
            (Fin.mk_lt_mk.mpr (by omega)))
      exact lt_of_lt_of_le h1.2 (le_trans hmid (le_of_lt h2.1))
    · rw [hdet]
      congr 2
      ext i j
      simp only [Matrix.of_apply]
      by_cases h1 : j.1 < k
      · simp [h1]
      · by_cases h2 : j.1 = k
        · have h3 : j.1 < k + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ j.1 < k + 1 := by omega
          simp [h1, h2, h3]
  intro m hm_lo hm_hi
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m + r = s := ⟨s - m, by omega⟩
  induction r generalizing m with
  | zero =>
    have hms : m = s := by omega
    refine ⟨1, t, by norm_num, by simp [hms], ?_, ?_⟩
    · intro j hj; omega
    · simp only [one_mul]
      congr 1; ext i j
      have hj : j.1 < m := by omega
      simp [hj]
  | succ r ih =>
    have hm1_hi : m + 1 ≤ s := by omega
    obtain ⟨c₁, t₁, hc₁pos, hc₁le, ht₁_loc, hdet₁⟩ := ih (m + 1) (by omega) hm1_hi (by omega)
    let jm : Fin s := ⟨m, by omega⟩
    let jprev : Fin s := ⟨m - 1, by omega⟩
    let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j : Fin s =>
      if j.1 < k then v i j
      else if j.1 < m + 1 then g i (t j)
      else g' i (t₁ j)
    let F : ℝ → ℝ := fun u => (M.updateCol jm (fun i => g i u)).det
    have hlt_t : t jprev < t jm :=
      ht_mono jprev jm (by dsimp [jprev]; omega) (Fin.mk_lt_mk.mpr (by omega))
    have hsub : Set.Icc (t jprev) (t jm) ⊆ Set.Ioo a b := by
      intro x hx
      exact ⟨lt_of_lt_of_le (ht_mem jprev (by dsimp [jprev]; omega)).1 hx.1,
             lt_of_le_of_lt hx.2 (ht_mem jm (by dsimp [jm]; omega)).2⟩
    have hF_deriv : ∀ x ∈ Set.Ioo (t jprev) (t jm),
        HasDerivAt F (M.updateCol jm (fun i => g' i x)).det x := by
      intro x hx
      exact hasDerivAt_det_updateCol M jm g g' x fun i =>
        hdiff i x (hsub (Set.Ioo_subset_Icc_self hx))
    have hF_cont : ContinuousOn F (Set.Icc (t jprev) (t jm)) := by
      have hfun : F = fun u => ∑ σ : Equiv.Perm (Fin s),
          (Equiv.Perm.sign σ : ℝ) * (∏ l ∈ Finset.univ.erase jm, M (σ l) l) * g (σ jm) u := by
        ext u
        simp only [F]
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        have hprod : ∏ l : Fin s, (M.updateCol jm (fun i => g i u)) (σ l) l =
            (∏ l ∈ Finset.univ.erase jm, M (σ l) l) * g (σ jm) u := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jm), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun l hl => ?_
            simp [Matrix.updateCol_ne (Finset.mem_erase.mp hl).1]
          · simp [Matrix.updateCol_self]
        rw [hprod, mul_assoc]
      rw [hfun]
      refine continuousOn_finsetSum _ fun σ _ => ?_
      exact ContinuousOn.mul continuousOn_const ((hcont (σ jm)).mono hsub)
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_hasDerivAt_eq_slope F
      (fun x => (M.updateCol jm (fun i => g' i x)).det) hlt_t hF_cont hF_deriv
    have hF_prev : F (t jprev) = 0 := by
      apply Matrix.det_zero_of_column_eq (i := jprev) (j := jm)
      · intro heq
        have : jprev.1 = jm.1 := congrArg Fin.val heq
        dsimp [jprev, jm] at this
        omega
      · intro i
        have hne : jprev ≠ jm := fun heq => by
          have : jprev.1 = jm.1 := congrArg Fin.val heq; dsimp [jprev, jm] at this; omega
        simp only [Matrix.updateCol_ne hne, Matrix.updateCol_self, M, Matrix.of_apply]
        have h1 : ¬ jprev.1 < k := by dsimp [jprev]; omega
        have h2 : jprev.1 < m + 1 := by dsimp [jprev]; omega
        simp [h1, h2]
    have hF_curr : F (t jm) = M.det := by
      simp only [F]
      congr 1; ext i j
      by_cases hj : j = jm
      · subst hj
        simp only [Matrix.updateCol_self, M, Matrix.of_apply]
        have h1 : ¬ jm.1 < k := by dsimp [jm]; omega
        have h2 : jm.1 < m + 1 := by dsimp [jm]; omega
        simp [h1, h2]
      · simp [Matrix.updateCol_ne hj]
    have hM_eq : M.det = (t jm - t jprev) * (M.updateCol jm (fun i => g' i y)).det := by
      have hpos : t jm - t jprev ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt_t)
      rw [← hF_curr]
      have := hy_eq
      rw [hF_prev, sub_zero] at this
      field_simp [hpos] at this ⊢
      linarith
    let t₂ : Fin s → ℝ := Function.update t₁ jm y
    refine ⟨c₁ * (t jm - t jprev), t₂, mul_pos hc₁pos (sub_pos.mpr hlt_t), ?_, ?_, ?_⟩
    · have hdiff_le : t jm - t jprev ≤ b - a := by
        have hlo := (ht_mem jprev (by dsimp [jprev]; omega)).1
        have hhi := (ht_mem jm (by dsimp [jm]; omega)).2
        linarith
      have hba_nonneg : 0 ≤ b - a := le_of_lt (sub_pos.mpr (lt_trans (ht_mem jprev (by dsimp [jprev]; omega)).1
        (ht_mem jprev (by dsimp [jprev]; omega)).2))
      have hexp : s - m = (s - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      exact mul_le_mul hc₁le hdiff_le (le_of_lt (sub_pos.mpr hlt_t)) (pow_nonneg hba_nonneg _)
    · intro j hj
      by_cases hjm : j = jm
      · subst hjm
        simpa [t₂, Function.update_self] using hy_mem
      · have hj' : m + 1 ≤ j.1 := by
          have : j.1 ≠ m := fun h => hjm (Fin.ext h)
          omega
        simpa [t₂, Function.update_of_ne hjm] using ht₁_loc j hj'
    · rw [hdet₁]
      change c₁ * M.det = _
      rw [hM_eq, ← mul_assoc]
      congr 2
      ext i j
      by_cases hjm : j = jm
      · subst hjm
        simp only [Matrix.updateCol_self, Matrix.of_apply, t₂, Function.update_self]
        have h1 : ¬ jm.1 < k := by dsimp [jm]; omega
        have h2 : ¬ jm.1 < m := by dsimp [jm]; omega
        simp [h1, h2]
      · simp only [Matrix.updateCol_ne hjm, M, Matrix.of_apply, t₂, Function.update_of_ne hjm]
        have hne : j.1 ≠ m := fun h => hjm (Fin.ext h)
        by_cases hlt : j.1 < k
        · simp [hlt]
        · by_cases hltm : j.1 < m
          · have hltm1 : j.1 < m + 1 := by omega
            simp [hlt, hltm, hltm1]
          · have hltm1 : ¬ j.1 < m + 1 := by omega
            simp [hlt, hltm, hltm1]

private lemma det_mvt_reduction {s : ℕ} {a b : ℝ} (hab : a < b)
    (f : Fin s → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ (s - 1 : ℕ) (f i) (Set.Ioo a b))
    (t : Fin s → ℝ) (ht_mem : ∀ j, t j ∈ Set.Ioo a b) (ht_mono : StrictMono t) :
    ∀ k : ℕ, k ≤ s →
      ∃ (c : ℝ) (u : Fin s → ℝ) (ξ : Fin s → ℝ),
        0 < c ∧ c ≤ (b - a) ^ (k * (2 * s - k - 1) / 2) ∧
        (∀ j : Fin s, j.1 < k → ξ j ∈ Set.Ioo a b) ∧
        (∀ j : Fin s, k ≤ j.1 → u j ∈ Set.Ioo a b) ∧
        (∀ j₁ j₂ : Fin s, k ≤ j₁.1 → j₁ < j₂ → u j₁ < u j₂) ∧
        (Matrix.of fun i j : Fin s => f i (t j)).det =
          c * (Matrix.of fun i j : Fin s =>
            if j.1 < k then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv k (f i) (u j)).det := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, t, t, by norm_num, by simp, ?_, ?_, ?_, ?_⟩
    · intro j hj; omega
    · intro j _; exact ht_mem j
    · intro j₁ j₂ _ hlt; exact ht_mono hlt
    · simp [iteratedDeriv_zero]
  | succ k ih =>
    intro hk1
    obtain ⟨c₀, u₀, ξ₀, hc₀pos, hc₀le, hξ₀, hu₀_mem, hu₀_mono, hdet₀⟩ := ih (by omega)
    by_cases hks : k + 1 = s
    · let ξ₁ : Fin s → ℝ := fun j => if j.1 < k then ξ₀ j else u₀ j
      have hexp : (k + 1) * (2 * s - (k + 1) - 1) / 2 = k * (2 * s - k - 1) / 2 := by
        subst hks
        have : 2 * (k + 1) - (k + 1) - 1 = k := by omega
        have : 2 * (k + 1) - k - 1 = k + 1 := by omega
        rw [‹2 * (k + 1) - (k + 1) - 1 = k›, ‹2 * (k + 1) - k - 1 = k + 1›, mul_comm]
      refine ⟨c₀, u₀, ξ₁, hc₀pos, by rwa [hexp], ?_, ?_, ?_, ?_⟩
      · intro j hj
        simp only [ξ₁]
        split_ifs with hlt
        · exact hξ₀ j hlt
        · exact hu₀_mem j (by omega)
      · intro j hj; omega
      · intro j₁ _ hj₁ _; omega
      · rw [hdet₀]
        congr 2; ext i j
        have hlt1 : j.1 < k + 1 := by omega
        simp only [Matrix.of_apply, ξ₁]
        by_cases hlt : j.1 < k
        · simp [hlt, hlt1]
        · have heq : j.1 = k := by omega
          simp [hlt, hlt1, heq]
    · have hk_lt : k < s - 1 := by omega
      have hdiff' : ∀ i, ∀ x ∈ Set.Ioo a b,
          HasDerivAt (iteratedDeriv k (f i)) (iteratedDeriv (k + 1) (f i) x) x :=
        fun i x hx => hasDerivAt_iteratedDeriv_of_contDiffOn (hf i) hx hk_lt
      have hcont' : ∀ i, ContinuousOn (iteratedDeriv k (f i)) (Set.Ioo a b) :=
        fun i => continuousOn_iteratedDeriv_of_contDiffOn (hf i) (by omega)
      obtain ⟨c₁, u₁, hc₁pos, hc₁le, hu₁_mem, hu₁_mono, hdet₁⟩ :=
        det_column_mvt_pass (a := a) (b := b) k hk1
          (fun i j => iteratedDeriv j.1 (f i) (ξ₀ j))
          (fun i => iteratedDeriv k (f i))
          (fun i => iteratedDeriv (k + 1) (f i))
          hdiff' hcont' u₀ hu₀_mem hu₀_mono
      let ξ₁ : Fin s → ℝ := fun j => if j.1 < k then ξ₀ j else u₀ j
      have hexp : (k + 1) * (2 * s - (k + 1) - 1) / 2 =
          k * (2 * s - k - 1) / 2 + (s - 1 - k) := by
        have h1 : 2 ∣ k * (2 * s - k - 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (2 * s - (m + m) - 1), by ring⟩
          · have h2 : 2 * s - (2 * m + 1) - 1 = 2 * (s - m - 1) := by omega
            rw [h2]
            exact ⟨(2 * m + 1) * (s - m - 1), by ring⟩
        have h2 : 2 ∣ (k + 1) * (2 * s - (k + 1) - 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; exact ⟨m * (2 * s - (m + m) - 1), by ring⟩
          · rw [hm]
            have h3 : 2 * s - (2 * m + 1) - 1 = 2 * (s - m - 1) := by omega
            rw [h3]
            exact ⟨(2 * m + 1) * (s - m - 1), by ring⟩
        have hlin : (k + 1) * (2 * s - (k + 1) - 1) = k * (2 * s - k - 1) + 2 * (s - 1 - k) := by
          have h1' : k + 1 ≤ 2 * s := by omega
          have h2' : 1 ≤ 2 * s - (k + 1) := by omega
          have h3' : k ≤ 2 * s := by omega
          have h4' : 1 ≤ 2 * s - k := by omega
          have h5' : 1 ≤ s := by omega
          have h6' : k ≤ s - 1 := by omega
          zify [h1', h2', h3', h4', h5', h6']
          ring
        obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, ha₂⟩ := h2
        omega
      refine ⟨c₀ * c₁, u₁, ξ₁, mul_pos hc₀pos hc₁pos, ?_, ?_, hu₁_mem, hu₁_mono, ?_⟩
      · rw [hexp, pow_add]
        exact mul_le_mul hc₀le hc₁le (le_of_lt hc₁pos) (pow_nonneg (sub_nonneg.mpr (le_of_lt hab)) _)
      · intro j hj
        simp only [ξ₁]
        split_ifs with hlt
        · exact hξ₀ j hlt
        · exact hu₀_mem j (by omega)
      · rw [hdet₀, hdet₁, ← mul_assoc]
        congr 2; ext i j
        simp only [Matrix.of_apply, ξ₁]
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : j.1 = k
          · have h3 : j.1 < k + 1 := by omega
            simp [h1, h2, h3]
          · have h3 : ¬ j.1 < k + 1 := by omega
            simp [h1, h2, h3]

private lemma det_le_factorial_of_abs_le_one {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (s.factorial : ℝ) := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin s), Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin s), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
    _ = (s.factorial : ℝ) := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma conjunct2_det_bound :
    ∀ (s : ℕ) (a b : ℝ) (f : Fin s → ℝ → ℝ) (t : Fin s → ℝ),
      a < b → (∀ i, t i ∈ Set.Ioo a b) →
      (∀ i, ContDiffOn ℝ (s - 1 : ℕ) (f i) (Set.Ioo a b) ∧
        ∀ j < s, ∀ x ∈ Set.Ioo a b, |iteratedDeriv j (f i) x| ≤ 1) →
      |Matrix.det (fun i j : Fin s => f i (t j))| ≤
        (s.factorial : ℝ) * (b - a) ^ (s * (s - 1) / 2) := by
  intro s a b f t hab ht hf
  by_cases hinj : Function.Injective t
  · let σ : Equiv.Perm (Fin s) := Tuple.sort t
    have hmono : Monotone (t ∘ σ) := Tuple.monotone_sort t
    have hsmono : StrictMono (t ∘ σ) := hmono.strictMono_of_injective (hinj.comp σ.injective)
    have hperm : |(Matrix.of fun i j : Fin s => f i (t j)).det| =
        |(Matrix.of fun i j : Fin s => f i (t (σ j))).det| := by
      have h := Matrix.det_permute' σ (Matrix.of fun i j : Fin s => f i (t j))
      have hsub : ((Matrix.of fun i j : Fin s => f i (t j)).submatrix id σ) =
          Matrix.of fun i j : Fin s => f i (t (σ j)) := rfl
      rw [hsub] at h
      rw [h, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hsign, one_mul]
    change |(Matrix.of fun i j : Fin s => f i (t j)).det| ≤ _
    rw [hperm]
    obtain ⟨c, u, ξ, hcpos, hcle, hξ, _, _, hdet⟩ :=
      det_mvt_reduction hab f (fun i => (hf i).1) (t ∘ σ) (fun j => ht (σ j)) hsmono s le_rfl
    have hexp : s * (2 * s - s - 1) / 2 = s * (s - 1) / 2 := by
      have : 2 * s - s - 1 = s - 1 := by omega
      rw [this]
    rw [hexp] at hcle
    dsimp only [Function.comp_apply] at hdet
    rw [hdet, abs_mul, abs_of_pos hcpos]
    have hM : ∀ i j : Fin s,
        |(Matrix.of fun i j : Fin s =>
            if j.1 < s then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv s (f i) (u j)) i j| ≤ 1 := by
      intro i j
      simp only [Matrix.of_apply, j.2, ↓reduceIte]
      exact (hf i).2 j.1 j.2 (ξ j) (hξ j j.2)
    have hdetle := det_le_factorial_of_abs_le_one _ hM
    calc
      c * |(Matrix.of fun i j : Fin s =>
            if j.1 < s then iteratedDeriv j.1 (f i) (ξ j)
            else iteratedDeriv s (f i) (u j)).det|
        ≤ c * (s.factorial : ℝ) := mul_le_mul_of_nonneg_left hdetle (le_of_lt hcpos)
      _ ≤ (b - a) ^ (s * (s - 1) / 2) * (s.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg _)
      _ = (s.factorial : ℝ) * (b - a) ^ (s * (s - 1) / 2) := mul_comm _ _
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨j₁, j₂, heq, hne⟩ := hinj
    have hzero : Matrix.det (fun i j : Fin s => f i (t j)) = 0 :=
      Matrix.det_zero_of_column_eq hne fun i => by simp [heq]
    rw [hzero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (le_of_lt hab)) _)

/-! ### Part 2: Uniform Bombieri-Pila bound from H1 and H2 (Conjunct 3) -/

private lemma iteratedDeriv_monomial_bound {r i j : ℕ} {φ : ℝ → Point}
    (hφ : ContDiffOn ℝ (r : ℕ) φ (Set.Ioo (0 : ℝ) 1))
    (hφb : ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
      |iteratedDeriv m (fun u => φ u a) t| ≤ 1) :
    ContDiffOn ℝ (r : ℕ) (fun u => φ u 0 ^ i * φ u 1 ^ j) (Set.Ioo (0 : ℝ) 1) ∧
    ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |iteratedDeriv m (fun u => φ u 0 ^ i * φ u 1 ^ j) t| ≤ ((i + j + 2 : ℕ) : ℝ) ^ m := by
  have hcoord : ∀ a : Fin 2, ContDiffOn ℝ (r : ℕ) (fun u => φ u a) (Set.Ioo 0 1) := fun a =>
    contDiffOn_pi.mp hφ a
  have hpow : ∀ (a : Fin 2) (n : ℕ),
      ContDiffOn ℝ (r : ℕ) (fun u => φ u a ^ n) (Set.Ioo 0 1) ∧
      ∀ m ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |iteratedDeriv m (fun u => φ u a ^ n) t| ≤ ((n : ℝ) + 1) ^ m := by
    intro a n
    induction n with
    | zero =>
      refine ⟨contDiffOn_const, fun m _ t _ => ?_⟩
      cases m with
      | zero => simp [iteratedDeriv_zero]
      | succ m =>
        have hzero : iteratedDeriv (m + 1) (fun _ : ℝ => (1 : ℝ)) t = 0 := by
          have : ∀ k : ℕ, iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
            intro k
            induction k with
            | zero => ext y; simp [iteratedDeriv_succ, iteratedDeriv_zero]
            | succ k ihk => rw [iteratedDeriv_succ, ihk]; ext y; simp
          exact congrFun (this m) t
        simp only [pow_zero]
        rw [hzero, abs_zero]
        positivity
    | succ n ih =>
      have hcd : ContDiffOn ℝ (r : ℕ) (fun u => φ u a ^ (n + 1)) (Set.Ioo 0 1) := by
        have : (fun u => φ u a ^ (n + 1)) = (fun u => φ u a ^ n * φ u a) := by
          ext u; rw [pow_succ]
        rw [this]
        exact ih.1.mul (hcoord a)
      refine ⟨hcd, fun m hm t ht => ?_⟩
      have hmul_fn : (fun u => φ u a ^ (n + 1)) = (fun u => φ u a ^ n) * (fun u => φ u a) := by
        ext u; simp [pow_succ]
      rw [hmul_fn]
      have h1at : ContDiffAt ℝ (m : ℕ) (fun u => φ u a ^ n) t :=
        (ih.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
      have h2at : ContDiffAt ℝ (m : ℕ) (fun u => φ u a) t :=
        ((hcoord a).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
      rw [iteratedDeriv_mul h1at h2at]
      calc
        |∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * iteratedDeriv l (fun u => φ u a ^ n) t *
            iteratedDeriv (m - l) (fun u => φ u a) t|
          ≤ ∑ l ∈ Finset.range (m + 1), |↑(m.choose l) * iteratedDeriv l (fun u => φ u a ^ n) t *
              iteratedDeriv (m - l) (fun u => φ u a) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * ((n : ℝ) + 1) ^ l * 1 ^ (m - l) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), one_pow, mul_one]
            have h1 := ih.2 l (le_trans hlm hm) t ht
            have h2 := hφb (m - l) (by omega) t ht a
            calc
              (m.choose l : ℝ) * |iteratedDeriv l (fun u => φ u a ^ n) t| *
                  |iteratedDeriv (m - l) (fun u => φ u a) t|
                ≤ (m.choose l : ℝ) * ((n : ℝ) + 1) ^ l * 1 := by gcongr
              _ = (m.choose l : ℝ) * ((n : ℝ) + 1) ^ l := mul_one _
        _ = ((n : ℝ) + 1 + 1) ^ m := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
        _ = (((n + 1 : ℕ) : ℝ) + 1) ^ m := by push_cast; ring
  have h1 := hpow 0 i
  have h2 := hpow 1 j
  refine ⟨h1.1.mul h2.1, fun m hm t ht => ?_⟩
  have hmul_fn : (fun u => φ u 0 ^ i * φ u 1 ^ j) =
      (fun u => φ u 0 ^ i) * (fun u => φ u 1 ^ j) := rfl
  rw [hmul_fn]
  have h1at : ContDiffAt ℝ (m : ℕ) (fun u => φ u 0 ^ i) t :=
    (h1.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
  have h2at : ContDiffAt ℝ (m : ℕ) (fun u => φ u 1 ^ j) t :=
    (h2.1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hm)
  rw [iteratedDeriv_mul h1at h2at]
  calc
    |∑ l ∈ Finset.range (m + 1), ↑(m.choose l) * iteratedDeriv l (fun u => φ u 0 ^ i) t *
        iteratedDeriv (m - l) (fun u => φ u 1 ^ j) t|
      ≤ ∑ l ∈ Finset.range (m + 1), |↑(m.choose l) * iteratedDeriv l (fun u => φ u 0 ^ i) t *
          iteratedDeriv (m - l) (fun u => φ u 1 ^ j) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (m + 1),
          ↑(m.choose l) * ((i : ℝ) + 1) ^ l * ((j : ℝ) + 1) ^ (m - l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hb1 := h1.2 l (le_trans hlm hm) t ht
        have hb2 := h2.2 (m - l) (by omega) t ht
        gcongr
    _ = (((i : ℝ) + 1) + ((j : ℝ) + 1)) ^ m := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ (((i + j + 2 : ℕ) : ℝ)) ^ m := by push_cast; apply le_of_eq; ring
    _ = ((i + j + 2 : ℕ) : ℝ) ^ m := rfl

-- Let's adjust the bound in iteratedDeriv_monomial_bound to (i + j + 2)^m above;
-- we will clean out the unused iteratedDeriv_pow_bound before writing final file.

private lemma deglex_not_dvd {q g : PlanePolynomial} {α β : ℕ}
    (hq_supp : (Finsupp.equivFunOnFinite.symm ![α, β]) ∈ q.support)
    (hq_max : ∀ m ∈ q.support,
      m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α))
    (hg_ne : g ≠ 0)
    (hg_supp : ∀ m ∈ g.support, ¬ (α ≤ m 0 ∧ β ≤ m 1)) :
    ¬ (q ∣ g) := by
  rintro ⟨h, rfl⟩
  have hh_ne : h ≠ 0 := by
    intro hh; simp [hh] at hg_ne
  have hsupp_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh_ne
  let d_h := h.support.sup (fun m => m 0 + m 1)
  have hex_deg : ∃ m ∈ h.support, m 0 + m 1 = d_h := by
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup h.support hsupp_ne (fun m => m 0 + m 1)
    exact ⟨m, hm, heq.symm⟩
  let top_h := h.support.filter (fun m => m 0 + m 1 = d_h)
  have htop_ne : top_h.Nonempty := by
    obtain ⟨m, hm, heq⟩ := hex_deg
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, heq⟩⟩
  obtain ⟨n₀, hn₀_top, hn₀_max⟩ := Finset.exists_mem_eq_sup top_h htop_ne (fun m => m 0)
  have hn₀_supp : n₀ ∈ h.support := (Finset.mem_filter.mp hn₀_top).1
  have hn₀_deg : n₀ 0 + n₀ 1 = d_h := (Finset.mem_filter.mp hn₀_top).2
  let m₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![α, β]
  have hm₀0 : m₀ 0 = α := rfl
  have hm₀1 : m₀ 1 = β := rfl
  have hcoeff : MvPolynomial.coeff (m₀ + n₀) (q * h) = q.coeff m₀ * h.coeff n₀ := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m₀, n₀)]
    · intro p hp hpne
      by_cases hmq : p.1 ∈ q.support
      · by_cases hnh : p.2 ∈ h.support
        · have hsum : p.1 + p.2 = m₀ + n₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hsum0 : p.1 0 + p.2 0 = α + n₀ 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
            simpa [Finsupp.add_apply, hm₀0] using this
          have hsum1 : p.1 1 + p.2 1 = β + n₀ 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
            simpa [Finsupp.add_apply, hm₀1] using this
          have hp1_le : p.1 0 + p.1 1 ≤ α + β := by
            rcases hq_max p.1 hmq with hlt | ⟨heq, _⟩ <;> omega
          have hp2_le : p.2 0 + p.2 1 ≤ d_h :=
            Finset.le_sup (f := fun m => m 0 + m 1) hnh
          have hp1_eq : p.1 0 + p.1 1 = α + β := by omega
          have hp2_eq : p.2 0 + p.2 1 = d_h := by omega
          have hp1_0 : p.1 0 ≤ α := by
            rcases hq_max p.1 hmq with hlt | ⟨_, hle⟩ <;> omega
          have hp2_0 : p.2 0 ≤ n₀ 0 := by
            have hp2_top : p.2 ∈ top_h := Finset.mem_filter.mpr ⟨hnh, hp2_eq⟩
            have hle := Finset.le_sup (f := fun m => m 0) hp2_top
            omega
          have hp1_0_eq : p.1 0 = α := by omega
          have hp2_0_eq : p.2 0 = n₀ 0 := by omega
          have hp1_1_eq : p.1 1 = β := by omega
          have hp2_1_eq : p.2 1 = n₀ 1 := by omega
          have hp1_eq_m0 : p.1 = m₀ := by
            ext i; fin_cases i
            · simp [hm₀0, hp1_0_eq]
            · simp [hm₀1, hp1_1_eq]
          have hp2_eq_n0 : p.2 = n₀ := by
            ext i; fin_cases i
            · exact hp2_0_eq
            · exact hp2_1_eq
          exact absurd (Prod.ext hp1_eq_m0 hp2_eq_n0) hpne
        · simp [MvPolynomial.notMem_support_iff.mp hnh]
      · simp [MvPolynomial.notMem_support_iff.mp hmq]
    · intro hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
      exact (hnot rfl).elim
  have hmem_prod : m₀ + n₀ ∈ (q * h).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hq_supp)
      (MvPolynomial.mem_support_iff.mp hn₀_supp)
  have hbad := hg_supp (m₀ + n₀) hmem_prod
  apply hbad
  simp [Finsupp.add_apply, hm₀0, hm₀1]

private lemma exists_deglex_max {q : PlanePolynomial} (hq : q ≠ 0) :
    ∃ α β : ℕ, α + β = q.totalDegree ∧
      (Finsupp.equivFunOnFinite.symm ![α, β]) ∈ q.support ∧
      ∀ m ∈ q.support, m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α) := by
  have hsupp_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  have hdeg_eq : q.totalDegree = q.support.sup (fun m => m 0 + m 1) := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_congr rfl fun m _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  obtain ⟨m₁, hm₁_supp, hm₁_deg⟩ :=
    Finset.exists_mem_eq_sup q.support hsupp_ne (fun m => m 0 + m 1)
  let top_q := q.support.filter (fun m => m 0 + m 1 = q.totalDegree)
  have htop_ne : top_q.Nonempty :=
    ⟨m₁, Finset.mem_filter.mpr ⟨hm₁_supp, by rw [hdeg_eq, ← hm₁_deg]⟩⟩
  obtain ⟨m₀, hm₀_top, hm₀_max⟩ := Finset.exists_mem_eq_sup top_q htop_ne (fun m => m 0)
  have hm₀_supp : m₀ ∈ q.support := (Finset.mem_filter.mp hm₀_top).1
  have hm₀_deg : m₀ 0 + m₀ 1 = q.totalDegree := (Finset.mem_filter.mp hm₀_top).2
  have hm₀_eq : Finsupp.equivFunOnFinite.symm ![m₀ 0, m₀ 1] = m₀ := by
    ext i; fin_cases i <;> rfl
  refine ⟨m₀ 0, m₀ 1, hm₀_deg, by rwa [hm₀_eq], fun m hm => ?_⟩
  have hle : m 0 + m 1 ≤ q.totalDegree := by
    rw [hdeg_eq]; exact Finset.le_sup (f := fun x => x 0 + x 1) hm
  by_cases heq : m 0 + m 1 = q.totalDegree
  · right
    refine ⟨by omega, ?_⟩
    have hm_top : m ∈ top_q := Finset.mem_filter.mpr ⟨hm, heq⟩
    have := Finset.le_sup (f := fun x => x 0) hm_top
    omega
  · left; omega

private lemma tri_card (m : ℕ) :
    2 * (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
      (fun p => p.1 + p.2 ≤ m)).card = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let S := fun n => ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => p.1 + p.2 ≤ n)
    let D := (Finset.range (m + 2)).image (fun i => (i, m + 1 - i))
    have hdisj : Disjoint (S m) D := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
      have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    have hunion : S (m + 1) = S m ∪ D := by
      ext ⟨a, b⟩
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b ≤ m
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, by omega, by ext <;> dsimp <;> omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : a = i := congrArg Prod.fst heq.symm
          have h2 : b = m + 1 - i := congrArg Prod.snd heq.symm
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hDcard : D.card = m + 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h; exact congrArg Prod.fst h
    change 2 * (S (m + 1)).card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, hDcard]
    change 2 * ((S m).card + (m + 2)) = (m + 1 + 1) * (m + 1 + 2)
    have : 2 * (S m).card = (m + 1) * (m + 2) := ih
    linarith

private lemma tri_deg_sum (m : ℕ) :
    3 * ∑ p ∈ ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
      (fun p => p.1 + p.2 ≤ m), (p.1 + p.2) = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let S := fun n => ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => p.1 + p.2 ≤ n)
    let D := (Finset.range (m + 2)).image (fun i => (i, m + 1 - i))
    have hdisj : Disjoint (S m) D := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
      have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    have hunion : S (m + 1) = S m ∪ D := by
      ext ⟨a, b⟩
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b ≤ m
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, by omega, by ext <;> dsimp <;> omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : a = i := congrArg Prod.fst heq.symm
          have h2 : b = m + 1 - i := congrArg Prod.snd heq.symm
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hDsum : ∑ p ∈ D, (p.1 + p.2) = (m + 2) * (m + 1) := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => congrArg Prod.fst h)]
      calc
        ∑ i ∈ Finset.range (m + 2), (i + (m + 1 - i))
          = ∑ _i ∈ Finset.range (m + 2), (m + 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            omega
        _ = (m + 2) * (m + 1) := by simp
    change 3 * ∑ p ∈ S (m + 1), (p.1 + p.2) = _
    rw [hunion, Finset.sum_union hdisj, hDsum, mul_add]
    have hih : 3 * ∑ p ∈ S m, (p.1 + p.2) = m * (m + 1) * (m + 2) := ih
    rw [hih]; ring

private lemma mon_basis_stats (d m α β : ℕ) (hαβ : α + β = d) :
    let k := d + m
    let E := (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
      (fun p => p.1 + p.2 ≤ k ∧ ¬ (α ≤ p.1 ∧ β ≤ p.2)))
    2 * E.card = d * (2 * m + d + 3) ∧
    6 * (∑ p ∈ E, (p.1 + p.2)) + 3 * d * (m + 1) * (m + 2) + 2 * m * (m + 1) * (m + 2) =
      2 * (d + m) * (d + m + 1) * (d + m + 2) := by
  intro k E
  let Tk := ((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun p => p.1 + p.2 ≤ k)
  let Tm := ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
    (fun p => p.1 + p.2 ≤ m)
  let U := Tm.image (fun p => (α + p.1, β + p.2))
  have hinj : Function.Injective (fun p : ℕ × ℕ => (α + p.1, β + p.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    ext
    · have := congrArg Prod.fst h; dsimp at this; omega
    · have := congrArg Prod.snd h; dsimp at this; omega
  have hdisj : Disjoint E U := by
    rw [Finset.disjoint_left]
    intro p hpE hpU
    have h1 := (Finset.mem_filter.mp hpE).2.2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hpU
    exact h1 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hunion : Tk = E ∪ U := by
    ext ⟨a, b⟩
    simp only [Tk, E, U, Tm, Finset.mem_union, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      by_cases h : α ≤ a ∧ β ≤ b
      · right
        exact ⟨(a - α, b - β), ⟨⟨by omega, by omega⟩, by omega⟩,
          by ext <;> dsimp <;> omega⟩
      · left; exact ⟨⟨ha, hb⟩, hab, h⟩
    · rintro (⟨⟨ha, hb⟩, hab, _⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, heq⟩)
      · exact ⟨⟨ha, hb⟩, hab⟩
      · have h1 : a = α + u := congrArg Prod.fst heq.symm
        have h2 : b = β + v := congrArg Prod.snd heq.symm
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hcard_Tk : 2 * Tk.card = (k + 1) * (k + 2) := tri_card k
  have hcard_Tm : 2 * Tm.card = (m + 1) * (m + 2) := tri_card m
  have hcard_U : U.card = Tm.card := Finset.card_image_of_injective Tm hinj
  have hcard_eq : Tk.card = E.card + Tm.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_U]
  have hsum_Tk : 3 * ∑ p ∈ Tk, (p.1 + p.2) = k * (k + 1) * (k + 2) := tri_deg_sum k
  have hsum_Tm : 3 * ∑ p ∈ Tm, (p.1 + p.2) = m * (m + 1) * (m + 2) := tri_deg_sum m
  have hsum_U : ∑ p ∈ U, (p.1 + p.2) = d * Tm.card + ∑ p ∈ Tm, (p.1 + p.2) := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    calc
      ∑ p ∈ Tm, ((α + p.1) + (β + p.2))
        = ∑ p ∈ Tm, (d + (p.1 + p.2)) := by
          refine Finset.sum_congr rfl fun p _ => by omega
      _ = ∑ _p ∈ Tm, d + ∑ p ∈ Tm, (p.1 + p.2) := Finset.sum_add_distrib
      _ = d * Tm.card + ∑ p ∈ Tm, (p.1 + p.2) := by simp [mul_comm]
  have hsum_eq : ∑ p ∈ Tk, (p.1 + p.2) = (∑ p ∈ E, (p.1 + p.2)) + ∑ p ∈ U, (p.1 + p.2) := by
    rw [hunion, Finset.sum_union hdisj]
  constructor
  · have h1 : 2 * Tk.card = 2 * E.card + 2 * Tm.card := by omega
    rw [hcard_Tk, hcard_Tm] at h1
    have h2 : (k + 1) * (k + 2) = d * (2 * m + d + 3) + (m + 1) * (m + 2) := by
      change (d + m + 1) * (d + m + 2) = _; ring
    omega
  · have h1 : 6 * ∑ p ∈ Tk, (p.1 + p.2) =
        6 * (∑ p ∈ E, (p.1 + p.2)) + 3 * d * (2 * Tm.card) + 2 * (3 * ∑ p ∈ Tm, (p.1 + p.2)) := by
      rw [hsum_eq, hsum_U]; ring
    have h2 : 6 * ∑ p ∈ Tk, (p.1 + p.2) = 2 * (3 * ∑ p ∈ Tk, (p.1 + p.2)) := by ring
    rw [h2, hsum_Tk, hcard_Tm, hsum_Tm] at h1
    have h3 : 2 * (k * (k + 1) * (k + 2)) = 2 * (d + m) * (d + m + 1) * (d + m + 2) := by
      change 2 * ((d + m) * (d + m + 1) * (d + m + 2)) = _; ring
    linarith only [h1, h3]

private lemma exists_good_degree (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∀ s D : ℕ,
        2 * s = d * (2 * m + d + 3) →
        6 * D + 3 * d * (m + 1) * (m + 2) + 2 * m * (m + 1) * (m + 2) =
          2 * (d + m) * (d + m + 1) * (d + m + 2) →
        2 ≤ s ∧ 1 ≤ s * (s - 1) / 2 ∧
        (D : ℝ) / ((s * (s - 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ)⁻¹ + ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) + 4 / ε + 1)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
    exact_mod_cast this
  refine ⟨m, hm_pos, fun s D hs hD => ?_⟩
  have hs2 : 2 ≤ s := by
    have : 4 ≤ d * (2 * m + d + 3) := Nat.mul_le_mul hd (by omega : 4 ≤ 2 * m + d + 3)
    omega
  have hS2_pos : 1 ≤ s * (s - 1) / 2 := by
    have : 2 ≤ s * (s - 1) := Nat.mul_le_mul hs2 (by omega : 1 ≤ s - 1)
    omega
  refine ⟨hs2, hS2_pos, ?_⟩
  have hS2_even : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) * (t + t - 1) = 2 * (t * (t + t - 1)) := by ring
      omega
    · have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
        have hsub : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub]; ring
      omega
  have hS2_pos_r : (0 : ℝ) < ((s * (s - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hS2_pos
  rw [div_le_iff₀ hS2_pos_r]
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_r : (2 : ℝ) * (s : ℝ) = (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) := by exact_mod_cast hs
  have hD_r : (6 : ℝ) * (D : ℝ) + 3 * (d : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) +
      2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) =
      2 * ((d : ℝ) + (m : ℝ)) * ((d : ℝ) + (m : ℝ) + 1) * ((d : ℝ) + (m : ℝ) + 2) := by
    exact_mod_cast hD
  have hS2_r : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    have : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast hS2_even
    rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have h6D : (6 : ℝ) * (D : ℝ) =
      3 * (d : ℝ) * (m : ℝ) ^ 2 + (6 * (d : ℝ) ^ 2 + 3 * (d : ℝ)) * (m : ℝ) +
      2 * (d : ℝ) ^ 3 + 6 * (d : ℝ) ^ 2 - 2 * (d : ℝ) := by
    linear_combination hD_r
  have h8S2 : (8 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) =
      (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) * ((d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) - 2) := by
    linear_combination 4 * hS2_r + ((2 : ℝ) * (s : ℝ) + (d : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 3) - 2) * hs_r
  have hdiff_id : (24 : ℝ) * (d : ℝ) * (D : ℝ) - (24 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) =
      (12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ)) * (m : ℝ) +
      (5 * (d : ℝ) ^ 4 + 6 * (d : ℝ) ^ 3 - 29 * (d : ℝ) ^ 2 + 18 * (d : ℝ)) := by
    linear_combination 4 * (d : ℝ) * h6D - 3 * h8S2
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm : (d : ℝ) < (m : ℝ) := by
    have hdiv : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
    linarith only [hm, hdiv]
  have hεm : (4 : ℝ) < ε * (m : ℝ) := by
    have h4 : 4 / ε < (m : ℝ) := by linarith only [hm, hd_pos_r]
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp h4
  have hS2_lb : (d : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
    have hsm : (d : ℝ) * (m : ℝ) + 1 ≤ (s : ℝ) := by
      have hd_sq : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 3) := by nlinarith only [hd_ge1]
      linarith only [hs_r, hd_sq]
    have hdm_nn : (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) := by positivity
    nlinarith only [hS2_r, hsm, hdm_nn]
  have hnum_ub : (24 : ℝ) * (d : ℝ) * (D : ℝ) - (24 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) ≤
      (24 : ℝ) * (d : ℝ) ^ 3 * (m : ℝ) := by
    rw [hdiff_id]
    have h1 : 12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by
      nlinarith only [hd_ge1]
    have h1m : (12 * (d : ℝ) ^ 3 - 24 * (d : ℝ) ^ 2 + 12 * (d : ℝ)) * (m : ℝ) ≤
        12 * (d : ℝ) ^ 3 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
    have h2a : 5 * (d : ℝ) ^ 4 + 6 * (d : ℝ) ^ 3 - 29 * (d : ℝ) ^ 2 + 18 * (d : ℝ) ≤
        11 * (d : ℝ) ^ 4 := by
      have hd3_nn : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      have hsq : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
        calc (d : ℝ) ^ 3 = (d : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (d : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_left hd_ge1 hd3_nn
          _ = (d : ℝ) ^ 4 := by ring
      have hlin : 18 * (d : ℝ) ≤ 29 * (d : ℝ) ^ 2 := by nlinarith only [hd_ge1]
      linarith only [hsq, hlin]
    have h2b : 11 * (d : ℝ) ^ 4 ≤ 12 * (d : ℝ) ^ 3 * (m : ℝ) := by
      have hd3_nn : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      have hd4_le : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 3 * (m : ℝ) := by
        calc (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
          _ ≤ (d : ℝ) ^ 3 * (m : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hdm) hd3_nn
      have hd4_nn : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
      linarith only [hd4_le, hd4_nn]
    linarith only [h1m, h2a, h2b]
  have hgoal_mul : (d : ℝ) * (D : ℝ) ≤ ((s * (s - 1) / 2 : ℕ) : ℝ) +
      (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
    have hd2m_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (m : ℝ) := by positivity
    have h2 : (d : ℝ) ^ 2 * (m : ℝ) ≤ ε * ((d : ℝ) ^ 2 * (m : ℝ) ^ 2) / 2 := by
      have hmul : (2 : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ)) ≤ (ε * (m : ℝ)) * ((d : ℝ) ^ 2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hεm]) hd2m_nn
      have heq : (ε * (m : ℝ)) * ((d : ℝ) ^ 2 * (m : ℝ)) = ε * ((d : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      linarith only [hmul, heq]
    have h3 : (d : ℝ) ^ 2 * (m : ℝ) ≤ ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hS2_lb (le_of_lt hε)
      linarith only [h2, hmul]
    have h1 : (24 : ℝ) * (d : ℝ) ^ 3 * (m : ℝ) ≤
        (24 : ℝ) * (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24 * (d : ℝ))
      have heq1 : (24 : ℝ) * (d : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ)) = 24 * (d : ℝ) ^ 3 * (m : ℝ) := by ring
      have heq2 : (24 : ℝ) * (d : ℝ) * (ε * ((s * (s - 1) / 2 : ℕ) : ℝ)) =
          24 * (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by ring
      linarith only [hmul, heq1, heq2]
    linarith only [hnum_ub, h1]
  have hkey : (D : ℝ) * (d : ℝ) ≤ ((d : ℝ)⁻¹ + ε) * ((s * (s - 1) / 2 : ℕ) : ℝ) * (d : ℝ) := by
    have heq : ((d : ℝ)⁻¹ + ε) * ((s * (s - 1) / 2 : ℕ) : ℝ) * (d : ℝ) =
        ((s * (s - 1) / 2 : ℕ) : ℝ) + (d : ℝ) * ε * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hd_pos_r]
    linarith only [hgoal_mul, heq]
  exact le_of_mul_le_mul_right hkey hd_pos_r

private lemma ncard_iUnion_le {α : Type*} {n : ℕ} (S : Fin n → Set α) :
    (⋃ i : Fin n, S i).ncard ≤ ∑ i : Fin n, (S i).ncard := by
  have hfin : ∀ t : Finset (Fin n),
      (⋃ i ∈ t, S i).ncard ≤ ∑ i ∈ t, (S i).ncard := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hun : (⋃ i ∈ Finset.cons a s ha, S i) = S a ∪ (⋃ i ∈ s, S i) := by
        ext x; simp
      rw [hun]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  have hun_univ : (⋃ i : Fin n, S i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), S i := by
    ext x; simp
  rw [hun_univ]
  exact hfin Finset.univ

private lemma affine_totalDegree_le (c : Fin 2 → ℝ) (L : ℝ) (p : PlanePolynomial) :
    (MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (c j) + MvPolynomial.C L * MvPolynomial.X j) p).totalDegree ≤
    p.totalDegree := by
  let f : Fin 2 → PlanePolynomial :=
    fun j => MvPolynomial.C (c j) + MvPolynomial.C L * MvPolynomial.X j
  have hf_deg : ∀ j : Fin 2, (f j).totalDegree ≤ 1 := by
    intro j
    calc
      (f j).totalDegree
        ≤ max (MvPolynomial.C (c j) : PlanePolynomial).totalDegree
            ((MvPolynomial.C L : PlanePolynomial) * MvPolynomial.X j).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ max 0 ((MvPolynomial.C L : PlanePolynomial).totalDegree +
            (MvPolynomial.X j : PlanePolynomial).totalDegree) := by
          gcongr
          · rw [MvPolynomial.totalDegree_C]
          · exact MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
          simp
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  calc
    (∑ d ∈ p.support, MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))).totalDegree
      ≤ p.support.sup (fun d =>
          (MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := by
        refine Finset.sup_le fun d hd => ?_
        rw [MvPolynomial.aeval_monomial]
        calc
          (MvPolynomial.C (p.coeff d) * d.prod fun j e => f j ^ e).totalDegree
            ≤ (MvPolynomial.C (p.coeff d) : PlanePolynomial).totalDegree +
                (d.prod fun j e => f j ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + ∑ j ∈ d.support, (f j ^ (d j)).totalDegree := by
              rw [MvPolynomial.totalDegree_C]
              gcongr
              exact MvPolynomial.totalDegree_finsetProd _ _
          _ ≤ ∑ j ∈ d.support, d j * (f j).totalDegree := by
              rw [zero_add]
              refine Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ j ∈ d.support, d j := by
              refine Finset.sum_le_sum fun j _ => by
                have := hf_deg j
                nlinarith
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ p.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd

private lemma exists_nonzero_vanishing_of_det_zero {s : ℕ} (_hs : 0 < s)
    (S : Set Point) (v : Point → Fin s → ℝ)
    (hdet : ∀ z : Fin s → Point, (∀ r, z r ∈ S) →
      (Matrix.of fun e r : Fin s => v (z r) e).det = 0) :
    ∃ c : Fin s → ℝ, c ≠ 0 ∧ ∀ z ∈ S, ∑ e : Fin s, c e * v z e = 0 := by
  let W : Submodule ℝ (Fin s → ℝ) := Submodule.span ℝ (v '' S)
  have hlt : W < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (v '' S)
    have ht_top : Submodule.span ℝ t = ⊤ := by rwa [ht_span]
    let b : Module.Basis t ℝ (Fin s → ℝ) :=
      Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_top])
    have hfin_t : Finite t := Module.Finite.finite_basis b
    let _ : Fintype t := Fintype.ofFinite t
    have hcard : Fintype.card t = s := by
      have h1 := Module.finrank_eq_card_basis b
      have h2 : Module.finrank ℝ (Fin s → ℝ) = s := Module.finrank_fin_fun ℝ
      omega
    let e : Fin s ≃ t := (finCongr hcard.symm).trans (Fintype.equivFin t).symm
    have hmemS : ∀ r : Fin s, ∃ z ∈ S, v z = (e r).1 := fun r => ht_sub (e r).2
    choose z hzS hzv using hmemS
    let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i r => v (z r) i
    have hli_cols : LinearIndependent ℝ M.col := by
      have hcol : M.col = fun r => (e r).1 := by
        ext r i
        simp [M, Matrix.col, hzv r]
      rw [hcol]
      exact ht_li.comp e e.injective
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hx
        have hlin : ∑ r : Fin s, x r • M.col r = 0 := by
          ext i
          have := congrFun hx i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col,
            Finset.sum_apply, mul_comm] using this
        have := linearIndependent_iff'.mp hli_cols Finset.univ x hlin
        ext r; exact this r (Finset.mem_univ r)
      · intro hx; rw [hx, map_zero]
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hx_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hx_mul))
    exact hdet_ne (hdet z hzS)
  obtain ⟨ψ, hψ_ne, hW_le⟩ := Submodule.exists_le_ker_of_lt_top W hlt
  let c : Fin s → ℝ := fun e => ψ (Pi.single e 1)
  have hc_ne : c ≠ 0 := by
    intro hc
    apply hψ_ne
    apply LinearMap.ext
    intro x
    have hx : x = ∑ e : Fin s, x e • Pi.single e (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have : c e = 0 := congrFun hc e
    simp [c] at this
    rw [this, mul_zero]
  refine ⟨c, hc_ne, fun z hz => ?_⟩
  have hmem : v z ∈ W := Submodule.subset_span ⟨z, hz, rfl⟩
  have hker : ψ (v z) = 0 := hW_le hmem
  have hv : v z = ∑ e : Fin s, v z e • Pi.single e (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum] at hker
  simp only [map_smul, smul_eq_mul] at hker
  rw [← hker]
  refine Finset.sum_congr rfl fun e _ => by ring

private lemma affine_rescale_poly {d L : ℕ} (hL_pos : (0 : ℝ) < (L : ℝ)) (a₀ : Fin 2 → ℤ)
    (p : PlanePolynomial) (hp_irred : Irreducible p) (hp_deg : p.totalDegree = d) :
    ∃ q : PlanePolynomial, Irreducible q ∧ q.totalDegree = d ∧
      ∀ z : Point, MvPolynomial.eval z q =
        MvPolynomial.eval (fun j => (a₀ j : ℝ) + (L : ℝ) * z j) p := by
  let fwd : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
    MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) * MvPolynomial.X j)
  let bwd : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
    MvPolynomial.aeval (fun j : Fin 2 =>
      MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C ((L : ℝ)⁻¹) * MvPolynomial.X j)
  have hfb : ∀ r : PlanePolynomial, bwd (fwd r) = r := by
    intro r
    have hcomp : bwd.comp fwd = AlgHom.id ℝ PlanePolynomial := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
        map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      calc
        MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) *
            (MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C (L : ℝ)⁻¹ * MvPolynomial.X j)
          = MvPolynomial.C ((a₀ j : ℝ) + (L : ℝ) * (-(a₀ j : ℝ) / (L : ℝ))) +
              MvPolynomial.C ((L : ℝ) * (L : ℝ)⁻¹) * MvPolynomial.X j := by
            rw [mul_add, ← mul_assoc, ← add_assoc, ← map_mul, ← map_mul, ← map_add]
        _ = MvPolynomial.X j := by
            have h1 : (a₀ j : ℝ) + (L : ℝ) * (-(a₀ j : ℝ) / (L : ℝ)) = 0 := by
              field_simp [hLne]; ring
            have h2 : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hLne
            rw [h1, h2]; simp
    exact AlgHom.congr_fun hcomp r
  have hbf : ∀ r : PlanePolynomial, fwd (bwd r) = r := by
    intro r
    have hcomp : fwd.comp bwd = AlgHom.id ℝ PlanePolynomial := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
        map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      calc
        MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ)) + MvPolynomial.C (L : ℝ)⁻¹ *
            (MvPolynomial.C (a₀ j : ℝ) + MvPolynomial.C (L : ℝ) * MvPolynomial.X j)
          = MvPolynomial.C (-(a₀ j : ℝ) / (L : ℝ) + (L : ℝ)⁻¹ * (a₀ j : ℝ)) +
              MvPolynomial.C ((L : ℝ)⁻¹ * (L : ℝ)) * MvPolynomial.X j := by
            rw [mul_add, ← mul_assoc, ← add_assoc, ← map_mul, ← map_mul, ← map_add]
        _ = MvPolynomial.X j := by
            have h1 : -(a₀ j : ℝ) / (L : ℝ) + (L : ℝ)⁻¹ * (a₀ j : ℝ) = 0 := by
              field_simp [hLne]; ring
            have h2 : (L : ℝ)⁻¹ * (L : ℝ) = 1 := inv_mul_cancel₀ hLne
            rw [h1, h2]; simp
    exact AlgHom.congr_fun hcomp r
  let Φ : PlanePolynomial ≃ₐ[ℝ] PlanePolynomial :=
    AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hbf) (AlgHom.ext hfb)
  have hq_irred : Irreducible (Φ p) := by
    refine ⟨fun hu => hp_irred.1 ?_, fun a b hab => ?_⟩
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨⟨Φ.symm u.val, Φ.symm u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
      change Φ.symm u.val = p
      rw [hu', Φ.symm_apply_apply]
    · have hmul : p = Φ.symm a * Φ.symm b := by
        have := congrArg Φ.symm hab
        simpa [map_mul] using this
      rcases hp_irred.2 hmul with ⟨u, hu⟩ | ⟨u, hu⟩
      · left
        refine ⟨⟨Φ u.val, Φ u.inv, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
        change Φ u.val = a
        rw [hu, Φ.apply_symm_apply]
      · right
        refine ⟨⟨Φ u.val, Φ u.inv, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
        change Φ u.val = b
        rw [hu, Φ.apply_symm_apply]
  refine ⟨Φ p, hq_irred, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hp_deg]; exact affine_totalDegree_le (fun j => (a₀ j : ℝ)) (L : ℝ) p
    · rw [← hp_deg]
      calc
        p.totalDegree = (bwd (Φ p)).totalDegree := by rw [show bwd (Φ p) = p from hfb p]
        _ ≤ (Φ p).totalDegree := affine_totalDegree_le (fun j => -(a₀ j : ℝ) / (L : ℝ)) (L : ℝ)⁻¹ (Φ p)
  · intro z
    have hcomp : (MvPolynomial.aeval z).comp fwd =
        MvPolynomial.aeval (fun j => (a₀ j : ℝ) + (L : ℝ) * z j) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [fwd]
    have h1 := AlgHom.congr_fun hcomp p
    change MvPolynomial.eval z (fwd p) = _
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self,
      MvPolynomial.eval] using h1

private lemma K_bounds
    {d S2 D L : ℕ} {ε C₁ C₂ N : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hS2_pos : 1 ≤ S2) (hC₁_pos : 0 < C₁)
    (hC₂_eq : C₂ = (2 * C₁) ^ ((S2 : ℝ)⁻¹) + 2)
    (hL_ge2 : 2 ≤ L) (hL_le3N : (L : ℝ) ≤ 3 * N) (hN1 : 1 ≤ N)
    (hratio : (D : ℝ) / (S2 : ℝ) ≤ (d : ℝ)⁻¹ + ε) :
    ∃ K : ℕ, 0 < K ∧
      C₁ * (1 / (K : ℝ)) ^ S2 < ((L : ℝ) ^ D)⁻¹ ∧
      (K : ℝ) ≤ C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hS2_r_pos : (0 : ℝ) < (S2 : ℝ) := by exact_mod_cast hS2_pos
  have hS2_r_ne : (S2 : ℝ) ≠ 0 := ne_of_gt hS2_r_pos
  have hC₂_pos : 0 < C₂ := by rw [hC₂_eq]; positivity
  set X : ℝ := (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((D : ℝ) / (S2 : ℝ))
  have hX_nn : 0 ≤ X := by positivity
  let K : ℕ := ⌈X⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hKcast : (K : ℝ) = (⌈X⌉₊ : ℝ) + 1 := by simp [K]
  have hK_gt : X < (K : ℝ) := by
    have h1 := Nat.le_ceil X
    linarith
  refine ⟨K, hK_pos, ?_, ?_⟩
  · have hpow_lt : X ^ (S2 : ℝ) < (K : ℝ) ^ (S2 : ℝ) :=
      Real.rpow_lt_rpow hX_nn hK_gt hS2_r_pos
    have hlhs : X ^ (S2 : ℝ) = 2 * C₁ * (L : ℝ) ^ D := by
      simp only [X]
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hS2_r_ne, Real.rpow_one,
          ← Real.rpow_mul (le_of_lt hL_pos), div_mul_cancel₀ _ hS2_r_ne, Real.rpow_natCast]
    rw [hlhs, Real.rpow_natCast] at hpow_lt
    have h1 : C₁ * (L : ℝ) ^ D < (K : ℝ) ^ S2 := by
      have : 0 < C₁ * (L : ℝ) ^ D := mul_pos hC₁_pos (pow_pos hL_pos D)
      linarith
    rw [one_div, inv_pow]
    have hKpow_pos : 0 < (K : ℝ) ^ S2 := pow_pos hK_pos_r S2
    have hLpow_pos : 0 < (L : ℝ) ^ D := pow_pos hL_pos D
    rw [← div_eq_mul_inv, div_lt_iff₀ hKpow_pos]
    have hdiv : C₁ < (K : ℝ) ^ S2 / (L : ℝ) ^ D := (lt_div_iff₀ hLpow_pos).mpr h1
    rwa [div_eq_mul_inv, mul_comm] at hdiv
  · have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL_pow_le : (L : ℝ) ^ ((D : ℝ) / (S2 : ℝ)) ≤ (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 hratio
    have hL_pow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
      Real.one_le_rpow hL_ge1 (by positivity)
    have hK_le1 : (K : ℝ) ≤ X + 2 := by
      have hceil := Nat.ceil_lt_add_one hX_nn
      linarith
    have hK_le2 : (K : ℝ) ≤ C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by
      have h1 : X ≤ (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) :=
        mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
      have h2 : (2 : ℝ) ≤ 2 * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by linarith
      calc
        (K : ℝ) ≤ X + 2 := hK_le1
        _ ≤ (2 * C₁) ^ ((S2 : ℝ)⁻¹) * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) +
            2 * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by linarith
        _ = C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := by rw [hC₂_eq]; ring
    have hL_to_N : (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) ≤
        (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (le_of_lt hL_pos) hL_le3N (by positivity)
    calc
      (K : ℝ) ≤ C₂ * (L : ℝ) ^ ((d : ℝ)⁻¹ + ε) := hK_le2
      _ ≤ C₂ * ((3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε)) :=
          mul_le_mul_of_nonneg_left hL_to_N (le_of_lt hC₂_pos)
      _ = C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε) := by ring

private lemma subinterval_lattice_bound
    {d k s D S2 B L K : ℕ} {R C₁ u v : ℝ}
    (hs2 : 2 ≤ s) (hS2_eq : S2 = s * (s - 1) / 2)
    (hR_pos : 0 < R) (hR_eq : R = ((k + 2 : ℕ) : ℝ) ^ (s - 1))
    (hC₁_eq : C₁ = R ^ s * (s.factorial : ℝ))
    (hL_pos : (0 : ℝ) < (L : ℝ))
    (hK_pow : C₁ * (1 / (K : ℝ)) ^ S2 < ((L : ℝ) ^ D)⁻¹)
    {q : PlanePolynomial} (hq_irred : Irreducible q) (hq_deg : q.totalDegree = d)
    {α β : ℕ}
    (hq_supp : Finsupp.equivFunOnFinite.symm ![α, β] ∈ q.support)
    (hq_max : ∀ m ∈ q.support, m 0 + m 1 < α + β ∨ (m 0 + m 1 = α + β ∧ m 0 ≤ α))
    (E : Finset (ℕ × ℕ))
    (hE_mem : ∀ u ∈ E, u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2))
    (hE_sum : ∑ u ∈ E, (u.1 + u.2) = D)
    (eIdx : Fin s ≃ E)
    (hBez : ∀ p q' : PlanePolynomial,
      Irreducible p → p.totalDegree = d → q' ≠ 0 → q'.totalDegree ≤ k → ¬ (p ∣ q') →
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q' = 0} : Set Point).Finite ∧
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q' = 0} : Set Point).ncard ≤ B)
    (φ_c : ℝ → Point)
    (hφ_reg : ContDiffOn ℝ (s - 1 : ℕ) φ_c (Set.Ioo 0 1) ∧
      ∀ j ≤ s - 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
        |iteratedDeriv j (fun w => φ_c w a) t| ≤ 1)
    (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) (hlen : v - u = 1 / (K : ℝ)) :
    let latScaled : Set Point :=
      {z : Point | z ∈ unitCurve q ∧ ∀ j : Fin 2, ∃ n : ℤ, (L : ℝ) * z j = (n : ℝ)}
    (latScaled ∩ (φ_c '' Set.Ioo u v)).Finite ∧
    (latScaled ∩ (φ_c '' Set.Ioo u v)).ncard ≤ B := by
  intro latScaled
  let SI : Set Point := latScaled ∩ (φ_c '' Set.Ioo u v)
  have hIoo_sub : Set.Ioo u v ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_le_of_lt hu0 hx.1, lt_of_lt_of_le hx.2 hv1⟩
  let monFun : Fin s → ℝ → ℝ := fun e t =>
    (φ_c t 0) ^ (eIdx e).1.1 * (φ_c t 1) ^ (eIdx e).1.2
  let vPt : Point → Fin s → ℝ := fun z e =>
    (z 0) ^ (eIdx e).1.1 * (z 1) ^ (eIdx e).1.2
  have hdet_zero : ∀ z : Fin s → Point, (∀ r, z r ∈ SI) →
      (Matrix.of fun e r : Fin s => vPt (z r) e).det = 0 := by
    intro z hz
    have ht_ex : ∀ r : Fin s, ∃ t ∈ Set.Ioo u v, φ_c t = z r := fun r => (hz r).2
    choose t ht_mem ht_eq using ht_ex
    have hM_eq : (Matrix.of fun e r : Fin s => vPt (z r) e) =
        Matrix.of fun e r : Fin s => R * (R⁻¹ * monFun e (t r)) := by
      ext e r
      simp only [Matrix.of_apply, vPt, monFun, ← ht_eq r]
      rw [mul_inv_cancel_left₀ (ne_of_gt hR_pos)]
    have hdet_upper : |(Matrix.of fun e r : Fin s => vPt (z r) e).det| ≤
        C₁ * (v - u) ^ S2 := by
      rw [hM_eq]
      have hpull := Matrix.det_mul_column (fun _ : Fin s => R)
        (Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r))
      have hpull' : (Matrix.of fun e r : Fin s => R * (R⁻¹ * monFun e (t r))).det =
          R ^ s * (Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r)).det := by
        simpa only [Matrix.of_apply, Finset.prod_const, Finset.card_fin] using hpull
      rw [hpull', abs_mul, abs_of_pos (pow_pos hR_pos s)]
      have hdb := conjunct2_det_bound s u v (fun e x => R⁻¹ * monFun e x) t huv ht_mem (by
        intro e
        have hmb := iteratedDeriv_monomial_bound (i := (eIdx e).1.1) (j := (eIdx e).1.2)
          hφ_reg.1 hφ_reg.2
        refine ⟨(hmb.1.mono hIoo_sub).const_smul R⁻¹, fun j hj x hx => ?_⟩
        have hjle : j ≤ s - 1 := by omega
        have hdeg_e : (eIdx e).1.1 + (eIdx e).1.2 ≤ k := (hE_mem (eIdx e).1 (eIdx e).2).1
        have hsc : iteratedDeriv j (fun x => R⁻¹ * monFun e x) x =
            R⁻¹ * iteratedDeriv j (monFun e) x :=
          iteratedDeriv_const_mul_field (n := j) (c := R⁻¹) (f := monFun e) (x := x)
        rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]
        have hb := hmb.2 j hjle x (hIoo_sub hx)
        have hR_ge : (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j ≤ R := by
          have h1 : (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (eIdx e).1.1 + (eIdx e).1.2 + 2 ≤ k + 2)
          have h2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
          rw [hR_eq]
          calc
            (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j
              ≤ ((k + 2 : ℕ) : ℝ) ^ j := by gcongr
            _ ≤ ((k + 2 : ℕ) : ℝ) ^ (s - 1) := pow_le_pow_right₀ h2 hjle
        calc
          R⁻¹ * |iteratedDeriv j (monFun e) x|
            ≤ R⁻¹ * (((eIdx e).1.1 + (eIdx e).1.2 + 2 : ℕ) : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hR_pos))
          _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hR_ge (inv_nonneg.mpr (le_of_lt hR_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos))
      rw [← hS2_eq] at hdb
      calc
        R ^ s * |(Matrix.of fun e r : Fin s => R⁻¹ * monFun e (t r)).det|
          ≤ R ^ s * ((s.factorial : ℝ) * (v - u) ^ S2) :=
            mul_le_mul_of_nonneg_left hdb (pow_nonneg (le_of_lt hR_pos) s)
        _ = C₁ * (v - u) ^ S2 := by rw [hC₁_eq]; ring
    have hz_int : ∀ (r : Fin s) (j : Fin 2), ∃ n : ℤ, (L : ℝ) * z r j = (n : ℝ) :=
      fun r j => (hz r).1.2 j
    choose nInt hnInt using hz_int
    let M_int : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun e r =>
      (nInt r 0) ^ (eIdx e).1.1 * (nInt r 1) ^ (eIdx e).1.2
    have hscale : (L : ℝ) ^ D * (Matrix.of fun e r : Fin s => vPt (z r) e).det =
        ((M_int.det : ℤ) : ℝ) := by
      have hD_prod : (L : ℝ) ^ D = ∏ e : Fin s, (L : ℝ) ^ ((eIdx e).1.1 + (eIdx e).1.2) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [← hE_sum]
        exact ((Equiv.sum_comp eIdx (fun u : E => u.1.1 + u.1.2)).trans
          (Finset.sum_coe_sort E (fun u => u.1 + u.2))).symm
      rw [hD_prod, ← Matrix.det_mul_column]
      have hmat_eq : (Matrix.of fun i j : Fin s =>
          (L : ℝ) ^ ((eIdx i).1.1 + (eIdx i).1.2) *
            (Matrix.of fun e r : Fin s => vPt (z r) e) i j) =
          M_int.map (Int.castRingHom ℝ) := by
        ext e r
        simp only [Matrix.of_apply, Matrix.map_apply, vPt, M_int, eq_intCast,
          Int.cast_mul, Int.cast_pow, ← hnInt r 0, ← hnInt r 1]
        rw [pow_add, mul_pow, mul_pow]
        ring
      rw [hmat_eq]
      exact (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
    have habs_lt1 : |((M_int.det : ℤ) : ℝ)| < 1 := by
      rw [← hscale, abs_mul, abs_of_pos (pow_pos hL_pos D)]
      calc
        (L : ℝ) ^ D * |(Matrix.of fun e r : Fin s => vPt (z r) e).det|
          ≤ (L : ℝ) ^ D * (C₁ * (v - u) ^ S2) :=
            mul_le_mul_of_nonneg_left hdet_upper (pow_nonneg (le_of_lt hL_pos) D)
        _ = (L : ℝ) ^ D * (C₁ * (1 / (K : ℝ)) ^ S2) := by rw [hlen]
        _ < (L : ℝ) ^ D * ((L : ℝ) ^ D)⁻¹ :=
            mul_lt_mul_of_pos_left hK_pow (pow_pos hL_pos D)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (pow_pos hL_pos D))
    have hint_zero : M_int.det = 0 := by
      have hlt1 : |M_int.det| < 1 := by exact_mod_cast habs_lt1
      rw [abs_lt] at hlt1
      omega
    rw [hint_zero, Int.cast_zero] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left (ne_of_gt (pow_pos hL_pos D))
  obtain ⟨c, hc_ne, hc_van⟩ := exists_nonzero_vanishing_of_det_zero (by omega : 0 < s)
    SI vPt hdet_zero
  let g : PlanePolynomial := ∑ e : Fin s,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) (c e)
  have hmon_inj : Function.Injective (fun e : Fin s =>
      Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) := by
    intro e₁ e₂ heq
    have h0 : (eIdx e₁).1.1 = (eIdx e₂).1.1 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
    have h1 : (eIdx e₁).1.2 = (eIdx e₂).1.2 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
    exact eIdx.injective (Subtype.ext (Prod.ext h0 h1))
  have hg_coeff : ∀ e : Fin s,
      g.coeff (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]) = c e := by
    intro e
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      have : Finsupp.equivFunOnFinite.symm ![(eIdx e').1.1, (eIdx e').1.2] ≠
          Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2] :=
        fun h => hne (hmon_inj h)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hc_ne
    ext e
    have := hg_coeff e
    rw [hg0, MvPolynomial.coeff_zero] at this
    exact this.symm
  have hg_supp : ∀ m ∈ g.support, ∃ e : Fin s,
      m = Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2] := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
    by_contra hall
    push Not at hall
    apply hm
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [Ne.symm (hall e)]
  have hg_deg : g.totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨e, rfl⟩ := hg_supp m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact (hE_mem (eIdx e).1 (eIdx e).2).1
  have hq_not_dvd : ¬ (q ∣ g) := by
    refine deglex_not_dvd hq_supp hq_max hg_ne fun m hm => ?_
    obtain ⟨e, rfl⟩ := hg_supp m hm
    exact (hE_mem (eIdx e).1 (eIdx e).2).2
  have hg_van : ∀ z ∈ SI, MvPolynomial.eval z g = 0 := by
    intro z hz
    simp only [g, map_sum, MvPolynomial.eval_monomial]
    have hterm : ∀ e : Fin s,
        c e * (Finsupp.equivFunOnFinite.symm ![(eIdx e).1.1, (eIdx e).1.2]).prod
          (fun j n => z j ^ n) = c e * vPt z e := by
      intro e
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
    simp_rw [hterm]
    exact hc_van z hz
  have hSI_sub : SI ⊆ {z : Point | MvPolynomial.eval z q = 0 ∧ MvPolynomial.eval z g = 0} :=
    fun z hz => ⟨hz.1.1.2, hg_van z hz⟩
  obtain ⟨hfin_bez, hcard_bez⟩ := hBez q g hq_irred hq_deg hg_ne hg_deg hq_not_dvd
  exact ⟨hfin_bez.subset hSI_sub, le_trans (Set.ncard_le_ncard hSI_sub hfin_bez) hcard_bez⟩

private lemma chart_lattice_bound
    {K B : ℕ} (hK_pos : 0 < K) (latScaled : Set Point) (φ_c : ℝ → Point)
    (hsub : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → v - u = 1 / (K : ℝ) →
      (latScaled ∩ (φ_c '' Set.Ioo u v)).Finite ∧ (latScaled ∩ (φ_c '' Set.Ioo u v)).ncard ≤ B) :
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).Finite ∧
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).ncard ≤ K * (B + 1) := by
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  let Sopen : Fin K → Set Point := fun j =>
    latScaled ∩ (φ_c '' Set.Ioo ((j.1 : ℝ) / (K : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)))
  let Sbdry : Set Point :=
    (fun j : Fin K => φ_c (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))) '' Set.univ
  have hcover_ci : latScaled ∩ (φ_c '' Set.Ioo 0 1) ⊆ (⋃ j : Fin K, Sopen j) ∪ Sbdry := by
    rintro z ⟨hz_lat, t, ht_mem, rfl⟩
    have hKt_pos : 0 < (K : ℝ) * t := mul_pos hK_pos_r ht_mem.1
    have hKt_lt : (K : ℝ) * t < (K : ℝ) := by
      simpa using mul_lt_mul_of_pos_left ht_mem.2 hK_pos_r
    let jnat : ℕ := ⌊(K : ℝ) * t⌋₊
    have hj_lt : jnat < K := (Nat.floor_lt (le_of_lt hKt_pos)).mpr hKt_lt
    have hj_le : (jnat : ℝ) ≤ (K : ℝ) * t := Nat.floor_le (le_of_lt hKt_pos)
    have hj_lt1 : (K : ℝ) * t < (jnat : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases heq : (jnat : ℝ) = (K : ℝ) * t
    · right
      have hj_pos : 0 < jnat := by
        have : (0 : ℝ) < (jnat : ℝ) := by linarith
        exact_mod_cast this
      refine ⟨⟨jnat - 1, by omega⟩, Set.mem_univ _, ?_⟩
      dsimp only
      congr 1
      have h1 : ((jnat - 1 + 1 : ℕ) : ℝ) = (jnat : ℝ) := by
        exact_mod_cast (by omega : jnat - 1 + 1 = jnat)
      rw [h1, heq, mul_div_cancel_left₀ _ (ne_of_gt hK_pos_r)]
    · left
      refine Set.mem_iUnion.mpr ⟨⟨jnat, hj_lt⟩, hz_lat, t, ?_, rfl⟩
      constructor
      · rw [div_lt_iff₀ hK_pos_r]
        have : (jnat : ℝ) < (K : ℝ) * t := lt_of_le_of_ne hj_le heq
        linarith
      · rw [lt_div_iff₀ hK_pos_r]
        push_cast; linarith
  have hSopen_prop : ∀ j : Fin K, (Sopen j).Finite ∧ (Sopen j).ncard ≤ B := by
    intro j
    refine hsub ((j.1 : ℝ) / (K : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos_r)) ?_ ?_ ?_
    · rw [div_lt_div_iff_of_pos_right hK_pos_r]; push_cast; linarith
    · rw [div_le_one hK_pos_r]; exact_mod_cast (by omega : j.1 + 1 ≤ K)
    · rw [← sub_div]; push_cast; ring
  have hfin_open : (⋃ j : Fin K, Sopen j).Finite :=
    Set.finite_iUnion fun j => (hSopen_prop j).1
  have hfin_bdry : Sbdry.Finite := Set.finite_univ.image _
  have hfin_union : ((⋃ j : Fin K, Sopen j) ∪ Sbdry).Finite := hfin_open.union hfin_bdry
  refine ⟨hfin_union.subset hcover_ci, ?_⟩
  have hcard_open : (⋃ j : Fin K, Sopen j).ncard ≤ K * B := by
    calc
      (⋃ j : Fin K, Sopen j).ncard
        ≤ ∑ j : Fin K, (Sopen j).ncard := ncard_iUnion_le Sopen
      _ ≤ ∑ _j : Fin K, B := Finset.sum_le_sum fun j _ => (hSopen_prop j).2
      _ = K * B := by simp
  have hcard_bdry : Sbdry.ncard ≤ K := by
    calc
      Sbdry.ncard ≤ (Set.univ : Set (Fin K)).ncard := Set.ncard_image_le Set.finite_univ
      _ = K := by simp
  calc
    (latScaled ∩ (φ_c '' Set.Ioo 0 1)).ncard
      ≤ ((⋃ j : Fin K, Sopen j) ∪ Sbdry).ncard := Set.ncard_le_ncard hcover_ci hfin_union
    _ ≤ (⋃ j : Fin K, Sopen j).ncard + Sbdry.ncard := Set.ncard_union_le _ _
    _ ≤ K * B + K := Nat.add_le_add hcard_open hcard_bdry
    _ = K * (B + 1) := by ring

private lemma conjunct3_bombieri_pila
    (h1 : ∀ d r : ℕ, 0 < d →
      ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
        ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
          m ≤ M ∧
          unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
          ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
            ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
              |iteratedDeriv j (fun u => φ i u a) t| ≤ 1)
    (h2 : ∀ d k : ℕ, 0 < d →
      ∃ B : ℕ, ∀ p q : PlanePolynomial,
        Irreducible p → p.totalDegree = d → q ≠ 0 → q.totalDegree ≤ k → ¬ (p ∣ q) →
        ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).Finite ∧
        ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).ncard ≤ B) :
    ∀ (d : ℕ) (ε : ℝ), 0 < d → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (p : PlanePolynomial) (a : Point) (N : ℝ),
          Irreducible p → p.totalDegree = d → 1 ≤ N →
          (latticeCount p a N : ℝ) ≤ C * N ^ ((d : ℝ)⁻¹ + ε) := by
  intro d ε hd hε
  obtain ⟨m_deg, hm_pos, hdeg_prop⟩ := exists_good_degree d hd ε hε
  set k : ℕ := d + m_deg with hk_def
  set s : ℕ := d * (2 * m_deg + d + 3) / 2 with hs_def
  have hs_eq : 2 * s = d * (2 * m_deg + d + 3) := by
    have hdiv : 2 ∣ d * (2 * m_deg + d + 3) := by
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * m_deg + (t + t) + 3), by ring⟩
      · exact ⟨(2 * t + 1) * (m_deg + t + 2), by ring⟩
    omega
  -- Compute D uniformly using α = d, β = 0
  have hE₀ := mon_basis_stats d m_deg d 0 (by omega)
  set D : ℕ := ∑ q ∈ (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun q => q.1 + q.2 ≤ k ∧ ¬ (d ≤ q.1 ∧ 0 ≤ q.2))), (q.1 + q.2)
  have hD_eq : 6 * D + 3 * d * (m_deg + 1) * (m_deg + 2) + 2 * m_deg * (m_deg + 1) * (m_deg + 2) =
      2 * (d + m_deg) * (d + m_deg + 1) * (d + m_deg + 2) := hE₀.2
  obtain ⟨hs2, hS2_pos, hratio⟩ := hdeg_prop s D hs_eq hD_eq
  set S2 : ℕ := s * (s - 1) / 2 with hS2_def
  obtain ⟨M, hYG⟩ := h1 d (s - 1) hd
  obtain ⟨B, hBez⟩ := h2 d k hd
  set R : ℝ := ((k + 2 : ℕ) : ℝ) ^ (s - 1) with hR_def
  have hR_ge1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    exact one_le_pow₀ this
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR_ge1
  set C₁ : ℝ := R ^ s * (s.factorial : ℝ) with hC₁_def
  have hC₁_pos : 0 < C₁ := mul_pos (pow_pos hR_pos s) (Nat.cast_pos.mpr (Nat.factorial_pos s))
  set C₂ : ℝ := (2 * C₁) ^ ((S2 : ℝ)⁻¹) + 2 with hC₂_def
  set C : ℝ := max 1 ((M : ℝ) * ((B : ℝ) + 1) * C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε)) with hC_def
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p a N hp_irred hp_deg hN1
  let a₀ : Fin 2 → ℤ := fun j => ⌊a j⌋
  set L : ℕ := ⌈N⌉₊ + 1 with hL_def
  have hL_ge2 : 2 ≤ L := by
    have : 1 ≤ ⌈N⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : N ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_geN1 : N + 1 ≤ (L : ℝ) := by
    have hle : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    have hLcast : (L : ℝ) = (⌈N⌉₊ : ℝ) + 1 := by simp [hL_def]
    linarith
  have hL_le3N : (L : ℝ) ≤ 3 * N := by
    have hlt : (⌈N⌉₊ : ℝ) < N + 1 := Nat.ceil_lt_add_one (by linarith)
    have hLcast : (L : ℝ) = (⌈N⌉₊ : ℝ) + 1 := by simp [hL_def]
    linarith
  obtain ⟨q, hq_irred, hq_deg, hq_eval⟩ := affine_rescale_poly hL_pos a₀ p hp_irred hp_deg
  have hq_ne : q ≠ 0 := hq_irred.ne_zero
  obtain ⟨m_ch, φ, hm_le, hcover, hφ_reg⟩ := hYG q hq_ne (by omega)
  obtain ⟨α, β, hαβ, hq_supp, hq_max⟩ := exists_deglex_max hq_ne
  rw [hq_deg] at hαβ
  let E := (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun u => u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2)))
  have hE_stats := mon_basis_stats d m_deg α β hαβ
  have hE_card_eq : 2 * E.card = d * (2 * m_deg + d + 3) := by
    simpa only [E, hk_def] using hE_stats.1
  have hE_sum_eq : 6 * (∑ u ∈ E, (u.1 + u.2)) + 3 * d * (m_deg + 1) * (m_deg + 2) +
      2 * m_deg * (m_deg + 1) * (m_deg + 2) =
      2 * (d + m_deg) * (d + m_deg + 1) * (d + m_deg + 2) := by
    simpa only [E, hk_def] using hE_stats.2
  have hE_card : E.card = s := by omega
  have hE_sum : ∑ u ∈ E, (u.1 + u.2) = D := by omega
  have hE_mem : ∀ u ∈ E, u.1 + u.2 ≤ k ∧ ¬ (α ≤ u.1 ∧ β ≤ u.2) :=
    fun u hu => (Finset.mem_filter.mp hu).2
  let eIdx : Fin s ≃ E := (finCongr hE_card.symm).trans E.equivFin.symm
  obtain ⟨K, hK_pos, hK_pow, hK_ub⟩ :=
    K_bounds hd hε hS2_pos hC₁_pos hC₂_def hL_ge2 hL_le3N hN1 hratio
  -- Scaled lattice set in unitCurve q
  let latOrig : Set (Fin 2 → ℤ) :=
    {x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ square a N ∧
      MvPolynomial.eval (fun i => (x i : ℝ)) p = 0}
  let latScaled : Set Point :=
    {z : Point | z ∈ unitCurve q ∧ ∀ j : Fin 2, ∃ n : ℤ, (L : ℝ) * z j = (n : ℝ)}
  let mapPt : (Fin 2 → ℤ) → Point := fun x j => ((x j - a₀ j : ℤ) : ℝ) / (L : ℝ)
  have hmap_inj : Function.Injective mapPt := by
    intro x₁ x₂ heq
    ext j
    have h := congrFun heq j
    simp only [mapPt] at h
    have h' : ((x₁ j - a₀ j : ℤ) : ℝ) = ((x₂ j - a₀ j : ℤ) : ℝ) :=
      (div_left_inj' (ne_of_gt hL_pos)).mp h
    have h'' : x₁ j - a₀ j = x₂ j - a₀ j := Int.cast_injective h'
    omega
  have hmap_mem : ∀ x ∈ latOrig, mapPt x ∈ latScaled := by
    intro x hx
    obtain ⟨hsq, hev⟩ := hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have hj := hsq j
      have ha0_le : (a₀ j : ℝ) ≤ a j := Int.floor_le (a j)
      have ha0_gt : a j - 1 < (a₀ j : ℝ) := by linarith [Int.lt_floor_add_one (a j)]
      simp only [mapPt, Pi.zero_apply, zero_add]
      constructor
      · apply div_nonneg _ (le_of_lt hL_pos)
        push_cast; linarith [hj.1]
      · rw [div_le_one hL_pos]
        push_cast; linarith [hj.2, hL_geN1]
    · rw [hq_eval]
      have harg : (fun j => (a₀ j : ℝ) + (L : ℝ) * mapPt x j) = fun j => (x j : ℝ) := by
        ext j
        simp only [mapPt]
        rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
        push_cast; ring
      rw [harg]
      exact hev
    · intro j
      refine ⟨x j - a₀ j, ?_⟩
      simp only [mapPt]
      rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
  have hchart_bound : ∀ ci : Fin m_ch,
      (latScaled ∩ (φ ci '' Set.Ioo 0 1)).Finite ∧
      (latScaled ∩ (φ ci '' Set.Ioo 0 1)).ncard ≤ K * (B + 1) := fun ci =>
    chart_lattice_bound hK_pos latScaled (φ ci) (fun u v hu0 huv hv1 hlen =>
      subinterval_lattice_bound hs2 hS2_def hR_pos hR_def hC₁_def hL_pos hK_pow
        hq_irred hq_deg hq_supp hq_max E hE_mem hE_sum eIdx hBez (φ ci) (hφ_reg ci)
        hu0 huv hv1 hlen)
  -- Combine all m_ch charts
  have hlatScaled_cover : latScaled ⊆ ⋃ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1)) := by
    intro z hz
    have hmem : z ∈ ⋃ ci : Fin m_ch, φ ci '' Set.Ioo 0 1 := by
      rw [← hcover]; exact hz.1
    obtain ⟨ci, hci⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨ci, hz, hci⟩
  have hfin_scaled : latScaled.Finite :=
    (Set.finite_iUnion fun ci => (hchart_bound ci).1).subset hlatScaled_cover
  have hcard_scaled : latScaled.ncard ≤ M * (K * (B + 1)) := by
    calc
      latScaled.ncard
        ≤ (⋃ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1))).ncard :=
          Set.ncard_le_ncard hlatScaled_cover (Set.finite_iUnion fun ci => (hchart_bound ci).1)
      _ ≤ ∑ ci : Fin m_ch, (latScaled ∩ (φ ci '' Set.Ioo 0 1)).ncard :=
          ncard_iUnion_le (fun ci => latScaled ∩ (φ ci '' Set.Ioo 0 1))
      _ ≤ ∑ _ci : Fin m_ch, K * (B + 1) := Finset.sum_le_sum fun ci _ => (hchart_bound ci).2
      _ = m_ch * (K * (B + 1)) := by simp
      _ ≤ M * (K * (B + 1)) := Nat.mul_le_mul_right _ hm_le
  have hcard_orig : latticeCount p a N ≤ M * (K * (B + 1)) := by
    have hsub : mapPt '' latOrig ⊆ latScaled := by
      rintro z ⟨x, hx, rfl⟩; exact hmap_mem x hx
    have hfin_orig : latOrig.Finite :=
      (hfin_scaled.subset hsub).of_finite_image (hmap_inj.injOn)
    have heq_img : (mapPt '' latOrig).ncard = latOrig.ncard :=
      Set.ncard_image_of_injective latOrig hmap_inj
    change latOrig.ncard ≤ _
    rw [← heq_img]
    exact le_trans (Set.ncard_le_ncard hsub hfin_scaled) hcard_scaled
  calc
    (latticeCount p a N : ℝ)
      ≤ ((M * (K * (B + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard_orig
    _ = (M : ℝ) * ((B : ℝ) + 1) * (K : ℝ) := by push_cast; ring
    _ ≤ (M : ℝ) * ((B : ℝ) + 1) * (C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε) * N ^ ((d : ℝ)⁻¹ + ε)) := by
        gcongr
    _ = ((M : ℝ) * ((B : ℝ) + 1) * C₂ * (3 : ℝ) ^ ((d : ℝ)⁻¹ + ε)) * N ^ ((d : ℝ)⁻¹ + ε) := by
        ring
    _ ≤ C * N ^ ((d : ℝ)⁻¹ + ε) := by
        gcongr
        exact le_max_right _ _

/-- Uniform Yomdin-Gromov C^r parametrization for nonzero real plane curves of degree at most d
in the unit square. -/
def H1 : Prop :=
  ∀ d r : ℕ, 0 < d →
    ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
      ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
        m ≤ M ∧
        unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
        ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
          ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
            |iteratedDeriv j (fun u => φ i u a) t| ≤ 1

/-- Uniform Bezout bound: an irreducible plane polynomial of degree d and a nonzero polynomial of
degree at most k not divisible by it have finitely many common real zeros, with cardinality
bounded uniformly in terms of d and k. -/
def H2 : Prop :=
  ∀ d k : ℕ, 0 < d →
    ∃ B : ℕ, ∀ p q : PlanePolynomial,
      Irreducible p → p.totalDegree = d → q ≠ 0 → q.totalDegree ≤ k → ¬ (p ∣ q) →
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).Finite ∧
      ({x : Point | MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0} : Set Point).ncard ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_mo_333673.main := by
  intro h1 h2
  exact ⟨h1, conjunct2_det_bound, conjunct3_bombieri_pila h1 h2⟩

end OMA.R_mo_333673_R1

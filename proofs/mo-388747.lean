import OMAStatements.S_mo_388747

open OMA.S_mo_388747
open Matrix Module

namespace OMA.P_mo_388747

theorem dims (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k+1) →ₗ[K] V k)
    (h : ∀ k, (d k).comp (d (k+1)) = 0) :
    bettiNum K V d 0 + finrank K (LinearMap.range (d 0)) = finrank K (V 0) ∧
    ∀ k, bettiNum K V d (k+1) + finrank K (LinearMap.range (d (k+1))) +
      finrank K (LinearMap.range (d k)) = finrank K (V (k+1)) := by
  constructor
  · exact (LinearMap.range (d 0)).finrank_quotient_add_finrank
  · intro k
    have leK := LinearMap.range_le_ker_iff.mpr (h k)
    have e := (Submodule.comapSubtypeEquivOfLe leK).finrank_eq
    have t := ((LinearMap.range (d (k+1))).comap (LinearMap.ker (d k)).subtype).finrank_quotient_add_finrank
    have s := (d k).finrank_range_add_finrank_ker
    simp only [bettiNum]
    omega

theorem alt (a b r : ℕ → ℕ) (h0 : b 0 + r 0 = a 0)
    (hs : ∀ k, b (k+1) + r (k+1) + r k = a (k+1)) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^(m-k) * (a k : ℤ)) -
    (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^(m-k) * (b k : ℤ)) = (r m : ℤ) := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have he : ∀ k ∈ Finset.range (m+1), (-1 : ℤ)^(m+1-k) *
        ((a k : ℤ)-(b k : ℤ)) = - ((-1 : ℤ)^(m-k) * ((a k : ℤ)-(b k : ℤ))) := by
      intro k hk
      have : m+1-k = m-k+1 := by have := Finset.mem_range.mp hk; omega
      rw [this, pow_succ]
      ring
    rw [Finset.sum_congr rfl he, Finset.sum_neg_distrib, ih]
    simp
    have := hs m
    omega

theorem euler (a b r : ℕ → ℕ) (h0 : b 0 + r 0 = a 0)
    (hs : ∀ k, b (k+1) + r (k+1) + r k = a (k+1)) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (a k : ℤ)) -
    (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (b k : ℤ)) = (-1 : ℤ)^m * (r m : ℤ) := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h : (a (m+1) : ℤ) - (b (m+1) : ℤ) = r (m+1) + r m := by have := hs m; omega
    rw [h]
    ring

theorem ranks (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k+1))) ℤ)
    (h : ∀ k, d k * d (k+1) = 0) :
    bettiOver F c d 0 + matRankOver F (d 0) = c 0 ∧
    ∀ k, bettiOver F c d (k+1) + matRankOver F (d (k+1)) + matRankOver F (d k) = c (k+1) := by
  have hc (k : ℕ) : (Matrix.toLin' ((d k).map (Int.cast : ℤ → F))).comp
      (Matrix.toLin' ((d (k+1)).map (Int.cast : ℤ → F))) = 0 := by
    rw [← Matrix.toLin'_mul]
    have hh := congrArg (fun A => A.map (Int.castRingHom F)) (h k)
    rw [Matrix.map_mul] at hh
    change ((d k).map (Int.cast : ℤ → F)) * ((d (k+1)).map (Int.cast : ℤ → F)) = _ at hh
    rw [hh]
    simp
  simpa [bettiOver, matRankOver, Module.finrank_pi] using
    dims F (fun n => Fin (c n) → F) (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F))) hc

theorem selectRows {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ f : Fin A.rank → Fin m, LinearIndependent K (A.submatrix f id).row := by
  rw [Matrix.rank_eq_finrank_span_row]
  obtain ⟨v, hv, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose f hf using hv
  refine ⟨f, ?_⟩
  have he : (A.submatrix f id).row = v := by
    funext i j
    exact congrFun (hf i) j
  rw [he]
  exact hi

set_option maxHeartbeats 800000 in
theorem minor {K : Type} [Field K] {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) :
    ∃ (f : Fin B.rank → Fin m) (g : Fin B.rank → Fin n),
      (Bᵀ.submatrix g f).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := selectRows B
  let C := B.submatrix f id
  have hC : C.rank = B.rank := hf.rank_matrix.trans (Fintype.card_fin _)
  obtain ⟨g, hg⟩ := selectRows Cᵀ
  have he : Cᵀ.rank = B.rank := (Matrix.rank_transpose C).trans hC
  let g' : Fin B.rank → Fin n := g ∘ Fin.cast he.symm
  have hli : LinearIndependent K (Bᵀ.submatrix g' f).row := by
    have hi := hg.comp (Fin.cast he.symm) (Fin.cast_injective _)
    exact hi
  refine ⟨f, g', ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli))

theorem detTransfer (F : Type) [Field F] {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ)
    (hd : (D.map (Int.cast : ℤ → F)).det ≠ 0) :
    (D.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  rw [← Int.cast_det] at hd ⊢
  intro h
  have h0 : D.det = 0 := Int.cast_eq_zero.mp h
  exact hd (by rw [h0, Int.cast_zero])

set_option maxHeartbeats 800000 in
theorem minorBound (F : Type) [Field F] {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin r → Fin m) (g : Fin r → Fin n)
    (hd : (((A.map (Int.cast : ℤ → F))ᵀ).submatrix g f).det ≠ 0) :
    r ≤ (A.map (Int.cast : ℤ → ℚ)).rank := by
  let D := Aᵀ.submatrix g f
  have hq : (D.map (Int.cast : ℤ → ℚ)).det ≠ 0 := detTransfer F D hd
  have hr : (D.map (Int.cast : ℤ → ℚ)).rank = r :=
    (Matrix.rank_of_det_ne_zero hq).trans (Fintype.card_fin r)
  have hl := Matrix.rank_submatrix_le ((A.map (Int.cast : ℤ → ℚ))ᵀ) g f
  exact hr.symm.trans_le (hl.trans_eq (Matrix.rank_transpose _))

theorem rankRedGen (F : Type) [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → F)).rank ≤ (A.map (Int.cast : ℤ → ℚ)).rank := by
  obtain ⟨f, g, hd⟩ := minor (A.map (Int.cast : ℤ → F))
  exact minorBound F A f g hd

theorem rankRed (p : ℕ) [Fact p.Prime] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    matRankOver (ZMod p) A ≤ matRankOver ℚ A := rankRedGen (ZMod p) A

theorem thin {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (h : m ≤ 1 ∨ n ≤ 1) {i : Fin m} {j : Fin n} (hne : A i j ≠ 0) : A.rank = 1 := by
  have hu : A.rank ≤ 1 := h.elim (A.rank_le_height.trans) (A.rank_le_width.trans)
  let D := A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hd : D.det ≠ 0 := by simpa [D, Matrix.det_fin_one] using hne
  have hl := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  change D.rank ≤ A.rank at hl
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hl
  omega

theorem rzero (F : Type) [Field F] {m n : ℕ} :
    matRankOver F (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  change ((0 : Matrix (Fin m) (Fin n) ℤ).map (Int.cast : ℤ → F)).rank = 0
  rw [show (0 : Matrix (Fin m) (Fin n) ℤ).map (Int.cast : ℤ → F) = 0 by ext; simp]
  simp

theorem kd : ∀ k, kleinDiff k * kleinDiff (k+1) = 0 := by
  intro k; cases k with
  | zero => simp [kleinDiff]
  | succ k => cases k <;> simp [kleinDiff]

theorem ld : ∀ k, lens5Diff k * lens5Diff (k+1) = 0 := by
  intro k; cases k with
  | zero => simp [lens5Diff]
  | succ k => cases k <;> simp [lens5Diff]

theorem md : ∀ k, mixedDiff k * mixedDiff (k+1) = 0 := by
  intro k; rcases k with _ | _ | _ | k
  · simp [mixedDiff]
  · ext i j; fin_cases i; fin_cases j
    simp only [mixedDiff, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs <;> omega
  · simp [mixedDiff]
  · simp [mixedDiff]

theorem kr (F : Type) [Field F] [DecidableEq F] : matRankOver F (kleinDiff 1) = if (2 : F) = 0 then 0 else 1 := by
  classical
  change ((kleinDiff 1).map (Int.cast : ℤ → F)).rank = _
  split_ifs with h
  · rw [show (kleinDiff 1).map (Int.cast : ℤ → F) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [kleinDiff, h]]
    simp
  · apply thin _ (Or.inr (by decide)) (i := ⟨0, by decide⟩) (j := ⟨0, by decide⟩)
    simpa [kleinDiff] using h

theorem lr (F : Type) [Field F] [DecidableEq F] : matRankOver F (lens5Diff 1) = if (5 : F) = 0 then 0 else 1 := by
  classical
  change ((lens5Diff 1).map (Int.cast : ℤ → F)).rank = _
  split_ifs with h
  · rw [show (lens5Diff 1).map (Int.cast : ℤ → F) = 0 by ext i j; simp [lens5Diff, h]]
    simp
  · apply thin _ (Or.inr (by decide)) (i := ⟨0, by decide⟩) (j := ⟨0, by decide⟩)
    simpa [lens5Diff] using h

theorem mr1 (F : Type) [Field F] [DecidableEq F] : matRankOver F (mixedDiff 1) = if (2 : F) = 0 then 0 else 1 := by
  classical
  change ((mixedDiff 1).map (Int.cast : ℤ → F)).rank = _
  split_ifs with h
  · rw [show (mixedDiff 1).map (Int.cast : ℤ → F) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [mixedDiff, h]]
    simp
  · apply thin _ (Or.inl (by decide)) (i := ⟨0, by decide⟩) (j := ⟨0, by decide⟩)
    simpa [mixedDiff] using h

theorem mr2 (F : Type) [Field F] [DecidableEq F] : matRankOver F (mixedDiff 2) = if (3 : F) = 0 then 0 else 1 := by
  classical
  change ((mixedDiff 2).map (Int.cast : ℤ → F)).rank = _
  split_ifs with h
  · rw [show (mixedDiff 2).map (Int.cast : ℤ → F) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [mixedDiff, h]]
    simp
  · apply thin _ (Or.inr (by decide)) (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩)
    simpa [mixedDiff] using h

end OMA.P_mo_388747

open OMA.P_mo_388747

theorem OMA.solution : type_of% @OMA.S_mo_388747.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V _ _ _ d h
    obtain ⟨h0, hs⟩ := dims K V d h
    refine ⟨?_, alt _ _ _ h0 hs, ?_⟩
    · intro k; cases k with
      | zero => omega
      | succ k => have := hs k; omega
    · intro N hN
      have he := euler (fun k => finrank K (V k)) (bettiNum K V d) (fun k => finrank K (LinearMap.range (d k))) h0 hs N
      have hz : finrank K (LinearMap.range (d N)) = 0 := by rw [hN, LinearMap.range_zero, finrank_bot]
      rw [hz, Nat.cast_zero, mul_zero] at he
      omega
  · intro p _ c d h
    obtain ⟨hq0, hqs⟩ := ranks ℚ c d h
    obtain ⟨hp0, hps⟩ := ranks (ZMod p) c d h
    refine ⟨fun k => rankRed p (d k), ?_, ?_⟩
    · intro k
      cases k with
      | zero => have := rankRed p (d 0); omega
      | succ k => have := rankRed p (d k); have := rankRed p (d (k+1)); have := hqs k; have := hps k; omega
    · intro m
      have hq := alt c (bettiOver ℚ c d) (fun k => matRankOver ℚ (d k)) hq0 hqs m
      have hp := alt c (bettiOver (ZMod p) c d) (fun k => matRankOver (ZMod p) (d k)) hp0 hps m
      have := rankRed p (d m)
      omega
  · refine ⟨kd, ?_, ?_, ?_, ld, ?_, ?_, ?_⟩
    · have h := (ranks ℚ kleinRanks kleinDiff kd).2 0
      rw [kr, show kleinDiff 0 = 0 by rfl, rzero] at h
      change bettiOver ℚ kleinRanks kleinDiff 1 + (if (2 : ℚ) = 0 then 0 else 1) + 0 = 2 at h
      have hz : (2 : ℚ) ≠ 0 := by decide
      rw [if_neg hz] at h
      omega
    · have h := (ranks (ZMod 2) kleinRanks kleinDiff kd).2 0
      rw [kr, show kleinDiff 0 = 0 by rfl, rzero] at h
      change bettiOver (ZMod 2) kleinRanks kleinDiff 1 + (if (2 : (ZMod 2)) = 0 then 0 else 1) + 0 = 2 at h
      have hz : (2 : (ZMod 2)) = 0 := by decide
      rw [if_pos hz] at h
      omega
    · intro _
      have h := (ranks (ZMod 5) kleinRanks kleinDiff kd).2 0
      rw [kr, show kleinDiff 0 = 0 by rfl, rzero] at h
      change bettiOver (ZMod 5) kleinRanks kleinDiff 1 + (if (2 : (ZMod 5)) = 0 then 0 else 1) + 0 = 2 at h
      have hz : (2 : (ZMod 5)) ≠ 0 := by
        change (↑(2 : ℕ) : ZMod 5) ≠ 0
        intro hh
        have hdiv := (ZMod.natCast_eq_zero_iff 2 5).mp hh
        omega
      rw [if_neg hz] at h
      omega
    · have h := (ranks ℚ lens5Ranks lens5Diff ld).2 0
      rw [lr, show lens5Diff 0 = 0 by rfl, rzero] at h
      change bettiOver ℚ lens5Ranks lens5Diff 1 + (if (5 : ℚ) = 0 then 0 else 1) + 0 = 1 at h
      have hz : (5 : ℚ) ≠ 0 := by decide
      rw [if_neg hz] at h
      omega
    · have h := (ranks (ZMod 2) lens5Ranks lens5Diff ld).2 0
      rw [lr, show lens5Diff 0 = 0 by rfl, rzero] at h
      change bettiOver (ZMod 2) lens5Ranks lens5Diff 1 + (if (5 : (ZMod 2)) = 0 then 0 else 1) + 0 = 1 at h
      have hz : (5 : (ZMod 2)) ≠ 0 := by decide
      rw [if_neg hz] at h
      omega
    · intro _
      have h := (ranks (ZMod 5) lens5Ranks lens5Diff ld).2 0
      rw [lr, show lens5Diff 0 = 0 by rfl, rzero] at h
      change bettiOver (ZMod 5) lens5Ranks lens5Diff 1 + (if (5 : (ZMod 5)) = 0 then 0 else 1) + 0 = 1 at h
      have hz : (5 : (ZMod 5)) = 0 := ZMod.natCast_self 5
      rw [if_pos hz] at h
      omega
  · refine ⟨?_, md, ?_, ?_⟩
    · intro p q _ _ c d h k
      have := (ranks ℚ c d h).2 k
      unfold torsRank
      omega
    · intro p _
      have h := (ranks (ZMod p) mixedRanks mixedDiff md).2 1
      rw [mr1, mr2] at h
      change bettiOver (ZMod p) mixedRanks mixedDiff 2 + _ + _ = 2 at h
      split_ifs at h with h3 h2 <;> try omega
      exfalso
      have : (1 : ZMod p) = 0 := by linear_combination h3 - h2
      exact one_ne_zero this
    · have h := (ranks ℚ mixedRanks mixedDiff md).2 1
      rw [mr1, mr2] at h
      change bettiOver ℚ mixedRanks mixedDiff 2 + (if (3 : ℚ) = 0 then 0 else 1) + (if (2 : ℚ) = 0 then 0 else 1) = 2 at h
      norm_num at h
      unfold torsRank
      rw [mr1, mr2, mr1, mr2]
      have hz2 : (2 : ZMod 2) = 0 := by decide
      have hz3 : (3 : ZMod 3) = 0 := by decide
      simp [hz2, hz3]
      omega

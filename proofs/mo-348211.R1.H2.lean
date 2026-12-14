import OMAReductions.R_mo_348211_R1

-- Credit: @zxcipo753
-- Wang, Weighted Geometric Mean, Minimum Mediated Set, and Optimal Simple
-- Second-Order Cone Representation, Theorem 3.11 gives the mathematical bound.
-- Here the determinant estimate uses expansion in incidence rows.

open Finset Matrix OMA.S_mo_348211

private def entry (u c : ℤ) : ℤ := if u = c then 1 else 0

private lemma row_sum (n : ℕ) (c : Fin n ↪ ℤ) (u : ℤ) (i : Fin n) (h : c i = u) :
    ∑ j : Fin n, entry u (c j) = 1 := by
  subst u
  rw [Fintype.sum_eq_single i]
  · simp [entry]
  · intro j hj
    have hn : c i ≠ c j := fun e => hj (c.injective e.symm)
    simp [entry, hn]

private lemma incidence_det_bound (n : ℕ) (u v : Fin n → ℤ) (c : Fin n ↪ ℤ) :
    |(of (fun i j => entry (u i) (c j) - entry (v i) (c j))).det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      of (fun i j => entry (u i) (c j) - entry (v i) (c j))
    change |M.det| ≤ 1
    by_cases h : ∀ i, (∃ j, c j = u i) ∧ (∃ j, c j = v i)
    · have hv : M *ᵥ (fun _ => (1 : ℤ)) = 0 := by
        funext i
        obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h i
        simp [Matrix.mulVec, dotProduct, M, sum_sub_distrib, row_sum _ _ _ _ ha,
          row_sum _ _ _ _ hb]
      rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, by intro he; simpa using congrFun he 0, hv⟩]
      norm_num
    have hsparse (i : Fin (n+1)) (s : Fin (n+1))
        (hs : ∀ j, j ≠ s → M i j = 0) (ha : |M i s| ≤ 1) : |M.det| ≤ 1 := by
      rw [Matrix.det_succ_row M i, Fintype.sum_eq_single s]
      · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsub : |(M.submatrix i.succAbove s.succAbove).det| ≤ 1 :=
          ih (u ∘ i.succAbove) (v ∘ i.succAbove)
            ⟨c ∘ s.succAbove, c.injective.comp Fin.succAbove_right_injective⟩
        calc
          _ ≤ (1 : ℤ) * 1 := mul_le_mul ha hsub (abs_nonneg _) zero_le_one
          _ = _ := by norm_num
      · intro j hj
        simp [hs j hj]
    simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rcases not_and_or.mp hi with hl | hr
    · have hl' (j : Fin (n+1)) : entry (u i) (c j) = 0 :=
        if_neg (fun e => hl ⟨j,e.symm⟩)
      by_cases hz : ∃ j, c j = v i
      · obtain ⟨s,hs⟩ := hz
        apply hsparse i s
        · intro j hj
          have hne : v i ≠ c j := fun e => hj (c.injective (e.symm.trans hs.symm))
          change entry (u i) (c j) - entry (v i) (c j) = 0
          rw [hl', entry, if_neg hne, sub_zero]
        · change |entry (u i) (c s) - entry (v i) (c s)| ≤ 1
          rw [hl', entry, if_pos hs.symm]
          norm_num
      · have hz' (j : Fin (n+1)) : entry (v i) (c j) = 0 :=
          if_neg (fun e => hz ⟨j,e.symm⟩)
        apply hsparse i 0
        · intro j _
          change entry (u i) (c j) - entry (v i) (c j) = 0
          simp [hl', hz']
        · change |entry (u i) (c 0) - entry (v i) (c 0)| ≤ 1
          simp [hl', hz']
    · have hr' (j : Fin (n+1)) : entry (v i) (c j) = 0 :=
        if_neg (fun e => hr ⟨j,e.symm⟩)
      by_cases hz : ∃ j, c j = u i
      · obtain ⟨s,hs⟩ := hz
        apply hsparse i s
        · intro j hj
          have hne : u i ≠ c j := fun e => hj (c.injective (e.symm.trans hs.symm))
          change entry (u i) (c j) - entry (v i) (c j) = 0
          rw [hr', entry, if_neg hne, sub_zero]
        · change |entry (u i) (c s) - entry (v i) (c s)| ≤ 1
          rw [hr', entry, if_pos hs.symm]
          norm_num
      · have hz' (j : Fin (n+1)) : entry (u i) (c j) = 0 :=
          if_neg (fun e => hz ⟨j,e.symm⟩)
        apply hsparse i 0
        · intro j _
          change entry (u i) (c j) - entry (v i) (c j) = 0
          simp [hr', hz']
        · change |entry (u i) (c 0) - entry (v i) (c 0)| ≤ 1
          simp [hr', hz']

private def midpointMatrix {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => 2 * entry (c i) (c j) - entry (u i) (c j) - entry (v i) (c j)

private lemma midpoint_det_bound {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ) :
    |(midpointMatrix c u v).det| ≤ (2 : ℤ)^n := by
  let L : Matrix (Fin n) (Fin n) ℤ := of (fun i j => entry (c i) (c j) - entry (u i) (c j))
  let R : Matrix (Fin n) (Fin n) ℤ := of (fun i j => entry (c i) (c j) - entry (v i) (c j))
  have heq : midpointMatrix c u v = L + R := by ext i j; simp [midpointMatrix, L, R]; ring
  rw [heq]
  have h := (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap.map_add_univ L R
  change (L+R).det = ∑ s : Finset (Fin n), (of (s.piecewise L R)).det at h
  rw [h]
  calc
    _ ≤ ∑ s : Finset (Fin n), |(of (s.piecewise L R)).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Finset (Fin n), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      have hi : of (s.piecewise L R) =
          of (fun i j => entry (c i) (c j) - entry (s.piecewise u v i) (c j)) := by
        ext i j
        by_cases hm : i ∈ s <;> simp [Finset.piecewise, hm, L, R]
      rw [hi]
      exact incidence_det_bound n c _ _
    _ = (2 : ℤ)^n := by simp

private lemma weighted_entry {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x : ℤ)
    (i : Fin n) (hx : c i = x) : ∑ j : Fin n, entry x (c j) * w j = w i := by
  subst x
  rw [Fintype.sum_eq_single i]
  · simp [entry]
  · intro j hj
    have hn : c i ≠ c j := fun e => hj (c.injective e.symm)
    simp [entry, hn]

private lemma weighted_entry_zero {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x : ℤ)
    (hx : ¬ ∃ i, c i = x) : ∑ j : Fin n, entry x (c j) * w j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hne : x ≠ c j := fun e => hx ⟨j,e.symm⟩
  simp [entry, hne]

private lemma midpoint_mulVec {n : ℕ} (c : Fin n ↪ ℤ) (w u v : Fin n → ℤ) (i : Fin n) :
    (midpointMatrix c u v *ᵥ w) i =
      2 * w i - (∑ j : Fin n, entry (u i) (c j) * w j) -
      (∑ j : Fin n, entry (v i) (c j) * w j) := by
  simp only [Matrix.mulVec, dotProduct, midpointMatrix, of_apply, sub_mul, mul_assoc,
    sum_sub_distrib, ← Finset.mul_sum, weighted_entry c w _ i rfl]

private lemma abs_weighted_entry_le {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x m : ℤ)
    (hm : 0 ≤ m) (h : ∀ i, |w i| ≤ m) : |∑ j : Fin n, entry x (c j) * w j| ≤ m := by
  by_cases hx : ∃ i, c i = x
  · obtain ⟨i,hi⟩ := hx
    rw [weighted_entry c w x i hi]
    exact h i
  · rw [weighted_entry_zero c w x hx, abs_zero]
    exact hm

private lemma midpoint_nonsing {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ)
    (hu : ∀ i, u i < c i) : (midpointMatrix c u v).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnonzero : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i0, hi0⟩ := hnonzero
  obtain ⟨i1, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => |w i|) ⟨i0, Finset.mem_univ i0⟩
  let m := |w i1|
  have hm : 0 < m := (abs_pos.mpr hi0).trans_le (hmax i0 (Finset.mem_univ _))
  have ha : ∀ i, |w i| ≤ m := fun i => hmax i (Finset.mem_univ i)
  let I := (Finset.univ : Finset (Fin n)).filter (fun i => |w i| = m)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image I c
    ⟨i1, by simp [I,m]⟩
  have hwi : |w i| = m := (Finset.mem_filter.mp hi).2
  have hrow := congrFun heq i
  rw [midpoint_mulVec] at hrow
  change 2 * w i - _ - _ = 0 at hrow
  have hcoeff : 2 * w i =
      (∑ j : Fin n, entry (u i) (c j) * w j) + (∑ j : Fin n, entry (v i) (c j) * w j) := by omega
  have habs := abs_add_le (∑ j : Fin n, entry (u i) (c j) * w j)
    (∑ j : Fin n, entry (v i) (c j) * w j)
  rw [← hcoeff, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), hwi] at habs
  have hleft : |∑ j : Fin n, entry (u i) (c j) * w j| = m := by
    have h₁ := abs_weighted_entry_le c w (u i) m hm.le ha
    have h₂ := abs_weighted_entry_le c w (v i) m hm.le ha
    omega
  by_cases hz : ∃ j, c j = u i
  · obtain ⟨j,hj⟩ := hz
    rw [weighted_entry c w _ j hj] at hleft
    have hjI : j ∈ I := by simp [I,hleft]
    exact (lt_irrefl (c i)) ((hmin j hjI).trans_lt (hj ▸ hu i))
  · rw [weighted_entry_zero c w _ hz, abs_zero] at hleft
    omega

theorem OMA.solution : OMA.R_mo_348211_R1.H2 := by
  classical
  intro p q hq hqp hcop m hm
  obtain ⟨A, ⟨hzero, hp, hspan, hmid⟩, hmem, hc⟩ := hm
  let B := (A.erase 0).erase (p : ℤ)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hB : B.card + 2 = m := by
    have h1 := Finset.card_erase_add_one hzero
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hp0,hp⟩)
    dsimp [B]
    omega
  let e := B.equivFin
  let c : Fin B.card ↪ ℤ := ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩
  have hequiv (z : ℤ) : (∃ i, c i = z) ↔ z ∈ B := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hz
      exact ⟨e ⟨z,hz⟩, by simp [c]⟩
  have hmid' (i : Fin B.card) : ∃ y z : ℤ,
      y ∈ A ∧ z ∈ A ∧ y < c i ∧ y + z = 2 * c i := by
    have hi := (hequiv (c i)).mp ⟨i,rfl⟩
    simp only [B, Finset.mem_erase] at hi
    obtain ⟨y,hy,z,hz,hne,he⟩ := hmid _ hi.2.2 hi.2.1 hi.1
    rcases lt_or_gt_of_ne hne with hyz | hzy
    · exact ⟨y,z,hy,hz,by omega,he⟩
    · exact ⟨z,y,hz,hy,by omega,by omega⟩
  choose u v hu hv hlu hsum using hmid'
  let M := midpointMatrix c u v
  have hnz : M.det ≠ 0 := midpoint_nonsing c u v hlu
  have hcq : (q : ℤ) ∈ B := by simp [B, hmem, hqp.ne, hq.ne']
  obtain ⟨iq,hiq⟩ := (hequiv q).mpr hcq
  have hdiff (z : ℤ) (hz : z ∈ A) :
      (p : ℤ) ∣ z - (∑ j : Fin B.card, entry z (c j) * c j) := by
    by_cases h : ∃ j, c j = z
    · obtain ⟨j,hj⟩ := h
      rw [weighted_entry c c z j hj, hj, sub_self]
      simp
    · have hzB := mt (hequiv z).mpr h
      rw [weighted_entry_zero c c z h, sub_zero]
      by_cases h0 : z = 0
      · simp [h0]
      · have hzp : z = (p : ℤ) := by simpa [B,hz,h0] using hzB
        simp [hzp]
  have hMv (i : Fin B.card) : (p : ℤ) ∣ (M *ᵥ c) i := by
    rw [midpoint_mulVec]
    rw [← hsum i]
    have eq : (u i + v i) - (∑ j : Fin B.card, entry (u i) (c j) * c j) -
        (∑ j : Fin B.card, entry (v i) (c j) * c j) =
        (u i - (∑ j : Fin B.card, entry (u i) (c j) * c j)) +
        (v i - (∑ j : Fin B.card, entry (v i) (c j) * c j)) := by ring
    rw [eq]
    exact dvd_add (hdiff _ (hu i)) (hdiff _ (hv i))
  have hAdj : (p : ℤ) ∣ (M.adjugate *ᵥ (M *ᵥ c)) iq := by
    change (p : ℤ) ∣ ∑ j : Fin B.card, M.adjugate iq j * (M *ᵥ c) j
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hMv i) _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hAdj
  change (p : ℤ) ∣ M.det * c iq at hAdj
  rw [hiq] at hAdj
  have hpdiv : p ∣ M.det.natAbs := hcop.symm.dvd_of_dvd_mul_right (by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hAdj)
  have hbound : p ≤ 2 ^ B.card := by
    refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hpdiv).trans ?_
    exact_mod_cast (by simpa [Int.natCast_natAbs] using midpoint_det_bound c u v :
      (M.det.natAbs : ℤ) ≤ (2 : ℤ)^B.card)
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hbound
  omega

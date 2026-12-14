import OMAStatements.S_arxiv_2106_11568

-- Crux: ∀ {R : Type} [CommRing R] (X : ℕ → R) (s : Finset ℕ) (i k : ℕ),
--   i ∉ s → h X (k + 1) (insert i s) = h X (k + 1) s + X i * h X k (insert i s).

open Finset OMA.S_arxiv_2106_11568

private theorem homogeneous_insert {R : Type} [CommRing R] (X : ℕ → R)
    (s : Finset ℕ) (i k : ℕ) (hi : i ∉ s) :
    h X (k + 1) (insert i s) = h X (k + 1) s + X i * h X k (insert i s) := by
  classical
  let A := (insert i s).finsuppAntidiag (k + 1)
  have filter_zero : A.filter (fun e => e i = 0) = s.finsuppAntidiag (k + 1) := by
    ext e
    simp only [A, mem_filter, mem_finsuppAntidiag, sum_insert hi]
    constructor
    · rintro ⟨⟨hsum, hsup⟩, he⟩
      refine ⟨by simpa [he] using hsum, ?_⟩
      intro j hj
      rcases mem_insert.mp (hsup hj) with rfl | hjs
      · exact ((Finsupp.mem_support_iff.mp hj) he).elim
      · exact hjs
    · rintro ⟨hsum, hsup⟩
      have he : e i = 0 := by
        by_contra hne
        exact hi (hsup (Finsupp.mem_support_iff.mpr hne))
      exact ⟨⟨by simpa [he] using hsum, hsup.trans (subset_insert _ _)⟩, he⟩
  have sum_zero :
      (∑ e ∈ A.filter (fun e => e i = 0), ∏ j ∈ insert i s, X j ^ e j) =
        h X (k + 1) s := by
    rw [filter_zero]
    unfold h
    apply sum_congr rfl
    intro e he
    have hz : e i = 0 := by
      by_contra hne
      exact hi ((mem_finsuppAntidiag.mp he).2 (Finsupp.mem_support_iff.mpr hne))
    simp [prod_insert hi, hz]
  let bump (e : ℕ →₀ ℕ) := e + Finsupp.single i 1
  have bump_at (e : ℕ →₀ ℕ) : bump e i = e i + 1 := by
    simp [bump]
  have bump_off (e : ℕ →₀ ℕ) {j : ℕ} (hj : j ≠ i) : bump e j = e j := by
    simp [bump, hj]
  have sum_bump (e : ℕ →₀ ℕ) :
      (∑ j ∈ insert i s, bump e j) = (∑ j ∈ insert i s, e j) + 1 := by
    simp only [sum_insert hi, bump_at]
    have hsum : (∑ j ∈ s, bump e j) = ∑ j ∈ s, e j :=
      sum_congr rfl (fun j hj => bump_off e (by rintro rfl; exact hi hj))
    rw [hsum]
    omega
  have sum_pos :
      (∑ e ∈ A.filter (fun e => ¬ e i = 0), ∏ j ∈ insert i s, X j ^ e j) =
        X i * h X k (insert i s) := by
    unfold h
    rw [mul_sum]
    symm
    refine sum_bij (fun e _ => bump e) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hsum, hsup⟩ := mem_finsuppAntidiag.mp he
      apply mem_filter.mpr
      refine ⟨mem_finsuppAntidiag.mpr ⟨by rw [sum_bump, hsum], ?_⟩, by simp [bump_at]⟩
      intro j hj
      by_contra hnot
      have hji : j ≠ i := by
        rintro rfl
        exact hnot (mem_insert_self _ _)
      have hn : e j ≠ 0 := by
        simpa only [bump_off e hji] using Finsupp.mem_support_iff.mp hj
      exact hnot (hsup (Finsupp.mem_support_iff.mpr hn))
    · intro e _ f _ hef
      exact add_right_cancel hef
    · intro e he
      obtain ⟨he, hpos⟩ := mem_filter.mp he
      obtain ⟨hsum, hsup⟩ := mem_finsuppAntidiag.mp he
      let d := e - Finsupp.single i 1
      have hd : bump d = e := by
        ext j
        by_cases hj : j = i
        · subst j
          have hdi : d i = e i - 1 := by simp [d, Finsupp.tsub_apply]
          rw [bump_at, hdi]
          omega
        · rw [bump_off d hj]
          simp [d, Finsupp.tsub_apply, hj]
      refine ⟨d, mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_tsub.trans hsup⟩, hd⟩
      have ht := sum_bump d
      rw [hd, hsum] at ht
      exact Nat.add_right_cancel ht.symm
    · intro e he
      simp only [prod_insert hi, bump_at, pow_succ]
      have hp : (∏ j ∈ s, X j ^ bump e j) = ∏ j ∈ s, X j ^ e j :=
        prod_congr rfl (fun j hj => by rw [bump_off e (by rintro rfl; exact hi hj)])
      rw [hp]
      ac_rfl
  change (∑ e ∈ A, ∏ j ∈ insert i s, X j ^ e j) = _
  rw [← sum_filter_add_sum_filter_not A (fun e => e i = 0), sum_zero, sum_pos]

private theorem homogeneous_zero {R : Type} [CommRing R] (X : ℕ → R) (s : Finset ℕ) :
    h X 0 s = 1 := by
  simp [h]

private def truncated {R : Type} [CommRing R] (X : ℕ → R) (a l : ℕ) (s : Finset ℕ) : R :=
  if l ≤ a then h X (a - l) s else 0

private theorem truncated_insert {R : Type} [CommRing R] (X : ℕ → R)
    (a l : ℕ) (s : Finset ℕ) (i : ℕ) (hi : i ∉ s) :
    truncated X a l (insert i s) =
      truncated X a l s + X i * truncated X a (l + 1) (insert i s) := by
  by_cases hnext : l + 1 ≤ a
  · have hcur : l ≤ a := by omega
    have hk : a - l = a - (l + 1) + 1 := by omega
    simpa only [truncated, if_pos hcur, if_pos hnext, ← hk] using
      homogeneous_insert X s i (a - (l + 1)) hi
  · by_cases hcur : l ≤ a
    · have hk : a - l = 0 := by omega
      simp [truncated, hcur, hnext, hk, homogeneous_zero]
    · simp [truncated, hcur, hnext]

private theorem homogeneous_right {R : Type} [CommRing R] (X : ℕ → R) (k t : ℕ) :
    h X (k + 1) (Icc 1 (t + 1)) =
      h X (k + 1) (Icc 1 t) + X (t + 1) * h X k (Icc 1 (t + 1)) := by
  have hi : t + 1 ∉ Icc 1 t := by
    simp only [mem_Icc]
    omega
  simpa only [insert_Icc_right_eq_Icc_add_one (by omega : (1 : ℕ) ≤ t + 1)] using
    homogeneous_insert X (Icc 1 t) (t + 1) k hi

private theorem homogeneous_one_interval {R : Type} [CommRing R] (X : ℕ → R) (k : ℕ) :
    h X (k + 1) (Icc 1 1) = X 1 * h X k (Icc 1 1) := by
  have hempty : Icc (1 : ℕ) 0 = ∅ := Icc_eq_empty_of_lt (by omega)
  have hz : h X (k + 1) (Icc 1 0) = 0 := by
    rw [hempty]
    simp [h]
  simpa only [Nat.zero_add, hz, zero_add] using homogeneous_right X k 0

private def diagonalTerm {R : Type} [CommRing R] (X : ℕ → R) (a n l t : ℕ) : R :=
  truncated X a l (Icc t n) * h X l (Icc 1 t)

private theorem diagonal_step {R : Type} [CommRing R] (X : ℕ → R) (a n l t : ℕ)
    (ht : t ≤ n) :
    diagonalTerm X a n l (t + 1) +
        X t * truncated X a (l + 1) (Icc t n) * h X l (Icc 1 t) =
      diagonalTerm X a n l t +
        (match l with
        | 0 => 0
        | j + 1 => X (t + 1) * truncated X a (j + 1) (Icc (t + 1) n) *
            h X j (Icc 1 (t + 1))) := by
  have hi : t ∉ Icc (t + 1) n := by
    simp only [mem_Icc]
    omega
  have hleft : truncated X a l (Icc t n) =
      truncated X a l (Icc (t + 1) n) + X t * truncated X a (l + 1) (Icc t n) := by
    simpa only [insert_Icc_add_one_left_eq_Icc ht] using
      truncated_insert X a l (Icc (t + 1) n) t hi
  cases l with
  | zero =>
      simp only [diagonalTerm, homogeneous_zero, mul_one, add_zero]
      exact hleft.symm
  | succ j =>
      simp only [diagonalTerm]
      rw [homogeneous_right X j t, hleft]
      ring

private theorem diagonal_sums_succ {R : Type} [CommRing R] (X : ℕ → R) (a b n : ℕ)
    (hb : 1 ≤ b) (hbn : b < n) :
    (∑ l ∈ range (b + 1), diagonalTerm X a n l (b + 1 - l)) =
      ∑ l ∈ range b, diagonalTerm X a n l (b - l) := by
  let boundary : ℕ → R
    | 0 => 0
    | j + 1 => X (b - j) * truncated X a (j + 1) (Icc (b - j) n) *
        h X j (Icc 1 (b - j))
  have step (l : ℕ) (hl : l < b) :
      diagonalTerm X a n l (b + 1 - l) + boundary (l + 1) =
        diagonalTerm X a n l (b - l) + boundary l := by
    have htn : b - l ≤ n := by omega
    have he : b + 1 - l = (b - l) + 1 := by omega
    rw [he]
    cases l with
    | zero =>
        simpa only [boundary] using diagonal_step X a n 0 (b - 0) htn
    | succ j =>
        have he' : b - j = (b - (j + 1)) + 1 := by omega
        simpa only [boundary, he'] using diagonal_step X a n (j + 1) (b - (j + 1)) htn
  -- The boundary contribution makes the sums of the first m terms equal.
  have sum_first (m : ℕ) (hm : m ≤ b) :
      (∑ l ∈ range m, diagonalTerm X a n l (b + 1 - l)) + boundary m =
        ∑ l ∈ range m, diagonalTerm X a n l (b - l) := by
    induction m with
    | zero => simp [boundary]
    | succ m ih =>
        simp only [sum_range_succ]
        rw [add_assoc, step m (by omega)]
        calc
          _ = ((∑ l ∈ range m, diagonalTerm X a n l (b + 1 - l)) + boundary m) +
              diagonalTerm X a n m (b - m) := by ac_rfl
          _ = _ := by rw [ih (by omega)]
  have hlast : boundary b = diagonalTerm X a n b 1 := by
    cases b with
    | zero => omega
    | succ j =>
        have he : j + 1 - j = 1 := by omega
        simp only [boundary, he, diagonalTerm, homogeneous_one_interval]
        ac_rfl
  have hcut : b + 1 - b = 1 := by omega
  rw [sum_range_succ, hcut, ← hlast]
  exact sum_first b le_rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11568.main := by
  intro R inst X a b n hb hbn
  change h X a (Icc 1 n) = ∑ l ∈ range b, diagonalTerm X a n l (b - l)
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases hzero : b = 0
      · subst b
        simp [diagonalTerm, truncated, homogeneous_zero]
      · rw [diagonal_sums_succ X a b n (by omega) (by omega)]
        exact ih (by omega) (by omega)

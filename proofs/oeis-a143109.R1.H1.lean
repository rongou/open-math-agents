import OMAReductions.R_oeis_a143109_R1

namespace OMA.P_oeis_a143109_R1_H1

open MvPolynomial OMA.S_oeis_a143109

/-! ## Step 1: Exponent helpers and quotient grid `qRec` -/

private noncomputable def exp2 (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

private lemma exp2_apply_zero (j k : ℕ) : exp2 j k 0 = j := by
  simp [exp2]

private lemma exp2_apply_one (j k : ℕ) : exp2 j k 1 = k := by
  simp [exp2]

private lemma exp2_eta (u : Fin 2 →₀ ℕ) : exp2 (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> simp [exp2]

private lemma exp2_inj {j₁ k₁ j₂ k₂ : ℕ} (h : exp2 j₁ k₁ = exp2 j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · simpa [exp2_apply_zero] using congrArg (fun f => f 0) h
  · simpa [exp2_apply_one] using congrArg (fun f => f 1) h

private lemma exp2_zero : exp2 0 0 = 0 := by
  simp [exp2]

private lemma exp2_sum (j k : ℕ) : (exp2 j k).sum (fun _ n => n) = j + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, exp2_apply_zero, exp2_apply_one]

private lemma eval_monomial_exp2 (x y a : ℝ) (j k : ℕ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.monomial (exp2 j k) a) = a * (x ^ j * y ^ k) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, exp2_apply_zero, exp2_apply_one]
  rfl

private lemma coeff_X0_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 0 : Bivariate) * Q).coeff (exp2 j k) =
      if j = 0 then 0 else Q.coeff (exp2 (j - 1) k) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_zero]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private lemma coeff_X1_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 1 : Bivariate) * Q).coeff (exp2 j k) =
      if k = 0 then 0 else Q.coeff (exp2 j (k - 1)) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_one]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private def qRec (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => qRec c 0 k - c 0 (k + 1)
  | j + 1, 0 => qRec c j 0 - c (j + 1) 0
  | j + 1, k + 1 => qRec c j (k + 1) + qRec c (j + 1) k - c (j + 1) (k + 1)

private lemma qRec_eq (c : ℕ → ℕ → ℝ) (j k : ℕ) (hne : ¬ (j = 0 ∧ k = 0)) :
    qRec c j k =
      (if j = 0 then 0 else qRec c (j - 1) k) +
      (if k = 0 then 0 else qRec c j (k - 1)) - c j k := by
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd ⟨rfl, rfl⟩ hne
    | succ k => simp [qRec]
  | succ j =>
    cases k with
    | zero => simp [qRec]
    | succ k => simp [qRec]

private noncomputable def Qpoly (c : ℕ → ℕ → ℝ) (d : ℕ) : Bivariate :=
  ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1),
    MvPolynomial.monomial (exp2 j (m - j)) (qRec c j (m - j))

private lemma Qpoly_coeff (c : ℕ → ℕ → ℝ) (d j k : ℕ) :
    (Qpoly c d).coeff (exp2 j k) = if j + k < d then qRec c j k else 0 := by
  unfold Qpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hlt : j + k < d
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single (j + k)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · intro m _ hm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hlt)
  · rw [if_neg hlt]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    apply Finset.sum_eq_zero
    intro j' hj'
    rw [Finset.mem_range] at hj'
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := exp2_inj h
    omega

private lemma qRec_eq_zero_top (r : Bivariate) (hr0 : r.coeff 0 = 0)
    (heval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) :
    let c := fun j k => r.coeff (exp2 j k)
    let d := r.totalDegree
    ∀ j ≤ d, qRec c j (d - j) = 0 := by
  intro c d
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let Q := Qpoly c d
  let H : Bivariate := r - 1 - (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * Q
  have hH_coeff : ∀ j k : ℕ, H.coeff (exp2 j k) =
      if j + k = d then -qRec c j k else 0 := by
    intro j k
    have hmul : ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) =
        (if j = 0 then 0 else Q.coeff (exp2 (j - 1) k)) +
        (if k = 0 then 0 else Q.coeff (exp2 j (k - 1))) - Q.coeff (exp2 j k) := by
      have hdist : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q =
          MvPolynomial.X 0 * Q + MvPolynomial.X 1 * Q - Q := by ring
      rw [hdist, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
    have h1 : (1 : Bivariate).coeff (exp2 j k) = if j = 0 ∧ k = 0 then 1 else 0 := by
      rw [show (1 : Bivariate) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.coeff_monomial]
      by_cases hjk : j = 0 ∧ k = 0
      · rw [if_pos hjk, if_pos (by rw [hjk.1, hjk.2, exp2_zero])]
      · rw [if_neg hjk, if_neg]
        intro h
        apply hjk
        have := exp2_inj (exp2_zero.trans h)
        exact ⟨this.1.symm, this.2.symm⟩
    change r.coeff (exp2 j k) - (1 : Bivariate).coeff (exp2 j k) -
      ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) = _
    rw [hmul, h1, Qpoly_coeff, Qpoly_coeff, Qpoly_coeff]
    rcases lt_trichotomy (j + k) d with hlt | heq | hgt
    · have hne_d : j + k ≠ d := by omega
      simp only [hlt, hne_d, ↓reduceIte]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        have hr0' : r.coeff (exp2 0 0) = 0 := by rwa [exp2_zero]
        simp [hr0', qRec]
      · simp only [hjk, ↓reduceIte]
        have hq := qRec_eq c j k hjk
        by_cases hj : j = 0
        · subst hj
          have hk : k ≠ 0 := by omega
          simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · by_cases hk : k = 0
          · subst hk
            simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
          · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
              ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      simp only [heq, hne, lt_irrefl, ↓reduceIte]
      have hq := qRec_eq c j k hne
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := by omega
        simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
        dsimp only [c] at hq; linarith
      · by_cases hk : k = 0
        · subst hk
          simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
            ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      have hne_d : j + k ≠ d := by omega
      have hnotlt : ¬ (j + k < d) := by omega
      have hr_zero : r.coeff (exp2 j k) = 0 := by
        by_contra hnz
        have hmem : exp2 j k ∈ r.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle := MvPolynomial.le_totalDegree hmem
        rw [exp2_sum] at hle
        omega
      have h1_not : ¬ (j - 1 + k < d) := by omega
      have h2_not : ¬ (j + (k - 1) < d) := by omega
      simp [hr_zero, hne, hne_d, hnotlt, h1_not, h2_not]
  have hH_eq : H = ∑ j ∈ Finset.range (d + 1),
      MvPolynomial.monomial (exp2 j (d - j)) (-qRec c j (d - j)) := by
    ext u
    rw [← exp2_eta u, hH_coeff (u 0) (u 1), MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hsum : u 0 + u 1 = d
    · rw [if_pos hsum, Finset.sum_eq_single (u 0)]
      · have : d - u 0 = u 1 := by omega
        simp [this]
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      symm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (-qRec c j (d - j))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) = 0 := by
    intro n
    let t : ℝ := n
    have ht1 : t + 1 ≠ 0 := by positivity
    have hxy : t / (t + 1) + 1 / (t + 1) = 1 := by field_simp [ht1]
    have hH0 : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = 0 := by
      simp only [H, map_sub, map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, heval _ _ hxy]
      rw [hxy]
      ring
    have hH_val : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = P.eval t / (t + 1) ^ d := by
      rw [hH_eq, map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [eval_monomial_exp2, Polynomial.eval_monomial, div_pow, div_pow, one_pow]
      have hpow : (t + 1) ^ j * (t + 1) ^ (d - j) = (t + 1) ^ d := by
        rw [← pow_add, show j + (d - j) = d by omega]
      field_simp [ht1]
      rw [← hpow]
      ring
    rw [hH_val] at hH0
    exact (div_eq_zero_iff.mp hH0).resolve_right (pow_ne_zero d ht1)
  have hP_zero : P = 0 := by
    by_contra hPne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hScard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval n
    have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro j hj
  have hcoeff : P.coeff j = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff; linarith
  · intro j' _ hj'; exact if_neg hj'
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Step 2: Sign grid and 18-state local potential proof -/

private inductive Sign
  | N | Z | P
  deriving DecidableEq

private noncomputable def sgn (x : ℝ) : Sign :=
  if 0 < x then .P else if x < 0 then .N else .Z

private def validStep (a0 a1 b : Sign) : Bool :=
  match b with
  | .P => a0 == .P || a1 == .P
  | .Z => !(a0 == .N && a1 != .P) && !(a1 == .N && a0 != .P)
  | .N => true

private def isSink (a0 a1 b : Sign) : Bool :=
  match b with
  | .N => a0 != .N && a1 != .N
  | .Z => a0 != .N && a1 != .N && (a0 == .P || a1 == .P)
  | .P => false

private def w1 : Sign → Sign → ℤ
  | .P, .P => 2
  | .N, .N => 2
  | .P, .Z => 1
  | .Z, .P => 1
  | .N, .Z => 1
  | .Z, .N => 1
  | _, _ => 0

private def hState : Sign → Sign → Bool → ℤ
  | .N, .N, _ => 0
  | .N, .Z, _ => 1
  | .N, .P, _ => 2
  | .Z, .N, _ => 1
  | .Z, .Z, false => 0
  | .Z, .Z, true => 2
  | .Z, .P, _ => 1
  | .P, .N, _ => 2
  | .P, .Z, _ => 1
  | .P, .P, _ => 0

private lemma hState_step (ap bp a b : Sign) (hp : Bool) (hv : validStep ap a b = true) :
    hState a b (hp || a == .P) ≤
      hState ap bp hp + w1 bp b - w1 ap a + if isSink ap a b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases a <;> cases b <;> cases hp <;> decide

private lemma hState_end (ap bp b : Sign) (hv : validStep ap .Z b = true) :
    2 ≤ hState ap bp true + w1 bp b + w1 b .Z - w1 ap .Z + if isSink ap .Z b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases b <;> decide

private lemma final_term_nonneg (a0 a1 : Sign) (hv : validStep a0 a1 .Z = true) :
    0 ≤ (if isSink a0 a1 .Z then (4 : ℤ) else 0) - w1 a0 a1 := by
  revert hv
  cases a0 <;> cases a1 <;> decide

private lemma validStep_of_ineq {x y z : ℝ} (h : z ≤ x + y) :
    validStep (sgn x) (sgn y) (sgn z) = true := by
  unfold sgn
  split_ifs <;> simp [validStep] <;> linarith

private lemma lt_of_isSink {x y z : ℝ} (hs : isSink (sgn x) (sgn y) (sgn z) = true) :
    z < x + y := by
  unfold sgn at hs
  split_ifs at hs <;> simp [isSink] at hs <;> linarith

private def leftVal (f : ℕ → Sign) (j : ℕ) : Sign :=
  if j = 0 then .Z else f (j - 1)

private def phi2 (f : ℕ → Sign) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 2), w1 (leftVal f j) (f j)

private def hasP (f : ℕ → Sign) : ℕ → Bool
  | 0 => false
  | k + 1 => hasP f k || (f k == .P)

private lemma hasP_eq_true (f : ℕ → Sign) :
    ∀ k : ℕ, hasP f k = true ↔ ∃ j < k, f j = .P
  | 0 => by simp [hasP]
  | k + 1 => by
    simp only [hasP, Bool.or_eq_true, beq_iff_eq, hasP_eq_true f k]
    constructor
    · rintro (⟨j, hj, hf⟩ | hk)
      · exact ⟨j, by omega, hf⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨j, hj, hf⟩
      by_cases hjk : j = k
      · right; rwa [← hjk]
      · left; exact ⟨j, by omega, hf⟩

private lemma step_potential_bound (f g : ℕ → Sign) (m : ℕ)
    (hf_tail : f m = .Z) (hg_tail : g (m + 1) = .Z)
    (hvalid : ∀ j ≤ m, validStep (leftVal f j) (f j) (g j) = true)
    (hP : ∃ j < m, f j = .P) :
    2 ≤ phi2 g m - phi2 f (m - 1) +
      4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) := by
  -- Note: for m >= 1, phi2 f (m - 1) = sum_{j < m + 1} w1 (leftVal f j) (f j)
  have hm_pos : 1 ≤ m := by obtain ⟨j, hj, _⟩ := hP; omega
  have hprefix : ∀ k ≤ m,
      hState (leftVal f k) (leftVal g k) (hasP f k) ≤
        ∑ j ∈ Finset.range k,
          (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
            if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) := by
    intro k hk
    induction k with
    | zero => simp [leftVal, hasP, hState]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := hState_step (leftVal f k) (leftVal g k) (f k) (g k) (hasP f k)
        (hvalid k (by omega))
      have hih := ih (by omega)
      have hl1 : leftVal f (k + 1) = f k := by simp [leftVal]
      have hl2 : leftVal g (k + 1) = g k := by simp [leftVal]
      rw [hl1, hl2]
      exact hstep.trans (by linarith)
  have hpm := hprefix m le_rfl
  have hhasP : hasP f m = true := (hasP_eq_true f m).mpr hP
  rw [hhasP] at hpm
  have hv_last : validStep (leftVal f m) .Z (g m) = true := by
    have := hvalid m le_rfl
    rwa [hf_tail] at this
  have hend := hState_end (leftVal f m) (leftVal g m) (g m) hv_last
  have hsum_eq :
      phi2 g m - phi2 f (m - 1) +
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
      (∑ j ∈ Finset.range m,
        (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
          if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0)) +
      (w1 (leftVal g m) (g m) + w1 (g m) .Z - w1 (leftVal f m) .Z +
        if isSink (leftVal f m) .Z (g m) then (4 : ℤ) else 0) := by
    have hm1 : m - 1 + 2 = m + 1 := by omega
    have hcard :
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
        ∑ j ∈ Finset.range (m + 1), if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hm1, hcard, Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) (m + 1),
      Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) m,
      Finset.sum_range_succ (fun j => w1 (leftVal f j) (f j)) m,
      Finset.sum_range_succ (fun j => if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) m]
    have hlg : leftVal g (m + 1) = g m := by simp [leftVal]
    rw [hlg, hg_tail, hf_tail]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsum_eq]
  linarith

private lemma final_potential_bound (f : ℕ → Sign) (d : ℕ) (hd : 1 ≤ d)
    (hf_tail : f d = .Z)
    (hvalid : ∀ j ≤ d, validStep (leftVal f j) (f j) .Z = true)
    (hP : ∃ j < d, f j = .P) :
    6 ≤ 4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
      phi2 f (d - 1) := by
  let term : ℕ → ℤ := fun j =>
    (if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0) - w1 (leftVal f j) (f j)
  have hsum :
      4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
        phi2 f (d - 1) = ∑ j ∈ Finset.range (d + 1), term j := by
    have hd1 : d - 1 + 2 = d + 1 := by omega
    have hcard :
        4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) =
        ∑ j ∈ Finset.range (d + 1), if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hd1, hcard, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hnn : ∀ j ∈ Finset.range (d + 1), 0 ≤ term j := by
    intro j hj
    exact final_term_nonneg _ _ (hvalid j (by rw [Finset.mem_range] at hj; omega))
  let nz := (Finset.range d).filter (fun j => f j ≠ .Z)
  have hnz_ne : nz.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := hP
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hfj]⟩⟩
  let jL := nz.min' hnz_ne
  let jR := nz.max' hnz_ne
  have hjL_mem : jL ∈ nz := nz.min'_mem hnz_ne
  have hjR_mem : jR ∈ nz := nz.max'_mem hnz_ne
  have hjL_lt : jL < d := Finset.mem_range.mp (Finset.mem_filter.mp hjL_mem).1
  have hjR_lt : jR < d := Finset.mem_range.mp (Finset.mem_filter.mp hjR_mem).1
  have hjL_ne : f jL ≠ .Z := (Finset.mem_filter.mp hjL_mem).2
  have hjR_ne : f jR ≠ .Z := (Finset.mem_filter.mp hjR_mem).2
  have hjL_left : leftVal f jL = .Z := by
    unfold leftVal
    split_ifs with h0
    · rfl
    · by_contra hnz'
      have hmem : jL - 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.min'_le (jL - 1) hmem
      omega
  have hjR_right : f (jR + 1) = .Z := by
    by_cases htop : jR + 1 = d
    · rwa [htop]
    · by_contra hnz'
      have hmem : jR + 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.le_max' (jR + 1) hmem
      omega
  have hfL_P : f jL = .P := by
    have hv := hvalid jL (by omega)
    rw [hjL_left] at hv
    cases h : f jL <;> simp [h, validStep] at hv hjL_ne ⊢
  have hfR_P : f jR = .P := by
    have hv := hvalid (jR + 1) (by omega)
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    rw [hlr, hjR_right] at hv
    cases h : f jR <;> simp [h, validStep] at hv hjR_ne ⊢
  have htermL : term jL = 3 := by
    simp [term, hjL_left, hfL_P, isSink, w1]
  have htermR : term (jR + 1) = 3 := by
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    simp [term, hlr, hfR_P, hjR_right, isSink, w1]
  have hleLR : jL ≤ jR := nz.min'_le jR hjR_mem
  have hneLR : jL ≠ jR + 1 := by omega
  have hsub : ({jL, jR + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hle_sum : ∑ j ∈ ({jL, jR + 1} : Finset ℕ), term j ≤ ∑ j ∈ Finset.range (d + 1), term j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
  rw [Finset.sum_pair hneLR, htermL, htermR] at hle_sum
  omega

/-! ## Step 3: Main theorem (D'Angelo–Kos–Riehl sharp degree bound) -/

theorem main_proof : OMA.R_oeis_a143109_R1.H1 := by
  intro r hnonneg hr0 heval
  let c : ℕ → ℕ → ℝ := fun j k => r.coeff (exp2 j k)
  let d : ℕ := r.totalDegree
  have htop_zero : ∀ j ≤ d, qRec c j (d - j) = 0 := qRec_eq_zero_top r hr0 heval
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let D : ℕ → ℕ → Sign := fun m j => if j ≤ m then sgn (qRec c j (m - j)) else .Z
  have hD_tail : ∀ m, D m (m + 1) = .Z := fun m => if_neg (by omega)
  have hD_top : ∀ j, D d j = .Z := by
    intro j
    unfold D
    split_ifs with hj
    · rw [htop_zero j hj]; simp [sgn]
    · rfl
  have hD_zero : phi2 (D 0) 0 = 2 := by
    unfold phi2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h00 : D 0 0 = .P := by simp [D, qRec, sgn]
    have h01 : D 0 1 = .Z := hD_tail 0
    simp [leftVal, h00, h01, w1]
  have hvalid : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      validStep (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true := by
    intro m hm j hj
    have hq := qRec_eq c j (m - j) (by omega)
    have hc_nn : 0 ≤ c j (m - j) := hnonneg (exp2 j (m - j))
    have hineq : qRec c j (m - j) ≤
        (if j = 0 then 0 else qRec c (j - 1) (m - j)) +
        (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by linarith
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3]
    exact validStep_of_ineq hineq
  have hsink_mem : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true →
      exp2 j (m - j) ∈ r.support := by
    intro m hm j hj hs
    have hq := qRec_eq c j (m - j) (by omega)
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3] at hs
    have hlt := lt_of_isSink hs
    have hc_pos : 0 < c j (m - j) := by linarith
    exact MvPolynomial.mem_support_iff.mpr (ne_of_gt hc_pos)
  -- At least one P on diagonal d - 1
  have hP_top : ∃ j < d, D (d - 1) j = .P := by
    have hne : r.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hr0' : r = 0 := MvPolynomial.support_eq_empty.mp hempty
      have h1 := heval 1 0 (by norm_num)
      rw [hr0', map_zero] at h1
      norm_num at h1
    obtain ⟨u, hu_mem, hu_deg⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdu : u 0 + u 1 = d := by
      have hsup : r.totalDegree = r.support.sup' hne (fun s => s.sum fun _ e => e) := by
        rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
      have hsum : u.sum (fun _ e => e) = u 0 + u 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    let j := u 0
    have hj_le : j ≤ d := by omega
    have hc_pos : 0 < c j (d - j) := by
      have hne0 : r.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu_mem
      have hge0 : 0 ≤ r.coeff u := hnonneg u
      have hu_eq : exp2 j (d - j) = u := by
        rw [show d - j = u 1 by omega]
        exact exp2_eta u
      change 0 < r.coeff (exp2 j (d - j))
      rw [hu_eq]
      exact lt_of_le_of_ne hge0 (Ne.symm hne0)
    have hq := qRec_eq c j (d - j) (by omega)
    rw [htop_zero j hj_le] at hq
    have hpos_sum : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j)) +
        (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
    by_cases h1 : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j))
    · have hj0 : j ≠ 0 := by intro h; simp [h] at h1
      simp only [hj0, ↓reduceIte] at h1
      refine ⟨j - 1, by omega, ?_⟩
      simp [D, show j - 1 ≤ d - 1 by omega, show d - 1 - (j - 1) = d - j by omega, sgn, h1]
    · have h2 : 0 < (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
      have hdj : d - j ≠ 0 := by intro h; simp [h] at h2
      simp only [hdj, ↓reduceIte] at h2
      refine ⟨j, by omega, ?_⟩
      simp [D, show j ≤ d - 1 by omega, show d - 1 - j = d - j - 1 by omega, sgn, h2]
  -- Downward propagation: every diagonal m < d has at least one P
  have hP_all : ∀ k : ℕ, k ≤ d - 1 → ∃ j < d - k, D (d - 1 - k) j = .P := by
    intro k hk
    induction k with
    | zero => simpa using hP_top
    | succ k ih =>
      obtain ⟨j, hj, hDj⟩ := ih (by omega)
      have hv := hvalid (d - 1 - k) (by omega) j (by omega)
      rw [hDj] at hv
      simp only [validStep, Bool.or_eq_true, beq_iff_eq] at hv
      have hsub : d - 1 - k - 1 = d - 1 - (k + 1) := by omega
      rw [hsub] at hv
      rcases hv with hl | hr
      · by_cases hj0 : j = 0
        · simp [leftVal, hj0] at hl
        · simp only [leftVal, hj0, ↓reduceIte] at hl
          exact ⟨j - 1, by omega, hl⟩
      · by_cases hlt : j < d - (k + 1)
        · exact ⟨j, hlt, hr⟩
        · have : D (d - 1 - (k + 1)) j = .Z := by simp [D, show ¬ (j ≤ d - 1 - (k + 1)) by omega]
          rw [this] at hr; cases hr
  have hP_diag : ∀ m < d, ∃ j < m + 1, D m j = .P := by
    intro m hm
    have h := hP_all (d - 1 - m) (by omega)
    simpa [show d - (d - 1 - m) = m + 1 by omega, show d - 1 - (d - 1 - m) = m by omega] using h
  -- Define sink count on diagonal m (1 ≤ m ≤ d)
  let sinksOn (m : ℕ) : ℕ :=
    ((Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)).card
  -- Telescoping bound on diagonals 1 .. d - 1
  have htele : ∀ t ≤ d - 1,
      2 * (t : ℤ) ≤ phi2 (D t) t - phi2 (D 0) 0 +
        4 * (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hih := ih (by omega)
      have hstep := step_potential_bound (D t) (D (t + 1)) (t + 1)
        (hD_tail t) (hD_tail (t + 1)) (hvalid (t + 1) (by omega)) (hP_diag t (by omega))
      have hIcc : ∑ m ∈ Finset.Icc 1 (t + 1), (sinksOn m : ℤ) =
          (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) + (sinksOn (t + 1) : ℤ) := by
        rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hIcc]
      push_cast
      simp only [sinksOn, Nat.add_sub_cancel] at hstep ⊢
      linarith
  have hmid := htele (d - 1) le_rfl
  rw [hD_zero] at hmid
  have hfin : 6 ≤ 4 * (sinksOn d : ℤ) - phi2 (D (d - 1)) (d - 1) := by
    have hv_d : ∀ j ≤ d, validStep (leftVal (D (d - 1)) j) (D (d - 1) j) .Z = true := by
      intro j hj
      have := hvalid d hd_pos j hj
      rwa [hD_top j] at this
    have hP_d : ∃ j < d, D (d - 1) j = .P := hP_top
    have hf := final_potential_bound (D (d - 1)) d hd_pos
      (by simpa [show d - 1 + 1 = d by omega] using hD_tail (d - 1)) hv_d hP_d
    have hEq : sinksOn d =
        ((Finset.range (d + 1)).filter fun j => isSink (leftVal (D (d - 1)) j) (D (d - 1) j) .Z).card := by
      simp only [sinksOn, hD_top]
    rwa [← hEq] at hf
  have htot_sinks : 2 * (d : ℤ) + 6 ≤ 4 * (∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ)) := by
    have hIcc : ∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ) =
        (∑ m ∈ Finset.Icc 1 (d - 1), (sinksOn m : ℤ)) + (sinksOn d : ℤ) := by
      rw [show Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp; omega), add_comm]
    rw [hIcc]
    have hd_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hd_cast] at hmid
    linarith
  -- Total sinks across diagonals 1..d is at most r.support.card
  have hsinks_le_card : (∑ m ∈ Finset.Icc 1 d, sinksOn m) ≤ r.support.card := by
    let S := (Finset.Icc 1 d).sigma fun m =>
      (Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)
    have hScard : S.card = ∑ m ∈ Finset.Icc 1 d, sinksOn m := by
      rw [Finset.card_sigma]
    rw [← hScard]
    let f : (Σ _ : ℕ, ℕ) → (Fin 2 →₀ ℕ) := fun p => exp2 p.2 (p.1 - p.2)
    have hmaps : ∀ p ∈ S, f p ∈ r.support := by
      intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
      exact hsink_mem p.1 hp.1.1 p.2 (by omega) hp.2.2
    have hinj : Set.InjOn f S := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp hq
      obtain ⟨h2, h12⟩ := exp2_inj heq
      have h1 : p.1 = q.1 := by omega
      cases p; cases q
      dsimp only at h1 h2
      subst h1; subst h2; rfl
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have hsinks_le_int : (∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ)) ≤ (r.support.card : ℤ) := by
    exact_mod_cast hsinks_le_card
  change (d : ℤ) ≤ 2 * (r.support.card : ℤ) - 3
  omega

end OMA.P_oeis_a143109_R1_H1

theorem OMA.solution : OMA.R_oeis_a143109_R1.H1 :=
  OMA.P_oeis_a143109_R1_H1.main_proof

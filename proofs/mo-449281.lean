import OMAStatements.S_mo_449281

namespace OMA.P_mo_449281

open OMA.S_mo_449281

/-! ### Section 1: Diagonal Matrix Action & Torus Trace -/

private lemma pair2_lt_asymm {n : ℕ} {p q : Pair2 n} (h1 : Pair2.lt p q) (h2 : Pair2.lt q p) :
    False := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact lt_asymm h1 h2
  · exact ne_of_lt h1 h2a.symm
  · exact ne_of_lt h2 h1a.symm
  · exact lt_asymm h1b h2b

private lemma pair2_lt_irrefl {n : ℕ} (p : Pair2 n) : ¬ Pair2.lt p p :=
  fun h => pair2_lt_asymm h h

private lemma minor2_diagonal {n : ℕ} (d : Fin n → ℂ) (p q : Pair2 n) :
    minor2 (Matrix.diagonal d) p q = if p = q then d p.1.1 * d p.1.2 else 0 := by
  unfold minor2
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [hne, hne.symm]
  · rw [if_neg hpq]
    have h1 : Matrix.diagonal d p.1.1 q.1.1 * Matrix.diagonal d p.1.2 q.1.2 = 0 := by
      by_cases h11 : p.1.1 = q.1.1
      · have h22 : p.1.2 ≠ q.1.2 := fun h22 => hpq (Subtype.ext (Prod.ext h11 h22))
        simp [h22]
      · simp [h11]
    have h2 : Matrix.diagonal d p.1.1 q.1.2 * Matrix.diagonal d p.1.2 q.1.1 = 0 := by
      by_cases h12 : p.1.1 = q.1.2
      · have h21 : p.1.2 ≠ q.1.1 := by
          intro h21
          have hp := p.2
          have hq := q.2
          rw [h12, h21] at hp
          exact lt_asymm hp hq
        simp [h21]
      · simp [h12]
    rw [h1, h2, sub_self]

private lemma ext22Matrix_diagonal {n : ℕ} (d : Fin n → ℂ) (P Q : Ext22Basis n) :
    ext22Matrix (Matrix.diagonal d) P Q =
      if P = Q then d P.1.1.1.1 * d P.1.1.1.2 * d P.1.2.1.1 * d P.1.2.1.2 else 0 := by
  unfold ext22Matrix
  rw [minor2_diagonal, minor2_diagonal, minor2_diagonal, minor2_diagonal]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [if_pos rfl]
    have hne : P.1.1 ≠ P.1.2 := fun h => pair2_lt_irrefl P.1.1 (by
      have hP := P.2
      rw [← h] at hP
      exact hP)
    rw [if_pos rfl, if_pos rfl, if_neg hne, if_neg hne.symm]
    ring
  · rw [if_neg hPQ]
    have h1 : (if P.1.1 = Q.1.1 then d P.1.1.1.1 * d P.1.1.1.2 else 0) *
              (if P.1.2 = Q.1.2 then d P.1.2.1.1 * d P.1.2.1.2 else 0) = 0 := by
      by_cases h11 : P.1.1 = Q.1.1
      · have h22 : P.1.2 ≠ Q.1.2 := fun h22 => hPQ (Subtype.ext (Prod.ext h11 h22))
        simp [h22]
      · simp [h11]
    have h2 : (if P.1.1 = Q.1.2 then d P.1.1.1.1 * d P.1.1.1.2 else 0) *
              (if P.1.2 = Q.1.1 then d P.1.2.1.1 * d P.1.2.1.2 else 0) = 0 := by
      by_cases h12 : P.1.1 = Q.1.2
      · have h21 : P.1.2 ≠ Q.1.1 := by
          intro h21
          have hP := P.2
          have hQ := Q.2
          rw [h12, h21] at hP
          exact pair2_lt_asymm hP hQ
        simp [h21]
      · simp [h12]
    rw [h1, h2, sub_self]

private lemma ext22Act_diagonal {n : ℕ} (d : Fin n → ℂ) (v : Ext22 n) (P : Ext22Basis n) :
    ext22Act (Matrix.diagonal d) v P =
      d P.1.1.1.1 * d P.1.1.1.2 * d P.1.2.1.1 * d P.1.2.1.2 * v P := by
  unfold ext22Act
  have hterm : ∀ Q : Ext22Basis n, ext22Matrix (Matrix.diagonal d) P Q * v Q =
      if P = Q then d P.1.1.1.1 * d P.1.1.1.2 * d P.1.2.1.1 * d P.1.2.1.2 * v P else 0 := by
    intro Q
    rw [ext22Matrix_diagonal]
    by_cases h : P = Q
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private lemma trace_ext22_diagonal {n : ℕ} (d : Fin n → ℂ) :
    ∑ P : Ext22Basis n, ext22Matrix (Matrix.diagonal d) P P = ext22Char d := by
  unfold ext22Char
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ext22Matrix_diagonal, if_pos rfl]

private lemma hw_diagonal_action {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℂ) :
    ext22Act (Matrix.diagonal d) (fun P => if P = hwBasis n hn then 1 else 0) =
      fun P => if P = hwBasis n hn then
        d ⟨0, by omega⟩ ^ 2 * d ⟨1, by omega⟩ * d ⟨2, by omega⟩ else 0 := by
  funext P
  rw [ext22Act_diagonal]
  by_cases h : P = hwBasis n hn
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_one]
    dsimp [hwBasis]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

/-! ### Section 2: Part (1) — No Nonzero SU(n)-Fixed Vectors -/

private def weightAt {n : ℕ} (P : Ext22Basis n) (k : Fin n) : ℕ :=
  (if P.1.1.1.1 = k then 1 else 0) + (if P.1.1.1.2 = k then 1 else 0) +
  (if P.1.2.1.1 = k then 1 else 0) + (if P.1.2.1.2 = k then 1 else 0)

private lemma weightAt_le_two {n : ℕ} (P : Ext22Basis n) (k : Fin n) : weightAt P k ≤ 2 := by
  unfold weightAt
  have h1 : P.1.1.1.1 ≠ P.1.1.1.2 := ne_of_lt P.1.1.2
  have h2 : P.1.2.1.1 ≠ P.1.2.1.2 := ne_of_lt P.1.2.2
  split_ifs <;> omega

private lemma sum_weightAt {n : ℕ} (P : Ext22Basis n) : ∑ k : Fin n, weightAt P k = 4 := by
  unfold weightAt
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private noncomputable def pythZ : ℂ := ⟨(3 : ℝ) / 5, (4 : ℝ) / 5⟩

private lemma star_pythZ : star pythZ = ⟨(3 : ℝ) / 5, -((4 : ℝ) / 5)⟩ := by
  apply Complex.ext <;> simp [pythZ]

private lemma star_pythZ_mul : star pythZ * pythZ = 1 := by
  rw [star_pythZ]
  apply Complex.ext <;> simp [pythZ] <;> ring

private lemma pythZ_mul_star : pythZ * star pythZ = 1 := by
  rw [mul_comm, star_pythZ_mul]

private lemma pythZ_ne_one : pythZ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [pythZ] at him

private lemma star_pythZ_ne_one : star pythZ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [star_pythZ] at him
  simp at him

private lemma pythZ_sq_ne_one : pythZ * pythZ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [pythZ] at him
  norm_num at him

private lemma star_pythZ_sq_ne_one : star pythZ * star pythZ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [star_pythZ] at him
  simp at him
  norm_num at him

private lemma pythZ_pow_ne_one {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hne : a ≠ b) :
    pythZ ^ a * (star pythZ) ^ b ≠ 1 := by
  rcases a with _ | _ | _ | a
  · rcases b with _ | _ | _ | b
    · exact absurd rfl hne
    · simpa using star_pythZ_ne_one
    · simpa [sq] using star_pythZ_sq_ne_one
    · omega
  · rcases b with _ | _ | _ | b
    · simpa using pythZ_ne_one
    · exact absurd rfl hne
    · have : pythZ ^ 1 * (star pythZ) ^ 2 = star pythZ := by
        calc pythZ ^ 1 * (star pythZ) ^ 2 = (pythZ * star pythZ) * star pythZ := by ring
          _ = 1 * star pythZ := by rw [pythZ_mul_star]
          _ = star pythZ := one_mul _
      rw [this]
      exact star_pythZ_ne_one
    · omega
  · rcases b with _ | _ | _ | b
    · simpa [sq] using pythZ_sq_ne_one
    · have : pythZ ^ 2 * (star pythZ) ^ 1 = pythZ := by
        calc pythZ ^ 2 * (star pythZ) ^ 1 = pythZ * (pythZ * star pythZ) := by ring
          _ = pythZ * 1 := by rw [pythZ_mul_star]
          _ = pythZ := mul_one _
      rw [this]
      exact pythZ_ne_one
    · exact absurd rfl hne
    · omega
  · omega

private noncomputable def diagSUFun {n : ℕ} (i j : Fin n) : Fin n → ℂ :=
  fun k => if k = i then pythZ else if k = j then star pythZ else 1

private lemma diagSU_isSU {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsSU (Matrix.diagonal (diagSUFun i j)) := by
  constructor
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hfun : (fun k => star (diagSUFun i j) k * diagSUFun i j k) = fun _ => 1 := by
      funext k
      change star (diagSUFun i j k) * diagSUFun i j k = 1
      unfold diagSUFun
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl]; exact star_pythZ_mul
      · rw [if_neg hki]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos rfl, star_star]; exact pythZ_mul_star
        · rw [if_neg hkj]; simp
    rw [hfun]
    exact Matrix.diagonal_one
  · rw [Matrix.det_diagonal]
    have hprod : ∏ k : Fin n, diagSUFun i j k = diagSUFun i j i * diagSUFun i j j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, diagSUFun i j k = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [diagSUFun, hki, hkj]
      rw [hrest, mul_one]
    rw [hprod]
    unfold diagSUFun
    rw [if_pos rfl, if_neg hij.symm, if_pos rfl]
    exact pythZ_mul_star

private lemma diagSUFun_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n) :
    diagSUFun i j x = pythZ ^ (if x = i then 1 else 0) * (star pythZ) ^ (if x = j then 1 else 0) := by
  unfold diagSUFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  · by_cases hxj : x = j
    · subst hxj; simp [hxi]
    · simp [hxi, hxj]

private lemma fixed_eq_zero_of_weight_ne {n : ℕ} {v : Ext22 n}
    (hfix : ∀ U : Matrix (Fin n) (Fin n) ℂ, IsSU U → ext22Act U v = v)
    (P : Ext22Basis n) {i j : Fin n} (hne : weightAt P i ≠ weightAt P j) :
    v P = 0 := by
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hact := congrFun (hfix (Matrix.diagonal (diagSUFun i j)) (diagSU_isSU hij)) P
  rw [ext22Act_diagonal] at hact
  have hprod : diagSUFun i j P.1.1.1.1 * diagSUFun i j P.1.1.1.2 *
      diagSUFun i j P.1.2.1.1 * diagSUFun i j P.1.2.1.2 =
      pythZ ^ weightAt P i * (star pythZ) ^ weightAt P j := by
    rw [diagSUFun_mul hij, diagSUFun_mul hij, diagSUFun_mul hij, diagSUFun_mul hij]
    unfold weightAt
    simp only [pow_add]
    ring
  rw [hprod] at hact
  have hne1 : pythZ ^ weightAt P i * (star pythZ) ^ weightAt P j ≠ 1 :=
    pythZ_pow_ne_one (weightAt_le_two P i) (weightAt_le_two P j) hne
  have hsub : (pythZ ^ weightAt P i * (star pythZ) ^ weightAt P j - 1) * v P = 0 := by
    rw [sub_mul, one_mul, hact, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private def permMat4 (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma permMat4_isSU (σ : Equiv.Perm (Fin 4)) (hsign : Equiv.Perm.sign σ = 1) :
    IsSU (permMat4 σ) := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat4, Matrix.of_apply,
      Matrix.one_apply]
    have hterm : ∀ k : Fin 4, star (if k = σ i then (1 : ℂ) else 0) * (if k = σ j then 1 else 0) =
        if k = σ i then (if σ i = σ j then 1 else 0) else 0 := by
      intro k
      by_cases hki : k = σ i
      · subst hki; simp
      · simp [hki]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : i = j
    · subst h; simp
    · simp [h, σ.injective.ne h]
  · rw [Matrix.det_apply]
    have hterm : ∀ τ : Equiv.Perm (Fin 4),
        Equiv.Perm.sign τ • ∏ i : Fin 4, permMat4 σ (τ i) i =
        if τ = σ then (1 : ℂ) else 0 := by
      intro τ
      by_cases hτσ : τ = σ
      · subst hτσ
        rw [if_pos rfl, hsign]
        have h1 : ∏ i : Fin 4, permMat4 τ (τ i) i = 1 :=
          Finset.prod_eq_one fun i _ => by simp [permMat4]
        rw [h1, one_smul]
      · rw [if_neg hτσ]
        have hex : ∃ i : Fin 4, τ i ≠ σ i := by
          by_contra hall
          push Not at hall
          exact hτσ (Equiv.ext hall)
        rcases hex with ⟨i, hi⟩
        have hzero : ∏ k : Fin 4, permMat4 σ (τ k) k = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permMat4, hi])
        rw [hzero, smul_zero]
    rw [Finset.sum_congr rfl fun τ _ => hterm τ]
    simp

private def p01 : Pair2 4 := ⟨(0, 1), by decide⟩
private def p02 : Pair2 4 := ⟨(0, 2), by decide⟩
private def p03 : Pair2 4 := ⟨(0, 3), by decide⟩
private def p12 : Pair2 4 := ⟨(1, 2), by decide⟩
private def p13 : Pair2 4 := ⟨(1, 3), by decide⟩
private def p23 : Pair2 4 := ⟨(2, 3), by decide⟩

private def P1_4 : Ext22Basis 4 := ⟨(p01, p23), by decide⟩
private def P2_4 : Ext22Basis 4 := ⟨(p02, p13), by decide⟩
private def P3_4 : Ext22Basis 4 := ⟨(p03, p12), by decide⟩

private def sigma1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def sigma2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private lemma sigma1_sign : Equiv.Perm.sign sigma1 = 1 := by decide
private lemma sigma2_sign : Equiv.Perm.sign sigma2 = 1 := by decide

private lemma minor2_permMat4_eq (σ : Equiv.Perm (Fin 4)) (p q : Pair2 4) :
    minor2 (permMat4 σ) p q =
      (if σ.symm p.1.1 = q.1.1 ∧ σ.symm p.1.2 = q.1.2 then 1 else 0) -
      (if σ.symm p.1.1 = q.1.2 ∧ σ.symm p.1.2 = q.1.1 then 1 else 0) := by
  unfold minor2 permMat4
  simp only [Matrix.of_apply]
  have h1 : ∀ a b : Fin 4, (a = σ b) ↔ (σ.symm a = b) := fun a b =>
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  simp only [h1]
  split_ifs <;> simp_all

private lemma minor2_sigma1_p02 (q : Pair2 4) :
    minor2 (permMat4 sigma1) p02 q = if q = p13 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs0 : sigma1.symm 0 = 1 := by decide
  have hs2 : sigma1.symm 2 = 3 := by decide
  rw [show p02.1.1 = 0 from rfl, show p02.1.2 = 2 from rfl, hs0, hs2]
  have hno : ¬ (1 = q.1.2 ∧ 3 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p13
  · subst h; simp [p13]
  · rw [if_neg h]
    have hne : ¬ (1 = q.1.1 ∧ 3 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma minor2_sigma1_p13 (q : Pair2 4) :
    minor2 (permMat4 sigma1) p13 q = if q = p02 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs1 : sigma1.symm 1 = 0 := by decide
  have hs3 : sigma1.symm 3 = 2 := by decide
  rw [show p13.1.1 = 1 from rfl, show p13.1.2 = 3 from rfl, hs1, hs3]
  have hno : ¬ (0 = q.1.2 ∧ 2 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p02
  · subst h; simp [p02]
  · rw [if_neg h]
    have hne : ¬ (0 = q.1.1 ∧ 2 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma minor2_sigma1_p03 (q : Pair2 4) :
    minor2 (permMat4 sigma1) p03 q = if q = p12 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs0 : sigma1.symm 0 = 1 := by decide
  have hs3 : sigma1.symm 3 = 2 := by decide
  rw [show p03.1.1 = 0 from rfl, show p03.1.2 = 3 from rfl, hs0, hs3]
  have hno : ¬ (1 = q.1.2 ∧ 2 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p12
  · subst h; simp [p12]
  · rw [if_neg h]
    have hne : ¬ (1 = q.1.1 ∧ 2 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma minor2_sigma1_p12 (q : Pair2 4) :
    minor2 (permMat4 sigma1) p12 q = if q = p03 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs1 : sigma1.symm 1 = 0 := by decide
  have hs2 : sigma1.symm 2 = 3 := by decide
  rw [show p12.1.1 = 1 from rfl, show p12.1.2 = 2 from rfl, hs1, hs2]
  have hno : ¬ (0 = q.1.2 ∧ 3 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p03
  · subst h; simp [p03]
  · rw [if_neg h]
    have hne : ¬ (0 = q.1.1 ∧ 3 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma minor2_sigma2_p01 (q : Pair2 4) :
    minor2 (permMat4 sigma2) p01 q = if q = p23 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs0 : sigma2.symm 0 = 2 := by decide
  have hs1 : sigma2.symm 1 = 3 := by decide
  rw [show p01.1.1 = 0 from rfl, show p01.1.2 = 1 from rfl, hs0, hs1]
  have hno : ¬ (2 = q.1.2 ∧ 3 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p23
  · subst h; simp [p23]
  · rw [if_neg h]
    have hne : ¬ (2 = q.1.1 ∧ 3 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma minor2_sigma2_p23 (q : Pair2 4) :
    minor2 (permMat4 sigma2) p23 q = if q = p01 then 1 else 0 := by
  rw [minor2_permMat4_eq]
  have hs2 : sigma2.symm 2 = 0 := by decide
  have hs3 : sigma2.symm 3 = 1 := by decide
  rw [show p23.1.1 = 2 from rfl, show p23.1.2 = 3 from rfl, hs2, hs3]
  have hno : ¬ (0 = q.1.2 ∧ 1 = q.1.1) := by
    rintro ⟨h1, h2⟩; have := q.2; rw [← h1, ← h2] at this; exact absurd this (by decide)
  rw [if_neg hno, sub_zero]
  by_cases h : q = p01
  · subst h; simp [p01]
  · rw [if_neg h]
    have hne : ¬ (0 = q.1.1 ∧ 1 = q.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [if_neg hne]

private lemma ext22Matrix_sigma1_P2 (Q : Ext22Basis 4) :
    ext22Matrix (permMat4 sigma1) P2_4 Q = if Q = P2_4 then -1 else 0 := by
  unfold ext22Matrix
  change minor2 (permMat4 sigma1) p02 Q.1.1 * minor2 (permMat4 sigma1) p13 Q.1.2 -
    minor2 (permMat4 sigma1) p02 Q.1.2 * minor2 (permMat4 sigma1) p13 Q.1.1 = _
  rw [minor2_sigma1_p02, minor2_sigma1_p13, minor2_sigma1_p02, minor2_sigma1_p13]
  have hno : ¬ (Q.1.1 = p13 ∧ Q.1.2 = p02) := by
    rintro ⟨h1, h2⟩
    have hQ := Q.2; rw [h1, h2] at hQ
    exact pair2_lt_asymm hQ P2_4.2
  by_cases h : Q = P2_4
  · subst h
    have hne : p02 ≠ p13 := by decide
    simp [P2_4, hne]
  · rw [if_neg h]
    have hno2 : ¬ (Q.1.2 = p13 ∧ Q.1.1 = p02) := by
      rintro ⟨h2, h1⟩; exact h (Subtype.ext (Prod.ext h1 h2))
    by_cases a1 : Q.1.1 = p13 <;> by_cases a2 : Q.1.2 = p02 <;>
    by_cases b1 : Q.1.2 = p13 <;> by_cases b2 : Q.1.1 = p02 <;> simp_all

private lemma ext22Matrix_sigma1_P3 (Q : Ext22Basis 4) :
    ext22Matrix (permMat4 sigma1) P3_4 Q = if Q = P3_4 then -1 else 0 := by
  unfold ext22Matrix
  change minor2 (permMat4 sigma1) p03 Q.1.1 * minor2 (permMat4 sigma1) p12 Q.1.2 -
    minor2 (permMat4 sigma1) p03 Q.1.2 * minor2 (permMat4 sigma1) p12 Q.1.1 = _
  rw [minor2_sigma1_p03, minor2_sigma1_p12, minor2_sigma1_p03, minor2_sigma1_p12]
  have hno : ¬ (Q.1.1 = p12 ∧ Q.1.2 = p03) := by
    rintro ⟨h1, h2⟩
    have hQ := Q.2; rw [h1, h2] at hQ
    exact pair2_lt_asymm hQ P3_4.2
  by_cases h : Q = P3_4
  · subst h
    have hne : p03 ≠ p12 := by decide
    simp [P3_4, hne]
  · rw [if_neg h]
    have hno2 : ¬ (Q.1.2 = p12 ∧ Q.1.1 = p03) := by
      rintro ⟨h2, h1⟩; exact h (Subtype.ext (Prod.ext h1 h2))
    by_cases a1 : Q.1.1 = p12 <;> by_cases a2 : Q.1.2 = p03 <;>
    by_cases b1 : Q.1.2 = p12 <;> by_cases b2 : Q.1.1 = p03 <;> simp_all

private lemma ext22Matrix_sigma2_P1 (Q : Ext22Basis 4) :
    ext22Matrix (permMat4 sigma2) P1_4 Q = if Q = P1_4 then -1 else 0 := by
  unfold ext22Matrix
  change minor2 (permMat4 sigma2) p01 Q.1.1 * minor2 (permMat4 sigma2) p23 Q.1.2 -
    minor2 (permMat4 sigma2) p01 Q.1.2 * minor2 (permMat4 sigma2) p23 Q.1.1 = _
  rw [minor2_sigma2_p01, minor2_sigma2_p23, minor2_sigma2_p01, minor2_sigma2_p23]
  have hno : ¬ (Q.1.1 = p23 ∧ Q.1.2 = p01) := by
    rintro ⟨h1, h2⟩
    have hQ := Q.2; rw [h1, h2] at hQ
    exact pair2_lt_asymm hQ P1_4.2
  by_cases h : Q = P1_4
  · subst h
    have hne : p01 ≠ p23 := by decide
    simp [P1_4, hne]
  · rw [if_neg h]
    have hno2 : ¬ (Q.1.2 = p23 ∧ Q.1.1 = p01) := by
      rintro ⟨h2, h1⟩; exact h (Subtype.ext (Prod.ext h1 h2))
    by_cases a1 : Q.1.1 = p23 <;> by_cases a2 : Q.1.2 = p01 <;>
    by_cases b1 : Q.1.2 = p23 <;> by_cases b2 : Q.1.1 = p01 <;> simp_all

private lemma fin4_weight_one_cases (P : Ext22Basis 4) (h1 : ∀ k : Fin 4, weightAt P k = 1) :
    P = P1_4 ∨ P = P2_4 ∨ P = P3_4 := by
  rcases P with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, hlt⟩
  have h0 : weightAt ⟨(⟨(a, b), hab⟩, ⟨(c, d), hcd⟩), hlt⟩ 0 = 1 := h1 0
  have ha0 : a = 0 := by
    have hmin : a ≤ b ∧ a ≤ c ∧ a ≤ d := by
      have hac : a ≤ c := by rcases hlt with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
      exact ⟨le_of_lt hab, hac, le_trans hac (le_of_lt hcd)⟩
    have h0in : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
      unfold weightAt at h0; split_ifs at h0 <;> simp_all
    rcases h0in with rfl | rfl | rfl | rfl
    · rfl
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  subst ha0
  have hdistinct : b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    have w0 := h1 0; have w1 := h1 1; have w2 := h1 2; have w3 := h1 3
    have hb0 : b ≠ 0 := ne_of_gt hab
    have hc0 : c ≠ 0 := by
      intro h; subst h; unfold weightAt at w0; simp [hb0] at w0; omega
    have hd0 : d ≠ 0 := ne_of_gt (lt_trans (Fin.pos_of_ne_zero hc0) hcd)
    have hcd' : c ≠ d := ne_of_lt hcd
    have hbc : b ≠ c := by
      intro h; subst h
      have wb := h1 b; unfold weightAt at wb; dsimp only at wb; split_ifs at wb <;> omega
    have hbd : b ≠ d := by
      intro h; subst h
      have wb := h1 b; unfold weightAt at wb; dsimp only at wb; split_ifs at wb <;> omega
    exact ⟨hb0, hc0, hd0, hbc, hbd, hcd'⟩
  rcases hdistinct with ⟨hb0, hc0, hd0, hbc, hbd, hcd'⟩
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by
    rcases b with ⟨bv, hbv⟩
    have hbv0 : bv ≠ 0 := fun h => hb0 (Fin.ext h)
    have : bv = 1 ∨ bv = 2 ∨ bv = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hb_cases with rfl | rfl | rfl
  · left
    have hc2 : c = 2 := by
      have : c.1 < 4 := c.2; have : d.1 < 4 := d.2
      have : c.1 ≠ 0 := fun h => hc0 (Fin.ext h)
      have : c.1 ≠ 1 := fun h => hbc (Fin.ext h.symm)
      have : d.1 ≠ 0 := fun h => hd0 (Fin.ext h)
      have : d.1 ≠ 1 := fun h => hbd (Fin.ext h.symm)
      have : c.1 < d.1 := hcd
      exact Fin.ext (by omega)
    have hd3 : d = 3 := by
      have : d.1 < 4 := d.2; have : c.1 < d.1 := hcd; rw [hc2] at this
      exact Fin.ext (by omega)
    subst hc2; subst hd3; rfl
  · right; left
    have hc1 : c = 1 := by
      have : c.1 < 4 := c.2; have : d.1 < 4 := d.2
      have : c.1 ≠ 0 := fun h => hc0 (Fin.ext h)
      have : c.1 ≠ 2 := fun h => hbc (Fin.ext h.symm)
      have : d.1 ≠ 0 := fun h => hd0 (Fin.ext h)
      have : d.1 ≠ 2 := fun h => hbd (Fin.ext h.symm)
      have : c.1 < d.1 := hcd
      exact Fin.ext (by omega)
    have hd3 : d = 3 := by
      have : d.1 < 4 := d.2; have : d.1 ≠ 2 := fun h => hbd (Fin.ext h.symm)
      have : c.1 < d.1 := hcd; rw [hc1] at this
      exact Fin.ext (by omega)
    subst hc1; subst hd3; rfl
  · right; right
    have hc1 : c = 1 := by
      have : c.1 < 4 := c.2; have : d.1 < 4 := d.2
      have : c.1 ≠ 0 := fun h => hc0 (Fin.ext h)
      have : c.1 ≠ 3 := fun h => hbc (Fin.ext h.symm)
      have : d.1 ≠ 0 := fun h => hd0 (Fin.ext h)
      have : d.1 ≠ 3 := fun h => hbd (Fin.ext h.symm)
      have : c.1 < d.1 := hcd
      exact Fin.ext (by omega)
    have hd2 : d = 2 := by
      have : d.1 < 4 := d.2; have : d.1 ≠ 3 := fun h => hbd (Fin.ext h.symm)
      have : c.1 < d.1 := hcd; rw [hc1] at this
      exact Fin.ext (by omega)
    subst hc1; subst hd2; rfl

private lemma no_nonzero_SU_fixed {n : ℕ} (v : Ext22 n)
    (hfix : ∀ U : Matrix (Fin n) (Fin n) ℂ, IsSU U → ext22Act U v = v) :
    v = 0 := by
  funext P
  by_cases hconst : ∀ i j : Fin n, weightAt P i = weightAt P j
  · have hn0 : 0 < n := Fin.pos P.1.1.1.1
    let m := weightAt P ⟨0, hn0⟩
    have hsum : n * m = 4 := by
      have h1 : ∑ k : Fin n, weightAt P k = ∑ _k : Fin n, m :=
        Finset.sum_congr rfl fun k _ => hconst k ⟨0, hn0⟩
      rw [sum_weightAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact h1.symm
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have ha := P.1.1.2
      have hc := P.1.2.2
      have hP := P.2
      rcases hP with hP | ⟨hPa, hPb⟩ <;> omega
    have hm_pos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      rw [this, mul_zero] at hsum
      omega
    have hn_le : n ≤ 4 := by
      have h1 : n * 1 ≤ n * m := Nat.mul_le_mul_left n hm_pos
      omega
    have hn4 : n = 4 := by
      have : n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl
      · omega
      · rfl
    subst hn4
    have hm1 : ∀ k : Fin 4, weightAt P k = 1 := by
      intro k
      have hm_eq : m = 1 := by omega
      rw [hconst k ⟨0, hn0⟩]
      exact hm_eq
    rcases fin4_weight_one_cases P hm1 with rfl | rfl | rfl
    · have hact := congrFun (hfix (permMat4 sigma2) (permMat4_isSU sigma2 sigma2_sign)) P1_4
      unfold ext22Act at hact
      simp_rw [ext22Matrix_sigma2_P1] at hact
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_mul, one_mul] at hact
      have h2 : (2 : ℂ) * v P1_4 = 0 := by
        calc (2 : ℂ) * v P1_4 = v P1_4 + v P1_4 := by ring
          _ = -v P1_4 + v P1_4 := congrArg (· + v P1_4) hact.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have hact := congrFun (hfix (permMat4 sigma1) (permMat4_isSU sigma1 sigma1_sign)) P2_4
      unfold ext22Act at hact
      simp_rw [ext22Matrix_sigma1_P2] at hact
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_mul, one_mul] at hact
      have h2 : (2 : ℂ) * v P2_4 = 0 := by
        calc (2 : ℂ) * v P2_4 = v P2_4 + v P2_4 := by ring
          _ = -v P2_4 + v P2_4 := congrArg (· + v P2_4) hact.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have hact := congrFun (hfix (permMat4 sigma1) (permMat4_isSU sigma1 sigma1_sign)) P3_4
      unfold ext22Act at hact
      simp_rw [ext22Matrix_sigma1_P3] at hact
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_mul, one_mul] at hact
      have h2 : (2 : ℂ) * v P3_4 = 0 := by
        calc (2 : ℂ) * v P3_4 = v P3_4 + v P3_4 := by ring
          _ = -v P3_4 + v P3_4 := congrArg (· + v P3_4) hact.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · push Not at hconst
    rcases hconst with ⟨i, j, hij⟩
    exact fixed_eq_zero_of_weight_ne hfix P hij

/-! ### Section 3: Part (2a) & (2b) — Weight-Preserving Bijection, Character & Dimension -/

private def ext22ToSSYT {n : ℕ} (P : Ext22Basis n) : SSYT211 n :=
  let a := P.1.1.1.1
  let b := P.1.1.1.2
  let c := P.1.2.1.1
  let d := P.1.2.1.2
  if h : a = c then
    ⟨(a, a, b, d), ⟨le_refl a, P.1.1.2, by
      have hlt := P.2
      rcases hlt with h1 | ⟨_, h2⟩
      · exact absurd h (ne_of_lt h1)
      · exact h2⟩⟩
  else
    have hac : a < c := by
      rcases P.2 with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 h
    ⟨(a, b, c, d), ⟨le_of_lt P.1.1.2, hac, P.1.2.2⟩⟩

private def ssytToExt22 {n : ℕ} (t : SSYT211 n) : Ext22Basis n :=
  let a := t.1.1
  let b := t.1.2.1
  let c := t.1.2.2.1
  let d := t.1.2.2.2
  if h : a = b then
    ⟨(⟨(a, c), t.2.2.1⟩, ⟨(a, d), lt_trans t.2.2.1 t.2.2.2⟩), Or.inr ⟨rfl, t.2.2.2⟩⟩
  else
    have hab : a < b := lt_of_le_of_ne t.2.1 h
    ⟨(⟨(a, b), hab⟩, ⟨(c, d), t.2.2.2⟩), Or.inl t.2.2.1⟩

private def ext22EquivSSYT (n : ℕ) : Ext22Basis n ≃ SSYT211 n where
  toFun := ext22ToSSYT
  invFun := ssytToExt22
  left_inv P := by
    rcases P with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, hlt⟩
    unfold ext22ToSSYT ssytToExt22
    by_cases h : a = c
    · subst h
      simp
    · simp only [dif_neg h]
      have hne : a ≠ b := ne_of_lt hab
      simp [hne]
  right_inv t := by
    rcases t with ⟨⟨a, b, c, d⟩, hle, hac, hcd⟩
    unfold ext22ToSSYT ssytToExt22
    by_cases h : a = b
    · subst h
      simp
    · simp only [dif_neg h]
      have hne : a ≠ c := ne_of_lt hac
      simp [hne]

private lemma ext22Char_eq_schur211 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    ext22Char x = schur211 x := by
  unfold ext22Char schur211
  refine Fintype.sum_equiv (ext22EquivSSYT n) _ _ fun P => ?_
  rcases P with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, hlt⟩
  change x a * x b * x c * x d =
    x (ext22ToSSYT _).1.1 * x (ext22ToSSYT _).1.2.1 *
    x (ext22ToSSYT _).1.2.2.1 * x (ext22ToSSYT _).1.2.2.2
  unfold ext22ToSSYT
  by_cases h : a = c
  · subst h; simp; ring
  · simp [h]

private abbrev Inc3 (n : ℕ) : Type :=
  { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

private abbrev Inc4 (n : ℕ) : Type :=
  { t : Fin n × Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 }

private lemma elemSymm_one {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    elemSymm 1 x = ∑ i : Fin n, x i := by
  unfold elemSymm
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

private lemma sorted3_eq {n : ℕ} {a b c x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    x = a ∧ y = b ∧ z = c := by
  have h1 : a.1 < b.1 := hab
  have h2 : b.1 < c.1 := hbc
  have h3 : x.1 < y.1 := hxy
  have h4 : y.1 < z.1 := hyz
  have hxa : x = a := by
    rcases hx with rfl | rfl | rfl
    · rfl
    · rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> omega
    · rcases hy with rfl | rfl | rfl <;> omega
  have hyb : y = b := by
    rcases hy with rfl | rfl | rfl
    · rw [hxa] at h3; omega
    · rfl
    · rcases hz with rfl | rfl | rfl <;> omega
  have hzc : z = c := by
    rcases hz with rfl | rfl | rfl
    · rw [hyb] at h4; omega
    · rw [hyb] at h4; omega
    · rfl
  exact ⟨hxa, hyb, hzc⟩

private lemma sorted4_eq {n : ℕ} {a b c d x y z w : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d)
    (hw : w = a ∨ w = b ∨ w = c ∨ w = d) :
    x = a ∧ y = b ∧ z = c ∧ w = d := by
  have h1 : a.1 < b.1 := hab; have h2 : b.1 < c.1 := hbc; have h3 : c.1 < d.1 := hcd
  have h4 : x.1 < y.1 := hxy; have h5 : y.1 < z.1 := hyz; have h6 : z.1 < w.1 := hzw
  have hxa : x = a := by
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    · rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;> omega
    · rcases hy with rfl | rfl | rfl | rfl <;> omega
  have hyb : y = b := by
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hxa] at h4; omega
    · rfl
    · rcases hz with rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    · rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hzc : z = c := by
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hyb] at h5; omega
    · rw [hyb] at h5; omega
    · rfl
    · rcases hw with rfl | rfl | rfl | rfl <;> omega
  have hwd : w = d := by
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hzc] at h6; omega
    · rw [hzc] at h6; omega
    · rw [hzc] at h6; omega
    · rfl
  exact ⟨hxa, hyb, hzc, hwd⟩

private def inc3EquivPow3 (n : ℕ) :
    Inc3 n ≃ { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 } where
  toFun t := ⟨{t.1.1, t.1.2.1, t.1.2.2}, by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have h12 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    have h23 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
    have h13 : t.1.1 ≠ t.1.2.2 := ne_of_lt (lt_trans t.2.1 t.2.2)
    simp [Finset.card_insert_of_notMem, h12, h13, h23]⟩
  invFun s := by
    have hcard : s.1.card = 3 := (Finset.mem_powersetCard.mp s.2).2
    let f := s.1.orderEmbOfFin hcard
    exact ⟨(f 0, f 1, f 2), ⟨f.strictMono (by decide), f.strictMono (by decide)⟩⟩
  left_inv t := by
    rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
    apply Subtype.ext
    have h12 : a ≠ b := ne_of_lt hab
    have h23 : b ≠ c := ne_of_lt hbc
    have h13 : a ≠ c := ne_of_lt (lt_trans hab hbc)
    let s : Finset (Fin n) := {a, b, c}
    have hcard : s.card = 3 := by simp [s, Finset.card_insert_of_notMem, h12, h13, h23]
    let f := s.orderEmbOfFin hcard
    have h0 : f 0 = a ∨ f 0 = b ∨ f 0 = c := by
      have hm := Finset.orderEmbOfFin_mem s hcard 0
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have h1 : f 1 = a ∨ f 1 = b ∨ f 1 = c := by
      have hm := Finset.orderEmbOfFin_mem s hcard 1
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have h2 : f 2 = a ∨ f 2 = b ∨ f 2 = c := by
      have hm := Finset.orderEmbOfFin_mem s hcard 2
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hres := sorted3_eq hab hbc (f.strictMono (by decide)) (f.strictMono (by decide)) h0 h1 h2
    exact Prod.ext hres.1 (Prod.ext hres.2.1 hres.2.2)
  right_inv s := by
    apply Subtype.ext
    have hcard : s.1.card = 3 := (Finset.mem_powersetCard.mp s.2).2
    let f := s.1.orderEmbOfFin hcard
    change ({f 0, f 1, f 2} : Finset (Fin n)) = s.1
    have hsub : ({f 0, f 1, f 2} : Finset (Fin n)) ⊆ s.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem s.1 hcard _
    have h12 : f 0 ≠ f 1 := ne_of_lt (f.strictMono (by decide))
    have h13 : f 0 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
    have h23 : f 1 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
    have hc : ({f 0, f 1, f 2} : Finset (Fin n)).card = 3 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h23]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])

private def inc4EquivPow4 (n : ℕ) :
    Inc4 n ≃ { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 } where
  toFun t := ⟨{t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2}, by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have h12 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    have h23 : t.1.2.1 ≠ t.1.2.2.1 := ne_of_lt t.2.2.1
    have h34 : t.1.2.2.1 ≠ t.1.2.2.2 := ne_of_lt t.2.2.2
    have h13 : t.1.1 ≠ t.1.2.2.1 := ne_of_lt (lt_trans t.2.1 t.2.2.1)
    have h14 : t.1.1 ≠ t.1.2.2.2 := ne_of_lt (lt_trans (lt_trans t.2.1 t.2.2.1) t.2.2.2)
    have h24 : t.1.2.1 ≠ t.1.2.2.2 := ne_of_lt (lt_trans t.2.2.1 t.2.2.2)
    simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]⟩
  invFun s := by
    have hcard : s.1.card = 4 := (Finset.mem_powersetCard.mp s.2).2
    let f := s.1.orderEmbOfFin hcard
    exact ⟨(f 0, f 1, f 2, f 3),
      ⟨f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide)⟩⟩
  left_inv t := by
    rcases t with ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩
    apply Subtype.ext
    have h12 : a ≠ b := ne_of_lt hab
    have h23 : b ≠ c := ne_of_lt hbc
    have h34 : c ≠ d := ne_of_lt hcd
    have h13 : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have h14 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
    have h24 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
    let s : Finset (Fin n) := {a, b, c, d}
    have hcard : s.card = 4 := by
      simp [s, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    let f := s.orderEmbOfFin hcard
    have h0 : f 0 = a ∨ f 0 = b ∨ f 0 = c ∨ f 0 = d := by
      have hm := Finset.orderEmbOfFin_mem s hcard 0
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have h1 : f 1 = a ∨ f 1 = b ∨ f 1 = c ∨ f 1 = d := by
      have hm := Finset.orderEmbOfFin_mem s hcard 1
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have h2 : f 2 = a ∨ f 2 = b ∨ f 2 = c ∨ f 2 = d := by
      have hm := Finset.orderEmbOfFin_mem s hcard 2
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have h3 : f 3 = a ∨ f 3 = b ∨ f 3 = c ∨ f 3 = d := by
      have hm := Finset.orderEmbOfFin_mem s hcard 3
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hres := sorted4_eq hab hbc hcd
      (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide)) h0 h1 h2 h3
    exact Prod.ext hres.1 (Prod.ext hres.2.1 (Prod.ext hres.2.2.1 hres.2.2.2))
  right_inv s := by
    apply Subtype.ext
    have hcard : s.1.card = 4 := (Finset.mem_powersetCard.mp s.2).2
    let f := s.1.orderEmbOfFin hcard
    change ({f 0, f 1, f 2, f 3} : Finset (Fin n)) = s.1
    have hsub : ({f 0, f 1, f 2, f 3} : Finset (Fin n)) ⊆ s.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem s.1 hcard _
    have h12 : f 0 ≠ f 1 := ne_of_lt (f.strictMono (by decide))
    have h13 : f 0 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
    have h14 : f 0 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
    have h23 : f 1 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
    have h24 : f 1 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
    have h34 : f 2 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
    have hc : ({f 0, f 1, f 2, f 3} : Finset (Fin n)).card = 4 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])

private lemma elemSymm_three {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    elemSymm 3 x = ∑ t : Inc3 n, x t.1.1 * x t.1.2.1 * x t.1.2.2 := by
  unfold elemSymm
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard 3)]
  symm
  refine Fintype.sum_equiv (inc3EquivPow3 n) _ _ fun t => ?_
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  have h12 : a ≠ b := ne_of_lt hab
  have h23 : b ≠ c := ne_of_lt hbc
  have h13 : a ≠ c := ne_of_lt (lt_trans hab hbc)
  change x a * x b * x c = ∏ i ∈ ({a, b, c} : Finset (Fin n)), x i
  simp [Finset.prod_insert, h12, h13, h23, mul_assoc]

private lemma elemSymm_four {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    elemSymm 4 x = ∑ t : Inc4 n, x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2 := by
  unfold elemSymm
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard 4)]
  symm
  refine Fintype.sum_equiv (inc4EquivPow4 n) _ _ fun t => ?_
  rcases t with ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩
  have h12 : a ≠ b := ne_of_lt hab
  have h23 : b ≠ c := ne_of_lt hbc
  have h34 : c ≠ d := ne_of_lt hcd
  have h13 : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have h14 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
  have h24 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  change x a * x b * x c * x d = ∏ i ∈ ({a, b, c, d} : Finset (Fin n)), x i
  simp [Finset.prod_insert, h12, h13, h14, h23, h24, h34, mul_assoc]

private def prodEquivSplit (n : ℕ) : (Fin n × Inc3 n) ≃ Sum (SSYT211 n) (Inc4 n) where
  toFun p :=
    if h : p.2.1.1 ≤ p.1 then
      Sum.inl ⟨(p.2.1.1, p.1, p.2.1.2.1, p.2.1.2.2), ⟨h, p.2.2.1, p.2.2.2⟩⟩
    else
      Sum.inr ⟨(p.1, p.2.1.1, p.2.1.2.1, p.2.1.2.2), ⟨lt_of_not_ge h, p.2.2.1, p.2.2.2⟩⟩
  invFun
    | Sum.inl t => (t.1.2.1, ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), ⟨t.2.2.1, t.2.2.2⟩⟩)
    | Sum.inr t => (t.1.1, ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), ⟨t.2.2.1, t.2.2.2⟩⟩)
  left_inv p := by
    rcases p with ⟨b, ⟨⟨a, c, d⟩, hac, hcd⟩⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h]
  right_inv
    | Sum.inl ⟨⟨a, b, c, d⟩, hle, hac, hcd⟩ => by simp [hle]
    | Sum.inr ⟨⟨b, a, c, d⟩, hba, hac, hcd⟩ => by
      have h : ¬ a ≤ b := not_le.mpr hba
      simp [h]

private lemma schur211_eq_jacobiTrudi {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    schur211 x = elemSymm 1 x * elemSymm 3 x - elemSymm 4 x := by
  have hprod : elemSymm 1 x * elemSymm 3 x = schur211 x + elemSymm 4 x := by
    rw [elemSymm_one, elemSymm_three, elemSymm_four, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    unfold schur211
    rw [show (∑ t : SSYT211 n, x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2) +
             (∑ t : Inc4 n, x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2) =
             ∑ s : SSYT211 n ⊕ Inc4 n,
               Sum.elim (fun t : SSYT211 n => x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2)
                        (fun t : Inc4 n => x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2) s
         from (Fintype.sum_sum_type
               (Sum.elim (fun t : SSYT211 n => x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2)
                         (fun t : Inc4 n => x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2))).symm]
    refine Fintype.sum_equiv (prodEquivSplit n) _ _ fun p => ?_
    rcases p with ⟨b, ⟨⟨a, c, d⟩, hac, hcd⟩⟩
    unfold prodEquivSplit
    by_cases h : a ≤ b
    · simp only [Equiv.coe_fn_mk, dif_pos h, Sum.elim_inl]
      ring
    · simp only [Equiv.coe_fn_mk, dif_neg h, Sum.elim_inr]
      ring
  rw [hprod, add_sub_cancel_right]

private lemma six_mul_choose_three (n : ℕ) : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hstep : Nat.choose (k + 3) 3 = Nat.choose (k + 2) 3 + Nat.choose (k + 2) 2 :=
        (Nat.choose_succ_succ (k + 2) 2).trans (Nat.add_comm _ _)
      have h2 : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd
      have hih : 6 * Nat.choose (k + 2) 3 = (k + 2) * (k + 1) * k := by simpa using ih
      show 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1)
      calc 6 * Nat.choose (k + 3) 3 = 6 * Nat.choose (k + 2) 3 + 3 * (2 * Nat.choose (k + 2) 2) := by
            rw [hstep]; ring
        _ = (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by rw [hih, h2]
        _ = (k + 3) * (k + 2) * (k + 1) := by ring

private lemma twentyfour_mul_choose_four (n : ℕ) :
    24 * Nat.choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hstep : Nat.choose (k + 4) 4 = Nat.choose (k + 3) 4 + Nat.choose (k + 3) 3 :=
        (Nat.choose_succ_succ (k + 3) 3).trans (Nat.add_comm _ _)
      have h3 : 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
        simpa using six_mul_choose_three (k + 3)
      have hih : 24 * Nat.choose (k + 3) 4 = (k + 3) * (k + 2) * (k + 1) * k := by simpa using ih
      show 24 * Nat.choose (k + 4) 4 = (k + 4) * (k + 3) * (k + 2) * (k + 1)
      calc 24 * Nat.choose (k + 4) 4 = 24 * Nat.choose (k + 3) 4 + 4 * (6 * Nat.choose (k + 3) 3) := by
            rw [hstep]; ring
        _ = (k + 3) * (k + 2) * (k + 1) * k + 4 * ((k + 3) * (k + 2) * (k + 1)) := by rw [hih, h3]
        _ = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by ring

private lemma card_ext22Basis_formula (n : ℕ) :
    8 * Fintype.card (Ext22Basis n) = (n + 1) * n * (n - 1) * (n - 2) := by
  have hchar := (ext22Char_eq_schur211 (R := ℤ) (fun _ : Fin n => (1 : ℤ))).trans
    (schur211_eq_jacobiTrudi (R := ℤ) (fun _ : Fin n => (1 : ℤ)))
  have hL : ext22Char (fun _ : Fin n => (1 : ℤ)) = (Fintype.card (Ext22Basis n) : ℤ) := by
    simp [ext22Char]
  have h1 : elemSymm 1 (fun _ : Fin n => (1 : ℤ)) = (Nat.choose n 1 : ℤ) := by
    simp [elemSymm]
  have h3 : elemSymm 3 (fun _ : Fin n => (1 : ℤ)) = (Nat.choose n 3 : ℤ) := by
    simp [elemSymm]
  have h4 : elemSymm 4 (fun _ : Fin n => (1 : ℤ)) = (Nat.choose n 4 : ℤ) := by
    simp [elemSymm]
  rw [hL, h1, h3, h4] at hchar
  have hch1 : Nat.choose n 1 = n := Nat.choose_one_right n
  have hch3z : (6 * (Nat.choose n 3 : ℤ)) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
    exact_mod_cast six_mul_choose_three n
  have hch4z : (24 * (Nat.choose n 4 : ℤ)) = ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℤ) := by
    exact_mod_cast twentyfour_mul_choose_four n
  have h24 : (24 * (Fintype.card (Ext22Basis n) : ℤ)) =
      (3 * (((n + 1) * n * (n - 1) * (n - 2) : ℕ) : ℤ)) := by
    have hmul : (24 : ℤ) * (Fintype.card (Ext22Basis n) : ℤ) =
        4 * (n : ℤ) * (6 * (Nat.choose n 3 : ℤ)) - (24 * (Nat.choose n 4 : ℤ)) := by
      rw [hchar, hch1]; ring
    rw [hch3z, hch4z] at hmul
    rw [hmul]
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hnat : 24 * Fintype.card (Ext22Basis n) = 3 * ((n + 1) * n * (n - 1) * (n - 2)) := by
    exact_mod_cast h24
  omega

/-! ### Section 4: Part (2c) — Unique Highest-Weight Line for n ≥ 3 -/

private lemma wedge2Coeff_eq_zero_of_not_mem {n : ℕ} {a b : Fin n} {p : Pair2 n}
    (h1 : p.1 ≠ (a, b)) (h2 : p.1 ≠ (b, a)) : wedge2Coeff a b p = 0 := by
  unfold wedge2Coeff
  rw [if_neg h1, if_neg h2]

private lemma wedge2Coeff_self {n : ℕ} (a : Fin n) (p : Pair2 n) : wedge2Coeff a a p = 0 := by
  have hne : p.1 ≠ (a, a) := by
    intro h
    have hp := p.2
    rw [h] at hp
    exact lt_irrefl a hp
  exact wedge2Coeff_eq_zero_of_not_mem hne hne

private lemma ext22Coeff_self {n : ℕ} (p : Pair2 n) (P : Ext22Basis n) : ext22Coeff p p P = 0 := by
  have hne : P.1 ≠ (p, p) := by
    intro h
    have hP := P.2
    rw [h] at hP
    exact pair2_lt_irrefl p hP
  unfold ext22Coeff
  rw [if_neg hne, if_neg hne]

private def pairWeight {n : ℕ} (p : Pair2 n) (k : Fin n) : ℕ :=
  (if p.1.1 = k then 1 else 0) + (if p.1.2 = k then 1 else 0)

private lemma weightAt_eq_pairWeight {n : ℕ} (P : Ext22Basis n) (k : Fin n) :
    weightAt P k = pairWeight P.1.1 k + pairWeight P.1.2 k := by
  unfold weightAt pairWeight
  omega

private lemma wedge2Coeff_weight {n : ℕ} {a b : Fin n} {p : Pair2 n}
    (h : wedge2Coeff a b p ≠ 0) (k : Fin n) :
    pairWeight p k = (if a = k then 1 else 0) + (if b = k then 1 else 0) := by
  unfold wedge2Coeff at h
  by_cases h1 : p.1 = (a, b)
  · unfold pairWeight; rw [h1]
  · rw [if_neg h1] at h
    by_cases h2 : p.1 = (b, a)
    · unfold pairWeight; rw [h2]; simp [add_comm]
    · rw [if_neg h2] at h; exact absurd rfl h

private lemma raisePair_weight {n : ℕ} {i j : Fin n} (hij : i ≠ j) {p q : Pair2 n}
    (h : raisePair i j p q ≠ 0) :
    (∀ k : Fin n, k ≠ i → k ≠ j → pairWeight p k = pairWeight q k) ∧
    pairWeight q j = pairWeight p j + 1 ∧
    pairWeight p i = pairWeight q i + 1 := by
  unfold raisePair at h
  have hne_q : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  by_cases hq1 : q.1.1 = j
  · have hq2 : q.1.2 ≠ j := fun h2 => hne_q (hq1.trans h2.symm)
    rw [if_pos hq1, if_neg hq2, add_zero] at h
    have hw := wedge2Coeff_weight h
    refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
    · rw [hw k]; unfold pairWeight; rw [hq1]; simp [hki.symm, hkj.symm]
    · rw [hw j]; unfold pairWeight; rw [hq1]; simp [hij, hq2]
    · rw [hw i]; unfold pairWeight; rw [hq1]; simp [hij.symm]; omega
  · by_cases hq2 : q.1.2 = j
    · rw [if_neg hq1, if_pos hq2, zero_add] at h
      have hw := wedge2Coeff_weight h
      refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
      · rw [hw k]; unfold pairWeight; rw [hq2]; simp [hki.symm, hkj.symm]
      · rw [hw j]; unfold pairWeight; rw [hq2]; simp [hij, hq1]
      · rw [hw i]; unfold pairWeight; rw [hq2]; simp [hij.symm]
    · rw [if_neg hq1, if_neg hq2, add_zero] at h
      exact absurd rfl h

private lemma ext22Coeff_weight {n : ℕ} {p q : Pair2 n} {P : Ext22Basis n}
    (h : ext22Coeff p q P ≠ 0) (k : Fin n) :
    weightAt P k = pairWeight p k + pairWeight q k := by
  unfold ext22Coeff at h
  by_cases h1 : P.1 = (p, q)
  · rw [weightAt_eq_pairWeight, h1]
  · rw [if_neg h1] at h
    by_cases h2 : P.1 = (q, p)
    · rw [weightAt_eq_pairWeight, h2]; simp [add_comm]
    · rw [if_neg h2] at h; exact absurd rfl h

private lemma raiseExt22_weight {n : ℕ} {i j : Fin n} (hij : i ≠ j) {P Q : Ext22Basis n}
    (h : raiseExt22 i j P Q ≠ 0) :
    (∀ k : Fin n, k ≠ i → k ≠ j → weightAt P k = weightAt Q k) ∧
    weightAt Q j = weightAt P j + 1 ∧
    weightAt P i = weightAt Q i + 1 := by
  unfold raiseExt22 at h
  by_cases h1 : ∑ p : Pair2 n, raisePair i j p Q.1.1 * ext22Coeff p Q.1.2 P ≠ 0
  · obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hrp : raisePair i j p Q.1.1 ≠ 0 := left_ne_zero_of_mul hp
    have hec : ext22Coeff p Q.1.2 P ≠ 0 := right_ne_zero_of_mul hp
    have hw := raisePair_weight hij hrp
    have hP := ext22Coeff_weight hec
    refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
    · rw [hP k, weightAt_eq_pairWeight Q k, hw.1 k hki hkj]
    · rw [hP j, weightAt_eq_pairWeight Q j, hw.2.1]; omega
    · rw [hP i, weightAt_eq_pairWeight Q i, hw.2.2]; omega
  · push Not at h1
    rw [h1, zero_add] at h
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hrp : raisePair i j p Q.1.2 ≠ 0 := left_ne_zero_of_mul hp
    have hec : ext22Coeff Q.1.1 p P ≠ 0 := right_ne_zero_of_mul hp
    have hw := raisePair_weight hij hrp
    have hP := ext22Coeff_weight hec
    refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
    · rw [hP k, weightAt_eq_pairWeight Q k, hw.1 k hki hkj]
    · rw [hP j, weightAt_eq_pairWeight Q j, hw.2.1]; omega
    · rw [hP i, weightAt_eq_pairWeight Q i, hw.2.2]; omega

private lemma raisePair_not_mem {n : ℕ} {i j : Fin n} {p q : Pair2 n}
    (h1 : q.1.1 ≠ j) (h2 : q.1.2 ≠ j) : raisePair i j p q = 0 := by
  unfold raisePair
  rw [if_neg h1, if_neg h2, add_zero]

private lemma raiseExt22_hw_zero {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i < j)
    (P : Ext22Basis n) :
    raiseExt22 i j P (hwBasis n hn) = 0 := by
  unfold raiseExt22 hwBasis
  dsimp only
  have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := by
    intro h
    have hj0 : j.1 = 0 := (congrArg Fin.val h).symm
    have : i.1 < j.1 := hij
    omega
  have h1 : ∀ p : Pair2 n, raisePair i j p ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩ = 0 := by
    intro p
    unfold raisePair
    rw [if_neg h0j, zero_add]
    by_cases h1j : (⟨1, by omega⟩ : Fin n) = j
    · rw [if_pos h1j]
      have hj1 : j.1 = 1 := (congrArg Fin.val h1j).symm
      have hi_lt : i.1 < j.1 := hij
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by show i.1 = 0; omega)
      rw [hi0, wedge2Coeff_self]
    · rw [if_neg h1j]
  have hsum1 : ∑ p : Pair2 n,
      raisePair i j p ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩ *
      ext22Coeff p ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ P = 0 := by
    refine Finset.sum_eq_zero fun p _ => by rw [h1 p, zero_mul]
  rw [hsum1, zero_add]
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold raisePair
  rw [if_neg h0j, zero_add]
  by_cases h2j : (⟨2, by omega⟩ : Fin n) = j
  · rw [if_pos h2j]
    have hj2 : j.1 = 2 := (congrArg Fin.val h2j).symm
    have hi_lt : i.1 < j.1 := hij
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, wedge2Coeff_self, zero_mul]
    · have hi : i = ⟨1, by omega⟩ := Fin.ext (by show i.1 = 1; omega)
      rw [hi]
      let p01n : Pair2 n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      by_cases hp : p = p01n
      · rw [hp]
        change wedge2Coeff ⟨0, by omega⟩ ⟨1, by omega⟩ p01n * ext22Coeff p01n p01n P = 0
        rw [ext22Coeff_self, mul_zero]
      · have hne1 : p.1 ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := fun h => hp (Subtype.ext h)
        have hne2 : p.1 ≠ (⟨1, by omega⟩, ⟨0, by omega⟩) := by
          intro h
          have hp2 := p.2
          rw [h] at hp2
          exact absurd hp2 (by simp [Fin.lt_def])
        rw [wedge2Coeff_eq_zero_of_not_mem hne1 hne2, zero_mul]
  · rw [if_neg h2j, zero_mul]

private lemma sum_raisePair_single_right {n : ℕ} {a b : Fin n} (hab : a < b)
    (f : Pair2 n → ℂ) :
    ∑ p : Pair2 n, wedge2Coeff a b p * f p = f ⟨(a, b), hab⟩ := by
  have hterm : ∀ p : Pair2 n, wedge2Coeff a b p * f p =
      if p = ⟨(a, b), hab⟩ then f ⟨(a, b), hab⟩ else 0 := by
    intro p
    by_cases hp : p = ⟨(a, b), hab⟩
    · subst hp; simp [wedge2Coeff]
    · rw [if_neg hp]
      have hne1 : p.1 ≠ (a, b) := fun h => hp (Subtype.ext h)
      have hne2 : p.1 ≠ (b, a) := by
        intro h
        have := p.2
        rw [h] at this
        exact lt_asymm hab this
      rw [wedge2Coeff_eq_zero_of_not_mem hne1 hne2, zero_mul]
  simp_rw [hterm]
  simp

private lemma sum_raisePair_single_left {n : ℕ} {a b : Fin n} (hba : b < a)
    (f : Pair2 n → ℂ) :
    ∑ p : Pair2 n, wedge2Coeff a b p * f p = -f ⟨(b, a), hba⟩ := by
  have hterm : ∀ p : Pair2 n, wedge2Coeff a b p * f p =
      if p = ⟨(b, a), hba⟩ then -f ⟨(b, a), hba⟩ else 0 := by
    intro p
    by_cases hp : p = ⟨(b, a), hba⟩
    · subst hp
      have hne : (b, a) ≠ (a, b) := by intro h; exact ne_of_lt hba (congrArg Prod.fst h)
      simp [wedge2Coeff, hne]
    · rw [if_neg hp]
      have hne1 : p.1 ≠ (a, b) := by
        intro h
        have := p.2
        rw [h] at this
        exact lt_asymm hba this
      have hne2 : p.1 ≠ (b, a) := fun h => hp (Subtype.ext h)
      rw [wedge2Coeff_eq_zero_of_not_mem hne1 hne2, zero_mul]
  simp_rw [hterm]
  simp

private lemma raiseExt22_eval_eq_of_unique_preimage {n : ℕ} {i j : Fin n}
    {v : Ext22 n} (hv : raiseAct i j v = 0)
    (P₀ Q₀ : Ext22Basis n)
    (huniq : ∀ Q : Ext22Basis n, raiseExt22 i j P₀ Q ≠ 0 → Q = Q₀)
    (hne : raiseExt22 i j P₀ Q₀ ≠ 0) :
    v Q₀ = 0 := by
  have h0 := congrFun hv P₀
  unfold raiseAct at h0
  have hsum : ∑ Q : Ext22Basis n, raiseExt22 i j P₀ Q * v Q = raiseExt22 i j P₀ Q₀ * v Q₀ := by
    rw [Finset.sum_eq_single Q₀]
    · intro Q _ hQ
      have : raiseExt22 i j P₀ Q = 0 := by
        by_contra h
        exact hQ (huniq Q h)
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ Q₀) h
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left hne

private lemma unique_basis_of_weight_211 {n : ℕ} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y < z) (Q : Ext22Basis n)
    (hwx : weightAt Q x = 2) (hwy : weightAt Q y = 1) (hwz : weightAt Q z = 1) :
    (Q.1.1.1.1 = x ∨ Q.1.1.1.2 = x) ∧ (Q.1.2.1.1 = x ∨ Q.1.2.1.2 = x) ∧
    ((Q.1.1.1.1 = y ∨ Q.1.1.1.2 = y) ∧ (Q.1.2.1.1 = z ∨ Q.1.2.1.2 = z) ∨
     (Q.1.1.1.1 = z ∨ Q.1.1.1.2 = z) ∧ (Q.1.2.1.1 = y ∨ Q.1.2.1.2 = y)) := by
  have h1 : pairWeight Q.1.1 x ≤ 1 := by
    unfold pairWeight; have := ne_of_lt Q.1.1.2; split_ifs <;> omega
  have h2 : pairWeight Q.1.2 x ≤ 1 := by
    unfold pairWeight; have := ne_of_lt Q.1.2.2; split_ifs <;> omega
  rw [weightAt_eq_pairWeight] at hwx hwy hwz
  have hx1 : pairWeight Q.1.1 x = 1 := by omega
  have hx2 : pairWeight Q.1.2 x = 1 := by omega
  have hpx1 : Q.1.1.1.1 = x ∨ Q.1.1.1.2 = x := by
    unfold pairWeight at hx1; split_ifs at hx1 <;> simp_all
  have hpx2 : Q.1.2.1.1 = x ∨ Q.1.2.1.2 = x := by
    unfold pairWeight at hx2; split_ifs at hx2 <;> simp_all
  refine ⟨hpx1, hpx2, ?_⟩
  have hy_cases : pairWeight Q.1.1 y = 1 ∧ pairWeight Q.1.2 y = 0 ∨
                  pairWeight Q.1.1 y = 0 ∧ pairWeight Q.1.2 y = 1 := by omega
  rcases hy_cases with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · left
    have hpy1 : Q.1.1.1.1 = y ∨ Q.1.1.1.2 = y := by
      unfold pairWeight at hy1; split_ifs at hy1 <;> simp_all
    have hpz1 : pairWeight Q.1.1 z = 0 := by
      unfold pairWeight
      rcases hpx1 with h | h <;> rcases hpy1 with h' | h'
      · exact absurd (h.symm.trans h') hxy
      · rw [h, h']; simp [hxz, ne_of_lt hyz]
      · rw [h, h']; simp [hxz, ne_of_lt hyz]
      · exact absurd (h.symm.trans h') hxy
    have hz2 : pairWeight Q.1.2 z = 1 := by omega
    have hpz2 : Q.1.2.1.1 = z ∨ Q.1.2.1.2 = z := by
      unfold pairWeight at hz2; split_ifs at hz2 <;> simp_all
    exact ⟨hpy1, hpz2⟩
  · right
    have hpy2 : Q.1.2.1.1 = y ∨ Q.1.2.1.2 = y := by
      unfold pairWeight at hy2; split_ifs at hy2 <;> simp_all
    have hpz2 : pairWeight Q.1.2 z = 0 := by
      unfold pairWeight
      rcases hpx2 with h | h <;> rcases hpy2 with h' | h'
      · exact absurd (h.symm.trans h') hxy
      · rw [h, h']; simp [hxz, ne_of_lt hyz]
      · rw [h, h']; simp [hxz, ne_of_lt hyz]
      · exact absurd (h.symm.trans h') hxy
    have hz1 : pairWeight Q.1.1 z = 1 := by omega
    have hpz1 : Q.1.1.1.1 = z ∨ Q.1.1.1.2 = z := by
      unfold pairWeight at hz1; split_ifs at hz1 <;> simp_all
    exact ⟨hpz1, hpy2⟩

private lemma pair2_eq_of_mem_both {n : ℕ} {p : Pair2 n} {u v : Fin n} (huv : u < v)
    (hu : p.1.1 = u ∨ p.1.2 = u) (hv : p.1.1 = v ∨ p.1.2 = v) :
    p = ⟨(u, v), huv⟩ := by
  apply Subtype.ext
  have hp := p.2
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2
  · exact absurd (h1.symm.trans h2) (ne_of_lt huv)
  · exact Prod.ext h1 h2
  · rw [h1, h2] at hp; exact absurd hp (lt_asymm huv)
  · exact absurd (h1.symm.trans h2) (ne_of_lt huv)

private lemma eq_of_weight_211 {n : ℕ} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y < z) (Q P : Ext22Basis n)
    (hwxQ : weightAt Q x = 2) (hwyQ : weightAt Q y = 1) (hwzQ : weightAt Q z = 1)
    (hwxP : weightAt P x = 2) (hwyP : weightAt P y = 1) (hwzP : weightAt P z = 1) :
    Q = P := by
  have hQ := unique_basis_of_weight_211 hxy hxz hyz Q hwxQ hwyQ hwzQ
  have hP := unique_basis_of_weight_211 hxy hxz hyz P hwxP hwyP hwzP
  let pxy : Pair2 n :=
    if h : x < y then ⟨(x, y), h⟩ else ⟨(y, x), lt_of_le_of_ne (le_of_not_gt h) hxy.symm⟩
  let pxz : Pair2 n :=
    if h : x < z then ⟨(x, z), h⟩ else ⟨(z, x), lt_of_le_of_ne (le_of_not_gt h) hxz.symm⟩
  have hpair : ∀ (R : Ext22Basis n),
      (R.1.1.1.1 = x ∨ R.1.1.1.2 = x) → (R.1.2.1.1 = x ∨ R.1.2.1.2 = x) →
      ((R.1.1.1.1 = y ∨ R.1.1.1.2 = y) ∧ (R.1.2.1.1 = z ∨ R.1.2.1.2 = z) ∨
       (R.1.1.1.1 = z ∨ R.1.1.1.2 = z) ∧ (R.1.2.1.1 = y ∨ R.1.2.1.2 = y)) →
      (R.1 = (pxy, pxz) ∨ R.1 = (pxz, pxy)) := by
    intro R hx1 hx2 hyzR
    have hmk_xy : ∀ p : Pair2 n, (p.1.1 = x ∨ p.1.2 = x) → (p.1.1 = y ∨ p.1.2 = y) → p = pxy := by
      intro p hx hy
      dsimp [pxy]
      by_cases h : x < y
      · rw [dif_pos h]; exact pair2_eq_of_mem_both h hx hy
      · rw [dif_neg h]; exact pair2_eq_of_mem_both (lt_of_le_of_ne (le_of_not_gt h) hxy.symm) hy hx
    have hmk_xz : ∀ p : Pair2 n, (p.1.1 = x ∨ p.1.2 = x) → (p.1.1 = z ∨ p.1.2 = z) → p = pxz := by
      intro p hx hz
      dsimp [pxz]
      by_cases h : x < z
      · rw [dif_pos h]; exact pair2_eq_of_mem_both h hx hz
      · rw [dif_neg h]; exact pair2_eq_of_mem_both (lt_of_le_of_ne (le_of_not_gt h) hxz.symm) hz hx
    rcases hyzR with ⟨hy1, hz2⟩ | ⟨hz1, hy2⟩
    · left; exact Prod.ext (hmk_xy R.1.1 hx1 hy1) (hmk_xz R.1.2 hx2 hz2)
    · right; exact Prod.ext (hmk_xz R.1.1 hx1 hz1) (hmk_xy R.1.2 hx2 hy2)
  rcases hpair Q hQ.1 hQ.2.1 hQ.2.2 with hQ1 | hQ2 <;>
  rcases hpair P hP.1 hP.2.1 hP.2.2 with hP1 | hP2
  · exact Subtype.ext (hQ1.trans hP1.symm)
  · exfalso
    have h1 := Q.2; rw [hQ1] at h1
    have h2 := P.2; rw [hP2] at h2
    exact pair2_lt_asymm h1 h2
  · exfalso
    have h1 := Q.2; rw [hQ2] at h1
    have h2 := P.2; rw [hP1] at h2
    exact pair2_lt_asymm h1 h2
  · exact Subtype.ext (hQ2.trans hP2.symm)

private lemma mem_three_of_weight_1111 {n : ℕ} {a q r s : Fin n}
    (hpq : a < q) (hqr : q < r) (hrs : r < s) (Q : Ext22Basis n)
    (hwa : weightAt Q a = 1) (hwq : weightAt Q q = 1)
    (hwr : weightAt Q r = 1) (hws : weightAt Q s = 1) :
    Q = ⟨(⟨(a, q), hpq⟩, ⟨(r, s), hrs⟩), Or.inl (lt_trans hpq hqr)⟩ ∨
    Q = ⟨(⟨(a, r), lt_trans hpq hqr⟩, ⟨(q, s), lt_trans hqr hrs⟩), Or.inl hpq⟩ ∨
    Q = ⟨(⟨(a, s), lt_trans (lt_trans hpq hqr) hrs⟩, ⟨(q, r), hqr⟩), Or.inl hpq⟩ := by
  have hpr : a < r := lt_trans hpq hqr
  have hps : a < s := lt_trans hpr hrs
  have hqs : q < s := lt_trans hqr hrs
  rcases Q with ⟨⟨⟨⟨x1, x2⟩, hx12⟩, ⟨⟨x3, x4⟩, hx34⟩⟩, hxlt⟩
  let Q0 : Ext22Basis n := ⟨(⟨(x1, x2), hx12⟩, ⟨(x3, x4), hx34⟩), hxlt⟩
  have hmem_set : ∀ k : Fin n, 0 < weightAt Q0 k → k = a ∨ k = q ∨ k = r ∨ k = s := by
    intro k hk
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hka, hkq, hkr, hks⟩
    have hsub : ({a, q, r, s, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := weightAt Q0) hsub
    rw [sum_weightAt] at hle
    rw [Finset.sum_insert (by simp [ne_of_lt hpq, ne_of_lt hpr, ne_of_lt hps, hka.symm]),
        Finset.sum_insert (by simp [ne_of_lt hqr, ne_of_lt hqs, hkq.symm]),
        Finset.sum_insert (by simp [ne_of_lt hrs, hkr.symm]),
        Finset.sum_insert (by simp [hks.symm]),
        Finset.sum_singleton] at hle
    have hwa' : weightAt Q0 a = 1 := hwa
    have hwq' : weightAt Q0 q = 1 := hwq
    have hwr' : weightAt Q0 r = 1 := hwr
    have hws' : weightAt Q0 s = 1 := hws
    omega
  have hx1_in : x1 = a ∨ x1 = q ∨ x1 = r ∨ x1 = s :=
    hmem_set x1 (by unfold weightAt Q0; dsimp only; split_ifs <;> omega)
  have hx2_in : x2 = a ∨ x2 = q ∨ x2 = r ∨ x2 = s :=
    hmem_set x2 (by unfold weightAt Q0; dsimp only; split_ifs <;> omega)
  have hx3_in : x3 = a ∨ x3 = q ∨ x3 = r ∨ x3 = s :=
    hmem_set x3 (by unfold weightAt Q0; dsimp only; split_ifs <;> omega)
  have hx4_in : x4 = a ∨ x4 = q ∨ x4 = r ∨ x4 = s :=
    hmem_set x4 (by unfold weightAt Q0; dsimp only; split_ifs <;> omega)
  have hx1_eq : x1 = a := by
    have ha_in : x1 = a ∨ x2 = a ∨ x3 = a ∨ x4 = a := by
      unfold weightAt at hwa; dsimp only at hwa; split_ifs at hwa <;> simp_all
    have hle13 : x1 ≤ x3 := by rcases hxlt with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
    have hmin : a ≤ x1 := by
      rcases hx1_in with h | h | h | h
      · rw [h]
      · rw [h]; exact le_of_lt hpq
      · rw [h]; exact le_of_lt hpr
      · rw [h]; exact le_of_lt hps
    rcases ha_in with h | h | h | h
    · exact h
    · exact absurd (lt_of_le_of_lt hmin (h ▸ hx12)) (lt_irrefl a)
    · exact le_antisymm (le_trans hle13 (le_of_eq h)) hmin
    · exact absurd (lt_of_le_of_lt (le_trans hmin hle13) (h ▸ hx34)) (lt_irrefl a)
  subst x1
  have hne_aq : a ≠ q := ne_of_lt hpq
  have hne_ar : a ≠ r := ne_of_lt hpr
  have hne_as : a ≠ s := ne_of_lt hps
  have hne_qr : q ≠ r := ne_of_lt hqr
  have hne_qs : q ≠ s := ne_of_lt hqs
  have hne_rs : r ≠ s := ne_of_lt hrs
  rcases hx2_in with h2 | rfl | rfl | rfl
  · exact absurd (h2 ▸ hx12) (lt_irrefl a)
  · -- x2 = q
    rcases hx3_in with rfl | rfl | rfl | rfl <;>
    rcases hx4_in with rfl | rfl | rfl | rfl
    all_goals try exact absurd hx34 (lt_irrefl _)
    all_goals try exact absurd hx34 (lt_asymm hpq)
    all_goals try exact absurd hx34 (lt_asymm hpr)
    all_goals try exact absurd hx34 (lt_asymm hps)
    all_goals try exact absurd hx34 (lt_asymm hqr)
    all_goals try exact absurd hx34 (lt_asymm hqs)
    all_goals try exact absurd hx34 (lt_asymm hrs)
    all_goals try simp [weightAt, hne_aq, hne_ar, hne_as, hne_qr, hne_qs, hne_rs,
      hne_aq.symm, hne_ar.symm, hne_as.symm, hne_qr.symm, hne_qs.symm, hne_rs.symm] at hwa hwq hwr hws
    exact Or.inl rfl
  · -- x2 = r
    rcases hx3_in with rfl | rfl | rfl | rfl <;>
    rcases hx4_in with rfl | rfl | rfl | rfl
    all_goals try exact absurd hx34 (lt_irrefl _)
    all_goals try exact absurd hx34 (lt_asymm hpq)
    all_goals try exact absurd hx34 (lt_asymm hpr)
    all_goals try exact absurd hx34 (lt_asymm hps)
    all_goals try exact absurd hx34 (lt_asymm hqr)
    all_goals try exact absurd hx34 (lt_asymm hqs)
    all_goals try exact absurd hx34 (lt_asymm hrs)
    all_goals try simp [weightAt, hne_aq, hne_ar, hne_as, hne_qr, hne_qs, hne_rs,
      hne_aq.symm, hne_ar.symm, hne_as.symm, hne_qr.symm, hne_qs.symm, hne_rs.symm] at hwa hwq hwr hws
    exact Or.inr (Or.inl rfl)
  · -- x2 = s
    rcases hx3_in with rfl | rfl | rfl | rfl <;>
    rcases hx4_in with rfl | rfl | rfl | rfl
    all_goals try exact absurd hx34 (lt_irrefl _)
    all_goals try exact absurd hx34 (lt_asymm hpq)
    all_goals try exact absurd hx34 (lt_asymm hpr)
    all_goals try exact absurd hx34 (lt_asymm hps)
    all_goals try exact absurd hx34 (lt_asymm hqr)
    all_goals try exact absurd hx34 (lt_asymm hqs)
    all_goals try exact absurd hx34 (lt_asymm hrs)
    all_goals try simp [weightAt, hne_aq, hne_ar, hne_as, hne_qr, hne_qs, hne_rs,
      hne_aq.symm, hne_ar.symm, hne_as.symm, hne_qr.symm, hne_qs.symm, hne_rs.symm] at hwa hwq hwr hws
    exact Or.inr (Or.inr rfl)

private lemma highest_weight_unique {n : ℕ} (hn : 3 ≤ n) (v : Ext22 n)
    (hv : ∀ i j : Fin n, i < j → raiseAct i j v = 0) :
    ∀ P : Ext22Basis n, P ≠ hwBasis n hn → v P = 0 := by
  intro P hPne
  rcases P with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, hlt⟩
  let P0 : Ext22Basis n := ⟨(⟨(a, b), hab⟩, ⟨(c, d), hcd⟩), hlt⟩
  change v P0 = 0
  -- Case 1: a = c (so a < b < d)
  by_cases hac : a = c
  · subst hac
    have hbd : b < d := by
      rcases hlt with h1 | ⟨_, h2⟩
      · exact absurd rfl (ne_of_lt h1)
      · exact h2
    by_cases ha0 : 0 < a.1
    · -- Subcase 1a: 0 < a < b < d, apply E_{0, a} at Q0 = ((0, b), (a, d))
      let z0 : Fin n := ⟨0, by omega⟩
      have h0a : z0 < a := ha0
      let Q0 : Ext22Basis n :=
        ⟨(⟨(z0, b), lt_trans h0a hab⟩, ⟨(a, d), hcd⟩), Or.inl h0a⟩
      apply raiseExt22_eval_eq_of_unique_preimage (hv z0 a h0a) Q0 P0
      · intro Q hQ
        have hw := raiseExt22_weight (ne_of_lt h0a) hQ
        have hwaQ : weightAt Q a = 2 := by
          rw [hw.2.1]; unfold weightAt Q0
          simp [ne_of_lt h0a, ne_of_gt hab, ne_of_gt hcd]
        have hwbQ : weightAt Q b = 1 := by
          rw [← hw.1 b (ne_of_gt (lt_trans h0a hab)) (ne_of_gt hab)]
          unfold weightAt Q0
          simp [ne_of_lt (lt_trans h0a hab), ne_of_lt hab, ne_of_gt hbd]
        have hwdQ : weightAt Q d = 1 := by
          rw [← hw.1 d (ne_of_gt (lt_trans h0a hcd)) (ne_of_gt hcd)]
          unfold weightAt Q0
          simp [ne_of_lt (lt_trans h0a hcd), ne_of_lt hbd, ne_of_lt hcd]
        have hwaP : weightAt P0 a = 2 := by
          unfold weightAt P0; simp [ne_of_gt hab, ne_of_gt hcd]
        have hwbP : weightAt P0 b = 1 := by
          unfold weightAt P0; simp [ne_of_lt hab, ne_of_gt hbd]
        have hwdP : weightAt P0 d = 1 := by
          unfold weightAt P0; simp [ne_of_lt hcd, ne_of_lt hbd]
        exact eq_of_weight_211 (ne_of_lt hab) (ne_of_lt hcd) hbd Q P0 hwaQ hwbQ hwdQ hwaP hwbP hwdP
      · unfold raiseExt22 P0 Q0
        dsimp only
        have hs1 : ∑ p : Pair2 n,
            raisePair z0 a p ⟨(a, b), hab⟩ * ext22Coeff p ⟨(a, d), hcd⟩
              ⟨(⟨(z0, b), lt_trans h0a hab⟩, ⟨(a, d), hcd⟩), Or.inl h0a⟩ = 1 := by
          have h1 : ∀ p : Pair2 n, raisePair z0 a p ⟨(a, b), hab⟩ = wedge2Coeff z0 b p := by
            intro p; unfold raisePair; simp [ne_of_gt hab]
          simp_rw [h1]
          rw [sum_raisePair_single_right (lt_trans h0a hab)]
          simp [ext22Coeff]
        have hs2 : ∑ p : Pair2 n,
            raisePair z0 a p ⟨(a, d), hcd⟩ * ext22Coeff ⟨(a, b), hab⟩ p
              ⟨(⟨(z0, b), lt_trans h0a hab⟩, ⟨(a, d), hcd⟩), Or.inl h0a⟩ = 0 := by
          have h2 : ∀ p : Pair2 n, raisePair z0 a p ⟨(a, d), hcd⟩ = wedge2Coeff z0 d p := by
            intro p; unfold raisePair; simp [ne_of_gt hcd]
          simp_rw [h2]
          rw [sum_raisePair_single_right (lt_trans h0a hcd)]
          unfold ext22Coeff
          have hne1 : ((⟨(z0, b), lt_trans h0a hab⟩ : Pair2 n), (⟨(a, d), hcd⟩ : Pair2 n)) ≠
              ((⟨(a, b), hab⟩ : Pair2 n), (⟨(z0, d), lt_trans h0a hcd⟩ : Pair2 n)) := by
            intro h; exact ne_of_lt h0a (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.1) h)
          have hne2 : ((⟨(z0, b), lt_trans h0a hab⟩ : Pair2 n), (⟨(a, d), hcd⟩ : Pair2 n)) ≠
              ((⟨(z0, d), lt_trans h0a hcd⟩ : Pair2 n), (⟨(a, b), hab⟩ : Pair2 n)) := by
            intro h; exact ne_of_lt hbd (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.2) h)
          rw [if_neg hne1, if_neg hne2]
        rw [hs1, hs2, add_zero]
        exact one_ne_zero
    · -- a = 0
      have ha_val : a.1 = 0 := by omega
      have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha_val
      by_cases hb1 : 1 < b.1
      · -- Subcase 1b: a = 0, 1 < b < d, apply E_{1, b} at Q1 = ((a, 1), (a, d))
        let z1 : Fin n := ⟨1, by omega⟩
        have haz1 : a < z1 := by show a.1 < 1; omega
        have h1b : z1 < b := hb1
        let Q1 : Ext22Basis n :=
          ⟨(⟨(a, z1), haz1⟩, ⟨(a, d), hcd⟩), Or.inr ⟨rfl, lt_trans h1b hbd⟩⟩
        apply raiseExt22_eval_eq_of_unique_preimage (hv z1 b h1b) Q1 P0
        · intro Q hQ
          have hw := raiseExt22_weight (ne_of_lt h1b) hQ
          have hwaQ : weightAt Q a = 2 := by
            rw [← hw.1 a (ne_of_lt haz1) (ne_of_lt hab)]
            unfold weightAt Q1
            simp [ne_of_gt haz1, ne_of_gt hcd]
          have hwbQ : weightAt Q b = 1 := by
            rw [hw.2.1]; unfold weightAt Q1
            simp [ne_of_lt hab, ne_of_lt h1b, ne_of_gt hbd]
          have hwdQ : weightAt Q d = 1 := by
            rw [← hw.1 d (ne_of_gt (lt_trans h1b hbd)) (ne_of_gt hbd)]
            unfold weightAt Q1
            simp [ne_of_lt hcd, ne_of_lt (lt_trans h1b hbd)]
          have hwaP : weightAt P0 a = 2 := by
            unfold weightAt P0; simp [ne_of_gt hab, ne_of_gt hcd]
          have hwbP : weightAt P0 b = 1 := by
            unfold weightAt P0; simp [ne_of_lt hab, ne_of_gt hbd]
          have hwdP : weightAt P0 d = 1 := by
            unfold weightAt P0; simp [ne_of_lt hcd, ne_of_lt hbd]
          exact eq_of_weight_211 (ne_of_lt hab) (ne_of_lt hcd) hbd Q P0 hwaQ hwbQ hwdQ hwaP hwbP hwdP
        · unfold raiseExt22 P0 Q1
          dsimp only
          have hs1 : ∑ p : Pair2 n,
              raisePair z1 b p ⟨(a, b), hab⟩ * ext22Coeff p ⟨(a, d), hcd⟩
                ⟨(⟨(a, z1), haz1⟩, ⟨(a, d), hcd⟩), Or.inr ⟨rfl, lt_trans h1b hbd⟩⟩ = 1 := by
            have h1 : ∀ p : Pair2 n, raisePair z1 b p ⟨(a, b), hab⟩ = wedge2Coeff a z1 p := by
              intro p; unfold raisePair; simp [ne_of_lt hab]
            simp_rw [h1]
            rw [sum_raisePair_single_right haz1]
            simp [ext22Coeff]
          have hs2 : ∑ p : Pair2 n,
              raisePair z1 b p ⟨(a, d), hcd⟩ * ext22Coeff ⟨(a, b), hab⟩ p
                ⟨(⟨(a, z1), haz1⟩, ⟨(a, d), hcd⟩), Or.inr ⟨rfl, lt_trans h1b hbd⟩⟩ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [raisePair_not_mem (ne_of_lt hab) (ne_of_gt hbd), zero_mul]
          rw [hs1, hs2, add_zero]
          exact one_ne_zero
      · -- a = 0, b = 1
        have hb_val : b.1 = 1 := by have : a.1 < b.1 := hab; omega
        have hb_eq : b = ⟨1, by omega⟩ := Fin.ext hb_val
        have hd2 : 2 < d.1 := by
          have h1d : b.1 < d.1 := hbd
          by_contra hle
          have hd_eq : d = ⟨2, by omega⟩ := Fin.ext (by show d.1 = 2; omega)
          have hPeq : P0 = hwBasis n hn := by
            apply Subtype.ext
            apply Prod.ext
            · exact Subtype.ext (Prod.ext ha_eq hb_eq)
            · exact Subtype.ext (Prod.ext ha_eq hd_eq)
          exact hPne hPeq
        -- Subcase 1c: a = 0, b = 1, 2 < d, apply E_{2, d} at Qhw = ((a, b), (a, 2))
        let z2 : Fin n := ⟨2, by omega⟩
        have haz2 : a < z2 := by show a.1 < 2; omega
        have hbz2 : b < z2 := by show b.1 < 2; omega
        have h2d : z2 < d := hd2
        let Qhw : Ext22Basis n := ⟨(⟨(a, b), hab⟩, ⟨(a, z2), haz2⟩), Or.inr ⟨rfl, hbz2⟩⟩
        apply raiseExt22_eval_eq_of_unique_preimage (hv z2 d h2d) Qhw P0
        · intro Q hQ
          have hw := raiseExt22_weight (ne_of_lt h2d) hQ
          have hwaQ : weightAt Q a = 2 := by
            rw [← hw.1 a (ne_of_lt haz2) (ne_of_lt hcd)]
            unfold weightAt Qhw; simp [ne_of_gt hab, ne_of_gt haz2]
          have hwbQ : weightAt Q b = 1 := by
            rw [← hw.1 b (ne_of_lt hbz2) (ne_of_lt hbd)]
            unfold weightAt Qhw; simp [ne_of_lt hab, ne_of_gt hbz2]
          have hwdQ : weightAt Q d = 1 := by
            rw [hw.2.1]; unfold weightAt Qhw
            simp [ne_of_lt hcd, ne_of_lt hbd, ne_of_lt h2d]
          have hwaP : weightAt P0 a = 2 := by
            unfold weightAt P0; simp [ne_of_gt hab, ne_of_gt hcd]
          have hwbP : weightAt P0 b = 1 := by
            unfold weightAt P0; simp [ne_of_lt hab, ne_of_gt hbd]
          have hwdP : weightAt P0 d = 1 := by
            unfold weightAt P0; simp [ne_of_lt hcd, ne_of_lt hbd]
          exact eq_of_weight_211 (ne_of_lt hab) (ne_of_lt hcd) hbd Q P0 hwaQ hwbQ hwdQ hwaP hwbP hwdP
        · unfold raiseExt22 P0 Qhw
          dsimp only
          have hs1 : ∑ p : Pair2 n,
              raisePair z2 d p ⟨(a, b), hab⟩ * ext22Coeff p ⟨(a, d), hcd⟩
                ⟨(⟨(a, b), hab⟩, ⟨(a, z2), haz2⟩), Or.inr ⟨rfl, hbz2⟩⟩ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [raisePair_not_mem (ne_of_lt hcd) (ne_of_lt hbd), zero_mul]
          have hs2 : ∑ p : Pair2 n,
              raisePair z2 d p ⟨(a, d), hcd⟩ * ext22Coeff ⟨(a, b), hab⟩ p
                ⟨(⟨(a, b), hab⟩, ⟨(a, z2), haz2⟩), Or.inr ⟨rfl, hbz2⟩⟩ = 1 := by
            have h2 : ∀ p : Pair2 n, raisePair z2 d p ⟨(a, d), hcd⟩ = wedge2Coeff a z2 p := by
              intro p; unfold raisePair; simp [ne_of_lt hcd]
            simp_rw [h2]
            rw [sum_raisePair_single_right haz2]
            simp [ext22Coeff]
          rw [hs1, hs2, zero_add]
          exact one_ne_zero
  · -- a < c
    have hac_lt : a < c := by
      rcases hlt with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hac
    by_cases hbc : b = c
    · -- Case 2: a < b = c < d, apply E_{a, b} at Q2 = ((a, b), (a, d))
      subst hbc
      let Q2 : Ext22Basis n := ⟨(⟨(a, b), hab⟩, ⟨(a, d), lt_trans hab hcd⟩), Or.inr ⟨rfl, hcd⟩⟩
      apply raiseExt22_eval_eq_of_unique_preimage (hv a b hab) Q2 P0
      · intro Q hQ
        have hw := raiseExt22_weight (ne_of_lt hab) hQ
        have hwbQ : weightAt Q b = 2 := by
          rw [hw.2.1]; unfold weightAt Q2
          simp [ne_of_lt hab, ne_of_gt hcd]
        have hwaQ : weightAt Q a = 1 := by
          have hQ2a : weightAt Q2 a = 2 := by
            unfold weightAt Q2; simp [ne_of_gt hab, ne_of_gt (lt_trans hab hcd)]
          have hw_a : weightAt Q2 a = weightAt Q a + 1 := hw.2.2
          omega
        have hwdQ : weightAt Q d = 1 := by
          rw [← hw.1 d (ne_of_gt (lt_trans hab hcd)) (ne_of_gt hcd)]
          unfold weightAt Q2; simp [ne_of_lt (lt_trans hab hcd), ne_of_lt hcd]
        have hwbP : weightAt P0 b = 2 := by
          unfold weightAt P0; simp [ne_of_lt hab, ne_of_gt hcd]
        have hwaP : weightAt P0 a = 1 := by
          unfold weightAt P0; simp [ne_of_gt hab, ne_of_gt (lt_trans hab hcd)]
        have hwdP : weightAt P0 d = 1 := by
          unfold weightAt P0; simp [ne_of_lt (lt_trans hab hcd), ne_of_lt hcd]
        exact eq_of_weight_211 (ne_of_gt hab) (ne_of_lt hcd) (lt_trans hab hcd)
          Q P0 hwbQ hwaQ hwdQ hwbP hwaP hwdP
      · unfold raiseExt22 P0 Q2
        dsimp only
        have hs1 : ∑ p : Pair2 n,
            raisePair a b p ⟨(a, b), hab⟩ * ext22Coeff p ⟨(b, d), hcd⟩
              ⟨(⟨(a, b), hab⟩, ⟨(a, d), lt_trans hab hcd⟩), Or.inr ⟨rfl, hcd⟩⟩ = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          have : raisePair a b p ⟨(a, b), hab⟩ = 0 := by
            unfold raisePair; simp [ne_of_lt hab, wedge2Coeff_self]
          rw [this, zero_mul]
        have hs2 : ∑ p : Pair2 n,
            raisePair a b p ⟨(b, d), hcd⟩ * ext22Coeff ⟨(a, b), hab⟩ p
              ⟨(⟨(a, b), hab⟩, ⟨(a, d), lt_trans hab hcd⟩), Or.inr ⟨rfl, hcd⟩⟩ = 1 := by
          have h2 : ∀ p : Pair2 n, raisePair a b p ⟨(b, d), hcd⟩ = wedge2Coeff a d p := by
            intro p; unfold raisePair; simp [ne_of_gt hcd]
          simp_rw [h2]
          rw [sum_raisePair_single_right (lt_trans hab hcd)]
          simp [ext22Coeff]
        rw [hs1, hs2, zero_add]
        exact one_ne_zero
    · by_cases hbd : b = d
      · -- Case 3: a < c < b = d, apply E_{a, b} at Q3 = ((a, c), (a, b))
        subst hbd
        let Q3 : Ext22Basis n := ⟨(⟨(a, c), hac_lt⟩, ⟨(a, b), hab⟩), Or.inr ⟨rfl, hcd⟩⟩
        apply raiseExt22_eval_eq_of_unique_preimage (hv a b hab) Q3 P0
        · intro Q hQ
          have hw := raiseExt22_weight (ne_of_lt hab) hQ
          have hwbQ : weightAt Q b = 2 := by
            rw [hw.2.1]; unfold weightAt Q3
            simp [ne_of_lt hab, ne_of_lt hcd]
          have hwaQ : weightAt Q a = 1 := by
            have hQ3a : weightAt Q3 a = 2 := by
              unfold weightAt Q3; simp [ne_of_gt hac_lt, ne_of_gt hab]
            have hw_a : weightAt Q3 a = weightAt Q a + 1 := hw.2.2
            omega
          have hwcQ : weightAt Q c = 1 := by
            rw [← hw.1 c (ne_of_gt hac_lt) (ne_of_lt hcd)]
            unfold weightAt Q3; simp [ne_of_lt hac_lt, ne_of_gt hcd]
          have hwbP : weightAt P0 b = 2 := by
            unfold weightAt P0; simp [ne_of_lt hab, ne_of_lt hcd]
          have hwaP : weightAt P0 a = 1 := by
            unfold weightAt P0; simp [ne_of_gt hab, ne_of_gt hac_lt]
          have hwcP : weightAt P0 c = 1 := by
            unfold weightAt P0; simp [ne_of_lt hac_lt, ne_of_gt hcd]
          exact eq_of_weight_211 (ne_of_gt hab) (ne_of_gt hcd) hac_lt
            Q P0 hwbQ hwaQ hwcQ hwbP hwaP hwcP
        · unfold raiseExt22 P0 Q3
          dsimp only
          have hs1 : ∑ p : Pair2 n,
              raisePair a b p ⟨(a, b), hab⟩ * ext22Coeff p ⟨(c, b), hcd⟩
                ⟨(⟨(a, c), hac_lt⟩, ⟨(a, b), hab⟩), Or.inr ⟨rfl, hcd⟩⟩ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            have : raisePair a b p ⟨(a, b), hab⟩ = 0 := by
              unfold raisePair; simp [ne_of_lt hab, wedge2Coeff_self]
            rw [this, zero_mul]
          have hs2 : ∑ p : Pair2 n,
              raisePair a b p ⟨(c, b), hcd⟩ * ext22Coeff ⟨(a, b), hab⟩ p
                ⟨(⟨(a, c), hac_lt⟩, ⟨(a, b), hab⟩), Or.inr ⟨rfl, hcd⟩⟩ = 1 := by
            have h2 : ∀ p : Pair2 n, raisePair a b p ⟨(c, b), hcd⟩ = wedge2Coeff c a p := by
              intro p; unfold raisePair; simp [ne_of_lt hcd]
            simp_rw [h2]
            rw [sum_raisePair_single_left hac_lt]
            unfold ext22Coeff
            have hne : ((⟨(a, c), hac_lt⟩ : Pair2 n), (⟨(a, b), hab⟩ : Pair2 n)) ≠
                ((⟨(a, b), hab⟩ : Pair2 n), (⟨(a, c), hac_lt⟩ : Pair2 n)) := by
              intro h; exact ne_of_lt hcd (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.2) h)
            rw [if_neg hne, if_pos rfl]
            ring
          rw [hs1, hs2, zero_add]
          exact one_ne_zero
      · -- Case 4: 4 distinct indices a < q < r < s
        have hsort : ∃ (q r s : Fin n) (hpq : a < q) (hqr : q < r) (hrs : r < s),
            P0 = ⟨(⟨(a, q), hpq⟩, ⟨(r, s), hrs⟩), Or.inl (lt_trans hpq hqr)⟩ ∨
            P0 = ⟨(⟨(a, r), lt_trans hpq hqr⟩, ⟨(q, s), lt_trans hqr hrs⟩), Or.inl hpq⟩ ∨
            P0 = ⟨(⟨(a, s), lt_trans (lt_trans hpq hqr) hrs⟩, ⟨(q, r), hqr⟩), Or.inl hpq⟩ := by
          by_cases hbc_lt : b < c
          · exact ⟨b, c, d, hab, hbc_lt, hcd, Or.inl rfl⟩
          · have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hbc_lt) (Ne.symm hbc)
            by_cases hbd_lt : b < d
            · exact ⟨c, b, d, hac_lt, hcb, hbd_lt, Or.inr (Or.inl rfl)⟩
            · have hdb : d < b := lt_of_le_of_ne (le_of_not_gt hbd_lt) (Ne.symm hbd)
              exact ⟨c, d, b, hac_lt, hcd, hdb, Or.inr (Or.inr rfl)⟩
        rcases hsort with ⟨q, r, s, hpq, hqr, hrs, hP_mem⟩
        have hpr : a < r := lt_trans hpq hqr
        have hps : a < s := lt_trans hpr hrs
        have hqs : q < s := lt_trans hqr hrs
        let B1 : Ext22Basis n := ⟨(⟨(a, q), hpq⟩, ⟨(r, s), hrs⟩), Or.inl hpr⟩
        let B2 : Ext22Basis n := ⟨(⟨(a, r), hpr⟩, ⟨(q, s), hqs⟩), Or.inl hpq⟩
        let B3 : Ext22Basis n := ⟨(⟨(a, s), hps⟩, ⟨(q, r), hqr⟩), Or.inl hpq⟩
        have hB12 : B1 ≠ B2 := by intro h; exact ne_of_lt hqr (congrArg (fun x => x.1.1.1.2) h)
        have hB13 : B1 ≠ B3 := by intro h; exact ne_of_lt hqs (congrArg (fun x => x.1.1.1.2) h)
        have hB23 : B2 ≠ B3 := by intro h; exact ne_of_lt hrs (congrArg (fun x => x.1.1.1.2) h)
        -- Equation 1: E_{a, q} at T1 = ((a, r), (a, s)) gives v B2 - v B3 = 0
        let T1 : Ext22Basis n := ⟨(⟨(a, r), hpr⟩, ⟨(a, s), hps⟩), Or.inr ⟨rfl, hrs⟩⟩
        have hEq1 : v B2 - v B3 = 0 := by
          have h0 := congrFun (hv a q hpq) T1
          unfold raiseAct at h0
          have hsub : ∀ Q : Ext22Basis n, Q ∉ ({B1, B2, B3} : Finset (Ext22Basis n)) →
              raiseExt22 a q T1 Q * v Q = 0 := by
            intro Q hQ
            by_cases hr0 : raiseExt22 a q T1 Q = 0
            · rw [hr0, zero_mul]
            · exfalso
              have hw := raiseExt22_weight (ne_of_lt hpq) hr0
              have hwa : weightAt Q a = 1 := by
                have hT : weightAt T1 a = 2 := by unfold weightAt T1; simp [ne_of_gt hpr, ne_of_gt hps]
                have hw_a := hw.2.2; omega
              have hwq : weightAt Q q = 1 := by
                rw [hw.2.1]; unfold weightAt T1; simp [ne_of_lt hpq, ne_of_gt hqr, ne_of_gt hqs]
              have hwr : weightAt Q r = 1 := by
                rw [← hw.1 r (ne_of_gt hpr) (ne_of_gt hqr)]
                unfold weightAt T1; simp [ne_of_lt hpr, ne_of_gt hrs]
              have hws : weightAt Q s = 1 := by
                rw [← hw.1 s (ne_of_gt hps) (ne_of_gt hqs)]
                unfold weightAt T1; simp [ne_of_lt hps, ne_of_lt hrs]
              rcases mem_three_of_weight_1111 hpq hqr hrs Q hwa hwq hwr hws with rfl | rfl | rfl <;>
                exact hQ (by simp [B1, B2, B3])
          rw [← Finset.sum_subset (Finset.subset_univ ({B1, B2, B3} : Finset (Ext22Basis n)))
                (fun Q _ hQ => hsub Q hQ),
              Finset.sum_insert (by simp [hB12, hB13]),
              Finset.sum_insert (by simp [hB23]),
              Finset.sum_singleton] at h0
          have hc1 : raiseExt22 a q T1 B1 = 0 := by
            unfold raiseExt22 B1 T1; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  have : raisePair a q p ⟨(a, q), hpq⟩ = 0 := by
                    unfold raisePair; simp [ne_of_lt hpq, wedge2Coeff_self]
                  rw [this, zero_mul],
                Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_gt hqr) (ne_of_gt hqs), zero_mul],
                add_zero]
          have hc2 : raiseExt22 a q T1 B2 = 1 := by
            unfold raiseExt22 B2 T1; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hpq) (ne_of_gt hqr), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a q p ⟨(q, s), hqs⟩ = wedge2Coeff a s p := by
              intro p; unfold raisePair; simp [ne_of_gt hqs]
            simp_rw [h2]; rw [sum_raisePair_single_right hps]; simp [ext22Coeff]
          have hc3 : raiseExt22 a q T1 B3 = -1 := by
            unfold raiseExt22 B3 T1; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hpq) (ne_of_gt hqs), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a q p ⟨(q, r), hqr⟩ = wedge2Coeff a r p := by
              intro p; unfold raisePair; simp [ne_of_gt hqr]
            simp_rw [h2]; rw [sum_raisePair_single_right hpr]
            unfold ext22Coeff
            have hne : ((⟨(a, r), hpr⟩ : Pair2 n), (⟨(a, s), hps⟩ : Pair2 n)) ≠
                ((⟨(a, s), hps⟩ : Pair2 n), (⟨(a, r), hpr⟩ : Pair2 n)) := by
              intro h; exact ne_of_lt hrs (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.2) h)
            rw [if_neg hne, if_pos rfl]
          rw [hc1, hc2, hc3] at h0
          calc v B2 - v B3 = 0 * v B1 + (1 * v B2 + -1 * v B3) := by ring
            _ = 0 := h0
        -- Equation 2: E_{a, r} at T2 = ((a, q), (a, s)) gives v B1 + v B3 = 0
        let T2 : Ext22Basis n := ⟨(⟨(a, q), hpq⟩, ⟨(a, s), hps⟩), Or.inr ⟨rfl, hqs⟩⟩
        have hEq2 : v B1 + v B3 = 0 := by
          have h0 := congrFun (hv a r hpr) T2
          unfold raiseAct at h0
          have hsub : ∀ Q : Ext22Basis n, Q ∉ ({B1, B2, B3} : Finset (Ext22Basis n)) →
              raiseExt22 a r T2 Q * v Q = 0 := by
            intro Q hQ
            by_cases hr0 : raiseExt22 a r T2 Q = 0
            · rw [hr0, zero_mul]
            · exfalso
              have hw := raiseExt22_weight (ne_of_lt hpr) hr0
              have hwa : weightAt Q a = 1 := by
                have hT : weightAt T2 a = 2 := by unfold weightAt T2; simp [ne_of_gt hpq, ne_of_gt hps]
                have hw_a := hw.2.2; omega
              have hwr : weightAt Q r = 1 := by
                rw [hw.2.1]; unfold weightAt T2; simp [ne_of_lt hpr, ne_of_lt hqr, ne_of_gt hrs]
              have hwq : weightAt Q q = 1 := by
                rw [← hw.1 q (ne_of_gt hpq) (ne_of_lt hqr)]
                unfold weightAt T2; simp [ne_of_lt hpq, ne_of_gt hqs]
              have hws : weightAt Q s = 1 := by
                rw [← hw.1 s (ne_of_gt hps) (ne_of_gt hrs)]
                unfold weightAt T2; simp [ne_of_lt hps, ne_of_lt hqs]
              rcases mem_three_of_weight_1111 hpq hqr hrs Q hwa hwq hwr hws with rfl | rfl | rfl <;>
                exact hQ (by simp [B1, B2, B3])
          rw [← Finset.sum_subset (Finset.subset_univ ({B1, B2, B3} : Finset (Ext22Basis n)))
                (fun Q _ hQ => hsub Q hQ),
              Finset.sum_insert (by simp [hB12, hB13]),
              Finset.sum_insert (by simp [hB23]),
              Finset.sum_singleton] at h0
          have hc1 : raiseExt22 a r T2 B1 = 1 := by
            unfold raiseExt22 B1 T2; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hpr) (ne_of_lt hqr), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a r p ⟨(r, s), hrs⟩ = wedge2Coeff a s p := by
              intro p; unfold raisePair; simp [ne_of_gt hrs]
            simp_rw [h2]; rw [sum_raisePair_single_right hps]; simp [ext22Coeff]
          have hc2 : raiseExt22 a r T2 B2 = 0 := by
            unfold raiseExt22 B2 T2; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  have : raisePair a r p ⟨(a, r), hpr⟩ = 0 := by
                    unfold raisePair; simp [ne_of_lt hpr, wedge2Coeff_self]
                  rw [this, zero_mul],
                Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hqr) (ne_of_gt hrs), zero_mul],
                add_zero]
          have hc3 : raiseExt22 a r T2 B3 = 1 := by
            unfold raiseExt22 B3 T2; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hpr) (ne_of_gt hrs), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a r p ⟨(q, r), hqr⟩ = wedge2Coeff q a p := by
              intro p; unfold raisePair; simp [ne_of_lt hqr]
            simp_rw [h2]; rw [sum_raisePair_single_left hpq]
            unfold ext22Coeff
            have hne : ((⟨(a, q), hpq⟩ : Pair2 n), (⟨(a, s), hps⟩ : Pair2 n)) ≠
                ((⟨(a, s), hps⟩ : Pair2 n), (⟨(a, q), hpq⟩ : Pair2 n)) := by
              intro h; exact ne_of_lt hqs (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.2) h)
            rw [if_neg hne, if_pos rfl]; ring
          rw [hc1, hc2, hc3] at h0
          calc v B1 + v B3 = 1 * v B1 + (0 * v B2 + 1 * v B3) := by ring
            _ = 0 := h0
        -- Equation 3: E_{a, s} at T3 = ((a, q), (a, r)) gives -v B1 + v B2 = 0
        let T3 : Ext22Basis n := ⟨(⟨(a, q), hpq⟩, ⟨(a, r), hpr⟩), Or.inr ⟨rfl, hqr⟩⟩
        have hEq3 : -v B1 + v B2 = 0 := by
          have h0 := congrFun (hv a s hps) T3
          unfold raiseAct at h0
          have hsub : ∀ Q : Ext22Basis n, Q ∉ ({B1, B2, B3} : Finset (Ext22Basis n)) →
              raiseExt22 a s T3 Q * v Q = 0 := by
            intro Q hQ
            by_cases hr0 : raiseExt22 a s T3 Q = 0
            · rw [hr0, zero_mul]
            · exfalso
              have hw := raiseExt22_weight (ne_of_lt hps) hr0
              have hwa : weightAt Q a = 1 := by
                have hT : weightAt T3 a = 2 := by unfold weightAt T3; simp [ne_of_gt hpq, ne_of_gt hpr]
                have hw_a := hw.2.2; omega
              have hws : weightAt Q s = 1 := by
                rw [hw.2.1]; unfold weightAt T3; simp [ne_of_lt hps, ne_of_lt hqs, ne_of_lt hrs]
              have hwq : weightAt Q q = 1 := by
                rw [← hw.1 q (ne_of_gt hpq) (ne_of_lt hqs)]
                unfold weightAt T3; simp [ne_of_lt hpq, ne_of_gt hqr]
              have hwr : weightAt Q r = 1 := by
                rw [← hw.1 r (ne_of_gt hpr) (ne_of_lt hrs)]
                unfold weightAt T3; simp [ne_of_lt hpr, ne_of_lt hqr]
              rcases mem_three_of_weight_1111 hpq hqr hrs Q hwa hwq hwr hws with rfl | rfl | rfl <;>
                exact hQ (by simp [B1, B2, B3])
          rw [← Finset.sum_subset (Finset.subset_univ ({B1, B2, B3} : Finset (Ext22Basis n)))
                (fun Q _ hQ => hsub Q hQ),
              Finset.sum_insert (by simp [hB12, hB13]),
              Finset.sum_insert (by simp [hB23]),
              Finset.sum_singleton] at h0
          have hc1 : raiseExt22 a s T3 B1 = -1 := by
            unfold raiseExt22 B1 T3; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hps) (ne_of_lt hqs), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a s p ⟨(r, s), hrs⟩ = wedge2Coeff r a p := by
              intro p; unfold raisePair; simp [ne_of_lt hrs]
            simp_rw [h2]; rw [sum_raisePair_single_left hpr]; simp [ext22Coeff]
          have hc2 : raiseExt22 a s T3 B2 = 1 := by
            unfold raiseExt22 B2 T3; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hps) (ne_of_lt hrs), zero_mul],
                zero_add]
            have h2 : ∀ p : Pair2 n, raisePair a s p ⟨(q, s), hqs⟩ = wedge2Coeff q a p := by
              intro p; unfold raisePair; simp [ne_of_lt hqs]
            simp_rw [h2]; rw [sum_raisePair_single_left hpq]
            unfold ext22Coeff
            have hne : ((⟨(a, q), hpq⟩ : Pair2 n), (⟨(a, r), hpr⟩ : Pair2 n)) ≠
                ((⟨(a, r), hpr⟩ : Pair2 n), (⟨(a, q), hpq⟩ : Pair2 n)) := by
              intro h; exact ne_of_lt hqr (congrArg (fun x : Pair2 n × Pair2 n => x.1.1.2) h)
            rw [if_neg hne, if_pos rfl]; ring
          have hc3 : raiseExt22 a s T3 B3 = 0 := by
            unfold raiseExt22 B3 T3; dsimp only
            rw [Finset.sum_eq_zero fun p _ => by
                  have : raisePair a s p ⟨(a, s), hps⟩ = 0 := by
                    unfold raisePair; simp [ne_of_lt hps, wedge2Coeff_self]
                  rw [this, zero_mul],
                Finset.sum_eq_zero fun p _ => by
                  rw [raisePair_not_mem (ne_of_lt hqs) (ne_of_lt hrs), zero_mul],
                add_zero]
          rw [hc1, hc2, hc3] at h0
          calc -v B1 + v B2 = -1 * v B1 + (1 * v B2 + 0 * v B3) := by ring
            _ = 0 := h0
        have h2B3 : (2 : ℂ) * v B3 = 0 := by
          calc (2 : ℂ) * v B3 = -(v B2 - v B3) + (v B1 + v B3) + (-v B1 + v B2) := by ring
            _ = -0 + 0 + 0 := by rw [hEq1, hEq2, hEq3]
            _ = 0 := by ring
        have hB3_0 : v B3 = 0 := (mul_eq_zero.mp h2B3).resolve_left (by norm_num)
        have hB2_0 : v B2 = 0 := by
          calc v B2 = (v B2 - v B3) + v B3 := by ring
            _ = 0 + 0 := by rw [hEq1, hB3_0]
            _ = 0 := add_zero 0
        have hB1_0 : v B1 = 0 := by
          calc v B1 = (v B1 + v B3) - v B3 := by ring
            _ = 0 - 0 := by rw [hEq2, hB3_0]
            _ = 0 := sub_zero 0
        rcases hP_mem with h | h | h <;> rw [h]
        · exact hB1_0
        · exact hB2_0
        · exact hB3_0

private lemma highest_weight_iff {n : ℕ} (hn : 3 ≤ n) (v : Ext22 n) :
    (∀ i j : Fin n, i < j → raiseAct i j v = 0) ↔
      ∃ c : ℂ, v = fun P => if P = hwBasis n hn then c else 0 := by
  constructor
  · intro hv
    refine ⟨v (hwBasis n hn), ?_⟩
    funext P
    by_cases h : P = hwBasis n hn
    · subst h; simp
    · rw [if_neg h]
      exact highest_weight_unique hn v hv P h
  · rintro ⟨c, rfl⟩ i j hij
    funext P
    unfold raiseAct
    simp only [Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [raiseExt22_hw_zero hn hij P, zero_mul]

/-! ### Section 5: Assembly of Main Theorem -/

private theorem main_proof (n : ℕ) :
    (∀ v : Ext22 n, (∀ U : Matrix (Fin n) (Fin n) ℂ, IsSU U → ext22Act U v = v) → v = 0) ∧
    (8 * Fintype.card (Ext22Basis n) = (n + 1) * n * (n - 1) * (n - 2) ∧
     Fintype.card (Ext22Basis n) = Fintype.card (SSYT211 n)) ∧
    ((∀ (R : Type) [CommRing R] (x : Fin n → R),
        ext22Char x = schur211 x ∧
        ext22Char x = elemSymm 1 x * elemSymm 3 x - elemSymm 4 x) ∧
     (∀ d : Fin n → ℂ,
        ∑ P : Ext22Basis n, ext22Matrix (Matrix.diagonal d) P P = ext22Char d)) ∧
    (∀ hn : 3 ≤ n,
      (∀ v : Ext22 n,
        (∀ i j : Fin n, i < j → raiseAct i j v = 0) ↔
          ∃ c : ℂ, v = fun P => if P = hwBasis n hn then c else 0) ∧
      (∀ d : Fin n → ℂ,
        ext22Act (Matrix.diagonal d) (fun P => if P = hwBasis n hn then 1 else 0) =
          fun P => if P = hwBasis n hn then
            d ⟨0, by omega⟩ ^ 2 * d ⟨1, by omega⟩ * d ⟨2, by omega⟩ else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_nonzero_SU_fixed
  · exact ⟨card_ext22Basis_formula n, Fintype.card_congr (ext22EquivSSYT n)⟩
  · refine ⟨fun R _ x => ?_, trace_ext22_diagonal⟩
    exact ⟨ext22Char_eq_schur211 x,
      (ext22Char_eq_schur211 x).trans (schur211_eq_jacobiTrudi x)⟩
  · intro hn
    exact ⟨highest_weight_iff hn, hw_diagonal_action hn⟩

end OMA.P_mo_449281

theorem OMA.solution : type_of% @OMA.S_mo_449281.main :=
  fun n => OMA.P_mo_449281.main_proof n

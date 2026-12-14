import OMAStatements.S_mo_19103

namespace OMA.S_mo_19103_proof

open Finset OMA.S_mo_19103

private lemma conj_pow {R : Type*} [CommRing R] {r : ℕ}
    (F a b : Matrix (Fin r) (Fin r) R) (hab : a * b = 1) (hba : b * a = 1) :
    ∀ n : ℕ, (b * F * a) ^ n = b * F ^ n * a
  | 0 => by simp [hba]
  | n + 1 => by
    rw [pow_succ, pow_succ, conj_pow F a b hab hba n]
    calc
      (b * F ^ n * a) * (b * F * a) = b * F ^ n * (a * b) * F * a := by
        simp only [mul_assoc]
      _ = b * (F ^ n * F) * a := by rw [hab, mul_one, mul_assoc b]

private lemma rotate_pow {R : Type*} [CommRing R] {r : ℕ}
    (a b : Matrix (Fin r) (Fin r) R) :
    ∀ n : ℕ, b * (a * b) ^ n = (b * a) ^ n * b
  | 0 => by simp
  | n + 1 => calc
    b * (a * b) ^ (n + 1) = (b * a) * (b * (a * b) ^ n) := by
      rw [pow_succ']
      simp only [mul_assoc]
    _ = (b * a) ^ (n + 1) * b := by
      rw [rotate_pow a b n, pow_succ' (b * a)]
      simp only [mul_assoc]

private def flip {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  if i ∈ S then S.erase i else insert i S

private lemma mem_flip {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) :
    j ∈ flip S i ↔ if j = i then j ∉ S else j ∈ S := by
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [flip, hi]
  · by_cases hi : i ∈ S <;> simp [flip, hi, h]

private lemma flip_twice {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    flip (flip S i) i = S := by
  ext j
  by_cases h : j = i <;> simp [mem_flip, h]

private lemma flip_comm {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) :
    flip (flip S i) j = flip (flip S j) i := by
  ext k
  simp only [mem_flip]
  by_cases hi : k = i <;> by_cases hj : k = j
  · simp only [if_pos hi, if_pos hj]
  · simp only [if_pos hi, if_neg hj]
  · simp only [if_neg hi, if_pos hj]
  · simp only [if_neg hi, if_neg hj]

private def sgn {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : R :=
  (-1 : R) ^ (S.filter (· < i)).card

private lemma sgn_flip {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) :
    (sgn (flip S i) j : R) = if i < j then -sgn S j else sgn S j := by
  unfold sgn flip
  by_cases hij : i < j
  · rw [if_pos hij]
    by_cases hi : i ∈ S
    · rw [if_pos hi, filter_erase]
      have h := card_erase_add_one (s := S.filter (· < j)) (a := i)
        (mem_filter.mpr ⟨hi, hij⟩)
      rw [← h, pow_succ]
      simp
    · rw [if_neg hi, filter_insert, if_pos hij,
        card_insert_of_notMem (by simp [hi]), pow_succ]
      simp
  · rw [if_neg hij]
    by_cases hi : i ∈ S
    · rw [if_pos hi, filter_erase, erase_eq_of_notMem (by simp [hij])]
    · rw [if_neg hi, filter_insert, if_neg hij]

private lemma sgn_sq {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    (sgn S i : R) * sgn S i = 1 := by
  rw [← sq, sgn, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

private def coeff {R : Type*} {m : ℕ} (v φ : Fin m → R) (S : Finset (Fin m)) (i : Fin m) : R :=
  if i ∈ S then v i else φ i

private lemma koszul_sum {R : Type*} [CommRing R] {m : ℕ}
    (v φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    koszulOp v φ ω S = ∑ i, sgn S i * coeff v φ S i * ω (flip S i) := by
  rw [← sum_sdiff (subset_univ S)]
  unfold koszulOp extWedge extContract
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    simp [sgn, coeff, flip, hn]
  · apply sum_congr rfl
    intro i hi
    simp [sgn, coeff, flip, hi]

private lemma sum_diagonal {R : Type*} [AddCommMonoid R] {m : ℕ}
    (f : Fin m → Fin m → R) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + ∑ p : Fin m × Fin m, if p.1 = p.2 then 0 else f p.1 p.2 := by
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    (∑ j, f i j) =
        ∑ j, ((if i = j then f i j else 0) + (if i = j then 0 else f i j)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp [h]
    _ = _ := by rw [sum_add_distrib]; simp

private lemma koszul_sq {R : Type*} [CommRing R] {m : ℕ}
    (v φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    koszulOp v φ (koszulOp v φ ω) S = (∑ i, φ i * v i) * ω S := by
  simp_rw [koszul_sum, Finset.mul_sum]
  let f (i j : Fin m) : R :=
    sgn S i * coeff v φ S i *
      (sgn (flip S i) j * coeff v φ (flip S i) j * ω (flip (flip S i) j))
  change (∑ i, ∑ j, f i j) = _
  rw [sum_diagonal]
  have hcancel (i j : Fin m) (h : i ≠ j) : f i j + f j i = 0 := by
    unfold f
    rw [flip_comm S i j]
    simp only [sgn_flip, coeff, mem_flip, if_neg h, if_neg h.symm]
    rcases lt_or_gt_of_ne h with hij | hji
    · rw [if_pos hij, if_neg hij.not_gt]
      ring
    · rw [if_neg hji.not_gt, if_pos hji]
      ring
  have hoff : (∑ p : Fin m × Fin m, if p.1 = p.2 then 0 else f p.1 p.2) = 0 := by
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      by_cases h : i = j
      · subst j
        simp
      · simpa [h, Ne.symm h] using hcancel i j h
    · rintro ⟨i, j⟩ hn he
      have h : i = j := congrArg Prod.snd he
      exact hn (by simp [h])
    · simp
    · simp
  rw [hoff, add_zero, sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [f, flip_twice, sgn_flip, lt_irrefl, if_false, coeff, mem_flip]
  have hs : (sgn S i : R) * sgn S i = 1 := sgn_sq S i
  by_cases hi : i ∈ S <;> simp [hi]
  all_goals
    calc
      _ = (sgn S i * sgn S i) * (φ i * v i * ω S) := by ring
      _ = _ := by rw [hs, one_mul]

private lemma koszul_parity {R : Type*} [CommRing R] {m : ℕ}
    (v φ : Fin m → R) (ω : Finset (Fin m) → R) (p q : ℕ) (hpq : p + q = 1)
    (hω : ∀ T, T.card % 2 = q → ω T = 0)
    (S : Finset (Fin m)) (hS : S.card % 2 = p) :
    koszulOp v φ ω S = 0 := by
  have hw : extWedge v ω S = 0 := by
    unfold extWedge
    apply sum_eq_zero
    intro i hi
    have h := card_erase_add_one hi
    rw [hω (S.erase i) (by omega), mul_zero]
  have hc : extContract φ ω S = 0 := by
    unfold extContract
    apply sum_eq_zero
    intro i hi
    have h := card_insert_of_notMem (mem_sdiff.mp hi).2
    rw [hω (insert i S) (by omega), mul_zero]
  simp [koszulOp, hw, hc]

end OMA.S_mo_19103_proof

open Finset OMA.S_mo_19103 OMA.S_mo_19103_proof in
theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F a b hab hba n
    refine ⟨conj_pow F a b hab hba n, ?_⟩
    have hneg : -(b * F * a) = b * (-F) * a := by simp only [mul_neg, neg_mul]
    rw [hneg, conj_pow (-F) a b hab hba n, Matrix.trace_mul_comm (b * (-F) ^ n) a,
      ← mul_assoc a b, hab, one_mul, sub_self]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P₁ S₁ P₂ S₂
      simp only [superTrace, blockMul, mul_zero, zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm P₁ P₂, Matrix.trace_mul_comm S₁ S₂, sub_self]
    · intro Q₁ R₁ Q₂ R₂
      simp only [superTrace, blockMul, mul_zero, zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm Q₁ R₂, Matrix.trace_mul_comm Q₂ R₁]
      ring
    · intro a b
      refine ⟨by simp [blockMul], ?_⟩
      intro n hn
      cases n with
      | zero => omega
      | succ k =>
        simp only [superTrace]
        have hpow : (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
          rw [rotate_pow a b k, mul_assoc, ← pow_succ]
        rw [hpow, Matrix.trace_mul_comm (b * (a * b) ^ k) a, ← mul_assoc, ← pow_succ', sub_self]
  · intro R _ m v φ ω
    have hw (η : Finset (Fin m) → R) : koszulOp v (fun _ => 0) η = extWedge v η := by
      funext S
      simp [koszulOp, extContract]
    have hc (η : Finset (Fin m) → R) : koszulOp (fun _ => 0) φ η = extContract φ η := by
      funext S
      simp [koszulOp, extWedge]
    refine ⟨?_, ?_, koszul_sq v φ ω, ?_, ?_⟩
    · intro S
      simpa only [hw, zero_mul, sum_const_zero] using koszul_sq v (fun _ => 0) ω S
    · intro S
      simpa only [hc, mul_zero, sum_const_zero, zero_mul] using koszul_sq (fun _ => 0) φ ω S
    · exact koszul_parity v φ ω 0 1 (by decide)
    · exact koszul_parity v φ ω 1 0 (by decide)
  · intro R _ m u
    have hch : koszulCh u = ∏ i, (1 - u i) := by
      simp only [koszulCh, sub_eq_add_neg, Finset.prod_one_add, Finset.powerset_univ]
      apply sum_congr rfl
      intro S _
      rw [Finset.prod_neg]
    refine ⟨hch, ?_⟩
    intro x t hxt
    rw [hch]
    calc
      (∏ i, (1 - u i)) = ∏ i, (x i * t i) := prod_congr rfl fun i _ => hxt i
      _ = (∏ i, x i) * (∏ i, t i) := prod_mul_distrib

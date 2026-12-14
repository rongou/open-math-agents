import OMAStatements.S_mo_237817

namespace OMA.S_mo_237817

lemma iter_formula {R : Type} [CommRing R] {n : ℕ} (e X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (ad e)^[k] X = ∑ m ∈ Finset.range (k+1),
      (k.choose m) • (e ^ m * X * (-e) ^ (k - m)) := by
  set L : Module.End R (Matrix (Fin n) (Fin n) R) := LinearMap.mulLeft R e
  set Rr : Module.End R (Matrix (Fin n) (Fin n) R) := LinearMap.mulRight R (-e)
  have had : ⇑(L + Rr) = ad e := by
    funext Y; simp [L, Rr, ad, sub_eq_add_neg]
  have hc : Commute L Rr := LinearMap.commute_mulLeft_right e (-e)
  rw [← had, ← Module.End.coe_pow, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Rr, L, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    Module.End.natCast_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

lemma neg_pow_smul {R : Type} [CommRing R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    (-e) ^ j = ((-1 : R) ^ j) • e ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.smul_mul, mul_neg, smul_neg, mul_neg_one, neg_smul]

lemma shift_pow {R : Type} [CommRing R] (n k : ℕ) (i j : Fin n) :
    (shift R n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.ext_iff, add_zero]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [shift, Matrix.of_apply]
    by_cases h : j.val = i.val + (k + 1)
    · rw [Finset.sum_eq_single ⟨i.val + k, by omega⟩]
      · simp
        rw [if_pos (by omega), if_pos h]
      · intro b _ hb
        have : b.val ≠ i.val + k := fun h' => hb (Fin.ext h')
        simp [this]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro l _
      split_ifs <;> first | (exfalso; omega) | simp

lemma shift_pow_eq_zero {R : Type} [CommRing R] (n k : ℕ) (hk : n ≤ k) :
    shift R n ^ k = 0 := by
  ext i j
  rw [shift_pow]
  simp only [Matrix.zero_apply]
  rw [if_neg]; omega

end OMA.S_mo_237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  open OMA.S_mo_237817 in
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_⟩
  · intro X _
    rw [iter_formula]
    apply Finset.sum_eq_zero
    intro m hm
    have hm := Finset.mem_range.1 hm
    by_cases h : n ≤ m
    · rw [shift_pow_eq_zero _ _ h]; simp
    · rw [neg_pow_smul, shift_pow_eq_zero n (2 * n - 1 - m) (by omega)]; simp
  · have h0 : 0 < n := by omega
    refine ⟨Matrix.single ⟨n-1, by omega⟩ ⟨0, h0⟩ (1:ℚ), ?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro ⟨h1, h2⟩
      rw [Fin.ext_iff] at h1 h2
      simp at h1 h2
      omega
    · intro h
      have := congrFun (congrFun h ⟨0, h0⟩) ⟨n-1, by omega⟩
      rw [iter_formula, Matrix.sum_apply, Finset.sum_eq_single (n-1)] at this
      · rw [Matrix.smul_apply, neg_pow_smul, Matrix.mul_smul, Matrix.smul_apply,
          Matrix.mul_apply, Finset.sum_eq_single ⟨0, h0⟩] at this
        · rw [Matrix.mul_single_apply_same, shift_pow, shift_pow] at this
          simp at this
          exact (Nat.choose_pos (by omega)).ne' (this (by omega))
        · intro b _ hb
          rw [Matrix.mul_single_apply_of_ne (hbj := hb)]; simp
        · simp
      · intro b hb hb'
        have hb := Finset.mem_range.1 hb
        by_cases h : n ≤ b
        · rw [shift_pow_eq_zero _ _ h]; simp
        · rw [neg_pow_smul, shift_pow_eq_zero n (2 * n - 2 - b) (by omega)]; simp
      · intro h'; exfalso; simp at h'; omega
  · intro n p hn hp hnp X _
    rw [iter_formula]
    apply Finset.sum_eq_zero
    intro m hm
    have hm := Finset.mem_range.1 hm
    by_cases h0 : m = 0
    · subst h0; rw [neg_pow_smul, shift_pow_eq_zero n (p - 0) (by omega)]; simp
    by_cases hp' : m = p
    · subst hp'; rw [shift_pow_eq_zero _ _ hnp]; simp
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self h0 (by omega)), zero_smul]

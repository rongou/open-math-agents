import OMAStatements.S_mo_275274
import Mathlib

namespace OMA.P_mo_275274

open Polynomial OMA.S_mo_275274

private lemma addChar_sum_eq_ite {A : Type*} [AddCommGroup A] [Fintype A]
    (ψ : AddChar A ℂ) :
    ∑ c : A, ψ c = if ψ = 0 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with h0
  · subst h0
    simp
  · have hex : ∃ c₀ : A, ψ c₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      apply h0
      ext c
      exact hall c
    obtain ⟨c₀, hc₀⟩ := hex
    have hmul : ψ c₀ * ∑ c : A, ψ c = ∑ c : A, ψ c := by
      rw [Finset.mul_sum]
      have h1 : ∀ c : A, ψ c₀ * ψ c = ψ (c₀ + c) := fun c => (ψ.map_add_eq_mul c₀ c).symm
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addLeft c₀) (fun c => ψ c)
    have hsub : (ψ c₀ - 1) * ∑ c : A, ψ c = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc₀)

private lemma addChar_star_eq_neg {A : Type*} [AddCommGroup A] [Fintype A]
    (ψ : AddChar A ℂ) (c : A) :
    star (ψ c) = (-ψ) c := by
  have hpow : ψ c ^ Fintype.card A = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖ψ c‖ = 1 := by
    have h1 : ‖ψ c‖ ^ Fintype.card A = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card A := Fintype.card_pos
    have hnn : 0 ≤ ‖ψ c‖ := norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ hnn hlt hpos.ne') h1
    · exact ne_of_gt (one_lt_pow₀ hgt hpos.ne') h1
  have hmul : ψ c * star (ψ c) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hinv : ψ c * (-ψ) c = 1 := by
    change (ψ + -ψ) c = 1
    simp
  have hne : ψ c ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hinv.symm)

private def qTranspose {A : Type*} [AddCommGroup A] (q : A ≃+ AddChar A ℂ) (b : A) :
    AddChar A ℂ where
  toFun c := q c b
  map_zero_eq_one' := by simp
  map_add_eq_mul' c₁ c₂ := by simp

private lemma fourier_mul_conjTranspose {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) :
    fourier q * (fourier q).conjTranspose = 1 := by
  have hcard : 0 < Fintype.card A := Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card A) : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hrt_ne : (Real.sqrt (Fintype.card A) : ℂ) ≠ 0 := by
    intro h0
    have : (Fintype.card A : ℂ) = 0 := by rw [← hsq, h0]; norm_num
    exact Nat.cast_ne_zero.mpr hcard.ne' this
  ext a₁ a₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ c : A,
      fourier q a₁ c * (fourier q).conjTranspose c a₂ =
        (q (a₁ - a₂) c) / (Fintype.card A : ℂ) := by
    intro c
    simp only [S_mo_275274.fourier, Matrix.conjTranspose_apply]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    rw [addChar_star_eq_neg, show (-q a₂) c = q (-a₂) c from by rw [map_neg]]
    have hmul : q a₁ c * q (-a₂) c = q (a₁ - a₂) c := by
      rw [sub_eq_add_neg, map_add]
      rfl
    rw [div_mul_div_comm, hmul, ← sq, hsq]
  simp_rw [hterm, ← Finset.sum_div, addChar_sum_eq_ite]
  by_cases h : a₁ = a₂
  · subst h
    simp [Nat.cast_ne_zero.mpr hcard.ne']
  · have hne : q (a₁ - a₂) ≠ 0 := by
      intro h0
      have : a₁ - a₂ = 0 := q.injective (h0.trans (map_zero q).symm)
      exact h (sub_eq_zero.mp this)
    rw [if_neg hne, if_neg h, zero_div]

private lemma fourier_pow_eq_one {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) :
    fourier q ^ (2 * (Fintype.card A).factorial) = 1 := by
  have hcard : 0 < Fintype.card A := Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card A) : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hunit : (fourier q).conjTranspose * fourier q = 1 :=
    mul_eq_one_comm.mp (fourier_mul_conjTranspose q)
  let f : A → A := fun b => q.symm (-qTranspose q b)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hEq
    have hqT : qTranspose q b₁ = qTranspose q b₂ := by
      have := congrArg q hEq
      simp only [f, AddEquiv.apply_symm_apply, neg_inj] at this
      exact this
    have hcol : ∀ c : A, fourier q c b₁ = fourier q c b₂ := by
      intro c
      simp only [S_mo_275274.fourier]
      have hc : q c b₁ = q c b₂ := congrFun (congrArg DFunLike.coe hqT) c
      rw [hc]
    have h1 : ((fourier q).conjTranspose * fourier q) b₁ b₂ =
        ((fourier q).conjTranspose * fourier q) b₁ b₁ := by
      simp only [Matrix.mul_apply]
      congr 1; ext c; rw [hcol c]
    rw [hunit, Matrix.one_apply, Matrix.one_apply_eq] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact zero_ne_one h1
  let σ : Equiv.Perm A := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hsq_eq : ∀ a b : A, (fourier q ^ 2) a b = if a = σ b then 1 else 0 := by
    intro a b
    rw [sq, Matrix.mul_apply]
    have hterm : ∀ c : A,
        fourier q a c * fourier q c b = ((q a + qTranspose q b) c) / (Fintype.card A : ℂ) := by
      intro c
      simp only [S_mo_275274.fourier, div_mul_div_comm, ← sq, hsq]
      rfl
    simp_rw [hterm, ← Finset.sum_div, addChar_sum_eq_ite]
    have hiff : q a + qTranspose q b = 0 ↔ a = σ b := by
      constructor
      · intro h0
        have h1 : q a = -qTranspose q b := eq_neg_of_add_eq_zero_left h0
        simpa [σ, f] using congrArg q.symm h1
      · intro h0
        rw [h0]
        change q (q.symm (-qTranspose q b)) + qTranspose q b = 0
        rw [AddEquiv.apply_symm_apply, neg_add_cancel]
    by_cases h : a = σ b
    · rw [if_pos (hiff.mpr h), if_pos h, div_self (Nat.cast_ne_zero.mpr hcard.ne')]
    · rw [if_neg (mt hiff.mp h), if_neg h, zero_div]
  have hpow_perm : ∀ k : ℕ, ∀ a b : A,
      ((fourier q ^ 2) ^ k) a b = if a = (σ ^ k) b then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro a b
      simp [Matrix.one_apply]
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, hsq_eq]
      rw [Finset.sum_eq_single (σ b)]
      · simp [pow_succ]
      · intro c _ hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [pow_mul]
  ext a b
  rw [hpow_perm, Matrix.one_apply]
  have hord : σ ^ (Fintype.card A).factorial = 1 := by
    rw [← Fintype.card_perm]
    exact pow_card_eq_one
  rw [hord]
  by_cases hab : a = b <;> simp [hab]

private lemma root_mem_nthRoots {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) {z : ℂ} (hz : z ∈ (fourier q).charpoly.roots) :
    z ∈ nthRootsFinset (2 * (Fintype.card A).factorial) (1 : ℂ) := by
  have hNpos : 0 < 2 * (Fintype.card A).factorial :=
    Nat.mul_pos (by norm_num) (Nat.factorial_pos _)
  rw [mem_nthRootsFinset hNpos]
  have hisRoot : (fourier q).charpoly.IsRoot z := (mem_roots (fourier q).charpoly_monic.ne_zero).mp hz
  have hsc : Matrix.scalar A z = z • (1 : Matrix A A ℂ) := by
    ext a b; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hdet : (z • (1 : Matrix A A ℂ) - fourier q).det = 0 := by
    rw [← hsc, ← Matrix.eval_charpoly]
    exact hisRoot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : (fourier q).mulVec v = z • v := by
    have h1 : (z • (1 : Matrix A A ℂ)).mulVec v - (fourier q).mulVec v = 0 := by
      rwa [← Matrix.sub_mulVec]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (sub_eq_zero.mp h1).symm
  have heig_pow : ∀ k : ℕ, (fourier q ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hN := heig_pow (2 * (Fintype.card A).factorial)
  rw [fourier_pow_eq_one q, Matrix.one_mulVec] at hN
  have hsub : (z ^ (2 * (Fintype.card A).factorial) - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hN, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)

end OMA.P_mo_275274

open Polynomial OMA.S_mo_275274 OMA.P_mo_275274 in
theorem OMA.solution : type_of% @OMA.S_mo_275274.main := by
  intro A _ _ _ q
  have hcard : 0 < Fintype.card A := Fintype.card_pos
  have hrt_ne : (Real.sqrt (Fintype.card A) : ℂ) ≠ 0 := by
    have hsq : (Real.sqrt (Fintype.card A) : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (Nat.cast_nonneg _)
    intro h0
    have : (Fintype.card A : ℂ) = 0 := by rw [← hsq, h0]; norm_num
    exact Nat.cast_ne_zero.mpr hcard.ne' this
  have htr : ∑ a : A, q a a = (Real.sqrt (Fintype.card A) : ℂ) * (fourier q).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    congr 1; ext a
    simp only [Matrix.diag_apply, OMA.S_mo_275274.fourier]
    exact (mul_div_cancel₀ _ hrt_ne).symm
  rw [htr]
  congr 1
  have htr_roots : (fourier q).trace = (fourier q).charpoly.roots.sum := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,
      (IsAlgClosed.splits (fourier q).charpoly).nextCoeff_eq_neg_sum_roots_of_monic
        (fourier q).charpoly_monic,
      neg_neg]
  rw [htr_roots]
  rw [Finset.sum_multiset_count]
  have hsub : (fourier q).charpoly.roots.toFinset ⊆
      nthRootsFinset (2 * (Fintype.card A).factorial) (1 : ℂ) := by
    intro z hz
    exact root_mem_nthRoots q (Multiset.mem_toFinset.mp hz)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [count_roots, nsmul_eq_mul]
  · intro z _ hz_not
    have h0 : rootMultiplicity z (fourier q).charpoly = 0 := by
      rw [← count_roots]
      exact Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hz_not)
    rw [count_roots, h0]
    simp

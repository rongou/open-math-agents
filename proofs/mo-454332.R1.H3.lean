import OMAReductions.R_mo_454332_R1
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- Step mo-454332.R1.H3 of reduction mo-454332.R1.
-- The body below is the ACCEPTED root proof proofs/mo-454332.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_454332, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_454332).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA.P_mo_454332

open OMA.S_mo_454332

/-! ### Part 1: Classical `p = 1` sharp surjectivity bound (`m ≥ q - 1`) -/

private lemma exists_linear_sep {K : Type 0} [Field K] {n : ℕ} {u v : Fin n → K}
    (hu : u ≠ 0) (huv : ∀ c : K, v ≠ c • u) :
    ∃ f : MvPolynomial (Fin n) K,
      f.IsHomogeneous 1 ∧ MvPolynomial.eval u f = 1 ∧ MvPolynomial.eval v f = 0 := by
  have hk0 : ∃ k₀ : Fin n, u k₀ ≠ 0 := by
    by_contra h
    apply hu
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hk0
  have hk1 : ∃ k₁ : Fin n, v k₁ ≠ (v k₀ / u k₀) * u k₁ := by
    by_contra h
    apply huv (v k₀ / u k₀)
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k₁, hk₁⟩ := hk1
  let d : K := u k₀ * v k₁ - v k₀ * u k₁
  have hd : d ≠ 0 := by
    intro h0
    apply hk₁
    have heq : u k₀ * v k₁ = v k₀ * u k₁ := sub_eq_zero.mp h0
    rw [div_mul_eq_mul_div, eq_div_iff hk₀, mul_comm (v k₁) (u k₀)]
    exact heq
  let f : MvPolynomial (Fin n) K :=
    MvPolynomial.C d⁻¹ * (MvPolynomial.C (v k₁) * MvPolynomial.X k₀ -
      MvPolynomial.C (v k₀) * MvPolynomial.X k₁)
  refine ⟨f, ?_, ?_, ?_⟩
  · have h1 : (MvPolynomial.C (v k₁) * MvPolynomial.X k₀ : MvPolynomial (Fin n) K).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (v k₁)).mul (MvPolynomial.isHomogeneous_X K k₀)
    have h2 : (MvPolynomial.C (v k₀) * MvPolynomial.X k₁ : MvPolynomial (Fin n) K).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (v k₀)).mul (MvPolynomial.isHomogeneous_X K k₁)
    simpa [f] using (MvPolynomial.isHomogeneous_C (Fin n) d⁻¹).mul (h1.sub h2)
  · simp only [f, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hcomm : v k₁ * u k₀ - v k₀ * u k₁ = d := by simp only [d, mul_comm (v k₁) (u k₀)]
    rw [hcomm, inv_mul_cancel₀ hd]
  · simp only [f, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [mul_comm (v k₁) (v k₀), sub_self, mul_zero]

private lemma exists_linear_unit {K : Type 0} [Field K] {n : ℕ} {u : Fin n → K} (hu : u ≠ 0) :
    ∃ ℓ : MvPolynomial (Fin n) K, ℓ.IsHomogeneous 1 ∧ MvPolynomial.eval u ℓ = 1 := by
  have hk0 : ∃ k₀ : Fin n, u k₀ ≠ 0 := by
    by_contra h
    apply hu
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hk0
  refine ⟨MvPolynomial.C (u k₀)⁻¹ * MvPolynomial.X k₀, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin n) (u k₀)⁻¹).mul (MvPolynomial.isHomogeneous_X K k₀)
  · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, inv_mul_cancel₀ hk₀]

private lemma finset_prod_isHomogeneous {K : Type 0} [Field K] {n : ℕ} {ι : Type 0}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (hf : ∀ j ∈ s, (f j).IsHomogeneous 1) :
    (∏ j ∈ s, f j).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_one (Fin n) K
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [add_comm] using h1.mul h2

private lemma evalPoints_surjective (K : Type 0) [Field K] (n q m : ℕ)
    (x : Fin q → Fin n → K) (hx : PairwiseNonCollinear K x) (hm : q - 1 ≤ m) :
    Function.Surjective (evalPoints x m) := by
  classical
  have hbasis : ∀ i : Fin q, ∃ g : MvPolynomial (Fin n) K,
      g.IsHomogeneous m ∧ MvPolynomial.eval (x i) g = 1 ∧
      ∀ j : Fin q, j ≠ i → MvPolynomial.eval (x j) g = 0 := by
    intro i
    obtain ⟨ℓ, hℓ_hom, hℓ_eval⟩ := exists_linear_unit (hx.1 i)
    have hsep : ∀ j : Fin q, ∃ f : MvPolynomial (Fin n) K,
        f.IsHomogeneous 1 ∧ MvPolynomial.eval (x i) f = 1 ∧
        (j ≠ i → MvPolynomial.eval (x j) f = 0) := by
      intro j
      by_cases hji : j = i
      · exact ⟨ℓ, hℓ_hom, hℓ_eval, fun h => (h hji).elim⟩
      · obtain ⟨f, hf1, hfi, hfj⟩ := exists_linear_sep (hx.1 i) (hx.2 j i hji)
        exact ⟨f, hf1, hfi, fun _ => hfj⟩
    choose f hf_hom hfi hfj using hsep
    let s : Finset (Fin q) := Finset.univ.erase i
    have hs_card : s.card = q - 1 := by
      simp [s, Finset.card_erase_of_mem (Finset.mem_univ i)]
    let g : MvPolynomial (Fin n) K := ℓ ^ (m - (q - 1)) * ∏ j ∈ s, f j
    refine ⟨g, ?_, ?_, ?_⟩
    · have hpow : (ℓ ^ (m - (q - 1))).IsHomogeneous (m - (q - 1)) := by
        simpa [one_mul] using hℓ_hom.pow (m - (q - 1))
      have hprod : (∏ j ∈ s, f j).IsHomogeneous (q - 1) := by
        rw [← hs_card]
        exact finset_prod_isHomogeneous s f (fun j _ => hf_hom j)
      have hdeg : (m - (q - 1)) + (q - 1) = m := Nat.sub_add_cancel hm
      rw [← hdeg]
      exact hpow.mul hprod
    · simp only [g, map_mul, map_pow, map_prod, hℓ_eval, one_pow, one_mul]
      exact Finset.prod_eq_one (fun j _ => hfi j)
    · intro j hji
      simp only [g, map_mul, map_prod]
      have hmem : j ∈ s := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hzero : ∏ k ∈ s, MvPolynomial.eval (x j) (f k) = 0 :=
        Finset.prod_eq_zero hmem (hfj j hji)
      rw [hzero, mul_zero]
  choose g hg_hom hgi hgj using hbasis
  intro y
  let F : MvPolynomial (Fin n) K := ∑ i : Fin q, MvPolynomial.C (y i) * g i
  have hF_hom : F.IsHomogeneous m := by
    change (∑ i : Fin q, MvPolynomial.C (y i) * g i) ∈ MvPolynomial.homogeneousSubmodule (Fin n) K m
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have hmul : (MvPolynomial.C (y i) * g i).IsHomogeneous m := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (y i)).mul (hg_hom i)
    exact hmul
  refine ⟨⟨F, hF_hom⟩, funext fun j => ?_⟩
  change MvPolynomial.eval (x j) F = y j
  simp only [F, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single j]
  · rw [hgi j, mul_one]
  · intro i _ hij
    rw [hgj i j hij.symm, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-! ### Part 2: Elementary 1-variable differentiation induction and specialization -/

private lemma exists_eval_ne_zero {K : Type 0} [Field K] [CharZero K] {σ : Type 0}
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) : ∃ v : σ → K, MvPolynomial.eval v Q ≠ 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra h
  apply hQ
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  by_contra hv
  exact h ⟨v, hv⟩

private lemma exists_good_line {K : Type 0} [Field K] [CharZero K] {n q : ℕ}
    (P : Fin q → MvPolynomial (Fin n) K) (hP : PairwiseNonCollinear K P) :
    ∃ a b : Fin n → K,
      (∀ i : Fin q, MvPolynomial.eval a (P i) ≠ 0) ∧
      (∀ i j : Fin q, i ≠ j →
        MvPolynomial.eval a (P i) * MvPolynomial.eval b (P j) ≠
        MvPolynomial.eval b (P i) * MvPolynomial.eval a (P j)) := by
  classical
  let inlP : Fin q → MvPolynomial (Fin n ⊕ Fin n) K :=
    fun i => MvPolynomial.rename Sum.inl (P i)
  let inrP : Fin q → MvPolynomial (Fin n ⊕ Fin n) K :=
    fun i => MvPolynomial.rename Sum.inr (P i)
  let Q₁ : MvPolynomial (Fin n ⊕ Fin n) K := ∏ i : Fin q, inlP i
  let Q₂ : MvPolynomial (Fin n ⊕ Fin n) K :=
    ∏ i : Fin q, ∏ j ∈ Finset.univ.erase i, (inlP i * inrP j - inrP i * inlP j)
  have hinl_ne : ∀ i : Fin q, inlP i ≠ 0 := by
    intro i h0
    obtain ⟨a, ha⟩ := exists_eval_ne_zero (hP.1 i)
    have hval := congrArg (MvPolynomial.eval (Sum.elim a a)) h0
    simp only [inlP, MvPolynomial.eval_rename, map_zero] at hval
    exact ha hval
  have hpair_ne : ∀ i j : Fin q, i ≠ j → inlP i * inrP j - inrP i * inlP j ≠ 0 := by
    intro i j hij h0
    obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero (hP.1 j)
    let c : K := MvPolynomial.eval a₀ (P i) / MvPolynomial.eval a₀ (P j)
    have hdiff_ne : P i - c • P j ≠ 0 := by
      intro hd
      exact hP.2 i j hij c (sub_eq_zero.mp hd)
    obtain ⟨b₀, hb₀⟩ := exists_eval_ne_zero hdiff_ne
    have hval := congrArg (MvPolynomial.eval (Sum.elim a₀ b₀)) h0
    simp only [inlP, inrP, map_sub, map_mul, MvPolynomial.eval_rename, map_zero] at hval
    have heq : MvPolynomial.eval a₀ (P i) * MvPolynomial.eval b₀ (P j) =
        MvPolynomial.eval b₀ (P i) * MvPolynomial.eval a₀ (P j) := sub_eq_zero.mp hval
    apply hb₀
    rw [map_sub, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, sub_eq_zero]
    rw [show c * MvPolynomial.eval b₀ (P j) =
      (MvPolynomial.eval a₀ (P i) * MvPolynomial.eval b₀ (P j)) / MvPolynomial.eval a₀ (P j) by
      simp only [c, div_mul_eq_mul_div]]
    rw [heq, mul_div_cancel_right₀ _ ha₀]
  have hQ₁_ne : Q₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hinl_ne i)
  have hQ₂_ne : Q₂ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    exact hpair_ne i j (Finset.mem_erase.mp hj).1.symm
  obtain ⟨v, hv⟩ := exists_eval_ne_zero (mul_ne_zero hQ₁_ne hQ₂_ne)
  let a : Fin n → K := v ∘ Sum.inl
  let b : Fin n → K := v ∘ Sum.inr
  have hv1 : MvPolynomial.eval v Q₁ ≠ 0 := left_ne_zero_of_mul (by simpa [map_mul] using hv)
  have hv2 : MvPolynomial.eval v Q₂ ≠ 0 := right_ne_zero_of_mul (by simpa [map_mul] using hv)
  refine ⟨a, b, ?_, ?_⟩
  · intro i
    have hprod : ∏ k : Fin q, MvPolynomial.eval a (P k) ≠ 0 := by
      simpa [Q₁, inlP, a, map_prod, MvPolynomial.eval_rename] using hv1
    exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  · intro i j hij
    have hprod : ∏ k : Fin q, ∏ l ∈ Finset.univ.erase k,
        (MvPolynomial.eval a (P k) * MvPolynomial.eval b (P l) -
          MvPolynomial.eval b (P k) * MvPolynomial.eval a (P l)) ≠ 0 := by
      simpa [Q₂, inlP, inrP, a, b, map_prod, map_sub, map_mul, MvPolynomial.eval_rename] using hv2
    have hi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    have hj := (Finset.prod_ne_zero_iff.mp hi) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    exact sub_ne_zero.mp hj

private noncomputable def lineSpec {K : Type 0} [Field K] {n : ℕ} (a b : Fin n → K) :
    MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun k => Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k))

private lemma lineSpec_eval_zero {K : Type 0} [Field K] {n : ℕ} (a b : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    (lineSpec a b F).eval 0 = MvPolynomial.eval b F := by
  have hcomp : (Polynomial.evalRingHom (0 : K)).comp (lineSpec a b) = MvPolynomial.eval b := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineSpec]
    · intro k; simp [lineSpec]
  exact RingHom.congr_fun hcomp F

private lemma linear_pow_natDegree_le {K : Type 0} [Field K] (u v : K) (d : ℕ) :
    ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ d).natDegree ≤ d := by
  have h1 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
    · simp [Polynomial.natDegree_C]
  exact le_trans (Polynomial.natDegree_pow_le) (by simpa using Nat.mul_le_mul_left d h1)

private lemma linear_pow_coeff {K : Type 0} [Field K] (u v : K) (d : ℕ) :
    ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ d).coeff d = u ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have hlt : ∀ k : ℕ, d < k →
        ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ d).coeff k = 0 := fun k hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (linear_pow_natDegree_le u v d) hk)
    rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hlt (d + 1) (Nat.lt_succ_self d),
      zero_mul, add_zero, ih]

private lemma lineSpec_monomial_natDegree_le {K : Type 0} [Field K] {n : ℕ}
    (a b : Fin n → K) (s : Fin n →₀ ℕ) (c : K) (p : ℕ)
    (hs : ∑ k ∈ s.support, s k = p) :
    (lineSpec a b (MvPolynomial.monomial s c)).natDegree ≤ p := by
  simp only [lineSpec, MvPolynomial.eval₂Hom_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le c _) ?_
  have hprod : (s.prod fun k e => (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ e).natDegree ≤
      ∑ k ∈ s.support, ((Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ s k).natDegree :=
    Polynomial.natDegree_prod_le _ _
  refine le_trans hprod ?_
  rw [← hs]
  exact Finset.sum_le_sum (fun k _ => linear_pow_natDegree_le (a k) (b k) (s k))

private lemma lineSpec_monomial_coeff {K : Type 0} [Field K] {n : ℕ}
    (a b : Fin n → K) (s : Fin n →₀ ℕ) (c : K) (p : ℕ)
    (hs : ∑ k ∈ s.support, s k = p) :
    (lineSpec a b (MvPolynomial.monomial s c)).coeff p = c * s.prod (fun k e => a k ^ e) := by
  have hprod_aux : ∀ (t : Finset (Fin n)),
      (∏ k ∈ t, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ s k).natDegree ≤
        ∑ k ∈ t, s k ∧
      (∏ k ∈ t, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ s k).coeff (∑ k ∈ t, s k) =
        ∏ k ∈ t, a k ^ s k := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Finset.prod_insert hk]
      have hd1 := linear_pow_natDegree_le (a k) (b k) (s k)
      have hd2 := ih.1
      refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hd1 hd2), ?_⟩
      have hcmul : ∀ (u v : Polynomial K) (du dv : ℕ), u.natDegree ≤ du → v.natDegree ≤ dv →
          (u * v).coeff (du + dv) = u.coeff du * v.coeff dv := by
        intro u v du dv hdu hdv
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (du, dv)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : du < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdu h1), zero_mul]
          · have h2 : dv < x.2 := by
              by_contra hle
              apply hne
              ext <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdv h2), mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim
      rw [hcmul _ _ _ _ hd1 hd2, linear_pow_coeff, ih.2]
  simp only [lineSpec, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul]
  congr 1
  rw [← hs]
  exact (hprod_aux s.support).2

private lemma lineSpec_homogeneous_natDegree_le {K : Type 0} [Field K] {n p : ℕ}
    (a b : Fin n → K) {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous p) :
    (lineSpec a b F).natDegree ≤ p := by
  rw [F.as_sum, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le p, ?_⟩
  intro s hs
  have hdeg : ∑ k ∈ s.support, s k = p := by
    have hmem := hF (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hmem
  exact lineSpec_monomial_natDegree_le a b s (MvPolynomial.coeff s F) p hdeg

private lemma lineSpec_homogeneous_coeff {K : Type 0} [Field K] {n p : ℕ}
    (a b : Fin n → K) {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous p) :
    (lineSpec a b F).coeff p = MvPolynomial.eval a F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hdeg : ∑ k ∈ s.support, s k = p := by
    have hmem := hF (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hmem
  rw [lineSpec_monomial_coeff a b s (MvPolynomial.coeff s F) p hdeg, MvPolynomial.eval_monomial]

private lemma derivative_eq_zero_iff_natDegree_eq_zero {K : Type 0} [Field K] [CharZero K]
    (A : Polynomial K) : Polynomial.derivative A = 0 ↔ A.natDegree = 0 := by
  constructor
  · intro h
    by_contra hne
    have hcoeff : (Polynomial.derivative A).coeff (A.natDegree - 1) = 0 := by rw [h]; rfl
    rw [Polynomial.coeff_derivative] at hcoeff
    have hsub : A.natDegree - 1 + 1 = A.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
    have hcast : ((A.natDegree - 1 : ℕ) : K) + 1 = (A.natDegree : K) := by
      exact_mod_cast hsub
    rw [hsub, hcast] at hcoeff
    have hA_ne : A ≠ 0 := fun h0 => hne (by simp [h0])
    have hlc : A.coeff A.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_ne
    have hnat : ((A.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_ne_zero hlc hnat hcoeff
  · intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]

private lemma wronskian_zero_implies_collinear {K : Type 0} [Field K] [CharZero K]
    (A B : Polynomial K) (hB : B ≠ 0)
    (hW : Polynomial.derivative A * B = A * Polynomial.derivative B) :
    ∃ c : K, A = Polynomial.C c * B := by
  have hstrong : ∀ d : ℕ, ∀ A : Polynomial K, A.natDegree ≤ d →
      Polynomial.derivative A * B = A * Polynomial.derivative B →
      ∃ c : K, A = Polynomial.C c * B := by
    intro d
    induction d with
    | zero =>
      intro A hAd hW
      have hA0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero hAd
      by_cases hA_zero : A = 0
      · exact ⟨0, by simp [hA_zero]⟩
      · have hAd' : Polynomial.derivative A = 0 :=
          (derivative_eq_zero_iff_natDegree_eq_zero A).mpr hA0
        rw [hAd', zero_mul] at hW
        have hBd' : Polynomial.derivative B = 0 :=
          (mul_eq_zero.mp hW.symm).resolve_left hA_zero
        have hB0 : B.natDegree = 0 :=
          (derivative_eq_zero_iff_natDegree_eq_zero B).mp hBd'
        have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0
        have hB0_ne : B.coeff 0 ≠ 0 := by
          intro hc0; apply hB; rw [hB_eq, hc0, map_zero]
        refine ⟨A.coeff 0 / B.coeff 0, ?_⟩
        calc A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0
          _ = Polynomial.C (A.coeff 0 / B.coeff 0 * B.coeff 0) := by rw [div_mul_cancel₀ _ hB0_ne]
          _ = Polynomial.C (A.coeff 0 / B.coeff 0) * Polynomial.C (B.coeff 0) := map_mul _ _ _
          _ = Polynomial.C (A.coeff 0 / B.coeff 0) * B := by rw [← hB_eq]
    | succ d ih =>
      intro A hAd hW
      by_cases hle : A.natDegree ≤ d
      · exact ih A hle hW
      · have hAdeg : A.natDegree = d + 1 := Nat.le_antisymm hAd (Nat.lt_of_not_ge hle)
        have hA_ne : A ≠ 0 := fun h0 => by simp [h0] at hAdeg
        have hAdeg_ne : A.natDegree ≠ 0 := by omega
        have hAd'_ne : Polynomial.derivative A ≠ 0 :=
          mt (derivative_eq_zero_iff_natDegree_eq_zero A).mp hAdeg_ne
        have hBd'_ne : Polynomial.derivative B ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hW
          exact hAd'_ne ((mul_eq_zero.mp hW).resolve_right hB)
        have hBdeg_ne : B.natDegree ≠ 0 :=
          mt (derivative_eq_zero_iff_natDegree_eq_zero B).mpr hBd'_ne
        have hAsub : A.natDegree - 1 + 1 = A.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hAdeg_ne)
        have hAcast : ((A.natDegree - 1 : ℕ) : K) + 1 = (A.natDegree : K) := by
          exact_mod_cast hAsub
        have hBsub : B.natDegree - 1 + 1 = B.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hBdeg_ne)
        have hBcast : ((B.natDegree - 1 : ℕ) : K) + 1 = (B.natDegree : K) := by
          exact_mod_cast hBsub
        have hAd'_deg : (Polynomial.derivative A).natDegree = A.natDegree - 1 := by
          apply Nat.le_antisymm
          · exact Nat.le_pred_of_lt (Polynomial.natDegree_derivative_lt hAdeg_ne)
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, hAsub, hAcast]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (Nat.cast_ne_zero.mpr hAdeg_ne)
        have hBd'_deg : (Polynomial.derivative B).natDegree = B.natDegree - 1 := by
          apply Nat.le_antisymm
          · exact Nat.le_pred_of_lt (Polynomial.natDegree_derivative_lt hBdeg_ne)
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, hBsub, hBcast]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB) (Nat.cast_ne_zero.mpr hBdeg_ne)
        have hAd'_lc : (Polynomial.derivative A).leadingCoeff = A.leadingCoeff * (A.natDegree : K) := by
          rw [Polynomial.leadingCoeff, hAd'_deg, Polynomial.coeff_derivative, hAsub, hAcast]
          rfl
        have hBd'_lc : (Polynomial.derivative B).leadingCoeff = B.leadingCoeff * (B.natDegree : K) := by
          rw [Polynomial.leadingCoeff, hBd'_deg, Polynomial.coeff_derivative, hBsub, hBcast]
          rfl
        have hlc_eq := congrArg Polynomial.leadingCoeff hW
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hAd'_lc, hBd'_lc] at hlc_eq
        have hdeg_cast : (A.natDegree : K) = (B.natDegree : K) := by
          have h1 : A.leadingCoeff * B.leadingCoeff * (A.natDegree : K) =
              A.leadingCoeff * B.leadingCoeff * (B.natDegree : K) := by
            calc A.leadingCoeff * B.leadingCoeff * (A.natDegree : K)
                = A.leadingCoeff * (A.natDegree : K) * B.leadingCoeff := by ring
              _ = A.leadingCoeff * (B.leadingCoeff * (B.natDegree : K)) := hlc_eq
              _ = A.leadingCoeff * B.leadingCoeff * (B.natDegree : K) := by ring
          exact mul_left_cancel₀
            (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
              (Polynomial.leadingCoeff_ne_zero.mpr hB)) h1
        have hdeg_eq : A.natDegree = B.natDegree := Nat.cast_injective hdeg_cast
        let c : K := A.leadingCoeff / B.leadingCoeff
        let R : Polynomial K := A - Polynomial.C c * B
        have hR_deg : R.natDegree ≤ d := by
          by_cases hR0 : R = 0
          · simp [hR0]
          · have hR_lt : R.natDegree < d + 1 := by
              rw [← hAdeg]
              refine lt_of_le_of_ne ?_ ?_
              · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le c B) (le_of_eq hdeg_eq.symm)
              · intro heq
                have hcoeff : R.coeff A.natDegree = 0 := by
                  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                  rw [show A.coeff A.natDegree = A.leadingCoeff from rfl,
                    hdeg_eq, show B.coeff B.natDegree = B.leadingCoeff from rfl]
                  simp only [c, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hB), sub_self]
                rw [← heq] at hcoeff
                exact Polynomial.leadingCoeff_ne_zero.mpr hR0 hcoeff
            exact Nat.lt_succ_iff.mp hR_lt
        have hRW : Polynomial.derivative R * B = R * Polynomial.derivative B := by
          simp only [R, map_sub, Polynomial.derivative_C_mul, sub_mul, hW]
          ring
        obtain ⟨c', hc'⟩ := ih R hR_deg hRW
        refine ⟨c + c', ?_⟩
        have hA_eq : A = Polynomial.C c * B + R := (add_sub_cancel _ _).symm
        rw [hA_eq, hc', map_add, add_mul]
  exact hstrong A.natDegree A le_rfl hW

private lemma no_weighted_power_eq {K : Type 0} [Field K]
    {f₁ f₂ g₁ g₂ : Polynomial K} {c : K} {D m : ℕ}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hnc : ∀ k : K, f₁ ≠ Polynomial.C k * f₂)
    (hd₁ : g₁.natDegree ≤ D) (hd₂ : g₂.natDegree ≤ D) (hm : D + 1 ≤ m)
    (heq : g₁ * f₁ ^ m = Polynomial.C c * (g₂ * f₂ ^ m)) : False := by
  classical
  let d : Polynomial K := EuclideanDomain.gcd f₁ f₂
  have hd_ne : d ≠ 0 := fun h0 => hf₁ ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨u₁, hu₁⟩ := EuclideanDomain.gcd_dvd_left f₁ f₂
  obtain ⟨u₂, hu₂⟩ := EuclideanDomain.gcd_dvd_right f₁ f₂
  have hu₁_ne : u₁ ≠ 0 := fun h0 => hf₁ (by rw [hu₁, h0, mul_zero])
  have hu₂_ne : u₂ ≠ 0 := fun h0 => hf₂ (by rw [hu₂, h0, mul_zero])
  have hcop : IsCoprime u₁ u₂ := by
    refine ⟨EuclideanDomain.gcdA f₁ f₂, EuclideanDomain.gcdB f₁ f₂, ?_⟩
    have hbez : d = f₁ * EuclideanDomain.gcdA f₁ f₂ + f₂ * EuclideanDomain.gcdB f₁ f₂ :=
      EuclideanDomain.gcd_eq_gcd_ab f₁ f₂
    have hmul : d * (EuclideanDomain.gcdA f₁ f₂ * u₁ + EuclideanDomain.gcdB f₁ f₂ * u₂) = d * 1 := by
      calc d * (EuclideanDomain.gcdA f₁ f₂ * u₁ + EuclideanDomain.gcdB f₁ f₂ * u₂)
          = (d * u₁) * EuclideanDomain.gcdA f₁ f₂ + (d * u₂) * EuclideanDomain.gcdB f₁ f₂ := by ring
        _ = f₁ * EuclideanDomain.gcdA f₁ f₂ + f₂ * EuclideanDomain.gcdB f₁ f₂ := by rw [← hu₁, ← hu₂]
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne hmul
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul] at heq
    exact mul_ne_zero hg₁ (pow_ne_zero m hf₁) heq
  have hcancel : g₁ * u₁ ^ m = Polynomial.C c * g₂ * u₂ ^ m := by
    have h1 : d ^ m * (g₁ * u₁ ^ m) = d ^ m * (Polynomial.C c * g₂ * u₂ ^ m) := by
      calc d ^ m * (g₁ * u₁ ^ m)
          = g₁ * (d * u₁) ^ m := by rw [mul_pow]; ring
        _ = g₁ * f₁ ^ m := by rw [← hu₁]
        _ = Polynomial.C c * (g₂ * f₂ ^ m) := heq
        _ = Polynomial.C c * (g₂ * (d * u₂) ^ m) := by rw [hu₂]
        _ = d ^ m * (Polynomial.C c * g₂ * u₂ ^ m) := by rw [mul_pow]; ring
    exact mul_left_cancel₀ (pow_ne_zero m hd_ne) h1
  have hcop_pow : IsCoprime (u₁ ^ m) (u₂ ^ m) := (hcop.pow_left).pow_right
  have hdvd₂ : u₁ ^ m ∣ Polynomial.C c * g₂ := by
    refine hcop_pow.dvd_of_dvd_mul_right ?_
    exact ⟨g₁, by rw [mul_comm (u₁ ^ m), hcancel]⟩
  have hdvd₁ : u₂ ^ m ∣ g₁ := by
    refine hcop_pow.symm.dvd_of_dvd_mul_right ?_
    exact ⟨Polynomial.C c * g₂, by rw [mul_comm (u₂ ^ m), ← hcancel]⟩
  have hdeg₁ : (u₁ ^ m).natDegree ≤ D := by
    have hcg2_ne : Polynomial.C c * g₂ ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hg₂
    have hle := Polynomial.natDegree_le_of_dvd hdvd₂ hcg2_ne
    exact le_trans hle (le_trans (Polynomial.natDegree_C_mul_le c g₂) hd₂)
  have hdeg₂ : (u₂ ^ m).natDegree ≤ D :=
    le_trans (Polynomial.natDegree_le_of_dvd hdvd₁ hg₁) hd₁
  rw [Polynomial.natDegree_pow] at hdeg₁ hdeg₂
  have hu₁_deg : u₁.natDegree = 0 := by
    by_contra hpos
    have h1 : m ≤ m * u₁.natDegree := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hpos)
    omega
  have hu₂_deg : u₂.natDegree = 0 := by
    by_contra hpos
    have h1 : m ≤ m * u₂.natDegree := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hpos)
    omega
  have hu₁_eq : u₁ = Polynomial.C (u₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu₁_deg
  have hu₂_eq : u₂ = Polynomial.C (u₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu₂_deg
  have hu₂0_ne : u₂.coeff 0 ≠ 0 := fun h0 => hu₂_ne (by rw [hu₂_eq, h0, map_zero])
  apply hnc (u₁.coeff 0 / u₂.coeff 0)
  calc f₁ = d * Polynomial.C (u₁.coeff 0) := by rw [hu₁, ← hu₁_eq]
    _ = Polynomial.C (u₁.coeff 0 / u₂.coeff 0) * (d * Polynomial.C (u₂.coeff 0)) := by
        rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hu₂0_ne, mul_comm]
    _ = Polynomial.C (u₁.coeff 0 / u₂.coeff 0) * f₂ := by rw [← hu₂_eq, ← hu₂]

private def Mbound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | q + 1, p, D => max (D + 1) (1 + Mbound q p (2 * D + 2 * p))

private lemma poly_weighted_powers_indep {K : Type 0} [Field K] [CharZero K] :
    ∀ (q : ℕ) (p D m : ℕ) (f g : Fin q → Polynomial K),
      (∀ i, f i ≠ 0) →
      (∀ i, (f i).natDegree ≤ p) →
      (∀ i j, i ≠ j → ∀ c : K, f i ≠ Polynomial.C c * f j) →
      (∀ i, (g i).natDegree ≤ D) →
      Mbound q p D ≤ m →
      (∑ i : Fin q, g i * (f i) ^ m = 0) →
      ∀ i : Fin q, g i = 0 := by
  intro q
  induction q with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ i; exact i.elim0
  | succ q ih =>
    intro p D m f g hf_ne hf_deg hf_nc hg_deg hm hsum
    have hm1 : D + 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : Mbound q p (2 * D + 2 * p) ≤ m - 1 := by
      have hle : 1 + Mbound q p (2 * D + 2 * p) ≤ m := le_trans (le_max_right _ _) hm
      omega
    have hm_pos : 1 ≤ m := by omega
    let last : Fin (q + 1) := Fin.last q
    by_cases hglast : g last = 0
    · rw [Fin.sum_univ_castSucc, hglast, zero_mul, add_zero] at hsum
      have hcast := ih p D m (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => hf_ne i.castSucc)
        (fun i => hf_deg i.castSucc)
        (fun i j hij => hf_nc i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective q h)))
        (fun i => hg_deg i.castSucc)
        (by
          have hmono : ∀ (a D₁ D₂ : ℕ), D₁ ≤ D₂ → Mbound a p D₁ ≤ Mbound a p D₂ := by
            intro a
            induction a with
            | zero => intro _ _ _; exact le_rfl
            | succ a iha =>
              intro D₁ D₂ hD
              exact max_le_max (Nat.add_le_add_right hD 1)
                (Nat.add_le_add_left (iha _ _ (by omega)) 1)
          have hstep : Mbound q p D ≤ Mbound q p (2 * D + 2 * p) := hmono q D (2 * D + 2 * p) (by omega)
          omega)
        hsum
      intro i
      refine Fin.lastCases hglast (fun j => hcast j) i
    · have hderiv_sum : ∑ i : Fin (q + 1),
          (Polynomial.derivative (g i) * f i + Polynomial.C (m : K) * g i * Polynomial.derivative (f i)) *
            (f i) ^ (m - 1) = 0 := by
        have h0 := congrArg Polynomial.derivative hsum
        rw [map_zero, map_sum] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
        have hpow : (f i) ^ m = f i * (f i) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
        rw [hpow]
        ring
      let A : Fin (q + 1) → Polynomial K :=
        fun i => Polynomial.derivative (g i) * f i + Polynomial.C (m : K) * g i * Polynomial.derivative (f i)
      let h : Fin q → Polynomial K := fun i =>
        g i.castSucc * f i.castSucc * A last - g last * f last * A i.castSucc
      have hh_sum : ∑ i : Fin q, h i * (f i.castSucc) ^ (m - 1) = 0 := by
        have h1 : (∑ i : Fin (q + 1), g i * (f i) ^ m) * A last -
            g last * f last * (∑ i : Fin (q + 1), A i * (f i) ^ (m - 1)) = 0 := by
          rw [hsum, hderiv_sum, zero_mul, mul_zero, sub_self]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc] at h1
        have hlast_zero : g last * (f last) ^ m * A last -
            g last * f last * (A last * (f last) ^ (m - 1)) = 0 := by
          have hpow : (f last) ^ m = f last * (f last) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
          rw [hpow]; ring
        rw [hlast_zero, add_zero] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hpow : (f i.castSucc) ^ m = f i.castSucc * (f i.castSucc) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
        simp only [h]
        rw [hpow]
        ring
      have hh_deg : ∀ i : Fin q, (h i).natDegree ≤ 2 * D + 2 * p := by
        intro i
        have hA_deg : ∀ k : Fin (q + 1), (A k).natDegree ≤ D + p := by
          intro k
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            exact Nat.add_le_add
              (le_trans (le_trans (Polynomial.natDegree_derivative_le (g k)) (Nat.sub_le _ 1)) (hg_deg k))
              (hf_deg k)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            refine Nat.add_le_add ?_
              (le_trans (le_trans (Polynomial.natDegree_derivative_le (f k)) (Nat.sub_le _ 1)) (hf_deg k))
            exact le_trans (Polynomial.natDegree_C_mul_le (m : K) (g k)) (hg_deg k)
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have hgf : (g i.castSucc * f i.castSucc).natDegree ≤ D + p :=
            le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hg_deg i.castSucc) (hf_deg i.castSucc))
          have := Nat.add_le_add hgf (hA_deg last)
          omega
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have hgf : (g last * f last).natDegree ≤ D + p :=
            le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hg_deg last) (hf_deg last))
          have := Nat.add_le_add hgf (hA_deg i.castSucc)
          omega
      have hh_zero : ∀ i : Fin q, h i = 0 :=
        ih p (2 * D + 2 * p) (m - 1) (fun i => f i.castSucc) h
          (fun i => hf_ne i.castSucc)
          (fun i => hf_deg i.castSucc)
          (fun i j hij => hf_nc i.castSucc j.castSucc (fun heq => hij (Fin.castSucc_injective q heq)))
          hh_deg hm2 hh_sum
      have hcast_zero : ∀ i : Fin q, g i.castSucc = 0 := by
        intro i
        by_contra hgi_ne
        have hW : Polynomial.derivative (g i.castSucc * (f i.castSucc) ^ m) * (g last * (f last) ^ m) =
            (g i.castSucc * (f i.castSucc) ^ m) * Polynomial.derivative (g last * (f last) ^ m) := by
          have hpow1 : (f i.castSucc) ^ m = f i.castSucc * (f i.castSucc) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
          have hpow2 : (f last) ^ m = f last * (f last) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
          have hhi : g i.castSucc * f i.castSucc * A last = g last * f last * A i.castSucc :=
            sub_eq_zero.mp (hh_zero i)
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow,
            Polynomial.derivative_mul, Polynomial.derivative_pow, hpow1, hpow2]
          calc (Polynomial.derivative (g i.castSucc) * (f i.castSucc * (f i.castSucc) ^ (m - 1)) +
                g i.castSucc * (Polynomial.C (m : K) * (f i.castSucc) ^ (m - 1) *
                  Polynomial.derivative (f i.castSucc))) *
                (g last * (f last * (f last) ^ (m - 1)))
              = (g last * f last * A i.castSucc) * ((f i.castSucc) ^ (m - 1) * (f last) ^ (m - 1)) := by
                simp only [A]; ring
            _ = (g i.castSucc * f i.castSucc * A last) *
                  ((f i.castSucc) ^ (m - 1) * (f last) ^ (m - 1)) := by rw [← hhi]
            _ = g i.castSucc * (f i.castSucc * (f i.castSucc) ^ (m - 1)) *
                (Polynomial.derivative (g last) * (f last * (f last) ^ (m - 1)) +
                  g last * (Polynomial.C (m : K) * (f last) ^ (m - 1) *
                    Polynomial.derivative (f last))) := by
                simp only [A]; ring
        obtain ⟨c, hc⟩ := wronskian_zero_implies_collinear
          (g i.castSucc * (f i.castSucc) ^ m) (g last * (f last) ^ m)
          (mul_ne_zero hglast (pow_ne_zero m (hf_ne last))) hW
        exact no_weighted_power_eq
          (hf_ne i.castSucc) (hf_ne last) hgi_ne hglast
          (hf_nc i.castSucc last (Fin.castSucc_lt_last i).ne)
          (hg_deg i.castSucc) (hg_deg last) hm1 hc
      rw [Fin.sum_univ_castSucc] at hsum
      have hsum_cast : ∑ i : Fin q, g i.castSucc * (f i.castSucc) ^ m = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hcast_zero i, zero_mul])
      rw [hsum_cast, zero_add] at hsum
      exact (mul_ne_zero hglast (pow_ne_zero m (hf_ne last)) hsum).elim

private lemma powers_linearIndependent (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
    (P : Fin q → MvPolynomial (Fin n) K)
    (_hp : 1 ≤ p) (hP_hom : ∀ i, (P i).IsHomogeneous p) (hP_nc : PairwiseNonCollinear K P) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → LinearIndependent K (fun i : Fin q => (P i) ^ m) := by
  obtain ⟨a, b, ha_ne, hab_nc⟩ := exists_good_line P hP_nc
  let f : Fin q → Polynomial K := fun i => lineSpec a b (P i)
  have hf_deg : ∀ i, (f i).natDegree ≤ p := fun i =>
    lineSpec_homogeneous_natDegree_le a b (hP_hom i)
  have hf_ne : ∀ i, f i ≠ 0 := by
    intro i h0
    have hc : (f i).coeff p = 0 := by rw [h0]; rfl
    rw [lineSpec_homogeneous_coeff a b (hP_hom i)] at hc
    exact ha_ne i hc
  have hf_nc : ∀ i j, i ≠ j → ∀ c : K, f i ≠ Polynomial.C c * f j := by
    intro i j hij c heq
    have h1 := congrArg (fun r : Polynomial K => r.coeff p) heq
    have h2 := congrArg (fun r : Polynomial K => r.eval 0) heq
    simp only [Polynomial.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at h1 h2
    rw [lineSpec_homogeneous_coeff a b (hP_hom i), lineSpec_homogeneous_coeff a b (hP_hom j)] at h1
    rw [lineSpec_eval_zero a b (P i), lineSpec_eval_zero a b (P j)] at h2
    apply hab_nc i j hij
    rw [h1, h2]
    ring
  refine ⟨Mbound q p 0, fun m hm => ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hspec : ∑ i : Fin q, Polynomial.C (c i) * (f i) ^ m = 0 := by
    have h0 := congrArg (lineSpec a b) hsum
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    simp [lineSpec, f]
  have hzero := poly_weighted_powers_indep q p 0 m f (fun i => Polynomial.C (c i))
    hf_ne hf_deg hf_nc (fun i => by simp [Polynomial.natDegree_C]) hm hspec
  intro i
  exact Polynomial.C_eq_zero.mp (hzero i)

/-! ### Part 3: Surjectivity of `Φ_m : Sym^{pm}(V*) → K^q` -/

private lemma evalPowers_surjective (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
    (P : Fin q → MvPolynomial (Fin n) K) (hP : ∀ i, (P i).IsHomogeneous p)
    (hp : 1 ≤ p) (hP_nc : PairwiseNonCollinear K P) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Function.Surjective (evalPowers P hP m) := by
  obtain ⟨M, hM⟩ := powers_linearIndependent K n q p P hp hP hP_nc
  refine ⟨M, fun m hm => ?_⟩
  have hli := hM m hm
  let W := MvPolynomial.homogeneousSubmodule (Fin n) K (p * m)
  let Φ_dual : (Fin q → K) →ₗ[K] W := {
    toFun := fun c => ∑ i : Fin q, c i • (⟨(P i) ^ m, (hP i).pow m⟩ : W)
    map_add' := fun c₁ c₂ => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
  }
  have hker : LinearMap.ker Φ_dual = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hval : ∑ i : Fin q, c i • (P i) ^ m = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [Φ_dual] using h1
    funext i
    exact Fintype.linearIndependent_iff.mp hli c hval i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Φ_dual hker
  intro y
  let L : W →ₗ[K] K := {
    toFun := fun w => ∑ i : Fin q, y i * g w i
    map_add' := fun w₁ w₂ => by
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r w => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
  }
  refine ⟨L, funext fun j => ?_⟩
  classical
  let e_j : Fin q → K := fun i => if i = j then 1 else 0
  have hΦe : Φ_dual e_j = ⟨(P j) ^ m, (hP j).pow m⟩ := by
    change ∑ i : Fin q, e_j i • (⟨(P i) ^ m, (hP i).pow m⟩ : W) = ⟨(P j) ^ m, (hP j).pow m⟩
    rw [Finset.sum_eq_single j]
    · simp [e_j]
    · intro i _ hij; simp [e_j, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hge : g ⟨(P j) ^ m, (hP j).pow m⟩ = e_j := by
    rw [← hΦe]
    exact LinearMap.congr_fun hg e_j
  change ∑ i : Fin q, y i * g ⟨(P j) ^ m, (hP j).pow m⟩ i = y j
  rw [hge, Finset.sum_eq_single j]
  · simp [e_j]
  · intro i _ hij; simp [e_j, hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end OMA.P_mo_454332

theorem oma_root_main_mo_454332 : type_of% @OMA.S_mo_454332.main :=
  ⟨OMA.P_mo_454332.evalPoints_surjective,
   OMA.P_mo_454332.powers_linearIndependent,
   OMA.P_mo_454332.evalPowers_surjective⟩

theorem OMA.solution : OMA.R_mo_454332_R1.H3 := by
  intro K _ n q x hx i
  obtain ⟨f, hf⟩ := oma_root_main_mo_454332.1 K n q (q - 1) x hx le_rfl
    (fun j => if j = i then 1 else 0)
  refine ⟨f, fun j => ?_⟩
  have h := congrFun hf j
  first
  | exact h
  | simpa [OMA.S_mo_454332.evalPoints] using h

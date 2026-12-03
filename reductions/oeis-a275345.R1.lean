import OMAStatements.S_oeis_a275345
import Mathlib

/-!
Equal prime signatures give isomorphic divisor lattices. The corresponding
principal blocks are permutation-similar, and the complementary block only
adds eigenvalues equal to one. This proves the forward grouping by signature.
The converse is split by the total number of prime factors with multiplicity.
-/

namespace OMA.R_oeis_a275345_R1
open OMA.S_oeis_a275345 Matrix Polynomial
open scoped NNReal ENNReal


private theorem charpoly_split (n : ℕ) :
    (B n).charpoly = (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly *
      (X - C 1) ^ Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) := by
  classical
  let e : {i : Fin n // i.val + 1 ∣ n} ⊕ {i : Fin n // ¬ i.val + 1 ∣ n} ≃ Fin n := Equiv.sumCompl (fun i : Fin n => i.val + 1 ∣ n)
  let R : Matrix ({i : Fin n // ¬ i.val + 1 ∣ n}) ({i : Fin n // ¬ i.val + 1 ∣ n}) ℂ := (B n).submatrix Subtype.val Subtype.val
  have ndlast (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : i.val.val + 1 ≠ n := fun hi => i.property (by rw [hi])
  have zeros (i : {i : Fin n // i.val + 1 ∣ n}) (j : {i : Fin n // ¬ i.val + 1 ∣ n}) : B n i.val j.val = 0 := by
    simp only [B, ndlast j, ↓reduceIte]
    exact if_neg fun h => j.property (dvd_trans h i.property)
  have blocks : reindex e.symm e.symm (B n) =
      fromBlocks (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))) 0 ((B n).submatrix
        (fun i : {i : Fin n // ¬ i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val)) R := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact zeros _ _
    · rfl
    · rfl
  have upper : Rᵀ.IsUpperTriangular := by
    intro i j h
    change B n j.val i.val = 0
    have hij : j.val.val + 1 < i.val.val + 1 := Nat.succ_lt_succ h
    simp only [B, ndlast i, ↓reduceIte]
    exact if_neg fun hd => (not_le_of_gt hij) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have diag (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : R i i = 1 := by simp [R, B, ndlast]
  rw [← charpoly_reindex e.symm, blocks, charpoly_fromBlocks_zero₁₂, ← charpoly_transpose R,
    charpoly_of_isUpperTriangular _ upper]
  congr 1
  simpa only [Matrix.transpose_apply, diag, Finset.prod_const, Finset.card_univ]

private theorem root_mem_iff (n : ℕ) (z : ℂ) :
    z ∈ (B n).charpoly.roots ↔
      z ∈ (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots ∨ (Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 ∧ z = 1) := by
  rw [charpoly_split, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _))), Multiset.mem_add, Polynomial.roots_pow, roots_X_sub_C]
  simp [Multiset.mem_nsmul]



private theorem boxEquiv (n : ℕ) (hn : 0 < n) :
    ∃ e : {i : Fin n // i.val + 1 ∣ n} ≃ {f : ℕ →₀ ℕ // f ≤ Nat.factorization n}, ∀ i, (e i).val = (i.val.val + 1).factorization := by
  let e : {i : Fin n // i.val + 1 ∣ n} ≃ {f : ℕ →₀ ℕ // f ≤ Nat.factorization n} := {
    toFun i := ⟨(i.val.val + 1).factorization,
      (Nat.factorization_le_iff_dvd (by omega) hn.ne').2 i.property⟩
    invFun f := by
      let a := f.val.prod (· ^ ·)
      have ha : a ∣ n := Nat.prod_pow_dvd_of_le_factorization f.property
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hn
      refine ⟨⟨a - 1, by have := Nat.le_of_dvd hn ha; omega⟩, ?_⟩
      have heq : a - 1 + 1 = a := by omega
      exact heq.symm ▸ ha
    left_inv i := by
      apply Subtype.ext
      apply Fin.ext
      change ((i.val.val + 1).factorization.prod (· ^ ·)) - 1 = i.val.val
      rw [Nat.prod_factorization_pow_eq_self (by omega)]
      omega
    right_inv f := by
      apply Subtype.ext
      let a := f.val.prod (· ^ ·)
      have ha : a ∣ n := Nat.prod_pow_dvd_of_le_factorization f.property
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hn
      change (a - 1 + 1).factorization = f.val
      rw [show a - 1 + 1 = a by omega]
      exact Nat.factorization_prod_pow_eq_self_of_le_factorization f.property }
  exact ⟨e, fun _ => rfl⟩

private theorem signature_relabel {m n : ℕ} (h : signature m = signature n) :
    ∃ e : Equiv.Perm ℕ, Finsupp.equivMapDomain e m.factorization = n.factorization := by
  classical
  let enum (s : Finset ℕ) : s ≃ s.val := by
    have hcount (a : ℕ) : s.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.mp s.nodup a
    refine
      { toFun := fun a => ⟨a.val, ⟨0, Multiset.count_pos.mpr a.property⟩⟩
        invFun := fun a => ⟨a.fst, Multiset.count_pos.mp (Nat.zero_lt_of_lt a.snd.isLt)⟩
        left_inv := fun a => by ext; rfl
        right_inv := fun a => ?_ }
    obtain ⟨x, i⟩ := a
    have hi := i.isLt
    have hi0 : i.val = 0 := by have := hcount x; omega
    have hfin : (⟨0, Multiset.count_pos.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt))⟩ : Fin (s.val.count x)) = i :=
      Fin.ext hi0.symm
    exact Sigma.ext rfl (heq_of_eq hfin)
  let index (k : ℕ) : k.primeFactors ≃ signature k :=
    (enum k.primeFactors).trans (k.primeFactors.val.mapEquiv (k.factorization ·))
  have hindex (k : ℕ) (p : k.primeFactors) :
      ((index k p : signature k) : ℕ) = k.factorization p.val := by
    change ((k.primeFactors.val.mapEquiv (k.factorization ·) (enum k.primeFactors p)) : ℕ) = _
    rw [Multiset.mapEquiv_apply]
    rfl
  let e : m.primeFactors ≃ n.primeFactors :=
    (index m).trans ((Multiset.cast h).trans (index n).symm)
  have eVal (p : m.primeFactors) : n.factorization (e p).val = m.factorization p.val := by
    rw [← hindex n, ← hindex m]
    have hv : index n (e p) = Multiset.cast h (index m p) := by simp [e]
    rw [hv]
    rfl
  refine ⟨e.extendSubtype, ?_⟩
  ext q
  obtain ⟨p, rfl⟩ := e.extendSubtype.surjective q
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  by_cases hp : p ∈ m.primeFactors
  · rw [e.extendSubtype_apply_of_mem _ hp]
    exact (eVal ⟨p,hp⟩).symm
  · have hq := e.extendSubtype_not_mem p hp
    have hz1 : m.factorization p = 0 := by simpa only [← Nat.support_factorization,
      Finsupp.mem_support_iff, not_not] using hp
    have hz2 : n.factorization (e.extendSubtype p) = 0 := by simpa only [← Nat.support_factorization,
      Finsupp.mem_support_iff, not_not] using hq
    rw [hz1,hz2]

private theorem divisorBlock_charpoly_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : signature m = signature n) :
    (((B m).submatrix (fun i : {i : Fin m // i.val + 1 ∣ m} => i.val) (fun i : {i : Fin m // i.val + 1 ∣ m} => i.val))).charpoly = (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly := by
  classical
  obtain ⟨p, hp⟩ := signature_relabel h
  let r := Finsupp.equivCongrLeft (M := ℕ) p
  have ord (f g : ℕ →₀ ℕ) : r f ≤ r g ↔ f ≤ g := by
    change (∀ i, f (p.symm i) ≤ g (p.symm i)) ↔ ∀ i, f i ≤ g i
    constructor
    · intro h i
      simpa using h (p i)
    · intro h i
      exact h (p.symm i)
  have hr : r m.factorization = n.factorization := hp
  let c : {f : ℕ →₀ ℕ // f ≤ Nat.factorization m} ≃ {f : ℕ →₀ ℕ // f ≤ Nat.factorization n} := r.subtypeEquiv (fun f => by
    change f ≤ m.factorization ↔ r f ≤ n.factorization
    rw [← hr, ord])
  obtain ⟨eM, hM⟩ := boxEquiv m hm
  obtain ⟨eN, hN⟩ := boxEquiv n hn
  let e := eM.trans (c.trans eN.symm)
  have he (i : {i : Fin m // i.val + 1 ∣ m}) : (e i).val.val.succ.factorization =
      r (i.val.val.succ.factorization) := by
    have heq : eN (e i) = c (eM i) := by
      change eN (eN.symm (c (eM i))) = c (eM i)
      exact eN.apply_symm_apply _
    change ((e i).val.val + 1).factorization = r ((i.val.val + 1).factorization)
    rw [← hN, ← hM, heq]
    rfl
  have hdvd (i j : {i : Fin m // i.val + 1 ∣ m}) : (e j).val.val + 1 ∣ (e i).val.val + 1 ↔
      j.val.val + 1 ∣ i.val.val + 1 := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega),
      ← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    change (e j).val.val.succ.factorization ≤ (e i).val.val.succ.factorization ↔
      j.val.val.succ.factorization ≤ i.val.val.succ.factorization
    rw [he, he, ord]
  have htop (i : {i : Fin m // i.val + 1 ∣ m}) : (e i).val.val + 1 = n ↔ i.val.val + 1 = m := by
    constructor
    · intro hi
      apply Nat.eq_of_factorization_eq' (by omega) hm.ne'
      apply r.injective
      change (e i).val.val.succ = n at hi
      rw [hr, ← he, hi]
    · intro hi
      apply Nat.eq_of_factorization_eq' (by omega) hn.ne'
      change i.val.val.succ = m at hi
      rw [he, hi, hr]
  have hbot (i : {i : Fin m // i.val + 1 ∣ m}) : (e i).val.val = 0 ↔ i.val.val = 0 := by
    have hz : r 0 = 0 := by simp [r]
    constructor
    · intro hi
      have hf : r (i.val.val.succ.factorization) = 0 := by rw [← he, hi]; simp
      have hf' : i.val.val.succ.factorization = 0 := r.injective (hf.trans hz.symm)
      have := (Nat.factorization_eq_zero_iff' _).1 hf'
      omega
    · intro hi
      have hf : (e i).val.val.succ.factorization = 0 := by rw [he, hi]; simpa using hz
      have := (Nat.factorization_eq_zero_iff' _).1 hf
      omega
  have E : reindex e.symm e.symm (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))) = ((B m).submatrix (fun i : {i : Fin m // i.val + 1 ∣ m} => i.val) (fun i : {i : Fin m // i.val + 1 ∣ m} => i.val)) := by
    ext i j
    change B n (e i).val (e j).val = B m i.val j.val
    simp only [B, htop, hbot, hdvd]
  rw [← E, charpoly_reindex]



private theorem dr_ge_one_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 2) : 1 ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := by
  have hx : n = 1 ∨ n = 2 := by omega
  rcases hx with rfl | rfl
  · let e : Fin 1 ≃ {i : Fin 1 // i.val + 1 ∣ 1} :=
      { toFun := fun i => ⟨i, by fin_cases i; decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [e, B]
    have hz : (1 : ℂ) ∈ (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Matrix.charpoly_one]
      rw [Fintype.card_fin, pow_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C]
      exact Multiset.mem_singleton_self _
    have hsup : ‖(1 : ℂ)‖₊ ≤ ((((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    simpa only [nnnorm_one] using hsup
  · let e : Fin 2 ≃ {i : Fin 2 // i.val + 1 ∣ 2} :=
      { toFun := fun i => ⟨i, by fin_cases i <;> decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))) = !![1, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [e, B]
    let z : ℝ := (1 + Real.sqrt 5) / 2
    have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 1 ≤ z := by
      have := Real.sqrt_nonneg 5
      nlinarith only [hsqrt, this, show z = (1 + Real.sqrt 5) / 2 by rfl]
    have heq : (z - 1) * z - 1 = 0 := by dsimp [z]; nlinarith only [hsqrt]
    have hz : (z : ℂ) ∈ (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Polynomial.mem_roots (charpoly_monic _).ne_zero,
        Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
      change (((z : ℂ) - 1) * ((z : ℂ) - 0) - (0 - 1) * (0 - 1)) = 0
      norm_num
      exact_mod_cast heq
    have hsup : ‖(z : ℂ)‖₊ ≤ ((((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    exact le_trans (by
      change (1 : ℝ) ≤ ‖(z : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact hpos) hsup

/-- On the finite divisor matrix the spectral supremum agrees with the
largest norm among the complex roots of the characteristic polynomial. -/
private theorem radius_eq_sup (n : ℕ) :
    b n = (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ) := by
  have hs : spectralRadius ℂ (B n) =
      (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius, ENNReal.coe_finset_sup]
    apply le_antisymm
    · refine iSup_le fun z => iSup_le fun hz => Finset.le_sup (f := fun x : ℂ => (‖x‖₊ : ℝ≥0∞)) ?_
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots (B n).charpoly_monic.ne_zero |>.mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
    · refine Finset.sup_le fun z hz => ?_
      refine le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (B n).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  rw [b, hs]
  rfl

private theorem radius_normalized {n : ℕ} (hn : 0 < n) :
    b n = ((max (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) 1 : ℝ≥0) : ℝ) := by
  rw [radius_eq_sup]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun z hz => ?_
    rcases (root_mem_iff n z).1 (Multiset.mem_toFinset.mp hz) with h | ⟨_, rfl⟩
    · exact (Finset.le_sup (Multiset.mem_toFinset.mpr h) : ‖z‖₊ ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))).trans (le_max_left ..)
    · simpa using (le_max_right (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) (1 : ℝ≥0))
  · apply max_le
    · refine Finset.sup_le fun z hz => ?_
      exact Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
        (Or.inl (Multiset.mem_toFinset.mp hz))))
    · by_cases hsmall : n ≤ 2
      · exact (dr_ge_one_small hn hsmall).trans (Finset.sup_le fun z hz =>
          Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
            (Or.inl (Multiset.mem_toFinset.mp hz)))))
      · have hnd : Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 := by
          let t : {i : Fin n // ¬ i.val + 1 ∣ n} := ⟨⟨n - 2, by omega⟩, by
            change ¬ (n - 2 + 1) ∣ n
            intro h
            have heq : n - (n - 2 + 1) = 1 := by omega
            have h1 := Nat.dvd_sub h (dvd_refl (n - 2 + 1))
            rw [heq, Nat.dvd_one] at h1
            omega⟩
          exact (Fintype.card_pos_iff.mpr ⟨t⟩).ne'
        have hz := (root_mem_iff n 1).2 (Or.inr ⟨hnd, rfl⟩)
        simpa using (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
          (Multiset.mem_toFinset.mpr hz))

theorem same_signature_same_radius {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : signature m = signature n) : b m = b n := by
  rw [radius_normalized hm, radius_normalized hn, divisorBlock_charpoly_eq hm hn h]

/-- The extremal root norm of the divisor block specifies the total
number of prime factors, counted with multiplicity. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    let B := fun k => (B k).submatrix
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
    let r := fun k => max ((B k).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) 1
    r m = r n → (signature m).sum = (signature n).sum

/-- On each fixed total number of prime factors, the extremal root norm
of the divisor block specifies the full multiset of exponents. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (signature m).sum = (signature n).sum →
    let B := fun k => (B k).submatrix
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
    let r := fun k => max ((B k).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) 1
    r m = r n → signature m = signature n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275345.main := by
  intro h1 h2 m n hm hn
  refine ⟨fun hr => ?_, same_signature_same_radius hm hn⟩
  rw [radius_normalized hm, radius_normalized hn] at hr
  apply h2 m n hm hn (h1 m n hm hn (NNReal.eq hr)) (NNReal.eq hr)

end OMA.R_oeis_a275345_R1

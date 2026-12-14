import FormalConjectures.OEIS.«228624»

-- Credit: @LudovicTuncay
/-! Quantitative recurrence of nonsingular leading sections of the square-indicator Hankel matrix. -/



namespace OMA.SquareHankel

/-- In a band of width m around (m+2)², the center is the only square. -/
theorem isolated_square_iff (m : ℕ) (i j : Fin (m+1)) :
    (∃ t : ℕ, t^2 = (m+2)^2 - j.val + i.val) ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hjs : j.val ≤ (m+2)^2 := by nlinarith [Nat.zero_le (m^2)]
  have he : (m+2)^2 - j.val + j.val = (m+2)^2 := Nat.sub_add_cancel hjs
  constructor
  · rintro ⟨t, ht⟩
    have hlo : (m+1)^2 < t^2 := by nlinarith
    have hhi : t^2 < (m+3)^2 := by nlinarith
    have ht' : t = m+2 := by
      rcases lt_trichotomy t (m+2) with h | h | h
      · have hb := Nat.pow_le_pow_left (by omega : t ≤ m+1) 2
        omega
      · exact h
      · have hb := Nat.pow_le_pow_left (by omega : m+3 ≤ t) 2
        omega
    rw [ht'] at ht
    apply Fin.ext
    omega
  · rintro rfl
    exact ⟨m+2, he.symm⟩

theorem isolated_sqrt_iff (m : ℕ) (i j : Fin (m+1)) :
    let a := (m+2)^2 - j.val + i.val
    a.sqrt^2 = a ↔ i = j := by
  dsimp only
  constructor
  · intro h
    exact (isolated_square_iff m i j).mp ⟨_, h⟩
  · intro h
    obtain ⟨t, ht⟩ := (isolated_square_iff m i j).mpr h
    rw [← ht, Nat.sqrt_eq']

open Polynomial

/-- A shift places the top coefficient on a square and every other coefficient in the gap
between this square and the preceding square. -/
theorem squareMoment_shift_eq_leadingCoeff {R : Type*} [Semiring R] [Nontrivial R] {P : R[X]}
    (hP : P ≠ 0) {m : ℕ} (hm : P.natDegree = m) :
    (∑ k ∈ Finset.range ((X^((m+2)^2-(m+2)) * P).natDegree+1), if (k+2).sqrt^2 = k+2 then (X^((m+2)^2-(m+2)) * P).coeff k else 0) = P.leadingCoeff := by
  let e := (m+2)^2-(m+2)
  have he : e + (m+2) = (m+2)^2 := Nat.sub_add_cancel (by nlinarith [Nat.zero_le (m^2)])
  change (∑ k ∈ Finset.range ((X^e * P).natDegree+1), if (k+2).sqrt^2 = k+2 then (X^e * P).coeff k else 0) = P.leadingCoeff
  rw [natDegree_X_pow_mul e hP, hm, Finset.sum_eq_single (m+e)]
  · have hs : m+e+2 = (m+2)^2 := by omega
    rw [hs, Nat.sqrt_eq', if_pos rfl, coeff_X_pow_mul, ← hm, coeff_natDegree]
  · intro k hk hne
    have hk' := Finset.mem_range.mp hk
    by_cases hke : k < e
    · simp [coeff_X_pow_mul', Nat.not_le.mpr hke]
    · apply if_neg
      intro hsq
      let i : Fin (m+1) := ⟨k-e, by omega⟩
      let j : Fin (m+1) := ⟨m, by omega⟩
      have hindex : (m+2)^2-j.val+i.val = k+2 := by dsimp [i,j]; omega
      have hij := (isolated_sqrt_iff m i j).mp (by simpa only [hindex] using hsq)
      have := congrArg Fin.val hij
      dsimp [i,j] at this
      omega
  · simp

theorem exists_squareMoment_shift_of_monic {R : Type*} [Semiring R] [Nontrivial R]
    (P : R[X]) (hP : P.Monic) {m : ℕ} (hm : P.natDegree = m) :
    ∃ i ≤ (m+2)^2, (∑ k ∈ Finset.range ((X^i * P).natDegree+1), if (k+2).sqrt^2 = k+2 then (X^i * P).coeff k else 0) ≠ 0 := by
  refine ⟨(m+2)^2-(m+2), Nat.sub_le .., ?_⟩
  rw [squareMoment_shift_eq_leadingCoeff hP.ne_zero hm, hP.leadingCoeff]
  exact one_ne_zero

theorem L_apply (P : ℚ[X]) :
    (Polynomial.lsum (fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id) : ℚ[X] →ₗ[ℚ] ℚ) P =
    (∑ k ∈ Finset.range ((P).natDegree+1), if (k+2).sqrt^2 = k+2 then (P).coeff k else 0) := by
  rw [Polynomial.lsum_apply, P.sum_over_range (by simp)]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem L_X_pow (k : ℕ) :
    (Polynomial.lsum (fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id) : ℚ[X] →ₗ[ℚ] ℚ) (X^k) = if (k+2).sqrt^2 = k+2 then 1 else 0 := by
  rw [Polynomial.lsum_apply, Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index]
  · split_ifs <;> simp
  · simp

end OMA.SquareHankel


namespace OMA.HankelExtension

open Polynomial Finset Matrix
open scoped Matrix

/-- Multiplication by the moment matrix computes the moments of a polynomial
    presented by its coefficient vector. -/
theorem hankel_mulVec_apply (L : ℚ[X] →ₗ[ℚ] ℚ) (n : ℕ) (v : Fin n → ℚ) (i : Fin n) :
    ((Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))) *ᵥ v) i = L (X^i.val * ofFn n v) := by
  rw [ofFn_eq_sum_monomial, Finset.mul_sum, map_sum]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  change L (X^(i.val+j.val)) * v j = L (X^i.val * monomial j.val (v j))
  rw [← C_mul_X_pow_eq_monomial]
  have h : X^i.val * (C (v j) * X^j.val) = v j • (X^(i.val+j.val) : ℚ[X]) := by
    rw [← C_mul', pow_add]
    ring
  rw [h, map_smul]
  exact mul_comm _ _

theorem det_ne_zero_iff_pairingND (L : ℚ[X] →ₗ[ℚ] ℚ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))).det ≠ 0 ↔ 
      ∀ f : ℚ[X], (f = 0 ∨ f.natDegree < n) →
        (∀ i < n, L (X^i * f) = 0) → f = 0 := by
  constructor
  · intro hd f hf moments
    rcases hf with rfl | hf
    · rfl
    have of_to := ofFn_comp_toFn_eq_id_of_natDegree_lt hf
    have hz : ((Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))) *ᵥ toFn n f) = 0 := by
      funext i
      rw [hankel_mulVec_apply, of_to]
      exact moments i i.isLt
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hd hz
    rw [← of_to, hv, map_zero]
  · intro hnd hd
    obtain ⟨v, hv, hvzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hf : ofFn n v = 0 ∨ (ofFn n v).natDegree < n := by
      cases n with
      | zero => simp
      | succ k => exact Or.inr (ofFn_natDegree_lt (by omega) v)
    have hpoly := hnd (ofFn n v) hf (fun i hi => by
      rw [← hankel_mulVec_apply L n v ⟨i,hi⟩]
      exact congrFun hvzero ⟨i,hi⟩)
    exact hv ((injective_ofFn n) (hpoly.trans (map_zero _).symm))


private lemma expansion (L : ℚ[X] →ₗ[ℚ] ℚ) (P Q : ℚ[X]) (i : ℕ) :
    L (X^i * (P*Q)) = ∑ j ∈ range (Q.natDegree+1), Q.coeff j * L (X^(i+j)*P) := by
  have hterm (j : ℕ) : X^i * (P * (C (Q.coeff j) * X^j)) =
      Q.coeff j • (X^(i+j) * P) := by rw [smul_eq_C_mul, pow_add]; ring
  calc
    _ = L (X^i * (P * ∑ j ∈ range (Q.natDegree+1), C (Q.coeff j) * X^j)) :=
      congrArg (fun q => L (X^i*(P*q))) Q.as_sum_range_C_mul_X_pow
    _ = _ := by simp only [Finset.mul_sum, map_sum, hterm, map_smul, smul_eq_mul]

/-- The first nonzero moment of a monic orthogonal polynomial extends the range of nondegeneracy. -/
theorem extend (L : ℚ[X] →ₗ[ℚ] ℚ) {m r : ℕ} (hmr : m ≤ r) (P : ℚ[X])
    (hP : P.Monic) (hdP : P.natDegree = m) 
    (hsmall : ∀ f : ℚ[X], (f = 0 ∨ f.natDegree < m) →
      (∀ i < m, L (X^i * f) = 0) → f = 0)
    (hvan : ∀ i < r, L (X^i * P) = 0) (hend : L (X^r * P) ≠ 0) :
    ∀ f : ℚ[X], (f = 0 ∨ f.natDegree < r+1) →
      (∀ i < r+1, L (X^i * f) = 0) → f = 0 := by
  intro f hf hforth
  rcases hf with rfl | hf
  · rfl
  let Q := f /ₘ P
  let R := f %ₘ P
  have hdiv : R + P*Q = f := modByMonic_add_div f P
  have hQdeg : Q.natDegree ≤ r-m := by
    change (f /ₘ P).natDegree ≤ r-m
    rw [natDegree_divByMonic f hP, hdP]
    omega
  have hRdeg : R = 0 ∨ R.natDegree < m := by
    by_cases hR : R = 0
    · exact Or.inl hR
    · right
      have hd : R.degree < P.degree := degree_modByMonic_lt f hP
      rw [degree_eq_natDegree hR, degree_eq_natDegree hP.ne_zero, hdP] at hd
      exact_mod_cast hd
  have hR : R = 0 := by
    apply hsmall R hRdeg
    intro i hi
    have hq : L (X^i * (P*Q)) = 0 := by
      rw [expansion]
      apply sum_eq_zero
      intro j hj
      have hj' := mem_range.mp hj
      rw [hvan (i+j) (by omega), mul_zero]
    have h := hforth i (by omega)
    rw [← hdiv, mul_add, map_add, hq, add_zero] at h
    exact h
  have hPQ : P*Q = f := by simpa [hR] using hdiv
  by_cases hz : Q = 0
  · simpa [hz] using hPQ.symm
  · let i := r - Q.natDegree
    have hi : i + Q.natDegree = r := by dsimp [i]; omega
    have hzero : (∑ j ∈ range Q.natDegree, Q.coeff j * L (X^(i+j)*P)) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [hvan (i+j) (by have := mem_range.mp hj; omega), mul_zero]
    have h := hforth i (by omega)
    rw [← hPQ, expansion, sum_range_succ, hzero, zero_add, hi, coeff_natDegree] at h
    exact ((mul_ne_zero (leadingCoeff_ne_zero.mpr hz) hend) h).elim


theorem monic_orthogonal (L : ℚ[X] →ₗ[ℚ] ℚ) (m : ℕ) (h : (Matrix.of fun i j : Fin m => L (X ^ (i.val + j.val))).det ≠ 0) :
    ∃ P : ℚ[X], P.Monic ∧ P.natDegree = m ∧ ∀ i < m, L (X^i * P) = 0 := by
  classical
  let M : Matrix (Fin m) (Fin m) ℚ := fun i j => L (X ^ (i.val + j.val))
  let b : Fin m → ℚ := fun i => L (X^(i.val+m))
  let v := M⁻¹ *ᵥ b
  have he : M *ᵥ v = b := by
    rw [show v = M⁻¹ *ᵥ b from rfl, mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), one_mulVec]
  let Q : ℚ[X] := ∑ j : Fin m, v j • X^j.val
  have hQ : Q.degree < m := by
    simpa only [Q, C_mul'] using (degree_sum_fin_lt v)
  refine ⟨X^m-Q, monic_X_pow_sub hQ, ?_, ?_⟩
  · have hd : (X^m-Q).degree = (m : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (show Q.degree < (X^m : ℚ[X]).degree by simpa using hQ), degree_X_pow]
    exact natDegree_eq_of_degree_eq_some hd
  · intro i hi
    have hc := congrFun he (⟨i,hi⟩ : Fin m)
    change (∑ j : Fin m, L (X^(i+j.val)) * v j) = L (X^(i+m)) at hc
    rw [mul_sub, map_sub, ← pow_add, sub_eq_zero]
    rw [← hc]
    simp [Q, Finset.mul_sum, ← pow_add, mul_comm]
end OMA.HankelExtension


namespace OMA.SquareHankel
open Polynomial Matrix OMA.HankelExtension

theorem cast_a (n : ℕ) : ((OeisA228624.a n : ℤ) : ℚ) =
    let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id
    (Matrix.of fun i j : Fin n => L (X^(i.val+j.val))).det := by
  let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id
  change _ = (Matrix.of fun i j : Fin n => L (X^(i.val+j.val))).det
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if (i.val+j.val+2).sqrt^2=i.val+j.val+2 then 1 else 0
  change (Int.castRingHom ℚ) M.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((M i j : ℤ) : ℚ) = L (X^(i.val+j.val))
  rw [L_X_pow]
  dsimp only [M]
  split <;> simp

theorem advance {m : ℕ} (hm : OeisA228624.a m ≠ 0) :
    ∃ k, m < k ∧ k ≤ (m+2)^2-(m+2)+1 ∧ OeisA228624.a k ≠ 0 := by
  classical
  let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id
  have hd : (Matrix.of fun i j : Fin m => L (X^(i.val+j.val))).det ≠ 0 := by rw [← cast_a]; exact_mod_cast hm
  obtain ⟨P,hP,hdeg,horth⟩ := monic_orthogonal L m hd
  let e := (m+2)^2-(m+2)
  have he : L (X^e*P) ≠ 0 := by
    rw [L_apply, squareMoment_shift_eq_leadingCoeff hP.ne_zero hdeg, hP.leadingCoeff]
    exact one_ne_zero
  have hex : ∃ i : ℕ, L (X^i*P) ≠ 0 := ⟨e,he⟩
  let r := Nat.find hex
  have hr : L (X^r*P) ≠ 0 := Nat.find_spec hex
  have hmr : m ≤ r := by by_contra! h; exact hr (horth r h)
  have hre : r ≤ e := Nat.find_min' hex he
  refine ⟨r+1, by omega, Nat.succ_le_succ hre, ?_⟩
  have hp := extend L hmr P hP hdeg ((det_ne_zero_iff_pairingND L m).mp hd)
    (fun i hi => not_not.mp (Nat.find_min hex hi)) hr
  have hk := (det_ne_zero_iff_pairingND L (r+1)).mpr hp
  rw [← cast_a] at hk
  exact fun H => hk (by rw [H]; simp)

theorem nonzero_in_interval (N : ℕ) :
    ∃ k, N ≤ k ∧ k ≤ N*(N+1)+1 ∧ OeisA228624.a k ≠ 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by decide, by decide +kernel⟩
  | succ N ih =>
    obtain ⟨k,hk,hb,ha⟩ := ih
    rcases hk.eq_or_lt with rfl | h
    · obtain ⟨j,hj,hbound,hn⟩ := advance ha
      exact ⟨j,hj,le_trans hbound (by have := Nat.sub_add_cancel (by nlinarith : N+2 ≤ (N+2)^2); nlinarith),hn⟩
    · exact ⟨k,h,le_trans hb (by nlinarith),ha⟩
end OMA.SquareHankel

namespace OMA.R_OeisA228624_conjecture_1_R2
open Polynomial OMA.HankelExtension OMA.SquareHankel OeisA228624

/-- At a regular section, the monic orthogonal polynomial cannot have a first missing moment
immediately followed by a nonzero one. -/
def H1 : Prop :=
  let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id
  ∀ m : ℕ, 21 ≤ m → a m ≠ 0 → ∀ P : ℚ[X], P.Monic → P.natDegree = m →
  (∀ i ≤ m, L (X^i * P) = 0) → L (X^(m+1) * P) = 0

/-- Two consecutive singular sections cannot be followed by a nonsingular one. -/
def H2 : Prop := ∀ m : ℕ, 21 ≤ m → a m = 0 → a (m+1) = 0 → a (m+2) = 0

theorem main : H1 → H2 → type_of% @OeisA228624.conjecture_1 := by
  intro single double n hn hnz
  let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (if (k+2).sqrt^2 = k+2 then (1:ℚ) else 0) • LinearMap.id

  have prop (m : ℕ) (hm : 21 ≤ m) (h₁ : a (m+1) = 0) : a (m+2) = 0 := by
    by_cases h₀ : a m = 0
    · exact double m hm h₀ h₁
    have hd : (Matrix.of fun i j : Fin m => L (X^(i.val+j.val))).det ≠ 0 := by rw [← cast_a]; exact_mod_cast h₀
    obtain ⟨P,hP,hdeg,horth⟩ := monic_orthogonal L m hd
    have hh : L (X^m*P) = 0 := by
      by_contra h
      have hx := extend L (le_refl m) P hP hdeg ((det_ne_zero_iff_pairingND L m).mp hd) horth h
      have := (det_ne_zero_iff_pairingND L (m+1)).mpr hx
      apply this
      exact (cast_a (m+1)).symm.trans (by rw [h₁]; simp)
    have hlast := single m hm h₀ P hP hdeg (fun i hi =>
      hi.eq_or_lt.elim (fun e => e ▸ hh) (horth i))
    by_contra h
    have hbig : (Matrix.of fun i j : Fin (m+2) => L (X^(i.val+j.val))).det ≠ 0 := by rw [← cast_a]; exact_mod_cast h
    apply hP.ne_zero
    apply (det_ne_zero_iff_pairingND L (m+2)).mp hbig P (Or.inr (by omega))
    intro i hi
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · exact horth _ hlt
    · exact hh
    · exact (show i = m+1 by omega) ▸ hlast
  have tail (j : ℕ) (hj : n ≤ j) : a j = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact hnz
    | succ k hk ih =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact prop m (by omega) ih
  obtain ⟨j,hj,_,hne⟩ := nonzero_in_interval n
  exact hne (tail j hj)

end OMA.R_OeisA228624_conjecture_1_R2

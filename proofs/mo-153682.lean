import OMAStatements.S_mo_153682
import Mathlib

-- Problem: mo-153682
-- Upstream: https://mathoverflow.net/questions/153682
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_153682

open OMA.S_mo_153682 Polynomial

private theorem coordinate_le {n : ℕ} {K : Type*} [Field K]
    (γ : Fin n → Polynomial K) (i : Fin n) : (γ i).natDegree ≤ curveDeg γ :=
  Finset.le_sup (f := fun j => (γ j).natDegree) (Finset.mem_univ i)

private theorem divided_max (m n g : ℕ) :
    max m n / g = max (m / g) (n / g) :=
  Monotone.map_max (fun _ _ h => Nat.div_le_div_right h)

private theorem reduced_divisibility {m n x y : ℕ} (hm : 0 < m)
    (h : m * x = n * y) : (n / Nat.gcd m n) ∣ x ∧ (m / Nat.gcd m n) ∣ y := by
  let g := Nat.gcd m n
  let u := m / g
  let v := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hu : u * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hv : v * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have huv : u * x = v * y := Nat.mul_right_cancel hg (calc
    (u * x) * g = (u * g) * x := by ac_rfl
    _ = (v * g) * y := by rw [hu, hv, h]
    _ = (v * y) * g := by ac_rfl)
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  exact ⟨hc.symm.dvd_of_dvd_mul_left ⟨y, huv⟩,
    hc.dvd_of_dvd_mul_left ⟨x, huv.symm⟩⟩

private theorem lower_bound {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (d : Fin n → ℕ) (γ : Fin n → Polynomial K)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (hγ : OnDiagHypersurface a d γ) (hn : IsNonConstCurve γ) :
    (∃ i j : Fin n, i ≠ j ∧
      1 ≤ (γ i).natDegree ∧ 1 ≤ (γ j).natDegree ∧
      d i * (γ i).natDegree = d j * (γ j).natDegree ∧
      (d j / Nat.gcd (d i) (d j)) ∣ (γ i).natDegree ∧
      (d i / Nat.gcd (d i) (d j)) ∣ (γ j).natDegree ∧
      pairMinDeg (d i) (d j) ≤ curveDeg γ) ∧
    (Function.Injective d → 2 ≤ curveDeg γ) := by
  classical
  let f : Fin n → Polynomial K := fun k => C (a k) * (γ k) ^ d k
  let D := Finset.univ.sup (fun k => (f k).natDegree)
  have hdeg (k : Fin n) : (f k).natDegree = d k * (γ k).natDegree := by
    exact (natDegree_C_mul (ha k)).trans (natDegree_pow _ _)
  have hle (k : Fin n) : (f k).natDegree ≤ D :=
    Finset.le_sup (f := fun k => (f k).natDegree) (Finset.mem_univ k)
  obtain ⟨k, hk⟩ := hn
  have hD : 0 < D := by
    apply lt_of_lt_of_le _ (hle k)
    rw [hdeg]
    exact Nat.mul_pos (by have := hd k; omega) (by omega)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k, Finset.mem_univ k⟩
    (fun k => (f k).natDegree)
  change D = (f i).natDegree at hi
  have hjExists : ∃ j, j ≠ i ∧ (f j).natDegree = D := by
    by_contra h
    have hc : (∑ j, (f j).coeff D) = 0 := by
      rw [← Polynomial.finsetSum_coeff, show (∑ j, f j) = 0 from hγ, coeff_zero]
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)] at hc
    · have hfi : f i ≠ 0 := by
        intro hz
        simp [hi, hz] at hD
      apply (leadingCoeff_ne_zero.mpr hfi)
      simpa only [hi, coeff_natDegree] using hc
    · apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_ne (hle j) (fun hj => h ⟨j, hji, hj⟩)
  obtain ⟨j, hji, hj⟩ := hjExists
  have hxi : 1 ≤ (γ i).natDegree := by
    have hp : 0 < (f i).natDegree := hi ▸ hD
    rw [hdeg] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hxj : 1 ≤ (γ j).natDegree := by
    have hp : 0 < (f j).natDegree := hj.symm ▸ hD
    rw [hdeg] at hp
    exact Nat.pos_of_mul_pos_left hp
  have heq : d i * (γ i).natDegree = d j * (γ j).natDegree := by
    simpa only [hdeg] using hi.symm.trans hj.symm
  obtain ⟨hdi, hdj⟩ := reduced_divisibility (by have := hd i; omega) heq
  refine ⟨⟨i, j, hji.symm, hxi, hxj, heq, hdi, hdj, ?_⟩, ?_⟩
  · rw [pairMinDeg, divided_max]
    exact max_le (le_trans (Nat.le_of_dvd hxj hdj) (coordinate_le γ j))
      (le_trans (Nat.le_of_dvd hxi hdi) (coordinate_le γ i))
  · intro hinj
    by_contra h
    have hiOne : (γ i).natDegree = 1 := by have := coordinate_le γ i; omega
    have hjOne : (γ j).natDegree = 1 := by have := coordinate_le γ j; omega
    exact hji (hinj (by simpa only [hiOne, hjOne, Nat.mul_one] using heq)).symm

private theorem monomial_term {K : Type*} [Field K] (a p : K)
    (d w D : ℕ) (h : w * d = D) :
    C a * (C p * (X : Polynomial K) ^ w) ^ d = C (a * p ^ d) * X ^ D := by
  rw [mul_pow, ← map_pow, ← pow_mul, h, ← mul_assoc, ← map_mul]

private theorem common_power {n : ℕ} {K : Type*} [Field K]
    (a p : Fin n → K) (d w : Fin n → ℕ) (D : ℕ)
    (hw : ∀ i, w i * d i = D) (hp : diagEval a d p = 0) :
    OnDiagHypersurface a d (monomialCurve p w) := by
  unfold OnDiagHypersurface monomialCurve
  simp only [monomial_term _ _ _ _ _ (hw _), ← Finset.sum_mul, ← map_sum]
  change C (diagEval a d p) * X ^ D = 0
  rw [hp, map_zero, zero_mul]

private theorem pair_attainment {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (a : Fin n → K) (d : Fin n → ℕ) (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ γ : Fin n → Polynomial K, OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ = pairMinDeg (d i) (d j) := by
  let g := Nat.gcd (d i) (d j)
  let u := d i / g
  let v := d j / g
  have hu : u * g = d i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv : v * g = d j := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hdj : 0 < d j := by have := hd j; omega
  have hvpos : 0 < v := Nat.pos_of_mul_pos_right (hv.symm ▸ hdj)
  have hcross : u * d j = v * d i := calc
    u * d j = u * (v * g) := by rw [hv]
    _ = v * (u * g) := by ac_rfl
    _ = v * d i := by rw [hu]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-a i / a j) hdj
  have hbne : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow hdj.ne'] at hb
    exact (div_ne_zero (neg_ne_zero.mpr (ha i)) (ha j)) hb.symm
  let γ : Fin n → Polynomial K := fun k =>
    if k = i then X ^ v else if k = j then C b * X ^ u else 0
  have hγi : γ i = X ^ v := by simp [γ]
  have hγj : γ j = C b * X ^ u := by simp [γ, hij.symm]
  have hNi : (γ i).natDegree = v := by simp [hγi]
  have hNj : (γ j).natDegree = u := by rw [hγj, natDegree_C_mul_X_pow _ _ hbne]
  refine ⟨γ, ?_, ⟨i, by omega⟩, ?_⟩
  · unfold OnDiagHypersurface
    have hsum :
        (∑ k ∈ ({i, j} : Finset (Fin n)), C (a k) * (γ k) ^ d k) =
        ∑ k, C (a k) * (γ k) ^ d k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
      have hdk : d k ≠ 0 := by have := hd k; omega
      simp [γ, hk'.1, hk'.2, hdk]
    rw [← hsum, Finset.sum_pair hij, hγi, hγj, monomial_term _ _ _ _ _ hcross,
      ← pow_mul, hb, mul_div_cancel₀ _ (ha j), map_neg, neg_mul, add_neg_cancel]
  · rw [pairMinDeg, divided_max]
    change curveDeg γ = max u v
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      by_cases hki : k = i
      · subst k
        exact hNi ▸ le_max_right u v
      by_cases hkj : k = j
      · subst k
        exact hNj ▸ le_max_left u v
      simp [γ, hki, hkj]
    · exact max_le (hNj ▸ coordinate_le γ j) (hNi ▸ coordinate_le γ i)

end OMA.Aux_mo_153682

theorem OMA.solution : type_of% @OMA.S_mo_153682.main := by
  open OMA.S_mo_153682 OMA.Aux_mo_153682 Polynomial in
  refine ⟨fun a d γ => lower_bound a d γ, fun a d => pair_attainment a d, ?_, ?_⟩
  · intro n K inst a d D p hd hD hdiv hp hnonzero
    dsimp only
    have hw (i : Fin n) : D / d i * d i = D := Nat.div_mul_cancel (hdiv i)
    have hγ := common_power a p d (fun i => D / d i) D hw hp
    refine ⟨hγ, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hnonzero
      refine ⟨i, ?_⟩
      rw [monomialCurve, natDegree_C_mul_X_pow _ _ hi]
      exact Nat.pos_of_mul_pos_right ((hw i).symm ▸ hD)
    · apply Finset.sup_le
      intro i hi
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (Finset.le_sup (f := fun i => D / d i) hi)
    · intro i
      calc
        2 * (D / d i) ≤ d i * (D / d i) := Nat.mul_le_mul_right _ (hd i)
        _ = D := (Nat.mul_comm _ _).trans (hw i)
    · intro t
      have h := congrArg (evalRingHom t) hγ
      simpa [OnDiagHypersurface, diagEval] using h
    · intro i hi
      rw [hi, Nat.div_self hD]
  · dsimp only
    let d : Fin 3 → ℕ := fun i => if i = 0 then 6 else if i = 1 then 3 else 2
    have hd (i : Fin 3) : 2 ≤ d i := by fin_cases i <;> decide
    have hinj : Function.Injective d := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    refine ⟨?_, ?_, ?_⟩
    · intro K inst a γ ha hγ hn
      exact (lower_bound a d γ ha hd hγ hn).2 hinj
    · intro a₃
      let γ : Fin 3 → Polynomial ℚ := ![X, X ^ 2, 0]
      refine ⟨γ, ?_, ?_, ?_⟩
      · have hγ2 : γ 2 = 0 := rfl
        norm_num [OnDiagHypersurface, Fin.sum_univ_three, hγ2, γ, h20, h21, ← pow_mul]
      · exact ⟨0, by simp [γ]⟩
      · apply le_antisymm
        · apply Finset.sup_le
          intro i _
          fin_cases i <;> norm_num [γ]
        · simpa [γ] using coordinate_le γ (1 : Fin 3)
    · let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
      let w : Fin 3 → ℕ := fun i => 6 / d i
      let γ := monomialCurve (fun _ : Fin 3 => (1 : ℚ)) w
      have hw (i : Fin 3) : w i * d i = 6 := by fin_cases i <;> decide
      have hp : diagEval a d (fun _ => 1) = 0 := by
        norm_num [diagEval, Fin.sum_univ_three, a, h20, h21]
      have hdeg (i : Fin 3) : (γ i).natDegree = w i :=
        natDegree_C_mul_X_pow _ _ one_ne_zero
      change OnDiagHypersurface a d γ ∧ (∀ i, 1 ≤ (γ i).natDegree) ∧ curveDeg γ = 3
      refine ⟨common_power a _ d w 6 hw hp, ?_, ?_⟩
      · intro i
        rw [hdeg]
        fin_cases i <;> decide
      · apply le_antisymm
        · apply Finset.sup_le
          intro i _
          rw [hdeg]
          fin_cases i <;> decide
        · have h := coordinate_le γ (2 : Fin 3)
          rw [hdeg] at h
          have hw2 : w 2 = 3 := by decide
          simpa only [hw2] using h

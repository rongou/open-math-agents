import OMAReductions.R_arxiv_2111_07595_R1

open OMA.S_arxiv_2111_07595

namespace OMA.P_arxiv_2111_07595

open Polynomial Finset

/-! ## Section 1: q-Pochhammer symbols and Core Identity 1 via WZ telescoping -/

def qPoch {R : Type*} [CommRing R] (x q : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, (1 - x * q ^ j)

lemma qPoch_zero {R : Type*} [CommRing R] (x q : R) : qPoch x q 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ {R : Type*} [CommRing R] (x q : R) (k : ℕ) :
    qPoch x q (k + 1) = qPoch x q k * (1 - x * q ^ k) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_succ_left {R : Type*} [CommRing R] (x q : R) (k : ℕ) :
    qPoch x q (k + 1) = (1 - x) * qPoch (x * q) q k := by
  simp only [qPoch, Finset.prod_range_succ', pow_zero, mul_one, mul_comm (1 - x)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

lemma qPoch_add {R : Type*} [CommRing R] (x q : R) (m n : ℕ) :
    qPoch x q (m + n) = qPoch x q m * qPoch (x * q ^ m) q n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 2
    ring

lemma qPoch_eq_zero_of_exists {R : Type*} [CommRing R] (x q : R) (k : ℕ)
    (h : ∃ j < k, 1 - x * q ^ j = 0) : qPoch x q k = 0 := by
  rcases h with ⟨j, hj, h0⟩
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) h0

lemma qPoch_two_mul {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    qPoch x q (2 * n) = qPoch x (q ^ 2) n * qPoch (x * q) (q ^ 2) n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPoch_succ, qPoch_succ, ih,
      qPoch_succ, qPoch_succ]
    have h1 : x * q ^ (2 * n) = x * (q ^ 2) ^ n := by rw [← pow_mul]
    have h2 : x * q ^ (2 * n + 1) = x * q * (q ^ 2) ^ n := by
      rw [pow_succ, ← pow_mul]; ring
    rw [h1, h2]
    ring

lemma qPoch_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x q : R) (k : ℕ) :
    f (qPoch x q k) = qPoch (f x) (f q) k := by
  simp [qPoch, map_prod, map_sub, map_one, map_mul, map_pow]

lemma pow_eq_prod_range {R : Type*} [CommMonoid R] (a : R) (k : ℕ) :
    a ^ k = ∏ _j ∈ Finset.range k, a := by
  simp

lemma isUnit_prod {R : Type*} [CommMonoid R] {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

noncomputable def grTerm {K : Type*} [Field K] (a b Q : K) (n k : ℕ) : K :=
  (1 - a * Q ^ (3 * k)) / (1 - a) *
    (qPoch a Q k * qPoch b Q k * qPoch (Q / b) Q k *
      qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k) /
    (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (a * Q ^ 2 / b) (Q ^ 2) k *
      qPoch (a * b * Q) (Q ^ 2) k * qPoch (a * Q ^ (2 * n + 1)) Q k) *
    a ^ k * Q ^ (2 * n * k + k * (k + 1) / 2)

noncomputable def grG {K : Type*} [Field K] (a b Q : K) (n : ℕ) : ℕ → K
  | 0 => 0
  | m + 1 =>
    (qPoch a Q (m + 1) * qPoch b Q (m + 1) * qPoch (Q / b) Q (m + 1) *
      qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) m) /
    ((1 - a) * qPoch (Q ^ 2) (Q ^ 2) m * qPoch (a * Q ^ 2 / b) (Q ^ 2) m *
      qPoch (a * b * Q) (Q ^ 2) m * qPoch (a * Q ^ (2 * n + 1)) Q (m + 2)) *
    a ^ (m + 1) * Q ^ (2 * n * (m + 1) + (m + 1) * (m + 2) / 2)

lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

lemma qPoch_inv_shift {K : Type*} [Field K] (Q : K) (hQ : Q ≠ 0) (n m : ℕ) :
    qPoch (Q ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) (Q ^ 2) (m + 1) =
      (1 - Q ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) * qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) m := by
  rw [qPoch_succ_left]
  congr 2
  have h2 : Q ^ (2 : ℕ) = Q ^ (2 : ℤ) := (zpow_natCast Q 2).symm
  have : (-(2 * ((n + 1 : ℕ) : ℤ))) + 2 = -(2 * (n : ℤ)) := by push_cast; ring
  rw [h2, ← zpow_add₀ hQ, this]

lemma grTerm_zero {K : Type*} [Field K] (a b Q : K) (ha : 1 - a ≠ 0) (n : ℕ) :
    grTerm a b Q n 0 = 1 := by
  simp [grTerm, qPoch_zero, div_self ha]

lemma grTerm_eq_zero_of_gt {K : Type*} [Field K] (a b Q : K) (hQ : Q ≠ 0) (n k : ℕ)
    (hk : n < k) : grTerm a b Q n k = 0 := by
  have h0 : qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k = 0 := by
    apply qPoch_eq_zero_of_exists
    refine ⟨n, hk, ?_⟩
    rw [← pow_mul, ← zpow_natCast Q (2 * n), ← zpow_add₀ hQ, Nat.cast_mul, Nat.cast_ofNat,
      neg_add_cancel, zpow_zero, sub_self]
  simp only [grTerm, h0, mul_zero, zero_div, zero_mul]

lemma grG_eq_zero_succ_succ {K : Type*} [Field K] (a b Q : K) (hQ : Q ≠ 0) (n : ℕ) :
    grG a b Q n (n + 2) = 0 := by
  have h0 : qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) (n + 1) = 0 := by
    apply qPoch_eq_zero_of_exists
    refine ⟨n, Nat.lt_succ_self n, ?_⟩
    rw [← pow_mul, ← zpow_natCast Q (2 * n), ← zpow_add₀ hQ, Nat.cast_mul, Nat.cast_ofNat,
      neg_add_cancel, zpow_zero, sub_self]
  simp only [grG, h0, mul_zero, zero_div, zero_mul]

set_option maxHeartbeats 800000 in
lemma gr_wz_step {K : Type*} [Field K] (a b Q : K) (n k : ℕ)
    (hQ : Q ≠ 0) (hb : b ≠ 0) (ha : 1 - a ≠ 0)
    (hQ2 : ∀ j ≤ k, 1 - Q ^ 2 * (Q ^ 2) ^ j ≠ 0)
    (hab1 : ∀ j ≤ k, 1 - a * Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0)
    (hab2 : ∀ j ≤ k, 1 - a * b * Q * (Q ^ 2) ^ j ≠ 0)
    (han : ∀ j ≤ k + 1, 1 - a * Q ^ (2 * n + 1) * Q ^ j ≠ 0) :
    (1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) * grTerm a b Q (n + 1) k -
      (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) * grTerm a b Q n k =
    (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
      (grG a b Q n (k + 1) - grG a b Q n k) := by
  cases k with
  | zero =>
    rw [grTerm_zero a b Q ha (n + 1), grTerm_zero a b Q ha n]
    simp only [grG, sub_zero, qPoch_zero, qPoch_succ, pow_zero, mul_one, mul_zero, zero_add,
      Nat.reduceDiv, pow_one, one_mul]
    have h1 : 1 - a * Q ^ (2 * n + 1) ≠ 0 := by
      simpa using han 0 (by omega)
    have h2 : 1 - a * Q ^ (2 * n + 2) ≠ 0 := by
      have := han 1 (by omega)
      simpa [pow_succ, mul_assoc] using this
    have h2' : 1 - a * Q ^ (2 * n + 1) * Q ≠ 0 := by
      have := han 1 (by omega)
      simpa using this
    field_simp [hb, ha, h1, h2, h2']
    ring
  | succ m =>
    have hQa : qPoch (Q ^ 2) (Q ^ 2) m ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hQ2 j (by have := Finset.mem_range.mp hj; omega)
    have hQb : qPoch (a * Q ^ 2 / b) (Q ^ 2) m ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hab1 j (by have := Finset.mem_range.mp hj; omega)
    have hQc : qPoch (a * b * Q) (Q ^ 2) m ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hab2 j (by have := Finset.mem_range.mp hj; omega)
    have hQd : qPoch (a * Q ^ (2 * n + 3)) Q (m + 1) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have := han (j + 2) (by omega)
      convert this using 1
      ring
    have hQ2m : 1 - Q ^ 2 * (Q ^ 2) ^ m ≠ 0 := hQ2 m (by omega)
    have hab1m : 1 - a * Q ^ 2 / b * (Q ^ 2) ^ m ≠ 0 := hab1 m (by omega)
    have hab2m : 1 - a * b * Q * (Q ^ 2) ^ m ≠ 0 := hab2 m (by omega)
    have han0 : 1 - a * Q ^ (2 * n + 1) ≠ 0 := by simpa using han 0 (by omega)
    have han1 : 1 - a * Q ^ (2 * n + 2) ≠ 0 := by
      have := han 1 (by omega)
      simpa [pow_succ, mul_assoc] using this
    have hanm : 1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1) ≠ 0 := han (m + 1) (by omega)
    have hanm2 : 1 - a * Q ^ (2 * n + 1) * Q ^ (m + 2) ≠ 0 := han (m + 2) (by omega)
    have hp_n1 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 2) =
        (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
          qPoch (a * Q ^ (2 * n + 3)) Q m := by
      rw [qPoch_succ_left, qPoch_succ_left]
      have h1 : a * Q ^ (2 * n + 1) * Q = a * Q ^ (2 * n + 2) := by ring
      have h2 : a * Q ^ (2 * n + 1) * Q * Q = a * Q ^ (2 * n + 3) := by ring
      rw [h2, h1, mul_assoc]
    have hp_n1_m1 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 1) * (1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1)) =
        (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
          qPoch (a * Q ^ (2 * n + 3)) Q m := by
      rw [← qPoch_succ, hp_n1]
    have hp_n1_m3 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 3) =
        (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
          qPoch (a * Q ^ (2 * n + 3)) Q (m + 1) := by
      rw [qPoch_succ, hp_n1, qPoch_succ, mul_assoc]
      congr 2; ring
    have hp_n3_m : qPoch (a * Q ^ (2 * (n + 1) + 1)) Q (m + 1) =
        qPoch (a * Q ^ (2 * n + 3)) Q (m + 1) := by
      congr 2
    have hinv_m : qPoch (Q ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) (Q ^ 2) (m + 1) =
        (1 - Q ^ (-(2 * ((n + 1 : ℕ) : ℤ)))) * qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) m :=
      qPoch_inv_shift Q hQ n m
    have hQneg : Q ^ (-(2 * ((n + 1 : ℕ) : ℤ))) = (Q ^ (2 * n + 2))⁻¹ := by
      have : (-(2 * ((n + 1 : ℕ) : ℤ))) = -((2 * n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast]
    have hQneg0 : Q ^ (-(2 * (n : ℤ))) = (Q ^ (2 * n))⁻¹ := by
      have : (-(2 * (n : ℤ))) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast]
    have hQp : Q ^ (2 * n) ≠ 0 := pow_ne_zero _ hQ
    have hQp2 : Q ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ hQ
    have hQ_m : qPoch (a * Q ^ (2 * n + 3)) Q m ≠ 0 := by
      intro h0; apply hQd; rw [qPoch_succ, h0, zero_mul]
    have hQ_n1_m1 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 1) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact han j (by have := Finset.mem_range.mp hj; omega)
    have hQ_n1_m2 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 2) ≠ 0 := by
      rw [qPoch_succ]; exact mul_ne_zero hQ_n1_m1 hanm
    have hQ_n1_m3 : qPoch (a * Q ^ (2 * n + 1)) Q (m + 3) ≠ 0 := by
      rw [qPoch_succ]; exact mul_ne_zero hQ_n1_m2 hanm2
    -- Express all four terms in terms of common Pochhammer products
    simp only [grTerm, grG]
    rw [hp_n3_m, hinv_m, hQneg]
    rw [qPoch_succ (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) m, hQneg0]
    rw [qPoch_succ (Q ^ 2) (Q ^ 2) m, qPoch_succ (a * Q ^ 2 / b) (Q ^ 2) m,
      qPoch_succ (a * b * Q) (Q ^ 2) m]
    rw [qPoch_succ a Q (m + 1), qPoch_succ b Q (m + 1), qPoch_succ (Q / b) Q (m + 1)]
    rw [hp_n1_m3, hp_n1]
    have hq_n1_m1_eq : qPoch (a * Q ^ (2 * n + 1)) Q (m + 1) =
        (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
          qPoch (a * Q ^ (2 * n + 3)) Q m / (1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1)) := by
      rw [eq_div_iff hanm, hp_n1_m1]
    rw [hq_n1_m1_eq]
    rw [qPoch_succ (a * Q ^ (2 * n + 3)) Q m]
    have hexp1 : 2 * (n + 1) * (m + 1) + (m + 1) * (m + 1 + 1) / 2 =
        (2 * n * (m + 1) + (m + 1) * (m + 2) / 2) + 2 * (m + 1) := by ring
    have hexp2 : 2 * n * (m + 1 + 1) + (m + 1 + 1) * (m + 1 + 2) / 2 =
        (2 * n * (m + 1) + (m + 1) * (m + 2) / 2) + (2 * n + m + 2) := by
      have htri : (m + 1 + 1) * (m + 1 + 2) / 2 = (m + 1) * (m + 2) / 2 + (m + 2) := tri_succ (m + 1)
      have hlin : 2 * n * (m + 1 + 1) = 2 * n * (m + 1) + 2 * n := by ring
      omega
    rw [hexp1, hexp2, pow_add, pow_add]
    have h3m : Q ^ (3 * (m + 1)) = Q ^ 3 * (Q ^ m) ^ 3 := by
      rw [← pow_mul]; ring
    have h2m : (Q ^ 2) ^ m = (Q ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2n1 : Q ^ (2 * n + 1) = Q * Q ^ (2 * n) := by ring
    have h2n2 : Q ^ (2 * n + 2) = Q ^ 2 * Q ^ (2 * n) := by ring
    have h2n3 : Q ^ (2 * n + 3) = Q ^ 3 * Q ^ (2 * n) := by ring
    have h2nm2 : Q ^ (2 * n + m + 2) = Q ^ (2 * n) * Q ^ m * Q ^ 2 := by
      rw [pow_add, pow_add]
    have h2m2 : Q ^ (2 * (m + 1)) = (Q ^ m) ^ 2 * Q ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_mul]; ring
    have hqm1 : Q ^ (m + 1) = Q ^ m * Q := by rw [pow_succ]
    have hQ3_ne : 1 - a * Q ^ (2 * n + 3) * Q ^ m ≠ 0 := by
      have := han (m + 2) (by omega)
      convert this using 1; ring
    have hab1m' : b - a * Q ^ 2 * (Q ^ 2) ^ m ≠ 0 := by
      intro h; apply hab1m
      have : 1 - a * Q ^ 2 / b * (Q ^ 2) ^ m = (b - a * Q ^ 2 * (Q ^ 2) ^ m) / b := by
        field_simp [hb]
      rw [this, h, zero_div]
    -- Factor out the common Pochhammer ratio C and prove the remaining rational identity!
    set P_a := qPoch a Q (m + 1)
    set P_b := qPoch b Q (m + 1)
    set P_qb := qPoch (Q / b) Q (m + 1)
    set P_n := qPoch (Q ^ (2 * n))⁻¹ (Q ^ 2) m
    set P_q2 := qPoch (Q ^ 2) (Q ^ 2) m
    set P_ab1 := qPoch (a * Q ^ 2 / b) (Q ^ 2) m
    set P_ab2 := qPoch (a * b * Q) (Q ^ 2) m
    set P_n3 := qPoch (a * Q ^ (2 * n + 3)) Q m
    set P_pow := Q ^ (2 * n * (m + 1) + (m + 1) * (m + 2) / 2)
    set C : K := P_a * P_b * P_qb * P_n * a ^ (m + 1) * P_pow /
      ((1 - a) * P_q2 * P_ab1 * P_ab2 * P_n3)
    have hcore :
        (1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) *
          (1 - a * Q ^ (3 * (m + 1))) * (1 - (Q ^ (2 * n + 2))⁻¹) * Q ^ (2 * (m + 1)) /
          ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
            (1 - a * b * Q * (Q ^ 2) ^ m) * (1 - a * Q ^ (2 * n + 3) * Q ^ m)) -
        (1 - a * Q ^ (3 * (m + 1))) * (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) *
          (1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1)) /
          ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
            (1 - a * b * Q * (Q ^ 2) ^ m)) =
        (1 - a * Q ^ (m + 1)) * (1 - b * Q ^ (m + 1)) * (1 - Q / b * Q ^ (m + 1)) *
          (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) * a * Q ^ (2 * n + m + 2) /
          ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
            (1 - a * b * Q * (Q ^ 2) ^ m) * (1 - a * Q ^ (2 * n + 3) * Q ^ m)) - 1 := by
      rw [h3m, h2m, h2n1, h2n2, h2n3, h2nm2, h2m2, hqm1]
      have hQ2m' : 1 - Q ^ 2 * (Q ^ m) ^ 2 ≠ 0 := by rwa [← h2m]
      have hab1m'' : 1 - a * Q ^ 2 / b * (Q ^ m) ^ 2 ≠ 0 := by rwa [← h2m]
      have hab1m''' : b - a * Q ^ 2 * (Q ^ m) ^ 2 ≠ 0 := by rwa [← h2m]
      have hab2m' : 1 - a * b * Q * (Q ^ m) ^ 2 ≠ 0 := by rwa [← h2m]
      have hQ3_ne' : 1 - a * (Q ^ 3 * Q ^ (2 * n)) * Q ^ m ≠ 0 := by rwa [← h2n3]
      have hQp2' : Q ^ 2 * Q ^ (2 * n) ≠ 0 := by rwa [← h2n2]
      generalize hN : Q ^ (2 * n) = N at hQp hQp2' hQ3_ne' ⊢
      generalize hM : Q ^ m = M at hQ2m' hab1m'' hab1m''' hab2m' hQ3_ne' ⊢
      set d1 := 1 - Q ^ 2 * M ^ 2
      set d2 := 1 - a * Q ^ 2 / b * M ^ 2
      set d3 := 1 - a * b * Q * M ^ 2
      set d4 := 1 - a * (Q ^ 3 * N) * M
      have hmul_ne : b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hQp) hQp2') hQ2m') hab1m'') hab2m') hQ3_ne'
      apply mul_right_cancel₀ hmul_ne
      rw [sub_mul _ _ (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4),
        sub_mul _ _ (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4)]
      simp only [div_eq_mul_inv]
      have hcb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
      have hcN : N⁻¹ * N = 1 := inv_mul_cancel₀ hQp
      have hcN2 : (Q ^ 2 * N)⁻¹ * (Q ^ 2 * N) = 1 := inv_mul_cancel₀ hQp2'
      have hcd1 : d1⁻¹ * d1 = 1 := inv_mul_cancel₀ hQ2m'
      have hcd2 : d2⁻¹ * d2 = 1 := inv_mul_cancel₀ hab1m''
      have hcd3 : d3⁻¹ * d3 = 1 := inv_mul_cancel₀ hab2m'
      have hcd4 : d4⁻¹ * d4 = 1 := inv_mul_cancel₀ hQ3_ne'
      have hl1 : (1 - a * (Q ^ 2 * N) * b⁻¹) * (1 - a * b * (Q * N)) * (1 - a * (Q ^ 3 * M ^ 3)) *
          (1 - (Q ^ 2 * N)⁻¹) * (M ^ 2 * Q ^ 2) * (d1 * d2 * d3 * d4)⁻¹ *
          (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4) =
          (b - a * Q ^ 2 * N) * (1 - a * b * Q * N) * (1 - a * Q ^ 3 * M ^ 3) *
          (Q ^ 2 * N - 1) * (M ^ 2 * Q ^ 2) * N := by
        simp only [mul_inv]
        have he1 : (1 - a * (Q ^ 2 * N) * b⁻¹) * b = b - a * Q ^ 2 * N := by linear_combination -a * Q ^ 2 * N * hcb
        have he2 : (1 - (Q ^ 2 * N)⁻¹) * (Q ^ 2 * N) = Q ^ 2 * N - 1 := by linear_combination -hcN2
        have hcd : d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4) = 1 := by
          calc d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4)
              = (d1⁻¹ * d1) * (d2⁻¹ * d2) * (d3⁻¹ * d3) * (d4⁻¹ * d4) := by ring
            _ = 1 := by rw [hcd1, hcd2, hcd3, hcd4]; ring
        calc _ = ((1 - a * (Q ^ 2 * N) * b⁻¹) * b) * (1 - a * b * (Q * N)) * (1 - a * (Q ^ 3 * M ^ 3)) *
              ((1 - (Q ^ 2 * N)⁻¹) * (Q ^ 2 * N)) * (M ^ 2 * Q ^ 2) * N *
              (d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4)) := by ring
          _ = _ := by rw [he1, he2, hcd]; ring
      have hl2 : (1 - a * (Q ^ 3 * M ^ 3)) * (1 - N⁻¹ * M ^ 2) * (1 - a * (Q * N) * (M * Q)) *
          (d1 * d2 * d3)⁻¹ * (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4) =
          (1 - a * Q ^ 3 * M ^ 3) * (N - M ^ 2) * (1 - a * Q ^ 2 * N * M) * b * (Q ^ 2 * N) * d4 := by
        simp only [mul_inv]
        have he1 : (1 - N⁻¹ * M ^ 2) * N = N - M ^ 2 := by linear_combination -M ^ 2 * hcN
        have hcd : d1⁻¹ * d2⁻¹ * d3⁻¹ * (d1 * d2 * d3) = 1 := by
          calc d1⁻¹ * d2⁻¹ * d3⁻¹ * (d1 * d2 * d3)
              = (d1⁻¹ * d1) * (d2⁻¹ * d2) * (d3⁻¹ * d3) := by ring
            _ = 1 := by rw [hcd1, hcd2, hcd3]; ring
        calc _ = (1 - a * (Q ^ 3 * M ^ 3)) * ((1 - N⁻¹ * M ^ 2) * N) * (1 - a * (Q * N) * (M * Q)) *
              b * (Q ^ 2 * N) * d4 * (d1⁻¹ * d2⁻¹ * d3⁻¹ * (d1 * d2 * d3)) := by ring
          _ = _ := by rw [he1, hcd]; ring
      have hr1 : (1 - a * (M * Q)) * (1 - b * (M * Q)) * (1 - Q * b⁻¹ * (M * Q)) *
          (1 - N⁻¹ * M ^ 2) * a * (N * M * Q ^ 2) * (d1 * d2 * d3 * d4)⁻¹ *
          (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4) =
          (1 - a * M * Q) * (1 - b * M * Q) * (b - Q ^ 2 * M) * (N - M ^ 2) * a * (N * M * Q ^ 2) * (Q ^ 2 * N) := by
        simp only [mul_inv]
        have he1 : (1 - Q * b⁻¹ * (M * Q)) * b = b - Q ^ 2 * M := by linear_combination -Q ^ 2 * M * hcb
        have he2 : (1 - N⁻¹ * M ^ 2) * N = N - M ^ 2 := by linear_combination -M ^ 2 * hcN
        have hcd : d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4) = 1 := by
          calc d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4)
              = (d1⁻¹ * d1) * (d2⁻¹ * d2) * (d3⁻¹ * d3) * (d4⁻¹ * d4) := by ring
            _ = 1 := by rw [hcd1, hcd2, hcd3, hcd4]; ring
        calc _ = (1 - a * (M * Q)) * (1 - b * (M * Q)) * ((1 - Q * b⁻¹ * (M * Q)) * b) *
              ((1 - N⁻¹ * M ^ 2) * N) * a * (N * M * Q ^ 2) * (Q ^ 2 * N) *
              (d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹ * (d1 * d2 * d3 * d4)) := by ring
          _ = _ := by rw [he1, he2, hcd]; ring
      have hr2 : 1 * (b * N * (Q ^ 2 * N) * d1 * d2 * d3 * d4) =
          N * (Q ^ 2 * N) * d1 * (b - a * Q ^ 2 * M ^ 2) * d3 * d4 := by
        have he2 : d2 * b = b - a * Q ^ 2 * M ^ 2 := by
          simp only [d2, div_eq_mul_inv]; linear_combination -a * Q ^ 2 * M ^ 2 * hcb
        calc _ = N * (Q ^ 2 * N) * d1 * (d2 * b) * d3 * d4 := by ring
          _ = _ := by rw [he2]
      calc _ = ((b - a * Q ^ 2 * N) * (1 - a * b * Q * N) * (1 - a * Q ^ 3 * M ^ 3) *
              (Q ^ 2 * N - 1) * (M ^ 2 * Q ^ 2) * N) -
            ((1 - a * Q ^ 3 * M ^ 3) * (N - M ^ 2) * (1 - a * Q ^ 2 * N * M) * b * (Q ^ 2 * N) * d4) :=
              congrArg₂ (· - ·) hl1 hl2
        _ = ((1 - a * M * Q) * (1 - b * M * Q) * (b - Q ^ 2 * M) * (N - M ^ 2) * a * (N * M * Q ^ 2) * (Q ^ 2 * N)) -
            (N * (Q ^ 2 * N) * d1 * (b - a * Q ^ 2 * M ^ 2) * d3 * d4) := by
              simp only [d1, d3, d4]
              ring
        _ = _ := congrArg₂ (· - ·) hr1.symm hr2.symm
    calc _ = C * (
          (1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) *
            (1 - a * Q ^ (3 * (m + 1))) * (1 - (Q ^ (2 * n + 2))⁻¹) * Q ^ (2 * (m + 1)) /
            ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
              (1 - a * b * Q * (Q ^ 2) ^ m) * (1 - a * Q ^ (2 * n + 3) * Q ^ m)) -
          (1 - a * Q ^ (3 * (m + 1))) * (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) *
            (1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1)) /
            ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
              (1 - a * b * Q * (Q ^ 2) ^ m))) := by
          simp only [C, div_eq_mul_inv, mul_inv, inv_inv]
          have hc0 : (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 1))⁻¹ = 1 := mul_inv_cancel₀ han0
          have hc1 : (1 - a * Q ^ (2 * n + 2)) * (1 - a * Q ^ (2 * n + 2))⁻¹ = 1 := mul_inv_cancel₀ han1
          set T2 := P_a * P_b * P_qb * P_n * a ^ (m + 1) * P_pow * (1 - a * Q ^ (3 * (m + 1))) *
            (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) * (1 - a * Q ^ (2 * n + 1) * Q ^ (m + 1)) *
            (1 - a)⁻¹ * P_q2⁻¹ * P_ab1⁻¹ * P_ab2⁻¹ * P_n3⁻¹ *
            (1 - Q ^ 2 * (Q ^ 2) ^ m)⁻¹ * (1 - a * Q ^ 2 * b⁻¹ * (Q ^ 2) ^ m)⁻¹ *
            (1 - a * b * Q * (Q ^ 2) ^ m)⁻¹
          have hT2 : T2 * ((1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 1))⁻¹) *
              ((1 - a * Q ^ (2 * n + 2)) * (1 - a * Q ^ (2 * n + 2))⁻¹) = T2 := by
            rw [hc0, hc1, mul_one, mul_one]
          linear_combination -hT2
      _ = C * (
          (1 - a * Q ^ (m + 1)) * (1 - b * Q ^ (m + 1)) * (1 - Q / b * Q ^ (m + 1)) *
            (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) * a * Q ^ (2 * n + m + 2) /
            ((1 - Q ^ 2 * (Q ^ 2) ^ m) * (1 - a * Q ^ 2 / b * (Q ^ 2) ^ m) *
              (1 - a * b * Q * (Q ^ 2) ^ m) * (1 - a * Q ^ (2 * n + 3) * Q ^ m)) - 1) := by
          rw [hcore]
      _ = _ := by
          simp only [C, pow_succ, div_eq_mul_inv, mul_inv]
          have hc0 : (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 1))⁻¹ = 1 := mul_inv_cancel₀ han0
          have hc1 : (1 - a * Q ^ (2 * n + 2)) * (1 - a * Q ^ (2 * n + 2))⁻¹ = 1 := mul_inv_cancel₀ han1
          set T3 := P_a * P_b * P_qb * P_n * a ^ m * a * P_pow *
            (1 - a)⁻¹ * P_q2⁻¹ * P_ab1⁻¹ * P_ab2⁻¹ * P_n3⁻¹ *
            ((1 - a * Q ^ (m + 1)) * (1 - b * Q ^ (m + 1)) * (1 - Q * b⁻¹ * Q ^ (m + 1)) *
              (1 - (Q ^ (2 * n))⁻¹ * (Q ^ 2) ^ m) * a * Q ^ (2 * n + m + 2) *
              (1 - Q ^ 2 * (Q ^ 2) ^ m)⁻¹ * (1 - a * Q ^ 2 * b⁻¹ * (Q ^ 2) ^ m)⁻¹ *
              (1 - a * b * Q * (Q ^ 2) ^ m)⁻¹ * (1 - a * Q ^ (2 * n + 3) * Q ^ m)⁻¹ - 1)
          have hT3 : T3 = T3 * ((1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 1))⁻¹) *
              ((1 - a * Q ^ (2 * n + 2)) * (1 - a * Q ^ (2 * n + 2))⁻¹) := by
            rw [hc0, hc1, mul_one, mul_one]
          linear_combination hT3

theorem gr_sum_eq {K : Type*} [Field K] (a b Q : K) (n : ℕ)
    (hQ : Q ≠ 0) (hb : b ≠ 0) (ha : 1 - a ≠ 0)
    (hQ2 : ∀ j ≤ n, 1 - Q ^ 2 * (Q ^ 2) ^ j ≠ 0)
    (hab1 : ∀ j ≤ n, 1 - a * Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0)
    (hab2 : ∀ j ≤ n, 1 - a * b * Q * (Q ^ 2) ^ j ≠ 0)
    (han : ∀ m < n, ∀ j ≤ m + 2, 1 - a * Q ^ (2 * m + 1) * Q ^ j ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), grTerm a b Q n k) *
      qPoch (a * Q ^ 2 / b) (Q ^ 2) n * qPoch (a * b * Q) (Q ^ 2) n =
    qPoch (a * Q) Q (2 * n) := by
  induction n with
  | zero =>
    simp [grTerm_zero a b Q ha 0, qPoch_zero]
  | succ n ih =>
    have ih' := ih
      (fun j hj => hQ2 j (by omega))
      (fun j hj => hab1 j (by omega))
      (fun j hj => hab2 j (by omega))
      (fun m hm j hj => han m (by omega) j hj)
    have hsum_step :
        (1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) *
          (∑ k ∈ Finset.range (n + 2), grTerm a b Q (n + 1) k) -
        (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
          (∑ k ∈ Finset.range (n + 2), grTerm a b Q n k) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (n + 2),
          (1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) * grTerm a b Q (n + 1) k -
          (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) * grTerm a b Q n k =
          (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
            (grG a b Q n (k + 1) - grG a b Q n k) := by
        intro k hk
        have hk' : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
        exact gr_wz_step a b Q n k hQ hb ha
          (fun j hj => hQ2 j (by omega))
          (fun j hj => hab1 j (by omega))
          (fun j hj => hab2 j (by omega))
          (fun j hj => han n (Nat.lt_succ_self n) j (by omega))
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub (grG a b Q n) (n + 2)]
      rw [grG_eq_zero_succ_succ a b Q hQ n]
      simp [grG]
    have htrunc : ∑ k ∈ Finset.range (n + 2), grTerm a b Q n k =
        ∑ k ∈ Finset.range (n + 1), grTerm a b Q n k := by
      rw [Finset.sum_range_succ, grTerm_eq_zero_of_gt a b Q hQ n (n + 1) (Nat.lt_succ_self n),
        add_zero]
    rw [htrunc] at hsum_step
    have hEq := sub_eq_zero.mp hsum_step
    have h1 : qPoch (a * Q ^ 2 / b) (Q ^ 2) (n + 1) =
        qPoch (a * Q ^ 2 / b) (Q ^ 2) n * (1 - a * Q ^ (2 * n + 2) / b) := by
      rw [qPoch_succ]; congr 2; rw [← pow_mul]; ring
    have h2 : qPoch (a * b * Q) (Q ^ 2) (n + 1) =
        qPoch (a * b * Q) (Q ^ 2) n * (1 - a * b * Q ^ (2 * n + 1)) := by
      rw [qPoch_succ]; congr 2; rw [← pow_mul]; ring
    have h3 : qPoch (a * Q) Q (2 * (n + 1)) =
        qPoch (a * Q) Q (2 * n) * (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPoch_succ, qPoch_succ]
      congr 1; congr 1; ring; ring
    rw [h1, h2, h3, ← ih']
    calc (∑ k ∈ Finset.range (n + 2), grTerm a b Q (n + 1) k) *
          (qPoch (a * Q ^ 2 / b) (Q ^ 2) n * (1 - a * Q ^ (2 * n + 2) / b)) *
          (qPoch (a * b * Q) (Q ^ 2) n * (1 - a * b * Q ^ (2 * n + 1)))
        = ((1 - a * Q ^ (2 * n + 2) / b) * (1 - a * b * Q ^ (2 * n + 1)) *
            (∑ k ∈ Finset.range (n + 2), grTerm a b Q (n + 1) k)) *
            qPoch (a * Q ^ 2 / b) (Q ^ 2) n * qPoch (a * b * Q) (Q ^ 2) n := by ring
      _ = ((1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) *
            (∑ k ∈ Finset.range (n + 1), grTerm a b Q n k)) *
            qPoch (a * Q ^ 2 / b) (Q ^ 2) n * qPoch (a * b * Q) (Q ^ 2) n := by rw [hEq]
      _ = (∑ k ∈ Finset.range (n + 1), grTerm a b Q n k) *
            qPoch (a * Q ^ 2 / b) (Q ^ 2) n * qPoch (a * b * Q) (Q ^ 2) n *
            (1 - a * Q ^ (2 * n + 1)) * (1 - a * Q ^ (2 * n + 2)) := by ring

/-! ## Section 2: RatFunc helpers and the two vanishing specializations -/

abbrev RF := RatFunc ℚ
noncomputable abbrev rfQ : RF := RatFunc.X

lemma rfQ_ne_zero : rfQ ≠ 0 := by
  intro h
  have : (Polynomial.X : Polynomial ℚ) = 0 := by
    apply IsFractionRing.injective (Polynomial ℚ) RF
    simpa [rfQ, RatFunc.algebraMap_X] using h
  exact Polynomial.X_ne_zero this

lemma poly_one_sub_C_mul_X_pow_ne_zero (c : ℚ) (hc : c ≠ 1) (k : ℕ) :
    (1 : Polynomial ℚ) - Polynomial.C c * Polynomial.X ^ k ≠ 0 := by
  intro h
  have hev := congr_arg (Polynomial.eval 1) h
  simp at hev
  exact hc (sub_eq_zero.mp hev).symm

lemma rf_one_sub_zpow_ne_zero (k : ℤ) (hk : k ≠ 0) : (1 : RF) - rfQ ^ k ≠ 0 := by
  intro h
  have h1 : rfQ ^ k = 1 := (sub_eq_zero.mp h).symm
  cases k with
  | ofNat n =>
    have hn : n ≠ 0 := by simpa using hk
    have hp : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      simpa [rfQ, RatFunc.algebraMap_X] using h1
    have hd := congr_arg Polynomial.natDegree hp
    simp at hd
    exact hn hd
  | negSucc n =>
    have h2 : rfQ ^ (n + 1) = 1 := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast, inv_eq_one] at h1
      exact h1
    have hp : (Polynomial.X : Polynomial ℚ) ^ (n + 1) = 1 := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      simpa [rfQ, RatFunc.algebraMap_X] using h2
    have hd := congr_arg Polynomial.natDegree hp
    simp at hd

lemma rf_one_sub_C_mul_zpow_ne_zero (c : ℚ) (hc : c ≠ 1) (k : ℤ) :
    (1 : RF) - RatFunc.C c * rfQ ^ k ≠ 0 := by
  intro h
  cases k with
  | ofNat n =>
    have hp : (1 : Polynomial ℚ) - Polynomial.C c * Polynomial.X ^ n = 0 := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      simpa [rfQ, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
    exact poly_one_sub_C_mul_X_pow_ne_zero c hc n hp
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast] at h
    have hmul : rfQ ^ (n + 1) * (1 - RatFunc.C c * (rfQ ^ (n + 1))⁻¹) = 0 := by
      rw [h, mul_zero]
    have hsimp : rfQ ^ (n + 1) - RatFunc.C c = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (rfQ ^ (n + 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ rfQ_ne_zero), mul_one] at hmul
      exact hmul
    have hp : (Polynomial.X : Polynomial ℚ) ^ (n + 1) - Polynomial.C c = 0 := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      simpa [rfQ, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hsimp
    have hev := congr_arg (Polynomial.eval 1) hp
    simp at hev
    exact hc (sub_eq_zero.mp hev).symm

lemma rf_zpow_inj : Function.Injective (fun n : ℕ => rfQ ^ (-(4 * (n : ℤ)))) := by
  intro m n h
  by_contra hne
  have h1 : rfQ ^ (4 * (n : ℤ) - 4 * (m : ℤ)) = 1 := by
    have hmul : rfQ ^ (4 * (n : ℤ)) * rfQ ^ (-(4 * (m : ℤ))) =
        rfQ ^ (4 * (n : ℤ)) * rfQ ^ (-(4 * (n : ℤ))) := congr_arg (rfQ ^ (4 * (n : ℤ)) * ·) h
    rw [← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero, add_neg_cancel, zpow_zero] at hmul
    simpa [sub_eq_add_neg] using hmul
  have hne0 : (4 * (n : ℤ) - 4 * (m : ℤ)) ≠ 0 := by omega
  exact rf_one_sub_zpow_ne_zero _ hne0 (sub_eq_zero.mpr h1.symm)

lemma poly_eq_zero_of_infinite_roots {K : Type*} [Field K] (P : Polynomial K)
    (f : ℕ → K) (hf : Function.Injective f) (N : ℕ) (hroot : ∀ n ≥ N, P.eval (f n) = 0) :
    P = 0 := by
  classical
  by_contra hP
  have hcard : (Finset.image f (Finset.Ico N (N + P.natDegree + 1))).card ≤ P.roots.card := by
    calc (Finset.image f (Finset.Ico N (N + P.natDegree + 1))).card
        ≤ (P.roots.toFinset).card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
          exact hroot n (Finset.mem_Ico.mp hn).1
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  rw [Finset.card_image_of_injective _ hf, Nat.card_Ico] at hcard
  have hdeg := Polynomial.card_roots' P
  omega

-- Specialization 2A: For odd m = 2*r + 1 (so p = 4*r + 3),
-- the parametric sum at c = q^p vanishes identically in RatFunc ℚ.
set_option maxHeartbeats 800000 in
theorem gr_odd_zero (r : ℕ) :
    ∑ k ∈ Finset.range (2 * r + 2),
      (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
      (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
        qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k) /
      (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
        qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k * qPoch (rfQ ^ 2) (rfQ ^ 2) k) *
      rfQ ^ (k * k + k) = 0 := by
  set m : ℕ := 2 * r + 1
  set Q : RF := rfQ ^ 2
  set a : RF := rfQ
  set b : RF := rfQ ^ (4 * r + 4)
  have hQ : Q ≠ 0 := pow_ne_zero 2 rfQ_ne_zero
  have hb : b ≠ 0 := pow_ne_zero _ rfQ_ne_zero
  have ha : 1 - a ≠ 0 := by simpa [a] using rf_one_sub_zpow_ne_zero 1 (by omega)
  have hQb : Q / b = rfQ ^ (-(4 * (r : ℤ) + 2)) := by
    simp only [Q, b]
    rw [← zpow_natCast rfQ 2, ← zpow_natCast rfQ (4 * r + 4), ← zpow_sub₀ rfQ_ne_zero]
    have : ((2 : ℕ) : ℤ) - ((4 * r + 4 : ℕ) : ℤ) = -(4 * (r : ℤ) + 2) := by push_cast; ring
    rw [this]
  have haQ2b : a * Q ^ 2 / b = rfQ ^ (1 - 4 * (r : ℤ)) := by
    simp only [a, Q, b]
    rw [← pow_mul, ← pow_succ', ← zpow_natCast rfQ (2 * 2 + 1),
      ← zpow_natCast rfQ (4 * r + 4), ← zpow_sub₀ rfQ_ne_zero]
    congr 1; push_cast; ring
  have habQ : a * b * Q = rfQ ^ (4 * r + 7) := by
    simp only [a, Q, b]; ring
  have hQ2 : Q ^ 2 = rfQ ^ 4 := by simp only [Q]; ring
  -- Define polynomials in RF[d] for cleared-denominator equality
  let D1 : Polynomial RF := ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rfQ ^ (2 * j + 3)))
  let D2 : Polynomial RF := ∏ j ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C (rfQ ^ (4 * j + 3)))
  -- For each k <= m, define polynomial term_poly k in RF[d]
  let termPoly (k : ℕ) : Polynomial RF :=
    Polynomial.C (
      (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
      (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
        qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k) /
      (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
        qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k) *
      rfQ ^ (k * k + 2 * k)) *
    (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (rfQ ^ (4 * j)))) *
    (∏ j ∈ Finset.Ico k m, (Polynomial.X - Polynomial.C (rfQ ^ (2 * j + 3)))) *
    D2
  let lhsPoly : Polynomial RF :=
    (∑ k ∈ Finset.range (m + 1), termPoly k) *
      Polynomial.C (qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1))
  let rhsPoly : Polynomial RF :=
    D1 *
      (∏ j ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C (rfQ ^ (1 - 4 * (r : ℤ) + 4 * (j : ℤ))))) *
      Polynomial.C (qPoch (rfQ ^ 3) (rfQ ^ 4) (r + 1))
  -- Show lhsPoly.eval (rfQ ^ (-4*n)) = rhsPoly.eval (rfQ ^ (-4*n)) for all n >= m
  have hagree : ∀ n ≥ m, (lhsPoly - rhsPoly).eval (rfQ ^ (-(4 * (n : ℤ)))) = 0 := by
    intro n hn
    set d : RF := rfQ ^ (-(4 * (n : ℤ)))
    have hd : d ≠ 0 := zpow_ne_zero _ rfQ_ne_zero
    have hd_inv : d⁻¹ = rfQ ^ (4 * n) := by
      simp only [d, ← zpow_neg, neg_neg]
      rw [show (4 * (n : ℤ)) = ((4 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    have hgr := gr_sum_eq a b Q n hQ hb ha
      (fun j _ => by
        rw [hQ2, ← pow_mul, ← pow_add, ← zpow_natCast]
        exact rf_one_sub_zpow_ne_zero _ (by positivity))
      (fun j _ => by
        rw [haQ2b, hQ2, ← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
        exact rf_one_sub_zpow_ne_zero _ (by omega))
      (fun j _ => by
        rw [habQ, hQ2, ← pow_mul, ← pow_add, ← zpow_natCast]
        exact rf_one_sub_zpow_ne_zero _ (by positivity))
      (fun l _ j _ => by
        simp only [a, Q]
        have : rfQ * (rfQ ^ 2) ^ (2 * l + 1) * (rfQ ^ 2) ^ j = rfQ ^ ((1 + 2 * (2 * l + 1) + 2 * j : ℕ) : ℤ) := by
          rw [zpow_natCast, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
        rw [this]
        exact rf_one_sub_zpow_ne_zero _ (by positivity))
    -- Truncate gr_sum_eq at k = m since (Q/b; Q)_k = 0 for k > m
    have htrunc : ∑ k ∈ Finset.range (n + 1), grTerm a b Q n k =
        ∑ k ∈ Finset.range (m + 1), grTerm a b Q n k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hkm
      have hkgt : m < k := by
        rw [Finset.mem_range] at hk hkm; omega
      have h0 : qPoch (Q / b) Q k = 0 := by
        rw [hQb]
        apply qPoch_eq_zero_of_exists
        refine ⟨m, hkgt, ?_⟩
        simp only [Q]
        rw [← pow_mul, ← zpow_natCast rfQ (2 * m), ← zpow_add₀ rfQ_ne_zero]
        have : -(4 * (r : ℤ) + 2) + (2 * m : ℕ) = 0 := by simp only [m]; push_cast; ring
        rw [this, zpow_zero, sub_self]
      simp [grTerm, h0]
    rw [htrunc] at hgr
    -- Simplify the RHS ratio using qPoch_two_mul
    have hrhs_split : qPoch (a * Q) Q (2 * n) =
        qPoch (rfQ ^ 3) (rfQ ^ 4) n * qPoch (rfQ ^ 5) (rfQ ^ 4) n := by
      rw [qPoch_two_mul]
      simp only [a, Q]; congr 2 <;> ring
    have hr1 : r + 1 ≤ n := by omega
    have hsplit1 : qPoch (rfQ ^ 3) (rfQ ^ 4) n =
        qPoch (rfQ ^ 3) (rfQ ^ 4) (r + 1) * qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) (n - (r + 1)) := by
      have := qPoch_add (rfQ ^ 3) (rfQ ^ 4) (r + 1) (n - (r + 1))
      rw [Nat.add_sub_of_le hr1] at this
      rw [this]; congr 2; rw [← pow_mul, ← pow_add]; congr 1; ring
    have hsplit2 : qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) n =
        qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) (n - (r + 1)) *
          qPoch (rfQ ^ (4 * n + 3)) (rfQ ^ 4) (r + 1) := by
      have := qPoch_add (rfQ ^ (4 * r + 7)) (rfQ ^ 4) (n - (r + 1)) (r + 1)
      rw [Nat.sub_add_cancel hr1] at this
      rw [this]; congr 2
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hsplit3 : qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) n =
        qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) *
          qPoch (rfQ ^ 5) (rfQ ^ 4) (n - (r + 1)) := by
      have := qPoch_add (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) (n - (r + 1))
      rw [Nat.add_sub_of_le hr1] at this
      rw [this]; congr 2
      rw [← pow_mul, ← zpow_natCast rfQ (4 * (r + 1)), ← zpow_add₀ rfQ_ne_zero]
      have : (1 - 4 * (r : ℤ)) + (4 * (r + 1) : ℕ) = (5 : ℕ) := by push_cast; ring
      rw [this, zpow_natCast]
    have hsplit4 : qPoch (rfQ ^ 5) (rfQ ^ 4) n =
        qPoch (rfQ ^ 5) (rfQ ^ 4) (n - (r + 1)) *
          qPoch (rfQ ^ (4 * (n : ℤ) + 1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) := by
      have := qPoch_add (rfQ ^ 5) (rfQ ^ 4) (n - (r + 1)) (r + 1)
      rw [Nat.sub_add_cancel hr1] at this
      rw [this]; congr 2
      rw [← pow_mul, ← pow_add, ← zpow_natCast]
      congr 1; omega
    have hne_c1 : qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) (n - (r + 1)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro j _
      rw [← pow_mul, ← pow_add, ← zpow_natCast]
      exact rf_one_sub_zpow_ne_zero _ (by positivity)
    have hne_c2 : qPoch (rfQ ^ 5) (rfQ ^ 4) (n - (r + 1)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro j _
      rw [← pow_mul, ← pow_add, ← zpow_natCast]
      exact rf_one_sub_zpow_ne_zero _ (by positivity)
    rw [haQ2b, habQ, hQ2, hrhs_split, hsplit1, hsplit2, hsplit3, hsplit4] at hgr
    have hgr_simp : (∑ k ∈ Finset.range (m + 1), grTerm a b Q n k) *
        qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) *
        qPoch (rfQ ^ (4 * n + 3)) (rfQ ^ 4) (r + 1) =
        qPoch (rfQ ^ 3) (rfQ ^ 4) (r + 1) *
        qPoch (rfQ ^ (4 * (n : ℤ) + 1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) := by
      apply mul_right_cancel₀ (mul_ne_zero hne_c1 hne_c2)
      linear_combination hgr
    -- Relate D1, D2, termPoly, rhsPoly evaluated at d = rfQ^(-4n)
    have hD2_eval : D2.eval d = d ^ (r + 1) * qPoch (rfQ ^ (4 * n + 3)) (rfQ ^ 4) (r + 1) := by
      simp only [D2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        qPoch]
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_sub, mul_one, ← pow_mul, ← pow_add]
      have : d * rfQ ^ (4 * n + 3 + 4 * j) = rfQ ^ (4 * j + 3) := by
        simp only [d]
        rw [← zpow_natCast rfQ (4 * n + 3 + 4 * j), ← zpow_add₀ rfQ_ne_zero]
        have : -(4 * (n : ℤ)) + (4 * n + 3 + 4 * j : ℕ) = (4 * j + 3 : ℕ) := by push_cast; ring
        rw [this, zpow_natCast]
      rw [this]
    have hR_eval : (∏ j ∈ Finset.range (r + 1),
        (Polynomial.X - Polynomial.C (rfQ ^ (1 - 4 * (r : ℤ) + 4 * (j : ℤ))))).eval d =
        d ^ (r + 1) * qPoch (rfQ ^ (4 * (n : ℤ) + 1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) := by
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        qPoch]
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
      have : d * rfQ ^ (4 * (n : ℤ) + 1 - 4 * (r : ℤ) + ((4 * j : ℕ) : ℤ)) =
          rfQ ^ (1 - 4 * (r : ℤ) + 4 * (j : ℤ)) := by
        simp only [d]
        rw [← zpow_add₀ rfQ_ne_zero]
        congr 1; push_cast; ring
      rw [this]
    have hterm_eval : ∀ k ∈ Finset.range (m + 1),
        (termPoly k).eval d = D1.eval d * D2.eval d * grTerm a b Q n k := by
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hD1_split : D1.eval d =
          (∏ j ∈ Finset.range k, (d - rfQ ^ (2 * j + 3))) *
          (∏ j ∈ Finset.Ico k m, (d - rfQ ^ (2 * j + 3))) := by
        simp only [D1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.prod_range_mul_prod_Ico _ hkm]
      have hdk_prod : ∏ j ∈ Finset.range k, (d - rfQ ^ (2 * j + 3)) =
          d ^ k * qPoch (a * Q ^ (2 * n + 1)) Q k := by
        simp only [qPoch, a, Q]
        rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [mul_sub, mul_one, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
        have : d * rfQ ^ (2 * (2 * n + 1) + 1 + 2 * j) = rfQ ^ (2 * j + 3) := by
          simp only [d]
          rw [← zpow_natCast rfQ (2 * (2 * n + 1) + 1 + 2 * j), ← zpow_add₀ rfQ_ne_zero]
          have : -(4 * (n : ℤ)) + (2 * (2 * n + 1) + 1 + 2 * j : ℕ) = (2 * j + 3 : ℕ) := by
            push_cast; ring
          rw [this, zpow_natCast]
        rw [this]
      have hqPoch_ne : qPoch (a * Q ^ (2 * n + 1)) Q k ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr; intro j _
        simp only [a, Q]
        have : rfQ * (rfQ ^ 2) ^ (2 * n + 1) * (rfQ ^ 2) ^ j = rfQ ^ ((1 + 2 * (2 * n + 1) + 2 * j : ℕ) : ℤ) := by
          rw [zpow_natCast, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
        rw [this]
        exact rf_one_sub_zpow_ne_zero _ (by positivity)
      have hq_exp : rfQ ^ (k * k + 2 * k) =
          a ^ k * Q ^ (2 * n * k + k * (k + 1) / 2) * d ^ k := by
        simp only [a, Q, d]
        rw [← pow_mul, ← pow_add, ← zpow_natCast (rfQ ^ (-(4 * (n : ℤ)))) k, ← zpow_mul,
          ← zpow_natCast rfQ (k + 2 * (2 * n * k + k * (k + 1) / 2)), ← zpow_add₀ rfQ_ne_zero]
        have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have hlin : k + 2 * (2 * n * k + k * (k + 1) / 2) = 4 * n * k + (k * k + 2 * k) := by
          have : 2 * (2 * n * k + k * (k + 1) / 2) = 4 * n * k + 2 * (k * (k + 1) / 2) := by ring
          have : k * (k + 1) = k * k + k := by ring
          omega
        have : ((k + 2 * (2 * n * k + k * (k + 1) / 2) : ℕ) : ℤ) + -(4 * (n : ℤ)) * (k : ℤ) =
            (k * k + 2 * k : ℕ) := by
          rw [hlin]; push_cast; ring
        rw [this, zpow_natCast]
      have hqpoch_d : ∏ j ∈ Finset.range k, (1 - d * rfQ ^ (4 * j)) =
          qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k := by
        simp only [qPoch, Q, d]
        apply Finset.prod_congr rfl; intro j _
        rw [← pow_mul, ← pow_mul, show 2 * (2 * j) = 4 * j by ring,
          ← zpow_natCast rfQ 2, ← zpow_mul]
        congr 2; congr 1; push_cast; ring
      simp only [termPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
      rw [hqpoch_d, hD1_split, hdk_prod, hq_exp]
      simp only [grTerm]
      rw [hQb, haQ2b, habQ, hQ2]
      simp only [a, b, Q]
      have h3k : (rfQ ^ 2) ^ (3 * k) = rfQ ^ (6 * k) := by rw [← pow_mul]; ring
      have h6k1 : rfQ * (rfQ ^ 2) ^ (3 * k) = rfQ ^ (6 * k + 1) := by rw [h3k]; ring
      rw [h6k1]
      simp only [div_eq_mul_inv, mul_inv]
      have hc : qPoch (rfQ * (rfQ ^ 2) ^ (2 * n + 1)) (rfQ ^ 2) k *
          (qPoch (rfQ * (rfQ ^ 2) ^ (2 * n + 1)) (rfQ ^ 2) k)⁻¹ = 1 := mul_inv_cancel₀ hqPoch_ne
      set T0 := (1 - rfQ ^ (6 * k + 1)) * (1 - rfQ)⁻¹ *
        (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
          qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k *
          qPoch ((rfQ ^ 2) ^ (-(2 * (n : ℤ)))) (rfQ ^ 4) k) *
        (qPoch (rfQ ^ 4) (rfQ ^ 4) k)⁻¹ * (qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k)⁻¹ *
        (qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k)⁻¹ *
        rfQ ^ k * (rfQ ^ 2) ^ (2 * n * k + k * (k + 1) / 2) * d ^ k *
        (∏ j ∈ Finset.Ico k m, (d - rfQ ^ (2 * j + 3))) * D2.eval d
      have hT0 : T0 = T0 * (qPoch (rfQ * (rfQ ^ 2) ^ (2 * n + 1)) (rfQ ^ 2) k *
          (qPoch (rfQ * (rfQ ^ 2) ^ (2 * n + 1)) (rfQ ^ 2) k)⁻¹) := by rw [hc, mul_one]
      linear_combination hT0
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [lhsPoly, rhsPoly, Polynomial.eval_mul, Polynomial.eval_finset_sum,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.mul_sum, hD2_eval, hR_eval]
    linear_combination D1.eval d * d ^ (r + 1) * hgr_simp
  have hpoly_zero : lhsPoly - rhsPoly = 0 :=
    poly_eq_zero_of_infinite_roots _ _ rf_zpow_inj m hagree
  have hev_q := congr_arg (Polynomial.eval rfQ) hpoly_zero
  rw [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev_q
  -- Evaluate rhsPoly at d = rfQ: it is 0 because j = r gives rfQ - rfQ ^ 1 = 0!
  have hrhs_zero : rhsPoly.eval rfQ = 0 := by
    simp only [rhsPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have h0 : ∏ j ∈ Finset.range (r + 1), (rfQ - rfQ ^ (1 - 4 * (r : ℤ) + 4 * (j : ℤ))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self r))
      have : 1 - 4 * (r : ℤ) + 4 * (r : ℤ) = 1 := by ring
      rw [this, zpow_one, sub_self]
    rw [h0, mul_zero, zero_mul]
  rw [hrhs_zero] at hev_q
  -- Evaluate lhsPoly at d = rfQ and cancel nonzero factors
  have hD1_q_ne : D1.eval rfQ ≠ 0 := by
    simp only [D1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr; intro j _
    have : rfQ - rfQ ^ (2 * j + 3) = rfQ * (1 - rfQ ^ ((2 * j + 2 : ℕ) : ℤ)) := by
      rw [zpow_natCast]; ring
    rw [this]
    exact mul_ne_zero rfQ_ne_zero (rf_one_sub_zpow_ne_zero _ (by positivity))
  have hD2_q_ne : D2.eval rfQ ≠ 0 := by
    simp only [D2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr; intro j _
    have : rfQ - rfQ ^ (4 * j + 3) = rfQ * (1 - rfQ ^ ((4 * j + 2 : ℕ) : ℤ)) := by
      rw [zpow_natCast]; ring
    rw [this]
    exact mul_ne_zero rfQ_ne_zero (rf_one_sub_zpow_ne_zero _ (by positivity))
  have hqp_ne : qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) (r + 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro j _
    rw [← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
    exact rf_one_sub_zpow_ne_zero _ (by omega)
  have hsum_eq : (∑ k ∈ Finset.range (m + 1), (termPoly k).eval rfQ) =
      D1.eval rfQ * D2.eval rfQ *
      (∑ k ∈ Finset.range (2 * r + 2),
        (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
        (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
          qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k) /
        (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
          qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k * qPoch (rfQ ^ 2) (rfQ ^ 2) k) *
        rfQ ^ (k * k + k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    have hD1_split : D1.eval rfQ =
        (∏ j ∈ Finset.range k, (rfQ - rfQ ^ (2 * j + 3))) *
        (∏ j ∈ Finset.Ico k m, (rfQ - rfQ ^ (2 * j + 3))) := by
      simp only [D1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.prod_range_mul_prod_Ico _ hkm]
    have hdk_prod : ∏ j ∈ Finset.range k, (rfQ - rfQ ^ (2 * j + 3)) =
        rfQ ^ k * qPoch (rfQ ^ 2) (rfQ ^ 2) k := by
      simp only [qPoch]
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← pow_mul]; ring
    have hq2_ne : qPoch (rfQ ^ 2) (rfQ ^ 2) k ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro j _
      rw [← pow_mul, ← pow_add, ← zpow_natCast]
      exact rf_one_sub_zpow_ne_zero _ (by positivity)
    have hq_d : ∏ j ∈ Finset.range k, (1 - rfQ * rfQ ^ (4 * j)) =
        qPoch rfQ (rfQ ^ 4) k := by
      simp only [qPoch]
      apply Finset.prod_congr rfl; intro j _; rw [← pow_mul]
    have hpow_k : rfQ ^ (k * k + 2 * k) = rfQ ^ (k * k + k) * rfQ ^ k := by
      rw [← pow_add]; congr 1; ring
    simp only [termPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
    rw [hq_d, hD1_split, hdk_prod, hpow_k]
    set A : RF := (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
      (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
        qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k) /
      (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
        qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k)
    have hsplit_div : (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
        (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
          qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k) /
        (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
          qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k * qPoch (rfQ ^ 2) (rfQ ^ 2) k) =
        A * qPoch rfQ (rfQ ^ 4) k / qPoch (rfQ ^ 2) (rfQ ^ 2) k := by
      simp only [A, div_eq_mul_inv, mul_inv]; ring
    rw [hsplit_div]
    calc A * (rfQ ^ (k * k + k) * rfQ ^ k) * qPoch rfQ (rfQ ^ 4) k *
          (∏ j ∈ Finset.Ico k m, (rfQ - rfQ ^ (2 * j + 3))) * D2.eval rfQ
        = rfQ ^ k * (∏ j ∈ Finset.Ico k m, (rfQ - rfQ ^ (2 * j + 3))) *
          D2.eval rfQ * (A * qPoch rfQ (rfQ ^ 4) k) * rfQ ^ (k * k + k) := by ring
      _ = rfQ ^ k * (∏ j ∈ Finset.Ico k m, (rfQ - rfQ ^ (2 * j + 3))) *
          D2.eval rfQ * (qPoch (rfQ ^ 2) (rfQ ^ 2) k * (A * qPoch rfQ (rfQ ^ 4) k / qPoch (rfQ ^ 2) (rfQ ^ 2) k)) *
          rfQ ^ (k * k + k) := by rw [mul_div_cancel₀ _ hq2_ne]
      _ = _ := by ring
  simp only [lhsPoly, Polynomial.eval_mul, Polynomial.eval_finset_sum, Polynomial.eval_C] at hev_q
  rw [hsum_eq] at hev_q
  have hfac_ne : D1.eval rfQ * D2.eval rfQ ≠ 0 := mul_ne_zero hD1_q_ne hD2_q_ne
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hev_q).resolve_right hqp_ne)).resolve_left hfac_ne

-- Specialization 2B: For any m >= 1, rational c > 1, and any d in RatFunc ℚ
-- such that (q^(3 - 2*m) / d; q^2)_m != 0 and d != 0,
-- the sum with a = q^(-2*m) = q^(1 - p) vanishes identically.
set_option maxHeartbeats 800000 in
theorem gr_a_term_zero (m : ℕ) (hm : 1 ≤ m) (c : ℚ) (hc : 1 < c) (d : RF) (hd : d ≠ 0)
    (hden : ∀ j < m, 1 - rfQ ^ (2 - 2 * (m : ℤ)) / d * (rfQ ^ 2) ^ j ≠ 0) :
    ∑ k ∈ Finset.range (m + 1),
      (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) / (1 - rfQ ^ (-(2 * (m : ℤ)))) *
      (qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k * qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k *
        qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k * qPoch d (rfQ ^ 4) k) /
      (qPoch (rfQ ^ 4) (rfQ ^ 4) k *
        qPoch (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
        qPoch (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
        qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / d) (rfQ ^ 2) k) *
      (rfQ ^ (-(2 * (m : ℤ))) / d) ^ k * rfQ ^ (k * (k + 1)) = 0 := by
  set Q : RF := rfQ ^ 2
  set b : RF := RatFunc.C c * rfQ
  have hQ : Q ≠ 0 := pow_ne_zero 2 rfQ_ne_zero
  have hc_ne0 : c ≠ 0 := by linarith
  have hc_ne1 : c ≠ 1 := by linarith
  have hcinv_ne1 : c⁻¹ ≠ 1 := by
    intro h; exact hc_ne1 (inv_eq_one.mp h)
  have hb : b ≠ 0 := mul_ne_zero (by simpa using hc_ne0) rfQ_ne_zero
  have hQb : Q / b = RatFunc.C c⁻¹ * rfQ := by
    simp only [Q, b, map_inv₀]
    field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
  -- Step 1: For any fixed n >= m, prove gr_sum_eq at a = rfQ ^ (-2*m)
  -- by clearing denominators in a and evaluating at a_0 = C r for all r > c!
  have hgr_at_n : ∀ n ≥ m,
      ∑ k ∈ Finset.range (m + 1), grTerm (rfQ ^ (-(2 * (m : ℤ)))) b Q n k = 0 := by
    intro n hn
    -- Define polynomials in RF[a] for gr_sum_eq at fixed n, b, Q
    let Da (k : ℕ) : Polynomial RF :=
      (1 - Polynomial.X) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (Q ^ 2 / b * (Q ^ 2) ^ j))) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (b * Q * (Q ^ 2) ^ j))) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (Q ^ (2 * n + 1) * Q ^ j)))
    let Dtot : Polynomial RF := Da n
    let termA (k : ℕ) : Polynomial RF :=
      Polynomial.C (
        qPoch b Q k * qPoch (Q / b) Q k * qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k /
        qPoch (Q ^ 2) (Q ^ 2) k * Q ^ (2 * n * k + k * (k + 1) / 2)) *
      (1 - Polynomial.X * Polynomial.C (Q ^ (3 * k))) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (Q ^ j))) *
      Polynomial.X ^ k *
      (∏ j ∈ Finset.Ico k n, (1 - Polynomial.X * Polynomial.C (Q ^ 2 / b * (Q ^ 2) ^ j))) *
      (∏ j ∈ Finset.Ico k n, (1 - Polynomial.X * Polynomial.C (b * Q * (Q ^ 2) ^ j))) *
      (∏ j ∈ Finset.Ico k n, (1 - Polynomial.X * Polynomial.C (Q ^ (2 * n + 1) * Q ^ j)))
    let lhsA : Polynomial RF := ∑ k ∈ Finset.range (n + 1), termA k
    let rhsA : Polynomial RF :=
      (1 - Polynomial.X) *
      (∏ j ∈ Finset.range n, (1 - Polynomial.X * Polynomial.C (Q ^ (2 * n + 1) * Q ^ j))) *
      (∏ j ∈ Finset.range (2 * n), (1 - Polynomial.X * Polynomial.C (Q * Q ^ j)))
    -- Agree at a_0 = C (c + l + 1) for all l : ℕ
    have hagreeA : ∀ l : ℕ, (lhsA - rhsA).eval (RatFunc.C (c + l + 1)) = 0 := by
      intro l
      set r0 : ℚ := c + l + 1
      have hl : (0 : ℚ) ≤ l := Nat.cast_nonneg l
      have hr0_gt : 1 < r0 := by linarith
      have hr0_gt_c : c < r0 := by linarith
      have hr0_ne1 : r0 ≠ 1 := by linarith
      have hr0c_ne1 : r0 * c ≠ 1 := by nlinarith
      have hr0divc_ne1 : r0 / c ≠ 1 := by
        intro h; have : r0 = c := (div_eq_one_iff_eq hc_ne0).mp h; linarith
      set a0 : RF := RatFunc.C r0
      have ha0 : 1 - a0 ≠ 0 := by
        simpa [a0] using rf_one_sub_C_mul_zpow_ne_zero r0 hr0_ne1 0
      have hQ2_ne : ∀ j ≤ n, 1 - Q ^ 2 * (Q ^ 2) ^ j ≠ 0 := fun j _ => by
        simp only [Q]; rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast]
        exact rf_one_sub_zpow_ne_zero _ (by positivity)
      have hab1_ne : ∀ j ≤ n, 1 - a0 * Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0 := fun j _ => by
        have : a0 * Q ^ 2 / b * (Q ^ 2) ^ j = RatFunc.C (r0 / c) * rfQ ^ ((4 * j + 3 : ℕ) : ℤ) := by
          simp only [a0, Q, b, map_div₀, zpow_natCast]
          field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]; ring
        rw [this]
        exact rf_one_sub_C_mul_zpow_ne_zero (r0 / c) hr0divc_ne1 _
      have hab2_ne : ∀ j ≤ n, 1 - a0 * b * Q * (Q ^ 2) ^ j ≠ 0 := fun j _ => by
        have : a0 * b * Q * (Q ^ 2) ^ j = RatFunc.C (r0 * c) * rfQ ^ ((4 * j + 3 : ℕ) : ℤ) := by
          simp only [a0, Q, b, map_mul, zpow_natCast]; ring
        rw [this]
        exact rf_one_sub_C_mul_zpow_ne_zero (r0 * c) hr0c_ne1 _
      have han_ne : ∀ l' < n, ∀ j ≤ l' + 2, 1 - a0 * Q ^ (2 * l' + 1) * Q ^ j ≠ 0 := fun l' _ j _ => by
        have : a0 * Q ^ (2 * l' + 1) * Q ^ j = RatFunc.C r0 * rfQ ^ ((2 * (2 * l' + 1) + 2 * j : ℕ) : ℤ) := by
          simp only [a0, Q, zpow_natCast]; rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
        rw [this]
        exact rf_one_sub_C_mul_zpow_ne_zero r0 hr0_ne1 _
      have hgr0 := gr_sum_eq a0 b Q n hQ hb ha0 hQ2_ne hab1_ne hab2_ne han_ne
      have hterm_ev : ∀ k ∈ Finset.range (n + 1),
          (termA k).eval a0 = Dtot.eval a0 * grTerm a0 b Q n k := by
        intro k hk
        have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have hp1 : ∏ j ∈ Finset.range n, (1 - a0 * (Q ^ 2 / b * (Q ^ 2) ^ j)) =
            qPoch (a0 * Q ^ 2 / b) (Q ^ 2) k *
            ∏ j ∈ Finset.Ico k n, (1 - a0 * (Q ^ 2 / b * (Q ^ 2) ^ j)) := by
          rw [← Finset.prod_range_mul_prod_Ico _ hkn]
          congr 1; apply Finset.prod_congr rfl; intro j _; ring
        have hp2 : ∏ j ∈ Finset.range n, (1 - a0 * (b * Q * (Q ^ 2) ^ j)) =
            qPoch (a0 * b * Q) (Q ^ 2) k *
            ∏ j ∈ Finset.Ico k n, (1 - a0 * (b * Q * (Q ^ 2) ^ j)) := by
          rw [← Finset.prod_range_mul_prod_Ico _ hkn]
          congr 1; apply Finset.prod_congr rfl; intro j _; ring
        have hp3 : ∏ j ∈ Finset.range n, (1 - a0 * (Q ^ (2 * n + 1) * Q ^ j)) =
            qPoch (a0 * Q ^ (2 * n + 1)) Q k *
            ∏ j ∈ Finset.Ico k n, (1 - a0 * (Q ^ (2 * n + 1) * Q ^ j)) := by
          rw [← Finset.prod_range_mul_prod_Ico _ hkn]
          congr 1; apply Finset.prod_congr rfl; intro j _; ring
        have hne1 : qPoch (a0 * Q ^ 2 / b) (Q ^ 2) k ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => hab1_ne j (by have := Finset.mem_range.mp hj; omega)
        have hne2 : qPoch (a0 * b * Q) (Q ^ 2) k ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => hab2_ne j (by have := Finset.mem_range.mp hj; omega)
        have hne3 : qPoch (a0 * Q ^ (2 * n + 1)) Q k ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr; intro j _
          have : a0 * Q ^ (2 * n + 1) * Q ^ j = RatFunc.C r0 * rfQ ^ ((2 * (2 * n + 1) + 2 * j : ℕ) : ℤ) := by
            simp only [a0, Q, zpow_natCast]; rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
          rw [this]; exact rf_one_sub_C_mul_zpow_ne_zero r0 hr0_ne1 _
        simp only [termA, Dtot, Da, grTerm, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_pow]
        rw [hp1, hp2, hp3]
        have hqpa : ∏ j ∈ Finset.range k, (1 - a0 * Q ^ j) = qPoch a0 Q k := rfl
        rw [hqpa]
        simp only [div_eq_mul_inv, mul_inv]
        have hc0 : (1 - a0) * (1 - a0)⁻¹ = 1 := mul_inv_cancel₀ ha0
        have hc1 : qPoch (a0 * Q ^ 2 * b⁻¹) (Q ^ 2) k * (qPoch (a0 * Q ^ 2 * b⁻¹) (Q ^ 2) k)⁻¹ = 1 := by
          simpa only [div_eq_mul_inv] using mul_inv_cancel₀ hne1
        have hc2 : qPoch (a0 * b * Q) (Q ^ 2) k * (qPoch (a0 * b * Q) (Q ^ 2) k)⁻¹ = 1 := mul_inv_cancel₀ hne2
        have hc3 : qPoch (a0 * Q ^ (2 * n + 1)) Q k * (qPoch (a0 * Q ^ (2 * n + 1)) Q k)⁻¹ = 1 := mul_inv_cancel₀ hne3
        set N0 : RF := qPoch b Q k * qPoch (Q * b⁻¹) Q k * qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k *
          (qPoch (Q ^ 2) (Q ^ 2) k)⁻¹ * Q ^ (2 * n * k + k * (k + 1) / 2) * (1 - a0 * Q ^ (3 * k)) *
          qPoch a0 Q k * a0 ^ k *
          (∏ j ∈ Finset.Ico k n, (1 - a0 * (Q ^ 2 * b⁻¹ * (Q ^ 2) ^ j))) *
          (∏ j ∈ Finset.Ico k n, (1 - a0 * (b * Q * (Q ^ 2) ^ j))) *
          (∏ j ∈ Finset.Ico k n, (1 - a0 * (Q ^ (2 * n + 1) * Q ^ j)))
        set u0 := (1 - a0) * (1 - a0)⁻¹
        set u1 := qPoch (a0 * Q ^ 2 * b⁻¹) (Q ^ 2) k * (qPoch (a0 * Q ^ 2 * b⁻¹) (Q ^ 2) k)⁻¹
        set u2 := qPoch (a0 * b * Q) (Q ^ 2) k * (qPoch (a0 * b * Q) (Q ^ 2) k)⁻¹
        set u3 := qPoch (a0 * Q ^ (2 * n + 1)) Q k * (qPoch (a0 * Q ^ (2 * n + 1)) Q k)⁻¹
        have hgoal : N0 = N0 * u0 * u1 * u2 * u3 := by rw [hc0, hc1, hc2, hc3]; ring
        linear_combination hgoal
      rw [Polynomial.eval_sub, sub_eq_zero]
      simp only [lhsA, Polynomial.eval_finset_sum]
      rw [Finset.sum_congr rfl hterm_ev, ← Finset.mul_sum]
      simp only [Dtot, Da, rhsA, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
      have he1 : ∏ j ∈ Finset.range n, (1 - a0 * (Q ^ 2 / b * (Q ^ 2) ^ j)) =
          qPoch (a0 * Q ^ 2 / b) (Q ^ 2) n := by
        apply Finset.prod_congr rfl; intro j _; ring
      have he2 : ∏ j ∈ Finset.range n, (1 - a0 * (b * Q * (Q ^ 2) ^ j)) =
          qPoch (a0 * b * Q) (Q ^ 2) n := by
        apply Finset.prod_congr rfl; intro j _; ring
      have he3 : ∏ j ∈ Finset.range (2 * n), (1 - a0 * (Q * Q ^ j)) = qPoch (a0 * Q) Q (2 * n) := by
        apply Finset.prod_congr rfl; intro j _; ring
      rw [he1, he2, he3]
      linear_combination (1 - a0) * (∏ j ∈ Finset.range n, (1 - a0 * (Q ^ (2 * n + 1) * Q ^ j))) * hgr0
    have hpolyA_zero : lhsA - rhsA = 0 := by
      apply poly_eq_zero_of_infinite_roots _ (fun l : ℕ => RatFunc.C (c + l + 1)) _ 0 (fun l _ => hagreeA l)
      intro l1 l2 h
      have hp : (Polynomial.C (c + (l1 : ℚ) + 1) : Polynomial ℚ) = Polynomial.C (c + (l2 : ℚ) + 1) :=
        IsFractionRing.injective (Polynomial ℚ) RF (by simpa only [RatFunc.algebraMap_C] using h)
      have h' : c + (l1 : ℚ) + 1 = c + (l2 : ℚ) + 1 := Polynomial.C_injective hp
      exact_mod_cast (by linarith : (l1 : ℚ) = (l2 : ℚ))
    -- Evaluate at a_m = rfQ ^ (-2*m)
    set am : RF := rfQ ^ (-(2 * (m : ℤ)))
    have hev_am := congr_arg (Polynomial.eval am) hpolyA_zero
    rw [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev_am
    have hrhs_am : rhsA.eval am = 0 := by
      simp only [rhsA, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
      have h0 : ∏ j ∈ Finset.range (2 * n), (1 - am * (Q * Q ^ j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < 2 * n))
        simp only [am, Q]
        rw [← pow_succ', ← pow_mul, ← zpow_natCast rfQ (2 * (m - 1 + 1)), ← zpow_add₀ rfQ_ne_zero]
        have : -(2 * (m : ℤ)) + (2 * (m - 1 + 1) : ℕ) = 0 := by omega
        rw [this, zpow_zero, sub_self]
      rw [h0, mul_zero]
    rw [hrhs_am] at hev_am
    have hDtot_ne : Dtot.eval am ≠ 0 := by
      simp only [Dtot, Da, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact rf_one_sub_zpow_ne_zero _ (by omega)
      · apply Finset.prod_ne_zero_iff.mpr; intro j _
        have : am * (Q ^ 2 / b * (Q ^ 2) ^ j) = RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ) + 4 * (j : ℤ)) := by
          simp only [am, Q, b, map_inv₀]
          rw [← pow_mul, ← pow_mul, show 2 * 2 * j = 4 * j by ring]
          field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
          congr 1
          have h1 : rfQ ^ (-(2 * (m : ℤ))) * rfQ ^ (2 * 2) * rfQ ^ (4 * j) =
              rfQ ^ (-(2 * (m : ℤ)) + ((2 * 2 : ℕ) : ℤ) + ((4 * j : ℕ) : ℤ)) := by
            rw [← zpow_natCast rfQ (2 * 2), ← zpow_natCast rfQ (4 * j),
              ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
          have h2 : rfQ * rfQ ^ (3 - 2 * (m : ℤ) + 4 * (j : ℤ)) =
              rfQ ^ ((1 : ℤ) + (3 - 2 * (m : ℤ) + 4 * (j : ℤ))) := by
            conv_lhs => arg 1; rw [← zpow_one rfQ]
            rw [← zpow_add₀ rfQ_ne_zero]
          rw [h1, h2]; congr 1; push_cast; ring
        rw [this]; exact rf_one_sub_C_mul_zpow_ne_zero c⁻¹ hcinv_ne1 _
      · apply Finset.prod_ne_zero_iff.mpr; intro j _
        have : am * (b * Q * (Q ^ 2) ^ j) = RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ) + 4 * (j : ℤ)) := by
          simp only [am, Q, b]
          rw [← pow_mul, ← pow_mul, show 2 * (2 * j) = 4 * j by ring]
          have hre : rfQ ^ (-(2 * (m : ℤ))) * (RatFunc.C c * rfQ * rfQ ^ 2 * rfQ ^ (4 * j)) =
              RatFunc.C c * (rfQ ^ (-(2 * (m : ℤ))) * rfQ ^ (3 : ℤ) * rfQ ^ ((4 * j : ℕ) : ℤ)) := by
            rw [zpow_natCast, show rfQ ^ (3 : ℤ) = rfQ ^ (3 : ℕ) by norm_cast]; ring
          rw [hre, ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
          congr 2; push_cast; ring
        rw [this]; exact rf_one_sub_C_mul_zpow_ne_zero c hc_ne1 _
      · apply Finset.prod_ne_zero_iff.mpr; intro j _
        have : am * (Q ^ (2 * n + 1) * Q ^ j) = rfQ ^ (4 * (n : ℤ) + 2 - 2 * (m : ℤ) + 2 * (j : ℤ)) := by
          simp only [am, Q]
          rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast rfQ (2 * (2 * n + 1) + 2 * j),
            ← zpow_add₀ rfQ_ne_zero]
          congr 1; push_cast; ring
        rw [this]; exact rf_one_sub_zpow_ne_zero _ (by omega)
    have hterm_am : ∀ k ∈ Finset.range (n + 1),
        (termA k).eval am = Dtot.eval am * grTerm am b Q n k := by
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have ha_ne : 1 - am ≠ 0 := rf_one_sub_zpow_ne_zero _ (by omega)
      have hp1 : ∏ j ∈ Finset.range n, (1 - am * (Q ^ 2 / b * (Q ^ 2) ^ j)) =
          qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
          ∏ j ∈ Finset.Ico k n, (1 - am * (Q ^ 2 / b * (Q ^ 2) ^ j)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hkn]
        congr 1; apply Finset.prod_congr rfl; intro j _; ring
      have hp2 : ∏ j ∈ Finset.range n, (1 - am * (b * Q * (Q ^ 2) ^ j)) =
          qPoch (am * b * Q) (Q ^ 2) k *
          ∏ j ∈ Finset.Ico k n, (1 - am * (b * Q * (Q ^ 2) ^ j)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hkn]
        congr 1; apply Finset.prod_congr rfl; intro j _; ring
      have hp3 : ∏ j ∈ Finset.range n, (1 - am * (Q ^ (2 * n + 1) * Q ^ j)) =
          qPoch (am * Q ^ (2 * n + 1)) Q k *
          ∏ j ∈ Finset.Ico k n, (1 - am * (Q ^ (2 * n + 1) * Q ^ j)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hkn]
        congr 1; apply Finset.prod_congr rfl; intro j _; ring
      have hne1 : qPoch (am * Q ^ 2 / b) (Q ^ 2) k ≠ 0 := by
        intro h0; apply hDtot_ne
        simp only [Dtot, Da, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
        rw [hp1, h0, zero_mul, mul_zero, zero_mul, zero_mul]
      have hne2 : qPoch (am * b * Q) (Q ^ 2) k ≠ 0 := by
        intro h0; apply hDtot_ne
        simp only [Dtot, Da, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
        rw [hp2, h0, zero_mul, mul_zero, zero_mul]
      have hne3 : qPoch (am * Q ^ (2 * n + 1)) Q k ≠ 0 := by
        intro h0; apply hDtot_ne
        simp only [Dtot, Da, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
        rw [hp3, h0, zero_mul, mul_zero]
      simp only [termA, Dtot, Da, grTerm, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_pow]
      rw [hp1, hp2, hp3]
      have hqpa : ∏ j ∈ Finset.range k, (1 - am * Q ^ j) = qPoch am Q k := rfl
      rw [hqpa]
      simp only [div_eq_mul_inv, mul_inv]
      have hc0 : (1 - am) * (1 - am)⁻¹ = 1 := mul_inv_cancel₀ ha_ne
      have hc1 : qPoch (am * Q ^ 2 * b⁻¹) (Q ^ 2) k * (qPoch (am * Q ^ 2 * b⁻¹) (Q ^ 2) k)⁻¹ = 1 := by
        simpa only [div_eq_mul_inv] using mul_inv_cancel₀ hne1
      have hc2 : qPoch (am * b * Q) (Q ^ 2) k * (qPoch (am * b * Q) (Q ^ 2) k)⁻¹ = 1 := mul_inv_cancel₀ hne2
      have hc3 : qPoch (am * Q ^ (2 * n + 1)) Q k * (qPoch (am * Q ^ (2 * n + 1)) Q k)⁻¹ = 1 := mul_inv_cancel₀ hne3
      set N0 : RF := qPoch b Q k * qPoch (Q * b⁻¹) Q k * qPoch (Q ^ (-(2 * (n : ℤ)))) (Q ^ 2) k *
        (qPoch (Q ^ 2) (Q ^ 2) k)⁻¹ * Q ^ (2 * n * k + k * (k + 1) / 2) * (1 - am * Q ^ (3 * k)) *
        qPoch am Q k * am ^ k *
        (∏ j ∈ Finset.Ico k n, (1 - am * (Q ^ 2 * b⁻¹ * (Q ^ 2) ^ j))) *
        (∏ j ∈ Finset.Ico k n, (1 - am * (b * Q * (Q ^ 2) ^ j))) *
        (∏ j ∈ Finset.Ico k n, (1 - am * (Q ^ (2 * n + 1) * Q ^ j)))
      set u0 := (1 - am) * (1 - am)⁻¹
      set u1 := qPoch (am * Q ^ 2 * b⁻¹) (Q ^ 2) k * (qPoch (am * Q ^ 2 * b⁻¹) (Q ^ 2) k)⁻¹
      set u2 := qPoch (am * b * Q) (Q ^ 2) k * (qPoch (am * b * Q) (Q ^ 2) k)⁻¹
      set u3 := qPoch (am * Q ^ (2 * n + 1)) Q k * (qPoch (am * Q ^ (2 * n + 1)) Q k)⁻¹
      have hgoal : N0 = N0 * u0 * u1 * u2 * u3 := by rw [hc0, hc1, hc2, hc3]; ring
      linear_combination hgoal
    simp only [lhsA, Polynomial.eval_finset_sum] at hev_am
    rw [Finset.sum_congr rfl hterm_am, ← Finset.mul_sum] at hev_am
    have hsum0 := (mul_eq_zero.mp hev_am).resolve_left hDtot_ne
    have htrunc : ∑ k ∈ Finset.range (n + 1), grTerm am b Q n k =
        ∑ k ∈ Finset.range (m + 1), grTerm am b Q n k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hkm
      have hkgt : m < k := by rw [Finset.mem_range] at hk hkm; omega
      have h0 : qPoch am Q k = 0 := by
        apply qPoch_eq_zero_of_exists
        refine ⟨m, hkgt, ?_⟩
        simp only [am, Q]
        rw [← pow_mul, ← zpow_natCast rfQ (2 * m), ← zpow_add₀ rfQ_ne_zero]
        simp
      simp [grTerm, h0]
    rwa [htrunc] at hsum0
  -- Step 2: Now clear denominators in d to get a polynomial Hpoly in RF[d]
  -- that vanishes at d = rfQ^(-4n) for all n >= m, hence Hpoly = 0, then evaluate at d!
  set am : RF := rfQ ^ (-(2 * (m : ℤ)))
  have hba1 : am * Q ^ 2 / b = RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ)) := by
    simp only [am, Q, b, map_inv₀]
    field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
    rw [← zpow_natCast rfQ 3, ← zpow_add₀ rfQ_ne_zero]
    congr 1; push_cast; ring
  have hba2 : am * b * Q = RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ)) := by
    simp only [am, Q, b]
    have : rfQ ^ (-(2 * (m : ℤ))) * (RatFunc.C c * rfQ) * rfQ ^ 2 =
        RatFunc.C c * (rfQ ^ (-(2 * (m : ℤ))) * rfQ ^ (1 : ℤ) * rfQ ^ (2 : ℤ)) := by
      rw [zpow_one, zpow_two]; ring
    rw [this, ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
    congr 2; ring
  have hQ2 : Q ^ 2 = rfQ ^ 4 := by simp only [Q]; ring
  let Dd : Polynomial RF := ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ))))
  let termD (k : ℕ) : Polynomial RF :=
    Polynomial.C (
      (1 - am * Q ^ (3 * k)) / (1 - am) *
      (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k) /
      (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (am * b * Q) (Q ^ 2) k) *
      am ^ k * rfQ ^ (k * (k + 1))) *
    (∏ j ∈ Finset.range k, (1 - Polynomial.X * Polynomial.C (rfQ ^ (4 * j)))) *
    (∏ j ∈ Finset.Ico k m, (Polynomial.X - Polynomial.C (rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))))
  let Hpoly : Polynomial RF := ∑ k ∈ Finset.range (m + 1), termD k
  have hterm_ev_d : ∀ x : RF, x ≠ 0 →
      (∀ j < m, 1 - rfQ ^ (2 - 2 * (m : ℤ)) / x * (rfQ ^ 2) ^ j ≠ 0) →
      ∀ k ∈ Finset.range (m + 1), (termD k).eval x = Dd.eval x * (
        (1 - am * Q ^ (3 * k)) / (1 - am) *
        (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch x (Q ^ 2) k) /
        (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
          qPoch (am * b * Q) (Q ^ 2) k * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k) *
        (am / x) ^ k * rfQ ^ (k * (k + 1))) := by
    intro x hx hdenx k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    have hDd_split : Dd.eval x =
        (∏ j ∈ Finset.range k, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))) *
        (∏ j ∈ Finset.Ico k m, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))) := by
      simp only [Dd, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.prod_range_mul_prod_Ico _ hkm]
    have hxk_prod : ∏ j ∈ Finset.range k, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ))) =
        x ^ k * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k := by
      simp only [qPoch, Q]
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ (2 * j)]
      field_simp [hx]
      rw [← zpow_add₀ rfQ_ne_zero]
      have : (2 - 2 * (m : ℤ)) + ((2 * j : ℕ) : ℤ) = 2 - 2 * (m : ℤ) + 2 * (j : ℤ) := by push_cast; ring
      rw [this]
    have hqp_ne : qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hdenx j (by have := Finset.mem_range.mp hj; omega)
    have hqx : ∏ j ∈ Finset.range k, (1 - x * rfQ ^ (4 * j)) =
        qPoch x (Q ^ 2) k := by
      simp only [qPoch, hQ2]
      apply Finset.prod_congr rfl; intro j _; rw [← pow_mul]
    have htd : (termD k).eval x =
        ((1 - am * Q ^ (3 * k)) / (1 - am) *
          (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k) /
          (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
            qPoch (am * b * Q) (Q ^ 2) k) *
          am ^ k * rfQ ^ (k * (k + 1))) *
        (∏ j ∈ Finset.range k, (1 - x * rfQ ^ (4 * j))) *
        (∏ j ∈ Finset.Ico k m, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))) := by
      simp only [termD, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
    rw [htd, hqx, hDd_split, hxk_prod, div_pow]
    set A : RF := (1 - am * Q ^ (3 * k)) / (1 - am) *
      (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k) /
      (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (am * b * Q) (Q ^ 2) k)
    have hsplit_div : (1 - am * Q ^ (3 * k)) / (1 - am) *
        (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch x (Q ^ 2) k) /
        (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
          qPoch (am * b * Q) (Q ^ 2) k * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k) =
        A * qPoch x (Q ^ 2) k / qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k := by
      simp only [A, div_eq_mul_inv, mul_inv]; ring
    rw [hsplit_div]
    have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx
    calc A * am ^ k * rfQ ^ (k * (k + 1)) * qPoch x (Q ^ 2) k *
          (∏ j ∈ Finset.Ico k m, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ))))
        = (∏ j ∈ Finset.Ico k m, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))) *
          (A * qPoch x (Q ^ 2) k) * (am ^ k) * rfQ ^ (k * (k + 1)) := by ring
      _ = (∏ j ∈ Finset.Ico k m, (x - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)))) *
          (qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k * (A * qPoch x (Q ^ 2) k / qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k)) *
          (x ^ k * (am ^ k / x ^ k)) * rfQ ^ (k * (k + 1)) := by
          rw [mul_div_cancel₀ _ hqp_ne, mul_div_cancel₀ _ hxk_ne]
      _ = _ := by ring
  have hH_eval : ∀ x : RF, x ≠ 0 →
      (∀ j < m, 1 - rfQ ^ (2 - 2 * (m : ℤ)) / x * (rfQ ^ 2) ^ j ≠ 0) →
      Hpoly.eval x = Dd.eval x *
        ∑ k ∈ Finset.range (m + 1),
          (1 - am * Q ^ (3 * k)) / (1 - am) *
          (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch x (Q ^ 2) k) /
          (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
            qPoch (am * b * Q) (Q ^ 2) k * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / x) Q k) *
          (am / x) ^ k * rfQ ^ (k * (k + 1)) := by
    intro x hx hdenx
    simp only [Hpoly, Polynomial.eval_finset_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (hterm_ev_d x hx hdenx)
  have hH_roots : ∀ n ≥ m, Hpoly.eval (rfQ ^ (-(4 * (n : ℤ)))) = 0 := by
    intro n hn
    have hxn : rfQ ^ (-(4 * (n : ℤ))) ≠ 0 := zpow_ne_zero _ rfQ_ne_zero
    have hdenn : ∀ j < m, 1 - rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (-(4 * (n : ℤ))) * (rfQ ^ 2) ^ j ≠ 0 := by
      intro j _
      rw [← pow_mul, ← zpow_natCast rfQ (2 * j), ← zpow_sub₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
      exact rf_one_sub_zpow_ne_zero _ (by omega)
    rw [hH_eval _ hxn hdenn]
    have hsum_match :
        ∑ k ∈ Finset.range (m + 1),
          (1 - am * Q ^ (3 * k)) / (1 - am) *
          (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch (rfQ ^ (-(4 * (n : ℤ)))) (Q ^ 2) k) /
          (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
            qPoch (am * b * Q) (Q ^ 2) k * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (-(4 * (n : ℤ)))) Q k) *
          (am / rfQ ^ (-(4 * (n : ℤ)))) ^ k * rfQ ^ (k * (k + 1)) =
        ∑ k ∈ Finset.range (m + 1), grTerm am b Q n k := by
      apply Finset.sum_congr rfl; intro k _
      simp only [grTerm]
      have h1 : Q ^ (-(2 * (n : ℤ))) = rfQ ^ (-(4 * (n : ℤ))) := by
        simp only [Q, ← zpow_natCast rfQ 2, ← zpow_mul]; congr 1; ring
      have h2 : rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (-(4 * (n : ℤ))) = am * Q ^ (2 * n + 1) := by
        simp only [am, Q]
        rw [← zpow_sub₀ rfQ_ne_zero, ← pow_mul, ← zpow_natCast rfQ (2 * (2 * n + 1)),
          ← zpow_add₀ rfQ_ne_zero]
        congr 1; push_cast; ring
      have h3 : (am / rfQ ^ (-(4 * (n : ℤ)))) ^ k * rfQ ^ (k * (k + 1)) =
          am ^ k * Q ^ (2 * n * k + k * (k + 1) / 2) := by
        rw [div_pow, div_eq_mul_inv, mul_assoc]
        congr 1
        simp only [Q]
        rw [← zpow_natCast (rfQ ^ (-(4 * (n : ℤ)))) k, ← zpow_mul, ← zpow_neg, ← pow_mul,
          ← zpow_natCast rfQ (k * (k + 1)), ← zpow_add₀ rfQ_ne_zero,
          ← zpow_natCast rfQ (2 * (2 * n * k + k * (k + 1) / 2))]
        congr 1
        have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have hlin : 2 * (2 * n * k + k * (k + 1) / 2) = 4 * n * k + k * (k + 1) := by
          have : 2 * (2 * n * k + k * (k + 1) / 2) = 4 * n * k + 2 * (k * (k + 1) / 2) := by ring
          omega
        rw [hlin]; push_cast; ring
      rw [h1, h2]
      calc (1 - am * Q ^ (3 * k)) / (1 - am) *
            (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch (rfQ ^ (-(4 * (n : ℤ)))) (Q ^ 2) k) /
            (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
              qPoch (am * b * Q) (Q ^ 2) k * qPoch (am * Q ^ (2 * n + 1)) Q k) *
            (am / rfQ ^ (-(4 * (n : ℤ)))) ^ k * rfQ ^ (k * (k + 1))
          = (1 - am * Q ^ (3 * k)) / (1 - am) *
            (qPoch am Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch (rfQ ^ (-(4 * (n : ℤ)))) (Q ^ 2) k) /
            (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (am * Q ^ 2 / b) (Q ^ 2) k *
              qPoch (am * b * Q) (Q ^ 2) k * qPoch (am * Q ^ (2 * n + 1)) Q k) *
            ((am / rfQ ^ (-(4 * (n : ℤ)))) ^ k * rfQ ^ (k * (k + 1))) := by ring
        _ = _ := by rw [h3]; ring
    rw [hsum_match, hgr_at_n n hn, mul_zero]
  have hH_zero : Hpoly = 0 := poly_eq_zero_of_infinite_roots Hpoly _ rf_zpow_inj m hH_roots
  have hev_d := congr_arg (Polynomial.eval d) hH_zero
  rw [Polynomial.eval_zero, hH_eval d hd hden] at hev_d
  have hDd_ne : Dd.eval d ≠ 0 := by
    simp only [Dd, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr; intro j hj
    have hj' := Finset.mem_range.mp hj
    have hEq : d - rfQ ^ (2 - 2 * (m : ℤ) + 2 * (j : ℤ)) =
        d * (1 - rfQ ^ (2 - 2 * (m : ℤ)) / d * (rfQ ^ 2) ^ j) := by
      rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ (2 * j)]
      field_simp [hd]
      rw [← zpow_add₀ rfQ_ne_zero]; congr 1
    rw [hEq]
    exact mul_ne_zero hd (hden j hj')
  have hsum_d := (mul_eq_zero.mp hev_d).resolve_left hDd_ne
  rw [hQb, hba1, hba2, hQ2] at hsum_d
  exact hsum_d

/-! ## Section 3: Cyclotomic polynomial phi p and arithmetic mod phi(p)^2 -/

noncomputable def phi (p : ℕ) : Polynomial ℚ := ∑ i ∈ Finset.range p, Polynomial.X ^ i

noncomputable def phiZ (p : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range p, Polynomial.X ^ i

lemma phiZ_map (p : ℕ) : (phiZ p).map (Int.castRingHom ℚ) = phi p := by
  simp [phiZ, phi, Polynomial.map_sum]

lemma phiZ_monic (p : ℕ) (hp : 1 ≤ p) : (phiZ p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hdeg : (phiZ p).natDegree = p - 1 := by
    have hle : (phiZ p).natDegree ≤ p - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Polynomial.natDegree_X_pow]
      have := Finset.mem_range.mp hi; omega
    have hcoeff : (phiZ p).coeff (p - 1) = 1 := by
      simp [phiZ, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow,
        show p - 1 < p by omega]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  rw [hdeg]
  simp [phiZ, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, show p - 1 < p by omega]

lemma phiZ_eval_one (p : ℕ) : (phiZ p).eval 1 = p := by
  simp [phiZ, Polynomial.eval_finset_sum]

lemma phi_eval_one (p : ℕ) : (phi p).eval 1 = p := by
  simp [phi, Polynomial.eval_finset_sum]

lemma phi_eval_zero (p : ℕ) (hp : 1 ≤ p) : (phi p).eval 0 = 1 := by
  simp only [phi, Polynomial.eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; exact zero_pow hi
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma mul_phi_eq (p : ℕ) : (Polynomial.X - 1) * phi p = Polynomial.X ^ p - 1 := by
  rw [mul_comm, phi, geom_sum_mul]

lemma phi_dvd_X_pow_sub_one (p : ℕ) : phi p ∣ Polynomial.X ^ p - 1 :=
  ⟨Polynomial.X - 1, by rw [← mul_phi_eq, mul_comm]⟩

lemma phi_dvd_X_pow_mul_sub_one (p k : ℕ) : phi p ∣ Polynomial.X ^ (p * k) - 1 := by
  have h : (Polynomial.X ^ p : Polynomial ℚ) - 1 ∣ (Polynomial.X ^ p) ^ k - 1 := by
    refine ⟨∑ i ∈ Finset.range k, (Polynomial.X ^ p) ^ i, ?_⟩
    have := geom_sum_mul (Polynomial.X ^ p : Polynomial ℚ) k
    linear_combination this.symm
  rw [← pow_mul] at h
  exact (phi_dvd_X_pow_sub_one p).trans h

lemma phi_ne_zero (p : ℕ) (hp : 1 ≤ p) : phi p ≠ 0 := by
  intro h
  have := congr_arg (Polynomial.eval 0) h
  rw [phi_eval_zero p hp, Polynomial.eval_zero] at this
  exact one_ne_zero this

lemma isCoprime_X_sub_one_phi (p : ℕ) (hp : p ≠ 0) : IsCoprime (Polynomial.X - 1) (phi p) := by
  have hmod : phi p %ₘ (Polynomial.X - 1) = Polynomial.C (p : ℚ) := by
    rw [show (1 : Polynomial ℚ) = Polynomial.C 1 by simp,
      Polynomial.modByMonic_X_sub_C_eq_C_eval, phi_eval_one]
  have hdiv := Polynomial.modByMonic_add_div (phi p) (Polynomial.X - Polynomial.C (1 : ℚ))
  rw [show (Polynomial.C (1 : ℚ)) = 1 by simp, hmod] at hdiv
  refine ⟨-Polynomial.C (p : ℚ)⁻¹ * (phi p /ₘ (Polynomial.X - 1)), Polynomial.C (p : ℚ)⁻¹, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  calc -Polynomial.C (p : ℚ)⁻¹ * (phi p /ₘ (Polynomial.X - 1)) * (Polynomial.X - 1) +
        Polynomial.C (p : ℚ)⁻¹ * phi p
      = Polynomial.C (p : ℚ)⁻¹ * (phi p - (Polynomial.X - 1) * (phi p /ₘ (Polynomial.X - 1))) := by ring
    _ = Polynomial.C (p : ℚ)⁻¹ * Polynomial.C (p : ℚ) := by
        congr 1; linear_combination -hdiv
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hpq, map_one]

lemma isCoprime_one_sub_X_phi (p : ℕ) (hp : p ≠ 0) : IsCoprime (1 - Polynomial.X) (phi p) := by
  have h := (isCoprime_X_sub_one_phi p hp).neg_left
  simpa [neg_sub] using h

lemma isCoprime_X_phi (p : ℕ) (hp : 1 ≤ p) : IsCoprime (Polynomial.X : Polynomial ℚ) (phi p) := by
  have hmod : phi p %ₘ (Polynomial.X - Polynomial.C 0) = 1 := by
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, phi_eval_zero p hp, map_one]
  have hdiv := Polynomial.modByMonic_add_div (phi p) (Polynomial.X - Polynomial.C (0 : ℚ))
  rw [hmod, map_zero, sub_zero] at hdiv
  refine ⟨-(phi p /ₘ Polynomial.X), 1, ?_⟩
  linear_combination -hdiv

lemma isCoprime_one_sub_X_pow_phi (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : ¬ p ∣ r) :
    IsCoprime (1 - Polynomial.X ^ r) (phi p) := by
  have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hr).symm
  obtain ⟨u, hu⟩ : ∃ u : ℕ, r * u % p = 1 := by
    refine ⟨(Nat.gcdA r p % p).toNat, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab r p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hmod : ((r : ℤ) * (Nat.gcdA r p % p)) % p = 1 % p := by
      have h1 : ((r : ℤ) * Nat.gcdA r p + (p : ℤ) * Nat.gcdB r p) % p = 1 % p := by rw [← hbez]
      rw [Int.add_mul_emod_self_left] at h1
      calc ((r : ℤ) * (Nat.gcdA r p % p)) % p
          = ((r : ℤ) % p * ((Nat.gcdA r p % p) % p)) % p := Int.mul_emod _ _ _
        _ = ((r : ℤ) % p * (Nat.gcdA r p % p)) % p := by rw [Int.emod_emod]
        _ = ((r : ℤ) * Nat.gcdA r p) % p := (Int.mul_emod _ _ _).symm
        _ = 1 % p := h1
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hnn : 0 ≤ Nat.gcdA r p % p := Int.emod_nonneg _ (ne_of_gt hp_pos)
    have h1mod : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)
    rw [h1mod] at hmod
    have : ((r * (Nat.gcdA r p % p).toNat : ℕ) : ℤ) % p = 1 := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hnn]; exact hmod
    exact_mod_cast this
  set v := r * u / p
  have hru : r * u = p * v + 1 := by
    have := Nat.div_add_mod (r * u) p
    rw [hu] at this
    exact this.symm
  have hdvd1 : (1 : Polynomial ℚ) - Polynomial.X ^ r ∣ Polynomial.X ^ (r * u) - 1 := by
    have : (Polynomial.X ^ r : Polynomial ℚ) - 1 ∣ (Polynomial.X ^ r) ^ u - 1 := by
      refine ⟨∑ i ∈ Finset.range u, (Polynomial.X ^ r) ^ i, ?_⟩
      have := geom_sum_mul (Polynomial.X ^ r : Polynomial ℚ) u
      linear_combination this.symm
    rw [← pow_mul] at this
    rcases this with ⟨q, hq⟩
    exact ⟨-q, by linear_combination hq⟩
  have hdvd2 : phi p ∣ Polynomial.X ^ (p * v) - 1 := phi_dvd_X_pow_mul_sub_one p v
  rcases hdvd1 with ⟨q1, hq1⟩
  rcases hdvd2 with ⟨q2, hq2⟩
  have hXsub1 : Polynomial.X - 1 = (1 - Polynomial.X ^ r) * q1 - Polynomial.X * (phi p * q2) := by
    rw [← hq1, ← hq2, hru, pow_succ]; ring
  rcases isCoprime_X_sub_one_phi p hp.ne_zero with ⟨s, t, hst⟩
  refine ⟨s * q1, t - s * Polynomial.X * q2, ?_⟩
  linear_combination hst - s * hXsub1

lemma isCoprime_one_sub_C_mul_X_pow_phi (p : ℕ) (hp : p.Prime) (c : ℚ) (hc : c ^ p ≠ 1) (r : ℕ) :
    IsCoprime (1 - Polynomial.C c * Polynomial.X ^ r) (phi p) := by
  have hgeom : (1 - Polynomial.C c * Polynomial.X ^ r) *
      (∑ i ∈ Finset.range p, (Polynomial.C c * Polynomial.X ^ r) ^ i) =
      1 - (Polynomial.C c * Polynomial.X ^ r) ^ p := by
    have := geom_sum_mul (Polynomial.C c * Polynomial.X ^ r) p
    linear_combination -this
  have hpow : (Polynomial.C c * Polynomial.X ^ r) ^ p =
      Polynomial.C (c ^ p) * Polynomial.X ^ (p * r) := by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm r p]
  rcases phi_dvd_X_pow_mul_sub_one p r with ⟨q, hq⟩
  have h1cp : (1 - c ^ p : ℚ) ≠ 0 := sub_ne_zero.mpr hc.symm
  refine ⟨Polynomial.C (1 - c ^ p)⁻¹ * (∑ i ∈ Finset.range p, (Polynomial.C c * Polynomial.X ^ r) ^ i),
    Polynomial.C (1 - c ^ p)⁻¹ * Polynomial.C (c ^ p) * q, ?_⟩
  calc Polynomial.C (1 - c ^ p)⁻¹ * (∑ i ∈ Finset.range p, (Polynomial.C c * Polynomial.X ^ r) ^ i) *
        (1 - Polynomial.C c * Polynomial.X ^ r) +
      Polynomial.C (1 - c ^ p)⁻¹ * Polynomial.C (c ^ p) * q * phi p
      = Polynomial.C (1 - c ^ p)⁻¹ *
          ((1 - Polynomial.C c * Polynomial.X ^ r) *
            (∑ i ∈ Finset.range p, (Polynomial.C c * Polynomial.X ^ r) ^ i) +
           Polynomial.C (c ^ p) * (phi p * q)) := by ring
    _ = Polynomial.C (1 - c ^ p)⁻¹ * Polynomial.C (1 - c ^ p) := by
        rw [hgeom, hpow, ← hq, map_sub, map_one]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h1cp, map_one]

lemma isCoprime_C_sub_X_pow_phi (p : ℕ) (hp : p.Prime) (c : ℚ) (hc0 : c ≠ 0) (hc : c ^ p ≠ 1)
    (r : ℕ) : IsCoprime (Polynomial.C c - Polynomial.X ^ r) (phi p) := by
  have hcinv : (c⁻¹) ^ p ≠ 1 := by
    rw [inv_pow]; intro h; exact hc (inv_eq_one.mp h)
  have h := isCoprime_one_sub_C_mul_X_pow_phi p hp c⁻¹ hcinv r
  rcases h with ⟨s, t, hst⟩
  refine ⟨Polynomial.C c⁻¹ * s, t, ?_⟩
  have hrew : Polynomial.C c⁻¹ * (Polynomial.C c - Polynomial.X ^ r) =
      1 - Polynomial.C c⁻¹ * Polynomial.X ^ r := by
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  linear_combination hst + s * hrew

/-- Bilinear vanishing in A = ℚ[X] / (phi p ^ 2):
If J is an ideal with J * J = 0 (i.e. x * y = 0 for x, y ∈ J),
we track 4 values (f00, f10, f01, f11) such that f10 - f00 ∈ J, f01 - f00 ∈ J,
and f11 - f10 - f01 + f00 = 0. -/
structure QuadMod {A : Type*} [CommRing A] (J : Ideal A) (f00 f10 f01 f11 : A) : Prop where
  da : f10 - f00 ∈ J
  dr : f01 - f00 ∈ J
  lin : f11 - f10 - f01 + f00 = 0

lemma QuadMod.const {A : Type*} [CommRing A] {J : Ideal A} (c : A) :
    QuadMod J c c c c :=
  ⟨by simp, by simp, by ring⟩

lemma QuadMod.of_da {A : Type*} [CommRing A] {J : Ideal A} {a0 a1 : A} (h : a1 - a0 ∈ J) :
    QuadMod J a0 a1 a0 a1 :=
  ⟨h, by simp, by ring⟩

lemma QuadMod.of_dr {A : Type*} [CommRing A] {J : Ideal A} {r0 r1 : A} (h : r1 - r0 ∈ J) :
    QuadMod J r0 r0 r1 r1 :=
  ⟨by simp, h, by ring⟩

lemma QuadMod.sub {A : Type*} [CommRing A] {J : Ideal A}
    {f00 f10 f01 f11 g00 g10 g01 g11 : A}
    (hf : QuadMod J f00 f10 f01 f11) (hg : QuadMod J g00 g10 g01 g11) :
    QuadMod J (f00 - g00) (f10 - g10) (f01 - g01) (f11 - g11) := by
  refine ⟨?_, ?_, ?_⟩
  · have : f10 - g10 - (f00 - g00) = (f10 - f00) - (g10 - g00) := by ring
    rw [this]; exact J.sub_mem hf.da hg.da
  · have : f01 - g01 - (f00 - g00) = (f01 - f00) - (g01 - g00) := by ring
    rw [this]; exact J.sub_mem hf.dr hg.dr
  · linear_combination hf.lin - hg.lin

lemma QuadMod.mul {A : Type*} [CommRing A] {J : Ideal A}
    (hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    {f00 f10 f01 f11 g00 g10 g01 g11 : A}
    (hf : QuadMod J f00 f10 f01 f11) (hg : QuadMod J g00 g10 g01 g11) :
    QuadMod J (f00 * g00) (f10 * g10) (f01 * g01) (f11 * g11) := by
  refine ⟨?_, ?_, ?_⟩
  · have : f10 * g10 - f00 * g00 = (f10 - f00) * g10 + f00 * (g10 - g00) := by ring
    rw [this]; exact J.add_mem (J.mul_mem_right _ hf.da) (J.mul_mem_left _ hg.da)
  · have : f01 * g01 - f00 * g00 = (f01 - f00) * g01 + f00 * (g01 - g00) := by ring
    rw [this]; exact J.add_mem (J.mul_mem_right _ hf.dr) (J.mul_mem_left _ hg.dr)
  · have h1 : (f10 - f00) * (g01 - g00) = 0 := hJ2 _ hf.da _ hg.dr
    have h2 : (f01 - f00) * (g10 - g00) = 0 := hJ2 _ hf.dr _ hg.da
    linear_combination g11 * hf.lin + (f10 + f01 - f00) * hg.lin + h1 + h2

lemma QuadMod.pow {A : Type*} [CommRing A] {J : Ideal A}
    (hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    {f00 f10 f01 f11 : A} (hf : QuadMod J f00 f10 f01 f11) (k : ℕ) :
    QuadMod J (f00 ^ k) (f10 ^ k) (f01 ^ k) (f11 ^ k) := by
  induction k with
  | zero => simpa using QuadMod.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hJ2 hf

lemma QuadMod.prod {A : Type*} [CommRing A] {J : Ideal A}
    (hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    {ι : Type*} (s : Finset ι) (f00 f10 f01 f11 : ι → A)
    (h : ∀ i ∈ s, QuadMod J (f00 i) (f10 i) (f01 i) (f11 i)) :
    QuadMod J (∏ i ∈ s, f00 i) (∏ i ∈ s, f10 i) (∏ i ∈ s, f01 i) (∏ i ∈ s, f11 i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using QuadMod.const 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hJ2
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma QuadMod.inv {A : Type*} [CommRing A] {J : Ideal A}
    (hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    {u00 u10 u01 u11 v00 v10 v01 v11 : A}
    (hu : QuadMod J u00 u10 u01 u11)
    (h00 : u00 * v00 = 1) (h10 : u10 * v10 = 1) (h01 : u01 * v01 = 1) (h11 : u11 * v11 = 1) :
    QuadMod J v00 v10 v01 v11 := by
  have hv10 : v10 = v00 - v00 * v00 * (u10 - u00) := by
    have hsq : (u10 - u00) * (u10 - u00) = 0 := hJ2 _ hu.da _ hu.da
    have hmul : u10 * (v00 - v00 * v00 * (u10 - u00)) = 1 := by
      linear_combination (1 - v00 * (u10 - u00)) * h00 - v00 * v00 * hsq
    calc v10 = v10 * (u10 * (v00 - v00 * v00 * (u10 - u00))) := by rw [hmul, mul_one]
      _ = (u10 * v10) * (v00 - v00 * v00 * (u10 - u00)) := by ring
      _ = v00 - v00 * v00 * (u10 - u00) := by rw [h10, one_mul]
  have hv01 : v01 = v00 - v00 * v00 * (u01 - u00) := by
    have hsq : (u01 - u00) * (u01 - u00) = 0 := hJ2 _ hu.dr _ hu.dr
    have hmul : u01 * (v00 - v00 * v00 * (u01 - u00)) = 1 := by
      linear_combination (1 - v00 * (u01 - u00)) * h00 - v00 * v00 * hsq
    calc v01 = v01 * (u01 * (v00 - v00 * v00 * (u01 - u00))) := by rw [hmul, mul_one]
      _ = (u01 * v01) * (v00 - v00 * v00 * (u01 - u00)) := by ring
      _ = v00 - v00 * v00 * (u01 - u00) := by rw [h01, one_mul]
  have hv11 : v11 = v00 - v00 * v00 * (u11 - u00) := by
    have h11_mem : u11 - u00 ∈ J := by
      have : u11 - u00 = (u10 - u00) + (u01 - u00) + (u11 - u10 - u01 + u00) := by ring
      rw [this, hu.lin, add_zero]
      exact J.add_mem hu.da hu.dr
    have hsq : (u11 - u00) * (u11 - u00) = 0 := hJ2 _ h11_mem _ h11_mem
    have hmul : u11 * (v00 - v00 * v00 * (u11 - u00)) = 1 := by
      linear_combination (1 - v00 * (u11 - u00)) * h00 - v00 * v00 * hsq
    calc v11 = v11 * (u11 * (v00 - v00 * v00 * (u11 - u00))) := by rw [hmul, mul_one]
      _ = (u11 * v11) * (v00 - v00 * v00 * (u11 - u00)) := by ring
      _ = v00 - v00 * v00 * (u11 - u00) := by rw [h11, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hv10]; have : v00 - v00 * v00 * (u10 - u00) - v00 = -(v00 * v00) * (u10 - u00) := by ring
    rw [this]; exact J.mul_mem_left _ hu.da
  · rw [hv01]; have : v00 - v00 * v00 * (u01 - u00) - v00 = -(v00 * v00) * (u01 - u00) := by ring
    rw [this]; exact J.mul_mem_left _ hu.dr
  · rw [hv11, hv10, hv01]; linear_combination -(v00 * v00) * hu.lin

/-! ## Section 4: The parametric polynomial P(c, q) and divisibility by phi(p)^4 -/

/-- The cleared-denominator parametric sum P(c, q) as a polynomial in c over ℚ[q]. -/
noncomputable def hePoly (p : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ Finset.range p,
    Polynomial.C (
      (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
      qPoch Polynomial.X (Polynomial.X ^ 2) k *
      qPoch Polynomial.X (Polynomial.X ^ 4) k *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
      Polynomial.X ^ (k * k + k)) *
    (∏ j ∈ Finset.range k, (1 - (Polynomial.X : Polynomial (Polynomial ℚ)) * Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (2 * j + 1)))) *
    (∏ j ∈ Finset.range k, ((Polynomial.X : Polynomial (Polynomial ℚ)) - Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (2 * j + 1)))) *
    (∏ j ∈ Finset.Ico k (p - 1), ((Polynomial.X : Polynomial (Polynomial ℚ)) - Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (4 * j + 4)))) *
    (∏ j ∈ Finset.Ico k (p - 1), (1 - (Polynomial.X : Polynomial (Polynomial ℚ)) * Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (4 * j + 4))))

/-- Helper: C m divides P in (ℚ[q])[c] if m divides P.eval (C c) for all c > L. -/
lemma C_dvd_of_forall_gt_eval_dvd (m : Polynomial ℚ) :
    ∀ (d : ℕ) (P : Polynomial (Polynomial ℚ)) (_ : P.natDegree ≤ d) (L : ℚ),
      (∀ c : ℚ, L < c → m ∣ P.eval (Polynomial.C c)) → Polynomial.C m ∣ P := by
  intro d
  induction d with
  | zero =>
    intro P hdeg L h
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
    have hc := h (L + 1) (by linarith)
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), Polynomial.eval_C] at hc
    rcases hc with ⟨q, hq⟩
    exact ⟨Polynomial.C q, by rw [← map_mul, ← hq]⟩
  | succ d ih =>
    intro P hdeg L h
    set c0 : ℚ := L + 1
    have hc0 : m ∣ P.eval (Polynomial.C c0) := h c0 (by linarith)
    have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C (Polynomial.C c0))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    set Q := P /ₘ (Polynomial.X - Polynomial.C (Polynomial.C c0))
    have hQ_eval : ∀ c : ℚ, c0 < c → m ∣ Q.eval (Polynomial.C c) := by
      intro c hc
      have hPc : m ∣ P.eval (Polynomial.C c) := h c (by linarith)
      have hev := congr_arg (Polynomial.eval (Polynomial.C c)) hdiv
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X] at hev
      have hmul : m ∣ Polynomial.C (c - c0) * Q.eval (Polynomial.C c) := by
        rw [map_sub]
        have : (Polynomial.C c - Polynomial.C c0) * Q.eval (Polynomial.C c) =
            P.eval (Polynomial.C c) - P.eval (Polynomial.C c0) := by linear_combination hev
        rw [this]
        exact dvd_sub hPc hc0
      rcases hmul with ⟨w, hw⟩
      refine ⟨Polynomial.C (c - c0)⁻¹ * w, ?_⟩
      have hne : c - c0 ≠ 0 := by linarith
      calc Q.eval (Polynomial.C c)
          = Polynomial.C (c - c0)⁻¹ * (Polynomial.C (c - c0) * Q.eval (Polynomial.C c)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
        _ = m * (Polynomial.C (c - c0)⁻¹ * w) := by rw [hw]; ring
    have hQ_deg : Q.natDegree ≤ d := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hmon : (Polynomial.X - Polynomial.C (Polynomial.C c0)).Monic :=
          Polynomial.monic_X_sub_C _
        have hdeg_mul : ((Polynomial.X - Polynomial.C (Polynomial.C c0)) * Q).natDegree =
            1 + Q.natDegree := by
          rw [hmon.natDegree_mul' hQ0, Polynomial.natDegree_X_sub_C]
        have hdeg_le : ((Polynomial.X - Polynomial.C (Polynomial.C c0)) * Q).natDegree ≤ P.natDegree := by
          have : (Polynomial.X - Polynomial.C (Polynomial.C c0)) * Q =
              P - Polynomial.C (P.eval (Polynomial.C c0)) := by linear_combination hdiv
          rw [this]
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega
    have hCmQ : Polynomial.C m ∣ Q := ih Q hQ_deg c0 hQ_eval
    rcases hc0 with ⟨w1, hw1⟩
    rcases hCmQ with ⟨w2, hw2⟩
    refine ⟨Polynomial.C w1 + (Polynomial.X - Polynomial.C (Polynomial.C c0)) * w2, ?_⟩
    rw [← hdiv, hw1, hw2, map_mul]
    ring

-- Step 2 for fixed rational c > 1: phi(p)^2 divides (hePoly p).eval (C c).
set_option maxHeartbeats 1200000 in
theorem phi_sq_dvd_hePoly_eval (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) (c : ℚ) (hc : 1 < c) :
    phi p ^ 2 ∣ (hePoly p).eval (Polynomial.C c) := by
  set r := p / 4
  have hp_eq : p = 4 * r + 3 := by omega
  set m := 2 * r + 1
  set n1 := 3 * r + 2
  have hm_eq : 2 * m = p - 1 := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have hn1_eq : 4 * n1 = 3 * p - 1 := by omega
  have hn1_lt_p : n1 < p := by omega
  have hm_lt_n1 : m < n1 := by omega
  have hc_ne0 : c ≠ 0 := by linarith
  have hc_ne1 : c ≠ 1 := by linarith
  have hcp_ne1 : c ^ p ≠ 1 := ne_of_gt (one_lt_pow₀ hc hp.ne_zero)
  have hcinvp_ne1 : (c⁻¹) ^ p ≠ 1 := by
    rw [inv_pow]; exact ne_of_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hc hp.ne_zero))
  -- Work in the quotient ring A = ℚ[X] / (phi p ^ 2)
  set I2 : Ideal (Polynomial ℚ) := Ideal.span {phi p ^ 2}
  set A := Polynomial ℚ ⧸ I2
  let mk : Polynomial ℚ →+* A := Ideal.Quotient.mk I2
  set J : Ideal A := Ideal.span {mk (phi p)}
  have hJ2 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := by
    intro x hx y hy
    rcases Ideal.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have hphi2 : mk (phi p) * mk (phi p) = 0 := by
      rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    calc mk (phi p) * a * (mk (phi p) * b) = mk (phi p) * mk (phi p) * (a * b) := by ring
      _ = 0 := by rw [hphi2, zero_mul]
  -- Helper: coprime to phi p implies unit in A
  have mk_isUnit : ∀ f : Polynomial ℚ, IsCoprime f (phi p) → IsUnit (mk f) := by
    intro f hf
    rcases hf.pow_right (n := 2) with ⟨u, v, huv⟩
    have h1 : mk u * mk f = 1 := by
      have := congr_arg mk huv
      simp only [map_add, map_mul, map_one] at this
      have hv0 : mk (phi p ^ 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [hv0, mul_zero, add_zero] at this
      exact this
    exact ⟨⟨mk f, mk u, by rwa [mul_comm], h1⟩, rfl⟩
  -- In A, q = mk X is a unit and q^p - 1 ∈ J
  set qA : A := mk Polynomial.X
  have hqA_unit : IsUnit qA := mk_isUnit Polynomial.X (isCoprime_X_phi p hp.one_lt.le)
  let qA_inv : A := ↑hqA_unit.unit⁻¹
  have hqA_mul_inv : qA * qA_inv = 1 := hqA_unit.mul_val_inv
  have hqA_pow_sub_one_mem : ∀ t : ℕ, qA ^ (p * t) - 1 ∈ J := by
    intro t
    rcases phi_dvd_X_pow_mul_sub_one p t with ⟨w, hw⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨mk w, ?_⟩
    rw [← map_mul, ← hw]
    simp [qA]
  have hqA_inv_pow_sub_one_mem : ∀ t : ℕ, qA_inv ^ (p * t) - 1 ∈ J := by
    intro t
    have h1 : qA_inv ^ (p * t) - 1 = -(qA_inv ^ (p * t)) * (qA ^ (p * t) - 1) := by
      have : qA_inv ^ (p * t) * qA ^ (p * t) = 1 := by
        rw [← mul_pow, mul_comm, hqA_mul_inv, one_pow]
      linear_combination this
    rw [h1]
    exact J.mul_mem_left _ (hqA_pow_sub_one_mem t)
  -- Helper: evaluate a polynomial in A and lift an identity from RF
  -- Define the common denominator D0 in ℚ[X] (coprime to phi p) for all 4 sums (a0=q, a1=q^(1-p), r0=1, r1=q^(-3p))
  -- Wait: for a1 = q^(1-p) and r1 = q^(-3p), in A we work directly with qA and qA_inv!
  -- To prove mk ((hePoly p).eval (C c)) = 0, it suffices to show the sum in A is 0!
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  -- Define the common denominator in ℚ[X] of (hePoly p).eval (C c)
  let D_he : Polynomial ℚ :=
    (1 - Polynomial.X) *
    (∏ j ∈ Finset.range (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
    (∏ j ∈ Finset.range (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
    (∏ j ∈ Finset.range (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
    (∏ j ∈ Finset.range (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))
  have hD_he_cop : IsCoprime D_he (phi p) := by
    refine IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_) ?_) ?_
    · exact isCoprime_one_sub_X_phi p hp.ne_zero
    · exact IsCoprime.prod_left fun j hj => isCoprime_one_sub_X_pow_phi p hp _ (by
        have hj' := Finset.mem_range.mp hj
        intro hdvd
        have h2 : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by omega) h; omega
        have := (hp.dvd_mul.mp (show p ∣ 2 * (j + 1) by convert hdvd using 1; ring)).resolve_left h2
        have := Nat.le_of_dvd (by omega) this; omega)
    · exact IsCoprime.prod_left fun j hj => isCoprime_one_sub_X_pow_phi p hp _ (by
        have hj' := Finset.mem_range.mp hj
        intro hdvd
        have h4 : ¬ p ∣ 4 := by
          intro h; have hle := Nat.le_of_dvd (by omega) h
          have hp3 : p = 3 := by omega
          subst hp3; norm_num at h
        have := (hp.dvd_mul.mp (show p ∣ 4 * (j + 1) by convert hdvd using 1; ring)).resolve_left h4
        have := Nat.le_of_dvd (by omega) this; omega)
    · exact IsCoprime.prod_left fun j _ => isCoprime_C_sub_X_pow_phi p hp c hc_ne0 hcp_ne1 _
    · exact IsCoprime.prod_left fun j _ => isCoprime_one_sub_C_mul_X_pow_phi p hp c hcp_ne1 _
  have hD_he_unit : IsUnit (mk D_he) := mk_isUnit D_he hD_he_cop
  -- It suffices to show mk ((hePoly p).eval (C c)) * (mk D_he)⁻¹ = 0, i.e., the sum S(1, 1) = 0 in A!
  -- Define for any (aA, rA) in A (with rA_inv = rA⁻¹) and k <= n1 the k-th term in A!
  -- First show that for k > n1 (and k < p), the k-th term of (hePoly p).eval (C c) is in I2 (divisible by phi p ^ 2)!
  have htail_zero : ∀ k ∈ Finset.Ico (n1 + 1) p,
      mk (
        (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
        qPoch Polynomial.X (Polynomial.X ^ 2) k *
        qPoch Polynomial.X (Polynomial.X ^ 4) k *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
        Polynomial.X ^ (k * k + k) *
        (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1))) *
        (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))) = 0 := by
    intro k hk
    have hk_gt : n1 < k := by have := Finset.mem_Ico.mp hk; omega
    have h1 : phi p ∣ qPoch Polynomial.X (Polynomial.X ^ 2) k := by
      have hm_lt : m < k := by omega
      have hfac : 1 - (Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 2) ^ m ∣ qPoch Polynomial.X (Polynomial.X ^ 2) k := by
        simp only [qPoch]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hm_lt)
      have hrew : 1 - (Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 2) ^ m = -((Polynomial.X : Polynomial ℚ) ^ p - 1) := by
        rw [← pow_mul, ← pow_succ', show 2 * m + 1 = p by omega]; ring
      rw [hrew] at hfac
      exact (phi_dvd_X_pow_sub_one p).trans ((dvd_neg.mpr dvd_rfl).trans hfac)
    have h2 : phi p ∣ qPoch Polynomial.X (Polynomial.X ^ 4) k := by
      have hfac : 1 - (Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 4) ^ n1 ∣ qPoch Polynomial.X (Polynomial.X ^ 4) k := by
        simp only [qPoch]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk_gt)
      have hrew : 1 - (Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 4) ^ n1 = -((Polynomial.X : Polynomial ℚ) ^ (p * 3) - 1) := by
        rw [← pow_mul, ← pow_succ', show 4 * n1 + 1 = p * 3 by omega]; ring
      rw [hrew] at hfac
      exact (phi_dvd_X_pow_mul_sub_one p 3).trans ((dvd_neg.mpr dvd_rfl).trans hfac)
    have hsq : phi p ^ 2 ∣ qPoch Polynomial.X (Polynomial.X ^ 2) k * qPoch Polynomial.X (Polynomial.X ^ 4) k := by
      rw [sq]; exact mul_dvd_mul h1 h2
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases hsq with ⟨w, hw⟩
    refine ⟨(∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) * w *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
      Polynomial.X ^ (k * k + k) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
      (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1))) *
      (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4))), ?_⟩
    linear_combination (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
      Polynomial.X ^ (k * k + k) *
      (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
      (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1))) *
      (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
      (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4))) * hw
  -- Now define the 4 unit-denominator sums in A:
  -- a0 = qA, a1 = qA * qA_inv ^ p (representing q^(1-p))
  -- r0 = 1, r1 = qA_inv ^ (3 * p) (representing q^(-3p)), r1_inv = qA ^ (3 * p)
  set a0 : A := qA
  set a1 : A := qA * qA_inv ^ p
  set r0 : A := 1
  set r1 : A := qA_inv ^ (3 * p)
  set r1_inv : A := qA ^ (3 * p)
  have hr1_mul : r1 * r1_inv = 1 := by
    simp only [r1, r1_inv, ← mul_pow]
    rw [mul_comm qA_inv qA, hqA_mul_inv, one_pow]
  have ha_diff : a1 - a0 ∈ J := by
    have : a1 - a0 = qA * (qA_inv ^ (p * 1) - 1) := by simp [a1, a0]; ring
    rw [this]; exact J.mul_mem_left _ (hqA_inv_pow_sub_one_mem 1)
  have hr_diff : r1 - r0 ∈ J := by
    have : r1 - r0 = qA_inv ^ (p * 3) - 1 := by simp [r1, r0, mul_comm 3 p]
    rw [this]; exact hqA_inv_pow_sub_one_mem 3
  have hrinv_diff : r1_inv - 1 ∈ J := by
    have : r1_inv - 1 = qA ^ (p * 3) - 1 := by simp [r1_inv, mul_comm 3 p]
    rw [this]; exact hqA_pow_sub_one_mem 3
  -- Helper: if u ≡ v (mod J) and u is a unit in A, then v is a unit in A!
  have isUnit_of_sub_mem : ∀ u v : A, IsUnit u → v - u ∈ J → IsUnit v := by
    intro u v hu hvu
    let ui : A := ↑hu.unit⁻¹
    have hui : u * ui = 1 := hu.mul_val_inv
    have hsq : (v - u) * (v - u) = 0 := hJ2 _ hvu _ hvu
    exact ⟨⟨v, ui - ui * ui * (v - u),
      by linear_combination (1 - ui * (v - u)) * hui - ui * ui * hsq,
      by linear_combination (1 - ui * (v - u)) * hui - ui * ui * hsq⟩, rfl⟩
  -- Define a helper for the k-th term in A with parameters (a, r, r_inv)
  let cA : A := mk (Polynomial.C c)
  let ciA : A := mk (Polynomial.C c⁻¹)
  have hcA_mul : cA * ciA = 1 := by
    simp only [cA, ciA, ← map_mul, mul_inv_cancel₀ hc_ne0, map_one]
  let termNum (a r r_inv : A) (k : ℕ) : A :=
    (1 - a * qA ^ (6 * k)) *
    qPoch a (qA ^ 2) k *
    qPoch (cA * qA) (qA ^ 2) k *
    qPoch (ciA * qA) (qA ^ 2) k *
    qPoch (qA * r) (qA ^ 4) k *
    (a * qA_inv * r_inv) ^ k * qA ^ (k * k + k)
  let termDen (a r_inv : A) (k : ℕ) : A :=
    (1 - a) *
    qPoch (qA ^ 4) (qA ^ 4) k *
    qPoch (ciA * a * qA ^ 3) (qA ^ 4) k *
    qPoch (cA * a * qA ^ 3) (qA ^ 4) k *
    qPoch (a * qA * r_inv) (qA ^ 2) k
  -- Prove termDen a0 1 k is a unit for all k <= n1
  have hden00_unit : ∀ k ≤ n1, IsUnit (termDen a0 1 k) := by
    intro k hk
    have hrew : termDen a0 1 k = mk (
        (1 - Polynomial.X) *
        qPoch (Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
        qPoch (Polynomial.C c⁻¹ * Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
        qPoch (Polynomial.C c * Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
        qPoch (Polynomial.X ^ 2) (Polynomial.X ^ 2) k) := by
      simp only [termDen, a0, qA, cA, ciA, map_mul, map_sub, map_one, map_pow, qPoch_map, mul_one]
      have h1 : mk (Polynomial.C c⁻¹) * mk Polynomial.X * mk Polynomial.X ^ 3 =
          mk (Polynomial.C c⁻¹) * mk Polynomial.X ^ 4 := by ring
      have h2 : mk (Polynomial.C c) * mk Polynomial.X * mk Polynomial.X ^ 3 =
          mk (Polynomial.C c) * mk Polynomial.X ^ 4 := by ring
      have h3 : mk Polynomial.X * mk Polynomial.X = mk Polynomial.X ^ 2 := by ring
      rw [h1, h2, h3]
    rw [hrew]
    apply mk_isUnit
    refine IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_) ?_) ?_
    · exact isCoprime_one_sub_X_phi p hp.ne_zero
    · exact IsCoprime.prod_left fun j hj => by
        rw [← pow_mul, ← pow_add]
        exact isCoprime_one_sub_X_pow_phi p hp _ (by
          have hj' := Finset.mem_range.mp hj
          intro hdvd
          have h4 : ¬ p ∣ 4 := by
            intro h; have hle := Nat.le_of_dvd (by omega) h
            have hp3 : p = 3 := by omega
            subst hp3; norm_num at h
          have := (hp.dvd_mul.mp (show p ∣ 4 * (j + 1) by convert hdvd using 1; ring)).resolve_left h4
          have := Nat.le_of_dvd (by omega) this; omega)
    · exact IsCoprime.prod_left fun j _ => by
        rw [mul_assoc, ← pow_mul, ← pow_add]
        exact isCoprime_one_sub_C_mul_X_pow_phi p hp c⁻¹ hcinvp_ne1 _
    · exact IsCoprime.prod_left fun j _ => by
        rw [mul_assoc, ← pow_mul, ← pow_add]
        exact isCoprime_one_sub_C_mul_X_pow_phi p hp c hcp_ne1 _
    · exact IsCoprime.prod_left fun j hj => by
        rw [← pow_mul, ← pow_add]
        exact isCoprime_one_sub_X_pow_phi p hp _ (by
          have hj' := Finset.mem_range.mp hj
          intro hdvd
          have h2 : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by omega) h; omega
          have := (hp.dvd_mul.mp (show p ∣ 2 * (j + 1) by convert hdvd using 1; ring)).resolve_left h2
          have := Nat.le_of_dvd (by omega) this; omega)
  -- Prove QuadMod J for termNum and termDen for every k <= n1
  have hNum_quad : ∀ k ≤ n1,
      QuadMod J (termNum a0 r0 1 k) (termNum a1 r0 1 k)
        (termNum a0 r1 r1_inv k) (termNum a1 r1 r1_inv k) := by
    intro k _
    have hqa := QuadMod.of_da ha_diff
    have hqr := QuadMod.of_dr hr_diff
    have hqri := QuadMod.of_dr hrinv_diff
    have h1 : QuadMod J (1 - a0 * qA ^ (6 * k)) (1 - a1 * qA ^ (6 * k))
        (1 - a0 * qA ^ (6 * k)) (1 - a1 * qA ^ (6 * k)) :=
      (QuadMod.const 1).sub (hqa.mul hJ2 (QuadMod.const _))
    have h2 : QuadMod J (qPoch a0 (qA ^ 2) k) (qPoch a1 (qA ^ 2) k)
        (qPoch a0 (qA ^ 2) k) (qPoch a1 (qA ^ 2) k) :=
      QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
        (QuadMod.const 1).sub (hqa.mul hJ2 (QuadMod.const _))
    have h3 : QuadMod J (qPoch (cA * qA) (qA ^ 2) k) (qPoch (cA * qA) (qA ^ 2) k)
        (qPoch (cA * qA) (qA ^ 2) k) (qPoch (cA * qA) (qA ^ 2) k) :=
      QuadMod.const _
    have h4 : QuadMod J (qPoch (ciA * qA) (qA ^ 2) k) (qPoch (ciA * qA) (qA ^ 2) k)
        (qPoch (ciA * qA) (qA ^ 2) k) (qPoch (ciA * qA) (qA ^ 2) k) :=
      QuadMod.const _
    have h5 : QuadMod J (qPoch (qA * r0) (qA ^ 4) k) (qPoch (qA * r0) (qA ^ 4) k)
        (qPoch (qA * r1) (qA ^ 4) k) (qPoch (qA * r1) (qA ^ 4) k) :=
      QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
        (QuadMod.const 1).sub (((QuadMod.const _).mul hJ2 hqr).mul hJ2 (QuadMod.const _))
    have h6 : QuadMod J ((a0 * qA_inv * 1) ^ k) ((a1 * qA_inv * 1) ^ k)
        ((a0 * qA_inv * r1_inv) ^ k) ((a1 * qA_inv * r1_inv) ^ k) :=
      ((hqa.mul hJ2 (QuadMod.const _)).mul hJ2 hqri).pow hJ2 k
    have h7 : QuadMod J (qA ^ (k * k + k)) (qA ^ (k * k + k))
        (qA ^ (k * k + k)) (qA ^ (k * k + k)) :=
      QuadMod.const _
    exact (((((h1.mul hJ2 h2).mul hJ2 h3).mul hJ2 h4).mul hJ2 h5).mul hJ2 h6).mul hJ2 h7
  have hDen_quad : ∀ k ≤ n1,
      QuadMod J (termDen a0 1 k) (termDen a1 1 k)
        (termDen a0 r1_inv k) (termDen a1 r1_inv k) := by
    intro k _
    have hqa := QuadMod.of_da ha_diff
    have hqri := QuadMod.of_dr hrinv_diff
    have h1 : QuadMod J (1 - a0) (1 - a1) (1 - a0) (1 - a1) := (QuadMod.const 1).sub hqa
    have h2 : QuadMod J (qPoch (qA ^ 4) (qA ^ 4) k) (qPoch (qA ^ 4) (qA ^ 4) k)
        (qPoch (qA ^ 4) (qA ^ 4) k) (qPoch (qA ^ 4) (qA ^ 4) k) := QuadMod.const _
    have h3 : QuadMod J (qPoch (ciA * a0 * qA ^ 3) (qA ^ 4) k) (qPoch (ciA * a1 * qA ^ 3) (qA ^ 4) k)
        (qPoch (ciA * a0 * qA ^ 3) (qA ^ 4) k) (qPoch (ciA * a1 * qA ^ 3) (qA ^ 4) k) :=
      QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
        (QuadMod.const 1).sub ((((QuadMod.const _).mul hJ2 hqa).mul hJ2 (QuadMod.const _)).mul hJ2 (QuadMod.const _))
    have h4 : QuadMod J (qPoch (cA * a0 * qA ^ 3) (qA ^ 4) k) (qPoch (cA * a1 * qA ^ 3) (qA ^ 4) k)
        (qPoch (cA * a0 * qA ^ 3) (qA ^ 4) k) (qPoch (cA * a1 * qA ^ 3) (qA ^ 4) k) :=
      QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
        (QuadMod.const 1).sub ((((QuadMod.const _).mul hJ2 hqa).mul hJ2 (QuadMod.const _)).mul hJ2 (QuadMod.const _))
    have h5 : QuadMod J (qPoch (a0 * qA * 1) (qA ^ 2) k) (qPoch (a1 * qA * 1) (qA ^ 2) k)
        (qPoch (a0 * qA * r1_inv) (qA ^ 2) k) (qPoch (a1 * qA * r1_inv) (qA ^ 2) k) :=
      QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
        (QuadMod.const 1).sub (((hqa.mul hJ2 (QuadMod.const _)).mul hJ2 hqri).mul hJ2 (QuadMod.const _))
    exact (((h1.mul hJ2 h2).mul hJ2 h3).mul hJ2 h4).mul hJ2 h5
  -- Therefore all 4 denominators are units for k <= n1!
  have hden_units : ∀ k ≤ n1,
      IsUnit (termDen a0 1 k) ∧ IsUnit (termDen a1 1 k) ∧
      IsUnit (termDen a0 r1_inv k) ∧ IsUnit (termDen a1 r1_inv k) := by
    intro k hk
    have h00 := hden00_unit k hk
    have hq := hDen_quad k hk
    have h11_mem : termDen a1 r1_inv k - termDen a0 1 k ∈ J := by
      have : termDen a1 r1_inv k - termDen a0 1 k =
          (termDen a1 1 k - termDen a0 1 k) + (termDen a0 r1_inv k - termDen a0 1 k) +
          (termDen a1 r1_inv k - termDen a1 1 k - termDen a0 r1_inv k + termDen a0 1 k) := by ring
      rw [this, hq.lin, add_zero]
      exact J.add_mem hq.da hq.dr
    exact ⟨h00, isUnit_of_sub_mem _ _ h00 hq.da, isUnit_of_sub_mem _ _ h00 hq.dr,
      isUnit_of_sub_mem _ _ h00 h11_mem⟩
  -- Define the 4 sums in A using Ring.inverse (which equals unit inverse for units!)
  let valA (a r r_inv : A) (k : ℕ) : A := termNum a r r_inv k * Ring.inverse (termDen a r_inv k)
  -- For k <= n1, valA satisfies QuadMod J!
  have hval_quad : ∀ k ≤ n1,
      QuadMod J (valA a0 r0 1 k) (valA a1 r0 1 k)
        (valA a0 r1 r1_inv k) (valA a1 r1 r1_inv k) := by
    intro k hk
    rcases hden_units k hk with ⟨u00, u10, u01, u11⟩
    exact (hNum_quad k hk).mul hJ2
      ((hDen_quad k hk).inv hJ2 (Ring.mul_inverse_cancel _ u00)
        (Ring.mul_inverse_cancel _ u10) (Ring.mul_inverse_cancel _ u01)
        (Ring.mul_inverse_cancel _ u11))
  -- For m < k <= n1: valA a0 r1 r1_inv k = valA a0 r0 1 k!
  -- Because qPoch a0 (qA^2) k ∈ J (has factor 1 - qA^p) AND r1 - r0 ∈ J!
  have hval_mid : ∀ k ∈ Finset.Ico (m + 1) (n1 + 1),
      valA a0 r1 r1_inv k - valA a0 r0 1 k = 0 := by
    intro k hk
    have hk_gt : m < k := by have := Finset.mem_Ico.mp hk; omega
    have hk_le : k ≤ n1 := by have := Finset.mem_Ico.mp hk; omega
    have hqp_mem : qPoch a0 (qA ^ 2) k ∈ J := by
      have hfac : 1 - a0 * (qA ^ 2) ^ m ∣ qPoch a0 (qA ^ 2) k :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk_gt)
      rcases hfac with ⟨w, hw⟩
      rw [hw]
      have h1 : 1 - a0 * (qA ^ 2) ^ m = -(qA ^ (p * 1) - 1) := by
        simp only [a0]; rw [← pow_mul, ← pow_succ', show 2 * m + 1 = p * 1 by omega]; ring
      rw [h1]
      exact J.mul_mem_right _ (J.neg_mem (hqA_pow_sub_one_mem 1))
    -- Factor out qPoch a0 (qA^2) k from valA a0 r1 r1_inv k - valA a0 r0 1 k!
    -- The remaining factor at r1 minus at r0 is in J!
    let restNum (r r_inv : A) : A :=
      (1 - a0 * qA ^ (6 * k)) *
      qPoch (cA * qA) (qA ^ 2) k *
      qPoch (ciA * qA) (qA ^ 2) k *
      qPoch (qA * r) (qA ^ 4) k *
      (a0 * qA_inv * r_inv) ^ k * qA ^ (k * k + k)
    have hrest_q : QuadMod J (restNum r0 1) (restNum r0 1) (restNum r1 r1_inv) (restNum r1 r1_inv) := by
      have hqr := QuadMod.of_dr hr_diff
      have hqri := QuadMod.of_dr hrinv_diff
      have h1 : QuadMod J (1 - a0 * qA ^ (6 * k)) (1 - a0 * qA ^ (6 * k))
          (1 - a0 * qA ^ (6 * k)) (1 - a0 * qA ^ (6 * k)) := QuadMod.const _
      have h2 : QuadMod J (qPoch (cA * qA) (qA ^ 2) k) (qPoch (cA * qA) (qA ^ 2) k)
          (qPoch (cA * qA) (qA ^ 2) k) (qPoch (cA * qA) (qA ^ 2) k) := QuadMod.const _
      have h3 : QuadMod J (qPoch (ciA * qA) (qA ^ 2) k) (qPoch (ciA * qA) (qA ^ 2) k)
          (qPoch (ciA * qA) (qA ^ 2) k) (qPoch (ciA * qA) (qA ^ 2) k) := QuadMod.const _
      have h4 : QuadMod J (qPoch (qA * r0) (qA ^ 4) k) (qPoch (qA * r0) (qA ^ 4) k)
          (qPoch (qA * r1) (qA ^ 4) k) (qPoch (qA * r1) (qA ^ 4) k) :=
        QuadMod.prod hJ2 _ _ _ _ _ fun j _ =>
          (QuadMod.const 1).sub (((QuadMod.const _).mul hJ2 hqr).mul hJ2 (QuadMod.const _))
      have h5 : QuadMod J ((a0 * qA_inv * 1) ^ k) ((a0 * qA_inv * 1) ^ k)
          ((a0 * qA_inv * r1_inv) ^ k) ((a0 * qA_inv * r1_inv) ^ k) :=
        ((QuadMod.const _).mul hJ2 hqri).pow hJ2 k
      have h6 : QuadMod J (qA ^ (k * k + k)) (qA ^ (k * k + k))
          (qA ^ (k * k + k)) (qA ^ (k * k + k)) := QuadMod.const _
      exact ((((h1.mul hJ2 h2).mul hJ2 h3).mul hJ2 h4).mul hJ2 h5).mul hJ2 h6
    rcases hden_units k hk_le with ⟨u00, u10, u01, u11⟩
    have hinv_q := (hDen_quad k hk_le).inv hJ2 (Ring.mul_inverse_cancel _ u00)
      (Ring.mul_inverse_cancel _ u10) (Ring.mul_inverse_cancel _ u01)
      (Ring.mul_inverse_cancel _ u11)
    have hdiff_mem : restNum r1 r1_inv * Ring.inverse (termDen a0 r1_inv k) -
        restNum r0 1 * Ring.inverse (termDen a0 1 k) ∈ J :=
      (hrest_q.mul hJ2 hinv_q).dr
    have hfact : valA a0 r1 r1_inv k - valA a0 r0 1 k =
        qPoch a0 (qA ^ 2) k *
          (restNum r1 r1_inv * Ring.inverse (termDen a0 r1_inv k) -
            restNum r0 1 * Ring.inverse (termDen a0 1 k)) := by
      simp only [valA, termNum, restNum]; ring
    rw [hfact]
    exact hJ2 _ hqp_mem _ hdiff_mem
  -- Now transfer the 3 RF vanishing identities to A!
  -- Helper: if P_rf = 0 in RF where P_rf = N / D with N, D ∈ ℚ[X], then mk N = 0 in A!
  -- Better: define a ring hom from the subring of RF (or directly lift a polynomial equality in ℚ[X])!
  have mk_eq_zero_of_rf : ∀ (N D : Polynomial ℚ),
      (algebraMap (Polynomial ℚ) RF N) / (algebraMap (Polynomial ℚ) RF D) = 0 →
      (algebraMap (Polynomial ℚ) RF D) ≠ 0 → mk N = 0 := by
    intro N D h0 hD
    have hN0 : algebraMap (Polynomial ℚ) RF N = 0 := (div_eq_zero_iff.mp h0).resolve_right hD
    have hN : N = 0 := IsFractionRing.injective (Polynomial ℚ) RF (by simpa using hN0)
    simp [hN]
  -- Transfer 1: ∑_{k=0}^{n1} valA a0 r1 r1_inv k = 0 (from gr_sum_eq at n = n1, a = q, b = c*q, Q = q^2)
  have hS01 : ∑ k ∈ Finset.range (n1 + 1), valA a0 r1 r1_inv k = 0 := by
    -- In RF, apply gr_sum_eq at a = rfQ, b = C c * rfQ, Q = rfQ^2, n = n1
    have hgr := gr_sum_eq rfQ (RatFunc.C c * rfQ) (rfQ ^ 2) n1
      (pow_ne_zero 2 rfQ_ne_zero)
      (mul_ne_zero (by simpa using hc_ne0) rfQ_ne_zero)
      (by simpa using rf_one_sub_zpow_ne_zero 1 (by omega))
      (fun j _ => by rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity))
      (fun j _ => by
        have : rfQ * (rfQ ^ 2) ^ 2 / (RatFunc.C c * rfQ) * ((rfQ ^ 2) ^ 2) ^ j =
            RatFunc.C c⁻¹ * rfQ ^ ((4 * j + 4 : ℕ) : ℤ) := by
          rw [map_inv₀, zpow_natCast]; field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]; ring
        rw [this]; exact rf_one_sub_C_mul_zpow_ne_zero c⁻¹ (by intro h; exact hc_ne1 (inv_eq_one.mp h)) _)
      (fun j _ => by
        have : rfQ * (RatFunc.C c * rfQ) * rfQ ^ 2 * ((rfQ ^ 2) ^ 2) ^ j =
            RatFunc.C c * rfQ ^ ((4 * j + 4 : ℕ) : ℤ) := by
          rw [zpow_natCast]; ring
        rw [this]; exact rf_one_sub_C_mul_zpow_ne_zero c hc_ne1 _)
      (fun l _ j _ => by
        have : rfQ * (rfQ ^ 2) ^ (2 * l + 1) * (rfQ ^ 2) ^ j = rfQ ^ ((1 + 2 * (2 * l + 1) + 2 * j : ℕ) : ℤ) := by
          rw [zpow_natCast, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
        rw [this]
        exact rf_one_sub_zpow_ne_zero _ (by positivity))
    -- Clear denominators in ℚ[X] by multiplying by (q^{3p})^{n1} * ∏_{k=0}^{n1} termDen_poly k
    let denP (k : ℕ) : Polynomial ℚ :=
      (1 - Polynomial.X) *
      qPoch (Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
      qPoch (Polynomial.C c⁻¹ * Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
      qPoch (Polynomial.C c * Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
      qPoch (Polynomial.X ^ (3 * p + 2)) (Polynomial.X ^ 2) k
    let numP (k : ℕ) : Polynomial ℚ :=
      (1 - Polynomial.X ^ (6 * k + 1)) *
      qPoch Polynomial.X (Polynomial.X ^ 2) k *
      qPoch (Polynomial.C c * Polynomial.X) (Polynomial.X ^ 2) k *
      qPoch (Polynomial.C c⁻¹ * Polynomial.X) (Polynomial.X ^ 2) k *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ (3 * p) - Polynomial.X ^ (4 * j + 1))) *
      Polynomial.X ^ (k * k + k)
    let Dall : Polynomial ℚ := ∏ k ∈ Finset.range (n1 + 1), denP k
    have hDall_eq : ∀ k ∈ Finset.range (n1 + 1),
        algebraMap (Polynomial ℚ) RF (numP k) / algebraMap (Polynomial ℚ) RF (denP k) =
        grTerm rfQ (RatFunc.C c * rfQ) (rfQ ^ 2) n1 k := by
      intro k _
      simp only [numP, denP, grTerm, map_mul, map_sub, map_one, map_pow, map_prod,
        qPoch_map, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have h1 : (rfQ ^ 2) / (RatFunc.C c * rfQ) = RatFunc.C c⁻¹ * rfQ := by
        rw [map_inv₀]; field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
      have h2 : rfQ * (rfQ ^ 2) ^ 2 / (RatFunc.C c * rfQ) = RatFunc.C c⁻¹ * rfQ ^ 4 := by
        rw [map_inv₀]; field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
      have h3 : rfQ * (RatFunc.C c * rfQ) * rfQ ^ 2 = RatFunc.C c * rfQ ^ 4 := by ring
      have h4 : rfQ * (rfQ ^ 2) ^ (2 * n1 + 1) = rfQ ^ (3 * p + 2) := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      have h5 : ∏ j ∈ Finset.range k, (rfQ ^ (3 * p) - rfQ ^ (4 * j + 1)) =
          rfQ ^ (3 * p * k) * qPoch ((rfQ ^ 2) ^ (-(2 * (n1 : ℤ)))) ((rfQ ^ 2) ^ 2) k := by
        simp only [qPoch]
        rw [pow_mul rfQ (3 * p) k, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul, ← pow_mul, ← zpow_natCast rfQ 2, ← zpow_mul,
          ← zpow_natCast rfQ (3 * p), ← zpow_natCast rfQ (2 * (2 * j)), ← zpow_add₀ rfQ_ne_zero,
          ← zpow_add₀ rfQ_ne_zero]
        congr 1
        have : ((3 * p : ℕ) : ℤ) + (((2 : ℕ) : ℤ) * -(2 * (n1 : ℤ)) + ((2 * (2 * j) : ℕ) : ℤ)) = ((4 * j + 1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [this, zpow_natCast]
      have h6 : rfQ ^ k * (rfQ ^ 2) ^ (2 * n1 * k + k * (k + 1) / 2) =
          rfQ ^ (3 * p * k) * rfQ ^ (k * k + k) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have hlin1 : 2 * (2 * n1 * k + k * (k + 1) / 2) = 4 * n1 * k + 2 * (k * (k + 1) / 2) := by ring
        have hlin2 : k * (k + 1) = k * k + k := by ring
        have hlin3 : 4 * n1 * k + k = 3 * p * k := by
          have : 4 * n1 + 1 = 3 * p := by omega
          nlinarith
        omega
      have h7 : rfQ * (rfQ ^ 2) ^ (3 * k) = rfQ ^ (6 * k + 1) := by rw [← pow_mul]; ring
      have h8 : (rfQ ^ 2) ^ 2 = rfQ ^ 4 := by ring
      rw [h1, h2, h3, h4, h5, h7, h8, mul_assoc _ (rfQ ^ k), h6]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    -- Clear denominators in ℚ[X]
    have hpoly_eq : (∑ k ∈ Finset.range (n1 + 1),
          numP k * (∏ i ∈ (Finset.range (n1 + 1)).erase k, denP i)) *
          qPoch (Polynomial.C c⁻¹ * Polynomial.X ^ 4) (Polynomial.X ^ 4) n1 *
          qPoch (Polynomial.C c * Polynomial.X ^ 4) (Polynomial.X ^ 4) n1 =
        Dall * qPoch (Polynomial.X ^ 3) (Polynomial.X ^ 2) (2 * n1) := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      have hden_ne : ∀ k ∈ Finset.range (n1 + 1), algebraMap (Polynomial ℚ) RF (denP k) ≠ 0 := by
        intro k _
        simp only [denP, map_mul, map_sub, map_one, map_pow, qPoch_map, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
        · simpa using rf_one_sub_zpow_ne_zero 1 (by omega)
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [mul_assoc, ← pow_mul, ← pow_add, ← zpow_natCast]
            exact rf_one_sub_C_mul_zpow_ne_zero c⁻¹ (by intro h; exact hc_ne1 (inv_eq_one.mp h)) _
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [mul_assoc, ← pow_mul, ← pow_add, ← zpow_natCast]
            exact rf_one_sub_C_mul_zpow_ne_zero c hc_ne1 _
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
      have hDall_ne : algebraMap (Polynomial ℚ) RF Dall ≠ 0 := by
        simp only [Dall, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hden_ne
      have hsum_rf : algebraMap (Polynomial ℚ) RF
          (∑ k ∈ Finset.range (n1 + 1), numP k * (∏ i ∈ (Finset.range (n1 + 1)).erase k, denP i)) =
          algebraMap (Polynomial ℚ) RF Dall *
          ∑ k ∈ Finset.range (n1 + 1), grTerm rfQ (RatFunc.C c * rfQ) (rfQ ^ 2) n1 k := by
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk
        rw [← hDall_eq k hk, map_mul, map_prod]
        have hsplit : algebraMap (Polynomial ℚ) RF Dall =
            algebraMap (Polynomial ℚ) RF (denP k) *
            ∏ i ∈ (Finset.range (n1 + 1)).erase k, algebraMap (Polynomial ℚ) RF (denP i) := by
          simp only [Dall, map_prod]
          rw [← Finset.mul_prod_erase _ _ hk]
        rw [hsplit]
        field_simp [hden_ne k hk]
      simp only [map_mul, map_pow, qPoch_map, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hsum_rf]
      have h2 : rfQ * (rfQ ^ 2) ^ 2 / (RatFunc.C c * rfQ) = RatFunc.C c⁻¹ * rfQ ^ 4 := by
        rw [map_inv₀]; field_simp [rfQ_ne_zero, show (RatFunc.C c : RF) ≠ 0 by simpa using hc_ne0]
      have h3 : rfQ * (RatFunc.C c * rfQ) * rfQ ^ 2 = RatFunc.C c * rfQ ^ 4 := by ring
      have h4 : (rfQ ^ 2) ^ 2 = rfQ ^ 4 := by ring
      have h5 : rfQ * rfQ ^ 2 = rfQ ^ 3 := by ring
      rw [h2, h3, h4, h5] at hgr
      linear_combination algebraMap (Polynomial ℚ) RF Dall * hgr
    -- Now apply mk to hpoly_eq!
    -- RHS has qPoch (X^3) (X^2) (2*n1) which is divisible by phi p ^ 2 (at j = (p-3)/2 and j = (3p-3)/2)!
    have hrhs_dvd : phi p ^ 2 ∣ qPoch (Polynomial.X ^ 3) (Polynomial.X ^ 2) (2 * n1) := by
      set j1 := (p - 3) / 2
      set j2 := (3 * p - 3) / 2
      have hj1 : j1 ∈ Finset.range (2 * n1) := Finset.mem_range.mpr (by omega)
      have hj2 : j2 ∈ Finset.range (2 * n1) := Finset.mem_range.mpr (by omega)
      have hj12 : j1 ≠ j2 := by omega
      have h2fac : (1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j1) *
          (1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j2) ∣
          qPoch (Polynomial.X ^ 3) (Polynomial.X ^ 2) (2 * n1) := by
        have hsub : ({j1, j2} : Finset ℕ) ⊆ Finset.range (2 * n1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.prod_dvd_prod_of_subset _ _ (fun j => 1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j) hsub
        rwa [Finset.prod_pair hj12] at this
      have hf1 : phi p ∣ 1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j1 := by
        have : 1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j1 = -((Polynomial.X : Polynomial ℚ) ^ p - 1) := by
          rw [← pow_mul, ← pow_add, show 3 + 2 * j1 = p by omega]; ring
        rw [this]; exact (phi_dvd_X_pow_sub_one p).trans (dvd_neg.mpr dvd_rfl)
      have hf2 : phi p ∣ 1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j2 := by
        have : 1 - (Polynomial.X : Polynomial ℚ) ^ 3 * (Polynomial.X ^ 2) ^ j2 = -((Polynomial.X : Polynomial ℚ) ^ (p * 3) - 1) := by
          rw [← pow_mul, ← pow_add, show 3 + 2 * j2 = p * 3 by omega]; ring
        rw [this]; exact (phi_dvd_X_pow_mul_sub_one p 3).trans (dvd_neg.mpr dvd_rfl)
      rw [sq]
      exact (mul_dvd_mul hf1 hf2).trans h2fac
    have hmk_eq := congr_arg mk hpoly_eq
    have hrhs_zero : mk (Dall * qPoch (Polynomial.X ^ 3) (Polynomial.X ^ 2) (2 * n1)) = 0 := by
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hrhs_dvd), mul_zero]
    rw [hrhs_zero] at hmk_eq
    -- Cancel units in A!
    have hmk_denP : ∀ k ≤ n1, mk (denP k) = termDen a0 r1_inv k := by
      intro k _
      simp only [denP, termDen, a0, qA, cA, ciA, r1_inv, map_mul, map_sub, map_one, map_pow, qPoch_map]
      have h1 : mk (Polynomial.C c⁻¹) * mk Polynomial.X * mk Polynomial.X ^ 3 =
          mk (Polynomial.C c⁻¹) * mk Polynomial.X ^ 4 := by ring
      have h2 : mk (Polynomial.C c) * mk Polynomial.X * mk Polynomial.X ^ 3 =
          mk (Polynomial.C c) * mk Polynomial.X ^ 4 := by ring
      have h3 : mk Polynomial.X * mk Polynomial.X * mk Polynomial.X ^ (3 * p) =
          mk Polynomial.X ^ (3 * p + 2) := by ring
      rw [h1, h2, h3]
    have hmk_numP' : ∀ k ≤ n1, mk (numP k) = termNum a0 r1 r1_inv k := by
      intro k _
      simp only [numP, termNum, a0, qA, cA, ciA, r1, r1_inv, map_mul, map_sub, map_one, map_pow,
        map_prod, qPoch_map]
      have h1 : ∏ j ∈ Finset.range k, (qA ^ (3 * p) - qA ^ (4 * j + 1)) =
          (qA ^ (3 * p)) ^ k * qPoch (qA * qA_inv ^ (3 * p)) (qA ^ 4) k := by
        simp only [qPoch]
        rw [pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]
        have : qA ^ (3 * p) * (qA * qA_inv ^ (3 * p) * qA ^ (4 * j)) = qA ^ (4 * j + 1) := by
          have hinv : qA ^ (3 * p) * qA_inv ^ (3 * p) = 1 := by
            rw [← mul_pow, hqA_mul_inv, one_pow]
          calc qA ^ (3 * p) * (qA * qA_inv ^ (3 * p) * qA ^ (4 * j))
              = (qA ^ (3 * p) * qA_inv ^ (3 * p)) * (qA * qA ^ (4 * j)) := by ring
            _ = qA ^ (4 * j + 1) := by rw [hinv, one_mul, pow_succ']
        rw [this]
      have h2 : (qA * qA_inv * qA ^ (3 * p)) ^ k = (qA ^ (3 * p)) ^ k := by
        rw [hqA_mul_inv, one_mul]
      have h3 : qA * qA ^ (6 * k) = qA ^ (6 * k + 1) := by rw [pow_succ']
      rw [h1, h2, h3]
      ring
    have hu_rhs1 : IsUnit (mk (qPoch (Polynomial.C c⁻¹ * Polynomial.X ^ 4) (Polynomial.X ^ 4) n1)) :=
      mk_isUnit _ (IsCoprime.prod_left fun j _ => by
        rw [mul_assoc, ← pow_mul, ← pow_add]
        exact isCoprime_one_sub_C_mul_X_pow_phi p hp c⁻¹ hcinvp_ne1 _)
    have hu_rhs2 : IsUnit (mk (qPoch (Polynomial.C c * Polynomial.X ^ 4) (Polynomial.X ^ 4) n1)) :=
      mk_isUnit _ (IsCoprime.prod_left fun j _ => by
        rw [mul_assoc, ← pow_mul, ← pow_add]
        exact isCoprime_one_sub_C_mul_X_pow_phi p hp c hcp_ne1 _)
    have hu_Dall : IsUnit (mk Dall) := by
      simp only [Dall, map_prod]
      exact isUnit_prod _ _ fun k hk => by
        rw [hmk_denP k (by have := Finset.mem_range.mp hk; omega)]
        exact (hden_units k (by have := Finset.mem_range.mp hk; omega)).2.2.1
    simp only [map_mul] at hmk_eq
    have hsum_zero : mk (∑ k ∈ Finset.range (n1 + 1),
        numP k * (∏ i ∈ (Finset.range (n1 + 1)).erase k, denP i)) = 0 :=
      hu_rhs1.mul_left_eq_zero.mp (hu_rhs2.mul_left_eq_zero.mp hmk_eq)
    have hsum_eq : mk (∑ k ∈ Finset.range (n1 + 1),
          numP k * (∏ i ∈ (Finset.range (n1 + 1)).erase k, denP i)) =
        mk Dall * ∑ k ∈ Finset.range (n1 + 1), valA a0 r1 r1_inv k := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hkle : k ≤ n1 := by have := Finset.mem_range.mp hk; omega
      have hsplit : mk Dall = mk (denP k) * ∏ i ∈ (Finset.range (n1 + 1)).erase k, mk (denP i) := by
        simp only [Dall, map_prod]; rw [← Finset.mul_prod_erase _ _ hk]
      rw [map_mul, map_prod, hsplit, hmk_numP' k hkle, hmk_denP k hkle]
      have hu := (hden_units k hkle).2.2.1
      calc termNum a0 r1 r1_inv k * ∏ i ∈ (Finset.range (n1 + 1)).erase k, mk (denP i)
          = (termDen a0 r1_inv k * Ring.inverse (termDen a0 r1_inv k)) *
            (termNum a0 r1 r1_inv k * ∏ i ∈ (Finset.range (n1 + 1)).erase k, mk (denP i)) := by
            rw [Ring.mul_inverse_cancel _ hu, one_mul]
        _ = termDen a0 r1_inv k * (∏ i ∈ (Finset.range (n1 + 1)).erase k, mk (denP i)) *
            valA a0 r1 r1_inv k := by simp only [valA]; ring
    rw [hsum_eq] at hsum_zero
    exact hu_Dall.mul_right_eq_zero.mp hsum_zero
  -- Transfer 2 & 3: ∑_{k=0}^{m} valA a1 r0 1 k = 0 and ∑_{k=0}^{m} valA a1 r1 r1_inv k = 0
  -- Both come from gr_a_term_zero m hm_ge1 c hc d!
  have hS1_gen : ∀ (t : ℕ) (r_a r_ai : A) (_ : r_a = qA_inv ^ (p * t)) (_ : r_ai = qA ^ (p * t)),
      (∀ k ≤ m, IsUnit (termDen a1 r_ai k)) →
      ∑ k ∈ Finset.range (m + 1), valA a1 r_a r_ai k = 0 := by
    intro t r_a r_ai hra hrai hunits
    have hr_rf := gr_a_term_zero m hm_ge1 c hc (rfQ ^ (1 - (p * t : ℤ))) (zpow_ne_zero _ rfQ_ne_zero)
      (fun j _ => by
        rw [← pow_mul, ← zpow_sub₀ rfQ_ne_zero, ← zpow_natCast rfQ (2 * j), ← zpow_add₀ rfQ_ne_zero]
        exact rf_one_sub_zpow_ne_zero _ (by
          cases t with
          | zero => omega
          | succ t' =>
            have ht' : (0 : ℤ) ≤ t' := Nat.cast_nonneg t'
            have : (p : ℤ) * ((t' + 1 : ℕ) : ℤ) ≥ p := by push_cast; nlinarith
            omega))
    -- Clear denominators in ℚ[X] by multiplying each factor by X^p!
    let denPa (k : ℕ) : Polynomial ℚ :=
      (Polynomial.X ^ p - Polynomial.X) *
      qPoch (Polynomial.X ^ 4) (Polynomial.X ^ 4) k *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.C c⁻¹ * Polynomial.X ^ (4 * j + 4))) *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.C c * Polynomial.X ^ (4 * j + 4))) *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.X ^ (p * t + 2 * j + 2)))
    let numPa (k : ℕ) : Polynomial ℚ :=
      (Polynomial.X ^ p - Polynomial.X ^ (6 * k + 1)) *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.X ^ (2 * j + 1))) *
      qPoch (Polynomial.C c * Polynomial.X) (Polynomial.X ^ 2) k *
      qPoch (Polynomial.C c⁻¹ * Polynomial.X) (Polynomial.X ^ 2) k *
      (∏ j ∈ Finset.range k, (Polynomial.X ^ (p * t) - Polynomial.X ^ (4 * j + 1))) *
      Polynomial.X ^ (p * k + k * k + k)
    let Dall : Polynomial ℚ := ∏ k ∈ Finset.range (m + 1), denPa k
    have hdenPa_rf : ∀ k ∈ Finset.range (m + 1),
        algebraMap (Polynomial ℚ) RF (denPa k) =
        rfQ ^ (p * (3 * k + 1)) * (
          (1 - rfQ ^ (-(2 * (m : ℤ)))) *
          qPoch (rfQ ^ 4) (rfQ ^ 4) k *
          qPoch (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
          qPoch (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
          qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 2) k) := by
      intro k _
      simp only [denPa, map_mul, map_sub, map_one, map_pow, map_prod, qPoch_map,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have h1 : rfQ ^ p - rfQ = rfQ ^ p * (1 - rfQ ^ (-(2 * (m : ℤ)))) := by
        rw [mul_sub, mul_one, ← zpow_natCast rfQ p, ← zpow_add₀ rfQ_ne_zero]
        have : (p : ℤ) + -(2 * (m : ℤ)) = 1 := by omega
        rw [this, zpow_one]
      have h2 : ∏ j ∈ Finset.range k, (rfQ ^ p - RatFunc.C c⁻¹ * rfQ ^ (4 * j + 4)) =
          rfQ ^ (p * k) * qPoch (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]
        have : rfQ ^ p * (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ)) * rfQ ^ (4 * j)) =
            RatFunc.C c⁻¹ * rfQ ^ (4 * j + 4) := by
          have : rfQ ^ p * rfQ ^ (3 - 2 * (m : ℤ)) * rfQ ^ (4 * j) = rfQ ^ (4 * j + 4) := by
            rw [← zpow_natCast rfQ p, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero,
              ← zpow_add₀ rfQ_ne_zero]
            have : (p : ℤ) + (3 - 2 * (m : ℤ)) + (4 * j : ℕ) = (4 * j + 4 : ℕ) := by
              push_cast; omega
            rw [this, zpow_natCast]
          linear_combination RatFunc.C c⁻¹ * this
        rw [this]
      have h3 : ∏ j ∈ Finset.range k, (rfQ ^ p - RatFunc.C c * rfQ ^ (4 * j + 4)) =
          rfQ ^ (p * k) * qPoch (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]
        have : rfQ ^ p * (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ)) * rfQ ^ (4 * j)) =
            RatFunc.C c * rfQ ^ (4 * j + 4) := by
          have : rfQ ^ p * rfQ ^ (3 - 2 * (m : ℤ)) * rfQ ^ (4 * j) = rfQ ^ (4 * j + 4) := by
            rw [← zpow_natCast rfQ p, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero,
              ← zpow_add₀ rfQ_ne_zero]
            have : (p : ℤ) + (3 - 2 * (m : ℤ)) + (4 * j : ℕ) = (4 * j + 4 : ℕ) := by
              push_cast; omega
            rw [this, zpow_natCast]
          linear_combination RatFunc.C c * this
        rw [this]
      have h4 : ∏ j ∈ Finset.range k, (rfQ ^ p - rfQ ^ (p * t + 2 * j + 2)) =
          rfQ ^ (p * k) * qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 2) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul, ← zpow_sub₀ rfQ_ne_zero, ← zpow_natCast rfQ p,
          ← zpow_natCast rfQ (2 * j), ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
        have : (p : ℤ) + ((2 - 2 * (m : ℤ) - (1 - (p * t : ℤ))) + ((2 * j : ℕ) : ℤ)) =
            ((p * t + 2 * j + 2 : ℕ) : ℤ) := by push_cast; omega
        rw [this, zpow_natCast, zpow_natCast]
      rw [h1, h2, h3, h4]
      have hexp : p * (3 * k + 1) = p + p * k + p * k + p * k := by ring
      rw [hexp, pow_add, pow_add, pow_add]
      ring
    have hnumPa_rf : ∀ k ∈ Finset.range (m + 1),
        algebraMap (Polynomial ℚ) RF (numPa k) =
        rfQ ^ (p * (3 * k + 1)) * (
          (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) *
          qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k *
          qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k *
          qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k *
          qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k *
          (rfQ ^ (-(2 * (m : ℤ))) / rfQ ^ (1 - (p * t : ℤ))) ^ k *
          rfQ ^ (k * (k + 1))) := by
      intro k _
      simp only [numPa, map_mul, map_sub, map_one, map_pow, map_prod, qPoch_map,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have h1 : rfQ ^ p - rfQ ^ (6 * k + 1) =
          rfQ ^ p * (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) := by
        rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ p, ← zpow_natCast rfQ (2 * (3 * k)),
          ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
        have : (p : ℤ) + (-(2 * (m : ℤ)) + ((2 * (3 * k) : ℕ) : ℤ)) = ((6 * k + 1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [this, zpow_natCast, zpow_natCast]
      have h2 : ∏ j ∈ Finset.range k, (rfQ ^ p - rfQ ^ (2 * j + 1)) =
          rfQ ^ (p * k) * qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ p, ← zpow_natCast rfQ (2 * j),
          ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
        have : (p : ℤ) + (-(2 * (m : ℤ)) + ((2 * j : ℕ) : ℤ)) = ((2 * j + 1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [this, zpow_natCast, zpow_natCast]
      have h3 : ∏ j ∈ Finset.range k, (rfQ ^ (p * t) - rfQ ^ (4 * j + 1)) =
          rfQ ^ (p * t * k) * qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul rfQ (p * t) k, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ (p * t), ← zpow_natCast rfQ (4 * j),
          ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
        have : ((p * t : ℕ) : ℤ) + ((1 - (p * t : ℤ)) + ((4 * j : ℕ) : ℤ)) = ((4 * j + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, zpow_natCast, zpow_natCast]
      have h4 : rfQ ^ (p * (3 * k + 1)) * (rfQ ^ (-(2 * (m : ℤ))) / rfQ ^ (1 - (p * t : ℤ))) ^ k *
          rfQ ^ (k * (k + 1)) =
          rfQ ^ p * rfQ ^ (p * k) * rfQ ^ (p * t * k) * rfQ ^ (p * k + k * k + k) := by
        rw [← zpow_sub₀ rfQ_ne_zero, ← zpow_natCast (rfQ ^ (-(2 * (m : ℤ)) - (1 - (p * t : ℤ)))) k,
          ← zpow_mul, ← zpow_natCast rfQ (p * (3 * k + 1)),
          ← zpow_natCast rfQ (k * (k + 1)), ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
        rw [← pow_add, ← pow_add, ← pow_add, ← zpow_natCast]
        congr 1
        have h2m_int : (2 * (m : ℤ)) = (p : ℤ) - 1 := by omega
        push_cast; nlinarith
      rw [h1, h2, h3]
      calc rfQ ^ p * (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) *
            (rfQ ^ (p * k) * qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k) *
            qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k * qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k *
            (rfQ ^ (p * t * k) * qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k) *
            rfQ ^ (p * k + k * k + k)
          = (rfQ ^ p * rfQ ^ (p * k) * rfQ ^ (p * t * k) *
              rfQ ^ (p * k + k * k + k)) *
            ((1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) *
              qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k *
              qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k *
              qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k *
              qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k) := by ring
        _ = _ := by rw [← h4]; ring
    have hpoly_zero : ∑ k ∈ Finset.range (m + 1),
        numPa k * (∏ i ∈ (Finset.range (m + 1)).erase k, denPa i) = 0 := by
      apply IsFractionRing.injective (Polynomial ℚ) RF
      rw [map_zero, map_sum]
      have hden_ne : ∀ k ∈ Finset.range (m + 1), algebraMap (Polynomial ℚ) RF (denPa k) ≠ 0 := by
        intro k hk
        rw [hdenPa_rf k hk]
        refine mul_ne_zero (pow_ne_zero _ rfQ_ne_zero)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_)
        · exact rf_one_sub_zpow_ne_zero _ (by omega)
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [mul_assoc, ← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
            exact rf_one_sub_C_mul_zpow_ne_zero c⁻¹ (by intro h; exact hc_ne1 (inv_eq_one.mp h)) _
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [mul_assoc, ← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
            exact rf_one_sub_C_mul_zpow_ne_zero c hc_ne1 _
        · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
            rw [← pow_mul, ← zpow_sub₀ rfQ_ne_zero, ← zpow_natCast rfQ (2 * j), ← zpow_add₀ rfQ_ne_zero]
            exact rf_one_sub_zpow_ne_zero _ (by
              cases t with
              | zero => omega
              | succ t' =>
                have ht' : (0 : ℤ) ≤ t' := Nat.cast_nonneg t'
                have : (p : ℤ) * ((t' + 1 : ℕ) : ℤ) ≥ p := by push_cast; nlinarith
                omega)
      have hterm_eq : ∀ k ∈ Finset.range (m + 1),
          algebraMap (Polynomial ℚ) RF (numPa k * ∏ i ∈ (Finset.range (m + 1)).erase k, denPa i) =
          algebraMap (Polynomial ℚ) RF Dall * (
            (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) / (1 - rfQ ^ (-(2 * (m : ℤ)))) *
            (qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k * qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k *
              qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k * qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k) /
            (qPoch (rfQ ^ 4) (rfQ ^ 4) k *
              qPoch (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
              qPoch (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
              qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 2) k) *
            (rfQ ^ (-(2 * (m : ℤ))) / rfQ ^ (1 - (p * t : ℤ))) ^ k * rfQ ^ (k * (k + 1))) := by
        intro k hk
        have hsplit : algebraMap (Polynomial ℚ) RF Dall =
            algebraMap (Polynomial ℚ) RF (denPa k) *
            ∏ i ∈ (Finset.range (m + 1)).erase k, algebraMap (Polynomial ℚ) RF (denPa i) := by
          simp only [Dall, map_prod]; rw [← Finset.mul_prod_erase _ _ hk]
        rw [map_mul, map_prod, hsplit]
        have hratio : algebraMap (Polynomial ℚ) RF (numPa k) / algebraMap (Polynomial ℚ) RF (denPa k) =
            (1 - rfQ ^ (-(2 * (m : ℤ))) * (rfQ ^ 2) ^ (3 * k)) / (1 - rfQ ^ (-(2 * (m : ℤ)))) *
            (qPoch (rfQ ^ (-(2 * (m : ℤ)))) (rfQ ^ 2) k * qPoch (RatFunc.C c * rfQ) (rfQ ^ 2) k *
              qPoch (RatFunc.C c⁻¹ * rfQ) (rfQ ^ 2) k * qPoch (rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 4) k) /
            (qPoch (rfQ ^ 4) (rfQ ^ 4) k *
              qPoch (RatFunc.C c⁻¹ * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
              qPoch (RatFunc.C c * rfQ ^ (3 - 2 * (m : ℤ))) (rfQ ^ 4) k *
              qPoch (rfQ ^ (2 - 2 * (m : ℤ)) / rfQ ^ (1 - (p * t : ℤ))) (rfQ ^ 2) k) *
            (rfQ ^ (-(2 * (m : ℤ))) / rfQ ^ (1 - (p * t : ℤ))) ^ k * rfQ ^ (k * (k + 1)) := by
          rw [hnumPa_rf k hk, hdenPa_rf k hk]
          have hpow_ne : rfQ ^ (p * (3 * k + 1)) ≠ 0 := pow_ne_zero _ rfQ_ne_zero
          rw [mul_div_mul_left _ _ hpow_ne]
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [← hratio]
        field_simp [hden_ne k hk]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hr_rf, mul_zero]
    -- Apply mk to hpoly_zero!
    have hqp_inv : qA ^ p * qA_inv ^ p = 1 := by rw [← mul_pow, hqA_mul_inv, one_pow]
    have hqp_a1 : qA ^ p * a1 = qA := by
      simp only [a1]; calc qA ^ p * (qA * qA_inv ^ p) = (qA ^ p * qA_inv ^ p) * qA := by ring
        _ = qA := by rw [hqp_inv, one_mul]
    have hmk_denPa : ∀ k ≤ m, mk (denPa k) = qA ^ (p * (3 * k + 1)) * termDen a1 r_ai k := by
      intro k _
      simp only [denPa, termDen, qA, cA, ciA, hrai, map_mul, map_sub, map_one, map_pow,
        map_prod, qPoch_map]
      have h1 : qA ^ p - qA = qA ^ p * (1 - a1) := by rw [mul_sub, mul_one, hqp_a1]
      have h2 : ∏ j ∈ Finset.range k, (qA ^ p - ciA * qA ^ (4 * j + 4)) =
          qA ^ (p * k) * qPoch (ciA * a1 * qA ^ 3) (qA ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc qA ^ p * (ciA * a1 * qA ^ 3 * qA ^ (4 * j))
            = ciA * (qA ^ p * a1) * qA ^ 3 * qA ^ (4 * j) := by ring
          _ = ciA * qA ^ (4 * j + 4) := by rw [hqp_a1]; ring
      have h3 : ∏ j ∈ Finset.range k, (qA ^ p - cA * qA ^ (4 * j + 4)) =
          qA ^ (p * k) * qPoch (cA * a1 * qA ^ 3) (qA ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc qA ^ p * (cA * a1 * qA ^ 3 * qA ^ (4 * j))
            = cA * (qA ^ p * a1) * qA ^ 3 * qA ^ (4 * j) := by ring
          _ = cA * qA ^ (4 * j + 4) := by rw [hqp_a1]; ring
      have h4 : ∏ j ∈ Finset.range k, (qA ^ p - qA ^ (p * t + 2 * j + 2)) =
          qA ^ (p * k) * qPoch (a1 * qA * qA ^ (p * t)) (qA ^ 2) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc qA ^ p * (a1 * qA * qA ^ (p * t) * qA ^ (2 * j))
            = (qA ^ p * a1) * qA * qA ^ (p * t) * qA ^ (2 * j) := by ring
          _ = qA ^ (p * t + 2 * j + 2) := by
              rw [hqp_a1, pow_add, pow_add]; ring
      rw [h1, h2, h3, h4]
      have hexp : p * (3 * k + 1) = p + p * k + p * k + p * k := by ring
      rw [hexp, pow_add, pow_add, pow_add]
      ring
    have hmk_numPa : ∀ k ≤ m, mk (numPa k) = qA ^ (p * (3 * k + 1)) * termNum a1 r_a r_ai k := by
      intro k _
      simp only [numPa, termNum, qA, cA, ciA, hra, hrai, map_mul, map_sub, map_one, map_pow,
        map_prod, qPoch_map]
      have h1 : qA ^ p - qA ^ (6 * k + 1) = qA ^ p * (1 - a1 * qA ^ (6 * k)) := by
        rw [mul_sub, mul_one]; congr 1
        symm
        calc qA ^ p * (a1 * qA ^ (6 * k)) = (qA ^ p * a1) * qA ^ (6 * k) := by ring
          _ = qA ^ (6 * k + 1) := by rw [hqp_a1, pow_succ']
      have h2 : ∏ j ∈ Finset.range k, (qA ^ p - qA ^ (2 * j + 1)) =
          qA ^ (p * k) * qPoch a1 (qA ^ 2) k := by
        simp only [qPoch]
        rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc qA ^ p * (a1 * qA ^ (2 * j)) = (qA ^ p * a1) * qA ^ (2 * j) := by ring
          _ = qA ^ (2 * j + 1) := by rw [hqp_a1, pow_succ']
      have h3 : ∏ j ∈ Finset.range k, (qA ^ (p * t) - qA ^ (4 * j + 1)) =
          qA ^ (p * t * k) * qPoch (qA * qA_inv ^ (p * t)) (qA ^ 4) k := by
        simp only [qPoch]
        rw [pow_mul qA (p * t) k, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        have hinv : qA ^ (p * t) * qA_inv ^ (p * t) = 1 := by rw [← mul_pow, hqA_mul_inv, one_pow]
        calc qA ^ (p * t) * (qA * qA_inv ^ (p * t) * qA ^ (4 * j))
            = (qA ^ (p * t) * qA_inv ^ (p * t)) * (qA * qA ^ (4 * j)) := by ring
          _ = qA ^ (4 * j + 1) := by rw [hinv, one_mul, pow_succ']
      have h4 : qA ^ (p * (3 * k + 1)) * (a1 * qA_inv * qA ^ (p * t)) ^ k =
          qA ^ p * qA ^ (p * k) * qA ^ (p * t * k) * qA ^ (p * k) := by
        have ha1q : a1 * qA_inv = qA_inv ^ p := by
          simp only [a1]; calc qA * qA_inv ^ p * qA_inv = (qA * qA_inv) * qA_inv ^ p := by ring
            _ = qA_inv ^ p := by rw [hqA_mul_inv, one_mul]
        rw [ha1q, mul_pow, ← pow_mul, ← pow_mul]
        have hexp : p * (3 * k + 1) = p + p * k + p * k + p * k := by ring
        rw [hexp, pow_add, pow_add, pow_add]
        have hinvk : qA ^ (p * k) * qA_inv ^ (p * k) = 1 := by rw [← mul_pow, hqA_mul_inv, one_pow]
        calc qA ^ p * qA ^ (p * k) * qA ^ (p * k) * qA ^ (p * k) * (qA_inv ^ (p * k) * qA ^ (p * t * k))
            = qA ^ p * qA ^ (p * k) * qA ^ (p * t * k) * qA ^ (p * k) * (qA ^ (p * k) * qA_inv ^ (p * k)) := by ring
          _ = qA ^ p * qA ^ (p * k) * qA ^ (p * t * k) * qA ^ (p * k) := by rw [hinvk, mul_one]
      rw [h1, h2, h3]
      calc qA ^ p * (1 - a1 * qA ^ (6 * k)) * (qA ^ (p * k) * qPoch a1 (qA ^ 2) k) *
            qPoch (cA * qA) (qA ^ 2) k * qPoch (ciA * qA) (qA ^ 2) k *
            (qA ^ (p * t * k) * qPoch (qA * qA_inv ^ (p * t)) (qA ^ 4) k) *
            qA ^ (p * k + k * k + k)
          = (qA ^ p * qA ^ (p * k) * qA ^ (p * t * k) * qA ^ (p * k)) *
            ((1 - a1 * qA ^ (6 * k)) * qPoch a1 (qA ^ 2) k * qPoch (cA * qA) (qA ^ 2) k *
              qPoch (ciA * qA) (qA ^ 2) k * qPoch (qA * qA_inv ^ (p * t)) (qA ^ 4) k *
              qA ^ (k * k + k)) := by rw [pow_add]; ring
        _ = _ := by rw [← h4]; ring
    have hmk_zero := congr_arg mk hpoly_zero
    rw [map_zero, map_sum] at hmk_zero
    have hu_Dall : IsUnit (mk Dall) := by
      simp only [Dall, map_prod]
      exact isUnit_prod _ _ fun k hk => by
        have hkle : k ≤ m := by have := Finset.mem_range.mp hk; omega
        rw [hmk_denPa k hkle]
        exact (hqA_unit.pow _).mul (hunits k hkle)
    have hsum_eq : ∑ k ∈ Finset.range (m + 1),
          mk (numPa k * ∏ i ∈ (Finset.range (m + 1)).erase k, denPa i) =
        mk Dall * ∑ k ∈ Finset.range (m + 1), valA a1 r_a r_ai k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hkle : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hsplit : mk Dall = mk (denPa k) * ∏ i ∈ (Finset.range (m + 1)).erase k, mk (denPa i) := by
        simp only [Dall, map_prod]; rw [← Finset.mul_prod_erase _ _ hk]
      rw [map_mul, map_prod, hsplit, hmk_numPa k hkle, hmk_denPa k hkle]
      have hu := hunits k hkle
      calc qA ^ (p * (3 * k + 1)) * termNum a1 r_a r_ai k *
            ∏ i ∈ (Finset.range (m + 1)).erase k, mk (denPa i)
          = qA ^ (p * (3 * k + 1)) * (termDen a1 r_ai k * Ring.inverse (termDen a1 r_ai k)) *
            termNum a1 r_a r_ai k * ∏ i ∈ (Finset.range (m + 1)).erase k, mk (denPa i) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
        _ = qA ^ (p * (3 * k + 1)) * termDen a1 r_ai k *
            (∏ i ∈ (Finset.range (m + 1)).erase k, mk (denPa i)) * valA a1 r_a r_ai k := by
            simp only [valA]; ring
    rw [hsum_eq] at hmk_zero
    exact hu_Dall.mul_right_eq_zero.mp hmk_zero
  have hS10 : ∑ k ∈ Finset.range (m + 1), valA a1 r0 1 k = 0 :=
    hS1_gen 0 r0 1 (by simp [r0]) (by simp) (fun k hk => (hden_units k (by omega)).2.1)
  have hS11 : ∑ k ∈ Finset.range (m + 1), valA a1 r1 r1_inv k = 0 :=
    hS1_gen 3 r1 r1_inv (by simp [r1, mul_comm]) (by simp [r1_inv, mul_comm])
      (fun k hk => (hden_units k (by omega)).2.2.2)
  -- Combine hS01, hS10, hS11, hval_quad, hval_mid to deduce ∑_{k=0}^{n1} valA a0 r0 1 k = 0!
  have hS00 : ∑ k ∈ Finset.range (n1 + 1), valA a0 r0 1 k = 0 := by
    have hsplit_00 : ∑ k ∈ Finset.range (n1 + 1), valA a0 r0 1 k =
        (∑ k ∈ Finset.range (m + 1), valA a0 r0 1 k) +
        (∑ k ∈ Finset.Ico (m + 1) (n1 + 1), valA a0 r0 1 k) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hsplit_01 : ∑ k ∈ Finset.range (n1 + 1), valA a0 r1 r1_inv k =
        (∑ k ∈ Finset.range (m + 1), valA a0 r1 r1_inv k) +
        (∑ k ∈ Finset.Ico (m + 1) (n1 + 1), valA a0 r1 r1_inv k) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hquad_sum : ∑ k ∈ Finset.range (m + 1),
        (valA a1 r1 r1_inv k - valA a1 r0 1 k - valA a0 r1 r1_inv k + valA a0 r0 1 k) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      exact (hval_quad k (by have := Finset.mem_range.mp hk; omega)).lin
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hS11, hS10] at hquad_sum
    have hmid_sum : ∑ k ∈ Finset.Ico (m + 1) (n1 + 1),
        (valA a0 r1 r1_inv k - valA a0 r0 1 k) = 0 :=
      Finset.sum_eq_zero hval_mid
    rw [Finset.sum_sub_distrib] at hmid_sum
    linear_combination hquad_sum - hmid_sum + hsplit_00 - hsplit_01 + hS01
  -- Finally relate mk ((hePoly p).eval (C c)) to mk D_he * ∑_{k=0}^{n1} valA a0 r0 1 k!
  have hev_he : mk ((hePoly p).eval (Polynomial.C c)) =
      ∑ k ∈ Finset.range (n1 + 1),
        mk (
          (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
          qPoch Polynomial.X (Polynomial.X ^ 2) k *
          qPoch Polynomial.X (Polynomial.X ^ 4) k *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
          Polynomial.X ^ (k * k + k) *
          (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))) := by
    simp only [hePoly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, map_sum]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n1 + 1 ≤ p),
      Finset.sum_eq_zero htail_zero, add_zero]
  have hrel : mk ((hePoly p).eval (Polynomial.C c)) * mk (1 - Polynomial.X) =
      mk D_he * ∑ k ∈ Finset.range (n1 + 1), valA a0 r0 1 k := by
    rw [hev_he, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hkle : k ≤ n1 := by have := Finset.mem_range.mp hk; omega
    have hklp : k ≤ p - 1 := by omega
    have hu := (hden_units k hkle).1
    have hD_split : mk D_he = termDen a0 1 k *
        mk (
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))) *
        cA ^ k := by
      simp only [D_he, termDen, a0, qA, cA, ciA, map_mul, map_sub, map_one, map_pow, map_prod,
        qPoch_map, mul_one]
      have h1 : ∏ j ∈ Finset.range (p - 1), (1 - qA ^ (2 * j + 2)) =
          qPoch (qA ^ 2) (qA ^ 2) k * ∏ j ∈ Finset.Ico k (p - 1), (1 - qA ^ (2 * j + 2)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hklp]
        congr 1; simp only [qPoch]; apply Finset.prod_congr rfl; intro j _
        rw [← pow_mul, ← pow_add]; congr 2; ring
      have h2 : ∏ j ∈ Finset.range (p - 1), (1 - qA ^ (4 * j + 4)) =
          qPoch (qA ^ 4) (qA ^ 4) k * ∏ j ∈ Finset.Ico k (p - 1), (1 - qA ^ (4 * j + 4)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hklp]
        congr 1; simp only [qPoch]; apply Finset.prod_congr rfl; intro j _
        rw [← pow_mul, ← pow_add]; congr 2; ring
      have h3 : ∏ j ∈ Finset.range (p - 1), (cA - qA ^ (4 * j + 4)) =
          cA ^ k * qPoch (ciA * qA * qA ^ 3) (qA ^ 4) k *
          ∏ j ∈ Finset.Ico k (p - 1), (cA - qA ^ (4 * j + 4)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hklp]
        congr 1; simp only [qPoch]
        rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc cA * (ciA * qA * qA ^ 3 * qA ^ (4 * j))
            = (cA * ciA) * (qA * qA ^ 3 * qA ^ (4 * j)) := by ring
          _ = qA ^ (4 * j + 4) := by rw [hcA_mul, one_mul]; ring
      have h4 : ∏ j ∈ Finset.range (p - 1), (1 - cA * qA ^ (4 * j + 4)) =
          qPoch (cA * qA * qA ^ 3) (qA ^ 4) k *
          ∏ j ∈ Finset.Ico k (p - 1), (1 - cA * qA ^ (4 * j + 4)) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hklp]
        congr 1; simp only [qPoch]; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul]; ring
      rw [h1, h2, h3, h4]
      have h2eq : qA * qA = qA ^ 2 := by ring
      rw [h2eq]; ring
    have hnum_rel : mk (
        (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
        qPoch Polynomial.X (Polynomial.X ^ 2) k *
        qPoch Polynomial.X (Polynomial.X ^ 4) k *
        Polynomial.X ^ (k * k + k) *
        (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1)))) *
        mk (1 - Polynomial.X) =
        cA ^ k * termNum a0 r0 1 k := by
      simp only [termNum, a0, r0, qA, cA, ciA, map_mul, map_sub, map_one, map_pow, map_prod,
        map_sum, qPoch_map, mul_one, hqA_mul_inv, one_pow]
      have hgeom : (∑ i ∈ Finset.range (6 * k + 1), qA ^ i) * (1 - qA) = 1 - qA * qA ^ (6 * k) := by
        have := geom_sum_mul qA (6 * k + 1)
        rw [pow_succ'] at this
        linear_combination -this
      have hp1 : ∏ j ∈ Finset.range k, (1 - cA * qA ^ (2 * j + 1)) = qPoch (cA * qA) (qA ^ 2) k := by
        simp only [qPoch]; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul]; ring
      have hp2 : ∏ j ∈ Finset.range k, (cA - qA ^ (2 * j + 1)) =
          cA ^ k * qPoch (ciA * qA) (qA ^ 2) k := by
        simp only [qPoch]
        rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mul_sub, mul_one, ← pow_mul]; congr 1; symm
        calc cA * (ciA * qA * qA ^ (2 * j)) = (cA * ciA) * (qA * qA ^ (2 * j)) := by ring
          _ = qA ^ (2 * j + 1) := by rw [hcA_mul, one_mul, pow_succ']
      rw [hp1, hp2]
      linear_combination qPoch qA (qA ^ 2) k * qPoch qA (qA ^ 4) k * qA ^ (k * k + k) *
        qPoch (cA * qA) (qA ^ 2) k * (cA ^ k * qPoch (ciA * qA) (qA ^ 2) k) * hgeom
    rw [hD_split]
    have hlhs_rearr : mk (
        (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
        qPoch Polynomial.X (Polynomial.X ^ 2) k *
        qPoch Polynomial.X (Polynomial.X ^ 4) k *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
        Polynomial.X ^ (k * k + k) *
        (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1))) *
        (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
        (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))) *
        mk (1 - Polynomial.X) =
        mk (
          (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
          qPoch Polynomial.X (Polynomial.X ^ 2) k *
          qPoch Polynomial.X (Polynomial.X ^ 4) k *
          Polynomial.X ^ (k * k + k) *
          (∏ j ∈ Finset.range k, (1 - Polynomial.C c * Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range k, (Polynomial.C c - Polynomial.X ^ (2 * j + 1)))) *
          mk (1 - Polynomial.X) *
        mk (
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4)))) := by
      simp only [map_mul]; ring
    rw [hlhs_rearr, hnum_rel]
    simp only [valA]
    calc cA ^ k * termNum a0 r0 1 k *
          mk ((∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
            (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
            (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
            (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4))))
        = (termDen a0 1 k * Ring.inverse (termDen a0 1 k)) * (cA ^ k * termNum a0 r0 1 k *
          mk ((∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
            (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
            (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.C c - Polynomial.X ^ (4 * j + 4))) *
            (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.C c * Polynomial.X ^ (4 * j + 4))))) := by
          rw [Ring.mul_inverse_cancel _ hu, one_mul]
      _ = _ := by ring
  rw [hS00, mul_zero] at hrel
  have hu1 : IsUnit (mk (1 - Polynomial.X)) := mk_isUnit _ (isCoprime_one_sub_X_phi p hp.ne_zero)
  exact hu1.mul_left_eq_zero.mp hrel

-- Step 1: (hePoly p).eval (X ^ p) = 0 in ℚ[X] and its image at c = q^(-p) is 0 in RF.
set_option maxHeartbeats 800000 in
lemma hePoly_eval_X_pow_eq_zero (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    (hePoly p).eval (Polynomial.X ^ p) = 0 := by
  set r := p / 4
  have hp_eq : p = 4 * r + 3 := by omega
  apply IsFractionRing.injective (Polynomial ℚ) RF
  rw [map_zero]
  -- Evaluate in RF and compare with gr_odd_zero r!
  have hodd := gr_odd_zero r
  -- Common denominator in RF:
  let D_rf : RF :=
    qPoch (rfQ ^ 2) (rfQ ^ 2) (p - 1) *
    qPoch (rfQ ^ 4) (rfQ ^ 4) (p - 1) *
    (∏ j ∈ Finset.range (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4))) *
    (∏ j ∈ Finset.range (p - 1), (1 - rfQ ^ (p + 4 * j + 4)))
  have hmap : algebraMap (Polynomial ℚ) RF ((hePoly p).eval (Polynomial.X ^ p)) =
      D_rf * ∑ k ∈ Finset.range (2 * r + 2),
        (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
        (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
          qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k) /
        (qPoch (rfQ ^ 4) (rfQ ^ 4) k * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
          qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k * qPoch (rfQ ^ 2) (rfQ ^ 2) k) *
        rfQ ^ (k * k + k) := by
    have hev_he_xp : (hePoly p).eval (Polynomial.X ^ p) =
        ∑ k ∈ Finset.range p,
          (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
          qPoch Polynomial.X (Polynomial.X ^ 2) k *
          qPoch Polynomial.X (Polynomial.X ^ 4) k *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
          Polynomial.X ^ (k * k + k) *
          (∏ j ∈ Finset.range k, (1 - Polynomial.X ^ p * Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.X ^ p - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ p * Polynomial.X ^ (4 * j + 4))) := by
      unfold hePoly
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [hev_he_xp, map_sum]
    -- Terms with k >= 2*r + 2 vanish because ∏_{j=0}^{k-1} (q^p - q^(2j+1)) has j = 2*r + 1 where 2j + 1 = p!
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * r + 2 ≤ p)]
    have htail : ∑ k ∈ Finset.Ico (2 * r + 2) p,
        algebraMap (Polynomial ℚ) RF (
          (∑ i ∈ Finset.range (6 * k + 1), Polynomial.X ^ i) *
          qPoch Polynomial.X (Polynomial.X ^ 2) k *
          qPoch Polynomial.X (Polynomial.X ^ 4) k *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4))) *
          Polynomial.X ^ (k * k + k) *
          (∏ j ∈ Finset.range k, (1 - Polynomial.X ^ p * Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.X ^ (2 * j + 1))) *
          (∏ j ∈ Finset.Ico k (p - 1), (Polynomial.X ^ p - Polynomial.X ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ p * Polynomial.X ^ (4 * j + 4)))) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk_ge : 2 * r + 1 < k := by have := Finset.mem_Ico.mp hk; omega
      have h0 : ∏ j ∈ Finset.range k, (Polynomial.X ^ p - Polynomial.X ^ (2 * j + 1) : Polynomial ℚ) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hk_ge)
        rw [show 2 * (2 * r + 1) + 1 = p by omega, sub_self]
      simp [h0]
    rw [htail, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hklp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
    simp only [map_mul, map_sub, map_one, map_pow, map_prod, map_sum, qPoch_map,
      RatFunc.algebraMap_X]
    have hgeom : ∑ i ∈ Finset.range (6 * k + 1), rfQ ^ i = (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) := by
      have hne : (1 : RF) - rfQ ≠ 0 := by simpa using rf_one_sub_zpow_ne_zero 1 (by omega)
      rw [eq_div_iff hne]
      have := geom_sum_mul rfQ (6 * k + 1)
      linear_combination -this
    have hp1 : ∏ j ∈ Finset.range k, (1 - rfQ ^ p * rfQ ^ (2 * j + 1)) =
        qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k := by
      simp only [qPoch]; apply Finset.prod_congr rfl; intro j _
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 2; omega
    have hp2 : ∏ j ∈ Finset.range k, (rfQ ^ p - rfQ ^ (2 * j + 1)) =
        rfQ ^ (p * k) * qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k := by
      simp only [qPoch]
      rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ p, ← zpow_natCast rfQ (2 * j),
        ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
      have : (p : ℤ) + (-(4 * (r : ℤ) + 2) + ((2 * j : ℕ) : ℤ)) = ((2 * j + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [this, zpow_natCast, zpow_natCast]
    have hd1 : qPoch (rfQ ^ 2) (rfQ ^ 2) (p - 1) =
        qPoch (rfQ ^ 2) (rfQ ^ 2) k * ∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (2 * j + 2)) := by
      simp only [qPoch]; rw [← Finset.prod_range_mul_prod_Ico _ hklp]
      congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, ← pow_add]; congr 2; ring
    have hd2 : qPoch (rfQ ^ 4) (rfQ ^ 4) (p - 1) =
        qPoch (rfQ ^ 4) (rfQ ^ 4) k * ∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (4 * j + 4)) := by
      simp only [qPoch]; rw [← Finset.prod_range_mul_prod_Ico _ hklp]
      congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, ← pow_add]; congr 2; ring
    have hd3 : ∏ j ∈ Finset.range (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4)) =
        rfQ ^ (p * k) * qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k *
        ∏ j ∈ Finset.Ico k (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4)) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hklp]
      congr 1; simp only [qPoch]
      rw [pow_mul, pow_eq_prod_range _ k, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← pow_mul, ← zpow_natCast rfQ p, ← zpow_natCast rfQ (4 * j),
        ← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero]
      have : (p : ℤ) + ((1 - 4 * (r : ℤ)) + ((4 * j : ℕ) : ℤ)) = ((4 * j + 4 : ℕ) : ℤ) := by push_cast; omega
      rw [this, zpow_natCast, zpow_natCast]
    have hd4 : ∏ j ∈ Finset.range (p - 1), (1 - rfQ ^ (p + 4 * j + 4)) =
        qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k *
        ∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ p * rfQ ^ (4 * j + 4)) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hklp]
      congr 1
      · simp only [qPoch]; apply Finset.prod_congr rfl; intro j _
        rw [← pow_mul, ← pow_add]; congr 2; omega
      · apply Finset.prod_congr rfl; intro j _; rw [← pow_add, add_assoc]
    have hne1 : qPoch (rfQ ^ 4) (rfQ ^ 4) k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
    have hne2 : qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [← pow_mul, ← zpow_natCast rfQ (4 * j), ← zpow_add₀ rfQ_ne_zero]
        exact rf_one_sub_zpow_ne_zero _ (by omega)
    have hne3 : qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
    have hne4 : qPoch (rfQ ^ 2) (rfQ ^ 2) k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [← pow_mul, ← pow_add, ← zpow_natCast]; exact rf_one_sub_zpow_ne_zero _ (by positivity)
    rw [hgeom, hp1, hp2]
    simp only [D_rf]
    rw [hd1, hd2, hd3, hd4]
    set P1 := qPoch (rfQ ^ 4) (rfQ ^ 4) k
    set P2 := qPoch (rfQ ^ (1 - 4 * (r : ℤ))) (rfQ ^ 4) k
    set P3 := qPoch (rfQ ^ (4 * r + 7)) (rfQ ^ 4) k
    set P4 := qPoch (rfQ ^ 2) (rfQ ^ 2) k
    have hPne : P1 * P2 * P3 * P4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4
    set N1 := (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) *
      (qPoch rfQ (rfQ ^ 2) k * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
        qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k)
    calc (1 - rfQ ^ (6 * k + 1)) / (1 - rfQ) * qPoch rfQ (rfQ ^ 2) k * qPoch rfQ (rfQ ^ 4) k *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (4 * j + 4))) *
          rfQ ^ (k * k + k) * qPoch (rfQ ^ (4 * r + 4)) (rfQ ^ 2) k *
          (rfQ ^ (p * k) * qPoch (rfQ ^ (-(4 * (r : ℤ) + 2))) (rfQ ^ 2) k) *
          (∏ j ∈ Finset.Ico k (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ p * rfQ ^ (4 * j + 4)))
        = (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (4 * j + 4))) *
          rfQ ^ (p * k) *
          (∏ j ∈ Finset.Ico k (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ p * rfQ ^ (4 * j + 4))) *
          N1 * rfQ ^ (k * k + k) := by simp only [N1]; ring
      _ = (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (2 * j + 2))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ (4 * j + 4))) *
          rfQ ^ (p * k) *
          (∏ j ∈ Finset.Ico k (p - 1), (rfQ ^ p - rfQ ^ (4 * j + 4))) *
          (∏ j ∈ Finset.Ico k (p - 1), (1 - rfQ ^ p * rfQ ^ (4 * j + 4))) *
          ((P1 * P2 * P3 * P4) * (N1 / (P1 * P2 * P3 * P4))) * rfQ ^ (k * k + k) := by
          rw [mul_div_cancel₀ _ hPne]
      _ = _ := by simp only [N1, P1, P2, P3, P4]; ring
  rw [hmap, hodd, mul_zero]

/-- Palindromic symmetry of hePoly: c^(2*(p-1)) * P(c⁻¹) = P(c) in RF! -/
lemma hePoly_eval_inv_eq_zero (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    ((hePoly p).map (algebraMap (Polynomial ℚ) RF)).eval (rfQ ^ (-(p : ℤ))) = 0 := by
  have hpal : ∀ x : RF, x ≠ 0 →
      x ^ (2 * (p - 1)) * ((hePoly p).map (algebraMap (Polynomial ℚ) RF)).eval x⁻¹ =
      ((hePoly p).map (algebraMap (Polynomial ℚ) RF)).eval x := by
    intro x hx
    simp only [hePoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hklp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
    have hx1 : x ^ k * ∏ j ∈ Finset.range k, (1 - x⁻¹ * rfQ ^ (2 * j + 1)) =
        ∏ j ∈ Finset.range k, (x - rfQ ^ (2 * j + 1)) := by
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    have hx2 : x ^ k * ∏ j ∈ Finset.range k, (x⁻¹ - rfQ ^ (2 * j + 1)) =
        ∏ j ∈ Finset.range k, (1 - x * rfQ ^ (2 * j + 1)) := by
      rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_inv_cancel₀ hx]
    have hx3 : x ^ (p - 1 - k) * ∏ j ∈ Finset.Ico k (p - 1), (x⁻¹ - rfQ ^ (4 * j + 4)) =
        ∏ j ∈ Finset.Ico k (p - 1), (1 - x * rfQ ^ (4 * j + 4)) := by
      rw [← Nat.card_Ico k (p - 1), ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_inv_cancel₀ hx]
    have hx4 : x ^ (p - 1 - k) * ∏ j ∈ Finset.Ico k (p - 1), (1 - x⁻¹ * rfQ ^ (4 * j + 4)) =
        ∏ j ∈ Finset.Ico k (p - 1), (x - rfQ ^ (4 * j + 4)) := by
      rw [← Nat.card_Ico k (p - 1), ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    have hexp : x ^ (2 * (p - 1)) = x ^ k * x ^ k * x ^ (p - 1 - k) * x ^ (p - 1 - k) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    simp only [RatFunc.algebraMap_X, map_pow]
    rw [hexp]
    calc x ^ k * x ^ k * x ^ (p - 1 - k) * x ^ (p - 1 - k) *
          (algebraMap (Polynomial ℚ) RF _ *
            (∏ j ∈ Finset.range k, (1 - x⁻¹ * rfQ ^ (2 * j + 1))) *
            (∏ j ∈ Finset.range k, (x⁻¹ - rfQ ^ (2 * j + 1))) *
            (∏ j ∈ Finset.Ico k (p - 1), (x⁻¹ - rfQ ^ (4 * j + 4))) *
            (∏ j ∈ Finset.Ico k (p - 1), (1 - x⁻¹ * rfQ ^ (4 * j + 4))))
        = algebraMap (Polynomial ℚ) RF _ *
          (x ^ k * ∏ j ∈ Finset.range k, (x⁻¹ - rfQ ^ (2 * j + 1))) *
          (x ^ k * ∏ j ∈ Finset.range k, (1 - x⁻¹ * rfQ ^ (2 * j + 1))) *
          (x ^ (p - 1 - k) * ∏ j ∈ Finset.Ico k (p - 1), (1 - x⁻¹ * rfQ ^ (4 * j + 4))) *
          (x ^ (p - 1 - k) * ∏ j ∈ Finset.Ico k (p - 1), (x⁻¹ - rfQ ^ (4 * j + 4))) := by ring
      _ = _ := by rw [hx1, hx2, hx3, hx4]
  have h0 : ((hePoly p).map (algebraMap (Polynomial ℚ) RF)).eval (rfQ ^ p) = 0 := by
    have := congr_arg (algebraMap (Polynomial ℚ) RF) (hePoly_eval_X_pow_eq_zero p hp hp4)
    rw [map_zero, ← Polynomial.eval_map_apply, map_pow, RatFunc.algebraMap_X] at this
    exact this
  have h1 := hpal (rfQ ^ p) (pow_ne_zero p rfQ_ne_zero)
  rw [h0] at h1
  have hinv : (rfQ ^ p)⁻¹ = rfQ ^ (-(p : ℤ)) := by rw [zpow_neg, zpow_natCast]
  rw [hinv] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ rfQ_ne_zero))

/-- Helper: if f ∈ (ℚ[q])[c] satisfies f(q^(-p)) = 0 in RF, then (X^p * c - 1) divides (X^p)^d * f. -/
lemma X_pow_mul_sub_one_dvd_of_eval_inv_zero (p : ℕ) (f : Polynomial (Polynomial ℚ))
    (hf : (f.map (algebraMap (Polynomial ℚ) RF)).eval (rfQ ^ (-(p : ℤ))) = 0) :
    (Polynomial.C (Polynomial.X ^ p) * Polynomial.X - 1) ∣
      Polynomial.C ((Polynomial.X ^ p) ^ f.natDegree) * f := by
  set d := f.natDegree
  -- Define g(u) = ∑_{i=0}^d (f.coeff i * (X^p)^(d - i)) * u^i so g(X^p * c) = (X^p)^d * f(c)
  let g : Polynomial (Polynomial ℚ) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i * (Polynomial.X ^ p) ^ (d - i)) * Polynomial.X ^ i
  have hg_comp : g.comp (Polynomial.C (Polynomial.X ^ p) * Polynomial.X) =
      Polynomial.C ((Polynomial.X ^ p) ^ d) * f := by
    have hcomp_sum : ∀ (s : Finset ℕ) (h : ℕ → Polynomial (Polynomial ℚ)) (q : Polynomial (Polynomial ℚ)),
        (∑ i ∈ s, h i).comp q = ∑ i ∈ s, (h i).comp q := by
      intro s h q
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]
    rw [hcomp_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← map_pow]
    rw [← mul_assoc (Polynomial.C (f.coeff i * (Polynomial.X ^ p) ^ (d - i))),
      ← map_mul, ← mul_assoc, ← map_mul]
    congr 1; congr 1
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hid, mul_comm]
  have hg1 : g.eval 1 = 0 := by
    apply IsFractionRing.injective (Polynomial ℚ) RF
    rw [map_zero]
    have hrf : algebraMap (Polynomial ℚ) RF (g.eval 1) =
        (rfQ ^ p) ^ d * (f.map (algebraMap (Polynomial ℚ) RF)).eval (rfQ ^ (-(p : ℤ))) := by
      simp only [g, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_sum, map_mul, map_pow,
        RatFunc.algebraMap_X]
      rw [Polynomial.eval_eq_sum_range' (p := f.map (algebraMap (Polynomial ℚ) RF)) (n := d + 1) (by
        calc (f.map (algebraMap (Polynomial ℚ) RF)).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
          _ < d + 1 := Nat.lt_succ_self d)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_map]
      have hpow : (rfQ ^ p) ^ d * (rfQ ^ (-(p : ℤ))) ^ i = (rfQ ^ p) ^ (d - i) := by
        rw [← zpow_natCast (rfQ ^ p) d, ← zpow_natCast rfQ p, ← zpow_mul,
          ← zpow_natCast (rfQ ^ (-(p : ℤ))) i, ← zpow_mul,
          ← zpow_add₀ rfQ_ne_zero, ← zpow_natCast (rfQ ^ (p : ℤ)) (d - i), ← zpow_mul]
        congr 1; push_cast; rw [Nat.cast_sub hid]; ring
      calc algebraMap (Polynomial ℚ) RF (f.coeff i) * (rfQ ^ p) ^ (d - i)
          = algebraMap (Polynomial ℚ) RF (f.coeff i) * ((rfQ ^ p) ^ d * (rfQ ^ (-(p : ℤ))) ^ i) := by
            rw [hpow]
        _ = (rfQ ^ p) ^ d * (algebraMap (Polynomial ℚ) RF (f.coeff i) * (rfQ ^ (-(p : ℤ))) ^ i) := by ring
    rw [hrf, hf, mul_zero]
  have hdvd : (Polynomial.X - Polynomial.C (1 : Polynomial ℚ)) ∣ g := by
    rw [Polynomial.dvd_iff_isRoot]
    exact hg1
  rcases hdvd with ⟨h, hh⟩
  refine ⟨h.comp (Polynomial.C (Polynomial.X ^ p) * Polynomial.X), ?_⟩
  rw [← hg_comp, hh, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_one]

/-- Combine Steps 1 and 2: phi(p)^4 divides (hePoly p).eval 1 in ℚ[X]. -/
theorem phi_pow4_dvd_hePoly_eval_one (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    phi p ^ 4 ∣ (hePoly p).eval 1 := by
  have h1 : Polynomial.C (phi p ^ 2) ∣ hePoly p :=
    C_dvd_of_forall_gt_eval_dvd (phi p ^ 2) (hePoly p).natDegree (hePoly p) le_rfl 1
      (fun c hc => phi_sq_dvd_hePoly_eval p hp hp4 c hc)
  rcases h1 with ⟨R, hR⟩
  have hphi2_ne : phi p ^ 2 ≠ 0 := pow_ne_zero 2 (phi_ne_zero p hp.one_lt.le)
  have hR_root : R.eval (Polynomial.X ^ p) = 0 := by
    have h0 := hePoly_eval_X_pow_eq_zero p hp hp4
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left hphi2_ne
  have hdvd1 : Polynomial.X - Polynomial.C (Polynomial.X ^ p) ∣ R :=
    Polynomial.dvd_iff_isRoot.mpr hR_root
  rcases hdvd1 with ⟨R1, hR1⟩
  have hR1_inv : (R1.map (algebraMap (Polynomial ℚ) RF)).eval (rfQ ^ (-(p : ℤ))) = 0 := by
    have h0 := hePoly_eval_inv_eq_zero p hp hp4
    rw [hR, hR1, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    have hphi_rf_ne : algebraMap (Polynomial ℚ) RF (phi p ^ 2) ≠ 0 := by
      intro h; exact hphi2_ne (IsFractionRing.injective (Polynomial ℚ) RF (by simpa using h))
    have hsub_ne : rfQ ^ (-(p : ℤ)) - algebraMap (Polynomial ℚ) RF (Polynomial.X ^ p) ≠ 0 := by
      rw [map_pow, RatFunc.algebraMap_X]
      intro h
      have h1 : rfQ ^ (2 * (p : ℤ)) = 1 := by
        have h2 : rfQ ^ (p : ℤ) * rfQ ^ (-(p : ℤ)) = rfQ ^ (p : ℤ) * rfQ ^ (p : ℤ) := by
          rw [zpow_natCast, sub_eq_zero.mp h]
        rw [← zpow_add₀ rfQ_ne_zero, ← zpow_add₀ rfQ_ne_zero, add_neg_cancel, zpow_zero] at h2
        simpa [two_mul] using h2.symm
      exact rf_one_sub_zpow_ne_zero (2 * (p : ℤ)) (by omega) (sub_eq_zero.mpr h1.symm)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hphi_rf_ne)).resolve_left hsub_ne
  rcases X_pow_mul_sub_one_dvd_of_eval_inv_zero p R1 hR1_inv with ⟨R2, hR2⟩
  have hmul : Polynomial.C ((Polynomial.X ^ p) ^ R1.natDegree) * hePoly p =
      Polynomial.C (phi p ^ 2) * (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) *
        (Polynomial.C (Polynomial.X ^ p) * Polynomial.X - 1) * R2 := by
    calc Polynomial.C ((Polynomial.X ^ p) ^ R1.natDegree) * hePoly p
        = Polynomial.C (phi p ^ 2) * (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) *
          (Polynomial.C ((Polynomial.X ^ p) ^ R1.natDegree) * R1) := by rw [hR, hR1]; ring
      _ = _ := by rw [hR2]; ring
  have hev1 := congr_arg (Polynomial.eval 1) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, mul_one] at hev1
  have hdvd_mul : phi p ^ 4 ∣ (Polynomial.X ^ p) ^ R1.natDegree * (hePoly p).eval 1 := by
    rw [hev1]
    have hf1 : phi p ∣ 1 - Polynomial.X ^ p :=
      (phi_dvd_X_pow_sub_one p).trans (by refine ⟨-1, by ring⟩)
    have hf2 : phi p ∣ Polynomial.X ^ p - 1 := phi_dvd_X_pow_sub_one p
    have h4 : phi p ^ 4 ∣ phi p ^ 2 * (1 - Polynomial.X ^ p) * (Polynomial.X ^ p - 1) := by
      rw [show phi p ^ 4 = phi p ^ 2 * phi p * phi p by ring]
      exact mul_dvd_mul (mul_dvd_mul dvd_rfl hf1) hf2
    exact h4.trans (dvd_mul_right _ _)
  have hcop : IsCoprime ((Polynomial.X ^ p) ^ R1.natDegree) (phi p ^ 4) :=
    (((isCoprime_X_phi p hp.one_lt.le).pow_left).pow_left).pow_right
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_mul

/-! ## Section 5: Evaluation at q = 1 and reduction to ZMod (p^4) -/

noncomputable def qIntZ (n : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range n, Polynomial.X ^ i

lemma qIntZ_eval_one (n : ℕ) : (qIntZ n).eval 1 = n := by
  simp [qIntZ, Polynomial.eval_finsetSum]

lemma one_sub_X_mul_qIntZ (n : ℕ) :
    (1 - Polynomial.X) * qIntZ n = 1 - Polynomial.X ^ n := by
  have := geom_sum_mul (Polynomial.X : Polynomial ℤ) n
  simp only [qIntZ]
  linear_combination -this

noncomputable def heNumZ (p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range p,
    qIntZ (6 * k + 1) *
    (∏ j ∈ Finset.range k, qIntZ (2 * j + 1)) ^ 3 *
    (∏ j ∈ Finset.range k, qIntZ (4 * j + 1)) *
    (∏ j ∈ Finset.Ico k (p - 1), qIntZ (2 * j + 2)) *
    (∏ j ∈ Finset.Ico k (p - 1), qIntZ (4 * j + 4)) ^ 3 *
    Polynomial.X ^ (k * k + k)

def heDenZ (p : ℕ) : ℤ :=
  (∏ j ∈ Finset.range (p - 1), ((2 * j + 2 : ℕ) : ℤ)) *
  (∏ j ∈ Finset.range (p - 1), ((4 * j + 4 : ℕ) : ℤ)) ^ 3

lemma hePoly_eval_one_eq (p : ℕ) (hp : 1 ≤ p) :
    (hePoly p).eval 1 =
      (1 - Polynomial.X) ^ (4 * (p - 1)) * (heNumZ p).map (Int.castRingHom ℚ) := by
  simp only [hePoly, heNumZ, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
    Polynomial.map_X, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  have hklp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
  have hqInt_map : ∀ n : ℕ, (qIntZ n).map (Int.castRingHom ℚ) =
      ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℚ) ^ i := by
    intro n; simp [qIntZ, Polynomial.map_sum]
  have hmul_q : ∀ n : ℕ, (1 - (Polynomial.X : Polynomial ℚ)) * (qIntZ n).map (Int.castRingHom ℚ) =
      1 - Polynomial.X ^ n := by
    intro n
    have := congr_arg (Polynomial.map (Int.castRingHom ℚ)) (one_sub_X_mul_qIntZ n)
    simpa using this
  have hp_odd : (1 - Polynomial.X) ^ k * ∏ j ∈ Finset.range k, (qIntZ (2 * j + 1)).map (Int.castRingHom ℚ) =
      qPoch Polynomial.X (Polynomial.X ^ 2) k := by
    simp only [qPoch]
    rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    rw [hmul_q, pow_succ', pow_mul]
  have hp_odd_raw : ∏ j ∈ Finset.range k, (1 - (Polynomial.X : Polynomial ℚ) ^ (2 * j + 1)) =
      qPoch Polynomial.X (Polynomial.X ^ 2) k := by
    simp only [qPoch]; apply Finset.prod_congr rfl; intro j _; rw [pow_succ', pow_mul]
  have hp_41 : (1 - Polynomial.X) ^ k * ∏ j ∈ Finset.range k, (qIntZ (4 * j + 1)).map (Int.castRingHom ℚ) =
      qPoch Polynomial.X (Polynomial.X ^ 4) k := by
    simp only [qPoch]
    rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    rw [hmul_q, pow_succ', pow_mul]
  have hp_22 : (1 - Polynomial.X) ^ (p - 1 - k) *
      ∏ j ∈ Finset.Ico k (p - 1), (qIntZ (2 * j + 2)).map (Int.castRingHom ℚ) =
      ∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (2 * j + 2)) := by
    rw [← Nat.card_Ico k (p - 1), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _; exact hmul_q _
  have hp_44 : (1 - Polynomial.X) ^ (p - 1 - k) *
      ∏ j ∈ Finset.Ico k (p - 1), (qIntZ (4 * j + 4)).map (Int.castRingHom ℚ) =
      ∏ j ∈ Finset.Ico k (p - 1), (1 - Polynomial.X ^ (4 * j + 4)) := by
    rw [← Nat.card_Ico k (p - 1), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _; exact hmul_q _
  have hexp : (1 - (Polynomial.X : Polynomial ℚ)) ^ (4 * (p - 1)) =
      ((1 - Polynomial.X) ^ k) ^ 3 * (1 - Polynomial.X) ^ k *
      (1 - Polynomial.X) ^ (p - 1 - k) * ((1 - Polynomial.X) ^ (p - 1 - k)) ^ 3 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [hp_odd_raw, hexp, hqInt_map, ← hp_odd, ← hp_41, ← hp_22, ← hp_44]
  ring

lemma p_pow4_dvd_heNumZ_eval_one (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    ((p : ℤ) ^ 4) ∣ (heNumZ p).eval 1 := by
  have h1 := phi_pow4_dvd_hePoly_eval_one p hp hp4
  rw [hePoly_eval_one_eq p hp.one_lt.le] at h1
  have hcop : IsCoprime ((1 - Polynomial.X) ^ (4 * (p - 1))) (phi p ^ 4) :=
    ((isCoprime_one_sub_X_phi p hp.ne_zero).pow_left).pow_right
  have h2 : phi p ^ 4 ∣ (heNumZ p).map (Int.castRingHom ℚ) := hcop.symm.dvd_of_dvd_mul_left h1
  have hmon : (phiZ p ^ 4).Monic := (phiZ_monic p hp.one_lt.le).pow 4
  have h2' : (phiZ p ^ 4).map (Int.castRingHom ℚ) ∣ (heNumZ p).map (Int.castRingHom ℚ) := by
    simpa [Polynomial.map_pow, phiZ_map] using h2
  have hmod0 : ((heNumZ p) %ₘ (phiZ p ^ 4)).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic _ hmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr h2'
  have hmodZ : (heNumZ p) %ₘ (phiZ p ^ 4) = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod0)
  have hdvdZ : phiZ p ^ 4 ∣ heNumZ p :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmodZ
  rcases hdvdZ with ⟨Q, hQ⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, phiZ_eval_one] at hev
  exact ⟨Q.eval 1, hev⟩

lemma heSum_eq_div (p : ℕ) (hp : 1 ≤ p) :
    heSum p = (((heNumZ p).eval (1 : ℤ) : ℤ) : ℚ) / (heDenZ p : ℚ) := by
  have hden_ne : (heDenZ p : ℚ) ≠ 0 := by
    simp only [heDenZ, Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast]
    refine mul_ne_zero ?_ (pow_ne_zero 3 ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [eq_div_iff hden_ne]
  simp only [heSum, heNumZ, heDenZ, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_X, qIntZ_eval_one, one_pow,
    mul_one, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk
  have hklp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
  have hp_half : (2 : ℚ) ^ k * poch (1 / 2 : ℚ) k = ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℚ) := by
    simp only [poch]
    rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    push_cast; ring
  have hp_quar : (4 : ℚ) ^ k * poch (1 / 4 : ℚ) k = ∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ) := by
    simp only [poch]
    rw [pow_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    push_cast; ring
  have hp_fac2 : ∀ k : ℕ, (2 : ℚ) ^ k * (Nat.factorial k : ℚ) = ∏ j ∈ Finset.range k, ((2 * j + 2 : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; ring
  have hp_fac4 : ∀ k : ℕ, (4 : ℚ) ^ k * (Nat.factorial k : ℚ) = ∏ j ∈ Finset.range k, ((4 * j + 4 : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; ring
  have hsplit2 : ∏ j ∈ Finset.range (p - 1), ((2 * j + 2 : ℕ) : ℚ) =
      (∏ j ∈ Finset.range k, ((2 * j + 2 : ℕ) : ℚ)) *
      ∏ j ∈ Finset.Ico k (p - 1), ((2 * j + 2 : ℕ) : ℚ) :=
    (Finset.prod_range_mul_prod_Ico _ hklp).symm
  have hsplit4 : ∏ j ∈ Finset.range (p - 1), ((4 * j + 4 : ℕ) : ℚ) =
      (∏ j ∈ Finset.range k, ((4 * j + 4 : ℕ) : ℚ)) *
      ∏ j ∈ Finset.Ico k (p - 1), ((4 * j + 4 : ℕ) : ℚ) :=
    (Finset.prod_range_mul_prod_Ico _ hklp).symm
  rw [hsplit2, hsplit4, mul_pow, ← hp_half, ← hp_quar, ← hp_fac2 k, ← hp_fac4 k]
  have hfk_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4k : (4 : ℚ) ^ k = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  rw [h4k]
  field_simp [hfk_ne]
  push_cast; ring

lemma heDenZ_not_dvd (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) : ¬ (p : ℤ) ∣ heDenZ p := by
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h; have : p ∣ 2 := Int.ofNat_dvd.mp h; have := Nat.le_of_dvd (by omega) this; omega
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have h4' : p ∣ 4 := Int.ofNat_dvd.mp h
    have hle : p ≤ 4 := Nat.le_of_dvd (by omega) h4'
    have hp3 : p = 3 := by omega
    subst hp3; norm_num at h4'
  have hprod2 : ¬ (p : ℤ) ∣ ∏ j ∈ Finset.range (p - 1), ((2 * j + 2 : ℕ) : ℤ) := by
    intro hdvd
    rcases (hp_primeZ.dvd_finsetProd_iff _).mp hdvd with ⟨j, hj, hjd⟩
    have hj' := Finset.mem_range.mp hj
    have hmul : (p : ℤ) ∣ 2 * ((j + 1 : ℕ) : ℤ) := by
      have heq : ((2 * j + 2 : ℕ) : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [← heq]
    have hjp := (hp_primeZ.dvd_or_dvd hmul).resolve_left h2
    have : p ∣ j + 1 := Int.ofNat_dvd.mp hjp
    have := Nat.le_of_dvd (by omega) this; omega
  have hprod4 : ¬ (p : ℤ) ∣ ∏ j ∈ Finset.range (p - 1), ((4 * j + 4 : ℕ) : ℤ) := by
    intro hdvd
    rcases (hp_primeZ.dvd_finsetProd_iff _).mp hdvd with ⟨j, hj, hjd⟩
    have hj' := Finset.mem_range.mp hj
    have hmul : (p : ℤ) ∣ 4 * ((j + 1 : ℕ) : ℤ) := by
      have heq : ((4 * j + 4 : ℕ) : ℤ) = 4 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [← heq]
    have hjp := (hp_primeZ.dvd_or_dvd hmul).resolve_left h4
    have : p ∣ j + 1 := Int.ofNat_dvd.mp hjp
    have := Nat.le_of_dvd (by omega) this; omega
  intro hdvd
  rcases hp_primeZ.dvd_or_dvd hdvd with h | h
  · exact hprod2 h
  · exact hprod4 (hp_primeZ.dvd_of_dvd_pow h)

lemma ratMod_eq_zero_of_div (p : ℕ) (hp : p.Prime) (q : ℚ) (N D : ℤ)
    (hq : q = (N : ℚ) / (D : ℚ)) (hN : ((p : ℤ) ^ 4) ∣ N) (hD : ¬ (p : ℤ) ∣ D) :
    ratMod p q = 0 := by
  have hD_ne : D ≠ 0 := by intro h; rw [h] at hD; exact hD (dvd_zero _)
  have hcross : q.num * D = N * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den, hq]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hDq_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    have h2 : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
      rwa [div_eq_div_iff hden_ne hDq_ne] at h1
    exact_mod_cast h2
  have hcop : IsCoprime D ((p : ℤ) ^ 4) := by
    have hp_cop : Nat.Coprime D.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr (fun h => hD (Int.natCast_dvd.mpr h))).symm
    have hpow : Nat.Coprime D.natAbs (p ^ 4) := hp_cop.pow_right 4
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpow))
  have hnum_dvd : ((p : ℤ) ^ 4) ∣ q.num := by
    have h1 : ((p : ℤ) ^ 4) ∣ q.num * D := by
      rw [hcross]; exact dvd_mul_of_dvd_left hN _
    exact hcop.symm.dvd_of_dvd_mul_right h1
  have hnum0 : (q.num : ZMod (p ^ 4)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hnum_dvd
  simp [ratMod, hnum0]

end OMA.P_arxiv_2111_07595


namespace WeiPrimeBridge

open OMA.S_arxiv_2111_07595
open OMA.P_arxiv_2111_07595
open Polynomial Finset

noncomputable def rqint (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i

noncomputable def ratil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, (rqint (2 * j + 1)) ^ 3 * rqint (4 * j + 1)

noncomputable def rdtil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, rqint (2 * j + 2) * (rqint (4 * j + 4)) ^ 3

noncomputable def rDtil (n : ℕ) : ℤ[X] := ∏ k ∈ Finset.range n, rdtil k

noncomputable def rNtil (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n,
    rqint (6 * k + 1) * ratil k * (X : ℤ[X]) ^ (k ^ 2 + k) *
      ∏ k' ∈ Finset.range n \ {k}, rdtil k'

noncomputable def rRem (n k : ℕ) : ℤ[X] :=
  (∏ j ∈ Finset.Ico k (n - 1), rqint (2 * j + 2)) *
    (∏ j ∈ Finset.Ico k (n - 1), rqint (4 * j + 4)) ^ 3

lemma rqint_eq_qIntZ (n : ℕ) : rqint n = qIntZ n := rfl

lemma rqint_eq_phiZ (n : ℕ) : rqint n = phiZ n := rfl

lemma ratil_eq (k : ℕ) :
    ratil k = (∏ j ∈ Finset.range k, qIntZ (2 * j + 1)) ^ 3 *
      ∏ j ∈ Finset.range k, qIntZ (4 * j + 1) := by
  simp only [ratil, Finset.prod_mul_distrib, Finset.prod_pow, rqint_eq_qIntZ]

lemma rqint_ne_zero (m : ℕ) (hm : 1 ≤ m) : rqint m ≠ 0 := by
  rw [rqint_eq_phiZ]
  exact (phiZ_monic m hm).ne_zero

lemma rdtil_ne_zero (k : ℕ) : rdtil k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact mul_ne_zero (rqint_ne_zero _ (by omega))
    (pow_ne_zero 3 (rqint_ne_zero _ (by omega)))

lemma rdtil_split {n k : ℕ} (hk : k ≤ n - 1) :
    rdtil (n - 1) = rdtil k * rRem n k := by
  simp only [rdtil, rRem, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact (Finset.prod_range_mul_prod_Ico _ hk).symm

lemma rDtil_succ (m : ℕ) :
    rDtil (m + 1) = (∏ r ∈ Finset.range m, rdtil r) * rdtil m := by
  simp only [rDtil, Finset.prod_range_succ]

lemma rerased {n k : ℕ} (hk : k ∈ Finset.range n) :
    (∏ k' ∈ Finset.range n \ {k}, rdtil k') =
      (∏ r ∈ Finset.range (n - 1), rdtil r) * rRem n k := by
  have hklt : k < n := Finset.mem_range.mp hk
  have hErase : rdtil k * (∏ k' ∈ Finset.range n \ {k}, rdtil k') = rDtil n := by
    simpa only [rDtil, Finset.sdiff_singleton_eq_erase] using
      (Finset.mul_prod_erase (Finset.range n) rdtil hk)
  have hD : rDtil n = (∏ r ∈ Finset.range (n - 1), rdtil r) * rdtil (n - 1) := by
    have h := rDtil_succ (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  apply mul_left_cancel₀ (rdtil_ne_zero k)
  calc
    rdtil k * (∏ k' ∈ Finset.range n \ {k}, rdtil k') = rDtil n := hErase
    _ = (∏ r ∈ Finset.range (n - 1), rdtil r) * rdtil (n - 1) := hD
    _ = (∏ r ∈ Finset.range (n - 1), rdtil r) * (rdtil k * rRem n k) := by
      have hksplit : k ≤ n - 1 := by omega
      rw [rdtil_split (n := n) (k := k) hksplit]
    _ = rdtil k * ((∏ r ∈ Finset.range (n - 1), rdtil r) * rRem n k) := by ring

lemma rNtil_eq (n : ℕ) (hn : 0 < n) :
    rNtil n = (∏ r ∈ Finset.range (n - 1), rdtil r) * heNumZ n := by
  classical
  unfold rNtil heNumZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < n := Finset.mem_range.mp hk
  rw [rerased hk, ratil_eq]
  simp only [rRem, rqint_eq_qIntZ, pow_two]
  ring

lemma heNumZ_dvd (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    phiZ p ^ 4 ∣ heNumZ p := by
  have h1 := phi_pow4_dvd_hePoly_eval_one p hp hp4
  rw [hePoly_eval_one_eq p hp.one_lt.le] at h1
  have hcop : IsCoprime ((1 - Polynomial.X) ^ (4 * (p - 1))) (phi p ^ 4) :=
    ((isCoprime_one_sub_X_phi p hp.ne_zero).pow_left).pow_right
  have h2 : phi p ^ 4 ∣ (heNumZ p).map (Int.castRingHom ℚ) :=
    hcop.symm.dvd_of_dvd_mul_left h1
  have hmon : (phiZ p ^ 4).Monic := (phiZ_monic p hp.one_lt.le).pow 4
  have h2' : (phiZ p ^ 4).map (Int.castRingHom ℚ) ∣ (heNumZ p).map (Int.castRingHom ℚ) := by
    simpa [Polynomial.map_pow, phiZ_map] using h2
  have hmod0 : ((heNumZ p) %ₘ (phiZ p ^ 4)).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic _ hmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr h2'
  have hmodZ : (heNumZ p) %ₘ (phiZ p ^ 4) = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod0)
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmodZ

end WeiPrimeBridge

theorem OMA.solution : OMA.R_arxiv_2111_07595_R1.H1 := by
  intro p hp hp4
  obtain ⟨C, hC⟩ := WeiPrimeBridge.heNumZ_dvd p hp hp4
  let F : Polynomial ℤ := ∏ r ∈ Finset.range (p - 1), WeiPrimeBridge.rdtil r
  refine ⟨F * C, ?_⟩
  change WeiPrimeBridge.rNtil p = (WeiPrimeBridge.rqint p) ^ 4 * (F * C)
  rw [WeiPrimeBridge.rNtil_eq p hp.pos]
  change F * OMA.P_arxiv_2111_07595.heNumZ p =
    (OMA.P_arxiv_2111_07595.phiZ p) ^ 4 * (F * C)
  rw [hC]
  ring

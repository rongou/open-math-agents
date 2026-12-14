import OMAStatements.S_mo_229050
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_229050

theorem x3_qybe (K : Type) [CommRing K] (q qinv : K) (hq : q * qinv = 1) :
    satisfiesQYBE (jimboR q qinv) := by
  intro i j k r s t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> fin_cases s <;> fin_cases t <;>
    simp [jimboR, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (q - qinv) * hq | linear_combination (qinv - q) * hq


section X3
variable {K H : Type} [CommRing K] [Ring H] [Algebra K H]

def x3MS (q qinv : K) (a b c d : H) : Prop :=
  a * b = q • (b * a) ∧ a * c = q • (c * a) ∧ b * d = q • (d * b) ∧ c * d = q • (d * c) ∧
    b * c = c * b ∧ a * d - d * a = (q - qinv) • (b * c)

lemma x3_manin_iff (q qinv : K) (U : Fin 2 → Fin 2 → H) :
    satisfiesManinOq q qinv U ↔ x3MS q qinv (U 0 0) (U 0 1) (U 1 0) (U 1 1) := by
  simp only [satisfiesManinOq, x3MS, ← Algebra.smul_def]

lemma x3_rules (q qinv : K) (hq : q * qinv = 1) (a b c d : H) (h : x3MS q qinv a b c d) :
    b * a = qinv • (a * b) ∧ c * a = qinv • (a * c) ∧ d * b = qinv • (b * d) ∧
    d * c = qinv • (c * d) ∧ c * b = b * c ∧ d * a = a * d - (q - qinv) • (b * c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hq' : qinv * q = 1 := by rw [mul_comm, hq]
  refine ⟨?_, ?_, ?_, ?_, h5.symm, ?_⟩
  · rw [h1, smul_smul, hq', one_smul]
  · rw [h2, smul_smul, hq', one_smul]
  · rw [h3, smul_smul, hq', one_smul]
  · rw [h4, smul_smul, hq', one_smul]
  · rw [← h6]; abel

lemma x3_tails (q qinv : K) (hq : q * qinv = 1) (a b c d : H) (h : x3MS q qinv a b c d) :
    (∀ x, b * (a * x) = qinv • (a * (b * x))) ∧ (∀ x, c * (a * x) = qinv • (a * (c * x))) ∧
    (∀ x, d * (b * x) = qinv • (b * (d * x))) ∧ (∀ x, d * (c * x) = qinv • (c * (d * x))) ∧
    (∀ x, c * (b * x) = b * (c * x)) ∧
    (∀ x, d * (a * x) = a * (d * x) - (q - qinv) • (b * (c * x))) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := x3_rules q qinv hq a b c d h
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← mul_assoc, r1, smul_mul_assoc, mul_assoc]
  · rw [← mul_assoc, r2, smul_mul_assoc, mul_assoc]
  · rw [← mul_assoc, r3, smul_mul_assoc, mul_assoc]
  · rw [← mul_assoc, r4, smul_mul_assoc, mul_assoc]
  · rw [← mul_assoc, r5, mul_assoc]
  · rw [← mul_assoc, r6, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc]

lemma x3_rtt_iff (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H) :
    satisfiesRTT (jimboR q qinv) U ↔ satisfiesManinOq q qinv U := by
  rw [x3_manin_iff]
  have hq' : qinv * q = 1 := by rw [mul_comm, hq]
  constructor
  · intro h
    have e1 := h 0 0 0 1
    have e2 := h 1 0 0 0
    have e3 := h 1 0 1 1
    have e4 := h 1 1 0 1
    have e5 := h 0 1 1 0
    have e6 := h 1 0 1 0
    simp [jimboR, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub] at e1 e2 e3 e4 e5 e6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← e1, smul_smul, hq, one_smul]
    · rw [e2, smul_smul, hq, one_smul]
    · rw [e3, smul_smul, hq, one_smul]
    · rw [← e4, smul_smul, hq, one_smul]
    · rw [add_comm ((qinv - q) • _) _] at e5; exact add_right_cancel e5
    · rw [e6]; module
  · intro hM
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := x3_rules q qinv hq _ _ _ _ hM
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := x3_tails q qinv hq _ _ _ _ hM
    intro i j r s
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [jimboR, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub] <;>
      simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one, r1, r2, r3, r4, r5, r6, t1, t2, t3, t4, t5, t6] <;>
      match_scalars <;>
      first | ring1 | linear_combination hq | linear_combination -hq

lemma x3_central (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H)
    (hM : x3MS q qinv (U 0 0) (U 0 1) (U 1 0) (U 1 1)) :
    ∀ i j : Fin 2, qDet q U * U i j = U i j * qDet q U := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := x3_rules q qinv hq _ _ _ _ hM
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := x3_tails q qinv hq _ _ _ _ hM
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [qDet, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub] <;>
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one, r1, r2, r3, r4, r5, r6, t1, t2, t3, t4, t5, t6] <;>
    match_scalars <;>
    first | ring1 | linear_combination hq | linear_combination -hq | linear_combination q * hq |
      linear_combination -q * hq | linear_combination qinv * hq | linear_combination -qinv * hq

lemma x3_antipode (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H)
    (hM : x3MS q qinv (U 0 0) (U 0 1) (U 1 0) (U 1 1)) (hD : qDet q U = 1) :
    let SU : Fin 2 → Fin 2 → H := fun i j =>
      if i = 0 ∧ j = 0 then U 1 1
      else if i = 0 ∧ j = 1 then algebraMap K H (-qinv) * U 0 1
      else if i = 1 ∧ j = 0 then algebraMap K H (-q) * U 1 0
      else U 0 0
    (∀ i j, Finset.univ.sum (fun k => SU i k * U k j) = if i = j then 1 else 0) ∧
    (∀ i j, Finset.univ.sum (fun k => U i k * SU k j) = if i = j then 1 else 0) := by
  obtain ⟨r1, r2, r3, r4, r5, r6'⟩ := x3_rules q qinv hq _ _ _ _ hM
  obtain ⟨t1, t2, t3, t4, t5, t6'⟩ := x3_tails q qinv hq _ _ _ _ hM
  have dr : U 0 0 * U 1 1 = 1 + q • (U 0 1 * U 1 0) := by
    rw [← hD, qDet, Algebra.smul_def]; abel
  have dt : ∀ x, U 0 0 * (U 1 1 * x) = x + q • (U 0 1 * (U 1 0 * x)) := by
    intro x; rw [← mul_assoc, dr, add_mul, one_mul, smul_mul_assoc, mul_assoc]
  have r6 : U 1 1 * U 0 0 = 1 + qinv • (U 0 1 * U 1 0) := by rw [r6', dr]; module
  have t6 : ∀ x, U 1 1 * (U 0 0 * x) = x + qinv • (U 0 1 * (U 1 0 * x)) := by
    intro x; rw [← mul_assoc, r6, add_mul, one_mul, smul_mul_assoc, mul_assoc]
  intro SU
  refine ⟨?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [SU, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc] <;>
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one, r1, r2, r3, r4, r5, r6, t1, t2, t3, t4, t5, t6, dr, dt] <;>
    match_scalars <;>
    first | ring1 | linear_combination hq | linear_combination -hq | linear_combination q * hq |
      linear_combination -q * hq | linear_combination qinv * hq | linear_combination -qinv * hq

lemma x3_part5a (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H) (h : H → K)
    (hR : satisfiesRTT (jimboR q qinv) U) (hD : qDet q U = 1)
    (hadd : ∀ x y, h (x + y) = h x + h y) (hsm : ∀ c x, h (algebraMap K H c * x) = c * h x)
    (h1 : h 1 = 1)
    (hinv : algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
        algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
        algebraMap K H (h (U 0 1 * U 1 0)) * (U 1 1 * U 0 0) +
        algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0) =
        algebraMap K H (h (U 0 1 * U 1 0)))
    (hind : ∀ c0 c1 c2 c3 : K,
        algebraMap K H c0 + algebraMap K H c1 * (U 0 1 * U 0 0) +
          algebraMap K H c2 * (U 0 1 * U 1 0) +
          algebraMap K H c3 * (U 1 1 * U 1 0) = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) :
    (q + qinv) * h (U 0 1 * U 1 0) = -1 := by
  have hM := (x3_manin_iff q qinv U).mp ((x3_rtt_iff q qinv hq U).mp hR)
  obtain ⟨r1, r2, r3, r4, r5, r6'⟩ := x3_rules q qinv hq _ _ _ _ hM
  have dr : U 0 0 * U 1 1 = 1 + q • (U 0 1 * U 1 0) := by
    rw [← hD, qDet, Algebra.smul_def]; abel
  have r6 : U 1 1 * U 0 0 = 1 + qinv • (U 0 1 * U 1 0) := by rw [r6', dr]; module
  have had : h (U 0 0 * U 1 1) = 1 + q * h (U 0 1 * U 1 0) := by
    rw [dr, hadd, h1, Algebra.smul_def, hsm]
  rw [r6] at hinv
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hinv hind
  have key := hind 0 (h (U 0 0 * U 1 0)) (h (U 0 0 * U 1 1) + h (U 0 1 * U 1 0) * qinv)
    (h (U 0 1 * U 1 1)) (by linear_combination (norm := module) hinv)
  linear_combination key.2.2.1 - had

end X3


section X4
variable {K H : Type} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}

lemma x4_hsum {A B : Type} [AddCommGroup A] [AddCommGroup B] (h : A → B)
    (hadd : ∀ x y, h (x + y) = h x + h y) {ι : Type} (s : Finset ι)
    (f : ι → A) : h (∑ i ∈ s, f i) = ∑ i ∈ s, h (f i) :=
  map_sum (AddMonoidHom.mk' h hadd) f s

lemma x4_hm_right (h : H → K) (hadd : ∀ x y, h (x + y) = h x + h y)
    (hsm : ∀ c x, h (algebraMap K H c * x) = c * h x)
    (M : Matrix (Fin d) (Fin d) H) (A : Matrix (Fin d) (Fin d) K) :
    (M * A.map (algebraMap K H)).map h = M.map h * A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [x4_hsum h hadd]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.commutes, hsm, mul_comm]

lemma x4_hm_left (h : H → K) (hadd : ∀ x y, h (x + y) = h x + h y)
    (hsm : ∀ c x, h (algebraMap K H c * x) = c * h x)
    (M : Matrix (Fin d) (Fin d) H) (A : Matrix (Fin d) (Fin d) K) :
    (A.map (algebraMap K H) * M).map h = A * M.map h := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [x4_hsum h hadd]
  exact Finset.sum_congr rfl fun k _ => hsm _ _

lemma x4_hm_alg (h : H → K) (hsm : ∀ c x, h (algebraMap K H c * x) = c * h x) (h1 : h 1 = 1)
    (A : Matrix (Fin d) (Fin d) K) : (A.map (algebraMap K H)).map h = A := by
  ext i j
  simp only [Matrix.map_apply]
  have := hsm (A i j) 1
  rw [mul_one, h1, mul_one] at this
  exact this

lemma x4_S_right (S : H → H) (hadd : ∀ x y, S (x + y) = S x + S y)
    (hsm : ∀ c x, S (algebraMap K H c * x) = algebraMap K H c * S x)
    (M : Matrix (Fin d) (Fin d) H) (A : Matrix (Fin d) (Fin d) K) :
    (M * A.map (algebraMap K H)).map S = M.map S * A.map (algebraMap K H) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [x4_hsum S hadd]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.commutes, hsm, Algebra.commutes]

lemma x4_S_left (S : H → H) (hadd : ∀ x y, S (x + y) = S x + S y)
    (hsm : ∀ c x, S (algebraMap K H c * x) = algebraMap K H c * S x)
    (M : Matrix (Fin d) (Fin d) H) (A : Matrix (Fin d) (Fin d) K) :
    (A.map (algebraMap K H) * M).map S = A.map (algebraMap K H) * M.map S := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [x4_hsum S hadd]
  exact Finset.sum_congr rfl fun k _ => hsm _ _

lemma x4_comm3 (x y : H) (c : K) : x * algebraMap K H c * y = algebraMap K H c * (x * y) := by
  rw [← Algebra.commutes, mul_assoc]

lemma x4_maschke (U : Matrix (Fin d) (Fin d) H) (S : H → H) (h : H → K)
    (hS : isMatrixCorepWithAntipode (K := K) U S) (hH : isNormalizedRightHaarOn U S h)
    (P : Matrix (Fin d) (Fin d) K) (hP : isInvariantProj U P) :
    ∃ Q : Fin d → Fin d → K, isIntertwinerProj U P Q := by
  obtain ⟨Sadd, Ssm, SU1, SU2⟩ := hS
  obtain ⟨hadd, hsm, h1, hinv⟩ := hH
  obtain ⟨Pidem, Pinv⟩ := hP
  set SU : Matrix (Fin d) (Fin d) H := U.map S with hSU
  set Pa : Matrix (Fin d) (Fin d) H := P.map (algebraMap K H) with hPa
  have e1 : SU * U = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact SU1 i j
  have e2 : U * SU = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact SU2 i j
  have eInv : U * Pa = Pa * U * Pa := by
    ext i j
    simp only [Matrix.mul_apply, Finset.sum_mul, Pa, Matrix.map_apply]
    rw [Pinv i j, Finset.sum_comm]
  have eS : SU * Pa = Pa * SU * Pa := by
    have : (U * Pa).map S = (Pa * U * Pa).map S := by rw [← eInv]
    rw [x4_S_right S Sadd Ssm, x4_S_right S Sadd Ssm, x4_S_left S Sadd Ssm] at this
    exact this
  set Q : Matrix (Fin d) (Fin d) K := (SU * Pa * U).map h with hQ
  have hQe : ∀ i j, Q i j = ∑ r, ∑ s, P r s * h (S (U i r) * U s j) := by
    intro i j
    simp only [Q, Matrix.map_apply, Matrix.mul_apply, Finset.sum_mul, SU, Pa]
    simp_rw [x4_hsum h hadd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← Algebra.commutes, mul_assoc, hsm]
  let Mrs : Fin d → Fin d → Matrix (Fin d) (Fin d) K := fun r s =>
    Matrix.of fun a b => h (S (U a r) * U s b)
  have hHaar : ∀ r s, SU * (Mrs r s).map (algebraMap K H) * U = (Mrs r s).map (algebraMap K H) := by
    intro r s
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul, SU, Mrs]
    rw [← hinv i r s j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact x4_comm3 _ _ _
  have hQdec : Q.map (algebraMap K H) = ∑ r, ∑ s, P r s • (Mrs r s).map (algebraMap K H) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, hQe, map_sum, map_mul,
      Mrs, Matrix.of_apply]
    simp only [Algebra.smul_def]
  have hkey : SU * Q.map (algebraMap K H) * U = Q.map (algebraMap K H) := by
    rw [hQdec, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hHaar]
  have hUQ : U * Q.map (algebraMap K H) = Q.map (algebraMap K H) * U := by
    calc U * Q.map (algebraMap K H) = U * (SU * Q.map (algebraMap K H) * U) := by rw [hkey]
      _ = (U * SU) * Q.map (algebraMap K H) * U := by simp only [Matrix.mul_assoc]
      _ = Q.map (algebraMap K H) * U := by rw [e2, Matrix.one_mul]
  have hQP : Q * P = P := by
    have hh : SU * Pa * U * Pa = Pa := by
      calc SU * Pa * U * Pa = SU * (Pa * U * Pa) := by simp only [Matrix.mul_assoc]
        _ = SU * (U * Pa) := by rw [← eInv]
        _ = Pa := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
    rw [← x4_hm_right h hadd hsm, ← hPa, hh, hPa, x4_hm_alg h hsm h1]
  have hPQ : P * Q = Q := by
    rw [hQ, ← x4_hm_left h hadd hsm]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← eS]
  have hQQ : Q * Q = Q := by
    conv_lhs => rw [hQ]
    rw [← x4_hm_right h hadd hsm, Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, Matrix.mul_assoc SU,
      hPa, ← Matrix.map_mul (f := algebraMap K H), hPQ, hkey, x4_hm_alg h hsm h1]
  refine ⟨Q, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun hQQ i) j; rwa [Matrix.mul_apply] at this
  · have := congrFun (congrFun hQP i) j; rwa [Matrix.mul_apply] at this
  · have := congrFun (congrFun hPQ i) j; rwa [Matrix.mul_apply] at this
  · have := congrFun (congrFun hUQ i) j
    simpa only [Matrix.mul_apply, Matrix.map_apply] using this

end X4

set_option maxHeartbeats 8000000 in
lemma x4_c4_haar : ∀ i r s j : Fin 2,
    Finset.univ.sum (fun a => Finset.univ.sum (fun b =>
      algebraMap ℚ (Fin 4 → ℚ) (haar_C4 (S_C4 (U_C4 a r) * U_C4 s b)) *
        (S_C4 (U_C4 i a) * U_C4 b j))) =
    algebraMap ℚ (Fin 4 → ℚ) (haar_C4 (S_C4 (U_C4 i r) * U_C4 s j)) := by
  intro i r s j; funext g
  fin_cases i <;> fin_cases r <;> fin_cases s <;> fin_cases j <;> fin_cases g <;>
    simp [S_C4, U_C4, haar_C4, Fin.sum_univ_two] <;> norm_num

lemma x4_c4 : (∀ i j : Fin 2, U_C4 i j ≠ 0) ∧
      satisfiesRTT (jimboR (1 : ℚ) 1) U_C4 ∧
      qDet (1 : ℚ) U_C4 = 1 ∧
      isMatrixCorepWithAntipode (K := ℚ) U_C4 S_C4 ∧
      isNormalizedRightHaarOn U_C4 S_C4 haar_C4 := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    · have := congrFun h 0; simp [U_C4] at this
    · have := congrFun h 1; simp [U_C4] at this
    · have := congrFun h 1; simp [U_C4] at this
    · have := congrFun h 0; simp [U_C4] at this
  · intro i j r s
    funext g
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> fin_cases g <;>
      simp [jimboR, U_C4, Fin.sum_univ_two]
  · funext g
    fin_cases g <;> simp [qDet, U_C4]
  · intro x y; funext g; simp [S_C4]
  · intro c x; funext g; simp [S_C4]
  · intro i j; funext g
    fin_cases i <;> fin_cases j <;> fin_cases g <;> simp [S_C4, U_C4, Fin.sum_univ_two]
  · intro i j; funext g
    fin_cases i <;> fin_cases j <;> fin_cases g <;> simp [S_C4, U_C4, Fin.sum_univ_two]
  · intro x y; simp [haar_C4]; ring
  · intro c x; simp [haar_C4]; ring
  · simp [haar_C4]; norm_num
  · exact x4_c4_haar


abbrev x5z (u v : Fin 16) : Prop := (u.1 / 4) % 2 + (v.1 / 4) % 2 ≥ 2 ∨ u.1 / 8 + v.1 / 8 ≥ 2

abbrev x5k (u v : Fin 16) : ℕ := (v.1 % 4) * ((u.1 / 4) % 2 + u.1 / 8)

abbrev x5I (u v : Fin 16) : Fin 16 := (mulBasis16 u v).1

set_option maxHeartbeats 4000000 in
lemma x5_comb : ∀ u v c : Fin 16,
    ((x5z u v ∨ x5z (x5I u v) c) ↔ (x5z v c ∨ x5z u (x5I v c))) ∧
    (¬(x5z u v ∨ x5z (x5I u v) c) → x5I (x5I u v) c = x5I u (x5I v c) ∧
      (x5k u v + x5k (x5I u v) c) % 4 = (x5k v c + x5k u (x5I v c)) % 4) := by
  decide +kernel

def x5φ (z : ℚ × ℚ) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

lemma x5φ_mul (x y : ℚ × ℚ) : x5φ (qiMul x y) = x5φ x * x5φ y := by
  apply Complex.ext <;> simp [x5φ, qiMul]

lemma x5φ_add (x y : ℚ × ℚ) : x5φ (x + y) = x5φ x + x5φ y := by
  apply Complex.ext <;> simp [x5φ]

lemma x5φ_zero : x5φ (0, 0) = 0 := by
  apply Complex.ext <;> simp [x5φ]

lemma x5φ_inj {x y : ℚ × ℚ} (h : x5φ x = x5φ y) : x = y := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [x5φ] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma x5φ_sum {ι : Type} (s : Finset ι) (f : ι → ℚ × ℚ) :
    x5φ (∑ i ∈ s, f i) = ∑ i ∈ s, x5φ (f i) := by
  have h0 : x5φ 0 = 0 := x5φ_zero
  exact map_sum (AddMonoidHom.mk' x5φ x5φ_add) f s

lemma x5_pow4 (n : ℕ) : (-Complex.I) ^ n = (-Complex.I) ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
  have : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
  rw [this, one_pow, one_mul]

lemma x5φ_negI (k : ℕ) : x5φ (negIPow k) = (-Complex.I) ^ k := by
  rw [x5_pow4]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold negIPow
  generalize k % 4 = m at hk ⊢
  interval_cases m <;> apply Complex.ext <;> simp [x5φ, pow_succ]

lemma x5_T (u v : Fin 16) : x5φ (mulBasis16 u v).2 =
    if x5z u v then 0 else (-Complex.I) ^ (x5k u v) := by
  by_cases h : x5z u v
  · rw [if_pos h]; simp only [mulBasis16]
    split_ifs with h'
    · exact x5φ_zero
    · exact absurd h h'
  · rw [if_neg h]; simp only [mulBasis16]
    split_ifs with h'
    · exact absurd h' h
    · exact x5φ_negI _

lemma x5_basis (u v c w : Fin 16) :
    (if (mulBasis16 (mulBasis16 u v).1 c).1 = w then
      x5φ (mulBasis16 u v).2 * x5φ (mulBasis16 (mulBasis16 u v).1 c).2 else 0) =
    (if (mulBasis16 u (mulBasis16 v c).1).1 = w then
      x5φ (mulBasis16 v c).2 * x5φ (mulBasis16 u (mulBasis16 v c).1).2 else 0) := by
  obtain ⟨h1, h2⟩ := x5_comb u v c
  simp only [x5I] at h1 h2
  rw [x5_T, x5_T, x5_T, x5_T]
  by_cases hz : x5z u v ∨ x5z (mulBasis16 u v).1 c
  · have hz' := h1.mp hz
    rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;> simp [hz, hz']
  · have hz' : ¬ (x5z v c ∨ x5z u (mulBasis16 v c).1) := fun h => hz (h1.mpr h)
    obtain ⟨hI, hk⟩ := h2 hz
    rw [not_or] at hz hz'
    rw [if_neg hz.1, if_neg hz.2, if_neg hz'.1, if_neg hz'.2, ← pow_add, ← pow_add,
      x5_pow4 (x5k u v + _), x5_pow4 (x5k v c + _), hk, hI]

lemma x5_mulphi (x y : Fin 16 → ℚ × ℚ) (w : Fin 16) :
    x5φ (mul16 x y w) = ∑ u, ∑ v, if (mulBasis16 u v).1 = w then
      x5φ (x u) * x5φ (y v) * x5φ (mulBasis16 u v).2 else 0 := by
  simp only [mul16]
  rw [x5φ_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [x5φ_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [x5φ_mul, x5φ_mul]
  · exact x5φ_zero

lemma x5_coll (f : Fin 16 → Fin 16 → Fin 16) (A : Fin 16 → Fin 16 → ℂ) (B : Fin 16 → ℂ) :
    ∑ t, (∑ u, ∑ v, if f u v = t then A u v else 0) * B t = ∑ u, ∑ v, A u v * B (f u v) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma x5_collR (f : Fin 16 → Fin 16 → Fin 16) (A : Fin 16 → ℂ) (B : Fin 16 → Fin 16 → ℂ) :
    ∑ t, A t * (∑ v, ∑ c, if f v c = t then B v c else 0) = ∑ v, ∑ c, A (f v c) * B v c := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma x5_assoc (x y z : Fin 16 → ℚ × ℚ) : mul16 (mul16 x y) z = mul16 x (mul16 y z) := by
  funext w
  apply x5φ_inj
  rw [x5_mulphi, x5_mulphi]
  simp_rw [x5_mulphi]
  have L : (∑ t, ∑ c, if (mulBasis16 t c).1 = w then
      (∑ u, ∑ v, if (mulBasis16 u v).1 = t then
        x5φ (x u) * x5φ (y v) * x5φ (mulBasis16 u v).2 else 0) * x5φ (z c) *
        x5φ (mulBasis16 t c).2 else 0) =
      ∑ t, (∑ u, ∑ v, if (mulBasis16 u v).1 = t then
        x5φ (x u) * x5φ (y v) * x5φ (mulBasis16 u v).2 else 0) *
        (∑ c, if (mulBasis16 t c).1 = w then x5φ (z c) * x5φ (mulBasis16 t c).2 else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have R : (∑ u, ∑ t, if (mulBasis16 u t).1 = w then
      x5φ (x u) * (∑ v, ∑ c, if (mulBasis16 v c).1 = t then
        x5φ (y v) * x5φ (z c) * x5φ (mulBasis16 v c).2 else 0) *
        x5φ (mulBasis16 u t).2 else 0) =
      ∑ u, x5φ (x u) * ∑ t, (if (mulBasis16 u t).1 = w then x5φ (mulBasis16 u t).2 else 0) *
        (∑ v, ∑ c, if (mulBasis16 v c).1 = t then
          x5φ (y v) * x5φ (z c) * x5φ (mulBasis16 v c).2 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [L, R, x5_coll]
  simp_rw [x5_collR]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hb := x5_basis u v c w
  have e1 : x5φ (x u) * x5φ (y v) * x5φ (mulBasis16 u v).2 *
      (if (mulBasis16 (mulBasis16 u v).1 c).1 = w then
        x5φ (z c) * x5φ (mulBasis16 (mulBasis16 u v).1 c).2 else 0) =
      x5φ (x u) * x5φ (y v) * x5φ (z c) *
      (if (mulBasis16 (mulBasis16 u v).1 c).1 = w then
        x5φ (mulBasis16 u v).2 * x5φ (mulBasis16 (mulBasis16 u v).1 c).2 else 0) := by
    split_ifs <;> ring
  have e2 : x5φ (x u) * ((if (mulBasis16 u (mulBasis16 v c).1).1 = w then
        x5φ (mulBasis16 u (mulBasis16 v c).1).2 else 0) *
        (x5φ (y v) * x5φ (z c) * x5φ (mulBasis16 v c).2)) =
      x5φ (x u) * x5φ (y v) * x5φ (z c) *
      (if (mulBasis16 u (mulBasis16 v c).1).1 = w then
        x5φ (mulBasis16 v c).2 * x5φ (mulBasis16 u (mulBasis16 v c).1).2 else 0) := by
    split_ifs <;> ring
  rw [e1, e2, hb]

lemma x5_b0l : ∀ v : Fin 16, mulBasis16 0 v = (v, (1, 0)) := by decide +kernel

lemma x5_b0r : ∀ u : Fin 16, mulBasis16 u 0 = (u, (1, 0)) := by decide +kernel

lemma x5_one_phi (u : Fin 16) : x5φ (one16 u) = if u = 0 then 1 else 0 := by
  by_cases h : u = 0
  · subst h; apply Complex.ext <;> simp [one16, x5φ]
  · have : u.1 ≠ 0 := fun h' => h (Fin.ext h')
    simp only [one16, if_neg this, if_neg h]; exact x5φ_zero

lemma x5_φ10 : x5φ (1, 0) = 1 := by apply Complex.ext <;> simp [x5φ]

lemma x5_unit (x : Fin 16 → ℚ × ℚ) : mul16 one16 x = x ∧ mul16 x one16 = x := by
  constructor
  · funext w; apply x5φ_inj
    rw [x5_mulphi, Finset.sum_eq_single 0]
    · simp only [x5_b0l, x5_one_phi, if_pos rfl, x5_φ10, one_mul, mul_one]
      rw [Finset.sum_ite_eq']; simp
    · intro u _ hu
      apply Finset.sum_eq_zero; intro v _
      rw [x5_one_phi, if_neg hu]; simp
    · intro h; exact absurd (Finset.mem_univ 0) h
  · funext w; apply x5φ_inj
    rw [x5_mulphi, Finset.sum_comm, Finset.sum_eq_single 0]
    · simp only [x5_b0r, x5_one_phi, if_pos rfl, x5_φ10, one_mul, mul_one]
      rw [Finset.sum_ite_eq']; simp
    · intro v _ hv
      apply Finset.sum_eq_zero; intro u _
      rw [x5_one_phi, if_neg hv]; simp
    · intro h; exact absurd (Finset.mem_univ 0) h

lemma x5_c1 : mul16 (U16 0 1) (U16 0 0) ⟨12, by decide⟩ = (0, 0) := by decide +kernel
lemma x5_c2 : mul16 (U16 0 1) (U16 1 0) ⟨12, by decide⟩ = (1, 0) := by decide +kernel
lemma x5_c3 : mul16 (U16 1 1) (U16 0 0) ⟨12, by decide⟩ = (0, -1) := by decide +kernel
lemma x5_c4 : mul16 (U16 1 1) (U16 1 0) ⟨12, by decide⟩ = (0, 0) := by decide +kernel
lemma x5_c5 : one16 ⟨12, by decide⟩ = (0, 0) := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_ad : mul16 (U16 0 0) (U16 1 1) = one16 + smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) := by
  decide +kernel

lemma x5_noHaar : ¬ ∃ h : (Fin 16 → ℚ × ℚ) → ℚ × ℚ,
        (∀ x y, h (x + y) = h x + h y) ∧
        (∀ c x, h (smul16 c x) = qiMul c (h x)) ∧
        h one16 = (1, 0) ∧
        smul16 (h (mul16 (U16 0 0) (U16 1 0))) (mul16 (U16 0 1) (U16 0 0)) +
          smul16 (h (mul16 (U16 0 0) (U16 1 1))) (mul16 (U16 0 1) (U16 1 0)) +
          smul16 (h (mul16 (U16 0 1) (U16 1 0))) (mul16 (U16 1 1) (U16 0 0)) +
          smul16 (h (mul16 (U16 0 1) (U16 1 1))) (mul16 (U16 1 1) (U16 1 0)) =
          smul16 (h (mul16 (U16 0 1) (U16 1 0))) one16 := by
  rintro ⟨h, hadd, hsm, h1, hE⟩
  have v12 := congrFun hE ⟨12, by decide⟩
  have had : h (mul16 (U16 0 0) (U16 1 1)) = (1, 0) + qiMul (0, 1) (h (mul16 (U16 0 1) (U16 1 0))) := by
    rw [x5_ad, hadd, h1, hsm]
  simp only [Pi.add_apply, smul16, x5_c1, x5_c2, x5_c3, x5_c4, x5_c5, had] at v12
  generalize h (mul16 (U16 0 1) (U16 1 0)) = hb at v12
  obtain ⟨α, β⟩ := hb
  simp only [qiMul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at v12
  obtain ⟨e1, e2⟩ := v12
  ring_nf at e1 e2
  linarith

set_option maxHeartbeats 4000000 in
lemma x5_m1 : mul16 (U16 0 0) (U16 0 1) = smul16 (0, 1) (mul16 (U16 0 1) (U16 0 0)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m2 : mul16 (U16 0 0) (U16 1 0) = smul16 (0, 1) (mul16 (U16 1 0) (U16 0 0)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m3 : mul16 (U16 0 1) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 0 1)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m4 : mul16 (U16 1 0) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 1 0)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m5 : mul16 (U16 0 1) (U16 1 0) = mul16 (U16 1 0) (U16 0 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m6 : mul16 (U16 0 0) (U16 1 1) - mul16 (U16 1 1) (U16 0 0) =
    smul16 (0, 2) (mul16 (U16 0 1) (U16 1 0)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_m7 : mul16 (U16 0 0) (U16 1 1) - smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) = one16 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_a1 : ∀ i j : Fin 2,
    (Finset.univ.sum fun k : Fin 2 => mul16 (SU16 i k) (U16 k j)) =
      if i = j then one16 else 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma x5_a2 : ∀ i j : Fin 2,
    (Finset.univ.sum fun k : Fin 2 => mul16 (U16 i k) (SU16 k j)) =
      if i = j then one16 else 0 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_229050.main := by
  refine ⟨fun K _ q qinv hq => x3_qybe K q qinv hq, ?_, ?_, x4_c4, ?_, ?_⟩
  · intro K H _ _ _ q qinv hq U
    refine ⟨x3_rtt_iff q qinv hq U, fun hR => ?_⟩
    have hM := (x3_manin_iff q qinv U).mp ((x3_rtt_iff q qinv hq U).mp hR)
    exact ⟨x3_central q qinv hq U hM, fun hD => x3_antipode q qinv hq U hM hD⟩
  · intro K H _ _ _ d U S h hS hH P hP
    exact x4_maschke U S h hS hH P hP
  · intro K H _ _ _ q qinv hq U h hR hD hadd hsm h1 hinv hind
    exact x3_part5a q qinv hq U h hR hD hadd hsm h1 hinv hind
  · exact ⟨x5_assoc, x5_unit, x5_m1, x5_m2, x5_m3, x5_m4, x5_m5, x5_m6, x5_m7, x5_a1, x5_a2,
      x5_noHaar⟩

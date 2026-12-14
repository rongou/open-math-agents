import OMAStatements.S_mo_514014
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_514014

namespace OMA.P_mo_514014

lemma qi_ext {z w : Qi} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [Qi.mk.injEq]
  exact ⟨hre, him⟩

lemma qi_mul_comm (z w : Qi) : Qi.mul z w = Qi.mul w z := by
  apply qi_ext <;> simp [Qi.mul] <;> ring

lemma qi_mul_assoc (a b c : Qi) : Qi.mul (Qi.mul a b) c = Qi.mul a (Qi.mul b c) := by
  apply qi_ext <;> simp [Qi.mul] <;> ring

lemma qi_one_mul (z : Qi) : Qi.mul Qi.one z = z := by
  apply qi_ext <;> simp [Qi.mul, Qi.one]

lemma qi_mul_one (z : Qi) : Qi.mul z Qi.one = z := by
  apply qi_ext <;> simp [Qi.mul, Qi.one]

lemma qi_conj_conj (z : Qi) : z.conj.conj = z := by
  apply qi_ext <;> simp [Qi.conj]

lemma qi_mul_conj_eq (z : Qi) : Qi.mul z z.conj = ⟨z.norm, 0⟩ := by
  apply qi_ext <;> simp [Qi.mul, Qi.conj, Qi.norm] <;> ring

lemma fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

lemma fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  rcases i with ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

lemma mat3_cases {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j, P i j :=
  fin3_all (fin3_all h00 h01 h02) (fin3_all h10 h11 h12) (fin3_all h20 h21 h22)

lemma mat2_cases {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1)
    (h10 : P 1 0) (h11 : P 1 1) : ∀ i j, P i j :=
  fin2_all (fin2_all h00 h01) (fin2_all h10 h11)

lemma mat_ext {A B : Mat3} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j
  exact h i j

lemma vec_ext {u v : Vec3} (h : ∀ i, u i = v i) : u = v := by
  funext i
  exact h i

lemma matMul_assoc (A B C : Mat3) : matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mat_ext
  intro i j
  apply qi_ext <;> simp [matMul, Qi.add, Qi.mul] <;> ring

lemma matId_mul (A : Mat3) : matMul matId A = A := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matMul, matId, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]

lemma matMul_id (A : Mat3) : matMul A matId = A := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matMul, matId, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]

lemma matVec_id (v : Vec3) : matVec matId v = v := by
  apply vec_ext
  apply fin3_all <;> apply qi_ext <;>
    simp [matVec, matId, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]

lemma matVec_mul (A B : Mat3) (v : Vec3) : matVec (matMul A B) v = matVec A (matVec B v) := by
  apply vec_ext
  intro i
  apply qi_ext <;> simp [matVec, matMul, Qi.add, Qi.mul] <;> ring

lemma matConjT_conjT (A : Mat3) : matConjT (matConjT A) = A := by
  apply mat_ext
  intro i j
  apply qi_ext <;> simp [matConjT, Qi.conj]

lemma matConjT_mul (A B : Mat3) : matConjT (matMul A B) = matMul (matConjT B) (matConjT A) := by
  apply mat_ext
  intro i j
  apply qi_ext <;> simp [matConjT, matMul, Qi.add, Qi.mul, Qi.conj] <;> ring

lemma matConjT_id : matConjT matId = matId := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matConjT, matId, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff]

lemma matConjT_H_J : matConjT H_J = H_J := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matConjT, H_J, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff]

lemma H_J_mul_H_J : matMul H_J H_J = matId := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matMul, H_J, matId, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]

lemma matScale_one (A : Mat3) : matScale Qi.one A = A := by
  apply mat_ext
  intro i j
  exact qi_one_mul (A i j)

lemma matScale_scale (c d : Qi) (A : Mat3) :
    matScale c (matScale d A) = matScale (Qi.mul c d) A := by
  apply mat_ext
  intro i j
  simp [matScale, qi_mul_assoc]

lemma matMul_scale_left (c : Qi) (A B : Mat3) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  apply mat_ext
  intro i j
  apply qi_ext <;> simp [matMul, matScale, Qi.add, Qi.mul] <;> ring

lemma matConjT_scale_H_mul (c : Qi) (H g : Mat3) :
    matMul (matConjT (matScale c g)) (matMul H (matScale c g)) =
      matScale ⟨c.norm, 0⟩ (matMul (matConjT g) (matMul H g)) := by
  apply mat_ext
  intro i j
  apply qi_ext <;> simp [matConjT, matScale, matMul, Qi.add, Qi.mul, Qi.conj, Qi.norm] <;> ring

lemma matDet_id : matDet matId = Qi.one := by
  apply qi_ext <;> simp [matDet, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]

lemma matDet_H_J : matDet H_J = Qi.neg Qi.one := by
  apply qi_ext <;> simp [matDet, H_J, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]

lemma matDet_mul (A B : Mat3) : matDet (matMul A B) = Qi.mul (matDet A) (matDet B) := by
  apply qi_ext <;> simp [matDet, matMul, Qi.add, Qi.mul, Qi.neg] <;> ring

lemma matDet_conjT (A : Mat3) : matDet (matConjT A) = (matDet A).conj := by
  apply qi_ext <;> simp [matDet, matConjT, Qi.add, Qi.mul, Qi.neg, Qi.conj] <;> ring

lemma matDet_scale (c : Qi) (A : Mat3) :
    matDet (matScale c A) = Qi.mul (Qi.mul (Qi.mul c c) c) (matDet A) := by
  apply qi_ext <;> simp [matDet, matScale, Qi.add, Qi.mul, Qi.neg] <;> ring

def matAdj (A : Mat3) : Mat3 := fun i j =>
  let r1 : Fin 3 := if j = 0 then 1 else 0
  let r2 : Fin 3 := if j = 2 then 1 else 2
  let c1 : Fin 3 := if i = 0 then 1 else 0
  let c2 : Fin 3 := if i = 2 then 1 else 2
  let minor := Qi.add (Qi.mul (A r1 c1) (A r2 c2)) (Qi.neg (Qi.mul (A r1 c2) (A r2 c1)))
  if (i.val + j.val) % 2 = 0 then minor else Qi.neg minor

lemma matMul_adj_left (A : Mat3) : matMul (matAdj A) A = matScale (matDet A) matId := by
  apply mat_ext
  apply mat3_cases <;> apply qi_ext <;>
    simp [matMul, matAdj, matScale, matDet, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero,
      Fin.ext_iff] <;> ring

lemma matMul_inv_comm {A B : Mat3} (h : matMul A B = matId) : matMul B A = matId := by
  have hdet : Qi.mul (matDet B) (matDet A) = Qi.one := by
    rw [qi_mul_comm, ← matDet_mul, h, matDet_id]
  have hB : matScale (matDet A) B = matAdj A := by
    calc
      matScale (matDet A) B = matMul (matScale (matDet A) matId) B := by
        rw [matMul_scale_left, matId_mul]
      _ = matMul (matMul (matAdj A) A) B := by rw [matMul_adj_left]
      _ = matMul (matAdj A) (matMul A B) := by rw [matMul_assoc]
      _ = matAdj A := by rw [h, matMul_id]
  have hBA : matScale (matDet A) (matMul B A) = matScale (matDet A) matId := by
    rw [← matMul_scale_left, hB, matMul_adj_left]
  have hfinal := congrArg (matScale (matDet B)) hBA
  rw [matScale_scale, matScale_scale, hdet, matScale_one, matScale_one] at hfinal
  exact hfinal

lemma odd_of_dvd_mul {d a b : ℕ} (hd : d ∣ a * b) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    d % 2 = 1 := by
  rcases hd with ⟨k, hk⟩
  have hmul : (a * b) % 2 = 1 := by
    rw [Nat.mul_mod, ha, hb]
  rw [hk, Nat.mul_mod] at hmul
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · simp [h0] at hmul
  · exact h1

lemma isRatInt2_zero : isRatInt2 0 := by simp [isRatInt2]
lemma isRatInt2_one : isRatInt2 1 := by simp [isRatInt2]
lemma isRatInt2_neg_iff {q : ℚ} : isRatInt2 (-q) ↔ isRatInt2 q := by simp [isRatInt2]
lemma isRatInt2_neg {q : ℚ} (h : isRatInt2 q) : isRatInt2 (-q) := isRatInt2_neg_iff.mpr h

lemma isRatInt2_add {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) : isRatInt2 (a + b) :=
  odd_of_dvd_mul (Rat.add_den_dvd a b) ha hb

lemma isRatInt2_sub {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) : isRatInt2 (a - b) :=
  odd_of_dvd_mul (Rat.sub_den_dvd a b) ha hb

lemma isRatInt2_mul {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) : isRatInt2 (a * b) :=
  odd_of_dvd_mul (Rat.mul_den_dvd a b) ha hb

lemma isRatInt2_div_odd {n : ℤ} {d : ℕ} (hd : d % 2 = 1) : isRatInt2 ((n : ℚ) / d) := by
  rw [show (d : ℚ) = ((d : ℤ) : ℚ) by norm_cast, Rat.intCast_div_eq_divInt]
  have hdvdn : (Rat.divInt n (d : ℤ)).den ∣ d := Int.ofNat_dvd.mp (Rat.den_dvd n (d : ℤ))
  rcases hdvdn with ⟨k, hk⟩
  unfold isRatInt2
  rw [hk, Nat.mul_mod] at hd
  rcases Nat.mod_two_eq_zero_or_one (Rat.divInt n (d : ℤ)).den with h0 | h1
  · have h0' : (mkRat n d).den % 2 = 0 := h0
    simp [h0'] at hd
  · exact h1

lemma not_isRatInt2_half : ¬ isRatInt2 (1 / 2) := by
  intro h
  let q : ℚ := 1 / 2
  have h2q : 2 * q = 1 := by norm_num [q]
  have hq : q = (q.num : ℚ) / q.den := q.num_div_den.symm
  rw [hq] at h2q
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hq' : 2 * (q.num : ℚ) = q.den := by
    field_simp at h2q
    linarith
  have hz : 2 * q.num = (q.den : ℤ) := by exact_mod_cast hq'
  unfold isRatInt2 at h
  change q.den % 2 = 1 at h
  omega

lemma not_isRatInt2_neg_half : ¬ isRatInt2 (-1 / 2) := by
  intro h
  have h1 : (-1 / 2 : ℚ) = -(1 / 2) := by ring
  rw [h1, isRatInt2_neg_iff] at h
  exact not_isRatInt2_half h

lemma isRatInt2_of_sq_add_sq_eq_two_mul {u v w : ℚ}
    (hu : isRatInt2 u) (hv : isRatInt2 v) (hw : isRatInt2 w)
    (heq : u * u + v * v = 2 * w) :
    isRatInt2 ((u + v) / 2) ∧ isRatInt2 ((v - u) / 2) := by
  let A : ℤ := u.num * v.den
  let B : ℤ := v.num * u.den
  let C : ℕ := u.den * v.den
  have hu_pos : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hv_pos : (0 : ℚ) < v.den := by exact_mod_cast v.den_pos
  have hw_pos : (0 : ℚ) < w.den := by exact_mod_cast w.den_pos
  have hC_odd : C % 2 = 1 := by
    dsimp [C]
    rw [Nat.mul_mod]
    unfold isRatInt2 at hu hv
    rw [hu, hv]
  have hu_eq : u = (u.num : ℚ) / u.den := u.num_div_den.symm
  have hv_eq : v = (v.num : ℚ) / v.den := v.num_div_den.symm
  have hw_eq : w = (w.num : ℚ) / w.den := w.num_div_den.symm
  have hC0 : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos u.den_pos v.den_pos).ne'
  have hw0 : (w.den : ℚ) ≠ 0 := hw_pos.ne'
  have hq : ((A * A + B * B) * w.den : ℚ) = (2 * w.num * C * C : ℚ) := by
    have h1 : u * u + v * v = ((A * A + B * B : ℤ) : ℚ) / ((C : ℚ) * C) := by
      rw [hu_eq, hv_eq]
      dsimp [A, B, C]
      push_cast
      field_simp
    rw [h1, hw_eq] at heq
    have heq' : ((A * A + B * B : ℤ) : ℚ) * w.den = 2 * w.num * ((C : ℚ) * C) := by
      field_simp at heq
      push_cast at heq ⊢
      ring_nf at heq ⊢
      linarith
    push_cast at heq' ⊢
    ring_nf at heq' ⊢
    linarith
  have hz : (A * A + B * B) * (w.den : ℤ) = 2 * w.num * (C : ℤ) * (C : ℤ) := by
    exact_mod_cast hq
  have hw_odd : (w.den : ℤ) % 2 = 1 := by
    unfold isRatInt2 at hw
    omega
  have hsq_even : (A * A + B * B) % 2 = 0 := by
    have hmul : ((A * A + B * B) * (w.den : ℤ)) % 2 = 0 := by
      rw [hz, show 2 * w.num * (C : ℤ) * (C : ℤ) = 2 * (w.num * C * C) by ring]
      omega
    rw [Int.mul_emod, hw_odd] at hmul
    omega
  have hA2 : A * A % 2 = A % 2 := by
    rcases Int.emod_two_eq_zero_or_one A with hA | hA <;> simp [Int.mul_emod, hA]
  have hB2 : B * B % 2 = B % 2 := by
    rcases Int.emod_two_eq_zero_or_one B with hB | hB <;> simp [Int.mul_emod, hB]
  have hAB_sum_even : (A + B) % 2 = 0 := by
    have : (A * A + B * B) % 2 = (A * A % 2 + B * B % 2) % 2 := Int.add_emod _ _ _
    rw [hA2, hB2] at this
    omega
  have hAB_diff_even : (B - A) % 2 = 0 := by
    have : (A * A + B * B) % 2 = (A * A % 2 + B * B % 2) % 2 := Int.add_emod _ _ _
    rw [hA2, hB2] at this
    omega
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, A + B = 2 * k1 := ⟨(A + B) / 2, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, B - A = 2 * k2 := ⟨(B - A) / 2, by omega⟩
  have hplus : (u + v) / 2 = (k1 : ℚ) / C := by
    rw [hu_eq, hv_eq]
    have h1 : ((u.num : ℚ) / u.den + (v.num : ℚ) / v.den) / 2 = ((A : ℚ) + B) / (2 * (C : ℚ)) := by
      dsimp [A, B, C]
      push_cast
      field_simp
    have hAB_eq : (A : ℚ) + B = 2 * k1 := by exact_mod_cast hk1
    rw [h1, hAB_eq]
    field_simp
  have hminus : (v - u) / 2 = (k2 : ℚ) / C := by
    rw [hu_eq, hv_eq]
    have h1 : ((v.num : ℚ) / v.den - (u.num : ℚ) / u.den) / 2 = ((B : ℚ) - A) / (2 * (C : ℚ)) := by
      dsimp [A, B, C]
      push_cast
      field_simp
    have hBA_eq : (B : ℚ) - A = 2 * k2 := by exact_mod_cast hk2
    rw [h1, hBA_eq]
    field_simp
  rw [hplus, hminus]
  exact ⟨isRatInt2_div_odd hC_odd, isRatInt2_div_odd hC_odd⟩

lemma isInt2_zero : isInt2 Qi.zero := ⟨isRatInt2_zero, isRatInt2_zero⟩
lemma isInt2_one : isInt2 Qi.one := ⟨isRatInt2_one, isRatInt2_zero⟩
lemma isInt2_neg {z : Qi} (hz : isInt2 z) : isInt2 (Qi.neg z) :=
  ⟨isRatInt2_neg hz.1, isRatInt2_neg hz.2⟩
lemma isInt2_conj_iff {z : Qi} : isInt2 z.conj ↔ isInt2 z := by
  simp [isInt2, Qi.conj, isRatInt2_neg_iff]
lemma isInt2_add {z w : Qi} (hz : isInt2 z) (hw : isInt2 w) : isInt2 (Qi.add z w) :=
  ⟨isRatInt2_add hz.1 hw.1, isRatInt2_add hz.2 hw.2⟩
lemma isInt2_mul {z w : Qi} (hz : isInt2 z) (hw : isInt2 w) : isInt2 (Qi.mul z w) :=
  ⟨isRatInt2_sub (isRatInt2_mul hz.1 hw.1) (isRatInt2_mul hz.2 hw.2),
   isRatInt2_add (isRatInt2_mul hz.1 hw.2) (isRatInt2_mul hz.2 hw.1)⟩
lemma isInt2_pi : isInt2 pi := ⟨isRatInt2_one, isRatInt2_one⟩
lemma isInt2_lamInv : isInt2 lamInv := ⟨isRatInt2_neg isRatInt2_one, isRatInt2_one⟩

lemma isIntMat_mul {A B : Mat3} (hA : isIntMat A) (hB : isIntMat B) : isIntMat (matMul A B) := by
  intro i j
  exact isInt2_add (isInt2_add (isInt2_mul (hA i 0) (hB 0 j)) (isInt2_mul (hA i 1) (hB 1 j)))
    (isInt2_mul (hA i 2) (hB 2 j))

lemma part1a : Qi.add lam lam.conj = Qi.neg Qi.one := by
  apply qi_ext <;> simp [lam, Qi.add, Qi.conj, Qi.neg, Qi.one] <;> norm_num

lemma part1b : ∀ z : Qi, isInt2 (Qi.mul z lamInv) ↔ isInt2 (Qi.mul z pi) := by
  intro z
  have h1 : (Qi.mul z lamInv).re = -(Qi.mul z pi).im := by simp [Qi.mul, lamInv, pi]; ring
  have h2 : (Qi.mul z lamInv).im = (Qi.mul z pi).re := by simp [Qi.mul, lamInv, pi]; ring
  simp only [isInt2, h1, h2, isRatInt2_neg_iff, and_comm]

def piInv : Qi := ⟨1 / 2, -1 / 2⟩

lemma pi_mul_piInv : Qi.mul pi piInv = Qi.one := by
  apply qi_ext <;> simp [pi, piInv, Qi.mul, Qi.one] <;> norm_num

lemma piInv_mul_pi : Qi.mul piInv pi = Qi.one := by
  rw [qi_mul_comm, pi_mul_piInv]

lemma inU_inv {g : Mat3} (hg : inU H_J g) :
    let ginv := matMul H_J (matMul (matConjT g) H_J)
    matMul ginv g = matId ∧ matMul g ginv = matId ∧ inU H_J ginv := by
  intro ginv
  have hleft : matMul ginv g = matId := by
    dsimp [ginv]
    rw [matMul_assoc, matMul_assoc, hg, H_J_mul_H_J]
  have hright : matMul g ginv = matId := matMul_inv_comm hleft
  have hu : inU H_J ginv := by
    unfold inU
    have hconj : matConjT ginv = matMul H_J (matMul g H_J) := by
      dsimp [ginv]
      rw [matConjT_mul, matConjT_mul, matConjT_H_J, matConjT_conjT, matMul_assoc]
    rw [hconj]
    simp only [matMul_assoc]
    have hJJ : matMul H_J (matMul H_J (matMul (matConjT g) H_J)) = matMul (matConjT g) H_J := by
      rw [← matMul_assoc H_J H_J, H_J_mul_H_J, matId_mul]
    have hgr : matMul g (matMul H_J (matMul (matConjT g) H_J)) = matId := by
      simpa [ginv] using hright
    rw [hJJ, hgr, matMul_id]
  exact ⟨hleft, hright, hu⟩

lemma inU_stabs_inL1_iff {g : Mat3} (hg : inU H_J g) : stabs inL1 g ↔ isIntMat g := by
  obtain ⟨hleft, hright, hginvU⟩ := inU_inv hg
  let ginv := matMul H_J (matMul (matConjT g) H_J)
  constructor
  · intro hstab
    have hstab_inv : stabs inL1 ginv := by
      intro v
      have hv := hstab (matVec ginv v)
      have hvec : matVec g (matVec ginv v) = v := by
        rw [← matVec_mul, hright, matVec_id]
      rw [hvec] at hv
      exact hv.symm
    let e0 : Vec3
      | ⟨0, _⟩ => piInv
      | ⟨1, _⟩ => Qi.zero
      | ⟨2, _⟩ => Qi.zero
    let e1 : Vec3
      | ⟨0, _⟩ => Qi.zero
      | ⟨1, _⟩ => Qi.one
      | ⟨2, _⟩ => Qi.zero
    let e2 : Vec3
      | ⟨0, _⟩ => Qi.zero
      | ⟨1, _⟩ => Qi.zero
      | ⟨2, _⟩ => piInv
    have he0 : inL1 e0 := by
      refine ⟨?_, isInt2_zero, ?_⟩
      · have : Qi.mul (e0 0) pi = Qi.one := by simp [e0, piInv_mul_pi]
        rw [this]; exact isInt2_one
      · have : Qi.mul (e0 2) lamInv = Qi.zero := by
          apply qi_ext <;> simp [e0, Qi.mul, Qi.zero]
        rw [this]; exact isInt2_zero
    have he1 : inL1 e1 := by
      refine ⟨?_, isInt2_one, ?_⟩
      · have : Qi.mul (e1 0) pi = Qi.zero := by
          apply qi_ext <;> simp [e1, Qi.mul, Qi.zero]
        rw [this]; exact isInt2_zero
      · have : Qi.mul (e1 2) lamInv = Qi.zero := by
          apply qi_ext <;> simp [e1, Qi.mul, Qi.zero]
        rw [this]; exact isInt2_zero
    have he2 : inL1 e2 := by
      refine ⟨?_, isInt2_zero, ?_⟩
      · have : Qi.mul (e2 0) pi = Qi.zero := by
          apply qi_ext <;> simp [e2, Qi.mul, Qi.zero]
        rw [this]; exact isInt2_zero
      · rw [part1b]
        have : Qi.mul (e2 2) pi = Qi.one := by simp [e2, piInv_mul_pi]
        rw [this]; exact isInt2_one
    have hge0 := (hstab e0).mp he0
    have hge1 := (hstab e1).mp he1
    have hge2 := (hstab e2).mp he2
    have hgie0 := (hstab_inv e0).mp he0
    have hgie2 := (hstab_inv e2).mp he2
    have hcol0 : ∀ i, matVec g e0 i = Qi.mul (g i 0) piInv := by
      intro i; apply qi_ext <;> simp [matVec, e0, Qi.add, Qi.mul, Qi.zero]
    have hcol1 : ∀ i, matVec g e1 i = g i 1 := by
      intro i; apply qi_ext <;> simp [matVec, e1, Qi.add, Qi.mul, Qi.one, Qi.zero]
    have hcol2 : ∀ i, matVec g e2 i = Qi.mul (g i 2) piInv := by
      intro i; apply qi_ext <;> simp [matVec, e2, Qi.add, Qi.mul, Qi.zero]
    have hgicol0 : ∀ i, matVec ginv e0 i = Qi.mul (ginv i 0) piInv := by
      intro i; apply qi_ext <;> simp [matVec, e0, Qi.add, Qi.mul, Qi.zero]
    have hgicol2 : ∀ i, matVec ginv e2 i = Qi.mul (ginv i 2) piInv := by
      intro i; apply qi_ext <;> simp [matVec, e2, Qi.add, Qi.mul, Qi.zero]
    have h00 : isInt2 (g 0 0) := by
      have := hge0.1; rw [hcol0, qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this; exact this
    have h10 : isInt2 (g 1 0) := by
      have := hge0.2.1; rw [hcol0] at this
      have := isInt2_mul this isInt2_pi
      rwa [qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this
    have h20 : isInt2 (g 2 0) := by
      have := hge0.2.2; rw [part1b, hcol0, qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this; exact this
    have h11 : isInt2 (g 1 1) := by
      have := hge1.2.1; rw [hcol1] at this; exact this
    have h02 : isInt2 (g 0 2) := by
      have := hge2.1; rw [hcol2, qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this; exact this
    have h12 : isInt2 (g 1 2) := by
      have := hge2.2.1; rw [hcol2] at this
      have := isInt2_mul this isInt2_pi
      rwa [qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this
    have h22 : isInt2 (g 2 2) := by
      have := hge2.2.2; rw [part1b, hcol2, qi_mul_assoc, piInv_mul_pi, qi_mul_one] at this; exact this
    have h21 : isInt2 (g 2 1) := by
      have := hgie0.2.1; rw [hgicol0] at this
      have hmul := isInt2_mul this isInt2_pi
      rw [qi_mul_assoc, piInv_mul_pi, qi_mul_one] at hmul
      have hinv21 : ginv 1 0 = (g 2 1).conj := by
        apply qi_ext <;> simp [ginv, matMul, H_J, matConjT, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero,
          Fin.ext_iff]
      rw [hinv21, isInt2_conj_iff] at hmul
      exact hmul
    have h01 : isInt2 (g 0 1) := by
      have := hgie2.2.1; rw [hgicol2] at this
      have hmul := isInt2_mul this isInt2_pi
      rw [qi_mul_assoc, piInv_mul_pi, qi_mul_one] at hmul
      have hinv01 : ginv 1 2 = (g 0 1).conj := by
        apply qi_ext <;> simp [ginv, matMul, H_J, matConjT, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero,
          Fin.ext_iff]
      rw [hinv01, isInt2_conj_iff] at hmul
      exact hmul
    exact mat3_cases h00 h01 h02 h10 h11 h12 h20 h21 h22
  · intro hint
    have maps_inL1 : ∀ M : Mat3, inU H_J M → isIntMat M → ∀ v, inL1 v → inL1 (matVec M v) := by
      intro M hMU hMint v hv
      have hM00 : (matMul (matConjT M) (matMul H_J M)) 0 0 = H_J 0 0 := by rw [hMU]
      have hM22 : (matMul (matConjT M) (matMul H_J M)) 2 2 = H_J 2 2 := by rw [hMU]
      have heq0 : (M 1 0).re * (M 1 0).re + (M 1 0).im * (M 1 0).im =
          2 * (-((M 0 0).re * (M 2 0).re + (M 0 0).im * (M 2 0).im)) := by
        have hre := congrArg Qi.re hM00
        simp [matMul, matConjT, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff] at hre
        linarith
      have heq2 : (M 1 2).re * (M 1 2).re + (M 1 2).im * (M 1 2).im =
          2 * (-((M 0 2).re * (M 2 2).re + (M 0 2).im * (M 2 2).im)) := by
        have hre := congrArg Qi.re hM22
        simp [matMul, matConjT, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff] at hre
        linarith
      have hw0 : isRatInt2 (-((M 0 0).re * (M 2 0).re + (M 0 0).im * (M 2 0).im)) :=
        isRatInt2_neg (isRatInt2_add (isRatInt2_mul (hMint 0 0).1 (hMint 2 0).1)
          (isRatInt2_mul (hMint 0 0).2 (hMint 2 0).2))
      have hw2 : isRatInt2 (-((M 0 2).re * (M 2 2).re + (M 0 2).im * (M 2 2).im)) :=
        isRatInt2_neg (isRatInt2_add (isRatInt2_mul (hMint 0 2).1 (hMint 2 2).1)
          (isRatInt2_mul (hMint 0 2).2 (hMint 2 2).2))
      have hp0 := isRatInt2_of_sq_add_sq_eq_two_mul (hMint 1 0).1 (hMint 1 0).2 hw0 heq0
      have hp2 := isRatInt2_of_sq_add_sq_eq_two_mul (hMint 1 2).1 (hMint 1 2).2 hw2 heq2
      have hM10_pi : isInt2 (Qi.mul (M 1 0) piInv) := by
        have hre : (Qi.mul (M 1 0) piInv).re = ((M 1 0).re + (M 1 0).im) / 2 := by
          simp [Qi.mul, piInv]; ring
        have him : (Qi.mul (M 1 0) piInv).im = ((M 1 0).im - (M 1 0).re) / 2 := by
          simp [Qi.mul, piInv]; ring
        exact ⟨hre ▸ hp0.1, him ▸ hp0.2⟩
      have hM12_pi : isInt2 (Qi.mul (M 1 2) piInv) := by
        have hre : (Qi.mul (M 1 2) piInv).re = ((M 1 2).re + (M 1 2).im) / 2 := by
          simp [Qi.mul, piInv]; ring
        have him : (Qi.mul (M 1 2) piInv).im = ((M 1 2).im - (M 1 2).re) / 2 := by
          simp [Qi.mul, piInv]; ring
        exact ⟨hre ▸ hp2.1, him ▸ hp2.2⟩
      have hv0 : isInt2 (Qi.mul (v 0) pi) := hv.1
      have hv1 : isInt2 (v 1) := hv.2.1
      have hv2 : isInt2 (Qi.mul (v 2) pi) := (part1b (v 2)).mp hv.2.2
      refine ⟨?_, ?_, ?_⟩
      · have hid : Qi.mul (matVec M v 0) pi =
            Qi.add (Qi.add (Qi.mul (M 0 0) (Qi.mul (v 0) pi)) (Qi.mul (Qi.mul (M 0 1) pi) (v 1)))
              (Qi.mul (M 0 2) (Qi.mul (v 2) pi)) := by
          apply qi_ext <;> simp [matVec, Qi.add, Qi.mul] <;> ring
        rw [hid]
        exact isInt2_add (isInt2_add (isInt2_mul (hMint 0 0) hv0)
          (isInt2_mul (isInt2_mul (hMint 0 1) isInt2_pi) hv1)) (isInt2_mul (hMint 0 2) hv2)
      · have hid : matVec M v 1 =
            Qi.add (Qi.add (Qi.mul (Qi.mul (M 1 0) piInv) (Qi.mul (v 0) pi)) (Qi.mul (M 1 1) (v 1)))
              (Qi.mul (Qi.mul (M 1 2) piInv) (Qi.mul (v 2) pi)) := by
          apply qi_ext <;> simp [matVec, Qi.add, Qi.mul, piInv, pi] <;> ring
        rw [hid]
        exact isInt2_add (isInt2_add (isInt2_mul hM10_pi hv0) (isInt2_mul (hMint 1 1) hv1))
          (isInt2_mul hM12_pi hv2)
      · rw [part1b]
        have hid : Qi.mul (matVec M v 2) pi =
            Qi.add (Qi.add (Qi.mul (M 2 0) (Qi.mul (v 0) pi)) (Qi.mul (Qi.mul (M 2 1) pi) (v 1)))
              (Qi.mul (M 2 2) (Qi.mul (v 2) pi)) := by
          apply qi_ext <;> simp [matVec, Qi.add, Qi.mul] <;> ring
        rw [hid]
        exact isInt2_add (isInt2_add (isInt2_mul (hMint 2 0) hv0)
          (isInt2_mul (isInt2_mul (hMint 2 1) isInt2_pi) hv1)) (isInt2_mul (hMint 2 2) hv2)
    have hginv_int : isIntMat ginv := by
      apply mat3_cases <;>
        simp [ginv, matMul, H_J, matConjT, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff] <;>
        rw [isInt2_conj_iff] <;> exact hint _ _
    intro v
    constructor
    · exact maps_inL1 g hg hint v
    · intro hgv
      have hv := maps_inL1 ginv hginvU hginv_int (matVec g v) hgv
      rwa [← matVec_mul, hleft, matVec_id] at hv

def mat3Of (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Qi) : Mat3 := fun i j =>
  if i = 0 then (if j = 0 then a00 else if j = 1 then a01 else a02)
  else if i = 1 then (if j = 0 then a10 else if j = 1 then a11 else a12)
  else (if j = 0 then a20 else if j = 1 then a21 else a22)

def U1 : Mat3 :=
  mat3Of (Qi.neg Qi.one) (Qi.neg Qi.one) Qi.zero
         Qi.zero (Qi.neg Qi.one) Qi.one
         (Qi.neg Qi.one) (Qi.neg Qi.one) Qi.one

def U1inv : Mat3 :=
  mat3Of Qi.zero Qi.one (Qi.neg Qi.one)
         (Qi.neg Qi.one) (Qi.neg Qi.one) Qi.one
         (Qi.neg Qi.one) Qi.zero Qi.one

lemma part1d :
    ∃ U Uinv : Mat3,
      isIntMat U ∧ isIntMat Uinv ∧
      matDet U = Qi.one ∧
      matMul U Uinv = matId ∧ matMul Uinv U = matId ∧
      matMul (matConjT U) (matMul H_diag U) = H_J ∧
      ∀ g : Mat3,
        (inSU H_J g ∧ stabs inL1 g) ↔
          (inSU H_diag (matMul U (matMul g Uinv)) ∧
            isIntMat (matMul U (matMul g Uinv))) := by
  have hU1_int : isIntMat U1 := by
    apply mat3_cases <;> simp [U1, mat3Of, isInt2_zero, isInt2_one, isInt2_neg, Fin.ext_iff]
  have hU1inv_int : isIntMat U1inv := by
    apply mat3_cases <;> simp [U1inv, mat3Of, isInt2_zero, isInt2_one, isInt2_neg, Fin.ext_iff]
  have hdetU : matDet U1 = Qi.one := by
    apply qi_ext <;>
      simp [matDet, U1, mat3Of, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]
  have hUU : matMul U1 U1inv = matId := by
    apply mat_ext
    apply mat3_cases <;> apply qi_ext <;>
      simp [matMul, U1, U1inv, mat3Of, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]
  have hUinvU : matMul U1inv U1 = matId := by
    apply mat_ext
    apply mat3_cases <;> apply qi_ext <;>
      simp [matMul, U1, U1inv, mat3Of, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]
  have hform : matMul (matConjT U1) (matMul H_diag U1) = H_J := by
    apply mat_ext
    apply mat3_cases <;> apply qi_ext <;>
      simp [matMul, matConjT, U1, mat3Of, H_diag, H_J, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one,
        Qi.zero, Fin.ext_iff]
  refine ⟨U1, U1inv, hU1_int, hU1inv_int, hdetU, hUU, hUinvU, hform, ?_⟩
  intro g
  have hdetUinv : matDet U1inv = Qi.one := by
    have := congrArg matDet hUU
    rw [matDet_mul, hdetU, qi_one_mul, matDet_id] at this
    exact this
  have hform_inv : matMul (matConjT U1inv) (matMul H_J U1inv) = H_diag := by
    rw [← hform]
    simp only [matMul_assoc]
    rw [hUU, matMul_id, ← matMul_assoc (matConjT U1inv), ← matConjT_mul, hUU, matConjT_id, matId_mul]
  let g' := matMul U1 (matMul g U1inv)
  have hg_eq : g = matMul U1inv (matMul g' U1) := by
    dsimp [g']
    simp only [matMul_assoc]
    rw [hUinvU, matMul_id, ← matMul_assoc U1inv U1, hUinvU, matId_mul]
  have hSU_iff : inSU H_J g ↔ inSU H_diag g' := by
    constructor
    · intro ⟨hu, hdet⟩
      refine ⟨?_, ?_⟩
      · unfold inU
        dsimp [g']
        rw [matConjT_mul, matConjT_mul]
        simp only [matMul_assoc]
        have hform' :
            matMul (matConjT U1) (matMul H_diag (matMul U1 (matMul g U1inv))) =
              matMul H_J (matMul g U1inv) := by
          rw [← matMul_assoc H_diag, ← matMul_assoc (matConjT U1), hform]
        have hu' : matMul (matConjT g) (matMul H_J (matMul g U1inv)) = matMul H_J U1inv := by
          rw [← matMul_assoc H_J, ← matMul_assoc (matConjT g), hu]
        rw [hform', hu', hform_inv]
      · dsimp [g']
        rw [matDet_mul, matDet_mul, hdetU, hdet, hdetUinv, qi_one_mul, qi_one_mul]
    · intro ⟨hu', hdet'⟩
      refine ⟨?_, ?_⟩
      · unfold inU
        rw [hg_eq, matConjT_mul, matConjT_mul]
        simp only [matMul_assoc]
        have hform_inv' :
            matMul (matConjT U1inv) (matMul H_J (matMul U1inv (matMul g' U1))) =
              matMul H_diag (matMul g' U1) := by
          rw [← matMul_assoc H_J, ← matMul_assoc (matConjT U1inv), hform_inv]
        have hu'' : matMul (matConjT g') (matMul H_diag (matMul g' U1)) = matMul H_diag U1 := by
          rw [← matMul_assoc H_diag, ← matMul_assoc (matConjT g'), hu']
        rw [hform_inv', hu'', hform]
      · rw [hg_eq, matDet_mul, matDet_mul, hdetUinv, hdet', hdetU, qi_one_mul, qi_one_mul]
  have hint_iff : isIntMat g ↔ isIntMat g' := by
    constructor
    · intro hgint; exact isIntMat_mul hU1_int (isIntMat_mul hgint hU1inv_int)
    · intro hg'int; rw [hg_eq]; exact isIntMat_mul hU1inv_int (isIntMat_mul hg'int hU1_int)
  constructor
  · intro ⟨hsu, hstab⟩
    have hint := (inU_stabs_inL1_iff hsu.1).mp hstab
    exact ⟨hSU_iff.mp hsu, hint_iff.mp hint⟩
  · intro ⟨hsu', hg'int⟩
    have hsu := hSU_iff.mpr hsu'
    have hint := hint_iff.mpr hg'int
    exact ⟨hsu, (inU_stabs_inL1_iff hsu.1).mpr hint⟩

def g_L0 : Mat3 :=
  mat3Of Qi.one Qi.zero Qi.zero
         Qi.one Qi.one Qi.zero
         lam (Qi.neg Qi.one) Qi.one

def g_L0_inv : Mat3 :=
  mat3Of Qi.one Qi.zero Qi.zero
         (Qi.neg Qi.one) Qi.one Qi.zero
         lam.conj Qi.one Qi.one

def g_L1 : Mat3 :=
  mat3Of Qi.one Qi.zero ⟨0, 1⟩
         Qi.zero Qi.one Qi.zero
         Qi.zero Qi.zero Qi.one

lemma part2 :
    (∀ v : Vec3, inL0 v → isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0) ∧
    (∀ v : Vec3, inStd v → inL0 v) ∧ (∃ v : Vec3, inL0 v ∧ ¬ inStd v) ∧
    (∀ v : Vec3, inL0 v → inL1 v) ∧ (∃ v : Vec3, inL1 v ∧ ¬ inL0 v) ∧
    (∃ g : Mat3, inSU H_J g ∧ stabs inL0 g ∧ ¬ stabs inL1 g) ∧
    (∃ g : Mat3, inSU H_J g ∧ stabs inL1 g ∧ ¬ stabs inL0 g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    let u := Qi.mul (v 2) lamInv
    have hu : isInt2 u := hv.2.2
    have hv2_re : (v 2).re = (-u.re + u.im) / 2 := by simp [u, Qi.mul, lamInv]; ring
    have hv2_im : (v 2).im = (-u.re - u.im) / 2 := by simp [u, Qi.mul, lamInv]; ring
    have hre : (hermForm H_J v v).re =
        ((v 0).re * (-u.re + u.im) + (v 0).im * (-u.re - u.im)) +
          ((v 1).re * (v 1).re + (v 1).im * (v 1).im) := by
      simp [hermForm, matVec, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero, hv2_re, hv2_im,
        Fin.ext_iff]
      ring
    have him : (hermForm H_J v v).im = 0 := by
      simp [hermForm, matVec, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff]
      ring
    refine ⟨?_, him⟩
    rw [hre]
    exact isRatInt2_add
      (isRatInt2_add
        (isRatInt2_mul hv.1.1 (isRatInt2_add (isRatInt2_neg hu.1) hu.2))
        (isRatInt2_mul hv.1.2 (isRatInt2_sub (isRatInt2_neg hu.1) hu.2)))
      (isRatInt2_add (isRatInt2_mul hv.2.1.1 hv.2.1.1) (isRatInt2_mul hv.2.1.2 hv.2.1.2))
  · intro v hv
    exact ⟨hv.1, hv.2.1, isInt2_mul hv.2.2 isInt2_lamInv⟩
  · refine ⟨fun i => if i = 2 then lam else Qi.zero, ?_, ?_⟩
    · refine ⟨isInt2_zero, isInt2_zero, ?_⟩
      have hlam : Qi.mul lam lamInv = Qi.one := by
        apply qi_ext <;> simp [lam, lamInv, Qi.mul, Qi.one] <;> norm_num
      simp [Fin.ext_iff, hlam, isInt2_one]
    · intro hstd
      have h2 := hstd.2.2.1
      simp [lam] at h2
      exact not_isRatInt2_neg_half h2
  · intro v hv
    exact ⟨isInt2_mul hv.1 isInt2_pi, hv.2.1, hv.2.2⟩
  · refine ⟨fun i => if i = 0 then piInv else Qi.zero, ?_, ?_⟩
    · refine ⟨?_, isInt2_zero, ?_⟩
      · simp [piInv_mul_pi, isInt2_one]
      · have : Qi.mul Qi.zero lamInv = Qi.zero := by apply qi_ext <;> simp [Qi.mul, Qi.zero]
        simp [this, isInt2_zero, Fin.ext_iff]
    · intro hl0
      have h0 := hl0.1.1
      have h0' : isRatInt2 (1 / 2) := by simpa [piInv] using h0
      exact not_isRatInt2_half h0'
  · have hsu_L0 : inSU H_J g_L0 := by
      refine ⟨?_, ?_⟩
      · apply mat_ext
        apply mat3_cases <;> apply qi_ext <;>
          simp [matMul, matConjT, g_L0, mat3Of, H_J, lam, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one,
            Qi.zero, Fin.ext_iff] <;> norm_num
      · apply qi_ext <;>
          simp [matDet, g_L0, mat3Of, lam, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff] <;>
          norm_num
    refine ⟨g_L0, hsu_L0, ?_, ?_⟩
    · have hleft : matMul g_L0_inv g_L0 = matId := by
        apply mat_ext
        apply mat3_cases <;> apply qi_ext <;>
          simp [matMul, g_L0_inv, g_L0, mat3Of, matId, lam, Qi.add, Qi.mul, Qi.neg, Qi.conj,
            Qi.one, Qi.zero, Fin.ext_iff] <;> norm_num
      have map_L0 : ∀ v, inL0 v → inL0 (matVec g_L0 v) := by
        intro v hv
        refine ⟨?_, ?_, ?_⟩
        · have h0 : matVec g_L0 v 0 = v 0 := by
            apply qi_ext <;>
              simp [matVec, g_L0, mat3Of, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]
          rw [h0]; exact hv.1
        · have h1 : matVec g_L0 v 1 = Qi.add (v 0) (v 1) := by
            apply qi_ext <;>
              simp [matVec, g_L0, mat3Of, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]
          rw [h1]; exact isInt2_add hv.1 hv.2.1
        · have h2 : Qi.mul (matVec g_L0 v 2) lamInv =
              Qi.add (Qi.add (v 0) (Qi.neg (Qi.mul (v 1) lamInv))) (Qi.mul (v 2) lamInv) := by
            apply qi_ext <;>
              simp [matVec, g_L0, mat3Of, lam, lamInv, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero,
                Fin.ext_iff] <;> ring
          rw [h2]
          exact isInt2_add (isInt2_add hv.1 (isInt2_neg (isInt2_mul hv.2.1 isInt2_lamInv))) hv.2.2
      have map_L0_inv : ∀ v, inL0 v → inL0 (matVec g_L0_inv v) := by
        intro v hv
        refine ⟨?_, ?_, ?_⟩
        · have h0 : matVec g_L0_inv v 0 = v 0 := by
            apply qi_ext <;>
              simp [matVec, g_L0_inv, mat3Of, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]
          rw [h0]; exact hv.1
        · have h1 : matVec g_L0_inv v 1 = Qi.add (Qi.neg (v 0)) (v 1) := by
            apply qi_ext <;>
              simp [matVec, g_L0_inv, mat3Of, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero,
                Fin.ext_iff] <;> ring
          rw [h1]; exact isInt2_add (isInt2_neg hv.1) hv.2.1
        · have h2 : Qi.mul (matVec g_L0_inv v 2) lamInv =
              Qi.add (Qi.add (Qi.mul (v 0) ⟨0, -1⟩) (Qi.mul (v 1) lamInv)) (Qi.mul (v 2) lamInv) := by
            apply qi_ext <;>
              simp [matVec, g_L0_inv, mat3Of, lam, lamInv, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero,
                Fin.ext_iff] <;> ring
          rw [h2]
          have hmi : isInt2 ⟨0, -1⟩ := ⟨isRatInt2_zero, isRatInt2_neg isRatInt2_one⟩
          exact isInt2_add (isInt2_add (isInt2_mul hv.1 hmi) (isInt2_mul hv.2.1 isInt2_lamInv)) hv.2.2
      intro v
      constructor
      · exact map_L0 v
      · intro hgv
        have hv := map_L0_inv (matVec g_L0 v) hgv
        rwa [← matVec_mul, hleft, matVec_id] at hv
    · intro hstab
      have hint := (inU_stabs_inL1_iff hsu_L0.1).mp hstab 2 0
      simp [g_L0, mat3Of, lam, isInt2, Fin.ext_iff] at hint
      exact not_isRatInt2_neg_half hint
  · have hU_L1 : inU H_J g_L1 := by
      apply mat_ext
      apply mat3_cases <;> apply qi_ext <;>
        simp [matMul, matConjT, g_L1, mat3Of, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero,
          Fin.ext_iff]
    have hdet_L1 : matDet g_L1 = Qi.one := by
      apply qi_ext <;>
        simp [matDet, g_L1, mat3Of, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]
    have hint_L1 : isIntMat g_L1 := by
      apply mat3_cases <;>
        simp [g_L1, mat3Of, isInt2_zero, isInt2_one, Fin.ext_iff]
      exact ⟨isRatInt2_zero, isRatInt2_one⟩
    refine ⟨g_L1, ⟨hU_L1, hdet_L1⟩, (inU_stabs_inL1_iff hU_L1).mpr hint_L1, ?_⟩
    intro hstab
    let v : Vec3 := fun i => if i = 2 then lam else Qi.zero
    have hv : inL0 v := by
      refine ⟨isInt2_zero, isInt2_zero, ?_⟩
      have hlam : Qi.mul lam lamInv = Qi.one := by
        apply qi_ext <;> simp [lam, lamInv, Qi.mul, Qi.one] <;> norm_num
      simp [v, hlam, isInt2_one, Fin.ext_iff]
    have hgv := (hstab v).mp hv
    have h0 : matVec g_L1 v 0 = ⟨1 / 2, -1 / 2⟩ := by
      apply qi_ext <;>
        simp [matVec, g_L1, mat3Of, v, lam, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff] <;>
        norm_num
    have h0int := hgv.1
    rw [h0] at h0int
    exact not_isRatInt2_half h0int.1

lemma part3 :
    (∀ (g : Mat3) (μ : ℚ), inGU H_J g μ → ∃ c : Qi, c ≠ Qi.zero ∧ inU H_J (matScale c g)) ∧
    (∀ (g : Mat3) (c : Qi), inSU H_J g → matScale c g = matId →
      c.norm = 1 ∧ Qi.mul (Qi.mul c c) c = Qi.one) ∧
    (∀ g : Mat3, inU H_J g →
      ((∃ c : Qi, inSU H_J (matScale c g)) ↔
        ∃ w : Qi, w.norm = 1 ∧ Qi.mul (Qi.mul w w) w = matDet g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g μ ⟨hμ, hgu⟩
    have hdet := congrArg matDet hgu
    rw [matDet_mul, matDet_conjT, matDet_mul, matDet_H_J, matDet_scale, matDet_H_J] at hdet
    have hnorm_eq : (matDet g).norm = μ * μ * μ := by
      have hre := congrArg Qi.re hdet
      simp [Qi.mul, Qi.conj, Qi.neg, Qi.one] at hre
      simp [Qi.norm]
      linarith
    let c : Qi := ⟨(matDet g).re / (μ * μ), -(matDet g).im / (μ * μ)⟩
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      have hre0 : (matDet g).re / (μ * μ) = 0 := congrArg Qi.re hc0
      have him0 : -(matDet g).im / (μ * μ) = 0 := congrArg Qi.im hc0
      have hμ2 : μ * μ ≠ 0 := mul_ne_zero hμ hμ
      have hg_re : (matDet g).re = 0 := (div_eq_zero_iff.mp hre0).resolve_right hμ2
      have hg_im : (matDet g).im = 0 := by
        have := (div_eq_zero_iff.mp him0).resolve_right hμ2
        linarith
      have hnorm0 : (matDet g).norm = 0 := by simp [Qi.norm, hg_re, hg_im]
      rw [hnorm0] at hnorm_eq
      exact hμ (by
        by_contra h
        have : μ * μ * μ ≠ 0 := mul_ne_zero (mul_ne_zero h h) h
        exact this hnorm_eq.symm)
    · unfold inU
      rw [matConjT_scale_H_mul, hgu, matScale_scale]
      have hcnorm : Qi.mul ⟨c.norm, 0⟩ ⟨μ, 0⟩ = Qi.one := by
        apply qi_ext
        · simp [c, Qi.mul, Qi.norm, Qi.one]
          have hnorm_def : (matDet g).re * (matDet g).re + (matDet g).im * (matDet g).im = μ * μ * μ :=
            hnorm_eq
          field_simp
          ring_nf at hnorm_def ⊢
          linarith
        · simp [Qi.mul, Qi.one]
      rw [hcnorm, matScale_one]
  · intro g c ⟨hu, hdet⟩ hcg
    have hdet_cg := congrArg matDet hcg
    rw [matDet_scale, hdet, qi_mul_one, matDet_id] at hdet_cg
    have hu_cg : inU H_J (matScale c g) := by
      rw [hcg]; unfold inU; rw [matConjT_id, matId_mul, matMul_id]
    unfold inU at hu_cg
    rw [matConjT_scale_H_mul, hu] at hu_cg
    have h11 := congrArg (fun M => (M 1 1).re) hu_cg
    simp [matScale, H_J, Qi.mul, Qi.one] at h11
    exact ⟨h11, hdet_cg⟩
  · intro g hg
    constructor
    · rintro ⟨c, hcu, hcdet⟩
      unfold inU at hcu
      rw [matConjT_scale_H_mul, hg] at hcu
      have h11 := congrArg (fun M => (M 1 1).re) hcu
      simp [matScale, H_J, Qi.mul, Qi.one] at h11
      rw [matDet_scale] at hcdet
      refine ⟨c.conj, ?_, ?_⟩
      · simp [Qi.norm, Qi.conj]; exact h11
      · have hcc : Qi.mul c.conj c = Qi.one := by
          rw [qi_mul_comm, qi_mul_conj_eq, h11]; rfl
        calc
          Qi.mul (Qi.mul c.conj c.conj) c.conj
              = Qi.mul (Qi.mul (Qi.mul c.conj c.conj) c.conj) Qi.one := (qi_mul_one _).symm
          _ = Qi.mul (Qi.mul (Qi.mul c.conj c.conj) c.conj)
                (Qi.mul (Qi.mul (Qi.mul c c) c) (matDet g)) := by rw [hcdet]
          _ = Qi.mul (Qi.mul (Qi.mul (Qi.mul c.conj c) (Qi.mul c.conj c)) (Qi.mul c.conj c))
                (matDet g) := by
              apply qi_ext <;> simp [Qi.mul] <;> ring
          _ = matDet g := by rw [hcc, qi_one_mul, qi_one_mul, qi_one_mul]
    · rintro ⟨w, hwnorm, hw3⟩
      refine ⟨w.conj, ?_, ?_⟩
      · unfold inU
        rw [matConjT_scale_H_mul, hg]
        have hcnorm : (w.conj).norm = 1 := by simp [Qi.norm, Qi.conj]; exact hwnorm
        rw [hcnorm]
        exact matScale_one H_J
      · rw [matDet_scale, ← hw3]
        have hwc : Qi.mul w.conj w = Qi.one := by
          rw [qi_mul_comm, qi_mul_conj_eq, hwnorm]; rfl
        calc
          Qi.mul (Qi.mul (Qi.mul w.conj w.conj) w.conj) (Qi.mul (Qi.mul w w) w)
              = Qi.mul (Qi.mul (Qi.mul w.conj w) (Qi.mul w.conj w)) (Qi.mul w.conj w) := by
                apply qi_ext <;> simp [Qi.mul] <;> ring
          _ = Qi.one := by rw [hwc, qi_one_mul, qi_one_mul]

def u4 : Qi := ⟨3 / 5, 4 / 5⟩

def g4 : Mat3 :=
  mat3Of Qi.one Qi.zero Qi.zero
         Qi.zero u4 Qi.zero
         Qi.zero Qi.zero Qi.one

lemma mod11_cube_check :
    ∀ d x y : Fin 11,
      ((5 * (x.val ^ 3 + 8 * x.val * y.val ^ 2)) % 11 = (3 * d.val ^ 3) % 11 ∧
       (5 * (3 * x.val ^ 2 * y.val + 10 * y.val ^ 3)) % 11 = (7 * d.val ^ 3) % 11) →
      d = 0 ∧ x = 0 ∧ y = 0 := by
  decide

lemma no_int_cube_u4 :
    ∀ (d : ℕ), 0 < d → ∀ (x y : ℤ),
      5 * (x * x * x - 3 * x * y * y) = 3 * ((d : ℤ) * d * d) →
      5 * (3 * x * x * y - y * y * y) = -4 * ((d : ℤ) * d * d) →
      False := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdpos x y he1 he2
    let d11 : Fin 11 := ⟨d % 11, Nat.mod_lt d (by decide)⟩
    let x11 : Fin 11 := ⟨(x % 11).toNat, by omega⟩
    let y11 : Fin 11 := ⟨(y % 11).toNat, by omega⟩
    let qd : ℤ := (d : ℤ) / 11
    let qx : ℤ := x / 11
    let qy : ℤ := y / 11
    have hdx_eq : (d : ℤ) = 11 * qd + d11.val := by dsimp [qd, d11]; omega
    have hxx_eq : x = 11 * qx + x11.val := by dsimp [qx, x11]; omega
    have hyy_eq : y = 11 * qy + y11.val := by dsimp [qy, y11]; omega
    have hm1 : (5 * (x11.val ^ 3 + 8 * x11.val * y11.val ^ 2)) % 11 = (3 * d11.val ^ 3) % 11 := by
      have hdiff :
          (5 * ((x11.val : ℤ) ^ 3 + 8 * x11.val * y11.val ^ 2) - 3 * (d11.val : ℤ) ^ 3) -
          (5 * (x * x * x - 3 * x * y * y) - 3 * ((d : ℤ) * d * d)) =
          11 * (9 * d11.val ^ 2 * qd + 99 * d11.val * qd ^ 2 + 363 * qd ^ 3 - 605 * qx ^ 3 -
            165 * qx ^ 2 * x11.val + 1815 * qx * qy ^ 2 + 330 * qx * qy * y11.val -
            15 * qx * x11.val ^ 2 + 15 * qx * y11.val ^ 2 + 165 * qy ^ 2 * x11.val +
            30 * qy * x11.val * y11.val + 5 * x11.val * y11.val ^ 2) := by
        rw [hxx_eq, hyy_eq, hdx_eq]
        ring
      have hzero : 5 * (x * x * x - 3 * x * y * y) - 3 * ((d : ℤ) * d * d) = 0 := by linarith
      rw [hzero, sub_zero] at hdiff
      have hmod' : (5 * ((x11.val : ℤ) ^ 3 + 8 * x11.val * y11.val ^ 2)) % 11 =
          (3 * (d11.val : ℤ) ^ 3) % 11 := by omega
      exact_mod_cast hmod'
    have hm2 : (5 * (3 * x11.val ^ 2 * y11.val + 10 * y11.val ^ 3)) % 11 = (7 * d11.val ^ 3) % 11 := by
      have hdiff :
          (5 * (3 * (x11.val : ℤ) ^ 2 * y11.val + 10 * y11.val ^ 3) - 7 * (d11.val : ℤ) ^ 3) -
          (5 * (3 * x * x * y - y * y * y) - -4 * ((d : ℤ) * d * d)) =
          11 * (-(d11.val : ℤ) ^ 3 - 12 * d11.val ^ 2 * qd - 132 * d11.val * qd ^ 2 - 484 * qd ^ 3 -
            1815 * qx ^ 2 * qy - 165 * qx ^ 2 * y11.val - 330 * qx * qy * x11.val -
            30 * qx * x11.val * y11.val + 605 * qy ^ 3 + 165 * qy ^ 2 * y11.val -
            15 * qy * x11.val ^ 2 + 15 * qy * y11.val ^ 2 + 5 * y11.val ^ 3) := by
        rw [hxx_eq, hyy_eq, hdx_eq]
        ring
      have hzero : 5 * (3 * x * x * y - y * y * y) - -4 * ((d : ℤ) * d * d) = 0 := by linarith
      rw [hzero, sub_zero] at hdiff
      have hmod' : (5 * (3 * (x11.val : ℤ) ^ 2 * y11.val + 10 * y11.val ^ 3)) % 11 =
          (7 * (d11.val : ℤ) ^ 3) % 11 := by omega
      exact_mod_cast hmod'
    obtain ⟨hd0, hx0, hy0⟩ := mod11_cube_check d11 x11 y11 ⟨hm1, hm2⟩
    have hd_dvd : d % 11 = 0 := congrArg Fin.val hd0
    have hx_dvd : x % 11 = 0 := by have := congrArg Fin.val hx0; omega
    have hy_dvd : y % 11 = 0 := by have := congrArg Fin.val hy0; omega
    let d' : ℕ := d / 11
    let x' : ℤ := x / 11
    let y' : ℤ := y / 11
    have hd_eq : (d : ℤ) = 11 * (d' : ℤ) := by omega
    have hx_eq : x = 11 * x' := by omega
    have hy_eq : y = 11 * y' := by omega
    have hd'pos : 0 < d' := by omega
    have hd'lt : d' < d := by omega
    have he1' : 5 * (x' * x' * x' - 3 * x' * y' * y') = 3 * ((d' : ℤ) * d' * d') := by
      rw [hd_eq, hx_eq, hy_eq] at he1
      have hmul : 1331 * (5 * (x' * x' * x' - 3 * x' * y' * y')) = 1331 * (3 * ((d' : ℤ) * d' * d')) := by
        calc
          1331 * (5 * (x' * x' * x' - 3 * x' * y' * y'))
              = 5 * ((11 * x') * (11 * x') * (11 * x') - 3 * (11 * x') * (11 * y') * (11 * y')) := by ring
          _ = 3 * ((11 * (d' : ℤ)) * (11 * d') * (11 * d')) := he1
          _ = 1331 * (3 * ((d' : ℤ) * d' * d')) := by ring
      linarith
    have he2' : 5 * (3 * x' * x' * y' - y' * y' * y') = -4 * ((d' : ℤ) * d' * d') := by
      rw [hd_eq, hx_eq, hy_eq] at he2
      have hmul : 1331 * (5 * (3 * x' * x' * y' - y' * y' * y')) = 1331 * (-4 * ((d' : ℤ) * d' * d')) := by
        calc
          1331 * (5 * (3 * x' * x' * y' - y' * y' * y'))
              = 5 * (3 * (11 * x') * (11 * x') * (11 * y') - (11 * y') * (11 * y') * (11 * y')) := by ring
          _ = -4 * ((11 * (d' : ℤ)) * (11 * d') * (11 * d')) := he2
          _ = 1331 * (-4 * ((d' : ℤ) * d' * d')) := by ring
      linarith
    exact ih d' hd'lt hd'pos x' y' he1' he2'

lemma part4 :
    ∃ g : Mat3,
      inU H_J g ∧ isIntMat g ∧ stabs inStd g ∧ stabs inL0 g ∧ stabs inL1 g ∧
      ∀ c : Qi, ¬ inSU H_J (matScale c g) := by
  have hu4 : isInt2 u4 :=
    ⟨isRatInt2_div_odd (n := 3) (d := 5) (by decide),
     isRatInt2_div_odd (n := 4) (d := 5) (by decide)⟩
  have hu4c : isInt2 u4.conj := isInt2_conj_iff.mpr hu4
  have hu4_mul : Qi.mul u4 u4.conj = Qi.one := by
    apply qi_ext <;> simp [u4, Qi.mul, Qi.conj, Qi.one] <;> norm_num
  have hu4_iff : ∀ z : Qi, isInt2 z ↔ isInt2 (Qi.mul u4 z) := by
    intro z
    constructor
    · intro hz; exact isInt2_mul hu4 hz
    · intro huz
      have := isInt2_mul hu4c huz
      rwa [← qi_mul_assoc, qi_mul_comm u4.conj u4, hu4_mul, qi_one_mul] at this
  have hvec : ∀ v : Vec3,
      matVec g4 v 0 = v 0 ∧ matVec g4 v 1 = Qi.mul u4 (v 1) ∧ matVec g4 v 2 = v 2 := by
    intro v
    refine ⟨?_, ?_, ?_⟩ <;> apply qi_ext <;>
      simp [matVec, g4, mat3Of, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]
  refine ⟨g4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mat_ext
    apply mat3_cases <;> apply qi_ext <;>
      simp [matMul, matConjT, g4, mat3Of, H_J, u4, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero,
        Fin.ext_iff] <;> norm_num
  · apply mat3_cases <;> simp [g4, mat3Of, isInt2_one, isInt2_zero, hu4, Fin.ext_iff]
  · intro v
    have hv := hvec v
    simp [inStd, hv.1, hv.2.1, hv.2.2, ← hu4_iff]
  · intro v
    have hv := hvec v
    simp [inL0, hv.1, hv.2.1, hv.2.2, ← hu4_iff]
  · intro v
    have hv := hvec v
    simp [inL1, hv.1, hv.2.1, hv.2.2, ← hu4_iff]
  · intro c ⟨_, hdet⟩
    rw [matDet_scale] at hdet
    have hdet4 : matDet g4 = u4 := by
      apply qi_ext <;>
        simp [matDet, g4, mat3Of, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff]
    rw [hdet4] at hdet
    have hc3 : Qi.mul (Qi.mul c c) c = u4.conj := by
      calc
        Qi.mul (Qi.mul c c) c = Qi.mul (Qi.mul (Qi.mul c c) c) Qi.one := (qi_mul_one _).symm
        _ = Qi.mul (Qi.mul (Qi.mul c c) c) (Qi.mul u4 u4.conj) := by rw [hu4_mul]
        _ = Qi.mul (Qi.mul (Qi.mul (Qi.mul c c) c) u4) u4.conj := (qi_mul_assoc _ _ _).symm
        _ = u4.conj := by rw [hdet, qi_one_mul]
    let d : ℕ := c.re.den * c.im.den
    let x : ℤ := c.re.num * (c.im.den : ℤ)
    let y : ℤ := c.im.num * (c.re.den : ℤ)
    have hdpos : 0 < d := Nat.mul_pos c.re.den_pos c.im.den_pos
    have hcre : c.re = (x : ℚ) / d := by
      have h1 : c.re = (c.re.num : ℚ) / c.re.den := c.re.num_div_den.symm
      rw [h1]
      dsimp [x, d]
      have h2 : (c.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.im.den_pos.ne'
      push_cast
      field_simp
    have hcim : c.im = (y : ℚ) / d := by
      have h1 : c.im = (c.im.num : ℚ) / c.im.den := c.im.num_div_den.symm
      rw [h1]
      dsimp [y, d]
      have h2 : (c.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.re.den_pos.ne'
      push_cast
      field_simp
    have hre3 : (Qi.mul (Qi.mul c c) c).re = u4.conj.re := congrArg Qi.re hc3
    have him3 : (Qi.mul (Qi.mul c c) c).im = u4.conj.im := congrArg Qi.im hc3
    simp only [Qi.mul, u4, Qi.conj, hcre, hcim] at hre3 him3
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
    have hq1 : (5 * (x * x * x - 3 * x * y * y) : ℚ) = (3 * ((d : ℤ) * d * d) : ℚ) := by
      field_simp at hre3
      push_cast at hre3 ⊢
      ring_nf at hre3 ⊢
      linarith
    have hq2 : (5 * (3 * x * x * y - y * y * y) : ℚ) = (-4 * ((d : ℤ) * d * d) : ℚ) := by
      field_simp at him3
      push_cast at him3 ⊢
      ring_nf at him3 ⊢
      linarith
    have hz1 : 5 * (x * x * x - 3 * x * y * y) = 3 * ((d : ℤ) * d * d) := by exact_mod_cast hq1
    have hz2 : 5 * (3 * x * x * y - y * y * y) = -4 * ((d : ℤ) * d * d) := by exact_mod_cast hq2
    exact no_int_cube_u4 d hdpos x y hz1 hz2

def g2_w : Mat2 := fun i j =>
  if i = 0 then (if j = 0 then Qi.zero else ⟨1 / 2, -1 / 2⟩)
  else (if j = 0 then ⟨1, -1⟩ else Qi.zero)

lemma no_rat_sq_eq_two (q : ℚ) (hq : q * q = 2) : False := by
  have hden_pos : 0 < q.den := q.den_pos
  have hq_eq : q = (q.num : ℚ) / q.den := q.num_div_den.symm
  rw [hq_eq] at hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hq' : (q.num : ℚ) * q.num = 2 * ((q.den : ℚ) * q.den) := by
    field_simp at hq
    push_cast at hq ⊢
    ring_nf at hq ⊢
    linarith
  have hz : q.num * q.num = 2 * ((q.den : ℤ) * q.den) := by exact_mod_cast hq'
  have hn : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using this
  have heven_num : q.num.natAbs % 2 = 0 := by
    have hmod := congrArg (· % 2) hn
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one q.num.natAbs with h0 | h1
    · exact h0
    · simp [h1] at hmod
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q.num.natAbs = 2 * k := ⟨q.num.natAbs / 2, by omega⟩
  rw [hk] at hn
  have hk2 : 2 * (k * k) = q.den * q.den := by linarith
  have heven_den : q.den % 2 = 0 := by
    have hmod := congrArg (· % 2) hk2
    rw [Nat.mul_mod, Nat.mul_mod q.den] at hmod
    rcases Nat.mod_two_eq_zero_or_one q.den with h0 | h1
    · exact h0
    · simp [h1] at hmod
  have hdvd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (by omega) (by omega)
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  rw [hcop] at hdvd
  omega

lemma part5 :
    ∃ g : Mat2,
      inU2 g ∧
      (∃ c : Qi, c.norm = 1 ∧ mat2Mul g g = mat2Scale c mat2Id) ∧
      stabs2 inIwahori2 g ∧
      ¬ stabs2 inStd2 g ∧
      ∀ c : Qi, ¬ inSU2 (mat2Scale c g) := by
  refine ⟨g2_w, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    revert i j
    apply mat2_cases <;> apply qi_ext <;>
      simp [mat2Mul, mat2ConjT, g2_w, H2, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero, Fin.ext_iff] <;>
      norm_num
  · refine ⟨⟨0, -1⟩, by simp [Qi.norm], ?_⟩
    funext i j
    revert i j
    apply mat2_cases <;> apply qi_ext <;>
      simp [mat2Mul, mat2Scale, mat2Id, g2_w, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff] <;>
      norm_num
  · intro v
    have h0 : mat2Vec g2_w v 0 = Qi.mul (v 1) ⟨1 / 2, -1 / 2⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2_w, Qi.add, Qi.mul, Qi.zero, Fin.ext_iff] <;> ring
    have h1 : Qi.mul (mat2Vec g2_w v 1) ⟨1 / 2, -1 / 2⟩ = Qi.mul (v 0) ⟨0, -1⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2_w, Qi.add, Qi.mul, Qi.zero, Fin.ext_iff] <;> ring
    have hmi : ∀ z : Qi, isInt2 (Qi.mul z ⟨0, -1⟩) ↔ isInt2 z := by
      intro z
      have hr : (Qi.mul z ⟨0, -1⟩).re = z.im := by simp [Qi.mul]
      have hi : (Qi.mul z ⟨0, -1⟩).im = -z.re := by simp [Qi.mul]
      simp [isInt2, hr, hi, isRatInt2_neg_iff, and_comm]
    simp only [inIwahori2, h0, h1, hmi, and_comm]
  · intro hstab
    let v : Vec2 := fun i => if i = 1 then Qi.one else Qi.zero
    have hv : inStd2 v := ⟨isInt2_zero, isInt2_one⟩
    have hgv := (hstab v).mp hv
    have h0 : mat2Vec g2_w v 0 = ⟨1 / 2, -1 / 2⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2_w, v, Qi.add, Qi.mul, Qi.one, Qi.zero, Fin.ext_iff]
    have h0int := hgv.1
    rw [h0] at h0int
    exact not_isRatInt2_half h0int.1
  · intro c ⟨_, hdet⟩
    have hre : (mat2Det (mat2Scale c g2_w)).re = Qi.one.re := congrArg Qi.re hdet
    have him : (mat2Det (mat2Scale c g2_w)).im = Qi.one.im := congrArg Qi.im hdet
    simp [mat2Det, mat2Scale, g2_w, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero, Fin.ext_iff] at hre him
    have hsq : (c.re - c.im) * (c.re + c.im) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with hdiff | hsum
    · have heq : c.re = c.im := sub_eq_zero.mp hdiff
      rw [heq] at hre
      have : 0 ≤ c.im * c.im := mul_self_nonneg c.im
      linarith
    · have heq : c.im = -c.re := eq_neg_of_add_eq_zero_right hsum
      rw [heq] at hre
      have hq : (2 * c.re) * (2 * c.re) = 2 := by linarith
      exact no_rat_sq_eq_two (2 * c.re) hq

end OMA.P_mo_514014

theorem OMA.solution : type_of% @OMA.S_mo_514014.main := by
  exact ⟨⟨OMA.P_mo_514014.part1a, OMA.P_mo_514014.part1b,
      fun g hg => OMA.P_mo_514014.inU_stabs_inL1_iff hg.1, OMA.P_mo_514014.part1d⟩,
    OMA.P_mo_514014.part2, OMA.P_mo_514014.part3, OMA.P_mo_514014.part4, OMA.P_mo_514014.part5⟩

import OMAStatements.S_mo_42134
import Mathlib

open OMA.S_mo_42134
open scoped BigOperators Matrix

namespace OMA.P_mo_42134

lemma basic (M : Mat2) :
    (let h := M.toHopf; Mat2.fromHopf h.1 h.2.1 h.2.2.1 h.2.2.2 = M) ∧
    0 ≤ M.s2 ∧ M.s2 ≤ M.s1 ∧ M.s1 ^ 2 + M.s2 ^ 2 = M.frobSq ∧
    M.s1 * M.s2 = |M.det| := by
  rcases M with ⟨a,b,c,d⟩
  constructor
  · dsimp [Mat2.fromHopf, Mat2.toHopf]
    congr <;> ring
  · dsimp [Mat2.s1, Mat2.s2, Mat2.toHopf, Mat2.frobSq, Mat2.det]
    let x := Real.sqrt (((a+d)/2)^2 + ((c-b)/2)^2)
    let y := Real.sqrt (((a-d)/2)^2 + ((b+c)/2)^2)
    change 0 ≤ |x-y| ∧ |x-y| ≤ x+y ∧
      (x+y)^2 + |x-y|^2 = a^2+b^2+c^2+d^2 ∧ (x+y)*|x-y| = |a*d-b*c|
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x^2 = ((a+d)/2)^2+((c-b)/2)^2 := Real.sq_sqrt (by positivity)
    have hy2 : y^2 = ((a-d)/2)^2+((b+c)/2)^2 := Real.sq_sqrt (by positivity)
    refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [sq_abs]
      nlinarith
    · rw [← abs_of_nonneg (show 0 ≤ x+y by linarith), ← abs_mul]
      congr 1
      nlinarith

lemma unit_sing (M : Mat2) (hf : M.frobSq = 2) (hd : |M.det| = 1) :
    M.s1 = 1 ∧ M.s2 = 1 := by
  obtain ⟨_, h0,hord,hs,hp⟩ := basic M
  rw [hf] at hs
  rw [hd] at hp
  have h : (M.s1-M.s2)^2 = 0 := by nlinarith
  have he : M.s1 = M.s2 := sub_eq_zero.mp (by simpa using h)
  rw [he] at hp
  have h' : M.s2 = 1 := by nlinarith
  exact ⟨he.trans h',h'⟩

lemma so_char (M : Mat2) :
    M.isSO2 ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = 1 := by
  constructor
  · rintro ⟨h1,h2,_,hd⟩
    have hf : M.frobSq = 2 := by unfold Mat2.frobSq; linarith
    obtain ⟨hs,ht⟩ := unit_sing M hf (by simp [hd])
    exact ⟨hs,ht,hd⟩
  · rintro ⟨hs,ht,hd⟩
    have hf := (basic M).2.2.2.1
    rw [hs,ht] at hf
    rcases M with ⟨a,b,c,d⟩
    norm_num [Mat2.frobSq, Mat2.det] at hf hd
    have h1 : (a-d)^2 = 0 := by nlinarith [sq_nonneg (b+c)]
    have h2 : (b+c)^2 = 0 := by nlinarith [sq_nonneg (a-d)]
    have he : a = d := sub_eq_zero.mp (by simpa using h1)
    have hb : b = -c := eq_neg_of_add_eq_zero_left (by simpa using h2)
    simp only [Mat2.isSO2, Mat2.det]
    subst a
    subst b
    refine ⟨?_,?_,?_,hd⟩ <;> nlinarith

lemma neg_char (M : Mat2) :
    M.isO2Neg ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = -1 := by
  constructor
  · rintro ⟨h1,h2,_,hd⟩
    have hf : M.frobSq = 2 := by unfold Mat2.frobSq; linarith
    obtain ⟨hs,ht⟩ := unit_sing M hf (by simp [hd])
    exact ⟨hs,ht,hd⟩
  · rintro ⟨hs,ht,hd⟩
    have hf := (basic M).2.2.2.1
    rw [hs,ht] at hf
    rcases M with ⟨a,b,c,d⟩
    norm_num [Mat2.frobSq, Mat2.det] at hf hd
    have h1 : (a+d)^2 = 0 := by nlinarith [sq_nonneg (b-c)]
    have h2 : (b-c)^2 = 0 := by nlinarith [sq_nonneg (a+d)]
    have he : a = -d := eq_neg_of_add_eq_zero_left (by simpa using h1)
    have hb : b = c := sub_eq_zero.mp (by simpa using h2)
    simp only [Mat2.isO2Neg, Mat2.det]
    subst a
    subst b
    refine ⟨?_,?_,?_,hd⟩ <;> nlinarith

lemma disk (u v : ℝ) (h : u^2+v^2 ≤ 1) :
    (seifertDisk u v).s1 = 1 ∧
    (u^2+v^2 = 1 → (seifertDisk u v).isSO2) ∧
    ((seifertDisk u v).isO2Neg ↔ u = 0 ∧ v = 0) := by
  let r := Real.sqrt (u^2+v^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have hr1 : r ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have ht : (seifertDisk u v).toHopf = (u,v,1-r,0) := by
    dsimp [seifertDisk, Mat2.toHopf, Mat2.fromHopf, r]
    congr <;> ring
  have hs : (seifertDisk u v).s1 = 1 := by
    unfold Mat2.s1
    rw [ht]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    change r + |1-r| = 1
    rw [abs_of_nonneg (by linarith)]
    ring
  refine ⟨hs, ?_, ?_⟩
  · intro hu
    have hh : r = 1 := by nlinarith
    change (u+(1-r))^2+(v+0)^2=1 ∧ (0-v)^2+(u-(1-r))^2=1 ∧
      (u+(1-r))*(0-v)+(v+0)*(u-(1-r))=0 ∧
      (u+(1-r))*(u-(1-r))-(0-v)*(v+0)=1
    rw [hh]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · constructor
    · intro hn
      have hd := (neg_char _).mp hn |>.2.2
      change (u+(1-r))*(u-(1-r)) - (0-v)*(v+0) = -1 at hd
      have hr0 : r = 0 := by nlinarith
      have hu : u^2 = 0 := by nlinarith [sq_nonneg v]
      have hv : v^2 = 0 := by nlinarith [sq_nonneg u]
      exact ⟨by simpa using hu,by simpa using hv⟩
    · rintro ⟨rfl,rfl⟩
      norm_num [seifertDisk, Mat2.fromHopf, Mat2.isO2Neg, Mat2.det]

lemma defect_repr {n : ℕ} (v : Fin n → ℝ) (s : ℝ) :
    rank1Defect v s = (1 : Matrix (Fin n) (Fin n) ℝ) - (1-s) • Matrix.vecMulVec v v := rfl

lemma defect_one {n : ℕ} (v : Fin n → ℝ) :
    rank1Defect v 1 = matId n := by
  funext i j
  simp [rank1Defect, matId]

lemma defect_mul {n : ℕ} (v : Fin n → ℝ) (h : isUnitVec v) (s t : ℝ) :
    matMul (rank1Defect v s) (rank1Defect v t) = rank1Defect v (s*t) := by
  let A : Matrix (Fin n) (Fin n) ℝ := rank1Defect v s
  let B : Matrix (Fin n) (Fin n) ℝ := rank1Defect v t
  let C : Matrix (Fin n) (Fin n) ℝ := rank1Defect v (s*t)
  change A * B = C
  dsimp only [A,B,C]
  change v ⬝ᵥ v = 1 at h
  have hp : Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
    rw [Matrix.vecMulVec_mul_vecMulVec, h, one_smul]
  simp only [defect_repr, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hp]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma gram {n : ℕ} (Q : Mat n) (v : Fin n → ℝ) (s : ℝ)
    (hQ : isOrthogonal Q) (hv : isUnitVec v) :
    matMul (matTrans (vnParam Q v s)) (vnParam Q v s) = rank1Defect v (s^2) := by
  let D : Matrix (Fin n) (Fin n) ℝ := rank1Defect v s
  let B : Matrix (Fin n) (Fin n) ℝ := Q
  let C : Matrix (Fin n) (Fin n) ℝ := rank1Defect v (s^2)
  change (B * D)ᵀ * (B * D) = C
  change Bᵀ * B = 1 at hQ
  have ht : Dᵀ = D := by
    dsimp [D]
    rw [defect_repr, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_vecMulVec]
  rw [Matrix.transpose_mul, ht]
  calc
    _ = D * (Bᵀ * B) * D := by simp only [Matrix.mul_assoc]
    _ = C := by
      rw [hQ, Matrix.mul_one]
      change matMul (rank1Defect v s) (rank1Defect v s) = rank1Defect v (s^2)
      rw [pow_two]
      exact defect_mul v hv s s

lemma defect_vec {n : ℕ} (v w : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    matVec (rank1Defect v s) w i = w i - (1-s)*v i*dot v w := by
  calc
    _ = ∑ j : Fin n, ((if i=j then w j else 0) - ((1-s)*v i)*(v j*w j)) := by
      unfold matVec rank1Defect
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i=j <;> simp [hij] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), ← Finset.mul_sum]
      rfl

lemma gram_norm {n : ℕ} (A : Mat n) (w : Fin n → ℝ) :
    dot (matVec A w) (matVec A w) = dot w (matVec (matMul (matTrans A) A) w) := by
  let B : Matrix (Fin n) (Fin n) ℝ := A
  change (B *ᵥ w) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ ((Bᵀ * B) *ᵥ w)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]

lemma unique_params {n : ℕ} (Q1 Q2 : Mat n) (v1 v2 : Fin n → ℝ) (s t : ℝ)
    (hQ1 : isOrthogonal Q1) (hQ2 : isOrthogonal Q2)
    (hv1 : isUnitVec v1) (hv2 : isUnitVec v2) (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t < 1) (he : vnParam Q1 v1 s = vnParam Q2 v2 t) :
    s = t ∧ (∀ i j, v1 i * v1 j = v2 i * v2 j) ∧ Q1 = Q2 := by
  have hg := gram Q1 v1 s hQ1 hv1
  rw [he, gram Q2 v2 t hQ2 hv2] at hg
  have hij (i j : Fin n) : (1-s^2)*(v1 i*v1 j) = (1-t^2)*(v2 i*v2 j) := by
    have hh := congrFun (congrFun hg i) j
    change (if i=j then 1 else 0) - (1-t^2)*(v2 i*v2 j) =
      (if i=j then 1 else 0) - (1-s^2)*(v1 i*v1 j) at hh
    linarith
  have hsum : (1-s^2)*dot v1 v1 = (1-t^2)*dot v2 v2 := by
    unfold dot
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hij i i)
  change dot v1 v1 = 1 at hv1
  change dot v2 v2 = 1 at hv2
  rw [hv1,hv2] at hsum
  have hst : s = t := by nlinarith
  subst t
  have hp (i j : Fin n) : v1 i*v1 j = v2 i*v2 j := by
    have hn : 0 < 1-s^2 := by nlinarith
    exact mul_left_cancel₀ hn.ne' (hij i j)
  have hd : rank1Defect v1 s = rank1Defect v2 s := by
    funext i j
    simp [rank1Defect, hp i j]
  refine ⟨rfl,hp,?_⟩
  unfold vnParam at he
  rw [← hd] at he
  have hinv := defect_mul v1 hv1 s s⁻¹
  rw [mul_inv_cancel₀ hs.ne', defect_one] at hinv
  let D : Matrix (Fin n) (Fin n) ℝ := rank1Defect v1 s
  let E : Matrix (Fin n) (Fin n) ℝ := rank1Defect v1 s⁻¹
  change D * E = 1 at hinv
  let B1 : Matrix (Fin n) (Fin n) ℝ := Q1
  let B2 : Matrix (Fin n) (Fin n) ℝ := Q2
  change B1 * D = B2 * D at he
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A * E) he
  change B1 = B2
  simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one] using hh

lemma dims (n : ℕ) (hn : n ≥ 1) :
      n * (n - 1) / 2 + (n - 1) + 1 = n * (n + 1) / 2 ∧
      (n * (n + 1) / 2 = n * n - n + 1 ↔ n = 1 ∨ n = 2) ∧
      (n ≥ 3 → n * (n + 1) / 2 + (n - 1) * (n - 2) / 2 = n * n - n + 1 ∧
        n * (n + 1) / 2 < n * n - n + 1) := by
  rcases n with _|_ | _ | k
  · omega
  · decide
  · decide
  · have evenprod (m : ℕ) : 2*(m*(m+1)/2) = m*(m+1) := by
      have := Nat.even_iff.mp (Nat.even_mul_succ_self m)
      omega
    change (k+3)*(k+2)/2+(k+2)+1=(k+3)*(k+4)/2 ∧
      ((k+3)*(k+4)/2=(k+3)*(k+3)-(k+3)+1 ↔ k+3=1 ∨ k+3=2) ∧
      (k+3 ≥ 3 → (k+3)*(k+4)/2+(k+2)*(k+1)/2=(k+3)*(k+3)-(k+3)+1 ∧
        (k+3)*(k+4)/2<(k+3)*(k+3)-(k+3)+1)
    have ha : 2*((k+3)*(k+4)/2) = k*k+7*k+12 := by rw [evenprod (k+3)]; ring
    have hb : 2*((k+3)*(k+2)/2) = k*k+5*k+6 := by
      rw [Nat.mul_comm (k+3) (k+2), evenprod (k+2)]
      ring
    have hc : 2*((k+2)*(k+1)/2) = k*k+3*k+2 := by
      rw [Nat.mul_comm (k+2) (k+1), evenprod (k+1)]
      ring
    have hd : (k+3)*(k+3) = k*k+6*k+9 := by ring
    omega

end OMA.P_mo_42134

open OMA.P_mo_42134

theorem OMA.solution : type_of% @OMA.S_mo_42134.main := by
  refine ⟨?_, disk, ?_, ?_, dims, ?_⟩
  · intro M
    obtain ⟨h1,h2,h3,h4,h5⟩ := basic M
    exact ⟨h1,h2,h3,h4,h5,so_char M,neg_char M⟩
  · intro n Q v s hQ hv
    refine ⟨gram Q v s hQ hv, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [gram_norm, gram Q v s hQ hv]
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [defect_vec, hw]
      ring
    · rw [gram_norm, gram Q v s hQ hv]
      change dot v v = 1 at hv
      calc
        dot v (matVec (rank1Defect v (s^2)) v) = s^2 * dot v v := by
          unfold dot
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [defect_vec, hv]
          ring
        _ = _ := by simp [hv]
    · rw [vnParam, defect_one]
      exact Matrix.mul_one Q
    · unfold isOrthogonal
      rw [gram Q v (-1) hQ hv]
      norm_num
      exact defect_one v
  · intro n Q1 Q2 v1 v2 s t
    exact unique_params Q1 Q2 v1 v2 s t
  · intro n hn
    dsimp
    rintro ⟨c,v,h⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have h00 := h i i
    have h11 := h j j
    have h01 := h i j
    norm_num [i,j] at h00 h11 h01
    rcases h01 with hc | hi | hj
    · simp [hc] at h00
    · simp [hi] at h00
    · simp [hj] at h11

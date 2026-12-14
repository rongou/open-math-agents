import OMAReductions.R_arxiv_2001_10246_R1

-- Step arxiv-2001.10246.R1.H2: projection of the merged root proof proofs/arxiv-2001.10246.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_arxiv_2001_10246.
-- Problem: arxiv-2001.10246
-- Credit: @antanairesis
open BigOperators Matrix
namespace ApwenianZeroOneCandidate
open OMA.S_arxiv_2001_10246 (hankel Apwenian01 ApwenianPM iter)
noncomputable section
abbrev F2:=ZMod 2
def bit (u: ℕ → Bool) (n: ℕ): F2:=if u n then 1 else 0
def H (c: ℕ → F2) (n s: ℕ): Matrix (Fin n) (Fin n) F2 :=
  Matrix.of fun i j=>c (i.val + j.val + s)
abbrev p0n (c: ℕ → F2) (n: ℕ):=H c n 0
def E (n: ℕ): Matrix (Fin (n + 1)) (Fin (n + 1)) F2 :=
  fun i j=>if i = Fin.last n ∧ j = Fin.last n then 1 else 0
/-! ## Packet 1: scalar identities, reduction of determinants -/
lemma p1s (x: F2): x + x = 0:=by
  fin_cases x <;> decide
lemma zmod2_mul_self (x: F2): x * x = x:=by
  fin_cases x <;> rfl
lemma p5z {k: ℤ} (hk: Odd k): (k: F2) = 1:=by
  rcases hk with ⟨m,rfl⟩
  push_cast
  simp only [show (2: F2) = 0 by decide,zero_mul,zero_add]
lemma hankelF2_det_eq_one (u: ℕ → Bool)
    (h: Apwenian01 (fun n=>if u n then 1 else 0)) (n: ℕ) :
    (p0n (bit u) n).det = 1:=by
  cases n with
  | zero=>simp
  | succ n =>
    let M: Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j=>if u (i.val + j.val) then 1 else 0
    have hM: M.det = hankel (fun k=>if u k then 1 else 0) (n + 1):=by
      rfl
    have hcast: (M.det: F2) = 1:=by
      rw [hM]
      exact p5z (h (n + 1) (by omega))
    have hmap: M.map (Int.cast: ℤ → F2) = p0n (bit u) (n + 1):=by
      ext i j
      simp only [M,Matrix.map_apply,Matrix.of_apply,H,bit,Nat.add_zero]
      cases u (i.val + j.val) <;> simp
    simpa only [Int.cast_det,hmap] using hcast
lemma c_zero_eq_one (c: ℕ → F2)
    (hH: ∀ n,(p0n c n).det = 1): c 0 = 1:=by
  have h:=hH 1
  rw [Matrix.det_fin_one] at h
  simpa [H] using h
lemma apwenian01_zero (u: ℕ → Bool)
    (h: Apwenian01 (fun n=>if u n then 1 else 0)): u 0 = true:=by
  have hz:=c_zero_eq_one (bit u) (hankelF2_det_eq_one u h)
  cases hu: u 0 <;> simp [bit,hu] at hz ⊢
/-! ## Packet 2: symmetric sums and traces -/
lemma p3I (n: ℕ) (F: Fin n → Fin n → F2)
    (hF: ∀ i j,F i j = F j i) :
    (∑ i,∑ j,F i j) = ∑ i,F i i:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc,Finset.sum_add_distrib]
    have hb:=ih (fun i j=>F i.castSucc j.castSucc)
      (fun i j=>hF i.castSucc j.castSucc)
    have hr: (∑ i: Fin n,F (Fin.last n) i.castSucc) =
        ∑ i: Fin n,F i.castSucc (Fin.last n) :=
      Finset.sum_congr rfl (fun i _=>hF _ _)
    rw [hb,hr]
    calc
      _ = (∑ i: Fin n,F i.castSucc i.castSucc) +
          ((∑ i: Fin n,F i.castSucc (Fin.last n)) +
           (∑ i: Fin n,F i.castSucc (Fin.last n))) +
          F (Fin.last n) (Fin.last n):=by ac_rfl
      _ = _:=by rw [p1s,add_zero]
lemma trace_mul_self_zmod2 (n: ℕ) (D: Matrix (Fin n) (Fin n) F2) :
    Matrix.trace (D * D) = Matrix.trace D:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [p3I n (fun i j=>D i j * D j i)
    (fun i j=>mul_comm _ _)]
  exact Finset.sum_congr rfl (fun i _=>zmod2_mul_self _)
lemma p9y (n: ℕ) (P Q: Matrix (Fin n) (Fin n) F2)
    (hP: ∀ i j,P i j = P j i) (hQ: ∀ i j,Q i j = Q j i) :
    Matrix.trace (P * Q) = ∑ i,P i i * Q i i:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact p3I n (fun i j=>P i j * Q j i)
    (fun i j=>by rw [hP i j,hQ j i])
lemma weighted_diag_id (n: ℕ) (A P: Matrix (Fin (n + 1)) (Fin (n + 1)) F2)
    (hP: ∀ i j,P i j = P j i) (hPA: P * A = 1) :
    (∑ i,P i i * A i 0) = A 0 0:=by
  let w: Fin (n + 1) → F2:=fun i=>A i 0
  have hrow (i: Fin (n + 1)): (∑ j,P i j * w j) = if i = 0 then 1 else 0:=by
    have h:=congrFun (congrFun hPA i) 0
    simpa [w,Matrix.mul_apply,Matrix.one_apply] using h
  have hsym (i j: Fin (n + 1)): w i * P i j * w j = w j * P j i * w i:=by
    rw [hP i j]
    ac_rfl
  change (∑ i,P i i * w i) = w 0
  calc
    _ = ∑ i,w i * P i i * w i:=by
      apply Finset.sum_congr rfl
      intro i _
      calc
        P i i * w i = P i i * (w i * w i):=by rw [zmod2_mul_self]
        _ = w i * P i i * w i:=by ac_rfl
    _ = ∑ i,∑ j,w i * P i j * w j :=
      (p3I _ _ hsym).symm
    _ = ∑ i,w i * (∑ j,P i j * w j):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _=>mul_assoc _ _ _)
    _ = ∑ i,(if i = 0 then w i else 0):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrow]
      split_ifs <;> simp
    _ = w 0:=by simp
lemma trace_reduction_zmod2 (n: ℕ) (P B C E: Matrix (Fin n) (Fin n) F2)
    (hC: C = B * P * B + E) :
    Matrix.trace (P * (B + C)) = Matrix.trace (P * E):=by
  rw [hC]
  simp only [mul_add,Matrix.trace_add]
  have hassoc: P * (B * P * B) = (P * B) * (P * B):=by
    simp only [mul_assoc]
  simp only [hassoc,trace_mul_self_zmod2,← add_assoc,p1s,zero_add]
/-! ## Packet 3: inverse cofactors and symmetry -/
lemma H_transpose (c: ℕ → F2) (n s: ℕ): (H c n s).transpose = H c n s:=by
  ext i j
  simp [H,Nat.add_comm]
lemma H_inv_symm (c: ℕ → F2) (n: ℕ) (i j: Fin n) :
    (p0n c n)⁻¹ i j = (p0n c n)⁻¹ j i:=by
  have h: ((p0n c n)⁻¹).transpose = (p0n c n)⁻¹:=by
    rw [Matrix.transpose_nonsing_inv,H_transpose]
  exact (congrFun (congrFun h j) i)
lemma p64 (c: ℕ → F2) (n: ℕ)
    (h₁: (p0n c n).det = 1) (h₂: (p0n c (n + 1)).det = 1) :
    (p0n c (n + 1))⁻¹ (Fin.last n) (Fin.last n) = 1:=by
  have hsub: (p0n c (n + 1)).submatrix (Fin.last n).succAbove
      (Fin.last n).succAbove = p0n c n:=by
    ext i j
    simp [H,Fin.succAbove_last]
  have hneg: (-1: F2) = 1:=by decide
  rw [Matrix.inv_def,h₂,Ring.inverse_one,one_smul,
    Matrix.adjugate_fin_succ_eq_det_submatrix,hsub,h₁]
  simp [hneg]
/-! ## Packet 4a: shifted column and inverse identities -/
lemma H_inv_left (c: ℕ → F2) (m: ℕ) (hd: (p0n c m).det = 1) :
    (p0n c m)⁻¹ * p0n c m = 1:=by
  apply Matrix.nonsing_inv_mul
  rw [hd]
  exact isUnit_one
lemma H_inv_right (c: ℕ → F2) (m: ℕ) (hd: (p0n c m).det = 1) :
    p0n c m * (p0n c m)⁻¹ = 1:=by
  apply Matrix.mul_nonsing_inv
  rw [hd]
  exact isUnit_one
lemma p4Y (x y: F2) (h: x + y = 0): x = y:=by
  exact add_left_cancel ((p1s x).trans h.symm)
lemma shifted_column (c: ℕ → F2) (m: ℕ) (hd: (p0n c m).det = 1)
    (i j: Fin m) (hj: j.val + 1 < m) :
    (H c m 1 * (p0n c m)⁻¹ * H c m 1) i j = H c m 2 i j:=by
  let j': Fin m:= ⟨j.val + 1,hj⟩
  let P:=(p0n c m)⁻¹
  have hcol (k: Fin m): H c m 1 k j = p0n c m k j':=by
    simp [H,j',Nat.add_assoc]
  have hPB (k: Fin m): (P * H c m 1) k j = (1: Matrix (Fin m) (Fin m) F2) k j':=by
    calc
      _ = (P * p0n c m) k j':=by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun l _=>by rw [hcol l])
      _ = _:=by rw [show P * p0n c m = 1 from H_inv_left c m hd]
  change (H c m 1 * P * H c m 1) i j = _
  rw [mul_assoc,Matrix.mul_apply]
  simp_rw [hPB]
  have hunit: (∑ k,H c m 1 i k * (1: Matrix (Fin m) (Fin m) F2) k j') =
      H c m 1 i j':=by
    simpa only [Matrix.mul_apply] using
      congrFun (congrFun (mul_one (H c m 1)) i) j'
  rw [hunit]
  simp [H,j',Nat.add_assoc]
/-! ## Packet 4b: inverse-column corner argument -/
lemma shifted_corner (c: ℕ → F2) (n: ℕ)
    (hd: ∀ m,(p0n c m).det = 1) :
    (H c (n + 1) 1 * (p0n c (n + 1))⁻¹ * H c (n + 1) 1)
      (Fin.last n) (Fin.last n) + 1 = H c (n + 1) 2 (Fin.last n) (Fin.last n):=by
  let m:=n + 1
  let A:=p0n c m
  let P:=A⁻¹
  let B:=H c m 1
  let G:=p0n c (m + 1)
  let Q:=G⁻¹
  let l: Fin (m + 1):=Fin.last m
  let b: Fin m:=Fin.last n
  let y: Matrix (Fin m) (Fin 1) F2:=fun i _=>Q i.castSucc l
  let v: Matrix (Fin m) (Fin 1) F2:=fun i _=>B i b
  have hGQ: G * Q = 1:=H_inv_right c (m + 1) (hd _)
  have hQll: Q l l = 1:=p64 c m (hd _) (hd _)
  have hborder (i: Fin m): G i.castSucc l = B i b:=by
    change c (i.val + (n + 1) + 0) = c (i.val + n + 1)
    congr 1
  have hborder' (i: Fin m): G l i.castSucc = B b i:=by
    change c ((n + 1) + i.val + 0) = c (n + i.val + 1)
    congr 1
    omega
  have hGll: G l l = H c m 2 b b:=by
    change c ((n + 1) + (n + 1) + 0) = c (n + n + 2)
    congr 1
    omega
  have hAy: A * y = v:=by
    ext i j
    have h:=congrFun (congrFun hGQ i.castSucc) l
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc] at h
    have hne: i.castSucc ≠ l:=by
      intro he
      have:=congrArg Fin.val he
      simp [l] at this
      omega
    rw [Matrix.one_apply_ne hne,hQll,mul_one,hborder] at h
    change (∑ k: Fin m,A i k * Q k.castSucc l) + B i b = 0 at h
    change (∑ k: Fin m,A i k * Q k.castSucc l) = B i b
    exact p4Y _ _ h
  have hy: P * v = y:=by
    rw [← hAy,← Matrix.mul_assoc P A y,
      show P * A = 1 from H_inv_left c m (hd _),Matrix.one_mul]
  have hPB (i: Fin m): (P * B) i b = Q i.castSucc l:=by
    have h:=congrFun (congrFun hy i) (0: Fin 1)
    change (P * v) i (0: Fin 1) = y i 0 at h
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    exact h
  have hcorner: (B * P * B) b b = ∑ i: Fin m,B b i * Q i.castSucc l:=by
    rw [mul_assoc,Matrix.mul_apply]
    simp_rw [hPB]
  have h:=congrFun (congrFun hGQ l) l
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.one_apply_eq,
    hQll,mul_one,hGll] at h
  simp_rw [hborder'] at h
  change (B * P * B) b b + 1 = H c m 2 b b
  rw [hcorner]
  have hs:=congrArg (fun x: F2=>(∑ i: Fin m,B b i * Q i.castSucc l) + x) h
  simpa only [← add_assoc,p1s,zero_add] using hs.symm
lemma hankel_identity (c: ℕ → F2) (n: ℕ)
    (hd: ∀ m,(p0n c m).det = 1) :
    H c (n + 1) 2 = H c (n + 1) 1 * (p0n c (n + 1))⁻¹ * H c (n + 1) 1 + E n:=by
  let B:=H c (n + 1) 1
  let P:=(p0n c (n + 1))⁻¹
  have hsym: (B * P * B).transpose = B * P * B:=by
    have hp: P.transpose = P:=by
      change ((p0n c (n + 1))⁻¹).transpose = _
      rw [Matrix.transpose_nonsing_inv,H_transpose]
    have hb: B.transpose = B:=H_transpose c (n + 1) 1
    simp only [Matrix.transpose_mul,hb,hp,mul_assoc]
  have hs (i j: Fin (n + 1)): (B * P * B) i j = (B * P * B) j i :=
    congrFun (congrFun hsym j) i
  ext i j
  change H c (n + 1) 2 i j = (B * P * B) i j + E n i j
  by_cases hj: j = Fin.last n
  · subst j
    by_cases hi: i = Fin.last n
    · subst i
      simpa [E,B,P] using (shifted_corner c n hd).symm
    · have hil: i.val + 1 < n + 1:=by
        have hn: i.val ≠ n:=fun h=>hi (Fin.ext h)
        omega
      rw [hs i (Fin.last n),shifted_column c (n + 1) (hd _) _ _ hil]
      simp [E,hi,H,Nat.add_comm]
  · have hjl: j.val + 1 < n + 1:=by
      have hn: j.val ≠ n:=fun h=>hj (Fin.ext h)
      omega
    rw [shifted_column c (n + 1) (hd _) _ _ hjl]
    simp [E,hj]
/-! ## Packet 5: final assembly -/
lemma trace_E (c: ℕ → F2) (n: ℕ) (hd: ∀ m,(p0n c m).det = 1) :
    Matrix.trace ((p0n c (n + 1))⁻¹ * E n) = 1:=by
  let P:=(p0n c (n + 1))⁻¹
  rw [p9y (n + 1) P (E n) (H_inv_symm c (n + 1))
    (fun i j=>by simp [E,and_comm])]
  calc
    _ = ∑ i: Fin (n + 1),if i = Fin.last n then P (Fin.last n) (Fin.last n) else 0:=by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi: i = Fin.last n
      · subst i; simp [E]
      · simp [E,hi]
    _ = P (Fin.last n) (Fin.last n):=by simp
    _ = 1:=p64 c n (hd _) (hd _)
theorem p7s (c: ℕ → F2)
    (hH: ∀ n: ℕ,(p0n c n).det = 1) :
    ∀ n: ℕ,c n = c (2 * n + 1) + c (2 * n + 2):=by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  let A:=p0n c (n + 1)
  let P:=A⁻¹
  let B:=H c (n + 1) 1
  let C:=H c (n + 1) 2
  have hP:=H_inv_symm c (n + 1)
  have htr: Matrix.trace (P * (B + C)) = 1 :=
    (trace_reduction_zmod2 (n + 1) P B C (E n) (hankel_identity c n hH)).trans
      (trace_E c n hH)
  have hsum: (∑ i: Fin (n + 1),P i i * (c (2*i.val+1) + c (2*i.val+2))) = 1:=by
    rw [p9y (n + 1) P (B+C) hP
      (fun i j=>by simp [B,C,H,Nat.add_comm])] at htr
    simpa [B,C,H,two_mul] using htr
  have hw: (∑ i: Fin (n + 1),P i i * c i.val) = 1:=by
    have h:=weighted_diag_id n A P hP (H_inv_left c (n+1) (hH _))
    simpa [A,H,c_zero_eq_one c hH] using h
  have he:=hw.trans hsum.symm
  simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] at he
  have hinit: (∑ i: Fin n,P i.castSucc i.castSucc * c i.val) =
      ∑ i: Fin n,P i.castSucc i.castSucc * (c (2*i.val+1) + c (2*i.val+2)):=by
    exact Finset.sum_congr rfl (fun i _=>by rw [ih i.val i.isLt])
  have hlast: P (Fin.last n) (Fin.last n) = 1 :=
    p64 c n (hH _) (hH _)
  rw [hinit,hlast] at he
  simp only [one_mul] at he
  exact add_left_cancel he
theorem p0z (u: ℕ → Bool)
    (h: Apwenian01 (fun n=>if u n then 1 else 0)) :
    u 0 = true ∧ ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2) :=
  ⟨apwenian01_zero u h,p7s (bit u) (hankelF2_det_eq_one u h)⟩
/-! ## Packet 6: signed criterion, scalar algebra and recurrence extraction -/
def p0T (u: ℕ → Bool) (n: ℕ): ℤ :=
  if u n then 1 else -1
def p8q (u: ℕ → Bool) (n: ℕ): ℤ :=
  (if u (n + 1) then 1 else 0) - (if u n then 1 else 0)
def pu (c: ℕ → F2) (n: ℕ): F2:=c n + c (n + 1)
lemma signedValue_cast (u: ℕ → Bool) (n: ℕ) :
    (p0T u n: F2) = 1:=by
  cases h: u n <;> simp [p0T,h]
lemma signedValue_sub (u: ℕ → Bool) (n: ℕ) :
    p0T u (n + 1) - p0T u n = 2 * p8q u n:=by
  cases h₀: u n <;> cases h₁: u (n + 1) <;>
    norm_num [p0T,p8q,h₀,h₁]
lemma signedDiff_cast (u: ℕ → Bool) (n: ℕ) :
    (p8q u n: F2) = pu (bit u) n:=by
  cases h₀: u n <;> cases h₁: u (n + 1) <;>
    simp [p8q,pu,bit,h₀,h₁] <;> decide
theorem p95 (t: ℕ → F2)
    (hH: ∀ n,(p0n (pu t) n).det = 1) :
    ∀ n,t (2 * n + 1) = 1 + t n:=by
  let r: ℕ → F2:=fun n=>t n + t (2 * n + 1)
  have hstep (n: ℕ): r n + r (n + 1) = 0:=by
    have hx: t n + t (n + 1) =
        (t (2 * n + 1) + t (2 * n + 2)) +
        (t (2 * n + 2) + t (2 * n + 3)) :=
      p7s (pu t) hH n
    change (t n + t (2 * n + 1)) +
      (t (n + 1) + t (2 * (n + 1) + 1)) = 0
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    calc
      _ = (t n + t (n + 1)) + (t (2 * n + 1) + t (2 * n + 3)):=by ac_rfl
      _ = 0:=by
        rw [hx]
        calc
          _ = (t (2 * n + 1) + t (2 * n + 1)) +
              (t (2 * n + 2) + t (2 * n + 2)) +
              (t (2 * n + 3) + t (2 * n + 3)):=by ac_rfl
          _ = 0:=by simp only [p1s,zero_add]
  have hr: ∀ n,r n = 1:=by
    intro n
    induction n with
    | zero=>exact c_zero_eq_one (pu t) hH
    | succ n ih =>
      exact (p4Y (r n) (r (n + 1)) (hstep n)).symm.trans ih
  intro n
  have h:=hr n
  change t n + t (2 * n + 1) = 1 at h
  calc
    t (2 * n + 1) = t n + (t n + t (2 * n + 1)):=by
      rw [← add_assoc,p1s,zero_add]
    _ = 1 + t n:=by rw [h,add_comm]
/-! ## Packet 7: row differences -/
def p0j (K: Type*) [CommRing K] (n: ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j=>(if j = i then 1 else 0) - (if j.val + 1 = i.val then 1 else 0)
lemma rowDiffMatrix_det (K: Type*) [CommRing K] (n: ℕ) :
    (p0j K n).det = 1:=by
  have ht: (p0j K n).IsLowerTriangular:=by
    intro i j hij
    change i.val < j.val at hij
    have hne: j ≠ i:=by
      intro h
      subst j
      omega
    have hp: j.val + 1 ≠ i.val:=by omega
    simp [p0j,hne,hp]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  have hd (i: Fin (n + 1)): p0j K n i i = 1:=by
    simp [p0j]
  simp only [hd,Finset.prod_const_one]
lemma rowDiffMatrix_zero (K: Type*) [CommRing K] (n: ℕ)
    (j: Fin (n + 1)) :
    p0j K n 0 j = if j = 0 then 1 else 0:=by
  simp [p0j]
lemma rowDiffMatrix_succ (K: Type*) [CommRing K] (n: ℕ)
    (i: Fin n) (j: Fin (n + 1)) :
    p0j K n i.succ j =
      (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0):=by
  have hp: j.val + 1 = i.succ.val ↔ j = i.castSucc:=by
    constructor
    · intro h
      apply Fin.ext
      change j.val = i.val
      change j.val + 1 = i.val + 1 at h
      omega
    · intro h
      subst j
      rfl
  simp only [p0j,hp]
lemma rowDiff_select (K: Type*) [CommRing K] (n: ℕ)
    (a: Fin (n + 1)) (f: Fin (n + 1) → K) :
    (∑ k,(if k = a then (1: K) else 0) * f k) = f a:=by
  calc
    _ = ∑ k,if k = a then f k else 0:=by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ = _:=by simp
lemma rowDiff_mul_zero (K: Type*) [CommRing K] (n: ℕ)
    (M: Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j: Fin (n + 1)) :
    (p0j K n * M) 0 j = M 0 j:=by
  simp only [Matrix.mul_apply,rowDiffMatrix_zero]
  exact rowDiff_select K n 0 (fun k=>M k j)
lemma rowDiff_mul_succ (K: Type*) [CommRing K] (n: ℕ)
    (M: Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i: Fin n) (j: Fin (n + 1)) :
    (p0j K n * M) i.succ j = M i.succ j - M i.castSucc j:=by
  simp only [Matrix.mul_apply,rowDiffMatrix_succ,sub_mul,Finset.sum_sub_distrib]
  rw [rowDiff_select K n i.succ (fun k=>M k j),
    rowDiff_select K n i.castSucc (fun k=>M k j)]
def p6W (u: ℕ → Bool) (m: ℕ): Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j=>p0T u (i.val + j.val)
lemma signedHankel_det (u: ℕ → Bool) (m: ℕ) :
    (p6W u m).det = hankel (p0T u) m:=by
  rfl
lemma signedRowDiff_det (u: ℕ → Bool) (n: ℕ) :
    (p0j ℤ n * p6W u (n + 1)).det =
      hankel (p0T u) (n + 1):=by
  rw [Matrix.det_mul,rowDiffMatrix_det,one_mul,signedHankel_det]
lemma signedRowDiff_zero (u: ℕ → Bool) (n: ℕ) (j: Fin (n + 1)) :
    (p0j ℤ n * p6W u (n + 1)) 0 j = p0T u j.val:=by
  rw [rowDiff_mul_zero]
  change p0T u (0 + j.val) = p0T u j.val
  rw [zero_add]
lemma signedRowDiff_succ (u: ℕ → Bool) (n: ℕ)
    (i: Fin n) (j: Fin (n + 1)) :
    (p0j ℤ n * p6W u (n + 1)) i.succ j =
      2 * p8q u (i.val + j.val):=by
  rw [rowDiff_mul_succ]
  change p0T u (i.val + 1 + j.val) - p0T u (i.val + j.val) = _
  rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega]
  exact signedValue_sub u (i.val + j.val)
/-! ## Packet 8: normalized integer determinant -/
def p1b (u: ℕ → Bool) (n: ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j=>Fin.cases (p0T u j.val)
    (fun k: Fin n=>p8q u (k.val + j.val)) i
lemma p94 (u: ℕ → Bool) (n: ℕ) (j: Fin (n + 1)) :
    p1b u n 0 j = p0T u j.val:=by
  simp [p1b]
lemma p93 (u: ℕ → Bool) (n: ℕ)
    (i: Fin n) (j: Fin (n + 1)) :
    p1b u n i.succ j = p8q u (i.val + j.val):=by
  simp [p1b]
def p8s (n: ℕ): Fin (n + 1) → ℤ :=
  Fin.cases 1 (fun _: Fin n=>2)
lemma signedScale_det (n: ℕ) :
    (Matrix.diagonal (p8s n)).det = (2: ℤ) ^ n:=by
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp [p8s]
lemma signedRowDiff_factor (u: ℕ → Bool) (n: ℕ) :
    p0j ℤ n * p6W u (n + 1) =
      Matrix.diagonal (p8s n) * p1b u n:=by
  ext i j
  rw [Matrix.diagonal_mul]
  refine Fin.cases ?_ (fun k=> ?_) i
  · rw [signedRowDiff_zero,p94]
    simp [p8s]
  · rw [signedRowDiff_succ,p93]
    simp [p8s]
lemma signedHankel_factor (u: ℕ → Bool) (n: ℕ) :
    hankel (p0T u) (n + 1) = (2: ℤ) ^ n * (p1b u n).det:=by
  calc
    _ = (p0j ℤ n * p6W u (n + 1)).det :=
      (signedRowDiff_det u n).symm
    _ = (Matrix.diagonal (p8s n) * p1b u n).det:=by
      rw [signedRowDiff_factor]
    _ = _:=by rw [Matrix.det_mul,signedScale_det]
lemma signedHankel_quotient (u: ℕ → Bool) (n: ℕ) :
    hankel (p0T u) (n + 1) / (2: ℤ) ^ n = (p1b u n).det:=by
  rw [signedHankel_factor]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero n (by decide: (2: ℤ) ≠ 0))
lemma signedNormalized_odd (u: ℕ → Bool)
    (h: ApwenianPM (p0T u)) (n: ℕ): Odd (p1b u n).det:=by
  have ho:=(h (n + 1) (by omega)).2
  have hq: (n + 1) - 1 = n:=by omega
  rw [hq,signedHankel_quotient] at ho
  exact ho
lemma signedNormalized_cast_det (u: ℕ → Bool)
    (h: ApwenianPM (p0T u)) (n: ℕ) :
    ((p1b u n).map (Int.cast: ℤ → F2)).det = 1:=by
  rw [← Int.cast_det]
  exact p5z (signedNormalized_odd u h n)
/-! ## Packet 9: column differences over F2 -/
lemma rowDiff_right_apply (K: Type*) [CommRing K] (n: ℕ)
    (M: Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i j: Fin (n + 1)) :
    (M * (p0j K n).transpose) i j =
      (p0j K n * M.transpose) j i:=by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
lemma rowDiff_right_zero (K: Type*) [CommRing K] (n: ℕ)
    (M: Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i: Fin (n + 1)) :
    (M * (p0j K n).transpose) i 0 = M i 0:=by
  exact (rowDiff_right_apply K n M i 0).trans
    (rowDiff_mul_zero K n M.transpose i)
lemma rowDiff_right_succ (K: Type*) [CommRing K] (n: ℕ)
    (M: Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i: Fin (n + 1)) (j: Fin n) :
    (M * (p0j K n).transpose) i j.succ =
      M i j.succ - M i j.castSucc:=by
  exact (rowDiff_right_apply K n M i j.succ).trans
    (rowDiff_mul_succ K n M.transpose j i)
lemma zmod2_sub_eq_add (x y: F2): x - y = x + y:=by
  apply sub_eq_iff_eq_add.mpr
  rw [add_assoc,p1s,add_zero]
def p26 (u: ℕ → Bool) (n: ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F2 :=
  (p1b u n).map (Int.cast: ℤ → F2)
lemma p7E (u: ℕ → Bool) (n: ℕ) (j: Fin (n + 1)) :
    p26 u n 0 j = 1:=by
  simp only [p26,Matrix.map_apply,p94,
    signedValue_cast]
lemma signedNormalizedF2_succ (u: ℕ → Bool) (n: ℕ)
    (i: Fin n) (j: Fin (n + 1)) :
    p26 u n i.succ j = pu (bit u) (i.val + j.val):=by
  simp only [p26,Matrix.map_apply,p93,
    signedDiff_cast]
def p1a (u: ℕ → Bool) (n: ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F2 :=
  p26 u n * (p0j F2 n).transpose
lemma signedColumnDiff_det (u: ℕ → Bool) (n: ℕ) :
    (p1a u n).det = (p26 u n).det:=by
  rw [p1a,Matrix.det_mul,Matrix.det_transpose,rowDiffMatrix_det,mul_one]
lemma signedColumnDiff_zero_zero (u: ℕ → Bool) (n: ℕ) :
    p1a u n 0 0 = 1:=by
  rw [p1a,rowDiff_right_zero,p7E]
lemma signedColumnDiff_zero_succ (u: ℕ → Bool) (n: ℕ) (j: Fin n) :
    p1a u n 0 j.succ = 0:=by
  simp only [p1a,rowDiff_right_succ,p7E,sub_self]
lemma signedColumnDiff_succ_succ (u: ℕ → Bool) (n: ℕ) (i j: Fin n) :
    p1a u n i.succ j.succ =
      pu (pu (bit u)) (i.val + j.val):=by
  simp only [p1a,rowDiff_right_succ,signedNormalizedF2_succ]
  change pu (bit u) (i.val + (j.val + 1)) -
    pu (bit u) (i.val + j.val) =
    pu (bit u) (i.val + j.val) +
    pu (bit u) (i.val + j.val + 1)
  rw [← Nat.add_assoc,zmod2_sub_eq_add,add_comm]
lemma signedColumnDiff_minor (u: ℕ → Bool) (n: ℕ) :
    (p1a u n).submatrix Fin.succ Fin.succ =
      p0n (pu (pu (bit u))) n:=by
  ext i j
  change p1a u n i.succ j.succ = _
  exact signedColumnDiff_succ_succ u n i j
lemma signedColumnDiff_minor_det (u: ℕ → Bool) (n: ℕ) :
    (p1a u n).det =
      (p0n (pu (pu (bit u))) n).det:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [signedColumnDiff_zero_zero,signedColumnDiff_zero_succ,
    Fin.val_zero,pow_zero,one_mul,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,Fin.succAbove_zero]
  rw [signedColumnDiff_minor]
lemma signedNormalized_delta_det (u: ℕ → Bool) (n: ℕ) :
    (p26 u n).det =
      (p0n (pu (pu (bit u))) n).det:=by
  exact (signedColumnDiff_det u n).symm.trans (signedColumnDiff_minor_det u n)
/-! ## Packet 10: final signed criterion -/
theorem apwenianPM_delta_det (u: ℕ → Bool)
    (h: ApwenianPM (p0T u)) :
    ∀ n,(p0n (pu (pu (bit u))) n).det = 1:=by
  intro n
  exact (signedNormalized_delta_det u n).symm.trans
    (signedNormalized_cast_det u h n)
theorem p3F (u: ℕ → Bool)
    (h: ApwenianPM (fun n=>if u n then 1 else -1)) :
    ∀ n,pu (bit u) (2 * n + 1) = 1 + pu (bit u) n :=
  p95 (pu (bit u)) (apwenianPM_delta_det u h)
/-! ## Packet 11: eventual periodicity obstruction -/
def p0 {α: Type*} (a: ℕ → α): Prop :=
  ∃ N p: ℕ,0 < p ∧ ∀ k: ℕ,N ≤ k → a (k + p) = a k
lemma p3G {α β: Type*} (a: ℕ → α) (f: α → β)
    (h: p0 a): p0 (fun k=>f (a k)):=by
  rcases h with ⟨N,p,hp,hper⟩
  exact ⟨N,p,hp,fun k hk=>congrArg f (hper k hk)⟩
lemma rayHankel_det_zero {R: Type*} [CommRing R] (a: ℕ → R)
    (N p m: ℕ) (hp: 0 < p) (hm: N + p < m)
    (hper: ∀ k: ℕ,N ≤ k → a (k + p) = a k) :
    (Matrix.of fun i j: Fin m=>a (i.val + j.val)).det = 0:=by
  let i: Fin m:= ⟨N,by omega⟩
  let j: Fin m:= ⟨N + p,hm⟩
  have hij: i ≠ j:=by
    intro he
    have hv:=congrArg Fin.val he
    change N = N + p at hv
    omega
  apply Matrix.det_zero_of_row_eq (i:=i) (j:=j) hij
  funext k
  change a (N + k.val) = a (N + p + k.val)
  rw [show N + p + k.val = (N + k.val) + p by omega]
  exact (hper (N + k.val) (by omega)).symm
lemma p3w (a: ℕ → ℤ)
    (h: p0 a): ∃ m: ℕ,1 ≤ m ∧ hankel a m = 0:=by
  rcases h with ⟨N,p,hp,hper⟩
  refine ⟨N + p + 1,by omega,?_⟩
  exact rayHankel_det_zero a N p (N + p + 1) hp (by omega) hper
lemma apwenian01_not_periodic_int (a: ℕ → ℤ) (h: Apwenian01 a) :
    ¬ p0 a:=by
  intro hper
  obtain ⟨m,hm,hz⟩:=p3w a hper
  have hb:=p5z (h m hm)
  simp [hz] at hb
lemma apwenianPM_not_periodic_int (a: ℕ → ℤ) (h: ApwenianPM a) :
    ¬ p0 a:=by
  intro hper
  obtain ⟨m,hm,hz⟩:=p3w a hper
  have hb:=p5z (h m hm).2
  simp [hz] at hb
theorem p0p (u: ℕ → Bool)
    (h: Apwenian01 (fun n=>if u n then 1 else 0)) :
    ¬ p0 u:=by
  intro hper
  exact apwenian01_not_periodic_int _ h
    (p3G u (fun b=>if b then (1: ℤ) else 0) hper)
theorem p21 (u: ℕ → Bool)
    (h: ApwenianPM (fun n=>if u n then 1 else -1)) :
    ¬ p0 u:=by
  intro hper
  exact apwenianPM_not_periodic_int _ h
    (p3G u (fun b=>if b then (1: ℤ) else -1) hper)
/-! ## Packet 12: transferring eventual periodicity -/
lemma rayEventuallyPeriodic_delta (c: ℕ → F2)
    (h: p0 c): p0 (pu c):=by
  rcases h with ⟨N,p,hp,hper⟩
  refine ⟨N,p,hp,?_⟩
  intro k hk
  unfold pu
  rw [hper k hk,show k + p + 1 = k + 1 + p by omega,
    hper (k + 1) (by omega)]
lemma p8Y (c: ℕ → F2)
    (h: p0 (pu c)): p0 c:=by
  rcases h with ⟨N,p,hp,hper⟩
  let q: ℕ → F2:=fun k=>c k + c (k + p)
  have hstep (k: ℕ) (hk: N ≤ k): q k = q (k + 1):=by
    apply p4Y
    change (c k + c (k + p)) + (c (k + 1) + c (k + 1 + p)) = 0
    calc
      _ = pu c k + pu c (k + p):=by
        unfold pu
        rw [show k + 1 + p = k + p + 1 by omega]
        ac_rfl
      _ = 0:=by rw [hper k hk,p1s]
  have hshift (k: ℕ) (hk: N ≤ k) (d: ℕ): q (k + d) = q k:=by
    induction d with
    | zero=>simp
    | succ d ih =>
      change q (k + d + 1) = q k
      exact (hstep (k + d) (by omega)).symm.trans ih
  refine ⟨N,p + p,by omega,?_⟩
  intro k hk
  have he: c (k + p) + c (k + p + p) = c k + c (k + p) :=
    hshift k hk p
  have he': c (k + p) + c (k + p + p) = c (k + p) + c k :=
    he.trans (add_comm _ _)
  simpa only [Nat.add_assoc] using add_left_cancel he'
lemma p42 (c: ℕ → F2) :
    p0 (pu c) ↔ p0 c :=
  ⟨p8Y c,rayEventuallyPeriodic_delta c⟩
def apwPrefix (c: ℕ → F2): ℕ → F2
  | 0=>0
  | n + 1=>apwPrefix c n + c n
lemma apwDelta_prefix (c: ℕ → F2): pu (apwPrefix c) = c:=by
  funext n
  change apwPrefix c n + (apwPrefix c n + c n) = c n
  rw [← add_assoc,p1s,zero_add]
lemma p7Y (c: ℕ → F2) :
    p0 (apwPrefix c) ↔ p0 c:=by
  have h:=p42 (apwPrefix c)
  rw [apwDelta_prefix] at h
  exact h.symm
lemma p4v (u: ℕ → Bool) :
    p0 (bit u) ↔ p0 u:=by
  constructor
  · rintro ⟨N,p,hp,hper⟩
    refine ⟨N,p,hp,?_⟩
    intro k hk
    have h:=hper k hk
    cases h₀: u (k + p) <;> cases h₁: u k <;>
      simp [bit,h₀,h₁] at h ⊢
  · intro h
    exact p3G u (fun b=>if b then (1: F2) else 0) h
lemma apw_aperiodicity_transfer (u: ℕ → Bool) (h: ¬ p0 u) :
    (¬ p0 (bit u)) ∧
    (¬ p0 (pu (bit u))) ∧
    (¬ p0 (apwPrefix (bit u))):=by
  have hb: ¬ p0 (bit u) :=
    fun he=>h ((p4v u).mp he)
  exact ⟨hb,fun he=>hb ((p42 (bit u)).mp he),
    fun he=>hb ((p7Y (bit u)).mp he)⟩
/-! ## Packet 13: finite-word substitution -/
def pg {α β: Type*} (σ: α → List β) (w: List α): List β :=
  w.flatMap σ
def pI {α: Type*} (w v: List α): Prop :=
  ∃ t: List α,v = w ++ t
lemma p0w {α β: Type*} (σ: α → List β) :
    pg σ [] = []:=rfl
lemma pJ {α β: Type*} (σ: α → List β) (a: α) (w: List α) :
    pg σ (a :: w) = σ a ++ pg σ w:=rfl
lemma p1L {α β: Type*} (σ: α → List β) (w v: List α) :
    pg σ (w ++ v) = pg σ w ++ pg σ v:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    change σ a ++ pg σ (w ++ v) = (σ a ++ pg σ w) ++ pg σ v
    rw [ih,List.append_assoc]
lemma wordPrefix_refl {α: Type*} (w: List α): pI w w :=
  ⟨[],by simp⟩
lemma p9o {α: Type*} {w v z: List α}
    (h₁: pI w v) (h₂: pI v z): pI w z:=by
  rcases h₁ with ⟨s,hs⟩
  rcases h₂ with ⟨t,ht⟩
  refine ⟨s ++ t,?_⟩
  rw [ht,hs,List.append_assoc]
lemma wordPrefix_length {α: Type*} {w v: List α}
    (h: pI w v): w.length ≤ v.length:=by
  rcases h with ⟨t,rfl⟩
  rw [List.length_append]
  omega
lemma wordSubst_prefix {α β: Type*} (σ: α → List β) {w v: List α}
    (h: pI w v): pI (pg σ w) (pg σ v):=by
  rcases h with ⟨t,rfl⟩
  exact ⟨pg σ t,p1L σ w t⟩
lemma p4k {α β: Type*} (σ: α → List β)
    (hσ: ∀ a,σ a ≠ []) (w: List α) :
    w.length ≤ (pg σ w).length:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    have ha: 1 ≤ (σ a).length:=by
      cases h: σ a with
      | nil=>exact False.elim (hσ a h)
      | cons b t=>simp
    change w.length + 1 ≤ (σ a ++ pg σ w).length
    rw [List.length_append]
    omega
lemma p3A {α β: Type*} (σ: α → List β)
    (hσ: ∀ a,σ a ≠ []) (w: List α) (hw: w ≠ []) :
    pg σ w ≠ []:=by
  have hl:=p4k σ hσ w
  intro he
  rw [he] at hl
  cases w with
  | nil=>exact hw rfl
  | cons a t=>simp at hl
lemma wordSubst_comp {α β γ: Type*} (σ: α → List β) (τ: β → List γ)
    (w: List α) :
    pg τ (pg σ w) = pg (fun a=>pg τ (σ a)) w:=by
  induction w with
  | nil=>rfl
  | cons a w ih =>
    change pg τ (σ a ++ pg σ w) =
      pg τ (σ a) ++ pg (fun a=>pg τ (σ a)) w
    rw [p1L,ih]
/-! ## Packet 14: substitution powers and registered iteration -/
def pq {α: Type*} (σ: α → List α): ℕ → List α → List α
  | 0,w=>w
  | k + 1,w=>pg σ (pq σ k w)
lemma pR {α: Type*} (σ: α → List α) (w: List α) :
    pq σ 0 w = w:=rfl
lemma p1r {α: Type*} (σ: α → List α) (k: ℕ) (w: List α) :
    pq σ (k + 1) w = pg σ (pq σ k w):=rfl
lemma p7K {α: Type*} (σ: α → List α) (w: List α) :
    pq σ 1 w = pg σ w:=rfl
lemma wordSubstPower_nil {α: Type*} (σ: α → List α) (k: ℕ) :
    pq σ k [] = []:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [p1r,ih,p0w]
lemma p4T {α: Type*} (σ: α → List α) (k l: ℕ) (w: List α) :
    pq σ (k + l) w = pq σ k (pq σ l w):=by
  induction k with
  | zero=>rw [Nat.zero_add,pR]
  | succ k ih =>
    simp only [Nat.succ_add,p1r,ih]
lemma p5o {α: Type*} (σ: α → List α) (k: ℕ) (w v: List α) :
    pq σ k (w ++ v) = pq σ k w ++ pq σ k v:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [p1r,ih,p1L]
lemma p27 {α: Type*} (σ: α → List α) (k: ℕ) (w: List α) :
    pq σ k w = pg (fun a=>pq σ k [a]) w:=by
  induction w with
  | nil=>rw [wordSubstPower_nil,p0w]
  | cons a w ih =>
    change pq σ k ([a] ++ w) =
      pq σ k [a] ++ pg (fun a=>pq σ k [a]) w
    rw [p5o,ih]
lemma p1D (σ: Bool → List Bool) (c: Bool) (k: ℕ) :
    iter σ c k = pq σ k [c]:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    change pg σ (iter σ c k) = pg σ (pq σ k [c])
    rw [ih]
lemma iter_add (σ: Bool → List Bool) (c: Bool) (k l: ℕ) :
    iter σ c (k + l) = pq σ k (iter σ c l):=by
  simp only [p1D,p4T]
/-! ## Packet 15: nested prefixes and unbounded growth -/
lemma p7J {α: Type*} (σ: α → List α)
    (hσ: ∀ a,σ a ≠ []) (k: ℕ) (w: List α) (hw: w ≠ []) :
    pq σ k w ≠ []:=by
  induction k with
  | zero=>exact hw
  | succ k ih=>exact p3A σ hσ (pq σ k w) ih
lemma iter_one (σ: Bool → List Bool) (c: Bool): iter σ c 1 = σ c:=by
  simp [iter]
lemma p3k (σ: Bool → List Bool) (c: Bool)
    (hh: (σ c).head? = some c) (hl: 2 ≤ (σ c).length) :
    ∃ v: List Bool,σ c = c :: v ∧ v ≠ []:=by
  cases he: σ c with
  | nil=>simp [he] at hh
  | cons a v =>
    have ha: a = c:=by simpa [he] using hh
    subst a
    refine ⟨v,rfl,?_⟩
    intro hv
    subst v
    simp [he] at hl
lemma iter_succ_append (σ: Bool → List Bool) (c: Bool)
    (v: List Bool) (hv: σ c = c :: v) (k: ℕ) :
    iter σ c (k + 1) = iter σ c k ++ pq σ k v:=by
  rw [iter_add σ c k 1,iter_one,hv]
  change pq σ k ([c] ++ v) = _
  rw [p5o,← p1D]
lemma iter_prefix_succ (σ: Bool → List Bool) (c: Bool)
    (hh: (σ c).head? = some c) (hl: 2 ≤ (σ c).length) (k: ℕ) :
    pI (iter σ c k) (iter σ c (k + 1)):=by
  obtain ⟨v,hv,_⟩:=p3k σ c hh hl
  exact ⟨pq σ k v,iter_succ_append σ c v hv k⟩
lemma iter_prefix_of_le (σ: Bool → List Bool) (c: Bool)
    (hh: (σ c).head? = some c) (hl: 2 ≤ (σ c).length)
    {k l: ℕ} (hkl: k ≤ l): pI (iter σ c k) (iter σ c l):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hkl
  try clear hkl
  induction d with
  | zero=>exact wordPrefix_refl _
  | succ d ih =>
    exact p9o ih (iter_prefix_succ σ c hh hl (k + d))
lemma iter_length_lt_succ (σ: Bool → List Bool) (c: Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (k: ℕ) :
    (iter σ c k).length < (iter σ c (k + 1)).length:=by
  obtain ⟨v,hv,hn⟩:=p3k σ c hh hl
  have hne:=p7J σ hσ k v hn
  have hp: 0 < (pq σ k v).length:=by
    cases he: pq σ k v with
    | nil=>exact False.elim (hne he)
    | cons a w=>simp
  rw [iter_succ_append σ c v hv k,List.length_append]
  omega
lemma p6C (σ: Bool → List Bool) (c: Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (k: ℕ) :
    k + 1 ≤ (iter σ c k).length:=by
  induction k with
  | zero=>simp [iter]
  | succ k ih =>
    have hs:=iter_length_lt_succ σ c hσ hh hl k
    omega
lemma p8p (σ: Bool → List Bool) (c: Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (k j: ℕ) (hj: j ≤ k) :
    j < (iter σ c k).length:=by
  have hk:=p6C σ c hσ hh hl k
  omega
/-! ## Packet 16: the infinite fixed ray via finite prefixes -/
def pd {α: Type*} (u: ℕ → α) (n: ℕ): List α :=
  List.ofFn (fun i: Fin n=>u i.val)
lemma pH {α: Type*} (u: ℕ → α) (n: ℕ) :
    (pd u n).length = n:=by
  simp [pd]
lemma pO {α: Type*} (u: ℕ → α) (n i: ℕ)
    (hi: i < (pd u n).length): (pd u n)[i] = u i:=by
  simp [pd]
lemma p1I {α: Type*} (u: ℕ → α) (n: ℕ) :
    pd u (n + 1) = pd u n ++ [u n]:=by
  exact List.ofFn_succ_last (f:=fun i: Fin (n + 1)=>u i.val)
lemma p1K {α: Type*} (u: ℕ → α) (m n: ℕ) :
    pd u (m + n) = pd u m ++ pd (fun i=>u (m + i)) n:=by
  exact List.ofFn_add (f:=fun i: Fin (m + n)=>u i.val)
lemma p8u {α: Type*} (u: ℕ → α) {m n: ℕ} (hmn: m ≤ n) :
    pI (pd u m) (pd u n):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hmn
  exact ⟨pd (fun i=>u (m + i)) d,p1K u m d⟩
lemma p7I {α: Type*} {w v: List α} (h: pI w v)
    (i: ℕ) (hi: i < w.length) (hj: i < v.length): w[i] = v[i]:=by
  rcases h with ⟨t,rfl⟩
  exact List.getElem_append_left' hi t
lemma p2f {α: Type*} (u: ℕ → α) (w: List α)
    (h: ∀ i (hi: i < w.length),w[i] = u i) :
    w = pd u w.length:=by
  apply List.ext_getElem
  · exact (pH u w.length).symm
  · intro i hi hj
    exact (h i hi).trans (pO u w.length i hj).symm
lemma p3h {α: Type*} (u: ℕ → α) (w: List α)
    (n: ℕ) (h: pI w (pd u n)) :
    w = pd u w.length:=by
  apply p2f
  intro i hi
  have hj: i < (pd u n).length :=
    lt_of_lt_of_le hi (wordPrefix_length h)
  exact (p7I h i hi hj).trans (pO u n i hj)
def p06 (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool): Prop :=
  ∀ k n (h: n < (iter σ c k).length),u n = (iter σ c k)[n]
lemma iter_eq_rayPrefix (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hu: p06 σ c u) (k: ℕ) :
    iter σ c k = pd u (iter σ c k).length:=by
  apply p2f
  intro i hi
  exact (hu k i hi).symm
lemma p90 (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hu: p06 σ c u) (k n: ℕ) (hn: n ≤ (iter σ c k).length) :
    pI (pd u n) (iter σ c k):=by
  have hp:=p8u u hn
  rw [iter_eq_rayPrefix σ c u hu k]
  exact hp
def p6 {α: Type*} (σ: α → List α) (u: ℕ → α): Prop :=
  ∀ n,pg σ (pd u n) = pd u (pg σ (pd u n)).length
lemma p3z (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u) :
    p6 σ u:=by
  intro n
  have hn: n ≤ (iter σ c n).length:=by
    have h:=p6C σ c hσ hh hl n
    omega
  have hp:=wordSubst_prefix σ (p90 σ c u hu n n hn)
  change pI (pg σ (pd u n)) (iter σ c (n + 1)) at hp
  have he:=iter_eq_rayPrefix σ c u hu (n + 1)
  rw [he] at hp
  exact p3h u _ _ hp
lemma p6V {α: Type*} (σ: α → List α) (u: ℕ → α)
    (hu: p6 σ u) (k n: ℕ) :
    pq σ k (pd u n) =
      pd u (pq σ k (pd u n)).length:=by
  induction k with
  | zero=>simp [pq,pH]
  | succ k ih =>
    rw [p1r,ih]
    exact hu _
lemma pz {α: Type*} (σ: α → List α) (u: ℕ → α)
    (hu: p6 σ u) (k: ℕ) :
    p6 (fun a=>pq σ k [a]) u:=by
  intro n
  simpa only [← p27] using p6V σ u hu k n
/-! ## Packet 17: letter counts and image boundaries -/
lemma pM (w: List Bool) :
    w.count false + w.count true = w.length:=by
  induction w with
  | nil=>simp
  | cons a w ih =>
    cases a <;> simp [List.count_cons] <;> omega
lemma p2N {β: Type*} [BEq β]
    (σ: Bool → List β) (w: List Bool) (b: β) :
    (pg σ w).count b =
      w.count false * (σ false).count b + w.count true * (σ true).count b:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    cases a <;> simp [pJ,List.count_cons,ih,Nat.add_mul,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
lemma p0m {β: Type*} (σ: Bool → List β) (w: List Bool) :
    (pg σ w).length =
      w.count false * (σ false).length + w.count true * (σ true).length:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    cases a <;> simp [pJ,List.count_cons,ih,Nat.add_mul,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
def p4 {α β: Type*} (σ: α → List β) (u: ℕ → α) (n: ℕ): ℕ :=
  (pg σ (pd u n)).length
lemma p0B {α β: Type*} (σ: α → List β) (u: ℕ → α) :
    p4 σ u 0 = 0:=by
  simp [p4,pd,pg]
lemma px {α β: Type*} (σ: α → List β) (u: ℕ → α) (n: ℕ) :
    p4 σ u (n + 1) = p4 σ u n + (σ (u n)).length:=by
  simp [p4,p1I,p1L,pJ,p0w]
lemma p6r {α β: Type*} (σ: α → List β) (u: ℕ → α)
    (hσ: ∀ a,σ a ≠ []) (n: ℕ): n ≤ p4 σ u n:=by
  simpa only [pH,p4] using
    p4k σ hσ (pd u n)
lemma p6B (σ: Bool → List Bool) (u: ℕ → Bool) (n: ℕ) :
    p4 σ u n =
      (pd u n).count false * (σ false).length +
      (pd u n).count true * (σ true).length :=
  p0m σ (pd u n)
lemma p1q {α: Type*} (σ: α → List α) (u: ℕ → α)
    (hu: p6 σ u) (n: ℕ) :
    σ (u n) = pd (fun j=>u (p4 σ u n + j)) (σ (u n)).length:=by
  have he: pg σ (pd u (n + 1)) =
      pg σ (pd u n) ++ σ (u n):=by
    simp [p1I,p1L,pJ,p0w]
  have hf: pg σ (pd u (n + 1)) =
      pd u (p4 σ u (n + 1)):=hu (n + 1)
  rw [he,px,p1K] at hf
  have hn: pg σ (pd u n) = pd u (p4 σ u n):=hu n
  rw [hn] at hf
  exact List.append_cancel_left hf
lemma p29 {α: Type*} (σ: α → List α) (u: ℕ → α)
    (hu: p6 σ u) (n j: ℕ) (hj: j < (σ (u n)).length) :
    u (p4 σ u n + j) = (σ (u n))[j]:=by
  have he:=p1q σ u hu n
  have hget:=List.getElem_of_eq he hj
  rw [pO] at hget
  exact hget.symm
lemma pP (u: ℕ → Bool) (hu: ¬ p0 u)
    (a: Bool) (N: ℕ): ∃ k: ℕ,N ≤ k ∧ u k = a:=by
  by_contra h
  push_neg at h
  apply hu
  refine ⟨N,1,by omega,?_⟩
  intro k hk
  have h1:=h k hk
  have h2:=h (k + 1) (by omega)
  cases a <;> cases he: u k <;> cases hf: u (k + 1) <;> simp_all
/-! ## Packet 18: binary nonprimitive classification -/
def pr (σ: Bool → List Bool): Prop :=
  ∃ k: ℕ,∀ a b: Bool,b ∈ iter σ a k
lemma p1h (a b: Bool) (h: b ≠ !a): b = a:=by
  cases a <;> cases b <;> simp_all
lemma p7V (a: Bool) (w: List Bool)
    (h: (!a) ∉ w): w = List.replicate w.length a:=by
  induction w with
  | nil=>rfl
  | cons b w ih =>
    have hb: b ≠ !a:=by
      intro he
      subst b
      exact h (by simp)
    have hw: (!a) ∉ w:=by
      intro hm
      exact h (by simp [hm])
    have he:=p1h a b hb
    subst b
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons a) (ih hw)
lemma binaryPrimitive_of_cross (σ: Bool → List Bool) (c: Bool)
    (hself: c ∈ σ c) (hcross: ∀ a: Bool,(!a) ∈ σ a): pr σ:=by
  have hc (a: Bool): c ∈ σ a:=by
    cases c <;> cases a <;> first | exact hself | exact hcross _
  have hb (b: Bool): b ∈ σ c:=by
    cases c <;> cases b <;> first | exact hself | exact hcross _
  refine ⟨2,?_⟩
  intro a b
  change b ∈ (iter σ a 1).flatMap σ
  rw [iter_one]
  exact List.mem_flatMap.mpr ⟨c,hc a,hb b⟩
lemma p8a (σ: Bool → List Bool) (c: Bool)
    (h: (!c) ∉ σ c) (k: ℕ): (!c) ∉ iter σ c k:=by
  induction k with
  | zero =>
    cases c <;> simp [iter]
  | succ k ih =>
    intro hm
    change (!c) ∈ (iter σ c k).flatMap σ at hm
    obtain ⟨a,ha,hma⟩:=List.mem_flatMap.mp hm
    have hne: a ≠ !c:=by
      intro he
      exact ih (he ▸ ha)
    have he:=p1h c a hne
    subst a
    exact h hma
lemma p7u (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (ha: ¬ p0 u): (!c) ∈ σ c:=by
  by_contra h
  obtain ⟨k,_,hk⟩:=pP u ha (!c) 0
  have hi:=p8p σ c hσ hh hl k k le_rfl
  have hm: u k ∈ iter σ c k:=by
    rw [hu k k hi]
    exact List.getElem_mem hi
  rw [hk] at hm
  exact p8a σ c h k hm
lemma p5j (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hu: p06 σ c u): u 0 = c:=by
  have h:=hu 0 0 (by simp [iter])
  simpa [iter] using h
theorem nonprimitive_triangular (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (ha: ¬ p0 u) (hn: ¬ pr σ) :
    ∃ a: ℕ,0 < a ∧ σ (!c) = List.replicate a (!c) ∧ c ∈ σ c ∧ (!c) ∈ σ c:=by
  obtain ⟨v,hv,_⟩:=p3k σ c hh hl
  have hself: c ∈ σ c:=by rw [hv]; simp
  have hother:=p7u σ c u hσ hh hl hu ha
  have habs: c ∉ σ (!c):=by
    intro hc
    apply hn
    apply binaryPrimitive_of_cross σ c hself
    intro a
    cases c <;> cases a <;> first | exact hother | exact hc
  have havoids: (!(!c)) ∉ σ (!c):=by simpa using habs
  exact ⟨(σ (!c)).length,List.length_pos_iff.mpr (hσ (!c)),
    p7V (!c) (σ (!c)) havoids,hself,hother⟩
lemma apwenian01_initial_true (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hu: p06 σ c u)
    (h: Apwenian01 (fun n=>if u n then 1 else 0)): c = true :=
  (p5j σ c u hu).symm.trans (apwenian01_zero u h)
/-! ## Packet 19: the starting letter must reproduce -/
lemma p6H {α: Type*} [BEq α] {w v: List α}
    (h: pI w v) (a: α): w.count a ≤ v.count a:=by
  rcases h with ⟨t,rfl⟩
  rw [List.count_append]
  omega
lemma wordSubst_count_conserved (σ: Bool → List Bool) (c: Bool)
    (hself: (σ c).count c = 1) (hother: (σ (!c)).count c = 0)
    (w: List Bool): (pg σ w).count c = w.count c:=by
  have h:=p2N σ w c
  cases c <;> simp_all
lemma iter_count_initial_of_single (σ: Bool → List Bool) (c: Bool)
    (hself: (σ c).count c = 1) (hother: (σ (!c)).count c = 0)
    (k: ℕ): (iter σ c k).count c = 1:=by
  induction k with
  | zero=>cases c <;> simp [iter]
  | succ k ih =>
    change (pg σ (iter σ c k)).count c = 1
    rw [wordSubst_count_conserved σ c hself hother,ih]
lemma initial_image_count_ge_two (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (ha: ¬ p0 u) (hother: (σ (!c)).count c = 0) :
    2 ≤ (σ c).count c:=by
  obtain ⟨v,hv,_⟩:=p3k σ c hh hl
  have hpos: 1 ≤ (σ c).count c:=by
    rw [hv]
    cases c <;> simp <;> omega
  by_contra hnot
  have hsingle: (σ c).count c = 1:=by omega
  obtain ⟨j,hj,hjc⟩:=pP u ha c 1
  have hone: ([c]: List Bool).count c = 1:=by cases c <;> simp
  have hprefix: pd u 1 = [c]:=by
    calc
      pd u 1 = pd u 0 ++ [u 0]:=p1I u 0
      _ = [c]:=by simp [pd,p5j σ c u hu]
  have hle:=p6H (p8u u hj) c
  rw [hprefix,hone] at hle
  have htwo: 2 ≤ (pd u (j + 1)).count c:=by
    rw [p1I,hjc,List.count_append,hone]
    omega
  have hcover:=p6C σ c hσ hh hl j
  have hle':=p6H
    (p90 σ c u hu j (j + 1) hcover) c
  rw [iter_count_initial_of_single σ c hsingle hother j] at hle'
  omega
theorem p7v (σ: Bool → List Bool) (c: Bool)
    (u: ℕ → Bool) (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (ha: ¬ p0 u) (hn: ¬ pr σ) :
    ∃ a: ℕ,0 < a ∧ σ (!c) = List.replicate a (!c) ∧
      2 ≤ (σ c).count c ∧ (!c) ∈ σ c:=by
  obtain ⟨a,ha',he,_,hm⟩:=nonprimitive_triangular σ c u hσ hh hl hu ha hn
  have hrep (k: ℕ) (d: Bool): (List.replicate k (!d)).count d = 0:=by
    induction k with
    | zero=>simp
    | succ k ih =>
      rw [List.replicate_succ]
      cases d <;> simpa using ih
  have hz: (σ (!c)).count c = 0:=by
    rw [he]
    exact hrep a c
  exact ⟨a,ha',he,initial_image_count_ge_two σ c u hσ hh hl hu ha hz,hm⟩
/-! ## Packet 20: finite gap decomposition -/
def p0R (c: Bool) (ds: List ℕ): List Bool :=
  pg (fun d=>c :: List.replicate d (!c)) ds
lemma gapWord_nil (c: Bool): p0R c [] = []:=rfl
lemma p6S (c: Bool) (d: ℕ) (ds: List ℕ) :
    p0R c (d :: ds) = c :: (List.replicate d (!c) ++ p0R c ds):=rfl
lemma gapWord_append (c: Bool) (ds es: List ℕ) :
    p0R c (ds ++ es) = p0R c ds ++ p0R c es :=
  p1L _ ds es
def gapScan (c: Bool) (k: ℕ): List Bool → List ℕ
  | []=> [k]
  | d :: w=>if d = c then k :: gapScan c 0 w else gapScan c (k + 1) w
lemma p8U {α: Type*} (d: α) (k: ℕ) :
    List.replicate k d ++ [d] = List.replicate (k + 1) d:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,ih]
lemma gapScan_reconstruct (c: Bool) (k: ℕ) (w: List Bool) :
    p0R c (gapScan c k w) = c :: (List.replicate k (!c) ++ w):=by
  induction w generalizing k with
  | nil=>simp [gapScan,p6S,gapWord_nil]
  | cons d w ih =>
    by_cases h: d = c
    · subst d
      rw [gapScan,if_pos rfl,p6S,ih 0] <;> simp
    · have hd: d = !c:=by cases c <;> cases d <;> simp_all
      subst d
      rw [gapScan,if_neg h,ih (k + 1),← p8U] <;>
        simp [List.append_assoc]
lemma pX (c: Bool) (k: ℕ) :
    (List.replicate k (!c)).count c = 0:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [List.replicate_succ]
    cases c <;> simpa using ih
lemma p3v (c: Bool) (ds: List ℕ) :
    (p0R c ds).count c = ds.length:=by
  induction ds with
  | nil=>simp [gapWord_nil]
  | cons d ds ih =>
    rw [p6S]
    have hz:=pX c d
    cases c <;> simp_all [List.count_append,Nat.add_comm]
lemma gapWord_length (c: Bool) (ds: List ℕ) :
    (p0R c ds).length = ds.length + ds.sum:=by
  induction ds with
  | nil=>simp [gapWord_nil]
  | cons d ds ih =>
    rw [p6S]
    simp only [List.length_cons,List.length_append,List.length_replicate,
      List.sum_cons,ih] <;> omega
lemma gapWord_count_other (c: Bool) (ds: List ℕ) :
    (p0R c ds).count (!c) = ds.sum:=by
  have h: (p0R c ds).count c + (p0R c ds).count (!c) =
      (p0R c ds).length:=by
    cases c with
    | false=>exact pM _
    | true=>exact (Nat.add_comm _ _).trans (pM _)
  rw [p3v,gapWord_length] at h
  exact Nat.add_left_cancel h
lemma gapWord_of_head (c: Bool) (w: List Bool) (hw: w.head? = some c) :
    ∃ ds: List ℕ,w = p0R c ds:=by
  cases w with
  | nil=>simp at hw
  | cons d w =>
    have hd: d = c:=by simpa using hw
    subst d
    exact ⟨gapScan c 0 w,by simpa using (gapScan_reconstruct c 0 w).symm⟩
theorem p8X (σ: Bool → List Bool) (c: Bool)
    (u: ℕ → Bool) (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (ha: ¬ p0 u) (hn: ¬ pr σ) :
    ∃ a: ℕ,∃ ds: List ℕ,0 < a ∧ σ (!c) = List.replicate a (!c) ∧
      σ c = p0R c ds ∧ 2 ≤ ds.length ∧ 0 < ds.sum:=by
  obtain ⟨a,ha',he,hb,hm⟩:=p7v σ c u hσ hh hl hu ha hn
  obtain ⟨ds,hds⟩:=gapWord_of_head c (σ c) hh
  have hp: 0 < (σ c).count (!c):=List.count_pos_iff.mpr hm
  rw [hds,p3v] at hb
  rw [hds,gapWord_count_other] at hp
  exact ⟨a,ds,ha',he,hds,hb,hp⟩
/-! ## Packet 21: ranks and successive occurrences in an infinite ray -/
def p9 (u: ℕ → Bool) (c: Bool) (n: ℕ): ℕ :=
  (pd u n).count c
lemma p7y (u: ℕ → Bool) (c: Bool) :
    p9 u c 0 = 0:=by
  simp [p9,pd]
lemma pY (u: ℕ → Bool) (c: Bool) (n: ℕ) :
    p9 u c (n + 1) = p9 u c n + (if u n = c then 1 else 0):=by
  unfold p9
  rw [p1I,List.count_append]
  cases c <;> cases h: u n <;> simp [h]
lemma p25 (u: ℕ → Bool) (c: Bool) {m n: ℕ} (h: m ≤ n) :
    p9 u c m ≤ p9 u c n :=
  p6H (p8u u h) c
lemma p04 (u: ℕ → Bool) (c: Bool) {m n: ℕ}
    (hm: u m = c) (hmn: m < n): p9 u c m < p9 u c n:=by
  have h:=p25 u c (show m + 1 ≤ n by omega)
  rw [pY,if_pos hm] at h
  omega
lemma rayLetterRank_const_interval (u: ℕ → Bool) (c: Bool) (m d: ℕ)
    (h: ∀ k,m ≤ k → k < m + d → u k ≠ c) :
    p9 u c (m + d) = p9 u c m:=by
  induction d with
  | zero=>simp
  | succ d ih =>
    have hh: u (m + d) ≠ c:=h (m + d) (by omega) (by omega)
    have hp:=ih (fun k hk hk'=>h k hk (by omega))
    rw [show m + (d + 1) = (m + d) + 1 by omega,pY,
      if_neg hh,Nat.add_zero,hp]
def nextLetter (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (N: ℕ): ℕ :=
  Nat.find (h N)
lemma nextLetter_spec (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (N: ℕ) :
    N ≤ nextLetter u c h N ∧ u (nextLetter u c h N) = c :=
  Nat.find_spec (h N)
lemma nextLetter_le (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) {N k: ℕ}
    (hk: N ≤ k) (hc: u k = c): nextLetter u c h N ≤ k :=
  Nat.find_min' (h N) ⟨hk,hc⟩
def p7 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c): ℕ → ℕ
  | 0=>0
  | j + 1=>nextLetter u c h (p7 u c h j + 1)
lemma p4S (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) :
    p7 u c h 0 = 0:=rfl
lemma p1p (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (j: ℕ) :
    p7 u c h j < p7 u c h (j + 1):=by
  have hh:=(nextLetter_spec u c h (p7 u c h j + 1)).1
  change p7 u c h j + 1 ≤ p7 u c h (j + 1) at hh
  omega
lemma pG (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c) (j: ℕ) :
    u (p7 u c h j) = c:=by
  cases j with
  | zero=>exact h0
  | succ j=>exact (nextLetter_spec u c h (p7 u c h j + 1)).2
lemma p5n (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (j k: ℕ)
    (hleft: p7 u c h j < k) (hright: k < p7 u c h (j + 1)) :
    u k ≠ c:=by
  intro hc
  have hh:=nextLetter_le u c h (show p7 u c h j + 1 ≤ k by omega) hc
  change p7 u c h (j + 1) ≤ k at hh
  omega
lemma p0e (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c) (j: ℕ) :
    p9 u c (p7 u c h j) = j:=by
  induction j with
  | zero=>exact p7y u c
  | succ j ih =>
    let p:=p7 u c h j
    let q:=p7 u c h (j + 1)
    have hpq: p < q:=p1p u c h j
    have hpc: u p = c:=pG u c h h0 j
    have he: p + 1 + (q - (p + 1)) = q:=by omega
    have hconst:=rayLetterRank_const_interval u c (p + 1) (q - (p + 1))
      (fun k hk hk'=>p5n u c h j k (by omega) (by omega))
    rw [he,pY,if_pos hpc] at hconst
    change p9 u c q = j + 1
    exact hconst.trans (congrArg (fun x: ℕ=>x + 1) ih)
lemma p2B (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (j k: ℕ) (hc: u k = c) (hr: p9 u c k = j) :
    p7 u c h j = k:=by
  have hq:=pG u c h h0 j
  have hqr:=p0e u c h h0 j
  rcases lt_trichotomy (p7 u c h j) k with hlt | he | hgt
  · have hh:=p04 u c hq hlt
    omega
  · exact he
  · have hh:=p04 u c hc hgt
    omega
def pC (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (j: ℕ): ℕ :=
  p7 u c h (j + 1) - (p7 u c h j + 1)
lemma py (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (j: ℕ) :
    p7 u c h (j + 1) = p7 u c h j + 1 + pC u c h j:=by
  have hp:=p1p u c h j
  unfold pC
  omega
lemma p23 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (j i: ℕ) (hi: i < pC u c h j) :
    u (p7 u c h j + 1 + i) = !c:=by
  have he:=py u c h j
  have hn:=p5n u c h j (p7 u c h j + 1 + i)
    (by omega) (by omega)
  apply p1h (!c)
  simpa using hn
/-! ## Packet 22a: occurrence ranks under substitution -/
lemma p8c (σ: Bool → List Bool) (c: Bool)
    (hother: (σ (!c)).count c = 0) (w: List Bool) :
    (pg σ w).count c = (σ c).count c * w.count c:=by
  have h:=p2N σ w c
  cases c <;> simp_all [Nat.mul_comm]
lemma p6k (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (hu: p6 σ u) (hother: (σ (!c)).count c = 0)
    (n: ℕ) :
    p9 u c (p4 σ u n) = (σ c).count c * p9 u c n:=by
  have he: pg σ (pd u n) = pd u (p4 σ u n):=hu n
  unfold p9
  rw [← he]
  exact p8c σ c hother _
lemma p8o (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (hu: p6 σ u) (hh: (σ c).head? = some c)
    (n: ℕ) (hc: u n = c): u (p4 σ u n) = c:=by
  have hpos: 0 < (σ (u n)).length:=by
    rw [hc]
    cases he: σ c with
    | nil=>simp [he] at hh
    | cons x xs=>simp
  have h:=p29 σ u hu n 0 hpos
  rw [Nat.add_zero] at h
  have hhead: ∀ (w: List Bool) (hp: 0 < w.length),
      w.head? = some c → w[0] = c:=by
    intro w hp hw
    cases w with
    | nil=>simp at hp
    | cons x xs=>simpa using hw
  have hh': (σ (u n)).head? = some c:=by simpa only [hc] using hh
  exact h.trans (hhead _ hpos hh')
lemma p6T (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (hu: p6 σ u) (hh: (σ c).head? = some c)
    (hother: (σ (!c)).count c = 0)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c) (j: ℕ) :
    p4 σ u (p7 u c h j) =
      p7 u c h ((σ c).count c * j):=by
  have hc:=pG u c h h0 j
  have hr:=p6k σ u c hu hother (p7 u c h j)
  rw [p0e u c h h0 j] at hr
  exact (p2B u c h h0 _ _
    (p8o σ u c hu hh _ hc) hr).symm
lemma p7t (σ: Bool → List Bool) (u: ℕ → Bool)
    (d: Bool) (p k: ℕ) (hr: ∀ i,i < k → u (p + i) = d) :
    p4 σ u (p + k) = p4 σ u p + k * (σ d).length:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    have hprev:=ih (fun i hi=>hr i (by omega))
    have hk:=hr k (by omega)
    rw [show p + (k + 1) = (p + k) + 1 by omega,px,
      hk,hprev,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
lemma imageBoundary_gap_distance (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (a: ℕ) (he: σ (!c) = List.replicate a (!c))
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c) (j: ℕ) :
    p4 σ u (p7 u c h (j + 1)) =
      p4 σ u (p7 u c h j) + (σ c).length + pC u c h j * a:=by
  have hr:=p7t σ u (!c) (p7 u c h j + 1)
    (pC u c h j) (fun i hi=>p23 u c h j i hi)
  rw [← py u c h j,px,
    pG u c h h0 j,he,List.length_replicate] at hr
  exact hr
/-! ## Packet 22b: the exact gap recurrence -/
def p6j (c: Bool) (ds: List ℕ) (r: ℕ): ℕ :=
  (p0R c (ds.take r)).length
lemma gapOffset_zero (c: Bool) (ds: List ℕ): p6j c ds 0 = 0:=by
  simp [p6j,gapWord_nil]
lemma gapOffset_end (c: Bool) (ds: List ℕ) :
    p6j c ds ds.length = (p0R c ds).length:=by
  simp [p6j]
lemma gapOffset_succ (c: Bool) (ds: List ℕ) (r: ℕ) (hr: r < ds.length) :
    p6j c ds (r + 1) = p6j c ds r + 1 + ds[r]:=by
  unfold p6j
  rw [List.take_succ_eq_append_getElem hr,gapWord_append,List.length_append]
  simp [p6S,gapWord_nil,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
lemma gapWord_prefix_next (c: Bool) (ds: List ℕ) (r: ℕ) (hr: r < ds.length) :
    pI (p0R c (ds.take r) ++ [c]) (p0R c ds):=by
  have he: p0R c (ds.take r) ++ p0R c (ds.drop r) = p0R c ds:=by
    rw [← gapWord_append,List.take_append_drop]
  rw [List.drop_eq_getElem_cons hr,p6S] at he
  refine ⟨List.replicate ds[r] (!c) ++ p0R c (ds.drop (r + 1)),?_⟩
  rw [← he]
  simp [List.append_assoc]
lemma gapWord_ray_offset (u: ℕ → Bool) (c: Bool) (ds: List ℕ) (p r: ℕ)
    (hblock: p0R c ds = pd (fun i=>u (p + i)) (p0R c ds).length)
    (hr: r < ds.length) :
    u (p + p6j c ds r) = c ∧
      p9 u c (p + p6j c ds r) = p9 u c p + r:=by
  let w:=p0R c (ds.take r)
  let z:=fun i: ℕ=>u (p + i)
  have hp: pI w (p0R c ds):=by
    refine ⟨p0R c (ds.drop r),?_⟩
    change p0R c ds = p0R c (ds.take r) ++ p0R c (ds.drop r)
    rw [← gapWord_append,List.take_append_drop]
  have hp': pI (w ++ [c]) (p0R c ds):=gapWord_prefix_next c ds r hr
  have hblock': p0R c ds = pd z (p0R c ds).length:=hblock
  rw [hblock'] at hp hp'
  have hw: w = pd z w.length:=p3h z w _ hp
  have hw': w ++ [c] = pd z (w ++ [c]).length :=
    p3h z (w ++ [c]) _ hp'
  have hlen: (w ++ [c]).length = w.length + 1:=by simp
  rw [hlen,p1I,← hw] at hw'
  have hletter: [c] = [z w.length]:=List.append_cancel_left hw'
  have hletter': c = z w.length:=by simpa using hletter
  constructor
  · exact hletter'.symm
  · change p9 u c (p + w.length) = p9 u c p + r
    unfold p9
    rw [p1K]
    change (pd u p ++ pd z w.length).count c = (pd u p).count c + r
    rw [← hw,List.count_append]
    have hc: w.count c = r:=by
      change (p0R c (ds.take r)).count c = r
      rw [p3v,List.length_take,min_eq_left (Nat.le_of_lt hr)]
    rw [hc]
lemma p2m (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (ds: List ℕ) (hu: p6 σ u)
    (hword: σ c = p0R c ds) (hother: (σ (!c)).count c = 0)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (j r: ℕ) (hr: r < ds.length) :
    p7 u c h (ds.length * j + r) =
      p4 σ u (p7 u c h j) + p6j c ds r:=by
  let q:=p7 u c h j
  let p:=p4 σ u q
  have hq: u q = c:=pG u c h h0 j
  have hblock:=p1q σ u hu q
  rw [hq,hword] at hblock
  have hblock': p0R c ds = pd (fun i=>u (p + i)) (p0R c ds).length:=hblock
  obtain ⟨hc,hrank⟩:=gapWord_ray_offset u c ds p r hblock' hr
  have hp: p9 u c p = ds.length * j:=by
    change p9 u c (p4 σ u q) = ds.length * j
    rw [p6k σ u c hu hother,hword,p3v]
    change ds.length * p9 u c (p7 u c h j) = ds.length * j
    rw [p0e u c h h0 j]
  rw [hp] at hrank
  exact p2B u c h h0 _ _ hc hrank
lemma p89 (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (ds: List ℕ) (hu: p6 σ u)
    (hword: σ c = p0R c ds) (hother: (σ (!c)).count c = 0)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (j r: ℕ) (hr: r + 1 < ds.length) :
    pC u c h (ds.length * j + r) = ds[r]'(by omega):=by
  have hr': r < ds.length:=by omega
  have hq:=p2m σ u c ds hu hword hother h h0 j r hr'
  have hq':=p2m σ u c ds hu hword hother h h0 j (r + 1) hr
  have hg:=py u c h (ds.length * j + r)
  rw [show ds.length * j + r + 1 = ds.length * j + (r + 1) by omega,hq',hq] at hg
  have ho:=gapOffset_succ c ds r hr'
  omega
lemma gapRecurrence_terminal (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (ds: List ℕ) (a: ℕ) (hu: p6 σ u)
    (hword: σ c = p0R c ds) (he: σ (!c) = List.replicate a (!c))
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (hb: 0 < ds.length) (j: ℕ) :
    pC u c h (ds.length * j + (ds.length - 1)) =
      ds[ds.length - 1]'(by omega) + pC u c h j * a:=by
  have hother: (σ (!c)).count c = 0:=by
    rw [he,pX]
  let r:=ds.length - 1
  have hr: r < ds.length:=by dsimp [r]; omega
  have hr1: r + 1 = ds.length:=by dsimp [r]; omega
  have hq:=p2m σ u c ds hu hword hother h h0 j r hr
  have hnext:=p2m σ u c ds hu hword hother h h0 (j + 1) 0 hb
  rw [Nat.add_zero,gapOffset_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one] at hnext
  have hdist:=imageBoundary_gap_distance σ u c a he h h0 j
  rw [hword] at hdist
  have hoff:=gapOffset_succ c ds r hr
  rw [hr1,gapOffset_end] at hoff
  have hg:=py u c h (ds.length * j + r)
  have hi: ds.length * j + r + 1 = ds.length * j + ds.length:=by omega
  have hleft: p7 u c h (ds.length * j + r + 1) =
      p4 σ u (p7 u c h (j + 1)):=by
    rw [hi,hnext,Nat.add_zero]
  rw [hleft,hq] at hg
  change pC u c h (ds.length * j + r) = ds[r] + pC u c h j * a
  omega
/-! ## Packet 23: arithmetic gap dichotomy -/
structure GapArithmetic (a b t: ℕ) (g: ℕ → ℕ): Prop where
  a_pos: 0 < a
  b_ge: 2 ≤ b
  internal: ∀ j r: ℕ,r + 1 < b → g (b * j + r) = g r
  terminal: ∀ j: ℕ,g (b * j + (b - 1)) = t + g j * a
lemma p9w (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (ds: List ℕ) (a: ℕ) (hu: p6 σ u)
    (hword: σ c = p0R c ds) (he: σ (!c) = List.replicate a (!c))
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (ha: 0 < a) (hb: 2 ≤ ds.length) :
    GapArithmetic a ds.length (ds[ds.length - 1]'(by omega)) (pC u c h):=by
  refine ⟨ha,hb,?_,?_⟩
  · intro j r hr
    have hother: (σ (!c)).count c = 0:=by
      rw [he,pX]
    have hj:=p89 σ u c ds hu hword hother h h0 j r hr
    have hz:=p89 σ u c ds hu hword hother h h0 0 r hr
    simp only [Nat.mul_zero,Nat.zero_add] at hz
    exact hj.trans hz.symm
  · intro j
    exact gapRecurrence_terminal σ u c ds a hu hword he h h0 (by omega) j
lemma p3b (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (ha: ¬ p0 u): ∃ j,0 < pC u c h j:=by
  by_contra hn
  have hz (j: ℕ): pC u c h j = 0:=by
    by_contra hne
    exact hn ⟨j,Nat.pos_of_ne_zero hne⟩
  have hq (j: ℕ): p7 u c h j = j:=by
    induction j with
    | zero=>exact p4S u c h
    | succ j ih =>
      rw [py,ih,hz,Nat.add_zero]
  have hall (j: ℕ): u j = c:=by
    have hj:=pG u c h h0 j
    rwa [hq] at hj
  apply ha
  exact ⟨0,1,by omega,fun k _=>(hall (k + 1)).trans (hall k).symm⟩
lemma p4u {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (hex: 1 < a ∨ 0 < t)
    (j: ℕ) (hj: 0 < g j): g j < g (b * j + (b - 1)):=by
  rw [h.terminal j]
  have ha: 1 ≤ a:=h.a_pos
  rcases hex with ha' | ht
  · have hm: g j * 2 ≤ g j * a :=
      Nat.mul_le_mul_left (g j) (show 2 ≤ a by omega)
    omega
  · have hm: g j * 1 ≤ g j * a:=Nat.mul_le_mul_left (g j) ha
    omega
lemma p7r {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (hex: 1 < a ∨ 0 < t)
    (hpos: ∃ j,0 < g j): ∀ M: ℕ,∃ j,M < g j:=by
  intro M
  induction M with
  | zero=>exact hpos
  | succ M ih =>
    obtain ⟨j,hj⟩:=ih
    refine ⟨b * j + (b - 1),?_⟩
    have hg:=p4u h hex j (by omega)
    omega
lemma p5K (g: ℕ → ℕ) (b: ℕ) :
    ∃ M: ℕ,∀ r: ℕ,r < b → g r ≤ M:=by
  induction b with
  | zero=>exact ⟨0,fun r hr=>False.elim (Nat.not_lt_zero r hr)⟩
  | succ b ih =>
    obtain ⟨M,hM⟩:=ih
    refine ⟨max M (g b),?_⟩
    intro r hr
    by_cases he: r = b
    · subst r
      exact le_max_right _ _
    · exact (hM r (by omega)).trans (le_max_left _ _)
lemma p8W {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (ha: a = 1) (ht: t = 0) :
    ∃ M: ℕ,∀ j: ℕ,g j ≤ M:=by
  obtain ⟨M,hM⟩:=p5K g b
  refine ⟨M,?_⟩
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn: n < b
  · exact hM n hn
  · have hb:=h.b_ge
    let q:=n / b
    let r:=n % b
    have hr: r < b:=Nat.mod_lt n (by omega)
    have hq: q < n:=Nat.div_lt_self (by omega) (by omega)
    have hd: n = b * q + r:=by
      dsimp [q,r]
      have he:=Nat.mod_add_div n b
      omega
    have he: g n = g (b * q + r):=congrArg g hd
    by_cases hri: r + 1 < b
    · rw [h.internal q r hri] at he
      rw [he]
      exact hM r hr
    · have hrt: r = b - 1:=by omega
      rw [hrt,h.terminal q] at he
      simp only [ha,ht,zero_add,Nat.mul_one] at he
      rw [he]
      exact ih q hq
/-! ## Packet 24a: signed recurrence and recurrent long gaps -/
lemma p82 (u: ℕ → Bool) (n: ℕ)
    (he: u n = u (n + 1)): pu (bit u) n = 0:=by
  unfold pu
  have hb: bit u n = bit u (n + 1):=by
    unfold bit
    rw [he]
  rw [hb,p1s]
def p3O (u: ℕ → Bool) (s L: ℕ): Prop :=
  ∀ i: ℕ,i < L → u (2 * (s + i) + 1) ≠ u (2 * (s + i) + 2)
lemma p8r (u: ℕ → Bool)
    (hr: ∀ n,pu (bit u) (2 * n + 1) = 1 + pu (bit u) n)
    (c: Bool) (s L: ℕ) (hc: ∀ i: ℕ,i ≤ L → u (s + i) = c) :
    p3O u s L:=by
  intro i hi
  have h0: pu (bit u) (s + i) = 0:=by
    apply p82
    rw [hc i (by omega),show s + i + 1 = s + (i + 1) by omega,
      hc (i + 1) (by omega)]
  intro he
  have h1:=p82 u (2 * (s + i) + 1)
    (show u (2 * (s + i) + 1) = u (2 * (s + i) + 1 + 1) from he)
  have h2:=hr (s + i)
  rw [h0,add_zero,h1] at h2
  exact (zero_ne_one: (0: F2) ≠ 1) h2
lemma p6F (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c)
    (hr: ∀ n,pu (bit u) (2 * n + 1) = 1 + pu (bit u) n)
    (hg: ∀ M: ℕ,∃ j,M < pC u c h j) :
    ∀ L: ℕ,∃ s,p3O u s L:=by
  intro L
  obtain ⟨j,hj⟩:=hg L
  refine ⟨p7 u c h j + 1,?_⟩
  exact p8r u hr (!c) _ L
    (fun i hi=>p23 u c h j i (by omega))
lemma rayUnequalPairs_no_triple (u: ℕ → Bool) (s L: ℕ)
    (h: p3O u s L) (k: ℕ)
    (hl: 2 * s + 1 ≤ k) (hh: k + 2 ≤ 2 * (s + L))
    (he₁: u k = u (k + 1)) (he₂: u (k + 1) = u (k + 2)): False:=by
  let n:=k / 2
  have hn: s ≤ n ∧ n < s + L:=by dsimp [n]; omega
  have hp:=h (n - s) (by omega)
  have hs: s + (n - s) = n:=by omega
  rw [hs] at hp
  have hcases: 2 * n + 1 = k ∨ 2 * n + 1 = k + 1:=by dsimp [n]; omega
  rcases hcases with he | he
  · apply hp
    rw [he,show 2 * n + 2 = k + 1 by omega]
    exact he₁
  · apply hp
    rw [he,show 2 * n + 2 = k + 2 by omega]
    exact he₂
lemma rayUnequalPairs_excludes_gap (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c)
    (s L j: ℕ) (hp: p3O u s L)
    (hl: 2 * s + 1 ≤ p7 u c h j + 1)
    (hh: p7 u c h j + 3 ≤ 2 * (s + L)) :
    pC u c h j < 3:=by
  by_contra hn
  have h0:=p23 u c h j 0 (by omega)
  have h1:=p23 u c h j 1 (by omega)
  have h2:=p23 u c h j 2 (by omega)
  apply rayUnequalPairs_no_triple u s L hp (p7 u c h j + 1) hl (by omega)
  · simpa only [Nat.add_zero] using h0.trans h1.symm
  · exact h1.trans h2.symm
lemma p1O {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (r: ℕ) :
    ∃ P: ℕ,0 < P ∧ ∀ j: ℕ,g (P * j + r) = g r:=by
  refine Nat.strong_induction_on r ?_
  intro r ih
  have hb:=h.b_ge
  let q:=r / b
  let d:=r % b
  have hd: d < b:=Nat.mod_lt r (by omega)
  have he: r = b * q + d:=by
    dsimp [q,d]
    have hh:=Nat.mod_add_div r b
    omega
  by_cases hi: d + 1 < b
  · refine ⟨b,by omega,?_⟩
    intro j
    have hj: b * j + r = b * (j + q) + d:=by rw [he]; ring
    calc
      g (b * j + r) = g (b * (j + q) + d):=congrArg g hj
      _ = g d:=h.internal (j + q) d hi
      _ = g r:=((congrArg g he).trans (h.internal q d hi)).symm
  · have hdt: d = b - 1:=by omega
    have hr: r = b * q + (b - 1):=he.trans (by rw [hdt])
    have hq: q < r:=by
      have hrpos: 0 < r:=by
        by_contra hz
        have hz0: r = 0:=by omega
        have hd0: d = 0:=by simp [d,hz0]
        omega
      exact Nat.div_lt_self hrpos (by omega)
    obtain ⟨P,hP,hper⟩:=ih q hq
    refine ⟨b * P,Nat.mul_pos (by omega) hP,?_⟩
    intro j
    have hj: b * P * j + r = b * (P * j + q) + (b - 1):=by
      rw [hr]
      ring
    calc
      g (b * P * j + r) = g (b * (P * j + q) + (b - 1)):=congrArg g hj
      _ = t + g (P * j + q) * a:=h.terminal _
      _ = t + g q * a:=by rw [hper]
      _ = g r:=((congrArg g hr).trans (h.terminal q)).symm
/-! ## Packet 24b: exclusion of signed rays with unbounded gaps -/
lemma bool_unequal_pair_contains (x y c: Bool) (h: x ≠ y) :
    x = c ∨ y = c:=by
  cases x <;> cases y <;> cases c <;> simp_all
lemma rayUnequalPairs_rank_growth (u: ℕ → Bool) (c: Bool) (s L: ℕ)
    (hp: p3O u s L) :
    ∀ i: ℕ,i ≤ L →
      p9 u c (2 * s + 1) + i ≤
        p9 u c (2 * (s + i) + 1):=by
  intro i
  induction i with
  | zero=>simp
  | succ i ih =>
    intro hi
    have hprev:=ih (by omega)
    let n:=2 * (s + i) + 1
    have hpair: u n ≠ u (n + 1):=hp i (by omega)
    have hstep: p9 u c n < p9 u c (n + 2):=by
      rcases bool_unequal_pair_contains _ _ c hpair with hleft | hright
      · exact p04 u c hleft (by omega)
      · have hm:=p25 u c (show n ≤ n + 1 by omega)
        have ht:=p04 u c hright
          (show n + 1 < n + 2 by omega)
        omega
    change p9 u c (2 * s + 1) + i ≤ p9 u c n at hprev
    have he: 2 * (s + (i + 1)) + 1 = n + 2:=by dsimp [n]; omega
    rw [he]
    omega
lemma p62 (P r: ℕ) (hP: 0 < P) (N: ℕ) :
    ∃ k: ℕ,N ≤ P * k + r ∧ P * k + r ≤ N + P + r:=by
  induction N with
  | zero=>exact ⟨0,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨k,hlo,hhi⟩:=ih
    by_cases hk: N + 1 ≤ P * k + r
    · exact ⟨k,hk,by omega⟩
    · refine ⟨k + 1,?_,?_⟩ <;> rw [Nat.mul_succ] <;> omega
lemma p7C (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    (P r: ℕ) (hP: 0 < P)
    (hlong: ∀ k: ℕ,3 ≤ pC u c h (P * k + r)) :
    ∀ s: ℕ,¬ p3O u s (P + r + 3):=by
  intro s hp
  let L:=P + r + 3
  let A:=2 * s + 1
  let B:=2 * (s + L) + 1
  let N:=p9 u c A
  have hgrowth: N + L ≤ p9 u c B :=
    rayUnequalPairs_rank_growth u c s L hp L (le_refl L)
  obtain ⟨k,hklo,hkhi⟩:=p62 P r hP N
  let j:=P * k + r
  have hjlo: N ≤ j:=hklo
  have hjhi: j ≤ N + P + r:=hkhi
  have hlongj: 3 ≤ pC u c h j:=hlong k
  have hqa: A ≤ p7 u c h j:=by
    by_contra hn
    have ht:=p04 u c
      (pG u c h h0 j)
      (show p7 u c h j < A by omega)
    rw [p0e u c h h0 j] at ht
    change j < N at ht
    omega
  have hqb: p7 u c h (j + 1) < B:=by
    by_contra hn
    have hm:=p25 u c
      (show B ≤ p7 u c h (j + 1) by omega)
    rw [p0e u c h h0 (j + 1)] at hm
    dsimp [L] at hgrowth
    omega
  have hdist:=py u c h j
  have hleft: 2 * s + 1 ≤ p7 u c h j + 1:=by
    dsimp [A] at hqa
    omega
  have hright: p7 u c h j + 3 ≤ 2 * (s + L):=by
    dsimp [B] at hqb
    omega
  have hshort:=rayUnequalPairs_excludes_gap u c h s L j hp hleft hright
  omega
theorem p78 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    {a b t: ℕ} (ha: GapArithmetic a b t (pC u c h))
    (hr: ∀ n,pu (bit u) (2 * n + 1) = 1 + pu (bit u) n)
    (hg: ∀ M: ℕ,∃ j,M < pC u c h j): False:=by
  obtain ⟨r,hrlong⟩:=hg 2
  obtain ⟨P,hP,hper⟩:=p1O ha r
  have hlong (k: ℕ): 3 ≤ pC u c h (P * k + r):=by
    rw [hper k]
    omega
  obtain ⟨s,hs⟩:=p6F u c h hr hg (P + r + 3)
  exact p7C u c h h0 P r hP hlong s hs
theorem p9n (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ k: ℕ,N ≤ k ∧ u k = c) (h0: u 0 = c)
    {a b t: ℕ} (ha: GapArithmetic a b t (pC u c h))
    (hs: ApwenianPM (fun n=>if u n then 1 else -1)) :
    a = 1 ∧ t = 0:=by
  by_contra hn
  have hapos:=ha.a_pos
  have hex: 1 < a ∨ 0 < t:=by omega
  have hpos:=p3b u c h h0 (p21 u hs)
  exact p78 u c h h0 ha
    (p3F u hs) (p7r ha hex hpos)
/-! ## Packet 25a: long gaps and substitution-power boundaries -/
lemma p88 {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (k: ℕ) :
    ∃ M: ℕ,∀ j: ℕ,M < g j → b ^ k ∣ j + 1:=by
  induction k with
  | zero=>exact ⟨0,fun j _=>by simp⟩
  | succ k ih =>
    obtain ⟨M,hM⟩:=ih
    obtain ⟨D,hD⟩:=p5K g b
    refine ⟨max D (t + M * a),?_⟩
    intro j hj
    have hb:=h.b_ge
    let q:=j / b
    let r:=j % b
    have hr: r < b:=Nat.mod_lt j (by omega)
    have he: j = b * q + r:=by
      dsimp [q,r]
      have hh:=Nat.mod_add_div j b
      omega
    have hbigD: D < g j:=lt_of_le_of_lt (le_max_left _ _) hj
    have hbigM: t + M * a < g j:=lt_of_le_of_lt (le_max_right _ _) hj
    have hrt: r = b - 1:=by
      by_contra hn
      have hi: r + 1 < b:=by omega
      have hg: g j = g r:=(congrArg g he).trans (h.internal q r hi)
      have hd:=hD r hr
      omega
    have hjt: j = b * q + (b - 1):=he.trans (by rw [hrt])
    have hg: g j = t + g q * a:=(congrArg g hjt).trans (h.terminal q)
    have hq: M < g q:=by
      by_contra hn
      have hm: g q * a ≤ M * a:=Nat.mul_le_mul_right a (by omega)
      omega
    obtain ⟨v,hv⟩:=hM q hq
    refine ⟨v,?_⟩
    calc
      j + 1 = b * (q + 1):=by rw [Nat.mul_succ]; omega
      _ = b * (b ^ k * v):=by rw [hv]
      _ = b ^ (k + 1) * v:=by rw [pow_succ]; ring
lemma p5p (σ: Bool → List Bool) (c: Bool)
    (hother: (σ (!c)).count c = 0) (k: ℕ) (w: List Bool) :
    (pq σ k w).count c = (σ c).count c ^ k * w.count c:=by
  induction k with
  | zero=>simp [pR]
  | succ k ih =>
    rw [p1r,p8c σ c hother,ih,pow_succ]
    ring
lemma p6p (σ: Bool → List Bool) (c: Bool)
    (hother: (σ (!c)).count c = 0) (k: ℕ) :
    (pq σ k [c]).count c = (σ c).count c ^ k:=by
  rw [p5p σ c hother]
  cases c <;> simp
lemma p3i (σ: Bool → List Bool) (c: Bool)
    (hother: (σ (!c)).count c = 0) (k: ℕ) :
    (pq σ k [!c]).count c = 0:=by
  rw [p5p σ c hother]
  cases c <;> simp
lemma p6X (σ: Bool → List Bool) (c: Bool)
    (hh: (σ c).head? = some c) (hl: 2 ≤ (σ c).length) (k: ℕ) :
    (pq σ k [c]).head? = some c:=by
  obtain ⟨v,hv⟩:=iter_prefix_of_le σ c hh hl (show 0 ≤ k by omega)
  change iter σ c k = [c] ++ v at hv
  rw [← p1D,hv]
  rfl
lemma p5Q (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (hf: p6 σ u) (hu: p06 σ c u)
    (hh: (σ c).head? = some c) (hl: 2 ≤ (σ c).length)
    (hother: (σ (!c)).count c = 0)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (k j i: ℕ) (hi: i < (iter σ c k).length) :
    u (p7 u c h ((σ c).count c ^ k * j) + i) = u i:=by
  let τ: Bool → List Bool:=fun d=>pq σ k [d]
  have hτ: p6 τ u:=pz σ u hf k
  have hhead: (τ c).head? = some c:=p6X σ c hh hl k
  have hno: (τ (!c)).count c = 0:=p3i σ c hother k
  have hcount: (τ c).count c = (σ c).count c ^ k :=
    p6p σ c hother k
  have hboundary:=p6T τ u c hτ hhead hno h h0 j
  rw [hcount] at hboundary
  have hblock:=p1q τ u hτ (p7 u c h j)
  rw [pG u c h h0 j,hboundary] at hblock
  change pq σ k [c] = pd
    (fun n=>u (p7 u c h ((σ c).count c ^ k * j) + n))
    (pq σ k [c]).length at hblock
  rw [← p1D] at hblock
  have hget:=List.getElem_of_eq hblock hi
  rw [pO] at hget
  exact hget.symm.trans (hu k i hi).symm
/-! ## Packet 25b: finite proof of long-gap endpoint parity -/
lemma pZ (u: ℕ → Bool)
    (hr: ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2)) (n: ℕ) :
    u n = (u (2*n+1) != u (2*n+2)):=by
  have aux (x y z: Bool) :
      (if x then (1: F2) else 0) =
        (if y then (1: F2) else 0) + (if z then (1: F2) else 0) →
      x = (y != z):=by
    cases x <;> cases y <;> cases z <;> decide
  exact aux (u n) (u (2*n+1)) (u (2*n+2)) (hr n)
lemma ray_exists_adjacent_change (u: ℕ → Bool)
    (ha: ¬ p0 u): ∃ i,u i ≠ u (i+1):=by
  by_contra hn
  apply ha
  refine ⟨0,1,by omega,?_⟩
  intro n _
  by_contra hne
  exact hn ⟨n,fun he=>hne he.symm⟩
lemma p6m (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (N M: ℕ) (hN: M+1 ≤ N) (h1: u N = true)
    (hz: ∀ n: ℕ,N-(M+1) ≤ n → n < N → u n = false) :
    ∃ j: ℕ,p7 u true h (j+1) = N ∧ M < pC u true h j:=by
  let r:=p9 u true N
  have hpos: 0 < r:=by
    have hh:=p04 u true h0 (show 0 < N by omega)
    rw [p7y] at hh
    exact hh
  let j:=r-1
  have hj: j+1 = r:=by omega
  have he: p7 u true h (j+1) = N :=
    p2B u true h h0 (j+1) N h1 (by rw [hj])
  refine ⟨j,he,?_⟩
  by_contra hn
  have hd:=py u true h j
  rw [he] at hd
  have hzero:=hz (p7 u true h j) (by omega) (by omega)
  have hone:=pG u true h h0 j
  rw [hzero] at hone
  contradiction
lemma rayGap_long_prefix (σ: Bool → List Bool) (u: ℕ → Bool)
    (c: Bool) (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ c u) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hother: (σ (!c)).count c = 0)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (a t: ℕ) (hg: GapArithmetic a ((σ c).count c) t (pC u c h)) :
    ∀ L: ℕ,∃ M: ℕ,∀ j: ℕ,M < pC u c h j →
      ∀ i: ℕ,i < L → u (p7 u c h (j+1)+i) = u i:=by
  intro L
  obtain ⟨M,hM⟩:=p88 hg L
  refine ⟨M,?_⟩
  intro j hj i hi
  obtain ⟨v,hv⟩:=hM j hj
  rw [hv]
  exact p5Q σ u c hf hu hh hl hother h h0 L v i
    (p8p σ c hσ hh hl L i (by omega))
lemma p97 (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (hr: ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2))
    (ha: ¬ p0 u)
    (hp: ∀ L: ℕ,∃ M: ℕ,∀ j: ℕ,M < pC u true h j →
      ∀ i: ℕ,i < L → u (p7 u true h (j+1)+i) = u i) :
    ∃ B: ℕ,∀ j: ℕ,B < pC u true h j →
      p7 u true h (j+1) % 2 = 1:=by
  obtain ⟨i,hi⟩:=ray_exists_adjacent_change u ha
  obtain ⟨M,hM⟩:=hp (i+2)
  obtain ⟨D,hD⟩:=hp (2*i+3)
  refine ⟨max D (2*M+4),?_⟩
  intro j hj
  by_contra hn
  let E:=p7 u true h (j+1)
  let m:=E/2
  change E % 2 ≠ 1 at hn
  have hE: E = 2*m:=by
    change E = 2*(E/2)
    omega
  have hlarge: 2*M+4 < pC u true h j:=lt_of_le_of_lt (le_max_right _ _) hj
  have hD': D < pC u true h j:=lt_of_le_of_lt (le_max_left _ _) hj
  have hd: E = p7 u true h j + 1 + pC u true h j :=
    py u true h j
  let N:=m-1
  have hN: M+1 ≤ N:=by dsimp [N]; omega
  have hEN: E = 2*N+2:=by dsimp [N]; omega
  have hz (n: ℕ) (hl: p7 u true h j < n) (hh: n < E) :
      u n = false:=by
    exact p1h false (u n) (p5n u true h j n hl hh)
  have h1: u N = true:=by
    have hz1:=hz (2*N+1) (by omega) (by omega)
    have hlast: u (2*N+2) = true:=by
      rw [← hEN]
      exact pG u true h h0 (j+1)
    rw [pZ u hr N,hz1,hlast]
    rfl
  have hzeros (n: ℕ) (hl: N-(M+1) ≤ n) (hh: n < N): u n = false:=by
    have hz1:=hz (2*n+1) (by omega) (by omega)
    have hz2:=hz (2*n+2) (by omega) (by omega)
    rw [pZ u hr n,hz1,hz2]
    rfl
  obtain ⟨r,he,hrg⟩:=p6m u h h0 N M hN h1 hzeros
  have hnew:=hM r hrg (i+1) (by omega)
  rw [he] at hnew
  have hp1:=hD j hD' (2*i+1) (by omega)
  have hp2:=hD j hD' (2*i+2) (by omega)
  change u (E+(2*i+1)) = u (2*i+1) at hp1
  change u (E+(2*i+2)) = u (2*i+2) at hp2
  have hshift1: 2*(N+(i+1))+1 = E+(2*i+1):=by omega
  have hshift2: 2*(N+(i+1))+2 = E+(2*i+2):=by omega
  have hshift: u (N+(i+1)) = u i:=by
    rw [pZ u hr (N+(i+1)),hshift1,hshift2,hp1,hp2]
    exact (pZ u hr i).symm
  exact hi (hshift.symm.trans hnew)
lemma p2V (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length) (hother: (σ false).count true = 0)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (hg: GapArithmetic a ((σ true).count true) t (pC u true h)) :
    ∃ B: ℕ,∀ j: ℕ,B < pC u true h j →
      p7 u true h (j+1) % 2 = 1:=by
  obtain ⟨h0,hr⟩:=p0z u ha
  exact p97 u h h0 hr
    (p0p u ha)
    (rayGap_long_prefix σ u true hσ hf hu hh hl hother h h0 a t hg)
/-! ## Packet 26a: substituted endpoint coordinates and uniform terminal growth -/
lemma wordSubstPower_length_false (σ: Bool → List Bool) (a: ℕ)
    (he: σ false = List.replicate a false) (k: ℕ) :
    (pq σ k [false]).length = a ^ k:=by
  have hother: (σ (!true)).count true = 0:=by
    change (σ false).count true = 0
    rw [he]
    exact pX true a
  induction k with
  | zero=>simp [pR]
  | succ k ih =>
    have hz:=p3i σ true hother k
    change (pq σ k [false]).count true = 0 at hz
    have hc:=pM (pq σ k [false])
    rw [hz,Nat.add_zero,ih] at hc
    rw [p1r,p0m,hc,hz,he,
      List.length_replicate,Nat.zero_mul,Nat.add_zero,pow_succ]
lemma rayOccurrence_zero_count (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true) (j: ℕ) :
    (pd u (p7 u true h j)).count false =
      p7 u true h j - j:=by
  have ht: (pd u (p7 u true h j)).count true = j :=
    p0e u true h h0 j
  have hc:=pM (pd u (p7 u true h j))
  rw [ht,pH] at hc
  omega
lemma p1V (σ: Bool → List Bool) (u: ℕ → Bool)
    (a: ℕ) (he: σ false = List.replicate a false)
    (hf: p6 σ u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (k j: ℕ) :
    p7 u true h ((σ true).count true ^ k * j) =
      j * (iter σ true k).length + a ^ k * (p7 u true h j - j):=by
  have hother: (σ (!true)).count true = 0:=by
    change (σ false).count true = 0
    rw [he]
    exact pX true a
  let τ: Bool → List Bool:=fun d=>pq σ k [d]
  have hτ: p6 τ u:=pz σ u hf k
  have hhead: (τ true).head? = some true:=p6X σ true hh hl k
  have hno: (τ (!true)).count true = 0:=p3i σ true hother k
  have hcount: (τ true).count true = (σ true).count true ^ k :=
    p6p σ true hother k
  have hb:=p6T τ u true hτ hhead hno h h0 j
  rw [hcount] at hb
  have hc:=p6B τ u (p7 u true h j)
  rw [hb,rayOccurrence_zero_count u h h0 j] at hc
  have ht: (pd u (p7 u true h j)).count true = j :=
    p0e u true h h0 j
  rw [ht] at hc
  change p7 u true h ((σ true).count true ^ k * j) =
    (p7 u true h j - j) * (pq σ k [false]).length +
    j * (pq σ k [true]).length at hc
  rw [wordSubstPower_length_false σ a he k,← p1D] at hc
  rw [hc]
  ring
lemma rayOccurrence_power_distance (σ: Bool → List Bool) (u: ℕ → Bool)
    (a: ℕ) (he: σ false = List.replicate a false)
    (hf: p6 σ u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (k j: ℕ) :
    p7 u true h ((σ true).count true ^ k * (j+1)) =
      p7 u true h ((σ true).count true ^ k * j) +
        (iter σ true k).length + a ^ k * pC u true h j:=by
  have hd:=py u true h j
  have ht: (pd u (p7 u true h j)).count true = j :=
    p0e u true h h0 j
  have hs:=pM (pd u (p7 u true h j))
  rw [ht,pH] at hs
  have hz: p7 u true h (j+1) - (j+1) =
      (p7 u true h j - j) + pC u true h j:=by omega
  rw [p1V σ u a he hf hh hl h h0 k (j+1),
    p1V σ u a he hf hh hl h h0 k j,hz]
  ring
lemma p2U (b k j: ℕ) (hb: 2 ≤ b) :
    b ^ (k+1) * (j+1) - 1 = b * (b ^ k * (j+1) - 1) + (b-1):=by
  have hp: 0 < b ^ k * (j+1):=Nat.mul_pos (pow_pos (by omega: 0 < b) k) (by omega)
  have hs: b ^ k * (j+1) = (b ^ k * (j+1) - 1) + 1:=by omega
  have hh: b ^ (k+1) * (j+1) = b * (b ^ k * (j+1)):=by
    rw [pow_succ]
    ring
  have hm: b * (b ^ k * (j+1)) = b * (b ^ k * (j+1) - 1) + b:=by
    calc
      b * (b ^ k * (j+1)) = b * ((b ^ k * (j+1) - 1) + 1):=congrArg (fun n: ℕ=>b*n) hs
      _ = b * (b ^ k * (j+1) - 1) + b:=Nat.mul_succ _ _
  omega
lemma p75 {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (ht: 0 < t) (k j: ℕ) :
    k ≤ g (b ^ k * (j+1) - 1):=by
  induction k with
  | zero=>exact Nat.zero_le _
  | succ k ih =>
    rw [p2U b k j h.b_ge,h.terminal]
    have hm: g (b ^ k * (j+1) - 1) * 1 ≤ g (b ^ k * (j+1) - 1) * a :=
      Nat.mul_le_mul_left _ h.a_pos
    omega
/-! ## Packet 26b: exclude positive terminal gaps in the zero-one case -/
lemma p5y {a b t: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic a b t g) (Q: ℕ → ℕ) (H A: ℕ)
    (h0: Q 0 = 0)
    (hd: ∀ j: ℕ,Q (j+1) = Q j + H + A * g j)
    (ho: ∀ j: ℕ,Q (j+1) % 2 = 1): False:=by
  obtain ⟨P,hP,hrep⟩:=p1O hg 0
  have he:=hrep 1
  simp only [Nat.mul_one,Nat.add_zero] at he
  have hfirst:=hd 0
  rw [h0,Nat.zero_add] at hfirst
  have ho1:=ho 0
  have hoP: Q P % 2 = 1:=by
    have hh:=ho (P-1)
    rw [show P-1+1 = P by omega] at hh
    exact hh
  have hoNext:=ho P
  have hdist:=hd P
  rw [he] at hdist
  simp only [Nat.zero_add] at hfirst ho1
  have hs: Q (P+1) = Q P + Q 1:=by
    calc
      Q (P+1) = Q P + H + A * g 0:=hdist
      _ = Q P + (H + A * g 0):=Nat.add_assoc _ _ _
      _ = Q P + Q 1:=by rw [← hfirst]
  have hpmod: Q (P+1) % 2 = 0:=by
    rw [hs,Nat.add_mod,hoP,ho1] <;> decide
  omega
lemma p9p (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (he: σ false = List.replicate a false)
    (hg: GapArithmetic a ((σ true).count true) t (pC u true h)) :
    t = 0:=by
  by_contra ht
  have htpos: 0 < t:=by omega
  have hother: (σ false).count true = 0:=by
    rw [he]
    exact pX true a
  obtain ⟨h0,_⟩:=p0z u ha
  obtain ⟨B,hB⟩:=p2V σ u hσ hf hu hh hl hother h ha a t hg
  let k: ℕ:=B + 1
  have hk: B < k:=by dsimp [k]; omega
  refine p5y hg
    (fun j=>p7 u true h ((σ true).count true ^ k * j))
    (iter σ true k).length (a ^ k) ?_ ?_ ?_
  · simp only [Nat.mul_zero,p4S]
  · intro j
    exact rayOccurrence_power_distance σ u a he hf hh hl h h0 k j
  · intro j
    change p7 u true h ((σ true).count true ^ k * (j+1)) % 2 = 1
    have hb: 0 < (σ true).count true:=by have hh':=hg.b_ge; omega
    have hpos: 0 < (σ true).count true ^ k * (j+1) :=
      Nat.mul_pos (pow_pos hb k) (by omega)
    have hlow:=p75 hg htpos k j
    have hlong: B < pC u true h ((σ true).count true ^ k * (j+1) - 1):=by
      omega
    have ho:=hB _ hlong
    rw [show (σ true).count true ^ k * (j+1) - 1 + 1 =
      (σ true).count true ^ k * (j+1) by omega] at ho
    exact ho
/-! ## Packet 27a: prefix-rank parity and even branching factors -/
lemma p1M (u: ℕ → Bool)
    (h0: u 0 = true)
    (hr: ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2)) (n: ℕ) :
    p9 u true (2*n+1) % 2 =
      (p9 u true n + 1) % 2:=by
  induction n with
  | zero =>
    change p9 u true (0+1) % 2 = (p9 u true 0 + 1) % 2
    rw [pY,if_pos h0]
  | succ n ih =>
    have hx:=pZ u hr n
    have h1:=pY u true n
    have h2:=pY u true (2*n+1)
    have h3:=pY u true (2*n+2)
    rw [show 2*n+1+1 = 2*n+2 by omega] at h2
    rw [show 2*n+2+1 = 2*(n+1)+1 by omega] at h3
    cases e1: u n <;> cases e2: u (2*n+1) <;> cases e3: u (2*n+2) <;>
      simp [e1,e2,e3] at hx h1 h2 h3 <;> omega
lemma p5O (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (j n: ℕ) (hl: p7 u c h j < n)
    (hh: n ≤ p7 u c h (j+1)) :
    p9 u c n = j+1:=by
  have hlo:=p04 u c
    (pG u c h h0 j) hl
  have hhi:=p25 u c hh
  rw [p0e u c h h0 j] at hlo
  rw [p0e u c h h0 (j+1)] at hhi
  omega
lemma p3K {a b t: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic a b t g) (hb: b % 2 = 0) :
    ∃ M: ℕ,∀ j: ℕ,j % 2 = 0 → g j ≤ M:=by
  obtain ⟨M,hM⟩:=p88 hg 1
  refine ⟨M,?_⟩
  intro j hj
  by_contra hn
  have hd:=hM j (by omega)
  rw [pow_one] at hd
  obtain ⟨k,hk⟩:=hd
  have hm: (b*k) % 2 = 0:=by
    rw [Nat.mul_mod,hb,Nat.zero_mul,Nat.zero_mod]
  omega
lemma p7q (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    {a b t: ℕ} (hg: GapArithmetic a b t (pC u true h))
    (hb: b % 2 = 0) (hun: ∀ M: ℕ,∃ j,M < pC u true h j) :
    ∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i ≤ L →
      p9 u true (s+i) % 2 = 0:=by
  obtain ⟨M,hM⟩:=p3K hg hb
  intro L
  obtain ⟨j,hj⟩:=hun (max M L)
  have hjodd: j % 2 = 1:=by
    by_contra hn
    have he: j % 2 = 0:=by omega
    have hbound:=hM j he
    have hlarge:=lt_of_le_of_lt (le_max_left M L) hj
    omega
  have hlong:=lt_of_le_of_lt (le_max_right M L) hj
  refine ⟨p7 u true h j + 1,?_⟩
  intro i hi
  have hd:=py u true h j
  rw [p5O u true h h0 j _ (by omega) (by omega)]
  omega
lemma p7a (u: ℕ → Bool)
    (h0: u 0 = true)
    (hr: ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2))
    (he: ∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i ≤ L →
      p9 u true (s+i) % 2 = 0) :
    ∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i ≤ L →
      p9 u true (2*(s+i)+1) % 2 = 1:=by
  intro L
  obtain ⟨s,hs⟩:=he L
  refine ⟨s,?_⟩
  intro i hi
  rw [p1M u h0 hr]
  have hpar:=hs i hi
  omega
/-! ## Packet 27b: exclusion of even branching in the unbounded case -/
lemma p2v (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (j n: ℕ) (hr: p9 u c n = j+1) :
    p7 u c h j < n ∧ n ≤ p7 u c h (j+1):=by
  constructor
  · by_contra hn
    have hm:=p25 u c (show n ≤ p7 u c h j by omega)
    rw [hr,p0e u c h h0 j] at hm
    omega
  · by_contra hn
    have hm:=p04 u c
      (pG u c h h0 (j+1))
      (show p7 u c h (j+1) < n by omega)
    rw [hr,p0e u c h h0 (j+1)] at hm
    omega
lemma rayOddRank_plateau_bound (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (M: ℕ) (hM: ∀ j: ℕ,j % 2 = 0 → pC u true h j ≤ M)
    (x y: ℕ) (hx: p9 u true x % 2 = 1)
    (he: p9 u true x = p9 u true y) :
    y ≤ x + M:=by
  let j:=p9 u true x - 1
  have hj: p9 u true x = j+1:=by dsimp [j]; omega
  have hjodd: j % 2 = 0:=by omega
  obtain ⟨hxl,_⟩:=p2v u true h h0 j x hj
  obtain ⟨_,hyr⟩:=p2v u true h h0 j y (he.symm.trans hj)
  have hd:=py u true h j
  have hb:=hM j hjodd
  omega
lemma rayOddRank_samples_growth (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (M: ℕ) (hM: ∀ j: ℕ,j % 2 = 0 → pC u true h j ≤ M)
    (s L: ℕ) (hs: ∀ i: ℕ,i ≤ L →
      p9 u true (2*(s+i)+1) % 2 = 1) :
    ∀ i: ℕ,(M+1)*i ≤ L →
      p9 u true (2*s+1) + i ≤
        p9 u true (2*(s+(M+1)*i)+1):=by
  intro i
  induction i with
  | zero=>simp
  | succ i ih =>
    intro hi
    rw [Nat.mul_succ] at hi ⊢
    have hip: (M+1)*i ≤ L:=by omega
    have hp:=ih hip
    let x:=2*(s+(M+1)*i)+1
    let y:=2*(s+((M+1)*i+(M+1)))+1
    have hxy: x ≤ y:=by dsimp [x,y]; omega
    have hm:=p25 u true hxy
    have hlt: p9 u true x < p9 u true y:=by
      by_contra hn
      have he: p9 u true x = p9 u true y:=by omega
      have hb:=rayOddRank_plateau_bound u h h0 M hM x y (hs _ hip) he
      dsimp [x,y] at hb
      omega
    change p9 u true (2*s+1) + i ≤ p9 u true x at hp
    change p9 u true (2*s+1) + (i+1) ≤ p9 u true y
    omega
lemma p46 (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (M: ℕ) (hM: ∀ j: ℕ,j % 2 = 0 → pC u true h j ≤ M)
    (P r: ℕ) (hP: 0 < P)
    (hlarge: ∀ k: ℕ,max M 1 < pC u true h (P*k+r)) :
    ¬ (∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i ≤ L →
      p9 u true (2*(s+i)+1) % 2 = 1):=by
  intro hall
  let K:=P+r+3
  let L:=(M+1)*K
  obtain ⟨s,hs⟩:=hall L
  let A:=2*s+1
  let B:=2*(s+L)+1
  let N:=p9 u true A
  have hgrowth: N+K ≤ p9 u true B :=
    rayOddRank_samples_growth u h h0 M hM s L hs K (le_refl L)
  obtain ⟨k,hklo,hkhi⟩:=p62 P r hP N
  let j:=P*k+r
  have hjlo: N ≤ j:=hklo
  have hjhi: j ≤ N+P+r:=hkhi
  have hlong:=hlarge k
  change max M 1 < pC u true h j at hlong
  have hjodd: j % 2 = 1:=by
    by_contra hn
    have hb:=hM j (show j % 2 = 0 by omega)
    have hm:=le_max_left M 1
    omega
  have hlen: 2 ≤ pC u true h j:=by
    have hm:=le_max_right M 1
    omega
  have hqa: A ≤ p7 u true h j:=by
    by_contra hn
    have ht:=p04 u true
      (pG u true h h0 j)
      (show p7 u true h j < A by omega)
    rw [p0e u true h h0 j] at ht
    change j < N at ht
    omega
  have hqb: p7 u true h (j+1) < B:=by
    by_contra hn
    have hm:=p25 u true
      (show B ≤ p7 u true h (j+1) by omega)
    rw [p0e u true h h0 (j+1)] at hm
    dsimp [K] at hgrowth
    omega
  let q:=p7 u true h j
  let n:=2*((q+1)/2)+1
  have hqn: q < n ∧ n ≤ q+2:=by dsimp [n]; omega
  have hd:=py u true h j
  have hnr: p9 u true n = j+1 :=
    p5O u true h h0 j n (by omega) (by omega)
  have hnA: A ≤ n:=by omega
  have hnB: n ≤ B:=by omega
  have hpar: n % 2 = 1:=by dsimp [n]; omega
  let i:=n/2-s
  have hi: i ≤ L:=by dsimp [i,A,B] at *; omega
  have hni: n = 2*(s+i)+1:=by dsimp [i,A] at *; omega
  have hp:=hs i hi
  rw [← hni,hnr] at hp
  omega
theorem p4l (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    {a b t: ℕ} (hg: GapArithmetic a b t (pC u true h))
    (hb: b % 2 = 0) (hun: ∀ M: ℕ,∃ j,M < pC u true h j)
    (hr: ∀ n,bit u n = bit u (2*n+1) + bit u (2*n+2)): False:=by
  obtain ⟨M,hM⟩:=p3K hg hb
  obtain ⟨r,hrlong⟩:=hun (max M 1)
  obtain ⟨P,hP,hrep⟩:=p1O hg r
  have hlarge (k: ℕ): max M 1 < pC u true h (P*k+r):=by
    rw [hrep k]
    exact hrlong
  exact p46 u h h0 M hM P r hP hlarge
    (p7a u h0 hr
      (p7q u h h0 hg hb hun))
/-! ## Packet 28a: even expansion and odd branching -/
lemma p5i {a b t: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic a b t g) (hbodd: b % 2 = 1) (r: ℕ) :
    ∃ P: ℕ,0 < P ∧ P % 2 = 1 ∧ ∀ j: ℕ,g (P * j + r) = g r:=by
  refine Nat.strong_induction_on r ?_
  intro r ih
  have hb:=h.b_ge
  let q:=r / b
  let d:=r % b
  have hd: d < b:=Nat.mod_lt r (by omega)
  have he: r = b * q + d:=by
    dsimp [q,d]
    have hh:=Nat.mod_add_div r b
    omega
  by_cases hi: d + 1 < b
  · refine ⟨b,by omega,hbodd,?_⟩
    intro j
    have hj: b * j + r = b * (j + q) + d:=by rw [he]; ring
    calc
      g (b * j + r) = g (b * (j + q) + d):=congrArg g hj
      _ = g d:=h.internal (j + q) d hi
      _ = g r:=((congrArg g he).trans (h.internal q d hi)).symm
  · have hdt: d = b - 1:=by omega
    have hr: r = b * q + (b - 1):=he.trans (by rw [hdt])
    have hq: q < r:=by
      have hrpos: 0 < r:=by
        by_contra hz
        have hz0: r = 0:=by omega
        have hd0: d = 0:=by simp [d,hz0]
        omega
      exact Nat.div_lt_self hrpos (by omega)
    obtain ⟨P,hP,hPodd,hper⟩:=ih q hq
    refine ⟨b * P,Nat.mul_pos (by omega) hP,?_,?_⟩
    · rw [Nat.mul_mod,hbodd,hPodd] <;> decide
    · intro j
      have hj: b * P * j + r = b * (P * j + q) + (b - 1):=by
        rw [hr]
        ring
      calc
        g (b * P * j + r) = g (b * (P * j + q) + (b - 1)):=congrArg g hj
        _ = t + g (P * j + q) * a:=h.terminal _
        _ = t + g q * a:=by rw [hper]
        _ = g r:=((congrArg g hr).trans (h.terminal q)).symm
lemma p7X {a b t: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic a b t g) (hb: b % 2 = 1)
    (hpos: ∃ j,0 < g j): ∃ j,j % 2 = 1 ∧ 0 < g j:=by
  obtain ⟨r,hr⟩:=hpos
  by_cases hro: r % 2 = 1
  · exact ⟨r,hro,hr⟩
  · obtain ⟨P,_,hPodd,hrep⟩:=p5i hg hb r
    have he:=hrep 1
    rw [Nat.mul_one] at he
    refine ⟨P+r,by omega,?_⟩
    rwa [he]
lemma p2J {a b t: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic a b t g) (ha: 1 < a) (j: ℕ) (hj: 0 < g j)
    (k: ℕ): k+1 ≤ g (b ^ k * (j+1) - 1):=by
  induction k with
  | zero =>
    have hj1: 1 ≤ g j:=by omega
    simpa using hj1
  | succ k ih =>
    rw [p2U b k j hg.b_ge]
    have hlt:=p4u hg (Or.inl ha)
      (b ^ k * (j+1) - 1) (by omega)
    omega
lemma apw_even_power_succ (a k: ℕ) (ha: a % 2 = 0) :
    a ^ (k+1) % 2 = 0:=by
  rw [pow_succ,Nat.mul_mod,ha] <;> simp
lemma p7A (σ: Bool → List Bool) (u: ℕ → Bool)
    (a: ℕ) (he: σ false = List.replicate a false)
    (hf: p6 σ u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (ha: a % 2 = 0) (k j: ℕ) (hj: j % 2 = 0) :
    p7 u true h ((σ true).count true ^ (k+1) * j) % 2 = 0:=by
  rw [p1V σ u a he hf hh hl h h0 (k+1) j]
  have hleft: (j * (iter σ true (k+1)).length) % 2 = 0:=by
    rw [Nat.mul_mod,hj] <;> simp
  have hright: (a ^ (k+1) * (p7 u true h j - j)) % 2 = 0:=by
    rw [Nat.mul_mod,apw_even_power_succ a k ha] <;> simp
  rw [Nat.add_mod,hleft,hright] <;> decide
theorem p45 (σ: Bool → List Bool)
    (u: ℕ → Bool) (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (he: σ false = List.replicate a false)
    (hg: GapArithmetic a ((σ true).count true) t (pC u true h))
    (haexp: 1 < a) (haeven: a % 2 = 0) (hbodd: (σ true).count true % 2 = 1): False:=by
  obtain ⟨h0,_⟩:=p0z u ha
  have hother: (σ false).count true = 0:=by
    rw [he]
    exact pX true a
  obtain ⟨B,hB⟩:=p2V σ u hσ hf hu hh hl hother h ha a t hg
  obtain ⟨j,hjodd,hjpos⟩:=p7X hg hbodd
    (p3b u true h h0 (p0p u ha))
  let k:=B+1
  have hlow:=p2J hg haexp j hjpos k
  have hlong: B < pC u true h ((σ true).count true ^ k * (j+1) - 1):=by
    dsimp [k] at hlow ⊢
    omega
  have hodd:=hB _ hlong
  have hb: 0 < (σ true).count true:=by have hb':=hg.b_ge; omega
  have hp: 0 < (σ true).count true ^ k * (j+1) :=
    Nat.mul_pos (pow_pos hb k) (by omega)
  rw [show (σ true).count true ^ k * (j+1) - 1 + 1 =
    (σ true).count true ^ k * (j+1) by omega] at hodd
  have heven:=p7A σ u a he hf hh hl h h0 haeven B (j+1)
    (by omega)
  change p7 u true h ((σ true).count true ^ k * (j+1)) % 2 = 0 at heven
  omega
/-! ## Packet 28b: parity transfer under even substitution powers -/
lemma apw_odd_mul_mod (a n: ℕ) (ha: a % 2 = 1) :
    (a*n) % 2 = n % 2:=by
  rw [Nat.mul_mod,ha,Nat.one_mul,Nat.mod_mod]
lemma apw_odd_double_boundary (Q: ℕ → ℕ) (a b H: ℕ)
    (ha: a % 2 = 1) (hb: b % 2 = 1)
    (hge: ∀ j: ℕ,j ≤ Q j)
    (hd: ∀ j: ℕ,Q (b*j) = j*H + a*(Q j-j)) (j: ℕ) :
    Q (b*(b*j)) % 2 = Q j % 2:=by
  have hstep (r: ℕ): Q (b*r) % 2 =
      (Q r + if H % 2 = 0 then r else 0) % 2:=by
    have hr:=hge r
    rw [hd r,Nat.add_mod,apw_odd_mul_mod a (Q r-r) ha]
    by_cases he: H % 2 = 0
    · rw [if_pos he]
      have hp: (r*H) % 2 = 0:=by
        rw [Nat.mul_mod,he,Nat.mul_zero,Nat.zero_mod]
      rw [hp,Nat.zero_add]
      omega
    · rw [if_neg he,Nat.add_zero]
      have ho: H % 2 = 1:=by omega
      have hp: (r*H) % 2 = r % 2:=by
        rw [Nat.mul_comm r H,apw_odd_mul_mod H r ho]
      rw [hp]
      omega
  have h1:=hstep j
  have h2:=hstep (b*j)
  have hm:=apw_odd_mul_mod b j hb
  by_cases he: H % 2 = 0
  · rw [if_pos he] at h1 h2
    omega
  · rw [if_neg he,Nat.add_zero] at h1 h2
    exact h2.trans h1
lemma apw_odd_even_power_boundary (Q: ℕ → ℕ) (a b H: ℕ)
    (ha: a % 2 = 1) (hb: b % 2 = 1)
    (hge: ∀ j: ℕ,j ≤ Q j)
    (hd: ∀ j: ℕ,Q (b*j) = j*H + a*(Q j-j)) (k j: ℕ) :
    Q (b^(2*k)*j) % 2 = Q j % 2:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    have hi: b^(2*(k+1))*j = b*(b*(b^(2*k)*j)):=by
      rw [show 2*(k+1) = 2*k+2 by omega,pow_add,pow_two]
      ring
    rw [hi,apw_odd_double_boundary Q a b H ha hb hge hd,ih]
lemma rayOccurrence_ge_rank (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (j: ℕ) :
    j ≤ p7 u c h j:=by
  induction j with
  | zero=>exact Nat.zero_le _
  | succ j ih =>
    have hh:=p1p u c h j
    omega
lemma p36 (σ: Bool → List Bool) (u: ℕ → Bool)
    (a: ℕ) (he: σ false = List.replicate a false)
    (hf: p6 σ u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    (ha: a % 2 = 1) (hb: (σ true).count true % 2 = 1) (k j: ℕ) :
    p7 u true h ((σ true).count true ^ (2*k) * j) % 2 =
      p7 u true h j % 2:=by
  apply apw_odd_even_power_boundary (p7 u true h) a
    ((σ true).count true) (σ true).length ha hb (rayOccurrence_ge_rank u true h)
  intro r
  simpa only [pow_one,iter_one] using
    p1V σ u a he hf hh hl h h0 1 r
theorem p80 (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (he: σ false = List.replicate a false)
    (hg: GapArithmetic a ((σ true).count true) t (pC u true h))
    (haexp: 1 < a) (haodd: a % 2 = 1) (hbodd: (σ true).count true % 2 = 1)
    (j: ℕ) (hj: 0 < pC u true h j) :
    p7 u true h (j+1) % 2 = 1:=by
  obtain ⟨h0,_⟩:=p0z u ha
  have hother: (σ false).count true = 0:=by
    rw [he]
    exact pX true a
  obtain ⟨B,hB⟩:=p2V σ u hσ hf hu hh hl hother h ha a t hg
  let k:=B+1
  have hlow:=p2J hg haexp j hj (2*k)
  have hlong: B < pC u true h ((σ true).count true ^ (2*k) * (j+1) - 1):=by
    dsimp [k] at hlow ⊢
    omega
  have hodd:=hB _ hlong
  have hb: 0 < (σ true).count true:=by have hb':=hg.b_ge; omega
  have hp: 0 < (σ true).count true ^ (2*k) * (j+1) :=
    Nat.mul_pos (pow_pos hb (2*k)) (by omega)
  rw [show (σ true).count true ^ (2*k) * (j+1) - 1 + 1 =
    (σ true).count true ^ (2*k) * (j+1) by omega] at hodd
  rw [p36 σ u a he hf hh hl h h0 haodd hbodd k (j+1)] at hodd
  exact hodd
/-! ## Packet 28c: finish the nonprimitive unbounded-gap cases -/
theorem p47 (σ: Bool → List Bool)
    (u: ℕ → Bool) (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (he: σ false = List.replicate a false)
    (hg: GapArithmetic a ((σ true).count true) t (pC u true h))
    (haexp: 1 < a) (haodd: a % 2 = 1) (hbodd: (σ true).count true % 2 = 1): False:=by
  obtain ⟨h0,_⟩:=p0z u ha
  have hother: (σ (!true)).count true = 0:=by
    change (σ false).count true = 0
    rw [he]
    exact pX true a
  have hpar (j: ℕ) (hj: 0 < pC u true h j) :
      p7 u true h (j+1) % 2 = 1 :=
    p80 σ u hσ hf hu hh hl h ha a t he hg haexp haodd hbodd j hj
  obtain ⟨j,hj⟩:=p3b u true h h0 (p0p u ha)
  let E:=p7 u true h (j+1)
  have hE: E % 2 = 1:=hpar j hj
  have hdist: E = p7 u true h j + 1 + pC u true h j :=
    py u true h j
  have hlast: u E = true:=pG u true h h0 (j+1)
  have hprev: u (E-1) = false:=by
    have hz:=p23 u true h j (pC u true h j - 1) (by omega)
    rw [show p7 u true h j + 1 + (pC u true h j - 1) = E-1 by omega] at hz
    exact hz
  let k:=E+1
  let C:=p7 u true h ((σ true).count true ^ (2*k) * (j+1))
  have hC: C % 2 = 1:=by
    change p7 u true h ((σ true).count true ^ (2*k) * (j+1)) % 2 = 1
    rw [p36 σ u a he hf hh hl h h0 haodd hbodd k (j+1)]
    exact hE
  have hcopy (i: ℕ) (hi: i ≤ E): u (C+i) = u i:=by
    have hik: i ≤ 2*k:=by dsimp [k]; omega
    exact p5Q σ u true hf hu hh hl hother h h0 (2*k) (j+1) i
      (p8p σ true hσ hh hl (2*k) i hik)
  have htarget: u (C+E) = true:=(hcopy E (le_refl E)).trans hlast
  have hbefore: u (C+(E-1)) = false:=(hcopy (E-1) (by omega)).trans hprev
  have hz (n: ℕ) (hn: C+E-(0+1) ≤ n) (hn': n < C+E): u n = false:=by
    rw [show n = C+(E-1) by omega]
    exact hbefore
  obtain ⟨r,hr,hrpos⟩:=p6m u h h0 (C+E) 0
    (by omega) htarget hz
  have hodd:=hpar r hrpos
  rw [hr] at hodd
  omega
theorem p96 (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ d,σ d ≠ []) (hf: p6 σ u)
    (hu: p06 σ true u) (hh: (σ true).head? = some true)
    (hl: 2 ≤ (σ true).length)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true)
    (ha: Apwenian01 (fun n=>if u n then 1 else 0))
    (a t: ℕ) (he: σ false = List.replicate a false)
    (hg: GapArithmetic a ((σ true).count true) t (pC u true h)) :
    a = 1 ∧ t = 0:=by
  have ht:=p9p σ u hσ hf hu hh hl h ha a t he hg
  refine ⟨?_,ht⟩
  by_contra hn
  have hap:=hg.a_pos
  have hex: 1 < a:=by omega
  obtain ⟨h0,hr⟩:=p0z u ha
  by_cases hb: (σ true).count true % 2 = 0
  · have hun:=p7r hg (Or.inl hex)
      (p3b u true h h0 (p0p u ha))
    exact p4l u h h0 hg hb hun hr
  · have hbo: (σ true).count true % 2 = 1:=by omega
    by_cases hae: a % 2 = 0
    · exact p45 σ u hσ hf hu hh hl h ha a t he hg hex hae hbo
    · have hao: a % 2 = 1:=by omega
      exact p47 σ u hσ hf hu hh hl h ha a t he hg hex hao hbo
/-! ## Packet 29a: bounded-gap alphabet and nonconstancy -/
lemma p1A {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (j: ℕ) :
    g (b*j+(b-1)) = g j:=by
  simpa only [Nat.zero_add,Nat.mul_one] using h.terminal j
lemma p2W {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (n: ℕ) :
    ∃ r: ℕ,r+1 < b ∧ g n = g r:=by
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hb:=h.b_ge
  let q:=n / b
  let r:=n % b
  have hr: r < b:=Nat.mod_lt n (by omega)
  have he: n = b*q+r:=by
    dsimp [q,r]
    have hh:=Nat.mod_add_div n b
    omega
  by_cases hi: r+1 < b
  · exact ⟨r,hi,(congrArg g he).trans (h.internal q r hi)⟩
  · have hrt: r = b-1:=by omega
    have hn: 0 < n:=by
      by_contra hz
      have hz0: n = 0:=by omega
      have hr0: r = 0:=by simp [r,hz0]
      omega
    have hq: q < n:=Nat.div_lt_self hn (by omega)
    obtain ⟨s,hs,hgs⟩:=ih q hq
    refine ⟨s,hs,?_⟩
    calc
      g n = g (b*q+r):=congrArg g he
      _ = g (b*q+(b-1)):=by rw [hrt]
      _ = g q:=p1A h q
      _ = g s:=hgs
lemma p4x (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c)
    (d: ℕ) (hg: ∀ j,pC u c h j = d) (j: ℕ) :
    p7 u c h j = (d+1)*j:=by
  induction j with
  | zero=>simp only [p4S,Nat.mul_zero]
  | succ j ih =>
    rw [py,ih,hg j,Nat.mul_succ]
    omega
lemma p4w (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (d: ℕ) (hg: ∀ j,pC u c h j = d) (n: ℕ) :
    u n = c ↔ n % (d+1) = 0:=by
  constructor
  · intro hn
    have hq:=p2B u c h h0 (p9 u c n) n hn rfl
    have hp:=p4x u c h d hg (p9 u c n)
    have he: n = (d+1)*p9 u c n:=hq.symm.trans hp
    calc
      n % (d+1) = ((d+1)*p9 u c n) % (d+1):=congrArg (fun x: ℕ=>x % (d+1)) he
      _ = 0:=by rw [Nat.mul_mod]; simp
  · intro hn
    have hd:=Nat.mod_add_div n (d+1)
    have he: n = (d+1)*(n/(d+1)):=by omega
    have hp:=p4x u c h d hg (n/(d+1))
    have hq: n = p7 u c h (n/(d+1)):=he.trans hp.symm
    exact (congrArg u hq).trans (pG u c h h0 _)
lemma p2L (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (d: ℕ) (hg: ∀ j,pC u c h j = d): p0 u:=by
  refine ⟨0,d+1,by omega,?_⟩
  intro n _
  have hm: (n+(d+1)) % (d+1) = n % (d+1):=by
    rw [Nat.add_mod]
    simp
  have hiff: u (n+(d+1)) = c ↔ u n = c:=by
    rw [p4w u c h h0 d hg,
      p4w u c h h0 d hg,hm]
  by_cases hn: u n = c
  · exact (hiff.mpr hn).trans hn.symm
  · have ht: u (n+(d+1)) ≠ c:=fun ht=>hn (hiff.mp ht)
    have hx: u (n+(d+1)) = !c:=p1h (!c) _ (by simpa using ht)
    have hy: u n = !c:=p1h (!c) _ (by simpa using hn)
    exact hx.trans hy.symm
theorem boundedGap_distinct_internal (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (b: ℕ) (hg: GapArithmetic 1 b 0 (pC u c h))
    (ha: ¬ p0 u) :
    ∃ r s: ℕ,r+1 < b ∧ s+1 < b ∧ pC u c h r ≠ pC u c h s:=by
  by_contra hn
  have hb:=hg.b_ge
  have hsame (r: ℕ) (hr: r+1 < b): pC u c h r = pC u c h 0:=by
    by_contra hne
    exact hn ⟨r,0,hr,by omega,hne⟩
  apply ha
  apply p2L u c h h0 (pC u c h 0)
  intro n
  obtain ⟨r,hr,he⟩:=p2W hg n
  exact he.trans (hsame r hr)
/-! ## Packet 29b: agreement of bounded-gap blocks -/
lemma p0a {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (k j: ℕ) :
    g (b^k*(j+1)-1) = g j:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [p2U b k j h.b_ge,
      p1A h,ih]
lemma p1H {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (k j r: ℕ) (hr: r+1 < b^k) :
    g (b^k*j+r) = g r:=by
  induction k generalizing j r with
  | zero=>simp at hr <;> omega
  | succ k ih =>
    have hb:=h.b_ge
    let q:=r / b
    let d:=r % b
    have hd: d < b:=Nat.mod_lt r (by omega)
    have he: r = b*q+d:=by
      dsimp [q,d]
      have hm:=Nat.mod_add_div r b
      omega
    have hx: b^(k+1)*j+r = b*(b^k*j+q)+d:=by
      rw [he,pow_succ]
      ring
    by_cases hi: d+1 < b
    · calc
        g (b^(k+1)*j+r) = g (b*(b^k*j+q)+d):=congrArg g hx
        _ = g d:=h.internal _ _ hi
        _ = g (b*q+d):=(h.internal q d hi).symm
        _ = g r:=congrArg g he.symm
    · have ht: d = b-1:=by omega
      have hq: q+1 < b^k:=by
        by_contra hn
        have hle: b^k ≤ q+1:=by omega
        have hm:=Nat.mul_le_mul_left b hle
        have hr': r+1 = b*(q+1):=by
          rw [he,ht,Nat.mul_succ]
          omega
        have hp: b^(k+1) = b*b^k:=by rw [pow_succ]; ring
        omega
      calc
        g (b^(k+1)*j+r) = g (b*(b^k*j+q)+d):=congrArg g hx
        _ = g (b*(b^k*j+q)+(b-1)):=by rw [ht]
        _ = g (b^k*j+q):=p1A h _
        _ = g q:=ih j q hq
        _ = g (b*q+(b-1)):=(p1A h q).symm
        _ = g r:=by rw [he,ht]
lemma p1c {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (k j l r: ℕ) (hr: r+1 < b^k) :
    g (b^k*j+r) = g (b^k*l+r) :=
  (p1H h k j r hr).trans
    (p1H h k l r hr).symm
theorem p4F {b: ℕ} {g: ℕ → ℕ}
    (h: GapArithmetic 1 b 0 g) (j l: ℕ) (hne: g j ≠ g l) (k: ℕ) :
    g (b^k*(j+1)-1) ≠ g (b^k*(l+1)-1) ∧
    (∀ r: ℕ,r+1 < b^k → g (b^k*j+r) = g (b^k*l+r)) ∧
    (∀ r: ℕ,r+1 < b^k →
      g (b^k*(j+1)+r) = g (b^k*(l+1)+r)):=by
  refine ⟨?_,?_,?_⟩
  · rw [p0a h k j,
      p0a h k l]
    exact hne
  · intro r hr
    exact p1c h k j l r hr
  · intro r hr
    exact p1c h k (j+1) (l+1) r hr
/-! ## Packet 30: finite windows, bounded expansion and uniform recurrence -/
def pc {α: Type*} (u v: ℕ → α) (s t L: ℕ): Prop :=
  ∀ i: ℕ,i < L → u (s+i) = v (t+i)
lemma p6E {α: Type*} {u v: ℕ → α} {s t L: ℕ}
    (h: pc u v s t L): pc v u t s L:=by
  intro i hi
  exact (h i hi).symm
lemma p2M {α: Type*} {u v w: ℕ → α} {s t r L: ℕ}
    (h₁: pc u v s t L) (h₂: pc v w t r L) :
    pc u w s r L:=by
  intro i hi
  exact (h₁ i hi).trans (h₂ i hi)
lemma p1j {α: Type*} {u v: ℕ → α} {s t L: ℕ}
    (h: pc u v s t L) (d n: ℕ) (hd: d+n ≤ L) :
    pc u v (s+d) (t+d) n:=by
  intro i hi
  simpa only [Nat.add_assoc] using h (d+i) (by omega)
lemma p91 {α: Type*} {u v: ℕ → α} {s t m n: ℕ}
    (h₁: pc u v s t m)
    (h₂: pc u v (s+m) (t+m) n) :
    pc u v s t (m+n):=by
  intro i hi
  by_cases hm: i < m
  · exact h₁ i hm
  · have he: i = m+(i-m):=by omega
    have hh:=h₂ (i-m) (by omega)
    calc
      u (s+i) = u (s+(m+(i-m))):=congrArg u (congrArg (fun z: ℕ=>s+z) he)
      _ = v (t+(m+(i-m))):=by simpa only [Nat.add_assoc] using hh
      _ = v (t+i):=congrArg v (congrArg (fun z: ℕ=>t+z) he.symm)
lemma rayWindowAgree_rayPrefix {α: Type*} {u v: ℕ → α} {s t L: ℕ}
    (h: pc u v s t L) :
    pd (fun i=>u (s+i)) L = pd (fun i=>v (t+i)) L:=by
  apply List.ext_getElem
  · simp only [pH]
  · intro i hi hj
    rw [pO,pO]
    exact h i (by simpa only [pH] using hi)
def p5 {α: Type*} (u: ℕ → α): Prop :=
  ∀ s L: ℕ,∃ D: ℕ,∀ N: ℕ,∃ t: ℕ,
    N ≤ t ∧ t ≤ N+D ∧ pc u u s t L
lemma pU (b: ℕ) (hb: 2 ≤ b) (k: ℕ): k+1 ≤ b^k:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [pow_succ]
    have hm:=Nat.mul_le_mul_left (b^k) hb
    omega
lemma p4W {b: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic 1 b 0 g) (s L: ℕ) :
    ∃ P: ℕ,0 < P ∧ ∀ j: ℕ,pc g g s (P*j+s) L:=by
  let k:=s+L+1
  let P:=b^k
  have hP: k+1 ≤ P:=pU b hg.b_ge k
  refine ⟨P,by omega,?_⟩
  intro j i hi
  have hr: s+i+1 < b^k:=by
    change s+i+1 < P
    dsimp [k] at hP
    omega
  have he:=p1H hg k j (s+i) hr
  change g (s+i) = g (P*j+s+i)
  simpa only [P,Nat.add_assoc] using he.symm
lemma p4V {b: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic 1 b 0 g): p5 g:=by
  intro s L
  obtain ⟨P,hP,hw⟩:=p4W hg s L
  refine ⟨P+s,?_⟩
  intro N
  obtain ⟨j,hj₁,hj₂⟩:=p62 P s hP N
  exact ⟨P*j+s,hj₁,by omega,hw j⟩
lemma p17 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (j m: ℕ) :
    p7 u c h j + m ≤ p7 u c h (j+m):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    have hs:=p1p u c h (j+m)
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at * <;> omega
lemma rayOccurrence_mono (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) {j l: ℕ} (hjl: j ≤ l) :
    p7 u c h j ≤ p7 u c h l:=by
  have hh:=p17 u c h j (l-j)
  rw [show j+(l-j) = l by omega] at hh
  omega
lemma p7z (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c)
    (M: ℕ) (hM: ∀ j,pC u c h j ≤ M) (j m: ℕ) :
    p7 u c h (j+m) ≤ p7 u c h j + (M+1)*m:=by
  induction m with
  | zero=>simp
  | succ m ih =>
    have hs:=py u c h (j+m)
    have hm:=hM (j+m)
    rw [Nat.mul_succ]
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at * <;> omega
lemma p67 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c) (n: ℕ) :
    ∃ j: ℕ,p7 u c h j ≤ n ∧ n < p7 u c h (j+1):=by
  have hpos:=p04 u c h0 (show 0 < n+1 by omega)
  rw [p7y] at hpos
  let j:=p9 u c (n+1)-1
  have hj: p9 u c (n+1) = j+1:=by dsimp [j]; omega
  obtain ⟨hl,hr⟩:=p2v u c h h0 j (n+1) hj
  exact ⟨j,by omega,by omega⟩
lemma p5N (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (j l L: ℕ)
    (hw: pc (pC u c h) (pC u c h) j l L) :
    ∀ i: ℕ,i ≤ L →
      p7 u c h (j+i) + p7 u c h l =
      p7 u c h (l+i) + p7 u c h j:=by
  intro i
  induction i with
  | zero=>intro _; simp only [Nat.add_zero]; omega
  | succ i ih =>
    intro hi
    have hp:=ih (by omega)
    have hg:=hw i (by omega)
    have hj:=py u c h (j+i)
    have hl:=py u c h (l+i)
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at * <;> omega
lemma rayGap_single_window (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (j l: ℕ) (he: pC u c h j = pC u c h l) :
    pc u u (p7 u c h j) (p7 u c h l)
      (1+pC u c h j):=by
  intro i hi
  cases i with
  | zero=>simp only [Nat.add_zero]; rw [pG u c h h0 j,pG u c h h0 l]
  | succ i =>
    have hj:=p23 u c h j i (by omega)
    have hl:=p23 u c h l i (by omega)
    have h₁: p7 u c h j + (i+1) = p7 u c h j + 1+i:=by omega
    have h₂: p7 u c h l + (i+1) = p7 u c h l + 1+i:=by omega
    rw [h₁,h₂,hj,hl]
lemma p4j (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (j l L: ℕ) (hw: pc (pC u c h) (pC u c h) j l L) :
    pc u u (p7 u c h j) (p7 u c h l)
      (p7 u c h (j+L)-p7 u c h j):=by
  induction L with
  | zero=>simp only [Nat.add_zero,Nat.sub_self]; intro i hi; omega
  | succ L ih =>
    have hw': pc (pC u c h) (pC u c h) j l L :=
      fun i hi=>hw i (by omega)
    have hp:=ih hw'
    have hg:=hw L (by omega)
    have he:=p5N u c h j l (L+1) hw L (by omega)
    have hj:=p17 u c h j L
    have hl:=p17 u c h l L
    let d:=p7 u c h (j+L)-p7 u c h j
    have h₁: p7 u c h j+d = p7 u c h (j+L):=by dsimp [d]; omega
    have h₂: p7 u c h l+d = p7 u c h (l+L):=by dsimp [d]; omega
    have hs:=rayGap_single_window u c h h0 (j+L) (l+L) hg
    rw [← h₁,← h₂] at hs
    have hjoin:=p91 hp hs
    have hd:=py u c h (j+L)
    rw [show j+L+1 = j+(L+1) by omega] at hd
    have hlen: p7 u c h (j+(L+1))-p7 u c h j =
        d+(1+pC u c h (j+L)):=by dsimp [d]; omega
    rw [hlen]
    exact hjoin
lemma p3x (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (j l d L: ℕ) (hd: d < 1+pC u c h j)
    (hw: pc (pC u c h) (pC u c h) j l (L+1)) :
    pc u u (p7 u c h j+d) (p7 u c h l+d) L:=by
  have hp:=p4j u c h h0 j l (L+1) hw
  have hs:=py u c h j
  have hl:=p17 u c h (j+1) L
  rw [show j+1+L = j+(L+1) by omega] at hl
  apply p1j hp d L
  omega
theorem p7x (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (M: ℕ) (hM: ∀ j,pC u c h j ≤ M)
    (hg: p5 (pC u c h)): p5 u:=by
  intro s L
  obtain ⟨j,hj₁,hj₂⟩:=p67 u c h h0 s
  let d:=s-p7 u c h j
  have hs: s = p7 u c h j+d:=by dsimp [d]; omega
  have hstep:=py u c h j
  have hd: d < 1+pC u c h j:=by dsimp [d]; omega
  have hdM: d ≤ M:=by have hh:=hM j; omega
  obtain ⟨D,hD⟩:=hg j (L+1)
  refine ⟨M+1+(M+1)*D+M,?_⟩
  intro N
  obtain ⟨r,hr₁,hr₂⟩:=p67 u c h h0 N
  obtain ⟨l,hl₁,hl₂,hw⟩:=hD (r+1)
  have hlow:=rayOccurrence_mono u c h hl₁
  have hupp:=rayOccurrence_mono u c h hl₂
  have hb:=p7z u c h M hM (r+1) D
  have hrs:=py u c h r
  have hrM:=hM r
  refine ⟨p7 u c h l+d,by omega,by omega,?_⟩
  rw [hs]
  exact p3x u c h h0 j l d L hd hw
theorem p1J (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)) :
    p5 u:=by
  obtain ⟨M,hM⟩:=p8W hg rfl rfl
  exact p7x u c h h0 M hM
    (p4V hg)
lemma p44 {α: Type*} (u: ℕ → α)
    (hu: p5 u) (p: ℕ)
    (hp: ∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i < L → u (s+i+p) = u (s+i)) :
    ∀ n: ℕ,u (n+p) = u n:=by
  intro n
  obtain ⟨D,hD⟩:=hu n (p+1)
  obtain ⟨s,hs⟩:=hp (D+1)
  obtain ⟨t,ht₁,ht₂,hw⟩:=hD s
  have he: s+(t-s) = t:=by omega
  have hperiod:=hs (t-s) (by omega)
  rw [he] at hperiod
  have hleft:=hw p (by omega)
  have hright:=hw 0 (by omega)
  simp only [Nat.add_zero] at hright
  exact hleft.trans (hperiod.trans hright.symm)
lemma p0S {α: Type*} (u: ℕ → α)
    (hu: p5 u) (ha: ¬ p0 u)
    (p: ℕ) (hp: 0 < p) :
    ∃ L: ℕ,∀ s: ℕ,∃ i: ℕ,i < L ∧ u (s+i+p) ≠ u (s+i):=by
  classical
  by_contra hn
  push_neg at hn
  exact ha ⟨0,p,hp,fun n _=>p44 u hu p hn n⟩
theorem boundedGap_displaced_windows (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h))
    (j l: ℕ) (hne: pC u c h j ≠ pC u c h l) (L: ℕ) :
    ∃ A B D: ℕ,L ≤ D ∧
      pc u u A B D ∧
      u (A+D) = c ∧ u (B+D) = c ∧
      (∀ i: ℕ,i < pC u c h j → u (A+D+1+i) = !c) ∧
      (∀ i: ℕ,i < pC u c h l → u (B+D+1+i) = !c) ∧
      pc u u (A+D+1+pC u c h j)
        (B+D+1+pC u c h l) L:=by
  let k:=L+1
  let P:=b^k
  have hP: k+1 ≤ P:=pU b hg.b_ge k
  have hp: 0 < P:=by omega
  let J:=P*j
  let K:=P*l
  let m:=P-1
  have hm: L ≤ m:=by dsimp [k] at hP; dsimp [m]; omega
  have hJ: J+m = b^k*(j+1)-1:=by
    change P*j+(P-1) = P*(j+1)-1
    rw [Nat.mul_succ]
    omega
  have hK: K+m = b^k*(l+1)-1:=by
    change P*l+(P-1) = P*(l+1)-1
    rw [Nat.mul_succ]
    omega
  obtain ⟨_,hleft,hright⟩:=p4F hg j l hne k
  have hw₁: pc (pC u c h) (pC u c h) J K m:=by
    intro i hi
    exact hleft i (by change i+1 < P; dsimp [m] at hi; omega)
  have hstepJ: J+m+1 = b^k*(j+1):=by
    change P*j+(P-1)+1 = P*(j+1)
    rw [Nat.mul_succ]
    omega
  have hstepK: K+m+1 = b^k*(l+1):=by
    change P*l+(P-1)+1 = P*(l+1)
    rw [Nat.mul_succ]
    omega
  have hw₂: pc (pC u c h) (pC u c h) (J+m+1) (K+m+1) m:=by
    rw [hstepJ,hstepK]
    intro i hi
    exact hright i (by change i+1 < P; dsimp [m] at hi; omega)
  let A:=p7 u c h J
  let B:=p7 u c h K
  let D:=p7 u c h (J+m)-A
  have hlow:=p17 u c h J m
  have hlow':=p17 u c h K m
  have he:=p5N u c h J K m hw₁ m (by omega)
  have hA: A+D = p7 u c h (J+m):=by dsimp [A,D]; omega
  have hB: B+D = p7 u c h (K+m):=by dsimp [A,B,D]; omega
  have hdj: pC u c h (J+m) = pC u c h j:=by
    rw [hJ,p0a hg]
  have hdl: pC u c h (K+m) = pC u c h l:=by
    rw [hK,p0a hg]
  have hnextA: A+D+1+pC u c h j = p7 u c h (J+m+1):=by
    rw [hA,← hdj]
    exact (py u c h (J+m)).symm
  have hnextB: B+D+1+pC u c h l = p7 u c h (K+m+1):=by
    rw [hB,← hdl]
    exact (py u c h (K+m)).symm
  refine ⟨A,B,D,by dsimp [A,D]; omega,p4j u c h h0 J K m hw₁,
    ?_,?_,?_,?_,?_⟩
  · rw [hA,pG u c h h0]
  · rw [hB,pG u c h h0]
  · intro i hi
    rw [hA]
    exact p23 u c h (J+m) i (by rw [hdj]; exact hi)
  · intro i hi
    rw [hB]
    exact p23 u c h (K+m) i (by rw [hdl]; exact hi)
  · rw [hnextA,hnextB]
    have hw:=p4j u c h h0 (J+m+1) (K+m+1) m hw₂
    have hlen:=p17 u c h (J+m+1) m
    exact fun i hi=>hw i (by omega)
def p1d {α: Type*} (x y: ℤ → α) (a b: ℤ) (L: ℕ): Prop :=
  ∀ i: ℕ,i < L → x (a+(i:ℤ)) = y (b+(i:ℤ))
def pl {α: Type*} (u: ℕ → α) (x: ℤ → α): Prop :=
  ∀ a: ℤ,∀ L: ℕ,∃ s: ℕ,∀ i: ℕ,i < L → x (a+(i:ℤ)) = u (s+i)
def pN {α: Type*} (x: ℤ → α) (d: ℤ): ℤ → α:=fun i=>x (d+i)
def p08 {α: Type*} (u: ℕ → α) (n: ℕ): ℤ → α :=
  fun i=>u ((n:ℤ)+i).toNat
lemma pT {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hx: pl u x) (d: ℤ): pl u (pN x d):=by
  intro a L
  obtain ⟨s,hs⟩:=hx (d+a) L
  exact ⟨s,fun i hi=>by simpa only [pN,add_assoc] using hs i hi⟩
lemma rayTranslate_window {α: Type*} (u: ℕ → α) (n: ℕ) (a: ℤ)
    (ha: 0 ≤ (n:ℤ)+a) (i: ℕ) :
    p08 u n (a+(i:ℤ)) = u (((n:ℤ)+a).toNat+i):=by
  unfold p08
  congr 1 <;> omega
lemma p0Q (i: ℤ) (K: ℕ) (hi: i.natAbs < K) :
    -(K:ℤ) < i ∧ i < K:=by
  cases i <;> simp_all [Int.natAbs] <;> omega
lemma p0Y (i: ℤ) :
    i = (i.natAbs:ℤ) ∨ i = -(i.natAbs:ℤ):=by
  cases i <;> simp [Int.natAbs] <;> omega
lemma p63 (a: ℤ) (L i: ℕ) (hi: i < L) :
    (a+(i:ℤ)).natAbs < a.natAbs+L+1:=by
  have h:=Int.natAbs_add_le a (i:ℤ)
  change (a+(i:ℤ)).natAbs ≤ a.natAbs+i at h
  omega
def p1m (S: Set ℕ): Prop:= ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ n ∈ S
lemma apwUnbounded_univ: p1m (Set.univ: Set ℕ):=by
  intro N
  exact ⟨N,le_rfl,Set.mem_univ N⟩
lemma apwUnbounded_split (S: Set ℕ) (hS: p1m S) (p: ℕ → Prop) :
    p1m {n | n ∈ S ∧ p n} ∨ p1m {n | n ∈ S ∧ ¬ p n}:=by
  classical
  by_cases h: p1m {n | n ∈ S ∧ p n}
  · exact Or.inl h
  · right
    have hbad: ∃ M: ℕ,∀ n: ℕ,M ≤ n → ¬ (n ∈ S ∧ p n):=by
      by_contra hn
      apply h
      intro M
      by_contra hnone
      apply hn
      refine ⟨M,?_⟩
      intro n hnM hp
      exact hnone ⟨n,hnM,hp⟩
    obtain ⟨M,hM⟩:=hbad
    intro N
    obtain ⟨n,hn,hmem⟩:=hS (max N M)
    have hnM: M ≤ n:=le_trans (le_max_right N M) hn
    refine ⟨n,le_trans (le_max_left N M) hn,hmem,?_⟩
    intro hp
    exact hM n hnM ⟨hmem,hp⟩
lemma apwThinBool (S: Set ℕ) (hS: p1m S) (f: ℕ → Bool) :
    ∃ T: Set ℕ,p1m T ∧ T ⊆ S ∧
      ∀ m n: ℕ,m ∈ T → n ∈ T → f m = f n:=by
  rcases apwUnbounded_split S hS (fun n=>f n = true) with ht | hf
  · refine ⟨{n | n ∈ S ∧ f n = true},ht,fun n hn=>hn.1,?_⟩
    intro m n hm hn
    exact hm.2.trans hn.2.symm
  · refine ⟨{n | n ∈ S ∧ ¬ f n = true},hf,fun n hn=>hn.1,?_⟩
    intro m n hm hn
    have hmnot: f m ≠ true:=hm.2
    have hnnot: f n ≠ true:=hn.2
    have hm': f m = false:=by cases he: f m <;> simp_all
    have hn': f n = false:=by cases he: f n <;> simp_all
    exact hm'.trans hn'.symm
lemma apwThinPair (S: Set ℕ) (hS: p1m S) (f: ℕ → Bool × Bool) :
    ∃ T: Set ℕ,p1m T ∧ T ⊆ S ∧
      ∀ m n: ℕ,m ∈ T → n ∈ T → f m = f n:=by
  obtain ⟨U,hU,hUS,hfst⟩:=apwThinBool S hS (fun n=>(f n).1)
  obtain ⟨T,hT,hTU,hsnd⟩:=apwThinBool U hU (fun n=>(f n).2)
  refine ⟨T,hT,fun n hn=>hUS (hTU hn),?_⟩
  intro m n hm hn
  exact Prod.ext (hfst m n (hTU hm) (hTU hn)) (hsnd m n hm hn)
lemma apwThinAt (f: ℕ → ℤ → Bool × Bool) (S: Set ℕ)
    (hS: p1m S) (k: ℕ) :
    ∃ T: Set ℕ,p1m T ∧ T ⊆ S ∧
      ∀ m n: ℕ,m ∈ T → n ∈ T →
        f m (k:ℤ) = f n (k:ℤ) ∧ f m (-(k:ℤ)) = f n (-(k:ℤ)):=by
  obtain ⟨U,hU,hUS,hpos⟩:=apwThinPair S hS (fun n=>f n (k:ℤ))
  obtain ⟨T,hT,hTU,hneg⟩:=apwThinPair U hU (fun n=>f n (-(k:ℤ)))
  exact ⟨T,hT,fun n hn=>hUS (hTU hn),
    fun m n hm hn=> ⟨hpos m n (hTU hm) (hTU hn),hneg m n hm hn⟩⟩
noncomputable def p7b (f: ℕ → ℤ → Bool × Bool)
    (S: {S: Set ℕ // p1m S}) (k: ℕ): {S: Set ℕ // p1m S} :=
  ⟨Classical.choose (apwThinAt f S.val S.property k),
    (Classical.choose_spec (apwThinAt f S.val S.property k)).1⟩
lemma p9q (f: ℕ → ℤ → Bool × Bool)
    (S: {S: Set ℕ // p1m S}) (k: ℕ) :
    (p7b f S k).val ⊆ S.val ∧
      ∀ m n: ℕ,m ∈ (p7b f S k).val → n ∈ (p7b f S k).val →
        f m (k:ℤ) = f n (k:ℤ) ∧ f m (-(k:ℤ)) = f n (-(k:ℤ)):=by
  exact (Classical.choose_spec (apwThinAt f S.val S.property k)).2
noncomputable def p0P (f: ℕ → ℤ → Bool × Bool) :
    ℕ → {S: Set ℕ // p1m S}
  | 0=> ⟨Set.univ,apwUnbounded_univ⟩
  | k+1=>p7b f (p0P f k) k
lemma apwDiagonalSets_succ_subset (f: ℕ → ℤ → Bool × Bool) (k: ℕ) :
    (p0P f (k+1)).val ⊆ (p0P f k).val :=
  (p9q f (p0P f k) k).1
lemma p3R (f: ℕ → ℤ → Bool × Bool) {k l: ℕ}
    (hkl: k ≤ l): (p0P f l).val ⊆ (p0P f k).val:=by
  induction l with
  | zero =>
    have hk: k = 0:=by omega
    subst k
    exact fun n hn=>hn
  | succ l ih =>
    by_cases he: k = l+1
    · subst k; exact fun n hn=>hn
    · exact fun n hn=>ih (by omega) (apwDiagonalSets_succ_subset f l hn)
lemma apwDiagonalSets_agree (f: ℕ → ℤ → Bool × Bool) (k m n: ℕ)
    (hm: m ∈ (p0P f k).val) (hn: n ∈ (p0P f k).val)
    (i: ℤ) (hi: i.natAbs < k): f m i = f n i:=by
  have hm':=p3R f (show i.natAbs+1 ≤ k by omega) hm
  have hn':=p3R f (show i.natAbs+1 ≤ k by omega) hn
  have he:=(p9q f (p0P f i.natAbs) i.natAbs).2 m n hm' hn'
  rcases p0Y i with hp | hneg
  · calc f m i = f m (i.natAbs:ℤ):=congrArg (f m) hp
         _ = f n (i.natAbs:ℤ):=he.1
         _ = f n i:=congrArg (f n) hp.symm
  · calc f m i = f m (-(i.natAbs:ℤ)):=congrArg (f m) hneg
         _ = f n (-(i.natAbs:ℤ)):=he.2
         _ = f n i:=congrArg (f n) hneg.symm
theorem p4r (f: ℕ → ℤ → Bool × Bool) :
    ∃ z: ℤ → Bool × Bool,∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧
      ∀ i: ℤ,i.natAbs < K → f n i = z i:=by
  let rep: ℕ → ℕ:=fun k=>Classical.choose ((p0P f k).property 0)
  have hrep: ∀ k,rep k ∈ (p0P f k).val:=fun k =>
    (Classical.choose_spec ((p0P f k).property 0)).2
  refine ⟨fun i=>f (rep (i.natAbs+1)) i,?_⟩
  intro K N
  obtain ⟨n,hn,hm⟩:=(p0P f K).property N
  refine ⟨n,hn,?_⟩
  intro i hi
  have hm':=p3R f (show i.natAbs+1 ≤ K by omega) hm
  exact apwDiagonalSets_agree f (i.natAbs+1) n (rep (i.natAbs+1)) hm'
    (hrep _) i (by omega)
lemma p5m {α: Type*} (u: ℕ → α) (x: ℤ → α)
    (C: ℕ → ℕ) (hC: ∀ n,n ≤ C n)
    (hx: ∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧
      ∀ i: ℤ,i.natAbs < K → p08 u (C n) i = x i): pl u x:=by
  intro a L
  obtain ⟨n,hn,he⟩:=hx (a.natAbs+L+1) a.natAbs
  have ha:=p0Y a
  have hcn:=hC n
  have hpos: 0 ≤ (C n:ℤ)+a:=by rcases ha with ha | ha <;> omega
  refine ⟨((C n:ℤ)+a).toNat,?_⟩
  intro i hi
  have h:=he (a+(i:ℤ)) (p63 a L i hi)
  rw [rayTranslate_window u (C n) a hpos i] at h
  exact h.symm
theorem p66 (u: ℕ → Bool) (C D: ℕ → ℕ)
    (hC: ∀ n,n ≤ C n) (hD: ∀ n,n ≤ D n) :
    ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧
      ∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧
        ∀ i: ℤ,i.natAbs < K →
          p08 u (C n) i = x i ∧ p08 u (D n) i = y i:=by
  obtain ⟨z,hz⟩:=p4r
    (fun n i=>(p08 u (C n) i,p08 u (D n) i))
  let x:=fun i=>(z i).1
  let y:=fun i=>(z i).2
  have hxy: ∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧
      ∀ i: ℤ,i.natAbs < K →
        p08 u (C n) i = x i ∧ p08 u (D n) i = y i:=by
    intro K N
    obtain ⟨n,hn,he⟩:=hz K N
    exact ⟨n,hn,fun i hi=> ⟨congrArg Prod.fst (he i hi),congrArg Prod.snd (he i hi)⟩⟩
  refine ⟨x,y,p5m u x C hC ?_,
    p5m u y D hD ?_,hxy⟩
  · intro K N
    obtain ⟨n,hn,he⟩:=hxy K N
    exact ⟨n,hn,fun i hi=>(he i hi).1⟩
  · intro K N
    obtain ⟨n,hn,he⟩:=hxy K N
    exact ⟨n,hn,fun i hi=>(he i hi).2⟩
lemma p4R {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (hx: pl u x) (s L: ℕ) :
    ∃ D: ℕ,∀ a: ℤ,∃ t: ℕ,t ≤ D ∧
      ∀ i: ℕ,i < L → x (a+(t:ℤ)+(i:ℤ)) = u (s+i):=by
  obtain ⟨D,hD⟩:=hu s L
  refine ⟨D,?_⟩
  intro a
  obtain ⟨N,hN⟩:=hx a (D+L)
  obtain ⟨T,hT₁,hT₂,hT⟩:=hD N
  let t:=T-N
  refine ⟨t,by dsimp [t]; omega,?_⟩
  intro i hi
  have h:=hN (t+i) (by dsimp [t]; omega)
  have h₁: a+(t:ℤ)+(i:ℤ) = a+((t+i:ℕ):ℤ):=by push_cast <;> ring
  have h₂: N+(t+i) = T+i:=by dsimp [t]; omega
  rw [h₁,h,h₂]
  exact (hT i hi).symm
lemma p1i {α: Type*} {u: ℕ → α} {x y: ℤ → α}
    (hu: p5 u) (hx: pl u x) (hy: pl u y)
    (a: ℤ) (L: ℕ): ∃ D: ℕ,∀ b: ℤ,∃ t: ℕ,t ≤ D ∧
      p1d x y a (b+(t:ℤ)) L:=by
  obtain ⟨s,hs⟩:=hx a L
  obtain ⟨D,hD⟩:=p4R hu hy s L
  refine ⟨D,?_⟩
  intro b
  obtain ⟨t,ht,he⟩:=hD b
  exact ⟨t,ht,fun i hi=>(hs i hi).trans (he i hi).symm⟩
lemma p3y {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hx: pl u x) (p: ℕ) (hp: 0 < p) :
    ∃ L: ℕ,∀ a: ℤ,∃ i: ℕ,i < L ∧ x (a+(i:ℤ)+(p:ℤ)) ≠ x (a+(i:ℤ)):=by
  obtain ⟨L,hL⟩:=p0S u hu ha p hp
  refine ⟨L,?_⟩
  intro a
  obtain ⟨s,hs⟩:=hx a (L+p)
  obtain ⟨i,hi,he⟩:=hL s
  refine ⟨i,hi,?_⟩
  intro h
  apply he
  have h₁: a+(i:ℤ)+(p:ℤ) = a+((i+p:ℕ):ℤ):=by push_cast <;> ring
  rw [h₁,hs (i+p) (by omega),hs i (by omega)] at h
  simpa only [Nat.add_assoc] using h
lemma p2d {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hx: pl u x) (p: ℕ) (hp: 0 < p) (B: ℤ) :
    ¬ (∀ i: ℤ,i ≤ B → x (i+(p:ℤ)) = x i):=by
  intro h
  obtain ⟨L,hL⟩:=p3y hu ha hx p hp
  obtain ⟨i,hi,he⟩:=hL (B-(L:ℤ))
  exact he (h _ (by omega))
lemma p5l {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hx: pl u x) (p: ℕ) (hp: 0 < p) (B: ℤ) :
    ¬ (∀ i: ℤ,B ≤ i → x (i+(p:ℤ)) = x i):=by
  intro h
  obtain ⟨L,hL⟩:=p3y hu ha hx p hp
  obtain ⟨i,hi,he⟩:=hL B
  exact he (h _ (by omega))
lemma p6n {α: Type*} {u: ℕ → α} {x y: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hy: pl u y) (δ B: ℤ) (hδ: δ ≠ 0)
    (hd: ∀ i: ℤ,i ≤ B → x i = y (i+δ)) :
    ¬ (∃ A: ℤ,∀ i: ℤ,i ≤ A → x i = y i):=by
  rintro ⟨A,hA⟩
  have hper: ∀ i: ℤ,i ≤ min A B → y (i+δ) = y i:=by
    intro i hi
    exact (hd i (le_trans hi (min_le_right _ _))).symm.trans
      (hA i (le_trans hi (min_le_left _ _)))
  let p:=δ.natAbs
  have hp: 0 < p:=by
    dsimp [p]
    have he:=p0Y δ
    rcases he with he | he <;> omega
  rcases p0Y δ with he | he
  · have hd': δ = (p:ℤ):=he
    exact p2d hu ha hy p hp (min A B)
      (fun i hi=>by simpa only [← hd'] using hper i hi)
  · have hd': δ = -(p:ℤ):=he
    apply p2d hu ha hy p hp (min A B-(p:ℤ))
    intro i hi
    have h:=hper (i+(p:ℤ)) (by omega)
    have hh: i+(p:ℤ)+δ = i:=by omega
    rw [hh] at h
    exact h.symm
def pE {α: Type*} (x y: ℤ → α): Prop :=
  ∃ B: ℤ,∀ i: ℤ,B ≤ i → x i = y i
def p0s {α: Type*} (x y: ℤ → α): Prop :=
  ∃ B: ℤ,∀ i: ℤ,i ≤ B → x i = y i
def p18 {α: Type*} (x y: ℤ → α) (δ: ℤ): Prop :=
  ∃ B: ℤ,∀ i: ℤ,i ≤ B → x i = y (i+δ)
lemma p8b {α: Type*} {x y: ℤ → α} {δ: ℤ}
    (h: p18 x y δ): p0s x (pN y δ):=by
  obtain ⟨B,hB⟩:=h
  exact ⟨B,fun i hi=>by simpa only [pN,add_comm δ i] using hB i hi⟩
lemma boundedGap_displaced_samples (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h))
    (j l: ℕ) (hne: pC u c h j ≠ pC u c h l) (n: ℕ) :
    ∃ C E: ℕ,n ≤ C ∧ n ≤ E ∧
      (∀ i: ℤ,0 ≤ i → i < (n:ℤ) → p08 u C i = p08 u E i) ∧
      (∀ i: ℤ,-(n:ℤ) ≤ i → i ≤ -(pC u c h j:ℤ)-1 →
        p08 u C i = p08 u E
          (i+(pC u c h j:ℤ)-(pC u c h l:ℤ))):=by
  obtain ⟨A,B,D,hD,hw,hA,hB,_,_,hr⟩:=boundedGap_displaced_windows u c h h0 hg j l hne n
  let d:=pC u c h j
  let e:=pC u c h l
  let C:=A+D+1+d
  let E:=B+D+1+e
  refine ⟨C,E,by dsimp [C]; omega,by dsimp [E]; omega,?_,?_⟩
  · intro i hi hin
    let k:=i.toNat
    have hk: (k:ℤ) = i:=by dsimp [k]; omega
    have hkn: k < n:=by omega
    have hh:=hr k hkn
    unfold p08
    have hc: ((C:ℤ)+i).toNat = C+k:=by omega
    have he: ((E:ℤ)+i).toNat = E+k:=by omega
    rw [hc,he]
    exact hh
  · intro i hi hib
    let k:=((D:ℤ)+1+(d:ℤ)+i).toNat
    have hk: (k:ℤ) = (D:ℤ)+1+(d:ℤ)+i:=by
      dsimp [k]
      omega
    have hkD: k ≤ D:=by
      change i ≤ -(d:ℤ)-1 at hib
      omega
    unfold p08
    have hc: ((C:ℤ)+i).toNat = A+k:=by
      dsimp [C]
      omega
    have he: ((E:ℤ)+(i+(pC u c h j:ℤ)-(pC u c h l:ℤ))).toNat = B+k:=by
      change ((E:ℤ)+(i+(d:ℤ)-(e:ℤ))).toNat = B+k
      dsimp [E]
      omega
    rw [hc,he]
    by_cases hkd: k = D
    · rw [hkd,hA,hB]
    · exact hw k (by omega)
theorem boundedGap_displaced_pair (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h))
    (j l: ℕ) (hne: pC u c h j ≠ pC u c h l) :
    ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧ pE x y ∧
      p18 x y ((pC u c h j:ℤ)-(pC u c h l:ℤ)):=by
  classical
  let d: ℤ:=(pC u c h j:ℤ)
  let e: ℤ:=(pC u c h l:ℤ)
  have hs: ∀ n: ℕ,∃ p: ℕ × ℕ,n ≤ p.1 ∧ n ≤ p.2 ∧
      (∀ i: ℤ,0 ≤ i → i < (n:ℤ) → p08 u p.1 i = p08 u p.2 i) ∧
      (∀ i: ℤ,-(n:ℤ) ≤ i → i ≤ -d-1 →
        p08 u p.1 i = p08 u p.2 (i+d-e)):=by
    intro n
    obtain ⟨C,E,hC,hE,hr,hl⟩:=boundedGap_displaced_samples u c h h0 hg j l hne n
    exact ⟨(C,E),hC,hE,hr,hl⟩
  let P: ℕ → ℕ × ℕ:=fun n=>Classical.choose (hs n)
  have hp:=fun n=>Classical.choose_spec (hs n)
  obtain ⟨x,y,hx,hy,hxy⟩:=p66 u (fun n=>(P n).1)
    (fun n=>(P n).2) (fun n=>(hp n).1) (fun n=>(hp n).2.1)
  refine ⟨x,y,hx,hy,⟨0,?_⟩,⟨-d-1,?_⟩⟩
  · intro i hi
    let K:=i.natAbs+1
    obtain ⟨n,hn,he⟩:=hxy K K
    have hiK: i.natAbs < K:=by dsimp [K]; omega
    have hib:=(p0Q i K hiK).2
    have hh:=(hp n).2.2.1 i hi (by omega)
    exact (he i hiK).1.symm.trans (hh.trans (he i hiK).2)
  · intro i hi
    let t:=i+(d-e)
    let K:=i.natAbs+t.natAbs+1
    obtain ⟨n,hn,he⟩:=hxy K K
    have hiK: i.natAbs < K:=by dsimp [K]; omega
    have htK: t.natAbs < K:=by dsimp [K]; omega
    have hib:=(p0Q i K hiK).1
    have hh:=(hp n).2.2.2 i (by omega) hi
    have ht: i+d-e = t:=by dsimp [t]; ring
    rw [ht] at hh
    exact (he i hiK).1.symm.trans (hh.trans (he t htK).2)
lemma p2a (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h))
    (ha: ¬ p0 u) :
    ∃ (x y: ℤ → Bool) (δ: ℤ),δ ≠ 0 ∧ pl u x ∧ pl u y ∧
      pE x y ∧ p18 x y δ:=by
  obtain ⟨j,l,_,_,hne⟩:=boundedGap_distinct_internal u c h h0 b hg ha
  obtain ⟨x,y,hx,hy,hr,hl⟩:=boundedGap_displaced_pair u c h h0 hg j l hne
  exact ⟨x,y,(pC u c h j:ℤ)-(pC u c h l:ℤ),by omega,hx,hy,hr,hl⟩
lemma p24 {α: Type*} {u: ℕ → α} {x y: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hy: pl u y) {δ: ℤ} (hδ: δ ≠ 0) (hd: p18 x y δ) :
    ¬ p0s x y:=by
  obtain ⟨B,hB⟩:=hd
  exact p6n hu ha hy δ B hδ hB
structure ApwCyclicPhase {α: Type*} (u: ℕ → α) (m: ℕ) where
  value: (ℤ → α) → ZMod m
  radius: ℕ
  local_eq: ∀ x y: ℤ → α,pl u x → pl u y →
    (∀ i: ℤ,i.natAbs ≤ radius → x i = y i) → value x = value y
  shift_eq: ∀ x: ℤ → α,pl u x → ∀ d: ℤ,
    value (pN x d) = value x + (d: ZMod m)
lemma p3c {α: Type*} {u: ℕ → α} {m: ℕ}
    (φ: ApwCyclicPhase u m) {x y: ℤ → α} (hx: pl u x) (hy: pl u y)
    (h: pE x y): φ.value x = φ.value y:=by
  obtain ⟨B,hB⟩:=h
  let d:=B+(φ.radius:ℤ)+1
  have he:=φ.local_eq (pN x d) (pN y d)
    (pT hx d) (pT hy d) (by
      intro i hi
      have hb:=(p0Q i (φ.radius+1) (by omega)).1
      exact hB (d+i) (by dsimp [d]; omega))
  rw [φ.shift_eq x hx d,φ.shift_eq y hy d] at he
  exact add_right_cancel he
lemma p2l {α: Type*} {u: ℕ → α} {m: ℕ}
    (φ: ApwCyclicPhase u m) {x y: ℤ → α} (hx: pl u x) (hy: pl u y)
    (h: p0s x y): φ.value x = φ.value y:=by
  obtain ⟨B,hB⟩:=h
  let d:=B-(φ.radius:ℤ)-1
  have he:=φ.local_eq (pN x d) (pN y d)
    (pT hx d) (pT hy d) (by
      intro i hi
      have hb:=(p0Q i (φ.radius+1) (by omega)).2
      exact hB (d+i) (by dsimp [d]; omega))
  rw [φ.shift_eq x hx d,φ.shift_eq y hy d] at he
  exact add_right_cancel he
lemma p7N {α: Type*} {u: ℕ → α} {m: ℕ}
    (φ: ApwCyclicPhase u m) {x y: ℤ → α} (hx: pl u x) (hy: pl u y)
    (hr: pE x y) {δ: ℤ} (hl: p18 x y δ) :
    (δ: ZMod m) = 0:=by
  have he:=p3c φ hx hy hr
  have hf:=p2l φ hx (pT hy δ)
    (p8b hl)
  rw [φ.shift_eq y hy δ,he] at hf
  have hh: φ.value y + (δ: ZMod m) = φ.value y + 0:=by simpa using hf.symm
  exact add_left_cancel hh
lemma p8e {α: Type*} {u: ℕ → α} {m: ℕ}
    (φ: ApwCyclicPhase u m) {x y: ℤ → α} (hx: pl u x) (hy: pl u y)
    (hr: pE x y) {δ: ℤ} (hl: p18 x y δ) :
    (m:ℤ) ∣ δ:=by
  have he:=p7N φ hx hy hr hl
  first
  | exact (ZMod.intCast_zmod_eq_zero_iff_dvd δ m).mp he
  | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  | exact?
theorem boundedGap_cyclic_orders_dvd (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h))
    (ha: ¬ p0 u) :
    ∃ δ: ℤ,δ ≠ 0 ∧ ∀ m: ℕ,Nonempty (ApwCyclicPhase u m) → (m:ℤ) ∣ δ:=by
  obtain ⟨x,y,δ,hδ,hx,hy,hr,hl⟩:=p2a u c h h0 hg ha
  exact ⟨δ,hδ,fun m ⟨φ⟩=>p8e φ hx hy hr hl⟩
def po (u: ℕ → Bool): ℕ → Bool:=fun n=>u n != u (n+1)
def pn (x: ℤ → Bool): ℤ → Bool:=fun i=>x i != x (i+1)
lemma rayBoolDelta_bit (u: ℕ → Bool): bit (po u) = pu (bit u):=by
  funext n
  cases h₁: u n <;> cases h₂: u (n+1) <;> simp [bit,po,pu,h₁,h₂] <;> decide
lemma p3a (u: ℕ → Bool) (ha: ¬ p0 u) :
    ¬ p0 (po u):=by
  intro hp
  have hb:=(p4v (po u)).mpr hp
  rw [rayBoolDelta_bit] at hb
  exact (apw_aperiodicity_transfer u ha).2.1 hb
lemma p1x (u: ℕ → Bool) (hu: p5 u) :
    p5 (po u):=by
  intro s L
  obtain ⟨D,hD⟩:=hu s (L+1)
  refine ⟨D,?_⟩
  intro N
  obtain ⟨t,ht,ht',hw⟩:=hD N
  refine ⟨t,ht,ht',?_⟩
  intro i hi
  have h₁:=hw i (by omega)
  have h₂:=hw (i+1) (by omega)
  change (u (s+i) != u (s+i+1)) = (u (t+i) != u (t+i+1))
  rw [show s+i+1 = s+(i+1) by omega,show t+i+1 = t+(i+1) by omega,h₁,h₂]
lemma p2C {u: ℕ → Bool} {x: ℤ → Bool} (hx: pl u x) :
    pl (po u) (pn x):=by
  intro a L
  obtain ⟨s,hs⟩:=hx a (L+1)
  refine ⟨s,?_⟩
  intro i hi
  have h₁:=hs i (by omega)
  have h₂:=hs (i+1) (by omega)
  have h₃: a+(i:ℤ)+1 = a+((i+1:ℕ):ℤ):=by omega
  have h₄: s+i+1 = s+(i+1):=by omega
  simp only [pn,po,h₃,h₄,h₁,h₂]
lemma twoBoolDelta_shift (x: ℤ → Bool) (d: ℤ) :
    pn (pN x d) = pN (pn x) d:=by
  funext i
  simp only [pn,pN,add_assoc]
lemma twoBoolDelta_right_agree {x y: ℤ → Bool} (h: pE x y) :
    pE (pn x) (pn y):=by
  obtain ⟨B,hB⟩:=h
  exact ⟨B,fun i hi=>by simp only [pn,hB i hi,hB (i+1) (by omega)]⟩
lemma twoBoolDelta_left_displaced {x y: ℤ → Bool} {δ: ℤ}
    (h: p18 x y δ): p18 (pn x) (pn y) δ:=by
  obtain ⟨B,hB⟩:=h
  refine ⟨B-1,?_⟩
  intro i hi
  have h₁:=hB i (by omega)
  have h₂:=hB (i+1) (by omega)
  have he: i+1+δ = i+δ+1:=by ring
  simp only [pn,h₁,h₂,he]
def p9a {u: ℕ → Bool} {m: ℕ}
    (φ: ApwCyclicPhase (po u) m): ApwCyclicPhase u m where
  value:=fun x=>φ.value (pn x)
  radius:=φ.radius+1
  local_eq:=by
    intro x y hx hy he
    apply φ.local_eq _ _ (p2C hx) (p2C hy)
    intro i hi
    have h₁: i.natAbs ≤ φ.radius+1:=by omega
    have h₂: (i+1).natAbs ≤ φ.radius+1:=by
      have hb:=Int.natAbs_add_le i 1
      change (i+1).natAbs ≤ i.natAbs+1 at hb
      omega
    simp only [pn,he i h₁,he (i+1) h₂]
  shift_eq:=by
    intro x hx d
    rw [twoBoolDelta_shift]
    exact φ.shift_eq _ (p2C hx) d
lemma p4c (u: ℕ → Bool)
    (hr: ∀ n,pu (bit u) (2*n+1) = 1+pu (bit u) n) :
    ∀ n,po u n = !(po u (2*n+1)):=by
  intro n
  have hh:=hr n
  rw [← rayBoolDelta_bit] at hh
  have aux (a b: Bool): (if b then (1: F2) else 0) =
      1+(if a then (1: F2) else 0) → a = !b:=by
    cases a <;> cases b <;> decide
  exact aux _ _ hh
lemma p8n (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)) (ha: ¬ p0 u) :
    ∃ (x y: ℤ → Bool) (δ: ℤ),δ ≠ 0 ∧ pl (po u) x ∧
      pl (po u) y ∧ pE x y ∧ p18 x y δ ∧
      ¬ p0s x y:=by
  obtain ⟨x,y,δ,hδ,hx,hy,hr,hl⟩:=p2a u c h h0 hg ha
  have hx':=p2C hx
  have hy':=p2C hy
  have hl':=twoBoolDelta_left_displaced hl
  have hu:=p1J u c h h0 hg
  exact ⟨pn x,pn y,δ,hδ,hx',hy',twoBoolDelta_right_agree hr,hl',
    p24 (p1x u hu)
      (p3a u ha) hy' hδ hl'⟩
lemma p74 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)) (ha: ¬ p0 u) :
    ∃ δ: ℤ,δ ≠ 0 ∧ ∀ m: ℕ,
      Nonempty (ApwCyclicPhase (po u) m) → (m:ℤ) ∣ δ:=by
  obtain ⟨δ,hδ,hφ⟩:=boundedGap_cyclic_orders_dvd u c h h0 hg ha
  exact ⟨δ,hδ,fun m ⟨φ⟩=>hφ m ⟨p9a φ⟩⟩
def pL {α β: Type*} (f: α → β) (p r: ℤ) (x: ℤ → α): ℤ → β :=
  fun i=>f (x (p*i+r))
lemma p7G {α β: Type*} (f: α → β) (p r: ℤ) (hp: 0 < p)
    {x y: ℤ → α} (h: pE x y) :
    pE (pL f p r x) (pL f p r y):=by
  obtain ⟨B,hB⟩:=h
  refine ⟨max 0 (B-r),?_⟩
  intro i hi
  have hi0: 0 ≤ i:=le_trans (le_max_left _ _) hi
  have hmul: i ≤ p*i:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p by omega) hi0
  exact congrArg f (hB (p*i+r) (by omega))
lemma twoDecimate_comp {α β γ: Type*} (f: α → β) (g: β → γ)
    (p r q s: ℤ) (x: ℤ → α) :
    pL g q s (pL f p r x) =
      pL (g ∘ f) (p*q) (p*s+r) x:=by
  funext i
  simp only [pL,Function.comp_apply]
  congr 3 <;> ring
def pk {α: Type*} (u: ℕ → α) (m: ℕ): Prop :=
  ∃ L N: ℕ,∀ s t: ℕ,N ≤ s → N ≤ t → pc u u s t L →
    (m: ℤ) ∣ (s: ℤ) - (t: ℤ)
lemma apw_residue_cast_eq (m: ℕ) (a b: ℤ) (h: (m: ℤ) ∣ a-b) :
    (a: ZMod m) = (b: ZMod m):=by
  have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mpr h
  rw [Int.cast_sub] at hz
  exact sub_eq_zero.mp hz
lemma p9x {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (hx: pl u x) (a: ℤ) (L N: ℕ) :
    ∃ s: ℕ,N ≤ s ∧ ∀ i: ℕ,i < L → x (a+(i:ℤ)) = u (s+i):=by
  obtain ⟨s,hs⟩:=hx a L
  obtain ⟨D,hD⟩:=hu s L
  obtain ⟨t,ht,_,he⟩:=hD N
  exact ⟨t,ht,fun i hi=>(hs i hi).trans (he i hi)⟩
lemma p0i (u: ℕ → Bool) (hu: p5 u) :
    ∃ x: ℤ → Bool,pl u x ∧ ∀ i: ℕ,x (i:ℤ) = u i:=by
  classical
  have hh: ∀ n: ℕ,∃ s: ℕ,n ≤ s ∧ pc u u 0 s n:=by
    intro n
    obtain ⟨D,hD⟩:=hu 0 n
    obtain ⟨s,hs,_,he⟩:=hD n
    exact ⟨s,hs,he⟩
  let C: ℕ → ℕ:=fun n=>Classical.choose (hh n)
  have hC: ∀ n,n ≤ C n:=fun n=>(Classical.choose_spec (hh n)).1
  obtain ⟨x,y,hx,hy,hxy⟩:=p66 u C C hC hC
  refine ⟨x,hx,?_⟩
  intro i
  obtain ⟨n,hn,he⟩:=hxy (i+1) (i+1)
  have he':=(he (i:ℤ) (by simpa)).1
  have hw:=(Classical.choose_spec (hh n)).2 i (by omega)
  have ht: p08 u (C n) (i:ℤ) = u (C n+i):=by
    unfold p08
    congr 1 <;> omega
  rw [ht] at he'
  exact he'.symm.trans (by simpa [C] using hw.symm)
lemma p3Q (u: ℕ → Bool) (hu: p5 u)
    (m: ℕ) (φ: ApwCyclicPhase u m): pk u m:=by
  obtain ⟨x,hx,he⟩:=p0i u hu
  refine ⟨2*φ.radius+1,0,?_⟩
  intro s t _ _ hw
  let a: ℤ:=(s:ℤ)+(φ.radius:ℤ)
  let b: ℤ:=(t:ℤ)+(φ.radius:ℤ)
  have hval:=φ.local_eq (pN x a) (pN x b)
    (pT hx a) (pT hx b) (by
      intro i hi
      have hb:=p0Q i (φ.radius+1) (by omega)
      let j:=((φ.radius:ℤ)+i).toNat
      have hj: (j:ℤ) = (φ.radius:ℤ)+i:=by dsimp [j]; omega
      have hj': j < 2*φ.radius+1:=by omega
      have ha: a+i = ((s+j:ℕ):ℤ):=by dsimp [a]; omega
      have hb': b+i = ((t+j:ℕ):ℤ):=by dsimp [b]; omega
      simp only [pN,ha,hb',he]
      exact hw j hj')
  rw [φ.shift_eq x hx a,φ.shift_eq x hx b] at hval
  have hcast: (a: ZMod m) = (b: ZMod m):=add_left_cancel hval
  have hz: ((a-b: ℤ): ZMod m) = 0:=by rw [Int.cast_sub,hcast,sub_self]
  have hd:=(ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mp hz
  have hab: a-b = (s:ℤ)-(t:ℤ):=by dsimp [a,b]; ring
  rwa [hab] at hd
def apwPhaseStart {α: Type*} (u: ℕ → α) (L N: ℕ) (x: ℤ → α): ℕ:=by
  classical
  exact if h: ∃ s: ℕ,N ≤ s ∧ ∀ i: ℕ,i < L → x (i:ℤ) = u (s+i)
    then Classical.choose h else 0
lemma apwPhaseStart_spec {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (hx: pl u x) (L N: ℕ) :
    N ≤ apwPhaseStart u L N x ∧ ∀ i: ℕ,i < L →
      x (i:ℤ) = u (apwPhaseStart u L N x+i):=by
  have he: ∃ s: ℕ,N ≤ s ∧ ∀ i: ℕ,i < L → x (i:ℤ) = u (s+i):=by
    simpa only [zero_add] using p9x hu hx 0 L N
  unfold apwPhaseStart
  rw [dif_pos he]
  exact Classical.choose_spec he
lemma p2n {α: Type*} (u: ℕ → α)
    (hu: p5 u) {m: ℕ} (hm: pk u m) :
    Nonempty (ApwCyclicPhase u m):=by
  classical
  obtain ⟨L,N,hsep⟩:=hm
  let P:=apwPhaseStart u L N
  have hP: ∀ x: ℤ → α,pl u x → N ≤ P x ∧
      ∀ i: ℕ,i < L → x (i:ℤ) = u (P x+i):=fun x hx=>apwPhaseStart_spec hu hx L N
  have hcompare (x: ℤ → α) (hx: pl u x) (s: ℕ) (hs: N ≤ s)
      (hw: ∀ i: ℕ,i < L → x (i:ℤ) = u (s+i)) :
      ((P x: ℕ): ZMod m) = (s: ZMod m):=by
    have hd:=hsep (P x) s (hP x hx).1 hs (fun i hi=>((hP x hx).2 i hi).symm.trans (hw i hi))
    simpa using apw_residue_cast_eq m (P x:ℤ) (s:ℤ) hd
  refine ⟨{ value:=fun x=>(P x: ZMod m),radius:=L,local_eq:= ?_,shift_eq:= ?_ }⟩
  · intro x y hx hy he
    apply hcompare x hx (P y) (hP y hy).1
    intro i hi
    exact (he (i:ℤ) (by simpa using (show i ≤ L by omega))).trans ((hP y hy).2 i hi)
  · intro x hx d
    let a: ℤ:=min 0 d
    let e: ℕ:=(-a).toNat
    let f: ℕ:=(d-a).toNat
    have ha₀: a ≤ 0:=min_le_left _ _
    have ha₁: a ≤ d:=min_le_right _ _
    have he: (e:ℤ) = -a:=by dsimp [e]; omega
    have hf: (f:ℤ) = d-a:=by dsimp [f]; omega
    obtain ⟨s,hs,hw⟩:=p9x hu hx a (e+f+L) N
    have h₁:=hcompare x hx (s+e) (by omega) (by
      intro i hi
      have hh:=hw (e+i) (by omega)
      have hidx: a+((e+i:ℕ):ℤ) = (i:ℤ):=by omega
      rw [hidx] at hh
      simpa only [Nat.add_assoc] using hh)
    have h₂:=hcompare (pN x d) (pT hx d) (s+f) (by omega) (by
      intro i hi
      have hh:=hw (f+i) (by omega)
      have hidx: a+((f+i:ℕ):ℤ) = d+(i:ℤ):=by omega
      rw [hidx] at hh
      simpa only [pN,Nat.add_assoc] using hh)
    change (P (pN x d): ZMod m) = (P x: ZMod m)+(d:ZMod m)
    rw [h₁,h₂]
    have hidx: ((s+f:ℕ):ℤ) = ((s+e:ℕ):ℤ)+d:=by omega
    have hh:=congrArg (fun z: ℤ=>(z: ZMod m)) hidx
    simpa using hh
lemma apw_two_dvd_parity (s t: ℕ) (h: (2:ℤ) ∣ (s:ℤ)-(t:ℤ)): s%2=t%2:=by
  obtain ⟨k,hk⟩:=h
  omega
lemma apw_residue_double (m s t: ℕ) (hp: s%2=t%2)
    (h: (m:ℤ) ∣ ((s/2:ℕ):ℤ)-((t/2:ℕ):ℤ)) :
    ((2*m:ℕ):ℤ) ∣ (s:ℤ)-(t:ℤ):=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k,?_⟩
  have hh: (s:ℤ)-(t:ℤ) = 2*(((s/2:ℕ):ℤ)-((t/2:ℕ):ℤ)):=by omega
  rw [hh,hk]
  push_cast
  ring
def p11 {α: Type*} (u: ℕ → α) (F: α → α → α) (N: ℕ): Prop :=
  ∀ n: ℕ,N ≤ n → u n = F (u (2*n+1)) (u (2*n+2))
lemma p5M {α: Type*} {u: ℕ → α} {F: α → α → α} {N: ℕ}
    (hr: p11 u F N) (s t L: ℕ) (hs: N ≤ s/2) (ht: N ≤ t/2)
    (hp: s%2=t%2) (hw: pc u u s t (2*L+2)) :
    pc u u (s/2) (t/2) L:=by
  intro i hi
  let j:=2*i+1-s%2
  have hj: j < 2*L+2:=by dsimp [j]; omega
  have hj': j+1 < 2*L+2:=by dsimp [j]; omega
  have h₁: s+j = 2*(s/2+i)+1:=by dsimp [j]; omega
  have h₂: t+j = 2*(t/2+i)+1:=by dsimp [j]; omega
  have h₃: s+(j+1) = 2*(s/2+i)+2:=by omega
  have h₄: t+(j+1) = 2*(t/2+i)+2:=by omega
  have he:=hw j hj
  have hf:=hw (j+1) hj'
  rw [h₁,h₂] at he
  rw [h₃,h₄] at hf
  rw [hr (s/2+i) (by omega),hr (t/2+i) (by omega),he,hf]
lemma rayResidueSeparated_double {α: Type*} {u: ℕ → α} {F: α → α → α} {N m: ℕ}
    (hr: p11 u F N) (h₂: pk u 2)
    (hm: pk u m): pk u (2*m):=by
  obtain ⟨L₂,N₂,hsep₂⟩:=h₂
  obtain ⟨L,N₁,hsep⟩:=hm
  refine ⟨max L₂ (2*L+2),max N₂ (2*max N N₁),?_⟩
  intro s t hs ht hw
  have hsmall: pc u u s t L₂:=fun i hi=>hw i (lt_of_lt_of_le hi (le_max_left _ _))
  have hp:=apw_two_dvd_parity s t (hsep₂ s t (by omega) (by omega) hsmall)
  have hlarge: pc u u s t (2*L+2):=fun i hi=>hw i (lt_of_lt_of_le hi (le_max_right _ _))
  have hh:=p5M hr s t L (by omega) (by omega) hp hlarge
  exact apw_residue_double m s t hp (hsep (s/2) (t/2) (by omega) (by omega) hh)
lemma rayResidueSeparated_one {α: Type*} (u: ℕ → α): pk u 1:=by
  exact ⟨0,0,fun s t _ _ _=>one_dvd _⟩
lemma p2e {α: Type*} {u: ℕ → α} {F: α → α → α} {N: ℕ}
    (hr: p11 u F N) (h₂: pk u 2) (k: ℕ) :
    pk u (2^k):=by
  induction k with
  | zero=>simpa using rayResidueSeparated_one u
  | succ k ih =>
    rw [pow_succ,Nat.mul_comm]
    exact rayResidueSeparated_double hr h₂ ih
lemma p5g (m: ℕ) (δ: ℤ) (hδ: δ ≠ 0) (hd: (m:ℤ) ∣ δ) :
    m ≤ δ.natAbs:=by
  obtain ⟨k,hk⟩:=hd
  have hk0: k ≠ 0:=by intro he; apply hδ; simp [hk,he]
  have habs: 1 ≤ k.natAbs:=by
    by_contra hn
    have hz: k.natAbs = 0:=by omega
    exact hk0 (by simpa using hz)
  rw [hk,Int.natAbs_mul]
  simpa using Nat.mul_le_mul_left m habs
lemma p4d {α: Type*} {u: ℕ → α} {F: α → α → α} {N: ℕ}
    (hu: p5 u) (hr: p11 u F N)
    (δ: ℤ) (hδ: δ ≠ 0)
    (hb: ∀ m: ℕ,Nonempty (ApwCyclicPhase u m) → (m:ℤ) ∣ δ) :
    ¬ pk u 2:=by
  intro h₂
  let k:=δ.natAbs+1
  have hsep:=p2e hr h₂ k
  have hd:=hb (2^k) (p2n u hu hsep)
  have hb':=p5g (2^k) δ hδ hd
  have hp:=pU 2 (by decide) k
  dsimp [k] at hp hb'
  omega
lemma p6o {α: Type*} {u: ℕ → α}
    (hu: p5 u) (s L N r: ℕ)
    (hc: ∀ t: ℕ,N ≤ t → pc u u s t L → t%2=r%2) :
    pk u 2:=by
  obtain ⟨D,hD⟩:=hu s L
  refine ⟨D+L,N,?_⟩
  intro a b ha hb hw
  obtain ⟨t,ht,ht',he⟩:=hD a
  let j:=t-a
  have hj: j ≤ D:=by dsimp [j]; omega
  have hj': a+j=t:=by dsimp [j]; omega
  have hmatch:=p1j hw j L (by omega)
  rw [hj'] at hmatch
  have hp:=hc t (by omega) he
  have hq:=hc (b+j) (by omega) (p2M he hmatch)
  refine ⟨(a:ℤ)/2-(b:ℤ)/2,?_⟩
  omega
lemma p2w {α: Type*} {u: ℕ → α}
    (hu: p5 u) (hn: ¬ pk u 2)
    (s L N r: ℕ): ∃ t: ℕ,N ≤ t ∧ t%2=r%2 ∧ pc u u s t L:=by
  by_contra h
  apply hn
  apply p6o hu s L N (r+1)
  intro t ht hw
  have hne: t%2 ≠ r%2:=fun he=>h ⟨t,ht,he,hw⟩
  omega
lemma p9m {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (hn: ¬ pk u 2) (hx: pl u x)
    (a: ℤ) (L N r: ℕ): ∃ t: ℕ,N ≤ t ∧ t%2=r%2 ∧
      ∀ i: ℕ,i < L → x (a+(i:ℤ)) = u (t+i):=by
  obtain ⟨s,hs⟩:=hx a L
  obtain ⟨t,ht,hp,hw⟩:=p2w hu hn s L N r
  exact ⟨t,ht,hp,fun i hi=>(hs i hi).trans (hw i hi)⟩
def p0q {α: Type*} (F: α → α → α) (x: ℤ → α): ℤ → α :=
  fun i=>F (x (2*i+1)) (x (2*i+2))
lemma p6G {α: Type*} {u: ℕ → α} {F: α → α → α} {N: ℕ}
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u F N) {x: ℤ → α} (hx: pl u x) :
    pl u (p0q F x):=by
  intro a L
  obtain ⟨t,ht,hp,hw⟩:=p9m hu hn hx (2*a+1) (2*L) (2*N+1) 1
  refine ⟨t/2,?_⟩
  intro i hi
  have h₁:=hw (2*i) (by omega)
  have h₂:=hw (2*i+1) (by omega)
  have ha: 2*a+1+((2*i:ℕ):ℤ) = 2*(a+(i:ℤ))+1:=by omega
  have hb: 2*a+1+((2*i+1:ℕ):ℤ) = 2*(a+(i:ℤ))+2:=by omega
  have hc: t+2*i = 2*(t/2+i)+1:=by omega
  have hd: t+(2*i+1) = 2*(t/2+i)+2:=by omega
  rw [ha,hc] at h₁
  rw [hb,hd] at h₂
  simp only [p0q,h₁,h₂]
  exact (hr (t/2+i) (by omega)).symm
lemma p2g {α: Type*} {u: ℕ → α} {g: α → α} {N: ℕ}
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u (fun a _=>g a) N) {x: ℤ → α} (hx: pl u x) :
    pl u (pL g 2 0 x):=by
  have hh:=p6G hu hn hr (pT hx (-1))
  have he: p0q (fun a _=>g a) (pN x (-1)) = pL g 2 0 x:=by
    funext i
    simp only [p0q,pN,pL,add_zero]
    congr 2 <;> ring
  rwa [he] at hh
lemma twoDecimate_one_legal {α: Type*} {u: ℕ → α} {g: α → α} {N: ℕ}
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u (fun a _=>g a) N) {x: ℤ → α} (hx: pl u x) :
    pl u (pL g 2 1 x) :=
  p6G hu hn hr hx
lemma p5q (u: ℕ → Bool)
    (hr: ∀ n,bit u n = bit u (2*n+1)+bit u (2*n+2)) :
    p11 u (fun a b=>a != b) 0:=by
  intro n _
  exact pZ u hr n
lemma p10 (u: ℕ → Bool)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    p11 (po u) (fun a _=> !a) 0:=by
  intro n _
  exact p4c u hr n
lemma p7o (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    ¬ pk (po u) 2:=by
  obtain ⟨δ,hδ,hb⟩:=p74 u c h h0 hg ha
  exact p4d (p1x u (p1J u c h h0 hg))
    (p10 u hr) δ hδ hb
/-! ## Packet 34: linear complexity and counting left-special rays -/
def p02 {α: Type*} (u: ℕ → α): Prop :=
  ∃ C: ℕ,∀ s L: ℕ,∃ t: ℕ,t ≤ C*(L+1) ∧ pc u u s t L
lemma apw_branch_power_cover (b L: ℕ) (hb: 2 ≤ b) :
    ∃ k: ℕ,L < b^k ∧ b^k ≤ b*(L+1):=by
  have hex: ∃ k: ℕ,L < b^k:= ⟨L,by have hh:=pU b hb L; omega⟩
  let k:=Nat.find hex
  have hk: L < b^k:=Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  by_cases hz: k = 0
  · rw [hz,pow_zero]
    have hh:=Nat.mul_le_mul_left b (show 1 ≤ L+1 by omega)
    omega
  · have hprev: b^(k-1) ≤ L:=by
      by_contra hn
      have hh: L < b^(k-1):=by omega
      have hmin: k ≤ k-1:=Nat.find_min' hex hh
      omega
    have he: k = (k-1)+1:=by omega
    calc
      b^k = b^(k-1)*b:=by conv_lhs=>rw [he,pow_succ]
      _ ≤ L*b:=Nat.mul_le_mul_right b hprev
      _ ≤ b*(L+1):=by rw [Nat.mul_comm L b,Nat.mul_succ]; omega
lemma p4t {b: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic 1 b 0 g) (k j l r: ℕ) (hr: r < b^k)
    (he: g j = g l): g (b^k*j+r) = g (b^k*l+r):=by
  by_cases hi: r+1 < b^k
  · exact p1c hg k j l r hi
  · have hp: r+1 = b^k:=by omega
    have h₁: b^k*j+r = b^k*(j+1)-1:=by rw [Nat.mul_succ]; omega
    have h₂: b^k*l+r = b^k*(l+1)-1:=by rw [Nat.mul_succ]; omega
    rw [h₁,h₂,p0a hg k j,
      p0a hg k l,he]
lemma p7W {b: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic 1 b 0 g) (k j l r L: ℕ) (hr: r < b^k)
    (hL: L < b^k) (he: g j = g l) :
    pc g g (b^k*j+r) (b^k*l+r) L:=by
  intro i hi
  by_cases ht: r+i < b^k
  · have hh:=p4t hg k j l (r+i) ht he
    simpa only [Nat.add_assoc] using hh
  · let d:=r+i-b^k
    have hd: d+1 < b^k:=by dsimp [d]; omega
    have h₁: b^k*j+r+i = b^k*(j+1)+d:=by rw [Nat.mul_succ]; dsimp [d]; omega
    have h₂: b^k*l+r+i = b^k*(l+1)+d:=by rw [Nat.mul_succ]; dsimp [d]; omega
    rw [h₁,h₂]
    exact p1c hg k (j+1) (l+1) d hd
theorem p7p {b: ℕ} {g: ℕ → ℕ}
    (hg: GapArithmetic 1 b 0 g): p02 g:=by
  refine ⟨b*b,?_⟩
  intro s L
  obtain ⟨k,hL,hP⟩:=apw_branch_power_cover b L hg.b_ge
  let P:=b^k
  let j:=s/P
  let r:=s%P
  have hpos: 0 < P:=by change 0 < b^k; omega
  have hr: r < P:=Nat.mod_lt s hpos
  have hs: s = P*j+r:=by dsimp [j,r]; have hh:=Nat.mod_add_div s P; omega
  obtain ⟨l,hl,he⟩:=p2W hg j
  have ht: P*l+r ≤ P*b:=by
    have hm:=Nat.mul_le_mul_left P (show l+1 ≤ b by omega)
    rw [Nat.mul_succ] at hm
    omega
  have hb: P*b ≤ (b*b)*(L+1):=by
    have hh:=Nat.mul_le_mul_right b hP
    change P*b ≤ (b*(L+1))*b at hh
    calc
      P*b ≤ (b*(L+1))*b:=hh
      _ = (b*b)*(L+1):=by ring
  refine ⟨P*l+r,le_trans ht hb,?_⟩
  rw [hs]
  exact p7W hg k j l r L hr hL he
lemma rayGap_linearCover_transfer (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    (M: ℕ) (hM: ∀ j,pC u c h j ≤ M)
    (hg: p02 (pC u c h)): p02 u:=by
  obtain ⟨C,hC⟩:=hg
  refine ⟨2*(M+1)*C+M,?_⟩
  intro s L
  obtain ⟨j,hj,hj'⟩:=p67 u c h h0 s
  let d:=s-p7 u c h j
  have hs: s = p7 u c h j+d:=by dsimp [d]; omega
  have hstep:=py u c h j
  have hd: d < 1+pC u c h j:=by dsimp [d]; omega
  have hdM: d ≤ M:=by have hh:=hM j; omega
  obtain ⟨l,hl,hw⟩:=hC j (L+1)
  have hq:=p7z u c h M hM 0 l
  rw [Nat.zero_add,p4S] at hq
  have hl': l ≤ 2*C*(L+1):=by
    calc
      l ≤ C*(L+1+1):=hl
      _ ≤ C*(2*(L+1)):=Nat.mul_le_mul_left C (by omega)
      _ = 2*C*(L+1):=by ring
  have hm:=Nat.mul_le_mul_left (M+1) hl'
  have hbase: (M+1)*(2*C*(L+1)) = (2*(M+1)*C)*(L+1):=by ring
  rw [hbase] at hm
  have hM': M ≤ M*(L+1):=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (show 1 ≤ L+1 by omega)
  refine ⟨p7 u c h l+d,?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · rw [hs]
    exact p3x u c h h0 j l d L hd hw
theorem p87 (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)): p02 u:=by
  obtain ⟨M,hM⟩:=p8W hg rfl rfl
  exact rayGap_linearCover_transfer u c h h0 M hM (p7p hg)
lemma p41 (u: ℕ → Bool) (hu: p02 u) :
    p02 (po u):=by
  obtain ⟨C,hC⟩:=hu
  refine ⟨2*C,?_⟩
  intro s L
  obtain ⟨t,ht,hw⟩:=hC s (L+1)
  refine ⟨t,?_,?_⟩
  · calc
      t ≤ C*(L+1+1):=ht
      _ ≤ C*(2*(L+1)):=Nat.mul_le_mul_left C (by omega)
      _ = 2*C*(L+1):=by ring
  · intro i hi
    have h₁:=hw i (by omega)
    have h₂:=hw (i+1) (by omega)
    change (u (s+i) != u (s+i+1)) = (u (t+i) != u (t+i+1))
    rw [show s+i+1 = s+(i+1) by omega,show t+i+1 = t+(i+1) by omega,h₁,h₂]
def p0x (u: ℕ → Bool) (n: ℕ) :=
  {w: Fin n → Bool // ∃ s: ℕ,∀ i: Fin n,w i = u (s+i.val)}
noncomputable instance apwRayFactorFintype (u: ℕ → Bool) (n: ℕ) :
    Fintype (p0x u n):=by
  classical
  unfold p0x
  exact Fintype.ofFinite _
def p3H (u: ℕ → Bool) (n s: ℕ): p0x u n :=
  ⟨fun i=>u (s+i.val),⟨s,fun _=>rfl⟩⟩
lemma rayFactorAt_eq_of_agree (u: ℕ → Bool) (n s t: ℕ)
    (h: pc u u s t n): p3H u n s = p3H u n t:=by
  apply Subtype.ext
  funext i
  exact h i.val i.isLt
lemma rayFactorAt_surjective (u: ℕ → Bool) (n: ℕ) :
    Function.Surjective (p3H u n):=by
  intro w
  obtain ⟨s,hs⟩:=w.property
  refine ⟨s,?_⟩
  apply Subtype.ext
  funext i
  exact (hs i).symm
def p05 (u: ℕ → Bool) (n: ℕ): ℕ:=Fintype.card (p0x u n)
lemma p5P (u: ℕ → Bool) (hu: p02 u) :
    ∃ C: ℕ,∀ n: ℕ,p05 u n ≤ C*(n+1):=by
  obtain ⟨D,hD⟩:=hu
  refine ⟨D+1,?_⟩
  intro n
  let f: Fin (D*(n+1)+1) → p0x u n:=fun i=>p3H u n i.val
  have hf: Function.Surjective f:=by
    intro w
    obtain ⟨s,hs⟩:=rayFactorAt_surjective u n w
    obtain ⟨t,ht,he⟩:=hD s n
    refine ⟨⟨t,by omega⟩,?_⟩
    exact (rayFactorAt_eq_of_agree u n s t he).symm.trans hs
  have hc:=Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin] at hc
  unfold p05
  rw [Nat.add_mul,one_mul]
  omega
def p16 (u: ℕ → Bool) (n: ℕ) (w: p0x u (n+1)): p0x u n :=
  ⟨fun i=>w.val i.succ,by
    obtain ⟨s,hs⟩:=w.property
    refine ⟨s+1,?_⟩
    intro i
    have hh:=hs i.succ
    simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1 i.val] using hh⟩
lemma p6U (u: ℕ → Bool) (hu: p5 u) (n: ℕ) :
    Function.Surjective (p16 u n):=by
  intro w
  obtain ⟨s,hs⟩:=w.property
  obtain ⟨D,hD⟩:=hu s n
  obtain ⟨t,ht,_,he⟩:=hD 1
  refine ⟨p3H u (n+1) (t-1),?_⟩
  apply Subtype.ext
  funext i
  change u (t-1+i.succ.val) = w.val i
  have hh: t-1+i.succ.val = t+i.val:=by simp only [Fin.val_succ]; omega
  rw [hh,hs i]
  exact (he i.val i.isLt).symm
lemma rayFactorTail_base (u: ℕ → Bool) (hu: p5 u) (n: ℕ) :
    ∃ f: p0x u n → p0x u (n+1),∀ w,p16 u n (f w) = w:=by
  classical
  exact ⟨fun w=>Classical.choose (p6U u hu n w),
    fun w=>Classical.choose_spec (p6U u hu n w)⟩
def p6l (u: ℕ → Bool) (x: ℤ → Bool) (hx: pl u x)
    (a: ℤ) (n: ℕ): p0x u n :=
  ⟨fun i=>x (a+(i.val:ℤ)),by
    obtain ⟨s,hs⟩:=hx a n
    exact ⟨s,fun i=>hs i.val i.isLt⟩⟩
lemma rayFactorTail_ofTwo (u: ℕ → Bool) (x: ℤ → Bool) (hx: pl u x) (n: ℕ) :
    p16 u n (p6l u x hx (-1) (n+1)) = p6l u x hx 0 n:=by
  apply Subtype.ext
  funext i
  change x (-1+(i.succ.val:ℤ)) = x (0+(i.val:ℤ))
  congr 1
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
  omega
def p1W (u v: ℕ → Bool): Prop :=
  ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧
    (∀ i: ℕ,x (i:ℤ) = v i ∧ y (i:ℤ) = v i) ∧ x (-1) ≠ y (-1)
lemma p8A (u v: ℕ → Bool) (hv: p1W u v) (n: ℕ) :
    ∃ w: p0x u n,(∀ i: Fin n,w.val i = v i.val) ∧
      ∃ a b: p0x u (n+1),a ≠ b ∧ p16 u n a = w ∧ p16 u n b = w:=by
  obtain ⟨x,y,hx,hy,he,hne⟩:=hv
  let w:=p6l u x hx 0 n
  let a:=p6l u x hx (-1) (n+1)
  let b:=p6l u y hy (-1) (n+1)
  refine ⟨w,?_,a,b,?_,rayFactorTail_ofTwo u x hx n,?_⟩
  · intro i
    change x (0+(i.val:ℤ)) = v i.val
    simpa only [zero_add] using (he i.val).1
  · intro hab
    have hh:=congrArg (fun z: p0x u (n+1)=>z.val (0: Fin (n+1))) hab
    change x (-1+((0:Fin (n+1)).val:ℤ)) = y (-1+((0:Fin (n+1)).val:ℤ)) at hh
    apply hne
    simpa using hh
  · rw [rayFactorTail_ofTwo u y hy n]
    apply Subtype.ext
    funext i
    change y (0+(i.val:ℤ)) = x (0+(i.val:ℤ))
    simpa only [zero_add] using (he i.val).2.trans (he i.val).1.symm
lemma rayFactorCount_branching (u: ℕ → Bool) (hu: p5 u)
    (n K: ℕ) (w: Fin K → p0x u n) (hw: Function.Injective w)
    (hb: ∀ i,∃ a b: p0x u (n+1),a ≠ b ∧
      p16 u n a = w i ∧ p16 u n b = w i) :
    p05 u n + K ≤ p05 u (n+1):=by
  classical
  obtain ⟨f,hf⟩:=rayFactorTail_base u hu n
  have hex: ∀ i,∃ a: p0x u (n+1),p16 u n a = w i ∧ a ≠ f (w i):=by
    intro i
    obtain ⟨a,b,hab,ha,hb'⟩:=hb i
    by_cases he: a = f (w i)
    · exact ⟨b,hb',fun hh=>hab (he.trans hh.symm)⟩
    · exact ⟨a,ha,he⟩
  let g: Fin K → p0x u (n+1):=fun i=>Classical.choose (hex i)
  have hg: ∀ i,p16 u n (g i) = w i ∧ g i ≠ f (w i) :=
    fun i=>Classical.choose_spec (hex i)
  let F: p0x u n ⊕ Fin K → p0x u (n+1):=Sum.elim f g
  have hF: Function.Injective F:=by
    intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change f a = f b at he
        have hh:=congrArg (p16 u n) he
        rw [hf a,hf b] at hh
        rw [hh]
      | inr b =>
        change f a = g b at he
        have hh:=congrArg (p16 u n) he
        rw [hf a,(hg b).1] at hh
        exact False.elim ((hg b).2 (he.symm.trans (congrArg f hh)))
    | inr a =>
      cases b with
      | inl b =>
        change g a = f b at he
        have hh:=congrArg (p16 u n) he
        rw [(hg a).1,hf b] at hh
        exact False.elim ((hg a).2 (he.trans (congrArg f hh.symm)))
      | inr b =>
        change g a = g b at he
        have hh:=congrArg (p16 u n) he
        rw [(hg a).1,(hg b).1] at hh
        rw [hw hh]
  have hc:=Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_sum,Fintype.card_fin,p05] using hc
lemma p1w {ι: Type*} [Fintype ι] (f: ι → ℕ) :
    ∃ N: ℕ,∀ i,f i ≤ N:=by
  classical
  refine ⟨Finset.univ.sup f,?_⟩
  intro i
  exact Finset.le_sup (f:=f) (Finset.mem_univ i)
lemma apw_distinct_rays_separated (K: ℕ) (v: Fin K → ℕ → Bool)
    (hv: Function.Injective v) :
    ∃ N: ℕ,∀ n: ℕ,N ≤ n → ∀ i j: Fin K,i ≠ j →
      ∃ k: ℕ,k < n ∧ v i k ≠ v j k:=by
  classical
  have hex: ∀ a: Fin K × Fin K,a.1 ≠ a.2 → ∃ k: ℕ,v a.1 k ≠ v a.2 k:=by
    intro a ha
    by_contra hn
    apply ha
    apply hv
    funext k
    by_contra hk
    exact hn ⟨k,hk⟩
  let f: Fin K × Fin K → ℕ:=fun a=>if h: a.1 ≠ a.2 then Classical.choose (hex a h)+1 else 0
  obtain ⟨N,hN⟩:=p1w f
  refine ⟨N,?_⟩
  intro n hn i j hij
  have hh:=hN (i,j)
  change (if h: i ≠ j then Classical.choose (hex (i,j) h)+1 else 0) ≤ N at hh
  rw [dif_pos hij] at hh
  exact ⟨Classical.choose (hex (i,j) hij),by omega,Classical.choose_spec (hex (i,j) hij)⟩
lemma p3U (u: ℕ → Bool) (hu: p5 u)
    (K: ℕ) (v: Fin K → ℕ → Bool) (hv: Function.Injective v)
    (hs: ∀ i,p1W u (v i)) :
    ∃ N: ℕ,∀ n: ℕ,N ≤ n → p05 u n + K ≤ p05 u (n+1):=by
  classical
  obtain ⟨N,hN⟩:=apw_distinct_rays_separated K v hv
  refine ⟨N,?_⟩
  intro n hn
  let w: Fin K → p0x u n:=fun i=>Classical.choose (p8A u (v i) (hs i) n)
  have hw: ∀ i,(∀ j: Fin n,(w i).val j = v i j.val) ∧
      ∃ a b: p0x u (n+1),a ≠ b ∧ p16 u n a = w i ∧ p16 u n b = w i :=
    fun i=>Classical.choose_spec (p8A u (v i) (hs i) n)
  apply rayFactorCount_branching u hu n K w ?_ (fun i=>(hw i).2)
  intro i j he
  by_contra hij
  obtain ⟨k,hk,hne⟩:=hN n hn i j hij
  have hh:=congrArg (fun z: p0x u n=>z.val ⟨k,hk⟩) he
  rw [(hw i).1 ⟨k,hk⟩,(hw j).1 ⟨k,hk⟩] at hh
  exact hne hh
lemma p8Z (u: ℕ → Bool) (N K: ℕ)
    (h: ∀ n: ℕ,N ≤ n → p05 u n + K ≤ p05 u (n+1))
    (m: ℕ): p05 u N + m*K ≤ p05 u (N+m):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    have hh:=h (N+m) (by omega)
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at *
    omega
theorem p53 (u: ℕ → Bool) (hu: p5 u)
    (hc: p02 u): ∃ C: ℕ,∀ K: ℕ,∀ v: Fin K → ℕ → Bool,
      Function.Injective v → (∀ i,p1W u (v i)) → K ≤ C:=by
  obtain ⟨C,hC⟩:=p5P u hc
  refine ⟨C,?_⟩
  intro K v hv hs
  obtain ⟨N,hN⟩:=p3U u hu K v hv hs
  by_contra hn
  let m:=C*(N+1)+1
  have hl:=p8Z u N K hN m
  have hh:=hC (N+m)
  have hm:=Nat.mul_le_mul_left m (show C+1 ≤ K by omega)
  have he: C*(N+m+1) = C*(N+1)+m*C:=by ring
  rw [he] at hh
  rw [Nat.mul_add,Nat.mul_one] at hm
  dsimp [m] at *
  omega
lemma p9F (u: ℕ → Bool) (x y: ℤ → Bool)
    (hx: pl u x) (hy: pl u y) (h: ∀ i: ℤ,0 ≤ i → x i = y i)
    (hne: x (-1) ≠ y (-1)): p1W u (fun i=>x (i:ℤ)):=by
  exact ⟨x,y,hx,hy,fun i=> ⟨rfl,(h (i:ℤ) (by omega)).symm⟩,hne⟩
lemma p2k {α: Type*} {x y: ℤ → α}
    (h: pE x y) (hne: x ≠ y) :
    ∃ d: ℤ,x d ≠ y d ∧ ∀ i: ℤ,d < i → x i = y i:=by
  classical
  obtain ⟨B,hB⟩:=h
  have hex: ∃ k: ℕ,x (B-(k:ℤ)) ≠ y (B-(k:ℤ)):=by
    have hw: ∃ i: ℤ,x i ≠ y i:=by
      by_contra hn
      apply hne
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩:=hw
    have hib: i < B:=by by_contra hn; exact hi (hB i (by omega))
    refine ⟨(B-i).toNat,?_⟩
    have he: B-((B-i).toNat:ℤ) = i:=by omega
    rwa [he]
  let k:=Nat.find hex
  refine ⟨B-(k:ℤ),Nat.find_spec hex,?_⟩
  intro i hi
  by_cases hib: B ≤ i
  · exact hB i hib
  · by_contra hh
    have he: B-((B-i).toNat:ℤ) = i:=by omega
    have hbad: x (B-((B-i).toNat:ℤ)) ≠ y (B-((B-i).toNat:ℤ)):=by rwa [he]
    have hmin: k ≤ (B-i).toNat:=Nat.find_min' hex hbad
    omega
lemma p7H {u: ℕ → Bool} {x y: ℤ → Bool}
    (hx: pl u x) (hy: pl u y) (h: pE x y) (hne: x ≠ y) :
    ∃ d: ℤ,p1W u (fun i: ℕ=>x (d+(i:ℤ))):=by
  obtain ⟨d,hd,hd'⟩:=p2k h hne
  refine ⟨d+1,?_⟩
  apply p9F u (pN x (d+1)) (pN y (d+1))
    (pT hx _) (pT hy _)
  · intro i hi
    exact hd' (d+1+i) (by omega)
  · change x (d+1+(-1)) ≠ y (d+1+(-1))
    rw [show d+1+(-1)=d by omega]
    exact hd
lemma apw_odd_inverse_dyadic (d: ℕ) (hd: d % 2 = 1) (k: ℕ) :
    ∃ c q: ℕ,d*c = 1+2^k*q:=by
  induction k with
  | zero =>
    refine ⟨1,d-1,?_⟩
    simp only [pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ k ih =>
    obtain ⟨c,q,hq⟩:=ih
    by_cases he: q%2=0
    · refine ⟨c,q/2,?_⟩
      have hh: q=2*(q/2):=by omega
      calc
        d*c = 1+2^k*q:=hq
        _ = 1+2^k*(2*(q/2)):=congrArg (fun z: ℕ=>1+2^k*z) hh
        _ = 1+2^(k+1)*(q/2):=by rw [pow_succ]; ring
    · refine ⟨c+2^k,(q+d)/2,?_⟩
      have hh: q+d=2*((q+d)/2):=by omega
      calc
        d*(c+2^k) = d*c+2^k*d:=by ring
        _ = 1+2^k*(q+d):=by rw [hq]; ring
        _ = 1+2^k*(2*((q+d)/2)):=congrArg (fun z: ℕ=>1+2^k*z) hh
        _ = 1+2^(k+1)*((q+d)/2):=by rw [pow_succ]; ring
lemma apw_odd_inverse_zmod (d: ℕ) (hd: d%2=1) (k: ℕ) :
    ∃ c: ℕ,(c: ZMod (2^k)) * (d: ZMod (2^k)) = 1:=by
  obtain ⟨c,q,hq⟩:=apw_odd_inverse_dyadic d hd k
  refine ⟨c,?_⟩
  have hz: ((2^k:ℕ):ZMod (2^k)) = 0:=by simp
  have hh:=congrArg (fun n: ℕ=>(n: ZMod (2^k))) hq
  have hh': (d:ZMod (2^k))*(c:ZMod (2^k)) =
      1+((2^k:ℕ):ZMod (2^k))*(q:ZMod (2^k)):=by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hh
  rw [hz,zero_mul,add_zero,mul_comm] at hh'
  exact hh'
lemma apw_zmod_nat_representative (m: ℕ) [NeZero m] (r: ZMod m) :
    ∃ n: ℕ,(n: ZMod m) = r:=by
  exact ⟨r.val,by first | exact ZMod.natCast_zmod_val r | exact?⟩
lemma apw_dyadic_translation_full (k d: ℕ) (hd: d%2=1)
    (R: ZMod (2^k) → Prop) (h0: ∃ r,R r)
    (hstep: ∀ r,R r → R (r+(d:ZMod (2^k)))): ∀ r,R r:=by
  letI: NeZero (2^k: ℕ):= ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨r₀,hr₀⟩:=h0
  have hmul: ∀ n: ℕ,∀ r,R r → R (r+(n:ZMod (2^k))*(d:ZMod (2^k))):=by
    intro n
    induction n with
    | zero=>intro r hr; simpa using hr
    | succ n ih =>
      intro r hr
      have hh:=hstep _ (ih r hr)
      convert hh using 1 <;> push_cast <;> ring
  obtain ⟨c,hc⟩:=apw_odd_inverse_zmod d hd k
  have hone: ∀ r,R r → R (r+1):=by
    intro r hr
    simpa only [hc] using hmul c r hr
  have hall: ∀ n: ℕ,R (r₀+(n:ZMod (2^k))):=by
    intro n
    induction n with
    | zero=>simpa using hr₀
    | succ n ih =>
      have hh:=hone _ ih
      convert hh using 1 <;> push_cast <;> ring
  intro r
  obtain ⟨n,hn⟩:=apw_zmod_nat_representative (2^k) (r-r₀)
  have hh:=hall n
  rw [hn] at hh
  convert hh using 1 <;> ring
theorem rayWindow_occurs_all_dyadic {α: Type*} {u: ℕ → α}
    (hu: p5 u) (hn: ¬ pk u 2)
    (s L N k: ℕ) (r: ZMod (2^k)) :
    ∃ t: ℕ,N ≤ t ∧ (t: ZMod (2^k)) = r ∧ pc u u s t L:=by
  classical
  letI: NeZero (2^k: ℕ):= ⟨pow_ne_zero _ (by decide)⟩
  let R: ZMod (2^k) → Prop:=fun z=> ∃ t: ℕ,
    N ≤ t ∧ (t: ZMod (2^k)) = z ∧ pc u u s t L
  obtain ⟨D,hD⟩:=hu s L
  obtain ⟨t,ht,_,hw⟩:=hD N
  have hR: ∃ z,R z:= ⟨(t:ZMod (2^k)),t,ht,rfl,hw⟩
  let f: ZMod (2^k) → ℕ:=fun z=>if hz: R z then Classical.choose hz else 0
  obtain ⟨B,hB⟩:=p1w f
  obtain ⟨d,_,hd,hshift⟩:=p2w hu hn 0 (B+L) 0 1
  have hd': d%2=1:=by omega
  apply apw_dyadic_translation_full k d hd' R hR ?_ r
  intro z hz
  let a:=Classical.choose hz
  obtain ⟨ha,ha',haW⟩:=Classical.choose_spec hz
  have haB: a ≤ B:=by
    have hh:=hB z
    change (if h: R z then Classical.choose h else 0) ≤ B at hh
    rw [dif_pos hz] at hh
    exact hh
  refine ⟨a+d,by omega,?_,?_⟩
  · change (a:ZMod (2^k)) = z at ha'
    change ((a+d:ℕ):ZMod (2^k)) = z+(d:ZMod (2^k))
    push_cast
    rw [ha']
  · intro i hi
    have hh:=hshift (a+i) (by omega)
    change u (0+(a+i)) = u (d+(a+i)) at hh
    rw [Nat.zero_add] at hh
    have he: d+(a+i) = a+d+i:=by omega
    rw [he] at hh
    exact (haW i hi).trans hh
lemma p92 {α: Type*} {u: ℕ → α}
    (hu: p5 u) (hn: ¬ pk u 2) (s L k: ℕ) :
    ∃ B: ℕ,∀ r: ZMod (2^k),∃ t: ℕ,
      t ≤ B ∧ (t:ZMod (2^k))=r ∧ pc u u s t L:=by
  classical
  letI: NeZero (2^k: ℕ):= ⟨pow_ne_zero _ (by decide)⟩
  have h: ∀ r: ZMod (2^k),∃ t: ℕ,0 ≤ t ∧
      (t:ZMod (2^k))=r ∧ pc u u s t L :=
    fun r=>rayWindow_occurs_all_dyadic hu hn s L 0 k r
  let f:=fun r: ZMod (2^k)=>Classical.choose (h r)
  obtain ⟨B,hB⟩:=p1w f
  exact ⟨B,fun r=> ⟨f r,hB r,(Classical.choose_spec (h r)).2⟩⟩
lemma rayLegal_window_all_dyadic {α: Type*} {u: ℕ → α} {x y: ℤ → α}
    (hu: p5 u) (hn: ¬ pk u 2)
    (hx: pl u x) (hy: pl u y) (a A: ℤ) (L k: ℕ)
    (r: ZMod (2^k)): ∃ b: ℤ,A ≤ b ∧ (b:ZMod (2^k))=r ∧
      p1d x y a b L:=by
  obtain ⟨s,hs⟩:=hx a L
  obtain ⟨B,hB⟩:=p92 hu hn s L k
  obtain ⟨D,hD⟩:=p4R hu hy 0 (B+L)
  obtain ⟨t,ht,hw⟩:=hD A
  obtain ⟨v,hv,hres,hvW⟩:=hB (r-((A+(t:ℤ)):ZMod (2^k)))
  refine ⟨A+(t:ℤ)+(v:ℤ),by omega,?_,?_⟩
  · have hvcast: ((v:ℤ):ZMod (2^k)) = r-((A+(t:ℤ)):ZMod (2^k)):=by
      simpa using hres
    rw [Int.cast_add,hvcast]
    simp only [Int.cast_add] <;> ring
  · intro i hi
    have hh:=hw (v+i) (by omega)
    have he: A+(t:ℤ)+((v+i:ℕ):ℤ) = A+(t:ℤ)+(v:ℤ)+(i:ℤ):=by omega
    rw [he,Nat.zero_add] at hh
    exact (hs i hi).trans ((hvW i hi).trans hh.symm)
lemma apw_zmod_eq_dvd (m: ℕ) (a b: ℤ)
    (h: (a:ZMod m) = (b:ZMod m)): (m:ℤ) ∣ a-b:=by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mp
  rw [Int.cast_sub,h,sub_self]
lemma p76 {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (hn: ¬ pk u 2)
    (hx: pl u x) (k: ℕ) (r δ: ℤ)
    (h: ∀ n: ℕ,x ((2:ℤ)^k*(n:ℤ)+r) = x ((2:ℤ)^k*(n:ℤ)+r+δ)) :
    ∀ i: ℤ,x i = x (i+δ):=by
  intro i
  let a:=min i (i+δ)
  let v:=(i-a).toNat
  let w:=(i+δ-a).toNat
  have hva: a+(v:ℤ)=i:=by dsimp [a,v]; have hh:=min_le_left i (i+δ); omega
  have hwa: a+(w:ℤ)=i+δ:=by dsimp [a,w]; have hh:=min_le_right i (i+δ); omega
  obtain ⟨b,hb,hres,hw⟩:=rayLegal_window_all_dyadic hu hn hx hx a (r-(v:ℤ))
    (v+w+1) k ((r-(v:ℤ)):ZMod (2^k))
  have hres': (b:ZMod (2^k)) = ((r-(v:ℤ)):ZMod (2^k)):=by
    simpa only [Int.cast_sub] using hres
  have hd:=apw_zmod_eq_dvd (2^k) b (r-(v:ℤ)) (by
    simpa only [Int.cast_sub] using hres')
  obtain ⟨j,hj⟩:=hd
  have hp: 0 < (2:ℤ)^k:=by positivity
  have hj': b+(v:ℤ) = (2:ℤ)^k*j+r:=by push_cast at hj; linarith
  have hj0: 0 ≤ j:=by
    by_contra hneg
    have hh:=mul_neg_of_pos_of_neg hp (show j<0 by omega)
    linarith
  have hcast: (j.toNat:ℤ)=j:=by omega
  have he:=h j.toNat
  rw [hcast,← hj'] at he
  have he': b+(v:ℤ)+δ=b+(w:ℤ):=by omega
  rw [he'] at he
  have hvw:=hw v (by omega)
  have hww:=hw w (by omega)
  rw [hva] at hvw
  rw [hwa] at hww
  exact hvw.trans (he.trans hww.symm)
lemma p77 {α: Type*} {u: ℕ → α} {x: ℤ → α}
    (hu: p5 u) (ha: ¬ p0 u)
    (hx: pl u x) (d: ℤ) (hd: d ≠ 0)
    (h: ∀ i: ℤ,x i = x (i+d)): False:=by
  let p:=d.natAbs
  have hp: 0 < p:=by
    dsimp [p]
    rcases p0Y d with he | he <;> omega
  apply p5l hu ha hx p hp 0
  intro i _
  rcases p0Y d with he | he
  · have he': d=(p:ℤ):=he
    simpa only [he'] using (h i).symm
  · have he': d= -(p:ℤ):=he
    have hh:=h (i+(p:ℤ))
    rw [he',show i+(p:ℤ)+(-(p:ℤ))=i by ring] at hh
    exact hh
def p0u {α: Type*} (g: α → α): ℕ → α → α
  | 0=>id
  | k+1=>g ∘ p0u g k
lemma p3m {α: Type*} (g: α → α) (hg: Function.Injective g)
    (k: ℕ): Function.Injective (p0u g k):=by
  induction k with
  | zero=>exact fun _ _ h=>h
  | succ k ih=>exact fun _ _ h=>ih (hg h)
lemma p1k {α: Type*} {u: ℕ → α} {g: α → α}
    (hzero: ∀ x: ℤ → α,pl u x → pl u (pL g 2 0 x))
    {x: ℤ → α} (hx: pl u x) (k: ℕ) (r: ℤ) :
    pl u (pL (p0u g k) ((2:ℤ)^k) r x):=by
  have hzero': ∀ k: ℕ,∀ y: ℤ → α,pl u y →
      pl u (pL (p0u g k) ((2:ℤ)^k) 0 y):=by
    intro k
    induction k with
    | zero =>
      intro y hy
      have he: pL (p0u g 0) ((2:ℤ)^0) 0 y = y:=by
        funext i; simp [pL,p0u]
      rwa [he]
    | succ k ih =>
      intro y hy
      have hh:=hzero _ (ih y hy)
      rw [twoDecimate_comp] at hh
      simpa only [p0u,pow_succ,mul_zero,zero_add] using hh
  have hh:=hzero' k (pN x r) (pT hx r)
  have he: pL (p0u g k) ((2:ℤ)^k) 0 (pN x r) =
      pL (p0u g k) ((2:ℤ)^k) r x:=by
    funext i
    simp only [pL,pN,add_zero]
    rw [add_comm r]
  rwa [he] at hh
lemma p4M (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (x: ℤ → Bool) (hx: pl u x) (g: Bool → Bool) (hg: Function.Injective g)
    (k: ℕ) (r s a b: ℤ) (hres: ¬ (2:ℤ)^k ∣ r-s) :
    (fun i: ℕ=>pL (p0u g k) ((2:ℤ)^k) r x (a+(i:ℤ))) ≠
      (fun i: ℕ=>pL (p0u g k) ((2:ℤ)^k) s x (b+(i:ℤ))):=by
  intro he
  let p:=(2:ℤ)^k
  let R:=p*a+r
  let δ:=p*b+s-R
  have hδ: δ ≠ 0:=by
    intro hd
    apply hres
    refine ⟨b-a,?_⟩
    dsimp [δ,R,p] at hd ⊢
    linarith [show (2:ℤ)^k*(b-a)=(2:ℤ)^k*b-(2:ℤ)^k*a by ring]
  have hp: ∀ n: ℕ,x ((2:ℤ)^k*(n:ℤ)+R) = x ((2:ℤ)^k*(n:ℤ)+R+δ):=by
    intro n
    have hh:=congrFun he n
    change p0u g k (x (p*(a+(n:ℤ))+r)) =
      p0u g k (x (p*(b+(n:ℤ))+s)) at hh
    have hh':=p3m g hg k hh
    have h₁: p*(a+(n:ℤ))+r = (2:ℤ)^k*(n:ℤ)+R:=by dsimp [R,p]; ring
    have h₂: p*(b+(n:ℤ))+s = (2:ℤ)^k*(n:ℤ)+R+δ:=by dsimp [R,δ,p]; ring
    rwa [h₁,h₂] at hh'
  exact p77 hu ha hx δ hδ
    (p76 hu hn hx k R δ hp)
lemma p5I (K: ℕ) (d: Fin K → ℤ) (hd: Function.Injective d) :
    ∃ k: ℕ,∀ i j: Fin K,i ≠ j → ¬ (2:ℤ)^k ∣ d i-d j:=by
  classical
  obtain ⟨B,hB⟩:=p1w (fun a: Fin K × Fin K=>(d a.1-d a.2).natAbs)
  refine ⟨B,?_⟩
  intro i j hij hdiv
  have hne: d i-d j ≠ 0:=by intro he; exact hij (hd (sub_eq_zero.mp he))
  have hdiv': ((2^B:ℕ):ℤ) ∣ d i-d j:=by push_cast; exact hdiv
  have hh:=p5g (2^B) (d i-d j) hne hdiv'
  have hp:=pU 2 (by decide) B
  have hb:=hB (i,j)
  change (d i-d j).natAbs ≤ B at hb
  omega
theorem p7m (u: ℕ → Bool)
    (hu: p5 u) (hc: p02 u)
    (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (g: Bool → Bool) (hg: Function.Injective g)
    (hz: ∀ x: ℤ → Bool,pl u x → pl u (pL g 2 0 x)) :
    ∃ C: ℕ,∀ x y: ℤ → Bool,pl u x → pl u y → pE x y →
      ∀ K: ℕ,∀ d: Fin K → ℤ,Function.Injective d →
        (∀ i,x (d i) ≠ y (d i)) → K ≤ C:=by
  classical
  obtain ⟨C,hC⟩:=p53 u hu hc
  refine ⟨C,?_⟩
  intro x y hx hy hxy K d hd hdis
  obtain ⟨k,hk⟩:=p5I K d hd
  let p:=(2:ℤ)^k
  let X:=fun i: Fin K=>pL (p0u g k) p (d i) x
  let Y:=fun i: Fin K=>pL (p0u g k) p (d i) y
  have hX: ∀ i,pl u (X i):=fun i=>p1k hz hx k (d i)
  have hY: ∀ i,pl u (Y i):=fun i=>p1k hz hy k (d i)
  have hR: ∀ i,pE (X i) (Y i):=fun i =>
    p7G _ p (d i) (by dsimp [p]; positivity) hxy
  have hne: ∀ i,X i ≠ Y i:=by
    intro i he
    have hh:=congrFun he 0
    change p0u g k (x (p*0+d i)) = p0u g k (y (p*0+d i)) at hh
    simp only [mul_zero,zero_add] at hh
    exact hdis i (p3m g hg k hh)
  have hex: ∀ i: Fin K,∃ a: ℤ,p1W u (fun n: ℕ=>X i (a+(n:ℤ))) :=
    fun i=>p7H (hX i) (hY i) (hR i) (hne i)
  let a:=fun i: Fin K=>Classical.choose (hex i)
  let v:=fun i: Fin K=>fun n: ℕ=>X i (a i+(n:ℤ))
  apply hC K v ?_ (fun i=>Classical.choose_spec (hex i))
  intro i j he
  by_contra hij
  exact p4M u hu ha hn x hx g hg k (d i) (d j) (a i) (a j)
    (hk i j hij) he
lemma p4N {α: Type*} {x y: ℤ → α}
    (h: ¬ p0s x y): ∃ d: ℕ → ℤ,
      (∀ n,x (d n) ≠ y (d n)) ∧ Function.Injective d:=by
  classical
  have hex: ∀ B: ℤ,∃ i: ℤ,i ≤ B ∧ x i ≠ y i:=by
    intro B
    by_contra hn
    apply h
    refine ⟨B,?_⟩
    intro i hi
    by_contra hne
    exact hn ⟨i,hi,hne⟩
  let f:=fun B: ℤ=>Classical.choose (hex B)
  have hf: ∀ B,f B ≤ B ∧ x (f B) ≠ y (f B):=fun B=>Classical.choose_spec (hex B)
  let d: ℕ → ℤ:=Nat.rec (f 0) (fun _ z=>f (z-1))
  have hstep: ∀ n,d (n+1) < d n:=by
    intro n
    change f (d n-1) < d n
    have hh:=(hf (d n-1)).1
    omega
  have hinj: Function.Injective d:=by
    have hs: StrictAnti d:=by first | exact strictAnti_nat_of_succ_lt hstep | exact?
    exact hs.injective
  refine ⟨d,?_,hinj⟩
  intro n
  cases n with
  | zero=>exact (hf 0).2
  | succ n=>exact (hf (d n-1)).2
theorem p3E (u: ℕ → Bool)
    (hu: p5 u) (hc: p02 u)
    (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (g: Bool → Bool) (hg: Function.Injective g)
    (hz: ∀ x: ℤ → Bool,pl u x → pl u (pL g 2 0 x))
    {x y: ℤ → Bool} (hx: pl u x) (hy: pl u y) (hxy: pE x y) :
    p0s x y:=by
  obtain ⟨C,hC⟩:=p7m u hu hc ha hn g hg hz
  by_contra h
  obtain ⟨d,hd,hi⟩:=p4N h
  have hh:=hC x y hx hy hxy (C+1) (fun i=>d i.val)
    (fun i j he=>Fin.ext (hi he)) (fun i=>hd i.val)
  omega
theorem p7Z (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = c) (h0: u 0 = c)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u c h)) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n): False:=by
  let v:=po u
  have hu: p5 v:=p1x u (p1J u c h h0 hg)
  have hc: p02 v:=p41 u (p87 u c h h0 hg)
  have ha': ¬ p0 v:=p3a u ha
  have hn: ¬ pk v 2:=p7o u c h h0 hg ha hr
  have hz: ∀ x: ℤ → Bool,pl v x → pl v (pL (fun a=> !a) 2 0 x) :=
    fun x hx=>p2g hu hn (p10 u hr) hx
  obtain ⟨x,y,δ,hδ,hx,hy,hxy,hl,hnl⟩:=p8n u c h h0 hg ha
  have hi: Function.Injective (fun a: Bool=> !a):=by intro a b; cases a <;> cases b <;> decide
  exact hnl (p3E v hu hc ha' hn (fun a=> !a) hi hz hx hy hxy)
def p43 (u: ℕ → Bool): ℕ → Bool :=
  fun n=>decide (p9 u true n % 2 = 1)
lemma p7B (u: ℕ → Bool): po (p43 u) = u:=by
  funext n
  have h:=pY u true n
  cases e: u n with
  | false =>
    have he: p9 u true (n+1) = p9 u true n:=by simpa [e] using h
    simp [po,p43,he,e]
  | true =>
    have he: p9 u true (n+1) = p9 u true n+1:=by simpa [e] using h
    by_cases hp: p9 u true n % 2 = 1
    · have hn: (p9 u true n+1)%2 ≠ 1:=by omega
      simp [po,p43,he,hp,hn,e]
    · have hn: (p9 u true n+1)%2 = 1:=by omega
      simp [po,p43,he,hp,hn,e]
lemma p6s (u: ℕ → Bool) (h0: u 0 = true)
    (hr: ∀ n,bit u n = bit u (2*n+1)+bit u (2*n+2)) :
    p11 (p43 u) (fun a _=> !a) 0:=by
  intro n _
  have h:=p1M u h0 hr n
  simp only [p43,h]
  by_cases he: p9 u true n % 2 = 1
  · have hh: (p9 u true n+1)%2 ≠ 1:=by omega
    simp [he,hh]
  · have hh: (p9 u true n+1)%2 = 1:=by omega
    simp [he,hh]
lemma p0t (a b c d: Bool)
    (h: (a != b) = (c != d)): (a != c) = (b != d):=by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
lemma p15 (a b: Bool) (h: (a != b) = false): a = b:=by
  cases a <;> cases b <;> simp_all
lemma p1U (a b: Bool) (h: (a != b) = true): a = !b:=by
  cases a <;> cases b <;> simp_all
lemma p65 (v: ℕ → Bool) (s t L: ℕ)
    (h: pc (po v) (po v) s t L) :
    ∀ i: ℕ,i ≤ L → (v (s+i) != v (t+i)) = (v s != v t):=by
  intro i
  induction i with
  | zero=>simp
  | succ i ih =>
    intro hi
    have hh:=h i (by omega)
    change (v (s+i) != v (s+i+1)) = (v (t+i) != v (t+i+1)) at hh
    have he:=p0t _ _ _ _ hh
    rw [show s+i+1=s+(i+1) by omega,show t+i+1=t+(i+1) by omega] at he
    exact he.symm.trans (ih (by omega))
lemma p2K (v: ℕ → Bool) (s t L: ℕ)
    (h: pc (po v) (po v) s t L) :
    pc v v s t L ∨ ∀ i: ℕ,i < L → v (s+i) = !v (t+i):=by
  cases e: (v s != v t) with
  | false =>
    exact Or.inl (fun i hi=>p15 _ _
      ((p65 v s t L h i (by omega)).trans e))
  | true =>
    exact Or.inr (fun i hi=>p1U _ _
      ((p65 v s t L h i (by omega)).trans e))
lemma p2u (v: ℕ → Bool)
    (hu: p5 (po v)): p5 v:=by
  intro s L
  by_cases hcomp: ∃ t: ℕ,∀ i: ℕ,i < L → v (s+i) = !v (t+i)
  · obtain ⟨t,ht⟩:=hcomp
    let K:=s+t+L+1
    obtain ⟨D,hD⟩:=hu 0 K
    refine ⟨D+s+t,?_⟩
    intro N
    obtain ⟨T,hT,hT',hw⟩:=hD N
    rcases p2K v 0 T K hw with he | he
    · refine ⟨T+s,by omega,by omega,?_⟩
      intro i hi
      have hh:=he (s+i) (by dsimp [K]; omega)
      simpa only [Nat.zero_add,Nat.add_assoc] using hh
    · refine ⟨T+t,by omega,by omega,?_⟩
      intro i hi
      have hh:=he (t+i) (by dsimp [K]; omega)
      simp only [Nat.zero_add] at hh
      change v (s+i) = v (T+t+i)
      rw [ht i hi,hh]
      simp [Nat.add_assoc]
  · obtain ⟨D,hD⟩:=hu s L
    refine ⟨D,?_⟩
    intro N
    obtain ⟨t,ht,ht',hw⟩:=hD N
    rcases p2K v s t L hw with he | he
    · exact ⟨t,ht,ht',he⟩
    · exact False.elim (hcomp ⟨t,he⟩)
lemma rayDelta_factorCount_lift (v: ℕ → Bool) (n: ℕ) :
    p05 v n ≤ 2 * p05 (po v) n:=by
  classical
  let s: p0x v n → ℕ:=fun w=>Classical.choose w.property
  have hs (w: p0x v n) (i: Fin n): w.val i = v (s w+i.val) :=
    Classical.choose_spec w.property i
  let f: p0x v n → Bool × p0x (po v) n :=
    fun w=>(v (s w),p3H (po v) n (s w))
  have hf: Function.Injective f:=by
    intro a b he
    have h₀: v (s a) = v (s b):=congrArg (fun z: Bool × p0x (po v) n=>z.1) he
    have hd: p3H (po v) n (s a) = p3H (po v) n (s b) :=
      congrArg (fun z: Bool × p0x (po v) n=>z.2) he
    have hw: pc (po v) (po v) (s a) (s b) n:=by
      intro i hi
      exact congrArg (fun z: p0x (po v) n=>z.val ⟨i,hi⟩) hd
    apply Subtype.ext
    funext i
    change a.val i = b.val i
    rw [hs a i,hs b i]
    apply p15
    rw [p65 v (s a) (s b) n hw i.val (by omega),h₀]
    simp
  have hc:=Fintype.card_le_of_injective f hf
  simpa [p05,Fintype.card_prod] using hc
lemma p7w (v: ℕ → Bool)
    (ha: ¬ p0 (po v)): ¬ p0 v:=by
  intro hp
  apply ha
  obtain ⟨N,p,hp,h⟩:=hp
  refine ⟨N,p,hp,?_⟩
  intro n hn
  have h₁:=h n hn
  have h₂:=h (n+1) (by omega)
  change (v (n+p) != v (n+p+1)) = (v n != v (n+1))
  rw [h₁,show n+p+1=n+1+p by omega,h₂]
lemma p6D (v: ℕ → Bool)
    (hu: p5 (po v)) {x: ℤ → Bool}
    (hx: pl (po v) x) :
    ∃ X: ℤ → Bool,pl v X ∧ pn X = x:=by
  classical
  have hs: ∀ n: ℕ,∃ s: ℕ,∀ i: ℕ,i < 2*n+1 →
      x (-(n:ℤ)+(i:ℤ)) = po v (s+i):=fun n=>hx (-(n:ℤ)) (2*n+1)
  let s:=fun n=>Classical.choose (hs n)
  have he:=fun n=>Classical.choose_spec (hs n)
  let C:=fun n=>s n+n
  obtain ⟨X,Y,hX,hY,hXY⟩:=p66 v C C (fun n=>by dsimp [C]; omega)
    (fun n=>by dsimp [C]; omega)
  refine ⟨X,hX,?_⟩
  funext i
  let K:=i.natAbs+(i+1).natAbs+1
  obtain ⟨n,hn,hwin⟩:=hXY K K
  have hi: i.natAbs < K:=by dsimp [K]; omega
  have hj: (i+1).natAbs < K:=by dsimp [K]; omega
  have hib:=p0Q i K hi
  let j:=((n:ℤ)+i).toNat
  have hjc: (j:ℤ) = (n:ℤ)+i:=by dsimp [j]; omega
  have hjlt: j < 2*n+1:=by omega
  have hidx: -(n:ℤ)+(j:ℤ)=i:=by omega
  have hh:=he n j hjlt
  change x (-(n:ℤ)+(j:ℤ)) = po v (s n+j) at hh
  rw [hidx] at hh
  have h₁:=(hwin i hi).1
  have h₂:=(hwin (i+1) hj).1
  have e₁: p08 v (C n) i = v (s n+j):=by
    unfold p08
    congr 1
    dsimp [C]
    omega
  have e₂: p08 v (C n) (i+1) = v (s n+j+1):=by
    unfold p08
    congr 1
    dsimp [C]
    omega
  rw [e₁] at h₁
  rw [e₂] at h₂
  change (X i != X (i+1)) = x i
  rw [← h₁,← h₂,hh] <;> rfl
lemma p4Q (v: ℕ → Bool) (hu: p5 v)
    {X Y: ℤ → Bool} (hx: pl v X) (hy: pl v Y)
    (B: ℤ) (h: ∀ i: ℤ,B ≤ i → X i = !Y i) :
    pl v (fun i=> !Y i):=by
  intro a L
  obtain ⟨D,hD⟩:=p1i hu hy hy a L
  obtain ⟨t,ht,he⟩:=hD B
  obtain ⟨s,hs⟩:=hx (B+(t:ℤ)) L
  refine ⟨s,?_⟩
  intro i hi
  have h':=h (B+(t:ℤ)+(i:ℤ)) (by omega)
  change (!Y (a+(i:ℤ))) = v (s+i)
  rw [he i hi]
  exact h'.symm.trans (hs i hi)
lemma p5k (v: ℕ → Bool) (hu: p5 v)
    {X Y: ℤ → Bool} (hx: pl v X) (hy: pl v Y)
    (B: ℤ) (h: ∀ i: ℤ,i ≤ B → X i = !Y i) :
    pl v (fun i=> !Y i):=by
  intro a L
  obtain ⟨D,hD⟩:=p1i hu hy hy a L
  let A:=B-(D:ℤ)-(L:ℤ)
  obtain ⟨t,ht,he⟩:=hD A
  obtain ⟨s,hs⟩:=hx (A+(t:ℤ)) L
  refine ⟨s,?_⟩
  intro i hi
  have h':=h (A+(t:ℤ)+(i:ℤ)) (by dsimp [A]; omega)
  change (!Y (a+(i:ℤ))) = v (s+i)
  rw [he i hi]
  exact h'.symm.trans (hs i hi)
lemma p5R {X Y: ℤ → Bool}
    (h: pE (pn X) (pn Y)) :
    pE X Y ∨ pE X (fun i=> !Y i):=by
  obtain ⟨B,hB⟩:=h
  have he: ∀ n: ℕ,(X (B+(n:ℤ)) != Y (B+(n:ℤ))) = (X B != Y B):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=hB (B+(n:ℤ)) (by omega)
      have h':=p0t _ _ _ _ hh
      change (X (B+(n:ℤ)) != Y (B+(n:ℤ))) =
        (X (B+(n:ℤ)+1) != Y (B+(n:ℤ)+1)) at h'
      rw [show B+(n:ℤ)+1=B+((n+1:ℕ):ℤ) by omega] at h'
      exact h'.symm.trans ih
  have hall (i: ℤ) (hi: B ≤ i): (X i != Y i) = (X B != Y B):=by
    have hh:=he (i-B).toNat
    rw [show B+((i-B).toNat:ℤ)=i by omega] at hh
    exact hh
  cases hb: (X B != Y B) with
  | false=>exact Or.inl ⟨B,fun i hi=>p15 _ _ ((hall i hi).trans hb)⟩
  | true=>exact Or.inr ⟨B,fun i hi=>p1U _ _ ((hall i hi).trans hb)⟩
lemma twoDelta_left_orientation {X Y: ℤ → Bool}
    (h: p0s (pn X) (pn Y)) :
    p0s X Y ∨ p0s X (fun i=> !Y i):=by
  obtain ⟨B,hB⟩:=h
  have he: ∀ n: ℕ,(X (B-(n:ℤ)) != Y (B-(n:ℤ))) = (X B != Y B):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=hB (B-((n+1:ℕ):ℤ)) (by omega)
      have h':=p0t _ _ _ _ hh
      change (X (B-((n+1:ℕ):ℤ)) != Y (B-((n+1:ℕ):ℤ))) =
        (X (B-((n+1:ℕ):ℤ)+1) != Y (B-((n+1:ℕ):ℤ)+1)) at h'
      rw [show B-((n+1:ℕ):ℤ)+1=B-(n:ℤ) by omega] at h'
      exact h'.trans ih
  have hall (i: ℤ) (hi: i ≤ B): (X i != Y i) = (X B != Y B):=by
    have hh:=he (B-i).toNat
    rw [show B-((B-i).toNat:ℤ)=i by omega] at hh
    exact hh
  cases hb: (X B != Y B) with
  | false=>exact Or.inl ⟨B,fun i hi=>p15 _ _ ((hall i hi).trans hb)⟩
  | true=>exact Or.inr ⟨B,fun i hi=>p1U _ _ ((hall i hi).trans hb)⟩
lemma p7F (Y: ℤ → Bool) :
    pn (fun i=> !Y i) = pn Y:=by
  funext i
  cases h: Y i <;> cases h': Y (i+1) <;> simp [pn,h,h']
lemma p2c (v: ℕ → Bool)
    (hu: p5 (po v)) {x y: ℤ → Bool}
    (hx: pl (po v) x) (hy: pl (po v) y)
    (hxy: pE x y) :
    ∃ X Y: ℤ → Bool,pl v X ∧ pl v Y ∧
      pn X = x ∧ pn Y = y ∧ pE X Y:=by
  obtain ⟨X,hX,eX⟩:=p6D v hu hx
  obtain ⟨Y,hY,eY⟩:=p6D v hu hy
  have hh: pE (pn X) (pn Y):=by rwa [eX,eY]
  rcases p5R hh with h | h
  · exact ⟨X,Y,hX,hY,eX,eY,h⟩
  · obtain ⟨B,hB⟩:=h
    exact ⟨X,fun i=> !Y i,hX,p4Q v (p2u v hu) hX hY B hB,
      eX,(p7F Y).trans eY,⟨B,hB⟩⟩
theorem p7f (u: ℕ → Bool) (hu: p5 u)
    (hc: ∃ C: ℕ,∀ n: ℕ,p05 u n ≤ C*(n+1)): ∃ C: ℕ,∀ K: ℕ,∀ v: Fin K → ℕ → Bool,
      Function.Injective v → (∀ i,p1W u (v i)) → K ≤ C:=by
  obtain ⟨C,hC⟩:=hc
  refine ⟨C,?_⟩
  intro K v hv hs
  obtain ⟨N,hN⟩:=p3U u hu K v hv hs
  by_contra hn
  let m:=C*(N+1)+1
  have hl:=p8Z u N K hN m
  have hh:=hC (N+m)
  have hm:=Nat.mul_le_mul_left m (show C+1 ≤ K by omega)
  have he: C*(N+m+1) = C*(N+1)+m*C:=by ring
  rw [he] at hh
  rw [Nat.mul_add,Nat.mul_one] at hm
  dsimp [m] at *
  omega
theorem p5f (u: ℕ → Bool)
    (hu: p5 u) (hc: ∃ C: ℕ,∀ n: ℕ,p05 u n ≤ C*(n+1))
    (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (g: Bool → Bool) (hg: Function.Injective g)
    (hz: ∀ x: ℤ → Bool,pl u x → pl u (pL g 2 0 x)) :
    ∃ C: ℕ,∀ x y: ℤ → Bool,pl u x → pl u y → pE x y →
      ∀ K: ℕ,∀ d: Fin K → ℤ,Function.Injective d →
        (∀ i,x (d i) ≠ y (d i)) → K ≤ C:=by
  classical
  obtain ⟨C,hC⟩:=p7f u hu hc
  refine ⟨C,?_⟩
  intro x y hx hy hxy K d hd hdis
  obtain ⟨k,hk⟩:=p5I K d hd
  let p:=(2:ℤ)^k
  let X:=fun i: Fin K=>pL (p0u g k) p (d i) x
  let Y:=fun i: Fin K=>pL (p0u g k) p (d i) y
  have hX: ∀ i,pl u (X i):=fun i=>p1k hz hx k (d i)
  have hY: ∀ i,pl u (Y i):=fun i=>p1k hz hy k (d i)
  have hR: ∀ i,pE (X i) (Y i):=fun i =>
    p7G _ p (d i) (by dsimp [p]; positivity) hxy
  have hne: ∀ i,X i ≠ Y i:=by
    intro i he
    have hh:=congrFun he 0
    change p0u g k (x (p*0+d i)) = p0u g k (y (p*0+d i)) at hh
    simp only [mul_zero,zero_add] at hh
    exact hdis i (p3m g hg k hh)
  have hex: ∀ i: Fin K,∃ a: ℤ,p1W u (fun n: ℕ=>X i (a+(n:ℤ))) :=
    fun i=>p7H (hX i) (hY i) (hR i) (hne i)
  let a:=fun i: Fin K=>Classical.choose (hex i)
  let v:=fun i: Fin K=>fun n: ℕ=>X i (a i+(n:ℤ))
  apply hC K v ?_ (fun i=>Classical.choose_spec (hex i))
  intro i j he
  by_contra hij
  exact p4M u hu ha hn x hx g hg k (d i) (d j) (a i) (a j)
    (hk i j hij) he
theorem p3Z (u: ℕ → Bool)
    (hu: p5 u) (hc: ∃ C: ℕ,∀ n: ℕ,p05 u n ≤ C*(n+1))
    (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (g: Bool → Bool) (hg: Function.Injective g)
    (hz: ∀ x: ℤ → Bool,pl u x → pl u (pL g 2 0 x))
    {x y: ℤ → Bool} (hx: pl u x) (hy: pl u y) (hxy: pE x y) :
    p0s x y:=by
  obtain ⟨C,hC⟩:=p5f u hu hc ha hn g hg hz
  by_contra h
  obtain ⟨d,hd,hi⟩:=p4N h
  have hh:=hC x y hx hy hxy (C+1) (fun i=>d i.val)
    (fun i j he=>Fin.ext (hi he)) (fun i=>hd i.val)
  omega
lemma p5L (v: ℕ → Bool)
    (hc: p02 (po v)) :
    ∃ C: ℕ,∀ n: ℕ,p05 v n ≤ C*(n+1):=by
  obtain ⟨C,hC⟩:=p5P (po v) hc
  refine ⟨2*C,?_⟩
  intro n
  calc
    p05 v n ≤ 2*p05 (po v) n:=rayDelta_factorCount_lift v n
    _ ≤ 2*(C*(n+1)):=Nat.mul_le_mul_left 2 (hC n)
    _ = (2*C)*(n+1):=by ring
lemma p8d {v: ℕ → Bool} {m: ℕ}
    (hu: p5 v) (φ: ApwCyclicPhase v m) {Y: ℤ → Bool}
    (hY: pl v Y) (hC: pl v (fun i=> !Y i)) :
    φ.value Y + φ.value Y = φ.value (fun i=> !Y i) + φ.value (fun i=> !Y i):=by
  let R:=φ.radius
  let C: ℤ → Bool:=fun i=> !Y i
  obtain ⟨D,hD⟩:=p1i hu hC hY (-(R:ℤ)) (2*R+1)
  obtain ⟨t,ht,he⟩:=hD 0
  let d:=(t:ℤ)+(R:ℤ)
  have hh: ∀ i: ℤ,i.natAbs ≤ R → C i = Y (d+i):=by
    intro i hi
    have hb:=p0Q i (R+1) (by omega)
    let j:=((R:ℤ)+i).toNat
    have hj: (j:ℤ) = (R:ℤ)+i:=by dsimp [j]; omega
    have hj': j < 2*R+1:=by omega
    have h:=he j hj'
    change C (-(R:ℤ)+(j:ℤ)) = Y (0+(t:ℤ)+(j:ℤ)) at h
    rw [show -(R:ℤ)+(j:ℤ)=i by omega,show 0+(t:ℤ)+(j:ℤ)=d+i by dsimp [d]; omega] at h
    exact h
  have h₁:=φ.local_eq C (pN Y d) hC (pT hY d) hh
  have h₂:=φ.local_eq Y (pN C d) hY (pT hC d) (by
    intro i hi
    have h:=congrArg (fun a: Bool=> !a) (hh i hi)
    change (!C i) = (!Y (d+i)) at h
    simpa [C,pN] using h)
  rw [φ.shift_eq Y hY d] at h₁
  rw [φ.shift_eq C hC d] at h₂
  change φ.value Y + φ.value Y = φ.value C + φ.value C
  calc
    φ.value Y + φ.value Y = φ.value Y + (φ.value C + (d:ZMod m)):=congrArg (φ.value Y + ·) h₂
    _ = φ.value C + (φ.value Y + (d:ZMod m)):=by ring
    _ = φ.value C + φ.value C:=congrArg (φ.value C + ·) h₁.symm
lemma p68 {v: ℕ → Bool} {m: ℕ}
    (hu: p5 (po v)) (φ: ApwCyclicPhase v m)
    {x y: ℤ → Bool} (hx: pl (po v) x) (hy: pl (po v) y)
    (hr: pE x y) {δ: ℤ} (hl: p18 x y δ) :
    (m:ℤ) ∣ 2*δ:=by
  obtain ⟨X,Y,hX,hY,eX,eY,hR⟩:=p2c v hu hx hy hr
  have hv:=p2u v hu
  have hphase:=p3c φ hX hY hR
  have hL: p0s (pn X) (pn (pN Y δ)):=by
    rw [twoBoolDelta_shift,eX,eY]
    exact p8b hl
  have hz: ((2*δ:ℤ):ZMod m) = 0:=by
    rcases twoDelta_left_orientation hL with h | h
    · have hh:=p2l φ hX (pT hY δ) h
      rw [φ.shift_eq Y hY δ,hphase] at hh
      have he: (δ:ZMod m) = 0:=by
        have he': φ.value Y + (δ:ZMod m) = φ.value Y + 0:=by simpa using hh.symm
        exact add_left_cancel he'
      push_cast
      rw [he,mul_zero]
    · obtain ⟨B,hB⟩:=h
      let Z:=pN Y δ
      have hZ:=pT hY δ
      have hC:=p5k v hv hX hZ B hB
      have h₁:=p2l φ hX hC ⟨B,hB⟩
      have h₂:=p8d hv φ hZ hC
      change φ.value Z + φ.value Z = φ.value (fun i=> !Z i) + φ.value (fun i=> !Z i) at h₂
      rw [← h₁,hphase] at h₂
      change φ.value (pN Y δ) + φ.value (pN Y δ) = φ.value Y + φ.value Y at h₂
      rw [φ.shift_eq Y hY δ] at h₂
      have he: φ.value Y + φ.value Y + ((δ:ZMod m)+(δ:ZMod m)) =
          φ.value Y + φ.value Y + 0:=by
        calc
          _ = (φ.value Y+(δ:ZMod m))+(φ.value Y+(δ:ZMod m)):=by ring
          _ = _:=by simpa using h₂
      have he':=add_left_cancel he
      push_cast
      rw [two_mul,he']
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2*δ) m).mp hz
theorem p7L (u: ℕ → Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n = true) (h0: u 0 = true)
    {b: ℕ} (hg: GapArithmetic 1 b 0 (pC u true h)) (ha: ¬ p0 u)
    (hr: ∀ n,bit u n = bit u (2*n+1)+bit u (2*n+2)): False:=by
  let v:=p43 u
  have hd: po v = u:=p7B u
  have hu: p5 u:=p1J u true h h0 hg
  have hc: p02 u:=p87 u true h h0 hg
  have hu': p5 (po v):=by rwa [hd]
  have hv:=p2u v hu'
  have hvC: ∃ C: ℕ,∀ n: ℕ,p05 v n ≤ C*(n+1) :=
    p5L v (by rwa [hd])
  have hvA: ¬ p0 v:=p7w v (by rwa [hd])
  obtain ⟨x,y,δ,hδ,hx,hy,hR,hL⟩:=p2a u true h h0 hg ha
  have hx': pl (po v) x:=by rwa [hd]
  have hy': pl (po v) y:=by rwa [hd]
  have hb: ∀ m: ℕ,Nonempty (ApwCyclicPhase v m) → (m:ℤ) ∣ 2*δ:=by
    intro m ⟨φ⟩
    exact p68 hu' φ hx' hy' hR hL
  have hn:=p4d hv (p6s u h0 hr) (2*δ) (by omega) hb
  have hz: ∀ z: ℤ → Bool,pl v z → pl v (pL (fun a=> !a) 2 0 z) :=
    fun z hh=>p2g hv hn (p6s u h0 hr) hh
  obtain ⟨X,Y,hX,hY,eX,eY,hR'⟩:=p2c v hu' hx' hy' hR
  have hi: Function.Injective (fun a: Bool=> !a):=by intro a b; cases a <;> cases b <;> decide
  obtain ⟨B,hB⟩:=p3Z v hv hvC hvA hn (fun a=> !a) hi hz hX hY hR'
  apply p24 hu ha hy hδ hL
  refine ⟨B-1,?_⟩
  intro i hh
  have h₁:=hB i (by omega)
  have h₂:=hB (i+1) (by omega)
  have he: pn X i = pn Y i:=by simp [pn,h₁,h₂]
  rwa [eX,eY] at he
theorem p7D (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (hs: ApwenianPM (fun n=>if u n then 1 else -1)): pr σ:=by
  by_contra hn
  have ha:=p21 u hs
  have h0:=p5j σ c u hu
  have hf:=p3z σ c u hσ hh hl hu
  obtain ⟨a,ds,ha',he,hw,hb,hpos⟩:=p8X σ c u hσ hh hl hu ha hn
  have h:=pP u ha c
  have hg:=p9w σ u c ds a hf hw he h h0 ha' hb
  obtain ⟨ha1,ht⟩:=p9n u c h h0 hg hs
  rw [ha1,ht] at hg
  exact p7Z u c h h0 hg ha (p3F u hs)
theorem p79 (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hh: (σ c).head? = some c)
    (hl: 2 ≤ (σ c).length) (hu: p06 σ c u)
    (hs: Apwenian01 (fun n=>if u n then 1 else 0)): pr σ:=by
  by_contra hn
  have hc:=apwenian01_initial_true σ c u hu hs
  subst c
  have ha:=p0p u hs
  obtain ⟨h0,hr⟩:=p0z u hs
  have hf:=p3z σ true u hσ hh hl hu
  obtain ⟨a,ds,ha',he,hw,hb,hpos⟩:=p8X σ true u hσ hh hl hu ha hn
  have h:=pP u ha true
  have hg:=p9w σ u true ds a hf hw he h h0 ha' hb
  have hcount: (σ true).count true = ds.length:=by rw [hw,p3v]
  have hg': GapArithmetic a ((σ true).count true) (ds[ds.length-1]'(by omega)) (pC u true h):=by
    rwa [hcount]
  have he': σ false = List.replicate a false:=he
  obtain ⟨ha1,ht⟩:=p96 σ u hσ hf hu hh hl h hs a _ he' hg'
  rw [ha1,ht] at hg
  exact p7L u h h0 hg ha hr
/-! ## Packet 37: primitive growth, recurrence and linear complexity -/
def p3 (σ: Bool → List Bool) (k: ℕ) (a: Bool): List Bool :=
  pq σ k [a]
def pb (σ: Bool → List Bool): Prop :=
  ∀ a b: Bool,b ∈ σ a
lemma p0l (σ: Bool → List Bool) (hp: pr σ) :
    ∃ k,pb (p3 σ k):=by
  obtain ⟨k,hk⟩:=hp
  refine ⟨k,?_⟩
  intro a b
  simpa only [p3,← p1D] using hk a b
lemma ps (σ: Bool → List Bool) (hp: pb σ) :
    ∀ a,σ a ≠ []:=by
  intro a he
  have hh:=hp a true
  rw [he] at hh
  simp at hh
lemma p0K (σ: Bool → List Bool) (hp: pb σ) (a: Bool) :
    2 ≤ (σ a).length:=by
  have h₀: 0 < (σ a).count false:=List.count_pos_iff.mpr (hp a false)
  have h₁: 0 < (σ a).count true:=List.count_pos_iff.mpr (hp a true)
  have hs:=pM (σ a)
  omega
lemma p35 {α β: Type*} (σ: α → List β)
    (m M: ℕ) (hm: ∀ a,m ≤ (σ a).length) (hM: ∀ a,(σ a).length ≤ M)
    (w: List α): m*w.length ≤ (pg σ w).length ∧
      (pg σ w).length ≤ M*w.length:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    rw [pJ,List.length_append,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    have ha:=hm a
    have hb:=hM a
    omega
lemma apw_wordSubst_length_lower {α β: Type*} (σ: α → List β)
    (m: ℕ) (hm: ∀ a,m ≤ (σ a).length) (w: List α) :
    m*w.length ≤ (pg σ w).length:=by
  induction w with
  | nil=>simp [pg]
  | cons a w ih =>
    rw [pJ,List.length_append,List.length_cons,Nat.mul_succ]
    have ha:=hm a
    omega
lemma p0L (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    p3 σ (k+1) a = pg (p3 σ k) (σ a):=by
  unfold p3
  rw [p4T,p7K,p27]
  simp [pJ,p0w]
lemma p1v (σ: Bool → List Bool) (hp: pb σ)
    (k: ℕ) (a: Bool): 2^k ≤ (p3 σ k a).length:=by
  induction k with
  | zero=>simp [p3,pR]
  | succ k ih =>
    have hh:=apw_wordSubst_length_lower σ 2 (p0K σ hp)
      (p3 σ k a)
    change 2^k * 2 ≤ (pg σ (p3 σ k a)).length
    rw [Nat.mul_comm (2^k) 2]
    exact (Nat.mul_le_mul_left 2 ih).trans hh
def p4o (σ: Bool → List Bool) (k: ℕ): ℕ :=
  min (p3 σ k false).length (p3 σ k true).length
def p00 (σ: Bool → List Bool) (k: ℕ): ℕ :=
  max (p3 σ k false).length (p3 σ k true).length
lemma apwMinLen_le (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    p4o σ k ≤ (p3 σ k a).length:=by
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _
lemma p48 (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    (p3 σ k a).length ≤ p00 σ k:=by
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _
lemma apwMinLen_growth (σ: Bool → List Bool) (hp: pb σ) (k: ℕ) :
    2^k ≤ p4o σ k:=by
  exact le_min (p1v σ hp k false) (p1v σ hp k true)
lemma p5D (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    (p3 σ (k+1) a).length ≤ p00 σ 1 * p00 σ k:=by
  have hh: ∀ b,(σ b).length ≤ p00 σ 1:=by
    intro b
    have hb:=p48 σ 1 b
    simpa [p3,p7K,pJ,p0w] using hb
  have h:=(p35 σ 0 (p00 σ 1) (fun _=>Nat.zero_le _) hh
    (p3 σ k a)).2
  change (pg σ (p3 σ k a)).length ≤ _
  exact h.trans (Nat.mul_le_mul_left _ (p48 σ k a))
lemma p9t (σ: Bool → List Bool) (k: ℕ) :
    p00 σ (k+1) ≤ p00 σ 1 * p00 σ k:=by
  exact max_le (p5D σ k false) (p5D σ k true)
lemma p3J (σ: Bool → List Bool) (hp: pb σ)
    (k: ℕ) (a: Bool) :
    (p3 σ k false).length + (p3 σ k true).length ≤
      (p3 σ (k+1) a).length:=by
  rw [p0L,p0m]
  have h₀: 1 ≤ (σ a).count false:=by
    have h:=List.count_pos_iff.mpr (hp a false)
    omega
  have h₁: 1 ≤ (σ a).count true:=by
    have h:=List.count_pos_iff.mpr (hp a true)
    omega
  have h₂:=Nat.mul_le_mul_right (p3 σ k false).length h₀
  have h₃:=Nat.mul_le_mul_right (p3 σ k true).length h₁
  simp only [Nat.one_mul] at h₂ h₃
  omega
lemma apwMaxLen_le_next_min (σ: Bool → List Bool) (hp: pb σ) (k: ℕ) :
    p00 σ k ≤ p4o σ (k+1):=by
  have hh: p00 σ k ≤ (p3 σ k false).length + (p3 σ k true).length:=by
    apply max_le <;> omega
  exact le_min (hh.trans (p3J σ hp k false))
    (hh.trans (p3J σ hp k true))
lemma p6K (σ: Bool → List Bool) (hp: pb σ) (k: ℕ) :
    p00 σ k ≤ (p00 σ 1+1)*p4o σ k:=by
  cases k with
  | zero=>simp [p00,p4o,p3,pR]
  | succ k =>
    calc
      p00 σ (k+1) ≤ p00 σ 1 * p00 σ k:=p9t σ k
      _ ≤ p00 σ 1 * p4o σ (k+1):=Nat.mul_le_mul_left _ (apwMaxLen_le_next_min σ hp k)
      _ ≤ (p00 σ 1+1)*p4o σ (k+1):=Nat.mul_le_mul_right _ (by omega)
lemma p6R (σ: Bool → List Bool) (hp: pb σ) (L: ℕ) :
    ∃ k,L ≤ p4o σ k ∧ p00 σ k ≤ (p00 σ 1+1)^2*(L+1):=by
  have hex: ∃ k,L ≤ p4o σ k:=by
    refine ⟨L,?_⟩
    have h:=pU 2 (by decide) L
    exact (show L ≤ 2^L by omega).trans (apwMinLen_growth σ hp L)
  let k:=Nat.find hex
  have hk:=Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  by_cases hz: k = 0
  · rw [hz]
    have hp': 0 < (p00 σ 1+1)^2:=by positivity
    have h₁: 1 ≤ (p00 σ 1+1)^2:=by omega
    have h₂:=Nat.mul_le_mul_right (L+1) h₁
    simp only [Nat.one_mul] at h₂
    simpa [p00,p3,pR] using (show 1 ≤ (p00 σ 1+1)^2*(L+1) by omega)
  · have hprev: p4o σ (k-1) < L:=by
      by_contra hn
      have hh: L ≤ p4o σ (k-1):=by omega
      have hh': k ≤ k-1:=Nat.find_min' hex hh
      omega
    have hstep:=p9t σ (k-1)
    rw [show k-1+1=k by omega] at hstep
    have hcomp:=p6K σ hp (k-1)
    calc
      p00 σ k ≤ p00 σ 1 * p00 σ (k-1):=hstep
      _ ≤ p00 σ 1 * ((p00 σ 1+1)*p4o σ (k-1)):=Nat.mul_le_mul_left _ hcomp
      _ ≤ (p00 σ 1+1)*((p00 σ 1+1)*(L+1)):=by
        apply Nat.mul_le_mul
        · omega
        · exact Nat.mul_le_mul_left _ (by omega)
      _ = (p00 σ 1+1)^2*(L+1):=by ring
def p1X {α: Type*} (v w: List α): Prop :=
  ∃ l r: List α,w = l ++ v ++ r
lemma apwWordFactor_of_mem {α: Type*} (a: α) (w: List α) (ha: a ∈ w) :
    p1X [a] w:=by
  induction w with
  | nil=>simp at ha
  | cons b w ih =>
    rcases List.mem_cons.mp ha with he | hm
    · subst b
      exact ⟨[],w,by simp⟩
    · obtain ⟨l,r,hr⟩:=ih hm
      exact ⟨b::l,r,by simp [hr]⟩
lemma apwWordFactor_power {α: Type*} (σ: α → List α) (k: ℕ) {v w: List α}
    (h: p1X v w): p1X (pq σ k v) (pq σ k w):=by
  obtain ⟨l,r,rfl⟩:=h
  exact ⟨pq σ k l,pq σ k r,by simp only [p5o]⟩
lemma apwWordFactor_trans {α: Type*} {v w z: List α}
    (h: p1X v w) (h': p1X w z): p1X v z:=by
  obtain ⟨l,r,hl⟩:=h
  obtain ⟨p,q,hp⟩:=h'
  exact ⟨p++l,r++q,by rw [hp,hl]; simp only [List.append_assoc]⟩
lemma apwWordFactor_ray_window {α: Type*} (u: ℕ → α) (s L N: ℕ) (h: s+L ≤ N) :
    p1X (pd (fun i=>u (s+i)) L) (pd u N):=by
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
  refine ⟨pd u s,pd (fun i=>u (s+L+i)) d,?_⟩
  rw [hd,p1K u (s+L) d,p1K u s L]
lemma apwWordFactor_window_offset {α: Type*} (u v: ℕ → α) (s t L N: ℕ)
    (h: p1X (pd (fun i=>u (s+i)) L) (pd (fun i=>v (t+i)) N)) :
    ∃ d,d+L ≤ N ∧ pc u v s (t+d) L:=by
  obtain ⟨l,r,he⟩:=h
  have hlen:=congrArg List.length he
  simp only [List.length_append,pH] at hlen
  refine ⟨l.length,by omega,?_⟩
  intro i hi
  have hidx: l.length+i < (pd (fun i=>v (t+i)) N).length:=by rw [pH]; omega
  have hget:=List.getElem_of_eq he hidx
  rw [pO] at hget
  have hh: (l ++ pd (fun i=>u (s+i)) L ++ r)[l.length+i]'(by rw [← he]; exact hidx) = u (s+i):=by
    rw [← List.getElem_append_left' (show l.length+i < (l ++ pd (fun i=>u (s+i)) L).length by simp only [List.length_append,pH]; omega) r]
    rw [List.getElem_append_right (show l.length ≤ l.length+i by omega)]
    simp only [Nat.add_sub_cancel_left,pO]
  rw [hh] at hget
  simpa only [Nat.add_assoc] using hget.symm
lemma p1C {α β: Type*} (σ: α → List β) (u: ℕ → α) :
    Monotone (p4 σ u):=by
  apply monotone_nat_of_le_succ
  intro n
  rw [px]
  omega
lemma p09 {α β: Type*} (σ: α → List β) (u: ℕ → α)
    (hσ: ∀ a,σ a ≠ []) (s: ℕ) :
    ∃ j,p4 σ u j ≤ s ∧ s < p4 σ u (j+1):=by
  have hex: ∃ n,s < p4 σ u n:= ⟨s+1,by have hh:=p6r σ u hσ (s+1); omega⟩
  let n:=Nat.find hex
  have hn: s < p4 σ u n:=Nat.find_spec hex
  have hn0: n ≠ 0:=by
    intro he
    rw [he,p0B] at hn
    omega
  refine ⟨n-1,?_,?_⟩
  · by_contra h
    have hh: s < p4 σ u (n-1):=by omega
    have hmin: n ≤ n-1:=Nat.find_min' hex hh
    omega
  · rwa [show n-1+1=n by omega]
lemma apw_imageBoundary_upper {α β: Type*} (σ: α → List β) (u: ℕ → α)
    (M: ℕ) (hM: ∀ a,(σ a).length ≤ M) (j: ℕ): p4 σ u j ≤ M*j:=by
  have hh:=(p35 σ 0 M (fun _=>Nat.zero_le _) hM (pd u j)).2
  simpa only [p4,pH] using hh
lemma p9v (σ: Bool → List Bool) (u: ℕ → Bool) (hf: p6 σ u) (j: ℕ) :
    σ (u j) ++ σ (u (j+1)) = pd (fun i=>u (p4 σ u j+i))
      ((σ (u j)).length+(σ (u (j+1))).length):=by
  have h₀:=p1q σ u hf j
  have h₁:=p1q σ u hf (j+1)
  rw [px] at h₁
  calc
    σ (u j) ++ σ (u (j+1)) =
        pd (fun i=>u (p4 σ u j+i)) (σ (u j)).length ++
        pd (fun i=>u (p4 σ u j+(σ (u j)).length+i)) (σ (u (j+1))).length :=
      congrArg₂ List.append h₀ h₁
    _ = _:=by rw [p1K]; simp only [Nat.add_assoc]
lemma p5J (σ: Bool → List Bool) (u: ℕ → Bool) (hf: p6 σ u)
    (j l: ℕ) (h: pc u u j l 2) :
    pc u u (p4 σ u j) (p4 σ u l)
      ((σ (u j)).length+(σ (u (j+1))).length):=by
  have h₀: u j = u l:=by simpa using h 0 (by decide)
  have h₁:=h 1 (by decide)
  have hj:=p9v σ u hf j
  have hl:=p9v σ u hf l
  rw [← h₀,← h₁] at hl
  have he:=hj.symm.trans hl
  intro i hi
  have hi': i < (pd (fun i=>u (p4 σ u j+i))
      ((σ (u j)).length+(σ (u (j+1))).length)).length:=by simpa only [pH] using hi
  have hh:=List.getElem_of_eq he hi'
  simpa only [pO] using hh
lemma p7n (σ: Bool → List Bool) (u: ℕ → Bool) (hf: p6 σ u) (k: ℕ) :
    p3 σ k (u 0) = pd u (p3 σ k (u 0)).length:=by
  have h:=p6V σ u hf k 1
  have he: pd u 1 = [u 0]:=by simp [p1I,pd]
  rw [he] at h
  exact h
theorem p2t (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u): p5 u:=by
  intro s L
  let k:=s+L
  have hlen: s+L ≤ (p3 σ k (u 0)).length:=by
    have h:=pU 2 (by decide) k
    have h':=p1v σ hp k (u 0)
    dsimp [k] at *
    omega
  have hw:=apwWordFactor_ray_window u s L (p3 σ k (u 0)).length hlen
  rw [← p7n σ u hf k] at hw
  let τ:=p3 σ (k+1)
  have hτ: ∀ a,τ a ≠ []:=by
    intro a he
    have h:=p1v σ hp (k+1) a
    change 2^(k+1) ≤ (τ a).length at h
    rw [he] at h
    simp only [List.length_nil] at h
    have h': 0 < (2:ℕ)^(k+1):=by positivity
    omega
  have hfτ: p6 τ u:=pz σ u hf (k+1)
  let M:=p00 σ (k+1)
  have hM: ∀ a,(τ a).length ≤ M:=p48 σ (k+1)
  refine ⟨2*M,?_⟩
  intro N
  obtain ⟨j,hj,hj'⟩:=p09 τ u hτ N
  let t:=p4 τ u (j+1)
  have ht: N ≤ t:=by dsimp [t]; omega
  have ht': t ≤ N+M:=by
    have h:=px τ u j
    have hh:=hM (u j)
    dsimp [t]
    omega
  have hfac: p1X (p3 σ k (u 0)) (τ (u (j+1))):=by
    change p1X (pq σ k [u 0]) (p3 σ (k+1) (u (j+1)))
    rw [p0L]
    change p1X (pq σ k [u 0])
      (pg (fun a=>pq σ k [a]) (σ (u (j+1))))
    rw [← p27 σ k (σ (u (j+1)))]
    exact apwWordFactor_power σ k (apwWordFactor_of_mem (u 0) (σ (u (j+1))) (hp _ _))
  have hh:=apwWordFactor_trans hw hfac
  rw [p1q τ u hfτ (j+1)] at hh
  obtain ⟨d,hd,hagree⟩:=apwWordFactor_window_offset u u s t L (τ (u (j+1))).length hh
  have hb:=hM (u (j+1))
  exact ⟨t+d,by omega,by omega,hagree⟩
lemma apw_uniform_two_prefix (u: ℕ → Bool) (hu: p5 u) :
    ∃ D,∀ j,∃ l,l ≤ D ∧ pc u u j l 2:=by
  classical
  let f: p0x u 2 → ℕ:=fun w=>Classical.choose w.property
  obtain ⟨D,hD⟩:=p1w f
  refine ⟨D,?_⟩
  intro j
  let w:=p3H u 2 j
  refine ⟨f w,hD w,?_⟩
  intro i hi
  exact Classical.choose_spec w.property ⟨i,hi⟩
theorem apw_positive_linearCover (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u): p02 u:=by
  obtain ⟨D,hD⟩:=apw_uniform_two_prefix u (p2t σ u hp hf)
  let C:=(p00 σ 1+1)^2
  refine ⟨(D+1)*C,?_⟩
  intro s L
  obtain ⟨k,hk,hk'⟩:=p6R σ hp L
  let τ:=p3 σ k
  let M:=p00 σ k
  have hτ: ∀ a,τ a ≠ []:=by
    intro a he
    have h:=p1v σ hp k a
    change 2^k ≤ (τ a).length at h
    rw [he] at h
    have h': 0 < (2:ℕ)^k:=by positivity
    simp only [List.length_nil] at h
    omega
  have hfτ: p6 τ u:=pz σ u hf k
  have hM: ∀ a,(τ a).length ≤ M:=p48 σ k
  have hmin: ∀ a,L ≤ (τ a).length:=fun a=>hk.trans (apwMinLen_le σ k a)
  obtain ⟨j,hj,hj'⟩:=p09 τ u hτ s
  let d:=s-p4 τ u j
  have hs: s = p4 τ u j+d:=by dsimp [d]; omega
  have hd: d < (τ (u j)).length:=by
    have h:=px τ u j
    dsimp [d]
    omega
  obtain ⟨l,hl,hw⟩:=hD j
  have ha:=p5J τ u hfτ j l hw
  have hsub: d+L ≤ (τ (u j)).length+(τ (u (j+1))).length:=by have hh:=hmin (u (j+1)); omega
  have hpos:=apw_imageBoundary_upper τ u M hM l
  have hmul:=Nat.mul_le_mul_left M hl
  have hdM:=hM (u j)
  refine ⟨p4 τ u l+d,?_,?_⟩
  · calc
      p4 τ u l+d ≤ M*(D+1):=by rw [Nat.mul_succ]; omega
      _ = (D+1)*M:=by ring
      _ ≤ (D+1)*(C*(L+1)):=Nat.mul_le_mul_left _ hk'
      _ = (D+1)*C*(L+1):=by ring
  · rw [hs]
    exact p1j ha d L hsub
theorem pv (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u): p5 u:=by
  obtain ⟨k,hk⟩:=p0l σ hp
  exact p2t (p3 σ k) u hk (pz σ u hf k)
theorem p22 (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u): p02 u:=by
  obtain ⟨k,hk⟩:=p0l σ hp
  exact apw_positive_linearCover (p3 σ k) u hk (pz σ u hf k)
lemma p07 (σ: Bool → List Bool) (a: Bool) :
    p3 σ 1 a = σ a:=by
  simp [p3,p7K,pJ,p0w]
lemma p0b (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (k: ℕ) (a: Bool): p3 σ k a ≠ [] :=
  p7J σ hσ k [a] (by simp)
lemma apwPowerImage_length_mono (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (a: Bool): Monotone (fun k=>(p3 σ k a).length):=by
  apply monotone_nat_of_le_succ
  intro k
  exact p4k σ hσ (p3 σ k a)
lemma apw_wordSubstPower_power (σ: Bool → List Bool) (p n: ℕ) (w: List Bool) :
    pq (p3 σ p) n w = pq σ (p*n) w:=by
  induction n with
  | zero=>simp [pR]
  | succ n ih =>
    rw [p1r,ih,Nat.mul_succ,Nat.add_comm (p*n) p,p4T]
    exact (p27 σ p (pq σ (p*n) w)).symm
lemma p1n (σ: Bool → List Bool) (p n: ℕ) (a: Bool) :
    p3 (p3 σ p) n a = p3 σ (p*n) a :=
  apw_wordSubstPower_power σ p n [a]
lemma p1l (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (hp: pr σ) (L: ℕ) :
    ∃ K: ℕ,∀ k: ℕ,K ≤ k → ∀ a,L ≤ (p3 σ k a).length:=by
  obtain ⟨p,hp⟩:=p0l σ hp
  refine ⟨p*L,?_⟩
  intro k hk a
  have hg:=p1v (p3 σ p) hp L a
  rw [p1n] at hg
  have he:=pU 2 (by decide) L
  exact (show L ≤ 2^L by omega).trans (hg.trans (apwPowerImage_length_mono σ hσ a hk))
lemma p8V (σ: Bool → List Bool) (hp: pr σ) :
    ∀ a: Bool,(!a) ∈ σ a:=by
  intro a
  by_contra hn
  obtain ⟨k,hk⟩:=hp
  exact p8a σ a hn k (hk a (!a))
lemma apwPowerImage_cross_true (σ: Bool → List Bool) (hp: pr σ)
    (hs: ∃ a: Bool,a ∈ σ a) (k: ℕ): true ∈ p3 σ (k+1) false:=by
  have hc:=p8V σ hp
  induction k with
  | zero =>
    rw [p07]
    exact hc false
  | succ k ih =>
    by_cases h₀: false ∈ σ false
    · rw [p0L]
      exact List.mem_flatMap.mpr ⟨false,h₀,ih⟩
    · have h₁: true ∈ σ true:=by
        obtain ⟨a,ha⟩:=hs
        cases a
        · exact False.elim (h₀ ha)
        · exact ha
      change true ∈ pg σ (p3 σ (k+1) false)
      exact List.mem_flatMap.mpr ⟨true,ih,h₁⟩
def pe (σ: Bool → List Bool) (i j: Bool): ℤ:=((σ j).count i: ℤ)
def p12 (σ: Bool → List Bool): ℤ:=pe σ false false + pe σ true true
def pw (σ: Bool → List Bool): ℤ :=
  pe σ false false * pe σ true true - pe σ false true * pe σ true false
def p19 (σ: Bool → List Bool) (k: ℕ) (x y: ℤ) (a: Bool): ℤ :=
  x * pe (p3 σ k) false a + y * pe (p3 σ k) true a
lemma p2i (σ: Bool → List Bool) (k: ℕ) (i j: Bool) :
    pe (p3 σ (k+1)) i j =
      pe (p3 σ k) i false * pe σ false j +
      pe (p3 σ k) i true * pe σ true j:=by
  unfold pe
  rw [p0L,p2N]
  push_cast
  ring
lemma p9u (σ: Bool → List Bool) (x y: ℤ): p19 σ 0 x y false = x:=by
  simp [p19,pe,p3,pR]
lemma apwWeight_zero_true (σ: Bool → List Bool) (x y: ℤ): p19 σ 0 x y true = y:=by
  simp [p19,pe,p3,pR]
lemma apwWeight_one (σ: Bool → List Bool) (x y: ℤ) (a: Bool) :
    p19 σ 1 x y a = x * pe σ false a + y * pe σ true a:=by
  unfold p19 pe
  rw [p07]
lemma apwWeight_succ (σ: Bool → List Bool) (k: ℕ) (x y: ℤ) (a: Bool) :
    p19 σ (k+1) x y a = p19 σ k x y false * pe σ false a +
      p19 σ k x y true * pe σ true a:=by
  unfold p19
  rw [p2i,p2i]
  ring
lemma apwWeight_ch (σ: Bool → List Bool) (k: ℕ) (x y: ℤ) (a: Bool) :
    p19 σ (k+2) x y a = p12 σ * p19 σ (k+1) x y a -
      pw σ * p19 σ k x y a:=by
  rw [show k+2=(k+1)+1 by omega,apwWeight_succ σ (k+1) x y a]
  simp only [apwWeight_succ σ k x y]
  cases a <;> unfold p12 pw <;> ring
lemma p2E (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    p19 σ k 1 1 a = ((p3 σ k a).length: ℤ):=by
  unfold p19 pe
  simp only [one_mul]
  exact_mod_cast pM (p3 σ k a)
lemma apwWeight_cross_count (σ: Bool → List Bool) (k: ℕ) :
    p19 σ k 0 1 false = pe (p3 σ k) true false:=by
  simp [p19]
def p0g (σ: Bool → List Bool) (k: ℕ): ℤ :=
  p19 σ k 1 1 true - p19 σ k 1 1 false
lemma p4n (σ: Bool → List Bool) (k: ℕ) :
    p0g σ k = ((p3 σ k true).length: ℤ) -
      ((p3 σ k false).length: ℤ):=by
  unfold p0g
  rw [p2E,p2E]
lemma apwLengthDiff_ch (σ: Bool → List Bool) (k: ℕ) :
    p0g σ (k+2) = p12 σ * p0g σ (k+1) -
      pw σ * p0g σ k:=by
  unfold p0g
  rw [apwWeight_ch,apwWeight_ch]
  ring
lemma apwLengthDiff_zero (σ: Bool → List Bool): p0g σ 0 = 0:=by
  simp [p0g,p9u,apwWeight_zero_true]
lemma apwLengthDiff_cross_identity (σ: Bool → List Bool) (k: ℕ) :
    pe σ true false * p0g σ k =
      p0g σ 1 * p19 σ k 0 1 false:=by
  let P: ℕ → Prop:=fun n=>pe σ true false * p0g σ n =
    p0g σ 1 * p19 σ n 0 1 false
  have hh: ∀ n,P n ∧ P (n+1):=by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [P,apwLengthDiff_zero,p9u]
      · simp [P,apwWeight_one,mul_comm]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have h₀:=ih.1
      have h₁:=ih.2
      dsimp [P] at h₀ h₁ ⊢
      change pe σ true false * p0g σ (n+2) =
        p0g σ 1 * p19 σ (n+2) 0 1 false
      rw [apwLengthDiff_ch,apwWeight_ch]
      linear_combination p12 σ * h₁ - pw σ * h₀
  exact (hh k).1
theorem p3d (σ: Bool → List Bool) (hp: pr σ)
    (hs: ∃ a: Bool,a ∈ σ a) (hu: (σ false).length ≠ (σ true).length)
    (k: ℕ) (hk: 0 < k) :
    (p3 σ k false).length ≠ (p3 σ k true).length:=by
  intro he
  have hD: p0g σ k = 0:=by rw [p4n,he,sub_self]
  have h₁: p0g σ 1 ≠ 0:=by
    rw [p4n,p07,p07]
    omega
  have hmem: true ∈ p3 σ k false:=by
    have hh:=apwPowerImage_cross_true σ hp hs (k-1)
    rwa [show k-1+1=k by omega] at hh
  have hc: 0 < (p3 σ k false).count true:=List.count_pos_iff.mpr hmem
  have hC: p19 σ k 0 1 false ≠ 0:=by
    rw [apwWeight_cross_count]
    unfold pe
    omega
  have hid:=apwLengthDiff_cross_identity σ k
  rw [hD,mul_zero] at hid
  exact (mul_ne_zero h₁ hC) hid.symm
lemma p6b (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    ((p3 σ (k+1) a).length: ℤ) =
      pe (p3 σ k) false a * ((σ false).length: ℤ) +
      pe (p3 σ k) true a * ((σ true).length: ℤ):=by
  change ((pg σ (p3 σ k a)).length: ℤ) = _
  rw [p0m]
  unfold pe
  push_cast <;> rfl
lemma p9E (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    p0g σ 1 * pe (p3 σ k) true a =
      ((p3 σ (k+1) a).length: ℤ) -
      ((σ false).length: ℤ) * ((p3 σ k a).length: ℤ):=by
  rw [p4n,p07,p07,p6b]
  rw [← p2E σ k a]
  unfold p19
  ring
lemma p9b (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    p0g σ 1 * pe (p3 σ k) false a =
      ((σ true).length: ℤ) * ((p3 σ k a).length: ℤ) -
      ((p3 σ (k+1) a).length: ℤ):=by
  rw [p4n,p07,p07,p6b]
  rw [← p2E σ k a]
  unfold p19
  ring
lemma apwInc_length_divisibility (σ: Bool → List Bool) (m k: ℕ)
    (h: ∀ a: Bool,(m: ℤ) ∣ ((p3 σ k a).length: ℤ))
    (h': ∀ a: Bool,(m: ℤ) ∣ ((p3 σ (k+1) a).length: ℤ)) :
    ∀ i j: Bool,(m: ℤ) ∣ p0g σ 1 * pe (p3 σ k) i j:=by
  intro i j
  cases i
  · rw [p9b]
    exact dvd_sub (dvd_mul_of_dvd_right (h j) _) (h' j)
  · rw [p9E]
    exact dvd_sub (h' j) (dvd_mul_of_dvd_right (h j) _)
lemma p8S (u: ℕ → Bool) (N: ℕ)
    (h: ∀ i j: ℕ,N ≤ i → N ≤ j → u i = u j → u (i+1) = u (j+1)) :
    p0 u:=by
  have hr: ∃ s d: ℕ,N ≤ s ∧ 0 < d ∧ u s = u (s+d):=by
    by_cases he: u N = u (N+1)
    · exact ⟨N,1,le_rfl,by decide,he⟩
    · by_cases he': u N = u (N+2)
      · exact ⟨N,2,le_rfl,by decide,he'⟩
      · have hh: u (N+1) = u (N+2):=by
          cases h₀: u N <;> cases h₁: u (N+1) <;> cases h₂: u (N+2) <;> simp_all
        exact ⟨N+1,1,by omega,by decide,hh⟩
  obtain ⟨s,d,hs,hd,he⟩:=hr
  have hh: ∀ n: ℕ,u (s+n) = u (s+d+n):=by
    intro n
    induction n with
    | zero=>simpa using he
    | succ n ih =>
      have h':=h (s+n) (s+d+n) (by omega) (by omega) ih
      simpa only [Nat.add_assoc,Nat.succ_eq_add_one] using h'
  refine ⟨s,d,hd,?_⟩
  intro n hn
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hn
  rw [hr]
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (hh r).symm
lemma p8T (u: ℕ → Bool) (ha: ¬ p0 u) (N: ℕ) :
    ∃ i j: ℕ,N ≤ i ∧ N ≤ j ∧ u i = u j ∧ u (i+1) ≠ u (j+1):=by
  by_contra hn
  apply ha
  apply p8S u N
  intro i j hi hj he
  by_contra hne
  exact hn ⟨i,j,hi,hj,he,hne⟩
lemma p8t (a b c: Bool) (h: a ≠ b): c = a ∨ c = b:=by
  cases a <;> cases b <;> cases c <;> simp_all
lemma p0X (τ: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 τ u) (i j L: ℕ) (he: u i = u j)
    (hL: L ≤ (τ (u i)).length) :
    pc u u (p4 τ u i) (p4 τ u j) L:=by
  intro r hr
  have hi:=p29 τ u hf i r (by omega: r < (τ (u i)).length)
  have hj:=p29 τ u hf j r (by rw [← he]; omega)
  rw [hi,hj]
  simp only [he]
lemma p7U (τ: Bool → List Bool) (u: ℕ → Bool)
    (hτ: ∀ a,τ a ≠ []) (hf: p6 τ u) (ha: ¬ p0 u)
    (m L N: ℕ)
    (hsep: ∀ s t: ℕ,N ≤ s → N ≤ t → pc u u s t L →
      (m: ℤ) ∣ (s: ℤ) - (t: ℤ))
    (hL: ∀ a,L ≤ (τ a).length): ∀ a,(m: ℤ) ∣ ((τ a).length: ℤ):=by
  let B: ℕ → ZMod m:=fun n=>(p4 τ u n: ZMod m)
  have hB: ∀ i j: ℕ,N ≤ i → N ≤ j → u i = u j → B i = B j:=by
    intro i j hi hj he
    have hi':=p6r τ u hτ i
    have hj':=p6r τ u hτ j
    have hw:=p0X τ u hf i j L he (hL (u i))
    have hd:=hsep _ _ (hi.trans hi') (hj.trans hj') hw
    simpa only [B,Int.cast_natCast] using apw_residue_cast_eq m _ _ hd
  have hBs: ∀ i: ℕ,B (i+1) = B i + ((τ (u i)).length: ZMod m):=by
    intro i
    simp only [B,px,Nat.cast_add]
  obtain ⟨i,j,hi,hj,he,hne⟩:=p8T u ha N
  have heq: B (i+1) = B (j+1):=by
    rw [hBs i,hBs j,hB i j hi hj he,he]
  have hall: ∀ r: ℕ,N ≤ r → B r = B (i+1):=by
    intro r hr
    rcases p8t (u (i+1)) (u (j+1)) (u r) hne with h | h
    · exact hB r (i+1) hr (by omega) h
    · exact (hB r (j+1) hr (by omega) h).trans heq.symm
  intro a
  obtain ⟨r,hr,her⟩:=pP u ha a N
  have hz: B (r+1) = B r:=(hall (r+1) (by omega)).trans (hall r hr).symm
  rw [hBs r,her] at hz
  have hzero: ((τ a).length: ZMod m) = 0:=by
    have hh: B r + ((τ a).length: ZMod m) = B r + 0:=by simpa using hz
    exact add_left_cancel hh
  have hd:=apw_zmod_eq_dvd m ((τ a).length: ℤ) 0 (by simpa using hzero)
  simpa only [sub_zero] using hd
theorem p2G (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (m: ℕ) (hm: pk u m) :
    ∃ K: ℕ,∀ k: ℕ,K ≤ k → ∀ a,(m: ℤ) ∣ ((p3 σ k a).length: ℤ):=by
  obtain ⟨L,N,hsep⟩:=hm
  obtain ⟨K,hK⟩:=p1l σ hσ hp L
  refine ⟨K,?_⟩
  intro k hk
  exact p7U (p3 σ k) u
    (p0b σ hσ k) (pz σ u hf k) ha m L N hsep (hK k hk)
theorem apwPrimitive_cyclic_lengths (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (m: ℕ) (hm: Nonempty (ApwCyclicPhase u m)) :
    ∃ K: ℕ,∀ k: ℕ,K ≤ k → ∀ a,(m: ℤ) ∣ ((p3 σ k a).length: ℤ):=by
  obtain ⟨φ⟩:=hm
  exact p2G σ u hσ hp hf ha m
    (p3Q u (pv σ u hp hf) m φ)
def p2x (σ: Bool → List Bool): Prop :=
  ∃ k: ℕ,0 < k ∧ ∀ a: Bool,(2: ℤ) ∣ ((p3 σ k a).length: ℤ)
theorem p1G (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (hn: ¬ p2x σ): ¬ pk u 2:=by
  intro hm
  obtain ⟨K,hK⟩:=p2G σ u hσ hp hf ha 2 hm
  exact hn ⟨K+1,by omega,hK (K+1) (by omega)⟩
theorem p6c (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (m: ℕ) (hm: Nonempty (ApwCyclicPhase u m)) :
    ∃ K: ℕ,∀ k: ℕ,K ≤ k → ∀ i j: Bool,
      (m: ℤ) ∣ p0g σ 1 * pe (p3 σ k) i j:=by
  obtain ⟨K,hK⟩:=apwPrimitive_cyclic_lengths σ u hσ hp hf ha m hm
  exact ⟨K,fun k hk=>apwInc_length_divisibility σ m k (hK k hk) (hK (k+1) (by omega))⟩
def pF (u: ℕ → Bool) (x: ℤ → Bool): Prop :=
  pl u x ∧ ∀ i: ℕ,x (i:ℤ) = u i
def p4y (u v: ℕ → Bool) (d: ℕ): Prop :=
  ∃ x y: ℤ → Bool,pF v x ∧ pF v y ∧
    (∀ i: ℤ,-(d:ℤ) ≤ i → x i = y i) ∧ x (-(d:ℤ)-1) ≠ y (-(d:ℤ)-1) ∧
    pl u x ∧ pl u y
lemma p2y {u: ℕ → Bool} {x y: ℤ → Bool}
    (hx: pF u x) (hy: pF u y): pE x y:=by
  refine ⟨0,?_⟩
  intro i hi
  have he: (i.toNat:ℤ) = i:=by omega
  rw [← he]
  exact (hx.2 _).trans (hy.2 _).symm
lemma apwExtension_tail_special {u v: ℕ → Bool} {d: ℕ}
    (h: p4y u v d): ∃ w: ℕ → Bool,p1W u w ∧
      ∀ n: ℕ,w (d+n) = v n:=by
  obtain ⟨x,y,hx,hy,he,hne,hxl,hyl⟩:=h
  let w: ℕ → Bool:=fun n=>x (-(d:ℤ)+(n:ℤ))
  refine ⟨w,?_,?_⟩
  · refine ⟨pN x (-(d:ℤ)),pN y (-(d:ℤ)),pT hxl _,
      pT hyl _,?_,?_⟩
    · intro i
      exact ⟨rfl,(he _ (by omega)).symm⟩
    · simpa only [pN,sub_eq_add_neg] using hne
  · intro n
    dsimp [w]
    rw [show -(d:ℤ)+((d:ℤ)+(n:ℤ))=(n:ℤ) by omega]
    exact hx.2 n
lemma apw_tail_depth_distinct {v w: ℕ → Bool} (ha: ¬ p0 v)
    (d e: ℕ) (hne: d ≠ e) (hd: ∀ n,w (d+n)=v n)
    (he: ∀ n,w (e+n)=v n): False:=by
  apply ha
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨0,e-d,by omega,?_⟩
    intro n _
    have hh:=hd (n+(e-d))
    rw [show d+(n+(e-d))=e+n by omega,he n] at hh
    exact hh.symm
  · refine ⟨0,d-e,by omega,?_⟩
    intro n _
    have hh:=he (n+(d-e))
    rw [show e+(n+(d-e))=d+n by omega,hd n] at hh
    exact hh.symm
theorem p8f (u v: ℕ → Bool)
    (hu: p5 u) (hc: p02 u)
    (ha: ¬ p0 v) :
    ∃ B: ℕ,∀ d: ℕ,p4y u v d → d ≤ B:=by
  classical
  obtain ⟨C,hC⟩:=p53 u hu hc
  by_contra hn
  have h: ∀ N: ℕ,∃ d: ℕ,N < d ∧ p4y u v d:=by
    intro N
    by_contra hN
    apply hn
    refine ⟨N,?_⟩
    intro d hd
    by_contra hle
    exact hN ⟨d,by omega,hd⟩
  let f:=fun n: ℕ=>Classical.choose (h n)
  have hf: ∀ n,n < f n ∧ p4y u v (f n):=fun n=>Classical.choose_spec (h n)
  let d: ℕ → ℕ:=Nat.rec (f 0) (fun _ z=>f z)
  have hstep: ∀ n,d n < d (n+1):=fun n=>(hf (d n)).1
  have hdi: Function.Injective d:=(strictMono_nat_of_lt_succ hstep).injective
  have hd: ∀ n,p4y u v (d n):=by
    intro n
    cases n with
    | zero=>exact (hf 0).2
    | succ n=>exact (hf (d n)).2
  have hw:=fun n=>apwExtension_tail_special (hd n)
  let w:=fun n: ℕ=>Classical.choose (hw n)
  have hws: ∀ n,p1W u (w n):=fun n=>(Classical.choose_spec (hw n)).1
  have hwt: ∀ n j,w n (d n+j)=v j:=fun n=>(Classical.choose_spec (hw n)).2
  have hwi: Function.Injective w:=by
    intro i j he
    by_contra hij
    have hne: d i ≠ d j:=fun hh=>hij (hdi hh)
    have h': ∀ n,w i (d j+n)=v n:=by
      intro n
      rw [he]
      exact hwt j n
    exact apw_tail_depth_distinct ha (d i) (d j) hne (hwt i) h'
  have hh:=hC (C+1) (fun i=>w i.val) (fun i j he=>Fin.ext (hwi he)) (fun i=>hws i.val)
  omega
lemma p8g {u: ℕ → Bool} {x y: ℤ → Bool}
    (hx: pF u x) (hy: pF u y) (hne: x ≠ y) :
    ∃ d: ℕ,p4y u u d ∧ x (-(d:ℤ)-1) ≠ y (-(d:ℤ)-1):=by
  obtain ⟨j,hj,he⟩:=p2k (p2y hx hy) hne
  have hj': j < 0:=by
    by_contra hn
    have h:=(p2y hx hy)
    have hh: x j = y j:=by
      have hc: (j.toNat:ℤ)=j:=by omega
      rw [← hc]
      exact (hx.2 _).trans (hy.2 _).symm
    exact hj hh
  let d:=(-j-1).toNat
  have hd: -(d:ℤ)-1=j:=by dsimp [d]; omega
  refine ⟨d,⟨x,y,hx,hy,?_,?_,hx.1,hy.1⟩,?_⟩
  · intro i hi
    exact he i (by omega)
  · rwa [hd]
  · rwa [hd]
theorem apwExtension_finite_window (u: ℕ → Bool) (hu: p5 u)
    (hc: p02 u) (ha: ¬ p0 u) :
    ∃ B: ℕ,∀ x y: ℤ → Bool,pF u x → pF u y →
      (∀ i: ℤ,-((B+1:ℕ):ℤ) ≤ i → i < 0 → x i = y i) → x=y:=by
  obtain ⟨B,hB⟩:=p8f u u hu hc ha
  refine ⟨B,?_⟩
  intro x y hx hy he
  by_contra hne
  obtain ⟨d,hd,hdis⟩:=p8g hx hy hne
  exact hdis (he _ (by have h:=hB d hd; omega) (by omega))
theorem apw_legal_pair_compactness (u: ℕ → Bool) (X Y: ℕ → ℤ → Bool)
    (hX: ∀ n,pl u (X n)) (hY: ∀ n,pl u (Y n)) :
    ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧
      ∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧ ∀ i: ℤ,i.natAbs < K →
        X n i=x i ∧ Y n i=y i:=by
  obtain ⟨z,hz⟩:=p4r (fun n i=>(X n i,Y n i))
  let x:=fun i=>(z i).1
  let y:=fun i=>(z i).2
  have hxy: ∀ K N: ℕ,∃ n: ℕ,N ≤ n ∧ ∀ i: ℤ,i.natAbs < K →
      X n i=x i ∧ Y n i=y i:=by
    intro K N
    obtain ⟨n,hn,he⟩:=hz K N
    exact ⟨n,hn,fun i hi=> ⟨congrArg Prod.fst (he i hi),congrArg Prod.snd (he i hi)⟩⟩
  refine ⟨x,y,?_,?_,hxy⟩
  · intro a L
    obtain ⟨n,_,he⟩:=hxy (a.natAbs+L+1) 0
    obtain ⟨s,hs⟩:=hX n a L
    exact ⟨s,fun i hi=>((he _ (p63 a L i hi)).1).symm.trans (hs i hi)⟩
  · intro a L
    obtain ⟨n,_,he⟩:=hxy (a.natAbs+L+1) 0
    obtain ⟨s,hs⟩:=hY n a L
    exact ⟨s,fun i hi=>((he _ (p63 a L i hi)).2).symm.trans (hs i hi)⟩
lemma apw_legal_finite_branch (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) (L: ℕ) :
    ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧
      x (-1) ≠ y (-1) ∧ ∀ i: ℕ,i < L → x (i:ℤ)=y (i:ℤ):=by
  classical
  obtain ⟨z,hz,_⟩:=p0i u hu
  obtain ⟨D,hD⟩:=p1i hu hz hz 0 L
  obtain ⟨t,_,ht⟩:=hD 1
  let p:=t+1
  have hp: 0 < p:=by dsimp [p]; omega
  have he: ∀ i: ℕ,i < L → z (i:ℤ)=z ((i:ℤ)+(p:ℤ)):=by
    intro i hi
    have h:=ht i hi
    change z (0+(i:ℤ))=z (1+(t:ℤ)+(i:ℤ)) at h
    simpa only [zero_add,show 1+(t:ℤ)+(i:ℤ)=(i:ℤ)+(p:ℤ) by dsimp [p]; omega] using h
  have hex: ∃ k: ℕ,z (-(k:ℤ)-1) ≠ z (-(k:ℤ)-1+(p:ℤ)):=by
    by_contra hn
    apply p2d hu ha hz p hp (-1)
    intro i hi
    by_contra hne
    have hh: -(((-i-1).toNat:ℕ):ℤ)-1=i:=by omega
    exact hn ⟨(-i-1).toNat,by rw [hh]; exact Ne.symm hne⟩
  let k:=Nat.find hex
  have hk:=Nat.find_spec hex
  let x:=pN z (-(k:ℤ))
  let y:=pN z (-(k:ℤ)+(p:ℤ))
  refine ⟨x,y,pT hz _,pT hz _,?_,?_⟩
  · change z (-(k:ℤ)+(-1)) ≠ z (-(k:ℤ)+(p:ℤ)+(-1))
    simpa only [show -(k:ℤ)+(-1)=-(k:ℤ)-1 by ring,
      show -(k:ℤ)+(p:ℤ)+(-1)=-(k:ℤ)-1+(p:ℤ) by ring] using hk
  · intro i hi
    change z (-(k:ℤ)+(i:ℤ))=z (-(k:ℤ)+(p:ℤ)+(i:ℤ))
    by_cases hki: k ≤ i
    · have hh:=he (i-k) (by omega)
      rw [show ((i-k:ℕ):ℤ)=-(k:ℤ)+(i:ℤ) by omega,
        show -(k:ℤ)+(i:ℤ)+(p:ℤ)=-(k:ℤ)+(p:ℤ)+(i:ℤ) by ring] at hh
      exact hh
    · by_contra hne
      have hh: -((k-i-1:ℕ):ℤ)-1=-(k:ℤ)+(i:ℤ):=by omega
      have hbad: z (-((k-i-1:ℕ):ℤ)-1) ≠ z (-((k-i-1:ℕ):ℤ)-1+(p:ℤ)):=by
        rw [hh,show -(k:ℤ)+(i:ℤ)+(p:ℤ)=-(k:ℤ)+(p:ℤ)+(i:ℤ) by ring]
        exact hne
      have hmin: k ≤ k-i-1:=Nat.find_min' hex hbad
      omega
theorem apw_legal_asymptotic_pair (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u): ∃ x y: ℤ → Bool,
      pl u x ∧ pl u y ∧ x (-1) ≠ y (-1) ∧
      ∀ i: ℕ,x (i:ℤ)=y (i:ℤ):=by
  classical
  have h:=fun L=>apw_legal_finite_branch u hu ha L
  choose X Y hX hY hne he using h
  obtain ⟨x,y,hx,hy,hxy⟩:=apw_legal_pair_compactness u X Y hX hY
  refine ⟨x,y,hx,hy,?_,?_⟩
  · obtain ⟨n,_,hw⟩:=hxy 2 0
    have hh:=hw (-1) (by decide)
    intro h'
    exact hne n (hh.1.trans (h'.trans hh.2.symm))
  · intro i
    obtain ⟨n,hn,hw⟩:=hxy (i+1) (i+1)
    have hh:=hw (i:ℤ) (by simpa)
    exact hh.1.symm.trans ((he n i (by omega)).trans hh.2)
lemma apw_decimation_isolate {x y: ℤ → Bool} (hR: pE x y)
    (hL: p0s x y) (d: ℤ) (hd: x d ≠ y d)
    (g: Bool → Bool) (hg: Function.Injective g) :
    ∃ k: ℕ,let X:=pL (p0u g k) ((2:ℤ)^k) d x
             let Y:=pL (p0u g k) ((2:ℤ)^k) d y
             X 0 ≠ Y 0 ∧ ∀ i: ℤ,i ≠ 0 → X i=Y i:=by
  obtain ⟨A,hA⟩:=hL
  obtain ⟨B,hB⟩:=hR
  let k:=(A-d).natAbs+(B-d).natAbs+2
  have hk: k ≤ 2^k:=by have h:=pU 2 (by decide) k; omega
  have hp: (k:ℤ) ≤ (2:ℤ)^k:=by exact_mod_cast hk
  have hAk: (A-d).natAbs < k:=by dsimp [k]; omega
  have hBk: (B-d).natAbs < k:=by dsimp [k]; omega
  have hAb:=(p0Q (A-d) k hAk).1
  have hBb:=(p0Q (B-d) k hBk).2
  have hlow: -(k:ℤ)+d ≤ A:=by omega
  have hhigh: B ≤ (k:ℤ)+d:=by omega
  refine ⟨k,?_,?_⟩
  · intro he
    apply hd
    exact p3m g hg k (by simpa [pL] using he)
  · intro i hi
    apply congrArg (p0u g k)
    change x ((2:ℤ)^k*i+d)=y ((2:ℤ)^k*i+d)
    by_cases hpos: 0 < i
    · apply hB
      have hm: (2:ℤ)^k ≤ (2:ℤ)^k*i:=by
        simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ i by omega) (by positivity: 0 ≤ (2:ℤ)^k)
      have hstep: (k:ℤ) ≤ (2:ℤ)^k*i:=hp.trans hm
      exact hhigh.trans (by simpa only [add_comm] using add_le_add_right hstep d)
    · apply hA
      have hm: (2:ℤ)^k*i ≤ -(2:ℤ)^k:=by
        simpa using mul_le_mul_of_nonneg_left (show i ≤ (-1:ℤ) by omega) (by positivity: 0 ≤ (2:ℤ)^k)
      have hstep: (2:ℤ)^k*i ≤ -(k:ℤ):=hm.trans (neg_le_neg hp)
      exact (show (2:ℤ)^k*i+d ≤ -(k:ℤ)+d by
        simpa only [add_comm] using add_le_add_right hstep d).trans hlow
theorem apw_decimation_singleton (u: ℕ → Bool) (hu: p5 u)
    (hc: p02 u) (ha: ¬ p0 u) (hn: ¬ pk u 2)
    (g: Bool → Bool) (hg: Function.Injective g)
    (hz: ∀ x: ℤ → Bool,pl u x → pl u (pL g 2 0 x)) :
    ∃ x y: ℤ → Bool,pl u x ∧ pl u y ∧ x 0 ≠ y 0 ∧
      ∀ i: ℤ,i ≠ 0 → x i=y i:=by
  obtain ⟨x,y,hx,hy,hne,he⟩:=apw_legal_asymptotic_pair u hu ha
  have hR: pE x y:=by
    refine ⟨0,?_⟩
    intro i hi
    have hh: (i.toNat:ℤ)=i:=by omega
    rw [← hh]
    exact he _
  have hL:=p3E u hu hc ha hn g hg hz hx hy hR
  obtain ⟨k,hk⟩:=apw_decimation_isolate hR hL (-1) hne g hg
  exact ⟨_,_,p1k hz hx k (-1),p1k hz hy k (-1),hk⟩
lemma apwExtension_dyadic (u: ℕ → Bool) (hu: p5 u)
    (hn: ¬ pk u 2)
    (hr: ∀ n,bit u n = bit u (2*n+1)+bit u (2*n+2))
    {x: ℤ → Bool} (hx: pF u x) :
    pF u (p0q (fun a b: Bool=>a != b) x):=by
  refine ⟨p6G hu hn (p5q u hr) hx.1,?_⟩
  intro n
  have h₁:=hx.2 (2*n+1)
  have h₂:=hx.2 (2*n+2)
  push_cast at h₁ h₂
  change (x (2*(n:ℤ)+1) != x (2*(n:ℤ)+2))=u n
  rw [h₁,h₂]
  exact (pZ u hr n).symm
lemma p3T (u: ℕ → Bool) (h0: u 0=true)
    {x: ℤ → Bool} (hx: pF u x) :
    p0q (fun a b: Bool=>a != b) x (-1) = !(x (-1)):=by
  have h:=hx.2 0
  change x 0=u 0 at h
  rw [h0] at h
  change (x (2*(-1)+1) != x (2*(-1)+2)) = !(x (-1))
  rw [show (2*(-1)+1:ℤ) = -1 by norm_num,show (2*(-1)+2:ℤ) = 0 by norm_num,h]
  cases x (-1) <;> rfl
theorem apwExtension_dyadic_pair (u: ℕ → Bool) (hu: p5 u)
    (hn: ¬ pk u 2) (h0: u 0=true)
    (hr: ∀ n,bit u n = bit u (2*n+1)+bit u (2*n+2))
    (hunique: ∀ x y: ℤ → Bool,pF u x → pF u y → x (-1)=y (-1) → x=y) :
    ∃ x y: ℤ → Bool,pF u x ∧ pF u y ∧ x (-1) ≠ y (-1) ∧
      p0q (fun a b: Bool=>a != b) x=y ∧
      p0q (fun a b: Bool=>a != b) y=x:=by
  obtain ⟨x,hx,hxt⟩:=p0i u hu
  have hX: pF u x:= ⟨hx,hxt⟩
  let y:=p0q (fun a b: Bool=>a != b) x
  have hY: pF u y:=apwExtension_dyadic u hu hn hr hX
  have hy: y (-1)= !(x (-1)):=p3T u h0 hX
  refine ⟨x,y,hX,hY,?_,rfl,?_⟩
  · rw [hy]
    cases x (-1) <;> decide
  · apply hunique _ _ (apwExtension_dyadic u hu hn hr hY) hX
    rw [p3T u h0 hY,hy]
    simp
lemma p6A {α: Type*} {x y: ℤ → α}
    (h: p0s x y) (hne: x ≠ y) :
    ∃ d: ℤ,x d ≠ y d ∧ ∀ i: ℤ,i < d → x i=y i:=by
  obtain ⟨B,hB⟩:=h
  have hR: pE (fun i=>x (-i)) (fun i=>y (-i)) :=
    ⟨-B,fun i hi=>hB (-i) (by omega)⟩
  have hne': (fun i: ℤ=>x (-i)) ≠ (fun i: ℤ=>y (-i)):=by
    intro he
    apply hne
    funext i
    simpa using congrFun he (-i)
  obtain ⟨d,hd,he⟩:=p2k hR hne'
  refine ⟨-d,hd,?_⟩
  intro i hi
  simpa using he (-i) (by omega)
lemma apw_dyadic_pair_support {x y: ℤ → Bool} (hL: p0s x y)
    (hne: x ≠ y)
    (hx: p0q (fun a b: Bool=>a != b)
      (p0q (fun a b: Bool=>a != b) x)=x)
    (hy: p0q (fun a b: Bool=>a != b)
      (p0q (fun a b: Bool=>a != b) y)=y) :
    ∀ i: ℤ,i < -2 → x i=y i:=by
  obtain ⟨d,hd,he⟩:=p6A hL hne
  have hdb: -2 ≤ d:=by
    by_contra hn
    apply hd
    have hx':=congrFun hx d
    have hy':=congrFun hy d
    simp only [p0q] at hx' hy'
    calc
      x d = ((x (2*(2*d+1)+1) != x (2*(2*d+1)+2)) !=
          (x (2*(2*d+2)+1) != x (2*(2*d+2)+2))):=hx'.symm
      _ = ((y (2*(2*d+1)+1) != y (2*(2*d+1)+2)) !=
          (y (2*(2*d+2)+1) != y (2*(2*d+2)+2))):=by
        rw [he (2*(2*d+1)+1) (by omega),he (2*(2*d+1)+2) (by omega),
          he (2*(2*d+2)+1) (by omega),he (2*(2*d+2)+2) (by omega)]
      _ = y d:=hy'
  intro i hi
  exact he i (by omega)
lemma apwExtension_pair_support (u: ℕ → Bool) {x y: ℤ → Bool}
    (hx: pF u x) (hy: pF u y)
    (hne: x (-1) ≠ y (-1)) (hL: p0s x y)
    (hT: p0q (fun a b: Bool=>a != b) x=y)
    (hT': p0q (fun a b: Bool=>a != b) y=x) :
    ∀ i: ℤ,i ≠ -1 → i ≠ -2 → x i=y i:=by
  have hne': x ≠ y:=fun he=>hne (congrFun he (-1))
  have hx': p0q (fun a b: Bool=>a != b)
      (p0q (fun a b: Bool=>a != b) x)=x:=by rw [hT,hT']
  have hy': p0q (fun a b: Bool=>a != b)
      (p0q (fun a b: Bool=>a != b) y)=y:=by rw [hT',hT]
  intro i hi hj
  by_cases h: i < -2
  · exact apw_dyadic_pair_support hL hne' hx' hy' i h
  · have hi': 0 ≤ i:=by omega
    rw [← show (i.toNat:ℤ)=i by omega]
    exact (hx.2 _).trans (hy.2 _).symm
def p0Z (x: ℤ → Bool): ℕ → Bool:=fun n=>x (-(n:ℤ)-1)
def p8 (σ: Bool → List Bool) (x: ℤ → Bool) (i: ℤ): ℤ :=
  if 0 ≤ i then (p4 σ (fun n: ℕ=>x (n:ℤ)) i.toNat: ℤ)
  else -(p4 σ (p0Z x) (-i).toNat: ℤ)
lemma p0M (σ: Bool → List Bool) (x: ℤ → Bool) (n: ℕ) :
    p8 σ x (n:ℤ) = (p4 σ (fun n: ℕ=>x (n:ℤ)) n: ℤ):=by
  simp [p8]
lemma pW (σ: Bool → List Bool) (x: ℤ → Bool) :
    p8 σ x 0 = 0:=by
  simp [p8,p0B]
lemma p3r (σ: Bool → List Bool) (x: ℤ → Bool) (n: ℕ) :
    p8 σ x (-(n:ℤ)) = -(p4 σ (p0Z x) n: ℤ):=by
  cases n with
  | zero=>simp [pW,p0B]
  | succ n =>
    unfold p8
    rw [if_neg (by omega)]
    rw [show (-(-((n+1:ℕ):ℤ))).toNat=n+1 by omega]
lemma pQ (σ: Bool → List Bool) (x: ℤ → Bool) (i: ℤ) :
    p8 σ x (i+1) = p8 σ x i + ((σ (x i)).length:ℤ):=by
  by_cases hi: 0 ≤ i
  · let n:=i.toNat
    have hn: (n:ℤ)=i:=by dsimp [n]; omega
    rw [← hn,show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast; ring,
      p0M,p0M,px]
    push_cast <;> rfl
  · let n:=(-i-1).toNat
    have hn: i=-((n+1:ℕ):ℤ):=by dsimp [n]; omega
    rw [hn,show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by push_cast; ring,
      p3r,p3r,px]
    have he: p0Z x n=x (-((n+1:ℕ):ℤ)):=by unfold p0Z; congr 1 <;> omega
    rw [he]
    push_cast
    ring
lemma p32 (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []) (i: ℤ) (n: ℕ) :
    p8 σ x i + (n:ℤ) ≤ p8 σ x (i+(n:ℤ)):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [show i+((n+1:ℕ):ℤ)=i+(n:ℤ)+1 by push_cast; ring,pQ]
    have hp:=List.length_pos_iff.mpr (hσ (x (i+(n:ℤ))))
    omega
lemma p0h (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []): StrictMono (p8 σ x):=by
  intro i j hij
  let n:=(j-i).toNat
  have hn: i+(n:ℤ)=j:=by dsimp [n]; omega
  have hp: 0<n:=by dsimp [n]; omega
  have h:=p32 σ x hσ i n
  rw [hn] at h
  omega
lemma p0W (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []) (i: ℤ) :
    ∃ j: ℤ,p8 σ x j ≤ i ∧ i < p8 σ x (j+1):=by
  by_cases hi: 0 ≤ i
  · obtain ⟨j,hj,hj'⟩:=p09 σ (fun n: ℕ=>x (n:ℤ)) hσ i.toNat
    refine ⟨(j:ℤ),?_,?_⟩
    · rw [p0M]; omega
    · rw [show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast; ring,p0M]; omega
  · obtain ⟨j,hj,hj'⟩:=p09 σ (p0Z x) hσ (-i-1).toNat
    refine ⟨-((j+1:ℕ):ℤ),?_,?_⟩
    · rw [p3r]; omega
    · rw [show -((j+1:ℕ):ℤ)+1=-(j:ℤ) by push_cast; ring,p3r]; omega
lemma p2R (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []) {i j k: ℤ}
    (hj: p8 σ x j ≤ i ∧ i < p8 σ x (j+1))
    (hk: p8 σ x k ≤ i ∧ i < p8 σ x (k+1)): j=k:=by
  have hm:=(p0h σ x hσ).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h':=hm (show j+1≤k by omega)
    omega
  · have h':=hm (show k+1≤j by omega)
    omega
noncomputable def p5c (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []) (i: ℤ): ℤ:=Classical.choose (p0W σ x hσ i)
lemma p4q (σ: Bool → List Bool) (x: ℤ → Bool)
    (hσ: ∀ a,σ a ≠ []) (i: ℤ) :
    p8 σ x (p5c σ x hσ i) ≤ i ∧
      i < p8 σ x (p5c σ x hσ i+1) :=
  Classical.choose_spec (p0W σ x hσ i)
noncomputable def pa (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (x: ℤ → Bool) (i: ℤ): Bool :=
  let j:=p5c σ x hσ i
  let n:=(i-p8 σ x j).toNat
  if h: n < (σ (x j)).length then (σ (x j))[n] else false
lemma p0A (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (x: ℤ → Bool) (j: ℤ) (n: ℕ) (hn: n < (σ (x j)).length) :
    pa σ hσ x (p8 σ x j+(n:ℤ)) = (σ (x j))[n]:=by
  have hb: p8 σ x j ≤ p8 σ x j+(n:ℤ) ∧
      p8 σ x j+(n:ℤ) < p8 σ x (j+1):=by
    rw [pQ]; omega
  have he:=p2R σ x hσ (p4q σ x hσ (p8 σ x j+(n:ℤ))) hb
  unfold pa
  dsimp only
  rw [he,show (p8 σ x j+(n:ℤ)-p8 σ x j).toNat=n by omega,dif_pos hn]
lemma p14 (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (u: ℕ → Bool) (hf: p6 σ u) (x: ℤ → Bool)
    (hx: ∀ n: ℕ,x (n:ℤ)=u n) (i: ℕ): pa σ hσ x (i:ℤ)=u i:=by
  obtain ⟨j,hj,hj'⟩:=p09 σ u hσ i
  let n:=i-p4 σ u j
  have hn: n < (σ (u j)).length:=by rw [px] at hj'; dsimp [n]; omega
  have he: (fun n: ℕ=>x (n:ℤ))=u:=funext hx
  have hb: p8 σ x (j:ℤ)+(n:ℤ)=(i:ℤ):=by
    rw [p0M,he]; dsimp [n]; omega
  have hn': n < (σ (x (j:ℤ))).length:=by rwa [hx]
  have hh:=p0A σ hσ x (j:ℤ) n hn'
  rw [hb] at hh
  have hu:=p29 σ u hf j n hn
  have hs: p4 σ u j+n=i:=by dsimp [n]; omega
  rw [hs] at hu
  rw [hh,hu]
  exact List.getElem_of_eq (congrArg σ (hx j)) hn'
lemma p8N (σ: Bool → List Bool) (x y: ℤ → Bool)
    (a b: ℤ) (N: ℕ) (h: p1d x y a b N) (n: ℕ) (hn: n≤N) :
    p8 σ x (a+(n:ℤ))-p8 σ x a =
      p8 σ y (b+(n:ℤ))-p8 σ y b:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    have he:=ih (by omega)
    have hl:=h n (by omega)
    rw [show a+((n+1:ℕ):ℤ)=a+(n:ℤ)+1 by push_cast; ring,
      show b+((n+1:ℕ):ℤ)=b+(n:ℤ)+1 by push_cast; ring,
      pQ,pQ,hl]
    omega
lemma p7j (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (x y: ℤ → Bool) (a b: ℤ) (N: ℕ) (h: p1d x y a b N)
    (i: ℤ) (hi: 0 ≤ i)
    (hi': i < p8 σ x (a+(N:ℤ))-p8 σ x a) :
    pa σ hσ x (p8 σ x a+i) =
      pa σ hσ y (p8 σ y b+i):=by
  obtain ⟨j,hj,hj'⟩:=p0W σ x hσ (p8 σ x a+i)
  have hm:=p0h σ x hσ
  have ha: a≤j:=by
    by_contra hn
    have hh:=hm.monotone (show j+1≤a by omega)
    omega
  have hb: j<a+(N:ℤ):=by
    by_contra hn
    have hh:=hm.monotone (show a+(N:ℤ)≤j by omega)
    omega
  let n:=(j-a).toNat
  have hn: n<N:=by dsimp [n]; omega
  have he: a+(n:ℤ)=j:=by dsimp [n]; omega
  have hc:=p8N σ x y a b N h n (by omega)
  rw [he] at hc
  have hl:=h n hn
  rw [he] at hl
  let r:=(p8 σ x a+i-p8 σ x j).toNat
  have hr: r<(σ (x j)).length:=by
    rw [pQ] at hj'
    dsimp [r]; omega
  have hr': r<(σ (y (b+(n:ℤ)))).length:=by rwa [← hl]
  have hx:=p0A σ hσ x j r hr
  have hy:=p0A σ hσ y (b+(n:ℤ)) r hr'
  rw [show p8 σ x j+(r:ℤ)=p8 σ x a+i by dsimp [r]; omega] at hx
  rw [show p8 σ y (b+(n:ℤ))+(r:ℤ)=p8 σ y b+i by dsimp [r]; omega] at hy
  rw [hx,hy]
  exact List.getElem_of_eq (congrArg σ hl) hr
lemma p5x (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (u: ℕ → Bool) (hf: p6 σ u) (hu: p5 u)
    (x: ℤ → Bool) (hx: pl u x): pl u (pa σ hσ x):=by
  obtain ⟨z,_,hz⟩:=p0i u hu
  intro a L
  obtain ⟨j,hj,hj'⟩:=p0W σ x hσ a
  obtain ⟨s,hs⟩:=hx j (L+1)
  have hw: p1d x z j (s:ℤ) (L+1):=by
    intro i hi
    have he: (s:ℤ)+(i:ℤ)=((s+i:ℕ):ℤ):=by push_cast; ring
    rw [he,hz]; exact hs i hi
  let r:=(a-p8 σ x j).toNat
  let B:=p4 σ u s
  have he: (fun n: ℕ=>z (n:ℤ))=u:=funext hz
  have hB: p8 σ z (s:ℤ)=(B:ℤ):=by rw [p0M,he]
  refine ⟨B+r,?_⟩
  intro i hi
  have hlen:=p32 σ x hσ (j+1) L
  rw [show j+1+(L:ℤ)=j+((L+1:ℕ):ℤ) by push_cast; ring] at hlen
  have hi': (r:ℤ)+(i:ℤ) < p8 σ x (j+((L+1:ℕ):ℤ))-p8 σ x j:=by
    have hr: (r:ℤ) = a - p8 σ x j:=by dsimp [r]; omega
    rw [hr]
    have hlen': p8 σ x (j+1) + (L:ℤ) ≤
        p8 σ x (j+((L+1:ℕ):ℤ)):=hlen
    have hh: (i:ℤ) < (L:ℤ):=by exact_mod_cast hi
    calc
      a - p8 σ x j + (i:ℤ) <
          p8 σ x (j+1) + (L:ℤ) - p8 σ x j:=by omega
      _ ≤ p8 σ x (j+((L+1:ℕ):ℤ))-p8 σ x j :=
        sub_le_sub_right hlen' _
  have hh:=p7j σ hσ x z j (s:ℤ) (L+1) hw ((r:ℤ)+(i:ℤ)) (by omega) hi'
  rw [hB,show p8 σ x j+((r:ℤ)+(i:ℤ))=a+(i:ℤ) by dsimp [r]; omega,
    show (B:ℤ)+((r:ℤ)+(i:ℤ))=((B+r+i:ℕ):ℤ) by push_cast; ring] at hh
  exact hh.trans (p14 σ hσ u hf z hz (B+r+i))
lemma p5d (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (u: ℕ → Bool) (hf: p6 σ u) (hu: p5 u)
    (x: ℤ → Bool) (hx: pF u x): pF u (pa σ hσ x) :=
  ⟨p5x σ hσ u hf hu x hx.1,p14 σ hσ u hf x hx.2⟩
lemma p8M (σ: Bool → List Bool) (x: ℤ → Bool) (b: ℤ → ℤ)
    (h0: b 0=0) (hs: ∀ i,b (i+1)=b i+((σ (x i)).length:ℤ)) :
    b=p8 σ x:=by
  have hp: ∀ n: ℕ,b (n:ℤ)=p8 σ x (n:ℤ):=by
    intro n
    induction n with
    | zero=>simpa [pW] using h0
    | succ n ih =>
      rw [show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by push_cast; ring,hs,pQ,ih]
  have hn: ∀ n: ℕ,b (-(n:ℤ))=p8 σ x (-(n:ℤ)):=by
    intro n
    induction n with
    | zero=>simpa [pW] using h0
    | succ n ih =>
      have h₁:=hs (-((n+1:ℕ):ℤ))
      have h₂:=pQ σ x (-((n+1:ℕ):ℤ))
      rw [show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by push_cast; ring] at h₁ h₂
      omega
  funext i
  rcases p0Y i with hi | hi
  · rw [hi]; exact hp _
  · rw [hi]; exact hn _
lemma p4K (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (x: ℤ → Bool) (n: ℕ) (hn: n < (σ (x (-1))).length) :
    pa σ hσ x (-((σ (x (-1))).length:ℤ)+(n:ℤ)) = (σ (x (-1)))[n]:=by
  have hb:=pQ σ x (-1)
  rw [show (-1:ℤ)+1=0 by decide,pW] at hb
  have he: p8 σ x (-1)=-((σ (x (-1))).length:ℤ):=by omega
  simpa only [he] using p0A σ hσ x (-1) n hn
def p2O (σ: Bool → List Bool) (x: ℤ → Bool) (i: ℤ): Prop :=
  ∃ j: ℤ,i=p8 σ x j
def ApwRayCut (σ: Bool → List Bool) (u: ℕ → Bool) (n: ℕ): Prop :=
  ∃ j: ℕ,n=p4 σ u j
def p5S (σ: Bool → List Bool) (u: ℕ → Bool): Prop :=
  ∃ R N: ℕ,∀ s t: ℕ,N ≤ s → N ≤ t → pc u u s t (2*R+1) →
    (ApwRayCut σ u (s+R) ↔ ApwRayCut σ u (t+R))
lemma apwRayCut_dvd (σ: Bool → List Bool) (u: ℕ → Bool) (m n: ℕ)
    (h: ∀ a,m ∣ (σ a).length) (hc: ApwRayCut σ u n): (m:ℤ) ∣ (n:ℤ):=by
  obtain ⟨j,rfl⟩:=hc
  induction j with
  | zero=>simp [p0B]
  | succ j ih =>
    rw [px,Nat.cast_add]
    apply dvd_add ih
    exact_mod_cast h (u j)
lemma apwRayCut_near (σ: Bool → List Bool) (u: ℕ → Bool) (hσ: ∀ a,σ a ≠ [])
    (s M: ℕ) (hM: ∀ a,(σ a).length≤M) :
    ∃ d: ℕ,d≤M ∧ ApwRayCut σ u (s+d):=by
  obtain ⟨j,hj,hj'⟩:=p09 σ u hσ s
  let d:=p4 σ u (j+1)-s
  have hh:=hM (u j)
  have he:=px σ u j
  refine ⟨d,by dsimp [d]; omega,j+1,by dsimp [d]; omega⟩
theorem p5W (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hr: p5S σ u) (m: ℕ)
    (hm: ∀ a,m ∣ (σ a).length): pk u m:=by
  obtain ⟨R,N,hR⟩:=hr
  let M:=max (σ false).length (σ true).length
  have hM: ∀ a,(σ a).length≤M:=by intro a; cases a <;> simp [M]
  refine ⟨2*R+1+M,N,?_⟩
  intro s t hs ht he
  obtain ⟨d,hd,hc⟩:=apwRayCut_near σ u hσ (s+R) M hM
  have hw:=p1j he d (2*R+1) (by omega)
  have hc': ApwRayCut σ u (s+d+R):=by rwa [show s+d+R=s+R+d by omega]
  have hc'':=(hR (s+d) (t+d) (by omega) (by omega) hw).mp hc'
  have h₁:=apwRayCut_dvd σ u m (s+d+R) hm hc'
  have h₂:=apwRayCut_dvd σ u m (t+d+R) hm hc''
  have h:=dvd_sub h₁ h₂
  have heq: ((s+d+R: ℕ): ℤ) - ((t+d+R: ℕ): ℤ) = (s: ℤ) - (t: ℤ):=by
    push_cast
    omega
  rw [heq] at h
  exact h
theorem p7P (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hu: p5 u)
    (hr: p5S σ u) (m: ℕ) (hm: ∀ a,m ∣ (σ a).length) :
    Nonempty (ApwCyclicPhase u m) :=
  p2n u hu (p5W σ u hσ hr m hm)
abbrev ApwParseState:=Bool × ℕ
abbrev ApwParsePair:=ApwParseState × ApwParseState
def pj (σ: Bool → List Bool) (p: ApwParseState): Bool :=
  if h: p.2 < (σ p.1).length then (σ p.1)[p.2] else false
def pD (σ: Bool → List Bool): Prop :=
  Function.Injective (fun a: Bool=>pj σ (a,0))
def p0G (σ: Bool → List Bool) (p q: ApwParseState): Prop :=
  if p.2+1 < (σ p.1).length then q=(p.1,p.2+1) else q.2=0
lemma apwParse_zero_eq {σ: Bool → List Bool} (hm: pD σ)
    {p q: ApwParseState} (hp: p.2=0) (hq: q.2=0)
    (he: pj σ p=pj σ q): p=q:=by
  have h₁: p=(p.1,0):=Prod.ext rfl hp
  have h₂: q=(q.1,0):=Prod.ext rfl hq
  apply Prod.ext
  · apply hm
    change pj σ (p.1,0) = pj σ (q.1,0)
    calc
      pj σ (p.1,0) = pj σ p:=congrArg (pj σ) h₁.symm
      _ = pj σ q:=he
      _ = pj σ (q.1,0):=congrArg (pj σ) h₂
  · omega
lemma p8i {σ: Bool → List Bool} (hm: pD σ)
    {p q r: ApwParseState} (hq: p0G σ p q)
    (hr: p0G σ p r) (he: pj σ q=pj σ r): q=r:=by
  by_cases h: p.2+1 < (σ p.1).length
  · simp only [p0G,if_pos h] at hq hr
    exact hq.trans hr.symm
  · simp only [p0G,if_neg h] at hq hr
    exact apwParse_zero_eq hm hq hr he
lemma apwParsePair_step_unique {σ: Bool → List Bool} (hm: pD σ)
    {p q r: ApwParsePair}
    (hq₁: p0G σ p.1 q.1) (hq₂: p0G σ p.2 q.2)
    (hr₁: p0G σ p.1 r.1) (hr₂: p0G σ p.2 r.2)
    (hqe: pj σ q.1=pj σ q.2)
    (hre: pj σ r.1=pj σ r.2)
    (hne: q.1≠q.2): q=r:=by
  by_cases h₁: p.1.2+1 < (σ p.1.1).length
  · simp only [p0G,if_pos h₁] at hq₁ hr₁
    have he: q.1=r.1:=hq₁.trans hr₁.symm
    exact Prod.ext he (p8i hm hq₂ hr₂ (hqe.symm.trans ((congrArg (pj σ) he).trans hre)))
  · by_cases h₂: p.2.2+1 < (σ p.2.1).length
    · simp only [p0G,if_pos h₂] at hq₂ hr₂
      have he: q.2=r.2:=hq₂.trans hr₂.symm
      exact Prod.ext (p8i hm hq₁ hr₁ (hqe.trans ((congrArg (pj σ) he).trans hre.symm))) he
    · simp only [p0G,if_neg h₁] at hq₁
      simp only [p0G,if_neg h₂] at hq₂
      exact False.elim (hne (apwParse_zero_eq hm hq₁ hq₂ hqe))
noncomputable def p01 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (i: ℤ): ApwParseState :=
  (x (p5c σ x hσ i),(i-p8 σ x (p5c σ x hσ i)).toNat)
lemma p84 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (i: ℤ) :
    (p01 σ hσ x i).2 < (σ (p01 σ hσ x i).1).length:=by
  have h:=p4q σ x hσ i
  rw [pQ] at h
  dsimp [p01]
  omega
lemma p2T (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (i: ℤ) :
    pj σ (p01 σ hσ x i)=pa σ hσ x i:=by
  rfl
lemma p28 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (i: ℤ): (p01 σ hσ x i).2=0 ↔ p2O σ x i:=by
  have h:=p4q σ x hσ i
  constructor
  · intro he
    refine ⟨p5c σ x hσ i,?_⟩
    dsimp [p01] at he
    omega
  · rintro ⟨j,hj⟩
    have hb: p8 σ x j ≤ i ∧ i < p8 σ x (j+1):=by
      rw [hj]
      exact ⟨le_rfl,p0h σ x hσ (by omega)⟩
    have he:=p2R σ x hσ h hb
    change (i - p8 σ x (p5c σ x hσ i)).toNat = 0
    rw [he,hj]
    simp
lemma p3t (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (i: ℤ) :
    p0G σ (p01 σ hσ x i) (p01 σ hσ x (i+1)):=by
  let j:=p5c σ x hσ i
  let r:=(i-p8 σ x j).toNat
  have hj: p8 σ x j ≤ i ∧ i < p8 σ x (j+1):=p4q σ x hσ i
  have hr: (r:ℤ)=i-p8 σ x j:=by dsimp [r]; omega
  have hl:=pQ σ x j
  have hv: r < (σ (x j)).length:=by omega
  change if r+1 < (σ (x j)).length then
    p01 σ hσ x (i+1)=(x j,r+1) else
    (p01 σ hσ x (i+1)).2=0
  split
  · rename_i h
    have hb: p8 σ x j ≤ i+1 ∧ i+1 < p8 σ x (j+1):=by omega
    have he:=p2R σ x hσ (p4q σ x hσ (i+1)) hb
    unfold p01
    rw [he]
    exact Prod.ext rfl (by omega)
  · rename_i h
    have he: i+1=p8 σ x (j+1):=by omega
    exact (p28 σ hσ x (i+1)).mpr ⟨j+1,he⟩
lemma apw_uniform_period_bound (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) (B: ℕ) :
    ∃ L: ℕ,∀ p s: ℕ,0<p → p≤B → ∃ i: ℕ,i<L ∧ u (s+i+p)≠u (s+i):=by
  classical
  have hex: ∀ p: Fin (B+1),∃ L: ℕ,p.val>0 → ∀ s: ℕ,
      ∃ i: ℕ,i<L ∧ u (s+i+p.val)≠u (s+i):=by
    intro p
    by_cases hp: 0<p.val
    · obtain ⟨L,hL⟩:=p0S u hu ha p.val hp
      exact ⟨L,fun _=>hL⟩
    · exact ⟨0,fun h=>False.elim (hp h)⟩
  let f: Fin (B+1) → ℕ:=fun p=>Classical.choose (hex p)
  obtain ⟨L,hL⟩:=p1w f
  refine ⟨L,?_⟩
  intro p s hp hpB
  let q: Fin (B+1):= ⟨p,by omega⟩
  obtain ⟨i,hi,he⟩:=Classical.choose_spec (hex q) hp s
  exact ⟨i,lt_of_lt_of_le hi (hL q),he⟩
lemma apwParsePair_repeat (f: ℕ → ApwParsePair) (M: ℕ)
    (hv: ∀ i≤4*M*M,(f i).1.2<M ∧ (f i).2.2<M) :
    ∃ i j: ℕ,i<j ∧ j≤4*M*M ∧ f i=f j:=by
  classical
  let g: Fin (4*M*M+1) → (Bool × Fin M) × (Bool × Fin M):=fun i =>
    (((f i.val).1.1,⟨(f i.val).1.2,(hv i.val (by omega)).1⟩),
      ((f i.val).2.1,⟨(f i.val).2.2,(hv i.val (by omega)).2⟩))
  by_contra h
  have hg: Function.Injective g:=by
    intro i j he
    have hf: f i.val=f j.val:=by
      have hh:=congrArg (fun z: (Bool × Fin M) × (Bool × Fin M) =>
        (((z.1.1,z.1.2.val),(z.2.1,z.2.2.val)): ApwParsePair)) he
      exact hh
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact h ⟨i.val,j.val,hh,by omega,hf⟩
    · exact h ⟨j.val,i.val,hh,by omega,hf.symm⟩
  have hc:=Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at hc
  rw [show (2*M)*(2*M)=4*M*M by ring] at hc
  omega
lemma apwParsePair_equal_forward {σ: Bool → List Bool} (hm: pD σ)
    (f: ℕ → ApwParsePair) (N: ℕ)
    (hs: ∀ i<N,p0G σ (f i).1 (f (i+1)).1 ∧
      p0G σ (f i).2 (f (i+1)).2)
    (he: ∀ i≤N,pj σ (f i).1=pj σ (f i).2)
    (a k: ℕ) (hk: a+k≤N) (h: (f a).1=(f a).2) :
    (f (a+k)).1=(f (a+k)).2:=by
  induction k with
  | zero=>simpa using h
  | succ k ih =>
    have hh:=ih (by omega)
    obtain ⟨h₁,h₂⟩:=hs (a+k) (by omega)
    rw [← hh] at h₂
    exact p8i hm h₁ h₂ (he (a+k+1) (by omega))
lemma apwParsePair_repeat_forward {σ: Bool → List Bool} (hm: pD σ)
    (f: ℕ → ApwParsePair) (N: ℕ)
    (hs: ∀ i<N,p0G σ (f i).1 (f (i+1)).1 ∧
      p0G σ (f i).2 (f (i+1)).2)
    (he: ∀ i≤N,pj σ (f i).1=pj σ (f i).2)
    (hne: ∀ i≤N,(f i).1≠(f i).2)
    (a b k: ℕ) (hab: a≤b) (hk: b+k≤N) (h: f a=f b): f (a+k)=f (b+k):=by
  induction k with
  | zero=>simpa using h
  | succ k ih =>
    have hh:=ih (by omega)
    obtain ⟨h₁,h₂⟩:=hs (a+k) (by omega)
    obtain ⟨h₃,h₄⟩:=hs (b+k) (by omega)
    rw [← hh] at h₃ h₄
    exact apwParsePair_step_unique hm h₁ h₂ h₃ h₄ (he (a+k+1) (by omega))
      (he (b+k+1) (by omega)) (hne (a+k+1) (by omega))
theorem p7O (σ: Bool → List Bool) (hm: pD σ)
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u) :
    ∃ N: ℕ,∀ (f: ℕ → ApwParsePair) (s: ℕ),
      (∀ i≤N,(f i).1.2 < (σ (f i).1.1).length ∧ (f i).2.2 < (σ (f i).2.1).length) →
      (∀ i≤N,pj σ (f i).1=u (s+i) ∧ pj σ (f i).2=u (s+i)) →
      (∀ i<N,p0G σ (f i).1 (f (i+1)).1 ∧ p0G σ (f i).2 (f (i+1)).2) →
      (f N).1=(f N).2:=by
  let M:=max (σ false).length (σ true).length
  let B:=4*M*M
  have hM: ∀ a,(σ a).length≤M:=by intro a; cases a <;> simp [M]
  obtain ⟨L,hL⟩:=apw_uniform_period_bound u hu ha B
  let N:=B+L
  refine ⟨N,?_⟩
  intro f s hv hc hs
  by_contra hn
  have he: ∀ i≤N,pj σ (f i).1=pj σ (f i).2 :=
    fun i hi=>(hc i hi).1.trans (hc i hi).2.symm
  have hne: ∀ i≤N,(f i).1≠(f i).2:=by
    intro i hi hh
    apply hn
    have hh':=apwParsePair_equal_forward hm f N hs he i (N-i) (by omega) hh
    rwa [show i+(N-i)=N by omega] at hh'
  obtain ⟨a,b,hab,hb,hab'⟩:=apwParsePair_repeat f M (by
    intro i hi
    have h:=hv i (by change i≤B at hi; dsimp [N]; omega)
    exact ⟨lt_of_lt_of_le h.1 (hM _),lt_of_lt_of_le h.2 (hM _)⟩)
  change b≤B at hb
  obtain ⟨i,hi,hbad⟩:=hL (b-a) (s+a) (by omega) (by omega)
  have hrep:=apwParsePair_repeat_forward hm f N hs he hne a b i (by omega) (by dsimp [N]; omega) hab'
  have h₁:=(hc (a+i) (by dsimp [N]; omega)).1
  have h₂:=(hc (b+i) (by dsimp [N]; omega)).1
  rw [hrep,h₂] at h₁
  apply hbad
  rw [show s+a+i+(b-a)=s+(b+i) by omega,show s+a+i=s+(a+i) by omega]
  exact h₁
theorem p2Q (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (hm: pD σ) (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) :
    ∃ N: ℕ,∀ (x y: ℤ → Bool) (a b: ℤ),pl u (pa σ hσ x) →
      p1d (pa σ hσ x) (pa σ hσ y) a b (N+1) →
      p01 σ hσ x (a+(N:ℤ))=p01 σ hσ y (b+(N:ℤ)):=by
  obtain ⟨N,hN⟩:=p7O σ hm u hu ha
  refine ⟨N,?_⟩
  intro x y a b hx hw
  obtain ⟨s,hs⟩:=hx a (N+1)
  let f: ℕ → ApwParsePair:=fun i=>(p01 σ hσ x (a+(i:ℤ)),
    p01 σ hσ y (b+(i:ℤ)))
  exact hN f s (by intro i _; exact ⟨p84 σ hσ x _,p84 σ hσ y _⟩)
    (by
      intro i hi
      have h:=hs i (by omega)
      have h':=hw i (by omega)
      exact ⟨(p2T σ hσ x _).trans h,
        (p2T σ hσ y _).trans (h'.symm.trans h)⟩)
    (by
      intro i _
      dsimp only [f]
      rw [show a+((i+1:ℕ):ℤ)=a+(i:ℤ)+1 by push_cast; ring,
        show b+((i+1:ℕ):ℤ)=b+(i:ℤ)+1 by push_cast; ring]
      exact ⟨p3t σ hσ x _,p3t σ hσ y _⟩)
theorem apwLeftMarked_cut_unique (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (hm: pD σ) (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) (x y: ℤ → Bool)
    (hx: pl u (pa σ hσ x)) (d: ℤ)
    (he: ∀ i: ℤ,pa σ hσ x i=pa σ hσ y (i+d)) (i: ℤ) :
    p2O σ x i ↔ p2O σ y (i+d):=by
  obtain ⟨N,hN⟩:=p2Q σ hσ hm u hu ha
  have hw: p1d (pa σ hσ x) (pa σ hσ y)
      (i-(N:ℤ)) (i+d-(N:ℤ)) (N+1):=by
    intro j hj
    rw [he]
    congr 1
    ring
  have hh:=hN x y (i-(N:ℤ)) (i+d-(N:ℤ)) hx hw
  rw [show i-(N:ℤ)+(N:ℤ)=i by ring,show i+d-(N:ℤ)+(N:ℤ)=i+d by ring] at hh
  exact (p28 σ hσ x i).symm.trans (by
    rw [hh]
    exact p28 σ hσ y (i+d))
def p3p (w: List Bool): List Bool :=
  match w with
  | []=> []
  | a::v=>v++[a]
lemma p2I (w: List Bool): (p3p w).length=w.length:=by
  cases w <;> simp [p3p]
lemma p83 {w: List Bool} (hw: w≠[]): p3p w≠[]:=by
  have h:=List.length_pos_iff.mpr hw
  apply List.length_pos_iff.mp
  rwa [p2I]
lemma apwRotateWord_internal (w: List Bool) (n: ℕ) (hn: n+1<w.length) :
    (p3p w)[n]'(by rw [p2I]; omega)=w[n+1]:=by
  cases w with
  | nil=>simp at hn
  | cons a v =>
    have h: n<v.length:=by simpa using hn
    change (v++[a])[n]'(by simp; omega) = (a::v)[n+1]
    rw [← List.getElem_append_left' h [a]]
    rfl
lemma apwRotateWord_last (w: List Bool) (n: ℕ) (hn: n+1=w.length) :
    (p3p w)[n]'(by rw [p2I]; omega)=w[0]'(by omega):=by
  cases w with
  | nil=>simp at hn
  | cons a v =>
    have h: n=v.length:=by simp at hn; omega
    subst n
    change (v++[a])[v.length]'(by simp) = (a::v)[0]
    rw [List.getElem_append_right (by omega)]
    simp
lemma p31 (σ τ: Bool → List Bool) (x: ℤ → Bool)
    (h: ∀ a,(σ a).length=(τ a).length): p8 σ x=p8 τ x:=by
  apply p8M τ x
  · exact pW σ x
  · intro i
    rw [pQ,h]
lemma p2Z (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[]) (a: Bool) :
    pj σ (a,0)=(σ a)[0]'(List.length_pos_iff.mpr (hσ a)):=by
  unfold pj
  rw [dif_pos (List.length_pos_iff.mpr (hσ a))]
lemma p4P (σ: Bool → List Bool) (hm: ¬ pD σ) (a b: Bool) :
    pj σ (a,0)=pj σ (b,0):=by
  have h: pj σ (false,0)=pj σ (true,0):=by
    by_contra hn
    apply hm
    intro c d he
    change pj σ (c,0)=pj σ (d,0) at he
    cases c <;> cases d <;> simp_all
  cases a <;> cases b <;> first | rfl | exact h | exact h.symm
lemma p3j (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (j: ℤ) :
    pa σ hσ x (p8 σ x j)=pj σ (x j,0):=by
  rw [p2Z σ hσ]
  simpa only [Nat.cast_zero,add_zero] using
    p0A σ hσ x j 0 (List.length_pos_iff.mpr (hσ (x j)))
lemma apwTwoImage_rotate (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (hm: ¬ pD σ) (x: ℤ → Bool) (i: ℤ) :
    pa (fun a=>p3p (σ a)) (fun a=>p83 (hσ a)) x i =
      pa σ hσ x (i+1):=by
  let τ: Bool → List Bool:=fun a=>p3p (σ a)
  have hτ: ∀ a,τ a≠[]:=fun a=>p83 (hσ a)
  have hlen: ∀ a,(τ a).length=(σ a).length:=fun a=>p2I (σ a)
  have hb:=p31 τ σ x hlen
  obtain ⟨j,hj,hj'⟩:=p0W σ x hσ i
  let n:=(i-p8 σ x j).toNat
  have hn: n<(σ (x j)).length:=by rw [pQ] at hj'; dsimp [n]; omega
  have he: p8 σ x j+(n:ℤ)=i:=by dsimp [n]; omega
  have hnτ: n<(τ (x j)).length:=by rwa [hlen]
  change pa τ hτ x i=pa σ hσ x (i+1)
  have h:=p0A τ hτ x j n hnτ
  rw [hb,he] at h
  rw [h]
  by_cases hlt: n+1<(σ (x j)).length
  · have h':=p0A σ hσ x j (n+1) hlt
    rw [show p8 σ x j+((n+1:ℕ):ℤ)=i+1 by push_cast; omega] at h'
    rw [h']
    exact apwRotateWord_internal (σ (x j)) n hlt
  · have hn': n+1=(σ (x j)).length:=by omega
    have hi: i+1=p8 σ x (j+1):=by rw [pQ]; omega
    rw [hi,p3j σ hσ]
    calc
      (τ (x j))[n] = (σ (x j))[0]'(by omega):=apwRotateWord_last (σ (x j)) n hn'
      _ = pj σ (x j,0):=(p2Z σ hσ _).symm
      _ = pj σ (x (j+1),0):=p4P σ hm _ _
def p0r (σ: Bool → List Bool): ℕ → Bool → List Bool
  | 0=>σ
  | k+1=>fun a=>p3p (p0r σ k a)
lemma p8K (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    (p0r σ k a).length=(σ a).length:=by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (p2I _).trans ih
lemma p13 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[]) (k: ℕ) (a: Bool) :
    p0r σ k a≠[]:=by
  apply List.length_pos_iff.mp
  rw [p8K]
  exact List.length_pos_iff.mpr (hσ a)
lemma p2H (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[]) (k: ℕ)
    (hm: ∀ j<k,¬ pD (p0r σ j)) (x: ℤ → Bool) (i: ℤ) :
    pa (p0r σ k) (p13 σ hσ k) x i =
      pa σ hσ x (i+(k:ℤ)):=by
  induction k generalizing i with
  | zero=>simp [p0r]
  | succ k ih =>
    calc
      pa (p0r σ (k+1)) (p13 σ hσ (k+1)) x i =
          pa (p0r σ k) (p13 σ hσ k) x (i+1) :=
        apwTwoImage_rotate (p0r σ k) (p13 σ hσ k) (hm k (by omega)) x i
      _ = pa σ hσ x ((i+1)+(k:ℤ)):=ih (fun j hj=>hm j (by omega)) (i+1)
      _ = pa σ hσ x (i+((k+1:ℕ):ℤ)):=by congr 1; omega
lemma p33 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[]) (a: Bool) (i: ℤ) :
    pa σ hσ (fun _=>a) (i+((σ a).length:ℤ)) = pa σ hσ (fun _=>a) i:=by
  let x: ℤ → Bool:=fun _=>a
  obtain ⟨j,hj,hj'⟩:=p0W σ x hσ i
  let n:=(i-p8 σ x j).toNat
  have hn: n<(σ (x j)).length:=by rw [pQ] at hj'; dsimp [n]; omega
  have he: p8 σ x j+(n:ℤ)=i:=by dsimp [n]; omega
  have hn': n<(σ (x (j+1))).length:=hn
  have h₁:=p0A σ hσ x j n hn
  have h₂:=p0A σ hσ x (j+1) n hn'
  rw [he] at h₁
  rw [pQ,show p8 σ x j+((σ (x j)).length:ℤ)+(n:ℤ)=i+((σ a).length:ℤ) by
    change p8 σ x j+((σ a).length:ℤ)+(n:ℤ)=i+((σ a).length:ℤ)
    omega] at h₂
  change pa σ hσ x (i+((σ a).length:ℤ))=pa σ hσ x i
  exact h₂.trans h₁.symm
theorem p3g (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u)
    (x: ℤ → Bool) (hx: pl u (pa σ hσ x)) :
    ∃ k: ℕ,pD (p0r σ k) ∧ ∀ j<k,¬ pD (p0r σ j):=by
  classical
  have he: ∃ k: ℕ,pD (p0r σ k):=by
    by_contra hn
    have hm: ∀ k,¬ pD (p0r σ k):=fun k hk=>hn ⟨k,hk⟩
    have hEq (n: ℕ): pa σ hσ x (n:ℤ)=pa σ hσ (fun _=>false) (n:ℤ):=by
      let τ:=p0r σ n
      have hτ:=p13 σ hσ n
      have h₁:=p2H σ hσ n (fun j _=>hm j) x 0
      have h₂:=p2H σ hσ n (fun j _=>hm j) (fun _=>false) 0
      rw [zero_add] at h₁ h₂
      rw [← h₁,← h₂]
      change pa τ hτ x 0=pa τ hτ (fun _=>false) 0
      have hx':=p3j τ hτ x 0
      have hy':=p3j τ hτ (fun _=>false) 0
      rw [pW] at hx' hy'
      rw [hx',hy']
      exact p4P τ (hm n) _ _
    let p:=(σ false).length
    have hp: 0<p:=List.length_pos_iff.mpr (hσ false)
    apply p5l hu ha hx p hp 0
    intro i hi
    have h: (i.toNat:ℤ)=i:=by omega
    have h': ((i.toNat+p:ℕ):ℤ)=i+(p:ℤ):=by omega
    calc
      pa σ hσ x (i+(p:ℤ)) = pa σ hσ (fun _=>false) (i+(p:ℤ)):=by
        rw [← h']; exact hEq _
      _ = pa σ hσ (fun _=>false) i:=p33 σ hσ false i
      _ = pa σ hσ x i:=by rw [← h]; exact (hEq _).symm
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  intro j hj h
  exact (not_lt_of_ge (Nat.find_min' he h)) hj
theorem apwBinary_twoImage_local (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u)
    (z: ℤ → Bool) (hz: pl u (pa σ hσ z)) :
    ∃ R: ℕ,∀ (x y: ℤ → Bool) (a b: ℤ),pl u (pa σ hσ x) →
      p1d (pa σ hσ x) (pa σ hσ y) (a-(R:ℤ)) (b-(R:ℤ)) (2*R+1) →
      (p2O σ x a ↔ p2O σ y b):=by
  obtain ⟨k,hk,hmin⟩:=p3g σ hσ u hu ha z hz
  let τ:=p0r σ k
  have hτ:=p13 σ hσ k
  have hlen: ∀ a,(τ a).length=(σ a).length:=p8K σ k
  have hshift (x: ℤ → Bool) (i: ℤ): pa τ hτ x i=pa σ hσ x (i+(k:ℤ)) :=
    p2H σ hσ k hmin x i
  obtain ⟨N,hN⟩:=p2Q τ hτ hk u hu ha
  refine ⟨N+k,?_⟩
  intro x y a b hx he
  have hx': pl u (pa τ hτ x):=by
    have hh: pa τ hτ x=pN (pa σ hσ x) (k:ℤ):=by
      funext i
      rw [hshift,pN,add_comm]
    rw [hh]
    exact pT hx _
  have hw: p1d (pa τ hτ x) (pa τ hτ y)
      (a-(N:ℤ)) (b-(N:ℤ)) (N+1):=by
    intro i hi
    rw [hshift,hshift]
    have hh:=he (i+2*k) (by omega)
    rw [show a-((N+k:ℕ):ℤ)+((i+2*k:ℕ):ℤ)=a-(N:ℤ)+(i:ℤ)+(k:ℤ) by push_cast; ring,
      show b-((N+k:ℕ):ℤ)+((i+2*k:ℕ):ℤ)=b-(N:ℤ)+(i:ℤ)+(k:ℤ) by push_cast; ring] at hh
    exact hh
  have hstate:=hN x y (a-(N:ℤ)) (b-(N:ℤ)) hx' hw
  rw [show a-(N:ℤ)+(N:ℤ)=a by ring,show b-(N:ℤ)+(N:ℤ)=b by ring] at hstate
  have hcut: p2O τ x a ↔ p2O τ y b:=by
    rw [← p28 τ hτ x a,← p28 τ hτ y b,hstate]
  unfold p2O at hcut ⊢
  rwa [p31 τ σ x hlen,p31 τ σ y hlen] at hcut
lemma apwRayCut_twoCut (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (x: ℤ → Bool) (hx: ∀ n: ℕ,x (n:ℤ)=u n) (n: ℕ) :
    p2O σ x (n:ℤ) ↔ ApwRayCut σ u n:=by
  have hright: (fun n: ℕ=>x (n:ℤ))=u:=funext hx
  constructor
  · rintro ⟨j,hj⟩
    have hm:=p0h σ x hσ
    have hj0: 0≤j:=by
      by_contra hn
      have hh:=hm (show j<0 by omega)
      rw [pW,← hj] at hh
      omega
    have he: (j.toNat:ℤ)=j:=by omega
    rw [← he,p0M,hright] at hj
    exact ⟨j.toNat,by exact_mod_cast hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨(j:ℤ),?_⟩
    rw [p0M,hright,hj]
theorem apwBinary_localCutDetection (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hu: p5 u)
    (ha: ¬ p0 u): p5S σ u:=by
  obtain ⟨x,hx,hxr⟩:=p0i u hu
  have hfix:=p14 σ hσ u hf x hxr
  have hlegal:=p5x σ hσ u hf hu x hx
  obtain ⟨R,hR⟩:=apwBinary_twoImage_local σ hσ u hu ha x hlegal
  refine ⟨R,0,?_⟩
  intro s t _ _ hw
  have hh: p1d (pa σ hσ x) (pa σ hσ x)
      (((s+R:ℕ):ℤ)-(R:ℤ)) (((t+R:ℕ):ℤ)-(R:ℤ)) (2*R+1):=by
    intro i hi
    rw [show ((s+R:ℕ):ℤ)-(R:ℤ)+(i:ℤ)=((s+i:ℕ):ℤ) by push_cast; ring,
      show ((t+R:ℕ):ℤ)-(R:ℤ)+(i:ℤ)=((t+i:ℕ):ℤ) by push_cast; ring,hfix,hfix]
    exact hw i hi
  exact (apwRayCut_twoCut σ hσ u x hxr (s+R)).symm.trans
    ((hR x x ((s+R:ℕ):ℤ) ((t+R:ℕ):ℤ) hlegal hh).trans (apwRayCut_twoCut σ hσ u x hxr (t+R)))
theorem p7M (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hu: p5 u)
    (ha: ¬ p0 u) (m k: ℕ)
    (hm: ∀ a,m ∣ (p3 σ k a).length): Nonempty (ApwCyclicPhase u m):=by
  let τ:=p3 σ k
  have hτ:=p0b σ hσ k
  exact p7P τ u hτ hu
    (apwBinary_localCutDetection τ hτ u (pz σ u hf k) hu ha) m hm
lemma p38 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (j i: ℤ) (h₁: p8 σ x j < i)
    (h₂: i < p8 σ x (j+1)): ¬ p2O σ x i:=by
  rintro ⟨l,hl⟩
  have hm:=(p0h σ x hσ).monotone
  by_cases h: l≤j
  · have hh:=hm h
    omega
  · have hh:=hm (show j+1≤l by omega)
    omega
lemma apwTwoBoundary_eq_of_cuts (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x y: ℤ → Bool) (he: ∀ i,p2O σ x i ↔ p2O σ y i) :
    p8 σ x=p8 σ y:=by
  have hx:=p0h σ x hσ
  have hy:=p0h σ y hσ
  have hnext (j: ℤ) (h: p8 σ x j=p8 σ y j) :
      p8 σ x (j+1)=p8 σ y (j+1):=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hc: p2O σ y (p8 σ x (j+1)):=(he _).mp ⟨j+1,rfl⟩
      exact p38 σ hσ y j _ (by rw [← h]; exact hx (by omega)) hh hc
    · have hc: p2O σ x (p8 σ y (j+1)):=(he _).mpr ⟨j+1,rfl⟩
      exact p38 σ hσ x j _ (by rw [h]; exact hy (by omega)) hh hc
  have hprev (j: ℤ) (h: p8 σ x (j+1)=p8 σ y (j+1)) :
      p8 σ x j=p8 σ y j:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hc: p2O σ x (p8 σ y j):=(he _).mpr ⟨j,rfl⟩
      exact p38 σ hσ x j _ hh (by rw [h]; exact hy (by omega)) hc
    · have hc: p2O σ y (p8 σ x j):=(he _).mp ⟨j,rfl⟩
      exact p38 σ hσ y j _ hh (by rw [← h]; exact hx (by omega)) hc
  have hpos: ∀ n: ℕ,p8 σ x (n:ℤ)=p8 σ y (n:ℤ):=by
    intro n
    induction n with
    | zero=>simp [pW]
    | succ n ih=>simpa only [Nat.cast_succ] using hnext (n:ℤ) ih
  have hneg: ∀ n: ℕ,p8 σ x (-(n:ℤ))=p8 σ y (-(n:ℤ)):=by
    intro n
    induction n with
    | zero=>simp [pW]
    | succ n ih =>
      apply hprev (-((n+1:ℕ):ℤ))
      rw [show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by push_cast; ring]
      exact ih
  funext i
  rcases p0Y i with hi | hi
  · rw [hi]; exact hpos _
  · rw [hi]; exact hneg _
theorem p4G (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u)
    (x y: ℤ → Bool) (hx: pl u (pa σ hσ x))
    (he: pa σ hσ x=pa σ hσ y): x=y:=by
  obtain ⟨k,hk,hmin⟩:=p3g σ hσ u hu ha x hx
  let τ:=p0r σ k
  have hτ:=p13 σ hσ k
  have hshift (v: ℤ → Bool): pa τ hτ v=pN (pa σ hσ v) (k:ℤ):=by
    funext i
    change pa τ hτ v i=pa σ hσ v ((k:ℤ)+i)
    rw [add_comm (k:ℤ) i]
    exact p2H σ hσ k hmin v i
  have hlegal: pl u (pa τ hτ x):=by rw [hshift]; exact pT hx _
  have he': pa τ hτ x=pa τ hτ y:=by rw [hshift,hshift,he]
  have hc: ∀ i,p2O τ x i ↔ p2O τ y i:=by
    intro i
    have hpoint: ∀ j: ℤ,pa τ hτ x j=pa τ hτ y (j+0):=by
      intro j; rw [add_zero,he']
    simpa only [add_zero] using apwLeftMarked_cut_unique τ hτ hk u hu ha x y hlegal 0 hpoint i
  have hb:=apwTwoBoundary_eq_of_cuts τ hτ x y hc
  funext j
  apply hk
  calc
    pj τ (x j,0) = pa τ hτ x (p8 τ x j):=(p3j τ hτ x j).symm
    _ = pa τ hτ y (p8 τ y j):=by rw [he',hb]
    _ = pj τ (y j,0):=p3j τ hτ y j
theorem p1g (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (x y: ℤ → Bool)
    (hx: pF u x) (hy: pF u y) (he: x (-1)=y (-1)): x=y:=by
  have hu:=pv σ u hp hf
  have hc:=p22 σ u hp hf
  obtain ⟨B,hB⟩:=apwExtension_finite_window u hu hc ha
  obtain ⟨k,hk⟩:=p1l σ hσ hp (B+1)
  let τ:=p3 σ k
  have hτ:=p0b σ hσ k
  have hf': p6 τ u:=pz σ u hf k
  have hx':=p5d τ hτ u hf' hu x hx
  have hy':=p5d τ hτ u hf' hu y hy
  apply p4G τ hτ u hu ha x y hx'.1
  apply hB _ _ hx' hy'
  intro i hi hi'
  have hlen: B+1≤(τ (x (-1))).length:=hk k le_rfl _
  let n:=(i+((τ (x (-1))).length:ℤ)).toNat
  have hn: n<(τ (x (-1))).length:=by dsimp [n]; omega
  have hn': n<(τ (y (-1))).length:=by rwa [← he]
  have h₁:=p4K τ hτ x n hn
  have h₂:=p4K τ hτ y n hn'
  have hidx: -((τ (x (-1))).length:ℤ)+(n:ℤ)=i:=by dsimp [n]; omega
  have hidx': -((τ (y (-1))).length:ℤ)+(n:ℤ)=i:=by rw [← he]; exact hidx
  rw [hidx] at h₁
  rw [hidx'] at h₂
  rw [h₁,h₂]
  exact List.getElem_of_eq (congrArg τ he) hn
lemma apw_bool_not_injective: Function.Injective (fun a: Bool=> !a):=by
  intro a b h
  cases a <;> cases b <;> simp_all
lemma apw_delta_residue_four (v: ℕ → Bool)
    (hu: p5 v) (h: pk v 4) :
    pk (po v) 2:=by
  obtain ⟨L,N,hsep⟩:=h
  by_cases hc: ∃ t: ℕ,∀ i: ℕ,i<L → v i = !v (t+i)
  · obtain ⟨q,hq⟩:=hc
    obtain ⟨D,hD⟩:=hu 0 (q+L)
    refine ⟨D+q+L,N,?_⟩
    intro s t hs ht hw
    rcases p2K v s t (D+q+L) hw with he | he
    · obtain ⟨r,hr⟩:=hsep s t hs ht (fun i hi=>he i (by omega))
      exact ⟨2*r,by omega⟩
    · obtain ⟨r,hrs,hrd,hr⟩:=hD s
      simp only [pc,zero_add] at hr
      let j:=r-s
      have hj: s+j=r:=by dsimp [j]; omega
      have h₁: pc v v (s+j) (t+j+q) L:=by
        intro i hi
        have ha:=hr i (by omega)
        have hb:=hr (q+i) (by omega)
        have hh:=he (j+q+i) (by dsimp [j]; omega)
        rw [← hj] at ha hb
        rw [show s+(j+q+i)=s+j+(q+i) by omega,
          show t+(j+q+i)=t+j+q+i by omega] at hh
        have hq':=hq i hi
        calc
          v (s+j+i)=v i:=ha.symm
          _= !v (q+i):=hq'
          _= !v (s+j+(q+i)):=congrArg (fun a: Bool=> !a) hb
          _=v (t+j+q+i):=by rw [hh]; simp
      have h₂: pc v v (s+j+q) (t+j) L:=by
        intro i hi
        have ha:=hr i (by omega)
        have hb:=hr (q+i) (by omega)
        have hh:=he (j+i) (by dsimp [j]; omega)
        rw [← hj] at ha hb
        rw [show s+(j+i)=s+j+i by omega,show t+(j+i)=t+j+i by omega] at hh
        have hq':=hq i hi
        calc
          v (s+j+q+i)=v (q+i):=by rw [show s+j+q+i=s+j+(q+i) by omega]; exact hb.symm
          _= !v i:=by rw [hq']; simp
          _= !v (s+j+i):=congrArg (fun a: Bool=> !a) ha
          _=v (t+j+i):=by rw [hh]; simp
      obtain ⟨a,ha⟩:=hsep _ _ (by omega) (by omega) h₁
      obtain ⟨b,hb⟩:=hsep _ _ (by omega) (by omega) h₂
      refine ⟨a+b,?_⟩
      push_cast at ha hb ⊢
      omega
  · obtain ⟨D,hD⟩:=hu 0 L
    refine ⟨D+L,N,?_⟩
    intro s t hs ht hw
    rcases p2K v s t (D+L) hw with he | he
    · obtain ⟨r,hr⟩:=hsep s t hs ht (fun i hi=>he i (by omega))
      exact ⟨2*r,by omega⟩
    · obtain ⟨r,hrs,hrd,hr⟩:=hD s
      simp only [pc,zero_add] at hr
      let j:=r-s
      have hj: s+j=r:=by dsimp [j]; omega
      exfalso
      apply hc
      refine ⟨t+j,?_⟩
      intro i hi
      have hh:=he (j+i) (by dsimp [j]; omega)
      rw [show s+(j+i)=r+i by omega,show t+(j+i)=t+j+i by omega] at hh
      exact (hr i hi).trans hh
lemma apw_zeroOne_parity_unaligned (u: ℕ → Bool) (hu: p5 u)
    (hn: ¬ pk u 2) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) :
    ¬ pk (p43 u) 2:=by
  intro h
  have h4:=p2e (p6s u h0 hr) h 2
  have hv: p5 (p43 u) :=
    p2u _ (by rwa [p7B])
  have h':=apw_delta_residue_four (p43 u) hv (by simpa using h4)
  rw [p7B] at h'
  exact hn h'
lemma apw_zeroOne_asymptotic_lifts (u: ℕ → Bool) (hu: p5 u)
    (hc: p02 u) (ha: ¬ p0 u)
    (hn: ¬ pk u 2) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))
    {x y: ℤ → Bool} (hx: pl u x) (hy: pl u y) (hR: pE x y) :
    ∃ X Y: ℤ → Bool,pl (p43 u) X ∧ pl (p43 u) Y ∧
      pn X=x ∧ pn Y=y ∧ pE X Y ∧ p0s X Y:=by
  let v:=p43 u
  have hd: po v=u:=p7B u
  have hu': p5 (po v):=by rwa [hd]
  have hv:=p2u v hu'
  have hvC:=p5L v (by rwa [hd]: p02 (po v))
  have hvA:=p7w v (by rwa [hd]: ¬ p0 (po v))
  have hvn:=apw_zeroOne_parity_unaligned u hu hn h0 hr
  have hz: ∀ z: ℤ → Bool,pl v z → pl v (pL (fun a=> !a) 2 0 z) :=
    fun z hh=>p2g hv hvn (p6s u h0 hr) hh
  obtain ⟨X,Y,hX,hY,eX,eY,hR'⟩:=p2c v hu'
    (by rwa [hd]: pl (po v) x) (by rwa [hd]: pl (po v) y) hR
  exact ⟨X,Y,hX,hY,eX,eY,hR',p3Z v hv hvC hvA hvn _
    apw_bool_not_injective hz hX hY hR'⟩
lemma p3f {X Y: ℤ → Bool} (B: ℤ)
    (h: ∀ i: ℤ,B ≤ i → pn X i=pn Y i)
    (hR: pE X Y): ∀ i: ℤ,B ≤ i → X i=Y i:=by
  obtain ⟨A,hA⟩:=hR
  intro i hi
  have he: ∀ n: ℕ,(X (i+(n:ℤ)) != Y (i+(n:ℤ)))=(X i != Y i):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=p0t _ _ _ _ (h (i+(n:ℤ)) (by omega))
      change (X (i+(n:ℤ)) != Y (i+(n:ℤ)))=(X (i+(n:ℤ)+1) != Y (i+(n:ℤ)+1)) at hh
      rw [show i+(n:ℤ)+1=i+((n+1:ℕ):ℤ) by omega] at hh
      exact hh.symm.trans ih
  let n:=(A-i).toNat
  have hh:=he n
  rw [hA (i+(n:ℤ)) (by dsimp [n]; omega)] at hh
  exact p15 _ _ (by simpa using hh.symm)
lemma apw_delta_left_agree_to {X Y: ℤ → Bool} (B: ℤ)
    (h: ∀ i: ℤ,i < B → pn X i=pn Y i)
    (hL: p0s X Y): ∀ i: ℤ,i ≤ B → X i=Y i:=by
  obtain ⟨A,hA⟩:=hL
  intro i hi
  have he: ∀ n: ℕ,(X (i-(n:ℤ)) != Y (i-(n:ℤ)))=(X i != Y i):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=p0t _ _ _ _ (h (i-((n+1:ℕ):ℤ)) (by omega))
      change (X (i-((n+1:ℕ):ℤ)) != Y (i-((n+1:ℕ):ℤ)))=(X (i-((n+1:ℕ):ℤ)+1) != Y (i-((n+1:ℕ):ℤ)+1)) at hh
      rw [show i-((n+1:ℕ):ℤ)+1=i-(n:ℤ) by omega] at hh
      exact hh.trans ih
  let n:=(i-A).toNat
  have hh:=he n
  rw [hA (i-(n:ℤ)) (by dsimp [n]; omega)] at hh
  exact p15 _ _ (by simpa using hh.symm)
lemma p8Q {X Y: ℤ → Bool} (hL: p0s X Y)
    (hR: pE X Y) (d: ℤ)
    (he: ∀ i: ℤ,i≠d → pn X i=pn Y i) :
    pn X d=pn Y d:=by
  have hl:=apw_delta_left_agree_to d (fun i hi=>he i (by omega)) hL d le_rfl
  have hr:=p3f (d+1) (fun i hi=>he i (by omega)) hR (d+1) le_rfl
  simp [pn,hl,hr]
theorem p6w (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (hn: ¬ p2x σ) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) :
    ∃ x y: ℤ → Bool,pF u x ∧ pF u y ∧ x (-1)≠y (-1) ∧
      x (-2)≠y (-2) ∧ ∀ i: ℤ,i≠ -1 → i≠ -2 → x i=y i:=by
  have hu:=pv σ u hp hf
  have hc:=p22 σ u hp hf
  have hn':=p1G σ u hσ hp hf ha hn
  obtain ⟨x,y,hx,hy,hne,hT,hT'⟩:=apwExtension_dyadic_pair u hu hn' h0 hr
    (p1g σ hσ u hf hp ha)
  obtain ⟨X,Y,hX,hY,eX,eY,hR,hL⟩:=apw_zeroOne_asymptotic_lifts u hu hc ha hn' h0 hr hx.1 hy.1
    (p2y hx hy)
  have hleft: p0s x y:=by
    obtain ⟨B,hB⟩:=hL
    refine ⟨B-1,?_⟩
    intro i hi
    rw [← eX,← eY]
    simp [pn,hB i (by omega),hB (i+1) (by omega)]
  have he:=apwExtension_pair_support u hx hy hne hleft hT hT'
  refine ⟨x,y,hx,hy,hne,?_,he⟩
  intro h
  apply hne
  rw [← eX,← eY]
  apply p8Q hL hR (-1)
  intro i hi
  rw [eX,eY]
  by_cases hj: i = -2
  · rwa [hj]
  · exact he i hi hj
lemma p1t (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) {x: ℤ → Bool} (hx: pF u x) :
    pa σ hσ (pa σ hσ x)=x:=by
  let F:=pa σ hσ
  have hu:=pv σ u hp hf
  have hF: ∀ z,pF u z → pF u (F z) :=
    fun z hz=>p5d σ hσ u hf hu z hz
  have hi: ∀ a b,pF u a → F a=F b → a=b :=
    fun a b ha' he=>p4G σ hσ u hu ha a b (hF a ha').1 he
  have hun:=p1g σ hσ u hf hp ha
  have hx':=hF x hx
  have hx'':=hF (F x) hx'
  by_cases h: x (-1)=F x (-1)
  · have he:=hun x (F x) hx hx' h
    calc
      F (F x)=F x:=congrArg F he.symm
      _=x:=he.symm
  · rcases p8t (x (-1)) (F x (-1)) (F (F x) (-1)) h with h' | h'
    · exact hun _ _ hx'' hx h'
    · have he:=hun _ _ hx'' hx' h'
      have he':=hi (F x) x hx' he
      exact he.trans he'
lemma p5H (u: ℕ → Bool) (m: ℕ)
    (h: pk (po u) m): pk u m:=by
  obtain ⟨L,N,hsep⟩:=h
  refine ⟨L+1,N,?_⟩
  intro s t hs ht hw
  apply hsep s t hs ht
  intro i hi
  change (u (s+i) != u (s+i+1))=(u (t+i) != u (t+i+1))
  rw [hw i (by omega),show s+i+1=s+(i+1) by omega,
    show t+i+1=t+(i+1) by omega,hw (i+1) (by omega)]
lemma p6Q (u: ℕ → Bool) (hu: p5 u)
    {x z: ℤ → Bool} (hx: pF u x) (hz: pF (po u) z) :
    ∃ y: ℤ → Bool,pF u y ∧ pn y=z:=by
  obtain ⟨y,hy,ey⟩:=p6D u (p1x u hu) hz.1
  have hd: ∀ i: ℤ,0 ≤ i → pn x i=pn y i:=by
    intro i hi
    let n:=i.toNat
    have hn: (n:ℤ)=i:=by dsimp [n]; omega
    rw [← hn,ey]
    have h:=hz.2 n
    change z (n:ℤ)=(u n != u (n+1)) at h
    rw [h]
    change (x (n:ℤ) != x ((n:ℤ)+1))=(u n != u (n+1))
    rw [hx.2 n,← Nat.cast_succ,hx.2 (n+1)]
  rcases p5R (show pE (pn x) (pn y) from ⟨0,hd⟩) with h | h
  · refine ⟨y,⟨hy,?_⟩,ey⟩
    intro n
    exact (p3f 0 hd h (n:ℤ) (by omega)).symm.trans (hx.2 n)
  · obtain ⟨B,hB⟩:=h
    have hlegal:=p4Q u hu hx.1 hy B hB
    have he:=p7F y
    refine ⟨fun i=> !y i,⟨hlegal,?_⟩,he.trans ey⟩
    intro n
    have hd': ∀ i: ℤ,0 ≤ i → pn x i=pn (fun i=> !y i) i:=by
      intro i hi
      rw [he]
      exact hd i hi
    exact (p3f 0 hd' ⟨B,hB⟩ (n:ℤ) (by omega)).symm.trans (hx.2 n)
lemma p6z (u: ℕ → Bool) {x: ℤ → Bool} (hx: pF u x) :
    pF (po u) (pn x):=by
  refine ⟨p2C hx.1,?_⟩
  intro n
  change (x (n:ℤ) != x ((n:ℤ)+1))=(u n != u (n+1))
  rw [hx.2 n,← Nat.cast_succ,hx.2 (n+1)]
lemma p40 (u: ℕ → Bool) (hu: p5 u)
    (hn: ¬ pk (po u) 2)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    {x: ℤ → Bool} (hx: pF u x) :
    pF (po u) (pL (fun a=> !a) 2 1 (pn x)):=by
  have hd:=p6z u hx
  refine ⟨twoDecimate_one_legal (p1x u hu) hn (p10 u hr) hd.1,?_⟩
  intro n
  change (!(pn x (2*(n:ℤ)+1))) = po u n
  have h:=hd.2 (2*n+1)
  push_cast at h
  rw [h]
  exact (p4c u hr n).symm
lemma p2A (u: ℕ → Bool) {x y: ℤ → Bool}
    (hx: pF u x) (hy: pF u y)
    (he: pn y=pL (fun a=> !a) 2 1 (pn x)) :
    y (-1)= !x (-1):=by
  have h:=congrFun he (-1)
  change (y (-1) != y (-1+1))= !(x (2*(-1)+1) != x (2*(-1)+1+1)) at h
  have hx0:=hx.2 0
  have hy0:=hy.2 0
  norm_num at h hx0 hy0
  rw [hx0,hy0] at h
  cases hX: x (-1) <;> cases hY: y (-1) <;> cases hU: u 0 <;> simp_all
lemma p4O (z: ℤ → Bool) (i: ℤ) :
    pL (fun a=> !a) 2 1 (pL (fun a=> !a) 2 1 z) i=z (4*i+3):=by
  simp only [pL,Bool.not_not]
  congr 1
  ring
lemma p9l {x y: ℤ → Bool} (hL: p0s x y)
    (hx: ∀ i: ℤ,x i=x (4*i+3)) (hy: ∀ i: ℤ,y i=y (4*i+3)) :
    ∀ i: ℤ,i < -1 → x i=y i:=by
  obtain ⟨B,hB⟩:=hL
  intro i hi
  by_contra hn
  have h: ∀ n: ℕ,∃ j: ℤ,j ≤ i-(n:ℤ) ∧ x j≠y j:=by
    intro n
    induction n with
    | zero=>exact ⟨i,by omega,hn⟩
    | succ n ih =>
      obtain ⟨j,hj,hne⟩:=ih
      refine ⟨4*j+3,by omega,?_⟩
      rwa [← hx j,← hy j]
  obtain ⟨j,hj,hne⟩:=h (i-B).toNat
  exact hne (hB j (by omega))
theorem p72 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (hn: ¬ p2x σ)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    ∃ x y: ℤ → Bool,pF u x ∧ pF u y ∧
      ∀ i: ℤ,i < 0 → x i= !y i:=by
  have hu:=pv σ u hp hf
  have hc:=p22 σ u hp hf
  have hn':=p1G σ u hσ hp hf ha hn
  let v:=po u
  have hv:=p1x u hu
  have hvc:=p41 u hc
  have hva:=p3a u ha
  have hvn: ¬ pk v 2:=fun h=>hn' (p5H u 2 h)
  let R:=pL (fun a: Bool=> !a) 2 1
  obtain ⟨x,hx,hxr⟩:=p0i u hu
  have hX: pF u x:= ⟨hx,hxr⟩
  obtain ⟨y,hY,ey⟩:=p6Q u hu hX (p40 u hu hvn hr hX)
  obtain ⟨z,hZ,ez⟩:=p6Q u hu hY (p40 u hu hvn hr hY)
  have hy:=p2A u hX hY ey
  have hz:=p2A u hY hZ ez
  have he: z=x:=p1g σ hσ u hf hp ha z x hZ hX (by rw [hz,hy]; simp)
  have e₁: pn y=R (pn x):=ey
  have e₂: pn x=R (pn y):=by rwa [he] at ez
  have h₁: ∀ i,pn x i=pn x (4*i+3):=by
    intro i
    calc
      pn x i=R (R (pn x)) i:=by rw [← e₁,← e₂]
      _=pn x (4*i+3):=p4O _ _
  have h₂: ∀ i,pn y i=pn y (4*i+3):=by
    intro i
    calc
      pn y i=R (R (pn y)) i:=by rw [← e₂,← e₁]
      _=pn y (4*i+3):=p4O _ _
  have hdX:=p6z u hX
  have hdY:=p6z u hY
  have hL:=p3E v hv hvc hva hvn _ apw_bool_not_injective
    (fun w hw=>p2g hv hvn (p10 u hr) hw)
    hdX.1 hdY.1 (p2y hdX hdY)
  have hs:=p9l hL h₁ h₂
  refine ⟨x,y,hX,hY,?_⟩
  have hbase: (x (-1) != y (-1))=true:=by rw [hy]; cases x (-1) <;> decide
  have hall: ∀ n: ℕ,(x (-1-(n:ℤ)) != y (-1-(n:ℤ)))=true:=by
    intro n
    induction n with
    | zero=>simpa using hbase
    | succ n ih =>
      have hh:=p0t _ _ _ _ (hs (-1-((n+1:ℕ):ℤ)) (by omega))
      change (x (-1-((n+1:ℕ):ℤ)) != y (-1-((n+1:ℕ):ℤ))) =
        (x (-1-((n+1:ℕ):ℤ)+1) != y (-1-((n+1:ℕ):ℤ)+1)) at hh
      rw [show (-1:ℤ)-((n+1:ℕ):ℤ)+1= -1-(n:ℤ) by omega] at hh
      exact hh.trans ih
  intro i hi
  apply p1U
  have h:=hall (-1-i).toNat
  rwa [show (-1:ℤ)-(((-1-i).toNat:ℕ):ℤ)=i by omega] at h
lemma p49 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (h: p2x σ): Nonempty (ApwCyclicPhase u 2):=by
  obtain ⟨k,hk,hd⟩:=h
  apply p7M σ hσ u hf (pv σ u hp hf) ha 2 k
  intro a
  exact_mod_cast hd a
lemma p6v (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (h: p2x σ)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) (k: ℕ) :
    Nonempty (ApwCyclicPhase u (2^k)):=by
  have hu:=pv σ u hp hf
  obtain ⟨φ⟩:=p49 σ hσ u hf hp ha h
  exact p2n u hu (p2e (p5q u hr)
    (p3Q u hu 2 φ) k)
def apwInv: List Bool → ℤ
  | []=>0
  | a :: w=>apwInv w + if a = false then (w.count true: ℤ) else 0
lemma apwInv_append (v w: List Bool) :
    apwInv (v ++ w) = apwInv v + apwInv w + (v.count false: ℤ) * (w.count true: ℤ):=by
  induction v with
  | nil=>simp [apwInv]
  | cons a v ih =>
    cases a <;> simp [apwInv,ih,List.count_append,List.count_cons] <;> push_cast <;> ring
lemma apwInv_swap_suffix (p: List Bool) :
    apwInv (p ++ [false,true]) - apwInv (p ++ [true,false]) = 1:=by
  simp only [apwInv_append]
  norm_num [apwInv,List.count_cons] <;> ring
lemma apwInv_incDet (σ: Bool → List Bool) :
    apwInv (σ false ++ σ true) - apwInv (σ true ++ σ false) = pw σ:=by
  rw [apwInv_append,apwInv_append]
  unfold pw pe
  ring
lemma p9s (σ: Bool → List Bool) (k: ℕ) :
    pw (p3 σ (k+1)) = pw (p3 σ k) * pw σ:=by
  simp only [pw,p2i]
  ring
lemma p1E (σ: Bool → List Bool) (k: ℕ) :
    pw (p3 σ k) = (pw σ)^k:=by
  induction k with
  | zero=>simp [pw,pe,p3,pR]
  | succ k ih=>rw [p9s,ih,pow_succ]
lemma apwIncDet_of_swapped_suffix (τ: Bool → List Bool) (p: List Bool)
    (h: (τ false ++ τ true = p ++ [false,true] ∧
          τ true ++ τ false = p ++ [true,false]) ∨
         (τ false ++ τ true = p ++ [true,false] ∧
          τ true ++ τ false = p ++ [false,true])) :
    pw τ = 1 ∨ pw τ = -1:=by
  have hi:=apwInv_incDet τ
  rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,h₁,apwInv_swap_suffix] at hi
    exact Or.inl hi.symm
  · rw [h₀,h₁] at hi
    have hs:=apwInv_swap_suffix p
    exact Or.inr (by omega)
lemma apw_int_square_unit (d: ℤ) (h: d^2 = 1 ∨ d^2 = -1): d = 1 ∨ d = -1:=by
  have hs: d^2 = 1:=by
    rcases h with h | h
    · exact h
    · nlinarith [sq_nonneg d]
  have hf: (d-1)*(d+1)=0:=by nlinarith
  rcases mul_eq_zero.mp hf with h₀ | h₁
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
theorem p69 (σ: Bool → List Bool) (p: List Bool)
    (h: (p3 σ 2 false ++ p3 σ 2 true = p ++ [false,true] ∧
          p3 σ 2 true ++ p3 σ 2 false = p ++ [true,false]) ∨
         (p3 σ 2 false ++ p3 σ 2 true = p ++ [true,false] ∧
          p3 σ 2 true ++ p3 σ 2 false = p ++ [false,true])) :
    pw σ = 1 ∨ pw σ = -1:=by
  have hd:=apwIncDet_of_swapped_suffix (p3 σ 2) p h
  rw [p1E] at hd
  exact apw_int_square_unit _ hd
def pK (x: ℤ → Bool) (a: ℤ) (n: ℕ): List Bool :=
  pd (fun i: ℕ=>x (a+(i:ℤ))) n
lemma p9c (x: ℤ → Bool) (a: ℤ) (m n: ℕ) :
    pK x a (m+n) = pK x a m ++ pK x (a+(m:ℤ)) n:=by
  unfold pK
  rw [p1K]
  simp only [Nat.cast_add,add_assoc]
lemma p5s (x: ℤ → Bool) (a: ℤ) (n: ℕ) :
    pK x a (n+1) = pK x a n ++ [x (a+(n:ℤ))] :=
  p1I _ _
lemma apwIntWindow_one (x: ℤ → Bool) (a: ℤ): pK x a 1 = [x a]:=by
  rw [show (1:ℕ)=0+1 by decide,p5s]
  simp [pK,pd]
lemma p2b (σ: Bool → List Bool) (x: ℤ → Bool) (a: ℤ) (n: ℕ) :
    p8 σ x (a+(n:ℤ)) = p8 σ x a +
      ((pg σ (pK x a n)).length:ℤ):=by
  induction n with
  | zero=>simp [pK,pd,p0w]
  | succ n ih =>
    rw [show a+((n+1:ℕ):ℤ)=a+(n:ℤ)+1 by push_cast; ring,
      pQ,ih,p5s,p1L,pJ,
      p0w,List.append_nil,List.length_append]
    push_cast <;> ring
lemma p4g (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (j: ℤ) :
    pK (pa σ hσ x) (p8 σ x j) (σ (x j)).length = σ (x j):=by
  symm
  apply p2f
  intro i hi
  exact (p0A σ hσ x j i hi).symm
lemma p4h (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (a: ℤ) (n: ℕ) :
    pK (pa σ hσ x) (p8 σ x a)
      (pg σ (pK x a n)).length = pg σ (pK x a n):=by
  induction n with
  | zero=>simp [pK,pd,p0w]
  | succ n ih =>
    rw [p5s,p1L,pJ,p0w,List.append_nil,
      List.length_append,p9c,ih,← p2b σ x a n,
      p4g]
lemma apwTwoBoundary_comp (σ τ: Bool → List Bool) (hτ: ∀ a,τ a≠[])
    (x: ℤ → Bool) (i: ℤ) :
    p8 (fun a=>pg σ (τ a)) x i =
      p8 σ (pa τ hτ x) (p8 τ x i):=by
  have h:=p8M (fun a=>pg σ (τ a)) x
    (fun j=>p8 σ (pa τ hτ x) (p8 τ x j))
    (by simp [pW]) (by
      intro j
      rw [pQ τ x j,p2b,
        p4g])
  exact (congrFun h i).symm
lemma apwTwoImage_comp (σ τ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (hτ: ∀ a,τ a≠[]) (hστ: ∀ a,pg σ (τ a)≠[])
    (x: ℤ → Bool) :
    pa (fun a=>pg σ (τ a)) hστ x =
      pa σ hσ (pa τ hτ x):=by
  funext i
  let ρ:=fun a=>pg σ (τ a)
  obtain ⟨j,hj,hj'⟩:=p0W ρ x hστ i
  let r:=(i-p8 ρ x j).toNat
  have hr: r < (ρ (x j)).length:=by
    rw [pQ] at hj'
    dsimp [r]
    omega
  have hi: p8 ρ x j+(r:ℤ)=i:=by dsimp [r]; omega
  have hw:=p4h σ hσ (pa τ hτ x)
    (p8 τ x j) (τ (x j)).length
  rw [p4g] at hw
  rw [← apwTwoBoundary_comp σ τ hτ x j] at hw
  change pK (pa σ hσ (pa τ hτ x))
    (p8 ρ x j) (ρ (x j)).length = ρ (x j) at hw
  have hr': r < (pK (pa σ hσ (pa τ hτ x))
    (p8 ρ x j) (ρ (x j)).length).length:=by rwa [hw]
  have he:=List.getElem_of_eq hw hr'
  simp only [pK,pO,hi] at he
  have hl:=p0A ρ hστ x j r hr
  rw [hi] at hl
  exact hl.trans he.symm
lemma p7i (σ τ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (hτ: ∀ a,τ a≠[]) (he: σ=τ) (x: ℤ → Bool) :
    pa σ hσ x = pa τ hτ x:=by
  subst τ
  rfl
lemma p3s (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) :
    pa (p3 σ 2) (p0b σ hσ 2) x =
      pa σ hσ (pa σ hσ x):=by
  have he: p3 σ 2 = fun a=>pg σ (σ a):=by
    have h1: p3 σ 1 = σ:=funext (p07 σ)
    funext a
    rw [p0L,h1]
  have h:=apwTwoImage_comp σ σ hσ hσ
    (fun a=>p3A σ hσ (σ a) (hσ a)) x
  exact (p7i _ _ _ _ he x).trans h
lemma p9h (τ: Bool → List Bool) (hτ: ∀ a,τ a≠[])
    (x y: ℤ → Bool) (a: ℤ) (h: ∀ i: ℤ,i<a → x i=y i) :
    p18 (pa τ hτ x) (pa τ hτ y)
      (p8 τ y a-p8 τ x a):=by
  refine ⟨p8 τ x a-1,?_⟩
  intro i hi
  obtain ⟨j,hj,hj'⟩:=p0W τ x hτ i
  have hjlt: j<a:=by
    by_contra hn
    have hh:=(p0h τ x hτ).monotone (show a≤j by omega)
    omega
  let n:=(a-j).toNat
  have hn: j+(n:ℤ)=a:=by dsimp [n]; omega
  have hw: p1d x y j j n:=by
    intro k hk
    apply h
    omega
  have hc:=p8N τ x y j j n hw n le_rfl
  rw [hn] at hc
  have he:=p7j τ hτ x y j j n hw
    (i-p8 τ x j) (by omega) (by rw [hn]; omega)
  rw [show p8 τ x j+(i-p8 τ x j)=i by omega,
    show p8 τ y j+(i-p8 τ x j)=
      i+(p8 τ y a-p8 τ x a) by omega] at he
  exact he
lemma apwFixed_left_cut_eq (τ: Bool → List Bool) (hτ: ∀ a,τ a≠[])
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u)
    (x y: ℤ → Bool) (hy: pl u y)
    (hxF: pa τ hτ x=x) (hyF: pa τ hτ y=y)
    (a: ℤ) (h: ∀ i: ℤ,i<a → x i=y i) :
    p8 τ x a=p8 τ y a:=by
  have hd:=p9h τ hτ x y a h
  rw [hxF,hyF] at hd
  by_contra hn
  exact (p24 hu ha hy (by omega) hd)
    ⟨a-1,fun i hi=>h i (by omega)⟩
lemma apwIntWindow_two (x: ℤ → Bool) (a: ℤ) :
    pK x a 2 = [x a,x (a+1)]:=by
  rw [show (2:ℕ)=1+1 by decide,p5s,apwIntWindow_one] <;> norm_num
lemma apwIntWindow_congr (x y: ℤ → Bool) (a: ℤ) (n: ℕ)
    (h: ∀ i: ℕ,i<n → x (a+(i:ℤ))=y (a+(i:ℤ))) :
    pK x a n=pK y a n:=by
  unfold pK
  apply List.ext_getElem
  · simp only [pH]
  · intro i hi hj
    rw [pO,pO]
    exact h i (by simpa only [pH] using hi)
lemma p8x (τ: Bool → List Bool) (hτ: ∀ a,τ a≠[])
    (x: ℤ → Bool) (hx: pa τ hτ x=x) :
    let w:=τ (x (-2)) ++ τ (x (-1))
    p8 τ x (-2)=-(w.length:ℤ) ∧
      pK x (p8 τ x (-2)) w.length=w:=by
  have hb:=p2b τ x (-2) 2
  have hw:=p4h τ hτ x (-2) 2
  rw [apwIntWindow_two] at hb hw
  norm_num at hb hw
  simp only [pJ,p0w,List.append_nil] at hb hw
  rw [pW] at hb
  rw [hx] at hw
  exact ⟨by omega,hw⟩
lemma apwTerminal_swap_words (τ: Bool → List Bool) (p: List Bool)
    (a b c d: Bool) (hneq: (τ false).length≠(τ true).length)
    (hac: a≠c) (hbd: b≠d)
    (hx: τ a ++ τ b=p ++ [a,b]) (hy: τ c ++ τ d=p ++ [c,d]) :
    (τ false ++ τ true=p ++ [false,true] ∧ τ true ++ τ false=p ++ [true,false]) ∨
    (τ false ++ τ true=p ++ [true,false] ∧ τ true ++ τ false=p ++ [false,true]):=by
  have hl: (τ a).length+(τ b).length=(τ c).length+(τ d).length:=by
    have h₁:=congrArg List.length hx
    have h₂:=congrArg List.length hy
    simp only [List.length_append,List.length_cons,List.length_nil] at h₁ h₂
    omega
  cases a <;> cases b <;> cases c <;> cases d <;> try contradiction
  all_goals first
    | exact Or.inl ⟨hx,hy⟩
    | exact Or.inl ⟨hy,hx⟩
    | omega
lemma p8y (τ: Bool → List Bool) (hτ: ∀ a,τ a≠[])
    (u: ℕ → Bool) (hu: p5 u) (ha: ¬ p0 u)
    (x y: ℤ → Bool) (hy: pl u y)
    (hxF: pa τ hτ x=x) (hyF: pa τ hτ y=y)
    (hlen: (τ false).length≠(τ true).length)
    (h₁: x (-1)≠y (-1)) (h₂: x (-2)≠y (-2))
    (he: ∀ i: ℤ,i≠ -1 → i≠ -2 → x i=y i) :
    ∃ p: List Bool,
      (τ false ++ τ true=p ++ [false,true] ∧ τ true ++ τ false=p ++ [true,false]) ∨
      (τ false ++ τ true=p ++ [true,false] ∧ τ true ++ τ false=p ++ [false,true]):=by
  have hcut:=apwFixed_left_cut_eq τ hτ u hu ha x y hy hxF hyF (-2)
    (fun i hi=>he i (by omega) (by omega))
  obtain ⟨hbx,hx⟩:=p8x τ hτ x hxF
  obtain ⟨hby,hy'⟩:=p8x τ hτ y hyF
  let L:=(τ (x (-2)) ++ τ (x (-1))).length
  have hL: (τ (y (-2)) ++ τ (y (-1))).length=L:=by
    dsimp [L]; omega
  have hmin: 2≤L:=by
    dsimp [L]
    rw [List.length_append]
    have h₀:=List.length_pos_iff.mpr (hτ (x (-2)))
    have h₁':=List.length_pos_iff.mpr (hτ (x (-1)))
    omega
  let B:=p8 τ x (-2)
  have hB: B+((L-2:ℕ):ℤ) = -2:=by dsimp [B,L] at *; omega
  let p:=pK x B (L-2)
  have hp: pK y B (L-2)=p:=by
    apply apwIntWindow_congr
    intro i hi
    exact (he (B+(i:ℤ)) (by omega) (by omega)).symm
  have hx': pK x B L=τ (x (-2)) ++ τ (x (-1)):=hx
  have hy'': pK y B L=τ (y (-2)) ++ τ (y (-1)):=by
    rw [← hcut,hL] at hy'
    exact hy'
  have hsplit: L=L-2+2:=by omega
  rw [hsplit,p9c,hB,apwIntWindow_two] at hx' hy''
  rw [hp] at hy''
  have hxword: τ (x (-2)) ++ τ (x (-1))=p ++ [x (-2),x (-1)]:=by
    simpa [p] using hx'.symm
  have hyword: τ (y (-2)) ++ τ (y (-1))=p ++ [y (-2),y (-1)]:=by
    simpa using hy''.symm
  exact ⟨p,apwTerminal_swap_words τ p _ _ _ _ hlen h₂ h₁ hxword hyword⟩
theorem p58 (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (hs: ∃ a: Bool,a ∈ σ a)
    (hlen: (σ false).length≠(σ true).length)
    (ha: ¬ p0 u) (hn: ¬ p2x σ) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) :
    pw σ=1 ∨ pw σ= -1:=by
  obtain ⟨x,y,hx,hy,h₁,h₂,he⟩:=p6w σ hσ u hf hp ha hn h0 hr
  have hxF:=(p3s σ hσ x).trans
    (p1t σ hσ u hf hp ha hx)
  have hyF:=(p3s σ hσ y).trans
    (p1t σ hσ u hf hp ha hy)
  obtain ⟨p,hp'⟩:=p8y (p3 σ 2)
    (p0b σ hσ 2) u (pv σ u hp hf)
    ha x y hy.1 hxF hyF (p3d σ hp hs hlen 2 (by decide)) h₁ h₂ he
  exact p69 σ p hp'
def p0v (σ: Bool → List Bool) (R: Bool → ℤ) (a: Bool): ℤ :=
  R false * pe σ false a + R true * pe σ true a
def p5a (R S: Bool → ℤ): ℤ :=
  R false * S true - R true * S false
def p2q (σ: Bool → List Bool) (k: ℕ) (a: Bool): ℤ :=
  ((p3 σ k a).length: ℤ)
lemma apwLengthRow_advance (σ: Bool → List Bool) (k: ℕ) :
    p2q σ (k+1) = p0v σ (p2q σ k):=by
  funext a
  unfold p2q p0v
  rw [← p2E σ (k+1) a,apwWeight_succ,
    p2E,p2E]
lemma apwRowDet_advance (σ: Bool → List Bool) (R S: Bool → ℤ) :
    p5a (p0v σ R) (p0v σ S) =
      p5a R S * pw σ:=by
  unfold p5a p0v pw
  ring
lemma apwRowDet_dvd_of_congr (m r: ℤ) (R S: Bool → ℤ)
    (h: ∀ a,m ∣ R a + r * S a) :
    m ∣ p5a R S:=by
  have h₀:=dvd_mul_of_dvd_left (h false) (S true)
  have h₁:=dvd_mul_of_dvd_left (h true) (S false)
  have he: (R false + r * S false) * S true -
      (R true + r * S true) * S false = p5a R S:=by
    unfold p5a
    ring
  rw [← he]
  exact dvd_sub h₀ h₁
lemma apw_dvd_mul_unit_right (m z d: ℤ) (hd: d=1 ∨ d= -1)
    (h: m ∣ z*d): m ∣ z:=by
  rcases hd with hd | hd
  · simpa [hd] using h
  · rw [hd,mul_neg_one] at h
    exact dvd_neg.mp h
lemma apwRowDet_dvd_back (σ: Bool → List Bool) (R S: ℕ → Bool → ℤ)
    (hd: pw σ=1 ∨ pw σ= -1)
    (N: ℕ)
    (hR: ∀ k,N≤k → R (k+1)=p0v σ (R k))
    (hS: ∀ k,N≤k → S (k+1)=p0v σ (S k))
    (m: ℤ) (n: ℕ) (h: m ∣ p5a (R (N+n)) (S (N+n))) :
    m ∣ p5a (R N) (S N):=by
  induction n with
  | zero=>simpa using h
  | succ n ih =>
    rw [show N+n.succ=N+n+1 by omega,
      hR (N+n) (by omega),hS (N+n) (by omega),apwRowDet_advance] at h
    exact ih (apw_dvd_mul_unit_right m _ _ hd h)
lemma p4b (z: ℤ)
    (h: ∀ j: ℕ,((2^j: ℕ): ℤ) ∣ z): z=0:=by
  by_contra hz
  let j:=z.natAbs+1
  have hb:=p5g (2^j) z hz (h j)
  have hp:=pU 2 (by decide) j
  dsimp [j] at hb hp
  omega
theorem p6e (σ: Bool → List Bool)
    (R S: ℕ → Bool → ℤ)
    (hd: pw σ=1 ∨ pw σ= -1)
    (N: ℕ)
    (hR: ∀ k,N≤k → R (k+1)=p0v σ (R k))
    (hS: ∀ k,N≤k → S (k+1)=p0v σ (S k))
    (h: ∀ j: ℕ,∃ k: ℕ,N≤k ∧ ∃ r: ℤ,
      ∀ a: Bool,((2^j: ℕ): ℤ) ∣ R k a+r*S k a) :
    p5a (R N) (S N)=0:=by
  apply p4b
  intro j
  obtain ⟨k,hk,r,hr⟩:=h j
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hk
  subst k
  exact apwRowDet_dvd_back σ R S hd N hR hS _ n
    (apwRowDet_dvd_of_congr _ r (R (N+n)) (S (N+n)) hr)
lemma p1z (z: ℤ) (h: |(z:ℝ)| < 1): z=0:=by
  have hh:=abs_lt.mp h
  have hl: (-1:ℤ)<z:=by exact_mod_cast hh.1
  have hu: z<(1:ℤ):=by exact_mod_cast hh.2
  omega
lemma apwApprox_congruence (K L J r m: ℤ) (θ: ℝ)
    (hK: |(K:ℝ)-θ*(L:ℝ)| < 1/2)
    (hJ: |(m:ℝ)*(J:ℝ)-(θ+(r:ℝ))*(L:ℝ)| < 1/2) :
    m ∣ K+r*L:=by
  have he: ((K+r*L-m*J: ℤ):ℝ) =
      ((K:ℝ)-θ*(L:ℝ))-((m:ℝ)*(J:ℝ)-(θ+(r:ℝ))*(L:ℝ)):=by
    push_cast
    ring
  have hsmall: |((K+r*L-m*J: ℤ):ℝ)| < 1:=by
    rw [he]
    have h₀:=abs_lt.mp hK
    have h₁:=abs_lt.mp hJ
    apply abs_lt.mpr
    constructor <;> linarith
  have hz:=p1z _ hsmall
  exact ⟨J,sub_eq_zero.mp hz⟩
def p59 (L: ℕ → Bool → ℤ) (θ: ℝ) (K: ℕ → Bool → ℤ): Prop :=
  ∀ ε: ℝ,0 < ε → ∃ N: ℕ,∀ k: ℕ,N ≤ k → ∀ a: Bool,
    |(K k a: ℝ) - θ * (L k a: ℝ)| < ε
lemma apwInc_real_nonneg (σ: Bool → List Bool) (i j: Bool) :
    0 ≤ (pe σ i j: ℝ):=by
  unfold pe
  positivity
lemma apwRowApprox_exact (σ: Bool → List Bool) (L K: ℕ → Bool → ℤ)
    (θ: ℝ) (hL: ∀ k,L (k+1) = p0v σ (L k))
    (hK: p59 L θ K) :
    ∃ N: ℕ,∀ k,N ≤ k → K (k+1) = p0v σ (K k):=by
  let C: ℝ:=1 + (pe σ false false: ℝ) + (pe σ true false: ℝ) +
    (pe σ false true: ℝ) + (pe σ true true: ℝ)
  have hc (i j: Bool):=apwInc_real_nonneg σ i j
  have hC: 0 < C:=by
    dsimp [C]
    linarith [hc false false,hc true false,hc false true,hc true true]
  let ε: ℝ:=1 / (2*C)
  have hε: 0 < ε:=by dsimp [ε]; positivity
  have hεC: ε*C = 1/2:=by
    dsimp [ε]
    field_simp [ne_of_gt hC] <;> ring
  obtain ⟨N,hN⟩:=hK ε hε
  refine ⟨N,?_⟩
  intro k hk
  funext a
  have hcoef: 1 + (pe σ false a: ℝ) + (pe σ true a: ℝ) ≤ C:=by
    cases a <;> dsimp [C] <;>
      linarith [hc false false,hc true false,hc false true,hc true true]
  have hb:=mul_le_mul_of_nonneg_left hcoef (le_of_lt hε)
  have ha₀:=abs_lt.mp (hN k hk false)
  have ha₁:=abs_lt.mp (hN k hk true)
  have ha₂:=abs_lt.mp (hN (k+1) (by omega) a)
  have hu₀:=mul_le_mul_of_nonneg_right (le_of_lt ha₀.2) (hc false a)
  have hl₀:=mul_le_mul_of_nonneg_right (le_of_lt ha₀.1) (hc false a)
  have hu₁:=mul_le_mul_of_nonneg_right (le_of_lt ha₁.2) (hc true a)
  have hl₁:=mul_le_mul_of_nonneg_right (le_of_lt ha₁.1) (hc true a)
  have he: ((K (k+1) a - p0v σ (K k) a: ℤ): ℝ) =
      ((K (k+1) a: ℝ) - θ*(L (k+1) a: ℝ)) -
      ((K k false: ℝ)-θ*(L k false: ℝ))*(pe σ false a: ℝ) -
      ((K k true: ℝ)-θ*(L k true: ℝ))*(pe σ true a: ℝ):=by
    rw [hL k]
    unfold p0v
    push_cast
    ring
  have hs: |((K (k+1) a - p0v σ (K k) a: ℤ): ℝ)| < 1:=by
    rw [he]
    apply abs_lt.mpr
    constructor <;> linarith
  exact sub_eq_zero.mp (p1z _ hs)
lemma apwLengthRow_pos (σ: Bool → List Bool) (hσ: ∀ a,σ a ≠ [])
    (k: ℕ) (a: Bool): 0 < p2q σ k a:=by
  unfold p2q
  exact_mod_cast (List.length_pos_iff.mpr (p0b σ hσ k a))
lemma p8L (σ: Bool → List Bool)
    (K L: ℕ → Bool → ℤ) (N: ℕ)
    (hK: ∀ k,N ≤ k → K (k+1) = p0v σ (K k))
    (hL: ∀ k,N ≤ k → L (k+1) = p0v σ (L k))
    (hd: p5a (K N) (L N) = 0) :
    ∀ n: ℕ,∀ a: Bool,K (N+n) a * L N false = L (N+n) a * K N false:=by
  intro n
  induction n with
  | zero =>
    intro a
    simp only [Nat.add_zero]
    cases a
    · ring
    · unfold p5a at hd
      nlinarith
  | succ n ih =>
    intro a
    rw [show N+n.succ = (N+n)+1 by omega,
      hK (N+n) (by omega),hL (N+n) (by omega)]
    unfold p0v
    calc
      (K (N+n) false * pe σ false a + K (N+n) true * pe σ true a) * L N false =
          (K (N+n) false * L N false) * pe σ false a +
          (K (N+n) true * L N false) * pe σ true a:=by ring
      _ = (L (N+n) false * K N false) * pe σ false a +
          (L (N+n) true * K N false) * pe σ true a:=by rw [ih false,ih true]
      _ = _:=by ring
lemma p60 (L K: ℕ → Bool → ℤ)
    (θ: ℝ) (N: ℕ) (hL: ∀ k a,0 < L k a)
    (hK: p59 L θ K)
    (hcross: ∀ n: ℕ,∀ a: Bool,
      K (N+n) a * L N false = L (N+n) a * K N false) :
    θ * (L N false: ℝ) = (K N false: ℝ):=by
  by_contra hne
  let q: ℝ:=(L N false: ℝ)
  let p: ℝ:=(K N false: ℝ)
  have hq: 0 < q:=by dsimp [q]; exact_mod_cast hL N false
  let D: ℝ:= |p-θ*q|
  have hD: 0 < D:=by
    apply abs_pos.mpr
    intro hz
    apply hne
    dsimp [p,q] at hz
    linarith
  let ε: ℝ:=D/(2*q)
  have hε: 0 < ε:=by dsimp [ε]; positivity
  obtain ⟨B,hB⟩:=hK ε hε
  let k:=N+B
  have hk: B ≤ k:=by dsimp [k]; omega
  have hsmall:=hB k hk false
  have hcross': (K k false: ℝ)*q = (L k false: ℝ)*p:=by
    dsimp [k,q,p]
    exact_mod_cast hcross B false
  have hidentity: ((K k false: ℝ)-θ*(L k false: ℝ))*q =
      (L k false: ℝ)*(p-θ*q):=by nlinarith [hcross']
  have habs:=congrArg abs hidentity
  have hlen: (1:ℝ) ≤ (L k false: ℝ):=by
    have hi: (1:ℤ) ≤ L k false:=by have:=hL k false; omega
    exact_mod_cast hi
  have hlen0: 0 ≤ (L k false: ℝ):=by linarith
  rw [abs_mul,abs_mul,abs_of_pos hq,abs_of_nonneg hlen0] at habs
  change (|(K k false: ℝ) - θ * (L k false: ℝ)|) * q = (L k false: ℝ) * D at habs
  have hεq: ε*q = D/2:=by
    dsimp [ε]
    field_simp [ne_of_gt hq] <;> ring
  have hupper:=mul_lt_mul_of_pos_right hsmall hq
  have hlower:=mul_le_mul_of_nonneg_right hlen (le_of_lt hD)
  linarith
lemma p8k (L K: ℕ → Bool → ℤ) (θ: ℝ)
    (hK: p59 L θ K)
    (hroot: ∀ j: ℕ,∃ r: ℤ,∃ J: ℕ → Bool → ℤ,
      p59 L ((θ+(r:ℝ))/((2^j: ℕ):ℝ)) J) (N: ℕ) :
    ∀ j: ℕ,∃ k: ℕ,N ≤ k ∧ ∃ r: ℤ,
      ∀ a: Bool,((2^j: ℕ):ℤ) ∣ K k a + r*L k a:=by
  intro j
  obtain ⟨r,J,hJ⟩:=hroot j
  let m: ℝ:=((2^j: ℕ):ℝ)
  have hm: 0 < m:=by dsimp [m]; positivity
  obtain ⟨A,hA⟩:=hK (1/2) (by norm_num)
  obtain ⟨B,hB⟩:=hJ (1/(2*m)) (by positivity)
  let k:=max N (max A B)
  have hkN: N ≤ k:=le_max_left _ _
  have hkA: A ≤ k:=le_trans (le_max_left _ _) (le_max_right _ _)
  have hkB: B ≤ k:=le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨k,hkN,r,?_⟩
  intro a
  apply apwApprox_congruence _ _ (J k a) _ _ θ (hA k hkA a)
  have he: m*(J k a: ℝ)-(θ+(r:ℝ))*(L k a: ℝ) =
      m*((J k a: ℝ)-((θ+(r:ℝ))/m)*(L k a: ℝ)):=by
    field_simp [ne_of_gt hm] <;> ring
  have hs:=hB k hkB a
  change |(J k a: ℝ)-((θ+(r:ℝ))/m)*(L k a: ℝ)| < 1/(2*m) at hs
  have ht:=mul_lt_mul_of_pos_left hs hm
  have hmε: m*(1/(2*m)) = (1/2:ℝ):=by
    field_simp [ne_of_gt hm] <;> ring
  rw [Int.cast_natCast]
  change |m*(J k a: ℝ)-(θ+(r:ℝ))*(L k a: ℝ)| < 1/2
  rw [he,abs_mul,abs_of_pos hm]
  linarith
theorem p6i (σ: Bool → List Bool)
    (hσ: ∀ a,σ a ≠ []) (hd: pw σ = 1 ∨ pw σ = -1)
    (θ: ℝ) (K: ℕ → Bool → ℤ)
    (hK: p59 (p2q σ) θ K)
    (hroot: ∀ j: ℕ,∃ r: ℤ,∃ J: ℕ → Bool → ℤ,
      p59 (p2q σ) ((θ+(r:ℝ))/((2^j: ℕ):ℝ)) J) :
    ∃ p q: ℤ,0 < q ∧ θ*(q:ℝ) = (p:ℝ):=by
  let L:=p2q σ
  have hL (k: ℕ): L (k+1) = p0v σ (L k):=apwLengthRow_advance σ k
  obtain ⟨N,hN⟩:=apwRowApprox_exact σ L K θ hL hK
  have hL': ∀ k,N ≤ k → L (k+1) = p0v σ (L k):=fun k _=>hL k
  have hz:=p6e σ K L hd N hN hL'
    (p8k L K θ hK hroot N)
  have hcross:=p8L σ K L N hN hL' hz
  have hp: ∀ k a,0 < L k a:=apwLengthRow_pos σ hσ
  exact ⟨K N false,L N false,hp N false,
    p60 L K θ N hp hK hcross⟩
lemma p6h (a b c d: ℝ)
    (ha: 1 ≤ a) (hb: 1 ≤ b) (hc: 1 ≤ c) (hd: 1 ≤ d)
    (hu: a*d-b*c=1 ∨ a*d-b*c= -1) :
    ∃ ρ μ: ℝ,0 < ρ ∧ ρ < 1 ∧ μ ≠ 0 ∧ |μ| ≤ 1/2 ∧
      (-ρ)*a+(1-ρ)*c=μ*(-ρ) ∧ (-ρ)*b+(1-ρ)*d=μ*(1-ρ):=by
  let D: ℝ:=(a-d)^2+4*b*c
  have hbc: 1 ≤ b*c:=by
    have h:=mul_le_mul hb hc (by linarith) (by linarith)
    linarith
  have hD: 4 ≤ D:=by
    dsimp [D]
    nlinarith [sq_nonneg (a-d)]
  let s:=Real.sqrt D
  have hs₀: 0 ≤ s:=Real.sqrt_nonneg _
  have hs₂: s^2=D:=Real.sq_sqrt (by linarith)
  have hs: 2 ≤ s:=by
    by_contra hn
    have hlt: s < 2:=lt_of_not_ge hn
    have h:=mul_pos (sub_pos.mpr hlt) (show 0 < 2+s by linarith)
    nlinarith
  let lam: ℝ:=(a+d+s)/2
  let μ: ℝ:=(a+d-s)/2
  have hlam: 2 ≤ lam:=by dsimp [lam]; linarith
  have hsum: lam+μ=a+d:=by dsimp [lam,μ]; ring
  have hprod: lam*μ=a*d-b*c:=by
    dsimp [lam,μ]
    dsimp [D] at hs₂
    nlinarith only [hs₂]
  have habs: lam*|μ|=1:=by
    have hh:=congrArg abs hprod
    rw [abs_mul,abs_of_nonneg (show 0 ≤ lam by linarith)] at hh
    rcases hu with h | h
    · simpa [h] using hh
    · simpa [h] using hh
  have hμne: μ ≠ 0:=by
    intro he
    simp [he] at habs
  have hμ: |μ| ≤ 1/2:=by
    have hh:=mul_le_mul_of_nonneg_right hlam (abs_nonneg μ)
    linarith
  have hμup: μ ≤ 1/2:=(le_abs_self μ).trans hμ
  have hchar: (a-μ)*(d-μ)=b*c:=by
    have hh: lam=a+d-μ:=by linarith
    rw [hh] at hprod
    nlinarith only [hprod]
  let t:=a+c-μ
  have ht: 0 < t:=by dsimp [t]; linarith
  have hct: c < t:=by dsimp [t]; linarith
  let ρ:=c/t
  refine ⟨ρ,μ,div_pos (by linarith) ht,?_,hμne,hμ,?_,?_⟩
  · dsimp [ρ]
    exact (div_lt_one ht).mpr hct
  · dsimp [ρ]
    field_simp [ne_of_gt ht]
    dsimp [t] <;> ring
  · dsimp [ρ]
    field_simp [ne_of_gt ht]
    dsimp [t] <;> nlinarith only [hchar]
def ph (ρ: ℝ) (w: List Bool): ℝ :=
  (w.count true: ℝ)-ρ*(w.length: ℝ)
lemma p3S (ρ: ℝ) (w: List Bool) :
    ph ρ w = (-ρ)*(w.count false: ℝ)+(1-ρ)*(w.count true: ℝ):=by
  have h: (w.count false: ℝ)+(w.count true: ℝ)=(w.length: ℝ):=by
    exact_mod_cast pM w
  unfold ph
  rw [← h]
  ring
lemma p1P (ρ: ℝ) (v w: List Bool) :
    ph ρ (v++w)=ph ρ v+ph ρ w:=by
  simp only [ph,List.count_append,List.length_append]
  push_cast
  ring
lemma p1u (ρ: ℝ) (a: Bool) :
    ph ρ [a] = if a then 1-ρ else -ρ:=by
  cases a <;> simp [ph,List.count_cons]
lemma p6J (ρ: ℝ) (h₀: 0 ≤ ρ) (h₁: ρ ≤ 1) (a: Bool) :
    |ph ρ [a]| ≤ 1:=by
  rw [p1u]
  cases a
  · change |-ρ| ≤ 1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |1-ρ| ≤ 1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma p0V (σ: Bool → List Bool) (hp: pb σ) (i j: Bool) :
    1 ≤ (pe σ i j: ℝ):=by
  have h: 1 ≤ (σ j).count i:=List.count_pos_iff.mpr (hp j i)
  unfold pe
  exact_mod_cast h
theorem p8C (σ: Bool → List Bool) (hp: pb σ)
    (hd: pw σ=1 ∨ pw σ= -1) :
    ∃ ρ μ: ℝ,0 < ρ ∧ ρ < 1 ∧ μ ≠ 0 ∧ |μ| ≤ 1/2 ∧
      ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a]:=by
  have hu: (pe σ false false: ℝ)*(pe σ true true: ℝ)-
      (pe σ false true: ℝ)*(pe σ true false: ℝ)=1 ∨
      (pe σ false false: ℝ)*(pe σ true true: ℝ)-
      (pe σ false true: ℝ)*(pe σ true false: ℝ)= -1:=by
    rcases hd with h | h
    · left
      unfold pw at h
      exact_mod_cast h
    · right
      unfold pw at h
      exact_mod_cast h
  obtain ⟨ρ,μ,hρ₀,hρ₁,hμ₀,hμ₁,hf,ht⟩:=p6h
    _ _ _ _ (p0V σ hp false false) (p0V σ hp false true)
    (p0V σ hp true false) (p0V σ hp true true) hu
  refine ⟨ρ,μ,hρ₀,hρ₁,hμ₀,hμ₁,?_⟩
  intro a
  rw [p3S ρ (σ a),p1u]
  cases a
  · simpa [pe] using hf
  · simpa [pe] using ht
lemma p6q (σ: Bool → List Bool) (ρ μ: ℝ)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a]) (w: List Bool) :
    ph ρ (pg σ w)=μ*ph ρ w:=by
  induction w with
  | nil=>simp [p0w,ph]
  | cons a w ih =>
    rw [pJ,p1P,he a,ih]
    have hh:=p1P ρ [a] w
    change ph ρ (a::w)=ph ρ [a]+ph ρ w at hh
    rw [hh]
    ring
lemma p3l (σ: Bool → List Bool) (ρ μ: ℝ)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a]) (k: ℕ) (w: List Bool) :
    ph ρ (pq σ k w)=μ^k*ph ρ w:=by
  induction k with
  | zero=>simp [pR]
  | succ k ih=>rw [p1r,p6q σ ρ μ he,ih,pow_succ]; ring
lemma apwDiscrep_power_abs (σ: Bool → List Bool) (ρ μ: ℝ)
    (hρ₀: 0 ≤ ρ) (hρ₁: ρ ≤ 1) (hμ: |μ| ≤ 1/2)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a]) (k: ℕ) (a: Bool) :
    |ph ρ (p3 σ k a)| ≤ (1/2:ℝ)^k:=by
  unfold p3
  rw [p3l σ ρ μ he,abs_mul,abs_pow]
  calc
    _ ≤ |μ|^k*1:=mul_le_mul_of_nonneg_left (p6J ρ hρ₀ hρ₁ a) (by positivity)
    _ = |μ|^k:=mul_one _
    _ ≤ (1/2:ℝ)^k:=by
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [pow_succ,pow_succ]
        exact mul_le_mul ih hμ (abs_nonneg μ) (by positivity)
lemma p6I (ρ: ℝ) (h₀: 0 ≤ ρ) (h₁: ρ ≤ 1) (w: List Bool) :
    |ph ρ w| ≤ (w.length: ℝ):=by
  have hsum: (w.count false: ℝ)+(w.count true: ℝ)=(w.length: ℝ):=by
    exact_mod_cast pM w
  have hfalse: 0 ≤ (w.count false: ℝ):=by positivity
  have htrue: 0 ≤ (w.count true: ℝ):=by positivity
  have hlen: 0 ≤ (w.length: ℝ):=by positivity
  have hmul₀:=mul_nonneg h₀ hlen
  have hmul₁:=mul_le_mul_of_nonneg_right h₁ hlen
  unfold ph
  apply abs_le.mpr
  constructor <;> linarith
lemma apwDiscrep_prefix_step (σ: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 σ u) (ρ μ: ℝ)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a])
    (j r: ℕ) :
    ph ρ (pd u (p4 σ u j+r)) =
      μ*ph ρ (pd u j) +
      ph ρ (pd (fun i=>u (p4 σ u j+i)) r):=by
  rw [p1K,p1P]
  have hb: pg σ (pd u j)=pd u (p4 σ u j):=hf j
  rw [← hb,p6q σ ρ μ he]
lemma p7d (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u) (ρ μ: ℝ)
    (h₀: 0 ≤ ρ) (h₁: ρ ≤ 1) (hμ: |μ| ≤ 1/2)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a])
    (M: ℕ) (hM: ∀ a,(σ a).length ≤ M) (n: ℕ) :
    |ph ρ (pd u n)| ≤ 2*(M:ℝ):=by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn: n=0
  · subst n
    simp [pd,ph]
  obtain ⟨j,hj,hj'⟩:=p09 σ u (ps σ hp) n
  have hb:=(p35 σ 2 M (p0K σ hp) hM (pd u j)).1
  rw [pH] at hb
  change 2*j ≤ p4 σ u j at hb
  have hjn: j<n:=by omega
  let r:=n-p4 σ u j
  have hn': n=p4 σ u j+r:=by dsimp [r]; omega
  have hr: r ≤ M:=by
    have h:=px σ u j
    have h':=hM (u j)
    dsimp [r]
    omega
  have hr': (r:ℝ) ≤ (M:ℝ):=by exact_mod_cast hr
  have hi:=ih j hjn
  have ht:=p6I ρ h₀ h₁ (pd (fun i=>u (p4 σ u j+i)) r)
  rw [pH] at ht
  conv_lhs=>rw [hn']
  rw [apwDiscrep_prefix_step σ u hf ρ μ he j r]
  calc
    _ ≤ |μ*ph ρ (pd u j)| +
        |ph ρ (pd (fun i=>u (p4 σ u j+i)) r)|:=abs_add_le _ _
    _ = |μ| * |ph ρ (pd u j)| +
        |ph ρ (pd (fun i=>u (p4 σ u j+i)) r)|:=by rw [abs_mul]
    _ ≤ (1/2:ℝ)*(2*(M:ℝ))+(M:ℝ):=by
      have hh:=mul_le_mul hμ hi (abs_nonneg _) (show (0:ℝ) ≤ 1/2 by norm_num)
      linarith
    _ = _:=by ring
lemma apw_half_pow_mul_nat_lt_one (n: ℕ) :
    (n:ℝ)*(1/2:ℝ)^n < 1:=by
  have h: (n:ℝ)+1 ≤ (2:ℝ)^n:=by
    exact_mod_cast pU 2 (by decide) n
  have hp: 0 < (1/2:ℝ)^n:=by positivity
  have hh:=mul_lt_mul_of_pos_right (show (n:ℝ)<(2:ℝ)^n by linarith) hp
  have he: (2:ℝ)^n*(1/2:ℝ)^n=1:=by
    rw [← mul_pow]
    norm_num
  linarith
theorem p7c (σ: Bool → List Bool) (ρ μ: ℝ)
    (h₀: 0 < ρ) (h₁: ρ < 1) (hμ₀: μ ≠ 0) (hμ: |μ| ≤ 1/2)
    (he: ∀ a: Bool,ph ρ (σ a)=μ*ph ρ [a]) :
    ¬ ∃ p q: ℤ,0 < q ∧ ρ*(q:ℝ)=(p:ℝ):=by
  rintro ⟨p,q,hq,hpq⟩
  let k:=q.toNat
  have hk: (k:ℤ)=q:=Int.toNat_of_nonneg (le_of_lt hq)
  have hk': (k:ℝ)=(q:ℝ):=by exact_mod_cast hk
  have hq': 0 < (q:ℝ):=by exact_mod_cast hq
  let w:=p3 σ k false
  have hsmall: |ph ρ w| ≤ (1/2:ℝ)^k :=
    apwDiscrep_power_abs σ ρ μ (le_of_lt h₀) (le_of_lt h₁) hμ he k false
  have hnonzero: ph ρ w ≠ 0:=by
    dsimp [w,p3]
    rw [p3l σ ρ μ he,p1u]
    change μ^k * (-ρ) ≠ 0
    exact mul_ne_zero (pow_ne_zero _ hμ₀) (neg_ne_zero.mpr (ne_of_gt h₀))
  let z: ℤ:=q*(w.count true:ℤ)-p*(w.length:ℤ)
  have hz: (z:ℝ)=(q:ℝ)*ph ρ w:=by
    dsimp [z,ph]
    push_cast
    calc
      _ = (q:ℝ)*(w.count true:ℝ)-(ρ*(q:ℝ))*(w.length:ℝ):=by rw [hpq]
      _ = _:=by ring
  have hbound: |(z:ℝ)| < 1:=by
    rw [hz,abs_mul,abs_of_pos hq',← hk']
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_lt (apw_half_pow_mul_nat_lt_one k)
  have hz0:=p1z z hbound
  have hz0': (z:ℝ)=0:=by exact_mod_cast hz0
  rw [hz] at hz0'
  exact (mul_ne_zero (ne_of_gt hq') hnonzero) hz0'
lemma p4H (u: ℕ → Bool) (ρ: ℝ) (s n: ℕ) :
    ph ρ (pd u (s+n)) - ph ρ (pd u s) =
      ph ρ (pd (fun i=>u (s+i)) n):=by
  rw [p1K,p1P]
  ring
lemma p8v (u: ℕ → Bool) (ρ: ℝ)
    (s t L: ℕ) (h: pc u u s t L) (i: ℕ) (hi: i ≤ L) :
    ph ρ (pd u (s+i)) - ph ρ (pd u s) =
      ph ρ (pd u (t+i)) - ph ρ (pd u t):=by
  rw [p4H,p4H]
  have hw: pc u u s t i:=fun j hj=>h j (by omega)
  rw [rayWindowAgree_rayPrefix hw]
lemma p5G (S: ℕ → ℝ) (B: ℝ)
    (hB: ∀ n,|S n| ≤ B) (ε: ℝ) (hε: 0 < ε) :
    ∃ p q: ℕ,sSup (Set.range S)-ε < S p ∧
      S q < sInf (Set.range S)+ε ∧
      ∀ n,sInf (Set.range S) ≤ S n ∧ S n ≤ sSup (Set.range S):=by
  have hn: (Set.range S).Nonempty:= ⟨S 0,⟨0,rfl⟩⟩
  have hu: BddAbove (Set.range S):=by
    refine ⟨B,?_⟩
    rintro x ⟨n,rfl⟩
    exact (abs_le.mp (hB n)).2
  have hl: BddBelow (Set.range S):=by
    refine ⟨-B,?_⟩
    rintro x ⟨n,rfl⟩
    exact (abs_le.mp (hB n)).1
  have hp: ∃ p,sSup (Set.range S)-ε < S p:=by
    by_contra! h
    have hh: sSup (Set.range S) ≤ sSup (Set.range S)-ε:=by
      apply csSup_le hn
      rintro x ⟨n,rfl⟩
      exact h n
    linarith
  have hq: ∃ q,S q < sInf (Set.range S)+ε:=by
    by_contra! h
    have hh: sInf (Set.range S)+ε ≤ sInf (Set.range S):=by
      apply le_csInf hn
      rintro x ⟨n,rfl⟩
      exact h n
    linarith
  obtain ⟨p,hp⟩:=hp
  obtain ⟨q,hq⟩:=hq
  exact ⟨p,q,hp,hq,fun n=> ⟨csInf_le hl ⟨n,rfl⟩,le_csSup hu ⟨n,rfl⟩⟩⟩
lemma apw_bounded_height_near_max {α: Type*} (u: ℕ → α)
    (hu: p5 u) (S: ℕ → ℝ) (B: ℝ)
    (hB: ∀ n,|S n| ≤ B)
    (hm: ∀ s t L: ℕ,pc u u s t L →
      ∀ i: ℕ,i ≤ L → S (s+i)-S s = S (t+i)-S t)
    (ε: ℝ) (hε: 0 < ε) :
    ∃ L: ℕ,∀ s: ℕ,∃ i: ℕ,i ≤ L ∧ sSup (Set.range S)-ε < S (s+i):=by
  obtain ⟨p,q,hp,hq,hbounds⟩:=p5G S B hB (ε/2) (by linarith)
  let K:=max p q
  obtain ⟨D,hD⟩:=hu 0 K
  refine ⟨D+K,?_⟩
  intro s
  obtain ⟨t,ht₀,ht₁,ht⟩:=hD s
  have hp':=hm 0 t K ht p (le_max_left p q)
  have hq':=hm 0 t K ht q (le_max_right p q)
  simp only [Nat.zero_add] at hp' hq'
  have hlow:=(hbounds (t+q)).1
  let i:=t-s+p
  have hi: s+i=t+p:=by dsimp [i]; omega
  have hK: p ≤ K:=le_max_left _ _
  refine ⟨i,by dsimp [i]; omega,?_⟩
  rw [hi]
  linarith
theorem apw_bounded_height_uniform {α: Type*} (u: ℕ → α)
    (hu: p5 u) (S: ℕ → ℝ) (B: ℝ)
    (hB: ∀ n,|S n| ≤ B)
    (hm: ∀ s t L: ℕ,pc u u s t L →
      ∀ i: ℕ,i ≤ L → S (s+i)-S s = S (t+i)-S t) :
    ∀ ε: ℝ,0 < ε → ∃ L: ℕ,∀ s t: ℕ,
      pc u u s t L → |S s-S t| < ε:=by
  intro ε hε
  obtain ⟨L,hL⟩:=apw_bounded_height_near_max u hu S B hB hm ε hε
  obtain ⟨p,q,hp,hq,hbounds⟩:=p5G S B hB ε hε
  refine ⟨L,?_⟩
  intro s t hst
  obtain ⟨i,hi,hi'⟩:=hL s
  obtain ⟨j,hj,hj'⟩:=hL t
  have he₁:=hm s t L hst i hi
  have he₂:=hm s t L hst j hj
  have hb₁:=(hbounds (t+i)).2
  have hb₂:=(hbounds (s+j)).2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
def p2h {α: Type*} (u: ℕ → α) (θ: ℝ): Prop :=
  ∀ ε: ℝ,0 < ε → ∃ L: ℕ,∀ s t: ℕ,
    pc u u s t L → ∃ z: ℤ,|(z:ℝ)-θ*((t:ℝ)-(s:ℝ))| < ε
theorem apwDiscrep_rayAngle (u: ℕ → Bool) (hu: p5 u)
    (ρ B: ℝ) (hB: ∀ n,|ph ρ (pd u n)| ≤ B) :
    p2h u ρ:=by
  have h:=apw_bounded_height_uniform u hu (fun n=>ph ρ (pd u n)) B hB
    (fun s t L hw i hi=>p8v u ρ s t L hw i hi)
  intro ε hε
  obtain ⟨L,hL⟩:=h ε hε
  refine ⟨L,?_⟩
  intro s t hw
  have hh:=hL s t hw
  change |ph ρ (pd u s)-ph ρ (pd u t)| < ε at hh
  rw [abs_sub_comm] at hh
  refine ⟨((pd u t).count true:ℤ)-((pd u s).count true:ℤ),?_⟩
  unfold ph at hh
  simp only [pH] at hh
  push_cast
  convert hh using 1 <;> ring
def p0o (x ε: ℝ): Prop:= ∃ z: ℤ,|(z:ℝ)-x| < ε
lemma p2r {x ε δ: ℝ} (h: p0o x ε) (he: ε ≤ δ) :
    p0o x δ:=by
  obtain ⟨z,hz⟩:=h
  exact ⟨z,lt_of_lt_of_le hz he⟩
lemma apwNearInt_add {x y ε δ: ℝ} (hx: p0o x ε) (hy: p0o y δ) :
    p0o (x+y) (ε+δ):=by
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  refine ⟨a+b,?_⟩
  push_cast
  have he: (a:ℝ)+(b:ℝ)-(x+y)=((a:ℝ)-x)+((b:ℝ)-y):=by ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (add_lt_add ha hb)
lemma apwNearInt_sub {x y ε δ: ℝ} (hx: p0o x ε) (hy: p0o y δ) :
    p0o (x-y) (ε+δ):=by
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  refine ⟨a-b,?_⟩
  push_cast
  apply abs_lt.mpr
  have ha':=abs_lt.mp ha
  have hb':=abs_lt.mp hb
  constructor <;> linarith
lemma apwNearInt_add_integer {x ε: ℝ} (h: p0o x ε) (r: ℤ) :
    p0o (x+(r:ℝ)) ε:=by
  obtain ⟨z,hz⟩:=h
  refine ⟨z+r,?_⟩
  push_cast
  convert hz using 1 <;> ring
lemma apwRayAngle_even_half {α: Type*} (u: ℕ → α) (F: α → α → α)
    (hr: p11 u F 0) (θ ε: ℝ) (hθ: p2h u θ) (hε: 0 < ε) :
    ∃ L: ℕ,∀ s t: ℕ,s%2=t%2 → pc u u s t L →
      p0o ((θ/2)*((t:ℝ)-(s:ℝ))) ε:=by
  obtain ⟨L,hL⟩:=hθ ε hε
  refine ⟨2*L+2,?_⟩
  intro s t hp hw
  have hh:=p5M hr s t L (by omega) (by omega) hp hw
  obtain ⟨z,hz⟩:=hL (s/2) (t/2) hh
  have he: (t:ℝ)-(s:ℝ)=2*((((t/2:ℕ):ℝ))-(((s/2:ℕ):ℝ))):=by
    have hi: (t:ℤ)-(s:ℤ)=2*(((t/2:ℕ):ℤ)-((s/2:ℕ):ℤ)):=by omega
    exact_mod_cast hi
  refine ⟨z,?_⟩
  rw [he]
  convert hz using 1 <;> ring
lemma apwNearInt_even_shift (θ ε: ℝ) (r: ℤ) (s t: ℕ) (hp: s%2=t%2)
    (h: p0o ((θ/2)*((t:ℝ)-(s:ℝ))) ε) :
    p0o (((θ+(r:ℝ))/2)*((t:ℝ)-(s:ℝ))) ε:=by
  let d: ℤ:=((t/2:ℕ):ℤ)-((s/2:ℕ):ℤ)
  have hi: (t:ℤ)-(s:ℤ)=2*d:=by dsimp [d]; omega
  have he: (t:ℝ)-(s:ℝ)=2*(d:ℝ):=by exact_mod_cast hi
  have hh:=apwNearInt_add_integer h (r*d)
  have he': ((θ+(r:ℝ))/2)*((t:ℝ)-(s:ℝ)) =
      (θ/2)*((t:ℝ)-(s:ℝ))+((r*d:ℤ):ℝ):=by rw [he]; push_cast; ring
  rwa [he']
lemma apwNearInt_odd_half (θ ε: ℝ) (d: ℕ) (hd: d%2=1)
    (h: p0o (θ*(d:ℝ)) ε) :
    ∃ r: ℤ,(r=0 ∨ r=1) ∧ p0o (((θ+(r:ℝ))/2)*(d:ℝ)) ε:=by
  obtain ⟨z,hz⟩:=h
  let r: ℤ:=z%2
  have hr: r=0 ∨ r=1:=by dsimp [r]; omega
  let b: ℤ:=(z+r*(d:ℤ))/2
  have hb: 2*b=z+r*(d:ℤ):=by
    rcases hr with h₀ | h₁
    · dsimp [b]; rw [h₀,zero_mul,add_zero]; dsimp [r] at h₀; omega
    · dsimp [b]; rw [h₁,one_mul]; dsimp [r] at h₁; omega
  have hb': 2*(b:ℝ)=(z:ℝ)+(r:ℝ)*(d:ℝ):=by exact_mod_cast hb
  have he: (b:ℝ)-((θ+(r:ℝ))/2)*(d:ℝ)=((z:ℝ)-θ*(d:ℝ))/2:=by linarith [hb']
  refine ⟨r,hr,b,?_⟩
  rw [he,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hp:=abs_nonneg ((z:ℝ)-θ*(d:ℝ))
  linarith
lemma apwRayAngle_half_at_scale {α: Type*} (u: ℕ → α) (F: α → α → α)
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u F 0) (θ ε: ℝ) (hθ: p2h u θ) (hε: 0 < ε) :
    ∃ r: ℤ,(r=0 ∨ r=1) ∧ ∃ L: ℕ,∀ s t: ℕ,
      pc u u s t L →
        p0o (((θ+(r:ℝ))/2)*((t:ℝ)-(s:ℝ))) ε:=by
  let δ: ℝ:=ε/4
  have hδ: 0 < δ:=by dsimp [δ]; linarith
  obtain ⟨L₁,h₁⟩:=hθ δ hδ
  obtain ⟨L₂,h₂⟩:=apwRayAngle_even_half u F hr θ δ hθ hδ
  let L:=max L₁ L₂
  obtain ⟨d,hd₀,hd,hdw⟩:=p2w hu hn 0 L 0 1
  have hd': d%2=1:=by omega
  obtain ⟨r,hr',hroot⟩:=apwNearInt_odd_half θ δ d hd' (by
    unfold p0o
    simpa only [Nat.cast_zero,sub_zero] using h₁ 0 d (fun i hi=>hdw i (lt_of_lt_of_le hi (le_max_left _ _))))
  let β: ℝ:=(θ+(r:ℝ))/2
  have heven: ∀ s t: ℕ,s%2=t%2 → pc u u s t L →
      p0o (β*((t:ℝ)-(s:ℝ))) δ:=by
    intro s t hp hw
    exact apwNearInt_even_shift θ δ r s t hp (h₂ s t hp (fun i hi=>hw i (lt_of_lt_of_le hi (le_max_right _ _))))
  have hanchor: ∀ t: ℕ,pc u u 0 t L → p0o (β*(t:ℝ)) (δ+δ):=by
    intro t hw
    by_cases ht: t%2=0
    · have hh:=heven 0 t (by omega) hw
      apply p2r (x:=β*(t:ℝ)) (ε:=δ) _ (by linarith)
      simpa only [Nat.cast_zero,sub_zero] using hh
    · have hm:=p2M (p6E hdw) hw
      have hh:=heven d t (by omega) hm
      have hj:=apwNearInt_add hroot hh
      change p0o (β*(d:ℝ)+β*((t:ℝ)-(d:ℝ))) (δ+δ) at hj
      rw [show β*(d:ℝ)+β*((t:ℝ)-(d:ℝ))=β*(t:ℝ) by ring] at hj
      exact hj
  obtain ⟨D,hD⟩:=hu 0 L
  refine ⟨r,hr',D+L,?_⟩
  intro s t hw
  obtain ⟨p,hp,hp',hpw⟩:=hD s
  let j:=p-s
  have hj: s+j=p:=by dsimp [j]; omega
  have hsub:=p1j hw j L (by dsimp [j]; omega)
  rw [hj] at hsub
  have hq:=hanchor (t+j) (p2M hpw hsub)
  have hp'':=hanchor p hpw
  have hh:=apwNearInt_sub hq hp''
  have he: β*((t+j:ℕ):ℝ)-β*(p:ℝ)=β*((t:ℝ)-(s:ℝ)):=by
    rw [← hj]
    push_cast
    ring
  rw [he] at hh
  exact p2r hh (by dsimp [δ]; linarith)
theorem apwRayAngle_half {α: Type*} (u: ℕ → α) (F: α → α → α)
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u F 0) (θ: ℝ) (hθ: p2h u θ) :
    ∃ r: ℤ,(r=0 ∨ r=1) ∧ p2h u ((θ+(r:ℝ))/2):=by
  by_cases h₀: p2h u ((θ+((0:ℤ):ℝ))/2)
  · exact ⟨0,Or.inl rfl,h₀⟩
  by_cases h₁: p2h u ((θ+((1:ℤ):ℝ))/2)
  · exact ⟨1,Or.inr rfl,h₁⟩
  unfold p2h at h₀ h₁
  push_neg at h₀ h₁
  obtain ⟨e₀,he₀,h₀⟩:=h₀
  obtain ⟨e₁,he₁,h₁⟩:=h₁
  obtain ⟨r,hr',L,hL⟩:=apwRayAngle_half_at_scale u F hu hn hr θ (min e₀ e₁) hθ (lt_min he₀ he₁)
  rcases hr' with h | h
  · subst r
    obtain ⟨s,t,hw,hbad⟩:=h₀ L
    obtain ⟨z,hz⟩:=p2r (hL s t hw) (min_le_left e₀ e₁)
    exact False.elim (not_lt_of_ge (hbad z) hz)
  · subst r
    obtain ⟨s,t,hw,hbad⟩:=h₁ L
    obtain ⟨z,hz⟩:=p2r (hL s t hw) (min_le_right e₀ e₁)
    exact False.elim (not_lt_of_ge (hbad z) hz)
lemma apwRayAngle_dyadic_roots {α: Type*} (u: ℕ → α) (F: α → α → α)
    (hu: p5 u) (hn: ¬ pk u 2)
    (hr: p11 u F 0) (θ: ℝ) (hθ: p2h u θ) (j: ℕ) :
    ∃ r: ℤ,p2h u ((θ+(r:ℝ))/((2^j: ℕ):ℝ)):=by
  induction j with
  | zero=>exact ⟨0,by simpa using hθ⟩
  | succ j ih =>
    obtain ⟨r,h⟩:=ih
    obtain ⟨s,_,hs⟩:=apwRayAngle_half u F hu hn hr _ h
    refine ⟨r+s*((2^j:ℕ):ℤ),?_⟩
    have he: (θ+((r+s*((2^j:ℕ):ℤ):ℤ):ℝ))/((2^(j+1):ℕ):ℝ) =
        ((θ+(r:ℝ))/((2^j:ℕ):ℝ)+(s:ℝ))/2:=by
      push_cast
      rw [pow_succ]
      have hnz: (2:ℝ)^j ≠ 0:=by positivity
      field_simp [hnz] <;> ring
    rwa [he]
lemma apwRayAngle_boundary_near (τ: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 τ u) (θ ε: ℝ) (L: ℕ)
    (hL: ∀ a,L ≤ (τ a).length)
    (h: ∀ s t: ℕ,pc u u s t L →
      p0o (θ*((t:ℝ)-(s:ℝ))) ε)
    (i j: ℕ) (he: u i=u j) :
    p0o (θ*((p4 τ u j:ℝ)-(p4 τ u i:ℝ))) ε :=
  h _ _ (p0X τ u hf i j L he (hL (u i)))
lemma apwRayAngle_long_images (τ: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 τ u) (ha: ¬ p0 u)
    (θ ε: ℝ) (hε: 0 < ε) (L: ℕ) (hL: ∀ a,L ≤ (τ a).length)
    (h: ∀ s t: ℕ,pc u u s t L →
      p0o (θ*((t:ℝ)-(s:ℝ))) ε) :
    ∀ a: Bool,p0o (θ*((τ a).length:ℝ)) (6*ε):=by
  let B: ℕ → ℝ:=fun n=>θ*(p4 τ u n:ℝ)
  have hB: ∀ i j: ℕ,u i=u j → p0o (B j-B i) ε:=by
    intro i j he
    have hh:=apwRayAngle_boundary_near τ u hf θ ε L hL h i j he
    have eq: B j-B i=θ*((p4 τ u j:ℝ)-(p4 τ u i:ℝ)):=by dsimp [B]; ring
    rwa [eq]
  have hstep: ∀ i,B (i+1)=B i+θ*((τ (u i)).length:ℝ):=by
    intro i
    dsimp [B]
    rw [px]
    push_cast
    ring
  obtain ⟨i,j,_,_,he,hne⟩:=p8T u ha 0
  have hbridge: p0o (B (j+1)-B (i+1)) ε:=by
    rw [hstep i,hstep j,he,show B j+θ*((τ (u j)).length:ℝ)-(B i+θ*((τ (u j)).length:ℝ))=B j-B i by ring]
    exact hB i j he
  have hall: ∀ t: ℕ,p0o (B t-B (i+1)) (3*ε):=by
    intro t
    rcases p8t (u (i+1)) (u (j+1)) (u t) hne with h₀ | h₁
    · exact p2r (hB (i+1) t h₀.symm) (by linarith)
    · have hh:=apwNearInt_add (hB (j+1) t h₁.symm) hbridge
      rw [show (B t-B (j+1))+(B (j+1)-B (i+1))=B t-B (i+1) by ring] at hh
      exact p2r hh (by linarith)
  intro a
  obtain ⟨t,_,ht⟩:=pP u ha a 0
  have hh:=apwNearInt_sub (hall (t+1)) (hall t)
  have eq: B (t+1)-B (i+1)-(B t-B (i+1))=θ*((τ a).length:ℝ):=by rw [hstep,ht]; ring
  rw [eq] at hh
  exact p2r hh (by linarith)
lemma apwRayAngle_lengths_near (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (θ: ℝ) (hθ: p2h u θ) :
    ∀ ε: ℝ,0 < ε → ∃ K: ℕ,∀ k: ℕ,K ≤ k → ∀ a: Bool,
      p0o (θ*((p3 σ k a).length:ℝ)) ε:=by
  intro ε hε
  obtain ⟨L,hL⟩:=hθ (ε/6) (by linarith)
  obtain ⟨K,hK⟩:=p1l σ hσ hp L
  refine ⟨K,?_⟩
  intro k hk a
  have hh:=apwRayAngle_long_images (p3 σ k) u (pz σ u hf k)
    ha θ (ε/6) (by linarith) L (hK k hk) hL a
  exact p2r hh (by linarith)
lemma apwNearInt_round (x ε: ℝ) (hε: ε ≤ 1/2) (h: p0o x ε) :
    |((⌊x+1/2⌋: ℤ):ℝ)-x| < ε:=by
  obtain ⟨z,hz⟩:=h
  have hh:=abs_lt.mp hz
  have he: ⌊x+1/2⌋ = z:=by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rwa [he]
lemma p8J (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (θ: ℝ) (hθ: p2h u θ) :
    ∃ K: ℕ → Bool → ℤ,p59 (p2q σ) θ K:=by
  refine ⟨fun k a=> ⌊θ*(p2q σ k a:ℝ)+1/2⌋,?_⟩
  intro ε hε
  let δ:=min ε (1/2:ℝ)
  have hδ: 0 < δ:=lt_min hε (by norm_num)
  obtain ⟨N,hN⟩:=apwRayAngle_lengths_near σ u hσ hp hf ha θ hθ δ hδ
  refine ⟨N,?_⟩
  intro k hk a
  have hh:=apwNearInt_round (θ*((p3 σ k a).length:ℝ)) δ (min_le_right _ _) (hN k hk a)
  apply lt_of_lt_of_le _ (min_le_left ε (1/2:ℝ))
  simpa only [p2q,Int.cast_natCast] using hh
lemma apwIncDet_power_unit (σ: Bool → List Bool) (hd: pw σ=1 ∨ pw σ= -1)
    (k: ℕ): pw (p3 σ k)=1 ∨ pw (p3 σ k)= -1:=by
  induction k with
  | zero=>left; simp [pw,pe,p3,pR]
  | succ k ih =>
    rw [p9s]
    rcases ih with h | h <;> rcases hd with hd | hd <;> simp [h,hd]
lemma p8j (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u)
    (hd: pw σ=1 ∨ pw σ= -1) :
    ∃ ρ: ℝ,p2h u ρ ∧ ¬ (∃ p q: ℤ,0 < q ∧ ρ*(q:ℝ)=(p:ℝ)):=by
  obtain ⟨k,hk⟩:=p0l σ hp
  let τ:=p3 σ k
  have hfτ: p6 τ u:=pz σ u hf k
  obtain ⟨ρ,μ,hρ₀,hρ₁,hμ₀,hμ₁,he⟩:=p8C τ hk (apwIncDet_power_unit σ hd k)
  let M:=max (τ false).length (τ true).length
  have hM: ∀ a: Bool,(τ a).length ≤ M:=by
    intro a
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨ρ,?_,p7c τ ρ μ hρ₀ hρ₁ hμ₀ hμ₁ he⟩
  apply apwDiscrep_rayAngle u (pv σ u hp hf) ρ (2*(M:ℝ))
  exact p7d τ u hk hfτ ρ μ (le_of_lt hρ₀) (le_of_lt hρ₁) hμ₁ he M hM
theorem p6u (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a ≠ []) (hp: pr σ) (hf: p6 σ u)
    (ha: ¬ p0 u) (hd: pw σ=1 ∨ pw σ= -1)
    (hn: ¬ pk u 2) (F: Bool → Bool → Bool) (hr: p11 u F 0): False:=by
  obtain ⟨ρ,hρ,hirr⟩:=p8j σ u hp hf hd
  obtain ⟨K,hK⟩:=p8J σ u hσ hp hf ha ρ hρ
  apply hirr
  apply p6i σ hσ hd ρ K hK
  intro j
  obtain ⟨r,hr'⟩:=apwRayAngle_dyadic_roots u F (pv σ u hp hf) hn hr ρ hρ j
  exact ⟨r,p8J σ u hσ hp hf ha _ hr'⟩
theorem p4D (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (hs: ∃ a: Bool,a ∈ σ a)
    (hlen: (σ false).length≠(σ true).length)
    (ha: ¬ p0 u) (hn: ¬ p2x σ) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)): False:=by
  have hd:=p58 σ hσ u hf hp hs hlen ha hn h0 hr
  exact p6u σ u hσ hp hf ha hd
    (p1G σ u hσ hp hf ha hn) _ (p5q u hr)
/-! ## Packet 53: linear recurrence, separation and common-ray rigidity. -/
def p6t (u: ℕ → Bool): Prop :=
  ∃ C: ℕ,0 < C ∧ ∀ s L N: ℕ,∃ t: ℕ,
    N ≤ t ∧ t ≤ N+C*(L+1) ∧ pc u u s t L
lemma apw_uniform_two_wait (u: ℕ → Bool) (hu: p5 u) :
    ∃ D: ℕ,∀ s N: ℕ,∃ t: ℕ,N ≤ t ∧ t ≤ N+D ∧ pc u u s t 2:=by
  classical
  let p: p0x u 2 → ℕ:=fun w=>Classical.choose w.property
  let d: p0x u 2 → ℕ:=fun w=>Classical.choose (hu (p w) 2)
  obtain ⟨D,hD⟩:=p1w d
  refine ⟨D,?_⟩
  intro s N
  let w:=p3H u 2 s
  obtain ⟨t,ht,ht',he⟩:=Classical.choose_spec (hu (p w) 2) N
  have hsp: pc u u s (p w) 2:=by
    intro i hi
    exact Classical.choose_spec w.property ⟨i,hi⟩
  exact ⟨t,ht,by have hh:=hD w; change d w ≤ D at hh; change t ≤ N+d w at ht'; omega,
    p2M hsp he⟩
lemma p8R (σ: Bool → List Bool) (u: ℕ → Bool)
    (M: ℕ) (hM: ∀ a,(σ a).length ≤ M) (j d: ℕ) :
    p4 σ u (j+d) ≤ p4 σ u j+M*d:=by
  induction d with
  | zero=>simp
  | succ d ih =>
    rw [show j+(d+1)=j+d+1 by omega,px,Nat.mul_succ]
    have h:=hM (u (j+d))
    omega
lemma p9k (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u): p6t u:=by
  obtain ⟨D,hD⟩:=apw_uniform_two_wait u (p2t σ u hp hf)
  let C:=(p00 σ 1+1)^2
  refine ⟨C*(D+2),by dsimp [C]; positivity,?_⟩
  intro s L N
  obtain ⟨k,hk,hk'⟩:=p6R σ hp L
  let τ:=p3 σ k
  let M:=p00 σ k
  have hτ: ∀ a,τ a ≠ []:=p0b σ (ps σ hp) k
  have hfτ: p6 τ u:=pz σ u hf k
  have hM: ∀ a,(τ a).length ≤ M:=p48 σ k
  have hmin: ∀ a,L ≤ (τ a).length:=fun a=>hk.trans (apwMinLen_le σ k a)
  obtain ⟨i,hi,hi'⟩:=p09 τ u hτ s
  obtain ⟨j,hj,hj'⟩:=p09 τ u hτ N
  let r:=s-p4 τ u i
  have hs: s=p4 τ u i+r:=by dsimp [r]; omega
  have hr: r < (τ (u i)).length:=by
    have h:=px τ u i
    dsimp [r]; omega
  obtain ⟨l,hl,hl',hw⟩:=hD i (j+1)
  have ha:=p5J τ u hfτ i l hw
  have hsub: r+L ≤ (τ (u i)).length+(τ (u (i+1))).length:=by
    have h:=hmin (u (i+1)); omega
  refine ⟨p4 τ u l+r,?_,?_,?_⟩
  · have h:=p1C τ u hl
    omega
  · have hlj: j+(l-j)=l:=by omega
    have hb:=p8R τ u M hM j (l-j)
    rw [hlj] at hb
    have hh:=Nat.mul_le_mul_left M (show l-j ≤ D+1 by omega)
    have hrM:=hM (u i)
    have hkM: M ≤ C*(L+1):=hk'
    calc
      p4 τ u l+r ≤ N+M*(D+2):=by
        rw [show D+2=D+1+1 by omega,Nat.mul_succ]; omega
      _ ≤ N+(C*(L+1))*(D+2):=Nat.add_le_add_left (Nat.mul_le_mul_right _ hkM) _
      _ = N+C*(D+2)*(L+1):=by ring
  · rw [hs]
    exact p1j ha r L hsub
lemma p9f (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u): p6t u:=by
  obtain ⟨k,hk⟩:=p0l σ hp
  exact p9k _ u hk (pz σ u hf k)
def p4e (u: ℕ → Bool) (K: ℕ): Prop :=
  ∀ s t L: ℕ,s ≠ t → pc u u s t L → L ≤ K*(max s t-min s t)
lemma p8m (u: ℕ → Bool) (ha: ¬ p0 u)
    (h: p6t u): ∃ K: ℕ,0 < K ∧ p4e u K:=by
  obtain ⟨C,hC,h⟩:=h
  have hordered: ∀ s d L: ℕ,0 < d → pc u u s (s+d) L → L ≤ 3*C*d:=by
    intro s d L hd hw
    by_contra hn
    have hbound: C*(d+1+1) ≤ 3*C*d:=by
      calc
        C*(d+1+1) ≤ C*(3*d):=Nat.mul_le_mul_left _ (by omega)
        _ = 3*C*d:=by ring
    apply ha
    refine ⟨0,d,hd,?_⟩
    intro n _
    obtain ⟨t,ht,ht',he⟩:=h n (d+1) s
    have hper:=hw (t-s) (by omega)
    have h₀:=he 0 (by omega)
    have h₁:=he d (by omega)
    simp only [Nat.add_zero] at h₀
    have eq₀: s+(t-s)=t:=by omega
    have eq₁: s+d+(t-s)=t+d:=by omega
    rw [eq₀,eq₁] at hper
    exact h₁.trans (hper.symm.trans h₀.symm)
  refine ⟨3*C,by omega,?_⟩
  intro s t L hne hw
  rcases lt_or_gt_of_ne hne with ht | ht
  · rw [max_eq_right (by omega: s ≤ t),min_eq_left (by omega: s ≤ t)]
    exact hordered s (t-s) L (by omega) (by rwa [show s+(t-s)=t by omega])
  · rw [max_eq_left (by omega: t ≤ s),min_eq_right (by omega: t ≤ s)]
    exact hordered t (s-t) L (by omega) (by
      rw [show t+(s-t)=s by omega]; exact p6E hw)
lemma p9g (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u) (ha: ¬ p0 u) :
    ∃ K: ℕ,0 < K ∧ p4e u K :=
  p8m u ha (p9f σ u hp hf)
lemma p8l (F G: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (hg: p6 G u) (i L: ℕ)
    (hi: u i=u 0) (hF: L ≤ (F (u 0)).length) (hG: L ≤ (G (u 0)).length) :
    pc u u (p4 F u i) (p4 G u i) L:=by
  have h₀:=p0X F u hf i 0 L hi (by rwa [hi])
  have h₁:=p0X G u hg i 0 L hi (by rwa [hi])
  rw [p0B] at h₀ h₁
  exact p2M h₀ (p6E h₁)
lemma apw_boundary_close (F G: Bool → List Bool) (u: ℕ → Bool) (D i: ℕ)
    (h: ∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D) :
    p4 F u i ≤ p4 G u i+D*i ∧
    p4 G u i ≤ p4 F u i+D*i:=by
  induction i with
  | zero=>simp [p0B]
  | succ i ih =>
    rw [px,px,Nat.mul_succ]
    have hh:=h (u i)
    omega
lemma apw_boundary_distance_bound (F G: Bool → List Bool) (u: ℕ → Bool) (D i: ℕ)
    (h: ∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D) :
    max (p4 F u i) (p4 G u i)-
      min (p4 F u i) (p4 G u i) ≤ D*i:=by
  obtain ⟨h₀,h₁⟩:=apw_boundary_close F G u D i h
  rcases le_total (p4 F u i) (p4 G u i) with hh | hh
  · rw [max_eq_right hh,min_eq_left hh]; omega
  · rw [max_eq_left hh,min_eq_right hh]; omega
lemma apw_close_initial_cut (u: ℕ → Bool) (K H T D: ℕ) (hs: p4e u K)
    (F G: Bool → List Bool) (hf: p6 F u) (hg: p6 G u)
    (hminF: T ≤ (F (u 0)).length) (hminG: T ≤ (G (u 0)).length)
    (hclose: ∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D)
    (hsmall: K*D*H < T) (i: ℕ) (hi: i ≤ H) (he: u i=u 0) :
    p4 F u i=p4 G u i:=by
  by_contra hn
  have hsep:=hs _ _ T hn (p8l F G u hf hg i T he hminF hminG)
  have hb:=apw_boundary_distance_bound F G u D i hclose
  have hh:=Nat.mul_le_mul_left K (hb.trans (Nat.mul_le_mul_left D hi))
  rw [← Nat.mul_assoc] at hh
  omega
lemma p6P (F: Bool → List Bool) (u: ℕ → Bool) (c: Bool)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n=c) (h0: u 0=c) (j: ℕ) :
    p4 F u (p7 u c h (j+1)) =
      p4 F u (p7 u c h j)+(F c).length+pC u c h j*(F (!c)).length:=by
  have hr:=p7t F u (!c) (p7 u c h j+1)
    (pC u c h j) (fun i hi=>p23 u c h j i hi)
  rw [← py u c h j,px,
    pG u c h h0 j] at hr
  exact hr
lemma apw_distinct_return_gaps (u: ℕ → Bool) (c: Bool) (ha: ¬ p0 u)
    (h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n=c) (h0: u 0=c) :
    ∃ i j,pC u c h i ≠ pC u c h j:=by
  by_contra hn
  push_neg at hn
  exact ha (p2L u c h h0 (pC u c h 0) (fun j=>hn j 0))
lemma apw_gap_equations_lengths (a b c d p q: ℕ) (hne: p ≠ q)
    (h₀: a+p*b=c+p*d) (h₁: a+q*b=c+q*d): a=c ∧ b=d:=by
  have e₀: (a:ℤ)+(p:ℤ)*b=(c:ℤ)+(p:ℤ)*d:=by exact_mod_cast h₀
  have e₁: (a:ℤ)+(q:ℤ)*b=(c:ℤ)+(q:ℤ)*d:=by exact_mod_cast h₁
  have hz: ((p:ℤ)-q)*((b:ℤ)-d)=0:=by nlinarith only [e₀,e₁]
  have hne': (p:ℤ)-q ≠ 0:=by omega
  have he:=(mul_eq_zero.mp hz).resolve_left hne'
  have hbd: b=d:=by omega
  subst d
  exact ⟨by omega,rfl⟩
lemma p86 (F G: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (h: ∀ a,(F a).length=(G a).length): F=G:=by
  funext a
  obtain ⟨i,_,hi⟩:=pP u ha a 0
  have hb: p4 F u i=p4 G u i:=by
    simp only [p6B,h]
  have hF:=p1q F u hf i
  have hG:=p1q G u hg i
  rw [hi,hb,h] at hF
  rw [hi] at hG
  exact hF.trans hG.symm
theorem p9j (u: ℕ → Bool) (ha: ¬ p0 u)
    (K: ℕ) (hK: 0 < K) (hs: p4e u K) :
    ∃ R: ℕ,0 < R ∧ ∀ (F G: Bool → List Bool) (T D: ℕ),
      p6 F u → p6 G u →
      (∀ a,T ≤ (F a).length ∧ T ≤ (G a).length) →
      (∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D) →
      R*D < T → F=G:=by
  let c:=u 0
  let h: ∀ N: ℕ,∃ n: ℕ,N ≤ n ∧ u n=c:=pP u ha c
  obtain ⟨i,j,hij⟩:=apw_distinct_return_gaps u c ha h rfl
  let H:=p7 u c h (i+1)+p7 u c h (j+1)+1
  refine ⟨K*H,by dsimp [H]; positivity,?_⟩
  intro F G T D hf hg hmin hclose hsmall
  have hsmall': K*D*H < T:=by
    calc K*D*H = K*H*D:=by ring
         _ < T:=hsmall
  have hcuts: ∀ r: ℕ,p7 u c h r ≤ H →
      p4 F u (p7 u c h r)=p4 G u (p7 u c h r):=by
    intro r hr
    exact apw_close_initial_cut u K H T D hs F G hf hg (hmin c).1 (hmin c).2 hclose hsmall' _ hr
      (pG u c h rfl r)
  have hi:=p1p u c h i
  have hj:=p1p u c h j
  have heq: ∀ r: ℕ,p7 u c h (r+1) ≤ H →
      (F c).length+pC u c h r*(F (!c)).length =
        (G c).length+pC u c h r*(G (!c)).length:=by
    intro r hr
    have hlt:=p1p u c h r
    have h₀:=hcuts r (by omega)
    have h₁:=hcuts (r+1) hr
    rw [p6P F u c h rfl r,p6P G u c h rfl r,h₀] at h₁
    omega
  obtain ⟨h₀,h₁⟩:=apw_gap_equations_lengths _ _ _ _ _ _ hij
    (heq i (by dsimp [H]; omega)) (heq j (by dsimp [H]; omega))
  apply p86 F G u hf hg ha
  intro a
  have hc: ∀ b: Bool,b ≠ !b:=by decide
  rcases p8t c (!c) a (hc c) with he | he
  · rw [he]; exact h₀
  · rw [he]; exact h₁
lemma p5v (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u) (ha: ¬ p0 u) :
    ∃ R: ℕ,0 < R ∧ ∀ (F G: Bool → List Bool) (T D: ℕ),
      p6 F u → p6 G u →
      (∀ a,T ≤ (F a).length ∧ T ≤ (G a).length) →
      (∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D) →
      R*D < T → F=G:=by
  obtain ⟨K,hK,hs⟩:=p9g σ u hp hf ha
  exact p9j u ha K hK hs
lemma apw_bin_bound (x B T C: ℕ) (hT: 0 < T) (hx: x ≤ C*T) :
    x*B/T ≤ C*B:=by
  by_contra hn
  have hh:=Nat.mul_le_mul_right B hx
  have he: C*T*B=C*B*T:=by ring
  rw [he] at hh
  have hq: C*B+1 ≤ x*B/T:=by omega
  have hm:=Nat.mul_le_mul_left T hq
  have hr:=Nat.mod_add_div (x*B) T
  have he₁: T*(C*B+1)=C*B*T+T:=by ring
  rw [he₁] at hm
  omega
lemma apw_same_bin_close (x y B T: ℕ) (hB: 0 < B) (hT: 0 < T)
    (h: x*B/T=y*B/T): B*(max x y-min x y)<T:=by
  have hx:=Nat.mod_add_div (x*B) T
  have hy:=Nat.mod_add_div (y*B) T
  have hmx:=Nat.mod_lt (x*B) hT
  have hmy:=Nat.mod_lt (y*B) hT
  rw [h] at hx
  rcases le_total x y with he | he
  · rw [max_eq_right he,min_eq_left he]
    have hh: B*(y-x)=y*B-x*B:=by rw [Nat.mul_sub_left_distrib,Nat.mul_comm B y,Nat.mul_comm B x]
    rw [hh]; omega
  · rw [max_eq_left he,min_eq_right he]
    have hh: B*(x-y)=x*B-y*B:=by rw [Nat.mul_sub_left_distrib,Nat.mul_comm B x,Nat.mul_comm B y]
    rw [hh]; omega
lemma apw_two_bins_rigidity (u: ℕ → Bool) (R: ℕ) (hR: 0 < R)
    (hr: ∀ (F G: Bool → List Bool) (T D: ℕ),
      p6 F u → p6 G u →
      (∀ a,T ≤ (F a).length ∧ T ≤ (G a).length) →
      (∀ a,(F a).length ≤ (G a).length+D ∧ (G a).length ≤ (F a).length+D) →
      R*D < T → F=G)
    (F G: Bool → List Bool) (T: ℕ) (hT: 0 < T)
    (hf: p6 F u) (hg: p6 G u)
    (hmin: ∀ a,T ≤ (F a).length ∧ T ≤ (G a).length)
    (he: ∀ a,(F a).length*R/T=(G a).length*R/T): F=G:=by
  let d: Bool → ℕ:=fun a=>max (F a).length (G a).length-min (F a).length (G a).length
  let D:=max (d false) (d true)
  have hd: ∀ a,R*d a<T:=fun a=>apw_same_bin_close _ _ _ _ hR hT (he a)
  have hsmall: R*D<T:=by
    rcases le_total (d false) (d true) with h | h
    · simpa only [D,max_eq_right h] using hd true
    · simpa only [D,max_eq_left h] using hd false
  apply hr F G T D hf hg hmin _ hsmall
  intro a
  have hb: d a ≤ D:=by cases a; exact le_max_left _ _; exact le_max_right _ _
  dsimp [d] at hb
  rcases le_total (F a).length (G a).length with h | h
  · rw [max_eq_right h,min_eq_left h] at hb; omega
  · rw [max_eq_left h,min_eq_right h] at hb; omega
theorem p8G (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u) (ha: ¬ p0 u)
    (C: ℕ): ∃ P: ℕ,∀ (T n: ℕ) (F: Fin n → Bool → List Bool),
      0 < T → Function.Injective F → (∀ i,p6 (F i) u) →
      (∀ i a,T ≤ (F i a).length ∧ (F i a).length ≤ C*T) → n ≤ P:=by
  obtain ⟨R,hR,hr⟩:=p5v σ u hp hf ha
  refine ⟨(C*R+1)^2,?_⟩
  intro T n F hT hinj hfix hlen
  let f: Fin n → Fin (C*R+1) × Fin (C*R+1):=fun i =>
    (⟨(F i false).length*R/T,by have hh:=apw_bin_bound _ R T C hT (hlen i false).2; omega⟩,
     ⟨(F i true).length*R/T,by have hh:=apw_bin_bound _ R T C hT (hlen i true).2; omega⟩)
  have hfinj: Function.Injective f:=by
    intro i j he
    apply hinj
    apply apw_two_bins_rigidity u R hR hr (F i) (F j) T hT (hfix i) (hfix j)
    · intro a; exact ⟨(hlen i a).1,(hlen j a).1⟩
    · intro a
      cases a
      · exact congrArg (fun x: Fin (C*R+1) × Fin (C*R+1)=>x.1.val) he
      · exact congrArg (fun x: Fin (C*R+1) × Fin (C*R+1)=>x.2.val) he
  have hh:=Fintype.card_le_of_injective f hfinj
  simpa only [Fintype.card_fin,Fintype.card_prod,pow_two] using hh
lemma apw_fixed_comp (F G: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (hg: p6 G u) :
    p6 (fun a=>pg F (G a)) u:=by
  intro n
  rw [← wordSubst_comp,hg n]
  exact hf _
lemma apw_comp_inc (F G: Bool → List Bool) (i j: Bool) :
    pe (fun a=>pg F (G a)) i j =
      pe F i false*pe G false j+pe F i true*pe G true j:=by
  unfold pe
  rw [p2N]
  push_cast
  ring
lemma apw_positive_matrix_spectrum (a b c d: ℝ)
    (ha: 1 ≤ a) (hb: 1 ≤ b) (hc: 1 ≤ c) (hd: 1 ≤ d) :
    ∃ ρ lam μ: ℝ,0 < ρ ∧ ρ < 1 ∧ 1 < lam ∧ |μ| < lam ∧
      lam+μ=a+d ∧ lam*μ=a*d-b*c ∧
      (-ρ)*a+(1-ρ)*c=μ*(-ρ) ∧ (-ρ)*b+(1-ρ)*d=μ*(1-ρ) ∧
      a*(1-ρ)+b*ρ=lam*(1-ρ) ∧ c*(1-ρ)+d*ρ=lam*ρ:=by
  let D: ℝ:=(a-d)^2+4*b*c
  have hbc: 1 ≤ b*c:=by
    have h:=mul_le_mul hb hc (by linarith) (by linarith)
    linarith
  have hD: 4 ≤ D:=by dsimp [D]; nlinarith [sq_nonneg (a-d)]
  let s:=Real.sqrt D
  have hs₀: 0 ≤ s:=Real.sqrt_nonneg _
  have hs₂: s^2=D:=Real.sq_sqrt (by linarith)
  have hs: 0 < s:=by
    by_contra hn
    have hz: s=0:=by linarith
    rw [hz] at hs₂
    norm_num at hs₂
    linarith
  have hsad: |a-d| < s:=by
    have hh: (|a-d|)^2 < s^2:=by
      rw [sq_abs,hs₂]
      dsimp [D]
      nlinarith only [hbc]
    by_contra hn
    have hh':=mul_nonneg (show 0 ≤ |a-d|-s by linarith) (show 0 ≤ |a-d|+s by positivity)
    nlinarith only [hh,hh']
  let lam: ℝ:=(a+d+s)/2
  let μ: ℝ:=(a+d-s)/2
  have hlam: 1 < lam:=by dsimp [lam]; linarith
  have hdom: |μ| < lam:=by
    apply abs_lt.mpr
    constructor <;> dsimp [lam,μ] <;> linarith
  have hsum: lam+μ=a+d:=by dsimp [lam,μ]; ring
  have hprod: lam*μ=a*d-b*c:=by
    dsimp [lam,μ]
    dsimp [D] at hs₂
    nlinarith only [hs₂]
  have hchar: (a-μ)*(d-μ)=b*c:=by
    have hh: lam=a+d-μ:=by linarith
    rw [hh] at hprod
    nlinarith only [hprod]
  have ham: 0 < a-μ:=by
    dsimp [μ]
    have hh':=le_abs_self (d-a)
    rw [abs_sub_comm] at hh'
    linarith
  let t:=a+c-μ
  have ht: 0 < t:=by dsimp [t]; linarith
  have hct: c < t:=by dsimp [t]; linarith
  let ρ:=c/t
  have hρ₀: 0 < ρ:=div_pos (by linarith) ht
  have hρ₁: ρ < 1:=(div_lt_one ht).mpr hct
  have hF: (-ρ)*a+(1-ρ)*c=μ*(-ρ):=by
    dsimp [ρ]
    field_simp [ne_of_gt ht]
    dsimp [t] <;> ring
  have hT: (-ρ)*b+(1-ρ)*d=μ*(1-ρ):=by
    dsimp [ρ]
    field_simp [ne_of_gt ht]
    dsimp [t] <;> nlinarith only [hchar]
  refine ⟨ρ,lam,μ,hρ₀,hρ₁,hlam,hdom,hsum,hprod,hF,hT,?_,?_⟩
  · have hh:=congrArg (fun x: ℝ=>x*(1-ρ)) hsum
    nlinarith only [hT,hh]
  · have hh:=congrArg (fun x: ℝ=>x*ρ) hsum
    nlinarith only [hF,hh]
def pS (σ: Bool → List Bool) (ρ lam μ: ℝ): Prop :=
  0 < ρ ∧ ρ < 1 ∧ 1 < lam ∧ |μ| < lam ∧
  lam+μ=(p12 σ:ℝ) ∧ lam*μ=(pw σ:ℝ) ∧
  (∀ a,ph ρ (σ a)=μ*ph ρ [a]) ∧
  (∀ i: Bool,(pe σ i false:ℝ)*(1-ρ)+(pe σ i true:ℝ)*ρ =
    lam*(if i then ρ else 1-ρ))
lemma p1R (σ: Bool → List Bool) (hp: pb σ) :
    ∃ ρ lam μ,pS σ ρ lam μ:=by
  obtain ⟨ρ,lam,μ,hρ,hρ',hlam,hμ,hs,hp',hf,ht,hv₀,hv₁⟩ :=
    apw_positive_matrix_spectrum _ _ _ _ (p0V σ hp false false)
      (p0V σ hp false true) (p0V σ hp true false)
      (p0V σ hp true true)
  refine ⟨ρ,lam,μ,hρ,hρ',hlam,hμ,?_,?_,?_,?_⟩
  · simpa [p12] using hs
  · simpa [pw] using hp'
  · intro a
    rw [p3S ρ (σ a),p1u]
    cases a
    · simpa [pe] using hf
    · simpa [pe] using ht
  · intro i
    cases i
    · simpa using hv₀
    · simpa using hv₁
def pV (σ: Bool → List Bool) (ρ lam: ℝ): Prop :=
  ∀ i: Bool,(pe σ i false:ℝ)*(1-ρ)+(pe σ i true:ℝ)*ρ =
    lam*(if i then ρ else 1-ρ)
lemma apwExpansion_comp (F G: Bool → List Bool) (ρ lam eta: ℝ)
    (hF: pV F ρ lam) (hG: pV G ρ eta) :
    pV (fun a=>pg F (G a)) ρ (lam*eta):=by
  intro i
  simp only [apw_comp_inc,Int.cast_add,Int.cast_mul]
  have h₀:=hG false
  have h₁:=hG true
  change (pe G false false:ℝ)*(1-ρ)+(pe G false true:ℝ)*ρ=eta*(1-ρ) at h₀
  change (pe G true false:ℝ)*(1-ρ)+(pe G true true:ℝ)*ρ=eta*ρ at h₁
  calc
    _ = (pe F i false:ℝ)*((pe G false false:ℝ)*(1-ρ)+(pe G false true:ℝ)*ρ) +
        (pe F i true:ℝ)*((pe G true false:ℝ)*(1-ρ)+(pe G true true:ℝ)*ρ):=by ring
    _ = eta*((pe F i false:ℝ)*(1-ρ)+(pe F i true:ℝ)*ρ):=by rw [h₀,h₁]; ring
    _ = _:=by rw [hF i]; ring
lemma p0U (σ: Bool → List Bool) (ρ lam: ℝ)
    (h: pV σ ρ lam) (k: ℕ): pV (p3 σ k) ρ (lam^k):=by
  induction k with
  | zero=>intro i; cases i <;> simp [pe,p3,pR]
  | succ k ih =>
    have he: p3 σ (k+1)=fun a=>pg (p3 σ k) (σ a) :=
      funext (p0L σ k)
    rw [he,pow_succ]
    exact apwExpansion_comp _ _ ρ _ _ ih h
lemma p1B (σ: Bool → List Bool) (a: Bool) :
    (pe σ false a:ℝ)+(pe σ true a:ℝ)=((σ a).length:ℝ):=by
  unfold pe
  push_cast
  exact_mod_cast pM (σ a)
lemma p0C (σ: Bool → List Bool) (ρ lam: ℝ)
    (h: pV σ ρ lam) :
    ((σ false).length:ℝ)*(1-ρ)+((σ true).length:ℝ)*ρ=lam:=by
  have h₀:=h false
  have h₁:=h true
  simp at h₀ h₁
  rw [← p1B σ false,← p1B σ true]
  nlinarith only [h₀,h₁]
lemma p52 (σ: Bool → List Bool) (ρ lam: ℝ)
    (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (h: pV σ ρ lam) (M: ℝ)
    (hM: ∀ a,((σ a).length:ℝ) ≤ M): lam ≤ M:=by
  have hh:=p0C σ ρ lam h
  have h₀:=mul_le_mul_of_nonneg_right (hM false) (show 0 ≤ 1-ρ by linarith)
  have h₁:=mul_le_mul_of_nonneg_right (hM true) hρ
  linarith
lemma p9D (σ: Bool → List Bool) (hp: pb σ)
    (ρ lam: ℝ) (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (h: pV σ ρ lam)
    (k: ℕ) (a: Bool): lam^k ≤ ((p00 σ 1+1:ℕ):ℝ)*((p3 σ k a).length:ℝ):=by
  have hh:=p52 _ ρ _ hρ hρ' (p0U σ ρ lam h k)
    (p00 σ k:ℝ) (fun b=>by exact_mod_cast p48 σ k b)
  have hc:=(p6K σ hp k).trans
    (Nat.mul_le_mul_left (p00 σ 1+1) (apwMinLen_le σ k a))
  exact hh.trans (by exact_mod_cast hc)
lemma p9B (σ: Bool → List Bool) (ρ μ: ℝ)
    (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1)
    (he: ∀ a,ph ρ (σ a)=μ*ph ρ [a]) (k: ℕ) (a: Bool) :
    |ph ρ (p3 σ k a)| ≤ |μ|^k:=by
  unfold p3
  rw [p3l σ ρ μ he,abs_mul,abs_pow]
  have hh:=mul_le_mul_of_nonneg_left (p6J ρ hρ hρ' a)
    (show 0 ≤ |μ|^k by positivity)
  simpa using hh
lemma p6Z (σ: Bool → List Bool) (hp: pb σ)
    (ρ lam μ: ℝ) (hd: pS σ ρ lam μ) (ε: ℝ) (hε: 0 < ε) :
    ∃ k: ℕ,∀ a,|ph ρ (p3 σ k a)| ≤ ε*((p3 σ k a).length:ℝ):=by
  obtain ⟨hρ,hρ',hlam,hμ,_,_,he,hv⟩:=hd
  let C: ℝ:=(p00 σ 1+1:ℕ)
  have hC: 0 < C:=by dsimp [C]; positivity
  have hr₀: 0 ≤ |μ|/lam:=div_nonneg (abs_nonneg _) (by linarith)
  have hr₁: |μ|/lam < 1:=(div_lt_one (by linarith)).mpr hμ
  have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  obtain ⟨k,hk⟩:=(Metric.tendsto_atTop.mp ht) (ε/C) (div_pos hε hC)
  have hsmall:=hk k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg hr₀ _),div_pow] at hsmall
  have hlamp: 0 < lam^k:=pow_pos (by linarith) _
  have hm:=(div_lt_iff₀ hlamp).mp hsmall
  have hm':=mul_lt_mul_of_pos_right hm hC
  have hc: (ε/C)*lam^k*C=ε*lam^k:=by field_simp [ne_of_gt hC] <;> ring
  rw [hc] at hm'
  refine ⟨k,?_⟩
  intro a
  have hlen:=p9D σ hp ρ lam (le_of_lt hρ) (le_of_lt hρ') hv k a
  change lam^k ≤ C*((p3 σ k a).length:ℝ) at hlen
  have hlen':=mul_le_mul_of_nonneg_left hlen (le_of_lt hε)
  have hdisc:=p9B σ ρ μ (le_of_lt hρ) (le_of_lt hρ') he k a
  apply hdisc.trans
  have hmul: |μ|^k*C ≤ (ε*((p3 σ k a).length:ℝ))*C:=by
    calc
      _ ≤ ε*lam^k:=le_of_lt hm'
      _ ≤ ε*(C*((p3 σ k a).length:ℝ)):=hlen'
      _ = _:=by ring
  by_contra hn
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hC)
lemma apwDiscrep_subst_relative (σ: Bool → List Bool) (ρ ε: ℝ)
    (h: ∀ a,|ph ρ (σ a)| ≤ ε*((σ a).length:ℝ)) (w: List Bool) :
    |ph ρ (pg σ w)| ≤ ε*((pg σ w).length:ℝ):=by
  induction w with
  | nil=>simp [p0w,ph]
  | cons a w ih =>
    rw [pJ,p1P,List.length_append,Nat.cast_add]
    calc
      _ ≤ |ph ρ (σ a)|+|ph ρ (pg σ w)|:=abs_add_le _ _
      _ ≤ ε*((σ a).length:ℝ)+ε*((pg σ w).length:ℝ):=add_le_add (h a) ih
      _ = _:=by ring
lemma apwDiscrep_ray_relative (σ: Bool → List Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a≠[]) (hf: p6 σ u) (ρ ε: ℝ)
    (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (hε: 0 ≤ ε)
    (h: ∀ a,|ph ρ (σ a)| ≤ ε*((σ a).length:ℝ))
    (M: ℕ) (hM: ∀ a,(σ a).length ≤ M) (n: ℕ) :
    |ph ρ (pd u n)| ≤ ε*(n:ℝ)+(M:ℝ):=by
  obtain ⟨j,hj,hj'⟩:=p09 σ u hσ n
  let r:=n-p4 σ u j
  have hn: n=p4 σ u j+r:=by dsimp [r]; omega
  have hr: r ≤ M:=by
    rw [px] at hj'
    have hh:=hM (u j)
    dsimp [r]; omega
  have hc:=apwDiscrep_subst_relative σ ρ ε h (pd u j)
  have hb: pg σ (pd u j)=pd u (p4 σ u j):=hf j
  rw [hb,pH] at hc
  have ht:=p6I ρ hρ hρ' (pd (fun i=>u (p4 σ u j+i)) r)
  rw [pH] at ht
  conv_lhs=>rw [hn,p1K,p1P]
  have hjR: (p4 σ u j:ℝ) ≤ (n:ℝ):=by exact_mod_cast hj
  have hrR: (r:ℝ) ≤ (M:ℝ):=by exact_mod_cast hr
  calc
    _ ≤ |ph ρ (pd u (p4 σ u j))|+
      |ph ρ (pd (fun i=>u (p4 σ u j+i)) r)|:=abs_add_le _ _
    _ ≤ ε*(p4 σ u j:ℝ)+(r:ℝ):=add_le_add hc ht
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left hjR hε) hrR
def p4X (u: ℕ → Bool) (ρ: ℝ): Prop :=
  ∀ ε: ℝ,0 < ε → ∃ N: ℕ,∀ n: ℕ,N ≤ n →
    |ph ρ (pd u n)| ≤ ε*(n:ℝ)
lemma p0H (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u) (ρ lam μ: ℝ)
    (hd: pS σ ρ lam μ): p4X u ρ:=by
  intro ε hε
  obtain ⟨k,hk⟩:=p6Z σ hp ρ lam μ hd (ε/2) (by linarith)
  let τ:=p3 σ k
  let M:=p00 σ k
  obtain ⟨N,hN⟩:=exists_nat_gt ((M:ℝ)/(ε/2))
  refine ⟨N,?_⟩
  intro n hn
  have hh:=apwDiscrep_ray_relative τ u (p0b σ (ps σ hp) k)
    (pz σ u hf k) ρ (ε/2) (le_of_lt hd.1) (le_of_lt hd.2.1)
    (by linarith) hk M (p48 σ k) n
  have hnn: (N:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
  have hm:=(div_lt_iff₀ (show 0 < ε/2 by linarith)).mp (hN.trans_le hnn)
  linarith
lemma p37 (u: ℕ → Bool) (ρ η: ℝ)
    (hρ: p4X u ρ) (hη: p4X u η): ρ=η:=by
  by_contra hn
  let ε:= |ρ-η|/4
  have hε: 0 < ε:=by dsimp [ε]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨N,hN⟩:=hρ ε hε
  obtain ⟨M,hM⟩:=hη ε hε
  let n:=max N M+1
  have hn': 0 < (n:ℝ):=by dsimp [n]; positivity
  have h₀:=hN n (by dsimp [n]; omega)
  have h₁:=hM n (by dsimp [n]; omega)
  have h:=abs_sub_le (ph η (pd u n)) 0 (ph ρ (pd u n))
  rw [sub_zero,zero_sub,abs_neg] at h
  have he: ph η (pd u n)-ph ρ (pd u n)=(ρ-η)*(n:ℝ):=by
    simp only [ph,pH]; ring
  rw [he,abs_mul,abs_of_pos hn'] at h
  have hh: |ρ-η| * (n:ℝ) ≤ (2*ε)*(n:ℝ):=by linarith
  have hh': |ρ-η| ≤ 2*ε:=by
    by_contra hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hn')
  dsimp [ε] at hh'
  linarith [abs_pos.mpr (sub_ne_zero.mpr hn)]
lemma p5h (u: ℕ → Bool) (n: ℕ) :
    pd (fun i=> !(u i)) n=(pd u n).map (fun b=> !b):=by
  induction n with
  | zero=>simp [pd]
  | succ n ih=>rw [p1I,p1I,List.map_append,ih]; rfl
lemma apw_count_not_map (w: List Bool) (a: Bool) :
    (w.map (fun b=> !b)).count a=w.count (!a):=by
  induction w with
  | nil=>simp
  | cons b w ih=>cases a <;> cases b <;> simp_all [List.count_cons]
lemma apwDiscrep_not_map (ρ: ℝ) (w: List Bool) :
    ph (1-ρ) (w.map (fun b=> !b))= -ph ρ w:=by
  have hs: (w.count false:ℝ)+(w.count true:ℝ)=(w.length:ℝ):=by exact_mod_cast pM w
  simp only [ph,apw_count_not_map,Bool.not_true,List.length_map]
  nlinarith only [hs]
lemma apwRayFrequency_complement (u: ℕ → Bool) (ρ: ℝ) (h: p4X u ρ) :
    p4X (fun i=> !(u i)) (1-ρ):=by
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [p5h,apwDiscrep_not_map,abs_neg]
  exact hN n hn
lemma p5X (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb σ) (hf: p6 σ u)
    (hg: p6 σ (fun i=> !(u i))) :
    pe σ false false+pe σ false true=pe σ true false+pe σ true true:=by
  obtain ⟨ρ,lam,μ,hd⟩:=p1R σ hp
  have h₀:=p0H σ u hp hf ρ lam μ hd
  have h₁:=p0H σ (fun i=> !(u i)) hp hg ρ lam μ hd
  have he:=p37 _ ρ (1-ρ) h₁ (apwRayFrequency_complement u ρ h₀)
  obtain ⟨_,_,_,_,_,_,_,hv⟩:=hd
  have hF:=hv false
  have hT:=hv true
  simp at hF hT
  have hr: ρ=1/2:=by linarith
  rw [hr] at hF hT
  have hh: (pe σ false false:ℝ)+(pe σ false true:ℝ)=
      (pe σ true false:ℝ)+(pe σ true true:ℝ):=by linarith
  exact_mod_cast hh
def p0E (σ: Bool → List Bool) (a: Bool): List Bool:=(σ a).reverse
lemma p4E (σ: Bool → List Bool) (a: Bool) :
    (p0E σ a).length=(σ a).length:=by simp [p0E]
lemma apwReverseSubst_inc (σ: Bool → List Bool) (i j: Bool) :
    pe (p0E σ) i j=pe σ i j:=by simp [pe,p0E]
lemma apwReverseSubst_positive (σ: Bool → List Bool) (hp: pb σ) :
    pb (p0E σ):=by
  intro a b
  simpa [p0E] using hp a b
lemma apwReverseSubst_boundary (σ: Bool → List Bool) (u: ℕ → Bool) (n: ℕ) :
    p4 (p0E σ) u n=p4 σ u n:=by
  simp only [p6B,p4E]
lemma p3C (σ: Bool → List Bool) (u: ℕ → Bool)
    (h: ∀ n j: ℕ,(hj: j < (σ (u n)).length) →
      u (p4 σ u n+j)=(σ (u n))[j]): p6 σ u:=by
  intro n
  induction n with
  | zero=>simp [pd,p0w]
  | succ n ih =>
    have he: pg σ (pd u (n+1))=pg σ (pd u n)++σ (u n):=by
      simp [p1I,p1L,pJ,p0w]
    change pg σ (pd u (n+1))=pd u (p4 σ u (n+1))
    change pg σ (pd u n)=pd u (p4 σ u n) at ih
    rw [he,px,p1K,ih]
    apply congrArg (fun w: List Bool=>pd u (p4 σ u n) ++ w)
    apply p2f
    intro i hi
    exact (h n i hi).symm
lemma p6O (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (x: ℤ → Bool) (hf: pa σ hσ x=x) :
    p6 (p0E σ) (p0Z x):=by
  apply p3C
  intro n j hj
  have hj': j < (σ (p0Z x n)).length:=by simpa only [p4E] using hj
  let L:=(σ (p0Z x n)).length
  let r:=L-1-j
  have hr: r < (σ (x (-((n+1:ℕ):ℤ)))).length:=by
    have he: x (-((n+1:ℕ):ℤ))=p0Z x n:=by unfold p0Z; congr 1 <;> push_cast <;> ring
    rw [he]; dsimp [r,L]; omega
  have he: x (-((n+1:ℕ):ℤ))=p0Z x n:=by unfold p0Z; congr 1 <;> push_cast <;> ring
  have hh: -(p4 σ (p0Z x) (n+1):ℤ)+(r:ℤ)=
      -((p4 σ (p0Z x) n+j:ℕ):ℤ)-1:=by
    rw [px]
    dsimp [r,L]
    push_cast
    omega
  have hw':=p0A σ hσ x (-((n+1:ℕ):ℤ)) r hr
  rw [hf,p3r,hh] at hw'
  rw [apwReverseSubst_boundary]
  have hjrev: j < ((σ (p0Z x n)).reverse).length:=by
    simpa only [List.length_reverse] using hj'
  change x (-((p4 σ (p0Z x) n+j:ℕ):ℤ)-1)=((σ (p0Z x n)).reverse)[j]'hjrev
  rw [List.getElem_reverse]
  simpa only [he,r,L,Nat.sub_sub,Nat.add_comm] using hw'
lemma apwLegal_leftRay_aperiodic (u: ℕ → Bool) (x: ℤ → Bool)
    (hu: p5 u) (ha: ¬ p0 u) (hx: pl u x) :
    ¬ p0 (p0Z x):=by
  rintro ⟨N,p,hp,h⟩
  apply p2d hu ha hx p hp (-(N:ℤ)-1-(p:ℤ))
  intro i hi
  let n:=(-i-1-(p:ℤ)).toNat
  have hn: N ≤ n:=by dsimp [n]; omega
  have hh:=h n hn
  unfold p0Z at hh
  have h₀: -((n+p:ℕ):ℤ)-1=i:=by dsimp [n]; omega
  have h₁: -(n:ℤ)-1=i+(p:ℤ):=by dsimp [n]; omega
  rw [h₀,h₁] at hh
  exact hh.symm
lemma p3n (σ: Bool → List Bool) (hp: pb σ): pr σ:=by
  refine ⟨1,?_⟩
  intro a b
  simpa only [iter_one] using hp a b
lemma apwPositive_square (σ: Bool → List Bool) (hp: pb σ) :
    pb (p3 σ 2):=by
  intro a b
  have h1: p3 σ 1=σ:=funext (p07 σ)
  rw [show (2:ℕ)=1+1 by decide,p0L,h1]
  exact List.mem_flatMap.mpr ⟨a,hp a a,hp a b⟩
lemma p55 (σ: Bool → List Bool) (p: ℕ)
    (hp: pb (p3 σ p)): 0 < p:=by
  by_contra hn
  have he: p=0:=by omega
  have hh:=hp false true
  rw [he] at hh
  simp [p3,pR] at hh
lemma p7e (σ: Bool → List Bool) (hp: pb σ)
    (hs: pe σ false false+pe σ false true=pe σ true false+pe σ true true)
    (hd: pw σ=0): ∀ a,pe σ false a=pe σ true a:=by
  have hpos: 0 < pe σ false false+pe σ false true:=by
    have h₀: 0 < (σ false).count false:=List.count_pos_iff.mpr (hp false false)
    have h₁: 0 < (σ true).count false:=List.count_pos_iff.mpr (hp true false)
    unfold pe
    omega
  have hdet:=hd
  unfold pw at hdet
  have hh: (pe σ false false-pe σ true false)*
      (pe σ false false+pe σ false true)=0:=by
    have h:=congrArg (fun t: ℤ=>pe σ false false*t) hs
    nlinarith only [h,hdet]
  have he:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt hpos))
  intro a
  cases a
  · exact he
  · omega
lemma apwEqualRows_even_lengths (σ: Bool → List Bool)
    (h: ∀ a,pe σ false a=pe σ true a) :
    ∀ a,(2:ℤ) ∣ ((σ a).length:ℤ):=by
  intro a
  refine ⟨pe σ true a,?_⟩
  have hs: pe σ false a+pe σ true a=((σ a).length:ℤ):=by
    unfold pe
    exact_mod_cast pM (σ a)
  have he:=h a
  omega
lemma p6d (σ: Bool → List Bool) (k: ℕ) (i j: Bool) :
    pe (p3 (p0E σ) k) i j=pe (p3 σ k) i j:=by
  induction k generalizing i j with
  | zero=>simp [pe,p3,pR]
  | succ k ih=>simp only [p2i,ih,apwReverseSubst_inc]
lemma apwReverseSubst_power_length (σ: Bool → List Bool) (k: ℕ) (a: Bool) :
    (p3 (p0E σ) k a).length=(p3 σ k a).length:=by
  have h:=p1B (p3 (p0E σ) k) a
  rw [p6d,p6d,p1B] at h
  exact_mod_cast h.symm
theorem p3L (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (hs: ∃ a: Bool,a ∈ σ a)
    (hlen: (σ false).length≠(σ true).length)
    (ha: ¬ p0 u) (hn: ¬ p2x σ)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    ∃ η: Bool → List Bool,∃ w: ℕ → Bool,
      pb η ∧ p6 η w ∧ p6 η (fun i=> !(w i)) ∧
      (¬ p0 w) ∧ pw η ≠ 0 ∧
      pe η false false+pe η false true=pe η true false+pe η true true ∧
      ∀ k: ℕ,0 < k → (p3 η k false).length≠(p3 η k true).length:=by
  obtain ⟨x,y,hx,hy,hxy⟩:=p72 σ hσ u hf hp ha hn hr
  obtain ⟨p,hp'⟩:=p0l σ hp
  have hp0:=p55 σ p hp'
  let τ:=p3 σ p
  have hτ:=ps τ hp'
  have hfτ: p6 τ u:=pz σ u hf p
  have hprim:=p3n τ hp'
  let ξ:=p3 τ 2
  let η:=p0E ξ
  let w:=p0Z x
  have hξ: pb ξ:=apwPositive_square τ hp'
  have hη: pb η:=apwReverseSubst_positive ξ hξ
  have hxe:=(p3s τ hτ x).trans
    (p1t τ hτ u hfτ hprim ha hx)
  have hye:=(p3s τ hτ y).trans
    (p1t τ hτ u hfτ hprim ha hy)
  have hw: p6 η w:=p6O ξ _ x hxe
  have hw': p6 η (p0Z y):=p6O ξ _ y hye
  have he: p0Z y=fun i=> !(w i):=by
    funext i
    have hh:=hxy (-(i:ℤ)-1) (by omega)
    change y (-(i:ℤ)-1)= !x (-(i:ℤ)-1)
    rw [hh,Bool.not_not]
  rw [he] at hw'
  have hbal:=p5X η w hη hw hw'
  have hwa:=apwLegal_leftRay_aperiodic u x (pv σ u hp hf) ha hx.1
  have hdet: pw η≠0:=by
    intro hd
    have hev:=apwEqualRows_even_lengths η (p7e η hη hbal hd)
    apply hn
    refine ⟨p*2,by positivity,?_⟩
    intro a
    have hh:=hev a
    change (2:ℤ) ∣ ((p0E (p3 (p3 σ p) 2) a).length:ℤ) at hh
    rwa [p4E,p1n] at hh
  refine ⟨η,w,hη,hw,hw',hwa,hdet,hbal,?_⟩
  intro k hk
  change (p3 (p0E (p3 (p3 σ p) 2)) k false).length≠
    (p3 (p0E (p3 (p3 σ p) 2)) k true).length
  simp only [apwReverseSubst_power_length,p1n]
  exact p3d σ hp hs hlen _ (by positivity)
def pA (F G: Bool → List Bool): Bool → List Bool :=
  fun a=>pg F (G a)
lemma p99 (F G H: Bool → List Bool) :
    pA (pA F G) H = pA F (pA G H):=by
  funext a
  exact (wordSubst_comp G F (H a)).symm
lemma p3M (F: Bool → List Bool) (k l: ℕ) :
    pA (p3 F k) (p3 F l) = p3 F (k+l):=by
  funext a
  unfold pA p3
  rw [p4T,p27 F k]
lemma apwCompose_power_zero_right (F G: Bool → List Bool) :
    pA F (p3 G 0) = F:=by
  funext a
  simp [pA,p3,pR,pJ,p0w]
lemma p4m (F G: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (hg: p6 G u) :
    p6 (pA F G) u:=apw_fixed_comp F G u hf hg
lemma p5V (F G: Bool → List Bool) (ρ lam eta: ℝ)
    (hf: pV F ρ lam) (hg: pV G ρ eta) :
    pV (pA F G) ρ (lam*eta):=apwExpansion_comp F G ρ lam eta hf hg
lemma apwCompose_inc (F G: Bool → List Bool) (i j: Bool) :
    pe (pA F G) i j =
      pe F i false*pe G false j+pe F i true*pe G true j :=
  apw_comp_inc F G i j
lemma p2Y (F G: Bool → List Bool)
    (hp: pb G) (D: ℕ) (hD: ∀ a,(G a).length ≤ D) (a b: Bool) :
    (pA F G a).length ≤ D*(pA F G b).length:=by
  have hc (i j: Bool): (G i).count j ≤ D :=
    (List.count_le_length).trans (hD i)
  have hpos (j: Bool): 1 ≤ (G b).count j:=List.count_pos_iff.mpr (hp b j)
  have he (j: Bool): (G a).count j ≤ D*(G b).count j:=by
    calc
      _ ≤ D:=hc a j
      _ = D*1:=by simp
      _ ≤ _:=Nat.mul_le_mul_left _ (hpos j)
  unfold pA
  rw [p0m,p0m]
  have h₀:=Nat.mul_le_mul_right (F false).length (he false)
  have h₁:=Nat.mul_le_mul_right (F true).length (he true)
  calc
    _ ≤ (D*(G b).count false)*(F false).length+(D*(G b).count true)*(F true).length:=by omega
    _ = _:=by ring
lemma p2P (F G: Bool → List Bool)
    (hf: pb F) (hg: pb G)
    (D: ℕ) (hD: 1 ≤ D) (hF: ∀ a,(F a).length ≤ D) (hG: ∀ a,(G a).length ≤ D)
    (k l: ℕ) (a b: Bool) :
    (pA (p3 F k) (p3 G l) a).length ≤
      D*(pA (p3 F k) (p3 G l) b).length:=by
  cases l with
  | zero =>
    rw [apwCompose_power_zero_right]
    cases k with
    | zero=>simpa [p3,pR] using hD
    | succ k =>
      have he: p3 F (k+1) = pA (p3 F k) F :=
        funext (p0L F k)
      rw [he]
      exact p2Y _ _ hf D hF a b
  | succ l =>
    have he: p3 G (l+1) = pA (p3 G l) G :=
      funext (p0L G l)
    rw [he,← p99]
    exact p2Y _ _ hg D hG a b
lemma p2o (F: Bool → List Bool) (ρ lam: ℝ)
    (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (he: pV F ρ lam)
    (D: ℕ) (hc: ∀ a b,(F a).length ≤ D*(F b).length) (a: Bool) :
    ((F a).length:ℝ) ≤ (D:ℝ)*lam ∧ lam ≤ (D:ℝ)*((F a).length:ℝ):=by
  have h (b: Bool): ((F a).length:ℝ) ≤ (D:ℝ)*((F b).length:ℝ):=by exact_mod_cast hc a b
  have hh:=p0C F ρ lam he
  have h₀:=mul_le_mul_of_nonneg_right (h false) (show 0 ≤ 1-ρ by linarith)
  have h₁:=mul_le_mul_of_nonneg_right (h true) hρ
  constructor
  · have he':=congrArg (fun z: ℝ=>(D:ℝ)*z) hh
    nlinarith only [h₀,h₁,he']
  · apply p52 F ρ lam hρ hρ' he
    intro b
    exact_mod_cast hc b a
theorem p2s (σ: Bool → List Bool) (u: ℕ → Bool)
    (hp: pr σ) (hf: p6 σ u) (ha: ¬ p0 u)
    (ρ: ℝ) (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (D B: ℕ) :
    ∃ P: ℕ,∀ (n: ℕ) (F: Fin n → Bool → List Bool) (E: Fin n → ℝ) (S: ℝ),
      0 < S → Function.Injective F → (∀ i,p6 (F i) u) →
      (∀ i,pV (F i) ρ (E i)) →
      (∀ i,S ≤ E i ∧ E i ≤ (B:ℝ)*S) →
      (∀ i a b,(F i a).length ≤ D*(F i b).length) → n ≤ P:=by
  obtain ⟨P,hP⟩:=p8G σ u hp hf ha (D*B*D)
  refine ⟨P,?_⟩
  intro n F E S hS hinj hfix he hband hc
  by_cases hn: n=0
  · omega
  have hn': 0 < n:=by omega
  have hcross (i j: Fin n) (a b: Bool): (F i a).length ≤ (D*B*D)*(F j b).length:=by
    have hi:=(p2o (F i) ρ (E i) hρ hρ' (he i) D (hc i) a).1
    have hj:=(p2o (F j) ρ (E j) hρ hρ' (he j) D (hc j) b).2
    have h₀: 0 ≤ (D:ℝ):=by positivity
    have h₁: 0 ≤ (B:ℝ):=by positivity
    have hh: ((F i a).length:ℝ) ≤ ((D:ℝ)*(B:ℝ)*(D:ℝ))*((F j b).length:ℝ):=calc
      _ ≤ (D:ℝ)*E i:=hi
      _ ≤ (D:ℝ)*((B:ℝ)*S):=mul_le_mul_of_nonneg_left (hband i).2 h₀
      _ ≤ (D:ℝ)*((B:ℝ)*E j):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hband j).1 h₁) h₀
      _ ≤ (D:ℝ)*((B:ℝ)*((D:ℝ)*((F j b).length:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj h₁) h₀
      _ = _:=by ring
    exact_mod_cast hh
  have hex: ∃ t: ℕ,∃ i: Fin n,∃ a: Bool,(F i a).length=t :=
    ⟨_,⟨0,hn'⟩,false,rfl⟩
  let T:=Nat.find hex
  obtain ⟨j,b,hjb⟩:=Nat.find_spec hex
  have hT: 0 < T:=by
    have hh:=(p2o (F j) ρ (E j) hρ hρ' (he j) D (hc j) b).2
    change (F j b).length=T at hjb
    rw [hjb] at hh
    by_contra hz
    have ht: T=0:=by omega
    rw [ht] at hh
    norm_num at hh
    linarith [(hband j).1]
  apply hP T n F hT hinj hfix
  intro i a
  constructor
  · exact Nat.find_min' hex ⟨i,a,rfl⟩
  · have hh:=hcross i j a b
    change (F j b).length=T at hjb
    rwa [hjb] at hh
lemma p3V (x: ℝ) (hx: 1 < x): StrictMono (fun n: ℕ=>x^n):=by
  apply strictMono_nat_of_lt_succ
  intro n
  have hpos: 0 < x^n:=pow_pos (by linarith) _
  rw [pow_succ]
  nlinarith only [mul_pos hpos (sub_pos.mpr hx)]
lemma apwPow_bernoulli (x: ℝ) (hx: 1 < x) (k: ℕ) :
    1+(k:ℝ)*(x-1) ≤ x^k:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    have hh:=mul_le_mul_of_nonneg_right ih (show 0 ≤ x by linarith)
    have hp: 0 ≤ (k:ℝ)*(x-1)^2:=by positivity
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [hh,hp]
lemma apwPow_unbounded (x: ℝ) (hx: 1 < x) (S: ℝ): ∃ k: ℕ,S ≤ x^k:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (S/(x-1))
  have h:=(div_lt_iff₀ (sub_pos.mpr hx)).mp hk
  exact ⟨k,by linarith [apwPow_bernoulli x hx k]⟩
lemma apwPow_cross_band (x y: ℝ) (hx: 1 < x) (hy: 1 < y) (m j: ℕ) (hj: j ≤ m) :
    ∃ k: ℕ,y^m ≤ x^k*y^j ∧ x^k*y^j ≤ x*y^m:=by
  have hyj: 0 < y^j:=pow_pos (by linarith) _
  have hex: ∃ k: ℕ,y^m ≤ x^k*y^j:=by
    obtain ⟨k,hk⟩:=apwPow_unbounded x hx (y^m/y^j)
    exact ⟨k,(div_le_iff₀ hyj).mp hk⟩
  let k:=Nat.find hex
  have hk: y^m ≤ x^k*y^j:=Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  by_cases hz: k=0
  · rw [hz,pow_zero,one_mul]
    have hh:=(p3V y hy).monotone hj
    have hpos: 0 < y^m:=pow_pos (by linarith) _
    nlinarith only [hh,mul_pos (sub_pos.mpr hx) hpos]
  · have hprev: x^(k-1)*y^j < y^m:=by
      by_contra hn
      have hmin: k ≤ k-1:=Nat.find_min' hex (le_of_not_gt hn)
      omega
    have hh:=mul_lt_mul_of_pos_left hprev (show 0 < x by linarith)
    have he: x^k=x^(k-1)*x:=by
      conv_lhs=>rw [show k=k-1+1 by omega,pow_succ]
    rw [he]
    nlinarith only [hh]
lemma apwExpansion_unique (F: Bool → List Bool) (ρ x y: ℝ)
    (hf: pV F ρ x) (hg: pV F ρ y): x=y :=
  (p0C F ρ x hf).symm.trans (p0C F ρ y hg)
lemma p6M (x y: ℝ) (hx: 1 < x) (hy: 1 < y)
    (k l i j: ℕ) (hij: i < j) (h: x^k*y^i=x^l*y^j) :
    ∃ p q: ℕ,0 < p ∧ 0 < q ∧ x^p=y^q:=by
  have hyi: 0 < y^i:=pow_pos (by linarith) _
  have hxk: 0 < x^k:=pow_pos (by linarith) _
  have hxl: 0 < x^l:=pow_pos (by linarith) _
  have hkl: l < k:=by
    by_contra hn
    have hle:=(p3V x hx).monotone (show k ≤ l by omega)
    have hlt:=p3V y hy hij
    have ha:=mul_le_mul_of_nonneg_right hle (le_of_lt hyi)
    have hb:=mul_lt_mul_of_pos_left hlt hxl
    linarith
  refine ⟨k-l,j-i,by omega,by omega,?_⟩
  have hk: x^k=x^l*x^(k-l):=by rw [← pow_add,show l+(k-l)=k by omega]
  have hj: y^j=y^i*y^(j-i):=by rw [← pow_add,show i+(j-i)=j by omega]
  rw [hk,hj] at h
  have he: (x^l*y^i)*(x^(k-l)-y^(j-i))=0:=by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (mul_pos hxl hyi)))
theorem p4C (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (ρ x y: ℝ) (hρ: 0 ≤ ρ) (hρ': ρ ≤ 1) (hx: 1 < x) (hy: 1 < y)
    (ex: pV F ρ x) (ey: pV G ρ y) :
    ∃ p q: ℕ,0 < p ∧ 0 < q ∧ x^p=y^q:=by
  classical
  let D:=(F false).length+(F true).length+(G false).length+(G true).length+1
  have hD: 1 ≤ D:=by dsimp [D]; omega
  have hD₀ (a: Bool): (F a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  have hD₁ (a: Bool): (G a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  obtain ⟨B,hB⟩:=exists_nat_gt x
  obtain ⟨P,hP⟩:=p2s F u (p3n F hF) hf ha ρ hρ hρ' D B
  let m:=P
  have hchoose (j: Fin (m+1)): ∃ k: ℕ,y^m ≤ x^k*y^(j.val) ∧ x^k*y^(j.val) ≤ x*y^m :=
    apwPow_cross_band x y hx hy m j.val (by have:=j.isLt; omega)
  choose K hK using hchoose
  let A: Fin (m+1) → Bool → List Bool:=fun j =>
    pA (p3 F (K j)) (p3 G j.val)
  let E: Fin (m+1) → ℝ:=fun j=>x^(K j)*y^j.val
  have hfix (j: Fin (m+1)): p6 (A j) u :=
    p4m _ _ u (pz F u hf _) (pz G u hg _)
  have he (j: Fin (m+1)): pV (A j) ρ (E j) :=
    p5V _ _ ρ _ _ (p0U F ρ x ex _) (p0U G ρ y ey _)
  have hb (j: Fin (m+1)): y^m ≤ E j ∧ E j ≤ (B:ℝ)*y^m:=by
    exact ⟨(hK j).1,(hK j).2.trans (mul_le_mul_of_nonneg_right (le_of_lt hB) (by positivity))⟩
  have hc (j: Fin (m+1)) (a b: Bool): (A j a).length ≤ D*(A j b).length :=
    p2P F G hF hG D hD hD₀ hD₁ _ _ a b
  have hni: ¬ Function.Injective A:=by
    intro hinj
    have hh:=hP (m+1) A E (y^m) (by positivity) hinj hfix he hb hc
    dsimp [m] at hh
    omega
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨i,j,hij,hne⟩:=hni
  have heq: E i=E j:=apwExpansion_unique (A i) ρ _ _ (he i) (by rw [hij]; exact he j)
  have hn: i.val ≠ j.val:=fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact p6M x y hx hy (K i) (K j) i.val j.val hlt heq
  · exact p6M x y hx hy (K j) (K i) j.val i.val hgt heq.symm
def p0d (F: Bool → List Bool) (a: Bool): List Bool :=
  (F (!a)).map (fun b=> !b)
lemma apwComplementSubst_word (F: Bool → List Bool) (w: List Bool) :
    pg (p0d F) w =
      (pg F (w.map (fun b=> !b))).map (fun b=> !b):=by
  induction w with
  | nil=>rfl
  | cons a w ih=>simp [pJ,p0d,ih,List.map_append]
lemma apwComplementSubst_fixed (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F (fun i=> !(u i))): p6 (p0d F) u:=by
  intro n
  rw [apwComplementSubst_word,← p5h,hf n]
  simp only [List.length_map]
  rw [← p5h]
  simp [pH]
lemma apwComplementSubst_positive (F: Bool → List Bool) (hp: pb F) :
    pb (p0d F):=by
  intro a b
  unfold p0d
  exact List.mem_map.mpr ⟨!b,hp (!a) (!b),by simp⟩
lemma p4A (F: Bool → List Bool) (i j: Bool) :
    pe (p0d F) i j=pe F (!i) (!j):=by
  simp [pe,p0d,apw_count_not_map]
lemma apwComplementSubst_det (F: Bool → List Bool) :
    pw (p0d F)=pw F:=by
  simp only [pw,p4A,Bool.not_false,Bool.not_true]
  ring
lemma p9z (F: Bool → List Bool) (k: ℕ) (i j: Bool) :
    pe (p3 (p0d F) k) i j=pe (p3 F k) (!i) (!j):=by
  induction k generalizing i j with
  | zero=>cases i <;> cases j <;> simp [pe,p3,pR]
  | succ k ih=>simp only [p2i,ih,p4A,Bool.not_false,Bool.not_true]; ring
lemma apwBalanced_expansion (F: Bool → List Bool)
    (h: pe F false false+pe F false true=pe F true false+pe F true true) :
    pV F (1/2) ((pe F false false:ℝ)+(pe F false true:ℝ)):=by
  have hh: (pe F false false:ℝ)+(pe F false true:ℝ)=
      (pe F true false:ℝ)+(pe F true true:ℝ):=by exact_mod_cast h
  intro i
  cases i <;> simp <;> linarith
lemma p5U (F: Bool → List Bool) (s: ℝ)
    (h: pV F (1/2) s): pV (p0d F) (1/2) s:=by
  intro i
  have hh:=h (!i)
  cases i <;> simp [p4A] at hh ⊢ <;> linarith
lemma p8P (a b c d x y z w: ℤ) (hdet: a*d-b*c≠0)
    (h₀: a*x+b*y=a*z+b*w) (h₁: c*x+d*y=c*z+d*w): x=z ∧ y=w:=by
  have hx: (a*d-b*c)*(x-z)=0:=by linear_combination d*h₀-b*h₁
  have hy: (a*d-b*c)*(y-w)=0:=by linear_combination a*h₁-c*h₀
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩
lemma p5A (A B C: Bool → List Bool) (hd: pw A≠0)
    (h: ∀ i j,pe (pA A B) i j=pe (pA A C) i j) :
    ∀ i j,pe B i j=pe C i j:=by
  intro i j
  have h₀:=h false j
  have h₁:=h true j
  simp only [apwCompose_inc] at h₀ h₁
  have hh:=p8P _ _ _ _ _ _ _ _ hd h₀ h₁
  cases i
  · exact hh.1
  · exact hh.2
lemma p50 (A B C: Bool → List Bool) (hd: pw C≠0)
    (h: ∀ i j,pe (pA A C) i j=pe (pA B C) i j) :
    ∀ i j,pe A i j=pe B i j:=by
  intro i j
  have h₀:=h i false
  have h₁:=h i true
  simp only [apwCompose_inc] at h₀ h₁
  have h₀': pe C false false*pe A i false+pe C true false*pe A i true=
      pe C false false*pe B i false+pe C true false*pe B i true:=by linarith only [h₀]
  have h₁': pe C false true*pe A i false+pe C true true*pe A i true=
      pe C false true*pe B i false+pe C true true*pe B i true:=by linarith only [h₁]
  have hd': pe C false false*pe C true true-pe C true false*pe C false true≠0:=by
    simpa [pw,mul_comm] using hd
  have hh:=p8P _ _ _ _ _ _ _ _ hd' h₀' h₁'
  cases j
  · exact hh.1
  · exact hh.2
lemma p2F (F: Bool → List Bool) (hd: pw F≠0)
    (m k l: ℕ) (hkl: k < l) (hl: l ≤ m)
    (h: pA (p3 F k) (p3 (p0d F) (m-k)) =
      pA (p3 F l) (p3 (p0d F) (m-l))) :
    (p3 F (l-k) false).length=(p3 F (l-k) true).length:=by
  let G:=p0d F
  have hG: pw G≠0:=by simpa [G,apwComplementSubst_det] using hd
  change pA (p3 F k) (p3 G (m-k)) =
    pA (p3 F l) (p3 G (m-l)) at h
  have heF: p3 F l=pA (p3 F k) (p3 F (l-k)):=by
    rw [p3M,show k+(l-k)=l by omega]
  have heG: p3 G (m-k)=pA (p3 G (l-k)) (p3 G (m-l)):=by
    rw [p3M,show l-k+(m-l)=m-k by omega]
  rw [heF,heG,p99] at h
  have hFdet: pw (p3 F k)≠0:=by rw [p1E]; exact pow_ne_zero _ hd
  have hGdet: pw (p3 G (m-l))≠0:=by rw [p1E]; exact pow_ne_zero _ hG
  have h₀:=p5A _ _ _ hFdet (fun i j=>congrArg (fun Q=>pe Q i j) h)
  have h₁:=p50 _ _ _ hGdet h₀
  have h₂ (i j: Bool): pe (p3 F (l-k)) (!i) (!j)=pe (p3 F (l-k)) i j:=by
    simpa [G,p9z] using h₁ i j
  have hF₀:=p1B (p3 F (l-k)) false
  have hF₁:=p1B (p3 F (l-k)) true
  have ha: (pe (p3 F (l-k)) true true:ℝ)=(pe (p3 F (l-k)) false false:ℝ):=by
    exact_mod_cast h₂ false false
  have hb: (pe (p3 F (l-k)) false true:ℝ)=(pe (p3 F (l-k)) true false:ℝ):=by
    exact_mod_cast h₂ true false
  have hh: ((p3 F (l-k) false).length:ℝ)=((p3 F (l-k) true).length:ℝ):=by linarith
  exact_mod_cast hh
theorem p4p (F: Bool → List Bool) (u: ℕ → Bool)
    (hp: pb F) (hf: p6 F u) (hg: p6 F (fun i=> !(u i)))
    (ha: ¬ p0 u) (hd: pw F≠0)
    (hb: pe F false false+pe F false true=pe F true false+pe F true true)
    (hu: ∀ k: ℕ,0 < k → (p3 F k false).length≠(p3 F k true).length): False:=by
  classical
  let G:=p0d F
  have hGp: pb G:=apwComplementSubst_positive F hp
  have hGf: p6 G u:=apwComplementSubst_fixed F u hg
  let s: ℝ:=(pe F false false:ℝ)+(pe F false true:ℝ)
  have hs: 0 < s:=by
    dsimp [s]
    linarith [p0V F hp false false,p0V F hp false true]
  have ex: pV F (1/2) s:=apwBalanced_expansion F hb
  have ey: pV G (1/2) s:=p5U F s ex
  let D:=(F false).length+(F true).length+(G false).length+(G true).length+1
  have hD: 1 ≤ D:=by dsimp [D]; omega
  have hD₀ (a: Bool): (F a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  have hD₁ (a: Bool): (G a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  obtain ⟨P,hP⟩:=p2s F u (p3n F hp) hf ha (1/2) (by norm_num) (by norm_num) D 1
  let A: Fin (P+1) → Bool → List Bool:=fun i=>pA (p3 F i.val) (p3 G (P-i.val))
  have hfix (i: Fin (P+1)): p6 (A i) u :=
    p4m _ _ u (pz F u hf _) (pz G u hGf _)
  have he (i: Fin (P+1)): pV (A i) (1/2) (s^P):=by
    have hh:=p5V _ _ (1/2) _ _ (p0U F (1/2) s ex i.val)
      (p0U G (1/2) s ey (P-i.val))
    rw [← pow_add,show i.val+(P-i.val)=P by have:=i.isLt; omega] at hh
    exact hh
  have hc (i: Fin (P+1)) (a b: Bool): (A i a).length ≤ D*(A i b).length :=
    p2P F G hp hGp D hD hD₀ hD₁ _ _ a b
  have hni: ¬ Function.Injective A:=by
    intro hinj
    have hh:=hP (P+1) A (fun _=>s^P) (s^P) (pow_pos hs _) hinj hfix he
      (fun _=>by simp) hc
    omega
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨i,j,hij,hne⟩:=hni
  have hne': i.val≠j.val:=fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hu (j.val-i.val) (by omega) (p2F F hd P i.val j.val hlt (by have:=j.isLt; omega) hij)
  · exact hu (i.val-j.val) (by omega) (p2F F hd P j.val i.val hgt (by have:=i.isLt; omega) hij.symm)
theorem p4U (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (hs: ∃ a: Bool,a ∈ σ a)
    (hlen: (σ false).length≠(σ true).length)
    (ha: ¬ p0 u) (hn: ¬ p2x σ)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n): False:=by
  obtain ⟨F,w,hp',hf',hg',ha',hd',hb',hu'⟩ :=
    p3L σ hσ u hf hp hs hlen ha hn hr
  exact p4p F w hp' hf' hg' ha' hd' hb' hu'
theorem p4s (u: ℕ → Bool)
    (hu: p5 u) (hc: p02 u) (ha: ¬ p0 u)
    (hn: ¬ pk (po u) 2)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    ∃ X Y: ℤ → Bool,pl u X ∧ pl u Y ∧ pE X Y ∧
      p0s X (fun i=> !Y i):=by
  let v:=po u
  have hv:=p1x u hu
  have hvc:=p41 u hc
  have hva:=p3a u ha
  have hvn: ¬ pk v 2:=hn
  have hi: Function.Injective (fun a: Bool=> !a):=by intro a b; cases a <;> cases b <;> decide
  have hz: ∀ x: ℤ → Bool,pl v x → pl v (pL (fun a=> !a) 2 0 x) :=
    fun x hx=>p2g hv hvn (p10 u hr) hx
  obtain ⟨x,y,hx,hy,hne,he⟩:=apw_decimation_singleton v hv hvc hva hvn _ hi hz
  have hR: pE x y:= ⟨1,fun i hi=>he i (by omega)⟩
  obtain ⟨X,Y,hX,hY,eX,eY,hR'⟩:=p2c u hv hx hy hR
  have hD: ∀ i: ℤ,i ≠ 0 → pn X i=pn Y i:=by rw [eX,eY]; exact he
  have hD0: pn X 0 ≠ pn Y 0:=by rwa [eX,eY]
  have hright: ∀ n: ℕ,(X (1+(n:ℤ)) != Y (1+(n:ℤ)))=(X 1 != Y 1):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=p0t _ _ _ _ (hD (1+(n:ℤ)) (by omega))
      change (X (1+(n:ℤ)) != Y (1+(n:ℤ)))=(X (1+(n:ℤ)+1) != Y (1+(n:ℤ)+1)) at hh
      rw [show 1+(n:ℤ)+1=1+((n+1:ℕ):ℤ) by omega] at hh
      exact hh.symm.trans ih
  obtain ⟨B,hB⟩:=hR'
  have hh:=hright B.toNat
  have hEq:=hB (1+(B.toNat:ℤ)) (by omega)
  have h1: X 1=Y 1:=p15 _ _ (by rw [hEq] at hh; simpa using hh.symm)
  have h0: X 0 ≠ Y 0:=by
    intro h
    apply hD0
    simp [pn,h,h1]
  refine ⟨X,Y,hX,hY,⟨B,hB⟩,?_⟩
  refine ⟨0,?_⟩
  have hleft: ∀ n: ℕ,(X (-(n:ℤ)) != Y (-(n:ℤ)))=(X 0 != Y 0):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih =>
      have hh:=p0t _ _ _ _ (hD (-((n+1:ℕ):ℤ)) (by omega))
      change (X (-((n+1:ℕ):ℤ)) != Y (-((n+1:ℕ):ℤ)))=(X (-((n+1:ℕ):ℤ)+1) != Y (-((n+1:ℕ):ℤ)+1)) at hh
      rw [show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by omega] at hh
      exact hh.trans ih
  intro i hi'
  have hh:=hleft (-i).toNat
  rw [show -(((-i).toNat:ℕ):ℤ)=i by omega] at hh
  apply p1U
  rw [hh]
  cases hX0: X 0 <;> cases hY0: Y 0 <;> simp_all
lemma p5B (u: ℕ → Bool) (hu: p5 u)
    {Y: ℤ → Bool} (hy: pl u Y) (hc: pl u (fun i=> !Y i))
    {x: ℤ → Bool} (hx: pl u x): pl u (fun i=> !x i):=by
  intro a L
  obtain ⟨D,hD⟩:=p1i hu hx hy a L
  obtain ⟨t,ht,he⟩:=hD 0
  obtain ⟨s,hs⟩:=hc (0+(t:ℤ)) L
  refine ⟨s,?_⟩
  intro i hi
  change (!x (a+(i:ℤ)))=u (s+i)
  rw [he i hi]
  exact hs i hi
lemma p9d (u: ℕ → Bool) (hu: p5 u)
    {m: ℕ} (φ: ApwCyclicPhase u m) {Y: ℤ → Bool}
    (hy: pl u Y) (hc: pl u (fun i=> !Y i))
    (he: φ.value Y=φ.value (fun i=> !Y i)) {x: ℤ → Bool} (hx: pl u x) :
    φ.value x=φ.value (fun i=> !x i):=by
  let R:=φ.radius
  obtain ⟨D,hD⟩:=p1i hu hx hy (-(R:ℤ)) (2*R+1)
  obtain ⟨t,ht,hw⟩:=hD 0
  let d: ℤ:=(t:ℤ)+(R:ℤ)
  have hh: ∀ i: ℤ,i.natAbs ≤ R → x i=pN Y d i:=by
    intro i hi
    have hb:=p0Q i (R+1) (by omega)
    let j:=((R:ℤ)+i).toNat
    have hj: (j:ℤ)=(R:ℤ)+i:=by dsimp [j]; omega
    have hj': j<2*R+1:=by omega
    have h:=hw j hj'
    change x (-(R:ℤ)+(j:ℤ))=Y (0+(t:ℤ)+(j:ℤ)) at h
    rw [show -(R:ℤ)+(j:ℤ)=i by omega,show 0+(t:ℤ)+(j:ℤ)=d+i by dsimp [d]; omega] at h
    exact h
  have h₁:=φ.local_eq x (pN Y d) hx (pT hy d) hh
  have h₂:=φ.local_eq (fun i=> !x i) (pN (fun i=> !Y i) d)
    (p5B u hu hy hc hx) (pT hc d) (by
      intro i hi
      exact congrArg (fun b: Bool=> !b) (hh i hi))
  rw [φ.shift_eq Y hy d] at h₁
  rw [φ.shift_eq (fun i=> !Y i) hc d] at h₂
  rw [h₁,h₂,he]
lemma p5t (u: ℕ → Bool)
    (hu: p5 u) {m: ℕ} (φ: ApwCyclicPhase u m)
    {X Y: ℤ → Bool} (hx: pl u X) (hy: pl u Y)
    (hr: pE X Y) (hl: p0s X (fun i=> !Y i)) :
    ∀ x: ℤ → Bool,pl u x →
      pl u (fun i=> !x i) ∧ φ.value x=φ.value (fun i=> !x i):=by
  obtain ⟨B,hB⟩:=hl
  have hc:=p5k u hu hx hy B hB
  have e₁:=p3c φ hx hy hr
  have e₂:=p2l φ hx hc ⟨B,hB⟩
  intro x hx'
  exact ⟨p5B u hu hy hc hx',
    p9d u hu φ hy hc (e₁.symm.trans e₂) hx'⟩
lemma apwPhase_delta_descends (u: ℕ → Bool) (hu: p5 u)
    (m: ℕ) (φ: ApwCyclicPhase u m)
    (hc: ∀ x: ℤ → Bool,pl u x →
      pl u (fun i=> !x i) ∧ φ.value x=φ.value (fun i=> !x i)) :
    pk (po u) m:=by
  obtain ⟨x,hx,he⟩:=p0i u hu
  refine ⟨2*φ.radius+1,0,?_⟩
  intro s t hs ht hw
  let a: ℤ:=(s:ℤ)+(φ.radius:ℤ)
  let b: ℤ:=(t:ℤ)+(φ.radius:ℤ)
  have hpair: ∀ i: ℤ,i.natAbs ≤ φ.radius →
      ∃ j: ℕ,j<2*φ.radius+1 ∧ pN x a i=u (s+j) ∧ pN x b i=u (t+j):=by
    intro i hi
    have hb:=p0Q i (φ.radius+1) (by omega)
    let j:=((φ.radius:ℤ)+i).toNat
    have hj: (j:ℤ)=(φ.radius:ℤ)+i:=by dsimp [j]; omega
    have ha: a+i=((s+j:ℕ):ℤ):=by dsimp [a]; omega
    have hb': b+i=((t+j:ℕ):ℤ):=by dsimp [b]; omega
    exact ⟨j,by omega,by simp only [pN,ha,he],by simp only [pN,hb',he]⟩
  have hx₁:=pT hx a
  have hx₂:=pT hx b
  have hval: φ.value (pN x a)=φ.value (pN x b):=by
    rcases p2K u s t (2*φ.radius+1) hw with h | h
    · apply φ.local_eq _ _ hx₁ hx₂
      intro i hi
      obtain ⟨j,hj,e₁,e₂⟩:=hpair i hi
      rw [e₁,e₂]
      exact h j hj
    · have hh:=φ.local_eq (pN x a) (fun i=> !(pN x b i)) hx₁ (hc _ hx₂).1 (by
        intro i hi
        obtain ⟨j,hj,e₁,e₂⟩:=hpair i hi
        rw [e₁,e₂]
        exact h j hj)
      exact hh.trans (hc _ hx₂).2.symm
  rw [φ.shift_eq x hx a,φ.shift_eq x hx b] at hval
  have hcast: (a: ZMod m)=(b: ZMod m):=add_left_cancel hval
  have hz: ((a-b: ℤ): ZMod m)=0:=by rw [Int.cast_sub,hcast,sub_self]
  have hd:=(ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mp hz
  have hab: a-b=(s:ℤ)-(t:ℤ):=by dsimp [a,b]; ring
  rwa [hab] at hd
theorem apwSigned_phase_two_delta (u: ℕ → Bool) (hu: p5 u)
    (hc: p02 u) (ha: ¬ p0 u)
    (h₂: Nonempty (ApwCyclicPhase u 2))
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    pk (po u) 2:=by
  by_contra hn
  obtain ⟨X,Y,hX,hY,hR,hL⟩:=p4s u hu hc ha hn hr
  obtain ⟨φ⟩:=h₂
  exact hn (apwPhase_delta_descends u hu 2 φ
    (p5t u hu φ hX hY hR hL))
lemma p71 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (h: p2x σ)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) (k: ℕ) :
    Nonempty (ApwCyclicPhase u (2^k)):=by
  have hu:=pv σ u hp hf
  have hc:=p22 σ u hp hf
  have h₂:=p49 σ hσ u hf hp ha h
  have hd:=apwSigned_phase_two_delta u hu hc ha h₂ hr
  exact p2n u hu (p5H u _
    (p2e (p10 u hr) hd k))
lemma apwOdd_mul_even_cancel (d z: ℤ) (hd: d%2=1) (h: (2:ℤ) ∣ d*z): (2:ℤ) ∣ z:=by
  obtain ⟨k,hk⟩:=h
  have hz: z%2=0:=by
    have hh:=Int.mul_emod d z 2
    rw [hk,hd] at hh
    simp at hh
    omega
  exact ⟨z/2,by omega⟩
lemma apwOdd_dyadic_cancel (d: ℤ) (hd: d%2=1) (h: ℕ) (z: ℤ)
    (hz: (2:ℤ)^h ∣ d*z): (2:ℤ)^h ∣ z:=by
  induction h generalizing z with
  | zero=>simp
  | succ h ih =>
    have h₂: (2:ℤ) ∣ d*z:=by
      apply dvd_trans _ hz
      exact ⟨(2:ℤ)^h,by rw [pow_succ]; ring⟩
    obtain ⟨q,hq⟩:=apwOdd_mul_even_cancel d z hd h₂
    obtain ⟨k,hk⟩:=hz
    rw [hq,pow_succ] at hk
    have he: d*q=(2:ℤ)^h*k:=by nlinarith only [hk]
    obtain ⟨r,hr⟩:=ih q ⟨k,he⟩
    exact ⟨r,by rw [hq,hr,pow_succ]; ring⟩
lemma apwDyadic_cancel_bounded (j h: ℕ) (d z: ℤ)
    (hd: ¬ (2:ℤ)^j ∣ d) (hz: (2:ℤ)^(j+h) ∣ d*z): (2:ℤ)^h ∣ z:=by
  induction j generalizing d with
  | zero=>simp at hd
  | succ j ih =>
    by_cases he: d%2=0
    · let q:=d/2
      have hq: d=2*q:=by dsimp [q]; omega
      have hn: ¬ (2:ℤ)^j ∣ q:=by
        intro hh
        obtain ⟨r,hr⟩:=hh
        apply hd
        exact ⟨r,by rw [hq,hr,pow_succ]; ring⟩
      obtain ⟨r,hr⟩:=hz
      rw [hq,show j.succ+h=(j+h)+1 by omega,pow_succ] at hr
      have hh: q*z=(2:ℤ)^(j+h)*r:=by nlinarith only [hr]
      exact ih q hn ⟨r,hh⟩
    · apply apwOdd_dyadic_cancel d (by omega) h z
      apply dvd_trans _ hz
      exact ⟨(2:ℤ)^j.succ,by simp only [pow_add,pow_succ]; ring⟩
lemma p9r (d: ℤ) (hd: d≠0): ∃ j: ℕ,¬ (2:ℤ)^j ∣ d:=by
  by_contra hn
  push_neg at hn
  apply hd
  apply p4b
  intro j
  exact_mod_cast hn j
theorem p3o (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (hlen: (σ false).length≠(σ true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k))) (h: ℕ) :
    ∃ K: ℕ,∀ k: ℕ,K≤k → ∀ i j: Bool,(2:ℤ)^h ∣ pe (p3 σ k) i j:=by
  let d:=p0g σ 1
  have hd: d≠0:=by
    dsimp [d]
    rw [p4n,p07,p07]
    intro he
    apply hlen
    omega
  obtain ⟨j,hj⟩:=p9r d hd
  obtain ⟨K,hK⟩:=p6c σ u hσ hp hf ha (2^(j+h)) (hphase (j+h))
  refine ⟨K,?_⟩
  intro k hk i a
  apply apwDyadic_cancel_bounded j h d _ hj
  exact_mod_cast hK k hk i a
lemma apwInc_dyadic_lengths (F: Bool → List Bool) (h: ℕ)
    (hd: ∀ i j: Bool,(2:ℤ)^h ∣ pe F i j) :
    ∀ a: Bool,(2:ℤ)^h ∣ ((F a).length:ℤ):=by
  intro a
  have he: ((F a).length:ℤ)=pe F false a+pe F true a:=by
    unfold pe
    exact_mod_cast (pM (F a)).symm
  rw [he]
  exact dvd_add (hd false a) (hd true a)
lemma p0D (F: Bool → List Bool) (hp: pb F) (k: ℕ) :
    pb (p3 F (k+1)):=by
  induction k with
  | zero=>intro a b; simpa [p07] using hp a b
  | succ k ih =>
    intro a b
    rw [show k.succ+1=(k+1)+1 by omega,p0L]
    exact List.mem_flatMap.mpr ⟨a,hp a a,ih a b⟩
theorem p70 (σ: Bool → List Bool) (hσ: ∀ a,σ a≠[])
    (u: ℕ → Bool) (hf: p6 σ u) (hp: pr σ)
    (ha: ¬ p0 u) (hlen: (σ false).length≠(σ true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k))) (h L: ℕ) :
    ∃ k: ℕ,0<k ∧ pb (p3 σ k) ∧
      (∀ i j: Bool,(2:ℤ)^h ∣ pe (p3 σ k) i j) ∧
      ∀ a: Bool,L≤(p3 σ k a).length:=by
  obtain ⟨p,hp'⟩:=p0l σ hp
  have hp₀:=p55 σ p hp'
  obtain ⟨K,hK⟩:=p3o σ hσ u hf hp ha hlen hphase h
  obtain ⟨M,hM⟩:=p1l σ hσ hp L
  let n:=K+M+1
  let k:=p*(n+1)
  have hk: k≥n+1:=by
    dsimp [k]
    simpa using Nat.mul_le_mul_right (n+1) (show 1≤p by omega)
  refine ⟨k,by omega,?_,hK k (by dsimp [n] at hk; omega),hM k (by dsimp [n] at hk; omega)⟩
  have hpos:=p0D (p3 σ p) hp' n
  intro a b
  simpa only [p1n,k] using hpos a b
lemma apwParseSymbol_at (F: Bool → List Bool) (a: Bool) (j: ℕ)
    (hj: j < (F a).length): pj F (a,j) = (F a)[j]:=by
  unfold pj
  rw [dif_pos hj]
lemma p1e (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (n j: ℕ) (hj: j < (F (u n)).length) :
    pj F (u n,j)=u (p4 F u n+j):=by
  rw [apwParseSymbol_at F (u n) j hj]
  exact (p29 F u hf n j hj).symm
lemma p3P (F G: Bool → List Bool) (u: ℕ → Bool) (d: ℕ)
    (h: ∀ a,(F a).length=d*(G a).length) (n: ℕ) :
    p4 F u n=d*p4 G u n:=by
  induction n with
  | zero=>simp [p0B]
  | succ n ih =>
    rw [px,px,ih,h,Nat.mul_add]
def p0F (F: Bool → List Bool) (a: Bool): List Bool :=
  List.ofFn (fun j: Fin ((F a).length/2) =>
    pj F (a,2*j.val+1) !=
      (if 2*j.val+2 < (F a).length then pj F (a,2*j.val+2)
        else pj F (a,0)))
lemma p39 (F: Bool → List Bool) (a: Bool) :
    (p0F F a).length=(F a).length/2:=by
  simp [p0F]
lemma apwZeroCompress_letter (F: Bool → List Bool) (a: Bool) (j: ℕ)
    (hj: j<(p0F F a).length) :
    (p0F F a)[j] =
      (pj F (a,2*j+1) !=
        (if 2*j+2 < (F a).length then pj F (a,2*j+2)
          else pj F (a,0))):=by
  simp [p0F]
theorem p5e (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (hF: ∀ a,F a≠[])
    (he: ∀ a,(F a).length%2=0) (hm: ¬ pD F)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) :
    p6 (p0F F) u:=by
  have hlen: ∀ a,(F a).length=2*(p0F F a).length:=by
    intro a
    rw [p39]
    have h:=he a
    omega
  have hb:=p3P F (p0F F) u 2 hlen
  apply p3C
  intro n j hj
  have hh:=hlen (u n)
  have h₁: 2*j+1 < (F (u n)).length:=by omega
  rw [apwZeroCompress_letter F (u n) j hj,
    pZ u hr (p4 (p0F F) u n+j)]
  have e₁: 2*(p4 (p0F F) u n+j)+1 =
      p4 F u n+(2*j+1):=by rw [hb]; omega
  have e₂: 2*(p4 (p0F F) u n+j)+2 =
      p4 F u n+(2*j+2):=by rw [hb]; omega
  rw [e₁,e₂,← p1e F u hf n (2*j+1) h₁]
  by_cases h₂: 2*j+2 < (F (u n)).length
  · rw [if_pos h₂,p1e F u hf n (2*j+2) h₂]
  · rw [if_neg h₂]
    have hlast: 2*j+2=(F (u n)).length:=by omega
    rw [hlast,← px]
    have hnext: pj F (u (n+1),0) = u (p4 F u (n+1)):=by
      simpa only [Nat.add_zero] using p1e F u hf (n+1) 0
        (List.length_pos_iff.mpr (hF (u (n+1))))
    rw [← hnext,p4P F hm (u (n+1)) (u n)]
def p8w (a: Bool): F2:=if a then 1 else 0
def p51 (z: F2): Bool:=decide (z=1)
lemma apwEncodeBit_decode (z: F2): p8w (p51 z)=z:=by
  fin_cases z
  · change p8w (p51 (0:F2)) = 0
    decide
  · change p8w (p51 (1:F2)) = 1
    decide
lemma apwDecodeBit_encode (a: Bool): p51 (p8w a)=a:=by
  cases a <;> decide
lemma apwEncodeBit_injective: Function.Injective p8w:=by
  intro a b h
  have hh:=congrArg p51 h
  simpa only [apwDecodeBit_encode] using hh
lemma p5w (u: ℕ → Bool) (n: ℕ) :
    (p9 u true (n+1):F2)=(p9 u true n:F2)+bit u n:=by
  rw [pY,Nat.cast_add]
  cases h: u n <;> simp [bit,h]
lemma apwRank_cast_pair (u: ℕ → Bool) (n: ℕ) :
    (p9 u true (n+2):F2)=(p9 u true n:F2)+pu (bit u) n:=by
  rw [show n+2=(n+1)+1 by omega,p5w,p5w]
  unfold pu
  ring
lemma p3D (u: ℕ → Bool)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) (n: ℕ) :
    bit u n=(n:F2)+(p9 u true (2*n+1):F2):=by
  induction n with
  | zero =>
    rw [show 2*0+1=0+1 by decide,p5w]
    have hzero: p9 u true 0=0:=by simp [p9,pd]
    rw [hzero]
    simp
  | succ n ih =>
    have e:=hr n
    have hz (x: F2): x+x=0:=by fin_cases x <;> decide
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,apwRank_cast_pair,e,Nat.cast_succ]
    unfold pu
    calc
      bit u (n+1) = bit u (n+1)+(bit u n+bit u n)+(1+1):=by
        rw [hz (bit u n),hz (1:F2)] <;> ring
      _ = (n:F2)+1+((p9 u true (2*n+1):F2)+
          (1+(bit u n+bit u (n+1)))):=by
        rw [ih]
        ring
lemma p4z (u: ℕ → Bool) (n r: ℕ) :
    p9 u true (n+r)=p9 u true n+
      p9 (fun j=>u (n+j)) true r:=by
  simp only [p9,p1K,List.count_append]
lemma apwRank_image_prefix (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (n: ℕ) :
    p9 u true (p4 F u n)=
      (pd u n).count false*(F false).count true+
      (pd u n).count true*(F true).count true:=by
  unfold p9
  have hb: pg F (pd u n)=pd u (p4 F u n):=hf n
  rw [← hb,p2N]
lemma apwRank_block_prefix (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (n r: ℕ) (hr: r≤(F (u n)).length) :
    p9 (fun j=>u (p4 F u n+j)) true r =
      p9 (fun j=>pj F (u n,j)) true r:=by
  have h: pd (fun j=>u (p4 F u n+j)) r =
      pd (fun j=>pj F (u n,j)) r:=by
    apply List.ext_getElem
    · simp [pH]
    · intro i hi₁ hi₂
      rw [pO,pO]
      exact (p1e F u hf n i (by rw [pH] at hi₁; omega)).symm
  simp only [p9,h]
def p0f (F: Bool → List Bool) (a: Bool): List Bool :=
  List.ofFn (fun j: Fin ((F a).length/2) =>
    p51 ((j.val:F2)+(p9 (fun i=>pj F (a,i)) true (2*j.val+1):F2)))
lemma p1T (F: Bool → List Bool) (a: Bool) :
    (p0f F a).length=(F a).length/2:=by
  simp [p0f]
lemma apwSignedCompress_letter (F: Bool → List Bool) (a: Bool) (j: ℕ)
    (hj: j<(p0f F a).length) :
    (p0f F a)[j] =
      p51 ((j:F2)+(p9 (fun i=>pj F (a,i)) true (2*j+1):F2)):=by
  simp [p0f]
lemma p7g (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (h: ∀ a,(F a).count true%2=0) (n: ℕ) :
    p9 u true (p4 F u n)%2=0:=by
  rw [apwRank_image_prefix F u hf n,Nat.add_mod]
  have h₀: ((pd u n).count false*(F false).count true)%2=0:=by
    rw [Nat.mul_mod,h false]; simp
  have h₁: ((pd u n).count true*(F true).count true)%2=0:=by
    rw [Nat.mul_mod,h true]; simp
  rw [h₀,h₁]
lemma p98 (F: Bool → List Bool) (u: ℕ → Bool)
    (h: ∀ a,(F a).length%2=0) (n: ℕ) :
    p4 F u n%2=0:=by
  induction n with
  | zero=>simp [p0B]
  | succ n ih =>
    rw [px,Nat.add_mod,ih,h]
lemma p1N (n: ℕ) (hn: n%2=0): (n:F2)=0:=by
  have he: n=2*(n/2):=by omega
  have hz: ((2: ℕ): F2) = 0:=by decide
  calc
    (n: F2) = ((2*(n/2): ℕ): F2):=congrArg (fun k: ℕ=>(k: F2)) he
    _ = ((2: ℕ): F2) * ((n/2: ℕ): F2):=by rw [Nat.cast_mul]
    _ = 0:=by rw [hz,zero_mul]
theorem p4f (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (he: ∀ a,(F a).length%4=0)
    (hc: ∀ a,(F a).count true%2=0)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) :
    p6 (p0f F) u:=by
  have hlen: ∀ a,(F a).length=2*(p0f F a).length:=by
    intro a
    rw [p1T]
    have h:=he a
    omega
  have hb:=p3P F (p0f F) u 2 hlen
  have hhalf: ∀ a,(p0f F a).length%2=0:=by
    intro a
    rw [p1T]
    have h:=he a
    omega
  apply p3C
  intro n j hj
  have hh:=hlen (u n)
  have hle: 2*j+1≤(F (u n)).length:=by omega
  apply apwEncodeBit_injective
  rw [apwSignedCompress_letter F (u n) j hj,apwEncodeBit_decode]
  change bit u (p4 (p0f F) u n+j)=_
  rw [p3D u hr]
  have e: 2*(p4 (p0f F) u n+j)+1 =
      p4 F u n+(2*j+1):=by rw [hb]; omega
  rw [e,p4z,apwRank_block_prefix F u hf n (2*j+1) hle,Nat.cast_add,Nat.cast_add,
    p1N _ (p98 _ u hhalf n),
    p1N _ (p7g F u hf hc n)]
  ring
lemma p4i (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) :
    ∃ L: ℕ,2≤L ∧ ∀ s: ℕ,∀ b: Bool,∃ j: ℕ,j<L ∧ u (s+j)=b:=by
  obtain ⟨s₀,_,hs₀⟩:=pP u ha false 0
  obtain ⟨s₁,_,hs₁⟩:=pP u ha true 0
  obtain ⟨D₀,hD₀⟩:=hu s₀ 1
  obtain ⟨D₁,hD₁⟩:=hu s₁ 1
  refine ⟨D₀+D₁+2,by omega,?_⟩
  intro s b
  cases b
  · obtain ⟨t,ht,ht',hw⟩:=hD₀ s
    have h:=hw 0 (by decide)
    simp only [Nat.add_zero] at h
    exact ⟨t-s,by omega,by rw [show s+(t-s)=t by omega,← h,hs₀]⟩
  · obtain ⟨t,ht,ht',hw⟩:=hD₁ s
    have h:=hw 0 (by decide)
    simp only [Nat.add_zero] at h
    exact ⟨t-s,by omega,by rw [show s+(t-s)=t by omega,← h,hs₁]⟩
lemma p2D (G: Bool → List Bool) (u: ℕ → Bool)
    (hg: p6 G u) (ha: ¬ p0 u) (L: ℕ)
    (hL: ∀ s: ℕ,∀ b: Bool,∃ j: ℕ,j<L ∧ u (s+j)=b)
    (hlen: ∀ a,L≤(G a).length): pb G:=by
  intro a b
  obtain ⟨n,_,hn⟩:=pP u ha a 0
  obtain ⟨j,hj,hj'⟩:=hL (p4 G u n) b
  have hlen':=hlen (u n)
  have hjG: j<(G (u n)).length:=by omega
  have h:=p29 G u hg n j hjG
  have hm: b ∈ G (u n):=by
    rw [← hj',h]
    exact List.getElem_mem hjG
  simpa only [hn] using hm
lemma p1f (F: Bool → List Bool)
    (h: ∀ i j: Bool,(2:ℤ)^2 ∣ pe F i j) (a: Bool) :
    (F a).length%4=0:=by
  have hh:=apwInc_dyadic_lengths F 2 h a
  norm_num at hh
  obtain ⟨q,hq⟩:=hh
  omega
lemma p2p (F: Bool → List Bool)
    (h: ∀ i j: Bool,(2:ℤ)^2 ∣ pe F i j) (a: Bool) :
    (F a).count true%2=0:=by
  have hh:=h true a
  unfold pe at hh
  norm_num at hh
  obtain ⟨q,hq⟩:=hh
  omega
theorem p5C (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u)
    (hlen: ∀ a,(F a).length=2*(G a).length)
    (ρ lam μ: ℝ) (hd: pS F ρ lam μ) :
    ∃ ν: ℝ,pS G ρ (lam/2) ν:=by
  obtain ⟨η,x,ν,he⟩:=p1R G hG
  have hfreq:=p37 u ρ η
    (p0H F u hF hf ρ lam μ hd)
    (p0H G u hG hg η x ν he)
  subst η
  have h₀:=p0C F ρ lam hd.2.2.2.2.2.2.2
  have h₁:=p0C G ρ x he.2.2.2.2.2.2.2
  have e₀: ((F false).length:ℝ)=2*((G false).length:ℝ):=by exact_mod_cast hlen false
  have e₁: ((F true).length:ℝ)=2*((G true).length:ℝ):=by exact_mod_cast hlen true
  rw [e₀,e₁] at h₀
  have hx: x=lam/2:=by nlinarith only [h₀,h₁]
  exact ⟨ν,hx ▸ he⟩
lemma apwHalf_power_relation (x: ℝ) (hx: 1<x/2)
    (p q: ℕ) (hp: 0<p) (hq: 0<q)
    (h: x^p=(x/2)^q) :
    ∃ r: ℕ,0<r ∧ x^r=2^q:=by
  have hx': 1<x:=by linarith
  have hsmall: (x/2)^q<x^q:=by
    have h₀: 0<x/2:=by linarith
    have h₁: x/2<x:=by linarith
    have haux (n: ℕ): (x/2)^n ≤ x^n:=by
      induction n with
      | zero=>simp
      | succ n ih =>
        rw [pow_succ,pow_succ]
        exact mul_le_mul ih (le_of_lt h₁) (le_of_lt h₀) (by positivity)
    have hq': q=(q-1)+1:=by omega
    conv_lhs=>rw [hq',pow_succ]
    conv_rhs=>rw [hq',pow_succ]
    exact (mul_le_mul_of_nonneg_right (haux (q-1)) (le_of_lt h₀)).trans_lt
      (mul_lt_mul_of_pos_left h₁ (pow_pos (by linarith) _))
  have hpq: p<q:=by
    by_contra hn
    have hh:=(p3V x hx').monotone (show q≤p by omega)
    linarith
  refine ⟨q-p,by omega,?_⟩
  have hpow: x^q=x^p*x^(q-p):=by rw [← pow_add,show p+(q-p)=q by omega]
  rw [div_pow] at h
  have h2: (2:ℝ)^q≠0:=by positivity
  have he: x^p*(2:ℝ)^q=x^q:=by
    rw [h]
    field_simp [h2]
  rw [hpow] at he
  have hx0: x^p≠0:=pow_ne_zero _ (by linarith)
  have hpos: 0<x^p:=pow_pos (by linarith) _
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hh:=mul_lt_mul_of_pos_left hl hpos
    linarith
  · have hh:=mul_lt_mul_of_pos_left hl hpos
    linarith
theorem p54 (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (hlen: ∀ a,(F a).length=2*(G a).length)
    (ρ lam μ: ℝ) (hd: pS F ρ lam μ) :
    ∃ r q: ℕ,0<r ∧ 0<q ∧ lam^r=2^q:=by
  obtain ⟨ν,hν⟩:=p5C F G u hF hG hf hg hlen ρ lam μ hd
  obtain ⟨p,q,hp,hq,he⟩:=p4C F G u hF hG hf hg ha
    ρ lam (lam/2) (le_of_lt hd.1) (le_of_lt hd.2.1) hd.2.2.1 hν.2.2.1
    hd.2.2.2.2.2.2.2 hν.2.2.2.2.2.2.2
  obtain ⟨r,hr,hh⟩:=apwHalf_power_relation lam hν.2.2.1 p q hp hq he
  exact ⟨r,q,hr,hq,hh⟩
theorem p5Y (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (ha: ¬ p0 u)
    (hlen: (σ false).length≠(σ true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k)))
    (hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      ((∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) ∧
        ∀ k: ℕ,0<k → ¬ pD (p3 σ k))) :
    ∃ k: ℕ,0<k ∧ ∃ G: Bool → List Bool,
      pb (p3 σ k) ∧ pb G ∧
      p6 (p3 σ k) u ∧ p6 G u ∧
      (∀ a,(p3 σ k a).length=2*(G a).length) ∧
      (∀ i j: Bool,(2:ℤ)^2 ∣ pe (p3 σ k) i j):=by
  obtain ⟨L,hL,hcover⟩:=p4i u (pv σ u hp hf) ha
  obtain ⟨k,hk,hpos,hd,hlarge⟩:=p70 σ hσ u hf hp ha hlen hphase 2 (2*L)
  let F:=p3 σ k
  have hfix: p6 F u:=pz σ u hf k
  have he: ∀ a,(F a).length%4=0:=p1f F hd
  have hc: ∀ a,(F a).count true%2=0:=p2p F hd
  have hbuild (G: Bool → List Bool) (hg: p6 G u)
      (hglen: ∀ a,(G a).length=(F a).length/2) :
      pb G ∧ (∀ a,(F a).length=2*(G a).length):=by
    have hlength: ∀ a,L≤(G a).length:=by
      intro a
      rw [hglen]
      have hh:=hlarge a
      change 2*L≤(F a).length at hh
      omega
    refine ⟨p2D G u hg ha L hcover hlength,?_⟩
    intro a
    rw [hglen]
    have hh:=he a
    omega
  rcases hcase with hs | ⟨hz,hm⟩
  · have hg:=p4f F u hfix he hc hs
    have hh:=hbuild (p0f F) hg (p1T F)
    exact ⟨k,hk,p0f F,hpos,hh.1,hfix,hg,hh.2,hd⟩
  · have hg:=p5e F u hfix (ps F hpos)
      (fun a=>by have hh:=he a; omega) (hm k hk) hz
    have hh:=hbuild (p0F F) hg (p39 F)
    exact ⟨k,hk,p0F F,hpos,hh.1,hfix,hg,hh.2,hd⟩
lemma apwEqualExpansion_collision (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (ρ s: ℝ) (hρ: 0≤ρ) (hρ': ρ≤1) (hs: 0 < s)
    (ex: pV F ρ s) (ey: pV G ρ s) :
    ∃ total lower upper: ℕ,lower < upper ∧ upper ≤ total ∧
      pA (p3 F lower) (p3 G (total - lower)) =
      pA (p3 F upper) (p3 G (total - upper)):=by
  classical
  let D:=(F false).length+(F true).length+(G false).length+(G true).length+1
  have hD: 1 ≤ D:=by dsimp [D]; omega
  have hD₀ (a: Bool): (F a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  have hD₁ (a: Bool): (G a).length ≤ D:=by cases a <;> dsimp [D] <;> omega
  obtain ⟨P,hP⟩:=p2s F u (p3n F hF) hf ha ρ hρ hρ' D 1
  let A: Fin (P+1) → Bool → List Bool:=fun i=>pA (p3 F i.val) (p3 G (P-i.val))
  have hfix (i: Fin (P+1)): p6 (A i) u :=
    p4m _ _ u (pz F u hf _) (pz G u hg _)
  have he (i: Fin (P+1)): pV (A i) ρ (s^P):=by
    have hh:=p5V _ _ ρ _ _ (p0U F ρ s ex i.val)
      (p0U G ρ s ey (P-i.val))
    rw [← pow_add,show i.val+(P-i.val)=P by have:=i.isLt; omega] at hh
    exact hh
  have hc (i: Fin (P+1)) (a b: Bool): (A i a).length ≤ D*(A i b).length :=
    p2P F G hF hG D hD hD₀ hD₁ _ _ a b
  have hni: ¬ Function.Injective A:=by
    intro hinj
    have hh:=hP (P+1) A (fun _=>s^P) (s^P) (pow_pos hs _) hinj hfix he
      (fun _=>by simp) hc
    omega
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨i,j,hij,hne⟩:=hni
  have hne': i.val≠j.val:=fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact ⟨P,i.val,j.val,hlt,by have:=j.isLt; omega,hij⟩
  · exact ⟨P,j.val,i.val,hgt,by have:=i.isLt; omega,hij.symm⟩
lemma apwInc_collision_cancel (F G: Bool → List Bool) (hd: pw F≠0)
    (he: pw G≠0) (total lower upper: ℕ) (hkl: lower < upper) (hl: upper ≤ total)
    (h: pA (p3 F lower) (p3 G (total - lower)) =
      pA (p3 F upper) (p3 G (total - upper))) :
    ∀ i j,pe (p3 G (upper - lower)) i j=pe (p3 F (upper - lower)) i j:=by
  have heF: p3 F upper=pA (p3 F lower) (p3 F (upper - lower)):=by
    rw [p3M,show lower+(upper - lower)=upper by omega]
  have heG: p3 G (total - lower)=pA (p3 G (upper - lower)) (p3 G (total - upper)):=by
    rw [p3M,show upper - lower+(total - upper)=total - lower by omega]
  rw [heF,heG,p99] at h
  have hFdet: pw (p3 F lower)≠0:=by rw [p1E]; exact pow_ne_zero _ hd
  have hGdet: pw (p3 G (total - upper))≠0:=by rw [p1E]; exact pow_ne_zero _ he
  have h₀:=p5A _ _ _ hFdet (fun i j=>congrArg (fun Q=>pe Q i j) h)
  exact p50 _ _ _ hGdet h₀
lemma p9C (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (hd: pw F≠0) (he: pw G≠0)
    (ρ s: ℝ) (hρ: 0≤ρ) (hρ': ρ≤1) (hs: 0 < s)
    (ex: pV F ρ s) (ey: pV G ρ s) :
    ∃ n: ℕ,0 < n ∧ ∀ i j,pe (p3 G n) i j=pe (p3 F n) i j:=by
  obtain ⟨total,lower,upper,hkl,hl,h⟩:=apwEqualExpansion_collision F G u hF hG hf hg ha ρ s hρ hρ' hs ex ey
  exact ⟨upper - lower,by omega,apwInc_collision_cancel F G hd he total lower upper hkl hl h⟩
lemma apwSpectral_power (F: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hf: p6 F u)
    (ρ lam μ: ℝ) (hd: pS F ρ lam μ) (k: ℕ) (hk: 0 < k) :
    pS (p3 F k) ρ (lam^k) (μ^k):=by
  have hp: pb (p3 F k):=by
    simpa only [show k-1+1=k by omega] using p0D F hF (k-1)
  obtain ⟨η,x,y,hxy⟩:=p1R (p3 F k) hp
  have hfreq:=p37 u ρ η (p0H F u hF hf ρ lam μ hd)
    (p0H _ u hp (pz F u hf k) η x y hxy)
  subst η
  have hx:=apwExpansion_unique (p3 F k) ρ x (lam^k)
    hxy.2.2.2.2.2.2.2 (p0U F ρ lam hd.2.2.2.2.2.2.2 k)
  subst x
  have hy: y=μ^k:=by
    have hh:=hxy.2.2.2.2.2.1
    rw [p1E,Int.cast_pow,← hd.2.2.2.2.2.1,mul_pow] at hh
    have hz: lam^k*(y-μ^k)=0:=by linarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by linarith [hd.2.2.1])))
  simpa only [hy] using hxy
lemma apwDiscrep_same_inc (F G: Bool → List Bool) (ρ: ℝ)
    (h: ∀ i j,pe F i j=pe G i j) (a: Bool) :
    ph ρ (F a)=ph ρ (G a):=by
  have h₀: (pe F false a:ℝ)=(pe G false a:ℝ):=by rw [h]
  have h₁: (pe F true a:ℝ)=(pe G true a:ℝ):=by rw [h]
  rw [p3S,p3S]
  unfold pe at h₀ h₁
  push_cast at h₀ h₁
  rw [h₀,h₁]
lemma p4B (F: Bool → List Bool) (ρ μ: ℝ)
    (h: ∀ a,ph ρ (F a)=μ*ph ρ [a]) (k: ℕ) (a: Bool) :
    ph ρ (p3 F k a)=μ^k*ph ρ [a] :=
  p3l F ρ μ h k [a]
lemma apwAbs_pow_injective (x y: ℝ) (n: ℕ) (hn: 0 < n) (h: x^n=y^n): |x|=|y|:=by
  have he:=congrArg abs h
  rw [abs_pow,abs_pow] at he
  have hstrict (a b: ℝ) (ha: 0≤a) (hab: a < b) (k: ℕ): a^(k+1)<b^(k+1):=by
    have hb: 0 < b:=lt_of_le_of_lt ha hab
    induction k with
    | zero=>simpa using hab
    | succ k ih =>
      change a ^ ((k+1)+1) < b ^ ((k+1)+1)
      calc
        a ^ ((k+1)+1) = a^(k+1)*a:=pow_succ _ _
        _ ≤ a^(k+1)*b:=mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg ha _)
        _ < b^(k+1)*b:=mul_lt_mul_of_pos_right ih hb
        _ = b ^ ((k+1)+1):=(pow_succ _ _).symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hh:=hstrict |x| |y| (abs_nonneg x) hl (n-1)
    rw [show n-1+1=n by omega] at hh
    exact (ne_of_lt hh) he
  · have hh:=hstrict |y| |x| (abs_nonneg y) hl (n-1)
    rw [show n-1+1=n by omega] at hh
    exact (ne_of_lt hh) he.symm
lemma p5r (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (hd: pw F≠0) (he: pw G≠0)
    (ρ x y μ ν: ℝ) (h₁: pS F ρ x μ) (h₂: pS G ρ y ν)
    (p q: ℕ) (hp: 0 < p) (hq: 0 < q) (h: x^p=y^q): |μ| ^p=|ν| ^q:=by
  let A:=p3 F p
  let B:=p3 G q
  have hA: pb A:=by
    simpa only [A,show p-1+1=p by omega] using p0D F hF (p-1)
  have hB: pb B:=by
    simpa only [B,show q-1+1=q by omega] using p0D G hG (q-1)
  have dA: pw A≠0:=by dsimp [A]; rw [p1E]; exact pow_ne_zero _ hd
  have dB: pw B≠0:=by dsimp [B]; rw [p1E]; exact pow_ne_zero _ he
  obtain ⟨n,hn,hinc⟩:=p9C A B u hA hB
    (pz F u hf p) (pz G u hg q) ha dA dB ρ (x^p)
    (le_of_lt h₁.1) (le_of_lt h₁.2.1) (pow_pos (by linarith [h₁.2.2.1]) _)
    (p0U F ρ x h₁.2.2.2.2.2.2.2 p)
    (by rw [h]; exact p0U G ρ y h₂.2.2.2.2.2.2.2 q)
  have hs:=apwDiscrep_same_inc _ _ ρ hinc false
  change ph ρ (p3 (p3 G q) n false)=
    ph ρ (p3 (p3 F p) n false) at hs
  rw [p1n,p1n,
    p4B G ρ ν h₂.2.2.2.2.2.2.1,
    p4B F ρ μ h₁.2.2.2.2.2.2.1,pow_mul,pow_mul,p1u] at hs
  simp at hs
  have hpow: (μ^p)^n=(ν^q)^n:=by
    exact (hs.resolve_right (ne_of_gt h₁.1)).symm
  simpa only [abs_pow] using apwAbs_pow_injective (μ^p) (ν^q) n hn hpow
lemma p9A (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (ρ μ B: ℝ) (hρ: 0 < ρ) (hρ': ρ < 1)
    (he: ∀ a,ph ρ (F a)=μ*ph ρ [a])
    (hb: ∀ n,|ph ρ (pd u n)| ≤ B): |μ| ≤ 1:=by
  by_contra hn
  have hm: 1 < |μ|:=lt_of_not_ge hn
  let d:= |ph ρ [u 0]|
  have hd: 0 < d:=by
    dsimp [d]
    rw [p1u]
    cases u 0 <;> simp <;> linarith
  obtain ⟨k,hk⟩:=apwPow_unbounded |μ| hm ((B+1)/d)
  have hh:=hb (p3 F k (u 0)).length
  rw [← p7n F u hf k,p4B F ρ μ he,abs_mul,abs_pow] at hh
  have hmul:=mul_le_mul_of_nonneg_right hk (le_of_lt hd)
  have hq: (B+1)/d*d=B+1:=by field_simp [ne_of_gt hd]
  rw [hq] at hmul
  change |μ| ^k*d≤B at hh
  linarith
lemma p3X (F G: Bool → List Bool) (u: ℕ → Bool)
    (hG: pb G) (hf: p6 F u) (hg: p6 G u)
    (ρ x y μ ν: ℝ) (h₁: pS F ρ x μ) (h₂: pS G ρ y ν)
    (he: pw G=0): |μ| ≤ 1:=by
  have hz:=h₂.2.2.2.2.2.1
  rw [he,Int.cast_zero] at hz
  have hν:=(mul_eq_zero.mp hz).resolve_left (by linarith [h₂.2.2.1])
  have hb:=p7d G u hG hg ρ ν (le_of_lt h₂.1) (le_of_lt h₂.2.1)
    (by rw [hν,abs_zero]; norm_num) h₂.2.2.2.2.2.2.1 (p00 G 1) (by
      intro a; simpa only [p07] using p48 G 1 a)
  exact p9A F u hf ρ μ _ h₁.1 h₁.2.1 h₁.2.2.2.2.2.2.1 hb
lemma apwInt_odd_pow (a: ℤ) (ha: a%2=1) (n: ℕ): a^n%2=1:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>rw [pow_succ,Int.mul_emod,ih,ha]; norm_num
lemma apwInt_dyadic_split (a: ℤ) (ha: a≠0): ∃ k: ℕ,∃ b: ℤ,a=(2:ℤ)^k*b ∧ b%2=1:=by
  have hex:=p9r a ha
  let j:=Nat.find hex
  have hj: ¬ (2:ℤ)^j ∣ a:=Nat.find_spec hex
  have hjp: 0 < j:=by
    by_contra hn
    have he: j=0:=by omega
    rw [he,pow_zero] at hj
    exact hj (one_dvd _)
  have hd: (2:ℤ)^(j-1) ∣ a:=by
    by_contra hn
    have hh:=Nat.find_min' hex hn
    change j≤j-1 at hh
    omega
  obtain ⟨b,hb⟩:=hd
  refine ⟨j-1,b,hb,?_⟩
  by_contra hn
  have he: b=2*(b/2):=by omega
  apply hj
  refine ⟨b/2,?_⟩
  calc
    a = (2:ℤ)^(j-1)*b:=hb
    _ = (2:ℤ)^(j-1)*(2*(b/2)):=congrArg (fun t: ℤ=>(2:ℤ)^(j-1)*t) he
    _ = (2:ℤ)^(j-1)*2*(b/2):=by ring
    _ = (2:ℤ)^j*(b/2):=by rw [← pow_succ,show j-1+1=j by omega]
lemma apwInt_dyadic_order_unique (k l: ℕ) (a b: ℤ) (ha: a%2=1) (hb: b%2=1)
    (h: (2:ℤ)^k*a=(2:ℤ)^l*b): k=l:=by
  have no_lt (m n: ℕ) (c d: ℤ) (hc: c%2=1) (hmn: m < n)
      (he: (2:ℤ)^m*c=(2:ℤ)^n*d): False:=by
    have hp: (2:ℤ)^n=(2:ℤ)^m*(2:ℤ)^(n-m):=by rw [← pow_add,show m+(n-m)=n by omega]
    rw [hp] at he
    have hz: (2:ℤ)^m*(c-(2:ℤ)^(n-m)*d)=0:=by linarith only [he]
    have hcd:=sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
    rw [show n-m=(n-m-1)+1 by omega,pow_succ] at hcd
    have hh: (2:ℤ)∣c:= ⟨(2:ℤ)^(n-m-1)*d,by linarith only [hcd]⟩
    obtain ⟨t,ht⟩:=hh
    omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact no_lt k l a b ha hl h
  · exact no_lt l k b a hb hl h.symm
lemma apwInt_dyadic_even_order (k: ℕ) (a b: ℤ) (hb: b%2=1)
    (h: a=(2:ℤ)^k*b) (he: (2:ℤ)∣a): 0 < k:=by
  by_contra hn
  have hk: k=0:=by omega
  rw [hk,pow_zero,one_mul] at h
  obtain ⟨t,ht⟩:=he
  omega
lemma apwInt_dyadic_order_lt (k j: ℕ) (a b: ℤ) (hb: b%2=1)
    (h: a=(2:ℤ)^k*b) (ha: |(a:ℝ)|<(2:ℝ)^j): k < j:=by
  have hb0: b≠0:=by omega
  have hb1: 1≤ |(b:ℝ)|:=by
    have hb': b≤ -1 ∨ 1≤b:=by omega
    rcases hb' with hh | hh
    · have hr: (b:ℝ)≤ -1:=by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith: (b:ℝ)≤0)]; linarith
    · have hr: (1:ℝ)≤(b:ℝ):=by exact_mod_cast hh
      rw [abs_of_nonneg (by linarith: (0:ℝ)≤b)]; exact hr
  have hcast: (a:ℝ)=(2:ℝ)^k*(b:ℝ):=by exact_mod_cast h
  rw [hcast,abs_mul,abs_of_nonneg (by positivity: 0≤(2:ℝ)^k)] at ha
  have hle: (2:ℝ)^k≤(2:ℝ)^k*|(b:ℝ)|:=by
    simpa using mul_le_mul_of_nonneg_left hb1 (show 0≤(2:ℝ)^k by positivity)
  by_contra hn
  have hh:=(p3V (2:ℝ) (by norm_num)).monotone (show j≤k by omega)
  linarith
lemma p6a (a b: ℤ) (k n: ℕ) (h: a=(2:ℤ)^k*b) :
    a^n=(2:ℤ)^(k*n)*b^n:=by rw [h,mul_pow,pow_mul]
lemma p6Y (a b: ℤ) (j: ℕ) (hj: 1 < j)
    (ha: a≠0) (hb: b≠0) (he: (2:ℤ)∣a) (hs: |(a:ℝ)|<(2:ℝ)^j)
    (hp: |(a:ℝ)| ^(j-1)=|(b:ℝ)| ^j): False:=by
  obtain ⟨k,c,hc,hco⟩:=apwInt_dyadic_split a ha
  obtain ⟨l,d,hd,hdo⟩:=apwInt_dyadic_split b hb
  have hk:=apwInt_dyadic_even_order k a c hco hc he
  have hkj:=apwInt_dyadic_order_lt k j a c hco hc hs
  have hp': (a^((j-1)*2):ℤ)=b^(j*2):=by
    have hh:=congrArg (fun x: ℝ=>x^2) hp
    change (|(a:ℝ)| ^(j-1))^2=(|(b:ℝ)| ^j)^2 at hh
    rw [← pow_mul,← pow_mul] at hh
    have h₀: |(a:ℝ)| ^((j-1)*2)=(a:ℝ)^((j-1)*2):=by
      rw [pow_mul,pow_mul,← abs_pow,sq_abs]
    have h₁: |(b:ℝ)| ^(j*2)=(b:ℝ)^(j*2):=by
      rw [pow_mul,pow_mul,← abs_pow,sq_abs]
    rw [h₀,h₁] at hh
    exact_mod_cast hh
  rw [p6a a c k _ hc,p6a b d l _ hd] at hp'
  have horder:=apwInt_dyadic_order_unique _ _ _ _ (apwInt_odd_pow c hco _) (apwInt_odd_pow d hdo _) hp'
  have hmul: k*(j-1)=l*j:=by
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at horder
    omega
  have hsum: k*j=l*j+k:=by
    have hh: k*j=k*(j-1)+k:=by conv_lhs=>rw [show j=j-1+1 by omega,Nat.mul_add]; simp
    omega
  by_cases hkl: k≤l
  · have hh:=Nat.mul_le_mul_right j hkl
    omega
  · have hh:=Nat.mul_le_mul_right j (show l+1≤k by omega)
    rw [Nat.add_mul] at hh
    omega
lemma apwInt_even_small_zero (a: ℤ) (he: (2:ℤ)∣a) (h: |(a:ℝ)| ≤ 1): a=0:=by
  have hh:=abs_le.mp h
  have h₀: (-1:ℤ)≤a:=by exact_mod_cast hh.1
  have h₁: a≤(1:ℤ):=by exact_mod_cast hh.2
  obtain ⟨b,hb⟩:=he
  omega
lemma apwIntegerPerron_half (j: ℕ) (hj: 0 < j): (2:ℝ)^j/2=(2:ℝ)^(j-1):=by
  conv_lhs=>rw [show j=j-1+1 by omega,pow_succ]
  ring
theorem p7Q (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u) (ha: ¬ p0 u)
    (ρ μ: ℝ) (j: ℕ) (hj: 0 < j) (hd: pS F ρ ((2:ℝ)^j) μ)
    (hlen: ∀ a,(F a).length=2*(G a).length)
    (ht: (2:ℤ)∣p12 F): pw F=0:=by
  obtain ⟨ν,hν⟩:=p5C F G u hF hG hf hg hlen ρ ((2:ℝ)^j) μ hd
  rw [apwIntegerPerron_half j hj] at hν
  have hj': 1 < j:=by
    by_contra hn
    have hj1: j=1:=by omega
    have hh:=hν.2.2.1
    rw [hj1] at hh
    norm_num at hh
  let a: ℤ:=p12 F-(2:ℤ)^j
  let b: ℤ:=p12 G-(2:ℤ)^(j-1)
  have hμ: μ=(a:ℝ):=by
    dsimp [a]
    push_cast
    linarith only [hd.2.2.2.2.1]
  have hνb: ν=(b:ℝ):=by
    dsimp [b]
    push_cast
    linarith only [hν.2.2.2.2.1]
  have he: (2:ℤ)∣a:=by
    dsimp [a]
    apply dvd_sub ht
    refine ⟨(2:ℤ)^(j-1),?_⟩
    calc
      (2:ℤ)^j = (2:ℤ)^(j-1+1):=congrArg (fun t: ℕ=>(2:ℤ)^t) (by omega)
      _ = 2*(2:ℤ)^(j-1):=by rw [pow_succ]; ring
  by_contra hn
  have ha0: a≠0:=by
    intro hz
    have hm:=hd.2.2.2.2.2.1
    rw [hμ,hz,Int.cast_zero,mul_zero] at hm
    exact hn (by exact_mod_cast hm.symm)
  by_cases hG0: pw G=0
  · have hh:=p3X F G u hG hf hg ρ _ _ μ ν hd hν hG0
    rw [hμ] at hh
    exact ha0 (apwInt_even_small_zero a he hh)
  · have hb0: b≠0:=by
      intro hz
      have hm:=hν.2.2.2.2.2.1
      rw [hνb,hz,Int.cast_zero,mul_zero] at hm
      exact hG0 (by exact_mod_cast hm.symm)
    have hp: ((2:ℝ)^j)^(j-1)=((2:ℝ)^(j-1))^j:=by rw [← pow_mul,← pow_mul,Nat.mul_comm j (j-1)]
    have hh:=p5r F G u hF hG hf hg ha hn hG0
      ρ _ _ μ ν hd hν (j-1) j (by omega) hj hp
    rw [hμ,hνb] at hh
    apply p6Y a b j hj' ha0 hb0 he _ hh
    simpa only [hμ] using hd.2.2.2.1
lemma apwInc_power_dyadic (F: Bool → List Bool) (h: ∀ i j: Bool,(2:ℤ)^2∣pe F i j)
    (n: ℕ) (hn: 0 < n): ∀ i j: Bool,(2:ℤ)^2∣pe (p3 F n) i j:=by
  intro i j
  have he: n=n-1+1:=by omega
  rw [he,p2i]
  obtain ⟨c,hc⟩:=h false j
  obtain ⟨d,hd⟩:=h true j
  exact ⟨pe (p3 F (n-1)) i false*c+pe (p3 F (n-1)) i true*d,by rw [hc,hd]; ring⟩
lemma apwInc_div_four_even_trace (F: Bool → List Bool)
    (h: ∀ i j: Bool,(2:ℤ)^2∣pe F i j): (2:ℤ)∣p12 F:=by
  unfold p12
  have hh: (2:ℤ)∣(2:ℤ)^2:=by norm_num
  exact dvd_add (dvd_trans hh (h false false)) (dvd_trans hh (h true true))
theorem p9e (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (ha: ¬ p0 u)
    (hlen: (σ false).length≠(σ true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k)))
    (hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      ((∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) ∧
        ∀ k: ℕ,0 < k → ¬ pD (p3 σ k))) :
    pw σ=0 ∧ ∃ k j: ℕ,0 < k ∧ 0 < j ∧
      ∃ ρ: ℝ,pS (p3 σ k) ρ ((2:ℝ)^j) 0:=by
  obtain ⟨k,hk,G,hF,hG,hfix,hg,hhalf,hdiv⟩ :=
    p5Y σ hσ u hf hp ha hlen hphase hcase
  let F:=p3 σ k
  obtain ⟨ρ,lam,μ,hd⟩:=p1R F hF
  obtain ⟨r,q,hr,hq,he⟩:=p54 F G u hF hG hfix hg ha hhalf ρ lam μ hd
  obtain ⟨L,hL,hcover⟩:=p4i u (pv σ u hp hf) ha
  let n:=r*(2*L+1)
  have hn: 0 < n:=by dsimp [n]; positivity
  let H:=p3 F n
  have hHp: pb H:=by
    simpa only [H,show n-1+1=n by omega] using p0D F hF (n-1)
  have hHf: p6 H u:=pz F u hfix n
  have hHd: ∀ i j: Bool,(2:ℤ)^2∣pe H i j:=apwInc_power_dyadic F hdiv n hn
  have hHlarge (a: Bool): 2*L≤(H a).length:=by
    have hh:=p1v F hF n a
    have hpow:=pU 2 (by decide) n
    have hnr: 2*L+1≤n:=by
      dsimp [n]
      simpa using Nat.mul_le_mul_right (2*L+1) (show 1≤r by omega)
    change 2^n≤(H a).length at hh
    omega
  have hHpow: H=p3 σ (k*n):=funext (p1n σ k n)
  have hHlen: ∀ a,(H a).length%4=0:=p1f H hHd
  have hHcount: ∀ a,(H a).count true%2=0:=p2p H hHd
  have hbuild (J: Bool → List Bool) (hJ: p6 J u)
      (hJl: ∀ a,(J a).length=(H a).length/2) :
      pb J ∧ (∀ a,(H a).length=2*(J a).length):=by
    have hlength: ∀ a,L≤(J a).length:=by
      intro a
      rw [hJl]
      have hh:=hHlarge a
      omega
    refine ⟨p2D J u hJ ha L hcover hlength,?_⟩
    intro a
    rw [hJl]
    have hh:=hHlen a
    omega
  have hcompress: ∃ J: Bool → List Bool,pb J ∧ p6 J u ∧
      ∀ a,(H a).length=2*(J a).length:=by
    rcases hcase with hs | ⟨hz,hm⟩
    · have hJ:=p4f H u hHf hHlen hHcount hs
      have hh:=hbuild (p0f H) hJ (p1T H)
      exact ⟨_,hh.1,hJ,hh.2⟩
    · have hmark: ¬ pD H:=by rw [hHpow]; exact hm (k*n) (by positivity)
      have hJ:=p5e H u hHf (ps H hHp)
        (fun a=>by have hh:=hHlen a; omega) hmark hz
      have hh:=hbuild (p0F H) hJ (p39 H)
      exact ⟨_,hh.1,hJ,hh.2⟩
  obtain ⟨J,hJp,hJf,hJlen⟩:=hcompress
  let j:=q*(2*L+1)
  have hj: 0 < j:=by dsimp [j]; positivity
  have hpow: lam^n=(2:ℝ)^j:=by
    dsimp [n,j]
    rw [pow_mul,pow_mul,he]
  have hspec:=apwSpectral_power F u hF hfix ρ lam μ hd n hn
  change pS H ρ (lam^n) (μ^n) at hspec
  rw [hpow] at hspec
  have hzero:=p7Q H J u hHp hJp hHf hJf ha ρ (μ^n) j hj hspec hJlen
    (apwInc_div_four_even_trace H hHd)
  have hμzero: μ^n=0:=by
    have hh:=hspec.2.2.2.2.2.1
    rw [hzero,Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  rw [hμzero] at hspec
  rw [hHpow] at hzero hspec
  rw [p1E] at hzero
  have hdet: pw σ=0:=by
    by_contra hne
    exact pow_ne_zero _ hne hzero
  exact ⟨hdet,k*n,j,by positivity,hj,ρ,hspec⟩
lemma p81 (F: Bool → List Bool) (u: ℕ → Bool)
    (s t L: ℕ) (h: pc u u s t L) :
    p4 F u (s+L)-p4 F u s =
      p4 F u (t+L)-p4 F u t:=by
  induction L with
  | zero=>simp
  | succ L ih =>
    have hh:=ih (fun i hi=>h i (by omega))
    have he:=h L (by omega)
    rw [show s+L.succ=s+L+1 by omega,show t+L.succ=t+L+1 by omega,
      px,px,he]
    have hs:=p1C F u (show LE.le s (s + L) by omega)
    have ht:=p1C F u (show LE.le t (t + L) by omega)
    omega
lemma apwFixed_window_image (F: Bool → List Bool) (u: ℕ → Bool)
    (hf: p6 F u) (s t L: ℕ) (h: pc u u s t L) :
    pc u u (p4 F u s) (p4 F u t)
      (p4 F u (s+L)-p4 F u s):=by
  induction L with
  | zero=>simp [pc]
  | succ L ih =>
    have hshort: pc u u s t L:=fun i hi=>h i (by omega)
    have hprev:=ih hshort
    have he:=h L (by omega)
    have hblock:=p0X F u hf (s+L) (t+L)
      (F (u (s+L))).length he le_rfl
    let m:=p4 F u (s+L)-p4 F u s
    have hs:=p1C F u (show LE.le s (s + L) by omega)
    have ht:=p1C F u (show LE.le t (t + L) by omega)
    have hm:=p81 F u s t L hshort
    have es: p4 F u s+m=p4 F u (s+L):=by dsimp [m]; omega
    have et: p4 F u t+m=p4 F u (t+L):=by dsimp [m]; omega
    rw [← es,← et] at hblock
    have hw:=p91 hprev hblock
    have e: p4 F u (s+L.succ)-p4 F u s =
        m+(F (u (s+L))).length:=by
      rw [show s+L.succ=s+L+1 by omega,px]
      dsimp [m]; omega
    rw [e]
    exact hw
lemma apwRay_long_right_branch (u: ℕ → Bool) (hu: p5 u)
    (ha: ¬ p0 u) (L: ℕ) :
    ∃ t d: ℕ,0<t ∧ L≤d ∧ pc u u 0 t d ∧ u d≠u (t+d):=by
  obtain ⟨D,hD⟩:=hu 0 L
  obtain ⟨t,ht,_,he⟩:=hD 1
  have hex: ∃ n: ℕ,u n≠u (t+n):=by
    by_contra hn
    apply ha
    refine ⟨0,t,by omega,?_⟩
    intro n _
    rw [Nat.add_comm n t]
    by_contra hh
    exact hn ⟨n,Ne.symm hh⟩
  let d:=Nat.find hex
  have hd:=Nat.find_spec hex
  have hw: pc u u 0 t d:=by
    intro i hi
    simp only [zero_add]
    by_contra hn
    have hh:=Nat.find_min' hex hn
    have hh': LE.le d i:=hh
    omega
  have hL: L≤d:=by
    by_contra hn
    exact hd (by simpa only [zero_add] using he d (by omega))
  exact ⟨t,d,by omega,hL,hw,hd⟩
lemma p5T (F: Bool → List Bool) (u: ℕ → Bool)
    (h: ∀ a,(F a).length%4=0) (n: ℕ): p4 F u n%4=0:=by
  induction n with
  | zero=>simp [p0B]
  | succ n ih =>
    have hh:=h (u n)
    rw [px]
    omega
lemma p8h (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (x: ℤ → Bool) (s t: ℤ)
    (he: p01 F hF x s=p01 F hF x t)
    (hn: pa F hF x (s+1)≠pa F hF x (t+1)) :
    p2O F x (s+1):=by
  have hs:=p3t F hF x s
  have ht:=p3t F hF x t
  rw [← he] at ht
  unfold p0G at hs ht
  by_cases h: (p01 F hF x s).2+1 < (F (p01 F hF x s).1).length
  · rw [if_pos h] at hs ht
    have hh:=hs.trans ht.symm
    apply False.elim
    exact hn ((p2T F hF x (s+1)).symm.trans
      ((congrArg (pj F) hh).trans (p2T F hF x (t+1))))
  · rw [if_neg h] at hs
    exact (p28 F hF x (s+1)).mp hs
lemma p8B (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (hm: pD F) (u: ℕ → Bool) (hf: p6 F u)
    (hu: p5 u) (ha: ¬ p0 u) :
    ∃ N: ℕ,∀ s t d: ℕ,N+1≤d → pc u u s t d →
      u (s+d)≠u (t+d) → ApwRayCut F u (s+d):=by
  obtain ⟨x,hx,hxr⟩:=p0i u hu
  have hfix:=p14 F hF u hf x hxr
  have hlegal:=p5x F hF u hf hu x hx
  obtain ⟨N,hN⟩:=p2Q F hF hm u hu ha
  refine ⟨N,?_⟩
  intro s t d hd hw hn
  let a:=s+d-(N+1)
  let b:=t+d-(N+1)
  have hwin: p1d (pa F hF x) (pa F hF x)
      (a:ℤ) (b:ℤ) (N+1):=by
    intro i hi
    rw [show (a:ℤ)+(i:ℤ)=((a+i:ℕ):ℤ) by push_cast; ring,
      show (b:ℤ)+(i:ℤ)=((b+i:ℕ):ℤ) by push_cast; ring,hfix,hfix]
    have hh:=hw (d-(N+1)+i) (by omega)
    rwa [show s+(d-(N+1)+i)=a+i by dsimp [a]; omega,
      show t+(d-(N+1)+i)=b+i by dsimp [b]; omega] at hh
  have he:=hN x x (a:ℤ) (b:ℤ) hlegal hwin
  have hne: pa F hF x ((a:ℤ)+(N:ℤ)+1)≠
      pa F hF x ((b:ℤ)+(N:ℤ)+1):=by
    rw [show (a:ℤ)+(N:ℤ)+1=((s+d:ℕ):ℤ) by dsimp [a]; omega,
      show (b:ℤ)+(N:ℤ)+1=((t+d:ℕ):ℤ) by dsimp [b]; omega,hfix,hfix]
    exact hn
  obtain ⟨j,hj⟩:=p8h F hF x _ _ he hne
  have hj': p8 F x j=((s+d:ℕ):ℤ):=by
    rw [show (a:ℤ)+(N:ℤ)+1=((s+d:ℕ):ℤ) by dsimp [a]; omega] at hj
    exact hj.symm
  have hj0: 0≤j:=by
    by_contra hn'
    have hh:=p0h F x hF (show j<0 by omega)
    rw [pW,hj'] at hh
    omega
  have hx': (fun n: ℕ=>x (n:ℤ))=u:=funext hxr
  rw [← show (j.toNat:ℤ)=j by omega,p0M,hx'] at hj'
  exact ⟨j.toNat,by exact_mod_cast hj'.symm⟩
lemma p3B (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (u: ℕ → Bool) (hf: p6 F u) (n: ℕ) :
    u (p4 F u n)=pj F (u n,0):=by
  simpa only [Nat.add_zero] using (p1e F u hf n 0
    (List.length_pos_iff.mpr (hF (u n)))).symm
theorem p20 (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (hm: pD F) (u: ℕ → Bool) (hf: p6 F u)
    (hu: p5 u) (ha: ¬ p0 u)
    (hfour: ∀ a,(F a).length%4=0)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)): False:=by
  obtain ⟨N,hN⟩:=p8B F hF hm u hf hu ha
  obtain ⟨t,d,ht,hd,hw,hn⟩:=apwRay_long_right_branch u hu ha (2*N+4)
  let B:=p4 F u d
  let A:=p4 F u t
  have hB: B%4=0:=p5T F u hfour d
  have hA: A%4=0:=p5T F u hfour t
  have hlarge: d≤B:=p6r F u hF d
  have hb:=p81 F u 0 t d hw
  simp only [zero_add,p0B,Nat.sub_zero] at hb
  have hm':=p1C F u (show t≤t+d by omega)
  have hbd: p4 F u (t+d)=A+B:=by dsimp [A,B]; omega
  have hwindow:=apwFixed_window_image F u hf 0 t d hw
  simp only [zero_add,p0B,Nat.sub_zero] at hwindow
  change pc u u 0 A B at hwindow
  have hhead: u B≠u (A+B):=by
    change u (p4 F u d)≠u (A+B)
    rw [← hbd,p3B F hF u hf d,p3B F hF u hf (t+d)]
    exact fun h=>hn (hm h)
  let e:=B/2-1
  have he: N+1≤e:=by dsimp [e]; omega
  have hw': pc u u 0 (A/2) e:=by
    intro i hi
    simp only [zero_add]
    rw [pZ u hr i,pZ u hr (A/2+i)]
    have h₁:=hwindow (2*i+1) (by dsimp [e] at hi; omega)
    have h₂:=hwindow (2*i+2) (by dsimp [e] at hi; omega)
    simp only [zero_add] at h₁ h₂
    rw [show 2*(A/2+i)+1=A+(2*i+1) by omega,
      show 2*(A/2+i)+2=A+(2*i+2) by omega,← h₁,← h₂]
  have hne: u e≠u (A/2+e):=by
    rw [pZ u hr e,pZ u hr (A/2+e)]
    have h₁:=hwindow (B-1) (by omega)
    simp only [zero_add] at h₁
    rw [show 2*e+1=B-1 by dsimp [e]; omega,
      show 2*e+2=B by dsimp [e]; omega,
      show 2*(A/2+e)+1=A+(B-1) by dsimp [e]; omega,
      show 2*(A/2+e)+2=A+B by dsimp [e]; omega,← h₁]
    intro heq
    apply hhead
    generalize u (B-1) = x at heq
    generalize u B = y at heq ⊢
    generalize u (A+B) = z at heq ⊢
    cases x <;> cases y <;> cases z <;> simp_all
  have hcut:=hN 0 (A/2) e he hw' (by simpa only [zero_add] using hne)
  simp only [zero_add] at hcut
  obtain ⟨j,hj⟩:=hcut
  have hh:=p5T F u hfour j
  rw [← hj] at hh
  dsimp [e] at hh
  omega
lemma p6L (F G: Bool → List Bool)
    (hF: ∀ a,F a≠[]) (hG: ∀ a,G a≠[]) (a: Bool) :
    pj (pA F G) (a,0)=
      pj F (pj G (a,0),0):=by
  cases hw: G a with
  | nil=>exact (hG a hw).elim
  | cons b w =>
    have hGF: pA F G a≠[]:=p3A F hF (G a) (hG a)
    rw [p2Z (pA F G) (fun c=>p3A F hF (G c) (hG c)),
      p2Z G hG]
    have hb: (G a)[0]'(List.length_pos_iff.mpr (hG a))=b:=by
      simp [hw]
    rw [hb,p2Z F hF]
    have he: pA F G a=F b++pg F w:=by
      simp only [pA,hw,pJ]
    exact (p7I (show pI (F b) (pA F G a) from ⟨pg F w,he⟩)
      0 (List.length_pos_iff.mpr (hF b)) (List.length_pos_iff.mpr hGF)).symm
lemma apwMarked_comp (F G: Bool → List Bool) (hF: ∀ a,F a≠[]) (hG: ∀ a,G a≠[])
    (hf: pD F) (hg: pD G): pD (pA F G):=by
  intro a b h
  change pj (pA F G) (a,0)=pj (pA F G) (b,0) at h
  rw [p6L F G hF hG,p6L F G hF hG] at h
  exact hg (hf h)
lemma apwMarked_power (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (hm: pD F) (k: ℕ): pD (p3 F (k+1)):=by
  induction k with
  | zero=>simpa only [show p3 F 1=F from funext (p07 F)] using hm
  | succ k ih =>
    have he: p3 F (k.succ+1)=pA (p3 F (k+1)) F:=by
      funext a
      exact p0L F (k+1) a
    rw [he]
    exact apwMarked_comp _ _ (p0b F hF (k+1)) hF ih hm
theorem p5Z (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (u: ℕ → Bool) (hf: p6 F u) (hp: pr F)
    (ha: ¬ p0 u) (hlen: (F false).length≠(F true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k)))
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) (k: ℕ) (hk: 0<k) :
    ¬ pD (p3 F k):=by
  intro hm
  obtain ⟨K,hK⟩:=p3o F hF u hf hp ha hlen hphase 2
  let G:=p3 (p3 F k) (K+1)
  have hG: G=p3 F (k*(K+1)):=funext (p1n F k (K+1))
  have hGne: ∀ a,G a≠[]:=by rw [hG]; exact p0b F hF _
  have hGm: pD G:=apwMarked_power _ (p0b F hF k) hm K
  have hGf: p6 G u:=by rw [hG]; exact pz F u hf _
  have hGfour: ∀ a,(G a).length%4=0:=by
    apply p1f
    rw [hG]
    apply hK
    have hh:=Nat.mul_le_mul_right (K+1) (show 1≤k by omega)
    simp only [one_mul] at hh
    omega
  exact p20 G hGne hGm u hGf
    (pv F u hp hf) ha hGfour hr
lemma p8H (F: Bool → List Bool) (hp: pr F)
    (hd: pw F=0): pb F:=by
  have hc:=p8V F hp
  have h₀: 0 < (F false).count true:=List.count_pos_iff.mpr (hc false)
  have h₁: 0 < (F true).count false:=List.count_pos_iff.mpr (hc true)
  have he: pe F false false*pe F true true=
      pe F false true*pe F true false:=by unfold pw at hd; omega
  have hprod: 0 < pe F false true*pe F true false:=by
    unfold pe
    positivity
  have hdiag: pe F false false≠0 ∧ pe F true true≠0:=by
    constructor
    · intro hz
      rw [hz,zero_mul] at he
      exact (ne_of_gt hprod) he.symm
    · intro hz
      rw [hz,mul_zero] at he
      exact (ne_of_gt hprod) he.symm
  intro a b
  cases a <;> cases b
  · apply List.count_pos_iff.mp
    have h:=hdiag.1
    unfold pe at h
    omega
  · exact hc false
  · exact hc true
  · apply List.count_pos_iff.mp
    have h:=hdiag.2
    unfold pe at h
    omega
lemma p1Q (F: Bool → List Bool) (a: Bool) :
    pe F false a+pe F true a=((F a).length:ℤ):=by
  unfold pe
  exact_mod_cast pM (F a)
lemma apwRankOne_square_inc (F: Bool → List Bool) (hd: pw F=0) (i j: Bool) :
    pe F i false*pe F false j+pe F i true*pe F true j=
      p12 F*pe F i j:=by
  unfold pw at hd
  unfold p12
  cases i <;> cases j <;> nlinarith only [hd]
lemma apwRankOne_power_inc (F: Bool → List Bool) (hd: pw F=0) (k: ℕ)
    (i j: Bool): pe (p3 F (k+1)) i j=(p12 F)^k*pe F i j:=by
  induction k generalizing i j with
  | zero =>
    simp only [Nat.zero_add,pow_zero,one_mul,pe,p07]
  | succ k ih =>
    rw [show k.succ+1=(k+1)+1 by omega,p2i,pow_succ]
    rw [ih i false,ih i true]
    calc
      _ = (p12 F)^k*(pe F i false*pe F false j+pe F i true*pe F true j):=by ring
      _ = _:=by rw [apwRankOne_square_inc F hd]; ring
lemma apwInc_scaled_lengths (F G: Bool → List Bool) (n: ℕ)
    (h: ∀ i a,pe G i a=(n:ℤ)*pe F i a) (a: Bool) :
    (G a).length=n*(F a).length:=by
  have hh:=p1Q G a
  rw [h,h,← mul_add,p1Q F] at hh
  exact_mod_cast hh.symm
lemma p8z (F G H: Bool → List Bool) (u: ℕ → Bool)
    (hg: p6 G u) (hh: p6 H u) (ha: ¬ p0 u)
    (m n: ℤ) (hm: ∀ i a,pe G i a=m*pe F i a)
    (hn: ∀ i a,pe H i a=n*pe F i a): pA G H=pA H G:=by
  have he (i j: Bool): pe (pA G H) i j=pe (pA H G) i j:=by
    simp only [apwCompose_inc,hm,hn] <;> ring
  apply p86 _ _ u (p4m G H u hg hh)
    (p4m H G u hh hg) ha
  intro a
  have h₀:=p1Q (pA G H) a
  have h₁:=p1Q (pA H G) a
  rw [he false a,he true a,h₁] at h₀
  exact_mod_cast h₀.symm
theorem p8I (F G: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hG: pb G)
    (hf: p6 F u) (hg: p6 G u)
    (ρ lam: ℝ) (hs: pS F ρ lam 0) (n: ℕ)
    (hlen: ∀ a,(G a).length=n*(F a).length) :
    ∀ i a,pe G i a=(n:ℤ)*pe F i a:=by
  obtain ⟨η,x,ν,hd⟩:=p1R G hG
  have hfreq:=p37 u ρ η (p0H F u hF hf ρ lam 0 hs)
    (p0H G u hG hg η x ν hd)
  subst η
  have hdet: pw F=0:=by
    have hh:=hs.2.2.2.2.2.1
    simp only [mul_zero] at hh
    exact_mod_cast hh.symm
  have hν:=p3X G F u hF hg hf ρ x lam ν 0 hd hs hdet
  have htrue (a: Bool): pe G true a=(n:ℤ)*pe F true a:=by
    let z:=pe G true a-(n:ℤ)*pe F true a
    have h₀:=hs.2.2.2.2.2.2.1 a
    have h₁:=hd.2.2.2.2.2.2.1 a
    rw [zero_mul] at h₀
    have hz: (z:ℝ)=ν*ph ρ [a]:=by
      unfold ph at h₀
      have hlen': ((G a).length:ℝ)=(n:ℝ)*((F a).length:ℝ):=by exact_mod_cast hlen a
      change (z:ℝ)=ν*ph ρ [a]
      dsimp [z,pe]
      push_cast
      rw [← h₁]
      unfold ph
      rw [hlen']
      linear_combination -(n:ℝ)*h₀
    have hsmall: |ph ρ [a]| < 1:=by
      rw [p1u]
      cases a
      · change |-ρ| < 1
        exact abs_lt.mpr ⟨by linarith [hs.2.1],by linarith [hs.1]⟩
      · change |1-ρ| < 1
        exact abs_lt.mpr ⟨by linarith [hs.2.1],by linarith [hs.1]⟩
    have hz0: z=0:=by
      apply p1z
      rw [hz,abs_mul]
      calc
        _ ≤ 1*|ph ρ [a]|:=mul_le_mul_of_nonneg_right hν (abs_nonneg _)
        _ < 1:=by simpa only [one_mul] using hsmall
    dsimp [z] at hz0
    omega
  intro i a
  cases i
  · have h₀:=p1Q F a
    have h₁:=p1Q G a
    have hl: ((G a).length:ℤ)=(n:ℤ)*((F a).length:ℤ):=by exact_mod_cast hlen a
    rw [htrue a,hl,← h₀,mul_add] at h₁
    omega
  · exact htrue a
lemma apwRankOne_dyadic_power_inc (F: Bool → List Bool) (hd: pw F=0)
    (j: ℕ) (ht: p12 F=(2:ℤ)^j) (k: ℕ) (i a: Bool) :
    pe (p3 F (k+1)) i a=(2:ℤ)^(j*k)*pe F i a:=by
  rw [apwRankOne_power_inc F hd k,ht,pow_mul]
theorem p2z (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (ha: ¬ p0 u)
    (hlen: (σ false).length≠(σ true).length)
    (hphase: ∀ k: ℕ,Nonempty (ApwCyclicPhase u (2^k)))
    (hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      (∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))) :
    ∃ F: Bool → List Bool,pb F ∧ p6 F u ∧
      (F false).length≠(F true).length ∧ pw F=0 ∧
      ∃ j: ℕ,0<j ∧ p12 F=(2:ℤ)^j ∧
        ∃ ρ: ℝ,pS F ρ ((2:ℝ)^j) 0:=by
  have hc: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      ((∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) ∧
        ∀ k: ℕ,0<k → ¬ pD (p3 σ k)):=by
    rcases hcase with hs | hz
    · exact Or.inl hs
    · exact Or.inr ⟨hz,p5Z σ hσ u hf hp ha hlen hphase hz⟩
  obtain ⟨hd,k,j,hk,hj,ρ,hs⟩:=p9e σ hσ u hf hp ha hlen hphase hc
  let F:=p3 σ k
  have hpos:=p8H σ hp hd
  have hFp: pb F:=by
    simpa only [F,show k-1+1=k by omega] using p0D σ hpos (k-1)
  have hFdet: pw F=0:=by dsimp [F]; rw [p1E,hd]; exact zero_pow (by omega)
  have hFlen: (F false).length≠(F true).length :=
    p3d σ hp ⟨false,hpos false false⟩ hlen k hk
  have htrace:=hs.2.2.2.2.1
  rw [add_zero] at htrace
  have ht: p12 F=(2:ℤ)^j:=by exact_mod_cast htrace.symm
  exact ⟨F,hFp,pz σ u hf k,hFlen,hFdet,j,hj,ht,ρ,hs⟩
def p0N (F: Bool → List Bool) (u: ℕ → Bool) (h: ℕ)
    (G: Bool → List Bool): Prop :=
  pb G ∧ p6 G u ∧
    ∀ i a,pe G i a=(2:ℤ)^h*pe F i a
lemma p1S (F: Bool → List Bool) (u: ℕ → Bool) (h: ℕ)
    (G: Bool → List Bool) (hg: p0N F u h G) (a: Bool) :
    (G a).length=2^h*(F a).length:=by
  apply apwInc_scaled_lengths F G (2^h) _ a
  intro i b
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg.2.2 i b
lemma p0O (F: Bool → List Bool) (u: ℕ → Bool)
    (ha: ¬ p0 u) (h k: ℕ) (G H: Bool → List Bool)
    (hg: p0N F u h G) (hh: p0N F u k H) :
    pA G H=pA H G :=
  p8z F G H u hg.2.1 hh.2.1 ha _ _ hg.2.2 hh.2.2
lemma apwScaledFixed_div_four (F: Bool → List Bool) (u: ℕ → Bool) (h: ℕ)
    (hh: 0<h) (G: Bool → List Bool) (hg: p0N F u (h+1) G) :
    ∀ i a,(2:ℤ)^2 ∣ pe G i a:=by
  intro i a
  rw [hg.2.2 i a,show h+1=(h-1)+2 by omega,pow_add]
  exact ⟨(2:ℤ)^(h-1)*pe F i a,by ring⟩
theorem apwScaledFixed_halve (F: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hf: p6 F u) (hu: p5 u)
    (ha: ¬ p0 u) (ρ lam: ℝ) (hs: pS F ρ lam 0)
    (L: ℕ) (hL: ∀ s: ℕ,∀ b: Bool,∃ i: ℕ,i<L ∧ u (s+i)=b)
    (hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      (∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)))
    (h: ℕ) (hh: 0<h) (hlarge: L≤2^h) (G: Bool → List Bool)
    (hg: p0N F u (h+1) G) :
    ∃ H: Bool → List Bool,p0N F u h H:=by
  have hdiv:=apwScaledFixed_div_four F u h hh G hg
  have hfour:=p1f G hdiv
  have hcount:=p2p G hdiv
  have hne:=ps G hg.1
  have hhalf (H: Bool → List Bool) (hHl: ∀ a,(H a).length=(G a).length/2) :
      ∀ a,(H a).length=2^h*(F a).length:=by
    intro a
    rw [hHl,p1S F u (h+1) G hg a,pow_succ]
    have he: (2:ℕ)^h*2*(F a).length=2*(2^h*(F a).length):=by ring
    rw [he]
    omega
  have hbuild (H: Bool → List Bool) (hHf: p6 H u)
      (hHl: ∀ a,(H a).length=(G a).length/2): p0N F u h H:=by
    have hl:=hhalf H hHl
    have hp: pb H:=by
      apply p2D H u hHf ha L hL
      intro a
      rw [hl]
      have hlen:=p0K F hF a
      have hmul:=Nat.mul_le_mul_left (2^h) (show 1≤(F a).length by omega)
      simp only [mul_one] at hmul
      omega
    refine ⟨hp,hHf,?_⟩
    intro i a
    have hinc:=p8I F H u hF hp hf hHf ρ lam hs (2^h) hl i a
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hinc
  rcases hcase with hsign | hzero
  · exact ⟨_,hbuild (p0f G) (p4f G u hg.2.1 hfour hcount hsign)
      (p1T G)⟩
  · have hmark: ¬ pD G:=fun hm =>
      p20 G hne hm u hg.2.1 hu ha hfour hzero
    exact ⟨_,hbuild (p0F G) (p5e G u hg.2.1 hne
      (fun a=>by have he:=hfour a; omega) hmark hzero) (p39 G)⟩
theorem p3W (F: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hf: p6 F u) (hu: p5 u)
    (ha: ¬ p0 u) (hd: pw F=0) (j: ℕ) (hj: 0<j)
    (ht: p12 F=(2:ℤ)^j) (ρ: ℝ) (hs: pS F ρ ((2:ℝ)^j) 0)
    (hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      (∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))) :
    ∃ K: ℕ,∀ h: ℕ,K≤h → ∃ G: Bool → List Bool,p0N F u h G:=by
  obtain ⟨L,hL,hcover⟩:=p4i u hu ha
  refine ⟨L+1,?_⟩
  have hdown (h d: ℕ) (hh: L+1≤h)
      (hex: ∃ G: Bool → List Bool,p0N F u (h+d) G) :
      ∃ G: Bool → List Bool,p0N F u h G:=by
    induction d with
    | zero=>simpa only [add_zero] using hex
    | succ d ih =>
      obtain ⟨G,hG⟩:=hex
      have hG': p0N F u ((h+d)+1) G:=by simpa only [Nat.add_succ] using hG
      have hp:=pU 2 (by decide) (h+d)
      exact ih (apwScaledFixed_halve F u hF hf hu ha ρ _ hs L hcover hcase (h+d)
        (by omega) (by omega) G hG')
  intro h hh
  have hge: h≤j*h:=by
    simpa only [one_mul] using Nat.mul_le_mul_right h (show 1≤j by omega)
  apply hdown h (j*h-h) hh
  refine ⟨p3 F (h+1),p0D F hF h,
    pz F u hf (h+1),?_⟩
  intro i a
  rw [show h+(j*h-h)=j*h by omega]
  exact apwRankOne_dyadic_power_inc F hd j ht h i a
def pB (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (W: List Bool): Prop :=
  (∀ x: ℤ → Bool,pK (pa F hF x) 0 W.length = W) ∧
  (∀ x y: ℤ → Bool,x 0 ≠ y 0 →
    pa F hF x (W.length:ℤ) ≠ pa F hF y (W.length:ℤ))
lemma apwIntWindow_length (x: ℤ → Bool) (a: ℤ) (n: ℕ) :
    (pK x a n).length = n:=pH _ _
lemma apwIntWindow_letter (x: ℤ → Bool) (a: ℤ) (n i: ℕ)
    (hi: i < (pK x a n).length) :
    (pK x a n)[i] = x (a+(i:ℤ)):=pO _ _ _ hi
lemma p2S (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (x: ℤ → Bool): pa F hF x 0 = pj F (x 0,0):=by
  have h:=p3j F hF x 0
  rwa [pW] at h
lemma p4I (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (k: ℕ) (hm: ∀ j < k,¬ pD (p0r F j)) (x: ℤ → Bool) :
    pa F hF x (k:ℤ) = pj (p0r F k) (x 0,0):=by
  have he:=p2H F hF k hm x 0
  rw [zero_add] at he
  rw [← he,p2S]
theorem p6f (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (u: ℕ → Bool) (hf: p6 F u) (hu: p5 u)
    (ha: ¬ p0 u): ∃ W: List Bool,pB F hF W:=by
  obtain ⟨x,hx,hxr⟩:=p0i u hu
  obtain ⟨k,hk,hm⟩:=p3g F hF u hu ha x
    (p5x F hF u hf hu x hx)
  let W:=pK (pa F hF (fun _=>false)) 0 k
  have hw: W.length = k:=apwIntWindow_length _ _ _
  refine ⟨W,?_,?_⟩
  · intro y
    rw [hw]
    apply apwIntWindow_congr
    intro i hi
    rw [zero_add,p4I F hF i (fun j hj=>hm j (by omega)) y,
      p4I F hF i (fun j hj=>hm j (by omega)) (fun _=>false)]
    exact p4P _ (hm i hi) _ _
  · intro y z hne
    rw [hw,p4I F hF k hm y,p4I F hF k hm z]
    intro he
    exact hne (hk he)
lemma p0y (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (W: List Bool) (hW: pB F hF W) (x: ℤ → Bool)
    (i: ℕ) (hi: i < W.length): pa F hF x (i:ℤ) = W[i]:=by
  have hh:=hW.1 x
  have hi': i < (pK (pa F hF x) 0 W.length).length:=by rwa [hh]
  have he:=List.getElem_of_eq hh hi'
  rw [apwIntWindow_letter,zero_add] at he
  exact he
lemma p5F (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (W: List Bool) (hW: pB F hF W) (x y: ℤ → Bool)
    (hne: x 0 ≠ y 0) (n: ℕ)
    (h: ∀ i: ℕ,i < n → pa F hF x (i:ℤ) = pa F hF y (i:ℤ)) :
    n ≤ W.length:=by
  by_contra hn
  exact hW.2 x y hne (h W.length (by omega))
lemma apwUniversalPrefix_unique (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (W V: List Bool) (hW: pB F hF W) (hV: pB F hF V): W=V:=by
  have hl (A B: List Bool) (hA: pB F hF A) (hB: pB F hF B) :
      A.length ≤ B.length:=by
    apply p5F F hF B hB (fun _=>false) (fun _=>true) (by decide) A.length
    intro i hi
    rw [p0y F hF A hA _ i hi,p0y F hF A hA _ i hi]
  have he: W.length=V.length:=le_antisymm (hl W V hW hV) (hl V W hV hW)
  calc
    W = pK (pa F hF (fun _=>false)) 0 W.length:=(hW.1 _).symm
    _ = pK (pa F hF (fun _=>false)) 0 V.length:=by rw [he]
    _ = V:=hV.1 _
lemma apwUniversalPrefix_fixed (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (u: ℕ → Bool) (hf: p6 F u) (W: List Bool)
    (hW: pB F hF W): W=pd u W.length:=by
  let x: ℤ → Bool:=fun i=>u i.toNat
  have hx: ∀ n: ℕ,x (n:ℤ)=u n:=by intro n; simp [x]
  apply p2f
  intro i hi
  rw [← p0y F hF W hW x i hi]
  exact p14 F hF u hf x hx i
lemma p4L (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (W: List Bool) (hW: pB F hF W): W=[] ↔ pD F:=by
  constructor
  · intro he a b hab
    by_contra hn
    have hh:=hW.2 (fun _=>a) (fun _=>b) hn
    rw [he,List.length_nil,Nat.cast_zero,p2S,p2S] at hh
    exact hh hab
  · intro hm
    by_contra hn
    have hp:=List.length_pos_iff.mpr hn
    have h₀:=p0y F hF W hW (fun _=>false) 0 hp
    have h₁:=p0y F hF W hW (fun _=>true) 0 hp
    rw [Nat.cast_zero,p2S] at h₀ h₁
    have he: false=true:=hm (h₀.trans h₁.symm)
    cases he
lemma p1Z (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (x: ℤ → Bool) (a: ℤ) (i: ℕ) :
    pa F hF x (p8 F x a+(i:ℤ)) =
      pa F hF (pN x a) (i:ℤ):=by
  have hw: p1d x (pN x a) a 0 (i+1):=by
    intro j hj
    simp [pN]
  have hl:=p32 F x hF a (i+1)
  have hh:=p7j F hF x (pN x a) a 0 (i+1) hw (i:ℤ)
    (by omega) (by omega)
  simpa only [pW,zero_add] using hh
lemma apwTwoImage_prefix_at_cut (F: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (x: ℤ → Bool) (a: ℤ) (n: ℕ) :
    pK (pa F hF x) (p8 F x a) n =
      pK (pa F hF (pN x a)) 0 n:=by
  unfold pK
  apply List.ext_getElem
  · simp only [pH]
  · intro i hi hj
    rw [pO,pO,zero_add]
    exact p1Z F hF x a i
lemma p2X (F G: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (hG: ∀ a,G a ≠ []): ∀ a,pA F G a ≠ [] :=
  fun a=>p3A F hF (G a) (hG a)
theorem p7k (F G: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (hG: ∀ a,G a ≠ []) (W V: List Bool)
    (hW: pB F hF W) (hV: pB G hG V) :
    pB (pA F G) (p2X F G hF hG)
      (pg F V ++ W):=by
  have hcomp (x: ℤ → Bool) :
      pa (pA F G) (p2X F G hF hG) x =
        pa F hF (pa G hG x) :=
    apwTwoImage_comp F G hF hG _ x
  have hb (x: ℤ → Bool) :
      p8 F (pa G hG x) (V.length:ℤ) = ((pg F V).length:ℤ):=by
    have he:=p2b F (pa G hG x) 0 V.length
    rwa [zero_add,pW,zero_add,hV.1 x] at he
  constructor
  · intro x
    rw [hcomp,List.length_append,p9c,zero_add]
    have hw:=p4h F hF (pa G hG x) 0 V.length
    rw [pW,hV.1 x] at hw
    rw [hw,← hb x,apwTwoImage_prefix_at_cut,hW.1]
  · intro x y hne
    have hv:=hV.2 x y hne
    have hs: pN (pa G hG x) (V.length:ℤ) 0 ≠
        pN (pa G hG y) (V.length:ℤ) 0:=by simpa [pN] using hv
    have hh:=hW.2 _ _ hs
    rw [← p1Z F hF (pa G hG x) (V.length:ℤ) W.length,
      ← p1Z F hF (pa G hG y) (V.length:ℤ) W.length,
      hb x,hb y] at hh
    rw [hcomp,hcomp,List.length_append,Nat.cast_add]
    exact hh
theorem p3e (F G: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (hG: ∀ a,G a ≠ []) (W V: List Bool)
    (hW: pB F hF W) (hV: pB G hG V)
    (hc: pA F G=pA G F): pg F V ++ W=pg G W ++ V:=by
  have h₀:=p7k F G hF hG W V hW hV
  have h₁:=p7k G F hG hF V W hV hW
  have he: pB (pA F G) (p2X F G hF hG)
      (pg G W ++ V):=by
    unfold pB at h₁ ⊢
    have hh (x: ℤ → Bool):=p7i _ _
      (p2X F G hF hG) (p2X G F hG hF) hc x
    exact ⟨fun x=>by rw [hh]; exact h₁.1 x,
      fun x y hn=>by rw [hh x,hh y]; exact h₁.2 x y hn⟩
  exact apwUniversalPrefix_unique _ _ _ _ h₀ he
lemma p0I {α: Type*} (A B C: List α)
    (hA: pI A C) (hB: pI B C) (hl: A.length ≤ B.length): pI A B:=by
  induction A generalizing B C with
  | nil=>exact ⟨B,by simp⟩
  | cons a A ih =>
    rcases B with _ | ⟨b,B⟩
    · simp at hl
    · obtain ⟨s,hs⟩:=hA
      obtain ⟨t,ht⟩:=hB
      have he: a :: (A++s) = b :: (B++t):=hs.symm.trans ht
      have hab: a=b:=(List.cons.inj he).1
      have htail: A++s=B++t:=(List.cons.inj he).2
      obtain ⟨v,hv⟩:=ih B (B++t) ⟨s,htail.symm⟩ ⟨t,rfl⟩ (by simpa using hl)
      exact ⟨v,by simp only [List.cons_append,← hab,hv]⟩
lemma p4Z {α: Type*} (A B C D: List α)
    (he: C++A=D++B) (hl: A.length ≤ B.length): ∃ t: List α,B=t++A:=by
  have hr: A.reverse++C.reverse=B.reverse++D.reverse:=by
    simpa only [List.reverse_append] using congrArg List.reverse he
  obtain ⟨v,hv⟩:=p0I A.reverse B.reverse (A.reverse++C.reverse)
    ⟨C.reverse,rfl⟩ ⟨D.reverse,hr⟩ (by simpa only [List.length_reverse] using hl)
  refine ⟨v.reverse,?_⟩
  simpa only [List.reverse_append,List.reverse_reverse] using congrArg List.reverse hv
lemma apwUniversalPrefix_suffix (F G: Bool → List Bool) (hF: ∀ a,F a ≠ [])
    (hG: ∀ a,G a ≠ []) (W V: List Bool)
    (hW: pB F hF W) (hV: pB G hG V)
    (hc: pA F G=pA G F) (hl: W.length ≤ V.length) :
    ∃ t: List Bool,V=t++W :=
  p4Z W V _ _ (p3e F G hF hG W V hW hV hc) hl
lemma p7h (F: Bool → List Bool) (ρ q: ℝ)
    (he: pV F ρ q) (w: List Bool) :
    ((pg F w).length:ℝ) = q*(w.length:ℝ)+
      (((F true).length:ℝ)-((F false).length:ℝ))*ph ρ w:=by
  have hav:=p0C F ρ q he
  have hc: ((w.count false):ℝ)+((w.count true):ℝ)=(w.length:ℝ):=by
    exact_mod_cast pM w
  rw [p0m]
  push_cast
  unfold ph
  linear_combination (w.length:ℝ)*hav + ((F false).length:ℝ)*hc
lemma p5b (F G: Bool → List Bool) (n: ℕ)
    (h: ∀ a,(G a).length=n*(F a).length) (w: List Bool) :
    (pg G w).length=n*(pg F w).length:=by
  rw [p0m,p0m,h,h]
  ring
lemma apwScaledFixed_discrep_zero (F: Bool → List Bool) (u: ℕ → Bool)
    (ρ q: ℝ) (hs: pS F ρ q 0) (h: ℕ) (G: Bool → List Bool)
    (hg: p0N F u h G) (w: List Bool): ph ρ (pg G w)=0:=by
  have hD (a: Bool): ph ρ (G a)=0*ph ρ [a]:=by
    have he:=hs.2.2.2.2.2.2.1 a
    have h₀: ((pe G false a):ℝ)=(2:ℝ)^h*(pe F false a:ℝ):=by exact_mod_cast hg.2.2 false a
    have h₁: ((pe G true a):ℝ)=(2:ℝ)^h*(pe F true a:ℝ):=by exact_mod_cast hg.2.2 true a
    rw [p3S] at he ⊢
    unfold pe at h₀ h₁
    push_cast at h₀ h₁
    rw [h₀,h₁]
    linear_combination (2:ℝ)^h*he
  rw [p6q G ρ 0 hD,zero_mul]
theorem apwRankOne_prefix_affine (F: Bool → List Bool) (u: ℕ → Bool)
    (hF: pb F) (hf: p6 F u) (ha: ¬ p0 u)
    (ρ q: ℝ) (hs: pS F ρ q 0) (h: ℕ) (G: Bool → List Bool)
    (hg: p0N F u h G) (W V: List Bool)
    (hW: pB F (ps F hF) W)
    (hV: pB G (ps G hg.1) V) :
    ph ρ V=ph ρ W ∧
    (q-1)*((V.length:ℝ)-(W.length:ℝ))=((2:ℝ)^h-1)*(pg F W).length:=by
  have hc:=p8z F F G u hf hg.2.1 ha 1 ((2:ℤ)^h)
    (fun i a=>by simp) hg.2.2
  have hw:=p3e F G _ _ W V hW hV hc
  have hd:=congrArg (ph ρ) hw
  rw [p1P,p1P,
    p6q F ρ 0 hs.2.2.2.2.2.2.1,zero_mul,
    apwScaledFixed_discrep_zero F u ρ q hs h G hg W,zero_add,zero_add] at hd
  refine ⟨hd.symm,?_⟩
  have hl:=congrArg List.length hw
  simp only [List.length_append] at hl
  rw [p5b F G (2^h) (p1S F u h G hg) W] at hl
  have hl': ((pg F V).length:ℝ)+(W.length:ℝ)=
      (2:ℝ)^h*((pg F W).length:ℝ)+(V.length:ℝ):=by exact_mod_cast hl
  have h₀:=p7h F ρ q hs.2.2.2.2.2.2.2 W
  have h₁:=p7h F ρ q hs.2.2.2.2.2.2.2 V
  rw [← hd] at h₁
  linear_combination hl' - h₁ + h₀
lemma p4a (G: Bool → List Bool) (hG: ∀ a,G a≠[])
    (u: ℕ → Bool) (hg: p6 G u) (W: List Bool)
    (hw: pB G hG W) (s i: ℕ) (hi: i<W.length) :
    u (p4 G u s+i)=W[i]:=by
  let x: ℤ → Bool:=fun j=>u j.toNat
  have hx: ∀ n: ℕ,x (n:ℤ)=u n:=by intro n; simp [x]
  have hb: p8 G x (s:ℤ)=(p4 G u s:ℤ):=by
    rw [p0M,funext hx]
  have he:=p1Z G hG x (s:ℤ) i
  rw [hb,← Nat.cast_add,p14 G hG u hg x hx] at he
  exact he.trans (p0y G hG W hw _ i hi)
lemma p3u (G: Bool → List Bool) (hG: ∀ a,G a≠[])
    (u: ℕ → Bool) (hg: p6 G u) (W: List Bool)
    (hw: pB G hG W) (s t: ℕ) :
    pc u u (p4 G u s) (p4 G u t) W.length:=by
  intro i hi
  rw [p4a G hG u hg W hw s i hi,
    p4a G hG u hg W hw t i hi]
lemma p34 (G: Bool → List Bool) (hG: ∀ a,G a≠[])
    (u: ℕ → Bool) (hg: p6 G u) (W: List Bool)
    (hw: pB G hG W) (s t L: ℕ) (hne: u s≠u t)
    (ha: pc u u (p4 G u s) (p4 G u t) L) :
    L≤W.length:=by
  let x: ℤ → Bool:=fun j=>u j.toNat
  have hx: ∀ n: ℕ,x (n:ℤ)=u n:=by intro n; simp [x]
  have hb (n: ℕ): p8 G x (n:ℤ)=(p4 G u n:ℤ):=by
    rw [p0M,funext hx]
  have ht (n i: ℕ): pa G hG (pN x (n:ℤ)) (i:ℤ)=
      u (p4 G u n+i):=by
    rw [← p1Z G hG x (n:ℤ) i,hb,← Nat.cast_add]
    exact p14 G hG u hg x hx _
  apply p5F G hG W hw (pN x (s:ℤ)) (pN x (t:ℤ))
  · simpa only [pN,zero_add,hx,add_zero] using hne
  · intro i hi
    rw [ht,ht]
    exact ha i hi
lemma p3N (u: ℕ → Bool) (s t L: ℕ)
    (hw: pc u u s t L) :
    p9 (fun i=>u (s+i)) true L = p9 (fun i=>u (t+i)) true L:=by
  unfold p9
  congr 1
  apply List.ext_getElem
  · simp only [pH]
  · intro i hi hj
    rw [pO,pO]
    exact hw i (by rwa [pH] at hi)
lemma p73 (G H: Bool → List Bool) (u: ℕ → Bool)
    (hg: p6 G u) (hh: p6 H u)
    (hG: ∀ a,G a≠[]) (hH: ∀ a,H a≠[])
    (hlen: ∀ a,(G a).length=2*(H a).length) (ha: ¬ p0 u)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))
    (V W: List Bool) (hv: pB G hG V) (hw: pB H hH W) :
    V.length≤2*W.length+2:=by
  obtain ⟨s,_,hs⟩:=pP u ha false 0
  obtain ⟨t,_,ht⟩:=pP u ha true 0
  have hn: u s≠u t:=by rw [hs,ht]; decide
  have hb:=p3P G H u 2 hlen
  have hag:=p3u G hG u hg V hv s t
  by_contra hbad
  have hw': pc u u (p4 H u s) (p4 H u t) (W.length+1):=by
    intro i hi
    change u (p4 H u s+i)=u (p4 H u t+i)
    rw [pZ u hr (p4 H u s+i),
      pZ u hr (p4 H u t+i)]
    have h₁:=hag (2*i+1) (by omega)
    have h₂:=hag (2*i+2) (by omega)
    rw [hb,hb] at h₁ h₂
    rw [show 2*(p4 H u s+i)+1=2*p4 H u s+(2*i+1) by omega,
      show 2*(p4 H u t+i)+1=2*p4 H u t+(2*i+1) by omega,
      show 2*(p4 H u s+i)+2=2*p4 H u s+(2*i+2) by omega,
      show 2*(p4 H u t+i)+2=2*p4 H u t+(2*i+2) by omega,h₁,h₂]
  have h:=p34 H hH u hh W hw s t _ hn hw'
  omega
lemma p6g (G H: Bool → List Bool) (u: ℕ → Bool)
    (hg: p6 G u) (hh: p6 H u)
    (hG: ∀ a,G a≠[]) (hH: ∀ a,H a≠[])
    (hlen: ∀ a,(G a).length=2*(H a).length) (ha: ¬ p0 u)
    (he: ∀ a,(H a).length%2=0) (hc: ∀ a,(G a).count true%2=0)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (V W: List Bool) (hv: pB G hG V) (hw: pB H hH W) :
    V.length≤2*W.length:=by
  obtain ⟨s,_,hs⟩:=pP u ha false 0
  obtain ⟨t,_,ht⟩:=pP u ha true 0
  have hn: u s≠u t:=by rw [hs,ht]; decide
  have hb:=p3P G H u 2 hlen
  have hag:=p3u G hG u hg V hv s t
  have hbit (n i: ℕ): bit u (p4 H u n+i) = (i:F2)+
      (p9 (fun j=>u (p4 G u n+j)) true (2*i+1):F2):=by
    rw [p3D u hr,show 2*(p4 H u n+i)+1=
      p4 G u n+(2*i+1) by rw [hb]; omega,
      p4z,Nat.cast_add,Nat.cast_add,
      p1N _ (p98 H u he n),
      p1N _ (p7g G u hg hc n),zero_add,zero_add]
  by_contra hbad
  have hw': pc u u (p4 H u s) (p4 H u t) (W.length+1):=by
    intro i hi
    apply apwEncodeBit_injective
    change bit u (p4 H u s+i)=bit u (p4 H u t+i)
    rw [hbit,hbit,p3N u _ _ (2*i+1) (fun j hj=>hag j (by omega))]
  have h:=p34 H hH u hh W hw s t _ hn hw'
  omega
structure ApwPrefixTower (F: Bool → List Bool) (u: ℕ → Bool) where
  K: ℕ
  hK: 2≤K
  G: ℕ → Bool → List Bool
  W: ℕ → List Bool
  scaled: ∀ n,p0N F u (K+n) (G n)
  pref: ∀ n,pB (G n) (ps (G n) (scaled n).1) (W n)
lemma p8E (F: Bool → List Bool) (u: ℕ → Bool)
    (hu: p5 u) (ha: ¬ p0 u)
    (hex: ∃ K: ℕ,∀ h: ℕ,K≤h → ∃ G: Bool → List Bool,p0N F u h G) :
    Nonempty (ApwPrefixTower F u):=by
  classical
  obtain ⟨K,hK⟩:=hex
  have he (n: ℕ):=hK (K+2+n) (by omega)
  choose G hG using he
  have hw (n: ℕ):=p6f (G n) (ps _ (hG n).1)
    u (hG n).2.1 hu ha
  choose W hW using hw
  exact ⟨⟨K+2,by omega,G,W,hG,hW⟩⟩
lemma p0k (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (n: ℕ) (a: Bool) :
    (T.G (n+1) a).length=2*(T.G n a).length:=by
  rw [p1S F u _ _ (T.scaled (n+1)),
    p1S F u _ _ (T.scaled n),show T.K+(n+1)=(T.K+n)+1 by omega,pow_succ]
  ring
lemma p1Y (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (n: ℕ): ∀ i a,(2:ℤ)^2 ∣ pe (T.G n) i a:=by
  intro i a
  rw [(T.scaled n).2.2,show T.K+n=(T.K+n-2)+2 by have:=T.hK; omega,pow_add]
  exact ⟨(2:ℤ)^(T.K+n-2)*pe F i a,by ring⟩
lemma p1F (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (n: ℕ): T.W n=pd u (T.W n).length :=
  apwUniversalPrefix_fixed _ _ u (T.scaled n).2.1 _ (T.pref n)
lemma apwPrefixTower_suffix (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u) (n k: ℕ)
    (hl: (T.W n).length≤(T.W k).length): ∃ v: List Bool,T.W k=v++T.W n :=
  apwUniversalPrefix_suffix _ _ _ _ _ _ (T.pref n) (T.pref k)
    (p0O F u ha _ _ _ _ (T.scaled n) (T.scaled k)) hl
theorem p8D (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (hF: pb F) (hf: p6 F u)
    (hu: p5 u) (ha: ¬ p0 u)
    (ρ q: ℝ) (hs: pS F ρ q 0) :
    ∃ z c: ℕ,(∀ n,(T.W n).length=(T.W 0).length+(2^n-1)*z) ∧
      (∀ n,(T.W n).count true=(T.W 0).count true+(2^n-1)*c) ∧
      (T.W 0≠[] → 0<z) ∧ (∀ n,ph ρ (T.W n)=ph ρ (T.W 0)):=by
  obtain ⟨W,hW⟩:=p6f F (ps F hF) u hf hu ha
  have h (n: ℕ):=apwRankOne_prefix_affine F u hF hf ha ρ q hs (T.K+n) _ (T.scaled n) W _ hW (T.pref n)
  have hq: 0<q-1:=by linarith [hs.2.2.1]
  have hL: 0≤((pg F W).length:ℝ):=by positivity
  have h₀:=(h 0).2
  have h₁:=(h 1).2
  rw [Nat.add_zero] at h₀
  rw [pow_succ] at h₁
  have hstep: (q-1)*((T.W 1).length-(T.W 0).length:ℝ) =
      (2:ℝ)^T.K*((pg F W).length:ℝ):=by
    linear_combination h₁-h₀
  have hm: (T.W 0).length≤(T.W 1).length:=by
    by_contra hn
    have hlt: ((T.W 1).length:ℝ)<(T.W 0).length:=by exact_mod_cast (show (T.W 1).length < (T.W 0).length by omega)
    have hneg: (q-1)*((T.W 1).length-(T.W 0).length:ℝ)<0 :=
      mul_neg_of_pos_of_neg hq (sub_neg.mpr hlt)
    rw [hstep] at hneg
    have hp: 0≤(2:ℝ)^T.K*((pg F W).length:ℝ):=by positivity
    linarith
  let z:=(T.W 1).length-(T.W 0).length
  have hz': ((T.W 1).length:ℝ)=(T.W 0).length+z:=by
    have e: (T.W 1).length=(T.W 0).length+z:=by dsimp [z]; omega
    exact_mod_cast e
  have hlen (n: ℕ): (T.W n).length=(T.W 0).length+(2^n-1)*z:=by
    have he:=(h n).2
    rw [pow_add] at he
    have he': (q-1)*(((T.W n).length:ℝ)-(T.W 0).length-
        ((2:ℝ)^n-1)*(z:ℝ))=0:=by
      rw [hz'] at hstep
      linear_combination he-h₀-((2:ℝ)^n-1)*hstep
    have hx:=(mul_eq_zero.mp he').resolve_left (ne_of_gt hq)
    have hp: 1≤(2:ℕ)^n:=by have:=pU 2 (by decide) n; omega
    have hc: ((2^n-1:ℕ):ℝ)=(2:ℝ)^n-1:=by rw [Nat.cast_sub hp,Nat.cast_pow]; norm_num
    have hreal: ((T.W n).length:ℝ)=((T.W 0).length:ℝ)+((2^n-1:ℕ):ℝ)*(z:ℝ):=by rw [hc]; linarith
    exact_mod_cast hreal
  have hD (n: ℕ): ph ρ (T.W n)=ph ρ (T.W 0):=(h n).1.trans (h 0).1.symm
  have hpref: pI (T.W 0) (T.W 1):=by
    rw [p1F F u T 0,p1F F u T 1]
    exact p8u u hm
  obtain ⟨v,hv⟩:=hpref
  have hcmono: (T.W 0).count true≤(T.W 1).count true:=by rw [hv,List.count_append]; omega
  let c:=(T.W 1).count true-(T.W 0).count true
  have hc': ((T.W 1).count true:ℝ)=(T.W 0).count true+c:=by
    have e: (T.W 1).count true=(T.W 0).count true+c:=by dsimp [c]; omega
    exact_mod_cast e
  have hcr: (c:ℝ)=ρ*(z:ℝ):=by
    have hd:=hD 1
    unfold ph at hd
    rw [hc',hz'] at hd
    linarith
  refine ⟨z,c,hlen,?_,?_,hD⟩
  · intro n
    have he: ((T.W n).count true:ℝ)=((T.W 0).count true:ℝ)+((2^n-1:ℕ):ℝ)*(c:ℝ):=by
      rw [hcr]
      have hlen': ((T.W n).length:ℝ)=((T.W 0).length:ℝ)+((2^n-1:ℕ):ℝ)*(z:ℝ):=by exact_mod_cast hlen n
      have hd':=hD n
      unfold ph at hd'
      rw [hlen'] at hd'
      linear_combination hd'
    exact_mod_cast he
  · intro hn
    by_contra hzero
    have hz0: z=0:=by omega
    have hzz: ((T.W 1).length:ℝ)=(T.W 0).length:=by rw [hz',hz0]; simp
    rw [hzz,sub_self,mul_zero] at hstep
    have hWL: (pg F W).length=0:=by
      have e:=(mul_eq_zero.mp hstep.symm).resolve_left (by positivity: (2:ℝ)^T.K≠0)
      exact_mod_cast e
    have hWe: W=[]:=by
      have he:=p4k F (ps F hF) W
      exact List.length_eq_zero_iff.mp (by omega)
    have hbase:=h₀
    rw [hWe,p0w,List.length_nil,Nat.cast_zero,sub_zero,mul_zero] at hbase
    have hm0:=(mul_eq_zero.mp hbase).resolve_left (ne_of_gt hq)
    have hm0': (T.W 0).length=0:=by exact_mod_cast hm0
    exact hn (List.length_eq_zero_iff.mp hm0')
lemma apwPrefixTower_zero_bound (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)) (n: ℕ) :
    (T.W (n+1)).length≤2*(T.W n).length+2 :=
  p73 _ _ u (T.scaled (n+1)).2.1 (T.scaled n).2.1 _ _
    (p0k F u T n) ha hr _ _ (T.pref (n+1)) (T.pref n)
lemma p56 (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) (n: ℕ) :
    (T.W (n+1)).length≤2*(T.W n).length:=by
  apply p6g _ _ u (T.scaled (n+1)).2.1 (T.scaled n).2.1 _ _
    (p0k F u T n) ha _ _ hr _ _ (T.pref (n+1)) (T.pref n)
  · intro a
    have h:=p1f _ (p1Y F u T n) a
    omega
  · exact p2p _ (p1Y F u T (n+1))
lemma p30 (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u) (n k: ℕ)
    (hl: (T.W n).length≤(T.W k).length) :
    pc u u 0 ((T.W k).length-(T.W n).length) (T.W n).length:=by
  obtain ⟨v,hv⟩:=apwPrefixTower_suffix F u T ha n k hl
  have hvl: v.length=(T.W k).length-(T.W n).length:=by
    have he:=congrArg List.length hv
    simp only [List.length_append] at he
    omega
  intro i hi
  have hj: v.length+i<(T.W k).length:=by omega
  have e:=List.getElem_of_eq hv hj
  simp only [List.getElem_append_right (show v.length≤v.length+i by omega),
    show v.length+i-v.length=i by omega] at e
  have h₁: (T.W n)[i]=u i:=by
    have he:=List.getElem_of_eq (p1F F u T n) hi
    rwa [pO] at he
  have h₂: (T.W k)[v.length+i]=u (v.length+i):=by
    have he:=List.getElem_of_eq (p1F F u T k) hj
    rwa [pO] at he
  rw [h₁,h₂] at e
  simpa only [zero_add,hvl] using e.symm
lemma p5E (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u) (n: ℕ)
    (hl: (T.W 0).length≤(T.W n).length) (d: ℕ) (hd: d≤(T.W 0).length) :
    p9 u true (T.W n).length + p9 u true ((T.W 0).length-d) =
      p9 u true ((T.W n).length-d)+p9 u true (T.W 0).length:=by
  have hw:=p30 F u T ha 0 n hl
  have h': pc u u ((T.W 0).length-d) ((T.W n).length-d) d:=by
    intro i hi
    have h:=hw ((T.W 0).length-d+i) (by omega)
    rw [zero_add,show (T.W n).length-(T.W 0).length+((T.W 0).length-d+i)=
      (T.W n).length-d+i by omega] at h
    exact h
  have he:=p3N u _ _ _ h'
  have h₀:=p4z u ((T.W 0).length-d) d
  have h₁:=p4z u ((T.W n).length-d) d
  rw [show (T.W 0).length-d+d=(T.W 0).length by omega] at h₀
  rw [show (T.W n).length-d+d=(T.W n).length by omega] at h₁
  omega
lemma p1o (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (n: ℕ) :
    p9 u true (T.W n).length=(T.W n).count true:=by
  unfold p9
  rw [← p1F F u T n]
theorem p7S (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))
    (z c: ℕ) (hz: 0<z)
    (hm: ∀ n,(T.W n).length=(T.W 0).length+(2^n-1)*z)
    (hc: ∀ n,(T.W n).count true=(T.W 0).count true+(2^n-1)*c) :
    z=(T.W 0).length+2:=by
  have h₀:=apwPrefixTower_zero_bound F u T ha hr 0
  have hm₁:=hm 1
  have hm₂:=hm 2
  have hc₁:=hc 1
  have hc₂:=hc 2
  norm_num at hm₁ hm₂ hc₁ hc₂ h₀
  have hupper: z≤(T.W 0).length+2:=by omega
  by_contra hn
  have hlow: z≤(T.W 0).length+1:=by omega
  let d:=(T.W 0).length+1-z
  have hd: d≤(T.W 0).length:=by dsimp [d]; omega
  have h₁:=p5E F u T ha 1 (by omega) d hd
  have h₂:=p5E F u T ha 2 (by omega) d hd
  rw [p1o F u T 1,p1o F u T 0] at h₁
  rw [p1o F u T 2,p1o F u T 0] at h₂
  have hA: (T.W 1).length-d=2*z-1:=by dsimp [d]; omega
  have hB: (T.W 2).length-d=4*z-1:=by dsimp [d]; omega
  rw [hA] at h₁
  rw [hB] at h₂
  have hp:=p1M u h0 hr (2*z-1)
  rw [show 2*(2*z-1)+1=4*z-1 by omega] at hp
  omega
theorem apwPrefixTower_signed_marked (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (z: ℕ) (hm: ∀ n,(T.W n).length=(T.W 0).length+(2^n-1)*z)
    (hz: T.W 0≠[] → 0<z): ∀ n,pD (T.G n):=by
  have hzero: T.W 0=[]:=by
    by_contra hn
    have hp:=hz hn
    have hb:=p56 F u T ha hr 0
    have h₁:=hm 1
    norm_num at hb h₁
    have hle: z≤(T.W 0).length:=by omega
    have hbig (n: ℕ): 2^n*z≤(T.W n).length:=by
      rw [hm n]
      have hpow: 1≤(2:ℕ)^n:=by have:=pU 2 (by decide) n; omega
      have he: (2:ℕ)^n*z=(2^n-1)*z+z:=by
        calc
          (2:ℕ)^n*z = (2^n-1+1)*z:=by congr 1; omega
          _ = (2^n-1)*z+z:=by rw [Nat.add_mul,one_mul]
      omega
    have hdiff (n: ℕ): (T.W (n+1)).length=(T.W n).length+2^n*z:=by
      rw [hm (n+1),hm n,pow_succ]
      have hpow: 1≤(2:ℕ)^n:=by have:=pU 2 (by decide) n; omega
      have he: ((2:ℕ)^n*2-1)*z=(2^n-1)*z+2^n*z:=by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hper (n i: ℕ) (hi: i<2^n*z): u i=u (i%z):=by
      induction n generalizing i with
      | zero =>
        have hi': i<z:=by simpa using hi
        rw [Nat.mod_eq_of_lt hi']
      | succ n ih =>
        let p:=2^n*z
        have hi': i<2*p:=by
          rw [pow_succ] at hi
          dsimp [p]
          nlinarith only [hi]
        by_cases hh: i<p
        · exact ih i hh
        · have hs:=p30 F u T ha n (n+1) (by rw [hdiff]; omega)
          have hs':=hs (i-p) (by have hbig':=hbig n; change p≤(T.W n).length at hbig'; omega)
          have he: (T.W (n+1)).length-(T.W n).length=p:=by rw [hdiff]; dsimp [p]; omega
          rw [zero_add,he,show p+(i-p)=i by omega] at hs'
          have hm': i%z=(i-p)%z:=by
            have hmod: p%z=0:=by simp [p,Nat.mul_mod]
            calc
              i%z = ((i-p)+p)%z:=by congr 1; omega
              _ = (i-p)%z:=by rw [Nat.add_mod,hmod,add_zero,Nat.mod_mod]
          rw [← hs',hm']
          exact ih (i-p) (by omega)
    apply ha
    refine ⟨0,z,hp,?_⟩
    intro i _
    let n:=i+z+1
    have hn': n+1≤(2:ℕ)^n:=pU 2 (by decide) n
    have hmul:=Nat.mul_le_mul_left (2^n) (show 1≤z by omega)
    simp only [mul_one] at hmul
    have hsmall: i+z<n+1:=by dsimp [n]; omega
    have hi: i+z<2^n*z:=by omega
    rw [hper n (i+z) hi,hper n i (by omega),Nat.add_mod]
    simp
  have hm0: (T.W 0).length=0:=by simp [hzero]
  have hb:=p56 F u T ha hr 0
  change (T.W 1).length≤2*(T.W 0).length at hb
  rw [hm0,mul_zero] at hb
  have h₁: (T.W 1).length=z:=by simpa [hm0] using hm 1
  have hz0: z=0:=by omega
  intro n
  have he: T.W n=[]:=List.length_eq_zero_iff.mp (by rw [hm,hm0,hz0]; simp)
  exact (p4L _ _ _ (T.pref n)).mp he
lemma apwPrefixTower_head_identity (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (n: ℕ) (hm: pD (T.G n)) (a: Bool) :
    pj (T.G n) (a,0)=a:=by
  have h:=p3B (T.G n) (ps _ (T.scaled n).1)
    u (T.scaled n).2.1 0
  rw [p0B] at h
  by_cases he: a=u 0
  · rw [he,← h]
  · have hn: pj (T.G n) (a,0)≠u 0:=by
      intro e
      apply he
      apply hm
      exact e.trans h
    generalize u 0=b at he hn
    generalize pj (T.G n) (a,0)=c at hn ⊢
    cases a <;> cases b <;> cases c <;> simp_all
lemma p1y (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) (n: ℕ) (a: Bool) :
    pj (T.G n) (a,(T.G n a).length-1) =
      !(pj (T.G (n+1)) (a,(T.G (n+1) a).length-1)):=by
  let H:=T.G n
  let G:=T.G (n+1)
  have hH:=(T.scaled n).2.1
  have hG:=(T.scaled (n+1)).2.1
  have hlen:=p0k F u T n
  change ∀ a,(G a).length=2*(H a).length at hlen
  have hfourH:=p1f H (p1Y F u T n)
  have hcountG:=p2p G (p1Y F u T (n+1))
  have he (b: Bool): (H b).length%2=0:=by have:=hfourH b; omega
  obtain ⟨s,_,hs⟩:=pP u ha a 0
  let j:=(H (u s)).length-1
  let k:=(G (u s)).length-1
  have hj0:=p0K H (T.scaled n).1 (u s)
  have hk0:=p0K G (T.scaled (n+1)).1 (u s)
  have hj: j<(H (u s)).length:=by dsimp [j]; omega
  have hk: k<(G (u s)).length:=by dsimp [k]; omega
  have hkj: k=2*j+1:=by have:=hlen (u s); dsimp [j,k]; omega
  have hjodd: (j:F2)=1:=by
    have hje: j+1=(H (u s)).length:=by dsimp [j]; omega
    have hcast: ((j+1:ℕ):F2)=0:=by rw [hje]; exact p1N _ (he _)
    rw [Nat.cast_add,Nat.cast_one] at hcast
    calc
      (j:F2) = ((j:F2)+1)+1:=by rw [add_assoc,p1s,add_zero]
      _ = 1:=by rw [hcast,zero_add]
  have hb:=p3P G H u 2 hlen
  have htotal:=p7g G u hG hcountG (s+1)
  have hpos: p4 G u (s+1)=p4 G u s+k+1:=by
    rw [px]
    dsimp [k]; omega
  rw [hpos] at htotal
  have hcast:=p1N _ htotal
  rw [p5w] at hcast
  have hsum: (p9 u true (p4 G u s+k):F2)=bit u (p4 G u s+k):=by
    calc
      (p9 u true (p4 G u s+k):F2) =
          ((p9 u true (p4 G u s+k):F2)+bit u (p4 G u s+k))+bit u (p4 G u s+k):=by
            rw [add_assoc,p1s,add_zero]
      _ = bit u (p4 G u s+k):=by rw [hcast,zero_add]
  have hbit:=p3D u hr (p4 H u s+j)
  rw [show 2*(p4 H u s+j)+1=p4 G u s+k by rw [hb,hkj]; omega,
    Nat.cast_add,p1N _ (p98 H u he s),zero_add,hjodd,hsum] at hbit
  have hbool: u (p4 H u s+j)= !(u (p4 G u s+k)):=by
    unfold bit at hbit
    generalize u (p4 H u s+j)=b at hbit ⊢
    generalize u (p4 G u s+k)=c at hbit ⊢
    cases b <;> cases c <;> simp_all
  rw [← p1e H u hH s j hj,← p1e G u hG s k hk] at hbool
  dsimp [j,k] at hbool
  rw [hs] at hbool
  exact hbool
lemma apwRank_period_window (x: ℕ → Bool) (p: ℕ)
    (hp: ∀ i,x (i+p)=x i) (s: ℕ) :
    p9 (fun i=>x (s+i)) true p=p9 x true p:=by
  induction s with
  | zero=>simp
  | succ s ih =>
    let y: ℕ → Bool:=fun i=>x (s+i)
    have h₀:=p4z y 1 p
    have h₁:=pY y true p
    have h₂:=pY y true 0
    have he: y p=y 0:=by simpa [y] using hp s
    have hzero: p9 y true 0=0:=by simp [p9,pd]
    have hfirst: p9 y true 1=(if y 0=true then 1 else 0):=by
      simpa only [Nat.zero_add,hzero] using h₂
    rw [show 1+p=p+1 by omega,h₁,hfirst,he] at h₀
    have hshift: (fun i=>y (1+i))=(fun i=>x (s.succ+i)):=by
      funext i
      dsimp [y]
      congr 1
      omega
    rw [hshift] at h₀
    change p9 y true p=p9 x true p at ih
    change p9 (fun i=>x (s.succ+i)) true p=p9 x true p
    omega
lemma apwPeriod_sum_last (x y: ℕ → Bool) (p q: ℕ) (hp: 0<p) (hq: 0<q)
    (hx: ∀ i,x (i+p)=x i) (hy: ∀ i,y (i+q)=y i)
    (ha: ∀ i,i<p+q-1 → x i=y i): x (p+q-1)=y (p+q-1):=by
  have hs: pc x x 0 q (p-1):=by
    intro i hi
    rw [zero_add,show q+i=i+q by omega,ha i (by omega),ha (i+q) (by omega),hy]
  have hr:=p3N x 0 q (p-1) hs
  simp only [zero_add] at hr
  have hfull:=apwRank_period_window x p hx q
  have h₀:=pY x true (p-1)
  have h₁:=pY (fun i=>x (q+i)) true (p-1)
  rw [show p-1+1=p by omega] at h₀ h₁
  have he: x (q+(p-1))=x (p-1):=by
    generalize e₀: x (p-1)=a at h₀ ⊢
    generalize e₁: x (q+(p-1))=b at h₁ ⊢
    cases a <;> cases b <;> simp_all <;> omega
  rw [show p+q-1=q+(p-1) by omega,he,show q+(p-1)=(p-1)+q by omega,hy]
  exact ha (p-1) (by omega)
lemma p9i (G: Bool → List Bool) (hG: ∀ a,G a≠[])
    (W: List Bool) (hw: pB G hG W)
    (hfour: ∀ a,(G a).length%4=0) :
    W.length+2 ≠ (G false).length+(G true).length:=by
  intro he
  let p:=(G false).length/4
  let q:=(G true).length/4
  have hp: 4*p=(G false).length:=by dsimp [p]; have:=hfour false; omega
  have hq: 4*q=(G true).length:=by dsimp [q]; have:=hfour true; omega
  have hp0: 0<p:=by have:=List.length_pos_iff.mpr (hG false); omega
  have hq0: 0<q:=by have:=List.length_pos_iff.mpr (hG true); omega
  let x: ℕ → Bool:=fun i=>pa G hG (fun _=>false) ((4*i+2:ℕ):ℤ)
  let y: ℕ → Bool:=fun i=>pa G hG (fun _=>true) ((4*i+2:ℕ):ℤ)
  have hx: ∀ i,x (i+p)=x i:=by
    intro i
    change pa G hG (fun _=>false) ((4*(i+p)+2:ℕ):ℤ) =
      pa G hG (fun _=>false) ((4*i+2:ℕ):ℤ)
    have hi: ((4*(i+p)+2:ℕ):ℤ)=((4*i+2:ℕ):ℤ)+((G false).length:ℤ):=by omega
    exact (congrArg (pa G hG (fun _=>false)) hi).trans
      (p33 G hG false ((4*i+2:ℕ):ℤ))
  have hy: ∀ i,y (i+q)=y i:=by
    intro i
    change pa G hG (fun _=>true) ((4*(i+q)+2:ℕ):ℤ) =
      pa G hG (fun _=>true) ((4*i+2:ℕ):ℤ)
    have hi: ((4*(i+q)+2:ℕ):ℤ)=((4*i+2:ℕ):ℤ)+((G true).length:ℤ):=by omega
    exact (congrArg (pa G hG (fun _=>true)) hi).trans
      (p33 G hG true ((4*i+2:ℕ):ℤ))
  have ha: ∀ i,i<p+q-1 → x i=y i:=by
    intro i hi
    have hj: 4*i+2<W.length:=by omega
    exact (p0y G hG W hw (fun _=>false) (4*i+2) hj).trans
      (p0y G hG W hw (fun _=>true) (4*i+2) hj).symm
  have h:=apwPeriod_sum_last x y p q hp0 hq0 hx hy ha
  change pa G hG (fun _=>false) ((4*(p+q-1)+2:ℕ):ℤ) =
    pa G hG (fun _=>true) ((4*(p+q-1)+2:ℕ):ℤ) at h
  have hj: ((4*(p+q-1)+2:ℕ):ℤ)=(W.length:ℤ):=by omega
  have hf:=congrArg (pa G hG (fun _=>false)) hj
  have ht:=congrArg (pa G hG (fun _=>true)) hj
  exact hw.2 (fun _=>false) (fun _=>true) (by decide) (hf.symm.trans (h.trans ht))
lemma p6N (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (n: ℕ) (hm: (T.W (n+1)).length=2*(T.W n).length+2) :
    p9 u true ((T.W n).length+2)+(T.W n).count true=(T.W (n+1)).count true:=by
  have hw:=p30 F u T ha n (n+1) (by omega)
  rw [hm,show 2*(T.W n).length+2-(T.W n).length=(T.W n).length+2 by omega] at hw
  have hr:=p3N u 0 ((T.W n).length+2) (T.W n).length hw
  simp only [zero_add] at hr
  rw [p1o F u T n] at hr
  have he:=p4z u ((T.W n).length+2) (T.W n).length
  rw [show (T.W n).length+2+(T.W n).length=(T.W (n+1)).length by omega,
    p1o F u T (n+1),← hr] at he
  omega
lemma p7T (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2))
    (z c: ℕ) (hz: z=(T.W 0).length+2)
    (hm: ∀ n,(T.W n).length=(T.W 0).length+(2^n-1)*z)
    (hc: ∀ n,(T.W n).count true=(T.W 0).count true+(2^n-1)*c) :
    (T.W 1).count true=2*(T.W 0).count true+1:=by
  have hm₁:=hm 1
  have hm₂:=hm 2
  have hm₃:=hm 3
  have hc₁:=hc 1
  have hc₂:=hc 2
  have hc₃:=hc 3
  norm_num at hm₁ hm₂ hm₃ hc₁ hc₂ hc₃
  have hstep₁: (T.W 2).length=2*(T.W 1).length+2:=by omega
  have hstep₂: (T.W 3).length=2*(T.W 2).length+2:=by omega
  have hgap₁:=p6N F u T ha 1 hstep₁
  have hgap₂:=p6N F u T ha 2 hstep₂
  let m₁:=(T.W 1).length
  let m₂:=(T.W 2).length
  have hp:=p1M u h0 hr (m₁+1)
  have he: 2*(m₁+1)+1=m₂+1:=by dsimp [m₁,m₂]; omega
  rw [he] at hp
  have r₁:=pY u true m₁
  have r₁':=pY u true (m₁+1)
  have r₂:=pY u true m₂
  have r₂':=pY u true (m₂+1)
  have hr₁: p9 u true m₁=(T.W 1).count true:=p1o F u T 1
  have hr₂: p9 u true m₂=(T.W 2).count true:=p1o F u T 2
  change p9 u true (m₁+2)+(T.W 1).count true=(T.W 2).count true at hgap₁
  change p9 u true (m₂+2)+(T.W 2).count true=(T.W 3).count true at hgap₂
  rw [show m₁+1+1=m₁+2 by omega] at r₁'
  rw [show m₂+1+1=m₂+2 by omega] at r₂'
  cases e₁: u m₁ <;> cases e₁': u (m₁+1) <;>
    cases e₂: u m₂ <;> cases e₂': u (m₂+1) <;>
    simp [e₁,e₁',e₂,e₂'] at r₁ r₁' r₂ r₂' <;> omega
theorem p8F (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (hF: pb F) (hf: p6 F u)
    (hu: p5 u) (ha: ¬ p0 u)
    (ρ q: ℝ) (hs: pS F ρ q 0) (h0: u 0=true)
    (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)): False:=by
  have hfour:=p1f _ (p1Y F u T 0)
  have hne: T.W 0≠[]:=by
    intro he
    have hn:=ps (T.G 0) (T.scaled 0).1
    exact p20 (T.G 0) hn
      ((p4L (T.G 0) hn (T.W 0) (T.pref 0)).mp he)
      u (T.scaled 0).2.1 hu ha hfour hr
  obtain ⟨z,c,hm,hc,hz,_⟩:=p8D F u T hF hf hu ha ρ q hs
  have hz':=p7S F u T ha h0 hr z c (hz hne) hm hc
  have hg:=p7T F u T ha h0 hr z c hz' hm hc
  have hm₁:=hm 1
  norm_num at hm₁
  have hl₁: (T.W 1).length=2*(T.W 0).length+2:=by omega
  have hf₀:=pM (T.W 0)
  have hf₁:=pM (T.W 1)
  have hcount: (T.W 1).count false=2*(T.W 0).count false+1:=by omega
  have hcomm:=p3e (T.G 0) (T.G 1) _ _ _ _ (T.pref 0) (T.pref 1)
    (p0O F u ha _ _ _ _ (T.scaled 0) (T.scaled 1))
  have hlen:=congrArg List.length hcomm
  simp only [List.length_append] at hlen
  rw [p5b (T.G 0) (T.G 1) 2 (p0k F u T 0),
    p0m,p0m,hg,hcount,hl₁] at hlen
  have he: (T.W 0).length+2=(T.G 0 false).length+(T.G 0 true).length:=by nlinarith only [hlen]
  exact p9i _ _ _ (T.pref 0) hfour he
def p0c (w: List Bool) (i: ℕ): Bool :=
  if h: i < w.length then w[i] else false
lemma apwWordAt_eq (w: List Bool) (i: ℕ) (hi: i<w.length) :
    p0c w i=w[i]:=by simp [p0c,hi]
lemma apwWordAt_prefix (A B: List Bool) (h: pI A B) (i: ℕ)
    (hi: i<A.length): p0c A i=p0c B i:=by
  rw [apwWordAt_eq A i hi,apwWordAt_eq B i (lt_of_lt_of_le hi (wordPrefix_length h))]
  exact p7I h i hi _
lemma p85 (A B: List Bool) (i: ℕ) (hi: i<B.length) :
    p0c (A++B) (A.length+i)=p0c B i:=by
  rw [apwWordAt_eq _ _ (by simp only [List.length_append]; omega),apwWordAt_eq B i hi]
  simp only [List.getElem_append_right (show A.length≤A.length+i by omega),
    show A.length+i-A.length=i by omega]
lemma p7l {α: Type*} (A B: List α)
    (h: pI A B) (hl: A.length=B.length): A=B:=by
  obtain ⟨v,hv⟩:=h
  have hv':=congrArg List.length hv
  simp only [List.length_append] at hv'
  have he: v=[]:=List.length_eq_zero_iff.mp (by omega)
  simpa only [he,List.append_nil] using hv.symm
lemma p61 {α: Type*} (A B C: List α)
    (h: pI (A++B) (A++C)): pI B C:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨v,?_⟩
  have he: A++C=A++(B++v):=by simpa only [List.append_assoc] using hv
  exact List.append_cancel_left he
def p03 (F: Bool → List Bool) (a: Bool): Bool :=
  pj F (a,(F a).length-1)
lemma p0J (F: Bool → List Bool) (a: Bool) :
    p03 F a=p0c (F a) ((F a).length-1):=rfl
lemma p2j (A B: List Bool) (hB: B≠[]) :
    p0c (A++B) ((A++B).length-1)=p0c B (B.length-1):=by
  have hp:=List.length_pos_iff.mpr hB
  rw [show (A++B).length-1=A.length+(B.length-1) by simp only [List.length_append]; omega]
  exact p85 A B _ (by omega)
lemma p3Y (F: Bool → List Bool) (hF: ∀ a,F a≠[])
    (w: List Bool) (hw: w≠[]) :
    ∃ v: List Bool,pg F w=v++F (p0c w (w.length-1)):=by
  induction w with
  | nil=>exact (hw rfl).elim
  | cons a w ih =>
    by_cases he: w=[]
    · subst w
      exact ⟨[],by simp [pJ,p0w,p0c]⟩
    · obtain ⟨v,hv⟩:=ih he
      have hlast:=p2j [a] w he
      change p0c (a::w) ((a::w).length-1)=_ at hlast
      refine ⟨F a++v,?_⟩
      rw [pJ,hv,hlast,List.append_assoc]
lemma apwFinalLetter_comp (F G: Bool → List Bool) (hF: ∀ a,F a≠[])
    (hG: ∀ a,G a≠[]) (a: Bool) :
    p03 (pA F G) a=p03 F (p03 G a):=by
  obtain ⟨v,hv⟩:=p3Y F hF (G a) (hG a)
  rw [← p0J G a] at hv
  have he: pA F G a=v++F (p03 G a):=hv
  rw [p0J,p0J,he]
  exact p2j _ _ (hF _)
lemma apwTower_final_surj (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) (n: ℕ) :
    Function.Surjective (p03 (T.G n)):=by
  let f:=p03 (T.G n)
  let g:=p03 (T.G (n+1))
  have hflip (a: Bool): f a= !(g a):=p1y F u T ha hr n a
  have hcomm:=p0O F u ha _ _ _ _ (T.scaled n) (T.scaled (n+1))
  have hfg (a: Bool): f (g a)=g (f a):=by
    have h:=congrArg (fun H=>p03 H a) hcomm
    rw [apwFinalLetter_comp _ _ (ps _ (T.scaled n).1)
      (ps _ (T.scaled (n+1)).1),
      apwFinalLetter_comp _ _ (ps _ (T.scaled (n+1)).1)
      (ps _ (T.scaled n).1)] at h
    exact h
  have hne: f false≠f true:=by
    intro he
    have hc (a: Bool): f a=f false:=by
      cases a
      · rfl
      · exact he.symm
    have hd: f false=g (f false):=(hc (g false)).symm.trans (hfg false)
    have hh: f false= !(f false):=calc
      f false = f (f false):=(hc _).symm
      _ = !(g (f false)):=hflip _
      _ = !(f false):=congrArg Bool.not hd.symm
    generalize hx: f false=x at hh
    cases x <;> simp at hh
  intro a
  by_cases h: f false=a
  · exact ⟨false,h⟩
  · have h': f true=a:=by
      generalize f false=b at h hne
      generalize f true=c at hne ⊢
      cases a <;> cases b <;> cases c <;> first | rfl | exact (h rfl).elim | exact (hne rfl).elim
    exact ⟨true,h'⟩
lemma p4J (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (hm: ∀ n,pD (T.G n)) (n: ℕ) (a: Bool) :
    ∃ v,T.G n a=a::v:=by
  have h:=apwPrefixTower_head_identity F u T n (hm n) a
  cases he: T.G n a with
  | nil=>exact (ps _ (T.scaled n).1 a he).elim
  | cons b v =>
    have hb: pj (T.G n) (a,0)=b:=by simp [pj,he]
    exact ⟨v,by rw [← h,hb]⟩
lemma p3q (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hm: ∀ n,pD (T.G n)) (n k: ℕ) (a: Bool)
    (hl: (T.G n a).length≤(T.G k a).length): pI (T.G n a) (T.G k a):=by
  obtain ⟨v,hv⟩:=p4J F u T hm k a
  obtain ⟨w,hw⟩:=p4J F u T hm n a
  have hc:=congrFun (p0O F u ha _ _ _ _ (T.scaled n) (T.scaled k)) a
  change pg (T.G n) (T.G k a)=pg (T.G k) (T.G n a) at hc
  rw [hv,hw,pJ,pJ] at hc
  exact p0I _ _ _ ⟨pg (T.G n) v,rfl⟩
    ⟨pg (T.G k) w,hc⟩ hl
lemma p6x (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (hm: ∀ n,pD (T.G n)) (n: ℕ) (a: Bool) :
    ∃ v,T.G n a=a::(!a)::v:=by
  obtain ⟨v,hv⟩:=p4J F u T hm n a
  have hlen:=p0K _ (T.scaled n).1 a
  cases v with
  | nil=>simp [hv] at hlen
  | cons b w =>
    by_cases he: b= !a
    · exact ⟨w,by simpa only [he] using hv⟩
    · have hb: b=a:=by cases a <;> cases b <;> simp_all
      subst b
      have hp: pI [a,a] (T.G n a):= ⟨w,by simpa using hv⟩
      have hl:=p0k F u T n a
      have hpr:=p3q F u T ha hm n (n+1) a (by omega)
      obtain ⟨s,hs⟩:=p9o hp hpr
      have hh: T.G (n+1) a=a::a::s:=by simpa using hs
      have hc:=congrFun (p0O F u ha _ _ _ _ (T.scaled n) (T.scaled (n+1))) a
      change pg (T.G n) (T.G (n+1) a)=pg (T.G (n+1)) (T.G n a) at hc
      have h₁: pI (T.G n a++T.G n a) (pg (T.G n) (T.G (n+1) a)) :=
        ⟨pg (T.G n) s,by rw [hh,pJ,pJ,List.append_assoc]⟩
      have h₂: pI (T.G (n+1) a) (pg (T.G n) (T.G (n+1) a)) :=
        ⟨pg (T.G (n+1)) (a::w),by rw [hc,hv,pJ]⟩
      have heq:=p7l _ _ (p0I _ _ _ h₁ h₂
        (by simp only [List.length_append]; omega)) (by simp only [List.length_append]; omega)
      have hlast:=p1y F u T ha hr n a
      change p03 (T.G n) a= !(p03 (T.G (n+1)) a) at hlast
      have hsame: p03 (T.G (n+1)) a=p03 (T.G n) a:=by
        rw [p0J,p0J,← heq]
        exact p2j _ _ (ps _ (T.scaled n).1 a)
      rw [hsame] at hlast
      cases p03 (T.G n) a <;> simp_all
lemma p6y (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (hm: ∀ n,pD (T.G n)) (n: ℕ) (a: Bool)
    (hlt: (T.G n a).length < (T.G n (!a)).length) :
    ∃ P S: List Bool,T.G (n+1) a=T.G n a++P ∧ P.length=(T.G n a).length ∧
      pI P (T.G n (!a)) ∧ T.G n (!a)=S++P:=by
  let U:=T.G n a
  let V:=T.G n (!a)
  let U':=T.G (n+1) a
  have hl: U'.length=2*U.length:=p0k F u T n a
  obtain ⟨w,hw⟩:=p6x F u T ha hr hm n a
  obtain ⟨v,hv⟩:=p6x F u T ha hr hm (n+1) a
  have hc:=congrFun (p0O F u ha _ _ _ _ (T.scaled n) (T.scaled (n+1))) a
  change pg (T.G n) U'=pg (T.G (n+1)) U at hc
  have h₁: pI (U++V) (pg (T.G n) U'):=by
    refine ⟨pg (T.G n) v,?_⟩
    change pg (T.G n) (T.G (n+1) a)=_
    rw [hv,pJ,pJ] <;> simp only [List.append_assoc,U,V]
  have h₂: pI U' (pg (T.G n) U'):=by
    refine ⟨pg (T.G (n+1)) ((!a)::w),?_⟩
    rw [hc]
    change pg (T.G (n+1)) (T.G n a)=_
    rw [hw,pJ]
  have hUV: pI U' (U++V):=p0I _ _ _ h₂ h₁
    (by simp only [List.length_append]; change U.length<V.length at hlt; omega)
  have hU: pI U U':=p3q F u T ha hm n (n+1) a (by change U.length≤U'.length; omega)
  obtain ⟨P,hP⟩:=hU
  change U'=U++P at hP
  have hPl:=congrArg List.length hP
  simp only [List.length_append] at hPl
  have hpv: pI P V:=p61 U P V (by simpa only [hP] using hUV)
  obtain ⟨b,hb⟩:=apwTower_final_surj F u T ha hr n a
  have hb': p03 (T.G (n+1)) b= !a:=by
    have he:=p1y F u T ha hr n b
    change p03 (T.G n) b= !(p03 (T.G (n+1)) b) at he
    rw [hb] at he
    simpa only [Bool.not_not] using congrArg Bool.not he.symm
  obtain ⟨r,hr'⟩:=p3Y (T.G n) (ps _ (T.scaled n).1)
    (T.G (n+1) b) (ps _ (T.scaled (n+1)).1 b)
  obtain ⟨s,hs'⟩:=p3Y (T.G (n+1)) (ps _ (T.scaled (n+1)).1)
    (T.G n b) (ps _ (T.scaled n).1 b)
  rw [← p0J,hb'] at hr'
  rw [← p0J,hb] at hs'
  have hcb:=congrFun (p0O F u ha _ _ _ _ (T.scaled n) (T.scaled (n+1))) b
  change pg (T.G n) (T.G (n+1) b)=pg (T.G (n+1)) (T.G n b) at hcb
  rw [hr',hs'] at hcb
  change r++V=s++U' at hcb
  rw [hP,← List.append_assoc] at hcb
  obtain ⟨S,hS⟩:=p4Z P V (s++U) r hcb.symm (by change U.length<V.length at hlt; omega)
  exact ⟨P,S,hP,by change P.length=U.length; omega,hpv,hS⟩
lemma apwWord_border_period (V P S: List Bool) (hp: pI P V)
    (hs: V=S++P) (i: ℕ) (hi: i+(V.length-P.length)<V.length) :
    p0c V (i+(V.length-P.length))=p0c V i:=by
  have hl:=congrArg List.length hs
  simp only [List.length_append] at hl
  have hS: S.length=V.length-P.length:=by omega
  have hip: i<P.length:=by omega
  calc
    _ = p0c V (S.length+i):=by rw [hS,Nat.add_comm i]
    _ = p0c P i:=by rw [hs]; exact p85 S P i hip
    _ = _:=apwWordAt_prefix P V hp i hip
lemma p8O (V: List Bool) (d p: ℕ) (hd: 0<d)
    (hdiv: p∣d) (x: ℕ → Bool)
    (hper: ∀ i,i+d<V.length → p0c V (i+d)=p0c V i)
    (hinit: ∀ i,i<d → i<V.length → p0c V i=x (i%p)) :
    ∀ i,i<V.length → p0c V i=x (i%p):=by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall: i<d
    · exact hinit i hsmall hi
    · have he: i-d+d=i:=by omega
      have hm: (i-d)%p=i%p:=by
        obtain ⟨k,hk⟩:=hdiv
        have hz: d%p=0:=by rw [hk]; simp
        calc
          _ = ((i-d)+d)%p:=by rw [Nat.add_mod,hz,add_zero,Nat.mod_mod]
          _ = _:=by rw [he]
      calc
        p0c V i = p0c V (i-d):=by simpa only [he] using hper (i-d) (by omega)
        _ = x ((i-d)%p):=ih (i-d) (by omega) (by omega)
        _ = _:=by rw [hm]
lemma apwTower_short_small_ratio (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (hu: p5 u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (hm: ∀ n,pD (T.G n)) (a: Bool)
    (hlt: (T.G 0 a).length < (T.G 0 (!a)).length)
    (hle: (T.G 0 (!a)).length≤2*(T.G 0 a).length): False:=by
  let U:=fun n=>T.G n a
  let V:=fun n=>T.G n (!a)
  let d:=fun n=>(V n).length-(U n).length
  have hstepU (n: ℕ): (U (n+1)).length=2*(U n).length:=p0k F u T n a
  have hstepV (n: ℕ): (V (n+1)).length=2*(V n).length:=p0k F u T n (!a)
  have hb (n: ℕ): (U n).length<(V n).length ∧ (V n).length≤2*(U n).length:=by
    induction n with
    | zero=>exact ⟨hlt,hle⟩
    | succ n ih=>rw [hstepU n,hstepV n]; omega
  have hd (n: ℕ): 0<d n:=by dsimp [d]; have:=(hb n).1; omega
  have hdstep (n: ℕ): d (n+1)=2*d n:=by dsimp [d]; rw [hstepU,hstepV]; have:=(hb n).1; omega
  have hdiv (n: ℕ): d 0∣d n:=by
    induction n with
    | zero=>exact dvd_refl _
    | succ n ih=>rw [hdstep,mul_comm]; exact dvd_mul_of_dvd_left ih 2
  have hper (n i: ℕ) (hi: i+d n<(V n).length): p0c (V n) (i+d n)=p0c (V n) i:=by
    obtain ⟨P,S,_,hp,hpre,hs⟩:=p6y F u T ha hr hm n a (hb n).1
    change P.length=(U n).length at hp
    change pI P (V n) at hpre
    change V n=S++P at hs
    have he: d n=(V n).length-P.length:=by dsimp [d]; rw [hp]
    rw [he] at hi ⊢
    exact apwWord_border_period _ _ _ hpre hs i hi
  have hall (n i: ℕ) (hi: i<(V n).length): p0c (V n) i=p0c (V 0) (i%d 0):=by
    induction n generalizing i with
    | zero =>
      exact p8O (V 0) (d 0) (d 0) (hd 0) (dvd_refl _) (p0c (V 0))
        (hper 0) (fun k hk _=>by rw [Nat.mod_eq_of_lt hk]) i hi
    | succ n ih =>
      apply p8O (V (n+1)) (d (n+1)) (d 0) (hd (n+1)) (hdiv (n+1)) _ (hper (n+1)) _ i hi
      intro k hk hkv
      have hbound: d (n+1)≤(V n).length:=by
        rw [hdstep]; dsimp [d]; have:=hb n; omega
      have hk': k<(V n).length:=by omega
      have hpre: pI (V n) (V (n+1)):=p3q F u T ha hm n (n+1) (!a) (by change (V n).length≤(V (n+1)).length; rw [hstepV]; omega)
      rw [← apwWordAt_prefix _ _ hpre k hk',ih k hk']
  obtain ⟨L,hL⟩:=p0S u hu ha (d 0) (hd 0)
  have hlarge (n: ℕ): n+1≤(V n).length:=by
    induction n with
    | zero=>have:=p0K _ (T.scaled 0).1 (!a); change 2≤(V 0).length at this; omega
    | succ n ih=>rw [hstepV]; omega
  let n:=L+d 0
  obtain ⟨s,_,hs⟩:=pP u ha (!a) 0
  obtain ⟨i,hi,hne⟩:=hL (p4 (T.G n) u s)
  have hlarge': L + d 0 + 1 ≤ (V n).length:=hlarge n
  have hni: i+d 0<(V n).length:=by
    calc
      i+d 0 < L+d 0:=Nat.add_lt_add_right hi _
      _ ≤ (V n).length:=by omega
  have hni': i<(V n).length:=by omega
  have hsame: p0c (V n) (i+d 0)=p0c (V n) i:=by
    rw [hall n _ hni,hall n _ hni',Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod]
  have he (j: ℕ) (hj: j<(V n).length): p0c (V n) j=u (p4 (T.G n) u s+j):=by
    have hj': j<(T.G n (u s)).length:=by rw [hs]; exact hj
    have h:=p1e (T.G n) u (T.scaled n).2.1 s j hj'
    rw [hs] at h
    change p0c (V n) j=_ at h
    exact h
  rw [he _ hni,he _ hni',← Nat.add_assoc] at hsame
  exact hne hsame
lemma apwTower_short_large_ratio (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (ha: ¬ p0 u)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n)
    (hm: ∀ n,pD (T.G n)) (a: Bool)
    (hbig: 2*(T.G 0 a).length < (T.G 0 (!a)).length): False:=by
  let U:=T.G 0 a
  let V:=T.G 0 (!a)
  let U₁:=T.G 1 a
  let V₁:=T.G 1 (!a)
  let U₂:=T.G 2 a
  have hU: U₁.length=2*U.length:=p0k F u T 0 a
  have hV: V₁.length=2*V.length:=p0k F u T 0 (!a)
  have hU₂: U₂.length=2*U₁.length:=p0k F u T 1 a
  change 2*U.length<V.length at hbig
  obtain ⟨P,S,hP,hPl,hPV,_⟩:=p6y F u T ha hr hm 0 a (by change U.length<V.length; omega)
  obtain ⟨R,D,hR,hRl,hRV,_⟩:=p6y F u T ha hr hm 1 a (by change U₁.length<V₁.length; omega)
  change U₁=U++P at hP
  change U₂=U₁++R at hR
  change P.length=U.length at hPl
  change R.length=U₁.length at hRl
  change pI P V at hPV
  change pI R V₁ at hRV
  have hVV: pI V V₁:=p3q F u T ha hm 0 1 (!a) (by change V.length≤V₁.length; omega)
  have hRV': pI R V:=p0I _ _ _ hRV hVV (by omega)
  have hPR: pI P R:=p0I _ _ _ hPV hRV' (by omega)
  obtain ⟨Q,hQ⟩:=hPR
  have hQl:=congrArg List.length hQ
  simp only [List.length_append] at hQl
  obtain ⟨v,hv⟩:=p6x F u T ha hr hm 2 a
  obtain ⟨w,hw⟩:=p4J F u T hm 0 a
  have hc:=congrFun (p0O F u ha _ _ _ _ (T.scaled 0) (T.scaled 2)) a
  change pg (T.G 0) U₂=pg (T.G 2) U at hc
  have h₁: pI (U++V) (pg (T.G 0) U₂):=by
    refine ⟨pg (T.G 0) v,?_⟩
    change pg (T.G 0) (T.G 2 a)=_
    rw [hv,pJ,pJ] <;> simp only [List.append_assoc,U,V]
  have h₂: pI U₂ (pg (T.G 0) U₂):=by
    refine ⟨pg (T.G 2) w,?_⟩
    rw [hc]
    change pg (T.G 2) (T.G 0 a)=_
    rw [hw,pJ]
  obtain ⟨e,he⟩:=hRV'
  have h₃: pI (U++R) (pg (T.G 0) U₂):=p9o
    ⟨e,by rw [he,List.append_assoc]⟩ h₁
  have h₄: pI (U++R) U₂:=p0I _ _ _ h₃ h₂ (by simp only [List.length_append]; omega)
  rw [hR,hP,List.append_assoc] at h₄
  have h₅:=p61 U R (P++R) h₄
  have h₆: pI Q R:=p61 P Q R (by rw [← hQ]; exact h₅)
  have hQP: Q=P:=p7l _ _ (p0I _ _ _ h₆ ⟨Q,hQ⟩ (by omega)) (by omega)
  have hlast: p03 (T.G 2) a=p03 (T.G 1) a:=by
    have hne: P≠[]:=by intro he; have hp:=p0K _ (T.scaled 0).1 a; change 2≤U.length at hp; simp [he] at hPl; omega
    rw [p0J,p0J]
    change p0c U₂ (U₂.length-1)=p0c U₁ (U₁.length-1)
    have hR': R=P++P:=hQ.trans (by rw [hQP])
    have hRn: R≠[]:=by
      rw [hR']
      intro he
      have hh:=congrArg List.length he
      simp only [List.length_append,List.length_nil] at hh
      exact hne (List.length_eq_zero_iff.mp (by omega))
    calc
      p0c U₂ (U₂.length-1) = p0c R (R.length-1):=by
        rw [hR]
        exact p2j U₁ R hRn
      _ = p0c P (P.length-1):=by
        rw [hR']
        exact p2j P P hne
      _ = p0c U₁ (U₁.length-1):=by
        rw [hP]
        exact (p2j U P hne).symm
  have hf:=p1y F u T ha hr 1 a
  change p03 (T.G 1) a= !(p03 (T.G 2) a) at hf
  rw [hlast] at hf
  generalize hx: p03 (T.G 1) a=x at hf
  cases x <;> simp at hf
theorem p7R (F: Bool → List Bool) (u: ℕ → Bool)
    (T: ApwPrefixTower F u) (hF: pb F) (hf: p6 F u)
    (hu: p5 u) (ha: ¬ p0 u)
    (hlen: (F false).length≠(F true).length)
    (ρ q: ℝ) (hs: pS F ρ q 0)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n): False:=by
  obtain ⟨z,c,hm,_,hz,_⟩:=p8D F u T hF hf hu ha ρ q hs
  have hmark:=apwPrefixTower_signed_marked F u T ha hr z hm hz
  have hne: (T.G 0 false).length≠(T.G 0 true).length:=by
    rw [p1S F u _ _ (T.scaled 0),p1S F u _ _ (T.scaled 0)]
    intro he
    apply hlen
    have hp: 0<(2:ℕ)^(T.K+0):=by positivity
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_left hlt hp)) he
    · exact (ne_of_gt (Nat.mul_lt_mul_of_pos_left hgt hp)) he
  obtain ⟨a,ha'⟩: ∃ a: Bool,(T.G 0 a).length < (T.G 0 (!a)).length:=by
    by_cases h: (T.G 0 false).length < (T.G 0 true).length
    · exact ⟨false,h⟩
    · exact ⟨true,by change (T.G 0 true).length < (T.G 0 false).length; omega⟩
  by_cases h: (T.G 0 (!a)).length≤2*(T.G 0 a).length
  · exact apwTower_short_small_ratio F u T hu ha hr hmark a ha' h
  · exact apwTower_short_large_ratio F u T ha hr hmark a (by omega)
theorem p57 (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (ha: ¬ p0 u)
    (hlen: (σ false).length≠(σ true).length) (hal: p2x σ)
    (h0: u 0=true) (hr: ∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)): False:=by
  have hu:=pv σ u hp hf
  have hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      (∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)):=Or.inr hr
  obtain ⟨F,hF,hf',_,hd,j,hj,ht,ρ,hs⟩:=p2z σ hσ u hf hp ha hlen
    (p6v σ hσ u hf hp ha hal hr) hcase
  obtain ⟨T⟩:=p8E F u hu ha
    (p3W F u hF hf' hu ha hd j hj ht ρ hs hcase)
  exact p8F F u T hF hf' hu ha ρ _ hs h0 hr
theorem p5u (σ: Bool → List Bool)
    (hσ: ∀ a,σ a≠[]) (u: ℕ → Bool) (hf: p6 σ u)
    (hp: pr σ) (ha: ¬ p0 u)
    (hlen: (σ false).length≠(σ true).length) (hal: p2x σ)
    (hr: ∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n): False:=by
  have hu:=pv σ u hp hf
  have hcase: (∀ n,pu (bit u) (2*n+1)=1+pu (bit u) n) ∨
      (∀ n,bit u n=bit u (2*n+1)+bit u (2*n+2)):=Or.inl hr
  obtain ⟨F,hF,hf',hFlen,hd,j,hj,ht,ρ,hs⟩:=p2z σ hσ u hf hp ha hlen
    (p71 σ hσ u hf hp ha hal hr) hcase
  obtain ⟨T⟩:=p8E F u hu ha
    (p3W F u hF hf' hu ha hd j hj ht ρ hs hcase)
  exact p7R F u T hF hf' hu ha hFlen ρ _ hs hr
theorem apwRegistered_zeroOne (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a≠[]) (hh: (σ c).head?=some c) (hl: 2≤(σ c).length)
    (hlen: (σ false).length≠(σ true).length) (hu: p06 σ c u) :
    ¬ Apwenian01 (fun n=>if u n then 1 else 0):=by
  intro h
  have hp:=p79 σ c u hσ hh hl hu h
  have hf:=p3z σ c u hσ hh hl hu
  have ha:=p0p u h
  obtain ⟨h0,hr⟩:=p0z u h
  obtain ⟨v,hv,_⟩:=p3k σ c hh hl
  have hself: ∃ a: Bool,a ∈ σ a:= ⟨c,by rw [hv]; simp⟩
  by_cases hal: p2x σ
  · exact p57 σ hσ u hf hp ha hlen hal h0 hr
  · exact p4D σ hσ u hf hp hself hlen ha hal h0 hr
theorem apwRegistered_signed (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a≠[]) (hh: (σ c).head?=some c) (hl: 2≤(σ c).length)
    (hlen: (σ false).length≠(σ true).length) (hu: p06 σ c u) :
    ¬ ApwenianPM (fun n=>if u n then 1 else -1):=by
  intro h
  have hp:=p7D σ c u hσ hh hl hu h
  have hf:=p3z σ c u hσ hh hl hu
  have ha:=p21 u h
  have hr:=p3F u h
  obtain ⟨v,hv,_⟩:=p3k σ c hh hl
  have hself: ∃ a: Bool,a ∈ σ a:= ⟨c,by rw [hv]; simp⟩
  by_cases hal: p2x σ
  · exact p5u σ hσ u hf hp ha hlen hal hr
  · exact p4U σ hσ u hf hp hself hlen ha hal hr
theorem apwRegistered_conjecture (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool)
    (hσ: ∀ a,σ a≠[]) (hh: (σ c).head?=some c) (hl: 2≤(σ c).length)
    (hlen: (σ false).length≠(σ true).length) (hu: p06 σ c u) :
    (¬ Apwenian01 (fun n=>if u n then 1 else 0)) ∧
    (¬ ApwenianPM (fun n=>if u n then 1 else -1)) :=
  ⟨apwRegistered_zeroOne σ c u hσ hh hl hlen hu,
    apwRegistered_signed σ c u hσ hh hl hlen hu⟩
theorem apwRegistered_main_signature :
    ∀ (σ: Bool → List Bool) (c: Bool) (u: ℕ → Bool),
      (∀ x,σ x ≠ []) →
      (∃ x y,(σ x).length ≠ (σ y).length) →
      (σ c).head? = some c →
      2 ≤ (σ c).length →
      (∀ k n (h: n < (iter σ c k).length),
        u n = (iter σ c k)[n]) →
      ¬ ApwenianPM (fun n=>if u n then 1 else -1) ∧
      ¬ Apwenian01 (fun n=>if u n then 1 else 0):=by
  intro σ c u hσ hne hh hl hu
  have hlen: (σ false).length ≠ (σ true).length:=by
    intro he
    obtain ⟨x,y,hxy⟩:=hne
    cases x <;> cases y
    · exact hxy rfl
    · exact hxy he
    · exact hxy he.symm
    · exact hxy rfl
  obtain ⟨hzero,hsigned⟩:=apwRegistered_conjecture σ c u hσ hh hl hlen hu
  exact ⟨hsigned,hzero⟩
end
end ApwenianZeroOneCandidate
theorem OMA.rootSolution_arxiv_2001_10246 : type_of% @OMA.S_arxiv_2001_10246.main :=
  ApwenianZeroOneCandidate.apwRegistered_main_signature

theorem OMA.solution : OMA.R_arxiv_2001_10246_R1.H2 :=
  fun σ u h1 h2 h3 h4 h5 => (OMA.rootSolution_arxiv_2001_10246 σ true u h1 h2 h3 h4 h5).2

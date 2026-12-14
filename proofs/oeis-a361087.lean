import OMAStatements.S_oeis_a361087

namespace CubeAudit
open Matrix InnerProductSpace OMA.S_oeis_a361087
open scoped BigOperators RealInnerProductSpace

def cubeMatrix {n : ℕ} (B : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if B i j then 1 else -1

lemma detsq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    |A.det| ^ 2 ≤ (n : ℝ) ^ n := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j)
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (by simp) f
  have hmat : e.toBasis.toMatrix f = A := by
    ext i j
    simp [Module.Basis.toMatrix_apply, e, f, EuclideanSpace.basisFun_repr]
  have hm := e.toBasis.toMatrix_mul_toMatrix b.toBasis f
  rw [hmat] at hm
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul] at hd
  have hb := e.det_to_matrix_orthonormalBasis_real b
  have hbd : |(e.toBasis.toMatrix b.toBasis).det| = 1 := by
    change |e.toBasis.det b| = 1
    rcases hb with h | h <;> rw [h] <;> norm_num
  have hc : (b.toBasis.toMatrix f).det = ∏ i, ⟪b i, f i⟫_ℝ := gramSchmidtOrthonormalBasis_det _ f
  rw [← hd, abs_mul, hbd, one_mul, hc, Finset.abs_prod, ← Finset.prod_pow]
  have hp : (∏ _ : Fin n, (n : ℝ)) = (n : ℝ)^n := by simp
  rw [← hp]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => ?_)
  have hi := abs_real_inner_le_norm (b i) (f i)
  rw [b.orthonormal.norm_eq_one i, one_mul] at hi
  have hf : ‖f i‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin n, ‖A j i‖ ^ 2) = _
    have ht (j : Fin n) : ‖A j i‖ ^ 2 = 1 := by rcases hA j i with h | h <;> rw [h] <;> norm_num
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← hf]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

lemma cast_natAbs {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℤ) :
    ((x.natAbs : ℕ) : K) = |(x : K)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma bound_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    A.det.natAbs ^ 2 ≤ n ^ n := by
  let f := Int.castRingHom ℝ
  have hB : ∀ i j, (f.mapMatrix A) i j = 1 ∨ (f.mapMatrix A) i j = -1 := by
    intro i j
    change ((A i j : ℤ) : ℝ) = 1 ∨ ((A i j : ℤ) : ℝ) = -1
    rcases hA i j with h | h <;> simp [h]
  have h := detsq (f.mapMatrix A) hB
  rw [← RingHom.map_det] at h
  change |(A.det : ℝ)| ^ 2 ≤ _ at h
  rw [← cast_natAbs] at h
  exact_mod_cast h

lemma dvd_sign {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) : (2 : ℤ)^n ∣ A.det := by
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j =>
    Fin.cases (A 0 j) (fun k => A k.succ j - A k.castSucc j) i
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j =>
    Fin.cases (A 0 j) (fun k => (A k.succ j - A k.castSucc j) / 2) i
  have hC : A.det = C.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · simp [C]
    · intro i j
      simp [C]
  rw [hC]
  have hCB : C = of fun i j => (if i = 0 then 1 else 2) * B i j := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [C, B]
    · simp only [C, B, of_apply, Fin.cases_succ, Fin.succ_ne_zero, if_false]
      rcases hA k.succ j with h | h <;> rcases hA k.castSucc j with h' | h' <;> rw [h, h'] <;> norm_num
  rw [hCB, Matrix.det_mul_column, Fin.prod_univ_succ]
  simp

lemma reduced {n k : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hn : A.det ≠ 0)
    (hk : (n+1)^(n+1) < (2^n * (k+1))^2) :
    ∃ (d : ℤ) (w : Fin (n+1) → ℤ), d ≠ 0 ∧
      (∀ j, (w j).natAbs ≤ k) ∧ A.mulVec w = fun _ => d := by
  classical
  obtain ⟨d, hd⟩ := dvd_sign A hA
  have signCol (j : Fin (n+1)) : ∀ i l, (A.updateCol j (fun _ => 1)) i l = 1 ∨ (A.updateCol j (fun _ => 1)) i l = -1 := by
    intro i l
    by_cases hl : l = j
    · subst l; simp
    · simpa [Matrix.updateCol_ne hl] using hA i l
  choose w hw using fun j => dvd_sign (A.updateCol j (fun _ => 1)) (signCol j)
  refine ⟨d, w, fun hz => hn (by simp [hd, hz]), ?_, ?_⟩
  · intro j
    have H := bound_det (A.updateCol j (fun _ => 1)) (signCol j)
    rw [hw j, Int.natAbs_mul, Int.natAbs_pow] at H
    change (2^n * (w j).natAbs)^2 ≤ _ at H
    by_contra! hh
    have HH : (2^n * (k+1))^2 ≤ (2^n * (w j).natAbs)^2 :=
      pow_le_pow_left₀ (Nat.zero_le _) (Nat.mul_le_mul_left _ hh) _
    omega
  · have hcr := Matrix.mulVec_cramer A (fun _ => 1)
    have hvec : A.cramer (fun _ => 1) = (2:ℤ)^n • w := by
      funext j
      exact hw j
    rw [hvec, Matrix.mulVec_smul, hd] at hcr
    funext i
    have hi := congrFun hcr i
    change (2:ℤ)^n * (A.mulVec w i) = ((2:ℤ)^n * d) * 1 at hi
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^n ≠ 0) (by simpa using hi)

def sgn (x : ℤ) : ℤ := if x < 0 then -1 else 1
lemma sgn_sq (x : ℤ) : sgn x * sgn x = 1 := by unfold sgn; split <;> norm_num
lemma sgn_abs (x : ℤ) : sgn x * (x.natAbs : ℤ) = x := by
  rw [Int.natCast_natAbs]
  by_cases h : x < 0
  · simp [sgn, h, abs_of_neg h]
  · simp [sgn, h, abs_of_nonneg (le_of_not_gt h)]
lemma sgn_val (x : ℤ) : sgn x * x = (x.natAbs : ℤ) :=
  calc
    _ = sgn x * (sgn x * (x.natAbs : ℤ)) := congrArg (sgn x * ·) (sgn_abs x).symm
    _ = _ := by rw [← mul_assoc, sgn_sq, one_mul]

lemma normalize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) (d : ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hdet : A.det ≠ 0)
    (h : A.mulVec w = fun _ => d) :
    ∃ (T : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)),
      (∀ i j, T i j = 1 ∨ T i j = -1) ∧ T.det ≠ 0 ∧
      Monotone (fun i => (w (σ i)).natAbs) ∧
      ∀ i, ∑ j, T i j * ((w (σ j)).natAbs : ℤ) = (d.natAbs : ℤ) := by
  classical
  let σ := Tuple.sort (fun i => (w i).natAbs)
  let A' := A.submatrix (Equiv.refl (Fin n)) σ
  let t : Fin n → ℤ := fun j => sgn d * sgn (w (σ j))
  let T := A' * diagonal t
  have hT (i j : Fin n) : T i j = A i (σ j) * (sgn d * sgn (w (σ j))) := by
    simp [T, mul_diagonal, A', t]
  refine ⟨T, σ, ?_, ?_, Tuple.monotone_sort (fun i => (w i).natAbs), ?_⟩
  · intro i j
    rw [hT]
    rcases hA i (σ j) with h | h <;> simp only [h, sgn] <;> split <;> split <;> norm_num
  · have hA' : A'.det ≠ 0 := by
      have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin n)) σ A
      change |A'.det| = |A.det| at habs
      intro hz
      rw [hz, abs_zero, eq_comm, abs_eq_zero] at habs
      exact hdet habs
    have hn (x : ℤ) : sgn x ≠ 0 := by intro h; have h' := sgn_sq x; simp [h] at h'
    change (A' * diagonal t).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hA' (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hn _) (hn _))
  · intro i
    have hv := congrFun h i
    change (∑ j, A i j * w j) = d at hv
    calc
      _ = ∑ j, sgn d * (A i (σ j) * w (σ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hT]
        linear_combination A i (σ j) * sgn d * sgn_abs (w (σ j))
      _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp σ (fun j => A i j * w j), hv, sgn_val]

lemma int_to_rat_upper {n b : ℕ} (B : Fin n → Fin n → Bool) (hn : (cubeMatrix B).det ≠ 0)
    (hu : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) → A.det ≠ 0 →
      ∃ (d : ℤ) (w : Fin n → ℤ), d ≠ 0 ∧ A.mulVec w = (fun _ => d) ∧
      (∑ i, (w i).natAbs * (w i).natAbs) ≤ b * (d.natAbs * d.natAbs)) :
    (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) ≤ (b : ℚ) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if B i j then 1 else -1
  let f := Int.castRingHom ℚ
  have hA : f.mapMatrix A = cubeMatrix B := by
    ext i j
    change (↑(if B i j then (1:ℤ) else -1) : ℚ) = if B i j then 1 else -1
    split <;> simp
  have hAn : A.det ≠ 0 := by
    intro hz
    apply hn
    rw [← hA, ← RingHom.map_det, hz, map_zero]
  have hAs : ∀ i j, A i j = 1 ∨ A i j = -1 := by
    intro i j
    simp only [A, Matrix.of_apply]
    split <;> simp
  obtain ⟨d,w,hd,hvec,hs⟩ := hu A hAs hAn
  have hdn : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hqr : (cubeMatrix B).mulVec (fun i => (w i : ℚ)) = fun _ => (d : ℚ) := by
    funext i
    have he := congrArg (fun v : Fin n → ℤ => (v i : ℚ)) hvec
    change (↑(∑ j, A i j * w j) : ℚ) = (d : ℚ) at he
    push_cast at he
    rw [← hA]
    exact he
  have hQ : (cubeMatrix B).mulVec (fun i => (w i : ℚ) / (d : ℚ)) = fun _ => 1 := by
    have hfun : (fun i => (w i : ℚ) / (d : ℚ)) = (d : ℚ)⁻¹ • (fun i => (w i : ℚ)) := by
      funext i; simp [div_eq_mul_inv, mul_comm]
    rw [hfun, Matrix.mulVec_smul, hqr]
    funext i
    simp [hdn]
  have hV := congrArg (fun v => (cubeMatrix B)⁻¹.mulVec v) hQ
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec] at hV
  rw [← hV]
  simp only [div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hdn)).mpr
  have hsq (x : ℤ) : ((x.natAbs : ℕ) : ℚ) * ((x.natAbs : ℕ) : ℚ) = (x : ℚ)^2 := by
    rw [cast_natAbs, ← pow_two, sq_abs]
  have H : (↑(∑ i, (w i).natAbs * (w i).natAbs) : ℚ) ≤ (b : ℚ) * (↑d.natAbs * ↑d.natAbs) := by exact_mod_cast hs
  push_cast at H
  simpa only [hsq] using H

def dot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

def rowsAux : List ℕ → ℕ → ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | [], d, _, r, rs => if d == 0 then r :: rs else rs
  | a :: as, d, s, r, rs =>
    if Nat.ble d s then
      let ts := rowsAux as d (s-a) (1 :: r) rs
      if Nat.ble a d then rowsAux as (d-a) (s-a) ((-1) :: r) ts else ts
    else rs

def cost : List ℤ → List ℕ → ℕ
  | r::rs, w::ws => (if r = -1 then w else 0) + cost rs ws
  | _, _ => 0

lemma cost_le (r : List ℤ) (w : List ℕ) : cost r w ≤ w.sum := by
  induction w generalizing r with
  | nil => cases r <;> simp [cost]
  | cons a w ih => cases r with
    | nil => simp [cost]
    | cons x r => simp only [cost, List.sum_cons]; split <;> have := ih r <;> omega

lemma cost_dot (r : List ℤ) (w : List ℕ) (hlen : r.length = w.length)
    (hr : ∀ x ∈ r, x = 1 ∨ x = -1) :
    dot r (w.map Int.ofNat) = (w.sum : ℤ) - 2 * (cost r w : ℤ) := by
  induction w generalizing r with
  | nil => cases r <;> simp_all [dot, cost]
  | cons a w ih =>
    cases r with
    | nil => simp at hlen
    | cons x r =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hi := ih r hlen (fun x hx => hr x (by simp [hx]))
      have hx := hr x (by simp)
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, cost, Nat.cast_add] at *
      rcases hx with hx | hx <;> subst x <;> simp_all <;> omega

lemma rows_old (w : List ℕ) (d : ℕ) (r : List ℤ) (rs : List (List ℤ)) (x : List ℤ) (hx : x ∈ rs) :
    x ∈ rowsAux w d w.sum r rs := by
  induction w generalizing d r rs with
  | nil => simp only [rowsAux]; split <;> simp_all
  | cons a w ih =>
    simp only [rowsAux, List.sum_cons, Nat.add_sub_cancel_left]
    split
    · split
      · apply ih; exact ih _ _ _ hx
      · exact ih _ _ _ hx
    · exact hx

lemma rows_find (w : List ℕ) (r : List ℤ) (hlen : r.length = w.length) (hr : ∀ x ∈ r, x = 1 ∨ x = -1)
    (acc : List ℤ) (rs : List (List ℤ)) :
    r.reverse ++ acc ∈ rowsAux w (cost r w) w.sum acc rs := by
  induction w generalizing r acc rs with
  | nil => cases r <;> simp_all [cost, rowsAux]
  | cons a w ih =>
    cases r with
    | nil => simp at hlen
    | cons x r =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ht (y : ℤ) (hy : y ∈ r) := hr y (by simp [hy])
      have hb : Nat.ble (cost (x::r) (a::w)) (a::w).sum = true := Nat.ble_eq.mpr (cost_le _ _)
      have hx := hr x (by simp)
      rw [rowsAux, if_pos (by simpa using hb)]
      simp only [List.sum_cons, Nat.add_sub_cancel_left, List.reverse_cons, List.append_assoc, List.singleton_append]
      rcases hx with hx | hx
      · subst x
        simp only [cost, Int.reduceNeg, Int.reduceEq, if_false, zero_add]
        split
        · exact rows_old _ _ _ _ _ (ih r hlen ht _ _)
        · exact ih r hlen ht _ _
      · subst x
        have hle : Nat.ble a (a + cost r w) = true := Nat.ble_eq.mpr (by omega)
        simp only [cost, if_true, if_pos hle, Nat.add_sub_cancel_left]
        exact ih r hlen ht _ _

lemma dot_ofFn {n : ℕ} (a b : Fin n → ℤ) :
    dot (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp [dot, List.ofFn_succ, Fin.sum_univ_succ, ← ih]

lemma row_mem {n : ℕ} (r : Fin n → ℤ) (w : Fin n → ℕ)
    (hr : ∀ i, r i = 1 ∨ r i = -1) (d : ℕ)
    (hd : ∑ i, r i * (w i : ℤ) = (d : ℤ)) :
    let W := List.ofFn w
    let R := List.ofFn r
    R ∈ rowsAux W.reverse ((W.sum - d)/2) W.sum [] [] ∧
      d % 2 = W.sum % 2 ∧ cost R W = (W.sum - d)/2 := by
  dsimp only
  let R := List.ofFn r
  let W := List.ofFn w
  change R ∈ _ ∧ d % 2 = W.sum % 2 ∧ cost R W = _
  have hd' : dot R (W.map Int.ofNat) = (d : ℤ) := by
    change dot (List.ofFn r) ((List.ofFn w).map Int.ofNat) = _
    rw [List.map_ofFn, dot_ofFn]
    exact hd
  have hz : dot R.reverse (W.reverse.map Int.ofNat) = (d : ℤ) := by
    rw [List.map_reverse, dot, ← List.reverse_zipWith (by simp [R, W]), List.sum_reverse]
    exact hd'
  have hl : R.reverse.length = W.reverse.length := by simp [R, W]
  have hs : ∀ x ∈ R, x = 1 ∨ x = -1 := by simp [R, List.mem_ofFn, forall_exists_index, hr]
  have hs' : ∀ x ∈ R.reverse, x = 1 ∨ x = -1 := by simpa using hs
  have hc := cost_dot R.reverse W.reverse hl hs'
  rw [hz, List.sum_reverse] at hc
  have hcost : cost R.reverse W.reverse = (W.sum - d)/2 := by omega
  have hc' := cost_dot R W (by simp [R, W]) hs
  rw [hd'] at hc'
  have hcost' : cost R W = (W.sum - d)/2 := by omega
  refine ⟨?_, by omega, hcost'⟩
  simpa [hcost] using rows_find W.reverse R.reverse hl hs' [] []

def rowPairs : List ℕ → List (List ℤ × ℕ)
  | [] => [([], 0)]
  | a :: as =>
    let ts := rowPairs as
    ts.map (fun p => (1 :: p.1,p.2)) ++ ts.map (fun p => (-1 :: p.1,a+p.2))

def packed : List ℕ → ℕ
  | [] => 1
  | a :: as => (1 + 256^a) * packed as

def tab (w : List ℕ) (k : ℕ) : List (List ℤ) := ((rowPairs w).filter (fun p => p.2 == k)).map Prod.fst

lemma pair_mem (w : List ℕ) (r : List ℤ) (hl : r.length = w.length) (hr : ∀ z ∈ r, z = 1 ∨ z = -1) :
    (r, cost r w) ∈ rowPairs w := by
  induction w generalizing r with
  | nil => cases r <;> simp_all [rowPairs, cost]
  | cons a w ih =>
    cases r with
    | nil => simp at hl
    | cons x r =>
      have h := ih r (by simpa using hl) (fun z hz => hr z (by simp [hz]))
      rcases hr x (by simp) with hx | hx
      · subst x
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨(r, cost r w), h, by simp [cost]⟩
      · subst x
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨(r, cost r w), h, by simp [cost]⟩

lemma packed_sum (w : List ℕ) : packed w = ((rowPairs w).map fun p => 256^p.2).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [packed, ih, rowPairs, List.map_append, List.sum_append, List.map_map, List.map_map]
    change (1 + 256^a) * _ = ((rowPairs w).map fun p => 256^p.2).sum + ((rowPairs w).map fun p => 256^(a+p.2)).sum
    simp only [pow_add, add_mul, one_mul, List.sum_map_mul_left]

lemma packed_append (a b : List ℕ) : packed (a ++ b) = packed a * packed b := by
  induction a with
  | nil => simp [packed]
  | cons a l ih => simp [packed, ih, mul_assoc]

lemma bands (l : List ℕ) (k : ℕ) :
    ∃ lo hi : ℕ, (l.map fun a => 256^a).sum = lo + 256^k * l.count k + 256^(k+1)*hi ∧
      (if k = 0 then lo = 0 else lo ≤ l.length * 256^(k-1)) := by
  induction l with
  | nil => exact ⟨0, 0, by simp, by split <;> simp⟩
  | cons a l ih =>
    obtain ⟨lo,hi,h,hlo⟩ := ih
    have bound : (if k = 0 then lo = 0 else lo ≤ (a::l).length * 256^(k-1)) := by
      by_cases hk : k = 0
      · simpa [hk] using hlo
      · rw [if_neg hk] at hlo ⊢
        exact hlo.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rcases lt_trichotomy a k with ha | ha | ha
    · refine ⟨256^a + lo, hi, ?_, ?_⟩
      · simp [h, ha.ne]; omega
      · have hk : k ≠ 0 := by omega
        rw [if_neg hk] at hlo ⊢
        have hle : (256:ℕ)^a ≤ 256^(k-1) := pow_le_pow_right₀ (by decide) (by omega)
        exact (Nat.add_le_add hle hlo).trans (by rw [List.length_cons, Nat.add_mul, one_mul, Nat.add_comm])
    · subst a
      exact ⟨lo,hi,by simp [h, Nat.mul_add]; omega,bound⟩
    · refine ⟨lo, hi + 256^(a-(k+1)), ?_, bound⟩
      have he : (256:ℕ)^a = 256^(k+1) * 256^(a-(k+1)) := by rw [← pow_add]; congr 1; omega
      simp [h, ha.ne', Nat.mul_add, he]; omega

lemma count_digit (l : List ℕ) (k : ℕ) (hsmall : l.length < 256) :
    ((l.map fun a => 256^a).sum / 256^k) % 256 = l.count k := by
  obtain ⟨lo, hi, h, hlo⟩ := bands l k
  have hlt : lo < 256^k := by
    split at hlo
    · simp_all
    · rename_i hk
      have hpow : (256:ℕ)^(k-1) * 256 = 256^k := by rw [← pow_succ]; congr 1; omega
      calc
        lo ≤ l.length * 256^(k-1) := hlo
        _ < 256^(k-1) * 256 := by rw [mul_comm (l.length)]; exact Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
        _ = _ := hpow
  have hcount : l.count k ≤ l.length := List.count_le_length
  rw [h, pow_succ, mul_assoc, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt]
  simp [Nat.mod_eq_of_lt (show l.count k < 256 by omega)]

lemma pairs_length (w : List ℕ) : (rowPairs w).length = 2^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [rowPairs, pow_succ, Nat.mul_two, ih]

lemma tab_len (w : List ℕ) (k : ℕ) (h : w.length ≤ 7) :
    (tab w k).length = (packed w / 256^k) % 256 := by
  let l := (rowPairs w).map Prod.snd
  have hs : l.length < 256 := by
    simp only [l, List.length_map, pairs_length]
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h) (by decide : (2:ℕ)^7 < 256)
  have he : (l.map fun a => 256^a) = (rowPairs w).map (fun p => 256^p.2) := by simp [l, List.map_map, Function.comp_def]
  rw [packed_sum, ← he, count_digit _ _ hs]
  simp [tab, l, List.count_eq_length_filter, List.filter_map, Function.comp_def]

def cover (n : ℕ) : List (List ℤ) :=
  if n == 6 then
    [[0,0,1,1,1,1], [0,0,0,0,1,1], [0,1,1,1,1,2], [1,1,1,1,2,2], [1,1,1,1,1,1]]
  else
    [[0,0,0,1,1,1,1], [0,0,1,1,1,1,2], [0,1,1,1,1,1,1], [0,0,0,0,0,1,1], [0,1,1,1,1,2,2],
     [1,1,1,1,2,2,2], [0,1,1,1,2,2,3], [1,1,1,2,2,2,3], [1,1,1,1,1,2,3], [1,1,1,2,2,3,4],
     [1,1,1,1,1,1,2], [1,1,2,2,3,3,4], [1,1,1,1,2,3,3], [1,1,2,2,2,3,3], [1,1,1,1,2,2,4],
     [0,1,1,1,1,1,3]]

def scan (n b : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, w, sq, su, p =>
    let d := 2 - su % 2
    let k := (su-d)/2
    if Nat.ble sq (b * d * d) || Nat.ble (p / 256^k % 256) (n-1) then true else
      let rs := rowsAux w.reverse k su [] []
      (cover n).any (fun z => (z.length == n) && z.any (· != 0) && rs.all (fun r => dot r z == 0))
  | k+1, m, w, sq, su, p =>
    (List.range (m+1)).all (fun a => scan n b k a (a :: w) (sq+a*a) (su+a) (p*(1+256^a)))

lemma scan_apply (n b : ℕ) (l : List ℕ) (hL : l.Pairwise (· ≤ ·)) :
    ∀ m, (∀ a ∈ l, a ≤ m) → ∀ w sq su p,
    scan n b l.length m w sq su p = true →
    scan n b 0 0 (l ++ w) (sq + (l.map fun a => a*a).sum) (su + l.sum) (p * packed l) = true := by
  induction l using List.reverseRecOn with
  | nil => intro m hm w sq su p h; simpa only [List.length_nil, List.nil_append, List.map_nil, List.sum_nil, Nat.add_zero, packed, Nat.mul_one, scan] using h
  | append_singleton l a ih =>
    intro m hm w sq su p h
    have hLa := List.pairwise_append.mp hL
    have hla : ∀ x ∈ l, x ≤ a := fun x hx => hLa.2.2 x hx a (by simp)
    have ham : a ∈ List.range (m+1) := by rw [List.mem_range]; exact Nat.lt_succ_of_le (hm _ (by simp))
    simp only [List.length_append, List.length_singleton, scan] at h
    have hnext := List.all_eq_true.mp h a ham
    have H := ih hLa.1 a hla (a::w) (sq+a*a) (su+a) (p*(1+256^a)) hnext
    simpa only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, packed_append, packed, mul_one,
      Nat.add_left_comm, Nat.add_assoc, Nat.add_comm, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H

lemma rank_tab {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (rs : List (List ℤ)) (h : ∀ i, List.ofFn (A i) ∈ rs) : n ≤ rs.length := by
  classical
  let f := fun i => List.ofFn (A i)
  have hfin : Function.Injective f := by
    intro i j heq
    by_contra hne
    apply hA
    exact Matrix.det_zero_of_row_eq hne (List.ofFn_injective heq)
  have hc : Finset.univ.image f ⊆ rs.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_toFinset.mpr (h i)
  have hh := (Finset.card_le_card hc).trans (List.toFinset_card_le rs)
  rwa [Finset.card_image_of_injective _ hfin, Finset.card_univ, Fintype.card_fin] at hh

lemma kernel_tab {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (z : List ℤ) (hz : z.length = n) (hz' : ∃ x ∈ z, x ≠ 0)
    (h : ∀ i, dot (List.ofFn (A i)) z = 0) : False := by
  let v : Fin n → ℤ := fun i => z[i.val]'(hz ▸ i.isLt)
  have hv : List.ofFn v = z := by
    apply List.ext_getElem
    · simp [hz]
    · simp [v]
  have hker : A.mulVec v = 0 := by
    funext i
    change (∑ j, A i j * v j) = 0
    rw [← dot_ofFn, hv]
    exact h i
  obtain ⟨x, hx, hne⟩ := hz'
  rw [← hv, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hA (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker (mem_nonZeroDivisors_iff_ne_zero.mpr hne))

lemma ble_off {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases ht : Nat.ble a b
  · rfl
  · exact (h (Nat.ble_eq.mp ht)).elim

lemma finite_upper {n b bound : ℕ} (hn : 0 < n) (hn' : n ≤ 7) (hbig : n*bound*bound < b*(3*3))
    (hScan : scan n b n bound [] 0 0 1 = true)
    (A : Matrix (Fin n) (Fin n) ℤ) (hAs : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A.det ≠ 0)
    (w : Fin n → ℕ) (hw : Monotone w) (hw' : ∀ i, w i ≤ bound) (d : ℕ) (hd : 0 < d)
    (hrow : ∀ i, ∑ j, A i j * (w j : ℤ) = (d : ℤ)) :
    (∑ i, w i * w i) ≤ b * (d*d) := by
  let W := List.ofFn w
  let q := ∑ i, w i * w i
  change q ≤ _
  by_contra! hq
  have hle : q ≤ n*bound*bound := by
    calc
      q ≤ ∑ _ : Fin n, bound*bound := Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (hw' i) (hw' i))
      _ = _ := by simp [mul_assoc]
  have hd2 : d ≤ 2 := by
    by_contra! h
    have hf : b*(3*3) ≤ b*(d*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hmem (i : Fin n) := row_mem (A i) w (hAs i) d (hrow i)
  have hp : d % 2 = W.sum % 2 := (hmem ⟨0,hn⟩).2.1
  have hd' : 2 - W.sum % 2 = d := by omega
  have hS := scan_apply n b W (List.pairwise_ofFn.mpr (fun {_ _} hij => hw hij.le))
    bound (by simp [W, List.mem_ofFn, forall_exists_index, hw']) [] 0 0 1 (by simpa [W] using hScan)
  have hSq : (W.map fun a => a*a).sum = q := by simp [W, q, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  have hNo : Nat.ble q (b*d*d) = false := ble_off (by simpa [mul_assoc] using hq.not_ge)
  simp only [List.append_nil, zero_add, one_mul, hSq, scan, hd', hNo, Bool.false_or] at hS
  let k := (W.sum-d)/2
  by_cases ht : packed W / 256^k % 256 ≤ n-1
  · have hc : n ≤ (tab W k).length := by
      apply rank_tab A hA
      intro i
      have hlen : (List.ofFn (A i)).length = W.length := by simp [W]
      have hsign : ∀ x ∈ List.ofFn (A i), x = 1 ∨ x = -1 := by simp [List.mem_ofFn, forall_exists_index, hAs]
      have hr := pair_mem W (List.ofFn (A i)) hlen hsign
      rw [(hmem i).2.2] at hr
      exact List.mem_map.mpr ⟨(List.ofFn (A i),k), List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩
    rw [tab_len _ _ (by simpa [W] using hn')] at hc
    omega
  · have hble : Nat.ble (packed W / 256^k % 256) (n-1) = false := ble_off ht
    change (if Nat.ble (packed W / 256^k % 256) (n-1) then true else _) = true at hS
    rw [hble] at hS
    simp only [Bool.false_eq_true, if_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hS
    obtain ⟨z, _, ⟨hz, hne⟩, hall⟩ := hS
    apply kernel_tab A hA z hz hne
    intro i
    exact beq_iff_eq.mp (List.all_eq_true.mp hall _ (hmem i).1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma scan6 : scan 6 59 6 6 [] 0 0 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma scan7piece (a : ℕ) (ha : a ≤ 14) : scan 7 203 6 a [a] (a*a) a (1+256^a) = true := by
  interval_cases a <;> decide +kernel

lemma scan7 : scan 7 203 7 14 [] 0 0 1 = true := by
  rw [scan, List.all_eq_true]
  intro a ha
  have h := List.mem_range.mp ha
  simpa only [zero_add, one_mul] using scan7piece a (by omega)

lemma upper {n b k : ℕ} (hn' : n+1 ≤ 7)
    (hbig : (n+1)*k*k < b*(3*3)) (hk : (n+1)^(n+1) < (2^n * (k+1))^2)
    (hScan : scan (n+1) b (n+1) k [] 0 0 1 = true)
    (B : Fin (n+1) → Fin (n+1) → Bool) (hn : (cubeMatrix B).det ≠ 0) :
    (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) ≤ (b : ℚ) := by
  apply int_to_rat_upper B hn
  intro A hAs hA
  obtain ⟨d, w, hd, hw, hsol⟩ := reduced A hAs hA hk
  obtain ⟨T, σ, hTs, hT, hm, hrow⟩ := normalize A w d hAs hA hsol
  have hpos : 0 < d.natAbs := Nat.pos_of_ne_zero (by simpa using hd)
  have h := finite_upper (Nat.succ_pos n) hn' hbig hScan T hTs hT _ hm (fun i => hw (σ i)) _ hpos hrow
  rw [Equiv.sum_comp σ (fun i => (w i).natAbs * (w i).natAbs)] at h
  exact ⟨d, w, hd, hsol, h⟩

def B6 : Fin 6 → Fin 6 → Bool :=
  ![![true,true,true,false,true,false], ![false,false,true,true,true,false], ![false,true,false,true,true,false],
    ![false,true,true,false,false,true], ![true,false,false,true,false,true], ![false,false,false,false,true,true]]
def B7 : Fin 7 → Fin 7 → Bool :=
  ![![true,true,true,true,true,false,false], ![false,true,true,true,false,true,false], ![false,false,false,true,true,true,false],
    ![false,false,true,false,true,true,false], ![false,false,true,true,false,false,true], ![false,true,false,false,true,false,true],
    ![true,false,false,false,false,true,true]]
def C6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of
  ![![1,0,0,0,1,0], ![1,0,1,1,1,0], ![1,1,0,1,1,0], ![1,1,1,1,2,0], ![2,1,1,1,2,1], ![2,1,1,2,3,1]]
def C7 : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of
  ![![1,0,0,0,0,0,1], ![1,1,0,0,0,1,1], ![2,1,0,1,1,1,2], ![2,1,1,0,1,1,2],
    ![3,1,1,1,1,2,3], ![3,2,1,1,1,2,4], ![4,2,1,1,2,3,5]]

lemma det_witness {n : ℕ} {B : Fin n → Fin n → Bool} {C : Matrix (Fin n) (Fin n) ℚ}
    (h : cubeMatrix B * C = (2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) : (cubeMatrix B).det ≠ 0 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro hz
  rw [hz, zero_mul] at hd
  exact (by positivity : (0:ℚ) < 2 ^ Fintype.card (Fin n)).ne hd

lemma solve_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ}
    (hn : M.det ≠ 0) (h : M.mulVec v = fun _ => 1) : M⁻¹.mulVec (fun _ => 1) = v := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]

lemma witness6 : ∃ B : Fin 6 → Fin 6 → Bool, (cubeMatrix B).det ≠ 0 ∧
    (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) = 59 := by
  have h : cubeMatrix B6 * C6 = (2 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hn := det_witness h
  refine ⟨B6, hn, ?_⟩
  rw [solve_eq (v := ![1,2,2,3,4,5]) hn (by funext i; fin_cases i <;> decide +kernel)]
  decide +kernel

lemma witness7 : ∃ B : Fin 7 → Fin 7 → Bool, (cubeMatrix B).det ≠ 0 ∧
    (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) = 203 := by
  have h : cubeMatrix B7 * C7 = (2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hn := det_witness h
  refine ⟨B7, hn, ?_⟩
  rw [solve_eq (v := ![1,2,4,4,6,7,9]) hn (by funext i; fin_cases i <;> decide +kernel)]
  decide +kernel

lemma val_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hn : M.det ≠ 0) :
    val M = ∑ i, (M⁻¹.mulVec (fun _ => 1) i)^2 := by
  rw [val, if_neg hn]
  apply Finset.sum_congr rfl
  intro i _
  have H := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer M (fun _ => 1) (isUnit_iff_ne_zero.mpr hn)) i
  have E : withColOnes M i = M.updateCol i (fun _ => 1) := by
    ext r c
    by_cases h : c = i
    · subst c; simp [withColOnes]
    · simp [withColOnes, h, Matrix.updateCol_ne h]
  rw [E]
  congr 1
  apply (div_eq_iff hn).mpr
  rw [mul_comm]
  exact H.symm

lemma a_eq {n : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (hl : ∃ B : Fin n → Fin n → Bool, (cubeMatrix B).det ≠ 0 ∧
      (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) = b)
    (hu : ∀ B : Fin n → Fin n → Bool, (cubeMatrix B).det ≠ 0 →
      (∑ i, ((cubeMatrix B)⁻¹.mulVec (fun _ => 1) i) ^ 2) ≤ b) : a n = b.num := by
  classical
  unfold a
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    let B : Fin n → Fin n → Bool := fun i j => f (i,j)
    change val (cubeMatrix B) ≤ b
    by_cases h : (cubeMatrix B).det = 0
    · simpa [val, h] using hb
    · rw [val_eq _ h]
      exact hu B h
  · apply Finset.le_max'
    obtain ⟨B, hB, hv⟩ := hl
    refine Finset.mem_image.mpr ⟨fun p => B p.1 p.2, Finset.mem_univ _, ?_⟩
    change val (cubeMatrix B) = b
    rw [val_eq _ hB, hv]
end CubeAudit

open OMA.S_oeis_a361087 CubeAudit

theorem OMA.solution : type_of% @OMA.S_oeis_a361087.main := by
  change a 6 = 59 ∧ a 7 = 203
  have h6 := a_eq (by decide) witness6 (upper (by decide) (by decide) (by decide) scan6)
  have h7 := a_eq (by decide) witness7 (upper (by decide) (by decide) (by decide) scan7)
  exact ⟨h6, h7⟩
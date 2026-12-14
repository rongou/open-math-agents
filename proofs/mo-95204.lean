import OMAStatements.S_mo_95204
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X171w8A
open OMA.S_mo_95204

instance instTC {d : ℕ} (S : ProjectiveChowSystem d) : AddCommGroup (TotalCycle S) :=
  inferInstanceAs (AddCommGroup (∀ k : Fin (d + 1), S.A k.val))

lemma natScale_eq {G : Type} [AddCommGroup G] (n : ℕ) (x : G) : natScale n x = n • x := by
  induction n with
  | zero => simp [natScale]
  | succ n ih => rw [natScale, ih, succ_nsmul]

lemma intScale_eq {G : Type} [AddCommGroup G] (m : ℤ) (x : G) : intScale m x = m • x := by
  cases m with
  | ofNat n => rw [intScale, natScale_eq]; simp
  | negSucc n => rw [intScale, natScale_eq, negSucc_zsmul]

lemma sumInt_eq (m : ℕ) (f : ℕ → ℤ) : sumInt m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumInt, ih, Finset.sum_range_succ]

variable {d : ℕ}

lemma totalAdd_eq (S : ProjectiveChowSystem d) (x y : TotalCycle S) :
    totalAdd S x y = x + y := rfl

lemma totalZero_eq (S : ProjectiveChowSystem d) : totalZero S = 0 := rfl

lemma totalIntScale_eq (S : ProjectiveChowSystem d) (m : ℤ) (x : TotalCycle S) :
    totalIntScale S m x = m • x := by
  funext k
  rw [totalIntScale, intScale_eq]
  rfl

lemma sumTotal_eq (S : ProjectiveChowSystem d) (m : ℕ) (f : ℕ → TotalCycle S) :
    sumTotal S m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTotal, ih, Finset.sum_range_succ, totalAdd_eq]

lemma c1_zero (S : ProjectiveChowSystem d) (k : ℕ) : S.c1 k 0 = 0 := by
  have h := S.c1_add k 0 0
  rw [add_zero] at h
  simpa using h

lemma deg_zero (S : ProjectiveChowSystem d) : S.deg 0 = 0 := by
  have h := S.deg_add 0 0
  rw [add_zero] at h
  simpa using h

def Hm (S : ProjectiveChowSystem d) : Module.End ℤ (TotalCycle S) :=
  AddMonoidHom.toIntLinearMap
    { toFun := hMap S
      map_zero' := by
        funext k
        show hMap S 0 k = (0 : S.A k.val)
        unfold hMap
        split_ifs
        · exact c1_zero S _
        · rfl
      map_add' := fun x y => by
        funext k
        show hMap S (x + y) k = hMap S x k + hMap S y k
        unfold hMap
        split_ifs
        · exact S.c1_add _ _ _
        · exact (add_zero 0).symm }

lemma Hm_apply (S : ProjectiveChowSystem d) (x : TotalCycle S) : Hm S x = hMap S x := rfl

lemma hPow_eq (S : ProjectiveChowSystem d) (j : ℕ) (x : TotalCycle S) :
    hPow S j x = (Hm S ^ j) x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hPow, ih, pow_succ', Module.End.mul_apply, Hm_apply]

lemma hPow_vanish (S : ProjectiveChowSystem d) : ∀ (j : ℕ) (x : TotalCycle S)
    (k : Fin (d + 1)), d < k.val + j → hPow S j x k = 0 := by
  intro j
  induction j with
  | zero => intro x k hk; have := k.isLt; omega
  | succ j ih =>
    intro x k hk
    show hMap S (hPow S j x) k = 0
    unfold hMap
    split_ifs with h
    · rw [ih x ⟨k.val + 1, h⟩ (by simp only; omega)]
      exact c1_zero S _
    · rfl

lemma Hm_pow_d1 (S : ProjectiveChowSystem d) : Hm S ^ (d + 1) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply, ← hPow_eq]
  funext k
  exact hPow_vanish S (d + 1) x k (by omega)

lemma Hm_pow_zero (S : ProjectiveChowSystem d) {n : ℕ} (hn : d + 1 ≤ n) : Hm S ^ n = 0 :=
  pow_eq_zero_of_le hn (Hm_pow_d1 S)

def ext' (P : TruncPoly d) (i : ℕ) : ℤ := if h : i < d + 1 then P ⟨i, h⟩ else 0

lemma evalOp_eq' (S : ProjectiveChowSystem d) (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = ∑ i ∈ Finset.range (d + 1), ext' P i • hPow S i x := by
  rw [evalOp, sumTotal_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dif_pos hi, totalIntScale_eq, ext', dif_pos hi]

lemma evalOp_eq (S : ProjectiveChowSystem d) (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = ∑ i ∈ Finset.range (d + 1), ext' P i • (Hm S ^ i) x := by
  rw [evalOp_eq']
  simp only [hPow_eq]

def E (S : ProjectiveChowSystem d) (p : ℤ[X]) : Module.End ℤ (TotalCycle S) :=
  ∑ i ∈ Finset.range (d + 1), p.coeff i • Hm S ^ i

lemma E_eq_aeval (S : ProjectiveChowSystem d) (p : ℤ[X]) : E S p = aeval (Hm S) p := by
  rw [aeval_eq_sum_range' (n := max (p.natDegree + 1) (d + 1)) (by omega), E]
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [Hm_pow_zero S hi, smul_zero]

lemma E_congr (S : ProjectiveChowSystem d) (p q : ℤ[X])
    (h : ∀ n, n < d + 1 → p.coeff n = q.coeff n) : E S p = E S q := by
  unfold E
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

noncomputable def toPoly (P : TruncPoly d) : ℤ[X] := ∑ i ∈ Finset.range (d + 1), monomial i (ext' P i)

lemma coeff_toPoly (P : TruncPoly d) (n : ℕ) : (toPoly P).coeff n = ext' P n := by
  rw [toPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range] at h
    simp [ext', h]

lemma evalOp_E (S : ProjectiveChowSystem d) (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = E S (toPoly P) x := by
  rw [evalOp_eq, E, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_toPoly, LinearMap.smul_apply]

lemma iter_heq (S : ProjectiveChowSystem d) : ∀ (j : ℕ) (hj : j ≤ d) (k : Fin (d + 1)),
    k.val = d - j → HEq (hPow S j (fundTotal S) k) (S.iterC1Fund j hj) := by
  intro j
  induction j with
  | zero =>
    intro hj k hk
    have hk' : k.val = d := by omega
    show HEq (fundTotal S k) _
    unfold fundTotal
    rw [dif_pos hk']
    have h0 : S.iterC1Fund 0 hj = S.fund := S.iterC1Fund_zero
    rw [h0]
    exact eqRec_heq _ _
  | succ j ih =>
    intro hj k hk
    obtain ⟨kv, hkv⟩ := k
    simp only at hk
    subst hk
    show HEq (hMap S (hPow S j (fundTotal S)) ⟨d - (j + 1), hkv⟩) _
    unfold hMap
    have hk1 : d - (j + 1) + 1 < d + 1 := by omega
    rw [dif_pos hk1, S.iterC1Fund_succ j hj]
    apply heq_of_eq
    congr 1
    apply eq_of_heq
    exact (ih (Nat.le_of_succ_le hj) ⟨d - (j + 1) + 1, hk1⟩ (by simp only; omega)).trans
      (eqRec_heq _ _).symm

lemma key_eq (S : ProjectiveChowSystem d) :
    hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩ =
      (Nat.sub_self d ▸ S.iterC1Fund d (Nat.le_refl d) : S.A 0) :=
  eq_of_heq ((iter_heq S d (Nat.le_refl d) ⟨0, Nat.zero_lt_succ d⟩ (by simp)).trans
    (eqRec_heq _ _).symm)

lemma key_pos (S : ProjectiveChowSystem d) :
    0 < S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) := by
  rw [key_eq]
  exact S.deg_pos

def dg (S : ProjectiveChowSystem d) : TotalCycle S →+ ℤ where
  toFun x := S.deg (x ⟨0, Nat.zero_lt_succ d⟩)
  map_zero' := deg_zero S
  map_add' x y := S.deg_add _ _

lemma torsion (S : ProjectiveChowSystem d) (m : ℤ)
    (h : m • (Hm S ^ d) (fundTotal S) = 0) : m = 0 := by
  have h2 := congrArg (dg S) h
  rw [map_zsmul, map_zero, ← hPow_eq] at h2
  have hp := key_pos S
  change m • S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) = 0 at h2
  rw [smul_eq_mul] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · omega

lemma inj_fund (S : ProjectiveChowSystem d) (P Q : TruncPoly d)
    (h : evalOp S P (fundTotal S) = evalOp S Q (fundTotal S)) : P = Q := by
  rw [evalOp_eq, evalOp_eq] at h
  have h' : ∑ i ∈ Finset.range (d + 1), (ext' P i - ext' Q i) • (Hm S ^ i) (fundTotal S) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have claim : ∀ n, n < d + 1 → ext' P n - ext' Q n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      apply torsion S
      have h2 := congrArg (Hm S ^ (d - n)) h'
      rw [map_sum, map_zero, Finset.sum_eq_single n] at h2
      · rw [map_zsmul, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)] at h2
        exact h2
      · intro i hi hin
        rw [map_zsmul, ← Module.End.mul_apply, ← pow_add]
        rcases lt_or_gt_of_ne hin with hlt | hgt
        · rw [ih i hlt (by omega), zero_smul]
        · rw [Hm_pow_zero S (by simp only [Finset.mem_range] at hi; omega),
            LinearMap.zero_apply, smul_zero]
      · intro hn'
        exact absurd (Finset.mem_range.mpr hn) hn'
  funext j
  have := claim j.val j.isLt
  simp only [ext', j.isLt, dif_pos, Fin.eta] at this
  exact sub_eq_zero.mp this


lemma inj_all (S : ProjectiveChowSystem d) (P Q : TruncPoly d)
    (h : ∀ x, evalOp S P x = evalOp S Q x) : P = Q := inj_fund S P Q (h _)

lemma ev_one (S : ProjectiveChowSystem d) (x : TotalCycle S) : evalOp S tpOne x = x := by
  rw [evalOp_E, E_congr S _ 1, E_eq_aeval, map_one]
  · rfl
  · intro n hn
    rw [coeff_toPoly, coeff_one]
    simp only [ext', tpOne, dif_pos hn]

lemma ev_T (S : ProjectiveChowSystem d) (x : TotalCycle S) : evalOp S tpT x = hMap S x := by
  rw [evalOp_E, E_congr S _ X, E_eq_aeval, aeval_X]
  · rfl
  · intro n hn
    rw [coeff_toPoly, coeff_X]
    simp only [ext', tpT, dif_pos hn]
    split_ifs <;> omega

lemma ev_add (S : ProjectiveChowSystem d) (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x) := by
  rw [evalOp_E, evalOp_E, evalOp_E, totalAdd_eq, E_congr S _ (toPoly P + toPoly Q),
    E_eq_aeval, E_eq_aeval, E_eq_aeval, map_add, LinearMap.add_apply]
  intro n hn
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly]
  simp only [ext', tpAdd, dif_pos hn]

lemma ev_mul (S : ProjectiveChowSystem d) (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x) := by
  rw [evalOp_E, evalOp_E, evalOp_E, E_congr S _ (toPoly P * toPoly Q),
    E_eq_aeval, E_eq_aeval, E_eq_aeval, map_mul, Module.End.mul_apply]
  intro n hn
  rw [coeff_mul, coeff_toPoly]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (toPoly P).coeff i * (toPoly Q).coeff j)]
  simp only [coeff_toPoly]
  simp only [ext', dif_pos hn, tpMul, sumInt_eq]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma tors (S : ProjectiveChowSystem d) (j : Fin (d + 1)) (m : ℤ)
    (h : totalIntScale S m (hPow S j.val (fundTotal S)) = totalZero S) : m = 0 := by
  rw [totalIntScale_eq, hPow_eq, totalZero_eq] at h
  apply torsion S
  have h2 := congrArg (Hm S ^ (d - j.val)) h
  rw [map_zsmul, map_zero, ← Module.End.mul_apply, ← pow_add,
    Nat.sub_add_cancel (by have := j.isLt; omega)] at h2
  exact h2

lemma nilp (S : ProjectiveChowSystem d) (x : TotalCycle S) :
    hPow S (d + 1) x = totalZero S := by
  funext k
  exact hPow_vanish S (d + 1) x k (by omega)

lemma hd_ne (S : ProjectiveChowSystem d) : hPow S d (fundTotal S) ≠ totalZero S := by
  intro h
  have := key_pos S
  rw [h] at this
  change 0 < S.deg 0 at this
  rw [deg_zero] at this
  exact lt_irrefl _ this

/-! Part 2 -/

section push

variable {n : ℕ} {hdn : d ≤ n} {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}

lemma push_zero (F : ProperPushforward hdn S T) (k : ℕ) : F.push k 0 = 0 := by
  have h := F.push_add k 0 0
  rw [add_zero] at h
  simpa using h

def Phi (F : ProperPushforward hdn S T) : TotalCycle S →+ TotalCycle T where
  toFun := pushTotal F
  map_zero' := by
    funext k
    show pushTotal F 0 k = (0 : T.A k.val)
    unfold pushTotal
    split_ifs
    · exact push_zero F _
    · rfl
  map_add' x y := by
    funext k
    show pushTotal F (x + y) k = pushTotal F x k + pushTotal F y k
    unfold pushTotal
    split_ifs
    · exact F.push_add _ _ _
    · exact (add_zero 0).symm

lemma push_hMap (F : ProperPushforward hdn S T) (x : TotalCycle S) :
    pushTotal F (hMap S x) = hMap T (pushTotal F x) := by
  funext k
  simp only [pushTotal, hMap]
  split_ifs with h1 h2 h3 h4 h5 <;>
    first
    | exact F.push_c1 _ _
    | omega
    | simp only [push_zero, c1_zero]

lemma push_hPow (F : ProperPushforward hdn S T) (j : ℕ) (x : TotalCycle S) :
    pushTotal F (hPow S j x) = hPow T j (pushTotal F x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hPow, hPow, push_hMap, ih]

lemma push_eval (F : ProperPushforward hdn S T) (P : TruncPoly d) (x : TotalCycle S) :
    pushTotal F (evalOp S P x) = evalOp T (padPoly P) (pushTotal F x) := by
  rw [evalOp_eq', evalOp_eq']
  have h1 : pushTotal F (∑ i ∈ Finset.range (d + 1), ext' P i • hPow S i x) =
      ∑ i ∈ Finset.range (d + 1), ext' P i • pushTotal F (hPow S i x) := by
    change Phi F _ = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  rw [h1]
  simp only [push_hPow]
  have hpad : ∀ i, ext' (padPoly P : TruncPoly n) i = ext' P i := by
    intro i
    simp only [ext', padPoly]
    split_ifs <;> first | rfl | omega
  simp only [hpad]
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    have : ext' P i = 0 := by
      simp only [ext']
      split_ifs <;> first | rfl | omega
    rw [this, zero_smul]

end push


/-! Parts 3 and 4 -/

def qc1 : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => (p.1 + p.2, 0)
  | 1, p => (p.1, p.1)
  | _, _ => 0

lemma qc1_add (k : ℕ) (x y : ℤ × ℤ) : qc1 k (x + y) = qc1 k x + qc1 k y := by
  match k with
  | 0 => simp only [qc1, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]; ring_nf
  | 1 => simp only [qc1, Prod.fst_add, Prod.mk_add_mk]
  | k + 2 => simp only [qc1, add_zero]

def cIter (d : ℕ) (c : ℕ → ℤ × ℤ → ℤ × ℤ) (f : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => f
  | j + 1 => c (d - (j + 1)) (cIter d c f j)

def cIterZ : ℕ → ℤ
  | _ => 1

lemma cast_const {T : Type} {a b : ℕ} (h : a = b) (y : T) :
    (h ▸ y : (fun _ : ℕ => T) b) = y := by
  subst h; rfl

def Q2 : ProjectiveChowSystem 2 where
  A := fun _ => ℤ × ℤ
  instA := fun _ => inferInstance
  fund := ((1 : ℤ), (0 : ℤ))
  c1 := qc1
  c1_add := qc1_add
  deg := fun p => p.1
  deg_add := fun _ _ => rfl
  iterC1Fund := fun j _ => cIter 2 qc1 ((1 : ℤ), (0 : ℤ)) j
  iterC1Fund_zero := rfl
  iterC1Fund_succ := fun j hj => by
    simp only [cIter]
    congr 1
    exact (cast_const _ _).symm
  deg_pos := by
    decide

def Pd (d : ℕ) : ProjectiveChowSystem d where
  A := fun _ => ℤ
  instA := fun _ => inferInstance
  fund := (1 : ℤ)
  c1 := fun _ x => x
  c1_add := fun _ _ _ => rfl
  deg := fun x => x
  deg_add := fun _ _ => rfl
  iterC1Fund := fun _ _ => (1 : ℤ)
  iterC1Fund_zero := rfl
  iterC1Fund_succ := fun j hj => (cast_const _ _).symm
  deg_pos := by
    exact lt_of_lt_of_eq Int.one_pos (cast_const (T := ℤ) (Nat.sub_self d) 1).symm

lemma Q2_deg : Q2.deg (hPow Q2 2 (fundTotal Q2) ⟨0, by decide⟩) = 2 := by
  rw [key_eq]
  decide

lemma Pd_deg (d : ℕ) :
    (Pd d).deg (hPow (Pd d) d (fundTotal (Pd d)) ⟨0, Nat.zero_lt_succ d⟩) = 1 := by
  rw [key_eq]
  exact cast_const (T := ℤ) (Nat.sub_self d) 1

lemma Q2_ker : ∃ α : Q2.A 1, α ≠ 0 ∧ Q2.c1 0 α = 0 := by
  refine ⟨((1 : ℤ), (-1 : ℤ)), ?_, ?_⟩
  · show ((1 : ℤ), (-1 : ℤ)) ≠ 0
    decide
  · show qc1 0 ((1 : ℤ), (-1 : ℤ)) = 0
    decide

end OMA.X171w8A

theorem OMA.solution : type_of% @OMA.S_mo_95204.main := by
  refine ⟨fun d S => ⟨OMA.X171w8A.nilp S, OMA.X171w8A.hd_ne S, OMA.X171w8A.ev_one S,
      OMA.X171w8A.ev_T S, OMA.X171w8A.ev_add S, OMA.X171w8A.ev_mul S,
      OMA.X171w8A.inj_all S, OMA.X171w8A.inj_fund S, OMA.X171w8A.tors S⟩,
    fun d n hdn S T F => ⟨OMA.X171w8A.push_eval F, ?_⟩,
    ⟨OMA.X171w8A.Q2, OMA.X171w8A.Q2_deg, OMA.X171w8A.Q2_ker, OMA.X171w8A.inj_all _⟩,
    fun d => ⟨OMA.X171w8A.Pd d, OMA.X171w8A.Pd_deg d, OMA.X171w8A.inj_all _⟩⟩
  rw [F.push_deg]
  exact OMA.X171w8A.key_pos S

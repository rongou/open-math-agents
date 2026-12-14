import OMAStatements.S_mo_412573
import Mathlib
-- Credit: @pankajarm

open PowerSeries OMA.S_mo_412573

namespace X188w3B

variable {R : Type} [CommRing R]

lemma frs_eq (n : ℕ) (f : ℕ → R) : finRangeSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finRangeSum, ih, Finset.sum_range_succ]

lemma listSum_eq (L : List R) : listSum L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [listSum, ih, List.sum_cons]

lemma mk_ext {f g : ℕ → R} (h : mk f = mk g) : f = g := by
  funext n
  have := congrArg (coeff n) h
  simpa using this

lemma mk_fpsMul (f g : ℕ → R) : mk (fpsMul f g) = mk f * mk g := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)), fpsMul, frs_eq]
  simp

lemma mk_fpsOne : mk (fpsOne : ℕ → R) = 1 := by
  ext n
  cases n <;> simp [fpsOne, coeff_one]

lemma mk_fpsX : mk (fpsX : ℕ → R) = X := by
  ext n
  rcases n with _ | _ | n <;> simp [fpsX, coeff_X]

lemma mk_fpsShift (f : ℕ → R) : mk (fpsShift f) = X * mk f := by
  ext n
  rcases n with _ | n
  · simp [fpsShift]
  · rw [coeff_succ_X_mul]; simp [fpsShift]

lemma mk_fpsPow (f : ℕ → R) (k : ℕ) : mk (fpsPow f k) = mk f ^ k := by
  induction k with
  | zero => simp [fpsPow, mk_fpsOne]
  | succ k ih => rw [fpsPow, mk_fpsMul, ih, pow_succ]

lemma fpsPow_eq (f : ℕ → R) (k n : ℕ) : fpsPow f k n = coeff n (mk f ^ k) := by
  rw [← mk_fpsPow, coeff_mk]

lemma coeff_pow_vanish (G : PowerSeries R) (hG : constantCoeff G = 0) (n d : ℕ) (h : n < d) :
    coeff n (G ^ d) = 0 := by
  have hX : X ∣ G := by rwa [X_dvd_iff]
  obtain ⟨G', rfl⟩ := hX
  rw [mul_pow, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

lemma coeff_subst_fin (G F : PowerSeries R) (hG : constantCoeff G = 0) (n : ℕ) :
    coeff n (subst G F) = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (G ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n+1))]
  · simp
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hd
    rw [coeff_pow_vanish G hG n d (by omega)]
    simp

lemma mk_fpsComp (f g : ℕ → R) (hg : g 0 = 0) :
    mk (fpsComp f g) = subst (mk g) (mk f) := by
  ext n
  have hG : constantCoeff (mk g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hg]
  rw [coeff_subst_fin _ _ hG, coeff_mk, fpsComp, frs_eq]
  apply Finset.sum_congr rfl
  intro d _
  rw [fpsPow_eq, coeff_mk]

lemma hs_of (G : PowerSeries R) (hG : constantCoeff G = 0) : HasSubst G :=
  HasSubst.of_constantCoeff_zero' hG

lemma cc_Xmul (f : PowerSeries R) : constantCoeff (X * f) = 0 := by simp

lemma subst_one' (G : PowerSeries R) (hG : constantCoeff G = 0) :
    subst G (1 : PowerSeries R) = 1 := by
  rw [← coe_substAlgHom (hs_of G hG), map_one]

/-- equation E(m, c) in power-series form -/
def Eq1 (M C : PowerSeries R) : Prop := M = X * subst M C

lemma part1_ps (M C : PowerSeries R) (hM : constantCoeff M = 0) (hC : constantCoeff C = 1) :
    Eq1 M C ↔ ∃ O : PowerSeries R, coeff 0 O = 0 ∧ coeff 1 O = 1 ∧ subst M O = X ∧ O * C = X := by
  have hs := hs_of M hM
  constructor
  · intro h
    have hu : IsUnit C := by rw [isUnit_iff_constantCoeff, hC]; exact isUnit_one
    obtain ⟨U, hU⟩ := hu.exists_right_inv
    refine ⟨X * U, by simp, ?_, ?_, ?_⟩
    · rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
      have := congrArg constantCoeff hU
      rw [map_mul, hC, one_mul, map_one] at this
      exact this
    · rw [subst_mul hs, subst_X hs]
      have h' : M * subst M U = X * (subst M C * subst M U) := by
        rw [← mul_assoc, ← show M = X * subst M C from h]
      rw [h', ← subst_mul hs, hU, subst_one' M hM, mul_one]
    · rw [mul_assoc, mul_comm U, hU, mul_one]
  · rintro ⟨O, -, -, h1, h2⟩
    have := congrArg (subst M) h2
    rw [subst_mul hs, h1, subst_X hs] at this
    exact this.symm


lemma comp_left_cancel (O Q M : PowerSeries R) (hO : constantCoeff O = 0)
    (hM : constantCoeff M = 0) (hQ : subst O Q = X) (h : subst M O = X) : M = Q := by
  calc M = subst M X := (subst_X (hs_of M hM)).symm
    _ = subst M (subst O Q) := by rw [hQ]
    _ = subst (subst M O) Q := subst_comp_subst_apply (hs_of O hO) (hs_of M hM) Q
    _ = subst X Q := by rw [h]
    _ = Q := X_subst Q

lemma left_inv_exists (O : PowerSeries R) (hO : constantCoeff O = 0) (h1 : coeff 1 O = 1) :
    ∃ Q : PowerSeries R, subst O Q = X := by
  have hu : IsUnit (coeff 1 O) := by rw [h1]; exact isUnit_one
  exact ⟨substInvOfIsUnit O hu, subst_substInvOfIsUnit_left O hO hu⟩

lemma right_inv_of_left (O M : PowerSeries R) (hO : constantCoeff O = 0)
    (hM : constantCoeff M = 0) (hM1 : coeff 1 M = 1) (h : subst O M = X) : subst M O = X := by
  obtain ⟨Q, hQ⟩ := left_inv_exists M hM hM1
  have := comp_left_cancel M Q O hM hO hQ h
  rw [this, hQ]

lemma uniq_M (M M' C : PowerSeries R) (hM : constantCoeff M = 0) (hM' : constantCoeff M' = 0)
    (hC : constantCoeff C = 1) (h : Eq1 M C) (h' : Eq1 M' C) : M = M' := by
  obtain ⟨O, h0, h1, h2, h3⟩ := (part1_ps M C hM hC).1 h
  obtain ⟨O', h0', h1', h2', h3'⟩ := (part1_ps M' C hM' hC).1 h'
  have hu : IsUnit C := by rw [isUnit_iff_constantCoeff, hC]; exact isUnit_one
  obtain ⟨U, hU⟩ := hu.exists_right_inv
  have hOO : O = O' := by
    calc O = O * C * U := by rw [mul_assoc, hU, mul_one]
      _ = O' * C * U := by rw [h3, h3']
      _ = O' := by rw [mul_assoc, hU, mul_one]
  subst hOO
  have hO : constantCoeff O = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  obtain ⟨Q, hQ⟩ := left_inv_exists O hO h1
  rw [comp_left_cancel O Q M hO hM hQ h2, comp_left_cancel O Q M' hO hM' hQ h2']

lemma coeff_subst_Xmul (G F : PowerSeries R) (n : ℕ) :
    coeff n (subst (X * G) F) = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff (n - d) (G ^ d) := by
  rw [coeff_subst_fin _ _ (cc_Xmul G)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_pow, coeff_X_pow_mul', if_pos (by simp at hd; omega)]

/-! ## Combinatorics -/

lemma listRange_sum (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

lemma sum_flatMap' {α : Type} (L : List α) (g : α → List R) :
    (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma forest_sum {α : Type} (ofSize : ℕ → List α) (w : α → R) (wf : List α → R)
    (hwf0 : wf [] = 1) (hwf : ∀ t ts, wf (t :: ts) = w t * wf ts) (k s : ℕ) :
    ((forestEnum ofSize k s).map wf).sum =
      coeff s (mk (fun i => ((ofSize i).map w).sum) ^ k) := by
  induction k generalizing s with
  | zero =>
    rcases s with _ | s
    · simp [forestEnum, hwf0]
    · simp [forestEnum, coeff_one]
  | succ k ih =>
    simp only [forestEnum]
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (mk fun i => ((ofSize i).map w).sum) *
        coeff j ((mk fun i => ((ofSize i).map w).sum) ^ k)), ← listRange_sum]
    rw [List.map_flatMap, sum_flatMap']
    congr 1
    apply List.map_congr_left
    intro i _
    rw [List.map_flatMap, sum_flatMap', coeff_mk, ← ih (s - i), ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro ts _
    simp [hwf]

lemma forestEnum_length {α : Type} (ofSize : ℕ → List α) (k s : ℕ) :
    ∀ cs ∈ forestEnum ofSize k s, cs.length = k := by
  induction k generalizing s with
  | zero =>
    rcases s with _ | s <;> simp [forestEnum]
  | succ k ih =>
    intro cs hcs
    simp only [forestEnum, List.mem_flatMap, List.mem_map] at hcs
    obtain ⟨i, -, t, -, ts, hts, rfl⟩ := hcs
    simp [ih _ ts hts]

lemma forestEnum_congr {α : Type} (o1 o2 : ℕ → List α) (k s : ℕ)
    (h : ∀ i ≤ s, o1 i = o2 i) : forestEnum o1 k s = forestEnum o2 k s := by
  induction k generalizing s with
  | zero => rcases s with _ | s <;> simp [forestEnum]
  | succ k ih =>
    simp only [forestEnum]
    unfold List.flatMap
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [h i (by omega), ih (s - i) (fun j hj => h j (by omega))]


lemma ptw_node (c : ℕ → R) (cs : List PlaneTree) :
    planeTreeWeight c (.node cs) = c cs.length * planeTreeWeight.planeForestWeight c cs := by
  simp [planeTreeWeight]

lemma pfw_nil (c : ℕ → R) : planeTreeWeight.planeForestWeight c [] = 1 := by
  simp [planeTreeWeight.planeForestWeight]

lemma pfw_cons (c : ℕ → R) (t : PlaneTree) (ts : List PlaneTree) :
    planeTreeWeight.planeForestWeight c (t :: ts) =
      planeTreeWeight c t * planeTreeWeight.planeForestWeight c ts := by
  simp [planeTreeWeight.planeForestWeight]

lemma ftw_branch (m : ℕ → R) (cs : List FullTree) :
    fullTreeWeight m (.branch cs) = (-m (cs.length - 1)) * fullTreeWeight.fullForestWeight m cs := by
  simp [fullTreeWeight]

lemma ffw_nil (m : ℕ → R) : fullTreeWeight.fullForestWeight m [] = 1 := by
  simp [fullTreeWeight.fullForestWeight]

lemma ffw_cons (m : ℕ → R) (t : FullTree) (ts : List FullTree) :
    fullTreeWeight.fullForestWeight m (t :: ts) =
      fullTreeWeight m t * fullTreeWeight.fullForestWeight m ts := by
  simp [fullTreeWeight.fullForestWeight]

lemma ptos_succ (n : ℕ) : planeTreesOfSize (n + 1) =
    (List.range (n + 1)).flatMap fun j =>
      (forestEnum planeTreesOfSize (j + 1) (n - j)).map PlaneTree.node := by
  rw [planeTreesOfSize]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [forestEnum_congr _ planeTreesOfSize]
  intro i hi
  rw [if_pos (by omega)]

lemma ftos_succ (n : ℕ) : fullTreesOfRank (n + 1) =
    (List.range (n + 1)).flatMap fun j =>
      (forestEnum fullTreesOfRank (j + 2) (n - j)).map FullTree.branch := by
  rw [fullTreesOfRank]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [forestEnum_congr _ fullTreesOfRank]
  intro i hi
  rw [if_pos (by omega)]

lemma fmp_rec (c : ℕ → R) (n : ℕ) : freeMomentPoly c (n + 1) =
    ∑ j ∈ Finset.range (n + 1), c (j + 1) * coeff (n - j) (mk (freeMomentPoly c) ^ (j + 1)) := by
  have hF : (fun i => ((planeTreesOfSize i).map (planeTreeWeight c)).sum) = freeMomentPoly c := by
    funext i; rw [freeMomentPoly, listSum_eq]
  rw [freeMomentPoly, listSum_eq, ptos_succ, List.map_flatMap, sum_flatMap', listRange_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hF, ← forest_sum planeTreesOfSize (planeTreeWeight c) (planeTreeWeight.planeForestWeight c)
    (pfw_nil c) (pfw_cons c), List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro cs hcs
  simp only [Function.comp_apply, ptw_node, forestEnum_length _ _ _ cs hcs]

lemma csp_rec (m : ℕ → R) (n : ℕ) : compInvShiftPoly m (n + 1) =
    ∑ j ∈ Finset.range (n + 1), (-m (j + 1)) * coeff (n - j) (mk (compInvShiftPoly m) ^ (j + 2)) := by
  have hF : (fun i => ((fullTreesOfRank i).map (fullTreeWeight m)).sum) = compInvShiftPoly m := by
    funext i; rw [compInvShiftPoly, listSum_eq]
  rw [compInvShiftPoly, listSum_eq, ftos_succ, List.map_flatMap, sum_flatMap', listRange_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hF, ← forest_sum fullTreesOfRank (fullTreeWeight m) (fullTreeWeight.fullForestWeight m)
    (ffw_nil m) (ffw_cons m), List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro cs hcs
  simp only [Function.comp_apply, ftw_branch, forestEnum_length _ _ _ cs hcs]
  rfl

lemma fcp_rec (m : ℕ → R) (n : ℕ) : freeCumulantPoly m (n + 1) =
    ∑ j ∈ Finset.range (n + 1), m (j + 1) * coeff (n - j) (mk (compInvShiftPoly m) ^ (j + 1)) := by
  have hF : (fun i => ((fullTreesOfRank i).map (fullTreeWeight m)).sum) = compInvShiftPoly m := by
    funext i; rw [compInvShiftPoly, listSum_eq]
  rw [freeCumulantPoly, frs_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [listSum_eq, forest_sum fullTreesOfRank (fullTreeWeight m) (fullTreeWeight.fullForestWeight m)
    (ffw_nil m) (ffw_cons m), hF]


lemma fmp_zero (c : ℕ → R) : freeMomentPoly c 0 = c 0 := by
  simp [freeMomentPoly, planeTreesOfSize, listSum, ptw_node, pfw_nil]

lemma csp_zero (m : ℕ → R) : compInvShiftPoly m 0 = 1 := by
  simp [compInvShiftPoly, fullTreesOfRank, listSum, fullTreeWeight]

lemma fcp_zero (m : ℕ → R) : freeCumulantPoly m 0 = 1 := by
  simp [freeCumulantPoly]

lemma eq1_fmp (c : ℕ → R) (hc : c 0 = 1) : Eq1 (X * mk (freeMomentPoly c)) (mk c) := by
  unfold Eq1
  congr 1
  ext n
  rw [coeff_subst_Xmul]
  rcases n with _ | n
  · simp [fmp_zero]
  · rw [Finset.sum_range_succ', coeff_mk, fmp_rec]
    simp only [coeff_mk, pow_zero, coeff_one, Nat.add_sub_add_right]
    simp

lemma A_eq (m : ℕ → R) (hm : m 0 = 1) :
    subst (X * mk (compInvShiftPoly m)) (X * mk m) = X := by
  ext n
  rw [coeff_subst_Xmul]
  rcases n with _ | _ | p
  · simp
  · simp [Finset.sum_range_succ, hm, csp_zero, coeff_X]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [coeff_succ_X_mul, coeff_mk, Nat.add_sub_add_right, pow_one, hm, one_mul,
      coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, add_zero]
    rw [Nat.sub_zero, zero_add, pow_one, coeff_mk, csp_rec, coeff_X]
    simp only [show p + 1 + 1 ≠ 1 by omega, if_false]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    ring

lemma Cm_eq (m : ℕ → R) (hm : m 0 = 1) :
    mk (freeCumulantPoly m) = subst (X * mk (compInvShiftPoly m)) (mk m) := by
  ext n
  rw [coeff_subst_Xmul]
  rcases n with _ | n
  · simp [fcp_zero, hm]
  · rw [Finset.sum_range_succ', coeff_mk, fcp_rec]
    simp only [coeff_mk, pow_zero, coeff_one, Nat.add_sub_add_right]
    simp

lemma OC_eq (m : ℕ → R) (hm : m 0 = 1) :
    X * mk (compInvShiftPoly m) * mk (freeCumulantPoly m) = X := by
  have hs := hs_of _ (cc_Xmul (mk (compInvShiftPoly m)))
  rw [Cm_eq m hm]
  have h1 : subst (X * mk (compInvShiftPoly m)) (X : PowerSeries R) = X * mk (compInvShiftPoly m) :=
    subst_X hs
  calc X * mk (compInvShiftPoly m) * subst (X * mk (compInvShiftPoly m)) (mk m)
      = subst (X * mk (compInvShiftPoly m)) (X : PowerSeries R) *
          subst (X * mk (compInvShiftPoly m)) (mk m) := by rw [h1]
    _ = X := by rw [← subst_mul hs, A_eq m hm]

lemma MO_eq (m : ℕ → R) (hm : m 0 = 1) :
    subst (X * mk m) (X * mk (compInvShiftPoly m)) = X := by
  apply right_inv_of_left _ _ (cc_Xmul _) (cc_Xmul _)
  · rw [coeff_succ_X_mul, coeff_mk, hm]
  · exact A_eq m hm

lemma AC_one (m : ℕ → R) (hm : m 0 = 1) :
    mk (compInvShiftPoly m) * mk (freeCumulantPoly m) = 1 := by
  apply X_mul_cancel
  rw [← mul_assoc, OC_eq m hm, mul_one]

lemma c_uniq (m c : ℕ → R) (hm : m 0 = 1) (hc : c 0 = 1) (h : Eq1 (X * mk m) (mk c)) :
    c = freeCumulantPoly m := by
  have hM := cc_Xmul (mk m)
  have hC : constantCoeff (mk c) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hc]
  obtain ⟨O', h0', h1', h2', h3'⟩ := (part1_ps _ _ hM hC).1 h
  have hO' : constantCoeff O' = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0'
  have hu : IsUnit (coeff 1 (X * mk m)) := by rw [coeff_succ_X_mul, coeff_mk, hm]; exact isUnit_one
  set Rr := substInvOfIsUnit (X * mk m) hu
  have hR : subst Rr (X * mk m) = X := subst_substInvOfIsUnit_right _ hM hu
  have hRc : constantCoeff Rr = 0 := constantCoeff_substInvOfIsUnit _ hu
  have e1 := comp_left_cancel (X * mk m) O' Rr hM hRc h2' hR
  have e2 := comp_left_cancel (X * mk m) (X * mk (compInvShiftPoly m)) Rr hM hRc (MO_eq m hm) hR
  have hOO : O' = X * mk (compInvShiftPoly m) := e1.symm.trans e2
  rw [hOO] at h3'
  have h4 : mk (compInvShiftPoly m) * mk c = 1 := by
    apply X_mul_cancel; rw [← mul_assoc, h3', mul_one]
  have h5 := AC_one m hm
  apply mk_ext
  calc mk c = (mk (compInvShiftPoly m) * mk (freeCumulantPoly m)) * mk c := by rw [h5, one_mul]
    _ = (mk (compInvShiftPoly m) * mk c) * mk (freeCumulantPoly m) := by ring
    _ = mk (freeCumulantPoly m) := by rw [h4, one_mul]


lemma fmp_rec' (c : ℕ → R) (n : ℕ) : freeMomentPoly c (n + 1) =
    ∑ j ∈ Finset.range (n + 1), c (j + 1) * fpsPow (freeMomentPoly c) (j + 1) (n - j) := by
  simp only [fmp_rec, fpsPow_eq]

lemma csp_rec' (m : ℕ → R) (n : ℕ) : compInvShiftPoly m (n + 1) =
    ∑ j ∈ Finset.range (n + 1), (-m (j + 1)) * fpsPow (compInvShiftPoly m) (j + 2) (n - j) := by
  simp only [csp_rec, fpsPow_eq]

lemma fcp_rec' (m : ℕ → R) (n : ℕ) : freeCumulantPoly m (n + 1) =
    ∑ j ∈ Finset.range (n + 1), m (j + 1) * fpsPow (compInvShiftPoly m) (j + 1) (n - j) := by
  simp only [fcp_rec, fpsPow_eq]

lemma fpsPow_zero_n (f : ℕ → R) (n : ℕ) : fpsPow f 0 n = fpsOne n := rfl

lemma fpsPow_succ_n (f : ℕ → R) (k n : ℕ) :
    fpsPow f (k + 1) n = ∑ i ∈ Finset.range (n + 1), fpsPow f k i * f (n - i) := by
  rw [fpsPow, fpsMul, frs_eq]

lemma fpsOne_zero : (fpsOne 0 : R) = 1 := rfl
lemma fpsOne_succ (n : ℕ) : (fpsOne (n + 1) : R) = 0 := rfl

lemma ex_fmp (c : ℕ → R) (hc : c 0 = 1) :
    freeMomentPoly c 1 = c 1 ∧
       freeMomentPoly c 2 = c 2 + c 1 * c 1 ∧
       freeMomentPoly c 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 ∧
       freeMomentPoly c 4 =
         c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1 := by
  have h0 := fmp_zero c
  rw [hc] at h0
  have h1 : freeMomentPoly c 1 = c 1 := by
    rw [fmp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, h0]
  have h2 : freeMomentPoly c 2 = c 2 + c 1 * c 1 := by
    rw [fmp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1]
    ring
  have h3 : freeMomentPoly c 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 := by
    rw [fmp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1, h2]
    ring
  have h4 : freeMomentPoly c 4 =
         c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1 := by
    rw [fmp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1, h2, h3]
    ring
  exact ⟨h1, h2, h3, h4⟩


lemma ex_csp (m : ℕ → R) :
      compInvShiftPoly m 1 = -m 1 ∧
       compInvShiftPoly m 2 = 2 * m 1 * m 1 - m 2 ∧
       compInvShiftPoly m 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 ∧
       compInvShiftPoly m 4 =
         14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
           6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4 := by
  have h0 := csp_zero m
  have h1 : compInvShiftPoly m 1 = -m 1 := by
    rw [csp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, h0]
  have h2 : compInvShiftPoly m 2 = 2 * m 1 * m 1 - m 2 := by
    rw [csp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1]
    ring
  have h3 : compInvShiftPoly m 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 := by
    rw [csp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1, h2]
    ring
  have h4 : compInvShiftPoly m 4 =
         14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
           6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4 := by
    rw [csp_rec']
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ, h0, h1, h2, h3]
    ring
  exact ⟨h1, h2, h3, h4⟩

lemma ex_fcp (m : ℕ → R) :
      freeCumulantPoly m 1 = m 1 ∧
       freeCumulantPoly m 2 = m 2 - m 1 * m 1 ∧
       freeCumulantPoly m 3 = m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1 ∧
       freeCumulantPoly m 4 =
         m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 -
           5 * m 1 * m 1 * m 1 * m 1 := by
  obtain ⟨h1, h2, h3, -⟩ := ex_csp m
  have h0 := csp_zero m
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fcp_rec'] <;>
    simp [Finset.sum_range_succ, fpsPow_succ_n, fpsPow_zero_n, fpsOne_zero, fpsOne_succ,
      h0, h1, h2, h3] <;> ring

mutual
lemma ptw_one : ∀ t : PlaneTree, planeTreeWeight (fun _ => (1 : R)) t = 1
  | .node cs => by rw [ptw_node, pfw_one cs, mul_one]
lemma pfw_one : ∀ cs : List PlaneTree, planeTreeWeight.planeForestWeight (fun _ => (1 : R)) cs = 1
  | [] => pfw_nil _
  | t :: ts => by rw [pfw_cons, ptw_one t, pfw_one ts, mul_one]
end

end X188w3B

namespace X188w3B

lemma mk_coeff' {R : Type} [CommRing R] (O : PowerSeries R) : mk (fun n => coeff n O) = O := by
  ext n; rw [coeff_mk]

lemma fun_eq_iff_mk {R : Type} [CommRing R] (f g : ℕ → R) : f = g ↔ mk f = mk g :=
  ⟨fun h => by rw [h], mk_ext⟩

theorem part1' : ∀ (R : Type) [CommRing R] (m c : Nat → R),
      m 0 = 1 → c 0 = 1 →
      (fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) ↔
        ∃ o : Nat → R, o 0 = 0 ∧ o 1 = 1 ∧
          fpsComp o (fpsShift m) = fpsX ∧ fpsMul o c = fpsX) := by
  intro R _ m c _ hc
  have hsh : fpsShift m 0 = 0 := rfl
  have hC : constantCoeff (mk c) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hc]
  rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsComp _ _ hsh, mk_fpsX, mk_fpsShift]
  rw [show (X * mk m = X * subst (X * mk m) (mk c)) = Eq1 (X * mk m) (mk c) from rfl,
    part1_ps _ _ (cc_Xmul _) hC]
  constructor
  · rintro ⟨O, h0, h1, h2, h3⟩
    refine ⟨fun n => coeff n O, h0, h1, ?_, ?_⟩
    · rw [fun_eq_iff_mk, mk_fpsComp _ _ hsh, mk_fpsShift, mk_fpsX, mk_coeff']; exact h2
    · rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsX, mk_coeff']; exact h3
  · rintro ⟨o, h0, h1, h2, h3⟩
    refine ⟨mk o, by rw [coeff_mk]; exact h0, by rw [coeff_mk]; exact h1, ?_, ?_⟩
    · rw [fun_eq_iff_mk, mk_fpsComp _ _ hsh, mk_fpsShift, mk_fpsX] at h2; exact h2
    · rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsX] at h3; exact h3

theorem part2' : ∀ (R : Type) [CommRing R] (c : Nat → R), c 0 = 1 →
      freeMomentPoly c 0 = 1 ∧
      fpsShift (freeMomentPoly c) = fpsMul fpsX (fpsComp c (fpsShift (freeMomentPoly c))) ∧
      ∀ m : Nat → R, m 0 = 1 →
        fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → m = freeMomentPoly c := by
  intro R _ c hc
  have hC : constantCoeff (mk c) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hc]
  refine ⟨by rw [fmp_zero, hc], ?_, ?_⟩
  · rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsComp _ _ rfl, mk_fpsX, mk_fpsShift]
    exact eq1_fmp c hc
  · intro m _ h
    rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsComp _ _ rfl, mk_fpsX, mk_fpsShift] at h
    apply mk_ext
    apply X_mul_cancel
    exact uniq_M _ _ _ (cc_Xmul _) (cc_Xmul _) hC h (eq1_fmp c hc)

theorem part3' : ∀ (R : Type) [CommRing R] (m : Nat → R), m 0 = 1 →
      compInvShiftPoly m 0 = 1 ∧
      freeCumulantPoly m 0 = 1 ∧
      fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX ∧
      fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m) = fpsX ∧
      fpsShift m = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) ∧
      ∀ c : Nat → R, c 0 = 1 →
        fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → c = freeCumulantPoly m := by
  intro R _ m hm
  refine ⟨csp_zero m, fcp_zero m, ?_, ?_, ?_, ?_⟩
  · rw [fun_eq_iff_mk, mk_fpsComp _ _ rfl, mk_fpsShift, mk_fpsShift, mk_fpsX]
    exact MO_eq m hm
  · rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsShift, mk_fpsX]
    exact OC_eq m hm
  · rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsComp _ _ rfl, mk_fpsX, mk_fpsShift]
    have hC : constantCoeff (mk (freeCumulantPoly m)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, fcp_zero]
    refine (part1_ps _ _ (cc_Xmul _) hC).2 ⟨X * mk (compInvShiftPoly m), by simp, ?_, MO_eq m hm,
      OC_eq m hm⟩
    rw [coeff_succ_X_mul, coeff_mk, csp_zero]
  · intro c hc h
    rw [fun_eq_iff_mk, mk_fpsMul, mk_fpsComp _ _ rfl, mk_fpsX, mk_fpsShift] at h
    exact c_uniq m c hm hc h

theorem part4b' : ∀ (R : Type) [CommRing R],
      (∀ n : Nat, freeMomentPoly (fun _ => (1 : R)) n = ((planeTreesOfSize n).length : R)) ∧
      compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) 1 = -1 ∧
      ∀ n : Nat, 2 ≤ n → compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) n = 0 := by
  intro R _
  have hone : ∀ n : Nat, freeMomentPoly (fun _ => (1 : R)) n = ((planeTreesOfSize n).length : R) := by
    intro n
    rw [freeMomentPoly, listSum_eq]
    have : (planeTreesOfSize n).map (planeTreeWeight (fun _ => (1 : R))) =
        (planeTreesOfSize n).map (fun _ => (1 : R)) := List.map_congr_left (fun t _ => ptw_one t)
    rw [this]
    simp
  set mm := freeMomentPoly (fun _ => (1 : R))
  have hm0 : mm 0 = 1 := by simp [mm, fmp_zero]
  have hE := eq1_fmp (fun _ => (1 : R)) rfl
  have hc := c_uniq mm (fun _ => (1 : R)) hm0 rfl hE
  have hA := AC_one mm hm0
  rw [← hc] at hA
  have hA' : mk (compInvShiftPoly mm) = 1 - X := by
    have h1 : (mk (fun _ => (1 : R))) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one R
    calc mk (compInvShiftPoly mm) = mk (compInvShiftPoly mm) * (mk (fun _ => (1 : R)) * (1 - X)) := by
          rw [h1, mul_one]
      _ = (mk (compInvShiftPoly mm) * mk (fun _ => (1 : R))) * (1 - X) := by ring
      _ = 1 - X := by rw [hA, one_mul]
  have hco : ∀ n, compInvShiftPoly mm n = coeff n ((1 : PowerSeries R) - X) := by
    intro n; rw [← hA', coeff_mk]
  refine ⟨hone, ?_, ?_⟩
  · rw [hco, map_sub, coeff_one_X, coeff_one, if_neg (by omega)]; simp
  · intro n hn
    rw [hco, map_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega)]
    simp

end X188w3B

open X188w3B in
theorem OMA.solution : type_of% @OMA.S_mo_412573.main := by
  refine ⟨part1', part2', part3', ?_, part4b'⟩
  intro R _ c m hc _
  exact ⟨ex_fmp c hc, ex_csp m, ex_fcp m⟩

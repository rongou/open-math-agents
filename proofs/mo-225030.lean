import OMAStatements.S_mo_225030

/- Crux. ∀ (L M : Transition), L 1 1 = 1 → M 1 1 = 1 →
   compatible L M → ∀ (a b : ℂˣ), L a b = M a b. -/

open Polynomial OMA.S_mo_225030

private theorem eval_unit_eq {A : Type} [CommRing A] [IsDomain A]
    (u : A[X]ˣ) (x : A) : (u : A[X]).eval x = (u : A[X]).eval 0 := by
  have hmul : (u : A[X]) * (↑u⁻¹ : A[X]) = 1 := u.val_inv
  have hdegree := congrArg (fun p : A[X] => p.natDegree) hmul
  rw [natDegree_mul u.ne_zero (u⁻¹).ne_zero, natDegree_one] at hdegree
  have hzero : (u : A[X]).natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hzero] <;> simp only [eval_C]

private noncomputable def planeUnitValue (u : Planeˣ) : ℂˣ :=
  Units.map ((evalRingHom (0 : ℂ)).comp (evalRingHom (0 : ℂ[X]))).toMonoidHom u

private theorem eval_plane_unit (u : Planeˣ) (s t : ℂ) :
    (((u : Plane).eval (C s)).eval t) = (planeUnitValue u : ℂ) := by
  rw [eval_unit_eq u (C s)]
  let v := Units.map (evalRingHom (0 : ℂ[X])).toMonoidHom u
  change (v : ℂ[X]).eval t = (planeUnitValue u : ℂ)
  exact eval_unit_eq v t

private theorem compatible_eq_of_normalized (L M : Transition)
    (hL : L 1 1 = 1) (hM : M 1 1 = 1) (h : compatible L M) :
    ∀ (a b : ℂˣ), L a b = M a b := by
  obtain ⟨u, hu⟩ := h
  have transition (c : ℂˣ) :
      change (row false (↑c⁻¹ : ℂ)) (row true (c : ℂ)) c := by
    intro k
    cases k
    · simp [row]
    · simpa [row] using c.val_inv.symm
  have htransition (a b : ℂˣ) :
      (planeUnitValue (u true true) : ℂ) * L a b =
        M a b * (planeUnitValue (u false false) : ℂ) := by
    simpa only [eval_plane_unit] using
      hu false false true true (↑a⁻¹) (↑b⁻¹) (↑a) (↑b) a b
        (transition a) (transition b)
  have hvalue : (planeUnitValue (u true true) : ℂ) = (planeUnitValue (u false false) : ℂ) := by
    simpa only [hL, hM, mul_one, one_mul] using htransition 1 1
  intro a b
  apply mul_left_cancel₀ (planeUnitValue (u true true)).ne_zero
  calc
    (planeUnitValue (u true true) : ℂ) * L a b =
        M a b * (planeUnitValue (u false false) : ℂ) := htransition a b
    _ = (planeUnitValue (u true true) : ℂ) * M a b := by rw [← hvalue, mul_comm]

private theorem row_multiple_of_det_zero {R : Type} [CommRing R]
    (x : Bool → R) (j : Bool) (t : R) (h : detRow x (row j t) = 0) :
    ∀ k, x k = x j * row j t k := by
  have heq := sub_eq_zero.mp h
  intro k
  cases j <;> cases k
  · simp [row]
  · simpa [detRow, row] using heq.symm
  · simpa [detRow, row] using heq
  · simp [row]

private theorem det_zero_of_multiple {R : Type} [CommRing R]
    {x y : Bool → R} {c : R} (h : ∀ k, x k = c * y k) : detRow x y = 0 := by
  rw [detRow, h false, h true]
  ring

private theorem row_at {R : Type} [CommRing R] (i : Bool) (t : R) :
    row i t i = 1 := by
  simp [row]

private theorem plane_rows (i j : Bool) :
    (row i (X : Plane) true ≠ 0) ∧ (row j (C (X : ℂ[X]) : Plane) true ≠ 0) ∧
      detRow (row i (X : Plane)) (row j (C (X : ℂ[X]))) ≠ 0 := by
  have hC : (C (X : ℂ[X]) : Plane) ≠ 0 := by simp
  have hXC : (X : Plane) ≠ C (X : ℂ[X]) := by
    intro h
    have heval := congrArg (fun p : Plane => p.eval 0) h
    have hzero : (X : ℂ[X]) = 0 := by simpa only [eval_X, eval_C] using heval.symm
    exact X_ne_zero hzero
  have hprod : C (X : ℂ[X]) * (X : Plane) ≠ 1 := by
    intro h
    have heval := congrArg (fun p : Plane => p.eval 0) h
    simpa using heval
  cases i <;> cases j <;>
    simp [row, detRow, hC, X_ne_zero, sub_ne_zero, hXC, Ne.symm hXC, hprod, Ne.symm hprod]

private theorem change_rows_iff {R : Type} [CommRing R]
    (i k : Bool) (s t : R) (a : Rˣ) :
    change (row i s) (row k t) a ↔
      row k t i = (a : R) ∧ row i s k = (↑a⁻¹ : R) ∧ (i = k → s = t) := by
  constructor
  · intro h
    have hi : row k t i = (a : R) := by
      simpa only [row_at, mul_one] using h i
    have hk : 1 = (a : R) * row i s k := by
      simpa only [row_at] using h k
    have hai : (↑a⁻¹ : R) * (a : R) = 1 := a.inv_val
    have hinv : row i s k = (↑a⁻¹ : R) := by
      calc
        row i s k = (↑a⁻¹ : R) * ((a : R) * row i s k) := by
          rw [← mul_assoc, hai, one_mul]
        _ = (↑a⁻¹ : R) := by rw [← hk, mul_one]
    refine ⟨hi, hinv, ?_⟩
    intro hik
    subst k
    have ha : (a : R) = 1 := by simpa [row] using hi.symm
    cases i
    · simpa [row, ha] using (h true).symm
    · simpa [row, ha] using (h false).symm
  · rintro ⟨hi, hk, heq⟩ l
    by_cases hli : l = i
    · subst l
      simpa [row] using hi
    by_cases hlk : l = k
    · subst l
      rw [hk, row_at]
      exact a.val_inv.symm
    have hik : i = k := by
      cases l <;> cases i <;> cases k <;> simp_all
    subst k
    have ha : (a : R) = 1 := by simpa [row] using hi.symm
    rw [ha, one_mul, heq rfl]

private theorem associated_iff_of_value_one
    {f : (Bool → ℂ) → (Bool → ℂ) → ℂ} {M : Transition}
    (hM : associated f M) {x y : Bool → ℂ} (hxy : f x y = 1) (L : Transition) :
    associated f L ↔ L = M := by
  constructor
  · intro h
    funext a b
    simpa only [hxy, mul_one] using (h x y a b).symm.trans (hM x y a b)
  · rintro rfl
    exact hM

theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ j t
    constructor
    · intro z
      refine ⟨fun k => if k = j then C z else 0, ?_⟩
      cases j <;> simp [directImage, q, row]
    intro i s
    constructor
    · constructor
      · intro h
        have hr := row_multiple_of_det_zero (row i s) j t h
        refine ⟨row i s j, fun v => ?_⟩
        simp only [q, hr false, hr true]
        ring
      · rintro ⟨c, hc⟩
        apply det_zero_of_multiple (c := c)
        intro k
        have heq := hc (fun l => if l = k then 1 else 0)
        cases k <;> simpa [q] using heq
    · constructor
      · intro h
        have hr := row_multiple_of_det_zero (row i s) j t h
        have hc : row i s j * row j t i = 1 := by
          simpa only [row_at] using (hr i).symm
        let c : Rˣ := ⟨row i s j, row j t i, hc, (mul_comm _ _).trans hc⟩
        exact ⟨c, hr⟩
      · rintro ⟨c, hc⟩
        exact det_zero_of_multiple (c := (c : R)) hc
  · intro R _ x x' y y' a b hx hy
    refine ⟨?_, hx true, hy true, ?_⟩
    · intro v
      simp only [directImage, q, hy false, hy true]
      ring
    · simp only [detRow, hx false, hx true, hy false, hy true]
      ring
  · exact plane_rows
  · intro R _ i k s t a
    exact change_rows_iff i k s t a
  · intro R _ x
    simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp only [directImage, q, Pi.add_apply, eval_add]
      ring
    · simp only [directImage, q, eval_mul]
      ring
  · intro L
    let e₀ := row false (0 : ℂ)
    let e₁ := row true (0 : ℂ)
    refine ⟨associated_iff_of_value_one (x := e₀) (y := e₁) ?_ ?_ L,
      associated_iff_of_value_one (x := e₁) (y := e₀) ?_ ?_ L,
      associated_iff_of_value_one (x := e₀) (y := e₁) ?_ ?_ L⟩
    · intro x y a b
      simp only [detRow, tensor, first, second]
      ring
    · simp [e₀, e₁, row, detRow]
    · intro x y a b
      rfl
    · simp [e₁, row]
    · intro x y a b
      rfl
    · simp [e₁, row]
  · intro h
    let b : ℂˣ := Units.mk0 2 (by norm_num)
    have hb := compatible_eq_of_normalized (tensor first second) first
      (by simp [tensor, first, second]) (by simp [first]) h 1 b
    change (1 : ℂ) * 2 = 1 at hb
    norm_num at hb
  · intro h
    let b : ℂˣ := Units.mk0 2 (by norm_num)
    have hb := compatible_eq_of_normalized second (fun _ _ => 1)
      (by simp [second]) rfl h 1 b
    change (2 : ℂ) = 1 at hb
    norm_num at hb

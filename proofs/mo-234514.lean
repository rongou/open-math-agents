import OMAStatements.S_mo_234514

open OMA.S_mo_234514

private def lineValue (L X : Point) : ℝ :=
  L 0 * X 0 + L 1 * X 1 + L 2 * X 2

private def lineCoefficients (P D C : Point) : Point := fun i =>
  C i * P (i + 1) * P (i + 2) * D (i + 1) * D (i + 2)

private lemma second_coord_ne {P D : Point} {i : Fin 3} (W : SideConstruction P D i) :
    second P i W.a i ≠ 0 := by
  intro h
  apply mul_ne_zero W.l_ne W.slope_ne
  simpa only [h, zero_add] using W.pa

private lemma d_coord_ne {P D : Point} {i : Fin 3} (W : SideConstruction P D i) :
    D i ≠ 0 := by
  intro h
  have hd : W.d ≠ 0 := by
    intro hd
    simpa [hd] using W.ray
  apply mul_ne_zero hd W.slope_ne
  simpa only [h, zero_add] using W.da

private lemma second_coord_off {P : Point} {i j : Fin 3} (hij : i ≠ j) (a : ℝ) :
    second P i a j = a * P j := by
  simp [second, vertex, hij]

private lemma second_conic_relation {P D : Point} {i j k : Fin 3}
    (W : SideConstruction P D i) (hij : i ≠ j) (hik : i ≠ k) {u v w : ℝ}
    (hX : quad i j k u v w (second P i W.a) = 0) :
    u * W.a * P j * P k + second P i W.a i * (v * P k + w * P j) = 0 := by
  unfold quad at hX
  rw [second_coord_off hij, second_coord_off hik] at hX
  refine (mul_eq_zero.mp ?_).resolve_left W.a_ne
  linear_combination hX

private lemma quad_cyclic (i : Fin 3) (C Y : Point) :
    quad i (i + 1) (i + 2) (C i) (C (i + 1)) (C (i + 2)) Y =
      quad 0 1 2 (C 0) (C 1) (C 2) Y := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · rfl
  · change quad 1 2 0 (C 1) (C 2) (C 0) Y = _
    unfold quad
    ring
  · change quad 2 0 1 (C 2) (C 0) (C 1) Y = _
    unfold quad
    ring

private lemma lineValue_cyclic (i : Fin 3) (P D C Y : Point) :
    lineValue (lineCoefficients P D C) Y =
      lineCoefficients P D C i * Y i + P i *
        (C (i + 1) * P (i + 2) * D i * D (i + 2) * Y (i + 1) +
          C (i + 2) * P (i + 1) * D i * D (i + 1) * Y (i + 2)) := by
  have h (F : Point) : F 0 + F 1 + F 2 = F i + F (i + 1) + F (i + 2) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rfl
    · change _ = F 1 + F 2 + F 0
      ring
    · change _ = F 2 + F 0 + F 1
      ring
  calc
    lineValue (lineCoefficients P D C) Y =
        lineCoefficients P D C i * Y i +
        lineCoefficients P D C (i + 1) * Y (i + 1) +
        lineCoefficients P D C (i + 2) * Y (i + 2) :=
      h (fun j => lineCoefficients P D C j * Y j)
    _ = _ := by
      have h11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have h12 : i + 1 + 2 = i := by fin_cases i <;> decide
      have h21 : i + 2 + 1 = i := by fin_cases i <;> decide
      have h22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
      simp only [lineCoefficients, h11, h12, h21, h22]
      ring

/-- The two conic equations give the common line at the side intersection. -/
private lemma intersection_on_line {P D C : Point} {i : Fin 3} (W : SideConstruction P D i)
    (hD : quad 0 1 2 (C 0) (C 1) (C 2) D = 0)
    (hX : quad 0 1 2 (C 0) (C 1) (C 2) (second P i W.a) = 0) :
    lineValue (lineCoefficients P D C) (sideIntersection D (second P i W.a) W.t) = 0 := by
  let j : Fin 3 := i + 1
  let k : Fin 3 := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  let X := second P i W.a
  let R := sideIntersection D X W.t
  have hD' : quad i j k (C i) (C j) (C k) D = 0 := (quad_cyclic i C D).trans hD
  have hX' := second_conic_relation W hij hik ((quad_cyclic i C X).trans hX)
  have ht : (1 - W.t) * D i + W.t * X i = 0 := W.a0
  have hSide : C j * P k * D i * D k * R j + C k * P j * D i * D j * R k = 0 := by
    have hj : X j = W.a * P j := second_coord_off hij _
    have hk : X k = W.a * P k := second_coord_off hik _
    dsimp only [R, sideIntersection]
    rw [hj, hk]
    unfold quad at hD'
    linear_combination W.t * W.a * P j * P k * hD' - W.t * D j * D k * hX' +
      D j * D k * (C j * P k + C k * P j) * ht
  change lineValue (lineCoefficients P D C) R = 0
  rw [lineValue_cyclic i]
  change lineCoefficients P D C i * R i +
      P i * (C j * P k * D i * D k * R j + C k * P j * D i * D j * R k) = 0
  have hRi : R i = 0 := W.a0
  simp [hRi, hSide]

/-- The homothety centered at the side intersection sends the second conic point
to D and sends P to the shifted point. -/
private lemma shifted_on_line {L P D : Point} {i : Fin 3} (W : SideConstruction P D i)
    (hP : lineValue L P = 0)
    (hR : lineValue L (sideIntersection D (second P i W.a) W.t) = 0) :
    lineValue L W.shifted = 0 := by
  let X := second P i W.a
  have hRatio : D i * (1 - W.a) = W.e * X i := by
    linear_combination (1 - W.a) * W.da - W.e * W.pa - (P i - 1) * W.ratio
  have ht : (X i - D i) * W.t = -D i := by
    have h0 : (1 - W.t) * D i + W.t * X i = 0 := W.a0
    linear_combination h0
  have hAffine (j : Fin 3) :
      X i * W.shifted j = (X i - D i) * sideIntersection D X W.t j + D i * P j := by
    have hX : P j - X j = (1 - W.a) * (P j - vertex i j) := by
      dsimp [X, second]
      ring
    change X i * (D j + W.e * (P j - vertex i j)) =
      (X i - D i) * ((1 - W.t) * D j + W.t * X j) + D i * P j
    linear_combination -(X j - D j) * ht - D i * hX - (P j - vertex i j) * hRatio
  refine (mul_eq_zero.mp ?_).resolve_left (second_coord_ne W)
  unfold lineValue at hR hP ⊢
  linear_combination L 0 * hAffine 0 + L 1 * hAffine 1 + L 2 * hAffine 2 +
    (X i - D i) * hR + D i * hP

-- adapted from `linear_zeros_collinear` in Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2.H3.lean
private lemma det_eq_zero_of_line {L P M N : Point} (hL : L 0 ≠ 0)
    (hP : lineValue L P = 0) (hM : lineValue L M = 0) (hN : lineValue L N = 0) :
    det 0 1 2 P M N = 0 := by
  have coord (X : Point) (hX : lineValue L X = 0) :
      X 0 = -(L 1 * X 1 + L 2 * X 2) / L 0 := by
    apply (eq_div_iff hL).mpr
    unfold lineValue at hX
    linear_combination hX
  rw [det, coord P hP, coord M hM, coord N hN]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_234514.main := by
  intro P D u v w hP _ hu hv hw hD W hX
  dsimp only
  let C : Point := ![u, v, w]
  let L := lineCoefficients P D C
  have hPLine : lineValue L P = 0 := by
    change u * P 1 * P 2 * D 1 * D 2 * P 0 + v * P 2 * P 0 * D 2 * D 0 * P 1 +
      w * P 0 * P 1 * D 0 * D 1 * P 2 = 0
    unfold quad at hD
    linear_combination P 0 * P 1 * P 2 * hD
  have hL : L 0 ≠ 0 := by
    have hQ := second_conic_relation (W 0) (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (hX 0)
    have hSecond := second_coord_ne (W 0)
    have hOther : P 1 + P 2 ≠ 0 := by
      intro h
      exact (W 0).slope_ne (by linear_combination hP - h)
    have hp1 : P 1 ≠ 0 := by
      intro h
      have hz : P 2 = 0 := by simpa [h, hSecond, hv] using hQ
      exact hOther (by simp [h, hz])
    have hp2 : P 2 ≠ 0 := by
      intro h
      have hz : second P 0 (W 0).a 0 * (w * P 1) = 0 := by simpa [h] using hQ
      exact (mul_ne_zero hSecond (mul_ne_zero hw hp1)) hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hp1) hp2)
      (d_coord_ne (W 1))) (d_coord_ne (W 2))
  intro M N hM hN
  have hOnLine (X : Point)
      (h : X = P ∨ ∃ i, X = sideIntersection D (second P i (W i).a) (W i).t ∨
        X = (W i).shifted) : lineValue L X = 0 := by
    rcases h with rfl | ⟨i, rfl | rfl⟩
    · exact hPLine
    · exact intersection_on_line (W i) hD (hX i)
    · exact shifted_on_line (W i) hPLine (intersection_on_line (W i) hD (hX i))
  exact det_eq_zero_of_line hL hPLine (hOnLine M hM) (hOnLine N hN)

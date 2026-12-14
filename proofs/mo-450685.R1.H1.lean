import OMAReductions.R_mo_450685_R1

-- Step mo-450685.R1.H1: a determinant bound for a Diophantine 3-by-3 configuration.
-- Credit: @deepqntm

/-!
For positive, increasing triples x and y, we bound the determinant of
the matrix with entries √(1 + xᵢ yⱼ). Dividing each row by its first entry
turns the rows into (1, uᵢ, vᵢ), where vᵢ² = 1 + L (uᵢ² - 1).
The gap to the chord of this hyperbola gives the sign and the bound.
We then scale back to the integer square-root matrix and use its even determinant.
-/

private def vandermonde (x : Fin 3 → ℝ) : ℝ :=
  (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)

private def chordDet (u v : Fin 3 → ℝ) : ℝ :=
  (u 2 - u 0) * (v 1 - v 0) - (u 1 - u 0) * (v 2 - v 0)

/-- The gap between the middle point and the chord of the outer two points,
scaled by the horizontal span. -/
private theorem chord_bound (u v : Fin 3 → ℝ) (L : ℝ)
    (hu : StrictMono u) (hu₁ : ∀ i, 1 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hL : 1 < L) (hv₂ : ∀ i, v i ^ 2 = 1 + L * (u i ^ 2 - 1)) :
    0 < chordDet u v ∧ chordDet u v ≤ L * (L - 1) / 2 * vandermonde u := by
  have hu01 : 0 < u 1 - u 0 := sub_pos.mpr (hu (by decide))
  have hu02 : 0 < u 2 - u 0 := sub_pos.mpr (hu (by decide))
  have hu12 : 0 < u 2 - u 1 := sub_pos.mpr (hu (by decide))
  have huv (i : Fin 3) : u i ≤ v i := by
    have hs : 0 ≤ u i ^ 2 - 1 := by nlinarith [hu₁ i]
    have hm := mul_nonneg (sub_nonneg.mpr hL.le) hs
    have hh : u i ^ 2 ≤ v i ^ 2 := by nlinarith only [hm, hv₂ i]
    by_contra! h
    exact (not_lt_of_ge hh) (pow_lt_pow_left₀ h (hv i) (by decide : 2 ≠ 0))
  have hvs (i : Fin 3) : v i < Real.sqrt L * u i := by
    have hh : v i ^ 2 < (Real.sqrt L * u i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith only [hL, hv₂ i]
    by_contra! h
    have hnon : 0 ≤ Real.sqrt L * u i :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [hu₁ i])
    exact (not_lt_of_ge (pow_le_pow_left₀ hnon h 2)) hh
  let s := (v 2 - v 0) / (u 2 - u 0)
  have he : s * (u 2 - u 0) = v 2 - v 0 := div_mul_cancel₀ _ hu02.ne'
  have he' : s * (v 2 + v 0) = L * (u 2 + u 0) := by
    apply (mul_right_inj' hu02.ne').mp
    calc
      (u 2 - u 0) * (s * (v 2 + v 0)) = (v 2 - v 0) * (v 2 + v 0) := by
        linear_combination (v 2 + v 0) * he
      _ = (u 2 - u 0) * (L * (u 2 + u 0)) := by
        linear_combination hv₂ 2 - hv₂ 0
  have hvplus : 0 < v 2 + v 0 := by linarith [huv 2, huv 0, hu₁ 2, hu₁ 0]
  have hsL : s ≤ L := by
    apply (mul_le_mul_iff_left₀ hvplus).mp
    rw [he']
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith [huv 2, huv 0]
  have hsroot : Real.sqrt L < s := by
    apply (mul_lt_mul_iff_left₀ hvplus).mp
    rw [he']
    have h : v 2 + v 0 < Real.sqrt L * (u 2 + u 0) := by
      rw [mul_add]
      exact add_lt_add (hvs 2) (hvs 0)
    calc
      Real.sqrt L * (v 2 + v 0) < Real.sqrt L * (Real.sqrt L * (u 2 + u 0)) :=
        mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 (by linarith))
      _ = L * (u 2 + u 0) := by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by linarith)]
  have hs : 0 < s := (Real.sqrt_nonneg _).trans_lt hsroot
  have hsq : 0 < s ^ 2 - L := by
    have hh := pow_lt_pow_left₀ hsroot (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by linarith : 0 ≤ L), ← sub_pos] at hh
  have hsq' : s ^ 2 - L ≤ L * (L - 1) := by
    nlinarith only [pow_le_pow_left₀ hs.le hsL 2]
  -- The value of the chord at the middle abscissa.
  let z := v 0 + s * (u 1 - u 0)
  have hz : 1 ≤ z := by
    dsimp [z]
    linarith [mul_nonneg hs.le hu01.le, huv 0, hu₁ 0]
  have hmid : v 1 ^ 2 - z ^ 2 = (s ^ 2 - L) * ((u 1 - u 0) * (u 2 - u 1)) := by
    dsimp [z]
    linear_combination hv₂ 1 - hv₂ 0 - (u 1 - u 0) * he' -
      (u 1 - u 0) * s * he
  have htwo : 2 ≤ v 1 + z := by linarith [huv 1, hu₁ 1]
  have hprod_pos : 0 < (s ^ 2 - L) * ((u 1 - u 0) * (u 2 - u 1)) :=
    mul_pos hsq (mul_pos hu01 hu12)
  have hgap : 0 < v 1 - z := by
    have heq : (v 1 - z) * (v 1 + z) = v 1 ^ 2 - z ^ 2 := by ring
    rw [← hmid, ← heq] at hprod_pos
    exact pos_of_mul_pos_left hprod_pos (by linarith)
  have hgap' : v 1 - z ≤ L * (L - 1) / 2 * ((u 1 - u 0) * (u 2 - u 1)) := by
    have h1 := mul_le_mul_of_nonneg_left htwo hgap.le
    have h2 := mul_le_mul_of_nonneg_right hsq' (mul_pos hu01 hu12).le
    nlinarith only [h1, h2, hmid]
  have hvol : chordDet u v = (u 2 - u 0) * (v 1 - z) := by
    dsimp [chordDet, z]
    linear_combination (u 1 - u 0) * he
  rw [hvol]
  refine ⟨mul_pos hu02 hgap, ?_⟩
  calc
    _ ≤ (u 2 - u 0) * (L * (L - 1) / 2 * ((u 1 - u 0) * (u 2 - u 1))) :=
      mul_le_mul_of_nonneg_left hgap' hu02.le
    _ = _ := by unfold vandermonde; ring



private noncomputable def roots (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Real.sqrt (1 + x i * y j)

private theorem roots_det_bound (x y : Fin 3 → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx₀ : ∀ i, 0 < x i) (hy₀ : ∀ i, 0 < y i) :
    0 < |(roots x y).det| ∧ |(roots x y).det| < vandermonde x * vandermonde y / 16 := by
  let f (i : Fin 3) := roots x y i 0
  let u (i : Fin 3) := roots x y i 1 / f i
  let v (i : Fin 3) := roots x y i 2 / f i
  let d := y 1 - y 0
  let L := (y 2 - y 0) / d
  have hd : 0 < d := sub_pos.mpr (hy (by decide))
  have hL : 1 < L := (lt_div_iff₀ hd).mpr (by
    dsimp [d]
    linarith [hy (show (1 : Fin 3) < 2 by decide)])
  have hLmul : L * d = y 2 - y 0 := div_mul_cancel₀ _ hd.ne'
  have harg (i j : Fin 3) : 0 < 1 + x i * y j := by
    linarith [mul_pos (hx₀ i) (hy₀ j)]
  have hf₂ (i : Fin 3) : f i ^ 2 = 1 + x i * y 0 := Real.sq_sqrt (harg i 0).le
  have hf (i : Fin 3) : 1 < f i := by
    by_contra! h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (1 + x i * y 0)) h 2
    change f i ^ 2 ≤ 1 ^ 2 at hh
    rw [hf₂ i] at hh
    nlinarith only [hh, mul_pos (hx₀ i) (hy₀ 0)]
  have hf₀ (i : Fin 3) : 0 < f i := zero_lt_one.trans (hf i)
  have hquot (i j : Fin 3) :
      (roots x y i j / f i) ^ 2 = 1 + (y j - y 0) * (x i / f i ^ 2) := by
    rw [div_pow, roots, Real.sq_sqrt (harg i j).le]
    field_simp [(hf₀ i).ne']
    linear_combination -(hf₂ i)
  have hu₀ (i : Fin 3) : 0 ≤ u i :=
    div_nonneg (Real.sqrt_nonneg _) (hf₀ i).le
  have hu₁ (i : Fin 3) : 1 ≤ u i := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (hu₀ i) (by decide : 2 ≠ 0)
    change u i ^ 2 < 1 ^ 2 at hh
    have hq : u i ^ 2 = 1 + d * (x i / f i ^ 2) := hquot i 1
    nlinarith only [hh, hq, mul_pos hd (div_pos (hx₀ i) (sq_pos_of_pos (hf₀ i)))]
  have hv₀ (i : Fin 3) : 0 ≤ v i :=
    div_nonneg (Real.sqrt_nonneg _) (hf₀ i).le
  have hv₂ (i : Fin 3) : v i ^ 2 = 1 + L * (u i ^ 2 - 1) := by
    have hv : v i ^ 2 = 1 + (y 2 - y 0) * (x i / f i ^ 2) := hquot i 2
    have hu : u i ^ 2 = 1 + d * (x i / f i ^ 2) := hquot i 1
    linear_combination hv - L * hu - (x i / f i ^ 2) * hLmul
  have hu_mul (i : Fin 3) : (u i ^ 2 - 1) * f i ^ 2 = d * x i := by
    have hq : u i ^ 2 = 1 + d * (x i / f i ^ 2) := hquot i 1
    rw [hq, add_sub_cancel_left, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hf₀ i).ne')]
  have hpair (i j : Fin 3) (hij : i < j) :
      0 < u j - u i ∧ f i * f j * (u j - u i) < (d / 2) * (x j - x i) := by
    let p := f i * f j
    have hprod :
        (p * (u j - u i)) * (p * (u j + u i)) = d * (x j - x i) := by
      dsimp [p]
      linear_combination f i ^ 2 * hu_mul j - f j ^ 2 * hu_mul i +
        d * (x j * hf₂ i - x i * hf₂ j)
    have hp₀ : 0 < p := mul_pos (hf₀ i) (hf₀ j)
    have hsum : 2 ≤ u j + u i := by linarith [hu₁ i, hu₁ j]
    have hsumprod : 2 < p * (u j + u i) := by
      have hp' : 1 < p := by
        calc
          1 < f i := hf i
          _ = f i * 1 := (mul_one _).symm
          _ ≤ p := mul_le_mul_of_nonneg_left (hf j).le (hf₀ i).le
      calc
        2 ≤ u j + u i := hsum
        _ = 1 * (u j + u i) := (one_mul _).symm
        _ < _ := mul_lt_mul_of_pos_right hp' (by linarith)
    have hprod_pos : 0 < (p * (u j - u i)) * (p * (u j + u i)) := by
      rw [hprod]
      exact mul_pos hd (sub_pos.mpr (hx hij))
    have hnum : 0 < p * (u j - u i) := pos_of_mul_pos_left hprod_pos (by linarith)
    refine ⟨pos_of_mul_pos_right hnum hp₀.le, ?_⟩
    change p * (u j - u i) < _
    have hb := mul_lt_mul_of_pos_left hsumprod hnum
    rw [hprod] at hb
    linarith only [hb]
  have hu : StrictMono u := fun i j hij => sub_pos.mp (hpair i j hij).1
  obtain ⟨hshape, hsize⟩ := chord_bound u v L hu hu₁ hv₀ hL hv₂
  let F := f 0 * f 1 * f 2
  have hF : 1 ≤ F :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hf 0).le (hf 1).le) (hf 2).le
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  have hvand : 0 ≤ vandermonde u := by unfold vandermonde; exact (mul_pos (mul_pos h01.1 h02.1) h12.1).le
  have hscaled : F ^ 2 * vandermonde u < (d / 2) ^ 3 * vandermonde x := by
    have p01 : 0 < f 0 * f 1 * (u 1 - u 0) := mul_pos (mul_pos (hf₀ _) (hf₀ _)) h01.1
    have p02 : 0 < f 0 * f 2 * (u 2 - u 0) := mul_pos (mul_pos (hf₀ _) (hf₀ _)) h02.1
    have p12 : 0 < f 1 * f 2 * (u 2 - u 1) := mul_pos (mul_pos (hf₀ _) (hf₀ _)) h12.1
    have hp := mul_lt_mul_of_pos_right h01.2 p02
    have hp' := mul_le_mul_of_nonneg_left h02.2.le (p01.trans h01.2).le
    have hpp := (mul_lt_mul_of_pos_right (hp.trans_le hp') p12).trans_le
      (mul_le_mul_of_nonneg_left h12.2.le
        (mul_pos (p01.trans h01.2) (p02.trans h02.2)).le)
    calc
      F ^ 2 * vandermonde u =
          f 0 * f 1 * (u 1 - u 0) * (f 0 * f 2 * (u 2 - u 0)) *
            (f 1 * f 2 * (u 2 - u 1)) := by dsimp [F, vandermonde]; ring
      _ < (d / 2 * (x 1 - x 0)) * (d / 2 * (x 2 - x 0)) *
            (d / 2 * (x 2 - x 1)) := hpp
      _ = _ := by unfold vandermonde; ring
  have hscaled' : F * vandermonde u < (d / 2) ^ 3 * vandermonde x := by
    apply lt_of_le_of_lt _ hscaled
    apply mul_le_mul_of_nonneg_right _ hvand
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hF hF₀.le
  have hu_eq (i : Fin 3) : roots x y i 1 = f i * u i := by
    dsimp only [u]
    rw [mul_comm, div_mul_cancel₀ _ (hf₀ i).ne']
  have hv_eq (i : Fin 3) : roots x y i 2 = f i * v i := by
    dsimp only [v]
    rw [mul_comm, div_mul_cancel₀ _ (hf₀ i).ne']
  have hfactor : -(roots x y).det = F * chordDet u v := by
    rw [Matrix.det_fin_three]
    simp only [hu_eq, hv_eq]
    change -(f 0 * (f 1 * u 1) * (f 2 * v 2)
      - f 0 * (f 1 * v 1) * (f 2 * u 2)
      - (f 0 * u 0) * f 1 * (f 2 * v 2)
      + (f 0 * u 0) * (f 1 * v 1) * f 2
      + (f 0 * v 0) * f 1 * (f 2 * u 2)
      - (f 0 * v 0) * (f 1 * u 1) * f 2) = F * chordDet u v
    unfold F chordDet
    ring
  have hneg : (roots x y).det < 0 := neg_pos.mp (hfactor ▸ mul_pos hF₀ hshape)
  rw [abs_of_neg hneg, hfactor]
  refine ⟨mul_pos hF₀ hshape, ?_⟩
  have hc : 0 < L * (L - 1) / 2 := by positivity
  calc
    F * chordDet u v ≤ (L * (L - 1) / 2) * (F * vandermonde u) := by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hsize hF₀.le
    _ < (L * (L - 1) / 2) * ((d / 2) ^ 3 * vandermonde x) := mul_lt_mul_of_pos_left hscaled' hc
    _ = _ := by
      have h₀ : y 1 - y 0 ≠ 0 := hd.ne'
      dsimp [L, d, vandermonde]
      field_simp
      ring



private theorem det_even (a b : Fin 3 → ℕ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hs : ∀ i j, M i j ^ 2 = (a i : ℤ) * (b j : ℤ) + 1) : (2 : ℤ) ∣ M.det := by
  -- Over the two-element field each entry equals its square.
  let N := M.map (Int.castRingHom (ZMod 2))
  have hsquare (z : ZMod 2) : z ^ 2 = z := by revert z; decide
  have he (i j : Fin 3) : N i j = (a i : ZMod 2) * (b j : ZMod 2) + 1 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (hs i j)
    simp only [map_pow, map_mul, map_add, map_one, Int.coe_castRingHom,
      Int.cast_natCast, hsquare] at h
    exact h
  have hN : N.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [he]
    ring
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd M.det 2).mp
  have hcast : (M.det : ZMod 2) = N.det := (Int.castRingHom (ZMod 2)).map_det M
  exact hcast.trans hN

private theorem vandermonde_inv_rev (z : Fin 3 → ℝ) (hz : ∀ i, 0 < z i) :
    vandermonde (fun i => (z i.rev)⁻¹) * (z 0 * z 1 * z 2) ^ 2 = vandermonde z := by
  change ((z 1)⁻¹ - (z 2)⁻¹) * ((z 0)⁻¹ - (z 2)⁻¹) * ((z 0)⁻¹ - (z 1)⁻¹) *
    (z 0 * z 1 * z 2) ^ 2 = vandermonde z
  unfold vandermonde
  field_simp [(hz 0).ne', (hz 1).ne', (hz 2).ne']

theorem OMA.solution : OMA.R_mo_450685_R1.H1 := by
  intro a b ha hb ha₀ hb₀ hsq
  let ar (i : Fin 3) : ℝ := a i
  let br (i : Fin 3) : ℝ := b i
  have har : StrictMono ar := fun i j h => by
    change (a i : ℝ) < (a j : ℝ)
    exact_mod_cast ha h
  have hbr : StrictMono br := fun i j h => by
    change (b i : ℝ) < (b j : ℝ)
    exact_mod_cast hb h
  have har₀ (i : Fin 3) : 0 < ar i := by
    have h := ha₀.trans_le (ha.monotone (Fin.zero_le i))
    change 0 < (a i : ℝ)
    exact_mod_cast h
  have hbr₀ (i : Fin 3) : 0 < br i := by
    have h := hb₀.trans_le (hb.monotone (Fin.zero_le i))
    change 0 < (b i : ℝ)
    exact_mod_cast h
  -- Reverse both triples as taking reciprocals reverses the order.
  let x (i : Fin 3) := (ar i.rev)⁻¹
  let y (i : Fin 3) := (br i.rev)⁻¹
  have hx : StrictMono x := fun i j h =>
    (inv_lt_inv₀ (har₀ _) (har₀ _)).mpr (har (Fin.rev_strictAnti h))
  have hy : StrictMono y := fun i j h =>
    (inv_lt_inv₀ (hbr₀ _) (hbr₀ _)).mpr (hbr (Fin.rev_strictAnti h))
  have hx₀ (i : Fin 3) : 0 < x i := inv_pos.mpr (har₀ _)
  have hy₀ (i : Fin 3) : 0 < y i := inv_pos.mpr (hbr₀ _)
  obtain ⟨hdet₀, hdet_bd⟩ := roots_det_bound x y hx hy hx₀ hy₀
  choose r hr using hsq
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => r i.rev j.rev
  have hM (i j : Fin 3) : M i j ^ 2 = (a i.rev : ℤ) * (b j.rev : ℤ) + 1 := by
    have h : r i.rev j.rev ^ 2 = a i.rev * b j.rev + 1 := by
      simpa only [pow_two] using (hr i.rev j.rev).symm
    change ((r i.rev j.rev : ℕ) : ℤ) ^ 2 = _
    exact_mod_cast h
  have hdiv : (2 : ℤ) ∣ M.det := det_even (fun i => a i.rev) (fun j => b j.rev) M hM
  let A (i : Fin 3) := Real.sqrt (ar i.rev)
  let B (i : Fin 3) := Real.sqrt (br i.rev)
  let K := (A 0 * A 1 * A 2) * (B 0 * B 1 * B 2)
  let P := ar 0 * ar 1 * ar 2 * br 0 * br 1 * br 2
  have hA (i : Fin 3) : 0 < A i := Real.sqrt_pos.mpr (har₀ _)
  have hB (i : Fin 3) : 0 < B i := Real.sqrt_pos.mpr (hbr₀ _)
  have hK₀ : 0 < K :=
    mul_pos (mul_pos (mul_pos (hA 0) (hA 1)) (hA 2))
      (mul_pos (mul_pos (hB 0) (hB 1)) (hB 2))
  have hKs : K ^ 2 = P := by
    dsimp [K, P]
    simp only [A, B, mul_pow, Real.sq_sqrt (har₀ _).le, Real.sq_sqrt (hbr₀ _).le]
    change ar 2 * ar 1 * ar 0 * (br 2 * br 1 * br 0) = _
    ring
  have hP₀ : 0 < P := hKs ▸ sq_pos_of_pos hK₀
  let MR := M.map (Int.castRingHom ℝ)
  have hentry (i j : Fin 3) : MR i j = A i * B j * roots x y i j := by
    have hm : 0 ≤ MR i j := by
      change 0 ≤ (((r i.rev j.rev : ℕ) : ℤ) : ℝ)
      positivity
    apply (sq_eq_sq₀ hm (by
      exact mul_nonneg (mul_pos (hA i) (hB j)).le (Real.sqrt_nonneg _))).mp
    have h : MR i j ^ 2 = ar i.rev * br j.rev + 1 := by
      change ((M i j : ℤ) : ℝ) ^ 2 = (a i.rev : ℝ) * (b j.rev : ℝ) + 1
      exact_mod_cast hM i j
    rw [h, mul_pow, mul_pow]
    simp only [A, B, roots, Real.sq_sqrt (har₀ _).le, Real.sq_sqrt (hbr₀ _).le,
      Real.sq_sqrt (show 0 ≤ 1 + x i * y j from by linarith [mul_pos (hx₀ i) (hy₀ j)])]
    dsimp only [x, y]
    field_simp [(har₀ i.rev).ne', (hbr₀ j.rev).ne']
  have hscale : MR.det = K * (roots x y).det := by
    rw [Matrix.det_fin_three MR, Matrix.det_fin_three (roots x y)]
    simp only [hentry]
    unfold K
    ring
  have hcast : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
  have hM₀ : M.det ≠ 0 := by
    have hn : MR.det ≠ 0 := hscale ▸ mul_ne_zero hK₀.ne' (abs_pos.mp hdet₀)
    rw [hcast] at hn
    exact_mod_cast hn
  have hmin : (2 : ℝ) ≤ |(M.det : ℝ)| := by
    exact_mod_cast Int.le_abs_of_dvd hM₀ hdiv
  have habs : |(M.det : ℝ)| = K * |(roots x y).det| := by
    rw [← hcast, hscale, abs_mul, abs_of_pos hK₀]
  have h32 : 32 < K * (vandermonde x * vandermonde y) := by
    have step := mul_lt_mul_of_pos_left hdet_bd hK₀
    rw [habs] at hmin
    nlinarith only [hmin.trans_lt step]
  have hdiff : (vandermonde x * vandermonde y) * P ^ 2 = vandermonde ar * vandermonde br := by
    calc
      _ = (vandermonde x * (ar 0 * ar 1 * ar 2) ^ 2) *
          (vandermonde y * (br 0 * br 1 * br 2) ^ 2) := by dsimp only [P]; ring
      _ = _ := by rw [vandermonde_inv_rev ar har₀, vandermonde_inv_rev br hbr₀]
  have hfinal : 32 * K ^ 3 < vandermonde ar * vandermonde br := by
    apply (mul_lt_mul_iff_left₀ hK₀).mp
    calc
      (32 * K ^ 3) * K = 32 * P ^ 2 := by rw [← hKs]; ring
      _ < (K * (vandermonde x * vandermonde y)) * P ^ 2 := mul_lt_mul_of_pos_right h32 (sq_pos_of_pos hP₀)
      _ = (vandermonde ar * vandermonde br) * K := by rw [mul_assoc, hdiff, mul_comm]
  have hsq' := pow_lt_pow_left₀ hfinal (by positivity) (by decide : 2 ≠ 0)
  have hconst : (32 * K ^ 3) ^ 2 = (1024 : ℝ) * P ^ 3 := by rw [← hKs]; ring
  rw [hconst] at hsq'
  unfold P vandermonde ar br at hsq'
  exact_mod_cast hsq'


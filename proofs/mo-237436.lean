import OMAStatements.S_mo_237436

theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red
    _hi ex sq ei eq unr ram ij ep sp ej eproj sr er
  obtain ⟨s, hs, hchi⟩ := ram
  obtain ⟨u, hu⟩ := sr (j 1)
  -- An inertia difference lies in the original kernel before reduction.
  obtain ⟨r, hr⟩ := (ex (rho s u - u)).mp (by rw [map_sub, eq, unr s hs, one_mul, sub_self])
  have scale (x : R) : red (i x) = k x • red (i 1) := by
    rw [← map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one]
  have diff : k r • red (i 1) = j (chi s - 1) := by
    rw [← scale, hr, map_sub, er, hu, ej, mul_one, map_sub]
  have nz : j (chi s - 1) ≠ 0 := by
    rw [← j.map_zero] -- compare the two images
    exact ij.ne (sub_ne_zero.mpr hchi)
  have kr : k r ≠ 0 := by
    intro h
    apply nz
    rw [← diff, h, zero_smul]
  let a := (k r)⁻¹ * (chi s - 1)
  have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero kr) (sub_ne_zero.mpr hchi)
  have base : red (i 1) = j a := by
    calc
      _ = (k r)⁻¹ • (k r • red (i 1)) := (inv_smul_smul₀ kr _).symm
      _ = j a := by rw [diff, ← map_smul]; rfl
  have left (x : R) : red (i x) = j (a * k x) := by
    rw [scale, base, ← map_smul, smul_eq_mul, mul_comm]
  obtain ⟨t, ht⟩ := sq 1
  let b := p (red t)
  have right (m : M) : p (red m) = b * k (q m) := by
    obtain ⟨x, hx⟩ := (ex (m - q m • t)).mp (by
      rw [map_sub, map_smul, ht, smul_eq_mul, mul_one, sub_self])
    have h := (ep (red (m - q m • t))).mpr ⟨a * k x, by rw [← left, hx]⟩
    rw [map_sub, map_smulₛₗ, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    exact h.trans (mul_comm _ _)
  have hb : b ≠ 0 := by
    obtain ⟨v, hv⟩ := sp 1
    obtain ⟨m, rfl⟩ := sr v
    intro h
    rw [right, h, zero_mul] at hv
    exact zero_ne_one hv
  refine ⟨?_, ?_, a, b, ha, hb, left, right⟩
  · intro g
    have h := er g (i 1)
    rw [ei, mul_one, left, base, ej] at h
    exact mul_left_cancel₀ ha ((ij h).trans (mul_comm _ _))
  · intro g
    have h := congrArg p (er g t)
    rw [eproj, right, eq, ht, mul_one] at h
    exact mul_left_cancel₀ hb (h.trans (mul_one b).symm)

import OMAStatements.S_arxiv_2608_25975

open OMA.S_arxiv_2608_25975
open Matrix

private theorem clear_denominators (x y u : ℚ) :
    ∃ k X Y U : ℤ, k ≠ 0 ∧
      (X : ℚ) = (k : ℚ) * x ∧ (Y : ℚ) = (k : ℚ) * y ∧ (U : ℚ) = (k : ℚ) * u := by
  have hden (q : ℚ) : (q.den : ℚ) * q = q.num := by
    rw [mul_comm]
    exact (eq_div_iff (by positivity : (q.den : ℚ) ≠ 0)).mp q.num_div_den.symm
  refine ⟨(x.den : ℤ) * y.den * u.den, x.num * y.den * u.den,
    (x.den : ℤ) * y.num * u.den, (x.den : ℤ) * y.den * u.num,
    by positivity, ?_, ?_, ?_⟩
  · push_cast
    rw [← hden x]
    ring
  · push_cast
    rw [← hden y]
    ring
  · push_cast
    rw [← hden u]
    ring

private theorem hom_scale {R : Type} [CommRing R] (a b c d e f : ℤ) (k x y u : R) :
    hom a b c d e f (k * x) (k * y) (k * u) = k ^ 2 * hom a b c d e f x y u := by
  unfold hom
  ring

private theorem integer_point (a b c d e f : ℤ) (x y u : ℚ)
    (h : hom a b c d e f x y u = 0) :
    ∃ X Y U : ℤ, hom a b c d e f X Y U = 0 ∧
      (X = 0 ↔ x = 0) ∧ (Y = 0 ↔ y = 0) ∧ (U = 0 ↔ u = 0) := by
  obtain ⟨k, X, Y, U, hk, hX, hY, hU⟩ := clear_denominators x y u
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hscale : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
    rw [hX, hY, hU, hom_scale, h, mul_zero]
  have hcast (t : ℤ) (q : ℚ) (ht : (t : ℚ) = (k : ℚ) * q) : t = 0 ↔ q = 0 := by
    rw [← Int.cast_eq_zero (α := ℚ), ht, mul_eq_zero]
    simp [hk']
  refine ⟨X, Y, U, ?_, hcast X x hX, hcast Y y hY, hcast U u hU⟩
  unfold hom at *
  exact_mod_cast hscale

private theorem affine_point (a b c d e f : ℤ)
    (hdet : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0)
    (x y u : ℚ) (hn : (x, y, u) ≠ (0, 0, 0)) (h : hom a b c d e f x y u = 0) :
    ∃ X Y : ℚ, conic a b c d e f X Y = 0 := by
  by_cases hu : u = 0
  · subst u
    -- A line in the direction (x, y) has only a linear term in its parameter.
    let L (s t : ℚ) : ℚ :=
      (2 * (a : ℚ) * x + (b : ℚ) * y) * s +
        ((b : ℚ) * x + 2 * (c : ℚ) * y) * t + (d : ℚ) * x + (e : ℚ) * y
    have hline : ∃ s t, L s t ≠ 0 := by
      by_contra! hl
      have h0 := hl 0 0
      have h1 := hl 1 0
      have h2 := hl 0 1
      simp only [L, mul_zero, zero_add, mul_one, add_zero] at h0 h1 h2
      let M : Matrix (Fin 3) (Fin 3) ℚ :=
        !![2 * (a : ℚ), b, d; b, 2 * (c : ℚ), e; d, e, 2 * (f : ℚ)]
      have hM : M.det ≠ 0 := by
        have hc : ((!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det : ℚ) = M.det := by
          simp [M, Matrix.det_fin_three]
        intro hz
        exact hdet (by exact_mod_cast hc.trans hz)
      have hv : M *ᵥ ![x, y, 0] = M *ᵥ 0 := by
        ext i
        fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
      have hunit := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hM)
      have hz := Matrix.mulVec_injective_iff_isUnit.mpr hunit hv
      have hx : x = 0 := by simpa using congrFun hz (0 : Fin 3)
      have hy : y = 0 := by simpa using congrFun hz (1 : Fin 3)
      exact hn (by simp [hx, hy])
    obtain ⟨s, t, hst⟩ := hline
    let r := -conic a b c d e f s t / L s t
    have htop : (a : ℚ) * x ^ 2 + (b : ℚ) * x * y + (c : ℚ) * y ^ 2 = 0 := by
      simpa [hom] using h
    refine ⟨s + r * x, t + r * y, ?_⟩
    calc
      _ = conic a b c d e f s t + r * L s t +
          r ^ 2 * ((a : ℚ) * x ^ 2 + (b : ℚ) * x * y + (c : ℚ) * y ^ 2) := by
        unfold conic L
        ring
      _ = 0 := by
        rw [htop, mul_zero, add_zero]
        dsimp [r]
        field_simp
        ring
  · refine ⟨x / u, y / u, ?_⟩
    have hscale : u ^ 2 * conic a b c d e f (x / u) (y / u) = hom a b c d e f x y u := by
      unfold conic hom
      field_simp
    exact (mul_eq_zero.mp (hscale.trans h)).resolve_left (pow_ne_zero _ hu)

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hdet
  have hfinite : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
    rintro ⟨x, y, h⟩
    have h' : hom a b c d e f x y (1 : ℚ) = 0 := by simpa [hom, conic] using h
    obtain ⟨X, Y, U, hXYU, _, _, hU⟩ := integer_point a b c d e f x y 1 h'
    exact ⟨X, Y, U, fun hz => one_ne_zero (hU.mp hz), hXYU⟩
  have hrat : (∃ X Y U : ℤ, (X, Y, U) ≠ (0, 0, 0) ∧ hom a b c d e f X Y U = 0) →
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨X, Y, U, hn, h⟩
    refine ⟨X, Y, U, ?_, ?_⟩
    · intro he
      apply hn
      have hX : (X : ℚ) = 0 := congrArg Prod.fst he
      have hY : (Y : ℚ) = 0 := congrArg (fun p => p.2.1) he
      have hU : (U : ℚ) = 0 := congrArg (fun p => p.2.2) he
      simp [show X = 0 by exact_mod_cast hX, show Y = 0 by exact_mod_cast hY,
        show U = 0 by exact_mod_cast hU]
    · unfold hom at *
      exact_mod_cast h
  refine ⟨⟨?_, ?_⟩, ⟨hrat, ?_⟩, hfinite⟩
  · intro hx
    obtain ⟨X, Y, U, hU, h⟩ := hfinite hx
    exact ⟨X, Y, U, fun he => hU (congrArg (fun p => p.2.2) he), h⟩
  · intro hx
    obtain ⟨x, y, u, hn, h⟩ := hrat hx
    exact affine_point a b c d e f hdet x y u hn h
  · rintro ⟨x, y, u, hn, h⟩
    obtain ⟨X, Y, U, h', hX, hY, hU⟩ := integer_point a b c d e f x y u h
    refine ⟨X, Y, U, fun he => hn ?_, h'⟩
    simp [hX.mp (congrArg Prod.fst he), hY.mp (congrArg (fun p => p.2.1) he),
      hU.mp (congrArg (fun p => p.2.2) he)]

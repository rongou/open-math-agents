import OMAStatements.S_mo_293431

-- Credit: @bigdegenenergy
namespace OMA.R_mo_293431_R1

open OMA.S_mo_293431 MvPowerSeries

-- Eisenstein at the uniformizer x of the one-variable special fiber.
def H1 : Prop := Irreducible g

-- The coefficient ring survives a distinguished quadratic relation. Indeed,
-- Weierstrass division leaves a coefficient series as its own remainder.
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (a b : PS V), constantCoeff a = 0 → constantCoeff b = 0 →
    let j := rename (R := ℚ) (someEmb V)
    let T : PS (Option V) := X none
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {T^2 - j a * T - j b})).comp j.toRingHom)

-- Eliminate x=t(t-y). Divisibility of a coefficient by y(t-y)^n
-- then forces divisibility by y t^n (t-y)^n, by the symmetry t ↦ y-t.
-- Conversely y x^n is obtained using t^n in the parameter ideal power.
def H3 : Prop :=
  ∀ k n : ℕ,
    let Y := includeCoeff k y
    let I := Ideal.span {fSeries k} ⊔
      Ideal.span {Y * (t - Y)^n} * Ideal.span {t, Y}^n
    I.comap (includeCoeff k).toRingHom = Ideal.span {y * x^n}

-- In the two-variable plane, the n+1 degree-n monomials survive
-- independently modulo the next power. Scaling by a nonzero series
-- preserves the module isomorphism type of this ideal.
def H4 : Prop :=
  ∀ (n : ℕ) (a : PS Bool), a ≠ 0 → ∀ S : Finset (PS Bool),
    Ideal.span (S : Set (PS Bool)) =
      Ideal.span {a} * Ideal.span {X false, X true}^n → n+1 ≤ S.card

lemma special_y (k : ℕ) : specializeCoeff k y = 0 := by
  apply killCompl_X_eq_zero
  rintro ⟨i, hi⟩
  cases hi

private lemma special_x (k : ℕ) : specializeCoeff k x = X () :=
  killCompl_X (e := keepX k) ()

private lemma polynomial_specializes (k : ℕ) : (f k).map (specializeCoeff k).toRingHom = g := by
  simp [f, g, special_y, special_x]

private lemma monic_f (k : ℕ) : (f k).Monic := by
  simpa [f, sub_eq_add_neg] using
    (Polynomial.isMonicOfDegree_sub_add_two (y (k := k)) (-x)).monic

private lemma irreducible_f (h : Irreducible g) (k : ℕ) : Irreducible (f k) := by
  let φ := (specializeCoeff k).toRingHom
  have hm := monic_f k
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  obtain ⟨h1, hfac⟩ := hg.irreducible_iff_natDegree.mp h
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · intro heq
    apply h1
    rw [← polynomial_specializes k, heq, Polynomial.map_one]
  · intro p q hp hq hpq
    have hh : p.map φ * q.map φ = g := by
      rw [← Polynomial.map_mul, hpq]; exact polynomial_specializes k
    simpa only [hp.natDegree_map, hq.natDegree_map] using
      hfac _ _ (hp.map φ) (hq.map φ) hh

private lemma series_f (k : ℕ) : fSeries k = t^2 - includeCoeff k y * t - includeCoeff k x := by
  simp [fSeries, f, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

private lemma series_g : gSeries = (X none)^2 - rename (someEmb Unit) (X ()) := by
  simp [gSeries, g, Polynomial.eval₂_sub, Polynomial.eval₂_pow]

private lemma fiber_maps (k : ℕ) : specialize k (fSeries k) = gSeries ∧
    specialize k (includeCoeff k y) = 0 := by
  have ht : specialize k t = X none := killCompl_X (e := keepTX k) none
  have hx : specialize k (includeCoeff k x) = X (some ()) := by
    rw [includeCoeff, x, rename_X]
    exact killCompl_X (e := keepTX k) (some ())
  have hy : specialize k (includeCoeff k y) = 0 := by
    rw [includeCoeff, y, rename_X]
    apply killCompl_X_eq_zero
    rintro ⟨i, hi⟩
    cases i <;> cases hi
  refine ⟨?_, hy⟩
  simp [series_f, series_g, ht, hx, hy, someEmb]
  rfl

-- To detect large generating sets we need only one plane image, not an
-- isomorphism with the full hypersurface: kill the free variables and
-- replace x by t(t-y).
private lemma plane_map (k : ℕ) : ∃ φ : PS (Ambient k) →+* PS Bool,
    φ (fSeries k) = 0 ∧ φ t = X false ∧ φ (includeCoeff k y) = X true := by
  let v : Ambient k → PS Bool
    | none => X false
    | some none => X false * (X false - X true)
    | some (some none) => X true
    | some (some (some _)) => 0
  have hv : HasSubst v := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    rcases i with _ | (_ | (_ | i)) <;> simp [v]
  let φ := (substAlgHom (R := ℚ) hv).toRingHom
  have hX (i : Ambient k) : φ (X i) = v i := substAlgHom_X hv i
  have ht : φ t = X false := hX none
  have hy : φ (includeCoeff k y) = X true := by
    rw [includeCoeff, y, rename_X]; exact hX _
  have hx : φ (includeCoeff k x) = X false * (X false - X true) := by
    rw [includeCoeff, x, rename_X]; exact hX _
  refine ⟨φ, ?_, ht, hy⟩
  rw [series_f, map_sub, map_sub, map_pow, map_mul, ht, hx, hy]
  ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293431.main := by
  intro hg hj hc hd
  refine ⟨Polynomial.monic_X_pow_sub_C _ (by decide), hg, ?_, ?_⟩
  · rw [series_g]
    let j := rename (R := ℚ) (someEmb Unit)
    have he : (X none : PS (Option Unit)) ^ 2 - j (X ()) =
        X none ^ 2 - j 0 * X none - j (X ()) := by rw [map_zero, zero_mul, sub_zero]
    rw [he]
    exact hj Unit 0 (X ()) (map_zero _) (constantCoeff_X _)
  intro k
  refine ⟨monic_f k, irreducible_f hg k, polynomial_specializes k, ?_, ?_⟩
  · rw [series_f]
    exact hj (Coeff k) y x (constantCoeff_X _) (constantCoeff_X _)
  intro n
  let Y := includeCoeff k y
  let I := Ideal.span {fSeries k} ⊔ Ideal.span {Y * (t - Y)^n} * Ideal.span {t, Y}^n
  refine ⟨I, Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)), ?_, hc k n, ?_⟩
  · obtain ⟨hf, hy⟩ := fiber_maps k
    simp [I, Y, Ideal.map_sup, Ideal.map_mul, Ideal.map_span, hf, hy]
  intro S hS
  classical
  obtain ⟨φ, hφ, ht, hy⟩ := plane_map k
  have him : Ideal.span ((S.image φ : Finset _) : Set (PS Bool)) =
      Ideal.span {X true * (X false - X true)^n} * Ideal.span {X false, X true}^n := by
    rw [Finset.coe_image, ← Ideal.map_span, hS]
    simp [I, Y, Ideal.map_sup, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, hφ, ht, hy]
  have hne : (X false : PS Bool) - X true ≠ 0 := by simp [sub_ne_zero, X_inj]
  have hY : (X true : PS Bool) ≠ 0 :=
    (ne_zero_iff_exists_coeff_ne_zero _).mpr ⟨Finsupp.single true 1, by simp⟩
  exact (hd n _ (mul_ne_zero hY (pow_ne_zero _ hne)) _ him).trans Finset.card_image_le

end OMA.R_mo_293431_R1

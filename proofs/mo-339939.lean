import OMAStatements.S_mo_339939

/-
Crux
∀ {S W : Type*} [Group W] {M : CoxeterMatrix S}
  (C : CoxeterSystem M W) (I : Set S) (R : W → W → ZPoly)
  (w : W) (P : W → ZPoly), IsKLColumn C I R w P →
  ∀ (n : ℕ) (u : W) (i : ℕ), Parabolic C I u → BruhatLE C u w →
    C.length w - C.length u ≤ n → chainSum C I R w n u i = (P u).coeff i
-/

open OMA.S_mo_339939 Polynomial
open scoped BigOperators

section

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (C : CoxeterSystem M W)

private theorem bruhat_length_lt {u v : W} (huv : BruhatLE C u v) (hne : u ≠ v) :
    C.length u < C.length v := by
  obtain ⟨l, hl, hlprod⟩ := C.exists_isReduced v
  obtain ⟨k, hkl, hk, hkprod⟩ := huv l hl hlprod.symm
  have hu : C.length u = k.length := hkprod ▸ CoxeterSystem.IsReduced.eq C hk
  have hv : C.length v = l.length := hlprod.symm ▸ CoxeterSystem.IsReduced.eq C hl
  by_contra! hle
  have heq : k = l := hkl.eq_of_length_le (by omega)
  apply hne
  rw [← hkprod, hlprod, heq]

private theorem chainSum_eq_coeff {I : Set S} {R : W → W → ZPoly}
    {w : W} {P : W → ZPoly} (hP : IsKLColumn C I R w P)
    (n : ℕ) (u : W) (i : ℕ) (hu : Parabolic C I u) (huw : BruhatLE C u w)
    (hn : C.length w - C.length u ≤ n) :
    chainSum C I R w n u i = (P u).coeff i := by
  classical
  induction n generalizing u i with
  | zero =>
    have he : u = w := by
      by_contra hne
      have hlt := bruhat_length_lt C huw hne
      omega
    subst u
    simp [chainSum, hP.diagonal, coeff_one]
  | succ n ih =>
    by_cases he : u = w
    · subst u
      simp [chainSum, hP.diagonal, coeff_one]
    · by_cases hi : 2 * i < C.length w - C.length u
      · have hInv := hP.inversion u hu huw he i
        rw [if_pos (by omega), hP.degreeBound u hu huw he _ (by omega)] at hInv
        simp only [chainSum, if_neg he, if_pos hi]
        have hSum :
            (∑ z ∈ upper C I u w, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
                (R u z).coeff ab.1 * chainSum C I R w n z ab.2) =
              (∑ z ∈ upper C I u w, R u z * P z).coeff i := by
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_congr rfl
          intro z hz
          have ⟨hzParabolic, huz, hne, hzw⟩ :
              Parabolic C I z ∧ BruhatLE C u z ∧ u ≠ z ∧ BruhatLE C z w := by
            unfold upper at hz
            exact (Finset.mem_filter.mp hz).2
          have hzDepth : C.length w - C.length z ≤ n := by
            have hlt := bruhat_length_lt C huz hne
            omega
          rw [coeff_mul]
          apply Finset.sum_congr rfl
          intro ab _
          rw [ih z ab.2 hzParabolic hzw hzDepth]
        rw [hSum]
        omega
      · simp [chainSum, he, hi, hP.degreeBound u hu huw he i hi]

end

private theorem charge_eq_zero_iff (a : ℤ) : charge a = 0 ↔ a = 0 := by
  unfold charge
  split_ifs <;> simp_all

private theorem charge_eq_one_iff (a : ℤ) : charge a = 1 ↔ a = 1 := by
  unfold charge
  split_ifs <;> simp_all

private theorem power_iff_coeff_charge (p : ZPoly) (b : ℕ)
    (hZero : ∀ i, ¬ i < b → p.coeff i = 0) :
    (∃ r : ℕ, p = X ^ r) ↔ (∑ i ∈ Finset.range b, charge (p.coeff i)) = 1 := by
  constructor
  · rintro ⟨r, hp⟩
    have hr : r ∈ Finset.range b := by
      rw [Finset.mem_range]
      by_contra h
      simpa [hp, coeff_X_pow] using hZero r h
    rw [Finset.sum_eq_single r]
    · simp [hp, coeff_X_pow, charge]
    · intro i _ hir
      simp [hp, coeff_X_pow, hir, charge]
    · exact fun h => (h hr).elim
  · intro h
    let f : ℕ → ℕ := fun i => charge (p.coeff i)
    change (∑ i ∈ Finset.range b, f i) = 1 at h
    have hne : (∑ i ∈ Finset.range b, f i) ≠ 0 := by omega
    obtain ⟨r, hr, hrNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsplit := Finset.sum_erase_add (Finset.range b) f hr
    have hrOne : f r = 1 := by omega
    have hrest : ∑ i ∈ (Finset.range b).erase r, f i = 0 := by omega
    refine ⟨r, ?_⟩
    apply Polynomial.ext
    intro i
    rw [coeff_X_pow]
    by_cases hir : i = r
    · subst i
      simpa using (charge_eq_one_iff (p.coeff r)).mp hrOne
    · rw [if_neg hir]
      by_cases hi : i < b
      · have hmem := Finset.mem_erase.mpr ⟨hir, Finset.mem_range.mpr hi⟩
        have hfi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (f j))).mp hrest i hmem
        exact (charge_eq_zero_iff (p.coeff i)).mp hfi
      · exact hZero i hi

theorem OMA.solution : type_of% @OMA.S_mo_339939.main := by
  intro S W inst M C I R u w P hu _ hP
  classical
  unfold monicPowerTest
  by_cases he : u = w
  · subst u
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by simpa using hP.diagonal⟩⟩
  by_cases huw : BruhatLE C u w
  · simp only [he, huw, true_and, false_or]
    let d := C.length w - C.length u
    have hSum :
        (∑ i ∈ Finset.range ((d + 1) / 2), charge (chainSum C I R.val w d u i)) =
          ∑ i ∈ Finset.range ((d + 1) / 2), charge ((P u).coeff i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [chainSum_eq_coeff C hP d u i hu huw (Nat.le_refl d)]
    change (∃ r : ℕ, P u = X ^ r) ↔
      (∑ i ∈ Finset.range ((d + 1) / 2), charge (chainSum C I R.val w d u i)) = 1
    rw [hSum]
    exact power_iff_coeff_charge (P u) ((d + 1) / 2) fun i hi =>
      hP.degreeBound u hu huw he i (by dsimp [d] at hi; omega)
  · simp only [he, huw, false_or, false_and, iff_false]
    rintro ⟨r, hr⟩
    have hcoeff := congrArg (fun p : ZPoly => p.coeff r) hr
    simp [hP.offOrder u hu huw, coeff_X_pow] at hcoeff

import OMAStatements.S_mo_337443

open OMA.S_mo_337443

namespace OMA.P_mo_337443

abbrev A := DualNumber (ZMod 2)

instance : Finite A := inferInstanceAs (Finite (ZMod 2 × ZMod 2))

instance : IsNoetherianRing A := isNoetherian_of_finite A A

lemma maxSq : (IsLocalRing.maximalIdeal A) ^ 2 = ⊥ := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_pow, pow_two,
    DualNumber.eps_mul_eps]
  exact Ideal.span_singleton_eq_bot.mpr rfl

lemma powBot (n : ℕ) (hn : 2 ≤ n) : (IsLocalRing.maximalIdeal A) ^ n = ⊥ := by
  have h := Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal A) hn
  rw [maxSq] at h
  exact le_bot_iff.mp h

instance : IsAdicComplete (IsLocalRing.maximalIdeal A) A where
  haus' x hx := by
    have h := hx 2
    rw [maxSq, Submodule.bot_smul, SModEq.bot] at h
    exact h
  prec' f hf := by
    refine ⟨f 2, fun n => ?_⟩
    rcases le_total n 2 with h | h
    · exact hf h
    · have h2 := hf h
      rw [maxSq, Submodule.bot_smul, SModEq.bot] at h2
      rw [h2]
      exact SModEq.refl _

end OMA.P_mo_337443

open OMA.P_mo_337443 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337443.main) := by
  intro H
  let g0 : A →+* A := (TrivSqZeroExt.inlAlgHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.comp
    (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
  have hg0 : ∀ a : A, g0 a = TrivSqZeroExt.inl a.fst := fun a => rfl
  have ha : MvPowerSeries.HasSubst
      (fun _ : Fin 1 => (MvPowerSeries.C (DualNumber.eps : A) : MvPowerSeries (Fin 0) A)) :=
    ⟨fun _ => by
      rw [MvPowerSeries.constantCoeff_C]
      exact ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩, fun _ => Set.toFinite _⟩
  let F : MvPowerSeries (Fin 1) A →+* MvPowerSeries (Fin 0) A :=
    (MvPowerSeries.substAlgHom (R := A) ha).toRingHom.comp (MvPowerSeries.map g0)
  have hFC : ∀ a : A, F (MvPowerSeries.C a) = MvPowerSeries.C (g0 a) := by
    intro a
    have h1 := (MvPowerSeries.substAlgHom (R := A) ha).commutes (g0 a)
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
    simp only [F, RingHom.comp_apply, MvPowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact h1
  have hFX : F (MvPowerSeries.X 0) = MvPowerSeries.C (DualNumber.eps : A) := by
    simp only [F, RingHom.comp_apply, MvPowerSeries.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact MvPowerSeries.substAlgHom_X ha 0
  have hsurj : Function.Surjective F := by
    intro y
    refine ⟨MvPowerSeries.C (TrivSqZeroExt.inl (MvPowerSeries.constantCoeff y).fst) +
      MvPowerSeries.C (TrivSqZeroExt.inl (MvPowerSeries.constantCoeff y).snd) *
        MvPowerSeries.X 0, ?_⟩
    rw [map_add, map_mul, hFC, hFC, hFX, ← map_mul, ← map_add]
    apply MvPowerSeries.ext
    intro m
    have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, hg0]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  obtain ⟨e, he⟩ := H A 1 0 F hsurj
  have h0 : F (e (MvPowerSeries.X 0)) = 0 := by simpa using he 0
  have heC : ∀ a : A, e (MvPowerSeries.C a) = MvPowerSeries.C a := by
    intro a
    have h1 := e.commutes a
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have key : ∀ h : MvPowerSeries (Fin 1) A,
      F (e h) = MvPowerSeries.C (g0 (MvPowerSeries.constantCoeff h)) := by
    intro h
    obtain ⟨q, hq⟩ : MvPowerSeries.X 0 ∣ h - MvPowerSeries.C (MvPowerSeries.constantCoeff h) := by
      rw [MvPowerSeries.X_dvd_iff]
      intro m hm
      have hm0 : m = 0 := by
        apply Finsupp.ext
        intro i
        fin_cases i
        simpa using hm
      subst hm0
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hh : h = MvPowerSeries.C (MvPowerSeries.constantCoeff h) + MvPowerSeries.X 0 * q := by
      rw [← hq]; ring
    rw [hh, map_add, map_add, map_mul, map_mul, heC, hFC, h0, zero_mul, add_zero]
    congr 2
    simp
  obtain ⟨h, hh⟩ := (hsurj.comp e.surjective) (MvPowerSeries.C (DualNumber.eps : A))
  simp only [Function.comp_apply] at hh
  rw [key] at hh
  have h2 := congrArg (fun p => (MvPowerSeries.constantCoeff p).snd) hh
  simp [hg0] at h2

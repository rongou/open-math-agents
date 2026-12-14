import OMAStatements.S_mo_97578

namespace OMA_mo_97578_Proof

private lemma tropical_add_eq_zero_iff (a b : Tropical (WithTop ℤ)) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h' : Tropical.untrop (a + b) = ⊤ := congrArg Tropical.untrop h
    rw [Tropical.untrop_add] at h'
    rw [min_eq_top] at h'
    exact ⟨Tropical.untrop_injective h'.1, Tropical.untrop_injective h'.2⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma tropical_mul_eq_zero_iff (a b : Tropical (WithTop ℤ)) :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have h' : Tropical.untrop (a * b) = ⊤ := congrArg Tropical.untrop h
    rw [Tropical.untrop_mul, WithTop.add_eq_top] at h'
    rcases h' with ha | hb
    · exact Or.inl (Tropical.untrop_injective ha)
    · exact Or.inr (Tropical.untrop_injective hb)
  · rintro (rfl | rfl) <;> simp

private lemma finset_sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → Tropical (WithTop ℤ)) :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, tropical_add_eq_zero_iff, ih]
    simp

private lemma mvpoly_add_eq_zero_iff (σ : Type) (a b : MvPolynomial σ (Tropical (WithTop ℤ))) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · ext d
      have hd := congrArg (fun q => MvPolynomial.coeff d q) h
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hd
      exact ((tropical_add_eq_zero_iff _ _).mp hd).1
    · ext d
      have hd := congrArg (fun q => MvPolynomial.coeff d q) h
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hd
      exact ((tropical_add_eq_zero_iff _ _).mp hd).2
  · rintro ⟨rfl, rfl⟩
    simp

private lemma mvpoly_mul_eq_zero_iff (σ : Type) (a b : MvPolynomial σ (Tropical (WithTop ℤ))) :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  classical
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨ha, hb⟩ := hne
    obtain ⟨da, hda⟩ := MvPolynomial.support_nonempty.mpr ha
    obtain ⟨db, hdb⟩ := MvPolynomial.support_nonempty.mpr hb
    have hca : MvPolynomial.coeff da a ≠ 0 := MvPolynomial.mem_support_iff.mp hda
    have hcb : MvPolynomial.coeff db b ≠ 0 := MvPolynomial.mem_support_iff.mp hdb
    have hcoeff : MvPolynomial.coeff (da + db) (a * b) = 0 := by
      rw [h, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_mul, finset_sum_eq_zero_iff] at hcoeff
    have hprod : MvPolynomial.coeff da a * MvPolynomial.coeff db b = 0 := by
      exact hcoeff (da, db) (by simp)
    rcases (tropical_mul_eq_zero_iff _ _).mp hprod with h1 | h2
    · exact hca h1
    · exact hcb h2
  · rintro (rfl | rfl) <;> simp

private def zeroEquivCon (σ : Type) : RingCon (MvPolynomial σ (Tropical (WithTop ℤ))) where
  r a b := a = 0 ↔ b = 0
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  add' {a b c d} hab hcd := by
    rw [mvpoly_add_eq_zero_iff, mvpoly_add_eq_zero_iff, hab, hcd]
  mul' {a b c d} hab hcd := by
    rw [mvpoly_mul_eq_zero_iff, mvpoly_mul_eq_zero_iff, hab, hcd]

end OMA_mo_97578_Proof

theorem OMA.solution : type_of% @OMA.S_mo_97578.main := by
  intro σ r hr p hp
  have h : ∀ a b : MvPolynomial σ (Tropical (WithTop ℤ)), ringConGen r a b → (a = 0 ↔ b = 0) := by
    intro a b hab
    induction hab with
    | of x y hxy =>
      obtain ⟨hx, hy⟩ := hr x y hxy
      exact iff_of_false hx hy
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add _ _ ih1 ih2 =>
      rw [OMA_mo_97578_Proof.mvpoly_add_eq_zero_iff, OMA_mo_97578_Proof.mvpoly_add_eq_zero_iff,
        ih1, ih2]
    | mul _ _ ih1 ih2 =>
      rw [OMA_mo_97578_Proof.mvpoly_mul_eq_zero_iff, OMA_mo_97578_Proof.mvpoly_mul_eq_zero_iff,
        ih1, ih2]
  exact (h p 0 hp).mpr rfl

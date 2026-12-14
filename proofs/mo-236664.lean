import OMAStatements.S_mo_236664

open OMA.S_mo_236664
open MvPolynomial

namespace OMA.P_mo_236664

noncomputable def vi {σ : Type} (s : Set σ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (X '' s)

noncomputable def eraseVars {σ : Type} (s : Set σ) : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := by
  classical
  exact eval₂Hom C (fun i => if i ∈ s then 0 else X i)

open scoped Classical in
lemma eraseVars_X {σ : Type} (s : Set σ) (i : σ) :
    eraseVars s (X i) = (if i ∈ s then 0 else X i) := by
  classical
  exact eval₂Hom_X' _ _ _

lemma vi_prime {σ : Type} (s : Set σ) : (vi s).IsPrime := by
  classical
  have h : vi s = RingHom.ker (eraseVars s) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      simp [RingHom.mem_ker, eraseVars_X, hi]
    · have eq : (Ideal.Quotient.mk (vi s)).comp (eraseVars s) = Ideal.Quotient.mk (vi s) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [eraseVars]
        · intro i
          simp only [RingHom.comp_apply, eraseVars_X]
          split_ifs with hi
          · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span ⟨i, hi, rfl⟩
          · rfl
      intro x hx
      have ex := RingHom.congr_fun eq x
      rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero] at ex
      exact Ideal.Quotient.eq_zero_iff_mem.mp ex.symm
  rw [h]
  exact RingHom.ker_isPrime _

lemma vi_X {σ : Type} (s : Set σ) (i : σ) : X i ∈ vi s ↔ i ∈ s := by
  classical
  refine ⟨fun h => ?_, fun h => Ideal.subset_span ⟨i,h,rfl⟩⟩
  have le : vi s ≤ RingHom.ker (eraseVars s) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    simp [RingHom.mem_ker, eraseVars_X, hj]
  have := RingHom.mem_ker.mp (le h)
  by_contra hn
  simp [eraseVars_X, hn] at this

lemma vi_lt {σ : Type} {s t : Set σ} (h : s ⊂ t) : vi s < vi t := by
  apply lt_of_le_not_ge
  · exact Ideal.span_mono (Set.image_mono h.le)
  · intro hle
    apply h.not_ge
    intro i hi
    exact (vi_X s i).mp (hle ((vi_X t i).mpr hi))

lemma vi_height_two {σ : Type} {i j : σ} (h : i ≠ j) :
    2 ≤ (vi ({i,j} : Set σ)).height := by
  haveI := vi_prime ({i} : Set σ)
  haveI := vi_prime ({i,j} : Set σ)
  haveI := vi_prime (∅ : Set σ)
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime
    (vi_lt (show (∅ : Set σ) ⊂ {i} by simp))
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime
    (vi_lt (show ({i} : Set σ) ⊂ {i,j} by
      refine Set.ssubset_iff_subset_ne.mpr ⟨by simp, ?_⟩
      intro eq
      have : j ∈ ({i} : Set σ) := by rw [eq]; simp
      exact h (by simpa [eq_comm] using this)))
  have h₁' : 1 ≤ (vi ({i} : Set σ)).height := by
    simpa [vi] using h₁
  exact (show (2 : ℕ∞) ≤ (vi ({i} : Set σ)).height + 1 by
    calc
      (2 : ℕ∞) = 1 + 1 := by decide
      _ ≤ _ := add_le_add h₁' le_rfl).trans h₂

lemma notflat : ¬ pullback.Flat := by
  classical
  intro hf
  letI := pullback.toAlgebra
  haveI : Module.Flat TargetRing SourceRing := hf
  let P := vi ({Sum.inl false, Sum.inl true} : Set (Bool ⊕ (Bool × Fin 3)))
  haveI : P.IsPrime := vi_prime _
  let p := P.under TargetRing
  haveI : p.IsPrime := inferInstance
  have hp : ∀ i : Fin 3, X i ∈ p := by
    intro i
    change pullback (X i) ∈ P
    simp only [pullback, eval₂Hom_X']
    exact P.add_mem (P.mul_mem_left _ (Ideal.subset_span (by simp [coord])))
      (P.mul_mem_left _ (Ideal.subset_span (by simp [coord])))
  have htop : vi (Set.univ : Set (Fin 3)) ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hp i
  haveI := vi_prime (Set.univ : Set (Fin 3))
  haveI := vi_prime ({0,1} : Set (Fin 3))
  have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime
    (vi_lt (show ({0,1} : Set (Fin 3)) ⊂ Set.univ by
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
      intro eq
      have : (2 : Fin 3) ∈ ({0,1} : Set (Fin 3)) := by rw [eq]; simp
      simpa using this))
  have hlow : 3 ≤ p.height :=
    ((show (3 : ℕ∞) ≤ (vi ({0,1} : Set (Fin 3))).height + 1 by
      calc
        (3 : ℕ∞) = 2 + 1 := by decide
        _ ≤ _ := add_le_add (vi_height_two (show (0 : Fin 3) ≠ 1 by decide)) le_rfl).trans h₃).trans (Ideal.height_mono htop)
  have huv : P.height ≤ 2 := by
    refine (Ideal.height_le_spanFinrank P (Ideal.IsPrime.ne_top inferInstance)).trans ?_
    unfold P vi
    rw [Set.image_insert_eq, Set.image_singleton]
    exact (Submodule.spanFinrank_span_le_encard _).trans ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; decide))
  have heq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have : p.height ≤ P.height := by rw [heq]; exact le_self_add
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hlow.trans (this.trans huv))

lemma surj : Function.Surjective (fun p : openPart => PrimeSpectrum.comap pullback p.1) := by
  intro p
  let r : SourceRing →+* TargetRing := eval₂Hom C (fun
    | Sum.inl b => if b then 0 else 1
    | Sum.inr (b,i) => if b then 0 else X i)
  have hr : r.comp pullback = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> simp [r, pullback, OMA.S_mo_236664.coeff, coord]
  refine ⟨⟨PrimeSpectrum.comap r p, ?_⟩, ?_⟩
  · change _ ∈ (PrimeSpectrum.basicOpen _ ⊔ PrimeSpectrum.basicOpen _)
    apply Or.inl
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    change r (coord false) ∉ p.asIdeal
    simpa [r, coord] using p.isPrime.one_notMem
  · ext x
    change (r.comp pullback) x ∈ p.asIdeal ↔ x ∈ p.asIdeal
    rw [hr]
    rfl

set_option maxHeartbeats 3000000 in
lemma chart_smooth (c : Bool) : (chart c).Smooth := by
  classical
  let A := MvPolynomial (Bool ⊕ Fin 3) TargetRing
  let z : A := X (Sum.inl c)
  let B := Localization.Away z
  let D := Localization.Away (coord c)
  let a := algebraMap A B
  let d := algebraMap SourceRing D
  let v : B := IsLocalization.Away.invSelf z
  have hv : a z * v = 1 := IsLocalization.Away.mul_invSelf z
  let F : A →+* D := eval₂Hom (chart c) (fun
    | Sum.inl b => d (coord b)
    | Sum.inr i => d (OMA.S_mo_236664.coeff (!c) i))
  have hFz : F z = d (coord c) := eval₂Hom_X' _ _ _
  let f : B →+* D := IsLocalization.Away.lift z
    (g := F) (hFz.symm ▸ IsLocalization.Away.algebraMap_isUnit (S := D) (coord c))
  let G : SourceRing →+* B := eval₂Hom (a.comp (C.comp C)) (fun
    | Sum.inl b => a (X (Sum.inl b))
    | Sum.inr (b,i) => if b = c then
        (a (C (X i)) - a (X (Sum.inr i)) * a (X (Sum.inl (!c)))) * v
      else a (X (Sum.inr i)))
  have hGc : ∀ b, G (coord b) = a (X (Sum.inl b)) := by intro b; exact eval₂Hom_X' _ _ _
  have hGz : G (coord c) = a z := hGc c
  let g : D →+* B := IsLocalization.Away.lift (coord c)
    (g := G) (hGz.symm ▸ IsLocalization.Away.algebraMap_isUnit (S := B) z)
  have hf : ∀ x, f (a x) = F x := fun x => IsLocalization.Away.lift_eq _ _ _
  have hg : ∀ x, g (d x) = G x := fun x => IsLocalization.Away.lift_eq _ _ _
  have hGx : ∀ b i, G (OMA.S_mo_236664.coeff b i) = if b = c then
        (a (C (X i)) - a (X (Sum.inr i)) * a (X (Sum.inl (!c)))) * v
      else a (X (Sum.inr i)) := by intro b i; exact eval₂Hom_X' _ _ _
  have hgp : g.comp (chart c) = a.comp C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (d (pullback (C r))) = a (C (C r))
      rw [show pullback (C r) = C r from eval₂Hom_C _ _ _, hg]
      exact eval₂Hom_C _ _ _
    · intro i
      change g (d (pullback (X i))) = a (C (X i))
      rw [hg]
      simp only [pullback,eval₂Hom_X',map_add,map_mul,hGc,hGx]
      cases c
      · simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, if_true, if_false]
        change a (X (Sum.inl false)) * v = 1 at hv
        linear_combination (a (C (X i)) - a (X (Sum.inr i)) * a (X (Sum.inl true))) * hv
      · simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, if_true, if_false]
        change a (X (Sum.inl true)) * v = 1 at hv
        linear_combination (a (C (X i)) - a (X (Sum.inr i)) * a (X (Sum.inl false))) * hv
  have hfc : f.comp (a.comp C) = chart c := by
    apply RingHom.ext
    intro r
    change f (a (C r)) = chart c r
    rw [hf]
    exact eval₂Hom_C _ _ _
  have hB : g.comp f = RingHom.id B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (f (a (C r))) = a (C r)
      rw [hf]
      rw [show F (C r) = chart c r from eval₂Hom_C _ _ _]
      exact RingHom.congr_fun hgp r
    · intro i
      change g (f (a (X i))) = a (X i)
      rw [hf]
      cases i with
      | inl b =>
        rw [show F (X (Sum.inl b)) = d (coord b) from eval₂Hom_X' _ _ _, hg, hGc]
      | inr i =>
        rw [show F (X (Sum.inr i)) = d (OMA.S_mo_236664.coeff (!c) i) from eval₂Hom_X' _ _ _, hg, hGx]
        cases c <;> simp
  have hvf : d (coord c) * f v = 1 := by
    have h := congrArg f hv
    simpa [hf,hFz] using h
  have hD : f.comp g = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (coord c))
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (g (d (C r))) = d (C r)
      rw [hg]
      rw [show G (C r) = a (C (C r)) from eval₂Hom_C _ _ _, hf,
        show F (C (C r)) = chart c (C r) from eval₂Hom_C _ _ _]
      change d (pullback (C r)) = d (C r)
      rw [show pullback (C r) = C r from eval₂Hom_C _ _ _]
    · rintro (b | ⟨b,i⟩)
      · change f (g (d (coord b))) = d (coord b)
        rw [hg,hGc,hf]
        exact eval₂Hom_X' _ _ _
      · change f (g (d (OMA.S_mo_236664.coeff b i))) = d (OMA.S_mo_236664.coeff b i)
        rw [hg,hGx]
        split_ifs with h
        · subst b
          simp only [map_mul,map_sub,hf]
          rw [show F (C (X i)) = chart c (X i) from eval₂Hom_C _ _ _,
            show F (X (Sum.inr i)) = d (OMA.S_mo_236664.coeff (!c) i) from eval₂Hom_X' _ _ _,
            show F (X (Sum.inl (!c))) = d (coord (!c)) from eval₂Hom_X' _ _ _]
          change (chart c (X i) - d (OMA.S_mo_236664.coeff (!c) i) * d (coord (!c))) * f v = d (OMA.S_mo_236664.coeff c i)
          change (d (pullback (X i)) - d (OMA.S_mo_236664.coeff (!c) i) * d (coord (!c))) * f v = d (OMA.S_mo_236664.coeff c i)
          rw [show pullback (X i) = OMA.S_mo_236664.coeff false i * coord false + OMA.S_mo_236664.coeff true i * coord true from eval₂Hom_X' _ _ _]
          simp only [map_add,map_mul]
          cases c
          · simp only [Bool.not_false]
            linear_combination d (OMA.S_mo_236664.coeff false i) * hvf
          · simp only [Bool.not_true]
            linear_combination d (OMA.S_mo_236664.coeff true i) * hvf
        · have : b = !c := by cases b <;> cases c <;> simp_all
          rw [hf, show F (X (Sum.inr i)) = d (OMA.S_mo_236664.coeff (!c) i) from eval₂Hom_X' _ _ _, this]
  have hb : Function.Bijective f := Function.bijective_iff_has_inverse.mpr
    ⟨g, fun x => RingHom.congr_fun hB x, fun x => RingHom.congr_fun hD x⟩
  have hs : (C : TargetRing →+* A).Smooth := RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have ha : a.Smooth := RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away z)
  rw [← hfc]
  exact (hs.comp ha).comp (RingHom.Smooth.of_bijective hb)

end OMA.P_mo_236664

open OMA.P_mo_236664

theorem OMA.solution : type_of% @OMA.S_mo_236664.main := by
  refine ⟨RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩,
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩, inferInstance, inferInstance,
    inferInstance, ?_, ?_, chart_smooth false, chart_smooth true, surj, notflat⟩
  · intro p hp hh
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
  · intro p hp
    have h : vi ({Sum.inl false, Sum.inl true} : Set (Bool ⊕ (Bool × Fin 3))) ≤ p.asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      have h' : ¬ (p ∈ PrimeSpectrum.basicOpen (coord false) ∨ p ∈ PrimeSpectrum.basicOpen (coord true)) := hp
      rcases hi with rfl | rfl
      · simpa [coord,PrimeSpectrum.mem_basicOpen] using (not_or.mp h').1
      · simpa [coord,PrimeSpectrum.mem_basicOpen] using (not_or.mp h').2
    exact (vi_height_two (show (Sum.inl false : Bool ⊕ (Bool × Fin 3)) ≠ Sum.inl true by decide)).trans (Ideal.height_mono h)

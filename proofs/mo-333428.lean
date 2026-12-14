import OMAStatements.S_mo_333428

open OMA.S_mo_333428 MeasureTheory Filter
namespace Mellin

private theorem matchNorms (x : I) :
    ∃ q : ℚ, 0 < (x.val.1 : ℝ) / (q : ℝ) ∧
      ∀ p : P, ‖(q : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
  classical
  have hx : ∀ᶠ p : P in cofinite, ‖(x.val.2 p : ℚ_[p.val])‖ = 1 := x.property
  let T := (eventually_cofinite.mp hx).toFinset
  let v := fun p : P => (x.val.2 p : ℚ_[p.val]).valuation
  let b : ℚ := ∏ p ∈ T, (p.val : ℚ) ^ v p
  have hb : 0 < (b : ℝ) := by
    unfold b
    rw [Rat.cast_prod]
    apply Finset.prod_pos
    intro p _
    rw [Rat.cast_zpow, Rat.cast_natCast]
    exact zpow_pos (by exact_mod_cast p.2.pos) _
  have hn (p : P) : ‖(b : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
    unfold b
    rw [Rat.cast_prod, norm_prod]
    simp only [Rat.cast_zpow, Rat.cast_natCast, norm_zpow]
    have h : ‖(p.val : ℚ_[p.val])‖ ^ v p = ‖(x.val.2 p : ℚ_[p.val])‖ := by
      rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (x.val.2 p).ne_zero, inv_zpow, zpow_neg]
    rw [Finset.prod_eq_single p, h]
    · intro q _ hq
      rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.2 q.2).mpr
        (fun e => hq (Subtype.ext e.symm))), one_zpow]
    · intro hp
      rw [h]
      simpa [T] using hp
  rcases lt_or_gt_of_ne x.val.1.ne_zero with h|h
  · exact ⟨-b, div_pos_of_neg_of_neg h (by simp [hb]), fun p => by simpa using hn p⟩
  · exact ⟨b, div_pos h hb, hn⟩

private theorem splitClass (r : C) :
    ∃ t : ℝ, ∃ u : I, UnitPart u ∧ r = cl (axis t) * cl u := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective principal r
  obtain ⟨q,hq,hn⟩ := matchNorms x
  have nz : q ≠ 0 := by
    intro e
    simp [e] at hq
  let d : I := ⟨(Units.mk0 (q : ℝ) (by exact_mod_cast nz),
    fun p : P => Units.mk0 (q : ℚ_[p.val]) (by exact_mod_cast nz)), by
      change ∀ᶠ p : P in cofinite, ‖(q : ℚ_[p.val])‖ = 1
      simp only [hn]
      exact x.property⟩
  have hd : cl d = 1 := (QuotientGroup.eq_one_iff d).mpr ⟨q,rfl,fun _ => rfl⟩
  let t := Real.log ((x.val.1 : ℝ) / (q : ℝ))
  refine ⟨t, x / d / axis t, ⟨?_, ?_⟩, ?_⟩
  · apply Units.ext
    simp [axis, d, t, Real.exp_log hq, x.val.1.ne_zero, nz]
  · intro p
    simp [axis, d, norm_div, hn, (x.val.2 p).ne_zero]
  · change cl x = _
    rw [map_div, map_div, hd, div_one, mul_div_cancel]

private theorem singleUnit (p : P) (a : L p) (ha : ‖(a : ℚ_[p.val])‖ = 1) :
    UnitPart (atPlace p a) := by
  refine ⟨rfl, fun q => ?_⟩
  by_cases h : q = p
  · subst q
    simp [atPlace, ha]
  · simp [atPlace, Function.update_of_ne h]

private theorem singleMul (p : P) (a b : L p) :
    atPlace p (a*b) = atPlace p a * atPlace p b := by
  apply Subtype.ext
  apply Prod.ext
  · simp [atPlace]
  · funext q
    by_cases h : q = p
    · subst q
      simp [atPlace]
    · simp [atPlace, Function.update_of_ne h]

private theorem detect (χ : C →* ℂ) (S : Finset P)
    (lev : ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1)
    (triv : ∀ p ∈ S, ∀ a : L p, ‖(a : ℚ_[p.val])‖ = 1 → χ (cl (atPlace p a)) = 1) :
    ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      χ (cl x) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun x h k => lev x h k (by simp)
  | @insert p S hp ih =>
    apply ih _ (fun q h => triv q (Finset.mem_insert_of_mem h))
    intro x hx hn he
    let b := atPlace p (x.val.2 p)
    have hb : χ (cl b) = 1 := triv p (by simp) _ (hn p)
    have hu := singleUnit p (x.val.2 p) (hn p)
    have h : χ (cl (x / b)) = 1 := by
      apply lev
      · simpa [b, atPlace] using hx
      · intro q
        simp [norm_div, hn, show ‖(b.val.2 q : ℚ_[q.val])‖ = 1 from hu.2 q]
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl|h
        · simp [b, atPlace]
        · have e : q ≠ p := by rintro rfl; contradiction
          simp [b, atPlace, Function.update_of_ne e, he q h]
    rwa [map_div, map_div, hb, div_one] at h

private theorem cancelIntegral {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f : G → ℂ) (g : G)
    (c : ℂ) (hc : c ≠ 1) (hf : ∀ y, f (g*y) = c * f y) :
    (∫ y, f y ∂μ) = 0 := by
  by_contra h
  apply hc
  apply (mul_eq_right₀ h).mp
  rw [← integral_const_mul]
  simp_rw [← hf]
  exact integral_mul_left_eq_self f g

private theorem axisAdd (s t : ℝ) : axis (s+t) = axis s * axis t := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact Real.exp_add s t
  · simp [axis]

end Mellin

open Mellin
theorem OMA.solution : type_of% @OMA.S_mo_333428.main := by
  intro χ S nontriv lev
  have haxis (t : ℝ) : χ (cl (axis t)) = 1 :=
    lev _ (Real.exp_pos t) (by simp [axis]) (by simp [axis])
  refine ⟨splitClass, ?_, ?_, ?_⟩
  · intro B s hB u hu y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective principal y
    change B (cl u * cl x) = B (cl x)
    rw [← map_mul, hB, hB]
    have e : modulus (u * x) = modulus x := by
      simp [modulus, hu.1, norm_mul, hu.2]
    rw [e]
  · intro F hF r
    obtain ⟨s,u,hu,e⟩ := splitClass r
    have he (t : ℝ) : F (r * cl (axis t)) = F (cl (axis (s+t))) := by
      rw [e, axisAdd, map_mul, mul_comm (cl (axis s)) (cl u), mul_assoc, hF u hu]
    have h1 : slice F 1 = ∫ t : ℝ, F (cl (axis t)) := by
      unfold slice
      apply integral_congr_ae
      exact Eventually.of_forall fun t => congrArg F (one_mul (cl (axis t)))
    rw [h1]
    unfold slice
    simp only [map_mul, haxis, mul_one, he]
    rw [integral_mul_const, mul_comm]
    exact congrArg (χ r * ·) (integral_add_left_eq_self (μ := volume) (fun t => F (cl (axis t))) s)
  · have ram : ∃ p ∈ S, ∃ a : L p, ‖(a : ℚ_[p.val])‖ = 1 ∧ χ (cl (atPlace p a)) ≠ 1 := by
      by_contra! h
      obtain ⟨r,hr⟩ := nontriv
      obtain ⟨s,u,hu,e⟩ := splitClass r
      have hpos : 0 < (u.val.1 : ℝ) := by simp [hu.1]
      apply hr
      rw [e, map_mul, haxis, detect χ S lev h u hpos hu.2, one_mul]
    obtain ⟨p,hp,a,ha,hχ⟩ := ram
    refine ⟨p,hp,a,ha,hχ,?_,?_⟩
    · intro F B hF hB
      have hu := singleUnit p a ha
      have he (y : C) :
          F (cl (atPlace p a) * y) * χ (cl (atPlace p a) * y) * B (cl (atPlace p a) * y) =
          χ (cl (atPlace p a)) * (F y * χ y * B y) := by
        rw [hF _ hu, hB _ hu, map_mul]
        ring
      refine ⟨he, ?_⟩
      intro _ _ μ _
      exact cancelIntegral μ _ _ _ hχ he
    · intro W s hW _ _ ν _
      apply cancelIntegral ν _ a _ hχ
      intro y
      rw [hW a ha, singleMul, map_mul, map_mul, Units.val_mul, norm_mul, ha, one_mul]
      ring

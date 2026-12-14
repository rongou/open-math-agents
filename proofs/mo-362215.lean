import OMAStatements.S_mo_362215
import Mathlib

namespace LabL
open OMA.S_mo_362215 Polynomial

/-- Numeric part of L-c. -/
theorem num_bound (d : ℕ) (hd : 2 ≤ d) :
    (3 / 2 : ℝ) ^ d ≤ 4 / 9 * (3 * Real.pi / 4) ^ d := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (3 * Real.pi / 4 : ℝ) = (3 / 2) * (Real.pi / 2) := by ring
  rw [h1, mul_pow]
  have h2 : (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ d := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      _ ≤ (Real.pi / 2) ^ d := pow_le_pow_right₀ (by linarith) hd
  have h3 : (0 : ℝ) < (3 / 2) ^ d := by positivity
  nlinarith

/-- L-c: the lower bound for the field discriminant in the form needed. -/
theorem field_bound (K : Type*) [Field K] [NumberField K] (h : 2 ≤ Module.finrank ℚ K) :
    (3 / 2 : ℝ) ^ Module.finrank ℚ K ≤ |(NumberField.discr K : ℝ)| := by
  have h1 := NumberField.abs_discr_ge (K := K) (by omega)
  have h2 := num_bound (Module.finrank ℚ K) h
  have h3 : ((|NumberField.discr K| : ℤ) : ℝ) = |(NumberField.discr K : ℝ)| := by
    push_cast; rfl
  rw [← h3]
  exact h2.trans h1

/-- L-b: the discriminant of an integral power basis is a nonzero square multiple of the
field discriminant. -/
theorem discr_pb (K : Type*) [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, n ≠ 0 ∧ Algebra.discr ℚ pb.basis = (n : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  classical
  let b' := NumberField.integralBasis K
  let e := pb.basis.indexEquiv b'
  let b₁ := pb.basis.reindex e
  have hmat : ∀ i j, IsIntegral ℤ (b'.toMatrix b₁ i j) := by
    intro i j
    rw [Module.Basis.toMatrix_apply]
    have hb : IsIntegral ℤ (b₁ j) := by
      simp only [b₁, Module.Basis.reindex_apply, PowerBasis.coe_basis]
      exact hint.pow _
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := NumberField.RingOfIntegers K)).1 hb
    rw [← hy, NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hdet : IsIntegral ℤ (b'.toMatrix b₁).det := IsIntegral.det hmat
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdet
  have key : Algebra.discr ℚ pb.basis = (b'.toMatrix b₁).det ^ 2 * Algebra.discr ℚ b' := by
    rw [← Algebra.discr_of_matrix_vecMul, Module.Basis.toMatrix_map_vecMul,
      Module.Basis.coe_reindex, Algebra.discr_reindex]
  refine ⟨n, ?_, ?_⟩
  · rintro rfl
    have h0 := Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [key, ← hn] at h0
    simp at h0
  · have hb' : Algebra.discr ℚ b' = (NumberField.discr K : ℚ) := (NumberField.coe_discr K).symm
    rw [key, ← hn, hb']
    simp

/-- Key step of L-a: the norm of the derivative of the minimal polynomial at the generator is
the resultant. -/
theorem norm_eq (K : Type*) [Field K] [NumberField K] (pb : PowerBasis ℚ K) (g : ℤ[X])
    (hg : g.Monic) (hmin : minpoly ℚ pb.gen = g.map (Int.castRingHom ℚ)) :
    Algebra.norm ℚ (aeval pb.gen (derivative (minpoly ℚ pb.gen))) =
      ((g.resultant (derivative g) g.natDegree (g.natDegree - 1) : ℤ) : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  set F : ℂ[X] := g.map (Int.castRingHom ℂ) with hF
  have hFm : F.Monic := hg.map _
  have hroots : (minpoly ℚ pb.gen).aroots ℂ = F.roots := by
    rw [hmin, aroots_def, map_map, hcomp]
  have hsep : (minpoly ℚ pb.gen).Separable :=
    (minpoly.irreducible pb.isIntegral_gen).separable
  have h1 : ∀ σ : K →ₐ[ℚ] ℂ, σ (aeval pb.gen (derivative (minpoly ℚ pb.gen))) =
      eval (σ pb.gen) (derivative F) := by
    intro σ
    rw [← aeval_algHom_apply, hmin, aeval_def, eval₂_eq_eval_map, derivative_map, map_map, hcomp,
      hF, derivative_map]
  simp_rw [h1]
  have h2 : ∏ σ : K →ₐ[ℚ] ℂ, eval (σ pb.gen) (derivative F) =
      (F.roots.map (fun r => eval r (derivative F))).prod := by
    classical
    rw [Fintype.prod_equiv pb.liftEquiv' (fun σ => eval (σ pb.gen) (derivative F))
      (fun x => eval x.1 (derivative F)) (fun σ => by simp only [PowerBasis.liftEquiv'_apply_coe])]
    rw [Finset.prod_mem_multiset _ _ (fun r => eval r (derivative F)) (fun x => rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr, hroots]
    exact nodup_roots hsep.map
  rw [h2]
  have h3 : algebraMap ℚ ℂ ((g.resultant (derivative g) g.natDegree (g.natDegree - 1) : ℤ) : ℚ) =
      F.resultant (derivative F) F.natDegree (g.natDegree - 1) := by
    rw [hF, derivative_map, hg.natDegree_map, resultant_map_map]
    simp
  have hdeg : (derivative F).natDegree ≤ g.natDegree - 1 := by
    rw [← hg.natDegree_map (Int.castRingHom ℂ)]
    exact natDegree_derivative_le F
  rw [h3, resultant_eq_prod_eval F (derivative F) (g.natDegree - 1) hdeg (IsAlgClosed.splits F),
    hFm.leadingCoeff, one_pow, one_mul]

/-- L-a: the discriminant of the power basis is the polynomial discriminant. -/
theorem discr_eq (K : Type*) [Field K] [NumberField K] (pb : PowerBasis ℚ K) (g : ℤ[X])
    (hg : g.Monic) (hdeg : 0 < g.natDegree)
    (hmin : minpoly ℚ pb.gen = g.map (Int.castRingHom ℚ)) :
    Algebra.discr ℚ pb.basis = (g.discr : ℚ) := by
  have hfin : Module.finrank ℚ K = g.natDegree := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hmin, hg.natDegree_map]
  rw [Algebra.discr_powerBasis_eq_norm, norm_eq K pb g hg hmin, hfin,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hg.leadingCoeff]
  push_cast
  rw [mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The bound for a number field with a power basis whose generator has minimal polynomial
the image of `g`. -/
theorem bound_of_field (K : Type*) [Field K] [NumberField K] (pb : PowerBasis ℚ K) (g : ℤ[X])
    (hg : g.Monic) (hdeg : 2 ≤ g.natDegree)
    (hmin : minpoly ℚ pb.gen = g.map (Int.castRingHom ℚ)) :
    (3 / 2 : ℝ) ^ g.natDegree ≤ |(g.discr : ℝ)| := by
  have hfin : Module.finrank ℚ K = g.natDegree := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hmin, hg.natDegree_map]
  have hint : IsIntegral ℤ pb.gen := by
    refine ⟨g, hg, ?_⟩
    have h := minpoly.aeval ℚ pb.gen
    rw [hmin, ← algebraMap_int_eq, aeval_map_algebraMap] at h
    exact h
  obtain ⟨n, hn0, hn⟩ := discr_pb K pb hint
  rw [discr_eq K pb g hg (by omega) hmin] at hn
  have hn' : g.discr = n ^ 2 * NumberField.discr K := by
    exact_mod_cast hn
  have hK := field_bound K (by omega)
  rw [hfin] at hK
  refine hK.trans ?_
  rw [hn']
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ |(n : ℝ) ^ 2| := by
    have h2 : (1 : ℤ) ≤ n ^ 2 := by
      have := Int.one_le_abs hn0
      nlinarith [sq_abs n]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h2
  nlinarith [abs_nonneg ((NumberField.discr K : ℤ) : ℝ)]

theorem irr_bound :
    ∀ g : ℤ[X], g.Monic → Irreducible g → 2 ≤ g.natDegree →
      (3 / 2 : ℝ) ^ g.natDegree ≤ |(g.discr : ℝ)| := by
  intro g hg hirr hdeg
  have hfm : (g.map (Int.castRingHom ℚ)).Monic := hg.map _
  have hfirr : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hg).mp hirr
  have hf0 : g.map (Int.castRingHom ℚ) ≠ 0 := hfm.ne_zero
  have hfact : Fact (Irreducible (g.map (Int.castRingHom ℚ))) := ⟨hfirr⟩
  have hfinite : Module.Finite ℚ (AdjoinRoot (g.map (Int.castRingHom ℚ))) :=
    (AdjoinRoot.powerBasis hf0).finite
  have hchar : CharZero (AdjoinRoot (g.map (Int.castRingHom ℚ))) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have hnf : NumberField (AdjoinRoot (g.map (Int.castRingHom ℚ))) := ⟨⟩
  exact bound_of_field (AdjoinRoot (g.map (Int.castRingHom ℚ))) (AdjoinRoot.powerBasis hf0) g hg
    hdeg (AdjoinRoot.minpoly_powerBasis_gen_of_monic hfm)

end LabL

namespace LabM
open OMA.S_mo_362215 Polynomial

theorem sign_exp (d e : ℕ) :
    (d + e) * (d + e - 1) / 2 = d * (d - 1) / 2 + e * (e - 1) / 2 + d * e := by
  have h1 : d * (d - 1) / 2 * 2 = d * (d - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
  have h2 : e * (e - 1) / 2 * 2 = e * (e - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self e).two_dvd
  have h3 : (d + e) * (d + e - 1) = d * (d - 1) + e * (e - 1) + 2 * (d * e) := by
    rcases d with _ | d
    · simp
    rcases e with _ | e
    · simp
    have h4 : d + 1 + (e + 1) - 1 = d + e + 1 := by omega
    rw [h4, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  omega

theorem one_discr : (1 : ℤ[X]).discr = 1 := by
  simpa using discr_C (1 : ℤ)

theorem res_key (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hd : f.natDegree ≠ 0) (he : g.natDegree ≠ 0) :
    resultant (f * g) (derivative (f * g)) (f.natDegree + g.natDegree)
        (f.natDegree + g.natDegree - 1) =
      (resultant f (derivative f) f.natDegree (f.natDegree - 1) * resultant f g) *
        (((-1) ^ (g.natDegree * f.natDegree) * resultant f g) *
          resultant g (derivative g) g.natDegree (g.natDegree - 1)) := by
  have hdf : (derivative f).natDegree = f.natDegree - 1 := natDegree_derivative f
  have hdg : (derivative g).natDegree = g.natDegree - 1 := natDegree_derivative g
  have hn : (derivative (f * g)).natDegree ≤ f.natDegree + g.natDegree - 1 := by
    have h := natDegree_derivative_le (f * g)
    rwa [hf.natDegree_mul hg] at h
  rw [resultant_mul_left f g (derivative (f * g)) (f.natDegree + g.natDegree - 1) hn]
  congr 1
  · have e1 : f.natDegree + g.natDegree - 1 = (derivative f).natDegree + g.natDegree := by
      rw [hdf]; omega
    rw [derivative_mul,
      resultant_add_mul_right f (derivative f * g) (derivative g) f.natDegree
        (f.natDegree + g.natDegree - 1) (by rw [hdg]; omega) le_rfl,
      e1, resultant_mul_right f (derivative f) g f.natDegree le_rfl, hdf]
  · have e2 : f.natDegree + g.natDegree - 1 = f.natDegree + (derivative g).natDegree := by
      rw [hdg]; omega
    rw [derivative_mul, add_comm (derivative f * g) (f * derivative g),
      mul_comm (derivative f) g,
      resultant_add_mul_right g (f * derivative g) (derivative f) g.natDegree
        (f.natDegree + g.natDegree - 1) (by rw [hdf]; omega) le_rfl,
      e2, resultant_mul_right g f (derivative g) g.natDegree le_rfl, hdg,
      resultant_comm g f g.natDegree f.natDegree]

theorem discr_mul :
    ∀ f g : ℤ[X], f.Monic → g.Monic →
      (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2 := by
  intro f g hf hg
  by_cases hd : f.natDegree = 0
  · have h1 : f = 1 := eq_one_of_monic_natDegree_zero hf hd
    subst h1
    simp [one_discr]
  by_cases he : g.natDegree = 0
  · have h1 : g = 1 := eq_one_of_monic_natDegree_zero hg he
    subst h1
    simp [one_discr]
  have hfg : (f * g).Monic := hf.mul hg
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
  have H := resultant_deriv (f := f * g)
    (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega))
  have Hf := resultant_deriv (f := f)
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have Hg := resultant_deriv (f := g)
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero he))
  rw [hfg.leadingCoeff, mul_one, hdeg, res_key f g hf hg hd he, Hf, Hg, hf.leadingCoeff,
    hg.leadingCoeff, mul_one, mul_one, sign_exp, pow_add, pow_add,
    mul_comm g.natDegree f.natDegree] at H
  have hs : ((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      (-1) ^ (g.natDegree * (g.natDegree - 1) / 2) *
      (-1) ^ (f.natDegree * g.natDegree)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hs
  linear_combination (-1 : ℤ) * H

end LabM

namespace LabN
open OMA.S_mo_362215 Polynomial

theorem one_le_abs_cast (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa using h2

theorem monic_irred_factor (f : ℤ[X]) (hf : f.Monic) (hnu : ¬ IsUnit f) :
    ∃ g h : ℤ[X], g.Monic ∧ h.Monic ∧ Irreducible g ∧ f = g * h := by
  obtain ⟨g, hg, h, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul]
    exact hf
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with h1 | h1
  · have hgm : g.Monic := h1
    exact ⟨g, h, hgm, hgm.of_mul_monic_left hf, hg, rfl⟩
  · have hgm : (-g).Monic := by
      unfold Monic
      rw [leadingCoeff_neg, h1]
      norm_num
    have hassoc : Associated g (-g) := ⟨-1, by simp⟩
    have hirr : Irreducible (-g) := hassoc.irreducible hg
    have e : g * h = (-g) * (-h) := by ring
    refine ⟨-g, -h, hgm, ?_, hirr, e⟩
    rw [e] at hf
    exact hgm.of_mul_monic_left hf

theorem lower_aux
    (hM : ∀ f g : ℤ[X], f.Monic → g.Monic →
          (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2)
    (hL : ∀ g : ℤ[X], g.Monic → Irreducible g → 2 ≤ g.natDegree →
          (3 / 2 : ℝ) ^ g.natDegree ≤ |(g.discr : ℝ)|) :
    ∀ n : ℕ, ∀ f : ℤ[X], f.natDegree = n → f.Monic → f.discr ≠ 0 → (∀ k : ℤ, f.eval k ≠ 0) →
      (3 / 2 : ℝ) ^ f.natDegree ≤ |(f.discr : ℝ)| := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf hd hr
    by_cases h0 : f.natDegree = 0
    · rw [h0, pow_zero]
      exact one_le_abs_cast _ hd
    · have hnu : ¬ IsUnit f := by
        intro hu
        apply h0
        rw [hf.eq_one_of_isUnit hu]
        exact natDegree_one
      obtain ⟨g, h, hgm, hhm, hgi, rfl⟩ := monic_irred_factor f hf hnu
      have hdeg : (g * h).natDegree = g.natDegree + h.natDegree := hgm.natDegree_mul hhm
      have hroot : ∀ k : ℤ, g.eval k ≠ 0 ∧ h.eval k ≠ 0 := by
        intro k
        have hk := hr k
        rw [eval_mul] at hk
        exact mul_ne_zero_iff.mp hk
      have hg0 : g.natDegree ≠ 0 := by
        intro h0'
        have h1 : g = 1 := eq_one_of_monic_natDegree_zero hgm h0'
        exact hgi.not_isUnit (h1 ▸ isUnit_one)
      have hg1 : g.natDegree ≠ 1 := by
        intro h1
        obtain ⟨c, hc⟩ : ∃ c : ℤ, g = X + C c := by
          refine ⟨g.coeff 0, ?_⟩
          have h2 := eq_X_add_C_of_natDegree_le_one (p := g) (le_of_eq h1)
          have h3 : g.coeff 1 = 1 := by
            have h4 := hgm.coeff_natDegree
            rwa [h1] at h4
          rw [h3] at h2
          simpa using h2
        apply (hroot (-c)).1
        rw [hc]
        simp
      have hg2 : 2 ≤ g.natDegree := by omega
      have hMM := hM g h hgm hhm
      rw [hMM] at hd
      have hdh : h.discr ≠ 0 := by
        intro hz
        apply hd
        rw [hz]
        ring
      have hres : g.resultant h ≠ 0 := by
        intro hz
        apply hd
        rw [hz]
        ring
      have ihh := ih h.natDegree (by omega) h rfl hhm hdh (fun k => (hroot k).2)
      have hLg := hL g hgm hgi hg2
      have hr1 := one_le_abs_cast _ hres
      have hr2 : (1 : ℝ) ≤ |((g.resultant h : ℤ) : ℝ)| ^ 2 := one_le_pow₀ hr1
      rw [hdeg, hMM, pow_add]
      push_cast
      rw [abs_mul, abs_mul, abs_pow]
      have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ g.natDegree * (3 / 2 : ℝ) ^ h.natDegree := by positivity
      calc (3 / 2 : ℝ) ^ g.natDegree * (3 / 2 : ℝ) ^ h.natDegree
          = (3 / 2 : ℝ) ^ g.natDegree * (3 / 2 : ℝ) ^ h.natDegree * 1 := by ring
        _ ≤ |(g.discr : ℝ)| * |(h.discr : ℝ)| * |((g.resultant h : ℤ) : ℝ)| ^ 2 := by
            gcongr

theorem lower
    (hM : ∀ f g : ℤ[X], f.Monic → g.Monic →
          (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2)
    (hL : ∀ g : ℤ[X], g.Monic → Irreducible g → 2 ≤ g.natDegree →
          (3 / 2 : ℝ) ^ g.natDegree ≤ |(g.discr : ℝ)|) :
    ∀ f : ℤ[X], f.Monic → f.discr ≠ 0 → (∀ k : ℤ, f.eval k ≠ 0) →
      (3 / 2 : ℝ) ^ f.natDegree ≤ |(f.discr : ℝ)| := by
  intro f hf hd hr
  exact lower_aux hM hL f.natDegree f rfl hf hd hr
end LabN

namespace LabU
open OMA.S_mo_362215 Polynomial

theorem aeval_eq_eval_map (f : ℤ[X]) (z : ℂ) :
    aeval z f = eval z (f.map (Int.castRingHom ℂ)) := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

theorem aeval_deriv_eq (f : ℤ[X]) (z : ℂ) :
    aeval z (derivative f) = eval z (derivative (f.map (Int.castRingHom ℂ))) := by
  rw [aeval_eq_eval_map, derivative_map]

theorem cast_discr_eq (f : ℤ[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    ((f.discr : ℤ) : ℂ) * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) =
      (((f.map (Int.castRingHom ℂ)).roots).map
        (fun r => eval r (derivative (f.map (Int.castRingHom ℂ))))).prod := by
  have hFm : (f.map (Int.castRingHom ℂ)).Monic := hf.map _
  have hdeg : (f.map (Int.castRingHom ℂ)).natDegree = f.natDegree := hf.natDegree_map _
  have h1 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hd)
  have hle : (derivative (f.map (Int.castRingHom ℂ))).natDegree ≤ f.natDegree - 1 := by
    have := natDegree_derivative_le (f.map (Int.castRingHom ℂ))
    rwa [hdeg] at this
  have h2 := resultant_eq_prod_eval (f.map (Int.castRingHom ℂ))
    (derivative (f.map (Int.castRingHom ℂ))) (f.natDegree - 1) hle
    (IsAlgClosed.splits (f.map (Int.castRingHom ℂ)))
  have h3 : resultant (f.map (Int.castRingHom ℂ)) (derivative (f.map (Int.castRingHom ℂ)))
      f.natDegree (f.natDegree - 1) =
      (Int.castRingHom ℂ) (resultant f (derivative f) f.natDegree (f.natDegree - 1)) := by
    rw [derivative_map, resultant_map_map]
  rw [hdeg, hFm.leadingCoeff, one_pow, one_mul, h3, h1, hf.leadingCoeff] at h2
  rw [← h2]
  simp only [mul_one, map_mul, map_pow, map_neg, map_one, eq_intCast]
  ring

theorem norm_multiset_prod_le_pow (s : Multiset ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ‖x‖ ≤ c) : ‖s.prod‖ ≤ c ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (norm_nonneg _) hc

theorem discr_ne_zero :
    ∀ f : ℤ[X], f.Monic → (∀ z : ℂ, aeval z f = 0 → aeval z (derivative f) ≠ 0) → f.discr ≠ 0 := by
  intro f hf h
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · have h1 : f = C 1 := by
      rw [eq_one_of_monic_natDegree_zero hf h0, C_1]
    rw [h1, discr_C]
    exact one_ne_zero
  · intro hd
    have key := cast_discr_eq f hf hpos
    rw [hd, Int.cast_zero, zero_mul] at key
    have hmem := Multiset.prod_eq_zero_iff.mp key.symm
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp hmem
    have hroot : aeval r f = 0 := by
      rw [aeval_eq_eval_map]
      exact (mem_roots'.mp hr).2
    exact h r hroot (by rw [aeval_deriv_eq]; exact hr0)

theorem upper :
    ∀ f : ℤ[X], f.Monic → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ 2) →
      |(f.discr : ℝ)| ≤ (4 : ℝ) ^ (f.natDegree ^ 2) := by
  intro f hf h
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · have h1 : f = C 1 := by
      rw [eq_one_of_monic_natDegree_zero hf h0, C_1]
    rw [h1, discr_C]
    simp
  · have key := cast_discr_eq f hf hpos
    have hFm : (f.map (Int.castRingHom ℂ)).Monic := hf.map _
    have hdeg : (f.map (Int.castRingHom ℂ)).natDegree = f.natDegree := hf.natDegree_map _
    have hsp : (f.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
    have hcard : Multiset.card (f.map (Int.castRingHom ℂ)).roots = f.natDegree := by
      rw [← hsp.natDegree_eq_card_roots, hdeg]
    have hroot : ∀ r ∈ (f.map (Int.castRingHom ℂ)).roots, ‖r‖ ≤ 2 := by
      intro r hr
      apply h r
      rw [aeval_eq_eval_map]
      exact (mem_roots'.mp hr).2
    have hbound : ∀ x ∈ ((f.map (Int.castRingHom ℂ)).roots).map
        (fun r => eval r (derivative (f.map (Int.castRingHom ℂ)))),
        ‖x‖ ≤ (4 : ℝ) ^ (f.natDegree - 1) := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      classical
      rw [hsp.eval_root_derivative hFm hr]
      have hc : Multiset.card (((f.map (Int.castRingHom ℂ)).roots.erase r).map (fun a => r - a))
          = f.natDegree - 1 := by
        rw [Multiset.card_map, Multiset.card_erase_of_mem hr, hcard]
        rfl
      rw [← hc]
      apply norm_multiset_prod_le_pow _ 4 (by norm_num)
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      have h1 := hroot r hr
      have h2 := hroot a (Multiset.mem_of_mem_erase ha)
      calc ‖r - a‖ ≤ ‖r‖ + ‖a‖ := norm_sub_le r a
        _ ≤ 4 := by linarith
    have hprod := norm_multiset_prod_le_pow _ ((4 : ℝ) ^ (f.natDegree - 1)) (by positivity) hbound
    rw [← key, Multiset.card_map, hcard] at hprod
    have hnorm : ‖((f.discr : ℤ) : ℂ) * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2)‖
        = |(f.discr : ℝ)| := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_intCast]
    rw [hnorm, ← pow_mul] at hprod
    refine hprod.trans ?_
    apply pow_le_pow_right₀ (by norm_num)
    have : f.natDegree - 1 ≤ f.natDegree := Nat.sub_le _ _
    calc (f.natDegree - 1) * f.natDegree ≤ f.natDegree * f.natDegree := Nat.mul_le_mul_right _ this
      _ = f.natDegree ^ 2 := (sq f.natDegree).symm

end LabU

namespace LabP
open OMA.S_mo_362215 Polynomial

theorem co_zero : criticalOrbit 0 = 0 := rfl

theorem co_succ (n : ℕ) : criticalOrbit (n + 1) = criticalOrbit n ^ 2 + X := rfl

theorem av_zero (z : ℂ) : aeval z (criticalOrbit 0) = 0 := by
  rw [co_zero, map_zero]

theorem av_succ (z : ℂ) (n : ℕ) :
    aeval z (criticalOrbit (n + 1)) = aeval z (criticalOrbit n) ^ 2 + z := by
  rw [co_succ, map_add, map_pow, aeval_X]

theorem ev_zero (k : ℤ) : (criticalOrbit 0).eval k = 0 := by
  rw [co_zero, eval_zero]

theorem ev_succ (k : ℤ) (n : ℕ) :
    (criticalOrbit (n + 1)).eval k = (criticalOrbit n).eval k ^ 2 + k := by
  rw [co_succ, eval_add, eval_pow, eval_X]

theorem dv_zero (z : ℂ) : aeval z (derivative (criticalOrbit 0)) = 0 := by
  rw [co_zero, derivative_zero, map_zero]

theorem dv_succ (z : ℂ) (n : ℕ) :
    aeval z (derivative (criticalOrbit (n + 1))) =
      2 * (aeval z (criticalOrbit n) * aeval z (derivative (criticalOrbit n))) + 1 := by
  rw [co_succ, derivative_add, derivative_sq, derivative_X]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

theorem monic_natDegree (n : ℕ) :
    (criticalOrbit (n + 1)).Monic ∧ (criticalOrbit (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero =>
    have h : criticalOrbit (0 + 1) = X := by
      rw [co_succ, co_zero]; simp
    rw [h]
    exact ⟨monic_X, by simp⟩
  | succ k ih =>
    obtain ⟨hm, hd⟩ := ih
    have hm2 : (criticalOrbit (k + 1) ^ 2).Monic := hm.pow 2
    have hd2 : (criticalOrbit (k + 1) ^ 2).natDegree = 2 ^ (k + 1) := by
      rw [hm.natDegree_pow, hd]; ring
    have hlt : (X : ℤ[X]).natDegree < (criticalOrbit (k + 1) ^ 2).natDegree := by
      rw [natDegree_X, hd2]
      exact Nat.one_lt_two_pow (Nat.succ_ne_zero k)
    have hlt' : (X : ℤ[X]).degree < (criticalOrbit (k + 1) ^ 2).degree :=
      degree_lt_degree hlt
    rw [co_succ]
    exact ⟨hm2.add_of_left hlt', by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd2]⟩

theorem monic :
    ∀ n : ℕ, 0 < n → (criticalOrbit n).Monic := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (monic_natDegree m).1

theorem natDegree :
    ∀ n : ℕ, 0 < n → (criticalOrbit n).natDegree = 2 ^ (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact (monic_natDegree m).2

theorem shift (z : ℂ) (d : ℕ) (h : aeval z (criticalOrbit d) = 0) (k : ℕ) :
    aeval z (criticalOrbit (d + k)) = aeval z (criticalOrbit k) := by
  induction k with
  | zero => rw [Nat.add_zero, h, av_zero]
  | succ k ih => rw [← Nat.add_assoc, av_succ, av_succ, ih]

theorem mul :
    ∀ (d k : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit (d * k)) = 0 := by
  intro d k z h
  induction k with
  | zero => rw [Nat.mul_zero]; exact av_zero z
  | succ k ih =>
    rw [show d * (k + 1) = d + d * k by ring, shift z d h, ih]

theorem gcd :
    ∀ (d e : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit e) = 0 →
      aeval z (criticalOrbit (Nat.gcd d e)) = 0 := by
  intro d e z
  induction d, e using Nat.gcd.induction with
  | H0 n =>
    intro _ h
    rw [Nat.gcd_zero_left]
    exact h
  | H1 m n hm ih =>
    intro h1 h2
    have h3 : aeval z (criticalOrbit (m * (n / m))) = 0 := mul m (n / m) z h1
    have h4 := shift z (m * (n / m)) h3 (n % m)
    rw [Nat.div_add_mod] at h4
    have key : aeval z (criticalOrbit (n % m)) = 0 := by
      rw [← h4]; exact h2
    rw [Nat.gcd_rec]
    exact ih key h1

theorem bound_aux (z : ℂ) (hz : 2 < ‖z‖) (k : ℕ) :
    ‖z‖ ≤ ‖aeval z (criticalOrbit (k + 1))‖ := by
  induction k with
  | zero =>
    rw [av_succ, av_zero]; simp
  | succ k ih =>
    rw [av_succ]
    have h1 : ‖aeval z (criticalOrbit (k + 1))‖ ^ 2 ≤
        ‖aeval z (criticalOrbit (k + 1)) ^ 2 + z‖ + ‖z‖ := by
      calc ‖aeval z (criticalOrbit (k + 1))‖ ^ 2
          = ‖(aeval z (criticalOrbit (k + 1)) ^ 2 + z) - z‖ := by
            rw [add_sub_cancel_right, norm_pow]
        _ ≤ ‖aeval z (criticalOrbit (k + 1)) ^ 2 + z‖ + ‖z‖ := norm_sub_le _ _
    nlinarith [mul_self_le_mul_self (norm_nonneg z) ih,
      mul_pos (show (0 : ℝ) < ‖z‖ by linarith) (show (0 : ℝ) < ‖z‖ - 2 by linarith)]

theorem bound :
    ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 → ‖z‖ ≤ 2 := by
  intro n z hn h
  by_contra hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := bound_aux z (not_le.mp hc) m
  rw [h, norm_zero] at h2
  linarith

theorem ev_two (k : ℤ) : (criticalOrbit 2).eval k = k ^ 2 + k := by
  show (criticalOrbit (0 + 1 + 1)).eval k = k ^ 2 + k
  rw [ev_succ, ev_succ, ev_zero]; ring

theorem int_pos (k : ℤ) (hk : 0 < k) (n : ℕ) : 0 < (criticalOrbit (n + 1)).eval k := by
  rw [ev_succ]
  have h := sq_nonneg ((criticalOrbit n).eval k)
  linarith

theorem int_neg (k : ℤ) (hk : k ≤ -2) (n : ℕ) : -k ≤ (criticalOrbit (n + 2)).eval k := by
  induction n with
  | zero =>
    show -k ≤ (criticalOrbit 2).eval k
    rw [ev_two]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ -k by linarith) (show (0 : ℤ) ≤ -k - 2 by linarith)]
  | succ n ih =>
    show -k ≤ (criticalOrbit (n + 2 + 1)).eval k
    rw [ev_succ]
    nlinarith [mul_self_le_mul_self (show (0 : ℤ) ≤ -k by linarith) ih,
      mul_nonneg (show (0 : ℤ) ≤ -k by linarith) (show (0 : ℤ) ≤ -k - 2 by linarith)]

theorem int_roots :
    ∀ (n : ℕ) (k : ℤ), 0 < n → (criticalOrbit n).eval k = 0 → k = 0 ∨ k = -1 := by
  intro n k hn h
  by_contra hc
  have h0 : k ≠ 0 := fun e => hc (Or.inl e)
  have h1 : k ≠ -1 := fun e => hc (Or.inr e)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases lt_or_gt_of_ne h0 with hk | hk
  · have hk2 : k ≤ -2 := by omega
    rcases m with _ | m
    · have h' : (criticalOrbit (0 + 1)).eval k = k := by
        rw [ev_succ, ev_zero]; ring
      rw [h'] at h
      exact h0 h
    · have h' : -k ≤ (criticalOrbit (m + 1 + 1)).eval k := int_neg k hk2 m
      rw [h] at h'
      omega
  · have h' := int_pos k hk m
    rw [h] at h'
    exact lt_irrefl _ h'

theorem int_both (z : ℂ) (hz : IsIntegral ℤ z) (k : ℕ) :
    IsIntegral ℤ (aeval z (criticalOrbit k)) ∧
      IsIntegral ℤ (aeval z (derivative (criticalOrbit k))) := by
  induction k with
  | zero =>
    rw [av_zero, dv_zero]
    exact ⟨isIntegral_zero, isIntegral_zero⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [av_succ, dv_succ]
    have h3 : IsIntegral ℤ (2 : ℂ) := by
      rw [← one_add_one_eq_two]
      exact isIntegral_one.add isIntegral_one
    exact ⟨(h1.pow 2).add hz, (h3.mul (h1.mul h2)).add isIntegral_one⟩

theorem half_not_integral : ¬ IsIntegral ℤ (-(1 : ℂ) / 2) := by
  intro h
  have h1 : (-(1 : ℂ) / 2) = algebraMap ℚ ℂ (-1 / 2) := by
    simp
  rw [h1] at h
  have h2 : IsIntegral ℤ (-1 / 2 : ℚ) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  rw [eq_intCast] at hy
  have h3 : (2 : ℚ) * (y : ℚ) = -1 := by
    rw [hy]; norm_num
  have h4 : (2 : ℤ) * y = -1 := by exact_mod_cast h3
  omega

theorem simple :
    ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 →
      aeval z (derivative (criticalOrbit n)) ≠ 0 := by
  intro n z hn h hd
  have hz : IsIntegral ℤ z := ⟨criticalOrbit n, monic n hn, h⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [dv_succ] at hd
  obtain ⟨h1, h2⟩ := int_both z hz m
  have hw : aeval z (criticalOrbit m) * aeval z (derivative (criticalOrbit m)) =
      -(1 : ℂ) / 2 := by
    linear_combination hd / 2
  have h3 := h1.mul h2
  rw [hw] at h3
  exact half_not_integral h3

end LabP

namespace LabQ
open OMA.S_mo_362215 Polynomial

/-- The sequence, by strong recursion: the n-th critical orbit polynomial divided by the
product of the earlier terms over the proper divisors of n. -/
noncomputable def gl (n : ℕ) : ℤ[X] :=
  if _h : n = 0 then 1
  else criticalOrbit n /ₘ ∏ d ∈ n.properDivisors.attach, gl d.1
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.2).2

/-- The product of the earlier terms over the proper divisors. -/
noncomputable def Qp (n : ℕ) : ℤ[X] := ∏ d ∈ n.properDivisors, gl d

theorem gl_zero : gl 0 = 1 := by
  rw [gl, dif_pos rfl]

theorem gl_eq (n : ℕ) (hn : n ≠ 0) : gl n = criticalOrbit n /ₘ Qp n := by
  rw [gl, dif_neg hn, Qp, Finset.prod_attach _ gl]

theorem Qp_mul_gl (n : ℕ) (hn : n ≠ 0) : Qp n * gl n = ∏ d ∈ n.divisors, gl d := by
  rw [← Nat.insert_self_properDivisors hn, Finset.prod_insert Nat.self_notMem_properDivisors]
  exact mul_comm _ _

theorem co_zero : criticalOrbit 0 = 0 := rfl

theorem co_succ (n : ℕ) : criticalOrbit (n + 1) = criticalOrbit n ^ 2 + X := rfl

theorem co_one : criticalOrbit 1 = X := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, co_succ, co_zero]
  simp

theorem co_two : criticalOrbit 2 = X * (X + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, co_succ, co_one]
  ring

theorem co_sub_dvd (d k : ℕ) : criticalOrbit d ∣ criticalOrbit (k + d) - criticalOrbit k := by
  induction k with
  | zero => simp [co_zero]
  | succ k ih =>
    have h : criticalOrbit (k + 1 + d) - criticalOrbit (k + 1)
        = (criticalOrbit (k + d) - criticalOrbit k) * (criticalOrbit (k + d) + criticalOrbit k) := by
      rw [show k + 1 + d = (k + d) + 1 by omega, co_succ, co_succ]
      ring
    rw [h]
    exact Dvd.dvd.mul_right ih _

theorem co_dvd_mul (d j : ℕ) : criticalOrbit d ∣ criticalOrbit (d * j) := by
  induction j with
  | zero => simp [co_zero]
  | succ j ih =>
    have h := dvd_add (co_sub_dvd d (d * j)) ih
    rw [sub_add_cancel] at h
    rw [Nat.mul_succ]
    exact h

theorem co_dvd_of_dvd {d n : ℕ} (h : d ∣ n) : criticalOrbit d ∣ criticalOrbit n := by
  obtain ⟨j, rfl⟩ := h
  exact co_dvd_mul d j

theorem deriv_root_of_mul_dvd {a b f : ℤ[X]} {z : ℂ} (h : a * b ∣ f)
    (ha : aeval z a = 0) (hb : aeval z b = 0) : aeval z (derivative f) = 0 := by
  obtain ⟨c, rfl⟩ := h
  simp [derivative_mul, ha, hb]

theorem deriv_root_of_dvd {a f : ℤ[X]} {z : ℂ} (h : a ∣ f)
    (ha : aeval z a = 0) (ha' : aeval z (derivative a) = 0) : aeval z (derivative f) = 0 := by
  obtain ⟨c, rfl⟩ := h
  simp [derivative_mul, ha, ha']

theorem aeval_map_int (a : ℂ) (f : ℤ[X]) :
    aeval a (f.map (Int.castRingHom ℂ)) = aeval a f := by
  rw [aeval_def, aeval_def, eval₂_map]
  exact congrArg (fun g => eval₂ g a f) (RingHom.ext_int _ _)

theorem no_common_aux
    (hP3 : ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 →
          aeval z (derivative (criticalOrbit n)) ≠ 0)
    (hP4 : ∀ (d e : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit e) = 0 →
          aeval z (criticalOrbit (Nat.gcd d e)) = 0)
    (G : ℕ → ℤ[X]) (N : ℕ)
    (hS : ∀ k : ℕ, 0 < k → k < N → ∏ j ∈ k.divisors, G j = criticalOrbit k)
    {d e : ℕ} (hd : 0 < d) (hdN : d < N) (he : 0 < e) (heN : e < N) (hg : Nat.gcd d e ≠ d)
    {z : ℂ} (hzd : aeval z (G d) = 0) (hze : aeval z (G e) = 0) : False := by
  have hGd : G d ∣ criticalOrbit d := by
    rw [← hS d hd hdN]
    exact Finset.dvd_prod_of_mem G (Nat.mem_divisors_self d hd.ne')
  have hGe : G e ∣ criticalOrbit e := by
    rw [← hS e he heN]
    exact Finset.dvd_prod_of_mem G (Nat.mem_divisors_self e he.ne')
  have hPd : aeval z (criticalOrbit d) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hGd hzd
  have hPe : aeval z (criticalOrbit e) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hGe hze
  have hPg := hP4 d e z hPd hPe
  have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
  have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hgle : Nat.gcd d e ≤ d := Nat.le_of_dvd hd hgd
  have hglt : Nat.gcd d e < d := lt_of_le_of_ne hgle hg
  rw [← hS _ hgpos (lt_trans hglt hdN), map_prod, Finset.prod_eq_zero_iff] at hPg
  obtain ⟨k, hk, hzk⟩ := hPg
  have hkg : k ∣ Nat.gcd d e := Nat.dvd_of_mem_divisors hk
  have hkle : k ≤ Nat.gcd d e := Nat.le_of_dvd hgpos hkg
  have hkd : k ≠ d := by omega
  have hkmem : k ∈ d.divisors := Nat.mem_divisors.mpr ⟨hkg.trans hgd, hd.ne'⟩
  have hsub : ({k, d} : Finset ℕ) ⊆ d.divisors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hkmem
    · exact Nat.mem_divisors_self _ hd.ne'
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ G hsub
  rw [Finset.prod_pair hkd, hS d hd hdN] at hdvd
  exact hP3 d z hd hPd (deriv_root_of_mul_dvd hdvd hzk hzd)

theorem no_common
    (hP3 : ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 →
          aeval z (derivative (criticalOrbit n)) ≠ 0)
    (hP4 : ∀ (d e : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit e) = 0 →
          aeval z (criticalOrbit (Nat.gcd d e)) = 0)
    (G : ℕ → ℤ[X]) (N : ℕ)
    (hS : ∀ k : ℕ, 0 < k → k < N → ∏ j ∈ k.divisors, G j = criticalOrbit k)
    {d e : ℕ} (hd : 0 < d) (hdN : d < N) (he : 0 < e) (heN : e < N) (hne : d ≠ e)
    {z : ℂ} (hzd : aeval z (G d) = 0) (hze : aeval z (G e) = 0) : False := by
  by_cases hg : Nat.gcd d e = d
  · have hg' : Nat.gcd e d ≠ e := by
      intro h
      rw [Nat.gcd_comm] at h
      exact hne (hg.symm.trans h)
    exact no_common_aux hP3 hP4 G N hS he heN hd hdN hg' hze hzd
  · exact no_common_aux hP3 hP4 G N hS hd hdN he heN hg hzd hze

theorem gl_spec
    (hP1 : ∀ n : ℕ, 0 < n → (criticalOrbit n).Monic)
    (hP3 : ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 →
          aeval z (derivative (criticalOrbit n)) ≠ 0)
    (hP4 : ∀ (d e : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit e) = 0 →
          aeval z (criticalOrbit (Nat.gcd d e)) = 0) :
    ∀ n : ℕ, 0 < n → (gl n).Monic ∧ ∏ d ∈ n.divisors, gl d = criticalOrbit n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hmon : ∀ d ∈ n.properDivisors, (gl d).Monic := fun d hd =>
      (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).1
    have hQmon : (Qp n).Monic := monic_prod_of_monic _ _ hmon
    have hS : ∀ k : ℕ, 0 < k → k < n → ∏ j ∈ k.divisors, gl j = criticalOrbit k :=
      fun k hk hkn => (ih k hkn hk).2
    have hdvdC : (Qp n).map (Int.castRingHom ℂ) ∣ (criticalOrbit n).map (Int.castRingHom ℂ) := by
      rw [Qp, Polynomial.map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro d hd e he hde
        have hd' := Nat.mem_properDivisors.mp (Finset.mem_coe.mp hd)
        have he' := Nat.mem_properDivisors.mp (Finset.mem_coe.mp he)
        show IsCoprime ((gl d).map (Int.castRingHom ℂ)) ((gl e).map (Int.castRingHom ℂ))
        rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
        intro a
        rw [aeval_map_int, aeval_map_int]
        by_cases h1 : aeval a (gl d) = 0
        · right
          intro h2
          exact no_common hP3 hP4 gl n hS (Nat.pos_of_dvd_of_pos hd'.1 hn) hd'.2
            (Nat.pos_of_dvd_of_pos he'.1 hn) he'.2 hde h1 h2
        · left
          exact h1
      · intro d hd
        have hd' := Nat.mem_properDivisors.mp hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hn
        have h1 : gl d ∣ criticalOrbit d := by
          rw [← hS d hdpos hd'.2]
          exact Finset.dvd_prod_of_mem gl (Nat.mem_divisors_self d hdpos.ne')
        exact Polynomial.map_dvd _ (h1.trans (co_dvd_of_dvd hd'.1))
    have hdvd : Qp n ∣ criticalOrbit n :=
      (Polynomial.map_dvd_map (Int.castRingHom ℂ) (RingHom.injective_int _) hQmon).mp hdvdC
    have hmul : Qp n * gl n = criticalOrbit n := by
      have h1 := modByMonic_add_div (criticalOrbit n) (Qp n)
      rw [(modByMonic_eq_zero_iff_dvd hQmon).mpr hdvd, zero_add] at h1
      rw [gl_eq n hn.ne']
      exact h1
    refine ⟨hQmon.of_mul_monic_left (by rw [hmul]; exact hP1 n hn), ?_⟩
    rw [← Qp_mul_gl n hn.ne']
    exact hmul

theorem sum_pow_range (m : ℕ) : ∑ d ∈ Finset.range (m + 1), 2 ^ (d - 1) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    ring

theorem degQ_le
    (hmon : ∀ d : ℕ, 0 < d → (gl d).Monic)
    (hup : ∀ d : ℕ, 0 < d → (gl d).natDegree ≤ 2 ^ (d - 1)) (n : ℕ) (hn : 3 ≤ n) :
    (Qp n).natDegree ≤ 2 ^ (n - 2) := by
  rw [Qp, natDegree_prod_of_monic _ _ (fun d hd => hmon d (Nat.pos_of_mem_properDivisors hd))]
  calc ∑ d ∈ n.properDivisors, (gl d).natDegree
      ≤ ∑ d ∈ n.properDivisors, 2 ^ (d - 1) :=
        Finset.sum_le_sum (fun d hd => hup d (Nat.pos_of_mem_properDivisors hd))
    _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), 2 ^ (d - 1) := by
        apply Finset.sum_le_sum_of_subset
        intro d hd
        have hd' := Nat.mem_properDivisors.mp hd
        rw [Finset.mem_range]
        have h2 : d * 2 ≤ n := by
          obtain ⟨c, hc⟩ := hd'.1
          have hc2 : 2 ≤ c := by
            by_contra hlt
            have h01 : c = 0 ∨ c = 1 := by omega
            rcases h01 with rfl | rfl
            · rw [Nat.mul_zero] at hc
              omega
            · rw [Nat.mul_one] at hc
              omega
          calc d * 2 ≤ d * c := Nat.mul_le_mul_left d hc2
            _ = n := hc.symm
        omega
    _ = 2 ^ (n / 2) := sum_pow_range _
    _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem exists_gleason
    (hP1 : ∀ n : ℕ, 0 < n → (criticalOrbit n).Monic)
    (hP2 : ∀ n : ℕ, 0 < n → (criticalOrbit n).natDegree = 2 ^ (n - 1))
    (hP3 : ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 →
          aeval z (derivative (criticalOrbit n)) ≠ 0)
    (hP4 : ∀ (d e : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit e) = 0 →
          aeval z (criticalOrbit (Nat.gcd d e)) = 0)
    (hP5 : ∀ (d k : ℕ) (z : ℂ), aeval z (criticalOrbit d) = 0 → aeval z (criticalOrbit (d * k)) = 0)
    (hP6 : ∀ (n : ℕ) (k : ℤ), 0 < n → (criticalOrbit n).eval k = 0 → k = 0 ∨ k = -1) :
    ∃ G : ℕ → ℤ[X], IsGleasonSequence G ∧
      (∀ n : ℕ, 0 < n → G n ∣ criticalOrbit n) ∧
      (∀ n : ℕ, 0 < n → ∀ z : ℂ, aeval z (G n) = 0 → aeval z (derivative (G n)) ≠ 0) ∧
      (∀ n : ℕ, 3 ≤ n → ∀ k : ℤ, (G n).eval k ≠ 0) ∧
      (∀ n : ℕ, 3 ≤ n → 2 ^ (n - 2) ≤ (G n).natDegree) ∧
      (∀ n : ℕ, 0 < n → (G n).natDegree ≤ 2 ^ (n - 1)) := by
  have _hP5 := hP5
  have hspec := gl_spec hP1 hP3 hP4
  have hmon : ∀ d : ℕ, 0 < d → (gl d).Monic := fun d hd => (hspec d hd).1
  have hdvd : ∀ n : ℕ, 0 < n → gl n ∣ criticalOrbit n := by
    intro n hn
    rw [← (hspec n hn).2]
    exact Finset.dvd_prod_of_mem gl (Nat.mem_divisors_self n hn.ne')
  have hnc : ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ z : ℂ,
      aeval z (gl d) = 0 → aeval z (gl e) = 0 → False := by
    intro d e hd he hne z hzd hze
    exact no_common hP3 hP4 gl (d + e + 1) (fun k hk _ => (hspec k hk).2) hd (by omega) he
      (by omega) hne hzd hze
  have h1 : gl 1 = X := by
    have h := (hspec 1 Nat.one_pos).2
    rw [Nat.divisors_one, Finset.prod_singleton, co_one] at h
    exact h
  have h2 : gl 2 = X + 1 := by
    have h := (hspec 2 (by norm_num)).2
    rw [Nat.prime_two.divisors, Finset.prod_pair (by norm_num), h1, co_two] at h
    exact mul_left_cancel₀ X_ne_zero h
  have hup : ∀ n : ℕ, 0 < n → (gl n).natDegree ≤ 2 ^ (n - 1) := by
    intro n hn
    rw [← hP2 n hn]
    exact natDegree_le_of_dvd (hdvd n hn) (hP1 n hn).ne_zero
  refine ⟨gl, ⟨gl_zero, fun n hn => hspec n hn⟩, hdvd, ?_, ?_, ?_, hup⟩
  · intro n hn z hz hz'
    exact hP3 n z hn (aeval_eq_zero_of_dvd_aeval_eq_zero (hdvd n hn) hz)
      (deriv_root_of_dvd (hdvd n hn) hz hz')
  · intro n hn k hk
    have hn0 : 0 < n := by omega
    have hPk : (criticalOrbit n).eval k = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd n hn0) hk
    have hzk : aeval ((k : ℤ) : ℂ) (gl n) = 0 := by
      have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) k (gl n)
      rw [hk] at h
      simpa using h
    rcases hP6 n k hn0 hPk with rfl | rfl
    · refine hnc 1 n Nat.one_pos hn0 (by omega) ((0 : ℤ) : ℂ) ?_ hzk
      rw [h1]
      simp
    · refine hnc 2 n (by norm_num) hn0 (by omega) ((-1 : ℤ) : ℂ) ?_ hzk
      rw [h2]
      simp
  · intro n hn
    have hn0 : 0 < n := by omega
    have hmul : Qp n * gl n = criticalOrbit n := by
      rw [Qp_mul_gl n hn0.ne']
      exact (hspec n hn0).2
    have hQmon : (Qp n).Monic :=
      monic_prod_of_monic _ _ (fun d hd => hmon d (Nat.pos_of_mem_properDivisors hd))
    have hdeg : (criticalOrbit n).natDegree = (Qp n).natDegree + (gl n).natDegree := by
      rw [← hmul]
      exact hQmon.natDegree_mul (hmon n hn0)
    have hQ := degQ_le hmon hup n hn
    have hP := hP2 n hn0
    have hpow : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [show m + 3 - 1 = (m + 1) + 1 by omega, show m + 3 - 2 = m + 1 by omega, pow_succ]
      ring
    omega

end LabQ

namespace LabA
open OMA.S_mo_362215 Polynomial

theorem two_pow_div_sq_atTop :
    Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (2 : ℝ) ^ n) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (pow_pos hn' 2) (pow_pos (by norm_num) n)
  have h2 := h1.inv_tendsto_nhdsGT_zero
  refine h2.congr ?_
  intro n
  show ((n : ℝ) ^ 2 / (2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n / (n : ℝ) ^ 2
  exact inv_div _ _

theorem two_pow_split (n : ℕ) (hn : 3 ≤ n) : (2 : ℝ) ^ n = 4 * 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem four_pow_split (n : ℕ) (hn : 3 ≤ n) :
    (4 : ℝ) ^ n = 4 * ((2 : ℝ) ^ (n - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [pow_succ, h]
  ring

theorem final
    (hQ : ∃ G : ℕ → ℤ[X], IsGleasonSequence G ∧
          (∀ n : ℕ, 0 < n → G n ∣ criticalOrbit n) ∧
          (∀ n : ℕ, 0 < n → ∀ z : ℂ, aeval z (G n) = 0 → aeval z (derivative (G n)) ≠ 0) ∧
          (∀ n : ℕ, 3 ≤ n → ∀ k : ℤ, (G n).eval k ≠ 0) ∧
          (∀ n : ℕ, 3 ≤ n → 2 ^ (n - 2) ≤ (G n).natDegree) ∧
          (∀ n : ℕ, 0 < n → (G n).natDegree ≤ 2 ^ (n - 1)))
    (hU1 : ∀ f : ℤ[X], f.Monic → (∀ z : ℂ, aeval z f = 0 → aeval z (derivative f) ≠ 0) → f.discr ≠ 0)
    (hU2 : ∀ f : ℤ[X], f.Monic → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ 2) →
          |(f.discr : ℝ)| ≤ (4 : ℝ) ^ (f.natDegree ^ 2))
    (hN : ∀ f : ℤ[X], f.Monic → f.discr ≠ 0 → (∀ k : ℤ, f.eval k ≠ 0) →
          (3 / 2 : ℝ) ^ f.natDegree ≤ |(f.discr : ℝ)|)
    (hB : ∀ (n : ℕ) (z : ℂ), 0 < n → aeval z (criticalOrbit n) = 0 → ‖z‖ ≤ 2) :
    type_of% @OMA.S_mo_362215.main := by
  obtain ⟨G, hG, hdvd, hsimple, hint, hdeg_lo, hdeg_hi⟩ := hQ
  have hmonic : ∀ n : ℕ, 0 < n → (G n).Monic := fun n hn => (hG.2 n hn).1
  have hdisc : ∀ n : ℕ, 0 < n → (G n).discr ≠ 0 := fun n hn =>
    hU1 (G n) (hmonic n hn) (hsimple n hn)
  have habs : ∀ n : ℕ, 0 < n → (1 : ℝ) ≤ |((G n).discr : ℝ)| := by
    intro n hn
    exact_mod_cast Int.one_le_abs (hdisc n hn)
  have hnonneg : ∀ n : ℕ, 0 < n → 0 ≤ logDiscriminant (G n) := fun n hn =>
    Real.log_nonneg (habs n hn)
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlower : ∀ n : ℕ, 3 ≤ n →
      Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n ≤ logDiscriminant (G n) := by
    intro n hn
    have hn0 : 0 < n := by omega
    have h1 := hN (G n) (hmonic n hn0) (hdisc n hn0) (hint n hn)
    have h2 : Real.log ((3 / 2 : ℝ) ^ (G n).natDegree) ≤ Real.log |((G n).discr : ℝ)| :=
      Real.log_le_log (pow_pos (by norm_num) _) h1
    rw [Real.log_pow] at h2
    have h3 : (2 : ℝ) ^ (n - 2) ≤ ((G n).natDegree : ℝ) := by exact_mod_cast hdeg_lo n hn
    have h5 := mul_le_mul_of_nonneg_right h3 hlog32.le
    unfold logDiscriminant
    rw [two_pow_split n hn]
    linarith
  have hupper : ∀ n : ℕ, 3 ≤ n →
      logDiscriminant (G n) ≤ Real.log (4 : ℝ) / 4 * (4 : ℝ) ^ n := by
    intro n hn
    have hn0 : 0 < n := by omega
    have hroots : ∀ z : ℂ, aeval z (G n) = 0 → ‖z‖ ≤ 2 := fun z hz =>
      hB n z hn0 (aeval_eq_zero_of_dvd_aeval_eq_zero (hdvd n hn0) hz)
    have h1 := hU2 (G n) (hmonic n hn0) hroots
    have hpos : (0 : ℝ) < |((G n).discr : ℝ)| := lt_of_lt_of_le one_pos (habs n hn0)
    have h2 : Real.log |((G n).discr : ℝ)| ≤ Real.log ((4 : ℝ) ^ ((G n).natDegree ^ 2)) :=
      Real.log_le_log hpos h1
    rw [Real.log_pow] at h2
    push_cast at h2
    have hd : ((G n).natDegree : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hdeg_hi n hn0
    have hd0 : (0 : ℝ) ≤ ((G n).natDegree : ℝ) := Nat.cast_nonneg _
    have hsq : ((G n).natDegree : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (n - 1)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    have h5 := mul_le_mul_of_nonneg_right hsq hlog4.le
    unfold logDiscriminant
    rw [four_pow_split n hn]
    linarith
  refine ⟨G, hG, hdisc, ⟨Real.log (3 / 2 : ℝ) / 4, Real.log (4 : ℝ) / 4,
    div_pos hlog32 (by norm_num), div_pos hlog4 (by norm_num),
    fun n hn => ⟨hlower n hn, hupper n hn⟩⟩, ?_⟩
  have hlim : Filter.Tendsto
      (fun n : ℕ => Real.log (3 / 2 : ℝ) / 4 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2))
      Filter.atTop Filter.atTop :=
    two_pow_div_sq_atTop.const_mul_atTop (div_pos hlog32 (by norm_num))
  refine Filter.tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log (n : ℝ) ≤ n := by
    have h := Real.log_le_sub_one_of_pos hnpos
    linarith
  have hsum : logDiscriminant (G n) ≤ ∑ d ∈ n.divisors, logDiscriminant (G d) :=
    Finset.single_le_sum (f := fun d => logDiscriminant (G d))
      (fun d hd => hnonneg d (Nat.pos_of_mem_divisors hd)) (Nat.mem_divisors_self n (by omega))
  have hS : Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n ≤ ∑ d ∈ n.divisors, logDiscriminant (G d) :=
    le_trans (hlower n hn) hsum
  have hc : 0 ≤ Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n :=
    mul_nonneg (div_pos hlog32 (by norm_num)).le (pow_pos (by norm_num) n).le
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  have key : Real.log (3 / 2 : ℝ) / 4 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) * ((n : ℝ) * Real.log n)
      = (Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n) * (Real.log n / n) := by
    field_simp
  have hle1 : Real.log (n : ℝ) / n ≤ 1 := by
    rw [div_le_one hnpos]
    exact hlogle
  unfold averagedLogDiscriminant
  rw [div_div, le_div_iff₀ (mul_pos hnpos hlogpos), key]
  calc (Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n) * (Real.log n / n)
      ≤ (Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n) * 1 := mul_le_mul_of_nonneg_left hle1 hc
    _ = Real.log (3 / 2 : ℝ) / 4 * (2 : ℝ) ^ n := mul_one _
    _ ≤ ∑ d ∈ n.divisors, logDiscriminant (G d) := hS

end LabA

namespace LabA

/-- The statement: the sequence from the recursion, the discriminant bounds and the growth
estimate put together. -/
theorem result : type_of% @OMA.S_mo_362215.main :=
  LabA.final
    (LabQ.exists_gleason LabP.monic LabP.natDegree LabP.simple LabP.gcd LabP.mul LabP.int_roots)
    LabU.discr_ne_zero LabU.upper (LabN.lower LabM.discr_mul LabL.irr_bound) LabP.bound

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_362215.main := LabA.result

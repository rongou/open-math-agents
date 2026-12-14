import OMAStatements.S_mo_164223

/-
Crux. Strong multiplicity one.
For all k : ℤ, N M C B : ℕ with N ≠ 0, M ≠ 0, C ≠ 0, B ≠ 0,
χ : DirichletCharacter ℂ C, hCN : C ∣ N, hCM : C ∣ M,
f : CuspFormWithCharacter k N (χ.changeLevel hCN) and
g : CuspFormWithCharacter k M (χ.changeLevel hCM),
if IsNewform f, IsNewform g, N ∣ B, M ∣ B and
∀ p : ℕ, p.Prime → ¬ p ∣ B → fourierCoeff f.val p = fourierCoeff g.val p,
then N = M ∧ (f.val : ℍ → ℂ) = (g.val : ℍ → ℂ).

The proof of strong_multiplicity erases the coefficients at multiples of
each prime of B and then restores them one prime at a time. At each step
the forms lie in spans of translates with scale coprime to that prime.
Hecke adjointness supplies the hypothesis on primes when the pairing is nonzero.
-/

namespace OMA.S_mo_164223

open CongruenceSubgroup MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm ComplexConjugate

private theorem one_mem_gamma1_periods (N : ℕ) :
    (1 : ℝ) ∈ (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [← strictWidthInfty_Gamma1 N]
  exact Subgroup.strictWidthInfty_mem_strictPeriods _

private theorem coeff_eq_zero_at_zero {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) : fourierCoeff f.val 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f.val zero_lt_one (one_mem_gamma1_periods N)

private theorem heckeCoeff_right_one {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N)
    (t : ℕ) (f : ℍ → ℂ) : heckeCoeff k χ t 1 f = fourierCoeff f t := by
  simp [heckeCoeff]

private theorem newform_eigenvalue {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N χ} (hf : IsNewform f) (t r : ℕ+) :
    heckeCoeff k χ t r f.val = fourierCoeff f.val t * fourierCoeff f.val r := by
  obtain ⟨v, hv⟩ := hf.2.1 t
  have hv' := hv 1
  simp only [PNat.val_ofNat, heckeCoeff_right_one, hf.1, mul_one] at hv'
  rw [hv, ← hv']

private theorem prime_heckeCoeff {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N)
    (p : ℕ) (hp : p.Prime) (r : ℕ) (f : ℍ → ℂ) :
    heckeCoeff k χ p r f =
      fourierCoeff f (p * r) +
        if p ∣ r then χ (p : ZMod N) * (p : ℂ) ^ (k - 1) *
          fourierCoeff f (r / p) else 0 := by
  by_cases hdiv : p ∣ r
  · have hdiv' : p.gcd r = p := Nat.gcd_eq_left_iff_dvd.mpr hdiv
    rcases hdiv with ⟨s, rfl⟩
    have hnot : (1 : ℕ) ∉ ({p} : Finset ℕ) := by simpa using hp.ne_one.symm
    rw [heckeCoeff, hdiv', hp.divisors, Finset.sum_insert hnot, Finset.sum_singleton]
    simp [pow_two, ← mul_assoc, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos)]
  · have hcop : p.gcd r = 1 := (hp.coprime_iff_not_dvd.mpr hdiv).gcd_eq_one
    simp [heckeCoeff, hcop, hdiv]

private theorem newform_prime_coeff {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N χ} (hf : IsNewform f) (p r : ℕ) (hp : p.Prime) :
    fourierCoeff f.val (p * r) +
      (if p ∣ r then χ (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        fourierCoeff f.val (r / p) else 0) =
      fourierCoeff f.val p * fourierCoeff f.val r := by
  by_cases hr : r = 0
  · simp [hr, coeff_eq_zero_at_zero]
  · rw [← prime_heckeCoeff k χ p hp r]
    exact newform_eigenvalue hf ⟨p, hp.pos⟩ ⟨r, Nat.pos_of_ne_zero hr⟩

private theorem degeneracy_one (f : ℍ → ℂ) : degeneracy 1 f = f := by
  funext z
  exact congrArg f (UpperHalfPlane.ext (by simp [degeneracy]))

private theorem degeneracy_comp (n m : ℕ+) (f : ℍ → ℂ) :
    degeneracy n (degeneracy m f) = degeneracy (n * m) f := by
  funext z
  unfold degeneracy
  congr 1
  apply UpperHalfPlane.ext
  push_cast
  ring

private theorem peterssonPairing_swap (k : ℤ) (N : ℕ) (f g : ℍ → ℂ) :
    peterssonPairing k N g f = conj (peterssonPairing k N f g) := by
  simp only [peterssonPairing, map_mul, map_inv₀, map_natCast, ← integral_conj]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall (petersson_symm k g f))

private theorem coeff_eq_on_coprime_of_prime_eq {k : ℤ} {N M C B : ℕ}
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N} {hCM : C ∣ M}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)}
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    (hf : IsNewform f) (hg : IsNewform g)
    (hN : N ∣ B) (hM : M ∣ B)
    (heq : ∀ p : ℕ, p.Prime → ¬ p ∣ B →
      fourierCoeff f.val p = fourierCoeff g.val p) :
    ∀ r : ℕ, r.Coprime B → fourierCoeff f.val r = fourierCoeff g.val r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    by_cases hr0 : r = 0
    · simp [hr0, coeff_eq_zero_at_zero]
    by_cases hr1 : r = 1
    · simp [hr1, hf.1, hg.1]
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime hr1
    have hpr : p ∣ r := Nat.minFac_dvd r
    let s := r / p
    have hrs : p * s = r := Nat.mul_div_cancel' hpr
    have hs : s < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr0) hp.one_lt
    have hsB : s.Coprime B :=
      hr.coprime_dvd_left (hrs ▸ dvd_mul_left s p)
    have hpB : p.Coprime B := hr.coprime_dvd_left hpr
    have hnpB : ¬ p ∣ B := hp.coprime_iff_not_dvd.mp hpB
    have hpcN : p.Coprime N := hpB.coprime_dvd_right hN
    have hpcM : p.Coprime M := hpB.coprime_dvd_right hM
    have hχ : (χ.changeLevel hCN) (p : ZMod N) = (χ.changeLevel hCM) (p : ZMod M) := by
      have cast_char {L : ℕ} (hCL : C ∣ L) (hpL : p.Coprime L) :
          (χ.changeLevel hCL) (p : ZMod L) = χ (p : ZMod C) := by
        exact_mod_cast χ.changeLevel_eq_cast_of_dvd' hCL (a := (p : ℤ)) hpL.isCoprime
      rw [cast_char hCN hpcN, cast_char hCM hpcM]
    have hterm :
        (if p ∣ s then (χ.changeLevel hCN) (p : ZMod N) * (p : ℂ) ^ (k - 1) *
            fourierCoeff f.val (s / p) else 0) =
          (if p ∣ s then (χ.changeLevel hCM) (p : ZMod M) * (p : ℂ) ^ (k - 1) *
            fourierCoeff g.val (s / p) else 0) := by
      split_ifs
      · rw [hχ, ih _ ((Nat.div_le_self s p).trans_lt hs)
          (hsB.coprime_dvd_left (Nat.div_dvd_of_dvd ‹p ∣ s›))]
      · rfl
    have hF := newform_prime_coeff hf p s hp
    have hG := newform_prime_coeff hg p s hp
    rw [hrs, hterm, heq p hp hnpB, ih s hs hsB] at hF
    rw [hrs] at hG
    exact add_right_cancel (hF.trans hG.symm)

private noncomputable def scaledCoeffs (d : ℕ+) (a : ℕ → ℂ) (r : ℕ) : ℂ :=
  if (d : ℕ) ∣ r then a (r / (d : ℕ)) else 0

private theorem prime_recurrence_scaled (p : ℕ) (hp : p.Prime) (d : ℕ+)
    (hpd : ¬ p ∣ (d : ℕ)) (a : ℕ → ℂ) (c eigenvalue : ℂ)
    (h : ∀ r, a (p * r) + (if p ∣ r then c * a (r / p) else 0) = eigenvalue * a r)
    (r : ℕ) :
    scaledCoeffs d a (p * r) + (if p ∣ r then c * scaledCoeffs d a (r / p) else 0) =
      eigenvalue * scaledCoeffs d a r := by
  have hcop : p.Coprime (d : ℕ) := hp.coprime_iff_not_dvd.mpr hpd
  have hm : (d : ℕ) ∣ p * r ↔ (d : ℕ) ∣ r :=
    ⟨fun hh => hcop.symm.dvd_of_dvd_mul_left hh, fun hh => dvd_mul_of_dvd_right hh _⟩
  by_cases hd : (d : ℕ) ∣ r
  · obtain ⟨s, rfl⟩ := hd
    have hr : (d : ℕ) ∣ (d : ℕ) * s := dvd_mul_right _ _
    have hs : p ∣ (d : ℕ) * s ↔ p ∣ s :=
      ⟨fun hh => hcop.dvd_of_dvd_mul_left hh, fun hh => dvd_mul_of_dvd_right hh _⟩
    simp only [scaledCoeffs, if_pos (hm.mpr hr), if_pos hr, hs]
    rw [mul_left_comm p, Nat.mul_div_cancel_left _ d.pos, Nat.mul_div_cancel_left _ d.pos]
    by_cases hps : p ∣ s
    · obtain ⟨t, rfl⟩ := hps
      have he : ((d : ℕ) * (p * t)) / p = (d : ℕ) * t := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
      rw [if_pos (dvd_mul_right p t), he, if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ d.pos]
      simpa [Nat.mul_div_cancel_left _ hp.pos] using h (p * t)
    · simpa [hps] using h s
  · simp only [scaledCoeffs, if_neg (hm.not.mpr hd), if_neg hd, zero_add, mul_zero]
    by_cases hpr : p ∣ r
    · have hnd : ¬ (d : ℕ) ∣ r / p := fun hdiv => hd (hdiv.trans (Nat.div_dvd_of_dvd hpr))
      simp [hpr, hnd]
    · simp [hpr]

private theorem qParam_degeneracy (d : ℕ+) (z : ℍ) :
    Function.Periodic.qParam 1 ((d : ℕ) * (z : ℂ)) =
      Function.Periodic.qParam 1 z ^ (d : ℕ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem degeneracy_hasSum {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (d : ℕ+) (f : CuspFormWithCharacter k N χ) (z : ℍ) :
    HasSum (fun r => scaledCoeffs d (fourierCoeff f.val) r *
      Function.Periodic.qParam 1 z ^ r) (degeneracy d f.val z) := by
  let w : ℍ := ⟨(d : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr d.pos : 0 < ((d : ℕ) : ℝ)) z.im_pos⟩
  letI : Fact (IsCusp OnePoint.infty (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one (one_mem_gamma1_periods N)⟩
  have hf := ModularForm.hasSum_qExpansion f.val zero_lt_one (one_mem_gamma1_periods N) w
  change HasSum (fun r => fourierCoeff f.val r * Function.Periodic.qParam 1 w ^ r) (f.val w) at hf
  let a : ℕ → ℂ := fun r => scaledCoeffs d (fourierCoeff f.val) r *
    Function.Periodic.qParam 1 z ^ r
  have hd : Function.Injective (fun j : ℕ => (d : ℕ) * j) := fun _ _ h => Nat.mul_left_cancel d.pos h
  change HasSum a (f.val w)
  apply (hd.hasSum_iff (f := a) ?_).mp
  · convert hf using 1
    funext r
    simp [a, w, scaledCoeffs, qParam_degeneracy, pow_mul, Nat.mul_div_cancel_left _ d.pos]
  · intro r hr
    have hnr : ¬ (d : ℕ) ∣ r := by
      rintro ⟨j, hj⟩
      exact hr ⟨j, hj.symm⟩
    simp [a, scaledCoeffs, hnr]

private noncomputable def heckeArg (p : ℕ+) (j : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / (p : ℕ), by
    change 0 < (((z : ℂ) + (j : ℂ)) / ((p : ℕ) : ℂ)).im
    have hpcast : ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) := (Complex.ofReal_natCast _).symm
    rw [hpcast, Complex.div_ofReal_im, Complex.add_im, Complex.natCast_im,
      add_zero]
    exact div_pos z.im_pos (Nat.cast_pos.mpr p.pos)⟩

private noncomputable def primeOperator (k : ℤ) (p : ℕ+) (c : ℂ) (f : ℍ → ℂ) :
    ℍ → ℂ :=
  fun z => ((p : ℕ) : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f (heckeArg p j z)) +
    c * ((p : ℕ) : ℂ) ^ (k - 1) * degeneracy p f z

private theorem qParam_heckeArg_pow (p : ℕ+) (j r : ℕ) (z : ℍ) :
    Function.Periodic.qParam 1 (heckeArg p j z) ^ r =
      Function.Periodic.qParam 1 ((z : ℂ) / (p : ℕ)) ^ r *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℕ)) ^ j := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  show (r : ℂ) * (2 * Real.pi * Complex.I * (((z : ℂ) + j) / (p : ℕ))) = _
  ring

private theorem qParam_div_pow (p : ℕ+) (z : ℍ) :
    Function.Periodic.qParam 1 ((z : ℂ) / (p : ℕ)) ^ (p : ℕ) =
      Function.Periodic.qParam 1 z := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp <;> ring

private theorem root_geom_sum (p : ℕ+) (r : ℕ) :
    (∑ j ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℕ)) ^ j) =
      if (p : ℕ) ∣ r then ((p : ℕ) : ℂ) else 0 := by
  let u := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℕ))
  have hu : u = 1 ↔ (p : ℕ) ∣ r :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff p.ne_zero
  change (∑ j ∈ Finset.range p, u ^ j) = _
  by_cases h : (p : ℕ) ∣ r
  · simp [hu.mpr h, h]
  · have hup : u ^ (p : ℕ) = 1 := by
      simp only [u, ← Complex.exp_nat_mul]
      rw [show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℕ)) =
          2 * Real.pi * Complex.I * (r : ℂ) / (1 : ℕ) by field_simp <;> ring]
      exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide : (1 : ℕ) ≠ 0)).mpr
        (one_dvd r)
    rw [if_neg h]
    have hm := geom_sum_mul u (p : ℕ)
    rw [hup, sub_self, mul_eq_zero] at hm
    exact hm.resolve_right (sub_ne_zero.mpr (mt hu.mp h))

private theorem hecke_average_hasSum (p : ℕ+) (F : ℍ → ℂ) (a : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (z : ℍ) :
    HasSum (fun r => a ((p : ℕ) * r) * Function.Periodic.qParam 1 z ^ r)
      (((p : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F (heckeArg p j z)) := by
  have hsum := (hasSum_sum (s := Finset.range (p : ℕ))
    (fun j _ => hF (heckeArg p j z))).mul_left (((p : ℕ) : ℂ)⁻¹)
  let b : ℕ → ℂ := fun r =>
    if (p : ℕ) ∣ r then a r * Function.Periodic.qParam 1 ((z : ℂ) / (p : ℕ)) ^ r else 0
  have hb : HasSum b (((p : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F (heckeArg p j z)) := by
    refine hsum.congr_fun fun r => ?_
    simp only [qParam_heckeArg_pow, ← mul_assoc, ← Finset.mul_sum, root_geom_sum, b]
    split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc, p.ne_zero]
  have hp : Function.Injective (fun r : ℕ => (p : ℕ) * r) :=
    fun _ _ h => Nat.mul_left_cancel p.pos h
  have hb0 : ∀ r ∉ Set.range (fun i : ℕ => (p : ℕ) * i), b r = 0 := by
    intro r hr
    refine if_neg ?_
    rintro ⟨j, hj⟩
    exact hr ⟨j, hj.symm⟩
  have hcomp := (hp.hasSum_iff hb0).mpr hb
  refine hcomp.congr_fun fun r => ?_
  simp [b, Function.comp_def, pow_mul, qParam_div_pow, dvd_mul_right]

private theorem degeneracy_series (d : ℕ+) (F : ℍ → ℂ) (a : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (z : ℍ) :
    HasSum (fun r => scaledCoeffs d a r * Function.Periodic.qParam 1 z ^ r)
      (degeneracy d F z) := by
  let w : ℍ := ⟨(d : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr d.pos : 0 < ((d : ℕ) : ℝ)) z.im_pos⟩
  let b : ℕ → ℂ := fun r => scaledCoeffs d a r * Function.Periodic.qParam 1 z ^ r
  have hd : Function.Injective (fun j : ℕ => (d : ℕ) * j) :=
    fun _ _ h => Nat.mul_left_cancel d.pos h
  change HasSum b (F w)
  apply (hd.hasSum_iff (f := b) ?_).mp
  · refine (hF w).congr_fun fun r => ?_
    simp [b, w, scaledCoeffs, qParam_degeneracy, pow_mul, Nat.mul_div_cancel_left _ d.pos]
  · intro r hr
    have hnr : ¬ (d : ℕ) ∣ r := by
      rintro ⟨j, hj⟩
      exact hr ⟨j, hj.symm⟩
    simp [b, scaledCoeffs, hnr]

-- A prime away from the dilation preserves its Hecke eigenvalue.
private theorem primeOperator_eigen {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N χ} (hf : IsNewform f)
    (p d : ℕ+) (hp : (p : ℕ).Prime) (hd : ¬ (p : ℕ) ∣ (d : ℕ)) :
    primeOperator k p (χ (p : ℕ)) (degeneracy d f.val) =
      fourierCoeff f.val p • degeneracy d f.val := by
  funext z
  let a := scaledCoeffs d (fourierCoeff f.val)
  let F := degeneracy d f.val
  let c : ℂ := χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1)
  have hF := degeneracy_hasSum d f
  have hsum := (hecke_average_hasSum p F a hF z).add
    ((degeneracy_series p F a hF z).mul_left c)
  have heig := (hF z).mul_left (fourierCoeff f.val p)
  have hcoeff := prime_recurrence_scaled (p : ℕ) hp d hd (fourierCoeff f.val)
    c (fourierCoeff f.val p) (fun r => newform_prime_coeff hf p r hp)
  refine hsum.unique (heig.congr_fun fun r => ?_)
  simp only [a, scaledCoeffs] at hcoeff ⊢
  simp only [← mul_assoc]
  rw [← add_mul]
  congr 1
  simpa [mul_ite] using hcoeff r

private noncomputable def primeDepletion (p : ℕ+) (F : ℍ → ℂ) : ℍ → ℂ :=
  fun z => F z - degeneracy p
    (fun w => ((p : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F (heckeArg p j w)) z

private theorem primeDepletion_hasSum (p : ℕ+) (F : ℍ → ℂ) (a : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (z : ℍ) :
    HasSum (fun r => (if (p : ℕ) ∣ r then 0 else a r) *
      Function.Periodic.qParam 1 z ^ r) (primeDepletion p F z) := by
  have hD := degeneracy_series p _ _ (hecke_average_hasSum p F a hF) z
  refine ((hF z).sub hD).congr_fun fun r => ?_
  simp only [scaledCoeffs]
  by_cases hr : (p : ℕ) ∣ r
  · rw [if_pos hr, if_pos hr, Nat.mul_div_cancel' hr, sub_self, zero_mul]
  · simp [hr]

private theorem primeDepletion_newform {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N χ} (hf : IsNewform f) (p : ℕ+)
    (hp : (p : ℕ).Prime) :
    primeDepletion p f.val = fun z => f.val z -
      fourierCoeff f.val p * degeneracy p f.val z +
      χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1) * degeneracy (p * p) f.val z := by
  have he := primeOperator_eigen hf p 1 hp (fun h => hp.not_dvd_one h)
  rw [degeneracy_one] at he
  funext z
  let w : ℍ := ⟨(p : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using
      mul_pos (Nat.cast_pos.mpr p.pos : 0 < ((p : ℕ) : ℝ)) z.im_pos⟩
  have h := congrFun he w
  change ((p : ℕ) : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f.val (heckeArg p j w)) +
    χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1) * degeneracy p f.val w =
      fourierCoeff f.val p * f.val w at h
  have hc : degeneracy p f.val w = degeneracy (p * p) f.val z :=
    congrFun (degeneracy_comp p p f.val) z
  have hf' : f.val w = degeneracy p f.val z := rfl
  rw [hc, hf'] at h
  change f.val z - (((p : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
    f.val (heckeArg p j w)) = _
  linear_combination -h

private noncomputable def depletion : List ℕ+ → (ℍ → ℂ) → (ℍ → ℂ)
  | [], F => F
  | p :: ps, F => primeDepletion p (depletion ps F)

private theorem depletion_hasSum (ps : List ℕ+) (F : ℍ → ℂ) (a : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z)) :
    ∀ z : ℍ, HasSum (fun r => (if ∀ p ∈ ps, ¬ (p : ℕ) ∣ r then a r else 0) *
      Function.Periodic.qParam 1 z ^ r) (depletion ps F z) := by
  induction ps with
  | nil => simpa [depletion] using hF
  | cons p ps ih =>
    intro z
    refine (primeDepletion_hasSum p _ _ ih z).congr_fun fun r => ?_
    by_cases h : (p : ℕ) ∣ r <;> simp [List.forall_mem_cons, h]

-- Keep only indices coprime to B. The Hecke recurrence determines all of them.
private theorem depletion_eq_of_prime_eq {k : ℤ} {N M C B : ℕ}
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N} {hCM : C ∣ M}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)}
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    (hf : IsNewform f) (hg : IsNewform g) (hN : N ∣ B) (hM : M ∣ B)
    (heq : ∀ p : ℕ, p.Prime → ¬ p ∣ B →
      fourierCoeff f.val p = fourierCoeff g.val p) (ps : List ℕ+)
    (hps : ∀ r : ℕ, r.Coprime B ↔ ∀ p ∈ ps, ¬ (p : ℕ) ∣ r) :
    depletion ps f.val = depletion ps g.val := by
  have hfSum : ∀ z : ℍ, HasSum (fun r => fourierCoeff f.val r *
      Function.Periodic.qParam 1 z ^ r) (f.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f
  have hgSum : ∀ z : ℍ, HasSum (fun r => fourierCoeff g.val r *
      Function.Periodic.qParam 1 z ^ r) (g.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 g
  funext z
  refine (depletion_hasSum ps _ _ hfSum z).unique
    ((depletion_hasSum ps _ _ hgSum z).congr_fun fun r => ?_)
  split_ifs with h
  · rw [coeff_eq_on_coprime_of_prime_eq hf hg hN hM heq r ((hps r).mpr h)]
  · rfl

private def primesDividing (B : ℕ) : List ℕ+ :=
  B.primeFactorsList.attach.map fun p => ⟨p.val, Nat.pos_of_mem_primeFactorsList p.property⟩

private theorem coprime_iff_of_primesDividing (B r : ℕ) (hB : B ≠ 0) :
    r.Coprime B ↔ ∀ p ∈ primesDividing B, ¬ (p : ℕ) ∣ r := by
  constructor
  · intro h p hp hpr
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hp
    have hqB := Nat.dvd_of_mem_primeFactorsList q.property
    have hqp := Nat.prime_of_mem_primeFactorsList q.property
    have hrq : q.val ∣ r := by simpa [← hq] using hpr
    have hgcd : q.val ∣ Nat.gcd r B := Nat.dvd_gcd hrq hqB
    exact hqp.not_dvd_one (h.gcd_eq_one ▸ hgcd)
  · intro h
    by_contra hcop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hcop
    have hpB : p ∣ B := hpgcd.trans (Nat.gcd_dvd_right r B)
    have hpr : p ∣ r := hpgcd.trans (Nat.gcd_dvd_left r B)
    have hf : p ∈ B.primeFactorsList := (Nat.mem_primeFactorsList hB).mpr ⟨hp, hpB⟩
    exact h ⟨p, hp.pos⟩ (List.mem_map.mpr ⟨⟨p, hf⟩, List.mem_attach _ _, rfl⟩) hpr

private theorem pairing_smul_left (k : ℤ) (L : ℕ) (a : ℂ) (F G : ℍ → ℂ) :
    peterssonPairing k L (a • F) G = a * peterssonPairing k L F G := by
  have h : petersson k G (a • F) = fun z => a * petersson k G F z := by
    funext z
    simp only [petersson, Pi.smul_apply, smul_eq_mul]
    ring
  rw [peterssonPairing, h, integral_const_mul, peterssonPairing]
  ring

private theorem pairing_smul_right (k : ℤ) (L : ℕ) (a : ℂ) (F G : ℍ → ℂ) :
    peterssonPairing k L F (a • G) = conj a * peterssonPairing k L F G := by
  rw [peterssonPairing_swap k L (a • G) F, pairing_smul_left, map_mul,
    ← peterssonPairing_swap]

private theorem pairing_of_adjoint_eigenvectors (k : ℤ) (L : ℕ) (T : (ℍ → ℂ) → (ℍ → ℂ))
    (c a b : ℂ) (F G : ℍ → ℂ) (ha : T F = a • F) (hb : T G = b • G) (hab : a ≠ b)
    (hGG : peterssonPairing k L G G ≠ 0)
    (hAdjFG : peterssonPairing k L (T F) G = peterssonPairing k L F (c • T G))
    (hAdjGG : peterssonPairing k L (T G) G = peterssonPairing k L G (c • T G)) :
    peterssonPairing k L F G = 0 := by
  rw [hb, pairing_smul_left, smul_smul, pairing_smul_right] at hAdjGG
  have hB := mul_right_cancel₀ hGG hAdjGG
  rw [ha, hb, pairing_smul_left, smul_smul, pairing_smul_right, ← hB] at hAdjFG
  by_contra hFG
  exact hab (mul_right_cancel₀ hFG hAdjFG)

private theorem gamma0_le_of_dvd {N M : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro a ha
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha ⊢
  exact (Int.ofNat_dvd.mpr h).trans ha

private theorem gamma0_piece_disjoint (N : ℕ) :
    Pairwise (fun (a b : SL(2, ℤ) ⧸ Gamma0 N) =>
      Disjoint ((fun z : ℍ => a.out⁻¹ • z) '' ModularGroup.fdo)
        ((fun z : ℍ => b.out⁻¹ • z) '' ModularGroup.fdo)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hxy : (b.out * a.out⁻¹) • x = y := by
    change b.out⁻¹ • y = a.out⁻¹ • x at heq
    rw [mul_smul, ← heq, smul_inv_smul]
  have hγ := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hx (hxy ▸ hy)
  apply hab
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  rcases hγ with hγ | hγ
  · have h := congrArg (fun γ : SL(2, ℤ) => γ * a.out) hγ
    simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h
    simp [h]
  · have h := congrArg (fun γ : SL(2, ℤ) => γ * a.out) hγ
    simp only [mul_assoc, inv_mul_cancel, mul_one, neg_mul, one_mul] at h
    simp [h, mul_neg]

private theorem smul_measure_preserving (a : SL(2, ℤ)) :
    MeasurePreserving (fun z : ℍ => a • z) volume volume :=
  measurePreserving_smul (a : GL (Fin 2) ℝ) volume

private theorem smul_measurable_embedding (a : SL(2, ℤ)) :
    MeasurableEmbedding (fun z : ℍ => a • z) :=
  measurableEmbedding_const_smul (a : GL (Fin 2) ℝ)

private theorem integral_domain_sum (N : ℕ) [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ Gamma0 N)] (F : ℍ → ℂ)
    (hF : IntegrableOn F (peterssonDomain N)) :
    (∫ z in peterssonDomain N, F z) =
      ∑ q : SL(2, ℤ) ⧸ Gamma0 N, ∫ z in ModularGroup.fdo, F (q.out⁻¹ • z) := by
  classical
  unfold peterssonDomain at hF ⊢
  rw [integral_iUnion_fintype (s := fun q : SL(2, ℤ) ⧸ Gamma0 N =>
      (fun z : ℍ => q.out⁻¹ • z) '' ModularGroup.fdo)
    (fun q => (smul_measurable_embedding q.out⁻¹).measurableSet_image.mpr
      ModularGroup.isOpen_fdo.measurableSet)
    (gamma0_piece_disjoint N)
    (fun q => hF.mono_set (Set.subset_iUnion (fun r : SL(2, ℤ) ⧸ Gamma0 N =>
      (fun z : ℍ => r.out⁻¹ • z) '' ModularGroup.fdo) q))]
  apply Finset.sum_congr rfl
  intro q _
  exact (smul_measure_preserving q.out⁻¹).setIntegral_image_emb
    (smul_measurable_embedding _) F _

private theorem invariant_of_equiv_representatives {N : ℕ} {F : ℍ → ℂ}
    (hF : ∀ (γ : SL(2, ℤ)), γ ∈ Gamma0 N → ∀ z, F (γ • z) = F z)
    {a b : SL(2, ℤ)} (hab : (a : SL(2, ℤ) ⧸ Gamma0 N) = b) (z : ℍ) :
    F (a⁻¹ • z) = F (b⁻¹ • z) := by
  have hmem := (QuotientGroup.eq.mp hab)
  calc
    F (a⁻¹ • z) = F ((a⁻¹ * b) • (b⁻¹ • z)) := by
      simp [← mul_smul, mul_assoc]
    _ = F (b⁻¹ • z) := hF _ hmem _

-- Regroup the finite sum over cosets when the level changes.
private theorem integral_domain_change_level {N M : ℕ} [NeZero N] [NeZero M]
    (h : M ∣ N) (F : ℍ → ℂ)
    (hInv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 M → ∀ z, F (γ • z) = F z)
    (hF : IntegrableOn F (peterssonDomain N))
    (hG : IntegrableOn F (peterssonDomain M)) :
    (∫ z in peterssonDomain N, F z) =
      ((Gamma0 N).relIndex (Gamma0 M) : ℂ) * ∫ z in peterssonDomain M, F z := by
  classical
  let K := Gamma0 M
  let H := Gamma0 N
  letI := Fintype.ofFinite (SL(2, ℤ) ⧸ H)
  letI := Fintype.ofFinite (SL(2, ℤ) ⧸ K)
  letI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  let e := Subgroup.quotientEquivProdOfLE (gamma0_le_of_dvd h)
  rw [integral_domain_sum N F hF, integral_domain_sum M F hG]
  have hequiv (p : (SL(2, ℤ) ⧸ K) × (K ⧸ H.subgroupOf K)) :
      (e.symm p : SL(2, ℤ) ⧸ H) =
        ((p.1.out * (p.2.out : K).val : SL(2, ℤ)) : SL(2, ℤ) ⧸ H) := by
    obtain ⟨q, a⟩ := p
    conv_lhs => rw [← QuotientGroup.out_eq' a]
    rfl
  have hrep (p : (SL(2, ℤ) ⧸ K) × (K ⧸ H.subgroupOf K)) :
      ((e.symm p).out : SL(2, ℤ) ⧸ K) = p.1.out := by
    have hsub : (e.symm p).out⁻¹ * (p.1.out * (p.2.out : K).val) ∈ H :=
      QuotientGroup.eq.mp ((QuotientGroup.out_eq' (e.symm p)).trans (hequiv p))
    exact (QuotientGroup.eq.mpr (gamma0_le_of_dvd h hsub)).trans
      (QuotientGroup.mk_mul_of_mem _ p.2.out.property)
  calc
    _ = ∑ p : (SL(2, ℤ) ⧸ K) × (K ⧸ H.subgroupOf K),
          ∫ z in ModularGroup.fdo, F ((e.symm p).out⁻¹ • z) := by
      exact e.symm.sum_comp _ |>.symm
    _ = ∑ p : (SL(2, ℤ) ⧸ K) × (K ⧸ H.subgroupOf K),
          ∫ z in ModularGroup.fdo, F (p.1.out⁻¹ • z) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact integral_congr_ae (Filter.Eventually.of_forall
        (invariant_of_equiv_representatives hInv (hrep p)))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
        Finset.mul_sum]
      rfl

private theorem integrable_domain_iff (N : ℕ) [NeZero N] (F : ℍ → ℂ) :
    IntegrableOn F (peterssonDomain N) ↔
      ∀ q : SL(2, ℤ) ⧸ Gamma0 N,
        IntegrableOn (fun z : ℍ => F (q.out⁻¹ • z)) ModularGroup.fdo := by
  rw [peterssonDomain, integrableOn_finite_iUnion]
  exact forall_congr' fun q => (smul_measure_preserving q.out⁻¹).integrableOn_image
    (smul_measurable_embedding q.out⁻¹)

private theorem peterssonPairing_change_level {k : ℤ} {L K : ℕ} [NeZero L] [NeZero K]
    (hKL : K ∣ L) (f g : ℍ → ℂ)
    (hInv : ∀ γ ∈ Gamma0 K, ∀ z, petersson k g f (γ • z) = petersson k g f z) :
    peterssonPairing k L f g = peterssonPairing k K f g := by
  let F := petersson k g f
  have hRep (q : SL(2, ℤ) ⧸ Gamma0 L) :
      (fun z : ℍ => F (q.out⁻¹ • z)) =
        fun z : ℍ => F (((q.out : SL(2, ℤ) ⧸ Gamma0 K).out)⁻¹ • z) := by
    funext z
    exact invariant_of_equiv_representatives hInv
      (QuotientGroup.out_eq' (q.out : SL(2, ℤ) ⧸ Gamma0 K)).symm z
  have hInt : IntegrableOn F (peterssonDomain L) ↔ IntegrableOn F (peterssonDomain K) := by
    rw [integrable_domain_iff, integrable_domain_iff]
    constructor
    · intro h q
      have hx := h (q.out : SL(2, ℤ) ⧸ Gamma0 L)
      have hq : (((q.out : SL(2, ℤ) ⧸ Gamma0 L).out : SL(2, ℤ)) :
          SL(2, ℤ) ⧸ Gamma0 K) = q.out :=
        QuotientGroup.eq.mpr (gamma0_le_of_dvd hKL
          (QuotientGroup.eq.mp (QuotientGroup.out_eq' (q.out : SL(2, ℤ) ⧸ Gamma0 L))))
      rw [hRep, hq, QuotientGroup.out_eq'] at hx
      exact hx
    · intro h q
      rw [hRep]
      exact h _
  by_cases hi : IntegrableOn F (peterssonDomain L)
  · have hmul := Subgroup.relIndex_mul_index (gamma0_le_of_dvd hKL)
    have hL : ((Gamma0 L).index : ℂ) ≠ 0 := by
      exact_mod_cast ((Gamma0 L).index_ne_zero_of_finite)
    have hK : ((Gamma0 K).index : ℂ) ≠ 0 := by
      exact_mod_cast ((Gamma0 K).index_ne_zero_of_finite)
    have hmul' : ((Gamma0 L).relIndex (Gamma0 K) : ℂ) * ((Gamma0 K).index : ℂ) =
        ((Gamma0 L).index : ℂ) := by exact_mod_cast hmul
    unfold peterssonPairing
    change ((Gamma0 L).index : ℂ)⁻¹ * (∫ z in peterssonDomain L, F z) =
      ((Gamma0 K).index : ℂ)⁻¹ * (∫ z in peterssonDomain K, F z)
    rw [integral_domain_change_level hKL F hInv hi (hInt.mp hi)]
    field_simp
    linear_combination hmul' * (∫ z in peterssonDomain K, F z)
  · unfold peterssonPairing
    rw [integral_undef hi, integral_undef (mt hInt.mpr hi), mul_zero, mul_zero]

private theorem slash_degeneracy {k : ℤ} {N L : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) (d : ℕ+) (hd : (d : ℕ) * N ∣ L)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    ∃ β : Gamma0 N, (β : SL(2, ℤ)) 1 1 = γ 1 1 ∧
      degeneracy d f.val ∣[k] γ = χ (Gamma0Map N β) • degeneracy d f.val := by
  have hc : (L : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hdiv : ((d : ℕ) : ℤ) * (N : ℤ) ∣ γ 1 0 :=
    ((by exact_mod_cast hd) : ((d : ℕ) : ℤ) * (N : ℤ) ∣ (L : ℤ)).trans hc
  obtain ⟨t, ht⟩ := hdiv
  let a : ℤ := γ 0 0
  let b : ℤ := γ 0 1
  let c : ℤ := (N : ℤ) * t
  let e : ℤ := γ 1 1
  have hγc : γ 1 0 = ((d : ℕ) : ℤ) * c := by rw [ht]; simp [c, mul_assoc]
  let β' : SL(2, ℤ) := ⟨!![a, ((d : ℕ) : ℤ) * b; c, e], by
    have hdet := γ.property
    simp only [Matrix.det_fin_two] at hdet ⊢
    simpa [a, b, e, hγc, mul_left_comm, mul_assoc] using hdet⟩
  have hb00 : β' 0 0 = a := rfl
  have hb01 : β' 0 1 = ((d : ℕ) : ℤ) * b := rfl
  have hb10 : β' 1 0 = c := rfl
  have hb11 : β' 1 1 = e := rfl
  let β : Gamma0 N := ⟨β', by
    rw [Gamma0_mem, hb10, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right _ _⟩
  refine ⟨β, hb11, ?_⟩
  funext z
  let w : ℍ := ⟨(d : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr d.pos : 0 < ((d : ℕ) : ℝ)) z.im_pos⟩
  have hw : (w : ℂ) = (d : ℕ) * (z : ℂ) := rfl
  have hdenom : denom β' w = denom γ z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hb10, hb11, hγc, hw]
    push_cast
    ring
  have hsmul : (↑(β' • w) : ℂ) = (d : ℕ) * (↑(γ • z) : ℂ) := by
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, hb00, hb01, hb10,
      hb11, hγc, hw]
    simp only [Int.cast_mul, Int.cast_natCast, eq_intCast, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    push_cast
    change ((a : ℂ) * ((d : ℕ) * (z : ℂ)) + (d : ℕ) * (b : ℂ)) /
      ((c : ℂ) * ((d : ℕ) * (z : ℂ)) + (e : ℂ)) =
      (d : ℕ) * (((a : ℂ) * (z : ℂ) + (b : ℂ)) /
        (((d : ℕ) : ℂ) * (c : ℂ) * (z : ℂ) + (e : ℂ)))
    rw [← mul_div_assoc]
    congr 1 <;> ring
  have hval := congrFun (f.property β) w
  rw [ModularForm.SL_slash_apply] at hval ⊢
  change degeneracy d f.val (γ • z) * denom γ z ^ (-k) =
    χ (Gamma0Map N β) * f.val w
  rw [← hdenom]
  exact (congrArg (fun v : ℍ => f.val v * denom β' w ^ (-k))
    (UpperHalfPlane.ext hsmul.symm)).trans hval

private theorem dirichlet_on_gamma0 {C L : ℕ} (χ : DirichletCharacter ℂ C)
    (hCL : C ∣ L) (γ : Gamma0 L) :
    χ.changeLevel hCL (Gamma0Map L γ) = χ ((γ : SL(2, ℤ)) 1 1 : ZMod C) := by
  let u : (ZMod L)ˣ := (Gamma0Map L).toHomUnits γ
  rw [show Gamma0Map L γ = (u : ZMod L) from rfl, χ.changeLevel_eq_cast_of_dvd hCL]
  change χ (ZMod.cast (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod L)) = _
  rw [ZMod.cast_intCast hCL]

private theorem char_conj_mul_eq_one {C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C)
    (γ : Gamma0 C) : conj (χ (Gamma0Map C γ)) * χ (Gamma0Map C γ) = 1 := by
  let u : (ZMod C)ˣ := (Gamma0Map C).toHomUnits γ
  let v : (ZMod C)ˣ →* ℂ := χ.toMonoidHom.comp (Units.coeHom (ZMod C))
  have hv : ‖v u‖ = 1 := (v.isOfFinOrder (isOfFinOrder_of_finite u)).norm_eq_one
  change conj (v u) * v u = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
  simp

private theorem degeneracy_petersson_invariant {k : ℤ} {N M C L : ℕ} [NeZero C]
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N} {hCM : C ∣ M}
    (f : CuspFormWithCharacter k N (χ.changeLevel hCN))
    (g : CuspFormWithCharacter k M (χ.changeLevel hCM))
    (d e : ℕ+) (hd : (d : ℕ) * N ∣ L) (he : (e : ℕ) * M ∣ L) :
    ∀ γ ∈ Gamma0 L, ∀ z, petersson k (degeneracy e g.val) (degeneracy d f.val) (γ • z) =
      petersson k (degeneracy e g.val) (degeneracy d f.val) z := by
  intro γ hγ z
  obtain ⟨β, hβ, hf⟩ := slash_degeneracy f d hd γ hγ
  obtain ⟨δ, hδ, hg⟩ := slash_degeneracy g e he γ hγ
  rw [← petersson_slash_SL, hf, hg, dirichlet_on_gamma0, dirichlet_on_gamma0, hβ, hδ]
  have hCL : C ∣ L := hCN.trans ((dvd_mul_left _ _).trans hd)
  let γC : Gamma0 C := ⟨γ, gamma0_le_of_dvd hCL hγ⟩
  have hnorm := char_conj_mul_eq_one χ γC
  change conj (χ (γ 1 1 : ZMod C)) * χ (γ 1 1 : ZMod C) = 1 at hnorm
  simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul]
  calc
    _ = (conj (χ (γ 1 1 : ZMod C)) * χ (γ 1 1 : ZMod C)) *
          (conj (degeneracy e g.val z) * degeneracy d f.val z * z.im ^ k) := by ring
    _ = _ := by rw [hnorm, one_mul]

open scoped ENNReal

private theorem volume_complex_re (a : ℝ) :
    (volume : Measure ℂ) {z | z.re = a} = 0 := by
  rw [show {z : ℂ | z.re = a} =
    Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ (Set.univ : Set ℝ)) by
      ext z
      simp]
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_singleton a |>.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem volume_fd_boundary :
    volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  have hsphere : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 := volume.addHaar_sphere 0 1
  have hnull : (volume : Measure ℂ) (Metric.sphere 0 1 ∪
      ({z | z.re = 1 / 2} ∪ {z | z.re = -(1 / 2)})) = 0 := by
    rw [measure_union_null_iff, measure_union_null_iff]
    exact ⟨hsphere, volume_complex_re _, volume_complex_re _⟩
  apply measure_mono_null _ hnull
  rintro _ ⟨z, ⟨⟨hN, hR⟩, hnot⟩, rfl⟩
  change ¬ (1 < Complex.normSq (z : ℂ) ∧ |z.re| < 1 / 2) at hnot
  by_cases hn : 1 < Complex.normSq (z : ℂ)
  · right
    have habs : |z.re| = (1 : ℝ) / 2 := le_antisymm hR (le_of_not_gt fun h => hnot ⟨hn, h⟩)
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp habs
  · left
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at hN hn
    nlinarith [norm_nonneg (z : ℂ)]

private theorem sl2_countable : Countable SL(2, ℤ) := by
  let f : SL(2, ℤ) → ℤ × ℤ × ℤ × ℤ := fun γ => (γ 0 0, γ 0 1, γ 1 0, γ 1 1)
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst hab
  · exact congrArg (fun t => t.2.1) hab
  · exact congrArg (fun t => t.2.2.1) hab
  · exact congrArg (fun t => t.2.2.2) hab

private theorem ae_smul_mem_fdo :
    ∀ᵐ z : ℍ ∂volume, ∃ γ : SL(2, ℤ), γ • z ∈ ModularGroup.fdo := by
  letI := sl2_countable
  have hγ (γ : SL(2, ℤ)) : ∀ᵐ z : ℍ ∂volume,
      γ • z ∉ ModularGroup.fd \ ModularGroup.fdo := by
    rw [ae_iff]
    have hp : Measure.QuasiMeasurePreserving (fun z : ℍ => γ • z) volume volume :=
      (measurePreserving_smul (γ : GL (Fin 2) ℝ) (volume : Measure ℍ)).quasiMeasurePreserving
    have he : {z : ℍ | ¬ γ • z ∉ ModularGroup.fd \ ModularGroup.fdo} =
        (fun z : ℍ => γ • z) ⁻¹' (ModularGroup.fd \ ModularGroup.fdo) := by
      ext z
      simp only [Set.mem_setOf_eq, not_not, Set.mem_preimage]
    rw [he]
    exact hp.preimage_null volume_fd_boundary
  filter_upwards [ae_all_iff.mpr hγ] with z hz
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  exact ⟨γ, by by_contra h; exact hz γ ⟨hγ, h⟩⟩

private theorem volume_fdo_lt_top : volume ModularGroup.fdo < ⊤ := by
  let X : Set ℝ := Set.Icc (-(1 / 2)) (1 / 2)
  let Y : Set ℝ := Set.Ioi (1 / 2)
  let density : ℝ × ℝ → ℝ≥0∞ := fun z => ↑((1 / ‖z.2‖₊) ^ 2 : NNReal)
  let E := Complex.measurableEquivRealProd
  have hsub : UpperHalfPlane.coe '' ModularGroup.fdo ⊆ E ⁻¹' (X ×ˢ Y) := by
    rintro _ ⟨z, hz, rfl⟩
    have hr := abs_lt.mp hz.2
    have hi := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
    refine ⟨⟨hr.1.le, hr.2.le⟩, ?_⟩
    change 1 / 2 < z.im
    by_contra! h
    have hs := mul_le_mul h h z.im_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (lintegral_mono_set hsub).trans_lt ?_
  change (∫⁻ z in E ⁻¹' (X ×ˢ Y), density (E z)) < ⊤
  rw [Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    E.measurableEmbedding density, Set.image_preimage_eq _ E.surjective,
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [density, lintegral_const]
    apply ENNReal.mul_lt_top
    · have hi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1 / 2)
        (by norm_num) (by norm_num)
      refine (setLIntegral_congr_fun measurableSet_Ioi ?_).trans_lt hi.2
      intro y hy
      have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans hy
      change ↑((1 / ‖y‖₊) ^ 2 : NNReal) = ‖y ^ (-2 : ℝ)‖ₑ
      rw [show y ^ (-2 : ℝ) = (1 / y) ^ 2 by
        norm_num [Real.rpow_neg hy0.le, one_div, inv_pow]]
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.coe_nnreal_eq]
      simp [Real.nnnorm_of_nonneg hy0.le]
    · simpa [X] using (measure_Icc_lt_top (μ := (volume : Measure ℝ))
        (a := -(1 / 2)) (b := 1 / 2))
  · exact (by fun_prop : Measurable density).aemeasurable

private theorem ae_gamma0_smul_mem_peterssonDomain (N : ℕ) :
    ∀ᵐ z : ℍ ∂volume, ∃ γ ∈ Gamma0 N, γ • z ∈ peterssonDomain N := by
  filter_upwards [ae_smul_mem_fdo] with z hz
  obtain ⟨γ, hγ⟩ := hz
  let q : SL(2, ℤ) ⧸ Gamma0 N := γ
  refine ⟨q.out⁻¹ * γ, QuotientGroup.eq.mp (QuotientGroup.out_eq' q), ?_⟩
  exact Set.mem_iUnion.mpr ⟨q, γ • z, hγ, (mul_smul _ _ _).symm⟩

private theorem peterssonDomain_eq_one_or_neg_one {N : ℕ} {z : ℍ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (hz : z ∈ peterssonDomain N) (hγz : γ • z ∈ peterssonDomain N) :
    γ = 1 ∨ γ = -1 := by
  obtain ⟨q, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨r, v, hv, he⟩ := Set.mem_iUnion.mp hγz
  have h : (r.out * γ * q.out⁻¹) • w = v := by
    rw [mul_smul, mul_smul, ← he, smul_inv_smul]
  have hrq := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hw (h ▸ hv)
  have hi (s : SL(2, ℤ)) (hs : r.out * γ * q.out⁻¹ = s) : r.out * γ = s * q.out := by
    simpa [mul_assoc] using congrArg (· * q.out) hs
  have hq : q = r := by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r,
      ← QuotientGroup.mk_mul_of_mem r.out hγ]
    rcases hrq with h1 | h1
    · simp [hi 1 h1]
    · rw [hi (-1) h1, neg_mul, one_mul, QuotientGroup.eq]
      simp
  subst r
  rcases hrq with h1 | h1
  · exact Or.inl (by simpa using congrArg (q.out⁻¹ * ·) (hi 1 h1))
  · exact Or.inr (by simpa using congrArg (q.out⁻¹ * ·) (hi (-1) h1))

private theorem peterssonDomain_open (N : ℕ) : IsOpen (peterssonDomain N) := by
  apply isOpen_iUnion
  intro q
  change IsOpen ((fun z : ℍ => ((q.out⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • z) '' ModularGroup.fdo)
  exact (isOpenMap_smul _) _ ModularGroup.isOpen_fdo

private theorem upperHalfPlane_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  let ρ : ℍ → ℝ≥0∞ := fun z => ↑((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal)
  let μ := (volume : Measure ℂ).comap UpperHalfPlane.coe
  haveI := Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) UpperHalfPlane.isOpenEmbedding_coe
  have hρ : Measurable ρ := by
    have h : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le :=
      Measurable.subtype_mk continuous_im.measurable
    dsimp [ρ]
    fun_prop
  have hρ0 : ∀ᵐ z ∂μ, ρ z ≠ 0 := Filter.Eventually.of_forall fun z => by
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero
      (fun h => z.im_ne_zero (congrArg Subtype.val h))))
  have hAC : μ ≪ volume := withDensity_absolutelyContinuous' hρ.aemeasurable hρ0
  exact ⟨fun U hU hUn h0 => hU.measure_ne_zero μ hUn (hAC h0)⟩

private theorem eq_zero_of_nonneg_integral_domain_eq_zero {L : ℕ} (F : ℍ → ℝ)
    (hInv : ∀ γ ∈ Gamma0 L, ∀ z, F (γ • z) = F z) (hF : Continuous F) (hF0 : 0 ≤ F)
    (hInt : IntegrableOn F (peterssonDomain L))
    (h0 : ∫ z in peterssonDomain L, F z = 0) : F = 0 := by
  letI := sl2_countable
  letI := upperHalfPlane_openPos
  have hAe := (integral_eq_zero_iff_of_nonneg hF0 hInt).mp h0
  have hd := (ae_restrict_iff' (peterssonDomain_open L).measurableSet).mp hAe
  have hz (γ : SL(2, ℤ)) : ∀ᵐ z : ℍ ∂volume, γ • z ∈ peterssonDomain L → F (γ • z) = 0 :=
    (measurePreserving_smul (γ : GL (Fin 2) ℝ) (volume : Measure ℍ)).quasiMeasurePreserving.ae hd
  apply Measure.eq_of_ae_eq (μ := volume) _ hF continuous_zero
  filter_upwards [ae_all_iff.mpr hz, ae_gamma0_smul_mem_peterssonDomain L] with z hz hγ
  obtain ⟨γ, hγ, hγz⟩ := hγ
  exact (hInv γ hγ z).symm.trans (hz γ hγz)

-- Positivity on the open integration domain detects a nonzero continuous form.
private theorem peterssonPairing_ne_zero_of_integrable {k : ℤ} {L : ℕ} [NeZero L]
    (F : ℍ → ℂ) (hF : Continuous F) (hF0 : F ≠ 0)
    (hInv : ∀ γ ∈ Gamma0 L, ∀ z, petersson k F F (γ • z) = petersson k F F z)
    (hInt : IntegrableOn (petersson k F F) (peterssonDomain L)) :
    peterssonPairing k L F F ≠ 0 := by
  intro h
  have hindex : ((Gamma0 L).index : ℂ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Gamma0 L).index_ne_zero_of_finite)
  have hzero := (mul_eq_zero.mp h).resolve_left hindex
  let H : ℍ → ℝ := fun z => (petersson k F F z).re
  have hH (z : ℍ) : H z = Complex.normSq (F z) * z.im ^ k := by
    simp only [H, petersson, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hH_inv : ∀ γ ∈ Gamma0 L, ∀ z, H (γ • z) = H z := fun γ hγ z =>
    congrArg Complex.re (hInv γ hγ z)
  have hH_cont : Continuous H := Complex.continuous_re.comp (petersson_continuous k hF hF)
  have hH_nonneg : 0 ≤ H := fun z => by
    rw [Pi.zero_apply, hH]
    exact mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)
  have hHzero : ∫ z in peterssonDomain L, H z = 0 := by
    calc
      _ = (∫ z in peterssonDomain L, petersson k F F z).re := integral_re hInt
      _ = _ := congrArg Complex.re hzero
  have he := eq_zero_of_nonneg_integral_domain_eq_zero H hH_inv hH_cont hH_nonneg hInt.re hHzero
  apply hF0
  funext z
  have hz : H z = 0 := congrFun he z
  rw [hH] at hz
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (zpow_ne_zero _ z.im_ne_zero))

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem petersson_cusp_translate_bounded {k : ℤ} {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (f : CuspFormWithCharacter k N χ)
    (A : GL (Fin 2) ℚ) (hA : 0 < ((GeneralLinearGroup.map (Rat.castHom ℝ) A).det.val)) :
    IsBoundedAtImInfty (fun z : ℍ => petersson k f.val f.val
      (GeneralLinearGroup.map (Rat.castHom ℝ) A • z)) := by
  let Γ := (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ))
  let a := GeneralLinearGroup.map (Rat.castHom ℝ) A
  let Δ := ConjAct.toConjAct a⁻¹ • Γ
  have memΓ (g : Δ) : a * g.val * a⁻¹ ∈ Γ := by
    have hg := g.property
    change g.val ∈ ConjAct.toConjAct a⁻¹ • Γ at hg
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      inv_inv, ConjAct.toConjAct_smul] at hg
    exact hg
  let toΓ : Δ → Γ := fun g => ⟨a * g.val * a⁻¹, memΓ g⟩
  haveI : DiscreteTopology Δ := .of_continuous_injective
    ((continuous_const.mul continuous_subtype_val).mul continuous_const |>.subtype_mk _)
    (f := toΓ) (fun g h hgh => by
      apply Subtype.ext
      have he := congrArg Subtype.val hgh
      exact mul_left_cancel (mul_right_cancel he))
  haveI : Δ.HasDetPlusMinusOne := by
    constructor
    intro g hg
    have hd := Subgroup.HasDetPlusMinusOne.det_eq (memΓ ⟨g, hg⟩)
    simpa [mul_comm, mul_assoc] using hd
  have hc : IsCusp (a • OnePoint.infty) Γ := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
    refine ⟨A • OnePoint.infty, ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty]
  haveI : Fact (IsCusp OnePoint.infty Δ) := ⟨by simpa [Δ, inv_smul_smul] using hc.smul a⁻¹⟩
  let g := CuspForm.translate f.val a
  have h := (CuspFormClass.zero_at_infty g).petersson_isZeroAtImInfty_left k Δ g
  have hA' : 0 < (a : Matrix (Fin 2) (Fin 2) ℝ).det := hA
  have ht : petersson k g g = fun z : ℍ => ((a.det.val : ℝ) : ℂ) ^ (k - 2) *
      petersson k f.val f.val (a • z) := by
    funext z
    exact (petersson_slash k f.val f.val a z).trans (by simp [σ, abs_of_pos hA', hA'])
  rw [ht] at h
  have hne : (((a.det.val : ℝ) : ℂ) ^ (k - 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hA.ne')
  have hh := h.isBoundedAtImInfty
  obtain ⟨K, R, hKR⟩ := isBoundedAtImInfty_iff.mp hh
  refine isBoundedAtImInfty_iff.mpr ⟨K / ‖(((a.det.val : ℝ) : ℂ) ^ (k - 2))‖, R, ?_⟩
  intro z hz
  exact (le_div_iff₀ (norm_pos_iff.mpr hne)).mpr (by simpa [norm_mul, mul_comm] using hKR z hz)

private noncomputable def dilateMatrix (d : ℕ+) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![((d : ℕ) : ℚ), 0; 0, 1] (by
    simp [Matrix.det_fin_two, d.ne_zero])

private theorem dilateMatrix_apply (d : ℕ+) (z : ℍ) :
    (((GeneralLinearGroup.map (Rat.castHom ℝ) (dilateMatrix d)) • z : ℍ) : ℂ) =
      (d : ℕ) * (z : ℂ) := by
  have h : 0 < (GeneralLinearGroup.map (Rat.castHom ℝ) (dilateMatrix d)).det.val := by
    simp [dilateMatrix, Matrix.det_fin_two, Nat.cast_pos.mpr d.pos]
  rw [coe_smul_of_det_pos h]
  simp [num, denom, dilateMatrix]

private theorem petersson_degeneracy_smul_bounded {k : ℤ} {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (f : CuspFormWithCharacter k N χ)
    (d : ℕ+) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (fun z : ℍ =>
      petersson k (degeneracy d f.val) (degeneracy d f.val) (γ • z)) := by
  let A := dilateMatrix d * mapGL ℚ γ
  let B := GeneralLinearGroup.map (Rat.castHom ℝ) A
  have hmap : GeneralLinearGroup.map (Rat.castHom ℝ) (mapGL ℚ γ) = mapGL ℝ γ := by
    apply Units.ext
    ext i j
    change (((γ i j : ℤ) : ℚ) : ℝ) = (γ i j : ℝ)
    norm_cast
  have hBmat : B = (GeneralLinearGroup.map (Rat.castHom ℝ) (dilateMatrix d)) * mapGL ℝ γ := by
    simp only [B, A, map_mul, hmap]
  have hB : 0 < B.det.val := by
    rw [hBmat, map_mul, det_mapGL, mul_one]
    simp [dilateMatrix, Matrix.det_fin_two, Nat.cast_pos.mpr d.pos]
  have h := petersson_cusp_translate_bounded f A hB
  have he (z : ℍ) : (B • z : ℍ) = ⟨(d : ℕ) * ((γ • z : ℍ) : ℂ), by
      simpa [Complex.mul_im] using mul_pos
        (Nat.cast_pos.mpr d.pos : 0 < ((d : ℕ) : ℝ)) (γ • z : ℍ).im_pos⟩ := by
    apply UpperHalfPlane.ext
    rw [hBmat, mul_smul]
    exact dilateMatrix_apply d (γ • z)
  have him (z : ℍ) : (B • z : ℍ).im = (d : ℕ) * (γ • z : ℍ).im := by
    rw [he]
    simp [Complex.mul_im]
  have hp (z : ℍ) : petersson k f.val f.val (B • z) = ((d : ℕ) : ℂ) ^ k *
      petersson k (degeneracy d f.val) (degeneracy d f.val) (γ • z) := by
    simp only [petersson, him, Complex.ofReal_mul, Complex.ofReal_natCast, mul_zpow]
    rw [he]
    unfold degeneracy
    ring
  obtain ⟨K, R, hKR⟩ := isBoundedAtImInfty_iff.mp h
  have hd : (((d : ℕ) : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr d.ne_zero)
  refine isBoundedAtImInfty_iff.mpr ⟨K / ‖((d : ℕ) : ℂ) ^ k‖, R, ?_⟩
  intro z hz
  have h := hKR z hz
  change ‖petersson k f.val f.val (B • z)‖ ≤ K at h
  rw [hp, norm_mul, mul_comm] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr h

private theorem integrable_fdo_of_boundedAtInfty (F : ℍ → ℂ) (hF : Continuous F)
    (hbd : IsBoundedAtImInfty F) : IntegrableOn F ModularGroup.fdo := by
  obtain ⟨K, R, hKR⟩ := isBoundedAtImInfty_iff.mp hbd
  let S : Set ℂ := Complex.equivRealProdCLM ⁻¹'
    (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (1 / 2) R)
  let A : Set ℍ := UpperHalfPlane.coe ⁻¹' S
  have hS : IsCompact S := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)
  have hA : IsCompact A := by
    apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
    change IsCompact (UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' S))
    rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr]
    · exact hS
    · intro z hz
      exact ⟨⟨z, (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.2.1⟩, rfl⟩
  obtain ⟨B, hB⟩ := hA.bddAbove_image hF.norm.continuousOn
  refine IntegrableOn.of_bound volume_fdo_lt_top hF.aestronglyMeasurable (max K B) ?_
  apply (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
  exact Filter.Eventually.of_forall fun z hz => by
    by_cases hR : R ≤ z.im
    · exact (hKR z hR).trans (le_max_left _ _)
    · have hRe := abs_lt.mp hz.2
      have hIm := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      have hhalf : 1 / 2 ≤ z.im := by
        by_contra! h
        have hs := mul_le_mul h.le h.le z.im_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nlinarith
      have hzA : z ∈ A := ⟨⟨hRe.1.le, hRe.2.le⟩, ⟨hhalf, (lt_of_not_ge hR).le⟩⟩
      exact (hB ⟨z, hzA, rfl⟩).trans (le_max_right _ _)

private theorem degeneracy_eq_dilate {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) (d : ℕ+) :
    degeneracy d f.val = fun z => f.val (GeneralLinearGroup.map (Rat.castHom ℝ) (dilateMatrix d) • z) := by
  funext z
  apply congrArg (f.val : ℍ → ℂ)
  exact UpperHalfPlane.ext (dilateMatrix_apply d z).symm

private theorem continuous_degeneracy {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) (d : ℕ+) : Continuous (degeneracy d f.val) := by
  rw [degeneracy_eq_dilate]
  exact (ModularFormClass.holo f.val).continuous.comp (continuous_const_smul _)

private theorem petersson_degeneracy_self_integrable {k : ℤ} {N L : ℕ} [NeZero N] [NeZero L]
    {χ : DirichletCharacter ℂ N} (f : CuspFormWithCharacter k N χ) (d : ℕ+) :
    IntegrableOn (petersson k (degeneracy d f.val) (degeneracy d f.val)) (peterssonDomain L) := by
  rw [integrable_domain_iff]
  intro q
  refine integrable_fdo_of_boundedAtInfty _ ?_ (petersson_degeneracy_smul_bounded f d q.out⁻¹)
  have h := continuous_degeneracy f d
  exact (petersson_continuous k h h).comp
    (continuous_const_smul ((q.out⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ))

private theorem petersson_degeneracy_integrable {k : ℤ} {N M L : ℕ}
    [NeZero N] [NeZero M] [NeZero L] {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ M} (f : CuspFormWithCharacter k N χ)
    (g : CuspFormWithCharacter k M ψ) (n m : ℕ+) :
    IntegrableOn (petersson k (degeneracy n f.val) (degeneracy m g.val))
      (peterssonDomain L) := by
  let F := degeneracy n f.val
  let G := degeneracy m g.val
  have hF := petersson_degeneracy_self_integrable (L := L) f n
  have hG := petersson_degeneracy_self_integrable (L := L) g m
  refine (hF.norm.add hG.norm).mono'
    (petersson_continuous k (continuous_degeneracy f n) (continuous_degeneracy g m)
      |>.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z => by
    change ‖petersson k F G z‖ ≤ ‖petersson k F F z‖ + ‖petersson k G G z‖
    simp only [petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos z.im_pos]
    rw [← add_mul]
    gcongr
    nlinarith [sq_nonneg (‖F z‖ - ‖G z‖), norm_nonneg (F z), norm_nonneg (G z)]

private theorem degeneracy_newform_ne_zero {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N χ} (hf : IsNewform f) (d : ℕ+) :
    degeneracy d f.val ≠ 0 := by
  intro h0
  rw [degeneracy_eq_dilate] at h0
  let a := GeneralLinearGroup.map (Rat.castHom ℝ) (dilateMatrix d)
  have hf0 : (f.val : ℍ → ℂ) = 0 := by
    funext z
    have hz := congrFun h0 (a⁻¹ • z)
    change f.val (a • (a⁻¹ • z)) = 0 at hz
    rwa [smul_inv_smul] at hz
  have hcoeff : fourierCoeff f.val 1 = 0 := by
    unfold fourierCoeff
    rw [hf0]
    simp [qExpansion_zero]
  rw [hf.1] at hcoeff
  exact one_ne_zero hcoeff

private theorem petersson_degeneracy_self_ne_zero {k : ℤ} {N C L : ℕ}
    [NeZero N] [NeZero C] [NeZero L] {χ : DirichletCharacter ℂ C} {hCN : C ∣ N}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)}
    (hf : IsNewform f) (d : ℕ+) (hL : (d : ℕ) * N ∣ L) :
    peterssonPairing k L (degeneracy d f.val) (degeneracy d f.val) ≠ 0 :=
  peterssonPairing_ne_zero_of_integrable _ (continuous_degeneracy f d)
    (degeneracy_newform_ne_zero hf d) (degeneracy_petersson_invariant f f d d hL hL)
    (petersson_degeneracy_self_integrable f d)

end

section

open scoped Pointwise

private noncomputable def effectiveSL (H : Subgroup SL(2, ℤ)) : Subgroup (Equiv.Perm ℍ) :=
  H.map (MulAction.toPermHom SL(2, ℤ) ℍ)

private theorem effectiveSL_smul {H : Subgroup SL(2, ℤ)} (g : effectiveSL H) :
    ∃ γ ∈ H, ∀ z : ℍ, g • z = γ • z := by
  obtain ⟨γ, hγ, he⟩ := g.property
  exact ⟨γ, hγ, fun z => congrArg (fun p : Equiv.Perm ℍ => p z) he.symm⟩

private theorem effectiveSL_mps {H : Subgroup SL(2, ℤ)} (g : effectiveSL H) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume := by
  obtain ⟨γ, _, hγ⟩ := effectiveSL_smul g
  rw [show (fun z : ℍ => g • z) = (fun z : ℍ => γ • z) from funext hγ]
  exact smul_measure_preserving γ

private instance effectiveSL_measurable (H : Subgroup SL(2, ℤ)) :
    MeasurableConstSMul (effectiveSL H) ℍ where
  measurable_const_smul g := (effectiveSL_mps g).measurable

private instance effectiveSL_invariant (H : Subgroup SL(2, ℤ)) :
    SMulInvariantMeasure (effectiveSL H) ℍ volume where
  measure_preimage_smul g _ hs := (effectiveSL_mps g).measure_preimage hs.nullMeasurableSet

private theorem effectiveSL_countable (H : Subgroup SL(2, ℤ)) : Countable (effectiveSL H) := by
  letI := sl2_countable
  exact Function.Surjective.countable (f := fun γ : H =>
    ⟨MulAction.toPermHom SL(2, ℤ) ℍ γ.val, ⟨γ.val, γ.property, rfl⟩⟩) <| by
      intro g
      obtain ⟨γ, hγ, he⟩ := g.property
      exact ⟨⟨γ, hγ⟩, Subtype.ext he⟩

-- Pass to the permutation action on ℍ so that the central sign acts trivially.
private theorem transversal_fd {I : Type*} (L : ℕ) (H : Subgroup SL(2, ℤ))
    (hHG : H ≤ Gamma0 L) (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (r : I → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ H) :
    IsFundamentalDomain (effectiveSL H) (⋃ i, r i • peterssonDomain L) volume := by
  have hOpen : IsOpen (⋃ i, r i • peterssonDomain L) := by
    apply isOpen_iUnion
    intro i
    exact (isOpenMap_smul ((r i : SL(2, ℤ)) : GL (Fin 2) ℝ)) _ (peterssonDomain_open L)
  refine IsFundamentalDomain.mk'' hOpen.measurableSet.nullMeasurableSet
    ?_ ?_ (fun g => (effectiveSL_mps g).quasiMeasurePreserving)
  · filter_upwards [ae_gamma0_smul_mem_peterssonDomain L] with z hz
    obtain ⟨γ, hγ, hz⟩ := hz
    obtain ⟨i, hi, _⟩ := hrep γ⁻¹ (inv_mem hγ)
    refine ⟨⟨_, ⟨_, inv_mem hi, rfl⟩⟩, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
    exact Set.mem_smul_set.mpr ⟨γ • z, hz, by simp [← mul_smul]⟩
  · intro g hg
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw'
    obtain ⟨y, hy, he⟩ := Set.mem_smul_set.mp hj
    obtain ⟨γ, hγ, hγ'⟩ := effectiveSL_smul g
    rw [hγ'] at he
    let δ := (r j)⁻¹ * γ * r i
    have hδ : δ ∈ Gamma0 L := mul_mem (mul_mem (inv_mem (hr j)) (hHG hγ)) (hr i)
    have hδxy : δ • x = y := by
      change ((r j)⁻¹ * γ * r i) • x = y
      simp only [mul_smul]
      rw [← he, inv_smul_smul]
    have hj' : (γ * r i) * (r j)⁻¹ ∈ H := by
      have hc : (γ * r i) = r j * δ := by simp [δ, mul_assoc]
      rcases peterssonDomain_eq_one_or_neg_one hδ hx (hδxy ▸ hy) with h | h
      · simpa [hc, h] using (one_mem H)
      · simpa [hc, h, mul_neg, neg_mul] using hneg
    have hij : i = j := (hrep (γ * r i) (mul_mem (hHG hγ) (hr i))).unique
      (by simpa [mul_assoc] using hγ) hj'
    subst j
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change g • z = z
    rw [hγ']
    have hgδ : γ = r i * δ * (r i)⁻¹ := by simp [δ, mul_assoc]
    rcases peterssonDomain_eq_one_or_neg_one hδ hx (hδxy ▸ hy) with h | h
    · simp [hgδ, h]
    · have hγneg : γ = -1 := hgδ.trans (by simp [h, mul_neg, neg_mul])
      rw [hγneg, ModularGroup.SL_neg_smul, one_smul]

private theorem transversal_pieces_disjoint {I : Type*} (L : ℕ) (H : Subgroup SL(2, ℤ))
    (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (r : I → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ H) :
    Pairwise (fun i j => Disjoint (r i • peterssonDomain L) (r j • peterssonDomain L)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro w hw hw'
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hw
  obtain ⟨y, hy, he⟩ := Set.mem_smul_set.mp hw'
  have hxy : ((r j)⁻¹ * r i) • x = y := by rw [mul_smul, ← he, inv_smul_smul]
  have heq := peterssonDomain_eq_one_or_neg_one (mul_mem (inv_mem (hr j)) (hr i)) hx (hxy ▸ hy)
  have hmem : r i * (r j)⁻¹ ∈ H := by
    have hconj : r i * (r j)⁻¹ = r j * ((r j)⁻¹ * r i) * (r j)⁻¹ := by simp [mul_assoc]
    rcases heq with h | h
    · simpa [hconj, h] using one_mem H
    · simpa [hconj, h, mul_neg, neg_mul] using hneg
  exact hij ((hrep (r i) (hr i)).unique (by simp) hmem)

private theorem measurePreserving_transversal_piece (L : ℕ) (r : SL(2, ℤ)) (F : ℍ → ℂ) :
    (∫ z in r • peterssonDomain L, F z) = ∫ z in peterssonDomain L, F (r • z) :=
  (smul_measure_preserving r).setIntegral_image_emb
    (measurableEmbedding_const_smul (r : GL (Fin 2) ℝ)) F _

private theorem conjugate_fd {H K : Subgroup SL(2, ℤ)}
    (a : GL (Fin 2) ℝ) (D : Set ℍ)
    (hD : IsFundamentalDomain (effectiveSL H) D volume)
    (hHK : ∀ γ ∈ H, ∃ δ ∈ K, (δ : GL (Fin 2) ℝ) * a = a * (γ : GL (Fin 2) ℝ))
    (hKH : ∀ δ ∈ K, ∃ γ ∈ H, (δ : GL (Fin 2) ℝ) * a = a * (γ : GL (Fin 2) ℝ)) :
    IsFundamentalDomain (effectiveSL K) (a • D) volume := by
  let A : Equiv.Perm ℍ := MulAction.toPerm a
  let h := A.permCongr
  have happly (g : Equiv.Perm ℍ) (x : ℍ) : h g (A x) = A (g x) := by simp [h, Equiv.permCongr]
  have hmem {γ : SL(2, ℤ)} {δ : SL(2, ℤ)}
      (he : (δ : GL (Fin 2) ℝ) * a = a * (γ : GL (Fin 2) ℝ)) :
      h (MulAction.toPermHom SL(2, ℤ) ℍ γ) = MulAction.toPermHom SL(2, ℤ) ℍ δ := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := A.surjective x
    rw [happly]
    change a • ((γ : GL (Fin 2) ℝ) • y) = (δ : GL (Fin 2) ℝ) • (a • y)
    rw [← mul_smul, ← mul_smul, he]
  let e : effectiveSL H ≃ effectiveSL K := Equiv.ofBijective
    (fun g => ⟨h g.val, by
      obtain ⟨γ, hγ, hg⟩ := g.property
      obtain ⟨δ, hδ, he⟩ := hHK γ hγ
      exact ⟨δ, hδ, (hmem he).symm.trans (congrArg h hg)⟩⟩) ⟨by
      intro g g' hh
      exact Subtype.ext (h.injective (congrArg Subtype.val hh)), by
      intro g
      obtain ⟨δ, hδ, hg⟩ := g.property
      obtain ⟨γ, hγ, he⟩ := hKH δ hδ
      exact ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, Subtype.ext ((hmem he).trans hg)⟩⟩
  refine hD.image_of_equiv A ((measurePreserving_smul a⁻¹ volume).quasiMeasurePreserving)
    e.symm fun g x => ?_
  have hh := happly (e.symm g).val x
  have he : h (e.symm g).val = g.val := congrArg Subtype.val (e.apply_symm_apply g)
  rw [he] at hh
  exact hh.symm

end

section

open Matrix Matrix.SpecialLinearGroup

private theorem sl_mul_entry (a b : SL(2, ℤ)) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  change (a.val * b.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl_mul_inv_01 (a b : SL(2, ℤ)) :
    (a * b⁻¹) 0 1 = b 0 0 * a 0 1 - a 0 0 * b 0 1 := by
  rw [sl_mul_entry]
  change a 0 0 * b.val.adjugate 0 1 + a 0 1 * b.val.adjugate 1 1 = _
  simp [Matrix.adjugate_fin_two]
  ring

private theorem sl_mul_inv_10 (a b : SL(2, ℤ)) :
    (a * b⁻¹) 1 0 = a 1 0 * b 1 1 - b 1 0 * a 1 1 := by
  rw [sl_mul_entry]
  change a 1 0 * b.val.adjugate 0 0 + a 1 1 * b.val.adjugate 1 0 = _
  simp [Matrix.adjugate_fin_two]
  ring

private def upperHeckeSubgroup (L p : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Gamma0 L ∧ (g 0 1 : ZMod p) = 0}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by simp [sl_mul_entry, ha', hb']⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    change (a.val.adjugate 0 1 : ZMod p) = 0
    simp [Matrix.adjugate_fin_two, ha']

private def lowerHeckeSubgroup (L p : ℕ) : Subgroup SL(2, ℤ) := Gamma0 L ⊓ Gamma0 p

private theorem bezout_prime_level {p L : ℕ} (hpL : p.Coprime L) :
    (p : ℤ) * Int.gcdA p L + (L : ℤ) * Int.gcdB p L = 1 := by
  rw [← Int.gcd_eq_gcd_ab]
  exact_mod_cast hpL.gcd_eq_one

private def upperHeckeRep (L p : ℕ) (hpL : p.Coprime L) : Option (Fin p) → SL(2, ℤ)
  | none => ⟨!![(p : ℤ), -Int.gcdB p L; (L : ℤ), Int.gcdA p L], by
      rw [Matrix.det_fin_two]
      change (p : ℤ) * Int.gcdA p L - (-Int.gcdB p L) * (L : ℤ) = 1
      linarith [bezout_prime_level hpL]⟩
  | some j => ⟨!![1, (j.val : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem upperHeckeRep_mem (L p : ℕ) (hpL : p.Coprime L) (i : Option (Fin p)) :
    upperHeckeRep L p hpL i ∈ Gamma0 L := by
  rw [Gamma0_mem]
  cases i
  · change ((L : ℤ) : ZMod L) = 0
    simp
  · change ((0 : ℤ) : ZMod L) = 0
    simp

private theorem upperHeckeRep_none_01_ne (L p : ℕ) [Fact p.Prime] (hpL : p.Coprime L) :
    ((upperHeckeRep L p hpL none) 0 1 : ZMod p) ≠ 0 := by
  have h := congrArg (fun a : ℤ => (a : ZMod p)) (bezout_prime_level hpL)
  intro hn
  change ((-Int.gcdB p L : ℤ) : ZMod p) = 0 at hn
  simp only [Int.cast_neg, neg_eq_zero] at hn
  simpa [hn] using h

private theorem upperHeckeRep_unique (L p : ℕ) [Fact p.Prime] (hpL : p.Coprime L)
    (a : SL(2, ℤ)) (ha : a ∈ Gamma0 L) :
    ∃! i, a * (upperHeckeRep L p hpL i)⁻¹ ∈ upperHeckeSubgroup L p := by
  let A := (a 0 0 : ZMod p)
  let B := (a 0 1 : ZMod p)
  have hrow : A = 0 → B ≠ 0 := by
    have hd := congrArg (fun c : ℤ => (c : ZMod p)) a.property
    change (a.val.det : ZMod p) = (1 : ℤ) at hd
    rw [Matrix.det_fin_two] at hd
    push_cast at hd
    change A * (a 1 1 : ZMod p) - B * (a 1 0 : ZMod p) = 1 at hd
    intro hA hB
    simpa [hA, hB] using hd
  have hn (i : Option (Fin p)) : a * (upperHeckeRep L p hpL i)⁻¹ ∈ upperHeckeSubgroup L p ↔
      ((upperHeckeRep L p hpL i) 0 0 : ZMod p) * B - A * ((upperHeckeRep L p hpL i) 0 1 : ZMod p) = 0 := by
    change (_ ∈ Gamma0 L ∧ _) ↔ _
    simp [mul_mem ha (inv_mem (upperHeckeRep_mem L p hpL i)), sl_mul_inv_01, A, B]
  have hnone : a * (upperHeckeRep L p hpL none)⁻¹ ∈ upperHeckeSubgroup L p ↔ A = 0 := by
    rw [hn]
    change ((p : ℤ) : ZMod p) * B - A * _ = 0 ↔ A = 0
    simp [upperHeckeRep_none_01_ne L p hpL]
  have hsome (j : Fin p) : a * (upperHeckeRep L p hpL (some j))⁻¹ ∈ upperHeckeSubgroup L p ↔
      B = A * (j.val : ZMod p) := by
    rw [hn]
    change ((1 : ℤ) : ZMod p) * B - A * ((j.val : ℤ) : ZMod p) = 0 ↔ _
    simp [sub_eq_zero]
  by_cases hA : A = 0
  · refine ⟨none, hnone.mpr hA, ?_⟩
    intro i hi
    cases i with
    | none => rfl
    | some j => exact ((hrow hA) (by simpa [hA] using (hsome j).mp hi)).elim
  · let j : Fin p := ⟨(B / A).val, ZMod.val_lt _⟩
    have hj : (j.val : ZMod p) = B / A := ZMod.natCast_zmod_val _
    have hBj : B = A * (j.val : ZMod p) := by rw [hj, mul_comm, div_mul_cancel₀ _ hA]
    refine ⟨some j, (hsome j).mpr hBj, ?_⟩
    intro i hi
    cases i with
    | none => exact (hA (hnone.mp hi)).elim
    | some v =>
      have e := mul_left_cancel₀ hA (((hsome v).mp hi).symm.trans hBj)
      apply congrArg some
      apply Fin.ext
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val e

private def lowerHeckeParam (L p : ℕ) (j : Fin p) : ℤ :=
  (((j.val : ZMod p) - ((Nat.gcdA L p : ℤ) : ZMod p)).val : ℤ)

private theorem level_mul_gcdA (L p : ℕ) (hpL : p.Coprime L) :
    (L : ZMod p) * ((Nat.gcdA L p : ℤ) : ZMod p) = 1 := by
  have h := congrArg (fun a : ℤ => (a : ZMod p)) (Nat.gcd_eq_gcd_ab L p)
  simpa [hpL.symm.gcd_eq_one] using h.symm

private theorem lowerHeckeRep_entry (L p : ℕ) [NeZero p] (hpL : p.Coprime L) (j : Fin p) :
    ((1 + (L : ℤ) * lowerHeckeParam L p j : ℤ) : ZMod p) = (L : ZMod p) * (j.val : ZMod p) := by
  simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, lowerHeckeParam,
    Int.cast_ofNat, ZMod.natCast_zmod_val, mul_sub, level_mul_gcdA L p hpL]
  ring

private def lowerHeckeRep (L p : ℕ) : Option (Fin p) → SL(2, ℤ)
  | none => 1
  | some j => ⟨!![1, lowerHeckeParam L p j; (L : ℤ), 1 + (L : ℤ) * lowerHeckeParam L p j], by
      simp [Matrix.det_fin_two, mul_comm, add_sub_cancel_right]⟩

private theorem lowerHeckeRep_mem (L p : ℕ) (i : Option (Fin p)) :
    lowerHeckeRep L p i ∈ Gamma0 L := by
  cases i
  · exact one_mem _
  · rw [Gamma0_mem]
    change ((L : ℤ) : ZMod L) = 0
    simp

private theorem lowerHeckeRep_unique (L p : ℕ) [Fact p.Prime] (hpL : p.Coprime L)
    (a : SL(2, ℤ)) (ha : a ∈ Gamma0 L) :
    ∃! i, a * (lowerHeckeRep L p i)⁻¹ ∈ lowerHeckeSubgroup L p := by
  let A := (a 1 0 : ZMod p)
  let B := (a 1 1 : ZMod p)
  have hL : (L : ZMod p) ≠ 0 := by
    intro h
    simpa [h] using level_mul_gcdA L p hpL
  have hrow : A = 0 → B ≠ 0 := by
    have hd := congrArg (fun c : ℤ => (c : ZMod p)) a.property
    change (a.val.det : ZMod p) = (1 : ℤ) at hd
    rw [Matrix.det_fin_two] at hd
    push_cast at hd
    change (a 0 0 : ZMod p) * B - (a 0 1 : ZMod p) * A = 1 at hd
    intro hA hB
    simpa [hA, hB] using hd
  have hnone : a * (lowerHeckeRep L p none)⁻¹ ∈ lowerHeckeSubgroup L p ↔ A = 0 := by
    change (a * (1 : SL(2, ℤ))⁻¹ ∈ Gamma0 L ∧
      a * (1 : SL(2, ℤ))⁻¹ ∈ Gamma0 p) ↔ A = 0
    simp [ha, Gamma0_mem (N := p), A]
  have hsome (j : Fin p) : a * (lowerHeckeRep L p (some j))⁻¹ ∈ lowerHeckeSubgroup L p ↔
      B = A * (j.val : ZMod p) := by
    change (_ ∈ Gamma0 L ∧ _ ∈ Gamma0 p) ↔ _
    rw [and_iff_right (mul_mem ha (inv_mem (lowerHeckeRep_mem L p (some j)))),
      Gamma0_mem, sl_mul_inv_10,
      show lowerHeckeRep L p (some j) 1 1 = 1 + (L : ℤ) * lowerHeckeParam L p j from rfl,
      show lowerHeckeRep L p (some j) 1 0 = (L : ℤ) from rfl,
      Int.cast_sub, Int.cast_mul, Int.cast_mul, lowerHeckeRep_entry L p hpL j, Int.cast_natCast]
    change A * ((L : ZMod p) * (j.val : ZMod p)) - (L : ZMod p) * B = 0 ↔ _
    rw [mul_left_comm A, ← mul_sub, mul_eq_zero,
      or_iff_right hL, sub_eq_zero, eq_comm]
  by_cases hA : A = 0
  · refine ⟨none, hnone.mpr hA, ?_⟩
    intro i hi
    cases i with
    | none => rfl
    | some j => exact ((hrow hA) (by simpa [hA] using (hsome j).mp hi)).elim
  · let j : Fin p := ⟨(B / A).val, ZMod.val_lt _⟩
    have hj : (j.val : ZMod p) = B / A := ZMod.natCast_zmod_val _
    have hBj : B = A * (j.val : ZMod p) := by rw [hj, mul_comm, div_mul_cancel₀ _ hA]
    refine ⟨some j, (hsome j).mpr hBj, ?_⟩
    intro i hi
    cases i with
    | none => exact (hA (hnone.mp hi)).elim
    | some v =>
      have e := mul_left_cancel₀ hA (((hsome v).mp hi).symm.trans hBj)
      apply congrArg some
      apply Fin.ext
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val e

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

private noncomputable abbrev ratGL : GL (Fin 2) ℚ →* GL (Fin 2) ℝ := GeneralLinearGroup.map (Rat.castHom ℝ)

private theorem sl_real_matrix (A : SL(2, ℤ)) :
    ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A.val.map (Int.castRingHom ℝ) := rfl

private theorem sl_real_entry (A : SL(2, ℤ)) (i j : Fin 2) :
    (↑(SpecialLinearGroup.map (Int.castRingHom ℝ) A) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (A i j : ℝ) := rfl

private theorem sigma_of_pos (a : GL (Fin 2) ℝ) (ha : 0 < a.det.val) (z : ℂ) : σ a z = z := by
  have h : 0 < (a : Matrix (Fin 2) (Fin 2) ℝ).det := ha
  simp [σ, h]

private noncomputable def heckeMatrix (p : ℕ+) (j : ℕ) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℚ); 0, ((p : ℕ) : ℚ)] (by
    simp [Matrix.det_fin_two, p.ne_zero])

private theorem heckeMatrix_det (p : ℕ+) (j : ℕ) : (ratGL (heckeMatrix p j)).det.val = (p : ℕ) := by
  simp [heckeMatrix, Matrix.det_fin_two]

private theorem dilateMatrix_det (p : ℕ+) : (ratGL (dilateMatrix p)).det.val = (p : ℕ) := by
  simp [dilateMatrix, Matrix.det_fin_two]

private theorem heckeMatrix_action (p : ℕ+) (j : ℕ) (z : ℍ) :
    ratGL (heckeMatrix p j) • z = heckeArg p j z := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by rw [heckeMatrix_det]; positivity)]
  simp [heckeMatrix, heckeArg, num, denom]

private theorem slash_heckeMatrix (k : ℤ) (p : ℕ+) (j : ℕ) (F : ℍ → ℂ) :
    F ∣[k] ratGL (heckeMatrix p j) = fun z => ((p : ℕ) : ℂ)⁻¹ * F (heckeArg p j z) := by
  have hp : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.pos
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  funext z
  rw [ModularForm.slash_apply, heckeMatrix_det]
  simp only [abs_of_pos hp, Complex.ofReal_natCast]
  have hA : 0 < (ratGL (heckeMatrix p j)).det.val := by rwa [heckeMatrix_det]
  have hdenom : denom (ratGL (heckeMatrix p j)) z = (p : ℕ) := by simp [denom, heckeMatrix]
  rw [sigma_of_pos _ hA, hdenom, heckeMatrix_action, mul_assoc, ← zpow_add₀ hp0]
  rw [show k - 1 + -k = -1 by omega, _root_.zpow_neg_one, mul_comm]

private theorem slash_dilateMatrix (k : ℤ) (p : ℕ+) (F : ℍ → ℂ) :
    F ∣[k] ratGL (dilateMatrix p) = ((p : ℕ) : ℂ) ^ (k - 1) • degeneracy p F := by
  funext z
  have hp : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.pos
  rw [ModularForm.slash_apply, dilateMatrix_det]
  have hA : 0 < (ratGL (dilateMatrix p)).det.val := by rwa [dilateMatrix_det]
  have hd : denom (ratGL (dilateMatrix p)) z = 1 := by simp [denom, dilateMatrix]
  have hz : ratGL (dilateMatrix p) • z = ⟨(p : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos hp z.im_pos⟩ := UpperHalfPlane.ext (dilateMatrix_apply p z)
  rw [sigma_of_pos _ hA]
  simp [hd, hz, abs_of_pos hp, degeneracy, mul_comm]

private theorem petersson_hecke_substitution (k : ℤ) (p : ℕ+) (F G : ℍ → ℂ) (z : ℍ) :
    petersson k (G ∣[k] ratGL (dilateMatrix p)) F (ratGL (heckeMatrix p 0) • z) =
      petersson k G (F ∣[k] ratGL (heckeMatrix p 0)) z := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hrec : degeneracy p G (heckeArg p 0 z) = G z := by
    unfold degeneracy
    congr 1
    apply UpperHalfPlane.ext
    change ((p : ℕ) : ℂ) * (((z : ℂ) + (0 : ℕ)) / (p : ℕ)) = z
    simp [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hp0]
  have him : (heckeArg p 0 z).im = z.im / (p : ℕ) := by
    change (((z : ℂ) + (0 : ℕ)) / (p : ℕ)).im = _
    rw [show ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) from (Complex.ofReal_natCast _).symm,
      Complex.div_ofReal_im]
    simp
  rw [heckeMatrix_action, slash_heckeMatrix, slash_dilateMatrix]
  simp only [petersson, Pi.smul_apply, smul_eq_mul, hrec, him, map_mul, map_zpow₀,
    map_natCast, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_zpow, mul_zpow, div_eq_mul_inv, ← _root_.zpow_neg]
  rw [_root_.inv_zpow, ← _root_.zpow_neg]
  calc
    _ = ((p : ℕ) : ℂ) ^ (k - 1) * ((p : ℕ) : ℂ) ^ (-k) *
        (conj (G z) * F (heckeArg p 0 z) * z.im ^ k) := by ring
    _ = _ := by rw [← zpow_add₀ hp0, show k - 1 + -k = -1 by omega, _root_.zpow_neg_one]; ring

private theorem hecke_conjugate_forward (L : ℕ) (p : ℕ+) (γ : SL(2, ℤ))
    (hγ : γ ∈ upperHeckeSubgroup L p) :
    ∃ δ ∈ lowerHeckeSubgroup L p, δ 1 1 = γ 1 1 ∧
      (δ : GL (Fin 2) ℝ) * ratGL (heckeMatrix p 0) = ratGL (heckeMatrix p 0) * (γ : GL (Fin 2) ℝ) := by
  obtain ⟨hγL, hγp⟩ := hγ
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγp
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, b; (p : ℤ) * γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two]
    change γ 0 0 * γ 1 1 - b * ((p : ℤ) * γ 1 0) = 1
    have h := γ.property
    rw [Matrix.det_fin_two] at h
    change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at h
    rw [hb] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h⟩
  have hδ : δ ∈ lowerHeckeSubgroup L p := by
    change δ ∈ Gamma0 L ∧ δ ∈ Gamma0 p
    rw [Gamma0_mem] at hγL
    constructor
    · rw [Gamma0_mem]
      change (((p : ℤ) * γ 1 0 : ℤ) : ZMod L) = 0
      simp [hγL]
    · rw [Gamma0_mem]
      change (((p : ℤ) * γ 1 0 : ℤ) : ZMod p) = 0
      simp
  refine ⟨δ, hδ, rfl, ?_⟩
  apply Units.ext
  change ((δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      (↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ) =
    (↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [sl_real_matrix, sl_real_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl_real_matrix, sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, heckeMatrix, δ, hb, mul_comm]

private theorem hecke_conjugate_backward (L : ℕ) (p : ℕ+) (hpL : (p : ℕ).Coprime L)
    (δ : SL(2, ℤ)) (hδ : δ ∈ lowerHeckeSubgroup L p) :
    ∃ γ ∈ upperHeckeSubgroup L p, γ 1 1 = δ 1 1 ∧
      ((δ : GL (Fin 2) ℝ) * ratGL (heckeMatrix p 0) = ratGL (heckeMatrix p 0) * (γ : GL (Fin 2) ℝ)) ∧
      ratGL (dilateMatrix p) * (δ : GL (Fin 2) ℝ) = (γ : GL (Fin 2) ℝ) * ratGL (dilateMatrix p) := by
  obtain ⟨hδL, hδp⟩ := hδ
  change δ ∈ Gamma0 L at hδL
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδp)
  let γ : SL(2, ℤ) := ⟨!![δ 0 0, (p : ℤ) * δ 0 1; c, δ 1 1], by
    rw [Matrix.det_fin_two]
    change δ 0 0 * δ 1 1 - ((p : ℤ) * δ 0 1) * c = 1
    have h := δ.property
    rw [Matrix.det_fin_two] at h
    change δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 at h
    rw [hc] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h⟩
  have hγ : γ ∈ upperHeckeSubgroup L p := by
    change γ ∈ Gamma0 L ∧ _
    constructor
    · rw [Gamma0_mem] at hδL ⊢
      change (c : ZMod L) = 0
      rw [hc, Int.cast_mul] at hδL
      have hunit : IsUnit ((p : ℕ) : ZMod L) := (ZMod.isUnit_iff_coprime _ _).mpr hpL
      exact (hunit.mul_left_cancel (by simpa using hδL : _ * (c : ZMod L) = _ * 0))
    · change (((p : ℤ) * δ 0 1 : ℤ) : ZMod p) = 0
      simp
  refine ⟨γ, hγ, rfl, ?_, ?_⟩ <;> apply Units.ext <;>
    simp only [show ∀ A B : GL (Fin 2) ℝ, ↑(A * B) = (↑A : Matrix (Fin 2) (Fin 2) ℝ) * ↑B from
      fun _ _ => rfl, sl_real_matrix] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [sl_real_matrix, sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two,
      heckeMatrix, dilateMatrix, γ, hc, mul_comm]

private theorem hecke_upper_some (L : ℕ) (p : ℕ+) (hpL : (p : ℕ).Coprime L) (j : Fin (p : ℕ)) :
    ratGL (heckeMatrix p j) = ratGL (heckeMatrix p 0) *
      ((upperHeckeRep L p hpL (some j) : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  apply Units.ext
  change ↑(ratGL (heckeMatrix p j)) = (↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ) *
    ((upperHeckeRep L p hpL (some j) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [sl_real_matrix]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [sl_real_matrix, sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, heckeMatrix, upperHeckeRep]

private theorem hecke_upper_none (L : ℕ) (p : ℕ+) (hpL : (p : ℕ).Coprime L) :
    ∃ β ∈ Gamma0 L, β 1 1 = 1 ∧
      ratGL (dilateMatrix p) = (β : GL (Fin 2) ℝ) * (ratGL (heckeMatrix p 0) *
        ((upperHeckeRep L p hpL none : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  let d := Int.gcdA p L
  let e := Int.gcdB p L
  have hb : (p : ℤ) * d + (L : ℤ) * e = 1 := bezout_prime_level hpL
  let β : SL(2, ℤ) := ⟨!![(p : ℤ) * d, e; -(L : ℤ), 1], by
    rw [Matrix.det_fin_two]
    change (p : ℤ) * d * 1 - e * -(L : ℤ) = 1
    linarith⟩
  refine ⟨β, ?_, rfl, ?_⟩
  · rw [Gamma0_mem]
    change ((-(L : ℤ) : ℤ) : ZMod L) = 0
    simp
  · apply Units.ext
    change ↑(ratGL (dilateMatrix p)) = ((β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((upperHeckeRep L p hpL none : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    rw [sl_real_matrix, sl_real_matrix]
    ext i j
    have hR : ((p : ℕ) : ℝ) * (d : ℝ) + (L : ℝ) * (e : ℝ) = 1 := by exact_mod_cast hb
    fin_cases i <;> fin_cases j <;>
      simp [sl_real_matrix, sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, heckeMatrix,
        dilateMatrix, upperHeckeRep, β] <;>
      nlinarith [hR, congrArg (fun x => x * ((p : ℕ) : ℝ)) hR]

private theorem hecke_lower_some (L : ℕ) (p : ℕ+) [NeZero (p : ℕ)]
    (hpL : (p : ℕ).Coprime L) (j : Fin (p : ℕ)) :
    ∃ β ∈ Gamma0 L, β 1 1 = (p : ℕ) ∧
      ratGL (heckeMatrix p j) = (β : GL (Fin 2) ℝ) * (ratGL (dilateMatrix p) *
        ((lowerHeckeRep L p (some j) : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  let t := lowerHeckeParam L p j
  have hz : ((1 + (L : ℤ) * t - (j.val : ℤ) * (L : ℤ) : ℤ) : ZMod (p : ℕ)) = 0 := by
    rw [Int.cast_sub, lowerHeckeRep_entry L p hpL j]
    push_cast
    ring
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  let β : SL(2, ℤ) := ⟨!![u, (j.val : ℤ) - t; -(L : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two]
    change u * (p : ℤ) - ((j.val : ℤ) - t) * -(L : ℤ) = 1
    linarith⟩
  refine ⟨β, ?_, rfl, ?_⟩
  · rw [Gamma0_mem]
    change ((-(L : ℤ) : ℤ) : ZMod L) = 0
    simp
  · apply Units.ext
    change ↑(ratGL (heckeMatrix p j)) = ((β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((↑(ratGL (dilateMatrix p)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((lowerHeckeRep L p (some j) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    rw [sl_real_matrix, sl_real_matrix]
    ext i j'
    have hR : 1 + (L : ℝ) * (t : ℝ) - (j.val : ℝ) * (L : ℝ) = ((p : ℕ) : ℝ) * (u : ℝ) := by
      exact_mod_cast hu
    fin_cases i <;> fin_cases j' <;>
      simp [sl_real_matrix, sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, heckeMatrix,
        dilateMatrix, lowerHeckeRep, β, t] <;>
      nlinarith [hR, congrArg (fun x => x * (t : ℝ)) hR]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

private theorem ratGL_mapGL (γ : SL(2, ℤ)) : ratGL (mapGL ℚ γ) = mapGL ℝ γ := by
  apply Units.ext
  ext i j
  change (((γ i j : ℤ) : ℚ) : ℝ) = (γ i j : ℝ)
  norm_cast

private theorem petersson_smul_eq (k : ℤ) (a b : ℂ) (F G : ℍ → ℂ) (z : ℍ) :
    petersson k (a • G) (b • F) z = (conj a * b) * petersson k G F z := by
  simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private theorem boundedAtInfty_mul_const (a : ℂ) {F : ℍ → ℂ}
    (h : IsBoundedAtImInfty F) : IsBoundedAtImInfty (fun z => a * F z) := by
  obtain ⟨K, R, hKR⟩ := isBoundedAtImInfty_iff.mp h
  refine isBoundedAtImInfty_iff.mpr ⟨‖a‖ * K, R, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hKR z hz) (norm_nonneg _)

private theorem continuous_cusp_slash {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) (a : GL (Fin 2) ℝ) :
    Continuous ((f.val : ℍ → ℂ) ∣[k] a) :=
  (ModularFormClass.holo (CuspForm.translate f.val a)).continuous

private theorem cusp_rational_slash_integrable {k : ℤ} {N L : ℕ} [NeZero N] [NeZero L]
    {χ : DirichletCharacter ℂ N} (f : CuspFormWithCharacter k N χ) (A : GL (Fin 2) ℚ)
    (hA : 0 < (ratGL A).det.val) :
    IntegrableOn (petersson k ((f.val : ℍ → ℂ) ∣[k] ratGL A)
      ((f.val : ℍ → ℂ) ∣[k] ratGL A)) (peterssonDomain L) := by
  rw [integrable_domain_iff]
  intro q
  let B := A * mapGL ℚ (q.out⁻¹ : SL(2, ℤ))
  have hB : 0 < (ratGL B).det.val := by
    simpa [B, map_mul, ratGL_mapGL, det_mapGL] using hA
  have he (z : ℍ) : petersson k ((f.val : ℍ → ℂ) ∣[k] ratGL A)
        ((f.val : ℍ → ℂ) ∣[k] ratGL A) (q.out⁻¹ • z) =
        petersson k ((f.val : ℍ → ℂ) ∣[k] ratGL B) ((f.val : ℍ → ℂ) ∣[k] ratGL B) z := by
    rw [← petersson_slash_SL]
    simp only [ModularForm.SL_slash, ← SlashAction.slash_mul, B, map_mul, ratGL_mapGL]
    rfl
  simp_rw [he]
  apply integrable_fdo_of_boundedAtInfty _
    (petersson_continuous k (continuous_cusp_slash f _) (continuous_cusp_slash f _))
  have hb (z : ℍ) : petersson k ((f.val : ℍ → ℂ) ∣[k] ratGL B)
        ((f.val : ℍ → ℂ) ∣[k] ratGL B) z =
        ((ratGL B).det.val : ℂ) ^ (k - 2) * petersson k f.val f.val (ratGL B • z) := by
    rw [petersson_slash, abs_of_pos hB, sigma_of_pos _ hB]
  rw [funext hb]
  exact boundedAtInfty_mul_const _ (petersson_cusp_translate_bounded f B hB)

private theorem degeneracy_slash_eq {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) (d : ℕ+) (A : GL (Fin 2) ℚ)
    (hA : 0 < (ratGL A).det.val) :
    degeneracy d f.val ∣[k] ratGL A = (((d : ℕ) : ℂ) ^ (k - 1))⁻¹ •
      ((f.val : ℍ → ℂ) ∣[k] ratGL (dilateMatrix d * A)) := by
  conv_lhs => rw [← inv_smul_smul₀ (a := ((d : ℕ) : ℂ) ^ (k - 1))
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr d.ne_zero)) (degeneracy d f.val)]
  rw [← slash_dilateMatrix, ModularForm.smul_slash, sigma_of_pos _ hA,
    ← SlashAction.slash_mul, map_mul]

private theorem degeneracy_rational_slash_integrable {k : ℤ} {N L : ℕ} [NeZero N] [NeZero L]
    {χ : DirichletCharacter ℂ N} (f : CuspFormWithCharacter k N χ) (d : ℕ+)
    (A : GL (Fin 2) ℚ) (hA : 0 < (ratGL A).det.val) :
    Continuous (degeneracy d f.val ∣[k] ratGL A) ∧
    IntegrableOn (petersson k (degeneracy d f.val ∣[k] ratGL A)
      (degeneracy d f.val ∣[k] ratGL A)) (peterssonDomain L) := by
  rw [degeneracy_slash_eq f d A hA]
  constructor
  · exact continuous_const.smul (continuous_cusp_slash f _)
  · have hD : 0 < (ratGL (dilateMatrix d * A)).det.val := by
      simp only [map_mul, Units.val_mul, dilateMatrix_det]
      exact mul_pos (Nat.cast_pos.mpr d.pos) hA
    rw [funext (petersson_smul_eq k _ _ _ _)]
    exact (cusp_rational_slash_integrable f _ hD).const_mul _

private theorem petersson_mixed_integrable {k : ℤ} {μ : Measure ℍ} {F G : ℍ → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hFF : Integrable (petersson k F F) μ) (hGG : Integrable (petersson k G G) μ) :
    Integrable (petersson k G F) μ := by
  refine (hFF.norm.add hGG.norm).mono'
    (petersson_continuous k hG hF |>.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z => by
    change ‖petersson k G F z‖ ≤ ‖petersson k F F z‖ + ‖petersson k G G z‖
    simp only [petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos z.im_pos]
    rw [← add_mul]
    gcongr
    nlinarith [sq_nonneg (‖F z‖ - ‖G z‖), norm_nonneg (F z), norm_nonneg (G z)]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

private theorem degeneracy_slash_character {k : ℤ} {N C L : ℕ}
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N}
    (f : CuspFormWithCharacter k N (χ.changeLevel hCN)) (d : ℕ+) (hd : (d : ℕ) * N ∣ L)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    degeneracy d f.val ∣[k] γ = χ (γ 1 1 : ZMod C) • degeneracy d f.val := by
  obtain ⟨β, hb, hf⟩ := slash_degeneracy f d hd γ hγ
  rw [hf, dirichlet_on_gamma0, hb]

private noncomputable def slashTrace {I : Type*} [Fintype I] {C : ℕ} (k : ℤ)
    (χ : DirichletCharacter ℂ C) (A : GL (Fin 2) ℚ) (r : I → SL(2, ℤ))
    (F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : I, conj (χ ((r i) 1 1 : ZMod C)) • (F ∣[k] (ratGL A * (r i : GL (Fin 2) ℝ)))

private theorem integral_transversal_trace {I : Type*} [Fintype I] {k : ℤ} {C L : ℕ}
    (χ : DirichletCharacter ℂ C) (H : Subgroup SL(2, ℤ)) (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (r : I → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ H)
    (A : GL (Fin 2) ℚ) (F G : ℍ → ℂ)
    (hG : ∀ i, G ∣[k] r i = χ ((r i) 1 1 : ZMod C) • G)
    (hInt : ∀ i, IntegrableOn (fun z => petersson k G (F ∣[k] ratGL A) (r i • z)) (peterssonDomain L)) :
    (∫ z in ⋃ i, r i • peterssonDomain L, petersson k G (F ∣[k] ratGL A) z) =
      ∫ z in peterssonDomain L, petersson k G (slashTrace k χ A r F) z := by
  rw [integral_iUnion_fintype (s := fun i => r i • peterssonDomain L)
    (fun i => (isOpenMap_smul ((r i : SL(2, ℤ)) : GL (Fin 2) ℝ)) _
      (peterssonDomain_open L) |>.measurableSet)
    (transversal_pieces_disjoint L H hneg r hr hrep) (fun i =>
      ((smul_measure_preserving (r i)).integrableOn_image
        (smul_measurable_embedding (r i)) (f := petersson k G (F ∣[k] ratGL A))).mpr (hInt i))]
  simp_rw [measurePreserving_transversal_piece]
  rw [← integral_finsetSum _ (fun i _ => hInt i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have hi (i : I) : petersson k G (F ∣[k] ratGL A) (r i • z) =
        petersson k G (conj (χ ((r i) 1 1 : ZMod C)) •
          (F ∣[k] (ratGL A * (r i : GL (Fin 2) ℝ)))) z := by
      rw [← petersson_slash_SL, hG i, ModularForm.SL_slash, ← SlashAction.slash_mul]
      simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    simp only [hi]
    simp only [slashTrace, petersson, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.mul_sum, Finset.sum_mul]

private theorem trace_integrable {k : ℤ} {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L]
    {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    (f : CuspFormWithCharacter k N χ) (g : CuspFormWithCharacter k M ψ) (n m : ℕ+)
    (A : GL (Fin 2) ℚ) (hA : 0 < (ratGL A).det.val) (r : SL(2, ℤ)) :
    IntegrableOn (fun z => petersson k (degeneracy m g.val)
      (degeneracy n f.val ∣[k] ratGL A) (r • z)) (peterssonDomain L) := by
  let B := A * mapGL ℚ r
  have hB : 0 < (ratGL B).det.val := by
    simpa [B, map_mul, ratGL_mapGL, det_mapGL] using hA
  have hr : 0 < (ratGL (mapGL ℚ r)).det.val := by simp [ratGL_mapGL, det_mapGL]
  obtain ⟨hf, hff⟩ := degeneracy_rational_slash_integrable (L := L) f n B hB
  obtain ⟨hg, hgg⟩ := degeneracy_rational_slash_integrable (L := L) g m (mapGL ℚ r) hr
  have he (z : ℍ) : petersson k (degeneracy m g.val) (degeneracy n f.val ∣[k] ratGL A) (r • z) =
      petersson k (degeneracy m g.val ∣[k] ratGL (mapGL ℚ r))
        (degeneracy n f.val ∣[k] ratGL B) z := by
    rw [← petersson_slash_SL]
    simp only [ModularForm.SL_slash, ← SlashAction.slash_mul, B, map_mul, ratGL_mapGL]
    rfl
  simp_rw [he]
  exact petersson_mixed_integrable hf hg hff hgg

private theorem upperTrace_eq {k : ℤ} {C L : ℕ} [NeZero C] (p : ℕ+)
    (hpL : (p : ℕ).Coprime L) (hCL : C ∣ L) (χ : DirichletCharacter ℂ C)
    (F : ℍ → ℂ) (hF : ∀ γ ∈ Gamma0 L, F ∣[k] γ = χ (γ 1 1 : ZMod C) • F) :
    slashTrace k χ (heckeMatrix p 0) (upperHeckeRep L p hpL) F = primeOperator k p (χ (p : ℕ)) F := by
  classical
  have hs (j : Fin (p : ℕ)) : conj (χ ((upperHeckeRep L p hpL (some j)) 1 1 : ZMod C)) •
      (F ∣[k] (ratGL (heckeMatrix p 0) * (upperHeckeRep L p hpL (some j) : GL (Fin 2) ℝ))) =
      F ∣[k] ratGL (heckeMatrix p j) := by
    rw [← hecke_upper_some L p hpL j]
    change conj (χ ((1 : ℤ) : ZMod C)) • _ = _
    simp
  have hn : conj (χ ((upperHeckeRep L p hpL none) 1 1 : ZMod C)) •
      (F ∣[k] (ratGL (heckeMatrix p 0) * (upperHeckeRep L p hpL none : GL (Fin 2) ℝ))) =
      χ (p : ℕ) • (F ∣[k] ratGL (dilateMatrix p)) := by
    obtain ⟨β, hβ, hb, he⟩ := hecke_upper_none L p hpL
    have hβF : F ∣[k] (β : GL (Fin 2) ℝ) = χ (β 1 1 : ZMod C) • F := hF β hβ
    have heF : F ∣[k] ratGL (dilateMatrix p) =
        F ∣[k] (ratGL (heckeMatrix p 0) * (upperHeckeRep L p hpL none : GL (Fin 2) ℝ)) := by
      rw [he, SlashAction.slash_mul, hβF, hb, Int.cast_one, map_one, one_smul]
    rw [← heF]
    congr 1
    let γ : SL(2, ℤ) := upperHeckeRep L p hpL none
    have hu := char_conj_mul_eq_one χ ⟨γ, gamma0_le_of_dvd hCL (upperHeckeRep_mem L p hpL none)⟩
    change conj (χ (γ 1 1 : ZMod C)) * χ (γ 1 1 : ZMod C) = 1 at hu
    have hpγ : ((p : ℕ) : ZMod C) * (γ 1 1 : ZMod C) = 1 := by
      have hh := congrArg (fun t : ℤ => (t : ZMod C)) (bezout_prime_level hpL)
      have hL : (L : ZMod C) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hCL
      change ((p : ℕ) : ZMod C) * ((Int.gcdA p L : ℤ) : ZMod C) = 1
      simpa [hL] using hh
    have hpγ' : χ (p : ℕ) * χ (γ 1 1 : ZMod C) = 1 := by
      rw [← map_mul, hpγ, map_one]
    change conj (χ (γ 1 1 : ZMod C)) = χ (p : ℕ)
    calc
      _ = conj (χ (γ 1 1 : ZMod C)) * (χ (p : ℕ) * χ (γ 1 1 : ZMod C)) := by rw [hpγ', mul_one]
      _ = χ (p : ℕ) * (conj (χ (γ 1 1 : ZMod C)) * χ (γ 1 1 : ZMod C)) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [slashTrace, Fintype.sum_option, hn]
  simp_rw [hs, slash_heckeMatrix, slash_dilateMatrix]
  funext z
  simp only [primeOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((p : ℕ) : ℂ)⁻¹ * F (heckeArg p j z)) (p : ℕ)]
  ring

private theorem lowerTrace_eq {k : ℤ} {C L : ℕ} [NeZero (C : ℕ)] (p : ℕ+) [NeZero (p : ℕ)]
    (hpL : (p : ℕ).Coprime L) (hCL : C ∣ L) (χ : DirichletCharacter ℂ C)
    (F : ℍ → ℂ) (hF : ∀ γ ∈ Gamma0 L, F ∣[k] γ = χ (γ 1 1 : ZMod C) • F) :
    χ (p : ℕ) • slashTrace k χ (dilateMatrix p) (lowerHeckeRep L p) F = primeOperator k p (χ (p : ℕ)) F := by
  classical
  have hL : (L : ZMod C) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hCL
  have hs (j : Fin (p : ℕ)) : χ (p : ℕ) • (conj (χ ((lowerHeckeRep L p (some j)) 1 1 : ZMod C)) •
      (F ∣[k] (ratGL (dilateMatrix p) * (lowerHeckeRep L p (some j) : GL (Fin 2) ℝ)))) =
      F ∣[k] ratGL (heckeMatrix p j) := by
    obtain ⟨β, hβ, hb, he⟩ := hecke_lower_some L p hpL j
    have hβF : F ∣[k] (β : GL (Fin 2) ℝ) = χ (β 1 1 : ZMod C) • F := hF β hβ
    have heF : F ∣[k] ratGL (heckeMatrix p j) =
        (χ (p : ℕ) • F) ∣[k] (ratGL (dilateMatrix p) *
          (lowerHeckeRep L p (some j) : GL (Fin 2) ℝ)) := by
      rw [he, SlashAction.slash_mul, hβF, hb, Int.cast_natCast]
    rw [heF]
    have hγ : ((lowerHeckeRep L p (some j)) 1 1 : ZMod C) = 1 := by
      change ((1 + (L : ℤ) * lowerHeckeParam L p j : ℤ) : ZMod C) = 1
      simp [hL]
    have hpos : 0 < (ratGL (dilateMatrix p) * mapGL ℝ (lowerHeckeRep L p (some j))).det.val := by
      rw [map_mul, Units.val_mul, dilateMatrix_det, det_mapGL, Units.val_one, mul_one]
      exact Nat.cast_pos.mpr p.pos
    rw [hγ, map_one, map_one, one_smul, ModularForm.smul_slash]
    rw [sigma_of_pos (ratGL (dilateMatrix p) * (lowerHeckeRep L p (some j) : GL (Fin 2) ℝ)) hpos]
  rw [slashTrace, Fintype.sum_option, smul_add, Finset.smul_sum]
  simp_rw [hs, slash_heckeMatrix]
  change χ (p : ℕ) • (conj (χ (((1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod C)) •
    (F ∣[k] (ratGL (dilateMatrix p) * ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ)))) + _ = _
  rw [show (1 : SL(2, ℤ)) 1 1 = 1 by simp, Int.cast_one, map_one, map_one, one_smul,
    show ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 from map_one (mapGL ℝ), mul_one, slash_dilateMatrix]
  funext z
  simp only [primeOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((p : ℕ) : ℂ)⁻¹ * F (heckeArg p j z)) (p : ℕ)]
  ring

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

private theorem char_conj_prime {C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C)
    (p : ℕ) (hpC : p.Coprime C) : conj (χ (p : ZMod C)) * χ (p : ZMod C) = 1 := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hpC
  let v : (ZMod C)ˣ →* ℂ := χ.toMonoidHom.comp (Units.coeHom (ZMod C))
  have hv : ‖v u‖ = 1 := (v.isOfFinOrder (isOfFinOrder_of_finite u)).norm_eq_one
  rw [← hu]
  change conj (v u) * v u = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
  simp

-- The two coset traces give adjoint operators after changing variables by diag(1,p).
private theorem hecke_adjoint {k : ℤ} {N M C L : ℕ} [NeZero N] [NeZero M] [NeZero C] [NeZero L]
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N} {hCM : C ∣ M}
    (f : CuspFormWithCharacter k N (χ.changeLevel hCN))
    (g : CuspFormWithCharacter k M (χ.changeLevel hCM))
    (n m p : ℕ+) (hp : (p : ℕ).Prime) (hpL : (p : ℕ).Coprime L)
    (hn : (n : ℕ) * N ∣ L) (hm : (m : ℕ) * M ∣ L) :
    let T := primeOperator k p (χ (p : ℕ))
    let F := degeneracy n f.val
    let G := degeneracy m g.val
    peterssonPairing k L (T F) G = peterssonPairing k L F (conj (χ (p : ℕ)) • T G) := by
  classical
  dsimp only
  letI : Fact (p : ℕ).Prime := ⟨hp⟩
  letI : NeZero (p : ℕ) := ⟨p.ne_zero⟩
  let F := degeneracy n f.val
  let G := degeneracy m g.val
  let E := ratGL (heckeMatrix p 0)
  let D := ratGL (dilateMatrix p)
  let H := upperHeckeSubgroup L p
  let K := lowerHeckeSubgroup L p
  let r := upperHeckeRep L p hpL
  let s := lowerHeckeRep L p
  let U := ⋃ i, r i • peterssonDomain L
  let V := ⋃ i, s i • peterssonDomain L
  have hCL : C ∣ L := hCN.trans ((dvd_mul_left _ _).trans hn)
  have hF := degeneracy_slash_character f n hn
  have hG := degeneracy_slash_character g m hm
  have hneg (d : ℕ) : (-1 : SL(2, ℤ)) ∈ Gamma0 d := by rw [Gamma0_mem]; simp
  have hnegu : (-1 : SL(2, ℤ)) ∈ H := ⟨hneg L, by simp⟩
  have hnegl : (-1 : SL(2, ℤ)) ∈ K := ⟨hneg L, hneg p⟩
  have hU : IsFundamentalDomain (effectiveSL H) U volume :=
    transversal_fd L H (fun _ h => h.1) hnegu r (upperHeckeRep_mem L p hpL)
      (upperHeckeRep_unique L p hpL)
  have hV : IsFundamentalDomain (effectiveSL K) V volume :=
    transversal_fd L K (fun _ h => h.1) hnegl s (lowerHeckeRep_mem L p)
      (lowerHeckeRep_unique L p hpL)
  have hEU : IsFundamentalDomain (effectiveSL K) (E • U) volume := by
    apply conjugate_fd E U hU
    · intro γ hγ
      obtain ⟨δ, hδ, _, he⟩ := hecke_conjugate_forward L p γ hγ
      exact ⟨δ, hδ, he⟩
    · intro δ hδ
      obtain ⟨γ, hγ, _, he, _⟩ := hecke_conjugate_backward L p hpL δ hδ
      exact ⟨γ, hγ, he⟩
  have hInv (a : effectiveSL K) (z : ℍ) :
      petersson k (G ∣[k] D) F (a • z) = petersson k (G ∣[k] D) F z := by
    obtain ⟨δ, hδ, ha⟩ := effectiveSL_smul a
    obtain ⟨γ, hγ, hb, _, he⟩ := hecke_conjugate_backward L p hpL δ hδ
    have hG' : (G ∣[k] D) ∣[k] δ = χ (δ 1 1 : ZMod C) • (G ∣[k] D) := by
      rw [ModularForm.SL_slash, ← SlashAction.slash_mul, he, SlashAction.slash_mul,
        ← ModularForm.SL_slash, hG γ hγ.1, hb, ModularForm.smul_slash, sigma_of_pos]
      rw [dilateMatrix_det]
      exact Nat.cast_pos.mpr p.pos
    have hχ := char_conj_mul_eq_one χ ⟨δ, gamma0_le_of_dvd hCL hδ.1⟩
    change conj (χ (δ 1 1 : ZMod C)) * χ (δ 1 1 : ZMod C) = 1 at hχ
    rw [ha, ← petersson_slash_SL, hG', hF δ hδ.1, petersson_smul_eq, hχ, one_mul]
  have hUpper := integral_transversal_trace χ H hnegu r (upperHeckeRep_mem L p hpL)
    (upperHeckeRep_unique L p hpL) (heckeMatrix p 0) F G
    (fun i => hG (r i) (upperHeckeRep_mem L p hpL i))
    (fun i => trace_integrable f g n m _ (by rw [heckeMatrix_det]; exact Nat.cast_pos.mpr p.pos) (r i))
  have hLower := integral_transversal_trace χ K hnegl s (lowerHeckeRep_mem L p)
    (lowerHeckeRep_unique L p hpL) (dilateMatrix p) G F
    (fun i => hF (s i) (lowerHeckeRep_mem L p i))
    (fun i => trace_integrable g f m n _ (by rw [dilateMatrix_det]; exact Nat.cast_pos.mpr p.pos) (s i))
  letI := effectiveSL_countable K
  have hSub : (∫ z in E • U, petersson k (G ∣[k] D) F z) =
      ∫ z in U, petersson k G (F ∣[k] E) z := by
    change (∫ z in (fun x : ℍ => E • x) '' U, petersson k (G ∣[k] D) F z) = _
    rw [(measurePreserving_smul E volume).setIntegral_image_emb (measurableEmbedding_const_smul E)]
    exact integral_congr_ae (Filter.Eventually.of_forall (petersson_hecke_substitution k p F G))
  have hUpper' := upperTrace_eq p hpL hCL χ F hF
  have hLower' := lowerTrace_eq p hpL hCL χ G hG
  have hLower'' : slashTrace k χ (dilateMatrix p) s G =
      conj (χ (p : ℕ)) • primeOperator k p (χ (p : ℕ)) G := by
    rw [← hLower', smul_smul, char_conj_prime χ p (hpL.coprime_dvd_right hCL), one_smul]
  have integral_swap (S : Set ℍ) (A B : ℍ → ℂ) :
      (∫ z in S, petersson k A B z) = conj (∫ z in S, petersson k B A z) := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall (petersson_symm k B A))
  change ((Gamma0 L).index : ℂ)⁻¹ *
    (∫ z in peterssonDomain L, petersson k G (primeOperator k p (χ (p : ℕ)) F) z) =
    ((Gamma0 L).index : ℂ)⁻¹ * (∫ z in peterssonDomain L,
      petersson k (conj (χ (p : ℕ)) • primeOperator k p (χ (p : ℕ)) G) F z)
  congr 1
  rw [← hUpper', ← hUpper, ← hSub, hEU.setIntegral_eq hV hInv,
    integral_swap V (G ∣[k] D) F, hLower, ← integral_swap, hLower'']

end

private theorem pairing_of_distinct_good_eigenvalues {k : ℤ} {N M C : ℕ+}
    {χ : DirichletCharacter ℂ C} {hCN : (C : ℕ) ∣ (N : ℕ)} {hCM : (C : ℕ) ∣ (M : ℕ)}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)}
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    (hf : IsNewform f) (hg : IsNewform g) (n m p : ℕ+) (hp : (p : ℕ).Prime)
    (hgood : ¬ (p : ℕ) ∣ ((n : ℕ) * (N : ℕ) * ((m : ℕ) * (M : ℕ))))
    (hdistinct : fourierCoeff f.val p ≠ fourierCoeff g.val p) :
    let L := (n : ℕ) * (N : ℕ) * ((m : ℕ) * (M : ℕ))
    let F := degeneracy n f.val
    let G := degeneracy m g.val
    peterssonPairing k L F G = 0 := by
  dsimp only
  let L := (n : ℕ) * (N : ℕ) * ((m : ℕ) * (M : ℕ))
  have hcop {D : ℕ} (hD : D ∣ L) : (p : ℕ).Coprime D :=
    (hp.coprime_iff_not_dvd.mpr hgood).coprime_dvd_right hD
  have hN : (N : ℕ) ∣ L := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hM : (M : ℕ) ∣ L := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hn : (n : ℕ) ∣ L := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hm : (m : ℕ) ∣ L := (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  letI : NeZero (C : ℕ) := ⟨C.ne_zero⟩
  letI : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  letI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  letI : NeZero L := ⟨by dsimp [L]; positivity⟩
  have hGG := petersson_degeneracy_self_ne_zero hg m (dvd_mul_left _ _ : (m : ℕ) * (M : ℕ) ∣ L)
  have hχ {D : ℕ} (hCD : (C : ℕ) ∣ D) (hD : D ∣ L) :
      χ.changeLevel hCD (p : ℕ) = χ (p : ℕ) := by
    exact_mod_cast χ.changeLevel_eq_cast_of_dvd' hCD (a := (p : ℤ)) (hcop hD).isCoprime
  have hF := primeOperator_eigen hf p n hp (hp.coprime_iff_not_dvd.mp (hcop hn))
  have hG := primeOperator_eigen hg p m hp (hp.coprime_iff_not_dvd.mp (hcop hm))
  rw [hχ hCN hN] at hF
  rw [hχ hCM hM] at hG
  have hpL := hp.coprime_iff_not_dvd.mpr hgood
  have hnL : (n : ℕ) * (N : ℕ) ∣ L := dvd_mul_right _ _
  have hmL : (m : ℕ) * (M : ℕ) ∣ L := dvd_mul_left _ _
  have hAdjFG := hecke_adjoint f g n m p hp hpL hnL hmL
  have hAdjGG := hecke_adjoint g g m m p hp hpL hmL hmL
  exact pairing_of_adjoint_eigenvectors k L _ _ _ _ _ _ hF hG hdistinct hGG hAdjFG hAdjGG

section

open Matrix Matrix.SpecialLinearGroup

private theorem rescale_translate_of_supported {F : ℍ → ℂ} {a : ℕ → ℂ}
    (p : ℕ+) (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (hSupport : ∀ r : ℕ, ¬ (p : ℕ) ∣ r → a r = 0) (j : ℕ) (z : ℍ) :
    F (heckeArg p j z) = F (heckeArg p 0 z) := by
  refine ((hF (heckeArg p j z)).congr_fun ?_).unique (hF (heckeArg p 0 z))
  intro r
  by_cases hr : (p : ℕ) ∣ r
  · have he : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℕ)) = 1 :=
      (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff p.ne_zero).mpr hr
    simp [qParam_heckeArg_pow, he]
  · simp [hSupport r hr]

private def translationSL (j : ℤ) : SL(2, ℤ) := ⟨!![1, j; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem translationSL_mem (L : ℕ) (j : ℤ) : translationSL j ∈ Gamma0 L := by
  rw [Gamma0_mem]
  change ((0 : ℤ) : ZMod L) = 0
  simp

private theorem upper_subgroup_translation_factor (L p : ℕ) [Fact p.Prime]
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    ∃ (i j : ℕ), translationSL i * γ * (translationSL j)⁻¹ ∈ upperHeckeSubgroup L p := by
  have htop (g : SL(2, ℤ)) (hg : g ∈ Gamma0 L) (ha : (g 0 0 : ZMod p) ≠ 0) :
      ∃ j : ℕ, g * (translationSL j)⁻¹ ∈ upperHeckeSubgroup L p := by
    let a := (g 0 0 : ZMod p)
    let b := (g 0 1 : ZMod p)
    let j := (b / a).val
    refine ⟨j, mul_mem hg (inv_mem (translationSL_mem L j)), ?_⟩
    rw [sl_mul_inv_01]
    change ((1 * g 0 1 - g 0 0 * (j : ℤ) : ℤ) : ZMod p) = 0
    push_cast
    change 1 * b - a * (j : ZMod p) = 0
    rw [one_mul, show (j : ZMod p) = b / a from ZMod.natCast_zmod_val _,
      mul_comm a, div_mul_cancel₀ _ ha, sub_self]
  by_cases ha : (γ 0 0 : ZMod p) = 0
  · have hc : (γ 1 0 : ZMod p) ≠ 0 := by
      intro hc
      have hd := congrArg (fun x : ℤ => (x : ZMod p)) γ.property
      rw [Matrix.det_fin_two] at hd
      push_cast at hd
      simp [ha, hc] at hd
    have htop' : (((translationSL 1 * γ) 0 0 : ℤ) : ZMod p) ≠ 0 := by
      rw [sl_mul_entry]
      change ((1 * γ 0 0 + 1 * γ 1 0 : ℤ) : ZMod p) ≠ 0
      simpa [ha] using hc
    obtain ⟨j, hj⟩ := htop _ (mul_mem (translationSL_mem L 1) hγ) htop'
    exact ⟨1, j, hj⟩
  · obtain ⟨j, hj⟩ := htop γ hγ ha
    have hz : translationSL 0 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact ⟨0, j, by simpa [hz] using hj⟩

private theorem slash_character_of_upper_and_translation {k : ℤ} {C L p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (F : ℍ → ℂ)
    (hH : ∀ β ∈ upperHeckeSubgroup L p, F ∣[k] β = χ (β 1 1 : ZMod C) • F)
    (hT : ∀ j : ℕ, F ∣[k] translationSL j = F) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    F ∣[k] γ = χ (γ 1 1 : ZMod C) • F := by
  obtain ⟨i, j, hβ⟩ := upper_subgroup_translation_factor L p γ hγ
  let β := translationSL i * γ * (translationSL j)⁻¹
  have hL : (γ 1 0 : ZMod C) = 0 := Gamma0_mem.mp (gamma0_le_of_dvd hCL hγ)
  have hb : (β 1 1 : ZMod C) = (γ 1 1 : ZMod C) := by
    let α := translationSL i * γ
    have h0 : α 1 0 = γ 1 0 := by
      rw [sl_mul_entry]
      change 0 * γ 0 0 + 1 * γ 1 0 = γ 1 0
      simp
    have h1 : α 1 1 = γ 1 1 := by
      rw [sl_mul_entry]
      change 0 * γ 0 1 + 1 * γ 1 1 = γ 1 1
      simp
    change ((α * (translationSL j)⁻¹) 1 1 : ZMod C) = _
    rw [sl_mul_entry]
    change ((α 1 0 * (translationSL j).val.adjugate 0 1 +
      α 1 1 * (translationSL j).val.adjugate 1 1 : ℤ) : ZMod C) = _
    simp [Matrix.adjugate_fin_two, translationSL, h0, h1, hL]
  have hφ : β * translationSL j = translationSL i * γ := by simp [β, mul_assoc]
  have hs (c : ℂ) : (c • F) ∣[k] translationSL j = c • F := by
    have hpos : 0 < ((translationSL j : GL (Fin 2) ℝ)).det.val := by
      change 0 < (mapGL ℝ (translationSL j)).det.val
      simp
    calc
      (c • F) ∣[k] translationSL j = c • (F ∣[k] translationSL j) := by
        simp only [ModularForm.SL_slash, ModularForm.smul_slash, sigma_of_pos _ hpos]
      _ = c • F := by rw [hT]
  calc
    F ∣[k] γ = (F ∣[k] translationSL i) ∣[k] γ := by rw [hT]
    _ = F ∣[k] (translationSL i * γ) := (SlashAction.slash_mul _ _ _ _).symm
    _ = (F ∣[k] β) ∣[k] translationSL j := by rw [← hφ, SlashAction.slash_mul]
    _ = χ (γ 1 1 : ZMod C) • F := by rw [hH β hβ, hs, hb]

private theorem rescale_slash_translation {k : ℤ} {F : ℍ → ℂ} {a : ℕ → ℂ}
    (p : ℕ+) (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (hSupport : ∀ r : ℕ, ¬ (p : ℕ) ∣ r → a r = 0) (j : ℕ) :
    (F ∣[k] ratGL (heckeMatrix p 0)) ∣[k] translationSL j = F ∣[k] ratGL (heckeMatrix p 0) := by
  funext z
  have hden : denom (translationSL j) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [translationSL]
  have hArg : heckeArg p 0 (translationSL j • z) = heckeArg p j z := by
    apply UpperHalfPlane.ext
    change ((↑(translationSL j • z) : ℂ) + (0 : ℕ)) / (p : ℕ) = ((z : ℂ) + j) / (p : ℕ)
    rw [coe_specialLinearGroup_apply]
    simp [translationSL]
  rw [ModularForm.SL_slash_apply, slash_heckeMatrix, hden, _root_.one_zpow, mul_one]
  change ((p : ℕ) : ℂ)⁻¹ * F (heckeArg p 0 (translationSL j • z)) =
    ((p : ℕ) : ℂ)⁻¹ * F (heckeArg p 0 z)
  rw [hArg, rescale_translate_of_supported p hF hSupport j z]

private theorem rescale_slash_character_of_support {k : ℤ} {C L : ℕ} (p : ℕ+)
    (hp : (p : ℕ).Prime) (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (F : ℍ → ℂ) (a : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => a r * Function.Periodic.qParam 1 z ^ r) (F z))
    (hSupport : ∀ r : ℕ, ¬ (p : ℕ) ∣ r → a r = 0)
    (hΓ : ∀ δ ∈ Gamma0 ((p : ℕ) * L), F ∣[k] δ = χ (δ 1 1 : ZMod C) • F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    (F ∣[k] ratGL (heckeMatrix p 0)) ∣[k] γ = χ (γ 1 1 : ZMod C) • (F ∣[k] ratGL (heckeMatrix p 0)) := by
  letI : Fact (p : ℕ).Prime := ⟨hp⟩
  let E := ratGL (heckeMatrix p 0)
  refine slash_character_of_upper_and_translation (p := (p : ℕ)) χ hCL _ ?_
    (rescale_slash_translation p hF hSupport) γ hγ
  intro β hβ
  obtain ⟨δ, _, hb, he⟩ := hecke_conjugate_forward L p β hβ
  have hδ10 : δ 1 0 = (p : ℤ) * β 1 0 := by
    have h := congrArg (fun A : GL (Fin 2) ℝ => (↑A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) he
    change (((δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      (↑E : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = ((↑E : Matrix (Fin 2) (Fin 2) ℝ) *
      ((β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 at h
    rw [sl_real_matrix, sl_real_matrix] at h
    simp [E, heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h
    exact_mod_cast h
  have hδ : δ ∈ Gamma0 ((p : ℕ) * L) := by
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hβ.1)
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hδ10, hu]
    exact ⟨u, by push_cast; ring⟩
  have hpos : 0 < E.det.val := by rw [heckeMatrix_det]; exact Nat.cast_pos.mpr p.pos
  calc
    (F ∣[k] E) ∣[k] β = F ∣[k] (E * (β : GL (Fin 2) ℝ)) := by
      rw [ModularForm.SL_slash, SlashAction.slash_mul]
    _ = (F ∣[k] δ) ∣[k] E := by rw [← he, SlashAction.slash_mul, ModularForm.SL_slash]
    _ = χ (β 1 1 : ZMod C) • (F ∣[k] E) := by
      rw [hΓ δ hδ, hb, ModularForm.smul_slash, sigma_of_pos E hpos]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

-- Support on multiples of p makes the rescaled function invariant under translation.
private theorem supported_cuspform_descends {k : ℤ} {C L : ℕ} [NeZero L]
    (p : ℕ+) (hp : (p : ℕ).Prime) (χ : DirichletCharacter ℂ C) (hCL : C ∣ L)
    (f : CuspFormWithCharacter k ((p : ℕ) * L)
      (χ.changeLevel (hCL.trans (dvd_mul_left L (p : ℕ)))))
    (hSupport : ∀ r : ℕ, ¬ (p : ℕ) ∣ r → fourierCoeff f.val r = 0) :
    ∃ g : CuspFormWithCharacter k L (χ.changeLevel hCL), degeneracy p g.val = f.val := by
  letI : NeZero ((p : ℕ) * L) := ⟨mul_ne_zero p.ne_zero (NeZero.ne L)⟩
  let E := ratGL (heckeMatrix p 0)
  let F := (f.val : ℍ → ℂ) ∣[k] E
  have hF : ∀ z : ℍ, HasSum (fun r => fourierCoeff f.val r *
      Function.Periodic.qParam 1 z ^ r) (f.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f
  have hΓ (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 ((p : ℕ) * L)) :
      (f.val : ℍ → ℂ) ∣[k] δ = χ (δ 1 1 : ZMod C) • (f.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using f.property ⟨δ, hδ⟩
  have hs (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
      F ∣[k] γ = χ (γ 1 1 : ZMod C) • F :=
    rescale_slash_character_of_support p hp χ hCL f.val _ hF hSupport hΓ γ hγ
  let g₀ : CuspForm (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k :=
    { toFun := F
      slash_action_eq' := by
        intro A hA
        obtain ⟨γ, hγ, rfl⟩ := hA
        obtain ⟨_, h11, h10⟩ := (Gamma1_mem L γ).mp hγ
        have hc : (γ 1 1 : ZMod C) = 1 := by
          have h := congrArg (ZMod.castHom hCL (ZMod C)) h11
          rw [map_one] at h
          simpa only [ZMod.castHom_apply, ZMod.cast_intCast hCL] using h
        have he := hs γ (Gamma0_mem.mpr h10)
        rw [hc, map_one, one_smul] at he
        exact he
      holo' := (ModularFormClass.holo f.val).slash k E
      zero_at_cusps' := by
        intro c hc
        have hc' : IsCusp (E • c) (↑(Gamma1 ((p : ℕ) * L)) : Subgroup (GL (Fin 2) ℝ)) := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
          obtain ⟨c', rfl⟩ := hc
          exact ⟨heckeMatrix p 0 • c', by simp [E, ← Rat.coe_castHom, OnePoint.map_smul]⟩
        exact OnePoint.IsZeroAt.smul_iff.mp (CuspFormClass.zero_at_cusps f.val hc') }
  let g : CuspFormWithCharacter k L (χ.changeLevel hCL) :=
    ⟨((p : ℕ) : ℂ) • g₀, fun γ => by
      rw [dirichlet_on_gamma0]
      have hpos : 0 < (mapGL ℝ (γ : SL(2, ℤ))).det.val := by simp
      change (((p : ℕ) : ℂ) • F) ∣[k] (γ : SL(2, ℤ)) =
        χ ((γ : SL(2, ℤ)) 1 1 : ZMod C) • (((p : ℕ) : ℂ) • F)
      change (((p : ℕ) : ℂ) • F) ∣[k] mapGL ℝ (γ : SL(2, ℤ)) = _
      rw [ModularForm.smul_slash, sigma_of_pos _ hpos]
      change ((p : ℕ) : ℂ) • (F ∣[k] (γ : SL(2, ℤ))) = _
      rw [hs γ γ.property, smul_comm]⟩
  refine ⟨g, ?_⟩
  funext z
  let w : ℍ := ⟨(p : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos
      (Nat.cast_pos.mpr p.pos : 0 < ((p : ℕ) : ℝ)) z.im_pos⟩
  change ((p : ℕ) : ℂ) * ((f.val : ℍ → ℂ) ∣[k] ratGL (heckeMatrix p 0)) w = f.val z
  have hw : heckeArg p 0 w = z := by
    apply UpperHalfPlane.ext
    change (((p : ℕ) : ℂ) * (z : ℂ) + (0 : ℕ)) / (p : ℕ) = (z : ℂ)
    simp [mul_div_cancel_left₀, Nat.cast_ne_zero.mpr p.ne_zero]
  rw [slash_heckeMatrix]
  change ((p : ℕ) : ℂ) * (((p : ℕ) : ℂ)⁻¹ * f.val (heckeArg p 0 w)) = f.val z
  rw [hw, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.ne_zero), one_mul]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private def cuspData (k : ℤ) (F : ℍ → ℂ) : Prop :=
  MDiff F ∧ ∀ c : OnePoint ℝ,
    IsCusp c (↑(Gamma1 1) : Subgroup (GL (Fin 2) ℝ)) → c.IsZeroAt F k

private theorem cuspData_of_form {k : ℤ} {L : ℕ} [NeZero L]
    {ψ : DirichletCharacter ℂ L} (f : CuspFormWithCharacter k L ψ) :
    cuspData k f.val :=
  ⟨ModularFormClass.holo f.val, fun c hc => CuspFormClass.zero_at_cusps f.val (by
    rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, ←
      Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (𝒢 := (↑(Gamma1 1) : Subgroup (GL (Fin 2) ℝ)))])⟩

private theorem cuspData_slash {k : ℤ} {F : ℍ → ℂ} (hF : cuspData k F)
    (A : GL (Fin 2) ℚ) : cuspData k (F ∣[k] ratGL A) := by
  refine ⟨hF.1.slash k _, fun c hc => OnePoint.IsZeroAt.smul_iff.mp (hF.2 _ ?_)⟩
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨c', rfl⟩ := hc
  exact ⟨A • c', by simp [← Rat.coe_castHom, OnePoint.map_smul]⟩

private theorem cuspData_smul {k : ℤ} {F : ℍ → ℂ} (hF : cuspData k F) (a : ℂ) :
    cuspData k (a • F) := by
  refine ⟨?_, fun c hc => ?_⟩
  · change MDiff (fun z => a * F z)
    have ha : MDiff (fun _ : ℍ => a) := mdifferentiable_const
    exact ha.mul hF.1
  · intro A hA
    rw [ModularForm.smul_slash]
    change Filter.Tendsto (fun z : ℍ => (UpperHalfPlane.σ A a) • (F ∣[k] A) z) atImInfty (nhds 0)
    simpa only [smul_zero] using (hF.2 c hc A hA).const_smul (UpperHalfPlane.σ A a)

private theorem cuspData_add {k : ℤ} {F G : ℍ → ℂ}
    (hF : cuspData k F) (hG : cuspData k G) : cuspData k (F + G) :=
  ⟨hF.1.add hG.1, fun c hc => (hF.2 c hc).add (hG.2 c hc)⟩

private theorem cuspData_zero (k : ℤ) : cuspData k 0 := by
  refine ⟨mdifferentiable_const, fun c hc A hA => ?_⟩
  unfold IsZeroAtImInfty Filter.ZeroAtFilter
  convert (tendsto_const_nhds : Filter.Tendsto (fun _ : ℍ => (0 : ℂ)) _ _) using 1
  funext z
  simp [ModularForm.slash_def]

private theorem cuspData_sum {ι : Type*} {k : ℤ} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, cuspData k (F i)) : cuspData k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cuspData_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cuspData_add (hF _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hF _ (Finset.mem_insert_of_mem hi))

private theorem cuspData_degeneracy {k : ℤ} {F : ℍ → ℂ} (hF : cuspData k F) (a : ℕ+) :
    cuspData k (degeneracy a F) := by
  have h := cuspData_smul (cuspData_slash hF (dilateMatrix a))
    (((a : ℕ) : ℂ) ^ (k - 1))⁻¹
  rwa [slash_dilateMatrix, smul_smul, inv_mul_cancel₀
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr a.ne_zero)), one_smul] at h

private def bundleCusp {k : ℤ} {C L : ℕ} [NeZero L]
    (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (F : ℍ → ℂ)
    (hF : cuspData k F)
    (hΓ : ∀ γ ∈ Gamma0 L, F ∣[k] γ = χ (γ 1 1 : ZMod C) • F) :
    CuspFormWithCharacter k L (χ.changeLevel hCL) :=
  ⟨{ toFun := F
     slash_action_eq' := by
       intro A hA
       obtain ⟨γ, hγ, rfl⟩ := hA
       obtain ⟨_, h11, h10⟩ := (Gamma1_mem L γ).mp hγ
       have hc : (γ 1 1 : ZMod C) = 1 := by
         have h := congrArg (ZMod.castHom hCL (ZMod C)) h11
         rw [map_one] at h
         simpa only [ZMod.castHom_apply, ZMod.cast_intCast hCL] using h
       have he := hΓ γ (Gamma0_mem.mpr h10)
       rw [hc, map_one, one_smul] at he
       exact he
     holo' := hF.1
     zero_at_cusps' := fun {c} hc => hF.2 c (by
       rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
       exact hc) },
    fun γ => by
      rw [dirichlet_on_gamma0]
      change F ∣[k] (γ : SL(2, ℤ)) = χ ((γ : SL(2, ℤ)) 1 1 : ZMod C) • F
      exact hΓ γ γ.property⟩

private theorem char_entry_mul {C L : ℕ} (χ : DirichletCharacter ℂ C) (hCL : C ∣ L)
    {a b : SL(2, ℤ)} (ha : a ∈ Gamma0 L) :
    χ ((a * b) 1 1 : ZMod C) = χ (a 1 1 : ZMod C) * χ (b 1 1 : ZMod C) := by
  have hc := Gamma0_mem.mp (gamma0_le_of_dvd hCL ha)
  rw [sl_mul_entry, Int.cast_add, Int.cast_mul, Int.cast_mul, hc, zero_mul, zero_add, map_mul]

private theorem char_entry_unit {C L : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C)
    (hCL : C ∣ L) {a : SL(2, ℤ)} (ha : a ∈ Gamma0 L) :
    conj (χ (a 1 1 : ZMod C)) * χ (a 1 1 : ZMod C) = 1 :=
  char_conj_mul_eq_one χ ⟨a, gamma0_le_of_dvd hCL ha⟩

private theorem slash_sum_GL {ι : Type*} (s : Finset ι) (k : ℤ)
    (A : GL (Fin 2) ℝ) (F : ι → ℍ → ℂ) :
    (∑ i ∈ s, F i) ∣[k] A = ∑ i ∈ s, F i ∣[k] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, SlashAction.add_slash, ih]

private theorem slashTrace_modular {ι : Type*} [Fintype ι] {k : ℤ} {C L : ℕ}
    [NeZero C] (χ : DirichletCharacter ℂ C) (hCL : C ∣ L)
    (H : Subgroup SL(2, ℤ)) (hHL : H ≤ Gamma0 L)
    (r : ι → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ H)
    (A : GL (Fin 2) ℚ) (F : ℍ → ℂ)
    (hF : ∀ γ ∈ H, (F ∣[k] ratGL A) ∣[k] γ = χ (γ 1 1 : ZMod C) • (F ∣[k] ratGL A))
    (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 L) :
    slashTrace k χ A r F ∣[k] δ = χ (δ 1 1 : ZMod C) • slashTrace k χ A r F := by
  classical
  let e (i : ι) := (hrep (r i * δ) (mul_mem (hr i) hδ)).exists.choose
  have he (i : ι) : r i * δ * (r (e i))⁻¹ ∈ H :=
    (hrep (r i * δ) (mul_mem (hr i) hδ)).exists.choose_spec
  have hEi : Function.Injective e := by
    intro i j hij
    have hh := mul_mem (he i) (inv_mem (he j))
    rw [hij] at hh
    have hh' : r i * (r j)⁻¹ ∈ H := by simpa [mul_assoc] using hh
    exact (hrep (r i) (hr i)).unique (by simp) hh'
  let E := Equiv.ofBijective e
    ⟨hEi, Finite.surjective_of_injective hEi⟩
  have hpos : 0 < (mapGL ℝ δ).det.val := by simp
  unfold slashTrace
  rw [ModularForm.SL_slash, slash_sum_GL, Finset.smul_sum]
  apply Fintype.sum_equiv E
  intro i
  let γ := r i * δ * (r (e i))⁻¹
  have hγ : γ ∈ H := he i
  have hprod : γ * r (e i) = r i * δ := by simp [γ, mul_assoc]
  have hc := char_entry_mul χ hCL (hHL hγ) (b := r (e i))
  rw [hprod, char_entry_mul χ hCL (hr i)] at hc
  have hs : (F ∣[k] (ratGL A * (r i : GL (Fin 2) ℝ))) ∣[k] mapGL ℝ δ =
      χ (γ 1 1 : ZMod C) • (F ∣[k] (ratGL A * (r (e i) : GL (Fin 2) ℝ))) := by
    have hmat : (r i : GL (Fin 2) ℝ) * mapGL ℝ δ =
        (γ : GL (Fin 2) ℝ) * (r (e i) : GL (Fin 2) ℝ) := by
      change mapGL ℝ (r i) * mapGL ℝ δ = mapGL ℝ γ * mapGL ℝ (r (e i))
      rw [← map_mul, ← map_mul, hprod]
    rw [← SlashAction.slash_mul, mul_assoc, hmat, ← mul_assoc,
      SlashAction.slash_mul, SlashAction.slash_mul]
    change ((F ∣[k] ratGL A) ∣[k] γ) ∣[k] (r (e i) : GL (Fin 2) ℝ) = _
    rw [hF γ hγ]
    rw [ModularForm.smul_slash, sigma_of_pos]
    · rw [SlashAction.slash_mul]
    · change 0 < (mapGL ℝ (r (e i))).det.val
      simp
  rw [ModularForm.smul_slash]
  erw [sigma_of_pos _ hpos]
  erw [hs]
  rw [smul_smul, smul_smul]
  change (conj (χ (r i 1 1 : ZMod C)) * χ (γ 1 1 : ZMod C)) • _ =
    (χ (δ 1 1 : ZMod C) * conj (χ (r (e i) 1 1 : ZMod C))) • _
  congr 1
  have heI := char_entry_unit χ hCL (hr i)
  have heJ := char_entry_unit χ hCL (hr (e i))
  calc
    _ = conj (χ (r i 1 1 : ZMod C)) *
        (χ (γ 1 1 : ZMod C) * χ (r (e i) 1 1 : ZMod C)) *
        conj (χ (r (e i) 1 1 : ZMod C)) := by
        rw [mul_assoc, mul_assoc (χ (γ 1 1 : ZMod C)), mul_comm (χ (r (e i) 1 1 : ZMod C)),
          heJ, mul_one]
    _ = _ := by rw [← hc, ← mul_assoc, heI, one_mul]

end

section

open Matrix Matrix.SpecialLinearGroup

private def lowerTranslationSL (j : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; j, 1], by simp [Matrix.det_fin_two]⟩

private theorem lowerTranslationSL_mem {L : ℕ} {j : ℤ} (h : (L : ℤ) ∣ j) :
    lowerTranslationSL j ∈ Gamma0 L := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

private def scaledSubgroup (L a s : ℕ) : Subgroup SL(2, ℤ) :=
  upperHeckeSubgroup (L * s) a

private theorem scaledSubgroup_le (L a s : ℕ) : scaledSubgroup L a s ≤ Gamma0 L :=
  fun _ h => gamma0_le_of_dvd (dvd_mul_right L s) h.1

private theorem lower_coset_scaled {p L a s : ℕ} [Fact p.Prime]
    (ha : p.Coprime a) (hs : p.Coprime s) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    ∃ r ∈ scaledSubgroup L a s, γ * r⁻¹ ∈ Gamma0 (p * L) := by
  let c := (γ 1 0 : ℤ)
  let d := (γ 1 1 : ℤ)
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hrchar (x y : ℤ) (hx : ((L * s : ℕ) : ℤ) ∣ x) (hy : (a : ℤ) ∣ y) :
      lowerTranslationSL x * translationSL y ∈ scaledSubgroup L a s := by
    constructor
    · exact mul_mem (lowerTranslationSL_mem hx) (translationSL_mem _ _)
    · rw [sl_mul_entry]
      change ((1 * y + 0 * 1 : ℤ) : ZMod a) = 0
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd y a).mpr hy
  have hinv (x y : ℤ) :
      (γ * (lowerTranslationSL x * translationSL y)⁻¹) 1 0 =
        c * (1 + x * y) - x * d := by
    rw [sl_mul_inv_10, sl_mul_entry, sl_mul_entry]
    change c * (x * y + 1 * 1) - (x * 1 + 1 * 0) * d = _
    ring
  have hsa : (s : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime s p).mpr hs.symm).ne_zero
  have haa : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr ha.symm).ne_zero
  by_cases hc : (c : ZMod p) = 0
  · have hd : (d : ZMod p) ≠ 0 := by
      have he := congrArg (fun x : ℤ => (x : ZMod p)) γ.property
      rw [Matrix.det_fin_two] at he
      push_cast at he
      change (γ 0 0 : ZMod p) * (d : ZMod p) - (γ 0 1 : ZMod p) * (c : ZMod p) = 1 at he
      intro hd
      simp [hc, hd] at he
    let z := ((u : ZMod p) / ((s : ZMod p) * (d : ZMod p))).val
    let x : ℤ := (L * s : ℕ) * (z : ℤ)
    refine ⟨_, hrchar x 0 (dvd_mul_right _ _) (dvd_zero _), ?_⟩
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hinv]
    have hzero : ((u - (s : ℤ) * (z : ℤ) * d : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [show (z : ZMod p) = (u : ZMod p) / ((s : ZMod p) * (d : ZMod p)) from
        ZMod.natCast_zmod_val _]
      rw [mul_comm (s : ZMod p), mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hsa hd), sub_self]
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    refine ⟨w, ?_⟩
    push_cast
    change γ 1 0 * (1 + x * 0) - x * d = _
    rw [hu]
    simp only [x, Nat.cast_mul]
    linear_combination (L : ℤ) * hw
  · have hLa : (L : ZMod p) ≠ 0 := by
      intro hL
      apply hc
      change (γ 1 0 : ZMod p) = 0
      rw [hu, Int.cast_mul, Int.cast_natCast, hL, zero_mul]
    let x : ℤ := (L * s : ℕ)
    have hxp : (x : ZMod p) ≠ 0 := by
      simpa [x] using mul_ne_zero hLa hsa
    let z := (((d : ZMod p) / (c : ZMod p) - (x : ZMod p)⁻¹) / (a : ZMod p)).val
    let y : ℤ := (a : ℤ) * (z : ℤ)
    refine ⟨_, hrchar x y (dvd_refl _) (dvd_mul_right _ _), ?_⟩
    have hy : (y : ZMod p) = (d : ZMod p) / (c : ZMod p) - (x : ZMod p)⁻¹ := by
      dsimp [y]
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        mul_comm, div_mul_cancel₀ _ haa]
    have hpL : p.Coprime L := (ZMod.isUnit_iff_coprime L p).mp (isUnit_iff_ne_zero.mpr hLa) |>.symm
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hinv, Int.natCast_mul]
    apply (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpL)).mul_dvd
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hy]
      field_simp
      <;> ring
    · change (L : ℤ) ∣ c * (1 + x * y) - x * d
      exact dvd_sub (dvd_mul_of_dvd_left ⟨u, hu⟩ _) (dvd_mul_of_dvd_left
        (by dsimp [x]; exact_mod_cast (dvd_mul_right L s)) _)

private theorem upper_coset_scaled {p L a s : ℕ} [Fact p.Prime]
    (ha : p.Coprime a) (hs : p.Coprime s) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    ∃ r ∈ scaledSubgroup L a s, γ * r⁻¹ ∈ upperHeckeSubgroup L p := by
  let A := (γ 0 0 : ZMod p)
  let B := (γ 0 1 : ZMod p)
  have haa : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr ha.symm).ne_zero
  have hsa : (s : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime s p).mpr hs.symm).ne_zero
  have hrchar (x y : ℤ) (hx : ((L * s : ℕ) : ℤ) ∣ x) (hy : (a : ℤ) ∣ y) :
      translationSL y * lowerTranslationSL x ∈ scaledSubgroup L a s := by
    constructor
    · exact mul_mem (translationSL_mem _ _) (lowerTranslationSL_mem hx)
    · rw [sl_mul_entry]
      change ((1 * 0 + y * 1 : ℤ) : ZMod a) = 0
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd y a).mpr hy
  have hinv (x y : ℤ) :
      ((γ * (translationSL y * lowerTranslationSL x)⁻¹) 0 1 : ZMod p) =
        (1 + (x : ZMod p) * (y : ZMod p)) * B - A * (y : ZMod p) := by
    rw [sl_mul_inv_01, sl_mul_entry, sl_mul_entry]
    change (( (1 * 1 + y * x) * γ 0 1 - γ 0 0 * (1 * 0 + y * 1) : ℤ) : ZMod p) = _
    push_cast
    dsimp [A, B]
    ring
  by_cases hA : A = 0
  · have hL : (L : ZMod p) ≠ 0 := by
      intro hL
      obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
      have hC : (γ 1 0 : ZMod p) = 0 := by rw [hu, Int.cast_mul, Int.cast_natCast, hL, zero_mul]
      have he := congrArg (fun i : ℤ => (i : ZMod p)) γ.property
      rw [Matrix.det_fin_two] at he
      push_cast at he
      simp [← show A = (γ 0 0 : ZMod p) from rfl, hA, hC] at he
    let x : ℤ := (L * s : ℕ)
    let j := ((-1 : ZMod p) / ((x : ZMod p) * (a : ZMod p))).val
    let y : ℤ := (a : ℤ) * (j : ℤ)
    have hr := hrchar x y (dvd_refl _) (dvd_mul_right _ _)
    refine ⟨_, hr, mul_mem hγ (inv_mem (scaledSubgroup_le L a s hr)), ?_⟩
    have hxp : (x : ZMod p) ≠ 0 := by simpa [x] using mul_ne_zero hL hsa
    have hy : (x : ZMod p) * (y : ZMod p) = -1 := by
      have hj : (j : ZMod p) = _ := ZMod.natCast_zmod_val (-1 / ((x : ZMod p) * (a : ZMod p)))
      push_cast [y]
      change (x : ZMod p) * ((a : ZMod p) * (j : ZMod p)) = -1
      rw [hj,
        ← mul_assoc, mul_comm, div_mul_cancel₀ _ (mul_ne_zero hxp haa)]
    rw [hinv, hy, hA]
    simp
  · let j := ((B / A) / (a : ZMod p)).val
    let y : ℤ := (a : ℤ) * (j : ℤ)
    have hr := hrchar 0 y (dvd_zero _) (dvd_mul_right _ _)
    refine ⟨_, hr, mul_mem hγ (inv_mem (scaledSubgroup_le L a s hr)), ?_⟩
    have hy : (y : ZMod p) = B / A := by
      dsimp [y]
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        mul_comm, div_mul_cancel₀ _ haa]
    rw [hinv, hy, mul_comm A, div_mul_cancel₀ _ hA]
    simp

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem gamma0_fundamentalDomain (L : ℕ) :
    IsFundamentalDomain (effectiveSL (Gamma0 L)) (peterssonDomain L) volume := by
  have h := transversal_fd L (Gamma0 L) le_rfl (by simp [Gamma0_mem])
    (fun _ : Unit => (1 : SL(2, ℤ))) (fun _ => one_mem _) (by
      intro γ hγ
      exact ⟨(), by simpa using hγ, fun i _ => Subsingleton.elim _ _⟩)
  simpa [Set.iUnion_const] using h

private theorem petersson_character_invariant {k : ℤ} {C L : ℕ} [NeZero C]
    (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (H : Subgroup SL(2, ℤ))
    (hHL : H ≤ Gamma0 L) (F G : ℍ → ℂ)
    (hF : ∀ γ ∈ H, F ∣[k] γ = χ (γ 1 1 : ZMod C) • F)
    (hG : ∀ γ ∈ H, G ∣[k] γ = χ (γ 1 1 : ZMod C) • G)
    (γ : SL(2, ℤ)) (hγ : γ ∈ H) (z : ℍ) :
    petersson k G F (γ • z) = petersson k G F z := by
  rw [← petersson_slash_SL, hF γ hγ, hG γ hγ, petersson_smul_eq,
    char_entry_unit χ hCL (hHL hγ), one_mul]

private theorem hecke_conjugate_back_all (L : ℕ) (p : ℕ+) (δ : SL(2, ℤ))
    (hδ : δ ∈ Gamma0 ((p : ℕ) * L)) :
    ∃ γ ∈ upperHeckeSubgroup L p, γ 1 1 = δ 1 1 ∧
      (δ : GL (Fin 2) ℝ) * ratGL (heckeMatrix p 0) =
        ratGL (heckeMatrix p 0) * (γ : GL (Fin 2) ℝ) := by
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
  let c : ℤ := (L : ℤ) * u
  have hc : δ 1 0 = (p : ℤ) * c := by rw [hu]; simp [c, mul_assoc]
  let γ : SL(2, ℤ) := ⟨!![δ 0 0, (p : ℤ) * δ 0 1; c, δ 1 1], by
    rw [Matrix.det_fin_two]
    change δ 0 0 * δ 1 1 - ((p : ℤ) * δ 0 1) * c = 1
    have h := δ.property
    rw [Matrix.det_fin_two] at h
    change δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 at h
    rw [hc] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h⟩
  have hγ : γ ∈ upperHeckeSubgroup L p := by
    constructor
    · rw [Gamma0_mem]
      change (c : ZMod L) = 0
      simp [c]
    · change (((p : ℤ) * δ 0 1 : ℤ) : ZMod p) = 0
      simp
  refine ⟨γ, hγ, rfl, ?_⟩
  apply Units.ext
  simp only [show ∀ A B : GL (Fin 2) ℝ, ↑(A * B) = (↑A : Matrix (Fin 2) (Fin 2) ℝ) * ↑B from
    fun _ _ => rfl, sl_real_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, heckeMatrix, γ, hc, mul_comm]

private theorem hecke_conjugate_forward_all (L : ℕ) (p : ℕ+) (γ : SL(2, ℤ))
    (hγ : γ ∈ upperHeckeSubgroup L p) :
    ∃ δ ∈ Gamma0 ((p : ℕ) * L), δ 1 1 = γ 1 1 ∧
      (δ : GL (Fin 2) ℝ) * ratGL (heckeMatrix p 0) =
        ratGL (heckeMatrix p 0) * (γ : GL (Fin 2) ℝ) := by
  obtain ⟨δ, _, hb, he⟩ := hecke_conjugate_forward L p γ hγ
  have hδ10 : δ 1 0 = (p : ℤ) * γ 1 0 := by
    have h := congrArg (fun A : GL (Fin 2) ℝ => (↑A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) he
    change (((δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      (↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 =
      ((↑(ratGL (heckeMatrix p 0)) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 at h
    rw [sl_real_matrix, sl_real_matrix] at h
    simp [heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h
    exact_mod_cast h
  refine ⟨δ, ?_, hb, he⟩
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ.1)
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hδ10, hu]
  exact ⟨u, by push_cast; ring⟩

private theorem primeRescale_modular {k : ℤ} {C L : ℕ} (χ : DirichletCharacter ℂ C)
    (p : ℕ+) (F : ℍ → ℂ)
    (hF : ∀ γ ∈ Gamma0 ((p : ℕ) * L), F ∣[k] γ = χ (γ 1 1 : ZMod C) • F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ upperHeckeSubgroup L p) :
    (F ∣[k] ratGL (heckeMatrix p 0)) ∣[k] γ =
      χ (γ 1 1 : ZMod C) • (F ∣[k] ratGL (heckeMatrix p 0)) := by
  obtain ⟨δ, hδ, hb, he⟩ := hecke_conjugate_forward_all L p γ hγ
  have hpos : 0 < (ratGL (heckeMatrix p 0)).det.val := by rw [heckeMatrix_det]; exact Nat.cast_pos.mpr p.pos
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, ← he, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hF δ hδ, hb, ModularForm.smul_slash, sigma_of_pos _ hpos]

private def primeTraceGroup (L : ℕ) (p : ℕ+) (upper : Bool) : Subgroup SL(2, ℤ) :=
  if upper then upperHeckeSubgroup L p else Gamma0 ((p : ℕ) * L)

private noncomputable def primeTraceMatrix (p : ℕ+) (upper : Bool) : GL (Fin 2) ℚ :=
  if upper then heckeMatrix p 0 else 1

private theorem primeTraceGroup_le (L : ℕ) (p : ℕ+) (upper : Bool) :
    primeTraceGroup L p upper ≤ Gamma0 L := by
  cases upper
  · exact gamma0_le_of_dvd (dvd_mul_left L (p : ℕ))
  · exact fun _ h => h.1

private theorem primeTraceGroup_neg (L : ℕ) (p : ℕ+) (upper : Bool) :
    (-1 : SL(2, ℤ)) ∈ primeTraceGroup L p upper := by
  cases upper
  · simp [primeTraceGroup, Gamma0_mem]
  · exact ⟨by simp [Gamma0_mem], by simp⟩

private theorem primeTraceMatrix_pos (p : ℕ+) (upper : Bool) :
    0 < (ratGL (primeTraceMatrix p upper)).det.val := by
  cases upper
  · simp [primeTraceMatrix]
  · change 0 < (ratGL (heckeMatrix p 0)).det.val
    rw [heckeMatrix_det]
    exact Nat.cast_pos.mpr p.pos

private theorem primeTrace_covariance {k : ℤ} {C L : ℕ} (χ : DirichletCharacter ℂ C)
    (p : ℕ+) (upper : Bool) (F : ℍ → ℂ)
    (hF : ∀ γ ∈ Gamma0 ((p : ℕ) * L), F ∣[k] γ = χ (γ 1 1 : ZMod C) • F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ primeTraceGroup L p upper) :
    (F ∣[k] ratGL (primeTraceMatrix p upper)) ∣[k] γ =
      χ (γ 1 1 : ZMod C) • (F ∣[k] ratGL (primeTraceMatrix p upper)) := by
  cases upper
  · simpa [primeTraceMatrix] using hF γ hγ
  · exact primeRescale_modular χ p F hF γ hγ

private theorem primeTrace_integral {ι : Type*} [Fintype ι] {k : ℤ} {C L : ℕ}
    [NeZero C] [NeZero L] (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (p : ℕ+)
    (upper : Bool) (r : ι → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ primeTraceGroup L p upper)
    (f : CuspFormWithCharacter k ((p : ℕ) * L)
      (χ.changeLevel (hCL.trans (dvd_mul_left L (p : ℕ)))))
    (g : CuspFormWithCharacter k L (χ.changeLevel hCL))
    :
    peterssonPairing k L (slashTrace k χ (primeTraceMatrix p upper) r f.val) g.val = 0 ↔
      peterssonPairing k ((p : ℕ) * L) f.val (degeneracy (if upper then p else 1) g.val) = 0 := by
  let P := (p : ℕ) * L
  let H := primeTraceGroup L p upper
  let A := primeTraceMatrix p upper
  let U : Set ℍ := ⋃ i, r i • peterssonDomain L
  letI : NeZero P := ⟨mul_ne_zero p.ne_zero (NeZero.ne L)⟩
  have hi : ((Gamma0 P).index : ℂ) ≠ 0 := by
    exact_mod_cast ((Gamma0 P).index_ne_zero_of_finite)
  have hF (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 P) :
      (f.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (f.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using f.property ⟨γ, hγ⟩
  have hG (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
      (g.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (g.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using g.property ⟨γ, hγ⟩
  have hTrace := integral_transversal_trace χ H (primeTraceGroup_neg L p upper) r hr hrep A
    f.val g.val (fun i => hG _ (hr i)) (fun i => by
      simpa only [degeneracy_one] using trace_integrable (L := L) f g 1 1 A
        (primeTraceMatrix_pos p upper) (r i))
  have hU : IsFundamentalDomain (effectiveSL H) U volume :=
    transversal_fd L H (primeTraceGroup_le L p upper) (primeTraceGroup_neg L p upper) r hr hrep
  have hLi : ((Gamma0 L).index : ℂ) ≠ 0 := by
    exact_mod_cast ((Gamma0 L).index_ne_zero_of_finite)
  unfold peterssonPairing
  rw [← hTrace, mul_eq_zero, mul_eq_zero, or_iff_right (inv_ne_zero hLi),
    or_iff_right (inv_ne_zero hi)]
  have hInv : ∀ γ ∈ H, ∀ z, petersson k g.val ((f.val : ℍ → ℂ) ∣[k] ratGL A) (γ • z) =
      petersson k g.val ((f.val : ℍ → ℂ) ∣[k] ratGL A) z :=
    petersson_character_invariant χ hCL H (primeTraceGroup_le L p upper) _ _
      (primeTrace_covariance χ p upper f.val hF)
      (fun γ hγ => hG γ (primeTraceGroup_le L p upper hγ))
  letI := effectiveSL_countable H
  have hInv' (γ : effectiveSL H) (z : ℍ) :
      petersson k g.val ((f.val : ℍ → ℂ) ∣[k] ratGL A) (γ • z) =
        petersson k g.val ((f.val : ℍ → ℂ) ∣[k] ratGL A) z := by
    obtain ⟨δ, hδ, he⟩ := effectiveSL_smul γ
    rw [he, hInv δ hδ]
  cases upper
  · have hD : IsFundamentalDomain (effectiveSL H) (peterssonDomain P) volume :=
      gamma0_fundamentalDomain P
    rw [hU.setIntegral_eq hD hInv']
    simp only [A, primeTraceMatrix, Bool.false_eq_true, ↓reduceIte, degeneracy_one]
    simp only [ratGL, map_one, SlashAction.slash_one]
    rfl
  · let E := ratGL (heckeMatrix p 0)
    let D := ratGL (dilateMatrix p)
    have hconj {γ δ : SL(2, ℤ)}
        (h : (δ : GL (Fin 2) ℝ) * E = E * (γ : GL (Fin 2) ℝ)) :
        (γ : GL (Fin 2) ℝ) * E⁻¹ = E⁻¹ * (δ : GL (Fin 2) ℝ) := by
      have h' := congrArg (fun A : GL (Fin 2) ℝ => E⁻¹ * A * E⁻¹) h
      simpa [mul_assoc, ← mul_assoc E⁻¹ E] using h'.symm
    have hD : IsFundamentalDomain (effectiveSL H) (E⁻¹ • peterssonDomain P) volume :=
      conjugate_fd E⁻¹ _ (gamma0_fundamentalDomain P)
        (fun δ hδ => by
          obtain ⟨γ, hγ, _, h⟩ := hecke_conjugate_back_all L p δ hδ
          exact ⟨γ, hγ, hconj h⟩)
        (fun γ hγ => by
          obtain ⟨δ, hδ, _, h⟩ := hecke_conjugate_forward_all L p γ hγ
          exact ⟨δ, hδ, hconj h⟩)
    have hs : (∫ z in E⁻¹ • peterssonDomain P,
        petersson k g.val ((f.val : ℍ → ℂ) ∣[k] E) z) =
        ∫ z in peterssonDomain P, petersson k ((g.val : ℍ → ℂ) ∣[k] D) f.val z := by
      symm
      conv_lhs => rw [← smul_inv_smul E (peterssonDomain P)]
      change (∫ z in (fun x : ℍ => E • x) '' (E⁻¹ • peterssonDomain P),
        petersson k ((g.val : ℍ → ℂ) ∣[k] D) f.val z) = _
      rw [(measurePreserving_smul E volume).setIntegral_image_emb (measurableEmbedding_const_smul E)]
      exact integral_congr_ae (Filter.Eventually.of_forall (petersson_hecke_substitution k p f.val g.val))
    rw [hU.setIntegral_eq hD hInv']
    change (∫ z in E⁻¹ • peterssonDomain P, petersson k g.val ((f.val : ℍ → ℂ) ∣[k] E) z) = 0 ↔ _
    rw [hs]
    have hpoint (z : ℍ) : petersson k ((g.val : ℍ → ℂ) ∣[k] D) f.val z =
        conj (((p : ℕ) : ℂ) ^ (k - 1)) * petersson k (degeneracy p g.val) f.val z := by
      rw [show D = ratGL (dilateMatrix p) from rfl, slash_dilateMatrix,
        ← one_smul ℂ (f.val : ℍ → ℂ), petersson_smul_eq, mul_one, one_smul]
    simp only [hpoint, integral_const_mul]
    have hc : conj (((p : ℕ) : ℂ) ^ (k - 1)) ≠ 0 := by
      exact (map_ne_zero (starRingEnd ℂ)).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.ne_zero))
    rw [mul_eq_zero, or_iff_right hc]
    rfl

-- Pair the trace against itself using oldform orthogonality at the original level.
private theorem primeTrace_eq_zero {ι : Type*} [Fintype ι] {k : ℤ} {C L : ℕ}
    [NeZero C] [NeZero L] (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (p : ℕ+)
    (hp : (p : ℕ).Prime) (upper : Bool) (r : ι → SL(2, ℤ)) (hr : ∀ i, r i ∈ Gamma0 L)
    (hrep : ∀ γ ∈ Gamma0 L, ∃! i, γ * (r i)⁻¹ ∈ primeTraceGroup L p upper)
    (f : CuspFormWithCharacter k ((p : ℕ) * L)
      (χ.changeLevel (hCL.trans (dvd_mul_left L (p : ℕ)))))
    (hf : IsNewform f) :
    slashTrace k χ (primeTraceMatrix p upper) r f.val = 0 := by
  let P := (p : ℕ) * L
  let A := primeTraceMatrix p upper
  let F := slashTrace k χ A r f.val
  letI : NeZero P := ⟨mul_ne_zero p.ne_zero (NeZero.ne L)⟩
  have hF : cuspData k F := cuspData_sum Finset.univ _ (fun i _ => by
    change cuspData k (conj (χ (r i 1 1 : ZMod C)) • ((f.val : ℍ → ℂ) ∣[k] (ratGL A * mapGL ℝ (r i))))
    rw [← ratGL_mapGL, ← map_mul]
    exact cuspData_smul (cuspData_slash (cuspData_of_form f) _) _)
  have hΓ (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 P) :
      (f.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (f.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using f.property ⟨γ, hγ⟩
  let g := bundleCusp χ hCL F hF (slashTrace_modular χ hCL _ (primeTraceGroup_le L p upper)
    r hr hrep A f.val (primeTrace_covariance χ p upper f.val hΓ))
  have hL : L < P := by
    dsimp [P]
    have := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero (NeZero.ne L))
    simpa using this
  have hOld := hf.2.2 ⟨L, Nat.pos_of_ne_zero (NeZero.ne L)⟩ (dvd_mul_left _ _)
    hL.ne (χ.changeLevel hCL) (χ.changeLevel_trans hCL (dvd_mul_left L (p : ℕ))).symm
    g (if upper then p else 1) (by cases upper <;> simp [P, mul_comm])
  have hz := (primeTrace_integral χ hCL p upper r hr hrep f g).mpr hOld
  by_contra hn
  change F ≠ 0 at hn
  have hv : (g.val : ℍ → ℂ) = F := rfl
  rw [← hv] at hn
  change peterssonPairing k L F g.val = 0 at hz
  rw [← hv] at hz
  exact (peterssonPairing_ne_zero_of_integrable (L := L) (degeneracy 1 g.val) (continuous_degeneracy g 1)
    (by simpa [degeneracy_one] using hn)
    (degeneracy_petersson_invariant g g 1 1 (by simp) (by simp))
    (petersson_degeneracy_self_integrable g 1)) (by simpa [degeneracy_one] using hz)

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem scaleSL_of_dvd (a : ℕ+) (r : SL(2, ℤ)) {c : ℤ}
    (hc : r 1 0 = (a : ℤ) * c) :
    ∃ r' : SL(2, ℤ), r' 0 0 = r 0 0 ∧ r' 0 1 = (a : ℤ) * r 0 1 ∧
      r' 1 0 = c ∧ r' 1 1 = r 1 1 ∧
      ratGL (dilateMatrix a) * (r : GL (Fin 2) ℝ) =
        (r' : GL (Fin 2) ℝ) * ratGL (dilateMatrix a) := by
  let r' : SL(2, ℤ) := ⟨!![r 0 0, (a : ℤ) * r 0 1; c, r 1 1], by
    have h := r.property
    rw [Matrix.det_fin_two] at h ⊢
    change r 0 0 * r 1 1 - r 0 1 * r 1 0 = 1 at h
    change r 0 0 * r 1 1 - ((a : ℤ) * r 0 1) * c = 1
    rw [hc] at h
    simpa [mul_left_comm, mul_assoc] using h⟩
  refine ⟨r', rfl, rfl, rfl, rfl, ?_⟩
  apply Units.ext
  simp only [show ∀ A B : GL (Fin 2) ℝ, ↑(A * B) = (↑A : Matrix (Fin 2) (Fin 2) ℝ) * ↑B from
    fun _ _ => rfl, sl_real_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl_real_entry, Matrix.mul_apply, Fin.sum_univ_two, dilateMatrix, r', hc, mul_comm]

private def scaleSLRelation (a : ℕ+) (r r' : SL(2, ℤ)) : Prop :=
  r' 0 0 = r 0 0 ∧ r' 0 1 = (a : ℤ) * r 0 1 ∧
  r 1 0 = (a : ℤ) * r' 1 0 ∧ r' 1 1 = r 1 1 ∧
  ratGL (dilateMatrix a) * (r : GL (Fin 2) ℝ) =
    (r' : GL (Fin 2) ℝ) * ratGL (dilateMatrix a)

private theorem scaleSL_exists (L s : ℕ) (a : ℕ+) (r : SL(2, ℤ))
    (hr : r ∈ Gamma0 ((a : ℕ) * (L * s))) :
    ∃ r' ∈ scaledSubgroup L a s, scaleSLRelation a r r' := by
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hr)
  have h : r 1 0 = (a : ℤ) * (((L * s : ℕ) : ℤ) * v) := by rw [hv]; push_cast; ring
  obtain ⟨r', h00, h01, h10, h11, hmat⟩ := scaleSL_of_dvd a r h
  refine ⟨r', ⟨?_, ?_⟩, h00, h01, h10.symm ▸ h, h11, hmat⟩
  · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, h10]
    exact dvd_mul_right _ _
  · rw [h01, Int.cast_mul]
    simp

private theorem scaleSL_exists_preimage (L s : ℕ) (a : ℕ+) (r' : SL(2, ℤ))
    (hr' : r' ∈ scaledSubgroup L a s) :
    ∃ r ∈ Gamma0 ((a : ℕ) * (L * s)), scaleSLRelation a r r' := by
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr'.2
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hr'.1)
  let r : SL(2, ℤ) := ⟨!![r' 0 0, b; (a : ℤ) * r' 1 0, r' 1 1], by
    have h := r'.property
    rw [Matrix.det_fin_two] at h ⊢
    change r' 0 0 * r' 1 1 - r' 0 1 * r' 1 0 = 1 at h
    change r' 0 0 * r' 1 1 - b * ((a : ℤ) * r' 1 0) = 1
    rw [hb] at h
    simpa [mul_left_comm, mul_assoc] using h⟩
  have h10 : r 1 0 = (a : ℤ) * r' 1 0 := rfl
  obtain ⟨r'', h00', h01', h10', h11', hmat⟩ := scaleSL_of_dvd a r h10
  have he : r'' = r' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00'
    · exact h01'.trans hb.symm
    · exact h10'
    · exact h11'
  subst r''
  refine ⟨r, ?_, h00', h01', h10, h11', hmat⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, h10, hc]
  exact ⟨c, by push_cast; ring⟩

private theorem scaleSL_mem_iff {p a : ℕ+} {L s : ℕ} (hL : L ≠ 0) (hs0 : s ≠ 0)
    (ha : (p : ℕ).Coprime a) (hs : (p : ℕ).Coprime s)
    (upper : Bool) {γ r γ' r' : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 ((a : ℕ) * (L * s))) (hr : r ∈ Gamma0 ((a : ℕ) * (L * s)))
    (hγ' : γ' ∈ scaledSubgroup L a s) (hr' : r' ∈ scaledSubgroup L a s)
    (hg : scaleSLRelation a γ γ') (h : scaleSLRelation a r r') :
    γ * r⁻¹ ∈ primeTraceGroup ((a : ℕ) * (L * s)) p upper ↔
      γ' * r'⁻¹ ∈ primeTraceGroup L p upper := by
  rcases hg with ⟨g00, g01, g10, g11, _⟩
  rcases h with ⟨r00, r01, r10, r11, _⟩
  cases upper
  · have hc : (γ * r⁻¹) 1 0 = (a : ℤ) * (γ' * r'⁻¹) 1 0 := by
      rw [sl_mul_inv_10, sl_mul_inv_10, g10, r10, g11, r11]
      ring
    have hdiv : ((L * s : ℕ) : ℤ) ∣ (γ' * r'⁻¹) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp (mul_mem hγ'.1 (inv_mem hr'.1)))
    obtain ⟨u, hu⟩ := hdiv
    simp only [primeTraceGroup, Bool.false_eq_true, ↓reduceIte, Gamma0_mem,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_mul, hc, hu]
    have hap : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
    have hLp : (L : ℤ) ≠ 0 := by exact_mod_cast hL
    have hsp : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
    rw [show (p : ℤ) * ((a : ℤ) * ((L : ℤ) * (s : ℤ))) =
      ((a : ℤ) * ((L : ℤ) * (s : ℤ))) * (p : ℤ) by ring,
      show (a : ℤ) * (((L : ℤ) * (s : ℤ)) * u) =
        ((a : ℤ) * ((L : ℤ) * (s : ℤ))) * u by ring,
      Int.mul_dvd_mul_iff_left (mul_ne_zero hap (mul_ne_zero hLp hsp))]
    rw [mul_comm (p : ℤ), mul_assoc, Int.mul_dvd_mul_iff_left hLp]
    exact ⟨fun hp => dvd_mul_of_dvd_right hp _, fun hp =>
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hs)).dvd_of_dvd_mul_left hp⟩
  · have hb : (γ' * r'⁻¹) 0 1 = (a : ℤ) * (γ * r⁻¹) 0 1 := by
      rw [sl_mul_inv_01, sl_mul_inv_01, g00, g01, r00, r01]
      ring
    change (_ ∈ Gamma0 _ ∧ _) ↔ (_ ∈ Gamma0 _ ∧ _)
    rw [and_iff_right (mul_mem hγ (inv_mem hr)),
      and_iff_right (mul_mem (scaledSubgroup_le L a s hγ') (inv_mem (scaledSubgroup_le L a s hr')))]
    rw [hb, Int.cast_mul, Int.cast_natCast]
    have hunit : IsUnit ((a : ℕ) : ZMod (p : ℕ)) := (ZMod.isUnit_iff_coprime _ _).mpr ha.symm
    exact ⟨fun h => by rw [h, mul_zero], fun h =>
      hunit.mul_left_cancel (h.trans (mul_zero _).symm)⟩

private theorem scaleSL_transversal {ι : Type*} {L s : ℕ} (hL : L ≠ 0) (hs0 : s ≠ 0)
    (p a : ℕ+) (hp : (p : ℕ).Prime) (ha : (p : ℕ).Coprime a) (hs : (p : ℕ).Coprime s)
    (upper : Bool) (r r' : ι → SL(2, ℤ))
    (hr : ∀ i, r i ∈ Gamma0 ((a : ℕ) * (L * s)))
    (hr' : ∀ i, r' i ∈ scaledSubgroup L a s) (he : ∀ i, scaleSLRelation a (r i) (r' i))
    (hrep : ∀ γ ∈ Gamma0 ((a : ℕ) * (L * s)),
      ∃! i, γ * (r i)⁻¹ ∈ primeTraceGroup ((a : ℕ) * (L * s)) p upper)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 L) :
    ∃! i, γ * (r' i)⁻¹ ∈ primeTraceGroup L p upper := by
  letI : Fact (p : ℕ).Prime := ⟨hp⟩
  obtain ⟨β', hb', hβ⟩ : ∃ β' ∈ scaledSubgroup L a s,
      γ * β'⁻¹ ∈ primeTraceGroup L p upper := by
    cases upper
    · exact lower_coset_scaled ha hs γ hγ
    · exact upper_coset_scaled ha hs γ hγ
  obtain ⟨β, hb, hscale⟩ := scaleSL_exists_preimage L s a β' hb'
  obtain ⟨i, hi, huniq⟩ := hrep β hb
  have hiff (i : ι) := scaleSL_mem_iff hL hs0 ha hs upper hb (hr i) hb' (hr' i) hscale (he i)
  have htrans (i : ι) : γ * (r' i)⁻¹ ∈ primeTraceGroup L p upper ↔
      β' * (r' i)⁻¹ ∈ primeTraceGroup L p upper := by
    constructor
    · intro h
      have h' := mul_mem (inv_mem hβ) h
      simpa [mul_assoc] using h'
    · intro h
      have h' := mul_mem hβ h
      simpa [mul_assoc] using h'
  refine ⟨i, (htrans i).mpr ((hiff i).mp hi), fun j hj => ?_⟩
  exact huniq j ((hiff j).mpr ((htrans j).mp hj))

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem primeTraceGroup_finiteIndex (L : ℕ) [NeZero L] (p : ℕ+) (upper : Bool) :
    (primeTraceGroup L p upper).FiniteIndex := by
  letI : NeZero ((p : ℕ) * L) := ⟨mul_ne_zero p.ne_zero (NeZero.ne L)⟩
  cases upper
  · exact inferInstanceAs (Gamma0 ((p : ℕ) * L)).FiniteIndex
  · apply Subgroup.finiteIndex_of_le (H := Gamma ((p : ℕ) * L))
    intro γ hγ
    obtain ⟨_, hb, hc, _⟩ := Gamma_mem.mp hγ
    exact ⟨gamma0_le_of_dvd (dvd_mul_left L (p : ℕ)) (Gamma0_mem.mpr hc),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((Int.natCast_dvd_natCast.mpr (dvd_mul_right (p : ℕ) L)).trans
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb))⟩

private noncomputable def rightRep (K H : Subgroup SL(2, ℤ))
    (i : K ⧸ H.subgroupOf K) : SL(2, ℤ) :=
  (i.out : K).val⁻¹

private theorem rightRep_mem (K H : Subgroup SL(2, ℤ)) (i : K ⧸ H.subgroupOf K) :
    rightRep K H i ∈ K :=
  inv_mem i.out.property

private theorem rightRep_unique (K H : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) (hγ : γ ∈ K) :
    ∃! i, γ * (rightRep K H i)⁻¹ ∈ H := by
  let δ : K := ⟨γ⁻¹, inv_mem hγ⟩
  have he (i : K ⧸ H.subgroupOf K) :
      (δ : K ⧸ H.subgroupOf K) = i ↔ γ * (rightRep K H i)⁻¹ ∈ H := by
    nth_rw 1 [← QuotientGroup.out_eq' i]
    rw [QuotientGroup.eq]
    change γ⁻¹⁻¹ * (i.out : K).val ∈ H ↔ _
    simp only [inv_inv, rightRep]
  exact ⟨δ, (he _).mp rfl, fun i hi => ((he i).mpr hi).symm⟩

private theorem primeTraceMatrix_commute (p a : ℕ+) (upper : Bool) :
    ratGL (dilateMatrix a) * ratGL (primeTraceMatrix p upper) =
      ratGL (primeTraceMatrix p upper) * ratGL (dilateMatrix a) := by
  cases upper
  · simp [primeTraceMatrix]
  · apply Units.ext
    ext i j
    change ((ratGL (dilateMatrix a)).val * (ratGL (heckeMatrix p 0)).val) i j =
      ((ratGL (heckeMatrix p 0)).val * (ratGL (dilateMatrix a)).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, dilateMatrix, heckeMatrix, mul_comm]

private theorem slashTrace_degeneracy {ι : Type*} [Fintype ι] {k : ℤ} {C : ℕ}
    (χ : DirichletCharacter ℂ C) (p a : ℕ+) (upper : Bool)
    (r r' : ι → SL(2, ℤ)) (h : ∀ i, scaleSLRelation a (r i) (r' i))
    (F : ℍ → ℂ) :
    slashTrace k χ (primeTraceMatrix p upper) r (degeneracy a F) =
      degeneracy a (slashTrace k χ (primeTraceMatrix p upper) r' F) := by
  classical
  let σ : ℂ := (((a : ℕ) : ℂ) ^ (k - 1))⁻¹
  let A := ratGL (dilateMatrix a)
  let B := ratGL (primeTraceMatrix p upper)
  have hσ (G : ℍ → ℂ) : degeneracy a G = σ • (G ∣[k] A) := by
    dsimp [σ, A]
    rw [slash_dilateMatrix, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr a.ne_zero)), one_smul]
  have hpos : 0 < B.det.val := primeTraceMatrix_pos p upper
  have he (i : ι) : A * (B * mapGL ℝ (r i)) = (B * mapGL ℝ (r' i)) * A := by
    rw [← mul_assoc, primeTraceMatrix_commute p a upper, mul_assoc]
    change B * (A * (r i : GL (Fin 2) ℝ)) = _
    rw [(h i).2.2.2.2, mul_assoc]
    rfl
  have hPoint (i : ι) :
      (degeneracy a F ∣[k] (B * mapGL ℝ (r i))) =
        degeneracy a (F ∣[k] (B * mapGL ℝ (r' i))) := by
    rw [hσ, ModularForm.smul_slash, ← SlashAction.slash_mul, he,
      SlashAction.slash_mul]
    have hdet : (B * mapGL ℝ (r i)).det.val = B.det.val := by
      rw [map_mul, Units.val_mul, det_mapGL, Units.val_one, mul_one]
    rw [sigma_of_pos _ (hdet.symm ▸ hpos), ← hσ]
  unfold slashTrace
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, degeneracy]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h i).2.2.2.1]
  have hz := congrFun (hPoint i) z
  exact congrArg (fun v : ℂ => conj (χ (r i 1 1 : ZMod C)) • v) hz

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

-- Transport both trace identities through dilations and level increases away from p.
private theorem scaled_newform_orthogonal_prime_old {k : ℤ} {C L s : ℕ} [NeZero C] [NeZero L]
    (χ : DirichletCharacter ℂ C) (hCL : C ∣ L) (p a : ℕ+) (hp : (p : ℕ).Prime)
    (ha : (p : ℕ).Coprime a) (hs : (p : ℕ).Coprime s) (hs0 : s ≠ 0)
    (f : CuspFormWithCharacter k ((p : ℕ) * L)
      (χ.changeLevel (hCL.trans (dvd_mul_left L (p : ℕ)))))
    (hf : IsNewform f) (upper : Bool)
    (g : CuspFormWithCharacter k ((a : ℕ) * (L * s))
      (χ.changeLevel (hCL.trans ((dvd_mul_right L s).trans (dvd_mul_left (L * s) (a : ℕ)))))) :
    peterssonPairing k ((p : ℕ) * ((a : ℕ) * (L * s))) (degeneracy a f.val)
      (degeneracy (if upper then p else 1) g.val) = 0 := by
  classical
  let R := (a : ℕ) * (L * s)
  let W := (p : ℕ) * R
  let K := Gamma0 R
  let H := primeTraceGroup R p upper
  letI : NeZero R := ⟨mul_ne_zero a.ne_zero (mul_ne_zero (NeZero.ne L) hs0)⟩
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  letI : H.FiniteIndex := primeTraceGroup_finiteIndex R p upper
  let ι := K ⧸ H.subgroupOf K
  letI : Fintype ι := Fintype.ofFinite ι
  let r : ι → SL(2, ℤ) := rightRep K H
  have hr : ∀ i, r i ∈ Gamma0 R := rightRep_mem K H
  have hrep : ∀ γ ∈ Gamma0 R, ∃! i, γ * (r i)⁻¹ ∈ H := rightRep_unique K H
  choose r' hr' he using fun i => scaleSL_exists L s a (r i) (hr i)
  have hrL (i : ι) : r' i ∈ Gamma0 L := scaledSubgroup_le L a s (hr' i)
  have hrep' := scaleSL_transversal (NeZero.ne L) hs0 p a hp ha hs upper r r' hr hr' he hrep
  have h0 := primeTrace_eq_zero χ hCL p hp upper r' hrL hrep' f hf
  have hCR : C ∣ R := hCL.trans ((dvd_mul_right L s).trans (dvd_mul_left (L * s) (a : ℕ)))
  have hD : (a : ℕ) * ((p : ℕ) * L) ∣ W := by
    refine ⟨s, ?_⟩
    dsimp [W, R]
    ring
  let F := bundleCusp χ (hCR.trans (dvd_mul_left R (p : ℕ))) (degeneracy a f.val)
    (cuspData_degeneracy (cuspData_of_form f) a) (degeneracy_slash_character f a hD)
  have hF : (F.val : ℍ → ℂ) = degeneracy a f.val := rfl
  apply (primeTrace_integral χ hCR p upper r hr hrep F g).mp
  rw [hF, slashTrace_degeneracy χ p a upper r r' he, h0]
  simp [degeneracy, peterssonPairing, petersson]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private noncomputable def primeDepletionLinear (p : ℕ+) : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun := primeDepletion p
  map_add' F G := by
    funext z
    simp only [primeDepletion, degeneracy, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c F := by
    funext z
    simp only [primeDepletion, degeneracy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

private theorem primeDepletion_commute_degeneracy (p a : ℕ+) (hpa : (p : ℕ).Coprime a)
    (F : ℍ → ℂ) (b : ℕ → ℂ)
    (hF : ∀ z : ℍ, HasSum (fun r => b r * Function.Periodic.qParam 1 z ^ r) (F z)) :
    primeDepletion p (degeneracy a F) = degeneracy a (primeDepletion p F) := by
  funext z
  refine (primeDepletion_hasSum p _ _ (degeneracy_series a F b hF) z).unique
    ((degeneracy_series a _ _ (primeDepletion_hasSum p F b hF) z).congr_fun fun r => ?_)
  simp only [scaledCoeffs]
  by_cases ha : (a : ℕ) ∣ r
  · rw [if_pos ha, if_pos ha]
    have he : (p : ℕ) ∣ r ↔ (p : ℕ) ∣ r / (a : ℕ) := by
      conv_lhs => rw [← Nat.mul_div_cancel' ha]
      exact ⟨fun h => hpa.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    simp only [he]
  · by_cases hp : (p : ℕ) ∣ r <;> simp [ha, hp]

private def degeneracySpan (D : ℕ) (F : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ { G | ∃ a : ℕ+, (a : ℕ) ∣ D ∧ G = degeneracy a F }

private theorem degeneracy_mem_span (F : ℍ → ℂ) (a : ℕ+) {D : ℕ} (ha : (a : ℕ) ∣ D) :
    degeneracy a F ∈ degeneracySpan D F := Submodule.subset_span ⟨a, ha, rfl⟩

private def depletionScale (ps : List ℕ+) : ℕ :=
  (ps.map fun p => (p : ℕ) ^ 2).prod

private theorem coprime_depletionScale {p : ℕ+} (hp : (p : ℕ).Prime)
    (ps : List ℕ+) (hps : ∀ q ∈ ps, (q : ℕ).Prime) (hn : p ∉ ps) :
    (p : ℕ).Coprime (depletionScale ps) := by
  induction ps with
  | nil => simp [depletionScale]
  | cons q qs ih =>
    have hq := hps q List.mem_cons_self
    have hne : (p : ℕ) ≠ (q : ℕ) := fun h =>
      hn (Subtype.ext h ▸ List.mem_cons_self)
    change (p : ℕ).Coprime ((q : ℕ) ^ 2 * depletionScale qs)
    exact
      ((Nat.coprime_primes hp hq).mpr hne).pow_right 2 |>.mul_right
        (ih (fun r hr => hps r (List.mem_cons_of_mem q hr)) (fun h => hn (List.mem_cons_of_mem q h)))

-- Erasing multiples of p introduces only the dilations by p and p squared.
private theorem depletion_mem_span {k : ℤ} {N : ℕ} {ψ : DirichletCharacter ℂ N}
    {f : CuspFormWithCharacter k N ψ} (hf : IsNewform f) (ps : List ℕ+)
    (hps : ∀ q ∈ ps, (q : ℕ).Prime) (hn : ps.Nodup) :
    depletion ps f.val ∈ degeneracySpan (depletionScale ps) f.val := by
  induction ps with
  | nil =>
    simpa [depletion, depletionScale, degeneracy_one] using
      degeneracy_mem_span f.val 1 (dvd_rfl : (1 : ℕ) ∣ 1)
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    have hps' q (hq : q ∈ ps) := hps q (List.mem_cons_of_mem p hq)
    obtain ⟨hnp, hns⟩ := List.nodup_cons.mp hn
    have hD := coprime_depletionScale hp ps hps' hnp
    have hs := ih hps' hns
    let A := degeneracySpan (depletionScale ps) f.val
    let B := degeneracySpan (depletionScale (p :: ps)) f.val
    let P := primeDepletionLinear p
    have hAB : A ≤ B.comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change primeDepletion p (degeneracy a f.val) ∈ B
      have hfSum : ∀ z : ℍ, HasSum (fun r => fourierCoeff f.val r *
          Function.Periodic.qParam 1 z ^ r) (f.val z) := by
        simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f
      rw [primeDepletion_commute_degeneracy p a (hD.coprime_dvd_right ha) _ _ hfSum,
        primeDepletion_newform hf p hp]
      have h0 := degeneracy_mem_span f.val a (ha.trans (dvd_mul_left _ ((p : ℕ) ^ 2)))
      have h1 := degeneracy_mem_span f.val (a * p)
        (show (a : ℕ) * (p : ℕ) ∣ (p : ℕ) ^ 2 * depletionScale ps by
          rw [mul_comm (a : ℕ)]
          exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) ha)
      have h2 := degeneracy_mem_span f.val (a * (p * p))
        (show (a : ℕ) * ((p : ℕ) * (p : ℕ)) ∣ (p : ℕ) ^ 2 * depletionScale ps by
          rw [mul_comm (a : ℕ), ← pow_two]
          exact Nat.mul_dvd_mul_left _ ha)
      change _ ∈ degeneracySpan ((p : ℕ) ^ 2 * depletionScale ps) f.val
      rw [show degeneracy a (fun z => f.val z - fourierCoeff f.val p * degeneracy p f.val z +
          ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1) * degeneracy (p * p) f.val z) =
        degeneracy a f.val - fourierCoeff f.val p • degeneracy (a * p) f.val +
          (ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (k - 1)) • degeneracy (a * (p * p)) f.val by
        simp only [← degeneracy_comp a]
        rfl]
      exact Submodule.add_mem _ (Submodule.sub_mem _ h0 (Submodule.smul_mem _ _ h1))
        (Submodule.smul_mem _ _ h2)
    exact hAB hs

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem cuspData_sub {k : ℤ} {F G : ℍ → ℂ}
    (hF : cuspData k F) (hG : cuspData k G) : cuspData k (F - G) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using cuspData_add hF (cuspData_smul hG (-1))

private theorem span_cuspData {k : ℤ} {D : ℕ} {f F : ℍ → ℂ}
    (hf : cuspData k f) (hF : F ∈ degeneracySpan D f) : cuspData k F :=
  Submodule.span_induction
    (fun _ ⟨a, _, he⟩ => he ▸ cuspData_degeneracy hf a) (cuspData_zero k)
    (fun _ _ _ _ h₁ h₂ => cuspData_add h₁ h₂)
    (fun a _ _ h => cuspData_smul h a) hF

private theorem span_covariance {k : ℤ} {C N D W : ℕ} {χ : DirichletCharacter ℂ C} {hCN : C ∣ N}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} {F : ℍ → ℂ}
    (hF : F ∈ degeneracySpan D f.val) (hW : D * N ∣ W) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 W) :
    F ∣[k] γ = χ (γ 1 1 : ZMod C) • F := by
  have hpos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  simp only [ModularForm.SL_slash]
  refine Submodule.span_induction
    (fun G ⟨a, ha, he⟩ => ?_) (by simp) (fun G H _ _ hG hH => ?_)
    (fun a G _ hG => ?_) hF
  · subst G
    exact degeneracy_slash_character f a ((Nat.mul_dvd_mul_right ha N).trans hW) γ hγ
  · rw [SlashAction.add_slash, hG, hH, smul_add]
  · rw [ModularForm.smul_slash, sigma_of_pos _ hpos, hG, smul_comm a]

private theorem supported_of_zero_primeDepletion {k : ℤ} {L : ℕ} {ψ : DirichletCharacter ℂ L}
    (f : CuspFormWithCharacter k L ψ) (p : ℕ+)
    (h : primeDepletion p f.val = 0) :
    ∀ r : ℕ, ¬ (p : ℕ) ∣ r → fourierCoeff f.val r = 0 := by
  have hF : ∀ z : ℍ, HasSum (fun r => fourierCoeff f.val r *
      Function.Periodic.qParam 1 z ^ r) (f.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f
  have hsum := primeDepletion_hasSum p f.val _ hF
  rw [h] at hsum
  intro r hr
  let zero : CuspForm (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k := 0
  have hcoeff := ModularFormClass.qExpansion_coeff_unique (f := zero) zero_lt_one
    (one_mem_gamma1_periods L) hsum r
  simpa only [if_neg hr, zero, CuspForm.coe_zero, qExpansion_zero, map_zero] using hcoeff

private theorem fourierCoeff_depletion_one {k : ℤ} {N W : ℕ} {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ W} {f : CuspFormWithCharacter k N χ}
    (hf : IsNewform f) (ps : List ℕ+) (hps : ∀ p ∈ ps, (p : ℕ).Prime)
    (F : CuspFormWithCharacter k W ψ) (hF : (F.val : ℍ → ℂ) = depletion ps f.val) :
    fourierCoeff F.val 1 = 1 := by
  have hsum : ∀ z : ℍ, HasSum (fun r => fourierCoeff f.val r *
      Function.Periodic.qParam 1 z ^ r) (f.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f
  have hd := depletion_hasSum ps f.val _ hsum
  rw [← hF] at hd
  have h₁ : ∀ p ∈ ps, ¬ (p : ℕ) ∣ 1 := fun p hp => (hps p hp).not_dvd_one
  have he := ModularFormClass.qExpansion_coeff_unique (f := F.val) zero_lt_one
    (one_mem_gamma1_periods W) hd 1
  rw [if_pos h₁, hf.1] at he
  exact he.symm

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem peterssonPairing_add_left_of_integrable {k : ℤ} {W : ℕ} {F G H : ℍ → ℂ}
    (hF : IntegrableOn (petersson k H F) (peterssonDomain W))
    (hG : IntegrableOn (petersson k H G) (peterssonDomain W)) :
    peterssonPairing k W (F + G) H =
      peterssonPairing k W F H + peterssonPairing k W G H := by
  have he : petersson k H (F + G) = petersson k H F + petersson k H G := by
    funext z
    simp only [petersson, Pi.add_apply]
    ring
  rw [peterssonPairing, he]
  simp only [Pi.add_apply]
  rw [integral_add hF hG]
  simp only [peterssonPairing, mul_add]

private theorem span_orthogonal_prime_old {k : ℤ} {C L R D : ℕ}
    [NeZero C] [NeZero L] [NeZero R] (χ : DirichletCharacter ℂ C) (hCL : C ∣ L)
    (hCR : C ∣ R) (p : ℕ+) (hp : (p : ℕ).Prime) (upper : Bool)
    (hscale : ∀ a : ℕ+, (a : ℕ) ∣ D → ∃ s : ℕ, (p : ℕ).Coprime a ∧
      (p : ℕ).Coprime s ∧ R = (a : ℕ) * (L * s))
    (f : CuspFormWithCharacter k ((p : ℕ) * L)
      (χ.changeLevel (hCL.trans (dvd_mul_left L (p : ℕ))))) (hf : IsNewform f)
    (g : CuspFormWithCharacter k R (χ.changeLevel hCR))
    {F : ℍ → ℂ} (hF : F ∈ degeneracySpan D f.val)
    (hW : D * ((p : ℕ) * L) ∣ (p : ℕ) * R) :
    peterssonPairing k ((p : ℕ) * R) F (degeneracy (if upper then p else 1) g.val) = 0 := by
  let W := (p : ℕ) * R
  let d : ℕ+ := if upper then p else 1
  letI : NeZero ((p : ℕ) * L) := ⟨mul_ne_zero p.ne_zero (NeZero.ne L)⟩
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  have hInt {G : ℍ → ℂ} (hG : G ∈ degeneracySpan D f.val) :
      IntegrableOn (petersson k (degeneracy d g.val) G) (peterssonDomain W) := by
    let b := bundleCusp χ (hCR.trans (dvd_mul_left R (p : ℕ))) G
      (span_cuspData (cuspData_of_form f) hG) (span_covariance hG hW)
    have h := petersson_degeneracy_integrable (L := W) g b d 1
    have hb : (b.val : ℍ → ℂ) = G := rfl
    simpa only [degeneracy_one, hb] using h
  refine Submodule.span_induction (fun G ⟨a, ha, he⟩ => ?_) (by simp [peterssonPairing, petersson])
    (fun G H hG hH hg hh => ?_) (fun c G _ hg => ?_) hF
  · subst G
    obtain ⟨s, ha', hs, hR⟩ := hscale a ha
    have hs0 : s ≠ 0 := by intro hs0; simp [hs0] at hR; exact NeZero.ne R hR
    subst R
    exact scaled_newform_orthogonal_prime_old χ hCL p a hp ha' hs hs0 f hf upper g
  · rw [peterssonPairing_add_left_of_integrable (hInt hG) (hInt hH), hg, hh, add_zero]
  · rw [pairing_smul_left, hg, mul_zero]

end

section

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem primeDepletion_injective_on_orthogonal {k : ℤ} {C R : ℕ} [NeZero C] [NeZero R]
    (χ : DirichletCharacter ℂ C) (hCR : C ∣ R) (p : ℕ+) (hp : (p : ℕ).Prime)
    (F G : CuspFormWithCharacter k ((p : ℕ) * R)
      (χ.changeLevel (hCR.trans (dvd_mul_left R (p : ℕ)))))
    (hF : ∀ H : CuspFormWithCharacter k R (χ.changeLevel hCR),
      peterssonPairing k ((p : ℕ) * R) F.val (degeneracy p H.val) = 0)
    (hG : ∀ H : CuspFormWithCharacter k R (χ.changeLevel hCR),
      peterssonPairing k ((p : ℕ) * R) G.val (degeneracy p H.val) = 0)
    (h : primeDepletion p F.val = primeDepletion p G.val) :
    (F.val : ℍ → ℂ) = G.val := by
  let W := (p : ℕ) * R
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  have hCov (B : CuspFormWithCharacter k W (χ.changeLevel (hCR.trans (dvd_mul_left R (p : ℕ)))))
      (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 W) :
      (B.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (B.val : ℍ → ℂ) := by
    have hb := B.property ⟨γ, hγ⟩
    rw [dirichlet_on_gamma0] at hb
    exact hb
  let D := bundleCusp χ (hCR.trans (dvd_mul_left R (p : ℕ)))
    ((F.val : ℍ → ℂ) - (G.val : ℍ → ℂ))
    (cuspData_sub (cuspData_of_form F) (cuspData_of_form G)) (by
      intro γ hγ
      simp only [ModularForm.SL_slash] at *
      have hpos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
      rw [sub_eq_add_neg, ← neg_one_smul ℂ, SlashAction.add_slash, ModularForm.smul_slash,
        sigma_of_pos _ hpos, hCov F γ hγ, hCov G γ hγ,
        smul_comm (-1 : ℂ) (χ (γ 1 1 : ZMod C)) (G.val : ℍ → ℂ), ← smul_add])
  have hD : (D.val : ℍ → ℂ) = (F.val : ℍ → ℂ) - (G.val : ℍ → ℂ) := rfl
  have hzero : primeDepletion p D.val = 0 := by
    change primeDepletionLinear p (D.val : ℍ → ℂ) = 0
    rw [hD, map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨H, hH⟩ := supported_cuspform_descends p hp χ hCR D
    (supported_of_zero_primeDepletion D p hzero)
  rw [hD] at hH
  have he : (F.val : ℍ → ℂ) = (G.val : ℍ → ℂ) + degeneracy p H.val := by
    rw [hH]
    abel
  have hInt : IntegrableOn (petersson k (degeneracy p H.val) G.val) (peterssonDomain W) := by
    simpa only [degeneracy_one] using petersson_degeneracy_integrable (L := W) H G p 1
  have hSelf := petersson_degeneracy_self_integrable (L := W) H p
  have hPair := hF H
  rw [he, peterssonPairing_add_left_of_integrable hInt hSelf, hG H, zero_add] at hPair
  by_contra hne
  have hn : degeneracy p H.val ≠ 0 := by
    rw [hH]
    exact sub_ne_zero.mpr hne
  exact (peterssonPairing_ne_zero_of_integrable (L := W) (degeneracy p H.val)
    (continuous_degeneracy H p) hn (degeneracy_petersson_invariant H H p p dvd_rfl dvd_rfl)
    hSelf) hPair

end

private theorem prime_exact_scale {p a : ℕ+} {D L R : ℕ}
    (hp : (p : ℕ).Prime) (hD : (p : ℕ).Coprime D)
    (ha : (a : ℕ) ∣ D) (hW : D * ((p : ℕ) * L) ∣ (p : ℕ) * R)
    (hN : ¬ (p : ℕ) * L ∣ R) :
    ∃ s : ℕ, (p : ℕ).Coprime a ∧ (p : ℕ).Coprime s ∧ R = (a : ℕ) * (L * s) := by
  have h : (a : ℕ) * ((p : ℕ) * L) ∣ (p : ℕ) * R :=
    (Nat.mul_dvd_mul_right ha _).trans hW
  rw [show (a : ℕ) * ((p : ℕ) * L) = (p : ℕ) * ((a : ℕ) * L) by ac_rfl] at h
  have h' : (a : ℕ) * L ∣ R := Nat.dvd_of_mul_dvd_mul_left p.pos h
  obtain ⟨s, hs⟩ := h'
  refine ⟨s, hD.coprime_dvd_right ha, hp.coprime_iff_not_dvd.mpr ?_, by simpa [mul_assoc] using hs⟩
  intro hps
  obtain ⟨t, rfl⟩ := hps
  apply hN
  exact ⟨(a : ℕ) * t, by rw [hs]; ac_rfl⟩

section
open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem zero_of_dilated_eq {k : ℤ} {L : ℕ} {ψ : DirichletCharacter ℂ L}
    (f : CuspFormWithCharacter k L ψ) (d : ℕ+) (hd : 1 < (d : ℕ)) (c : ℂ)
    (he : (f.val : ℍ → ℂ) = c • degeneracy d f.val) :
    (f.val : ℍ → ℂ) = 0 := by
  have hsum (z : ℍ) : HasSum (fun r => c * scaledCoeffs d (fourierCoeff f.val) r *
      Function.Periodic.qParam 1 z ^ r) (f.val z) := by
    have h := (degeneracy_hasSum d f z).mul_left c
    rw [show c * degeneracy d f.val z = f.val z from (congrFun he z).symm] at h
    simpa only [mul_assoc] using h
  have hz (r : ℕ) : fourierCoeff f.val r = 0 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r = 0
      · exact hr.symm ▸ coeff_eq_zero_at_zero f
      have hc := ModularFormClass.qExpansion_coeff_unique (f := f.val) zero_lt_one
        (one_mem_gamma1_periods L) hsum r
      change c * scaledCoeffs d (fourierCoeff f.val) r = fourierCoeff f.val r at hc
      rw [← hc, scaledCoeffs, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hr) hd)]
      simp
  funext z
  have hsum' : HasSum (fun r => fourierCoeff f.val r * Function.Periodic.qParam 1 z ^ r)
      (f.val z) := by simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 f z
  simp only [hz, zero_mul] at hsum'
  exact hsum'.unique (hasSum_zero)

private theorem rescale_back (k : ℤ) (p : ℕ+) (F : ℍ → ℂ) :
    ((p : ℕ) : ℂ) • degeneracy p (F ∣[k] ratGL (heckeMatrix p 0)) = F := by
  funext z
  let w : ℍ := ⟨(p : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos
      (Nat.cast_pos.mpr p.pos : 0 < ((p : ℕ) : ℝ)) z.im_pos⟩
  change ((p : ℕ) : ℂ) * (F ∣[k] ratGL (heckeMatrix p 0)) w = F z
  have hw : heckeArg p 0 w = z := by
    apply UpperHalfPlane.ext
    change (((p : ℕ) : ℂ) * (z : ℂ) + (0 : ℕ)) / (p : ℕ) = (z : ℂ)
    simp [mul_div_cancel_left₀, Nat.cast_ne_zero.mpr p.ne_zero]
  rw [slash_heckeMatrix]
  change ((p : ℕ) : ℂ) * (((p : ℕ) : ℂ)⁻¹ * F (heckeArg p 0 w)) = F z
  rw [hw, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.ne_zero), one_mul]

-- At a level prime to p the rescaled form has the original level. The other Hecke
-- coset identifies it with a multiple of the dilation, forcing all coefficients to vanish.
private theorem zero_of_coprime_support {k : ℤ} {C W : ℕ} [NeZero C]
    (χ : DirichletCharacter ℂ C) (hCW : C ∣ W) (p : ℕ+) (hp : (p : ℕ).Prime)
    (hpW : (p : ℕ).Coprime W)
    (F : CuspFormWithCharacter k W (χ.changeLevel hCW))
    (h : primeDepletion p F.val = 0) : (F.val : ℍ → ℂ) = 0 := by
  let E := ratGL (heckeMatrix p 0)
  let H := (F.val : ℍ → ℂ) ∣[k] E
  let r := upperHeckeRep W p hpW none
  let c := χ (r 1 1 : ZMod C)
  have hr : r ∈ Gamma0 W := upperHeckeRep_mem W p hpW none
  have hcov (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 W) :
      (F.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (F.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using F.property ⟨γ,hγ⟩
  have hsum : ∀ z : ℍ, HasSum (fun j => fourierCoeff F.val j *
      Function.Periodic.qParam 1 z ^ j) (F.val z) := by
    simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 F
  have hrH : H ∣[k] r = c • H :=
    rescale_slash_character_of_support p hp χ hCW _ _ hsum
      (supported_of_zero_primeDepletion F p h)
      (fun γ hγ => hcov γ (gamma0_le_of_dvd (dvd_mul_left _ _) hγ)) r hr
  obtain ⟨β, hβ, hb, hmat⟩ := hecke_upper_none W p hpW
  have hβF := hcov β hβ
  rw [hb, Int.cast_one, map_one, one_smul] at hβF
  have hrel : ((p : ℕ) : ℂ) ^ (k - 1) • degeneracy p F.val = c • H := by
    rw [← slash_dilateMatrix, hmat, SlashAction.slash_mul, ← ModularForm.SL_slash,
      hβF, SlashAction.slash_mul]
    exact hrH
  have hunit : conj c * c = 1 := char_entry_unit χ hCW hr
  have hh : H = (conj c * ((p : ℕ) : ℂ) ^ (k - 1)) • degeneracy p F.val := by
    rw [mul_smul, hrel, ← mul_smul, hunit, one_smul]
  refine zero_of_dilated_eq F (p*p) ?_
    (((p : ℕ) : ℂ) * (conj c * ((p : ℕ) : ℂ) ^ (k - 1))) ?_
  · change 1 < (p : ℕ) * (p : ℕ)
    exact one_lt_mul_of_lt_of_le hp.one_lt (Nat.succ_le_of_lt p.pos)
  · have he : ((p : ℕ) : ℂ) • degeneracy p H = F.val := rescale_back k p F.val
    rw [hh] at he
    rw [mul_smul, ← degeneracy_comp]
    exact he.symm

end

section
open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem unit_kernel_lift {C R : ℕ} (x : (ZMod C)ˣ)
    (hx : x ∈ (ZMod.unitsMap (Nat.gcd_dvd_left C R)).ker) :
    ∃ c : ℤ, (R : ℤ) ∣ c ∧ (c : ZMod C) + 1 = x := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x : ZMod C)
  have hx' : (a : ZMod (C.gcd R)) = 1 := by
    have h := congrArg Units.val (MonoidHom.mem_ker.mp hx)
    rw [ZMod.unitsMap_val, ← ha, ZMod.cast_intCast (Nat.gcd_dvd_left C R)] at h
    exact h
  have hdiv : ((C.gcd R : ℕ) : ℤ) ∣ a - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, Int.cast_one, hx', sub_self])
  obtain ⟨b,hb⟩ := hdiv
  have hgcd : ((C.gcd R : ℕ) : ℤ) = C * Int.gcdA C R + R * Int.gcdB C R := by
    rw [← Int.gcd_eq_gcd_ab]
    simp
  let c := (R : ℤ) * (Int.gcdB C R * b)
  refine ⟨c, dvd_mul_right _ _, ?_⟩
  have he : a = (C : ℤ) * (Int.gcdA C R * b) + (c + 1) := by
    rw [hgcd] at hb
    dsimp [c]
    linear_combination hb
  rw [← ha, he]
  simp

-- Translations above and below the diagonal realize each unit in the kernel.
private theorem trivial_kernel_of_upper {k : ℤ} {C R : ℕ} [NeZero C]
    (χ : DirichletCharacter ℂ C) (p : ℕ+) (hp : (p : ℕ).Prime) (hpC : (p : ℕ) ∣ C)
    (H : ℍ → ℂ) (hn : H ≠ 0)
    (hT : ∀ j : ℕ, H ∣[k] translationSL j = H)
    (hU : ∀ γ ∈ upperHeckeSubgroup R p, H ∣[k] γ = χ (γ 1 1 : ZMod C) • H) :
    χ.FactorsThrough (C.gcd R) := by
  letI : Fact (p : ℕ).Prime := ⟨hp⟩
  refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left C R)).mpr ?_
  intro x hx
  obtain ⟨c, hc, he⟩ := unit_kernel_lift x hx
  have hne : (c : ZMod (p : ℕ)) + 1 ≠ 0 := by
    have h := congrArg (ZMod.castHom hpC (ZMod (p : ℕ))) he
    rw [map_add, map_one, ZMod.castHom_apply, ZMod.cast_intCast hpC] at h
    rw [h]
    exact (ZMod.unitsMap hpC x).ne_zero
  let i := (-((c : ZMod (p : ℕ)) + 1)⁻¹).val
  let l := lowerTranslationSL c
  let β := translationSL i * l * translationSL 1
  have hl : l ∈ upperHeckeSubgroup R p :=
    ⟨lowerTranslationSL_mem hc, by change ((0 : ℤ) : ZMod (p : ℕ)) = 0; simp⟩
  have hβ : β ∈ upperHeckeSubgroup R p := by
    refine ⟨mul_mem (mul_mem (translationSL_mem _ _) hl.1) (translationSL_mem _ _), ?_⟩
    have hb : β 0 1 = 1 + (i : ℤ) * (c + 1) := by
      unfold β
      rw [sl_mul_entry, sl_mul_entry, sl_mul_entry]
      simp [l, translationSL, lowerTranslationSL]
      <;> ring
    rw [hb]
    push_cast
    rw [show (i : ZMod (p : ℕ)) = -((c : ZMod (p : ℕ)) + 1)⁻¹ from ZMod.natCast_zmod_val _,
      neg_mul, inv_mul_cancel₀ hne, add_neg_cancel]
  have hd : β 1 1 = c + 1 := by
    unfold β
    rw [sl_mul_entry, sl_mul_entry, sl_mul_entry]
    simp [l, translationSL, lowerTranslationSL]
  have hlH := hU l hl
  rw [show l 1 1 = 1 from rfl, Int.cast_one, map_one, one_smul] at hlH
  have hfix : H ∣[k] β = H := by
    rw [show β = translationSL i * l * translationSL (1 : ℕ) by rfl,
      SlashAction.slash_mul, SlashAction.slash_mul, hT, hlH, hT]
  have hsc := hU β hβ
  rw [hd, Int.cast_add, Int.cast_one, he, hfix] at hsc
  have heq : χ (x : ZMod C) = 1 := by
    apply smul_left_injective ℂ hn
    exact hsc.symm.trans (one_smul ℂ H).symm
  apply MonoidHom.mem_ker.mpr
  exact Units.ext heq

private theorem support_primitive_dvd {k : ℤ} {C R : ℕ} [NeZero C]
    (χ : DirichletCharacter ℂ C) (hprim : χ.IsPrimitive)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hC : C ∣ (p : ℕ) * R)
    (F : CuspFormWithCharacter k ((p : ℕ) * R) (χ.changeLevel hC))
    (hn : (F.val : ℍ → ℂ) ≠ 0) (hz : primeDepletion p F.val = 0) : C ∣ R := by
  by_cases hpC : (p : ℕ) ∣ C
  · have hsum : ∀ z : ℍ, HasSum (fun j => fourierCoeff F.val j *
        Function.Periodic.qParam 1 z ^ j) (F.val z) := by
      simpa [scaledCoeffs, degeneracy_one] using degeneracy_hasSum 1 F
    let H := (F.val : ℍ → ℂ) ∣[k] ratGL (heckeMatrix p 0)
    have hne : H ≠ 0 := by
      intro he
      apply hn
      have hback : ((p : ℕ) : ℂ) • degeneracy p H = F.val := rescale_back k p F.val
      rw [← hback, he]
      rw [show degeneracy p 0 = 0 from rfl, smul_zero]
    have hcov (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 ((p : ℕ) * R)) :
        (F.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (F.val : ℍ → ℂ) := by
      simpa only [dirichlet_on_gamma0] using F.property ⟨γ,hγ⟩
    have hfac := trivial_kernel_of_upper χ p hp hpC H hne
      (rescale_slash_translation p hsum (supported_of_zero_primeDepletion F p hz))
      (primeRescale_modular χ p F.val hcov)
    have hle : χ.conductor ≤ C.gcd R := Nat.sInf_le ((χ.mem_conductorSet_iff).mpr hfac)
    rw [show χ.conductor = C from hprim] at hle
    have he : C = C.gcd R := le_antisymm hle
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne C)) (Nat.gcd_dvd_left _ _))
    exact he.symm ▸ Nat.gcd_dvd_right C R
  · exact (hp.coprime_iff_not_dvd.mpr hpC).symm.dvd_of_dvd_mul_left hC

end

section
open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem divides_below {N R D : ℕ} {p : ℕ+} (hp : (p : ℕ).Prime)
    (hD : (p : ℕ).Coprime D) (hW : D * N ∣ (p : ℕ) * R)
    (hne : ¬ D * N ∣ R) : ¬ N ∣ R := by
  rintro ⟨s, rfl⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; subst N; simp at hne)
  rw [mul_comm D N, mul_left_comm] at hW
  have hd := hD.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hN hW)
  apply hne
  rw [mul_comm D N]
  exact Nat.mul_dvd_mul_left N hd

private theorem character_lower_dvd {C L R : ℕ} {p : ℕ+} (hp : (p : ℕ).Prime)
    (hCL : C ∣ (p : ℕ) * L) (hCR : C ∣ R)
    (hW : (p : ℕ) * L ∣ (p : ℕ) * R) (hne : ¬ (p : ℕ) * L ∣ R) : C ∣ L := by
  obtain ⟨s, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left p.pos hW
  have hs : (p : ℕ).Coprime s := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    apply hne
    rw [mul_comm (p : ℕ)]
    exact Nat.mul_dvd_mul_left L hd)
  rw [mul_comm] at hCL
  have hg := Nat.dvd_gcd hCL hCR
  rwa [Nat.gcd_mul_left, hs.gcd_eq_one, mul_one] at hg

private theorem span_exact_orthogonal {k : ℤ} {C N R D : ℕ}
    [NeZero C] [NeZero N] [NeZero R] {χ : DirichletCharacter ℂ C} {hCN : C ∣ N}
    (hCR : C ∣ R) (p : ℕ+) (hp : (p : ℕ).Prime)
    (hD : (p : ℕ).Coprime D) (hW : D * N ∣ (p : ℕ) * R)
    (hne : ¬ D * N ∣ R)
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {F : ℍ → ℂ} (hF : F ∈ degeneracySpan D f.val)
    (upper : Bool) (g : CuspFormWithCharacter k R (χ.changeLevel hCR)) :
    peterssonPairing k ((p : ℕ) * R) F (degeneracy (if upper then p else 1) g.val) = 0 := by
  have hN := divides_below hp hD hW hne
  have hNW : N ∣ (p : ℕ) * R := (dvd_mul_left _ _).trans hW
  have hpN : (p : ℕ) ∣ N := by
    by_contra hn
    exact hN ((hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hNW)
  obtain ⟨L, rfl⟩ := hpN
  letI : NeZero L := ⟨by intro h; exact NeZero.ne ((p : ℕ) * L) (by rw [h, mul_zero])⟩
  have hCL := character_lower_dvd hp hCN hCR hNW hN
  exact span_orthogonal_prime_old χ hCL hCR p hp upper
    (fun _ ha => prime_exact_scale hp hD ha hW hN) f hf g hF hW

private theorem difference_covariance {k : ℤ} {C W : ℕ} {χ : DirichletCharacter ℂ C}
    {hCW : C ∣ W}
    (F G : CuspFormWithCharacter k W (χ.changeLevel hCW))
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 W) :
    ((F.val : ℍ → ℂ) - (G.val : ℍ → ℂ)) ∣[k] γ =
      χ (γ 1 1 : ZMod C) • ((F.val : ℍ → ℂ) - (G.val : ℍ → ℂ)) := by
  have hCov (B : CuspFormWithCharacter k W (χ.changeLevel hCW)) :
      (B.val : ℍ → ℂ) ∣[k] γ = χ (γ 1 1 : ZMod C) • (B.val : ℍ → ℂ) := by
    simpa only [dirichlet_on_gamma0] using B.property ⟨γ,hγ⟩
  simp only [ModularForm.SL_slash] at *
  have hpos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, SlashAction.add_slash, ModularForm.smul_slash,
    sigma_of_pos _ hpos, hCov F, hCov G,
    smul_comm (-1 : ℂ) (χ (γ 1 1 : ZMod C)) (G.val : ℍ → ℂ), ← smul_add]

private theorem support_difference {k : ℤ} {C W : ℕ} [NeZero W]
    {χ : DirichletCharacter ℂ C} {hCW : C ∣ W}
    (F G : CuspFormWithCharacter k W (χ.changeLevel hCW)) (p : ℕ+)
    (h : primeDepletion p F.val = primeDepletion p G.val) :
    ∃ H : CuspFormWithCharacter k W (χ.changeLevel hCW),
      (H.val : ℍ → ℂ) = (F.val : ℍ → ℂ) - (G.val : ℍ → ℂ) ∧ primeDepletion p H.val = 0 := by
  let H := bundleCusp χ hCW ((F.val : ℍ → ℂ) - (G.val : ℍ → ℂ))
    (cuspData_sub (cuspData_of_form F) (cuspData_of_form G)) (difference_covariance F G)
  refine ⟨H, rfl, ?_⟩
  change primeDepletionLinear p ((F.val : ℍ → ℂ) - (G.val : ℍ → ℂ)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

end

section
open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Manifold

private theorem impossible_old_sum {k : ℤ} {C R : ℕ} [NeZero C] [NeZero R]
    {χ : DirichletCharacter ℂ C} {hCR : C ∣ R} {p : ℕ+}
    (F : CuspFormWithCharacter k ((p : ℕ) * R)
      (χ.changeLevel (hCR.trans (dvd_mul_left _ _))))
    (G H : CuspFormWithCharacter k R (χ.changeLevel hCR))
    (hn : (F.val : ℍ → ℂ) ≠ 0)
    (he : (F.val : ℍ → ℂ) = degeneracy 1 G.val + degeneracy p H.val)
    (hG : peterssonPairing k ((p : ℕ) * R) F.val (degeneracy 1 G.val) = 0)
    (hH : peterssonPairing k ((p : ℕ) * R) F.val (degeneracy p H.val) = 0) : False := by
  let W := (p : ℕ) * R
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  have hnz : peterssonPairing k W F.val F.val ≠ 0 := by
    have hd : (1 : ℕ) * W ∣ W := by simp
    have hne : degeneracy 1 F.val ≠ 0 := by rwa [degeneracy_one]
    have h := peterssonPairing_ne_zero_of_integrable (L := W) (degeneracy 1 F.val)
      (continuous_degeneracy F 1) hne (degeneracy_petersson_invariant F F 1 1 hd hd)
      (petersson_degeneracy_self_integrable F 1)
    rwa [degeneracy_one] at h
  have hI : IntegrableOn (petersson k F.val (degeneracy 1 G.val)) (peterssonDomain W) := by
    have h := petersson_degeneracy_integrable (L := W) F G 1 1
    rwa [degeneracy_one F.val] at h
  have hJ : IntegrableOn (petersson k F.val (degeneracy p H.val)) (peterssonDomain W) := by
    simpa only [degeneracy_one] using petersson_degeneracy_integrable (L := W) F H 1 p
  apply hnz
  calc
    _ = peterssonPairing k W (degeneracy 1 G.val + degeneracy p H.val) F.val :=
      congrArg (fun X => peterssonPairing k W X F.val) he
    _ = 0 := by
      rw [peterssonPairing_add_left_of_integrable hI hJ,
        peterssonPairing_swap k W F.val (degeneracy 1 G.val),
        peterssonPairing_swap k W F.val (degeneracy p H.val)]
      unfold W
      rw [hG, hH, map_zero, add_zero]

-- If G already has lower level, then F = G + V_p H is orthogonal to both summands.
private theorem span_below_impossible {k : ℤ} {C N M R D : ℕ}
    [NeZero C] [NeZero N] [NeZero M] [NeZero R] {χ : DirichletCharacter ℂ C}
    {hCN : C ∣ N} {hCM : C ∣ M}
    (p : ℕ+) (hp : (p : ℕ).Prime) (hD : (p : ℕ).Coprime D)
    (hW : D * N ∣ (p : ℕ) * R) (hne : ¬ D * N ∣ R) (hM : D * M ∣ R)
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    {F G : ℍ → ℂ} (hF : F ∈ degeneracySpan D f.val) (hG : G ∈ degeneracySpan D g.val)
    (hn : F ≠ 0) (h : primeDepletion p F = primeDepletion p G) : False := by
  let W := (p : ℕ) * R
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  have hCR := hCM.trans ((dvd_mul_left _ _).trans hM)
  have hCW : C ∣ W := hCR.trans (dvd_mul_left _ _)
  let A := bundleCusp χ hCW F (span_cuspData (cuspData_of_form f) hF) (span_covariance hF hW)
  let B := bundleCusp χ hCW G (span_cuspData (cuspData_of_form g) hG)
    (span_covariance hG (hM.trans (dvd_mul_left _ _)))
  let B₀ := bundleCusp χ hCR G (span_cuspData (cuspData_of_form g) hG) (span_covariance hG hM)
  obtain ⟨J, he, hz⟩ := support_difference A B p h
  obtain ⟨H, hH⟩ := supported_cuspform_descends p hp χ hCR J
    (supported_of_zero_primeDepletion J p hz)
  refine impossible_old_sum (p := p) A B₀ H hn ?_
    (span_exact_orthogonal hCR p hp hD hW hne hf hF false B₀)
    (span_exact_orthogonal hCR p hp hD hW hne hf hF true H)
  rw [hH, he, degeneracy_one]
  change F = G + (F - G)
  abel

-- At equal prime exponents, the difference descends and is orthogonal to itself.
private theorem span_at_prime {k : ℤ} {C N M R D : ℕ}
    [NeZero C] [NeZero N] [NeZero M] [NeZero R] {χ : DirichletCharacter ℂ C}
    {hCN : C ∣ N} {hCM : C ∣ M} (hprim : χ.IsPrimitive)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hD : (p : ℕ).Coprime D)
    (hW : D * N ∣ (p : ℕ) * R) (hV : D * M ∣ (p : ℕ) * R)
    (hne : ¬ D * N ∣ R)
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)} (hg : IsNewform g)
    {F G : ℍ → ℂ} (hF : F ∈ degeneracySpan D f.val) (hG : G ∈ degeneracySpan D g.val)
    (hn : F ≠ 0) (h : primeDepletion p F = primeDepletion p G) : F = G := by
  have hne' : ¬ D * M ∣ R := fun hM =>
    span_below_impossible (g := g) p hp hD hW hne hM hf hF hG hn h
  let W := (p : ℕ) * R
  letI : NeZero W := ⟨mul_ne_zero p.ne_zero (NeZero.ne R)⟩
  have hCW : C ∣ W := hCN.trans ((dvd_mul_left _ _).trans hW)
  let A := bundleCusp χ hCW F (span_cuspData (cuspData_of_form f) hF) (span_covariance hF hW)
  let B := bundleCusp χ hCW G (span_cuspData (cuspData_of_form g) hG) (span_covariance hG hV)
  by_contra hfg
  obtain ⟨J, he, hz⟩ := support_difference A B p h
  have hJ : (J.val : ℍ → ℂ) ≠ 0 := by rw [he]; exact sub_ne_zero.mpr hfg
  have hCR := support_primitive_dvd χ hprim p hp hCW J hJ hz
  apply hfg
  exact primeDepletion_injective_on_orthogonal χ hCR p hp A B
    (span_exact_orthogonal hCR p hp hD hW hne hf hF true)
    (span_exact_orthogonal hCR p hp hD hV hne' hg hG true) h

end

section

-- Use the least common level so that some form has maximal exponent whenever p divides it.
private theorem span_depletion_injective {k : ℤ} {C N M D : ℕ}
    [NeZero C] [NeZero N] [NeZero M] [NeZero D] {χ : DirichletCharacter ℂ C}
    {hCN : C ∣ N} {hCM : C ∣ M} (hprim : χ.IsPrimitive)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hD : (p : ℕ).Coprime D)
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)} (hg : IsNewform g)
    {F G : ℍ → ℂ} (hF : F ∈ degeneracySpan D f.val) (hG : G ∈ degeneracySpan D g.val)
    (hn : F ≠ 0) (hm : G ≠ 0)
    (h : primeDepletion p F = primeDepletion p G) : F = G := by
  let W := Nat.lcm (D * N) (D * M)
  have hW : D * N ∣ W := Nat.dvd_lcm_left _ _
  have hV : D * M ∣ W := Nat.dvd_lcm_right _ _
  letI : NeZero W := ⟨Nat.lcm_ne_zero (mul_ne_zero (NeZero.ne D) (NeZero.ne N))
    (mul_ne_zero (NeZero.ne D) (NeZero.ne M))⟩
  by_cases hpW : (p : ℕ) ∣ W
  · obtain ⟨R,hR⟩ := hpW
    letI : NeZero R := ⟨fun hz => NeZero.ne W (by rw [hR,hz,mul_zero])⟩
    have hlt : R < W := by
      rw [hR]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (NeZero.ne R)) hp.one_lt
    rw [hR] at hW hV
    by_cases hne : D * N ∣ R
    · have hne' : ¬ D * M ∣ R := fun hd =>
        (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R))
          (Nat.lcm_dvd hne hd))
      exact (span_at_prime hprim p hp hD hV hW hne' hg hf hG hF hm h.symm).symm
    · exact span_at_prime hprim p hp hD hW hV hne hf hg hF hG hn h
  · have hCW : C ∣ W := hCN.trans ((dvd_mul_left _ _).trans hW)
    let A := bundleCusp χ hCW F (span_cuspData (cuspData_of_form f) hF) (span_covariance hF hW)
    let B := bundleCusp χ hCW G (span_cuspData (cuspData_of_form g) hG) (span_covariance hG hV)
    obtain ⟨J, he, hz⟩ := support_difference A B p h
    have hz' := zero_of_coprime_support χ hCW p hp (hp.coprime_iff_not_dvd.mpr hpW) J hz
    rw [he] at hz'
    exact sub_eq_zero.mp hz'

-- If N does not divide M, remove a prime from the quotient of the common level by M.
private theorem level_dvd_of_newform_eq {k : ℤ} {C N M : ℕ}
    [NeZero C] [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ C}
    {hCN : C ∣ N} {hCM : C ∣ M}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    (he : (f.val : ℍ → ℂ) = g.val) : N ∣ M := by
  by_contra hnd
  let W := Nat.lcm N M
  have hW : N ∣ W := Nat.dvd_lcm_left _ _
  have hV : M ∣ W := Nat.dvd_lcm_right _ _
  have hW0 : W ≠ 0 := Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)
  obtain ⟨d, hd⟩ := hV
  have hd1 : d ≠ 1 := by intro heq; rw [hd, heq, mul_one] at hW; exact hnd hW
  obtain ⟨q, hq, s, hs⟩ := Nat.exists_prime_and_dvd hd1
  let p : ℕ+ := ⟨q, hq.pos⟩
  let R := M * s
  have hR : W = (p : ℕ) * R := by rw [hd,hs]; exact mul_left_comm M q s
  letI : NeZero R := ⟨fun hz => hW0 (by rw [hR,hz,mul_zero])⟩
  have hlt : R < W := by
    rw [hR]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (NeZero.ne R)) hq.one_lt
  have hM : M ∣ R := dvd_mul_right _ _
  have hN : ¬ N ∣ R := fun hdv =>
    (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R))
      (Nat.lcm_dvd hdv hM))
  have hF : (f.val : ℍ → ℂ) ∈ degeneracySpan 1 f.val := by
    simpa only [degeneracy_one] using degeneracy_mem_span f.val 1 (one_dvd 1)
  have hG : (g.val : ℍ → ℂ) ∈ degeneracySpan 1 g.val := by
    simpa only [degeneracy_one] using degeneracy_mem_span g.val 1 (one_dvd 1)
  have hn : (f.val : ℍ → ℂ) ≠ 0 := by
    simpa only [degeneracy_one] using degeneracy_newform_ne_zero hf 1
  rw [hR] at hW
  exact span_below_impossible (g := g) (D := 1) p hq (by simp)
    (by simpa only [one_mul] using hW) (by simpa only [one_mul] using hN)
    (by simpa only [one_mul] using hM) hf hF hG hn (congrArg (primeDepletion p) he)

private theorem depletionScale_ne_zero (ps : List ℕ+) : depletionScale ps ≠ 0 := by
  induction ps with
  | nil => simp [depletionScale]
  | cons p ps ih =>
    exact mul_ne_zero (pow_ne_zero 2 p.ne_zero) ih

private theorem depletion_not_zero {k : ℤ} {C N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    (ps : List ℕ+) (hps : ∀ q ∈ ps, (q : ℕ).Prime)
    (hspan : depletion ps f.val ∈ degeneracySpan (depletionScale ps) f.val) :
    depletion ps f.val ≠ 0 := by
  let W := depletionScale ps * N
  have hCW : C ∣ W := hCN.trans (dvd_mul_left _ _)
  letI : NeZero W := ⟨mul_ne_zero (depletionScale_ne_zero ps) (NeZero.ne N)⟩
  let A := bundleCusp χ hCW (depletion ps f.val)
    (span_cuspData (cuspData_of_form f) hspan) (span_covariance hspan dvd_rfl)
  have he : (A.val : ℍ → ℂ) = depletion ps f.val := rfl
  have h1 := fourierCoeff_depletion_one hf ps hps A he
  intro h0
  rw [he,h0,fourierCoeff,qExpansion_zero,map_zero] at h1
  exact zero_ne_one h1

private theorem undo_depletion {k : ℤ} {C N M : ℕ}
    [NeZero C] [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ C}
    {hCN : C ∣ N} {hCM : C ∣ M} (hprim : χ.IsPrimitive)
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)} (hf : IsNewform f)
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)} (hg : IsNewform g)
    (ps : List ℕ+) (hps : ∀ q ∈ ps, (q : ℕ).Prime) (hn : ps.Nodup)
    (h : depletion ps f.val = depletion ps g.val) : (f.val : ℍ → ℂ) = g.val := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    have hps' q (hq : q ∈ ps) := hps q (List.mem_cons_of_mem p hq)
    obtain ⟨hnp, hns⟩ := List.nodup_cons.mp hn
    letI : NeZero (depletionScale ps) := ⟨depletionScale_ne_zero ps⟩
    have hD := coprime_depletionScale hp ps hps' hnp
    have hF := depletion_mem_span hf ps hps' hns
    have hG := depletion_mem_span hg ps hps' hns
    exact ih hps' hns (span_depletion_injective hprim p hp hD hf hg hF hG
      (depletion_not_zero hf ps hps' hF) (depletion_not_zero hg ps hps' hG) h)

end

private theorem strong_multiplicity {k : ℤ} {N M C B : ℕ} [NeZero C] [NeZero N] [NeZero M]
    {χ : DirichletCharacter ℂ C} {hCN : C ∣ N} {hCM : C ∣ M}
    {f : CuspFormWithCharacter k N (χ.changeLevel hCN)}
    {g : CuspFormWithCharacter k M (χ.changeLevel hCM)}
    (hf : IsNewform f) (hg : IsNewform g) (hN : N ∣ B) (hM : M ∣ B) (hB : B ≠ 0)
    (heq : ∀ p : ℕ, p.Prime → ¬ p ∣ B → fourierCoeff f.val p = fourierCoeff g.val p) :
    N = M ∧ (f.val : ℍ → ℂ) = g.val := by
  let ps := (primesDividing B).dedup
  have hps (p : ℕ+) (hp : p ∈ ps) : (p : ℕ).Prime := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
    exact Nat.prime_of_mem_primeFactorsList q.property
  have hcop (r : ℕ) : r.Coprime B ↔ ∀ p ∈ ps, ¬ (p : ℕ) ∣ r := by
    simpa only [ps, List.mem_dedup] using coprime_iff_of_primesDividing B r hB
  have hdep := depletion_eq_of_prime_eq hf hg hN hM heq ps hcop
  have hD := χ.conductor_dvd_level
  letI : NeZero χ.conductor := ⟨by
    intro h0
    rw [h0,zero_dvd_iff] at hD
    exact NeZero.ne C hD⟩
  have hprim := χ.primitiveCharacter_isPrimitive
  have h₁ : χ.changeLevel hCN = χ.primitiveCharacter.changeLevel (hD.trans hCN) := by
    rw [χ.primitiveCharacter.changeLevel_trans hD hCN, χ.changeLevel_primitiveCharacter]
  have h₂ : χ.changeLevel hCM = χ.primitiveCharacter.changeLevel (hD.trans hCM) := by
    rw [χ.primitiveCharacter.changeLevel_trans hD hCM, χ.changeLevel_primitiveCharacter]
  clear heq
  revert f g
  rw [h₁, h₂]
  intro f g hf hg he
  have he' := undo_depletion hprim hf hg ps hps (List.nodup_dedup _) he
  exact ⟨Nat.dvd_antisymm (level_dvd_of_newform_eq (g := g) hf he')
    (level_dvd_of_newform_eq (g := f) hg he'.symm), he'⟩

end OMA.S_mo_164223

open CongruenceSubgroup MeasureTheory UpperHalfPlane OMA.S_mo_164223
open scoped MatrixGroups ModularForm ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_164223.main := by
  intro k N M C n m χ hCN hCM f g hf hg hDistinct
  let B := (n : ℕ) * (N : ℕ) * ((m : ℕ) * (M : ℕ))
  have hN : (N : ℕ) ∣ B := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hM : (M : ℕ) ∣ B := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  letI : NeZero (C : ℕ) := ⟨C.ne_zero⟩
  letI : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  letI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  by_contra hne
  have heq (p : ℕ) (hp : p.Prime) (hgood : ¬ p ∣ B) :
      fourierCoeff f.val p = fourierCoeff g.val p := by
    by_contra hdiff
    exact hne (pairing_of_distinct_good_eigenvalues hf hg n m ⟨p, hp.pos⟩ hp hgood hdiff)
  obtain ⟨h₁, h₂⟩ := strong_multiplicity hf hg hN hM (by dsimp [B]; positivity) heq
  exact hDistinct.elim (fun h => h (Subtype.ext h₁)) (fun h => h h₂)

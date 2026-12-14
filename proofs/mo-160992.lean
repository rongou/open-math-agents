import OMAStatements.S_mo_160992

-- Crux: For every field k and every f : MvPowerSeries (Fin 2) k,
-- substituting X 0 = -X^4 and X 1 = X^3 gives zero if and only if
-- there exists g : MvPowerSeries (Fin 2) k with f = (X 0 ^ 3 + X 1 ^ 4) * g.

open OMA.S_mo_160992
open PowerSeries

noncomputable section

namespace OMA.Mo160992

variable {k : Type*} [Field k]

private theorem lowMul (f : PowerSeries k) {m n : ℕ} (h : m < n) :
    coeff m (X ^ n * f) = 0 :=
  (X_pow_dvd_iff.mp (dvd_mul_right _ _)) m h

private theorem tailMem (f : PowerSeries k) : X ^ 6 * f ∈ ParamRing k :=
  Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)

private def paramVars : Fin 2 → PowerSeries k := ![-X ^ 4, X ^ 3]

private theorem paramSubst : MvPowerSeries.HasSubst (paramVars (k := k)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  change constantCoeff (paramVars i) = 0
  rw [← coeff_zero_eq_constantCoeff]
  fin_cases i <;> norm_num [paramVars, coeff_X_pow]

private def parametrization : MvPowerSeries (Fin 2) k →ₐ[k] PowerSeries k :=
  MvPowerSeries.substAlgHom paramSubst

private theorem paramEquation : parametrization (equation k) = 0 := by
  unfold parametrization equation
  simp only [map_add, map_pow, MvPowerSeries.substAlgHom_X]
  change (-X ^ 4 : PowerSeries k) ^ 3 + (X ^ 3) ^ 4 = 0
  ring

private def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j]

@[simp] private theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]

@[simp] private theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

private def weight (d : Fin 2 →₀ ℕ) : ℕ := 4 * d 0 + 3 * d 1

private theorem paramProd (d : Fin 2 →₀ ℕ) :
    d.prod (fun s e => (paramVars (k := k) s) ^ e) =
      (-1 : PowerSeries k) ^ d 0 * X ^ weight d := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  change (-X ^ 4 : PowerSeries k) ^ d 0 * (X ^ 3) ^ d 1 = _
  rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  rfl

private theorem paramCoeff (f : MvPowerSeries (Fin 2) k) (n : ℕ) :
    coeff n (parametrization f) =
      ∑ᶠ d : Fin 2 →₀ ℕ,
        if n = weight d then f d * (-1 : k) ^ d 0 else 0 := by
  rw [parametrization, MvPowerSeries.substAlgHom_apply]
  unfold PowerSeries.coeff
  rw [MvPowerSeries.coeff_subst (paramSubst (k := k))]
  apply congrArg finsum
  funext d
  rw [paramProd]
  change f d • coeff n ((-1 : PowerSeries k) ^ d 0 * X ^ weight d) = _
  have hc : (-1 : PowerSeries k) ^ d 0 = C ((-1 : k) ^ d 0) := by simp
  rw [hc, coeff_C_mul, coeff_X_pow]
  split <;> simp_all [smul_eq_mul, mul_assoc]

private def divisionCoeff (f : MvPowerSeries (Fin 2) k) (i j : ℕ) : k :=
  f (exponent (i + 3) j) - (if 4 ≤ j then divisionCoeff f (i + 3) (j - 4) else 0)
termination_by j

private def divisionSeries (f : MvPowerSeries (Fin 2) k) : MvPowerSeries (Fin 2) k :=
  fun d => divisionCoeff f (d 0) (d 1)

private theorem xPower (s : Fin 2) (n : ℕ) :
    (MvPowerSeries.X s : MvPowerSeries (Fin 2) k) ^ n =
      MvPowerSeries.monomial (Finsupp.single s n) 1 := by
  rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow]
  apply congrArg (fun d => MvPowerSeries.monomial d (1 : k))
  apply Finsupp.ext
  intro i
  by_cases h : s = i <;> simp [Finsupp.single_apply, h]

private theorem remainderSmall (f : MvPowerSeries (Fin 2) k) (d : Fin 2 →₀ ℕ)
    (hd : 3 ≤ d 0) : (f - equation k * divisionSeries f) d = 0 := by
  change MvPowerSeries.coeff d (f - equation k * divisionSeries f) = 0
  rw [map_sub, equation, add_mul, map_add, xPower, xPower,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, if_pos hd, one_mul, MvPowerSeries.coeff_apply, divisionSeries, Finsupp.tsub_apply]
  simp only [Finsupp.single_apply, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), if_true, if_false, tsub_zero]
  rw [divisionCoeff]
  have he : exponent (d 0 - 3 + 3) (d 1) = d := by
    apply Finsupp.ext
    intro i
    fin_cases i
    · simpa using Nat.sub_add_cancel hd
    · simp
  rw [he, Nat.sub_add_cancel hd]
  split <;> ring

private theorem weightUnique {a b : Fin 2 →₀ ℕ} (ha : a 0 < 3) (hb : b 0 < 3)
    (h : weight a = weight b) : a = b := by
  unfold weight at h
  have h0 : a 0 = b 0 := by omega
  have h1 : a 1 = b 1 := by omega
  apply Finsupp.ext
  intro i
  fin_cases i <;> assumption

private theorem coeffSmall (f : MvPowerSeries (Fin 2) k)
    (hs : ∀ d : Fin 2 →₀ ℕ, 3 ≤ d 0 → f d = 0)
    (d : Fin 2 →₀ ℕ) (hd : d 0 < 3) :
    coeff (weight d) (parametrization f) = f d * (-1 : k) ^ d 0 := by
  rw [paramCoeff, finsum_eq_single _ d, if_pos rfl]
  intro e he
  split_ifs with h
  · have hh : 3 ≤ e 0 := by
      by_contra! hh
      exact he (weightUnique hh hd h.symm)
    simp [hs e hh]
  · rfl

private theorem paramZero (f : MvPowerSeries (Fin 2) k) :
    parametrization f = 0 ↔ equation k ∣ f := by
  constructor
  · intro hf
    let g := divisionSeries f
    let r := f - equation k * g
    have hr : parametrization r = 0 := by simp [r, hf, paramEquation]
    have hz : r = 0 := by
      ext d
      change r d = 0
      by_cases hd : 3 ≤ d 0
      · exact remainderSmall f d hd
      · have h := coeffSmall r (remainderSmall f) d (by omega)
        rw [hr, map_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact ⟨g, sub_eq_zero.mp hz⟩
  · rintro ⟨g, rfl⟩
    simp [paramEquation]

private theorem paramGaps (f : MvPowerSeries (Fin 2) k) :
    coeff 1 (parametrization f) = 0 ∧ coeff 2 (parametrization f) = 0 ∧
      coeff 5 (parametrization f) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [paramCoeff] <;> apply finsum_eq_zero_of_forall_eq_zero <;>
    intro d <;> rw [if_neg] <;> unfold weight <;> omega

private theorem existsWeight (n : ℕ) (h1 : n ≠ 1) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ d : Fin 2 →₀ ℕ, d 0 < 3 ∧ weight d = n := by
  by_cases h : n % 3 = 0
  · refine ⟨exponent 0 (n / 3), by simp, ?_⟩
    simp [weight]
    omega
  by_cases h' : n % 3 = 1
  · refine ⟨exponent 1 ((n - 4) / 3), by simp, ?_⟩
    simp [weight]
    omega
  · refine ⟨exponent 2 ((n - 8) / 3), by simp, ?_⟩
    simp [weight]
    omega

private theorem rangeGaps (p : PowerSeries k) (h1 : coeff 1 p = 0)
    (h2 : coeff 2 p = 0) (h5 : coeff 5 p = 0) :
    p ∈ parametrization.range := by
  let f : MvPowerSeries (Fin 2) k := fun d =>
    if d 0 < 3 then coeff (weight d) p / (-1 : k) ^ d 0 else 0
  refine ⟨f, ?_⟩
  ext n
  by_cases h : n = 1 ∨ n = 2 ∨ n = 5
  · obtain rfl | rfl | rfl := h
    · exact (paramGaps f).1.trans h1.symm
    · exact (paramGaps f).2.1.trans h2.symm
    · exact (paramGaps f).2.2.trans h5.symm
  · obtain ⟨d, hd, rfl⟩ := existsWeight n (by tauto) (by tauto) (by tauto)
    change coeff (weight d) (parametrization f) = _
    rw [coeffSmall f (fun e he => if_neg (by omega)) d hd]
    change (if d 0 < 3 then _ else 0) * _ = _
    rw [if_pos hd, div_mul_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

private theorem gapsParam (p : PowerSeries k) (h1 : coeff 1 p = 0)
    (h2 : coeff 2 p = 0) (h5 : coeff 5 p = 0) :
    p ∈ ParamRing k := by
  let q : PowerSeries k := C (coeff 0 p) + C (coeff 3 p) * X ^ 3 + C (coeff 4 p) * X ^ 4
  have hq : q ∈ ParamRing k := by
    have hc (a : k) : C a ∈ ParamRing k := (ParamRing k).algebraMap_mem a
    have h3 : (X : PowerSeries k) ^ 3 ∈ ParamRing k := Algebra.subset_adjoin (Or.inl (by simp))
    have h4 : (X : PowerSeries k) ^ 4 ∈ ParamRing k := Algebra.subset_adjoin (Or.inl (by simp))
    exact add_mem (add_mem (hc _) (mul_mem (hc _) h3)) (mul_mem (hc _) h4)
  have hd : X ^ 6 ∣ p - q := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    interval_cases n <;> simp [q, coeff_C, coeff_C_mul, coeff_X_pow, h1, h2, h5]
  obtain ⟨g, hg⟩ := hd
  exact (sub_eq_iff_eq_add.mp hg).symm ▸ add_mem (tailMem g) hq

private theorem paramRange : (parametrization (k := k)).range = ParamRing k := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact gapsParam _ (paramGaps f).1 (paramGaps f).2.1 (paramGaps f).2.2
  · apply Algebra.adjoin_le
    rintro p (hp | ⟨f, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      obtain rfl | rfl := hp <;> apply rangeGaps <;> norm_num [coeff_X_pow]
    · exact rangeGaps _ (lowMul _ (by decide)) (lowMul _ (by decide)) (lowMul _ (by decide))

private theorem paramEquiv :
    Nonempty ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {equation k}) ≃ₐ[k] ParamRing k) := by
  have hk : RingHom.ker (parametrization (k := k)) = Ideal.span {equation k} := by
    ext f
    exact (paramZero f).trans Ideal.mem_span_singleton.symm
  rw [← paramRange, ← hk]
  exact ⟨Ideal.quotientKerEquivRange (parametrization (k := k))⟩

end OMA.Mo160992

namespace OMA.Mo160992

variable {k : Type*} [Field k]

private abbrev Vec (k : Type*) [Field k] := Fin 2 → PowerSeries k
private abbrev Mat (k : Type*) [Field k] := Matrix (Fin 2) (Fin 2) (PowerSeries k)

private def vgen : Vec k := ![X, X ^ 2]
private def wgen : Vec k := ![X ^ 2, 0]

private def basisVec (j : Fin 2) : Vec k := Pi.single j 1

private theorem basisVec_zero : basisVec (k := k) 0 = ![1, 0] := by
  funext i
  fin_cases i <;> simp [basisVec]

private theorem basisVec_one : basisVec (k := k) 1 = ![0, 1] := by
  funext i
  fin_cases i <;> simp [basisVec]

private theorem basisMem (b : Bool) (j : Fin 2) : basisVec (k := k) j ∈ lattice k b := by
  apply Submodule.subset_span
  fin_cases j
  · change basisVec (k := k) 0 ∈ _
    rw [basisVec_zero]
    exact Or.inl (Or.inl (by simp))
  · change basisVec (k := k) 1 ∈ _
    rw [basisVec_one]
    exact Or.inl (Or.inl (by simp))

private theorem vgenMem (b : Bool) : vgen (k := k) ∈ lattice k b :=
  Submodule.subset_span (Or.inl (Or.inl (by simp [vgen])))

private theorem wgenMem : wgen (k := k) ∈ lattice k true :=
  Submodule.subset_span (Or.inl (Or.inr (by simp [wgen])))

private theorem tailLat (b : Bool) (v : Vec k) : (fun i => X ^ 3 * v i) ∈ lattice k b :=
  Submodule.subset_span (Or.inr ⟨v, rfl⟩)

private theorem c0mul (a b : PowerSeries k) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by
  simp [coeff_zero_eq_constantCoeff]
 
private theorem c1mul (a b : PowerSeries k) :
    coeff 1 (a * b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ, add_comm]

private theorem c2mul (a b : PowerSeries k) :
    coeff 2 (a * b) = coeff 0 a * coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a * coeff 0 b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ]

private theorem scale_apply (r : ParamRing k) (v : Vec k) (i : Fin 2) :
    (r • v) i = (r : PowerSeries k) * v i := rfl

private def jet (b : Bool) (v : Vec k) : Prop :=
  coeff 1 (v 1) = 0 ∧ coeff 2 (v 1) = coeff 1 (v 0) ∧
    (b = false → coeff 2 (v 0) = 0)

private def jetSpace (b : Bool) : Submodule (ParamRing k) (Vec k) where
  carrier := {v | jet b v}
  zero_mem' := by simp [jet]
  add_mem' := by
    intro u v hu hv
    obtain ⟨h1, h2, h3⟩ := hu
    obtain ⟨g1, g2, g3⟩ := hv
    change jet b (u + v)
    simp only [jet, Pi.add_apply, map_add, h1, h2, g1, g2, add_zero, true_and]
    intro hb
    rw [h3 hb, g3 hb, add_zero]
  smul_mem' := by
    intro r v hv
    obtain ⟨h1, h2, h3⟩ := hv
    have hmem : (r : PowerSeries k) ∈ (parametrization (k := k)).range := by
      rw [paramRange]
      exact r.property
    obtain ⟨f, hf⟩ := hmem
    change parametrization f = (r : PowerSeries k) at hf
    have h := paramGaps f
    rw [hf] at h
    change jet b (r • v)
    simp only [jet, scale_apply, c1mul, c2mul, h.1, h.2.1, zero_mul, add_zero,
      h1, h2, mul_zero, true_and]
    intro hb
    rw [h3 hb, mul_zero]

private theorem tailJets (v : Vec k) (b : Bool) : jet b (fun i => X ^ 3 * v i) := by
  have h1 (f : PowerSeries k) : coeff 1 (X ^ 3 * f) = 0 := lowMul f (by decide)
  have h2 (f : PowerSeries k) : coeff 2 (X ^ 3 * f) = 0 := lowMul f (by decide)
  simp [jet, h1, h2]

private theorem latticeJets {v : Vec k} {b : Bool} : v ∈ lattice k b ↔ jet b v := by
  constructor
  · change v ∈ lattice k b → v ∈ jetSpace b
    apply show lattice k b ≤ jetSpace b from Submodule.span_le.mpr ?_
    intro u hu
    change jet b u
    rcases hu with (hu | ⟨w, rfl⟩)
    · rcases hu with (hu | hu)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with (rfl | rfl | rfl) <;> simp [jet, coeff_one, coeff_X, coeff_X_pow]
      · cases b
        · simpa using hu
        · have he : u = wgen := by simpa [wgen] using hu
          subst u
          simp [jet, wgen, coeff_X_pow]
    · exact tailJets w b
  · rintro ⟨h1, h2, h3⟩
    let r (a : k) : ParamRing k := algebraMap k _ a
    let d : k := if b then coeff 2 (v 0) else 0
    have hd : d = coeff 2 (v 0) := by cases b <;> simp_all [d]
    let q : Vec k := r (coeff 0 (v 0)) • basisVec 0 + r (coeff 0 (v 1)) • basisVec 1 +
      r (coeff 1 (v 0)) • vgen + r d • wgen
    have hw : r d • wgen (k := k) ∈ lattice k b := by
      cases b
      · simp [d, r]
      · exact Submodule.smul_mem _ _ wgenMem
    have hq : q ∈ lattice k b :=
      add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (basisMem _ _))
        (Submodule.smul_mem _ _ (basisMem _ _))) (Submodule.smul_mem _ _ (vgenMem _))) hw
    have hr (i : Fin 2) : X ^ 3 ∣ v i - q i := by
      apply X_pow_dvd_iff.mpr
      intro n hn
      have hr' (a : k) : (r a : PowerSeries k) = C a := rfl
      simp only [q, Pi.add_apply, scale_apply, hr']
      fin_cases i <;> interval_cases n <;>
        simp [vgen, wgen, basisVec_zero, basisVec_one,
          coeff_C_mul, coeff_one, coeff_X, coeff_X_pow, h1, h2, hd]
    choose t ht using hr
    have he : v - q = fun i => X ^ 3 * t i := funext ht
    exact (sub_add_cancel v q) ▸ add_mem (he ▸ tailLat b t : v - q ∈ lattice k b) hq

private theorem seriesFinite : Module.Finite (ParamRing k) (PowerSeries k) := by
  let S : Set (PowerSeries k) := (fun i : ℕ => X ^ i) '' (↑(Finset.range 6) : Set ℕ)
  let N := Submodule.span (ParamRing k) S
  have hgen {i : ℕ} (hi : i < 6) : X ^ i ∈ N :=
    Submodule.subset_span ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hn : N = ⊤ := by
    apply top_unique
    intro f _
    change f ∈ N
    let q := ∑ i ∈ Finset.range 6, C (coeff i f) * X ^ i
    have hq : q ∈ N := by
      apply N.sum_mem
      intro i hi
      exact N.smul_mem (algebraMap k (ParamRing k) (coeff i f)) (hgen (Finset.mem_range.mp hi))
    have hd : X ^ 6 ∣ f - q := by
      apply X_pow_dvd_iff.mpr
      intro n hn
      have hh : n ∈ Finset.range 6 := Finset.mem_range.mpr hn
      simp [q, coeff_C_mul, coeff_X_pow, Finset.sum_eq_single n, hh, eq_comm]
    obtain ⟨g, hg⟩ := hd
    have ht : X ^ 6 * g ∈ N := by
      have h : (1 : PowerSeries k) ∈ N := by simpa using hgen (i := 0) (by decide)
      simpa [Subalgebra.smul_def, smul_eq_mul] using
        N.smul_mem (⟨X ^ 6 * g, tailMem g⟩ : ParamRing k) h
    exact (sub_eq_iff_eq_add.mp hg).symm ▸ add_mem ht hq
  apply Module.Finite.of_fg_top
  rw [← hn]
  exact Submodule.fg_span ((Finset.range 6).finite_toSet.image _)

private theorem latticeFinite (b : Bool) : Module.Finite (ParamRing k) (lattice k b) := by
  letI := seriesFinite (k := k)
  let T : Vec k →ₗ[ParamRing k] Vec k :=
    { toFun := fun v i => X ^ 3 * v i
      map_add' := by intro a c; funext i; simp [mul_add]
      map_smul' := by intro a v; funext i; simp [scale_apply, mul_left_comm] }
  have hs : ({![1, 0], ![0, 1], vgen (k := k)} ∪
      (if b then {wgen (k := k)} else ∅) : Set (Vec k)).Finite := by
    cases b <;> simp
  have hT : T.range.FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map T
  have hL : (lattice k b).FG := by
    change (Submodule.span _ (_ ∪ Set.range T)).FG
    rw [Submodule.span_union]
    have hr : Submodule.span (ParamRing k) (Set.range T) = T.range := Submodule.span_eq T.range
    rw [hr]
    exact (Submodule.fg_span hs).sup hT
  exact Module.Finite.of_fg_top ((Submodule.fg_top _).mpr hL)

private def scaled (v : Vec k) (i : Fin 2) : ParamRing k := ⟨X ^ 6 * v i, tailMem _⟩
private def conductor : ParamRing k := ⟨X ^ 6 * 1, tailMem 1⟩

private theorem scale_cancel {a b : PowerSeries k} (h : X ^ 6 * a = X ^ 6 * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

private def intoFree (b : Bool) : lattice k b →ₗ[ParamRing k] (Fin 2 → ParamRing k) where
  toFun v := scaled v
  map_add' := by
    intro u v
    funext i
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' := by
    intro r v
    funext i
    apply Subtype.ext
    exact mul_left_comm _ _ _

private def basisLat (b : Bool) (j : Fin 2) : lattice k b := ⟨basisVec j, basisMem b j⟩

private def fromFree (b : Bool) : (Fin 2 → ParamRing k) →ₗ[ParamRing k] lattice k b where
  toFun r := r 0 • basisLat b 0 + r 1 • basisLat b 1
  map_add' := by
    intro r s
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' := by
    intro a r
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]

private theorem fromFree_apply (b : Bool) (r : Fin 2 → ParamRing k) (i : Fin 2) :
    ((fromFree b r : lattice k b) : Vec k) i = r i := by
  change (r 0 : PowerSeries k) * basisVec 0 i + (r 1 : PowerSeries k) * basisVec 1 i = _
  fin_cases i <;> simp [basisVec]

private theorem latticeRank (b : Bool) : Module.rank (ParamRing k) (lattice k b) = 2 := by
  have hi : Function.Injective (intoFree (k := k) b) := by
    intro u v h
    apply Subtype.ext
    funext i
    exact scale_cancel (congrArg (fun r : Fin 2 → ParamRing k => (r i : PowerSeries k)) h)
  have hj : Function.Injective (fromFree (k := k) b) := by
    intro u v h
    funext i
    apply Subtype.ext
    simpa only [fromFree_apply] using congrArg (fun r : lattice k b => (r : Vec k) i) h
  have h := le_antisymm ((intoFree b).rank_le_of_injective hi) ((fromFree b).rank_le_of_injective hj)
  simpa [rank_fun'] using h

end OMA.Mo160992

namespace OMA.Mo160992

variable {k : Type*} [Field k]

private def matrixOf {a b : Bool} (f : lattice k a →ₗ[ParamRing k] lattice k b) : Mat k :=
  fun i j => (f (basisLat a j) : Vec k) i

private theorem matrixOf_apply {a b : Bool} (f : lattice k a →ₗ[ParamRing k] lattice k b)
    (v : lattice k a) : (f v : Vec k) = (matrixOf f).mulVec (v : Vec k) := by
  have hs : conductor (k := k) • v = fromFree a (scaled v) := by
    apply Subtype.ext
    funext i
    rw [fromFree_apply]
    change X ^ 6 * 1 * (v : Vec k) i = X ^ 6 * (v : Vec k) i
    rw [mul_one]
  funext i
  have hf := congrArg (fun u : lattice k a => (f u : Vec k) i) hs
  simp only [fromFree, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul] at hf
  change (X ^ 6 * 1) * (f v : Vec k) i =
    (X ^ 6 * (v : Vec k) 0) * matrixOf f i 0 + (X ^ 6 * (v : Vec k) 1) * matrixOf f i 1 at hf
  apply scale_cancel
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one, one_mul, mul_add,
    mul_assoc, mul_comm, mul_left_comm] using hf

private theorem matrixOf_injective {a b : Bool} :
    Function.Injective (matrixOf (k := k) (a := a) (b := b)) := by
  intro f g h
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [matrixOf_apply, matrixOf_apply, h]

private theorem matrixOf_comp {a b c : Bool}
    (f : lattice k b →ₗ[ParamRing k] lattice k c) (g : lattice k a →ₗ[ParamRing k] lattice k b) :
    matrixOf (f.comp g) = matrixOf f * matrixOf g := by
  apply Matrix.ext
  intro i j
  change (f (g (basisLat a j)) : Vec k) i = _
  rw [matrixOf_apply]
  rfl

private theorem matrixOf_id (b : Bool) :
    matrixOf (LinearMap.id : lattice k b →ₗ[ParamRing k] lattice k b) = 1 := by
  apply Matrix.ext
  intro i j
  change basisVec (k := k) j i = _
  fin_cases i <;> fin_cases j <;> simp [basisVec, Matrix.one_apply]

private def endMatrix (b : Bool) : Module.End (ParamRing k) (lattice k b) →+* Mat k where
  toFun := matrixOf
  map_one' := matrixOf_id b
  map_mul' := matrixOf_comp
  map_zero' := by ext i j; rfl
  map_add' := by intro f g; ext i j; rfl

private theorem basisAction (A : Mat k) (j : Fin 2) :
    A.mulVec (basisVec j) = fun i => A i j := Matrix.mulVec_single_one A j

private theorem tailAction (A : Mat k) (v : Vec k) :
    A.mulVec (fun i => X ^ 3 * v i) = fun i => X ^ 3 * (A.mulVec v) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem preserveGenerators (b : Bool) (A : Mat k)
    (hB : ∀ j, jet b (fun i => A i j)) (hV : jet b (A.mulVec vgen))
    (hW : b = true → jet b (A.mulVec wgen)) :
    ∀ v ∈ lattice k b, A.mulVec v ∈ lattice k b := by
  let T : Vec k →ₗ[ParamRing k] Vec k := (Matrix.toLin' A).restrictScalars _
  have hT (v : Vec k) : T v = A.mulVec v := Matrix.toLin'_apply _ _
  intro v hv
  change T v ∈ lattice k b
  apply (show lattice k b ≤ (lattice k b).comap T from Submodule.span_le.mpr ?_) hv
  intro u hu
  change T u ∈ lattice k b
  rw [hT]
  rcases hu with ((hu | hu) | ⟨w, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with (rfl | rfl | rfl)
    · rw [← basisVec_zero, basisAction]
      exact latticeJets.mpr (hB 0)
    · rw [← basisVec_one, basisAction]
      exact latticeJets.mpr (hB 1)
    · exact latticeJets.mpr hV
  · by_cases hb : b = true
    · simp only [hb, if_pos, Set.mem_singleton_iff] at hu
      subst u
      exact latticeJets.mpr (hW hb)
    · simp [hb] at hu
  · rw [tailAction]
    exact tailLat b _

private theorem vgenJets (b : Bool) (A : Mat k) :
    jet b (A.mulVec vgen) ↔
      coeff 0 (A 1 0) = 0 ∧ coeff 1 (A 1 0) + coeff 0 (A 1 1) = coeff 0 (A 0 0) ∧
      (b = false → coeff 1 (A 0 0) + coeff 0 (A 0 1) = 0) := by
  simp [Matrix.mulVec_fin_two, vgen, jet, c1mul, c2mul, coeff_X, coeff_X_pow]

private theorem wgenJets (b : Bool) (A : Mat k) :
    jet b (A.mulVec wgen) ↔
      coeff 0 (A 1 0) = 0 ∧ (b = false → coeff 0 (A 0 0) = 0) := by
  simp [Matrix.mulVec_fin_two, wgen, jet, c1mul, c2mul, coeff_X_pow]

private theorem blockEntries (n : ℕ) (A : Mat k) (a b c d : k) :
    block n A = !![a, b; c, d] ↔
      coeff n (A 0 0) = a ∧ coeff n (A 0 1) = b ∧
      coeff n (A 1 0) = c ∧ coeff n (A 1 1) = d := by
  constructor
  · intro h
    exact ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 0) 1,
      congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> assumption

private theorem orderPreserves (b : Bool) (A : Mat k) :
    (∀ v ∈ lattice k b, A.mulVec v ∈ lattice k b) ↔ coefficientOrder b A := by
  constructor
  · intro h
    have hB (j : Fin 2) : jet b (fun i => A i j) := by
      rw [← basisAction]
      exact latticeJets.mp (h _ (basisMem b j))
    have hV := (vgenJets b A).mp (latticeJets.mp (h _ (vgenMem b)))
    obtain ⟨hV0, hVd, hVt⟩ := hV
    obtain ⟨hB01, hB02, hB03⟩ := hB 0
    obtain ⟨hB11, hB12, hB13⟩ := hB 1
    change coeff 1 (A 1 0) = 0 at hB01
    have hdiag : coeff 0 (A 1 1) = coeff 0 (A 0 0) := by simpa [hB01] using hVd
    cases b
    · have hneg : coeff 1 (A 0 0) = -coeff 0 (A 0 1) := eq_neg_of_add_eq_zero_left (hVt rfl)
      refine ⟨coeff 0 (A 0 0), coeff 0 (A 0 1), coeff 1 (A 0 1), ?_, ?_, ?_⟩
      · exact (blockEntries ..).mpr ⟨rfl, rfl, hV0, hdiag⟩
      · exact (blockEntries ..).mpr ⟨hneg, rfl, hB01, hB11⟩
      · exact (blockEntries ..).mpr ⟨hB03 rfl, hB13 rfl, hB02.trans hneg, hB12⟩
    · refine ⟨coeff 0 (A 0 0), coeff 0 (A 0 1), coeff 1 (A 0 0), coeff 1 (A 0 1),
        coeff 2 (A 0 0), coeff 2 (A 0 1), ?_, ?_, ?_⟩
      · exact (blockEntries ..).mpr ⟨rfl, rfl, hV0, hdiag⟩
      · exact (blockEntries ..).mpr ⟨rfl, rfl, hB01, hB11⟩
      · exact (blockEntries ..).mpr ⟨rfl, rfl, hB02, hB12⟩
  · intro h
    apply preserveGenerators
    · intro j
      cases b
      · obtain ⟨a, c, d, h0, h1, h2⟩ := h
        obtain ⟨_, _, h10, h11⟩ := (blockEntries ..).mp h1
        obtain ⟨g00, g01, g10, g11⟩ := (blockEntries ..).mp h2
        have f00 := ((blockEntries ..).mp h1).1
        have f01 := ((blockEntries ..).mp h1).2.1
        fin_cases j
        · change jet false (fun i => A i 0)
          exact ⟨h10, g10.trans f00.symm, fun _ => g00⟩
        · change jet false (fun i => A i 1)
          exact ⟨h11, g11.trans f01.symm, fun _ => g01⟩
      · obtain ⟨a, c, d, e, f, g, h0, h1, h2⟩ := h
        obtain ⟨f00, f01, f10, f11⟩ := (blockEntries ..).mp h1
        obtain ⟨_, _, g10, g11⟩ := (blockEntries ..).mp h2
        fin_cases j
        · change jet true (fun i => A i 0)
          exact ⟨f10, g10.trans f00.symm, by simp⟩
        · change jet true (fun i => A i 1)
          exact ⟨f11, g11.trans f01.symm, by simp⟩
    · apply (vgenJets b A).mpr
      cases b
      · obtain ⟨a, c, d, h0, h1, _⟩ := h
        obtain ⟨e00, e01, e10, e11⟩ := (blockEntries ..).mp h0
        obtain ⟨f00, _, f10, _⟩ := (blockEntries ..).mp h1
        simp [e00, e01, e10, e11, f00, f10]
      · obtain ⟨a, c, d, e, f, g, h0, h1, _⟩ := h
        obtain ⟨e00, _, e10, e11⟩ := (blockEntries ..).mp h0
        obtain ⟨_, _, f10, _⟩ := (blockEntries ..).mp h1
        simp [e00, e10, e11, f10]
    · rintro rfl
      obtain ⟨a, c, d, e, f, g, h0, _, _⟩ := h
      exact (wgenJets true A).mpr ⟨((blockEntries ..).mp h0).2.2.1, by simp⟩

private theorem endRange (b : Bool) (A : Mat k) :
    A ∈ Set.range (endMatrix b) ↔ coefficientOrder b A := by
  rw [← orderPreserves]
  constructor
  · rintro ⟨f, rfl⟩ v hv
    change (matrixOf f).mulVec v ∈ lattice k b
    rw [← matrixOf_apply f (⟨v, hv⟩ : lattice k b)]
    exact (f ⟨v, hv⟩).property
  · intro h
    let T : Vec k →ₗ[ParamRing k] Vec k := (Matrix.toLin' A).restrictScalars _
    let f : Module.End (ParamRing k) (lattice k b) :=
      (T.comp (lattice k b).subtype).codRestrict _ (fun v => h v v.property)
    refine ⟨f, ?_⟩
    apply Matrix.ext
    intro i j
    change (T (basisVec j)) i = A i j
    change (A.mulVec (basisVec j)) i = A i j
    rw [basisAction]

private theorem latticesDistinct :
    ¬ Nonempty (lattice k false ≃ₗ[ParamRing k] lattice k true) := by
  rintro ⟨e⟩
  let A := matrixOf e.toLinearMap
  let B := matrixOf e.symm.toLinearMap
  have hW : jet false (B.mulVec wgen) := by
    let w : lattice k true := ⟨wgen, wgenMem⟩
    rw [← matrixOf_apply e.symm.toLinearMap w]
    exact latticeJets.mp (e.symm w).property
  obtain ⟨h10, h00⟩ := (wgenJets false B).mp hW
  have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact e.apply_symm_apply v
  have hAB : A * B = 1 := by
    rw [← matrixOf_comp, he, matrixOf_id]
  have h := congrArg (fun M : Mat k => coeff 0 (M 0 0)) hAB
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, c0mul, h10, h00 rfl,
    mul_zero, add_zero, Matrix.one_apply, if_pos rfl, if_true, coeff_one, zero_ne_one] at h

end OMA.Mo160992

namespace OMA.Mo160992

variable {k : Type*} [Field k]

private theorem matrixIdemZero (A : Mat k) (hA : A * A = A)
    (h00 : coeff 0 (A 0 0) = 0) (h10 : coeff 0 (A 1 0) = 0) (h11 : coeff 0 (A 1 1) = 0) :
    A = 0 := by
  have h01 : coeff 0 (A 0 1) = 0 := by
    have h := congrArg (fun M : Mat k => coeff 0 (M 0 1)) hA
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, map_add, c0mul, h00, h11,
      zero_mul, mul_zero, zero_add] using h.symm
  have hb (i j : Fin 2) : X ^ 1 ∣ A i j := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have h : n = 0 := by omega
    subst n
    fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11
  have hd (n : ℕ) (i j : Fin 2) : X ^ n ∣ A i j := by
    induction n generalizing i j with
    | zero => simp
    | succ n ih =>
      rw [← hA, Matrix.mul_apply, pow_succ']
      apply Finset.dvd_sum
      intro l _
      simpa only [pow_one] using mul_dvd_mul (hb i l) (ih l j)
  ext i j n
  exact (X_pow_dvd_iff.mp (hd (n + 1) i j) n (by omega)).trans (map_zero _).symm

private theorem orderDiagonal (b : Bool) (A : Mat k) (h : coefficientOrder b A) :
    coeff 0 (A 1 0) = 0 ∧ coeff 0 (A 1 1) = coeff 0 (A 0 0) := by
  have h0 : ∃ a c : k, block 0 A = !![a, c; 0, a] := by
    cases b
    · obtain ⟨a, c, _, h0, _, _⟩ := h
      exact ⟨a, c, h0⟩
    · obtain ⟨a, c, _, _, _, _, h0, _, _⟩ := h
      exact ⟨a, c, h0⟩
  obtain ⟨a, c, h0⟩ := h0
  obtain ⟨h00, _, h10, h11⟩ := (blockEntries ..).mp h0
  exact ⟨h10, h11.trans h00.symm⟩

private theorem latticeIdempotents (b : Bool) (e : Module.End (ParamRing k) (lattice k b))
    (he : e * e = e) : e = 0 ∨ e = 1 := by
  let A := endMatrix b e
  have hA : A * A = A := by
    change endMatrix b e * endMatrix b e = endMatrix b e
    rw [← map_mul, he]
  have ho : coefficientOrder b A := (endRange b A).mp ⟨e, rfl⟩
  obtain ⟨h10, h11⟩ := orderDiagonal b A ho
  have ha := congrArg (fun M : Mat k => coeff 0 (M 0 0)) hA
  have haa : coeff 0 (A 0 0) * coeff 0 (A 0 0) = coeff 0 (A 0 0) := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, map_add, c0mul, h10,
      mul_zero, add_zero] using ha
  have hz : coeff 0 (A 0 0) * (coeff 0 (A 0 0) - 1) = 0 := by
    rw [mul_sub, mul_one, haa, sub_self]
  have hinj : Function.Injective (endMatrix (k := k) b) := matrixOf_injective
  rcases mul_eq_zero.mp hz with h0 | h1
  · left
    apply hinj
    rw [map_zero]
    exact matrixIdemZero A hA h0 h10 (h11.trans h0)
  · right
    have h01 := sub_eq_zero.mp h1
    have hB : (1 - A) * (1 - A) = 1 - A := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hA, sub_self, sub_zero]
    have hB00 : coeff 0 ((1 - A) 0 0) = 0 := by
      change coeff 0 ((1 : Mat k) 0 0 - A 0 0) = 0
      simp only [map_sub, Matrix.one_apply, if_pos rfl, if_true, coeff_one, h01, sub_self]
    have hB10 : coeff 0 ((1 - A) 1 0) = 0 := by
      change coeff 0 ((1 : Mat k) 1 0 - A 1 0) = 0
      simp only [map_sub, Matrix.one_apply, if_neg (by decide : (1 : Fin 2) ≠ 0),
        map_zero, h10, sub_zero]
    have hB11 : coeff 0 ((1 - A) 1 1) = 0 := by
      change coeff 0 ((1 : Mat k) 1 1 - A 1 1) = 0
      simp only [map_sub, Matrix.one_apply, if_pos rfl, if_true, coeff_one, h11, h01, sub_self]
    apply hinj
    rw [map_one]
    exact (sub_eq_zero.mp (matrixIdemZero (1 - A) hB hB00 hB10 hB11)).symm

end OMA.Mo160992

open OMA.Mo160992 in
theorem OMA.solution : type_of% @OMA.S_mo_160992.main := by
  intro k _ _ _
  refine ⟨paramEquiv, latticesDistinct, ?_⟩
  intro b
  exact ⟨latticeFinite b, latticeRank b, latticeIdempotents b, endMatrix b,
    matrixOf_injective, endRange b⟩


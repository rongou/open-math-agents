import OMAStatements.S_mo_447330
import Mathlib
-- Credit: @pankajarm

namespace OMA.P447330

universe u
open PowerSeries OMA.S_mo_447330

section core
variable {R : Type*} [CommRing R]

lemma hS {s : PowerSeries R} (h : constantCoeff s = 0) : HasSubst s :=
  HasSubst.of_constantCoeff_zero' h

lemma const_subst (f s : PowerSeries R) (hs : constantCoeff s = 0) :
    constantCoeff (f.subst s) = constantCoeff f := by
  nth_rewrite 1 [eq_X_mul_shift_add_const f]
  rw [subst_add (hS hs), subst_mul (hS hs), subst_X (hS hs), subst_C]
  simp [hs]
  exact MvPowerSeries.constantCoeff_C _

lemma usubst_val (H : (PowerSeries R)ˣ) (s : PowerSeries R) (hs : s.constantCoeff = 0) :
    (unitSubst H s hs).val = H.val.subst s := by
  simp [unitSubst, coe_substAlgHom]

lemma usubst_inv (H : (PowerSeries R)ˣ) (s : PowerSeries R) (hs : s.constantCoeff = 0) :
    unitSubst H⁻¹ s hs = (unitSubst H s hs)⁻¹ := map_inv _ _

lemma usubst_zpow (H : (PowerSeries R)ˣ) (s : PowerSeries R) (hs : s.constantCoeff = 0)
    (m : ℤ) : unitSubst (H ^ m) s hs = (unitSubst H s hs) ^ m := map_zpow _ _ _

lemma usubst_congr (H : (PowerSeries R)ˣ) {s s' : PowerSeries R} (hs : s.constantCoeff = 0)
    (hs' : s'.constantCoeff = 0) (h : s = s') : unitSubst H s hs = unitSubst H s' hs' := by
  subst h; rfl

lemma rev_const (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    (inverseReversion K hK m).constantCoeff = 0 := by
  unfold inverseReversion revertSeries; apply constantCoeff_substInvOfIsUnit

lemma rev_right (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    (X * (K ^ m).val).subst (inverseReversion K hK m) = X := by
  unfold inverseReversion revertSeries inverseArgument
  exact subst_substInvOfIsUnit_right _ (by simp) _

lemma rev_left (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    (inverseReversion K hK m).subst (X * (K ^ m).val) = X := by
  unfold inverseReversion revertSeries inverseArgument
  exact subst_substInvOfIsUnit_left _ (by simp) _

lemma fam_eq (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    inversionFamily K hK m = (unitSubst K (inverseReversion K hK m) (rev_const K hK m))⁻¹ := by
  unfold inversionFamily; rw [usubst_inv]

lemma G1 (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    inverseReversion K hK m = X * ((inversionFamily K hK m) ^ m).val := by
  have hr := rev_right K hK m
  rw [subst_mul (hS (rev_const K hK m)), subst_X (hS (rev_const K hK m)),
    ← usubst_val (K ^ m) _ (rev_const K hK m), usubst_zpow] at hr
  rw [fam_eq, inv_zpow, ← hr, mul_assoc, Units.mul_inv, mul_one]

lemma G2 (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) (r : PowerSeries R)
    (hr0 : r.constantCoeff = 0) (hr : (X * (K ^ m).val).subst r = X) :
    r = inverseReversion K hK m := by
  have h1 : HasSubst (X * (K ^ m).val) := hS (by simp)
  have e1 := subst_comp_subst_apply h1 (hS hr0) (inverseReversion K hK m)
  rw [hr, X_subst, rev_left, subst_X (hS hr0)] at e1
  exact e1

lemma charA (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ)
    (B : (PowerSeries R)ˣ) (hB : unitSubst K⁻¹ (X * (B ^ m).val) (by simp) = B) :
    inversionFamily K hK m = B := by
  have hr0 : (X * (B ^ m).val).constantCoeff = 0 := by simp
  have key : (X * (K ^ m).val).subst (X * (B ^ m).val) = X := by
    rw [subst_mul (hS hr0), subst_X (hS hr0), ← usubst_val (K ^ m) _ hr0, usubst_zpow]
    have : unitSubst K (X * (B ^ m).val) hr0 = B⁻¹ := by
      rw [← inv_inv (unitSubst K _ hr0), ← usubst_inv, hB]
    rw [this, mul_assoc, inv_zpow, Units.mul_inv, mul_one]
  have e := G2 K hK m _ hr0 key
  unfold inversionFamily
  rw [← usubst_congr K⁻¹ hr0 (rev_const K hK m) e, hB]

lemma unit_const_one (A : (PowerSeries R)ˣ) : IsUnit (constantCoeff A.val) :=
  A.isUnit.map constantCoeff

lemma Gi (K K' : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1)
    (hK' : K'.val.constantCoeff = 1) (m : ℕ) (hm : m ≠ 0)
    (hKK : K'.val = K.val.subst ((X : PowerSeries R) ^ m)) :
    (inversionFamily K' hK' 1).val =
      (inversionFamily K hK m).val.subst ((X : PowerSeries R) ^ m) := by
  have hxm : ((X : PowerSeries R) ^ m).constantCoeff = 0 := by simp [hm]
  set B := inversionFamily K hK m with hBdef
  have e : inversionFamily K' hK' 1 = unitSubst B (X ^ m) hxm := by
    apply charA
    apply Units.ext
    have hK'u : K' = unitSubst K (X ^ m) hxm := Units.ext (by rw [usubst_val]; exact hKK)
    have h0 : (X * ((unitSubst B (X ^ m) hxm) ^ (1 : ℤ)).val).constantCoeff = 0 := by simp
    rw [usubst_val, zpow_one, usubst_val, hK'u, ← usubst_inv, usubst_val,
      subst_comp_subst_apply (hS hxm) (hS (by simp)), subst_pow (hS (by simp)),
      subst_X (hS (by simp))]
    have : (X * (B.val.subst ((X : PowerSeries R) ^ m))) ^ m =
        (inverseReversion K hK m).subst ((X : PowerSeries R) ^ m) := by
      rw [G1, subst_mul (hS hxm), subst_X (hS hxm), mul_pow, zpow_natCast, Units.val_pow_eq_pow_val,
        subst_pow (hS hxm)]
    rw [this, ← subst_comp_subst_apply (hS (rev_const K hK m)) (hS hxm), hBdef,
      ← usubst_val K⁻¹ _ (rev_const K hK m)]
    rfl
  rw [e, usubst_val]

lemma coeff_mul_subst (f : PowerSeries R) (m n : ℕ) (hm : m ≠ 0) :
    coeff (m * n) (f.subst ((X : PowerSeries R) ^ m)) = coeff n f := by
  rw [coeff_subst_X_pow hm]
  simp [Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]

lemma RL (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) (m : ℤ) :
    (X * ((inversionFamily K hK m)⁻¹).val).subst (X * (inversionFamily K hK (m + 1)).val) = X ∧
    (X * (inversionFamily K hK (m + 1)).val).subst (X * ((inversionFamily K hK m)⁻¹).val) = X := by
  set A1 := inversionFamily K hK (m + 1) with hA1
  set s1 := inverseReversion K hK (m + 1) with hs1
  set s0 := inverseReversion K hK m with hs0
  set hi := X * A1.val with hhi
  have hi0 : hi.constantCoeff = 0 := by simp [hhi]
  have c1 : s1.constantCoeff = 0 := rev_const K hK (m + 1)
  have c0 : s0.constantCoeff = 0 := rev_const K hK m
  have uK1 : unitSubst K s1 c1 = A1⁻¹ := by rw [hA1, fam_eq, inv_inv]
  have step1 : (X * (K ^ m).val).subst s1 = hi := by
    rw [subst_mul (hS c1), subst_X (hS c1), ← usubst_val (K ^ m) _ c1, usubst_zpow, uK1]
    rw [hs1, G1, ← hA1, mul_assoc, ← Units.val_mul]
    congr 2
    rw [zpow_add_one, inv_zpow, mul_comm (A1 ^ m) A1, mul_assoc, mul_inv_cancel, mul_one]
  have step2 : s0.subst hi = s1 := by
    have cX : constantCoeff (X * (K ^ m).val) = 0 := by simp
    have e1 := subst_comp_subst_apply (hS cX) (hS c1) s0
    rw [step1, hs0, rev_left, subst_X (hS c1)] at e1
    exact e1.symm
  have step3 : (X * ((inversionFamily K hK m)⁻¹).val).subst hi = X := by
    rw [fam_eq, inv_inv, usubst_val, ← hs0, subst_mul (hS hi0), subst_X (hS hi0),
      subst_comp_subst_apply (hS c0) (hS hi0), step2, ← usubst_val K s1 c1, uK1, hhi, mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  refine ⟨step3, ?_⟩
  set lo := X * ((inversionFamily K hK m)⁻¹).val with hlo
  have lo0 : lo.constantCoeff = 0 := by simp [hlo]
  have hu : IsUnit (coeff 1 hi) := by
    rw [hhi, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    exact unit_const_one A1
  set G := hi.substInvOfIsUnit hu
  have hG : hi.subst G = X := subst_substInvOfIsUnit_right _ hi0 hu
  have g0 : G.constantCoeff = 0 := constantCoeff_substInvOfIsUnit _ _
  have q0 : constantCoeff (hi.subst lo : PowerSeries R) = 0 := by rw [const_subst _ _ lo0, hi0]
  calc (subst lo hi : PowerSeries R) = subst (subst G hi : PowerSeries R) (subst lo hi : PowerSeries R) := by
        rw [hG, X_subst]
    _ = subst G (subst hi (subst lo hi : PowerSeries R) : PowerSeries R) :=
        (subst_comp_subst_apply (hS hi0) (hS g0) _).symm
    _ = subst G (subst (subst hi lo : PowerSeries R) hi : PowerSeries R) := by
        rw [subst_comp_subst_apply (hS lo0) (hS hi0)]
    _ = X := by rw [step3, X_subst, hG]

lemma P1 (K : (PowerSeries R)ˣ) (hK : K.val.constantCoeff = 1) :
    (X * K.val).subst (X * (inversionFamily K hK 1).val) = X := by
  have := rev_right K hK 1
  rw [G1, zpow_one, zpow_one] at this
  exact this

end core

section bench
variable {R : Type*} [CommRing R]

lemma fam_congr {K K' : (PowerSeries R)ˣ} (hK : K.val.constantCoeff = 1)
    (hK' : K'.val.constantCoeff = 1) (h : K = K') (m : ℤ) :
    inversionFamily K hK m = inversionFamily K' hK' m := by
  subst h; rfl

lemma input_per (w w' : ℕ → R) (m : ℕ) (hm : m ≠ 0)
    (hw : ∀ n, n ≠ 0 → w' n = if m ∣ n then w (n / m) else 0) :
    (inversionInput w').val = (inversionInput w).val.subst ((X : PowerSeries R) ^ m) := by
  ext n
  rw [coeff_subst_X_pow hm]
  simp only [inversionInput, normalizedUnit, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, hw n hn]
    split_ifs with h1 h2
    · exact absurd h2 (by
        obtain ⟨k, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
        rintro rfl; exact hn (by simp))
    · rfl
    · rfl

lemma input_unit_per (w w' : ℕ → R) (m : ℕ) (hm : m ≠ 0)
    (hw : ∀ n, n ≠ 0 → w' n = if m ∣ n then w (n / m) else 0) :
    inversionInput w' = unitSubst (inversionInput w) ((X : PowerSeries R) ^ m) (by simp [hm]) :=
  Units.ext (by rw [usubst_val]; exact input_per w w' m hm hw)

lemma per_spec (u : ℕ → R) (m : ℕ) (n : ℕ) :
    periodicVariables m u n = if m ∣ n then u (n / m) else 0 := rfl

lemma bench_input_per (dual : Bool) (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    (benchmarkInput dual (periodicVariables m u)).val =
      (benchmarkInput dual u).val.subst ((X : PowerSeries R) ^ m) := by
  cases dual
  · exact input_per u _ m hm (fun n _ => per_spec u m n)
  · simp only [benchmarkInput, if_true]
    rw [input_unit_per u _ m hm (fun n _ => per_spec u m n), ← usubst_inv, usubst_val]

lemma bench_const (dual : Bool) (u : ℕ → R) : (benchmarkInput dual u).val.constantCoeff = 1 := by
  cases dual <;> simp [benchmarkInput, inversionInput, normalizedUnit, constantCoeff_invOfUnit]

lemma bench_eq (dual : Bool) (m : ℤ) (u : ℕ → R) :
    benchmark dual m u = inversionFamily (benchmarkInput dual u) (bench_const dual u) m := rfl

theorem laws : benchmarkLaws.{u} := by
  intro R _ dual u
  refine ⟨fun m hm => ?_, fun m => ?_, ?_⟩
  · ext n
    rw [benchmarkSample, coeff_mk, bench_eq, bench_eq,
      Gi _ _ (bench_const dual u) _ m (by omega) (bench_input_per dual u m (by omega)),
      coeff_mul_subst _ m n (by omega)]
  · exact RL _ (bench_const dual u) m
  · exact P1 _ (bench_const dual u)

end bench

section rescaled
variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma exp_input_per (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    (inversionInput (exponentialInput 1 (periodicVariables m u))).val =
      (inversionInput (exponentialInput m u)).val.subst ((X : PowerSeries R) ^ m) := by
  apply input_per _ _ m hm
  intro n _
  simp only [exponentialInput, per_spec]
  split_ifs with h
  · rw [one_mul, Nat.mul_div_cancel' h]
  · rw [mul_zero]

lemma eul_input_per (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    (inversionInput (eulerianInput 1 (periodicVariables m u))).val =
      (inversionInput (eulerianInput m u)).val.subst ((X : PowerSeries R) ^ m) := by
  apply input_per _ _ m hm
  intro n _
  have e := bench_input_per true u m hm
  simp only [benchmarkInput, if_true] at e
  simp only [eulerianInput, e, coeff_subst_X_pow hm, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [one_mul, Nat.mul_div_cancel' h]
  · rw [mul_zero]

lemma inv_const (u : ℕ → R) : ((inversionInput u)⁻¹).val.constantCoeff = 1 := by
  simp [inversionInput, normalizedUnit, constantCoeff_invOfUnit]

lemma inp_const (u : ℕ → R) : (inversionInput u).val.constantCoeff = 1 := by
  simp [inversionInput, normalizedUnit]

lemma deriv_Phi (u : ℕ → R) :
    derivative R (X * (inversionInput (eulerianInput 1 u)).val) = ((inversionInput u)⁻¹).val := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  simp only [inversionInput, normalizedUnit, coeff_mk]
  by_cases hn : n = 0
  · subst hn
    have := inv_const u
    simp only [inversionInput, normalizedUnit] at this
    rw [coeff_zero_eq_constantCoeff_apply, this]; simp
  · rw [if_neg hn, eulerianInput, mul_assoc]
    have : (algebraMap ℚ R) (((1 * n + 1 : ℕ) : ℚ)⁻¹) * ((n : R) + 1) = 1 := by
      have h2 : ((n : R) + 1) = algebraMap ℚ R ((1 * n + 1 : ℕ) : ℚ) := by simp
      rw [h2, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    rw [mul_comm, mul_assoc, mul_comm ((n : R) + 1), this, mul_one]
    rfl

lemma rescaled_deriv (u : ℕ → R) (n : ℕ) :
    ((fun f : PowerSeries R => (inversionInput u).val * derivative R f)^[n]
        (inversionInput u).val).constantCoeff =
      (Nat.factorial (n + 1) : R) * coeff n (benchmark false 1 (eulerianInput 1 u)).val := by
  set g := (inversionInput u).val with hg
  set D := fun f : PowerSeries R => g * derivative R f with hD
  set Ke := inversionInput (eulerianInput 1 u) with hKe
  have hKc : Ke.val.constantCoeff = 1 := inp_const _
  have hb : benchmark false 1 (eulerianInput 1 u) = inversionFamily Ke hKc 1 := rfl
  set r := inverseReversion Ke hKc 1 with hr
  have r0 : r.constantCoeff = 0 := rev_const Ke hKc 1
  have hrA : r = X * (inversionFamily Ke hKc 1).val := by rw [hr, G1, zpow_one]
  have hPhi : (X * Ke.val).subst r = X := by
    have := rev_right Ke hKc 1; rwa [zpow_one] at this
  -- derivative of r
  have hdr : derivative R r = g.subst r := by
    have h1 := congrArg (derivative R) hPhi
    rw [derivative_subst (hS r0), derivative_X, hKe, deriv_Phi] at h1
    have h2 : (((inversionInput u)⁻¹).val.subst r : PowerSeries R) * g.subst r = 1 := by
      rw [← subst_mul (hS r0), hg, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        ← coe_substAlgHom (hS r0), map_one]
    calc derivative R r = ((((inversionInput u)⁻¹).val.subst r : PowerSeries R) * g.subst r) *
          derivative R r := by rw [h2, one_mul]
      _ = g.subst r * ((((inversionInput u)⁻¹).val.subst r : PowerSeries R) *
          derivative R r) := by ring
      _ = g.subst r := by rw [h1, mul_one]
  have hit : ∀ k, (derivative R)^[k + 1] r = (D^[k] g).subst r := by
    intro k
    induction k with
    | zero => simpa using hdr
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_subst (hS r0), hdr,
        Function.iterate_succ_apply', hD, subst_mul (hS r0), mul_comm]
  have := constantCoeff_iterate_derivative r (n + 1)
  rw [hit n, const_subst _ _ r0, hrA, coeff_succ_X_mul] at this
  rw [this, hb]

theorem rlaws : rescaledBenchmarkLaws.{u} := by
  intro R _ _ u
  refine ⟨fun m n hm => ⟨?_, ?_⟩, fun n => rescaled_deriv u n⟩
  · rw [bench_eq, bench_eq, coeff_mul_subst _ m n (by omega) |>.symm]
    congr 1
    exact Gi _ _ (bench_const false _) _ m (by omega) (exp_input_per u m (by omega))
  · rw [bench_eq, bench_eq, coeff_mul_subst _ m n (by omega) |>.symm]
    congr 1
    exact Gi _ _ (bench_const false _) _ m (by omega) (eul_input_per u m (by omega))

end rescaled

section natural

lemma nat_fam {S R : Type*} [CommRing S] [CommRing R] (h : S →+* R) (K : (PowerSeries S)ˣ)
    (hK : K.val.constantCoeff = 1) (K' : (PowerSeries R)ˣ) (hK' : K'.val.constantCoeff = 1)
    (hKK : K'.val = map h K.val) (m : ℤ) :
    (inversionFamily K' hK' m).val = map h (inversionFamily K hK m).val := by
  set A := inversionFamily K hK m with hA
  set B := Units.map (map h).toMonoidHom A with hB
  have hKu : K' = Units.map (map h).toMonoidHom K := Units.ext hKK
  have e : inversionFamily K' hK' m = B := by
    apply charA
    apply Units.ext
    rw [usubst_val, hKu, ← map_inv, hB, ← map_zpow]
    change subst (X * map h (A ^ m).val) (map h (K⁻¹).val) = map h A.val
    have : X * (map h) (A ^ m).val = map h (inverseReversion K hK m) := by
      rw [G1, map_mul, map_X]
    rw [this, show (map h (inverseReversion K hK m) : PowerSeries R) =
      MvPowerSeries.map h (inverseReversion K hK m) from rfl,
      ← map_subst (hS (rev_const K hK m)), ← usubst_val K⁻¹ _ (rev_const K hK m)]
    rfl
  rw [e, hB]
  rfl

lemma bench_map {S R : Type*} [CommRing S] [CommRing R] (h : S →+* R) (w : ℕ → S)
    (dual : Bool) :
    (benchmarkInput dual (fun j => h (w j))).val = map h (benchmarkInput dual w).val := by
  have e0 : (inversionInput (fun j => h (w j))).val = map h (inversionInput w).val := by
    ext j
    simp only [inversionInput, normalizedUnit, coeff_map, coeff_mk]
    split_ifs <;> simp
  cases dual
  · exact e0
  · simp only [benchmarkInput, if_true]
    have hu : inversionInput (fun j => h (w j)) =
        Units.map (map h).toMonoidHom (inversionInput w) := Units.ext e0
    rw [hu, ← map_inv]
    rfl

theorem pslaw : polynomialSpecializationLaw.{u} := by
  intro R _ _ dual u m n
  rw [benchmarkSample, coeff_mk]
  set h : MvPolynomial ℕ ℚ →+* R := (MvPolynomial.aeval (periodicVariables m u)).toRingHom
    with hh
  have hv : (fun j => h (MvPolynomial.X j)) = periodicVariables m u := by
    funext j; simp [hh]
  have e1 := bench_map h MvPolynomial.X dual
  rw [hv] at e1
  rw [bench_eq, bench_eq, nat_fam h _ (bench_const dual _) _ (bench_const dual _) e1, coeff_map]
  rfl

end natural

section homog

abbrev Pw := MvPolynomial ℕ ℚ

def WH (f : PowerSeries Pw) : Prop :=
  ∀ k, MvPolynomial.IsWeightedHomogeneous (fun j : ℕ => j) (coeff k f) k

lemma WH_one : WH 1 := by
  intro k
  rw [PowerSeries.coeff_one]
  split_ifs with hk
  · subst hk; exact MvPolynomial.isWeightedHomogeneous_one (R := ℚ) (fun j : ℕ => j)
  · exact MvPolynomial.isWeightedHomogeneous_zero (R := ℚ) (fun j : ℕ => j) _

lemma WH_mul {f g : PowerSeries Pw} (hf : WH f) (hg : WH g) : WH (f * g) := by
  intro k
  rw [coeff_mul, ← MvPolynomial.mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ (fun p hp => ?_)
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have := (hf p.1).mul (hg p.2)
  rwa [Finset.HasAntidiagonal.mem_antidiagonal.1 hp] at this

lemma WH_pow {f : PowerSeries Pw} (hf : WH f) (d : ℕ) : WH (f ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact WH_one
  | succ d ih => rw [pow_succ]; exact WH_mul ih hf

lemma WH_P (q : ℚ) : WH (powerSumSeries q (MvPolynomial.X : ℕ → Pw)) := by
  intro k
  rw [powerSumSeries, coeff_mk]
  split_ifs with hk
  · exact MvPolynomial.isWeightedHomogeneous_zero (R := ℚ) (fun j : ℕ => j) _
  · have := (MvPolynomial.isWeightedHomogeneous_C (fun j : ℕ => j) (q / k)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℚ (fun j : ℕ => j) k)
    rw [zero_add] at this
    rwa [MvPolynomial.algebraMap_eq]

theorem homog (F : PowerSeries ℚ) (q : ℚ) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun j : ℕ => j)
      (coeff n (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) n := by
  have h0 : (powerSumSeries q (MvPolynomial.X : ℕ → Pw)).constantCoeff = 0 := by
    simp [powerSumSeries, ← coeff_zero_eq_constantCoeff_apply]
  rw [partitionSeries, coeff_subst' (hS h0), ← MvPolynomial.mem_weightedHomogeneousSubmodule]
  apply finsum_induction _ (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
  intro d
  rw [coeff_map, smul_eq_mul, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
    (WH_pow (WH_P q) d n))

end homog

section sample
variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma P0 (q : ℚ) (u : ℕ → R) : (powerSumSeries q u).constantCoeff = 0 := by
  simp [powerSumSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma map_partition (F : PowerSeries ℚ) (q : ℚ) (h : MvPolynomial ℕ ℚ →ₐ[ℚ] R) :
    map h.toRingHom (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) =
      partitionSeries F q (fun j => h (MvPolynomial.X j)) := by
  rw [partitionSeries, partitionSeries]
  rw [show (map h.toRingHom (subst (powerSumSeries q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))
      (F.map (algebraMap ℚ (MvPolynomial ℕ ℚ)))) : PowerSeries R) =
      MvPowerSeries.map h.toRingHom (subst (powerSumSeries q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))
      (F.map (algebraMap ℚ (MvPolynomial ℕ ℚ)))) from rfl, map_subst (hS (P0 q _))]
  have e1 : map h.toRingHom (F.map (algebraMap ℚ (MvPolynomial ℕ ℚ))) =
      F.map (algebraMap ℚ R) := by
    ext n; simp [coeff_map]
  have e2 : (MvPowerSeries.map h.toRingHom (powerSumSeries q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))
      : PowerSeries R) = powerSumSeries q (fun j => h (MvPolynomial.X j)) := by
    change map h.toRingHom _ = _
    ext j; simp only [powerSumSeries, coeff_map, coeff_mk]
    split_ifs
    · simp
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes]
  rw [e1, e2]

lemma P_per (q : ℚ) (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    powerSumSeries q (periodicVariables m u) =
      (powerSumSeries (q / m) u).subst ((X : PowerSeries R) ^ m) := by
  ext j
  rw [coeff_subst_X_pow hm]
  simp only [powerSumSeries, coeff_mk, per_spec, Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hj : j = 0
  · simp [hj]
  rw [if_neg hj]
  split_ifs with h1 h2
  · obtain ⟨i, rfl⟩ := h1
    exact absurd h2 (by rw [Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero hm)]; rintro rfl; simp at hj)
  · obtain ⟨i, rfl⟩ := h1
    rw [Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero hm), Nat.cast_mul, div_div]
  · rw [mul_zero]

lemma sample_eq (F : PowerSeries ℚ) (m : ℕ) (q : ℚ) (u : ℕ → R) (hm : m ≠ 0) :
    sample F m q u = partitionSeries F (q / m) u := by
  ext n
  rw [sample, coeff_mk]
  have e : MvPolynomial.aeval (periodicVariables m u)
      (coeff (m * n) (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) =
      coeff (m * n) (map (MvPolynomial.aeval (periodicVariables m u)).toRingHom
        (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) := by
    rw [coeff_map]; rfl
  have hv : (fun j => MvPolynomial.aeval (periodicVariables m u) (MvPolynomial.X j : MvPolynomial ℕ ℚ)) =
      periodicVariables m u := by funext j; simp
  have hxm : ((X : PowerSeries R) ^ m).constantCoeff = 0 := by simp [hm]
  rw [e, map_partition, hv, partitionSeries, P_per q u m hm,
    ← subst_comp_subst_apply (hS (P0 (q / m) u)) (hS hxm), coeff_mul_subst _ m n hm]
  rfl

lemma P_scale (q : ℚ) (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    powerSumSeries (q / m) (fun j => (m : R) * u j) = powerSumSeries q u := by
  ext j
  simp only [powerSumSeries, coeff_mk]
  split_ifs with hj
  · rfl
  · rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) m, ← map_mul]
    congr 2
    field_simp

lemma P_smul (q : ℚ) (u : ℕ → R) (m : ℕ) (hm : m ≠ 0) :
    (m : R) • powerSumSeries (q / m) u = powerSumSeries q u := by
  rw [← P_scale q u m hm]
  ext j
  simp only [powerSumSeries, coeff_mk, coeff_smul, smul_eq_mul]
  split_ifs <;> ring

lemma sample_exp (m : ℕ) (q : ℚ) (u : ℕ → R) (hm : m ≠ 0) :
    sample (PowerSeries.exp ℚ) m q u = (exp R).subst (powerSumSeries (q / m) u) := by
  rw [sample_eq _ m q u hm, partitionSeries, map_exp]

lemma partition_exp (q : ℚ) (u : ℕ → R) :
    partitionSeries (PowerSeries.exp ℚ) q u = (exp R).subst (powerSumSeries q u) := by
  rw [partitionSeries, map_exp]

lemma sample_exp_pow (m : ℕ) (q : ℚ) (u : ℕ → R) (hm : m ≠ 0) :
    (sample (PowerSeries.exp ℚ) m q u) ^ m = partitionSeries (PowerSeries.exp ℚ) q u := by
  rw [sample_exp m q u hm, partition_exp, ← subst_pow (hS (P0 _ u)), exp_pow_eq_rescale_exp,
    rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' _) (hS (P0 _ u))]
  congr 1
  rw [← coe_substAlgHom (hS (P0 (q / m) u)), map_smul, coe_substAlgHom, subst_X (hS (P0 _ u))]
  exact P_smul q u m hm

lemma root_unique (k : ℕ) (hk : 0 < k) (T S : PowerSeries R) (hT : T.constantCoeff = 1)
    (hS1 : S.constantCoeff = 1) (h : T ^ k = S ^ k) : T = S := by
  have e := geom_sum₂_mul T S k
  rw [h, sub_self] at e
  have hu : IsUnit (∑ i ∈ Finset.range k, T ^ i * S ^ (k - 1 - i)) := by
    rw [isUnit_iff_constantCoeff]
    simp only [map_sum, map_mul, map_pow, hT, hS1, one_pow, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [← map_natCast (algebraMap ℚ R)]
    exact (IsUnit.mk0 (k : ℚ) (by exact_mod_cast hk.ne')).map _
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 e)

lemma sample_const (k : ℕ) (q : ℚ) (u : ℕ → R) (hk : k ≠ 0) :
    (sample (PowerSeries.exp ℚ) k q u).constantCoeff = 1 := by
  rw [sample_exp k q u hk, const_subst _ _ (P0 _ u), constantCoeff_exp]

theorem slaws : ∀ {R : Type u} [CommRing R] [Algebra ℚ R]
      (u : ℕ → R) (q : ℚ) (m : ℕ), 0 < m →
      (∀ (F : PowerSeries ℚ), F.constantCoeff = 1 →
        sample F m q u = partitionSeries F (q / m) u ∧
        sample F m q (fun j => (m : R) * u j) = partitionSeries F q u) ∧
      (sample (PowerSeries.exp ℚ) m q u) ^ m = partitionSeries (PowerSeries.exp ℚ) q u ∧
      (∀ (k : ℕ), 0 < k → ∀ T : PowerSeries R,
        (T.constantCoeff = 1 ∧ T ^ k = (sample (PowerSeries.exp ℚ) m q u) ^ m) ↔
          T = sample (PowerSeries.exp ℚ) k q u) := by
  intro R _ _ u q m hm
  refine ⟨fun F _ => ⟨sample_eq F m q u (by omega), ?_⟩, sample_exp_pow m q u (by omega),
    fun k hk T => ?_⟩
  · rw [sample_eq F m q _ (by omega), partitionSeries, partitionSeries, P_scale q u m (by omega)]
  · rw [sample_exp_pow m q u (by omega), ← sample_exp_pow k q u (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      exact root_unique k hk T _ h1 (sample_const k q u (by omega)) h2
    · rintro rfl
      exact ⟨sample_const k q u (by omega), rfl⟩

end sample

end OMA.P447330

theorem OMA.solution : type_of% @OMA.S_mo_447330.main :=
  ⟨OMA.P447330.laws, OMA.P447330.rlaws, OMA.P447330.pslaw, OMA.P447330.homog,
    OMA.P447330.slaws⟩

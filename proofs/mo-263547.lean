import OMAStatements.S_mo_263547

/- Crux.
For every field L over ℂ, every positive natural m, every natural N, every
injective t : Fin N → ℂ, every a : Fin N → ℕ, every transcendental x ∈ L,
every y ∈ L with y ^ m = ∏ i, (x - t i) ^ a i and ℂ(x,y) = L, every
primitive m-th root ζ ∈ ℂ, every ℂ-automorphism σ of L with σ x = x and
σ y = ζ * y, every ℂ-derivation δ of L, every p ∈ ℂ[X] vanishing at
all t i with δ x = p(x), and every z ∈ L integral over ℂ[x],
δ z is integral over ℂ[x].
-/

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_263547

variable {L : Type*} [Field L] [Algebra ℂ L]

private lemma cyclic_expand (K : IntermediateField ℂ L) {y : L} {m : ℕ}
    (hm : 0 < m) (hym : y ^ m ∈ K) (hgen : IntermediateField.adjoin K {y} = ⊤)
    (z : L) : ∃ c : Fin m → K, z = ∑ i, (c i : L) * y ^ (i : ℕ) := by
  classical
  let P : K[X] := X ^ m - C ⟨y ^ m, hym⟩
  have hP : P.Monic := monic_X_pow_sub_C _ hm.ne'
  have hroot : aeval y P = 0 := by simp [P, IntermediateField.algebraMap_apply]
  have hint : IsIntegral K y := ⟨P, hP, hroot⟩
  have hz : z ∈ Algebra.adjoin K {y} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨q, hq⟩ := hz
  let r := q %ₘ P
  have hr : r.natDegree < m := by
    have hh : r.degree < (m : WithBot ℕ) := by
      simpa [r, P, degree_X_pow_sub_C hm] using degree_modByMonic_lt q hP
    by_cases he : r = 0
    · simpa [he] using hm
    · simpa [degree_eq_natDegree he] using hh
  refine ⟨fun i => r.coeff i, ?_⟩
  change aeval y q = z at hq
  rw [← hq, ← aeval_modByMonic_eq_self_of_root hroot, aeval_eq_sum_range' hr,
    ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma cyclic_project (K : IntermediateField ℂ L) {m : ℕ} (hm : 0 < m)
    {y : L} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (σ : L ≃ₐ[ℂ] L)
    (hFix : ∀ c : K, σ c = (c : L)) (hσy : σ y = algebraMap ℂ L ζ * y)
    (c : Fin m → K) (j : Fin m) :
    ∃ e : L → L,
      (∀ z, σ z = z → j.val = 0 → e z = z) ∧
      (∀ (R : Subalgebra ℂ L), R ≤ K.toSubalgebra →
        ∀ z, IsIntegral R z → IsIntegral R (e z)) ∧
      e (∑ i, (c i : L) * y ^ (i : ℕ)) = (c j : L) * y ^ (j : ℕ) := by
  classical
  letI : CharZero L := Algebra.charZero_of_charZero ℂ L
  let eig : Fin m → L := fun i => algebraMap ℂ L (ζ ^ (i : ℕ))
  have heigpow (i : Fin m) : eig i ^ m = 1 := by
    unfold eig
    rw [← map_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have heigne (i : Fin m) : eig i ≠ 0 := by
    intro hi
    simpa [hi, zero_pow hm.ne'] using heigpow i
  have heiginj : Function.Injective eig := fun i j h =>
    Fin.ext (hζ.pow_inj i.isLt j.isLt ((algebraMap ℂ L).injective h))
  let E (z : L) : L := (m : L)⁻¹ *
    ∑ k ∈ Finset.range m, (eig j)⁻¹ ^ k * (σ ^ k) z
  have hmL : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨E, ?_, ?_, ?_⟩
  · intro z hz hj
    have hpow (k : ℕ) : (σ ^ k) z = z := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change σ ((σ ^ k) z) = z
        rw [ih, hz]
    have he : eig j = 1 := by simp [eig, hj]
    simp only [E, he, inv_one, one_pow, hpow, one_mul, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hmL, one_mul]
  · intro R hRK z hz
    let f : L →ₐ[R] L :=
      { σ.toRingEquiv.toRingHom with
        commutes' := fun a => hFix ⟨a, hRK a.property⟩ }
    have hpow (k : ℕ) : IsIntegral R ((σ ^ k) z) := by
      induction k with
      | zero => exact hz
      | succ k ih =>
        rw [pow_succ']
        exact ih.map f
    have hc (a : ℂ) : IsIntegral R (algebraMap ℂ L a) :=
      isIntegral_algebraMap (x := algebraMap ℂ R a)
    have hn : IsIntegral R (m : L)⁻¹ := by
      simpa using hc ((m : ℂ)⁻¹)
    exact hn.mul (IsIntegral.sum _ fun k _ => (by
      simpa [eig] using (hc ((ζ ^ (j : ℕ))⁻¹)).pow k : IsIntegral R ((eig j)⁻¹ ^ k)).mul
        (hpow k))
  · have hterm (i : Fin m) (k : ℕ) :
        (σ ^ k) ((c i : L) * y ^ (i : ℕ)) =
          eig i ^ k * ((c i : L) * y ^ (i : ℕ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change σ ((σ ^ k) ((c i : L) * y ^ (i : ℕ))) = _
        rw [ih, pow_succ, map_mul, map_pow, map_mul, map_pow, hσy, mul_pow]
        simp only [eig, AlgEquiv.commutes, hFix, map_pow]
        ring
    have hs (i : Fin m) :
        ∑ k ∈ Finset.range m, (eig j)⁻¹ ^ k * eig i ^ k =
          if i = j then (m : L) else 0 := by
      by_cases hij : i = j
      · subst i
        simp [← mul_pow, heigne j]
      · rw [if_neg hij]
        simp_rw [← mul_pow]
        have hp : ((eig j)⁻¹ * eig i) ^ m = 1 := by
          rw [mul_pow, inv_pow, heigpow, heigpow, inv_one, mul_one]
        have hn : (eig j)⁻¹ * eig i - 1 ≠ 0 := by
          intro h
          apply hij
          apply heiginj
          exact (div_eq_one_iff_eq (heigne j)).mp (by simpa [inv_mul_eq_div] using sub_eq_zero.mp h)
        exact (mul_eq_zero.mp (by rw [geom_sum_mul, hp, sub_self])).resolve_right hn
    have hsum : (∑ k ∈ Finset.range m, (eig j)⁻¹ ^ k *
        (σ ^ k) (∑ i, (c i : L) * y ^ (i : ℕ))) =
        ∑ i, (if i = j then (m : L) else 0) * ((c i : L) * y ^ (i : ℕ)) := by
      simp only [← hs, map_sum, Finset.mul_sum, Finset.sum_mul, hterm, mul_assoc]
      exact Finset.sum_comm
    dsimp only [E]
    rw [hsum]
    rw [Finset.sum_eq_single j]
    · simp [hmL]
    · intro i _ hij
      simp [hij]
    · simp

private lemma aeval_mem_chart {R : Subalgebra ℂ L} {w : L} (hw : w ∈ R) (p : ℂ[X]) :
    aeval w p ∈ R := by
  apply (show Algebra.adjoin ℂ {w} ≤ R from Algebra.adjoin_le (by simpa))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

private lemma chart_from_generators {ι : Type*} [Fintype ι] (w : L) (g : ι → ℂ[X])
    (hw : Transcendental ℂ w) (hg : ∀ i, aeval w (g i) ≠ 0)
    (R : Subalgebra ℂ L)
    (hR : R = Algebra.adjoin ℂ (insert w (Set.range (fun i => (aeval w (g i))⁻¹)))) :
    IsIntegrallyClosed R ∧
      ∀ z ∈ R, ∃ (n : ℕ) (p : ℂ[X]), z = aeval w p * ∏ i, ((aeval w (g i))⁻¹) ^ n := by
  classical
  let Q := ∏ i, g i
  have hQ : aeval w Q = ∏ i, aeval w (g i) := map_prod _ _ _
  have hQ0 : aeval w Q ≠ 0 := by rw [hQ]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hg i
  have hwR : w ∈ R := hR ▸ Algebra.subset_adjoin (Set.mem_insert _ _)
  let f : ℂ[X] →ₐ[ℂ] R := aeval ⟨w, hwR⟩
  have hf (p : ℂ[X]) : (f p : L) = aeval w p := by
    exact (aeval_algHom_apply R.val ⟨w, hwR⟩ p).symm
  have hd (z : L) (hz : z ∈ R) :
      ∃ (n : ℕ) (p : ℂ[X]), z * aeval w Q ^ n = aeval w p := by
    rw [hR] at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | ⟨i, rfl⟩
      · exact ⟨0, X, by simp⟩
      · refine ⟨1, ∏ j ∈ Finset.univ.erase i, g j, ?_⟩
        rw [pow_one, hQ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← mul_assoc, inv_mul_cancel₀ (hg i), one_mul, map_prod]
    | algebraMap z => exact ⟨0, C z, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨n, p, hp⟩ := hz
      obtain ⟨n', p', hp'⟩ := hz'
      refine ⟨n + n', p * Q ^ n' + p' * Q ^ n, ?_⟩
      simp only [map_add, map_mul, map_pow]
      rw [add_mul, pow_add, ← mul_assoc, hp, mul_comm (aeval w Q ^ n), ← mul_assoc, hp']
    | mul z z' _ _ hz hz' =>
      obtain ⟨n, p, hp⟩ := hz
      obtain ⟨n', p', hp'⟩ := hz'
      refine ⟨n + n', p * p', ?_⟩
      rw [map_mul, ← hp, ← hp', pow_add]
      ring
  have hinv (i : ι) : (aeval w (g i))⁻¹ ∈ R :=
    hR ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hQi : (aeval w Q)⁻¹ ∈ R := by
    rw [hQ, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => hinv i
  letI : Algebra ℂ[X] R := f.toRingHom.toAlgebra
  letI : IsLocalization.Away Q R := IsLocalization.Away.mk Q (by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨_, hQi⟩, Subtype.ext ?_⟩
    change (f Q : L) * (aeval w Q)⁻¹ = 1
    rw [hf, mul_inv_cancel₀ hQ0]) (by
    intro z
    obtain ⟨n, p, hp⟩ := hd z z.property
    refine ⟨n, p, Subtype.ext ?_⟩
    change (z : L) * (f Q : L) ^ n = (f p : L)
    simpa only [hf] using hp) (by
    intro p q h
    have he := congrArg (fun z : R => (z : L)) h
    change (f p : L) = (f q : L) at he
    rw [hf, hf] at he
    exact ⟨0, by simpa using (transcendental_iff_injective.mp hw he)⟩)
  refine ⟨isIntegrallyClosed_of_isLocalization R (Submonoid.powers Q) ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ (fun h => hQ0 (by simp [h])))
  · intro z hz
    obtain ⟨n, p, hp⟩ := hd z hz
    refine ⟨n, p, ?_⟩
    rw [Finset.prod_pow, Finset.prod_inv_distrib, ← hQ, inv_pow, ← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ hQ0)).mpr hp

private lemma chart_normal {R : Subalgebra ℂ L} {w : L} (hw : w ∈ R)
    (hRK : R ≤ (IntermediateField.adjoin ℂ {w}).toSubalgebra) (hR : IsIntegrallyClosed R)
    {z : L} (hz : z ∈ IntermediateField.adjoin ℂ {w}) (hi : IsIntegral R z) : z ∈ R := by
  let K := IntermediateField.adjoin ℂ ({w} : Set L)
  let f : R →ₐ[ℂ] K := Subalgebra.inclusion hRK
  letI : Algebra R K := f.toRingHom.toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    (fun a b h => Subtype.ext (congrArg (fun z : K => (z : L)) h))
  letI : IsFractionRing R K := IsFractionRing.of_field R K (by
    intro v
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (v : L)).mp v.property
    refine ⟨⟨_, aeval_mem_chart hw p⟩, ⟨_, aeval_mem_chart hw q⟩, Subtype.ext ?_⟩
    exact hpq)
  have he : IsIntegral R (⟨z, hz⟩ : K) :=
    (isIntegral_algebraMap_iff (algebraMap K L).injective).mp hi
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp he
  have heq : (r : L) = z := congrArg (fun k : K => (k : L)) hr
  exact heq ▸ r.property

private lemma prod_log_derivative (D : Derivation ℂ L L) {R : Subalgebra ℂ L}
    {ι : Type*} (s : Finset ι) (b : ι → L)
    (h : ∀ i ∈ s, ∃ k ∈ R, D (b i) = k * b i) :
    ∃ k ∈ R, D (∏ i ∈ s, b i) = k * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, R.zero_mem, by simp⟩
  | insert i s hi ih =>
    obtain ⟨u, hu, hu'⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨v, hv, hv'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨u + v, R.add_mem hu hv, ?_⟩
    rw [Finset.prod_insert hi, D.leibniz, hu', hv']
    simp only [smul_eq_mul]
    ring

private lemma log_deriv_pow (D : Derivation ℂ L L) {z k : L} (h : D z = k * z)
    (n : ℕ) : D (z ^ n) = ((n : L) * k) * z ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow, Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul L,
      smul_eq_mul, smul_eq_mul, h, pow_succ]
    ring

private lemma deriv_eq_of_pow (D : Derivation ℂ L L) {z k : L} {m : ℕ}
    (hm : 0 < m) (h : D (z ^ m) = k * z ^ m) :
    D z = ((m : L)⁻¹ * k) * z := by
  letI : CharZero L := Algebra.charZero_of_charZero ℂ L
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hmL : ((n + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [D.leibniz_pow, Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, pow_succ] at h
  apply mul_left_cancel₀ (mul_ne_zero hmL (pow_ne_zero n hz))
  rw [h]
  field_simp
  <;> ring

private lemma affine_log_polynomial {x : L} (D : Derivation ℂ L L)
    (p B : ℂ[X]) (hp : D x = aeval x p) (hB : ∀ b, B.IsRoot b → p.IsRoot b) :
    ∃ k ∈ affineChart x, D (aeval x B) = k * aeval x B := by
  classical
  have hx : x ∈ affineChart x := Algebra.subset_adjoin (Set.mem_singleton x)
  have hroot (b : ℂ) (hb : b ∈ B.roots) :
      ∃ k ∈ affineChart x, D (aeval x (X - C b)) = k * aeval x (X - C b) := by
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (hB b (isRoot_of_mem_roots hb))
    refine ⟨aeval x q, aeval_mem_chart hx q, ?_⟩
    simp [hp, hq, mul_comm]
  have hprod (s : Multiset ℂ) (hs : ∀ b ∈ s, b ∈ B.roots) :
      ∃ k ∈ affineChart x, D (aeval x ((s.map fun b => X - C b).prod)) =
        k * aeval x ((s.map fun b => X - C b).prod) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, (affineChart x).zero_mem, by simp⟩
    | cons b s ih =>
      obtain ⟨u, hu, hdu⟩ := hroot b (hs b (by simp))
      obtain ⟨v, hv, hdv⟩ := ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
      refine ⟨u + v, (affineChart x).add_mem hu hv, ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, D.leibniz,
        hdu, hdv, smul_eq_mul]
      ring
  obtain ⟨k, hk, hdk⟩ := hprod B.roots fun _ h => h
  refine ⟨k, hk, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits B).eq_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits B).eq_prod_roots]
  simp only [map_mul, aeval_C, D.leibniz, D.map_algebraMap, hdk, smul_eq_mul]
  ring

private lemma derivation_preserves_adjoin (D : Derivation ℂ L L) (s : Set L)
    (h : ∀ z ∈ s, D z ∈ Algebra.adjoin ℂ s) :
    ∀ z ∈ Algebra.adjoin ℂ s, D z ∈ Algebra.adjoin ℂ s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap c => simp
  | add u v _ _ hu hv => exact D.map_add u v ▸ (Algebra.adjoin ℂ s).add_mem hu hv
  | mul u v hu hv hdu hdv =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (Algebra.adjoin ℂ s).add_mem ((Algebra.adjoin ℂ s).mul_mem hu hdv)
      ((Algebra.adjoin ℂ s).mul_mem hv hdu)

private lemma integral_cyclic_components (K : IntermediateField ℂ L) {m : ℕ} (hm : 0 < m)
    {y : L} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (σ : L ≃ₐ[ℂ] L)
    (hFix : ∀ c : K, σ c = (c : L)) (hσy : σ y = algebraMap ℂ L ζ * y)
    (hym : y ^ m ∈ K) (hgen : IntermediateField.adjoin K {y} = ⊤)
    (R : Subalgebra ℂ L) (hRK : R ≤ K.toSubalgebra)
    {z : L} (hz : IsIntegral R z) :
    ∃ c : Fin m → K, z = ∑ i, (c i : L) * y ^ (i : ℕ) ∧
      ∀ i, IsIntegral R ((c i : L) * y ^ (i : ℕ)) := by
  obtain ⟨c, hc⟩ := cyclic_expand K hm hym hgen z
  refine ⟨c, hc, fun i => ?_⟩
  obtain ⟨e, _, he, hei⟩ := cyclic_project K hm hζ σ hFix hσy c i
  rw [← hei, ← hc]
  exact he R hRK z hz

private lemma regular_unit_chart {m : ℕ} (hm : 0 < m) {y w scale : L}
    (R : Subalgebra ℂ L) (hwR : w ∈ R)
    (hRK : R ≤ (IntermediateField.adjoin ℂ {w}).toSubalgebra)
    (hR : IsIntegrallyClosed R) (hscale : scale ∈ IntermediateField.adjoin ℂ {w})
    (hzero : scale * y ≠ 0) (hpower : (scale * y) ^ m ∈ R)
    (hunit : ((scale * y) ^ m)⁻¹ ∈ R)
    (D : Derivation ℂ L L) (hD : ∀ r ∈ R, D r ∈ R)
    (hlog : ∃ k ∈ R, D (scale * y) = k * (scale * y))
    {z : L} (hz : IsIntegral R z)
    (hcomp : ∃ c : Fin m → IntermediateField.adjoin ℂ {w},
      z = ∑ i, (c i : L) * y ^ (i : ℕ) ∧
        ∀ i, IsIntegral R ((c i : L) * y ^ (i : ℕ))) :
    IsIntegral R (D z) := by
  classical
  obtain ⟨c, hc, hci⟩ := hcomp
  obtain ⟨k, hk, hdk⟩ := hlog
  rw [hc, map_sum]
  apply IsIntegral.sum
  intro i _
  have hscale0 : scale ≠ 0 := fun he => hzero (by simp [he])
  let f := (c i : L) / scale ^ (i : ℕ)
  let Y := scale * y
  have hterm : f * Y ^ (i : ℕ) = (c i : L) * y ^ (i : ℕ) := by
    simp only [f, Y, mul_pow]
    field_simp
  have hfi : IsIntegral R f := by
    apply IsIntegral.of_pow hm
    have hq : f ^ m = (((c i : L) * y ^ (i : ℕ)) ^ m) * ((Y ^ m)⁻¹) ^ (i : ℕ) := by
      rw [← hterm, mul_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (pow_ne_zero _ hzero), one_pow, mul_one]
    rw [hq]
    exact ((hci i).pow m).mul ((isIntegral_algebraMap (x := (⟨_, hunit⟩ : R))).pow _)
  have hfR : f ∈ R := chart_normal hwR hRK hR
    (div_mem (c i).property (pow_mem hscale _)) hfi
  have hYi : IsIntegral R (Y ^ (i : ℕ)) := by
    exact (IsIntegral.of_pow hm (isIntegral_algebraMap (x := (⟨_, hpower⟩ : R)))).pow _
  rw [← hterm, D.leibniz, smul_eq_mul, smul_eq_mul, log_deriv_pow D hdk]
  have hfD : IsIntegral R (D f) := isIntegral_algebraMap (x := (⟨_, hD _ hfR⟩ : R))
  have hfm : IsIntegral R f := isIntegral_algebraMap (x := (⟨_, hfR⟩ : R))
  have hkm : IsIntegral R (((i : ℕ) : L) * k) :=
    isIntegral_algebraMap (x := (⟨_, R.mul_mem (R.natCast_mem _) hk⟩ : R))
  exact (hfm.mul (hkm.mul hYi)).add (hYi.mul hfD)

private lemma regular_affine_chart {m N : ℕ} (hm : 0 < m) {x y : L}
    (hx : Transcendental ℂ x) (t : Fin N → ℂ) (a : Fin N → ℕ)
    (hy : y ^ m = ∏ i, (x - algebraMap ℂ L (t i)) ^ a i)
    (D : Derivation ℂ L L) (p : ℂ[X])
    (hp : D x = aeval x p) (hp0 : ∀ i, p.IsRoot (t i))
    {z : L} (hcomp : ∃ c : Fin m → IntermediateField.adjoin ℂ {x},
      z = ∑ i, (c i : L) * y ^ (i : ℕ) ∧
        ∀ i, IsIntegral (affineChart x) ((c i : L) * y ^ (i : ℕ))) :
    IsIntegral (affineChart x) (D z) := by
  classical
  let R := affineChart x
  let K := IntermediateField.adjoin ℂ ({x} : Set L)
  let P : ℂ[X] := ∏ i, (X - C (t i)) ^ a i
  have hP : y ^ m = aeval x P := by simpa [P] using hy
  have hxR : x ∈ R := Algebra.subset_adjoin (Set.mem_singleton x)
  have hRK : R ≤ K.toSubalgebra := Algebra.adjoin_le (by
    simpa using IntermediateField.mem_adjoin_simple_self ℂ x)
  have hR : IsIntegrallyClosed R :=
    (chart_from_generators x (fun i : Fin 0 => i.elim0) hx (fun i => i.elim0) R
      (by simp [R, affineChart, Set.range_eq_empty_iff])).1
  have hlogY : ∃ k ∈ R, D y = k * y := by
    have hb (i : Fin N) (hi : i ∈ Finset.univ) :
        ∃ k ∈ R, D ((x - algebraMap ℂ L (t i)) ^ a i) =
          k * (x - algebraMap ℂ L (t i)) ^ a i := by
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (hp0 i)
      have hfactor : D (x - algebraMap ℂ L (t i)) =
          aeval x q * (x - algebraMap ℂ L (t i)) := by
        simp [hp, hq, mul_comm]
      exact ⟨_, R.mul_mem (R.natCast_mem _) (aeval_mem_chart hxR q),
        log_deriv_pow D hfactor _⟩
    obtain ⟨k, hk, hdk⟩ := prod_log_derivative D Finset.univ _ hb
    refine ⟨_, R.mul_mem ?_ hk, deriv_eq_of_pow D hm (by rw [hy]; exact hdk)⟩
    simpa using R.algebraMap_mem ((m : ℂ)⁻¹)
  obtain ⟨g, hg, hdg⟩ := hlogY
  obtain ⟨c, hc, hci⟩ := hcomp
  rw [hc, map_sum]
  apply IsIntegral.sum
  intro i _
  let f := (RatFunc.algEquivOfTranscendental x hx).symm (c i)
  let A := f.num
  let B := f.denom
  have hf : (c i : L) = aeval x A / aeval x B := by
    simpa only [f, A, B, AlgEquiv.apply_symm_apply] using
      RatFunc.algEquivOfTranscendental_apply x hx f
  have hB : aeval x B ≠ 0 := by
    exact fun he => f.denom_ne_zero ((transcendental_iff_injective.mp hx) (he.trans (map_zero _).symm))
  have he : (y ^ (i : ℕ) / aeval x B) ^ m = aeval x P ^ (i : ℕ) / aeval x B ^ m := by
    rw [div_pow, ← pow_mul, mul_comm, pow_mul, hP]
  have hzK : ((c i : L) * y ^ (i : ℕ)) ^ m ∈ K := by
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, hP]
    exact K.mul_mem (pow_mem (c i).property m) (pow_mem (hRK (aeval_mem_chart hxR P)) (i : ℕ))
  have hzR := chart_normal hxR hRK hR hzK ((hci i).pow m)
  obtain ⟨F, hF⟩ : ∃ F : ℂ[X], aeval x F = ((c i : L) * y ^ (i : ℕ)) ^ m := by
    rw [show R = affineChart x from rfl, affineChart, Algebra.adjoin_singleton_eq_range_aeval] at hzR
    exact hzR
  have hpoly : F * B ^ m = P ^ (i : ℕ) * A ^ m := by
    apply transcendental_iff_injective.mp hx
    simp only [map_mul, map_pow]
    rw [hF, hf, div_mul_eq_mul_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hB),
      mul_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, hP, mul_comm]
  have hdiv : B ^ m ∣ P ^ (i : ℕ) :=
    ((f.isCoprime_num_denom.symm.pow_left).pow_right).dvd_of_dvd_mul_right
      ⟨F, by rw [mul_comm (B ^ m) F, hpoly]⟩
  have hrootB (b : ℂ) (hb : B.IsRoot b) : p.IsRoot b := by
    obtain ⟨Q, hQ⟩ := hdiv
    have hP0 : (P.eval b) ^ (i : ℕ) = 0 := by
      have hpQ := congrArg (Polynomial.eval b) hQ
      simpa [Polynomial.IsRoot.def.mp hb, zero_pow hm.ne'] using hpQ
    have heP : P.eval b = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hP0
    rw [show P.eval b = ∏ k, (b - t k) ^ a k by simp [P, eval_prod]] at heP
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp heP
    have htj : b = t j := sub_eq_zero.mp (by
      by_contra hn
      exact pow_ne_zero _ hn hj)
    exact htj.symm ▸ hp0 j
  let Y := y ^ (i : ℕ) / aeval x B
  obtain ⟨Q, hQ⟩ := hdiv
  have hYi : IsIntegral R Y := by
    apply IsIntegral.of_pow hm
    have hY : Y ^ m = aeval x Q := by
      rw [show Y ^ m = _ from he, ← map_pow, hQ, map_mul, map_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hB)]
    rw [hY]
    exact isIntegral_algebraMap (x := (⟨_, aeval_mem_chart hxR Q⟩ : R))
  obtain ⟨k, hk, hdk⟩ := affine_log_polynomial D p B hp hrootB
  have hDY : D Y = (((i : ℕ) : L) * g - k) * Y := by
    dsimp only [Y]
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul,
      log_deriv_pow D hdg, hdk]
    field_simp
    <;> ring
  have hterm : (c i : L) * y ^ (i : ℕ) = aeval x A * Y := by
    rw [hf]
    simp only [Y, div_eq_mul_inv]
    ring
  have hDA : D (aeval x A) ∈ R := by
    rw [D.map_aeval, smul_eq_mul, hp]
    exact R.mul_mem (aeval_mem_chart hxR _) (aeval_mem_chart hxR _)
  have hcoeff : (((i : ℕ) : L) * g - k) ∈ R :=
    R.sub_mem (R.mul_mem (R.natCast_mem _) hg) hk
  rw [hterm, D.leibniz, hDY, smul_eq_mul, smul_eq_mul]
  exact ((isIntegral_algebraMap (x := (⟨_, aeval_mem_chart hxR A⟩ : R))).mul
    ((isIntegral_algebraMap (x := (⟨_, hcoeff⟩ : R))).mul hYi)).add
      (hYi.mul (isIntegral_algebraMap (x := (⟨_, hDA⟩ : R))))

private lemma branch_ne_zero {x : L} (hx : Transcendental ℂ x) (b : ℂ) :
    x - algebraMap ℂ L b ≠ 0 := by
  have hh := transcendental_iff_injective.mp hx
  simpa using (show aeval x (X - C b) ≠ aeval x 0 from hh.ne (X_sub_C_ne_zero b))

private lemma unbranched_coordinate {N : ℕ} {x : L} (hx : Transcendental ℂ x)
    (t : Fin N → ℂ) (i₀ : Fin N) :
    let u := (x - algebraMap ℂ L (t i₀))⁻¹
    let g : Fin N → ℂ[X] := fun i => 1 + C (t i₀ - t i) * X
    ∀ (K : IntermediateField ℂ L), K = IntermediateField.adjoin ℂ {x} →
      Transcendental ℂ u ∧ IntermediateField.adjoin ℂ {u} = K ∧
      (∀ i, aeval u (g i) = (x - algebraMap ℂ L (t i)) * u) ∧
      (∀ i, (aeval u (g i))⁻¹ ∈ unbranchedChart x t) ∧
      unbranchedChart x t =
        Algebra.adjoin ℂ (insert u (Set.range fun i => (aeval u (g i))⁻¹)) := by
  dsimp only
  intro K rfl
  let u := (x - algebraMap ℂ L (t i₀))⁻¹
  let b (i : Fin N) := x - algebraMap ℂ L (t i)
  let g : Fin N → ℂ[X] := fun i => 1 + C (t i₀ - t i) * X
  have hb (i : Fin N) : b i ≠ 0 := branch_ne_zero hx _
  have hu0 : u ≠ 0 := inv_ne_zero (hb i₀)
  have hxexpr : x = u⁻¹ + algebraMap ℂ L (t i₀) := by simp [u]
  have hu : Transcendental ℂ u := by
    intro h
    apply hx
    have hi : IsIntegral ℂ (u⁻¹) := (IsAlgebraic.inv_iff.mpr h).isIntegral
    exact hxexpr.symm ▸ (hi.add isIntegral_algebraMap).isAlgebraic
  have hfield : IntermediateField.adjoin ℂ ({u} : Set L) = IntermediateField.adjoin ℂ {x} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff]
      exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℂ x)
        ((IntermediateField.adjoin ℂ {x}).algebraMap_mem _))
    · apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff, hxexpr]
      exact add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self ℂ u))
        ((IntermediateField.adjoin ℂ {u}).algebraMap_mem _)
  have he (i : Fin N) : aeval u (g i) = b i * u := by
    simp only [g, map_add, map_one, map_mul, aeval_C, aeval_X, map_sub, b, u]
    field_simp [branch_ne_zero hx (t i₀)]
    <;> ring
  have hInv (i : Fin N) : (aeval u (g i))⁻¹ = 1 + algebraMap ℂ L (t i - t i₀) * (b i)⁻¹ := by
    rw [he]
    simp only [mul_inv_rev, u, inv_inv, map_sub, b]
    field_simp [branch_ne_zero hx (t i)]
    <;> ring
  have hR (i : Fin N) : (aeval u (g i))⁻¹ ∈ unbranchedChart x t := by
    rw [hInv]
    exact add_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨i, rfl⟩))
  refine ⟨hu, hfield, he, hR, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change (b i)⁻¹ ∈ _
    have hh : (b i)⁻¹ = u * (aeval u (g i))⁻¹ := by
      rw [he, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [hh]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  · apply Algebra.adjoin_le
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin ⟨i₀, rfl⟩
    · exact hR i

private lemma branch_log_deriv {m N : ℕ} (hm : 0 < m) {x y : L}
    (t : Fin N → ℂ) (a : Fin N → ℕ)
    (hy : y ^ m = ∏ i, (x - algebraMap ℂ L (t i)) ^ a i)
    (hx : Transcendental ℂ x)
    (R : Subalgebra ℂ L)
    (hi : ∀ i, (x - algebraMap ℂ L (t i))⁻¹ ∈ R)
    (D : Derivation ℂ L L) (hD : D x ∈ R) :
    ∃ k ∈ R, D y = k * y := by
  have hh (i : Fin N) (hi' : i ∈ Finset.univ) :
      ∃ k ∈ R, D ((x - algebraMap ℂ L (t i)) ^ a i) =
        k * (x - algebraMap ℂ L (t i)) ^ a i := by
    let b := x - algebraMap ℂ L (t i)
    have h : D b = (D x * b⁻¹) * b := by
      rw [mul_assoc, inv_mul_cancel₀ (branch_ne_zero hx _), mul_one]
      simp [b]
    exact ⟨_, R.mul_mem (R.natCast_mem _) (R.mul_mem hD (hi i)), log_deriv_pow D h _⟩
  obtain ⟨k, hk, hdk⟩ := prod_log_derivative D Finset.univ _ hh
  refine ⟨_, R.mul_mem ?_ hk, deriv_eq_of_pow D hm (by rw [hy]; exact hdk)⟩
  simpa using R.algebraMap_mem ((m : ℂ)⁻¹)

private lemma split_overlap {N : ℕ} {x : L} (hx : Transcendental ℂ x)
    {t : Fin N → ℂ} (ht : Function.Injective t) {z : L}
    (hz : z ∈ overlapChart x t) :
    ∃ p : ℂ[X], ∃ u ∈ unbranchedChart x t, z = aeval x p + u := by
  classical
  let g (i : Fin N) := X - C (t i)
  let b (i : Fin N) := x - algebraMap ℂ L (t i)
  obtain ⟨n, q, hq⟩ := (chart_from_generators x g hx
    (fun i => by simpa [g] using branch_ne_zero hx (t i)) (overlapChart x t)
    (by simp [overlapChart, branchInverses, g])).2 z hz
  letI : Algebra ℂ[X] L := (aeval x).toRingHom.toAlgebra
  obtain ⟨p, r, hr, hp⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (K := L) (s := Finset.univ) q (fun i _ => monic_X_sub_C (t i))
    (fun i _ j _ hij => pairwise_coprime_X_sub_C ht hij)
    (fun _ => n) (gi := fun i => (b i)⁻¹)
    (fun i _ => by
      change (b i)⁻¹ * aeval x (X - C (t i)) = 1
      simpa [b] using inv_mul_cancel₀ (branch_ne_zero hx (t i)))
  simp_rw [show ∀ q : ℂ[X], algebraMap ℂ[X] L q = aeval x q from fun _ => rfl] at hp
  refine ⟨p, ∑ i, ∑ j, aeval x (r i j) * (b i)⁻¹ ^ ((j : ℕ) + 1), ?_, ?_⟩
  · apply Subalgebra.sum_mem
    intro i hi
    apply Subalgebra.sum_mem
    intro j _
    have hdeg : (r i j).degree ≤ 0 := by
      by_cases hzero : r i j = 0
      · simp [hzero]
      have hh : (r i j).degree < ((1 : ℕ) : WithBot ℕ) := by
        simpa using hr i hi j
      exact degree_le_of_natDegree_le (Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hzero).mpr hh))
    rw [eq_C_of_degree_le_zero hdeg, aeval_C]
    have hb : (b i)⁻¹ ∈ unbranchedChart x t :=
      Algebra.subset_adjoin ⟨i, rfl⟩
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hb ((j : ℕ) + 1))
  · have hgb (i : Fin N) : aeval x (g i) = b i := by simp [g, b]
    simp_rw [hgb] at hq
    exact hq.trans hp

private lemma interpolation {N : ℕ} (x : L) {t : Fin N → ℂ}
    (ht : Function.Injective t) (p : ℂ[X]) :
    ∃ (v : Fin N → ℂ) (q : ℂ[X]), (∀ i, q.IsRoot (t i)) ∧
      aeval x p = branchVelocity x t v + aeval x q := by
  classical
  let v (i : Fin N) := p.eval (t i)
  let f := Lagrange.interpolate Finset.univ t v
  have hv : aeval x f = branchVelocity x t v := by
    simp only [f, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor,
      branchVelocity, map_sum, map_mul, map_prod, aeval_C, map_inv₀, map_sub, aeval_X,
      div_eq_mul_inv, mul_comm]
  refine ⟨v, p - f, fun i => ?_, ?_⟩
  · change (p - f).eval (t i) = 0
    rw [eval_sub, Lagrange.eval_interpolate_at_node _ ht.injOn (Finset.mem_univ i), sub_self]
  · rw [map_sub, hv]
    ring

end OMA.S_mo_263547

open OMA.S_mo_263547

theorem OMA.solution : type_of% @OMA.S_mo_263547.main := by
  classical
  intro L _ _ m N hm hN a ha hcoprime hsum t ht x y hx hgen hy ζ hζ σ hσx hσy d hd
  letI : CharZero L := Algebra.charZero_of_charZero ℂ L
  have hm0 : 0 < m := by omega
  have i₀ : Fin N := ⟨0, by omega⟩
  let u := (x - algebraMap ℂ L (t i₀))⁻¹
  let g (i : Fin N) := 1 + C (t i₀ - t i) * X
  let b (i : Fin N) := x - algebraMap ℂ L (t i)
  let K := IntermediateField.adjoin ℂ ({x} : Set L)
  let R := overlapChart x t
  let U := unbranchedChart x t
  have hb (i : Fin N) : b i ≠ 0 := branch_ne_zero hx _
  have hu0 : u ≠ 0 := inv_ne_zero (hb i₀)
  have hxK : x ∈ K := IntermediateField.mem_adjoin_simple_self ℂ x
  have hbK (i : Fin N) : b i ∈ K := K.sub_mem hxK (K.algebraMap_mem _)
  have hFix (c : K) : σ c = (c : L) := by
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.property
    have hP (r : ℂ[X]) : σ (aeval x r) = aeval x r := by
      change σ.toAlgHom (aeval x r) = _
      rw [← aeval_algHom_apply σ.toAlgHom, AlgEquiv.toAlgHom_apply, hσx]
    rw [hpq, map_div₀, hP, hP]
  have hym : y ^ m ∈ K := by
    rw [hy]
    exact K.prod_mem fun i _ => pow_mem (hbK i) (a i)
  have hy0 : y ≠ 0 := by
    intro e
    have hh : y ^ m ≠ 0 := by
      rw [hy]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb i)
    exact hh (by simp [e, zero_pow hm0.ne'])
  have hgenK : IntermediateField.adjoin K ({y} : Set L) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z ∈ (IntermediateField.adjoin K ({y} : Set L)).restrictScalars ℂ := by
      change z ∈ (IntermediateField.adjoin (IntermediateField.adjoin ℂ {x}) {y}).restrictScalars ℂ
      rw [IntermediateField.adjoin_simple_adjoin_simple, hgen]
      trivial
    exact hz
  have hRK : R ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hxK
    · exact K.inv_mem (hbK i)
  have hUK : U ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact K.inv_mem (hbK i)
  have hAK : affineChart x ≤ K.toSubalgebra :=
    Algebra.adjoin_le (by simpa using hxK)
  have hxR : x ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
  have huU : u ∈ U := Algebra.subset_adjoin ⟨i₀, rfl⟩
  have hbR (i : Fin N) : (b i)⁻¹ ∈ R :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hbU (i : Fin N) : (b i)⁻¹ ∈ U := Algebra.subset_adjoin ⟨i, rfl⟩
  have hR : IsIntegrallyClosed R :=
    (chart_from_generators x (fun i => X - C (t i)) hx
      (by simpa [b] using hb) R (by simp [R, overlapChart, branchInverses])).1
  obtain ⟨hu, hfield, hg, hgInv, hUnbranched⟩ := unbranched_coordinate hx t i₀ K rfl
  have hU : IsIntegrallyClosed U :=
    (chart_from_generators u g hu (fun i => by rw [hg i]; exact mul_ne_zero (hb i) hu0)
      U hUnbranched).1
  have hzI : IsIntegral R (d x) := hd.2 x (isIntegral_algebraMap (x := (⟨x, hxR⟩ : R)))
  have hzK : d x ∈ K := by
    obtain ⟨c, hc⟩ := cyclic_expand K hm0 hym hgenK (d x)
    let j : Fin m := ⟨0, hm0⟩
    obtain ⟨e, he, _, hej⟩ := cyclic_project K hm0 hζ σ hFix hσy c j
    have hfix : σ (d x) = d x := by rw [← hd.1, hσx]
    have h : d x = (c j : L) := by
      rw [← he (d x) hfix rfl, hc, hej]
      simp [j]
    rw [h]
    exact (c j).property
  have hzR := chart_normal hxR hRK hR hzK hzI
  by_cases hd0 : d x = 0
  · refine ⟨0, d, 0, 0, hd, ?_, ?_, ?_, by simp⟩
    · simp [hd0, branchVelocity]
    · exact ⟨by simp, fun z hz => by simpa using (isIntegral_zero (R := affineChart x) (B := L))⟩
    · exact ⟨by simp, fun z hz => by simpa using (isIntegral_zero (R := unbranchedChart x t) (B := L))⟩
  obtain ⟨p, tail, htail, hsplit⟩ := split_overlap hx ht hzR
  obtain ⟨v, q, hq, hinterp⟩ := interpolation x ht p
  let Df : Derivation ℂ L L := (branchVelocity x t v / d x) • d
  let Da : Derivation ℂ L L := (aeval x q / d x) • d
  let Du : Derivation ℂ L L := (tail / d x) • d
  have hDf : Df x = branchVelocity x t v := by
    change branchVelocity x t v / d x * d x = _
    exact div_mul_cancel₀ _ hd0
  have hDa : Da x = aeval x q := by
    change aeval x q / d x * d x = _
    exact div_mul_cancel₀ _ hd0
  have hDu : Du x = tail := by
    change tail / d x * d x = _
    exact div_mul_cancel₀ _ hd0
  have htailR : tail ∈ R := (Algebra.adjoin_mono (Set.subset_insert _ _)
    : unbranchedChart x t ≤ overlapChart x t) htail
  have hfv : branchVelocity x t v ∈ R := by
    rw [show branchVelocity x t v = aeval x p - aeval x q by rw [hinterp]; ring]
    exact R.sub_mem (aeval_mem_chart hxR p) (aeval_mem_chart hxR q)
  have hinvScale (r : L) (hr : r ∈ K) (z : L) :
      (r • d) (σ z) = σ ((r • d) z) := by
    change r * d (σ z) = σ (r * d z)
    rw [hd.1, map_mul, hFix ⟨r, hr⟩]
  refine ⟨v, Df, Da, Du, ⟨?_, ?_⟩, hDf, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hinvScale _ (K.div_mem (hRK hfv) hzK)
  · intro z hz
    have hD : Df x ∈ R := hDf.symm ▸ hfv
    have hDR : ∀ r ∈ R, Df r ∈ R := by
      apply derivation_preserves_adjoin
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact hD
      · change Df (b i)⁻¹ ∈ R
        rw [Df.leibniz_inv, smul_eq_mul]
        have hi : Df (b i) = Df x := by simp [b]
        rw [hi]
        exact R.mul_mem (R.neg_mem (R.pow_mem (hbR i) _)) hD
    have hyR : y ^ m ∈ R := by
      rw [hy]
      exact R.prod_mem fun i _ => R.pow_mem (R.sub_mem hxR (R.algebraMap_mem _)) _
    have hyInv : (y ^ m)⁻¹ ∈ R := by
      rw [hy, ← Finset.prod_inv_distrib]
      simp only [← inv_pow]
      exact R.prod_mem fun i _ => R.pow_mem (hbR i) _
    have hlog := branch_log_deriv hm0 t a hy hx R hbR Df hD
    exact regular_unit_chart hm0 R hxR hRK hR (scale := 1) (K.one_mem)
      (by simpa using hy0) (by simpa using hyR) (by simpa using hyInv) Df hDR
      (by simpa using hlog) hz (integral_cyclic_components K hm0 hζ σ hFix hσy hym hgenK R hRK hz)
  · exact hinvScale _ (K.div_mem (hRK (aeval_mem_chart hxR q)) hzK)
  · intro z hz
    exact regular_affine_chart hm0 hx t a hy Da q hDa hq
      (integral_cyclic_components K hm0 hζ σ hFix hσy hym hgenK (affineChart x) hAK hz)
  · exact hinvScale _ (K.div_mem (hUK htail) hzK)
  · intro z hz
    have hD : Du x ∈ U := hDu.symm ▸ htail
    have hDU : ∀ r ∈ U, Du r ∈ U := by
      apply derivation_preserves_adjoin
      rintro _ ⟨i, rfl⟩
      change Du (b i)⁻¹ ∈ U
      rw [Du.leibniz_inv, smul_eq_mul]
      have hi : Du (b i) = Du x := by simp [b]
      rw [hi]
      exact U.mul_mem (U.neg_mem (U.pow_mem (hbU i) _)) hD
    obtain ⟨s, hs⟩ := hsum
    have hpower : (u ^ s * y) ^ m = ∏ i, (aeval u (g i)) ^ a i := by
      have he (i : Fin N) : aeval u (g i) = b i * u := hg i
      simp_rw [he, mul_pow]
      rw [← pow_mul, mul_comm s m, ← hs, hy, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      change u ^ (∑ i, a i) * (∏ i, b i ^ a i) = (∏ i, b i ^ a i) * u ^ (∑ i, a i)
      exact mul_comm _ _
    have hYu : (u ^ s * y) ^ m ∈ U := by
      rw [hpower]
      exact U.prod_mem fun i _ => U.pow_mem (aeval_mem_chart huU _) _
    have hYi : ((u ^ s * y) ^ m)⁻¹ ∈ U := by
      rw [hpower, ← Finset.prod_inv_distrib]
      simp only [← inv_pow]
      exact U.prod_mem fun i _ => U.pow_mem (hgInv i) _
    have hdu : Du u = (-u * Du x) * u := by
      change Du (b i₀)⁻¹ = _
      rw [Du.leibniz_inv, smul_eq_mul]
      have hi : Du (b i₀) = Du x := by simp [b]
      rw [hi]
      change -u ^ 2 * Du x = _
      ring
    obtain ⟨k, hk, hky⟩ := branch_log_deriv hm0 t a hy hx U hbU Du hD
    have hlog : ∃ q ∈ U, Du (u ^ s * y) = q * (u ^ s * y) := by
      refine ⟨(s : L) * (-u * Du x) + k, U.add_mem
        (U.mul_mem (U.natCast_mem _) (U.mul_mem (U.neg_mem huU) hD)) hk, ?_⟩
      rw [Du.leibniz, smul_eq_mul, smul_eq_mul, log_deriv_pow Du hdu, hky]
      ring
    have hscale : u ^ s ∈ IntermediateField.adjoin ℂ {u} :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℂ u) _
    have hUK' : U ≤ (IntermediateField.adjoin ℂ {u}).toSubalgebra := hfield.symm ▸ hUK
    exact regular_unit_chart hm0 U huU hUK' hU hscale (mul_ne_zero (pow_ne_zero _ hu0) hy0)
      hYu hYi Du hDU hlog hz (hfield.symm ▸
        integral_cyclic_components K hm0 hζ σ hFix hσy hym hgenK U hUK hz)
  · ext z
    change d z = branchVelocity x t v / d x * d z + aeval x q / d x * d z + tail / d x * d z
    rw [← add_mul, ← add_mul, ← add_div, ← add_div, ← hinterp, ← hsplit,
      div_self hd0, one_mul]

import OMAStatements.S_mo_295856
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_295856.main := by
  intro K K' L R _ _ _ _ _ _ _ _ _ _ _ _ _ hdeg hconn
  have hex : ∃ α : K', ∀ c : K, algebraMap K K' c ≠ α := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective (Algebra.linearMap K K') := h
    have hinj : Function.Injective (Algebra.linearMap K K') :=
      RingHom.injective (algebraMap K K')
    let e : K ≃ₗ[K] K' := LinearEquiv.ofBijective (Algebra.linearMap K K') ⟨hinj, hsurj⟩
    have h1 : Module.finrank K K' = 1 := by
      rw [← e.finrank_eq, Module.finrank_self]
    omega
  obtain ⟨α, hα⟩ := hex
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hsep : (minpoly K α).Separable := Algebra.IsSeparable.isSeparable K α
  have hmonic : (minpoly K α).Monic := minpoly.monic hint
  have hPdeg : 2 ≤ (minpoly K α).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
    have h1 : (minpoly K α).natDegree = 1 := by omega
    have hlin : minpoly K α = X + C ((minpoly K α).coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 =>
        simp only [coeff_add, coeff_X_one, coeff_C_succ, add_zero]
        have := hmonic.coeff_natDegree
        rw [h1] at this
        exact this
      | n + 2 =>
        simp only [coeff_add, coeff_X, coeff_C_succ, add_zero]
        rw [if_neg (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have haev := minpoly.aeval K α
    rw [hlin, map_add, aeval_X, aeval_C] at haev
    have hval : algebraMap K K' (-((minpoly K α).coeff 0)) = α := by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left haev).symm
    exact hα (-((minpoly K α).coeff 0)) hval
  let P := minpoly K α
  have hPdeg' : 2 ≤ P.natDegree := hPdeg
  let PL : Polynomial L := P.map (algebraMap K L)
  have hPL_monic : PL.Monic := hmonic.map (algebraMap K L)
  have hPL_sep : PL.Separable := hsep.map
  have hPL_deg : PL.natDegree = P.natDegree := hmonic.natDegree_map (algebraMap K L)
  have hPL_ne_deg0 : PL.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPL_monic.ne_zero]
    have hPL_ne0 : PL.natDegree ≠ 0 := by rw [hPL_deg]; omega
    exact_mod_cast hPL_ne0
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root PL hPL_ne_deg0
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hPL_monic.ne_zero hQ
  have hX_ne0 : (X - C r₁ : Polynomial L) ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have hQ_deg : Q.natDegree + 1 = P.natDegree := by
    have h1 := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hX_ne0 hQ_ne0, Polynomial.natDegree_X_sub_C, hPL_deg] at h1
    omega
  have hQ_r1 : Q.eval r₁ ≠ 0 := by
    intro hr
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hdvd : (X - C r₁) * (X - C r₁) ∣ PL := by
      refine ⟨Q', ?_⟩
      rw [hQ, hQ']
      ring
    have hunit : IsUnit (X - C r₁ : Polynomial L) := hPL_sep.squarefree (X - C r₁) hdvd
    have hdeg0 : (X - C r₁ : Polynomial L).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    omega
  have hrem_root : (Q - C (Q.eval r₁)).IsRoot r₁ := by
    simp [Polynomial.IsRoot]
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hrem_root
  let c : L := (Q.eval r₁)⁻¹
  let ePoly : Polynomial L := C c * Q
  let uPoly : Polynomial L := -C c * S
  have hbez : ePoly + uPoly * (X - C r₁) = 1 := by
    have hQS : Q - (X - C r₁) * S = C (Q.eval r₁) := by
      have := congrArg (fun p => p + C (Q.eval r₁) - (X - C r₁) * S) hS
      simpa using this
    calc
      ePoly + uPoly * (X - C r₁)
          = C c * (Q - (X - C r₁) * S) := by dsimp only [ePoly, uPoly]; ring
      _ = C c * C (Q.eval r₁) := by rw [hQS]
      _ = C (c * Q.eval r₁) := (map_mul C c (Q.eval r₁)).symm
      _ = C 1 := by rw [inv_mul_cancel₀ hQ_r1]
      _ = 1 := map_one C
  have haeval_ne0 : ∀ f : Polynomial L, f ≠ 0 → f.natDegree < P.natDegree →
      Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) f ≠ 0 := by
    intro f hf hfd haev0
    have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
    obtain ⟨m, hm⟩ := hsupp
    have hcm : f.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    let b := Module.Basis.ofVectorSpace K L
    have hrep : ∃ j, b.repr (f.coeff m) j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcm
      apply b.repr.injective
      ext j
      simp [hall j]
    obtain ⟨j, hj⟩ := hrep
    let φ : L →ₗ[K] K := b.coord j
    have hφm : φ (f.coeff m) ≠ 0 := hj
    let T : L ⊗[K] R →ₗ[K] R :=
      TensorProduct.lift
        { toFun := fun x => (φ x) • LinearMap.id
          map_add' := fun x y => by ext r; simp [add_smul]
          map_smul' := fun s x => by ext r; simp [mul_smul] }
    have hT_tmul : ∀ (x : L) (r : R), T (x ⊗ₜ[K] r) = φ x • r := fun _ _ => rfl
    have hpow : ∀ n : ℕ, ((1 : L) ⊗ₜ[K] algebraMap K' R α) ^ n = (1 : L) ⊗ₜ[K] algebraMap K' R (α ^ n) := by
      intro n
      induction n with
      | zero => simp [Algebra.TensorProduct.one_def]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have haev_sum : Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) f =
        ∑ i ∈ f.support, (f.coeff i) ⊗ₜ[K] algebraMap K' R (α ^ i) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self f.natDegree)]
      have hsub : f.support ⊆ Finset.range (f.natDegree + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpow i, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
      · intro i _ hi
        have h0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
    let g : Polynomial K := ∑ i ∈ f.support, Polynomial.C (φ (f.coeff i)) * Polynomial.X ^ i
    have hTg : T (Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) f) =
        algebraMap K' R (Polynomial.aeval α g) := by
      rw [haev_sum, map_sum]
      simp only [g, map_sum, map_mul, aeval_C, aeval_X_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT_tmul, Algebra.smul_def, IsScalarTower.algebraMap_apply K K' R, ← map_mul,
        ← Algebra.smul_def, Algebra.smul_def]
    rw [haev0, map_zero] at hTg
    have hg0 : Polynomial.aeval α g = 0 :=
      RingHom.injective (algebraMap K' R) (by rw [← hTg, map_zero])
    have hg_coeff : ∀ k : ℕ, g.coeff k = if k ∈ f.support then φ (f.coeff k) else 0 := by
      intro k
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k ∈ f.support
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          simp [hik.symm]
        · intro h
          exact False.elim (h hk)
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hik : k ≠ i := fun h => hk (h ▸ hi)
        simp [hik]
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial K => p.coeff m) h0
      rw [hg_coeff m, if_pos hm, Polynomial.coeff_zero] at this
      exact hφm this
    have hg_deg : g.natDegree ≤ f.natDegree := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hg_coeff k]
      split_ifs with hks
      · exfalso
        exact not_le.mpr hk (Polynomial.le_natDegree_of_mem_supp k hks)
      · rfl
    have hdvd : P ∣ g := minpoly.dvd K α hg0
    have hle : P.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hg_ne0
    omega
  let e : L ⊗[K] R := Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) ePoly
  have hPL_zero : Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) PL = 0 := by
    have h1 : Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) (P.map (algebraMap K L)) =
        Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) P := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [show PL = P.map (algebraMap K L) from rfl, h1]
    have h2 : Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) P =
        (1 : L) ⊗ₜ[K] (algebraMap K' R (Polynomial.aeval α P)) := by
      let ψ : K' →ₐ[K] L ⊗[K] R :=
        (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).comp (IsScalarTower.toAlgHom K K' R)
      have hψ : ψ α = (1 : L) ⊗ₜ[K] algebraMap K' R α := rfl
      rw [← hψ, Polynomial.aeval_algHom_apply ψ α P]
      rfl
    rw [h2, minpoly.aeval K α, map_zero, TensorProduct.tmul_zero]
  have he_idem : e * (1 - e) = 0 := by
    have h1 : (1 - ePoly) = uPoly * (X - C r₁) := by
      have := congrArg (fun p => p - ePoly) hbez
      simpa using this.symm
    have h2 : ePoly * (1 - ePoly) = C c * uPoly * PL := by
      rw [h1, hQ]
      dsimp only [ePoly]
      ring
    have h3 : e * (1 - e) = Polynomial.aeval ((1 : L) ⊗ₜ[K] algebraMap K' R α) (ePoly * (1 - ePoly)) := by
      simp [e]
    rw [h3, h2, map_mul, hPL_zero, mul_zero]
  have hc_ne0 : c ≠ 0 := inv_ne_zero hQ_r1
  have hePoly_ne0 : ePoly ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne0) hQ_ne0
  have hePoly_deg : ePoly.natDegree = Q.natDegree := by
    dsimp only [ePoly]
    rw [Polynomial.natDegree_C_mul hc_ne0]
  have he_ne0 : e ≠ 0 := haeval_ne0 ePoly hePoly_ne0 (by omega)
  have h1ePoly_ne0 : (1 - ePoly : Polynomial L) ≠ 0 := by
    intro h0
    have heq : ePoly = 1 := (sub_eq_zero.mp h0).symm
    have hd := congrArg Polynomial.natDegree heq
    rw [hePoly_deg, Polynomial.natDegree_one] at hd
    omega
  have h1ePoly_deg : (1 - ePoly : Polynomial L).natDegree < P.natDegree := by
    have hle : (1 - ePoly : Polynomial L).natDegree ≤ max (1 : Polynomial L).natDegree ePoly.natDegree :=
      Polynomial.natDegree_sub_le 1 ePoly
    rw [Polynomial.natDegree_one, hePoly_deg] at hle
    omega
  have h1e_ne0 : 1 - e ≠ 0 := by
    have h := haeval_ne0 (1 - ePoly) h1ePoly_ne0 h1ePoly_deg
    simpa [e] using h
  -- Now use the nontrivial idempotent e in L ⊗[K] R to contradict ConnectedSpace (PrimeSpectrum (L ⊗[K] R))
  have he_mul : e * e = e := by
    have := sub_eq_zero.mp (show e - e * e = 0 by
      calc e - e * e = e * (1 - e) := by ring
      _ = 0 := he_idem)
    exact this.symm
  have h1e_mul : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e * (1 - e) := by ring
    _ = 1 - e := by rw [he_idem, sub_zero]
  have he_not_nil : ¬ IsNilpotent e := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp at hk
      exact he_ne0 (by calc e = e * 1 := (mul_one e).symm
        _ = e * 0 := by rw [hk]
        _ = 0 := mul_zero e)
    | succ k =>
      have hpow : ∀ n : ℕ, e ^ (n + 1) = e := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, he_mul]
      rw [hpow k] at hk
      exact he_ne0 hk
  have h1e_not_nil : ¬ IsNilpotent (1 - e) := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp at hk
      exact he_ne0 (by calc e = e * 1 := (mul_one e).symm
        _ = e * 0 := by rw [hk]
        _ = 0 := mul_zero e)
    | succ k =>
      have hpow : ∀ n : ℕ, (1 - e) ^ (n + 1) = 1 - e := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, h1e_mul]
      rw [hpow k] at hk
      exact h1e_ne0 hk
  let U : Set (PrimeSpectrum (L ⊗[K] R)) := (PrimeSpectrum.basicOpen e : Set _)
  let V : Set (PrimeSpectrum (L ⊗[K] R)) := (PrimeSpectrum.basicOpen (1 - e) : Set _)
  have hU_open : IsOpen U := (PrimeSpectrum.basicOpen e).isOpen
  have hV_open : IsOpen V := (PrimeSpectrum.basicOpen (1 - e)).isOpen
  have hU_ne : U.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    apply he_not_nil
    exact (PrimeSpectrum.basicOpen_eq_bot_iff e).mp (TopologicalSpace.Opens.coe_inj.mp h0)
  have hV_ne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    apply h1e_not_nil
    exact (PrimeSpectrum.basicOpen_eq_bot_iff (1 - e)).mp (TopologicalSpace.Opens.coe_inj.mp h0)
  have hUV_disj : U ∩ V = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpU hpV
    have hmul0 : e * (1 - e) ∈ p.asIdeal := by rw [he_idem]; exact p.asIdeal.zero_mem
    rcases p.isPrime.mem_or_mem hmul0 with h1 | h2
    · exact hpU h1
    · exact hpV h2
  have hUV_cov : U ∪ V = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_contra h
    push Not at h
    have h1 : e ∈ p.asIdeal := by
      by_contra hn
      exact h.1 hn
    have h2 : 1 - e ∈ p.asIdeal := by
      by_contra hn
      exact h.2 hn
    have hsum : (1 : L ⊗[K] R) ∈ p.asIdeal := by
      have : (1 : L ⊗[K] R) = e + (1 - e) := by ring
      rw [this]
      exact p.asIdeal.add_mem h1 h2
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hsum isUnit_one)
  have hpre : IsPreconnected (Set.univ : Set (PrimeSpectrum (L ⊗[K] R))) := isPreconnected_univ
  have hinter := hpre U V hU_open hV_open (by rw [hUV_cov])
    (by simpa using hU_ne) (by simpa using hV_ne)
  obtain ⟨p, _, hpUV⟩ := hinter
  rw [hUV_disj] at hpUV
  exact hpUV

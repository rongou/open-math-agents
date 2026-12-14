import OMAStatements.S_mo_166286

open Polynomial NumberField OMA.S_mo_166286

private theorem presentation {K : Type*} [Field K] [NumberField K] {f : ℤ[X]}
    (hm : f.Monic) (hf : Irreducible (f.map (algebraMap ℤ ℚ)))
    (e : AdjoinRoot (f.map (algebraMap ℤ ℚ)) ≃ₐ[ℚ] K) :
    f.natDegree = Module.finrank ℚ K := by
  rw [← e.toLinearEquiv.finrank_eq, ← hm.natDegree_map (algebraMap ℤ ℚ)]
  exact (AdjoinRoot.powerBasis hf.ne_zero).finrank.symm

private theorem resultant_norm {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (g : ℚ[X]) (n : ℕ) (hn : g.natDegree ≤ n) :
    (minpoly ℚ pb.gen).resultant g (minpoly ℚ pb.gen).natDegree n =
      Algebra.norm ℚ (aeval pb.gen g) := by
  classical
  let φ := algebraMap ℚ ℂ
  let f := minpoly ℚ pb.gen
  apply (algebraMap ℚ ℂ).injective
  change φ (f.resultant g f.natDegree n) = φ (Algebra.norm ℚ (aeval pb.gen g))
  rw [← Polynomial.resultant_map_map, ← (minpoly.monic pb.isIntegral_gen).natDegree_map φ]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans hn) (IsAlgClosed.splits _)]
  rw [(minpoly.monic pb.isIntegral_gen).map φ |>.leadingCoeff, one_pow, one_mul]
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  have hs : f.Separable := Algebra.IsSeparable.isSeparable ℚ pb.gen
  have hsep : (f.map φ).Separable := hs.map
  rw [Finset.prod_multiset_map_count]
  trans ∏ r : ((f.map φ).roots.toFinset : Finset ℂ), eval (r : ℂ) (g.map φ)
  · rw [Finset.prod_coe_sort _ (fun r => eval r (g.map φ))]
    apply Finset.prod_congr rfl
    intro r hr
    rw [Multiset.count_eq_one_of_mem (Polynomial.nodup_roots hsep) (Multiset.mem_toFinset.mp hr), pow_one]
  · let e : (K →ₐ[ℚ] ℂ) ≃ ((f.map φ).roots.toFinset : Finset ℂ) :=
      pb.liftEquiv'.trans (Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm)
    symm
    apply Fintype.prod_equiv e
    intro σ
    change σ (aeval pb.gen g) = eval (σ pb.gen) (g.map φ)
    rw [← aeval_algHom_apply, aeval_def, eval_map]

private theorem poly_power_discr {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (p : ℤ[X]) (hm : p.Monic)
    (hp : minpoly ℚ pb.gen = p.map (algebraMap ℤ ℚ)) :
    (algebraMap ℤ ℚ) p.discr = Algebra.discr ℚ (⇑pb.basis) := by
  have hdeg : (minpoly ℚ pb.gen).natDegree = p.natDegree := by rw [hp, hm.natDegree_map]
  have hrank : Module.finrank ℚ K = p.natDegree := pb.finrank.trans (pb.natDegree_minpoly.symm.trans hdeg)
  have hpos : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos, ← hrank]
    exact Module.finrank_pos
  have hR := Polynomial.resultant_deriv hpos
  rw [hm.leadingCoeff, mul_one] at hR
  have hN := resultant_norm pb (minpoly ℚ pb.gen).derivative (p.natDegree - 1)
    (by rw [← hdeg]; exact natDegree_derivative_le _)
  rw [hdeg, hp, derivative_map, resultant_map_map, hR] at hN
  rw [Algebra.discr_powerBasis_eq_norm, hrank, hp, derivative_map, ← hN]
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [← mul_assoc, ← mul_pow]
  simp

private theorem discr_family {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → RingOfIntegers K) :
    (algebraMap ℤ ℚ) (Algebra.discr ℤ v) =
      Algebra.discr ℚ (fun i => algebraMap (RingOfIntegers K) K (v i)) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  change (algebraMap ℤ ℚ) (Algebra.trace ℤ (RingOfIntegers K) (v i * v j)) =
    Algebra.trace ℚ K (algebraMap (RingOfIntegers K) K (v i) * algebraMap (RingOfIntegers K) K (v j))
  rw [← map_mul]
  exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (v i * v j)).symm

private theorem power_rational {K : Type*} [Field K] [NumberField K] (a : RingOfIntegers K)
    (h : (minpoly ℤ a).natDegree = Module.finrank ℚ K) :
    ∃ pb : PowerBasis ℚ K, pb.gen = algebraMap (RingOfIntegers K) K a := by
  let x := algebraMap (RingOfIntegers K) K a
  have ha : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly ℚ x = (minpoly ℤ a).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K ha
  have hd : (minpoly ℚ x).natDegree = Module.finrank ℚ K := by
    rw [hmin, (minpoly.monic ha).natDegree_map, h]
  have ht : (Algebra.adjoin ℚ ({x} : Set K)).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank ℚ (Algebra.adjoin ℚ ({x} : Set K)) = Module.finrank ℚ K
    rw [(Algebra.adjoin.powerBasis hx).finrank, Algebra.adjoin.powerBasis_dim, hd]
  have hp : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply top_unique
    intro y _
    change y ∈ (Algebra.adjoin ℚ ({x} : Set K)).toSubmodule
    rw [ht]
    trivial
  exact ⟨PowerBasis.ofAdjoinEqTop hx hp, PowerBasis.ofAdjoinEqTop_gen hx hp⟩

private theorem discr_powers {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) {n : ℕ} (hn : pb.dim = n) {x : S} (hx : pb.gen = x) :
    Algebra.discr R (fun i : Fin n => x ^ (i : ℕ)) = Algebra.discr R (⇑pb.basis) := by
  subst n
  subst x
  congr 1
  funext i
  exact (pb.basis_eq_pow i).symm

private theorem discr_minpoly {K : Type*} [Field K] [NumberField K] (a : RingOfIntegers K)
    (hn : (minpoly ℤ a).natDegree = Module.finrank ℚ K) :
    (minpoly ℤ a).discr = Algebra.discr ℤ (fun i : Fin (minpoly ℤ a).natDegree => a ^ (i : ℕ)) := by
  obtain ⟨pb, hpb⟩ := power_rational a hn
  have hi : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
  have hmin : minpoly ℚ pb.gen = (minpoly ℤ a).map (algebraMap ℤ ℚ) := by
    rw [hpb]
    exact minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hi
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [poly_power_discr pb _ (minpoly.monic hi) hmin, discr_family]
  simp only [map_pow]
  rw [discr_powers pb (pb.finrank.symm.trans hn.symm) hpb]

private theorem disc_to_adjoin {K : Type*} [Field K] [NumberField K]
    (a : RingOfIntegers K) {n : ℕ} (h : n = Module.finrank ℚ K)
    (hd : Algebra.discr ℤ (fun i : Fin n => a ^ (i : ℕ)) = NumberField.discr K) :
    Algebra.adjoin ℤ ({a} : Set (RingOfIntegers K)) = ⊤ := by
  classical
  let b₀ := RingOfIntegers.basis K
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (RingOfIntegers K)) = n := by
    rw [← Module.finrank_eq_card_basis b₀, RingOfIntegers.rank, h]
  let b := b₀.reindex (Fintype.equivFinOfCardEq hc)
  let v : Fin n → RingOfIntegers K := fun i => a ^ (i : ℕ)
  let f := b.constr ℤ v
  let M := LinearMap.toMatrix b b f
  have hf (i : Fin n) : f (b i) = v i := b.constr_basis ℤ v i
  have hM : Matrix.vecMul (⇑b) (M.map (algebraMap ℤ (RingOfIntegers K))) = v := by
    funext i
    rw [Matrix.vecMul, dotProduct, ← hf]
    convert b.sum_repr (f (b i)) using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.map_apply, Algebra.smul_def]
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, mul_comm]
  have hd' := Algebra.discr_of_matrix_vecMul (⇑b) M
  rw [hM, hd, NumberField.discr_eq_discr] at hd'
  have hu : M.det ^ 2 = 1 := by
    apply mul_right_cancel₀ (NumberField.discr_ne_zero K)
    rw [← hd', one_mul]
  have hunit : IsUnit M.det :=
    isUnit_iff_dvd_one.mpr ⟨M.det, by simpa only [pow_two] using hu.symm⟩
  let e : RingOfIntegers K ≃ₗ[ℤ] RingOfIntegers K :=
    LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := f) hunit
  apply top_unique
  intro x _
  let y := e.symm x
  have hy : e y = x := e.apply_symm_apply x
  rw [← hy, ← b.sum_repr y, map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [map_smul]
  change (b.repr y i) • f (b i) ∈ _
  rw [hf]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a)) _) _

private theorem certificate {K : Type*} [Field K] [NumberField K] (a : RingOfIntegers K) :
    gpCheck (Module.finrank ℚ K) (NumberField.discr K) (minpoly ℤ a) = true ↔
      Algebra.adjoin ℤ ({a} : Set (RingOfIntegers K)) = ⊤ := by
  simp only [gpCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hd⟩
    exact disc_to_adjoin a hn ((discr_minpoly a hn).symm.trans hd)
  · intro h
    have hi : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
    let pb := PowerBasis.ofAdjoinEqTop' hi h
    have hdim : pb.dim = (minpoly ℤ a).natDegree := PowerBasis.ofAdjoinEqTop'_dim hi h
    have hn : (minpoly ℤ a).natDegree = Module.finrank ℚ K :=
      hdim.symm.trans (pb.finrank.symm.trans (RingOfIntegers.rank K))
    refine ⟨hn, ?_⟩
    rw [discr_minpoly a hn, discr_powers pb hdim (PowerBasis.ofAdjoinEqTop'_gen hi h)]
    exact NumberField.discr_eq_discr K pb.basis

private theorem stages {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (RingOfIntegers K)) :
    (∃ B : ℕ, (gpStage b B).Nonempty) ↔
      ∃ a : RingOfIntegers K, gpCheck n (NumberField.discr K) (minpoly ℤ a) = true := by
  classical
  constructor
  · rintro ⟨B, c, hc⟩
    exact ⟨_, (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨a, ha⟩
    let v := b.equivFun a
    let B := ∑ i : Fin n, (v i).natAbs
    have habs (i : Fin n) : (v i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have bounds (i : Fin n) : -(B : ℤ) ≤ v i ∧ v i ≤ (B : ℤ) := by
      have h : ((v i).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast habs i
      rw [Int.natCast_natAbs, abs_le] at h
      exact h
    let c (i : Fin n) : Fin (2 * B + 1) := ⟨(v i + B).toNat, by
      have h := bounds i
      omega⟩
    have hcoords : (fun i => ((c i).val : ℤ) - (B : ℤ)) = v := by
      funext i
      change ((v i + B).toNat : ℤ) - (B : ℤ) = v i
      have h := bounds i
      omega
    refine ⟨B, c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only
    rwa [hcoords, b.equivFun.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_mo_166286.main := by
  intro K _ _ f hm hi he
  obtain ⟨e⟩ := he
  rw [presentation hm hi e]
  exact ⟨certificate, fun b => (stages b).trans (exists_congr certificate)⟩

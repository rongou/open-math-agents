import OMAStatements.S_mo_239929

open OMA.S_mo_239929
open Polynomial IntermediateField Set
open scoped IntermediateField.algebraAdjoinAdjoin

namespace OMA.P_mo_239929

lemma high_degree (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ y : ℂ_[p], n < (minpoly ℚ_[p] y).natDegree := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (n+1)
  have irr : Irreducible (X ^ q - C (p : ℚ_[p])) := by
    apply X_pow_sub_C_irreducible_of_prime hprime
    intro b hb
    have h := congrArg Padic.valuation hb
    rw [Padic.valuation_pow, Padic.valuation_p] at h
    have hd : (q : ℤ) ∣ 1 := ⟨_, h.symm⟩
    have hu := isUnit_of_dvd_one hd
    have hu' := Int.isUnit_iff.mp hu
    have hq2 := hprime.two_le
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hprime.pos
  refine ⟨y, ?_⟩
  have he : (X ^ q - C (p : ℚ_[p])) = minpoly ℚ_[p] y := by
    apply minpoly.eq_of_irreducible_of_monic irr
    · simp [hy]
    · exact monic_X_pow_sub_C _ hprime.ne_zero
  rw [← he, natDegree_X_pow_sub_C]
  omega

lemma not_algebraic (p : ℕ) [Fact p.Prime] :
    ¬ Algebra.IsAlgebraic ℚ_[p] ℂ_[p] := by
  intro h
  classical
  letI := h
  have int (x : ℂ_[p]) : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let deg (x : ℂ_[p]) := (minpoly ℚ_[p] x).natDegree
  let S (n : ℕ) := {x : ℂ_[p] | deg x ≤ n}
  have equiv (n : ℕ) (x : ℂ_[p]) :
      x ∈ S n ↔ ¬ LinearIndependent ℚ_[p] (fun i : Fin (n+1) => x ^ (i : ℕ)) := by
    constructor
    · intro hx hl
      letI := IntermediateField.adjoin.finiteDimensional (int x)
      let v : Fin (n+1) → ℚ_[p]⟮x⟯ := fun i => (IntermediateField.AdjoinSimple.gen ℚ_[p] x) ^ (i : ℕ)
      have hv : LinearIndependent ℚ_[p] v := by
        apply LinearIndependent.of_comp (f := (ℚ_[p]⟮x⟯).val.toLinearMap)
        simpa [v, Function.comp_def] using hl
      have hh := hv.fintype_card_le_finrank
      rw [Fintype.card_fin, IntermediateField.adjoin.finrank (int x)] at hh
      exact (Nat.not_succ_le_self n) (hh.trans hx)
    · intro hn
      by_contra hx
      apply hn
      have hh : n+1 ≤ deg x := Nat.succ_le_of_lt (Nat.lt_of_not_ge hx)
      exact (_root_.linearIndependent_pow (K := ℚ_[p]) x).comp (Fin.castLE hh) (Fin.castLE_injective hh)
  have closed (n : ℕ) : IsClosed (S n) := by
    have ho : IsOpen {f : Fin (n+1) → ℂ_[p] | LinearIndependent ℚ_[p] f} :=
      isOpen_setOfPred_linearIndependent
    have hc : Continuous (fun x : ℂ_[p] => fun i : Fin (n+1) => x ^ (i : ℕ)) :=
      continuous_pi fun i => continuous_id.pow _
    have hh := (ho.preimage hc).isClosed_compl
    convert hh using 1
    ext x
    exact equiv n x
  have cover : ⋃ n, S n = univ := by
    rw [eq_univ_iff_forall]
    intro x
    exact mem_iUnion.mpr ⟨deg x, by change deg x ≤ deg x; exact le_rfl⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨y, hy⟩ := high_degree p (n*n)
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt ℚ_[p] (show 0 < r / (‖y‖ + 1) by positivity)
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc
  let z := x + algebraMap ℚ_[p] ℂ_[p] c * y
  have hz : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [z]
    rw [add_sub_cancel_left, norm_mul, norm_algebraMap']
    have hh := (lt_div_iff₀ (show 0 < ‖y‖ + 1 by positivity)).mp hc'
    nlinarith [norm_nonneg y]
  have hx' : x ∈ S n := interior_subset hx
  have hz' : z ∈ S n := interior_subset (hb hz)
  let E := ℚ_[p]⟮x⟯
  let F := ℚ_[p]⟮z⟯
  letI : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional (int x)
  letI : FiniteDimensional ℚ_[p] F := IntermediateField.adjoin.finiteDimensional (int z)
  have hyE : y ∈ E ⊔ F := by
    have hxE : x ∈ E ⊔ F := (show E ≤ E ⊔ F from le_sup_left) (mem_adjoin_simple_self ℚ_[p] x)
    have hzE : z ∈ E ⊔ F := (show F ≤ E ⊔ F from le_sup_right) (mem_adjoin_simple_self ℚ_[p] z)
    have hm := (E ⊔ F).mul_mem ((E ⊔ F).algebraMap_mem c⁻¹) ((E ⊔ F).sub_mem hzE hxE)
    convert hm using 1
    dsimp [z]
    rw [add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  have hh := IntermediateField.finrank_le_of_le_right (adjoin_simple_le_iff.mpr hyE)
  rw [IntermediateField.adjoin.finrank (int y)] at hh
  have he : Module.finrank ℚ_[p] E ≤ n := by rw [show E = ℚ_[p]⟮x⟯ from rfl, IntermediateField.adjoin.finrank (int x)]; exact hx'
  have hf : Module.finrank ℚ_[p] F ≤ n := by rw [show F = ℚ_[p]⟮z⟯ from rfl, IntermediateField.adjoin.finrank (int z)]; exact hz'
  exact (not_lt_of_ge (hh.trans ((finrank_sup_le E F).trans (Nat.mul_le_mul he hf)))) hy

lemma two_sections (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K] [CharZero L]
    (ht : ¬ Algebra.IsAlgebraic K L) :
    ∃ g : L →ₐ[K] DualNumber L,
      (TrivSqZeroExt.fstHom K L L).comp g = AlgHom.id K L ∧
      g ≠ TrivSqZeroExt.inlAlgHom K L L := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have hn : Nonempty s := hs.nonempty_iff_transcendental.mpr (Algebra.transcendental_iff_not_isAlgebraic.mpr ht)
  let i : s := Classical.choice hn
  let A := Algebra.adjoin K (Set.range ((↑) : s → L))
  let B := IntermediateField.adjoin K (Set.range ((↑) : s → L))
  let a : A →ₐ[K] DualNumber L :=
    (MvPolynomial.aeval (fun j : s => (TrivSqZeroExt.inl (j : L) + TrivSqZeroExt.inr (if j = i then (1 : L) else 0) : DualNumber L))).comp
      hs.1.aevalEquiv.symm.toAlgHom
  have ha : (TrivSqZeroExt.fstHom K L L).comp a = A.val := by
    apply (AlgHom.cancel_right (f := hs.1.aevalEquiv.toAlgHom) hs.1.aevalEquiv.surjective).mp
    ext j
    simp [a, A, AlgebraicIndependent.aevalEquiv_apply_coe]
    split <;> rfl
  letI : Algebra A (DualNumber L) := a.toRingHom.toAlgebra
  haveI : Algebra.IsAlgebraic B L := hs.isAlgebraic_field
  haveI : Algebra.IsSeparable B L := inferInstance
  haveI : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isSeparable B L
  haveI : Algebra.FormallySmooth B L := inferInstance
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallySmooth A L := Algebra.FormallySmooth.comp A B L
  let pi : DualNumber L →ₐ[A] L :=
    { (TrivSqZeroExt.fstHom K L L).toRingHom with
      commutes' := fun x => AlgHom.congr_fun ha x }
  have hp : Function.Surjective pi := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hnil : IsNilpotent (RingHom.ker pi.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq L L⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) pi hp hnil
  have hg := Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id A L) pi hp hnil
  let gK : L →ₐ[K] DualNumber L :=
    { g.toRingHom with
      commutes' := fun k => by
        change g (algebraMap K L k) = algebraMap K (DualNumber L) k
        rw [IsScalarTower.algebraMap_apply K A L, g.commutes]
        exact a.commutes k }
  refine ⟨gK, ?_, ?_⟩
  · ext x
    exact AlgHom.congr_fun hg x
  · intro he
    let x : A := hs.1.aevalEquiv (MvPolynomial.X i)
    have h := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he (algebraMap A L x))
    change (g (algebraMap A L x)).snd = 0 at h
    rw [g.commutes] at h
    change (a x).snd = 0 at h
    simp [a, x] at h

end OMA.P_mo_239929

open OMA.P_mo_239929

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_239929.main := by
  intro p _ K _ D _ _ θ hθ
  dsimp
  have ht : ¬ Algebra.IsAlgebraic K ℂ_[p] := by
    intro h
    letI := h
    haveI := Algebra.IsAlgebraic.of_finite ℚ_[p] K
    exact not_algebraic p (Algebra.IsAlgebraic.trans ℚ_[p] K ℂ_[p])
  obtain ⟨g, hg, hne⟩ := two_sections K ℂ_[p] ht
  let g' : ℂ_[p] →ₐ[integers p K] DualNumber ℂ_[p] :=
    { g.toRingHom with commutes' := fun x => g.commutes x.val }
  refine ⟨fun x => ⟨TrivSqZeroExt.inl x, rfl⟩, TrivSqZeroExt.kerIdeal_sq _ _, ?_⟩
  refine ⟨g'.comp θ, (TrivSqZeroExt.inlAlgHom (integers p K) ℂ_[p] ℂ_[p]).comp θ, ?_, ?_, ?_⟩
  · intro h
    apply hne
    apply AlgHom.ext
    intro x
    obtain ⟨d, rfl⟩ := hθ x
    exact AlgHom.congr_fun h d
  · ext d
    exact AlgHom.congr_fun hg (θ d)
  · ext d
    rfl

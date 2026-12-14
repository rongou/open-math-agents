import OMAStatements.S_mo_492722
import Mathlib

-- Problem: mo-492722
-- Upstream: https://mathoverflow.net/questions/492722
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_492722

open MvPowerSeries TrivSqZeroExt
open OMA.S_mo_492722 (DualNumbers TangentPoints InJacobianKernel)

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
variable {n : ℕ}

private noncomputable def chosenVariable (d : Fin n →₀ ℕ) : Option (Fin n) :=
  if h : d.support.Nonempty then some h.choose else none

private theorem chosenVariable_mem {d : Fin n →₀ ℕ} {i : Fin n}
    (h : chosenVariable d = some i) : i ∈ d.support := by
  unfold chosenVariable at h
  split at h
  next hd =>
    cases h
    exact hd.choose_spec
  next => contradiction

private theorem chosenVariable_exists {d : Fin n →₀ ℕ} (h : d ≠ 0) :
    ∃ i, chosenVariable d = some i := by
  have hd : d.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun hs => h (Finsupp.support_eq_empty.mp hs))
  exact ⟨hd.choose, dif_pos hd⟩

private noncomputable def tail (f : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    MvPowerSeries (Fin n) Λ :=
  fun d => if chosenVariable (Finsupp.single i 1 + d) = some i then
    coeff (Finsupp.single i 1 + d) f else 0

private theorem tail_const (f : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    constantCoeff (tail f i) = coeff (Finsupp.single i 1) f := by
  have hn : (Finsupp.single i (1 : ℕ)) ≠ 0 := by simp
  obtain ⟨j, hj⟩ := chosenVariable_exists hn
  have he : j = i := by simpa using chosenVariable_mem hj
  subst j
  change (if chosenVariable (Finsupp.single i 1 + 0) = some i then
    coeff (Finsupp.single i 1 + 0) f else 0) = _
  simp [hj]

private theorem expand_series (f : MvPowerSeries (Fin n) Λ) :
    f = C (constantCoeff f) + ∑ i, X i * tail f i := by
  classical
  ext d
  rw [map_add, map_sum]
  by_cases hd : d = 0
  · subst d
    simp [coeff_zero_X_mul]
  · obtain ⟨i, hi⟩ := chosenVariable_exists hd
    have coeff_term (j : Fin n) :
        coeff d (X j * tail f j) = if chosenVariable d = some j then coeff d f else 0 := by
      rw [X, coeff_monomial_mul]
      split
      next hle =>
        have he : Finsupp.single j 1 + (d - Finsupp.single j 1) = d :=
          add_tsub_cancel_of_le hle
        change 1 * (if chosenVariable (Finsupp.single j 1 + (d - Finsupp.single j 1)) =
          some j then coeff (Finsupp.single j 1 + (d - Finsupp.single j 1)) f else 0) = _
        rw [he, one_mul]
      next hle =>
        have hj : chosenVariable d ≠ some j := by
          intro h
          exact hle (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
            (Finsupp.mem_support_iff.mp (chosenVariable_mem h))))
        simp [hj]
    simp [coeff_C, hd, coeff_term, hi]

private theorem linear_mul (f g : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      coeff (Finsupp.single i 1) f * constantCoeff g := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp

private noncomputable def constantValue (f : MvPowerSeries (Fin n) Λ) : k :=
  algebraMap Λ k (constantCoeff f)

private noncomputable def linearValue (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) : k :=
  ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i

private noncomputable def linearEval (v : Fin n → k) : MvPowerSeries (Fin n) Λ →ₐ[Λ] DualNumbers k where
  toFun f := (constantValue f, linearValue v f)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · simp [constantValue]
    · simp [linearValue]
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp [constantValue]
    · simp [linearValue, coeff_one]
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change constantValue (f + g) = constantValue f + constantValue g
      simp [constantValue]
    · change linearValue v (f + g) = linearValue v f + linearValue v g
      simp [linearValue, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change constantValue (f * g) = constantValue f * constantValue g
      simp [constantValue]
    · change linearValue v (f * g) =
        constantValue f * linearValue v g + linearValue v f * constantValue g
      simp only [linearValue, constantValue, linear_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  commutes' a := by
    rw [← MvPowerSeries.c_eq_algebraMap, TrivSqZeroExt.algebraMap_eq_inl']
    apply TrivSqZeroExt.ext
    · simp [constantValue]
    · simp [linearValue, coeff_C]

private theorem linearEval_X (v : Fin n → k) (i : Fin n) :
    (linearEval (Λ := Λ) v (X i)).snd = v i := by
  change linearValue v (X i) = v i
  simp [linearValue, coeff_index_single_X, eq_comm]

private theorem snd_eq_linearValue
    (φ : MvPowerSeries (Fin n) Λ →ₐ[Λ] DualNumbers k)
    (hφ : ∀ f, (φ f).fst = constantValue f) (f : MvPowerSeries (Fin n) Λ) :
    (φ f).snd = linearValue (fun i => (φ (X i)).snd) f := by
  conv_lhs => rw [expand_series f]
  rw [map_add, map_sum, snd_add, snd_sum, MvPowerSeries.c_eq_algebraMap, φ.commutes,
    TrivSqZeroExt.algebraMap_eq_inl', snd_inl, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, snd_mul, hφ (X i), hφ (tail f i)]
  simp [constantValue, tail_const, mul_comm, smul_eq_mul]

end OMA.Aux_mo_492722

theorem OMA.solution : type_of% @OMA.S_mo_492722.main := by
  classical
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations relations_present origin
  open OMA.Aux_mo_492722 MvPowerSeries TrivSqZeroExt in
  open OMA.S_mo_492722 (DualNumbers TangentPoints InJacobianKernel) in
  let coordinates (lift : TangentPoints point) (i : Fin n) :=
    (lift.val (presentation (X i))).snd
  have snd_lift (lift : TangentPoints point) (f : MvPowerSeries (Fin n) Λ) :
      (lift.val (presentation f)).snd = linearValue (coordinates lift) f :=
    snd_eq_linearValue (lift.val.comp presentation)
      (fun p => (lift.property (presentation p)).trans (origin p)) f
  have rel_zero (j : Fin m) : presentation (relations j) = 0 := by
    have h : relations j ∈ RingHom.ker presentation.toRingHom := by
      rw [← relations_present]
      exact Ideal.subset_span (Set.mem_range_self j)
    exact RingHom.mem_ker.mp h
  have coord_kernel (lift : TangentPoints point) :
      InJacobianKernel relations (coordinates lift) := by
    intro j
    change linearValue (coordinates lift) (relations j) = 0
    rw [← snd_lift lift, rel_zero, map_zero, snd_zero]
  let Kernel := { v : Fin n → IsLocalRing.ResidueField Λ // InJacobianKernel relations v }
  have eval_kernel (v : Kernel) :
      RingHom.ker presentation.toRingHom ≤ RingHom.ker (linearEval v.val).toRingHom := by
    rw [← relations_present, Ideal.span_le]
    rintro f ⟨j, rfl⟩
    apply RingHom.mem_ker.mpr
    apply TrivSqZeroExt.ext
    · change constantValue (k := IsLocalRing.ResidueField Λ) (relations j) = 0
      rw [constantValue, ← origin, rel_zero, map_zero]
    · exact v.property j
  let fromCoords (v : Kernel) : TangentPoints point :=
    ⟨presentation.liftOfSurjective surjective (linearEval v.val) (eval_kernel v), by
      intro r
      obtain ⟨f, rfl⟩ := surjective r
      rw [AlgHom.liftOfSurjective_apply]
      exact (origin f).symm⟩
  refine ⟨{
    toFun := fun lift => ⟨coordinates lift, coord_kernel lift⟩
    invFun := fromCoords
    left_inv := ?_
    right_inv := ?_ }, fun _ _ => rfl⟩
  · intro lift
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    obtain ⟨f, rfl⟩ := surjective r
    change presentation.liftOfSurjective surjective (linearEval (coordinates lift))
      (eval_kernel ⟨coordinates lift, coord_kernel lift⟩) (presentation f) = _
    rw [AlgHom.liftOfSurjective_apply]
    apply TrivSqZeroExt.ext
    · exact (origin f).symm.trans (lift.property (presentation f)).symm
    · exact (snd_lift lift f).symm
  · intro v
    apply Subtype.ext
    funext i
    change (presentation.liftOfSurjective surjective (linearEval v.val) (eval_kernel v)
      (presentation (X i))).snd = v.val i
    rw [AlgHom.liftOfSurjective_apply, linearEval_X]

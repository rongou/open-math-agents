import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-! The p-adic Littlewood exceptional set has Hausdorff dimension zero. -/

/- BugeaudStrongApproximation -/
section

/-
Strong approximation at `p` for `SL₂`, as used in the proof of Mahler's
criterion in Einsiedler and Kleinbock, §2.1.

The diagonal lattice in `SL₂(ℝ) × SL₂(ℚ_p)` is the image of
`SL₂(ℤ[1/p])`. Each left coset has a representative in
`SL₂(ℝ) × SL₂(ℤ_p)`. The real compactness input is separate.
https://doi.org/10.1112/S0010437X07002801
-/

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

namespace BugeaudStrongApproximation

abbrev LocalizedIntegers (p : ℕ) := Localization.Away (p : ℤ)

noncomputable def toPadics (p : ℕ) [hp : Fact p.Prime] :
    LocalizedIntegers p →+* ℚ_[p] :=
  Localization.awayLift (Int.castRingHom ℚ_[p]) (p : ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))

noncomputable def toReals (p : ℕ) [hp : Fact p.Prime] :
    LocalizedIntegers p →+* ℝ :=
  Localization.awayLift (Int.castRingHom ℝ) (p : ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))

private theorem toPadics_fraction (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (m : ℕ) :
    toPadics p (Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩) =
      (a : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹ := by
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hunit : (Int.castRingHom ℚ_[p]) (p : ℤ) * (p : ℚ_[p])⁻¹ = 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using mul_inv_cancel₀ hp₀
  simpa only [toPadics, Int.coe_castRingHom, inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℚ_[p]) (p : ℤ) a ((p : ℚ_[p])⁻¹) hunit m

private theorem toPadics_of_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    toPadics p (algebraMap ℤ (LocalizedIntegers p) a) = (a : ℚ_[p]) := by
  unfold toPadics
  rw [IsLocalization.Away.lift_eq, Int.coe_castRingHom]

private theorem toReals_of_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    toReals p (algebraMap ℤ (LocalizedIntegers p) a) = (a : ℝ) := by
  unfold toReals
  rw [IsLocalization.Away.lift_eq, Int.coe_castRingHom]

/-- A localized integer integral at `p` comes from an integer. -/
theorem localized_integral_iff (p : ℕ) [hp : Fact p.Prime] (z : LocalizedIntegers p) :
    ‖toPadics p z‖ ≤ 1 ↔ ∃ a : ℤ, algebraMap ℤ (LocalizedIntegers p) a = z := by
  constructor
  · intro hz
    obtain ⟨a, y, rfl⟩ :=
      IsLocalization.exists_mk'_eq (S := LocalizedIntegers p) (Submonoid.powers (p : ℤ)) z
    rcases y with ⟨y, m, hm⟩
    subst y
    have hpower : (p : ℚ_[p]) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [← Localization.mk_eq_mk'_apply, toPadics_fraction, norm_mul, norm_inv,
      mul_inv_le_iff₀ (norm_pos_iff.mpr hpower), one_mul, norm_pow, Padic.norm_p,
      inv_pow, ← zpow_natCast, ← zpow_neg] at hz
    obtain ⟨b, hb⟩ := (Padic.norm_int_le_pow_iff_dvd a m).mp hz
    refine ⟨b, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [hb, map_mul, mul_comm]
  · rintro ⟨a, rfl⟩
    rw [toPadics_of_int]
    exact Padic.norm_int_le_one a

/-- The localized determinant-one matrices with integral `p`-adic entries
are exactly the images of the integer determinant-one matrices. -/
theorem localized_integral_sl2_iff (p : ℕ) [Fact p.Prime]
    (γ : SL(2, LocalizedIntegers p)) :
    (∀ i j, ‖(map (toPadics p) γ) i j‖ ≤ 1) ↔
      ∃ g : SL(2, ℤ), map (algebraMap ℤ (LocalizedIntegers p)) g = γ := by
  classical
  let e := algebraMap ℤ (LocalizedIntegers p)
  constructor
  · intro hγ
    have hentry (i j : Fin 2) : ∃ a : ℤ, e a = γ i j :=
      (localized_integral_iff p (γ i j)).1 (hγ i j)
    choose a ha using hentry
    let A : Matrix (Fin 2) (Fin 2) ℤ := a
    have hA : e.mapMatrix A = γ.val := by ext i j; exact ha i j
    have he : Function.Injective e := by
      intro a b h
      apply Int.cast_injective (α := ℝ)
      simpa only [e, toReals_of_int] using congrArg (toReals p) h
    have hdet : A.det = 1 := by
      apply he
      rw [map_one, RingHom.map_det, hA]
      exact γ.prop
    exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩
  · rintro ⟨g, rfl⟩ i j
    change ‖toPadics p (e (g i j))‖ ≤ 1
    rw [toPadics_of_int]
    exact Padic.norm_int_le_one _

/-- Density of the `p`-local integers in `ℚ_p`. -/
theorem denseRange_toPadics (p : ℕ) [hp : Fact p.Prime] : DenseRange (toPadics p) := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p
    (show 0 < (‖x‖ + 1)⁻¹ by positivity)
  let power : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpower : power ≠ 0 := pow_ne_zero m hp₀
  have hnorm_pos : 0 < ‖power‖ := norm_pos_iff.mpr hpower
  have hnorm_power : ‖power‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [show power = (p : ℚ_[p]) ^ m from rfl, norm_pow, Padic.norm_p,
      inv_pow, zpow_neg, zpow_natCast]
  have hsmall : ‖x * power‖ ≤ 1 := by
    rw [norm_mul, hnorm_power]
    calc
      _ ≤ ‖x‖ * (‖x‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
      _ ≤ 1 := (mul_inv_le_iff₀ (by positivity)).2 (by linarith)
  let y : ℤ_[p] := ⟨x * power, hsmall⟩
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (PadicInt.denseRange_intCast y)
    (ε * ‖power‖) (mul_pos hε hnorm_pos)
  have ha' : ‖x * power - (a : ℚ_[p])‖ < ε * ‖power‖ := by
    rw [dist_eq_norm_sub, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at ha
    exact ha
  refine ⟨Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩, ?_⟩
  rw [toPadics_fraction, dist_eq_norm]
  change ‖x - (a : ℚ_[p]) * power⁻¹‖ < ε
  have hcancel : x - (a : ℚ_[p]) * power⁻¹ =
      (x * power - (a : ℚ_[p])) * power⁻¹ := by
    rw [sub_mul, mul_assoc x, mul_inv_cancel₀ hpower, mul_one]
  rw [hcancel, norm_mul, norm_inv, mul_inv_lt_iff₀ hnorm_pos]
  exact ha'

private theorem map_transvection {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin 2} (h : i ≠ j) (c : R) :
    map f (transvection h c) = transvection h (f c) := by
  apply Subtype.ext
  change f.mapMatrix (1 + Matrix.single i j c) = 1 + Matrix.single i j (f c)
  rw [map_add, map_one]
  congr 1
  ext a b
  by_cases he : i = a ∧ j = b <;> simp [Matrix.single, he]

private theorem continuous_transvection {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] {i j : Fin 2} (h : i ≠ j) :
    Continuous (transvection h : F → SL(2, F)) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun a b => ?_
  change Continuous fun c : F => (Matrix.transvection i j c) a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.transvection, Matrix.single, ha, hb] <;> fun_prop

/-- Density of the localized determinant-one matrices in `SL₂(ℚ_p)`. -/
theorem denseRange_sl2_toPadics (p : ℕ) [Fact p.Prime] :
    DenseRange (map (n := Fin 2) (toPadics p)) := by
  intro g
  let f := map (n := Fin 2) (toPadics p)
  change g ∈ closure (Set.range f)
  apply Matrix.SL2.transvection_induction (fun g => g ∈ closure (Set.range f)) _ _ g
  · intro i j h c
    apply map_mem_closure (continuous_transvection h) (denseRange_toPadics p c)
    rintro _ ⟨a, rfl⟩
    exact ⟨transvection h a, map_transvection (toPadics p) h a⟩
  · intro A B hA hB
    apply map_mem_closure₂ continuous_mul hA hB
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, map_mul f a b⟩

private theorem lift_integral_sl2 (p : ℕ) [Fact p.Prime] (g : SL(2, ℚ_[p]))
    (hg : ∀ i j, ‖g i j‖ ≤ 1) :
    ∃ k : SL(2, ℤ_[p]), map PadicInt.Coe.ringHom k = g := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => ⟨g i j, hg i j⟩
  have hA : PadicInt.Coe.ringHom.mapMatrix A = g.val := by ext i j; rfl
  have hdet : A.det = 1 := by
    apply Subtype.coe_injective (p := (PadicInt.subring p).carrier)
    change (PadicInt.Coe.ringHom) A.det = (PadicInt.Coe.ringHom) 1
    rw [map_one, RingHom.map_det, hA]
    exact g.prop
  exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩

/-- The `p`-adic factor decomposes into an integral matrix and a localized matrix. -/
theorem factor_sl2_padic (p : ℕ) [Fact p.Prime] (g : SL(2, ℚ_[p])) :
    ∃ (k : SL(2, ℤ_[p])) (γ : SL(2, LocalizedIntegers p)),
      map PadicInt.Coe.ringHom k * map (toPadics p) γ = g := by
  let U : Set (SL(2, ℚ_[p])) := {h | ∀ i j, ‖(g * h) i j‖ ≤ 1}
  have hU : IsOpen U := by
    have hset : U = ⋂ (i : Fin 2) (j : Fin 2),
        (fun h : SL(2, ℚ_[p]) => (g * h) i j) ⁻¹' Metric.closedBall 0 1 := by
      ext h
      simp [U, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    apply (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage
    exact (_root_.continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_const.mul continuous_id) i)
  have hnonempty : U.Nonempty := by
    refine ⟨g⁻¹, fun i j => ?_⟩
    rw [mul_inv_cancel]
    by_cases h : i = j <;> simp [h]
  obtain ⟨a, ha⟩ := (denseRange_sl2_toPadics p).exists_mem_open hU hnonempty
  obtain ⟨k, hk⟩ := lift_integral_sl2 p (g * map (toPadics p) a) ha
  refine ⟨k, a⁻¹, ?_⟩
  rw [hk, map_inv, mul_inv_cancel_right]

abbrev Ambient (p : ℕ) [Fact p.Prime] := SL(2, ℝ) × SL(2, ℚ_[p])

noncomputable def diagonal (p : ℕ) [Fact p.Prime] : SL(2, LocalizedIntegers p) →* Ambient p :=
  (map (toReals p)).prod (map (toPadics p))

/-- Every coset of the diagonal lattice has an integral `p`-adic representative. -/
theorem exists_integral_representative (p : ℕ) [Fact p.Prime]
    (g : Ambient p) : ∃ (s : SL(2, ℝ)) (k : SL(2, ℤ_[p])),
    QuotientGroup.mk (s := (diagonal p).range) (s, map PadicInt.Coe.ringHom k) =
      QuotientGroup.mk (s := (diagonal p).range) g := by
  obtain ⟨k, γ, hγ⟩ := factor_sl2_padic p g.2
  let s := g.1 * (map (toReals p) γ)⁻¹
  refine ⟨s, k, QuotientGroup.eq.mpr ?_⟩
  refine ⟨γ, ?_⟩
  apply Prod.ext
  · change map (toReals p) γ = s⁻¹ * g.1
    simp [s, mul_assoc]
  · change map (toPadics p) γ = (map PadicInt.Coe.ringHom k)⁻¹ * g.2
    rw [← hγ, inv_mul_cancel_left]

/-- Compactness of `SL₂(ℤ_p)`, using its closed determinant-one embedding. -/
theorem compactSpace_integral_sl2 (p : ℕ) [Fact p.Prime] : CompactSpace SL(2, ℤ_[p]) := by
  let _ : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℤ_[p])).compactSpace

/-- A compact real matrix family and arbitrary integral `p`-adic factors
have compact image in the diagonal quotient. -/
theorem isCompact_integral_cosets (p : ℕ) [Fact p.Prime] (C : Set SL(2, ℝ)) (hC : IsCompact C) :
    IsCompact ((fun x : SL(2, ℝ) × SL(2, ℤ_[p]) =>
      QuotientGroup.mk (s := (diagonal p).range) (x.1, map PadicInt.Coe.ringHom x.2)) ''
      (C ×ˢ (Set.univ : Set SL(2, ℤ_[p])))) := by
  let _ : CompactSpace SL(2, ℤ_[p]) := compactSpace_integral_sl2 p
  apply (hC.prod isCompact_univ).image
  apply QuotientGroup.continuous_mk.comp
  apply continuous_fst.prodMk
  have hcoe : Continuous (PadicInt.Coe.ringHom : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
  exact hcoe.specialLinearGroup_map.comp continuous_snd

open scoped Matrix

/-- The two components of a localized lattice vector after applying an ambient matrix. -/
noncomputable def pairedVector (p : ℕ) [Fact p.Prime] (g : Ambient p) (z : Fin 2 → LocalizedIntegers p) :
    (Fin 2 → ℝ) × (Fin 2 → ℚ_[p]) :=
  (g.1.val *ᵥ (toReals p ∘ z), g.2.val *ᵥ (toPadics p ∘ z))

/-- A lower bound on the nonzero lattice vectors in the product maximum norm. -/
def NoShortPairedVector (p : ℕ) [Fact p.Prime] (δ : ℝ) (g : Ambient p) : Prop :=
  ∀ z : Fin 2 → LocalizedIntegers p, z ≠ 0 →
    ¬ ((∀ i, ‖(pairedVector p g z).1 i‖ < δ) ∧
       (∀ i, ‖(pairedVector p g z).2 i‖ < δ))

private theorem pairedVector_mul_diagonal (p : ℕ) [Fact p.Prime] (g : Ambient p)
    (γ : SL(2, LocalizedIntegers p)) (z : Fin 2 → LocalizedIntegers p) :
    pairedVector p (g * diagonal p γ) z = pairedVector p g (γ.val *ᵥ z) := by
  have hmap {F : Type} [CommRing F] (e : LocalizedIntegers p →+* F) :
      (map e γ).val *ᵥ (e ∘ z) = e ∘ (γ.val *ᵥ z) := by
    funext i
    exact (RingHom.map_mulVec e γ.val z i).symm
  apply Prod.ext
  · change (g.1 * map (toReals p) γ).val *ᵥ (toReals p ∘ z) = _
    rw [show (g.1 * map (toReals p) γ).val = g.1.val * (map (toReals p) γ).val from rfl,
      ← Matrix.mulVec_mulVec, hmap]
    rfl
  · change (g.2 * map (toPadics p) γ).val *ᵥ (toPadics p ∘ z) = _
    rw [show (g.2 * map (toPadics p) γ).val = g.2.val * (map (toPadics p) γ).val from rfl,
      ← Matrix.mulVec_mulVec, hmap]
    rfl

/-- The lower bound is invariant under the change of localized basis. -/
theorem noShortPairedVector_mul_diagonal_iff (p : ℕ) [Fact p.Prime] (δ : ℝ) (g : Ambient p)
    (γ : SL(2, LocalizedIntegers p)) :
    NoShortPairedVector p δ (g * diagonal p γ) ↔ NoShortPairedVector p δ g := by
  have hinv (A : SL(2, LocalizedIntegers p)) (z : Fin 2 → LocalizedIntegers p) :
      A⁻¹.val *ᵥ (A.val *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, ← show (A⁻¹ * A).val = A⁻¹.val * A.val from rfl,
      inv_mul_cancel]
    exact Matrix.one_mulVec z
  have hsurj : Function.Surjective (fun z => γ.val *ᵥ z) := by
    intro z
    exact ⟨γ⁻¹.val *ᵥ z, by simpa only [inv_inv] using hinv γ⁻¹ z⟩
  constructor
  · intro h z hz hzshort
    obtain ⟨w, rfl⟩ := hsurj z
    have hw : w ≠ 0 := by
      rintro rfl
      exact hz (Matrix.mulVec_zero _)
    apply h w hw
    rwa [pairedVector_mul_diagonal]
  · intro h z hz hzshort
    have hne : γ.val *ᵥ z ≠ 0 := by
      intro hz0
      apply hz
      simpa only [hz0, Matrix.mulVec_zero] using (hinv γ z).symm
    apply h _ hne
    rwa [pairedVector_mul_diagonal] at hzshort

/-- The ordinary real two-dimensional lattice has no nonzero vector in the open box. -/
def NoShortRealVector (δ : ℝ) (g : SL(2, ℝ)) : Prop :=
  ∀ z : Fin 2 → ℤ, z ≠ 0 → ¬ ∀ i, ‖(g.val *ᵥ fun j => (z j : ℝ)) i‖ < δ

/-- Once the `p`-adic factor is integral, scaling an integer vector by
`p^m` makes that factor small. A real short vector at the adjusted radius
would then give a short paired vector. -/
theorem noShortRealVector_of_integral_padic (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (m : ℕ)
    (hm : ‖(p : ℚ_[p]) ^ m‖ < δ) (g : SL(2, ℝ)) (k : SL(2, ℤ_[p]))
    (h : NoShortPairedVector p δ (g, map PadicInt.Coe.ringHom k)) :
    NoShortRealVector (δ / (p : ℝ) ^ m) g := by
  intro z hz hsmall
  let w : Fin 2 → LocalizedIntegers p :=
    fun i => algebraMap ℤ (LocalizedIntegers p) ((p : ℤ) ^ m * z i)
  have hwℝ : toReals p ∘ w = (p : ℝ) ^ m • (fun i => (z i : ℝ)) := by
    funext i
    simp [w, smul_eq_mul]
  have hwℚ : toPadics p ∘ w = (p : ℚ_[p]) ^ m • (fun i => (z i : ℚ_[p])) := by
    funext i
    simp [w, smul_eq_mul]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpm := pow_pos hp_pos m
  have hwne : w ≠ 0 := by
    intro hw
    apply hz
    funext i
    have hi := congrFun hwℝ i
    rw [hw] at hi
    simp only [Function.comp_apply, Pi.zero_apply, map_zero, Pi.smul_apply, smul_eq_mul] at hi
    have hi' : (z i : ℝ) = 0 := (mul_eq_zero.mp hi.symm).resolve_left hpm.ne'
    exact_mod_cast hi'
  apply h w hwne
  constructor
  · intro i
    change ‖(g.val *ᵥ (toReals p ∘ w)) i‖ < δ
    rw [hwℝ, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hpm.le]
    rw [mul_comm]
    exact (lt_div_iff₀ hpm).mp (hsmall i)
  · intro i
    let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    let zInt : Fin 2 → ℤ_[p] := fun j => z j
    have hmap : ((map e k).val *ᵥ (fun j => (z j : ℚ_[p]))) i = e ((k.val *ᵥ zInt) i) :=
      (RingHom.map_mulVec e k.val zInt i).symm
    have hbound : ‖((map e k).val *ᵥ (fun j => (z j : ℚ_[p]))) i‖ ≤ 1 :=
      hmap ▸ PadicInt.norm_le_one _
    change ‖((map e k).val *ᵥ (toPadics p ∘ w)) i‖ < δ
    rw [hwℚ, Matrix.mulVec_smul, Pi.smul_apply, norm_smul]
    exact ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (mul_one _)).trans_lt hm

/-- The real compactness input, phrased as a compact set of matrix representatives. -/
def RealMahlerRepresentatives : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : Set SL(2, ℝ), IsCompact C ∧
    ∀ g : SL(2, ℝ), NoShortRealVector δ g →
      ∃ γ : SL(2, ℤ), g * map (Int.castRingHom ℝ) γ ∈ C

/-- The real compactness criterion implies the compact-cover direction of
the corresponding `S`-arithmetic criterion. -/
theorem paired_compact_cover_of_real_mahler (hReal : RealMahlerRepresentatives)
    (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ g : Ambient p, NoShortPairedVector p δ g → QuotientGroup.mk g ∈ K := by
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hδ
  have hmNorm : ‖(p : ℚ_[p]) ^ m‖ < δ := by
    rwa [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨C, hC, hc⟩ := hReal (δ / (p : ℝ) ^ m) (div_pos hδ (pow_pos hp_pos m))
  let compactImage := fun x : SL(2, ℝ) × SL(2, ℤ_[p]) =>
    QuotientGroup.mk (s := (diagonal p).range) (x.1, map PadicInt.Coe.ringHom x.2)
  refine ⟨compactImage '' (C ×ˢ Set.univ), isCompact_integral_cosets p C hC, ?_⟩
  intro g hg
  obtain ⟨k, γ, hγ⟩ := factor_sl2_padic p g.2
  let s := g.1 * (map (toReals p) γ)⁻¹
  let base : Ambient p := (s, map PadicInt.Coe.ringHom k)
  have hg_eq : base * diagonal p γ = g := by
    apply Prod.ext
    · change s * map (toReals p) γ = g.1
      exact inv_mul_cancel_right _ _
    · exact hγ
  have hbase : NoShortPairedVector p δ base :=
    (noShortPairedVector_mul_diagonal_iff p δ base γ).1 (hg_eq ▸ hg)
  obtain ⟨η, hη⟩ := hc s (noShortRealVector_of_integral_padic p δ m hmNorm s k hbase)
  let s' := s * map (Int.castRingHom ℝ) η
  let k' := k * map (Int.castRingHom ℤ_[p]) η
  let ηLoc := map (algebraMap ℤ (LocalizedIntegers p)) η
  have hreal : map (toReals p) ηLoc = map (Int.castRingHom ℝ) η := by
    ext i j
    exact toReals_of_int p (η i j)
  have hpadic : map (toPadics p) ηLoc = map PadicInt.Coe.ringHom (map (Int.castRingHom ℤ_[p]) η) := by
    ext i j
    exact toPadics_of_int p (η i j)
  have hrep : ((s', map PadicInt.Coe.ringHom k') : Ambient p) = base * diagonal p ηLoc := by
    apply Prod.ext
    · change s * map (Int.castRingHom ℝ) η = s * map (toReals p) ηLoc
      rw [hreal]
    · change map PadicInt.Coe.ringHom k' = map PadicInt.Coe.ringHom k * map (toPadics p) ηLoc
      rw [hpadic, ← map_mul]
  have hquot (ζ : SL(2, LocalizedIntegers p)) :
      QuotientGroup.mk (s := (diagonal p).range) base = QuotientGroup.mk (base * diagonal p ζ) := by
    exact QuotientGroup.eq.mpr ⟨ζ, (inv_mul_cancel_left _ _).symm⟩
  refine ⟨(s', k'), ⟨hη, Set.mem_univ _⟩, ?_⟩
  change QuotientGroup.mk ((s', map PadicInt.Coe.ringHom k') : Ambient p) = QuotientGroup.mk g
  rw [hrep, ← hg_eq, ← hquot ηLoc, ← hquot γ]

private theorem noShortRealVector_mul_int (δ : ℝ) (g : SL(2, ℝ)) (γ : SL(2, ℤ))
    (hg : NoShortRealVector δ g) : NoShortRealVector δ (g * map (Int.castRingHom ℝ) γ) := by
  intro z hz hsmall
  let w := γ.val *ᵥ z
  have hw : w ≠ 0 := by
    intro hw
    apply hz
    have h := congrArg (fun v => γ⁻¹.val *ᵥ v) hw
    dsimp only [w] at h
    rw [Matrix.mulVec_mulVec, ← show (γ⁻¹ * γ).val = γ⁻¹.val * γ.val from rfl, inv_mul_cancel,
      coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  apply hg w hw
  intro i
  have hmap : (fun j => (w j : ℝ)) = (map (Int.castRingHom ℝ) γ).val *ᵥ (fun j => (z j : ℝ)) := by
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) γ.val z j
  rw [hmap, Matrix.mulVec_mulVec]
  exact hsmall i

private theorem inverse_moebius_I (g : SL(2, ℝ)) :
    let a := g 0 0
    let b := g 0 1
    let c := g 1 0
    let d := g 1 1
    let u := g⁻¹ • UpperHalfPlane.I
    u.im = 1 / (a ^ 2 + c ^ 2) ∧ u.re = -(a * b + c * d) / (a ^ 2 + c ^ 2) := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.prop
  have hInv : g⁻¹.val = !![g 1 1, -(g 0 1); -(g 1 0), g 0 0] := by
    change Matrix.adjugate g.val = _
    rw [g.val.eta_fin_two, Matrix.adjugate_fin_two]
  have hu : ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
      ((g 1 1 : ℂ) * Complex.I - (g 0 1 : ℂ)) /
        (-(g 1 0 : ℂ) * Complex.I + (g 0 0 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((g⁻¹.val 0 0 : ℂ) * Complex.I + (g⁻¹.val 0 1 : ℂ)) /
        ((g⁻¹.val 1 0 : ℂ) * Complex.I + (g⁻¹.val 1 1 : ℂ)) = _
    rw [hInv]
    simp [sub_eq_add_neg]
  have him := congrArg Complex.im hu
  have hre := congrArg Complex.re hu
  simp only [Complex.div_im, Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
    mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at him hre
  dsimp only
  constructor
  · change ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ).im = _
    rw [him, ← sub_div]
    congr 1 <;> nlinarith
  · change ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ).re = _
    rw [hre]
    ring

/-- Real rank-two Mahler compactness, using the modular fundamental domain
to choose a uniformly bounded determinant-one basis. -/
theorem real_mahler_representatives : RealMahlerRepresentatives := by
  intro δ hδ
  let B : ℝ := 3 + 2 / δ ^ 2
  let D : Set (Matrix (Fin 2) (Fin 2) ℝ) := (Set.Icc (-B) B).matrix
  have hD : IsCompact D := isCompact_Icc.matrix
  let C := (fun g : SL(2, ℝ) => g.val) ⁻¹' D
  refine ⟨C, (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isCompact_preimage hD, ?_⟩
  intro g hshort
  obtain ⟨η, hη⟩ := ModularGroup.exists_smul_mem_fd (g⁻¹ • UpperHalfPlane.I)
  let e := map (Int.castRingHom ℝ) (n := Fin 2)
  let s := g * e η⁻¹
  let u := s⁻¹ • UpperHalfPlane.I
  have hu : u ∈ ModularGroup.fd := by
    change (g * e η⁻¹)⁻¹ • UpperHalfPlane.I ∈ ModularGroup.fd
    rw [mul_inv_rev, map_inv, inv_inv, mul_smul]
    have hact (z : UpperHalfPlane) : e η • z = η • z := by
      apply UpperHalfPlane.coe_injective
      rw [UpperHalfPlane.coe_specialLinearGroup_apply (e η), UpperHalfPlane.coe_specialLinearGroup_apply η]
      simp [e]
    rw [hact]
    exact hη
  let a := s 0 0
  let b := s 0 1
  let c := s 1 0
  let d := s 1 1
  let S := a ^ 2 + c ^ 2
  let T := b ^ 2 + d ^ 2
  let Q := a * b + c * d
  have hdet : a * d - b * c = 1 := by
    simpa only [a, b, c, d, Matrix.det_fin_two] using s.prop
  have him : u.im = 1 / S := (inverse_moebius_I s).1
  have hre : u.re = -Q / S := (inverse_moebius_I s).2
  have hFirst : δ ^ 2 ≤ S := by
    by_contra! hsmall
    have haa : |a| < δ := by
      have hqa : |a| ^ 2 < δ ^ 2 := by
        rw [sq_abs]
        exact (le_add_of_nonneg_right (sq_nonneg c)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num : (2 : ℕ) ≠ 0)).mp hqa
    have hcc : |c| < δ := by
      have hqc : |c| ^ 2 < δ ^ 2 := by
        rw [sq_abs]
        exact (le_add_of_nonneg_left (sq_nonneg a)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num : (2 : ℕ) ≠ 0)).mp hqc
    let w : Fin 2 → ℤ := Pi.single 0 1
    have hw : w ≠ 0 := by
      intro hw
      have h := congrFun hw 0
      simp [w] at h
    apply noShortRealVector_mul_int δ g η⁻¹ hshort w hw
    intro i
    have hwmap : (fun j => (w j : ℝ)) = Pi.single (0 : Fin 2) 1 := by
      funext j
      fin_cases j <;> simp [w]
    change ‖(s.val *ᵥ (fun j => (w j : ℝ))) i‖ < δ
    rw [hwmap, Matrix.mulVec_single_one, Real.norm_eq_abs]
    fin_cases i
    · exact haa
    · exact hcc
  have hSpos : 0 < S := (pow_pos hδ 2).trans_le hFirst
  have himlo : (1 / 2 : ℝ) ≤ u.im := by
    have huSq := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hu
    nlinarith [u.im_pos]
  rw [him, le_div_iff₀ hSpos] at himlo
  have hSle : S ≤ 2 := by linarith
  have hQ : |Q| ≤ 1 := by
    have h := hu.2
    rw [hre, abs_div, abs_neg, abs_of_pos hSpos, div_le_iff₀ hSpos] at h
    linarith
  have hQsq : Q ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg Q) hQ 2
    simpa using h
  have heq : S * T = Q ^ 2 + 1 := by
    calc
      S * T = Q ^ 2 + (a * d - b * c) ^ 2 := by dsimp only [S, T, Q]; ring
      _ = Q ^ 2 + 1 := by rw [hdet, one_pow]
  have hTnonneg : 0 ≤ T := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hT : T ≤ 2 / δ ^ 2 := by
    apply (le_div_iff₀ (pow_pos hδ 2)).mpr
    calc
      T * δ ^ 2 ≤ S * T := by simpa only [mul_comm T] using mul_le_mul_of_nonneg_right hFirst hTnonneg
      _ = Q ^ 2 + 1 := heq
      _ ≤ 2 := by linarith
  have hBound (x : ℝ) (hx : x ^ 2 ≤ 2 + 2 / δ ^ 2) : x ∈ Set.Icc (-B) B := by
    apply abs_le.mp
    have habs : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    dsimp only [B]
    linarith
  have hδ₂ : (0 : ℝ) ≤ 2 / δ ^ 2 := by positivity
  refine ⟨η⁻¹, ?_⟩
  change s.val ∈ D
  intro i j
  apply hBound
  fin_cases i <;> fin_cases j
  · change a ^ 2 ≤ _
    exact ((le_add_of_nonneg_right (sq_nonneg c)).trans hSle).trans (le_add_of_nonneg_right hδ₂)
  · change b ^ 2 ≤ _
    exact ((le_add_of_nonneg_right (sq_nonneg d)).trans hT).trans (le_add_of_nonneg_left (by norm_num))
  · change c ^ 2 ≤ _
    exact ((le_add_of_nonneg_left (sq_nonneg a)).trans hSle).trans (le_add_of_nonneg_right hδ₂)
  · change d ^ 2 ≤ _
    exact ((le_add_of_nonneg_left (sq_nonneg b)).trans hT).trans (le_add_of_nonneg_left (by norm_num))

/-- Unconditional compact-cover direction of Mahler's criterion for the paired lattice. -/
theorem paired_compact_cover (p : ℕ) [Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ g : Ambient p, NoShortPairedVector p δ g → QuotientGroup.mk g ∈ K :=
  paired_compact_cover_of_real_mahler real_mahler_representatives p δ hδ

private theorem toReals_fraction (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (m : ℕ) :
    toReals p (Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩) =
      (a : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hunit : (Int.castRingHom ℝ) (p : ℤ) * (p : ℝ)⁻¹ = 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using mul_inv_cancel₀ hp₀
  simpa only [toReals, Int.coe_castRingHom, inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℝ) (p : ℤ) a ((p : ℝ)⁻¹) hunit m

/-- Rational presentation of the coefficients in `ℤ[1/p]`. -/
def IsLocalizedInteger (p : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), x = (a : ℚ) / (p : ℚ) ^ d

private theorem localized_coordinates (p : ℕ) [hp : Fact p.Prime] (z : LocalizedIntegers p) :
    ∃ q : ℚ, IsLocalizedInteger p q ∧ (q : ℝ) = toReals p z ∧
      (q : ℚ_[p]) = toPadics p z ∧ (q = 0 → z = 0) := by
  obtain ⟨a, y, rfl⟩ :=
    IsLocalization.exists_mk'_eq (S := LocalizedIntegers p) (Submonoid.powers (p : ℤ)) z
  rcases y with ⟨y, m, hm⟩
  subst y
  refine ⟨(a : ℚ) / (p : ℚ) ^ m, ⟨a, m, rfl⟩, ?_, ?_, ?_⟩
  · rw [← Localization.mk_eq_mk'_apply, toReals_fraction]
    push_cast
    rfl
  · rw [← Localization.mk_eq_mk'_apply, toPadics_fraction]
    push_cast
    rfl
  · intro h
    have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have ha : (a : ℚ) = 0 := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hp₀)
    have ha₀ : a = 0 := by exact_mod_cast ha
    subst a
    simp

/-- The four short-vector conditions in the normalized cone coordinates. -/
def HasShortLocalizedVector (p : ℕ) (δ ξ : ℝ) : Prop :=
  ∃ (m : ℕ) (q b : ℚ) (r : ℝ), (q ≠ 0 ∨ b ≠ 0) ∧
    IsLocalizedInteger p q ∧ IsLocalizedInteger p b ∧ 1 ≤ r ∧
    |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧
    r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
    (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
    (padicNorm p b : ℝ) < δ

/-- The orbit matrix with paper parameters `n = -m` and `exp(t) = r * p^m`. -/
noncomputable def coneElement (p : ℕ) [hp : Fact p.Prime] (ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) : Ambient p := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpℝ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hpℝ)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hpℚ
  let u : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  exact (diag2 tScale⁻¹ (inv_ne_zero htScale) * u, diag2 padicScale⁻¹ (inv_ne_zero hPadicScale))

private theorem short_coordinates_of_cone_pair (p : ℕ) [hp : Fact p.Prime] (δ ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) (z : Fin 2 → LocalizedIntegers p) (hz : z ≠ 0)
    (hreal : ∀ i, ‖(pairedVector p (coneElement p ξ m r hr) z).1 i‖ < δ)
    (hpadic : ∀ i, ‖(pairedVector p (coneElement p ξ m r hr) z).2 i‖ < δ) :
    HasShortLocalizedVector p δ ξ := by
  let w : LocalizedIntegers p := (p : LocalizedIntegers p) ^ m
  obtain ⟨q, hqLoc, hqℝ, hqℚp, hqZero⟩ := localized_coordinates p (w * z 0)
  obtain ⟨b, hbLoc, hbℝ, hbℚp, hbZero⟩ := localized_coordinates p (-(w * z 1))
  simp only [w, map_mul, map_neg, map_pow, map_natCast] at hqℝ hqℚp hbℝ hbℚp
  have hwp : IsUnit w := by
    have hunit : IsUnit (p : LocalizedIntegers p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := LocalizedIntegers p) (p : ℤ)
    exact IsUnit.pow m hunit
  have hnonzero : q ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    obtain ⟨hq, hb⟩ := h
    have hz0 : z 0 = 0 := hwp.mul_left_cancel (by rw [hqZero hq, mul_zero])
    have hz1 : z 1 = 0 := hwp.mul_left_cancel (by
      rw [mul_zero]
      exact neg_eq_zero.mp (hbZero hb))
    apply hz
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpower : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hppos _
  have hpowerPadic : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hrealZero : (pairedVector p (coneElement p ξ m r hr) z).1 0 =
      (r * (p : ℝ) ^ m)⁻¹ * toReals p (z 0) := by
    dsimp only [pairedVector, coneElement]
    rw [coe_mul, ← Matrix.mulVec_mulVec, diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transvection_coe, Matrix.single]
  have hrealOne : (pairedVector p (coneElement p ξ m r hr) z).1 1 =
      (r * (p : ℝ) ^ m) * (ξ * toReals p (z 0) + toReals p (z 1)) := by
    dsimp only [pairedVector, coneElement]
    rw [coe_mul, ← Matrix.mulVec_mulVec, diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transvection_coe, Matrix.single]
  have hpadicZero : (pairedVector p (coneElement p ξ m r hr) z).2 0 =
      ((p : ℚ_[p]) ^ m)⁻¹ * toPadics p (z 0) := by
    dsimp only [pairedVector, coneElement]
    rw [diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpadicOne : (pairedVector p (coneElement p ξ m r hr) z).2 1 =
      (p : ℚ_[p]) ^ m * toPadics p (z 1) := by
    dsimp only [pairedVector, coneElement]
    rw [diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨m, q, b, r, hnonzero, hqLoc, hbLoc, hr, ?_, ?_, ?_, ?_⟩
  · have h := hreal 0
    rw [hrealZero, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (mul_pos hrpos hpower)] at h
    rw [hqℝ, abs_mul, abs_of_pos hpower, mul_comm 2 m, pow_mul]
    convert h using 1
    field_simp [hrpos.ne', hpower.ne']
  · have h := hreal 1
    rw [hrealOne] at h
    have heq : r * (p : ℝ) ^ m * (ξ * toReals p (z 0) + toReals p (z 1)) =
        r * ((q : ℝ) * ξ - (b : ℝ)) := by rw [hqℝ, hbℝ]; ring
    rwa [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hrpos] at h
  · have h := hpadic 0
    rw [hpadicZero] at h
    have heq : ((p : ℚ_[p]) ^ m)⁻¹ * toPadics p (z 0) =
        (q : ℚ_[p]) * (((p : ℚ_[p]) ^ m)⁻¹) ^ 2 := by
      rw [hqℚp]
      field_simp [hpowerPadic]
    rw [heq, norm_mul, norm_pow, norm_inv, norm_pow, Padic.eq_padicNorm, Padic.norm_p,
      ← inv_pow, inv_inv, ← pow_mul, mul_comm m 2, mul_comm] at h
    exact h
  · have h := hpadic 1
    rw [hpadicOne] at h
    have heq : (p : ℚ_[p]) ^ m * toPadics p (z 1) = -(b : ℚ_[p]) := by rw [hbℚp, neg_neg]
    rwa [heq, norm_neg, Padic.eq_padicNorm] at h

/-- Mahler compactness for the exact cone parameters and localized rational coordinates. -/
theorem cone_compact_cover (p : ℕ) [Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ¬ HasShortLocalizedVector p δ ξ →
        ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), QuotientGroup.mk (coneElement p ξ m r hr) ∈ K := by
  obtain ⟨K, hK, hcover⟩ := paired_compact_cover p δ hδ
  refine ⟨K, hK, fun ξ _ hξ m r hr => hcover _ ?_⟩
  rintro z hz ⟨hreal, hpadic⟩
  exact hξ (short_coordinates_of_cone_pair p δ ξ m r hr z hz hreal hpadic)

end BugeaudStrongApproximation

end

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3.H3 := by
  intro p hPrime δ hδ hδOne
  exact BugeaudStrongApproximation.cone_compact_cover p δ hδ

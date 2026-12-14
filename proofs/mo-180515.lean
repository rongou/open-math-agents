import OMAStatements.S_mo_180515
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Algebra.Order.Field.Rat

namespace OMA.P_mo_180515

universe u

open OMA.S_mo_180515

section DualMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma dualMatrix_ext {A₁ V₁ A₂ V₂ : Matrix (Fin n) (Fin n) R}
    (h : dualMatrix A₁ V₁ = dualMatrix A₂ V₂) : A₁ = A₂ ∧ V₁ = V₂ := by
  constructor <;> ext i j
  · have := congr_arg TrivSqZeroExt.fst (congr_fun (congr_fun h i) j)
    simpa [dualMatrix] using this
  · have := congr_arg TrivSqZeroExt.snd (congr_fun (congr_fun h i) j)
    simpa [dualMatrix] using this

private lemma dualMatrix_mul (A V B W : Matrix (Fin n) (Fin n) R) :
    dualMatrix A V * dualMatrix B W = dualMatrix (A * B) (A * W + V * B) := by
  ext i j
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, mul_comm]

private lemma dualMatrix_one_zero :
    dualMatrix (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j <;> by_cases h : i = j <;> simp [dualMatrix, Matrix.one_apply, h]

private lemma dualFst_dualMatrix (A V : Matrix (Fin n) (Fin n) R) :
    dualFst (dualMatrix A V) = A := by
  ext i j; simp [dualFst, dualMatrix]

private lemma dualSnd_dualMatrix (A V : Matrix (Fin n) (Fin n) R) :
    dualSnd (dualMatrix A V) = V := by
  ext i j; simp [dualSnd, dualMatrix]

private lemma dualMatrix_fst_snd (M : Matrix (Fin n) (Fin n) (DualNumber R)) :
    dualMatrix (dualFst M) (dualSnd M) = M := by
  ext i j <;> simp [dualMatrix, dualFst, dualSnd]

private lemma dual_inv1 (X : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix 1 (-X) = 1 := by
  rw [dualMatrix_mul]
  simp only [one_mul, mul_one, neg_add_cancel, dualMatrix_one_zero]

private lemma dual_inv2 (X : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 (-X) * dualMatrix 1 X = 1 := by
  rw [dualMatrix_mul]
  simp only [one_mul, mul_one, add_neg_cancel, dualMatrix_one_zero]

private lemma dual_add (X Y : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) := by
  rw [dualMatrix_mul]
  simp only [one_mul, mul_one]
  rw [add_comm Y X]

private lemma dual_act (X A : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A) := by
  rw [dualMatrix_mul]
  simp only [one_mul, mul_zero, zero_add]

end DualMatrix

private lemma part1 (k : Type u) [Field k] :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
      (X Y A : Matrix (Fin n) (Fin n) R),
      dualMatrix 1 X * dualMatrix 1 (-X) = 1 ∧
      dualMatrix 1 (-X) * dualMatrix 1 X = 1 ∧
      dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) ∧
      dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A) := by
  intro R _ _ _ n X Y A
  exact ⟨dual_inv1 X, dual_inv2 X, dual_add X Y, dual_act X A⟩

private lemma orbitTangentSet_iff {R : Type*} [CommRing R] {n : ℕ}
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A V : Matrix (Fin n) (Fin n) R) :
    V ∈ orbitTangentSet G_D A ↔ ∃ X ∈ lieTangentSet G_D, V = X * A := by
  constructor
  · rintro ⟨g, hg, hfst, hmul⟩
    have hg_eq : (g : Matrix (Fin n) (Fin n) (DualNumber R)) =
        dualMatrix 1 (dualSnd (g : Matrix (Fin n) (Fin n) (DualNumber R))) := by
      conv_lhs => rw [← dualMatrix_fst_snd (g : Matrix (Fin n) (Fin n) (DualNumber R)), hfst]
    refine ⟨dualSnd (g : Matrix (Fin n) (Fin n) (DualNumber R)), ⟨g, hg, hg_eq⟩, ?_⟩
    rw [hg_eq, dual_act] at hmul
    exact (dualMatrix_ext hmul).2.symm
  · rintro ⟨X, ⟨g, hg, hg_eq⟩, rfl⟩
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hg_eq, dualFst_dualMatrix]
    · rw [hg_eq, dual_act]

private lemma part2 (k : Type u) [Field k] :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
      (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
      (_hG : IsDualFunctorial k G_D) (A : Matrix (Fin n) (Fin n) R),
      ∃ (L T : Submodule k (Matrix (Fin n) (Fin n) R)),
        (L : Set (Matrix (Fin n) (Fin n) R)) = lieTangentSet G_D ∧
        (T : Set (Matrix (Fin n) (Fin n) R)) = orbitTangentSet G_D A ∧
        ∀ V : Matrix (Fin n) (Fin n) R, V ∈ T ↔ ∃ X ∈ L, V = X * A := by
  intro R _ _ _ n G_D hG A
  let L : Submodule k (Matrix (Fin n) (Fin n) R) :=
    { carrier := lieTangentSet G_D
      zero_mem' := ⟨1, G_D.one_mem, dualMatrix_one_zero.symm⟩
      add_mem' := by
        rintro X Y ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩
        refine ⟨g₁ * g₂, G_D.mul_mem hg₁ hg₂, ?_⟩
        rw [Units.val_mul, h1, h2, dual_add]
      smul_mem' := by
        rintro c X ⟨g, hg, h1⟩
        obtain ⟨h, hh, hh_eq⟩ := hG c g hg
        refine ⟨h, hh, ?_⟩
        rw [hh_eq, scaleDual, h1, dualFst_dualMatrix, dualSnd_dualMatrix] }
  let mulRightA : Matrix (Fin n) (Fin n) R →ₗ[k] Matrix (Fin n) (Fin n) R :=
    { toFun := fun X => X * A
      map_add' := fun X Y => add_mul X Y A
      map_smul' := fun c X => smul_mul_assoc c X A }
  let T : Submodule k (Matrix (Fin n) (Fin n) R) := L.map mulRightA
  refine ⟨L, T, rfl, ?_, ?_⟩
  · ext V
    simp only [SetLike.mem_coe, T, Submodule.mem_map, mulRightA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [orbitTangentSet_iff]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩
  · intro V
    simp only [T, Submodule.mem_map, mulRightA, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩

private lemma part3 (k : Type u) [Field k] :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
      (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
      (A V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet G_D A →
        ∀ p : ℕ,
          (∃ X ∈ lieTangentSet G_D, jetMatrix p V = jetMatrix p X * jetMatrix p A) ∧
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))).mapMatrix
            (jetMatrix (p + 1) V) = jetMatrix p V := by
  intro R _ _ _ n G_D A V hV p
  constructor
  · obtain ⟨X, hX, rfl⟩ := (orbitTangentSet_iff G_D A V).mp hV
    exact ⟨X, hX, map_mul (jetMatrix p) X A⟩
  · ext i j
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact RingHom.congr_fun
      (Ideal.Quotient.factor_comp_mk (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))) (V i j)

private lemma part4 (k : Type u) [Field k] :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ),
      0 < n →
        (flatMatrixKernel (R := R) n = {0} ↔
          ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0) := by
  intro R _ _ _ n hn
  constructor
  · intro hker r hr
    let V : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ => r
    have hV : V ∈ flatMatrixKernel (R := R) n := by
      intro p
      ext i j
      simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem, V, Matrix.of_apply]
      exact hr p
    rw [hker, Set.mem_singleton_iff] at hV
    exact congr_fun (congr_fun hV ⟨0, hn⟩) ⟨0, hn⟩
  · intro hr
    ext V
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hV
      ext i j
      apply hr
      intro p
      have := congr_fun (congr_fun (hV p) i) j
      simpa [jetMatrix, Ideal.Quotient.eq_zero_iff_mem] using this
    · rintro rfl p
      exact map_zero (jetMatrix p)

noncomputable def augF (k : Type u) [Field k] : Multiplicative NNRat →* k where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    by_cases ha : Multiplicative.toAdd a = 0 <;> by_cases hb : Multiplicative.toAdd b = 0 <;>
      simp [ha, hb]

noncomputable def augR (k : Type u) [Field k] : AddMonoidAlgebra k NNRat →+* k :=
  (AddMonoidAlgebra.lift k k NNRat (augF k)).toRingHom

lemma augR_single (k : Type u) [Field k] (q : NNRat) :
    augR k (AddMonoidAlgebra.single q 1) = if q = 0 then 1 else 0 := by
  simp [augR, AddMonoidAlgebra.lift_single, augF]

instance augP_prime (k : Type u) [Field k] : (RingHom.ker (augR k)).IsPrime :=
  RingHom.ker_isPrime _

abbrev Loc (k : Type u) [Field k] := Localization.AtPrime (RingHom.ker (augR k))

noncomputable def x1 (k : Type u) [Field k] : Loc k :=
  algebraMap (AddMonoidAlgebra k NNRat) (Loc k) (AddMonoidAlgebra.single 1 1)

lemma x1_ne (k : Type u) [Field k] : x1 k ≠ 0 := by
  intro h0
  rw [x1, IsLocalization.map_eq_zero_iff (RingHom.ker (augR k)).primeCompl] at h0
  obtain ⟨⟨s, hs⟩, hs0⟩ := h0
  rcases mul_eq_zero.mp hs0 with h | h
  · exact hs (by rw [show s = 0 from h]; exact Ideal.zero_mem _)
  · simp at h

lemma x1_mem (k : Type u) [Field k] (p : ℕ) :
    x1 k ∈ IsLocalRing.maximalIdeal (Loc k) ^ (p + 1) := by
  set q : NNRat := ((p + 1 : ℕ) : NNRat)⁻¹ with hq
  have hpne : ((p + 1 : ℕ) : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hq_ne : q ≠ 0 := inv_ne_zero hpne
  have hyq_mem : algebraMap (AddMonoidAlgebra k NNRat) (Loc k) (AddMonoidAlgebra.single q 1)
      ∈ IsLocalRing.maximalIdeal (Loc k) := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Loc k) (RingHom.ker (augR k))]
    rw [RingHom.mem_ker, augR_single, if_neg hq_ne]
  have hpow : ∀ m : ℕ, (AddMonoidAlgebra.single q (1 : k)) ^ m =
      AddMonoidAlgebra.single (m • q) 1 := by
    intro m
    induction m with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ m ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  have hyq_pow : (algebraMap (AddMonoidAlgebra k NNRat) (Loc k)
      (AddMonoidAlgebra.single q 1)) ^ (p + 1) = x1 k := by
    rw [← map_pow, hpow, x1, nsmul_eq_mul]
    congr 2
    rw [hq]
    exact mul_inv_cancel₀ hpne
  rw [← hyq_pow]
  exact Ideal.pow_mem_pow hyq_mem (p + 1)

private lemma part5 (k : Type u) [Field k] (n : ℕ) (hn : 0 < n) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
      (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
      (V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
      V ≠ 0 ∧
      V ∈ flatMatrixKernel (R := R) n ∧
      (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
      ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A := by
  have hx1_max : x1 k ∈ IsLocalRing.maximalIdeal (Loc k) := by simpa using x1_mem k 0
  have hu : IsUnit (1 + x1 k) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h1 : (1 : Loc k) ∈ IsLocalRing.maximalIdeal (Loc k) := by
      simpa using sub_mem hmem hx1_max
    exact (IsLocalRing.maximalIdeal.isMaximal (Loc k)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let i0 : Fin n := ⟨0, hn⟩
  let V : Matrix (Fin n) (Fin n) (Loc k) := Matrix.of fun _ _ => x1 k
  let g : (Matrix (Fin n) (Fin n) (Loc k))ˣ :=
    Units.map (Matrix.scalar (Fin n) : Loc k →+* Matrix (Fin n) (Fin n) (Loc k)).toMonoidHom
      hu.unit
  have hg_eq : (g : Matrix (Fin n) (Fin n) (Loc k)) = Matrix.scalar (Fin n) (1 + x1 k) := rfl
  have hVflat : ∀ p : ℕ, jetMatrix p V = 0 := by
    intro p
    ext i j
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, V, Matrix.of_apply]
    exact x1_mem k p
  refine ⟨Loc k, inferInstance, inferInstance, inferInstance, 1, g, V, ?_, ?_, hVflat, ?_, ?_⟩
  · refine ⟨⟨dualMatrix 1 V, dualMatrix 1 (-V), dual_inv1 V, dual_inv2 V⟩,
      Subgroup.mem_top _, ?_, ?_⟩
    · exact dualFst_dualMatrix 1 V
    · change dualMatrix 1 V * dualMatrix 1 0 = dualMatrix 1 V
      rw [dual_act, mul_one]
  · intro hV
    have := congr_fun (congr_fun hV i0) i0
    exact x1_ne k this
  · rw [hg_eq, mul_one]
    intro h
    have := congr_fun (congr_fun h i0) i0
    simp at this
    exact x1_ne k this
  · intro p
    rw [hg_eq, mul_one, map_one]
    ext i j
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr (x1_mem k p), add_zero]
    · exact map_zero _

end OMA.P_mo_180515

theorem OMA.solution : type_of% @OMA.S_mo_180515.main := by
  intro k _ _
  exact ⟨OMA.P_mo_180515.part1 k, OMA.P_mo_180515.part2 k, OMA.P_mo_180515.part3 k,
    OMA.P_mo_180515.part4 k, OMA.P_mo_180515.part5 k⟩

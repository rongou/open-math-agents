import OMAStatements.S_mo_439582
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_439582

open OMA.S_mo_439582

/-! ### Part 1: Explicit subgroup `(ℤ/3ℤ)^4` inside `spinGroup minkowskiQ91` -/

private noncomputable abbrev Q91 := minkowskiQ91
private abbrev Cl91 := CliffordAlgebra Q91
private noncomputable abbrev ι91 := CliffordAlgebra.ι Q91

private def eVec (k : Fin 10) : Fin 10 → ℝ := Pi.single k 1

private lemma Q91_apply (v : Fin 10 → ℝ) :
    Q91 v = ∑ i : Fin 10, (if i.val < 9 then (-1 : ℝ) else 1) * (v i * v i) := by
  simp [Q91, minkowskiQ91, QuadraticMap.weightedSumSquares_apply]

private lemma Q91_eVec_lt9 (k : Fin 10) (hk : k.val < 9) : Q91 (eVec k) = -1 := by
  rw [Q91_apply]
  rw [Finset.sum_eq_single k]
  · simp [eVec, hk]
  · intro i _ hik
    simp [eVec, Pi.single_eq_of_ne hik]
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

private lemma ι_eVec_sq (k : Fin 10) (hk : k.val < 9) : ι91 (eVec k) * ι91 (eVec k) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, Q91_eVec_lt9 k hk, map_neg, map_one]

private lemma ι_eVec_anticomm {j k : Fin 10} (hjk : j ≠ k) :
    ι91 (eVec j) * ι91 (eVec k) = -(ι91 (eVec k) * ι91 (eVec j)) := by
  have hQ : Q91 (eVec j + eVec k) = Q91 (eVec j) + Q91 (eVec k) := by
    simp only [Q91_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i = j
    · subst hij
      simp [eVec, Pi.single_eq_of_ne hjk]
    · by_cases hik : i = k
      · subst hik
        simp [eVec, Pi.single_eq_of_ne (Ne.symm hjk)]
      · simp [eVec, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
  have hsum : ι91 (eVec j) * ι91 (eVec k) + ι91 (eVec k) * ι91 (eVec j) = 0 := by
    have h1 := CliffordAlgebra.ι_sq_scalar Q91 (eVec j + eVec k)
    rw [map_add, mul_add, add_mul, add_mul, CliffordAlgebra.ι_sq_scalar,
      CliffordAlgebra.ι_sq_scalar, hQ, map_add] at h1
    have h2 : (algebraMap ℝ Cl91 (Q91 (eVec j)) + algebraMap ℝ Cl91 (Q91 (eVec k))) +
        (ι91 (eVec j) * ι91 (eVec k) + ι91 (eVec k) * ι91 (eVec j)) =
        (algebraMap ℝ Cl91 (Q91 (eVec j)) + algebraMap ℝ Cl91 (Q91 (eVec k))) + 0 := by
      calc
        (algebraMap ℝ Cl91 (Q91 (eVec j)) + algebraMap ℝ Cl91 (Q91 (eVec k))) +
            (ι91 (eVec j) * ι91 (eVec k) + ι91 (eVec k) * ι91 (eVec j))
            = (algebraMap ℝ Cl91 (Q91 (eVec j)) + ι91 (eVec k) * ι91 (eVec j)) +
              (ι91 (eVec j) * ι91 (eVec k) + algebraMap ℝ Cl91 (Q91 (eVec k))) := by abel
        _ = (algebraMap ℝ Cl91 (Q91 (eVec j)) + algebraMap ℝ Cl91 (Q91 (eVec k))) + 0 := by
              rw [h1, add_zero]
    exact add_left_cancel h2
  exact eq_neg_of_add_eq_zero_left hsum

private lemma mem_pinGroup_of_Q91_eq_neg_one (v : Fin 10 → ℝ) (hv : Q91 v = -1) :
    ι91 v ∈ pinGroup Q91 := by
  have hsq : ι91 v * ι91 v = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one]
  let u : Cl91ˣ :=
    { val := ι91 v
      inv := -ι91 v
      val_inv := by rw [mul_neg, hsq, neg_neg]
      inv_val := by rw [neg_mul, hsq, neg_neg] }
  rw [pinGroup.mem_iff]
  constructor
  · rw [Submonoid.mem_map]
    refine ⟨u, ?_, rfl⟩
    exact Subgroup.subset_closure ⟨v, rfl⟩
  · rw [Unitary.mem_iff, CliffordAlgebra.star_ι]
    exact ⟨by rw [neg_mul, hsq, neg_neg], by rw [mul_neg, hsq, neg_neg]⟩

private noncomputable def v1 (m : Fin 4) : Fin 10 → ℝ := eVec ⟨2 * m.val, by omega⟩

private noncomputable def v2 (m : Fin 4) : Fin 10 → ℝ :=
  (1 / 2 : ℝ) • eVec ⟨2 * m.val, by omega⟩ +
    (Real.sqrt 3 / 2 : ℝ) • eVec ⟨2 * m.val + 1, by omega⟩

private lemma Q91_v1 (m : Fin 4) : Q91 (v1 m) = -1 :=
  Q91_eVec_lt9 ⟨2 * m.val, by omega⟩ (by dsimp; omega)

private lemma Q91_v2 (m : Fin 4) : Q91 (v2 m) = -1 := by
  let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
  let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hlt0 : i0.val < 9 := by dsimp [i0]; omega
  have hlt1 : i1.val < 9 := by dsimp [i1]; omega
  rw [Q91_apply]
  have hsum : ∑ i : Fin 10, (if i.val < 9 then (-1 : ℝ) else 1) * (v2 m i * v2 m i) =
      (-1 : ℝ) * (v2 m i0 * v2 m i0) + (-1 : ℝ) * (v2 m i1 * v2 m i1) := by
    rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp [hlt0, hlt1]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hv0 : v2 m i = 0 := by
        simp [v2, eVec, i0, i1, Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]
      simp [hv0]
  rw [hsum]
  have hv20 : v2 m i0 = 1 / 2 := by
    simp [v2, eVec, i0]
  have hv21 : v2 m i1 = Real.sqrt 3 / 2 := by
    simp [v2, eVec, i1]
  rw [hv20, hv21]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private noncomputable def biv (m : Fin 4) : Cl91 :=
  ι91 (eVec ⟨2 * m.val, by omega⟩) * ι91 (eVec ⟨2 * m.val + 1, by omega⟩)

private noncomputable def uSpin (m : Fin 4) : spinGroup Q91 :=
  ⟨ι91 (v1 m) * ι91 (v2 m), by
    rw [spinGroup.mem_iff]
    refine ⟨Submonoid.mul_mem _ (mem_pinGroup_of_Q91_eq_neg_one (v1 m) (Q91_v1 m))
      (mem_pinGroup_of_Q91_eq_neg_one (v2 m) (Q91_v2 m)), ?_⟩
    exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q91 (v1 m) (v2 m)⟩

private lemma uSpin_val (m : Fin 4) :
    (uSpin m : Cl91) = algebraMap ℝ Cl91 (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) • biv m := by
  change ι91 (v1 m) * ι91 (v2 m) = _
  rw [v1, v2, map_add, map_smul, map_smul, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    ι_eVec_sq ⟨2 * m.val, by omega⟩ (by dsimp; omega)]
  rw [Algebra.smul_def, Algebra.smul_def, ← biv]
  simp only [mul_neg, mul_one, ← map_neg]
  congr 1
  congr 1
  ring

private lemma biv_sq (m : Fin 4) : biv m * biv m = -1 := by
  let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
  let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  change (ι91 (eVec i0) * ι91 (eVec i1)) * (ι91 (eVec i0) * ι91 (eVec i1)) = -1
  calc
    (ι91 (eVec i0) * ι91 (eVec i1)) * (ι91 (eVec i0) * ι91 (eVec i1))
        = ι91 (eVec i0) * (ι91 (eVec i1) * ι91 (eVec i0)) * ι91 (eVec i1) := by simp [mul_assoc]
    _ = ι91 (eVec i0) * (-(ι91 (eVec i0) * ι91 (eVec i1))) * ι91 (eVec i1) := by
        rw [ι_eVec_anticomm hne.symm]
    _ = -((ι91 (eVec i0) * ι91 (eVec i0)) * (ι91 (eVec i1) * ι91 (eVec i1))) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-1) * (-1)) := by
        rw [ι_eVec_sq i0 (by dsimp [i0]; omega), ι_eVec_sq i1 (by dsimp [i1]; omega)]
    _ = -1 := by simp

private lemma biv_comm_eVec {m : Fin 4} {k : Fin 10}
    (hk0 : k ≠ ⟨2 * m.val, by omega⟩) (hk1 : k ≠ ⟨2 * m.val + 1, by omega⟩) :
    biv m * ι91 (eVec k) = ι91 (eVec k) * biv m := by
  let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
  let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
  change ι91 (eVec i0) * ι91 (eVec i1) * ι91 (eVec k) =
    ι91 (eVec k) * (ι91 (eVec i0) * ι91 (eVec i1))
  calc
    ι91 (eVec i0) * ι91 (eVec i1) * ι91 (eVec k)
        = ι91 (eVec i0) * (ι91 (eVec i1) * ι91 (eVec k)) := by rw [mul_assoc]
    _ = ι91 (eVec i0) * (-(ι91 (eVec k) * ι91 (eVec i1))) := by
        rw [ι_eVec_anticomm hk1.symm]
    _ = -((ι91 (eVec i0) * ι91 (eVec k)) * ι91 (eVec i1)) := by simp [mul_assoc]
    _ = -((-(ι91 (eVec k) * ι91 (eVec i0))) * ι91 (eVec i1)) := by
        rw [ι_eVec_anticomm hk0.symm]
    _ = ι91 (eVec k) * (ι91 (eVec i0) * ι91 (eVec i1)) := by simp [mul_assoc]

private lemma biv_comm (m k : Fin 4) : biv m * biv k = biv k * biv m := by
  by_cases hmk : m = k
  · subst hmk; rfl
  · have h0 : (⟨2 * k.val, by omega⟩ : Fin 10) ≠ ⟨2 * m.val, by omega⟩ := by
      intro h; apply hmk; ext; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : (⟨2 * k.val, by omega⟩ : Fin 10) ≠ ⟨2 * m.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨2 * k.val + 1, by omega⟩ : Fin 10) ≠ ⟨2 * m.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨2 * k.val + 1, by omega⟩ : Fin 10) ≠ ⟨2 * m.val + 1, by omega⟩ := by
      intro h; apply hmk; ext; have := congrArg Fin.val h; dsimp at this; omega
    unfold biv
    calc
      biv m * (ι91 (eVec ⟨2 * k.val, by omega⟩) * ι91 (eVec ⟨2 * k.val + 1, by omega⟩))
          = (biv m * ι91 (eVec ⟨2 * k.val, by omega⟩)) * ι91 (eVec ⟨2 * k.val + 1, by omega⟩) := by
            rw [← mul_assoc]
      _ = (ι91 (eVec ⟨2 * k.val, by omega⟩) * biv m) * ι91 (eVec ⟨2 * k.val + 1, by omega⟩) := by
            rw [biv_comm_eVec h0 h1]
      _ = ι91 (eVec ⟨2 * k.val, by omega⟩) * (biv m * ι91 (eVec ⟨2 * k.val + 1, by omega⟩)) := by
            rw [mul_assoc]
      _ = ι91 (eVec ⟨2 * k.val, by omega⟩) * (ι91 (eVec ⟨2 * k.val + 1, by omega⟩) * biv m) := by
            rw [biv_comm_eVec h2 h3]
      _ = (ι91 (eVec ⟨2 * k.val, by omega⟩) * ι91 (eVec ⟨2 * k.val + 1, by omega⟩)) * biv m := by
            rw [← mul_assoc]

private lemma uSpin_comm (m k : Fin 4) : uSpin m * uSpin k = uSpin k * uSpin m := by
  apply Subtype.ext
  change (uSpin m : Cl91) * (uSpin k : Cl91) = (uSpin k : Cl91) * (uSpin m : Cl91)
  rw [uSpin_val m, uSpin_val k]
  simp only [Algebra.smul_def, mul_add, add_mul, mul_assoc]
  have h1 : biv m * (algebraMap ℝ Cl91 (-1 / 2 : ℝ)) =
      algebraMap ℝ Cl91 (-1 / 2 : ℝ) * biv m := (Algebra.commutes (-1 / 2 : ℝ) (biv m)).symm
  have h2 : biv k * (algebraMap ℝ Cl91 (-1 / 2 : ℝ)) =
      algebraMap ℝ Cl91 (-1 / 2 : ℝ) * biv k := (Algebra.commutes (-1 / 2 : ℝ) (biv k)).symm
  have h3 : biv m * (algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * biv k) =
      algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * (biv m * biv k) := by
    rw [← mul_assoc, ← Algebra.commutes (Real.sqrt 3 / 2 : ℝ) (biv m), mul_assoc]
  have h4 : biv k * (algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * biv m) =
      algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * (biv m * biv k) := by
    rw [← mul_assoc, ← Algebra.commutes (Real.sqrt 3 / 2 : ℝ) (biv k), mul_assoc, biv_comm k m]
  have h5 : ∀ x : Cl91,
      algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * (algebraMap ℝ Cl91 (-1 / 2 : ℝ) * x) =
      algebraMap ℝ Cl91 (-1 / 2 : ℝ) * (algebraMap ℝ Cl91 (Real.sqrt 3 / 2 : ℝ) * x) := by
    intro x
    rw [← mul_assoc, ← map_mul, mul_comm (Real.sqrt 3 / 2 : ℝ), map_mul, mul_assoc]
  rw [h1, h2, h3, h4, h5 (biv m), h5 (biv k)]
  abel

private lemma lin_biv_mul (m : Fin 4) (a₁ b₁ a₂ b₂ : ℝ) :
    (algebraMap ℝ Cl91 a₁ + b₁ • biv m) * (algebraMap ℝ Cl91 a₂ + b₂ • biv m) =
      algebraMap ℝ Cl91 (a₁ * a₂ - b₁ * b₂) + (a₁ * b₂ + b₁ * a₂) • biv m := by
  simp only [Algebra.smul_def]
  have ht1 : algebraMap ℝ Cl91 b₁ * biv m * algebraMap ℝ Cl91 a₂ =
      algebraMap ℝ Cl91 (b₁ * a₂) * biv m := by
    rw [mul_assoc, ← Algebra.commutes a₂ (biv m), ← mul_assoc, ← map_mul]
  have ht2 : algebraMap ℝ Cl91 b₁ * biv m * (algebraMap ℝ Cl91 b₂ * biv m) =
      -algebraMap ℝ Cl91 (b₁ * b₂) := by
    rw [mul_assoc, ← mul_assoc (biv m), ← Algebra.commutes b₂ (biv m), mul_assoc (algebraMap ℝ Cl91 b₂),
      biv_sq m, mul_neg, mul_one, mul_neg, ← map_mul]
  rw [add_mul, mul_add, mul_add, ht1, ht2, ← map_mul, ← mul_assoc, ← map_mul,
    map_sub, map_add, add_mul]
  abel

private lemma uSpin_sq_val (m : Fin 4) :
    ((uSpin m ^ 2 : spinGroup Q91) : Cl91) =
      algebraMap ℝ Cl91 (-1 / 2 : ℝ) + (-(Real.sqrt 3 / 2) : ℝ) • biv m := by
  have hpow : ((uSpin m ^ 2 : spinGroup Q91) : Cl91) = (uSpin m : Cl91) * (uSpin m : Cl91) := by
    rw [sq]; rfl
  rw [hpow, uSpin_val m, lin_biv_mul]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  congr 1
  · congr 1; nlinarith
  · congr 1; ring

private lemma uSpin_cube (m : Fin 4) : uSpin m ^ 3 = 1 := by
  apply Subtype.ext
  have hpow : ((uSpin m ^ 3 : spinGroup Q91) : Cl91) =
      ((uSpin m ^ 2 : spinGroup Q91) : Cl91) * (uSpin m : Cl91) := by
    rw [pow_succ]; rfl
  rw [hpow, uSpin_sq_val m, uSpin_val m, lin_biv_mul]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (-1 / 2 : ℝ) * (-1 / 2) - -(Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 := by nlinarith
  have h0 : (-1 / 2 : ℝ) * (Real.sqrt 3 / 2) + -(Real.sqrt 3 / 2) * (-1 / 2) = 0 := by ring
  rw [h1, h0, map_one, zero_smul, add_zero]
  rfl

private abbrev G3 := Fin 4 → Multiplicative (ZMod 3)

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  match a with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

private lemma uSpin_pow_zmod3 (m : Fin 4) (a b : ZMod 3) :
    uSpin m ^ (a + b).val = uSpin m ^ a.val * uSpin m ^ b.val := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · change uSpin m ^ 2 = uSpin m ^ 1 * uSpin m ^ 1
    rw [← pow_add]
  · change uSpin m ^ 0 = uSpin m ^ 1 * uSpin m ^ 2
    rw [← pow_add, pow_zero, uSpin_cube m]
  · simp
  · change uSpin m ^ 0 = uSpin m ^ 2 * uSpin m ^ 1
    rw [← pow_add, pow_zero, uSpin_cube m]
  · change uSpin m ^ 1 = uSpin m ^ 2 * uSpin m ^ 2
    rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, uSpin_cube m, one_mul]

private noncomputable def ψSpin : G3 →* spinGroup Q91 where
  toFun g :=
    uSpin 0 ^ (g 0).toAdd.val * uSpin 1 ^ (g 1).toAdd.val *
    uSpin 2 ^ (g 2).toAdd.val * uSpin 3 ^ (g 3).toAdd.val
  map_one' := by simp
  map_mul' g h := by
    have hc : ∀ (i j : Fin 4) (a b : ℕ), uSpin i ^ a * uSpin j ^ b = uSpin j ^ b * uSpin i ^ a :=
      fun i j a b => (Commute.pow_right (Commute.pow_left (uSpin_comm i j) a) b).eq
    simp only [Pi.mul_apply, toAdd_mul, uSpin_pow_zmod3]
    calc
      (uSpin 0 ^ (g 0).toAdd.val * uSpin 0 ^ (h 0).toAdd.val) *
        (uSpin 1 ^ (g 1).toAdd.val * uSpin 1 ^ (h 1).toAdd.val) *
        (uSpin 2 ^ (g 2).toAdd.val * uSpin 2 ^ (h 2).toAdd.val) *
        (uSpin 3 ^ (g 3).toAdd.val * uSpin 3 ^ (h 3).toAdd.val)
          = uSpin 0 ^ (g 0).toAdd.val * uSpin 1 ^ (g 1).toAdd.val *
            uSpin 2 ^ (g 2).toAdd.val * uSpin 3 ^ (g 3).toAdd.val *
            (uSpin 0 ^ (h 0).toAdd.val * uSpin 1 ^ (h 1).toAdd.val *
            uSpin 2 ^ (h 2).toAdd.val * uSpin 3 ^ (h 3).toAdd.val) := by
        have hswap : ∀ (i j : Fin 4) (a b : ℕ) (x : spinGroup Q91),
            uSpin i ^ a * (uSpin j ^ b * x) = uSpin j ^ b * (uSpin i ^ a * x) :=
          fun i j a b x => by rw [← mul_assoc, hc i j a b, mul_assoc]
        simp only [mul_assoc]
        rw [hswap 2 3, hswap 1 2, hswap 1 3, hswap 0 1, hswap 0 2, hswap 0 3]

private lemma ι91_injective : Function.Injective ι91 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  intro v w h
  have h1 : CliffordAlgebra.equivExterior Q91 (ι91 v) =
      CliffordAlgebra.equivExterior Q91 (ι91 w) := congrArg _ h
  have h2 : ExteriorAlgebra.ι ℝ v = ExteriorAlgebra.ι ℝ w := by
    simpa [CliffordAlgebra.equivExterior, CliffordAlgebra.changeForm_ι] using h1
  exact ExteriorAlgebra.ι_leftInverse.injective h2

private lemma uSpin_conj_eVec_ne {m k : Fin 4} (hmk : m ≠ k) :
    (uSpin m : Cl91) * ι91 (eVec ⟨2 * k.val, by omega⟩) * (((uSpin m)⁻¹ : spinGroup Q91) : Cl91) =
      ι91 (eVec ⟨2 * k.val, by omega⟩) := by
  have h0 : (⟨2 * k.val, by omega⟩ : Fin 10) ≠ ⟨2 * m.val, by omega⟩ := by
    intro h; apply hmk; ext; have := congrArg Fin.val h; dsimp at this; omega
  have h1 : (⟨2 * k.val, by omega⟩ : Fin 10) ≠ ⟨2 * m.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcomm : (uSpin m : Cl91) * ι91 (eVec ⟨2 * k.val, by omega⟩) =
      ι91 (eVec ⟨2 * k.val, by omega⟩) * (uSpin m : Cl91) := by
    rw [uSpin_val m]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.commutes, biv_comm_eVec h0 h1]
  rw [hcomm, mul_assoc]
  have hmul : (uSpin m : Cl91) * (((uSpin m)⁻¹ : spinGroup Q91) : Cl91) = 1 := by
    rw [← spinGroup.star_eq_inv, spinGroup.coe_mul_star_self]
  rw [hmul, mul_one]

private lemma uSpin_pow_conj_eVec_ne {m k : Fin 4} (hmk : m ≠ k) (r : ℕ) :
    ((uSpin m ^ r : spinGroup Q91) : Cl91) * ι91 (eVec ⟨2 * k.val, by omega⟩) *
      (((uSpin m ^ r)⁻¹ : spinGroup Q91) : Cl91) = ι91 (eVec ⟨2 * k.val, by omega⟩) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ((uSpin m ^ (r + 1) : spinGroup Q91) : Cl91) =
        ((uSpin m ^ r : spinGroup Q91) : Cl91) * (uSpin m : Cl91) := by
      rw [pow_succ]; rfl
    have h2 : (((uSpin m ^ (r + 1))⁻¹ : spinGroup Q91) : Cl91) =
        (((uSpin m)⁻¹ : spinGroup Q91) : Cl91) * (((uSpin m ^ r)⁻¹ : spinGroup Q91) : Cl91) := by
      rw [pow_succ, mul_inv_rev]; rfl
    rw [h1, h2]
    calc
      ((uSpin m ^ r : spinGroup Q91) : Cl91) * (uSpin m : Cl91) *
        ι91 (eVec ⟨2 * k.val, by omega⟩) *
        ((((uSpin m)⁻¹ : spinGroup Q91) : Cl91) * (((uSpin m ^ r)⁻¹ : spinGroup Q91) : Cl91))
          = ((uSpin m ^ r : spinGroup Q91) : Cl91) *
            ((uSpin m : Cl91) * ι91 (eVec ⟨2 * k.val, by omega⟩) * (((uSpin m)⁻¹ : spinGroup Q91) : Cl91)) *
            (((uSpin m ^ r)⁻¹ : spinGroup Q91) : Cl91) := by simp [mul_assoc]
      _ = ((uSpin m ^ r : spinGroup Q91) : Cl91) * ι91 (eVec ⟨2 * k.val, by omega⟩) *
            (((uSpin m ^ r)⁻¹ : spinGroup Q91) : Cl91) := by rw [uSpin_conj_eVec_ne hmk]
      _ = ι91 (eVec ⟨2 * k.val, by omega⟩) := ih

private lemma biv_mul_eVec_same (m : Fin 4) :
    biv m * ι91 (eVec ⟨2 * m.val, by omega⟩) = ι91 (eVec ⟨2 * m.val + 1, by omega⟩) := by
  let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
  let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  change (ι91 (eVec i0) * ι91 (eVec i1)) * ι91 (eVec i0) = ι91 (eVec i1)
  rw [mul_assoc, ι_eVec_anticomm hne.symm, mul_neg, ← mul_assoc,
    ι_eVec_sq i0 (by dsimp [i0]; omega), neg_mul, one_mul, neg_neg]

private lemma eVec_mul_biv_same (m : Fin 4) :
    ι91 (eVec ⟨2 * m.val, by omega⟩) * biv m = -ι91 (eVec ⟨2 * m.val + 1, by omega⟩) := by
  let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
  let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
  change ι91 (eVec i0) * (ι91 (eVec i0) * ι91 (eVec i1)) = -ι91 (eVec i1)
  rw [← mul_assoc, ι_eVec_sq i0 (by dsimp [i0]; omega), neg_mul, one_mul]

private lemma uSpin_inv_eq_sq (m : Fin 4) : (uSpin m)⁻¹ = uSpin m ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', uSpin_cube m]

private lemma eVec_mul_uSpin_inv (m : Fin 4) :
    ι91 (eVec ⟨2 * m.val, by omega⟩) * (((uSpin m)⁻¹ : spinGroup Q91) : Cl91) =
      (uSpin m : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) := by
  rw [uSpin_inv_eq_sq m, uSpin_sq_val m, uSpin_val m]
  simp only [mul_add, add_mul, neg_smul, mul_neg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.commutes, eVec_mul_biv_same m, biv_mul_eVec_same m, smul_neg, neg_neg]

private lemma uSpin_conj_eVec_same (m : Fin 4) :
    (uSpin m : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) * (((uSpin m)⁻¹ : spinGroup Q91) : Cl91) =
      ι91 ((-1 / 2 : ℝ) • eVec ⟨2 * m.val, by omega⟩ +
        (-(Real.sqrt 3 / 2) : ℝ) • eVec ⟨2 * m.val + 1, by omega⟩) := by
  rw [mul_assoc, eVec_mul_uSpin_inv m, ← mul_assoc]
  have hsq : (uSpin m : Cl91) * (uSpin m : Cl91) = ((uSpin m ^ 2 : spinGroup Q91) : Cl91) := by
    rw [sq]; rfl
  rw [hsq, uSpin_sq_val m, add_mul, Algebra.smul_mul_assoc, biv_mul_eVec_same m,
    ← Algebra.smul_def, map_add, map_smul, map_smul]

private lemma uSpin_sq_conj_eVec_same (m : Fin 4) :
    ((uSpin m ^ 2 : spinGroup Q91) : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) *
      (((uSpin m ^ 2)⁻¹ : spinGroup Q91) : Cl91) =
      ι91 ((-1 / 2 : ℝ) • eVec ⟨2 * m.val, by omega⟩ +
        (Real.sqrt 3 / 2 : ℝ) • eVec ⟨2 * m.val + 1, by omega⟩) := by
  have hinv : (uSpin m ^ 2)⁻¹ = uSpin m := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ, uSpin_cube m]
  rw [hinv]
  have hmul : ι91 (eVec ⟨2 * m.val, by omega⟩) * (uSpin m : Cl91) =
      ((uSpin m ^ 2 : spinGroup Q91) : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) := by
    rw [uSpin_val m, uSpin_sq_val m]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.commutes, eVec_mul_biv_same m, biv_mul_eVec_same m, neg_smul, smul_neg, neg_mul]
  rw [mul_assoc, hmul, ← mul_assoc]
  have h4 : ((uSpin m ^ 2 : spinGroup Q91) : Cl91) * ((uSpin m ^ 2 : spinGroup Q91) : Cl91) =
      (uSpin m : Cl91) := by
    have : (uSpin m ^ 2 : spinGroup Q91) * (uSpin m ^ 2 : spinGroup Q91) = uSpin m := by
      rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, uSpin_cube m, one_mul, pow_one]
    exact congrArg Subtype.val this
  rw [h4, uSpin_val m, add_mul, Algebra.smul_mul_assoc, biv_mul_eVec_same m,
    ← Algebra.smul_def, map_add, map_smul, map_smul]

private lemma ψSpin_conj_eVec (g : G3) (m : Fin 4) :
    (ψSpin g : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) * (((ψSpin g)⁻¹ : spinGroup Q91) : Cl91) =
      ((uSpin m ^ (g m).toAdd.val : spinGroup Q91) : Cl91) * ι91 (eVec ⟨2 * m.val, by omega⟩) *
        (((uSpin m ^ (g m).toAdd.val)⁻¹ : spinGroup Q91) : Cl91) := by
  let a : Fin 4 → spinGroup Q91 := fun k => uSpin k ^ (g k).toAdd.val
  have hψ : ψSpin g = a 0 * a 1 * a 2 * a 3 := rfl
  have hstep : ∀ (x y : spinGroup Q91) (v : Cl91),
      ((x * y : spinGroup Q91) : Cl91) * v * (((x * y)⁻¹ : spinGroup Q91) : Cl91) =
        (x : Cl91) * ((y : Cl91) * v * ((y⁻¹ : spinGroup Q91) : Cl91)) *
          ((x⁻¹ : spinGroup Q91) : Cl91) := by
    intro x y v
    have h1 : ((x * y : spinGroup Q91) : Cl91) = (x : Cl91) * (y : Cl91) := rfl
    have h2 : (((x * y)⁻¹ : spinGroup Q91) : Cl91) = ((y⁻¹ : spinGroup Q91) : Cl91) *
        ((x⁻¹ : spinGroup Q91) : Cl91) := by rw [mul_inv_rev]; rfl
    rw [h1, h2]
    simp only [mul_assoc]
  have hc : ∀ i j : Fin 4, a i * a j = a j * a i := fun i j =>
    (Commute.pow_right (Commute.pow_left (uSpin_comm i j) _) _).eq
  fin_cases m
  · rw [hψ, hstep, hstep, hstep]
    change (a 0 : Cl91) * ((a 1 : Cl91) * ((a 2 : Cl91) *
      ((a 3 : Cl91) * ι91 (eVec ⟨2 * (0 : Fin 4).val, by omega⟩) * (((a 3)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 2)⁻¹ : spinGroup Q91) : Cl91)) * (((a 1)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 0)⁻¹ : spinGroup Q91) : Cl91) =
      (a 0 : Cl91) * ι91 (eVec ⟨2 * (0 : Fin 4).val, by omega⟩) * (((a 0)⁻¹ : spinGroup Q91) : Cl91)
    rw [uSpin_pow_conj_eVec_ne (by decide : (3 : Fin 4) ≠ 0),
      uSpin_pow_conj_eVec_ne (by decide : (2 : Fin 4) ≠ 0),
      uSpin_pow_conj_eVec_ne (by decide : (1 : Fin 4) ≠ 0)]
  · have hψ1 : ψSpin g = a 1 * a 0 * a 2 * a 3 := by
      rw [hψ, hc 0 1]
    rw [hψ1, hstep, hstep, hstep]
    change (a 1 : Cl91) * ((a 0 : Cl91) * ((a 2 : Cl91) *
      ((a 3 : Cl91) * ι91 (eVec ⟨2 * (1 : Fin 4).val, by omega⟩) * (((a 3)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 2)⁻¹ : spinGroup Q91) : Cl91)) * (((a 0)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 1)⁻¹ : spinGroup Q91) : Cl91) =
      (a 1 : Cl91) * ι91 (eVec ⟨2 * (1 : Fin 4).val, by omega⟩) * (((a 1)⁻¹ : spinGroup Q91) : Cl91)
    rw [uSpin_pow_conj_eVec_ne (by decide : (3 : Fin 4) ≠ 1),
      uSpin_pow_conj_eVec_ne (by decide : (2 : Fin 4) ≠ 1),
      uSpin_pow_conj_eVec_ne (by decide : (0 : Fin 4) ≠ 1)]
  · have hψ2 : ψSpin g = a 2 * a 0 * a 1 * a 3 := by
      rw [hψ, mul_assoc (a 0), hc 1 2, ← mul_assoc (a 0), hc 0 2]
    rw [hψ2, hstep, hstep, hstep]
    change (a 2 : Cl91) * ((a 0 : Cl91) * ((a 1 : Cl91) *
      ((a 3 : Cl91) * ι91 (eVec ⟨2 * (2 : Fin 4).val, by omega⟩) * (((a 3)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 1)⁻¹ : spinGroup Q91) : Cl91)) * (((a 0)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 2)⁻¹ : spinGroup Q91) : Cl91) =
      (a 2 : Cl91) * ι91 (eVec ⟨2 * (2 : Fin 4).val, by omega⟩) * (((a 2)⁻¹ : spinGroup Q91) : Cl91)
    rw [uSpin_pow_conj_eVec_ne (by decide : (3 : Fin 4) ≠ 2),
      uSpin_pow_conj_eVec_ne (by decide : (1 : Fin 4) ≠ 2),
      uSpin_pow_conj_eVec_ne (by decide : (0 : Fin 4) ≠ 2)]
  · have hψ3 : ψSpin g = a 3 * a 0 * a 1 * a 2 := by
      rw [hψ, mul_assoc (a 0 * a 1), hc 2 3, ← mul_assoc (a 0 * a 1),
        mul_assoc (a 0), hc 1 3, ← mul_assoc (a 0), hc 0 3]
    rw [hψ3, hstep, hstep, hstep]
    change (a 3 : Cl91) * ((a 0 : Cl91) * ((a 1 : Cl91) *
      ((a 2 : Cl91) * ι91 (eVec ⟨2 * (3 : Fin 4).val, by omega⟩) * (((a 2)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 1)⁻¹ : spinGroup Q91) : Cl91)) * (((a 0)⁻¹ : spinGroup Q91) : Cl91)) *
      (((a 3)⁻¹ : spinGroup Q91) : Cl91) =
      (a 3 : Cl91) * ι91 (eVec ⟨2 * (3 : Fin 4).val, by omega⟩) * (((a 3)⁻¹ : spinGroup Q91) : Cl91)
    rw [uSpin_pow_conj_eVec_ne (by decide : (2 : Fin 4) ≠ 3),
      uSpin_pow_conj_eVec_ne (by decide : (1 : Fin 4) ≠ 3),
      uSpin_pow_conj_eVec_ne (by decide : (0 : Fin 4) ≠ 3)]

private lemma ψSpin_injective : Function.Injective ψSpin := by
  rw [injective_iff_map_eq_one]
  intro g hg
  funext m
  apply Multiplicative.toAdd.injective
  simp only [Pi.one_apply, toAdd_one]
  have hconj : ((uSpin m ^ (g m).toAdd.val : spinGroup Q91) : Cl91) *
      ι91 (eVec ⟨2 * m.val, by omega⟩) *
      (((uSpin m ^ (g m).toAdd.val)⁻¹ : spinGroup Q91) : Cl91) =
      ι91 (eVec ⟨2 * m.val, by omega⟩) := by
    rw [← ψSpin_conj_eVec g m, hg]
    simp
  have hne_of_eq : ∀ s : ℝ,
      ι91 ((-1 / 2 : ℝ) • eVec ⟨2 * m.val, by omega⟩ +
        s • eVec ⟨2 * m.val + 1, by omega⟩) = ι91 (eVec ⟨2 * m.val, by omega⟩) → False := by
    intro s hs
    have hvec := ι91_injective hs
    have heval := congrFun hvec ⟨2 * m.val, by omega⟩
    simp [eVec] at heval
    norm_num at heval
  generalize hr : (g m).toAdd = r at hconj ⊢
  rcases zmod3_cases r with rfl | rfl | rfl
  · rfl
  · rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, uSpin_conj_eVec_same m] at hconj
    exact False.elim (hne_of_eq _ hconj)
  · rw [show (2 : ZMod 3).val = 2 from rfl, uSpin_sq_conj_eVec_same m] at hconj
    exact False.elim (hne_of_eq _ hconj)

/-! ### Part 2: No injective homomorphism `G3 →* SL2H` exists -/

private noncomputable def ωC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma ωC_sq : ωC ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp [sq, ωC]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [sq, ωC]; ring

private lemma ωC_cube : ωC ^ 3 = 1 := by
  rw [pow_succ, ωC_sq]
  apply Complex.ext
  · simp [ωC]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [ωC]; ring

private lemma ωC_pow_eq_one_iff (r : ZMod 3) : ωC ^ r.val = 1 ↔ r = 0 := by
  rcases zmod3_cases r with rfl | rfl | rfl
  · simp
  · constructor
    · intro h
      have hre := congrArg Complex.re h
      rw [show (1 : ZMod 3).val = 1 from rfl, pow_one] at hre
      simp [ωC] at hre
      norm_num at hre
    · intro h; exact absurd h (by decide)
  · constructor
    · intro h
      have hre := congrArg Complex.re h
      rw [show (2 : ZMod 3).val = 2 from rfl, ωC_sq] at hre
      simp at hre
      norm_num at hre
    · intro h; exact absurd h (by decide)

private lemma ωC_pow_add (a b : ZMod 3) : ωC ^ (a + b).val = ωC ^ a.val * ωC ^ b.val := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · change ωC ^ 2 = ωC ^ 1 * ωC ^ 1
    rw [← pow_add]
  · change ωC ^ 0 = ωC ^ 1 * ωC ^ 2
    rw [← pow_add, pow_zero, ωC_cube]
  · simp
  · change ωC ^ 0 = ωC ^ 2 * ωC ^ 1
    rw [← pow_add, pow_zero, ωC_cube]
  · change ωC ^ 1 = ωC ^ 2 * ωC ^ 2
    rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, ωC_cube, one_mul]

private lemma sum_ωC_pow (a : ZMod 3) :
    (∑ x : ZMod 3, ωC ^ (a * x).val) = if a = 0 then (3 : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp
  · rw [if_neg (by decide : (1 : ZMod 3) ≠ 0), huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change ωC ^ 0 + (ωC ^ 1 + ωC ^ 2) = 0
    rw [pow_zero, pow_one, ωC_sq]
    apply Complex.ext <;> simp [ωC]
  · rw [if_neg (by decide : (2 : ZMod 3) ≠ 0), huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change ωC ^ 0 + (ωC ^ 2 + ωC ^ 1) = 0
    rw [pow_zero, pow_one, ωC_sq]
    apply Complex.ext <;> simp [ωC]

private def dotG3 (c : Fin 4 → ZMod 3) (g : G3) : ZMod 3 :=
  ∑ m : Fin 4, c m * (g m).toAdd

private lemma dotG3_add_left (c₁ c₂ : Fin 4 → ZMod 3) (g : G3) :
    dotG3 (c₁ + c₂) g = dotG3 c₁ g + dotG3 c₂ g := by
  simp [dotG3, add_mul, Finset.sum_add_distrib]

private lemma dotG3_mul_right (c : Fin 4 → ZMod 3) (g h : G3) :
    dotG3 c (g * h) = dotG3 c g + dotG3 c h := by
  simp [dotG3, mul_add, Finset.sum_add_distrib]

private lemma sum_ωC_dot_right (c : Fin 4 → ZMod 3) :
    (∑ g : G3, ωC ^ (dotG3 c g).val) = if c = 0 then (81 : ℂ) else 0 := by
  have hprod : (∑ g : G3, ωC ^ (dotG3 c g).val) =
      ∏ m : Fin 4, ∑ x : ZMod 3, ωC ^ (c m * x).val := by
    have h1 : ∀ g : G3, ωC ^ (dotG3 c g).val = ∏ m : Fin 4, ωC ^ (c m * (g m).toAdd).val := by
      intro g
      simp only [dotG3, Fin.sum_univ_four, Fin.prod_univ_four, ωC_pow_add]
    simp_rw [h1]
    rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ => Multiplicative.toAdd)
      (fun g : G3 => ∏ m : Fin 4, ωC ^ (c m * (g m).toAdd).val)
      (fun g : Fin 4 → ZMod 3 => ∏ m : Fin 4, ωC ^ (c m * g m).val)
      (fun _ => rfl)]
    exact (Fintype.prod_sum (fun m x => ωC ^ (c m * x).val)).symm
  rw [hprod]
  simp_rw [sum_ωC_pow]
  by_cases hc : c = 0
  · subst hc
    simp
    norm_num
  · rw [if_neg hc]
    have hex : ∃ m : Fin 4, c m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    rcases hex with ⟨m, hm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)

private lemma sum_ωC_dot_left (g : G3) :
    (∑ c : Fin 4 → ZMod 3, ωC ^ (dotG3 c g).val) = if g = 1 then (81 : ℂ) else 0 := by
  have hprod : (∑ c : Fin 4 → ZMod 3, ωC ^ (dotG3 c g).val) =
      ∏ m : Fin 4, ∑ x : ZMod 3, ωC ^ ((g m).toAdd * x).val := by
    have h1 : ∀ c : Fin 4 → ZMod 3,
        ωC ^ (dotG3 c g).val = ∏ m : Fin 4, ωC ^ ((g m).toAdd * c m).val := by
      intro c
      simp only [dotG3, Fin.sum_univ_four, Fin.prod_univ_four, ωC_pow_add, mul_comm]
    simp_rw [h1]
    exact (Fintype.prod_sum (fun m x => ωC ^ ((g m).toAdd * x).val)).symm
  rw [hprod]
  simp_rw [sum_ωC_pow]
  by_cases hg : g = 1
  · subst hg
    simp
    norm_num
  · rw [if_neg hg]
    have hex : ∃ m : Fin 4, (g m).toAdd ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg
      funext m
      exact Multiplicative.toAdd.injective (hall m)
    rcases hex with ⟨m, hm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)

private lemma quatToMat2C_injective : Function.Injective quatToMat2C := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hre := congrArg Complex.re h00
  have himI := congrArg Complex.im h00
  have himJ := congrArg Complex.re h01
  have himK := congrArg Complex.im h01
  simp only [quatToMat2C, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hre himI himJ himK
  ext <;> assumption

private lemma mat2QuatToMat4C_injective : Function.Injective mat2QuatToMat4C := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply quatToMat2C_injective
  ext r s
  have h' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
    M ⟨2 * i.val + r.val, by omega⟩ ⟨2 * j.val + s.val, by omega⟩) h
  have hi : (⟨(2 * i.val + r.val) / 2, by omega⟩ : Fin 2) = i := by ext; dsimp; omega
  have hj : (⟨(2 * j.val + s.val) / 2, by omega⟩ : Fin 2) = j := by ext; dsimp; omega
  have hr : (⟨(2 * i.val + r.val) % 2, by omega⟩ : Fin 2) = r := by ext; dsimp; omega
  have hs : (⟨(2 * j.val + s.val) % 2, by omega⟩ : Fin 2) = s := by ext; dsimp; omega
  simp only [mat2QuatToMat4C, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, hi, hj, hr, hs] at h'
  exact h'

private lemma no_inj_G3_to_SL2H : ¬ ∃ f : G3 →* SL2H, Function.Injective f := by
  rintro ⟨f, hf⟩
  let Φ : G3 → Matrix (Fin 4) (Fin 4) ℂ := fun g => mat2QuatToMat4C (f g).1.val
  have hΦ_one : Φ 1 = 1 := by simp [Φ]
  have hΦ_mul : ∀ g h : G3, Φ (g * h) = Φ g * Φ h := by
    intro g h
    simp only [Φ, map_mul, Subgroup.coe_mul, Units.val_mul]
  have hΦ_det : ∀ g : G3, (Φ g).det = 1 := fun g => (f g).2
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ h
    apply hf
    apply Subtype.ext
    apply Units.ext
    exact mat2QuatToMat4C_injective h
  let P : (Fin 4 → ZMod 3) → Matrix (Fin 4) (Fin 4) ℂ :=
    fun c => (81 : ℂ)⁻¹ • ∑ g : G3, ωC ^ (-dotG3 c g).val • Φ g
  have hP_sum : ∑ c : Fin 4 → ZMod 3, P c = 1 := by
    simp only [P, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ g : G3,
        (∑ c : Fin 4 → ZMod 3, ωC ^ (-dotG3 c g).val • Φ g) =
          (if g = 1 then (81 : ℂ) else 0) • Φ g := by
      intro g
      rw [← Finset.sum_smul]
      congr 1
      have hneg : ∀ c : Fin 4 → ZMod 3, -dotG3 c g = dotG3 (-c) g := by
        intro c; simp [dotG3]
      simp_rw [hneg]
      rw [← sum_ωC_dot_left g]
      exact Fintype.sum_equiv (Equiv.neg (Fin 4 → ZMod 3)) _ _ (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_eq_single (1 : G3)]
    · simp [hΦ_one]
    · intro g _ hg
      simp [hg]
    · intro h1; exact absurd (Finset.mem_univ (1 : G3)) h1
  have hΦ_P : ∀ (g : G3) (c : Fin 4 → ZMod 3), Φ g * P c = ωC ^ (dotG3 c g).val • P c := by
    intro g c
    simp only [P, Matrix.mul_smul, Finset.mul_sum, Matrix.mul_smul, smul_smul]
    rw [mul_comm (ωC ^ (dotG3 c g).val) (81 : ℂ)⁻¹, ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    have hshift :
        (∑ h : G3, ωC ^ (-dotG3 c h).val • (Φ g * Φ h)) =
          ∑ h : G3, ωC ^ (-dotG3 c (g⁻¹ * h)).val • Φ h := by
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
      intro h
      simp [← hΦ_mul]
    rw [hshift]
    apply Finset.sum_congr rfl
    intro h _
    rw [smul_smul, ← ωC_pow_add]
    congr 2
    congr 1
    have hg1 : dotG3 c (g⁻¹ * h) = -dotG3 c g + dotG3 c h := by
      have h0 : dotG3 c g + dotG3 c g⁻¹ = 0 := by
        rw [← dotG3_mul_right, mul_inv_cancel]; simp [dotG3]
      rw [dotG3_mul_right, eq_neg_of_add_eq_zero_right h0]
    rw [hg1]
    ring
  have hP_mul : ∀ c₁ c₂ : Fin 4 → ZMod 3, P c₁ * P c₂ = if c₁ = c₂ then P c₁ else 0 := by
    intro c₁ c₂
    calc
      P c₁ * P c₂ = (81 : ℂ)⁻¹ • ∑ g : G3, ωC ^ (-dotG3 c₁ g).val • (Φ g * P c₂) := by
        simp only [P, Matrix.smul_mul, Finset.sum_mul, Matrix.smul_mul]
      _ = (81 : ℂ)⁻¹ • ∑ g : G3, (ωC ^ (-dotG3 c₁ g).val * ωC ^ (dotG3 c₂ g).val) • P c₂ := by
        congr 1
        apply Finset.sum_congr rfl
        intro g _
        rw [hΦ_P g c₂, smul_smul]
      _ = ((81 : ℂ)⁻¹ * ∑ g : G3, ωC ^ (dotG3 (c₂ - c₁) g).val) • P c₂ := by
        rw [← Finset.sum_smul, smul_smul]
        congr 2
        apply Finset.sum_congr rfl
        intro g _
        rw [← ωC_pow_add]
        congr 2
        have : dotG3 (c₂ - c₁) g = dotG3 c₂ g - dotG3 c₁ g := by
          simp [dotG3, sub_mul, Finset.sum_sub_distrib]
        rw [this]; ring
      _ = if c₁ = c₂ then P c₁ else 0 := by
        rw [sum_ωC_dot_right (c₂ - c₁)]
        by_cases h : c₁ = c₂
        · subst h; simp
        · have hne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
          simp [h, hne]
  -- Extract a basis of ℂ^4 of simultaneous eigenvectors from the ranges of P c
  let V : (Fin 4 → ZMod 3) → Submodule ℂ (Fin 4 → ℂ) :=
    fun c => LinearMap.range (Matrix.mulVecLin (P c))
  have hmem_eig : ∀ (c : Fin 4 → ZMod 3) (v : Fin 4 → ℂ), v ∈ V c →
      ∀ g : G3, (Φ g).mulVec v = ωC ^ (dotG3 c g).val • v := by
    rintro c v ⟨u, rfl⟩ g
    change (Φ g).mulVec ((P c).mulVec u) = ωC ^ (dotG3 c g).val • (P c).mulVec u
    rw [Matrix.mulVec_mulVec, hΦ_P g c, Matrix.smul_mulVec]
  have hP_proj : ∀ (c₁ c₂ : Fin 4 → ZMod 3) (v : Fin 4 → ℂ), v ∈ V c₂ →
      (P c₁).mulVec v = if c₁ = c₂ then v else 0 := by
    rintro c₁ c₂ v ⟨u, rfl⟩
    change (P c₁).mulVec ((P c₂).mulVec u) = _
    rw [Matrix.mulVec_mulVec, hP_mul c₁ c₂]
    split_ifs with h
    · subst h; rfl
    · simp
  let Bsub : ∀ c, Module.Basis (Fin (Module.finrank ℂ (V c))) ℂ (V c) :=
    fun c => Module.finBasis ℂ (V c)
  let ιIdx := Σ c : Fin 4 → ZMod 3, Fin (Module.finrank ℂ (V c))
  let vTot : ιIdx → (Fin 4 → ℂ) := fun x => (Bsub x.1 x.2 : Fin 4 → ℂ)
  have hvTot_li : LinearIndependent ℂ vTot := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x
    rcases x with ⟨c₀, i₀⟩
    have hPc := congrArg (fun v => (P c₀).mulVec v) ha
    rw [Matrix.mulVec_zero, Fintype.sum_sigma, Matrix.mulVec_sum] at hPc
    have hpiece : ∀ c : Fin 4 → ZMod 3,
        (∑ i : Fin (Module.finrank ℂ (V c)), a ⟨c, i⟩ • vTot ⟨c, i⟩) ∈ V c := fun c =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Bsub c i).2
    rw [Finset.sum_eq_single c₀] at hPc
    · rw [hP_proj c₀ c₀ _ (hpiece c₀), if_pos rfl] at hPc
      have hsub : (∑ i : Fin (Module.finrank ℂ (V c₀)), a ⟨c₀, i⟩ • Bsub c₀ i) = 0 := by
        apply Subtype.ext
        simpa [vTot, Submodule.coe_sum, Submodule.coe_smul] using hPc
      exact Fintype.linearIndependent_iff.mp (Bsub c₀).linearIndependent (fun i => a ⟨c₀, i⟩) hsub i₀
    · intro c _ hc
      rw [hP_proj c₀ c _ (hpiece c), if_neg hc.symm]
    · intro hc; exact absurd (Finset.mem_univ c₀) hc
  have hvTot_span : ⊤ ≤ Submodule.span ℂ (Set.range vTot) := by
    intro v _
    have hv : v = ∑ c : Fin 4 → ZMod 3, (P c).mulVec v := by
      rw [← Matrix.sum_mulVec, hP_sum, Matrix.one_mulVec]
    rw [hv]
    refine Submodule.sum_mem _ fun c _ => ?_
    have hmem : (P c).mulVec v ∈ V c := ⟨v, rfl⟩
    let w : V c := ⟨(P c).mulVec v, hmem⟩
    have hw : (P c).mulVec v = ∑ i : Fin (Module.finrank ℂ (V c)), (Bsub c).repr w i • vTot ⟨c, i⟩ := by
      have hsum := congrArg Subtype.val ((Bsub c).sum_repr w)
      rw [AddSubmonoidClass.coe_finsetSum] at hsum
      exact hsum.symm
    rw [hw]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, i⟩, rfl⟩)
  let Btot : Module.Basis ιIdx ℂ (Fin 4 → ℂ) := Module.Basis.mk hvTot_li hvTot_span
  have hcard : Fintype.card ιIdx = 4 := by
    have h1 := Module.finrank_eq_card_basis Btot
    have h2 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
    omega
  let e : Fin 4 ≃ ιIdx := (Fintype.equivFinOfCardEq hcard).symm
  let B4 : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ) := Btot.reindex e.symm
  let cOf : Fin 4 → (Fin 4 → ZMod 3) := fun k => (e k).1
  have hB4_mem : ∀ k : Fin 4, B4 k ∈ V (cOf k) := by
    intro k
    have h1 : B4 k = vTot (e k) := by
      simp [B4, Btot, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rw [h1]
    exact (Bsub (e k).1 (e k).2).2
  let T : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i k => B4 k i
  let S : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k j => B4.repr (Pi.single j 1) k
  have hTS : T * S = 1 := by
    ext i j
    have hsum := congrFun (B4.sum_repr (Pi.single j (1 : ℂ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    rw [Matrix.mul_apply]
    have hLHS : (∑ k : Fin 4, T i k * S k j) = ∑ k : Fin 4, B4.repr (Pi.single j 1) k * B4 k i := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [T, S, Matrix.of_apply]
      ring
    rw [hLHS, hsum]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
  have hT_det : T.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hTS
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hΦ_diag : ∀ g : G3,
      Φ g * T = T * Matrix.diagonal (fun k : Fin 4 => ωC ^ (dotG3 (cOf k) g).val) := by
    intro g
    ext i k
    have h1 : (Φ g * T) i k = (Φ g).mulVec (B4 k) i := by
      rw [Matrix.mul_apply]
      rfl
    have h2 : (T * Matrix.diagonal (fun k : Fin 4 => ωC ^ (dotG3 (cOf k) g).val)) i k =
        (ωC ^ (dotG3 (cOf k) g).val • B4 k) i := by
      rw [Matrix.mul_diagonal]
      dsimp only [T, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2, hmem_eig (cOf k) (B4 k) (hB4_mem k) g]
  have hsum_dot : ∀ g : G3, (∑ k : Fin 4, dotG3 (cOf k) g) = 0 := by
    intro g
    have hdet := congrArg Matrix.det (hΦ_diag g)
    rw [Matrix.det_mul, Matrix.det_mul, hΦ_det g, one_mul, Matrix.det_diagonal] at hdet
    have hprod1 : (∏ k : Fin 4, ωC ^ (dotG3 (cOf k) g).val) = 1 := by
      apply mul_left_cancel₀ hT_det
      rw [mul_one]
      exact hdet.symm
    have hpow : (∏ k : Fin 4, ωC ^ (dotG3 (cOf k) g).val) =
        ωC ^ (∑ k : Fin 4, dotG3 (cOf k) g).val := by
      simp only [Fin.prod_univ_four, Fin.sum_univ_four, ωC_pow_add]
    rw [hpow] at hprod1
    exact (ωC_pow_eq_one_iff _).mp hprod1
  -- Map G3 → (Fin 3 → ZMod 3) via the first three eigencharacters
  let proj3 : G3 → (Fin 3 → ZMod 3) := fun g k => dotG3 (cOf ⟨k.val, by omega⟩) g
  have hproj3_inj : Function.Injective proj3 := by
    intro g₁ g₂ h
    have hker : ∀ k : Fin 4, dotG3 (cOf k) (g₁ * g₂⁻¹) = 0 := by
      have h012 : ∀ k : Fin 3, dotG3 (cOf ⟨k.val, by omega⟩) (g₁ * g₂⁻¹) = 0 := by
        intro k
        have hk : dotG3 (cOf ⟨k.val, by omega⟩) g₁ = dotG3 (cOf ⟨k.val, by omega⟩) g₂ :=
          congrFun h k
        have hinv : dotG3 (cOf ⟨k.val, by omega⟩) g₂ +
            dotG3 (cOf ⟨k.val, by omega⟩) g₂⁻¹ = 0 := by
          rw [← dotG3_mul_right, mul_inv_cancel]; simp [dotG3]
        rw [dotG3_mul_right, hk, hinv]
      intro k
      fin_cases k
      · exact h012 0
      · exact h012 1
      · exact h012 2
      · have hs := hsum_dot (g₁ * g₂⁻¹)
        rw [Fin.sum_univ_four] at hs
        have h0 := h012 0; have h1 := h012 1; have h2 := h012 2
        dsimp at h0 h1 h2
        rw [h0, h1, h2] at hs
        simpa using hs
    have hΦ1 : Φ (g₁ * g₂⁻¹) = 1 := by
      have hmul : Φ (g₁ * g₂⁻¹) * T = 1 * T := by
        rw [hΦ_diag (g₁ * g₂⁻¹), one_mul]
        have hdiag : Matrix.diagonal (fun k : Fin 4 => ωC ^ (dotG3 (cOf k) (g₁ * g₂⁻¹)).val) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [hker i]
          · simp [hij]
        rw [hdiag, Matrix.mul_one]
      calc
        Φ (g₁ * g₂⁻¹) = Φ (g₁ * g₂⁻¹) * (T * S) := by rw [hTS, Matrix.mul_one]
        _ = (Φ (g₁ * g₂⁻¹) * T) * S := by rw [Matrix.mul_assoc]
        _ = (1 * T) * S := by rw [hmul]
        _ = 1 := by rw [one_mul, hTS]
    have hg1 : g₁ * g₂⁻¹ = 1 := hΦ_inj (hΦ1.trans hΦ_one.symm)
    exact eq_of_mul_inv_eq_one hg1
  have hle : Fintype.card G3 ≤ Fintype.card (Fin 3 → ZMod 3) :=
    Fintype.card_le_of_injective proj3 hproj3_inj
  have hc1 : Fintype.card G3 = 81 := by
    simp [G3, Fintype.card_pi, ZMod.card]
  have hc2 : Fintype.card (Fin 3 → ZMod 3) = 27 := by
    simp [Fintype.card_pi, ZMod.card]
  omega

private theorem main_proof :
    ∃ H : Subgroup (spinGroup minkowskiQ91),
      Finite H ∧ ¬ ∃ f : H →* SL2H, Function.Injective f := by
  refine ⟨ψSpin.range, Finite.of_surjective ψSpin.rangeRestrict ψSpin.rangeRestrict_surjective, ?_⟩
  rintro ⟨f, hf⟩
  apply no_inj_G3_to_SL2H
  refine ⟨f.comp ψSpin.rangeRestrict, ?_⟩
  intro g₁ g₂ h
  exact ψSpin_injective (congrArg Subtype.val (hf h))

end OMA.P_mo_439582

theorem OMA.solution : type_of% @OMA.S_mo_439582.main := OMA.P_mo_439582.main_proof

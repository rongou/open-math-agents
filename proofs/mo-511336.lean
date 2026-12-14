import OMAStatements.S_mo_511336
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof that `sl(2, C)` admits no 5-dimensional real Lie subalgebra.

Suppose `H ≤ sl(2, C)` is a 5-dimensional real Lie subalgebra. Let `K = H ∩ (i • H)`.
1. `K` is a complex subspace of `sl(2, C)`. By Grassmann's dimension formula in the 6-dimensional
   real space `sl(2, C)`, `dim_R K ≥ 5 + 5 - 6 = 4`, while `dim_R K ≤ dim_R H = 5` and `dim_R K`
   is even (`2 * dim_C K`), so `dim_C K = 2` and `dim_R K = 4`.
2. For any `X ∈ K` and `Y ∈ H`, both `[X, Y] ∈ H` and `i • [X, Y] = [i • X, Y] ∈ H`, so
   `[X, Y] ∈ K`.
3. Pick `Y ∈ H \ K`. Since `dim_C K = 2` and `dim_C sl(2, C) = 3`, we have `K + C • Y = sl(2, C)`.
   Hence `[X, Z] ∈ K` for all `X ∈ K` and `Z ∈ sl(2, C)`, so `K` is a nonzero complex ideal of
   `sl(2, C)`.
4. Direct commutator computations with the Chevalley basis `H0, E, F` show every nonzero complex
   ideal of `sl(2, C)` is all of `sl(2, C)`, contradicting `dim_C K = 2`.
-/

namespace OMA.P_mo_511336

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private def comm (A B : Mat2) : Mat2 := A * B - B * A

private def sl2C : Submodule ℂ Mat2 where
  carrier := {M | M.trace = 0}
  add_mem' {a b} ha hb := by
    change (a + b).trace = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := by
    change (0 : Mat2).trace = 0
    exact Matrix.trace_zero _ _
  smul_mem' c {x} hx := by
    change (c • x).trace = 0
    rw [Matrix.trace_smul, hx, smul_zero]

private def sl2CEquiv : sl2C ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M := ![M.1 0 0, M.1 0 1, M.1 1 0]
  map_add' M N := by
    ext i
    fin_cases i <;> simp
  map_smul' c M := by
    ext i
    fin_cases i <;> simp
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0
    simp [Matrix.trace]⟩
  left_inv M := by
    apply Subtype.ext
    have htr : M.1 0 0 + M.1 1 1 = 0 := by
      have h := M.2
      change M.1.trace = 0 at h
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv v := by
    ext i
    fin_cases i <;> simp

private lemma finrank_sl2C_C : Module.finrank ℂ sl2C = 3 := by
  rw [sl2CEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_sl2C_R : Module.finrank ℝ sl2C = 6 := by
  have : FiniteDimensional ℂ sl2C := Module.Finite.equiv sl2CEquiv.symm
  have h := Module.finrank_mul_finrank ℝ ℂ sl2C
  rw [Complex.finrank_real_complex, finrank_sl2C_C] at h
  linarith

private lemma trace_comm (A B : Mat2) : (comm A B).trace = 0 := by
  unfold comm
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private lemma comm_smul_left (c : ℂ) (A B : Mat2) :
    comm (c • A) B = c • comm A B := by
  unfold comm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma comm_smul_right (c : ℂ) (A B : Mat2) :
    comm A (c • B) = c • comm A B := by
  unfold comm
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma comm_add_right (A B C : Mat2) :
    comm A (B + C) = comm A B + comm A C := by
  unfold comm
  rw [mul_add, add_mul]
  abel

private lemma comm_skew (A B : Mat2) : -comm A B = comm B A := by
  unfold comm
  abel

private def EMat : sl2C := ⟨!![0, 1; 0, 0], by simp [sl2C, Matrix.trace]⟩
private def FMat : sl2C := ⟨!![0, 0; 1, 0], by simp [sl2C, Matrix.trace]⟩
private def HMat : sl2C := ⟨!![1, 0; 0, -1], by simp [sl2C, Matrix.trace]⟩

private lemma comm_H_E : comm HMat.1 EMat.1 = (2 : ℂ) • EMat.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comm, HMat, EMat]
  ring

private lemma comm_H_F : comm HMat.1 FMat.1 = (-2 : ℂ) • FMat.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comm, HMat, FMat]
  ring

private lemma comm_E_F : comm EMat.1 FMat.1 = HMat.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, HMat, EMat, FMat]

private lemma comm_E_E_M (M : sl2C) :
    comm EMat.1 (comm EMat.1 M.1) = (-2 * M.1 1 0) • EMat.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, EMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma comm_F_F_M (M : sl2C) :
    comm FMat.1 (comm FMat.1 M.1) = (-2 * M.1 0 1) • FMat.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, FMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma sl2C_decomp (M : sl2C) :
    M = M.1 0 0 • HMat + M.1 0 1 • EMat + M.1 1 0 • FMat := by
  apply Subtype.ext
  have htr : M.1 0 0 + M.1 1 1 = 0 := by
    have h := M.2
    change M.1.trace = 0 at h
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HMat, EMat, FMat]
  exact eq_neg_of_add_eq_zero_right htr

private lemma ideal_eq_top (K : Submodule ℂ sl2C) (hK_ne : K ≠ ⊥)
    (hideal : ∀ X ∈ K, ∀ Z : sl2C, (⟨comm X.1 Z.1, trace_comm X.1 Z.1⟩ : sl2C) ∈ K) :
    K = ⊤ := by
  have hideal' : ∀ Z : sl2C, ∀ X ∈ K, (⟨comm Z.1 X.1, trace_comm Z.1 X.1⟩ : sl2C) ∈ K := by
    intro Z X hX
    have h1 := K.neg_mem (hideal X hX Z)
    have heq : (-(⟨comm X.1 Z.1, trace_comm X.1 Z.1⟩ : sl2C)) =
        ⟨comm Z.1 X.1, trace_comm Z.1 X.1⟩ := by
      apply Subtype.ext
      exact comm_skew X.1 Z.1
    rwa [heq] at h1
  have hH_all : HMat ∈ K → EMat ∈ K ∧ FMat ∈ K := by
    intro hH
    refine ⟨?_, ?_⟩
    · have h1 := hideal HMat hH EMat
      have h2 := K.smul_mem ((2 : ℂ)⁻¹) h1
      have heq : ((2 : ℂ)⁻¹ • (⟨comm HMat.1 EMat.1, trace_comm HMat.1 EMat.1⟩ : sl2C)) = EMat := by
        apply Subtype.ext
        change (2 : ℂ)⁻¹ • comm HMat.1 EMat.1 = EMat.1
        rw [comm_H_E, smul_smul]
        norm_num
      rwa [heq] at h2
    · have h1 := hideal HMat hH FMat
      have h2 := K.smul_mem ((-2 : ℂ)⁻¹) h1
      have heq : ((-2 : ℂ)⁻¹ • (⟨comm HMat.1 FMat.1, trace_comm HMat.1 FMat.1⟩ : sl2C)) = FMat := by
        apply Subtype.ext
        change (-2 : ℂ)⁻¹ • comm HMat.1 FMat.1 = FMat.1
        rw [comm_H_F, smul_smul]
        norm_num
      rwa [heq] at h2
  have hH_mem : HMat ∈ K := by
    obtain ⟨M, hM, hM0⟩ : ∃ M ∈ K, M ≠ 0 := by
      by_contra h
      push Not at h
      exact hK_ne ((Submodule.eq_bot_iff K).mpr h)
    by_cases hc : M.1 1 0 ≠ 0
    · have h1 := hideal' EMat _ (hideal' EMat M hM)
      have h2 := K.smul_mem ((-2 * M.1 1 0)⁻¹) h1
      have hE : EMat ∈ K := by
        have heq : ((-2 * M.1 1 0)⁻¹ • (⟨comm EMat.1 (comm EMat.1 M.1), trace_comm _ _⟩ : sl2C)) = EMat := by
          apply Subtype.ext
          change (-2 * M.1 1 0)⁻¹ • comm EMat.1 (comm EMat.1 M.1) = EMat.1
          rw [comm_E_E_M, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul]
        rwa [heq] at h2
      have hEF := hideal EMat hE FMat
      have heq : (⟨comm EMat.1 FMat.1, trace_comm _ _⟩ : sl2C) = HMat := by
        apply Subtype.ext
        exact comm_E_F
      rwa [heq] at hEF
    · push Not at hc
      by_cases hb : M.1 0 1 ≠ 0
      · have h1 := hideal' FMat _ (hideal' FMat M hM)
        have h2 := K.smul_mem ((-2 * M.1 0 1)⁻¹) h1
        have hF : FMat ∈ K := by
          have heq : ((-2 * M.1 0 1)⁻¹ • (⟨comm FMat.1 (comm FMat.1 M.1), trace_comm _ _⟩ : sl2C)) = FMat := by
            apply Subtype.ext
            change (-2 * M.1 0 1)⁻¹ • comm FMat.1 (comm FMat.1 M.1) = FMat.1
            rw [comm_F_F_M, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hb), one_smul]
          rwa [heq] at h2
        have hFE := hideal' EMat FMat hF
        have heq : (⟨comm EMat.1 FMat.1, trace_comm _ _⟩ : sl2C) = HMat := by
          apply Subtype.ext
          exact comm_E_F
        rwa [heq] at hFE
      · push Not at hb
        have ha : M.1 0 0 ≠ 0 := by
          intro ha0
          apply hM0
          rw [sl2C_decomp M, ha0, hb, hc]
          simp
        have hdecomp : M = M.1 0 0 • HMat := by
          conv_lhs => rw [sl2C_decomp M]
          simp [hb, hc]
        have h2 := K.smul_mem (M.1 0 0)⁻¹ (hdecomp ▸ hM)
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
        exact h2
  obtain ⟨hE, hF⟩ := hH_all hH_mem
  rw [eq_top_iff]
  intro Z _
  rw [sl2C_decomp Z]
  exact K.add_mem (K.add_mem (K.smul_mem _ hH_mem) (K.smul_mem _ hE)) (K.smul_mem _ hF)

end OMA.P_mo_511336

open OMA.P_mo_511336

theorem OMA.solution : type_of% @OMA.S_mo_511336.main := by
  rintro ⟨H, htr, hlie, hdim⟩
  have : FiniteDimensional ℂ sl2C := Module.Finite.equiv sl2CEquiv.symm
  have : FiniteDimensional ℝ sl2C := FiniteDimensional.trans ℝ ℂ sl2C
  let Hsub : Submodule ℝ sl2C :=
    { carrier := {M | M.1 ∈ H}
      add_mem' := fun ha hb => H.add_mem ha hb
      zero_mem' := H.zero_mem
      smul_mem' := fun r _ hx => H.smul_mem r hx }
  let iHsub : Submodule ℝ sl2C :=
    { carrier := {M | (Complex.I • M.1) ∈ H}
      add_mem' := fun {a b} ha hb => by
        change Complex.I • (a.1 + b.1) ∈ H
        rw [smul_add]
        exact H.add_mem ha hb
      zero_mem' := by
        change Complex.I • (0 : Mat2) ∈ H
        rw [smul_zero]
        exact H.zero_mem
      smul_mem' := fun r {x} hx => by
        change Complex.I • (r • x.1) ∈ H
        rw [smul_comm]
        exact H.smul_mem r hx }
  have hHsub_dim : Module.finrank ℝ Hsub = 5 := by
    let e : Hsub ≃ₗ[ℝ] H :=
      { toFun := fun M => ⟨M.1.1, M.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun M => ⟨⟨M.1, htr M.1 M.2⟩, M.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, hdim]
  have hiHsub_dim : Module.finrank ℝ iHsub = 5 := by
    let e : iHsub ≃ₗ[ℝ] Hsub :=
      { toFun := fun M => ⟨Complex.I • M.1, M.2⟩
        map_add' := fun a b => by
          apply Subtype.ext
          exact smul_add Complex.I a.1 b.1
        map_smul' := fun r a => by
          apply Subtype.ext
          change Complex.I • (r • a.1) = r • (Complex.I • a.1)
          exact smul_comm Complex.I r a.1
        invFun := fun M => ⟨(-Complex.I) • M.1, by
          change Complex.I • ((-Complex.I) • M.1.1) ∈ H
          rw [smul_smul]
          simp
          exact M.2⟩
        left_inv := fun M => by
          apply Subtype.ext
          change (-Complex.I) • (Complex.I • M.1) = M.1
          rw [smul_smul]
          simp
        right_inv := fun M => by
          apply Subtype.ext
          change Complex.I • ((-Complex.I) • M.1) = M.1
          rw [smul_smul]
          simp }
    rw [e.finrank_eq, hHsub_dim]
  let K : Submodule ℂ sl2C :=
    { carrier := {M | M.1 ∈ H ∧ (Complex.I • M.1) ∈ H}
      add_mem' := fun {a b} ha hb => by
        refine ⟨H.add_mem ha.1 hb.1, ?_⟩
        change Complex.I • (a.1 + b.1) ∈ H
        rw [smul_add]
        exact H.add_mem ha.2 hb.2
      zero_mem' := ⟨H.zero_mem, by
        change Complex.I • (0 : Mat2) ∈ H
        rw [smul_zero]
        exact H.zero_mem⟩
      smul_mem' := fun c {x} hx => by
        have hdecomp : ∀ z : ℂ, z • x.1 = z.re • x.1 + z.im • (Complex.I • x.1) := by
          intro z
          have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
          conv_lhs => rw [hz]
          rw [add_smul, mul_smul]
          rfl
        refine ⟨?_, ?_⟩
        · change c • x.1 ∈ H
          rw [hdecomp c]
          exact H.add_mem (H.smul_mem c.re hx.1) (H.smul_mem c.im hx.2)
        · change Complex.I • (c • x.1) ∈ H
          rw [smul_smul, hdecomp (Complex.I * c)]
          exact H.add_mem (H.smul_mem (Complex.I * c).re hx.1) (H.smul_mem (Complex.I * c).im hx.2) }
  have hK_inf : K.restrictScalars ℝ = Hsub ⊓ iHsub := by
    ext M
    rfl
  have hK_R_ge : 4 ≤ Module.finrank ℝ (K.restrictScalars ℝ) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Hsub iHsub
    have hsup : Module.finrank ℝ ↥(Hsub ⊔ iHsub) ≤ 6 := by
      calc Module.finrank ℝ ↥(Hsub ⊔ iHsub) ≤ Module.finrank ℝ sl2C := Submodule.finrank_le _
        _ = 6 := finrank_sl2C_R
    rw [hHsub_dim, hiHsub_dim, ← hK_inf] at hgrass
    omega
  have hK_R_le : Module.finrank ℝ (K.restrictScalars ℝ) ≤ 5 := by
    have hle : K.restrictScalars ℝ ≤ Hsub := fun M hM => hM.1
    calc Module.finrank ℝ (K.restrictScalars ℝ) ≤ Module.finrank ℝ Hsub := Submodule.finrank_mono hle
      _ = 5 := hHsub_dim
  have hK_C_dim : Module.finrank ℂ K = 2 := by
    have : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
    have hmul := Module.finrank_mul_finrank ℝ ℂ K
    rw [Complex.finrank_real_complex] at hmul
    change 2 * Module.finrank ℂ K = Module.finrank ℝ (K.restrictScalars ℝ) at hmul
    omega
  have hK_R_dim : Module.finrank ℝ (K.restrictScalars ℝ) = 4 := by
    have : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
    have hmul := Module.finrank_mul_finrank ℝ ℂ K
    rw [Complex.finrank_real_complex, hK_C_dim] at hmul
    change 2 * 2 = Module.finrank ℝ (K.restrictScalars ℝ) at hmul
    omega
  obtain ⟨Y, hYH, hYK⟩ : ∃ Y : sl2C, Y ∈ Hsub ∧ Y ∉ K := by
    by_contra h
    push Not at h
    have hle : Hsub ≤ K.restrictScalars ℝ := fun M hM => h M hM
    have hdimle := Submodule.finrank_mono hle
    rw [hHsub_dim, hK_R_dim] at hdimle
    omega
  have hspan_top : K ⊔ Submodule.span ℂ {Y} = ⊤ := by
    have hlt : K < K ⊔ Submodule.span ℂ {Y} := by
      rw [lt_iff_le_and_ne]
      refine ⟨le_sup_left, ?_⟩
      intro heq
      have hYmem : Y ∈ K ⊔ Submodule.span ℂ {Y} :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton Y))
      rw [← heq] at hYmem
      exact hYK hYmem
    have hdim_lt : Module.finrank ℂ K < Module.finrank ℂ ↥(K ⊔ Submodule.span ℂ {Y}) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le : Module.finrank ℂ ↥(K ⊔ Submodule.span ℂ {Y}) ≤ Module.finrank ℂ sl2C :=
      Submodule.finrank_le _
    have hdim_eq : Module.finrank ℂ ↥(K ⊔ Submodule.span ℂ {Y}) = Module.finrank ℂ sl2C := by
      rw [hK_C_dim, finrank_sl2C_C] at *
      omega
    exact Submodule.eq_top_of_finrank_eq hdim_eq
  have hbracket_H : ∀ X ∈ K, ∀ B ∈ Hsub,
      (⟨comm X.1 B.1, trace_comm X.1 B.1⟩ : sl2C) ∈ K := by
    intro X hX B hB
    refine ⟨hlie X.1 hX.1 B.1 hB, ?_⟩
    change Complex.I • comm X.1 B.1 ∈ H
    rw [← comm_smul_left]
    exact hlie (Complex.I • X.1) hX.2 B.1 hB
  have hK_ideal : ∀ X ∈ K, ∀ Z : sl2C,
      (⟨comm X.1 Z.1, trace_comm X.1 Z.1⟩ : sl2C) ∈ K := by
    intro X hX Z
    have hZ : Z ∈ K ⊔ Submodule.span ℂ {Y} := by
      rw [hspan_top]
      trivial
    obtain ⟨W, hW, S, hS, rfl⟩ := Submodule.mem_sup.mp hZ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hS
    have h1 := hbracket_H X hX W hW.1
    have h2 := K.smul_mem c (hbracket_H X hX Y hYH)
    have hsum := K.add_mem h1 h2
    have heq : (⟨comm X.1 (W + c • Y).1, trace_comm _ _⟩ : sl2C) =
        ⟨comm X.1 W.1, trace_comm _ _⟩ + c • ⟨comm X.1 Y.1, trace_comm _ _⟩ := by
      apply Subtype.ext
      change comm X.1 (W.1 + c • Y.1) = comm X.1 W.1 + c • comm X.1 Y.1
      rw [comm_add_right, comm_smul_right]
    rwa [heq]
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK_C_dim
    omega
  have hK_top : K = ⊤ := ideal_eq_top K hK_ne hK_ideal
  rw [hK_top, finrank_top, finrank_sl2C_C] at hK_C_dim
  omega

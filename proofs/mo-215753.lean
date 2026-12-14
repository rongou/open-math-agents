import OMAStatements.S_mo_215753
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Projection

namespace OMA.S_mo_215753

section Proof

open Finset

/-! ### Step 1: 7×7 commuting nilpotent block matrices encoding `(opU, opV)` -/

private abbrev BaseSpace (M : TwoEndMod) : Type := Fin 7 → M.carrier

private def N1 (M : TwoEndMod) : BaseSpace M →ₗ[ℚ] BaseSpace M where
  toFun v i := match i with
    | ⟨0, _⟩ => v 2
    | ⟨1, _⟩ => v 3
    | ⟨2, _⟩ => v 5
    | ⟨3, _⟩ => v 6
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
    | ⟨6, _⟩ => 0
  map_add' u v := by
    funext i
    fin_cases i <;> simp
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

private def N2 (M : TwoEndMod) : BaseSpace M →ₗ[ℚ] BaseSpace M where
  toFun v i := match i with
    | ⟨0, _⟩ => v 3
    | ⟨1, _⟩ => v 4
    | ⟨2, _⟩ => v 6
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => M.opU (v 5) + M.opV (v 6)
    | ⟨5, _⟩ => 0
    | ⟨6, _⟩ => 0
  map_add' u v := by
    funext i
    fin_cases i <;> simp [map_add, add_add_add_comm]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [map_smul]

private lemma N1_comp_N2 (M : TwoEndMod) : (N1 M).comp (N2 M) = (N2 M).comp (N1 M) := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [N1, N2]

private lemma N1_cube (M : TwoEndMod) : (N1 M).comp ((N1 M).comp (N1 M)) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [N1]

private lemma N2_cube (M : TwoEndMod) : (N2 M).comp ((N2 M).comp (N2 M)) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [N2]

private def blk {M₁ M₂ : TwoEndMod} (T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂)
    (i j : Fin 7) : M₁.carrier →ₗ[ℚ] M₂.carrier where
  toFun w := T (Pi.single j w) i
  map_add' u v := by simp [Pi.single_add, map_add]
  map_smul' c v := by simp [Pi.single_smul, map_smul]

private lemma eval_eq_sum_blk {M₁ M₂ : TwoEndMod} (T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂)
    (v : BaseSpace M₁) (i : Fin 7) :
    T v i = ∑ j : Fin 7, blk T i j (v j) := by
  have hv : v = ∑ j : Fin 7, Pi.single j (v j) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, Finset.sum_apply, blk]

private lemma N1_single (M : TwoEndMod) (w : M.carrier) :
    N1 M (Pi.single 0 w) = 0 ∧
    N1 M (Pi.single 1 w) = 0 ∧
    N1 M (Pi.single 2 w) = Pi.single 0 w ∧
    N1 M (Pi.single 3 w) = Pi.single 1 w ∧
    N1 M (Pi.single 4 w) = 0 ∧
    N1 M (Pi.single 5 w) = Pi.single 2 w ∧
    N1 M (Pi.single 6 w) = Pi.single 3 w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;> simp [N1])

private lemma N2_single (M : TwoEndMod) (w : M.carrier) :
    N2 M (Pi.single 0 w) = 0 ∧
    N2 M (Pi.single 1 w) = 0 ∧
    N2 M (Pi.single 2 w) = 0 ∧
    N2 M (Pi.single 3 w) = Pi.single 0 w ∧
    N2 M (Pi.single 4 w) = Pi.single 1 w ∧
    N2 M (Pi.single 5 w) = Pi.single 4 (M.opU w) ∧
    N2 M (Pi.single 6 w) = Pi.single 2 w + Pi.single 4 (M.opV w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;> simp [N2])

private structure IntertwineProps {M₁ M₂ : TwoEndMod}
    (T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂) : Prop where
  lower_zero : ∀ i j : Fin 7,
    ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ i ≠ j) ∨
    ((i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 0 ∨ j = 1 ∨ (j = 2 ∨ j = 3 ∨ j = 4) ∧ i ≠ j)) ∨
    ((i = 5 ∨ i = 6) ∧ i ≠ j) →
    blk T i j = 0
  diag_eq : ∀ i : Fin 7, blk T i i = blk T 0 0
  commU : ∀ w : M₁.carrier, blk T 0 0 (M₁.opU w) = M₂.opU (blk T 0 0 w)
  commV : ∀ w : M₁.carrier, blk T 0 0 (M₁.opV w) = M₂.opV (blk T 0 0 w)

private lemma intertwine_structure {M₁ M₂ : TwoEndMod}
    (T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂)
    (h1 : T.comp (N1 M₁) = (N1 M₂).comp T)
    (h2 : T.comp (N2 M₁) = (N2 M₂).comp T) :
    IntertwineProps T := by
  have eq1 : ∀ (i j : Fin 7) (w : M₁.carrier),
      T (N1 M₁ (Pi.single j w)) i = N1 M₂ (T (Pi.single j w)) i := fun i j w => by
    have := LinearMap.congr_fun h1 (Pi.single j w)
    exact congrFun this i
  have eq2 : ∀ (i j : Fin 7) (w : M₁.carrier),
      T (N2 M₁ (Pi.single j w)) i = N2 M₂ (T (Pi.single j w)) i := fun i j w => by
    have := LinearMap.congr_fun h2 (Pi.single j w)
    exact congrFun this i
  have h20 : blk T 2 0 = 0 := by
    ext w; have := eq1 0 0 w; rw [(N1_single M₁ w).1, map_zero] at this; simpa [N1, blk] using this.symm
  have h30 : blk T 3 0 = 0 := by
    ext w; have := eq1 1 0 w; rw [(N1_single M₁ w).1, map_zero] at this; simpa [N1, blk] using this.symm
  have h50 : blk T 5 0 = 0 := by
    ext w; have := eq1 2 0 w; rw [(N1_single M₁ w).1, map_zero] at this; simpa [N1, blk] using this.symm
  have h60 : blk T 6 0 = 0 := by
    ext w; have := eq1 3 0 w; rw [(N1_single M₁ w).1, map_zero] at this; simpa [N1, blk] using this.symm
  have h40 : blk T 4 0 = 0 := by
    ext w; have := eq2 1 0 w; rw [(N2_single M₁ w).1, map_zero] at this; simpa [N2, blk] using this.symm
  have h21 : blk T 2 1 = 0 := by
    ext w; have := eq1 0 1 w; rw [(N1_single M₁ w).2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h31 : blk T 3 1 = 0 := by
    ext w; have := eq1 1 1 w; rw [(N1_single M₁ w).2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h51 : blk T 5 1 = 0 := by
    ext w; have := eq1 2 1 w; rw [(N1_single M₁ w).2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h61 : blk T 6 1 = 0 := by
    ext w; have := eq1 3 1 w; rw [(N1_single M₁ w).2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h41 : blk T 4 1 = 0 := by
    ext w; have := eq2 1 1 w; rw [(N2_single M₁ w).2.1, map_zero] at this; simpa [N2, blk] using this.symm
  have h32 : blk T 3 2 = 0 := by
    ext w; have := eq2 0 2 w; rw [(N2_single M₁ w).2.2.1, map_zero] at this; simpa [N2, blk] using this.symm
  have h42 : blk T 4 2 = 0 := by
    ext w; have := eq2 1 2 w; rw [(N2_single M₁ w).2.2.1, map_zero] at this; simpa [N2, blk] using this.symm
  have h62 : blk T 6 2 = 0 := by
    ext w; have := eq2 2 2 w; rw [(N2_single M₁ w).2.2.1, map_zero] at this; simpa [N2, blk] using this.symm
  have h22 : blk T 2 2 = blk T 0 0 := by
    ext w; have := eq1 0 2 w; rw [(N1_single M₁ w).2.2.1] at this; simpa [N1, blk] using this.symm
  have h10 : blk T 1 0 = 0 := by
    ext w; have := eq1 1 2 w; rw [(N1_single M₁ w).2.2.1] at this
    have h32w := LinearMap.congr_fun h32 w
    simpa [N1, blk] using this.trans h32w
  have h52 : blk T 5 2 = 0 := by
    ext w; have := eq1 2 2 w; rw [(N1_single M₁ w).2.2.1] at this
    have h20w := LinearMap.congr_fun h20 w
    simpa [N1, blk] using this.symm.trans h20w
  have h23_eq : blk T 2 3 = blk T 0 1 := by
    ext w; have := eq1 0 3 w; rw [(N1_single M₁ w).2.2.2.1] at this; simpa [N1, blk] using this.symm
  have h33_eq_11 : blk T 3 3 = blk T 1 1 := by
    ext w; have := eq1 1 3 w; rw [(N1_single M₁ w).2.2.2.1] at this; simpa [N1, blk] using this.symm
  have h53 : blk T 5 3 = 0 := by
    ext w; have := eq1 2 3 w; rw [(N1_single M₁ w).2.2.2.1] at this
    have h21w := LinearMap.congr_fun h21 w
    simpa [N1, blk] using this.symm.trans h21w
  have h63 : blk T 6 3 = 0 := by
    ext w; have := eq1 3 3 w; rw [(N1_single M₁ w).2.2.2.1] at this
    have h31w := LinearMap.congr_fun h31 w
    simpa [N1, blk] using this.symm.trans h31w
  have h33 : blk T 3 3 = blk T 0 0 := by
    ext w; have := eq2 0 3 w; rw [(N2_single M₁ w).2.2.2.1] at this; simpa [N2, blk] using this.symm
  have h11 : blk T 1 1 = blk T 0 0 := h33_eq_11.symm.trans h33
  have h43 : blk T 4 3 = 0 := by
    ext w; have := eq2 1 3 w; rw [(N2_single M₁ w).2.2.2.1] at this
    have h10w := LinearMap.congr_fun h10 w
    simpa [N2, blk] using this.symm.trans h10w
  have h24 : blk T 2 4 = 0 := by
    ext w; have := eq1 0 4 w; rw [(N1_single M₁ w).2.2.2.2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h34 : blk T 3 4 = 0 := by
    ext w; have := eq1 1 4 w; rw [(N1_single M₁ w).2.2.2.2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h54 : blk T 5 4 = 0 := by
    ext w; have := eq1 2 4 w; rw [(N1_single M₁ w).2.2.2.2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h64 : blk T 6 4 = 0 := by
    ext w; have := eq1 3 4 w; rw [(N1_single M₁ w).2.2.2.2.1, map_zero] at this; simpa [N1, blk] using this.symm
  have h01 : blk T 0 1 = 0 := by
    ext w; have := eq2 0 4 w; rw [(N2_single M₁ w).2.2.2.2.1] at this
    have h34w := LinearMap.congr_fun h34 w
    simpa [N2, blk] using this.trans h34w
  have h23 : blk T 2 3 = 0 := h23_eq.trans h01
  have h44 : blk T 4 4 = blk T 0 0 := by
    have h44_11 : blk T 4 4 = blk T 1 1 := by
      ext w; have := eq2 1 4 w; rw [(N2_single M₁ w).2.2.2.2.1] at this; simpa [N2, blk] using this.symm
    exact h44_11.trans h11
  have h55 : blk T 5 5 = blk T 0 0 := by
    have h55_22 : blk T 5 5 = blk T 2 2 := by
      ext w; have := eq1 2 5 w; rw [(N1_single M₁ w).2.2.2.2.2.1] at this; simpa [N1, blk] using this.symm
    exact h55_22.trans h22
  have h65 : blk T 6 5 = 0 := by
    ext w; have := eq1 3 5 w; rw [(N1_single M₁ w).2.2.2.2.2.1] at this
    have h32w := LinearMap.congr_fun h32 w
    simpa [N1, blk] using this.symm.trans h32w
  have h56 : blk T 5 6 = 0 := by
    ext w; have := eq1 2 6 w; rw [(N1_single M₁ w).2.2.2.2.2.2] at this
    have h23w := LinearMap.congr_fun h23 w
    simpa [N1, blk] using this.symm.trans h23w
  have h66 : blk T 6 6 = blk T 0 0 := by
    have h66_33 : blk T 6 6 = blk T 3 3 := by
      ext w; have := eq1 3 6 w; rw [(N1_single M₁ w).2.2.2.2.2.2] at this; simpa [N1, blk] using this.symm
    exact h66_33.trans h33
  have hcommU : ∀ w : M₁.carrier, blk T 0 0 (M₁.opU w) = M₂.opU (blk T 0 0 w) := by
    intro w
    have := eq2 4 5 w
    rw [(N2_single M₁ w).2.2.2.2.2.1] at this
    have h1' : blk T 4 4 (M₁.opU w) = M₂.opU (blk T 5 5 w) + M₂.opV (blk T 6 5 w) := by
      simpa [N2, blk] using this
    rw [h44, h55, h65, LinearMap.zero_apply, map_zero, add_zero] at h1'
    exact h1'
  have hcommV : ∀ w : M₁.carrier, blk T 0 0 (M₁.opV w) = M₂.opV (blk T 0 0 w) := by
    intro w
    have := eq2 4 6 w
    rw [(N2_single M₁ w).2.2.2.2.2.2, map_add] at this
    have h1' : blk T 4 2 w + blk T 4 4 (M₁.opV w) = M₂.opU (blk T 5 6 w) + M₂.opV (blk T 6 6 w) := by
      simpa [N2, blk] using this
    rw [h42, h44, h56, h66, LinearMap.zero_apply, map_zero, zero_add, zero_add] at h1'
    exact h1'
  refine ⟨?_, ?_, hcommU, hcommV⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [h11, h22, h33, h44, h55, h66]

private lemma blk_comp_zero_zero {M₁ M₂ M₃ : TwoEndMod}
    (S : BaseSpace M₂ →ₗ[ℚ] BaseSpace M₃) (T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂)
    (hT : IntertwineProps T) :
    blk (S.comp T) 0 0 = (blk S 0 0).comp (blk T 0 0) := by
  ext w
  show S (T (Pi.single 0 w)) 0 = blk S 0 0 (blk T 0 0 w)
  rw [eval_eq_sum_blk S (T (Pi.single 0 w)) 0]
  rw [Fin.sum_univ_seven]
  have h10 : T (Pi.single 0 w) 1 = 0 := LinearMap.congr_fun (hT.lower_zero 1 0 (by decide)) w
  have h20 : T (Pi.single 0 w) 2 = 0 := LinearMap.congr_fun (hT.lower_zero 2 0 (by decide)) w
  have h30 : T (Pi.single 0 w) 3 = 0 := LinearMap.congr_fun (hT.lower_zero 3 0 (by decide)) w
  have h40 : T (Pi.single 0 w) 4 = 0 := LinearMap.congr_fun (hT.lower_zero 4 0 (by decide)) w
  have h50 : T (Pi.single 0 w) 5 = 0 := LinearMap.congr_fun (hT.lower_zero 5 0 (by decide)) w
  have h60 : T (Pi.single 0 w) 6 = 0 := LinearMap.congr_fun (hT.lower_zero 6 0 (by decide)) w
  simp [h10, h20, h30, h40, h50, h60, blk]

private lemma cube_eq_zero_of_diag_zero {M : TwoEndMod}
    (T : BaseSpace M →ₗ[ℚ] BaseSpace M)
    (hT : IntertwineProps T) (h0 : blk T 0 0 = 0) :
    T.comp (T.comp T) = 0 := by
  have hblk_56 : ∀ (v : BaseSpace M), T v 5 = 0 ∧ T v 6 = 0 := by
    intro v
    constructor
    · rw [eval_eq_sum_blk T v 5, Fin.sum_univ_seven]
      have h50 := hT.lower_zero 5 0 (by decide)
      have h51 := hT.lower_zero 5 1 (by decide)
      have h52 := hT.lower_zero 5 2 (by decide)
      have h53 := hT.lower_zero 5 3 (by decide)
      have h54 := hT.lower_zero 5 4 (by decide)
      have h55 : blk T 5 5 = 0 := (hT.diag_eq 5).trans h0
      have h56 := hT.lower_zero 5 6 (by decide)
      simp [h50, h51, h52, h53, h54, h55, h56]
    · rw [eval_eq_sum_blk T v 6, Fin.sum_univ_seven]
      have h60 := hT.lower_zero 6 0 (by decide)
      have h61 := hT.lower_zero 6 1 (by decide)
      have h62 := hT.lower_zero 6 2 (by decide)
      have h63 := hT.lower_zero 6 3 (by decide)
      have h64 := hT.lower_zero 6 4 (by decide)
      have h65 := hT.lower_zero 6 5 (by decide)
      have h66 : blk T 6 6 = 0 := (hT.diag_eq 6).trans h0
      simp [h60, h61, h62, h63, h64, h65, h66]
  have hblk_234 : ∀ (v : BaseSpace M), v 5 = 0 → v 6 = 0 →
      T v 2 = 0 ∧ T v 3 = 0 ∧ T v 4 = 0 := by
    intro v hv5 hv6
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_eq_sum_blk T v 2, Fin.sum_univ_seven]
      have h20 := hT.lower_zero 2 0 (by decide)
      have h21 := hT.lower_zero 2 1 (by decide)
      have h22 : blk T 2 2 = 0 := (hT.diag_eq 2).trans h0
      have h23 := hT.lower_zero 2 3 (by decide)
      have h24 := hT.lower_zero 2 4 (by decide)
      simp [h20, h21, h22, h23, h24, hv5, hv6]
    · rw [eval_eq_sum_blk T v 3, Fin.sum_univ_seven]
      have h30 := hT.lower_zero 3 0 (by decide)
      have h31 := hT.lower_zero 3 1 (by decide)
      have h32 := hT.lower_zero 3 2 (by decide)
      have h33 : blk T 3 3 = 0 := (hT.diag_eq 3).trans h0
      have h34 := hT.lower_zero 3 4 (by decide)
      simp [h30, h31, h32, h33, h34, hv5, hv6]
    · rw [eval_eq_sum_blk T v 4, Fin.sum_univ_seven]
      have h40 := hT.lower_zero 4 0 (by decide)
      have h41 := hT.lower_zero 4 1 (by decide)
      have h42 := hT.lower_zero 4 2 (by decide)
      have h43 := hT.lower_zero 4 3 (by decide)
      have h44 : blk T 4 4 = 0 := (hT.diag_eq 4).trans h0
      simp [h40, h41, h42, h43, h44, hv5, hv6]
  have hblk_01 : ∀ (v : BaseSpace M), v 2 = 0 → v 3 = 0 → v 4 = 0 → v 5 = 0 → v 6 = 0 →
      T v 0 = 0 ∧ T v 1 = 0 := by
    intro v hv2 hv3 hv4 hv5 hv6
    constructor
    · rw [eval_eq_sum_blk T v 0, Fin.sum_univ_seven]
      have h01 := hT.lower_zero 0 1 (by decide)
      simp [h0, h01, hv2, hv3, hv4, hv5, hv6]
    · rw [eval_eq_sum_blk T v 1, Fin.sum_univ_seven]
      have h10 := hT.lower_zero 1 0 (by decide)
      have h11 : blk T 1 1 = 0 := (hT.diag_eq 1).trans h0
      simp [h10, h11, hv2, hv3, hv4, hv5, hv6]
  apply LinearMap.ext
  intro v
  funext i
  have h1 := hblk_56 v
  have h2 := hblk_234 (T v) h1.1 h1.2
  have h3 := hblk_56 (T v)
  have h4 := hblk_01 (T (T v)) h2.1 h2.2.1 h2.2.2 h3.1 h3.2
  have h5 := hblk_234 (T (T v)) h3.1 h3.2
  have h6 := hblk_56 (T (T v))
  fin_cases i
  · exact h4.1
  · exact h4.2
  · exact h5.1
  · exact h5.2.1
  · exact h5.2.2
  · exact h6.1
  · exact h6.2

/-! ### Step 2: Closed-form integer powers `(a • id + N)^z` for `N^3 = 0` -/

private def powNil {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℚ) (N : V →ₗ[ℚ] V) (z : ℤ) : V →ₗ[ℚ] V :=
  (a ^ z) • LinearMap.id +
    ((z : ℚ) * a ^ (z - 1)) • N +
    (((z : ℚ) * ((z : ℚ) - 1) / 2) * a ^ (z - 2)) • (N.comp N)

private lemma powNil_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℚ) (N : V →ₗ[ℚ] V) :
    powNil a N 0 = LinearMap.id := by
  ext v
  simp [powNil]

private lemma powNil_one {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℚ) (N : V →ₗ[ℚ] V) :
    powNil a N 1 = a • LinearMap.id + N := by
  ext v
  simp [powNil]

private lemma powNil_add {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℚ) (ha : a ≠ 0) (N : V →ₗ[ℚ] V) (hN3 : N.comp (N.comp N) = 0) (z₁ z₂ : ℤ) :
    powNil a N (z₁ + z₂) = (powNil a N z₁).comp (powNil a N z₂) := by
  have hN3v : ∀ v : V, N (N (N v)) = 0 := fun v => LinearMap.congr_fun hN3 v
  apply LinearMap.ext
  intro v
  simp only [powNil, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, smul_add, smul_smul, hN3v, map_zero, smul_zero, add_zero]
  have h0 : a ^ (z₁ + z₂) = a ^ z₂ * a ^ z₁ := by rw [zpow_add₀ ha, mul_comm]
  have h1 : a ^ z₂ * a ^ (z₁ - 1) = a ^ (z₁ + z₂ - 1) := by
    rw [← zpow_add₀ ha]; congr 1; omega
  have h1' : a ^ (z₂ - 1) * a ^ z₁ = a ^ (z₁ + z₂ - 1) := by
    rw [← zpow_add₀ ha]; congr 1; omega
  have h2a : a ^ z₂ * a ^ (z₁ - 2) = a ^ (z₁ + z₂ - 2) := by
    rw [← zpow_add₀ ha]; congr 1; omega
  have h2b : a ^ (z₂ - 1) * a ^ (z₁ - 1) = a ^ (z₁ + z₂ - 2) := by
    rw [← zpow_add₀ ha]; congr 1; omega
  have h2c : a ^ (z₂ - 2) * a ^ z₁ = a ^ (z₁ + z₂ - 2) := by
    rw [← zpow_add₀ ha]; congr 1; omega
  have c1 : ((z₁ + z₂ : ℤ) : ℚ) * a ^ (z₁ + z₂ - 1) =
      a ^ z₂ * ((z₁ : ℚ) * a ^ (z₁ - 1)) + ((z₂ : ℚ) * a ^ (z₂ - 1)) * a ^ z₁ := by
    have t1 : a ^ z₂ * ((z₁ : ℚ) * a ^ (z₁ - 1)) = (z₁ : ℚ) * a ^ (z₁ + z₂ - 1) := by
      rw [← h1]; ring
    have t2 : ((z₂ : ℚ) * a ^ (z₂ - 1)) * a ^ z₁ = (z₂ : ℚ) * a ^ (z₁ + z₂ - 1) := by
      rw [← h1']; ring
    rw [t1, t2]
    push_cast
    ring
  have c2 : (((z₁ + z₂ : ℤ) : ℚ) * (((z₁ + z₂ : ℤ) : ℚ) - 1) / 2) * a ^ (z₁ + z₂ - 2) =
      a ^ z₂ * (((z₁ : ℚ) * ((z₁ : ℚ) - 1) / 2) * a ^ (z₁ - 2)) +
      ((z₂ : ℚ) * a ^ (z₂ - 1)) * ((z₁ : ℚ) * a ^ (z₁ - 1)) +
      (((z₂ : ℚ) * ((z₂ : ℚ) - 1) / 2) * a ^ (z₂ - 2)) * a ^ z₁ := by
    have t1 : a ^ z₂ * (((z₁ : ℚ) * ((z₁ : ℚ) - 1) / 2) * a ^ (z₁ - 2)) =
        ((z₁ : ℚ) * ((z₁ : ℚ) - 1) / 2) * a ^ (z₁ + z₂ - 2) := by
      rw [← h2a]; ring
    have t2 : ((z₂ : ℚ) * a ^ (z₂ - 1)) * ((z₁ : ℚ) * a ^ (z₁ - 1)) =
        (z₁ : ℚ) * (z₂ : ℚ) * a ^ (z₁ + z₂ - 2) := by
      rw [← h2b]; ring
    have t3 : (((z₂ : ℚ) * ((z₂ : ℚ) - 1) / 2) * a ^ (z₂ - 2)) * a ^ z₁ =
        ((z₂ : ℚ) * ((z₂ : ℚ) - 1) / 2) * a ^ (z₁ + z₂ - 2) := by
      rw [← h2c]; ring
    rw [t1, t2, t3]
    push_cast
    ring
  rw [h0, c1, c2]
  simp only [add_smul]
  abel

private lemma powNil_comm {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a b : ℚ) (N₁ N₂ : V →ₗ[ℚ] V) (hcomm : N₁.comp N₂ = N₂.comp N₁) (z₁ z₂ : ℤ) :
    (powNil a N₁ z₁).comp (powNil b N₂ z₂) = (powNil b N₂ z₂).comp (powNil a N₁ z₁) := by
  have hc : ∀ v : V, N₁ (N₂ v) = N₂ (N₁ v) := fun v => LinearMap.congr_fun hcomm v
  apply LinearMap.ext
  intro v
  simp only [powNil, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, smul_add, smul_smul, hc]
  have h1 : ∀ (x y : ℚ) (u : V), (x * y) • u = (y * x) • u := fun x y u => by rw [mul_comm]
  simp only [h1]
  abel

/-! ### Step 3: Base representation of `(ℤ^d)^m` and induced representation of `ℤ^d ≀ S_m` -/

private def scalarProd {m : ℕ} (c : Fin m → ℤ) : ℚ :=
  ∏ j : Fin m, if 2 ≤ j.val then ((j.val + 2 : ℚ)) ^ (c j) else 1

private lemma scalarProd_zero {m : ℕ} : scalarProd (0 : Fin m → ℤ) = 1 := by
  simp [scalarProd]

private lemma scalarProd_add {m : ℕ} (c₁ c₂ : Fin m → ℤ) :
    scalarProd (c₁ + c₂) = scalarProd c₁ * scalarProd c₂ := by
  simp only [scalarProd, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hj
  · exact zpow_add₀ (by positivity) (c₁ j) (c₂ j)
  · simp

private def rhoBase {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) (c : Fin m → ℤ) :
    BaseSpace M →ₗ[ℚ] BaseSpace M :=
  (scalarProd c) • ((powNil 2 (N1 M) (c ⟨0, by omega⟩)).comp
    (powNil 3 (N2 M) (c ⟨1, by omega⟩)))

private lemma rhoBase_zero {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) :
    rhoBase hm M 0 = LinearMap.id := by
  simp [rhoBase, scalarProd_zero, powNil_zero]

private lemma rhoBase_add {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) (c₁ c₂ : Fin m → ℤ) :
    rhoBase hm M (c₁ + c₂) = (rhoBase hm M c₁).comp (rhoBase hm M c₂) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  simp only [rhoBase, Pi.add_apply, scalarProd_add]
  rw [powNil_add 2 h2 (N1 M) (N1_cube M), powNil_add 3 h3 (N2 M) (N2_cube M)]
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  congr 1
  calc ((powNil 2 (N1 M) (c₁ ⟨0, by omega⟩)).comp (powNil 2 (N1 M) (c₂ ⟨0, by omega⟩))).comp
        ((powNil 3 (N2 M) (c₁ ⟨1, by omega⟩)).comp (powNil 3 (N2 M) (c₂ ⟨1, by omega⟩)))
      = (powNil 2 (N1 M) (c₁ ⟨0, by omega⟩)).comp
          (((powNil 2 (N1 M) (c₂ ⟨0, by omega⟩)).comp (powNil 3 (N2 M) (c₁ ⟨1, by omega⟩))).comp
            (powNil 3 (N2 M) (c₂ ⟨1, by omega⟩))) := by simp [LinearMap.comp_assoc]
    _ = (powNil 2 (N1 M) (c₁ ⟨0, by omega⟩)).comp
          (((powNil 3 (N2 M) (c₁ ⟨1, by omega⟩)).comp (powNil 2 (N1 M) (c₂ ⟨0, by omega⟩))).comp
            (powNil 3 (N2 M) (c₂ ⟨1, by omega⟩))) := by
        rw [powNil_comm 2 3 (N1 M) (N2 M) (N1_comp_N2 M)]
    _ = ((powNil 2 (N1 M) (c₁ ⟨0, by omega⟩)).comp (powNil 3 (N2 M) (c₁ ⟨1, by omega⟩))).comp
          ((powNil 2 (N1 M) (c₂ ⟨0, by omega⟩)).comp (powNil 3 (N2 M) (c₂ ⟨1, by omega⟩))) := by
        simp [LinearMap.comp_assoc]

private lemma rhoBase_single_zero {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) :
    rhoBase hm M (Pi.single ⟨0, by omega⟩ 1) = (2 : ℚ) • LinearMap.id + N1 M := by
  have hs : scalarProd (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℤ)) = 1 := by
    simp only [scalarProd]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with hj
    · have hne : j ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · rfl
  simp [rhoBase, hs, powNil_one, powNil_zero]

private lemma rhoBase_single_one {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) :
    rhoBase hm M (Pi.single ⟨1, by omega⟩ 1) = (3 : ℚ) • LinearMap.id + N2 M := by
  have hs : scalarProd (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℤ)) = 1 := by
    simp only [scalarProd]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with hj
    · have hne : j ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · rfl
  simp [rhoBase, hs, powNil_one, powNil_zero]

private lemma rhoBase_single_ge_two {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) (k : Fin m)
    (hk : 2 ≤ k.val) :
    rhoBase hm M (Pi.single k 1) = ((k.val + 2 : ℚ)) • LinearMap.id := by
  have hs : scalarProd (Pi.single k (1 : ℤ)) = (k.val + 2 : ℚ) := by
    simp only [scalarProd]
    rw [Finset.prod_eq_single k]
    · simp [hk]
    · intro j _ hjk
      split_ifs with hj
      · simp [Pi.single_eq_of_ne hjk]
      · rfl
    · intro hk'; exact (hk' (Finset.mem_univ k)).elim
  have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [rhoBase, hs, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, powNil_zero]

private abbrev IndSpace (m : ℕ) (M : TwoEndMod) : Type :=
  Equiv.Perm (Fin m) → BaseSpace M

private def coord0 {d : ℕ} (hd : 1 ≤ d) (g : Multiplicative (Fin d → ℤ)) : ℤ :=
  Multiplicative.toAdd g ⟨0, hd⟩

private lemma coord0_one {d : ℕ} (hd : 1 ≤ d) : coord0 hd 1 = 0 := rfl

private lemma coord0_mul {d : ℕ} (hd : 1 ≤ d) (g₁ g₂ : Multiplicative (Fin d → ℤ)) :
    coord0 hd (g₁ * g₂) = coord0 hd g₁ + coord0 hd g₂ := rfl

private def indAction {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod)
    (x : WreathProd (Multiplicative (Fin d → ℤ)) m) :
    IndSpace m M →ₗ[ℚ] IndSpace m M where
  toFun φ τ := rhoBase hm M (fun j => coord0 hd (x.base (τ j))) (φ (x.perm⁻¹ * τ))
  map_add' φ ψ := by funext τ; simp [map_add]
  map_smul' c φ := by funext τ; simp [map_smul]

private def indRho {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod) :
    WreathProd (Multiplicative (Fin d → ℤ)) m →* (IndSpace m M →ₗ[ℚ] IndSpace m M) where
  toFun := indAction hd hm M
  map_one' := by
    apply LinearMap.ext
    intro φ
    funext τ i
    have h0 : (fun j : Fin m =>
        coord0 hd ((1 : WreathProd (Multiplicative (Fin d → ℤ)) m).base (τ j))) = 0 := by
      funext j; exact coord0_one hd
    change rhoBase hm M (fun j =>
      coord0 hd ((1 : WreathProd (Multiplicative (Fin d → ℤ)) m).base (τ j)))
      (φ ((1 : Equiv.Perm (Fin m))⁻¹ * τ)) i = φ τ i
    rw [h0, rhoBase_zero]
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro φ
    funext τ i
    have hadd : (fun j : Fin m => coord0 hd ((x * y).base (τ j))) =
        (fun j => coord0 hd (x.base (τ j))) + (fun j => coord0 hd (y.base ((x.perm⁻¹ * τ) j))) := by
      funext j
      change coord0 hd (x.base (τ j) * y.base (x.perm⁻¹ (τ j))) =
        coord0 hd (x.base (τ j)) + coord0 hd (y.base ((x.perm⁻¹ * τ) j))
      rw [coord0_mul]
      rfl
    have hperm : (x * y).perm⁻¹ * τ = y.perm⁻¹ * (x.perm⁻¹ * τ) := by
      change (x.perm * y.perm)⁻¹ * τ = y.perm⁻¹ * (x.perm⁻¹ * τ)
      rw [mul_inv_rev, mul_assoc]
    change rhoBase hm M (fun j => coord0 hd ((x * y).base (τ j))) (φ ((x * y).perm⁻¹ * τ)) i =
      rhoBase hm M (fun j => coord0 hd (x.base (τ j)))
        (rhoBase hm M (fun j => coord0 hd (y.base ((x.perm⁻¹ * τ) j)))
          (φ (y.perm⁻¹ * (x.perm⁻¹ * τ)))) i
    rw [hadd, rhoBase_add, hperm]
    rfl

def Φ {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod) :
    GroupRep (WreathProd (Multiplicative (Fin d → ℤ)) m) where
  carrier := IndSpace m M
  addCommGroup := inferInstance
  module := inferInstance
  rho := indRho hd hm M

/-! ### Step 4: Equivariant maps between induced representations are block-diagonal -/

private def genElem {d m : ℕ} (hd : 1 ≤ d) (i : Fin m) :
    WreathProd (Multiplicative (Fin d → ℤ)) m where
  base k := if k = i then Multiplicative.ofAdd (Pi.single ⟨0, hd⟩ 1) else 1
  perm := 1

private lemma indRho_genElem {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod)
    (i : Fin m) (φ : IndSpace m M) (τ : Equiv.Perm (Fin m)) :
    (Φ hd hm M).rho (genElem hd i) φ τ =
      rhoBase hm M (Pi.single (τ⁻¹ i) 1) (φ τ) := by
  have hfun : (fun j : Fin m => coord0 hd ((genElem hd i).base (τ j))) =
      Pi.single (τ⁻¹ i) 1 := by
    funext j
    simp only [genElem, coord0, Pi.single_apply]
    by_cases hj : j = τ⁻¹ i
    · subst hj
      simp
    · have hne : τ j ≠ i := fun h => hj (by rw [← h]; simp)
      have hj' : j ≠ τ.symm i := hj
      simp [hne, hj']
  change rhoBase hm M (fun j => coord0 hd ((genElem hd i).base (τ j)))
    (φ ((genElem hd i).perm⁻¹ * τ)) = rhoBase hm M (Pi.single (τ⁻¹ i) 1) (φ τ)
  rw [hfun]
  have hp : (genElem hd i).perm⁻¹ * τ = τ := by simp [genElem]
  rw [hp]

private def permElem {d m : ℕ} (π : Equiv.Perm (Fin m)) :
    WreathProd (Multiplicative (Fin d → ℤ)) m where
  base _ := 1
  perm := π

private lemma indRho_permElem {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod)
    (π : Equiv.Perm (Fin m)) (φ : IndSpace m M) (τ : Equiv.Perm (Fin m)) :
    (Φ hd hm M).rho (permElem π) φ τ = φ (π⁻¹ * τ) := by
  have hfun : (fun j : Fin m => coord0 hd ((permElem π).base (τ j))) = 0 := by
    funext j; exact coord0_one hd
  change rhoBase hm M (fun j => coord0 hd ((permElem π).base (τ j))) (φ (π⁻¹ * τ)) = φ (π⁻¹ * τ)
  rw [hfun, rhoBase_zero]
  rfl

private lemma rhoBase_single_shift_cube_zero {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod) (k : Fin m) :
    (rhoBase hm M (Pi.single k 1) - ((k.val + 2 : ℚ)) • LinearMap.id).comp
      ((rhoBase hm M (Pi.single k 1) - ((k.val + 2 : ℚ)) • LinearMap.id).comp
        (rhoBase hm M (Pi.single k 1) - ((k.val + 2 : ℚ)) • LinearMap.id)) = 0 := by
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
    rw [hk, rhoBase_single_zero]
    have hsub : (2 : ℚ) • LinearMap.id + N1 M - (((0 : ℕ) + 2 : ℚ)) • LinearMap.id = N1 M := by
      apply LinearMap.ext; intro v; funext i; simp
    rw [hsub]
    exact N1_cube M
  · by_cases h1 : k.val = 1
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk, rhoBase_single_one]
      have hsub : (3 : ℚ) • LinearMap.id + N2 M - (((1 : ℕ) + 2 : ℚ)) • LinearMap.id = N2 M := by
        apply LinearMap.ext; intro v; funext i; norm_num
      rw [hsub]
      exact N2_cube M
    · have hk : 2 ≤ k.val := by omega
      rw [rhoBase_single_ge_two hm M k hk, sub_self]
      simp

private lemma shift_injective_of_ne {m : ℕ} (hm : 2 ≤ m) (M : TwoEndMod)
    (k : Fin m) (a : ℚ) (ha : a ≠ (k.val + 2 : ℚ)) :
    Function.Injective
      (rhoBase hm M (Pi.single k 1) - (a • LinearMap.id : BaseSpace M →ₗ[ℚ] BaseSpace M)) := by
  set D : BaseSpace M →ₗ[ℚ] BaseSpace M :=
    rhoBase hm M (Pi.single k 1) - ((k.val + 2 : ℚ)) • LinearMap.id
  set c : ℚ := (k.val + 2 : ℚ) - a
  have hc : c ≠ 0 := sub_ne_zero.mpr ha.symm
  have hD3 : ∀ v : BaseSpace M, D (D (D v)) = 0 := fun v =>
    LinearMap.congr_fun (rhoBase_single_shift_cube_zero hm M k) v
  have hdecomp : rhoBase hm M (Pi.single k 1) - a • LinearMap.id = c • LinearMap.id + D := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [D, c, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [sub_smul]
    abel
  intro v₁ v₂ hEq
  apply sub_eq_zero.mp
  set v : BaseSpace M := v₁ - v₂
  have hv : (c • (LinearMap.id : BaseSpace M →ₗ[ℚ] BaseSpace M) + D) v = 0 := by
    rw [← hdecomp, map_sub, hEq, sub_self]
  have hv1 : c • v = - D v := by
    have : c • v + D v = 0 := by simpa using hv
    exact eq_neg_of_add_eq_zero_left this
  have hv2 : (c * c) • v = D (D v) := by
    calc (c * c) • v = c • (c • v) := mul_smul c c v
      _ = c • (- D v) := by rw [hv1]
      _ = - (c • D v) := smul_neg c (D v)
      _ = - D (c • v) := by rw [map_smul]
      _ = - D (- D v) := by rw [hv1]
      _ = D (D v) := by rw [map_neg, neg_neg]
  have hv3 : (c * c * c) • v = 0 := by
    calc (c * c * c) • v = c • ((c * c) • v) := by rw [mul_comm (c * c) c, mul_smul]
      _ = c • D (D v) := by rw [hv2]
      _ = D (D (c • v)) := by rw [map_smul, map_smul]
      _ = D (D (- D v)) := by rw [hv1]
      _ = - D (D (D v)) := by rw [map_neg, map_neg]
      _ = 0 := by rw [hD3 v, neg_zero]
  have hc3 : c * c * c ≠ 0 := mul_ne_zero (mul_ne_zero hc hc) hc
  exact (smul_eq_zero.mp hv3).resolve_left hc3

private lemma equivariant_block_diag {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {M₁ M₂ : TwoEndMod}
    (F : IndSpace m M₁ →ₗ[ℚ] IndSpace m M₂)
    (heq : ∀ (x : WreathProd (Multiplicative (Fin d → ℤ)) m) (φ : IndSpace m M₁),
      F ((Φ hd hm M₁).rho x φ) = (Φ hd hm M₂).rho x (F φ)) :
    ∃ T : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂,
      T.comp (N1 M₁) = (N1 M₂).comp T ∧
      T.comp (N2 M₁) = (N2 M₂).comp T ∧
      ∀ (φ : IndSpace m M₁) (σ : Equiv.Perm (Fin m)), F φ σ = T (φ σ) := by
  let blkF : Equiv.Perm (Fin m) → BaseSpace M₁ →ₗ[ℚ] BaseSpace M₂ := fun τ =>
    { toFun := fun v => F (Pi.single 1 v) τ
      map_add' := fun u v => by simp [Pi.single_add, map_add]
      map_smul' := fun c v => by simp [Pi.single_smul, map_smul] }
  have hsingle_perm : ∀ (π σ : Equiv.Perm (Fin m)) (v : BaseSpace M₁),
      (Φ hd hm M₁).rho (permElem π) (Pi.single σ v) = Pi.single (π * σ) v := by
    intro π σ v
    funext τ
    rw [indRho_permElem]
    by_cases h : τ = π * σ
    · subst h; simp
    · have hne : π⁻¹ * τ ≠ σ := fun h' => h (by rw [← h', mul_inv_cancel_left])
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  have hF_single : ∀ (σ τ : Equiv.Perm (Fin m)) (v : BaseSpace M₁),
      F (Pi.single σ v) τ = blkF (σ⁻¹ * τ) v := by
    intro σ τ v
    have h1 : Pi.single σ v = (Φ hd hm M₁).rho (permElem σ) (Pi.single 1 v) := by
      rw [hsingle_perm, mul_one]
    rw [h1, heq, indRho_permElem]
    rfl
  have hblkF_gen : ∀ (τ : Equiv.Perm (Fin m)) (i : Fin m),
      (blkF τ).comp (rhoBase hm M₁ (Pi.single i 1)) =
        (rhoBase hm M₂ (Pi.single (τ⁻¹ i) 1)).comp (blkF τ) := by
    intro τ i
    apply LinearMap.ext
    intro v
    funext k
    have h1 : (Φ hd hm M₁).rho (genElem hd i) (Pi.single 1 v) =
        Pi.single 1 (rhoBase hm M₁ (Pi.single i 1) v) := by
      funext σ
      rw [indRho_genElem]
      by_cases hσ : σ = 1
      · subst hσ; simp
      · simp [Pi.single_eq_of_ne hσ]
    have h2 := congrFun (heq (genElem hd i) (Pi.single 1 v)) τ
    rw [h1, indRho_genElem] at h2
    exact congrFun h2 k
  have hblkF_off : ∀ (τ : Equiv.Perm (Fin m)), τ ≠ 1 → blkF τ = 0 := by
    intro τ hτ
    have hτinv : τ⁻¹ ≠ 1 := fun h => hτ (inv_eq_one.mp h)
    have hex : ∃ i : Fin m, τ⁻¹ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hτinv (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    set D₁ : BaseSpace M₁ →ₗ[ℚ] BaseSpace M₁ :=
      rhoBase hm M₁ (Pi.single i 1) - ((i.val + 2 : ℚ)) • LinearMap.id
    set E₂ : BaseSpace M₂ →ₗ[ℚ] BaseSpace M₂ :=
      rhoBase hm M₂ (Pi.single (τ⁻¹ i) 1) - ((i.val + 2 : ℚ)) • LinearMap.id
    have hcomm : (blkF τ).comp D₁ = E₂.comp (blkF τ) := by
      simp only [D₁, E₂, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul,
        LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp, hblkF_gen τ i]
    have hD1_cube : D₁.comp (D₁.comp D₁) = 0 := rhoBase_single_shift_cube_zero hm M₁ i
    have hcube : E₂.comp (E₂.comp (E₂.comp (blkF τ))) = 0 := by
      calc E₂.comp (E₂.comp (E₂.comp (blkF τ)))
          = E₂.comp (E₂.comp ((blkF τ).comp D₁)) := by rw [← hcomm]
        _ = E₂.comp ((E₂.comp (blkF τ)).comp D₁) := by rw [LinearMap.comp_assoc]
        _ = E₂.comp (((blkF τ).comp D₁).comp D₁) := by rw [← hcomm]
        _ = ((E₂.comp (blkF τ)).comp D₁).comp D₁ := by simp [LinearMap.comp_assoc]
        _ = (((blkF τ).comp D₁).comp D₁).comp D₁ := by rw [← hcomm]
        _ = (blkF τ).comp (D₁.comp (D₁.comp D₁)) := by simp [LinearMap.comp_assoc]
        _ = 0 := by rw [hD1_cube, LinearMap.comp_zero]
    have hne_val : ((i.val + 2 : ℚ)) ≠ (((τ⁻¹ i).val + 2 : ℚ)) := by
      intro heq_q
      have hnat_q : (i.val : ℚ) = ((τ⁻¹ i).val : ℚ) := add_right_cancel heq_q
      have hnat : i.val = (τ⁻¹ i).val := Nat.cast_injective hnat_q
      exact hi (Fin.ext hnat.symm)
    have hinj : Function.Injective E₂ := shift_injective_of_ne hm M₂ (τ⁻¹ i) _ hne_val
    apply LinearMap.ext
    intro v
    funext k
    have h3 : E₂ (E₂ (E₂ (blkF τ v))) = 0 := LinearMap.congr_fun hcube v
    have h2 : E₂ (E₂ (blkF τ v)) = 0 := hinj (by rw [h3, map_zero])
    have h1 : E₂ (blkF τ v) = 0 := hinj (by rw [h2, map_zero])
    have h0 : blkF τ v = 0 := hinj (by rw [h1, map_zero])
    exact congrFun h0 k
  refine ⟨blkF 1, ?_, ?_, ?_⟩
  · have h0 := hblkF_gen 1 ⟨0, by omega⟩
    simp only [inv_one, Equiv.Perm.coe_one, id_eq, rhoBase_single_zero] at h0
    apply LinearMap.ext
    intro v
    funext k
    have := congrFun (LinearMap.congr_fun h0 v) k
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at this
    exact add_left_cancel this
  · have h1 := hblkF_gen 1 ⟨1, by omega⟩
    simp only [inv_one, Equiv.Perm.coe_one, id_eq, rhoBase_single_one] at h1
    apply LinearMap.ext
    intro v
    funext k
    have := congrFun (LinearMap.congr_fun h1 v) k
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at this
    exact add_left_cancel this
  · intro φ σ
    have hφ : φ = ∑ τ : Equiv.Perm (Fin m), Pi.single τ (φ τ) := by
      funext τ'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hφ]
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single σ]
    · rw [hF_single, inv_mul_cancel]
    · intro τ _ hτσ
      rw [hF_single]
      have hne : τ⁻¹ * σ ≠ 1 := fun h => hτσ (by
        have := congrArg (τ * ·) h
        simp only [mul_inv_cancel_left, mul_one] at this
        exact this.symm)
      rw [hblkF_off _ hne, LinearMap.zero_apply]
    · intro hσ'; exact (hσ' (Finset.mem_univ σ)).elim

/-! ### Step 5: Main wildness properties (finite-dimensionality, indecomposability, isomorphism) -/

lemma phi_finite {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod)
    (hfin : Module.Finite ℚ M.carrier) :
    Module.Finite ℚ (Φ hd hm M).carrier := by
  have : Module.Finite ℚ M.carrier := hfin
  have : Module.Finite ℚ (BaseSpace M) := Module.Finite.pi
  exact Module.Finite.pi

lemma phi_indecomposable {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M : TwoEndMod)
    (hind : IsIndecomposableTwoEnd M) :
    IsIndecomposableRep (Φ hd hm M) := by
  refine ⟨?_, ?_⟩
  · rcases hind.1 with ⟨w₁, w₂, hne⟩
    refine ⟨fun _ _ => w₁, fun _ _ => w₂, fun h => hne ?_⟩
    exact congrFun (congrFun h 1) 0
  · intro A B hAB
    let Psub : (Φ hd hm M).carrier →ₗ[ℚ] A.sub := Submodule.projectionOnto A.sub B.sub hAB
    let P : (Φ hd hm M).carrier →ₗ[ℚ] (Φ hd hm M).carrier := A.sub.subtype.comp Psub
    have hP_mem : ∀ v : (Φ hd hm M).carrier, P v ∈ A.sub := fun v => (Psub v).2
    have hP_A : ∀ {v : (Φ hd hm M).carrier}, v ∈ A.sub → P v = v := fun {v} hv => by
      change ((A.sub.projectionOnto B.sub hAB) (⟨v, hv⟩ : A.sub) : (Φ hd hm M).carrier) = v
      rw [Submodule.projectionOnto_apply_left hAB ⟨v, hv⟩]
    have hP_B : ∀ {v : (Φ hd hm M).carrier}, v ∈ B.sub → P v = 0 := fun {v} hv => by
      change ((A.sub.projectionOnto B.sub hAB) (⟨v, hv⟩ : B.sub) : (Φ hd hm M).carrier) = 0
      rw [Submodule.projectionOnto_apply_right hAB ⟨v, hv⟩]
      rfl
    have hP_idem : P.comp P = P := LinearMap.ext fun v => hP_A (hP_mem v)
    have hP_eq_carrier : ∀ (x : WreathProd (Multiplicative (Fin d → ℤ)) m) (φ : (Φ hd hm M).carrier),
        P ((Φ hd hm M).rho x φ) = (Φ hd hm M).rho x (P φ) := by
      intro x φ
      have hdecomp : φ = P φ + (φ - P φ) := (add_sub_cancel _ _).symm
      have hA_mem : P φ ∈ A.sub := hP_mem φ
      have hB_mem : φ - P φ ∈ B.sub := by
        have htop : φ ∈ A.sub ⊔ B.sub := by
          rw [hAB.sup_eq_top]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
        have hPa : P φ = a := by
          rw [← hab, map_add, hP_A ha, hP_B hb, add_zero]
        have hsub : φ - P φ = b := by
          rw [hPa, ← hab, add_sub_cancel_left]
        rw [hsub]
        exact hb
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add, hP_A (A.inv x hA_mem), hP_B (B.inv x hB_mem), add_zero]
    let P' : IndSpace m M →ₗ[ℚ] IndSpace m M :=
      { toFun := P
        map_add' := fun u v => P.map_add u v
        map_smul' := fun c u => P.map_smul c u }
    rcases equivariant_block_diag hd hm P' hP_eq_carrier with ⟨T, hT1, hT2, hP_blk⟩
    have hT_idem : T.comp T = T := by
      apply LinearMap.ext
      intro v
      calc T (T v) = P' (P' (Pi.single (1 : Equiv.Perm (Fin m)) v)) 1 := by
            rw [hP_blk, hP_blk, Pi.single_eq_same]
        _ = P' (Pi.single (1 : Equiv.Perm (Fin m)) v) 1 := by
            exact congrFun (LinearMap.congr_fun hP_idem (Pi.single (1 : Equiv.Perm (Fin m)) v)) 1
        _ = T v := by rw [hP_blk, Pi.single_eq_same]
    have hT_props : IntertwineProps T := intertwine_structure T hT1 hT2
    let f : M.carrier →ₗ[ℚ] M.carrier := blk T 0 0
    have hf_idem : f.comp f = f := by
      calc f.comp f = blk (T.comp T) 0 0 := (blk_comp_zero_zero T T hT_props).symm
        _ = blk T 0 0 := by rw [hT_idem]
    let subImg : TwoEndSubmod M :=
      { sub := LinearMap.range f
        invU := by
          rintro _ ⟨w, rfl⟩
          exact ⟨M.opU w, hT_props.commU w⟩
        invV := by
          rintro _ ⟨w, rfl⟩
          exact ⟨M.opV w, hT_props.commV w⟩ }
    let subKer : TwoEndSubmod M :=
      { sub := LinearMap.ker f
        invU := by
          intro w hw
          rw [LinearMap.mem_ker] at hw ⊢
          rw [hT_props.commU, hw, map_zero]
        invV := by
          intro w hw
          rw [LinearMap.mem_ker] at hw ⊢
          rw [hT_props.commV, hw, map_zero] }
    have hcompl : IsCompl subImg.sub subKer.sub := by
      constructor
      · rw [disjoint_iff]
        ext w
        simp only [Submodule.mem_inf, Submodule.mem_bot, subImg, subKer, LinearMap.mem_range,
          LinearMap.mem_ker]
        constructor
        · rintro ⟨⟨u, rfl⟩, hfu⟩
          have := LinearMap.congr_fun hf_idem u
          simpa [LinearMap.comp_apply, hfu] using this.symm
        · rintro rfl
          exact ⟨⟨0, map_zero f⟩, map_zero f⟩
      · rw [codisjoint_iff]
        ext w
        simp only [Submodule.mem_top, iff_true]
        rw [Submodule.mem_sup]
        refine ⟨f w, ⟨w, rfl⟩, w - f w, ?_, add_sub_cancel _ _⟩
        change f (w - f w) = 0
        rw [map_sub]
        have := LinearMap.congr_fun hf_idem w
        simp only [LinearMap.comp_apply] at this
        rw [this, sub_self]
    rcases hind.2 subImg subKer hcompl with hImg_bot | hKer_bot
    · left
      have hf0 : f = 0 := by
        ext w
        have : f w ∈ (⊥ : Submodule ℚ M.carrier) := hImg_bot ▸ ⟨w, rfl⟩
        exact (Submodule.mem_bot ℚ).mp this
      have hT3 : T.comp (T.comp T) = 0 := cube_eq_zero_of_diag_zero T hT_props hf0
      have hT0 : T = 0 := by
        calc T = T.comp T := hT_idem.symm
          _ = T.comp (T.comp T) := congrArg (T.comp) hT_idem.symm
          _ = 0 := hT3
      ext φ
      simp only [Submodule.mem_bot]
      constructor
      · intro hφ
        have hPφ := hP_A hφ
        funext σ
        have h1 : P' φ σ = φ σ := congrFun hPφ σ
        rw [hP_blk φ σ, hT0, LinearMap.zero_apply] at h1
        exact h1.symm
      · rintro rfl; exact A.sub.zero_mem
    · right
      have hfid : f = LinearMap.id := by
        ext w
        have hker : w - f w ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub]
          have := LinearMap.congr_fun hf_idem w
          simp only [LinearMap.comp_apply] at this
          rw [this, sub_self]
        have : w - f w ∈ (⊥ : Submodule ℚ M.carrier) := hKer_bot ▸ hker
        exact (sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp this)).symm
      let S : BaseSpace M →ₗ[ℚ] BaseSpace M := LinearMap.id - T
      have hS1 : S.comp (N1 M) = (N1 M).comp S := by
        simp [S, LinearMap.sub_comp, LinearMap.comp_sub, hT1]
      have hS2 : S.comp (N2 M) = (N2 M).comp S := by
        simp [S, LinearMap.sub_comp, LinearMap.comp_sub, hT2]
      have hS_props : IntertwineProps S := intertwine_structure S hS1 hS2
      have hS00 : blk S 0 0 = 0 := by
        ext w
        change w - f w = 0
        rw [hfid, LinearMap.id_apply, sub_self]
      have hS_idem : S.comp S = S := by
        simp only [S, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_id, LinearMap.id_comp,
          hT_idem]
        apply LinearMap.ext
        intro v
        funext i
        simp
      have hS3 : S.comp (S.comp S) = 0 := cube_eq_zero_of_diag_zero S hS_props hS00
      have hS0 : S = 0 := by
        calc S = S.comp S := hS_idem.symm
          _ = S.comp (S.comp S) := congrArg (S.comp) hS_idem.symm
          _ = 0 := hS3
      have hTid : T = LinearMap.id := (sub_eq_zero.mp hS0).symm
      ext φ
      simp only [Submodule.mem_bot]
      constructor
      · intro hφ
        have hPφ := hP_B hφ
        funext σ
        have h1 : P' φ σ = 0 := congrFun hPφ σ
        rw [hP_blk φ σ, hTid, LinearMap.id_apply] at h1
        exact h1
      · rintro rfl; exact B.sub.zero_mem

lemma phi_iso_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (M₁ M₂ : TwoEndMod) :
    Nonempty (RepIso (Φ hd hm M₁) (Φ hd hm M₂)) ↔ Nonempty (TwoEndIso M₁ M₂) := by
  constructor
  · rintro ⟨e⟩
    let e1 : IndSpace m M₁ →ₗ[ℚ] IndSpace m M₂ :=
      { toFun := e.toLinearEquiv
        map_add' := fun u v => e.toLinearEquiv.map_add u v
        map_smul' := fun c u => e.toLinearEquiv.map_smul c u }
    let e2 : IndSpace m M₂ →ₗ[ℚ] IndSpace m M₁ :=
      { toFun := e.toLinearEquiv.symm
        map_add' := fun u v => e.toLinearEquiv.symm.map_add u v
        map_smul' := fun c u => e.toLinearEquiv.symm.map_smul c u }
    have heq1 : ∀ (x : WreathProd (Multiplicative (Fin d → ℤ)) m) (φ : IndSpace m M₁),
        e1 ((Φ hd hm M₁).rho x φ) = (Φ hd hm M₂).rho x (e1 φ) := e.equivariant
    have heq2 : ∀ (x : WreathProd (Multiplicative (Fin d → ℤ)) m) (ψ : IndSpace m M₂),
        e2 ((Φ hd hm M₂).rho x ψ) = (Φ hd hm M₁).rho x (e2 ψ) := by
      intro x ψ
      let ψ' : (Φ hd hm M₂).carrier := ψ
      apply e.toLinearEquiv.injective
      change e.toLinearEquiv (e.toLinearEquiv.symm ((Φ hd hm M₂).rho x ψ')) =
        e.toLinearEquiv ((Φ hd hm M₁).rho x (e.toLinearEquiv.symm ψ'))
      rw [e.toLinearEquiv.apply_symm_apply, e.equivariant, e.toLinearEquiv.apply_symm_apply]
    rcases equivariant_block_diag hd hm e1 heq1 with ⟨T₁, hT₁1, hT₁2, hblk1⟩
    rcases equivariant_block_diag hd hm e2 heq2 with ⟨T₂, hT₂1, hT₂2, hblk2⟩
    have hP₁ : IntertwineProps T₁ := intertwine_structure T₁ hT₁1 hT₁2
    have hP₂ : IntertwineProps T₂ := intertwine_structure T₂ hT₂1 hT₂2
    have hT21 : T₂.comp T₁ = LinearMap.id := by
      apply LinearMap.ext
      intro v
      let s : IndSpace m M₁ := fun _ => v
      have hs : s 1 = v := rfl
      calc T₂ (T₁ v) = e2 (e1 s) 1 := by rw [hblk2, hblk1, hs]
        _ = s 1 := by exact congrFun (e.toLinearEquiv.symm_apply_apply s) 1
        _ = v := hs
    have hT12 : T₁.comp T₂ = LinearMap.id := by
      apply LinearMap.ext
      intro v
      let s : IndSpace m M₂ := fun _ => v
      have hs : s 1 = v := rfl
      calc T₁ (T₂ v) = e1 (e2 s) 1 := by rw [hblk1, hblk2, hs]
        _ = s 1 := by exact congrFun (e.toLinearEquiv.apply_symm_apply s) 1
        _ = v := hs
    have hgf : (blk T₂ 0 0).comp (blk T₁ 0 0) = LinearMap.id := by
      rw [← blk_comp_zero_zero T₂ T₁ hP₁, hT21]
      ext w; simp [blk]
    have hfg : (blk T₁ 0 0).comp (blk T₂ 0 0) = LinearMap.id := by
      rw [← blk_comp_zero_zero T₁ T₂ hP₂, hT12]
      ext w; simp [blk]
    exact ⟨{
      toLinearEquiv := LinearEquiv.ofLinearMap (blk T₁ 0 0) (blk T₂ 0 0) hfg hgf
      commU := hP₁.commU
      commV := hP₁.commV
    }⟩
  · rintro ⟨e⟩
    let liftE : IndSpace m M₁ ≃ₗ[ℚ] IndSpace m M₂ :=
      { toFun := fun φ σ i => e.toLinearEquiv (φ σ i)
        invFun := fun ψ σ i => e.toLinearEquiv.symm (ψ σ i)
        map_add' := fun φ₁ φ₂ => by funext σ i; simp [map_add]
        map_smul' := fun c φ => by funext σ i; simp [map_smul]
        left_inv := fun φ => by funext σ i; simp
        right_inv := fun ψ => by funext σ i; simp }
    have hN1 : ∀ (v : BaseSpace M₁) (i : Fin 7),
        e.toLinearEquiv (N1 M₁ v i) = N1 M₂ (fun k => e.toLinearEquiv (v k)) i := by
      intro v i; fin_cases i <;> simp [N1]
    have hN2 : ∀ (v : BaseSpace M₁) (i : Fin 7),
        e.toLinearEquiv (N2 M₁ v i) = N2 M₂ (fun k => e.toLinearEquiv (v k)) i := by
      intro v i; fin_cases i <;> simp [N2, map_add, e.commU, e.commV]
    have hpow1 : ∀ (a : ℚ) (z : ℤ) (v : BaseSpace M₁) (i : Fin 7),
        e.toLinearEquiv (powNil a (N1 M₁) z v i) =
          powNil a (N1 M₂) z (fun k => e.toLinearEquiv (v k)) i := by
      intro a z v i
      simp only [powNil, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul, hN1]
    have hpow2 : ∀ (a : ℚ) (z : ℤ) (v : BaseSpace M₁) (i : Fin 7),
        e.toLinearEquiv (powNil a (N2 M₁) z v i) =
          powNil a (N2 M₂) z (fun k => e.toLinearEquiv (v k)) i := by
      intro a z v i
      simp only [powNil, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul, hN2]
    exact ⟨{
      toLinearEquiv := liftE
      equivariant := fun x φ => by
        funext τ i
        change e.toLinearEquiv (rhoBase hm M₁ _ (φ (x.perm⁻¹ * τ)) i) =
          rhoBase hm M₂ _ (fun k => e.toLinearEquiv (φ (x.perm⁻¹ * τ) k)) i
        simp only [rhoBase, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, map_smul]
        congr 1
        rw [hpow1]
        exact congrFun (congrArg (powNil 2 (N1 M₂) _) (funext fun k => hpow2 3 _ _ k)) i
    }⟩

end Proof

end OMA.S_mo_215753

theorem OMA.solution : type_of% @OMA.S_mo_215753.main := by
  intro d m hd hm
  exact ⟨OMA.S_mo_215753.Φ hd hm, OMA.S_mo_215753.phi_finite hd hm,
    OMA.S_mo_215753.phi_indecomposable hd hm, OMA.S_mo_215753.phi_iso_iff hd hm⟩

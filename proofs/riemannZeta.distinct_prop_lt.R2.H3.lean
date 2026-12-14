import OMAReductions.R_riemannZeta_distinct_prop_lt_R2
import Mathlib

/-! Compact proof of `riemannZeta.distinct_prop_lt.R2.H3`. -/

section
noncomputable section

open Matrix Finset Submodule Unitary

namespace RHLinalg

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def posIndex {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℕ := #{i | 0 < hA.eigenvalues i}

lemma posIndex_eq_rank_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) : posIndex hA.isHermitian = A.rank := by
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]; unfold posIndex
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and, ne_eq]
  exact ⟨fun h => h.ne', fun h => (hA.eigenvalues_nonneg i).lt_of_ne' h⟩

def rtrace (A : Matrix n n ℝ) : ℝ := A.trace
def frobSq (A : Matrix n n ℝ) : ℝ := (Aᵀ * A).trace

lemma rtrace_eq_sum_eig {A : Matrix n n ℝ} (hA : A.IsHermitian) : rtrace A = ∑ i, hA.eigenvalues i := by
  simpa [rtrace] using hA.trace_eq_sum_eigenvalues

def specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℝ :=
  conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal fun i => f (hA.eigenvalues i))

lemma specMap_herm {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : (specMap hA f).IsHermitian := by
  unfold specMap; rw [Unitary.conjStarAlgAut_apply]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ (by ext; simp))

lemma specMap_id {A : Matrix n n ℝ} (hA : A.IsHermitian) : specMap hA id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  simp [specMap]

lemma specMap_sub {A : Matrix n n ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) : specMap hA (f - g) = specMap hA f - specMap hA g := by
  unfold specMap; rw [← map_sub]; congr 1; simp [← diagonal_sub]

lemma specMap_mul {A : Matrix n n ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) : specMap hA (f * g) = specMap hA f * specMap hA g := by
  unfold specMap; rw [← map_mul, diagonal_mul_diagonal]; rfl

lemma rtrace_specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : rtrace (specMap hA f) = ∑ i, f (hA.eigenvalues i) := by
  unfold specMap rtrace; rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

lemma frobSq_specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : frobSq (specMap hA f) = ∑ i, (f (hA.eigenvalues i)) ^ 2 := by
  have h1 : (specMap hA f)ᵀ = specMap hA f := by simpa [conjTranspose_eq_transpose_of_trivial] using (specMap_herm hA f).eq
  unfold frobSq; rw [h1, ← specMap_mul, show (f * f : ℝ → ℝ) = fun x => f x ^ 2 from funext fun _ => by simp [sq]]; exact rtrace_specMap hA _

lemma frobSq_herm_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) : frobSq A = ∑ i, hA.eigenvalues i ^ 2 := by
  have h := frobSq_specMap hA id; rwa [specMap_id] at h

lemma specMap_psd {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (specMap hA f).PosSemidef := by
  unfold specMap; rw [Unitary.conjStarAlgAut_apply]; exact (PosSemidef.diagonal hf).mul_mul_conjTranspose_same _

lemma hermForm_specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (x : n → ℝ) :
    x ⬝ᵥ (specMap hA f *ᵥ x) = ∑ i, f (hA.eigenvalues i) * ((star (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
  set U : Matrix n n ℝ := ↑hA.eigenvectorUnitary; set c := star U *ᵥ x
  have hsc : x ᵥ* U = c := by
    have : star x ᵥ* U = star c := by rw [star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
    simpa using this
  unfold specMap; rw [Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x U, hsc]
  simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ => by ring

lemma rank_specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : (specMap hA f).rank = #{i | f (hA.eigenvalues i) ≠ 0} := by
  have hdet := Matrix.UnitaryGroup.det_isUnit hA.eigenvectorUnitary
  have hdet' : IsUnit (star (hA.eigenvectorUnitary : Matrix n n ℝ)).det := by
    rw [show star (hA.eigenvectorUnitary : Matrix n n ℝ) = (hA.eigenvectorUnitary : Matrix n n ℝ)ᴴ from rfl, det_conjTranspose]; exact hdet.star
  unfold specMap; rw [Unitary.conjStarAlgAut_apply, rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet, rank_diagonal, Fintype.card_subtype]

def hermPosPart {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ := specMap hA (·⁺)
def hermNegPart {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ := specMap hA (·⁻)

lemma hermPos_sub_neg {A : Matrix n n ℝ} (hA : A.IsHermitian) : hermPosPart hA - hermNegPart hA = A := by
  unfold hermPosPart hermNegPart; rw [← specMap_sub, show ((·⁺) - (·⁻) : ℝ → ℝ) = id from funext posPart_sub_negPart, specMap_id]

lemma rank_hermPosPart {A : Matrix n n ℝ} (hA : A.IsHermitian) : (hermPosPart hA).rank = posIndex hA := by
  unfold hermPosPart posIndex; rw [rank_specMap]; congr 1; ext i; simp [posPart_eq_zero, not_le]

theorem posIndex_add_le {Q₁ Q₂ : Matrix n n ℝ} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    posIndex (hQ₁.add hQ₂) ≤ posIndex hQ₁ + posIndex hQ₂ := by
  set hS := hQ₁.add hQ₂; set Vp := LinearMap.range (hermPosPart hS).mulVecLin
  have hposV : ∀ z ∈ Vp, z ≠ 0 → 0 < z ⬝ᵥ ((Q₁ + Q₂) *ᵥ z) := by
    rintro _ ⟨y, rfl⟩ hne
    set U : Matrix n n ℝ := ↑hS.eigenvectorUnitary; set d := star U *ᵥ y
    have hcz : star U *ᵥ ((hermPosPart hS).mulVecLin y) = fun i => (hS.eigenvalues i)⁺ * d i := by
      change star U *ᵥ (hermPosPart hS *ᵥ y) = _
      unfold hermPosPart specMap; rw [Unitary.conjStarAlgAut_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc,
        Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2, one_mul, ← mulVec_mulVec]
      funext i; simp only [mulVec, diagonal_dotProduct, d]; rfl
    rw [show (Q₁ + Q₂) *ᵥ _ = specMap hS id *ᵥ _ by rw [specMap_id], hermForm_specMap, hcz]
    refine sum_pos' (fun i _ => by
      rcases le_or_gt (hS.eigenvalues i) 0 with h | h
      · simp [posPart_eq_zero.mpr h]
      · positivity) ?_
    have hne' : (fun i => (hS.eigenvalues i)⁺ * d i) ≠ 0 := fun h => hne (by
      have h1 : (U * star U) *ᵥ ((hermPosPart hS).mulVecLin y) = 0 := by rw [← mulVec_mulVec, hcz, h, mulVec_zero]
      rwa [Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.2, one_mulVec] at h1)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne'; simp only [Pi.zero_apply, mul_ne_zero_iff] at hi
    have hpos : 0 < hS.eigenvalues i := by by_contra h; exact hi.1 (posPart_eq_zero.mpr (not_lt.mp h))
    exact ⟨i, mem_univ i, mul_pos hpos (sq_pos_of_ne_zero (mul_ne_zero hi.1 hi.2))⟩
  set P := hermPosPart hQ₁ + hermPosPart hQ₂; set L : (n → ℝ) →ₗ[ℝ] (n → ℝ) := P.mulVecLin
  have hsub_psd : (P - (Q₁ + Q₂)).PosSemidef := by
    rw [show P - (Q₁ + Q₂) = hermNegPart hQ₁ + hermNegPart hQ₂ by simp only [P, ← hermPos_sub_neg hQ₁, ← hermPos_sub_neg hQ₂]; abel]
    exact (specMap_psd hQ₁ fun _ => negPart_nonneg _).add (specMap_psd hQ₂ fun _ => negPart_nonneg _)
  have hinj : Function.Injective (L.domRestrict Vp) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨x, hxV⟩ hxL; simp only [mem_bot]; by_contra hne
    have h0 : P *ᵥ x = 0 := hxL
    have hle : x ⬝ᵥ ((Q₁ + Q₂) *ᵥ x) ≤ 0 := by
      have h1 := hsub_psd.re_dotProduct_nonneg x; simp only [RCLike.re_to_real, star_trivial, sub_mulVec, dotProduct_sub, h0, dotProduct_zero] at h1; linarith
    exact absurd (hposV x hxV fun h => hne (Subtype.ext h)) (not_lt.mpr hle)
  calc posIndex hS = Module.finrank ℝ Vp := (rank_hermPosPart hS).symm
    _ = Module.finrank ℝ (LinearMap.range (L.domRestrict Vp)) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono (by rintro y ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩)
    _ ≤ (hermPosPart hQ₁).rank + (hermPosPart hQ₂).rank :=
        (Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; change P *ᵥ x ∈ _; simp only [P, add_mulVec]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)).trans
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ = posIndex hQ₁ + posIndex hQ₂ := by rw [rank_hermPosPart, rank_hermPosPart]

lemma trace_mul_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, mul_assoc, trace_mul_comm, ← mul_assoc]
  have hM := hB.conjTranspose_mul_mul_same (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  simp only [trace, diag_apply, mul_diagonal, Function.comp_apply]
  exact sum_nonneg fun i _ => mul_nonneg hM.diag_nonneg (hA.eigenvalues_nonneg i)

lemma frobSq_add_herm {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobSq (A + B) = frobSq A + 2 * (A * B).trace + frobSq B := by
  have hT : ∀ {X : Matrix n n ℝ}, X.IsHermitian → Xᵀ = X := fun h => by simpa [conjTranspose_eq_transpose_of_trivial] using h.eq
  unfold frobSq; rw [hT (hA.add hB), hT hA, hT hB, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm B A]; ring

end RHLinalg

namespace ZetaS

open MeasureTheory Filter Topology Asymptotics RHLinalg

def kerMat (k : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => k (x i - x j)
def IsPosDefKernel (k : ℝ → ℝ) : Prop := ∀ (n : ℕ) (x : Fin n → ℝ), (kerMat k x).PosSemidef

structure ZeroFrame where
  d : ℕ
  n : ℕ
  m : Fin n → ℕ
  one_le_m : ∀ i, 1 ≤ m i
  x : Fin n → ℝ
  x_mono : StrictMono x
  U : Matrix (Fin d) (Fin n) ℝ
  k : ℝ → ℝ
  k_zero : k 0 = 1
  k_even : ∀ t, k (-t) = k t
  k_posDef : IsPosDefKernel k
  Etr : Matrix (Fin n) (Fin n) ℝ
  Etr_psd : Etr.PosSemidef
  gram_eq : Uᵀ * U = kerMat k x - Etr
  Qoff : Matrix (Fin d) (Fin d) ℝ
  Qoff_herm : Qoff.IsHermitian
  p : ℕ
  nplus_off : posIndex Qoff_herm ≤ p
  Noff : ℕ
  Noff_ge : 2 * p ≤ Noff
  Λ : ℝ
  Λ_nonneg : 0 ≤ Λ
  x_span : ∀ i j, x j - x i ≤ Λ

namespace ZeroFrame
variable (F : ZeroFrame)
def Gt : Matrix (Fin F.d) (Fin F.d) ℝ := F.U * diagonal (fun i => (F.m i : ℝ)) * F.Uᵀ + F.Qoff
def Nw : ℕ := (∑ i, F.m i) + F.Noff
def delta (i : Fin F.n) : ℝ := F.Etr i i
def NdW : ℕ := F.n + 2 * F.p
end ZeroFrame

structure FrameFamily (N : ℝ → ℝ) (R : ℝ) (kψ : ℝ → ℝ) where
  F : ℝ → ZeroFrame
  N_nonneg : ∀ᶠ T in atTop, 0 ≤ N T
  N_tendsto : Tendsto N atTop atTop
  trace : (fun T => rtrace (F T).Gt - N T) =o[atTop] N
  frob : (fun T => frobSq (F T).Gt - R * N T) =o[atTop] N
  window : (fun T => ((F T).Nw : ℝ) - N T) =o[atTop] N
  span : ∃ r : ℝ → ℝ, r =o[atTop] N ∧ ∀ᶠ T in atTop, (F T).Λ ≤ N T + r T
  defect : (fun T => ∑ i, ((F T).m i : ℝ) * (F T).delta i) =o[atTop] N
  kernel : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ t, |(F T).k t - kψ t| ≤ e T

def Psi (t : ℝ) : ℝ := if t ≤ 2 then (t - 1) ^ 2 else 2 * t - 3
def trFun {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ := ∑ i, f (hA.eigenvalues i)

def Jpsi (ψ : ℝ → ℝ) : ℝ := ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v
def Rpsi (ψ : ℝ → ℝ) : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + Jpsi ψ) / (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2
def Rlam (lam : ℝ) (ψ : ℝ → ℝ) : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + lam ^ 2 * Jpsi ψ) / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)

theorem Rlam_one (ψ : ℝ → ℝ) : Rlam 1 ψ = Rpsi ψ := by simp [Rlam, Rpsi]

theorem tendsto_Rlam_one (ψ : ℝ → ℝ) (ha : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ≠ 0) :
    Tendsto (fun lam => Rlam lam ψ) (𝓝[<] 1) (𝓝 (Rpsi ψ)) := by
  have hc : ContinuousAt (fun lam => Rlam lam ψ) 1 := by
    unfold Rlam; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using pow_ne_zero 2 ha)
  rw [← Rlam_one ψ]; exact hc.tendsto.mono_left nhdsWithin_le_nhds

lemma posIndex_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posIndex hA = posIndex hB := by subst h; rfl

namespace KHelp
lemma frobSq_eq_sum {n : Type*} [Fintype n] (X : Matrix n n ℝ) : frobSq X = ∑ i, ∑ j, X i j ^ 2 := by
  unfold frobSq; simp only [trace, diag_apply, mul_apply, transpose_apply, sq]; rw [Finset.sum_comm]
end KHelp

open Polynomial in
lemma sum_eig_transfer {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] (V : Matrix n r ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((isHermitian_conjTranspose_mul_self V).eigenvalues i) = ∑ j, f ((isHermitian_mul_conjTranspose_self V).eigenvalues j) := by
  set hM := isHermitian_conjTranspose_mul_self V; set hP := isHermitian_mul_conjTranspose_self V
  have hroots := congrArg Polynomial.roots (charpoly_mul_comm' Vᴴ V)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_X_pow, roots_X_pow, hM.roots_charpoly_eq_eigenvalues, hP.roots_charpoly_eq_eigenvalues] at hroots
  have hsum := congrArg (fun s : Multiset ℝ => (s.map f).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, hf, smul_zero, zero_add, Multiset.map_map, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hsum
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]; exact hsum

lemma frobSq_neg {n : Type*} [Fintype n] (X : Matrix n n ℝ) : frobSq (-X) = frobSq X := by
  unfold frobSq; rw [transpose_neg, neg_mul_neg]

lemma two_trace_mul_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * (A * B).trace ≤ frobSq A + frobSq B := by
  have hnn : 0 ≤ frobSq (A - B) := by rw [KHelp.frobSq_eq_sum]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_eq_add_neg, frobSq_add_herm hA hB.neg, frobSq_neg, mul_neg, trace_neg] at hnn; linarith

lemma specMap_two {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (2 : ℝ) • (1 : Matrix n n ℝ) = specMap hM (fun _ => 2) := by
  unfold specMap; rw [Unitary.conjStarAlgAut_apply, show diagonal (fun _ : n => (2 : ℝ)) = (2 : ℝ) • 1 by ext i j; simp [diagonal, one_apply],
    Matrix.mul_smul, mul_one, Matrix.smul_mul, Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2]

lemma stab_rank_trace {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (V : Matrix n r ℝ) {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) {b : ℕ} (hb : posIndex hQ ≤ b) :
    2 * rtrace (V * Vᵀ) + 4 * rtrace Q - 4 * (b : ℝ) - frobSq (V * Vᵀ + Q) + trFun (isHermitian_conjTranspose_mul_self V) Psi ≤ (Fintype.card r : ℝ) := by
  have hVt : V * Vᵀ = V * Vᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  rw [hVt]; set P := V * Vᴴ
  have hP : P.PosSemidef := posSemidef_self_mul_conjTranspose V
  set Qp := hermPosPart hQ; set Qm := hermNegPart hQ
  have hQdec : Q = Qp - Qm := (hermPos_sub_neg hQ).symm
  have hQp : Qp.PosSemidef := specMap_psd hQ fun _ => posPart_nonneg _
  have hQm : Qm.PosSemidef := specMap_psd hQ fun _ => negPart_nonneg _
  have hQpQm : Qp * Qm = 0 := by
    unfold Qp Qm hermPosPart hermNegPart; rw [← specMap_mul, show ((·⁺) * (·⁻) : ℝ → ℝ) = 0 from funext fun x => by
      rcases le_total 0 x with h | h
      · simp [negPart_eq_zero.mpr h]
      · simp [posPart_eq_zero.mpr h]]; unfold specMap; simp
  have hexp : frobSq (P + Q) = frobSq P + 2 * (P * Qp).trace - 2 * (P * Qm).trace + frobSq Qp + frobSq Qm := by
    rw [hQdec, frobSq_add_herm hP.isHermitian (hQp.isHermitian.sub hQm.isHermitian), sub_eq_add_neg Qp Qm,
      frobSq_add_herm hQp.isHermitian hQm.isHermitian.neg, frobSq_neg, mul_neg Qp Qm, hQpQm, neg_zero, trace_zero,
      mul_add, mul_neg, trace_add, trace_neg]; ring
  set R := specMap hP.isHermitian (fun t => (t - 2)⁺); set D := specMap hP.isHermitian (fun t => min t 2)
  have hRD : R + D = P := by
    rw [← specMap_id hP.isHermitian]; unfold R D specMap; rw [← map_add, Matrix.diagonal_add]; congr 1
    ext i j; simp only [diagonal_apply, id_eq]; split_ifs with h <;> [skip; rfl]
    rcases le_total (hP.isHermitian.eigenvalues i) 2 with h1 | h1
    · rw [posPart_eq_zero.mpr (by linarith), min_eq_left h1, zero_add]
    · rw [posPart_eq_self.mpr (by linarith), min_eq_right h1]; ring
  have hDQm : (D * Qm).trace ≤ 2 * rtrace Qm := by
    have h2D : ((2 : ℝ) • (1 : Matrix n n ℝ) - D).PosSemidef := by
      rw [specMap_two hP.isHermitian, show specMap hP.isHermitian (fun _ => 2) - D = specMap hP.isHermitian (fun t => 2 - min t 2) from (specMap_sub hP.isHermitian _ _).symm]
      exact specMap_psd hP.isHermitian fun i => by linarith [min_le_right (hP.isHermitian.eigenvalues i) 2]
    have hnn := trace_mul_nonneg h2D hQm; rw [sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, smul_eq_mul] at hnn; exact by unfold rtrace; linarith
  have hPQm : 2 * (P * Qm).trace ≤ 4 * rtrace Qm + frobSq R + frobSq Qm := by
    rw [← hRD, add_mul, trace_add]; linarith [two_trace_mul_le (specMap_herm hP.isHermitian (fun t => (t - 2)⁺)) hQm.isHermitian]
  have hpsi : ∑ j, (Psi (hP.isHermitian.eigenvalues j) - 1) + 2 * rtrace P = frobSq P - frobSq R := by
    rw [rtrace_eq_sum_eig hP.isHermitian, frobSq_herm_eq hP.isHermitian, frobSq_specMap, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold Psi; split_ifs with h
    · rw [posPart_eq_zero.mpr (by linarith)]; ring
    · push Not at h; rw [posPart_eq_self.mpr (by linarith)]; ring
  have hQp_bd : 4 * rtrace Qp - 4 * (b : ℝ) ≤ frobSq Qp := by
    unfold Qp hermPosPart; rw [rtrace_specMap, frobSq_specMap]
    set s := univ.filter fun i => 0 < hQ.eigenvalues i
    have hpt := sum_le_sum (s := (univ : Finset n)) fun i _ => show 4 * (hQ.eigenvalues i)⁺ - (if i ∈ s then (4 : ℝ) else 0) ≤ ((hQ.eigenvalues i)⁺) ^ 2 by
      by_cases hi : 0 < hQ.eigenvalues i
      · rw [if_pos (mem_filter.mpr ⟨mem_univ i, hi⟩)]; nlinarith [sq_nonneg ((hQ.eigenvalues i)⁺ - 2)]
      · rw [if_neg (by simp [s, hi]), posPart_eq_zero.mpr (not_lt.mp hi)]; norm_num
    simp only [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hpt
    have hcb : (#s : ℝ) ≤ b := Nat.cast_le.mpr hb
    linarith
  have htr := sum_eig_transfer V (fun x => Psi x - 1) (by norm_num [Psi])
  have hsplit : trFun (isHermitian_conjTranspose_mul_self V) Psi = (∑ i, (Psi ((isHermitian_conjTranspose_mul_self V).eigenvalues i) - 1)) + (Fintype.card r : ℝ) := by
    unfold trFun; rw [sum_sub_distrib]; simp
  have htrQ : rtrace Q = rtrace Qp - rtrace Qm := by unfold rtrace; rw [hQdec, trace_sub]
  linarith [trace_mul_nonneg hP hQp]

theorem trPsi_sub_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) :
    trFun hA.isHermitian Psi - trFun hB.isHermitian Psi ≤ 2 * rtrace (A - B) := by
  set X := specMap hA.isHermitian (fun t => (2 - t)⁺); set Y := specMap hB.isHermitian (fun t => (2 - t)⁺); set Z := specMap hB.isHermitian (fun t => (t - 2)⁺)
  have hX : X.PosSemidef := specMap_psd hA.isHermitian fun _ => posPart_nonneg _; have hZ : Z.PosSemidef := specMap_psd hB.isHermitian fun _ => posPart_nonneg _
  have h2M : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian), (2 : ℝ) • 1 - M = specMap hM (fun t => 2 - t) := fun hM => by
    rw [show (fun t : ℝ => 2 - t) = (fun _ => 2) - id from rfl, specMap_sub, ← specMap_two hM, specMap_id]
  have hAX : ((2 : ℝ) • 1 - A) * X = X * X := by
    rw [h2M hA.isHermitian]; unfold X; rw [← specMap_mul, ← specMap_mul]; unfold specMap; congr 2; ext i; simp only [Pi.mul_apply]
    rcases le_total (hA.isHermitian.eigenvalues i) 2 with h | h
    · rw [posPart_eq_self.mpr (by linarith)]
    · rw [posPart_eq_zero.mpr (by linarith), mul_zero, mul_zero]
  have h2B : (2 : ℝ) • 1 - B = Y - Z := by
    rw [h2M hB.isHermitian, ← specMap_sub]; unfold specMap; congr 2; ext i; simp only [Pi.sub_apply]
    rcases le_total (hB.isHermitian.eigenvalues i) 2 with h | h
    · rw [posPart_eq_self.mpr (by linarith), posPart_eq_zero.mpr (by linarith), sub_zero]
    · rw [posPart_eq_zero.mpr (by linarith), posPart_eq_self.mpr (by linarith)]; ring
  have hfX : frobSq X = (((2 : ℝ) • 1 - A) * X).trace := by
    unfold frobSq; rw [hAX, show Xᵀ = X by simpa [conjTranspose_eq_transpose_of_trivial] using (specMap_herm hA.isHermitian _).eq]
  have hle1 : (((2 : ℝ) • 1 - A) * X).trace ≤ (((2 : ℝ) • 1 - B) * X).trace := by
    have := congrArg Matrix.trace (show ((2 : ℝ) • (1 : Matrix n n ℝ) - B) * X - ((2 : ℝ) • 1 - A) * X = (A - B) * X by noncomm_ring)
    rw [trace_sub] at this; linarith [trace_mul_nonneg hAB hX]
  have hle2 : (((2 : ℝ) • 1 - B) * X).trace ≤ (Y * X).trace := by
    rw [h2B, sub_mul, trace_sub]; linarith [trace_mul_nonneg hZ hX]
  have hcs := two_trace_mul_le (specMap_herm hB.isHermitian (fun t => (2 - t)⁺)) (specMap_herm hA.isHermitian (fun t => (2 - t)⁺)); have hXY : frobSq X ≤ frobSq Y := by linarith
  have hpsi : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian), trFun hM Psi = 2 * rtrace M - 3 * (Fintype.card n : ℝ) + frobSq (specMap hM (fun t => (2 - t)⁺)) := fun hM => by
    rw [rtrace_eq_sum_eig hM, frobSq_specMap, mul_sum, show 3 * (Fintype.card n : ℝ) = ∑ _i : n, (3 : ℝ) by simp [mul_comm], ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Psi; split_ifs with h
    · rw [posPart_eq_self.mpr (by linarith)]; ring
    · push Not at h; rw [posPart_eq_zero.mpr (by linarith)]; ring
  rw [hpsi hA.isHermitian, hpsi hB.isHermitian, show rtrace (A - B) = rtrace A - rtrace B by simp [rtrace, trace_sub]]; linarith

namespace FinalD

def Ssim (F : ZeroFrame) : Finset (Fin F.n) := univ.filter fun i => F.m i = 1
def eS (F : ZeroFrame) : Fin (Ssim F).card ↪o Fin F.n := (Ssim F).orderEmbOfFin rfl
def Vs (F : ZeroFrame) : Matrix (Fin F.d) (Fin (Ssim F).card) ℝ := F.U.submatrix id (eS F)
def s2 (F : ZeroFrame) : ℕ := #(univ.filter fun i => 2 ≤ F.m i)
def xs (F : ZeroFrame) (j : Fin (Ssim F).card) : ℝ := F.x (eS F j)
def trPsiS (F : ZeroFrame) : ℝ := trFun (isHermitian_conjTranspose_mul_self (Vs F)) Psi

lemma sum_eS (F : ZeroFrame) (g : Fin F.n → ℝ) : ∑ j, g (eS F j) = ∑ i ∈ Ssim F, g i :=
  sum_bij (fun j _ => eS F j) (fun j _ => (Ssim F).orderEmbOfFin_mem rfl j) (fun _ _ _ _ h => (eS F).injective h)
    (fun i hi => by have hr : i ∈ Set.range (eS F) := by dsimp [eS]; rw [range_orderEmbOfFin]; exact hi
                    obtain ⟨j, rfl⟩ := hr; exact ⟨j, mem_univ j, rfl⟩) (fun _ _ => rfl)

lemma psd_UDUt (F : ZeroFrame) (w : Fin F.n → ℝ) (hw : ∀ i, 0 ≤ w i) : (F.U * diagonal w * F.Uᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using (PosSemidef.diagonal hw).mul_mul_conjTranspose_same F.U

lemma frame_bounds (F : ZeroFrame) :
    4 * rtrace F.Gt - frobSq F.Gt - 2 * (F.Nw : ℝ) + trPsiS F ≤ ((Ssim F).card : ℝ) ∧
    4 * rtrace F.Gt - frobSq F.Gt - (F.Nw : ℝ) + trPsiS F ≤ 2 * (F.NdW : ℝ) := by
  let w1 : Fin F.n → ℝ := fun i => if F.m i = 1 then 1 else 0
  let wN : Fin F.n → ℝ := fun i => if F.m i = 1 then 0 else (F.m i : ℝ)
  have hVs_mul : Vs F * (Vs F)ᵀ = F.U * diagonal w1 * F.Uᵀ := by
    ext a b; rw [mul_apply, mul_apply]; simp only [mul_diagonal, transpose_apply, Vs, submatrix_apply, id_eq, w1]
    rw [sum_eS F (fun i => F.U a i * F.U b i)]; simp only [Ssim, sum_filter]
    refine sum_congr rfl fun _ _ => ?_; split_ifs <;> ring
  have hGN : (F.U * diagonal wN * F.Uᵀ).PosSemidef := psd_UDUt F wN fun i => by dsimp [wN]; split_ifs <;> positivity
  have hGt_split : F.Gt - Vs F * (Vs F)ᵀ = F.U * diagonal wN * F.Uᵀ + F.Qoff := by
    have : F.Gt = Vs F * (Vs F)ᵀ + (F.U * diagonal wN * F.Uᵀ + F.Qoff) := by
      rw [hVs_mul]; unfold ZeroFrame.Gt; symm; rw [← add_assoc]; congr 1; rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 3; ext i; dsimp [w1, wN]; split_ifs with h <;> simp [h]
    rw [this]; abel
  have hGt_h : F.Gt.IsHermitian := (psd_UDUt F (fun i => (F.m i : ℝ)) fun _ => Nat.cast_nonneg _).isHermitian.add F.Qoff_herm
  have hrest_h : (F.Gt - Vs F * (Vs F)ᵀ).IsHermitian := hGt_h.sub (by simpa [conjTranspose_eq_transpose_of_trivial] using (posSemidef_self_mul_conjTranspose (Vs F)).isHermitian)
  have hrank : (F.U * diagonal wN * F.Uᵀ).rank ≤ s2 F := by
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal, Fintype.card_subtype]; apply card_le_card; intro i hi
    simp only [mem_filter, mem_univ, true_and, ne_eq, wN] at hi ⊢; have := F.one_le_m i; split_ifs at hi with h
    · exact absurd rfl hi
    · omega
  have hnp : posIndex hrest_h ≤ s2 F + F.p := by
    rw [posIndex_congr hGt_split hrest_h (hGN.isHermitian.add F.Qoff_herm)]
    exact (posIndex_add_le hGN.isHermitian F.Qoff_herm).trans (add_le_add (by rw [posIndex_eq_rank_of_posSemidef hGN]; exact hrank) F.nplus_off)
  have htr_s : rtrace (Vs F * (Vs F)ᵀ) ≤ (Ssim F).card := by
    unfold rtrace; rw [trace_mul_comm]
    have h1 : ((Vs F)ᵀ * Vs F).trace = ∑ j, (1 - F.Etr (eS F j) (eS F j)) := by
      simp only [trace, diag_apply]; refine sum_congr rfl fun j _ => ?_
      have := congrArg (fun M : Matrix (Fin F.n) (Fin F.n) ℝ => M (eS F j) (eS F j)) F.gram_eq
      simp only [mul_apply, transpose_apply, Matrix.sub_apply, kerMat, of_apply, sub_self, F.k_zero, Vs, submatrix_apply, id_eq] at this ⊢; exact this
    rw [h1, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [sum_nonneg (s := (univ : Finset (Fin (Ssim F).card))) fun j _ => F.Etr_psd.diag_nonneg (i := eS F j)]
  have hstab := stab_rank_trace (Vs F) hrest_h hnp
  rw [show Vs F * (Vs F)ᵀ + (F.Gt - Vs F * (Vs F)ᵀ) = F.Gt by abel, Fintype.card_fin, show rtrace (F.Gt - Vs F * (Vs F)ᵀ) = rtrace F.Gt - rtrace (Vs F * (Vs F)ᵀ) by simp [rtrace, trace_sub]] at hstab
  have hfilt : (univ.filter fun i : Fin F.n => ¬F.m i = 1) = univ.filter fun i => 2 ≤ F.m i := filter_congr fun i _ => by have := F.one_le_m i; omega
  have hn_eq : F.n = (Ssim F).card + s2 F := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin F.n))) fun i => F.m i = 1
    rw [hfilt, card_univ, Fintype.card_fin] at h; unfold Ssim s2; omega
  have hcnt : (Ssim F).card + 2 * s2 F + 2 * F.p ≤ F.Nw := by
    have h1 : ∑ i : Fin F.n, (if F.m i = 1 then 1 else 2) ≤ ∑ i, F.m i := sum_le_sum fun i _ => by have := F.one_le_m i; split_ifs <;> omega
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, hfilt] at h1
    unfold Ssim s2 ZeroFrame.Nw at *; have := F.Noff_ge; omega
  have hcntR : ((Ssim F).card : ℝ) + 2 * (s2 F : ℝ) + 2 * (F.p : ℝ) ≤ F.Nw := by exact_mod_cast hcnt
  have hNdR : (F.NdW : ℝ) = (Ssim F).card + s2 F + 2 * F.p := by unfold ZeroFrame.NdW; exact_mod_cast (by omega : F.n + 2 * F.p = (Ssim F).card + s2 F + 2 * F.p)
  unfold trPsiS; push_cast at hstab ⊢
  exact ⟨by linarith, by rw [hNdR]; linarith [Nat.cast_nonneg (α := ℝ) F.p]⟩

theorem trPsiS_ge (F : ZeroFrame) : trFun (F.k_posDef _ (xs F)).isHermitian Psi - 2 * rtrace F.Etr ≤ trPsiS F := by
  have hgram : (Vs F)ᴴ * Vs F = kerMat F.k (xs F) - F.Etr.submatrix (eS F) (eS F) := by
    rw [conjTranspose_eq_transpose_of_trivial, show (Vs F)ᵀ * Vs F = (F.Uᵀ * F.U).submatrix (eS F) (eS F) by ext a b; simp [Vs, mul_apply], F.gram_eq]
    ext a b; simp [kerMat, xs]
  have hAB : (kerMat F.k (xs F) - (Vs F)ᴴ * Vs F).PosSemidef := by rw [hgram, sub_sub_cancel]; exact F.Etr_psd.submatrix _
  have h := trPsi_sub_le (F.k_posDef _ (xs F)) (posSemidef_conjTranspose_mul_self (Vs F)) hAB
  have htr : rtrace (kerMat F.k (xs F) - (Vs F)ᴴ * Vs F) ≤ rtrace F.Etr := by
    rw [hgram, sub_sub_cancel]; unfold rtrace; simp only [trace, diag_apply, submatrix_apply]; rw [sum_eS F (fun i => F.Etr i i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => F.Etr_psd.diag_nonneg
  unfold trPsiS; linarith

theorem triples_energy {s : ℕ} {k : ℝ → ℝ} (hpd : IsPosDefKernel k) (hk0 : k 0 = 1) (hke : ∀ t, k (-t) = k t)
    (x : Fin s → ℝ) {m : ℕ} (t : Fin m → Fin 3 → Fin s) (hinj : Function.Injective (fun p : Fin m × Fin 3 => t p.1 p.2)) :
    ∑ a, (k (x (t a 0) - x (t a 1)) ^ 2 + k (x (t a 1) - x (t a 2)) ^ 2 + k (x (t a 0) - x (t a 2)) ^ 2) / 2
      ≤ trFun (hpd s x).isHermitian Psi := by
  set G := kerMat k x; have hG := hpd s x
  set U : Matrix (Fin s) (Fin s) ℝ := ↑hG.isHermitian.eigenvectorUnitary
  let M : Fin m → Matrix (Fin 3) (Fin 3) ℝ := fun a => kerMat k (fun b => x (t a b))
  have hM : ∀ a, (M a).PosSemidef := fun a => hpd 3 fun b => x (t a b)
  let V : Fin m → Matrix (Fin 3) (Fin 3) ℝ := fun a => ↑(hM a).isHermitian.eigenvectorUnitary
  let μ : Fin m → Fin 3 → ℝ := fun a => (hM a).isHermitian.eigenvalues
  let w : Fin m × Fin 3 → Fin s → ℝ := fun p i => ∑ b : Fin 3, if t p.1 b = i then V p.1 b p.2 else 0
  have hw_at : ∀ a r b, w (a, r) (t a b) = V a b r := fun a r b => by
    dsimp only [w]; rw [sum_eq_single b (fun b' _ hne => if_neg fun h => hne (Prod.mk.inj (hinj h)).2) (fun h => absurd (mem_univ b) h), if_pos rfl]
  have hw_orth : ∀ p q : Fin m × Fin 3, w p ⬝ᵥ w q = if p = q then 1 else 0 := fun ⟨a, r⟩ ⟨a', r'⟩ => by
    by_cases ha : a = a'
    · subst ha
      have hdot : w (a, r) ⬝ᵥ w (a, r') = ∑ b : Fin 3, V a b r * V a b r' := by
        simp only [dotProduct]; rw [show ∑ i, w (a, r) i * w (a, r') i = ∑ b : Fin 3, ∑ i, (if t a b = i then V a b r else 0) * w (a, r') i by
          rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => by dsimp only [w]; rw [sum_mul]]
        exact sum_congr rfl fun b _ => by
          rw [sum_eq_single (t a b) (fun i _ hi => by rw [if_neg hi.symm, zero_mul]) (fun h => absurd (mem_univ _) h), if_pos rfl, hw_at]
      rw [hdot, show ∑ b : Fin 3, V a b r * V a b r' = ((star (V a) * V a) r r') by simp [mul_apply, star_eq_conjTranspose],
        Unitary.star_mul_self_of_mem (hM a).isHermitian.eigenvectorUnitary.2, one_apply]
      by_cases hr : r = r' <;> simp [hr]
    · rw [if_neg fun h => ha (congrArg Prod.fst h)]
      refine sum_eq_zero fun i _ => ?_; dsimp only [w]; by_cases h1 : ∃ b, t a b = i
      · obtain ⟨b, rfl⟩ := h1; rw [show (∑ b' : Fin 3, if t a' b' = t a b then V a' b' r' else 0) = 0 from sum_eq_zero fun b' _ => if_neg fun h => ha (congrArg Prod.fst (hinj (a₁ := (a, b)) (a₂ := (a', b')) h.symm)), mul_zero]
      · rw [sum_eq_zero (fun b _ => if_neg fun h => h1 ⟨b, h⟩), zero_mul]
  have hw_ray : ∀ a r, w (a, r) ⬝ᵥ (G *ᵥ w (a, r)) = μ a r := fun a r => by
    have hsum : ∀ (f : Fin s → ℝ), ∑ i, w (a, r) i * f i = ∑ b : Fin 3, V a b r * f (t a b) := fun f => by
      simp only [w, sum_mul]; rw [Finset.sum_comm]
      exact sum_congr rfl fun b _ => by rw [sum_eq_single (t a b) (fun i _ hi => by rw [if_neg hi.symm, zero_mul]) (fun h => absurd (mem_univ _) h), if_pos rfl]
    have h1 : w (a, r) ⬝ᵥ (G *ᵥ w (a, r)) = ∑ b : Fin 3, V a b r * ∑ c : Fin 3, M a b c * V a c r := by
      simp only [dotProduct, mulVec]; rw [hsum]; exact sum_congr rfl fun b _ => by congr 1; rw [show ∑ j, G (t a b) j * w (a, r) j = ∑ j, w (a, r) j * G (t a b) j from sum_congr rfl fun _ _ => mul_comm _ _, hsum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : (star (V a) * M a * V a) r r = μ a r := by
      rw [show M a = V a * diagonal (μ a) * star (V a) from (hM a).isHermitian.spectral_theorem,
        ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem (hM a).isHermitian.eigenvectorUnitary.2, one_mul,
        mul_assoc, Unitary.star_mul_self_of_mem (hM a).isHermitian.eigenvectorUnitary.2, mul_one, diagonal_apply_eq]
    rw [h1, ← h2]; simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, star_trivial, sum_mul]
    rw [Finset.sum_comm]; exact sum_congr rfl fun b _ => by rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  let c : Fin m × Fin 3 → Fin s → ℝ := fun p j => (star U *ᵥ w p) j
  have hc_sum : ∀ p, ∑ j, c p j ^ 2 = 1 := fun p => by
    have h := hermForm_specMap hG.isHermitian 1 (w p); simp only [Pi.one_apply, one_mul] at h
    rw [show specMap hG.isHermitian 1 = 1 by unfold specMap; simp, one_mulVec, hw_orth p p, if_pos rfl] at h; exact h.symm
  have hc_ray : ∀ a r, ∑ j, hG.isHermitian.eigenvalues j * c (a, r) j ^ 2 = μ a r := fun a r => by
    have h := hermForm_specMap hG.isHermitian id (w (a, r)); rw [specMap_id] at h; exact h.symm.trans (hw_ray a r)
  have hbessel : ∀ j, ∑ p : Fin m × Fin 3, c p j ^ 2 ≤ 1 := fun j => by
    let uj : Fin s → ℝ := fun i => U i j
    have huj : uj ⬝ᵥ uj = 1 := by
      have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hG.isHermitian.eigenvectorUnitary.2
      have := congrArg (fun M : Matrix (Fin s) (Fin s) ℝ => M j j) hU
      simpa [dotProduct, mul_apply, uj] using this
    have hcw : ∀ p, c p j = uj ⬝ᵥ w p := fun p => by simp [c, mulVec, dotProduct, uj]
    let v : Fin s → ℝ := uj - ∑ p : Fin m × Fin 3, c p j • w p
    have hnn : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : v ⬝ᵥ v = 1 - ∑ p : Fin m × Fin 3, c p j ^ 2 := by
      have h1 : (∑ p : Fin m × Fin 3, c p j • w p) ⬝ᵥ uj = ∑ p, c p j ^ 2 := by
        rw [sum_dotProduct]; exact sum_congr rfl fun p _ => by rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, ← hcw p, sq]
      have h2 : (∑ p : Fin m × Fin 3, c p j • w p) ⬝ᵥ (∑ q : Fin m × Fin 3, c q j • w q) = ∑ p, c p j ^ 2 := by
        rw [sum_dotProduct]; refine sum_congr rfl fun p _ => ?_
        rw [smul_dotProduct, dotProduct_sum, sum_eq_single p (fun q _ hne => by rw [dotProduct_smul, hw_orth p q, if_neg hne.symm, smul_zero]) (fun h => absurd (mem_univ _) h),
          dotProduct_smul, hw_orth p p, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one, sq]
      dsimp only [v]; rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, huj, dotProduct_comm uj, h1, h2]; ring
    linarith
  have hpsi_tan : ∀ (s₀ y : ℝ), s₀ ≤ 2 → (s₀ - 1) ^ 2 + 2 * (s₀ - 1) * (y - s₀) ≤ Psi y := fun s₀ y hs₀ => by
    unfold Psi; split_ifs with hy <;> nlinarith [sq_nonneg (y - s₀), sq_nonneg (2 - s₀)]
  have hjensen : ∀ a r, Psi (μ a r) ≤ ∑ j, c (a, r) j ^ 2 * Psi (hG.isHermitian.eigenvalues j) := fun a r => by
    let s₀ := min (μ a r) 2
    have h1 := sum_le_sum (s := (univ : Finset (Fin s))) fun j _ =>
      mul_le_mul_of_nonneg_left (hpsi_tan s₀ (hG.isHermitian.eigenvalues j) (min_le_right _ _)) (sq_nonneg (c (a, r) j))
    have h2 : ∑ j, c (a, r) j ^ 2 * ((s₀ - 1) ^ 2 + 2 * (s₀ - 1) * (hG.isHermitian.eigenvalues j - s₀)) =
        (s₀ - 1) ^ 2 + 2 * (s₀ - 1) * (μ a r - s₀) := by
      have h3 : ∑ j, c (a, r) j ^ 2 * ((s₀ - 1) ^ 2 + 2 * (s₀ - 1) * (hG.isHermitian.eigenvalues j - s₀)) =
          ((s₀ - 1) ^ 2 - 2 * (s₀ - 1) * s₀) * ∑ j, c (a, r) j ^ 2 + 2 * (s₀ - 1) * ∑ j, hG.isHermitian.eigenvalues j * c (a, r) j ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h3, hc_sum (a, r), hc_ray a r]; ring
    have h3 : Psi (μ a r) = (s₀ - 1) ^ 2 + 2 * (s₀ - 1) * (μ a r - s₀) := by
      unfold Psi; dsimp only [s₀]; split_ifs with h
      · rw [min_eq_left h]; ring
      · rw [min_eq_right (le_of_not_ge h)]; ring
    linarith
  have hblocks : ∑ a : Fin m, trFun (hM a).isHermitian Psi ≤ trFun hG.isHermitian Psi := by
    calc ∑ a, ∑ r : Fin 3, Psi (μ a r)
        ≤ ∑ p : Fin m × Fin 3, ∑ j, c p j ^ 2 * Psi (hG.isHermitian.eigenvalues j) := by
          rw [Fintype.sum_prod_type]; exact sum_le_sum fun a _ => sum_le_sum fun r _ => hjensen a r
      _ = ∑ j, (∑ p : Fin m × Fin 3, c p j ^ 2) * Psi (hG.isHermitian.eigenvalues j) := by
          rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => (sum_mul ..).symm
      _ ≤ ∑ j, 1 * Psi (hG.isHermitian.eigenvalues j) := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hbessel j) (by unfold Psi; split_ifs with h <;> [exact sq_nonneg _; linarith])
      _ = trFun hG.isHermitian Psi := by simp [trFun]
  refine (sum_le_sum fun a _ => ?_).trans hblocks
  have htr3 : ∑ r : Fin 3, μ a r = 3 := by
    rw [← rtrace_eq_sum_eig (hM a).isHermitian]; unfold rtrace; simp [M, trace, kerMat, hk0]
  have hE1 : frobSq (M a - 1) = ∑ r : Fin 3, (μ a r - 1) ^ 2 := by
    have h1 : M a - 1 = specMap (hM a).isHermitian (id - fun _ => (1 : ℝ)) := by rw [specMap_sub, specMap_id]; congr 1; unfold specMap; simp [diagonal_one]
    rw [h1, frobSq_specMap]; rfl
  have e10 : k (x (t a 1) - x (t a 0)) = k (x (t a 0) - x (t a 1)) := by rw [← hke]; congr 1; ring
  have e21 : k (x (t a 2) - x (t a 1)) = k (x (t a 1) - x (t a 2)) := by rw [← hke]; congr 1; ring
  have e20 : k (x (t a 2) - x (t a 0)) = k (x (t a 0) - x (t a 2)) := by rw [← hke]; congr 1; ring
  have hE2 : frobSq (M a - 1) = 2 * (k (x (t a 0) - x (t a 1)) ^ 2 + k (x (t a 1) - x (t a 2)) ^ 2 + k (x (t a 0) - x (t a 2)) ^ 2) := by
    rw [KHelp.frobSq_eq_sum]; simp [M, Fin.sum_univ_three, kerMat, hk0, one_apply, e10, e21, e20]; ring
  have hsum := sum_le_sum (s := (univ : Finset (Fin 3))) fun r _ => show (μ a r - 1) ^ 2 / 4 ≤ Psi (μ a r) by
    have h0 := (hM a).eigenvalues_nonneg r
    have h3 : μ a r ≤ 3 := by linarith [single_le_sum (fun r' _ => (hM a).eigenvalues_nonneg r') (mem_univ r)]
    unfold Psi; split_ifs with h <;> nlinarith
  rw [← sum_div, ← hE1, hE2] at hsum; exact by unfold trFun; linarith

def TriplePacking (kψ : ℝ → ℝ) (b : ℝ) (M : ℕ) : Prop :=
  ∀ (Y : Finset ℝ) (a : ℝ), M ≤ Y.card → (∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * Y.card) →
    ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ), (∀ i j, x i j ∈ Y) ∧ Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
      b * Y.card ≤ (∑ i, (kψ (x i 0 - x i 1) ^ 2 + kψ (x i 1 - x i 2) ^ 2 + kψ (x i 0 - x i 2) ^ 2)) / 4

theorem energy_of_packing (F : ZeroFrame) {kψ : ℝ → ℝ} {b e : ℝ} {M : ℕ} (hp : TriplePacking kψ b M)
    (he1 : e ≤ 1) (hk : ∀ t, |F.k t - kψ t| ≤ e) (hM : M ≤ (Ssim F).card) (hΛ : F.Λ ≤ 4 * ((Ssim F).card : ℝ)) :
    (2 * b - 3 / 2 * e) * ((Ssim F).card : ℝ) ≤ trFun (F.k_posDef _ (xs F)).isHermitian Psi := by
  classical
  set s := (Ssim F).card; let Y := (univ : Finset (Fin s)).image (xs F)
  have hxm : StrictMono (xs F) := F.x_mono.comp (eS F).strictMono
  have hY : Y.card = s := by rw [card_image_of_injective _ hxm.injective, card_univ, Fintype.card_fin]
  let a : ℝ := if h : 0 < s then xs F ⟨0, h⟩ else 0
  have hYa : ∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * (Y.card : ℝ) := fun y hy => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy; have hpos : 0 < s := j.pos
    rw [show a = xs F ⟨0, hpos⟩ by simp [a, hpos], hY]
    exact ⟨hxm.monotone (Fin.mk_le_of_le_val (Nat.zero_le _)), by unfold xs; linarith [F.x_span (eS F ⟨0, hpos⟩) (eS F j)]⟩
  obtain ⟨n, x', hmem, hinj', hsum⟩ := hp Y a (by rwa [hY]) hYa; rw [hY] at hsum
  choose t ht using fun i j => mem_image.mp (hmem i j)
  have hinj : Function.Injective (fun p : Fin n × Fin 3 => t p.1 p.2) := fun p q hpq =>
    hinj' (by show x' p.1 p.2 = x' q.1 q.2; rw [← (ht p.1 p.2).2, ← (ht q.1 q.2).2]; exact congrArg (xs F) hpq)
  have hE := triples_energy F.k_posDef F.k_zero F.k_even (xs F) t hinj
  have hn : 3 * (n : ℝ) ≤ s := by
    have h := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_prod, Fintype.card_fin] at h
    have hR : ((n * 3 : ℕ) : ℝ) ≤ s := by exact_mod_cast h
    push_cast at hR; linarith
  have hk1 : ∀ z, |F.k z| ≤ 1 := fun z => by
    have h2 := (F.k_posDef 2 ![0, z]).re_dotProduct_nonneg ![1, -F.k z]
    simp only [RCLike.re_to_real, star_trivial, dotProduct, mulVec, kerMat, of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, F.k_zero, zero_sub, sub_zero, F.k_even] at h2
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsqc : ∀ {u v : ℝ}, |u| ≤ 1 → |u - v| ≤ e → v ^ 2 - 3 * e ≤ u ^ 2 := fun hu h => by
    have := abs_le.mp hu; have := abs_le.mp h; have he0 : 0 ≤ e := (abs_nonneg _).trans h; nlinarith [mul_nonneg he0 he0]
  have hsumle := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    show (kψ (x' i 0 - x' i 1) ^ 2 + kψ (x' i 1 - x' i 2) ^ 2 + kψ (x' i 0 - x' i 2) ^ 2) / 2 - 9 / 2 * e ≤
      (F.k (xs F (t i 0) - xs F (t i 1)) ^ 2 + F.k (xs F (t i 1) - xs F (t i 2)) ^ 2 + F.k (xs F (t i 0) - xs F (t i 2)) ^ 2) / 2 by
    rw [(ht i 0).2, (ht i 1).2, (ht i 2).2]; linarith [hsqc (hk1 _) (hk (x' i 0 - x' i 1)), hsqc (hk1 _) (hk (x' i 1 - x' i 2)), hsqc (hk1 _) (hk (x' i 0 - x' i 2))]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div] at hsumle
  nlinarith [mul_le_mul_of_nonneg_left hn ((abs_nonneg _).trans (hk 0))]

theorem frame_distinct {N : ℝ → ℝ} {R : ℝ} {kψ : ℝ → ℝ} (Fm : FrameFamily N R kψ)
    (hR0 : 0 ≤ R) (hR : R ≤ 3 / 2) {b : ℝ} {M : ℕ} (hb : 0 < b) (hp : TriplePacking kψ b M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ((3 - R) / 2 + b * (2 - R) - ε) * N T ≤ ((Fm.F T).NdW : ℝ) := by
  classical
  set η : ℝ := min (1 / 100) (min b (2 * ε / (11 + 18 * b)))
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min hb (by positivity))
  have hη1 : η ≤ 1 / 100 := min_le_left _ _
  have hηb : η ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : (11 + 18 * b) * η ≤ 2 * ε := by
    have hp0 : (0 : ℝ) < 11 + 18 * b := by positivity
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hp0.le).trans_eq (by field_simp [hp0.ne'])
  obtain ⟨r, hr, hspan⟩ := Fm.span; obtain ⟨e, he, hker⟩ := Fm.kernel
  filter_upwards [Fm.N_nonneg, Fm.N_tendsto.eventually_ge_atTop (3 * (M : ℝ)), Fm.trace.def hη0, Fm.frob.def hη0,
    Fm.window.def hη0, Fm.defect.def hη0, hr.def hη0, hspan, hker, ((tendsto_order.mp he).2 η hη0).mono fun _ => le_of_lt]
    with T hN0 hNM htr hfr hw hdef hrT hΛ hk heT
  set F := Fm.F T; set s : ℝ := ((Ssim F).card : ℝ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0] at htr hfr hw hdef hrT
  have hEtr : rtrace F.Etr ≤ η * N T := by
    have h2 : ∑ i, F.Etr i i ≤ ∑ i, (F.m i : ℝ) * F.delta i := sum_le_sum fun i _ => by
      have hm : (1 : ℝ) ≤ F.m i := by exact_mod_cast F.one_le_m i
      unfold ZeroFrame.delta; nlinarith [F.Etr_psd.diag_nonneg (i := i)]
    have : rtrace F.Etr = ∑ i, F.Etr i i := rfl; linarith [(abs_le.mp hdef).2]
  have hK0 : 0 ≤ trFun (F.k_posDef _ (xs F)).isHermitian Psi := sum_nonneg fun i _ => by
    unfold Psi; split_ifs with h
    · exact sq_nonneg _
    · linarith
  have ⟨hs1, hNd⟩ := frame_bounds F; have hPsi := trPsiS_ge F
  have hηN : 0 ≤ η * N T := mul_nonneg hη0.le hN0
  have hsL : (2 - R) * N T - 9 * (η * N T) ≤ s := by linarith [(abs_le.mp htr).1, (abs_le.mp hfr).2, (abs_le.mp hw).2]
  have hs3 : N T / 3 ≤ s := by linarith [mul_nonneg (sub_nonneg.mpr hR) hN0, mul_nonneg (sub_nonneg.mpr hη1) hN0]
  have hs0 : 0 ≤ s := by linarith [div_nonneg hN0 (by norm_num : (0 : ℝ) ≤ 3)]
  have hM : M ≤ (Ssim F).card := by
    have hMr : (M : ℝ) ≤ ((Ssim F).card : ℝ) := by dsimp [s] at hs3; linarith
    exact_mod_cast hMr
  have hη1N := mul_nonneg (sub_nonneg.mpr hη1) hN0
  have hen := energy_of_packing F hp (heT.trans (hη1.trans (by norm_num))) hk hM (by dsimp [s] at hs3; linarith [(abs_le.mp hrT).2])
  have hA := mul_le_mul_of_nonneg_right (show 2 * b - 3 / 2 * η ≤ 2 * b - 3 / 2 * e T by linarith) hs0
  have hAL := mul_le_mul_of_nonneg_left hsL (show 0 ≤ 2 * b - 3 / 2 * η by linarith)
  have hprod : 2 * b * (2 - R) * N T - 18 * b * (η * N T) - 3 * (η * N T) ≤ (2 * b - 3 / 2 * η) * ((2 - R) * N T - 9 * (η * N T)) := by
    nlinarith [mul_nonneg hηN hR0, mul_nonneg hη0.le hηN]
  linarith [mul_le_mul_of_nonneg_right hηε hN0, (abs_le.mp htr).1, (abs_le.mp hfr).2, (abs_le.mp hw).2]

end FinalD

namespace Z9

def offBlock {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (x y : ℂ → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ ρ ∈ A, c ρ • (vecMulVec (x ρ) (x ρ) - vecMulVec (y ρ) (y ρ))

lemma offBlock_herm {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (x y : ℂ → Fin d → ℝ) : (offBlock A c x y).IsHermitian :=
  IsHermitian.ext fun _ _ => by simp [offBlock, Matrix.sum_apply, vecMulVec_apply, mul_comm]

theorem offBlock_inertia {d : ℕ} (A : Finset ℂ) (c : ℂ → ℝ) (hc : ∀ ρ ∈ A, 0 ≤ c ρ) (x y : ℂ → Fin d → ℝ) :
    posIndex (offBlock_herm A c x y) ≤ A.card := by
  classical
  have hneg : ∀ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef), posIndex hA.isHermitian.neg = 0 := fun {A} hA => by
    unfold posIndex; rw [card_eq_zero, filter_eq_empty_iff]; intro i _
    let U : Matrix (Fin d) (Fin d) ℝ := ↑hA.isHermitian.neg.eigenvectorUnitary
    let v : Fin d → ℝ := fun k => U k i
    have horth : ∀ k, (star U *ᵥ v) k = if k = i then 1 else 0 := fun k => by
      have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.neg.eigenvectorUnitary.2
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k i) hU
      simpa [mulVec, dotProduct, mul_apply, v, one_apply] using this
    have h1 := hermForm_specMap hA.isHermitian.neg id v; rw [specMap_id] at h1
    have h2 : v ⬝ᵥ ((-A) *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by simp [neg_mulVec, dotProduct_neg]
    have h3 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.re_dotProduct_nonneg v
    have h1' : v ⬝ᵥ ((-A) *ᵥ v) = hA.isHermitian.neg.eigenvalues i := by
      rw [h1]; exact (sum_eq_single i (fun k _ hk => by rw [show (star (hA.isHermitian.neg.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) k = 0 by simpa [U, hk] using horth k]; ring) (fun h => absurd (mem_univ _) h)).trans (by rw [show (star (hA.isHermitian.neg.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) i = 1 by simpa [U] using horth i]; simp)
    linarith
  induction A using Finset.induction_on with
  | empty =>
    rw [card_empty, posIndex_congr (by simp [offBlock] : offBlock (∅ : Finset ℂ) c x y = 0) _ PosSemidef.zero.isHermitian,
      posIndex_eq_rank_of_posSemidef PosSemidef.zero, rank_zero]
  | insert ρ A hρ ih =>
    have hcρ := hc ρ (mem_insert_self ρ A)
    let x' := Real.sqrt (c ρ) • x ρ; let y' := Real.sqrt (c ρ) • y ρ
    have hx : (vecMulVec x' x').PosSemidef := by simpa using posSemidef_vecMulVec_self_star x'
    have hy : (vecMulVec y' y').PosSemidef := by simpa using posSemidef_vecMulVec_self_star y'
    have hte : c ρ • (vecMulVec (x ρ) (x ρ) - vecMulVec (y ρ) (y ρ)) = vecMulVec x' x' + -vecMulVec y' y' := by
      ext i j; simp only [x', y', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hs := Real.mul_self_sqrt hcρ; calc c ρ * (x ρ i * x ρ j - y ρ i * y ρ j) = (Real.sqrt (c ρ) * Real.sqrt (c ρ)) * (x ρ i * x ρ j - y ρ i * y ρ j) := by rw [hs]
        _ = _ := by ring
    have hsum : offBlock (insert ρ A) c x y = (vecMulVec x' x' + -vecMulVec y' y') + offBlock A c x y := by simp [offBlock, sum_insert hρ, hte]
    rw [card_insert_of_notMem hρ, posIndex_congr hsum _ ((hx.isHermitian.add hy.isHermitian.neg).add (offBlock_herm A c x y))]
    have h1 : posIndex hx.isHermitian ≤ 1 := by rw [posIndex_eq_rank_of_posSemidef hx]; exact rank_vecMulVec_le _ _
    have := posIndex_add_le (hx.isHermitian.add hy.isHermitian.neg) (offBlock_herm A c x y)
    have := posIndex_add_le hx.isHermitian hy.isHermitian.neg
    have := hneg hy
    have := ih fun σ hσ => hc σ (mem_insert_of_mem hσ); omega

end Z9
end ZetaS
end
end

section
noncomputable section
namespace OMA.ZetaPacking
open Real Finset

def c : ℝ := 1 / sqrt 2
def K (x : ℝ) : ℝ := (sinc (π * x - c) + sinc (π * x + c)) / (2 * sinc c)

lemma c_bounds : 0 < c ∧ c < 1 ∧ c < π / 2 := by
  have hs : 0 < sqrt 2 := by positivity
  have h1 : c < 1 := (div_lt_one hs).2 (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  exact ⟨by unfold c; positivity, h1, by linarith [pi_gt_three]⟩

lemma no_three_zeros (x y : ℝ) : ¬(K x = 0 ∧ K y = 0 ∧ K (x + y) = 0) := by
  have ⟨hc0, _, hcp⟩ := c_bounds
  have hcosc : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hcp⟩
  have hsincc : 0 < sinc c := by rw [sinc_of_ne_zero hc0.ne']; exact div_pos (sin_pos_of_pos_of_lt_pi hc0 (by linarith [pi_pos])) hc0
  have hb0 : 0 < c * tan c := mul_pos hc0 (tan_pos_of_pos_of_lt_pi_div_two hc0 hcp)
  have hzt : ∀ {z : ℝ}, K z = 0 → π * z ≠ 0 ∧ cos (π * z) ≠ 0 ∧ tan (π * z) = (c * tan c) / (π * z) := fun {z} hz => by
    have hsum : sinc (π * z - c) + sinc (π * z + c) = 0 := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hsm : ∀ t, sinc t * t = sin t := fun t => if ht : t = 0 then by simp [ht] else by rw [sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]
    have hp : sin (π * z - c) * (π * z + c) + sin (π * z + c) * (π * z - c) = 0 := by
      rw [← hsm, ← hsm]; linear_combination (π * z - c) * (π * z + c) * hsum
    have he : (π * z) * sin (π * z) = (c * tan c) * cos (π * z) := by
      rw [sin_sub, sin_add] at hp; rw [tan_eq_sin_div_cos]; field_simp [hcosc.ne']; nlinarith
    have ht : π * z ≠ 0 := fun h => by rw [h, sin_zero, cos_zero] at he; nlinarith
    have hc : cos (π * z) ≠ 0 := fun h => by
      have hs : sin (π * z) = 0 := (mul_eq_zero.mp (by simpa [h] using he)).resolve_left ht
      have := sin_sq_add_cos_sq (π * z); simp [h, hs] at this
    exact ⟨ht, hc, by rw [tan_eq_sin_div_cos, div_eq_div_iff hc ht]; linarith⟩
  rintro ⟨hx, hy, hz⟩
  obtain ⟨ht, hct, htan⟩ := hzt hx; obtain ⟨hs, hcs, hsan⟩ := hzt hy; obtain ⟨hu, hcu, huan⟩ := hzt hz
  rw [mul_add] at hu hcu huan
  have hadd : ∀ t s : ℝ, cos t ≠ 0 → cos s ≠ 0 → cos (t + s) ≠ 0 → tan t + tan s = tan (t + s) * (1 - tan t * tan s) :=
    fun t s h1 h2 h3 => by simp only [tan_eq_sin_div_cos]; field_simp [h1, h2, h3]; rw [sin_add, cos_add]
  have h0 := hadd (π * x) (π * y) hct hcs hcu
  rw [htan, hsan, huan] at h0; set b := c * tan c; set t := π * x; set s := π * y
  have hpoly : b * (t ^ 2 + t * s + s ^ 2 + b ^ 2) = 0 := by field_simp [ht, hs, hu] at h0; nlinarith
  have := (mul_eq_zero.mp hpoly).resolve_left hb0.ne'
  nlinarith [sq_nonneg (t + s), sq_nonneg t, sq_nonneg s, sq_pos_of_pos hb0]

lemma group_fibers {X B : Type*} [Fintype X] [Fintype B] (f : X → B) :
    ∃ (n : ℕ) (q : Fin n → Fin 3 → X), Function.Injective (fun p : Fin n × Fin 3 => q p.1 p.2) ∧
      (∀ i j k, f (q i j) = f (q i k)) ∧ Fintype.card X ≤ 3 * n + 2 * Fintype.card B := by
  classical
  let C : B → Type _ := fun b => {x : X // f x = b}
  let I := (b : B) × Fin (Fintype.card (C b) / 3)
  let pick (i : I) (j : Fin 3) : C i.1 := (Fintype.equivFin (C i.1)).symm ⟨3 * i.2.val + j.val, by have := i.2.isLt; have := j.isLt; omega⟩
  let q (i : I) (j : Fin 3) : X := (pick i j).val
  have hf (i : I) (j : Fin 3) : f (q i j) = i.1 := (pick i j).property
  have hq : Function.Injective (fun p : I × Fin 3 => q p.1 p.2) := by
    rintro ⟨⟨b, i⟩, j⟩ ⟨⟨b', i'⟩, j'⟩ h
    have hb : b = b' := (hf ⟨b, i⟩ j).symm.trans ((congrArg f h).trans (hf ⟨b', i'⟩ j'))
    subst b'
    have he : pick ⟨b, i⟩ j = pick ⟨b, i'⟩ j' := Subtype.ext h
    have hv := congrArg (fun z => ((Fintype.equivFin (C b)) z).val) he
    simp only [pick, Equiv.apply_symm_apply] at hv
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    subst i'; subst j'; rfl
  have hcard : Fintype.card X = ∑ b, Fintype.card (C b) := by rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  have hI : Fintype.card I = ∑ b, Fintype.card (C b) / 3 := by simp [I]
  have hcount : Fintype.card X ≤ 3 * Fintype.card I + 2 * Fintype.card B := by
    rw [hcard, hI, mul_sum]
    calc ∑ b, Fintype.card (C b) ≤ ∑ b, (3 * (Fintype.card (C b) / 3) + 2) := sum_le_sum fun b _ => by omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  refine ⟨Fintype.card I, fun i j => q ((Fintype.equivFin I).symm i) j, fun p p' he => ?_, fun _ _ _ => (hf _ _).trans (hf _ _).symm, hcount⟩
  have he' : ((Fintype.equivFin I).symm p.1, p.2) = ((Fintype.equivFin I).symm p'.1, p'.2) := hq he
  have hi := congrArg (fun z : I × Fin 3 => (Fintype.equivFin I) z.1) he'; have hj := congrArg Prod.snd he'; exact Prod.ext (by simpa using hi) hj

theorem packing :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℕ, ∀ (Y : Finset ℝ) (a : ℝ), M ≤ Y.card → (∀ y ∈ Y, a ≤ y ∧ y ≤ a + 4 * Y.card) →
      ∃ (n : ℕ) (x : Fin n → Fin 3 → ℝ), (∀ i j, x i j ∈ Y) ∧ Function.Injective (fun p : Fin n × Fin 3 => x p.1 p.2) ∧
        (∀ i j k, |x i j - x i k| ≤ 100) ∧ b * Y.card ≤ (∑ i, (K (x i 0 - x i 1) ^ 2 + K (x i 1 - x i 2) ^ 2 + K (x i 0 - x i 2) ^ 2)) / 4 := by
  classical
  have hK : Continuous K := ((continuous_sinc.comp ((continuous_const.mul continuous_id).sub continuous_const)).add
    (continuous_sinc.comp ((continuous_const.mul continuous_id).add continuous_const))).div_const _
  let E : ℝ × ℝ → ℝ := fun p => K p.1 ^ 2 + K p.2 ^ 2 + K (p.1 + p.2) ^ 2
  obtain ⟨η, hη, hbd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' (f := E) (s := Set.Icc (-100 : ℝ) 100 ×ˢ Set.Icc (-100 : ℝ) 100) (a := (0 : ℝ))
    ((((hK.comp continuous_fst).pow 2).add ((hK.comp continuous_snd).pow 2)).add ((hK.comp (continuous_fst.add continuous_snd)).pow 2)).continuousOn
    fun p _ => by by_contra h; exact no_three_zeros p.1 p.2 ⟨by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))],
      by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))], by nlinarith [sq_nonneg (K p.1), sq_nonneg (K p.2), sq_nonneg (K (p.1 + p.2))]⟩
  refine ⟨η / 16, by positivity, 100, fun Y a hm hY => ?_⟩
  let B := Y.card / 25 + 1
  have htop : (4 : ℝ) * Y.card < 100 * (B : ℝ) := by exact_mod_cast (show 4 * Y.card < 100 * B by dsimp [B]; omega)
  let bucket (y : Y) : Fin B := ⟨⌊((y : ℝ) - a) / 100⌋₊, (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hY y y.2).1) (by norm_num))).2
    ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by nlinarith [(hY y y.2).2]))⟩
  obtain ⟨n, q, hq, hb, hcount⟩ := group_fibers bucket
  have hd : ∀ i j k, |(q i j : ℝ) - (q i k : ℝ)| ≤ 100 := fun i j k => by
    have he : ⌊((q i j : ℝ) - a) / 100⌋₊ = ⌊((q i k : ℝ) - a) / 100⌋₊ := congrArg Fin.val (hb i j k)
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY _ (q i j).2).1) (by norm_num : (0 : ℝ) ≤ 100))
    have h2 := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hY _ (q i k).2).1) (by norm_num : (0 : ℝ) ≤ 100))
    have h3 := Nat.lt_floor_add_one (((q i j : ℝ) - a) / 100); have h4 := Nat.lt_floor_add_one (((q i k : ℝ) - a) / 100)
    rw [he] at h1 h3; exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [Fintype.card_coe, Fintype.card_fin] at hcount
  have hn' : (Y.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show Y.card ≤ 4 * n by dsimp [B] at hcount; omega)
  refine ⟨n, fun i j => (q i j).val, fun i j => (q i j).2, fun _ _ h => hq (Subtype.ext h), hd, ?_⟩
  have hs : (n : ℝ) * η ≤ ∑ i, (K ((q i 0 : ℝ) - q i 1) ^ 2 + K ((q i 1 : ℝ) - q i 2) ^ 2 + K ((q i 0 : ℝ) - q i 2) ^ 2) :=
    (by simp : (n : ℝ) * η = ∑ _i : Fin n, η).trans_le (sum_le_sum fun i _ => by
      have h := hbd ((q i 0 : ℝ) - q i 1, (q i 1 : ℝ) - q i 2) ⟨abs_le.mp (hd i 0 1), abs_le.mp (hd i 1 2)⟩
      dsimp only [E] at h; rwa [show ((q i 0 : ℝ) - q i 1) + ((q i 1 : ℝ) - q i 2) = (q i 0 : ℝ) - q i 2 by ring] at h)
  nlinarith [mul_le_mul_of_nonneg_left hn' hη.le]

end OMA.ZetaPacking
end
end


section
noncomputable section

open ZetaZeros Filter Classical MeasureTheory Topology AddCircle Finset Real Matrix
open Complex (conj_ofReal conj_I conj_conj ofReal_re ofReal_im norm_real norm_exp abs_re_le_norm)
open intervalIntegral (integral_of_le integral_mono_on integral_congr integral_add_adjacent_intervals integral_eq_sub_of_hasDerivAt integral_mul_deriv_eq_deriv_mul)
open scoped BigOperators ComplexConjugate

namespace OMA_R2H3

abbrev rZ := riemannZeta
abbrev ordZ := analyticOrderNatAt riemannZeta
abbrev cI := Complex.I
abbrev cexp := Complex.exp
abbrev mtC := ZetaZeros.montgomeryTaylorConst
abbrev Ztype := {s : ℂ // rZ s = 0 ∧ 0 < s.re ∧ s.re < 1}

def psiMT (s : ℝ) : ℝ := cos (sqrt 2 * s)
def Vw (L u : ℝ) : ℝ := sqrt (max 0 (cos (sqrt 2 * (u / L)))) * smoothTransition (L / 2 - |u|)
def Vh (L : ℝ) (z : ℂ) : ℂ := ∫ u : ℝ, (Vw L u : ℂ) * cexp (cI * z * (u : ℂ))

lemma cos_ge_three_fourths {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ L / 2) : 3 / 4 ≤ cos (sqrt 2 * (t / L)) := by
  have h1 := one_sub_sq_div_two_le_cos (x := sqrt 2 * (t / L))
  have ht2 : t ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hq : t ^ 2 / L ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have : (sqrt 2 * (t / L)) ^ 2 ≤ 1 / 2 := by rw [mul_pow, div_pow, sq_sqrt (by norm_num)]; linarith
  linarith

lemma Vw_supp {L t : ℝ} (ht : L / 2 ≤ |t|) : Vw L t = 0 := by
  unfold Vw; rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma Vw_eq_sqrt {L t : ℝ} (hL : 0 < L) : Vw L t = sqrt (cos (sqrt 2 * (t / L))) * smoothTransition (L / 2 - |t|) := by
  unfold Vw; by_cases ht : |t| ≤ L / 2
  · rw [max_eq_right (by linarith [cos_ge_three_fourths hL ht])]
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]

lemma Vw_even (L t : ℝ) : Vw L (-t) = Vw L t := by unfold Vw; rw [abs_neg, neg_div, mul_neg, cos_neg]

lemma Vw_continuous (L : ℝ) : Continuous (Vw L) :=
  (continuous_sqrt.comp (continuous_const.max (continuous_cos.comp
    (continuous_const.mul (continuous_id.div_const L))))).mul (smoothTransition.continuous.comp (continuous_const.sub continuous_abs))

lemma Vw_nonneg (L t : ℝ) : 0 ≤ Vw L t := mul_nonneg (sqrt_nonneg _) (smoothTransition.nonneg _)
lemma Vw_le_one (L t : ℝ) : Vw L t ≤ 1 :=
  mul_le_one₀ (sqrt_le_one.mpr (max_le zero_le_one (cos_le_one _))) (smoothTransition.nonneg _) (smoothTransition.le_one _)

lemma integral_eq_interval_of_supp {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf : ∀ t, L / 2 ≤ |t| → f t = 0) :
    ∫ t : ℝ, f t = ∫ t in (-(L / 2))..(L / 2), f t := by
  rw [integral_of_le (by linarith)]; symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hf t ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma ramp_ev_pos {L t : ℝ} (hL : 6 ≤ L) (ht : 0 ≤ t) :
    (fun x : ℝ => smoothTransition (L / 2 - |x|)) =ᶠ[𝓝 t] fun x => smoothTransition (L / 2 - x) := by
  rcases lt_or_eq_of_le ht with hp | rfl
  · exact eventually_of_mem (Ioi_mem_nhds hp) fun x hx => by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  · exact eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num)) fun x hx => by
      rw [Metric.mem_ball, dist_zero_right, norm_eq_abs] at hx
      dsimp only; rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith [(abs_lt.mp hx).2])]

lemma ramp_contDiff {L : ℝ} (hL : 6 ≤ L) : ContDiff ℝ 2 (fun t : ℝ => smoothTransition (L / 2 - |t|)) := by
  rw [contDiff_iff_contDiffAt]; intro t
  rcases le_or_gt 0 t with ht | ht
  · exact ((smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)).contDiffAt.congr_of_eventuallyEq (ramp_ev_pos hL ht)
  · exact (((smoothTransition.contDiff (n := 2)).comp (contDiff_const.add contDiff_id)).contDiffAt).congr_of_eventuallyEq
      (show (fun x : ℝ => smoothTransition (L / 2 - |x|)) =ᶠ[𝓝 t] fun x => smoothTransition (L / 2 + x) from
        eventually_of_mem (Iio_mem_nhds ht) fun x hx => by dsimp only; rw [abs_of_neg (Set.mem_Iio.mp hx), sub_neg_eq_add])

lemma Vw_contDiff {L : ℝ} (hL : 6 ≤ L) : ContDiff ℝ 2 (Vw L) := by
  have hLpos : 0 < L := by linarith
  rw [show Vw L = fun t => sqrt (cos (sqrt 2 * (t / L))) * smoothTransition (L / 2 - |t|) from funext fun _ => Vw_eq_sqrt hLpos,
    contDiff_iff_contDiffAt]; intro t
  by_cases ht : |t| < 3 * L / 5
  · refine ContDiffAt.mul ?_ ((ramp_contDiff hL).contDiffAt)
    refine ((contDiffAt_sqrt ?_).comp t (((contDiff_cos.comp (contDiff_const.mul (contDiff_id.div_const L))).contDiffAt)))
    have harg : |sqrt 2 * (t / L)| < π / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (sqrt_pos.mpr (by norm_num)), abs_of_pos hLpos]
      have : sqrt 2 ≤ 3 / 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
      have : |t| / L < 3 / 5 := by rw [div_lt_iff₀ hLpos]; linarith
      nlinarith [pi_gt_three, div_nonneg (abs_nonneg t) hLpos.le]
    exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], (abs_lt.mp harg).2⟩).ne'
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : L / 2 < |t|)) fun x hx => by
        dsimp only; have hlt : L / 2 < |x| := hx; rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero])

lemma cd2_d {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
  (show ContDiff ℝ 1 (deriv f) from (contDiff_succ_iff_deriv.mp hf).2.2).differentiable (by norm_num)

lemma cd2_c {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  (show ContDiff ℝ 1 (deriv f) from (contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv (by norm_num)

lemma exists_Vw_deriv2_bound :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ L : ℝ, 8 ≤ L → ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L := by
  have hst := smoothTransition.contDiff (n := 2)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hst.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (cd2_c hst).continuousOn
  let M1' := max M1 0; let M2' := max M2 0
  have hst_out : ∀ x ∉ Set.Icc (0 : ℝ) 1, deriv smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact eventually_of_mem (Iio_mem_nhds h) fun y hy => by
        rw [(show smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) from eventually_of_mem (Iio_mem_nhds hy) fun z hz => smoothTransition.zero_of_nonpos (le_of_lt hz)).deriv_eq, deriv_const]
    · exact eventually_of_mem (Ioi_mem_nhds h) fun y hy => by
        rw [(show smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) from eventually_of_mem (Ioi_mem_nhds hy) fun z hz => smoothTransition.one_of_one_le (le_of_lt hz)).deriv_eq, deriv_const]
  have hd1_all : ∀ x : ℝ, |deriv smoothTransition x| ≤ M1' := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h := hM1 x hx; rw [norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [(hst_out x hx).self_of_nhds, abs_zero]; exact le_max_right _ _
  have hd2_all : ∀ x : ℝ, |deriv (deriv smoothTransition) x| ≤ M2' := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h := hM2 x hx; rw [norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [(hst_out x hx).deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  refine ⟨1 + 2 * M1' + M2', by positivity, fun L hL => ?_⟩
  have hLpos : 0 < L := by linarith
  let c : ℝ := sqrt 2 / L
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 2 / L := div_le_div_of_nonneg_right (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]) hLpos.le
  let f : ℝ → ℝ := fun t => sqrt (cos (c * t))
  let g : ℝ → ℝ := fun t => smoothTransition (L / 2 - |t|)
  have hphi_eq : Vw L = fun t => f t * g t := funext fun t => by rw [Vw_eq_sqrt hLpos]; dsimp [f, g, c]; congr 3; ring
  have hf_cos : ∀ x, |x| ≤ 5 * L / 8 → 1 / 2 ≤ cos (c * x) := fun x hx => by
    have hsq : x ^ 2 ≤ (5 * L / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hcx : (c * x) ^ 2 ≤ 1 := by
      rw [mul_pow, show c ^ 2 = 2 / L ^ 2 by dsimp [c]; rw [div_pow, sq_sqrt (by norm_num)]]
      calc 2 / L ^ 2 * x ^ 2 ≤ 2 / L ^ 2 * (5 * L / 8) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 25 / 32 := by field_simp [hLpos.ne']; ring
        _ ≤ 1 := by norm_num
    linarith [one_sub_sq_div_two_le_cos (x := c * x)]
  have hf_d1 : ∀ x, |x| ≤ 5 * L / 8 → HasDerivAt f (-(c / 2) * sin (c * x) / sqrt (cos (c * x))) x := fun x hx => by
    have hp : 0 < cos (c * x) := by linarith [hf_cos x hx]
    have h1 : HasDerivAt (fun y => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    dsimp only [f]; exact (((hasDerivAt_cos (c * x)).comp x h1).sqrt hp.ne').congr_deriv (by simp only [Function.comp_apply]; field_simp [(sqrt_pos.mpr hp).ne'])
  have hf_d2 : ∀ t, |t| ≤ L / 2 → HasDerivAt (deriv f) (-(c ^ 2 / 4) * (2 * cos (c * t) ^ 2 + sin (c * t) ^ 2) /
      (cos (c * t) * sqrt (cos (c * t)))) t := fun t ht => by
    have hev : deriv f =ᶠ[𝓝 t] fun x => -(c / 2) * sin (c * x) / sqrt (cos (c * x)) :=
      eventually_of_mem (Metric.ball_mem_nhds t (show 0 < L / 8 by positivity)) fun x hx =>
        (hf_d1 x (by rw [Metric.mem_ball, dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x t])).deriv
    have hp : 0 < cos (c * t) := by linarith [hf_cos t (by linarith)]
    have h1 : HasDerivAt (fun y => c * y) c t := by simpa using (hasDerivAt_id t).const_mul c
    refine (((((hasDerivAt_sin (c * t)).comp t h1).const_mul (-(c / 2))).div
      (((hasDerivAt_cos (c * t)).comp t h1).sqrt hp.ne') (sqrt_pos.mpr hp).ne').congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Function.comp_apply]; field_simp [hp.ne', (sqrt_pos.mpr hp).ne']; nlinarith [sq_sqrt hp.le]
  have hpt_pos : ∀ t : ℝ, 0 ≤ t → t ≤ L / 2 → |deriv (deriv (Vw L)) t| ≤ 1 + 2 * M1' + M2' := fun t ht0 htL => by
    have habs : |t| ≤ L / 2 := by rwa [abs_of_nonneg ht0]
    have hcos := hf_cos t (by linarith)
    have hsqc : 1 / 2 ≤ sqrt (cos (c * t)) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hf0 : |f t| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_one.mpr (cos_le_one _)
    have hf1 : |deriv f t| ≤ 1 / 2 := by
      rw [(hf_d1 t (by linarith)).deriv, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < c / 2), abs_of_pos (by linarith : 0 < sqrt (cos (c * t)))]
      calc c / 2 * |sin (c * t)| / sqrt (cos (c * t)) ≤ (2 / L / 2) * 1 / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul (div_le_div_of_nonneg_right hc_le (by norm_num)) (abs_sin_le_one _) (abs_nonneg _) (by positivity)) (by norm_num) hsqc
        _ = 2 / L := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have hf2 : |deriv (deriv f) t| ≤ 1 := by
      rw [(hf_d2 t habs).deriv, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < c ^ 2 / 4),
        abs_of_nonneg (by positivity : 0 ≤ 2 * cos (c * t) ^ 2 + sin (c * t) ^ 2), abs_of_pos (by positivity : 0 < cos (c * t) * sqrt (cos (c * t)))]
      have hnum : 2 * cos (c * t) ^ 2 + sin (c * t) ^ 2 ≤ 2 := by nlinarith [sin_sq_add_cos_sq (c * t), cos_sq_le_one (c * t)]
      have hc2 : c ^ 2 / 4 ≤ 1 / L ^ 2 := by have := pow_le_pow_left₀ hc_pos.le hc_le 2; linarith [show (2 / L) ^ 2 / 4 = 1 / L ^ 2 by ring]
      calc c ^ 2 / 4 * (2 * cos (c * t) ^ 2 + sin (c * t) ^ 2) / (cos (c * t) * sqrt (cos (c * t)))
          ≤ (1 / L ^ 2) * 2 / (1 / 4) := div_le_div₀ (by positivity) (mul_le_mul hc2 hnum (by positivity) (by positivity)) (by norm_num) (by nlinarith)
        _ = 8 / L ^ 2 := by ring
        _ ≤ 1 := by rw [div_le_one (sq_pos_of_pos hLpos)]; nlinarith
    have hg_cont : ContDiff ℝ 2 g := ramp_contDiff (by linarith)
    have hg0 : |g t| ≤ 1 := by rw [abs_of_nonneg (smoothTransition.nonneg _)]; exact smoothTransition.le_one _
    have hg_ev := ramp_ev_pos (by linarith : 6 ≤ L) ht0
    have hgd1_ev : deriv g =ᶠ[𝓝 t] fun x => -deriv smoothTransition (L / 2 - x) := hg_ev.deriv.mono fun x hx => by
      rw [hx]; simpa [Function.comp_def] using ((hst.differentiable (by norm_num) (L / 2 - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub (L / 2))).deriv
    have hgd2_eq : deriv (deriv g) t = deriv (deriv smoothTransition) (L / 2 - t) := by
      rw [hgd1_ev.deriv_eq]
      simpa [Function.comp_def] using (((cd2_d hst (L / 2 - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub (L / 2))).neg).deriv
    have hg1 : |deriv g t| ≤ M1' := by rw [hgd1_ev.self_of_nhds, abs_neg]; exact hd1_all _
    have hg2 : |deriv (deriv g) t| ≤ M2' := by rw [hgd2_eq]; exact hd2_all _
    have hpd1 : deriv (fun x => f x * g x) =ᶠ[𝓝 t] fun x => deriv f x * g x + f x * deriv g x :=
      eventually_of_mem (Metric.ball_mem_nhds t (show 0 < L / 8 by positivity)) fun x hx =>
        deriv_mul (hf_d1 x (by rw [Metric.mem_ball, dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x t])).differentiableAt (hg_cont.differentiable (by norm_num) x)
    have hpd2 : deriv (deriv (Vw L)) t = deriv (deriv f) t * g t + 2 * (deriv f t * deriv g t) + f t * deriv (deriv g) t := by
      rw [hphi_eq, hpd1.deriv_eq]
      have hd := ((((hf_d2 t habs).differentiableAt.hasDerivAt).mul (hg_cont.differentiable (by norm_num) t).hasDerivAt).add
        (((hf_d1 t (by linarith)).differentiableAt.hasDerivAt).mul (cd2_d hg_cont t).hasDerivAt)).deriv
      change deriv (deriv f * g + f * deriv g) t = _; rw [hd]; ring
    rw [hpd2]
    have h1 := mul_le_mul hf2 hg0 (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hf1 hg1 (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hf0 hg2 (abs_nonneg _) zero_le_one
    calc _ ≤ |deriv (deriv f) t * g t| + |2 * (deriv f t * deriv g t)| + |f t * deriv (deriv g) t| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (deriv f) t| * |g t| + 2 * (|deriv f t| * |deriv g t|) + |f t| * |deriv (deriv g) t| := by
          simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ ≤ 1 + 2 * M1' + M2' := by linarith [le_max_right M1 0]
  have heven2 : ∀ t, deriv (deriv (Vw L)) (-t) = deriv (deriv (Vw L)) t := fun t => by
    have h1 : ∀ x, deriv (Vw L) (-x) = -deriv (Vw L) x := fun x => by
      have := deriv_comp_neg (Vw L) x; rw [show (fun y => Vw L (-y)) = Vw L from funext (Vw_even L)] at this; linarith
    have := deriv_comp_neg (deriv (Vw L)) t
    rw [show (fun x => deriv (Vw L) (-x)) = -deriv (Vw L) from funext h1, deriv.neg] at this; linarith
  have hpt : ∀ t ∈ Set.Icc (-(L / 2)) (L / 2), |deriv (deriv (Vw L)) t| ≤ 1 + 2 * M1' + M2' := fun t ht => by
    rcases le_or_gt 0 t with h | h
    · exact hpt_pos t h ht.2
    · rw [← heven2 t]; exact hpt_pos (-t) (by linarith) (by linarith [ht.1])
  calc ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t|
      ≤ ∫ _t in (-(L / 2))..(L / 2), (1 + 2 * M1' + M2') :=
        integral_mono_on (by linarith) ((cd2_c (Vw_contDiff (by linarith))).abs.intervalIntegrable _ _) intervalIntegrable_const hpt
    _ = (1 + 2 * M1' + M2') * L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma norm_VHat_le_ibp {L : ℝ} (hL : 8 ≤ L) {Cφ : ℝ}
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ)
    {z : ℂ} (hy : |z.im| ≤ 1 / 2) (hr : z.re ≠ 0) :
    ‖Vh L z‖ ≤ rexp (L / 4) * Cφ / z.re ^ 2 := by
  have hLpos : 0 < L := by linarith
  set w : ℂ := cI * z
  have hw_ne : w ≠ 0 := fun h0 => hr (by have := congrArg Complex.im h0; simpa [w] using this)
  have hr_le_w : |z.re| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  have hphiC : ContDiff ℝ 2 (Vw L) := Vw_contDiff (by linarith)
  have hzero_bdy : ∀ s ∈ ({-(L / 2), L / 2} : Set ℝ), Vw L s = 0 ∧ deriv (Vw L) s = 0 := fun s hs => by
    have habs : |s| = L / 2 := by rcases hs with rfl | rfl <;> [rw [abs_neg]; skip] <;> exact abs_of_pos (by linarith)
    refine ⟨Vw_supp habs.ge, ?_⟩
    rcases hs with rfl | rfl
    · have h1 : HasDerivWithinAt (Vw L) 0 (Set.Iic (-(L / 2))) (-(L / 2)) :=
        (hasDerivWithinAt_const (-(L / 2)) (Set.Iic (-(L / 2))) (0 : ℝ)).congr (fun x hx => Vw_supp (by rw [abs_of_nonpos (by linarith [Set.mem_Iic.mp hx])]; linarith [Set.mem_Iic.mp hx])) (Vw_supp habs.ge)
      rw [← (hphiC.differentiable (by norm_num) (-(L / 2))).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (-(L / 2)) _ (Set.mem_Iic.mpr le_rfl)),
        h1.derivWithin (uniqueDiffOn_Iic (-(L / 2)) _ (Set.mem_Iic.mpr le_rfl))]
    · have h1 : HasDerivWithinAt (Vw L) 0 (Set.Ici (L / 2)) (L / 2) :=
        (hasDerivWithinAt_const (L / 2) (Set.Ici (L / 2)) (0 : ℝ)).congr (fun x hx => Vw_supp (by rw [abs_of_nonneg (by linarith [Set.mem_Ici.mp hx])]; exact Set.mem_Ici.mp hx)) (Vw_supp habs.ge)
      rw [← (hphiC.differentiable (by norm_num) (L / 2)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (L / 2) _ (Set.mem_Ici.mpr le_rfl)),
        h1.derivWithin (uniqueDiffOn_Ici (L / 2) _ (Set.mem_Ici.mpr le_rfl))]
  have hce : Continuous (fun t : ℝ => cexp (w * (t : ℂ))) := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp : ∀ (u : ℝ → ℝ), Differentiable ℝ u → Continuous (deriv u) → u (-(L / 2)) = 0 → u (L / 2) = 0 →
      ∫ t in (-(L / 2))..(L / 2), (u t : ℂ) * cexp (w * (t : ℂ)) =
        -(1 / w) * ∫ t in (-(L / 2))..(L / 2), ((deriv u t : ℝ) : ℂ) * cexp (w * (t : ℂ)) := fun u hu hcu hL0 hR0 => by
    have h := integral_mul_deriv_eq_deriv_mul (u := fun t : ℝ => (u t : ℂ)) (v := fun t : ℝ => cexp (w * (t : ℂ)) / w)
      (u' := fun t : ℝ => ((deriv u t : ℝ) : ℂ)) (v' := fun t : ℝ => cexp (w * (t : ℂ))) (a := -(L / 2)) (b := L / 2)
      (fun t _ => (hu t).hasDerivAt.ofReal_comp)
      (fun t _ => ((show HasDerivAt (fun x : ℝ => w * (x : ℂ)) w t by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w).cexp.div_const w).congr_deriv (mul_div_cancel_right₀ _ hw_ne))
      ((Complex.continuous_ofReal.comp hcu).intervalIntegrable _ _) (hce.intervalIntegrable _ _)
    rw [hR0, hL0] at h; simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at h
    rw [h, neg_mul, ← intervalIntegral.integral_const_mul]; congr 1
    exact integral_congr fun t _ => by ring
  have htotal : Vh L z = (1 / w ^ 2) * ∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (Vw L)) t : ℝ) : ℂ) * cexp (w * (t : ℂ)) := by
    rw [Vh, integral_eq_interval_of_supp hLpos _ (fun t ht => by rw [Vw_supp ht]; simp)]
    rw [hibp (Vw L) (hphiC.differentiable (by norm_num)) (hphiC.continuous_deriv (by norm_num)) (hzero_bdy _ (Or.inl rfl)).1 (hzero_bdy _ (Or.inr rfl)).1,
      hibp (deriv (Vw L)) (cd2_d hphiC) (cd2_c hphiC) (hzero_bdy _ (Or.inl rfl)).2 (hzero_bdy _ (Or.inr rfl)).2]
    ring
  rw [htotal, norm_mul, norm_div, norm_one, norm_pow]
  have hint_norm : ‖∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (Vw L)) t : ℝ) : ℂ) * cexp (w * (t : ℂ))‖ ≤ rexp (L / 4) * Cφ :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans <|
      (integral_mono_on (by linarith) (((Complex.continuous_ofReal.comp (cd2_c hphiC)).mul hce).norm.intervalIntegrable _ _)
        (((cd2_c hphiC).abs.const_mul (rexp (L / 4))).intervalIntegrable _ _) fun t ht => by
        simp only [Pi.mul_apply, Function.comp_apply]; rw [norm_mul, norm_real, norm_eq_abs, norm_exp, mul_comm (rexp (L / 4))]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
        rw [show (w * (t : ℂ)).re = -z.im * t by simp [w, Complex.mul_re]]
        have h1 : -z.im * t ≤ |z.im| * |t| := by simpa [abs_neg, abs_mul] using le_abs_self (-z.im * t)
        nlinarith [abs_nonneg z.im, abs_nonneg t, abs_le.mpr ht]).trans
        (by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hCφ (exp_pos _).le)
  have h1w : 1 / ‖w‖ ^ 2 ≤ 1 / z.re ^ 2 := by
    rw [← sq_abs z.re]; exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero (abs_ne_zero.mpr hr)) (pow_le_pow_left₀ (abs_nonneg _) hr_le_w 2)
  calc _ ≤ (1 / z.re ^ 2) * (rexp (L / 4) * Cφ) := mul_le_mul h1w hint_norm (norm_nonneg _) (by positivity)
    _ = rexp (L / 4) * Cφ / z.re ^ 2 := by ring

lemma VHat_conj (L : ℝ) (z : ℂ) : Vh L (conj z) = conj (Vh L z) := by
  unfold Vh; rw [← integral_conj, ← integral_neg_eq_self (f := fun u : ℝ => (Vw L u : ℂ) * cexp (cI * conj z * (u : ℂ)))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only; rw [Vw_even, map_mul, conj_ofReal, ← Complex.exp_conj]; congr 2; simp [map_mul, conj_I, conj_ofReal]

lemma VHat_real_im (L r : ℝ) : (Vh L (r : ℂ)).im = 0 := by
  have h := congrArg Complex.im (VHat_conj L (r : ℂ)); rw [conj_ofReal] at h; simp only [Complex.conj_im] at h; linarith

lemma VHat_ofReal (L r : ℝ) : Vh L (r : ℂ) = ((Vh L (r : ℂ)).re : ℂ) :=
  Complex.ext (by simp) (by simp [VHat_real_im])

lemma integral_cos_half (a : ℝ) : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), cos (a * s) = sinc (a / 2) := by
  by_cases ha : a = 0
  · subst ha; simp; norm_num
  · rw [integral_eq_sub_of_hasDerivAt (f := fun s => sin (a * s) / a)
      (fun s _ => (((hasDerivAt_sin (a * s)).comp s (by simpa using (hasDerivAt_id s).const_mul a)).div_const a).congr_deriv (mul_div_cancel_right₀ _ ha))
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      show a * -(1 / 2 : ℝ) = -(a / 2) by ring, show a * (1 / 2 : ℝ) = a / 2 by ring, sin_neg, sinc_of_ne_zero (div_ne_zero ha two_ne_zero)]
    field_simp [ha]; ring

lemma integral_cos_psiMT : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s = sqrt 2 * sin (1 / sqrt 2) := by
  have hs : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsq : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : sqrt 2 / 2 = 1 / sqrt 2 := by field_simp [hs.ne']; linarith
  change ∫ s in (-(1 / 2 : ℝ))..(1 / 2), cos (sqrt 2 * s) = _
  rw [integral_cos_half, h1, sinc_of_ne_zero (by positivity)]; field_simp [hs.ne']

lemma integral_cos_psiMT_ge : 1 / 2 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s := by
  rw [integral_cos_psiMT]
  have hs : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have h1 : sqrt 2 * (1 / sqrt 2 - (1 / sqrt 2) ^ 3 / 6) = 11 / 12 := by field_simp [hs.ne']; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [mul_lt_mul_of_pos_left (sin_gt_sub_cube (show 0 < 1 / sqrt 2 by positivity)) hs]

lemma integral_Vw_sq_cos_close {L : ℝ} (hL : 8 ≤ L) (x : ℝ) :
    |(∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * x * u / L)) / L - ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s * cos (2 * π * x * s)| ≤ 2 / L := by
  have hLpos : 0 < L := by linarith
  have hchg : (∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * x * u / L)) / L = ∫ s in (-(1 / 2 : ℝ))..(1 / 2), Vw L (L * s) ^ 2 * cos (2 * π * x * s) := by
    rw [integral_eq_interval_of_supp hLpos _ (fun u hu => by rw [Vw_supp hu]; simp)]
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun u => Vw L u ^ 2 * cos (2 * π * x * u / L)) (a := -(1 / 2)) (b := 1 / 2) hLpos.ne'
    rw [show L * -(1 / 2 : ℝ) = -(L / 2) by ring, show L * (1 / 2 : ℝ) = L / 2 by ring, smul_eq_mul, inv_mul_eq_div] at hsub
    rw [← hsub]; exact integral_congr fun s _ => by congr 2; field_simp [hLpos.ne']
  have hint1 : IntervalIntegrable (fun s : ℝ => Vw L (L * s) ^ 2 * cos (2 * π * x * s)) volume (-(1 / 2)) (1 / 2) :=
    ((((Vw_continuous L).comp (continuous_const.mul continuous_id)).pow 2).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ => psiMT s * cos (2 * π * x * s)) volume (-(1 / 2)) (1 / 2) :=
    ((continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hchg, ← intervalIntegral.integral_sub hint1 hint2]
  let d : ℝ → ℝ := fun s => |Vw L (L * s) ^ 2 * cos (2 * π * x * s) - psiMT s * cos (2 * π * x * s)|
  have hd_cont : Continuous d :=
    ((((Vw_continuous L).comp (continuous_const.mul continuous_id)).pow 2).mul (continuous_cos.comp (continuous_const.mul continuous_id)) |>.sub
      ((continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_cos.comp (continuous_const.mul continuous_id)))).abs
  have hvw_eq : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Vw L (L * s) ^ 2 = psiMT s * smoothTransition (L / 2 - |L * s|) ^ 2 := fun s hs => by
    have hcos : 0 ≤ cos (sqrt 2 * s) := by simpa using (show (0 : ℝ) ≤ 3 / 4 by norm_num).trans (cos_ge_three_fourths (L := 1) one_pos (by simpa using abs_le.mpr hs))
    rw [Vw_eq_sqrt hLpos, mul_pow, show L * s / L = s by field_simp [hLpos.ne'], sq_sqrt hcos]; rfl
  have hd_le1 : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), d s ≤ 1 := fun s hs => by
    dsimp [d]; rw [← sub_mul, hvw_eq s hs, show psiMT s * smoothTransition (L / 2 - |L * s|) ^ 2 - psiMT s = psiMT s * (smoothTransition (L / 2 - |L * s|) ^ 2 - 1) by ring, abs_mul, abs_mul]
    have h2 : |smoothTransition (L / 2 - |L * s|) ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [smoothTransition.nonneg (L / 2 - |L * s|), smoothTransition.le_one (L / 2 - |L * s|)], by nlinarith [smoothTransition.nonneg (L / 2 - |L * s|), smoothTransition.le_one (L / 2 - |L * s|)]⟩
    exact (mul_le_mul (mul_le_mul (abs_cos_le_one _) h2 (abs_nonneg _) zero_le_one) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h18 : 1 / L ≤ 1 / 8 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  have h1L : 0 < 1 / L := by positivity
  have hd_zero : ∀ s ∈ Set.Icc (-(1 / 2 - 1 / L)) (1 / 2 - 1 / L), d s = 0 := fun s hs => by
    dsimp [d]; rw [hvw_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have habs : |L * s| ≤ L / 2 - 1 := by
      rw [abs_mul, abs_of_pos hLpos]; have := mul_le_mul_of_nonneg_left (abs_le.mpr hs) hLpos.le
      rwa [show L * (1 / 2 - 1 / L) = L / 2 - 1 by field_simp [hLpos.ne']] at this
    rw [smoothTransition.one_of_one_le (by linarith), one_pow, mul_one, sub_self, abs_zero]
  have hle_abs : |∫ s in (-(1 / 2 : ℝ))..(1 / 2), (Vw L (L * s) ^ 2 * cos (2 * π * x * s) - psiMT s * cos (2 * π * x * s))| ≤ ∫ s in (-(1 / 2 : ℝ))..(1 / 2), d s := by
    simpa [norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun s => Vw L (L * s) ^ 2 * cos (2 * π * x * s) - psiMT s * cos (2 * π * x * s)) (by norm_num)
  have hsplit : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), d s =
      (∫ s in (-(1 / 2 : ℝ))..(-(1 / 2 - 1 / L)), d s) + (∫ s in (-(1 / 2 - 1 / L))..(1 / 2 - 1 / L), d s) + ∫ s in (1 / 2 - 1 / L)..(1 / 2), d s := by
    have ha := integral_add_adjacent_intervals (hd_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (-(1 / 2 - 1 / L))) (hd_cont.intervalIntegrable (μ := volume) (-(1 / 2 - 1 / L)) (1 / 2 - 1 / L))
    have hb := integral_add_adjacent_intervals (hd_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2 - 1 / L)) (hd_cont.intervalIntegrable (μ := volume) (1 / 2 - 1 / L) (1 / 2))
    linarith
  have hmid : ∫ s in (-(1 / 2 - 1 / L))..(1 / 2 - 1 / L), d s = 0 := by
    rw [integral_congr fun s hs => hd_zero s (by rwa [Set.uIcc_of_le (by linarith)] at hs)]; simp
  have hleft : ∫ s in (-(1 / 2 : ℝ))..(-(1 / 2 - 1 / L)), d s ≤ 1 / L :=
    (integral_mono_on (by linarith) (hd_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs => hd_le1 s ⟨hs.1, by linarith [hs.2]⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hright : ∫ s in (1 / 2 - 1 / L)..(1 / 2), d s ≤ 1 / L :=
    (integral_mono_on (by linarith) (hd_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs => hd_le1 s ⟨by linarith [hs.1], hs.2⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  linarith [show 1 / L + 1 / L = 2 / L by ring]

lemma integral_Vw_sq_ge {L : ℝ} (hL : 8 ≤ L) : L / 4 ≤ ∫ u : ℝ, Vw L u ^ 2 := by
  have hLpos : 0 < L := by linarith
  have h0 := integral_Vw_sq_cos_close hL 0; simp only [mul_zero, zero_mul, zero_div, cos_zero, mul_one] at h0
  have h2L : 2 / L ≤ 1 / 4 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  have hq : 1 / 4 ≤ (∫ u : ℝ, Vw L u ^ 2) / L := by linarith [(abs_sub_le_iff.mp h0).2, integral_cos_psiMT_ge]
  rw [le_div_iff₀ hLpos] at hq; linarith

def kWin (L t : ℝ) : ℝ := (∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * t * u / L)) / ∫ u : ℝ, Vw L u ^ 2

lemma kWin_zero {L : ℝ} (hL : 8 ≤ L) : kWin L 0 = 1 := by
  unfold kWin; simp only [mul_zero, zero_mul, zero_div, cos_zero, mul_one, div_self (by linarith [integral_Vw_sq_ge hL] : (∫ u : ℝ, Vw L u ^ 2) ≠ 0)]

lemma kWin_even (L t : ℝ) : kWin L (-t) = kWin L t := by
  unfold kWin; congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [show 2 * π * -t * u / L = -(2 * π * t * u / L) by ring, cos_neg])

lemma kWin_posDef {L : ℝ} (hL : 8 ≤ L) : ZetaS.IsPosDefKernel (kWin L) := fun n x => by
  have hden : 0 < ∫ u : ℝ, Vw L u ^ 2 := by linarith [integral_Vw_sq_ge hL]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => by
    simp only [ZetaS.kerMat, Matrix.of_apply, star_trivial]; rw [show x j - x i = -(x i - x j) by ring, kWin_even]) fun c => ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, ZetaS.kerMat, Matrix.of_apply, kWin]
  have hint : ∀ i j : Fin n, Integrable (fun u : ℝ => c i * (Vw L u ^ 2 * cos (2 * π * (x i - x j) * u / L) * c j)) := fun i j =>
    (continuous_const.mul (((Vw_continuous L).pow 2).mul (continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)) |>.mul continuous_const)).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => by
        by_contra h; exact hu (by simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]; rw [Vw_supp (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at h; rcases h with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith)]; simp)
  have hl : ∑ i : Fin n, c i * ∑ j : Fin n, ((∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * (x i - x j) * u / L)) / ∫ u : ℝ, Vw L u ^ 2) * c j =
      (∫ u : ℝ, Vw L u ^ 2 * ((∑ i : Fin n, c i * cos (2 * π * x i * u / L)) ^ 2 + (∑ i : Fin n, c i * sin (2 * π * x i * u / L)) ^ 2)) / ∫ u : ℝ, Vw L u ^ 2 := by
    have h1 : ∑ i : Fin n, c i * ∑ j : Fin n, ((∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * (x i - x j) * u / L)) / ∫ u : ℝ, Vw L u ^ 2) * c j =
        (∑ i : Fin n, ∑ j : Fin n, ∫ u : ℝ, c i * (Vw L u ^ 2 * cos (2 * π * (x i - x j) * u / L) * c j)) / ∫ u : ℝ, Vw L u ^ 2 := by
      rw [sum_div]; refine sum_congr rfl fun i _ => ?_; rw [sum_div, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]; ring
    rw [h1]; congr 1
    simp_rw [← MeasureTheory.integral_finsetSum _ fun j _ => hint _ j]
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _ fun j _ => hint i j]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hcs : ∀ i j : Fin n, cos (2 * π * (x i - x j) * u / L) = cos (2 * π * x i * u / L) * cos (2 * π * x j * u / L) + sin (2 * π * x i * u / L) * sin (2 * π * x j * u / L) :=
      fun i j => by rw [show 2 * π * (x i - x j) * u / L = 2 * π * x i * u / L - 2 * π * x j * u / L by ring, cos_sub]
    simp_rw [hcs, sq, sum_mul, mul_sum]; rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [hl]; exact div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hden.le

lemma kPsi_MT_eq_K (x : ℝ) :
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s * cos (2 * π * x * s)) / (∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s) = OMA.ZetaPacking.K x := by
  have hc : sqrt 2 / 2 = OMA.ZetaPacking.c := by
    unfold OMA.ZetaPacking.c; field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hden : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s = sinc OMA.ZetaPacking.c := by rw [← hc]; exact integral_cos_half (sqrt 2)
  have hnum : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s * cos (2 * π * x * s) = (sinc (π * x - OMA.ZetaPacking.c) + sinc (π * x + OMA.ZetaPacking.c)) / 2 := by
    have ht : ∀ s, psiMT s * cos (2 * π * x * s) = (cos ((2 * π * x - sqrt 2) * s) + cos ((2 * π * x + sqrt 2) * s)) / 2 := fun s => by
      unfold psiMT; rw [show (2 * π * x - sqrt 2) * s = 2 * π * x * s - sqrt 2 * s by ring, show (2 * π * x + sqrt 2) * s = 2 * π * x * s + sqrt 2 * s by ring]
      linarith [cos_sub (2 * π * x * s) (sqrt 2 * s), cos_add (2 * π * x * s) (sqrt 2 * s)]
    rw [integral_congr fun s _ => ht s, intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_half, integral_cos_half, show (2 * π * x - sqrt 2) / 2 = π * x - sqrt 2 / 2 by ring,
      show (2 * π * x + sqrt 2) / 2 = π * x + sqrt 2 / 2 by ring, hc]
  rw [hnum, hden, OMA.ZetaPacking.K, div_div]

lemma kWin_close {L : ℝ} (hL : 8 ≤ L) (x : ℝ) : |kWin L x - OMA.ZetaPacking.K x| ≤ 16 / L := by
  have hLpos : 0 < L := by linarith
  set A := (∫ u : ℝ, Vw L u ^ 2 * cos (2 * π * x * u / L)) / L
  set B := (∫ u : ℝ, Vw L u ^ 2) / L
  set A₀ := ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s * cos (2 * π * x * s)
  set B₀ := ∫ s in (-(1 / 2 : ℝ))..(1 / 2), psiMT s
  have hA : |A - A₀| ≤ 2 / L := integral_Vw_sq_cos_close hL x
  have hB : |B - B₀| ≤ 2 / L := by simpa [B, B₀] using integral_Vw_sq_cos_close hL 0
  have hB₀ : 1 / 2 < B₀ := integral_cos_psiMT_ge
  have hB_ge : 1 / 4 ≤ B := by dsimp [B]; rw [le_div_iff₀ hLpos]; linarith [integral_Vw_sq_ge hL]
  rw [show kWin L x = A / B by unfold kWin; dsimp [A, B]; field_simp [hLpos.ne'], ← kPsi_MT_eq_K,
    show A / B - A₀ / B₀ = (A - A₀) / B + A₀ * (B₀ - B) / (B * B₀) by field_simp [show B ≠ 0 by linarith, show B₀ ≠ 0 by linarith]; ring]
  have h1 : |(A - A₀) / B| ≤ 8 / L := by
    rw [abs_div, abs_of_pos (by linarith : 0 < B)]
    exact (div_le_div₀ (by positivity) hA (by norm_num) hB_ge).trans_eq (by ring)
  have hA₀ : |A₀| ≤ B₀ := by
    have hn : |A₀| ≤ ∫ s in (-(1 / 2 : ℝ))..(1 / 2), |psiMT s * cos (2 * π * x * s)| := by
      dsimp only [A₀]; simpa [norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => psiMT s * cos (2 * π * x * s)) (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)
    exact hn.trans <| integral_mono_on (by norm_num)
      (((continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_cos.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable _ _)
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _) fun s hs => by
        have hp : 0 ≤ psiMT s := by unfold psiMT; simpa using (show (0 : ℝ) ≤ 3 / 4 by norm_num).trans (cos_ge_three_fourths (L := 1) one_pos (by simpa using abs_le.mpr hs))
        rw [abs_mul, abs_of_nonneg hp]; exact mul_le_of_le_one_right hp (abs_cos_le_one _)
  have h2 : |A₀ * (B₀ - B) / (B * B₀)| ≤ 8 / L := by
    rw [abs_div, abs_mul, abs_sub_comm B₀ B, abs_of_pos (by positivity : 0 < B * B₀)]
    calc |A₀| * |B - B₀| / (B * B₀) ≤ B₀ * (2 / L) / (B * B₀) := div_le_div_of_nonneg_right (mul_le_mul hA₀ hB (abs_nonneg _) (by linarith)) (by positivity)
      _ = (2 / L) / B := by field_simp [show B₀ ≠ 0 by linarith]
      _ ≤ (2 / L) / (1 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hB_ge
      _ = 8 / L := by ring
  exact (abs_add_le _ _).trans (by linarith [show 8 / L + 8 / L = 16 / L by ring])

lemma Rpsi_psiMT_eq : ZetaS.Rpsi psiMT = mtC⁻¹ := by
  have hs : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsq : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hc : sqrt 2 * (1 / 2 : ℝ) = 1 / sqrt 2 := by field_simp [hs.ne']; linarith
  have hinner : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * psiMT v =
      sin (1 / sqrt 2) / sqrt 2 + cos (1 / sqrt 2) - psiMT u := fun u hu => by
    have hc0 : Continuous (fun v => |u - v| * psiMT v) := (continuous_const.sub continuous_id).abs.mul (continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← integral_add_adjacent_intervals (b := u) (hc0.intervalIntegrable _ _) (hc0.intervalIntegrable _ _),
      show ∫ v in (-(1 / 2 : ℝ))..u, |u - v| * psiMT v = ∫ v in (-(1 / 2 : ℝ))..u, (u - v) * psiMT v from
        integral_congr fun v hv => by rw [Set.uIcc_of_le hu.1] at hv; rw [abs_of_nonneg (sub_nonneg.mpr hv.2)],
      show ∫ v in u..(1 / 2 : ℝ), |u - v| * psiMT v = ∫ v in u..(1 / 2 : ℝ), (v - u) * psiMT v from
        integral_congr fun v hv => by rw [Set.uIcc_of_le hu.2] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.1)]; ring]
    have hL := integral_eq_sub_of_hasDerivAt (f := fun v => (u - v) * sin (sqrt 2 * v) / sqrt 2 - cos (sqrt 2 * v) / 2)
      (f' := fun v => (u - v) * psiMT v) (a := -(1 / 2)) (b := u) (fun v _ => by
        have h1 : HasDerivAt (fun x => sqrt 2 * x) (sqrt 2) v := by simpa using (hasDerivAt_id v).const_mul (sqrt 2)
        refine (((((hasDerivAt_id v).const_sub u).mul ((hasDerivAt_sin _).comp v h1)).div_const (sqrt 2)).sub (((hasDerivAt_cos _).comp v h1).div_const 2)).congr_deriv ?_
        simp only [Function.comp_apply, id_eq, psiMT]; field_simp [hs.ne']; rw [hsq]; ring)
      (((continuous_const.sub continuous_id).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    have hR := integral_eq_sub_of_hasDerivAt (f := fun v => (v - u) * sin (sqrt 2 * v) / sqrt 2 + cos (sqrt 2 * v) / 2)
      (f' := fun v => (v - u) * psiMT v) (a := u) (b := 1 / 2) (fun v _ => by
        have h1 : HasDerivAt (fun x => sqrt 2 * x) (sqrt 2) v := by simpa using (hasDerivAt_id v).const_mul (sqrt 2)
        refine (((((hasDerivAt_id v).sub_const u).mul ((hasDerivAt_sin _).comp v h1)).div_const (sqrt 2)).add (((hasDerivAt_cos _).comp v h1).div_const 2)).congr_deriv ?_
        simp only [Function.comp_apply, id_eq, psiMT]; field_simp [hs.ne']; rw [hsq]; ring)
      (((continuous_id.sub continuous_const).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [hL, hR, show sqrt 2 * -(1 / 2 : ℝ) = -(1 / sqrt 2) by rw [mul_neg, hc], hc, sin_neg, cos_neg]; unfold psiMT; ring
  have hJ : ZetaS.Jpsi psiMT = sin (1 / sqrt 2) ^ 2 + sqrt 2 * sin (1 / sqrt 2) * cos (1 / sqrt 2) - ∫ u in (-(1 / 2 : ℝ))..(1 / 2), psiMT u ^ 2 := by
    unfold ZetaS.Jpsi
    rw [integral_congr (g := fun u => (sin (1 / sqrt 2) / sqrt 2 + cos (1 / sqrt 2)) * psiMT u - psiMT u ^ 2) fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        rw [show ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * psiMT u * psiMT v = psiMT u * ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * psiMT v by
          rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ => by ring, hinner u hu]; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by unfold psiMT; fun_prop) _ _) (Continuous.intervalIntegrable (by unfold psiMT; fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos_psiMT]
    field_simp [hs.ne']
  have hx0 : 0 < 1 / sqrt 2 := by positivity
  have hx1 : 1 / sqrt 2 < 1 := (div_lt_one hs).mpr (by nlinarith [hsq])
  rw [← ZetaS.Rlam_one]; unfold ZetaS.Rlam mtC ZetaZeros.montgomeryTaylorConst
  rw [hJ, integral_cos_psiMT, tan_eq_sin_div_cos]
  have hsp : 0 < sin (1 / sqrt 2) := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_gt_three, hx1])
  have hcp : 0 < cos (1 / sqrt 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx0], by linarith [pi_gt_three, hx1]⟩
  rw [one_div] at hsp hcp; field_simp [hs.ne', hsp.ne', hcp.ne']; ring

lemma RMT_bounds : 1 < mtC⁻¹ ∧ mtC⁻¹ < 3 / 2 := by
  have hs : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsq : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hx0 : 0 < 1 / sqrt 2 := by positivity
  have hx1 : 1 / sqrt 2 < 1 := (div_lt_one hs).mpr (by nlinarith [hsq])
  have hsp : 0 < sin (1 / sqrt 2) := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_gt_three])
  have hcp : 0 < cos (1 / sqrt 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have hval : mtC⁻¹ = 1 / 2 + cos (1 / sqrt 2) / (sqrt 2 * sin (1 / sqrt 2)) := by
    unfold mtC ZetaZeros.montgomeryTaylorConst; rw [tan_eq_sin_div_cos]; field_simp [hs.ne', hsp.ne', hcp.ne']; nlinarith [hsq]
  rw [hval]
  have hcos_ge : 3 / 4 ≤ cos (1 / sqrt 2) := by linarith [one_sub_sq_div_two_le_cos (x := 1 / sqrt 2), show (1 / sqrt 2) ^ 2 = 1 / 2 by rw [div_pow, one_pow, hsq]]
  have hsin_ge : 7 / 8 < sqrt 2 * sin (1 / sqrt 2) := by
    have : sqrt 2 * (1 / sqrt 2 - (1 / sqrt 2) ^ 3 / 6) = 11 / 12 := by field_simp [hs.ne']; nlinarith [hsq]
    nlinarith [mul_lt_mul_of_pos_left (sin_gt_sub_cube hx0) hs]
  have hcos_le : cos (1 / sqrt 2) < 7 / 8 := by
    have hlb : 1 / 4 < sin (1 / (2 * sqrt 2)) := by
      have h1 : 1 / (2 * sqrt 2) ^ 3 / 6 ≤ 1 / 48 := by
        rw [div_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [show (2 * sqrt 2) ^ 2 = 8 by rw [mul_pow, hsq]; norm_num])
      have h2 : 5 / 16 < 1 / (2 * sqrt 2) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith [sin_gt_sub_cube (show 0 < 1 / (2 * sqrt 2) by positivity), show (1 / (2 * sqrt 2)) ^ 3 = 1 / (2 * sqrt 2) ^ 3 by rw [div_pow, one_pow]]
    have h2m : cos (1 / sqrt 2) = 1 - 2 * sin (1 / (2 * sqrt 2)) ^ 2 := by
      rw [show 1 / sqrt 2 = 2 * (1 / (2 * sqrt 2)) by ring, cos_two_mul']; linarith [sin_sq_add_cos_sq (1 / (2 * sqrt 2))]
    nlinarith [sq_nonneg (sin (1 / (2 * sqrt 2)) - 1 / 4)]
  constructor
  · have h1 : sqrt 2 * sin (1 / sqrt 2) ≤ 1 := by simpa [mul_one_div_cancel hs.ne'] using mul_le_mul_of_nonneg_left (sin_le hx0.le) hs.le
    have : 3 / 4 ≤ cos (1 / sqrt 2) / (sqrt 2 * sin (1 / sqrt 2)) := by rw [le_div_iff₀ (mul_pos hs hsp)]; nlinarith
    linarith
  · linarith [(div_lt_one (mul_pos hs hsp)).mpr (by linarith : cos (1 / sqrt 2) < sqrt 2 * sin (1 / sqrt 2))]

def uC (L T : ℝ) (z : ℂ) (k : ℤ) : ℂ :=
  Vh L ((z - 1 / 2) / cI - ((T + (k : ℝ) * (2 * π / L) : ℝ) : ℂ)) / (sqrt (L * ∫ u : ℝ, Vw L u ^ 2) : ℂ)

def uR (L T γ : ℝ) (k : ℤ) : ℝ := (uC L T (1 / 2 + cI * (γ : ℂ)) k).re

lemma arg_onLine (γ τ : ℝ) : ((1 / 2 + cI * (γ : ℂ)) - 1 / 2) / cI - (τ : ℂ) = ((γ - τ : ℝ) : ℂ) := by
  push_cast; field_simp [Complex.I_ne_zero]; ring

lemma uC_onLine (L T γ : ℝ) (k : ℤ) : uC L T (1 / 2 + cI * (γ : ℂ)) k = (uR L T γ k : ℂ) := by
  unfold uR uC; rw [arg_onLine, VHat_ofReal, ← Complex.ofReal_div, ofReal_re]

lemma uC_refl (L T : ℝ) (z : ℂ) (k : ℤ) : uC L T (1 - conj z) k = conj (uC L T z k) := by
  unfold uC; rw [map_div₀, conj_ofReal, ← VHat_conj]; congr 2
  rw [show ((1 - conj z) - 1 / 2) / cI = conj ((z - 1 / 2) / cI) by rw [map_div₀, map_sub, conj_I, div_neg, show conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]]; ring, map_sub, conj_ofReal]

lemma addCircle_fLp {L T : ℝ} (hL : 0 < L) (z : ℂ) :
    letI : Fact (0 < L) := ⟨hL⟩
    ∃ fLp : Lp ℂ 2 (@haarAddCircle L ⟨hL⟩),
      (∀ k : ℤ, fourierCoeff fLp k = ((1 / L : ℝ) : ℂ) * Vh L ((z - 1 / 2) / cI - ((T + (k : ℝ) * (2 * π / L) : ℝ) : ℂ))) ∧
      ((fLp : AddCircle L → ℂ) =ᵐ[@haarAddCircle L ⟨hL⟩]
        liftIoc L (-(L / 2)) (fun t : ℝ => (Vw L t : ℂ) * cexp ((z - 1 / 2 - cI * (T : ℂ)) * (t : ℂ)))) := by
  have : Fact (0 < L) := ⟨hL⟩
  let g : ℝ → ℂ := fun t => (Vw L t : ℂ) * cexp ((z - 1 / 2 - cI * (T : ℂ)) * (t : ℂ))
  let F : AddCircle L → ℂ := liftIoc L (-(L / 2)) g
  have hFc : Continuous F := liftIoc_continuous (p := L) (a := -(L / 2))
    (by simp [g, Vw_supp (show L / 2 ≤ |-(L / 2) + L| by rw [show -(L / 2) + L = L / 2 by ring, abs_of_pos (by linarith)]),
      Vw_supp (show L / 2 ≤ |-(L / 2)| by rw [abs_neg, abs_of_pos (by linarith)])])
    (((Complex.continuous_ofReal.comp (Vw_continuous L)).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
  let fLp : Lp ℂ 2 (@haarAddCircle L ⟨hL⟩) := ContinuousMap.toLp 2 (@haarAddCircle L ⟨hL⟩) ℂ ⟨F, hFc⟩
  have hae : (fLp : AddCircle L → ℂ) =ᵐ[@haarAddCircle L ⟨hL⟩] F := ContinuousMap.coeFn_toLp _ _
  refine ⟨fLp, fun k => ?_, hae⟩
  rw [congrFun (fourierCoeff_congr_ae hae) k, fourierCoeff_eq_intervalIntegral F k (-(L / 2)), Complex.real_smul]; congr 1
  have hadd : -(L / 2) + L = L / 2 := by ring
  rw [show ∫ t in (-(L / 2))..(-(L / 2) + L), @fourier L (-k) (t : AddCircle L) • F t = ∫ t in (-(L / 2))..(L / 2), @fourier L (-k) (t : AddCircle L) • g t by
      rw [integral_of_le (by linarith), integral_of_le (by linarith), hadd]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by dsimp only [F]; rw [liftIoc_coe_apply (by rwa [hadd])],
    ← integral_eq_interval_of_supp hL _ (fun t ht => by simp [g, Vw_supp ht]), Vh]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fourier_coe_apply, smul_eq_mul, g]; rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL.ne', Complex.I_ne_zero]; ring

lemma haar_integral_liftIoc {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (F : AddCircle L → ℝ)
    (hF : ∀ t ∈ Set.Ioc (-(L / 2)) (L / 2), F (t : AddCircle L) = g t) :
    ∫ x : AddCircle L, F x ∂(@haarAddCircle L ⟨hL⟩) = (1 / L) * ∫ t in (-(L / 2))..(L / 2), g t := by
  have : Fact (0 < L) := ⟨hL⟩
  have hpre := AddCircle.intervalIntegral_preimage L (-(L / 2)) F
  rw [volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul] at hpre
  rw [show ∫ x : AddCircle L, F x ∂haarAddCircle = (1 / L) * ∫ t in (-(L / 2))..(-(L / 2) + L), F t by rw [hpre, ← mul_assoc, one_div_mul_cancel hL.ne', one_mul]]
  congr 1; rw [integral_of_le (by linarith), integral_of_le (by linarith), show -(L / 2) + L = L / 2 by ring]
  exact setIntegral_congr_fun measurableSet_Ioc hF

lemma hasSum_uR_mul {L T : ℝ} (hL : 8 ≤ L) (γ γ' : ℝ) :
    HasSum (fun k : ℤ => uR L T γ k * uR L T γ' k) (kWin L (L / (2 * π) * (γ - γ'))) := by
  have hLpos : 0 < L := by linarith
  have hIpos : 0 < ∫ u : ℝ, Vw L u ^ 2 := by linarith [integral_Vw_sq_ge hL]
  have : Fact (0 < L) := ⟨hLpos⟩
  obtain ⟨f₁, hc₁, hae₁⟩ := addCircle_fLp (T := T) hLpos (1 / 2 + cI * (γ : ℂ))
  obtain ⟨f₂, hc₂, hae₂⟩ := addCircle_fLp (T := T) hLpos (1 / 2 + cI * (γ' : ℂ))
  have hfc_i : ∀ (f : Lp ℂ 2 (@haarAddCircle L ⟨hLpos⟩)) (k : ℤ), Integrable (fun x : AddCircle L => @fourier L (-k) x • (f : AddCircle L → ℂ) x) haarAddCircle :=
    fun f k => (L2.integrable_inner (𝕜 := ℂ) (fourierLp (T := L) 2 k) f).congr ((coeFn_fourierLp 2 k).mono fun x hx => by simp only [RCLike.inner_apply, hx, smul_eq_mul, fourier_neg, mul_comm])
  have hfc_a : ∀ k : ℤ, fourierCoeff (f₁ + f₂) k = fourierCoeff f₁ k + fourierCoeff f₂ k := fun k => by
    rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f₁ f₂)) k]; simp only [fourierCoeff, Pi.add_apply, smul_add]; exact integral_add (hfc_i f₁ k) (hfc_i f₂ k)
  have hfc_s : ∀ k : ℤ, fourierCoeff (f₁ - f₂) k = fourierCoeff f₁ k - fourierCoeff f₂ k := fun k => by
    rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_sub f₁ f₂)) k]; simp only [fourierCoeff, Pi.sub_apply, smul_sub]; exact integral_sub (hfc_i f₁ k) (hfc_i f₂ k)
  have hscale := ((hasSum_sq_fourierCoeff (f₁ + f₂)).sub (hasSum_sq_fourierCoeff (f₁ - f₂))).div_const (4 * (∫ u : ℝ, Vw L u ^ 2) / L)
  have hlim : ((∫ t : AddCircle L, ‖((f₁ + f₂ : Lp ℂ 2 (@haarAddCircle L ⟨hLpos⟩)) : AddCircle L → ℂ) t‖ ^ 2 ∂haarAddCircle) -
      ∫ t : AddCircle L, ‖((f₁ - f₂ : Lp ℂ 2 (@haarAddCircle L ⟨hLpos⟩)) : AddCircle L → ℂ) t‖ ^ 2 ∂haarAddCircle) /
      (4 * (∫ u : ℝ, Vw L u ^ 2) / L) = kWin L (L / (2 * π) * (γ - γ')) := by
    let g₁ : ℝ → ℂ := fun t => (Vw L t : ℂ) * cexp ((1 / 2 + cI * (γ : ℂ) - 1 / 2 - cI * (T : ℂ)) * (t : ℂ))
    let g₂ : ℝ → ℂ := fun t => (Vw L t : ℂ) * cexp ((1 / 2 + cI * (γ' : ℂ) - 1 / 2 - cI * (T : ℂ)) * (t : ℂ))
    let F₁ := liftIoc L (-(L / 2)) g₁; let F₂ := liftIoc L (-(L / 2)) g₂
    have hadd : -(L / 2) + L = L / 2 := by ring
    have hI1 : ∫ t : AddCircle L, ‖((f₁ + f₂ : Lp ℂ 2 (@haarAddCircle L ⟨hLpos⟩)) : AddCircle L → ℂ) t‖ ^ 2 ∂haarAddCircle =
        ∫ x : AddCircle L, ‖F₁ x + F₂ x‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (by filter_upwards [Lp.coeFn_add f₁ f₂, hae₁, hae₂] with x hx h1 h2; dsimp only [F₁, F₂, g₁, g₂]; rw [hx, Pi.add_apply, h1, h2])
    have hI2 : ∫ t : AddCircle L, ‖((f₁ - f₂ : Lp ℂ 2 (@haarAddCircle L ⟨hLpos⟩)) : AddCircle L → ℂ) t‖ ^ 2 ∂haarAddCircle =
        ∫ x : AddCircle L, ‖F₁ x - F₂ x‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (by filter_upwards [Lp.coeFn_sub f₁ f₂, hae₁, hae₂] with x hx h1 h2; dsimp only [F₁, F₂, g₁, g₂]; rw [hx, Pi.sub_apply, h1, h2])
    rw [hI1, hI2,
      haar_integral_liftIoc hLpos (fun t => ‖g₁ t + g₂ t‖ ^ 2) (fun x => ‖F₁ x + F₂ x‖ ^ 2) (fun t ht => by dsimp only [F₁, F₂]; rw [liftIoc_coe_apply (by rwa [hadd]), liftIoc_coe_apply (by rwa [hadd])]),
      haar_integral_liftIoc hLpos (fun t => ‖g₁ t - g₂ t‖ ^ 2) (fun x => ‖F₁ x - F₂ x‖ ^ 2) (fun t ht => by dsimp only [F₁, F₂]; rw [liftIoc_coe_apply (by rwa [hadd]), liftIoc_coe_apply (by rwa [hadd])]),
      ← mul_sub]
    have hcg₁ : Continuous g₁ := (Complex.continuous_ofReal.comp (Vw_continuous L)).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hcg₂ : Continuous g₂ := (Complex.continuous_ofReal.comp (Vw_continuous L)).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (u := fun t => ‖g₁ t + g₂ t‖ ^ 2) ((hcg₁.add hcg₂).norm.pow 2) _ _) (Continuous.intervalIntegrable (u := fun t => ‖g₁ t - g₂ t‖ ^ 2) ((hcg₁.sub hcg₂).norm.pow 2) _ _)]
    have hpol : ∀ t : ℝ, ‖g₁ t + g₂ t‖ ^ 2 - ‖g₁ t - g₂ t‖ ^ 2 = 4 * (Vw L t ^ 2 * cos ((γ - γ') * t)) := fun t => by
      rw [show ‖g₁ t + g₂ t‖ ^ 2 - ‖g₁ t - g₂ t‖ ^ 2 = 4 * (g₁ t * conj (g₂ t)).re by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
      congr 1; dsimp only [g₁, g₂]; rw [map_mul, conj_ofReal, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.ofReal_mul, ← sq, ← Complex.exp_add,
        show (1 / 2 + cI * (γ : ℂ) - 1 / 2 - cI * (T : ℂ)) * (t : ℂ) + conj ((1 / 2 + cI * (γ' : ℂ) - 1 / 2 - cI * (T : ℂ)) * (t : ℂ)) = (((γ - γ') * t : ℝ) : ℂ) * cI by
          simp only [map_mul, map_sub, map_add, conj_I, conj_ofReal, map_div₀, map_one, map_ofNat]; push_cast; ring,
        Complex.exp_mul_I, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    rw [integral_congr fun t _ => hpol t, intervalIntegral.integral_const_mul, ← integral_eq_interval_of_supp hLpos _ (fun t ht => by rw [Vw_supp ht]; simp)]
    unfold kWin; simp_rw [← (show ∀ u, (γ - γ') * u = 2 * π * (L / (2 * π) * (γ - γ')) * u / L from fun _ => by field_simp [hLpos.ne', pi_ne_zero])]
    field_simp [hLpos.ne', hIpos.ne']
  rw [← hlim]; refine hscale.congr_fun fun k => ?_
  rw [hfc_a k, hfc_s k, hc₁ k, hc₂ k, arg_onLine, arg_onLine, VHat_ofReal L (γ - _), VHat_ofReal L (γ' - _)]
  set a := (Vh L ((γ - (T + (k : ℝ) * (2 * π / L)) : ℝ) : ℂ)).re
  set b := (Vh L ((γ' - (T + (k : ℝ) * (2 * π / L)) : ℝ) : ℂ)).re
  rw [show ‖((1 / L : ℝ) : ℂ) * (a : ℂ) + ((1 / L : ℝ) : ℂ) * (b : ℂ)‖ ^ 2 - ‖((1 / L : ℝ) : ℂ) * (a : ℂ) - ((1 / L : ℝ) : ℂ) * (b : ℂ)‖ ^ 2 = 4 / L ^ 2 * (a * b) by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, norm_real, norm_real, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]; ring,
    show uR L T γ k = a / sqrt (L * ∫ u : ℝ, Vw L u ^ 2) by unfold uR uC; rw [arg_onLine, VHat_ofReal, ← Complex.ofReal_div, ofReal_re],
    show uR L T γ' k = b / sqrt (L * ∫ u : ℝ, Vw L u ^ 2) by unfold uR uC; rw [arg_onLine, VHat_ofReal, ← Complex.ofReal_div, ofReal_re],
    div_mul_div_comm, ← sq, sq_sqrt (mul_pos hLpos hIpos).le]
  field_simp [hLpos.ne', hIpos.ne']

lemma sum_norm_uC_sq_le_exp {L T : ℝ} {d : ℕ} (hL : 8 ≤ L) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    ∑ k : Fin d, ‖uC L T z (k : ℕ)‖ ^ 2 ≤ rexp (L / 2) := by
  have hLpos : 0 < L := by linarith
  have hInt : 0 < ∫ u : ℝ, Vw L u ^ 2 := by linarith [integral_Vw_sq_ge hL]
  have : Fact (0 < L) := ⟨hLpos⟩
  obtain ⟨fLp, hcoeff, hf_ae⟩ := addCircle_fLp (T := T) hLpos z
  let g : ℝ → ℂ := fun t => (Vw L t : ℂ) * cexp ((z - 1 / 2 - cI * (T : ℂ)) * (t : ℂ))
  let F := liftIoc L (-(L / 2)) g
  have hnorm_rhs : ∫ x : AddCircle L, ‖(fLp : AddCircle L → ℂ) x‖ ^ 2 ∂haarAddCircle ≤ ((∫ t : ℝ, Vw L t ^ 2) / L) * rexp (L / 2) := by
    have hadd : -(L / 2) + L = L / 2 := by ring
    rw [integral_congr_ae (hf_ae.mono fun x hx => by rw [hx]),
      haar_integral_liftIoc hLpos (fun t => ‖g t‖ ^ 2) (fun x => ‖F x‖ ^ 2) (fun t ht => by dsimp only [F]; rw [liftIoc_coe_apply (by rwa [hadd])])]
    have hle : ∫ t in (-(L / 2))..(L / 2), ‖g t‖ ^ 2 ≤ rexp (L / 2) * ∫ t : ℝ, Vw L t ^ 2 := by
      rw [integral_eq_interval_of_supp hLpos (fun t => Vw L t ^ 2) (fun t ht => by rw [Vw_supp ht]; simp), ← intervalIntegral.integral_const_mul]
      refine integral_mono_on (by linarith) (((Complex.continuous_ofReal.comp (Vw_continuous L)).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2 |>.intervalIntegrable (μ := volume) _ _)
        ((continuous_const.mul ((Vw_continuous L).pow 2)).intervalIntegrable (μ := volume) _ _) fun t ht => ?_
      dsimp only [g]; rw [norm_mul, norm_real, norm_eq_abs, norm_exp, mul_pow, sq_abs, ← exp_nat_mul,
        show ((z - 1 / 2 - cI * (T : ℂ)) * (t : ℂ)).re = (z.re - 1 / 2) * t by simp [Complex.mul_re], mul_comm (Vw L t ^ 2)]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (sq_nonneg _)
      have : (z.re - 1 / 2) * t ≤ |z.re - 1 / 2| * |t| := (le_abs_self _).trans_eq (abs_mul _ _)
      nlinarith [abs_nonneg (z.re - 1 / 2), abs_nonneg t, abs_le.mpr (show -(1 / 2) ≤ z.re - 1 / 2 ∧ z.re - 1 / 2 ≤ 1 / 2 by constructor <;> linarith), abs_le.mpr ht]
    calc _ ≤ (1 / L) * (rexp (L / 2) * ∫ t : ℝ, Vw L t ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  let emb : Fin d ↪ ℤ := ⟨fun k => (k : ℕ), fun _ _ h => Fin.ext (Int.ofNat.inj h)⟩
  have hsum_le := sum_le_hasSum (univ.map emb) (fun _ _ => sq_nonneg _) (hasSum_sq_fourierCoeff fLp)
  rw [sum_map] at hsum_le
  have hscaled : ((∫ t : ℝ, Vw L t ^ 2) / L) * ∑ k : Fin d, ‖uC L T z (k : ℕ)‖ ^ 2 = ∑ k : Fin d, ‖fourierCoeff fLp (emb k)‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [hcoeff (emb k)]; unfold uC
    simp only [norm_mul, norm_div, norm_real, norm_eq_abs, mul_pow, div_pow, sq_abs, sq_sqrt (mul_pos hLpos hInt).le, show ((emb k : ℤ) : ℝ) = ((k : ℕ) : ℝ) from Int.cast_natCast _, Int.cast_natCast]
    set X := ‖Vh L ((z - 1 / 2) / cI - ((T + ((k : ℕ) : ℝ) * (2 * π / L) : ℝ) : ℂ))‖ ^ 2
    field_simp [hLpos.ne', hInt.ne']
  exact le_of_mul_le_mul_left (hscaled.trans_le (hsum_le.trans hnorm_rhs)) (div_pos hInt hLpos)

def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))

lemma sum_inv_pow_four_le {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (n : ℕ) :
    ∑ k ∈ range n, ((D + (k : ℝ) * h) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) := by
  have hstep : ∀ a : ℝ, 0 < a → ((a + h) ^ 4)⁻¹ ≤ (a ^ 3)⁻¹ / (3 * h) - ((a + h) ^ 3)⁻¹ / (3 * h) := fun a ha => by
    have ha1 : 0 < a + h := by linarith
    rw [← sub_div, show (a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹ = h * (3 * a ^ 2 + 3 * a * h + h ^ 2) / (a ^ 3 * (a + h) ^ 3) by field_simp [ha.ne', ha1.ne']; ring,
      div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show a ^ 3 ≤ (a + h) * (a ^ 2 + a * h + h ^ 2 / 3) by nlinarith) (show 0 ≤ 3 * (a + h) ^ 3 by positivity)) hh.le]
  cases n with
  | zero => simp; positivity
  | succ r =>
    have htel : ∀ M : ℕ, ∑ k ∈ range M, ((D + ((k + 1 : ℕ) : ℝ) * h) ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ / (3 * h) - ((D + (M : ℝ) * h) ^ 3)⁻¹ / (3 * h) := fun M => by
      induction M with
      | zero => simp
      | succ q ih => rw [sum_range_succ, show D + ((q + 1 : ℕ) : ℝ) * h = D + (q : ℝ) * h + h by push_cast; ring]; linarith [hstep (D + (q : ℝ) * h) (by positivity)]
    rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith [htel r, show (0 : ℝ) ≤ ((D + (r : ℝ) * h) ^ 3)⁻¹ / (3 * h) by positivity]

lemma inv_pow_four_tail_le {D L : ℝ} (hD : 1 ≤ D) (hL : 8 ≤ L) :
    (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)) ≤ L * (D ^ 3)⁻¹ := by
  have hLpos : 0 < L := by linarith
  have hD4 : (D ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [pow_nonneg (show 0 ≤ D by linarith) 3, show D ^ 4 = D * D ^ 3 by ring])
  have h2 : (D ^ 3)⁻¹ / (3 * (2 * π / L)) = (L / (6 * π)) * (D ^ 3)⁻¹ := by field_simp [hLpos.ne', pi_ne_zero]; ring
  have hpi : 1 + L / (6 * π) ≤ L := by linarith [div_le_div_of_nonneg_left hLpos.le (show (0 : ℝ) < 18 by norm_num) (show 18 ≤ 6 * π by linarith [pi_gt_three])]
  calc _ ≤ (1 + L / (6 * π)) * (D ^ 3)⁻¹ := by rw [h2]; linarith
    _ ≤ L * (D ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hpi (by positivity)

lemma tsum_inv_pow_four_le {D L : ℝ} (hD : 1 ≤ D) (hL : 8 ≤ L) :
    ∑' n : ℕ, ((D + (n : ℝ) * (2 * π / L)) ^ 4)⁻¹ ≤ L * (D ^ 3)⁻¹ :=
  Real.tsum_le_of_sum_le (fun _ => by positivity) fun F => by
    obtain ⟨N, hN⟩ := F.exists_nat_subset_range
    exact ((sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity).trans (sum_inv_pow_four_le (by linarith) (by positivity) N)).trans (inv_pow_four_tail_le hD hL)

lemma grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 8 ≤ L) (hT : 0 < T) (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k : Fin d, (|γ - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by
  have hh : 0 < 2 * π / L := by positivity
  have hcase : γ ≤ T - 1 ∨ 2 * T + 1 ≤ γ := by
    unfold distI at hD; rcases le_max_iff.mp hD with h | h; · linarith
    rcases le_max_iff.mp h with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  rcases hcase with hle | hge
  · rw [show distI T γ = T - γ by unfold distI; rw [max_eq_left (by linarith : γ - 2 * T ≤ T - γ), max_eq_right (by linarith)],
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (|γ - (T + (k : ℝ) * (2 * π / L))| ^ 4)⁻¹)]
    refine (sum_le_sum fun k _ => ?_).trans ((sum_inv_pow_four_le (by linarith) hh d).trans (inv_pow_four_tail_le (by linarith) hL))
    have hlb : 0 < T - γ + (k : ℝ) * (2 * π / L) := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlb.le (by rw [abs_of_neg (by linarith)]; linarith) 4)
  · rw [show distI T γ = γ - 2 * T by unfold distI; rw [max_eq_right (by linarith : T - γ ≤ γ - 2 * T), max_eq_right (by linarith)]]
    have hrev : ∑ k : Fin d, (|γ - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ = ∑ k ∈ range d, (|γ - (T + ((d - 1 - k : ℕ) : ℝ) * (2 * π / L))| ^ 4)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (|γ - (T + (k : ℝ) * (2 * π / L))| ^ 4)⁻¹)]
      exact sum_bij (fun k _ => d - 1 - k) (fun k hk => mem_range.mpr (by have := mem_range.mp hk; omega))
        (fun a ha b hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
        (fun k hk => ⟨d - 1 - k, mem_range.mpr (by have := mem_range.mp hk; omega), by have := mem_range.mp hk; omega⟩)
        (fun k hk => by have := mem_range.mp hk; rw [show d - 1 - (d - 1 - k) = k by omega])
    rw [hrev]
    refine (sum_le_sum fun k hk => ?_).trans ((sum_inv_pow_four_le (by linarith) hh d).trans (inv_pow_four_tail_le (by linarith) hL))
    have hcast : ((d - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1) = (d : ℝ) := by exact_mod_cast (show d - 1 - k + (k + 1) = d by have := mem_range.mp hk; omega)
    have hlb : 0 < γ - 2 * T + (k : ℝ) * (2 * π / L) := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlb.le ((show γ - 2 * T + (k : ℝ) * (2 * π / L) ≤ γ - (T + ((d - 1 - k : ℕ) : ℝ) * (2 * π / L)) by nlinarith).trans (le_abs_self _)) 4)

lemma sum_weights_bucket_le (F : Finset ℕ) {B : ℝ} (hB : 3 ≤ B) :
    ∑ k ∈ F, log ((k : ℝ) + B) / ((k : ℝ) + 1) ^ 3 ≤ 4 * log B := by
  have h2 : ∀ n : ℕ, ∑ k ∈ range n, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := fun n => by
    have htel : ∀ M : ℕ, ∑ k ∈ range M, (((k : ℝ) + 2) ^ 2)⁻¹ ≤ (1 : ℝ) - ((M : ℝ) + 1)⁻¹ := fun M => by
      induction M with
      | zero => simp
      | succ q ih =>
        rw [sum_range_succ]
        have h1 : (((q : ℝ) + 2) ^ 2)⁻¹ ≤ ((q : ℝ) + 1)⁻¹ - ((q : ℝ) + 2)⁻¹ := by
          rw [inv_sub_inv (by positivity) (by positivity), show (q : ℝ) + 2 - ((q : ℝ) + 1) = 1 by ring, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) q]
        push_cast; rw [show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]; linarith
    cases n with
    | zero => simp
    | succ r =>
      rw [sum_range_succ']; simp only [Nat.cast_zero, zero_add, one_pow, inv_one]
      rw [show ∑ k ∈ range r, ((((k + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ = ∑ k ∈ range r, (((k : ℝ) + 2) ^ 2)⁻¹ from sum_congr rfl fun _ _ => by push_cast; ring_nf]
      linarith [htel r, show (0 : ℝ) ≤ ((r : ℝ) + 1)⁻¹ by positivity]
  have hlogB : 1 ≤ log B := by rw [← log_exp 1]; exact log_le_log (exp_pos _) (by linarith [exp_one_lt_d9])
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  have hpt : ∀ k : ℕ, log ((k : ℝ) + B) / ((k : ℝ) + 1) ^ 3 ≤ log B * (((k : ℝ) + 1) ^ 2)⁻¹ + (((k : ℝ) + 1) ^ 2)⁻¹ := fun k => by
    have hlog : log ((k : ℝ) + B) ≤ log B + ((k : ℝ) + 1) :=
      (log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + B ≤ B * ((k : ℝ) + 1))).trans
        (by rw [log_mul (by linarith) (by positivity)]; linarith [log_le_sub_one_of_pos (show 0 < (k : ℝ) + 1 by positivity)])
    have h32 : (((k : ℝ) + 1) ^ 3)⁻¹ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((k : ℝ) + 1), show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 by ring])
    calc _ ≤ (log B + ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 3 := div_le_div_of_nonneg_right hlog (by positivity)
      _ = log B * (((k : ℝ) + 1) ^ 3)⁻¹ + (((k : ℝ) + 1) ^ 2)⁻¹ := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h32 (by linarith)) le_rfl
  calc _ ≤ ∑ k ∈ range N, log ((k : ℝ) + B) / ((k : ℝ) + 1) ^ 3 := sum_le_sum_of_subset_of_nonneg hN fun k _ _ => div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)
    _ ≤ ∑ k ∈ range N, (log B * (((k : ℝ) + 1) ^ 2)⁻¹ + (((k : ℝ) + 1) ^ 2)⁻¹) := sum_le_sum fun k _ => hpt k
    _ = (log B + 1) * ∑ k ∈ range N, (((k : ℝ) + 1) ^ 2)⁻¹ := by rw [sum_add_distrib, ← mul_sum]; ring
    _ ≤ (log B + 1) * 2 := mul_le_mul_of_nonneg_left (h2 N) (by linarith)
    _ ≤ 4 * log B := by linarith

lemma finite_nontrivialZeros (a b : ℝ) : (nontrivialZeros rZ a b).Finite :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max |a| |b| + 2)).finite_riemannZeta_zeros.subset fun z hz => ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.1.le⟩
    have him : |z.im| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.2.2.2.1], by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.2.2.2]⟩
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith), hz.1⟩

lemma sum_ord_sub_le_N {a b : ℝ} {Z : Finset Ztype} (hZ : ∀ z ∈ Z, a < z.1.im ∧ z.1.im ≤ b) :
    (∑ z ∈ Z, (ordZ z.1 : ℝ)) ≤ (N rZ a b : ℝ) := by
  have hnat : ∑ z ∈ Z, ordZ z.1 ≤ N rZ a b := by
    unfold N Complex.zeroCountOn; rw [finsum_mem_eq_finite_toFinset_sum _ (finite_nontrivialZeros a b)]
    let emb : Ztype ↪ ℂ := Function.Embedding.subtype _
    change ∑ z ∈ Z, ordZ (emb z) ≤ ∑ i ∈ _, ordZ i; rw [← sum_map Z emb]
    exact sum_le_sum_of_subset fun w hw => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
      exact (Set.Finite.mem_toFinset _).mpr ⟨z.2.1, z.2.2.1, z.2.2.2, (hZ z hz).1, (hZ z hz).2⟩
  exact_mod_cast hnat

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_Xi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul differentiable_completedZeta₀).add (differentiable_const 1)

lemma Xi_eq_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) : Xi s = s * (s - 1) * s.Gammaℝ * rZ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  dsimp only [rZ]
  rw [show Xi s = s * (s - 1) * completedRiemannZeta s by unfold Xi; rw [completedRiemannZeta_eq]; field_simp [hs0, sub_ne_zero.mpr hs1]; ring,
    riemannZeta_def_of_ne_zero hs0]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos hre]

lemma diffAt_conj_comp {f : ℂ → ℂ} {a s z : ℂ} (hs : s = 1 ∨ s = -1) (hf : DifferentiableAt ℂ f (a + s * conj z)) :
    DifferentiableAt ℂ (fun w : ℂ => conj (f (a + s * conj w))) z := by
  refine HasDerivAt.differentiableAt (f' := conj s * conj (deriv f (a + s * conj z))) ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_re : conj s = s := by rcases hs with rfl | rfl <;> simp
  have hmap : Tendsto (fun w : ℂ => a + s * conj w) (𝓝[≠] z) (𝓝[≠] (a + s * conj z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add (continuous_const.mul Complex.continuous_conj)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw h => hw (star_injective (mul_left_cancel₀ hs_ne (add_left_cancel h))))
  refine ((Complex.continuous_conj.continuousAt.tendsto.comp ((hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).comp hmap)).const_mul (conj s)).congr fun w => ?_
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, map_add, map_mul, conj_conj, hs_re]
  rw [show conj a + s * w - (conj a + s * z) = s * (w - z) by ring, ← mul_div_assoc, mul_div_mul_left _ _ hs_ne]

lemma Xi_conj (s : ℂ) : Xi (conj s) = conj (Xi s) := by
  have hdiff : Differentiable ℂ (fun z : ℂ => conj (Xi (conj z))) := fun z => by
    simpa using diffAt_conj_comp (f := Xi) (a := 0) (s := 1) (Or.inl rfl) (differentiable_Xi (0 + 1 * conj z))
  have heq : (fun z : ℂ => conj (Xi (conj z))) = Xi :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hdiff.analyticAt z) (fun z _ => differentiable_Xi.analyticAt z) (z₀ := (2 : ℂ)) <|
      eventually_of_mem (Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz => by
        have hre : 1 < z.re := by have := (abs_re_le_norm (z - 2)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz); simp at this; linarith [(abs_lt.mp this).1]
        have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hre; linarith
        have hΓ : Complex.Gammaℝ (conj z) = conj (Complex.Gammaℝ z) := by
          rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, show conj z / 2 = conj (z / 2) by simp [map_ofNat], Complex.Gamma_conj,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero),
            ← Complex.exp_conj, ← Complex.ofReal_log pi_pos.le]; congr 2; simp [map_ofNat]
        dsimp only
        rw [Xi_eq_zeta (by simp; linarith) (fun h => hz1 (by simpa using congrArg conj h)), Xi_eq_zeta (by linarith) hz1, hΓ, show rZ (conj z) = conj (rZ z) from riemannZeta_conj z]
        simp [map_mul, map_sub]
  simpa using congrArg conj (congrFun heq s)

lemma ord_Xi_eq {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : analyticOrderNatAt Xi s = ordZ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; linarith
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; linarith
  let P : ℂ → ℂ := fun z => z * (z - 1) * z.Gammaℝ
  have hP_an : AnalyticAt ℂ P s := (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul <|
    (DifferentiableOn.analyticOnNhd (fun z hz =>
      (((differentiableAt_const _).cpow (differentiableAt_id.neg.div_const 2) (Or.inl (by simp [pi_pos]))).mul
        ((Complex.differentiableAt_Gamma (z / 2) fun m hm => by have := congrArg Complex.re hm; simp at this; linarith [show 0 < z.re from hz]).comp z (differentiableAt_id.div_const 2))).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)) s h0
  have hζ_an : AnalyticAt ℂ rZ s := (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne) s hs1
  have hev : Xi =ᶠ[𝓝 s] P * rZ := eventually_of_mem (((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds ⟨h0, hs1⟩) fun z hz => Xi_eq_zeta hz.1 hz.2
  unfold ordZ analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hP_an hζ_an,
    hP_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Complex.Gammaℝ_ne_zero_of_re_pos h0)), zero_add]

lemma Xi_ord_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := fun h => by
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ => differentiable_Xi.analyticAt w)
    isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp h) (Set.mem_univ 1)
  have h1 : Xi 1 = 1 := by simp [Xi]
  rw [h0] at h1; exact zero_ne_one h1

lemma one_le_ord_zeta {s : ℂ} (hζ : rZ s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : 1 ≤ ordZ s := by
  rw [← ord_Xi_eq h0 h1]
  have hXi0 : Xi s = 0 := by rw [Xi_eq_zeta h0 (fun h => by rw [h, Complex.one_re] at h1; linarith), hζ, mul_zero]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Xi_ord_ne_top s)
  have hn0 : n ≠ 0 := fun h0' => ((differentiable_Xi.analyticAt s).analyticOrderAt_eq_zero.mp (show analyticOrderAt Xi s = 0 by rw [← hn, h0', Nat.cast_zero])) hXi0
  unfold analyticOrderNatAt; rw [← hn, ENat.toNat_natCast]; omega

lemma refl_zero_and_ord {s : ℂ} (hζ : rZ s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    (rZ (1 - conj s) = 0 ∧ 0 < (1 - conj s).re ∧ (1 - conj s).re < 1) ∧ ordZ (1 - conj s) = ordZ s := by
  have hr0 : 0 < (1 - conj s).re := by simp; linarith
  have hr1 : (1 - conj s).re < 1 := by simp; linarith
  have hrc1 : 1 - conj s ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hXi_one : ∀ w, Xi (1 - w) = Xi w := fun w => by unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring
  have hXi0 : Xi (1 - conj s) = 0 := by
    rw [hXi_one, Xi_conj, Xi_eq_zeta h0 (fun h => by rw [h, Complex.one_re] at h1; linarith), hζ, mul_zero, map_zero]
  have hζ' : rZ (1 - conj s) = 0 := by
    rw [Xi_eq_zeta hr0 hrc1] at hXi0
    exact (mul_eq_zero.mp hXi0).resolve_left (mul_ne_zero (mul_ne_zero (fun h => by rw [h, Complex.zero_re] at hr0; linarith) (sub_ne_zero.mpr hrc1)) (Complex.Gammaℝ_ne_zero_of_re_pos hr0))
  refine ⟨⟨hζ', hr0, hr1⟩, ?_⟩
  rw [← ord_Xi_eq h0 h1, ← ord_Xi_eq hr0 hr1]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Xi_ord_ne_top s)
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp hgan.eventually_analyticAt
  let g' : ℂ → ℂ := fun z => (-1 : ℂ) ^ n * conj (g (1 - conj z))
  have hg'_an : AnalyticAt ℂ g' (1 - conj s) :=
    DifferentiableOn.analyticAt (s := Metric.ball (1 - conj s) r) (fun z hz => by
      have hdz : dist (1 - conj z) s < r := by
        rw [dist_eq_norm, show 1 - conj z - s = -(conj (z - (1 - conj s))) by simp [map_sub, map_one]; ring, norm_neg, Complex.norm_conj, ← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have hgc := diffAt_conj_comp (f := g) (a := 1) (s := -1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using (hdiff hdz).differentiableAt)
      exact ((differentiableAt_const _).mul (by simpa [sub_eq_add_neg] using hgc)).differentiableWithinAt) (Metric.ball_mem_nhds _ hr)
  have hfac' : ∀ᶠ z in 𝓝 (1 - conj s), Xi z = (z - (1 - conj s)) ^ n * g' z := by
    have hcont : Tendsto (fun z : ℂ => 1 - conj z) (𝓝 (1 - conj s)) (𝓝 s) := by
      have hc : ContinuousAt (fun z : ℂ => 1 - conj z) (1 - conj s) := (continuous_const.sub Complex.continuous_conj).continuousAt
      simpa [sub_sub_cancel] using hc.tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    have h2 := congrArg conj hz
    rw [show Xi z = conj (Xi (1 - conj z)) by rw [hXi_one, Xi_conj, conj_conj], h2, smul_eq_mul, map_mul, map_pow, map_sub, map_sub, map_one, conj_conj,
      show (1 - z - conj s) ^ n = (z - (1 - conj s)) ^ n * (-1 : ℂ) ^ n by rw [← mul_pow]; congr 1; ring]
    dsimp only [g']; ring
  have hn' := (differentiable_Xi.analyticAt (1 - conj s)).analyticOrderAt_eq_natCast.mpr
    ⟨g', hg'_an, by dsimp only [g']; simp only [map_sub, map_one, conj_conj, sub_sub_cancel]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simpa using hgne), hfac'⟩
  unfold analyticOrderNatAt; rw [hn', ← hn]

lemma uC_sq_le_ibp {L T Cφ : ℝ} (hL : 8 ≤ L)
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) {k : ℤ} (hne : z.im - (T + (k : ℝ) * (2 * π / L)) ≠ 0) :
    ‖uC L T z k‖ ^ 2 ≤ 4 * Cφ ^ 2 * rexp (L / 2) * ((z.im - (T + (k : ℝ) * (2 * π / L))) ^ 4)⁻¹ := by
  have hLpos : 0 < L := by linarith
  have hIge : L / 4 ≤ ∫ u : ℝ, Vw L u ^ 2 := integral_Vw_sq_ge hL
  have hIpos : 0 < ∫ u : ℝ, Vw L u ^ 2 := by linarith
  let w : ℂ := (z - 1 / 2) / cI - ((T + (k : ℝ) * (2 * π / L) : ℝ) : ℂ)
  have hw_re : w.re = z.im - (T + (k : ℝ) * (2 * π / L)) := by dsimp [w]; simp [Complex.div_I]
  have hw_im : |w.im| ≤ 1 / 2 := by
    rw [show w.im = -(z.re - 1 / 2) by dsimp [w]; simp [Complex.div_I], abs_neg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hibp := norm_VHat_le_ibp hL hCφ hw_im (by rwa [hw_re])
  rw [hw_re] at hibp
  unfold uC; rw [norm_div, div_pow, norm_real, norm_eq_abs, sq_abs, sq_sqrt (mul_pos hLpos hIpos).le]
  calc ‖Vh L w‖ ^ 2 / (L * ∫ u : ℝ, Vw L u ^ 2)
      ≤ (rexp (L / 4) * (Cφ * L) / (z.im - (T + (k : ℝ) * (2 * π / L))) ^ 2) ^ 2 / (L ^ 2 / 4) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hibp 2) (by positivity) (by nlinarith)
    _ = 4 * Cφ ^ 2 * rexp (L / 2) * ((z.im - (T + (k : ℝ) * (2 * π / L))) ^ 4)⁻¹ := by
        rw [div_pow, mul_pow, mul_pow, show rexp (L / 4) ^ 2 = rexp (L / 2) by rw [← exp_nat_mul]; congr 1; ring,
          ← pow_mul, show 2 * 2 = 4 by norm_num]; field_simp [hLpos.ne', hne]

lemma uC_tail_sum_le {L T Cφ : ℝ} {d : ℕ} (hL : 8 ≤ L) (hT : 0 < T)
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (z : Ztype) (hD : 1 ≤ distI T z.1.im) :
    ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤ 4 * Cφ ^ 2 * L * rexp (L / 2) * ((distI T z.1.im) ^ 3)⁻¹ := by
  have hLpos : 0 < L := by linarith
  have hpt : ∀ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤ 4 * Cφ ^ 2 * rexp (L / 2) * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := fun k => by
    have hk_in : T ≤ T + (k : ℕ) * (2 * π / L) ∧ T + (k : ℕ) * (2 * π / L) ≤ 2 * T :=
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ)) (show 0 ≤ 2 * π / L by positivity)],
       by linarith [mul_le_mul_of_nonneg_right (show ((k : ℕ) : ℝ) ≤ (d : ℝ) by exact_mod_cast k.2.le) (show 0 ≤ 2 * π / L by positivity)]⟩
    have hne : z.1.im - (T + ((k : ℕ) : ℤ) * (2 * π / L)) ≠ 0 := by
      simp only [Int.cast_natCast]; unfold distI at hD
      rcases le_max_iff.mp hD with h0 | h1; · linarith
      rcases le_max_iff.mp h1 with hlt | hgt <;> linarith
    have h4 : |z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4 = (z.1.im - (T + (k : ℕ) * (2 * π / L))) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [h4]; simpa using uC_sq_le_ibp hL hCφ z.2.2.1 z.2.2.2 hne
  calc ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2
      ≤ 4 * Cφ ^ 2 * rexp (L / 2) * ∑ k : Fin d, (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by
        rw [mul_sum]; exact sum_le_sum fun k _ => hpt k
    _ ≤ 4 * Cφ ^ 2 * rexp (L / 2) * (L * ((distI T z.1.im) ^ 3)⁻¹) := mul_le_mul_of_nonneg_left (grid_sum_le hL hT hd hD) (by positivity)
    _ = 4 * Cφ ^ 2 * L * rexp (L / 2) * ((distI T z.1.im) ^ 3)⁻¹ := by ring

lemma sum_ord_inv_cube_le {A₀ T a sgn : ℝ} (hA₀ : 1 ≤ A₀) (hT : 10 < T) (ha : |a| ≤ 3 * T)
    (hsgn : sgn = 1 ∨ sgn = -1) (hloc : ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (S : Finset Ztype) (hS : ∀ z ∈ S, 1 ≤ sgn * (z.1.im - a)) :
    ∑ z ∈ S, (ordZ z.1 : ℝ) * ((sgn * (z.1.im - a)) ^ 3)⁻¹ ≤ 8 * A₀ * log (4 * T) := by
  let idx : Ztype → ℕ := fun z => ⌊sgn * (z.1.im - a) - 1⌋₊
  rw [← sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem idx hz)]
  have hbuck : ∀ n ∈ S.image idx, ∑ z ∈ S.filter (fun z => idx z = n),
      (ordZ z.1 : ℝ) * ((sgn * (z.1.im - a)) ^ 3)⁻¹ ≤ 2 * A₀ * (log ((n : ℝ) + 4 * T) / ((n : ℝ) + 1) ^ 3) := fun n _ => by
    let F := S.filter fun z => idx z = n
    let lo : ℝ := if sgn = 1 then a + (n : ℝ) + 1 else a - (n : ℝ) - 2
    have hlo_mem : ∀ z ∈ F, lo ≤ z.1.im ∧ z.1.im ≤ lo + 1 := fun z hz => by
      have h1 := hS z (mem_filter.mp hz).1
      have hfl : (n : ℝ) ≤ sgn * (z.1.im - a) - 1 := (mem_filter.mp hz).2 ▸ Nat.floor_le (by linarith)
      have hlt : sgn * (z.1.im - a) - 1 < (n : ℝ) + 1 := (mem_filter.mp hz).2 ▸ Nat.lt_floor_add_one _
      dsimp only [lo]; rcases hsgn with rfl | rfl
      · simp only [ite_true]; constructor <;> linarith
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false]; constructor <;> linarith
    have hlo_abs : |lo| ≤ 3 * T + (n : ℝ) + 2 := by
      have ha' := abs_le.mp ha; dsimp only [lo]; rcases hsgn with rfl | rfl
      · simp only [ite_true]; exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false]; exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hcnt : ∑ z ∈ F, (ordZ z.1 : ℝ) ≤ 2 * A₀ * log ((n : ℝ) + 4 * T) := by
      have hb : ∀ (G : Finset Ztype) (u : ℝ), (∀ z ∈ G, u < z.1.im ∧ z.1.im ≤ u + 1) → |u| + 3 ≤ (n : ℝ) + 4 * T →
          ∑ z ∈ G, (ordZ z.1 : ℝ) ≤ A₀ * log ((n : ℝ) + 4 * T) := fun G u hG hu =>
        (sum_ord_sub_le_N hG).trans ((hloc u).trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hu) (by linarith)))
      have h1 := hb (F.filter fun z => z.1.im ≤ lo) (lo - 1)
        (fun z hz => ⟨by linarith [(hlo_mem z (mem_filter.mp hz).1).1], by linarith [(mem_filter.mp hz).2]⟩)
        (by have := abs_le.mp hlo_abs; linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |lo - 1| ≤ 3 * T + (n : ℝ) + 3)])
      have h2 := hb (F.filter fun z => ¬z.1.im ≤ lo) lo
        (fun z hz => ⟨not_le.mp (mem_filter.mp hz).2, (hlo_mem z (mem_filter.mp hz).1).2⟩) (by linarith)
      rw [← sum_filter_add_sum_filter_not F (fun z : Ztype => z.1.im ≤ lo)]; linarith
    calc _ ≤ (∑ z ∈ F, (ordZ z.1 : ℝ)) * (((n : ℝ) + 1) ^ 3)⁻¹ := by
          rw [sum_mul]; refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hfl : (n : ℝ) ≤ sgn * (z.1.im - a) - 1 := (mem_filter.mp hz).2 ▸ Nat.floor_le (by linarith [hS z (mem_filter.mp hz).1])
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      _ ≤ (2 * A₀ * log ((n : ℝ) + 4 * T)) * (((n : ℝ) + 1) ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 2 * A₀ * (log ((n : ℝ) + 4 * T) / ((n : ℝ) + 1) ^ 3) := by ring
  calc _ ≤ 2 * A₀ * ∑ n ∈ S.image idx, log ((n : ℝ) + 4 * T) / ((n : ℝ) + 1) ^ 3 := by rw [mul_sum]; exact sum_le_sum hbuck
    _ ≤ 2 * A₀ * (4 * log (4 * T)) := mul_le_mul_of_nonneg_left (sum_weights_bucket_le _ (by linarith)) (by positivity)
    _ = 8 * A₀ * log (4 * T) := by ring

lemma off_window_finset_sum_le {A₀ Cφ L T : ℝ} {d : ℕ} (hA₀ : 1 ≤ A₀)
    (hL : 8 ≤ L) (hT : 10 < T) (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hloc : ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (F : Finset Ztype) (hF_out : ∀ z ∈ F, ¬(T < z.1.im ∧ z.1.im ≤ 2 * T)) :
    ∑ z ∈ F, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤
      (64 * Cφ ^ 2 * A₀ + 2 * A₀) * L * rexp (L / 2) * log (4 * T) := by
  let F_lo := F.filter fun z => z.1.im ≤ T - 1
  let F_hi := F.filter fun z => 2 * T + 1 < z.1.im
  let F_col := F.filter fun z => T - 1 < z.1.im ∧ z.1.im ≤ 2 * T + 1
  have hsplit : ∑ z ∈ F, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 =
      (∑ z ∈ F_lo, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2) +
      (∑ z ∈ F_hi, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2) +
      (∑ z ∈ F_col, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2) := by
    have hU : F = F_lo ∪ (F_hi ∪ F_col) := by
      ext z; simp only [mem_union, mem_filter, F_lo, F_hi, F_col]
      exact ⟨fun hz => by
        by_cases h1 : z.1.im ≤ T - 1; · exact Or.inl ⟨hz, h1⟩
        by_cases h2 : 2 * T + 1 < z.1.im; · exact Or.inr (Or.inl ⟨hz, h2⟩)
        exact Or.inr (Or.inr ⟨hz, not_le.mp h1, not_lt.mp h2⟩), fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    rw [hU, sum_union (disjoint_left.mpr fun z h1 h2 => by simp only [mem_union, mem_filter, F_lo, F_hi, F_col] at h1 h2; rcases h2 with h2 | h2 <;> linarith),
      sum_union (disjoint_left.mpr fun z h1 h2 => by simp only [mem_filter, F_hi, F_col] at h1 h2; linarith)]; ring
  have hcol : ∑ z ∈ F_col, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤ 2 * A₀ * rexp (L / 2) * log (4 * T) := by
    let c1 := F_col.filter fun z => z.1.im ≤ T; let c2 := F_col.filter fun z => 2 * T < z.1.im
    have hU : F_col = c1 ∪ c2 := by
      ext z; simp only [mem_union, mem_filter, c1, c2, F_col]
      exact ⟨fun ⟨hz, h1, h2⟩ => if hle : z.1.im ≤ T then Or.inl ⟨⟨hz, h1, h2⟩, hle⟩
        else Or.inr ⟨⟨hz, h1, h2⟩, not_le.mp fun hle2 => hF_out z hz ⟨not_le.mp hle, hle2⟩⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have hb : ∀ (S : Finset Ztype) (a : ℝ), (∀ z ∈ S, a < z.1.im ∧ z.1.im ≤ a + 1) → |a| + 3 ≤ 4 * T →
        ∑ z ∈ S, (ordZ z.1 : ℝ) ≤ A₀ * log (4 * T) := fun S a hS ha =>
      (sum_ord_sub_le_N hS).trans ((hloc a).trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ha) (by linarith)))
    have hc1 := hb c1 (T - 1) (fun z hz => by simp only [mem_filter, c1, F_col] at hz; exact ⟨hz.1.2.1, by linarith⟩) (by rw [abs_of_pos (by linarith)]; linarith)
    have hc2 := hb c2 (2 * T) (fun z hz => by simp only [mem_filter, c2, F_col] at hz; exact ⟨hz.2, hz.1.2.2⟩) (by rw [abs_of_pos (by linarith)]; linarith)
    calc _ ≤ (∑ z ∈ F_col, (ordZ z.1 : ℝ)) * rexp (L / 2) := by
          rw [sum_mul]; exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_norm_uC_sq_le_exp hL z.2.2.1 z.2.2.2) (Nat.cast_nonneg _)
      _ ≤ (2 * A₀ * log (4 * T)) * rexp (L / 2) := mul_le_mul_of_nonneg_right
          (by rw [hU, sum_union (disjoint_left.mpr fun z h1 h2 => by simp only [mem_filter, c1, c2] at h1 h2; linarith)]; linarith) (exp_pos _).le
      _ = 2 * A₀ * rexp (L / 2) * log (4 * T) := by ring
  have hwing : ∀ (S : Finset Ztype) (a sgn : ℝ), |a| ≤ 3 * T → (sgn = 1 ∨ sgn = -1) →
      (∀ z ∈ S, 1 ≤ sgn * (z.1.im - a) ∧ sgn * (z.1.im - a) ≤ distI T z.1.im) →
      ∑ z ∈ S, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤ 32 * Cφ ^ 2 * A₀ * L * rexp (L / 2) * log (4 * T) := fun S a sgn ha hsgn hS => by
    have hpt : ∑ z ∈ S, (ordZ z.1 : ℝ) * ∑ k : Fin d, ‖uC L T z.1 (k : ℕ)‖ ^ 2 ≤
        4 * Cφ ^ 2 * L * rexp (L / 2) * ∑ z ∈ S, (ordZ z.1 : ℝ) * ((sgn * (z.1.im - a)) ^ 3)⁻¹ := by
      rw [mul_sum]; refine sum_le_sum fun z hz => ?_
      have h1 := (uC_tail_sum_le hL (by linarith) hCφ hd z ((hS z hz).1.trans (hS z hz).2)).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (by linarith [(hS z hz).1]) 3) (pow_le_pow_left₀ (by linarith [(hS z hz).1]) (hS z hz).2 3)) (by positivity))
      linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (ordZ z.1))]
    calc _ ≤ 4 * Cφ ^ 2 * L * rexp (L / 2) * (8 * A₀ * log (4 * T)) :=
          hpt.trans (mul_le_mul_of_nonneg_left (sum_ord_inv_cube_le hA₀ hT ha hsgn hloc S fun z hz => (hS z hz).1) (by positivity))
      _ = 32 * Cφ ^ 2 * A₀ * L * rexp (L / 2) * log (4 * T) := by ring
  have hlo := hwing F_lo T (-1) (by rw [abs_of_pos (by linarith)]; linarith) (Or.inr rfl) fun z hz =>
    ⟨by linarith [(mem_filter.mp hz).2], (le_trans (by linarith) (le_max_left (T - z.1.im) (z.1.im - 2 * T))).trans (le_max_right 0 _)⟩
  have hhi := hwing F_hi (2 * T) 1 (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl rfl) fun z hz =>
    ⟨by linarith [(mem_filter.mp hz).2], (le_trans (by linarith) (le_max_right (T - z.1.im) (z.1.im - 2 * T))).trans (le_max_right 0 _)⟩
  have hlog_nn : 0 ≤ log (4 * T) := log_nonneg (by linarith)
  rw [hsplit]; nlinarith [mul_nonneg (show 0 ≤ 2 * A₀ * rexp (L / 2) by positivity) hlog_nn]

abbrev offGrid (d : ℕ) : Type := {k : ℤ // k < 0 ∨ (d : ℤ) ≤ k}

lemma uR_sq_le_ibp {L T Cφ : ℝ} (hL : 8 ≤ L) (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    {γ : ℝ} {k : ℤ} (hne : γ - (T + (k : ℝ) * (2 * π / L)) ≠ 0) :
    uR L T γ k ^ 2 ≤ 4 * Cφ ^ 2 * rexp (L / 2) * ((γ - (T + (k : ℝ) * (2 * π / L))) ^ 4)⁻¹ := by
  rw [show uR L T γ k ^ 2 = ‖uC L T (1 / 2 + cI * (γ : ℂ)) k‖ ^ 2 by rw [uC_onLine, norm_real, norm_eq_abs, sq_abs]]
  simpa using uC_sq_le_ibp hL hCφ (z := 1 / 2 + cI * (γ : ℂ)) (by simp) (by simp; norm_num) (by simpa using hne)

lemma offGrid_tsum_le {L T Cφ : ℝ} {d : ℕ} (hL : 8 ≤ L)
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    (hd : T - 1 ≤ (d : ℝ) * (2 * π / L)) {γ : ℝ} (hlo : T + 1 < γ) (hhi : γ ≤ 2 * T - 2) :
    ∑' k : offGrid d, uR L T γ k.1 ^ 2 ≤
      4 * Cφ ^ 2 * L * rexp (L / 2) * (((γ - T) ^ 3)⁻¹ + ((2 * T - 1 - γ) ^ 3)⁻¹) := by
  have hLpos : 0 < L := by linarith
  have hh : 0 < 2 * π / L := by positivity
  refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun F => ?_
  let Fneg := F.filter fun k => k.1 < 0; let Fpos := F.filter fun k => (d : ℤ) ≤ k.1
  have h1 : ∑ k ∈ F, uR L T γ k.1 ^ 2 ≤ (∑ k ∈ Fneg, uR L T γ k.1 ^ 2) + ∑ k ∈ Fpos, uR L T γ k.1 ^ 2 := by
    have hsub : F ⊆ Fneg ∪ Fpos := fun k hk => by rw [mem_union]; rcases k.2 with h | h; exacts [Or.inl (mem_filter.mpr ⟨hk, h⟩), Or.inr (mem_filter.mpr ⟨hk, h⟩)]
    linarith [sum_le_sum_of_subset_of_nonneg (f := fun k : offGrid d => uR L T γ k.1 ^ 2) hsub (fun _ _ _ => sq_nonneg _),
      sum_union_inter (s₁ := Fneg) (s₂ := Fpos) (f := fun k : offGrid d => uR L T γ k.1 ^ 2),
      sum_nonneg (s := Fneg ∩ Fpos) (f := fun k : offGrid d => uR L T γ k.1 ^ 2) fun _ _ => sq_nonneg _]
  have hray : ∀ (S : Finset (offGrid d)) (D : ℝ) (mp : offGrid d → ℕ), 1 ≤ D → Set.InjOn mp (S : Set (offGrid d)) →
      (∀ k ∈ S, D + (mp k : ℝ) * (2 * π / L) ≤ |γ - (T + (k.1 : ℝ) * (2 * π / L))|) →
      ∑ k ∈ S, uR L T γ k.1 ^ 2 ≤ 4 * Cφ ^ 2 * L * rexp (L / 2) * (D ^ 3)⁻¹ := fun S D mp hD hinj hlb => by
    have hpt : ∀ k ∈ S, uR L T γ k.1 ^ 2 ≤ 4 * Cφ ^ 2 * rexp (L / 2) * ((D + (mp k : ℝ) * (2 * π / L)) ^ 4)⁻¹ := fun k hk => by
      have hlb0 : 0 < D + (mp k : ℝ) * (2 * π / L) := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (mp k)) hh.le]
      have hne : γ - (T + (k.1 : ℝ) * (2 * π / L)) ≠ 0 := fun h0 => by have := hlb k hk; rw [h0, abs_zero] at this; linarith
      have hpow : (D + (mp k : ℝ) * (2 * π / L)) ^ 4 ≤ (γ - (T + (k.1 : ℝ) * (2 * π / L))) ^ 4 := by
        rw [← show |γ - (T + (k.1 : ℝ) * (2 * π / L))| ^ 4 = (γ - (T + (k.1 : ℝ) * (2 * π / L))) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ hlb0.le (hlb k hk) 4
      exact (uR_sq_le_ibp hL hCφ hne).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity))
    have hsum_img : ∑ n ∈ S.image mp, ((D + (n : ℝ) * (2 * π / L)) ^ 4)⁻¹ ≤ L * (D ^ 3)⁻¹ :=
      ((summable_of_sum_le (fun _ => by positivity) fun G => by
        obtain ⟨N, hN⟩ := G.exists_nat_subset_range
        exact (sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity).trans (sum_inv_pow_four_le (by linarith) hh N)).sum_le_tsum
          (S.image mp) fun _ _ => by positivity).trans (tsum_inv_pow_four_le hD hL)
    calc ∑ k ∈ S, uR L T γ k.1 ^ 2
        ≤ 4 * Cφ ^ 2 * rexp (L / 2) * ∑ n ∈ S.image mp, ((D + (n : ℝ) * (2 * π / L)) ^ 4)⁻¹ := by
          rw [sum_image hinj, mul_sum]; exact sum_le_sum hpt
      _ ≤ 4 * Cφ ^ 2 * rexp (L / 2) * (L * (D ^ 3)⁻¹) := mul_le_mul_of_nonneg_left hsum_img (by positivity)
      _ = 4 * Cφ ^ 2 * L * rexp (L / 2) * (D ^ 3)⁻¹ := by ring
  have hneg := hray Fneg (γ - T) (fun k => (-k.1).toNat) (by linarith)
    (fun a ha b hb hab => by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; dsimp only at hab; apply Subtype.ext; omega)
    fun k hk => by
      have := (mem_filter.mp hk).2
      rw [show γ - (T + (k.1 : ℝ) * (2 * π / L)) = (γ - T) + ((-k.1).toNat : ℝ) * (2 * π / L) by
        rw [show (k.1 : ℝ) = -((-k.1).toNat : ℝ) by exact_mod_cast (show k.1 = -((-k.1).toNat : ℤ) by omega)]; ring]
      exact le_abs_self _
  have hpos := hray Fpos (2 * T - 1 - γ) (fun k => (k.1 - d).toNat) (by linarith)
    (fun a ha b hb hab => by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; dsimp only at hab; apply Subtype.ext; omega)
    fun k hk => by
      have := (mem_filter.mp hk).2
      have hk_eq : (k.1 : ℝ) = (d : ℝ) + ((k.1 - d).toNat : ℝ) := by exact_mod_cast (show k.1 = d + ((k.1 - d).toNat : ℤ) by omega)
      exact (show _ ≤ (T + (k.1 : ℝ) * (2 * π / L)) - γ by rw [hk_eq]; nlinarith).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  linarith

lemma onLine_defect_sum_le {A₀ Cφ L T : ℝ} {d : ℕ} (hA₀ : 1 ≤ A₀) (hL : 8 ≤ L) (hT : 10 < T)
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    (hd : T - 1 ≤ (d : ℝ) * (2 * π / L)) (hloc : ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (Zon : Finset Ztype) (hZon : ∀ z ∈ Zon, T < z.1.im ∧ z.1.im ≤ 2 * T) :
    ∑ z ∈ Zon, (ordZ z.1 : ℝ) * ∑' k : offGrid d, uR L T z.1.im k.1 ^ 2 ≤
      (3 * A₀ + 64 * Cφ ^ 2 * A₀ * L * rexp (L / 2)) * log (4 * T) := by
  let del : ℝ → ℝ := fun γ => ∑' k : offGrid d, uR L T γ k.1 ^ 2
  have hdel_le1 : ∀ γ : ℝ, del γ ≤ 1 := fun γ => by
    have h := hasSum_uR_mul (T := T) hL γ γ; rw [sub_self, mul_zero, kWin_zero hL] at h
    have hs : Summable (fun k : ℤ => uR L T γ k ^ 2) := h.summable.congr fun k => (sq _).symm
    exact (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun F => by
      let emb : offGrid d ↪ ℤ := Function.Embedding.subtype _
      change ∑ x ∈ F, uR L T γ (emb x) ^ 2 ≤ _; rw [← sum_map F emb (fun k => uR L T γ k ^ 2)]
      exact hs.sum_le_tsum (F.map emb) fun _ _ => sq_nonneg _).trans_eq (by simpa [sq] using h.tsum_eq)
  let Zint := Zon.filter fun z => T + 1 < z.1.im ∧ z.1.im ≤ 2 * T - 2
  let Zcol := Zon.filter fun z => ¬(T + 1 < z.1.im ∧ z.1.im ≤ 2 * T - 2)
  have hcol : ∑ z ∈ Zcol, (ordZ z.1 : ℝ) * del z.1.im ≤ 3 * A₀ * log (4 * T) := by
    let c1 := Zcol.filter fun z => z.1.im ≤ T + 1
    let c2 := Zcol.filter fun z => 2 * T - 2 < z.1.im ∧ z.1.im ≤ 2 * T - 1
    let c3 := Zcol.filter fun z => 2 * T - 1 < z.1.im
    have hsub : Zcol ⊆ c1 ∪ (c2 ∪ c3) := fun z hz => by
      simp only [mem_union, mem_filter, c1, c2, c3, Zcol] at hz ⊢
      by_cases h1 : z.1.im ≤ T + 1; · exact Or.inl ⟨hz, h1⟩
      have h2 : 2 * T - 2 < z.1.im := by by_contra hc; exact hz.2 ⟨not_le.mp h1, not_lt.mp hc⟩
      by_cases h3 : z.1.im ≤ 2 * T - 1; · exact Or.inr (Or.inl ⟨hz, h2, h3⟩)
      exact Or.inr (Or.inr ⟨hz, not_le.mp h3⟩)
    have hb : ∀ (S : Finset Ztype) (a : ℝ), (∀ z ∈ S, a < z.1.im ∧ z.1.im ≤ a + 1) → |a| + 3 ≤ 4 * T →
        ∑ z ∈ S, (ordZ z.1 : ℝ) ≤ A₀ * log (4 * T) := fun S a hS ha =>
      (sum_ord_sub_le_N hS).trans ((hloc a).trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ha) (by linarith)))
    have hc1 := hb c1 T (fun z hz => ⟨(hZon z (mem_filter.mp (mem_filter.mp hz).1).1).1, (mem_filter.mp hz).2⟩) (by rw [abs_of_pos (by linarith)]; linarith)
    have hc2 := hb c2 (2 * T - 2) (fun z hz => ⟨(mem_filter.mp hz).2.1, by linarith [(mem_filter.mp hz).2.2]⟩) (by rw [abs_of_pos (by linarith)]; linarith)
    have hc3 := hb c3 (2 * T - 1) (fun z hz => ⟨(mem_filter.mp hz).2, by linarith [(hZon z (mem_filter.mp (mem_filter.mp hz).1).1).2]⟩) (by rw [abs_of_pos (by linarith)]; linarith)
    have hu1 := sum_union_inter (s₁ := c1) (s₂ := c2 ∪ c3) (f := fun z : Ztype => (ordZ z.1 : ℝ))
    have hu2 := sum_union_inter (s₁ := c2) (s₂ := c3) (f := fun z : Ztype => (ordZ z.1 : ℝ))
    have hi1 : 0 ≤ ∑ z ∈ c1 ∩ (c2 ∪ c3), (ordZ z.1 : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hi2 : 0 ≤ ∑ z ∈ c2 ∩ c3, (ordZ z.1 : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith [sum_le_sum (s := Zcol) fun z _ => mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (ordZ z.1)) (hdel_le1 z.1.im),
      sum_le_sum_of_subset_of_nonneg (f := fun z : Ztype => (ordZ z.1 : ℝ)) hsub fun _ _ _ => Nat.cast_nonneg _]
  have hint : ∑ z ∈ Zint, (ordZ z.1 : ℝ) * del z.1.im ≤ 64 * Cφ ^ 2 * A₀ * L * rexp (L / 2) * log (4 * T) := by
    have hpt : ∑ z ∈ Zint, (ordZ z.1 : ℝ) * del z.1.im ≤
        4 * Cφ ^ 2 * L * rexp (L / 2) *
          ((∑ z ∈ Zint, (ordZ z.1 : ℝ) * ((1 * (z.1.im - T)) ^ 3)⁻¹) +
           ∑ z ∈ Zint, (ordZ z.1 : ℝ) * (((-1) * (z.1.im - (2 * T - 1))) ^ 3)⁻¹) := by
      rw [← sum_add_distrib, mul_sum]; refine sum_le_sum fun z hz => ?_
      have hzm := (mem_filter.mp hz).2
      rw [show 1 * (z.1.im - T) = z.1.im - T by ring, show (-1) * (z.1.im - (2 * T - 1)) = 2 * T - 1 - z.1.im by ring]
      linarith [mul_le_mul_of_nonneg_left (offGrid_tsum_le hL hCφ hd hzm.1 hzm.2) (Nat.cast_nonneg (α := ℝ) (ordZ z.1))]
    have hL1 := sum_ord_inv_cube_le hA₀ hT (a := T) (sgn := 1) (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl rfl) hloc Zint fun z hz => by linarith [(mem_filter.mp hz).2.1]
    have hR1 := sum_ord_inv_cube_le hA₀ hT (a := 2 * T - 1) (sgn := -1) (by rw [abs_of_pos (by linarith)]; linarith) (Or.inr rfl) hloc Zint fun z hz => by linarith [(mem_filter.mp hz).2.2]
    calc _ ≤ 4 * Cφ ^ 2 * L * rexp (L / 2) * (8 * A₀ * log (4 * T) + 8 * A₀ * log (4 * T)) :=
          hpt.trans (mul_le_mul_of_nonneg_left (add_le_add hL1 hR1) (by positivity))
      _ = 64 * Cφ ^ 2 * A₀ * L * rexp (L / 2) * log (4 * T) := by ring
  rw [← sum_filter_add_sum_filter_not Zon (fun z : Ztype => T + 1 < z.1.im ∧ z.1.im ≤ 2 * T - 2)]; linarith

lemma build_ZeroFrame {L T : ℝ} (hL : 8 ≤ L) (hT : 10 < T) (d : ℕ) :
    ∃ F : ZetaS.ZeroFrame,
      F.d = d ∧ F.k = kWin L ∧ F.Λ = L * T / (2 * π) ∧ F.Nw = N rZ T (2 * T) ∧ F.NdW = Nd rZ T (2 * T) ∧
      (∀ (j k : Fin F.d), (F.Gt j k : ℂ) = ∑ z ∈ (finite_nontrivialZeros T (2 * T)).toFinset, (ordZ z : ℂ) * uC L T z (j : ℕ) * uC L T z (k : ℕ)) ∧
      (∑ i, (F.m i : ℝ) * F.delta i =
        ∑ z ∈ ((finite_nontrivialZeros T (2 * T)).toFinset.filter fun z => z.re = 1 / 2), (ordZ z : ℝ) * ∑' k : offGrid d, uR L T z.im k.1 ^ 2) := by
  have hLpos : 0 < L := by linarith
  let Z := (finite_nontrivialZeros T (2 * T)).toFinset
  let Zon := Z.filter fun z => z.re = 1 / 2
  let Zpos := Z.filter fun z => 1 / 2 < z.re
  let Zneg := Z.filter fun z => z.re < 1 / 2
  have hZmem : ∀ z ∈ Z, rZ z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < z.im ∧ z.im ≤ 2 * T := fun z hz => (Set.Finite.mem_toFinset (finite_nontrivialZeros T (2 * T))).mp hz
  have hZpart : Z = Zon ∪ (Zpos ∪ Zneg) := by
    ext z; simp only [mem_union, mem_filter, Zon, Zpos, Zneg]
    exact ⟨fun hz => by rcases lt_trichotomy z.re (1 / 2) with h | h | h; exacts [Or.inr (Or.inr ⟨hz, h⟩), Or.inl ⟨hz, h⟩, Or.inr (Or.inl ⟨hz, h⟩)],
      by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hdisj1 : Disjoint Zon (Zpos ∪ Zneg) := disjoint_left.mpr fun z h1 h2 => by simp only [mem_union, mem_filter, Zon, Zpos, Zneg] at h1 h2; rcases h2 with h2 | h2 <;> linarith
  have hdisj2 : Disjoint Zpos Zneg := disjoint_left.mpr fun z h1 h2 => by simp only [mem_filter, Zpos, Zneg] at h1 h2; linarith
  let refl : ℂ → ℂ := fun z => 1 - conj z
  have hrefl_invol : ∀ z, refl (refl z) = z := fun z => by dsimp [refl]; simp
  have hrefl_in : ∀ z ∈ Z, refl z ∈ Z := fun z hz => by
    have hm := hZmem z hz; have hro := (refl_zero_and_ord hm.1 hm.2.1 hm.2.2.1).1
    exact (Set.Finite.mem_toFinset _).mpr ⟨hro.1, hro.2.1, hro.2.2, by simp [refl, hm.2.2.2.1], by simp [refl, hm.2.2.2.2]⟩
  have hrefl_mem : ∀ z ∈ Zpos, refl z ∈ Zneg := fun z hz => mem_filter.mpr ⟨hrefl_in z (mem_filter.mp hz).1, by simp [refl]; linarith [(mem_filter.mp hz).2]⟩
  have hrefl_mem' : ∀ z ∈ Zneg, refl z ∈ Zpos := fun z hz => mem_filter.mpr ⟨hrefl_in z (mem_filter.mp hz).1, by simp [refl]; linarith [(mem_filter.mp hz).2]⟩
  have hcard_neg : Zneg.card = Zpos.card :=
    card_bij (fun z _ => refl z) hrefl_mem' (fun a _ b _ h => by rw [← hrefl_invol a, h, hrefl_invol]) (fun z hz => ⟨refl z, hrefl_mem z hz, hrefl_invol z⟩)
  let γs := Zon.image Complex.im; let n := γs.card; let eγ : Fin n ↪o ℝ := γs.orderEmbOfFin rfl
  let zOn : Fin n → ℂ := fun i => 1 / 2 + cI * (eγ i : ℂ)
  have hzOn_mem : ∀ i : Fin n, zOn i ∈ Zon := fun i => by
    obtain ⟨w, hw, hwim⟩ := mem_image.mp (γs.orderEmbOfFin_mem rfl i)
    rwa [show zOn i = w from Complex.ext (by simp [zOn, (mem_filter.mp hw).2]) (by simp [zOn, hwim, eγ])]
  have hsum_zOn : ∀ {M : Type} [AddCommMonoid M] (f : ℂ → M), ∑ i : Fin n, f (zOn i) = ∑ z ∈ Zon, f z := fun f =>
    sum_bij (fun i _ => zOn i) (fun i _ => hzOn_mem i) (fun a _ b _ h => eγ.injective (by simpa [zOn] using congrArg Complex.im h))
      (fun z hz => by obtain ⟨i, hi⟩ : z.im ∈ Set.range eγ := by rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hz
                      exact ⟨i, mem_univ i, Complex.ext (by simp [zOn, (mem_filter.mp hz).2]) (by simp [zOn, hi])⟩) (fun _ _ => rfl)
  have hcard_on : Zon.card = n := by have h := hsum_zOn (fun _ : ℂ => (1 : ℕ)); simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h; exact h.symm
  let m : Fin n → ℕ := fun i => ordZ (zOn i)
  let x : Fin n → ℝ := fun i => L / (2 * π) * eγ i
  let U : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun k i => uR L T (eγ i) (k : ℕ)
  let Etr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑' k : offGrid d, uR L T (eγ i) k.1 * uR L T (eγ j) k.1
  have hsum_off : ∀ i j : Fin n, Summable (fun k : offGrid d => uR L T (eγ i) k.1 * uR L T (eγ j) k.1) := fun i j =>
    (hasSum_uR_mul (T := T) hL (eγ i) (eγ j)).summable.subtype _
  have hEtr_psd : Etr.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => by simp only [star_trivial, Etr, Matrix.of_apply]; congr 1; ext k; ring) fun v => ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Etr, Matrix.of_apply]
    have hsum_ij : ∀ i j : Fin n, Summable (fun k : offGrid d => (v i * uR L T (eγ i) k.1) * (v j * uR L T (eγ j) k.1)) :=
      fun i j => ((hsum_off i j).mul_left (v i * v j)).congr fun k => by ring
    rw [show ∑ i, v i * ∑ j, (∑' k : offGrid d, uR L T (eγ i) k.1 * uR L T (eγ j) k.1) * v j =
        ∑' k : offGrid d, (∑ i, v i * uR L T (eγ i) k.1) ^ 2 by
      trans ∑ i, ∑' k : offGrid d, ∑ j, (v i * uR L T (eγ i) k.1) * (v j * uR L T (eγ j) k.1)
      · refine sum_congr rfl fun i _ => (mul_sum ..).trans ((sum_congr rfl fun j _ => by
          rw [← tsum_mul_right, ← tsum_mul_left]; congr 1; ext k; ring).trans (Summable.tsum_finsetSum fun j _ => hsum_ij i j).symm)
      · rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsum_ij i j]
        congr 1; ext k; rw [sq, sum_mul]; exact sum_congr rfl fun i _ => (mul_sum ..).symm]
    exact tsum_nonneg fun _ => sq_nonneg _
  have hgram_eq : Uᵀ * U = ZetaS.kerMat (kWin L) x - Etr := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, ZetaS.kerMat, Matrix.of_apply, U, Etr]
    have hP := hasSum_uR_mul (T := T) hL (eγ i) (eγ j)
    let sIn : Set ℤ := {k : ℤ | 0 ≤ k ∧ k < (d : ℤ)}
    have hsp := Summable.tsum_add_tsum_compl (s := sIn) (hP.summable.subtype sIn) (hP.summable.subtype sInᶜ)
    let e1 : Fin d ≃ sIn := ⟨fun k => ⟨(k : ℕ), ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr k.2⟩⟩,
      fun k => ⟨k.1.toNat, by have hk : 0 ≤ k.1 ∧ k.1 < (d : ℤ) := k.2; omega⟩, fun _ => Fin.ext (by simp), fun k => Subtype.ext (by have hk : 0 ≤ k.1 ∧ k.1 < (d : ℤ) := k.2; dsimp; omega)⟩
    let e2 : offGrid d ≃ (sInᶜ : Set ℤ) := ⟨fun k => ⟨k.1, by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sIn]; have := k.2; omega⟩,
      fun k => ⟨k.1, by have := k.2; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sIn] at this; omega⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← Equiv.tsum_eq e1, tsum_fintype, ← Equiv.tsum_eq e2, show ∑' k : ℤ, uR L T (eγ i) k * uR L T (eγ j) k = kWin L (x i - x j) by
      rw [show x i - x j = L / (2 * π) * (eγ i - eγ j) by dsimp [x]; ring]; exact hP.tsum_eq] at hsp
    simp only [e1, e2, Equiv.coe_fn_mk] at hsp; linarith
  let Qoff : Matrix (Fin d) (Fin d) ℝ := ZetaS.Z9.offBlock Zpos (fun z => (2 * ordZ z : ℝ)) (fun z k => (uC L T z (k : ℕ)).re) (fun z k => (uC L T z (k : ℕ)).im)
  have hQoff_herm : Qoff.IsHermitian := ZetaS.Z9.offBlock_herm _ _ _ _
  let Noff := ∑ z ∈ Zpos ∪ Zneg, ordZ z
  let F : ZetaS.ZeroFrame :=
    { d := d, n := n, m := m, one_le_m := fun i => by have hm := hZmem (zOn i) (mem_filter.mp (hzOn_mem i)).1; exact one_le_ord_zeta hm.1 hm.2.1 hm.2.2.1,
      x := x, x_mono := fun a b hab => mul_lt_mul_of_pos_left (eγ.strictMono hab) (by positivity),
      U := U, k := kWin L, k_zero := kWin_zero hL, k_even := kWin_even L, k_posDef := kWin_posDef hL,
      Etr := Etr, Etr_psd := hEtr_psd, gram_eq := hgram_eq, Qoff := Qoff, Qoff_herm := hQoff_herm, p := Zpos.card,
      nplus_off := ZetaS.Z9.offBlock_inertia Zpos _ (fun _ _ => by positivity) _ _, Noff := Noff,
      Noff_ge := by
        calc 2 * Zpos.card = ∑ _z ∈ Zpos ∪ Zneg, (1 : ℕ) := by rw [sum_const, smul_eq_mul, mul_one, card_union_of_disjoint hdisj2, hcard_neg]; ring
          _ ≤ Noff := sum_le_sum fun z hz => by
              have hm := hZmem z (by rcases mem_union.mp hz with h | h <;> exact (mem_filter.mp h).1)
              exact one_le_ord_zeta hm.1 hm.2.1 hm.2.2.1,
      Λ := L * T / (2 * π), Λ_nonneg := by positivity,
      x_span := fun i j => by
        have hi := hZmem (zOn i) (mem_filter.mp (hzOn_mem i)).1; have hj := hZmem (zOn j) (mem_filter.mp (hzOn_mem j)).1
        have : eγ j - eγ i ≤ T := by have h1 := hi.2.2.2.1; have h2 := hj.2.2.2.2; simp [zOn] at h1 h2; linarith
        dsimp [x]; calc L / (2 * π) * eγ j - L / (2 * π) * eγ i = L / (2 * π) * (eγ j - eγ i) := by ring
          _ ≤ L / (2 * π) * T := mul_le_mul_of_nonneg_left this (by positivity)
          _ = L * T / (2 * π) := by ring }
  refine ⟨F, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold ZetaS.ZeroFrame.Nw N Complex.zeroCountOn; rw [finsum_mem_eq_finite_toFinset_sum _ (finite_nontrivialZeros T (2 * T))]
    change (∑ i, ordZ (zOn i)) + ∑ z ∈ Zpos ∪ Zneg, ordZ z = ∑ z ∈ Z, ordZ z
    rw [hsum_zOn, ← sum_union hdisj1, ← hZpart]
  · unfold ZetaS.ZeroFrame.NdW Nd; rw [Set.ncard_eq_toFinset_card _ (finite_nontrivialZeros T (2 * T))]
    change n + 2 * Zpos.card = Z.card; rw [hZpart, card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, hcard_on, hcard_neg]; ring
  · intro j k
    change (((F.U * Matrix.diagonal (fun i => (F.m i : ℝ)) * F.Uᵀ + F.Qoff) j k : ℝ) : ℂ) = ∑ z ∈ Z, (ordZ z : ℂ) * uC L T z (j : ℕ) * uC L T z (k : ℕ)
    rw [Matrix.add_apply, Complex.ofReal_add, hZpart, sum_union hdisj1, sum_union hdisj2]
    congr 1
    · change (((U * Matrix.diagonal (fun i => (m i : ℝ)) * Uᵀ) j k : ℝ) : ℂ) = _
      rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, Matrix.of_apply, m]
      rw [Complex.ofReal_sum, ← hsum_zOn]; refine sum_congr rfl fun i _ => ?_
      change ((uR L T (eγ i) (j : ℕ) * (ordZ (zOn i) : ℝ) * uR L T (eγ i) (k : ℕ) : ℝ) : ℂ) = (ordZ (zOn i) : ℂ) * uC L T (zOn i) (j : ℕ) * uC L T (zOn i) (k : ℕ)
      dsimp only [zOn]; rw [uC_onLine, uC_onLine]; push_cast; ring
    · have hneg : ∑ z ∈ Zneg, (ordZ z : ℂ) * uC L T z (j : ℕ) * uC L T z (k : ℕ) =
          ∑ z ∈ Zpos, (ordZ z : ℂ) * conj (uC L T z (j : ℕ)) * conj (uC L T z (k : ℕ)) :=
        sum_bij (fun z _ => refl z) hrefl_mem' (fun a _ b _ h => by rw [← hrefl_invol a, h, hrefl_invol])
          (fun z hz => ⟨refl z, hrefl_mem z hz, hrefl_invol z⟩) fun z hz => by
            have hm := hZmem z (mem_filter.mp hz).1
            dsimp only [refl]; rw [(refl_zero_and_ord hm.1 hm.2.1 hm.2.2.1).2, uC_refl, uC_refl, conj_conj, conj_conj]
      rw [hneg, ← sum_add_distrib]
      change ((Qoff j k : ℝ) : ℂ) = _
      simp only [Qoff, ZetaS.Z9.offBlock, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [Complex.ofReal_sum]; refine sum_congr rfl fun z _ => ?_
      have hpair : ∀ a b : ℂ, a * b + conj a * conj b = ((2 * (a.re * b.re - a.im * b.im) : ℝ) : ℂ) := fun a b => by
        rw [← map_mul, Complex.add_conj]; simp [Complex.mul_re]
      have hp := hpair (uC L T z (j : ℕ)) (uC L T z (k : ℕ)); rw [show ((2 * (ordZ z : ℝ) * ((uC L T z (j : ℕ)).re * (uC L T z (k : ℕ)).re - (uC L T z (j : ℕ)).im * (uC L T z (k : ℕ)).im) : ℝ) : ℂ) = (ordZ z : ℂ) * ((2 * ((uC L T z (j : ℕ)).re * (uC L T z (k : ℕ)).re - (uC L T z (j : ℕ)).im * (uC L T z (k : ℕ)).im) : ℝ) : ℂ) by push_cast; ring, ← hp]; ring
  · change ∑ i, (F.m i : ℝ) * F.delta i = ∑ z ∈ Zon, (ordZ z : ℝ) * ∑' k : offGrid d, uR L T z.im k.1 ^ 2
    rw [← hsum_zOn]; refine sum_congr rfl fun i _ => ?_
    change (ordZ (zOn i) : ℝ) * (∑' k : offGrid d, uR L T (eγ i) k.1 * uR L T (eγ i) k.1) = _
    congr 1; rw [show (zOn i).im = eγ i by simp [zOn]]; congr 1; ext k; ring

lemma tail_perturb {A₀ Cφ L T : ℝ} {d : ℕ} (hA₀ : 1 ≤ A₀) (hL : 8 ≤ L) (hT : 10 < T)
    (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (Vw L)) t| ≤ Cφ * L)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hloc : ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (F : ZetaS.ZeroFrame) (hFd : F.d = d)
    (hGt : ∀ (j k : Fin F.d), (F.Gt j k : ℂ) = ∑ z ∈ (finite_nontrivialZeros T (2 * T)).toFinset, (ordZ z : ℂ) * uC L T z (j : ℕ) * uC L T z (k : ℕ)) :
    let c := L * ∫ u : ℝ, Vw L u ^ 2
    let G : ℕ → ℕ → ℂ := fun k l => ∑' ρ : Ztype, (ordZ ρ.1 : ℂ) *
        Vh L ((ρ.1 - 1 / 2) / cI - ((T + k * (2 * π / L) : ℝ) : ℂ)) * Vh L ((ρ.1 - 1 / 2) / cI - ((T + l * (2 * π / L) : ℝ) : ℂ))
    let B := (64 * Cφ ^ 2 * A₀ + 2 * A₀) * L * rexp (L / 2) * log (4 * T)
    |(∑ k ∈ range d, G k k).re / c - RHLinalg.rtrace F.Gt| ≤ B ∧
    |sqrt (RHLinalg.frobSq F.Gt) - sqrt ((∑ k ∈ range d, ∑ l ∈ range d, ‖G k l‖ ^ 2) / c ^ 2)| ≤ B := by
  subst hFd; intro c G B
  have hc_pos : 0 < c := mul_pos (by linarith) (by linarith [integral_Vw_sq_ge hL])
  let Z := (finite_nontrivialZeros T (2 * T)).toFinset
  let Zsub : Finset Ztype := Z.attach.map
    ⟨fun z : {x // x ∈ Z} => ⟨z.1, let hm := (Set.Finite.mem_toFinset _).mp z.2; ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩,
     fun _ _ h => Subtype.ext (congrArg (fun x : Ztype => x.1) h)⟩
  have hZsub : ∀ ρ : Ztype, ρ ∈ Zsub ↔ T < ρ.1.im ∧ ρ.1.im ≤ 2 * T := fun ρ => by
    simp only [Zsub, Finset.mem_map, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨w, hw, heq⟩ => by have hm := (Set.Finite.mem_toFinset _).mp hw; have : w = ρ.1 := congrArg Subtype.val heq; subst this; exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩,
      fun h => ⟨ρ.1, (Set.Finite.mem_toFinset _).mpr ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, h.1, h.2⟩, rfl⟩⟩
  let v : Ztype → EuclideanSpace ℂ (Fin F.d × Fin F.d) := fun ρ =>
    WithLp.toLp 2 fun p : Fin F.d × Fin F.d => (ordZ ρ.1 : ℂ) * uC L T ρ.1 (p.1 : ℕ) * uC L T ρ.1 (p.2 : ℕ)
  have hv_norm : ∀ ρ : Ztype, ‖v ρ‖ = (ordZ ρ.1 : ℝ) * ∑ k : Fin F.d, ‖uC L T ρ.1 (k : ℕ)‖ ^ 2 := fun ρ => by
    have hsq : ‖v ρ‖ ^ 2 = ((ordZ ρ.1 : ℝ) * ∑ k : Fin F.d, ‖uC L T ρ.1 (k : ℕ)‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [v, norm_mul, Complex.norm_natCast, mul_pow]
      rw [Fintype.sum_prod_type]; simp_rw [← mul_sum]; rw [← sum_mul, ← mul_sum]; ring
    nlinarith [norm_nonneg (v ρ), show 0 ≤ (ordZ ρ.1 : ℝ) * ∑ k : Fin F.d, ‖uC L T ρ.1 (k : ℕ)‖ ^ 2 by positivity]
  have htail_fin : ∀ S : Finset {ρ : Ztype // ρ ∉ Zsub}, ∑ ρ ∈ S, ‖v ρ.1‖ ≤ B := fun S => by
    let emb : {ρ : Ztype // ρ ∉ Zsub} ↪ Ztype := Function.Embedding.subtype _
    rw [show ∑ ρ ∈ S, ‖v ρ.1‖ = ∑ ρ ∈ S.map emb, (ordZ ρ.1 : ℝ) * ∑ k : Fin F.d, ‖uC L T ρ.1 (k : ℕ)‖ ^ 2 by
      rw [sum_map]; exact sum_congr rfl fun ρ _ => hv_norm ρ.1]
    exact off_window_finset_sum_le hA₀ hL hT hCφ hd hloc (S.map emb) fun ρ hρ => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hρ; exact mt (hZsub r.1).mpr r.2
  have hsn : Summable (fun ρ : {ρ : Ztype // ρ ∉ Zsub} => ‖v ρ.1‖) := summable_of_sum_le (fun _ => norm_nonneg _) htail_fin
  have htsn : ∑' ρ : {ρ : Ztype // ρ ∉ Zsub}, ‖v ρ.1‖ ≤ B := Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) htail_fin
  have hsout : Summable (fun ρ : {ρ : Ztype // ρ ∉ Zsub} => v ρ.1) := hsn.of_norm
  have hsv : Summable v := (summable_subtype_and_compl (s := (Zsub : Set Ztype))).mp ⟨(hasSum_fintype _).summable, hsout⟩
  let X := ∑' ρ : Ztype, v ρ; let Y := ∑ ρ ∈ Zsub, v ρ
  have hXY_eq : X - Y = ∑' ρ : {ρ : Ztype // ρ ∉ Zsub}, v ρ.1 := by
    have hsp := Summable.tsum_add_tsum_compl (f := v) (s := (Zsub : Set Ztype)) (hasSum_fintype _).summable hsout
    have hY' : ∑' ρ : (Zsub : Set Ztype), v ρ.1 = Y := by rw [tsum_fintype]; exact Finset.sum_coe_sort Zsub v
    rw [hY'] at hsp; exact (eq_sub_of_add_eq' hsp).symm
  have hXc : ∀ j k : Fin F.d, X (j, k) = G (j : ℕ) (k : ℕ) / (c : ℂ) := fun j k => by
    change (EuclideanSpace.proj (j, k) : EuclideanSpace ℂ (Fin F.d × Fin F.d) →L[ℂ] ℂ) X = _
    rw [(EuclideanSpace.proj (j, k)).map_tsum hsv]
    have hsq : ((sqrt c : ℝ) : ℂ) * ((sqrt c : ℝ) : ℂ) = (c : ℂ) := by rw [← Complex.ofReal_mul, mul_self_sqrt hc_pos.le]
    simp_rw [show ∀ ρ : Ztype, (EuclideanSpace.proj (j, k)) (v ρ) =
      ((ordZ ρ.1 : ℂ) * Vh L ((ρ.1 - 1 / 2) / cI - ((T + (j : ℕ) * (2 * π / L) : ℝ) : ℂ)) *
        Vh L ((ρ.1 - 1 / 2) / cI - ((T + (k : ℕ) * (2 * π / L) : ℝ) : ℂ))) / (c : ℂ) from fun ρ => by
      change (ordZ ρ.1 : ℂ) * uC L T ρ.1 (j : ℕ) * uC L T ρ.1 (k : ℕ) = _
      unfold uC; dsimp only [c] at hsq ⊢; rw [← hsq]; simp only [Int.cast_natCast]; ring, tsum_div_const]; rfl
  have hYc : ∀ j k : Fin F.d, Y (j, k) = (F.Gt j k : ℂ) := fun j k => by
    change (EuclideanSpace.proj (j, k) : EuclideanSpace ℂ (Fin F.d × Fin F.d) →L[ℂ] ℂ) (∑ ρ ∈ Zsub, v ρ) = _
    rw [map_sum, hGt j k]; change ∑ ρ ∈ Zsub, (ordZ ρ.1 : ℂ) * uC L T ρ.1 (j : ℕ) * uC L T ρ.1 (k : ℕ) = _; simp only [Zsub, sum_map]; exact sum_attach Z fun z => (ordZ z : ℂ) * uC L T z (j : ℕ) * uC L T z (k : ℕ)
  constructor
  · have htrG : (∑ k ∈ range F.d, G k k).re / c = ∑ k : Fin F.d, (X (k, k)).re := by
      rw [← Fin.sum_univ_eq_sum_range, Complex.re_sum, sum_div]; exact sum_congr rfl fun k _ => by rw [hXc k k, Complex.div_ofReal_re]
    have htrF : RHLinalg.rtrace F.Gt = ∑ k : Fin F.d, (Y (k, k)).re := by
      unfold RHLinalg.rtrace; simp only [Matrix.trace, Matrix.diag_apply]; exact sum_congr rfl fun k _ => by rw [hYc k k, ofReal_re]
    rw [htrG, htrF, ← sum_sub_distrib]
    have hsk : ∀ k : Fin F.d, Summable (fun ρ : {ρ : Ztype // ρ ∉ Zsub} => (ordZ ρ.1.1 : ℝ) * ‖uC L T ρ.1.1 (k : ℕ)‖ ^ 2) := fun k =>
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun ρ => by rw [hv_norm]; exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun r : Fin F.d => ‖uC L T ρ.1.1 (r : ℕ)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)) (Nat.cast_nonneg _)) hsn
    calc |∑ k : Fin F.d, ((X (k, k)).re - (Y (k, k)).re)|
        ≤ ∑ k : Fin F.d, ‖(X - Y) (k, k)‖ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by simpa [PiLp.sub_apply] using abs_re_le_norm ((X - Y) (k, k)))
      _ ≤ ∑ k : Fin F.d, ∑' ρ : {ρ : Ztype // ρ ∉ Zsub}, (ordZ ρ.1.1 : ℝ) * ‖uC L T ρ.1.1 (k : ℕ)‖ ^ 2 := sum_le_sum fun k _ => by
          have hp := (EuclideanSpace.proj (k, k)).map_tsum hsout; rw [← hXY_eq] at hp
          change ‖(EuclideanSpace.proj (k, k)) (X - Y)‖ ≤ _; rw [hp]
          refine (norm_tsum_le_tsum_norm ((hsk k).congr fun ρ => by change _ = ‖(ordZ ρ.1.1 : ℂ) * uC L T ρ.1.1 (k : ℕ) * uC L T ρ.1.1 (k : ℕ)‖; simp only [norm_mul, Complex.norm_natCast, sq]; ring)).trans_eq ?_
          congr 1; ext ρ; change ‖(ordZ ρ.1.1 : ℂ) * uC L T ρ.1.1 (k : ℕ) * uC L T ρ.1.1 (k : ℕ)‖ = _; simp only [norm_mul, Complex.norm_natCast, sq]; ring
      _ = ∑' ρ : {ρ : Ztype // ρ ∉ Zsub}, ‖v ρ.1‖ := by rw [← Summable.tsum_finsetSum fun k _ => hsk k]; congr 1; ext ρ; rw [← mul_sum, hv_norm]
      _ ≤ B := htsn
  · have hXn : ‖X‖ = sqrt ((∑ k ∈ range F.d, ∑ l ∈ range F.d, ‖G k l‖ ^ 2) / c ^ 2) := by
      rw [← sqrt_sq (norm_nonneg X)]; congr 1; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [hXc, norm_div, norm_real, norm_eq_abs, abs_of_pos hc_pos, div_pow, ← sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ l : Fin F.d, ‖G k (l : ℕ)‖ ^ 2)]
      congr 1; exact sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (fun l : ℕ => ‖G k l‖ ^ 2) F.d
    have hYn : ‖Y‖ = sqrt (RHLinalg.frobSq F.Gt) := by
      rw [← sqrt_sq (norm_nonneg Y)]; congr 1; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ZetaS.KHelp.frobSq_eq_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hYc j k, norm_real, norm_eq_abs, sq_abs]
    rw [← hYn, ← hXn, abs_sub_comm]; exact (abs_norm_sub_norm_le X Y).trans (by rw [hXY_eq]; exact (norm_tsum_le_tsum_norm hsn).trans htsn)

abbrev L0 (lam T : ℝ) : ℝ := lam * log (T / (2 * π))
abbrev M0 (T : ℝ) : ℝ := T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
abbrev d0 (lam T : ℝ) : ℕ := ⌊L0 lam T * T / (2 * π)⌋₊
abbrev c0 (lam T : ℝ) : ℝ := L0 lam T * ∫ u : ℝ, Vw (L0 lam T) u ^ 2
noncomputable abbrev G0 (lam T : ℝ) (k l : ℕ) : ℂ := ∑' ρ : Ztype, (ordZ ρ.1 : ℂ) *
  Vh (L0 lam T) ((ρ.1 - 1 / 2) / cI - ((T + k * (2 * π / L0 lam T) : ℝ) : ℂ)) *
  Vh (L0 lam T) ((ρ.1 - 1 / 2) / cI - ((T + l * (2 * π / L0 lam T) : ℝ) : ℂ))

lemma err_isLittleO_sqrtM {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (fun T => L0 lam T * rexp (L0 lam T / 2) * log (4 * T)) =o[atTop] fun T => sqrt (M0 T) := by
  set δ : ℝ := (1 - lam) / 6; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_ev : ∀ᶠ T : ℝ in atTop, log T ≤ (1 / 2) * T ^ δ := by
    filter_upwards [(isLittleO_log_rpow_atTop hδ).def (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop (1 : ℝ)] with T hT hT1
    rwa [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hT1), abs_of_nonneg (rpow_nonneg (by linarith) δ)] at hT
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hlog_ev, (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * log 4),
    (tendsto_log_atTop.comp (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * π by positivity))).eventually_ge_atTop (2 * π + 1),
    eventually_ge_atTop (2 * π + 1), (tendsto_order.mp (tendsto_rpow_neg_atTop hδ)).2 c hc] with T hlogT hTδ hlog2pi hT2pi hTneg
  dsimp only [Function.comp_apply, id_eq] at hlog2pi
  have hTpos : 0 < T := by linarith [pi_pos]
  have hL_le : L0 lam T ≤ T ^ δ := by
    have hdiv : log (T / (2 * π)) ≤ log T := log_le_log (by positivity) (div_le_self hTpos.le (by linarith [pi_gt_three]))
    have h1 : L0 lam T ≤ 1 * log T := mul_le_mul hlam1.le hdiv (by linarith [pi_pos]) zero_le_one
    linarith [rpow_nonneg hTpos.le δ]
  have hexp_le : rexp (L0 lam T / 2) ≤ T ^ (lam / 2) := by
    rw [show rexp (L0 lam T / 2) = (T / (2 * π)) ^ (lam / 2) by rw [rpow_def_of_pos (by positivity : 0 < T / (2 * π))]; congr 1; dsimp [L0]; ring]
    exact rpow_le_rpow (by positivity) (div_le_self hTpos.le (by linarith [pi_gt_three])) (by positivity)
  have hM_ge : T ≤ M0 T := by
    dsimp [M0]
    have h1 := mul_le_mul_of_nonneg_left (show 2 * π ≤ log (T / (2 * π)) + 2 * log 2 - 1 by linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]) (show 0 ≤ T / (2 * π) by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  have hlog4_le : log (4 * T) ≤ T ^ δ := by rw [log_mul (by norm_num) hTpos.ne']; linarith
  have hlog4_nn : 0 ≤ log (4 * T) := log_nonneg (by linarith [pi_pos])
  have hL_nn : 0 ≤ L0 lam T := mul_nonneg hlam0.le (by linarith [pi_pos])
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (sqrt_nonneg _)]
  calc L0 lam T * rexp (L0 lam T / 2) * log (4 * T)
      ≤ T ^ δ * T ^ (lam / 2) * T ^ δ := mul_le_mul (mul_le_mul hL_le hexp_le (exp_pos _).le (rpow_nonneg hTpos.le δ)) hlog4_le hlog4_nn (by positivity)
    _ = T ^ (-δ) * T ^ ((1 : ℝ) / 2) := by rw [mul_right_comm, ← rpow_add hTpos, ← rpow_add hTpos, ← rpow_add hTpos]; congr 1; dsimp [δ]; ring
    _ ≤ c * sqrt (M0 T) := mul_le_mul hTneg.le (by rw [← sqrt_eq_rpow]; exact sqrt_le_sqrt hM_ge) (rpow_nonneg hTpos.le _) hc.le

lemma build_FrameFamily
    (hH1 : (∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |(N rZ T (2 * T) : ℝ) - M0 T| ≤ C * log T) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A * log (|t| + 3))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH2_tr : (fun T => (∑ k ∈ range (d0 lam T), G0 lam T k k).re / c0 lam T - M0 T) =o[atTop] M0)
    (hH2_fr : (fun T => (∑ k ∈ range (d0 lam T), ∑ l ∈ range (d0 lam T), ‖G0 lam T k l‖ ^ 2) / c0 lam T ^ 2 - ZetaS.Rlam lam psiMT * M0 T) =o[atTop] M0) :
    ∃ Fm : ZetaS.FrameFamily (fun T => (N rZ T (2 * T) : ℝ)) (ZetaS.Rlam lam psiMT) OMA.ZetaPacking.K,
      ∀ᶠ T in atTop, (Fm.F T).NdW = Nd rZ T (2 * T) := by
  obtain ⟨⟨CN, T₀, hN_err⟩, ⟨A₀, hA₀, hloc⟩⟩ := hH1
  obtain ⟨Cφ, hCφ0, hCφ_all⟩ := exists_Vw_deriv2_bound
  let Nfn : ℝ → ℝ := fun T => (N rZ T (2 * T) : ℝ)
  have hlog2pi_top : Tendsto (fun T : ℝ => log (T / (2 * π))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * π by positivity))
  have hL_top : Tendsto (L0 lam) atTop atTop := hlog2pi_top.const_mul_atTop hlam0
  have hT_le_M : ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ T ≤ M0 T := by
    filter_upwards [hlog2pi_top.eventually_ge_atTop (2 * π + 1), eventually_ge_atTop (0 : ℝ)] with T hlog hT0
    refine ⟨hT0, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (show 2 * π ≤ log (T / (2 * π)) + 2 * log 2 - 1 by linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]) (show 0 ≤ T / (2 * π) by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  have hM_top : Tendsto M0 atTop atTop := tendsto_atTop_mono' atTop (hT_le_M.mono fun _ h => h.2) tendsto_id
  have hNM_o_M : (fun T => Nfn T - M0 T) =o[atTop] M0 := by
    have h1 : (fun T : ℝ => log T) =o[atTop] (fun T : ℝ => T) := by simpa using isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have h2 : (fun T : ℝ => T) =O[atTop] M0 := Asymptotics.IsBigO.of_bound 1 (hT_le_M.mono fun T h => by
      rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _))
    exact ((Asymptotics.IsBigO.of_bound (max CN 0) (by
      filter_upwards [eventually_ge_atTop (max T₀ 2)] with T hT
      have hlog0 : 0 ≤ log T := log_nonneg (by linarith [le_max_right T₀ 2, hT])
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hlog0]
      exact (hN_err T ((le_max_left _ _).trans hT)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0))).trans_isLittleO h1).trans_isBigO h2
  have hM_half : ∀ᶠ T in atTop, 1 ≤ M0 T ∧ M0 T / 2 ≤ Nfn T := by
    filter_upwards [hNM_o_M.def (show (0 : ℝ) < 1 / 2 by norm_num), hM_top.eventually_ge_atTop 1] with T h1 hM1
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (show 0 ≤ M0 T by linarith)] at h1
    exact ⟨hM1, by linarith [(abs_le.mp h1).1]⟩
  have hM_O_N : M0 =O[atTop] Nfn := Asymptotics.IsBigO.of_bound 2 (hM_half.mono fun T h => by
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  have hN_top : Tendsto Nfn atTop atTop := tendsto_atTop_mono' atTop (hM_half.mono fun _ h => h.2) (hM_top.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  let dummyF : ZetaS.ZeroFrame :=
    { d := 0, n := 0, m := Fin.elim0, one_le_m := fun i => Fin.elim0 i, x := Fin.elim0, x_mono := fun i => Fin.elim0 i,
      U := 0, k := fun _ => 1, k_zero := rfl, k_even := fun _ => rfl,
      k_posDef := fun _ _ => Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun _ _ => by simp [ZetaS.kerMat]) fun v => by
        simp only [star_trivial, dotProduct, Matrix.mulVec, ZetaS.kerMat, Matrix.of_apply, one_mul]; rw [← sum_mul, ← sq]; exact sq_nonneg _,
      Etr := 0, Etr_psd := Matrix.PosSemidef.zero, gram_eq := by ext i; exact Fin.elim0 i,
      Qoff := 0, Qoff_herm := Matrix.PosSemidef.zero.isHermitian, p := 0,
      nplus_off := by rw [RHLinalg.posIndex_eq_rank_of_posSemidef Matrix.PosSemidef.zero, Matrix.rank_zero],
      Noff := 0, Noff_ge := le_rfl, Λ := 0, Λ_nonneg := le_rfl, x_span := fun i => Fin.elim0 i }
  let Ffn : ℝ → ZetaS.ZeroFrame := fun T => if h : 8 ≤ L0 lam T ∧ 10 < T then (build_ZeroFrame h.1 h.2 (d0 lam T)).choose else dummyF
  have hFsp : ∀ T, 8 ≤ L0 lam T → 10 < T →
      (Ffn T).d = d0 lam T ∧ (Ffn T).k = kWin (L0 lam T) ∧ (Ffn T).Λ = L0 lam T * T / (2 * π) ∧
      (Ffn T).Nw = N rZ T (2 * T) ∧ (Ffn T).NdW = Nd rZ T (2 * T) ∧
      (∀ (j k : Fin (Ffn T).d), ((Ffn T).Gt j k : ℂ) = ∑ z ∈ (finite_nontrivialZeros T (2 * T)).toFinset, (ordZ z : ℂ) * uC (L0 lam T) T z (j : ℕ) * uC (L0 lam T) T z (k : ℕ)) ∧
      (∑ i, ((Ffn T).m i : ℝ) * (Ffn T).delta i =
        ∑ z ∈ ((finite_nontrivialZeros T (2 * T)).toFinset.filter fun z => z.re = 1 / 2), (ordZ z : ℝ) * ∑' k : offGrid (d0 lam T), uR (L0 lam T) T z.im k.1 ^ 2) :=
    fun T hL hT => by rw [show Ffn T = (build_ZeroFrame hL hT (d0 lam T)).choose from dif_pos ⟨hL, hT⟩]; exact (build_ZeroFrame hL hT (d0 lam T)).choose_spec
  let E : ℝ → ℝ := fun T => L0 lam T * rexp (L0 lam T / 2) * log (4 * T)
  have hE_o_sq : E =o[atTop] fun T => sqrt (M0 T) := err_isLittleO_sqrtM hlam0 hlam1
  have hE_o_M : E =o[atTop] M0 := hE_o_sq.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (hM_top.eventually_ge_atTop 1 |>.mono fun T hM1 => by
    rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (by linarith)]; exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))
  have hE2_o_M : (fun T => E T ^ 2) =o[atTop] M0 := (hE_o_sq.mul hE_o_sq).congr' (Eventually.of_forall fun _ => by ring) (hM_top.eventually_ge_atTop 0 |>.mono fun _ => mul_self_sqrt)
  have hd_bd : ∀ T, 8 ≤ L0 lam T → 10 < T → (d0 lam T : ℝ) * (2 * π / L0 lam T) ≤ T ∧ T - 1 ≤ (d0 lam T : ℝ) * (2 * π / L0 lam T) := fun T hL hT => by
    have hLp : 0 < L0 lam T := by linarith
    have hstep : 2 * π / L0 lam T ≤ 1 := (div_le_one hLp).mpr (by linarith [pi_lt_four])
    have hfl : (d0 lam T : ℝ) ≤ L0 lam T * T / (2 * π) := Nat.floor_le (by positivity)
    have hlt : L0 lam T * T / (2 * π) < (d0 lam T : ℝ) + 1 := Nat.lt_floor_add_one _
    have hid : (L0 lam T * T / (2 * π)) * (2 * π / L0 lam T) = T := by have h := hLp.ne'; generalize L0 lam T = a at h ⊢; field_simp [h, pi_ne_zero]
    have h2 := mul_lt_mul_of_pos_right hlt (show 0 < 2 * π / L0 lam T by positivity); rw [hid] at h2; exact ⟨(mul_le_mul_of_nonneg_right hfl (by positivity)).trans_eq hid, by linarith⟩
  let Kt := 64 * Cφ ^ 2 * A₀ + 2 * A₀
  have htr_o : (fun T => RHLinalg.rtrace (Ffn T).Gt - Nfn T) =o[atTop] Nfn := by
    have htd : (fun T => RHLinalg.rtrace (Ffn T).Gt - (∑ k ∈ range (d0 lam T), G0 lam T k k).re / c0 lam T) =o[atTop] M0 :=
      (Asymptotics.IsBigO.of_bound Kt (by
        filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT
        have hsp := hFsp T hL hT
        have hp := (tail_perturb hA₀ hL hT (hCφ_all (L0 lam T) hL) (hd_bd T hL hT).1 hloc (Ffn T) hsp.1 hsp.2.2.2.2.2.1).1
        rw [norm_eq_abs, norm_eq_abs, abs_sub_comm, abs_of_nonneg (show 0 ≤ E T by dsimp [E]; have := log_nonneg (show 1 ≤ 4 * T by linarith); positivity)]
        refine hp.trans_eq ?_; dsimp only [Kt, E]; ring)).trans_isLittleO hE_o_M
    exact (((htd.add hH2_tr).sub hNM_o_M).congr (fun _ => by ring) (fun _ => rfl)).trans_isBigO hM_O_N
  have hfr_o : (fun T => RHLinalg.frobSq (Ffn T).Gt - ZetaS.Rlam lam psiMT * Nfn T) =o[atTop] Nfn := by
    let gsq : ℝ → ℝ := fun T => (∑ k ∈ range (d0 lam T), ∑ l ∈ range (d0 lam T), ‖G0 lam T k l‖ ^ 2) / c0 lam T ^ 2
    have hgsq_O : gsq =O[atTop] M0 := by
      rw [show gsq = fun T => (gsq T - ZetaS.Rlam lam psiMT * M0 T) + ZetaS.Rlam lam psiMT * M0 T by ext; ring]
      exact hH2_fr.isBigO.add ((Asymptotics.isBigO_refl M0 atTop).const_mul_left _)
    have hsq_O : (fun T => sqrt (gsq T)) =O[atTop] fun T => sqrt (M0 T) := by
      obtain ⟨C1, hC1⟩ := hgsq_O.bound
      refine Asymptotics.IsBigO.of_bound (sqrt (max C1 0)) ?_
      filter_upwards [hC1, hM_top.eventually_ge_atTop 0] with T hT hM0
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sqrt_nonneg _), ← sqrt_mul (le_max_right _ _)]
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hM0] at hT
      exact sqrt_le_sqrt ((le_abs_self _).trans (hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)))
    have hdom : (fun T => Kt * E T * (2 * sqrt (gsq T) + Kt * E T)) =o[atTop] M0 := by
      have h1 : (fun T => 2 * Kt * (E T * sqrt (gsq T))) =o[atTop] M0 :=
        ((hE_o_sq.mul_isBigO hsq_O).const_mul_left (2 * Kt)).congr' (Eventually.of_forall fun _ => by ring) (hM_top.eventually_ge_atTop 0 |>.mono fun _ => mul_self_sqrt)
      exact (h1.add (hE2_o_M.const_mul_left (Kt ^ 2))).congr (fun _ => by ring) (fun _ => rfl)
    have hfd : (fun T => RHLinalg.frobSq (Ffn T).Gt - gsq T) =o[atTop] M0 :=
      (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT
        have hsp := hFsp T hL hT
        have hp := (tail_perturb hA₀ hL hT (hCφ_all (L0 lam T) hL) (hd_bd T hL hT).1 hloc (Ffn T) hsp.1 hsp.2.2.2.2.2.1).2
        have hE0 : 0 ≤ E T := by dsimp [E]; have := log_nonneg (show 1 ≤ 4 * T by linarith); positivity
        have habs : |sqrt (RHLinalg.frobSq (Ffn T).Gt) - sqrt (gsq T)| ≤ Kt * E T := by refine hp.trans_eq ?_; dsimp only [Kt, E]; ring
        have hF0 : 0 ≤ RHLinalg.frobSq (Ffn T).Gt := by rw [ZetaS.KHelp.frobSq_eq_sum]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
        have hg0 : 0 ≤ gsq T := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (show 0 ≤ Kt * E T * (2 * sqrt (gsq T) + Kt * E T) by positivity),
          show RHLinalg.frobSq (Ffn T).Gt - gsq T = (sqrt (RHLinalg.frobSq (Ffn T).Gt) - sqrt (gsq T)) * (sqrt (RHLinalg.frobSq (Ffn T).Gt) + sqrt (gsq T)) by nlinarith [sq_sqrt hF0, sq_sqrt hg0],
          abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
        exact mul_le_mul habs (by linarith [(abs_le.mp habs).2]) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity))).trans_isLittleO hdom
    exact (((hfd.add hH2_fr).sub (hNM_o_M.const_mul_left (ZetaS.Rlam lam psiMT))).congr (fun _ => by ring) (fun _ => rfl)).trans_isBigO hM_O_N
  have hdef_o : (fun T => ∑ i, ((Ffn T).m i : ℝ) * (Ffn T).delta i) =o[atTop] Nfn :=
    ((Asymptotics.IsBigO.of_bound (3 * A₀ + 64 * Cφ ^ 2 * A₀) (by
      filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT
      rw [(hFsp T hL hT).2.2.2.2.2.2]
      let Zon := (finite_nontrivialZeros T (2 * T)).toFinset.filter fun z => z.re = 1 / 2
      let Zs : Finset Ztype := Zon.attach.map
        ⟨fun z : {x // x ∈ Zon} => ⟨z.1, let hm := (Set.Finite.mem_toFinset _).mp (mem_filter.mp z.2).1; ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩,
         fun _ _ h => Subtype.ext (congrArg (fun x : Ztype => x.1) h)⟩
      rw [show ∑ z ∈ Zon, (ordZ z : ℝ) * ∑' k : offGrid (d0 lam T), uR (L0 lam T) T z.im k.1 ^ 2 =
        ∑ z ∈ Zs, (ordZ z.1 : ℝ) * ∑' k : offGrid (d0 lam T), uR (L0 lam T) T z.1.im k.1 ^ 2 by simp only [Zs, sum_map]; exact (sum_attach Zon _).symm]
      have hbd := onLine_defect_sum_le hA₀ hL hT (hCφ_all (L0 lam T) hL) (hd_bd T hL hT).2 hloc Zs fun z hz => by
        simp only [Zs, Finset.mem_map, mem_attach, true_and, Subtype.exists] at hz; obtain ⟨w, hw, heq⟩ := hz
        have hm := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hw).1; have : w = z.1 := congrArg Subtype.val heq; subst this; exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩
      have hlog0 : 0 ≤ log (4 * T) := log_nonneg (by linarith)
      have hE0 : 0 ≤ E T := by dsimp [E]; positivity
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)), abs_of_nonneg hE0]
      have : 1 ≤ L0 lam T * rexp (L0 lam T / 2) := by nlinarith [one_le_exp (show 0 ≤ L0 lam T / 2 by linarith)]
      have hfinal : (3 * A₀ + 64 * Cφ ^ 2 * A₀ * L0 lam T * rexp (L0 lam T / 2)) * log (4 * T) ≤ (3 * A₀ + 64 * Cφ ^ 2 * A₀) * E T := by
        dsimp [E]; rw [show (3 * A₀ + 64 * Cφ ^ 2 * A₀) * (L0 lam T * rexp (L0 lam T / 2) * log (4 * T)) = (3 * A₀ * (L0 lam T * rexp (L0 lam T / 2)) + 64 * Cφ ^ 2 * A₀ * L0 lam T * rexp (L0 lam T / 2)) * log (4 * T) by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hlog0
      exact hbd.trans hfinal)).trans_isLittleO hE_o_M).trans_isBigO hM_O_N
  refine ⟨{
    F := Ffn, N_nonneg := Eventually.of_forall (fun _ => Nat.cast_nonneg _), N_tendsto := hN_top,
    trace := htr_o, frob := hfr_o,
    window := (Asymptotics.isLittleO_zero Nfn atTop).congr'
      (by filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT; rw [(hFsp T hL hT).2.2.2.1]; ring)
      (Eventually.of_forall fun _ => rfl),
    span := ⟨fun T => M0 T - Nfn T, ((hNM_o_M.trans_isBigO hM_O_N).neg_left).congr (fun _ => by ring) (fun _ => rfl), by
      filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ), hlog2pi_top.eventually_ge_atTop (1 / (1 - lam))] with T hL hT hlog
      rw [(hFsp T hL hT).2.2.1]
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 - lam by linarith); rw [mul_one_div_cancel (by linarith)] at h1
      have h2 := mul_le_mul_of_nonneg_left (show L0 lam T ≤ log (T / (2 * π)) + 2 * log 2 - 1 by linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]) (show 0 ≤ T / (2 * π) by positivity)
      linarith [show T / (2 * π) * L0 lam T = L0 lam T * T / (2 * π) by ring]⟩,
    defect := hdef_o,
    kernel := ⟨fun T => 16 / L0 lam T, tendsto_const_nhds.div_atTop hL_top, by
      filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT t
      rw [(hFsp T hL hT).2.1]; exact kWin_close hL t⟩ }, ?_⟩
  filter_upwards [hL_top.eventually_ge_atTop 8, eventually_gt_atTop (10 : ℝ)] with T hL hT; exact (hFsp T hL hT).2.2.2.2.1

end OMA_R2H3
end
end

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2.H3 := by
  intro hH1 hH2; classical
  obtain ⟨b, hb, M₀, hpack⟩ := OMA.ZetaPacking.packing
  have hp : ZetaS.FinalD.TriplePacking OMA.ZetaPacking.K b M₀ := fun Y a hM hY =>
    let ⟨n, x, hmem, hinj, _, hsum⟩ := hpack Y a hM hY; ⟨n, x, hmem, hinj, hsum⟩
  have hRMT := OMA_R2H3.RMT_bounds
  have htend := ZetaS.tendsto_Rlam_one OMA_R2H3.psiMT (by linarith [OMA_R2H3.integral_cos_psiMT_ge] : (0 : ℝ) < _).ne'
  rw [OMA_R2H3.Rpsi_psiMT_eq] at htend
  set C := ZetaZeros.montgomeryTaylorConst⁻¹
  have hC1 : 1 < C := hRMT.1; have hC2 : C < 3 / 2 := hRMT.2
  let δ := min (3 / 2 - C) (b * (2 - C) / (4 * (1 / 2 + b)))
  obtain ⟨lam, hdist, hlam0, hlam1⟩ := ((Metric.tendsto_nhds.mp htend δ (lt_min (by linarith) (div_pos (mul_pos hb (by linarith)) (by positivity)))).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  rw [Real.dist_eq] at hdist
  have hR1 : -δ < ZetaS.Rlam lam OMA_R2H3.psiMT - C := (abs_lt.mp hdist).1
  have hR2 : ZetaS.Rlam lam OMA_R2H3.psiMT - C < δ := (abs_lt.mp hdist).2
  have hd1 : δ ≤ 3 / 2 - C := min_le_left _ _
  have hd2 : (1 / 2 + b) * δ ≤ b * (2 - C) / 4 := by
    have hp0 : (0 : ℝ) < 1 / 2 + b := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp0.le).trans_eq (by field_simp [hp0.ne'])
  obtain ⟨Fm, hNdW⟩ := OMA_R2H3.build_FrameFamily hH1 hlam0 hlam1 (hH2 lam hlam0 hlam1).1 (hH2 lam hlam0 hlam1).2
  let ε := b * (2 - C) / 4
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (mul_pos hb (by linarith)) (by norm_num)
  have hmain := ZetaS.FinalD.frame_distinct Fm (by linarith) (by linarith) hb hp hε
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hmain.and hNdW |>.mono fun T ⟨hT, hNd⟩ => by
    rw [hNd] at hT
    exact (mul_le_mul_of_nonneg_right (show (3 - C) / 2 + ε ≤ (3 - ZetaS.Rlam lam OMA_R2H3.psiMT) / 2 + b * (2 - ZetaS.Rlam lam OMA_R2H3.psiMT) - ε by
      dsimp [ε]; nlinarith) (Nat.cast_nonneg _)).trans hT)
  refine ⟨(3 - C) / 2 + ε, by linarith, fun T => if T < T₁ then (3 - C) / 2 + ε else 0,
    Asymptotics.isLittleO_iff.mpr fun η hη => (Filter.eventually_ge_atTop T₁).mono fun T hT => by rw [if_neg (not_lt.mpr hT)]; simp [hη.le],
    fun T _ => by
      dsimp only; split_ifs with h
      · simp [Nat.cast_nonneg]
      · rw [sub_zero]; exact hT₁ T (not_lt.mp h)⟩

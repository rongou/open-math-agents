import OMAReductions.R_mo_350311_R1
import Mathlib

/-!
# Proof of step H1 of reduction R1 for mo-350311 (Scheme-theoretic Salmon Conjecture)

Proves the Allman / Landsberg-Manivel structural theorem for the defining ideal
`salmonIdeal` of the fourth secant variety `sigma_4(P^3 x P^3 x P^3)` of 4-state DNA
phylogenetic tensors:

1. Homogeneity: scaling any rank-`<= 4` tensor by `t : C` preserves `IsRankLeFour`,
   so evaluating a polynomial in `salmonIdeal` on `t • T` yields a univariate complex
   polynomial vanishing on all of `C`; hence every homogeneous component belongs to
   `salmonIdeal`.
2. Minimal equation degree `>= 5`: every tensor supported on at most `4` entries has
   rank at most `4`. Restricting a degree-`<= 4` polynomial `P in salmonIdeal` to the
   support `S` (`|S| <= 4`) of any monomial `m` in `P.support` yields a polynomial in
   `MvPolynomial S C` vanishing identically on `S -> C`, hence `0`, forcing `P.coeff m = 0`.
-/

namespace OMA.P_mo_350311_R1_H1

open OMA.S_mo_350311
open scoped BigOperators

private lemma isRankLeFour_smul {T : TensorIdx → ℂ} (hT : IsRankLeFour T) (t : ℂ) :
    IsRankLeFour (fun idx => t * T idx) := by
  rcases hT with ⟨a, b, c, h⟩
  refine ⟨fun r i => t * a r i, b, c, fun idx => ?_⟩
  dsimp only
  rw [h idx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma eval_smul_eq_sum_homogeneousComponent
    (P : MvPolynomial TensorIdx ℂ) (T : TensorIdx → ℂ) (t : ℂ) :
    MvPolynomial.eval (fun idx => t * T idx) P =
      ∑ d ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.eval T (MvPolynomial.homogeneousComponent d P) * t ^ d := by
  have hP := MvPolynomial.sum_homogeneousComponent P
  conv_lhs => rw [← hP]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hhom : (MvPolynomial.homogeneousComponent d P).IsHomogeneous d :=
    MvPolynomial.homogeneousComponent_isHomogeneous d P
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : ∑ i : TensorIdx, m i = d := by
    have h1 := hhom (MvPolynomial.mem_support_iff.mp hm)
    have h2 : ∑ i ∈ m.support, m i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    rw [← h2]
    exact (Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmdeg]
  ring

private lemma homogeneousComponent_mem_salmonIdeal
    (P : MvPolynomial TensorIdx ℂ) (hP : P ∈ salmonIdeal) (d : ℕ) :
    MvPolynomial.homogeneousComponent d P ∈ salmonIdeal := by
  intro T hT
  by_cases hd : d < P.totalDegree + 1
  · let q : Polynomial ℂ :=
      ∑ k ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval T (MvPolynomial.homogeneousComponent k P)) *
          Polynomial.X ^ k
    have hq_eval : ∀ t : ℂ, q.eval t = 0 := by
      intro t
      have h1 : q.eval t =
          ∑ k ∈ Finset.range (P.totalDegree + 1),
            MvPolynomial.eval T (MvPolynomial.homogeneousComponent k P) * t ^ k := by
        simp [q, Polynomial.eval_finsetSum]
      rw [h1, ← eval_smul_eq_sum_homogeneousComponent P T t]
      exact hP (fun idx => t * T idx) (isRankLeFour_smul hT t)
    have hq_zero : q = 0 := Polynomial.funext fun t => by simp [hq_eval t]
    have hcoeff : q.coeff d = 0 := by simp [hq_zero]
    have hcoeff_eq :
        q.coeff d = MvPolynomial.eval T (MvPolynomial.homogeneousComponent d P) := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro k _ hk
        exact if_neg hk.symm
      · intro hnot
        exact absurd (Finset.mem_range.mpr hd) hnot
    exact hcoeff_eq ▸ hcoeff
  · have hzero : MvPolynomial.homogeneousComponent d P = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero d P (by omega)
    simp [hzero]

private lemma isRankLeFour_of_support_card_le_four
    (S : Finset TensorIdx) (hS : S.card ≤ 4) (T : TensorIdx → ℂ)
    (hsupp : ∀ idx, idx ∉ S → T idx = 0) :
    IsRankLeFour T := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let slot : Fin 4 → Option TensorIdx := fun r =>
    if h : r.val < S.card then some (e.symm ⟨r.val, h⟩).val else none
  let a : Fin 4 → Fin 4 → ℂ := fun r i =>
    match slot r with
    | some idx => if i = idx.1 then T idx else 0
    | none => 0
  let b : Fin 4 → Fin 4 → ℂ := fun r j =>
    match slot r with
    | some idx => if j = idx.2.1 then 1 else 0
    | none => 0
  let c : Fin 4 → Fin 4 → ℂ := fun r k =>
    match slot r with
    | some idx => if k = idx.2.2 then 1 else 0
    | none => 0
  have hterm : ∀ (r : Fin 4) (idx : TensorIdx),
      a r idx.1 * b r idx.2.1 * c r idx.2.2 =
        if slot r = some idx then T idx else 0 := by
    intro r idx
    dsimp only [a, b, c]
    cases hsr : slot r with
    | none => simp
    | some idx' =>
      by_cases heq : idx = idx'
      · subst heq
        simp
      · have hne : ¬ (idx.1 = idx'.1 ∧ idx.2.1 = idx'.2.1 ∧ idx.2.2 = idx'.2.2) := by
          intro h
          apply heq
          rcases idx with ⟨i1, j1, k1⟩
          rcases idx' with ⟨i2, j2, k2⟩
          simp only [Prod.mk.injEq] at h ⊢
          exact h
        by_cases h1 : idx.1 = idx'.1
        · by_cases h2 : idx.2.1 = idx'.2.1
          · have h3 : idx.2.2 ≠ idx'.2.2 := fun h3 => hne ⟨h1, h2, h3⟩
            simp [h1, h2, h3, Ne.symm heq]
          · simp [h1, h2, Ne.symm heq]
        · simp [h1, Ne.symm heq]
  refine ⟨a, b, c, fun idx => ?_⟩
  simp_rw [hterm]
  by_cases hmem : idx ∈ S
  · let k : Fin S.card := e ⟨idx, hmem⟩
    let r₀ : Fin 4 := ⟨k.val, lt_of_lt_of_le k.isLt hS⟩
    have hr₀ : slot r₀ = some idx := by
      simp [slot, r₀, k]
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r _ hrne
      apply if_neg
      intro hsr
      dsimp only [slot] at hsr
      split_ifs at hsr with hrlt
      · injection hsr with hval
        have hsub : e.symm ⟨r.val, hrlt⟩ = ⟨idx, hmem⟩ := Subtype.ext hval
        have hfin : (⟨r.val, hrlt⟩ : Fin S.card) = k := by
          calc (⟨r.val, hrlt⟩ : Fin S.card) = e (e.symm ⟨r.val, hrlt⟩) := (e.apply_symm_apply _).symm
            _ = e ⟨idx, hmem⟩ := by rw [hsub]
            _ = k := rfl
        apply hrne
        exact Fin.ext (congrArg (fun x : Fin S.card => x.val) hfin)
    · intro hnot
      exact absurd (Finset.mem_univ r₀) hnot
  · rw [hsupp idx hmem]
    symm
    apply Finset.sum_eq_zero
    intro r _
    apply if_neg
    intro hsr
    dsimp only [slot] at hsr
    split_ifs at hsr with hrlt
    injection hsr with hval
    exact hmem (hval ▸ (e.symm ⟨r.val, hrlt⟩).property)

private lemma mvPolynomial_eq_zero_of_eval_fin :
    ∀ (n : ℕ) (Q : MvPolynomial (Fin n) ℂ),
      (∀ x : Fin n → ℂ, MvPolynomial.eval x Q = 0) → Q = 0
  | 0, Q, hQ => by
    have h0 : MvPolynomial.eval (Fin.elim0 : Fin 0 → ℂ) Q = 0 := hQ Fin.elim0
    have hconst : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      ext m
      have hm : m = 0 := by
        ext i
        exact Fin.elim0 i
      subst hm
      simp [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        exfalso
        apply hk
        ext i
        exact Fin.elim0 i
      · intro hnot
        have : MvPolynomial.coeff 0 Q = 0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [this]
    rw [hconst, h0, map_zero]
  | n + 1, Q, hQ => by
    let e := MvPolynomial.finSuccEquiv ℂ n
    have heQ : e Q = 0 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      apply mvPolynomial_eq_zero_of_eval_fin n
      intro y
      let p : Polynomial ℂ := (e Q).map (MvPolynomial.eval y)
      have hp_eval : ∀ t : ℂ, p.eval t = 0 := by
        intro t
        have h1 : p.eval t = MvPolynomial.eval (Fin.cons t y) Q := by
          simpa [p, e] using (MvPolynomial.eval_eq_eval_mv_eval' y t Q).symm
        rw [h1]
        exact hQ (Fin.cons t y)
      have hp_zero : p = 0 := Polynomial.funext fun t => by simp [hp_eval t]
      have hc : p.coeff k = 0 := by simp [hp_zero]
      simpa [p, Polynomial.coeff_map] using hc
    exact e.injective (by simpa using heQ)

private lemma mvPolynomial_eq_zero_of_eval_fintype {σ : Type*} [Fintype σ]
    (Q : MvPolynomial σ ℂ) (hQ : ∀ x : σ → ℂ, MvPolynomial.eval x Q = 0) : Q = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let R : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename e Q
  have hR : R = 0 := by
    apply mvPolynomial_eq_zero_of_eval_fin (Fintype.card σ) R
    intro y
    rw [MvPolynomial.eval_rename]
    exact hQ (y ∘ e)
  exact MvPolynomial.rename_injective e e.injective (by simpa [R] using hR)

private lemma eq_zero_of_isHomogeneous_le_four
    (P : MvPolynomial TensorIdx ℂ) (hP : P ∈ salmonIdeal)
    (d : ℕ) (hd : d ≤ 4) (hhom : P.IsHomogeneous d) : P = 0 := by
  classical
  by_contra hne
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  rcases hsupp with ⟨m, hm⟩
  have hdeg : ∑ idx ∈ m.support, m idx = d := by
    have h1 := hhom (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  let S : Finset TensorIdx := m.support
  have hdegS : ∑ idx ∈ S, m idx = d := hdeg
  have hScard : S.card ≤ 4 := by
    have h1 : S.card ≤ ∑ idx ∈ S, m idx := by
      calc S.card = ∑ _idx ∈ S, (1 : ℕ) := by simp
        _ ≤ ∑ idx ∈ S, m idx := Finset.sum_le_sum fun idx hidx =>
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx))
    omega
  let res : MvPolynomial TensorIdx ℂ →ₐ[ℂ] MvPolynomial S ℂ :=
    MvPolynomial.aeval (fun idx => if h : idx ∈ S then MvPolynomial.X ⟨idx, h⟩ else 0)
  have hres_eval : ∀ x : S → ℂ, MvPolynomial.eval x (res P) = 0 := by
    intro x
    let Tx : TensorIdx → ℂ := fun idx => if h : idx ∈ S then x ⟨idx, h⟩ else 0
    have hTx : IsRankLeFour Tx :=
      isRankLeFour_of_support_card_le_four S hScard Tx fun idx hnot => by simp [Tx, hnot]
    have heq : MvPolynomial.eval x (res P) = MvPolynomial.eval Tx P := by
      change MvPolynomial.aeval x (res P) = MvPolynomial.aeval Tx P
      rw [← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro idx
      by_cases h : idx ∈ S <;> simp [res, Tx, h]
    rw [heq]
    exact hP Tx hTx
  have hres_zero : res P = 0 := mvPolynomial_eq_zero_of_eval_fintype (res P) hres_eval
  let m' : S →₀ ℕ := m.subtypeDomain (· ∈ S)
  have hres_coeff : MvPolynomial.coeff m' (res P) = MvPolynomial.coeff m P := by
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · have hmon : res (MvPolynomial.monomial m (MvPolynomial.coeff m P)) =
          MvPolynomial.monomial m' (MvPolynomial.coeff m P) := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.monomial_eq]
        congr 1
        rw [Finsupp.prod, Finsupp.prod, map_prod]
        refine Finset.prod_bij (fun idx hidx => (⟨idx, hidx⟩ : S)) ?_ ?_ ?_ ?_
        · intro idx hidx
          rw [Finsupp.mem_support_iff] at hidx ⊢
          simpa [m'] using hidx
        · intro a _ b _ hab
          exact congrArg Subtype.val hab
        · intro s hs
          refine ⟨s.val, ?_, Subtype.eta s s.property⟩
          rw [Finsupp.mem_support_iff] at hs ⊢
          simpa [m'] using hs
        · intro idx hidx
          have hmemS : idx ∈ S := hidx
          simp [res, hmemS, m']
      rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k _ hkm
      by_cases hkS : k.support ⊆ S
      · have hmon : res (MvPolynomial.monomial k (MvPolynomial.coeff k P)) =
            MvPolynomial.monomial (k.subtypeDomain (· ∈ S)) (MvPolynomial.coeff k P) := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.monomial_eq]
          congr 1
          rw [Finsupp.prod, Finsupp.prod, map_prod]
          refine Finset.prod_bij (fun idx hidx => (⟨idx, hkS hidx⟩ : S)) ?_ ?_ ?_ ?_
          · intro idx hidx
            rw [Finsupp.mem_support_iff] at hidx ⊢
            simpa using hidx
          · intro a _ b _ hab
            exact congrArg Subtype.val hab
          · intro s hs
            refine ⟨s.val, ?_, Subtype.eta s s.property⟩
            rw [Finsupp.mem_support_iff] at hs ⊢
            simpa using hs
          · intro idx hidx
            have hmemS : idx ∈ S := hkS hidx
            simp [res, hmemS]
        rw [hmon, MvPolynomial.coeff_monomial]
        apply if_neg
        intro hsubeq
        apply hkm
        ext idx
        by_cases hmemS : idx ∈ S
        · have := DFunLike.congr_fun hsubeq ⟨idx, hmemS⟩
          simpa [m'] using this
        · have hk0 : k idx = 0 := Finsupp.notMem_support_iff.mp fun h => hmemS (hkS h)
          have hm0 : m idx = 0 := Finsupp.notMem_support_iff.mp hmemS
          rw [hk0, hm0]
      · obtain ⟨idx, hidxk, hidxnotS⟩ := Finset.not_subset.mp hkS
        have hmon0 : res (MvPolynomial.monomial k (MvPolynomial.coeff k P)) = 0 := by
          rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
          have hprod0 : k.prod (fun a b => res (MvPolynomial.X a ^ b)) = 0 := by
            rw [Finsupp.prod]
            apply Finset.prod_eq_zero hidxk
            have hnpos : k idx ≠ 0 := Finsupp.mem_support_iff.mp hidxk
            simp [res, hidxnotS, zero_pow hnpos]
          rw [hprod0, mul_zero]
        rw [hmon0, MvPolynomial.coeff_zero]
    · intro hnot
      exact absurd hm hnot
  have hzero_coeff : MvPolynomial.coeff m P = 0 := by
    rw [← hres_coeff, hres_zero, MvPolynomial.coeff_zero]
  exact (MvPolynomial.mem_support_iff.mp hm) hzero_coeff

theorem main : OMA.R_mo_350311_R1.H1 :=
  ⟨homogeneousComponent_mem_salmonIdeal, eq_zero_of_isHomogeneous_le_four⟩

end OMA.P_mo_350311_R1_H1

theorem OMA.solution : OMA.R_mo_350311_R1.H1 :=
  OMA.P_mo_350311_R1_H1.main

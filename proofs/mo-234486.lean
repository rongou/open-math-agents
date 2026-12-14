import OMAStatements.S_mo_234486
import Mathlib

namespace OMA.W2658
open OMA.S_mo_234486

universe u v

variable {K : Type u} {A : Type v} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem conj_mul (U V : A) (hVU : V * U = 1) (X Y : A) :
    U * X * V * (U * Y * V) = U * (X * Y) * V := by
  calc U * X * V * (U * Y * V) = U * X * (V * U) * Y * V := by noncomm_ring
    _ = U * (X * Y) * V := by rw [hVU]; noncomm_ring

theorem p1 (U V : A) (hUV : U * V = 1) (hVU : V * U = 1) :
    (∀ X Y : A, lieBr (U * X * V) (U * Y * V) = U * lieBr X Y * V) ∧
        Function.Bijective (fun X : A => U * X * V) := by
  constructor
  · intro X Y
    unfold lieBr
    rw [conj_mul U V hVU, conj_mul U V hVU, mul_sub, sub_mul]
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun X => V * X * U, fun X => ?_, fun X => ?_⟩
    · show V * (U * X * V) * U = X
      calc V * (U * X * V) * U = (V * U) * X * (V * U) := by noncomm_ring
        _ = X := by rw [hVU]; simp
    · show U * (V * X * U) * V = X
      calc U * (V * X * U) * V = (U * V) * X * (U * V) := by noncomm_ring
        _ = X := by rw [hUV]; simp

include K in
theorem p2 (τ : A →+ A) (h : ∀ X Y : A, τ (X * Y) = τ Y * τ X) (h1 : τ 1 = 1)
    (hb : Function.Bijective τ) :
    (∀ X Y : A, lieBr (-τ X) (-τ Y) = -τ (lieBr X Y)) ∧
        Function.Bijective (fun X : A => -τ X) ∧
        (Nontrivial A → -τ 1 ≠ (1 : A)) := by
  refine ⟨fun X Y => ?_, ?_, ?_⟩
  · unfold lieBr
    rw [map_sub, h, h]
    noncomm_ring
  · exact (neg_involutive.bijective).comp hb
  · intro hn hc
    rw [h1] at hc
    have h2 : algebraMap K A 2 = algebraMap K A 0 := by
      rw [map_zero, map_ofNat]
      have : (2 : A) = 1 - (-1) := by rw [sub_neg_eq_add]; exact one_add_one_eq_two.symm
      rw [this, hc]; simp
    have := (algebraMap K A).injective h2
    norm_num at this

theorem comp_twist (l1 l2 : A →ₗ[K] K) (X : A) :
    centralTwist l1 (centralTwist l2 X) = centralTwist (l1 + l2 + l1 1 • l2) X := by
  simp only [centralTwist, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  module

theorem twist_zero (l : A →ₗ[K] K) (X : A) (h : l X = 0) : centralTwist l X = X := by
  simp [centralTwist, h]

theorem p3 (lam : A →ₗ[K] K) (h : ∀ X Y : A, lam (lieBr X Y) = 0) (h1 : 1 + lam 1 ≠ 0) :
    (∀ X Y : A,
          lieBr (centralTwist lam X) (centralTwist lam Y) =
            centralTwist lam (lieBr X Y)) ∧
        (∀ X : A,
          centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X) ∧
        Function.Bijective (centralTwist lam) := by
  have hinv : ∀ X : A,
          centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X := by
    intro X
    constructor
    · rw [comp_twist]
      apply twist_zero
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring
    · rw [comp_twist]
      apply twist_zero
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring
  refine ⟨fun X Y => ?_, hinv, ?_⟩
  · rw [twist_zero lam _ (h X Y)]
    simp only [centralTwist, lieBr, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one]
    module
  · rw [Function.bijective_iff_has_inverse]
    exact ⟨centralTwist (-(1 + lam 1)⁻¹ • lam), fun X => (hinv X).1, fun X => (hinv X).2⟩

theorem p5 (hfull : ∀ a : A, ∃ l : List (A × A), a = (l.map fun p => lieBr p.1 p.2).sum)
    (lam : A →ₗ[K] K) (h : ∀ X Y : A, lam (lieBr X Y) = 0) :
    lam = 0 ∧ ∀ X : A, centralTwist lam X = X := by
  have hl : ∀ l : List (A × A), lam ((l.map fun p => lieBr p.1 p.2).sum) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp [h, ih]
  have h0 : lam = 0 := by
    ext a
    obtain ⟨l, rfl⟩ := hfull a
    simpa using hl l
  exact ⟨h0, fun X => twist_zero lam X (by rw [h0]; rfl)⟩

theorem p6 (σ : A →+ A) (h : ∀ X Y : A, σ (X * Y) = σ Y * σ X) :
    (∀ X Y : A, σ X = -X → σ Y = -Y → σ (lieBr X Y) = -lieBr X Y) ∧
        (∀ U V X : A, σ U = V → σ V = U → σ X = -X → σ (U * X * V) = -(U * X * V)) := by
  constructor
  · intro X Y hX hY
    unfold lieBr
    rw [map_sub, h, h, hX, hY]
    noncomm_ring
  · intro U V X hU hV hX
    rw [h, h, hU, hV, hX]
    noncomm_ring

theorem tt_eq {n : ℕ} (c : K) (X : Matrix (Fin n) (Fin n) K) :
    traceTwist c X = centralTwist (c • Matrix.traceLinearMap (Fin n) K K) X := by
  simp [traceTwist, centralTwist]

theorem q1 (n : ℕ) (hn : 2 ≤ n) (c : K) (hc : 1 + (n : K) * c ≠ 0) :
    (∀ X Y : Matrix (Fin n) (Fin n) K,
          lieBr (traceTwist c X) (traceTwist c Y) = traceTwist c (lieBr X Y)) ∧
        Function.Bijective (traceTwist c (n := n)) ∧
        ((∀ X : Matrix (Fin n) (Fin n) K, traceTwist c X = X) ↔ c = 0) := by
  have hfun : (traceTwist c (n := n)) =
      centralTwist (c • Matrix.traceLinearMap (Fin n) K K) := funext (tt_eq c)
  have hb : ∀ X Y : Matrix (Fin n) (Fin n) K,
      (c • Matrix.traceLinearMap (Fin n) K K) (lieBr X Y) = 0 := by
    intro X Y
    simp [lieBr, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
  have h1 : 1 + (c • Matrix.traceLinearMap (Fin n) K K) 1 ≠ 0 := by
    simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    rwa [mul_comm]
  obtain ⟨a, _, b⟩ := p3 (c • Matrix.traceLinearMap (Fin n) K K) hb h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact a
  · rw [hfun]; exact b
  · constructor
    · intro h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have h2 := congrFun (congrFun (h 1) 0) 0
      simp only [traceTwist, Matrix.trace_one, Fintype.card_fin, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
      have h3 : c * ((m + 2 : ℕ) : K) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 (Nat.cast_ne_zero.mpr (by omega))
    · intro h X
      simp [traceTwist, h]

theorem q2 : ∃ U V : Matrix (Fin 2) (Fin 2) K,
        U * V = 1 ∧ V * U = 1 ∧
        ∀ X : Matrix (Fin 2) (Fin 2) K,
          -X.transpose = traceTwist (-1 : K) (U * X * V) := by
  refine ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceTwist, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct] 

theorem q3 (n : ℕ) (hn : 3 ≤ n) (U V : Matrix (Fin n) (Fin n) K) (c : K)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    ¬ (∀ X : Matrix (Fin n) (Fin n) K, -X.transpose = traceTwist c (U * X * V)) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  set E : Matrix (Fin (m + 3)) (Fin (m + 3)) K := Matrix.single 0 0 1 with hE
  have hEE : E * E = E := by simp [hE]
  have hEt : E.transpose = E := by simp [hE]
  have htrE : E.trace = 1 := by simp [hE]
  have hP : (U * E * V) * (U * E * V) = U * E * V := by
    rw [conj_mul U V hVU, hEE]
  have htr : (U * E * V).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hVU, one_mul, htrE]
  have hh := h E
  rw [traceTwist, htr, hEt, mul_one] at hh
  have hPe : U * E * V = -E - c • (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) K) := by
    rw [hh]; abel
  have htr2 := htr
  rw [hPe] at hP htr2
  have e00 := congrFun (congrFun hP 0) 0
  have e11 := congrFun (congrFun hP 1) 1
  have hE00 : E 0 0 = 1 := by simp [hE]
  have hE11 : E 1 1 = 0 := by simp [hE]
  have hEE00 : (E * E) 0 0 = 1 := by rw [hEE, hE00]
  have hEE11 : (E * E) 1 1 = 0 := by rw [hEE, hE11]
  have expand : (-E - c • (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) K)) *
      (-E - c • (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) K)) =
      E * E + (2 * c) • E + (c * c) • (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) K) := by
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one]
    module
  rw [expand] at e00 e11
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, hE00, hE11, hEE00, hEE11, smul_eq_mul] at e00 e11
  simp only [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, htrE,
    Fintype.card_fin, smul_eq_mul] at htr2
  have hc : c = -1 := by linear_combination (1/2 : K) * e00 - (1/2 : K) * e11
  rw [hc] at htr2
  have h4 : ((m + 3 : ℕ) : K) = ((2 : ℕ) : K) := by push_cast; push_cast at htr2; linear_combination htr2
  have := Nat.cast_injective h4
  omega

theorem aux : type_of% @OMA.S_mo_234486.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _
    exact ⟨p1, p2 (K := K), p3, comp_twist, p5, p6⟩
  · intro K _ _ n hn
    exact ⟨q1 n hn, q2, q3 n⟩

end OMA.W2658

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := OMA.W2658.aux

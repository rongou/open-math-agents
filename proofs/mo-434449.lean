import OMAStatements.S_mo_434449

open OMA.S_mo_434449
open scoped ENNReal
open MeasureTheory

namespace OMA.P_mo_434449

theorem general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A I P K : H →L[ℝ] H)
    (ha : IsSelfAdjoint A) (hp : ∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x)
    (hps : IsSelfAdjoint P) (hpid : P * P = P) (hai : A * I = 1)
    (hpk : P * K = K) (hkp : K * P = K) (hprod : (P * A * P) * K = P) :
    (∀ u : H, inner ℝ (A (I (P u) - K (P u))) (I (P u) - K (P u)) =
      inner ℝ (I (P u)) (P u) - inner ℝ (K (P u)) (P u)) ∧
    (∀ u : H, inner ℝ (K (P u)) (P u) ≤ inner ℝ (I (P u)) (P u)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ u : H,
      inner ℝ ((P - t • (P * I * P)) u) u ≤ inner ℝ ((P - t • K) u) u) ∧
    ((∀ u : H, inner ℝ (K (P u)) (P u) = inner ℝ (I (P u)) (P u)) ↔ P * A = A * P) := by
  have asy (x y : H) : inner ℝ (A x) y = inner ℝ x (A y) := ha.isSymmetric x y
  have psy (x y : H) : inner ℝ (P x) y = inner ℝ x (P y) := hps.isSymmetric x y
  have pp (x : H) : P (P x) = P x := DFunLike.congr_fun hpid x
  have ai (x : H) : A (I x) = x := DFunLike.congr_fun hai x
  have pk (x : H) : P (K x) = K x := DFunLike.congr_fun hpk x
  have kp (x : H) : K (P x) = K x := DFunLike.congr_fun hkp x
  have pak (x : H) : P (A (K x)) = P x := by
    have h : P (A (P (K x))) = P x := DFunLike.congr_fun hprod x
    rwa [pk] at h
  have inj : Function.Injective A := by
    intro x y h
    by_contra hn
    have hz : A (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hpos := hp (x - y) (sub_ne_zero.mpr hn)
    rw [hz, inner_zero_left] at hpos
    exact (lt_irrefl 0) hpos
  have ia (x : H) : I (A x) = x := inj (ai (A x))
  have isy (x y : H) : inner ℝ (I x) y = inner ℝ x (I y) := by
    calc
      _ = inner ℝ (I x) (A (I y)) := by rw [ai]
      _ = inner ℝ (A (I x)) (I y) := (asy _ _).symm
      _ = _ := by rw [ai]
  have energy (u : H) : inner ℝ (A (I (P u) - K (P u))) (I (P u) - K (P u)) =
      inner ℝ (I (P u)) (P u) - inner ℝ (K (P u)) (P u) := by
    have hz : P (A (I (P u) - K (P u))) = 0 := by
      rw [map_sub, map_sub, ai, pak, sub_self]
    have ho : inner ℝ (A (I (P u) - K (P u))) (K (P u)) = 0 := by
      calc
        _ = inner ℝ (A (I (P u) - K (P u))) (P (K (P u))) := by rw [pk]
        _ = inner ℝ (P (A (I (P u) - K (P u)))) (K (P u)) := (psy _ _).symm
        _ = 0 := by rw [hz, inner_zero_left]
    rw [inner_sub_right, ho, sub_zero, asy, ai, inner_sub_left]
  have leq (u : H) : inner ℝ (K (P u)) (P u) ≤ inner ℝ (I (P u)) (P u) := by
    by_cases hz : I (P u) - K (P u) = 0
    · have h := sub_eq_zero.mp hz
      rw [h]
    · have h := hp _ hz
      rw [energy] at h
      linarith
  refine ⟨energy, leq, ?_, ?_⟩
  · intro t ht u
    have h1 : inner ℝ (P (I (P u))) u = inner ℝ (I (P u)) (P u) := psy _ _
    have h2 : inner ℝ (K u) u = inner ℝ (K (P u)) (P u) := by
      calc
        _ = inner ℝ (P (K u)) u := by rw [pk]
        _ = inner ℝ (K u) (P u) := psy _ _
        _ = _ := by rw [kp]
    change inner ℝ (P u - t • P (I (P u))) u ≤ inner ℝ (P u - t • K u) u
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
    linarith [mul_le_mul_of_nonneg_left (leq u) ht]
  · constructor
    · intro h
      have he (u : H) : I (P u) = K (P u) := by
        by_contra hn
        have hh := hp (I (P u) - K (P u)) (sub_ne_zero.mpr hn)
        rw [energy, h, sub_self] at hh
        exact (lt_irrefl 0) hh
      have fix (u : H) : P (I (P u)) = I (P u) := by rw [he, pk]
      have ic (u : H) : P (I u) = I (P u) := by
        apply ext_inner_right ℝ
        intro v
        calc
          inner ℝ (P (I u)) v = inner ℝ u (I (P v)) := by rw [psy, isy]
          _ = inner ℝ u (P (I (P v))) := by rw [fix]
          _ = inner ℝ (I (P u)) (P v) := by rw [← psy, ← isy]
          _ = inner ℝ (I (P u)) v := by rw [← psy, fix]
      ext u
      change P (A u) = A (P u)
      have hh := congrArg A (ic (A u))
      rw [ia, ai] at hh
      exact hh.symm
    · intro hc u
      have comm (x : H) : P (A x) = A (P x) := DFunLike.congr_fun hc x
      have he : A (K (P u)) = P u := by
        rw [← pk (P u), ← comm, pak, pp]
      rw [inj (he.trans (ai (P u)).symm)]

theorem coord (M : Matrix (Fin 2) (Fin 2) ℝ) (x : H2) (i : Fin 2) :
    matToEnd2 M x i = M i 0 * x 0 + M i 1 * x 1 := by
  change (Matrix.toLin' M (fun j => x j)) i = _
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem inn (x y : H2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', mul_comm]

@[simp] theorem b0 (x : H2) : opB2 x 0 = 2 * x 0 + x 1 := by
  norm_num [opB2, coord]
@[simp] theorem b1 (x : H2) : opB2 x 1 = x 0 + 2 * x 1 := by
  norm_num [opB2, coord]
@[simp] theorem i0 (x : H2) : opB2Inv x 0 = 2 / 3 * x 0 - 1 / 3 * x 1 := by
  norm_num [opB2Inv, coord]; ring
@[simp] theorem i1 (x : H2) : opB2Inv x 1 = -1 / 3 * x 0 + 2 / 3 * x 1 := by
  norm_num [opB2Inv, coord]
@[simp] theorem p0 (x : H2) : opP2 x 0 = x 0 := by
  norm_num [opP2, coord]
@[simp] theorem p1 (x : H2) : opP2 x 1 = 0 := by
  norm_num [opP2, coord]
@[simp] theorem k0 (x : H2) : opPBP2Inv x 0 = 1 / 2 * x 0 := by
  norm_num [opPBP2Inv, coord]
@[simp] theorem k1 (x : H2) : opPBP2Inv x 1 = 0 := by
  norm_num [opPBP2Inv, coord]
@[simp] theorem e00 : e0 0 = 1 := rfl
@[simp] theorem e01 : e0 1 = 0 := rfl

end OMA.P_mo_434449

open OMA.P_mo_434449

theorem OMA.solution : type_of% @OMA.S_mo_434449.main := by
  refine ⟨general, ?_, ?_⟩
  · intro H Ω _ _ _ _ μ w c hc P hps hpid A I K ha hp hai hpk hkp hprod
    have hl (u : H) : _ := lintegral_mono (μ := μ) (fun ω => mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (mul_le_mul_of_nonneg_left
        ((general (A ω) (I ω) P (K ω) (ha ω) (hp ω) hps hpid (hai ω) (hpk ω) (hkp ω) (hprod ω)).2.1 u) (hc ω)) (inner ℝ (P u) (P u))) ) (w ω))
    exact ⟨hl, fun u hu => lt_of_le_of_lt (hl u) hu⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro x y
      change inner ℝ (opB2 x) y = inner ℝ x (opB2 y)
      simp [inn]; ring
    · intro x hx
      have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h
        apply hx
        apply PiLp.ext
        intro i
        fin_cases i <;> simp_all
      simp [inn]
      rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro x y
      change inner ℝ (opP2 x) y = inner ℝ x (opP2 y)
      simp [inn]
    · ext x i
      change opP2 (opP2 x) i = opP2 x i
      fin_cases i <;> simp
    · ext x i
      change opB2 (opB2Inv x) i = x i
      fin_cases i <;> simp <;> ring
    · ext x i
      change opP2 (opPBP2Inv x) i = opPBP2Inv x i
      fin_cases i <;> simp
    · ext x i
      change opPBP2Inv (opP2 x) i = opPBP2Inv x i
      fin_cases i <;> simp
    · ext x i
      change opP2 (opB2 (opP2 (opPBP2Inv x))) i = opP2 x i
      fin_cases i <;> simp <;> ring
    · norm_num [inn]
    · norm_num [inn]
    · norm_num [inn]
    · intro h
      have hh := congrArg (fun x : H2 => x 1) (DFunLike.congr_fun h e0)
      change opP2 (opB2 e0) 1 = opB2 (opP2 e0) 1 at hh
      norm_num at hh

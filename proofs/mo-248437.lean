import OMAStatements.S_mo_248437
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Matrix
open scoped BigOperators
open OMA.S_mo_248437

namespace AffineBirthDeath

variable {N : ℕ}

private theorem prev_val {i : State N} (hi : 0 < i.val) :
    ((prev i).val : ℝ) = (i.val : ℝ) - 1 := by
  unfold prev
  push_cast [show 1 ≤ i.val by omega]
  rfl

private theorem next_val {i : State N} (hi : i.val < N) :
    ((next i).val : ℝ) = (i.val : ℝ) + 1 := by
  have h : i.val + 1 ≤ N := hi
  unfold next
  simp [min_eq_left h, Nat.cast_add]

private theorem row_apply (q : Coefficients) (v : State N → ℝ) (i : State N) :
    (kernel N q *ᵥ v) i =
      (if 0 < i.val then down q i * v (prev i) else 0) +
      (if i.val < N then up q i * v (next i) else 0) +
      (1 - down q i - up q i) * v i := by
  classical
  simp only [Matrix.mulVec, dotProduct, kernel, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  by_cases hp : 0 < i.val <;> by_cases hn : i.val < N <;> simp [hp, hn, Finset.sum_ite_eq']

private theorem mass_apply (q : Coefficients) (i : State N) :
    (∑ j, kernel N q i j) =
      (if 0 < i.val then down q i else 0) + (if i.val < N then up q i else 0) +
      (1 - down q i - up q i) := by
  simpa [Matrix.mulVec, dotProduct] using row_apply q (fun _ => 1) i

private theorem next_zero (hN : 0 < N) :
    (next (0 : State N)).val = 1 := by
  change min (0 + 1) N = 1
  simpa using min_eq_left (show 1 ≤ N from hN)

private theorem prev_last (hN : 0 < N) : (prev (Fin.last N)).val < N := by
  change N - 1 < N
  omega

private theorem endpoint_coefficients (hN : 0 < N) (q : Coefficients)
    (h : stochastic (kernel N q)) :
    q.a0 = 0 ∧ q.b0 = (-q.b1) * N ∧
    0 ≤ q.a1 ∧ q.a1 * N ≤ 1 ∧ 0 ≤ -q.b1 ∧ (-q.b1) * N ≤ 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have he0 := h.2 0
  rw [mass_apply] at he0
  have hz : (0 : State N).val = 0 := rfl
  simp only [hz, lt_irrefl, if_false, hN, if_true, down, up, Nat.cast_zero, mul_zero,
    zero_add] at he0
  have ha0 : q.a0 = 0 := by linarith
  have heN := h.2 (Fin.last N)
  rw [mass_apply] at heN
  simp only [Fin.val_last, hN, if_true, lt_irrefl, if_false, add_zero, down, up, ha0] at heN
  have hb0 : q.b0 = (-q.b1) * N := by linarith
  have hd : (0 : State N) ≠ next 0 := by
    intro e
    have he := congrArg Fin.val e
    rw [hz, next_zero hN] at he
    omega
  have hprev : prev (Fin.last N) ≠ Fin.last N := by
    intro e
    have he := congrArg Fin.val e
    exact (prev_last hN).ne he
  have hUP := h.1 (0 : State N) (next 0)
  have hDN := h.1 (Fin.last N) (prev (Fin.last N))
  have hStay0 := h.1 (0 : State N) 0
  have hStayN := h.1 (Fin.last N) (Fin.last N)
  simp [kernel, hN, hd.symm, up] at hUP
  simp [kernel, hN, hprev, down, ha0] at hDN
  simp [kernel, hN, hd, down, up, ha0] at hStay0
  simp [kernel, hN, hprev.symm, down, up, ha0, hb0] at hStayN
  have han : 0 ≤ q.a1 := hDN
  have hbn : 0 ≤ -q.b1 := by
    apply nonneg_of_mul_nonneg_left _ hN'
    rw [← hb0]
    exact hUP
  refine ⟨ha0, hb0, han, ?_, hbn, ?_⟩
  · linarith
  · rw [← hb0]
    linarith

private theorem down_value (q : Coefficients) (h : q.a0 = 0) (i : State N) :
    down q i = q.a1 * i.val := by simp [down, h]

private theorem up_value (q : Coefficients) (h : q.b0 = (-q.b1) * N) (i : State N) :
    up q i = (-q.b1) * ((N : ℝ) - i.val) := by
  rw [up, h]
  ring

private theorem stochastic_of_coefficients (hN : 0 < N) (q : Coefficients) (ha0 : q.a0 = 0)
    (hb0 : q.b0 = (-q.b1) * N) (ha : 0 ≤ q.a1) (haB : q.a1 * N ≤ 1)
    (hb : 0 ≤ -q.b1) (hbB : (-q.b1) * N ≤ 1) : stochastic (kernel N q) := by
  have hp (i : State N) : (i.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro i j
    unfold kernel
    rw [down_value q ha0, up_value q hb0]
    have hs : 0 ≤ 1 - q.a1 * i.val - (-q.b1) * ((N : ℝ) - i.val) := by
      apply nonneg_of_mul_nonneg_left _ hN'
      have h0 : 0 ≤ ((N : ℝ) - i.val) * (1 - (-q.b1) * N) :=
        mul_nonneg (sub_nonneg.mpr (hp i)) (sub_nonneg.mpr hbB)
      have h1 : 0 ≤ (i.val : ℝ) * (1 - q.a1 * N) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr haB)
      nlinarith only [h0, h1]
    exact add_nonneg
      (add_nonneg (ite_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) le_rfl)
        (ite_nonneg (mul_nonneg hb (sub_nonneg.mpr (hp i))) le_rfl))
      (ite_nonneg hs le_rfl)
  · intro i
    rw [mass_apply]
    have hDown : (if 0 < i.val then down q i else 0) = down q i := by
      split_ifs with h <;> first | rfl | simp [down, ha0, show i.val = 0 by omega]
    have hUp : (if i.val < N then up q i else 0) = up q i := by
      split_ifs with h
      · rfl
      · rw [up_value q hb0, show i.val = N by have := i.isLt; omega]
        simp
    rw [hDown, hUp]
    ring

private theorem coord_apply (q : Coefficients) (ha0 : q.a0 = 0)
    (hb0 : q.b0 = (-q.b1) * N) (i : State N) :
    (kernel N q *ᵥ fun j => (j.val : ℝ)) i =
      (1 - q.a1 + q.b1) * i.val + q.b0 := by
  have hDown : (if 0 < i.val then down q i * (prev i).val else 0) =
      down q i * ((i.val : ℝ) - 1) := by
    split_ifs with hi
    · rw [prev_val hi]
    · simp [down, ha0, show i.val = 0 by omega]
  have hUp : (if i.val < N then up q i * (next i).val else 0) =
      up q i * ((i.val : ℝ) + 1) := by
    split_ifs with hi
    · rw [next_val hi]
    · rw [up_value q hb0, show i.val = N by have := i.isLt; omega]
      simp
  rw [row_apply, hDown, hUp, down, up, ha0]
  ring

private theorem const_apply (q : Coefficients) (hs : stochastic (kernel N q)) (c : ℝ) :
    kernel N q *ᵥ (fun _ => c) = (fun _ => c) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hs.2 i, one_mul]

private theorem mean_formula (q : Coefficients) (hs : stochastic (kernel N q))
    (ha0 : q.a0 = 0) (hb0 : q.b0 = (-q.b1) * N) (t : ℕ) (i : State N) :
    terminalMean q t i = (1 - q.a1 + q.b1) ^ t * i.val + q.b0 * geom (1 - q.a1 + q.b1) t := by
  let r := 1 - q.a1 + q.b1
  change terminalMean q t i = r ^ t * i.val + q.b0 * geom r t
  induction t generalizing i with
  | zero =>
      simp [terminalMean, geom]
  | succ t ih =>
      have hv : kernel N q ^ t *ᵥ (fun j => (j.val : ℝ)) =
          (r ^ t • (fun j : State N => (j.val : ℝ))) + (fun _ => q.b0 * geom r t) := by
        funext j
        exact ih j
      rw [terminalMean, pow_succ', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_add,
        Matrix.mulVec_smul, const_apply q hs]
      change r ^ t * (kernel N q *ᵥ fun j => (j.val : ℝ)) i + q.b0 * geom r t =
        r ^ (t + 1) * i.val + q.b0 * geom r (t + 1)
      rw [coord_apply q ha0 hb0, show geom r (t + 1) = geom r t + r ^ t by
        exact Finset.sum_range_succ _ t, pow_succ]
      change r ^ t * (r * i.val + q.b0) + q.b0 * geom r t =
        r ^ t * r * i.val + q.b0 * (geom r t + r ^ t)
      ring

private theorem geom_pos {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (ht : 0 < t) : 0 < geom r t := by
  unfold geom
  have h := Finset.single_le_sum (f := fun i : ℕ => r ^ i) (fun i _ => pow_nonneg hr i)
    (Finset.mem_range.mpr ht)
  exact zero_lt_one.trans_le (by simpa using h)

private theorem rho_nonneg (hN : 2 ≤ N) (q : Coefficients)
    (ha : q.a1 * N ≤ 1) (hb : (-q.b1) * N ≤ 1) : 0 ≤ 1 - q.a1 + q.b1 := by
  have hNr : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  by_contra! he
  have hlt : 1 < q.a1 + (-q.b1) := by linarith
  have h := mul_lt_mul_of_pos_right hlt (show 0 < (N : ℝ) by linarith)
  nlinarith only [h, ha, hb, hNr]

private theorem recover_exact (hN : 2 ≤ N) (q : Coefficients)
    (hs : stochastic (kernel N q)) {t : ℕ} (ht : 0 < t) {i j : State N} (hij : i ≠ j) :
    recover N t i.val j.val (terminalMean q t i) (terminalMean q t j) = q := by
  have hNp : 0 < N := by omega
  obtain ⟨ha0, hb0, _, haB, _, hbB⟩ := endpoint_coefficients hNp q hs
  let r := 1 - q.a1 + q.b1
  have hr : 0 ≤ r := rho_nonneg hN q haB hbB
  have hgap : (j.val : ℝ) - i.val ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh : j.val = i.val := by exact_mod_cast h
    exact hij (Fin.ext hh.symm)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hNp
  have hm (k : State N) : terminalMean q t k = r ^ t * k.val + q.b0 * geom r t :=
    mean_formula q hs ha0 hb0 t k
  have hSlope : recoverSlope t i.val j.val (terminalMean q t i) (terminalMean q t j) = r := by
    unfold recoverSlope
    rw [hm i, hm j]
    have hfrac : (r ^ t * (j.val : ℝ) + q.b0 * geom r t -
          (r ^ t * (i.val : ℝ) + q.b0 * geom r t)) / ((j.val : ℝ) - i.val) = r ^ t := by
      apply (div_eq_iff hgap).mpr
      ring
    rw [hfrac, ← Real.rpow_natCast_mul hr]
    rw [show (t : ℝ) * (1 / (t : ℝ)) = 1 by field_simp [ht'], Real.rpow_one]
  have hb : ((terminalMean q t i) - r ^ t * i.val) / ((N : ℝ) * geom r t) = -q.b1 := by
    rw [hm i]
    apply (div_eq_iff (mul_pos hN' (geom_pos hr ht)).ne').mpr
    rw [hb0]
    ring
  unfold recover
  dsimp only
  rw [hSlope, hb]
  cases q
  simp only [Coefficients.mk.injEq] at *
  constructor
  · exact ha0.symm
  · refine ⟨?_, hb0.symm, by ring⟩
    dsimp [r]
    ring

end AffineBirthDeath

theorem OMA.solution : type_of% @OMA.S_mo_248437.main := by
  intro N hN q
  have hNp : 0 < N := by omega
  constructor
  · constructor
    · exact AffineBirthDeath.endpoint_coefficients hNp q
    · rintro ⟨ha0, hb0, ha, haB, hb, hbB⟩
      exact AffineBirthDeath.stochastic_of_coefficients hNp q ha0 hb0 ha haB hb hbB
  · intro h
    obtain ⟨ha0, hb0, _⟩ := AffineBirthDeath.endpoint_coefficients hNp q h
    exact ⟨AffineBirthDeath.mean_formula q h ha0 hb0,
      fun t ht _ _ hij => AffineBirthDeath.recover_exact hN q h ht hij⟩

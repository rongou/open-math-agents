import OMAStatements.S_mo_507046

namespace OMA.S_mo_507046

open scoped ContDiff

private lemma contDiff_quad {n : ℕ} (c d : ℝ) :
    ContDiff ℝ ∞ (fun x : Point n => c * radiusSq x + d) := by
  unfold radiusSq
  exact (contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)).add
    contDiff_const

private lemma radiusSq_update {n : ℕ} (x : Point n) (i : Fin n) (t : ℝ) :
    radiusSq (Function.update x i (x i + t)) =
      (x i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
  unfold radiusSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl ?_
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Function.update_of_ne hne]

private lemma iteratedDeriv_two_quad {n : ℕ} (c d : ℝ) (x : Point n) (i : Fin n) :
    iteratedDeriv 2 (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) 0 =
      2 * c := by
  let C : ℝ := c * (∑ j ∈ Finset.univ.erase i, x j ^ 2) + d
  have hfun : (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) =
      (fun t : ℝ => c * (x i + t) ^ 2 + C) := by
    funext t
    rw [radiusSq_update]
    dsimp [C]
    ring
  rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => c * (x i + t) ^ 2 + C) = fun t : ℝ => 2 * c * (x i + t) := by
    funext t
    have h1 : HasDerivAt (fun s : ℝ => x i + s) 1 t :=
      (hasDerivAt_id t).const_add (x i)
    have h2 : HasDerivAt (fun s : ℝ => (x i + s) ^ 2) (2 * (x i + t) ^ 1 * 1) t :=
      h1.pow 2
    have h3 : HasDerivAt (fun s : ℝ => c * (x i + s) ^ 2 + C)
        (c * (2 * (x i + t) ^ 1 * 1)) t := by
      simpa using (h2.const_mul c).add_const C
    rw [h3.deriv]
    ring
  rw [hd1]
  have h4 : HasDerivAt (fun s : ℝ => 2 * c * (x i + s)) (2 * c * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul (2 * c)
  rw [h4.deriv]
  ring

private lemma ellipticOp_quad {n : ℕ} (a c d : ℝ) (x : Point n) :
    ellipticOp a (fun y => c * radiusSq y + d) x = -a * ((n : ℝ) * (2 * c)) := by
  unfold ellipticOp
  simp only [iteratedDeriv_two_quad, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma radiusSq_nonneg {n : ℕ} (x : Point n) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

end OMA.S_mo_507046

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n _ a b ha hab
  refine ⟨fun x => b * OMA.S_mo_507046.radiusSq x + 0,
    fun x => a * OMA.S_mo_507046.radiusSq x + (b - a),
    OMA.S_mo_507046.contDiff_quad b 0,
    OMA.S_mo_507046.contDiff_quad a (b - a), ?_, ?_, ?_, ?_⟩
  · intro x _
    have hr := OMA.S_mo_507046.radiusSq_nonneg x
    constructor <;> nlinarith
  · intro x hx
    dsimp only
    rw [hx]
    linarith
  · intro x _
    rw [OMA.S_mo_507046.ellipticOp_quad, OMA.S_mo_507046.ellipticOp_quad]
    have heq : -b * ((n : ℝ) * (2 * a)) = -a * ((n : ℝ) * (2 * b)) := by ring
    exact le_of_eq heq
  · refine ⟨0, ?_, ?_⟩
    · simp [OMA.S_mo_507046.radiusSq]
    · simp only [OMA.S_mo_507046.radiusSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
      linarith

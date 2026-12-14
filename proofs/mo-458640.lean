import OMAStatements.S_mo_458640

open OMA.S_mo_458640

namespace OMA.P_mo_458640

lemma key {n m r : ℕ} (L : Fin m → Fin r → ℝ) (a : Fin n → ℝ) (A : Fin r → Fin n → Fin m → ℝ)
    (B : Fin r → Fin m → ℝ) (F : Fin m → ℝ) (E : Fin m → Fin n → ℝ)
    (hL : ∀ l j k, (∑ i, L l i * A i j k) = if l = k then a j else 0)
    (hp : ∀ i, (∑ j, ∑ k, A i j k * E k j) + ∑ k, B i k * F k = 0)
    (hz : ∀ j, ∑ k, F k * E k j = 0) :
    ∑ l, ∑ k, F l * (∑ i, L l i * B i k) * F k = 0 := by
  have hl : ∀ l, ∑ j, a j * E l j + ∑ k, (∑ i, L l i * B i k) * F k = 0 := by
    intro l
    have h0 : ∑ i, L l i * ((∑ j, ∑ k, A i j k * E k j) + ∑ k, B i k * F k) = 0 := by
      simp [hp]
    have e1 : ∑ i, L l i * ((∑ j, ∑ k, A i j k * E k j) + ∑ k, B i k * F k)
        = ∑ i, ∑ j, ∑ k, L l i * (A i j k * E k j) + ∑ i, ∑ k, L l i * (B i k * F k) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have e2 : ∑ i, ∑ j, ∑ k, L l i * (A i j k * E k j) = ∑ j, a j * E l j := by
      calc ∑ i, ∑ j, ∑ k, L l i * (A i j k * E k j)
            = ∑ j, ∑ i, ∑ k, L l i * (A i j k * E k j) := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, L l i * (A i j k * E k j) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, a j * E l j := Finset.sum_congr rfl fun j _ => by
            simp_rw [← mul_assoc, ← Finset.sum_mul, hL, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, if_true]
    have e3 : ∑ i, ∑ k, L l i * (B i k * F k) = ∑ k, (∑ i, L l i * B i k) * F k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hl' : ∀ l, ∑ j, a j * E l j = -∑ k, (∑ i, L l i * B i k) * F k :=
    fun l => by linarith [hl l]
  have h2 : ∑ l, F l * ∑ j, a j * E l j = 0 := by
    calc ∑ l, F l * ∑ j, a j * E l j = ∑ l, ∑ j, a j * (F l * E l j) :=
          Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ l, a j * (F l * E l j) := Finset.sum_comm
      _ = ∑ j, a j * ∑ l, F l * E l j := Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      _ = 0 := by simp [hz]
  have h3 : ∑ l, F l * ∑ j, a j * E l j = -∑ l, ∑ k, F l * (∑ i, L l i * B i k) * F k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hl' l, mul_neg, Finset.mul_sum, neg_inj]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

end OMA.P_mo_458640

theorem OMA.solution : type_of% @OMA.S_mo_458640.main := by
  intro n m r Ω A B hΩ hK _hmr hcoef f hf x hx
  obtain ⟨hfc, hfd, hfb, hpde⟩ := hf
  have hgc : ContinuousOn (fun y => ∑ k, f y k * f y k) (closure Ω) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    have := continuousOn_pi.1 hfc k
    exact this.mul this
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hgc
  have h0 : f x0 = 0 := by
    by_cases hx0Ω : x0 ∈ Ω
    · by_contra hne
      obtain ⟨L, a, hL, hpos⟩ := hcoef x0 hx0Ω
      have hdiff : DifferentiableAt ℝ f x0 := hfd.differentiableAt (hΩ.mem_nhds hx0Ω)
      have hk : ∀ k, HasFDerivAt (fun y => f y k) (fderiv ℝ (fun y => f y k) x0) x0 :=
        fun k => (differentiableAt_pi.1 hdiff k).hasFDerivAt
      have hG : HasFDerivAt (fun y => ∑ k, f y k * f y k)
          (∑ k, (f x0 k • fderiv ℝ (fun y => f y k) x0
            + f x0 k • fderiv ℝ (fun y => f y k) x0)) x0 := by
        exact HasFDerivAt.fun_sum (u := Finset.univ) (A := fun k y => f y k * f y k)
          fun k _ => (hk k).mul (hk k)
      have hloc : IsLocalMax (fun y => ∑ k, f y k * f y k) x0 :=
        hmax.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hx0Ω) subset_closure)
      have hzero := hloc.hasFDerivAt_eq_zero hG
      have hz : ∀ j, ∑ k, f x0 k * fderiv ℝ (fun y => f y k) x0 (Pi.single j 1) = 0 := by
        intro j
        have := congrArg (fun T => T (Pi.single j 1)) hzero
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
        have e : ∑ k, (f x0 k * fderiv ℝ (fun y => f y k) x0 (Pi.single j 1)
            + f x0 k * fderiv ℝ (fun y => f y k) x0 (Pi.single j 1))
            = 2 * ∑ k, f x0 k * fderiv ℝ (fun y => f y k) x0 (Pi.single j 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        linarith
      have := OMA.P_mo_458640.key L a (A x0) (B x0) (f x0)
        (fun k j => fderiv ℝ (fun y => f y k) x0 (Pi.single j 1)) hL
        (fun i => hpde x0 hx0Ω i) hz
      exact absurd this (ne_of_gt (hpos _ hne))
    · exact hfb x0 (by rw [frontier, hΩ.interior_eq]; exact ⟨hx0, hx0Ω⟩)
  have hle := hmax hx
  simp only [Set.mem_setOf_eq, h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  have hs : ∑ k, f x k * f x k = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (f x k)).1 hs k
    (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

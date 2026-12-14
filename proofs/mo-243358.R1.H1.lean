import OMAReductions.R_mo_243358_R1

-- Credit: @AllInStride
/-! Count ordered walks of length two. Distinct endpoints have at most one
common neighbor, so the sum of squared degrees is at most twice the square
of the order. Cauchy-Schwarz and the degree sum formula now give m² ≤ n³.
Mathlib's Behrend lower bound for the Ruzsa-Szemerédi number eventually
dominates this edge bound. The graph need not be bipartite for this step. -/

open SimpleGraph Finset Filter Real

namespace Cfour

theorem codegree_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ x y, G.Adj x y → ¬ ∃ z w, x ≠ z ∧ y ≠ w ∧
      G.Adj y z ∧ G.Adj z w ∧ G.Adj w x)
    {x z : Fin n} (hxz : x ≠ z) : Nat.card (G.commonNeighbors x z) ≤ 1 := by
  classical
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  intro y w
  apply Subtype.ext
  by_contra hyw
  have hy := G.mem_commonNeighbors.mp y.2
  have hw := G.mem_commonNeighbors.mp w.2
  exact h x y.1 hy.1 ⟨z, w.1, hxz, hyw,
    hy.2.symm, hw.2, hw.1.symm⟩

theorem square_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v, (G.degree v) ^ 2 =
      ∑ x, ∑ z, Nat.card (G.commonNeighbors x z) := by
  classical
  have hdegree (v : Fin n) :
      G.degree v = ∑ y : Fin n, if G.Adj v y then 1 else 0 := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext y
    simp
  have hcommon (x z : Fin n) :
      Nat.card (G.commonNeighbors x z) =
        ∑ y : Fin n, if G.Adj x y ∧ G.Adj z y then 1 else 0 := by
    letI := Fintype.ofFinite (G.commonNeighbors x z)
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← Finset.card_filter]
    congr 1
    ext y
    simp [SimpleGraph.mem_commonNeighbors]
  simp_rw [hdegree, hcommon, pow_two, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  congr 1
  funext x
  rw [Finset.sum_comm]
  congr 1
  funext z
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : G.Adj x y <;> by_cases hzy : G.Adj z y
  all_goals
    simp only [show G.Adj y x ↔ G.Adj x y from G.adj_comm y x,
      show G.Adj y z ↔ G.Adj z y from G.adj_comm y z]
    simp [hxy, hzy]

/-- The diagonal contributes at most n, and all other terms at most one each. -/
theorem rows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ x y, G.Adj x y → ¬ ∃ z w, x ≠ z ∧ y ≠ w ∧
      G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) :
    ∑ x, ∑ z, Nat.card (G.commonNeighbors x z) ≤ n * (2*n) := by
  calc
    _ ≤ ∑ _ : Fin n, 2*n := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ ≤ ∑ z : Fin n, ((if x = z then n else 0) + 1) := by
          apply Finset.sum_le_sum
          intro z _
          by_cases e : x = z
          · rw [if_pos e, Nat.card_eq_fintype_card]
            exact le_trans (G.card_commonNeighbors_lt_card_verts x z).le
              (by simp)
          · simpa [e] using codegree_le_one G h e
        _ = 2*n := by simp [sum_add_distrib, two_mul]
    _ = _ := by simp

theorem handshake {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (small : ∑ v, (G.degree v) ^ 2 ≤ n * (2 * n)) :
    (Nat.card G.edgeSet) ^ 2 ≤ n ^ 3 := by
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset (Fin n))
    (fun v ↦ G.degree v) (fun _ ↦ 1)
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hc
  have hbound : (∑ v, G.degree v) ^ 2 ≤ n * (2 * n) * n :=
    hc.trans (Nat.mul_le_mul_right n small)
  rw [G.sum_degrees_eq_twice_card_edges] at hbound
  have hedge : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  rw [hedge]
  nlinarith

theorem exp_bound : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ 3 ≤ ((n : ℝ) ^ 2 * exp (-4 * √(log (n : ℝ)))) ^ 2 := by
  have hlog : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 64)] with n hn
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    norm_num at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlog_nonneg : 0 ≤ log (n : ℝ) := by linarith
  have hsqrt_sq : (√(log (n : ℝ))) ^ 2 = log (n : ℝ) :=
    sq_sqrt hlog_nonneg
  have hsqrt : 8 ≤ √(log (n : ℝ)) := by
    nlinarith [sqrt_nonneg (log (n : ℝ))]
  have hroot : 8 * √(log (n : ℝ)) ≤ log (n : ℝ) := by
    nlinarith [sqrt_nonneg (log (n : ℝ))]
  have hone : (1 : ℝ) ≤ (n : ℝ) * exp (-8 * √(log (n : ℝ))) := by
    calc
      (1 : ℝ) = exp 0 := by rw [exp_zero]
      _ ≤ exp (log (n : ℝ) - 8 * √(log (n : ℝ))) :=
        exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) * exp (-8 * √(log (n : ℝ))) := by
        rw [exp_sub, exp_log hnpos, div_eq_mul_inv, ← exp_neg]
        ring_nf
  have hmul := mul_le_mul_of_nonneg_left hone (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)
  calc
    (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * ((n : ℝ) * exp (-8 * √(log (n : ℝ)))) := by
      simpa using hmul
    _ = ((n : ℝ) ^ 2 * exp (-4 * √(log (n : ℝ)))) ^ 2 := by
      rw [mul_pow, pow_two (exp _), ← exp_add]
      rw [show -4 * √(log (n : ℝ)) + -4 * √(log (n : ℝ)) =
        -8 * √(log (n : ℝ)) by ring]
      ring

theorem compare_bound (asymp : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ 3 ≤ ((n : ℝ) ^ 2 * exp (-4 * √(log (n : ℝ)))) ^ 2) :
    ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ, m ^ 2 ≤ n ^ 3 →
      m ≤ C * max n (3 * ruzsaSzemerediNumberNat n) := by
  obtain ⟨c, hc, big⟩ := ruzsaSzemerediNumberNat_asymptotic_lower_bound.exists_pos
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨N,hN⟩ := (asymp.and big.bound).exists_forall_of_atTop
  have pos : (0 : ℝ) < (C : ℝ) := hc.trans hC
  refine ⟨C,N, by exact_mod_cast pos, ?_⟩
  intro n hn m hm
  obtain ⟨h₁,h₂⟩ := hN n hn
  change ‖(n:ℝ)^2 * exp (-4 * √(log (n:ℝ)))‖ ≤ c * ‖(ruzsaSzemerediNumberNat n : ℝ)‖ at h₂
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h₂
  have upper : (m : ℝ) ≤ C * (ruzsaSzemerediNumberNat n : ℝ) := by
    calc
      (m : ℝ) ≤ (n : ℝ)^2 * exp (-4 * √(log (n:ℝ))) :=
        le_of_sq_le_sq (le_trans (by exact_mod_cast hm) h₁) (by positivity)
      _ ≤ c * (ruzsaSzemerediNumberNat n : ℝ) := h₂
      _ ≤ C * (ruzsaSzemerediNumberNat n : ℝ) :=
        mul_le_mul_of_nonneg_right hC.le (by positivity)
  have hu : m ≤ C * ruzsaSzemerediNumberNat n := by exact_mod_cast upper
  exact hu.trans (Nat.mul_le_mul_left _ (le_trans (by omega) (le_max_right _ _)))

end Cfour

theorem OMA.solution : OMA.R_mo_243358_R1.H1 := by
  classical
  obtain ⟨C, N, hc, upper⟩ := Cfour.compare_bound Cfour.exp_bound
  refine ⟨C, N, hc, ?_⟩
  intro n hn G _ h
  apply upper n hn
  apply Cfour.handshake
  rw [Cfour.square_sum G]
  exact Cfour.rows G h

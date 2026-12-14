import OMAStatements.S_mo_392038

-- Problem: mo-392038 (statement written in this run, statements/mo-392038.lean)
-- Credit: @julianibarz

open scoped BigOperators
open OMA.S_mo_392038
open Finset (univ)

namespace OMA.CollisionProof

theorem mass_swap {b n : ℕ} (p : Fin n → ℝ) (x : Assignment b n)
    (i : Fin b) (j : Fin n) :
    mass p x * p j = mass p (Function.update x i j) * p (x i) := by
  unfold mass
  rw [← Finset.prod_erase_mul univ (fun k => p (x k)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul univ (fun k => p (Function.update x i j k)) (Finset.mem_univ i)]
  have hprod : (∏ k ∈ univ.erase i, p (Function.update x i j k)) =
      ∏ k ∈ univ.erase i, p (x k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod, Function.update_self]
  ring

-- Swapping a sampled bin with the old bin of one ball preserves the product weight.
theorem resample {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1)
    (i : Fin b) (g : Assignment b n → ℝ) :
    (∑ x, mass p x * g x) = ∑ x, ∑ j, mass p x * p j * g (Function.update x i j) := by
  classical
  let swap : Assignment b n × Fin n → Assignment b n × Fin n :=
    fun (x, j) => (Function.update x i j, x i)
  have hswap : Function.Involutive swap := by
    rintro ⟨x, j⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  let e : Assignment b n × Fin n ≃ Assignment b n × Fin n := ⟨swap, swap, hswap, hswap⟩
  have h := Fintype.sum_equiv e
    (fun z => mass p z.1 * p z.2 * g z.1)
    (fun z => mass p z.1 * p z.2 * g (Function.update z.1 i z.2))
    (fun z => by
      rcases z with ⟨x, j⟩
      change mass p x * p j * g x =
        mass p (Function.update x i j) * p (x i) *
          g (Function.update (Function.update x i j) i (x i))
      rw [Function.update_idem, Function.update_eq_self, mass_swap])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_right_comm (mass p x) _ (g x)]
  rw [← Finset.mul_sum, hp, mul_one]

-- Resample both endpoints. The collision indicator keeps only equal new bins.
theorem pair_sum {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1)
    (e : BallPair b) (g : Assignment b n → ℝ) :
    (∑ x : Assignment b n, mass p x * (if x e.1.1 = x e.1.2 then g x else 0)) =
      ∑ x : Assignment b n, ∑ j, mass p x * p j ^ 2 * g (forcePair x e j) := by
  classical
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  let G : Assignment b n → ℝ := fun x => if x e.1.1 = x e.1.2 then g x else 0
  change (∑ x, mass p x * G x) = _
  calc
    (∑ x, mass p x * G x) =
        ∑ x, ∑ k, mass p x * p k * G (Function.update x e.1.2 k) := resample p hp _ _
    _ = ∑ k, p k * ∑ x, mass p x * G (Function.update x e.1.2 k) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro k
      apply Fintype.sum_congr
      intro x
      ring
    _ = ∑ k, p k * ∑ x, ∑ j, mass p x * p j *
        G (Function.update (Function.update x e.1.1 j) e.1.2 k) := by
      simp_rw [resample p hp e.1.1 (fun x => G (Function.update x e.1.2 _))]
    _ = ∑ x : Assignment b n, ∑ j, mass p x * p j ^ 2 * g (forcePair x e j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro x
      apply Fintype.sum_congr
      intro k
      rw [Finset.sum_eq_single k]
      · simp [G, hne, forcePair]
        ring
      · intro j _ hj
        simp [G, hne, hj]
      · simp

theorem incident_bound {b : ℕ} (i : Fin b) :
    (∑ e : BallPair b, ((if e.1.1 = i then 1 else 0) +
      (if e.1.2 = i then 1 else 0) : ℝ)) ≤ 2 * b := by
  classical
  let d : Fin b × Fin b → ℝ :=
    fun z => (if z.1 = i then 1 else 0) + (if z.2 = i then 1 else 0)
  change (∑ e : BallPair b, d e.1) ≤ _
  rw [← Finset.sum_subtype (univ.filter fun z : Fin b × Fin b => z.1 < z.2)
    (by simp) d]
  calc
    _ ≤ ∑ z, d z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro z _ _
      unfold d
      split_ifs <;> norm_num
    _ = 2 * b := by
      rw [Fintype.sum_prod_type]
      simp only [d, Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin,
        Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
      have h : (∑ x : Fin b, ∑ _y : Fin b, if x = i then (1 : ℝ) else 0) = b := by
        rw [Finset.sum_comm]
        simp
      rw [h]
      ring

theorem update_count_bound {b n : ℕ} (x : Assignment b n) (i : Fin b) (j : Fin n) :
    |count (Function.update x i j) - count x| ≤ 2 * b := by
  classical
  unfold count
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum ?_) (incident_bound i)
  intro e _
  by_cases h₁ : e.1.1 = i
  · split_ifs <;> norm_num [h₁]
  by_cases h₂ : e.1.2 = i
  · split_ifs <;> norm_num [h₁, h₂]
  simp [h₁, h₂]

theorem displacement {b n : ℕ} (x : Assignment b n) (e : BallPair b) (j : Fin n) :
    |count (forcePair x e j) - count x| ≤ 4 * b := by
  let y := Function.update x e.1.1 j
  have h₁ := update_count_bound x e.1.1 j
  have h₂ := update_count_bound y e.1.2 j
  change |count y - count x| ≤ _ at h₁
  change |count (forcePair x e j) - count y| ≤ _ at h₂
  calc
    _ = |(count (forcePair x e j) - count y) + (count y - count x)| := by
      congr 1
      ring
    _ ≤ |count (forcePair x e j) - count y| + |count y - count x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem mass_sum {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1) :
    (∑ x : Assignment b n, mass p x) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin b) j => p j)]
  simp [hp]

theorem size_bias_raw {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1)
    (f : ℝ → ℝ) :
    (∑ x : Assignment b n, mass p x * count x * f (count x)) =
      ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
        mass p x * p j ^ 2 * f (count (forcePair x e j)) := by
  classical
  calc
    _ = ∑ x : Assignment b n, ∑ e : BallPair b,
        mass p x * (if x e.1.1 = x e.1.2 then f (count x) else 0) := by
      apply Fintype.sum_congr
      intro x
      simp only [count, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      exact (pair_sum p hp e (fun x => f (count x))).symm

theorem mean_formula {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1) :
    mean (b := b) p = ∑ _e : BallPair b, ∑ j, p j ^ 2 := by
  have h := size_bias_raw (b := b) p hp (fun _ => 1)
  simp only [mul_one] at h
  change mean (b := b) p = _ at h
  simp_rw [← Finset.mul_sum] at h
  rwa [← Finset.sum_mul, mass_sum p hp, one_mul] at h

theorem raw_marginal {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1)
    (x : Assignment b n) :
    (∑ _e : BallPair b, ∑ j, mass p x * p j ^ 2) = mass p x * mean (b := b) p := by
  simp only [mean_formula p hp, Finset.mul_sum]

-- Keep the coupling weights unnormalized here so the bound also holds at zero mean.
theorem variance_bound {b n : ℕ} (p : Fin n → ℝ) (hp : ∑ j, p j = 1)
    (hn : ∀ j, 0 ≤ p j) :
    (∑ x : Assignment b n, mass p x * (count x - mean (b := b) p) ^ 2) ≤
      4 * b * mean (b := b) p := by
  let μ := mean (b := b) p
  change (∑ x : Assignment b n, mass p x * (count x - μ) ^ 2) ≤ 4 * b * μ
  have hm (x : Assignment b n) : 0 ≤ mass p x := Finset.prod_nonneg (fun i _ => hn (x i))
  have htotal : (∑ x : Assignment b n, ∑ _e : BallPair b, ∑ j,
      mass p x * p j ^ 2) = μ := by
    simp_rw [raw_marginal p hp]
    rw [← Finset.sum_mul, mass_sum p hp, one_mul]
  calc
    _ = ∑ x : Assignment b n, mass p x * count x * (count x - μ) := by
      calc
        _ = ∑ x : Assignment b n, (mass p x * count x * (count x - μ) -
            (mass p x * count x * μ - mass p x * μ ^ 2)) := by
          apply Fintype.sum_congr
          intro x
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, mass_sum p hp, one_mul]
          change _ - (μ * μ - μ ^ 2) = _
          ring
    _ = ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
        mass p x * p j ^ 2 * (count (forcePair x e j) - μ) :=
      size_bias_raw p hp (fun z => z - μ)
    _ ≤ ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
        mass p x * p j ^ 2 * ((count x - μ) + 4 * b) := by
      gcongr with x _ e _ j _
      · exact mul_nonneg (hm x) (sq_nonneg _)
      · linarith [(le_abs_self _).trans (displacement x e j)]
    _ = 4 * b * μ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hcenter : (∑ x : Assignment b n, ∑ _e : BallPair b, ∑ j,
          mass p x * p j ^ 2 * (count x - μ)) = 0 := by
        simp_rw [← Finset.sum_mul, raw_marginal p hp]
        calc
          (∑ x : Assignment b n, mass p x * μ * (count x - μ)) =
              (∑ x : Assignment b n, (mass p x * count x - mass p x * μ) * μ) := by
            apply Fintype.sum_congr
            intro x
            ring
          _ = 0 := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
              mass_sum p hp, one_mul]
            change (μ - μ) * μ = 0
            ring
      rw [hcenter, zero_add]
      simp_rw [← Finset.sum_mul]
      rw [htotal, mul_comm]

end OMA.CollisionProof

open OMA.CollisionProof

theorem OMA.solution : type_of% @OMA.S_mo_392038.main := by
  classical
  intro b n p hn hp
  refine ⟨?_, ?_⟩
  · intro hμ
    refine ⟨?_, ?_, displacement⟩
    · intro x
      simp only [couplingMass, div_eq_mul_inv, ← Finset.sum_mul]
      rw [raw_marginal p hp x, mul_assoc, mul_inv_cancel₀ hμ.ne', mul_one]
    · intro f
      rw [size_bias_raw p hp f]
      simp only [couplingMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      field_simp
  · intro t ht
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    refine le_trans ?_ (variance_bound p hp hn)
    unfold deviationMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    have hm : 0 ≤ mass p x := Finset.prod_nonneg (fun i _ => hn (x i))
    split_ifs with hx
    · apply mul_le_mul_of_nonneg_left _ hm
      simpa only [sq_abs] using pow_le_pow_left₀ ht.le hx 2
    · rw [zero_mul]
      positivity

import OMAStatements.S_arxiv_2305_15293

-- Credit: @chaselario
namespace OMA.R_arxiv_2305_15293_R1

open OMA.S_arxiv_2305_15293 Filter Set UpperHalfPlane MatrixGroups
open scoped Topology Classical

/-- Positive root number: the even orthogonal kernel on a single dyadic
weight window, normalized by the length of the whole window. -/
def H1 : Prop := grh → ∀ (n : ℕ), 0 < n → ∀ α A : ℝ,
    1/2 ≤ α → α ≤ 3/4 → 0 ≤ A → cancellation n α A →
    ∀ φ : SchwartzMap ℝ ℝ, (∀ x, φ (-x) = φ x) →
    let σ := min (5/2) (2 + (6-8*α)/(2*(n : ℝ)-1+2*A+4*α)) / n
    tsupport (fourier φ) ⊆ Ioo (-σ) σ →
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.Ioc (K / 2) K,
      if k % 4 = 0 then (4 * Real.pi^2 / ((k : ℝ)-1)) *
        ∑' f : Eigenform k, level (n := n) f φ / symSquareOne f else 0) /
      ((K : ℝ) - ((K / 2 : ℕ) : ℝ))) atTop (𝓝 (determinantTerm n 1 φ / 2))

/-- Negative root number: the odd orthogonal kernel, with the forced
central zero contributing a lower-dimensional determinant. -/
def H2 : Prop := grh → ∀ (n : ℕ), 0 < n → ∀ α A : ℝ,
    1/2 ≤ α → α ≤ 3/4 → 0 ≤ A → cancellation n α A →
    ∀ φ : SchwartzMap ℝ ℝ, (∀ x, φ (-x) = φ x) →
    let σ := min (5/2) (2 + (6-8*α)/(2*(n : ℝ)-1+2*A+4*α)) / n
    tsupport (fourier φ) ⊆ Ioo (-σ) σ →
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.Ioc (K / 2) K,
      if k % 4 = 2 then (4 * Real.pi^2 / ((k : ℝ)-1)) *
        ∑' f : Eigenform k, level (n := n) f φ / symSquareOne f else 0) /
      ((K : ℝ) - ((K / 2 : ℕ) : ℝ))) atTop
      (𝓝 ((determinantTerm n (-1) φ + n * φ 0 * determinantTerm (n-1) (-1) φ) / 2))

/-- A dyadic mean controls every initial mean, not just means along powers
of two. The finite exceptional prefix costs a single additive constant. -/
lemma dyadic_mean (w : ℕ → ℝ) (a : ℝ)
    (h : Tendsto (fun K : ℕ => (∑ k ∈ Finset.Ioc (K / 2) K, w k) /
      ((K : ℝ) - ((K / 2 : ℕ) : ℝ))) atTop (𝓝 a)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.Icc 2 K, w k) / (K : ℝ)) atTop (𝓝 a) := by
  let S (k : ℕ) := ∑ j ∈ Finset.Icc 2 k, w j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h _ (half_pos hε))
  let B := ∑ k ∈ Finset.range (N + 2), |S k - a * k|
  have bound (k : ℕ) : |S k - a * k| ≤ B + ε / 2 * k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < N + 2
      · have hb : |S k - a * k| ≤ B :=
          Finset.single_le_sum (f := fun j => |S j - a * j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)
        exact hb.trans (le_add_of_nonneg_right (by positivity))
      have hlt : k / 2 < k := by omega
      have hpos : 0 < (k : ℝ) - ((k / 2 : ℕ) : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
      have hd := hN k (by omega)
      rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos,
        div_lt_iff₀ hpos] at hd
      have split : S k = S (k / 2) + ∑ j ∈ Finset.Ioc (k / 2) k, w j := by
        have hu : Finset.Icc 2 k = Finset.Icc 2 (k / 2) ∪ Finset.Ioc (k / 2) k := by
          ext j
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          omega
        have dis : Disjoint (Finset.Icc 2 (k / 2)) (Finset.Ioc (k / 2) k) := by
          rw [Finset.disjoint_left]
          intro j hj hj'
          exact (not_lt_of_ge (Finset.mem_Icc.mp hj).2) (Finset.mem_Ioc.mp hj').1
        unfold S
        rw [hu, Finset.sum_union dis]
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (ih (k / 2) hlt), abs_lt.mp hd]
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat B).eventually (gt_mem_nhds (half_pos hε))]
    with k hk hb
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  change dist (S k / (k : ℝ)) a < ε
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [mul_comm (k : ℝ) a]
  have hB := (div_lt_iff₀ hp).mp hb
  linarith [bound k]

/-- At odd weights the action of minus the identity forces the form to
vanish, contradicting the Hecke normalization of its first coefficient. -/
lemma no_odd (k : ℕ) (hk : Odd k) : IsEmpty (Eigenform k) := by
  constructor
  intro f
  have hz : (f.val : ModularForm 𝒮ℒ (k : ℤ)) = 0 :=
    ModularForm.levelOne_odd_weight_eq_zero (by exact_mod_cast hk) _
  have hz' : (f.val : ℍ → ℂ) = 0 :=
    congrArg (fun g : ModularForm 𝒮ℒ (k : ℤ) => (g : ℍ → ℂ)) hz
  have hnormal := f.property.1
  unfold coeff at hnormal
  rw [hz', qExpansion_zero] at hnormal
  simp at hnormal

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_15293.main := by
  intro h₁ h₂ hg n hn α A hlo hhi ha hc φ he σ hs
  have hp := h₁ hg n hn α A hlo hhi ha hc φ he hs
  have hm := h₂ hg n hn α A hlo hhi ha hc φ he hs
  let w (k : ℕ) := (4 * Real.pi^2 / ((k : ℝ)-1)) *
    ∑' f : Eigenform k, level (n := n) f φ / symSquareOne f
  have part (k : ℕ) :
      (if k % 4 = 0 then w k else 0) + (if k % 4 = 2 then w k else 0) = w k := by
    by_cases h0 : k % 4 = 0
    · simp [h0]
    by_cases h2 : k % 4 = 2
    · simp [h2]
    have : IsEmpty (Eigenform k) := no_odd k (by rw [Nat.odd_iff]; omega)
    simp [h0, h2, w]
  apply dyadic_mean w (orthogonal n φ)
  have ht := hp.add hm
  have hid : determinantTerm n 1 φ / 2 +
      (determinantTerm n (-1) φ + n * φ 0 * determinantTerm (n-1) (-1) φ) / 2 =
      orthogonal n φ := by unfold orthogonal; ring
  rw [hid] at ht
  refine ht.congr' (Eventually.of_forall fun K => ?_)
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (fun r : ℝ => r / ((K : ℝ) - ((K / 2 : ℕ) : ℝ)))
    (Finset.sum_congr rfl (fun k _ => part k))

end OMA.R_arxiv_2305_15293_R1

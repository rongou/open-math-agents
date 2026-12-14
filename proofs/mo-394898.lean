import OMAStatements.S_mo_394898

/- Crux. A uniformly convergent return-map disk continues in local C¹ coordinates.
For every n, and every Hausdorff second-countable C¹ manifold M with model Model n,
for every f : Diffeo n M, p q : M, k i : ℕ and backwards : Bool, assume
HyperbolicPeriod f p k and i < k. For every
s : StableDisk (n := n) (returnMap f k backwards) ((f : M → M)^[i] p) q,
write e := chartAt (Model n) q and S := (e : M → Model n) ∘ s.param. Then
  ∃ r > 0, r ≤ s.radius ∧ MapsTo s.param (ball 0 r) e.source ∧
    ∀ ε > 0, ∃ V ∈ 𝓝 p, ∃ b : WhitneyData f,
      ∀ g : Diffeo n M, InWhitneyNeighborhood b g →
      ∀ p' ∈ V, (g : M → M)^[k] p' = p' →
      ∃ T : Model s.dimension → Model n,
        ContDiffOn ℝ 1 T (ball 0 r) ∧ MapsTo T (ball 0 r) e.target ∧
        (∀ x ∈ ball 0 r, ‖T x - S x‖ < ε ∧
          ‖fderiv ℝ T x - fderiv ℝ S x‖ < ε) ∧
        ∀ U ∈ 𝓝 ((g : M → M)^[i] p'), ∀ᶠ m : ℕ in atTop,
          MapsTo ((returnMap g k backwards)^[m] ∘ e.symm ∘ T) (ball 0 r) U.
Here returnMap f k false is f^[k] and returnMap f k true is f.symm^[k].
-/

open Function Set Metric

open OMA.S_mo_394898
open scoped Manifold Topology

namespace OMA

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

private def combineWhitney {f : Diffeo n M} (a b : WhitneyData f) : WhitneyData f where
  K i := Sum.elim a.K b.K (Equiv.natSumNatEquivNat.symm i)
  locallyFinite := (a.locallyFinite.sumElim b.locallyFinite).comp_injective
    Equiv.natSumNatEquivNat.symm.injective
  compact i := by
    cases h : Equiv.natSumNatEquivNat.symm i with
    | inl j => simpa [h] using a.compact j
    | inr j => simpa [h] using b.compact j
  sourceCenter i := Sum.elim a.sourceCenter b.sourceCenter (Equiv.natSumNatEquivNat.symm i)
  targetCenter i := Sum.elim a.targetCenter b.targetCenter (Equiv.natSumNatEquivNat.symm i)
  sourceContains i := by
    cases h : Equiv.natSumNatEquivNat.symm i with
    | inl j => simpa [h] using a.sourceContains j
    | inr j => simpa [h] using b.sourceContains j
  targetContains i := by
    cases h : Equiv.natSumNatEquivNat.symm i with
    | inl j => simpa [h] using a.targetContains j
    | inr j => simpa [h] using b.targetContains j
  ε i := Sum.elim a.ε b.ε (Equiv.natSumNatEquivNat.symm i)
  positive i := by
    cases h : Equiv.natSumNatEquivNat.symm i with
    | inl j => simpa [h] using a.positive j
    | inr j => simpa [h] using b.positive j

private theorem combineWhitney_refines {f g : Diffeo n M} (a b : WhitneyData f)
    (h : InWhitneyNeighborhood (combineWhitney a b) g) :
    InWhitneyNeighborhood a g ∧ InWhitneyNeighborhood b g := by
  constructor
  · intro i
    simpa [combineWhitney] using h (Equiv.natSumNatEquivNat (Sum.inl i))
  · intro i
    simpa [combineWhitney] using h (Equiv.natSumNatEquivNat (Sum.inr i))

end OMA

namespace OMA

section Linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem injective_near_linear [CompleteSpace E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (hL : Injective L) :
    ∃ ε > 0, ∀ A : E →L[ℝ] F, ‖A - L‖ < ε → Injective A := by
  obtain ⟨S, hS⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hL)
  let R : F →L[ℝ] E := S.toContinuousLinearMap
  have hRL : R.comp L = ContinuousLinearMap.id ℝ E := by
    ext x
    exact LinearMap.congr_fun hS x
  let B := ‖R‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro A hA
  have hnear : ‖R.comp (L - A)‖ < 1 := calc
    _ ≤ ‖R‖ * ‖L - A‖ := R.opNorm_comp_le _
    _ ≤ B * ‖L - A‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
    _ < B * B⁻¹ := by rw [norm_sub_rev]; exact mul_lt_mul_of_pos_left hA hB
    _ = 1 := mul_inv_cancel₀ hB.ne'
  have heq : 1 - R.comp (L - A) = R.comp A := by
    rw [ContinuousLinearMap.comp_sub, hRL]
    change (1 : E →L[ℝ] E) - (1 - R.comp A) = R.comp A
    abel
  have hu := isUnit_one_sub_of_norm_lt_one hnear
  rw [heq, ContinuousLinearMap.isUnit_iff_bijective] at hu
  intro x y h
  apply hu.1
  change R (A x) = R (A y)
  rw [h]

private theorem surjective_near_linear [CompleteSpace F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hL : Surjective L) :
    ∃ ε > 0, ∀ A : E →L[ℝ] F, ‖A - L‖ < ε → Surjective A := by
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let B := ‖R‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro A hA
  have hnear : ‖(L - A).comp R‖ < 1 := calc
    _ ≤ ‖L - A‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L - A‖ * B := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (norm_nonneg _)
    _ < B⁻¹ * B := by rw [norm_sub_rev]; exact mul_lt_mul_of_pos_right hA hB
    _ = 1 := inv_mul_cancel₀ hB.ne'
  have heq : 1 - (L - A).comp R = A.comp R := by
    rw [ContinuousLinearMap.sub_comp, hR]
    change (1 : F →L[ℝ] F) - (1 - A.comp R) = A.comp R
    abel
  have hu := isUnit_one_sub_of_norm_lt_one hnear
  rw [heq, ContinuousLinearMap.isUnit_iff_bijective] at hu
  intro y
  obtain ⟨x, hx⟩ := hu.2 y
  exact ⟨R x, hx⟩

private theorem zero_of_close_to_surjective [CompleteSpace F]
    (L : E →L[ℝ] F) (R : F →L[ℝ] E) (hR : L.comp R = ContinuousLinearMap.id ℝ F) :
    ∃ δ > 0, ∀ r > 0, ∃ η > 0, ∀ (f : E → F) (f' : E → E →L[ℝ] F),
      ‖f 0‖ < η →
      (∀ x ∈ closedBall 0 r, HasFDerivAt f (f' x) x ∧ ‖f' x - L‖ < δ) →
      ∃ x ∈ ball 0 r, f x = 0 := by
  let B := ‖R‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := 1 / (2 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro r hr
  let ρ := r / (2 * B)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρB : ρ * B = r / 2 := by dsimp [ρ]; field_simp
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro f f' hf0 hf
  let D := closedBall (0 : F) ρ
  have R_in (x : F) (hx : x ∈ D) : R x ∈ ball 0 r := by
    have hx' : ‖x‖ ≤ ρ := by simpa [D, mem_closedBall, dist_zero_right] using hx
    rw [mem_ball, dist_zero_right]
    calc
      ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
      _ ≤ B * ρ := mul_le_mul (by dsimp [B]; linarith) hx' (norm_nonneg _) hB.le
      _ = r / 2 := by rw [mul_comm, hρB]
      _ < r := by linarith
  let T : F → F := fun x => x - f (R x)
  have T_deriv (x : F) (hx : x ∈ D) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ F - (f' (R x)).comp R) x :=
    (hasFDerivAt_id x).sub
      ((hf (R x) (ball_subset_closedBall (R_in x hx))).1.comp x R.hasFDerivAt)
  have T_bound (x : F) (hx : x ∈ D) :
      ‖ContinuousLinearMap.id ℝ F - (f' (R x)).comp R‖ ≤ 1 / 2 := by
    rw [← hR, ← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖L - f' (R x)‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ * B := mul_le_mul (by
        rw [norm_sub_rev]
        exact (hf (R x) (ball_subset_closedBall (R_in x hx))).2.le)
        (by dsimp [B]; linarith) (norm_nonneg _) hδ.le
      _ = 1 / 2 := by dsimp [δ]; field_simp
  have T_lipschitz {x y : F} (hx : x ∈ D) (hy : y ∈ D) :
      ‖T x - T y‖ ≤ (1 / 2) * ‖x - y‖ :=
    (convex_closedBall (0 : F) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (T_deriv x hx).hasFDerivWithinAt) T_bound hy hx
  have h0 : (0 : F) ∈ D := mem_closedBall_self hρ.le
  have T_in (x : F) (hx : x ∈ D) : T x ∈ D := by
    have hx' : ‖x‖ ≤ ρ := by simpa [D, mem_closedBall, dist_zero_right] using hx
    have ht0 : ‖T 0‖ < ρ / 2 := by
      simpa [T] using hf0
    change T x ∈ closedBall 0 ρ
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖T x‖ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 / 2) * ‖x‖ + ‖T 0‖ := by simpa using add_le_add_right (T_lipschitz hx h0) ‖T 0‖
      _ ≤ ρ := by linarith
  let T' : D → D := fun x => ⟨T x, T_in x x.property⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontract : ContractingWith K T' := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x) (T y) ≤ (1 / 2) * dist (x : F) (y : F)
    rw [dist_eq_norm, dist_eq_norm]
    exact T_lipschitz x.property y.property
  letI : IsClosed D := isClosed_closedBall
  obtain ⟨x, hx, -⟩ := hcontract.exists_fixedPoint ⟨0, h0⟩ (edist_ne_top _ _)
  refine ⟨R x, R_in x x.property, ?_⟩
  have hfix : T (x : F) = x := congrArg Subtype.val hx
  exact sub_eq_self.mp hfix

end Linear
end OMA
namespace OMA

open Function Set Metric Filter
open scoped Topology

section Crossing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private def differenceDerivative (A : E →L[ℝ] G) (B : F →L[ℝ] G) : (E × F) →L[ℝ] G :=
  A.comp (ContinuousLinearMap.fst ℝ E F) - B.comp (ContinuousLinearMap.snd ℝ E F)

private theorem differenceDerivative_surjective (A : E →L[ℝ] G) (B : F →L[ℝ] G) :
    Surjective (differenceDerivative A B) ↔
      A.toLinearMap.range ⊔ B.toLinearMap.range = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro z _
    obtain ⟨⟨a, b⟩, hab⟩ := h z
    exact Submodule.mem_sup.mpr ⟨A a, ⟨a, rfl⟩, B (-b), ⟨-b, rfl⟩,
      by simpa [differenceDerivative, sub_eq_add_neg] using hab⟩
  · intro h z
    have hz : z ∈ A.toLinearMap.range ⊔ B.toLinearMap.range := by rw [h]; trivial
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hz⟩ := Submodule.mem_sup.mp hz
    exact ⟨(a, -b), by simpa [differenceDerivative, sub_eq_add_neg] using hz⟩

private theorem differenceDerivative_bound (A A' : E →L[ℝ] G) (B B' : F →L[ℝ] G) :
    ‖differenceDerivative A' B' - differenceDerivative A B‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
  have heq : differenceDerivative A' B' - differenceDerivative A B =
      differenceDerivative (A' - A) (B' - B) := by
    simp only [differenceDerivative, ContinuousLinearMap.sub_comp]
    abel
  have hfst : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def, le_max_left])
  have hsnd : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def, le_max_right])
  rw [heq, differenceDerivative]
  calc
    _ ≤ ‖(A' - A).comp (ContinuousLinearMap.fst ℝ E F)‖ +
        ‖(B' - B).comp (ContinuousLinearMap.snd ℝ E F)‖ := norm_sub_le _ _
    _ ≤ ‖A' - A‖ * ‖ContinuousLinearMap.fst ℝ E F‖ +
        ‖B' - B‖ * ‖ContinuousLinearMap.snd ℝ E F‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ _ := by
      simpa only [mul_one] using add_le_add
        (mul_le_mul_of_nonneg_left hfst (norm_nonneg (A' - A)))
        (mul_le_mul_of_nonneg_left hsnd (norm_nonneg (B' - B)))

private theorem small_C1_ball {f : E → G} {R η δ : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (ball 0 R)) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ closedBall 0 r,
      x ∈ ball 0 R ∧ ‖f x - f 0‖ < η ∧ ‖fderiv ℝ f x - fderiv ℝ f 0‖ < δ := by
  have h0 : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hdom : ball (0 : E) R ∈ 𝓝 0 := isOpen_ball.mem_nhds h0
  have hcont : ContinuousAt f 0 := (hf.continuousOn 0 h0).continuousAt hdom
  have hderiv : ContinuousAt (fderiv ℝ f) 0 :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl 0 h0).continuousAt hdom
  have hv := hcont.preimage_mem_nhds (ball_mem_nhds (f 0) hη)
  have hd := hderiv.preimage_mem_nhds (ball_mem_nhds (fderiv ℝ f 0) hδ)
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp (inter_mem hdom (inter_mem hv hd))
  refine ⟨r / 2, by positivity, fun x hx => ?_⟩
  have hx' : x ∈ ball 0 r := closedBall_subset_ball (by linarith) hx
  simpa only [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm] using hsmall hx'

private theorem transverse_crossing [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {s : E → G} {u : F → G} {Rₛ Rᵤ : ℝ} (hRₛ : 0 < Rₛ) (hRᵤ : 0 < Rᵤ)
    (hs : ContDiffOn ℝ 1 s (ball 0 Rₛ)) (hu : ContDiffOn ℝ 1 u (ball 0 Rᵤ))
    (hcenter : s 0 = u 0)
    (hsi : Injective (fderiv ℝ s 0)) (hui : Injective (fderiv ℝ u 0))
    (ht : Surjective (differenceDerivative (fderiv ℝ s 0) (fderiv ℝ u 0)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ (s' : E → G) (u' : F → G),
      ContDiffOn ℝ 1 s' (ball 0 Rₛ) → ContDiffOn ℝ 1 u' (ball 0 Rᵤ) →
      (∀ a ∈ ball 0 Rₛ, ‖s' a - s a‖ < ε ∧ ‖fderiv ℝ s' a - fderiv ℝ s a‖ < ε) →
      (∀ b ∈ ball 0 Rᵤ, ‖u' b - u b‖ < ε ∧ ‖fderiv ℝ u' b - fderiv ℝ u b‖ < ε) →
      ∃ a ∈ ball 0 Rₛ, ∃ b ∈ ball 0 Rᵤ,
        s' a = u' b ∧ s' a ∈ ball (s 0) ρ ∧
        Injective (fderiv ℝ s' a) ∧ Injective (fderiv ℝ u' b) ∧
        Surjective (differenceDerivative (fderiv ℝ s' a) (fderiv ℝ u' b)) := by
  let A := fderiv ℝ s 0
  let B := fderiv ℝ u 0
  let L := differenceDerivative A B
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  obtain ⟨δ, hδ, hzero⟩ := zero_of_close_to_surjective L R hR
  obtain ⟨δₛ, hδₛ, hinjs⟩ := injective_near_linear A hsi
  obtain ⟨δᵤ, hδᵤ, hinju⟩ := injective_near_linear B hui
  obtain ⟨δₜ, hδₜ, hsurj⟩ := surjective_near_linear L ht
  let μ := min (min δ δₜ) (min δₛ δᵤ) / 4
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμδ : 4 * μ ≤ δ :=
    calc
      4 * μ = min (min δ δₜ) (min δₛ δᵤ) := by dsimp [μ]; ring
      _ ≤ min δ δₜ := min_le_left _ _
      _ ≤ δ := min_le_left _ _
  have hμt : 4 * μ ≤ δₜ := by
    have h := le_trans (min_le_left (min δ δₜ) (min δₛ δᵤ)) (min_le_right δ δₜ)
    dsimp [μ]
    linarith
  have hμs : 4 * μ ≤ δₛ := by
    have h := le_trans (min_le_right (min δ δₜ) (min δₛ δᵤ)) (min_le_left δₛ δᵤ)
    dsimp [μ]
    linarith
  have hμu : 4 * μ ≤ δᵤ := by
    have h := le_trans (min_le_right (min δ δₜ) (min δₛ δᵤ)) (min_le_right δₛ δᵤ)
    dsimp [μ]
    linarith
  obtain ⟨rₛ, hrₛ, hsmallS⟩ := small_C1_ball hRₛ hs (half_pos hρ) hμ
  obtain ⟨rᵤ, hrᵤ, hsmallU⟩ := small_C1_ball hRᵤ hu (half_pos hρ) hμ
  let r := min rₛ rᵤ
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨η, hη, hget⟩ := hzero r hr
  let ε := min μ (min (η / 2) (ρ / 2))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεμ : ε ≤ μ := min_le_left _ _
  have hεη : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro s' u' hs' hu' hnearS hnearU
  let H : E × F → G := fun ab => s' ab.1 - u' ab.2
  let D : (E × F) → (E × F) →L[ℝ] G :=
    fun ab => differenceDerivative (fderiv ℝ s' ab.1) (fderiv ℝ u' ab.2)
  have h0s := (hnearS 0 (mem_ball_self hRₛ)).1
  have h0u := (hnearU 0 (mem_ball_self hRᵤ)).1
  have H0 : ‖H 0‖ < η := by
    change ‖s' 0 - u' 0‖ < η
    rw [show s' 0 - u' 0 = (s' 0 - s 0) - (u' 0 - u 0) by rw [hcenter]; abel]
    calc
      _ ≤ ‖s' 0 - s 0‖ + ‖u' 0 - u 0‖ := norm_sub_le _ _
      _ < η := by linarith
  have restrictions (ab : E × F) (hab : ab ∈ closedBall 0 r) :
      ab.1 ∈ ball 0 Rₛ ∧ ab.2 ∈ ball 0 Rᵤ ∧
        ‖s ab.1 - s 0‖ < ρ / 2 ∧
        ‖fderiv ℝ s' ab.1 - A‖ < 2 * μ ∧ ‖fderiv ℝ u' ab.2 - B‖ < 2 * μ := by
    have hmax : max ‖ab.1‖ ‖ab.2‖ ≤ r := by
      simpa [mem_closedBall, dist_zero_right, Prod.norm_def] using hab
    have ha : ab.1 ∈ closedBall 0 rₛ := by
      simpa only [mem_closedBall, dist_zero_right] using
        ((le_max_left _ _).trans (hmax.trans (min_le_left rₛ rᵤ)))
    have hb : ab.2 ∈ closedBall 0 rᵤ := by
      simpa only [mem_closedBall, dist_zero_right] using
        ((le_max_right _ _).trans (hmax.trans (min_le_right rₛ rᵤ)))
    obtain ⟨ha', hav, had⟩ := hsmallS _ ha
    obtain ⟨hb', -, hbd⟩ := hsmallU _ hb
    refine ⟨ha', hb', hav, ?_, ?_⟩
    · calc
        _ ≤ ‖fderiv ℝ s' ab.1 - fderiv ℝ s ab.1‖ + ‖fderiv ℝ s ab.1 - A‖ :=
          by simpa only [dist_eq_norm] using
            dist_triangle (fderiv ℝ s' ab.1) (fderiv ℝ s ab.1) A
        _ < 2 * μ := by have h := (hnearS _ ha').2; linarith
    · calc
        _ ≤ ‖fderiv ℝ u' ab.2 - fderiv ℝ u ab.2‖ + ‖fderiv ℝ u ab.2 - B‖ :=
          by simpa only [dist_eq_norm] using
            dist_triangle (fderiv ℝ u' ab.2) (fderiv ℝ u ab.2) B
        _ < 2 * μ := by have h := (hnearU _ hb').2; linarith
  have Hdiff (ab : E × F) (hab : ab ∈ closedBall 0 r) :
      HasFDerivAt H (D ab) ab ∧ ‖D ab - L‖ < δ := by
    obtain ⟨ha, hb, -, hA, hB⟩ := restrictions ab hab
    have hsa := ((hs'.contDiffAt (isOpen_ball.mem_nhds ha)).differentiableAt
      (by decide)).hasFDerivAt
    have hub := ((hu'.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt
      (by decide)).hasFDerivAt
    refine ⟨(hsa.comp ab hasFDerivAt_fst).sub (hub.comp ab hasFDerivAt_snd), ?_⟩
    exact (differenceDerivative_bound A _ B _).trans_lt (by linarith)
  obtain ⟨ab, hab, heq⟩ := hget H D H0 Hdiff
  obtain ⟨ha, hb, hav, hA, hB⟩ := restrictions ab (ball_subset_closedBall hab)
  refine ⟨ab.1, ha, ab.2, hb, sub_eq_zero.mp heq, ?_, hinjs _ (by linarith),
    hinju _ (by linarith), hsurj _ ((differenceDerivative_bound A _ B _).trans_lt (by linarith))⟩
  rw [mem_ball]
  have hnear := (hnearS _ ha).1
  exact (dist_triangle (s' ab.1) (s ab.1) (s 0)).trans_lt (by
    simp only [dist_eq_norm]
    linarith)

end Crossing
end OMA
namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology
open OMA.S_mo_394898

section Charts
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) 1 M]

private theorem chart_regular_at (c x : M) (hx : x ∈ (chartAt (Model n) c).source) :
    ContMDiffAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 (chartAt (Model n) c) x :=
  contMDiffOn_chart.contMDiffAt ((chartAt (Model n) c).open_source.mem_nhds hx)

private theorem chart_symm_regular_at (c : M) (z : Model n)
    (hz : z ∈ (chartAt (Model n) c).target) :
    ContMDiffAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 (chartAt (Model n) c).symm z :=
  contMDiffOn_chart_symm.contMDiffAt ((chartAt (Model n) c).open_target.mem_nhds hz)

private theorem chart_derivative_inverses (c x : M) (hx : x ∈ (chartAt (Model n) c).source) :
    let e := chartAt (Model n) c
    let A := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e x
    let B := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e.symm (e x)
    LeftInverse B A ∧ RightInverse B A := by
  let e := chartAt (Model n) c
  have h₁ : ((e.symm : Model n → M) ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have h₂ : ((e : M → Model n) ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    exact e.right_inv hy
  have hdx := (chart_regular_at c x hx).mdifferentiableAt (by decide)
  have hdy := (chart_symm_regular_at c (e x) (e.map_source hx)).mdifferentiableAt (by decide)
  have hleft :
      mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ((e.symm : Model n → M) ∘ e) x =
        ContinuousLinearMap.id ℝ (Model n) :=
    (h₁.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n))).trans mfderiv_id
  have hright :
      mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ((e : M → Model n) ∘ e.symm) (e x) =
        ContinuousLinearMap.id ℝ (Model n) :=
    (h₂.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n))).trans mfderiv_id
  have hdx' : MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hdx
  rw [mfderiv_comp x hdy hdx] at hleft
  rw [mfderiv_comp (e x) hdx' hdy, e.left_inv hx] at hright
  exact ⟨fun v => DFunLike.congr_fun hleft v, fun v => DFunLike.congr_fun hright v⟩

private theorem differenceDerivative_postcomp_surjective {dₛ dᵤ : ℕ}
    (A : Model dₛ →L[ℝ] Model n) (B : Model dᵤ →L[ℝ] Model n)
    (C : Model n →L[ℝ] Model n) (hC : Surjective C)
    (h : Surjective (differenceDerivative A B)) :
    Surjective (differenceDerivative (C.comp A) (C.comp B)) := by
  convert hC.comp h using 1
  ext ⟨a, b⟩
  simp [differenceDerivative, map_sub]

private theorem disk_chart_regular {F : M → M} {p q : M} (s : StableDisk (n := n) F p q)
    {r : ℝ} (hr : r ≤ s.radius)
    (hm : MapsTo s.param (ball 0 r) (chartAt (Model n) q).source) :
    ContDiffOn ℝ 1 ((chartAt (Model n) q : M → Model n) ∘ s.param) (ball 0 r) :=
  (contMDiffOn_chart.comp (s.regular.mono (ball_subset_ball hr)) hm).contDiffOn

private theorem disk_chart_derivative {F : M → M} {p q : M} (s : StableDisk (n := n) F p q) :
    fderiv ℝ ((chartAt (Model n) q : M → Model n) ∘ s.param) 0 =
      (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (chartAt (Model n) q) q).comp
        (mfderiv (𝓘(ℝ, Model s.dimension)) (𝓘(ℝ, Model n)) s.param 0) := by
  rw [← mfderiv_eq_fderiv]
  have hs := (s.regular.contMDiffAt (ball_mem_nhds 0 s.positive)).mdifferentiableAt (by decide)
  have hchart := (chart_regular_at q q (mem_chart_source (Model n) q)).mdifferentiableAt
    (by decide)
  rw [mfderiv_comp_of_eq (x := 0) hchart hs s.center, s.center]

private theorem disk_from_chart {F : M → M} {p c : M} {d : ℕ} {r : ℝ}
    {t : Model d → Model n} (ht : ContDiffOn ℝ 1 t (ball 0 r))
    (htm : MapsTo t (ball 0 r) (chartAt (Model n) c).target)
    (htconv : ∀ U ∈ 𝓝 p, ∀ᶠ m : ℕ in atTop,
      MapsTo (F^[m] ∘ (chartAt (Model n) c).symm ∘ t) (ball 0 r) U)
    {a : Model d} (ha : a ∈ ball 0 r) (hi : Injective (fderiv ℝ t a)) :
    ∃ s : StableDisk (n := n) F p ((chartAt (Model n) c).symm (t a)),
      s.dimension = d ∧ s.tangent =
        ((mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) (chartAt (Model n) c).symm
          (t a)).comp (fderiv ℝ t a)).toLinearMap.range := by
  let e := chartAt (Model n) c
  let shift : Model d → Model d := fun x => x + a
  let r' := r - ‖a‖
  have hr' : 0 < r' := sub_pos.mpr (by simpa only [mem_ball, dist_zero_right] using ha)
  have hshift : MapsTo shift (ball 0 r') (ball 0 r) := by
    intro x hx
    have h := show ‖x‖ < r' by simpa only [mem_ball, dist_zero_right] using hx
    rw [mem_ball, dist_zero_right]
    exact (norm_add_le x a).trans_lt (by dsimp [r'] at h; linarith)
  have hshiftReg : ContMDiff (𝓘(ℝ, Model d)) (𝓘(ℝ, Model d)) 1 shift :=
    (contDiff_id.add contDiff_const).contMDiff
  have hts := contMDiffOn_chart_symm.comp ht.contMDiffOn htm
  let v : Model d → M := (e.symm : Model n → M) ∘ t ∘ shift
  have hreg : ContMDiffOn (𝓘(ℝ, Model d)) (𝓘(ℝ, Model n)) 1 v (ball 0 r') :=
    hts.comp hshiftReg.contMDiffOn hshift
  have hB := (chart_symm_regular_at c (t a) (htm ha)).mdifferentiableAt (by decide)
  have hT := (ht.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds ha)).mdifferentiableAt (by decide)
  have hA := hshiftReg.contMDiffAt.mdifferentiableAt (x := (0 : Model d)) (by decide)
  have hz : shift 0 = a := zero_add a
  have hderiv :
      mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model n)) v 0 =
        (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e.symm (t a)).comp (fderiv ℝ t a) := by
    change mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model n))
      (((e.symm : Model n → M) ∘ t) ∘ shift) 0 = _
    rw [mfderiv_comp_of_eq (x := 0) (hB.comp a hT) hA hz, hz, mfderiv_comp a hB hT,
      mfderiv_eq_fderiv (f := t), mfderiv_eq_fderiv (f := shift)]
    have hshiftDeriv : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Model d)) 0 :=
      (hasFDerivAt_id (0 : Model d)).add_const a
    rw [hshiftDeriv.fderiv]
    ext v
    rfl
  have hB_inj : Injective (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e.symm (t a)) := by
    have hh := (chart_derivative_inverses c (e.symm (t a)) (e.map_target (htm ha))).2
    rw [e.right_inv (htm ha)] at hh
    exact hh.injective
  refine ⟨{
    dimension := d
    param := v
    radius := r'
    positive := hr'
    center := by change e.symm (t (shift 0)) = _; rw [hz]
    regular := hreg
    injectiveDerivative := by rw [hderiv]; exact hB_inj.comp hi
    converges := ?_
  }, rfl, ?_⟩
  · intro U hU
    exact (htconv U hU).mono (fun m hm x hx => hm (hshift hx))
  · exact congrArg (fun L : Model d →L[ℝ] Model n => L.toLinearMap.range) hderiv

end Charts
end OMA
namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology
open OMA.S_mo_394898

section Jets
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) 1 M]

private def singleWhitney (f : Diffeo n M) (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (chartAt (Model n) a).source)
    (hb : MapsTo f K (chartAt (Model n) b).source)
    (ε : ℝ) (hε : 0 < ε) : WhitneyData f where
  K i := if i = 0 then K else ∅
  locallyFinite := by
    intro x
    refine ⟨univ, Filter.univ_mem, (finite_singleton 0).subset ?_⟩
    intro i hi
    by_contra h
    have hi' : i ≠ 0 := by simpa using h
    simpa [hi'] using hi
  compact i := by by_cases h : i = 0 <;> simp [h, hK]
  sourceCenter _ := a
  targetCenter _ := b
  sourceContains i := by by_cases h : i = 0 <;> simp [h, ha]
  targetContains i := by by_cases h : i = 0 <;> simp [h, hb, mapsTo_empty]
  ε _ := ε
  positive _ := hε

private def whitneyFilter (f : Diffeo n M) (a : M) : Filter (Diffeo n M) where
  sets := {S | ∃ b : WhitneyData f, ∀ g, InWhitneyNeighborhood b g → g ∈ S}
  univ_sets := ⟨singleWhitney f a a ∅ isCompact_empty (empty_subset _) (mapsTo_empty ..)
    1 zero_lt_one, fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨b, hb⟩ h
    exact ⟨b, fun g hg => h (hb g hg)⟩
  inter_sets := by
    rintro S T ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨combineWhitney a b, fun g hg => ?_⟩
    obtain ⟨hga, hgb⟩ := combineWhitney_refines a b hg
    exact ⟨ha g hga, hb g hgb⟩

private noncomputable def coordJet (a b : M) (f : M → M) (x : Model n) :
    Model n × (Model n →L[ℝ] Model n) :=
  let F := (chartAt (Model n) b : M → Model n) ∘ f ∘ (chartAt (Model n) a).symm
  (F x, fderiv ℝ F x)

private theorem coordJet_contDiffAt (a b : M) (f : M → M) (hf : ContMDiff
    (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 f) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : f ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    ContDiffAt ℝ 1 ((chartAt (Model n) b : M → Model n) ∘ f ∘ (chartAt (Model n) a).symm) x :=
  ((chart_regular_at b _ hy).comp x (hf.contMDiffAt.comp x
    (chart_symm_regular_at a x hx))).contDiffAt

private theorem coordJet_continuousAt (a b : M) (f : M → M) (hf : ContMDiff
    (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 f) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : f ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    ContinuousAt (coordJet a b f) x := by
  have hs := coordJet_contDiffAt a b f hf hx hy
  exact hs.continuousAt.prodMk (hs.continuousAt_fderiv (by decide))

private theorem coordJet_one_tendsto (f : Diffeo n M) (a b : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : f ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ (𝓝 x)
    Tendsto (fun v : Diffeo n M × Model n => coordJet a b v.1 v.2) l
      (𝓝 (coordJet a b f x)) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
        v.1 ((chartAt (Model n) a).symm v.2) ∈ (chartAt (Model n) b).source := by
  let φ := chartAt (Model n) a
  let ψ := chartAt (Model n) b
  let l := (whitneyFilter f a) ×ˢ (𝓝 x)
  have hs : ContinuousAt (fun z => f (φ.symm z)) x :=
    f.continuous.continuousAt.comp (φ.symm.continuousAt hx)
  have hD : φ.target ∩ (fun z => f (φ.symm z)) ⁻¹' ψ.source ∈ 𝓝 x :=
    inter_mem (φ.open_target.mem_nhds hx) (hs.preimage_mem_nhds (ψ.open_source.mem_nhds hy))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD
  have hc : closedBall x (r / 2) ⊆ φ.target ∩ (fun z => f (φ.symm z)) ⁻¹' ψ.source :=
    (closedBall_subset_ball (by linarith)).trans hball
  let K := φ.symm '' closedBall x (r / 2)
  have hK : IsCompact K := (isCompact_closedBall x (r / 2)).image_of_continuousOn
    (φ.symm.continuousOn.mono (fun _ hz => (hc hz).1))
  have hKa : K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hc hz).1
  have hKb : MapsTo f K ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hc hz).2
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ v : Diffeo n M × Model n in l,
        v.2 ∈ φ.target ∧ v.1 (φ.symm v.2) ∈ ψ.source ∧
          dist (coordJet a b v.1 v.2) (coordJet a b f v.2) < ε := by
    let test := singleWhitney f a b K hK hKa hKb ε hε
    have htest : {g | InWhitneyNeighborhood test g} ∈ whitneyFilter f a :=
      ⟨test, fun _ hg => hg⟩
    have hv : {g | InWhitneyNeighborhood test g} ×ˢ closedBall x (r / 2) ∈ l :=
      Filter.prod_mem_prod htest (closedBall_mem_nhds _ (half_pos hr))
    filter_upwards [hv] with v hv
    have hz := (hc hv.2).1
    have hg := hv.1 0
    have hvals := hg.2 (φ.symm v.2) (show φ.symm v.2 ∈ test.K 0 from
      by simpa [test, singleWhitney, K] using (mem_image_of_mem φ.symm hv.2))
    refine ⟨hz, hg.1 ?_, ?_⟩
    · simpa [test, singleWhitney, K] using (mem_image_of_mem φ.symm hv.2)
    · change dist (ψ (v.1 (φ.symm v.2))) (ψ (f (φ.symm v.2))) < ε ∧
        dist (fderiv ℝ (ψ ∘ v.1 ∘ φ.symm) (φ (φ.symm v.2)))
          (fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ (φ.symm v.2))) < ε at hvals
      rw [φ.right_inv hz] at hvals
      simpa only [coordJet, Prod.dist_eq, max_lt_iff, comp_apply] using hvals
  refine ⟨?_, (hnear 1 zero_lt_one).mono (fun _ h => ⟨h.1, h.2.1⟩)⟩
  have hf : Tendsto (fun v : Diffeo n M × Model n => coordJet a b f v.2)
      l (𝓝 (coordJet a b f x)) :=
    (coordJet_continuousAt a b f f.contMDiff hx hy).tendsto.comp tendsto_snd
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hnear (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε)] with v hv hfv
  exact (dist_triangle _ (coordJet a b f v.2) _).trans_lt (by linarith [hv.2.2])

private theorem coordJet_comp (a b c : M) (F G : M → M)
    (hF : ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 F)
    (hG : ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 G)
    {x : Model n} (hx : x ∈ (chartAt (Model n) a).target)
    (hy : F ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source)
    (hz : G (F ((chartAt (Model n) a).symm x)) ∈ (chartAt (Model n) c).source) :
    let A := coordJet a b F x
    let B := coordJet b c G A.1
    coordJet a c (G ∘ F) x = (B.1, B.2.comp A.2) := by
  let φ := chartAt (Model n) a
  let ψ := chartAt (Model n) b
  let χ := chartAt (Model n) c
  let A := (ψ : M → Model n) ∘ F ∘ φ.symm
  let B := (χ : M → Model n) ∘ G ∘ ψ.symm
  have hmid : ψ.symm (A x) = F (φ.symm x) := ψ.left_inv hy
  have hz' : G (ψ.symm (A x)) ∈ χ.source := by rw [hmid]; exact hz
  have hA := ((coordJet_contDiffAt a b F hF hx hy).differentiableAt
    (by decide)).hasFDerivAt
  have hB := ((coordJet_contDiffAt b c G hG (ψ.map_source hy) hz').differentiableAt
    (by decide)).hasFDerivAt
  have h := hB.comp x hA
  have heq : ((χ : M → Model n) ∘ (G ∘ F) ∘ φ.symm) =ᶠ[𝓝 x] B ∘ A := by
    have hFφ : ContinuousAt (fun z => F (φ.symm z)) x :=
      hF.continuous.continuousAt.comp (φ.symm.continuousAt hx)
    filter_upwards [hFφ.preimage_mem_nhds (ψ.open_source.mem_nhds hy)] with z hz'
    change χ (G (F (φ.symm z))) = χ (G (ψ.symm (ψ (F (φ.symm z)))))
    rw [ψ.left_inv hz']
  refine Prod.ext ?_ (h.congr_of_eventuallyEq heq).fderiv
  exact heq.eq_of_nhds

private theorem coordJet_family_iterate_tendsto (f : Diffeo n M)
    (F : Diffeo n M → Diffeo n M)
    (hstep : ∀ (c d : M) (z : Model n), z ∈ (chartAt (Model n) c).target →
      F f ((chartAt (Model n) c).symm z) ∈ (chartAt (Model n) d).source →
      let l := (whitneyFilter f c) ×ˢ 𝓝 z
      Tendsto (fun v : Diffeo n M × Model n => coordJet c d (F v.1) v.2) l
        (𝓝 (coordJet c d (F f) z)) ∧
      ∀ᶠ v : Diffeo n M × Model n in l,
        v.2 ∈ (chartAt (Model n) c).target ∧
          F v.1 ((chartAt (Model n) c).symm v.2) ∈ (chartAt (Model n) d).source) (a b : M) (k : ℕ)
    {x : Model n} (hx : x ∈ (chartAt (Model n) a).target)
    (hy : (F f : M → M)^[k] ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ (𝓝 x)
    Tendsto (fun v : Diffeo n M × Model n => coordJet a b ((F v.1 : M → M)^[k]) v.2) l
      (𝓝 (coordJet a b ((F f : M → M)^[k]) x)) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
        (F v.1 : M → M)^[k] ((chartAt (Model n) a).symm v.2) ∈ (chartAt (Model n) b).source := by
  let φ := chartAt (Model n) a
  let l := (whitneyFilter f a) ×ˢ (𝓝 x)
  induction k generalizing b with
  | zero =>
    simp only [iterate_zero] at hy ⊢
    refine ⟨(coordJet_continuousAt a b id contMDiff_id hx hy).tendsto.comp tendsto_snd,
      ?_⟩
    have hset : φ.target ∩ φ.symm ⁻¹' (chartAt (Model n) b).source ∈ 𝓝 x :=
      inter_mem (φ.open_target.mem_nhds hx) ((φ.symm.continuousAt hx).preimage_mem_nhds
        ((chartAt (Model n) b).open_source.mem_nhds hy))
    exact tendsto_snd.eventually hset
  | succ k ih =>
    let c := (F f : M → M)^[k] (φ.symm x)
    let ψ := chartAt (Model n) c
    let A (v : Diffeo n M × Model n) := coordJet a c ((F v.1 : M → M)^[k]) v.2
    let A₀ := coordJet a c ((F f : M → M)^[k]) x
    let B (v : Diffeo n M × Model n) := coordJet c b (F v.1) (A v).1
    let B₀ := coordJet c b (F f) A₀.1
    have hc : c ∈ ψ.source := mem_chart_source (Model n) c
    have hA₀ : A₀.1 = ψ c := rfl
    have hmid : ψ.symm A₀.1 = c := ψ.left_inv hc
    have hlast : F f (ψ.symm A₀.1) ∈ (chartAt (Model n) b).source := by
      rw [hmid]
      simpa only [c, iterate_succ_apply'] using hy
    obtain ⟨hA, hAe⟩ := ih c hc
    have hA' : Tendsto A l (𝓝 A₀) := hA
    obtain ⟨hnext, hstepe⟩ := hstep c b A₀.1
      (show A₀.1 ∈ ψ.target from ψ.map_source hc) hlast
    have hsub : Tendsto (fun v : Diffeo n M × Model n => (v.1, (A v).1))
        l ((whitneyFilter f c) ×ˢ (𝓝 A₀.1)) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto A₀).comp hA')
    have hB : Tendsto B l (𝓝 B₀) := hnext.comp hsub
    have hgood : ∀ᶠ v : Diffeo n M × Model n in l,
        v.2 ∈ φ.target ∧ (F v.1 : M → M)^[k] (φ.symm v.2) ∈ ψ.source ∧
          (F v.1 : M → M)^[k + 1] (φ.symm v.2) ∈ (chartAt (Model n) b).source := by
      filter_upwards [hAe, hsub.eventually hstepe] with v hv hv'
      refine ⟨hv.1, hv.2, ?_⟩
      have hz := hv'.2
      change F v.1 (ψ.symm (ψ ((F v.1 : M → M)^[k] (φ.symm v.2)))) ∈ _ at hz
      rw [ψ.left_inv hv.2] at hz
      simpa only [iterate_succ_apply'] using hz
    have hgood₀ : coordJet a b ((F f : M → M)^[k + 1]) x =
        (B₀.1, B₀.2.comp A₀.2) := by
      rw [iterate_succ']
      exact coordJet_comp a c b _ _ ((F f).contMDiff.iterate k) (F f).contMDiff hx hc
        (by simpa only [iterate_succ_apply'] using hy)
    have hgood' : (fun v : Diffeo n M × Model n => coordJet a b ((F v.1 : M → M)^[k + 1]) v.2)
        =ᶠ[l] fun v => ((B v).1, (B v).2.comp (A v).2) := by
      filter_upwards [hgood] with v hv
      rw [iterate_succ']
      exact coordJet_comp a c b _ _ ((F v.1).contMDiff.iterate k) (F v.1).contMDiff hv.1 hv.2.1
        (by simpa only [iterate_succ_apply'] using hv.2.2)
    refine ⟨?_, hgood.mono (fun _ h => ⟨h.1, h.2.2⟩)⟩
    rw [hgood₀]
    apply Tendsto.congr' hgood'.symm
    have hprod := hB.prodMk_nhds hA'
    have hcont : Continuous (fun z :
        (Model n × (Model n →L[ℝ] Model n)) × (Model n × (Model n →L[ℝ] Model n)) =>
        (z.1.1, z.1.2.comp z.2.2)) := by fun_prop
    exact (hcont.tendsto (B₀, A₀)).comp hprod

private theorem coordJet_iterate_tendsto (f : Diffeo n M) (a b : M) (k : ℕ)
    {x : Model n} (hx : x ∈ (chartAt (Model n) a).target)
    (hy : (f : M → M)^[k] ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ (𝓝 x)
    Tendsto (fun v : Diffeo n M × Model n => coordJet a b ((v.1 : M → M)^[k]) v.2) l
      (𝓝 (coordJet a b ((f : M → M)^[k]) x)) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
        (v.1 : M → M)^[k] ((chartAt (Model n) a).symm v.2) ∈ (chartAt (Model n) b).source :=
  coordJet_family_iterate_tendsto f id (fun c d _ hs ht => coordJet_one_tendsto f c d hs ht)
    a b k hx hy

end Jets
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology
open OMA.S_mo_394898

section UniformJets

private theorem eventually_forall_of_compact {X A : Type*} [TopologicalSpace X]
    {l : Filter A} {K : Set X} (hK : IsCompact K) {P : A × X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ (𝓝 x), P z) :
    ∀ᶠ a in l, ∀ x ∈ K, P (a, x) := by
  classical
  have hrect : ∀ x : K, ∃ G ∈ l, ∃ V ∈ 𝓝 (x : X),
      G ×ˢ V ⊆ {z | P z} := fun x => Filter.mem_prod_iff.mp (h x x.2)
  choose G hG V hV hsub using hrect
  let U (x : X) := if hx : x ∈ K then V ⟨x, hx⟩ else ∅
  have hU : ∀ x ∈ K, U x ∈ 𝓝 x := by
    intro x hx
    simpa only [U, dif_pos hx] using hV ⟨x, hx⟩
  obtain ⟨s, hs, hcover⟩ := hK.elim_nhds_subcover U hU
  have hgood : ∀ᶠ a in l, ∀ x : s, a ∈ G ⟨x, hs x x.2⟩ := by
    exact Filter.eventually_all.mpr (fun x => hG ⟨x, hs x x.2⟩)
  filter_upwards [hgood] with a ha x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  exact hsub ⟨y, hs y hy⟩ ⟨ha ⟨y, hy⟩, by simpa only [U, dif_pos (hs y hy)] using hxy⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) 1 M]

private theorem coordJet_family_iterate_uniform (f : Diffeo n M) (F : Diffeo n M → Diffeo n M)
    (hstep : ∀ (c d : M) (z : Model n), z ∈ (chartAt (Model n) c).target →
      F f ((chartAt (Model n) c).symm z) ∈ (chartAt (Model n) d).source →
      let l := (whitneyFilter f c) ×ˢ 𝓝 z
      Tendsto (fun v : Diffeo n M × Model n => coordJet c d (F v.1) v.2) l
        (𝓝 (coordJet c d (F f) z)) ∧
      ∀ᶠ v : Diffeo n M × Model n in l,
        v.2 ∈ (chartAt (Model n) c).target ∧
          F v.1 ((chartAt (Model n) c).symm v.2) ∈ (chartAt (Model n) d).source) (a b : M) (k : ℕ)
    {K : Set (Model n)} (hK : IsCompact K)
    (ha : K ⊆ (chartAt (Model n) a).target)
    (hb : MapsTo (((F f : M → M)^[k]) ∘ (chartAt (Model n) a).symm) K
      (chartAt (Model n) b).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : Diffeo n M in whitneyFilter f a, ∀ x ∈ K,
      (F g : M → M)^[k] ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source ∧
      dist (coordJet a b ((F g : M → M)^[k]) x) (coordJet a b ((F f : M → M)^[k]) x) < ε := by
  refine eventually_forall_of_compact hK (l := whitneyFilter f a)
    (P := fun z =>
      (F z.1 : M → M)^[k] ((chartAt (Model n) a).symm z.2) ∈ (chartAt (Model n) b).source ∧
      dist (coordJet a b ((F z.1 : M → M)^[k]) z.2)
        (coordJet a b ((F f : M → M)^[k]) z.2) < ε) ?_
  intro x hx
  obtain ⟨ht, he⟩ := coordJet_family_iterate_tendsto f F hstep a b k (ha hx) (hb hx)
  have hf := (coordJet_continuousAt a b _ ((F f).contMDiff.iterate k) (ha hx) (hb hx)).tendsto
  have hd := ht.dist (hf.comp tendsto_snd)
  rw [dist_self] at hd
  filter_upwards [he, hd.eventually (gt_mem_nhds hε)] with z hz hz'
  exact ⟨hz.2, hz'⟩

private theorem coordJet_iterate_uniform (f : Diffeo n M) (a b : M) (k : ℕ)
    {K : Set (Model n)} (hK : IsCompact K)
    (ha : K ⊆ (chartAt (Model n) a).target)
    (hb : MapsTo (((f : M → M)^[k]) ∘ (chartAt (Model n) a).symm) K
      (chartAt (Model n) b).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : Diffeo n M in whitneyFilter f a, ∀ x ∈ K,
      (g : M → M)^[k] ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source ∧
      dist (coordJet a b ((g : M → M)^[k]) x) (coordJet a b ((f : M → M)^[k]) x) < ε :=
  coordJet_family_iterate_uniform f id (fun c d _ hs ht => coordJet_one_tendsto f c d hs ht)
    a b k hK ha hb hε

end UniformJets
end OMA
namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology
open OMA.S_mo_394898

section Spectrum
variable {n : ℕ}

private def RootFree (A : Model n →L[ℝ] Model n) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → A.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) z ≠ 0

private theorem continuous_charpoly_eval :
    Continuous (fun v : (Model n →L[ℝ] Model n) × ℂ =>
      v.1.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) v.2) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let mat (A : Model n →L[ℝ] Model n) : Matrix (Fin n) (Fin n) ℂ :=
    ((LinearMap.toMatrix b b) A.toLinearMap).map (algebraMap ℝ ℂ)
  have heval (v : (Model n →L[ℝ] Model n) × ℂ) :
      v.1.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) v.2 =
        (Matrix.scalar (Fin n) v.2 - mat v.1).det := by
    rw [← LinearMap.charpoly_toMatrix _ b, ← Polynomial.eval_map, ← Matrix.charpoly_map,
      Matrix.eval_charpoly]
  have hmat : Continuous mat := by
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    simp only [mat, Matrix.map_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    change Continuous (fun A : Model n →L[ℝ] Model n => Complex.ofReal (b.coord i (A (b j))))
    exact Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp
      ((ContinuousLinearMap.apply ℝ (Model n)) (b j)).continuous)
  have hscalar : Continuous (fun z : ℂ => Matrix.scalar (Fin n) z) := by
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    by_cases h : i = j
    · subst j
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_pos rfl]
      exact continuous_id
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply, h, if_false]
      exact continuous_const
  simp only [heval]
  have h := (hscalar.comp continuous_snd).sub (hmat.comp continuous_fst)
  fun_prop

private theorem rootFree_mem_nhds (A : Model n →L[ℝ] Model n) (hA : RootFree A) :
    {B | RootFree B} ∈ 𝓝 A := by
  let S := sphere (0 : ℂ) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Bad : Set ((Model n →L[ℝ] Model n) × S) :=
    {v | v.1.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) (v.2 : ℂ) = 0}
  have hc : IsClosed Bad :=
    isClosed_eq (continuous_charpoly_eval.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hopen : IsOpen (Prod.fst '' Bad)ᶜ := (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl
  have hnot : A ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨⟨B, z⟩, hz, rfl⟩
    exact hA z (by simpa only [S, mem_sphere, dist_zero_right] using z.property) hz
  refine mem_of_superset (hopen.mem_nhds hnot) (fun B hB z hz hzero => hB ?_)
  exact ⟨(B, ⟨z, by simpa only [S, mem_sphere, dist_zero_right] using hz⟩), hzero, rfl⟩

private theorem sub_id_surj (A : Model n →L[ℝ] Model n) (hA : RootFree A) :
    Surjective (A - ContinuousLinearMap.id ℝ (Model n)) := by
  have hv : A.toLinearMap.charpoly.eval 1 ≠ 0 := by
    intro hzero
    apply hA 1 norm_one
    rw [← map_one (algebraMap ℝ ℂ), Polynomial.eval₂_at_apply, hzero, map_zero]
  have hd : LinearMap.det (1 - A.toLinearMap) ≠ 0 := by
    simpa only [LinearMap.eval_charpoly, map_one] using hv
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  intro y
  let x := (↑u⁻¹ : Module.End ℝ (Model n)) (-y)
  have hx : (1 - A.toLinearMap) x = -y := by
    rw [← hu]
    exact LinearMap.congr_fun (Units.mul_inv u) (-y)
  refine ⟨x, ?_⟩
  change x - A x = -y at hx
  change A x - x = y
  simpa only [neg_sub, neg_neg] using congrArg Neg.neg hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) 1 M]

private theorem coordJet_charpoly_fixed (a x : M) (F : M → M)
    (hF : ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 F)
    (hx : x ∈ (chartAt (Model n) a).source) (hfix : F x = x) :
    let D : Model n →L[ℝ] Model n := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) F x
    (coordJet a a F ((chartAt (Model n) a) x)).2.toLinearMap.charpoly = D.toLinearMap.charpoly := by
  let φ := chartAt (Model n) a
  let A : Model n →L[ℝ] Model n := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) φ x
  let B : Model n →L[ℝ] Model n := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) φ.symm (φ x)
  let D : Model n →L[ℝ] Model n := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) F x
  change (coordJet a a F (φ x)).2.toLinearMap.charpoly = D.toLinearMap.charpoly
  obtain ⟨hAB, hBA⟩ := chart_derivative_inverses a x hx
  let e : Model n ≃ₗ[ℝ] Model n := LinearEquiv.ofBijective A.toLinearMap
    ⟨hAB.injective, hBA.surjective⟩
  have hB (v : Model n) : e.symm v = B v :=
    e.injective ((e.apply_symm_apply v).trans (hBA v).symm)
  have hd : (coordJet a a F (φ x)).2 = A.comp (D.comp B) := by
    change fderiv ℝ ((φ : M → Model n) ∘ F ∘ φ.symm) (φ x) = _
    rw [← mfderiv_eq_fderiv]
    have hψ := (chart_symm_regular_at a (φ x) (φ.map_source hx)).mdifferentiableAt (by decide)
    have hFx := (hF.contMDiffAt (x := φ.symm (φ x))).mdifferentiableAt (by decide)
    have hpoint : (F ∘ φ.symm) (φ x) = x := by
      change F (φ.symm (φ x)) = x
      rw [φ.left_inv hx, hfix]
    have hφ : MDifferentiableAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) φ
        ((F ∘ φ.symm) (φ x)) := by
      rw [hpoint]
      exact (chart_regular_at a x hx).mdifferentiableAt (by decide)
    rw [mfderiv_comp (φ x) hφ (hFx.comp _ hψ), mfderiv_comp (φ x) hFx hψ]
    change
      (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) φ ((F ∘ φ.symm) (φ x))).comp
        ((mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) F (φ.symm (φ x))).comp B) = _
    rw [hpoint, φ.left_inv hx]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have heq : (A.comp (D.comp B)).toLinearMap = e.conj D.toLinearMap := by
    rw [LinearEquiv.conj_apply]
    apply LinearMap.ext
    intro v
    change A (D (B v)) = A (D (e.symm v))
    rw [hB]
  rw [hd, heq, LinearEquiv.charpoly_conj]

end Spectrum
end OMA
namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology
open OMA.S_mo_394898

section Period
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [T2Space M] [IsManifold (𝓘(ℝ, Model n)) 1 M]

private theorem iterate_eval_tendsto (f : Diffeo n M) (p : M) (k : ℕ) :
    let φ := chartAt (Model n) p
    Tendsto (fun v : Diffeo n M × Model n => (v.1 : M → M)^[k] (φ.symm v.2))
      ((whitneyFilter f p) ×ˢ (𝓝 (φ p))) (𝓝 ((f : M → M)^[k] p)) := by
  let φ := chartAt (Model n) p
  let x := φ p
  let b := (f : M → M)^[k] p
  let ψ := chartAt (Model n) b
  have hp := mem_chart_source (Model n) p
  have hb := mem_chart_source (Model n) b
  have hleft := φ.left_inv hp
  obtain ⟨h, he⟩ := coordJet_iterate_tendsto f p b k (φ.map_source hp)
    (show (f : M → M)^[k] (φ.symm x) ∈ ψ.source by rw [hleft]; exact hb)
  have hval : Tendsto (fun v : Diffeo n M × Model n => ψ ((v.1 : M → M)^[k] (φ.symm v.2)))
      ((whitneyFilter f p) ×ˢ (𝓝 x)) (𝓝 (ψ b)) := by
    have h' := (continuous_fst.tendsto _).comp h
    change Tendsto _ _ (𝓝 (ψ ((f : M → M)^[k] (φ.symm x)))) at h'
    rw [hleft] at h'
    exact h'
  have ht := (ψ.symm.continuousAt (ψ.map_source hb)).tendsto.comp hval
  rw [ψ.left_inv hb] at ht
  refine ht.congr' ?_
  filter_upwards [he] with v hv
  exact ψ.left_inv hv.2

private theorem continue_period
    (f : Diffeo n M) (p q : M) (k : ℕ) (hp : HyperbolicPeriod f p k)
    (hq : q ∉ PeriodicOrbit f p k) :
    ∃ W ∈ 𝓝 q, ∀ V ∈ 𝓝 p, ∃ b : WhitneyData f,
      ∀ g : Diffeo n M, InWhitneyNeighborhood b g →
        ∃ p' ∈ V, HyperbolicPeriod g p' k ∧ Disjoint W (PeriodicOrbit g p' k) := by
  have hsep (i : Fin k) : ∃ U O : Set M, IsOpen U ∧ IsOpen O ∧ q ∈ U ∧
      (f : M → M)^[i.val] p ∈ O ∧ Disjoint U O :=
    t2_separation (fun h => hq ⟨i.val, i.isLt, h.symm⟩)
  choose U O hU hO hqU hfo hd using hsep
  let W : Set M := ⋂ i, U i
  have hW : W ∈ 𝓝 q := iInter_mem.mpr (fun i => (hU i).mem_nhds (hqU i))
  refine ⟨W, hW, ?_⟩
  intro V hV
  let φ := chartAt (Model n) p
  let x := φ p
  let l := (whitneyFilter f p) ×ˢ (𝓝 x)
  have hsource := mem_chart_source (Model n) p
  have htarget := φ.map_source hsource
  have hleft := φ.left_inv hsource
  have hfix := hp.2.1
  let J (g : Diffeo n M) := coordJet (n := n) p p ((g : M → M)^[k])
  let A := (J f x).2
  have hA : RootFree A := by
    intro z hz
    change (J f x).2.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) z ≠ 0
    rw [coordJet_charpoly_fixed p p _ (f.contMDiff.iterate k) hsource hfix]
    exact hp.2.2.2 z hz
  let L := A - ContinuousLinearMap.id ℝ (Model n)
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (sub_id_surj A hA))
  obtain ⟨δ, hδ, hzero⟩ := zero_of_close_to_surjective L R hR
  obtain ⟨hJ, hJdom⟩ := coordJet_iterate_tendsto f p p k htarget
    (show (f : M → M)^[k] (φ.symm x) ∈ φ.source by rw [hleft, hfix]; exact hsource)
  have hD : Tendsto (fun v : Diffeo n M × Model n => (J v.1 v.2).2) l (𝓝 A) :=
    (continuous_snd.tendsto _).comp hJ
  have heD : ∀ᶠ v : Diffeo n M × Model n in l, ‖(J v.1 v.2).2 - A‖ < δ ∧
      RootFree (J v.1 v.2).2 := by
    filter_upwards [Metric.tendsto_nhds.mp hD δ hδ, hD.eventually (rootFree_mem_nhds A hA)]
      with v hd hr
    exact ⟨by simpa only [dist_eq_norm] using hd, hr⟩
  have hV' : φ.symm ⁻¹' V ∈ 𝓝 x :=
    (φ.symm.continuousAt htarget).preimage_mem_nhds (by simpa only [hleft] using hV)
  have heV : ∀ᶠ v : Diffeo n M × Model n in l, φ.symm v.2 ∈ V :=
    tendsto_snd.eventually hV'
  have htime : ∀ᶠ v : Diffeo n M × Model n in l,
      ∀ i : Fin k, (v.1 : M → M)^[i.val] (φ.symm v.2) ∈ O i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (iterate_eval_tendsto f p i.val).eventually ((hO i).mem_nhds (hfo i))
  have hleast : ∀ᶠ v : Diffeo n M × Model n in l,
      ∀ i : Fin k, 0 < i.val → (v.1 : M → M)^[i.val] (φ.symm v.2) ≠ φ.symm v.2 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : 0 < i.val
    · have ht := (iterate_eval_tendsto f p i.val).prodMk_nhds (iterate_eval_tendsto f p 0)
      have hop : IsOpen {ab : M × M | ab.1 ≠ ab.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      have hv := ht.eventually (hop.mem_nhds (hp.2.2.1 i.val hi i.isLt))
      exact hv.mono (fun v hv _ => hv)
    · exact Eventually.of_forall (fun _ h => (hi h).elim)
  have hall := hJdom.and (heV.and (heD.and (htime.and hleast)))
  obtain ⟨G, hG, N, hN, hin⟩ := Filter.mem_prod_iff.mp hall
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hclosed : closedBall (0 : Model n) r' ⊆ (fun y => x + y) ⁻¹' N := by
    intro y hy
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hy' : ‖y‖ ≤ r' := by simpa only [mem_closedBall, dist_zero_right] using hy
    exact hy'.trans_lt (by dsimp [r']; linarith)
  obtain ⟨η, hη, hroot⟩ := hzero r' hr'
  have hval : Tendsto (fun g : Diffeo n M => (J g x).1) (whitneyFilter f p) (𝓝 x) := by
    have h := (continuous_fst.tendsto _).comp (hJ.comp (tendsto_id.prodMk tendsto_const_nhds))
    have hfx : (J f x).1 = x := by
      change φ ((f : M → M)^[k] (φ.symm x)) = x
      rw [hleft, hfix]
    change Tendsto (fun g => (J g x).1) (whitneyFilter f p) (𝓝 (J f x).1) at h
    rwa [hfx] at h
  have hsmall := Metric.tendsto_nhds.mp hval η hη
  obtain ⟨b, hb⟩ := Filter.inter_mem hG hsmall
  refine ⟨b, fun g hg => ?_⟩
  have hgG : g ∈ G := (hb g hg).1
  let H : Model n → Model n := fun y => (J g (x + y)).1 - (x + y)
  let H' : Model n → Model n →L[ℝ] Model n :=
    fun y => (J g (x + y)).2 - ContinuousLinearMap.id ℝ (Model n)
  have H0 : ‖H 0‖ < η := by
    have hv := (hb g hg).2
    change dist (J g x).1 x < η at hv
    simpa only [H, add_zero, dist_eq_norm] using hv
  have Hderiv (y : Model n) (hy : y ∈ closedBall 0 r') :
      HasFDerivAt H (H' y) y ∧ ‖H' y - L‖ < δ := by
    have hyN : x + y ∈ N := hclosed hy
    obtain ⟨⟨hs, ht⟩, -, ⟨hd, -⟩, -, -⟩ := hin (show (g, x + y) ∈ G ×ˢ N from ⟨hgG, hyN⟩)
    have hdiff := ((coordJet_contDiffAt p p _ (g.contMDiff.iterate k) hs ht).differentiableAt
      (by decide)).hasFDerivAt
    have ht : HasFDerivAt (fun y => x + y) (ContinuousLinearMap.id ℝ (Model n)) y :=
      (hasFDerivAt_id y).const_add x
    refine ⟨?_, ?_⟩
    · have hh := (hdiff.comp y ht).sub ht
      change HasFDerivAt H ((J g (x + y)).2.comp (ContinuousLinearMap.id ℝ (Model n)) -
        ContinuousLinearMap.id ℝ (Model n)) y at hh
      exact hh.congr_fderiv (by ext z; rfl)
    · simpa only [H', L, sub_sub_sub_cancel_right] using hd
  obtain ⟨y, hy, hroot'⟩ := hroot H H' H0 Hderiv
  let p' := φ.symm (x + y)
  obtain ⟨⟨hs, ht⟩, hp'V, ⟨-, hAh⟩, htO, htLeast⟩ := hin
    (show (g, x + y) ∈ G ×ˢ N from ⟨hgG, hclosed (ball_subset_closedBall hy)⟩)
  have hfix' : (g : M → M)^[k] p' = p' := by
    have h := sub_eq_zero.mp hroot'
    change φ ((g : M → M)^[k] p') = x + y at h
    calc
      _ = φ.symm (φ ((g : M → M)^[k] p')) := (φ.left_inv ht).symm
      _ = p' := congrArg φ.symm h
  refine ⟨p', hp'V, ⟨hp.1, hfix', ?_, ?_⟩, ?_⟩
  · intro i hi hik
    exact htLeast ⟨i, hik⟩ hi
  · change RootFree (mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ((g : M → M)^[k]) p')
    intro z hz
    have heq := coordJet_charpoly_fixed p p' _ (g.contMDiff.iterate k) (φ.map_target hs) hfix'
    rw [φ.right_inv hs] at heq
    rw [← heq]
    exact hAh z hz
  · refine Set.disjoint_left.mpr (fun w hw hworb => ?_)
    obtain ⟨i, hi, rfl⟩ := hworb
    exact Set.disjoint_left.mp (hd ⟨i, hi⟩) (mem_iInter.mp hw ⟨i, hi⟩) (htO ⟨i, hi⟩)

end Period
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology

section InverseJets
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) 1 M]

private theorem coordJet_id (a : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target) :
    coordJet a a id x = (x, 1) := by
  let e := chartAt (Model n) a
  have heq : ((e : M → Model n) ∘ id ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  exact Prod.ext heq.eq_of_nhds ((hasFDerivAt_id x).congr_of_eventuallyEq heq).fderiv

private theorem coordJet_inverse (g : Diffeo n M) (a b : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : g ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let A := coordJet a b g x
    let B := coordJet b a g.symm A.1
    IsUnit A.2 ∧ B.2 = Ring.inverse A.2 := by
  let φ := chartAt (Model n) a
  let ψ := chartAt (Model n) b
  let A := coordJet a b g x
  let B := coordJet b a g.symm A.1
  have ht : A.1 ∈ ψ.target := ψ.map_source hy
  have hm : ψ.symm A.1 = g (φ.symm x) := ψ.left_inv hy
  have hmid : g.symm (ψ.symm A.1) = φ.symm x := by
    rw [hm, g.symm_apply_apply]
  have hB : B.1 = x := by
    change φ (g.symm (ψ.symm A.1)) = x
    rw [hmid, φ.right_inv hx]
  have hleft := coordJet_comp a b a g g.symm g.contMDiff g.symm.contMDiff hx hy
    (by simpa only [g.symm_apply_apply] using φ.map_target hx)
  have hright := coordJet_comp b a b g.symm g g.symm.contMDiff g.contMDiff ht
    (by rw [hmid]; exact φ.map_target hx) (by rw [hmid]; exact hy)
  have h₁ : B.2 * A.2 = 1 := by
    have heq : (g.symm : M → M) ∘ g = id := funext g.symm_apply_apply
    rw [heq, coordJet_id a hx] at hleft
    exact (congrArg Prod.snd hleft).symm
  have h₂ : A.2 * B.2 = 1 := by
    have heq : (g : M → M) ∘ g.symm = id := funext g.apply_symm_apply
    rw [heq, coordJet_id b ht] at hright
    have h := (congrArg Prod.snd hright).symm
    change (coordJet a b g B.1).2 * B.2 = 1 at h
    rwa [hB] at h
  let u : (Model n →L[ℝ] Model n)ˣ := ⟨A.2, B.2, h₂, h₁⟩
  exact ⟨⟨u, rfl⟩, (Ring.inverse_unit u).symm⟩

private theorem coordJet_inverse_eval_tendsto (f : Diffeo n M) (a b : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : f.symm ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ 𝓝 x
    Tendsto (fun v : Diffeo n M × Model n => (coordJet a b v.1.symm v.2).1)
      l (𝓝 (coordJet a b f.symm x).1) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
        v.1.symm ((chartAt (Model n) a).symm v.2) ∈ (chartAt (Model n) b).source := by
  let φ := chartAt (Model n) a
  let ψ := chartAt (Model n) b
  let l := (whitneyFilter f a) ×ˢ 𝓝 x
  let y := (coordJet a b f.symm x).1
  have hyt : y ∈ ψ.target := ψ.map_source hy
  have hyx : f (ψ.symm y) = φ.symm x := by
    change f (ψ.symm (ψ (f.symm (φ.symm x)))) = _
    rw [ψ.left_inv hy, f.apply_symm_apply]
  have hxs : f (ψ.symm y) ∈ φ.source := hyx ▸ φ.map_target hx
  let L := (coordJet b a f y).2
  have hL : IsUnit L := (coordJet_inverse f b a hyt hxs).1
  obtain ⟨u, hu⟩ := hL
  let R : Model n →L[ℝ] Model n := ↑u⁻¹
  have hR : L.comp R = ContinuousLinearMap.id ℝ (Model n) := by
    rw [← hu]
    exact u.mul_inv
  obtain ⟨δ, hδ, hzero⟩ := zero_of_close_to_surjective L R hR
  obtain ⟨ht, hdom⟩ := coordJet_one_tendsto f b a hyt hxs
  have hD := Metric.tendsto_nhds.mp ((continuous_snd.tendsto _).comp ht) δ hδ
  obtain ⟨G, hG, N, hN, hGN⟩ := Filter.mem_prod_iff.mp (hdom.and hD)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
  have hlocalInverse : ∀ ε > 0, ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ φ.target ∧ v.1.symm (φ.symm v.2) ∈ ψ.source ∧ dist ((coordJet a b v.1.symm v.2).1) y < ε := by
    intro ε hε
    let ρ := min r ε / 2
    have hρ : 0 < ρ := half_pos (lt_min hr hε)
    have hρr : ρ < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
    have hρε : ρ < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)
    obtain ⟨η, hη, hroot⟩ := hzero ρ hρ
    have hval : Tendsto (fun g : Diffeo n M => (coordJet b a g y).1)
        (whitneyFilter f a) (𝓝 x) := by
      have hv := (continuous_fst.tendsto _).comp
        (ht.comp (tendsto_id.prodMk tendsto_const_nhds))
      have he : (coordJet b a f y).1 = x := by
        change φ (f (ψ.symm y)) = x
        rw [hyx, φ.right_inv hx]
      rwa [he] at hv
    have hval' : Tendsto (fun v : Diffeo n M × Model n => (coordJet b a v.1 y).1)
        l (𝓝 x) := hval.comp tendsto_fst
    have hsv : Tendsto (fun v : Diffeo n M × Model n => v.2) l (𝓝 x) := tendsto_snd
    have hsmall := Metric.tendsto_nhds.mp (hval'.dist hsv) η hη
    rw [dist_self] at hsmall
    filter_upwards [Filter.prod_mem_prod hG (φ.open_target.mem_nhds hx), hsmall] with v hv hsmall
    let H : Model n → Model n := fun z => (coordJet b a v.1 (y + z)).1 - v.2
    let H' : Model n → Model n →L[ℝ] Model n := fun z => (coordJet b a v.1 (y + z)).2
    have H0 : ‖H 0‖ < η := by
      simpa only [H, add_zero, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
        ← dist_eq_norm] using hsmall
    have hlocal (z : Model n) (hz : z ∈ closedBall 0 ρ) :
        y + z ∈ ψ.target ∧ v.1 (ψ.symm (y + z)) ∈ φ.source ∧ ‖H' z - L‖ < δ := by
      have hz' : y + z ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hz).trans_lt hρr
      obtain ⟨⟨hs, ht⟩, hd⟩ := hGN (show (v.1, y + z) ∈ G ×ˢ N from ⟨hv.1, hrN hz'⟩)
      exact ⟨hs, ht, by simpa only [H', L, dist_eq_norm, comp_apply] using hd⟩
    obtain ⟨z, hz, hz0⟩ := hroot H H' H0 (fun z hz => by
      obtain ⟨hs, ht, hd⟩ := hlocal z hz
      have hF := ((coordJet_contDiffAt b a _ v.1.contMDiff hs ht).differentiableAt
        (by decide)).hasFDerivAt
      have hAdd : HasFDerivAt (fun z => y + z) (ContinuousLinearMap.id ℝ (Model n)) z :=
        (hasFDerivAt_id z).const_add y
      have h := ((hF.comp z hAdd).sub_const v.2)
      refine ⟨h.congr_fderiv ?_, hd⟩
      ext w
      rfl)
    obtain ⟨hs, ht, -⟩ := hlocal z (ball_subset_closedBall hz)
    have hzval : φ (v.1 (ψ.symm (y + z))) = v.2 := sub_eq_zero.mp hz0
    have hzpoint : v.1 (ψ.symm (y + z)) = φ.symm v.2 := by
      rw [← hzval, φ.left_inv ht]
    have hjet : (coordJet a b v.1.symm v.2).1 = y + z := by
      change ψ (v.1.symm (φ.symm v.2)) = y + z
      rw [← hzpoint, v.1.symm_apply_apply, ψ.right_inv hs]
    have hsrc : v.1.symm (φ.symm v.2) ∈ ψ.source := by
      rw [← hzpoint, v.1.symm_apply_apply]
      exact ψ.map_target hs
    refine ⟨hv.2, hsrc, ?_⟩
    rw [hjet, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.mp hz).trans hρε
  exact ⟨Metric.tendsto_nhds.mpr (fun ε hε => (hlocalInverse ε hε).mono (fun _ h => h.2.2)),
    (hlocalInverse 1 zero_lt_one).mono (fun _ h => ⟨h.1, h.2.1⟩)⟩

private theorem coordJet_inverse_tendsto (f : Diffeo n M) (a b : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) a).target)
    (hy : f.symm ((chartAt (Model n) a).symm x) ∈ (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ 𝓝 x
    Tendsto (fun v : Diffeo n M × Model n => coordJet a b v.1.symm v.2) l
      (𝓝 (coordJet a b f.symm x)) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
        v.1.symm ((chartAt (Model n) a).symm v.2) ∈ (chartAt (Model n) b).source := by
  let φ := chartAt (Model n) a
  let ψ := chartAt (Model n) b
  let l := (whitneyFilter f a) ×ˢ 𝓝 x
  let y := (coordJet a b f.symm x).1
  let Y (v : Diffeo n M × Model n) := (coordJet a b v.1.symm v.2).1
  obtain ⟨hY, hdomInv⟩ := coordJet_inverse_eval_tendsto f a b hx hy
  have hyt : y ∈ ψ.target := ψ.map_source hy
  have hyx : f (ψ.symm y) = φ.symm x := by
    change f (ψ.symm (ψ (f.symm (φ.symm x)))) = _
    rw [ψ.left_inv hy, f.apply_symm_apply]
  have hxs : f (ψ.symm y) ∈ φ.source := hyx ▸ φ.map_target hx
  have hsub : Tendsto (fun v : Diffeo n M × Model n => (v.1, Y v)) l
      ((whitneyFilter f b) ×ˢ 𝓝 y) := tendsto_fst.prodMk hY
  obtain ⟨hJ, hdom⟩ := coordJet_one_tendsto f b a hyt hxs
  have hD := (continuous_snd.tendsto _).comp (hJ.comp hsub)
  obtain ⟨⟨u, hu⟩, hD₀⟩ := coordJet_inverse f b a hyt hxs
  have hbase : (coordJet b a f y).1 = x := by
    change φ (f (ψ.symm y)) = x
    rw [hyx, φ.right_inv hx]
  rw [hbase] at hD₀
  have hinv := (NormedRing.inverse_continuousAt u).tendsto
  rw [hu, ← hD₀] at hinv
  have hgood : ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ φ.target ∧ v.1.symm (φ.symm v.2) ∈ ψ.source ∧
        (coordJet a b v.1.symm v.2).2 = Ring.inverse (coordJet b a v.1 (Y v)).2 := by
    filter_upwards [hsub.eventually hdom, hdomInv] with v hv hvi
    have hpre : v.1 (ψ.symm (Y v)) = φ.symm v.2 := by
      change v.1 (ψ.symm (ψ (v.1.symm (φ.symm v.2)))) = _
      rw [ψ.left_inv hvi.2, v.1.apply_symm_apply]
    have hi := (coordJet_inverse v.1 b a hv.1 hv.2).2
    have hval : (coordJet b a v.1 (Y v)).1 = v.2 := by
      change φ (v.1 (ψ.symm (Y v))) = v.2
      rw [hpre, φ.right_inv hvi.1]
    rw [hval] at hi
    exact ⟨hvi.1, hvi.2, hi⟩
  refine ⟨hY.prodMk_nhds ((hinv.comp hD).congr' (hgood.mono (fun _ h => h.2.2.symm))),
    hgood.mono (fun _ h => ⟨h.1, h.2.1⟩)⟩

end InverseJets
end OMA

namespace OMA

open Function Set Filter Metric Polynomial
open scoped Topology ZeroAtInfty

section SequenceOperators

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem sequence_norm_le {x : C₀(ℤ, E)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, ‖x j‖ ≤ r) : ‖x‖ ≤ r :=
  (BoundedContinuousFunction.norm_le hr).mpr h

private theorem sequence_apply_le (x : C₀(ℤ, E)) (j : ℤ) : ‖x j‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF j

private noncomputable def sequencePostcomp (L : E →L[𝕜] F) : C₀(ℤ, E) →L[𝕜] C₀(ℤ, F) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨⟨fun j => L (x j), L.continuous.comp x.continuous⟩,
          by have h := (L.continuous.tendsto 0).comp x.zero_at_infty'
             rw [map_zero] at h
             exact h⟩
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun j => L.map_add (x j) (y j))
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext (fun j => L.map_smul a (x j)) }
    ‖L‖ (fun x => sequence_norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j => (L.le_opNorm (x j)).trans (mul_le_mul_of_nonneg_left
        (sequence_apply_le x j) (norm_nonneg _))))

private noncomputable def sequenceReindex (e : ℤ → ℤ) (he : Injective e) :
    C₀(ℤ, E) →L[𝕜] C₀(ℤ, E) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨⟨fun j => x (e j), continuous_of_discreteTopology⟩,
          x.zero_at_infty'.comp (by simpa only [cocompact_eq_cofinite] using he.tendsto_cofinite)⟩
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun j => rfl)
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext (fun j => rfl) }
    1 (fun x => by
      rw [one_mul]
      exact sequence_norm_le (norm_nonneg _) (fun j => sequence_apply_le x (e j)))

private noncomputable def sequenceShiftUnit : (C₀(ℤ, E) →L[𝕜] C₀(ℤ, E))ˣ where
  val := sequenceReindex (· + 1) (add_left_injective 1)
  inv := sequenceReindex (· - 1) (by intro a b h; change a - 1 = b - 1 at h; omega)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    apply ZeroAtInftyContinuousMap.ext
    intro j
    exact congrArg x (add_sub_cancel_right j 1)
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    apply ZeroAtInftyContinuousMap.ext
    intro j
    exact congrArg x (sub_add_cancel j 1)

private noncomputable abbrev sequenceShift : C₀(ℤ, E) →L[𝕜] C₀(ℤ, E) :=
  (sequenceShiftUnit (𝕜 := 𝕜) (E := E)).val

private theorem sequenceShift_eval (x : C₀(ℤ, E)) (j : ℤ) :
    sequenceShift (𝕜 := 𝕜) x j = x (j + 1) := rfl

private theorem sequenceShift_norm_le :
    ‖(sequenceShift (𝕜 := 𝕜) (E := E))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun x => by
    rw [one_mul]
    apply sequence_norm_le (norm_nonneg _)
    intro j
    exact sequence_apply_le x _)

private theorem sequenceShift_inv_norm_le :
    ‖(↑(sequenceShiftUnit (𝕜 := 𝕜) (E := E))⁻¹ : C₀(ℤ, E) →L[𝕜] C₀(ℤ, E))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun x => by
    rw [one_mul]
    apply sequence_norm_le (norm_nonneg _)
    intro j
    exact sequence_apply_le x _)

private noncomputable def sequencePostcompAlgHom :
    (E →L[𝕜] E) →ₐ[𝕜] (C₀(ℤ, E) →L[𝕜] C₀(ℤ, E)) where
  toFun := sequencePostcomp
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)
  commutes' a := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)

end SequenceOperators

section PolynomialDifference

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

private theorem polynomial_difference_factor {S B : R} (h : Commute S B) (p : 𝕜[X]) :
    ∃ Q : R, Commute (S - B) Q ∧ aeval S p - aeval B p = (S - B) * Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP, hP'⟩ := hp
    obtain ⟨Q, hQ, hQ'⟩ := hq
    refine ⟨P + Q, hP.add_right hQ, ?_⟩
    simp only [map_add, mul_add, ← hP', ← hQ']
    abel
  | monomial n a =>
    let P := ∑ i ∈ Finset.range n, S ^ i * B ^ (n - 1 - i)
    have hS : Commute (S - B) S := (Commute.refl S).sub_left h.symm
    have hB : Commute (S - B) B := h.sub_left (Commute.refl B)
    have hP : Commute (S - B) P := by
      exact Commute.sum_right _ _ _ (fun i _ => (hS.pow_right _).mul_right (hB.pow_right _))
    have ha : Commute (S - B) (algebraMap 𝕜 R a) := (Algebra.commutes _ _).symm
    refine ⟨algebraMap 𝕜 R a * P, ha.mul_right hP, ?_⟩
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub, ← h.mul_geom_sum₂ n]
    change algebraMap 𝕜 R a * ((S - B) * P) = (S - B) * (algebraMap 𝕜 R a * P)
    rw [← mul_assoc, ha.symm.eq, mul_assoc]

private theorem isUnit_sub_of_polynomial {S B : R} (h : Commute S B) {p : 𝕜[X]}
    (hS : IsUnit (aeval S p)) (hB : aeval B p = 0) : IsUnit (S - B) := by
  obtain ⟨Q, hQ, hQ'⟩ := polynomial_difference_factor h p
  rw [hB, sub_zero] at hQ'
  exact (hQ.isUnit_mul_iff.mp (hQ' ▸ hS)).1

end PolynomialDifference

private abbrev SequenceEnd (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] := C₀(ℤ, E) →L[𝕜] C₀(ℤ, E)

section ComplexShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem shift_sub_scalar_unit (z : ℂ) (hz : ‖z‖ ≠ 1) :
    IsUnit ((sequenceShift (𝕜 := ℂ) (E := E)) - algebraMap ℂ _ z) := by
  let S : (SequenceEnd ℂ E)ˣ := sequenceShiftUnit
  let B : SequenceEnd ℂ E := algebraMap ℂ _ z
  change IsUnit ((S : (SequenceEnd ℂ E)) - B)
  have hsmul (a : ℂ) (T : (SequenceEnd ℂ E)) : algebraMap ℂ (SequenceEnd ℂ E) a * T = a • T := Algebra.smul_def _ _ |>.symm
  have hscalar (a : ℂ) (T : SequenceEnd ℂ E) : ‖a • T‖ ≤ ‖a‖ * ‖T‖ := by
    refine (a • T : SequenceEnd ℂ E).opNorm_le_bound (mul_nonneg (norm_nonneg a) T.opNorm_nonneg) ?_
    intro x
    refine sequence_norm_le (mul_nonneg (mul_nonneg (norm_nonneg a) T.opNorm_nonneg)
      (norm_nonneg x)) (fun j => ?_)
    change ‖a • T x j‖ ≤ (‖a‖ * ‖T‖) * ‖x‖
    rw [mul_assoc]
    exact (norm_smul_le a (T x j)).trans (mul_le_mul_of_nonneg_left
      ((sequence_apply_le (T x) j).trans (T.le_opNorm x)) (norm_nonneg _))
  rcases lt_or_gt_of_ne hz with h | h
  · have hbound : ‖(↑S⁻¹ : (SequenceEnd ℂ E)) * B‖ < 1 := by
      change ‖(↑S⁻¹ : (SequenceEnd ℂ E)) * algebraMap ℂ (SequenceEnd ℂ E) z‖ < 1
      rw [(Algebra.commutes z (↑S⁻¹ : (SequenceEnd ℂ E))).symm, hsmul]
      exact (hscalar z (↑S⁻¹ : SequenceEnd ℂ E)).trans_lt ((mul_le_of_le_one_right (norm_nonneg z) (sequenceShift_inv_norm_le (𝕜 := ℂ) (E := E))).trans_lt h)
    have heq : (S : (SequenceEnd ℂ E)) * (1 - (↑S⁻¹ : (SequenceEnd ℂ E)) * B) = (S : (SequenceEnd ℂ E)) - B := by
      rw [mul_sub, mul_one, ← mul_assoc, S.mul_inv, one_mul]
    have hu : IsUnit (1 - (↑S⁻¹ : (SequenceEnd ℂ E)) * B) := isUnit_one_sub_of_norm_lt_one (R := SequenceEnd ℂ E) hbound
    exact heq ▸ S.isUnit.mul hu
  · have hz0 : z ≠ 0 := by intro he; rw [he, norm_zero] at h; linarith
    have hbound : ‖algebraMap ℂ (SequenceEnd ℂ E) z⁻¹ * (S : (SequenceEnd ℂ E))‖ < 1 := by
      rw [hsmul]
      refine (hscalar z⁻¹ (S : SequenceEnd ℂ E)).trans_lt ?_
      rw [norm_inv]
      exact (mul_le_of_le_one_right (by positivity) (sequenceShift_norm_le (𝕜 := ℂ) (E := E))).trans_lt
        (inv_lt_one_of_one_lt₀ h)
    have heq : (-B) * (1 - algebraMap ℂ (SequenceEnd ℂ E) z⁻¹ * (S : (SequenceEnd ℂ E))) = (S : (SequenceEnd ℂ E)) - B := by
      rw [mul_sub, mul_one, neg_mul (a := B), ← mul_assoc]
      change -B - -(algebraMap ℂ (SequenceEnd ℂ E) z * algebraMap ℂ (SequenceEnd ℂ E) z⁻¹ * (S : (SequenceEnd ℂ E))) = _
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one, one_mul]
      abel
    have hu : IsUnit (1 - algebraMap ℂ (SequenceEnd ℂ E) z⁻¹ * (S : (SequenceEnd ℂ E))) :=
      isUnit_one_sub_of_norm_lt_one (R := SequenceEnd ℂ E) hbound
    exact heq ▸ ((isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℂ (SequenceEnd ℂ E))).neg.mul hu

private theorem shift_sub_pointwise_unit (A : E →L[ℂ] E) (p : ℂ[X]) (hp : p.Monic)
    (hA : aeval A p = 0) (hroots : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    IsUnit ((sequenceShift (𝕜 := ℂ) (E := E)) - sequencePostcomp A) := by
  let S := sequenceShift (𝕜 := ℂ) (E := E)
  let B := sequencePostcompAlgHom A
  have hB : aeval B p = 0 := by
    rw [Polynomial.aeval_algHom_apply, hA, map_zero]
  have hcommute : Commute S B := by
    apply ContinuousLinearMap.ext
    intro x
    exact ZeroAtInftyContinuousMap.ext (fun j => rfl)
  apply isUnit_sub_of_polynomial hcommute _ hB
  have hunit (z : ℂ) (hz : z ∈ p.roots) : IsUnit (aeval S (X - C z)) := by
    rw [map_sub, aeval_X, aeval_C]
    apply shift_sub_scalar_unit z
    intro he
    exact hroots z he (isRoot_of_mem_roots hz)
  have hprod : ∀ s : Multiset ℂ, (∀ z ∈ s, z ∈ p.roots) →
      IsUnit (aeval S ((s.map (fun z => X - C z)).prod)) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      exact (hunit z (hs z (Multiset.mem_cons_self _ _))).mul
        (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)))
  have heq := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  rw [heq]
  exact hprod _ (fun _ h => h)

end ComplexShift
end OMA

namespace OMA

open Function Set Filter Metric Polynomial OMA.S_mo_394898
open scoped Topology ZeroAtInfty Matrix

private def forgetContinuousEnd {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (E →L[𝕜] E) →ₐ[𝕜] (E →ₗ[𝕜] E) :=
  { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }

private theorem real_shift_sub_pointwise_unit {n : ℕ} (A : Model n →L[ℝ] Model n)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → A.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) z ≠ 0) :
    IsUnit (sequenceShift (𝕜 := ℝ) (E := Model n) - sequencePostcomp A) := by
  let E := Model n
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let C := Fin n → ℂ
  let Ar := LinearMap.toMatrix b b A.toLinearMap
  let Ac := Ar.map (algebraMap ℝ ℂ)
  let A' : C →L[ℂ] C := (Matrix.toLinAlgEquiv' Ac).toContinuousLinearMap
  let p := Ac.charpoly
  have hp : p.Monic := Matrix.charpoly_monic Ac
  have hpoly : p = A.toLinearMap.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← LinearMap.charpoly_toMatrix _ b, ← Matrix.charpoly_map]
  have hpA : aeval A' p = 0 := by
    apply ContinuousLinearMap.coe_injective
    change forgetContinuousEnd (aeval A' p) = forgetContinuousEnd 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    change aeval (Matrix.toLinAlgEquiv' Ac) p = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hroots (z : ℂ) (hz : ‖z‖ = 1) : p.eval z ≠ 0 := by
    rw [hpoly, Polynomial.eval_map]
    exact hA z hz
  have hC := shift_sub_pointwise_unit A' p hp hpA hroots
  rw [ContinuousLinearMap.isUnit_iff_bijective] at hC
  let I : E →L[ℝ] C := (LinearMap.pi
    (fun j => Complex.ofRealCLM.toLinearMap.comp (b.coord j))).toContinuousLinearMap
  let R : C →L[ℝ] E := (b.equivFun.symm.toLinearMap.comp (LinearMap.pi
    (fun j => Complex.reCLM.toLinearMap.comp (LinearMap.proj j)))).toContinuousLinearMap
  have hI (x : E) (j : Fin n) : I x j = ((b.equivFun x j : ℝ) : ℂ) := rfl
  have hR (x : C) : R x = b.equivFun.symm (fun j => (x j).re) := rfl
  have hRI (x : E) : R (I x) = x := by
    rw [hR]
    simp only [hI, Complex.ofReal_re, LinearEquiv.symm_apply_apply]
  have hmul (x : E) : Ar *ᵥ b.equivFun x = b.equivFun (A x) :=
    LinearMap.toMatrix_mulVec_repr b b A.toLinearMap x
  have hIA (x : E) : A' (I x) = I (A x) := by
    funext j
    change (Ac *ᵥ I x) j = I (A x) j
    rw [hI, ← hmul]
    have heq : I x = fun i => (algebraMap ℝ ℂ) (b.equivFun x i) := funext (hI x)
    rw [heq]
    exact (RingHom.map_mulVec (algebraMap ℝ ℂ) Ar (b.equivFun x) j).symm
  have hRA (x : C) : R (A' x) = A (R x) := by
    apply b.equivFun.injective
    rw [hR, b.equivFun.apply_symm_apply, ← hmul, hR, b.equivFun.apply_symm_apply]
    funext j
    change ((Ac *ᵥ x) j).re = (Ar *ᵥ fun i => (x i).re) j
    simp only [Matrix.mulVec, dotProduct, Ac, Matrix.map_apply]
    change Complex.reAddGroupHom (∑ i, (algebraMap ℝ ℂ) (Ar j i) * x i) = _
    rw [map_sum]
    change (∑ i, ((↑(Ar j i) : ℂ) * x i).re) = ∑ i, Ar j i * (x i).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let SI := sequencePostcomp I
  let SR := sequencePostcomp R
  let L : C₀(ℤ, E) →L[ℝ] C₀(ℤ, E) := sequenceShift - sequencePostcomp A
  let L' : C₀(ℤ, C) →L[ℂ] C₀(ℤ, C) := sequenceShift - sequencePostcomp A'
  have hSR (x : C₀(ℤ, E)) : SR (SI x) = x :=
    ZeroAtInftyContinuousMap.ext (fun j => hRI (x j))
  have hIL (x : C₀(ℤ, E)) : L' (SI x) = SI (L x) := by
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change I (x (j + 1)) - A' (I (x j)) = I (x (j + 1) - A (x j))
    rw [map_sub, hIA]
  have hRL (x : C₀(ℤ, C)) : L (SR x) = SR (L' x) := by
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change R (x (j + 1)) - A (R (x j)) = R (x (j + 1) - A' (x j))
    rw [map_sub, hRA]
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Bijective L
  refine ⟨?_, ?_⟩
  · intro x y h
    have hx : SI x = SI y := hC.1 (by rw [hIL, hIL, h])
    simpa only [hSR] using congrArg SR hx
  · intro x
    obtain ⟨y, hy⟩ := hC.2 (SI x)
    exact ⟨SR y, (hRL y).trans (by rw [show L' y = SI x from hy, hSR])⟩

end OMA

namespace OMA

open Function Set Filter Metric Asymptotics
open scoped Topology ZeroAtInfty

section SequenceCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def sequenceEvaluation (j : ℤ) : C₀(ℤ, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact sequence_apply_le x j)

private noncomputable def sequenceSingle (j : ℤ) : E →L[ℝ] C₀(ℤ, E) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨⟨fun i => if i = j then x else 0, continuous_of_discreteTopology⟩, by
          apply tendsto_const_nhds.congr'
          rw [cocompact_eq_cofinite]
          filter_upwards [eventually_cofinite_ne j] with i hi
          simp only [if_neg hi]⟩
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun i => by
        change (if i = j then x + y else 0) =
          (if i = j then x else 0) + (if i = j then y else 0)
        split <;> simp)
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext (fun i => by
        change (if i = j then a • x else 0) = a • (if i = j then x else 0)
        split <;> simp) }
    1 (fun x => by
      rw [one_mul]
      refine sequence_norm_le (norm_nonneg x) (fun i => ?_)
      change ‖if i = j then x else 0‖ ≤ ‖x‖
      split <;> simp)

private noncomputable def sequencePointwise (F : E → E) (h0 : F 0 = 0)
    (hc : ContinuousAt F 0) (x : C₀(ℤ, E)) : C₀(ℤ, E) :=
  ⟨⟨fun j => if 0 ≤ j then F (x j) else 0, continuous_of_discreteTopology⟩, by
    have ht := hc.tendsto.comp x.zero_at_infty'
    rw [h0] at ht
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with j hj
    split
    · exact hj
    · simpa only [dist_self] using hε⟩

private noncomputable def sequenceDiagonal (D : ℤ → E →L[ℝ] E) {B : ℝ}
    (hB : 0 ≤ B) (hD : ∀ j, ‖D j‖ ≤ B) : C₀(ℤ, E) →L[ℝ] C₀(ℤ, E) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨⟨fun j => D j (x j), continuous_of_discreteTopology⟩, by
          refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
          have hB₁ : 0 < B + 1 := by linarith
          filter_upwards [Metric.tendsto_nhds.mp x.zero_at_infty' (ε / (B + 1))
            (div_pos hε hB₁)] with j hj
          simp only [dist_zero_right] at hj ⊢
          calc
            ‖D j (x j)‖ ≤ ‖D j‖ * ‖x j‖ := (D j).le_opNorm _
            _ ≤ B * ‖x j‖ := mul_le_mul_of_nonneg_right (hD j) (norm_nonneg _)
            _ ≤ (B + 1) * ‖x j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hj hB₁
            _ = ε := mul_div_cancel₀ _ hB₁.ne'⟩
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun j => (D j).map_add (x j) (y j))
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext (fun j => (D j).map_smul a (x j)) }
    B (fun x => sequence_norm_le (mul_nonneg hB (norm_nonneg _)) (fun j =>
      ((D j).le_opNorm _).trans (mul_le_mul (hD j) (sequence_apply_le x j) (norm_nonneg _) hB)))

private theorem sequenceDiagonal_eval (D : ℤ → E →L[ℝ] E) {B : ℝ}
    (hB : 0 ≤ B) (hD : ∀ j, ‖D j‖ ≤ B) (x : C₀(ℤ, E)) (j : ℤ) :
    sequenceDiagonal D hB hD x j = D j (x j) := rfl

private theorem sequence_operator_bound (L : SequenceEnd ℝ E)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ (x : C₀(ℤ, E)) (j : ℤ), ‖L x j‖ ≤ B * ‖x j‖) :
    ‖L‖ ≤ B :=
  L.opNorm_le_bound hB (fun x => sequence_norm_le (mul_nonneg hB (norm_nonneg _))
    (fun j => (h x j).trans (mul_le_mul_of_nonneg_left (sequence_apply_le x j) hB)))

private noncomputable def sequencePointwiseDerivative (D : E → E →L[ℝ] E)
    {r B : ℝ} (hB : 0 ≤ B) (hD : ∀ x ∈ ball 0 r, ‖D x‖ ≤ B)
    (x : C₀(ℤ, E)) : SequenceEnd ℝ E := by
  classical
  exact if hx : x ∈ ball 0 r then
    sequenceDiagonal (fun j => if 0 ≤ j then D (x j) else 0) hB (fun j => by
      have hx' : x j ∈ ball 0 r := mem_ball_zero_iff.mpr
        ((sequence_apply_le x j).trans_lt (mem_ball_zero_iff.mp hx))
      split
      · exact hD (x j) hx'
      · simpa using hB)
  else 0

private theorem sequencePointwiseDerivative_eval {D : E → E →L[ℝ] E} {r B : ℝ}
    {hB : 0 ≤ B} {hD : ∀ x ∈ ball 0 r, ‖D x‖ ≤ B}
    {x : C₀(ℤ, E)} (hx : x ∈ ball 0 r) (y : C₀(ℤ, E)) (j : ℤ) :
    sequencePointwiseDerivative D hB hD x y j = if 0 ≤ j then D (x j) (y j) else 0 := by
  rw [sequencePointwiseDerivative, dif_pos hx, sequenceDiagonal_eval]
  split <;> rfl

private theorem sequencePointwise_hasFDerivAt
    {F : E → E} {D : E → E →L[ℝ] E} {r B : ℝ} {h0 : F 0 = 0}
    {hc : ContinuousAt F 0} {hB : 0 ≤ B} {hD : ∀ x ∈ ball 0 r, ‖D x‖ ≤ B}
    (hd : ∀ x ∈ ball 0 r, HasFDerivAt F (D x) x)
    (hu : UniformContinuousOn D (ball 0 r))
    {x : C₀(ℤ, E)} (hx : x ∈ ball 0 r) :
    HasFDerivAt (sequencePointwise F h0 hc) (sequencePointwiseDerivative D hB hD x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hxr : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have hm : 0 < min δ (r - ‖x‖) := lt_min hδ (sub_pos.mpr hxr)
  filter_upwards [ball_mem_nhds (0 : C₀(ℤ, E)) hm] with y hy
  refine sequence_norm_le (mul_nonneg hε.le (norm_nonneg _)) (fun j => ?_)
  have hxj : x j ∈ ball 0 r :=
    mem_ball_zero_iff.mpr ((sequence_apply_le x j).trans_lt hxr)
  have hyj := (sequence_apply_le y j).trans_lt (mem_ball_zero_iff.mp hy)
  have hv : x j + y j ∈ ball 0 r := by
    rw [mem_ball_zero_iff]
    exact (norm_add_le _ _).trans_lt (by linarith [hyj.trans_le (min_le_right _ _), sequence_apply_le x j])
  have hw : x j + y j ∈ ball (x j) δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hyj.trans_le (min_le_left _ _)
  simp only [ZeroAtInftyContinuousMap.sub_apply, sequencePointwiseDerivative_eval hx]
  change ‖(if 0 ≤ j then F (x j + y j) else 0) - (if 0 ≤ j then F (x j) else 0) -
    (if 0 ≤ j then D (x j) (y j) else 0)‖ ≤ ε * ‖y‖
  split_ifs with hj
  · let V := ball (0 : E) r ∩ ball (x j) δ
    let H : E → E := fun v => F v - D (x j) v
    have hv' : x j + y j ∈ V := ⟨hv, hw⟩
    have hx' : x j ∈ V := ⟨hxj, mem_ball_self hδ⟩
    have hh (v : E) (hv : v ∈ V) :
        HasFDerivWithinAt H (D v - D (x j)) V v :=
      ((hd v hv.1).sub (D (x j)).hasFDerivAt).hasFDerivWithinAt
    have hb (v : E) (hv : v ∈ V) : ‖D v - D (x j)‖ ≤ ε :=
      (by simpa only [dist_eq_norm] using (hnear v hv.1 (x j) hxj hv.2).le)
    have h := ((convex_ball (0 : E) r).inter (convex_ball (x j) δ))
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hh hb hx' hv'
    have heq : H (x j + y j) - H (x j) =
        F (x j + y j) - F (x j) - D (x j) (y j) := by
      dsimp [H]
      rw [map_add]
      abel
    rw [heq, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sequence_apply_le y j) hε.le)
  · simp only [sub_zero, norm_zero]
    positivity

private theorem sequencePointwise_contDiffOn
    {F : E → E} {D : E → E →L[ℝ] E} {r B : ℝ} {h0 : F 0 = 0}
    {hc : ContinuousAt F 0} {hB : 0 ≤ B} {hD : ∀ x ∈ ball 0 r, ‖D x‖ ≤ B}
    (hd : ∀ x ∈ ball 0 r, HasFDerivAt F (D x) x)
    (hu : UniformContinuousOn D (ball 0 r)) :
    ContDiffOn ℝ 1 (sequencePointwise F h0 hc) (ball 0 r) := by
  have hf (x : C₀(ℤ, E)) (hx : x ∈ ball 0 r) :=
    sequencePointwise_hasFDerivAt (h0 := h0) (hc := hc) (hB := hB) (hD := hD) hd hu hx
  have hm : UniformContinuousOn (sequencePointwiseDerivative D hB hD) (ball (0 : C₀(ℤ, E)) r) := by
    refine (Metric.uniformContinuousOn_iff (f := sequencePointwiseDerivative D hB hD)
      (s := ball (0 : C₀(ℤ, E)) r)).mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have hev := dist_eq_norm (sequencePointwiseDerivative D hB hD x)
      (sequencePointwiseDerivative D hB hD y)
    erw [hev]
    refine (sequence_operator_bound _ (half_pos hε).le (fun u j => ?_)).trans_lt (by linarith)
    change ‖sequencePointwiseDerivative D hB hD x u j -
      sequencePointwiseDerivative D hB hD y u j‖ ≤ ε / 2 * ‖u j‖
    rw [sequencePointwiseDerivative_eval hx, sequencePointwiseDerivative_eval hy]
    split_ifs with hj
    · have hx' := mem_ball_zero_iff.mpr
        ((sequence_apply_le x j).trans_lt (mem_ball_zero_iff.mp hx))
      have hy' := mem_ball_zero_iff.mpr
        ((sequence_apply_le y j).trans_lt (mem_ball_zero_iff.mp hy))
      have hdj : dist (x j) (y j) < δ := by
        rw [dist_eq_norm] at hxy ⊢
        exact (sequence_apply_le (x - y) j).trans_lt hxy
      have hh := hnear (x j) hx' (y j) hy' hdj
      rw [dist_eq_norm] at hh
      exact ((D (x j) - D (y j)).le_opNorm (u j)).trans
        (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))
    · simp only [sub_zero, norm_zero]
      positivity
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, ?_⟩
  rw [contDiffOn_zero]
  exact ⟨by simp, hm.continuousOn.congr (fun x hx => (hf x hx).fderiv)⟩

end SequenceCalculus
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology

section SmallInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem local_inverse_near_linear (L : E ≃L[ℝ] E) :
    ∃ K > 0, ∃ δ > 0, ∀ r > 0, ∃ η > 0, ∀ F : E → E,
      F 0 = 0 → ContDiffOn ℝ 1 F (ball 0 r) →
      (∀ x ∈ ball 0 r, ‖fderiv ℝ F x - (L : E →L[ℝ] E)‖ ≤ δ) →
      ∃ I : E → E,
        ContDiffOn ℝ 1 I (ball 0 η) ∧ MapsTo I (ball 0 η) (ball 0 r) ∧
        (∀ x ∈ ball 0 η, F (I x) = x ∧ HasFDerivAt I (Ring.inverse (fderiv ℝ F (I x))) x ∧
          ‖Ring.inverse (fderiv ℝ F (I x))‖ ≤ K) ∧
        (∀ x ∈ ball 0 r, IsUnit (fderiv ℝ F x)) ∧
        (∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖x - y‖ ≤ K * ‖F x - F y‖) ∧
        (∀ x ∈ ball 0 r, F x ∈ ball 0 η → I (F x) = x) := by
  let R : E →L[ℝ] E := L.symm
  let L₀ : E →L[ℝ] E := L
  have hLR : L₀.comp R = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext L.apply_symm_apply
  have hRL : R * L₀ = 1 := ContinuousLinearMap.ext L.symm_apply_apply
  have hunitL : IsUnit L₀ := ContinuousLinearMap.isUnit_iff_bijective.mpr L.bijective
  let K := 2 * (‖R‖ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨δ₀, hδ₀, hroot⟩ := zero_of_close_to_surjective L₀ R hLR
  let δ := min (δ₀ / 2) K⁻¹
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (inv_pos.mpr hK)
  have hδ' : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hRd : ‖R‖ * δ ≤ 1 / 2 := by
    calc
      ‖R‖ * δ ≤ (‖R‖ + 1) * K⁻¹ :=
        mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by positivity)
      _ = 1 / 2 := by
        dsimp [K]
        field_simp
  refine ⟨K, hK, δ, hδ, fun r hr => ?_⟩
  obtain ⟨η, hη, hex⟩ := hroot (r / 2) (half_pos hr)
  refine ⟨η, hη, fun F hF0 hF hDF => ?_⟩
  have hFd (x : E) (hx : x ∈ ball 0 r) : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hF.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
  have hex' (y : E) (hy : y ∈ ball 0 η) : ∃ x ∈ ball 0 r, F x = y := by
    have hz : ‖F 0 - y‖ < η := by simpa only [hF0, zero_sub, norm_neg] using mem_ball_zero_iff.mp hy
    obtain ⟨x, hx, hxx⟩ := hex (fun u => F u - y) (fderiv ℝ F) hz (fun u hu => by
      have hu' : u ∈ ball (0 : E) r := closedBall_subset_ball (half_lt_self hr) hu
      exact ⟨(hFd u hu').sub_const _, (hDF u hu').trans_lt hδ'⟩)
    exact ⟨x, ball_subset_ball (half_le_self hr.le) hx, sub_eq_zero.mp hxx⟩
  have hestimate (x : E) (hx : x ∈ ball 0 r) (y : E) (hy : y ∈ ball 0 r) :
      ‖x - y‖ ≤ K * ‖F x - F y‖ := by
    let G : E → E := fun x => F x - L₀ x
    have hnear := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G) (fun z hz => ((hFd z hz).sub L₀.hasFDerivAt).hasFDerivWithinAt) hDF hy hx
    have hnorm : ‖L₀ (x - y)‖ ≤ ‖F x - F y‖ + δ * ‖x - y‖ := by
      have heq : L₀ (x - y) = F x - F y - (G x - G y) := by
        rw [map_sub]
        dsimp [G]
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add_right hnear _)
    have h₁ : ‖x - y‖ ≤ ‖R‖ * (‖F x - F y‖ + δ * ‖x - y‖) := by
      calc
        ‖x - y‖ = ‖R (L₀ (x - y))‖ := by
          rw [show R (L₀ (x - y)) = x - y from L.symm_apply_apply _]
        _ ≤ ‖R‖ * ‖L₀ (x - y)‖ := R.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    rw [mul_add, ← mul_assoc] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hRd (norm_nonneg (x - y))
    have h₃ : ‖R‖ * ‖F x - F y‖ ≤ (‖R‖ + 1) * ‖F x - F y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    dsimp [K]
    linarith
  have hinj : InjOn F (ball 0 r) := by
    intro x hx y hy h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [h, sub_self, norm_zero, mul_zero] using hestimate x hx y hy
  classical
  let I : E → E := fun y => if hy : y ∈ ball 0 η then (hex' y hy).choose else 0
  have hI (x : E) (hx : x ∈ ball 0 η) : I x ∈ ball 0 r ∧ F (I x) = x := by
    dsimp only [I]
    rw [dif_pos hx]
    exact (hex' x hx).choose_spec
  have hleft (x : E) (hx : x ∈ ball 0 r) (hFx : F x ∈ ball 0 η) : I (F x) = x :=
    hinj (hI _ hFx).1 hx (hI _ hFx).2
  have hunit (x : E) (hx : x ∈ ball 0 r) : IsUnit (fderiv ℝ F x) := by
    have hd : ‖R * (fderiv ℝ F x - L₀)‖ < 1 :=
      ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hDF x hx) (norm_nonneg _)).trans hRd)).trans_lt
        (by norm_num)
    have hh := isUnit_one_sub_of_norm_lt_one (x := -(R * (fderiv ℝ F x - L₀))) (by rwa [norm_neg])
    rw [sub_neg_eq_add, mul_sub, hRL] at hh
    have he : (1 : E →L[ℝ] E) + (R * fderiv ℝ F x - 1) = R * fderiv ℝ F x := by abel
    rw [he] at hh
    have h := hunitL.mul hh
    have hLR' : L₀ * R = 1 := hLR
    rwa [← mul_assoc, hLR', one_mul] at h
  have hderiv (y : E) (hy : y ∈ ball 0 η) :
      HasFDerivAt I (Ring.inverse (fderiv ℝ F (I y))) y := by
    obtain ⟨u, hu⟩ := hunit (I y) (hI y hy).1
    let e := (ContinuousLinearEquiv.unitsEquiv ℝ E) u
    have he : (e : E →L[ℝ] E) = fderiv ℝ F (I y) := hu
    have hs : HasStrictFDerivAt F (e : E →L[ℝ] E) (I y) := by
      rw [he]
      exact (hF.contDiffAt (isOpen_ball.mem_nhds (hI y hy).1)).hasStrictFDerivAt'
        (hFd _ (hI y hy).1) (by decide)
    have hloc : ∀ᶠ x in 𝓝 (I y), I (F x) = x := by
      have h := (hFd _ (hI y hy).1).continuousAt.preimage_mem_nhds
        (show ball (0 : E) η ∈ 𝓝 (F (I y)) from (hI y hy).2.symm ▸ isOpen_ball.mem_nhds hy)
      filter_upwards [isOpen_ball.mem_nhds (hI y hy).1, h] with x hx hx'
      exact hleft x hx hx'
    have h := (hs.to_local_left_inverse hloc).hasFDerivAt
    rw [(hI y hy).2] at h
    rw [← hu, Ring.inverse_unit]
    exact h
  have hLip : LipschitzOnWith ⟨K, hK.le⟩ I (ball 0 η) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    change ‖I x - I y‖ ≤ K * ‖x - y‖
    simpa only [(hI x hx).2, (hI y hy).2] using hestimate _ (hI x hx).1 _ (hI y hy).1
  have hbound (y : E) (hy : y ∈ ball 0 η) : ‖Ring.inverse (fderiv ℝ F (I y))‖ ≤ K := by
    exact (hderiv y hy).le_of_lipschitzOn (isOpen_ball.mem_nhds hy) hLip
  refine ⟨I, ?_, fun x hx => (hI x hx).1,
    fun x hx => ⟨(hI x hx).2, hderiv x hx, hbound x hx⟩, hunit, hestimate, hleft⟩
  have hcont := (hF.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).comp
    hLip.continuousOn (show MapsTo I (ball 0 η) (ball 0 r) from fun x hx => (hI x hx).1)
  have hcont' : ContinuousOn (fun x => Ring.inverse (fderiv ℝ F (I x))) (ball 0 η) := by
    intro y hy
    obtain ⟨u, hu⟩ := hunit (I y) (hI y hy).1
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact ContinuousAt.comp_continuousWithinAt (f := fderiv ℝ F ∘ I) h (hcont y hy)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt,
    by rw [contDiffOn_zero]
       exact ⟨by simp, hcont'.congr (fun x hx => (hderiv x hx).fderiv)⟩⟩

end SmallInverse
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology

section InverseParameters

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem local_inverse_tendsto
    {l : Filter α} {F : α → E → E} {F₀ I₀ : E → E} {I : α → E → E}
    {r η K : ℝ} (hK : 0 < K) {good : Set α} (hgood : good ∈ l)
    (hF : ∀ z ∈ ball 0 r, Tendsto (fun a => F a z) l (𝓝 (F₀ z)))
    (hDF : ∀ z ∈ ball 0 r,
      Tendsto (fun ax : α × E => fderiv ℝ (F ax.1) ax.2) (l ×ˢ 𝓝 z) (𝓝 (fderiv ℝ F₀ z)))
    (hunit : ∀ z ∈ ball 0 r, IsUnit (fderiv ℝ F₀ z))
    (hI₀ : ∀ y ∈ ball 0 η, I₀ y ∈ ball 0 r ∧ F₀ (I₀ y) = y ∧
      fderiv ℝ I₀ y = Ring.inverse (fderiv ℝ F₀ (I₀ y)))
    (hI : ∀ a ∈ good, ∀ y ∈ ball 0 η, I a y ∈ ball 0 r ∧ F a (I a y) = y ∧
      fderiv ℝ (I a) y = Ring.inverse (fderiv ℝ (F a) (I a y)))
    (hanti : ∀ a ∈ good, ∀ z ∈ ball 0 r, ∀ w ∈ ball 0 r,
      ‖z - w‖ ≤ K * ‖F a z - F a w‖)
    {y : E} (hy : y ∈ ball 0 η) :
    Tendsto (fun ay : α × E => (I ay.1 ay.2, fderiv ℝ (I ay.1) ay.2))
      (l ×ˢ 𝓝 y) (𝓝 (I₀ y, fderiv ℝ I₀ y)) := by
  have hG : ∀ᶠ ay : α × E in l ×ˢ 𝓝 y, ay.1 ∈ good :=
    tendsto_fst.eventually hgood
  have hY : ∀ᶠ ay : α × E in l ×ˢ 𝓝 y, ay.2 ∈ ball 0 η :=
    tendsto_snd.eventually (isOpen_ball.mem_nhds hy)
  obtain ⟨hz, hFz, hDz⟩ := hI₀ y hy
  have ht₁ : Tendsto (fun ay : α × E => F ay.1 (I₀ y)) (l ×ˢ 𝓝 y) (𝓝 (F₀ (I₀ y))) :=
    (hF _ hz).comp tendsto_fst
  rw [hFz] at ht₁
  have ht₂ : Tendsto (fun ay : α × E => ay.2 - F ay.1 (I₀ y)) (l ×ˢ 𝓝 y) (𝓝 0) := by
    simpa only [sub_self] using tendsto_snd.sub ht₁
  have hV : Tendsto (fun ay : α × E => I ay.1 ay.2) (l ×ˢ 𝓝 y) (𝓝 (I₀ y)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hG, hY, Metric.tendsto_nhds.mp ht₂ (ε / K) (div_pos hε hK)] with ay ha hya h
    have hh := hanti _ ha _ (hI _ ha _ hya).1 _ hz
    rw [(hI _ ha _ hya).2.1] at hh
    change dist (ay.2 - F ay.1 (I₀ y)) 0 < ε / K at h
    rw [dist_eq_norm]
    rw [dist_zero_right] at h
    exact hh.trans_lt ((mul_lt_mul_of_pos_left h hK).trans_eq (by rw [← mul_div_assoc, mul_div_cancel_left₀ ε hK.ne']))
  have ht : Tendsto (fun ay : α × E => fderiv ℝ (F ay.1) (I ay.1 ay.2))
      (l ×ˢ 𝓝 y) (𝓝 (fderiv ℝ F₀ (I₀ y))) :=
    (hDF _ hz).comp (tendsto_fst.prodMk hV)
  obtain ⟨u, hu⟩ := hunit _ hz
  have hc := NormedRing.inverse_continuousAt u
  rw [hu] at hc
  have hD := hc.tendsto.comp ht
  rw [← hDz] at hD
  refine hV.prodMk_nhds (hD.congr' ?_)
  filter_upwards [hG, hY] with ay ha hy'
  exact (hI _ ha _ hy').2.2.symm

end InverseParameters
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology ZeroAtInfty

section OrbitSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def sequenceOfOrbit (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) : C₀(ℤ, E) :=
  ⟨⟨fun j => if 0 ≤ j then u j.toNat else 0, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite]
    refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_cofinite.mpr ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu ε hε)
    refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset (fun j hj => ?_)
    change ¬ dist (if 0 ≤ j then u j.toNat else 0) 0 < ε at hj
    have hj0 : 0 ≤ j := by
      by_contra h
      exact hj (by simpa [if_neg h] using hε)
    refine ⟨hj0, le_of_not_ge (fun h => hj ?_)⟩
    rw [if_pos hj0]
    exact hN _ (by omega)⟩

private theorem sequenceOfOrbit_eval_nat (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) (m : ℕ) :
    sequenceOfOrbit u hu (m : ℤ) = u m := by
  change (if 0 ≤ (m : ℤ) then u (m : ℤ).toNat else 0) = _
  simp

private theorem sequence_nat_tendsto (x : C₀(ℤ, E)) :
    Tendsto (fun m : ℕ => x (m : ℤ)) atTop (𝓝 0) := by
  apply x.zero_at_infty'.comp
  rw [cocompact_eq_cofinite, ← Nat.cofinite_eq_atTop]
  exact Int.ofNat_injective.tendsto_cofinite

private theorem sequence_tail_uniform {H : Type*} [TopologicalSpace H] {K : Set H}
    (hK : IsCompact K) {u : H → C₀(ℤ, E)} (hu : ContinuousOn u K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, ‖u x (m : ℤ)‖ < ε := by
  have hc := hK.image_of_continuousOn hu
  suffices h : ∀ᶠ m : ℕ in atTop, ∀ y ∈ u '' K, ‖y (m : ℤ)‖ < ε by
    exact h.mono (fun m hm x hx => hm _ (mem_image_of_mem _ hx))
  refine eventually_forall_of_compact (l := (atTop : Filter ℕ))
    (P := fun (my : ℕ × C₀(ℤ, E)) => ‖my.2 (my.1 : ℤ)‖ < ε) hc ?_
  intro y hy
  refine Filter.mem_prod_iff.mpr ⟨_, Metric.tendsto_nhds.mp (sequence_nat_tendsto y) _ (half_pos hε),
    ball y (ε / 2), ball_mem_nhds _ (half_pos hε), ?_⟩
  rintro ⟨m, z⟩ ⟨hm, hz⟩
  change dist z y < ε / 2 at hz
  change dist (y (m : ℤ)) 0 < ε / 2 at hm
  change ‖z (m : ℤ)‖ < ε
  erw [dist_eq_norm] at hz
  rw [dist_zero_right] at hm
  calc
    ‖z (m : ℤ)‖ ≤ ‖(z - y) (m : ℤ)‖ + ‖y (m : ℤ)‖ := by
      convert norm_add_le ((z - y) (m : ℤ)) (y (m : ℤ)) using 1
      change ‖z (m : ℤ)‖ = ‖z (m : ℤ) - y (m : ℤ) + y (m : ℤ)‖
      rw [sub_add_cancel]
    _ ≤ ‖z - y‖ + ‖y (m : ℤ)‖ := add_le_add_left (sequence_apply_le (z - y) _) _
    _ < ε := by linarith

private noncomputable def sequenceResidual (A : E →L[ℝ] E) (F : E → E)
    (h0 : F 0 = 0) (hc : ContinuousAt F 0) (x : C₀(ℤ, E)) : C₀(ℤ, E) :=
  ((sequenceShift - sequencePostcomp A : SequenceEnd ℝ E)) x -
    sequencePointwise (fun a => F a - A a) (by simp [h0]) (hc.sub A.continuous.continuousAt) x

private theorem sequenceResidual_eval (A : E →L[ℝ] E) (F : E → E)
    (h0 : F 0 = 0) (hc : ContinuousAt F 0) (x : C₀(ℤ, E)) (j : ℤ) :
    sequenceResidual A F h0 hc x j = x (j + 1) - if 0 ≤ j then F (x j) else A (x j) := by
  change x (j + 1) - A (x j) - (if 0 ≤ j then F (x j) - A (x j) else 0) = _
  split_ifs <;> abel

private theorem sequenceOfOrbit_residual (A : E →L[ℝ] E) (F : E → E)
    (h0 : F 0 = 0) (hc : ContinuousAt F 0)
    (u : ℕ → E) (hu : Tendsto u atTop (𝓝 0)) (hF : ∀ m, u (m+1) = F (u m)) :
    sequenceResidual A F h0 hc (sequenceOfOrbit u hu) = sequenceSingle (-1) (u 0) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  rw [sequenceResidual_eval]
  change (if 0 ≤ j + 1 then u (j + 1).toNat else 0) -
    (if 0 ≤ j then F (if 0 ≤ j then u j.toNat else 0)
      else A (if 0 ≤ j then u j.toNat else 0)) = (if j = -1 then u 0 else 0)
  by_cases hj : 0 ≤ j
  · have hj' : 0 ≤ j + 1 := by omega
    have hne : j ≠ -1 := by omega
    rw [if_pos hj, if_pos hj, if_pos hj', if_neg hne,
      show (j + 1).toNat = j.toNat + 1 by omega, hF, sub_self]
  · by_cases he : j = -1
    · subst j
      simp
    · have hj' : ¬ 0 ≤ j + 1 := by omega
      simp only [if_neg hj, if_neg hj', if_neg he, map_zero, sub_zero]

private theorem sequenceResidual_iterate (A : E →L[ℝ] E) (F : E → E)
    (h0 : F 0 = 0) (hc : ContinuousAt F 0)
    (x : C₀(ℤ, E)) (y : E) (h : sequenceResidual A F h0 hc x = sequenceSingle (-1) y) :
    ∀ m : ℕ, x (m : ℤ) = F^[m] (x 0) := by
  intro m
  induction m with
  | zero => rfl
  | succ m hm =>
    have he := congrArg (fun w : C₀(ℤ, E) => w (m : ℤ)) h
    have hne : (m : ℤ) ≠ -1 := by omega
    change sequenceResidual A F h0 hc x (m : ℤ) = (if (m : ℤ) = -1 then y else 0) at he
    rw [sequenceResidual_eval, if_pos (Int.natCast_nonneg _), if_neg hne] at he
    rw [Nat.cast_succ, Function.iterate_succ_apply', ← hm, sub_eq_zero.mp he]

end OrbitSequence
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology ZeroAtInfty

section SequenceSymmetries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private noncomputable def sequenceReflection : (SequenceEnd 𝕜 E)ˣ where
  val := sequenceReindex (fun j => -j) neg_injective
  inv := sequenceReindex (fun j => -j) neg_injective
  val_inv := ContinuousLinearMap.ext (fun x => ZeroAtInftyContinuousMap.ext (fun j => by
    change x (- -j) = x j
    rw [neg_neg]))
  inv_val := ContinuousLinearMap.ext (fun x => ZeroAtInftyContinuousMap.ext (fun j => by
    change x (- -j) = x j
    rw [neg_neg]))

private theorem sequence_shift_sub_unit_conj {A B : E →L[𝕜] E} (W : (E →L[𝕜] E)ˣ)
    (h : B * ↑W = ↑W * A)
    (hA : IsUnit (sequenceShift - sequencePostcomp A)) :
    IsUnit (sequenceShift - sequencePostcomp B) := by
  let U := W.map (sequencePostcompAlgHom (𝕜 := 𝕜) (E := E)).toMonoidHom
  have hUW (x : C₀(ℤ, E)) (j : ℤ) : (↑U : SequenceEnd 𝕜 E) x j = (↑W : E →L[𝕜] E) (x j) := rfl
  have hp : (sequenceShift - sequencePostcomp B) * (↑U : SequenceEnd 𝕜 E) =
      (↑U : SequenceEnd 𝕜 E) * (sequenceShift - sequencePostcomp A) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change (↑U : SequenceEnd 𝕜 E) x (j + 1) - B ((↑U : SequenceEnd 𝕜 E) x j) =
      (↑U : SequenceEnd 𝕜 E) ((sequenceShift - sequencePostcomp A : SequenceEnd 𝕜 E) x) j
    rw [hUW, hUW, hUW]
    change (↑W : E →L[𝕜] E) (x (j + 1)) - B ((↑W : E →L[𝕜] E) (x j)) =
      (↑W : E →L[𝕜] E) (x (j + 1) - A (x j))
    rw [map_sub, show B ((↑W : E →L[𝕜] E) (x j)) = (↑W : E →L[𝕜] E) (A (x j)) from
      DFunLike.congr_fun h (x j)]
  have hprod := (U.isUnit.mul hA).mul U⁻¹.isUnit
  rwa [← hp, mul_assoc, U.mul_inv, mul_one] at hprod

private theorem sequence_shift_sub_unit_inverse (A : (E →L[𝕜] E)ˣ)
    (hA : IsUnit (sequenceShift - sequencePostcomp (↑A : E →L[𝕜] E))) :
    IsUnit (sequenceShift - sequencePostcomp (↑A⁻¹ : E →L[𝕜] E)) := by
  let J := sequenceReflection (𝕜 := 𝕜) (E := E)
  let S := sequenceShiftUnit (𝕜 := 𝕜) (E := E)
  let U := A⁻¹.map (sequencePostcompAlgHom (𝕜 := 𝕜) (E := E)).toMonoidHom
  let L : SequenceEnd 𝕜 E := sequenceShift - sequencePostcomp (↑A : E →L[𝕜] E)
  have hu : IsUnit (-(↑U : SequenceEnd 𝕜 E) * (↑S : SequenceEnd 𝕜 E) * (↑J : SequenceEnd 𝕜 E) * L * (↑J : SequenceEnd 𝕜 E)) :=
    ((((U.isUnit.neg.mul S.isUnit).mul J.isUnit).mul hA).mul J.isUnit)
  have he : -(↑U : SequenceEnd 𝕜 E) * (↑S : SequenceEnd 𝕜 E) * (↑J : SequenceEnd 𝕜 E) * L * (↑J : SequenceEnd 𝕜 E) =
      sequenceShift - sequencePostcomp (↑A⁻¹ : E →L[𝕜] E) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change -((↑A⁻¹ : E →L[𝕜] E)
        (x (- (-(j+1) + 1)) - (↑A : E →L[𝕜] E) (x (- -(j+1))))) =
      x (j + 1) - (↑A⁻¹ : E →L[𝕜] E) (x j)
    rw [show -(-(j + 1) + 1) = j by omega, neg_neg, map_sub]
    have hAx : (↑A⁻¹ : E →L[𝕜] E) ((↑A : E →L[𝕜] E) (x (j + 1))) = x (j + 1) :=
      DFunLike.congr_fun A.inv_mul (x (j + 1))
    rw [hAx, neg_sub]
  exact he ▸ hu

end SequenceSymmetries
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology ZeroAtInfty

section ResidualCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sequenceResidual_control (A : E →L[ℝ] E) {F : E → E}
    (h0 : F 0 = 0) (hc : ContinuousAt F 0) {r R δ : ℝ} (hrR : r < R) (hδ : 0 ≤ δ)
    (hF : ContDiffOn ℝ 1 F (ball 0 R)) (hD : ∀ x ∈ ball 0 r, ‖fderiv ℝ F x - A‖ ≤ δ) :
    sequenceResidual A F h0 hc 0 = 0 ∧
    ContDiffOn ℝ 1 (sequenceResidual A F h0 hc) (ball 0 r) ∧
    (∀ x ∈ ball 0 r, ‖fderiv ℝ (sequenceResidual A F h0 hc) x -
      (sequenceShift - sequencePostcomp A)‖ ≤ δ) ∧
    (∀ x ∈ ball 0 r, ∀ (v : C₀(ℤ, E)) (j : ℤ),
      fderiv ℝ (sequenceResidual A F h0 hc) x v j =
        v (j + 1) - if 0 ≤ j then fderiv ℝ F (x j) (v j) else A (v j)) := by
  let L : SequenceEnd ℝ E := sequenceShift - sequencePostcomp A
  let N : E → E := fun x => F x - A x
  let D : E → E →L[ℝ] E := fun x => fderiv ℝ F x - A
  have hN0 : N 0 = 0 := by simp [N, h0]
  have hNc : ContinuousAt N 0 := hc.sub A.continuous.continuousAt
  have hNd (x : E) (hx : x ∈ ball 0 r) : HasFDerivAt N (D x) x := by
    have hx' := ball_subset_ball hrR.le hx
    exact (((hF.contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt
      (by decide)).hasFDerivAt).sub A.hasFDerivAt
  have hDu : UniformContinuousOn D (ball 0 r) := by
    apply UniformContinuousOn.mono _ ball_subset_closedBall
    apply (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
    exact ((hF.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).sub
      continuousOn_const).mono (closedBall_subset_ball hrR)
  have hdf (x : C₀(ℤ, E)) (hx : x ∈ ball 0 r) :
      fderiv ℝ (sequenceResidual A F h0 hc) x = L - sequencePointwiseDerivative D hδ hD x :=
    (L.hasFDerivAt.sub (sequencePointwise_hasFDerivAt (h0 := hN0) (hc := hNc)
      (hB := hδ) (hD := hD) hNd hDu hx)).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ZeroAtInftyContinuousMap.ext
    intro j
    rw [sequenceResidual_eval]
    change (0 : E) - (if 0 ≤ j then F 0 else A 0) = 0
    simp [h0]
  · exact L.contDiff.contDiffOn.sub
      (sequencePointwise_contDiffOn (h0 := hN0) (hc := hNc) (hB := hδ) (hD := hD) hNd hDu)
  · intro x hx
    change ‖fderiv ℝ (sequenceResidual A F h0 hc) x - L‖ ≤ δ
    rw [hdf x hx, sub_right_comm, sub_self, zero_sub]
    apply sequence_operator_bound _ hδ
    intro w j
    change ‖-(sequencePointwiseDerivative D hδ hD x w j)‖ ≤ _
    rw [norm_neg, sequencePointwiseDerivative_eval hx]
    split_ifs with hj
    · have hxj := mem_ball_zero_iff.mpr
        ((sequence_apply_le x j).trans_lt (mem_ball_zero_iff.mp hx))
      exact ((D (x j)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hD _ hxj) (norm_nonneg _))
    · simp
      positivity
  · intro x hx v j
    rw [hdf x hx]
    change v (j + 1) - A (v j) - sequencePointwiseDerivative D hδ hD x v j = _
    rw [sequencePointwiseDerivative_eval hx]
    simp only [D, ContinuousLinearMap.sub_apply]
    split_ifs <;> abel

omit [FiniteDimensional ℝ E] in
private theorem sequenceResidual_value_bound
    (A : E →L[ℝ] E) {F G : E → E} {hF0 : F 0 = 0} {hG0 : G 0 = 0}
    {hFc : ContinuousAt F 0} {hGc : ContinuousAt G 0} {r ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ t ∈ ball 0 r, ‖F t - G t‖ ≤ ε) (x : C₀(ℤ, E)) (hx : x ∈ ball 0 r) :
    ‖sequenceResidual A F hF0 hFc x - sequenceResidual A G hG0 hGc x‖ ≤ ε := by
  refine sequence_norm_le hε (fun j => ?_)
  change ‖sequenceResidual A F hF0 hFc x j - sequenceResidual A G hG0 hGc x j‖ ≤ ε
  rw [sequenceResidual_eval, sequenceResidual_eval]
  split_ifs with hj
  · rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hnear _ (mem_ball_zero_iff.mpr ((sequence_apply_le x j).trans_lt (mem_ball_zero_iff.mp hx)))
  · rw [sub_self, norm_zero]
    exact hε

omit [FiniteDimensional ℝ E] in
private theorem sequenceResidual_derivative_bound
    (A : E →L[ℝ] E) {F G : E → E} {hF0 : F 0 = 0} {hG0 : G 0 = 0}
    {hFc : ContinuousAt F 0} {hGc : ContinuousAt G 0} {ε : ℝ} (hε : 0 ≤ ε)
    {x y : C₀(ℤ, E)}
    (hF : ∀ (v : C₀(ℤ, E)) (j : ℤ), fderiv ℝ (sequenceResidual A F hF0 hFc) x v j =
      v (j + 1) - if 0 ≤ j then fderiv ℝ F (x j) (v j) else A (v j))
    (hG : ∀ (v : C₀(ℤ, E)) (j : ℤ), fderiv ℝ (sequenceResidual A G hG0 hGc) y v j =
      v (j + 1) - if 0 ≤ j then fderiv ℝ G (y j) (v j) else A (v j))
    (hnear : ∀ j, ‖fderiv ℝ F (x j) - fderiv ℝ G (y j)‖ ≤ ε) :
    ‖fderiv ℝ (sequenceResidual A F hF0 hFc) x - fderiv ℝ (sequenceResidual A G hG0 hGc) y‖ ≤ ε := by
  apply sequence_operator_bound _ hε
  intro v j
  change ‖fderiv ℝ (sequenceResidual A F hF0 hFc) x v j -
    fderiv ℝ (sequenceResidual A G hG0 hGc) y v j‖ ≤ ε * ‖v j‖
  rw [hF, hG]
  split_ifs with hj
  · rw [sub_sub_sub_cancel_left, norm_sub_rev, ← ContinuousLinearMap.sub_apply]
    exact ((fderiv ℝ F (x j) - fderiv ℝ G (y j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnear j) (norm_nonneg _))
  · rw [sub_self, norm_zero]
    positivity

end ResidualCalculus
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology ZeroAtInfty

section ResidualParameters

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sequenceResidual_tendsto
    {l : Filter α} (A : E →L[ℝ] E) {F₀ : E → E} {F : α → E → E}
    (h₀ : F₀ 0 = 0) (hF₀ : ContinuousAt F₀ 0) (h0 : ∀ a, F a 0 = 0)
    (hF : ∀ a, ContinuousAt (F a) 0) {r : ℝ}
    (hnear : ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ ball 0 r, ‖F a x - F₀ x‖ ≤ ε)
    {u : C₀(ℤ, E)} (hu : u ∈ ball 0 r) :
    Tendsto (fun a => sequenceResidual A (F a) (h0 a) (hF a) u) l
      (𝓝 (sequenceResidual A F₀ h₀ hF₀ u)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hnear (ε / 2) (half_pos hε)] with a ha
  erw [dist_eq_norm]
  exact (sequenceResidual_value_bound A (half_pos hε).le ha u hu).trans_lt (half_lt_self hε)

private theorem sequenceResidual_fderiv_tendsto
    {l : Filter α} (A : E →L[ℝ] E) {F₀ : E → E} {F : α → E → E}
    (h₀ : F₀ 0 = 0) (hF₀ : ContinuousAt F₀ 0) (h0 : ∀ a, F a 0 = 0)
    (hF : ∀ a, ContinuousAt (F a) 0) {r : ℝ}
    (hnear : ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ ball 0 r, ‖fderiv ℝ (F a) x - fderiv ℝ F₀ x‖ ≤ ε)
    (hU : UniformContinuousOn (fderiv ℝ F₀) (ball 0 r))
    (hOld : ∀ x ∈ ball 0 r, ∀ (v : C₀(ℤ, E)) (j : ℤ),
      fderiv ℝ (sequenceResidual A F₀ h₀ hF₀) x v j =
        v (j + 1) - if 0 ≤ j then fderiv ℝ F₀ (x j) (v j) else A (v j))
    (hNew : ∀ᶠ a in l, ∀ x ∈ ball 0 r, ∀ (v : C₀(ℤ, E)) (j : ℤ),
      fderiv ℝ (sequenceResidual A (F a) (h0 a) (hF a)) x v j =
        v (j + 1) - if 0 ≤ j then fderiv ℝ (F a) (x j) (v j) else A (v j))
    {u : C₀(ℤ, E)} (hu : u ∈ ball 0 r) :
    Tendsto (fun ax : α × C₀(ℤ, E) =>
      fderiv ℝ (sequenceResidual A (F ax.1) (h0 ax.1) (hF ax.1)) ax.2)
      (l ×ˢ 𝓝 u) (𝓝 (fderiv ℝ (sequenceResidual A F₀ h₀ hF₀) u)) := by
  refine (Metric.tendsto_nhds (u := fun ax : α × C₀(ℤ, E) =>
    fderiv ℝ (sequenceResidual A (F ax.1) (h0 ax.1) (hF ax.1)) ax.2)
    (a := fderiv ℝ (sequenceResidual A F₀ h₀ hF₀) u)).mpr (fun ε hε => ?_)
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.uniformContinuousOn_iff (f := fderiv ℝ F₀)).mp hU (ε / 3) hε'
  have hond := (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 u) l).eventually (hnear _ hε')
  have hfunc := (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 u) l).eventually hNew
  have hball : ∀ᶠ ax : α × C₀(ℤ, E) in l ×ˢ 𝓝 u, ax.2 ∈ ball 0 r :=
    tendsto_snd.eventually (isOpen_ball.mem_nhds hu)
  have hdist : ∀ᶠ ax : α × C₀(ℤ, E) in l ×ˢ 𝓝 u, ax.2 ∈ ball u δ :=
    tendsto_snd.eventually (ball_mem_nhds _ hδ)
  filter_upwards [hond, hfunc, hball, hdist] with ax ha hdf hxb hxd
  change dist (fderiv ℝ (sequenceResidual A (F ax.1) (h0 ax.1) (hF ax.1)) ax.2)
    (fderiv ℝ (sequenceResidual A F₀ h₀ hF₀) u) < ε
  refine (dist_eq_norm
    (fderiv ℝ (sequenceResidual A (F ax.1) (h0 ax.1) (hF ax.1)) ax.2)
    (fderiv ℝ (sequenceResidual A F₀ h₀ hF₀) u)).trans_lt ?_
  refine (sequenceResidual_derivative_bound A (show 0 ≤ 2 * (ε / 3) by positivity)
    (hdf _ hxb) (hOld _ hu) (fun j => ?_)).trans_lt (by linarith)
  have hxj : ax.2 j ∈ ball 0 r := mem_ball_zero_iff.mpr
    ((sequence_apply_le ax.2 j).trans_lt (mem_ball_zero_iff.mp hxb))
  have huj : u j ∈ ball 0 r := mem_ball_zero_iff.mpr
    ((sequence_apply_le u j).trans_lt (mem_ball_zero_iff.mp hu))
  have hclose : dist (ax.2 j) (u j) < δ := by
    change dist ax.2 u < δ at hxd
    erw [dist_eq_norm] at hxd
    rw [dist_eq_norm]
    exact (sequence_apply_le (ax.2 - u) j).trans_lt hxd
  have h := (hδ' _ hxj _ huj hclose).le
  erw [dist_eq_norm] at h
  calc
    _ ≤ ‖fderiv ℝ (F ax.1) (ax.2 j) - fderiv ℝ F₀ (ax.2 j)‖ +
      ‖fderiv ℝ F₀ (ax.2 j) - fderiv ℝ F₀ (u j)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith [ha _ hxj]

end ResidualParameters
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Topology ZeroAtInfty

section SequenceInverse

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sequenceSingle_apply_norm_le (j : ℤ) (x : E) :
    ‖sequenceSingle j x‖ ≤ ‖x‖ := by
  apply sequence_norm_le (norm_nonneg x)
  intro m
  change ‖if m = j then x else 0‖ ≤ ‖x‖
  split <;> simp

private theorem sequence_inverse_family (A : E →L[ℝ] E)
    (hA : IsUnit (sequenceShift - sequencePostcomp A)) :
    ∃ δ > 0, ∀ R > 0, ∃ ρ ∈ Ioo 0 R, ∃ η > 0,
      ∀ {l : Filter α} {F₀ : E → E} {F : α → E → E}
        (h₀ : F₀ 0 = 0) (hc₀ : ContinuousAt F₀ 0)
        (h0 : ∀ a, F a 0 = 0) (hc : ∀ a, ContinuousAt (F a) 0),
        ContDiffOn ℝ 1 F₀ (ball 0 R) →
        (∀ x ∈ ball 0 ρ, ‖fderiv ℝ F₀ x - A‖ ≤ δ) →
        (∀ᶠ a in l, ContDiffOn ℝ 1 (F a) (ball 0 R) ∧
          ∀ x ∈ ball 0 ρ, ‖fderiv ℝ (F a) x - A‖ ≤ δ) →
        (∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ ball 0 ρ,
          ‖F a x - F₀ x‖ ≤ ε ∧ ‖fderiv ℝ (F a) x - fderiv ℝ F₀ x‖ ≤ ε) →
        ∃ (I₀ : C₀(ℤ, E) → C₀(ℤ, E)) (I : α → C₀(ℤ, E) → C₀(ℤ, E)),
          ContDiffOn ℝ 1 I₀ (ball 0 η) ∧
          (∀ u ∈ ball 0 ρ, sequenceResidual A F₀ h₀ hc₀ u ∈ ball 0 η →
            I₀ (sequenceResidual A F₀ h₀ hc₀ u) = u) ∧
          (∀ᶠ a in l, ContDiffOn ℝ 1 (I a) (ball 0 η) ∧
            MapsTo (I a) (ball 0 η) (ball 0 ρ) ∧
            ∀ y ∈ ball 0 η, sequenceResidual A (F a) (h0 a) (hc a) (I a y) = y) ∧
          ∀ y ∈ ball 0 η,
            Tendsto (fun ay : α × C₀(ℤ, E) => (I ay.1 ay.2, fderiv ℝ (I ay.1) ay.2))
              (l ×ˢ 𝓝 y) (𝓝 (I₀ y, fderiv ℝ I₀ y)) := by
  obtain ⟨u, hu⟩ := hA
  let L := (ContinuousLinearEquiv.unitsEquiv ℝ (C₀(ℤ, E))) u
  have hL : (L : SequenceEnd ℝ E) = sequenceShift - sequencePostcomp A := hu
  obtain ⟨K, hK, δ, hδ, hinv⟩ := local_inverse_near_linear L
  refine ⟨δ, hδ, fun R hR => ?_⟩
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  obtain ⟨η, hη, hget⟩ := hinv ρ hρ
  refine ⟨ρ, ⟨hρ, hρR⟩, η, hη, ?_⟩
  intro l F₀ F h₀ hc₀ h0 hc hF₀ hD₀ hgood hnear
  let G₀ := sequenceResidual A F₀ h₀ hc₀
  let G (a : α) := sequenceResidual A (F a) (h0 a) (hc a)
  let good := {a : α | ContDiffOn ℝ 1 (F a) (ball 0 R) ∧
    ∀ x ∈ ball 0 ρ, ‖fderiv ℝ (F a) x - A‖ ≤ δ}
  have hctrl (a : α) (ha : a ∈ good) :=
    sequenceResidual_control A (h0 a) (hc a) hρR hδ.le ha.1 ha.2
  have hctrl₀ := sequenceResidual_control A h₀ hc₀ hρR hδ.le hF₀ hD₀
  obtain ⟨I₀, hreg₀, hmaps₀, hderiv₀, hunit₀, -, hleft₀⟩ :=
    hget G₀ hctrl₀.1 hctrl₀.2.1 (by rw [hL]; exact hctrl₀.2.2.1)
  have hex (a : α) (ha : a ∈ good) :=
    hget (G a) (hctrl a ha).1 (hctrl a ha).2.1
      (by rw [hL]; exact (hctrl a ha).2.2.1)
  classical
  let I (a : α) : C₀(ℤ, E) → C₀(ℤ, E) := if ha : a ∈ good then (hex a ha).choose else 0
  have hI (a : α) (ha : a ∈ good) := (hex a ha).choose_spec
  have hIeq (a : α) (ha : a ∈ good) : I a = (hex a ha).choose := dif_pos ha
  have hU : UniformContinuousOn (fderiv ℝ F₀) (ball 0 ρ) :=
    ((isCompact_closedBall (0 : E) ρ).uniformContinuousOn_of_continuous
      ((hF₀.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).mono
        (closedBall_subset_ball hρR))).mono ball_subset_closedBall
  refine ⟨I₀, I, hreg₀, hleft₀, ?_, fun y hy => ?_⟩
  · filter_upwards [hgood] with a ha
    rw [hIeq a ha]
    exact ⟨(hI a ha).1, (hI a ha).2.1, fun y hy => ((hI a ha).2.2.1 y hy).1⟩
  · refine local_inverse_tendsto (F := G) (F₀ := G₀) (I := I) (I₀ := I₀)
      hK (show good ∈ l from hgood) ?_ ?_ hunit₀ ?_ ?_ ?_ hy
    · intro w hw
      exact sequenceResidual_tendsto A h₀ hc₀ h0 hc
        (fun ε hε => (hnear ε hε).mono fun a ha x hx => (ha x hx).1) hw
    · intro w hw
      exact sequenceResidual_fderiv_tendsto A h₀ hc₀ h0 hc
        (fun ε hε => (hnear ε hε).mono fun a ha x hx => (ha x hx).2)
        hU hctrl₀.2.2.2 (hgood.mono fun a ha => (hctrl a ha).2.2.2) hw
    · exact fun y hy => ⟨hmaps₀ hy, (hderiv₀ y hy).1, (hderiv₀ y hy).2.1.fderiv⟩
    · intro a ha y hy
      rw [hIeq a ha]
      exact ⟨(hI a ha).2.1 hy, ((hI a ha).2.2.1 y hy).1,
        ((hI a ha).2.2.1 y hy).2.1.fderiv⟩
    · intro a ha
      exact (hI a ha).2.2.2.2.1

end SequenceInverse
end OMA

namespace OMA

open Function Set Filter Metric
open scoped Manifold Topology ZeroAtInfty
open OMA.S_mo_394898

section Continuation
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [T2Space M] [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Model n)) 1 M]

private noncomputable abbrev returnMap (f : Diffeo n M) (k : ℕ) (backwards : Bool) : M → M :=
  if backwards then (f.symm : M → M)^[k] else (f : M → M)^[k]



private noncomputable def diffeoIterate (g : Diffeo n M) : ℕ → Diffeo n M
  | 0 => Diffeomorph.refl (𝓘(ℝ, Model n)) M 1
  | k + 1 => (diffeoIterate g k).trans g

private theorem diffeoIterate_apply (g : Diffeo n M) (k : ℕ) :
    (diffeoIterate g k : M → M) = (g : M → M)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    change g (diffeoIterate g k x) = _
    rw [Function.iterate_succ_apply', ← ih]

private theorem diffeoIterate_symm_apply (g : Diffeo n M) (k : ℕ) :
    ((diffeoIterate g k).symm : M → M) = (g.symm : M → M)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    change (diffeoIterate g k).symm (g.symm x) = _
    rw [Function.iterate_succ_apply, ← ih]

private theorem returnMap_fixed (g : Diffeo n M) (p : M) {k : ℕ}
    (hp : (g : M → M)^[k] p = p) (i : ℕ) (backwards : Bool) :
    returnMap g k backwards ((g : M → M)^[i] p) = (g : M → M)^[i] p := by
  have h : (g : M → M)^[k] ((g : M → M)^[i] p) = (g : M → M)^[i] p := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
  cases backwards
  · exact h
  · let G := diffeoIterate g k
    rw [← diffeoIterate_apply] at h
    change (g.symm : M → M)^[k] ((g : M → M)^[i] p) = _
    rw [← diffeoIterate_symm_apply]
    exact (congrArg G.symm h).symm.trans (G.symm_apply_apply _)

private theorem returnMap_green_unit
    (f : Diffeo n M) (p : M) {k : ℕ} (hp : HyperbolicPeriod f p k)
    (i : ℕ) (backwards : Bool) :
    let z := (f : M → M)^[i] p
    let A := (coordJet z z (returnMap f k backwards) ((chartAt (Model n) z) z)).2
    IsUnit (sequenceShift - sequencePostcomp A) := by
  let z := (f : M → M)^[i] p
  let G := diffeoIterate f k
  let H := diffeoIterate f i
  let e := chartAt (Model n) p
  let d := chartAt (Model n) z
  let xp := e p
  let xz := d z
  have he : p ∈ e.source := mem_chart_source _ p
  have hd : z ∈ d.source := mem_chart_source _ z
  have hex : xp ∈ e.target := e.map_source he
  have hdx : xz ∈ d.target := d.map_source hd
  have hGp : G p = p := by change diffeoIterate f k p = p; rw [diffeoIterate_apply]; exact hp.2.1
  have hGz : G z = z := by
    change diffeoIterate f k z = z
    rw [diffeoIterate_apply]
    exact returnMap_fixed f p hp.2.1 i false
  have hHp : H p = z := by change diffeoIterate f i p = z; rw [diffeoIterate_apply]
  have hφ : e.symm xp = p := e.left_inv he
  have hψ : d.symm xz = z := d.left_inv hd
  let A := (coordJet p p G xp).2
  let B := (coordJet z z G xz).2
  let C := (coordJet p z H xp).2
  have hA : RootFree A := by
    intro w hw
    change (coordJet p p (diffeoIterate f k) xp).2.toLinearMap.charpoly.eval₂ (algebraMap ℝ ℂ) w ≠ 0
    rw [diffeoIterate_apply, coordJet_charpoly_fixed p p _ (f.contMDiff.iterate k) he hp.2.1]
    exact hp.2.2.2 w hw
  have hc := (coordJet_inverse H p z hex (by rw [hφ, hHp]; exact hd)).1
  rcases hc with ⟨W, hW⟩
  change (↑W : Model n →L[ℝ] Model n) = C at hW
  have h₁ := coordJet_comp p z z H G H.contMDiff G.contMDiff hex
    (by rw [hφ, hHp]; exact hd) (by rw [hφ, hHp, hGz]; exact hd)
  have h₂ := coordJet_comp p p z G H G.contMDiff H.contMDiff hex
    (by rw [hφ, hGp]; exact he) (by rw [hφ, hGp, hHp]; exact hd)
  have hfirst : (coordJet p z H xp).1 = xz := by
    change d (H (e.symm xp)) = xz
    rw [hφ, hHp]
  have hfirst' : (coordJet p p G xp).1 = xp := by
    change e (G (e.symm xp)) = xp
    rw [hφ, hGp]
  have hcomm : (G : M → M) ∘ H = (H : M → M) ∘ G := by
    change (diffeoIterate f k : M → M) ∘ (diffeoIterate f i : M → M) =
      (diffeoIterate f i : M → M) ∘ (diffeoIterate f k : M → M)
    rw [diffeoIterate_apply, diffeoIterate_apply]
    funext x
    simp only [Function.comp_apply, ← Function.iterate_add_apply, Nat.add_comm]
  have hconj : B * C = C * A := by
    have h₁' := congrArg Prod.snd h₁
    have h₂' := congrArg Prod.snd h₂
    change (coordJet p z (G ∘ H) xp).2 = (coordJet z z G (coordJet p z H xp).1).2 * C at h₁'
    change (coordJet p z (H ∘ G) xp).2 = (coordJet p z H (coordJet p p G xp).1).2 * A at h₂'
    rw [hcomm, hfirst] at h₁'
    rw [hfirst'] at h₂'
    exact h₁'.symm.trans h₂'
  have hB : IsUnit (sequenceShift - sequencePostcomp B) :=
    sequence_shift_sub_unit_conj W (by rw [hW]; exact hconj) (real_shift_sub_pointwise_unit A hA)
  cases backwards
  · change IsUnit (sequenceShift - sequencePostcomp
      (coordJet z z ((f : M → M)^[k]) xz).2)
    rw [← diffeoIterate_apply]
    exact hB
  · have hb := coordJet_inverse G z z hdx (by rw [hψ, hGz]; exact hd)
    have hBx : (coordJet z z G xz).1 = xz := by
      change d (G (d.symm xz)) = xz
      rw [hψ, hGz]
    rcases hb.1 with ⟨U, hU⟩
    change (↑U : Model n →L[ℝ] Model n) = B at hU
    have hbinv := hb.2
    change (coordJet z z G.symm (coordJet z z G xz).1).2 = Ring.inverse B at hbinv
    rw [hBx, ← hU, Ring.inverse_unit] at hbinv
    change IsUnit (sequenceShift - sequencePostcomp
      (coordJet z z ((f.symm : M → M)^[k]) xz).2)
    rw [← diffeoIterate_symm_apply]
    change IsUnit (sequenceShift - sequencePostcomp (coordJet z z G.symm xz).2)
    rw [hbinv]
    exact sequence_shift_sub_unit_inverse U (by rwa [hU])


private theorem stableDisk_compact_chart_tail
    {F : M → M} {z q : M} (s : StableDisk (n := n) F z q)
    {r : ℝ} (hsub : closedBall (0 : Model s.dimension) r ⊆ ball 0 s.radius)
    {W : Set M} (hW : W ∈ 𝓝 z) :
    IsCompact (s.param '' closedBall 0 r) ∧
      ∃ N : ℕ, ∀ m ≥ N, MapsTo (F^[m]) (s.param '' closedBall 0 r)
        (W ∩ (chartAt (Model n) z).source) := by
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
    (s.regular.continuousOn.mono hsub), ?_⟩
  have hz := (chartAt (Model n) z).open_source.mem_nhds (mem_chart_source (Model n) z)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (s.converges _ (inter_mem hW hz))
  refine ⟨N, fun m hm y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  exact hN m hm (hsub hx)


private theorem returnMap_contMDiff (g : Diffeo n M) (k : ℕ) (backwards : Bool) :
    ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) 1 (returnMap g k backwards) := by
  cases backwards
  · exact g.contMDiff.iterate k
  · exact g.symm.contMDiff.iterate k

private theorem returnMap_iterates_cancel (g : Diffeo n M) (k N : ℕ) (backwards : Bool) :
    LeftInverse ((returnMap g k (!backwards))^[N]) ((returnMap g k backwards)^[N]) := by
  cases backwards
  · exact ((show LeftInverse g.symm g from g.symm_apply_apply).iterate k).iterate N
  · exact ((show LeftInverse g g.symm from g.apply_symm_apply).iterate k).iterate N

private theorem coordJet_return_iterate_tendsto
    (f : Diffeo n M) (a b : M) (k N : ℕ) (backwards : Bool)
    {x : Model n} (hx : x ∈ (chartAt (Model n) a).target)
    (hy : (returnMap f k backwards)^[N] ((chartAt (Model n) a).symm x) ∈
      (chartAt (Model n) b).source) :
    let l := (whitneyFilter f a) ×ˢ (𝓝 x)
    Tendsto (fun v : Diffeo n M × Model n =>
      coordJet a b ((returnMap v.1 k backwards)^[N]) v.2) l
      (𝓝 (coordJet a b ((returnMap f k backwards)^[N]) x)) ∧
    ∀ᶠ v : Diffeo n M × Model n in l,
      v.2 ∈ (chartAt (Model n) a).target ∧
      (returnMap v.1 k backwards)^[N] ((chartAt (Model n) a).symm v.2) ∈
        (chartAt (Model n) b).source := by
  cases backwards
  · simp only [returnMap, Bool.false_eq_true, if_false, ← Function.iterate_mul] at hy ⊢
    exact coordJet_iterate_tendsto f a b (k * N) hx hy
  · simp only [returnMap, if_true, ← Function.iterate_mul] at hy ⊢
    exact coordJet_family_iterate_tendsto f Diffeomorph.symm
      (fun c d _ hs ht => coordJet_inverse_tendsto f c d hs ht) a b (k * N) hx hy

private theorem centered_jet (g : Diffeo n M) (a : M) (k : ℕ) (backwards : Bool)
    (c : Model n) {r : ℝ}
    (hdom : ∀ x ∈ ball 0 r, x + c ∈ (chartAt (Model n) a).target ∧
      returnMap g k backwards ((chartAt (Model n) a).symm (x + c)) ∈
        (chartAt (Model n) a).source) :
    let J := coordJet (n := n) a a (returnMap g k backwards)
    let F := fun x => (J (x + c)).1 - (J c).1
    F 0 = 0 ∧ ContDiffOn ℝ 1 F (ball 0 r) ∧
      ∀ x ∈ ball 0 r, fderiv ℝ F x = (J (x + c)).2 := by
  let J := coordJet (n := n) a a (returnMap g k backwards)
  let F := fun x => (J (x + c)).1 - (J c).1
  have hd (x : Model n) (hx : x ∈ ball 0 r) :
      ContDiffAt ℝ 1 (fun x => (J x).1) (x + c) :=
    coordJet_contDiffAt a a _ (returnMap_contMDiff g k backwards) (hdom x hx).1 (hdom x hx).2
  have hadd (x : Model n) : ContDiffAt ℝ 1 (fun x => x + c) x :=
    (contDiff_id.add contDiff_const).contDiffAt
  refine ⟨by simp [F], (fun x hx => ((hd x hx).comp x (hadd x)).sub
    contDiffAt_const |>.contDiffWithinAt), ?_⟩
  intro x hx
  have h := (((hd x hx).differentiableAt (by decide)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const c)).sub_const (J c).1
  have hf : fderiv ℝ F x = (J (x + c)).2.comp (ContinuousLinearMap.id ℝ _) := h.fderiv
  rw [hf, ContinuousLinearMap.comp_id]

private noncomputable def centeredReturn (g : Diffeo n M) (z : M)
    (k : ℕ) (backwards : Bool) (c x : Model n) : Model n :=
  (coordJet z z (returnMap g k backwards) (x + c)).1 -
    (coordJet z z (returnMap g k backwards) c).1

private theorem centeredReturn_sub_chart (g : Diffeo n M) (z : M)
    (k : ℕ) (backwards : Bool) (c x : Model n)
    (hfix : returnMap g k backwards ((chartAt (Model n) z).symm c) =
      (chartAt (Model n) z).symm c)
    (hc : c ∈ (chartAt (Model n) z).target) :
    centeredReturn g z k backwards c x =
      chartAt (Model n) z (returnMap g k backwards
        ((chartAt (Model n) z).symm (x + c))) - c := by
  change _ - chartAt (Model n) z (returnMap g k backwards
    ((chartAt (Model n) z).symm c)) = _
  rw [hfix, (chartAt (Model n) z).right_inv hc]
  rfl

private theorem phase_tendsto (f : Diffeo n M) (p : M) (i : ℕ) :
    Tendsto (fun a : Diffeo n M × M => (a.1 : M → M)^[i] a.2)
      (whitneyFilter f p ×ˢ 𝓝 p) (𝓝 ((f : M → M)^[i] p)) := by
  let e := chartAt (Model n) p
  have hp := mem_chart_source (Model n) p
  have ht : Tendsto (fun a : Diffeo n M × M => (a.1, e a.2))
      (whitneyFilter f p ×ˢ 𝓝 p) (whitneyFilter f p ×ˢ 𝓝 (e p)) :=
    tendsto_fst.prodMk ((e.continuousAt hp).tendsto.comp tendsto_snd)
  refine ((iterate_eval_tendsto f p i).comp ht).congr' ?_
  filter_upwards [tendsto_snd.eventually (e.open_source.mem_nhds hp)] with a ha
  change (a.1 : M → M)^[i] (e.symm (e a.2)) = _
  rw [e.left_inv ha]

set_option maxHeartbeats 1200000 in
private theorem centered_return_family {α : Type*} (l : Filter α)
    (f : Diffeo n M) (z : M) (k : ℕ) (backwards : Bool)
    (hfix : returnMap f k backwards z = z) (g : α → Diffeo n M) (c : α → Model n)
    (hg : Tendsto g l (whitneyFilter f z)) (hc : Tendsto c l (𝓝 (chartAt (Model n) z z)))
    {δ : ℝ} (hδ : 0 < δ) :
    let d := chartAt (Model n) z
    let c₀ := d z
    let F₀ := centeredReturn f z k backwards c₀
    let A := (coordJet z z (returnMap f k backwards) c₀).2
    ∃ R > 0, ∃ F : α → Model n → Model n,
      F₀ 0 = 0 ∧ ContDiffOn ℝ 1 F₀ (ball 0 R) ∧
      (∀ x ∈ ball 0 R, x + c₀ ∈ d.target ∧
        returnMap f k backwards (d.symm (x + c₀)) ∈ d.source ∧
        ‖fderiv ℝ F₀ x - A‖ < δ / 2) ∧
      (∀ a, F a 0 = 0 ∧ ContinuousAt (F a) 0) ∧
      (∀ᶠ a in l, F a = centeredReturn (g a) z k backwards (c a) ∧
        ContDiffOn ℝ 1 (F a) (ball 0 R) ∧
        ∀ x ∈ ball 0 R, x + c a ∈ d.target ∧
          returnMap (g a) k backwards (d.symm (x + c a)) ∈ d.source) ∧
      ∀ ρ < R, ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ ball 0 ρ,
        ‖F a x - F₀ x‖ ≤ ε ∧ ‖fderiv ℝ (F a) x - fderiv ℝ F₀ x‖ ≤ ε := by
  let d := chartAt (Model n) z
  let c₀ := d z
  let F₀ := centeredReturn f z k backwards c₀
  let J (a : Diffeo n M) := coordJet (n := n) z z (returnMap a k backwards)
  have hz : z ∈ d.source := mem_chart_source _ z
  have hc₀ : c₀ ∈ d.target := d.map_source hz
  have hzc : d.symm c₀ = z := d.left_inv hz
  have hzc' : returnMap f k backwards (d.symm c₀) ∈ d.source := by rw [hzc, hfix]; exact hz
  have horig : ∀ᶠ y in 𝓝 c₀, y ∈ d.target ∧
      returnMap f k backwards (d.symm y) ∈ d.source ∧ ‖(J f y).2 - (J f c₀).2‖ < δ / 2 := by
    have ht := ((returnMap_contMDiff f k backwards).continuous.continuousAt.comp
      (d.symm.continuousAt hc₀)).preimage_mem_nhds (d.open_source.mem_nhds hzc')
    have hD : ContinuousAt (fun y => (J f y).2) c₀ :=
      continuous_snd.continuousAt.comp (coordJet_continuousAt z z _
        (returnMap_contMDiff f k backwards) hc₀ hzc')
    filter_upwards [d.open_target.mem_nhds hc₀, ht,
      Metric.tendsto_nhds.mp hD.tendsto (δ / 2) (half_pos hδ)] with y hy hyt hd
    exact ⟨hy, hyt, dist_eq_norm (J f y).2 (J f c₀).2 ▸ hd⟩
  have hadd₀ : Tendsto (fun x : Model n => x + c₀) (𝓝 0) (𝓝 c₀) := by
    simpa only [id_eq, zero_add] using
      (tendsto_id.add tendsto_const_nhds : Tendsto (fun x : Model n => x + c₀) (𝓝 0) (𝓝 (0 + c₀)))
  obtain ⟨htc, hdomc⟩ := coordJet_return_iterate_tendsto f z z k 1 backwards hc₀
    (by rwa [Function.iterate_one])
  simp only [Function.iterate_one] at htc hdomc
  have hanchor : Tendsto (fun a => J (g a) (c a)) l (𝓝 (J f c₀)) :=
    htc.comp (hg.prodMk hc)
  have hjoint (x : Model n) :
      Tendsto (fun ax : α × Model n => (g ax.1, ax.2 + c ax.1))
        (l ×ˢ 𝓝 x) (whitneyFilter f z ×ˢ 𝓝 (x + c₀)) :=
    (hg.comp tendsto_fst).prodMk
      (tendsto_snd.add (hc.comp tendsto_fst))
  have hnew : ∀ᶠ ax : α × Model n in l ×ˢ 𝓝 (0 : Model n),
      ax.2 + c ax.1 ∈ d.target ∧
        returnMap (g ax.1) k backwards (d.symm (ax.2 + c ax.1)) ∈ d.source := by
    have ht := hjoint 0
    rw [zero_add] at ht
    exact ht.eventually hdomc
  obtain ⟨good, hgood, V, hV, hrect⟩ := Filter.mem_prod_iff.mp hnew
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hadd₀.eventually horig))
  have hbase (x : Model n) (hx : x ∈ ball 0 R) := (hball hx).2
  have hparam (a : α) (ha : a ∈ good) (x : Model n) (hx : x ∈ ball 0 R) :
      x + c a ∈ d.target ∧ returnMap (g a) k backwards (d.symm (x + c a)) ∈ d.source :=
    hrect (show (a, x) ∈ good ×ˢ V from ⟨ha, (hball hx).1⟩)
  have hjet₀ := centered_jet f z k backwards c₀ (fun x hx => ⟨(hbase x hx).1, (hbase x hx).2.1⟩)
  classical
  let F (a : α) : Model n → Model n :=
    if a ∈ good then centeredReturn (g a) z k backwards (c a) else 0
  have hFa (a : α) (ha : a ∈ good) : F a = centeredReturn (g a) z k backwards (c a) := if_pos ha
  have hjet (a : α) (ha : a ∈ good) :=
    centered_jet (g a) z k backwards (c a) (hparam a ha)
  have hderiv₀ (x : Model n) (hx : x ∈ ball 0 R) :
      fderiv ℝ F₀ x = (J f (x + c₀)).2 := hjet₀.2.2 x hx
  refine ⟨R, hR, F, hjet₀.1, hjet₀.2.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hderiv₀ x hx]
    exact hbase x hx
  · intro a
    by_cases ha : a ∈ good
    · rw [hFa a ha]
      exact ⟨(hjet a ha).1, (hjet a ha).2.1.continuousOn.continuousAt (ball_mem_nhds _ hR)⟩
    · have hzero : F a = (0 : Model n → Model n) := if_neg ha
      rw [hzero]
      exact ⟨rfl, continuousAt_const⟩
  · filter_upwards [hgood] with a ha
    refine ⟨hFa a ha, ?_, hparam a ha⟩
    rw [hFa a ha]
    exact (hjet a ha).2.1
  · intro ρ hρ ε hε
    suffices he : ∀ᶠ a in l, ∀ x ∈ closedBall (0 : Model n) ρ,
        ‖F a x - F₀ x‖ ≤ ε ∧ ‖fderiv ℝ (F a) x - fderiv ℝ F₀ x‖ ≤ ε by
      exact he.mono fun a ha x hx => ha x (ball_subset_closedBall hx)
    refine eventually_forall_of_compact (isCompact_closedBall (0 : Model n) ρ)
      (P := fun ax => ‖F ax.1 ax.2 - F₀ ax.2‖ ≤ ε ∧
        ‖fderiv ℝ (F ax.1) ax.2 - fderiv ℝ F₀ ax.2‖ ≤ ε) ?_
    intro x hx
    have hx' : x ∈ ball 0 R := closedBall_subset_ball hρ hx
    obtain ⟨ht, -⟩ := coordJet_return_iterate_tendsto f z z k 1 backwards
      (hbase x hx').1 (show (returnMap f k backwards)^[1] (d.symm (x + c₀)) ∈ d.source
        by rw [Function.iterate_one]; exact (hbase x hx').2.1)
    simp only [Function.iterate_one] at ht
    have hJ : Tendsto (fun ax : α × Model n => J (g ax.1) (ax.2 + c ax.1))
        (l ×ˢ 𝓝 x) (𝓝 (J f (x + c₀))) := ht.comp (hjoint x)
    have hval : Tendsto (fun ax : α × Model n => F ax.1 ax.2) (l ×ˢ 𝓝 x) (𝓝 (F₀ x)) := by
      have ht := ((continuous_fst.tendsto _).comp hJ).sub
        (((continuous_fst.tendsto _).comp hanchor).comp tendsto_fst)
      refine ht.congr' ?_
      filter_upwards [tendsto_fst.eventually hgood] with ax ha
      rw [hFa _ ha]
      rfl
    have hd : Tendsto (fun ax : α × Model n => fderiv ℝ (F ax.1) ax.2)
        (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ F₀ x)) := by
      rw [hderiv₀ x hx']
      refine ((continuous_snd.tendsto _).comp hJ).congr' ?_
      filter_upwards [tendsto_fst.eventually hgood,
        tendsto_snd.eventually (isOpen_ball.mem_nhds hx')] with ax ha hax
      rw [hFa _ ha]
      exact ((hjet _ ha).2.2 _ hax).symm
    have hF₀ : ContDiffOn ℝ 1 F₀ (ball 0 R) := hjet₀.2.1
    have hproj : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have hv₀ := (hF₀.continuousOn.continuousAt (isOpen_ball.mem_nhds hx')).tendsto.comp hproj
    have hd₀ := ((hF₀.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).continuousAt
      (isOpen_ball.mem_nhds hx')).tendsto.comp hproj
    have hv := hval.dist hv₀
    have hd := hd.dist hd₀
    rw [dist_self] at hv hd
    filter_upwards [hv.eventually (gt_mem_nhds hε), hd.eventually (gt_mem_nhds hε)] with ax hv hd
    exact ⟨(dist_eq_norm (F ax.1 ax.2) (F₀ ax.2) ▸ hv).le,
      (dist_eq_norm (fderiv ℝ (F ax.1) ax.2) (fderiv ℝ F₀ ax.2) ▸ hd).le⟩

section JetComposition

variable {α E G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private noncomputable def euclideanJet (S : E → G) (x : E) :
    G × (E →L[ℝ] G) := (S x, fderiv ℝ S x)

private theorem euclideanJet_continuousAt {S : E → G} {x : E} (hS : ContDiffAt ℝ 1 S x) :
    ContinuousAt (euclideanJet S) x := by
  have hD : ContinuousAt (fderiv ℝ S) x := hS.continuousAt_fderiv (by decide)
  exact hS.continuousAt.prodMk hD

private theorem euclideanJet_comp_tendsto {l : Filter α} {x : E}
    {S : α → E → G} {S₀ : E → G} {T : α → G → H} {T₀ : G → H}
    (hS₀ : DifferentiableAt ℝ S₀ x) (hT₀ : DifferentiableAt ℝ T₀ (S₀ x))
    (hS : Tendsto (fun ax : α × E => euclideanJet (S ax.1) ax.2)
      (l ×ˢ 𝓝 x) (𝓝 (euclideanJet S₀ x)))
    (hT : Tendsto (fun ay : α × G => euclideanJet (T ay.1) ay.2)
      (l ×ˢ 𝓝 (S₀ x)) (𝓝 (euclideanJet T₀ (S₀ x))))
    (hdS : ∀ᶠ ax : α × E in l ×ˢ 𝓝 x, DifferentiableAt ℝ (S ax.1) ax.2)
    (hdT : ∀ᶠ ay : α × G in l ×ˢ 𝓝 (S₀ x), DifferentiableAt ℝ (T ay.1) ay.2) :
    Tendsto (fun ax : α × E => euclideanJet (T ax.1 ∘ S ax.1) ax.2)
      (l ×ˢ 𝓝 x) (𝓝 (euclideanJet (T₀ ∘ S₀) x)) := by
  let L := l ×ˢ 𝓝 x
  have hxy : Tendsto (fun ax : α × E => (ax.1, S ax.1 ax.2)) L (l ×ˢ 𝓝 (S₀ x)) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto _).comp hS)
  have hc : Continuous (fun p : (H × (G →L[ℝ] H)) × (G × (E →L[ℝ] G)) =>
      (p.1.1, p.1.2.comp p.2.2)) := by fun_prop
  have ht := (hc.tendsto (euclideanJet T₀ (S₀ x), euclideanJet S₀ x)).comp
    ((hT.comp hxy).prodMk_nhds hS)
  have hchain : (euclideanJet (T₀ ∘ S₀) x).2 =
      (fderiv ℝ T₀ (S₀ x)).comp (fderiv ℝ S₀ x) :=
    (hT₀.hasFDerivAt.comp x hS₀.hasFDerivAt).fderiv
  have heq : euclideanJet (T₀ ∘ S₀) x =
      (T₀ (S₀ x), (fderiv ℝ T₀ (S₀ x)).comp (fderiv ℝ S₀ x)) := Prod.ext rfl hchain
  rw [heq]
  refine ht.congr' ?_
  filter_upwards [hdS, hxy.eventually hdT] with ax hs ht
  exact Prod.ext rfl ((ht.hasFDerivAt.comp ax.2 hs.hasFDerivAt).fderiv.symm)

private theorem euclideanJet_affine_tendsto {l : Filter α} {x : E}
    (L : G →L[ℝ] H) {S : α → E → G} {S₀ : E → G} {c : α → H} {c₀ : H}
    (hc : Tendsto c l (𝓝 c₀)) (hS₀ : DifferentiableAt ℝ S₀ x)
    (hS : Tendsto (fun ax : α × E => euclideanJet (S ax.1) ax.2)
      (l ×ˢ 𝓝 x) (𝓝 (euclideanJet S₀ x)))
    (hdS : ∀ᶠ ax : α × E in l ×ˢ 𝓝 x, DifferentiableAt ℝ (S ax.1) ax.2) :
    Tendsto (fun ax : α × E => euclideanJet (fun u => L (S ax.1 u) + c ax.1) ax.2)
      (l ×ˢ 𝓝 x) (𝓝 (euclideanJet (fun u => L (S₀ u) + c₀) x)) := by
  have hv := (L.continuous.tendsto (S₀ x)).comp ((continuous_fst.tendsto _).comp hS)
  have hd : Continuous (fun D : E →L[ℝ] G => L.comp D) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := G) (G := H)).continuous_right
  have ht := (hv.add (hc.comp tendsto_fst)).prodMk_nhds
    ((hd.tendsto (fderiv ℝ S₀ x)).comp ((continuous_snd.tendsto _).comp hS))
  have hchain := ((L.hasFDerivAt.comp x hS₀.hasFDerivAt).add_const c₀).fderiv
  have heq : euclideanJet (fun u => L (S₀ u) + c₀) x =
      (L (S₀ x) + c₀, L.comp (fderiv ℝ S₀ x)) := Prod.ext rfl hchain
  rw [heq]
  refine ht.congr' ?_
  filter_upwards [hdS] with ax ha
  exact Prod.ext rfl (((L.hasFDerivAt.comp ax.2 ha.hasFDerivAt).add_const (c ax.1)).fderiv.symm)

private theorem euclideanJet_uniform {l : Filter α} {S : α → E → G} {S₀ : E → G}
    {K : Set E} (hK : IsCompact K)
    (h₀ : ∀ x ∈ K, ContDiffAt ℝ 1 S₀ x)
    (h : ∀ x ∈ K, Tendsto (fun ax : α × E => euclideanJet (S ax.1) ax.2)
      (l ×ˢ 𝓝 x) (𝓝 (euclideanJet S₀ x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ x ∈ K, ‖S a x - S₀ x‖ < ε ∧
      ‖fderiv ℝ (S a) x - fderiv ℝ S₀ x‖ < ε := by
  refine eventually_forall_of_compact hK
    (P := fun ax => ‖S ax.1 ax.2 - S₀ ax.2‖ < ε ∧
      ‖fderiv ℝ (S ax.1) ax.2 - fderiv ℝ S₀ ax.2‖ < ε) ?_
  intro x hx
  have ht := (euclideanJet_continuousAt (h₀ x hx)).tendsto.comp
    (tendsto_snd : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x))
  have hv := ((continuous_fst.tendsto _).comp (h x hx)).dist ((continuous_fst.tendsto _).comp ht)
  have hd := ((continuous_snd.tendsto _).comp (h x hx)).dist ((continuous_snd.tendsto _).comp ht)
  rw [dist_self] at hv hd
  filter_upwards [hv.eventually (gt_mem_nhds hε), hd.eventually (gt_mem_nhds hε)] with ax ha hb
  exact ⟨dist_eq_norm (S ax.1 ax.2) (S₀ ax.2) ▸ ha,
    dist_eq_norm (fderiv ℝ (S ax.1) ax.2) (fderiv ℝ S₀ ax.2) ▸ hb⟩

end JetComposition

private theorem original_disk_tail
    (f : Diffeo n M) (z q : M) (k : ℕ) (backwards : Bool)
    (hfix : returnMap f k backwards z = z)
    (s : StableDisk (n := n) (returnMap f k backwards) z q)
    (A : Model n →L[ℝ] Model n) {r β : ℝ} (hr : r ≤ s.radius) (hβ : 0 < β)
    (h0 : centeredReturn f z k backwards (chartAt (Model n) z z) 0 = 0)
    (hc : ContinuousAt (centeredReturn f z k backwards (chartAt (Model n) z z)) 0) :
    let d := chartAt (Model n) z
    let F₀ := centeredReturn f z k backwards (d z)
    ∃ N : ℕ,
      let B := (d : M → Model n) ∘ (returnMap f k backwards)^[N] ∘ s.param
      ContDiffOn ℝ 1 B (ball 0 r) ∧
      (∀ x ∈ ball 0 r, (returnMap f k backwards)^[N] (s.param x) ∈ d.source) ∧
      ∀ x ∈ ball 0 r, ∃ u : C₀(ℤ, Model n), ‖u‖ ≤ β ∧ u 0 = B x - d z ∧
        sequenceResidual A F₀ h0 hc u = sequenceSingle (-1) (B x - d z) := by
  let d := chartAt (Model n) z
  let F := returnMap f k backwards
  let c := d z
  let W := d.source ∩ {y | d y - c ∈ ball 0 β}
  have hz : z ∈ d.source := mem_chart_source _ z
  have hc' : c ∈ d.target := d.map_source hz
  have hfix' : F (d.symm c) = d.symm c := by rw [d.left_inv hz]; exact hfix
  have hW : W ∈ 𝓝 z := by
    refine inter_mem (d.open_source.mem_nhds hz) ((d.continuousAt hz).sub continuousAt_const
      |>.preimage_mem_nhds ?_)
    change ball (0 : Model n) β ∈ 𝓝 (d z - c)
    rw [show d z - c = 0 from sub_self _]
    exact ball_mem_nhds (0 : Model n) hβ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (s.converges W hW)
  have htail (x : Model s.dimension) (hx : x ∈ ball 0 r) (m : ℕ) :
      F^[m + N] (s.param x) ∈ W :=
    hN _ (Nat.le_add_left _ _) (ball_subset_ball hr hx)
  have hsource (x : Model s.dimension) (hx : x ∈ ball 0 r) :
      F^[N] (s.param x) ∈ d.source := by simpa only [zero_add] using (htail x hx 0).1
  let B := (d : M → Model n) ∘ F^[N] ∘ s.param
  refine ⟨N, ?_, hsource, ?_⟩
  · intro x hx
    have hsx := s.regular.contMDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr hx))
    have hret := ((returnMap_contMDiff f k backwards).iterate N).contMDiffAt.comp x hsx
    exact ((chart_regular_at z _ (hsource x hx)).comp x hret).contDiffAt.contDiffWithinAt
  · intro x hx
    let v (m : ℕ) := d (F^[m + N] (s.param x)) - c
    have hv : Tendsto v atTop (𝓝 0) := by
      have ht : Tendsto (fun m : ℕ => F^[m + N] (s.param x)) atTop (𝓝 z) := by
        intro U hU
        obtain ⟨L, hL⟩ := eventually_atTop.mp (s.converges U hU)
        exact eventually_atTop.mpr ⟨L, fun m hm => hL _ (by omega) (ball_subset_ball hr hx)⟩
      have h : Tendsto v atTop (𝓝 (d z - c)) :=
        ((d.continuousAt hz).tendsto.comp ht).sub (tendsto_const_nhds (x := c))
      rwa [show d z - c = 0 from sub_self _] at h
    have hsmall (m : ℕ) : ‖v m‖ ≤ β := (mem_ball_zero_iff.mp (htail x hx m).2).le
    have hiter (m : ℕ) : v (m + 1) = centeredReturn f z k backwards c (v m) := by
      rw [centeredReturn_sub_chart f z k backwards c (v m) hfix' hc']
      change d (F^[m + 1 + N] (s.param x)) - c =
        d (F (d.symm (d (F^[m + N] (s.param x)) - c + c))) - c
      rw [sub_add_cancel, d.left_inv (htail x hx m).1, show m + 1 + N = m + N + 1 by omega,
        Function.iterate_succ_apply']
    let u := sequenceOfOrbit v hv
    have h0' : v 0 = B x - c := by simp [B, v, c]
    refine ⟨u, sequence_norm_le hβ.le ?_, ?_, ?_⟩
    · intro j
      change ‖if 0 ≤ j then v j.toNat else 0‖ ≤ β
      split
      · exact hsmall _
      · simpa using hβ.le
    · exact (sequenceOfOrbit_eval_nat v hv 0).trans h0'
    · exact (sequenceOfOrbit_residual A _ h0 hc v hv hiter).trans (congrArg _ h0')

set_option maxHeartbeats 1200000 in
private theorem chart_tail_family {α : Type*} (l : Filter α)
    (f : Diffeo n M) (z q : M) (k : ℕ) (backwards : Bool)
    (hfix : returnMap f k backwards z = z)
    (s : StableDisk (n := n) (returnMap f k backwards) z q)
    (hA : IsUnit (sequenceShift - sequencePostcomp
      (coordJet z z (returnMap f k backwards) (chartAt (Model n) z z)).2))
    (g : α → Diffeo n M) (center : α → M)
    (hg : Tendsto g l (whitneyFilter f z)) (hz : Tendsto center l (𝓝 z))
    {r : ℝ} (hr : r ≤ s.radius) :
    let d := chartAt (Model n) z
    ∃ (N : ℕ) (V : α → Model s.dimension → Model n),
      (∀ x ∈ ball 0 r, (returnMap f k backwards)^[N] (s.param x) ∈ d.source) ∧
      ContDiffOn ℝ 1 ((d : M → Model n) ∘ (returnMap f k backwards)^[N] ∘ s.param) (ball 0 r) ∧
      (∀ x ∈ ball 0 r, Tendsto (fun ax : α × Model s.dimension => euclideanJet (V ax.1) ax.2)
        (l ×ˢ 𝓝 x) (𝓝 (euclideanJet ((d : M → Model n) ∘
          (returnMap f k backwards)^[N] ∘ s.param) x))) ∧
      ∀ᶠ a in l, ContDiffOn ℝ 1 (V a) (ball 0 r) ∧ MapsTo (V a) (ball 0 r) d.target ∧
        (returnMap (g a) k backwards (center a) = center a →
          ∀ K ⊆ ball 0 r, IsCompact K → ∀ U ∈ 𝓝 (center a),
            ∀ᶠ m : ℕ in atTop, MapsTo ((returnMap (g a) k backwards)^[m] ∘ d.symm ∘ V a) K U) := by
  let d := chartAt (Model n) z
  let c₀ := d z
  let c (a : α) := d (center a)
  let F₀ := centeredReturn f z k backwards c₀
  let A := (coordJet z z (returnMap f k backwards) c₀).2
  have hzsrc : z ∈ d.source := mem_chart_source _ z
  have hc : Tendsto c l (𝓝 c₀) := (d.continuousAt hzsrc).tendsto.comp hz
  obtain ⟨δ, hδ, hchoose⟩ := sequence_inverse_family (α := α) A hA
  obtain ⟨R, hR, F, hF₀0, hF₀, hbase, hF, hpar, hnear⟩ :=
    centered_return_family l f z k backwards hfix g c hg hc hδ
  obtain ⟨ρ, ⟨hρ, hρR⟩, η, hη, hinv⟩ := hchoose R hR
  have hF₀c : ContinuousAt F₀ 0 := hF₀.continuousOn.continuousAt (ball_mem_nhds _ hR)
  have hbaseD (x : Model n) (hx : x ∈ ball 0 ρ) : ‖fderiv ℝ F₀ x - A‖ ≤ δ :=
    ((hbase x (ball_subset_ball hρR.le hx)).2.2).le.trans (half_le_self hδ.le)
  have hparD : ∀ᶠ a in l, ContDiffOn ℝ 1 (F a) (ball 0 R) ∧
      ∀ x ∈ ball 0 ρ, ‖fderiv ℝ (F a) x - A‖ ≤ δ := by
    filter_upwards [hpar, hnear ρ hρR (δ / 2) (half_pos hδ)] with a ha hb
    refine ⟨ha.2.1, fun x hx => (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ F₀ x) _).trans ?_⟩
    have hh := (hbase x (ball_subset_ball hρR.le hx)).2.2
    linarith [(hb x hx).2]
  obtain ⟨I₀, I, hI₀, hleft, hI, hIt⟩ :=
    hinv (F₀ := F₀) hF₀0 hF₀c (fun a => (hF a).1) (fun a => (hF a).2)
      hF₀ hbaseD hparD (hnear ρ hρR)
  let β := min ρ η / 2
  have hβ : 0 < β := half_pos (lt_min hρ hη)
  have hβρ : β < ρ := (half_lt_self (lt_min hρ hη)).trans_le (min_le_left _ _)
  have hβη : β < η := (half_lt_self (lt_min hρ hη)).trans_le (min_le_right _ _)
  obtain ⟨N, hB, hsrc, hborbit⟩ := original_disk_tail f z q k backwards hfix s A hr hβ hF₀0 hF₀c
  let B := (d : M → Model n) ∘ (returnMap f k backwards)^[N] ∘ s.param
  let H : Model s.dimension → C₀(ℤ, Model n) := fun x => sequenceSingle (-1) (B x - c₀)
  have hH : ContDiffOn ℝ 1 H (ball 0 r) :=
    (sequenceSingle (-1) : Model n →L[ℝ] C₀(ℤ, Model n)).contDiff.comp_contDiffOn
      (hB.sub contDiffOn_const)
  have hHmap : MapsTo H (ball 0 r) (ball 0 η) := by
    intro x hx
    obtain ⟨u, hu, he, -⟩ := hborbit x hx
    refine mem_ball_zero_iff.mpr ((sequenceSingle_apply_norm_le _ _).trans_lt ?_)
    change ‖B x - c₀‖ < η
    rw [← he]
    exact ((sequence_apply_le u 0).trans hu).trans_lt hβη
  let U₀ := I₀ ∘ H
  let U (a : α) := I a ∘ H
  let J₀ : C₀(ℤ, Model n) →L[ℝ] Model n := sequenceEvaluation 0
  let V₀ := fun x => J₀ (U₀ x) + c₀
  let V (a : α) := fun x => J₀ (U a x) + c a
  have hU₀ : ContDiffOn ℝ 1 U₀ (ball 0 r) := hI₀.comp hH hHmap
  have hU : ∀ᶠ a in l, ContDiffOn ℝ 1 (U a) (ball 0 r) ∧
      MapsTo (U a) (ball 0 r) (ball 0 ρ) ∧
      ∀ x ∈ ball 0 r, sequenceResidual A (F a) (hF a).1 (hF a).2 (U a x) = H x := by
    filter_upwards [hI] with a ha
    exact ⟨ha.1.comp hH hHmap, ha.2.1.comp hHmap, fun x hx => ha.2.2 _ (hHmap hx)⟩
  have hV₀ (x : Model s.dimension) (hx : x ∈ ball 0 r) : V₀ x = B x := by
    obtain ⟨u, hu, hu0, hres⟩ := hborbit x hx
    have hu' : u ∈ ball 0 ρ := mem_ball_zero_iff.mpr (hu.trans_lt hβρ)
    have hh : sequenceResidual A F₀ hF₀0 hF₀c u = H x := hres
    have hi : I₀ (H x) = u := hh ▸ hleft u hu' (hh.symm ▸ hHmap hx)
    change (I₀ (H x)) 0 + c₀ = B x
    rw [hi, hu0, sub_add_cancel]
  refine ⟨N, V, hsrc, hB, ?_, ?_⟩
  · intro x hx
    have hHdiff : ContDiffAt ℝ 1 H x := hH.contDiffAt (isOpen_ball.mem_nhds hx)
    have hUdiff : DifferentiableAt ℝ U₀ x :=
      (hU₀.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    have hUd : ∀ᶠ ax : α × Model s.dimension in l ×ˢ 𝓝 x, DifferentiableAt ℝ (U ax.1) ax.2 := by
      filter_upwards [tendsto_fst.eventually hU,
        tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with ax ha hax
      exact (ha.1.contDiffAt (isOpen_ball.mem_nhds hax)).differentiableAt (by decide)
    have hUt : Tendsto (fun ax : α × Model s.dimension => euclideanJet (U ax.1) ax.2)
        (l ×ˢ 𝓝 x) (𝓝 (euclideanJet U₀ x)) := by
      refine euclideanJet_comp_tendsto (S := fun _ => H) (T := I)
        (hHdiff.differentiableAt (by decide))
        ((hI₀.contDiffAt (isOpen_ball.mem_nhds (hHmap hx))).differentiableAt (by decide))
        ((euclideanJet_continuousAt hHdiff).tendsto.comp tendsto_snd) (hIt _ (hHmap hx)) ?_ ?_
      · filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with ax hax
        exact (hH.contDiffAt (isOpen_ball.mem_nhds hax)).differentiableAt (by decide)
      · filter_upwards [tendsto_fst.eventually hI,
          tendsto_snd.eventually (isOpen_ball.mem_nhds (hHmap hx))] with ay ha hay
        exact (ha.1.contDiffAt (isOpen_ball.mem_nhds hay)).differentiableAt (by decide)
    have heq : V₀ =ᶠ[𝓝 x] B := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hV₀ y hy
    have hjet : euclideanJet V₀ x = euclideanJet B x := Prod.ext (hV₀ x hx) heq.fderiv_eq
    rw [← hjet]
    exact euclideanJet_affine_tendsto J₀ hc hUdiff hUt hUd
  · filter_upwards [hU, hpar, hz.eventually (d.open_source.mem_nhds hzsrc)] with a ha hdom hcenter
    have hco (x : Model s.dimension) (hx : x ∈ ball 0 r) (m : ℕ) :
        U a x (m : ℤ) ∈ ball 0 ρ :=
      mem_ball_zero_iff.mpr ((sequence_apply_le (U a x) _).trans_lt (mem_ball_zero_iff.mp (ha.2.1 hx)))
    have hchart (x : Model s.dimension) (hx : x ∈ ball 0 r) (m : ℕ) :=
      hdom.2.2 _ (ball_subset_ball hρR.le (hco x hx m))
    refine ⟨((J₀.contDiff.comp_contDiffOn ha.1).add contDiffOn_const),
      fun x hx => (hchart x hx 0).1, ?_⟩
    intro hfixed K hK hcK O hO
    let G := returnMap (g a) k backwards
    have hcenter' : d.symm (c a) = center a := d.left_inv hcenter
    have hfix' : G (d.symm (c a)) = d.symm (c a) := by rw [hcenter']; exact hfixed
    have hstep (x : Model s.dimension) (hx : x ∈ ball 0 r) (m : ℕ) :
        d.symm (U a x (↑(m + 1) : ℤ) + c a) = G (d.symm (U a x (m : ℤ) + c a)) := by
      have hres := congrArg (fun u : C₀(ℤ, Model n) => u (m : ℤ)) (ha.2.2 x hx)
      have hne : (m : ℤ) ≠ -1 := by omega
      change sequenceResidual A (F a) (hF a).1 (hF a).2 (U a x) (m : ℤ) =
        (if (m : ℤ) = -1 then B x - c₀ else 0) at hres
      rw [sequenceResidual_eval, if_pos (Int.natCast_nonneg _), if_neg hne] at hres
      have hs := sub_eq_zero.mp hres
      rw [hdom.1, centeredReturn_sub_chart (g a) z k backwards _ _ hfix' (d.map_source hcenter)] at hs
      rw [Nat.cast_succ, hs, sub_add_cancel, d.left_inv (hchart x hx m).2]
    have hiter (x : Model s.dimension) (hx : x ∈ ball 0 r) (m : ℕ) :
        G^[m] (d.symm (V a x)) = d.symm (U a x (m : ℤ) + c a) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hstep x hx m]
    have hO' : (fun y : Model n => d.symm (y + c a)) ⁻¹' O ∈ 𝓝 0 := by
      have hadd : ContinuousAt (fun y : Model n => y + c a) (0 : Model n) :=
        (continuous_id.add continuous_const).continuousAt
      have hdcont : ContinuousAt (d.symm : Model n → M) (c a) :=
        d.symm.continuousAt (d.map_source hcenter)
      have hcont : ContinuousAt (fun y : Model n => d.symm (y + c a)) 0 :=
        hdcont.comp_of_eq hadd (zero_add _)
      apply hcont.preimage_mem_nhds
      simpa only [zero_add, hcenter'] using hO
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hO'
    filter_upwards [sequence_tail_uniform hcK (ha.1.continuousOn.mono hK) hε] with m hm x hx
    change G^[m] (d.symm (V a x)) ∈ O
    rw [hiter x (hK hx)]
    exact hεsub (mem_ball_zero_iff.mpr (hm x hx))

set_option maxHeartbeats 4000000 in
private theorem continue_return_disk
    (f : Diffeo n M) (p q : M) (k i : ℕ) (backwards : Bool)
    (hp : HyperbolicPeriod f p k) (hi : i < k)
    (s : StableDisk (n := n) (returnMap f k backwards) ((f : M → M)^[i] p) q) :
    let e := chartAt (Model n) q
    let S := (e : M → Model n) ∘ s.param
    ∃ r > 0, r ≤ s.radius ∧ MapsTo s.param (ball 0 r) e.source ∧
      ∀ ε > 0, ∃ V ∈ 𝓝 p, ∃ b : WhitneyData f,
        ∀ g : Diffeo n M, InWhitneyNeighborhood b g →
        ∀ p' ∈ V, (g : M → M)^[k] p' = p' →
        ∃ T : Model s.dimension → Model n,
          ContDiffOn ℝ 1 T (ball 0 r) ∧ MapsTo T (ball 0 r) e.target ∧
          (∀ x ∈ ball 0 r, ‖T x - S x‖ < ε ∧
            ‖fderiv ℝ T x - fderiv ℝ S x‖ < ε) ∧
          ∀ U ∈ 𝓝 ((g : M → M)^[i] p'), ∀ᶠ m : ℕ in atTop,
            MapsTo ((returnMap g k backwards)^[m] ∘ e.symm ∘ T) (ball 0 r) U := by
  let e := chartAt (Model n) q
  let S := (e : M → Model n) ∘ s.param
  have hc : ContinuousAt s.param 0 :=
    s.regular.continuousOn.continuousAt (ball_mem_nhds _ s.positive)
  have he : s.param ⁻¹' e.source ∈ 𝓝 (0 : Model s.dimension) :=
    hc.preimage_mem_nhds (by rw [s.center]; exact e.open_source.mem_nhds (mem_chart_source _ q))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp he
  let τ := min R s.radius
  have hτ : 0 < τ := lt_min hR s.positive
  have hτle : τ ≤ s.radius := min_le_right _ _
  let r := τ / 2
  have hr : 0 < r := half_pos hτ
  have hrτ : r < τ := half_lt_self hτ
  have hsdom : MapsTo s.param (ball 0 τ) e.source :=
    fun x hx => hsub (ball_subset_ball (min_le_left _ _) hx)
  have hsmall : closedBall (0 : Model s.dimension) r ⊆ ball 0 τ := closedBall_subset_ball hrτ
  have hSreg : ContDiffOn ℝ 1 S (ball 0 τ) := disk_chart_regular s hτle hsdom
  refine ⟨r, hr, hrτ.le.trans hτle, hsdom.mono_left (ball_subset_ball hrτ.le), ?_⟩
  let z := (f : M → M)^[i] p
  let d := chartAt (Model n) z
  let α := Diffeo n M × M
  let l : Filter α := whitneyFilter f p ×ˢ 𝓝 p
  let phase (a : α) := (a.1 : M → M)^[i] a.2
  obtain ⟨N, V, hsrc, hB, hVt, hV⟩ :=
    chart_tail_family l f z q k backwards (returnMap_fixed f p hp.2.1 i backwards) s
      (returnMap_green_unit f p hp i backwards) Prod.fst phase tendsto_fst (phase_tendsto f p i) hτle
  let B := (d : M → Model n) ∘ (returnMap f k backwards)^[N] ∘ s.param
  let C (g : Diffeo n M) := (e : M → Model n) ∘ (returnMap g k (!backwards))^[N] ∘ d.symm
  let T (a : α) := C a.1 ∘ V a
  have hback (x : Model s.dimension) (hx : x ∈ ball 0 τ) :
      (returnMap f k (!backwards))^[N] (d.symm (B x)) = s.param x := by
    change (returnMap f k (!backwards))^[N]
      (d.symm (d ((returnMap f k backwards)^[N] (s.param x)))) = s.param x
    rw [d.left_inv (hsrc x hx)]
    exact returnMap_iterates_cancel f k N backwards _
  have hbase (x : Model s.dimension) (hx : x ∈ ball 0 τ) :
      B x ∈ d.target ∧ (returnMap f k (!backwards))^[N] (d.symm (B x)) ∈ e.source :=
    ⟨d.map_source (hsrc x hx), (hback x hx).symm ▸ hsdom hx⟩
  have hbackdata (x : Model s.dimension) (hx : x ∈ ball 0 τ) :
      Tendsto (fun ax : α × Model s.dimension => euclideanJet (T ax.1) ax.2)
        (l ×ˢ 𝓝 x) (𝓝 (euclideanJet S x)) ∧
      ∀ᶠ ax : α × Model s.dimension in l ×ˢ 𝓝 x,
        (returnMap ax.1.1 k (!backwards))^[N] (d.symm (V ax.1 ax.2)) ∈ e.source := by
    let L := l ×ˢ 𝓝 x
    obtain ⟨ht, hdom⟩ := coordJet_return_iterate_tendsto f z q k N (!backwards)
      (hbase x hx).1 (hbase x hx).2
    change Tendsto (fun gy : Diffeo n M × Model n => euclideanJet (C gy.1) gy.2)
      (whitneyFilter f z ×ˢ 𝓝 (B x)) (𝓝 (euclideanJet (C f) (B x))) at ht
    have hF : Tendsto (fun ay : α × Model n => (ay.1.1, ay.2))
        (l ×ˢ 𝓝 (B x)) (whitneyFilter f z ×ˢ 𝓝 (B x)) :=
      (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
    have hVV : Tendsto (fun ax : α × Model s.dimension => (ax.1, V ax.1 ax.2))
        L (l ×ˢ 𝓝 (B x)) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto _).comp (hVt x hx))
    have houter : Tendsto (fun ay : α × Model n => euclideanJet (C ay.1.1) ay.2)
        (l ×ˢ 𝓝 (B x)) (𝓝 (euclideanJet (C f) (B x))) := ht.comp hF
    have hreg (g : Diffeo n M) (y : Model n) (hy : y ∈ d.target)
        (hg : (returnMap g k (!backwards))^[N] (d.symm y) ∈ e.source) :
        ContDiffAt ℝ 1 (C g) y :=
      coordJet_contDiffAt z q _ ((returnMap_contMDiff g k (!backwards)).iterate N) hy hg
    refine ⟨?_, (hF.comp hVV).eventually (hdom.mono (fun _ h => h.2))⟩
    have heq : C f ∘ B =ᶠ[𝓝 x] S := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact congrArg e (hback y hy)
    have hjet : euclideanJet (C f ∘ B) x = euclideanJet S x :=
      Prod.ext heq.eq_of_nhds heq.fderiv_eq
    rw [← hjet]
    refine euclideanJet_comp_tendsto (S := V) (S₀ := B) (T := fun a => C a.1) (T₀ := C f)
      ((hB.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide))
      ((hreg f _ (hbase x hx).1 (hbase x hx).2).differentiableAt (by decide))
      (hVt x hx) houter ?_ ?_
    · filter_upwards [tendsto_fst.eventually hV,
        tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with ax ha hax
      exact (ha.1.contDiffAt (isOpen_ball.mem_nhds hax)).differentiableAt (by decide)
    · filter_upwards [hF.eventually hdom] with ay ha
      exact (hreg _ _ ha.1 ha.2).differentiableAt (by decide)
  have hK : IsCompact (closedBall (0 : Model s.dimension) r) := isCompact_closedBall _ _
  have hdom : ∀ᶠ a in l, ∀ x ∈ closedBall (0 : Model s.dimension) r,
      (returnMap a.1 k (!backwards))^[N] (d.symm (V a x)) ∈ e.source :=
    eventually_forall_of_compact hK (fun x hx => (hbackdata x (hsmall hx)).2)
  intro ε hε
  have hclose := euclideanJet_uniform hK
    (fun x hx => hSreg.contDiffAt (isOpen_ball.mem_nhds (hsmall hx)))
    (fun x hx => (hbackdata x (hsmall hx)).1) hε
  have hgood := hV.and (hdom.and hclose)
  obtain ⟨good, hgood', W, hW, hbox⟩ := Filter.mem_prod_iff.mp hgood
  obtain ⟨b, hb⟩ := hgood'
  refine ⟨W, hW, b, fun g hg p' hp' hperiod => ?_⟩
  let a : α := (g, p')
  have ha := hbox (show a ∈ good ×ˢ W from ⟨hb g hg, hp'⟩)
  have hVreg : ContDiffOn ℝ 1 (V a) (ball 0 τ) := ha.1.1
  have hVmap : MapsTo (V a) (ball 0 τ) d.target := ha.1.2.1
  have hloc (x : Model s.dimension) (hx : x ∈ ball 0 r) :=
    ha.2.1 x (ball_subset_closedBall hx)
  refine ⟨T a, ?_, fun x hx => e.map_source (hloc x hx),
    fun x hx => ha.2.2 x (ball_subset_closedBall hx), ?_⟩
  · intro x hx
    have hx' := hsmall (ball_subset_closedBall hx)
    have hC : ContDiffAt ℝ 1 (C g) (V a x) :=
      coordJet_contDiffAt z q _ ((returnMap_contMDiff g k (!backwards)).iterate N)
        (hVmap hx') (hloc x hx)
    exact (hC.comp x (hVreg.contDiffAt (isOpen_ball.mem_nhds hx'))).contDiffWithinAt
  · intro U hU
    have hfixed : returnMap g k backwards (phase a) = phase a :=
      returnMap_fixed g p' hperiod i backwards
    have htail := ha.1.2.2 hfixed _ hsmall hK U hU
    obtain ⟨N', hN'⟩ := eventually_atTop.mp htail
    have hcancel : LeftInverse ((returnMap g k backwards)^[N]) ((returnMap g k (!backwards))^[N]) := by
      simpa only [Bool.not_not] using returnMap_iterates_cancel g k N (!backwards)
    have hstart (x : Model s.dimension) (hx : x ∈ ball 0 r) :
        (returnMap g k backwards)^[N] (e.symm (T a x)) = d.symm (V a x) := by
      change (returnMap g k backwards)^[N] (e.symm
        (e ((returnMap g k (!backwards))^[N] (d.symm (V a x))))) = _
      rw [e.left_inv (hloc x hx)]
      exact hcancel _
    refine eventually_atTop.mpr ⟨N' + N, fun m hm x hx => ?_⟩
    change (returnMap g k backwards)^[m] (e.symm (T a x)) ∈ U
    have hlarge : N ≤ m := by omega
    rw [← Nat.sub_add_cancel hlarge, Function.iterate_add_apply, hstart x hx]
    exact hN' (m - N) (by omega) (ball_subset_closedBall hx)

end Continuation
end OMA

open Function Set Filter Metric OMA

theorem OMA.solution : type_of% @OMA.S_mo_394898.main := by
  intro n M _ _ _ _ _ _ f p q k hp hhom P hP Q hQ
  obtain ⟨hq, pₛ, ⟨i, hi, rfl⟩, pᵤ, ⟨j, hj, rfl⟩, s, u, htrans⟩ := hhom
  let e := chartAt (Model n) q
  let S := (e : _ → _) ∘ s.param
  let U := (e : _ → _) ∘ u.param
  obtain ⟨rₛ, hrₛ, hleS, hmS, hcontS⟩ := continue_return_disk f p q k i false hp hi s
  obtain ⟨rᵤ, hrᵤ, hleU, hmU, hcontU⟩ := continue_return_disk f p q k j true hp hj u
  obtain ⟨W, hW, hperiod⟩ := continue_period f p q k hp hq
  have hqe := mem_chart_source (Model n) q
  have hqLeft := e.left_inv hqe
  have hlocal : ((e.symm : _ → _) ⁻¹' (Q ∩ W)) ∈ 𝓝 (e q) := by
    apply (e.symm.continuousAt (e.map_source hqe)).preimage_mem_nhds
    simpa only [hqLeft] using inter_mem hQ hW
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hlocal
  have hS0 : S 0 = e q := congrArg e s.center
  have hU0 : U 0 = e q := congrArg e u.center
  have ⟨hcinj, hcsurj⟩ := chart_derivative_inverses q q hqe
  have hSd : Injective (fderiv ℝ S 0) := by
    rw [disk_chart_derivative s]
    exact hcinj.injective.comp s.injectiveDerivative
  have hUd : Injective (fderiv ℝ U 0) := by
    rw [disk_chart_derivative u]
    exact hcinj.injective.comp u.injectiveDerivative
  have hD : Surjective (differenceDerivative (fderiv ℝ S 0) (fderiv ℝ U 0)) := by
    rw [disk_chart_derivative s, disk_chart_derivative u]
    apply differenceDerivative_postcomp_surjective _ _ _ hcsurj.surjective
    exact (differenceDerivative_surjective _ _).mpr htrans
  obtain ⟨ε, hε, hcross⟩ := transverse_crossing hrₛ hrᵤ (disk_chart_regular s hleS hmS)
    (disk_chart_regular u hleU hmU) (hS0.trans hU0.symm) hSd hUd hD hρ
  obtain ⟨Vₛ, hVₛ, bₛ, hbₛ⟩ := hcontS ε hε
  obtain ⟨Vᵤ, hVᵤ, bᵤ, hbᵤ⟩ := hcontU ε hε
  obtain ⟨b₀, hb₀⟩ := hperiod (P ∩ (Vₛ ∩ Vᵤ)) (inter_mem hP (inter_mem hVₛ hVᵤ))
  refine ⟨combineWhitney b₀ (combineWhitney bₛ bᵤ), fun g hg => ?_⟩
  obtain ⟨hg₀, hg'⟩ := combineWhitney_refines _ _ hg
  obtain ⟨hgₛ, hgᵤ⟩ := combineWhitney_refines _ _ hg'
  obtain ⟨p', hp'V, hp', hdisj⟩ := hb₀ g hg₀
  obtain ⟨S', hS', hmS', hnS', hcS'⟩ := hbₛ g hgₛ p' hp'V.2.1 hp'.2.1
  obtain ⟨U', hU', hmU', hnU', hcU'⟩ := hbᵤ g hgᵤ p' hp'V.2.2 hp'.2.1
  obtain ⟨a, ha, b, hb, heq, hz, hinja, hinjb, hsurj⟩ :=
    hcross S' U' hS' hU' hnS' hnU'
  have hz' : S' a ∈ ball (S 0) ρ := hz
  rw [hS0] at hz'
  have hQW : e.symm (S' a) ∈ Q ∩ W := hρsub hz'
  refine ⟨p', hp'V.1, e.symm (S' a), hQW.1, hp', ?_⟩
  refine ⟨fun horb => Set.disjoint_left.mp hdisj hQW.2 horb,
    (g : _ → _)^[i] p', ⟨i, hi, rfl⟩, (g : _ → _)^[j] p', ⟨j, hj, rfl⟩, ?_⟩
  obtain ⟨s', -, hs'd⟩ := disk_from_chart hS' hmS' hcS' ha hinja
  have hu' := disk_from_chart hU' hmU' hcU' hb hinjb
  rw [← heq] at hu'
  obtain ⟨u', -, hu'd⟩ := hu'
  refine ⟨s', u', ?_⟩
  rw [hs'd, hu'd]
  apply (differenceDerivative_surjective _ _).mp
  apply differenceDerivative_postcomp_surjective _ _ _ _ hsurj
  have htar := hmS' ha
  have hinv := (chart_derivative_inverses q (e.symm (S' a)) (e.map_target htar)).1
  rw [e.right_inv htar] at hinv
  exact hinv.surjective


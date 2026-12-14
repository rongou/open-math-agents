import OMAStatements.S_mo_245082

namespace OMA.R_mo_245082_R1

-- Credit: @bigdegenenergy
open scoped lp
open OMA.S_mo_245082 (coefficient)

/-- Dependent left vectors admit an explicit norm-controlled compression. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (x w : ℓ²(G, ℂ)),
    (x = 0 ∨ ∃ c : ℂ, w = c • x) →
    ∃ u : ℓ²(G, ℂ),
      (∀ s : G, coefficient u u s = coefficient x x s + coefficient w w s) ∧
      ∀ y z : ℓ²(G, ℂ), ∃ v : ℓ²(G, ℂ),
        ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 ∧
        ∀ s : G, coefficient u v s = coefficient x y s - coefficient w z s

/-- For two independent left vectors, only the positive diagonal needs to be realized.
No assertion about right vectors or their norms is assumed in this case. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (x w : ℓ²(G, ℂ)),
    x ≠ 0 → (∀ c : ℂ, w ≠ c • x) →
    ∃ u : ℓ²(G, ℂ),
      ∀ s : G, coefficient u u s = coefficient x x s + coefficient w w s

lemma translate_mem {G : Type} [Group G] (x : ℓ²(G, ℂ)) (s : G) :
    Memℓp (fun t => x (s⁻¹ * t)) 2 := by
  apply memℓp_gen
  exact (Equiv.mulLeft s⁻¹).summable_iff.mpr ((lp.memℓp x).summable (by norm_num))

private lemma coefficient_inner {G : Type} [Group G] (x y : ℓ²(G, ℂ)) (s : G) :
    coefficient x y s = inner ℂ y (⟨_, translate_mem x s⟩ : ℓ²(G, ℂ)) := by
  rw [lp.inner_eq_tsum]
  unfold coefficient
  congr 1
  funext t
  rw [RCLike.inner_apply, mul_comm]
  rfl

private lemma coefficient_smul_left {G : Type} [Group G]
    (x y : ℓ²(G, ℂ)) (c : ℂ) (s : G) :
    coefficient (c • x) y s = c * coefficient x y s := by
  unfold coefficient
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  funext t
  ring

private lemma coefficient_smul_right {G : Type} [Group G]
    (x y : ℓ²(G, ℂ)) (c : ℂ) (s : G) :
    coefficient x (c • y) s = star c * coefficient x y s := by
  simp only [coefficient_inner, inner_smul_left]
  rfl

private lemma coefficient_sub_right {G : Type} [Group G]
    (x y z : ℓ²(G, ℂ)) (s : G) :
    coefficient x (y - z) s = coefficient x y s - coefficient x z s := by
  simp only [coefficient_inner, inner_sub_left]

private lemma rescale_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y z : E) (c : ℂ) :
    ‖((Real.sqrt (1 + ‖c‖ ^ 2) : ℝ) : ℂ)⁻¹ • (y - star c • z)‖ ^ 2 ≤
      ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  let a : ℝ := Real.sqrt (1 + ‖c‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 1 + ‖c‖ ^ 2 := Real.sq_sqrt (by positivity)
  change ‖(a : ℂ)⁻¹ • (y - star c • z)‖ ^ 2 ≤ _
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    ← div_eq_inv_mul, div_pow, div_le_iff₀ (sq_pos_of_pos ha), ha2]
  have ht : ‖y - star c • z‖ ≤ ‖y‖ + ‖c‖ * ‖z‖ := by
    simpa [norm_smul] using norm_sub_le y (star c • z)
  calc
    ‖y - star c • z‖ ^ 2 ≤ (‖y‖ + ‖c‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht _
    _ ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) * (1 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖c‖ * ‖y‖ - ‖z‖)]

/-- In the proportional case use one positive scalar to normalize both witnesses. -/
lemma dependent_case : H1 := by
  intro G _ x w h
  rcases h with rfl | ⟨c, rfl⟩
  · refine ⟨w, ?_, ?_⟩
    · intro s
      simp [coefficient]
    · intro y z
      refine ⟨-z, by simpa using le_add_of_nonneg_left (sq_nonneg ‖y‖), ?_⟩
      intro s
      rw [show coefficient (0 : ℓ²(G, ℂ)) y s = 0 by simp [coefficient]]
      simp [coefficient_inner, inner_neg_left]
  · let a : ℂ := (Real.sqrt (1 + ‖c‖ ^ 2) : ℝ)
    have ha : a ≠ 0 := by
      dsimp [a]
      exact_mod_cast (Real.sqrt_pos.2 (show 0 < 1 + ‖c‖ ^ 2 by positivity)).ne'
    have hs : star a = a := by simp [a]
    have ha2 : a ^ 2 = 1 + (‖c‖ : ℂ) ^ 2 := by
      dsimp [a]
      exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 + ‖c‖ ^ 2 by positivity)
    have hc : c * star c = (‖c‖ : ℂ) ^ 2 := Complex.mul_conj' c
    refine ⟨a • x, ?_, ?_⟩
    · intro s
      simp only [coefficient_smul_left, coefficient_smul_right]
      rw [hs]
      calc
        a * (a * coefficient x x s) = a ^ 2 * coefficient x x s := by ring
        _ = _ := by rw [ha2, ← hc]; ring
    · intro y z
      refine ⟨a⁻¹ • (y - star c • z), rescale_norm y z c, ?_⟩
      intro s
      simp only [coefficient_smul_left, coefficient_smul_right, coefficient_sub_right,
        star_inv₀, hs, star_star]
      field_simp [ha]

/-- Equal Gram kernels identify the algebraic spans isometrically, so a bounded
functional defined by pairing on the second span transports to the first. -/
private lemma gram_transfer {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : ι → E) (g : ι → F)
    (h : ∀ i j, inner ℂ (f i) (f j) = inner ℂ (g i) (g j)) (b : F) :
    ∃ v : E, ‖v‖ ≤ ‖b‖ ∧ ∀ i, inner ℂ v (f i) = inner ℂ b (g i) := by
  classical
  let A := Finsupp.linearCombination ℂ f
  let B := Finsupp.linearCombination ℂ g
  have hAB (a d : ι →₀ ℂ) : inner ℂ (A a) (A d) = inner ℂ (B a) (B d) := by
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  have hn (a : ι →₀ ℂ) : ‖A a‖ = ‖B a‖ := by
    have hsq : ‖A a‖ ^ 2 = ‖B a‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re (hAB a a)
    nlinarith [norm_nonneg (A a), norm_nonneg (B a)]
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    simpa [ha] using (hn a).symm
  let L : LinearMap.range A →ₗ[ℂ] F :=
    ((LinearMap.ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (a : ι →₀ ℂ) (ha : A a ∈ LinearMap.range A) : L ⟨A a, ha⟩ = B a := by
    simp [L, LinearMap.quotKerEquivRange_symm_apply_image]
  let D : LinearMap.range A →ₗ[ℂ] ℂ := (innerSL ℂ b).toLinearMap.comp L
  have hD (p : LinearMap.range A) : ‖D p‖ ≤ ‖b‖ * ‖p‖ := by
    rcases p with ⟨p, hp⟩
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hp
    change ‖inner ℂ b (L ⟨A a, hp⟩)‖ ≤ ‖b‖ * ‖A a‖
    rw [hL, hn]
    exact norm_inner_le_norm _ _
  obtain ⟨d, hd, hdn⟩ := exists_extension_norm_eq (LinearMap.range A)
    (D.mkContinuous ‖b‖ hD)
  let v := (InnerProductSpace.toDual ℂ E).symm d
  refine ⟨v, ?_, ?_⟩
  · rw [show ‖v‖ = ‖d‖ from (InnerProductSpace.toDual ℂ E).symm.norm_map d, hdn]
    exact D.mkContinuous_norm_le (norm_nonneg b) hD
  · intro i
    let a := Finsupp.single i (1 : ℂ)
    have hf : A a = f i := by simp [A, a]
    have hg : B a = g i := by simp [B, a]
    have ha : A a ∈ LinearMap.range A := ⟨a, rfl⟩
    rw [← hf, ← hg, show inner ℂ v (A a) = d (A a) from InnerProductSpace.toDual_symm_apply]
    rw [show d (A a) = D ⟨A a, ha⟩ from hd ⟨A a, ha⟩]
    change inner ℂ b (L ⟨A a, ha⟩) = inner ℂ b (B a)
    rw [hL]

private lemma translate_gram {G : Type} [Group G] (x : ℓ²(G, ℂ)) (r s : G) :
    inner ℂ (⟨_, translate_mem x r⟩ : ℓ²(G, ℂ)) (⟨_, translate_mem x s⟩ : ℓ²(G, ℂ)) =
      coefficient x x (r⁻¹ * s) := by
  rw [lp.inner_eq_tsum]
  unfold coefficient
  rw [← (Equiv.mulLeft r).tsum_eq (fun t : G =>
    inner ℂ (x (r⁻¹ * t)) (x (s⁻¹ * t)))]
  congr 1
  funext t
  change inner ℂ (x (r⁻¹ * (r * t))) (x (s⁻¹ * (r * t))) =
    star (x t) * x ((r⁻¹ * s)⁻¹ * t)
  rw [RCLike.inner_apply, mul_comm]
  simp [mul_assoc]

/-- The positive diagonal determines the Gram kernel of the translate orbit.
Pair the direct-sum orbit with `(y, -z)` and transfer that functional. -/
private lemma mixed_of_diagonal {G : Type} [Group G] (x w u : ℓ²(G, ℂ))
    (h : ∀ s : G, coefficient u u s = coefficient x x s + coefficient w w s)
    (y z : ℓ²(G, ℂ)) :
    ∃ v : ℓ²(G, ℂ), ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 ∧
      ∀ s : G, coefficient u v s = coefficient x y s - coefficient w z s := by
  let f (s : G) : ℓ²(G, ℂ) := ⟨_, translate_mem u s⟩
  let g (s : G) : WithLp 2 (ℓ²(G, ℂ) × ℓ²(G, ℂ)) :=
    WithLp.toLp 2 (⟨_, translate_mem x s⟩, ⟨_, translate_mem w s⟩)
  let b : WithLp 2 (ℓ²(G, ℂ) × ℓ²(G, ℂ)) := WithLp.toLp 2 (y, -z)
  have hfg (r s : G) : inner ℂ (f r) (f s) = inner ℂ (g r) (g s) := by
    rw [WithLp.prod_inner_apply]
    change inner ℂ (⟨_, translate_mem u r⟩ : ℓ²(G, ℂ)) ⟨_, translate_mem u s⟩ =
      inner ℂ (⟨_, translate_mem x r⟩ : ℓ²(G, ℂ)) ⟨_, translate_mem x s⟩ +
      inner ℂ (⟨_, translate_mem w r⟩ : ℓ²(G, ℂ)) ⟨_, translate_mem w s⟩
    simpa only [translate_gram] using h (r⁻¹ * s)
  obtain ⟨v, hv, heq⟩ := gram_transfer f g hfg b
  refine ⟨v, ?_, ?_⟩
  · calc
      ‖v‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv _
      _ = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖y‖ ^ 2 + ‖-z‖ ^ 2 = _
        rw [norm_neg]
  · intro s
    rw [coefficient_inner u v, show inner ℂ v (f s) = _ from heq s,
      WithLp.prod_inner_apply]
    change inner ℂ y (⟨_, translate_mem x s⟩ : ℓ²(G, ℂ)) +
      inner ℂ (-z) (⟨_, translate_mem w s⟩ : ℓ²(G, ℂ)) = _
    rw [inner_neg_left, ← coefficient_inner, ← coefficient_inner, sub_eq_add_neg]

/-- Split the pair into rank one (or zero) and rank two. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_245082.main := by
  intro h₁ h₂ G _ x w
  by_cases hx : x = 0
  · exact h₁ G x w (Or.inl hx)
  by_cases hw : ∃ c : ℂ, w = c • x
  · exact h₁ G x w (Or.inr hw)
  · obtain ⟨u, hu⟩ := h₂ G x w hx (fun c hc => hw ⟨c, hc⟩)
    exact ⟨u, hu, mixed_of_diagonal x w u hu⟩

end OMA.R_mo_245082_R1

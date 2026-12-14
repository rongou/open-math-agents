import OMAStatements.S_mo_117659

/-!
A conjecture on Möbius transformations — R1 Reduction

Source: https://mathoverflow.net/questions/117659
Credit: Sudharsan Rajendiran

This reduction establishes unconditional algebraic and geometric properties of the Möbius group
and round spheres on `S^n`, proving in particular that every Möbius transformation is invertible
(hence bijective), and decomposes the circle-into-circle characterization into a synthetic
general-position surjectivity upgrade and Jeffers' bijective circle-onto-circle theorem:
1. Orthogonal-sphere inversion involution and Möbius group invertibility:
   - `inversion_mem_sph`: for `1 < ‖c‖` and `x ∈ Sph n`, `x ≠ c` and the orthogonal-sphere
     inversion image `c + ((‖c‖^2 - 1) / ‖x - c‖^2) • (x - c)` lies on `Sph n`.
   - `inversion_involutive`: orthogonal-sphere inversion on `Sph n` is an exact involution.
   - `exists_inv_of_mobiusGen`, `exists_inv_isMobius`, and `bijective_of_isMobius`: every Möbius
     transformation `IsMobius n f` has a two-sided Möbius inverse `f'`, proving unconditionally
     that `Function.Bijective f` is necessary for `IsMobius n f`.
2. Linear-isometry equivariance of round `k`-spheres (`isRoundSphere_linearIsometry_image`):
   every `A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))` maps round
   spheres `IsRoundSphere n d C` onto round spheres `IsRoundSphere n d (A '' C)`.
3. Two-stage projective-upgrade (`H1`) + Jeffers' theorem (`H2`) decomposition:
   - `H1`: General-position circle-into-circle upgrade proving `Function.Bijective f` and that
     every round circle is mapped onto a round circle.
   - `H2`: Jeffers' theorem (Geometriae Dedicata 80, 2000, Theorem 3) proving that every bijection
     `f : Sph n → Sph n` (`1 < n`) mapping round circles onto round circles satisfies `IsMobius n f`.
-/

namespace OMA.R_mo_117659_R1

open OMA.S_mo_117659

private lemma norm_eq_one_of_mem_sph {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Sph n) : ‖x‖ = 1 := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

private lemma mem_sph_of_norm_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ‖x‖ = 1) : x ∈ Sph n := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

private lemma ne_of_mem_sph_of_one_lt_norm {n : ℕ}
    {x c : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Sph n) (hc : 1 < ‖c‖) :
    x ≠ c := by
  rintro rfl
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_sph hx
  linarith

private lemma inversion_mem_sph {n : ℕ}
    {x c : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Sph n) (hc : 1 < ‖c‖) :
    c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c) ∈ Sph n := by
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_sph hx
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sph_of_one_lt_norm hx hc)
  have hd_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxc)
  have hinner : 2 * inner ℝ c (x - c) = 1 - ‖c‖ ^ 2 - ‖x - c‖ ^ 2 := by
    have hsum : ‖c + (x - c)‖ ^ 2 = 1 := by
      rw [add_sub_cancel, hx1, one_pow]
    rw [norm_add_sq_real] at hsum
    linarith
  let t : ℝ := (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2
  have hsq : ‖c + t • (x - c)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hstep : ‖c‖ ^ 2 + 2 * (t * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 =
        ‖c‖ ^ 2 + t * (2 * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 := by ring
    rw [hstep, hinner]
    dsimp [t]
    field_simp [hd_pos.ne']
    ring
  have hnorm_eq : ‖c + t • (x - c)‖ = 1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · linarith [norm_nonneg (c + t • (x - c))]
  exact mem_sph_of_norm_eq_one hnorm_eq

private lemma inversion_involutive {n : ℕ}
    {x c : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Sph n) (hc : 1 < ‖c‖) :
    let y := c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c)
    c + ((‖c‖ ^ 2 - 1) / ‖y - c‖ ^ 2) • (y - c) = x := by
  intro y
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sph_of_one_lt_norm hx hc)
  have hxc_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hxc
  have hc2_pos : 0 < ‖c‖ ^ 2 - 1 := by nlinarith
  have hy_sub : y - c = ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c) :=
    add_sub_cancel_left c _
  have hy_norm : ‖y - c‖ = (‖c‖ ^ 2 - 1) / ‖x - c‖ := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hc2_pos.le (sq_nonneg _))]
    field_simp [hxc_pos.ne']
  rw [hy_norm, hy_sub, smul_smul]
  have hcoef : (‖c‖ ^ 2 - 1) / ((‖c‖ ^ 2 - 1) / ‖x - c‖) ^ 2 *
      ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) = 1 := by
    field_simp [hc2_pos.ne', hxc_pos.ne']
  rw [hcoef, one_smul, add_sub_cancel]

private lemma exists_inv_of_mobiusGen {n : ℕ} {g : Function.End (Sph n)}
    (hg : g ∈ MobiusGen n) :
    ∃ g' : Function.End (Sph n), g' ∈ MobiusGen n ∧ g * g' = 1 ∧ g' * g = 1 := by
  rcases hg with ⟨A, hA⟩ | ⟨c, hc, hinv⟩
  · let g' : Function.End (Sph n) := fun x =>
      ⟨A.symm x.1, mem_sph_of_norm_eq_one
        ((A.symm.norm_map x.1).trans (norm_eq_one_of_mem_sph x.2))⟩
    refine ⟨g', Or.inl ⟨A.symm, fun _ => rfl⟩, ?_, ?_⟩
    · funext x
      apply Subtype.ext
      change ((g (g' x) : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = x.1
      rw [hA (g' x)]
      exact A.apply_symm_apply x.1
    · funext x
      apply Subtype.ext
      change A.symm ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = x.1
      rw [hA x]
      exact A.symm_apply_apply x.1
  · refine ⟨g, Or.inr ⟨c, hc, hinv⟩, ?_, ?_⟩
    · funext x
      apply Subtype.ext
      change ((g (g x) : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = x.1
      rw [hinv (g x), hinv x]
      exact inversion_involutive x.2 hc
    · funext x
      apply Subtype.ext
      change ((g (g x) : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = x.1
      rw [hinv (g x), hinv x]
      exact inversion_involutive x.2 hc

private lemma exists_inv_isMobius {n : ℕ} {f : Sph n → Sph n} (hf : IsMobius n f) :
    ∃ f' : Sph n → Sph n, IsMobius n f' ∧ (∀ x, f (f' x) = x) ∧ (∀ x, f' (f x) = x) := by
  let fE : Function.End (Sph n) := f
  have hcl : ∃ g' : Function.End (Sph n),
      g' ∈ Submonoid.closure (MobiusGen n) ∧ fE * g' = 1 ∧ g' * fE = 1 := by
    refine Submonoid.closure_induction
      (motive := fun (g : Function.End (Sph n)) _ =>
        ∃ g' : Function.End (Sph n),
          g' ∈ Submonoid.closure (MobiusGen n) ∧ g * g' = 1 ∧ g' * g = 1)
      ?_ ?_ ?_ hf
    · intro g hg
      rcases exists_inv_of_mobiusGen hg with ⟨g', hg', h1, h2⟩
      exact ⟨g', Submonoid.subset_closure hg', h1, h2⟩
    · exact ⟨1, Submonoid.one_mem _, mul_one 1, one_mul 1⟩
    · rintro g₁ g₂ _ _ ⟨g₁', hg₁', h1R, h1L⟩ ⟨g₂', hg₂', h2R, h2L⟩
      refine ⟨g₂' * g₁', mul_mem hg₂' hg₁', ?_, ?_⟩
      · calc (g₁ * g₂) * (g₂' * g₁') = g₁ * (g₂ * g₂') * g₁' := by
              simp only [mul_assoc]
          _ = g₁ * 1 * g₁' := by rw [h2R]
          _ = 1 := by rw [mul_one, h1R]
      · calc (g₂' * g₁') * (g₁ * g₂) = g₂' * (g₁' * g₁) * g₂ := by
              simp only [mul_assoc]
          _ = g₂' * 1 * g₂ := by rw [h1L]
          _ = 1 := by rw [mul_one, h2L]
  rcases hcl with ⟨f', hf'_mem, hR, hL⟩
  refine ⟨f', hf'_mem, fun x => ?_, fun x => ?_⟩
  · exact congr_fun hR x
  · exact congr_fun hL x

private lemma bijective_of_isMobius {n : ℕ} {f : Sph n → Sph n} (hf : IsMobius n f) :
    Function.Bijective f := by
  rcases exists_inv_isMobius hf with ⟨f', _, hR, hL⟩
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

private lemma isRoundSphere_linearIsometry_image {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (A '' C) := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  let φ : EuclideanSpace ℝ (Fin (n + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    A.toLinearEquiv.toAffineEquiv.toAffineMap
  refine ⟨P.map φ, ?_, ?_, hnt.image A.injective⟩
  · rw [AffineSubspace.map_direction]
    have hlin : φ.linear = A.toLinearEquiv.toLinearMap := rfl
    rw [hlin, A.toLinearEquiv.finrank_map_eq P.direction, hdim]
  · have hcoe : ((P.map φ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) = A '' (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      AffineSubspace.coe_map φ P
    have hsph : A '' Sph n = Sph n := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_sph_of_norm_eq_one ((A.norm_map x).trans (norm_eq_one_of_mem_sph hx))
      · intro hy
        refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
        exact mem_sph_of_norm_eq_one ((A.symm.norm_map y).trans (norm_eq_one_of_mem_sph hy))
    rw [Set.image_inter A.injective, hcoe, hsph]

/-- Synthetic general-position upgrade: every map `f : Sph n → Sph n` (`1 < n`) sending round
circles into round circles whose image contains `n + 3` points with any `n + 2` in general
position is bijective and sends every round circle onto a round circle. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (f : Sph n → Sph n),
    (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
      ∃ C' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C' ∧
        ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
          ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C') →
    (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
      ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
        ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) →
    Function.Bijective f ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
        IsRoundSphere n 2
          {y : EuclideanSpace ℝ (Fin (n + 1)) |
            ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C ∧
              ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = y}

/-- Jeffers' theorem (Geometriae Dedicata 80, 2000, Theorem 3): every bijection `f : Sph n → Sph n`
(`1 < n`) that maps every round circle onto a round circle is a Möbius transformation. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (f : Sph n → Sph n),
    Function.Bijective f →
    (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
      IsRoundSphere n 2
        {y : EuclideanSpace ℝ (Fin (n + 1)) |
          ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C ∧
            ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = y}) →
    IsMobius n f

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_117659.main := by
  intro h1 h2 n hn f hcirc hgp
  rcases h1 n hn f hcirc hgp with ⟨hbij, honto⟩
  exact h2 n hn f hbij honto

end OMA.R_mo_117659_R1

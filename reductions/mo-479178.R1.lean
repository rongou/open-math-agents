import OMAStatements.S_mo_479178

/-!
Credit: @bigdegenenergy.

We split by character degree. In degree one the character is multiplicative and is
real on self-inverse classes. A non-real value must therefore occur on one of the
classes of `x` and `x⁻¹`; since their values are reciprocal, the value at `x` is
non-real. Its fourth power is one, so its real part vanishes. This argument does
not require simplicity in degree one. The higher-degree case is left open.
-/

namespace OMA.R_mo_479178_R1

private lemma degree_one_mul {G : Type} [Group G] (V : FDRep ℂ G)
    (hd : Module.finrank ℂ V = 1) (g h : G) :
    V.character (g * h) = V.character g * V.character h := by
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ g)
  obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ h)
  change V.ρ g = a • (1 : Module.End ℂ V) at ha
  change V.ρ h = b • (1 : Module.End ℂ V) at hb
  have ht (c : ℂ) : LinearMap.trace ℂ V (c • (1 : Module.End ℂ V)) = c := by
    rw [map_smul, LinearMap.trace_one, hd]
    simp
  change LinearMap.trace ℂ V (V.ρ (g * h)) =
    LinearMap.trace ℂ V (V.ρ g) * LinearMap.trace ℂ V (V.ρ h)
  rw [map_mul, ha, hb, ht, ht, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ht]

private lemma im_zero_of_sq_eq_one {z : ℂ} (hz : z ^ 2 = 1) : z.im = 0 := by
  have hf : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hf with h | h
  · simpa using congrArg Complex.im (sub_eq_zero.mp h)
  · have hz' : z = -1 := by linear_combination h
    simp [hz']

/-- The degree-one case, without a simplicity assumption. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      ∀ V : FDRep ℂ G, Module.finrank ℂ V = 1 →
        (∃ g : G, (V.character g).im ≠ 0) → (V.character x).re = 0

/-- The remaining case of simple representations of degree at least two. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      ∀ V : FDRep ℂ G, CategoryTheory.Simple V → 1 < Module.finrank ℂ V →
        (∃ g : G, (V.character g).im ≠ 0) → (V.character x).re = 0

/-- Proof of the degree-one special case. -/
theorem degree_one_case : H1 := by
  classical
  intro G _ _ hc x hx hnc V hd hn
  have hmul := degree_one_mul V hd
  have hone : V.character 1 = 1 := by simp [FDRep.char_one, hd]
  have hconj {u v : G} (h : IsConj u v) : V.character u = V.character v := by
    obtain ⟨t, ht⟩ := isConj_iff.mp h
    rw [← ht, V.char_conj]
  have hinv (u : G) : V.character u⁻¹ = (V.character u)⁻¹ := by
    have h : V.character u⁻¹ * V.character u = 1 := by
      rw [← hmul, inv_mul_cancel, hone]
    apply (mul_eq_one_iff_eq_inv₀ ?_).mp h
    intro hu
    simp [hu] at h
  have hclasses : ({ConjClasses.mk x, ConjClasses.mk x⁻¹} : Set (ConjClasses G)) =
      OMA.S_mo_479178.nonRealClasses G := by
    apply Set.eq_of_subset_of_ncard_le
    · intro c h
      rcases (show c = ConjClasses.mk x ∨ c = ConjClasses.mk x⁻¹ by simpa using h) with rfl | rfl
      · exact ⟨x, rfl, hnc⟩
      · refine ⟨x⁻¹, rfl, ?_⟩
        intro h
        exact hnc (by simpa using h.symm)
    · rw [hc, Set.ncard_pair (fun h => hnc (ConjClasses.mk_eq_mk_iff_isConj.mp h))]
    · exact Set.finite_of_ncard_ne_zero (by rw [hc]; decide)
  obtain ⟨g, hg⟩ := hn
  have hgn : ¬ IsConj g g⁻¹ := by
    intro h
    apply hg
    apply im_zero_of_sq_eq_one
    calc
      (V.character g) ^ 2 = V.character g⁻¹ * V.character g := by
        rw [pow_two]
        exact congrArg (· * V.character g) (hconj h)
      _ = 1 := by rw [← hmul, inv_mul_cancel, hone]
  have hmem : ConjClasses.mk g ∈ ({ConjClasses.mk x, ConjClasses.mk x⁻¹} : Set (ConjClasses G)) := by
    rw [hclasses]
    exact ⟨g, rfl, hgn⟩
  have hxim : (V.character x).im ≠ 0 := by
    intro hi
    apply hg
    rcases (show ConjClasses.mk g = ConjClasses.mk x ∨
      ConjClasses.mk g = ConjClasses.mk x⁻¹ by simpa using hmem) with h | h
    · rw [hconj (ConjClasses.mk_eq_mk_iff_isConj.mp h), hi]
    · rw [hconj (ConjClasses.mk_eq_mk_iff_isConj.mp h), hinv, Complex.inv_im, hi]
      simp
  have hxp : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hpow (n : ℕ) : V.character (x ^ n) = (V.character x) ^ n := by
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ, pow_succ, hmul, ih]
  have hz : (V.character x) ^ 4 = 1 := by rw [← hpow, hxp, hone]
  have hf : ((V.character x)^2 - 1) * ((V.character x)^2 + 1) = 0 := by
    linear_combination hz
  rcases mul_eq_zero.mp hf with h | h
  · exact (hxim (im_zero_of_sq_eq_one (sub_eq_zero.mp h))).elim
  · have hsq : (V.character x)^2 = -1 := by linear_combination h
    have him := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero] at him
    have hp : (V.character x).re * (V.character x).im = 0 := by
      linear_combination him / 2
    exact (mul_eq_zero.mp hp).resolve_right hxim

theorem main : H1 → H2 → type_of% @OMA.S_mo_479178.main := by
  intro h1 h2 G _ _ hc x hx hnc V hs hn
  have hd : 0 < Module.finrank ℂ V := by
    by_contra! h
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨g, hg⟩ := hn
    have hz : V.ρ g = 0 := by
      ext v
      exact hsub.elim _ _
    apply hg
    simp [FDRep.character, hz]
  by_cases h : Module.finrank ℂ V = 1
  · exact h1 G hc x hx hnc V h hn
  · exact h2 G hc x hx hnc V hs (by omega) hn

end OMA.R_mo_479178_R1

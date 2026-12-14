import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R1

-- Credit: @longvvy

/-! Group-presentation lift showing that approximate unitary representations separating
non-identity words of the Higman group imply `IsHyperlinear HigmanGroup`. -/

open Green100

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1.H2 := by
  classical
  intro hmet hwords F ε hε
  let rels : Set (FreeGroup (ZMod 4)) :=
    Set.range fun i : ZMod 4 =>
      (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹
  have hsDist_symm : ∀ {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u v = hsDist v u := by
    intro n u v
    unfold hsDist
    simp_rw [norm_sub_rev]
  have hsDist_self : ∀ {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u u = 0 := by
    intro n u
    unfold hsDist
    simp
  have hsDist_inv_one : ∀ {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u⁻¹ 1 = hsDist u 1 := by
    intro n u
    calc
      hsDist u⁻¹ 1 = hsDist (u * u⁻¹) (u * 1) := (hmet u⁻¹ 1 u).1.symm
      _ = hsDist 1 u := by rw [mul_inv_cancel, mul_one]
      _ = hsDist u 1 := hsDist_symm 1 u
  have hsDist_conj_one : ∀ {n : ℕ} (c u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist (c * u * c⁻¹) 1 = hsDist u 1 := by
    intro n c u
    calc
      hsDist (c * u * c⁻¹) 1 = hsDist (c * u * c⁻¹) (c * 1 * c⁻¹) := by
        rw [mul_one, mul_inv_cancel]
      _ = hsDist (c * u) (c * 1) := (hmet (c * u) (c * 1) c⁻¹).2.1
      _ = hsDist u 1 := (hmet u 1 c).1
  have hsDist_mul_one : ∀ {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist (u * v) 1 ≤ hsDist u 1 + hsDist v 1 := by
    intro n u v
    calc
      hsDist (u * v) 1 ≤ hsDist (u * v) u + hsDist u 1 := (hmet (u * v) u 1).2.2
      _ = hsDist (u * v) (u * 1) + hsDist u 1 := by rw [mul_one]
      _ = hsDist v 1 + hsDist u 1 := by rw [(hmet v 1 u).1]
      _ = hsDist u 1 + hsDist v 1 := add_comm _ _
  let P (w : FreeGroup (ZMod 4)) : Prop :=
    ∃ k : ℕ, ∀ {n : ℕ} (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ),
      0 ≤ δ →
      (∀ i : ZMod 4, hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) ≤ δ) →
      hsDist (FreeGroup.lift U w) 1 ≤ (k : ℝ) * δ
  let G : Subgroup (FreeGroup (ZMod 4)) :=
    { carrier := {w | P w}
      one_mem' := ⟨0, fun U δ _ _ => by simp [hsDist_self]⟩
      mul_mem' := by
        rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
        refine ⟨ka + kb, fun U δ hδ hU => ?_⟩
        rw [map_mul, Nat.cast_add, add_mul]
        exact (hsDist_mul_one _ _).trans (add_le_add (ha U δ hδ hU) (hb U δ hδ hU))
      inv_mem' := by
        rintro a ⟨ka, ha⟩
        refine ⟨ka, fun U δ hδ hU => ?_⟩
        rw [map_inv, hsDist_inv_one]
        exact ha U δ hδ hU }
  have hG_normal : G.Normal := by
    constructor
    intro a ha c
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, fun U δ hδ hU => ?_⟩
    rw [map_mul, map_mul, map_inv, hsDist_conj_one]
    exact hk U δ hδ hU
  have hR_sub : rels ⊆ (G : Set (FreeGroup (ZMod 4))) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨1, fun U δ _ hU => ?_⟩
    simp only [Nat.cast_one, one_mul]
    have hval : FreeGroup.lift U
        ((FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹) =
        ((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹ := by
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    rw [hval]
    calc
      hsDist (((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) 1
          = hsDist ((((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) * U i ^ 2) (1 * U i ^ 2) :=
        (hmet (((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) 1 (U i ^ 2)).2.1.symm
      _ = hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) := by
        rw [inv_mul_cancel_right, one_mul]
      _ ≤ δ := hU i
  have hnc_le : Subgroup.normalClosure rels ≤ G :=
    Subgroup.normalClosure_le_normal hR_sub
  let rep : HigmanGroup → FreeGroup (ZMod 4) := fun g =>
    if g = 1 then 1 else Quotient.out g
  have hrep_one : rep 1 = 1 := if_pos rfl
  have hrep_mk : ∀ g : HigmanGroup, PresentedGroup.mk rels (rep g) = g := by
    intro g
    by_cases hg : g = 1
    · subst hg
      rw [hrep_one, map_one]
    · dsimp [rep]
      rw [if_neg hg]
      exact Quotient.out_eq g
  let S : Finset (FreeGroup (ZMod 4)) :=
    ((F ×ˢ F).filter (fun xy => xy.1 ≠ xy.2)).image (fun xy => (rep xy.2)⁻¹ * rep xy.1)
  have hS : ∀ w ∈ S, (PresentedGroup.mk rels w : HigmanGroup) ≠ 1 := by
    intro w hw
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hw
    have hne : x ≠ y := (Finset.mem_filter.mp hxy).2
    rw [map_mul, map_inv, hrep_mk, hrep_mk]
    intro heq
    exact hne (inv_mul_eq_one.mp heq).symm
  let pairs := (F ×ˢ F).filter (fun xy => xy.1 * xy.2 ∈ F)
  have hpair_mem : ∀ xy ∈ pairs,
      (rep (xy.1 * xy.2))⁻¹ * (rep xy.1 * rep xy.2) ∈ G := by
    intro xy _
    apply hnc_le
    rw [← QuotientGroup.eq_one_iff]
    change PresentedGroup.mk rels ((rep (xy.1 * xy.2))⁻¹ * (rep xy.1 * rep xy.2)) = 1
    rw [map_mul, map_inv, map_mul, hrep_mk, hrep_mk, hrep_mk, inv_mul_cancel]
  let weight : HigmanGroup × HigmanGroup → ℕ := fun xy =>
    if h : xy ∈ pairs then (hpair_mem xy h).choose else 0
  let K : ℕ := pairs.sup weight + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let δ : ℝ := ε / (2 * (K : ℝ))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, U, hrel, hsep⟩ := hwords S δ hδ hS
  let θ : HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ := fun g => FreeGroup.lift U (rep g)
  refine ⟨n, θ, ?_, ?_, ?_⟩
  · intro g hg h hh hgh
    have hmem : (g, h) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hgh⟩
    have hspec := (hpair_mem (g, h) hmem).choose_spec (n := n) U δ hδ.le (fun i => (hrel i).le)
    have hle_sup : weight (g, h) ≤ pairs.sup weight := Finset.le_sup hmem
    have hk_eq : weight (g, h) = (hpair_mem (g, h) hmem).choose := dif_pos hmem
    have hk_lt : ((hpair_mem (g, h) hmem).choose : ℝ) < (K : ℝ) := by
      have : (hpair_mem (g, h) hmem).choose < K := by
        dsimp [K]
        omega
      exact_mod_cast this
    have hbound : hsDist (θ g * θ h) (θ (g * h)) ≤
        ((hpair_mem (g, h) hmem).choose : ℝ) * δ := by
      calc
        hsDist (θ g * θ h) (θ (g * h))
            = hsDist ((θ (g * h))⁻¹ * (θ g * θ h)) ((θ (g * h))⁻¹ * θ (g * h)) :=
          (hmet (θ g * θ h) (θ (g * h)) (θ (g * h))⁻¹).1.symm
        _ = hsDist (FreeGroup.lift U ((rep (g * h))⁻¹ * (rep g * rep h))) 1 := by
          rw [inv_mul_cancel]
          simp only [θ, map_mul, map_inv]
        _ ≤ ((hpair_mem (g, h) hmem).choose : ℝ) * δ := hspec
    have hmul : ((hpair_mem (g, h) hmem).choose : ℝ) * δ < ε := by
      dsimp [δ]
      calc
        ((hpair_mem (g, h) hmem).choose : ℝ) * (ε / (2 * (K : ℝ)))
            ≤ (K : ℝ) * (ε / (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    exact hbound.trans_lt hmul
  · intro _
    change hsDist (FreeGroup.lift U (rep 1)) 1 < ε
    rw [hrep_one, map_one, hsDist_self]
    exact hε
  · intro x hx y hy hne
    have hw : (rep y)⁻¹ * rep x ∈ S :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    have hlow := hsep _ hw
    have heq : hsDist (θ x) (θ y) = hsDist (FreeGroup.lift U ((rep y)⁻¹ * rep x)) 1 := by
      calc
        hsDist (θ x) (θ y) = hsDist ((θ y)⁻¹ * θ x) ((θ y)⁻¹ * θ y) :=
          (hmet (θ x) (θ y) (θ y)⁻¹).1.symm
        _ = hsDist (FreeGroup.lift U ((rep y)⁻¹ * rep x)) 1 := by
          rw [inv_mul_cancel]
          simp only [θ, map_mul, map_inv]
    exact heq ▸ hlow

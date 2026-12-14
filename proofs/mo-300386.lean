import OMAStatements.S_mo_300386

/-!
# Kostant slice complement for a principal sl2-triple

Target: `OMA.S_mo_300386.main` (MathOverflow 300386; Kostant 1963).

Let `L` be a finite-dimensional complex semisimple Lie algebra, `(h, e, f)` an `sl₂`-triple
with `finrank ℂ (ker (ad e)) = rank ℂ L`, and `x ∈ f + ker (ad e)`. We prove
`IsCompl (ker (ad e)) (range (ad x))` in two self-contained parts:

1. **Span (`ker (ad e) ⊔ range (ad x) = ⊤`):**
   Using the generalized eigenspace decomposition `L = ⨁ μ, maxGenEigenspace (ad h) μ`,
   the associative commutator identity
   `(ad e)^(m+1) (ad f) - (ad f) (ad e)^(m+1) = (m+1) (ad e)^m (ad h + m)`,
   and `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`, we show
   `Disjoint (ker (ad e)) (range (ad f))`, apply symmetry to obtain
   `IsCompl (ker (ad e)) (range (ad f))`, show every generalized weight of `ad h` on `ker (ad e)`
   is a natural number, and prove `maxGenEigenspace (ad h) μ ≤ ker (ad e) ⊔ range (ad x)` by
   downward induction on `μ.re`.
2. **Centralizer dimension bound (`rank ℂ L ≤ finrank ℂ (ker (ad x))`):**
   For a regular element `y₀`, restricting along the complex line `t ↦ x + t • (y₀ - x)` yields
   two nonzero univariate polynomials over `ℂ` (a dual-basis minor of `ad (x + t • (y₀ - x))` of
   size `finrank (range (ad x))`, and the `rank ℂ L` coefficient of its characteristic polynomial).
   A common non-root `t : ℂ` gives a regular element `y` with
   `finrank (ker (ad y)) ≤ finrank (ker (ad x))`. Since `L` is semisimple over `ℂ`,
   `engel ℂ y` is an abelian Cartan subalgebra contained in `ker (ad y)`, giving
   `rank ℂ L = finrank (engel ℂ y) ≤ finrank (ker (ad y)) ≤ finrank (ker (ad x))`.
-/

namespace OMA.Proof_mo_300386

open OMA.S_mo_300386 LieAlgebra LieModule Module Polynomial
open scoped DirectSum

universe u

noncomputable section

section Sl2Algebra

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

private lemma ad_h_mul_ad_e {h e f : L} (ht : IsSl2Triple h e f) :
    ad ℂ L h * ad ℂ L e = ad ℂ L e * (ad ℂ L h + (2 : ℂ) • 1) := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    ad_apply, leibniz_lie h e v, ht.lie_h_e_smul ℂ, smul_lie, lie_add, lie_smul]
  rw [add_comm]

private lemma ad_e_mul_ad_f_sub {h e f : L} (ht : IsSl2Triple h e f) :
    ad ℂ L e * ad ℂ L f - ad ℂ L f * ad ℂ L e = ad ℂ L h := by
  ext v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, ad_apply, leibniz_lie e f v, ht.lie_e_f,
    add_sub_cancel_right]

private lemma ad_h_mul_ad_e_pow {h e f : L} (ht : IsSl2Triple h e f) (k : ℕ) :
    ad ℂ L h * ad ℂ L e ^ k = ad ℂ L e ^ k * (ad ℂ L h + (2 * (k : ℂ)) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, smul_mul_assoc, one_mul,
      ad_h_mul_ad_e ht]
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.one_apply, map_add, map_smul, Nat.cast_add, Nat.cast_one]
    module

private lemma ad_e_pow_mul_ad_h_add {h e f : L} (ht : IsSl2Triple h e f) (k : ℕ) :
    ad ℂ L e ^ k * (ad ℂ L h + (k : ℂ) • 1) = (ad ℂ L h - (k : ℂ) • 1) * ad ℂ L e ^ k := by
  rw [sub_mul, ad_h_mul_ad_e_pow ht k, mul_add, mul_add]
  ext v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, map_smul]
  rw [add_sub_assoc, ← sub_smul]
  congr 2
  ring

private lemma ad_e_pow_succ_comm_ad_f {h e f : L} (ht : IsSl2Triple h e f) (m : ℕ) :
    ad ℂ L e ^ (m + 1) * ad ℂ L f - ad ℂ L f * ad ℂ L e ^ (m + 1) =
      ((m + 1 : ℕ) : ℂ) • (ad ℂ L e ^ m * (ad ℂ L h + (m : ℂ) • 1)) := by
  induction m with
  | zero =>
    simpa using ad_e_mul_ad_f_sub ht
  | succ m ih =>
    have hsplit :
        ad ℂ L e ^ (m + 2) * ad ℂ L f - ad ℂ L f * ad ℂ L e ^ (m + 2) =
          ad ℂ L e * (ad ℂ L e ^ (m + 1) * ad ℂ L f - ad ℂ L f * ad ℂ L e ^ (m + 1)) +
            (ad ℂ L e * ad ℂ L f - ad ℂ L f * ad ℂ L e) * ad ℂ L e ^ (m + 1) := by
      rw [pow_succ', mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc,
        sub_add_sub_cancel, ← mul_assoc, ← pow_succ']
    rw [hsplit, ih, ad_e_mul_ad_f_sub ht, ad_h_mul_ad_e_pow ht (m + 1)]
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.one_apply, map_smul, map_add, pow_succ', Nat.cast_add, Nat.cast_one]
    module

private lemma mem_maxGenEigenspace_of_lie_eq {h v : L} {μ : ℂ} (hv : ⁅h, v⁆ = μ • v) :
    v ∈ (ad ℂ L h).maxGenEigenspace μ := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  simp [hv]

private lemma lie_mem_maxGenEigenspace_ad {h u v : L} {α β : ℂ}
    (hu : u ∈ (ad ℂ L h).maxGenEigenspace α) (hv : v ∈ (ad ℂ L h).maxGenEigenspace β) :
    ⁅u, v⁆ ∈ (ad ℂ L h).maxGenEigenspace (α + β) :=
  LieModule.lie_mem_maxGenEigenspace_toEnd hu hv

private lemma ad_e_mem_maxGenEigenspace {h e f v : L} (ht : IsSl2Triple h e f) {μ : ℂ}
    (hv : v ∈ (ad ℂ L h).maxGenEigenspace μ) :
    ad ℂ L e v ∈ (ad ℂ L h).maxGenEigenspace (μ + 2) := by
  have he : e ∈ (ad ℂ L h).maxGenEigenspace (2 : ℂ) :=
    mem_maxGenEigenspace_of_lie_eq (ht.lie_h_e_smul ℂ)
  rw [add_comm]
  exact lie_mem_maxGenEigenspace_ad he hv

private lemma ad_e_pow_mem_maxGenEigenspace {h e f v : L} (ht : IsSl2Triple h e f) {μ : ℂ}
    (hv : v ∈ (ad ℂ L h).maxGenEigenspace μ) (j : ℕ) :
    (ad ℂ L e ^ j) v ∈ (ad ℂ L h).maxGenEigenspace (μ + 2 * (j : ℂ)) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h' := ad_e_mem_maxGenEigenspace ht ih
    convert h' using 2
    push_cast
    ring

private lemma ad_f_mem_maxGenEigenspace {h e f v : L} (ht : IsSl2Triple h e f) {μ : ℂ}
    (hv : v ∈ (ad ℂ L h).maxGenEigenspace μ) :
    ad ℂ L f v ∈ (ad ℂ L h).maxGenEigenspace (μ - 2) := by
  have hf : f ∈ (ad ℂ L h).maxGenEigenspace (-2 : ℂ) := by
    apply mem_maxGenEigenspace_of_lie_eq
    rw [neg_smul]
    exact ht.lie_lie_smul_f ℂ
  have h' := lie_mem_maxGenEigenspace_ad hf hv
  rw [ad_apply]
  convert h' using 2
  ring

private lemma ad_h_mapsTo_ker_ad_e {h e f : L} (ht : IsSl2Triple h e f) :
    ∀ u ∈ (ad ℂ L e).ker, ad ℂ L h u ∈ (ad ℂ L e).ker := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have h1 := congr_arg (fun T : Module.End ℂ L => T u) (ad_h_mul_ad_e ht)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    hu, map_zero] at h1
  have h2 : ad ℂ L e (ad ℂ L h u) + (2 : ℂ) • ad ℂ L e u = 0 := by
    simpa [map_add, map_smul] using h1.symm
  rw [hu, smul_zero, add_zero] at h2
  exact h2

private lemma ad_h_mapsTo_range_ad_f {h e f : L} (ht : IsSl2Triple h e f) :
    ∀ v ∈ (ad ℂ L f).range, ad ℂ L h v ∈ (ad ℂ L f).range := by
  rintro _ ⟨w, rfl⟩
  refine ⟨ad ℂ L h w - (2 : ℂ) • w, ?_⟩
  simp only [ad_apply, leibniz_lie h f w, ht.lie_lie_smul_f ℂ, neg_lie, smul_lie, lie_sub,
    lie_smul]
  abel

end Sl2Algebra

section GenEigenspaces

open Classical

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]

private lemma isInternal_maxGenEigenspace (h : L) :
    DirectSum.IsInternal (ad ℂ L h).maxGenEigenspace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.independent_maxGenEigenspace (ad ℂ L h))
    (Module.End.iSup_maxGenEigenspace_eq_top (ad ℂ L h))

private def hDecomp (h : L) :
    L ≃ₗ[ℂ] ⨁ μ : ℂ, (ad ℂ L h).maxGenEigenspace μ :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (ad ℂ L h).maxGenEigenspace)
    (isInternal_maxGenEigenspace h)).symm

private lemma hDecomp_val_congr (h u : L) {α β : ℂ} (hab : α = β) :
    ((hDecomp h u α : (ad ℂ L h).maxGenEigenspace α) : L) =
      ((hDecomp h u β : (ad ℂ L h).maxGenEigenspace β) : L) := by
  subst hab
  rfl

private lemma sum_hDecomp (h v : L) :
    ∑ μ ∈ (hDecomp h v).support, ((hDecomp h v μ : (ad ℂ L h).maxGenEigenspace μ) : L) = v := by
  have h1 : (hDecomp h).symm (hDecomp h v) = v := LinearEquiv.symm_apply_apply (hDecomp h) v
  change DirectSum.coeLinearMap (ad ℂ L h).maxGenEigenspace (hDecomp h v) = v at h1
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h1
  exact h1

private lemma hDecomp_of_mem {h v : L} {μ : ℂ} (hv : v ∈ (ad ℂ L h).maxGenEigenspace μ) :
    hDecomp h v = DirectSum.of (fun ν => (ad ℂ L h).maxGenEigenspace ν) μ ⟨v, hv⟩ := by
  apply (hDecomp h).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change v = DirectSum.coeLinearMap (ad ℂ L h).maxGenEigenspace _
  simp

private lemma hDecomp_of_sum {h : L} {s : Finset ℂ} {g : ℂ → L}
    (hg : ∀ μ ∈ s, g μ ∈ (ad ℂ L h).maxGenEigenspace μ) :
    ∀ μ, ((hDecomp h (∑ ν ∈ s, g ν) μ : (ad ℂ L h).maxGenEigenspace μ) : L) =
      if μ ∈ s then g μ else 0 := by
  intro μ
  rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hμ : μ ∈ s
  · rw [if_pos hμ, Finset.sum_eq_single μ]
    · rw [hDecomp_of_mem (hg μ hμ), DirectSum.of_eq_same]
    · intro ν hν hνμ
      rw [hDecomp_of_mem (hg ν hν), DirectSum.of_eq_of_ne _ _ _ hνμ.symm, ZeroMemClass.coe_zero]
    · intro habs
      exact absurd hμ habs
  · rw [if_neg hμ, Finset.sum_eq_zero]
    intro ν hν
    have hνμ : ν ≠ μ := fun heq => hμ (heq ▸ hν)
    rw [hDecomp_of_mem (hg ν hν), DirectSum.of_eq_of_ne _ _ _ hνμ.symm, ZeroMemClass.coe_zero]

private lemma hDecomp_ad_e_apply {h e f : L} (ht : IsSl2Triple h e f) (u : L) (μ : ℂ) :
    ((hDecomp h (ad ℂ L e u) (μ + 2) : (ad ℂ L h).maxGenEigenspace (μ + 2)) : L) =
      ad ℂ L e ((hDecomp h u μ : (ad ℂ L h).maxGenEigenspace μ) : L) := by
  let s : Finset ℂ := insert μ (hDecomp h u).support
  have hu : u = ∑ ν ∈ s, ((hDecomp h u ν : (ad ℂ L h).maxGenEigenspace ν) : L) := by
    conv_lhs => rw [← sum_hDecomp h u]
    refine Finset.sum_subset (Finset.subset_insert μ _) fun ν _ hν => ?_
    have hz : hDecomp h u ν = 0 := DFinsupp.notMem_support_iff.mp hν
    simp [hz]
  have hEu : ad ℂ L e u =
      ∑ τ ∈ s.image (· + 2), ad ℂ L e ((hDecomp h u (τ - 2) : (ad ℂ L h).maxGenEigenspace (τ - 2)) : L) := by
    conv_lhs => rw [hu, map_sum]
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hDecomp_val_congr h u (add_sub_cancel_right ν 2).symm]
  rw [hEu]
  have hmem : ∀ τ ∈ s.image (· + 2),
      ad ℂ L e ((hDecomp h u (τ - 2) : (ad ℂ L h).maxGenEigenspace (τ - 2)) : L) ∈
        (ad ℂ L h).maxGenEigenspace τ := by
    intro τ _
    have := ad_e_mem_maxGenEigenspace ht (hDecomp h u (τ - 2)).2
    simpa [sub_add_cancel] using this
  rw [hDecomp_of_sum hmem (μ + 2), if_pos (Finset.mem_image_of_mem _ (Finset.mem_insert_self μ _)),
    hDecomp_val_congr h u (add_sub_cancel_right μ 2)]

private lemma hDecomp_ad_f_apply {h e f : L} (ht : IsSl2Triple h e f) (w : L) (μ : ℂ) :
    ((hDecomp h (ad ℂ L f w) μ : (ad ℂ L h).maxGenEigenspace μ) : L) =
      ad ℂ L f ((hDecomp h w (μ + 2) : (ad ℂ L h).maxGenEigenspace (μ + 2)) : L) := by
  let s : Finset ℂ := insert (μ + 2) (hDecomp h w).support
  have hw : w = ∑ ν ∈ s, ((hDecomp h w ν : (ad ℂ L h).maxGenEigenspace ν) : L) := by
    conv_lhs => rw [← sum_hDecomp h w]
    refine Finset.sum_subset (Finset.subset_insert (μ + 2) _) fun ν _ hν => ?_
    have hz : hDecomp h w ν = 0 := DFinsupp.notMem_support_iff.mp hν
    simp [hz]
  have hFw : ad ℂ L f w =
      ∑ τ ∈ s.image (· - 2), ad ℂ L f ((hDecomp h w (τ + 2) : (ad ℂ L h).maxGenEigenspace (τ + 2)) : L) := by
    conv_lhs => rw [hw, map_sum]
    rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hDecomp_val_congr h w (sub_add_cancel ν 2).symm]
  rw [hFw]
  have hmem : ∀ τ ∈ s.image (· - 2),
      ad ℂ L f ((hDecomp h w (τ + 2) : (ad ℂ L h).maxGenEigenspace (τ + 2)) : L) ∈
        (ad ℂ L h).maxGenEigenspace τ := by
    intro τ _
    have := ad_f_mem_maxGenEigenspace ht (hDecomp h w (τ + 2)).2
    simpa [add_sub_cancel_right] using this
  have hμ_mem : μ ∈ s.image (· - 2) := by
    refine Finset.mem_image.mpr ⟨μ + 2, Finset.mem_insert_self _ _, ?_⟩
    ring
  rw [hDecomp_of_sum hmem μ, if_pos hμ_mem]

private lemma hDecomp_mem_ker_ad_e {h e f : L} (ht : IsSl2Triple h e f) {u : L}
    (hu : u ∈ (ad ℂ L e).ker) (μ : ℂ) :
    ((hDecomp h u μ : (ad ℂ L h).maxGenEigenspace μ) : L) ∈ (ad ℂ L e).ker := by
  rw [LinearMap.mem_ker] at hu ⊢
  rw [← hDecomp_ad_e_apply ht u μ, hu, map_zero]
  rfl

private lemma exists_nat_of_mem_ker_ad_e_maxGenEigenspace {h e f : L} (ht : IsSl2Triple h e f)
    {μ : ℂ} {u : L} (hu0 : u ≠ 0) (hue : u ∈ (ad ℂ L e).ker)
    (huμ : u ∈ (ad ℂ L h).maxGenEigenspace μ) :
    ∃ n : ℕ, μ = (n : ℂ) := by
  let S : Submodule ℂ L := (ad ℂ L e).ker ⊓ (ad ℂ L h).maxGenEigenspace μ
  have hS_inv : ∀ v ∈ S, ad ℂ L h v ∈ S := fun v ⟨hve, hvμ⟩ =>
    ⟨ad_h_mapsTo_ker_ad_e ht v hve,
      Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ hvμ⟩
  have : Nontrivial S := ⟨⟨⟨u, hue, huμ⟩, 0, by intro h0; exact hu0 (congr_arg Subtype.val h0)⟩⟩
  let H_S : Module.End ℂ S := (ad ℂ L h).restrict hS_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue H_S
  obtain ⟨⟨v, hve, hvμ⟩, hv_eig⟩ := hlam.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun h0 => hv_eig.2 (Subtype.ext h0)
  have hhv : ⁅h, v⁆ = lam • v := by
    have h1 := congr_arg Subtype.val hv_eig.apply_eq_smul
    simpa [H_S] using h1
  have hv_lam : v ∈ (ad ℂ L h).maxGenEigenspace lam := mem_maxGenEigenspace_of_lie_eq hhv
  have hlam_eq : lam = μ := by
    by_contra hne
    have hdisj : Disjoint ((ad ℂ L h).maxGenEigenspace lam) ((ad ℂ L h).maxGenEigenspace μ) :=
      (Module.End.independent_maxGenEigenspace (ad ℂ L h)).pairwiseDisjoint hne
    have hv_bot : v ∈ (⊥ : Submodule ℂ L) := hdisj.le_bot ⟨hv_lam, hvμ⟩
    exact hv0 hv_bot
  subst hlam_eq
  have hprim : ht.HasPrimitiveVectorWith v lam :=
    ⟨hv0, hhv, LinearMap.mem_ker.mp hve⟩
  exact hprim.exists_nat

private lemma disjoint_ker_ad_e_range_ad_f {h e f : L} (ht : IsSl2Triple h e f) :
    Disjoint (ad ℂ L e).ker (ad ℂ L f).range := by
  rw [disjoint_iff]
  by_contra hne
  let S : Submodule ℂ L := (ad ℂ L e).ker ⊓ (ad ℂ L f).range
  have hS_inv : ∀ v ∈ S, ad ℂ L h v ∈ S := fun v ⟨hve, hvf⟩ =>
    ⟨ad_h_mapsTo_ker_ad_e ht v hve, ad_h_mapsTo_range_ad_f ht v hvf⟩
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  let H_S : Module.End ℂ S := (ad ℂ L h).restrict hS_inv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue H_S
  obtain ⟨⟨v, hve, hvf⟩, hv_eig⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun h0 => hv_eig.2 (Subtype.ext h0)
  have hhv : ⁅h, v⁆ = μ • v := by
    have h1 := congr_arg Subtype.val hv_eig.apply_eq_smul
    simpa [H_S] using h1
  have hvμ : v ∈ (ad ℂ L h).maxGenEigenspace μ := mem_maxGenEigenspace_of_lie_eq hhv
  obtain ⟨n, rfl⟩ := exists_nat_of_mem_ker_ad_e_maxGenEigenspace ht hv0 hve hvμ
  obtain ⟨w₀, hw₀⟩ := hvf
  let w : L := ((hDecomp h w₀ ((n : ℂ) + 2) : (ad ℂ L h).maxGenEigenspace ((n : ℂ) + 2)) : L)
  have hw_mem : w ∈ (ad ℂ L h).maxGenEigenspace ((n : ℂ) + 2) := (hDecomp h w₀ ((n : ℂ) + 2)).2
  have hFw : ad ℂ L f w = v := by
    have h1 := hDecomp_ad_f_apply ht w₀ (n : ℂ)
    rw [hw₀, hDecomp_of_mem hvμ] at h1
    simpa [w] using h1.symm
  have hw0 : w ≠ 0 := fun h0 => hv0 (by rw [← hFw, h0, map_zero])
  have h_exists_zero : ∃ m : ℕ, (ad ℂ L e ^ m) w = 0 := by
    by_contra! hnz
    let ev (j : ℕ) : ℂ := (n : ℂ) + 2 + 2 * (j : ℂ)
    have hev_inj : Function.Injective ev := fun a b hab => by
      have : (2 : ℂ) * (a : ℂ) = 2 * (b : ℂ) := by
        have := sub_eq_zero.mpr hab
        have h' : (2 : ℂ) * ((a : ℂ) - (b : ℂ)) = 0 := by
          linear_combination this
        rcases mul_eq_zero.mp h' with h2 | hsub
        · norm_num at h2
        · rw [sub_eq_zero.mp hsub]
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this)
    have hli : LinearIndependent ℂ (fun j : ℕ => (ad ℂ L e ^ j) w) :=
      iSupIndep.linearIndependent _
        ((Module.End.independent_maxGenEigenspace (ad ℂ L h)).comp hev_inj)
        (fun j => ad_e_pow_mem_maxGenEigenspace ht hw_mem j)
        hnz
    have : Finite ℕ := hli.finite
    exact Set.infinite_univ (Set.toFinite (Set.univ : Set ℕ))
  obtain ⟨k, hkne, hkzero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hw0 h_exists_zero
  have hcomm := congr_arg (fun T : Module.End ℂ L => T w) (ad_e_pow_succ_comm_ad_f ht k)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at hcomm
  have hlhs1 : (ad ℂ L e ^ (k + 1)) (ad ℂ L f w) = 0 := by
    rw [hFw, pow_succ, Module.End.mul_apply, LinearMap.mem_ker.mp hve, map_zero]
  have hlhs2 : ad ℂ L f ((ad ℂ L e ^ (k + 1)) w) = 0 := by
    rw [hkzero, map_zero]
  rw [hlhs1, hlhs2, sub_self] at hcomm
  have h_eq0 : (ad ℂ L e ^ k * (ad ℂ L h + (k : ℂ) • 1)) w = 0 :=
    (smul_eq_zero.mp hcomm.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  rw [ad_e_pow_mul_ad_h_add ht k] at h_eq0
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero] at h_eq0
  have h_in_k : (ad ℂ L e ^ k) w ∈ (ad ℂ L h).maxGenEigenspace (k : ℂ) :=
    mem_maxGenEigenspace_of_lie_eq h_eq0
  have h_in_shift : (ad ℂ L e ^ k) w ∈ (ad ℂ L h).maxGenEigenspace ((n : ℂ) + 2 + 2 * (k : ℂ)) :=
    ad_e_pow_mem_maxGenEigenspace ht hw_mem k
  have hne_ev : (k : ℂ) ≠ (n : ℂ) + 2 + 2 * (k : ℂ) := by
    intro heq
    have hsum : ((n + 2 + k : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination -heq
    exact Nat.cast_ne_zero.mpr (by omega) hsum
  have hdisj := (Module.End.independent_maxGenEigenspace (ad ℂ L h)).pairwiseDisjoint hne_ev
  exact hkne (hdisj.le_bot ⟨h_in_k, h_in_shift⟩)

private lemma isCompl_ker_ad_e_range_ad_f {h e f : L} (ht : IsSl2Triple h e f) :
    IsCompl (ad ℂ L e).ker (ad ℂ L f).range := by
  have hdisj_ef : Disjoint (ad ℂ L e).ker (ad ℂ L f).range :=
    disjoint_ker_ad_e_range_ad_f ht
  have hdisj_fe : Disjoint (ad ℂ L f).ker (ad ℂ L e).range :=
    disjoint_ker_ad_e_range_ad_f ht.symm
  have h_le1 : finrank ℂ (ad ℂ L e).ker ≤ finrank ℂ (ad ℂ L f).ker := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ad ℂ L e).ker (ad ℂ L f).range
    rw [hdisj_ef.eq_bot, finrank_bot, add_zero] at h1
    have h2 : finrank ℂ ↥((ad ℂ L e).ker ⊔ (ad ℂ L f).range) ≤ finrank ℂ L :=
      Submodule.finrank_le ((ad ℂ L e).ker ⊔ (ad ℂ L f).range)
    have h3 := LinearMap.finrank_range_add_finrank_ker (ad ℂ L f)
    omega
  have h_le2 : finrank ℂ (ad ℂ L f).ker ≤ finrank ℂ (ad ℂ L e).ker := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ad ℂ L f).ker (ad ℂ L e).range
    rw [hdisj_fe.eq_bot, finrank_bot, add_zero] at h1
    have h2 : finrank ℂ ↥((ad ℂ L f).ker ⊔ (ad ℂ L e).range) ≤ finrank ℂ L :=
      Submodule.finrank_le ((ad ℂ L f).ker ⊔ (ad ℂ L e).range)
    have h3 := LinearMap.finrank_range_add_finrank_ker (ad ℂ L e)
    omega
  have hsup : (ad ℂ L e).ker ⊔ (ad ℂ L f).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ad ℂ L e).ker (ad ℂ L f).range
    rw [hdisj_ef.eq_bot, finrank_bot, add_zero] at h1
    have h3 := LinearMap.finrank_range_add_finrank_ker (ad ℂ L f)
    omega
  exact ⟨hdisj_ef, codisjoint_iff.mpr hsup⟩

private lemma ker_ad_e_sup_range_ad_x_eq_top {h e f x : L} (ht : IsSl2Triple h e f)
    (hx : x - f ∈ (ad ℂ L e).ker) :
    (ad ℂ L e).ker ⊔ (ad ℂ L x).range = ⊤ := by
  let z : L := x - f
  have hxz : x = f + z := by simp [z]
  have hA_fin : {μ : ℂ | (ad ℂ L h).maxGenEigenspace μ ≠ ⊥}.Finite := by
    have h_ind := Module.End.independent_maxGenEigenspace (ad ℂ L h)
    let A := {μ : ℂ | (ad ℂ L h).maxGenEigenspace μ ≠ ⊥}
    have h_choose : ∀ μ : A, ∃ v : L, v ∈ (ad ℂ L h).maxGenEigenspace μ.1 ∧ v ≠ 0 := by
      intro μ
      exact Submodule.exists_mem_ne_zero_of_ne_bot μ.2
    have hli : LinearIndependent ℂ (fun μ : A => (h_choose μ).choose) :=
      iSupIndep.linearIndependent _
        (h_ind.comp Subtype.val_injective)
        (fun μ => (h_choose μ).choose_spec.1)
        (fun μ => (h_choose μ).choose_spec.2)
    have : Finite A := hli.finite
    exact Set.toFinite A
  let A : Finset ℂ := hA_fin.toFinset
  have hA_mem : ∀ μ : ℂ, μ ∈ A ↔ (ad ℂ L h).maxGenEigenspace μ ≠ ⊥ := by
    intro μ
    simp [A]
  have h_step : ∀ m : ℕ, ∀ μ : ℂ, (A.filter (fun ν => μ.re < ν.re)).card = m →
      (ad ℂ L h).maxGenEigenspace μ ≤ (ad ℂ L e).ker ⊔ (ad ℂ L x).range := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro μ hcard v hv
      have hcomp := isCompl_ker_ad_e_range_ad_f ht
      have hv_top : v ∈ (ad ℂ L e).ker ⊔ (ad ℂ L f).range := by
        rw [hcomp.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hv_top with ⟨u, hu_ker, _, ⟨w, rfl⟩, huv⟩
      let uμ : L := ((hDecomp h u μ : (ad ℂ L h).maxGenEigenspace μ) : L)
      let w₂ : L := ((hDecomp h w (μ + 2) : (ad ℂ L h).maxGenEigenspace (μ + 2)) : L)
      have hv_eq : v = uμ + ad ℂ L f w₂ := by
        have h1 : hDecomp h (u + ad ℂ L f w) μ = hDecomp h v μ :=
          congr_arg (fun y => hDecomp h y μ) huv
        rw [map_add, DFinsupp.add_apply, hDecomp_of_mem hv] at h1
        have h2 := congr_arg Subtype.val h1
        simp only [Submodule.coe_add, DirectSum.of_eq_same] at h2
        rw [hDecomp_ad_f_apply ht w μ] at h2
        exact h2.symm
      have huμ_ker : uμ ∈ (ad ℂ L e).ker := hDecomp_mem_ker_ad_e ht hu_ker μ
      have hzw_mem : ad ℂ L z w₂ ∈ (ad ℂ L e).ker ⊔ (ad ℂ L x).range := by
        have hz_sum : z = ∑ ν ∈ (hDecomp h z).support,
            ((hDecomp h z ν : (ad ℂ L h).maxGenEigenspace ν) : L) := (sum_hDecomp h z).symm
        have had_sum : ad ℂ L z w₂ = ∑ ν ∈ (hDecomp h z).support,
            ⁅((hDecomp h z ν : (ad ℂ L h).maxGenEigenspace ν) : L), w₂⁆ := by
          conv_lhs => rw [hz_sum, map_sum, LinearMap.sum_apply]
          rfl
        rw [had_sum]
        refine Submodule.sum_mem _ fun ν hν => ?_
        have hzν_ne : ((hDecomp h z ν : (ad ℂ L h).maxGenEigenspace ν) : L) ≠ 0 := by
          intro h0
          exact (DFinsupp.mem_support_iff.mp hν) (Subtype.ext h0)
        have hzν_ker : ((hDecomp h z ν : (ad ℂ L h).maxGenEigenspace ν) : L) ∈ (ad ℂ L e).ker :=
          hDecomp_mem_ker_ad_e ht hx ν
        obtain ⟨n, rfl⟩ := exists_nat_of_mem_ker_ad_e_maxGenEigenspace ht hzν_ne hzν_ker (hDecomp h z ν).2
        have hbr_mem : ⁅((hDecomp h z (n : ℂ) : (ad ℂ L h).maxGenEigenspace (n : ℂ)) : L), w₂⁆ ∈
            (ad ℂ L h).maxGenEigenspace ((n : ℂ) + (μ + 2)) :=
          lie_mem_maxGenEigenspace_ad (hDecomp h z (n : ℂ)).2 (hDecomp h w (μ + 2)).2
        by_cases hbot : (ad ℂ L h).maxGenEigenspace ((n : ℂ) + (μ + 2)) = ⊥
        · rw [hbot] at hbr_mem
          rw [(Submodule.mem_bot ℂ).mp hbr_mem]
          exact zero_mem _
        · have hre_lt : μ.re < ((n : ℂ) + (μ + 2)).re := by
            simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hsub : A.filter (fun τ => ((n : ℂ) + (μ + 2)).re < τ.re) ⊂
              A.filter (fun τ => μ.re < τ.re) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun τ hτ => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter] at hτ ⊢
              exact ⟨hτ.1, lt_trans hre_lt hτ.2⟩
            · have hin : (n : ℂ) + (μ + 2) ∈ A.filter (fun τ => μ.re < τ.re) := by
                rw [Finset.mem_filter]
                exact ⟨(hA_mem _).mpr hbot, hre_lt⟩
              rw [← heq, Finset.mem_filter] at hin
              exact lt_irrefl _ hin.2
          have hlt_card : (A.filter (fun τ => ((n : ℂ) + (μ + 2)).re < τ.re)).card < m := by
            rw [← hcard]
            exact Finset.card_lt_card hsub
          exact ih _ hlt_card ((n : ℂ) + (μ + 2)) rfl hbr_mem
      have hv_rw : v = uμ + ad ℂ L x w₂ - ad ℂ L z w₂ := by
        rw [hv_eq, hxz, map_add, LinearMap.add_apply]
        abel
      rw [hv_rw]
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left huμ_ker)
          (Submodule.mem_sup_right (LinearMap.mem_range_self (ad ℂ L x) w₂)))
        hzw_mem
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (ad ℂ L h)]
  exact iSup_le fun μ => h_step _ μ rfl

end GenEigenspaces

section CentralizerDim

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]

private lemma isCartanSubalgebra_engel_of_isRegular {y : L} (hy : LieAlgebra.IsRegular ℂ y) :
    LieSubalgebra.IsCartanSubalgebra (LieSubalgebra.engel ℂ y) := by
  have hLK : finrank ℂ L ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel ℂ y⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro z hz
  set Ey : {LieSubalgebra.engel ℂ w | w ∈ LieSubalgebra.engel ℂ y} :=
    ⟨LieSubalgebra.engel ℂ y, y, LieSubalgebra.self_mem_engel ℂ y, rfl⟩
  suffices IsBot Ey from @this ⟨LieSubalgebra.engel ℂ z, z, hz, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin hLK (LieSubalgebra.engel ℂ y) Ey le_rfl
  rintro ⟨_, w, hw, rfl⟩ hwy
  suffices finrank ℂ (LieSubalgebra.engel ℂ y) ≤ finrank ℂ (LieSubalgebra.engel ℂ w) by
    suffices LieSubalgebra.engel ℂ w = LieSubalgebra.engel ℂ y from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hwy this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy]
  exact LieAlgebra.rank_le_finrank_engel ℂ w

private lemma rank_le_finrank_ker_ad_of_isRegular [IsSemisimple ℂ L] {y : L}
    (hy : LieAlgebra.IsRegular ℂ y) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (ad ℂ L y).ker := by
  have : LieSubalgebra.IsCartanSubalgebra (LieSubalgebra.engel ℂ y) :=
    isCartanSubalgebra_engel_of_isRegular hy
  have : IsLieAbelian (LieSubalgebra.engel ℂ y) := inferInstance
  have hle : (LieSubalgebra.engel ℂ y : Submodule ℂ L) ≤ (ad ℂ L y).ker := by
    intro z hz
    rw [LinearMap.mem_ker, ad_apply]
    have h0 : ⁅(⟨y, LieSubalgebra.self_mem_engel ℂ y⟩ : LieSubalgebra.engel ℂ y),
        (⟨z, hz⟩ : LieSubalgebra.engel ℂ y)⁆ = 0 := by
      simp [trivial_lie_zero]
    exact congr_arg Subtype.val h0
  calc
    LieAlgebra.rank ℂ L = finrank ℂ (LieSubalgebra.engel ℂ y) :=
      ((LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy).symm
    _ ≤ finrank ℂ (ad ℂ L y).ker := Submodule.finrank_mono hle

private lemma rank_le_finrank_ker_ad [IsSemisimple ℂ L] (x : L) :
    LieAlgebra.rank ℂ L ≤ finrank ℂ (ad ℂ L x).ker := by
  classical
  obtain ⟨y₀, hy₀⟩ := LieAlgebra.exists_isRegular ℂ L
  let u : L := y₀ - x
  let r : ℕ := finrank ℂ (ad ℂ L x).range
  let br : Basis (Fin r) ℂ (ad ℂ L x).range := Module.finBasis ℂ (ad ℂ L x).range
  have hv_ex : ∀ j : Fin r, ∃ v : L, ad ℂ L x v = (br j : L) :=
    fun j => LinearMap.mem_range.mp (br j).2
  let v : Fin r → L := fun j => (hv_ex j).choose
  have hv_spec : ∀ j : Fin r, ad ℂ L x (v j) = (br j : L) :=
    fun j => (hv_ex j).choose_spec
  let proj : L →ₗ[ℂ] (ad ℂ L x).range :=
    Submodule.projectionOnto _ _ (ad ℂ L x).range.exists_isCompl.choose_spec
  have hproj : ∀ w : (ad ℂ L x).range, proj w = w := fun w =>
    Submodule.projectionOnto_apply_left (ad ℂ L x).range.exists_isCompl.choose_spec w
  let φ : Fin r → L →ₗ[ℂ] ℂ := fun i => (br.coord i).comp proj
  have hφv : ∀ i j : Fin r, φ i (ad ℂ L x (v j)) = if i = j then 1 else 0 := by
    intro i j
    simp only [φ, LinearMap.comp_apply, hv_spec j, hproj (br j), Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, eq_comm]
  let M_minor : Matrix (Fin r) (Fin r) ℂ[X] :=
    Matrix.of fun i j => C (φ i (ad ℂ L x (v j))) + X * C (φ i (ad ℂ L u (v j)))
  let p : ℂ[X] := M_minor.det
  have hp_eval : ∀ t : ℂ, p.eval t =
      (Matrix.of fun i j : Fin r => φ i (ad ℂ L (x + t • u) (v j))).det := by
    intro t
    change Polynomial.evalRingHom t M_minor.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_minor, Matrix.of_apply,
      coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hp0 : p.eval 0 = 1 := by
    rw [hp_eval 0]
    have h1 : (Matrix.of fun i j : Fin r => φ i (ad ℂ L (x + (0 : ℂ) • u) (v j))) = 1 := by
      ext i j
      simp only [Matrix.of_apply, zero_smul, add_zero, hφv, Matrix.one_apply]
    rw [h1, Matrix.det_one]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hp0
    exact zero_ne_one hp0
  let d : ℕ := finrank ℂ L
  let b : Basis (Fin d) ℂ L := Module.finBasis ℂ L
  let Ax : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (ad ℂ L x)
  let Au : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (ad ℂ L u)
  let M_ad : Matrix (Fin d) (Fin d) ℂ[X] :=
    Matrix.of fun i j => C (Ax i j) + X * C (Au i j)
  let q : ℂ[X] := M_ad.charpoly.coeff (LieAlgebra.rank ℂ L)
  have hq_eval : ∀ t : ℂ, q.eval t = (ad ℂ L (x + t • u)).charpoly.coeff (LieAlgebra.rank ℂ L) := by
    intro t
    have hmap : M_ad.map (Polynomial.evalRingHom t) = LinearMap.toMatrix b b (ad ℂ L (x + t • u)) := by
      ext i j
      simp only [Matrix.map_apply, M_ad, Matrix.of_apply, coe_evalRingHom, eval_add, eval_mul,
        eval_C, eval_X, Ax, Au, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← coe_evalRingHom, ← coeff_map, ← Matrix.charpoly_map, hmap, LinearMap.charpoly_toMatrix]
  have hq1 : q.eval 1 ≠ 0 := by
    rw [hq_eval 1]
    have hx1 : x + (1 : ℂ) • u = y₀ := by simp [u]
    rw [hx1]
    exact (LieAlgebra.isRegular_def ℂ y₀).mp hy₀
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hq1
    exact hq1 rfl
  have hpq_ne : p * q ≠ 0 := mul_ne_zero hp_ne hq_ne
  have h_exists_t : ∃ t : ℂ, (p * q).eval t ≠ 0 := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (p * q).roots.toFinset
    refine ⟨t, ?_⟩
    intro hev
    exact ht (Multiset.mem_toFinset.mpr ((mem_roots hpq_ne).mpr hev))
  obtain ⟨t, ht⟩ := h_exists_t
  rw [eval_mul] at ht
  have hpt : p.eval t ≠ 0 := left_ne_zero_of_mul ht
  have hqt : q.eval t ≠ 0 := right_ne_zero_of_mul ht
  let y : L := x + t • u
  have hy_reg : LieAlgebra.IsRegular ℂ y := by
    rw [LieAlgebra.isRegular_def ℂ y, ← hq_eval t]
    exact hqt
  have hdet_ne : (Matrix.of fun i j : Fin r => φ i (ad ℂ L y (v j))).det ≠ 0 := by
    rw [← hp_eval t]
    exact hpt
  let f_range : (Fin r → ℂ) →ₗ[ℂ] (ad ℂ L y).range :=
    { toFun := fun c => ⟨ad ℂ L y (∑ j : Fin r, c j • v j), LinearMap.mem_range_self _ _⟩
      map_add' := fun c₁ c₂ => by
        ext
        simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => by
        ext
        simp [mul_smul, ← Finset.smul_sum, map_smul] }
  have hf_inj : Function.Injective f_range := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : ad ℂ L y (∑ j : Fin r, c j • v j) = 0 := congr_arg Subtype.val hc
    have hmul : (Matrix.of fun i j : Fin r => φ i (ad ℂ L y (v j))).mulVec c = 0 := by
      ext i
      have hi : φ i (ad ℂ L y (∑ j : Fin r, c j • v j)) = 0 := by rw [hc0, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul
  have hr_le : r ≤ finrank ℂ (ad ℂ L y).range := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf_inj
    simpa [Module.finrank_fin_fun] using h1
  have hker_le : finrank ℂ (ad ℂ L y).ker ≤ finrank ℂ (ad ℂ L x).ker := by
    have hx_rk := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
    have hy_rk := LinearMap.finrank_range_add_finrank_ker (ad ℂ L y)
    dsimp only [r] at hr_le
    omega
  exact (rank_le_finrank_ker_ad_of_isRegular hy_reg).trans hker_le

end CentralizerDim

theorem main_proof :
    ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
      [IsSemisimple ℂ L] (h e f : L),
      IsSl2Triple h e f →
      finrank ℂ (centralizerOf ℂ L e) = LieAlgebra.rank ℂ L →
      ∀ x : L, x - f ∈ centralizerOf ℂ L e →
        IsCompl (centralizerOf ℂ L e) (ad ℂ L x).range := by
  intro L _ _ _ _ _ h e f ht hreg x hx
  have hsup : centralizerOf ℂ L e ⊔ (ad ℂ L x).range = ⊤ :=
    ker_ad_e_sup_range_ad_x_eq_top ht hx
  have hker_le : finrank ℂ (centralizerOf ℂ L e) ≤ finrank ℂ (ad ℂ L x).ker := by
    rw [hreg]
    exact rank_le_finrank_ker_ad x
  have hdisj : Disjoint (centralizerOf ℂ L e) (ad ℂ L x).range := by
    rw [disjoint_iff]
    apply Submodule.finrank_eq_zero.mp
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (centralizerOf ℂ L e) (ad ℂ L x).range
    rw [hsup, finrank_top] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
    omega
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

end

end OMA.Proof_mo_300386

theorem OMA.solution : type_of% @OMA.S_mo_300386.main :=
  OMA.Proof_mo_300386.main_proof

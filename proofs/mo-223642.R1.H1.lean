-- Credit: @longvvy
import OMAReductions.R_mo_223642_R1

/-!
# Proof of `mo-223642.R1.H1` (Polytopal Antipodal-Orbit Theorem for Involutions)

We prove that every combinatorial face-lattice involution `c` (`orderOf c = 2`) of an
origin-symmetric convex polytope `P ⊆ ℝ^d` carries some nonempty proper face `s` to its
antipode `a '' s` (`-s`).
-/

namespace MO223642H1

open Set Finset
open scoped BigOperators Pointwise Classical

-- ============================================================================
-- Section 1: Pure Linear Algebra & Combinatorial Mod-2 Degree Engine
-- ============================================================================

/-- A finite union of proper submodules of `Fin m → ℝ` does not cover `Fin m → ℝ`:
found explicitly on the moment curve `t ↦ (1, t, t^2, ..., t^(m-1))`. -/
lemma exists_nonzero_not_mem_submodules {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} (I : Finset ι) (U : ι → Submodule ℝ (Fin m → ℝ))
    (hU : ∀ i ∈ I, U i ≠ ⊤) :
    ∃ y : Fin m → ℝ, y ≠ 0 ∧ ∀ i ∈ I, y ∉ U i := by
  classical
  have hfunc : ∀ i ∈ I, ∃ φ : (Fin m → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ v ∈ U i, φ v = 0 := by
    intro i hi
    have hne : U i ≠ ⊤ := hU i hi
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, x ∉ U i := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun v _ => h v)
    have hq : (U i).mkQ x ≠ 0 := by
      intro h0
      exact hx ((Submodule.Quotient.mk_eq_zero (U i)).mp h0)
    let b := Module.Basis.ofVectorSpace ℝ ((Fin m → ℝ) ⧸ U i)
    have hrepr_ne : b.repr ((U i).mkQ x) ≠ 0 := by
      intro h0
      exact hq (b.repr.injective (by simpa using h0))
    obtain ⟨idx, hidx⟩ : ∃ idx, b.repr ((U i).mkQ x) idx ≠ 0 := by
      by_contra h
      push Not at h
      exact hrepr_ne (Finsupp.ext h)
    refine ⟨(b.coord idx).comp (U i).mkQ, ?_, fun v hv => ?_⟩
    · intro h0
      have := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ => f x) h0
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Module.Basis.coord_apply] at this
      exact hidx this
    · simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero (U i)).mpr hv, map_zero]
  choose φ hφ using fun i : {i // i ∈ I} => hfunc i.1 i.2
  let poly (i : {i // i ∈ I}) : Polynomial ℝ :=
    ∑ k : Fin m, Polynomial.C (φ i (Pi.single k 1)) * Polynomial.X ^ k.val
  have hpoly_ne : ∀ i : {i // i ∈ I}, poly i ≠ 0 := by
    intro i h0
    apply (hφ i).1
    ext k
    have hc : (poly i).coeff k.val = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : (poly i).coeff k.val = φ i (Pi.single k 1) := by
      simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hval : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
        simp [hval]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hcoeff] at hc
    simpa [LinearMap.zero_apply] using hc
  let bad : Finset ℝ := I.attach.biUnion fun i => (poly i).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let y : Fin m → ℝ := fun k => t ^ k.val
  have hy0 : y ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [y] at this
  refine ⟨y, hy0, fun i hi hyU => ?_⟩
  let i' : {i // i ∈ I} := ⟨i, hi⟩
  have heval : (poly i').eval t = φ i' y := by
    have hy_sum : y = ∑ k : Fin m, (t ^ k.val) • (Pi.single k (1 : ℝ) : Fin m → ℝ) := by
      ext j
      simp [y, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy_sum, map_sum]
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hroot : (poly i').eval t = 0 := heval.trans ((hφ i').2 y hyU)
  have hmem : t ∈ bad := by
    refine Finset.mem_biUnion.mpr ⟨i', Finset.mem_attach _ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne i')]
    exact hroot
  exact ht hmem

/-- Any finite set admitting a fixed-point-free involution has even cardinality. -/
lemma even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · subst hE; simp only [Finset.card_empty] at hn; subst hn; exact Even.zero
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfx : f x ∈ S := hmem x hx
      have hxfx : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hfx_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hxfx, hfx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 := Finset.card_erase_add_one hfx_er
        have h2 := Finset.card_erase_add_one hx
        dsimp [S']; omega
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro heq
          apply hy2.1
          calc y = f (f y) := (hinv y hy2.2).symm
            _ = f (f x) := congrArg f heq
            _ = x := hinv x hx
        · intro heq
          apply hy1.1
          calc y = f (f y) := (hinv y hy2.2).symm
            _ = f x := congrArg f heq
      have hev' : Even S'.card := ih S'.card (by omega) S' hmem'
        (fun y hy => hinv y (hS'_sub hy)) (fun y hy => hne y (hS'_sub hy)) rfl
      rw [← hn, ← hcard']
      exact hev'.add ⟨1, rfl⟩

/-- A tuple of `m` vectors in `ℝ^m` hits the open positive ray `ℝ₊ • y`. -/
def HitsRay {m : ℕ} (v : Fin m → (Fin m → ℝ)) (y : Fin m → ℝ) : Prop :=
  ∃ (t : ℝ) (α : Fin m → ℝ), 0 < t ∧ (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
    (∑ i, α i • v i) = t • y

/-- Core linear-algebra lemma for mod-2 Brouwer degree: for an `m`-simplex `w : Fin (m+1) → ℝ^m`
whose convex hull avoids `0`, and a nonzero vector `y` avoiding the linear span of every
`(m - 1)`-element subset of `w`, the number of facets `r : Fin (m + 1)` hitting the open ray
`ℝ₊ • y` is even (either `0` or `2`). -/
lemma even_facets_hitting_ray {m : ℕ} (hm : 2 ≤ m)
    (w : Fin (m + 1) → (Fin m → ℝ))
    (h0 : (0 : Fin m → ℝ) ∉ convexHull ℝ (Set.range w))
    (y : Fin m → ℝ) (hy : y ≠ 0)
    (hgen : ∀ r s : Fin (m + 1), r ≠ s →
      y ∉ Submodule.span ℝ ((fun i => w i) '' {i : Fin (m + 1) | i ≠ r ∧ i ≠ s})) :
    Even (Finset.univ.filter (fun r : Fin (m + 1) => HitsRay (w ∘ r.succAbove) y)).card := by
  let InSimplex (α : Fin (m + 1) → ℝ) : Prop := (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1
  let HitsPos (α : Fin (m + 1) → ℝ) : Prop :=
    InSimplex α ∧ ∃ t : ℝ, 0 < t ∧ ∑ i, α i • w i = t • y
  have himg_ne : ∀ α : Fin (m + 1) → ℝ, InSimplex α → ∑ i, α i • w i ≠ 0 := by
    intro α ⟨hnn, hsum⟩ hz
    apply h0
    rw [← hz]
    exact (convex_convexHull ℝ (Set.range w)).sum_mem
      (fun i _ => hnn i) hsum (fun i _ => subset_convexHull ℝ (Set.range w) ⟨i, rfl⟩)
  have hfacet_iff : ∀ r : Fin (m + 1),
      HitsRay (w ∘ r.succAbove) y ↔ ∃ α : Fin (m + 1) → ℝ, HitsPos α ∧ α r = 0 := by
    intro r
    constructor
    · rintro ⟨t, β, ht, hnn, hsum, hcomb⟩
      refine ⟨Fin.insertNth (α := fun _ => ℝ) r 0 β, ⟨⟨?_, ?_⟩, t, ht, ?_⟩, by simp⟩
      · intro i
        refine Fin.succAboveCases r ?_ ?_ i
        · simp
        · intro j; simp [hnn j]
      · rw [Fin.sum_univ_succAbove _ r]
        simp [hsum]
      · rw [Fin.sum_univ_succAbove _ r]
        simpa [Function.comp_apply] using hcomb
    · rintro ⟨α, ⟨⟨hnn, hsum⟩, t, ht, hcomb⟩, har⟩
      refine ⟨t, α ∘ r.succAbove, ht, fun j => hnn _, ?_, ?_⟩
      · rw [Fin.sum_univ_succAbove _ r] at hsum
        simpa [har] using hsum
      · rw [Fin.sum_univ_succAbove _ r] at hcomb
        simpa [har] using hcomb
  have hno_two_zeros : ∀ (α : Fin (m + 1) → ℝ), HitsPos α →
      ∀ r s : Fin (m + 1), r ≠ s → α r = 0 → α s = 0 → False := by
    intro α ⟨_, t, ht, hcomb⟩ r s hrs har has
    apply hgen r s hrs
    have hy_eq : y = t⁻¹ • ∑ i ∈ (Finset.univ.erase r).erase s, α i • w i := by
      have hsub : ∑ i : Fin (m + 1), α i • w i =
          ∑ i ∈ (Finset.univ.erase r).erase s, α i • w i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hcases : i = r ∨ i = s := by
          by_contra h
          push Not at h
          exact hi (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ i⟩⟩)
        rcases hcases with rfl | rfl <;> simp [har, has]
      rw [← hsub, hcomb, inv_smul_smul₀ ht.ne']
    rw [hy_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
    have hi1 := Finset.mem_erase.mp hi
    have hi2 := Finset.mem_erase.mp hi1.2
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨hi2.1, hi1.1⟩, rfl⟩)
  by_cases hex : ∃ α : Fin (m + 1) → ℝ, HitsPos α
  · obtain ⟨α₀, hα₀⟩ := hex
    let Q := (Fin m → ℝ) ⧸ Submodule.span ℝ ({y} : Set (Fin m → ℝ))
    let Wlin : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun α => ∑ i, α i • w i
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [mul_smul, Finset.smul_sum] }
    let sumLin : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun α => ∑ i, α i
        map_add' := fun a b => by simp [Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.mul_sum] }
    let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] Q × ℝ :=
      ((Submodule.span ℝ ({y} : Set (Fin m → ℝ))).mkQ.comp Wlin).prod sumLin
    have hker_nontriv : ∃ d : Fin (m + 1) → ℝ, d ≠ 0 ∧ L d = 0 := by
      have hdom : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := Module.finrank_fin_fun ℝ
      have hspan : Module.finrank ℝ (Submodule.span ℝ ({y} : Set (Fin m → ℝ))) = 1 :=
        finrank_span_singleton hy
      have hq : Module.finrank ℝ Q = m - 1 := by
        have hadd : Module.finrank ℝ Q +
            Module.finrank ℝ (Submodule.span ℝ ({y} : Set (Fin m → ℝ))) =
            Module.finrank ℝ (Fin m → ℝ) :=
          Submodule.finrank_quotient_add_finrank (Submodule.span ℝ ({y} : Set (Fin m → ℝ)))
        rw [Module.finrank_fin_fun, hspan] at hadd
        omega
      have hcod : Module.finrank ℝ (Q × ℝ) = m := by
        rw [Module.finrank_prod, hq, Module.finrank_self]
        omega
      have hlt : Module.finrank ℝ (Q × ℝ) < Module.finrank ℝ (Fin (m + 1) → ℝ) := by omega
      have hnotinj : ¬ Function.Injective L := fun hinj =>
        hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
      push Not at hnotinj
      obtain ⟨d, hd_mem, hd_ne⟩ := hnotinj
      exact ⟨d, hd_ne, LinearMap.mem_ker.mp hd_mem⟩
    have hker_prop : ∀ d : Fin (m + 1) → ℝ, L d = 0 →
        (∑ i, d i = 0) ∧ ∃ s : ℝ, ∑ i, d i • w i = s • y := by
      intro d hd
      have h1 : (Submodule.span ℝ ({y} : Set (Fin m → ℝ))).mkQ (Wlin d) = 0 :=
        congrArg Prod.fst hd
      have h2 : sumLin d = 0 := congrArg Prod.snd hd
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
      obtain ⟨s, hs⟩ := h1
      exact ⟨h2, s, hs.symm⟩
    have hmove_pos : ∀ (α d : Fin (m + 1) → ℝ), HitsPos α → L d = 0 →
        ∀ c : ℝ, (∀ i, 0 ≤ α i + c * d i) → HitsPos (fun i => α i + c * d i) := by
      intro α d ⟨⟨hnn, hsum⟩, t, ht, hcomb⟩ hd c hnn'
      obtain ⟨hdsum, s, hds⟩ := hker_prop d hd
      have hsum' : ∑ i, (α i + c * d i) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hdsum, mul_zero, add_zero]
      have hcomb' : ∑ i, (α i + c * d i) • w i = (t + c * s) • y := by
        have h1 : ∑ i, (α i + c * d i) • w i =
            (∑ i, α i • w i) + c • (∑ i, d i • w i) := by
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
        rw [h1, hcomb, hds, smul_smul, ← add_smul]
      have hpos_val : 0 < t + c * s := by
        by_contra hle
        push Not at hle
        let θ : ℝ := t / (t - (t + c * s))
        have hdenom : 0 < t - (t + c * s) := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg ht.le hdenom.le
        have hθ1 : θ ≤ 1 := (div_le_one hdenom).mpr (by linarith)
        let β : Fin (m + 1) → ℝ := fun i => (1 - θ) * α i + θ * (α i + c * d i)
        have hβ_in : InSimplex β := by
          refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hnn i))
            (mul_nonneg hθ0 (hnn' i)), ?_⟩
          simp only [β, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum']
          ring
        have hβ_zero : ∑ i, β i • w i = 0 := by
          have h1 : ∑ i, β i • w i = (1 - θ) • (∑ i, α i • w i) +
              θ • (∑ i, (α i + c * d i) • w i) := by
            simp only [β, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, smul_add]
          rw [h1, hcomb, hcomb', smul_smul, smul_smul, ← add_smul]
          have hcoef : (1 - θ) * t + θ * (t + c * s) = 0 := by
            dsimp [θ]; field_simp [hdenom.ne']; ring
          rw [hcoef, zero_smul]
        exact himg_ne β hβ_in hβ_zero
      exact ⟨⟨hnn', hsum'⟩, t + c * s, hpos_val, hcomb'⟩
    have hwalk : ∀ (α d : Fin (m + 1) → ℝ), HitsPos α → d ≠ 0 → L d = 0 →
        ∃ (r : Fin (m + 1)) (β : Fin (m + 1) → ℝ),
          HitsPos β ∧ β r = 0 ∧ d r < 0 ∧ (∀ i, α i = 0 → d i = 0 → β i = 0) := by
      intro α d hα hd_ne hd_ker
      obtain ⟨hdsum, _⟩ := hker_prop d hd_ker
      have hneg_ex : (Finset.univ.filter (fun j : Fin (m + 1) => d j < 0)).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hge : ∀ j, 0 ≤ d j := by
          intro j
          by_contra hlt
          push Not at hlt
          have : j ∈ Finset.univ.filter (fun j => d j < 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [hne] at this
          exact Finset.notMem_empty j this
        have hall0 : ∀ j, d j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hge i).mp hdsum j (Finset.mem_univ j)
        exact hd_ne (funext hall0)
      let negSet := Finset.univ.filter (fun j : Fin (m + 1) => d j < 0)
      obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image negSet (fun j => -α j / d j) hneg_ex
      have hdr : d r < 0 := (Finset.mem_filter.mp hr_mem).2
      let c := -α r / d r
      have hc_nn : 0 ≤ c := div_nonneg_of_nonpos (neg_nonpos.mpr (hα.1.1 r)) hdr.le
      have hnn' : ∀ i, 0 ≤ α i + c * d i := by
        intro i
        by_cases hdi : d i < 0
        · have hi_mem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
          have hle : c ≤ -α i / d i := hr_min i hi_mem
          have hmul : (-α i / d i) * d i ≤ c * d i :=
            mul_le_mul_of_nonpos_right hle hdi.le
          rw [div_mul_cancel₀ _ hdi.ne] at hmul
          linarith
        · push Not at hdi
          exact add_nonneg (hα.1.1 i) (mul_nonneg hc_nn hdi)
      have hβ_pos := hmove_pos α d hα hd_ker c hnn'
      have hβr : α r + c * d r = 0 := by
        dsimp [c]; rw [div_mul_cancel₀ _ hdr.ne]; ring
      refine ⟨r, fun i => α i + c * d i, hβ_pos, hβr, hdr, fun i hai hdi => ?_⟩
      simp [hai, hdi]
    obtain ⟨d, hd_ne, hd_ker⟩ := hker_nontriv
    obtain ⟨r₁, β₁, hβ₁, hβ₁r, hdr₁, _⟩ := hwalk α₀ d hα₀ hd_ne hd_ker
    have hnd_ne : -d ≠ 0 := neg_ne_zero.mpr hd_ne
    have hnd_ker : L (-d) = 0 := by rw [map_neg, hd_ker, neg_zero]
    obtain ⟨r₂, β₂, hβ₂, hβ₂r, hndr₂, _⟩ := hwalk α₀ (-d) hα₀ hnd_ne hnd_ker
    have hdr₂ : 0 < d r₂ := by simpa using hndr₂
    have hr12 : r₁ ≠ r₂ := by intro heq; subst heq; linarith
    have hset_eq : Finset.univ.filter (fun r : Fin (m + 1) => HitsRay (w ∘ r.succAbove) y) =
        {r₁, r₂} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hfacet_iff]
      constructor
      · rintro ⟨β₃, hβ₃, hβ₃r⟩
        by_contra hnot
        push Not at hnot
        obtain ⟨hr1, hr2⟩ := hnot
        have hβ₂r₁_pos : 0 < β₂ r₁ := lt_of_le_of_ne (hβ₂.1.1 r₁) fun h =>
          hno_two_zeros β₂ hβ₂ r₁ r₂ hr12 h.symm hβ₂r
        have hβ₃r₁_pos : 0 < β₃ r₁ := lt_of_le_of_ne (hβ₃.1.1 r₁) fun h =>
          hno_two_zeros β₃ hβ₃ r₁ r hr1.symm h.symm hβ₃r
        have hβ₃r₂_pos : 0 < β₃ r₂ := lt_of_le_of_ne (hβ₃.1.1 r₂) fun h =>
          hno_two_zeros β₃ hβ₃ r₂ r hr2.symm h.symm hβ₃r
        have hβ₁r_pos : 0 < β₁ r := lt_of_le_of_ne (hβ₁.1.1 r) fun h =>
          hno_two_zeros β₁ hβ₁ r₁ r hr1.symm hβ₁r h.symm
        have hβ₂r_pos : 0 < β₂ r := lt_of_le_of_ne (hβ₂.1.1 r) fun h =>
          hno_two_zeros β₂ hβ₂ r₂ r hr2.symm hβ₂r h.symm
        let lam : ℝ := β₃ r₁ / β₂ r₁
        have hlam_pos : 0 < lam := div_pos hβ₃r₁_pos hβ₂r₁_pos
        let u : Fin (m + 1) → ℝ := fun i => (β₃ i - β₁ i) - lam * (β₂ i - β₁ i)
        have hdiff_ker : ∀ α β : Fin (m + 1) → ℝ, HitsPos α → HitsPos β → L (α - β) = 0 := by
          intro α β ⟨⟨_, hsa⟩, ta, _, hca⟩ ⟨⟨_, hsb⟩, tb, _, hcb⟩
          apply Prod.ext
          · change (Submodule.span ℝ ({y} : Set (Fin m → ℝ))).mkQ (Wlin (α - β)) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
            refine ⟨ta - tb, ?_⟩
            rw [map_sub, sub_smul]
            change (ta • y) - (tb • y) = (∑ i, α i • w i) - (∑ i, β i • w i)
            rw [hca, hcb]
          · change sumLin (α - β) = 0
            rw [map_sub]
            change (∑ i, α i) - (∑ i, β i) = 0
            rw [hsa, hsb, sub_self]
        have hu_ker : L u = 0 := by
          have hu_eq : u = (β₃ - β₁) - lam • (β₂ - β₁) := by ext i; simp [u]
          rw [hu_eq, map_sub, map_smul, hdiff_ker β₃ β₁ hβ₃ hβ₁, hdiff_ker β₂ β₁ hβ₂ hβ₁]
          simp
        have hur₁ : u r₁ = 0 := by
          dsimp [u, lam]
          rw [hβ₁r, sub_zero, sub_zero, div_mul_cancel₀ _ hβ₂r₁_pos.ne', sub_self]
        have hu_ne : u ≠ 0 := by
          intro hu0
          have heq : ∀ i, β₃ i = (1 - lam) * β₁ i + lam * β₂ i := fun i => by
            have := congrFun hu0 i
            dsimp [u] at this
            linarith
          have hβ₁r₂_pos : 0 < β₁ r₂ := lt_of_le_of_ne (hβ₁.1.1 r₂) fun h =>
            hno_two_zeros β₁ hβ₁ r₁ r₂ hr12 hβ₁r h.symm
          have hlam_lt1 : lam < 1 := by
            have hr2_eq := heq r₂
            rw [hβ₂r, mul_zero, add_zero] at hr2_eq
            nlinarith
          have hr_eq := heq r
          rw [hβ₃r] at hr_eq
          have hpos_rhs : 0 < (1 - lam) * β₁ r + lam * β₂ r :=
            add_pos (mul_pos (by linarith) hβ₁r_pos) (mul_pos hlam_pos hβ₂r_pos)
          linarith
        obtain ⟨r', β', hβ', hβ'r', hur', hkeep⟩ := hwalk β₁ u hβ₁ hu_ne hu_ker
        have hβ'r₁ : β' r₁ = 0 := hkeep r₁ hβ₁r hur₁
        have hr'ne : r' ≠ r₁ := by intro heq; subst heq; linarith
        exact hno_two_zeros β' hβ' r' r₁ hr'ne hβ'r' hβ'r₁
      · rintro (rfl | rfl)
        · exact ⟨β₁, hβ₁, hβ₁r⟩
        · exact ⟨β₂, hβ₂, hβ₂r⟩
    rw [hset_eq, Finset.card_pair hr12]
    exact ⟨1, rfl⟩
  · have hemp : Finset.univ.filter (fun r : Fin (m + 1) => HitsRay (w ∘ r.succAbove) y) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hfacet_iff]
      rintro ⟨α, hα, _⟩
      exact hex ⟨α, hα⟩
    rw [hemp, Finset.card_empty]
    exact Even.zero

/-- Explicit fixed-point-free involution on internal prism facets `(σ, j, r)`. -/
private def prismPair {m : ℕ} {Flag : Type*} (flip : Flag → Fin m → Flag) :
    Flag × Fin m × Fin (m + 1) → Flag × Fin m × Fin (m + 1) := fun p =>
  let σ := p.1; let j := p.2.1; let r := p.2.2
  if h1 : r.val = j.val then
    if hpos : 0 < j.val then (σ, ⟨j.val - 1, by omega⟩, r) else p
  else if h2 : r.val = j.val + 1 then
    if hlt : j.val + 1 < m then (σ, ⟨j.val + 1, hlt⟩, r) else p
  else if h3 : r.val < j.val then
    (flip σ ⟨r.val, by omega⟩, j, r)
  else
    (flip σ ⟨r.val - 1, by omega⟩, j, r)

private lemma even_sum {α : Type*} (s : Finset α) (g : α → ℕ)
    (hg : ∀ x ∈ s, Even (g x)) : Even (∑ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => exact Even.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

/-- One-slice prism mod-2 degree invariance theorem. -/
lemma prism_slice_parity {m : ℕ} (hm : 2 ≤ m)
    {Flag Face : Type*} [Fintype Flag]
    (rankFace : Flag → Fin m → Face)
    (flip : Flag → Fin m → Flag)
    (hflip_inv : ∀ σ r, flip (flip σ r) r = σ)
    (hflip_ne : ∀ σ r, flip σ r ≠ σ)
    (hflip_agree : ∀ σ r i, i ≠ r → rankFace (flip σ r) i = rankFace σ i)
    (A B : Face → (Fin m → ℝ))
    (y : Fin m → ℝ) (hy : y ≠ 0)
    (W : Flag → Fin m → Fin (m + 1) → (Fin m → ℝ))
    (hW : ∀ σ j u, W σ j u =
      if h : u.val ≤ j.val then A (rankFace σ ⟨u.val, by omega⟩)
      else B (rankFace σ ⟨u.val - 1, by omega⟩))
    (h0 : ∀ σ j, (0 : Fin m → ℝ) ∉ convexHull ℝ (Set.range (W σ j)))
    (hgen : ∀ σ j (r s : Fin (m + 1)), r ≠ s →
      y ∉ Submodule.span ℝ ((fun i => W σ j i) '' {i : Fin (m + 1) | i ≠ r ∧ i ≠ s})) :
    Even (Finset.univ.filter (fun σ : Flag => HitsRay (A ∘ rankFace σ) y)).card ↔
    Even (Finset.univ.filter (fun σ : Flag => HitsRay (B ∘ rankFace σ) y)).card := by
  let facetHits (p : Flag × Fin m × Fin (m + 1)) : Prop :=
    HitsRay (W p.1 p.2.1 ∘ p.2.2.succAbove) y
  let All := (Finset.univ : Finset (Flag × Fin m × Fin (m + 1))).filter facetHits
  have hAll_even : Even All.card := by
    have hcard : All.card =
        ∑ σ : Flag, ∑ j : Fin m,
          (Finset.univ.filter (fun r : Fin (m + 1) => HitsRay (W σ j ∘ r.succAbove) y)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    rw [hcard]
    refine even_sum (Finset.univ : Finset Flag) _ fun σ _ => ?_
    refine even_sum (Finset.univ : Finset (Fin m)) _ fun j _ => ?_
    exact even_facets_hitting_ray hm (W σ j) (h0 σ j) y hy (hgen σ j)
  let jLast : Fin m := ⟨m - 1, by omega⟩
  let rLast : Fin (m + 1) := ⟨m, by omega⟩
  let jZero : Fin m := ⟨0, by omega⟩
  let rZero : Fin (m + 1) := ⟨0, by omega⟩
  let isBot (p : Flag × Fin m × Fin (m + 1)) : Prop := p.2.1.val = m - 1 ∧ p.2.2.val = m
  let isTop (p : Flag × Fin m × Fin (m + 1)) : Prop := p.2.1.val = 0 ∧ p.2.2.val = 0
  let Bot := All.filter isBot
  let Top := All.filter isTop
  let Mid := All.filter (fun p => ¬ isBot p ∧ ¬ isTop p)
  have hBotTop_disj : Disjoint Bot Top := by
    rw [Finset.disjoint_left]
    intro p hB hT
    have h1 := (Finset.mem_filter.mp hB).2.1
    have h2 := (Finset.mem_filter.mp hT).2.1
    omega
  have hUnion : All = Bot ∪ Top ∪ Mid := by
    ext p
    simp only [Bot, Top, Mid, Finset.mem_union, Finset.mem_filter]
    by_cases hB : isBot p <;> by_cases hT : isTop p <;> tauto
  have hMid_disj : Disjoint (Bot ∪ Top) Mid := by
    rw [Finset.disjoint_left]
    intro p hBT hM
    have hm' := (Finset.mem_filter.mp hM).2
    rcases Finset.mem_union.mp hBT with hB | hT
    · exact hm'.1 (Finset.mem_filter.mp hB).2
    · exact hm'.2 (Finset.mem_filter.mp hT).2
  have hAll_split : All.card = Bot.card + Top.card + Mid.card := by
    rw [hUnion, Finset.card_union_of_disjoint hMid_disj, Finset.card_union_of_disjoint hBotTop_disj]
  have hBot_vec : ∀ σ, W σ jLast ∘ rLast.succAbove = A ∘ rankFace σ := by
    intro σ; funext i
    simp only [Function.comp_apply, hW]
    have hval : (rLast.succAbove i).val = i.val := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.lt_def.mpr i.isLt
    have hlt : (rLast.succAbove i).val ≤ jLast.val := by dsimp [jLast]; omega
    rw [dif_pos hlt]
    congr 2; exact Fin.ext hval
  have hTop_vec : ∀ σ, W σ jZero ∘ rZero.succAbove = B ∘ rankFace σ := by
    intro σ; funext i
    simp only [Function.comp_apply, hW]
    have hval : (rZero.succAbove i).val = i.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · exact Fin.zero_le _
    have hnot : ¬ (rZero.succAbove i).val ≤ jZero.val := by dsimp [jZero]; omega
    rw [dif_neg hnot]
    congr 2
  have hBot_card : Bot.card =
      (Finset.univ.filter (fun σ : Flag => HitsRay (A ∘ rankFace σ) y)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hA, hB⟩ := Finset.mem_filter.mp hp
      have hH := (Finset.mem_filter.mp hA).2
      have hj : p.2.1 = jLast := Fin.ext hB.1
      have hr : p.2.2 = rLast := Fin.ext hB.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change HitsRay (W p.1 p.2.1 ∘ p.2.2.succAbove) y at hH
      rw [hj, hr, hBot_vec] at hH
      exact hH
    · intro p₁ hp₁ p₂ hp₂ heq
      have hB₁ := (Finset.mem_filter.mp hp₁).2
      have hB₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · intro σ hσ
      have hH := (Finset.mem_filter.mp hσ).2
      refine ⟨(σ, jLast, rLast), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl, rfl⟩
      change HitsRay (W σ jLast ∘ rLast.succAbove) y
      rwa [hBot_vec]
  have hTop_card : Top.card =
      (Finset.univ.filter (fun σ : Flag => HitsRay (B ∘ rankFace σ) y)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hA, hT⟩ := Finset.mem_filter.mp hp
      have hH := (Finset.mem_filter.mp hA).2
      have hj : p.2.1 = jZero := Fin.ext hT.1
      have hr : p.2.2 = rZero := Fin.ext hT.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change HitsRay (W p.1 p.2.1 ∘ p.2.2.succAbove) y at hH
      rw [hj, hr, hTop_vec] at hH
      exact hH
    · intro p₁ hp₁ p₂ hp₂ heq
      have hT₁ := (Finset.mem_filter.mp hp₁).2
      have hT₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · intro σ hσ
      have hH := (Finset.mem_filter.mp hσ).2
      refine ⟨(σ, jZero, rZero), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl, rfl⟩
      change HitsRay (W σ jZero ∘ rZero.succAbove) y
      rwa [hTop_vec]
  have hMid_even : Even Mid.card := by
    apply even_card_of_involution Mid (prismPair flip)
    · intro p hp
      obtain ⟨hA, hnotB, hnotT⟩ := Finset.mem_filter.mp hp
      have hH := (Finset.mem_filter.mp hA).2
      rcases p with ⟨σ, j, r⟩
      dsimp only [isBot, isTop] at hnotB hnotT
      have hpair_vec : W (prismPair flip (σ, j, r)).1 (prismPair flip (σ, j, r)).2.1 ∘
          (prismPair flip (σ, j, r)).2.2.succAbove = W σ j ∘ r.succAbove := by
        funext i
        dsimp only [prismPair]
        split_ifs with h1 hpos h2 hlt h3
        · simp only [Function.comp_apply, hW]
          have hne : (r.succAbove i).val ≠ j.val := fun heq =>
            Fin.succAbove_ne r i (Fin.ext (heq.trans h1.symm))
          by_cases hle : (r.succAbove i).val ≤ j.val - 1
          · rw [dif_pos hle, dif_pos (by omega)]
          · rw [dif_neg hle, dif_neg (by omega)]
        · rfl
        · simp only [Function.comp_apply, hW]
          have hne : (r.succAbove i).val ≠ j.val + 1 := fun heq =>
            Fin.succAbove_ne r i (Fin.ext (heq.trans h2.symm))
          by_cases hle : (r.succAbove i).val ≤ j.val + 1
          · rw [dif_pos hle, dif_pos (by omega)]
          · rw [dif_neg hle, dif_neg (by omega)]
        · rfl
        · simp only [Function.comp_apply, hW]
          have hne : (r.succAbove i).val ≠ r.val := fun heq =>
            Fin.succAbove_ne r i (Fin.ext heq)
          by_cases hle : (r.succAbove i).val ≤ j.val
          · rw [dif_pos hle, dif_pos hle]
            rw [hflip_agree σ ⟨r.val, by omega⟩ ⟨(r.succAbove i).val, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; exact hne this)]
          · rw [dif_neg hle, dif_neg hle]
            rw [hflip_agree σ ⟨r.val, by omega⟩ ⟨(r.succAbove i).val - 1, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
        · simp only [Function.comp_apply, hW]
          have hne : (r.succAbove i).val ≠ r.val := fun heq =>
            Fin.succAbove_ne r i (Fin.ext heq)
          by_cases hle : (r.succAbove i).val ≤ j.val
          · rw [dif_pos hle, dif_pos hle]
            rw [hflip_agree σ ⟨r.val - 1, by omega⟩ ⟨(r.succAbove i).val, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
          · rw [dif_neg hle, dif_neg hle]
            rw [hflip_agree σ ⟨r.val - 1, by omega⟩ ⟨(r.succAbove i).val - 1, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have hH' : facetHits (prismPair flip (σ, j, r)) := by
        change HitsRay (W (prismPair flip (σ, j, r)).1 (prismPair flip (σ, j, r)).2.1 ∘
          (prismPair flip (σ, j, r)).2.2.succAbove) y
        rw [hpair_vec]
        exact hH
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩, ?_, ?_⟩
      · dsimp only [isBot, prismPair]
        have hjlt := j.isLt
        have hrlt := r.isLt
        split_ifs with h1 hpos h2 hlt h3
        · rintro ⟨hj', _⟩; dsimp only at hj'; omega
        · exfalso; apply hnotT; exact ⟨by omega, by omega⟩
        · rintro ⟨_, hr'⟩; dsimp at hr'; omega
        · exfalso; apply hnotB; exact ⟨by omega, by omega⟩
        · rintro ⟨_, hr'⟩; dsimp at hr'; omega
        · rintro ⟨hj', _⟩; dsimp only at hj'; omega
      · dsimp only [isTop, prismPair]
        have hjlt := j.isLt
        have hrlt := r.isLt
        split_ifs with h1 hpos h2 hlt h3
        · rintro ⟨_, hr'⟩; dsimp at hr'; omega
        · exfalso; apply hnotT; exact ⟨by omega, by omega⟩
        · rintro ⟨hj', _⟩; exact hj'
        · exfalso; apply hnotB; exact ⟨by omega, by omega⟩
        · rintro ⟨hj', _⟩; dsimp only at hj'; omega
        · rintro ⟨_, hr'⟩; dsimp at hr'; omega
    · intro p hp
      obtain ⟨_, hnotB, hnotT⟩ := Finset.mem_filter.mp hp
      rcases p with ⟨σ, j, r⟩
      dsimp only [isBot, isTop] at hnotB hnotT
      by_cases h1 : r.val = j.val
      · have hpos : 0 < j.val := by
          by_contra h0; apply hnotT; exact ⟨by omega, by omega⟩
        have hstep1 : prismPair flip (σ, j, r) = (σ, ⟨j.val - 1, by omega⟩, r) := by
          unfold prismPair; rw [dif_pos h1, dif_pos hpos]
        rw [hstep1]
        unfold prismPair
        rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
        exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      · by_cases h2 : r.val = j.val + 1
        · have hlt : j.val + 1 < m := by
            by_contra h0; apply hnotB; exact ⟨by omega, by omega⟩
          have hstep1 : prismPair flip (σ, j, r) = (σ, ⟨j.val + 1, hlt⟩, r) := by
            unfold prismPair; rw [dif_neg h1, dif_pos h2, dif_pos hlt]
          rw [hstep1]
          unfold prismPair
          rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
          exact Prod.ext rfl (Prod.ext (Fin.ext (by simp)) rfl)
        · by_cases h3 : r.val < j.val
          · have hstep1 : prismPair flip (σ, j, r) = (flip σ ⟨r.val, by omega⟩, j, r) := by
              unfold prismPair; rw [dif_neg h1, dif_neg h2, dif_pos h3]
            rw [hstep1]
            unfold prismPair
            rw [dif_neg h1, dif_neg h2, dif_pos h3, hflip_inv]
          · have hstep1 : prismPair flip (σ, j, r) = (flip σ ⟨r.val - 1, by omega⟩, j, r) := by
              unfold prismPair; rw [dif_neg h1, dif_neg h2, dif_neg h3]
            rw [hstep1]
            unfold prismPair
            rw [dif_neg h1, dif_neg h2, dif_neg h3, hflip_inv]
    · intro p hp
      obtain ⟨_, hnotB, hnotT⟩ := Finset.mem_filter.mp hp
      rcases p with ⟨σ, j, r⟩
      dsimp only [isBot, isTop] at hnotB hnotT
      by_cases h1 : r.val = j.val
      · have hpos : 0 < j.val := by
          by_contra h0; apply hnotT; exact ⟨by omega, by omega⟩
        unfold prismPair; rw [dif_pos h1, dif_pos hpos]
        intro heq; have := congrArg (fun x => x.2.1.val) heq; dsimp at this; omega
      · by_cases h2 : r.val = j.val + 1
        · have hlt : j.val + 1 < m := by
            by_contra h0; apply hnotB; exact ⟨by omega, by omega⟩
          unfold prismPair; rw [dif_neg h1, dif_pos h2, dif_pos hlt]
          intro heq; have := congrArg (fun x => x.2.1.val) heq; dsimp at this; omega
        · by_cases h3 : r.val < j.val
          · unfold prismPair; rw [dif_neg h1, dif_neg h2, dif_pos h3]
            intro heq; exact hflip_ne σ ⟨r.val, by omega⟩ (congrArg Prod.fst heq)
          · unfold prismPair; rw [dif_neg h1, dif_neg h2, dif_neg h3]
            intro heq; exact hflip_ne σ ⟨r.val - 1, by omega⟩ (congrArg Prod.fst heq)
  rw [← hBot_card, ← hTop_card]
  obtain ⟨kAll, hkAll⟩ := hAll_even
  obtain ⟨kMid, hkMid⟩ := hMid_even
  constructor
  · rintro ⟨kB, hkB⟩
    exact ⟨kAll - kMid - kB, by omega⟩
  · rintro ⟨kT, hkT⟩
    exact ⟨kAll - kMid - kT, by omega⟩

-- ============================================================================
-- Section 2: Full-Dimensional Origin-Symmetric Polytopes, Exposed Faces & Diamond Property
-- ============================================================================

/-- A full-dimensional origin-symmetric convex polytope in `Fin m → ℝ`. -/
structure SymPoly (m : ℕ) where
  P : Set (Fin m → ℝ)
  hS : ∃ S : Finset (Fin m → ℝ), S.Nonempty ∧ P = convexHull ℝ (S : Set (Fin m → ℝ))
  hsym : ∀ x ∈ P, -x ∈ P
  hspan : Submodule.span ℝ P = ⊤

/-- If a linear functional `l` is bounded above by `M` on `A`, then it is bounded above by `M`
on `convexHull ℝ A`. -/
private lemma linear_le_on_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) {A : Set E} {M : ℝ} (hA : ∀ v ∈ A, l v ≤ M) :
    ∀ x ∈ convexHull ℝ A, l x ≤ M := by
  have hconv : Convex ℝ {x : E | l x ≤ M} := by
    intro x hx y hy a b ha hb hab
    change l (a • x + b • y) ≤ M
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx' : l x ≤ M := hx
    have hy' : l y ≤ M := hy
    have h1 := mul_le_mul_of_nonneg_left hx' ha
    have h2 := mul_le_mul_of_nonneg_left hy' hb
    have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  exact convexHull_min hA hconv

/-- If a linear functional `l` is bounded above by `M` on `A`, and `x ∈ convexHull ℝ A` attains
`l x = M`, then `x ∈ convexHull ℝ {v ∈ A | l v = M}`. -/
private lemma mem_convexHull_of_linear_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) {A : Set E} {M : ℝ} (hA : ∀ v ∈ A, l v ≤ M)
    {x : E} (hx : x ∈ convexHull ℝ A) (hlx : l x = M) :
    x ∈ convexHull ℝ {v ∈ A | l v = M} := by
  rw [_root_.convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hnn, hsum, hz, hcm⟩
  let t' := t.filter (fun i => 0 < w i)
  have hpos_sum : ∑ i ∈ t', w i = 1 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ t) ?_
    intro i hit hit'
    have hle : w i ≤ 0 := by
      by_contra hlt; push Not at hlt
      exact hit' (Finset.mem_filter.mpr ⟨hit, hlt⟩)
    linarith [hnn i hit]
  have hcm_eq : ∑ i ∈ t', w i • z i = x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 t z hsum]
    refine Finset.sum_subset (Finset.filter_subset _ t) ?_
    intro i hit hit'
    have hle : w i ≤ 0 := by
      by_contra hlt; push Not at hlt
      exact hit' (Finset.mem_filter.mpr ⟨hit, hlt⟩)
    have h0 : w i = 0 := by linarith [hnn i hit]
    simp [h0]
  have hdiff_sum : ∑ i ∈ t', w i * (M - l (z i)) = 0 := by
    have h1 : ∑ i ∈ t', w i * (M - l (z i)) =
        (∑ i ∈ t', w i) * M - l (∑ i ∈ t', w i • z i) := by
      rw [Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    rw [h1, hpos_sum, one_mul, hcm_eq, hlx, sub_self]
  have hz_max : ∀ i ∈ t', z i ∈ {v ∈ A | l v = M} := by
    intro i hi
    have hit := (Finset.mem_filter.mp hi).1
    have hwi := (Finset.mem_filter.mp hi).2
    refine ⟨hz i hit, ?_⟩
    have hterm_nn : ∀ j ∈ t', 0 ≤ w j * (M - l (z j)) := fun j hj =>
      mul_nonneg (hnn j (Finset.mem_filter.mp hj).1)
        (sub_nonneg.mpr (hA (z j) (hz j (Finset.mem_filter.mp hj).1)))
    have hzero : w i * (M - l (z i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_sum i hi
    rcases mul_eq_zero.mp hzero with hw0 | hsub0
    · linarith
    · linarith
  rw [← hcm_eq]
  exact (convex_convexHull ℝ _).sum_mem
    (fun i hi => hnn i (Finset.mem_filter.mp hi).1) hpos_sum
    (fun i hi => subset_convexHull ℝ _ (hz_max i hi))

namespace SymPoly

variable {m : ℕ} (K : SymPoly m)

abbrev V := K.P.extremePoints ℝ

def IsFace (s : Set K.V) : Prop :=
  ∃ F : Set (Fin m → ℝ), IsExposed ℝ K.P F ∧ s = Subtype.val ⁻¹' F

def faceVec (s : Set K.V) : Submodule ℝ (Fin m → ℝ) :=
  vectorSpan ℝ (Subtype.val '' s)

noncomputable def faceDim (s : Set K.V) : ℕ :=
  Module.finrank ℝ (K.faceVec s)

lemma isCompact : IsCompact K.P := by
  rcases K.hS with ⟨S, _, hP⟩
  rw [hP]
  exact S.finite_toSet.isCompact_convexHull ℝ

lemma isClosed : IsClosed K.P := K.isCompact.isClosed

lemma convex : Convex ℝ K.P := by
  rcases K.hS with ⟨S, _, hP⟩
  rw [hP]
  exact convex_convexHull ℝ _

lemma nonempty : K.P.Nonempty := by
  rcases K.hS with ⟨S, ⟨x, hx⟩, hP⟩
  rw [hP]
  exact ⟨x, subset_convexHull ℝ _ hx⟩

lemma zero_mem : (0 : Fin m → ℝ) ∈ K.P := by
  rcases K.nonempty with ⟨x, hx⟩
  have hneg : -x ∈ K.P := K.hsym x hx
  have hmid := K.convex hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rwa [h0] at hmid

lemma V_finite : (K.P.extremePoints ℝ).Finite := by
  rcases K.hS with ⟨S, _, hP⟩
  exact S.finite_toSet.subset (hP ▸ extremePoints_convexHull_subset)

noncomputable instance fintypeV : Fintype K.V := K.V_finite.fintype

lemma eq_convexHull_V : K.P = convexHull ℝ (K.P.extremePoints ℝ) := by
  have hcl := closure_convexHull_extremePoints K.isCompact K.convex
  have hclosed : IsClosed (convexHull ℝ (K.P.extremePoints ℝ)) :=
    (K.V_finite.isCompact_convexHull ℝ).isClosed
  rw [hclosed.closure_eq] at hcl
  exact hcl.symm

lemma exposed_subset {F : Set (Fin m → ℝ)} (hF : IsExposed ℝ K.P F) : F ⊆ K.P := by
  intro x hx
  rcases hF ⟨x, hx⟩ with ⟨l, rfl⟩
  exact hx.1

lemma exposed_convex {F : Set (Fin m → ℝ)} (hF : IsExposed ℝ K.P F) : Convex ℝ F := by
  by_cases hne : F.Nonempty
  · rcases hF hne with ⟨l, rfl⟩
    intro x hx y hy a b ha hb hab
    refine ⟨K.convex hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
    have hM : a * l z + b * l z = l z := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact convex_empty

lemma exposed_isCompact {F : Set (Fin m → ℝ)} (hF : IsExposed ℝ K.P F) : IsCompact F :=
  K.isCompact.of_isClosed_subset (hF.isClosed K.isClosed) (K.exposed_subset hF)

lemma exposed_eq_convexHull_verts {F : Set (Fin m → ℝ)} (hF : IsExposed ℝ K.P F) :
    F = convexHull ℝ (Subtype.val '' (Subtype.val ⁻¹' F : Set K.V)) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' F : Set K.V) = F ∩ K.P.extremePoints ℝ := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [himg]
  by_cases hne : F.Nonempty
  · rcases hF hne with ⟨l, hFeq⟩
    rcases hne with ⟨x₀, hx₀⟩
    have hM : ∀ y ∈ K.P, l y ≤ l x₀ := by
      rw [hFeq] at hx₀; exact hx₀.2
    apply Set.Subset.antisymm
    · intro x hx
      have hxP : x ∈ K.P := K.exposed_subset hF hx
      have hlx : l x = l x₀ := by
        rw [hFeq] at hx hx₀
        exact le_antisymm (hx₀.2 x hx.1) (hx.2 x₀ hx₀.1)
      rw [K.eq_convexHull_V] at hxP
      have hsub := mem_convexHull_of_linear_max l.toLinearMap
        (fun v hv => hM v (extremePoints_subset hv)) hxP hlx
      refine convexHull_mono (fun v hv => ?_) hsub
      refine ⟨?_, hv.1⟩
      rw [hFeq]
      refine ⟨extremePoints_subset hv.1, fun y hy => ?_⟩
      have hv2 : l v = l x₀ := hv.2
      rw [hv2]; exact hM y hy
    · exact convexHull_min (fun x hx => hx.1) (K.exposed_convex hF)
  · have hE : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hE, Set.empty_inter, convexHull_empty]

lemma face_unique_exposed {s : Set K.V} {F : Set (Fin m → ℝ)}
    (hF : IsExposed ℝ K.P F) (hs : s = Subtype.val ⁻¹' F) :
    F = convexHull ℝ (Subtype.val '' s) := by
  rw [hs]; exact K.exposed_eq_convexHull_verts hF

lemma face_isExposed {s : Set K.V} (hs : K.IsFace s) :
    IsExposed ℝ K.P (convexHull ℝ (Subtype.val '' s)) := by
  rcases hs with ⟨F, hF, rfl⟩
  rwa [← K.exposed_eq_convexHull_verts hF]

lemma face_preimage_convexHull {s : Set K.V} (hs : K.IsFace s) :
    (Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' s) : Set K.V) = s := by
  rcases hs with ⟨F, hF, rfl⟩
  rw [← K.exposed_eq_convexHull_verts hF]

lemma face_convexHull_eq_P_iff {s : Set K.V} (hs : K.IsFace s) :
    convexHull ℝ (Subtype.val '' s) = K.P ↔ s = Set.univ := by
  constructor
  · intro h
    have hpre := K.face_preimage_convexHull hs
    rw [h] at hpre
    ext v
    rw [← hpre]
    exact ⟨fun _ => trivial, fun _ => by change v.val ∈ K.P; exact extremePoints_subset v.2⟩
  · rintro rfl
    rw [Set.image_univ, Subtype.range_coe_subtype]
    exact K.eq_convexHull_V.symm

lemma isFace_empty : K.IsFace ∅ :=
  ⟨∅, fun h => absurd h Set.not_nonempty_empty, rfl⟩

lemma isFace_univ : K.IsFace Set.univ := by
  refine ⟨K.P, fun _ => ⟨0, ?_⟩, ?_⟩
  · ext x; simp
  · ext v
    simp only [Set.mem_univ, Set.mem_preimage, true_iff]
    exact extremePoints_subset v.2

lemma isFace_inter {s₁ s₂ : Set K.V} (h₁ : K.IsFace s₁) (h₂ : K.IsFace s₂) :
    K.IsFace (s₁ ∩ s₂) := by
  rcases h₁ with ⟨F₁, hF₁, rfl⟩
  rcases h₂ with ⟨F₂, hF₂, rfl⟩
  exact ⟨F₁ ∩ F₂, hF₁.inter hF₂, rfl⟩

lemma isFace_iInter_finset {ι : Type*} (I : Finset ι) (f : ι → Set K.V)
    (hf : ∀ i ∈ I, K.IsFace (f i)) :
    K.IsFace (⋂ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa using K.isFace_univ
  | insert a I ha ih =>
    have hEq : (⋂ i ∈ insert a I, f i) = f a ∩ ⋂ i ∈ I, f i := by
      ext v; simp
    rw [hEq]
    exact K.isFace_inter (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every extreme point of `K.P` is an exposed point of `K.P`. -/
lemma isExposed_singleton (v : K.V) : IsExposed ℝ K.P {v.val} := by
  intro _
  let V' : Set (Fin m → ℝ) := K.P.extremePoints ℝ \ {v.val}
  have hV'_fin : V'.Finite := K.V_finite.sdiff
  have hC_compact : IsCompact (convexHull ℝ V') := hV'_fin.isCompact_convexHull ℝ
  have hv_not_mem : v.val ∉ convexHull ℝ V' := by
    intro hv_mem
    rw [_root_.convexHull_eq] at hv_mem
    rcases hv_mem with ⟨ι, t, w, z, hnn, hsum, hz, hcm⟩
    have hpos_ex : ∃ i ∈ t, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi =>
        le_antisymm (hall i hi) (hnn i hi)
      linarith
    rcases hpos_ex with ⟨i₀, hi₀, hw₀⟩
    have hzi₀_ne : z i₀ ≠ v.val := (hz i₀ hi₀).2
    have hzi₀_P : z i₀ ∈ K.P := extremePoints_subset (hz i₀ hi₀).1
    have hle1 : w i₀ ≤ 1 := by
      have := Finset.single_le_sum (f := w) (fun j hj => hnn j hj) hi₀
      linarith
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · let u : Fin m → ℝ := (1 - w i₀)⁻¹ • ∑ j ∈ t.erase i₀, w j • z j
      have hu_P : u ∈ K.P := by
        have hsum_er : ∑ j ∈ t.erase i₀, (1 - w i₀)⁻¹ * w j = 1 := by
          rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi₀, hsum]
          field_simp [sub_ne_zero.mpr hlt1.ne']
        have hu_eq : u = ∑ j ∈ t.erase i₀, ((1 - w i₀)⁻¹ * w j) • z j := by
          dsimp [u]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul]
        rw [hu_eq]
        exact K.convex.sum_mem
          (fun j hj => mul_nonneg (inv_nonneg.mpr (by linarith)) (hnn j (Finset.mem_of_mem_erase hj)))
          hsum_er
          (fun j hj => extremePoints_subset (hz j (Finset.mem_of_mem_erase hj)).1)
      have hv_comb : w i₀ • z i₀ + (1 - w i₀) • u = v.val := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        have hcm' : ∑ j ∈ t, w j • z j = v.val := by
          rwa [Finset.centerMass_eq_of_sum_1 t z hsum] at hcm
        rw [← hcm']
        exact Finset.add_sum_erase t (fun j => w j • z j) hi₀
      have hv_seg : v.val ∈ openSegment ℝ (z i₀) u :=
        ⟨w i₀, 1 - w i₀, hw₀, by linarith, by ring, hv_comb⟩
      exact hzi₀_ne (v.2.2 hzi₀_P hu_P hv_seg)
    · have hrest0 : ∀ j ∈ t, j ≠ i₀ → w j = 0 := by
        intro j hj hne
        have hsum_er : ∑ k ∈ t.erase i₀, w k = 0 := by
          rw [Finset.sum_erase_eq_sub hi₀, hsum, heq1, sub_self]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
          hnn k (Finset.mem_of_mem_erase hk))).mp hsum_er j (Finset.mem_erase.mpr ⟨hne, hj⟩)
      have hv_eq : z i₀ = v.val := by
        have hcm' : ∑ j ∈ t, w j • z j = v.val := by
          rwa [Finset.centerMass_eq_of_sum_1 t z hsum] at hcm
        rw [← hcm', Finset.sum_eq_single i₀
          (fun j hj hne => by rw [hrest0 j hj hne, zero_smul])
          (fun h => absurd hi₀ h), heq1, one_smul]
      exact hzi₀_ne hv_eq
  obtain ⟨f, u, hfv, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ V') hC_compact.isClosed hv_not_mem
  refine ⟨-f, ?_⟩
  have hmax : ∀ y ∈ K.P, (-f) y ≤ (-f) v.val := by
    rw [K.eq_convexHull_V]
    refine linear_le_on_convexHull (-f).toLinearMap fun w hw => ?_
    change (-f) w ≤ (-f) v.val
    by_cases hwv : w = v.val
    · rw [hwv]
    · have hwV' : w ∈ convexHull ℝ V' := subset_convexHull ℝ V' ⟨hw, hwv⟩
      have := hfu w hwV'
      simp only [neg_apply]
      linarith
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact ⟨extremePoints_subset v.2, hmax⟩
  · rintro ⟨hxP, hx_max⟩
    have hlx : (-f) x = (-f) v.val :=
      le_antisymm (hmax x hxP) (hx_max v.val (extremePoints_subset v.2))
    rw [K.eq_convexHull_V] at hxP
    have hx_ch := mem_convexHull_of_linear_max (-f).toLinearMap
      (fun w hw => hmax w (extremePoints_subset hw)) hxP hlx
    have hsub : {w ∈ K.P.extremePoints ℝ | (-f).toLinearMap w = (-f) v.val} ⊆ {v.val} := by
      intro w ⟨hwV, hlw⟩
      by_contra hwv
      have hwV' : w ∈ convexHull ℝ V' := subset_convexHull ℝ V' ⟨hwV, hwv⟩
      have := hfu w hwV'
      change (-f) w = (-f) v.val at hlw
      simp only [neg_apply] at hlw
      linarith
    have hx_sing : x ∈ convexHull ℝ {v.val} := convexHull_mono hsub hx_ch
    rwa [convexHull_singleton, Set.mem_singleton_iff] at hx_sing

lemma isFace_singleton (v : K.V) : K.IsFace {v} := by
  refine ⟨{v.val}, K.isExposed_singleton v, ?_⟩
  ext w; simp [Subtype.ext_iff]

/-- Transitivity of exposed faces for polytopes: an exposed face of an exposed face of `K.P`
is an exposed face of `K.P`. -/
lemma isExposed_trans {F G : Set (Fin m → ℝ)}
    (hF : IsExposed ℝ K.P F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ K.P G := by
  intro hGne
  have hGsubF : G ⊆ F := by
    intro x hx
    rcases hG ⟨x, hx⟩ with ⟨l₂, rfl⟩
    exact hx.1
  have hFne : F.Nonempty := hGne.mono hGsubF
  rcases hF hFne with ⟨l₁, hFeq⟩
  rcases hG hGne with ⟨l₂, hGeq⟩
  rcases hGne with ⟨x₀, hx₀⟩
  have hx₀F : x₀ ∈ F := hGsubF hx₀
  have hM₁ : ∀ y ∈ K.P, l₁ y ≤ l₁ x₀ := by rw [hFeq] at hx₀F; exact hx₀F.2
  have hM₂ : ∀ y ∈ F, l₂ y ≤ l₂ x₀ := by rw [hGeq] at hx₀; exact hx₀.2
  let W : Finset (Fin m → ℝ) := K.V_finite.toFinset.filter (fun v => v ∉ F)
  have hW_pos : ∀ v ∈ W, 0 < l₁ x₀ - l₁ v := by
    intro v hv
    have hvV : v ∈ K.P.extremePoints ℝ := K.V_finite.mem_toFinset.mp (Finset.mem_filter.mp hv).1
    have hvnotF : v ∉ F := (Finset.mem_filter.mp hv).2
    have hle : l₁ v ≤ l₁ x₀ := hM₁ v (extremePoints_subset hvV)
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith
    · exfalso; apply hvnotF
      rw [hFeq]
      refine ⟨extremePoints_subset hvV, fun y hy => ?_⟩
      rw [heq]; exact hM₁ y hy
  let B : ℝ := 1 + ∑ v ∈ W, |l₂ v - l₂ x₀|
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ v ∈ W, |l₂ v - l₂ x₀| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let dMin : ℝ := if hW : W.Nonempty then W.inf' hW (fun v => l₁ x₀ - l₁ v) else 1
  have hdMin_pos : 0 < dMin := by
    dsimp [dMin]
    split_ifs with hW
    · rw [Finset.lt_inf'_iff]; exact hW_pos
    · norm_num
  let ε : ℝ := dMin / (2 * B)
  have hε_pos : 0 < ε := div_pos hdMin_pos (by linarith)
  let l : (Fin m → ℝ) →L[ℝ] ℝ := l₁ + ε • l₂
  have hV_bound : ∀ v ∈ K.P.extremePoints ℝ, l v ≤ l x₀ ∧ (l v = l x₀ → v ∈ G) := by
    intro v hv
    have hvP : v ∈ K.P := extremePoints_subset hv
    by_cases hvF : v ∈ F
    · have hl₁ : l₁ v = l₁ x₀ := by
        rw [hFeq] at hvF hx₀F
        exact le_antisymm (hx₀F.2 v hvF.1) (hvF.2 x₀ hx₀F.1)
      have hl₂ : l₂ v ≤ l₂ x₀ := hM₂ v hvF
      refine ⟨?_, ?_⟩
      · simp only [l, add_apply, smul_apply, smul_eq_mul]
        nlinarith
      · intro heq
        simp only [l, add_apply, smul_apply, smul_eq_mul, hl₁] at heq
        have hl₂eq : l₂ v = l₂ x₀ := by nlinarith
        rw [hGeq]
        refine ⟨hvF, fun y hy => ?_⟩
        rw [hl₂eq]; exact hM₂ y hy
    · have hvW : v ∈ W := Finset.mem_filter.mpr ⟨K.V_finite.mem_toFinset.mpr hv, hvF⟩
      have hWne : W.Nonempty := ⟨v, hvW⟩
      have hdle : dMin ≤ l₁ x₀ - l₁ v := by
        dsimp [dMin]; rw [dif_pos hWne]; exact Finset.inf'_le _ hvW
      have hBle : |l₂ v - l₂ x₀| ≤ B := by
        have h1 : |l₂ v - l₂ x₀| ≤ ∑ u ∈ W, |l₂ u - l₂ x₀| :=
          Finset.single_le_sum (f := fun u => |l₂ u - l₂ x₀|) (fun u _ => abs_nonneg _) hvW
        linarith
      have hstrict : l v < l x₀ := by
        simp only [l, add_apply, smul_apply, smul_eq_mul]
        have hmul : ε * (l₂ v - l₂ x₀) ≤ ε * |l₂ v - l₂ x₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        have hmul2 : ε * |l₂ v - l₂ x₀| ≤ ε * B :=
          mul_le_mul_of_nonneg_left hBle hε_pos.le
        have hεB : ε * B = dMin / 2 := by
          dsimp [ε]; field_simp [hB_pos.ne']
        linarith
      exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne⟩
  have hP_bound : ∀ y ∈ K.P, l y ≤ l x₀ := by
    rw [K.eq_convexHull_V]
    exact linear_le_on_convexHull l.toLinearMap fun v hv => (hV_bound v hv).1
  refine ⟨l, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hxG
    have hxF : x ∈ F := hGsubF hxG
    have hl₁ : l₁ x = l₁ x₀ := by
      rw [hFeq] at hxF hx₀F; exact le_antisymm (hx₀F.2 x hxF.1) (hxF.2 x₀ hx₀F.1)
    have hl₂ : l₂ x = l₂ x₀ := by
      rw [hGeq] at hxG hx₀; exact le_antisymm (hx₀.2 x hxG.1) (hxG.2 x₀ hx₀.1)
    refine ⟨K.exposed_subset hF hxF, fun y hy => ?_⟩
    have hlx : l x = l x₀ := by
      simp only [l, add_apply, smul_apply, smul_eq_mul, hl₁, hl₂]
    rw [hlx]; exact hP_bound y hy
  · rintro ⟨hxP, hxmax⟩
    have hlx : l x = l x₀ := le_antisymm (hP_bound x hxP) (hxmax x₀ (K.exposed_subset hF hx₀F))
    rw [K.eq_convexHull_V] at hxP
    have hxch := mem_convexHull_of_linear_max l.toLinearMap
      (fun v hv => (hV_bound v hv).1) hxP hlx
    have hGconv : Convex ℝ G := by
      rcases hG ⟨x₀, hx₀⟩ with ⟨l', hG'⟩
      rw [hG']
      intro a ha b hb u v hu hv huv
      refine ⟨(K.exposed_convex hF) ha.1 hb.1 hu hv huv, fun z hz => ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (ha.2 z hz) hu
      have h2 := mul_le_mul_of_nonneg_left (hb.2 z hz) hv
      have hM : u * l' z + v * l' z = l' z := by rw [← add_mul, huv, one_mul]
      linarith
    exact convexHull_min (fun v hv => (hV_bound v hv.1).2 hv.2) hGconv hxch

/-- Helper: extract a basis of `Fin m → ℝ` contained in `K.P`, and deduce `0 ∈ interior K.P`. -/
lemma zero_mem_interior : (0 : Fin m → ℝ) ∈ interior K.P := by
  by_cases hm0 : m = 0
  · subst hm0
    have hPu : K.P = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]; exact K.zero_mem
    rw [hPu, interior_univ]; trivial
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
  have hex_basis : ∀ k : ℕ, k ≤ m → ∃ b : Fin k → (Fin m → ℝ),
      (∀ i, b i ∈ K.P) ∧ LinearIndependent ℝ b := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨b, hbP, hbli⟩ := ih (by omega)
      have hsp_ne : Submodule.span ℝ (Set.range b) ≠ ⊤ := by
        intro htop
        have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = k := by
          rw [finrank_span_eq_card hbli, Fintype.card_fin]
        rw [htop, finrank_top, Module.finrank_fin_fun] at hfr
        omega
      have hex_v : ∃ v ∈ K.P, v ∉ Submodule.span ℝ (Set.range b) := by
        by_contra hall; push Not at hall
        have hle : Submodule.span ℝ K.P ≤ Submodule.span ℝ (Set.range b) :=
          Submodule.span_le.mpr hall
        rw [K.hspan] at hle
        exact hsp_ne (top_unique hle)
      rcases hex_v with ⟨v, hvP, hvnot⟩
      refine ⟨Fin.cons v b, ?_, ?_⟩
      · intro i
        refine Fin.cases hvP hbP i
      · exact LinearIndependent.finCons' v b hbli fun c y hy hc => by
          by_contra hc0
          apply hvnot
          have hcv : c • v = -y := eq_neg_of_add_eq_zero_left hc
          have hv_eq : v = (-c⁻¹) • y := by
            rw [← inv_smul_smul₀ hc0 v, hcv, smul_neg, neg_smul]
          exact hv_eq ▸ (Submodule.span ℝ (Set.range b)).smul_mem (-c⁻¹) hy
  obtain ⟨b, hbP, hbli⟩ := hex_basis m le_rfl
  let bas : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hbli (by simp)
  let e : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    bas.equivFun.toContinuousLinearEquiv
  let U : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∑ i : Fin m, |e x i| < 1}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun x : Fin m → ℝ => ∑ i : Fin m, |e x i|) :=
      continuous_finsetSum _ fun i _ =>
        continuous_abs.comp ((continuous_apply i).comp e.continuous)
    exact isOpen_lt hcont continuous_const
  have h0_U : (0 : Fin m → ℝ) ∈ U := by
    change ∑ i : Fin m, |e 0 i| < 1
    simp
  have hU_sub : U ⊆ K.P := by
    intro x hx
    change ∑ i : Fin m, |e x i| < 1 at hx
    have hsum_le : ∑ i : Fin m, |e x i| ≤ 1 := hx.le
    let w : Option (Fin m) → ℝ := fun o =>
      match o with
      | none => 1 - ∑ i : Fin m, |e x i|
      | some i => |e x i|
    let z : Option (Fin m) → (Fin m → ℝ) := fun o =>
      match o with
      | none => 0
      | some i => if 0 ≤ e x i then b i else -b i
    have hnn : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ w o := by
      intro o _; cases o with
      | none => dsimp [w]; linarith
      | some i => exact abs_nonneg _
    have hsum1 : ∑ o : Option (Fin m), w o = 1 := by
      rw [Fintype.sum_option]; dsimp [w]; ring
    have hzP : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), z o ∈ K.P := by
      intro o _; cases o with
      | none => exact K.zero_mem
      | some i =>
        dsimp [z]
        split_ifs
        · exact hbP i
        · exact K.hsym (b i) (hbP i)
    have hcomb : ∑ o : Option (Fin m), w o • z o = x := by
      rw [Fintype.sum_option]
      dsimp [w, z]
      rw [smul_zero, zero_add]
      have hterm : ∀ i : Fin m, |e x i| • (if 0 ≤ e x i then b i else -b i) = e x i • b i := by
        intro i
        split_ifs with hge
        · rw [abs_of_nonneg hge]
        · rw [abs_of_neg (lt_of_not_ge hge), smul_neg, neg_smul, neg_neg]
      simp_rw [hterm]
      have hrep := bas.sum_repr x
      simpa [e, bas] using hrep
    rw [← hcomb]
    exact K.convex.sum_mem hnn hsum1 hzP
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0_U⟩

/-- Every nonempty proper exposed face lies in `frontier K.P` and avoids `0`. -/
lemma face_subset_frontier_and_not_zero {s : Set K.V}
    (hs : K.IsFace s) (hne : s.Nonempty) (hprop : s ≠ Set.univ) :
    convexHull ℝ (Subtype.val '' s) ⊆ frontier K.P ∧
      (0 : Fin m → ℝ) ∉ convexHull ℝ (Subtype.val '' s) := by
  let F := convexHull ℝ (Subtype.val '' s)
  have hF : IsExposed ℝ K.P F := K.face_isExposed hs
  have hFne : F.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨v.val, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
  rcases hF hFne with ⟨l, hFeq⟩
  have hl_ne : l ≠ 0 := by
    intro hl0
    have hFP : F = K.P := by
      rw [hFeq, hl0]
      ext x; simp
    exact hprop ((K.face_convexHull_eq_P_iff hs).mp hFP)
  obtain ⟨z, hz⟩ : ∃ z : Fin m → ℝ, l z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hl_ne (ContinuousLinearMap.ext hall)
  obtain ⟨z', hz'pos⟩ : ∃ z' : Fin m → ℝ, 0 < l z' := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact ⟨-z, by rw [map_neg]; linarith⟩
    · exact ⟨z, hgt⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp K.zero_mem_interior)
  have hz'_ne : z' ≠ 0 := fun h => by rw [h, map_zero] at hz'pos; linarith
  have hnz : 0 < ‖z'‖ := norm_pos_iff.mpr hz'_ne
  let c : ℝ := r / (2 * ‖z'‖)
  have hc_pos : 0 < c := div_pos hr_pos (by linarith)
  have hcz_mem : c • z' ∈ K.P := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp [c]
    have hcalc : r / (2 * ‖z'‖) * ‖z'‖ = r / 2 := by field_simp [hnz.ne']
    rw [hcalc]; linarith
  have hcz_pos : 0 < l (c • z') := by
    rw [map_smul, smul_eq_mul]; exact mul_pos hc_pos hz'pos
  constructor
  · intro x hx
    refine ⟨subset_closure (K.exposed_subset hF hx), ?_⟩
    intro hx_int
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    let δ : ℝ := ρ / (2 * ‖z'‖)
    have hδ_pos : 0 < δ := div_pos hρ_pos (by linarith)
    have hpert_mem : x + δ • z' ∈ K.P := by
      apply hρ_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      dsimp [δ]
      have hcalc : ρ / (2 * ‖z'‖) * ‖z'‖ = ρ / 2 := by field_simp [hnz.ne']
      rw [hcalc]; linarith
    have hx_max : l (x + δ • z') ≤ l x := by
      change x ∈ F at hx
      rw [hFeq] at hx; exact hx.2 _ hpert_mem
    rw [map_add, map_smul, smul_eq_mul] at hx_max
    nlinarith
  · intro h0F
    change (0 : Fin m → ℝ) ∈ F at h0F
    rw [hFeq] at h0F
    have := h0F.2 (c • z') hcz_mem
    rw [map_zero] at this
    linarith

lemma faceDim_singleton (v : K.V) : K.faceDim {v} = 0 := by
  rw [faceDim, faceVec, Set.image_singleton, vectorSpan_singleton, finrank_bot]

lemma faceDim_univ : K.faceDim Set.univ = m := by
  have hvec : K.faceVec Set.univ = ⊤ := by
    rw [faceVec, Set.image_univ, Subtype.range_coe_subtype]
    have h0aff : (0 : Fin m → ℝ) ∈ affineSpan ℝ (K.P.extremePoints ℝ) :=
      convexHull_subset_affineSpan (K.P.extremePoints ℝ) (K.eq_convexHull_V ▸ K.zero_mem)
    have hle : Submodule.span ℝ (K.P.extremePoints ℝ) ≤ vectorSpan ℝ (K.P.extremePoints ℝ) := by
      rw [Submodule.span_le]
      intro v hv
      have := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (subset_affineSpan ℝ _ hv) h0aff
      simpa using this
    have hsp : Submodule.span ℝ (K.P.extremePoints ℝ) = ⊤ := by
      have hP_le : Submodule.span ℝ K.P ≤ Submodule.span ℝ (K.P.extremePoints ℝ) := by
        conv_lhs => rw [K.eq_convexHull_V]
        rw [Submodule.span_le]
        exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex
      exact top_unique (K.hspan ▸ hP_le)
    exact top_unique (hsp ▸ hle)
  rw [faceDim, hvec, finrank_top, Module.finrank_fin_fun]

lemma faceVec_mono {s₁ s₂ : Set K.V} (h : s₁ ⊆ s₂) : K.faceVec s₁ ≤ K.faceVec s₂ :=
  vectorSpan_mono ℝ (Set.image_mono h)

lemma faceVec_le_ker_of_exposed {s : Set K.V} {l : (Fin m → ℝ) →L[ℝ] ℝ}
    (hFeq : convexHull ℝ (Subtype.val '' s) = {x | x ∈ K.P ∧ ∀ y ∈ K.P, l y ≤ l x}) :
    K.faceVec s ≤ LinearMap.ker l.toLinearMap := by
  rw [faceVec, vectorSpan_def, Submodule.span_le]
  rintro w ⟨x, hx, y, hy, rfl⟩
  have hxF : x ∈ convexHull ℝ (Subtype.val '' s) := subset_convexHull ℝ _ hx
  have hyF : y ∈ convexHull ℝ (Subtype.val '' s) := subset_convexHull ℝ _ hy
  rw [hFeq] at hxF hyF
  change l (x - y) = 0
  rw [map_sub]
  linarith [hxF.2 y hyF.1, hyF.2 x hxF.1]

lemma faceDim_strictMono {s₁ s₂ : Set K.V}
    (h₁ : K.IsFace s₁) (h₁ne : s₁.Nonempty) (hsub : s₁ ⊂ s₂) :
    K.faceDim s₁ < K.faceDim s₂ := by
  have hle : K.faceVec s₁ ≤ K.faceVec s₂ := K.faceVec_mono hsub.subset
  have hdim_le : K.faceDim s₁ ≤ K.faceDim s₂ := Submodule.finrank_mono hle
  rcases lt_or_eq_of_le hdim_le with hlt | heq
  · exact hlt
  · exfalso
    have hvec_eq : K.faceVec s₁ = K.faceVec s₂ :=
      Submodule.eq_of_le_of_finrank_eq hle heq
    have hF₁ := K.face_isExposed h₁
    rcases h₁ne with ⟨p₀, hp₀⟩
    have hF₁ne : (convexHull ℝ (Subtype.val '' s₁)).Nonempty :=
      ⟨p₀.val, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩⟩
    rcases hF₁ hF₁ne with ⟨l, hFeq⟩
    have hker : K.faceVec s₁ ≤ LinearMap.ker l.toLinearMap := K.faceVec_le_ker_of_exposed hFeq
    obtain ⟨v, hv₂, hv₁⟩ := Set.exists_of_ssubset hsub
    have hdiff : v.val - p₀.val ∈ K.faceVec s₂ :=
      vsub_mem_vectorSpan ℝ ⟨v, hv₂, rfl⟩ ⟨p₀, hsub.subset hp₀, rfl⟩
    rw [← hvec_eq] at hdiff
    have hlv : l (v.val - p₀.val) = 0 := hker hdiff
    rw [map_sub] at hlv
    have hp₀F : p₀.val ∈ convexHull ℝ (Subtype.val '' s₁) :=
      subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩
    rw [hFeq] at hp₀F
    have hvF : v.val ∈ convexHull ℝ (Subtype.val '' s₁) := by
      rw [hFeq]
      refine ⟨extremePoints_subset v.2, fun y hy => ?_⟩
      linarith [hp₀F.2 y hy]
    have hv_in : v ∈ s₁ := by
      rw [← K.face_preimage_convexHull h₁]
      exact hvF
    exact hv₁ hv_in

/-- Helper: given `s₁ ⊂ s₂` nonempty faces with `faceDim s₁ + 2 ≤ faceDim s₂`, and `p₀ ∈ s₁`,
constructs `l₁` (exposing `s₁`), `u₁ ∈ faceVec s₂ ∩ ker l₁ \ faceVec s₁`, and `η` vanishing on
`faceVec s₁` with `η u₁ = 1`, producing two distinct intermediate faces `s_min ≠ s_max` strictly
between `s₁` and `s₂`. When `faceDim s₂ = faceDim s₁ + 2`, these are the ONLY intermediate faces. -/
private lemma slope_intermediate_faces {s₁ s₂ : Set K.V}
    (h₁ : K.IsFace s₁) (h₂ : K.IsFace s₂)
    (h₁ne : s₁.Nonempty) (hsub : s₁ ⊂ s₂)
    (hdim : K.faceDim s₁ + 2 ≤ K.faceDim s₂) :
    ∃ (s_min s_max : Set K.V),
      K.IsFace s_min ∧ K.IsFace s_max ∧
      s₁ ⊂ s_min ∧ s_min ⊂ s₂ ∧
      s₁ ⊂ s_max ∧ s_max ⊂ s₂ ∧
      s_min ≠ s_max ∧
      (K.faceDim s₂ = K.faceDim s₁ + 2 →
        ∀ s' : Set K.V, K.IsFace s' → s₁ ⊂ s' → s' ⊂ s₂ → s' = s_min ∨ s' = s_max) := by
  rcases h₁ne with ⟨p₀, hp₀⟩
  have hF₁ := K.face_isExposed h₁
  have hF₂ := K.face_isExposed h₂
  have hF₁ne : (convexHull ℝ (Subtype.val '' s₁)).Nonempty :=
    ⟨p₀.val, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩⟩
  rcases hF₁ hF₁ne with ⟨l₁, hF₁eq⟩
  have hp₀F₁ : p₀.val ∈ convexHull ℝ (Subtype.val '' s₁) :=
    subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩
  have hM₁ : ∀ y ∈ K.P, l₁ y ≤ l₁ p₀.val := by rw [hF₁eq] at hp₀F₁; exact hp₀F₁.2
  have hV₁_le_V₂ : K.faceVec s₁ ≤ K.faceVec s₂ := K.faceVec_mono hsub.subset
  have hV₁_ker : K.faceVec s₁ ≤ LinearMap.ker l₁.toLinearMap := K.faceVec_le_ker_of_exposed hF₁eq
  -- Compute finrank of `V₂ ∩ ker l₁`
  let l₁_res : K.faceVec s₂ →ₗ[ℝ] ℝ := l₁.toLinearMap.comp (K.faceVec s₂).subtype
  have hrk : Module.finrank ℝ (LinearMap.range l₁_res) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range l₁_res)
    simpa using this
  have hker_dim : K.faceDim s₂ - 1 ≤ Module.finrank ℝ (LinearMap.ker l₁_res) := by
    have h := LinearMap.finrank_range_add_finrank_ker l₁_res
    change Module.finrank ℝ (LinearMap.range l₁_res) +
      Module.finrank ℝ (LinearMap.ker l₁_res) = K.faceDim s₂ at h
    omega
  let V₁_in_V₂ : Submodule ℝ (K.faceVec s₂) := (K.faceVec s₁).comap (K.faceVec s₂).subtype
  have hV₁_in_le : V₁_in_V₂ ≤ LinearMap.ker l₁_res := by
    intro x hx; exact hV₁_ker hx
  have hV₁_in_dim : Module.finrank ℝ V₁_in_V₂ = K.faceDim s₁ := by
    have hmap : V₁_in_V₂.map (K.faceVec s₂).subtype = K.faceVec s₁ := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hV₁_le_V₂]
    rw [faceDim, ← hmap]
    exact (Submodule.equivMapOfInjective (K.faceVec s₂).subtype
      (Submodule.subtype_injective _) V₁_in_V₂).finrank_eq
  have hV₁_lt_ker : V₁_in_V₂ < LinearMap.ker l₁_res := by
    refine lt_of_le_of_ne hV₁_in_le ?_
    intro heq
    have := congrArg (fun M : Submodule ℝ (K.faceVec s₂) => Module.finrank ℝ M) heq
    rw [hV₁_in_dim] at this
    omega
  obtain ⟨u₁_sub, hu₁_ker, hu₁_not_V₁⟩ : ∃ u ∈ LinearMap.ker l₁_res, u ∉ V₁_in_V₂ := by
    by_contra hall; push Not at hall
    exact hV₁_lt_ker.ne (le_antisymm hV₁_in_le hall)
  let u₁ : Fin m → ℝ := u₁_sub.val
  have hu₁_V₂ : u₁ ∈ K.faceVec s₂ := u₁_sub.2
  have hu₁_l₁ : l₁ u₁ = 0 := hu₁_ker
  have hu₁_not : u₁ ∉ K.faceVec s₁ := hu₁_not_V₁
  -- Build a continuous linear functional `η` vanishing on `faceVec s₁` with `η u₁ = 1`
  let q := (K.faceVec s₁).mkQ
  have hqu₁_ne : q u₁ ≠ 0 := by
    intro h0
    exact hu₁_not ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨φ, hφ⟩ : ∃ φ : ((Fin m → ℝ) ⧸ K.faceVec s₁) →ₗ[ℝ] ℝ, φ (q u₁) = 1 := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ℝ ∙ q u₁)
    let g_span : ℝ →ₗ[ℝ] (ℝ ∙ q u₁) :=
      (LinearMap.toSpanSingleton ℝ _ (q u₁)).codRestrict (ℝ ∙ q u₁)
        (fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    have hg_bij : Function.Bijective g_span := by
      refine ⟨LinearMap.ker_eq_bot.mp (by
        rw [eq_bot_iff]; intro c hc
        rw [LinearMap.mem_ker] at hc
        have hval : c • q u₁ = 0 := congrArg Subtype.val hc
        exact (smul_eq_zero.mp hval).resolve_right hqu₁_ne), fun y => ?_⟩
      rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    let e_span : ℝ ≃ₗ[ℝ] (ℝ ∙ q u₁) := LinearEquiv.ofBijective g_span hg_bij
    let proj : ((Fin m → ℝ) ⧸ K.faceVec s₁) →ₗ[ℝ] (ℝ ∙ q u₁) :=
      Submodule.projectionOnto _ _ hC
    refine ⟨e_span.symm.toLinearMap.comp proj, ?_⟩
    have hmem : q u₁ ∈ ℝ ∙ q u₁ := Submodule.mem_span_singleton_self _
    have hproj : proj (q u₁) = ⟨q u₁, hmem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨q u₁, hmem⟩
    simp only [LinearMap.comp_apply, hproj, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [e_span, g_span])
  let η : (Fin m → ℝ) →L[ℝ] ℝ := (φ.comp q).toContinuousLinearMap
  have hη_V₁ : ∀ x ∈ K.faceVec s₁, η x = 0 := by
    intro x hx
    change φ (q x) = 0
    dsimp only [q]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  have hη_u₁ : η u₁ = 1 := hφ
  -- Properties of `l₁ (v - p₀)` on `s₂`
  have hl₁_s₂ : ∀ v ∈ s₂, l₁ (v.val - p₀.val) ≤ 0 ∧ (l₁ (v.val - p₀.val) = 0 ↔ v ∈ s₁) := by
    intro v hv₂
    have hle : l₁ v.val ≤ l₁ p₀.val := hM₁ v.val (extremePoints_subset v.2)
    refine ⟨by rw [map_sub]; linarith, ?_⟩
    rw [map_sub, sub_eq_zero]
    constructor
    · intro heq
      rw [← K.face_preimage_convexHull h₁]
      change v.val ∈ convexHull ℝ (Subtype.val '' s₁)
      rw [hF₁eq]
      refine ⟨extremePoints_subset v.2, fun y hy => ?_⟩
      rw [heq]; exact hM₁ y hy
    · intro hv₁
      have hvF : v.val ∈ convexHull ℝ (Subtype.val '' s₁) :=
        subset_convexHull ℝ _ ⟨v, hv₁, rfl⟩
      rw [hF₁eq] at hvF
      exact le_antisymm hle (hvF.2 p₀.val (extremePoints_subset p₀.2))
  let D : Finset K.V := (s₂ \ s₁).toFinite.toFinset
  have hD_mem : ∀ v : K.V, v ∈ D ↔ v ∈ s₂ ∧ v ∉ s₁ := by
    intro v; simp [D]
  have hDne : D.Nonempty := by
    obtain ⟨v, hv₂, hv₁⟩ := Set.exists_of_ssubset hsub
    exact ⟨v, (hD_mem v).mpr ⟨hv₂, hv₁⟩⟩
  have hD_neg : ∀ v ∈ D, 0 < -l₁ (v.val - p₀.val) := by
    intro v hv
    obtain ⟨hv₂, hv₁⟩ := (hD_mem v).mp hv
    have ⟨hle, hiff⟩ := hl₁_s₂ v hv₂
    have hne : l₁ (v.val - p₀.val) ≠ 0 := fun h => hv₁ (hiff.mp h)
    linarith [lt_of_le_of_ne hle hne]
  let slope : K.V → ℝ := fun v => η (v.val - p₀.val) / (-l₁ (v.val - p₀.val))
  let slMin : ℝ := D.inf' hDne slope
  let slMax : ℝ := D.sup' hDne slope
  have hsl_lt : slMin < slMax := by
    have hle : slMin ≤ slMax := by
      rcases hDne with ⟨v, hv⟩
      exact le_trans (Finset.inf'_le _ hv) (Finset.le_sup' _ hv)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      let ψ : (Fin m → ℝ) →L[ℝ] ℝ := η + slMax • l₁
      have hψ_s₂ : ∀ v ∈ s₂, ψ (v.val - p₀.val) = 0 := by
        intro v hv₂
        by_cases hv₁ : v ∈ s₁
        · have hvV₁ : v.val - p₀.val ∈ K.faceVec s₁ :=
            vsub_mem_vectorSpan ℝ ⟨v, hv₁, rfl⟩ ⟨p₀, hp₀, rfl⟩
          simp only [ψ, add_apply, smul_apply,
            smul_eq_mul, hη_V₁ _ hvV₁, (hl₁_s₂ v hv₂).2.mpr hv₁, mul_zero, add_zero]
        · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
          have hsl : slope v = slMax :=
            le_antisymm (Finset.le_sup' _ hvD) (heq ▸ Finset.inf'_le _ hvD)
          have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
          have hηv : η (v.val - p₀.val) = slMax * (-l₁ (v.val - p₀.val)) := by
            dsimp [slope] at hsl
            rw [← hsl, div_mul_cancel₀ _ hpos.ne']
          simp only [ψ, add_apply, smul_apply, smul_eq_mul, hηv]
          ring
      have hψ_V₂ : K.faceVec s₂ ≤ LinearMap.ker ψ.toLinearMap := by
        rw [faceVec, vectorSpan_def, Submodule.span_le]
        rintro w ⟨x, ⟨vx, hvx, rfl⟩, y, ⟨vy, hvy, rfl⟩, rfl⟩
        change ψ (vx.val - vy.val) = 0
        have heq_sub : vx.val - vy.val = (vx.val - p₀.val) - (vy.val - p₀.val) := by abel
        rw [heq_sub, map_sub, hψ_s₂ vx hvx, hψ_s₂ vy hvy, sub_self]
      have hψ_u₁ : ψ u₁ = 0 := hψ_V₂ hu₁_V₂
      simp only [ψ, add_apply, smul_apply,
        smul_eq_mul, hη_u₁, hu₁_l₁, mul_zero, add_zero] at hψ_u₁
      norm_num at hψ_u₁
  -- Helper: any functional `g` with `g (v - p₀) ≤ 0` on `s₂` exposes `{v ∈ s₂ | g (v - p₀) = 0}` in `K.P`
  have hexpose_in_s₂ : ∀ (g : (Fin m → ℝ) →L[ℝ] ℝ),
      (∀ v ∈ s₂, g (v.val - p₀.val) ≤ 0) →
      K.IsFace {v ∈ s₂ | g (v.val - p₀.val) = 0} := by
    intro g hg
    let s' : Set K.V := {v ∈ s₂ | g (v.val - p₀.val) = 0}
    let F₂ := convexHull ℝ (Subtype.val '' s₂)
    let G := {x ∈ F₂ | ∀ y ∈ F₂, g y ≤ g x}
    have hg_le : ∀ x ∈ F₂, g x ≤ g p₀.val := by
      refine linear_le_on_convexHull g.toLinearMap ?_
      rintro _ ⟨v, hv₂, rfl⟩
      have := hg v hv₂
      rw [map_sub] at this
      change g v.val ≤ g p₀.val
      linarith
    have hG_exp : IsExposed ℝ F₂ G := fun _ => ⟨g, rfl⟩
    have hG_P : IsExposed ℝ K.P G := K.isExposed_trans hF₂ hG_exp
    refine ⟨G, hG_P, ?_⟩
    ext v
    simp only [Set.mem_preimage, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv₂, hv0⟩
      have hvF₂ : v.val ∈ F₂ := subset_convexHull ℝ _ ⟨v, hv₂, rfl⟩
      rw [map_sub, sub_eq_zero] at hv0
      exact ⟨hvF₂, fun y hy => hv0.symm ▸ hg_le y hy⟩
    · rintro ⟨hvF₂, hvmax⟩
      have hv₂ : v ∈ s₂ := by
        rw [← K.face_preimage_convexHull h₂]; exact hvF₂
      have hp₀F₂ : p₀.val ∈ F₂ := subset_convexHull ℝ _ ⟨p₀, hsub.subset hp₀, rfl⟩
      have hge : g p₀.val ≤ g v.val := hvmax p₀.val hp₀F₂
      have hle : g v.val ≤ g p₀.val := hg_le v.val hvF₂
      refine ⟨hv₂, ?_⟩
      rw [map_sub]; linarith
  -- Construct `s_min` via `gMin := -η - slMin • l₁` and `s_max` via `gMax := η + slMax • l₁`
  let gMin : (Fin m → ℝ) →L[ℝ] ℝ := -η - slMin • l₁
  let gMax : (Fin m → ℝ) →L[ℝ] ℝ := η + slMax • l₁
  have hgMin_eval : ∀ v ∈ s₂, gMin (v.val - p₀.val) ≤ 0 ∧
      (gMin (v.val - p₀.val) = 0 ↔ v ∈ s₁ ∨ (v ∈ D ∧ slope v = slMin)) := by
    intro v hv₂
    by_cases hv₁ : v ∈ s₁
    · have hvV₁ : v.val - p₀.val ∈ K.faceVec s₁ :=
        vsub_mem_vectorSpan ℝ ⟨v, hv₁, rfl⟩ ⟨p₀, hp₀, rfl⟩
      have h0 : gMin (v.val - p₀.val) = 0 := by
        simp only [gMin, sub_apply, neg_apply,
          smul_apply, smul_eq_mul, hη_V₁ _ hvV₁,
          (hl₁_s₂ v hv₂).2.mpr hv₁, neg_zero, mul_zero, sub_zero]
      exact ⟨h0.le, ⟨fun _ => Or.inl hv₁, fun _ => h0⟩⟩
    · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
      have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
      have hge : slMin ≤ slope v := Finset.inf'_le _ hvD
      have hval : gMin (v.val - p₀.val) = (-l₁ (v.val - p₀.val)) * (slMin - slope v) := by
        have hlne : l₁ (v.val - p₀.val) ≠ 0 := by linarith
        simp only [gMin, slope, sub_apply, neg_apply, smul_apply, smul_eq_mul]
        field_simp [hlne]
        ring
      rw [hval]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith), ?_⟩
      constructor
      · intro h0
        rcases mul_eq_zero.mp h0 with hp0 | hsub0
        · linarith
        · exact Or.inr ⟨hvD, by linarith⟩
      · rintro (hv1 | ⟨_, hsl⟩)
        · exact absurd hv1 hv₁
        · rw [hsl, sub_self, mul_zero]
  have hgMax_eval : ∀ v ∈ s₂, gMax (v.val - p₀.val) ≤ 0 ∧
      (gMax (v.val - p₀.val) = 0 ↔ v ∈ s₁ ∨ (v ∈ D ∧ slope v = slMax)) := by
    intro v hv₂
    by_cases hv₁ : v ∈ s₁
    · have hvV₁ : v.val - p₀.val ∈ K.faceVec s₁ :=
        vsub_mem_vectorSpan ℝ ⟨v, hv₁, rfl⟩ ⟨p₀, hp₀, rfl⟩
      have h0 : gMax (v.val - p₀.val) = 0 := by
        simp only [gMax, add_apply, smul_apply,
          smul_eq_mul, hη_V₁ _ hvV₁, (hl₁_s₂ v hv₂).2.mpr hv₁, mul_zero, add_zero]
      exact ⟨h0.le, ⟨fun _ => Or.inl hv₁, fun _ => h0⟩⟩
    · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
      have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
      have hle : slope v ≤ slMax := Finset.le_sup' _ hvD
      have hval : gMax (v.val - p₀.val) = (-l₁ (v.val - p₀.val)) * (slope v - slMax) := by
        have hlne : l₁ (v.val - p₀.val) ≠ 0 := by linarith
        simp only [gMax, slope, add_apply, smul_apply, smul_eq_mul]
        field_simp [hlne]
        ring
      rw [hval]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith), ?_⟩
      constructor
      · intro h0
        rcases mul_eq_zero.mp h0 with hp0 | hsub0
        · linarith
        · exact Or.inr ⟨hvD, by linarith⟩
      · rintro (hv1 | ⟨_, hsl⟩)
        · exact absurd hv1 hv₁
        · rw [hsl, sub_self, mul_zero]
  let sMin : Set K.V := {v ∈ s₂ | gMin (v.val - p₀.val) = 0}
  let sMax : Set K.V := {v ∈ s₂ | gMax (v.val - p₀.val) = 0}
  obtain ⟨vMin, hvMinD, hvMin_sl⟩ := Finset.exists_mem_eq_inf' hDne slope
  obtain ⟨vMax, hvMaxD, hvMax_sl⟩ := Finset.exists_mem_eq_sup' hDne slope
  have hsMin_face : K.IsFace sMin := hexpose_in_s₂ gMin fun v hv => (hgMin_eval v hv).1
  have hsMax_face : K.IsFace sMax := hexpose_in_s₂ gMax fun v hv => (hgMax_eval v hv).1
  have hs₁_lt_min : s₁ ⊂ sMin := by
    refine ⟨fun v hv₁ => ⟨hsub.subset hv₁, (hgMin_eval v (hsub.subset hv₁)).2.mpr (Or.inl hv₁)⟩, ?_⟩
    intro hle
    have hvMin_in : vMin ∈ sMin :=
      ⟨((hD_mem vMin).mp hvMinD).1,
       (hgMin_eval vMin ((hD_mem vMin).mp hvMinD).1).2.mpr (Or.inr ⟨hvMinD, hvMin_sl.symm⟩)⟩
    exact ((hD_mem vMin).mp hvMinD).2 (hle hvMin_in)
  have hsMin_lt_s₂ : sMin ⊂ s₂ := by
    refine ⟨fun v hv => hv.1, ?_⟩
    intro hle
    have hvMax_in : vMax ∈ sMin := hle ((hD_mem vMax).mp hvMaxD).1
    rcases (hgMin_eval vMax hvMax_in.1).2.mp hvMax_in.2 with h1 | ⟨_, hsl⟩
    · exact ((hD_mem vMax).mp hvMaxD).2 h1
    · linarith
  have hs₁_lt_max : s₁ ⊂ sMax := by
    refine ⟨fun v hv₁ => ⟨hsub.subset hv₁, (hgMax_eval v (hsub.subset hv₁)).2.mpr (Or.inl hv₁)⟩, ?_⟩
    intro hle
    have hvMax_in : vMax ∈ sMax :=
      ⟨((hD_mem vMax).mp hvMaxD).1,
       (hgMax_eval vMax ((hD_mem vMax).mp hvMaxD).1).2.mpr (Or.inr ⟨hvMaxD, hvMax_sl.symm⟩)⟩
    exact ((hD_mem vMax).mp hvMaxD).2 (hle hvMax_in)
  have hsMax_lt_s₂ : sMax ⊂ s₂ := by
    refine ⟨fun v hv => hv.1, ?_⟩
    intro hle
    have hvMin_in : vMin ∈ sMax := hle ((hD_mem vMin).mp hvMinD).1
    rcases (hgMax_eval vMin hvMin_in.1).2.mp hvMin_in.2 with h1 | ⟨_, hsl⟩
    · exact ((hD_mem vMin).mp hvMinD).2 h1
    · linarith
  have hsMin_ne_max : sMin ≠ sMax := by
    intro heq
    have hvMin_in : vMin ∈ sMax := heq ▸ ⟨((hD_mem vMin).mp hvMinD).1,
      (hgMin_eval vMin ((hD_mem vMin).mp hvMinD).1).2.mpr (Or.inr ⟨hvMinD, hvMin_sl.symm⟩)⟩
    rcases (hgMax_eval vMin hvMin_in.1).2.mp hvMin_in.2 with h1 | ⟨_, hsl⟩
    · exact ((hD_mem vMin).mp hvMinD).2 h1
    · linarith
  refine ⟨sMin, sMax, hsMin_face, hsMax_face, hs₁_lt_min, hsMin_lt_s₂,
    hs₁_lt_max, hsMax_lt_s₂, hsMin_ne_max, ?_⟩
  -- Uniqueness when `faceDim s₂ = faceDim s₁ + 2`
  intro hdim2 s' hs' hs₁s' hs's₂
  have hF' := K.face_isExposed hs'
  have hF'ne : (convexHull ℝ (Subtype.val '' s')).Nonempty :=
    ⟨p₀.val, subset_convexHull ℝ _ ⟨p₀, hs₁s'.subset hp₀, rfl⟩⟩
  rcases hF' hF'ne with ⟨g, hF'eq⟩
  have hp₀F' : p₀.val ∈ convexHull ℝ (Subtype.val '' s') :=
    subset_convexHull ℝ _ ⟨p₀, hs₁s'.subset hp₀, rfl⟩
  have hMg : ∀ y ∈ K.P, g y ≤ g p₀.val := by rw [hF'eq] at hp₀F'; exact hp₀F'.2
  have hg_V₁ : K.faceVec s₁ ≤ LinearMap.ker g.toLinearMap :=
    le_trans (K.faceVec_mono hs₁s'.subset) (K.faceVec_le_ker_of_exposed hF'eq)
  -- Express `g` on `V₂` as `a • l₁ + b • η` using `finrank (V₂ ⧸ V₁) = 2`
  let Φ : K.faceVec s₂ →ₗ[ℝ] ℝ × ℝ :=
    (l₁.toLinearMap.comp (K.faceVec s₂).subtype).prod (η.toLinearMap.comp (K.faceVec s₂).subtype)
  have hkerΦ_eq : LinearMap.ker Φ = V₁_in_V₂ := by
    have hV₁_le_kerΦ : V₁_in_V₂ ≤ LinearMap.ker Φ := by
      intro x hx
      rw [LinearMap.mem_ker]
      exact Prod.ext (hV₁_ker hx) (hη_V₁ x.val hx)
    have hkerΦ_le_ker1 : LinearMap.ker Φ ≤ LinearMap.ker l₁_res := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      exact congrArg Prod.fst hx
    have hker1_dim : Module.finrank ℝ (LinearMap.ker l₁_res) ≤ K.faceDim s₁ + 1 := by
      have hne0 : l₁_res ≠ 0 := by
        intro h0
        obtain ⟨v, hvD⟩ := hDne
        have hv₂ := ((hD_mem v).mp hvD).1
        have hvdiff : v.val - p₀.val ∈ K.faceVec s₂ :=
          vsub_mem_vectorSpan ℝ ⟨v, hv₂, rfl⟩ ⟨p₀, hsub.subset hp₀, rfl⟩
        have hlv : l₁ (v.val - p₀.val) = 0 := congrArg (fun f => f ⟨v.val - p₀.val, hvdiff⟩) h0
        linarith [hD_neg v hvD]
      have hrk_pos : 0 < Module.finrank ℝ (LinearMap.range l₁_res) := by
        rw [Module.finrank_pos_iff]
        have : ∃ x, l₁_res x ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne0 (LinearMap.ext hall)
        rcases this with ⟨x, hx⟩
        exact ⟨⟨l₁_res x, x, rfl⟩, 0, fun h => hx (congrArg Subtype.val h)⟩
      have h := LinearMap.finrank_range_add_finrank_ker l₁_res
      change Module.finrank ℝ (LinearMap.range l₁_res) +
        Module.finrank ℝ (LinearMap.ker l₁_res) = K.faceDim s₂ at h
      omega
    have hkerΦ_lt : LinearMap.ker Φ < LinearMap.ker l₁_res := by
      refine lt_of_le_of_ne hkerΦ_le_ker1 ?_
      intro heq
      have hu₁_in : u₁_sub ∈ LinearMap.ker Φ := heq ▸ hu₁_ker
      have : η u₁ = 0 := congrArg Prod.snd hu₁_in
      linarith [hη_u₁]
    have hkerΦ_dim : Module.finrank ℝ (LinearMap.ker Φ) < Module.finrank ℝ (LinearMap.ker l₁_res) :=
      Submodule.finrank_lt_finrank_of_lt hkerΦ_lt
    have hdim_eq : Module.finrank ℝ V₁_in_V₂ = Module.finrank ℝ (LinearMap.ker Φ) := by
      have hle := Submodule.finrank_mono hV₁_le_kerΦ
      rw [hV₁_in_dim] at hle ⊢
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hV₁_le_kerΦ hdim_eq).symm
  have hΦ_surj : Function.Surjective Φ := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hkerΦ_eq, hV₁_in_dim] at h
    change Module.finrank ℝ (LinearMap.range Φ) + K.faceDim s₁ = K.faceDim s₂ at h
    have hrk2 : Module.finrank ℝ (LinearMap.range Φ) = Module.finrank ℝ (ℝ × ℝ) := by
      simp [Module.finrank_prod]; omega
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hrk2
  -- Lift `g` via `Φ` using `b₁ = (1, 0)` and `b₂ = (0, 1)`
  obtain ⟨e₁, he₁⟩ := hΦ_surj (1, 0)
  obtain ⟨e₂, he₂⟩ := hΦ_surj (0, 1)
  let a : ℝ := g e₁.val
  let b : ℝ := g e₂.val
  have hg_repr : ∀ x : K.faceVec s₂, g x.val = a * l₁ x.val + b * η x.val := by
    intro x
    let d : K.faceVec s₂ := x - l₁ x.val • e₁ - η x.val • e₂
    have hd_ker : d ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]
      simp only [d, map_sub, map_smul, he₁, he₂]
      ext
      · simp only [Φ, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
        change l₁ x.val - l₁ x.val * 1 - η x.val * 0 = 0
        ring
      · simp only [Φ, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
        change η x.val - l₁ x.val * 0 - η x.val * 1 = 0
        ring
    rw [hkerΦ_eq] at hd_ker
    have hgd : g d.val = 0 := hg_V₁ hd_ker
    have hd_val : d.val = x.val - l₁ x.val • e₁.val - η x.val • e₂.val := rfl
    rw [hd_val, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hgd
    dsimp [a, b]
    linarith
  have hg_s₂ : ∀ v ∈ s₂, g (v.val - p₀.val) ≤ 0 ∧ (g (v.val - p₀.val) = 0 ↔ v ∈ s') := by
    intro v hv₂
    have hle : g v.val ≤ g p₀.val := hMg v.val (extremePoints_subset v.2)
    refine ⟨by rw [map_sub]; linarith, ?_⟩
    rw [map_sub, sub_eq_zero]
    constructor
    · intro heq
      rw [← K.face_preimage_convexHull hs']
      change v.val ∈ convexHull ℝ (Subtype.val '' s')
      rw [hF'eq]
      refine ⟨extremePoints_subset v.2, fun y hy => ?_⟩
      rw [heq]; exact hMg y hy
    · intro hvs'
      have hvF' : v.val ∈ convexHull ℝ (Subtype.val '' s') :=
        subset_convexHull ℝ _ ⟨v, hvs', rfl⟩
      rw [hF'eq] at hvF'
      exact le_antisymm hle (hvF'.2 p₀.val (extremePoints_subset p₀.2))
  -- Pick `v' ∈ s' \ s₁` to relate `a` and `b`
  obtain ⟨v', hv's', hv'not1⟩ := Set.exists_of_ssubset hs₁s'
  have hv'D : v' ∈ D := (hD_mem v').mpr ⟨hs's₂.subset hv's', hv'not1⟩
  have hv'diff : v'.val - p₀.val ∈ K.faceVec s₂ :=
    vsub_mem_vectorSpan ℝ ⟨v', hs's₂.subset hv's', rfl⟩ ⟨p₀, hsub.subset hp₀, rfl⟩
  have hgv'0 : g (v'.val - p₀.val) = 0 := (hg_s₂ v' (hs's₂.subset hv's')).2.mpr hv's'
  have ha_eq : a = b * slope v' := by
    have h1 := hg_repr ⟨v'.val - p₀.val, hv'diff⟩
    rw [hgv'0] at h1
    have hpos : 0 < -l₁ (v'.val - p₀.val) := hD_neg v' hv'D
    have hlne' : l₁ (v'.val - p₀.val) ≠ 0 := by linarith
    dsimp [slope]
    field_simp [hlne']
    linarith
  have hg_D : ∀ v ∈ D, g (v.val - p₀.val) =
      (-l₁ (v.val - p₀.val)) * b * (slope v - slope v') := by
    intro v hvD
    have hv₂ := ((hD_mem v).mp hvD).1
    have hvdiff : v.val - p₀.val ∈ K.faceVec s₂ :=
      vsub_mem_vectorSpan ℝ ⟨v, hv₂, rfl⟩ ⟨p₀, hsub.subset hp₀, rfl⟩
    have h1 := hg_repr ⟨v.val - p₀.val, hvdiff⟩
    have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
    have hlne : l₁ (v.val - p₀.val) ≠ 0 := by linarith
    have hlne' : l₁ (v'.val - p₀.val) ≠ 0 := by linarith [hD_neg v' hv'D]
    rw [h1, ha_eq]
    dsimp [slope]
    field_simp [hlne, hlne']
    ring
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hs₂_sub : s₂ ⊆ s' := by
      intro v hv₂
      by_cases hv₁ : v ∈ s₁
      · exact hs₁s'.subset hv₁
      · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
        have h0 : g (v.val - p₀.val) = 0 := by rw [hg_D v hvD, hb0]; ring
        exact (hg_s₂ v hv₂).2.mp h0
    exact hs's₂.2 hs₂_sub
  rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · left
    have hsl_min : slope v' = slMin := by
      refine le_antisymm ?_ (Finset.inf'_le _ hv'D)
      rw [Finset.le_inf'_iff]
      intro v hvD
      have hle : g (v.val - p₀.val) ≤ 0 := (hg_s₂ v ((hD_mem v).mp hvD).1).1
      rw [hg_D v hvD] at hle
      have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
      have hneg_prod : (-l₁ (v.val - p₀.val)) * b < 0 := mul_neg_of_pos_of_neg hpos hb_neg
      nlinarith
    ext v
    constructor
    · intro hvs'
      have hv₂ := hs's₂.subset hvs'
      refine ⟨hv₂, (hgMin_eval v hv₂).2.mpr ?_⟩
      by_cases hv₁ : v ∈ s₁
      · exact Or.inl hv₁
      · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
        have h0 : g (v.val - p₀.val) = 0 := (hg_s₂ v hv₂).2.mpr hvs'
        rw [hg_D v hvD, hsl_min] at h0
        have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
        have hneg_prod : (-l₁ (v.val - p₀.val)) * b < 0 := mul_neg_of_pos_of_neg hpos hb_neg
        have : slope v = slMin := by nlinarith
        exact Or.inr ⟨hvD, this⟩
    · rintro ⟨hv₂, hv0⟩
      rcases (hgMin_eval v hv₂).2.mp hv0 with hv₁ | ⟨hvD, hsl⟩
      · exact hs₁s'.subset hv₁
      · apply (hg_s₂ v hv₂).2.mp
        rw [hg_D v hvD, hsl, hsl_min, sub_self, mul_zero]
  · right
    have hsl_max : slope v' = slMax := by
      refine le_antisymm (Finset.le_sup' _ hv'D) ?_
      rw [Finset.sup'_le_iff]
      intro v hvD
      have hle : g (v.val - p₀.val) ≤ 0 := (hg_s₂ v ((hD_mem v).mp hvD).1).1
      rw [hg_D v hvD] at hle
      have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
      have hpos_prod : 0 < (-l₁ (v.val - p₀.val)) * b := mul_pos hpos hb_pos
      nlinarith
    ext v
    constructor
    · intro hvs'
      have hv₂ := hs's₂.subset hvs'
      refine ⟨hv₂, (hgMax_eval v hv₂).2.mpr ?_⟩
      by_cases hv₁ : v ∈ s₁
      · exact Or.inl hv₁
      · have hvD : v ∈ D := (hD_mem v).mpr ⟨hv₂, hv₁⟩
        have h0 : g (v.val - p₀.val) = 0 := (hg_s₂ v hv₂).2.mpr hvs'
        rw [hg_D v hvD, hsl_max] at h0
        have hpos : 0 < -l₁ (v.val - p₀.val) := hD_neg v hvD
        have hpos_prod : 0 < (-l₁ (v.val - p₀.val)) * b := mul_pos hpos hb_pos
        have : slope v = slMax := by nlinarith
        exact Or.inr ⟨hvD, this⟩
    · rintro ⟨hv₂, hv0⟩
      rcases (hgMax_eval v hv₂).2.mp hv0 with hv₁ | ⟨hvD, hsl⟩
      · exact hs₁s'.subset hv₁
      · apply (hg_s₂ v hv₂).2.mp
        rw [hg_D v hvD, hsl, hsl_max, sub_self, mul_zero]

/-- Rank-0 Diamond Property: every 1-dimensional face `s₂` has exact two nonempty proper
subfaces, which are singletons `{v₁}` and `{v₂}` with `v₁ ≠ v₂`. -/
lemma diamond_rank0 {s₂ : Set K.V} (_h₂ : K.IsFace s₂) (hdim : K.faceDim s₂ = 1) :
    ∃ v₁ v₂ : K.V, v₁ ≠ v₂ ∧
      {v₁} ⊂ s₂ ∧ {v₂} ⊂ s₂ ∧
      ∀ s' : Set K.V, K.IsFace s' → s'.Nonempty → s' ⊂ s₂ → s' = {v₁} ∨ s' = {v₂} := by
  have hne : s₂.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, faceDim, faceVec, Set.image_empty,
      vectorSpan_empty, finrank_bot] at hdim
    omega
  have hne_bot : K.faceVec s₂ ≠ ⊥ := fun h => by
    rw [faceDim, h, finrank_bot] at hdim; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  -- Pick a linear functional `η` with `η u ≠ 0`
  obtain ⟨η, hηu⟩ : ∃ η : (Fin m → ℝ) →L[ℝ] ℝ, η u ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    exact ⟨ContinuousLinearMap.proj j, hj⟩
  have hη_inj : ∀ x y : K.V, x ∈ s₂ → y ∈ s₂ → η x.val = η y.val → x = y := by
    intro x y hx hy heq
    have hdiff : x.val - y.val ∈ K.faceVec s₂ :=
      vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have hsp : K.faceVec s₂ = ℝ ∙ u := by
      have hle : ℝ ∙ u ≤ K.faceVec s₂ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
      have hdim_sp : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu_ne
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_sp, ← faceDim, hdim])).symm
    rw [hsp, Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨c, hc⟩
    have h0 : c * η u = 0 := by
      have : η (c • u) = 0 := by rw [hc, map_sub, heq, sub_self]
      rwa [map_smul, smul_eq_mul] at this
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right hηu
    rw [hc0, zero_smul] at hc
    exact Subtype.ext (sub_eq_zero.mp hc.symm)
  let S₂ : Finset K.V := s₂.toFinite.toFinset
  have hS₂ne : S₂.Nonempty := by
    rcases hne with ⟨v, hv⟩; exact ⟨v, by simpa [S₂] using hv⟩
  obtain ⟨v₁, hv₁S, hv₁_min⟩ := Finset.exists_mem_eq_inf' hS₂ne (fun v : K.V => η v.val)
  obtain ⟨v₂, hv₂S, hv₂_max⟩ := Finset.exists_mem_eq_sup' hS₂ne (fun v : K.V => η v.val)
  have hv₁ : v₁ ∈ s₂ := by simpa [S₂] using hv₁S
  have hv₂ : v₂ ∈ s₂ := by simpa [S₂] using hv₂S
  have hv_ne : v₁ ≠ v₂ := by
    intro heq
    have hall : ∀ v ∈ s₂, v = v₁ := by
      intro v hv
      have hvS : v ∈ S₂ := by simpa [S₂] using hv
      have h1 : η v₁.val ≤ η v.val := hv₁_min ▸ Finset.inf'_le (f := fun x : K.V => η x.val) hvS
      have h2 : η v.val ≤ η v₂.val := hv₂_max ▸ Finset.le_sup' (f := fun x : K.V => η x.val) hvS
      rw [heq] at h1
      exact (hη_inj v v₂ hv hv₂ (le_antisymm h2 h1)).trans heq.symm
    have hs₂_eq : s₂ = {v₁} := by
      ext v; exact ⟨hall v, fun h => h ▸ hv₁⟩
    rw [hs₂_eq, K.faceDim_singleton] at hdim
    omega
  refine ⟨v₁, v₂, hv_ne,
    ⟨Set.singleton_subset_iff.mpr hv₁, fun h => hv_ne (h hv₂).symm⟩,
    ⟨Set.singleton_subset_iff.mpr hv₂, fun h => hv_ne (h hv₁)⟩, ?_⟩
  intro s' hs' hs'ne hs'sub
  have hdim' : K.faceDim s' < 1 := hdim ▸ K.faceDim_strictMono hs' hs'ne hs'sub
  have hdim0 : K.faceDim s' = 0 := by omega
  rcases hs'ne with ⟨w, hw⟩
  have hs'_eq : s' = {w} := by
    ext x
    constructor
    · intro hx
      have hdiff : x.val - w.val ∈ K.faceVec s' :=
        vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨w, hw, rfl⟩
      have hbot : K.faceVec s' = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      rw [hbot, Submodule.mem_bot] at hdiff
      exact Subtype.ext (sub_eq_zero.mp hdiff)
    · rintro rfl; exact hw
  rw [hs'_eq]
  have hw₂ : w ∈ s₂ := hs'sub.subset hw
  by_contra hneither
  push Not at hneither
  have hne1 : w ≠ v₁ := fun h => hneither.1 (by rw [h])
  have hne2 : w ≠ v₂ := fun h => hneither.2 (by rw [h])
  have hwS : w ∈ S₂ := by simpa [S₂] using hw₂
  have hle1 : η v₁.val ≤ η w.val := hv₁_min ▸ Finset.inf'_le (f := fun x : K.V => η x.val) hwS
  have hle2 : η w.val ≤ η v₂.val := hv₂_max ▸ Finset.le_sup' (f := fun x : K.V => η x.val) hwS
  have hlt1 : η v₁.val < η w.val := lt_of_le_of_ne hle1 fun heq => hne1 (hη_inj w v₁ hw₂ hv₁ heq.symm)
  have hlt2 : η w.val < η v₂.val := lt_of_le_of_ne hle2 fun heq => hne2 (hη_inj w v₂ hw₂ hv₂ heq)
  -- Express `w` as a strict convex combination of `v₁` and `v₂`
  have hdiff12 : v₂.val - v₁.val ∈ K.faceVec s₂ :=
    vsub_mem_vectorSpan ℝ ⟨v₂, hv₂, rfl⟩ ⟨v₁, hv₁, rfl⟩
  have hdiff12_ne : v₂.val - v₁.val ≠ 0 := sub_ne_zero.mpr (fun h => hv_ne (Subtype.ext h).symm)
  have hsp : K.faceVec s₂ = ℝ ∙ (v₂.val - v₁.val) := by
    have hle : ℝ ∙ (v₂.val - v₁.val) ≤ K.faceVec s₂ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hdiff12)
    have hdim_sp : Module.finrank ℝ (ℝ ∙ (v₂.val - v₁.val)) = 1 :=
      finrank_span_singleton hdiff12_ne
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_sp, ← faceDim, hdim])).symm
  have hw_diff : w.val - v₁.val ∈ K.faceVec s₂ :=
    vsub_mem_vectorSpan ℝ ⟨w, hw₂, rfl⟩ ⟨v₁, hv₁, rfl⟩
  rw [hsp, Submodule.mem_span_singleton] at hw_diff
  rcases hw_diff with ⟨t, ht⟩
  have ht_eq : t * (η v₂.val - η v₁.val) = η w.val - η v₁.val := by
    have := congrArg η ht
    simpa [map_sub, map_smul, smul_eq_mul] using this
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  have hw_seg : w.val ∈ openSegment ℝ v₁.val v₂.val := by
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    have : w.val = v₁.val + t • (v₂.val - v₁.val) := by rw [ht]; abel
    rw [this, smul_sub, sub_smul, one_smul]; abel
  exact hne1 (Subtype.ext (w.2.2 (extremePoints_subset v₁.2) (extremePoints_subset v₂.2) hw_seg).symm)

/-- Higher-rank Diamond Property: for `s₁ ⊂ s₂` with `faceDim s₂ = faceDim s₁ + 2`, there are
exact two faces `s_min ≠ s_max` strictly between `s₁` and `s₂`, both of dimension `faceDim s₁ + 1`. -/
lemma diamond_rank_pos {s₁ s₂ : Set K.V}
    (h₁ : K.IsFace s₁) (h₂ : K.IsFace s₂)
    (h₁ne : s₁.Nonempty) (hsub : s₁ ⊂ s₂)
    (hdim : K.faceDim s₂ = K.faceDim s₁ + 2) :
    ∃ s_min s_max : Set K.V,
      K.IsFace s_min ∧ K.IsFace s_max ∧
      s₁ ⊂ s_min ∧ s_min ⊂ s₂ ∧
      s₁ ⊂ s_max ∧ s_max ⊂ s₂ ∧
      s_min ≠ s_max ∧
      K.faceDim s_min = K.faceDim s₁ + 1 ∧
      K.faceDim s_max = K.faceDim s₁ + 1 ∧
      ∀ s' : Set K.V, K.IsFace s' → s₁ ⊂ s' → s' ⊂ s₂ → s' = s_min ∨ s' = s_max := by
  obtain ⟨s_min, s_max, hmin, hmax, h1min, hmin2, h1max, hmax2, hne, huniq⟩ :=
    K.slope_intermediate_faces h₁ h₂ h₁ne hsub (by omega)
  have hdim_min : K.faceDim s_min = K.faceDim s₁ + 1 := by
    have hlt1 := K.faceDim_strictMono h₁ h₁ne h1min
    have hlt2 := K.faceDim_strictMono hmin (h₁ne.mono h1min.subset) hmin2
    omega
  have hdim_max : K.faceDim s_max = K.faceDim s₁ + 1 := by
    have hlt1 := K.faceDim_strictMono h₁ h₁ne h1max
    have hlt2 := K.faceDim_strictMono hmax (h₁ne.mono h1max.subset) hmax2
    omega
  exact ⟨s_min, s_max, hmin, hmax, h1min, hmin2, h1max, hmax2, hne,
    hdim_min, hdim_max, huniq hdim⟩

/-- Between any two nested nonempty faces `s₁ ⊆ s₂`, there exists a strict chain of faces
increasing `faceDim` by `1` at each step. -/
lemma exists_chain_between : ∀ (k : ℕ) {s₁ s₂ : Set K.V},
    K.IsFace s₁ → K.IsFace s₂ → s₁.Nonempty → s₁ ⊆ s₂ →
    K.faceDim s₂ = K.faceDim s₁ + k →
    ∃ f : Fin (k + 1) → Set K.V,
      f 0 = s₁ ∧ f ⟨k, Nat.lt_succ_self k⟩ = s₂ ∧
      (∀ i, K.IsFace (f i)) ∧ (∀ i, (f i).Nonempty) ∧
      StrictMono f ∧ (∀ i, K.faceDim (f i) = K.faceDim s₁ + i.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s₁ s₂ h₁ h₂ h₁ne hsub hdim
    rcases eq_or_ne k 0 with rfl | hk0
    · have heq : s₁ = s₂ := by
        by_contra hne
        have hlt := K.faceDim_strictMono h₁ h₁ne (lt_of_le_of_ne hsub hne)
        omega
      subst heq
      refine ⟨fun _ => s₁, rfl, rfl, fun _ => h₁, fun _ => h₁ne, ?_, ?_⟩
      · intro i j hij; omega
      · intro i; dsimp only; have : i.val = 0 := by omega
        omega
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hssub : s₁ ⊂ s₂ := by
          refine lt_of_le_of_ne hsub ?_
          rintro rfl; omega
        refine ⟨fun i => if i.val = 0 then s₁ else s₂, by simp, by simp,
          fun i => by dsimp; split_ifs <;> assumption,
          fun i => by dsimp; split_ifs; exact h₁ne; exact h₁ne.mono hsub, ?_, ?_⟩
        · intro i j hij
          have hi : i.val = 0 := by omega
          have hj : j.val = 1 := by omega
          simp [hi, hj, hssub]
        · intro i
          by_cases hi : i.val = 0
          · simp [hi]
          · have hi1 : i.val = 1 := by omega
            simp [hi1, hdim]
      · have hk2 : 2 ≤ k := by omega
        have hssub : s₁ ⊂ s₂ := lt_of_le_of_ne hsub (by rintro rfl; omega)
        obtain ⟨s', _, hs', _, h1s', hs'2, _, _, _, _⟩ :=
          K.slope_intermediate_faces h₁ h₂ h₁ne hssub (by omega)
        have hlt1 := K.faceDim_strictMono h₁ h₁ne h1s'
        have hlt2 := K.faceDim_strictMono hs' (h₁ne.mono h1s'.subset) hs'2
        let k₁ := K.faceDim s' - K.faceDim s₁
        let k₂ := K.faceDim s₂ - K.faceDim s'
        have hk1_lt : k₁ < k := by omega
        have hk2_lt : k₂ < k := by omega
        obtain ⟨f₁, hf₁0, hf₁e, hf₁F, hf₁ne, hf₁sm, hf₁d⟩ :=
          ih k₁ hk1_lt h₁ hs' h₁ne h1s'.subset (by omega)
        obtain ⟨f₂, hf₂0, hf₂e, hf₂F, hf₂ne, hf₂sm, hf₂d⟩ :=
          ih k₂ hk2_lt hs' h₂ (h₁ne.mono h1s'.subset) hs'2.subset (by omega)
        let f : Fin (k + 1) → Set K.V := fun i =>
          if hi : i.val ≤ k₁ then f₁ ⟨i.val, by omega⟩
          else f₂ ⟨i.val - k₁, by omega⟩
        refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [f]; exact hf₁0
        · dsimp [f]; rw [dif_neg (by omega)]
          convert hf₂e using 2; ext; dsimp; omega
        · intro i; dsimp [f]; split_ifs
          · exact hf₁F _
          · exact hf₂F _
        · intro i; dsimp [f]; split_ifs
          · exact hf₁ne _
          · exact hf₂ne _
        · intro i j hij
          dsimp [f]
          split_ifs with hi hj hj
          · exact hf₁sm (Fin.mk_lt_mk.mpr hij)
          · have hle1 : f₁ ⟨i.val, by omega⟩ ⊆ s' := by
              have hle1' : f₁ ⟨i.val, by omega⟩ ⊆ f₁ ⟨k₁, Nat.lt_succ_self k₁⟩ := by
                by_cases he : i.val = k₁
                · have : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, Nat.lt_succ_self k₁⟩ :=
                    Fin.ext he
                  rw [this]
                · exact (hf₁sm (Fin.mk_lt_mk.mpr (by omega))).subset
              rwa [hf₁e] at hle1'
            have hlt2' : s' ⊂ f₂ ⟨j.val - k₁, by omega⟩ := by
              have hlt2'' : f₂ ⟨0, Nat.zero_lt_succ k₂⟩ ⊂ f₂ ⟨j.val - k₁, by omega⟩ :=
                hf₂sm (Fin.mk_lt_mk.mpr (by omega))
              rwa [show (⟨0, Nat.zero_lt_succ k₂⟩ : Fin (k₂ + 1)) = 0 from rfl, hf₂0] at hlt2''
            exact lt_of_le_of_lt hle1 hlt2'
          · exact absurd hij (by intro h; have : i.val < j.val := h; omega)
          · exact hf₂sm (Fin.mk_lt_mk.mpr (by omega))
        · intro i; dsimp [f]; split_ifs with hi
          · rw [hf₁d]
          · rw [hf₂d]; dsimp; omega

/-- Every combinatorial automorphism preserves `faceDim` of nonempty faces. -/
lemma faceDim_aut (c : Equiv.Perm K.V) (hc : ∀ s, K.IsFace s ↔ K.IsFace (c '' s))
    {s : Set K.V} (hs : K.IsFace s) (hne : s.Nonempty) :
    K.faceDim (c '' s) = K.faceDim s := by
  have hle : ∀ (e : Equiv.Perm K.V), (∀ t, K.IsFace t ↔ K.IsFace (e '' t)) →
      ∀ t, K.IsFace t → t.Nonempty → K.faceDim t ≤ K.faceDim (e '' t) := by
    intro e he t ht htne
    rcases htne with ⟨v, hv⟩
    obtain ⟨f, _, hfe, hfF, hfne, hfsm, _⟩ :=
      K.exists_chain_between (K.faceDim t) (K.isFace_singleton v) ht
        (Set.singleton_nonempty v) (Set.singleton_subset_iff.mpr hv)
        (by rw [K.faceDim_singleton, zero_add])
    have hsm_img : StrictMono (fun i : Fin (K.faceDim t + 1) => K.faceDim (e '' f i)) := by
      intro i j hij
      apply K.faceDim_strictMono ((he _).mp (hfF i)) ((hfne i).image e)
      refine ⟨Set.image_mono (hfsm hij).subset, fun hsub => (hfsm hij).not_ge fun x hx => ?_⟩
      obtain ⟨y, hy, hyx⟩ := hsub ⟨x, hx, rfl⟩
      exact e.injective hyx ▸ hy
    have hbound : ∀ i : Fin (K.faceDim t + 1), i.val ≤ K.faceDim (e '' f i) := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hprev := ih (by omega)
        have hstep : K.faceDim (e '' f ⟨i, by omega⟩) < K.faceDim (e '' f ⟨i + 1, hi⟩) :=
          hsm_img (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        dsimp only at hprev hstep ⊢
        omega
    have := hbound ⟨K.faceDim t, Nat.lt_succ_self _⟩
    rwa [hfe] at this
  have hc_inv : ∀ t, K.IsFace t ↔ K.IsFace (c.symm '' t) := by
    intro t
    have h1 := hc (c.symm '' t)
    have h2 : c '' (c.symm '' t) = t := by
      rw [← Set.image_comp]; simp
    rw [h2] at h1
    exact h1.symm
  have h1 := hle c hc s hs hne
  have h2 := hle c.symm hc_inv (c '' s) ((hc s).mp hs) (hne.image c)
  have hback : c.symm '' (c '' s) = s := by rw [← Set.image_comp]; simp
  rw [hback] at h2
  omega

-- ============================================================================
-- Section 3: Maximal Flags, Barycenters, Triangulation & Antipodal Criterion
-- ============================================================================

/-- A maximal flag of nonempty proper exposed faces of `K : SymPoly m`. -/
structure MaxFlag (K : SymPoly m) where
  face : Fin m → Set K.V
  isFace : ∀ i, K.IsFace (face i)
  nonempty : ∀ i, (face i).Nonempty
  ne_univ : ∀ i, face i ≠ Set.univ
  strictMono : StrictMono face
  dim : ∀ i, K.faceDim (face i) = i.val

lemma MaxFlag.ext {K : SymPoly m} {σ τ : MaxFlag K} (h : σ.face = τ.face) : σ = τ := by
  cases σ; cases τ; simp only [MaxFlag.mk.injEq]; exact h

noncomputable instance fintypeMaxFlag : Fintype (MaxFlag K) :=
  Fintype.ofInjective MaxFlag.face (fun _ _ h => MaxFlag.ext h)

/-- Every vertex extends to a maximal flag (for `m ≥ 1`). -/
lemma exists_maxFlag_with_vertex (hm : 1 ≤ m) (v : K.V) :
    ∃ σ : MaxFlag K, σ.face ⟨0, by omega⟩ = {v} := by
  obtain ⟨f, hf0, hfe, hfF, hfne, hfsm, hfd⟩ :=
    K.exists_chain_between m (K.isFace_singleton v) K.isFace_univ
      (Set.singleton_nonempty v) (Set.subset_univ _)
      (by rw [K.faceDim_singleton, K.faceDim_univ, zero_add])
  let σ : MaxFlag K :=
    { face := fun i => f ⟨i.val, by omega⟩
      isFace := fun i => hfF _
      nonempty := fun i => hfne _
      ne_univ := fun i h => by
        have hd := hfd ⟨i.val, by omega⟩
        rw [h, K.faceDim_univ, K.faceDim_singleton] at hd
        dsimp at hd; omega
      strictMono := fun i j hij => hfsm (Fin.mk_lt_mk.mpr hij)
      dim := fun i => by
        have hd := hfd ⟨i.val, by omega⟩
        rw [K.faceDim_singleton, zero_add] at hd
        exact hd }
  exact ⟨σ, hf0⟩

/-- Diamond-property flip uniqueness: for any maximal flag `σ` and rank `r`, there exists
a unique maximal flag `τ ≠ σ` agreeing with `σ` at all ranks `i ≠ r`. -/
lemma exists_unique_flip (hm : 2 ≤ m) (σ : MaxFlag K) (r : Fin m) :
    ∃! τ : MaxFlag K, τ ≠ σ ∧ ∀ i, i ≠ r → τ.face i = σ.face i := by
  -- Helper to assemble a flag `τ` by replacing rank `r` with `s'`
  have mkFlag : ∀ (s' : Set K.V), K.IsFace s' → s'.Nonempty → s' ≠ Set.univ →
      K.faceDim s' = r.val →
      (∀ i : Fin m, i.val < r.val → σ.face i ⊂ s') →
      (∀ i : Fin m, r.val < i.val → s' ⊂ σ.face i) →
      ∃ τ : MaxFlag K, τ.face r = s' ∧ ∀ i, i ≠ r → τ.face i = σ.face i := by
    intro s' hs' hs'ne hs'u hs'd hbelow habove
    refine ⟨{
      face := fun i => if i = r then s' else σ.face i
      isFace := fun i => by split_ifs; exact hs'; exact σ.isFace i
      nonempty := fun i => by split_ifs; exact hs'ne; exact σ.nonempty i
      ne_univ := fun i => by split_ifs; exact hs'u; exact σ.ne_univ i
      strictMono := fun i j hij => by
        dsimp only
        split_ifs with hi hj hj
        · exfalso; exact hij.ne (hi.trans hj.symm)
        · exact habove j (hi ▸ hij)
        · exact hbelow i (hj ▸ hij)
        · exact σ.strictMono hij
      dim := fun i => by
        split_ifs with hi
        · rw [hs'd, hi]
        · exact σ.dim i
    }, by simp, fun i hi => by simp [hi]⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    let r1 : Fin m := ⟨1, by omega⟩
    obtain ⟨v₁, v₂, hvne, hv1sub, hv2sub, huniq⟩ :=
      K.diamond_rank0 (σ.isFace r1) (σ.dim r1)
    have hσr_sub : σ.face r ⊂ σ.face r1 := σ.strictMono (by rw [Fin.lt_def]; dsimp [r1]; omega)
    have hσr_or := huniq (σ.face r) (σ.isFace r) (σ.nonempty r) hσr_sub
    let s' : Set K.V := if σ.face r = {v₁} then {v₂} else {v₁}
    have hs'_ne_σ : s' ≠ σ.face r := by
      dsimp [s']
      split_ifs with h
      · rw [h]; intro heq; exact hvne ((Set.singleton_eq_singleton_iff.mp heq).symm)
      · rw [hσr_or.resolve_left h]
        intro heq; exact hvne (Set.singleton_eq_singleton_iff.mp heq)
    have hs'_face : K.IsFace s' := by
      dsimp [s']; split_ifs <;> exact K.isFace_singleton _
    have hs'_ne : s'.Nonempty := by
      dsimp [s']; split_ifs <;> exact Set.singleton_nonempty _
    have hs'_dim : K.faceDim s' = r.val := by
      rw [hr0]; dsimp [s']; split_ifs <;> exact K.faceDim_singleton _
    have hs'_sub1 : s' ⊂ σ.face r1 := by
      dsimp [s']; split_ifs <;> assumption
    have hs'_nu : s' ≠ Set.univ := fun h => by
      have := K.faceDim_univ; rw [← h, hs'_dim] at this; omega
    obtain ⟨τ, hτr, hτag⟩ := mkFlag s' hs'_face hs'_ne hs'_nu hs'_dim
      (fun i hi => by omega)
      (fun i hi => by
        by_cases hi1 : i = r1
        · rwa [hi1]
        · have : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          exact lt_trans hs'_sub1 (σ.strictMono (by rw [Fin.lt_def]; dsimp [r1]; omega)))
    refine ⟨τ, ⟨fun h => hs'_ne_σ (by rw [← hτr, h]), hτag⟩, ?_⟩
    intro τ' ⟨hτ'ne, hτ'ag⟩
    have hτ'r_sub : τ'.face r ⊂ σ.face r1 := by
      have h1 : τ'.face r ⊂ τ'.face r1 := τ'.strictMono (by rw [Fin.lt_def]; dsimp [r1]; omega)
      rwa [hτ'ag r1 (fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega)] at h1
    have hτ'r_ne : τ'.face r ≠ σ.face r := by
      intro heq; apply hτ'ne
      refine MaxFlag.ext (funext fun i => ?_)
      by_cases hi : i = r
      · rw [hi, heq]
      · exact hτ'ag i hi
    have hτ'r_or := huniq (τ'.face r) (τ'.isFace r) (τ'.nonempty r) hτ'r_sub
    have hτ'r_eq : τ'.face r = s' := by
      dsimp [s']
      rcases hσr_or with h1 | h2
      · rw [if_pos h1]; exact hτ'r_or.resolve_left (h1 ▸ hτ'r_ne)
      · have hne1 : σ.face r ≠ {v₁} := by
          rw [h2]; intro h; exact hvne (Set.singleton_eq_singleton_iff.mp h).symm
        rw [if_neg hne1]; exact hτ'r_or.resolve_right (h2 ▸ hτ'r_ne)
    refine MaxFlag.ext (funext fun i => ?_)
    by_cases hi : i = r
    · rw [hi, hτ'r_eq, hτr]
    · rw [hτ'ag i hi, hτag i hi]
  · -- `r.val > 0`
    let rm : Fin m := ⟨r.val - 1, by omega⟩
    let s₁ : Set K.V := σ.face rm
    have hs₁F : K.IsFace s₁ := σ.isFace rm
    have hs₁ne : s₁.Nonempty := σ.nonempty rm
    have hs₁d : K.faceDim s₁ = r.val - 1 := σ.dim rm
    let s₂ : Set K.V :=
      if hlt : r.val + 1 < m then σ.face ⟨r.val + 1, hlt⟩ else Set.univ
    have hs₂F : K.IsFace s₂ := by
      dsimp [s₂]; split_ifs; exact σ.isFace _; exact K.isFace_univ
    have hs₂d : K.faceDim s₂ = K.faceDim s₁ + 2 := by
      dsimp [s₂]; split_ifs with hlt
      · rw [σ.dim, hs₁d]; dsimp; omega
      · rw [K.faceDim_univ, hs₁d]; omega
    have hs₁_lt_r : s₁ ⊂ σ.face r := σ.strictMono (by rw [Fin.lt_def]; dsimp [rm]; omega)
    have hr_lt_s₂ : σ.face r ⊂ s₂ := by
      dsimp [s₂]; split_ifs with hlt
      · exact σ.strictMono (by rw [Fin.lt_def]; dsimp; omega)
      · exact lt_of_le_of_ne (Set.subset_univ _) (σ.ne_univ r)
    have hs₁_lt_s₂ : s₁ ⊂ s₂ := lt_trans hs₁_lt_r hr_lt_s₂
    obtain ⟨sMin, sMax, hminF, hmaxF, h1min, hmin2, h1max, hmax2, hne_mm, hdim_min, hdim_max, huniq⟩ :=
      K.diamond_rank_pos hs₁F hs₂F hs₁ne hs₁_lt_s₂ hs₂d
    have hσr_or := huniq (σ.face r) (σ.isFace r) hs₁_lt_r hr_lt_s₂
    let s' : Set K.V := if σ.face r = sMin then sMax else sMin
    have hs'_ne_σ : s' ≠ σ.face r := by
      dsimp [s']
      split_ifs with h
      · rw [h]; exact hne_mm.symm
      · rw [hσr_or.resolve_left h]; exact hne_mm
    have hs'_face : K.IsFace s' := by dsimp [s']; split_ifs <;> assumption
    have hs'_1 : s₁ ⊂ s' := by dsimp [s']; split_ifs <;> assumption
    have hs'_2 : s' ⊂ s₂ := by dsimp [s']; split_ifs <;> assumption
    have hs'_ne : s'.Nonempty := hs₁ne.mono hs'_1.subset
    have hs'_dim : K.faceDim s' = r.val := by
      dsimp [s']; split_ifs <;> omega
    have hs'_nu : s' ≠ Set.univ := fun h => by
      have := K.faceDim_univ; rw [← h, hs'_dim] at this; omega
    obtain ⟨τ, hτr, hτag⟩ := mkFlag s' hs'_face hs'_ne hs'_nu hs'_dim
      (fun i hi => by
        by_cases him : i = rm
        · rwa [him]
        · have : i.val ≠ r.val - 1 := fun h => him (Fin.ext h)
          exact lt_trans (σ.strictMono (by rw [Fin.lt_def]; dsimp [rm]; omega)) hs'_1)
      (fun i hi => by
        have hlt : r.val + 1 < m := by omega
        have hs₂eq : s₂ = σ.face ⟨r.val + 1, hlt⟩ := by dsimp [s₂]; rw [dif_pos hlt]
        have hs'_sub_next : s' ⊂ σ.face ⟨r.val + 1, hlt⟩ := hs₂eq ▸ hs'_2
        by_cases hin : i = ⟨r.val + 1, hlt⟩
        · rwa [hin]
        · have : i.val ≠ r.val + 1 := fun h => hin (Fin.ext h)
          exact lt_trans hs'_sub_next (σ.strictMono (by rw [Fin.lt_def]; dsimp; omega)))
    refine ⟨τ, ⟨fun h => hs'_ne_σ (by rw [← hτr, h]), hτag⟩, ?_⟩
    intro τ' ⟨hτ'ne, hτ'ag⟩
    have hτ'1 : s₁ ⊂ τ'.face r := by
      have h1 : τ'.face rm ⊂ τ'.face r := τ'.strictMono (by rw [Fin.lt_def]; dsimp [rm]; omega)
      rwa [hτ'ag rm (fun h => by have := congrArg Fin.val h; dsimp [rm] at this; omega)] at h1
    have hτ'2 : τ'.face r ⊂ s₂ := by
      dsimp [s₂]; split_ifs with hlt
      · have h1 : τ'.face r ⊂ τ'.face ⟨r.val + 1, hlt⟩ :=
          τ'.strictMono (by rw [Fin.lt_def]; dsimp; omega)
        rwa [hτ'ag ⟨r.val + 1, hlt⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)] at h1
      · exact lt_of_le_of_ne (Set.subset_univ _) (τ'.ne_univ r)
    have hτ'r_ne : τ'.face r ≠ σ.face r := by
      intro heq; apply hτ'ne
      refine MaxFlag.ext (funext fun i => ?_)
      by_cases hi : i = r
      · rw [hi, heq]
      · exact hτ'ag i hi
    have hτ'r_or := huniq (τ'.face r) (τ'.isFace r) hτ'1 hτ'2
    have hτ'r_eq : τ'.face r = s' := by
      dsimp [s']
      rcases hσr_or with h1 | h2
      · rw [if_pos h1]; exact hτ'r_or.resolve_left (h1 ▸ hτ'r_ne)
      · rw [if_neg (h2 ▸ hne_mm.symm)]; exact hτ'r_or.resolve_right (h2 ▸ hτ'r_ne)
    refine MaxFlag.ext (funext fun i => ?_)
    by_cases hi : i = r
    · rw [hi, hτ'r_eq, hτr]
    · rw [hτ'ag i hi, hτag i hi]

noncomputable def flipFlag (hm : 2 ≤ m) (σ : MaxFlag K) (r : Fin m) : MaxFlag K :=
  Classical.choose (K.exists_unique_flip hm σ r).exists

lemma flipFlag_ne (hm : 2 ≤ m) (σ : MaxFlag K) (r : Fin m) :
    K.flipFlag hm σ r ≠ σ :=
  (Classical.choose_spec (K.exists_unique_flip hm σ r).exists).1

lemma flipFlag_agree (hm : 2 ≤ m) (σ : MaxFlag K) (r : Fin m) :
    ∀ i, i ≠ r → (K.flipFlag hm σ r).face i = σ.face i :=
  (Classical.choose_spec (K.exists_unique_flip hm σ r).exists).2

lemma flipFlag_unique (hm : 2 ≤ m) {σ τ : MaxFlag K} {r : Fin m}
    (hne : τ ≠ σ) (hag : ∀ i, i ≠ r → τ.face i = σ.face i) :
    τ = K.flipFlag hm σ r := by
  have hu := K.exists_unique_flip hm σ r
  have h1 := hu.unique ⟨hne, hag⟩ (Classical.choose_spec hu.exists)
  exact h1

lemma flipFlag_inv (hm : 2 ≤ m) (σ : MaxFlag K) (r : Fin m) :
    K.flipFlag hm (K.flipFlag hm σ r) r = σ :=
  (K.flipFlag_unique hm (K.flipFlag_ne hm σ r).symm
    (fun i hi => (K.flipFlag_agree hm σ r i hi).symm)).symm

/-- Action of a face-lattice automorphism `c` on `MaxFlag K`. -/
def autFlag (c : Equiv.Perm K.V) (hc : ∀ s, K.IsFace s ↔ K.IsFace (c '' s))
    (σ : MaxFlag K) : MaxFlag K where
  face i := c '' σ.face i
  isFace i := (hc _).mp (σ.isFace i)
  nonempty i := (σ.nonempty i).image c
  ne_univ i h := by
    apply σ.ne_univ i
    ext v
    simp only [Set.mem_univ, iff_true]
    have hcv : c v ∈ c '' σ.face i := h.symm ▸ Set.mem_univ (c v)
    rcases hcv with ⟨w, hw, hwc⟩
    exact c.injective hwc ▸ hw
  strictMono i j hij := by
    refine ⟨Set.image_mono (σ.strictMono hij).subset, fun hsub => (σ.strictMono hij).not_ge ?_⟩
    intro v hv
    obtain ⟨w, hw, hwc⟩ := hsub ⟨v, hv, rfl⟩
    exact c.injective hwc ▸ hw
  dim i := by
    rw [K.faceDim_aut c hc (σ.isFace i) (σ.nonempty i), σ.dim i]

/-- Barycenter of a finite vertex set `s : Set K.V`. -/
noncomputable def bary (s : Set K.V) : Fin m → ℝ :=
  ((s.toFinite.toFinset.card : ℝ)⁻¹) • ∑ v ∈ s.toFinite.toFinset, v.val

lemma bary_mem_convexHull {s : Set K.V} (hne : s.Nonempty) :
    K.bary s ∈ convexHull ℝ (Subtype.val '' s) := by
  let S : Finset K.V := s.toFinite.toFinset
  have hSne : S.Nonempty := by
    rcases hne with ⟨v, hv⟩; exact ⟨v, by simpa [S] using hv⟩
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have heq : K.bary s = ∑ v ∈ S, ((S.card : ℝ)⁻¹) • v.val := by
    dsimp [bary, S]; rw [Finset.smul_sum]
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.mpr hpos.le) ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · intro v hv
    exact subset_convexHull ℝ _ ⟨v, by simpa [S] using hv, rfl⟩

lemma bary_neg (a : Equiv.Perm K.V) (ha : ∀ v, (a v).val = -v.val) (s : Set K.V) :
    K.bary (a '' s) = -K.bary s := by
  let S : Finset K.V := s.toFinite.toFinset
  have himg : (a '' s).toFinite.toFinset = S.image a := by
    ext v; simp [S]
  dsimp [bary]
  rw [himg, Finset.card_image_of_injective S a.injective,
    Finset.sum_image (fun x _ y _ h => a.injective h)]
  simp_rw [ha]
  rw [Finset.sum_neg_distrib, smul_neg]

/-- `K.bary s` lies in the convex hull of an exposed face `t` iff `s ⊆ t`. -/
lemma bary_mem_face_iff {s t : Set K.V} (hsne : s.Nonempty) (ht : K.IsFace t) :
    K.bary s ∈ convexHull ℝ (Subtype.val '' t) ↔ s ⊆ t := by
  constructor
  · intro hmem
    let Ft := convexHull ℝ (Subtype.val '' t)
    have hFt_exp : IsExposed ℝ K.P Ft := K.face_isExposed ht
    rcases hFt_exp ⟨K.bary s, hmem⟩ with ⟨l, hFteq⟩
    have hM : ∀ y ∈ K.P, l y ≤ l (K.bary s) := by
      change K.bary s ∈ Ft at hmem; rw [hFteq] at hmem; exact hmem.2
    let S : Finset K.V := s.toFinite.toFinset
    have hSne : S.Nonempty := by rcases hsne with ⟨v, hv⟩; exact ⟨v, by simpa [S] using hv⟩
    have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
    have hsum0 : ∑ v ∈ S, (l (K.bary s) - l v.val) = 0 := by
      have h1 : l (K.bary s) = (S.card : ℝ)⁻¹ * ∑ v ∈ S, l v.val := by
        dsimp [bary, S]; rw [map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ v ∈ S, l v.val = (S.card : ℝ) * l (K.bary s) := by
        rw [h1, mul_inv_cancel_left₀ hpos.ne']
      linarith
    intro v hv
    have hvS : v ∈ S := by simpa [S] using hv
    have hnn : ∀ w ∈ S, 0 ≤ l (K.bary s) - l w.val := fun w _ =>
      sub_nonneg.mpr (hM w.val (extremePoints_subset w.2))
    have hv0 : l (K.bary s) - l v.val = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v hvS
    rw [← K.face_preimage_convexHull ht]
    change v.val ∈ Ft
    rw [hFteq]
    refine ⟨extremePoints_subset v.2, fun y hy => ?_⟩
    linarith [hM y hy]
  · intro hsub
    exact convexHull_mono (Set.image_mono hsub) (K.bary_mem_convexHull hsne)

/-- A convex combination of barycenters lies in an exposed face `t` iff every face with
strictly positive weight is contained in `t`. -/
lemma bary_comb_mem_face_iff {ι : Type*} (I : Finset ι)
    (f : ι → Set K.V) (hfne : ∀ i ∈ I, (f i).Nonempty)
    (α : ι → ℝ) (hnn : ∀ i ∈ I, 0 ≤ α i) (hsum : ∑ i ∈ I, α i = 1)
    {t : Set K.V} (ht : K.IsFace t) :
    (∑ i ∈ I, α i • K.bary (f i)) ∈ convexHull ℝ (Subtype.val '' t) ↔
      ∀ i ∈ I, 0 < α i → f i ⊆ t := by
  let x := ∑ i ∈ I, α i • K.bary (f i)
  let Ft := convexHull ℝ (Subtype.val '' t)
  constructor
  · intro hx
    have hFt_exp : IsExposed ℝ K.P Ft := K.face_isExposed ht
    rcases hFt_exp ⟨x, hx⟩ with ⟨l, hFteq⟩
    have hM : ∀ y ∈ K.P, l y ≤ l x := by
      change x ∈ Ft at hx; rw [hFteq] at hx; exact hx.2
    have hbP : ∀ i ∈ I, K.bary (f i) ∈ K.P := fun i hi =>
      K.eq_convexHull_V ▸ convexHull_mono (by rintro _ ⟨v, _, rfl⟩; exact v.2)
        (K.bary_mem_convexHull (hfne i hi))
    have hsum0 : ∑ i ∈ I, α i * (l x - l (K.bary (f i))) = 0 := by
      have h1 : ∑ i ∈ I, α i * (l x - l (K.bary (f i))) =
          (∑ i ∈ I, α i) * l x - l x := by
        dsimp only [x]
        rw [Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [h1, hsum, one_mul, sub_self]
    intro i hi hαi
    have hterm_nn : ∀ j ∈ I, 0 ≤ α j * (l x - l (K.bary (f j))) := fun j hj =>
      mul_nonneg (hnn j hj) (sub_nonneg.mpr (hM _ (hbP j hj)))
    have h0 : α i * (l x - l (K.bary (f i))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i hi
    have hli : l (K.bary (f i)) = l x := by
      rcases mul_eq_zero.mp h0 with h | h <;> linarith
    have hbi_Ft : K.bary (f i) ∈ Ft := by
      rw [hFteq]
      refine ⟨hbP i hi, fun y hy => ?_⟩
      rw [hli]; exact hM y hy
    exact (K.bary_mem_face_iff (hfne i hi) ht).mp hbi_Ft
  · intro hall
    let I' := I.filter (fun i => 0 < α i)
    have hsum' : ∑ i ∈ I', α i = 1 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ I) fun i hi hi' => ?_
      have hle : α i ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hi' (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      linarith [hnn i hi]
    have hx' : x = ∑ i ∈ I', α i • K.bary (f i) := by
      dsimp only [x]; symm
      refine Finset.sum_subset (Finset.filter_subset _ I) fun i hi hi' => ?_
      have hle : α i ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hi' (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      have h0 : α i = 0 := by linarith [hnn i hi]
      simp [h0]
    change x ∈ Ft
    rw [hx']
    refine (convex_convexHull ℝ _).sum_mem
      (fun i hi => hnn i (Finset.mem_filter.mp hi).1) hsum' fun i hi => ?_
    exact (K.bary_mem_face_iff (hfne i (Finset.mem_filter.mp hi).1) ht).mpr
      (hall i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

/-- The minimal exposed face containing a point `x ∈ K.P`. -/
def minFace (x : Fin m → ℝ) : Set K.V :=
  ⋂ (t : Set K.V) (_ : K.IsFace t ∧ x ∈ convexHull ℝ (Subtype.val '' t)), t

lemma minFace_isFace (x : Fin m → ℝ) : K.IsFace (K.minFace x) := by
  let I : Finset (Set K.V) :=
    Finset.univ.filter (fun t : Set K.V => K.IsFace t ∧ x ∈ convexHull ℝ (Subtype.val '' t))
  have hEq : K.minFace x = ⋂ t ∈ I, t := by
    ext v; simp [minFace, I]
  rw [hEq]
  exact K.isFace_iInter_finset I id fun t ht => (Finset.mem_filter.mp ht).2.1

lemma mem_minFace_convexHull {x : Fin m → ℝ} (hx : x ∈ K.P) :
    x ∈ convexHull ℝ (Subtype.val '' K.minFace x) := by
  let I : Finset (Set K.V) :=
    Finset.univ.filter (fun t : Set K.V => K.IsFace t ∧ x ∈ convexHull ℝ (Subtype.val '' t))
  have hI_exp : ∀ J : Finset (Set K.V),
      (∀ t ∈ J, K.IsFace t ∧ x ∈ convexHull ℝ (Subtype.val '' t)) →
      x ∈ convexHull ℝ (Subtype.val '' (⋂ t ∈ J, t)) := by
    intro J hJ
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      rwa [(K.face_convexHull_eq_P_iff K.isFace_univ).mpr rfl]
    | insert a J ha ih =>
      have h1 := hJ a (Finset.mem_insert_self a J)
      have h2 := ih fun t ht => hJ t (Finset.mem_insert_of_mem ht)
      let F₁ := convexHull ℝ (Subtype.val '' a)
      let F₂ := convexHull ℝ (Subtype.val '' (⋂ t ∈ J, t))
      have hF₁ : IsExposed ℝ K.P F₁ := K.face_isExposed h1.1
      have hF₂ : IsExposed ℝ K.P F₂ :=
        K.face_isExposed (K.isFace_iInter_finset J (fun t => t) fun t ht =>
          (hJ t (Finset.mem_insert_of_mem ht)).1)
      have hInter : IsExposed ℝ K.P (F₁ ∩ F₂) := hF₁.inter hF₂
      have hpre : (Subtype.val ⁻¹' (F₁ ∩ F₂) : Set K.V) = ⋂ t ∈ insert a J, t := by
        rw [Set.preimage_inter]
        dsimp only [F₁, F₂]
        rw [K.face_preimage_convexHull h1.1,
          K.face_preimage_convexHull (K.isFace_iInter_finset J (fun t => t) fun t ht =>
            (hJ t (Finset.mem_insert_of_mem ht)).1)]
        ext v; simp
      rw [← hpre, ← K.exposed_eq_convexHull_verts hInter]
      exact ⟨h1.2, h2⟩
  have hEq : K.minFace x = ⋂ t ∈ I, t := by ext v; simp [minFace, I]
  rw [hEq]
  exact hI_exp I fun t ht => (Finset.mem_filter.mp ht).2

lemma minFace_subset {x : Fin m → ℝ} {t : Set K.V}
    (ht : K.IsFace t) (hx : x ∈ convexHull ℝ (Subtype.val '' t)) :
    K.minFace x ⊆ t := by
  intro v hv
  simp only [minFace, Set.mem_iInter] at hv
  exact hv t ⟨ht, hx⟩

lemma minFace_nonempty {x : Fin m → ℝ} (hx : x ∈ K.P) : (K.minFace x).Nonempty := by
  by_contra hemp
  have h0 : K.minFace x = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
  have hmem := K.mem_minFace_convexHull hx
  rw [h0, Set.image_empty, convexHull_empty] at hmem
  exact hmem

/-- For a strictly increasing chain of nonempty faces `f : Fin k → Set K.V` and convex weights `α`,
if `j` is the largest index with `0 < α j`, then `minFace (∑ i, α i • bary (f i)) = f j`. -/
lemma minFace_of_bary_chain {k : ℕ} (f : Fin k → Set K.V)
    (hfF : ∀ i, K.IsFace (f i)) (hfne : ∀ i, (f i).Nonempty) (hfsm : StrictMono f)
    (α : Fin k → ℝ) (hnn : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    (j : Fin k) (hαj : 0 < α j) (hmax : ∀ i, 0 < α i → i ≤ j) :
    K.minFace (∑ i, α i • K.bary (f i)) = f j := by
  apply Set.Subset.antisymm
  · apply K.minFace_subset (hfF j)
    rw [K.bary_comb_mem_face_iff Finset.univ f (fun i _ => hfne i) α
      (fun i _ => hnn i) hsum (hfF j)]
    intro i _ hαi
    exact hfsm.monotone (hmax i hαi)
  · have hxP : (∑ i, α i • K.bary (f i)) ∈ K.P := by
      have hmem : (∑ i, α i • K.bary (f i)) ∈ convexHull ℝ (Subtype.val '' f j) := by
        rw [K.bary_comb_mem_face_iff Finset.univ f (fun i _ => hfne i) α
          (fun i _ => hnn i) hsum (hfF j)]
        intro i _ hαi; exact hfsm.monotone (hmax i hαi)
      exact K.exposed_subset (K.face_isExposed (hfF j)) hmem
    have hmem_min := K.mem_minFace_convexHull hxP
    rw [K.bary_comb_mem_face_iff Finset.univ f (fun i _ => hfne i) α
      (fun i _ => hnn i) hsum (K.minFace_isFace _)] at hmem_min
    exact hmem_min j (Finset.mem_univ j) hαj

/-- Core uniqueness lemma for barycentric subdivision: two strictly positive convex combinations
of barycenters along strictly increasing chains of nonempty faces that represent the SAME point
must have the exact same set of faces! -/
lemma eq_range_of_bary_chain_eq : ∀ (n : ℕ) {k₁ k₂ : ℕ}
    (f₁ : Fin k₁ → Set K.V) (f₂ : Fin k₂ → Set K.V),
    k₁ + k₂ = n →
    (∀ i, K.IsFace (f₁ i)) → (∀ i, (f₁ i).Nonempty) → StrictMono f₁ →
    (∀ i, K.IsFace (f₂ i)) → (∀ i, (f₂ i).Nonempty) → StrictMono f₂ →
    ∀ (α₁ : Fin k₁ → ℝ) (α₂ : Fin k₂ → ℝ),
    (∀ i, 0 < α₁ i) → ∑ i, α₁ i = 1 →
    (∀ i, 0 < α₂ i) → ∑ i, α₂ i = 1 →
    ∑ i, α₁ i • K.bary (f₁ i) = ∑ i, α₂ i • K.bary (f₂ i) →
    Set.range f₁ = Set.range f₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k₁ k₂ f₁ f₂ hkn h1F h1ne h1sm h2F h2ne h2sm α₁ α₂ hα₁ hsum₁ hα₂ hsum₂ heq
    cases k₁ with
    | zero => simp at hsum₁
    | succ k₁ =>
      cases k₂ with
      | zero => simp at hsum₂
      | succ k₂ =>
        let last₁ : Fin (k₁ + 1) := Fin.last k₁
        let last₂ : Fin (k₂ + 1) := Fin.last k₂
        have hm₁ := K.minFace_of_bary_chain f₁ h1F h1ne h1sm α₁
          (fun i => (hα₁ i).le) hsum₁ last₁ (hα₁ last₁) (fun i _ => Fin.le_last i)
        have hm₂ := K.minFace_of_bary_chain f₂ h2F h2ne h2sm α₂
          (fun i => (hα₂ i).le) hsum₂ last₂ (hα₂ last₂) (fun i _ => Fin.le_last i)
        have htop_eq : f₁ last₁ = f₂ last₂ := by rw [← hm₁, heq, hm₂]
        -- Helper: cannot have `α₁ last₁ > α₂ last₂`
        have hnot_gt : ∀ {a b : ℕ} (g₁ : Fin (a + 1) → Set K.V) (g₂ : Fin (b + 1) → Set K.V),
            (∀ i, K.IsFace (g₁ i)) → (∀ i, (g₁ i).Nonempty) → StrictMono g₁ →
            (∀ i, K.IsFace (g₂ i)) → (∀ i, (g₂ i).Nonempty) → StrictMono g₂ →
            ∀ (w₁ : Fin (a + 1) → ℝ) (w₂ : Fin (b + 1) → ℝ),
            (∀ i, 0 < w₁ i) → ∑ i, w₁ i = 1 →
            (∀ i, 0 < w₂ i) → ∑ i, w₂ i = 1 →
            g₁ (Fin.last a) = g₂ (Fin.last b) →
            ∑ i, w₁ i • K.bary (g₁ i) = ∑ i, w₂ i • K.bary (g₂ i) →
            ¬ (w₂ (Fin.last b) < w₁ (Fin.last a)) := by
          intro a b g₁ g₂ hg1F hg1ne hg1sm hg2F hg2ne hg2sm w₁ w₂ hw1 hs1 hw2 hs2 htop hcomb hgt
          let la : Fin (a + 1) := Fin.last a
          let lb : Fin (b + 1) := Fin.last b
          cases b with
          | zero =>
            have h1 : w₂ lb = 1 := by simpa [lb] using hs2
            have hle1 : w₁ la ≤ 1 := by
              rw [← hs1]; exact Finset.single_le_sum (fun i _ => (hw1 i).le) (Finset.mem_univ la)
            linarith
          | succ b' =>
            let T : ℝ := ∑ j : Fin (b' + 1), w₂ j.castSucc
            have hT_eq : T = 1 - w₂ lb := by
              rw [Fin.sum_univ_castSucc] at hs2
              dsimp [T, lb]; linarith
            have hT_pos : 0 < T := by
              let z0 : Fin (b' + 1) := 0
              dsimp [T]
              exact lt_of_lt_of_le (hw2 z0.castSucc)
                (Finset.single_le_sum (fun j _ => (hw2 j.castSucc).le) (Finset.mem_univ z0))
            let w₁' : Fin (a + 1) → ℝ := fun i =>
              if i = la then (w₁ la - w₂ lb) / T else w₁ i / T
            have hw1'_nn : ∀ i, 0 ≤ w₁' i := by
              intro i; dsimp [w₁']; split_ifs
              · exact div_nonneg (by linarith) hT_pos.le
              · exact div_nonneg (hw1 i).le hT_pos.le
            have hw1'_sum : ∑ i, w₁' i = 1 := by
              rw [Fin.sum_univ_castSucc]
              have hcast : ∀ i : Fin a, w₁' i.castSucc = w₁ i.castSucc / T := fun i => by
                dsimp [w₁', la]; rw [if_neg (Fin.castSucc_lt_last i).ne]
              simp_rw [hcast]
              have hlast : w₁' (Fin.last a) = (w₁ la - w₂ lb) / T := by
                dsimp [w₁', la]; rw [if_pos rfl]
              rw [hlast, ← Finset.sum_div, ← add_div]
              rw [Fin.sum_univ_castSucc] at hs1
              have : ∑ i : Fin a, w₁ i.castSucc + (w₁ la - w₂ lb) = T := by
                dsimp [la] at hs1 ⊢; linarith
              rw [this, div_self hT_pos.ne']
            have hcomb_eq : ∑ i, w₁' i • K.bary (g₁ i) =
                ∑ j : Fin (b' + 1), (w₂ j.castSucc / T) • K.bary (g₂ j.castSucc) := by
              rw [Fin.sum_univ_castSucc] at hcomb
              conv_rhs at hcomb => rw [Fin.sum_univ_castSucc]
              have hsub_eq : (w₁ la - w₂ lb) • K.bary (g₁ la) +
                  ∑ i : Fin a, w₁ i.castSucc • K.bary (g₁ i.castSucc) =
                  ∑ j : Fin (b' + 1), w₂ j.castSucc • K.bary (g₂ j.castSucc) := by
                have hlast_eq : K.bary (g₁ la) = K.bary (g₂ lb) := congrArg K.bary htop
                change ∑ i : Fin a, w₁ i.castSucc • K.bary (g₁ i.castSucc) +
                  w₁ la • K.bary (g₁ la) =
                  ∑ j : Fin (b' + 1), w₂ j.castSucc • K.bary (g₂ j.castSucc) +
                  w₂ lb • K.bary (g₂ lb) at hcomb
                rw [← hlast_eq] at hcomb
                rw [sub_smul]
                have hmove : (w₁ la • K.bary (g₁ la) - w₂ lb • K.bary (g₁ la)) +
                    ∑ i : Fin a, w₁ i.castSucc • K.bary (g₁ i.castSucc) =
                    (∑ i : Fin a, w₁ i.castSucc • K.bary (g₁ i.castSucc) +
                      w₁ la • K.bary (g₁ la)) - w₂ lb • K.bary (g₁ la) := by abel
                rw [hmove, hcomb, add_sub_cancel_right]
              have hscale := congrArg (fun v => T⁻¹ • v) hsub_eq
              simp only [smul_add, Finset.smul_sum, smul_smul] at hscale
              rw [Fin.sum_univ_castSucc]
              have hcast : ∀ i : Fin a, w₁' i.castSucc = T⁻¹ * w₁ i.castSucc := fun i => by
                dsimp [w₁', la]; rw [if_neg (Fin.castSucc_lt_last i).ne, div_eq_inv_mul]
              simp_rw [hcast]
              have hlast : w₁' (Fin.last a) = T⁻¹ * (w₁ la - w₂ lb) := by
                dsimp [w₁', la]; rw [if_pos rfl, div_eq_inv_mul]
              rw [hlast, add_comm]
              convert hscale using 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_eq_inv_mul]
            let prev₂ : Fin (b' + 2) := ⟨b', by omega⟩
            have hrhs_mem : (∑ j : Fin (b' + 1), (w₂ j.castSucc / T) • K.bary (g₂ j.castSucc)) ∈
                convexHull ℝ (Subtype.val '' g₂ prev₂) := by
              rw [K.bary_comb_mem_face_iff Finset.univ (fun j : Fin (b' + 1) => g₂ j.castSucc)
                (fun j _ => hg2ne _) (fun j => w₂ j.castSucc / T)
                (fun j _ => div_nonneg (hw2 _).le hT_pos.le)
                (by rw [← Finset.sum_div, div_self hT_pos.ne']) (hg2F prev₂)]
              intro j _ _
              exact hg2sm.monotone (by rw [Fin.le_def]; dsimp [prev₂]; omega)
            rw [← hcomb_eq] at hrhs_mem
            rw [K.bary_comb_mem_face_iff Finset.univ g₁ (fun i _ => hg1ne i) w₁'
              (fun i _ => hw1'_nn i) hw1'_sum (hg2F prev₂)] at hrhs_mem
            have hpos_la : 0 < w₁' la := by
              dsimp [w₁']; rw [if_pos rfl]; exact div_pos (by linarith) hT_pos
            have hsub_bad : g₁ la ⊆ g₂ prev₂ := hrhs_mem la (Finset.mem_univ la) hpos_la
            rw [htop] at hsub_bad
            exact (hg2sm (by rw [Fin.lt_def]; dsimp [prev₂, lb]; omega)).not_ge hsub_bad
        have hα_eq : α₁ last₁ = α₂ last₂ := by
          have h1 := hnot_gt f₁ f₂ h1F h1ne h1sm h2F h2ne h2sm α₁ α₂ hα₁ hsum₁ hα₂ hsum₂ htop_eq heq
          have h2 := hnot_gt f₂ f₁ h2F h2ne h2sm h1F h1ne h1sm α₂ α₁ hα₂ hsum₂ hα₁ hsum₁ htop_eq.symm heq.symm
          linarith
        -- Subtract the matching top term and finish by induction
        cases k₁ with
        | zero =>
          have hα1_one : α₁ last₁ = 1 := by simpa [last₁] using hsum₁
          have hα2_one : α₂ last₂ = 1 := hα_eq.symm.trans hα1_one
          cases k₂ with
          | zero =>
            ext s
            simp only [Set.mem_range]
            constructor
            · rintro ⟨i, rfl⟩
              have hi : i = last₁ := Fin.ext (by dsimp [last₁]; omega)
              exact ⟨last₂, by rw [hi, htop_eq]⟩
            · rintro ⟨i, rfl⟩
              have hi : i = last₂ := Fin.ext (by dsimp [last₂]; omega)
              exact ⟨last₁, by rw [hi, htop_eq]⟩
          | succ k₂' =>
            rw [Fin.sum_univ_castSucc] at hsum₂
            let z0 : Fin (k₂' + 1) := 0
            have hpos0 : 0 < ∑ i : Fin (k₂' + 1), α₂ i.castSucc :=
              lt_of_lt_of_le (hα₂ z0.castSucc)
                (Finset.single_le_sum (fun j _ => (hα₂ j.castSucc).le) (Finset.mem_univ z0))
            dsimp [last₂] at hα2_one
            linarith
        | succ k₁' =>
          cases k₂ with
          | zero =>
            have hα2_one : α₂ last₂ = 1 := by simpa [last₂] using hsum₂
            have hα1_one : α₁ last₁ = 1 := hα_eq.trans hα2_one
            rw [Fin.sum_univ_castSucc] at hsum₁
            let z0 : Fin (k₁' + 1) := 0
            have hpos0 : 0 < ∑ i : Fin (k₁' + 1), α₁ i.castSucc :=
              lt_of_lt_of_le (hα₁ z0.castSucc)
                (Finset.single_le_sum (fun j _ => (hα₁ j.castSucc).le) (Finset.mem_univ z0))
            dsimp [last₁] at hα1_one
            linarith
          | succ k₂' =>
            let S : ℝ := 1 - α₁ last₁
            have hS1 : ∑ i : Fin (k₁' + 1), α₁ i.castSucc = S := by
              rw [Fin.sum_univ_castSucc] at hsum₁; dsimp [S, last₁]; linarith
            have hS2 : ∑ i : Fin (k₂' + 1), α₂ i.castSucc = S := by
              rw [Fin.sum_univ_castSucc] at hsum₂; dsimp [S, last₁, last₂] at hα_eq ⊢; linarith
            have hS_pos : 0 < S := by
              rw [← hS1]
              let z0 : Fin (k₁' + 1) := 0
              exact lt_of_lt_of_le (hα₁ z0.castSucc)
                (Finset.single_le_sum (fun j _ => (hα₁ j.castSucc).le) (Finset.mem_univ z0))
            have hrest_eq : ∑ i : Fin (k₁' + 1), (α₁ i.castSucc / S) • K.bary (f₁ i.castSucc) =
                ∑ i : Fin (k₂' + 1), (α₂ i.castSucc / S) • K.bary (f₂ i.castSucc) := by
              rw [Fin.sum_univ_castSucc] at heq
              conv_rhs at heq => rw [Fin.sum_univ_castSucc]
              have hsame : α₁ (Fin.last (k₁' + 1)) • K.bary (f₁ (Fin.last (k₁' + 1))) =
                  α₂ (Fin.last (k₂' + 1)) • K.bary (f₂ (Fin.last (k₂' + 1))) := by
                change α₁ last₁ • K.bary (f₁ last₁) = α₂ last₂ • K.bary (f₂ last₂)
                rw [hα_eq, htop_eq]
              have hsub := add_right_cancel (hsame ▸ heq)
              have hsc := congrArg (fun v => S⁻¹ • v) hsub
              simp only [Finset.smul_sum, smul_smul] at hsc
              simpa only [div_eq_inv_mul] using hsc
            have hrec := ih ((k₁' + 1) + (k₂' + 1)) (by omega)
              (fun i : Fin (k₁' + 1) => f₁ i.castSucc)
              (fun i : Fin (k₂' + 1) => f₂ i.castSucc) rfl
              (fun i => h1F _) (fun i => h1ne _) (fun i j hij => h1sm hij)
              (fun i => h2F _) (fun i => h2ne _) (fun i j hij => h2sm hij)
              (fun i => α₁ i.castSucc / S) (fun i => α₂ i.castSucc / S)
              (fun i => div_pos (hα₁ _) hS_pos) (by rw [← Finset.sum_div, hS1, div_self hS_pos.ne'])
              (fun i => div_pos (hα₂ _) hS_pos) (by rw [← Finset.sum_div, hS2, div_self hS_pos.ne'])
              hrest_eq
            ext s
            simp only [Set.mem_range]
            constructor
            · rintro ⟨i, rfl⟩
              refine Fin.lastCases ?_ ?_ i
              · exact ⟨last₂, htop_eq.symm⟩
              · intro j
                have hj : f₁ j.castSucc ∈ Set.range (fun i : Fin (k₂' + 1) => f₂ i.castSucc) :=
                  hrec ▸ ⟨j, rfl⟩
                rcases hj with ⟨j', hj'⟩
                exact ⟨j'.castSucc, hj'⟩
            · rintro ⟨i, rfl⟩
              refine Fin.lastCases ?_ ?_ i
              · exact ⟨last₁, htop_eq⟩
              · intro j
                have hj : f₂ j.castSucc ∈ Set.range (fun i : Fin (k₁' + 1) => f₁ i.castSucc) :=
                  hrec.symm ▸ ⟨j, rfl⟩
                rcases hj with ⟨j', hj'⟩
                exact ⟨j'.castSucc, hj'⟩

/-- Radial scaling: if `0 ∈ interior K.P`, `x ∈ K.P`, and `0 < c < 1`, then `c • x ∈ interior K.P`. -/
lemma smul_mem_interior_of_mem {x : Fin m → ℝ} (hx : x ∈ K.P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    c • x ∈ interior K.P := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp K.zero_mem_interior)
  refine mem_interior.mpr ⟨Metric.ball (c • x) ((1 - c) * r), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos (by linarith) hr_pos)⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let u : Fin m → ℝ := (1 - c)⁻¹ • (z - c • x)
  have hu_P : u ∈ K.P := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hpos : 0 < 1 - c := by linarith
    calc (1 - c)⁻¹ * ‖z - c • x‖ < (1 - c)⁻¹ * ((1 - c) * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr hpos)
      _ = r := inv_mul_cancel_left₀ hpos.ne' r
  have hz_eq : (1 - c) • u + c • x = z := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul, sub_add_cancel]
  rw [← hz_eq]
  exact K.convex hu_P hx (by linarith) hc0 (by ring)

/-- Every ray `ℝ₊ • y` (`y ≠ 0`) meets `frontier K.P` in a unique point. -/
lemma exists_unique_ray_frontier {y : Fin m → ℝ} (hy : y ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t • y ∈ frontier K.P := by
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ K.P}
  have hT_closed : IsClosed T :=
    isClosed_Ici.inter (K.isClosed.preimage (continuous_id.smul continuous_const))
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp K.zero_mem_interior)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have ht0_mem : r / (2 * ‖y‖) ∈ T := by
    have hpos : 0 < r / (2 * ‖y‖) := div_pos hr_pos (by linarith)
    refine ⟨hpos.le, hr_sub ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
    have hcalc : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hny.ne']
    rw [hcalc]; linarith
  have hT_ne : T.Nonempty := ⟨_, ht0_mem⟩
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  have hT_bdd : BddAbove T := by
    refine ⟨max R 0 / ‖y‖, fun t ht => ?_⟩
    have hnorm : ‖t • y‖ ≤ R := by
      have := hR ht.2
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [norm_smul, Real.norm_of_nonneg ht.1] at hnorm
    have hle : t * ‖y‖ ≤ max R 0 := le_trans hnorm (le_max_left R 0)
    exact (le_div_iff₀ hny).mpr hle
  let tmax : ℝ := sSup T
  have htmax_mem : tmax ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have htmax_pos : 0 < tmax := lt_of_lt_of_le (div_pos hr_pos (by linarith)) (le_csSup hT_bdd ht0_mem)
  have htmax_fr : tmax • y ∈ frontier K.P := by
    refine ⟨subset_closure htmax_mem.2, ?_⟩
    intro hint
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let δ : ℝ := ρ / (2 * ‖y‖)
    have hδ_pos : 0 < δ := div_pos hρ_pos (by linarith)
    have hmem : (tmax + δ) • y ∈ K.P := by
      apply hρ_sub
      rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      dsimp [δ]
      have hcalc : ρ / (2 * ‖y‖) * ‖y‖ = ρ / 2 := by field_simp [hny.ne']
      rw [hcalc]; linarith
    have hle : tmax + δ ≤ tmax := le_csSup hT_bdd ⟨by linarith, hmem⟩
    linarith
  refine ⟨tmax, ⟨htmax_pos, htmax_fr⟩, ?_⟩
  rintro t ⟨ht_pos, ht_fr⟩
  have ht_P : t • y ∈ K.P := K.isClosed.closure_eq ▸ ht_fr.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt1 : t / tmax < 1 := (div_lt_one htmax_pos).mpr hlt
    have h1 : (t / tmax) • (tmax • y) ∈ interior K.P :=
      K.smul_mem_interior_of_mem htmax_mem.2 (div_nonneg ht_pos.le htmax_pos.le) hlt1
    rw [smul_smul, div_mul_cancel₀ _ htmax_pos.ne'] at h1
    exact ht_fr.2 h1
  · have hlt1 : tmax / t < 1 := (div_lt_one ht_pos).mpr hgt
    have h1 : (tmax / t) • (t • y) ∈ interior K.P :=
      K.smul_mem_interior_of_mem ht_P (div_nonneg htmax_pos.le ht_pos.le) hlt1
    rw [smul_smul, div_mul_cancel₀ _ ht_pos.ne'] at h1
    exact htmax_fr.2 h1

lemma ray_frontier_unique {x : Fin m → ℝ} {c : ℝ}
    (hx : x ∈ frontier K.P) (hc : 0 < c) (hcx : c • x ∈ frontier K.P) : c = 1 := by
  have hx_ne : x ≠ 0 := fun h => hx.2 (h ▸ K.zero_mem_interior)
  have hu := K.exists_unique_ray_frontier hx_ne
  have h1 := hu.unique ⟨hc, hcx⟩ ⟨zero_lt_one, by rwa [one_smul]⟩
  exact h1

/-- Every boundary point of `K.P` lies in a proper exposed face of `K.P`. -/
lemma minFace_ne_univ_of_frontier {x : Fin m → ℝ} (hx : x ∈ frontier K.P) :
    K.minFace x ≠ Set.univ := by
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hx.2
  have hl_P : ∀ y ∈ K.P, l y ≤ l x := by
    intro y hy
    have hseq : Filter.Tendsto (fun n : ℕ => (1 - (1 : ℝ) / (n + 2)) • y) Filter.atTop
        (nhds ((1 - (0 : ℝ)) • y)) := by
      refine Filter.Tendsto.smul ?_ tendsto_const_nhds
      exact tendsto_const_nhds.sub (Filter.Tendsto.congr
        (fun n => by change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2); push_cast; ring)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)))
    simp only [sub_zero, one_smul] at hseq
    have hl_t : Filter.Tendsto (fun n : ℕ => l ((1 - (1 : ℝ) / (n + 2)) • y)) Filter.atTop
        (nhds (l y)) := l.continuous.continuousAt.tendsto.comp hseq
    refine le_of_tendsto hl_t (Filter.Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge : 0 ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).mpr (by linarith)
      linarith
    have hlt : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn
      linarith
    exact (hl _ (K.smul_mem_interior_of_mem hy hge hlt)).le
  let F : Set (Fin m → ℝ) := {y ∈ K.P | ∀ z ∈ K.P, l z ≤ l y}
  have hF_exp : IsExposed ℝ K.P F := fun _ => ⟨l, rfl⟩
  have hxP : x ∈ K.P := K.isClosed.closure_eq ▸ hx.1
  have hxF : x ∈ F := ⟨hxP, hl_P⟩
  let t : Set K.V := Subtype.val ⁻¹' F
  have htF : K.IsFace t := ⟨F, hF_exp, rfl⟩
  have hxt : x ∈ convexHull ℝ (Subtype.val '' t) := by
    rwa [← K.exposed_eq_convexHull_verts hF_exp]
  have hsub : K.minFace x ⊆ t := K.minFace_subset htF hxt
  intro huniv
  have ht_univ : t = Set.univ := Set.eq_univ_of_subset hsub huniv
  have hFP : F = K.P := by
    rw [K.exposed_eq_convexHull_verts hF_exp]
    change convexHull ℝ (Subtype.val '' t) = K.P
    exact (K.face_convexHull_eq_P_iff htF).mpr ht_univ
  have h0F : (0 : Fin m → ℝ) ∈ F := hFP.symm ▸ K.zero_mem
  have h0lt : l 0 < l x := hl 0 K.zero_mem_interior
  linarith [h0F.2 x hxP]

/-- `K.bary s` lies in the relative interior of `convexHull ℝ (Subtype.val '' s)`: for any
`w ∈ K.faceVec s`, `K.bary s + ε • w ∈ convexHull ℝ (Subtype.val '' s)` for small `ε > 0`. -/
lemma bary_add_small_mem_face {s : Set K.V} (hne : s.Nonempty) {w : Fin m → ℝ}
    (hw : w ∈ K.faceVec s) :
    ∃ ε : ℝ, 0 < ε ∧ K.bary s + ε • w ∈ convexHull ℝ (Subtype.val '' s) := by
  let S : Finset K.V := s.toFinite.toFinset
  have hSne : S.Nonempty := by rcases hne with ⟨v, hv⟩; exact ⟨v, by simpa [S] using hv⟩
  rcases hne with ⟨p₀, hp₀⟩
  have hgen : K.faceVec s = Submodule.span ℝ ((fun v : K.V => v.val - p₀.val) '' s) := by
    apply le_antisymm
    · rw [faceVec, vectorSpan_def, Submodule.span_le]
      rintro z ⟨x, ⟨vx, hvx, rfl⟩, y, ⟨vy, hvy, rfl⟩, rfl⟩
      change vx.val - vy.val ∈ Submodule.span ℝ ((fun v : K.V => v.val - p₀.val) '' s)
      have heq : vx.val - vy.val = (vx.val - p₀.val) - (vy.val - p₀.val) := by abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨vx, hvx, rfl⟩)
        (Submodule.subset_span ⟨vy, hvy, rfl⟩)
    · rw [Submodule.span_le]
      rintro z ⟨v, hv, rfl⟩
      exact vsub_mem_vectorSpan ℝ ⟨v, hv, rfl⟩ ⟨p₀, hp₀, rfl⟩
  rw [hgen] at hw
  have hspan_fin : ((fun v : K.V => v.val - p₀.val) '' s) =
      (S.image (fun v : K.V => v.val - p₀.val) : Set (Fin m → ℝ)) := by
    ext z; simp [S]
  rw [hspan_fin, Submodule.mem_span_finset] at hw
  -- Expand as `∑ v ∈ S, c v • v.val` with `∑ v ∈ S, c v = 0`
  have hrepr : ∃ c : K.V → ℝ, (∑ v ∈ S, c v = 0) ∧ ∑ v ∈ S, c v • v.val = w := by
    rcases hw with ⟨f, hsupp, hfsum⟩
    let d : K.V → ℝ := fun v => f (v.val - p₀.val)
    -- Wait: `v ↦ v.val - p₀.val` is injective!
    have hinj : Function.Injective (fun v : K.V => v.val - p₀.val) := fun u v h =>
      Subtype.ext (sub_left_inj.mp h)
    have hfsum' : ∑ v ∈ S, d v • (v.val - p₀.val) = w := by
      rw [← hfsum]
      symm
      exact Finset.sum_image (fun x _ y _ h => hinj h)
    let c : K.V → ℝ := fun v => d v - (if v = p₀ then ∑ u ∈ S, d u else 0)
    have hp₀S : p₀ ∈ S := by simpa [S] using hp₀
    refine ⟨c, ?_, ?_⟩
    · simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', hp₀S, if_true, sub_self]
    · simp only [c, sub_smul, Finset.sum_sub_distrib]
      have hite : ∑ v ∈ S, (if v = p₀ then ∑ u ∈ S, d u else 0) • v.val =
          (∑ u ∈ S, d u) • p₀.val := by
        rw [Finset.sum_eq_single p₀]
        · simp
        · intro v _ hne; simp [hne]
        · intro h; exact absurd hp₀S h
      rw [hite, Finset.sum_smul, ← Finset.sum_sub_distrib]
      simpa only [smul_sub] using hfsum'
  rcases hrepr with ⟨c, hcsum, hcw⟩
  let M : ℝ := 1 + ∑ v ∈ S, |c v|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ v ∈ S, |c v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  let ε : ℝ := (S.card : ℝ)⁻¹ / M
  have hε_pos : 0 < ε := div_pos (inv_pos.mpr hcard_pos) hM_pos
  refine ⟨ε, hε_pos, ?_⟩
  have hcomb : K.bary s + ε • w = ∑ v ∈ S, ((S.card : ℝ)⁻¹ + ε * c v) • v.val := by
    rw [← hcw]
    dsimp [bary, S]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [add_smul, mul_smul]
  rw [hcomb]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro v hv
    have hle : |c v| ≤ M := by
      have h1 : |c v| ≤ ∑ u ∈ S, |c u| :=
        Finset.single_le_sum (f := fun u => |c u|) (fun _ _ => abs_nonneg _) hv
      linarith
    have hneg : -M ≤ c v := by linarith [neg_abs_le (c v)]
    have hεM : ε * M = (S.card : ℝ)⁻¹ := div_mul_cancel₀ _ hM_pos.ne'
    have h1 : ε * (-M) ≤ ε * c v := mul_le_mul_of_nonneg_left hneg hε_pos.le
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne', ← Finset.mul_sum, hcsum, mul_zero, add_zero]
  · intro v hv
    exact subset_convexHull ℝ _ ⟨v, by simpa [S] using hv, rfl⟩

/-- Barycentric subdivision covers every nonempty proper exposed face (by strong induction on
`faceDim`). -/
lemma face_subset_barycentric : ∀ (d : ℕ) {s : Set K.V},
    K.IsFace s → s.Nonempty → K.faceDim s = d →
    ∀ x ∈ convexHull ℝ (Subtype.val '' s),
    ∃ f : Fin (d + 1) → Set K.V,
      f ⟨d, Nat.lt_succ_self d⟩ = s ∧
      (∀ i, K.IsFace (f i)) ∧ (∀ i, (f i).Nonempty) ∧
      StrictMono f ∧ (∀ i, K.faceDim (f i) = i.val) ∧
      x ∈ convexHull ℝ (Set.range (fun i => K.bary (f i))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs hsne hsd x hx
    rcases eq_or_ne d 0 with rfl | hd0
    · rcases hsne with ⟨v, hv⟩
      have hseq : s = {v} := by
        ext w
        constructor
        · intro hw
          have hdiff : w.val - v.val ∈ K.faceVec s :=
            vsub_mem_vectorSpan ℝ ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
          have hbot : K.faceVec s = ⊥ := Submodule.finrank_eq_zero.mp hsd
          rw [hbot, Submodule.mem_bot] at hdiff
          exact Subtype.ext (sub_eq_zero.mp hdiff)
        · rintro rfl; exact hv
      subst hseq
      have hx_eq : x = v.val := by
        rw [Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
        exact hx
      have hb_eq : K.bary {v} = v.val := by
        dsimp [bary]; simp
      refine ⟨fun _ => {v}, rfl, fun _ => hs, fun _ => Set.singleton_nonempty v,
        fun i j hij => by omega, fun i => by rw [K.faceDim_singleton]; omega, ?_⟩
      rw [hx_eq, ← hb_eq]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · -- `d ≥ 1`
      let b : Fin m → ℝ := K.bary s
      by_cases hxb : x = b
      · rcases hsne with ⟨v, hv⟩
        obtain ⟨f, _, hfe, hfF, hfne, hfsm, hfd⟩ :=
          K.exists_chain_between d (K.isFace_singleton v) hs
            (Set.singleton_nonempty v) (Set.singleton_subset_iff.mpr hv)
            (by rw [K.faceDim_singleton, zero_add, hsd])
        refine ⟨f, hfe, hfF, hfne, hfsm, fun i => by rw [hfd, K.faceDim_singleton, zero_add], ?_⟩
        rw [hxb]
        exact subset_convexHull ℝ _ ⟨⟨d, Nat.lt_succ_self d⟩, by dsimp only; rw [hfe]⟩
      · -- Shoot ray from `b` through `x` to boundary of `F_s`
        let Fs := convexHull ℝ (Subtype.val '' s)
        have hFs_exp : IsExposed ℝ K.P Fs := K.face_isExposed hs
        have hFs_closed : IsClosed Fs := hFs_exp.isClosed K.isClosed
        have hFs_compact : IsCompact Fs := K.exposed_isCompact hFs_exp
        have hFs_conv : Convex ℝ Fs := K.exposed_convex hFs_exp
        let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ b + t • (x - b) ∈ Fs}
        have hT_closed : IsClosed T :=
          isClosed_Ici.inter (hFs_closed.preimage
            (continuous_const.add (continuous_id.smul continuous_const)))
        have h1_mem : (1 : ℝ) ∈ T := by
          refine ⟨zero_le_one, ?_⟩
          simpa using hx
        have hdiff_ne : x - b ≠ 0 := sub_ne_zero.mpr hxb
        have hndiff : 0 < ‖x - b‖ := norm_pos_iff.mpr hdiff_ne
        obtain ⟨R, hR⟩ := hFs_compact.isBounded.subset_closedBall b
        have hT_bdd : BddAbove T := by
          refine ⟨max R 0 / ‖x - b‖, fun t ht => ?_⟩
          have hnorm : ‖(b + t • (x - b)) - b‖ ≤ R := by
            have := hR ht.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hnorm
          exact (le_div_iff₀ hndiff).mpr (le_trans hnorm (le_max_left R 0))
        let tmax : ℝ := sSup T
        have htmax_mem : tmax ∈ T := hT_closed.csSup_mem ⟨1, h1_mem⟩ hT_bdd
        have htmax_ge1 : 1 ≤ tmax := le_csSup hT_bdd h1_mem
        let y : Fin m → ℝ := b + tmax • (x - b)
        have hy_Fs : y ∈ Fs := htmax_mem.2
        -- Prove `K.minFace y ⊂ s` via Hahn-Banach inside `K.faceVec s`
        have hmin_ssub : K.minFace y ⊂ s := by
          refine lt_of_le_of_ne (K.minFace_subset hs hy_Fs) ?_
          intro heq
          -- Pull `Fs - b` into `K.faceVec s`
          let A : Set (K.faceVec s) := {w : K.faceVec s | b + w.val ∈ Fs}
          have hA_conv : Convex ℝ A := by
            intro u hu v hv α β hα hβ hαβ
            change b + (α • u.val + β • v.val) ∈ Fs
            have : b + (α • u.val + β • v.val) = α • (b + u.val) + β • (b + v.val) := by
              have hb1 : α • b + β • b = b := by rw [← add_smul, hαβ, one_smul]
              calc b + (α • u.val + β • v.val)
                  = (α • b + β • b) + (α • u.val + β • v.val) := by rw [hb1]
                _ = α • (b + u.val) + β • (b + v.val) := by rw [smul_add, smul_add]; abel
            rw [this]
            exact hFs_conv hu hv hα hβ hαβ
          -- `0 ∈ interior A` because for every basis vector `e_i` of `K.faceVec s`, `±ε_i • e_i ∈ A`
          have h0_intA : (0 : K.faceVec s) ∈ interior A := by
            let bas := Module.Basis.ofVectorSpace ℝ (K.faceVec s)
            have : Fintype (Module.Basis.ofVectorSpaceIndex ℝ (K.faceVec s)) :=
              FiniteDimensional.fintypeBasisIndex bas
            have hstep : ∀ i, ∃ ε : ℝ, 0 < ε ∧
                (ε • bas i ∈ A) ∧ ((-ε) • bas i ∈ A) := by
              intro i
              obtain ⟨ε₁, hε1, hmem1⟩ := K.bary_add_small_mem_face hsne (bas i).2
              obtain ⟨ε₂, hε2, hmem2⟩ :=
                K.bary_add_small_mem_face hsne ((K.faceVec s).neg_mem (bas i).2)
              let ε := min ε₁ ε₂
              have hε_pos : 0 < ε := lt_min hε1 hε2
              have hb_Fs : b ∈ Fs := K.bary_mem_convexHull hsne
              refine ⟨ε, hε_pos, ?_, ?_⟩
              · change b + ε • (bas i).val ∈ Fs
                have ht : b + ε • (bas i).val =
                    (1 - ε / ε₁) • b + (ε / ε₁) • (b + ε₁ • (bas i).val) := by
                  rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hε1.ne']; abel
                rw [ht]
                exact hFs_conv hb_Fs hmem1
                  (by have := (div_le_one hε1).mpr (min_le_left ε₁ ε₂); linarith)
                  (div_nonneg hε_pos.le hε1.le) (by ring)
              · change b + (-ε) • (bas i).val ∈ Fs
                have ht : b + (-ε) • (bas i).val =
                    (1 - ε / ε₂) • b + (ε / ε₂) • (b + ε₂ • (-(bas i).val)) := by
                  rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hε2.ne',
                    smul_neg, neg_smul]; abel
                rw [ht]
                exact hFs_conv hb_Fs hmem2
                  (by have := (div_le_one hε2).mpr (min_le_right ε₁ ε₂); linarith)
                  (div_nonneg hε_pos.le hε2.le) (by ring)
            choose εf hεf_pos hεf_pos_mem hεf_neg_mem using hstep
            let e : K.faceVec s ≃L[ℝ] (Module.Basis.ofVectorSpaceIndex ℝ (K.faceVec s) → ℝ) :=
              bas.equivFun.toContinuousLinearEquiv
            let U : Set (K.faceVec s) := {w | ∑ i, |e w i| / εf i < 1}
            have hU_open : IsOpen U := by
              have hcont : Continuous (fun w : K.faceVec s => ∑ i, |e w i| / εf i) :=
                continuous_finsetSum _ fun i _ =>
                  (continuous_abs.comp ((continuous_apply i).comp e.continuous)).div_const _
              exact isOpen_lt hcont continuous_const
            have h0U : (0 : K.faceVec s) ∈ U := by change ∑ i, |e 0 i| / εf i < 1; simp
            have hU_sub : U ⊆ A := by
              intro w hw
              change ∑ i, |e w i| / εf i < 1 at hw
              let wt : Option _ → ℝ := fun o =>
                match o with
                | none => 1 - ∑ i, |e w i| / εf i
                | some i => |e w i| / εf i
              let pt : Option _ → K.faceVec s := fun o =>
                match o with
                | none => 0
                | some i => if 0 ≤ e w i then εf i • bas i else (-εf i) • bas i
              have hcomb : ∑ o, wt o • pt o = w := by
                rw [Fintype.sum_option]; dsimp [wt, pt]; rw [smul_zero, zero_add]
                have hterm : ∀ i, (|e w i| / εf i) •
                    (if 0 ≤ e w i then εf i • bas i else (-εf i) • bas i) = e w i • bas i := by
                  intro i; split_ifs with hge
                  · rw [abs_of_nonneg hge, smul_smul, div_mul_cancel₀ _ (hεf_pos i).ne']
                  · rw [abs_of_neg (lt_of_not_ge hge), smul_smul,
                      show (-e w i / εf i) * (-εf i) = e w i by field_simp [(hεf_pos i).ne']]
                simp_rw [hterm]
                simpa [e, bas] using bas.sum_repr w
              rw [← hcomb]
              refine hA_conv.sum_mem (fun o _ => ?_) (by rw [Fintype.sum_option]; dsimp [wt]; ring)
                (fun o _ => ?_)
              · cases o with
                | none => dsimp [wt]; linarith
                | some i => exact div_nonneg (abs_nonneg _) (hεf_pos i).le
              · cases o with
                | none => change b + 0 ∈ Fs; rw [add_zero]; exact K.bary_mem_convexHull hsne
                | some i => dsimp [pt]; split_ifs; exact hεf_pos_mem i; exact hεf_neg_mem i
            exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0U⟩
          -- `y - b ∈ K.faceVec s` and `y - b ∉ interior A`
          have hx_sub_b : x - b ∈ K.faceVec s :=
            vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
              (convexHull_subset_affineSpan _ hx)
              (convexHull_subset_affineSpan _ (K.bary_mem_convexHull hsne))
          have hy_sub_b : y - b ∈ K.faceVec s := by
            have : y - b = tmax • (x - b) := by dsimp [y]; abel
            rw [this]; exact (K.faceVec s).smul_mem tmax hx_sub_b
          let yv : K.faceVec s := ⟨y - b, hy_sub_b⟩
          have hyv_not_int : yv ∉ interior A := by
            intro hint
            obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
              Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
            let δ : ℝ := ρ / (2 * ‖x - b‖)
            have hδ_pos : 0 < δ := div_pos hρ_pos (by linarith)
            let w' : K.faceVec s := yv + δ • ⟨x - b, hx_sub_b⟩
            have hw'_A : w' ∈ A := by
              apply hρ_sub
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : w' - yv = δ • ⟨x - b, hx_sub_b⟩ := by dsimp [w']; abel
              rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
              change δ * ‖x - b‖ < ρ
              dsimp [δ]
              have hcalc : ρ / (2 * ‖x - b‖) * ‖x - b‖ = ρ / 2 := by field_simp [hndiff.ne']
              rw [hcalc]; linarith
            have hT_mem : tmax + δ ∈ T := by
              refine ⟨by linarith, ?_⟩
              have hval : b + (tmax + δ) • (x - b) = b + w'.val := by
                dsimp [w', yv, y]; rw [add_smul]; abel
              rw [hval]; exact hw'_A
            have := le_csSup hT_bdd hT_mem
            linarith
          -- Apply Hahn-Banach inside `K.faceVec s`
          obtain ⟨l_sub, hl_sub⟩ :=
            geometric_hahn_banach_open_point hA_conv.interior isOpen_interior hyv_not_int
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K.faceVec s)
          let l : (Fin m → ℝ) →L[ℝ] ℝ :=
            (l_sub.toLinearMap.comp (Submodule.projectionOnto _ _ hC)).toContinuousLinearMap
          have hl_on : ∀ w : K.faceVec s, l w.val = l_sub w := by
            intro w
            change l_sub (Submodule.projectionOnto (K.faceVec s) C hC w.val) = l_sub w
            rw [Submodule.projectionOnto_apply_left hC w]
          have hl_Fs : ∀ z ∈ Fs, l z ≤ l y := by
            intro z hz
            have hz_sub : z - b ∈ K.faceVec s :=
              vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
                (convexHull_subset_affineSpan _ hz)
                (convexHull_subset_affineSpan _ (K.bary_mem_convexHull hsne))
            let zv : K.faceVec s := ⟨z - b, hz_sub⟩
            have hzv_A : zv ∈ A := by change b + (z - b) ∈ Fs; simpa using hz
            have hsc_int : ∀ c : ℝ, 0 ≤ c → c < 1 → c • zv ∈ interior A := by
              intro c hc0 hc1
              obtain ⟨r, hr_pos, hr_sub⟩ :=
                Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_intA)
              refine mem_interior.mpr ⟨Metric.ball (c • zv) ((1 - c) * r), ?_,
                Metric.isOpen_ball, Metric.mem_ball_self (mul_pos (by linarith) hr_pos)⟩
              intro u hu
              rw [Metric.mem_ball, dist_eq_norm] at hu
              let q' := (1 - c)⁻¹ • (u - c • zv)
              have hq'_A : q' ∈ A := by
                apply hr_sub
                rw [Metric.mem_ball, dist_zero_right]
                dsimp [q']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
                have hpos : 0 < 1 - c := by linarith
                calc (1 - c)⁻¹ * ‖u - c • zv‖ < (1 - c)⁻¹ * ((1 - c) * r) :=
                      mul_lt_mul_of_pos_left hu (inv_pos.mpr hpos)
                  _ = r := inv_mul_cancel_left₀ hpos.ne' r
              have hu_eq : (1 - c) • q' + c • zv = u := by
                dsimp [q']; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul, sub_add_cancel]
              rw [← hu_eq]; exact hA_conv hq'_A hzv_A (by linarith) hc0 (by ring)
            have hl_le : l_sub zv ≤ l_sub yv := by
              have hseq : Filter.Tendsto (fun n : ℕ => (1 - (1 : ℝ) / (n + 2)) • zv) Filter.atTop
                  (nhds ((1 - (0 : ℝ)) • zv)) := by
                refine Filter.Tendsto.smul ?_ tendsto_const_nhds
                exact tendsto_const_nhds.sub (Filter.Tendsto.congr
                  (fun n => by change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2); push_cast; ring)
                  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)))
              simp only [sub_zero, one_smul] at hseq
              refine le_of_tendsto (l_sub.continuous.continuousAt.tendsto.comp hseq)
                (Filter.Eventually.of_forall fun n => ?_)
              have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              exact (hl_sub _ (hsc_int _
                (by have := (div_le_one hn).mpr (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2); linarith)
                (by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn; linarith))).le
            have h1 := hl_on zv; have h2 := hl_on yv
            change l (z - b) = l_sub zv at h1
            change l (y - b) = l_sub yv at h2
            rw [map_sub] at h1 h2
            linarith
          -- Build exposed face `G ⊂ Fs` containing `y` and avoiding `b`
          let G : Set (Fin m → ℝ) := {z ∈ Fs | ∀ w ∈ Fs, l w ≤ l z}
          have hG_exp_P : IsExposed ℝ K.P G := K.isExposed_trans hFs_exp (fun _ => ⟨l, rfl⟩)
          let t : Set K.V := Subtype.val ⁻¹' G
          have htF : K.IsFace t := ⟨G, hG_exp_P, rfl⟩
          have hyG : y ∈ G := ⟨hy_Fs, hl_Fs⟩
          have hyt : y ∈ convexHull ℝ (Subtype.val '' t) := by
            rwa [← K.exposed_eq_convexHull_verts hG_exp_P]
          have hsub_t : s ⊆ t := heq ▸ K.minFace_subset htF hyt
          have hbG : b ∈ G := by
            rw [K.exposed_eq_convexHull_verts hG_exp_P]
            exact (K.bary_mem_face_iff hsne htF).mpr hsub_t
          have h0lt : l_sub 0 < l_sub yv := hl_sub 0 h0_intA
          have h2 := hl_on yv
          change l (y - b) = l_sub yv at h2
          rw [map_sub] at h2
          rw [map_zero] at h0lt
          linarith [hbG.2 y hy_Fs]
        -- Apply IH to `y ∈ convexHull ℝ (Subtype.val '' (K.minFace y))`
        have hyP : y ∈ K.P := K.exposed_subset hFs_exp hy_Fs
        have hmyF : K.IsFace (K.minFace y) := K.minFace_isFace y
        have hmyne : (K.minFace y).Nonempty := K.minFace_nonempty hyP
        have hmylt : K.faceDim (K.minFace y) < d := hsd ▸ K.faceDim_strictMono hmyF hmyne hmin_ssub
        let d' := K.faceDim (K.minFace y)
        obtain ⟨f₁, hf₁e, hf₁F, hf₁ne, hf₁sm, hf₁d, hy_ch⟩ :=
          ih d' hmylt hmyF hmyne rfl y (K.mem_minFace_convexHull hyP)
        obtain ⟨f₂, hf₂0, hf₂e, hf₂F, hf₂ne, hf₂sm, hf₂d⟩ :=
          K.exists_chain_between (d - d') hmyF hs hmyne hmin_ssub.subset (by omega)
        let f : Fin (d + 1) → Set K.V := fun i =>
          if hi : i.val ≤ d' then f₁ ⟨i.val, by omega⟩
          else f₂ ⟨i.val - d', by omega⟩
        have hf_end : f ⟨d, Nat.lt_succ_self d⟩ = s := by
          dsimp [f]; rw [dif_neg (by omega)]
          convert hf₂e using 2
        have hf_F : ∀ i, K.IsFace (f i) := fun i => by
          dsimp [f]; split_ifs; exact hf₁F _; exact hf₂F _
        have hf_ne : ∀ i, (f i).Nonempty := fun i => by
          dsimp [f]; split_ifs; exact hf₁ne _; exact hf₂ne _
        have hf_sm : StrictMono f := by
          intro i j hij; dsimp [f]; split_ifs with hi hj hj
          · exact hf₁sm (Fin.mk_lt_mk.mpr hij)
          · have hle1 : f₁ ⟨i.val, by omega⟩ ⊆ K.minFace y := by
              have hle1' : f₁ ⟨i.val, by omega⟩ ⊆ f₁ ⟨d', Nat.lt_succ_self d'⟩ := by
                by_cases he : i.val = d'
                · have : (⟨i.val, by omega⟩ : Fin (d' + 1)) = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext he
                  rw [this]
                · exact (hf₁sm (Fin.mk_lt_mk.mpr (by omega))).subset
              rwa [hf₁e] at hle1'
            have hlt2' : K.minFace y ⊂ f₂ ⟨j.val - d', by omega⟩ := by
              have hlt2'' : f₂ ⟨0, Nat.zero_lt_succ _⟩ ⊂ f₂ ⟨j.val - d', by omega⟩ :=
                hf₂sm (Fin.mk_lt_mk.mpr (by omega))
              rwa [show (⟨0, Nat.zero_lt_succ (d - d')⟩ : Fin (d - d' + 1)) = 0 from rfl, hf₂0] at hlt2''
            exact lt_of_le_of_lt hle1 hlt2'
          · exact absurd hij (by intro h; have : i.val < j.val := h; omega)
          · exact hf₂sm (Fin.mk_lt_mk.mpr (by omega))
        have hf_d : ∀ i, K.faceDim (f i) = i.val := fun i => by
          dsimp [f]; split_ifs with hi
          · rw [hf₁d]
          · rw [hf₂d]; dsimp; omega
        refine ⟨f, hf_end, hf_F, hf_ne, hf_sm, hf_d, ?_⟩
        -- `x = (1 - tmax⁻¹) • b + tmax⁻¹ • y`
        have hx_comb : x = (1 - tmax⁻¹) • b + tmax⁻¹ • y := by
          dsimp [y]
          rw [smul_add, smul_smul, inv_mul_cancel₀ (by linarith), one_smul, sub_smul, one_smul]
          abel
        have hb_mem : b ∈ convexHull ℝ (Set.range (fun i => K.bary (f i))) :=
          subset_convexHull ℝ _ ⟨⟨d, Nat.lt_succ_self d⟩, by dsimp only; rw [hf_end]⟩
        have hy_mem : y ∈ convexHull ℝ (Set.range (fun i => K.bary (f i))) := by
          refine convexHull_mono ?_ hy_ch
          rintro z ⟨j, rfl⟩
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          dsimp [f]; rw [dif_pos (by omega)]
        rw [hx_comb]
        have hinv_pos : 0 < tmax⁻¹ := inv_pos.mpr (by linarith)
        have hinv_le : tmax⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htmax_ge1
        exact (convex_convexHull ℝ _) hb_mem hy_mem (by linarith) hinv_pos.le (by ring)

/-- Every boundary point of `K.P` lies in the barycentric simplex of some maximal flag. -/
lemma frontier_subset_barycentric (_hm : 2 ≤ m) {x : Fin m → ℝ} (hx : x ∈ frontier K.P) :
    ∃ σ : MaxFlag K, x ∈ convexHull ℝ (Set.range (fun i => K.bary (σ.face i))) := by
  have hxP : x ∈ K.P := K.isClosed.closure_eq ▸ hx.1
  let s := K.minFace x
  have hsF : K.IsFace s := K.minFace_isFace x
  have hsne : s.Nonempty := K.minFace_nonempty hxP
  have hsnu : s ≠ Set.univ := K.minFace_ne_univ_of_frontier hx
  have hsd_lt : K.faceDim s < m := by
    calc K.faceDim s < K.faceDim Set.univ :=
          K.faceDim_strictMono hsF hsne (lt_of_le_of_ne (Set.subset_univ _) hsnu)
      _ = m := K.faceDim_univ
  let d := K.faceDim s
  obtain ⟨f₁, hf₁e, hf₁F, hf₁ne, hf₁sm, hf₁d, hx_ch⟩ :=
    K.face_subset_barycentric d hsF hsne rfl x (K.mem_minFace_convexHull hxP)
  obtain ⟨f₂, hf₂0, _, hf₂F, hf₂ne, hf₂sm, hf₂d⟩ :=
    K.exists_chain_between (m - d) hsF K.isFace_univ hsne (Set.subset_univ _)
      (by rw [K.faceDim_univ]; omega)
  let σ : MaxFlag K :=
    { face := fun i => if hi : i.val ≤ d then f₁ ⟨i.val, by omega⟩ else f₂ ⟨i.val - d, by omega⟩
      isFace := fun i => by split_ifs; exact hf₁F _; exact hf₂F _
      nonempty := fun i => by split_ifs; exact hf₁ne _; exact hf₂ne _
      ne_univ := fun i h => by
        have hd : K.faceDim (if hi : i.val ≤ d then f₁ ⟨i.val, by omega⟩
            else f₂ ⟨i.val - d, by omega⟩) = i.val := by
          split_ifs with hi
          · rw [hf₁d]
          · rw [hf₂d]; dsimp; omega
        rw [h, K.faceDim_univ] at hd
        omega
      strictMono := fun i j hij => by
        dsimp only; split_ifs with hi hj hj
        · exact hf₁sm (Fin.mk_lt_mk.mpr hij)
        · have hle1 : f₁ ⟨i.val, by omega⟩ ⊆ s := by
            have hle1' : f₁ ⟨i.val, by omega⟩ ⊆ f₁ ⟨d, Nat.lt_succ_self d⟩ := by
              by_cases he : i.val = d
              · have : (⟨i.val, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext he
                rw [this]
              · exact (hf₁sm (Fin.mk_lt_mk.mpr (by omega))).subset
            rwa [hf₁e] at hle1'
          have hlt2' : s ⊂ f₂ ⟨j.val - d, by omega⟩ := by
            have hlt2'' : f₂ ⟨0, Nat.zero_lt_succ _⟩ ⊂ f₂ ⟨j.val - d, by omega⟩ :=
              hf₂sm (Fin.mk_lt_mk.mpr (by omega))
            rwa [show (⟨0, Nat.zero_lt_succ (m - d)⟩ : Fin (m - d + 1)) = 0 from rfl, hf₂0] at hlt2''
          exact lt_of_le_of_lt hle1 hlt2'
        · exact absurd hij (by intro h; have : i.val < j.val := h; omega)
        · exact hf₂sm (Fin.mk_lt_mk.mpr (by omega))
      dim := fun i => by
        split_ifs with hi
        · rw [hf₁d]
        · rw [hf₂d]; dsimp; omega }
  refine ⟨σ, convexHull_mono ?_ hx_ch⟩
  rintro z ⟨j, rfl⟩
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  dsimp [σ]; rw [dif_pos (by omega)]

/-- For any maximal flag `σ`, the barycenters `K.bary (σ.face i)` are linearly independent. -/
lemma linearIndependent_bary (σ : MaxFlag K) :
    LinearIndependent ℝ (fun i : Fin m => K.bary (σ.face i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => c i ≠ 0)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin m := S.max' hSne
  have hkS : k ∈ S := Finset.max'_mem S hSne
  have hck : c k ≠ 0 := (Finset.mem_filter.mp hkS).2
  have hzero_gt : ∀ i : Fin m, k < i → c i = 0 := by
    intro i hki
    by_contra hci
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    exact hki.not_ge (Finset.le_max' S i hiS)
  -- Expose `σ.face k` to show `∑ i, c i = 0`
  have hFk := K.face_isExposed (σ.isFace k)
  have hFk_ne : (convexHull ℝ (Subtype.val '' σ.face k)).Nonempty :=
    ⟨K.bary (σ.face k), K.bary_mem_convexHull (σ.nonempty k)⟩
  rcases hFk hFk_ne with ⟨l, hFkeq⟩
  have hM : l (K.bary (σ.face k)) > 0 := by
    have h0not : (0 : Fin m → ℝ) ∉ convexHull ℝ (Subtype.val '' σ.face k) :=
      (K.face_subset_frontier_and_not_zero (σ.isFace k) (σ.nonempty k) (σ.ne_univ k)).2
    have hbk := K.bary_mem_convexHull (σ.nonempty k)
    rw [hFkeq] at hbk
    have hle := hbk.2 0 K.zero_mem
    rw [map_zero] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply h0not
      rw [hFkeq]
      refine ⟨K.zero_mem, fun y hy => ?_⟩
      rw [map_zero, heq]; exact hbk.2 y hy
  have hl_eq : ∀ i : Fin m, i ≤ k → l (K.bary (σ.face i)) = l (K.bary (σ.face k)) := by
    intro i hik
    have hbi : K.bary (σ.face i) ∈ convexHull ℝ (Subtype.val '' σ.face k) :=
      (K.bary_mem_face_iff (σ.nonempty i) (σ.isFace k)).mpr (σ.strictMono.monotone hik)
    have hbk := K.bary_mem_convexHull (σ.nonempty k)
    rw [hFkeq] at hbi hbk
    exact le_antisymm (hbk.2 _ hbi.1) (hbi.2 _ hbk.1)
  have hcsum0 : ∑ i : Fin m, c i = 0 := by
    have h1 : l (∑ i : Fin m, c i • K.bary (σ.face i)) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h1
    have h2 : ∑ i : Fin m, l (c i • K.bary (σ.face i)) =
        (∑ i : Fin m, c i) * l (K.bary (σ.face k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases hik : i ≤ k
      · rw [hl_eq i hik]
      · rw [hzero_gt i (lt_of_not_ge hik), zero_mul, zero_mul]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_right hM.ne'
  by_cases hk0 : k.val = 0
  · have hall0 : ∀ i : Fin m, i ≠ k → c i = 0 := fun i hi =>
      hzero_gt i (by rw [Fin.lt_def]; have := Fin.ext_iff.not.mp hi; omega)
    rw [Finset.sum_eq_single k (fun i _ hi => hall0 i hi) (fun h => absurd (Finset.mem_univ k) h)] at hcsum0
    exact hck hcsum0
  · -- Expose `σ.face (k - 1)` to isolate `c k`
    let km : Fin m := ⟨k.val - 1, by omega⟩
    have hFkm := K.face_isExposed (σ.isFace km)
    have hFkm_ne : (convexHull ℝ (Subtype.val '' σ.face km)).Nonempty :=
      ⟨K.bary (σ.face km), K.bary_mem_convexHull (σ.nonempty km)⟩
    rcases hFkm hFkm_ne with ⟨l', hFkmeq⟩
    have hbkm := K.bary_mem_convexHull (σ.nonempty km)
    have hM' : ∀ y ∈ K.P, l' y ≤ l' (K.bary (σ.face km)) := by rw [hFkmeq] at hbkm; exact hbkm.2
    have hl'_lt : l' (K.bary (σ.face k)) < l' (K.bary (σ.face km)) := by
      have hbkP : K.bary (σ.face k) ∈ K.P :=
        K.exposed_subset hFk (K.bary_mem_convexHull (σ.nonempty k))
      have hle := hM' _ hbkP
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hmem : K.bary (σ.face k) ∈ convexHull ℝ (Subtype.val '' σ.face km) := by
          rw [hFkmeq]; refine ⟨hbkP, fun y hy => ?_⟩; rw [heq]; exact hM' y hy
        have hsub := (K.bary_mem_face_iff (σ.nonempty k) (σ.isFace km)).mp hmem
        exact (σ.strictMono (by rw [Fin.lt_def]; dsimp [km]; omega)).not_ge hsub
    have hl'_eq : ∀ i : Fin m, i < k → l' (K.bary (σ.face i)) = l' (K.bary (σ.face km)) := by
      intro i hik
      have hile : i ≤ km := by rw [Fin.le_def]; dsimp [km]; rw [Fin.lt_def] at hik; omega
      have hbi : K.bary (σ.face i) ∈ convexHull ℝ (Subtype.val '' σ.face km) :=
        (K.bary_mem_face_iff (σ.nonempty i) (σ.isFace km)).mpr (σ.strictMono.monotone hile)
      rw [hFkmeq] at hbi hbkm
      exact le_antisymm (hbkm.2 _ hbi.1) (hbi.2 _ hbkm.1)
    have h1 : l' (∑ i : Fin m, c i • K.bary (σ.face i)) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h1
    have h2 : ∑ i : Fin m, l' (c i • K.bary (σ.face i)) =
        (∑ i : Fin m, c i) * l' (K.bary (σ.face km)) +
        c k * (l' (K.bary (σ.face k)) - l' (K.bary (σ.face km))) := by
      have hsplit : ∑ i : Fin m, c i * l' (K.bary (σ.face i)) =
          ∑ i : Fin m, (c i * l' (K.bary (σ.face km)) +
            if i = k then c k * (l' (K.bary (σ.face k)) - l' (K.bary (σ.face km))) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i = k
        · subst hik; simp; ring
        · rw [if_neg hik, add_zero]
          rcases lt_or_gt_of_ne hik with hlt | hgt
          · rw [hl'_eq i hlt]
          · rw [hzero_gt i hgt, zero_mul, zero_mul]
      simp_rw [map_smul, smul_eq_mul]
      rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ k)]
    rw [h2, hcsum0, zero_mul, zero_add] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hck h
    · linarith

/-- A generic ray `ℝ₊ • y` hits `K.bary ∘ σ.face` for a UNIQUE maximal flag `σ`. -/
lemma unique_flag_hitting_generic_ray (hm : 2 ≤ m) {y : Fin m → ℝ} (hy : y ≠ 0)
    (hgen : ∀ (σ : MaxFlag K) (r : Fin m),
      y ∉ Submodule.span ℝ ((fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r})) :
    ∃! σ : MaxFlag K, HitsRay (fun i => K.bary (σ.face i)) y := by
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_fr⟩, ht₀_uniq⟩ := K.exists_unique_ray_frontier hy
  obtain ⟨σ₀, hσ₀_mem⟩ := K.frontier_subset_barycentric hm ht₀_fr
  have hmem_to_hits : ∀ (σ : MaxFlag K),
      t₀ • y ∈ convexHull ℝ (Set.range (fun i => K.bary (σ.face i))) →
      HitsRay (fun i => K.bary (σ.face i)) y := by
    intro σ hmem
    rw [_root_.convexHull_eq] at hmem
    rcases hmem with ⟨ι, u, w, z, hnn, hsum, hz, hcm⟩
    choose idx hidx using fun i (hi : i ∈ u) => hz i hi
    let α : Fin m → ℝ := fun j => ∑ i ∈ u.attach.filter (fun p => idx p.1 p.2 = j), w i.1
    have hα_nn : ∀ j, 0 ≤ α j := fun j =>
      Finset.sum_nonneg fun p _ => hnn p.1 p.2
    have hα_sum : ∑ j : Fin m, α j = 1 := by
      dsimp [α]
      rw [Finset.sum_fiberwise_of_maps_to (g := fun p : {i // i ∈ u} => idx p.1 p.2)
        (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_attach u w]
      exact hsum
    have hα_comb : ∑ j : Fin m, α j • K.bary (σ.face j) = t₀ • y := by
      have h1 : ∑ j : Fin m, α j • K.bary (σ.face j) =
          ∑ p ∈ u.attach, w p.1 • K.bary (σ.face (idx p.1 p.2)) := by
        dsimp [α]
        simp_rw [Finset.sum_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {i // i ∈ u} => idx p.1 p.2)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [h1]
      have h2 : ∑ p ∈ u.attach, w p.1 • K.bary (σ.face (idx p.1 p.2)) = ∑ i ∈ u, w i • z i := by
        have : ∑ p ∈ u.attach, w p.1 • K.bary (σ.face (idx p.1 p.2)) =
            ∑ p ∈ u.attach, w p.1 • z p.1 :=
          Finset.sum_congr rfl fun p _ => by
            have hh := hidx p.1 p.2; dsimp only at hh; rw [hh]
        rw [this, Finset.sum_attach u (fun i => w i • z i)]
      rw [h2, ← Finset.centerMass_eq_of_sum_1 u z hsum, hcm]
    exact ⟨t₀, α, ht₀_pos, hα_nn, hα_sum, hα_comb⟩
  refine ⟨σ₀, hmem_to_hits σ₀ hσ₀_mem, ?_⟩
  intro σ hσ
  rcases hmem_to_hits σ₀ hσ₀_mem with ⟨t₁, α₁, ht₁, hnn₁, hsum₁, hcomb₁⟩
  rcases hσ with ⟨t₂, α₂, ht₂, hnn₂, hsum₂, hcomb₂⟩
  have hfr₁ : t₁ • y ∈ frontier K.P := by
    rw [← hcomb₁]
    have hmem : (∑ i, α₁ i • K.bary (σ₀.face i)) ∈
        convexHull ℝ (Subtype.val '' σ₀.face ⟨m - 1, by omega⟩) := by
      rw [K.bary_comb_mem_face_iff Finset.univ σ₀.face (fun i _ => σ₀.nonempty i) α₁
        (fun i _ => hnn₁ i) hsum₁ (σ₀.isFace _)]
      intro i _ _
      exact σ₀.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
    exact (K.face_subset_frontier_and_not_zero (σ₀.isFace _) (σ₀.nonempty _) (σ₀.ne_univ _)).1 hmem
  have hfr₂ : t₂ • y ∈ frontier K.P := by
    rw [← hcomb₂]
    have hmem : (∑ i, α₂ i • K.bary (σ.face i)) ∈
        convexHull ℝ (Subtype.val '' σ.face ⟨m - 1, by omega⟩) := by
      rw [K.bary_comb_mem_face_iff Finset.univ σ.face (fun i _ => σ.nonempty i) α₂
        (fun i _ => hnn₂ i) hsum₂ (σ.isFace _)]
      intro i _ _
      exact σ.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
    exact (K.face_subset_frontier_and_not_zero (σ.isFace _) (σ.nonempty _) (σ.ne_univ _)).1 hmem
  have ht12 : t₁ = t₂ := (ht₀_uniq t₁ ⟨ht₁, hfr₁⟩).trans (ht₀_uniq t₂ ⟨ht₂, hfr₂⟩).symm
  have hpos₁ : ∀ i, 0 < α₁ i := by
    intro r
    rcases lt_or_eq_of_le (hnn₁ r) with hlt | heq
    · exact hlt
    · exfalso; apply hgen σ₀ r
      have hy_eq : y = ∑ i ∈ Finset.univ.erase r, (t₁⁻¹ * α₁ i) • K.bary (σ₀.face i) := by
        have h1 : t₁ • y = ∑ i ∈ Finset.univ.erase r, α₁ i • K.bary (σ₀.face i) := by
          rw [← hcomb₁, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← heq, zero_smul, zero_add]
        have h2 := congrArg (fun v => t₁⁻¹ • v) h1
        rw [smul_smul, inv_mul_cancel₀ ht₁.ne', one_smul, Finset.smul_sum] at h2
        simpa only [smul_smul] using h2
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩)
  have hpos₂ : ∀ i, 0 < α₂ i := by
    intro r
    rcases lt_or_eq_of_le (hnn₂ r) with hlt | heq
    · exact hlt
    · exfalso; apply hgen σ r
      have hy_eq : y = ∑ i ∈ Finset.univ.erase r, (t₂⁻¹ * α₂ i) • K.bary (σ.face i) := by
        have h1 : t₂ • y = ∑ i ∈ Finset.univ.erase r, α₂ i • K.bary (σ.face i) := by
          rw [← hcomb₂, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← heq, zero_smul, zero_add]
        have h2 := congrArg (fun v => t₂⁻¹ • v) h1
        rw [smul_smul, inv_mul_cancel₀ ht₂.ne', one_smul, Finset.smul_sum] at h2
        simpa only [smul_smul] using h2
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩)
  have hrange := K.eq_range_of_bary_chain_eq (m + m) σ.face σ₀.face rfl
    σ.isFace σ.nonempty σ.strictMono σ₀.isFace σ₀.nonempty σ₀.strictMono
    α₂ α₁ hpos₂ hsum₂ hpos₁ hsum₁ (by rw [hcomb₂, hcomb₁, ht12])
  refine MaxFlag.ext (funext fun i => ?_)
  have him : σ.face i ∈ Set.range σ₀.face := hrange ▸ ⟨i, rfl⟩
  rcases him with ⟨j, hj⟩
  have hdim_eq : j.val = i.val := by
    rw [← σ₀.dim j, hj, σ.dim i]
  have hij : j = i := Fin.ext hdim_eq
  rw [← hj, hij]

/-- Antipodal-face criterion: if the linear homotopy between `bary` and `bary ∘ c` hits `0`
on some maximal flag `σ`, then some nonempty proper face `s` satisfies `c '' s = a '' s`. -/
lemma antipodal_face_of_homotopy_zero (hm : 2 ≤ m)
    (a c : Equiv.Perm K.V) (ha : ∀ v, (a v).val = -v.val)
    (hc : ∀ s, K.IsFace s ↔ K.IsFace (c '' s))
    (σ : MaxFlag K) (t : ℝ) (ht : 0 ≤ t)
    (α : Fin m → ℝ) (hnn : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    (hzero : ∑ i, α i • (K.bary (σ.face i) + t • K.bary (c '' σ.face i)) = 0) :
    ∃ s, K.IsFace s ∧ s.Nonempty ∧ s ≠ Set.univ ∧ c '' s = a '' s := by
  let x : Fin m → ℝ := ∑ i, α i • K.bary (σ.face i)
  let z : Fin m → ℝ := ∑ i, α i • K.bary (c '' σ.face i)
  have hxz : x + t • z = 0 := by
    have : ∑ i, α i • (K.bary (σ.face i) + t • K.bary (c '' σ.face i)) = x + t • z := by
      dsimp [x, z]
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (α _) t]
    rwa [this] at hzero
  have hx_fr : x ∈ frontier K.P := by
    have hmem : x ∈ convexHull ℝ (Subtype.val '' σ.face ⟨m - 1, by omega⟩) := by
      rw [K.bary_comb_mem_face_iff Finset.univ σ.face (fun i _ => σ.nonempty i) α
        (fun i _ => hnn i) hsum (σ.isFace _)]
      intro i _ _; exact σ.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
    exact (K.face_subset_frontier_and_not_zero (σ.isFace _) (σ.nonempty _) (σ.ne_univ _)).1 hmem
  have hx_ne : x ≠ 0 := fun h => hx_fr.2 (h ▸ K.zero_mem_interior)
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hlt
    · rw [zero_smul, add_zero] at hxz; exact absurd hxz hx_ne
  let τ := K.autFlag c hc σ
  have hz_fr : z ∈ frontier K.P := by
    have hmem : z ∈ convexHull ℝ (Subtype.val '' τ.face ⟨m - 1, by omega⟩) := by
      change (∑ i, α i • K.bary (τ.face i)) ∈ convexHull ℝ (Subtype.val '' τ.face ⟨m - 1, by omega⟩)
      rw [K.bary_comb_mem_face_iff Finset.univ τ.face (fun i _ => τ.nonempty i) α
        (fun i _ => hnn i) hsum (τ.isFace _)]
      intro i _ _; exact τ.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
    exact (K.face_subset_frontier_and_not_zero (τ.isFace _) (τ.nonempty _) (τ.ne_univ _)).1 hmem
  have hnegx_fr : -x ∈ frontier K.P := by
    have hPneg : (fun u : Fin m → ℝ => -u) ⁻¹' K.P = K.P := by
      ext u; simp only [Set.mem_preimage]
      exact ⟨fun h => by simpa using K.hsym (-u) h, fun h => K.hsym u h⟩
    have hfr_eq : (Homeomorph.neg (Fin m → ℝ)) ⁻¹' frontier K.P = frontier K.P := by
      rw [(Homeomorph.neg (Fin m → ℝ)).preimage_frontier]
      exact congrArg frontier hPneg
    exact (Set.ext_iff.mp hfr_eq x).mpr hx_fr
  have hzeq : z = t⁻¹ • (-x) := by
    have h1 : t • z = -x := eq_neg_of_add_eq_zero_right hxz
    rw [← inv_smul_smul₀ ht_pos.ne' z, h1]
  have ht_inv_one : t⁻¹ = 1 :=
    K.ray_frontier_unique hnegx_fr (inv_pos.mpr ht_pos) (hzeq ▸ hz_fr)
  have hz_negx : z = -x := by rw [hzeq, ht_inv_one, one_smul]
  -- Pick the largest index `k` with `0 < α k`
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < α i)
  have hSne : S.Nonempty := by
    by_contra hemp
    have hall : ∀ i : Fin m, α i = 0 := fun i => by
      have hle : α i ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
      linarith [hnn i]
    have : ∑ i : Fin m, α i = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  let k : Fin m := S.max' hSne
  have hαk : 0 < α k := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hmax : ∀ i : Fin m, 0 < α i → i ≤ k := fun i hi =>
    Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  -- `a` is also a face-lattice automorphism since `P = -P`
  have ha_face : ∀ s, K.IsFace s ↔ K.IsFace (a '' s) := by
    have hfwd : ∀ s, K.IsFace s → K.IsFace (a '' s) := by
      rintro s ⟨F, hF, rfl⟩
      refine ⟨(fun u : Fin m → ℝ => -u) '' F, ?_, ?_⟩
      · intro hne
        have hFne : F.Nonempty := by rcases hne with ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨y, hy⟩
        rcases hF hFne with ⟨l, hFeq⟩
        refine ⟨-l, ?_⟩
        ext u
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hFeq] at hw
          refine ⟨K.hsym w hw.1, fun y hy => ?_⟩
          simp only [neg_apply, map_neg, neg_neg]
          have := hw.2 (-y) (K.hsym y hy)
          rw [map_neg] at this; linarith
        · rintro ⟨huP, humax⟩
          refine ⟨-u, ?_, neg_neg u⟩
          rw [hFeq]
          refine ⟨K.hsym u huP, fun y hy => ?_⟩
          have := humax (-y) (K.hsym y hy)
          simp only [neg_apply, map_neg, neg_neg] at this
          rw [map_neg]; linarith
      · ext v
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.val, hw, (ha w).symm⟩
        · rintro ⟨u, hu, huv⟩
          refine ⟨a.symm v, ?_, a.apply_symm_apply v⟩
          have hval : (a.symm v).val = u := by
            have h1 := ha (a.symm v)
            rw [a.apply_symm_apply] at h1
            have : -(a.symm v).val = -u := h1.symm.trans huv.symm
            exact neg_inj.mp this
          rwa [hval]
    intro s
    refine ⟨hfwd s, fun h => ?_⟩
    have h2 := hfwd (a '' s) h
    have haa : a '' (a '' s) = s := by
      ext v; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hww : a (a w) = w := Subtype.ext (by rw [ha, ha, neg_neg])
        rwa [hww]
      · intro hv
        have hww : a (a v) = v := Subtype.ext (by rw [ha, ha, neg_neg])
        exact ⟨a v, ⟨v, hv, rfl⟩, hww⟩
    rwa [haa] at h2
  let σa := K.autFlag a ha_face σ
  have hnegx_eq : -x = ∑ i, α i • K.bary (σa.face i) := by
    dsimp [x, σa, autFlag]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.bary_neg a ha, smul_neg]
  have hm_z := K.minFace_of_bary_chain τ.face τ.isFace τ.nonempty τ.strictMono
    α hnn hsum k hαk hmax
  have hm_a := K.minFace_of_bary_chain σa.face σa.isFace σa.nonempty σa.strictMono
    α hnn hsum k hαk hmax
  refine ⟨σ.face k, σ.isFace k, σ.nonempty k, σ.ne_univ k, ?_⟩
  change τ.face k = σa.face k
  rw [← hm_z, ← hm_a, ← hnegx_eq]
  change K.minFace z = K.minFace (-x)
  rw [hz_negx]

-- ============================================================================
-- Section 4: Flag-Graph Connectedness & Fixed-Point-Free Involution `autFlag`
-- ============================================================================

/-- Single-rank adjacency on `MaxFlag K`. -/
def FlagAdj (hm : 2 ≤ m) (σ τ : MaxFlag K) : Prop :=
  ∃ r : Fin m, τ = K.flipFlag hm σ r

/-- The flag graph of `K` is connected under single-rank flips. -/
lemma flagGraph_connected (hm : 2 ≤ m) (σ₀ σ₁ : MaxFlag K) :
    Relation.ReflTransGen (K.FlagAdj hm) σ₀ σ₁ := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let Comp : Set (MaxFlag K) := {σ : MaxFlag K | Relation.ReflTransGen (K.FlagAdj hm) σ₀ σ}
  -- Basis for each maximal flag
  let bas (σ : MaxFlag K) : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank (K.linearIndependent_bary σ) (by simp)
  -- `p` in open cone of `σ₀`
  let p : Fin m → ℝ := ∑ i : Fin m, (1 : ℝ) • K.bary (σ₀.face i)
  have hp_repr : ∀ i : Fin m, (bas σ₀).repr p i = 1 := by
    intro i
    dsimp [p]
    rw [map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hbas : ∀ j : Fin m, ((bas σ₀).repr (K.bary (σ₀.face j))) i = if j = i then 1 else 0 := by
      intro j
      have : K.bary (σ₀.face j) = bas σ₀ j := by simp [bas]
      rw [this, (bas σ₀).repr_self, Finsupp.single_apply]
    simp_rw [hbas]
    simp
  have hp_ne : p ≠ 0 := by
    intro h0
    have := hp_repr ⟨0, by omega⟩
    rw [h0, map_zero] at this
    simp at this
  -- Pick `q` in the open cone of `σ₁` avoiding `ℝ ∙ p` and all `(m-1)`-subspaces `span (insert p (σ \ {r, s}))`
  let q₀ : Fin m → ℝ := ∑ i : Fin m, (1 : ℝ) • K.bary (σ₁.face i)
  have hq₀_repr : ∀ i : Fin m, (bas σ₁).repr q₀ i = 1 := by
    intro i; dsimp [q₀]; rw [map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hbas : ∀ j : Fin m, ((bas σ₁).repr (K.bary (σ₁.face j))) i = if j = i then 1 else 0 := by
      intro j
      have : K.bary (σ₁.face j) = bas σ₁ j := by simp [bas]
      rw [this, (bas σ₁).repr_self, Finsupp.single_apply]
    simp_rw [hbas]; simp
  let OpenCone₁ : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∀ i : Fin m, 0 < (bas σ₁).repr x i}
  have hOC₁_open : IsOpen OpenCone₁ := by
    have hEq : OpenCone₁ = ⋂ i : Fin m, {x : Fin m → ℝ | 0 < (bas σ₁).repr x i} := by
      ext x; simp [OpenCone₁]
    rw [hEq]
    refine isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous (fun x : Fin m → ℝ => (bas σ₁).repr x i) :=
      (continuous_apply i).comp (bas σ₁).equivFun.toContinuousLinearEquiv.continuous
    exact isOpen_lt continuous_const hcont
  have hq₀_OC : q₀ ∈ OpenCone₁ := fun i => by rw [hq₀_repr i]; norm_num
  -- Build finite family of proper submodules to avoid
  let Idx := Option (MaxFlag K × Fin m × Fin m)
  let I : Finset Idx := Finset.univ.filter fun o =>
    match o with
    | none => True
    | some (_, r, s) => r ≠ s
  let U : Idx → Submodule ℝ (Fin m → ℝ) := fun o =>
    match o with
    | none => ℝ ∙ p
    | some (σ, r, s) =>
      Submodule.span ℝ (insert p ((fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r ∧ i ≠ s}))
  have hU_proper : ∀ o ∈ I, U o ≠ ⊤ := by
    intro o ho htop
    cases o with
    | none =>
      have h1 : Module.finrank ℝ (ℝ ∙ p) = 1 := finrank_span_singleton hp_ne
      change ℝ ∙ p = ⊤ at htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    | some x =>
      rcases x with ⟨σ, r, s⟩
      have hrs : r ≠ s := (Finset.mem_filter.mp ho).2
      let T : Finset (Fin m → ℝ) :=
        insert p (((Finset.univ.erase r).erase s).image (fun i => K.bary (σ.face i)))
      have hTeq : (T : Set (Fin m → ℝ)) =
          insert p ((fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r ∧ i ≠ s}) := by
        ext v; simp [T]
      have hcard_le : T.card ≤ m - 1 := by
        have h1 : T.card ≤ 1 + (((Finset.univ.erase r).erase s).image
            (fun i => K.bary (σ.face i))).card := by
          have := Finset.card_insert_le p (((Finset.univ.erase r).erase s).image
            (fun i => K.bary (σ.face i)))
          change T.card ≤ _ at this
          omega
        have h2 : (((Finset.univ.erase r).erase s).image
            (fun i => K.bary (σ.face i))).card ≤ ((Finset.univ.erase r).erase s).card :=
          Finset.card_image_le
        have hs_in : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
        have h3 : ((Finset.univ.erase r).erase s).card = m - 2 := by
          rw [Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ, Fintype.card_fin]
          omega
        omega
      have hfr : Module.finrank ℝ (U (some (σ, r, s))) ≤ m - 1 := by
        change Module.finrank ℝ (Submodule.span ℝ _) ≤ m - 1
        rw [← hTeq]
        exact le_trans (finrank_span_le_card (T : Set (Fin m → ℝ))) (by simpa using hcard_le)
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr
      omega
  obtain ⟨dir, hdir_ne, hdir_avoid⟩ := exists_nonzero_not_mem_submodules (by omega) I U hU_proper
  -- Perturb `q₀` along `dir` inside `OpenCone₁` avoiding every `U o`
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hOC₁_open.mem_nhds hq₀_OC)
  have hndir : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
  -- For each `o ∈ I`, at most one `c : ℝ` satisfies `q₀ + c • dir ∈ U o`
  have hat_most_one : ∀ o ∈ I, ∀ c₁ c₂ : ℝ,
      q₀ + c₁ • dir ∈ U o → q₀ + c₂ • dir ∈ U o → c₁ = c₂ := by
    intro o ho c₁ c₂ h1 h2
    by_contra hne
    have hdiff : (c₁ - c₂) • dir ∈ U o := by
      have : (c₁ - c₂) • dir = (q₀ + c₁ • dir) - (q₀ + c₂ • dir) := by rw [sub_smul]; abel
      rw [this]; exact (U o).sub_mem h1 h2
    have hdir_in : dir ∈ U o := by
      have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      have := (U o).smul_mem (c₁ - c₂)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at this
    exact hdir_avoid o ho hdir_in
  let step : ℕ → ℝ := fun n => (ρ / (2 * ‖dir‖)) / ((n : ℝ) + 1)
  have hstep_inj : Function.Injective step := by
    intro a b hab
    have hpos : 0 < ρ / (2 * ‖dir‖) := div_pos hρ_pos (by linarith)
    have h1 : ((a : ℝ) + 1) = ((b : ℝ) + 1) := by
      have hmul := div_eq_div_iff (by positivity : (a : ℝ) + 1 ≠ 0)
        (by positivity : (b : ℝ) + 1 ≠ 0) |>.mp hab
      nlinarith
    exact Nat.cast_injective (show (a : ℝ) = (b : ℝ) by linarith)
  have hex_n : ∃ n : ℕ, ∀ o ∈ I, q₀ + step n • dir ∉ U o := by
    by_contra hall; push Not at hall
    choose f hfI hfmem using hall
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact hstep_inj (hat_most_one (f a) (hfI a) (step a) (step b) (hfmem a) (hab ▸ hfmem b))
    have hcard := Finset.card_le_card_of_injOn f (fun a _ => hfI a)
      (fun a _ b _ h => hf_inj h) (s := Finset.range (I.card + 1)) (t := I)
    rw [Finset.card_range] at hcard
    omega
  rcases hex_n with ⟨n₀, hn₀⟩
  let q : Fin m → ℝ := q₀ + step n₀ • dir
  have hq_OC : q ∈ OpenCone₁ := by
    apply hρ_sub
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by dsimp [step]; positivity)]
    dsimp [step]
    have h1 : (ρ / (2 * ‖dir‖)) / ((n₀ : ℝ) + 1) * ‖dir‖ ≤ (ρ / (2 * ‖dir‖)) * ‖dir‖ := by
      apply mul_le_mul_of_nonneg_right _ hndir.le
      exact div_le_self (div_nonneg hρ_pos.le (by linarith)) (by linarith)
    have h2 : (ρ / (2 * ‖dir‖)) * ‖dir‖ = ρ / 2 := by field_simp [hndir.ne']
    linarith
  -- Segment `γ t = (1 - t) • p + t • q`
  let γ : ℝ → (Fin m → ℝ) := fun t => (1 - t) • p + t • q
  have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro t ht h0
    by_cases ht0 : t = 0
    · dsimp only [γ] at h0
      rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at h0
      exact hp_ne h0
    · have hq_in : q ∈ U none := by
        change q ∈ ℝ ∙ p
        rw [Submodule.mem_span_singleton]
        refine ⟨-((1 - t) / t), ?_⟩
        have htq : t • q = -((1 - t) • p) := eq_neg_of_add_eq_zero_right h0
        have := congrArg (fun v => t⁻¹ • v) htq
        rw [smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_neg, smul_smul, ← neg_smul] at this
        simpa only [div_eq_inv_mul] using this.symm
      exact hn₀ none (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩) hq_in
  -- Define closed sets `A` (flags in `Comp`) and `B` (flags outside `Comp`)
  let HitsFlag (σ : MaxFlag K) (t : ℝ) : Prop := ∀ i : Fin m, 0 ≤ (bas σ).repr (γ t) i
  have hHits_closed : ∀ σ : MaxFlag K, IsClosed {t : ℝ | HitsFlag σ t} := by
    intro σ
    have hEq : {t : ℝ | HitsFlag σ t} = ⋂ i : Fin m, {t : ℝ | 0 ≤ (bas σ).repr (γ t) i} := by
      ext t; simp [HitsFlag]
    rw [hEq]
    refine isClosed_iInter fun i => ?_
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcont : Continuous (fun t : ℝ => (bas σ).repr (γ t) i) :=
      ((continuous_apply i).comp (bas σ).equivFun.toContinuousLinearEquiv.continuous).comp hγ_cont
    exact isClosed_le continuous_const hcont
  let A : Set ℝ := ⋃ (σ : MaxFlag K) (_ : σ ∈ Comp), {t : ℝ | HitsFlag σ t}
  let B : Set ℝ := ⋃ (σ : MaxFlag K) (_ : σ ∉ Comp), {t : ℝ | HitsFlag σ t}
  have hA_closed : IsClosed A :=
    isClosed_biUnion_finset (s := Finset.univ.filter (fun σ : MaxFlag K => σ ∈ Comp))
      (fun σ _ => hHits_closed σ) |> fun h => by
        convert h using 1; ext t; simp [A]
  have hB_closed : IsClosed B :=
    isClosed_biUnion_finset (s := Finset.univ.filter (fun σ : MaxFlag K => σ ∉ Comp))
      (fun σ _ => hHits_closed σ) |> fun h => by
        convert h using 1; ext t; simp [B]
  -- Equivalence: for `t ∈ [0, 1]`, `HitsFlag σ t` iff the boundary point on ray `γ t` is in `conv(bary ∘ σ)`
  have hIcc_cover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    obtain ⟨s, ⟨hs_pos, hs_fr⟩, _⟩ := K.exists_unique_ray_frontier (hγ_ne t ht)
    obtain ⟨σ, hσ_mem⟩ := K.frontier_subset_barycentric hm hs_fr
    -- Express `s • γ t` as convex combination of `bary ∘ σ`
    rw [_root_.convexHull_eq] at hσ_mem
    rcases hσ_mem with ⟨ι, u, w, z, hnn, hsum, hz, hcm⟩
    choose idx hidx using fun i (hi : i ∈ u) => hz i hi
    let α : Fin m → ℝ := fun j => ∑ i ∈ u.attach.filter (fun p => idx p.1 p.2 = j), w i.1
    have hα_nn : ∀ j, 0 ≤ α j := fun j => Finset.sum_nonneg fun p _ => hnn p.1 p.2
    have hα_comb : ∑ j : Fin m, α j • K.bary (σ.face j) = s • γ t := by
      have h1 : ∑ j : Fin m, α j • K.bary (σ.face j) =
          ∑ p ∈ u.attach, w p.1 • z p.1 := by
        dsimp [α]; simp_rw [Finset.sum_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {i // i ∈ u} => idx p.1 p.2)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
        have hh := hidx p.1 p.2; dsimp only at hh
        rw [← (Finset.mem_filter.mp hp).2, hh]
      rw [h1, Finset.sum_attach u (fun i => w i • z i), ← Finset.centerMass_eq_of_sum_1 u z hsum, hcm]
    have hγ_eq : γ t = ∑ j : Fin m, (s⁻¹ * α j) • bas σ j := by
      have hsc := congrArg (fun v => s⁻¹ • v) hα_comb.symm
      rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, Finset.smul_sum] at hsc
      rw [hsc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; simp [bas]
    have hhit : HitsFlag σ t := by
      intro i
      rw [hγ_eq, map_sum]
      simp only [map_smul, (bas σ).repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (hα_nn i)
    by_cases hC : σ ∈ Comp
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨σ, hC, hhit⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨σ, hC, hhit⟩)
  -- `A` and `B` are disjoint on `[0, 1]`!
  have hAB_disj : Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht hA hB
    obtain ⟨σ, hσC, hσhit⟩ := Set.mem_iUnion₂.mp hA
    obtain ⟨τ, hτC, hτhit⟩ := Set.mem_iUnion₂.mp hB
    -- Normalize coordinates of `γ t` in both bases `bas σ` and `bas τ`
    let c₁ : Fin m → ℝ := fun i => (bas σ).repr (γ t) i
    let c₂ : Fin m → ℝ := fun i => (bas τ).repr (γ t) i
    have hc₁_comb : ∑ i, c₁ i • K.bary (σ.face i) = γ t := by
      simpa [c₁, bas] using (bas σ).sum_repr (γ t)
    have hc₂_comb : ∑ i, c₂ i • K.bary (τ.face i) = γ t := by
      simpa [c₂, bas] using (bas τ).sum_repr (γ t)
    have hS₁_pos : 0 < ∑ i, c₁ i := by
      by_contra hle; push Not at hle
      have h0 : ∑ i, c₁ i = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hσhit i)
      have hall0 : ∀ i, c₁ i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hσhit j)).mp h0 i (Finset.mem_univ i)
      have : γ t = 0 := by rw [← hc₁_comb]; simp [hall0]
      exact hγ_ne t ht this
    have hS₂_pos : 0 < ∑ i, c₂ i := by
      by_contra hle; push Not at hle
      have h0 : ∑ i, c₂ i = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hτhit i)
      have hall0 : ∀ i, c₂ i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hτhit j)).mp h0 i (Finset.mem_univ i)
      have : γ t = 0 := by rw [← hc₂_comb]; simp [hall0]
      exact hγ_ne t ht this
    let α₁ : Fin m → ℝ := fun i => c₁ i / ∑ j, c₁ j
    let α₂ : Fin m → ℝ := fun i => c₂ i / ∑ j, c₂ j
    have hα₁_comb : ∑ i, α₁ i • K.bary (σ.face i) = (∑ j, c₁ j)⁻¹ • γ t := by
      have := congrArg (fun v => (∑ j, c₁ j)⁻¹ • v) hc₁_comb
      rw [Finset.smul_sum] at this
      simpa only [α₁, div_eq_inv_mul, smul_smul] using this
    have hα₂_comb : ∑ i, α₂ i • K.bary (τ.face i) = (∑ j, c₂ j)⁻¹ • γ t := by
      have := congrArg (fun v => (∑ j, c₂ j)⁻¹ • v) hc₂_comb
      rw [Finset.smul_sum] at this
      simpa only [α₂, div_eq_inv_mul, smul_smul] using this
    have hfr₁ : (∑ j, c₁ j)⁻¹ • γ t ∈ frontier K.P := by
      rw [← hα₁_comb]
      have hmem : (∑ i, α₁ i • K.bary (σ.face i)) ∈
          convexHull ℝ (Subtype.val '' σ.face ⟨m - 1, by omega⟩) := by
        rw [K.bary_comb_mem_face_iff Finset.univ σ.face (fun i _ => σ.nonempty i) α₁
          (fun i _ => div_nonneg (hσhit i) hS₁_pos.le)
          (by rw [← Finset.sum_div, div_self hS₁_pos.ne']) (σ.isFace _)]
        intro i _ _; exact σ.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
      exact (K.face_subset_frontier_and_not_zero (σ.isFace _) (σ.nonempty _) (σ.ne_univ _)).1 hmem
    have hfr₂ : (∑ j, c₂ j)⁻¹ • γ t ∈ frontier K.P := by
      rw [← hα₂_comb]
      have hmem : (∑ i, α₂ i • K.bary (τ.face i)) ∈
          convexHull ℝ (Subtype.val '' τ.face ⟨m - 1, by omega⟩) := by
        rw [K.bary_comb_mem_face_iff Finset.univ τ.face (fun i _ => τ.nonempty i) α₂
          (fun i _ => div_nonneg (hτhit i) hS₂_pos.le)
          (by rw [← Finset.sum_div, div_self hS₂_pos.ne']) (τ.isFace _)]
        intro i _ _; exact τ.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
      exact (K.face_subset_frontier_and_not_zero (τ.isFace _) (τ.nonempty _) (τ.ne_univ _)).1 hmem
    have hu := K.exists_unique_ray_frontier (hγ_ne t ht)
    have hS_eq : (∑ j, c₁ j)⁻¹ = (∑ j, c₂ j)⁻¹ :=
      (hu.unique ⟨inv_pos.mpr hS₁_pos, hfr₁⟩ ⟨inv_pos.mpr hS₂_pos, hfr₂⟩)
    have hpt_eq : ∑ i, α₁ i • K.bary (σ.face i) = ∑ i, α₂ i • K.bary (τ.face i) := by
      rw [hα₁_comb, hα₂_comb, hS_eq]
    -- Restrict to strictly positive indices of `α₁` and `α₂`
    let P₁ : Finset (Fin m) := Finset.univ.filter (fun i => 0 < α₁ i)
    let P₂ : Finset (Fin m) := Finset.univ.filter (fun i => 0 < α₂ i)
    let e₁ : Fin P₁.card ≃o P₁ := P₁.orderIsoOfFin rfl
    let e₂ : Fin P₂.card ≃o P₂ := P₂.orderIsoOfFin rfl
    have hsum_P₁ : ∑ i : Fin P₁.card, α₁ (e₁ i).1 = 1 := by
      have h1 : ∑ i : Fin P₁.card, α₁ (e₁ i).1 = ∑ j ∈ P₁, α₁ j := by
        rw [← Finset.sum_attach P₁ α₁]
        exact Fintype.sum_equiv e₁.toEquiv (fun i => α₁ (e₁ i).1) (fun j => α₁ j.1) (fun _ => rfl)
      rw [h1]
      have htot : ∑ j : Fin m, α₁ j = 1 := by rw [← Finset.sum_div, div_self hS₁_pos.ne']
      rw [← htot]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hle : α₁ j ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      linarith [div_nonneg (hσhit j) hS₁_pos.le]
    have hsum_P₂ : ∑ i : Fin P₂.card, α₂ (e₂ i).1 = 1 := by
      have h1 : ∑ i : Fin P₂.card, α₂ (e₂ i).1 = ∑ j ∈ P₂, α₂ j := by
        rw [← Finset.sum_attach P₂ α₂]
        exact Fintype.sum_equiv e₂.toEquiv (fun i => α₂ (e₂ i).1) (fun j => α₂ j.1) (fun _ => rfl)
      rw [h1]
      have htot : ∑ j : Fin m, α₂ j = 1 := by rw [← Finset.sum_div, div_self hS₂_pos.ne']
      rw [← htot]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hle : α₂ j ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      linarith [div_nonneg (hτhit j) hS₂_pos.le]
    have hcomb_P : ∑ i : Fin P₁.card, α₁ (e₁ i).1 • K.bary (σ.face (e₁ i).1) =
        ∑ i : Fin P₂.card, α₂ (e₂ i).1 • K.bary (τ.face (e₂ i).1) := by
      have h1 : ∑ i : Fin P₁.card, α₁ (e₁ i).1 • K.bary (σ.face (e₁ i).1) =
          ∑ j : Fin m, α₁ j • K.bary (σ.face j) := by
        have ha : ∑ i : Fin P₁.card, α₁ (e₁ i).1 • K.bary (σ.face (e₁ i).1) =
            ∑ j ∈ P₁, α₁ j • K.bary (σ.face j) := by
          rw [← Finset.sum_attach P₁ (fun j => α₁ j • K.bary (σ.face j))]
          exact Fintype.sum_equiv e₁.toEquiv _ _ (fun _ => rfl)
        rw [ha]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        have hle : α₁ j ≤ 0 := by
          by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        have h0 : α₁ j = 0 := le_antisymm hle (div_nonneg (hσhit j) hS₁_pos.le)
        simp [h0]
      have h2 : ∑ i : Fin P₂.card, α₂ (e₂ i).1 • K.bary (τ.face (e₂ i).1) =
          ∑ j : Fin m, α₂ j • K.bary (τ.face j) := by
        have ha : ∑ i : Fin P₂.card, α₂ (e₂ i).1 • K.bary (τ.face (e₂ i).1) =
            ∑ j ∈ P₂, α₂ j • K.bary (τ.face j) := by
          rw [← Finset.sum_attach P₂ (fun j => α₂ j • K.bary (τ.face j))]
          exact Fintype.sum_equiv e₂.toEquiv _ _ (fun _ => rfl)
        rw [ha]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        have hle : α₂ j ≤ 0 := by
          by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        have h0 : α₂ j = 0 := le_antisymm hle (div_nonneg (hτhit j) hS₂_pos.le)
        simp [h0]
      rw [h1, h2, hpt_eq]
    have hrange := K.eq_range_of_bary_chain_eq (P₁.card + P₂.card)
      (fun i => σ.face (e₁ i).1) (fun i => τ.face (e₂ i).1) rfl
      (fun i => σ.isFace _) (fun i => σ.nonempty _)
      (fun i j hij => σ.strictMono (e₁.strictMono hij))
      (fun i => τ.isFace _) (fun i => τ.nonempty _)
      (fun i j hij => τ.strictMono (e₂.strictMono hij))
      (fun i => α₁ (e₁ i).1) (fun i => α₂ (e₂ i).1)
      (fun i => (Finset.mem_filter.mp (e₁ i).2).2) hsum_P₁
      (fun i => (Finset.mem_filter.mp (e₂ i).2).2) hsum_P₂
      hcomb_P
    -- Hence `σ.face i = τ.face i` for every `i ∈ P₁`!
    have hagree_P₁ : ∀ i ∈ P₁, σ.face i = τ.face i := by
      intro i hi
      let i' : Fin P₁.card := e₁.symm ⟨i, hi⟩
      have hmem : σ.face i ∈ Set.range (fun j : Fin P₂.card => τ.face (e₂ j).1) := by
        rw [← hrange]
        exact ⟨i', by simp [i']⟩
      rcases hmem with ⟨j, hj⟩
      dsimp only at hj
      have hdim_eq : (e₂ j).1.val = i.val := by rw [← τ.dim, hj, σ.dim]
      have hij : (e₂ j).1 = i := Fin.ext hdim_eq
      rw [← hj, hij]
    -- At most one index is missing from `P₁`!
    have hno_two_miss : ∀ r s : Fin m, r ≠ s → r ∉ P₁ → s ∉ P₁ → False := by
      intro r s hrs hr hs
      have hαr : α₁ r = 0 := by
        have hle : α₁ r ≤ 0 := by
          by_contra hlt; push Not at hlt; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
        exact le_antisymm hle (div_nonneg (hσhit r) hS₁_pos.le)
      have hαs : α₁ s = 0 := by
        have hle : α₁ s ≤ 0 := by
          by_contra hlt; push Not at hlt; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩)
        exact le_antisymm hle (div_nonneg (hσhit s) hS₁_pos.le)
      have hγ_span : γ t ∈ Submodule.span ℝ
          ((fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r ∧ i ≠ s}) := by
        have h1 : γ t = ∑ i ∈ (Finset.univ.erase r).erase s, c₁ i • K.bary (σ.face i) := by
          rw [← hc₁_comb]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hcr : c₁ r = 0 := by
            have := (div_eq_zero_iff.mp hαr).resolve_right hS₁_pos.ne'; exact this
          have hcs : c₁ s = 0 := by
            have := (div_eq_zero_iff.mp hαs).resolve_right hS₁_pos.ne'; exact this
          by_cases hir : i = r
          · rw [hir, hcr, zero_smul]
          · have his : i = s := by
              by_contra h; exact hi (Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩⟩)
            rw [his, hcs, zero_smul]
        rw [h1]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        have his : i ≠ s := (Finset.mem_erase.mp hi).1
        have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact Submodule.subset_span ⟨i, ⟨hir, his⟩, rfl⟩
      by_cases ht0 : t = 0
      · -- At `t = 0`, `γ 0 = p`, which has ALL `m` coordinates `= 1` in `bas σ₀`, hence `σ = σ₀`,
        -- contradicting `α₁ r = 0`!
        have hp_eq : ∑ i, α₁ i • K.bary (σ.face i) =
            ∑ i, ((m : ℝ)⁻¹) • K.bary (σ₀.face i) := by
          have hmpos : (0 : ℝ) < m := by positivity
          have hp_comb : ∑ i : Fin m, ((m : ℝ)⁻¹) • K.bary (σ₀.face i) = (m : ℝ)⁻¹ • p := by
            dsimp [p]; rw [Finset.smul_sum]; simp
          have hfr_p : (m : ℝ)⁻¹ • p ∈ frontier K.P := by
            rw [← hp_comb]
            have hmem : (∑ i : Fin m, ((m : ℝ)⁻¹) • K.bary (σ₀.face i)) ∈
                convexHull ℝ (Subtype.val '' σ₀.face ⟨m - 1, by omega⟩) := by
              rw [K.bary_comb_mem_face_iff Finset.univ σ₀.face (fun i _ => σ₀.nonempty i)
                (fun _ => (m : ℝ)⁻¹) (fun _ _ => inv_nonneg.mpr hmpos.le)
                (by simp [hmpos.ne']) (σ₀.isFace _)]
              intro i _ _; exact σ₀.strictMono.monotone (by rw [Fin.le_def]; dsimp; omega)
            exact (K.face_subset_frontier_and_not_zero (σ₀.isFace _) (σ₀.nonempty _) (σ₀.ne_univ _)).1 hmem
          have hγ0 : γ t = p := by dsimp [γ]; rw [ht0]; simp
          rw [hα₁_comb, hγ0, hp_comb]
          have hup := K.exists_unique_ray_frontier hp_ne
          have hsc_eq := hup.unique ⟨inv_pos.mpr hS₁_pos, hγ0 ▸ hfr₁⟩ ⟨inv_pos.mpr hmpos, hfr_p⟩
          rw [hsc_eq]
        -- Positive subchain of `σ` has same range as ALL of `σ₀` (size `m`), contradiction since `r ∉ P₁`!
        have hmpos : (0 : ℝ) < m := by positivity
        have hP1_range := K.eq_range_of_bary_chain_eq (P₁.card + m)
          (fun i => σ.face (e₁ i).1) σ₀.face rfl
          (fun i => σ.isFace _) (fun i => σ.nonempty _)
          (fun i j hij => σ.strictMono (e₁.strictMono hij))
          σ₀.isFace σ₀.nonempty σ₀.strictMono
          (fun i => α₁ (e₁ i).1) (fun _ => (m : ℝ)⁻¹)
          (fun i => (Finset.mem_filter.mp (e₁ i).2).2) hsum_P₁
          (fun _ => inv_pos.mpr hmpos) (by simp [hmpos.ne'])
          (by
            have h1 : ∑ i : Fin P₁.card, α₁ (e₁ i).1 • K.bary (σ.face (e₁ i).1) =
                ∑ j : Fin m, α₁ j • K.bary (σ.face j) := by
              have ha : ∑ i : Fin P₁.card, α₁ (e₁ i).1 • K.bary (σ.face (e₁ i).1) =
                  ∑ j ∈ P₁, α₁ j • K.bary (σ.face j) := by
                rw [← Finset.sum_attach P₁ (fun j => α₁ j • K.bary (σ.face j))]
                exact Fintype.sum_equiv e₁.toEquiv _ _ (fun _ => rfl)
              rw [ha]
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hle : α₁ j ≤ 0 := by
                by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
              have h0 : α₁ j = 0 := le_antisymm hle (div_nonneg (hσhit j) hS₁_pos.le)
              simp [h0]
            rw [h1, hp_eq])
        have hr_in : σ₀.face r ∈ Set.range (fun i : Fin P₁.card => σ.face (e₁ i).1) :=
          hP1_range.symm ▸ ⟨r, rfl⟩
        rcases hr_in with ⟨j, hj⟩
        dsimp only at hj
        have hdim_eq : (e₁ j).1.val = r.val := by rw [← σ.dim, hj, σ₀.dim]
        exact hr (Fin.ext hdim_eq ▸ (e₁ j).2)
      · -- At `t > 0`, `q = t⁻¹ • (γ t - (1 - t) • p) ∈ U (some (σ, r, s))`
        have hq_in : q ∈ U (some (σ, r, s)) := by
          have hγ_in : γ t ∈ U (some (σ, r, s)) :=
            Submodule.span_mono (Set.subset_insert p _) hγ_span
          have hp_in : p ∈ U (some (σ, r, s)) :=
            Submodule.subset_span (Set.mem_insert p _)
          have hsub : t • q = γ t - (1 - t) • p := by dsimp [γ]; abel
          have htq_in : t • q ∈ U (some (σ, r, s)) :=
            hsub ▸ (U (some (σ, r, s))).sub_mem hγ_in ((U (some (σ, r, s))).smul_mem (1 - t) hp_in)
          have := (U (some (σ, r, s))).smul_mem t⁻¹ htq_in
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hn₀ (some (σ, r, s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩) hq_in
    -- Therefore either `σ = τ` or `τ = K.flipFlag hm σ r`!
    by_cases hall : ∀ i : Fin m, i ∈ P₁
    · have heq : σ = τ := MaxFlag.ext (funext fun i => hagree_P₁ i (hall i))
      exact hτC (heq ▸ hσC)
    · push Not at hall
      rcases hall with ⟨r, hr⟩
      have hag_r : ∀ i : Fin m, i ≠ r → τ.face i = σ.face i := fun i hi => by
        have hiP : i ∈ P₁ := by
          by_contra hni; exact hno_two_miss i r hi hni hr
        exact (hagree_P₁ i hiP).symm
      have hne_στ : τ ≠ σ := fun h => hτC (h ▸ hσC)
      have hτ_flip : τ = K.flipFlag hm σ r := K.flipFlag_unique hm hne_στ hag_r
      exact hτC (Relation.ReflTransGen.tail hσC ⟨r, hτ_flip⟩)
  -- Apply connectedness of `[0, 1]`!
  have hconn := (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B
    hA_closed hB_closed hIcc_cover hAB_disj
  have h0A : (0 : ℝ) ∈ A := by
    refine Set.mem_iUnion₂.mpr ⟨σ₀, Relation.ReflTransGen.refl, ?_⟩
    intro i; dsimp [γ]; simp [hp_repr i]
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIcc_A : Set.Icc (0 : ℝ) 1 ⊆ A := by
    rcases hsub with hA | hB
    · exact hA
    · exfalso
      have h0B : (0 : ℝ) ∈ B := hB h0_Icc
      have : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) := ⟨h0_Icc, h0A, h0B⟩
      rw [hAB_disj] at this; exact this
  -- Since `1 ∈ A` and `γ 1 = q ∈ OpenCone₁`, we must have `σ₁ ∈ Comp`!
  by_contra hnotC
  have h1B : (1 : ℝ) ∈ B := by
    refine Set.mem_iUnion₂.mpr ⟨σ₁, hnotC, ?_⟩
    intro i; dsimp [γ]; simp [(hq_OC i).le]
  have : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) := ⟨h1_Icc, hIcc_A h1_Icc, h1B⟩
  rw [hAB_disj] at this; exact this

/-- If a combinatorial automorphism `c` fixes any maximal flag, then `c = 1`.
Hence any automorphism of order `2` acts WITHOUT fixed points on `MaxFlag K`. -/
lemma autFlag_fixedPointFree (hm : 2 ≤ m) (c : Equiv.Perm K.V)
    (hc : ∀ s, K.IsFace s ↔ K.IsFace (c '' s)) (hord : orderOf c = 2) :
    ∀ σ : MaxFlag K, K.autFlag c hc σ ≠ σ := by
  intro σ₀ hfix₀
  -- First show `c` fixes every flag reachable from `σ₀`, hence every flag!
  have hfix_all : ∀ σ : MaxFlag K, K.autFlag c hc σ = σ := by
    intro σ
    have hpath := K.flagGraph_connected hm σ₀ σ
    induction hpath with
    | refl => exact hfix₀
    | tail _ hstep ih =>
      rcases hstep with ⟨r, rfl⟩
      rename_i σ' _
      -- `autFlag c hc (flipFlag σ' r)` agrees with `σ'` at all `i ≠ r` and is `≠ σ'`!
      have hne : K.autFlag c hc (K.flipFlag hm σ' r) ≠ σ' := by
        intro heq
        have h1 : K.autFlag c hc (K.flipFlag hm σ' r) = K.autFlag c hc σ' := heq.trans ih.symm
        apply K.flipFlag_ne hm σ' r
        refine MaxFlag.ext (funext fun i => ?_)
        have hi := congrArg (fun τ : MaxFlag K => τ.face i) h1
        change c '' (K.flipFlag hm σ' r).face i = c '' σ'.face i at hi
        exact Set.image_injective.mpr c.injective hi
      have hag : ∀ i, i ≠ r → (K.autFlag c hc (K.flipFlag hm σ' r)).face i = σ'.face i := by
        intro i hi
        change c '' (K.flipFlag hm σ' r).face i = σ'.face i
        rw [K.flipFlag_agree hm σ' r i hi]
        exact congrArg (fun τ : MaxFlag K => τ.face i) ih
      exact K.flipFlag_unique hm hne hag
  -- Hence `c` fixes every vertex `v : K.V`!
  have hc1 : c = 1 := by
    refine Equiv.ext fun v => ?_
    obtain ⟨σ, hσ0⟩ := K.exists_maxFlag_with_vertex (by omega) v
    have hfix := congrArg (fun τ : MaxFlag K => τ.face ⟨0, by omega⟩) (hfix_all σ)
    change c '' σ.face ⟨0, by omega⟩ = σ.face ⟨0, by omega⟩ at hfix
    rw [hσ0, Set.image_singleton, Set.singleton_eq_singleton_iff] at hfix
    exact hfix
  rw [hc1, orderOf_one] at hord
  omega

-- ============================================================================
-- Section 5: Time-Sliced Prism Homotopy & Assembly of `OMA.solution`
-- ============================================================================

/-- Every element of `convexHull ℝ (Set.range v)` for a finite family `v : Fin k → E` is a
convex combination `∑ i, β i • v i`. -/
private lemma mem_convexHull_range_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (v : Fin k → E) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ β : Fin k → ℝ, (∀ i, 0 ≤ β i) ∧ (∑ i, β i = 1) ∧ ∑ i, β i • v i = x := by
  rw [_root_.convexHull_eq] at hx
  rcases hx with ⟨ι, u, w, z, hnn, hsum, hz, hcm⟩
  choose idx hidx using fun i (hi : i ∈ u) => hz i hi
  let β : Fin k → ℝ := fun j => ∑ p ∈ u.attach.filter (fun p => idx p.1 p.2 = j), w p.1
  refine ⟨β, fun j => Finset.sum_nonneg fun p _ => hnn p.1 p.2, ?_, ?_⟩
  · dsimp [β]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : {i // i ∈ u} => idx p.1 p.2)
      (fun _ _ => Finset.mem_univ _), Finset.sum_attach u w]
    exact hsum
  · have h1 : ∑ j : Fin k, β j • v j = ∑ p ∈ u.attach, w p.1 • z p.1 := by
      dsimp [β]; simp_rw [Finset.sum_smul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {i // i ∈ u} => idx p.1 p.2)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
      rw [← (Finset.mem_filter.mp hp).2, hidx p.1 p.2]
    rw [h1, Finset.sum_attach u (fun i => w i • z i), ← Finset.centerMass_eq_of_sum_1 u z hsum, hcm]

/-- Main theorem in full-dimensional coordinates (`m ≥ 2`): every combinatorial involution of
`K : SymPoly m` maps some nonempty proper face to its antipode. -/
lemma antipodal_orbit (hm : 2 ≤ m) (a c : Equiv.Perm K.V)
    (ha : ∀ v, (a v).val = -v.val)
    (hc : ∀ s, K.IsFace s ↔ K.IsFace (c '' s))
    (hord : orderOf c = 2) :
    ∃ s, K.IsFace s ∧ s.Nonempty ∧ s ≠ Set.univ ∧ c '' s = a '' s := by
  by_contra hno
  push Not at hno
  -- `K.V` is nonempty, hence `MaxFlag K` is nonempty
  have hVne : (K.P.extremePoints ℝ).Nonempty := by
    by_contra hemp
    have h0 : K.P.extremePoints ℝ = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    have hP0 : K.P = ∅ := by rw [K.eq_convexHull_V, h0, convexHull_empty]
    have := K.zero_mem; rw [hP0] at this; exact this
  rcases hVne with ⟨v₀, hv₀⟩
  obtain ⟨σInit, _⟩ := K.exists_maxFlag_with_vertex (by omega) ⟨v₀, hv₀⟩
  have hFlagNe : (Finset.univ : Finset (MaxFlag K)).Nonempty := ⟨σInit, Finset.mem_univ _⟩
  -- Standard simplex `Δ` is compact and nonempty
  let Δ : Set (Fin m → ℝ) := {α : Fin m → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {α : Fin m → ℝ | ∀ i, 0 ≤ α i} := by
      have hEq : {α : Fin m → ℝ | ∀ i, 0 ≤ α i} = ⋂ i : Fin m, {α : Fin m → ℝ | 0 ≤ α i} := by
        ext α; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {α : Fin m → ℝ | ∑ i, α i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_sub_ball : Δ ⊆ Metric.closedBall (0 : Fin m → ℝ) 1 := by
    intro α ⟨hnn, hsum⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hnn i), ← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hΔ_compact : IsCompact Δ :=
    (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset hΔ_closed hΔ_sub_ball
  have hΔ_ne : Δ.Nonempty := by
    have hmpos : (0 : ℝ) < m := by positivity
    exact ⟨fun _ => (m : ℝ)⁻¹, fun _ => inv_nonneg.mpr hmpos.le, by simp [hmpos.ne']⟩
  -- Homotopy `H σ t α` is bounded away from `0` by some `δ > 0`
  let H : MaxFlag K → ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun σ t α =>
    ∑ i, α i • (K.bary (σ.face i) + t • K.bary (c '' σ.face i))
  have hH_pos : ∀ (σ : MaxFlag K) (t : ℝ) (α : Fin m → ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → α ∈ Δ → 0 < ‖H σ t α‖ := by
    intro σ t α ht hα
    rw [norm_pos_iff]
    intro h0
    obtain ⟨s, hsF, hsne, hsnu, hcs⟩ :=
      K.antipodal_face_of_homotopy_zero hm a c ha hc σ t ht.1 α hα.1 hα.2 h0
    exact hno s hsF hsne hsnu hcs
  have hδ_ex : ∀ σ : MaxFlag K, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Δ, δ ≤ ‖H σ t α‖ := by
    intro σ
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Δ) := isCompact_Icc.prod hΔ_compact
    have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Δ).Nonempty := ⟨(0, hΔ_ne.some), ⟨le_rfl, zero_le_one⟩, hΔ_ne.some_mem⟩
    have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) => ‖H σ p.1 p.2‖) := by
      refine continuous_norm.comp ?_
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp continuous_snd).smul
        (continuous_const.add (continuous_fst.smul continuous_const))
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    refine ⟨‖H σ p₀.1 p₀.2‖, hH_pos σ p₀.1 p₀.2 hp₀_mem.1 hp₀_mem.2, fun t ht α hα => ?_⟩
    exact isMinOn_iff.mp hp₀_min (t, α) ⟨ht, hα⟩
  choose δf hδf_pos hδf_le using hδ_ex
  let δ : ℝ := (Finset.univ : Finset (MaxFlag K)).inf' hFlagNe δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFlagNe).mpr fun σ _ => hδf_pos σ
  have hδ_le : ∀ σ : MaxFlag K, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Δ, δ ≤ ‖H σ t α‖ :=
    fun σ t ht α hα => le_trans (Finset.inf'_le δf (Finset.mem_univ σ)) (hδf_le σ t ht α hα)
  -- Uniform norm bound `M > 0` on `K.P`
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hbary_norm : ∀ s : Set K.V, s.Nonempty → ‖K.bary s‖ ≤ M := by
    intro s hsne
    have hbP : K.bary s ∈ K.P :=
      K.eq_convexHull_V ▸ convexHull_mono (by rintro _ ⟨v, _, rfl⟩; exact v.2)
        (K.bary_mem_convexHull hsne)
    have hleR : ‖K.bary s‖ ≤ R := by
      have := hR hbP; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have : R ≤ max R 0 := le_max_left R 0
    linarith
  -- Choose time steps `N ≥ 1` with `M / N < δ / 2`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_small : M / (N : ℝ) < δ / 2 := by
    have hgt : 2 * M / δ < N := lt_of_lt_of_le hN₀ (by dsimp [N]; push_cast; linarith)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  -- Time-sliced homotopy maps `F k` and prism simplices `W k σ j`
  let F : ℕ → Set K.V → (Fin m → ℝ) := fun k s =>
    K.bary s + ((k : ℝ) / (N : ℝ)) • K.bary (c '' s)
  let W : Fin N → MaxFlag K → Fin m → Fin (m + 1) → (Fin m → ℝ) := fun k σ j u =>
    if h : u.val ≤ j.val then F k.val (σ.face ⟨u.val, by omega⟩)
    else F (k.val + 1) (σ.face ⟨u.val - 1, by omega⟩)
  -- Every prism simplex `W k σ j` avoids `0`!
  have hW_no0 : ∀ (k : Fin N) (σ : MaxFlag K) (j : Fin m),
      (0 : Fin m → ℝ) ∉ convexHull ℝ (Set.range (W k σ j)) := by
    intro k σ j h0
    obtain ⟨β, hβnn, hβsum, hβcomb⟩ := mem_convexHull_range_fin (W k σ j) h0
    let α : Fin m → ℝ := fun i =>
      (if i.val ≤ j.val then β ⟨i.val, by omega⟩ else 0) +
      (if j.val ≤ i.val then β ⟨i.val + 1, by omega⟩ else 0)
    have hα_mem : α ∈ Δ := by
      refine ⟨fun i => add_nonneg (by split_ifs; exact hβnn _; exact le_rfl)
        (by split_ifs; exact hβnn _; exact le_rfl), ?_⟩
      -- Sum `α i` equals `∑ u, β u = 1`
      have hsplit : ∑ i : Fin m, α i = ∑ u : Fin (m + 1), β u := by
        dsimp [α]
        rw [Finset.sum_add_distrib]
        have hL : ∑ i : Fin m, (if i.val ≤ j.val then β ⟨i.val, by omega⟩ else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => u.val ≤ j.val), β u := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          · intro u hu
            have hle := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        have hR' : ∑ i : Fin m, (if j.val ≤ i.val then β ⟨i.val + 1, by omega⟩ else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val), β u := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            have hge := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro u hu
            have hgt := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro _ _; rfl
        rw [hL, hR', Finset.sum_filter_add_sum_filter_not]
      rw [hsplit, hβsum]
    -- Compute difference `∑ u, β u • W k σ j u - H σ (k / N) α`
    let t_k : ℝ := (k.val : ℝ) / (N : ℝ)
    have ht_k : t_k ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr ?_⟩
      exact_mod_cast k.isLt.le
    have hdiff_eq : (∑ u : Fin (m + 1), β u • W k σ j u) - H σ t_k α =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
          (β u / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩) := by
      have hH_split : H σ t_k α =
          (∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => u.val ≤ j.val),
            β u • F k.val (σ.face ⟨min u.val (m - 1), by omega⟩)) +
          (∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
            β u • F k.val (σ.face ⟨u.val - 1, by omega⟩)) := by
        dsimp [H, α, F, t_k]
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · simp_rw [ite_smul, zero_smul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          · intro u hu
            have hle := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
          · intro i _
            have hi : (⟨min i.val (m - 1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            simp only [hi]
        · simp_rw [ite_smul, zero_smul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            have hge := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro u hu
            have hgt := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro i _; dsimp only; rfl
      have hW_split : ∑ u : Fin (m + 1), β u • W k σ j u =
          (∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => u.val ≤ j.val),
            β u • F k.val (σ.face ⟨min u.val (m - 1), by omega⟩)) +
          (∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
            β u • F (k.val + 1) (σ.face ⟨u.val - 1, by omega⟩)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (m + 1) => u.val ≤ j.val)]
        congr 1
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hle := (Finset.mem_filter.mp hu).2
          dsimp [W]; rw [dif_pos hle]
          congr 3; exact Fin.ext (by dsimp; omega)
        · refine Finset.sum_congr rfl fun u hu => ?_
          dsimp [W]; rw [dif_neg (Finset.mem_filter.mp hu).2]
      rw [hW_split, hH_split, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [F]
      rw [← smul_sub]
      have hFdiff : (K.bary (σ.face ⟨u.val - 1, by omega⟩) +
            (((k.val + 1 : ℕ) : ℝ) / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩)) -
          (K.bary (σ.face ⟨u.val - 1, by omega⟩) +
            ((k.val : ℝ) / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩)) =
          ((1 : ℝ) / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; push_cast; ring
      rw [hFdiff, smul_smul]
      congr 1; ring
    -- Bound norm of difference by `M / N < δ / 2`, contradicting `‖H σ t_k α‖ ≥ δ`
    have hnorm_diff : ‖(∑ u : Fin (m + 1), β u • W k σ j u) - H σ t_k α‖ ≤ M / (N : ℝ) := by
      rw [hdiff_eq]
      calc ‖∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
              (β u / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩)‖
          ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
              ‖(β u / (N : ℝ)) • K.bary (c '' σ.face ⟨u.val - 1, by omega⟩)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => ¬ u.val ≤ j.val),
              (β u / (N : ℝ)) * M := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hβnn u) hN_pos.le)]
            exact mul_le_mul_of_nonneg_left
              (hbary_norm _ ((σ.nonempty _).image c)) (div_nonneg (hβnn u) hN_pos.le)
        _ ≤ ∑ u : Fin (m + 1), (β u / (N : ℝ)) * M :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun u _ _ => mul_nonneg (div_nonneg (hβnn u) hN_pos.le) hM_pos.le
        _ = (∑ u : Fin (m + 1), β u) * (M / (N : ℝ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = M / (N : ℝ) := by rw [hβsum, one_mul]
    rw [hβcomb, zero_sub, norm_neg] at hnorm_diff
    have hge := hδ_le σ t_k ht_k α hα_mem
    linarith
  -- Pick ONE generic `y ≠ 0` avoiding all `(m - 1)`-element spans of `bary ∘ σ` and `W k σ j`
  let Idx := (MaxFlag K × Fin m) ⊕ (Fin N × MaxFlag K × Fin m × Fin (m + 1) × Fin (m + 1))
  let I : Finset Idx := Finset.univ.filter fun x =>
    match x with
    | Sum.inl _ => True
    | Sum.inr (_, _, _, r, s) => r ≠ s
  let U : Idx → Submodule ℝ (Fin m → ℝ) := fun x =>
    match x with
    | Sum.inl (σ, r) => Submodule.span ℝ ((fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r})
    | Sum.inr (k, σ, j, r, s) =>
      Submodule.span ℝ ((fun u => W k σ j u) '' {u : Fin (m + 1) | u ≠ r ∧ u ≠ s})
  have hU_proper : ∀ x ∈ I, U x ≠ ⊤ := by
    intro x hx htop
    cases x with
    | inl p =>
      rcases p with ⟨σ, r⟩
      let T : Finset (Fin m → ℝ) := (Finset.univ.erase r).image (fun i => K.bary (σ.face i))
      have hTeq : (T : Set (Fin m → ℝ)) = (fun i => K.bary (σ.face i)) '' {i : Fin m | i ≠ r} := by
        ext v; simp [T]
      have hcard : T.card ≤ m - 1 := by
        calc T.card ≤ (Finset.univ.erase r).card := Finset.card_image_le
          _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      have hfr : Module.finrank ℝ (U (Sum.inl (σ, r))) ≤ m - 1 := by
        change Module.finrank ℝ (Submodule.span ℝ _) ≤ m - 1
        rw [← hTeq]
        exact le_trans (finrank_span_le_card (T : Set (Fin m → ℝ))) (by simpa using hcard)
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr
      omega
    | inr p =>
      rcases p with ⟨k, σ, j, r, s⟩
      have hrs : r ≠ s := (Finset.mem_filter.mp hx).2
      let T : Finset (Fin m → ℝ) := ((Finset.univ.erase r).erase s).image (fun u => W k σ j u)
      have hTeq : (T : Set (Fin m → ℝ)) =
          (fun u => W k σ j u) '' {u : Fin (m + 1) | u ≠ r ∧ u ≠ s} := by
        ext v; simp [T]
      have hs_in : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
      have hcard : T.card ≤ m - 1 := by
        calc T.card ≤ ((Finset.univ.erase r).erase s).card := Finset.card_image_le
          _ = m - 1 := by
            rw [Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ r),
              Finset.card_univ, Fintype.card_fin]
            omega
      have hfr : Module.finrank ℝ (U (Sum.inr (k, σ, j, r, s))) ≤ m - 1 := by
        change Module.finrank ℝ (Submodule.span ℝ _) ≤ m - 1
        rw [← hTeq]
        exact le_trans (finrank_span_le_card (T : Set (Fin m → ℝ))) (by simpa using hcard)
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr
      omega
  obtain ⟨y, hy_ne, hy_avoid⟩ := exists_nonzero_not_mem_submodules (by omega) I U hU_proper
  -- By induction on `k ≤ N`, parity of `{σ | HitsRay (F k ∘ σ.face) y}` is invariant!
  have hparity_inv : ∀ k : ℕ, k ≤ N →
      (Even (Finset.univ.filter (fun σ : MaxFlag K => HitsRay (F 0 ∘ σ.face) y)).card ↔
       Even (Finset.univ.filter (fun σ : MaxFlag K => HitsRay (F k ∘ σ.face) y)).card) := by
    intro k hk
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      have hk_lt : k < N := by omega
      have hstep := prism_slice_parity hm (Flag := MaxFlag K) (Face := Set K.V)
        MaxFlag.face (K.flipFlag hm) (K.flipFlag_inv hm) (K.flipFlag_ne hm)
        (K.flipFlag_agree hm) (F k) (F (k + 1)) y hy_ne (W ⟨k, hk_lt⟩)
        (fun σ j u => rfl) (fun σ j => hW_no0 ⟨k, hk_lt⟩ σ j)
        (fun σ j r s hrs => hy_avoid (Sum.inr (⟨k, hk_lt⟩, σ, j, r, s))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩))
      exact (ih (by omega)).trans hstep
  -- At `k = 0`, `F 0 = K.bary`, so card = `1` (ODD)!
  have hcard0 : (Finset.univ.filter (fun σ : MaxFlag K => HitsRay (F 0 ∘ σ.face) y)).card = 1 := by
    have hF0 : ∀ σ : MaxFlag K, F 0 ∘ σ.face = fun i => K.bary (σ.face i) := by
      intro σ; funext i; simp [F]
    obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := K.unique_flag_hitting_generic_ray hm hy_ne
      (fun σ r => hy_avoid (Sum.inl (σ, r)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩))
    have hfilt : Finset.univ.filter (fun σ : MaxFlag K => HitsRay (F 0 ∘ σ.face) y) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hF0]
      exact ⟨fun h => hσ₀_uniq σ h, fun h => h ▸ hσ₀⟩
    rw [hfilt, Finset.card_singleton]
  -- At `k = N`, `F N (c '' s) = F N s` (since `c^2 = 1`), so `autFlag c hc` is a fpf involution!
  have hcc : ∀ v : K.V, c (c v) = v := by
    have hc2 : c ^ 2 = 1 := hord ▸ pow_orderOf_eq_one c
    intro v
    have := congrArg (fun p : Equiv.Perm K.V => p v) hc2
    simpa [sq] using this
  have hFN_inv : ∀ s : Set K.V, F N (c '' s) = F N s := by
    intro s
    have hccs : c '' (c '' s) = s := by
      ext v; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hcc], fun hv => ⟨c v, ⟨v, hv, rfl⟩, hcc v⟩⟩
    dsimp [F]
    rw [div_self hN_pos.ne', one_smul, one_smul, hccs, add_comm]
  have hevenN : Even (Finset.univ.filter (fun σ : MaxFlag K => HitsRay (F N ∘ σ.face) y)).card := by
    apply even_card_of_involution _ (K.autFlag c hc)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : F N ∘ (K.autFlag c hc σ).face = F N ∘ σ.face := by
        funext i; exact hFN_inv (σ.face i)
      rw [heq]; exact hσ.2
    · intro σ _
      refine MaxFlag.ext (funext fun i => ?_)
      change c '' (c '' σ.face i) = σ.face i
      ext v; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hcc], fun hv => ⟨c v, ⟨v, hv, rfl⟩, hcc v⟩⟩
    · intro σ _
      exact K.autFlag_fixedPointFree hm c hc hord σ
  have heven1 : Even 1 := by
    rw [← hcard0]
    exact (hparity_inv N le_rfl).mpr hevenN
  exact Nat.not_even_one heven1

end SymPoly

/-- Base case `m = 1` in `Space d`: a 1-dimensional origin-symmetric polytope has exact two
extreme points `{v, -v}`, forcing `c = a` and giving the singleton face `{v}`. -/
private lemma antipodal_orbit_dim1 {d : ℕ} (P : Set (OMA.S_mo_223642.Space d))
    (hS : ∃ S : Finset (OMA.S_mo_223642.Space d), S.Nonempty ∧ P = convexHull ℝ (S : Set _))
    (hsym : ∀ x ∈ P, -x ∈ P)
    (hdim1 : Module.finrank ℝ (Submodule.span ℝ P) = 1)
    (a c : Equiv.Perm (P.extremePoints ℝ))
    (ha : ∀ v, (a v).val = -v.val)
    (hord : orderOf c = 2) :
    ∃ s, OMA.S_mo_223642.IsFaceVertexSet P s ∧ s.Nonempty ∧ s ≠ Set.univ ∧ c '' s = a '' s := by
  let L := Submodule.span ℝ P
  have hL_ne_bot : L ≠ ⊥ := fun h => by
    change Module.finrank ℝ L = 1 at hdim1
    rw [h, finrank_bot] at hdim1; omega
  obtain ⟨u, huL, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne_bot
  let l : OMA.S_mo_223642.Space d →L[ℝ] ℝ := innerSL ℝ u
  have hlu : 0 < l u := by
    change 0 < @inner ℝ _ _ u u
    exact real_inner_self_pos.mpr hune
  have hL_eq : L = ℝ ∙ u := by
    have hle : ℝ ∙ u ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hune, hdim1])).symm
  have hl_inj : ∀ x ∈ L, ∀ y ∈ L, l x = l y → x = y := by
    intro x hx y hy heq
    have hdiff : x - y ∈ L := L.sub_mem hx hy
    rw [hL_eq, Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨t, ht⟩
    have h0 : t * l u = 0 := by
      have : l (t • u) = 0 := by rw [ht, map_sub, heq, sub_self]
      rwa [map_smul, smul_eq_mul] at this
    have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right hlu.ne'
    rw [ht0, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm
  have hV_fin : (P.extremePoints ℝ).Finite := by
    rcases hS with ⟨S, _, hP⟩
    exact S.finite_toSet.subset (hP ▸ extremePoints_convexHull_subset)
  have : Fintype (P.extremePoints ℝ) := hV_fin.fintype
  have hP_compact : IsCompact P := by
    rcases hS with ⟨S, _, hP⟩; rw [hP]; exact S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := by
    rcases hS with ⟨S, _, hP⟩; rw [hP]; exact convex_convexHull ℝ _
  have hP_eq_V : P = convexHull ℝ (P.extremePoints ℝ) := by
    have hcl := closure_convexHull_extremePoints hP_compact hP_conv
    rw [(hV_fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hcl
    exact hcl.symm
  have hV_ne : (Finset.univ : Finset (P.extremePoints ℝ)).Nonempty := by
    by_contra hemp
    have h0 : P.extremePoints ℝ = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx; exact hemp ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    have hP0 : P = ∅ := by rw [hP_eq_V, h0, convexHull_empty]
    rcases hS with ⟨S, ⟨x, hx⟩, hP⟩
    have : x ∈ P := hP ▸ subset_convexHull ℝ _ hx
    rw [hP0] at this; exact this
  obtain ⟨vMax, _, hvMax⟩ := Finset.exists_mem_eq_sup' hV_ne (fun v : P.extremePoints ℝ => l v.val)
  have hl_le : ∀ v : P.extremePoints ℝ, l v.val ≤ l vMax.val := fun v =>
    hvMax ▸ Finset.le_sup' (f := fun x : P.extremePoints ℝ => l x.val) (Finset.mem_univ v)
  have hl_P : ∀ y ∈ P, l y ≤ l vMax.val := by
    intro y hy
    rw [hP_eq_V] at hy
    exact linear_le_on_convexHull l.toLinearMap (fun z hz => hl_le ⟨z, hz⟩) y hy
  have hvMax_ne_a : vMax ≠ a vMax := by
    intro heq
    have h0 : l vMax.val = 0 := by
      have := congrArg (fun v : P.extremePoints ℝ => l v.val) heq
      rw [ha, map_neg] at this; linarith
    have hall0 : ∀ y ∈ P, l y = 0 := fun y hy => by
      have h1 := hl_P y hy
      have h2 := hl_P (-y) (hsym y hy)
      rw [map_neg] at h2; linarith
    have hP0 : ∀ y ∈ P, y = 0 := fun y hy =>
      hl_inj y (Submodule.subset_span hy) 0 L.zero_mem (by rw [hall0 y hy, map_zero])
    have hLbot : L = ⊥ := Submodule.span_eq_bot.mpr hP0
    exact hL_ne_bot hLbot
  -- Every vertex `w` is either `vMax` or `a vMax`!
  have hV_two : ∀ w : P.extremePoints ℝ, w = vMax ∨ w = a vMax := by
    intro w
    by_contra hneither
    push Not at hneither
    have h1 : l w.val ≤ l vMax.val := hl_le w
    have h2 : -l vMax.val ≤ l w.val := by
      have := hl_le (a w); rw [ha, map_neg] at this; linarith
    have hlt1 : l w.val < l vMax.val := lt_of_le_of_ne h1 fun heq =>
      hneither.1 (Subtype.ext (hl_inj _ (Submodule.subset_span (extremePoints_subset w.2))
        _ (Submodule.subset_span (extremePoints_subset vMax.2)) heq))
    have hlt2 : -l vMax.val < l w.val := lt_of_le_of_ne h2 fun heq =>
      hneither.2 (Subtype.ext (hl_inj _ (Submodule.subset_span (extremePoints_subset w.2))
        _ (Submodule.subset_span (extremePoints_subset (a vMax).2)) (by rw [ha, map_neg, ← heq])))
    have hpos : 0 < l vMax.val := by linarith
    let t : ℝ := (l w.val + l vMax.val) / (2 * l vMax.val)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hw_eq : (1 - t) • (a vMax).val + t • vMax.val = w.val := by
      apply hl_inj _ (L.add_mem (L.smul_mem _ (Submodule.subset_span (extremePoints_subset (a vMax).2)))
        (L.smul_mem _ (Submodule.subset_span (extremePoints_subset vMax.2))))
        _ (Submodule.subset_span (extremePoints_subset w.2))
      rw [map_add, map_smul, map_smul, ha, map_neg, smul_eq_mul, smul_eq_mul]
      dsimp [t]; field_simp [hpos.ne']; ring
    have hseg : w.val ∈ openSegment ℝ (a vMax).val vMax.val :=
      ⟨1 - t, t, by linarith, ht0, by ring, hw_eq⟩
    exact hneither.2 (Subtype.ext (w.2.2 (extremePoints_subset (a vMax).2)
      (extremePoints_subset vMax.2) hseg).symm)
  -- Since `orderOf c = 2`, `c ≠ 1`, so `c = a` on `{vMax, a vMax}`!
  have hc_ne_1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have haa : a (a vMax) = vMax := Subtype.ext (by rw [ha, ha, neg_neg])
  have hc_eq_a : c = a := by
    have hcv : c vMax = a vMax := by
      rcases hV_two (c vMax) with hfix | hswap
      · exfalso; apply hc_ne_1
        refine Equiv.ext fun w => ?_
        rcases hV_two w with rfl | rfl
        · exact hfix
        · rcases hV_two (c (a vMax)) with h1 | h2
          · exfalso; exact hvMax_ne_a (c.injective (hfix.trans h1.symm))
          · exact h2
      · exact hswap
    refine Equiv.ext fun w => ?_
    rcases hV_two w with rfl | rfl
    · exact hcv
    · rcases hV_two (c (a vMax)) with h1 | h2
      · exact h1.trans haa.symm
      · exfalso; exact hvMax_ne_a (c.injective (hcv.trans h2.symm))
  -- `{vMax}` is a nonempty proper exposed face with `c '' {vMax} = a '' {vMax}`!
  refine ⟨{vMax}, ?_, Set.singleton_nonempty vMax, ?_, by rw [hc_eq_a]⟩
  · refine ⟨{vMax.val}, fun _ => ⟨l, ?_⟩, by ext w; simp [Subtype.ext_iff]⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨extremePoints_subset vMax.2, hl_P⟩
    · rintro ⟨hxP, hxmax⟩
      have hlx : l x = l vMax.val :=
        le_antisymm (hl_P x hxP) (hxmax vMax.val (extremePoints_subset vMax.2))
      exact hl_inj x (Submodule.subset_span hxP) vMax.val
        (Submodule.subset_span (extremePoints_subset vMax.2)) hlx
  · intro huniv
    have : a vMax ∈ ({vMax} : Set (P.extremePoints ℝ)) := huniv.symm ▸ Set.mem_univ _
    exact hvMax_ne_a this.symm

end MO223642H1

theorem OMA.solution : OMA.R_mo_223642_R1.H1 := by
  intro d P hS hsym a c ha hc hord
  let L := Submodule.span ℝ P
  let m := Module.finrank ℝ L
  by_cases hm0 : m = 0
  · exfalso
    have hLbot : L = ⊥ := Submodule.finrank_eq_zero.mp hm0
    have hP0 : ∀ x ∈ P, x = 0 := fun x hx =>
      (Submodule.mem_bot ℝ).mp (hLbot ▸ Submodule.subset_span hx)
    have hc1 : c = 1 := Equiv.ext fun v => Subtype.ext
      ((hP0 v.val (extremePoints_subset v.2)).trans (hP0 (c v).val (extremePoints_subset (c v).2)).symm).symm
    rw [hc1, orderOf_one] at hord
    omega
  by_cases hm1 : m = 1
  · exact MO223642H1.antipodal_orbit_dim1 P hS hsym hm1 a c ha hord
  have hm2 : 2 ≤ m := by omega
  -- Transport `P ⊆ L` linearly to `Fin m → ℝ`
  let basL : Module.Basis (Fin m) ℝ L := Module.finBasisOfFinrankEq ℝ L rfl
  let eL : L ≃ₗ[ℝ] (Fin m → ℝ) := basL.equivFun
  let eLC : L ≃L[ℝ] (Fin m → ℝ) := eL.toContinuousLinearEquiv
  obtain ⟨CompL, hCompL⟩ := Submodule.exists_isCompl L
  let projL : OMA.S_mo_223642.Space d →L[ℝ] L :=
    (Submodule.projectionOnto L CompL hCompL).toContinuousLinearMap
  let toL (x : OMA.S_mo_223642.Space d) (hx : x ∈ P) : L := ⟨x, Submodule.subset_span hx⟩
  let P' : Set (Fin m → ℝ) := eL '' (Subtype.val ⁻¹' P : Set L)
  have hmemP' : ∀ y : Fin m → ℝ, y ∈ P' ↔ (eL.symm y).val ∈ P := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨eL.symm y, h, eL.apply_symm_apply y⟩
  have hS' : ∃ S' : Finset (Fin m → ℝ), S'.Nonempty ∧ P' = convexHull ℝ (S' : Set (Fin m → ℝ)) := by
    rcases hS with ⟨S, hSne, hP⟩
    let S' : Finset (Fin m → ℝ) := S.image (fun x => eL (projL x))
    refine ⟨S', hSne.image _, ?_⟩
    have himg_eq : (eL.toLinearMap.comp projL.toLinearMap) '' (S : Set _) = (S' : Set _) := by
      ext y; simp [S']
    have hP_img : (eL.toLinearMap.comp projL.toLinearMap) '' P = P' := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hpr : projL x = ⟨x, Submodule.subset_span hx⟩ :=
          Submodule.projectionOnto_apply_left hCompL ⟨x, Submodule.subset_span hx⟩
        exact ⟨⟨x, Submodule.subset_span hx⟩, hx, by simp [hpr]⟩
      · rintro ⟨x, hx, rfl⟩
        have hpr : projL x.val = x := Submodule.projectionOnto_apply_left hCompL x
        exact ⟨x.val, hx, by simp [hpr]⟩
    rw [← hP_img, hP, LinearMap.image_convexHull, himg_eq]
  have hsym' : ∀ y ∈ P', -y ∈ P' := by
    intro y hy
    rw [hmemP'] at hy ⊢
    rw [map_neg]
    exact hsym _ hy
  have hspan' : Submodule.span ℝ P' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hx : (eL.symm y).val ∈ L := (eL.symm y).2
    have hsub : Submodule.span ℝ P ≤ Submodule.comap (eL.toLinearMap.comp projL.toLinearMap)
        (Submodule.span ℝ P') := by
      rw [Submodule.span_le]
      intro x hxP
      change eL (projL x) ∈ Submodule.span ℝ P'
      have hpr : projL x = ⟨x, Submodule.subset_span hxP⟩ :=
        Submodule.projectionOnto_apply_left hCompL ⟨x, Submodule.subset_span hxP⟩
      rw [hpr]
      exact Submodule.subset_span ⟨⟨x, Submodule.subset_span hxP⟩, hxP, rfl⟩
    have hmem := hsub hx
    change eL (projL (eL.symm y).val) ∈ Submodule.span ℝ P' at hmem
    have hpr : projL (eL.symm y).val = eL.symm y :=
      Submodule.projectionOnto_apply_left hCompL (eL.symm y)
    rwa [hpr, eL.apply_symm_apply] at hmem
  let K : MO223642H1.SymPoly m := ⟨P', hS', hsym', hspan'⟩
  -- Equivalence between extreme points of `P` and extreme points of `K.P`
  have hext_iff : ∀ y : Fin m → ℝ, y ∈ K.P.extremePoints ℝ ↔ (eL.symm y).val ∈ P.extremePoints ℝ := by
    intro y
    constructor
    · rintro ⟨hyP', hyext⟩
      refine ⟨(hmemP' y).mp hyP', fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
      rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
      let y₁ := eL ⟨x₁, Submodule.subset_span hx₁⟩
      let y₂ := eL ⟨x₂, Submodule.subset_span hx₂⟩
      have hy₁ : y₁ ∈ K.P := ⟨⟨x₁, Submodule.subset_span hx₁⟩, hx₁, rfl⟩
      have hy₂ : y₂ ∈ K.P := ⟨⟨x₂, Submodule.subset_span hx₂⟩, hx₂, rfl⟩
      have hseg' : y ∈ openSegment ℝ y₁ y₂ := by
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        apply eL.symm.injective
        apply Subtype.ext
        simpa [y₁, y₂] using hcomb
      have heq := hyext hy₁ hy₂ hseg'
      have := congrArg (fun z => (eL.symm z).val) heq
      simpa [y₁, y₂] using this
    · rintro ⟨hyP, hyext⟩
      refine ⟨(hmemP' y).mpr hyP, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
      rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
      have hx₁ : (eL.symm y₁).val ∈ P := (hmemP' y₁).mp hy₁
      have hx₂ : (eL.symm y₂).val ∈ P := (hmemP' y₂).mp hy₂
      have hseg' : (eL.symm y).val ∈ openSegment ℝ (eL.symm y₁).val (eL.symm y₂).val := by
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        have := congrArg (fun z => (eL.symm z).val) hcomb
        simpa using this
      have heq := hyext hx₁ hx₂ hseg'
      have heqL : eL.symm y₁ = eL.symm y := Subtype.ext heq
      exact eL.symm.injective heqL
  let eV : P.extremePoints ℝ ≃ K.V :=
    { toFun := fun v => ⟨eL ⟨v.val, Submodule.subset_span (extremePoints_subset v.2)⟩,
        (hext_iff _).mpr (by simp [v.2])⟩
      invFun := fun v => ⟨(eL.symm v.val).val, (hext_iff v.val).mp v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
  -- `eV` preserves `IsFaceVertexSet P ↔ K.IsFace`
  have hface_iff : ∀ s : Set (P.extremePoints ℝ),
      OMA.S_mo_223642.IsFaceVertexSet P s ↔ K.IsFace (eV '' s) := by
    intro s
    constructor
    · rintro ⟨F, hF, rfl⟩
      let F' : Set (Fin m → ℝ) := eL '' (Subtype.val ⁻¹' F : Set L)
      refine ⟨F', ?_, ?_⟩
      · intro hF'ne
        have hFne : F.Nonempty := by
          rcases hF'ne with ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨x.val, hx⟩
        rcases hF hFne with ⟨l, hFeq⟩
        let l' : (Fin m → ℝ) →L[ℝ] ℝ :=
          l.comp (L.subtype.toContinuousLinearMap.comp eLC.symm.toContinuousLinearMap)
        refine ⟨l', ?_⟩
        ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hFeq] at hx
          refine ⟨⟨x, hx.1, rfl⟩, fun z hz => ?_⟩
          have hzP : (eL.symm z).val ∈ P := (hmemP' z).mp hz
          change l (eL.symm z).val ≤ l (eL.symm (eL x)).val
          rw [eL.symm_apply_apply]
          exact hx.2 _ hzP
        · rintro ⟨hyP', hymax⟩
          refine ⟨eL.symm y, ?_, eL.apply_symm_apply y⟩
          change (eL.symm y).val ∈ F
          rw [hFeq]
          refine ⟨(hmemP' y).mp hyP', fun w hw => ?_⟩
          have hwP' : eL ⟨w, Submodule.subset_span hw⟩ ∈ K.P := ⟨⟨w, Submodule.subset_span hw⟩, hw, rfl⟩
          have := hymax _ hwP'
          change l (eL.symm (eL ⟨w, Submodule.subset_span hw⟩)).val ≤ l (eL.symm y).val at this
          simpa using this
      · ext v
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w.val, Submodule.subset_span (extremePoints_subset w.2)⟩, hw, rfl⟩
        · rintro ⟨x, hxF, hxval⟩
          refine ⟨eV.symm v, ?_, eV.apply_symm_apply v⟩
          change (eL.symm v.val).val ∈ F
          have : eL.symm v.val = x := by rw [← hxval, eL.symm_apply_apply]
          rwa [this]
    · rintro ⟨F', hF', hs'⟩
      let F : Set (OMA.S_mo_223642.Space d) := Subtype.val '' (eL ⁻¹' F' : Set L)
      refine ⟨F, ?_, ?_⟩
      · intro hFne
        have hF'ne : F'.Nonempty := by
          rcases hFne with ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨eL x, hx⟩
        rcases hF' hF'ne with ⟨l', hF'eq⟩
        let l : OMA.S_mo_223642.Space d →L[ℝ] ℝ :=
          l'.comp (eLC.toContinuousLinearMap.comp projL)
        refine ⟨l, ?_⟩
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hF'eq] at hz
          have hzP : z.val ∈ P := by
            have := (hmemP' (eL z)).mp hz.1; simpa using this
          refine ⟨hzP, fun w hw => ?_⟩
          have hpw : projL w = ⟨w, Submodule.subset_span hw⟩ :=
            Submodule.projectionOnto_apply_left hCompL ⟨w, Submodule.subset_span hw⟩
          have hpz : projL z.val = z := Submodule.projectionOnto_apply_left hCompL z
          change l' (eL (projL w)) ≤ l' (eL (projL z.val))
          rw [hpw, hpz]
          exact hz.2 _ ⟨⟨w, Submodule.subset_span hw⟩, hw, rfl⟩
        · rintro ⟨hxP, hxmax⟩
          let z : L := ⟨x, Submodule.subset_span hxP⟩
          refine ⟨z, ?_, rfl⟩
          change eL z ∈ F'
          rw [hF'eq]
          refine ⟨⟨z, hxP, rfl⟩, fun y hy => ?_⟩
          have hyP : (eL.symm y).val ∈ P := (hmemP' y).mp hy
          have := hxmax (eL.symm y).val hyP
          have hpy : projL (eL.symm y).val = eL.symm y :=
            Submodule.projectionOnto_apply_left hCompL (eL.symm y)
          have hpz : projL x = z := Submodule.projectionOnto_apply_left hCompL z
          change l' (eL (projL (eL.symm y).val)) ≤ l' (eL (projL x)) at this
          rwa [hpy, hpz, eL.apply_symm_apply] at this
      · ext v
        simp only [Set.mem_preimage]
        have hmem_s' : eV v ∈ eV '' s ↔ v ∈ s := eV.injective.mem_set_image
        rw [← hmem_s', hs']
        simp only [Set.mem_preimage, F, Set.mem_image]
        constructor
        · intro hv
          exact ⟨⟨v.val, Submodule.subset_span (extremePoints_subset v.2)⟩, hv, rfl⟩
        · rintro ⟨z, hz, hzv⟩
          have hzeq : z = ⟨v.val, Submodule.subset_span (extremePoints_subset v.2)⟩ := Subtype.ext hzv
          change eL ⟨v.val, Submodule.subset_span (extremePoints_subset v.2)⟩ ∈ F'
          rwa [← hzeq]
  -- Transport `a` and `c` along `eV`
  let a' : Equiv.Perm K.V := Equiv.permCongr eV a
  let c' : Equiv.Perm K.V := Equiv.permCongr eV c
  have ha' : ∀ v : K.V, (a' v).val = -v.val := by
    intro v
    change eL ⟨(a (eV.symm v)).val, _⟩ = -v.val
    have hval : (a (eV.symm v)).val = -(eL.symm v.val).val := ha (eV.symm v)
    have hLneg : (⟨(a (eV.symm v)).val, Submodule.subset_span (extremePoints_subset (a (eV.symm v)).2)⟩ : L) =
        -(eL.symm v.val) := Subtype.ext hval
    rw [hLneg, map_neg, eL.apply_symm_apply]
  have hc' : ∀ s' : Set K.V, K.IsFace s' ↔ K.IsFace (c' '' s') := by
    intro s'
    have hs'_eq : s' = eV '' (eV.symm '' s') := by
      rw [← Set.image_comp]; simp
    have hcs'_eq : c' '' s' = eV '' (c '' (eV.symm '' s')) := by
      ext v; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨c (eV.symm u), ⟨eV.symm u, ⟨u, hu, rfl⟩, rfl⟩, by simp [c', Equiv.permCongr_apply]⟩
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, by simp [c', Equiv.permCongr_apply]⟩
    rw [hcs'_eq, ← hface_iff, ← hc, hface_iff, ← hs'_eq]
  have hord' : orderOf c' = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc2 : c ^ 2 = 1 := hord ▸ pow_orderOf_eq_one c
    have hc'2 : c' ^ 2 = 1 := by
      refine Equiv.ext fun v => ?_
      have h1 : c (c (eV.symm v)) = eV.symm v := by
        have := congrArg (fun p : Equiv.Perm (P.extremePoints ℝ) => p (eV.symm v)) hc2
        simpa [sq] using this
      simp [sq, c', Equiv.permCongr_apply, h1]
    have hc'ne1 : c' ≠ 1 := by
      intro h1
      have hc1 : c = 1 := Equiv.ext fun v => by
        have := congrArg (fun p : Equiv.Perm K.V => p (eV v)) h1
        simp only [c', Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at this
        exact eV.injective this
      rw [hc1, orderOf_one] at hord
      omega
    exact orderOf_eq_prime hc'2 hc'ne1
  -- Apply `K.antipodal_orbit`!
  obtain ⟨s', hs'F, hs'ne, hs'nu, hcs'⟩ := K.antipodal_orbit hm2 a' c' ha' hc' hord'
  let s : Set (P.extremePoints ℝ) := eV.symm '' s'
  have hs_img : eV '' s = s' := by dsimp [s]; rw [← Set.image_comp]; simp
  refine ⟨s, (hface_iff s).mpr (hs_img.symm ▸ hs'F), hs'ne.image eV.symm, ?_, ?_⟩
  · intro huniv
    apply hs'nu
    rw [← hs_img, huniv, Set.image_univ, Equiv.range_eq_univ]
  · apply Set.image_injective.mpr eV.injective
    have hc_eq : eV '' (c '' s) = c' '' s' := by
      ext v; constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, by simp [c', Equiv.permCongr_apply]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨c (eV.symm u), ⟨eV.symm u, ⟨u, hu, rfl⟩, rfl⟩, by simp [c', Equiv.permCongr_apply]⟩
    have ha_eq : eV '' (a '' s) = a' '' s' := by
      ext v; constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, by simp [a', Equiv.permCongr_apply]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨a (eV.symm u), ⟨eV.symm u, ⟨u, hu, rfl⟩, rfl⟩, by simp [a', Equiv.permCongr_apply]⟩
    rw [hc_eq, ha_eq, hcs']

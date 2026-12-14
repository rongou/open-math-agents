/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Shailyn Ortiz (upstream commit d5817cd124438c1585e78cc615127df38b642419).
Proof from @alinamuliak (PR #246582, commit bb0752b9ee23b4b26970d073c2b8fb7232906859).
Source: https://github.com/lefttosolve2/open-math-agents/blob/bb0752b9ee23b4b26970d073c2b8fb7232906859/proofs/mo-381054.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_381054

-- Problem: Do smooth maps with nowhere-maximal rank have small image?
-- Upstream: formal-conjectures statements/mo-381054.lean:0 (declaration OMA.S_mo_381054.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Manifold ContDiff
open OMA.S_mo_381054 Set

universe u

namespace SmallImg

/-- Countably many disjoint copies of Euclidean space. -/
abbrev Copies (t : ℕ) : Type u := ULift.{u} ℕ × Coordinates t

def copyChart (t : ℕ) (n : ULift.{u} ℕ) :
    OpenPartialHomeomorph (Copies.{u} t) (Coordinates t) where
  toFun p := p.2
  invFun x := (n, x)
  source := {p | p.1 = n}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => rfl
  left_inv' := by
    rintro ⟨a, x⟩ h
    change a = n at h
    subst h
    rfl
  right_inv' := fun _ _ => rfl
  open_source := (isOpen_discrete {n}).preimage continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := continuous_snd.continuousOn
  continuousOn_invFun := (Continuous.prodMk continuous_const continuous_id).continuousOn

instance copiesCharted (t : ℕ) : ChartedSpace (Coordinates t) (Copies.{u} t) where
  atlas := range (copyChart t)
  chartAt p := copyChart t p.1
  mem_chart_source _ := rfl
  chart_mem_atlas _ := mem_range_self _

instance copiesManifold (t : ℕ) : IsManifold (𝓡 t) ∞ (Copies.{u} t) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨n, rfl⟩ ⟨k, rfl⟩
  exact contDiffOn_id.congr (fun x _ => rfl)

lemma contMDiff_copies_snd (t : ℕ) :
    ContMDiff (𝓡 t) (𝓡 t) ∞ (Prod.snd : Copies.{u} t → Coordinates t) := by
  intro p
  have h := contMDiffOn_chart (I := 𝓡 t) (n := ∞) (x := p)
  have h2 : ContMDiffAt (𝓡 t) (𝓡 t) ∞ (chartAt (Coordinates t) p) p :=
    h.contMDiffAt ((chartAt (Coordinates t) p).open_source.mem_nhds (mem_chart_source _ p))
  exact h2

/-- Gluing: a countable cover of the image by smooth images of open subsets of a
lower-dimensional Euclidean space gives a small image. -/
theorem hasSmallImage_of_cover {w m t : ℕ} (htw : t < w) {W M : Type u}
    [TopologicalSpace M] [ChartedSpace (Coordinates m) M]
    (f : W → M) (O : ℕ → Set (Coordinates t)) (h : ℕ → Coordinates t → M)
    (hO : ∀ n, IsOpen (O n)) (hh : ∀ n, ContMDiffOn (𝓡 t) (𝓡 m) ∞ (h n) (O n))
    (hcov : range f ⊆ ⋃ n, h n '' O n) : HasSmallImage w m f := by
  let Ω : Set (Copies.{u} t) := {p | p.2 ∈ O p.1.down}
  have hΩ : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨a, x⟩ hx
    have h1 : (Prod.fst ⁻¹' {a}) ∩ (Prod.snd ⁻¹' O a.down) ∈ nhds ((a, x) : Copies.{u} t) :=
      (((isOpen_discrete {a}).preimage continuous_fst).inter
        ((hO a.down).preimage continuous_snd)).mem_nhds ⟨rfl, hx⟩
    refine Filter.mem_of_superset h1 ?_
    rintro ⟨b, y⟩ ⟨hb, hy⟩
    change b = a at hb
    subst hb
    exact hy
  let H : Copies.{u} t → M := fun p => h p.1.down p.2
  have hH : ContMDiffOn (𝓡 t) (𝓡 m) ∞ H Ω := by
    rintro ⟨a, x⟩ hx
    have h1 : ContMDiffAt (𝓡 t) (𝓡 m) ∞ (h a.down) x :=
      (hh a.down).contMDiffAt ((hO a.down).mem_nhds hx)
    have h2 : ContMDiffAt (𝓡 t) (𝓡 m) ∞ (h a.down ∘ Prod.snd) ((a, x) : Copies.{u} t) :=
      ContMDiffAt.comp (x := ((a, x) : Copies.{u} t)) h1 (contMDiff_copies_snd t _)
    have h3 : H =ᶠ[nhds ((a, x) : Copies.{u} t)] (h a.down ∘ Prod.snd) := by
      have h4 : (Prod.fst ⁻¹' {a}) ∈ nhds ((a, x) : Copies.{u} t) :=
        ((isOpen_discrete {a}).preimage continuous_fst).mem_nhds rfl
      filter_upwards [h4] with q hq
      change q.1 = a at hq
      simp [H, hq]
    exact (h2.congr_of_eventuallyEq h3).contMDiffWithinAt
  let T : TopologicalSpace.Opens (Copies.{u} t) := ⟨Ω, hΩ⟩
  refine ⟨t, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun p => H p.1, htw, ?_, ?_⟩
  · exact hH.comp_contMDiff contMDiff_subtype_val (fun p => p.2)
  · intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hy)
    obtain ⟨x, hx, rfl⟩ := hn
    exact ⟨⟨(⟨n⟩, x), hx⟩, rfl⟩

/-- The rank condition read in a pair of charts. -/
lemma not_injective_fderiv_chart {w m : ℕ} {W M : Type u}
    [TopologicalSpace W] [ChartedSpace (Coordinates w) W] [IsManifold (𝓡 w) ∞ W]
    [TopologicalSpace M] [ChartedSpace (Coordinates m) M] [IsManifold (𝓡 m) ∞ M]
    (f : W → M) (hf : ContMDiff (𝓡 w) (𝓡 m) ∞ f) (x : W) (z : Coordinates w)
    (hz : z ∈ (extChartAt (𝓡 w) x).target)
    (hz' : f ((extChartAt (𝓡 w) x).symm z) ∈ (extChartAt (𝓡 m) (f x)).source)
    (hr : ¬ Function.Injective (mfderiv (𝓡 w) (𝓡 m) f ((extChartAt (𝓡 w) x).symm z))) :
    ¬ Function.Injective
      (fderiv ℝ (extChartAt (𝓡 m) (f x) ∘ f ∘ (extChartAt (𝓡 w) x).symm) z) := by
  intro hinj
  apply hr
  have hψ : MDifferentiableAt (𝓡 w) (𝓡 w) (extChartAt (𝓡 w) x).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 w) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).mdifferentiableAt (by simp)
  have hfy : MDifferentiableAt (𝓡 w) (𝓡 m) f ((extChartAt (𝓡 w) x).symm z) :=
    hf.mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) (f x))
      (f ((extChartAt (𝓡 w) x).symm z)) :=
    mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hz')
  have h1 : mfderiv (𝓡 w) (𝓡 m) (extChartAt (𝓡 m) (f x) ∘ f ∘ (extChartAt (𝓡 w) x).symm) z
      = (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) (f x)) (f ((extChartAt (𝓡 w) x).symm z))).comp
        ((mfderiv (𝓡 w) (𝓡 m) f ((extChartAt (𝓡 w) x).symm z)).comp
          (mfderiv (𝓡 w) (𝓡 w) (extChartAt (𝓡 w) x).symm z)) := by
    rw [mfderiv_comp (x := z) hφ (hfy.comp z hψ), mfderiv_comp (x := z) hfy hψ]
    rfl
  rw [← mfderiv_eq_fderiv, h1] at hinj
  have hsurj : Function.Surjective (mfderiv (𝓡 w) (𝓡 w) (extChartAt (𝓡 w) x).symm z) := by
    have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 w) (x := x) hz
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h3
    obtain ⟨e, he⟩ := h3
    rw [← he]
    exact e.surjective
  have h2 : Function.Injective ((mfderiv (𝓡 w) (𝓡 m) f ((extChartAt (𝓡 w) x).symm z)) ∘
      (mfderiv (𝓡 w) (𝓡 w) (extChartAt (𝓡 w) x).symm z)) :=
    Function.Injective.of_comp hinj
  exact Function.Injective.of_comp_right h2 hsurj

/-- `S` is covered by countably many smooth images of open subsets of `ℝ^t`. -/
def Cov (t : ℕ) {m : ℕ} (S : Set (Coordinates m)) : Prop :=
  ∃ (O : ℕ → Set (Coordinates t)) (h : ℕ → Coordinates t → Coordinates m),
    (∀ n, IsOpen (O n)) ∧ (∀ n, ContDiffOn ℝ ∞ (h n) (O n)) ∧ S ⊆ ⋃ n, h n '' O n

lemma Cov.mono {t m : ℕ} {S S' : Set (Coordinates m)} (h : Cov t S') (hS : S ⊆ S') :
    Cov t S := by
  obtain ⟨O, g, hO, hg, hc⟩ := h
  exact ⟨O, g, hO, hg, hS.trans hc⟩

lemma Cov.iUnion {t m : ℕ} {S : ℕ → Set (Coordinates m)} (h : ∀ i, Cov t (S i)) :
    Cov t (⋃ i, S i) := by
  choose O g hO hg hc using h
  refine ⟨fun n => O n.unpair.1 n.unpair.2, fun n => g n.unpair.1 n.unpair.2,
    fun n => hO _ _, fun n => hg _ _, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hc i hi)
  refine mem_iUnion.2 ⟨Nat.pair i n, ?_⟩
  simpa only [Nat.unpair_pair] using hn

lemma cov_empty {t m : ℕ} : Cov t (∅ : Set (Coordinates m)) :=
  ⟨fun _ => univ, fun _ _ => 0, fun _ => isOpen_univ, fun _ => contDiffOn_const,
    empty_subset _⟩

lemma Cov.union {t m : ℕ} {S S' : Set (Coordinates m)} (h : Cov t S) (h' : Cov t S') :
    Cov t (S ∪ S') := by
  have h2 : Cov t (⋃ i : ℕ, if i = 0 then S else S') :=
    Cov.iUnion (fun i => by by_cases hi : i = 0 <;> simp [hi, h, h'])
  refine h2.mono ?_
  rintro y (hy | hy)
  · exact mem_iUnion.2 ⟨0, by simpa using hy⟩
  · exact mem_iUnion.2 ⟨1, by simpa using hy⟩

lemma Cov.sUnion_image {t m : ℕ} {α : Type*} (T : Set α) (hT : T.Countable)
    (S : α → Set (Coordinates m)) (h : ∀ a ∈ T, Cov t (S a)) : Cov t (⋃ a ∈ T, S a) := by
  rcases T.eq_empty_or_nonempty with h0 | hne
  · subst h0
    simpa using (cov_empty (t := t) (m := m))
  · obtain ⟨e, he⟩ := hT.exists_eq_range hne
    have h2 : Cov t (⋃ i : ℕ, S (e i)) :=
      Cov.iUnion (fun i => h (e i) (he ▸ mem_range_self i))
    refine h2.mono ?_
    intro y hy
    obtain ⟨a, haT, hya⟩ := mem_iUnion₂.1 hy
    rw [he] at haT
    obtain ⟨i, rfl⟩ := haT
    exact mem_iUnion.2 ⟨i, hya⟩

/-- A countable set is covered by countably many constant maps. -/
lemma cov_of_countable {t m : ℕ} (S : Set (Coordinates m)) (hS : S.Countable) : Cov t S := by
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · subst hS0
    exact cov_empty
  · obtain ⟨c, hc⟩ := hS.exists_eq_range hSne
    refine ⟨fun _ => univ, fun n _ => c n, fun _ => isOpen_univ, fun _ => contDiffOn_const, ?_⟩
    rw [hc]
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.2 ⟨n, 0, mem_univ _, rfl⟩

/-- Padding: a smooth image of an open subset of a space of dimension at most `t`. -/
lemma cov_of_contDiffOn {t m : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (hD : Module.finrank ℝ D ≤ t) {O : Set D} (hO : IsOpen O)
    {g : D → Coordinates m} (hg : ContDiffOn ℝ ∞ g O) : Cov t (g '' O) := by
  have hle : Module.finrank ℝ D ≤ Module.finrank ℝ (Coordinates t) := by simpa using hD
  obtain ⟨ι, hι⟩ := (finrank_le_iff_exists_linearMap).1 hle
  obtain ⟨p, hp⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  let L : Coordinates t →L[ℝ] D := LinearMap.toContinuousLinearMap p
  have hsurj : Function.Surjective L := by
    intro d
    refine ⟨ι d, ?_⟩
    have h1 : p (ι d) = d := by
      have h2 := congrArg (fun f => f d) hp
      simpa using h2
    exact h1
  refine ⟨fun _ => L ⁻¹' O, fun _ => g ∘ L, fun _ => hO.preimage L.continuous,
    fun _ => hg.comp L.contDiff.contDiffOn (fun x hx => hx), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨x, rfl⟩ := hsurj d
  exact mem_iUnion.2 ⟨0, x, hd, rfl⟩

/-- Generic point principle. -/
theorem cov_image_of_generic {w m t : ℕ} (U : Set (Coordinates w))
    (F : Coordinates w → Coordinates m)
    (H : ∀ C : Set (Coordinates w), IsOpen C → (U \ C).Nonempty →
      ∃ V, IsOpen V ∧ (V ∩ (U \ C)).Nonempty ∧ Cov t (F '' (V ∩ (U \ C)))) (hU : IsOpen U) :
    Cov t (F '' U) := by
  let 𝒱 : Set (Set (Coordinates w)) := {V | IsOpen V ∧ V ⊆ U ∧ Cov t (F '' V)}
  have hopen : ∀ V ∈ 𝒱, IsOpen V := fun V hV => hV.1
  obtain ⟨T, hTc, hTsub, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable 𝒱 hopen
  have hC : Cov t (F '' ⋃₀ 𝒱) := by
    rw [← hTU, sUnion_eq_biUnion, image_iUnion₂]
    exact Cov.sUnion_image T hTc (fun V => F '' V) (fun V hV => (hTsub hV).2.2)
  have hsub : U ⊆ ⋃₀ 𝒱 := by
    by_contra hcon
    have hne : (U \ ⋃₀ 𝒱).Nonempty := by
      rw [not_subset] at hcon
      obtain ⟨x, hxU, hx⟩ := hcon
      exact ⟨x, hxU, hx⟩
    obtain ⟨V, hV, ⟨x, hxV, hxU, hxC⟩, hcov⟩ := H (⋃₀ 𝒱) (isOpen_sUnion hopen) hne
    apply hxC
    refine mem_sUnion.2 ⟨V ∩ U, ⟨hV.inter hU, inter_subset_right, ?_⟩, hxV, hxU⟩
    refine (hcov.union hC).mono ?_
    rintro _ ⟨z, ⟨hzV, hzU⟩, rfl⟩
    by_cases hz : z ∈ ⋃₀ 𝒱
    · exact Or.inr ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, ⟨hzV, hzU, hz⟩, rfl⟩
  exact hC.mono (image_mono hsub)

/-- The local Euclidean statement: the image of a smooth map with nowhere injective
derivative on an open set is covered by countably many smooth images of open subsets
of a Euclidean space of one dimension less. -/
def LocalCover (w m : ℕ) : Prop :=
  ∀ (U : Set (Coordinates w)) (F : Coordinates w → Coordinates m), IsOpen U →
    ContDiffOn ℝ ∞ F U → (∀ x ∈ U, ¬ Function.Injective (fderiv ℝ F x)) →
    Cov (w - 1) (F '' U)

/-- Reduction of the manifold statement to the local Euclidean one. -/
theorem hasSmallImage_of_localCover {w m : ℕ} (hw : 0 < w) (hL : LocalCover w m)
    {W M : Type u} [Nonempty W]
    [TopologicalSpace W] [SecondCountableTopology W]
    [ChartedSpace (Coordinates w) W] [IsManifold (𝓡 w) ∞ W]
    [TopologicalSpace M] [ChartedSpace (Coordinates m) M] [IsManifold (𝓡 m) ∞ M]
    (f : W → M) (hf : ContMDiff (𝓡 w) (𝓡 m) ∞ f)
    (hr : ∀ x : W, ¬ Function.Injective (mfderiv (𝓡 w) (𝓡 m) f x)) :
    HasSmallImage w m f := by
  have key : ∀ x : W, ∃ (O : ℕ → Set (Coordinates (w - 1)))
      (h : ℕ → Coordinates (w - 1) → Coordinates m),
      (∀ n, IsOpen (O n)) ∧ (∀ n, ContDiffOn ℝ ∞ (h n) (O n)) ∧
      (extChartAt (𝓡 m) (f x) ∘ f ∘ (extChartAt (𝓡 w) x).symm) ''
        ((extChartAt (𝓡 w) x).target ∩
          (extChartAt (𝓡 w) x).symm ⁻¹' (f ⁻¹' (extChartAt (𝓡 m) (f x)).source))
        ⊆ ⋃ n, h n '' O n := by
    intro x
    refine hL _ _ ?_ ?_ ?_
    · exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        ((isOpen_extChartAt_source (f x)).preimage hf.continuous)
    · exact (contMDiff_iff.1 hf).2 x (f x)
    · rintro z ⟨hz, hz'⟩
      exact not_injective_fderiv_chart f hf x z hz hz' (hr _)
  choose O h hO hh hcov using key
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : W => (extChartAt (𝓡 w) x).source ∩ f ⁻¹' (extChartAt (𝓡 m) (f x)).source)
    (fun x => ((isOpen_extChartAt_source x).inter
      ((isOpen_extChartAt_source (f x)).preimage hf.continuous)).mem_nhds
      ⟨mem_extChartAt_source x, mem_extChartAt_source (f x)⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty W›
    have hx0 : x0 ∈ ⋃ x ∈ s, ((extChartAt (𝓡 w) x).source ∩
        f ⁻¹' (extChartAt (𝓡 m) (f x)).source) := hsU ▸ mem_univ x0
    obtain ⟨x, hxs, -⟩ := mem_iUnion₂.1 hx0
    exact ⟨x, hxs⟩
  obtain ⟨e, he⟩ := hs.exists_eq_range hsne
  refine hasSmallImage_of_cover (t := w - 1) (by omega) f
    (fun k => O (e k.unpair.1) k.unpair.2 ∩
      (h (e k.unpair.1) k.unpair.2) ⁻¹' (extChartAt (𝓡 m) (f (e k.unpair.1))).target)
    (fun k => (extChartAt (𝓡 m) (f (e k.unpair.1))).symm ∘ h (e k.unpair.1) k.unpair.2)
    ?_ ?_ ?_
  · intro k
    exact (hh _ _).continuousOn.isOpen_inter_preimage (hO _ _) (isOpen_extChartAt_target _)
  · intro k
    exact (contMDiffOn_extChartAt_symm _).comp
      ((hh _ _).mono inter_subset_left).contMDiffOn (fun o ho => ho.2)
  · rintro _ ⟨y, rfl⟩
    have hy : y ∈ ⋃ x ∈ s, ((extChartAt (𝓡 w) x).source ∩
        f ⁻¹' (extChartAt (𝓡 m) (f x)).source) := hsU ▸ mem_univ y
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 hy
    rw [he] at hxs
    obtain ⟨i, rfl⟩ := hxs
    obtain ⟨hy1, hy2⟩ := hyx
    have hmem : extChartAt (𝓡 m) (f (e i)) (f y) ∈ ⋃ n, h (e i) n '' O (e i) n := by
      apply hcov (e i)
      refine ⟨extChartAt (𝓡 w) (e i) y, ⟨(extChartAt (𝓡 w) (e i)).map_source hy1, ?_⟩, ?_⟩
      · rw [mem_preimage, (extChartAt (𝓡 w) (e i)).left_inv hy1]
        exact hy2
      · simp only [Function.comp]
        rw [(extChartAt (𝓡 w) (e i)).left_inv hy1]
    obtain ⟨n, o, ho, hoeq⟩ := mem_iUnion.1 hmem
    refine mem_iUnion.2 ⟨Nat.pair i n, o, ?_, ?_⟩
    · simp only [Nat.unpair_pair]
      refine ⟨ho, ?_⟩
      rw [mem_preimage, hoeq]
      exact (extChartAt (𝓡 m) (f (e i))).map_source hy2
    · simp only [Nat.unpair_pair, Function.comp]
      rw [hoeq, (extChartAt (𝓡 m) (f (e i))).left_inv hy2]

theorem localCover_one (m : ℕ) : LocalCover 1 m := by
  intro U F hU hF hr
  apply cov_of_countable
  have hzero : ∀ x ∈ U, fderiv ℝ F x = 0 := by
    intro x hx
    have h1 : ∃ v, fderiv ℝ F x v = 0 ∧ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr x hx ((injective_iff_map_eq_zero (fderiv ℝ F x)).2 hcon)
    obtain ⟨v, hv, hv0⟩ := h1
    have hfr : Module.finrank ℝ (Coordinates 1) = 1 := by simp
    ext u
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 hfr u
    have hv' : fderiv ℝ F x v = 0 := hv
    simp [hv']
  have hloc : ∀ x ∈ U, ∃ ε > 0, Metric.ball x ε ⊆ U ∧ ∀ y ∈ Metric.ball x ε, F y = F x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ε, hε, hball, fun y hy => ?_⟩
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball x ε).isPreconnected
      (((hF.differentiableOn (by simp)).mono hball))
      (fun z hz => hzero z (hball hz)) hy (Metric.mem_ball_self hε)
  choose! ε hε hball hconst using hloc
  obtain ⟨s, hsU, hs, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => Metric.ball x (ε x)) (s := U)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (hε x hx)))
  refine (hs.image F).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact ⟨x, hxs, (hconst x (hsU hxs) y hyx).symm⟩

/-- Inverse function theorem with a smooth inverse on a whole ball. -/
theorem exists_local_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {x1 : E} (hx1 : x1 ∈ U)
    (A : E ≃L[ℝ] F) (hA : fderiv ℝ Φ x1 = (A : E →L[ℝ] F)) :
    ∃ ρ > 0, ∃ Ψ : F → E, ContDiffOn ℝ ∞ Ψ (Metric.ball (Φ x1) ρ) ∧
      (∀ q ∈ Metric.ball (Φ x1) ρ, Ψ q ∈ U ∧ Φ (Ψ q) = q) ∧
      ∃ V1 : Set E, IsOpen V1 ∧ x1 ∈ V1 ∧ V1 ⊆ U ∧
        (∀ x ∈ V1, Φ x ∈ Metric.ball (Φ x1) ρ ∧ Ψ (Φ x) = x) ∧
        ∀ q ∈ Metric.ball (Φ x1) ρ, Ψ q ∈ V1 := by
  have hcd : ContDiffAt ℝ ∞ Φ x1 := hΦ.contDiffAt (hU.mem_nhds hx1)
  have hd : HasFDerivAt Φ (A : E →L[ℝ] F) x1 := by
    rw [← hA]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let e := hcd.toOpenPartialHomeomorph Φ hd (by simp)
  have hx1s : x1 ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hd (by simp)
  let N : Set E := (U ∩ e.source) ∩
    (fderiv ℝ Φ) ⁻¹' (range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F))
  have hN : IsOpen N := by
    have hc : ContinuousOn (fderiv ℝ Φ) (U ∩ e.source) :=
      (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono inter_subset_left
    exact hc.isOpen_inter_preimage (hU.inter e.open_source) ContinuousLinearEquiv.isOpen
  have hx1N : x1 ∈ N := ⟨⟨hx1, hx1s⟩, A, hA.symm⟩
  have hΩ0 : IsOpen (e.target ∩ e.symm ⁻¹' N) := e.isOpen_inter_preimage_symm hN
  have hq1 : Φ x1 ∈ e.target ∩ e.symm ⁻¹' N := by
    refine ⟨e.map_source hx1s, ?_⟩
    have h1 : e.symm (Φ x1) = x1 := e.left_inv hx1s
    rw [mem_preimage, h1]
    exact hx1N
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ0 _ hq1
  refine ⟨ρ, hρ, e.symm, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqt, hqN⟩ := hball hq
    obtain ⟨⟨hqU, hqs⟩, A', hA'⟩ := hqN
    have hcq : ContDiffAt ℝ ∞ Φ (e.symm q) := hΦ.contDiffAt (hU.mem_nhds hqU)
    have h2 : ContDiffAt ℝ ∞ e.symm q := by
      apply e.contDiffAt_symm hqt (f₀' := A')
      · rw [hA']
        exact (hcq.differentiableAt (by simp)).hasFDerivAt
      · exact hcq
    exact h2.contDiffWithinAt
  · intro q hq
    obtain ⟨hqt, hqN⟩ := hball hq
    exact ⟨hqN.1.1, e.right_inv hqt⟩
  · refine ⟨(e.source ∩ e ⁻¹' (Metric.ball (Φ x1) ρ)) ∩ U, ?_, ?_, ?_, ?_, ?_⟩
    · exact (e.isOpen_inter_preimage Metric.isOpen_ball).inter hU
    · exact ⟨⟨hx1s, Metric.mem_ball_self hρ⟩, hx1⟩
    · exact inter_subset_right
    · rintro x ⟨⟨hxs, hxb⟩, hxU⟩
      exact ⟨hxb, e.left_inv hxs⟩
    · intro q hq
      obtain ⟨hqt, hqN⟩ := hball hq
      refine ⟨⟨e.map_target hqt, ?_⟩, hqN.1.1⟩
      rw [mem_preimage, e.right_inv hqt]
      exact hq

/-- Linear algebra behind the normal form: complete `A` to an isomorphism. -/
theorem exists_splitting {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E →L[ℝ] G) (r k : ℕ)
    (hr : Module.finrank ℝ (LinearMap.range (A : E →ₗ[ℝ] G)) = r)
    (hk : Module.finrank ℝ E = r + k) :
    ∃ (π : G →L[ℝ] Coordinates r) (P : E →L[ℝ] Coordinates k)
      (B : E ≃L[ℝ] (Coordinates r × Coordinates k)), ∀ x, B x = (π (A x), P x) := by
  have hkN : Module.finrank ℝ (LinearMap.ker (A : E →ₗ[ℝ] G)) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (A : E →ₗ[ℝ] G)
    omega
  let φN : LinearMap.ker (A : E →ₗ[ℝ] G) ≃ₗ[ℝ] Coordinates k :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hkN])
  let φR : LinearMap.range (A : E →ₗ[ℝ] G) ≃ₗ[ℝ] Coordinates r :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hr])
  obtain ⟨pN, hpN⟩ := (LinearMap.ker (A : E →ₗ[ℝ] G)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨pR, hpR⟩ := (LinearMap.range (A : E →ₗ[ℝ] G)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hpN' : ∀ x (hx : x ∈ LinearMap.ker (A : E →ₗ[ℝ] G)), pN x = ⟨x, hx⟩ := by
    intro x hx
    have h2 := congrArg (fun f => f ⟨x, hx⟩) hpN
    simpa using h2
  have hpR' : ∀ y (hy : y ∈ LinearMap.range (A : E →ₗ[ℝ] G)), pR y = ⟨y, hy⟩ := by
    intro y hy
    have h2 := congrArg (fun f => f ⟨y, hy⟩) hpR
    simpa using h2
  let πl : G →ₗ[ℝ] Coordinates r := φR.toLinearMap ∘ₗ pR
  let Pl : E →ₗ[ℝ] Coordinates k := φN.toLinearMap ∘ₗ pN
  let Bl : E →ₗ[ℝ] (Coordinates r × Coordinates k) := (πl ∘ₗ (A : E →ₗ[ℝ] G)).prod Pl
  have hinj : Function.Injective Bl := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : πl (A x) = 0 := congrArg Prod.fst hx
    have h2 : Pl x = 0 := congrArg Prod.snd hx
    have hAx : A x ∈ LinearMap.range (A : E →ₗ[ℝ] G) := ⟨x, rfl⟩
    have h3 : φR (pR (A x)) = 0 := h1
    rw [hpR' _ hAx] at h3
    have h4 : (⟨A x, hAx⟩ : LinearMap.range (A : E →ₗ[ℝ] G)) = 0 := by
      simpa using h3
    have h5 : A x = 0 := congrArg Subtype.val h4
    have hxN : x ∈ LinearMap.ker (A : E →ₗ[ℝ] G) := h5
    have h6 : φN (pN x) = 0 := h2
    rw [hpN' _ hxN] at h6
    have h7 : (⟨x, hxN⟩ : LinearMap.ker (A : E →ₗ[ℝ] G)) = 0 := by
      simpa using h6
    exact congrArg Subtype.val h7
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Coordinates r × Coordinates k) := by
    simp [hk]
  let Be : E ≃ₗ[ℝ] (Coordinates r × Coordinates k) :=
    LinearMap.linearEquivOfInjective Bl hinj hdim
  refine ⟨LinearMap.toContinuousLinearMap πl, LinearMap.toContinuousLinearMap Pl,
    Be.toContinuousLinearEquiv, fun x => rfl⟩

/-- A linear map into a product whose first component is the identity and whose range has
dimension at most `r` kills the second factor. -/
lemma comp_inr_eq_zero_of_finrank_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {r k : ℕ} (π : G →L[ℝ] Coordinates r)
    (T : Coordinates r × Coordinates k →L[ℝ] G) (hπ : ∀ z, π (T z) = z.1)
    (hT : Module.finrank ℝ
      (LinearMap.range (T : Coordinates r × Coordinates k →ₗ[ℝ] G)) ≤ r) :
    T.comp (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k)) = 0 := by
  let L : LinearMap.range (T : Coordinates r × Coordinates k →ₗ[ℝ] G) →ₗ[ℝ] Coordinates r :=
    (π : G →ₗ[ℝ] Coordinates r) ∘ₗ
      (LinearMap.range (T : Coordinates r × Coordinates k →ₗ[ℝ] G)).subtype
  have hsurj : Function.Surjective L := by
    intro η
    exact ⟨⟨T (η, 0), ⟨(η, 0), rfl⟩⟩, hπ (η, 0)⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℝ (LinearMap.range L) = r := by
    rw [LinearMap.range_eq_top.2 hsurj]
    simp
  have h3 : Module.finrank ℝ (LinearMap.ker L) = 0 := by omega
  have h4 : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.1 h3
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.1 h4
  ext ν
  have h5 : L ⟨T (0, ν), ⟨(0, ν), rfl⟩⟩ = 0 := hπ (0, ν)
  have h6 : (⟨T (0, ν), ⟨(0, ν), rfl⟩⟩ :
      LinearMap.range (T : Coordinates r × Coordinates k →ₗ[ℝ] G)) = 0 :=
    hinj (by rw [h5, map_zero])
  have h7 : T (0, ν) = 0 := congrArg Subtype.val h6
  simpa using h7

/-- The derivative along the second factor. -/
noncomputable def Dv {r k m : ℕ} (Ft : Coordinates r × Coordinates k → Coordinates m)
    (q : Coordinates r × Coordinates k) : Coordinates k →L[ℝ] Coordinates m :=
  (fderiv ℝ Ft q).comp (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k))

/-- Normal form at a point of rank `r`. -/
theorem normal_form {w m : ℕ} {U : Set (Coordinates w)} {F : Coordinates w → Coordinates m}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {x1 : Coordinates w} (hx1 : x1 ∈ U) (r k : ℕ)
    (hr : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ F x1 : Coordinates w →ₗ[ℝ] Coordinates m)) = r)
    (hk : w = r + k) :
    ∃ (q1 : Coordinates r × Coordinates k) (ρ : ℝ)
      (Ψ : Coordinates r × Coordinates k → Coordinates w)
      (Φ : Coordinates w → Coordinates r × Coordinates k),
      0 < ρ ∧ ContDiffOn ℝ ∞ Ψ (Metric.ball q1 ρ) ∧ ContDiffOn ℝ ∞ Φ U ∧ Φ x1 = q1 ∧
      (∀ q ∈ Metric.ball q1 ρ, Ψ q ∈ U ∧ Φ (Ψ q) = q) ∧
      (∃ V1, IsOpen V1 ∧ x1 ∈ V1 ∧ V1 ⊆ U ∧
        (∀ x ∈ V1, Φ x ∈ Metric.ball q1 ρ ∧ Ψ (Φ x) = x) ∧
        ∀ q ∈ Metric.ball q1 ρ, Ψ q ∈ V1) ∧
      (∀ q ∈ Metric.ball q1 ρ,
        Module.finrank ℝ
          (LinearMap.range (fderiv ℝ F (Ψ q) : Coordinates w →ₗ[ℝ] Coordinates m)) ≤ r →
        Dv (F ∘ Ψ) q = 0) := by
  obtain ⟨π, P, B, hB⟩ := exists_splitting (fderiv ℝ F x1) r k hr (by simp [hk])
  let Φ : Coordinates w → Coordinates r × Coordinates k := fun x => (π (F x), P x)
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    (π.contDiff.comp_contDiffOn hF).prodMk P.contDiff.contDiffOn
  have hFd : HasFDerivAt F (fderiv ℝ F x1) x1 :=
    ((hF.contDiffAt (hU.mem_nhds hx1)).differentiableAt (by simp)).hasFDerivAt
  have hΦd : HasFDerivAt Φ ((π.comp (fderiv ℝ F x1)).prod P) x1 :=
    (π.hasFDerivAt.comp x1 hFd).prodMk P.hasFDerivAt
  have hA : fderiv ℝ Φ x1 = (B : Coordinates w →L[ℝ] Coordinates r × Coordinates k) := by
    rw [hΦd.fderiv]
    ext x : 1
    exact (hB x).symm
  obtain ⟨ρ, hρ, Ψ, hΨ, hΨ2, V1, hV1⟩ := exists_local_inverse hU hΦ hx1 B hA
  refine ⟨Φ x1, ρ, Ψ, Φ, hρ, hΨ, hΦ, rfl, hΨ2, ⟨V1, hV1⟩, ?_⟩
  intro q hq hrank
  have hΨq : ContDiffAt ℝ ∞ Ψ q := hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
  have hFq : ContDiffAt ℝ ∞ F (Ψ q) := hF.contDiffAt (hU.mem_nhds (hΨ2 q hq).1)
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ q) q := (hΨq.differentiableAt (by simp)).hasFDerivAt
  have hFqd : HasFDerivAt F (fderiv ℝ F (Ψ q)) (Ψ q) :=
    (hFq.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (F ∘ Ψ) ((fderiv ℝ F (Ψ q)).comp (fderiv ℝ Ψ q)) q :=
    hFqd.comp q hΨd
  unfold Dv
  rw [hcomp.fderiv]
  apply comp_inr_eq_zero_of_finrank_le π
  · have h1 : HasFDerivAt (fun z => π (F (Ψ z)))
        (π.comp ((fderiv ℝ F (Ψ q)).comp (fderiv ℝ Ψ q))) q := π.hasFDerivAt.comp q hcomp
    have h2 : (fun z => π (F (Ψ z))) =ᶠ[nhds q] Prod.fst := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with z hz
      exact congrArg Prod.fst (hΨ2 z hz).2
    have h3 : HasFDerivAt (Prod.fst : Coordinates r × Coordinates k → Coordinates r)
        (π.comp ((fderiv ℝ F (Ψ q)).comp (fderiv ℝ Ψ q))) q := h1.congr_of_eventuallyEq h2.symm
    have h4 := h3.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    intro z
    have h5 := congrArg (fun T => T z) h4
    simpa using h5
  · refine le_trans (Submodule.finrank_mono ?_) hrank
    rintro _ ⟨z, rfl⟩
    exact ⟨fderiv ℝ Ψ q z, rfl⟩

/-- The corank one case: the map does not depend on the second factor. -/
theorem cov_of_const_fibre {r k m t : ℕ} (ht : r ≤ t)
    (Ft : Coordinates r × Coordinates k → Coordinates m)
    (q1 : Coordinates r × Coordinates k) (ρ : ℝ)
    (hFt : ContDiffOn ℝ ∞ Ft (Metric.ball q1 ρ))
    (h0 : ∀ q ∈ Metric.ball q1 ρ, Dv Ft q = 0) : Cov t (Ft '' Metric.ball q1 ρ) := by
  have hconst : ∀ q ∈ Metric.ball q1 ρ,
      q.1 ∈ Metric.ball q1.1 ρ ∧ (q.1, q1.2) ∈ Metric.ball q1 ρ ∧ Ft q = Ft (q.1, q1.2) := by
    rintro ⟨y, v⟩ hq
    have hρ : 0 < ρ := Metric.pos_of_mem_ball hq
    have hq' : (y, v) ∈ Metric.ball q1.1 ρ ×ˢ Metric.ball q1.2 ρ := by
      rw [ball_prod_same]
      exact hq
    obtain ⟨hy, hv⟩ := hq'
    have hsub : ∀ v' ∈ Metric.ball q1.2 ρ, (y, v') ∈ Metric.ball q1 ρ := by
      intro v' hv'
      have h1 : (y, v') ∈ Metric.ball q1.1 ρ ×ˢ Metric.ball q1.2 ρ := ⟨hy, hv'⟩
      rw [ball_prod_same] at h1
      exact h1
    have hg : ∀ v' ∈ Metric.ball q1.2 ρ, HasFDerivAt (fun v' => Ft (y, v'))
        (0 : Coordinates k →L[ℝ] Coordinates m) v' := by
      intro v' hv'
      have h1 : HasFDerivAt Ft (fderiv ℝ Ft (y, v')) (y, v') :=
        ((hFt.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub v' hv'))).differentiableAt
          (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun v' : Coordinates k => (y, v'))
          (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k)) v' :=
        hasFDerivAt_prodMk_right y v'
      have h3 := h1.comp v' h2
      have h4 : (fderiv ℝ Ft (y, v')).comp
          (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k)) = 0 := h0 _ (hsub v' hv')
      rw [h4] at h3
      exact h3
    refine ⟨hy, hsub _ (Metric.mem_ball_self hρ), ?_⟩
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball q1.2 ρ).isPreconnected
      (fun v' hv' => (hg v' hv').differentiableAt.differentiableWithinAt)
      (fun v' hv' => (hg v' hv').fderiv) hv (Metric.mem_ball_self hρ)
  have hsm : ContDiffOn ℝ ∞ (fun y : Coordinates r => Ft (y, q1.2))
      ((fun y : Coordinates r => (y, q1.2)) ⁻¹' Metric.ball q1 ρ) :=
    hFt.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy => hy)
  have hopen : IsOpen ((fun y : Coordinates r => (y, q1.2)) ⁻¹' Metric.ball q1 ρ) :=
    Metric.isOpen_ball.preimage (continuous_id.prodMk continuous_const)
  refine (cov_of_contDiffOn (t := t) (D := Coordinates r) (by simpa using ht) hopen hsm).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨-, h2, h3⟩ := hconst q hq
  exact ⟨q.1, h2, h3.symm⟩

lemma contDiffOn_Dv {r k m : ℕ} {Ω : Set (Coordinates r × Coordinates k)} (hΩ : IsOpen Ω)
    {Ft : Coordinates r × Coordinates k → Coordinates m} (hFt : ContDiffOn ℝ ∞ Ft Ω) :
    ContDiffOn ℝ ∞ (Dv Ft) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Ft) Ω := hFt.fderiv_of_isOpen hΩ (by simp)
  exact (((ContinuousLinearMap.compL ℝ (Coordinates k) (Coordinates r × Coordinates k)
    (Coordinates m)).flip
      (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k))).contDiff).comp_contDiffOn h1

/-- Points of a regular zero set lie in a smooth image of one dimension less. -/
theorem cov_of_zero_set {r k m : ℕ} (Ω : Set (Coordinates r × Coordinates k))
    (hΩ : IsOpen Ω) (Ft : Coordinates r × Coordinates k → Coordinates m)
    (hFt : ContDiffOn ℝ ∞ Ft Ω) (h : Coordinates r × Coordinates k → ℝ)
    (hh : ContDiffOn ℝ ∞ h Ω) (q0 : Coordinates r × Coordinates k) (hq0Ω : q0 ∈ Ω)
    (u : Coordinates r × Coordinates k) (hAu : fderiv ℝ h q0 u ≠ 0)
    (Z' : Set (Coordinates r × Coordinates k)) (hZ0 : ∀ q ∈ Z', h q = 0) :
    ∃ V2, IsOpen V2 ∧ q0 ∈ V2 ∧ Cov (r + k - 1) (Ft '' (V2 ∩ Z')) := by
  have hhd' : HasFDerivAt h (fderiv ℝ h q0) q0 :=
    ((hh.contDiffAt (hΩ.mem_nhds hq0Ω)).differentiableAt (by simp)).hasFDerivAt
  have hsurj : Function.Surjective (fderiv ℝ h q0) := by
    intro s
    refine ⟨(s / fderiv ℝ h q0 u) • u, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hAu]
  have hrange : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ h q0 : Coordinates r × Coordinates k →ₗ[ℝ] ℝ)) = 1 := by
    rw [LinearMap.range_eq_top.2 hsurj]
    simp
  have hdimX : Module.finrank ℝ (Coordinates r × Coordinates k) = r + k := by simp
  have hpos : 1 ≤ r + k := by
    have h1 := LinearMap.finrank_range_le
      (fderiv ℝ h q0 : Coordinates r × Coordinates k →ₗ[ℝ] ℝ)
    omega
  obtain ⟨π, P, B, hB⟩ := exists_splitting (fderiv ℝ h q0) 1 (r + k - 1) hrange (by omega)
  obtain ⟨Φ₂, hΦ₂def⟩ : ∃ Φ₂ : Coordinates r × Coordinates k →
      Coordinates 1 × Coordinates (r + k - 1), Φ₂ = fun q => (π (h q), P q) := ⟨_, rfl⟩
  have hΦ₂ : ContDiffOn ℝ ∞ Φ₂ Ω := by
    rw [hΦ₂def]
    exact (π.contDiff.comp_contDiffOn hh).prodMk P.contDiff.contDiffOn
  have hΦd : HasFDerivAt Φ₂ ((π.comp (fderiv ℝ h q0)).prod P) q0 := by
    rw [hΦ₂def]
    exact (π.hasFDerivAt.comp q0 hhd').prodMk P.hasFDerivAt
  have hA : fderiv ℝ Φ₂ q0 =
      (B : Coordinates r × Coordinates k →L[ℝ] Coordinates 1 × Coordinates (r + k - 1)) := by
    rw [hΦd.fderiv]
    refine ContinuousLinearMap.ext (fun x => ?_)
    exact (hB x).symm
  obtain ⟨ρ, hρ, Ψ, hΨ, hΨ2, V1, hV1o, hq0V1, hV1Ω, hV1, -⟩ :=
    exists_local_inverse hΩ hΦ₂ hq0Ω B hA
  refine ⟨V1, hV1o, hq0V1, ?_⟩
  obtain ⟨ι, hιdef⟩ : ∃ ι : Coordinates (r + k - 1) →
      Coordinates 1 × Coordinates (r + k - 1), ι = fun u => (0, u) := ⟨_, rfl⟩
  have hι : ContDiff ℝ ∞ ι := by
    rw [hιdef]
    exact contDiff_const.prodMk contDiff_id
  have hO : IsOpen (ι ⁻¹' Metric.ball (Φ₂ q0) ρ) := Metric.isOpen_ball.preimage hι.continuous
  have hsm : ContDiffOn ℝ ∞ (fun u => Ft (Ψ (ι u))) (ι ⁻¹' Metric.ball (Φ₂ q0) ρ) :=
    (hFt.comp hΨ (fun q hq => (hΨ2 q hq).1)).comp hι.contDiffOn (fun u hu => hu)
  refine (cov_of_contDiffOn (t := r + k - 1) (D := Coordinates (r + k - 1)) (by simp) hO
    hsm).mono ?_
  rintro _ ⟨q, ⟨hqV, hqZ⟩, rfl⟩
  have hΦq : Φ₂ q = ι (P q) := by
    rw [hΦ₂def, hιdef]
    change (π (h q), P q) = (0, P q)
    rw [hZ0 q hqZ, ContinuousLinearMap.map_zero]
  obtain ⟨hb, hinv⟩ := hV1 q hqV
  rw [hΦq] at hb hinv
  refine ⟨P q, hb, ?_⟩
  change Ft (Ψ (ι (P q))) = Ft q
  rw [hinv]

/-- Finite order points lie on a hypersurface. -/
theorem cov_of_finite_order {r k m : ℕ} (Ω : Set (Coordinates r × Coordinates k))
    (hΩ : IsOpen Ω) (Ft : Coordinates r × Coordinates k → Coordinates m)
    (hFt : ContDiffOn ℝ ∞ Ft Ω) (Z' : Set (Coordinates r × Coordinates k)) (hZ : Z' ⊆ Ω)
    (l : ℕ) (q0 : Coordinates r × Coordinates k) (hq0 : q0 ∈ Z')
    (hne : iteratedFDeriv ℝ (l + 1) (Dv Ft) q0 ≠ 0)
    (hlow : ∀ q ∈ Z', iteratedFDeriv ℝ l (Dv Ft) q = 0) :
    ∃ V2, IsOpen V2 ∧ q0 ∈ V2 ∧ Cov (r + k - 1) (Ft '' (V2 ∩ Z')) := by
  have hJ : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ l (Dv Ft)) Ω := by
    intro q hq
    have h1 : ContDiffAt ℝ ∞ (Dv Ft) q := (contDiffOn_Dv hΩ hFt).contDiffAt (hΩ.mem_nhds hq)
    exact (h1.iteratedFDeriv_right (m := ∞) (i := l)
      (by exact_mod_cast le_top)).contDiffWithinAt
  have hJd : fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0 ≠ 0 := by
    intro h0
    apply hne
    have h1 := norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (f := Dv Ft) (x := q0) (n := l)
    have h3 : ‖fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0‖ = 0 := by
      rw [h0]
      exact ContinuousLinearMap.opNorm_zero
    have h2 : ‖iteratedFDeriv ℝ (l + 1) (Dv Ft) q0‖ = 0 := h1.symm.trans h3
    exact ContinuousMultilinearMap.opNorm_zero_iff.1 h2
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0 u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hJd (ContinuousLinearMap.ext hcon)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hu)
  have hq0Ω : q0 ∈ Ω := hZ hq0
  have hJq0 : HasFDerivAt (iteratedFDeriv ℝ l (Dv Ft))
      (fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0) q0 :=
    ((hJ.contDiffAt (hΩ.mem_nhds hq0Ω)).differentiableAt (by simp)).hasFDerivAt
  have hhd : HasFDerivAt (fun q => ℓ (iteratedFDeriv ℝ l (Dv Ft) q))
      (ℓ.comp (fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0)) q0 :=
    ℓ.hasFDerivAt.comp q0 hJq0
  refine cov_of_zero_set Ω hΩ Ft hFt (fun q => ℓ (iteratedFDeriv ℝ l (Dv Ft) q))
    (ℓ.contDiff.comp_contDiffOn hJ) q0 hq0Ω u ?_ Z' ?_
  · rw [hhd.fderiv]
    change ℓ (fderiv ℝ (iteratedFDeriv ℝ l (Dv Ft)) q0 u) ≠ 0
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hu
  · intro q hq
    rw [hlow q hq]
    exact ContinuousLinearMap.map_zero ℓ

lemma flat_fderiv {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set E} {Φ : E → X}
    (h : ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n Φ q = 0) :
    ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (fderiv ℝ Φ) q = 0 := by
  intro q hq n
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Φ) (x := q) (n := n)
  have h2 : ‖iteratedFDeriv ℝ (n + 1) Φ q‖ = 0 :=
    (norm_eq_zero (a := iteratedFDeriv ℝ (n + 1) Φ q)).2 (h q hq (n + 1))
  exact (norm_eq_zero (a := iteratedFDeriv ℝ n (fderiv ℝ Φ) q)).1 (h1.trans h2)

theorem flat_growth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (R : ℝ) (N : ℕ) :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : E → X), ContDiff ℝ ∞ Φ →
      (∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n Φ q = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q, Metric.infDist q K ≤ R → ‖Φ q‖ ≤ C * Metric.infDist q K ^ N := by
  induction N with
  | zero =>
    intro X _ _ Φ hΦ _
    obtain ⟨C, hC⟩ := (hK.cthickening (r := R)).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
    obtain ⟨p, hp, hpd⟩ := hK.exists_infDist_eq_dist hne q
    have hmem : q ∈ Metric.cthickening R K :=
      Metric.mem_cthickening_of_dist_le q p R K hp (by rw [← hpd]; exact hq)
    rw [pow_zero, mul_one]
    exact (hC q hmem).trans (le_max_left _ _)
  | succ N ih =>
    intro X _ _ Φ hΦ hflat
    obtain ⟨C, hC0, hC⟩ := ih (E →L[ℝ] X) (fderiv ℝ Φ) (hΦ.fderiv_right (m := ∞) (by simp))
      (flat_fderiv hflat)
    refine ⟨C, hC0, fun q hq => ?_⟩
    obtain ⟨p, hp, hpd⟩ := hK.exists_infDist_eq_dist hne q
    have hΦp : Φ p = 0 := by
      have h2 : ‖iteratedFDeriv ℝ 0 Φ p‖ = 0 :=
        (norm_eq_zero (a := iteratedFDeriv ℝ 0 Φ p)).2 (hflat p hp 0)
      rw [norm_iteratedFDeriv_zero] at h2
      exact norm_eq_zero.1 h2
    have hbound : ∀ x ∈ Metric.closedBall p (dist q p), ‖fderiv ℝ Φ x‖ ≤ C * dist q p ^ N := by
      intro x hx
      have h1 : Metric.infDist x K ≤ dist q p := (Metric.infDist_le_dist_of_mem hp).trans hx
      have h2 : dist q p ≤ R := by rw [← hpd]; exact hq
      refine (hC x (h1.trans h2)).trans ?_
      gcongr
      exact Metric.infDist_nonneg
    have key := (convex_closedBall p (dist q p)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Φ) (fun x _ => (hΦ.differentiable (by simp)).differentiableAt) hbound
      (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.2 le_rfl)
    rw [hΦp, sub_zero, ← dist_eq_norm, ← hpd] at key
    calc ‖Φ q‖ ≤ C * Metric.infDist q K ^ N * Metric.infDist q K := key
      _ = C * Metric.infDist q K ^ (N + 1) := by ring

theorem flat_growth_iter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (R : ℝ) (N : ℕ)
    (i : ℕ) :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : E → X), ContDiff ℝ ∞ Φ →
      (∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n Φ q = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q, Metric.infDist q K ≤ R →
        ‖iteratedFDeriv ℝ i Φ q‖ ≤ C * Metric.infDist q K ^ N := by
  induction i with
  | zero =>
    intro X _ _ Φ hΦ hflat
    obtain ⟨C, hC0, hC⟩ := flat_growth hK hne R N X Φ hΦ hflat
    exact ⟨C, hC0, fun q hq => by rw [norm_iteratedFDeriv_zero]; exact hC q hq⟩
  | succ i ih =>
    intro X _ _ Φ hΦ hflat
    obtain ⟨C, hC0, hC⟩ := ih (E →L[ℝ] X) (fderiv ℝ Φ) (hΦ.fderiv_right (m := ∞) (by simp))
      (flat_fderiv hflat)
    exact ⟨C, hC0, fun q hq => by rw [← norm_iteratedFDeriv_fderiv]; exact hC q hq⟩

/-- Derivative along the image of `ι`. -/
noncomputable def Dι {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : V →L[ℝ] E) (Φ : E → X) (q : E) : V →L[ℝ] X :=
  (fderiv ℝ Φ q).comp ι

/-- Increment along the image of `ι`. -/
noncomputable def Tι {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : V →L[ℝ] E) (Φ : E → X) (z : E × V) : X :=
  Φ (z.1 + ι z.2) - Φ z.1

section incr

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma contDiff_Dι (ι : V →L[ℝ] E) {Φ : E → X} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Dι ι Φ) :=
  (((ContinuousLinearMap.compL ℝ V E X).flip ι).contDiff).comp
    (hΦ.fderiv_right (m := ∞) (by simp))

lemma contDiff_Tι (ι : V →L[ℝ] E) {Φ : E → X} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Tι ι Φ) :=
  (hΦ.comp (contDiff_fst.add (ι.contDiff.comp contDiff_snd))).sub (hΦ.comp contDiff_fst)

lemma flat_Dι_fderiv (ι : V →L[ℝ] E) {Φ : E → X} (hΦ : ContDiff ℝ ∞ Φ) {K : Set E}
    (h : ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (Dι ι Φ) q = 0) :
    ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (Dι ι (fderiv ℝ Φ)) q = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : (E →L[ℝ] V →L[ℝ] X) →L[ℝ] (V →L[ℝ] E →L[ℝ] X), ∀ M, L M = M.flip :=
    ⟨((ContinuousLinearMap.flipₗᵢ ℝ E V X).toContinuousLinearEquiv :
      (E →L[ℝ] V →L[ℝ] X) →L[ℝ] (V →L[ℝ] E →L[ℝ] X)), fun M => rfl⟩
  have hfun : Dι ι (fderiv ℝ Φ) = L ∘ fderiv ℝ (Dι ι Φ) := by
    funext q
    have hd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) q) q :=
      ((hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hd2 : HasFDerivAt (Dι ι Φ)
        (((ContinuousLinearMap.compL ℝ V E X).flip ι).comp (fderiv ℝ (fderiv ℝ Φ) q)) q :=
      ((ContinuousLinearMap.compL ℝ V E X).flip ι).hasFDerivAt.comp q hd
    refine ContinuousLinearMap.ext (fun ν => ContinuousLinearMap.ext (fun w => ?_))
    have htwo : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hsymm := ((hΦ.contDiffAt (x := q)).of_le htwo).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; rfl) (ι ν) w
    rw [Function.comp_apply, hL]
    change fderiv ℝ (fderiv ℝ Φ) q (ι ν) w = (fderiv ℝ (Dι ι Φ) q).flip ν w
    rw [hd2.fderiv, hsymm]
    rfl
  intro q hq n
  have h1 := flat_fderiv h q hq n
  have h2 : ‖iteratedFDeriv ℝ n (fderiv ℝ (Dι ι Φ)) q‖ = 0 :=
    (norm_eq_zero (a := iteratedFDeriv ℝ n (fderiv ℝ (Dι ι Φ)) q)).2 h1
  rw [hfun]
  have hi : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hsm : ContDiff ℝ ∞ (fderiv ℝ (Dι ι Φ)) :=
    (contDiff_Dι ι hΦ).fderiv_right (m := ∞) (by simp)
  have h3 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
    (F := E →L[ℝ] V →L[ℝ] X) (G := V →L[ℝ] E →L[ℝ] X) L (f := fderiv ℝ (Dι ι Φ)) (x := q)
    hsm.contDiffAt hi
  rw [h2, mul_zero] at h3
  exact (norm_le_zero_iff (a := iteratedFDeriv ℝ n (L ∘ fderiv ℝ (Dι ι Φ)) q)).1 h3

lemma fderiv_Tι (ι : V →L[ℝ] E) {Φ : E → X} (hΦ : ContDiff ℝ ∞ Φ) (z : E × V) :
    fderiv ℝ (Tι ι Φ) z =
      (Tι ι (fderiv ℝ Φ) z).comp (ContinuousLinearMap.fst ℝ E V) +
        (Dι ι Φ (z.1 + ι z.2)).comp (ContinuousLinearMap.snd ℝ E V) := by
  have hdiff : ∀ x, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x =>
    (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hA : HasFDerivAt (fun z : E × V => z.1 + ι z.2)
      (ContinuousLinearMap.fst ℝ E V + ι.comp (ContinuousLinearMap.snd ℝ E V)) z :=
    hasFDerivAt_fst.add (ι.hasFDerivAt.comp z hasFDerivAt_snd)
  have h1 : HasFDerivAt (fun z : E × V => Φ (z.1 + ι z.2))
      ((fderiv ℝ Φ (z.1 + ι z.2)).comp
        (ContinuousLinearMap.fst ℝ E V + ι.comp (ContinuousLinearMap.snd ℝ E V))) z :=
    (hdiff (z.1 + ι z.2)).comp z hA
  have h2 : HasFDerivAt (fun z : E × V => Φ z.1)
      ((fderiv ℝ Φ z.1).comp (ContinuousLinearMap.fst ℝ E V)) z :=
    (hdiff z.1).comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (Tι ι Φ) _ z := h1.sub h2
  rw [h3.fderiv]
  refine ContinuousLinearMap.ext (fun x => ?_)
  simp only [Tι, Dι, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_add]
  abel

theorem Tι_bound [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (ι : V →L[ℝ] E) (hι : ∀ ν, ‖ι ν‖ ≤ ‖ν‖) (N : ℕ) (i : ℕ) :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : E → X), ContDiff ℝ ∞ Φ →
      (∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (Dι ι Φ) q = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : E × V,
        Metric.infDist z.1 K ≤ δ → ‖z.2‖ ≤ δ →
        ‖iteratedFDeriv ℝ i (Tι ι Φ) z‖ ≤ C * δ ^ N := by
  have hnear : ∀ δ : ℝ, ∀ z : E × V, Metric.infDist z.1 K ≤ δ → ∀ ν : V, ‖ν‖ ≤ δ →
      Metric.infDist (z.1 + ι ν) K ≤ 2 * δ := by
    intro δ z hz1 ν hν
    have h2 := Metric.infDist_le_infDist_add_dist (s := K) (x := z.1 + ι ν) (y := z.1)
    have h3 : dist (z.1 + ι ν) z.1 ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (hι ν).trans hν
    linarith
  induction i with
  | zero =>
    intro X _ _ Φ hΦ hflat
    obtain ⟨C, hC0, hC⟩ := flat_growth hK hne 2 N (V →L[ℝ] X) (Dι ι Φ) (contDiff_Dι ι hΦ) hflat
    refine ⟨C * 2 ^ N, by positivity, fun δ hδ hδ1 z hz1 hz2 => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hd : ∀ ν : V, HasFDerivAt (fun ν : V => Φ (z.1 + ι ν)) (Dι ι Φ (z.1 + ι ν)) ν := by
      intro ν
      have h1 : HasFDerivAt (fun ν : V => z.1 + ι ν) ι ν := ι.hasFDerivAt.const_add z.1
      exact ((hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := z.1 + ι ν)).comp ν h1
    have hbound : ∀ ν ∈ Metric.closedBall (0 : V) δ,
        ‖fderiv ℝ (fun ν : V => Φ (z.1 + ι ν)) ν‖ ≤ C * (2 * δ) ^ N := by
      intro ν hν
      rw [(hd ν).fderiv]
      have hν' : ‖ν‖ ≤ δ := by simpa using hν
      have h1 := hnear δ z hz1 ν hν'
      refine (hC _ (by linarith)).trans ?_
      gcongr
      exact Metric.infDist_nonneg
    have key := (convex_closedBall (0 : V) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun ν : V => Φ (z.1 + ι ν)) (fun ν _ => (hd ν).differentiableAt) hbound
      (Metric.mem_closedBall_self hδ.le)
      (by simpa using hz2 : z.2 ∈ Metric.closedBall (0 : V) δ)
    simp only [map_zero, add_zero, sub_zero] at key
    calc ‖Tι ι Φ z‖ ≤ C * (2 * δ) ^ N * ‖z.2‖ := key
      _ ≤ C * (2 * δ) ^ N * 1 := by gcongr; linarith
      _ = C * 2 ^ N * δ ^ N := by ring
  | succ i ih =>
    intro X _ _ Φ hΦ hflat
    obtain ⟨C1, hC10, hC1⟩ := ih (E →L[ℝ] X) (fderiv ℝ Φ)
      (hΦ.fderiv_right (m := ∞) (by simp)) (flat_Dι_fderiv ι hΦ hflat)
    obtain ⟨C2, hC20, hC2⟩ := flat_growth_iter hK hne 2 N i (V →L[ℝ] X) (Dι ι Φ)
      (contDiff_Dι ι hΦ) hflat
    obtain ⟨R0, hR0⟩ : ∃ R0 : (E →L[ℝ] X) →L[ℝ] (E × V →L[ℝ] X),
        ∀ M, R0 M = M.comp (ContinuousLinearMap.fst ℝ E V) :=
      ⟨(ContinuousLinearMap.compL ℝ (E × V) E X).flip (ContinuousLinearMap.fst ℝ E V),
        fun M => rfl⟩
    obtain ⟨R1, hR1⟩ : ∃ R1 : (V →L[ℝ] X) →L[ℝ] (E × V →L[ℝ] X),
        ∀ M, R1 M = M.comp (ContinuousLinearMap.snd ℝ E V) :=
      ⟨(ContinuousLinearMap.compL ℝ (E × V) V X).flip (ContinuousLinearMap.snd ℝ E V),
        fun M => rfl⟩
    obtain ⟨A1, hA1⟩ : ∃ A1 : E × V →L[ℝ] E, ∀ z, A1 z = z.1 + ι z.2 :=
      ⟨ContinuousLinearMap.fst ℝ E V + ι.comp (ContinuousLinearMap.snd ℝ E V), fun z => rfl⟩
    refine ⟨‖R0‖ * C1 + ‖R1‖ * (C2 * 2 ^ N * ‖A1‖ ^ i), by positivity,
      fun δ hδ hδ1 z hz1 hz2 => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (Tι ι Φ) = (R0 ∘ Tι ι (fderiv ℝ Φ)) + (R1 ∘ ((Dι ι Φ) ∘ A1)) := by
      funext z
      rw [fderiv_Tι ι hΦ z]
      simp only [Pi.add_apply, Function.comp_apply, hR0, hR1, hA1]
    have hT' : ContDiff ℝ ∞ (Tι ι (fderiv ℝ Φ)) :=
      contDiff_Tι ι (hΦ.fderiv_right (m := ∞) (by simp))
    have hDA : ContDiff ℝ ∞ ((Dι ι Φ) ∘ A1) := (contDiff_Dι ι hΦ).comp A1.contDiff
    have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [hfd, iteratedFDeriv_add_apply ((R0.contDiff.comp hT').contDiffAt.of_le hi)
      ((R1.contDiff.comp hDA).contDiffAt.of_le hi)]
    refine (norm_add_le _ _).trans ?_
    have e1 := R0.norm_iteratedFDeriv_comp_left (f := Tι ι (fderiv ℝ Φ)) (x := z)
      hT'.contDiffAt hi
    have e2 := R1.norm_iteratedFDeriv_comp_left (f := (Dι ι Φ) ∘ A1) (x := z)
      hDA.contDiffAt hi
    have e3 : ‖iteratedFDeriv ℝ i ((Dι ι Φ) ∘ A1) z‖ ≤
        ‖iteratedFDeriv ℝ i (Dι ι Φ) (A1 z)‖ * ‖A1‖ ^ i := by
      rw [A1.iteratedFDeriv_comp_right (contDiff_Dι ι hΦ) z hi]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp
    have e4 : ‖iteratedFDeriv ℝ i (Dι ι Φ) (A1 z)‖ ≤ C2 * (2 * δ) ^ N := by
      have h1 := hnear δ z hz1 z.2 hz2
      rw [hA1]
      refine (hC2 _ (by linarith)).trans ?_
      gcongr
      exact Metric.infDist_nonneg
    have e5 := hC1 δ hδ hδ1 z hz1 hz2
    calc ‖iteratedFDeriv ℝ i (R0 ∘ Tι ι (fderiv ℝ Φ)) z‖ +
          ‖iteratedFDeriv ℝ i (R1 ∘ ((Dι ι Φ) ∘ A1)) z‖
        ≤ ‖R0‖ * (C1 * δ ^ N) + ‖R1‖ * (C2 * (2 * δ) ^ N * ‖A1‖ ^ i) := by
          refine add_le_add (e1.trans ?_) (e2.trans ?_)
          · gcongr
          · gcongr
            exact e3.trans (by gcongr)
      _ = (‖R0‖ * C1 + ‖R1‖ * (C2 * 2 ^ N * ‖A1‖ ^ i)) * δ ^ N := by ring

end incr

/-- Finite nets of polynomial cardinality in a bounded set. -/
theorem exists_net {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (hS : Bornology.IsBounded S) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F : Finset E,
      (F.card : ℝ) ≤ C / δ ^ p ∧ ∀ x ∈ S, ∃ g ∈ F, ‖x - g‖ ≤ δ := by
  classical
  obtain ⟨d, e⟩ : ∃ d : ℕ, Nonempty (E ≃L[ℝ] (Fin d → ℝ)) :=
    ⟨Module.finrank ℝ E, ⟨(Module.finBasis ℝ E).equivFunL⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨M0, hM0⟩ := isBounded_iff_forall_norm_le.1 hS
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max M0 0 := ⟨_, rfl⟩
  have hM0' : 0 ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hM : ∀ x ∈ S, ‖x‖ ≤ M := fun x hx => by
    rw [hMdef]
    exact (hM0 x hx).trans (le_max_left _ _)
  obtain ⟨Le, hLedef⟩ : ∃ Le : ℝ, Le = ‖(e : E →L[ℝ] (Fin d → ℝ))‖ := ⟨_, rfl⟩
  obtain ⟨Ls, hLsdef⟩ : ∃ Ls : ℝ, Ls = ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1 := ⟨_, rfl⟩
  have hLe0 : 0 ≤ Le := by rw [hLedef]; exact norm_nonneg _
  have hLs0 : 0 < Ls := by
    rw [hLsdef]
    have := norm_nonneg (e.symm : (Fin d → ℝ) →L[ℝ] E)
    linarith
  have hLs1 : ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ ≤ Ls := by rw [hLsdef]; linarith
  refine ⟨(2 * (Le * M * Ls) + 5) ^ d, d, by positivity, fun δ hδ hδ1 => ?_⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / Ls := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = ⌈Le * M / η⌉₊ + 1 := ⟨_, rfl⟩
  have hn1 : Le * M / η ≤ (n : ℝ) - 1 := by
    rw [hndef]
    push_cast
    have := Nat.le_ceil (Le * M / η)
    linarith
  have hn2 : (n : ℝ) < Le * M / η + 2 := by
    rw [hndef]
    push_cast
    have := Nat.ceil_lt_add_one (a := Le * M / η) (by positivity)
    linarith
  refine ⟨(Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ : Fin d => (n : ℤ))).image
    (fun m : Fin d → ℤ => e.symm (fun i => η * (m i : ℝ))), ?_, ?_⟩
  · have hcard : ((Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ : Fin d => (n : ℤ))).card : ℝ) =
        (2 * (n : ℝ) + 1) ^ d := by
      rw [Pi.card_Icc]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [this]
      push_cast
      ring
    have h1 : (((Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ : Fin d => (n : ℤ))).image
        (fun m : Fin d → ℤ => e.symm (fun i => η * (m i : ℝ)))).card : ℝ) ≤
        (2 * (n : ℝ) + 1) ^ d := by
      rw [← hcard]
      exact_mod_cast Finset.card_image_le
    refine h1.trans ?_
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [le_div_iff₀ hδ]
    have h2 : Le * M / η = Le * M * Ls / δ := by
      rw [hηdef]
      field_simp
    rw [h2] at hn2
    have h3 : Le * M * Ls / δ * δ = Le * M * Ls := by field_simp
    have h4 : (n : ℝ) * δ < Le * M * Ls + 2 * δ := by
      have := mul_lt_mul_of_pos_right hn2 hδ
      rw [add_mul, h3] at this
      exact this
    nlinarith
  · intro x hx
    have hcoord : ∀ i, |e x i| ≤ Le * M := by
      intro i
      have h1 : ‖e x i‖ ≤ ‖e x‖ := norm_le_pi_norm (e x) i
      have h2 : ‖e x‖ ≤ Le * ‖x‖ := by
        rw [hLedef]
        exact (e : E →L[ℝ] (Fin d → ℝ)).le_opNorm x
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (h2.trans (by gcongr; exact hM x hx))
    refine ⟨e.symm (fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ)), ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨fun i => ⌊e x i / η⌋, ?_, rfl⟩
      rw [Finset.mem_Icc]
      have hb : ∀ i, |e x i / η| ≤ (n : ℝ) - 1 := by
        intro i
        rw [abs_div, abs_of_pos hη]
        exact (div_le_div_of_nonneg_right (hcoord i) hη.le).trans hn1
      constructor
      · intro i
        have h1 := (abs_le.1 (hb i)).1
        have h2 : ((-(n : ℤ) : ℤ) : ℝ) ≤ e x i / η := by
          push_cast
          linarith
        exact Int.le_floor.2 h2
      · intro i
        have h1 := (abs_le.1 (hb i)).2
        have h2 : ((⌊e x i / η⌋ : ℤ) : ℝ) ≤ e x i / η := Int.floor_le _
        have h3 : ((⌊e x i / η⌋ : ℤ) : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast h3
    · have h1 : x - e.symm (fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ)) =
          e.symm (e x - fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ)) := by
        rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
      rw [h1]
      have h2 : ‖e x - fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ)‖ ≤ η := by
        rw [pi_norm_le_iff_of_nonneg hη.le]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have h3 : ((⌊e x i / η⌋ : ℤ) : ℝ) ≤ e x i / η := Int.floor_le _
        have h4 : e x i / η < ((⌊e x i / η⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have h5 : e x i = η * (e x i / η) := by field_simp
        rw [abs_le]
        constructor <;> nlinarith
      have h3 := (e.symm : (Fin d → ℝ) →L[ℝ] E).le_opNorm
        (e x - fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ))
      have h4 : Ls * η = δ := by
        rw [hηdef]
        field_simp
      calc ‖e.symm (e x - fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ))‖
          ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ *
            ‖e x - fun i => η * ((⌊e x i / η⌋ : ℤ) : ℝ)‖ := h3
        _ ≤ Ls * η := by gcongr
        _ = δ := h4

/-- Uniform bounds for the derivatives of the standard smooth step. -/
theorem smoothTransition_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition u‖ ≤ C := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hcont : Continuous (fun u => iteratedFDeriv ℝ j Real.smoothTransition u) :=
    hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    refine ⟨1, zero_le_one, fun u => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  · refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact (hC u hu).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j Real.smoothTransition u = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu | hu
        · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hu] with y hy
            exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
          rfl
        · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hu] with y hy
            exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
          rfl
      rw [(norm_eq_zero (a := iteratedFDeriv ℝ j Real.smoothTransition u)).2 hzero]
      exact le_max_right _ _

/-- Cut-off functions near a compact set with polynomially bounded derivatives. -/
theorem exists_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (θ : ℝ → E → ℝ) (d : ℕ),
      (∀ δ, 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ (θ δ)) ∧
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ x, Metric.infDist x K ≤ δ → θ δ x = 1) ∧
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ x, 4 * δ < Metric.infDist x K → θ δ x = 0) ∧
      ∀ i : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ x,
        ‖iteratedFDeriv ℝ i (θ δ) x‖ ≤ A / δ ^ (d * i) := by
  classical
  obtain ⟨C, p, hC0, hnet⟩ := exists_net (Metric.cthickening 1 K) hK.cthickening.isBounded
  have hnet' : ∀ δ : ℝ, ∃ F : Finset E, 0 < δ → δ ≤ 1 →
      ((F.card : ℝ) ≤ C / δ ^ p ∧ ∀ x ∈ Metric.cthickening 1 K, ∃ g ∈ F, ‖x - g‖ ≤ δ) := by
    intro δ
    by_cases h : 0 < δ ∧ δ ≤ 1
    · obtain ⟨F, hF⟩ := hnet δ h.1 h.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose F hF using hnet'
  obtain ⟨β, hβin, hβout⟩ : ∃ β : ContDiffBump (0 : E), β.rIn = 1 ∧ β.rOut = 2 :=
    ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩
  have hβsm : ContDiff ℝ ∞ (β : E → ℝ) := β.contDiff
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → E → ℝ, ∀ δ, ψ δ = fun x =>
      ∑ g ∈ (F δ).filter (fun g => Metric.infDist g K ≤ 2 * δ), β (δ⁻¹ • (x - g)) :=
    ⟨_, fun _ => rfl⟩
  have hterm : ∀ (δ : ℝ) (g : E), ContDiff ℝ ∞ (fun x : E => β (δ⁻¹ • (x - g))) :=
    fun δ g => hβsm.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hψsm : ∀ δ, ContDiff ℝ ∞ (ψ δ) := by
    intro δ
    rw [hψdef]
    exact ContDiff.sum (fun g _ => hterm δ g)
  have hψval : ∀ δ x, ψ δ x =
      ∑ g ∈ (F δ).filter (fun g => Metric.infDist g K ≤ 2 * δ), β (δ⁻¹ • (x - g)) := by
    intro δ x
    rw [hψdef]
  have hSsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  refine ⟨fun δ => Real.smoothTransition ∘ ψ δ, p + 1, fun δ _ _ => hSsm.comp (hψsm δ),
    ?_, ?_, ?_⟩
  · intro δ hδ hδ1 x hx
    obtain ⟨q, hq, hqd⟩ := hK.exists_infDist_eq_dist hne x
    have hxS : x ∈ Metric.cthickening 1 K :=
      Metric.mem_cthickening_of_dist_le x q 1 K hq (by rw [← hqd]; linarith)
    obtain ⟨g, hgF, hg⟩ := (hF δ hδ hδ1).2 x hxS
    have hgK : Metric.infDist g K ≤ 2 * δ := by
      have h1 := Metric.infDist_le_infDist_add_dist (s := K) (x := g) (y := x)
      rw [dist_comm, dist_eq_norm] at h1
      linarith
    have hgmem : g ∈ (F δ).filter (fun g => Metric.infDist g K ≤ 2 * δ) :=
      Finset.mem_filter.2 ⟨hgF, hgK⟩
    have hone : β (δ⁻¹ • (x - g)) = 1 := by
      apply β.one_of_mem_closedBall
      rw [hβin, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        inv_mul_le_iff₀ hδ]
      linarith
    have hge : 1 ≤ ψ δ x := by
      rw [hψval]
      calc (1 : ℝ) = β (δ⁻¹ • (x - g)) := hone.symm
        _ ≤ _ := Finset.single_le_sum (f := fun g => β (δ⁻¹ • (x - g)))
          (fun g _ => β.nonneg) hgmem
    exact Real.smoothTransition.one_of_one_le hge
  · intro δ hδ hδ1 x hx
    have hval : ψ δ x = 0 := by
      rw [hψval]
      refine Finset.sum_eq_zero (fun g hg => ?_)
      have hgK := (Finset.mem_filter.1 hg).2
      apply β.zero_of_le_dist
      rw [hβout, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        le_inv_mul_iff₀ hδ]
      have h1 := Metric.infDist_le_infDist_add_dist (s := K) (x := x) (y := g)
      rw [dist_eq_norm] at h1
      linarith
    change Real.smoothTransition (ψ δ x) = 0
    rw [hval]
    exact Real.smoothTransition.zero
  · intro i
    choose Cs hCs0 hCs using smoothTransition_bound
    have hβB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j (β : E → ℝ) x‖ ≤ B := by
      intro j
      obtain ⟨B, hB⟩ := (hβsm.continuous_iteratedFDeriv (m := j)
        (by exact_mod_cast le_top)).bounded_above_of_compact_support
          (β.hasCompactSupport.iteratedFDeriv j)
      exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩
    choose Bβ hBβ0 hBβ using hβB
    obtain ⟨Cs', hCs'def⟩ : ∃ c : ℝ, c = ∑ j ∈ Finset.range (i + 1), Cs j := ⟨_, rfl⟩
    obtain ⟨Bs, hBsdef⟩ : ∃ c : ℝ, c = ∑ j ∈ Finset.range (i + 1), Bβ j := ⟨_, rfl⟩
    have hCs' : ∀ j ≤ i, Cs j ≤ Cs' := fun j hj => by
      rw [hCs'def]
      exact Finset.single_le_sum (f := Cs) (fun j _ => hCs0 j) (Finset.mem_range.2 (by omega))
    have hBs : ∀ j ≤ i, Bβ j ≤ Bs := fun j hj => by
      rw [hBsdef]
      exact Finset.single_le_sum (f := Bβ) (fun j _ => hBβ0 j) (Finset.mem_range.2 (by omega))
    have hBs0 : 0 ≤ Bs := by
      rw [hBsdef]
      exact Finset.sum_nonneg (fun j _ => hBβ0 j)
    have hCs'0 : 0 ≤ Cs' := by
      rw [hCs'def]
      exact Finset.sum_nonneg (fun j _ => hCs0 j)
    refine ⟨(i.factorial : ℝ) * Cs' * (1 + C * Bs) ^ i, by positivity, fun δ hδ hδ1 x => ?_⟩
    have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hDterm : ∀ (j : ℕ) (g : E) (y : E),
        ‖iteratedFDeriv ℝ j (fun x : E => β (δ⁻¹ • (x - g))) y‖ ≤ Bβ j / δ ^ j := by
      intro j g y
      have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have h1 : iteratedFDeriv ℝ j (fun x : E => β (δ⁻¹ • (x - g))) y =
          iteratedFDeriv ℝ j (fun z : E => β (δ⁻¹ • z)) (y - g) :=
        iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z : E => β (δ⁻¹ • z)) j g y
      have h2 := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := (β : E → ℝ)) (i := j) δ⁻¹
        (hβsm.of_le hj)
      rw [h1, h2, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hδ.le, inv_pow,
        inv_mul_eq_div]
      gcongr
      exact hBβ j _
    have hDψ : ∀ j : ℕ, ∀ y, ‖iteratedFDeriv ℝ j (ψ δ) y‖ ≤ C / δ ^ p * (Bβ j / δ ^ j) := by
      intro j y
      have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      rw [hψdef, iteratedFDeriv_fun_sum_apply (fun g _ => ((hterm δ g).of_le hj).contDiffAt)]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun g _ => hDterm j g y)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (((F δ).filter (fun g => Metric.infDist g K ≤ 2 * δ)).card : ℝ) ≤
          C / δ ^ p :=
        le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hF δ hδ hδ1).1
      have h0 : 0 ≤ Bβ j / δ ^ j := by
        have := hBβ0 j
        positivity
      gcongr
    have hD : ∀ j, 1 ≤ j → j ≤ i →
        ‖iteratedFDeriv ℝ j (ψ δ) x‖ ≤ ((1 + C * Bs) / δ ^ (p + 1)) ^ j := by
      intro j hj1 hji
      refine (hDψ j x).trans ?_
      rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_mul]
      have h4 : (1 : ℝ) ≤ 1 + C * Bs := by nlinarith [mul_nonneg hC0 hBs0]
      have h1 : C * Bβ j ≤ (1 + C * Bs) ^ j := by
        have h2 : C * Bβ j ≤ 1 + C * Bs := by
          nlinarith [mul_le_mul_of_nonneg_left (hBs j hji) hC0]
        exact h2.trans (le_self_pow₀ h4 (by omega))
      have h5 : p + j ≤ (p + 1) * j := by nlinarith [Nat.mul_le_mul_left p hj1]
      have h3 : δ ^ ((p + 1) * j) ≤ δ ^ (p + j) := pow_le_pow_of_le_one hδ.le hδ1 h5
      exact div_le_div₀ (by positivity) h1 (by positivity) h3
    have hCb : ∀ j, j ≤ i → ‖iteratedFDeriv ℝ j Real.smoothTransition (ψ δ x)‖ ≤ Cs' :=
      fun j hj => (hCs j _).trans (hCs' j hj)
    have key := norm_iteratedFDeriv_comp_le hSsm (hψsm δ) hi x hCb hD
    refine key.trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul]
    ring

/-- A smooth periodic profile with two plateaus. -/
theorem exists_profile : ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ x, 0 ≤ P x ∧ P x ≤ 1) ∧
    (∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ i P x‖ ≤ B) ∧
    (∀ (m : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 / 12 → P (m + s) = 0) ∧
    (∀ (m : ℕ) (s : ℝ), 1 / 4 ≤ s → s ≤ 1 / 3 → P (m + s) = 1) := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ,
      P = fun x => Real.smoothTransition (5 * Real.sin (2 * Real.pi * x) - 3) := ⟨_, rfl⟩
  have hP : ContDiff ℝ ∞ P := by
    rw [hPdef]
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub
        contDiff_const)
  have hshift : ∀ (m : ℕ) (s : ℝ),
      Real.sin (2 * Real.pi * (m + s)) = Real.sin (2 * Real.pi * s) := by
    intro m s
    rw [show 2 * Real.pi * ((m : ℝ) + s) = 2 * Real.pi * s + m * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ _
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hPdef]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro i
    have hcont : Continuous (fun x => iteratedFDeriv ℝ i P x) :=
      hP.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have hper : Function.Periodic (fun x => iteratedFDeriv ℝ i P x) 1 := by
      intro x
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := P) i (1 : ℝ) x
      have h2 : (fun z => P (z + 1)) = P := by
        funext z
        rw [hPdef]
        have h3 := hshift 1 z
        rw [Nat.cast_one, add_comm] at h3
        change Real.smoothTransition (5 * Real.sin (2 * Real.pi * (z + 1)) - 3) =
          Real.smoothTransition (5 * Real.sin (2 * Real.pi * z) - 3)
        rw [h3]
      rw [h2] at h1
      exact h1.symm
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (hper.isBounded_of_continuous one_ne_zero hcont)
    exact ⟨max C 0, le_max_right _ _, fun x => (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)⟩
  · intro m s hs0 hs1
    rw [hPdef]
    change Real.smoothTransition (5 * Real.sin (2 * Real.pi * (m + s)) - 3) = 0
    rw [hshift]
    apply Real.smoothTransition.zero_of_nonpos
    have h1 := Real.sin_le (x := 2 * Real.pi * s) (by positivity)
    have h2 : 2 * Real.pi * s ≤ Real.pi / 6 := by nlinarith
    linarith
  · intro m s hs0 hs1
    rw [hPdef]
    change Real.smoothTransition (5 * Real.sin (2 * Real.pi * (m + s)) - 3) = 1
    rw [hshift]
    apply Real.smoothTransition.one_of_one_le
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * s - Real.pi / 2)
    rw [Real.cos_sub_pi_div_two] at h1
    have h2 : 0 ≤ 2 * Real.pi * s - Real.pi / 2 := by nlinarith
    have h3 : 2 * Real.pi * s - Real.pi / 2 ≤ 0.525 := by nlinarith
    have h4 : (2 * Real.pi * s - Real.pi / 2) ^ 2 ≤ 0.525 ^ 2 := by gcongr
    norm_num at h4
    linarith

/-- A parameter realising a prescribed sequence of plateaus. -/
theorem exists_param_of_digits (P : ℝ → ℝ)
    (hP0 : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 / 12 → P (m + s) = 0)
    (hP1 : ∀ (m : ℕ) (s : ℝ), 1 / 4 ≤ s → s ≤ 1 / 3 → P (m + s) = 1)
    (b : ℕ → ℕ) (hb : ∀ l, b l ≤ 1) : ∃ t : ℝ, ∀ L : ℕ, P ((4 : ℝ) ^ L * t) = b L := by
  have hterm : ∀ L i : ℕ, (b (i + L) : ℝ) / 4 ^ (i + 1) ≤ 1 / 4 * (1 / 4) ^ i := by
    intro L i
    have h1 : (b (i + L) : ℝ) ≤ 1 := by exact_mod_cast hb _
    have h2 : (1 / 4 : ℝ) * (1 / 4) ^ i = 1 / 4 ^ (i + 1) := by
      rw [pow_succ, one_div_pow]
      field_simp
    rw [h2]
    gcongr
  have hgeo : HasSum (fun i : ℕ => (1 / 4 : ℝ) * (1 / 4) ^ i) (1 / 4 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : ∀ L, Summable (fun i : ℕ => (b (i + L) : ℝ) / 4 ^ (i + 1)) := by
    intro L
    exact Summable.of_nonneg_of_le (fun i => by positivity) (hterm L) hgeo.summable
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ L, T L = ∑' i : ℕ, (b (i + L) : ℝ) / 4 ^ (i + 1) :=
    ⟨_, fun _ => rfl⟩
  have hT0 : ∀ L, 0 ≤ T L := fun L => by
    rw [hT]
    exact tsum_nonneg (fun i => by positivity)
  have hT1 : ∀ L, T L ≤ 1 / 3 := by
    intro L
    rw [hT]
    refine (hasSum_le (hterm L) (hsum L).hasSum hgeo).trans (by norm_num)
  have hrec : ∀ L, T L = (b L : ℝ) / 4 + T (L + 1) / 4 := by
    intro L
    rw [hT, hT, (hsum L).tsum_eq_zero_add, ← tsum_div_const]
    congr 1
    · simp
    · congr 1
      funext i
      rw [show i + 1 + L = i + (L + 1) by ring, pow_succ (4 : ℝ) (i + 1), div_div]
  have hmain : ∀ L : ℕ, ∃ m : ℕ, (4 : ℝ) ^ L * T 0 = m + T L := by
    intro L
    induction L with
    | zero => exact ⟨0, by simp⟩
    | succ L ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨4 * m + b L, ?_⟩
      rw [pow_succ, mul_right_comm, hm, hrec L]
      push_cast
      ring
  refine ⟨T 0, fun L => ?_⟩
  obtain ⟨m, hm⟩ := hmain L
  rw [hm, hrec L]
  have h0 := hT0 (L + 1)
  have h1 := hT1 (L + 1)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb L) with h | h
  · rw [h]
    simp only [Nat.cast_zero, zero_div, zero_add]
    exact hP0 m _ (by positivity) (by linarith)
  · rw [h]
    simp only [Nat.cast_one]
    exact hP1 m _ (by linarith) (by linarith)

lemma sum_half_pow (N : ℕ) : ∑ n ∈ Finset.range N, (1 : ℝ) / 2 ^ (n + 1) = 1 - 1 / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Scalar components of the approximating curves. -/
noncomputable def gam (P : ℝ → ℝ) (k : ℕ) (ρ : ℝ) (N : ℕ) (c : Fin k) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (4 * ρ / 2 ^ (n + 1)) • P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t)

/-- The approximating curves. -/
noncomputable def Gam (P : ℝ → ℝ) (k : ℕ) (ρ : ℝ) (N : ℕ) (t : ℝ) : Coordinates k :=
  (∑ c : Fin k, gam P k ρ N c t • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) -
    ∑ c : Fin k, ρ • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)

lemma contDiff_gam {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ) (ρ : ℝ) (N : ℕ) (c : Fin k) :
    ContDiff ℝ ∞ (gam P k ρ N c) := by
  have : gam P k ρ N c = fun t => ∑ n ∈ Finset.range N,
      (4 * ρ / 2 ^ (n + 1)) • P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t) := rfl
  rw [this]
  exact ContDiff.sum (fun n _ => (hP.comp (contDiff_const_smul _)).const_smul _)

lemma contDiff_Gam {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ) (ρ : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (Gam P k ρ N) := by
  have : Gam P k ρ N = fun t =>
      (∑ c : Fin k, gam P k ρ N c t • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) -
      ∑ c : Fin k, ρ • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k) := rfl
  rw [this]
  exact (ContDiff.sum (fun c _ => (contDiff_gam hP k ρ N c).smul contDiff_const)).sub
    contDiff_const

lemma norm_iteratedFDeriv_gam_le {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : ℕ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, ‖iteratedFDeriv ℝ i P x‖ ≤ B) (N : ℕ) (c : Fin k)
    (t : ℝ) :
    ‖iteratedFDeriv ℝ i (gam P k ρ N c) t‖ ≤ 4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i := by
  have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hterm : ∀ n : ℕ, ContDiff ℝ ∞ (fun t : ℝ => P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t)) :=
    fun n => hP.comp (contDiff_const_smul _)
  have hfun : gam P k ρ N c = fun t => ∑ n ∈ Finset.range N,
      (4 * ρ / 2 ^ (n + 1)) • P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t) := rfl
  rw [hfun, iteratedFDeriv_fun_sum_apply
    (fun n _ => (((hterm n).const_smul _).of_le hi).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ n ∈ Finset.range N,
      ‖iteratedFDeriv ℝ i (fun t : ℝ => (4 * ρ / 2 ^ (n + 1)) •
        P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t)) t‖ ≤
      (4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i) * (1 / 2 ^ (n + 1)) := by
    intro n hn
    rw [iteratedFDeriv_const_smul_apply' ((hterm n).of_le hi).contDiffAt, norm_smul,
      iteratedFDeriv_comp_const_smul _ (hP.of_le hi), norm_smul, norm_pow]
    have hn' : n < N := Finset.mem_range.1 hn
    have h1 : ‖(4 : ℝ) ^ (k * n + (c : ℕ))‖ ≤ (4 : ℝ) ^ (k * N) := by
      rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hc : (c : ℕ) < k := c.2
      calc k * n + (c : ℕ) ≤ k * n + k := by omega
        _ = k * (n + 1) := by ring
        _ ≤ k * N := Nat.mul_le_mul_left k hn'
    have h2 : ‖(4 * ρ / 2 ^ (n + 1) : ℝ)‖ = 4 * ρ * (1 / 2 ^ (n + 1)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    rw [h2]
    calc 4 * ρ * (1 / 2 ^ (n + 1)) * (‖(4 : ℝ) ^ (k * n + (c : ℕ))‖ ^ i *
          ‖iteratedFDeriv ℝ i P ((4 : ℝ) ^ (k * n + (c : ℕ)) • t)‖)
        ≤ 4 * ρ * (1 / 2 ^ (n + 1)) * (((4 : ℝ) ^ (k * N)) ^ i * B) := by
          gcongr
          exact hB _
      _ = (4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i) * (1 / 2 ^ (n + 1)) := by ring
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, sum_half_pow]
  have h3 : (1 : ℝ) - 1 / 2 ^ N ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ N := by positivity
    linarith
  calc 4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i * (1 - 1 / 2 ^ N)
      ≤ 4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i * 1 := by gcongr
    _ = 4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i := by ring

lemma norm_iteratedFDeriv_Gam_le {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : ℕ) (hi1 : 1 ≤ i) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, ‖iteratedFDeriv ℝ i P x‖ ≤ B)
    (N : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (Gam P k ρ N) t‖ ≤ (k * (4 * ρ * B)) * ((4 : ℝ) ^ (k * N)) ^ i := by
  have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hcomp : ∀ c : Fin k, (fun t : ℝ => gam P k ρ N c t •
      (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) =
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) ∘ gam P k ρ N c := by
    intro c
    funext t
    rfl
  have hsm : ∀ c : Fin k, ContDiff ℝ ∞ (fun t : ℝ => gam P k ρ N c t •
      (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) :=
    fun c => (contDiff_gam hP k ρ N c).smul contDiff_const
  have hfun : Gam P k ρ N = (fun t =>
      ∑ c : Fin k, gam P k ρ N c t • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) -
      fun _ => ∑ c : Fin k, ρ • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k) := rfl
  rw [hfun, iteratedFDeriv_sub_apply
    (((ContDiff.sum (fun c _ => hsm c)).of_le hi).contDiffAt) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero,
    iteratedFDeriv_fun_sum_apply (fun c _ => ((hsm c).of_le hi).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ c ∈ (Finset.univ : Finset (Fin k)),
      ‖iteratedFDeriv ℝ i (fun t : ℝ => gam P k ρ N c t •
        (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)) t‖ ≤
      4 * ρ * B * ((4 : ℝ) ^ (k * N)) ^ i := by
    intro c _
    rw [hcomp c]
    refine ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)).norm_iteratedFDeriv_comp_left
        (contDiff_gam hP k ρ N c).contDiffAt hi).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, OrthonormalBasis.norm_eq_one, one_mul]
    exact norm_iteratedFDeriv_gam_le hP k ρ hρ i B hB0 hB N c t
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma Gam_sub {P : ℝ → ℝ} (k : ℕ) (ρ : ℝ) (N : ℕ) (t : ℝ) (v : Coordinates k) :
    Gam P k ρ N t - v = ∑ c : Fin k,
      (gam P k ρ N c t - ρ - v c) • (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k) := by
  have hv := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at hv
  conv_lhs => rw [← hv]
  simp only [Gam, sub_smul, Finset.sum_sub_distrib]

theorem exists_curve (k : ℕ) (hk : 0 < k) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Γ : ℕ → ℝ → Coordinates k,
      (∀ N, ContDiff ℝ ∞ (Γ N)) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ B : ℝ, 0 ≤ B ∧ ∀ N t,
        ‖iteratedFDeriv ℝ i (Γ N) t‖ ≤ B * ((4 : ℝ) ^ (k * N)) ^ i) ∧
      (∀ N t, ‖Γ (N + 1) t - Γ N t‖ ≤ k * (4 * ρ) / 2 ^ N) ∧
      (∀ v : Coordinates k, ‖v‖ ≤ ρ → ∃ t, ∀ N, ‖Γ N t - v‖ ≤ k * (4 * ρ) / 2 ^ N) := by
  obtain ⟨P, hP, hP01, hPB, hP0, hP1⟩ := exists_profile
  refine ⟨Gam P k ρ, fun N => contDiff_Gam hP k ρ N, ?_, ?_, ?_⟩
  · intro i hi1
    obtain ⟨B, hB0, hB⟩ := hPB i
    exact ⟨k * (4 * ρ * B), by positivity,
      fun N t => norm_iteratedFDeriv_Gam_le hP k ρ hρ i hi1 B hB0 hB N t⟩
  · intro N t
    have h1 : Gam P k ρ (N + 1) t - Gam P k ρ N t = ∑ c : Fin k,
        ((4 * ρ / 2 ^ (N + 1)) • P ((4 : ℝ) ^ (k * N + (c : ℕ)) • t)) •
          (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k) := by
      simp only [Gam, gam, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib]
      abel
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ c ∈ (Finset.univ : Finset (Fin k)),
        ‖((4 * ρ / 2 ^ (N + 1)) • P ((4 : ℝ) ^ (k * N + (c : ℕ)) • t)) •
          (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)‖ ≤ 4 * ρ / 2 ^ N := by
      intro c _
      rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, norm_smul,
        Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (hP01 _).1]
      have h2 := (hP01 ((4 : ℝ) ^ (k * N + (c : ℕ)) • t)).2
      have h3 : 4 * ρ / 2 ^ (N + 1) ≤ 4 * ρ / 2 ^ N := by
        gcongr
        · norm_num
        · omega
      calc 4 * ρ / 2 ^ (N + 1) * P ((4 : ℝ) ^ (k * N + (c : ℕ)) • t)
          ≤ 4 * ρ / 2 ^ (N + 1) * 1 := by gcongr
        _ ≤ 4 * ρ / 2 ^ N := by rw [mul_one]; exact h3
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · intro v hv
    have hx : ∀ c : Fin k, (v c + ρ) / (4 * ρ) ∈ Set.Ico (0 : ℝ) 1 := by
      intro c
      have h1 : ‖v c‖ ≤ ‖v‖ := PiLp.norm_apply_le v c
      rw [Real.norm_eq_abs] at h1
      have h2 := abs_le.1 (h1.trans hv)
      constructor
      · apply div_nonneg <;> linarith
      · rw [div_lt_one (by positivity)]
        linarith
    obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, ∀ l, b l =
        ((Real.digits ((v ⟨l % k, Nat.mod_lt l hk⟩ + ρ) / (4 * ρ)) 2 (l / k) : Fin 2) : ℕ) :=
      ⟨_, fun _ => rfl⟩
    have hb : ∀ l, b l ≤ 1 := by
      intro l
      rw [hbdef]
      have := (Real.digits ((v ⟨l % k, Nat.mod_lt l hk⟩ + ρ) / (4 * ρ)) 2 (l / k)).2
      omega
    obtain ⟨t, ht⟩ := exists_param_of_digits P hP0 hP1 b hb
    refine ⟨t, fun N => ?_⟩
    rw [Gam_sub]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ c ∈ (Finset.univ : Finset (Fin k)),
        ‖(gam P k ρ N c t - ρ - v c) •
          (EuclideanSpace.basisFun (Fin k) ℝ c : Coordinates k)‖ ≤ 4 * ρ / 2 ^ N := by
      intro c _
      rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
      have hg : gam P k ρ N c t = 4 * ρ * ∑ n ∈ Finset.range N,
          Real.ofDigitsTerm (Real.digits ((v c + ρ) / (4 * ρ)) 2) n := by
        rw [gam, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have hmod : (k * n + (c : ℕ)) % k = c := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hdiv : (k * n + (c : ℕ)) / k = n := by
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hcc : (⟨(k * n + (c : ℕ)) % k, Nat.mod_lt _ hk⟩ : Fin k) = c := Fin.ext hmod
        rw [smul_eq_mul, smul_eq_mul, ht, hbdef, hcc, hdiv, Real.ofDigitsTerm]
        push_cast
        field_simp
      have h1 := Real.le_sum_ofDigitsTerm_digits (b := 2) (hx c) N
      have h2 := Real.sum_ofDigitsTerm_digits_le (b := 2) (hx c) N
      have h3 : 4 * ρ * ((v c + ρ) / (4 * ρ)) = v c + ρ := by field_simp
      have h4 : ((2 : ℕ) : ℝ)⁻¹ ^ N = 1 / 2 ^ N := by
        rw [inv_pow]
        simp
      rw [h4] at h1
      rw [hg, abs_le]
      have h5 : 4 * ρ * (1 / 2 ^ N) = 4 * ρ / 2 ^ N := by ring
      have h6 : 0 ≤ 4 * ρ / 2 ^ N := by positivity
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * ρ)]
      · nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * ρ)]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ) (hj : 1 ≤ j) (x : E) :
    ‖iteratedFDeriv ℝ j (L : E → F) x‖ ≤ ‖L‖ := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (L : E → F) = fun _ => L := by
    funext y
    exact L.fderiv
  rw [hfd]
  rcases Nat.eq_zero_or_pos j' with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
  · have hzero : iteratedFDeriv ℝ j' (fun _ : E => L) x = 0 := by
      rw [iteratedFDeriv_const_of_ne (by omega)]
      rfl
    rw [(norm_eq_zero (a := iteratedFDeriv ℝ j' (fun _ : E => L) x)).2 hzero]
    exact norm_nonneg _

theorem cut_incr_bound {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (ι : V →L[ℝ] E)
    (hι : ∀ ν, ‖ι ν‖ ≤ ‖ν‖) (Φ : E → X) (hΦ : ContDiff ℝ ∞ Φ)
    (hflat : ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (Dι ι Φ) q = 0)
    (θ : ℝ → E → ℝ) (d : ℕ)
    (hθsm : ∀ δ, 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ (θ δ))
    (hθ0 : ∀ δ, 0 < δ → δ ≤ 1 → ∀ x, 4 * δ < Metric.infDist x K → θ δ x = 0)
    (hθB : ∀ i : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ i (θ δ) x‖ ≤ A / δ ^ (d * i))
    (i M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → 4 * δ ≤ 1 → ∀ z : E × V, ‖z.2‖ ≤ δ →
      ‖iteratedFDeriv ℝ i (fun z : E × V => θ δ z.1 • Tι ι Φ z) z‖ ≤ C * δ ^ M := by
  choose A hA0 hA using hθB
  choose CT hCT0 hCT using (fun j => Tι_bound hK hne ι hι (M + d * i) j X Φ hΦ hflat)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * A j * (CT (i - j) * 4 ^ (M + d * i)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have h1 := hA0 j
    have h2 := hCT0 (i - j)
    positivity
  refine ⟨C, hC0, ?_⟩
  intro δ hδ h4δ z hz2
  have hδ1 : δ ≤ 1 := by linarith
  have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  by_cases hnear : Metric.infDist z.1 K ≤ 4 * δ
  · have hf : ContDiff ℝ ∞ (fun z : E × V => θ δ z.1) := (hθsm δ hδ hδ1).comp contDiff_fst
    have key := norm_iteratedFDeriv_smul_le hf (contDiff_Tι ι hΦ) z hi
    refine key.trans ?_
    rw [hCdef, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hji : j ≤ i := by
      have := Finset.mem_range.1 hj
      omega
    have hj' : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 : ‖iteratedFDeriv ℝ j (fun z : E × V => θ δ z.1) z‖ ≤ A j / δ ^ (d * j) := by
      have h1 := (ContinuousLinearMap.fst ℝ E V).iteratedFDeriv_comp_right
        (hθsm δ hδ hδ1) z hj'
      have h2 : (fun z : E × V => θ δ z.1) = θ δ ∘ (ContinuousLinearMap.fst ℝ E V) := rfl
      rw [h2, h1]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have h3 : ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ E V‖ ≤ 1 := by
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
      have h4 := hA j δ hδ hδ1 (ContinuousLinearMap.fst ℝ E V z)
      have h5 : 0 ≤ A j / δ ^ (d * j) := by
        have := hA0 j
        positivity
      calc _ ≤ A j / δ ^ (d * j) * 1 :=
            mul_le_mul h4 h3 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) h5
        _ = _ := mul_one _
    have e2 : ‖iteratedFDeriv ℝ (i - j) (Tι ι Φ) z‖ ≤ CT (i - j) * (4 * δ) ^ (M + d * i) :=
      hCT (i - j) (4 * δ) (by linarith) h4δ z hnear (by linarith)
    have e3 : A j / δ ^ (d * j) * (CT (i - j) * (4 * δ) ^ (M + d * i)) ≤
        A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M := by
      have h5 : δ ^ (d * i) ≤ δ ^ (d * j) :=
        pow_le_pow_of_le_one hδ.le hδ1 (Nat.mul_le_mul_left d hji)
      have h6 : 0 < δ ^ (d * j) := by positivity
      have h7 : 0 ≤ A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M := by
        have h1 := hA0 j
        have h2 := hCT0 (i - j)
        positivity
      have h8 : δ ^ (d * i) / δ ^ (d * j) ≤ 1 := (div_le_one h6).2 h5
      calc A j / δ ^ (d * j) * (CT (i - j) * (4 * δ) ^ (M + d * i))
          = (A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M) * (δ ^ (d * i) / δ ^ (d * j)) := by
            rw [mul_pow, pow_add δ M (d * i)]
            ring
        _ ≤ (A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M) * 1 :=
            mul_le_mul_of_nonneg_left h8 h7
        _ = _ := mul_one _
    have h9 : (0 : ℝ) ≤ (i.choose j : ℝ) := by positivity
    have h10 : 0 ≤ A j / δ ^ (d * j) := by
      have := hA0 j
      positivity
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z : E × V => θ δ z.1) z‖ *
          ‖iteratedFDeriv ℝ (i - j) (Tι ι Φ) z‖
        ≤ (i.choose j : ℝ) * (A j / δ ^ (d * j)) *
          (CT (i - j) * (4 * δ) ^ (M + d * i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 h9) e2 (norm_nonneg _)
            (mul_nonneg h9 h10)
      _ = (i.choose j : ℝ) * (A j / δ ^ (d * j) * (CT (i - j) * (4 * δ) ^ (M + d * i))) := by
          ring
      _ ≤ (i.choose j : ℝ) * (A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M) :=
          mul_le_mul_of_nonneg_left e3 h9
      _ = (i.choose j : ℝ) * A j * (CT (i - j) * 4 ^ (M + d * i)) * δ ^ M := by ring
  · have hopen : IsOpen {z : E × V | 4 * δ < Metric.infDist z.1 K} :=
      isOpen_lt continuous_const ((Metric.continuous_infDist_pt K).comp continuous_fst)
    have hev : (fun z : E × V => θ δ z.1 • Tι ι Φ z) =ᶠ[nhds z] fun _ => (0 : X) := by
      filter_upwards [hopen.mem_nhds (not_le.1 hnear)] with z' hz'
      rw [hθ0 δ hδ hδ1 z'.1 hz', zero_smul]
    have hzero : iteratedFDeriv ℝ i (fun z : E × V => θ δ z.1 • Tι ι Φ z) z = 0 := by
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
      rfl
    rw [(norm_eq_zero (a := iteratedFDeriv ℝ i (fun z : E × V => θ δ z.1 • Tι ι Φ z) z)).2
      hzero]
    exact mul_nonneg hC0 (pow_nonneg hδ.le _)

/-- The parameter maps. -/
noncomputable def Lam {r k : ℕ} (Γ : ℕ → ℝ → Coordinates k) (n : ℕ) (p : Coordinates r × ℝ) :
    (Coordinates r × Coordinates k) × Coordinates k :=
  ((p.1, Γ n p.2), Γ (n + 1) p.2 - Γ n p.2)

lemma contDiff_Lam {r k : ℕ} (Γ : ℕ → ℝ → Coordinates k) (hΓ : ∀ N, ContDiff ℝ ∞ (Γ N))
    (n : ℕ) : ContDiff ℝ ∞ (Lam (r := r) Γ n) :=
  (contDiff_fst.prodMk ((hΓ n).comp contDiff_snd)).prodMk
    (((hΓ (n + 1)).comp contDiff_snd).sub ((hΓ n).comp contDiff_snd))

theorem Lam_bound (r k : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (Γ : ℕ → ℝ → Coordinates k),
    (∀ N, ContDiff ℝ ∞ (Γ N)) → ∀ (n j : ℕ) (B D0 : ℝ), 0 ≤ B → 1 ≤ D0 → 1 ≤ j →
      (∀ t, ‖iteratedFDeriv ℝ j (Γ n) t‖ ≤ B * D0 ^ j) →
      (∀ t, ‖iteratedFDeriv ℝ j (Γ (n + 1)) t‖ ≤ B * D0 ^ j) →
      ∀ p, ‖iteratedFDeriv ℝ j (Lam (r := r) Γ n) p‖ ≤ (c * (1 + B) * D0) ^ j := by
  obtain ⟨Lin, hLin⟩ : ∃ Lin : Coordinates r × ℝ →L[ℝ]
      (Coordinates r × Coordinates k) × Coordinates k, ∀ p, Lin p = ((p.1, 0), 0) :=
    ⟨((ContinuousLinearMap.inl ℝ (Coordinates r × Coordinates k) (Coordinates k)).comp
      (ContinuousLinearMap.inl ℝ (Coordinates r) (Coordinates k))).comp
        (ContinuousLinearMap.fst ℝ (Coordinates r) ℝ), fun p => rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Coordinates k →L[ℝ]
      (Coordinates r × Coordinates k) × Coordinates k, ∀ v, Q0 v = ((0, v), -v) :=
    ⟨(ContinuousLinearMap.inl ℝ (Coordinates r × Coordinates k) (Coordinates k)).comp
      (ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k)) -
        ContinuousLinearMap.inr ℝ (Coordinates r × Coordinates k) (Coordinates k),
      fun v => by simp⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Coordinates k →L[ℝ]
      (Coordinates r × Coordinates k) × Coordinates k, ∀ v, Q1 v = ((0, 0), v) :=
    ⟨ContinuousLinearMap.inr ℝ (Coordinates r × Coordinates k) (Coordinates k), fun v => rfl⟩
  obtain ⟨S, hS, hSn⟩ : ∃ S : Coordinates r × ℝ →L[ℝ] ℝ, (∀ p, S p = p.2) ∧ ‖S‖ ≤ 1 :=
    ⟨ContinuousLinearMap.snd ℝ (Coordinates r) ℝ, fun p => rfl,
      ContinuousLinearMap.norm_snd_le _ _ _⟩
  have ha := norm_nonneg Lin
  have hq0 := norm_nonneg Q0
  have hq1 := norm_nonneg Q1
  refine ⟨1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖, by linarith, ?_⟩
  intro Γ hΓ n j B D0 hB0 hD0 hj hn hn1 p
  have hfun : Lam (r := r) Γ n = (Lin : Coordinates r × ℝ →
      (Coordinates r × Coordinates k) × Coordinates k) +
      ((Q0 ∘ (Γ n ∘ S)) + (Q1 ∘ (Γ (n + 1) ∘ S))) := by
    funext p
    simp only [Lam, Pi.add_apply, Function.comp_apply, hLin, hQ0, hQ1, hS]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
    · simp [sub_eq_neg_add]
  have hj' : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have c1 : ContDiff ℝ ∞ (Γ n ∘ S) := (hΓ n).comp S.contDiff
  have c2 : ContDiff ℝ ∞ (Γ (n + 1) ∘ S) := (hΓ (n + 1)).comp S.contDiff
  have d1 : ContDiff ℝ ∞ (Q0 ∘ (Γ n ∘ S)) := Q0.contDiff.comp c1
  have d2 : ContDiff ℝ ∞ (Q1 ∘ (Γ (n + 1) ∘ S)) := Q1.contDiff.comp c2
  have d12 : ContDiff ℝ ∞ ((Q0 ∘ (Γ n ∘ S)) + (Q1 ∘ (Γ (n + 1) ∘ S))) := d1.add d2
  rw [hfun, iteratedFDeriv_add_apply (Lin.contDiff.of_le hj').contDiffAt
    (d12.of_le hj').contDiffAt,
    iteratedFDeriv_add_apply (d1.of_le hj').contDiffAt (d2.of_le hj').contDiffAt]
  have hcomp : ∀ (Γ' : ℝ → Coordinates k), ContDiff ℝ ∞ Γ' →
      (∀ t, ‖iteratedFDeriv ℝ j Γ' t‖ ≤ B * D0 ^ j) →
      ‖iteratedFDeriv ℝ j (Γ' ∘ S) p‖ ≤ B * D0 ^ j := by
    intro Γ' hΓ' hb
    rw [S.iteratedFDeriv_comp_right hΓ' p hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h3 : ∏ _i : Fin j, ‖S‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) hSn
    calc _ ≤ B * D0 ^ j * 1 :=
          mul_le_mul (hb _) h3 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := mul_one _
  have e1 : ‖iteratedFDeriv ℝ j (Q0 ∘ (Γ n ∘ S)) p‖ ≤ ‖Q0‖ * (B * D0 ^ j) :=
    (Q0.norm_iteratedFDeriv_comp_left c1.contDiffAt hj').trans
      (mul_le_mul_of_nonneg_left (hcomp _ (hΓ n) hn) hq0)
  have e2 : ‖iteratedFDeriv ℝ j (Q1 ∘ (Γ (n + 1) ∘ S)) p‖ ≤ ‖Q1‖ * (B * D0 ^ j) :=
    (Q1.norm_iteratedFDeriv_comp_left c2.contDiffAt hj').trans
      (mul_le_mul_of_nonneg_left (hcomp _ (hΓ (n + 1)) hn1) hq1)
  have e0 := norm_iteratedFDeriv_clm_le Lin j hj p
  have hX : 1 ≤ D0 ^ j := one_le_pow₀ hD0
  have hX0 : 0 ≤ D0 ^ j := by linarith
  have hc1 : 1 ≤ (1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B) := by nlinarith
  have h1 : (1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B) ≤
      ((1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B)) ^ j := le_self_pow₀ hc1 (by omega)
  calc ‖iteratedFDeriv ℝ j (Lin : Coordinates r × ℝ →
        (Coordinates r × Coordinates k) × Coordinates k) p +
        (iteratedFDeriv ℝ j (Q0 ∘ (Γ n ∘ S)) p + iteratedFDeriv ℝ j (Q1 ∘ (Γ (n + 1) ∘ S)) p)‖
      ≤ ‖Lin‖ + (‖Q0‖ * (B * D0 ^ j) + ‖Q1‖ * (B * D0 ^ j)) :=
        (norm_add_le _ _).trans (add_le_add e0 ((norm_add_le _ _).trans (add_le_add e1 e2)))
    _ ≤ (1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B) * D0 ^ j := by
        nlinarith [mul_nonneg ha (sub_nonneg.2 hX), mul_nonneg hq0 hX0, mul_nonneg hq1 hX0,
          mul_nonneg hB0 hX0, mul_nonneg (mul_nonneg hB0 ha) hX0]
    _ ≤ ((1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B)) ^ j * D0 ^ j :=
        mul_le_mul_of_nonneg_right h1 hX0
    _ = ((1 + ‖Lin‖ + ‖Q0‖ + ‖Q1‖) * (1 + B) * D0) ^ j := (mul_pow _ _ _).symm

/-- The extension theorem: a smooth map hitting all values of `H` on the flat set. -/
theorem flat_extension {r k m : ℕ} (hk : 0 < k)
    (H : Coordinates r × Coordinates k → Coordinates m) (hH : ContDiff ℝ ∞ H)
    (K : Set (Coordinates r × Coordinates k)) (hK : IsCompact K) (hne : K.Nonempty)
    (hflat : ∀ q ∈ K, ∀ l, iteratedFDeriv ℝ l (Dv H) q = 0) :
    ∃ G : Coordinates r × ℝ → Coordinates m, ContDiff ℝ ∞ G ∧
      ∀ q ∈ K, ∃ t, G (q.1, t) = H q := by
  obtain ⟨ι, hιdef⟩ : ∃ ι : Coordinates k →L[ℝ] Coordinates r × Coordinates k,
      ι = ContinuousLinearMap.inr ℝ (Coordinates r) (Coordinates k) := ⟨_, rfl⟩
  have hιv : ∀ ν, ι ν = (0, ν) := fun ν => by
    rw [hιdef]
    rfl
  have hι : ∀ ν, ‖ι ν‖ ≤ ‖ν‖ := fun ν => by
    rw [hιv, Prod.norm_def]
    simp
  have hflat' : ∀ q ∈ K, ∀ n, iteratedFDeriv ℝ n (Dι ι H) q = 0 := by
    rw [hιdef]
    exact hflat
  obtain ⟨R0, hR0⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = max R0 0 + 1 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    have := le_max_right R0 0
    linarith
  have hKρ : ∀ q ∈ K, ‖q.2‖ ≤ ρ := fun q hq => by
    have h1 := norm_snd_le q
    have h2 := hR0 q hq
    have h3 := le_max_left R0 0
    rw [hρdef]
    linarith
  obtain ⟨Γ0, hΓ0sm, hΓ0B, hΓ0inc, hΓ0hit⟩ := exists_curve k hk ρ hρ
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, (k : ℝ) * (4 * ρ) * 4 < 2 ^ N0 :=
    pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℕ → ℝ → Coordinates k, ∀ n, Γ n = Γ0 (n + N0) :=
    ⟨_, fun _ => rfl⟩
  have hΓsm : ∀ n, ContDiff ℝ ∞ (Γ n) := fun n => by
    rw [hΓdef]
    exact hΓ0sm _
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, ∀ n, δ n = 1 / 4 / 2 ^ n := ⟨_, fun _ => rfl⟩
  have hδeq : ∀ n, δ n = 1 / 4 * (1 / 2) ^ n := fun n => by
    rw [hδdef, one_div_pow]
    ring
  have hδ0 : ∀ n, 0 < δ n := fun n => by
    rw [hδdef]
    positivity
  have hpow1 : ∀ n : ℕ, ((1 : ℝ) / 2) ^ n ≤ 1 := fun n =>
    pow_le_one₀ (by norm_num) (by norm_num)
  have hδ4 : ∀ n, 4 * δ n ≤ 1 := fun n => by
    rw [hδeq]
    have := hpow1 n
    linarith
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => by
    have := hδ4 n
    have := hδ0 n
    linarith
  have hscale : ∀ n : ℕ, (k : ℝ) * (4 * ρ) / 2 ^ (n + N0) ≤ δ n := by
    intro n
    have h1 : (k : ℝ) * (4 * ρ) / 2 ^ N0 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (k : ℝ) * (4 * ρ) / 2 ^ (n + N0) = (k : ℝ) * (4 * ρ) / 2 ^ N0 / 2 ^ n := by
          rw [pow_add, mul_comm ((2 : ℝ) ^ n), ← div_div]
      _ ≤ 1 / 4 / 2 ^ n := by gcongr
      _ = δ n := (hδdef n).symm
  have hinc : ∀ n t, ‖Γ (n + 1) t - Γ n t‖ ≤ δ n := fun n t => by
    rw [hΓdef, hΓdef, show n + 1 + N0 = n + N0 + 1 by ring]
    exact (hΓ0inc (n + N0) t).trans (hscale n)
  have hhit : ∀ q ∈ K, ∃ t, ∀ n, ‖Γ n t - q.2‖ ≤ δ n := fun q hq => by
    obtain ⟨t, ht⟩ := hΓ0hit q.2 (hKρ q hq)
    exact ⟨t, fun n => by rw [hΓdef]; exact (ht (n + N0)).trans (hscale n)⟩
  have hΓB' : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (1 ≤ j → ∀ n t,
      ‖iteratedFDeriv ℝ j (Γ n) t‖ ≤ B * ((4 : ℝ) ^ (k * n)) ^ j) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨B, hB0, hB⟩ := hΓ0B j hj
      refine ⟨B * ((4 : ℝ) ^ (k * N0)) ^ j, by positivity, fun _ n t => ?_⟩
      rw [hΓdef]
      refine (hB (n + N0) t).trans (le_of_eq ?_)
      rw [mul_add, pow_add, mul_pow]
      ring
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose BΓ hBΓ0 hBΓ using hΓB'
  obtain ⟨θ, d, hθsm, hθ1, hθ0, hθB⟩ := exists_cutoff K hK hne
  obtain ⟨cL, hcL1, hLam⟩ := Lam_bound r k
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → (Coordinates r × Coordinates k) × Coordinates k →
      Coordinates m, ∀ n, g n = fun z => θ (δ n) z.1 • Tι ι H z := ⟨_, fun _ => rfl⟩
  have hgsm : ∀ n, ContDiff ℝ ∞ (g n) := fun n => by
    rw [hgdef]
    exact ((hθsm (δ n) (hδ0 n) (hδ1 n)).comp contDiff_fst).smul (contDiff_Tι ι hH)
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → Coordinates r × ℝ → Coordinates m,
      ∀ n, u n = g n ∘ Lam Γ n := ⟨_, fun _ => rfl⟩
  have husm : ∀ n, ContDiff ℝ ∞ (u n) := fun n => by
    rw [hudef]
    exact (hgsm n).comp (contDiff_Lam Γ hΓsm n)
  have huval : ∀ n p, u n p =
      θ (δ n) (p.1, Γ n p.2) • (H (p.1, Γ (n + 1) p.2) - H (p.1, Γ n p.2)) := by
    intro n p
    have e1 : u n p = g n (Lam Γ n p) := by
      rw [hudef]
      rfl
    have e2 : g n (Lam Γ n p) = θ (δ n) (Lam Γ n p).1 • Tι ι H (Lam Γ n p) := by
      rw [hgdef]
    rw [e1, e2]
    change θ (δ n) (p.1, Γ n p.2) •
      (H ((p.1, Γ n p.2) + ι (Γ (n + 1) p.2 - Γ n p.2)) - H (p.1, Γ n p.2)) = _
    rw [hιv, Prod.mk_add_mk, add_zero, add_sub_cancel]
  have hbound : ∀ i : ℕ, ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ n p,
      ‖iteratedFDeriv ℝ i (u n) p‖ ≤ Cst * (1 / 2) ^ n := by
    intro i
    have hi : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    choose Cg hCg0 hCg using (fun j => cut_incr_bound hK hne ι hι H hH hflat' θ d hθsm hθ0 hθB
      j (2 * k * i + 1))
    obtain ⟨Cs, hCsdef⟩ : ∃ c : ℝ, c = ∑ j ∈ Finset.range (i + 1), Cg j := ⟨_, rfl⟩
    obtain ⟨Bs, hBsdef⟩ : ∃ c : ℝ, c = ∑ j ∈ Finset.range (i + 1), BΓ j := ⟨_, rfl⟩
    have hCs : ∀ j ≤ i, Cg j ≤ Cs := fun j hj => by
      rw [hCsdef]
      exact Finset.single_le_sum (f := Cg) (fun j _ => hCg0 j) (Finset.mem_range.2 (by omega))
    have hBs : ∀ j ≤ i, BΓ j ≤ Bs := fun j hj => by
      rw [hBsdef]
      exact Finset.single_le_sum (f := BΓ) (fun j _ => hBΓ0 j) (Finset.mem_range.2 (by omega))
    have hBs0 : 0 ≤ Bs := by
      rw [hBsdef]
      exact Finset.sum_nonneg (fun j _ => hBΓ0 j)
    have hCs0 : 0 ≤ Cs := by
      rw [hCsdef]
      exact Finset.sum_nonneg (fun j _ => hCg0 j)
    have hcc : 0 ≤ cL * (1 + Bs) := by nlinarith
    refine ⟨(i.factorial : ℝ) * Cs * (cL * (1 + Bs) * (4 : ℝ) ^ k) ^ i, by positivity,
      fun n p => ?_⟩
    have hC : ∀ j, j ≤ i →
        ‖iteratedFDeriv ℝ j (g n) (Lam Γ n p)‖ ≤ Cs * δ n ^ (2 * k * i + 1) := by
      intro j hj
      have h1 := hCg j (δ n) (hδ0 n) (hδ4 n) (Lam Γ n p) (hinc n p.2)
      rw [hgdef]
      exact h1.trans (mul_le_mul_of_nonneg_right (hCs j hj) (pow_nonneg (hδ0 n).le _))
    have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j (Lam (r := r) Γ n) p‖ ≤
        (cL * (1 + Bs) * (4 : ℝ) ^ (k * (n + 1))) ^ j := by
      intro j hj1 hji
      have hmono : ((4 : ℝ) ^ (k * n)) ^ j ≤ ((4 : ℝ) ^ (k * (n + 1))) ^ j := by
        gcongr
        · norm_num
        · omega
      refine hLam Γ hΓsm n j Bs ((4 : ℝ) ^ (k * (n + 1))) hBs0
        (one_le_pow₀ (by norm_num)) hj1 ?_ ?_ p
      · intro t
        refine (hBΓ j hj1 n t).trans ?_
        exact mul_le_mul (hBs j hji) hmono (by positivity) hBs0
      · intro t
        refine (hBΓ j hj1 (n + 1) t).trans ?_
        exact mul_le_mul_of_nonneg_right (hBs j hji) (by positivity)
    have key := norm_iteratedFDeriv_comp_le (hgsm n) (contDiff_Lam Γ hΓsm n) hi p hC hD
    rw [hudef]
    refine key.trans ?_
    have hX : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : δ n ≤ 1 / 2 ^ n := by
      rw [hδeq, one_div_pow]
      have : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
      linarith
    have h2 : δ n ^ (2 * k * i + 1) ≤ (1 / 2 ^ n) ^ (2 * k * i + 1) :=
      pow_le_pow_left₀ (hδ0 n).le h1 _
    have h3 : ((4 : ℝ) ^ (k * (n + 1))) ^ i = ((4 : ℝ) ^ k) ^ i * ((2 : ℝ) ^ n) ^ (2 * k * i) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      simp only [← pow_mul]
      rw [← pow_add]
      congr 1
      ring
    have h4 : (1 / (2 : ℝ) ^ n) ^ (2 * k * i + 1) * ((2 : ℝ) ^ n) ^ (2 * k * i) = (1 / 2) ^ n := by
      rw [one_div, pow_succ, mul_assoc, mul_comm (((2 : ℝ) ^ n)⁻¹), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hX.ne', one_pow, one_mul, one_div, inv_pow]
    have h5 : δ n ^ (2 * k * i + 1) * ((4 : ℝ) ^ (k * (n + 1))) ^ i ≤
        ((4 : ℝ) ^ k) ^ i * (1 / 2) ^ n := by
      rw [h3]
      calc δ n ^ (2 * k * i + 1) * (((4 : ℝ) ^ k) ^ i * ((2 : ℝ) ^ n) ^ (2 * k * i))
          ≤ (1 / 2 ^ n) ^ (2 * k * i + 1) * (((4 : ℝ) ^ k) ^ i * ((2 : ℝ) ^ n) ^ (2 * k * i)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((4 : ℝ) ^ k) ^ i * ((1 / (2 : ℝ) ^ n) ^ (2 * k * i + 1) *
              ((2 : ℝ) ^ n) ^ (2 * k * i)) := by ring
        _ = ((4 : ℝ) ^ k) ^ i * (1 / 2) ^ n := by rw [h4]
    calc (i.factorial : ℝ) * (Cs * δ n ^ (2 * k * i + 1)) *
          (cL * (1 + Bs) * (4 : ℝ) ^ (k * (n + 1))) ^ i
        = (i.factorial : ℝ) * Cs * (cL * (1 + Bs)) ^ i *
          (δ n ^ (2 * k * i + 1) * ((4 : ℝ) ^ (k * (n + 1))) ^ i) := by
          rw [mul_pow]
          ring
      _ ≤ (i.factorial : ℝ) * Cs * (cL * (1 + Bs)) ^ i * (((4 : ℝ) ^ k) ^ i * (1 / 2) ^ n) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (i.factorial : ℝ) * Cs * (cL * (1 + Bs) * (4 : ℝ) ^ k) ^ i * (1 / 2) ^ n := by
          rw [mul_pow (cL * (1 + Bs))]
          ring
  choose Cst hCst0 hCst using hbound
  have hsum_sm : ContDiff ℝ ∞ (fun p => ∑' n, u n p) := by
    refine contDiff_tsum (N := ⊤) (v := fun i n => Cst i * (1 / 2) ^ n) husm (fun i _ => ?_)
      (fun i n p _ => hCst i n p)
    exact summable_geometric_two.mul_left _
  refine ⟨fun p => H (p.1, Γ 0 p.2) + ∑' n, u n p, ?_, ?_⟩
  · exact (hH.comp (contDiff_fst.prodMk ((hΓsm 0).comp contDiff_snd))).add hsum_sm
  · intro q hq
    obtain ⟨t, ht⟩ := hhit q hq
    refine ⟨t, ?_⟩
    have hterm : ∀ n, u n (q.1, t) = H (q.1, Γ (n + 1) t) - H (q.1, Γ n t) := by
      intro n
      rw [huval]
      have hd : Metric.infDist ((q.1, Γ n t) : Coordinates r × Coordinates k) K ≤ δ n := by
        refine (Metric.infDist_le_dist_of_mem hq).trans ?_
        rw [dist_eq_norm]
        have h1 : ((q.1, Γ n t) : Coordinates r × Coordinates k) - q = (0, Γ n t - q.2) := by
          refine Prod.ext ?_ ?_
          · simp
          · simp
        rw [h1, Prod.norm_def]
        simpa using ht n
      rw [hθ1 (δ n) (hδ0 n) (hδ1 n) _ hd, one_smul]
    have hsummable : Summable (fun n => u n (q.1, t)) := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_left (Cst 0)) (fun n => ?_)
      have := hCst 0 n (q.1, t)
      rwa [norm_iteratedFDeriv_zero] at this
    have hlim1 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, u n (q.1, t)) Filter.atTop
        (nhds (∑' n, u n (q.1, t))) := hsummable.hasSum.tendsto_sum_nat
    have hpart : ∀ N, ∑ n ∈ Finset.range N, u n (q.1, t) =
        H (q.1, Γ N t) - H (q.1, Γ 0 t) := by
      intro N
      simp_rw [hterm]
      exact Finset.sum_range_sub (fun n => H (q.1, Γ n t)) N
    have hδlim : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n) Filter.atTop
          (nhds ((1 / 4) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at h1
      have h2 : δ = fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n := funext hδeq
      rw [h2]
      exact h1
    have hΓlim : Filter.Tendsto (fun N => Γ N t) Filter.atTop (nhds q.2) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun N => norm_nonneg _) (fun N => ht N) hδlim
    have hlim2 : Filter.Tendsto (fun N => H (q.1, Γ N t) - H (q.1, Γ 0 t)) Filter.atTop
        (nhds (H q - H (q.1, Γ 0 t))) := by
      have hc : Continuous (fun v : Coordinates k => H (q.1, v)) :=
        hH.continuous.comp (continuous_const.prodMk continuous_id)
      exact ((hc.tendsto q.2).comp hΓlim).sub_const _
    have heq : ∑' n, u n (q.1, t) = H q - H (q.1, Γ 0 t) :=
      tendsto_nhds_unique hlim1 (by simpa only [hpart] using hlim2)
    change H (q.1, Γ 0 t) + ∑' n, u n (q.1, t) = H q
    rw [heq]
    abel

/-- Flat points: the extension theorem. -/
theorem cov_of_flat {r k m t : ℕ} (ht : r + 1 ≤ t)
    (Ft : Coordinates r × Coordinates k → Coordinates m)
    (q1 : Coordinates r × Coordinates k) (ρ : ℝ) (hρ : 0 < ρ)
    (hFt : ContDiffOn ℝ ∞ Ft (Metric.ball q1 ρ))
    (K : Set (Coordinates r × Coordinates k)) (hK : IsCompact K)
    (hKsub : K ⊆ Metric.closedBall q1 (ρ / 2))
    (hflat : ∀ q ∈ K, ∀ l, iteratedFDeriv ℝ l (Dv Ft) q = 0) : Cov t (Ft '' K) := by
  have hKball : K ⊆ Metric.ball q1 ρ := fun q hq =>
    Metric.closedBall_subset_ball (by linarith) (hKsub hq)
  rcases K.eq_empty_or_nonempty with hKe | hne
  · rw [hKe, Set.image_empty]
    exact cov_empty
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have h0 : ∀ q ∈ Metric.ball q1 ρ, Dv Ft q = 0 := by
      intro q _
      refine ContinuousLinearMap.ext (fun ν => ?_)
      have hν : ν = 0 := Subsingleton.elim _ _
      rw [hν, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]
    exact (cov_of_const_fibre (by omega) Ft q1 ρ hFt h0).mono (Set.image_mono hKball)
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump q1, χ.rIn = 5 * ρ / 8 ∧ χ.rOut = 7 * ρ / 8 :=
    ⟨⟨5 * ρ / 8, 7 * ρ / 8, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Coordinates r × Coordinates k → Coordinates m,
      H = fun q => χ q • Ft q := ⟨_, rfl⟩
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ Metric.ball q1 ρ
    · rw [hHdef]
      exact χ.contDiffAt.smul (hFt.contDiffAt (Metric.isOpen_ball.mem_nhds hq))
    · have hopen : IsOpen {q' : Coordinates r × Coordinates k | 7 * ρ / 8 < dist q' q1} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hq' : q ∈ {q' : Coordinates r × Coordinates k | 7 * ρ / 8 < dist q' q1} := by
        rw [Metric.mem_ball, not_lt] at hq
        change 7 * ρ / 8 < dist q q1
        linarith
      have hev : H =ᶠ[nhds q] fun _ => (0 : Coordinates m) := by
        filter_upwards [hopen.mem_nhds hq'] with q' hq''
        rw [hHdef]
        change χ q' • Ft q' = 0
        rw [χ.zero_of_le_dist (by rw [hχout]; exact le_of_lt hq''), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hHeq : ∀ q ∈ Metric.ball q1 (5 * ρ / 8), H q = Ft q := by
    intro q hq
    rw [hHdef]
    change χ q • Ft q = Ft q
    rw [χ.one_of_mem_closedBall (by rw [hχin]; exact Metric.ball_subset_closedBall hq),
      one_smul]
  have hflatH : ∀ q ∈ K, ∀ l, iteratedFDeriv ℝ l (Dv H) q = 0 := by
    intro q hq l
    have hqb : q ∈ Metric.ball q1 (5 * ρ / 8) :=
      Metric.closedBall_subset_ball (by linarith) (hKsub hq)
    have hev : H =ᶠ[nhds q] Ft := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hqb] with q' hq'
      exact hHeq q' hq'
    have hev2 : Dv H =ᶠ[nhds q] Dv Ft := by
      filter_upwards [hev.fderiv (𝕜 := ℝ)] with q' hq'
      change (fderiv ℝ H q').comp _ = (fderiv ℝ Ft q').comp _
      rw [hq']
    rw [(hev2.iteratedFDeriv ℝ l).eq_of_nhds]
    exact hflat q hq l
  obtain ⟨G, hG, hGK⟩ := flat_extension hk H hH K hK hne hflatH
  refine (cov_of_contDiffOn (t := t) (D := Coordinates r × ℝ) (by simpa using ht) isOpen_univ
    hG.contDiffOn).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨s, hs⟩ := hGK q hq
  refine ⟨(q.1, s), Set.mem_univ _, ?_⟩
  rw [hs]
  exact hHeq q (Metric.closedBall_subset_ball (by linarith) (hKsub hq))

/-- The local step at a relatively closed set. -/
theorem local_piece {w m : ℕ} (hw : 2 ≤ w) (U : Set (Coordinates w))
    (F : Coordinates w → Coordinates m) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hr : ∀ x ∈ U, ¬ Function.Injective (fderiv ℝ F x))
    (C : Set (Coordinates w)) (hC : IsOpen C) (hne : (U \ C).Nonempty) :
    ∃ V, IsOpen V ∧ (V ∩ (U \ C)).Nonempty ∧ Cov (w - 1) (F '' (V ∩ (U \ C))) := by
  classical
  let rk : Coordinates w → ℕ := fun x => Module.finrank ℝ
    (LinearMap.range (fderiv ℝ F x : Coordinates w →ₗ[ℝ] Coordinates m))
  have hrk : ∀ x ∈ U, rk x < w := by
    intro x hx
    by_contra hcon
    apply hr x hx
    have h1 : rk x + Module.finrank ℝ
        (LinearMap.ker (fderiv ℝ F x : Coordinates w →ₗ[ℝ] Coordinates m)) =
        Module.finrank ℝ (Coordinates w) := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ F x : Coordinates w →ₗ[ℝ] Coordinates m)
    have h2 : Module.finrank ℝ (Coordinates w) = w := by simp
    rw [h2] at h1
    have h3 : Module.finrank ℝ
        (LinearMap.ker (fderiv ℝ F x : Coordinates w →ₗ[ℝ] Coordinates m)) = 0 := by
      have h4 : w ≤ rk x := not_lt.1 hcon
      omega
    have h5 : LinearMap.ker (fderiv ℝ F x : Coordinates w →ₗ[ℝ] Coordinates m) = ⊥ :=
      Submodule.finrank_eq_zero.1 h3
    exact LinearMap.ker_eq_bot.1 h5
  obtain ⟨x1, hx1Z, hmax⟩ : ∃ x1 ∈ U \ C, ∀ x ∈ U \ C, rk x ≤ rk x1 := by
    obtain ⟨x0, hx0⟩ := hne
    have hP : ∃ x ∈ U \ C, rk x = rk x0 := ⟨x0, hx0, rfl⟩
    have hspec := Nat.findGreatest_spec (P := fun n => ∃ x ∈ U \ C, rk x = n)
      (hrk x0 hx0.1).le hP
    obtain ⟨x1, hx1, hx1r⟩ := hspec
    refine ⟨x1, hx1, fun x hx => ?_⟩
    rw [hx1r]
    exact Nat.le_findGreatest (P := fun n => ∃ x ∈ U \ C, rk x = n) (hrk x hx.1).le
      ⟨x, hx, rfl⟩
  have hrw : rk x1 < w := hrk x1 hx1Z.1
  obtain ⟨k, hk⟩ : ∃ k, w = rk x1 + k := ⟨w - rk x1, by omega⟩
  obtain ⟨q1, ρ, Ψ, Φ, hρ, hΨ, hΦ, hΦx1, hΨ2, ⟨V1, hV1o, hx1V1, hV1U, hV1, hV1'⟩, hrank⟩ :=
    normal_form hU hF hx1Z.1 (rk x1) k rfl hk
  have hFt : ContDiffOn ℝ ∞ (F ∘ Ψ) (Metric.ball q1 ρ) :=
    hF.comp hΨ (fun q hq => (hΨ2 q hq).1)
  have hFx : ∀ x ∈ V1, F x = (F ∘ Ψ) (Φ x) := by
    intro x hx
    simp only [Function.comp]
    rw [(hV1 x hx).2]
  by_cases hk1 : k = 1
  · -- corank one
    have h0 : ∀ q ∈ Metric.ball q1 ρ, Dv (F ∘ Ψ) q = 0 := by
      intro q hq
      apply hrank q hq
      have h1 := hrk (Ψ q) (hΨ2 q hq).1
      change rk (Ψ q) ≤ rk x1
      omega
    have hcov := cov_of_const_fibre (t := w - 1) (by omega) (F ∘ Ψ) q1 ρ hFt h0
    refine ⟨V1, hV1o, ⟨x1, hx1V1, hx1Z⟩, hcov.mono ?_⟩
    rintro _ ⟨x, ⟨hxV, -⟩, rfl⟩
    exact ⟨Φ x, (hV1 x hxV).1, (hFx x hxV).symm⟩
  · have hDv0 : ∀ q ∈ Metric.ball q1 ρ, Ψ q ∉ C → Dv (F ∘ Ψ) q = 0 := by
      intro q hq hqC
      apply hrank q hq
      exact hmax (Ψ q) ⟨(hΨ2 q hq).1, hqC⟩
    by_cases hflat : ∀ q ∈ Metric.ball q1 ρ, Ψ q ∉ C →
        ∀ l, iteratedFDeriv ℝ l (Dv (F ∘ Ψ)) q = 0
    · -- flat case
      have hsubball : Metric.closedBall q1 (ρ / 2) ⊆ Metric.ball q1 ρ :=
        Metric.closedBall_subset_ball (by linarith)
      have hKc : IsClosed (Metric.closedBall q1 (ρ / 2) ∩ Ψ ⁻¹' Cᶜ) :=
        (hΨ.continuousOn.mono hsubball).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall hC.isClosed_compl
      have hK : IsCompact (Metric.closedBall q1 (ρ / 2) ∩ Ψ ⁻¹' Cᶜ) :=
        (isCompact_closedBall q1 (ρ / 2)).of_isClosed_subset hKc inter_subset_left
      have hcov := cov_of_flat (t := w - 1) (by omega) (F ∘ Ψ) q1 ρ hρ hFt _ hK
        inter_subset_left (fun q hq l => hflat q (hsubball hq.1) hq.2 l)
      refine ⟨V1 ∩ (U ∩ Φ ⁻¹' Metric.ball q1 (ρ / 2)), ?_, ?_, hcov.mono ?_⟩
      · exact hV1o.inter (hΦ.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball)
      · refine ⟨x1, ⟨hx1V1, hx1Z.1, ?_⟩, hx1Z⟩
        rw [mem_preimage, hΦx1]
        exact Metric.mem_ball_self (by linarith)
      · rintro _ ⟨x, ⟨⟨hxV, -, hxb⟩, hxZ⟩, rfl⟩
        refine ⟨Φ x, ⟨Metric.ball_subset_closedBall hxb, ?_⟩, (hFx x hxV).symm⟩
        rw [mem_preimage, (hV1 x hxV).2]
        exact hxZ.2
    · -- finite order case
      push Not at hflat
      have hex : ∃ l, ∃ q ∈ Metric.ball q1 ρ, Ψ q ∉ C ∧
          iteratedFDeriv ℝ l (Dv (F ∘ Ψ)) q ≠ 0 := by
        obtain ⟨q, hq, hqC, l, hl⟩ := hflat
        exact ⟨l, q, hq, hqC, hl⟩
      obtain ⟨q0, hq0, hq0C, hq0ne⟩ := Nat.find_spec hex
      have hmin := fun l (hl : l < Nat.find hex) => Nat.find_min hex hl
      have hpos : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0] at hq0ne
        apply hq0ne
        have h1 := hDv0 q0 hq0 hq0C
        have h2 : ‖iteratedFDeriv ℝ 0 (Dv (F ∘ Ψ)) q0‖ = 0 := by
          rw [norm_iteratedFDeriv_zero, h1, norm_zero]
        exact norm_eq_zero.1 h2
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hlow : ∀ q ∈ {q | q ∈ Metric.ball q1 ρ ∧ Ψ q ∉ C},
          iteratedFDeriv ℝ l (Dv (F ∘ Ψ)) q = 0 := by
        rintro q ⟨hq, hqC⟩
        by_contra hcon
        exact hmin l (by omega) ⟨q, hq, hqC, hcon⟩
      rw [hl] at hq0ne
      obtain ⟨V2, hV2o, hq0V2, hcov⟩ := cov_of_finite_order (Metric.ball q1 ρ)
        Metric.isOpen_ball (F ∘ Ψ) hFt {q | q ∈ Metric.ball q1 ρ ∧ Ψ q ∉ C}
        (fun q hq => hq.1) l q0 ⟨hq0, hq0C⟩ hq0ne hlow
      have hdim : rk x1 + k - 1 = w - 1 := by omega
      rw [hdim] at hcov
      refine ⟨V1 ∩ (U ∩ Φ ⁻¹' (V2 ∩ Metric.ball q1 ρ)), ?_, ?_, hcov.mono ?_⟩
      · exact hV1o.inter (hΦ.continuousOn.isOpen_inter_preimage hU
          (hV2o.inter Metric.isOpen_ball))
      · refine ⟨Ψ q0, ⟨hV1' q0 hq0, (hΨ2 q0 hq0).1, ?_⟩, (hΨ2 q0 hq0).1, hq0C⟩
        rw [mem_preimage, (hΨ2 q0 hq0).2]
        exact ⟨hq0V2, hq0⟩
      · rintro _ ⟨x, ⟨⟨hxV, -, hxV2, hxb⟩, hxZ⟩, rfl⟩
        refine ⟨Φ x, ⟨hxV2, hxb, ?_⟩, (hFx x hxV).symm⟩
        rw [(hV1 x hxV).2]
        exact hxZ.2

theorem localCover (w m : ℕ) (hw : 0 < w) : LocalCover w m := by
  rcases Nat.lt_or_ge w 2 with h | h
  · have hw1 : w = 1 := by omega
    subst hw1
    exact localCover_one m
  · intro U F hU hF hr
    exact cov_image_of_generic U F (fun C hC hne => local_piece h U F hU hF hr C hC hne) hU

end SmallImg

theorem OMA.solution : type_of% @OMA.S_mo_381054.main := by
  intro w m W M _ _ _ _ _ _ _ _ _ _ _ f hf hr
  by_cases hmw : m < w
  · exact ⟨m, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      id, hmw, contMDiff_id, by simp⟩
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    obtain ⟨x⟩ := ‹Nonempty W›
    apply hr x
    have hsub : Subsingleton (TangentSpace (𝓡 0) x) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    exact Function.injective_of_subsingleton _
  exact SmallImg.hasSmallImage_of_localCover hw (SmallImg.localCover w m hw) f hf hr

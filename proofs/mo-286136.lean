/-
SPDX-License-Identifier: Apache-2.0
Formal statement by jeremyfo (upstream commit db09dae5b2909334256949e09b02db39c981ee06).
Proof from @alinamuliak (PR #246602, commit f398e46647add54ba256d8150bb266011e089f2f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f398e46647add54ba256d8150bb266011e089f2f/proofs/mo-286136.lean
Changes: added source attribution, normalized line endings, and cleaned linter/deprecation warnings.
-/

import OMAStatements.S_mo_286136

-- Problem: Cellular-Lindelöf: a common generalization of the Lindelöf property and the CCC
-- Upstream: formal-conjectures statements/mo-286136.lean:0 (declaration OMA.S_mo_286136.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- The statement is false in ZFC; this file builds a counterexample of size continuum-plus.

open Cardinal Set

universe u

namespace OMA.Mo286136

theorem mk_Iio_lt_ord {c : Cardinal.{u}} (i : c.ord.ToType) :
    Cardinal.mk (Iio i) < c := by
  have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h

structure Walk (W : Type u) [LinearOrder W] where
  far : ℕ → W → W → Prop
  far_lt : ∀ n a b, far n a b → a < b
  far_mono : ∀ n a b, far (n + 1) a b → far n a b
  far_fin : ∀ a b, ∃ n, ¬ far n a b
  rect : ∀ (n : ℕ) (A B : Set (Finset W)), (∀ μ, ∃ a ∈ A, ∀ x ∈ a, μ < x) →
    (∀ μ, ∃ b ∈ B, ∀ y ∈ b, μ < y) → ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ a, ∀ y ∈ b, far n x y
  bag : W → Finset (W × ℕ)
  bag_surj : Function.Surjective bag
  iic : ∀ w : W, Cardinal.mk (Iic w) ≤ 𝔠
  big : 𝔠 < Cardinal.mk W

theorem card_biUnion_le_cont {ι α : Type u} (S : Set ι) (f : ι → Set α)
    (hS : Cardinal.mk S ≤ 𝔠) (hf : ∀ i ∈ S, Cardinal.mk (f i) ≤ 𝔠) :
    Cardinal.mk (⋃ i ∈ S, f i) ≤ 𝔠 :=
  calc Cardinal.mk (⋃ i ∈ S, f i) ≤ Cardinal.mk S * ⨆ x : S, Cardinal.mk (f x) :=
        mk_biUnion_le _ _
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' hS (ciSup_le' fun x => hf x x.2)
    _ = 𝔠 := continuum_mul_self

theorem card_finset_biUnion_lt {α β : Type u} [DecidableEq α] (b : Finset α) (L : α → Set β)
    (h : ∀ y ∈ b, Cardinal.mk (L y) < 𝔠) : Cardinal.mk (⋃ y ∈ b, L y) < 𝔠 := by
  induction b using Finset.induction_on with
  | empty =>
    have h0 : (⋃ y ∈ (∅ : Finset α), L y) = ∅ := by simp
    rw [h0, Cardinal.mk_eq_zero]
    exact_mod_cast nat_lt_continuum 0
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt aleph0_le_continuum
      (h a (Finset.mem_insert_self a s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

section PartA

variable {W : Type u} [LinearOrder W] [WellFoundedLT W]

omit [WellFoundedLT W] in
theorem bdd_of_card_le (hIic : ∀ w : W, Cardinal.mk (Iic w) ≤ 𝔠) (hbig : 𝔠 < Cardinal.mk W)
    (S : Set W) (hS : Cardinal.mk S ≤ 𝔠) : ∃ μ, ∀ s ∈ S, s < μ := by
  by_contra hcon
  push Not at hcon
  have hcov : (Set.univ : Set W) ⊆ ⋃ s ∈ S, Iic s := by
    intro w _
    obtain ⟨s, hs, hws⟩ := hcon w
    exact mem_biUnion hs hws
  have h1 : Cardinal.mk W ≤ 𝔠 := by
    calc Cardinal.mk W = Cardinal.mk (Set.univ : Set W) := mk_univ.symm
      _ ≤ Cardinal.mk (⋃ s ∈ S, Iic s) := mk_le_mk_of_subset hcov
      _ ≤ 𝔠 := card_biUnion_le_cont S _ hS fun i _ => hIic i
  exact absurd h1 (not_le.mpr hbig)

omit [WellFoundedLT W] in
theorem exists_cseq (hIic : ∀ w : W, Cardinal.mk (Iic w) ≤ 𝔠) :
    ∃ C : W → Set W, (∀ b, ∀ g ∈ C b, g < b) ∧ (∀ b a, a < b → ∃ g ∈ C b, a ≤ g) ∧
      (∀ b, ∀ g ∈ C b, Cardinal.mk ↥(C b ∩ Iic g) < 𝔠) := by
  have hI : Cardinal.mk (Cardinal.continuum.{u}).ord.ToType = 𝔠 := mk_ord_toType _
  have : Nonempty (Cardinal.continuum.{u}).ord.ToType := by
    rw [← mk_ne_zero_iff, hI]
    exact (lt_of_lt_of_le aleph0_pos aleph0_le_continuum).ne'
  have hψ : ∀ b : W, ∃ ψ : W → (Cardinal.continuum.{u}).ord.ToType, InjOn ψ (Iic b) := by
    intro b
    have h1 : Cardinal.mk (Iic b) ≤ Cardinal.mk (Cardinal.continuum.{u}).ord.ToType := by
      rw [hI]; exact hIic b
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h1
    refine ⟨fun w => if h : w ∈ Iic b then e ⟨w, h⟩ else Classical.arbitrary _, ?_⟩
    intro x hx y hy hxy
    simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (e.injective hxy)
  choose ψ hψ using hψ
  refine ⟨fun b => {g | g < b ∧ ∀ g', g' < b → ψ b g' < ψ b g → g' < g}, ?_, ?_, ?_⟩
  · intro b g hg
    exact hg.1
  · intro b a hab
    have hT : (ψ b '' {g | g < b ∧ a ≤ g}).Nonempty := ⟨ψ b a, a, ⟨hab, le_rfl⟩, rfl⟩
    obtain ⟨g, ⟨hgb, hag⟩, hgm⟩ := wellFounded_lt.min_mem _ hT
    refine ⟨g, ⟨hgb, ?_⟩, hag⟩
    intro g' hg'b hlt
    by_contra hcon
    push Not at hcon
    have hmem : ψ b g' ∈ ψ b '' {g | g < b ∧ a ≤ g} := ⟨g', ⟨hg'b, hag.trans hcon⟩, rfl⟩
    have := wellFounded_lt.not_lt_min _ hmem
    rw [← hgm] at this
    exact this hlt
  · intro b g hg
    have hsub : ψ b '' ({g | g < b ∧ ∀ g', g' < b → ψ b g' < ψ b g → g' < g} ∩ Iic g) ⊆
        Iic (ψ b g) := by
      rintro _ ⟨g', ⟨hg', hg'g⟩, rfl⟩
      by_contra hcon
      have hlt : ψ b g < ψ b g' := not_le.mp hcon
      exact absurd (hg'.2 g hg.1 hlt) (not_lt.mpr hg'g)
    have hinj : InjOn (ψ b) ({g | g < b ∧ ∀ g', g' < b → ψ b g' < ψ b g → g' < g} ∩ Iic g) :=
      (hψ b).mono fun x hx => le_of_lt hx.1.1
    have hIicI : Cardinal.mk (Iic (ψ b g)) < 𝔠 := by
      rw [← Iio_insert]
      refine lt_of_le_of_lt mk_insert_le (add_lt_of_lt aleph0_le_continuum ?_ ?_)
      · exact mk_Iio_lt_ord _
      · exact lt_of_lt_of_le one_lt_aleph0 aleph0_le_continuum
    calc Cardinal.mk ↥({g | g < b ∧ ∀ g', g' < b → ψ b g' < ψ b g → g' < g} ∩ Iic g)
        = Cardinal.mk (ψ b '' ({g | g < b ∧ ∀ g', g' < b → ψ b g' < ψ b g → g' < g} ∩ Iic g)) :=
          (mk_image_eq_of_injOn _ _ hinj).symm
      _ ≤ Cardinal.mk (Iic (ψ b g)) := mk_le_mk_of_subset hsub
      _ < 𝔠 := hIicI

theorem exists_step (C : W → Set W) (hcof : ∀ b a, a < b → ∃ g ∈ C b, a ≤ g) :
    ∃ step : W → W → W, ∀ a b, a < b →
      step a b ∈ C b ∧ a ≤ step a b ∧ ∀ g ∈ C b, a ≤ g → step a b ≤ g := by
  have h : ∀ a b, ∃ s, a < b → (s ∈ C b ∧ a ≤ s ∧ ∀ g ∈ C b, a ≤ g → s ≤ g) := by
    intro a b
    by_cases hab : a < b
    · obtain ⟨g, hg, hag⟩ := hcof b a hab
      have hT : {g | g ∈ C b ∧ a ≤ g}.Nonempty := ⟨g, hg, hag⟩
      refine ⟨wellFounded_lt.min _ hT, fun _ => ⟨(wellFounded_lt.min_mem _ hT).1,
        (wellFounded_lt.min_mem _ hT).2, fun g' hg' hag' => ?_⟩⟩
      exact not_lt.mp (wellFounded_lt.not_lt_min {g | g ∈ C b ∧ a ≤ g} (x := g') ⟨hg', hag'⟩)
    · exact ⟨a, fun h => absurd h hab⟩
  choose step hstep using h
  exact ⟨step, hstep⟩

def Far (step : W → W → W) : ℕ → W → W → Prop
  | 0, a, b => a < b
  | n + 1, a, b => a < b ∧ Far step n a (step a b)

omit [WellFoundedLT W] in
theorem far_zero (step : W → W → W) (a b : W) : Far step 0 a b ↔ a < b := Iff.rfl

omit [WellFoundedLT W] in
theorem far_succ (step : W → W → W) (n : ℕ) (a b : W) :
    Far step (n + 1) a b ↔ a < b ∧ Far step n a (step a b) := Iff.rfl

omit [WellFoundedLT W] in
theorem far_lt (step : W → W → W) (n : ℕ) (a b : W) (h : Far step n a b) : a < b := by
  cases n with
  | zero => exact (far_zero step a b).mp h
  | succ n => exact ((far_succ step n a b).mp h).1

omit [WellFoundedLT W] in
theorem far_mono (step : W → W → W) (n : ℕ) :
    ∀ (a b : W), Far step (n + 1) a b → Far step n a b := by
  induction n with
  | zero =>
    intro a b h
    exact (far_zero step a b).mpr (far_lt step _ a b h)
  | succ n ih =>
    intro a b h
    rw [far_succ] at h
    rw [far_succ]
    exact ⟨h.1, ih a _ h.2⟩

theorem far_fin (step : W → W → W) (hstep : ∀ a b : W, a < b → step a b < b) (a : W) :
    ∀ b : W, ∃ n, ¬ Far step n a b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases hab : a < b
    · obtain ⟨n, hn⟩ := ih (step a b) (hstep a b hab)
      exact ⟨n + 1, fun h => hn ((far_succ step n a b).mp h).2⟩
    · exact ⟨0, fun h => hab ((far_zero step a b).mp h)⟩

theorem rect_far (hIic : ∀ w : W, Cardinal.mk (Iic w) ≤ 𝔠) (hbig : 𝔠 < Cardinal.mk W)
    (C : W → Set W)
    (hsmall : ∀ b, ∀ g ∈ C b, Cardinal.mk ↥(C b ∩ Iic g) < 𝔠)
    (step : W → W → W)
    (hstep : ∀ a b, a < b → step a b ∈ C b ∧ a ≤ step a b ∧ ∀ g ∈ C b, a ≤ g → step a b ≤ g) :
    ∀ (n : ℕ) (A B : Set (Finset W)), (∀ μ, ∃ a ∈ A, ∀ x ∈ a, μ < x) →
    (∀ μ, ∃ b ∈ B, ∀ y ∈ b, μ < y) →
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ a, ∀ y ∈ b, Far step n x y := by
  have hbdd := bdd_of_card_le hIic hbig
  intro n
  induction n with
  | zero =>
    intro A B hA hB
    have : Nonempty W := by
      rw [← mk_ne_zero_iff]
      exact (aleph0_pos.trans_le (aleph0_le_continuum.trans hbig.le)).ne'
    obtain ⟨a, haA, -⟩ := hA (Classical.arbitrary W)
    obtain ⟨μ, hμ⟩ := hbdd (↑a : Set W)
      (le_of_lt (lt_of_lt_of_le a.finite_toSet.lt_aleph0 aleph0_le_continuum))
    obtain ⟨b, hbB, hb⟩ := hB μ
    exact ⟨a, haA, b, hbB, fun x hx y hy =>
      (far_zero step x y).mpr ((hμ x hx).trans (hb y hy))⟩
  | succ n ih =>
    intro A B hA hB
    by_cases hclaim : ∃ ε₀, ∀ μ, ∃ b ∈ B, ∃ δ, μ < δ ∧ ε₀ < δ ∧
        ∀ y ∈ b, δ < y ∧ ∀ g ∈ C y, g < δ → g ≤ ε₀
    · obtain ⟨ε₀, hε⟩ := hclaim
      have hA' : ∀ μ, ∃ a ∈ {a | a ∈ A ∧ ∀ x ∈ a, ε₀ < x}, ∀ x ∈ a, μ < x := by
        intro μ
        obtain ⟨a, ha, hax⟩ := hA (max μ ε₀)
        exact ⟨a, ⟨ha, fun x hx => (le_max_right _ _).trans_lt (hax x hx)⟩,
          fun x hx => (le_max_left _ _).trans_lt (hax x hx)⟩
      have hB' : ∀ μ, ∃ b ∈ {b' | ∃ b ∈ B, ∃ δ, ε₀ < δ ∧
          (∀ y ∈ b, δ < y ∧ ∀ g ∈ C y, g < δ → g ≤ ε₀) ∧ b' = insert δ (b.image (step δ))},
          ∀ y ∈ b, μ < y := by
        intro μ
        obtain ⟨b, hb, δ, hμδ, hεδ, hgood⟩ := hε μ
        refine ⟨insert δ (b.image (step δ)), ⟨b, hb, δ, hεδ, hgood, rfl⟩, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with hy | hy
        · rw [hy]; exact hμδ
        · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          exact hμδ.trans_le (hstep δ y' (hgood y' hy').1).2.1
      obtain ⟨a, ⟨haA, haε⟩, b', ⟨b, hbB, δ, hεδ, hgood, rfl⟩, hfar⟩ := ih _ _ hA' hB'
      refine ⟨a, haA, b, hbB, fun x hx y hy => ?_⟩
      have hxδ : x < δ := far_lt step n x δ (hfar x hx δ (Finset.mem_insert_self _ _))
      have hδy := (hgood y hy).1
      have hxy : x < y := hxδ.trans hδy
      have hst : step x y = step δ y := by
        apply le_antisymm
        · exact (hstep x y hxy).2.2 _ (hstep δ y hδy).1 (hxδ.le.trans (hstep δ y hδy).2.1)
        · apply (hstep δ y hδy).2.2 _ (hstep x y hxy).1
          by_contra hcon
          push Not at hcon
          exact absurd ((hgood y hy).2 _ (hstep x y hxy).1 hcon)
            (not_le.mpr ((haε x hx).trans_le (hstep x y hxy).2.1))
      rw [far_succ]
      refine ⟨hxy, ?_⟩
      rw [hst]
      exact hfar x hx _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
    · exfalso
      have hm : ∀ ε, ∃ μ, ∀ b ∈ B, ∀ δ, μ < δ → ε < δ → (∀ y ∈ b, δ < y) →
          ∃ y ∈ b, ∃ g ∈ C y, ε < g ∧ g < δ := by
        intro ε
        by_contra h
        apply hclaim
        refine ⟨ε, fun μ => ?_⟩
        push Not at h
        obtain ⟨b, hb, δ, hμδ, hεδ, hall, hno⟩ := h μ
        refine ⟨b, hb, δ, hμδ, hεδ, fun y hy => ⟨hall y hy, fun g hg hgδ => ?_⟩⟩
        by_contra hc
        exact absurd hgδ (not_lt.mpr (hno y hy g hg (not_le.mp hc)))
      choose m hm using hm
      have hup : ∀ x, ∃ v, x < v ∧ ∀ ε, ε ≤ x → m ε < v := by
        intro x
        have hcard : Cardinal.mk ↥(Iic x ∪ m '' Iic x) ≤ 𝔠 :=
          (mk_union_le _ _).trans ((add_le_add (hIic x) (mk_image_le.trans (hIic x))).trans
            continuum_add_self.le)
        obtain ⟨v, hv⟩ := hbdd _ hcard
        exact ⟨v, hv x (Or.inl (mem_Iic.mpr le_rfl)),
          fun ε hε => hv _ (Or.inr ⟨ε, hε, rfl⟩)⟩
      choose up hup using hup
      have hE : ∀ μ, ∃ δ, ((∀ ε, ε < δ → m ε < δ) ∧ (∀ ε, ε < δ → ∃ ε', ε < ε' ∧ ε' < δ)) ∧
          μ < δ := by
        intro μ
        have hd : ∀ k, up^[k + 1] μ = up (up^[k] μ) :=
          fun k => Function.iterate_succ_apply' up k μ
        obtain ⟨σ, hσ⟩ := hbdd (range fun k => up^[k] μ)
          ((Set.countable_range _).le_aleph0.trans aleph0_le_continuum)
        have hT : {δ | ∀ k, up^[k] μ < δ}.Nonempty := ⟨σ, fun k => hσ _ ⟨k, rfl⟩⟩
        have hδ : ∀ k, up^[k] μ < wellFounded_lt.min _ hT := wellFounded_lt.min_mem _ hT
        have hmin : ∀ ε, ε < wellFounded_lt.min _ hT → ∃ k, ε ≤ up^[k] μ := by
          intro ε hε
          by_contra hc
          push Not at hc
          exact wellFounded_lt.not_lt_min {δ | ∀ k, up^[k] μ < δ} (x := ε) hc hε
        have hnext : ∀ k, up (up^[k] μ) < wellFounded_lt.min _ hT := by
          intro k
          rw [← hd k]
          exact hδ (k + 1)
        refine ⟨wellFounded_lt.min _ hT, ⟨fun ε hε => ?_, fun ε hε => ?_⟩, hδ 0⟩
        · obtain ⟨k, hk⟩ := hmin ε hε
          exact ((hup _).2 ε hk).trans (hnext k)
        · obtain ⟨k, hk⟩ := hmin ε hε
          exact ⟨up (up^[k] μ), hk.trans_lt (hup _).1, hnext k⟩
      have hEbig : 𝔠 < Cardinal.mk
          ↥{δ | (∀ ε, ε < δ → m ε < δ) ∧ (∀ ε, ε < δ → ∃ ε', ε < ε' ∧ ε' < δ)} := by
        by_contra h
        obtain ⟨σ, hσ⟩ := hbdd _ (not_lt.mp h)
        obtain ⟨δ, hδE, hδ⟩ := hE σ
        exact lt_asymm hδ (hσ δ hδE)
      obtain ⟨E', hE'sub, hE'card⟩ := le_mk_iff_exists_subset.mp hEbig.le
      obtain ⟨σ, hσ⟩ := hbdd E' hE'card.le
      obtain ⟨b, hbB, hbσ⟩ := hB σ
      by_cases hbne : b.Nonempty
      · have hcov0 : ∀ δ ∈ E', ∃ y ∈ b,
            δ ∈ {δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ} := by
          intro δ hδ
          have hδE := hE'sub hδ
          by_contra hcon
          push Not at hcon
          have h2 : ∀ y ∈ b, ∃ ε, ε < δ ∧ ∀ g ∈ C y, ε < g → δ ≤ g := by
            intro y hy
            have h3 := hcon y hy
            by_contra hc
            push Not at hc
            exact h3 ⟨hσ δ hδ, fun ε hε => hc ε hε⟩
          have : Nonempty W := ⟨δ⟩
          choose! e he using h2
          have hεδ : b.sup' hbne e < δ := (Finset.sup'_lt_iff hbne).mpr fun y hy => (he y hy).1
          obtain ⟨y, hy, g, hg, hεg, hgδ⟩ := hm _ b hbB δ (hδE.1 _ hεδ) hεδ
            (fun y hy => (hσ δ hδ).trans (hbσ y hy))
          exact absurd hgδ (not_lt.mpr ((he y hy).2 g hg ((Finset.le_sup' e hy).trans_lt hεg)))
        have hcov : E' ⊆ ⋃ y ∈ b, {δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ} := by
          intro δ hδ
          obtain ⟨y, hy, hL⟩ := hcov0 δ hδ
          simp only [mem_iUnion, exists_prop]
          exact ⟨y, hy, hL⟩
        have hL : ∀ y ∈ b, Cardinal.mk
            ↥{δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ} < 𝔠 := by
          intro y hy
          have hσy := hbσ y hy
          have hg₀ := hstep σ y hσy
          have hinj : InjOn (fun δ => step δ y)
              {δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ} := by
            intro δ1 h1 δ2 h2 heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · obtain ⟨g, hg, h1g, hg2⟩ := h2.2 δ1 hlt
              have ha : step δ1 y ≤ g := (hstep δ1 y (h1.1.trans hσy)).2.2 g hg h1g.le
              have hb' : δ2 ≤ step δ2 y := (hstep δ2 y (h2.1.trans hσy)).2.1
              exact (ha.trans_lt (hg2.trans_le hb')).ne heq
            · obtain ⟨g, hg, h1g, hg2⟩ := h1.2 δ2 hlt
              have ha : step δ2 y ≤ g := (hstep δ2 y (h2.1.trans hσy)).2.2 g hg h1g.le
              have hb' : δ1 ≤ step δ1 y := (hstep δ1 y (h1.1.trans hσy)).2.1
              exact (ha.trans_lt (hg2.trans_le hb')).ne' heq
          have himg : (fun δ => step δ y) ''
              {δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ} ⊆ C y ∩ Iic (step σ y) := by
            rintro _ ⟨δ, hδ, rfl⟩
            have hδy := hδ.1.trans hσy
            exact ⟨(hstep δ y hδy).1, (hstep δ y hδy).2.2 _ hg₀.1 (hδ.1.le.trans hg₀.2.1)⟩
          calc Cardinal.mk ↥{δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ}
              = Cardinal.mk ((fun δ => step δ y) ''
                  {δ | δ < σ ∧ ∀ ε, ε < δ → ∃ g ∈ C y, ε < g ∧ g < δ}) :=
                (mk_image_eq_of_injOn _ _ hinj).symm
            _ ≤ Cardinal.mk ↥(C y ∩ Iic (step σ y)) := mk_le_mk_of_subset himg
            _ < 𝔠 := hsmall y _ hg₀.1
        have hlt : Cardinal.mk E' < 𝔠 :=
          lt_of_le_of_lt (mk_le_mk_of_subset hcov) (card_finset_biUnion_lt b _ hL)
        exact absurd hE'card hlt.ne
      · obtain ⟨δ', hδ'E, hδ'⟩ := hE (max σ (m σ))
        obtain ⟨y, hy, -⟩ := hm σ b hbB δ' ((le_max_right _ _).trans_lt hδ')
          ((le_max_left _ _).trans_lt hδ') (fun y hy => absurd ⟨y, hy⟩ hbne)
        exact hbne ⟨y, hy⟩

omit [LinearOrder W] [WellFoundedLT W] in
theorem exists_bag (hbig : 𝔠 < Cardinal.mk W) :
    ∃ bag : W → Finset (W × ℕ), Function.Surjective bag := by
  have hinf : ℵ₀ ≤ Cardinal.mk W := aleph0_le_continuum.trans hbig.le
  have : Infinite W := infinite_iff.mpr hinf
  have h1 : Cardinal.mk (Finset (W × ℕ)) ≤ Cardinal.mk W := by
    rw [mk_finset_of_infinite]
    simp [mul_aleph0_eq hinf]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h1
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

theorem walk_exists (hIic : ∀ w : W, Cardinal.mk (Iic w) ≤ 𝔠) (hbig : 𝔠 < Cardinal.mk W) :
    Nonempty (Walk W) := by
  obtain ⟨C, hlt, hcof, hsmall⟩ := exists_cseq hIic
  obtain ⟨step, hstep⟩ := exists_step C hcof
  obtain ⟨bag, hbag⟩ := exists_bag hbig
  exact ⟨{ far := Far step
           far_lt := far_lt step
           far_mono := far_mono step
           far_fin := fun a b => far_fin step
            (fun a b hab => hlt b _ (hstep a b hab).1) a b
           rect := rect_far hIic hbig C hsmall step hstep
           bag := bag
           bag_surj := hbag
           iic := hIic
           big := hbig }⟩

end PartA

section PartB

variable {W : Type u} [LinearOrder W] (D : Walk W)

def Adj (v w : W × ℕ) : Prop :=
  v.1 = w.1 ∨ D.far (min v.2 w.2) v.1 w.1 ∨ D.far (min v.2 w.2) w.1 v.1 ∨
    w ∈ D.bag v.1 ∨ v ∈ D.bag w.1

def KK : Option W → Set (W × ℕ)
  | none => ∅
  | some x => {v | v.1 = x ∨ (v ∈ D.bag x ∧ ∀ a ∈ D.bag x, ∀ b ∈ D.bag x, Adj D a b)}

theorem mem_KK_some (x : W) (v : W × ℕ) : v ∈ KK D (some x) ↔
    (v.1 = x ∨ (v ∈ D.bag x ∧ ∀ a ∈ D.bag x, ∀ b ∈ D.bag x, Adj D a b)) := Iff.rfl

theorem KK_none : KK D none = ∅ := rfl

theorem adj_symm {v w : W × ℕ} (h : Adj D v w) : Adj D w v := by
  rcases h with h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl (by rw [min_comm]; exact h)))
  · exact Or.inr (Or.inl (by rw [min_comm]; exact h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem far_le (n k : ℕ) (hk : k ≤ n) (a b : W) (h : D.far n a b) : D.far k a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact h
  | succ d ih => exact ih (D.far_mono _ _ _ h)

theorem KK_clique (x : W) (v w : W × ℕ) (hv : v ∈ KK D (some x)) (hw : w ∈ KK D (some x)) :
    Adj D v w := by
  rw [mem_KK_some] at hv hw
  rcases hv with hv | ⟨hv, hcl⟩
  · rcases hw with hw | ⟨hw, -⟩
    · exact Or.inl (hv.trans hw.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hv]; exact hw))))
  · rcases hw with hw | ⟨hw, -⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw]; exact hv))))
    · exact hcl v hv w hw

theorem exists_KK (r : Finset (W × ℕ)) (hr : ∀ a ∈ r, ∀ b ∈ r, Adj D a b) :
    ∃ x : W, (↑r : Set (W × ℕ)) ⊆ KK D (some x) := by
  obtain ⟨x, hx⟩ := D.bag_surj r
  refine ⟨x, fun v hv => ?_⟩
  rw [mem_KK_some, hx]
  exact Or.inr ⟨Finset.mem_coe.mp hv, hr⟩

theorem root (D : Walk W) (k : ℕ) : ∀ (F : Set (Finset (W × ℕ))), 𝔠 < Cardinal.mk F →
    (∀ p ∈ F, p.card ≤ k) →
    ∃ r : Finset (W × ℕ), ∀ μ : W, ∃ p ∈ F, r ⊆ p ∧ r ≠ p ∧ ∀ v ∈ p, v ∉ r → μ < v.1 := by
  induction k with
  | zero =>
    intro F hF hcard
    exfalso
    have hsub : F ⊆ {∅} := fun p hp =>
      mem_singleton_iff.mpr (Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard p hp)))
    have h1 : Cardinal.mk F ≤ 1 := (mk_le_mk_of_subset hsub).trans (by simp)
    exact absurd (hF.trans_le h1) (not_lt.mpr (one_lt_aleph0.trans_le aleph0_le_continuum).le)
  | succ k ih =>
    intro F hF hcard
    by_cases h : ∀ μ : W, ∃ p ∈ F, p ≠ ∅ ∧ ∀ v ∈ p, μ < v.1
    · refine ⟨∅, fun μ => ?_⟩
      obtain ⟨p, hp, hne, hall⟩ := h μ
      exact ⟨p, hp, Finset.empty_subset _, fun h' => hne h'.symm, fun v hv _ => hall v hv⟩
    · push Not at h
      obtain ⟨μ, hμ⟩ := h
      have hT : Cardinal.mk {v : W × ℕ | v.1 ∈ Iic μ} ≤ 𝔠 := by
        have hsub : {v : W × ℕ | v.1 ∈ Iic μ} ⊆ ⋃ x ∈ Iic μ, {v : W × ℕ | v.1 = x} := by
          intro v hv
          exact mem_biUnion hv rfl
        refine (mk_le_mk_of_subset hsub).trans (card_biUnion_le_cont _ _ (D.iic μ) fun x _ => ?_)
        have hc : {v : W × ℕ | v.1 = x}.Countable := by
          refine (Set.countable_range (fun n : ℕ => (x, n))).mono ?_
          rintro ⟨a, n⟩ ha
          exact ⟨n, by rw [show a = x from ha]⟩
        exact hc.le_aleph0.trans aleph0_le_continuum
      have hv : ∃ v : W × ℕ, 𝔠 < Cardinal.mk {p | p ∈ F ∧ v ∈ p} := by
        by_contra hno
        push Not at hno
        have hcov : F ⊆ {∅} ∪ ⋃ v ∈ {v : W × ℕ | v.1 ∈ Iic μ}, {p | p ∈ F ∧ v ∈ p} := by
          intro p hp
          by_cases hpe : p = ∅
          · exact Or.inl hpe
          · obtain ⟨v, hvp, hvμ⟩ := hμ p hp (Finset.nonempty_iff_ne_empty.mpr hpe)
            exact Or.inr (mem_biUnion (show v ∈ {v : W × ℕ | v.1 ∈ Iic μ} from hvμ) ⟨hp, hvp⟩)
        have h1 : Cardinal.mk F ≤ 𝔠 := by
          refine (mk_le_mk_of_subset hcov).trans ((mk_union_le _ _).trans ?_)
          refine (add_le_add ?_ (card_biUnion_le_cont _ _ hT fun v _ => hno v)).trans
            continuum_add_self.le
          simp only [mk_singleton]
          exact (one_lt_aleph0.trans_le aleph0_le_continuum).le
        exact absurd hF (not_lt.mpr h1)
      obtain ⟨v, hFv⟩ := hv
      have hinj : InjOn (fun p : Finset (W × ℕ) => p.erase v) {p | p ∈ F ∧ v ∈ p} := by
        intro p hp q hq hpq
        calc p = insert v (p.erase v) := (Finset.insert_erase hp.2).symm
          _ = insert v (q.erase v) := by rw [show p.erase v = q.erase v from hpq]
          _ = q := Finset.insert_erase hq.2
      have hF' : 𝔠 < Cardinal.mk
          ((fun p : Finset (W × ℕ) => p.erase v) '' {p | p ∈ F ∧ v ∈ p}) := by
        rw [mk_image_eq_of_injOn _ _ hinj]
        exact hFv
      obtain ⟨r', hr'⟩ := ih _ hF' (by
        rintro _ ⟨p, ⟨hp, hvp⟩, rfl⟩
        have := hcard p hp
        show (p.erase v).card ≤ k
        rw [Finset.card_erase_of_mem hvp]
        omega)
      refine ⟨insert v r', fun μ' => ?_⟩
      obtain ⟨_, ⟨p, ⟨hp, hvp⟩, rfl⟩, hsub, hne, hall⟩ := hr' μ'
      have hvr : v ∉ r' := fun h => absurd (hsub h) (Finset.notMem_erase v p)
      refine ⟨p, hp, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hvp (hsub.trans (Finset.erase_subset _ _))
      · intro heq
        apply hne
        show r' = p.erase v
        rw [← heq, Finset.erase_insert hvr]
      · intro w hw hwr
        apply hall w
        · exact Finset.mem_erase.mpr ⟨fun h => hwr (h ▸ Finset.mem_insert_self _ _), hw⟩
        · exact fun h => hwr (Finset.mem_insert_of_mem h)

theorem antichain (S : Set (Finset (W × ℕ)))
    (hcl : ∀ p ∈ S, ∃ x : W, (↑p : Set (W × ℕ)) ⊆ KK D (some x))
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ x : W,
      ¬ ((↑p : Set (W × ℕ)) ⊆ KK D (some x) ∧ (↑q : Set (W × ℕ)) ⊆ KK D (some x))) :
    Cardinal.mk S ≤ 𝔠 := by
  by_contra hbig
  have hbig' : 𝔠 < Cardinal.mk S := not_le.mp hbig
  have hex : ∃ N k : ℕ, 𝔠 < Cardinal.mk {p | p ∈ S ∧ p.card ≤ k ∧ ∀ v ∈ p, v.2 ≤ N} := by
    by_contra hno
    push Not at hno
    have hcov : S ⊆ ⋃ i : ULift.{u} (ℕ × ℕ),
        {p | p ∈ S ∧ p.card ≤ i.down.2 ∧ ∀ v ∈ p, v.2 ≤ i.down.1} := by
      intro p hp
      have hN : ∀ v ∈ p, v.2 ≤ p.sup Prod.snd := fun v hv => Finset.le_sup (f := Prod.snd) hv
      exact mem_iUnion.mpr ⟨⟨(p.sup Prod.snd, p.card)⟩, hp, le_rfl, hN⟩
    have h1 : Cardinal.mk S ≤ 𝔠 :=
      calc Cardinal.mk S ≤ Cardinal.mk (⋃ i : ULift.{u} (ℕ × ℕ),
            {p | p ∈ S ∧ p.card ≤ i.down.2 ∧ ∀ v ∈ p, v.2 ≤ i.down.1}) :=
            mk_le_mk_of_subset hcov
        _ ≤ Cardinal.mk (ULift.{u} (ℕ × ℕ)) * ⨆ i : ULift.{u} (ℕ × ℕ), Cardinal.mk
            {p | p ∈ S ∧ p.card ≤ i.down.2 ∧ ∀ v ∈ p, v.2 ≤ i.down.1} := mk_iUnion_le _
        _ ≤ ℵ₀ * 𝔠 := mul_le_mul' mk_le_aleph0 (ciSup_le' fun i => hno _ _)
        _ = 𝔠 := aleph0_mul_continuum
    exact hbig h1
  obtain ⟨N, k, hF⟩ := hex
  obtain ⟨r, hr⟩ := root D k _ hF (fun p hp => hp.2.1)
  have hA : ∀ μ, ∃ a ∈ {a : Finset W | ∃ p, (p ∈ S ∧ p.card ≤ k ∧ ∀ v ∈ p, v.2 ≤ N) ∧
      r ⊆ p ∧ r ≠ p ∧ a = (p \ r).image Prod.fst}, ∀ x ∈ a, μ < x := by
    intro μ
    obtain ⟨p, hp, hsub, hne, hall⟩ := hr μ
    refine ⟨(p \ r).image Prod.fst, ⟨p, hp, hsub, hne, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_sdiff] at hv
    exact hall v hv.1 hv.2
  obtain ⟨a, ⟨p, hp, hrp, hnep, rfl⟩, b, ⟨q, hq, hrq, hneq, rfl⟩, hfar⟩ := D.rect N _ _ hA hA
  have hex1 : ∃ v ∈ p, v ∉ r := by
    by_contra hc
    push Not at hc
    exact hnep (Finset.Subset.antisymm hrp hc)
  have hpq : p ≠ q := by
    rintro rfl
    obtain ⟨v, hv, hvr⟩ := hex1
    have hmem : v.1 ∈ (p \ r).image Prod.fst :=
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv, hvr⟩)
    exact lt_irrefl _ (D.far_lt _ _ _ (hfar _ hmem _ hmem))
  obtain ⟨xp, hxp⟩ := hcl p hp.1
  obtain ⟨xq, hxq⟩ := hcl q hq.1
  have hcross : ∀ v ∈ p, ∀ w ∈ q, Adj D v w := by
    intro v hv w hw
    by_cases hvr : v ∈ r
    · exact KK_clique D xq v w (hxq (Finset.mem_coe.mpr (hrq hvr))) (hxq (Finset.mem_coe.mpr hw))
    · by_cases hwr : w ∈ r
      · exact KK_clique D xp v w (hxp (Finset.mem_coe.mpr hv))
          (hxp (Finset.mem_coe.mpr (hrp hwr)))
      · have h1 := hfar v.1 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv, hvr⟩)) w.1
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩))
        exact Or.inr (Or.inl (far_le D N _ ((min_le_left _ _).trans (hp.2.2 v hv)) _ _ h1))
  have hclique : ∀ v ∈ p ∪ q, ∀ w ∈ p ∪ q, Adj D v w := by
    intro v hv w hw
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact KK_clique D xp v w (hxp (Finset.mem_coe.mpr hv)) (hxp (Finset.mem_coe.mpr hw))
    · exact hcross v hv w hw
    · exact adj_symm D (hcross w hw v hv)
    · exact KK_clique D xq v w (hxq (Finset.mem_coe.mpr hv)) (hxq (Finset.mem_coe.mpr hw))
  obtain ⟨x, hx⟩ := exists_KK D (p ∪ q) hclique
  exact hS p hp.1 q hq.1 hpq x
    ⟨fun v hv => hx (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hv))),
     fun v hv => hx (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hv)))⟩

end PartB

section PartC

variable {W : Type u} [LinearOrder W] (D : Walk W)

def ZS (_D : Walk W) : Type u := Option W

instance zsTop : TopologicalSpace (ZS D) where
  IsOpen U := ∀ z ∈ U, ∃ r : Finset (W × ℕ), (↑r : Set (W × ℕ)) ⊆ KK D z ∧
    {w : Option W | (↑r : Set (W × ℕ)) ⊆ KK D w} ⊆ U
  isOpen_univ := fun _ _ => ⟨∅, by simp, subset_univ _⟩
  isOpen_inter := fun U V hU hV z hz => by
    obtain ⟨r1, h1, h1'⟩ := hU z hz.1
    obtain ⟨r2, h2, h2'⟩ := hV z hz.2
    refine ⟨r1 ∪ r2, ?_, fun w hw => ⟨h1' ?_, h2' ?_⟩⟩
    · rw [Finset.coe_union]
      exact union_subset h1 h2
    · exact fun v hv => hw (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hv)))
    · exact fun v hv => hw (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hv)))
  isOpen_sUnion := fun S hS z hz => by
    obtain ⟨U, hU, hzU⟩ := hz
    obtain ⟨r, h1, h2⟩ := hS U hU z hzU
    exact ⟨r, h1, h2.trans (subset_sUnion_of_mem hU)⟩

theorem isOpen_ZS_iff (U : Set (ZS D)) : IsOpen U ↔ ∀ z ∈ U, ∃ r : Finset (W × ℕ),
    (↑r : Set (W × ℕ)) ⊆ KK D z ∧ {w : Option W | (↑r : Set (W × ℕ)) ⊆ KK D w} ⊆ U := Iff.rfl

theorem isOpen_basic (r : Finset (W × ℕ)) :
    IsOpen ({w : Option W | (↑r : Set (W × ℕ)) ⊆ KK D w} : Set (ZS D)) :=
  (isOpen_ZS_iff D _).mpr fun _ hz => ⟨r, hz, subset_rfl⟩

theorem open_none (U : Set (ZS D)) (hU : IsOpen U) (h : (none : Option W) ∈ U) :
    U = Set.univ := by
  obtain ⟨r, h1, h2⟩ := (isOpen_ZS_iff D U).mp hU none h
  rw [KK_none] at h1
  have hr : r = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp h1)
  subst hr
  exact Set.eq_univ_of_forall fun w => h2 (show (↑(∅ : Finset (W × ℕ)) : Set (W × ℕ)) ⊆ KK D w by
    rw [Finset.coe_empty]; exact empty_subset _)

theorem KK_countable (z : Option W) : (KK D z).Countable := by
  cases z with
  | none => rw [KK_none]; exact countable_empty
  | some x =>
    have hc : {v : W × ℕ | v.1 = x}.Countable := by
      refine (Set.countable_range (fun n : ℕ => (x, n))).mono ?_
      rintro ⟨a, n⟩ ha
      exact ⟨n, by rw [show a = x from ha]⟩
    refine (hc.union (D.bag x).finite_toSet.countable).mono ?_
    intro v hv
    rcases (mem_KK_some D x v).mp hv with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.mpr h.1)

instance zsFirst : FirstCountableTopology (ZS D) := ⟨fun z => by
  have hb : (nhds z).HasBasis (fun r : Finset (W × ℕ) => (↑r : Set (W × ℕ)) ⊆ KK D z)
      (fun r => ({w : Option W | (↑r : Set (W × ℕ)) ⊆ KK D w} : Set (ZS D))) := by
    refine ⟨fun U => ?_⟩
    rw [mem_nhds_iff]
    constructor
    · rintro ⟨V, hVU, hV, hzV⟩
      obtain ⟨r, h1, h2⟩ := (isOpen_ZS_iff D V).mp hV z hzV
      exact ⟨r, h1, h2.trans hVU⟩
    · rintro ⟨r, h1, h2⟩
      exact ⟨_, h2, isOpen_basic D r, h1⟩
  have hcount : {r : Finset (W × ℕ) | (↑r : Set (W × ℕ)) ⊆ KK D z}.Countable := by
    apply Set.countable_of_injective_of_countable_image
      (f := fun r : Finset (W × ℕ) => (↑r : Set (W × ℕ)))
    · exact fun a _ b _ hab => Finset.coe_injective hab
    · refine (Set.countable_ofPred_finite_subset (KK_countable D z)).mono ?_
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r.finite_toSet, hr⟩
  exact (Filter.HasCountableBasis.mk hb hcount).isCountablyGenerated⟩

theorem ZS_sep (x y : W) (hxy : x ≠ y) : ∃ U V : Set (ZS D), IsOpen U ∧ IsOpen V ∧
    (some x : Option W) ∈ U ∧ (some y : Option W) ∈ V ∧ Disjoint U V := by
  obtain ⟨n1, hn1⟩ := D.far_fin x y
  obtain ⟨n2, hn2⟩ := D.far_fin y x
  have hL : ∀ (z : W) (v : W × ℕ), v ∈ D.bag z → v.2 ≤ (D.bag z).sup Prod.snd :=
    fun z v hv => Finset.le_sup (f := Prod.snd) hv
  obtain ⟨n, h1, h2, h3, h4⟩ : ∃ n : ℕ, n1 ≤ n ∧ n2 ≤ n ∧ (D.bag x).sup Prod.snd < n ∧
      (D.bag y).sup Prod.snd < n :=
    ⟨n1 + n2 + (D.bag x).sup Prod.snd + (D.bag y).sup Prod.snd + 1,
      by omega, by omega, by omega, by omega⟩
  refine ⟨{w : Option W | (↑({(x, n)} : Finset (W × ℕ)) : Set (W × ℕ)) ⊆ KK D w},
    {w : Option W | (↑({(y, n)} : Finset (W × ℕ)) : Set (W × ℕ)) ⊆ KK D w},
    isOpen_basic D _, isOpen_basic D _, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.coe_singleton, mem_singleton_iff] at hv
    rw [hv]
    exact Or.inl rfl
  · intro v hv
    rw [Finset.coe_singleton, mem_singleton_iff] at hv
    rw [hv]
    exact Or.inl rfl
  · rw [Set.disjoint_left]
    intro w hwx hwy
    have hx : ((x, n) : W × ℕ) ∈ KK D w := hwx (by simp)
    have hy : ((y, n) : W × ℕ) ∈ KK D w := hwy (by simp)
    cases w with
    | none => rw [KK_none] at hx; exact hx
    | some z =>
      rcases KK_clique D z _ _ hx hy with h | h | h | h | h
      · exact hxy h
      · exact hn1 (far_le D _ _ ((le_min le_rfl le_rfl).trans' h1) _ _ h)
      · exact hn2 (far_le D _ _ ((le_min le_rfl le_rfl).trans' h2) _ _ h)
      · exact absurd (hL x _ h) (not_le.mpr h3)
      · exact absurd (hL y _ h) (not_le.mpr h4)

def XS (D : Walk W) (Q : Set ℝ) : Set (ℝ × ZS D) :=
  {p | (p.1 ∈ Q ∧ p.2 ≠ (none : Option W)) ∨ (p.1 ∉ Q ∧ p.2 = (none : Option W))}

variable (Q : Set ℝ)

theorem mem_XS (p : ℝ × ZS D) : p ∈ XS D Q ↔
    ((p.1 ∈ Q ∧ p.2 ≠ (none : Option W)) ∨ (p.1 ∉ Q ∧ p.2 = (none : Option W))) := Iff.rfl

theorem rat_interval (s : Set ℝ) (hs : IsOpen s) (t : ℝ) (ht : t ∈ s) :
    ∃ i : ℚ × ℚ, t ∈ Ioo (i.1 : ℝ) i.2 ∧ Ioo (i.1 : ℝ) i.2 ⊆ s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs t ht
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  refine ⟨(a, b), ⟨ha2, hb1⟩, fun s hs => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

theorem X_nbhd (O : Set (XS D Q)) (hO : IsOpen O) (p : XS D Q) (hp : p ∈ O) :
    ∃ i : ℚ × ℚ, ∃ B : Set (ZS D), IsOpen B ∧ p.1.1 ∈ Ioo (i.1 : ℝ) i.2 ∧ p.1.2 ∈ B ∧
      ∀ q : XS D Q, q.1.1 ∈ Ioo (i.1 : ℝ) i.2 → q.1.2 ∈ B → q ∈ O := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨s, v, hs, hv, hps, hpv, hsv⟩ := isOpen_prod_iff.mp hO' p.1.1 p.1.2 hp
  obtain ⟨i, hi1, hi2⟩ := rat_interval s hs _ hps
  exact ⟨i, v, hv, hi1, hpv, fun q hq1 hq2 => hsv ⟨hi2 hq1, hq2⟩⟩

theorem X_t2 : T2Space (XS D Q) := ⟨fun a b hab => by
  by_cases h1 : a.1.1 = b.1.1
  · have key : ∃ x y : W, x ≠ y ∧ a.1.2 = (some x : Option W) ∧ b.1.2 = (some y : Option W) := by
      rcases (mem_XS D Q a.1).mp a.2 with ⟨haQ, hane⟩ | ⟨haQ, han⟩
      · rcases (mem_XS D Q b.1).mp b.2 with ⟨hbQ, hbne⟩ | ⟨hbQ, hbn⟩
        · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hane
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hbne
          refine ⟨x, y, ?_, hx, hy⟩
          rintro rfl
          exact hab (Subtype.ext (Prod.ext h1 (hx.trans hy.symm)))
        · rw [h1] at haQ
          exact absurd haQ hbQ
      · rcases (mem_XS D Q b.1).mp b.2 with ⟨hbQ, hbne⟩ | ⟨hbQ, hbn⟩
        · rw [h1] at haQ
          exact absurd hbQ haQ
        · exact absurd (Subtype.ext (Prod.ext h1 (han.trans hbn.symm))) hab
    obtain ⟨x, y, hxy, hax, hby⟩ := key
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := ZS_sep D x y hxy
    have hcont : Continuous (fun p : XS D Q => p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    refine ⟨{p | p.1.2 ∈ U}, {p | p.1.2 ∈ V}, hU.preimage hcont, hV.preimage hcont, ?_, ?_, ?_⟩
    · show a.1.2 ∈ U
      rw [hax]; exact hxU
    · show b.1.2 ∈ V
      rw [hby]; exact hyV
    · exact Set.disjoint_left.mpr fun p hpU hpV => Set.disjoint_left.mp hdisj hpU hpV
  · have hcont : Continuous (fun p : XS D Q => p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    exact separated_by_continuous hcont h1⟩

theorem X_card (hQne : Q.Nonempty) : 𝔠 < Cardinal.mk (XS D Q) := by
  obtain ⟨q, hq⟩ := hQne
  have hinj : Function.Injective (fun w : W =>
      (⟨(q, (some w : Option W)), Or.inl ⟨hq, Option.some_ne_none w⟩⟩ : XS D Q)) := by
    intro w w' h
    exact Option.some.inj (congrArg (fun p : XS D Q => p.1.2) h)
  exact D.big.trans_le (mk_le_of_injective hinj)

theorem X_cellular (hQ1 : ∀ F : Set ℝ, IsClosed F → F ⊆ Q → F.Countable)
    (hQ2 : ∀ a b : ℝ, a < b → 𝔠 ≤ Cardinal.mk ↥(Ioo a b ∩ Q)) :
    ∀ 𝒞 : Set (Set (XS D Q)), (∀ U ∈ 𝒞, IsOpen U ∧ U.Nonempty) → 𝒞.PairwiseDisjoint id →
      ∃ Y : Set (XS D Q), IsLindelof Y ∧ ∀ U ∈ 𝒞, (U ∩ Y).Nonempty := by
  intro 𝒞 hopen hdisj
  have hQne : ∀ a b : ℝ, a < b → (Ioo a b ∩ Q).Nonempty := fun a b hab =>
    Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      ((aleph0_pos.trans_le aleph0_le_continuum).trans_le (hQ2 a b hab)).ne')
  obtain ⟨w0⟩ : Nonempty W :=
    mk_ne_zero_iff.mp (aleph0_pos.trans_le (aleph0_le_continuum.trans D.big.le)).ne'
  obtain ⟨q0, hq0⟩ := hQne 0 1 one_pos
  have key : ∀ C : Set (XS D Q), ∃ (i : ℚ × ℚ) (r : Finset (W × ℕ)) (x : W),
      (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) →
      ((i.1 : ℝ) < i.2 ∧ (↑r : Set (W × ℕ)) ⊆ KK D (some x) ∧
        ∀ q : XS D Q, q.1.1 ∈ Ioo (i.1 : ℝ) i.2 → (↑r : Set (W × ℕ)) ⊆ KK D q.1.2 → q ∈ C) := by
    intro C
    by_cases hC : C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)
    · obtain ⟨p, hp⟩ := (hopen C hC.1).2
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hC.2 p hp)
      obtain ⟨i, B, hB, hi, hpB, hsub⟩ := X_nbhd D Q C (hopen C hC.1).1 p hp
      obtain ⟨r, hr1, hr2⟩ := (isOpen_ZS_iff D B).mp hB _ hpB
      refine ⟨i, r, x, fun _ => ⟨hi.1.trans hi.2, ?_, fun q hq1 hq2 => hsub q hq1 (hr2 hq2)⟩⟩
      rw [← hx]
      exact hr1
    · exact ⟨(0, 0), ∅, w0, fun h => absurd h hC⟩
  choose iC rC xC hC using key
  have hsame : ∀ C C' : Set (XS D Q), (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) →
      (C' ∈ 𝒞 ∧ ∀ p ∈ C', p.1.2 ≠ (none : Option W)) → iC C = iC C' → ∀ x : W,
      (↑(rC C) : Set (W × ℕ)) ⊆ KK D (some x) → (↑(rC C') : Set (W × ℕ)) ⊆ KK D (some x) →
      C = C' := by
    intro C C' h1 h1' hi x hx hx'
    by_contra hne
    obtain ⟨t, ht⟩ := hQne _ _ (hC C h1).1
    have hmem1 := (hC C h1).2.2 ⟨(t, (some x : Option W)), Or.inl ⟨ht.2, Option.some_ne_none x⟩⟩
      ht.1 hx
    have ht' : t ∈ Ioo ((iC C').1 : ℝ) (iC C').2 := by rw [← hi]; exact ht.1
    have hmem2 := (hC C' h1').2.2
      ⟨(t, (some x : Option W)), Or.inl ⟨ht.2, Option.some_ne_none x⟩⟩ ht' hx'
    exact Set.disjoint_left.mp (hdisj h1.1 h1'.1 hne) hmem1 hmem2
  have hinjI : ∀ i : ℚ × ℚ, ∃ f : Set (XS D Q) → ℝ,
      InjOn f {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i} ∧
      ∀ C ∈ {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i},
        f C ∈ Ioo (i.1 : ℝ) i.2 ∩ Q := by
    intro i
    by_cases hi : (i.1 : ℝ) < i.2
    · have hrinj : InjOn rC {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i} := by
        intro C hC1 C' hC1' heq
        refine hsame C C' hC1.1 hC1'.1 (hC1.2.trans hC1'.2.symm) (xC C) (hC C hC1.1).2.1 ?_
        rw [← heq]
        exact (hC C hC1.1).2.1
      have hcard : Cardinal.mk
          (rC '' {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i}) ≤ 𝔠 := by
        apply antichain D
        · rintro _ ⟨C, hC1, rfl⟩
          exact ⟨xC C, (hC C hC1.1).2.1⟩
        · rintro _ ⟨C, hC1, rfl⟩ _ ⟨C', hC1', rfl⟩ hne x ⟨hx, hx'⟩
          exact hne (congrArg rC (hsame C C' hC1.1 hC1'.1 (hC1.2.trans hC1'.2.symm) x hx hx'))
      have hcls : Cardinal.mk
          ↥{C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i} ≤ 𝔠 := by
        rw [← mk_image_eq_of_injOn _ _ hrinj]
        exact hcard
      have hle : Cardinal.lift.{0}
          (Cardinal.mk ↥{C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i}) ≤
          Cardinal.lift.{u} (Cardinal.mk ↥(Ioo (i.1 : ℝ) i.2 ∩ Q)) := by
        refine (lift_le.mpr hcls).trans ?_
        rw [lift_continuum, ← lift_continuum.{u, 0}]
        exact lift_le.mpr (hQ2 _ _ hi)
      obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
      classical
      refine ⟨fun C => if h : C ∈ {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ iC C = i}
        then (e ⟨C, h⟩ : ℝ) else 0, ?_, ?_⟩
      · intro C h C' h' heq
        simp only [dif_pos h, dif_pos h'] at heq
        exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      · intro C h
        simp only [dif_pos h]
        exact (e ⟨C, h⟩).2
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro C hC1
        exact absurd (hC1.2 ▸ (hC C hC1.1).1) hi
      · intro C hC1
        exact absurd (hC1.2 ▸ (hC C hC1.1).1) hi
  choose fI hfI1 hfI2 using hinjI
  have hy : ∀ C : Set (XS D Q), ∃ y : XS D Q, (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) →
      (y ∈ C ∧ y.1.1 = fI (iC C) C) := by
    intro C
    by_cases h1 : C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)
    · have ht := hfI2 (iC C) C ⟨h1, rfl⟩
      exact ⟨⟨(fI (iC C) C, (some (xC C) : Option W)), Or.inl ⟨ht.2, Option.some_ne_none _⟩⟩,
        fun _ => ⟨(hC C h1).2.2 _ ht.1 (hC C h1).2.1, rfl⟩⟩
    · exact ⟨⟨(q0, (some w0 : Option W)), Or.inl ⟨hq0.2, Option.some_ne_none _⟩⟩,
        fun h => absurd h h1⟩
  choose yC hyC using hy
  refine ⟨{p | p.1.2 = (none : Option W)} ∪
    yC '' {C | C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)}, ?_, ?_⟩
  · rw [isLindelof_iff_countable_subcover]
    intro ι U hUo hcov
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨∅, countable_empty, fun y hy => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.mp (hcov hy)
      exact isEmptyElim i
    have hJ : ∀ j : ℚ × ℚ, ∃ i : ι, (∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i) →
        {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i := by
      intro j
      by_cases h : ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.arbitrary ι, fun h' => absurd h' h⟩
    choose idx hidx using hJ
    have hGQ : (⋃ j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i},
        Ioo (j.1 : ℝ) j.2)ᶜ ⊆ Q := by
      intro t ht
      by_contra htQ
      apply ht
      have hmem : (⟨(t, (none : Option W)), Or.inr ⟨htQ, rfl⟩⟩ : XS D Q) ∈ ⋃ i, U i :=
        hcov (Or.inl rfl)
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      obtain ⟨j, B, hB, hj, hpB, hsub⟩ := X_nbhd D Q (U i) (hUo i) _ hi
      have hBu : B = Set.univ := open_none D B hB hpB
      refine mem_biUnion (show j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i}
        from ⟨i, fun q hq => hsub q hq ?_⟩) hj
      rw [hBu]
      exact mem_univ _
    have hGc := hQ1 _ (isOpen_biUnion fun (j : ℚ × ℚ) _ => isOpen_Ioo).isClosed_compl hGQ
    have h2 : {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ fI (iC C) C ∈
        (⋃ j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i},
        Ioo (j.1 : ℝ) j.2)ᶜ}.Countable := by
      apply Set.countable_of_injective_of_countable_image (f := fun C => (iC C, fI (iC C) C))
      · intro C hC1 C' hC1' heq
        have e1 : iC C = iC C' := congrArg Prod.fst heq
        have e2 : fI (iC C) C = fI (iC C') C' := congrArg Prod.snd heq
        rw [← e1] at e2
        exact hfI1 (iC C) ⟨hC1.1, rfl⟩ ⟨hC1'.1, e1.symm⟩ e2
      · refine ((Set.countable_univ (α := ℚ × ℚ)).prod hGc).mono ?_
        rintro _ ⟨C, hC1, rfl⟩
        exact ⟨mem_univ _, hC1.2⟩
    have hi2 : ∀ C : Set (XS D Q), ∃ i : ι, (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) →
        yC C ∈ U i := by
      intro C
      by_cases h1 : C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (Or.inr ⟨C, h1, rfl⟩))
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.arbitrary ι, fun h => absurd h h1⟩
    choose i2 hi2 using hi2
    refine ⟨idx '' {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i} ∪
      i2 '' {C | (C ∈ 𝒞 ∧ ∀ p ∈ C, p.1.2 ≠ (none : Option W)) ∧ fI (iC C) C ∈
        (⋃ j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i},
        Ioo (j.1 : ℝ) j.2)ᶜ},
      ((Set.to_countable _).image _).union (h2.image _), ?_⟩
    intro y hy
    by_cases hG : y.1.1 ∈ ⋃ j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i},
        Ioo (j.1 : ℝ) j.2
    · obtain ⟨j, hjJ, hj⟩ := mem_iUnion₂.mp hG
      exact mem_biUnion (Or.inl ⟨j, hjJ, rfl⟩) (hidx j hjJ hj)
    · rcases hy with hyn | ⟨C, hC1, rfl⟩
      · exfalso
        rcases (mem_XS D Q y.1).mp y.2 with ⟨-, hne⟩ | ⟨hnQ, -⟩
        · exact hne hyn
        · exact hnQ (hGQ hG)
      · have hmem : fI (iC C) C ∈
            (⋃ j ∈ {j : ℚ × ℚ | ∃ i, {p : XS D Q | p.1.1 ∈ Ioo (j.1 : ℝ) j.2} ⊆ U i},
            Ioo (j.1 : ℝ) j.2)ᶜ := by
          rw [← (hyC C hC1).2]
          exact hG
        exact mem_biUnion (Or.inr ⟨C, ⟨hC1, hmem⟩, rfl⟩) (hi2 C hC1)
  · intro U hU
    by_cases h : ∀ p ∈ U, p.1.2 ≠ (none : Option W)
    · exact ⟨yC U, (hyC U ⟨hU, h⟩).1, Or.inr ⟨U, ⟨hU, h⟩, rfl⟩⟩
    · push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact ⟨p, hp, Or.inl hpn⟩

end PartC

theorem card_closed_le : Cardinal.mk {F : Set ℝ | IsClosed F ∧ ¬ F.Countable} ≤ 𝔠 := by
  have hinj : InjOn (fun F : Set ℝ => {i : ℚ × ℚ | Ioo (i.1 : ℝ) i.2 ⊆ Fᶜ})
      {F : Set ℝ | IsClosed F ∧ ¬ F.Countable} := by
    intro F hF F' hF' heq
    have hsub : ∀ G G' : Set ℝ, IsClosed G → {i : ℚ × ℚ | Ioo (i.1 : ℝ) i.2 ⊆ Gᶜ} =
        {i : ℚ × ℚ | Ioo (i.1 : ℝ) i.2 ⊆ G'ᶜ} → Gᶜ ⊆ G'ᶜ := by
      intro G G' hG h x hx
      obtain ⟨i, hi1, hi2⟩ := rat_interval _ hG.isOpen_compl x hx
      have hi3 : i ∈ {i : ℚ × ℚ | Ioo (i.1 : ℝ) i.2 ⊆ G'ᶜ} := by
        rw [← h]
        exact hi2
      exact hi3 hi1
    exact compl_injective (Subset.antisymm (hsub F F' hF.1 heq) (hsub F' F hF'.1 heq.symm))
  have hset : Cardinal.mk (Set (ℚ × ℚ)) = 𝔠 := by
    rw [mk_set, mk_eq_aleph0, two_power_aleph0]
  calc Cardinal.mk {F : Set ℝ | IsClosed F ∧ ¬ F.Countable}
      = Cardinal.mk ((fun F : Set ℝ => {i : ℚ × ℚ | Ioo (i.1 : ℝ) i.2 ⊆ Fᶜ}) ''
          {F : Set ℝ | IsClosed F ∧ ¬ F.Countable}) := (mk_image_eq_of_injOn _ _ hinj).symm
    _ ≤ Cardinal.mk (Set (ℚ × ℚ)) := mk_set_le _
    _ = 𝔠 := hset

theorem card_uncountable_closed (F : Set ℝ) (hF : IsClosed F) (hnc : ¬ F.Countable) :
    𝔠 ≤ Cardinal.mk F := by
  obtain ⟨f, hf1, -, hf3⟩ := hF.exists_nat_bool_injection_of_not_countable hnc
  have h1 : Cardinal.mk (ℕ → Bool) = 𝔠 := by simp
  calc 𝔠 = Cardinal.mk (ℕ → Bool) := h1.symm
    _ = Cardinal.mk (range f) := (mk_range_eq f hf3).symm
    _ ≤ Cardinal.mk F := mk_le_mk_of_subset hf1

theorem exists_bernstein : ∃ Q : Set ℝ, (∀ F : Set ℝ, IsClosed F → F ⊆ Q → F.Countable) ∧
    (∀ a b : ℝ, a < b → 𝔠 ≤ Cardinal.mk ↥(Ioo a b ∩ Q)) := by
  have hI : Cardinal.mk (Cardinal.continuum.{0}).ord.ToType = 𝔠 := mk_ord_toType _
  obtain ⟨i₀⟩ : Nonempty (Cardinal.continuum.{0}).ord.ToType := by
    rw [← mk_ne_zero_iff, hI]
    exact (lt_of_lt_of_le aleph0_pos aleph0_le_continuum).ne'
  have hJ : Cardinal.mk (↥{F : Set ℝ | IsClosed F ∧ ¬ F.Countable} × Bool ×
      (Cardinal.continuum.{0}).ord.ToType) ≤ Cardinal.mk (Cardinal.continuum.{0}).ord.ToType := by
    have hB : Cardinal.mk Bool ≤ 𝔠 := (lt_aleph0_of_finite Bool).le.trans aleph0_le_continuum
    simp only [mk_prod, lift_id, hI]
    calc Cardinal.mk ↥{F : Set ℝ | IsClosed F ∧ ¬ F.Countable} * (Cardinal.mk Bool * 𝔠)
        ≤ 𝔠 * (𝔠 * 𝔠) := mul_le_mul' card_closed_le (mul_le_mul' hB le_rfl)
      _ = 𝔠 := by rw [continuum_mul_self, continuum_mul_self]
  obtain ⟨φ⟩ := (Cardinal.le_def _ _).mp hJ
  have hnonJ : Nonempty (↥{F : Set ℝ | IsClosed F ∧ ¬ F.Countable} × Bool ×
      (Cardinal.continuum.{0}).ord.ToType) :=
    ⟨(⟨Set.univ, isClosed_univ, Cardinal.not_countable_real⟩, true, i₀)⟩
  have hg : ∀ j, Function.invFun φ (φ j) = j := Function.leftInverse_invFun φ.injective
  have hstep : ∀ (i : (Cardinal.continuum.{0}).ord.ToType) (prev : Set ℝ),
      Cardinal.mk prev < 𝔠 → ∃ x, x ∈ ((Function.invFun φ i).1 : Set ℝ) ∧ x ∉ prev := by
    intro i prev hprev
    by_contra hcon
    push Not at hcon
    have h1 : 𝔠 ≤ Cardinal.mk ((Function.invFun φ i).1 : Set ℝ) :=
      card_uncountable_closed _ (Function.invFun φ i).1.2.1 (Function.invFun φ i).1.2.2
    exact absurd (h1.trans (mk_le_mk_of_subset hcon)) (not_le.mpr hprev)
  obtain ⟨s, hs⟩ : ∃ s : (Cardinal.continuum.{0}).ord.ToType → ℝ, ∀ i, s i =
      Classical.epsilon (fun x => x ∈ ((Function.invFun φ i).1 : Set ℝ) ∧ ∀ j, j < i → x ≠ s j) :=
    ⟨wellFounded_lt.fix (fun i rec => Classical.epsilon
      (fun x => x ∈ ((Function.invFun φ i).1 : Set ℝ) ∧ ∀ j (hj : j < i), x ≠ rec j hj)),
      fun i => wellFounded_lt.fix_eq _ i⟩
  have hspec : ∀ i, s i ∈ ((Function.invFun φ i).1 : Set ℝ) ∧ ∀ j, j < i → s i ≠ s j := by
    intro i
    have hex : ∃ x, x ∈ ((Function.invFun φ i).1 : Set ℝ) ∧ ∀ j, j < i → x ≠ s j := by
      obtain ⟨x, hx, hxn⟩ := hstep i (s '' Iio i)
        (lt_of_le_of_lt mk_image_le (mk_Iio_lt_ord i))
      exact ⟨x, hx, fun j hj h => hxn ⟨j, hj, h.symm⟩⟩
    have h := Classical.epsilon_spec hex
    rw [← hs i] at h
    exact h
  have hsinj : Function.Injective s := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hspec j).2 i h hij.symm
    · exact (hspec i).2 j h hij
  refine ⟨s '' {i | (Function.invFun φ i).2.1 = true}, ?_, ?_⟩
  · intro F hF hFQ
    by_contra hnc
    have h1 := (hspec (φ (⟨F, hF, hnc⟩, false, i₀))).1
    rw [hg] at h1
    obtain ⟨i', hi', heq⟩ := hFQ h1
    have h2 := hsinj heq
    have hi'' : (Function.invFun φ i').2.1 = true := hi'
    rw [h2, hg] at hi''
    exact Bool.false_ne_true hi''
  · intro a b hab
    have hlt : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
    have hnc : ¬ (Icc ((2 * a + b) / 3) ((a + 2 * b) / 3)).Countable := by
      intro hc
      have h1 := hc.le_aleph0
      rw [mk_Icc_real hlt] at h1
      exact absurd h1 (not_le.mpr aleph0_lt_continuum)
    have hmem : ∀ k : (Cardinal.continuum.{0}).ord.ToType,
        s (φ (⟨Icc ((2 * a + b) / 3) ((a + 2 * b) / 3), isClosed_Icc, hnc⟩, true, k)) ∈
          Ioo a b ∩ s '' {i | (Function.invFun φ i).2.1 = true} := by
      intro k
      have h1 := (hspec (φ (⟨Icc ((2 * a + b) / 3) ((a + 2 * b) / 3), isClosed_Icc, hnc⟩,
        true, k))).1
      rw [hg] at h1
      refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, _, ?_, rfl⟩
      show (Function.invFun φ _).2.1 = true
      rw [hg]
    have hinj : Function.Injective (fun k : (Cardinal.continuum.{0}).ord.ToType =>
        (⟨_, hmem k⟩ : ↥(Ioo a b ∩ s '' {i | (Function.invFun φ i).2.1 = true}))) := by
      intro k k' h
      have h1 := hsinj (congrArg Subtype.val h)
      have h2 := φ.injective h1
      exact congrArg (fun j : (↥{F : Set ℝ | IsClosed F ∧ ¬ F.Countable} × Bool ×
        (Cardinal.continuum.{0}).ord.ToType) => j.2.2) h2
    calc 𝔠 = Cardinal.mk (Cardinal.continuum.{0}).ord.ToType := hI.symm
      _ ≤ _ := mk_le_of_injective hinj

theorem W_props : (∀ w : (Order.succ Cardinal.continuum.{u}).ord.ToType,
    Cardinal.mk (Iic w) ≤ 𝔠) ∧
    𝔠 < Cardinal.mk (Order.succ Cardinal.continuum.{u}).ord.ToType := by
  constructor
  · intro w
    have h1 : Cardinal.mk (Iio w) ≤ 𝔠 := Order.lt_succ_iff.mp (mk_Iio_lt_ord w)
    rw [← Iio_insert]
    refine mk_insert_le.trans ((add_le_add h1 ?_).trans continuum_add_self.le)
    exact (one_lt_aleph0.trans_le aleph0_le_continuum).le
  · rw [mk_ord_toType]
    exact Order.lt_succ _

theorem counterexample : ∃ (X : Type u) (t : TopologicalSpace X), @T2Space X t ∧
    @FirstCountableTopology X t ∧
    (∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, @IsOpen X t U ∧ U.Nonempty) → 𝒞.PairwiseDisjoint id →
      ∃ Y : Set X, @IsLindelof X t Y ∧ ∀ U ∈ 𝒞, (U ∩ Y).Nonempty) ∧
    Cardinal.continuum < Cardinal.mk X := by
  obtain ⟨hIic, hbig⟩ := W_props.{u}
  obtain ⟨D⟩ := walk_exists hIic hbig
  obtain ⟨Q, hQ1, hQ2⟩ := exists_bernstein
  have hQne : Q.Nonempty :=
    (Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      ((aleph0_pos.trans_le aleph0_le_continuum).trans_le (hQ2 0 1 one_pos)).ne')).mono
      inter_subset_right
  exact ⟨↥(XS D Q), inferInstance, X_t2 D Q, inferInstance, X_cellular D Q hQ1 hQ2,
    X_card D Q hQne⟩

end OMA.Mo286136

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286136.main) := by
  intro h
  obtain ⟨X, t, h2, h1, hCL, hcard⟩ := OMA.Mo286136.counterexample
  exact absurd (@h X t h2 h1 hCL) (not_le.mpr hcard)

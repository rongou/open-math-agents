/-
SPDX-License-Identifier: Apache-2.0
Formal statement by huddster2000 (upstream commit 5d9d7088c5e2b973bea2047bd42322a30afa21a7).
Proof from @alinamuliak (PR #247313, commit a982f814e3c5f824239f31619bda6e98a8ba83b4).
Source: https://github.com/lefttosolve2/open-math-agents/blob/a982f814e3c5f824239f31619bda6e98a8ba83b4/proofs/mo-511982.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_511982

open Set Topology

namespace OMA.Bing

structure Pt {R : Type} (G : Set R) (s : R → R) where
  val : R
  prop : val ∉ G

theorem Pt.eq_of_val {R : Type} {G : Set R} {s : R → R} {x y : Pt G s} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

variable {R : Type} [TopologicalSpace R] {G : Set R} {s : R → R}

instance topPt (G : Set R) (s : R → R) : TopologicalSpace (Pt G s) where
  IsOpen U := ∀ x ∈ U, ∃ N : Set R, IsOpen N ∧ x.val ∈ N ∧ s x.val ∈ N ∧
      ∀ y : Pt G s, y.val ∈ N → s y.val = y.val → y ∈ U
  isOpen_univ := fun _ _ => ⟨univ, isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨N, hN, h1, h2, h3⟩ := hU x hx.1
    obtain ⟨N', hN', h1', h2', h3'⟩ := hV x hx.2
    exact ⟨N ∩ N', hN.inter hN', ⟨h1, h1'⟩, ⟨h2, h2'⟩,
      fun y hy hb => ⟨h3 y hy.1 hb, h3' y hy.2 hb⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨N, hN, h1, h2, h3⟩ := hS U hU x hxU
    exact ⟨N, hN, h1, h2, fun y hy hb => ⟨U, hU, h3 y hy hb⟩⟩

theorem isOpen_pt {U : Set (Pt G s)} : IsOpen U ↔ ∀ x ∈ U, ∃ N : Set R, IsOpen N ∧ x.val ∈ N ∧
    s x.val ∈ N ∧ ∀ y : Pt G s, y.val ∈ N → s y.val = y.val → y ∈ U := Iff.rfl

theorem isOpen_basic (N : Set R) (hN : IsOpen N) (x : Pt G s) (h1 : x.val ∈ N)
    (h2 : s x.val ∈ N) :
    IsOpen {y : Pt G s | y = x ∨ (y.val ∈ N ∧ s y.val = y.val)} := by
  rw [isOpen_pt]
  intro y hy
  rcases hy with rfl | ⟨hy1, hy2⟩
  · exact ⟨N, hN, h1, h2, fun z hz hb => Or.inr ⟨hz, hb⟩⟩
  · exact ⟨N, hN, hy1, by rw [hy2]; exact hy1, fun z hz hb => Or.inr ⟨hz, hb⟩⟩

structure Good (G : Set R) (s : R → R) : Prop where
  inv : ∀ r, s (s r) = r
  g1 : ∀ r, r ∈ G → s r ∉ G
  g2 : ∀ r, r ∉ G → s r ≠ r → s r ∈ G
  dense : Dense {r : R | s r = r}
  gen : ∀ U V : Set R, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → ∃ r, r ∈ U ∧ s r ∈ V

theorem Good.base_notG (h : Good G s) {r : R} (hr : s r = r) : r ∉ G := by
  intro hG
  have := h.g1 r hG
  rw [hr] at this
  exact this hG

theorem Good.inj (h : Good G s) {a b : R} (hab : s a = s b) : a = b := by
  have := congrArg s hab
  rwa [h.inv, h.inv] at this

noncomputable def owner (h : Good G s) (r : R) : Pt G s := by
  classical
  exact if hr : r ∈ G then ⟨s r, h.g1 r hr⟩ else ⟨r, hr⟩

theorem owner_spec (h : Good G s) (r : R) :
    r = (owner h r).val ∨ r = s (owner h r).val := by
  classical
  unfold owner
  by_cases hr : r ∈ G
  · rw [dif_pos hr]; right; exact (h.inv r).symm
  · rw [dif_neg hr]; left; rfl

theorem feet_ne (h : Good G s) {x y : Pt G s} (hxy : x ≠ y) :
    x.val ≠ y.val ∧ x.val ≠ s y.val ∧ s x.val ≠ y.val ∧ s x.val ≠ s y.val := by
  have h0 : x.val ≠ y.val := fun e => hxy (Pt.eq_of_val e)
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro e
    by_cases hy : s y.val = y.val
    · exact h0 (e.trans hy)
    · exact x.prop (e ▸ h.g2 _ y.prop hy)
  · intro e
    by_cases hx : s x.val = x.val
    · exact h0 (hx.symm.trans e)
    · exact y.prop (e ▸ h.g2 _ x.prop hx)
  · intro e
    exact h0 (h.inj e)

theorem t2 [T2Space R] (h : Good G s) : T2Space (Pt G s) := by
  constructor
  intro x y hxy
  obtain ⟨h1, h2, h3, h4⟩ := feet_ne h hxy
  have hd : Disjoint ({x.val, s x.val} : Set R) {y.val, s y.val} := by
    rw [Set.disjoint_left]
    rintro a (rfl | rfl) (e | e)
    · exact h1 e
    · exact h2 e
    · exact h3 e
    · exact h4 e
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (Set.toFinite ({x.val, s x.val} : Set R)).isCompact
    (Set.toFinite ({y.val, s y.val} : Set R)).isCompact hd
  refine ⟨_, _, isOpen_basic U hU x (hxU (by simp)) (hxU (by simp)),
    isOpen_basic V hV y (hyV (by simp)) (hyV (by simp)), Or.inl rfl, Or.inl rfl, ?_⟩
  rw [Set.disjoint_left]
  rintro z (rfl | ⟨hz1, _⟩) (hz | ⟨hz2, _⟩)
  · exact hxy hz
  · exact Set.disjoint_left.1 hUV (hxU (by simp)) hz2
  · subst hz
    exact Set.disjoint_left.1 hUV hz1 (hyV (by simp))
  · exact Set.disjoint_left.1 hUV hz1 hz2

theorem preconn [T1Space R] (h : Good G s) (M : Set (Pt G s)) (hM : M.Finite) :
    IsPreconnected (Mᶜ : Set (Pt G s)) := by
  intro u v hu hv hcov hnu hnv
  by_contra hcon
  have hempty : ∀ y : Pt G s, y ∉ M → y ∈ u → y ∈ v → False := fun y h1 h2 h3 =>
    hcon ⟨y, h1, h2, h3⟩
  let FM : Set R := (fun x : Pt G s => x.val) '' M ∪ (fun x : Pt G s => s x.val) '' M
  have hFMc : IsClosed FM := ((hM.image _).union (hM.image _)).isClosed
  have hfeet : ∀ p : Pt G s, p ∉ M → p.val ∉ FM ∧ s p.val ∉ FM := by
    intro p hp
    constructor
    · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
      · exact hp (Pt.eq_of_val e.symm ▸ hm)
      · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
        exact (feet_ne h hne).2.1 e.symm
    · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
      · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
        exact (feet_ne h hne).2.2.1 e.symm
      · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
        exact (feet_ne h hne).2.2.2 e.symm
  let O : Set (Pt G s) → Set R := fun w => {r | ∃ N : Set R, IsOpen N ∧ r ∈ N ∧ N ⊆ FMᶜ ∧
    ∀ y : Pt G s, y.val ∈ N → s y.val = y.val → y ∈ w}
  have hOopen : ∀ w, IsOpen (O w) := by
    intro w
    rw [isOpen_iff_forall_mem_open]
    rintro r ⟨N, hN, hr, hsub, hw⟩
    exact ⟨N, fun r' hr' => ⟨N, hN, hr', hsub, hw⟩, hN, hr⟩
  have hdisj : ∀ r, r ∈ O u → r ∈ O v → False := by
    rintro r ⟨N, hN, hr, hsub, hw⟩ ⟨N', hN', hr', _, hw'⟩
    obtain ⟨b, hb, hbase⟩ := h.dense.inter_open_nonempty (N ∩ N') (hN.inter hN') ⟨r, hr, hr'⟩
    have hbase' : s b = b := hbase
    let y : Pt G s := ⟨b, h.base_notG hbase'⟩
    have hyM : y ∉ M := fun hy => hsub hb.1 (Or.inl ⟨y, hy, rfl⟩)
    exact hempty y hyM (hw y hb.1 hbase') (hw' y hb.2 hbase')
  have hin : ∀ w, IsOpen w → ∀ p : Pt G s, p ∉ M → p ∈ w → p.val ∈ O w ∧ s p.val ∈ O w := by
    intro w hw p hpM hp
    obtain ⟨N, hN, h1, h2, h3⟩ := hw p hp
    obtain ⟨f1, f2⟩ := hfeet p hpM
    have hopen : IsOpen (N ∩ FMᶜ) := hN.inter hFMc.isOpen_compl
    exact ⟨⟨N ∩ FMᶜ, hopen, ⟨h1, f1⟩, inter_subset_right, fun y hy hb => h3 y hy.1 hb⟩,
      ⟨N ∩ FMᶜ, hopen, ⟨h2, f2⟩, inter_subset_right, fun y hy hb => h3 y hy.1 hb⟩⟩
  obtain ⟨p, hpM, hpu⟩ := hnu
  obtain ⟨q, hqM, hqv⟩ := hnv
  obtain ⟨r, hr, hsr⟩ := h.gen (O u) (O v) (hOopen u) (hOopen v)
    ⟨p.val, (hin u hu p hpM hpu).1⟩ ⟨q.val, (hin v hv q hqM hqv).1⟩
  have hrF : r ∉ FM := by
    obtain ⟨N, _, hrN, hsub, _⟩ := hr
    exact hsub hrN
  have hownM : owner h r ∉ M := by
    intro hm
    rcases owner_spec h r with e | e
    · exact hrF (Or.inl ⟨owner h r, hm, e.symm⟩)
    · exact hrF (Or.inr ⟨owner h r, hm, e.symm⟩)
  have hsr' : ∀ w, (owner h r).val ∈ O w → s (owner h r).val ∈ O w → r ∈ O w ∧ s r ∈ O w := by
    intro w a b
    rcases owner_spec h r with e | e
    · rw [← e] at a b; exact ⟨a, b⟩
    · have e2 : s r = (owner h r).val := by
        have e3 := congrArg s e
        rwa [h.inv] at e3
      rw [← e] at b; rw [← e2] at a; exact ⟨b, a⟩
  rcases hcov hownM with hw | hw
  · obtain ⟨a, b⟩ := hin u hu _ hownM hw
    exact hdisj (s r) (hsr' u a b).2 hsr
  · obtain ⟨a, b⟩ := hin v hv _ hownM hw
    exact hdisj r hr (hsr' v a b).1

theorem hclosed [CompactSpace R] (h : Good G s) (U : Pt G s → Set (Pt G s))
    (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z) :
    ∃ t : Finset (Pt G s), Dense (⋃ z ∈ t, U z) := by
  classical
  have hex : ∀ r : R, ∃ N : Set R, IsOpen N ∧ r ∈ N ∧
      ∀ y : Pt G s, y.val ∈ N → s y.val = y.val → y ∈ U (owner h r) := by
    intro r
    obtain ⟨N, hN, h1, h2, h3⟩ := hU (owner h r) (owner h r) (hmem _)
    refine ⟨N, hN, ?_, h3⟩
    rcases owner_spec h r with e | e
    · rw [e]; exact h1
    · rw [e]; exact h2
  choose N hN hrN hNU using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover N hN
    (fun r _ => mem_iUnion.2 ⟨r, hrN r⟩)
  refine ⟨t.image (owner h), ?_⟩
  rw [dense_iff_inter_open]
  rintro W hW ⟨x, hx⟩
  obtain ⟨N', hN', h1, _, h3⟩ := hW x hx
  obtain ⟨b, hb, hbase⟩ := h.dense.inter_open_nonempty N' hN' ⟨x.val, h1⟩
  have hbase' : s b = b := hbase
  let y : Pt G s := ⟨b, h.base_notG hbase'⟩
  have hyW : y ∈ W := h3 y hb hbase'
  obtain ⟨r, hr, hbr⟩ : ∃ r ∈ t, b ∈ N r := by
    have := ht (mem_univ b)
    simpa using this
  refine ⟨y, hyW, ?_⟩
  simp only [mem_iUnion, Finset.mem_image]
  exact ⟨owner h r, ⟨r, hr, rfl⟩, hNU r y hbr hbase'⟩

end OMA.Bing

namespace OMA.Gen

theorem not_homeo {X : Type} [TopologicalSpace X] [T2Space X] (b : X) (hb : ¬ IsOpen ({b} : Set X))
    (hc : ∀ U : X → Set X, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
      ∃ t : Finset X, Dense (⋃ z ∈ t, U z))
    (e : X ≃ₜ ↥({b}ᶜ : Set X)) : False := by
  have hne : ∀ x : X, (e x).val ≠ b := fun x => (e x).2
  choose U W hU hW hxU hbW hdisj using fun x => t2_separation (hne x)
  obtain ⟨t, ht⟩ := hc (fun x => e ⁻¹' (Subtype.val ⁻¹' U x))
    (fun x => (hU x).preimage (continuous_subtype_val.comp e.continuous)) (fun x => hxU x)
  have hWt : IsOpen (⋂ x ∈ t, W x) := isOpen_biInter_finset (fun x _ => hW x)
  have hbWt : b ∈ ⋂ x ∈ t, W x := by
    simp only [mem_iInter]
    exact fun x _ => hbW x
  have hz : ∃ z, z ∈ ⋂ x ∈ t, W x ∧ z ≠ b := by
    by_contra hcon
    have hcon' : ∀ z, z ∈ ⋂ x ∈ t, W x → z = b := fun z hz =>
      Classical.byContradiction (fun hne => hcon ⟨z, hz, hne⟩)
    apply hb
    have : ({b} : Set X) = ⋂ x ∈ t, W x := by
      ext z
      constructor
      · intro hz; rw [mem_singleton_iff] at hz; rw [hz]; exact hbWt
      · intro hz; exact hcon' z hz
    rw [this]; exact hWt
  obtain ⟨z, hzW, hzb⟩ := hz
  have hΩ : IsOpen (e ⁻¹' (Subtype.val ⁻¹' (⋂ x ∈ t, W x))) :=
    hWt.preimage (continuous_subtype_val.comp e.continuous)
  have hΩne : (e ⁻¹' (Subtype.val ⁻¹' (⋂ x ∈ t, W x))).Nonempty := by
    refine ⟨e.symm ⟨z, hzb⟩, ?_⟩
    simp only [mem_preimage, Homeomorph.apply_symm_apply]
    exact hzW
  obtain ⟨p, hp1, hp2⟩ := (dense_iff_inter_open.1 ht) _ hΩ hΩne
  simp only [mem_iUnion] at hp2
  obtain ⟨x, hxt, hpx⟩ := hp2
  have h1 : (e p).val ∈ W x := by
    have := hp1
    simp only [mem_preimage, mem_iInter] at this
    exact this x hxt
  exact Set.disjoint_left.1 (hdisj x) hpx h1

theorem not_isOpen_singleton {X : Type} [TopologicalSpace X] [T1Space X] [PreconnectedSpace X]
    (b c : X) (hbc : c ≠ b) : ¬ IsOpen ({b} : Set X) := by
  intro ho
  have hcl : IsClopen ({b} : Set X) := ⟨isClosed_singleton, ho⟩
  have := hcl.eq_univ ⟨b, rfl⟩
  have hc : c ∈ ({b} : Set X) := by rw [this]; trivial
  exact hbc hc

theorem sub_homeo {X : Type} [TopologicalSpace X] (b : X) (y : ↥({b}ᶜ : Set X)) :
    Nonempty (↥({y}ᶜ : Set ↥({b}ᶜ : Set X)) ≃ₜ ↥({b, y.val}ᶜ : Set X)) := by
  refine ⟨{
    toFun := fun z => ⟨z.val.val, ?_⟩
    invFun := fun w => ⟨⟨w.val, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · rintro (h | h)
    · exact z.val.2 h
    · exact z.2 (Subtype.ext h)
  · intro h
    exact w.2 (Or.inl h)
  · intro h
    exact w.2 (Or.inr (congrArg Subtype.val h))
  · intro z; rfl
  · intro w; rfl
  · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  · exact Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

theorem compl_equiv {X : Type} [Infinite X] (b : X) : Nonempty (X ≃ ↥({b}ᶜ : Set X)) := by
  classical
  have h := Cardinal.mk_compl_finset_of_infinite ({b} : Finset X)
  rw [Finset.coe_singleton] at h
  exact Cardinal.eq.1 h.symm

theorem disproof_of (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Infinite X]
    (b : X) (hY : ConnectedSpace ↥({b}ᶜ : Set X))
    (hc : ∀ U : X → Set X, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
      ∃ t : Finset X, Dense (⋃ z ∈ t, U z))
    (key : ∀ x y : X, y ≠ b → Nonempty (↥({x}ᶜ : Set X) ≃ₜ ↥({b, y}ᶜ : Set X))) :
    ¬ (∀ (X₀ X₁ : Type) [TopologicalSpace X₀] [TopologicalSpace X₁]
      [ConnectedSpace X₀] [ConnectedSpace X₁] [T2Space X₀] [T2Space X₁] (φ : X₀ ≃ X₁),
      (∀ x : X₀, Nonempty (({x}ᶜ : Set X₀) ≃ₜ ({φ x}ᶜ : Set X₁))) →
        Nonempty (X₀ ≃ₜ X₁)) := by
  intro H
  obtain ⟨φ⟩ := compl_equiv b
  have hcards : ∀ x : X, Nonempty (({x}ᶜ : Set X) ≃ₜ ({φ x}ᶜ : Set ↥({b}ᶜ : Set X))) := by
    intro x
    obtain ⟨e⟩ := key x (φ x).val (φ x).2
    obtain ⟨e'⟩ := sub_homeo b (φ x)
    exact ⟨e.trans e'.symm⟩
  obtain ⟨e⟩ := H X ↥({b}ᶜ : Set X) φ hcards
  obtain ⟨c, hcb⟩ : ∃ c : X, c ≠ b := by
    by_contra hcon
    have hcon' : ∀ c : X, c = b := fun c =>
      Classical.byContradiction (fun hne => hcon ⟨c, hne⟩)
    have : Subsingleton X := ⟨fun a a' => (hcon' a).trans (hcon' a').symm⟩
    exact not_finite X
  exact not_homeo b (not_isOpen_singleton b c hcb) hc e

end OMA.Gen

namespace OMA.Cantor

open OMA.Bing

abbrev K : Type := ℕ → Bool

def agree (n : ℕ) (x y : K) : Prop := ∀ i, i < n → x i = y i

theorem agree_refl (n : ℕ) (x : K) : agree n x x := fun _ _ => rfl

theorem agree_symm {n : ℕ} {x y : K} (h : agree n x y) : agree n y x :=
  fun i hi => (h i hi).symm

theorem agree_trans {n : ℕ} {x y z : K} (h : agree n x y) (h' : agree n y z) : agree n x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem agree_mono {m n : ℕ} {x y : K} (hmn : m ≤ n) (h : agree n x y) : agree m x y :=
  fun i hi => h i (lt_of_lt_of_le hi hmn)

theorem eq_of_agree {x y : K} (h : ∀ n, agree n x y) : x = y :=
  funext fun i => h (i + 1) i (Nat.lt_succ_self i)

theorem isOpen_cyl (n : ℕ) (x : K) : IsOpen {y : K | agree n x y} := by
  have : {y : K | agree n x y} = ⋂ i ∈ Finset.range n, (fun y : K => y i) ⁻¹' {x i} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  rw [this]
  exact isOpen_biInter_finset (fun i _ => (isOpen_discrete _).preimage (continuous_apply i))

theorem exists_cyl {U : Set K} (hU : IsOpen U) {x : K} (hx : x ∈ U) :
    ∃ n, ∀ y, agree n x y → y ∈ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hsub⟩ := hU x hx
  refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
  intro i hi
  have hi' : i ∈ I := Finset.mem_coe.1 hi
  have hlt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi')
  rw [← hy i hlt]
  exact (hu i hi').2

def marked (x : K) (k : ℕ) : Prop :=
  x (2 * k) = true ∧ x (2 * k + 2) = true ∧ ∀ n, 2 * k + 2 < n → x n = false

theorem marked_unique {x : K} {k k' : ℕ} (h : marked x k) (h' : marked x k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := h.2.2 (2 * k' + 2) (by omega)
    rw [h'.2.1] at this
    exact Bool.noConfusion this
  · exact heq
  · have := h'.2.2 (2 * k + 2) (by omega)
    rw [h.2.1] at this
    exact Bool.noConfusion this

def sw (k : ℕ) (x : K) : K := fun n =>
  if n < k then x (n + k) else if n < 2 * k then x (n - k) else
    if n = 2 * k + 1 then !(x n) else x n

theorem sw_apply_lt {k n : ℕ} (x : K) (h : n < k) : sw k x n = x (n + k) := by
  simp [sw, h]

theorem sw_apply_mid {k n : ℕ} (x : K) (h1 : k ≤ n) (h2 : n < 2 * k) :
    sw k x n = x (n - k) := by
  have a : ¬ (n < k) := by omega
  simp [sw, a, h2]

theorem sw_apply_flag (k : ℕ) (x : K) : sw k x (2 * k + 1) = !(x (2 * k + 1)) := by
  have h1 : ¬ (2 * k + 1 < k) := by omega
  have h2 : ¬ (2 * k + 1 < 2 * k) := by omega
  simp [sw, h1, h2]

theorem sw_apply_ge {k n : ℕ} (x : K) (h1 : 2 * k ≤ n) (h2 : n ≠ 2 * k + 1) :
    sw k x n = x n := by
  have a : ¬ (n < k) := by omega
  have b : ¬ (n < 2 * k) := by omega
  simp [sw, a, b, h2]

theorem sw_sw (k : ℕ) (x : K) : sw k (sw k x) = x := by
  funext n
  by_cases h1 : n < k
  · rw [sw_apply_lt _ h1, sw_apply_mid _ (by omega) (by omega)]
    congr 1
    omega
  · by_cases h2 : n < 2 * k
    · rw [sw_apply_mid _ (by omega) h2, sw_apply_lt _ (by omega)]
      congr 1
      omega
    · by_cases h3 : n = 2 * k + 1
      · subst h3
        rw [sw_apply_flag, sw_apply_flag, Bool.not_not]
      · rw [sw_apply_ge _ (by omega) h3, sw_apply_ge _ (by omega) h3]

theorem marked_sw {x : K} {k : ℕ} (h : marked x k) : marked (sw k x) k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sw_apply_ge _ (by omega) (by omega)]; exact h.1
  · rw [sw_apply_ge _ (by omega) (by omega)]; exact h.2.1
  · intro n hn
    rw [sw_apply_ge _ (by omega) (by omega)]; exact h.2.2 n hn

noncomputable def sg (x : K) : K := by
  classical
  exact if h : ∃ k, marked x k then sw (Classical.choose h) x else x

theorem sg_marked {x : K} {k : ℕ} (h : marked x k) : sg x = sw k x := by
  classical
  have hex : ∃ k, marked x k := ⟨k, h⟩
  unfold sg
  rw [dif_pos hex, marked_unique (Classical.choose_spec hex) h]

theorem sg_unmarked {x : K} (h : ¬ ∃ k, marked x k) : sg x = x := by
  classical
  unfold sg
  rw [dif_neg h]

theorem sg_sg (x : K) : sg (sg x) = x := by
  by_cases h : ∃ k, marked x k
  · obtain ⟨k, hk⟩ := h
    rw [sg_marked hk, sg_marked (marked_sw hk), sw_sw]
  · rw [sg_unmarked h, sg_unmarked h]

theorem sg_ne_iff (x : K) : sg x ≠ x ↔ ∃ k, marked x k := by
  constructor
  · intro h
    by_contra hcon
    exact h (sg_unmarked hcon)
  · rintro ⟨k, hk⟩ heq
    have := congrFun heq (2 * k + 1)
    rw [sg_marked hk, sw_apply_flag] at this
    cases hx : x (2 * k + 1) <;> rw [hx] at this <;> exact Bool.noConfusion this

def GG : Set K := {x | ∃ k, marked x k ∧ x (2 * k + 1) = true}

theorem cyl_gen (x y : K) (n : ℕ) : ∃ r, agree n x r ∧ agree n y (sg r) ∧ sg r ≠ r := by
  let r : K := fun i => if i < n then x i else if i < 2 * n then y (i - n) else
    if i = 2 * n then true else if i = 2 * n + 1 then false else if i = 2 * n + 2 then true
    else false
  have hm : marked r n := by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hn : n = 0
      · subst hn; simp [r]
      · have a1 : ¬ (2 * n < n) := by omega
        simp [r, a1]
    · have a1 : ¬ (2 * n + 2 < n) := by omega
      have a2 : ¬ (2 * n + 2 < 2 * n) := by omega
      simp [r, a1, a2]
    · intro i hi
      have a1 : ¬ (i < n) := by omega
      have a2 : ¬ (i < 2 * n) := by omega
      have a3 : i ≠ 2 * n := by omega
      have a4 : i ≠ 2 * n + 1 := by omega
      have a5 : i ≠ 2 * n + 2 := by omega
      simp [r, a1, a2, a3, a4, a5]
  refine ⟨r, ?_, ?_, (sg_ne_iff r).2 ⟨n, hm⟩⟩
  · intro i hi
    simp [r, hi]
  · intro i hi
    rw [sg_marked hm, sw_apply_lt _ hi]
    have a1 : ¬ (i + n < n) := by omega
    have a2 : i + n < 2 * n := by omega
    simp [r, a1, a2]

theorem unmarked_of_eventually_true {y : K} (n : ℕ) (hy : ∀ i, n ≤ i → y i = true) :
    ¬ ∃ k, marked y k := by
  rintro ⟨k, hk⟩
  have h1 := hk.2.2 (n + 2 * k + 3) (by omega)
  have h2 := hy (n + 2 * k + 3) (by omega)
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem good : Good GG sg where
  inv := sg_sg
  g1 := by
    rintro x ⟨k, hk, hflag⟩ ⟨k', hk', hflag'⟩
    rw [sg_marked hk] at hk' hflag'
    have hkk : k' = k := marked_unique hk' (marked_sw hk)
    subst hkk
    rw [sw_apply_flag, hflag] at hflag'
    exact Bool.noConfusion hflag'
  g2 := by
    intro x hx hne
    obtain ⟨k, hk⟩ := (sg_ne_iff x).1 hne
    refine ⟨k, ?_, ?_⟩
    · rw [sg_marked hk]; exact marked_sw hk
    · rw [sg_marked hk, sw_apply_flag]
      cases hxf : x (2 * k + 1)
      · rfl
      · exact absurd ⟨k, hk, hxf⟩ hx
  dense := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_cyl hU hx
    refine ⟨fun i => if i < n then x i else true, hn _ ?_, ?_⟩
    · intro i hi
      simp [hi]
    · apply sg_unmarked
      apply unmarked_of_eventually_true n
      intro i hi
      have : ¬ (i < n) := by omega
      simp [this]
  gen := by
    rintro U V hU hV ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨n, hn⟩ := exists_cyl hU hx
    obtain ⟨m, hm⟩ := exists_cyl hV hy
    obtain ⟨r, h1, h2, _⟩ := cyl_gen x y (max n m)
    exact ⟨r, hn r (agree_mono (le_max_left _ _) h1), hm _ (agree_mono (le_max_right _ _) h2)⟩

abbrev X : Type := Pt GG sg

theorem base_of_eventually_true {y : K} (n : ℕ) (hy : ∀ i, n ≤ i → y i = true) : y ∉ GG := by
  rintro ⟨k, hk, _⟩
  exact unmarked_of_eventually_true n hy ⟨k, hk⟩

def tail (k : ℕ) : X := ⟨fun n => decide (k ≤ n), base_of_eventually_true k (by
  intro i hi
  simp [hi])⟩

theorem infiniteX : Infinite X := by
  apply Infinite.of_injective tail
  intro k k' h
  have h1 := congrArg Pt.val h
  have e1 := congrFun h1 k
  have e2 := congrFun h1 k'
  simp only [tail, le_refl, decide_true] at e1 e2
  have a : k' ≤ k := by
    have := e1.symm
    simpa using this
  have b : k ≤ k' := by simpa using e2
  omega

def bpt : X := tail 0

end OMA.Cantor

namespace OMA.Cantor

def E (μ : K → ℕ) (N : ℕ) (x y : K) : Prop := agree (μ x + N) x y

structure Mod (A : Set K) (μ : K → ℕ) : Prop where
  l1 : ∀ x y, x ∈ A → agree (μ x) x y → y ∈ A
  l2 : ∀ x y, x ∈ A → agree (μ x) x y → μ y = μ x
  inf : ∀ Q : Finset K, ∃ y, y ∈ A ∧ ∀ a, a ∈ Q → a ∈ A → ¬ agree (μ a) a y

theorem E_mem {A : Set K} {μ : K → ℕ} (hA : Mod A μ) {N : ℕ} {x y : K} (hx : x ∈ A)
    (h : E μ N x y) : y ∈ A :=
  hA.l1 x y hx (agree_mono (Nat.le_add_right _ _) h)

theorem E_mu {A : Set K} {μ : K → ℕ} (hA : Mod A μ) {N : ℕ} {x y : K} (hx : x ∈ A)
    (h : E μ N x y) : μ y = μ x :=
  hA.l2 x y hx (agree_mono (Nat.le_add_right _ _) h)

theorem E_symm {A : Set K} {μ : K → ℕ} (hA : Mod A μ) {N : ℕ} {x y : K} (hx : x ∈ A)
    (h : E μ N x y) : E μ N y x := by
  have hm := E_mu hA hx h
  unfold E at h ⊢
  rw [hm]
  exact agree_symm h

theorem E_trans {A : Set K} {μ : K → ℕ} (hA : Mod A μ) {N : ℕ} {x y z : K} (hx : x ∈ A)
    (h : E μ N x y) (h' : E μ N y z) : E μ N x z := by
  have hm := E_mu hA hx h
  unfold E at h h' ⊢
  rw [hm] at h'
  exact agree_trans h h'

theorem E_mono {μ : K → ℕ} {N N' : ℕ} {x y : K} (hN : N ≤ N') (h : E μ N' x y) : E μ N x y :=
  agree_mono (Nat.add_le_add_left hN _) h

theorem E_refl {μ : K → ℕ} (N : ℕ) (x : K) : E μ N x x := agree_refl _ _

theorem eq_of_E {μ : K → ℕ} {x y : K} (h : ∀ N, E μ N x y) : x = y :=
  eq_of_agree (fun n => agree_mono (Nat.le_add_left n (μ x)) (h n))

theorem bool_third {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem bound_list (l : List (K × K)) (x : K) (h : ∀ ab ∈ l, ab.1 ≠ x) :
    ∃ B, ∀ ab ∈ l, ¬ agree B ab.1 x := by
  induction l with
  | nil => exact ⟨0, fun ab hab => by simp at hab⟩
  | cons c l ih =>
    obtain ⟨B, hB⟩ := ih (fun ab hab => h ab (List.mem_cons.2 (Or.inr hab)))
    have hc : ∃ n, ¬ agree n c.1 x := by
      by_contra hcon
      exact h c (List.mem_cons.2 (Or.inl rfl))
        (eq_of_agree fun n => Classical.byContradiction fun hn => hcon ⟨n, hn⟩)
    obtain ⟨n, hn⟩ := hc
    refine ⟨max B n, ?_⟩
    intro ab hab hag
    rcases List.mem_cons.1 hab with rfl | hab'
    · exact hn (agree_mono (le_max_right _ _) hag)
    · exact hB ab hab' (agree_mono (le_max_left _ _) hag)

theorem ext_point {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (l : List (K × K))
    (h1 : ∀ ab ∈ l, ab.1 ∈ A ∧ ab.2 ∈ A')
    (h2 : ∀ ab ∈ l, ∀ cd ∈ l, ∀ N, E μ N ab.1 cd.1 ↔ E μ' N ab.2 cd.2)
    (x : K) (hxl : ∀ ab ∈ l, ab.1 ≠ x) :
    ∃ y, y ∈ A' ∧ ∀ ab ∈ l, ∀ N, E μ N ab.1 x ↔ E μ' N ab.2 y := by
  classical
  by_cases hcase : ∃ ab ∈ l, E μ 0 ab.1 x
  · obtain ⟨B, hB⟩ := bound_list l x hxl
    have hex : ∃ k, ¬ ∃ ab ∈ l, E μ 0 ab.1 x ∧ agree k ab.1 x :=
      ⟨B, fun ⟨ab, hab, _, hag⟩ => hB ab hab hag⟩
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      have hsp := Nat.find_spec hex
      rw [h0] at hsp
      obtain ⟨ab, hab, he⟩ := hcase
      exact hsp ⟨ab, hab, he, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hPi : ∃ ab ∈ l, E μ 0 ab.1 x ∧ agree i ab.1 x := by
      by_contra hcon
      have hle := Nat.find_min' hex hcon
      omega
    have hPi1 : ¬ ∃ ab ∈ l, E μ 0 ab.1 x ∧ agree (i + 1) ab.1 x := by
      have hsp := Nat.find_spec hex
      rw [hi] at hsp
      exact hsp
    obtain ⟨ab, hab, he, hag⟩ := hPi
    have haA : ab.1 ∈ A := (h1 ab hab).1
    have hbA : ab.2 ∈ A' := (h1 ab hab).2
    have hmi : μ ab.1 ≤ i := by
      by_contra hcon
      apply hPi1
      refine ⟨ab, hab, he, ?_⟩
      have he' : agree (μ ab.1 + 0) ab.1 x := he
      exact agree_mono (by omega) he'
    obtain ⟨j, hj⟩ : ∃ j, j = μ' ab.2 + (i - μ ab.1) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : K, y = Function.update ab.2 j (!(ab.2 j)) := ⟨_, rfl⟩
    have hyj : y j ≠ ab.2 j := by
      rw [hy, Function.update_self]
      cases ab.2 j <;> simp
    have hagy : agree j ab.2 y := by
      intro k hk
      rw [hy, Function.update_of_ne (Nat.ne_of_lt hk)]
    have hE0y : E μ' 0 ab.2 y := agree_mono (by omega) hagy
    have hyA : y ∈ A' := E_mem hA' hbA hE0y
    refine ⟨y, hyA, ?_⟩
    intro cd hcd N
    have hcA : cd.1 ∈ A := (h1 cd hcd).1
    have hdA : cd.2 ∈ A' := (h1 cd hcd).2
    by_cases hpiece : E μ 0 cd.1 x
    · have hca : E μ 0 cd.1 ab.1 := E_trans hA hcA hpiece (E_symm hA haA he)
      have hmu : μ ab.1 = μ cd.1 := E_mu hA hcA hca
      have hca' : E μ' 0 cd.2 ab.2 := (h2 cd hcd ab hab 0).1 hca
      have hmu' : μ' ab.2 = μ' cd.2 := E_mu hA' hdA hca'
      have key : ∀ M, agree (μ ab.1 + M) cd.1 ab.1 ↔ agree (μ' ab.2 + M) cd.2 ab.2 := by
        intro M
        have hh := h2 cd hcd ab hab M
        unfold E at hh
        rw [← hmu, ← hmu'] at hh
        exact hh
      show agree (μ cd.1 + N) cd.1 x ↔ agree (μ' cd.2 + N) cd.2 y
      rw [← hmu, ← hmu']
      by_cases hle : μ ab.1 + N ≤ i
      · have hle' : μ' ab.2 + N ≤ j := by omega
        constructor
        · intro hh
          exact agree_trans ((key N).1 (agree_trans hh (agree_symm (agree_mono hle hag))))
            (agree_mono hle' hagy)
        · intro hh
          exact agree_trans ((key N).2 (agree_trans hh (agree_symm (agree_mono hle' hagy))))
            (agree_mono hle hag)
      · constructor
        · intro hh
          exact absurd ⟨cd, hcd, hpiece, agree_mono (by omega) hh⟩ hPi1
        · intro hh
          exfalso
          have hjj : cd.2 j = y j := hh j (by omega)
          have hagj : agree j cd.2 ab.2 :=
            agree_trans (agree_mono (by omega) hh) (agree_symm hagy)
          have hnj : ¬ agree (j + 1) cd.2 ab.2 := fun hc =>
            hyj (hjj.symm.trans (hc j (Nat.lt_succ_self j)))
          have k1 := key (i - μ ab.1)
          have k2 := key (i - μ ab.1 + 1)
          have e1 : μ ab.1 + (i - μ ab.1) = i := by omega
          have e2 : μ' ab.2 + (i - μ ab.1) = j := by omega
          have e3 : μ ab.1 + (i - μ ab.1 + 1) = i + 1 := by omega
          have e4 : μ' ab.2 + (i - μ ab.1 + 1) = j + 1 := by omega
          rw [e1, e2] at k1
          rw [e3, e4] at k2
          have ha1 : agree i cd.1 ab.1 := k1.2 hagj
          have ha2 : ¬ agree (i + 1) cd.1 ab.1 := fun hc => hnj (k2.1 hc)
          have hne : cd.1 i ≠ ab.1 i := by
            intro heq
            apply ha2
            intro k hk
            rcases Nat.lt_or_ge k i with hlt | hge
            · exact ha1 k hlt
            · have heq' : k = i := by omega
              rw [heq']; exact heq
          have hne2 : ab.1 i ≠ x i := by
            intro heq
            apply hPi1
            refine ⟨ab, hab, he, ?_⟩
            intro k hk
            rcases Nat.lt_or_ge k i with hlt | hge
            · exact hag k hlt
            · have heq' : k = i := by omega
              rw [heq']; exact heq
          have hci : cd.1 i = x i := bool_third hne hne2
          apply hPi1
          refine ⟨cd, hcd, hpiece, ?_⟩
          intro k hk
          rcases Nat.lt_or_ge k i with hlt | hge
          · exact (ha1 k hlt).trans (hag k hlt)
          · have heq' : k = i := by omega
            rw [heq']; exact hci
    · constructor
      · intro hh
        exact absurd (E_mono (Nat.zero_le N) hh) hpiece
      · intro hh
        exfalso
        apply hpiece
        have h0 : E μ' 0 cd.2 y := E_mono (Nat.zero_le N) hh
        have h3 : E μ' 0 cd.2 ab.2 := E_trans hA' hdA h0 (E_symm hA' hbA hE0y)
        exact E_trans hA hcA ((h2 cd hcd ab hab 0).2 h3) he
  · obtain ⟨y, hyA, hy⟩ := hA'.inf (l.map Prod.snd).toFinset
    refine ⟨y, hyA, ?_⟩
    intro cd hcd N
    constructor
    · intro hh
      exact absurd ⟨cd, hcd, E_mono (Nat.zero_le N) hh⟩ hcase
    · intro hh
      exfalso
      apply hy cd.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨cd, hcd, rfl⟩)) (h1 cd hcd).2
      exact agree_mono (Nat.le_add_right _ _) hh

theorem stab {μ' : K → ℕ} (β y : K) (hne : y ≠ β) :
    ∃ n, ∀ y', agree n y y' → ∀ N, (E μ' N β y ↔ E μ' N β y') := by
  have hex : ∃ i, y i ≠ β i := by
    by_contra hcon
    exact hne (funext fun i => Classical.byContradiction fun hi => hcon ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i + 1, fun y' hy' N => ?_⟩
  have hyi : y i = y' i := hy' i (Nat.lt_succ_self i)
  constructor
  · intro hh
    have hle : μ' β + N ≤ i := by
      by_contra hcon
      exact hi (hh i (by omega)).symm
    exact agree_trans hh (agree_mono (by omega) hy')
  · intro hh
    have hle : μ' β + N ≤ i := by
      by_contra hcon
      exact hi (hyi.trans (hh i (by omega)).symm)
    exact agree_trans hh (agree_symm (agree_mono (by omega) hy'))

theorem stab_list {μ' : K → ℕ} (l : List (K × K)) (y : K) (h : ∀ ab ∈ l, y ≠ ab.2) :
    ∃ n, ∀ y', agree n y y' → ∀ ab ∈ l, ∀ N, (E μ' N ab.2 y ↔ E μ' N ab.2 y') := by
  induction l with
  | nil => exact ⟨0, fun y' _ ab hab => by simp at hab⟩
  | cons c l ih =>
    obtain ⟨n1, hn1⟩ := ih (fun ab hab => h ab (List.mem_cons.2 (Or.inr hab)))
    obtain ⟨n2, hn2⟩ := stab (μ' := μ') c.2 y (h c (List.mem_cons.2 (Or.inl rfl)))
    refine ⟨max n1 n2, fun y' hy' ab hab N => ?_⟩
    rcases List.mem_cons.1 hab with rfl | hab'
    · exact hn2 y' (agree_mono (le_max_right _ _) hy') N
    · exact hn1 y' (agree_mono (le_max_left _ _) hy') ab hab' N

theorem stab2 {A' : Set K} {μ' : K → ℕ} (hA' : Mod A' μ') (y z : K) (hy : y ∈ A')
    (hne : y ≠ z) :
    ∃ n, ∀ y' z', agree n y y' → agree n z z' → ∀ N, (E μ' N y z ↔ E μ' N y' z') := by
  have hex : ∃ i, y i ≠ z i := by
    by_contra hcon
    exact hne (funext fun i => Classical.byContradiction fun hi => hcon ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  refine ⟨max (i + 1) (μ' y), fun y' z' hy' hz' N => ?_⟩
  have hmu : μ' y' = μ' y := hA'.l2 y y' hy (agree_mono (le_max_right _ _) hy')
  have hy1 : agree (i + 1) y y' := agree_mono (le_max_left _ _) hy'
  have hz1 : agree (i + 1) z z' := agree_mono (le_max_left _ _) hz'
  show agree (μ' y + N) y z ↔ agree (μ' y' + N) y' z'
  rw [hmu]
  constructor
  · intro hh
    have hle : μ' y + N ≤ i := by
      by_contra hcon
      exact hi (hh i (by omega))
    exact agree_trans (agree_symm (agree_mono (by omega) hy1))
      (agree_trans hh (agree_mono (by omega) hz1))
  · intro hh
    have hle : μ' y + N ≤ i := by
      by_contra hcon
      have h3 := hh i (by omega)
      exact hi ((hy1 i (Nat.lt_succ_self i)).trans
        (h3.trans (hz1 i (Nat.lt_succ_self i)).symm))
    exact agree_trans (agree_mono (by omega) hy1)
      (agree_trans hh (agree_symm (agree_mono (by omega) hz1)))

theorem h2_cons {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (l : List (K × K)) (h1 : ∀ ab ∈ l, ab.1 ∈ A ∧ ab.2 ∈ A')
    (h2 : ∀ ab ∈ l, ∀ cd ∈ l, ∀ N, E μ N ab.1 cd.1 ↔ E μ' N ab.2 cd.2)
    (x y : K) (hx : x ∈ A) (hy : y ∈ A')
    (hxy : ∀ ab ∈ l, ∀ N, E μ N ab.1 x ↔ E μ' N ab.2 y) :
    ∀ ab ∈ (x, y) :: l, ∀ cd ∈ (x, y) :: l, ∀ N, E μ N ab.1 cd.1 ↔ E μ' N ab.2 cd.2 := by
  intro ab hab cd hcd N
  rcases List.mem_cons.1 hab with rfl | hab' <;> rcases List.mem_cons.1 hcd with rfl | hcd'
  · exact ⟨fun _ => E_refl _ _, fun _ => E_refl _ _⟩
  · constructor
    · intro hh
      exact E_symm hA' (h1 cd hcd').2 ((hxy cd hcd' N).1 (E_symm hA hx hh))
    · intro hh
      exact E_symm hA (h1 cd hcd').1 ((hxy cd hcd' N).2 (E_symm hA' hy hh))
  · exact hxy ab hab' N
  · exact h2 ab hab' cd hcd' N

def Inv (A A' : Set K) (μ μ' : K → ℕ) (s : K → K) (l : List (K × K)) : Prop :=
  (∀ ab ∈ l, ab.1 ∈ A ∧ ab.2 ∈ A' ∧ s ab.1 ≠ ab.1 ∧ s ab.2 ≠ ab.2) ∧
  (∀ ab ∈ l, ∀ cd ∈ l, ∀ N, E μ N ab.1 cd.1 ↔ E μ' N ab.2 cd.2) ∧
  (∀ ab ∈ l, (s ab.1, s ab.2) ∈ l)

theorem inv_swap {A A' : Set K} {μ μ' : K → ℕ} {s : K → K} {l : List (K × K)}
    (h : Inv A A' μ μ' s l) : Inv A' A μ' μ s (l.map Prod.swap) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro ab hab
    obtain ⟨cd, hcd, rfl⟩ := List.mem_map.1 hab
    obtain ⟨a, b, c, d⟩ := h1 cd hcd
    exact ⟨b, a, d, c⟩
  · intro ab hab cd hcd N
    obtain ⟨ab', hab', rfl⟩ := List.mem_map.1 hab
    obtain ⟨cd', hcd', rfl⟩ := List.mem_map.1 hcd
    exact (h2 ab' hab' cd' hcd' N).symm
  · intro ab hab
    obtain ⟨cd, hcd, rfl⟩ := List.mem_map.1 hab
    exact List.mem_map.2 ⟨_, h3 cd hcd, rfl⟩

theorem forth {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (s : K → K) (hinv : ∀ r, s (s r) = r)
    (hsA : ∀ r, r ∈ A → s r ∈ A)
    (hgen : ∀ x y n, ∃ r, agree n x r ∧ agree n y (s r))
    (l : List (K × K)) (hl : Inv A A' μ μ' s l) (d : K) (hd : d ∈ A) (hsd : s d ≠ d) :
    ∃ l', l ⊆ l' ∧ Inv A A' μ μ' s l' ∧ ∃ b, (d, b) ∈ l' := by
  obtain ⟨i1, i2, i3⟩ := hl
  by_cases hmem : ∃ b, (d, b) ∈ l
  · obtain ⟨b, hb⟩ := hmem
    exact ⟨l, fun _ h => h, ⟨i1, i2, i3⟩, b, hb⟩
  · have hdl : ∀ ab ∈ l, ab.1 ≠ d := by
      intro ab hab h
      apply hmem
      refine ⟨ab.2, ?_⟩
      rw [← h]
      exact hab
    have hsdl : ∀ ab ∈ l, ab.1 ≠ s d := by
      intro ab hab h
      have h3 := i3 ab hab
      apply hdl _ h3
      show s ab.1 = d
      rw [h, hinv]
    have m1 : ∀ ab ∈ l, ab.1 ∈ A ∧ ab.2 ∈ A' := fun ab hab => ⟨(i1 ab hab).1, (i1 ab hab).2.1⟩
    obtain ⟨y0, hy0A, hy0⟩ := ext_point hA hA' l m1 i2 d hdl
    have m1' : ∀ ab ∈ (d, y0) :: l, ab.1 ∈ A ∧ ab.2 ∈ A' := by
      intro ab hab
      rcases List.mem_cons.1 hab with rfl | hab'
      · exact ⟨hd, hy0A⟩
      · exact m1 ab hab'
    have i2' := h2_cons hA hA' l m1 i2 d y0 hd hy0A hy0
    have hsdl' : ∀ ab ∈ (d, y0) :: l, ab.1 ≠ s d := by
      intro ab hab
      rcases List.mem_cons.1 hab with rfl | hab'
      · exact fun h => hsd h.symm
      · exact hsdl ab hab'
    obtain ⟨z0, hz0A, hz0⟩ := ext_point hA hA' ((d, y0) :: l) m1' i2' (s d) hsdl'
    have hyz : ∀ N, E μ N d (s d) ↔ E μ' N y0 z0 :=
      fun N => hz0 (d, y0) (List.mem_cons.2 (Or.inl rfl)) N
    have hz0l : ∀ ab ∈ l, ∀ N, E μ N ab.1 (s d) ↔ E μ' N ab.2 z0 :=
      fun ab hab N => hz0 ab (List.mem_cons.2 (Or.inr hab)) N
    have hy0ne : ∀ ab ∈ l, y0 ≠ ab.2 := by
      intro ab hab h
      apply hdl ab hab
      apply eq_of_E (μ := μ)
      intro N
      rw [hy0 ab hab N, h]
      exact E_refl _ _
    have hz0ne : ∀ ab ∈ l, z0 ≠ ab.2 := by
      intro ab hab h
      apply hsdl ab hab
      apply eq_of_E (μ := μ)
      intro N
      rw [hz0l ab hab N, h]
      exact E_refl _ _
    have hyzne : y0 ≠ z0 := by
      intro h
      apply hsd
      symm
      apply eq_of_E (μ := μ)
      intro N
      rw [hyz N, h]
      exact E_refl _ _
    obtain ⟨n1, hn1⟩ := stab_list (μ' := μ') l y0 hy0ne
    obtain ⟨n2, hn2⟩ := stab_list (μ' := μ') l z0 hz0ne
    obtain ⟨n3, hn3⟩ := stab2 hA' y0 z0 hy0A hyzne
    obtain ⟨r, hr1, hr2⟩ := hgen y0 z0 (n1 + n2 + n3 + μ' y0 + μ' z0)
    have a1 : agree n1 y0 r := agree_mono (by omega) hr1
    have a2 : agree n2 z0 (s r) := agree_mono (by omega) hr2
    have a3 : agree n3 y0 r := agree_mono (by omega) hr1
    have a3' : agree n3 z0 (s r) := agree_mono (by omega) hr2
    have a4 : agree (μ' y0) y0 r := agree_mono (by omega) hr1
    have a5 : agree (μ' z0) z0 (s r) := agree_mono (by omega) hr2
    have hrA : r ∈ A' := hA'.l1 y0 r hy0A a4
    have hsrA : s r ∈ A' := hA'.l1 z0 (s r) hz0A a5
    have c1 : ∀ ab ∈ l, ∀ N, E μ N ab.1 d ↔ E μ' N ab.2 r :=
      fun ab hab N => (hy0 ab hab N).trans (hn1 r a1 ab hab N)
    have c2 : ∀ ab ∈ l, ∀ N, E μ N ab.1 (s d) ↔ E μ' N ab.2 (s r) :=
      fun ab hab N => (hz0l ab hab N).trans (hn2 (s r) a2 ab hab N)
    have c3 : ∀ N, E μ N d (s d) ↔ E μ' N r (s r) :=
      fun N => (hyz N).trans (hn3 r (s r) a3 a3' N)
    have hsr : s r ≠ r := by
      intro h
      apply hsd
      symm
      apply eq_of_E (μ := μ)
      intro N
      rw [c3 N, h]
      exact E_refl _ _
    have m2 : ∀ ab ∈ (s d, s r) :: l, ab.1 ∈ A ∧ ab.2 ∈ A' := by
      intro ab hab
      rcases List.mem_cons.1 hab with rfl | hab'
      · exact ⟨hsA d hd, hsrA⟩
      · exact m1 ab hab'
    have j2 := h2_cons hA hA' l m1 i2 (s d) (s r) (hsA d hd) hsrA c2
    have c1' : ∀ ab ∈ (s d, s r) :: l, ∀ N, E μ N ab.1 d ↔ E μ' N ab.2 r := by
      intro ab hab N
      rcases List.mem_cons.1 hab with rfl | hab'
      · constructor
        · intro hh
          exact E_symm hA' hrA ((c3 N).1 (E_symm hA (hsA d hd) hh))
        · intro hh
          exact E_symm hA hd ((c3 N).2 (E_symm hA' hsrA hh))
      · exact c1 ab hab' N
    have j3 := h2_cons hA hA' ((s d, s r) :: l) m2 j2 d r hd hrA c1'
    refine ⟨(d, r) :: (s d, s r) :: l, ?_, ⟨?_, j3, ?_⟩, r, List.mem_cons.2 (Or.inl rfl)⟩
    · intro x hx
      exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr hx)))
    · intro ab hab
      rcases List.mem_cons.1 hab with rfl | hab'
      · exact ⟨hd, hrA, hsd, hsr⟩
      · rcases List.mem_cons.1 hab' with rfl | hab''
        · refine ⟨hsA d hd, hsrA, ?_, ?_⟩
          · show s (s d) ≠ s d
            rw [hinv]; exact fun h => hsd h.symm
          · show s (s r) ≠ s r
            rw [hinv]; exact fun h => hsr h.symm
        · exact i1 ab hab''
    · intro ab hab
      rcases List.mem_cons.1 hab with rfl | hab'
      · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
      · rcases List.mem_cons.1 hab' with rfl | hab''
        · show (s (s d), s (s r)) ∈ (d, r) :: (s d, s r) :: l
          rw [hinv, hinv]
          exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (i3 ab hab''))))

theorem back {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (s : K → K) (hinv : ∀ r, s (s r) = r)
    (hsA' : ∀ r, r ∈ A' → s r ∈ A')
    (hgen : ∀ x y n, ∃ r, agree n x r ∧ agree n y (s r))
    (l : List (K × K)) (hl : Inv A A' μ μ' s l) (d : K) (hd : d ∈ A') (hsd : s d ≠ d) :
    ∃ l', l ⊆ l' ∧ Inv A A' μ μ' s l' ∧ ∃ a, (a, d) ∈ l' := by
  obtain ⟨l1, hsub, hinv1, b, hb⟩ :=
    forth hA' hA s hinv hsA' hgen (l.map Prod.swap) (inv_swap hl) d hd hsd
  refine ⟨l1.map Prod.swap, ?_, ?_, b, ?_⟩
  · intro x hx
    exact List.mem_map.2 ⟨x.swap, hsub (List.mem_map.2 ⟨x, hx, rfl⟩), Prod.swap_swap x⟩
  · exact inv_swap hinv1
  · exact List.mem_map.2 ⟨(d, b), hb, rfl⟩

theorem ext_rel {A : Set K} {μ μ' : K → ℕ} (hA : Mod A μ)
    (Φ : K → K → Prop)
    (r1 : ∀ a b, Φ a b → a ∈ A)
    (r2 : ∀ a b a' b', Φ a b → Φ a' b' → ∀ N, E μ N a a' → E μ' N b b')
    (r3 : ∀ x, x ∈ A → ∀ N, ∃ a b, Φ a b ∧ E μ N x a) :
    ∃ g : K → K, ∀ x, x ∈ A → ∀ a b N, Φ a b → E μ N x a → E μ' N b (g x) := by
  classical
  have r3' : ∀ x N, ∃ ab : K × K, x ∈ A → Φ ab.1 ab.2 ∧ E μ N x ab.1 := by
    intro x N
    by_cases hx : x ∈ A
    · obtain ⟨a, b, h1, h2⟩ := r3 x hx N
      exact ⟨(a, b), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(x, x), fun h => absurd h hx⟩
  choose ap hap using r3'
  refine ⟨fun x n => (ap x (n + 1)).2 n, ?_⟩
  intro x hx a b N hΦ hE i hi
  obtain ⟨hΦi, hEi⟩ := hap x (i + 1) hx
  have haA : a ∈ A := r1 a b hΦ
  by_cases hN : N ≤ i + 1
  · have h1 : E μ N a x := E_symm hA hx hE
    have h2 : E μ N a (ap x (i + 1)).1 := E_trans hA haA h1 (E_mono hN hEi)
    have h3 := r2 a b _ _ hΦ hΦi N h2
    exact h3 i hi
  · have h1 : E μ (i + 1) a x := E_symm hA hx (E_mono (by omega) hE)
    have h2 : E μ (i + 1) a (ap x (i + 1)).1 := E_trans hA haA h1 hEi
    have h3 := r2 a b _ _ hΦ hΦi (i + 1) h2
    exact h3 i (by omega)

end OMA.Cantor

namespace OMA.Cantor

theorem dense_D (s : K → K) (hgen : ∀ x y n, ∃ r, agree n x r ∧ agree n y (s r))
    (x : K) (n : ℕ) : ∃ r, agree n x r ∧ s r ≠ r := by
  obtain ⟨r, h1, h2⟩ := hgen x (Function.update x 0 (!(x 0))) (n + 1)
  refine ⟨r, agree_mono (Nat.le_succ n) h1, fun h => ?_⟩
  have e1 : x 0 = r 0 := h1 0 (Nat.succ_pos n)
  have e2 := h2 0 (Nat.succ_pos n)
  rw [h, Function.update_self, ← e1] at e2
  cases hx : x 0 <;> simp [hx] at e2

theorem step {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (s : K → K) (hinv : ∀ r, s (s r) = r)
    (hsA : ∀ r, r ∈ A → s r ∈ A) (hsA' : ∀ r, r ∈ A' → s r ∈ A')
    (hgen : ∀ x y n, ∃ r, agree n x r ∧ agree n y (s r))
    (l : List (K × K)) (hl : Inv A A' μ μ' s l) (d : K) :
    ∃ l', l ⊆ l' ∧ Inv A A' μ μ' s l' ∧ (d ∈ A → s d ≠ d → ∃ b, (d, b) ∈ l') ∧
      (d ∈ A' → s d ≠ d → ∃ a, (a, d) ∈ l') := by
  have h1 : ∃ l1, l ⊆ l1 ∧ Inv A A' μ μ' s l1 ∧ (d ∈ A → s d ≠ d → ∃ b, (d, b) ∈ l1) := by
    by_cases hd : d ∈ A ∧ s d ≠ d
    · obtain ⟨l1, a, b, c⟩ := forth hA hA' s hinv hsA hgen l hl d hd.1 hd.2
      exact ⟨l1, a, b, fun _ _ => c⟩
    · exact ⟨l, fun _ h => h, hl, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
  obtain ⟨l1, s1, i1, p1⟩ := h1
  by_cases hd : d ∈ A' ∧ s d ≠ d
  · obtain ⟨l2, s2, i2, p2⟩ := back hA hA' s hinv hsA' hgen l1 i1 d hd.1 hd.2
    refine ⟨l2, fun x hx => s2 (s1 hx), i2, fun h1 h2 => ?_, fun _ _ => p2⟩
    obtain ⟨b, hb⟩ := p1 h1 h2
    exact ⟨b, s2 hb⟩
  · exact ⟨l1, s1, i1, p1, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩

theorem exists_iso {A A' : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (hA' : Mod A' μ')
    (s : K → K) (hinv : ∀ r, s (s r) = r)
    (hsA : ∀ r, r ∈ A → s r ∈ A) (hsA' : ∀ r, r ∈ A' → s r ∈ A')
    (hcnt : {r : K | s r ≠ r}.Countable)
    (hgen : ∀ x y n, ∃ r, agree n x r ∧ agree n y (s r)) :
    ∃ g g' : K → K, (∀ x, x ∈ A → g x ∈ A') ∧ (∀ y, y ∈ A' → g' y ∈ A) ∧
      (∀ x, x ∈ A → g' (g x) = x) ∧ (∀ y, y ∈ A' → g (g' y) = y) ∧
      (∀ x, x ∈ A → ∀ y, y ∈ A → ∀ N, E μ N x y → E μ' N (g x) (g y)) ∧
      (∀ x, x ∈ A' → ∀ y, y ∈ A' → ∀ N, E μ' N x y → E μ N (g' x) (g' y)) ∧
      (∀ x, x ∈ A → g (s x) = s (g x)) := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hcnt
  have hstep : ∀ (l : {l : List (K × K) // Inv A A' μ μ' s l}) (d : K),
      ∃ l' : {l : List (K × K) // Inv A A' μ μ' s l}, l.1 ⊆ l'.1 ∧
        (d ∈ A → s d ≠ d → ∃ b, (d, b) ∈ l'.1) ∧
        (d ∈ A' → s d ≠ d → ∃ a, (a, d) ∈ l'.1) := by
    intro l d
    obtain ⟨l', a, b, c⟩ := step hA hA' s hinv hsA hsA' hgen l.1 l.2 d
    exact ⟨⟨l', b⟩, a, c⟩
  choose nxt n1 n2 n3 using hstep
  have inv0 : Inv A A' μ μ' s [] :=
    ⟨fun ab hab => by simp at hab, fun ab hab => by simp at hab, fun ab hab => by simp at hab⟩
  obtain ⟨L, hLs⟩ : ∃ L : ℕ → {l : List (K × K) // Inv A A' μ μ' s l},
      ∀ n, L (n + 1) = nxt (L n) (f n) :=
    ⟨fun n => Nat.rec (motive := fun _ => {l : List (K × K) // Inv A A' μ μ' s l})
      ⟨[], inv0⟩ (fun n l => nxt l (f n)) n, fun n => rfl⟩
  have hmono' : ∀ m k, (L m).1 ⊆ (L (m + k)).1 := by
    intro m k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro x hx
      have h2 : (L (m + k)).1 ⊆ (L (m + k + 1)).1 := by
        rw [hLs]; exact n1 _ _
      exact h2 (ih hx)
  have hmono : ∀ m n, m ≤ n → (L m).1 ⊆ (L n).1 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hmono' m k
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : K → K → Prop, ∀ a b, Φ a b ↔ ∃ n, (a, b) ∈ (L n).1 :=
    ⟨fun a b => ∃ n, (a, b) ∈ (L n).1, fun a b => Iff.rfl⟩
  have P1 : ∀ a b, Φ a b → a ∈ A ∧ b ∈ A' ∧ s a ≠ a ∧ s b ≠ b := by
    intro a b h
    obtain ⟨n, hn⟩ := (hΦ a b).1 h
    exact (L n).2.1 (a, b) hn
  have P2 : ∀ a b a' b', Φ a b → Φ a' b' → ∀ N, E μ N a a' ↔ E μ' N b b' := by
    intro a b a' b' h h' N
    obtain ⟨n, hn⟩ := (hΦ a b).1 h
    obtain ⟨m, hm⟩ := (hΦ a' b').1 h'
    exact (L (max n m)).2.2.1 (a, b) (hmono n _ (le_max_left _ _) hn) (a', b')
      (hmono m _ (le_max_right _ _) hm) N
  have P3 : ∀ a b, Φ a b → Φ (s a) (s b) := by
    intro a b h
    obtain ⟨n, hn⟩ := (hΦ a b).1 h
    exact (hΦ _ _).2 ⟨n, (L n).2.2.2 (a, b) hn⟩
  have P4 : ∀ d, d ∈ A → s d ≠ d → ∃ b, Φ d b := by
    intro d hd hsd
    have hmem : d ∈ {r : K | s r ≠ r} := hsd
    obtain ⟨n, hn⟩ := hf hmem
    obtain ⟨b, hb⟩ := n2 (L n) d hd hsd
    refine ⟨b, (hΦ _ _).2 ⟨n + 1, ?_⟩⟩
    rw [hLs, hn]
    exact hb
  have P5 : ∀ d, d ∈ A' → s d ≠ d → ∃ a, Φ a d := by
    intro d hd hsd
    have hmem : d ∈ {r : K | s r ≠ r} := hsd
    obtain ⟨n, hn⟩ := hf hmem
    obtain ⟨a, ha⟩ := n3 (L n) d hd hsd
    refine ⟨a, (hΦ _ _).2 ⟨n + 1, ?_⟩⟩
    rw [hLs, hn]
    exact ha
  have D1 : ∀ x, x ∈ A → ∀ N, ∃ a b, Φ a b ∧ E μ N x a := by
    intro x hx N
    obtain ⟨r, hr1, hr2⟩ := dense_D s hgen x (μ x + N)
    have hr1' : E μ N x r := hr1
    obtain ⟨b, hb⟩ := P4 r (E_mem hA hx hr1') hr2
    exact ⟨r, b, hb, hr1'⟩
  have D2 : ∀ y, y ∈ A' → ∀ N, ∃ b a, Φ a b ∧ E μ' N y b := by
    intro y hy N
    obtain ⟨r, hr1, hr2⟩ := dense_D s hgen y (μ' y + N)
    have hr1' : E μ' N y r := hr1
    obtain ⟨a, ha⟩ := P5 r (E_mem hA' hy hr1') hr2
    exact ⟨r, a, ha, hr1'⟩
  obtain ⟨g, hg⟩ := ext_rel (μ' := μ') hA Φ (fun a b h => (P1 a b h).1)
    (fun a b a' b' h h' N => (P2 a b a' b' h h' N).1) D1
  obtain ⟨g', hg'⟩ := ext_rel (μ' := μ) hA' (fun b a => Φ a b) (fun b a h => (P1 a b h).2.1)
    (fun b a b' a' h h' N => (P2 a b a' b' h h' N).2) D2
  have gA : ∀ x, x ∈ A → g x ∈ A' := by
    intro x hx
    obtain ⟨a, b, hab, he⟩ := D1 x hx 0
    exact E_mem hA' (P1 a b hab).2.1 (hg x hx a b 0 hab he)
  have gA' : ∀ y, y ∈ A' → g' y ∈ A := by
    intro y hy
    obtain ⟨b, a, hab, he⟩ := D2 y hy 0
    exact E_mem hA (P1 a b hab).1 (hg' y hy b a 0 hab he)
  have gΦ : ∀ a b, Φ a b → g a = b := by
    intro a b hab
    symm
    apply eq_of_E (μ := μ')
    intro N
    exact hg a (P1 a b hab).1 a b N hab (E_refl N a)
  have gΦ' : ∀ a b, Φ a b → g' b = a := by
    intro a b hab
    symm
    apply eq_of_E (μ := μ)
    intro N
    exact hg' b (P1 a b hab).2.1 b a N hab (E_refl N b)
  have c1 : ∀ x, x ∈ A → g' (g x) = x := by
    intro x hx
    apply eq_of_E (μ := μ)
    intro N
    obtain ⟨a, b, hab, he⟩ := D1 x hx N
    obtain ⟨haA, hbA, _, _⟩ := P1 a b hab
    have h1 : E μ' N b (g x) := hg x hx a b N hab he
    have h2 : E μ' N (g x) b := E_symm hA' hbA h1
    have h3 : E μ N a (g' (g x)) := hg' (g x) (gA x hx) b a N hab h2
    exact E_trans hA (gA' _ (gA x hx)) (E_symm hA haA h3) (E_symm hA hx he)
  have c2 : ∀ y, y ∈ A' → g (g' y) = y := by
    intro y hy
    apply eq_of_E (μ := μ')
    intro N
    obtain ⟨b, a, hab, he⟩ := D2 y hy N
    obtain ⟨haA, hbA, _, _⟩ := P1 a b hab
    have h1 : E μ N a (g' y) := hg' y hy b a N hab he
    have h2 : E μ N (g' y) a := E_symm hA haA h1
    have h3 : E μ' N b (g (g' y)) := hg (g' y) (gA' y hy) a b N hab h2
    exact E_trans hA' (gA _ (gA' y hy)) (E_symm hA' hbA h3) (E_symm hA' hy he)
  have e1 : ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ N, E μ N x y → E μ' N (g x) (g y) := by
    intro x hx y hy N hxy
    obtain ⟨a, b, hab, he⟩ := D1 x hx N
    obtain ⟨haA, hbA, _, _⟩ := P1 a b hab
    have h1 : E μ' N b (g x) := hg x hx a b N hab he
    have h2 : E μ N y a := E_trans hA hy (E_symm hA hx hxy) he
    have h3 : E μ' N b (g y) := hg y hy a b N hab h2
    exact E_trans hA' (gA x hx) (E_symm hA' hbA h1) h3
  have e2 : ∀ x, x ∈ A' → ∀ y, y ∈ A' → ∀ N, E μ' N x y → E μ N (g' x) (g' y) := by
    intro x hx y hy N hxy
    obtain ⟨b, a, hab, he⟩ := D2 x hx N
    obtain ⟨haA, hbA, _, _⟩ := P1 a b hab
    have h1 : E μ N a (g' x) := hg' x hx b a N hab he
    have h2 : E μ' N y b := E_trans hA' hy (E_symm hA' hx hxy) he
    have h3 : E μ N a (g' y) := hg' y hy b a N hab h2
    exact E_trans hA (gA' x hx) (E_symm hA haA h1) h3
  have comm : ∀ x, x ∈ A → g (s x) = s (g x) := by
    intro x hx
    by_cases hsx : s x = x
    · rw [hsx]
      by_contra hne
      have hne' : s (g x) ≠ g x := fun h => hne h.symm
      obtain ⟨a, ha⟩ := P5 (g x) (gA x hx) hne'
      have h1 : g' (g x) = a := gΦ' a (g x) ha
      rw [c1 x hx] at h1
      rw [← h1] at ha
      exact (P1 x (g x) ha).2.2.1 hsx
    · obtain ⟨b, hb⟩ := P4 x hx hsx
      rw [gΦ x b hb, gΦ (s x) (s b) (P3 x b hb)]
  exact ⟨g, g', gA, gA', c1, c2, e1, e2, comm⟩

end OMA.Cantor

namespace OMA.Bing

def feet {R : Type} {G : Set R} {s : R → R} (M : Set (Pt G s)) : Set R :=
  (fun x : Pt G s => x.val) '' M ∪ (fun x : Pt G s => s x.val) '' M

theorem feet_finite {R : Type} {G : Set R} {s : R → R} {M : Set (Pt G s)} (hM : M.Finite) :
    (feet M).Finite :=
  (hM.image _).union (hM.image _)

variable {R : Type} [TopologicalSpace R] {G : Set R} {s : R → R}

theorem not_feet (h : Good G s) {M : Set (Pt G s)} {p : Pt G s} (hp : p ∉ M) :
    p.val ∉ feet M ∧ s p.val ∉ feet M := by
  constructor
  · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
    · exact hp (Pt.eq_of_val e.symm ▸ hm)
    · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
      exact (feet_ne h hne).2.1 e.symm
  · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
    · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
      exact (feet_ne h hne).2.2.1 e.symm
    · have hne : p ≠ m := fun e' => hp (e' ▸ hm)
      exact (feet_ne h hne).2.2.2 e.symm

theorem owner_val (h : Good G s) (p : Pt G s) : owner h p.val = p := by
  classical
  unfold owner
  rw [dif_neg p.prop]

theorem owner_sval (h : Good G s) (p : Pt G s) : owner h (s p.val) = p := by
  classical
  by_cases hf : s p.val = p.val
  · rw [hf]; exact owner_val h p
  · unfold owner
    rw [dif_pos (h.g2 _ p.prop hf)]
    apply Pt.eq_of_val
    exact h.inv p.val

theorem owner_not_mem (h : Good G s) {M : Set (Pt G s)} {r : R} (hr : r ∉ feet M) :
    owner h r ∉ M := by
  intro hm
  rcases owner_spec h r with e | e
  · exact hr (Or.inl ⟨owner h r, hm, e.symm⟩)
  · exact hr (Or.inr ⟨owner h r, hm, e.symm⟩)

theorem s_not_feet (h : Good G s) {M : Set (Pt G s)} {r : R} (hr : r ∉ feet M) :
    s r ∉ feet M := by
  have hm := owner_not_mem h hr
  obtain ⟨f1, f2⟩ := not_feet h hm
  rcases owner_spec h r with e | e
  · have e2 : s r = s (owner h r).val := congrArg s e
    rw [e2]; exact f2
  · have e2 : s r = (owner h r).val := by
      have e3 := congrArg s e
      rwa [h.inv] at e3
    rw [e2]; exact f1

theorem owner_fixed (h : Good G s) {r : R} (hr : s r = r) : (owner h r).val = r := by
  classical
  unfold owner
  rw [dif_neg (h.base_notG hr)]

theorem hat_inv (h : Good G s) {M : Set (Pt G s)} (g g' : R → R)
    (hgg : ∀ r, r ∉ feet M → g' (g r) = r)
    (hs : ∀ r, r ∉ feet M → g (s r) = s (g r))
    {p : Pt G s} (hp : p ∉ M) : owner h (g' (owner h (g p.val)).val) = p := by
  obtain ⟨f1, f2⟩ := not_feet h hp
  rcases owner_spec h (g p.val) with e | e
  · rw [← e, hgg _ f1]; exact owner_val h p
  · have e2 : (owner h (g p.val)).val = g (s p.val) := by
      have e3 := congrArg s e
      rw [h.inv] at e3
      exact e3.symm.trans (hs _ f1).symm
    rw [e2, hgg _ f2]; exact owner_sval h p

theorem hat_cont (h : Good G s) {M : Set (Pt G s)} (g : R → R)
    (hs : ∀ r, r ∉ feet M → g (s r) = s (g r))
    (hc : ∀ N : Set R, IsOpen N → IsOpen {r | r ∉ feet M ∧ g r ∈ N})
    (W : Set (Pt G s)) (hW : IsOpen W) :
    IsOpen {p : Pt G s | p ∉ M ∧ owner h (g p.val) ∈ W} := by
  rw [isOpen_pt]
  rintro p ⟨hpM, hpW⟩
  obtain ⟨N', hN', h1, h2, h3⟩ := hW _ hpW
  obtain ⟨f1, f2⟩ := not_feet h hpM
  have hboth : g p.val ∈ N' ∧ s (g p.val) ∈ N' := by
    rcases owner_spec h (g p.val) with e | e
    · have e2 : s (g p.val) = s (owner h (g p.val)).val := congrArg s e
      constructor
      · rw [e]; exact h1
      · rw [e2]; exact h2
    · have e2 : s (g p.val) = (owner h (g p.val)).val := by
        have e3 := congrArg s e
        rwa [h.inv] at e3
      constructor
      · rw [e]; exact h2
      · rw [e2]; exact h1
  refine ⟨{r | r ∉ feet M ∧ g r ∈ N'}, hc N' hN', ⟨f1, hboth.1⟩,
    ⟨f2, by rw [hs _ f1]; exact hboth.2⟩, ?_⟩
  rintro y ⟨hyF, hyN⟩ hbase
  have hyM : y ∉ M := fun hy => hyF (Or.inl ⟨y, hy, rfl⟩)
  refine ⟨hyM, ?_⟩
  have hfix : s (g y.val) = g y.val := by rw [← hs _ hyF, hbase]
  apply h3
  · rw [owner_fixed h hfix]; exact hyN
  · rw [owner_fixed h hfix]; exact hfix

theorem transfer (h : Good G s) (M M' : Set (Pt G s)) (g g' : R → R)
    (hg : ∀ r, r ∉ feet M → g r ∉ feet M') (hg' : ∀ r, r ∉ feet M' → g' r ∉ feet M)
    (hgg : ∀ r, r ∉ feet M → g' (g r) = r) (hgg' : ∀ r, r ∉ feet M' → g (g' r) = r)
    (hs : ∀ r, r ∉ feet M → g (s r) = s (g r))
    (hs' : ∀ r, r ∉ feet M' → g' (s r) = s (g' r))
    (hc : ∀ N : Set R, IsOpen N → IsOpen {r | r ∉ feet M ∧ g r ∈ N})
    (hc' : ∀ N : Set R, IsOpen N → IsOpen {r | r ∉ feet M' ∧ g' r ∈ N}) :
    Nonempty (↥(Mᶜ : Set (Pt G s)) ≃ₜ ↥(M'ᶜ : Set (Pt G s))) := by
  refine ⟨{
    toFun := fun p => ⟨owner h (g p.val.val), owner_not_mem h (hg _ (not_feet h p.2).1)⟩
    invFun := fun p => ⟨owner h (g' p.val.val), owner_not_mem h (hg' _ (not_feet h p.2).1)⟩
    left_inv := fun p => Subtype.ext (hat_inv h g g' hgg hs p.2)
    right_inv := fun p => Subtype.ext (hat_inv h g' g hgg' hs' p.2)
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · refine continuous_def.2 fun O hO => ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    have hopen : IsOpen ((Subtype.val : ↥(Mᶜ : Set (Pt G s)) → Pt G s) ⁻¹'
        {p : Pt G s | p ∉ M ∧ owner h (g p.val) ∈ W}) :=
      (hat_cont h g hs hc W hW).preimage continuous_subtype_val
    convert hopen using 1
    ext p
    exact ⟨fun hp => ⟨p.2, hp⟩, fun hp => hp.2⟩
  · refine continuous_def.2 fun O hO => ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    have hopen : IsOpen ((Subtype.val : ↥(M'ᶜ : Set (Pt G s)) → Pt G s) ⁻¹'
        {p : Pt G s | p ∉ M' ∧ owner h (g' p.val) ∈ W}) :=
      (hat_cont h g' hs' hc' W hW).preimage continuous_subtype_val
    convert hopen using 1
    ext p
    exact ⟨fun hp => ⟨p.2, hp⟩, fun hp => hp.2⟩

end OMA.Bing

namespace OMA.Cantor

open OMA.Bing

theorem open_of_iso {A : Set K} {μ μ' : K → ℕ} (hA : Mod A μ) (g : K → K)
    (hE : ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ N, E μ N x y → E μ' N (g x) (g y))
    (N' : Set K) (hN' : IsOpen N') : IsOpen {r | r ∈ A ∧ g r ∈ N'} := by
  rw [isOpen_iff_forall_mem_open]
  rintro r ⟨hrA, hrN⟩
  obtain ⟨n, hn⟩ := exists_cyl hN' hrN
  refine ⟨{y | agree (μ r + n) r y}, ?_, isOpen_cyl _ _, agree_refl _ _⟩
  intro y hy
  have hyA : y ∈ A := hA.l1 r y hrA (agree_mono (Nat.le_add_right _ _) hy)
  refine ⟨hyA, hn _ ?_⟩
  exact agree_mono (Nat.le_add_left _ _) (hE r hrA y hyA n hy)

theorem exists_sep (P : Finset K) (x : K) (hx : x ∉ P) : ∃ n, ∀ p ∈ P, ¬ agree n x p := by
  classical
  have h1 : ∀ p ∈ P, ∃ n, ¬ agree n x p := by
    intro p hp
    by_contra hcon
    have hall : ∀ n, agree n x p := fun n => Classical.byContradiction fun hn => hcon ⟨n, hn⟩
    exact hx (eq_of_agree hall ▸ hp)
  choose! f hf using h1
  exact ⟨P.sup f, fun p hp hag => hf p hp (agree_mono (Finset.le_sup hp) hag)⟩

noncomputable def mu (P : Finset K) (x : K) : ℕ := by
  classical
  exact if h : ∃ n, ∀ p ∈ P, ¬ agree n x p then Nat.find h else 0

theorem mu_spec (P : Finset K) {x : K} (hx : x ∉ P) : ∀ p ∈ P, ¬ agree (mu P x) x p := by
  classical
  have h := exists_sep P x hx
  unfold mu
  rw [dif_pos h]
  exact Nat.find_spec h

theorem mu_le (P : Finset K) {x : K} {n : ℕ} (hn : ∀ p ∈ P, ¬ agree n x p) : mu P x ≤ n := by
  classical
  have h : ∃ n, ∀ p ∈ P, ¬ agree n x p := ⟨n, hn⟩
  unfold mu
  rw [dif_pos h]
  exact Nat.find_min' h hn

theorem mod_compl (P : Finset K) (hP : P.Nonempty) : Mod ((P : Set K)ᶜ) (mu P) where
  l1 := by
    intro x y hx hag hy
    exact mu_spec P (by simpa using hx) y (by simpa using hy) hag
  l2 := by
    intro x y hx hag
    have hx' : x ∉ P := by simpa using hx
    have hy' : y ∉ P := fun hy => mu_spec P hx' y hy hag
    have h1 : mu P y ≤ mu P x :=
      mu_le P (fun p hp hag' => mu_spec P hx' p hp (agree_trans hag hag'))
    have h2 : mu P x ≤ mu P y :=
      mu_le P (fun p hp hag' =>
        mu_spec P hy' p hp (agree_trans (agree_symm (agree_mono h1 hag)) hag'))
    exact le_antisymm h1 h2
  inf := by
    classical
    intro Q
    obtain ⟨p0, hp0⟩ := hP
    obtain ⟨m, hm⟩ := exists_sep (P.erase p0) p0 (by simp)
    let j := max (Q.sup (mu P)) m
    let y : K := Function.update p0 j (!(p0 j))
    have hag : agree j p0 y := by
      intro i hi
      have hne : i ≠ j := Nat.ne_of_lt hi
      simp [y, Function.update_of_ne hne]
    have hyP : y ∉ P := by
      intro hy
      by_cases he : y = p0
      · have h2 := congrFun he j
        simp [y] at h2
      · exact hm y (Finset.mem_erase.2 ⟨he, hy⟩) (agree_mono (le_max_right _ _) hag)
    refine ⟨y, by simpa using hyP, ?_⟩
    intro a ha haA hcon
    have ha' : a ∉ P := by simpa using haA
    have hle : mu P a ≤ j := le_trans (Finset.le_sup ha) (le_max_left _ _)
    exact mu_spec P ha' p0 hp0 (agree_trans hcon (agree_symm (agree_mono hle hag)))

theorem countable_feet : {r : K | sg r ≠ r}.Countable := by
  have hsub : {r : K | sg r ≠ r} ⊆ ⋃ n : ℕ, {x : K | ∀ i, n ≤ i → x i = false} := by
    intro r hr
    obtain ⟨k, hk⟩ := (sg_ne_iff r).1 hr
    exact mem_iUnion.2 ⟨2 * k + 3, fun i hi => hk.2.2 i (by omega)⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => Set.Finite.countable ?_)
  apply Set.Finite.of_finite_image (f := fun x : K => fun i : Fin n => x i) (Set.toFinite _)
  intro x hx y hy hxy
  funext i
  by_cases hi : i < n
  · exact congrFun hxy ⟨i, hi⟩
  · rw [hx i (by omega), hy i (by omega)]

theorem key (x b y : X) : Nonempty (↥({x}ᶜ : Set X) ≃ₜ ↥({b, y}ᶜ : Set X)) := by
  classical
  have hfin1 : (feet ({x} : Set X)).Finite := feet_finite (Set.finite_singleton x)
  have hfin2 : (feet ({b, y} : Set X)).Finite := feet_finite (Set.toFinite _)
  have hne1 : hfin1.toFinset.Nonempty :=
    ⟨x.val, by rw [Set.Finite.mem_toFinset]; exact Or.inl ⟨x, rfl, rfl⟩⟩
  have hne2 : hfin2.toFinset.Nonempty :=
    ⟨b.val, by rw [Set.Finite.mem_toFinset]; exact Or.inl ⟨b, Or.inl rfl, rfl⟩⟩
  have m1 := mod_compl hfin1.toFinset hne1
  have m2 := mod_compl hfin2.toFinset hne2
  rw [Set.Finite.coe_toFinset] at m1 m2
  obtain ⟨g, g', hg, hg', hgg, hgg', hE, hE', hs⟩ := exists_iso m1 m2 sg sg_sg
    (fun r hr => s_not_feet good hr) (fun r hr => s_not_feet good hr) countable_feet
    (fun x y n => by obtain ⟨r, h1, h2, _⟩ := cyl_gen x y n; exact ⟨r, h1, h2⟩)
  have hs' : ∀ r, r ∉ feet ({b, y} : Set X) → g' (sg r) = sg (g' r) := by
    intro r hr
    have h1 : g' r ∉ feet ({x} : Set X) := hg' r hr
    have h2 := hs (g' r) h1
    rw [hgg' r hr] at h2
    rw [← h2]
    exact hgg _ (s_not_feet good h1)
  exact transfer good _ _ g g' hg hg' hgg hgg' hs hs' (open_of_iso m1 g hE)
    (open_of_iso m2 g' hE')

theorem connX : ConnectedSpace X := by
  have h := preconn good (∅ : Set X) Set.finite_empty
  rw [Set.compl_empty] at h
  exact { toPreconnectedSpace := ⟨h⟩, toNonempty := ⟨bpt⟩ }

theorem connY : ConnectedSpace ↥({bpt}ᶜ : Set X) := by
  have h := preconn good ({bpt} : Set X) (Set.finite_singleton _)
  have hp : PreconnectedSpace ↥({bpt}ᶜ : Set X) := isPreconnected_iff_preconnectedSpace.1 h
  refine { toPreconnectedSpace := hp, toNonempty := ⟨⟨tail 1, ?_⟩⟩ }
  intro h1
  have h2 := congrFun (congrArg Pt.val h1) 0
  simp [bpt, tail] at h2

end OMA.Cantor

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511982.main) := by
  have := OMA.Cantor.infiniteX
  have : T2Space OMA.Cantor.X := OMA.Bing.t2 OMA.Cantor.good
  have : ConnectedSpace OMA.Cantor.X := OMA.Cantor.connX
  exact OMA.Gen.disproof_of OMA.Cantor.X OMA.Cantor.bpt OMA.Cantor.connY
    (OMA.Bing.hclosed OMA.Cantor.good)
    (fun x y _ => OMA.Cantor.key x OMA.Cantor.bpt y)

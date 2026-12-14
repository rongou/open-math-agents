import OMAReductions.R_arxiv_2604_04505_R1
import Mathlib

-- Step arxiv-2604.04505.R1.H1: hypothesis H1 of reduction arxiv-2604.04505.R1
-- Credit: @sobrien032
-- Found by GPT-6.3-Astra (gpt-6.3-astra, Codex CLI, persistent effort), Dec 11, 2026.


open OMA.S_arxiv_2604_04505

set_option maxHeartbeats 4000000 in
theorem arxiv_2604_04505_R1_H1_proof :
    ∀ (K A : Type) [Field K] [Infinite K] [Ring A] [Algebra K A] [Module.Finite K A],
    4 ≤ Module.finrank K A →
    (∃ x y : A, x * y ≠ y * x) →
    ¬ IsLocalRing A →
    ∀ d : ℕ, 2 ≤ d →
      (∀ d' : ℕ, d' < d → ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d') ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j)) →
      (∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i) ∧ (M i).1 = d ∧
          ∃ U : Submodule K (Fin (M i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
            ∀ (a : Aᵐᵒᵖ) (v : Fin (M i).1 → K), v ∈ U → (M i).2 a v ∈ U) ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) →
      ∃ N : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (N i)) ∧
        ∀ i j, i ≠ j →
          ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
            OMA.S_arxiv_2604_04505.Intertwines (N i) (N j) f → f = 0 := by
  classical
  intro K A _ _ _ _ _ _ _ _ d _ hsmall hseq
  obtain ⟨M, hM, hne⟩ := hseq
  -- Record just which of our source modules map nontrivially to a test object.
  let tag : RightModule K A → Set ℕ := fun B =>
    {i | ∃ f : (Fin (M i).1 → K) →ₗ[K] (Fin B.1 → K), Intertwines (M i) B f ∧ f ≠ 0}
  have hpush {B C : RightModule K A} (e : (Fin B.1 → K) ≃ₗ[K] (Fin C.1 → K))
      (he : Intertwines B C e.toLinearMap) : tag B ⊆ tag C := by
    rintro i ⟨f, hf, hn⟩
    refine ⟨e.toLinearMap.comp f, ?_, ?_⟩
    · intro a x
      simp only [LinearMap.comp_apply, hf a x, he a (f x)]
    · intro hz
      apply hn
      apply LinearMap.ext
      intro x
      apply e.injective
      change e.toLinearMap.comp f x = e 0
      rw [hz, map_zero]
      rfl
  have htag {B C : RightModule K A} (h : Isomorphic B C) : tag B = tag C := by
    obtain ⟨e, he⟩ := h
    refine Set.Subset.antisymm (hpush e he) (hpush e.symm ?_)
    intro a y
    apply e.injective
    change e (e.symm (C.2 a y)) = e (B.2 a (e.symm y))
    rw [e.apply_symm_apply]
    change _ = e.toLinearMap (B.2 a (e.symm y))
    rw [he]
    simp
  let T : Set (Set ℕ) := {s | ∃ B : RightModule K A, IsBrick B ∧ B.1 < d ∧ tag B = s}
  have hT : Finite T := by
    by_contra hinf
    let _ : Infinite T := ⟨hinf⟩
    let u := Infinite.natEmbedding T
    choose B hb hd ht using fun i : ℕ => (show ∃ B : RightModule K A,
      IsBrick B ∧ B.1 < d ∧ tag B = (u i).val from (u i).property)
    let dim : ℕ → Fin d := fun i => ⟨(B i).1, hd i⟩
    obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber dim
    let v := Infinite.natEmbedding ↥(dim ⁻¹' {k})
    apply hsmall k.val k.isLt
    refine ⟨fun i => B (v i).val, fun i => ⟨hb _, ?_⟩, ?_⟩
    · exact congrArg Fin.val (show dim (v i).val = k from (v i).property)
    · intro i j hij hiso
      apply hij
      apply v.injective
      apply Subtype.ext
      apply u.injective
      apply Subtype.ext
      exact (ht _).symm.trans ((htag hiso).trans (ht _))
  let color : ℕ → Set T := fun i => {s | i ∈ s.val}
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  let w := Infinite.natEmbedding ↥(color ⁻¹' {c})
  let q : ℕ → ℕ := fun i => (w i).val
  have hq (i : ℕ) : color (q i) = c := (w i).property
  refine ⟨fun i => M (q i), fun i => (hM _).1, ?_⟩
  intro i j hij
  let X := M (q i)
  let Y := M (q j)
  have hdim : X.1 = Y.1 := (hM _).2.1.trans (hM _).2.1.symm
  have hnoniso : ¬ Isomorphic X Y :=
    hne _ _ (fun he => hij (w.injective (Subtype.ext he)))
  intro f hf
  by_contra hn
  -- Choose a nonzero map with image minimal under inclusion.
  let ranges : Set (Submodule K (Fin Y.1 → K)) := {U |
    ∃ g : (Fin X.1 → K) →ₗ[K] (Fin Y.1 → K), Intertwines X Y g ∧ g ≠ 0 ∧ g.range = U}
  obtain ⟨_, ⟨g, hg, hg0, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal ranges ⟨f.range, f, hf, hn, rfl⟩
  have hproper : g.range ≠ ⊤ := by
    intro htop
    have hs := LinearMap.range_eq_top.mp htop
    have hi : Function.Injective g :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp only [Module.finrank_pi, Fintype.card_fin, hdim])).mpr hs
    exact hnoniso ⟨LinearEquiv.ofBijective g ⟨hi, hs⟩, hg⟩
  let U := g.range
  let r := Module.finrank K U
  have hr : r < d := by
    have hh := Submodule.finrank_lt hproper
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    exact hh.trans_eq (hM (q j)).2.1
  have hr0 : 0 < r := by
    have hh := Submodule.finrank_lt_finrank_of_lt
      (bot_lt_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hg0))
    simpa using hh
  -- Transport the invariant image to coordinates and retain its inclusion and projection.
  have hstable (a : Aᵐᵒᵖ) : ∀ x ∈ U, Y.2 a x ∈ U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨X.2 a x, hg a x⟩
  let rho : Aᵐᵒᵖ →ₐ[K] Module.End K U := {
    toFun := fun a => (Y.2 a).restrict (hstable a)
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Y.2 1 x.val = x.val
      rw [map_one]
      rfl
    map_mul' := by
      intro a b
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Y.2 (a * b) x.val = Y.2 a (Y.2 b x.val)
      rw [map_mul]
      rfl
    map_zero' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Y.2 0 x.val = 0
      rw [map_zero]
      rfl
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Y.2 (a + b) x.val = Y.2 a x.val + Y.2 b x.val
      rw [map_add]
      rfl
    commutes' := by
      intro k
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Y.2 (algebraMap K Aᵐᵒᵖ k) x.val = k • x.val
      rw [AlgHom.commutes]
      rfl }
  let e : U ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_pi, Fintype.card_fin])
  let B : RightModule K A := ⟨r, (e.conjAlgEquiv K).toAlgHom.comp rho⟩
  let inc := U.subtype.comp e.symm.toLinearMap
  let p := e.toLinearMap.comp g.rangeRestrict
  have hinc : Intertwines B Y inc := by
    intro a x
    change (e.symm (e (rho a (e.symm x)))).val = Y.2 a (e.symm x).val
    rw [e.symm_apply_apply]
    rfl
  have hinj : Function.Injective inc := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hcomp (x) : inc (p x) = g x := by
    change (e.symm (e (g.rangeRestrict x))).val = g x
    rw [e.symm_apply_apply]
    rfl
  have hp : Intertwines X B p := by
    intro a x
    apply hinj
    rw [hcomp, hinc, hcomp, hg]
  have hsur : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (e.symm y).property
    exact ⟨x, hinj ((hcomp x).trans hx)⟩
  -- A nonzero noninvertible endomorphism would give a strictly smaller image.
  have hb : IsBrick B := by
    refine ⟨hr0, ?_⟩
    intro t ht ht0
    let z := inc.comp (t.comp p)
    have hz : Intertwines X Y z := by
      intro a x
      change inc (t (p (X.2 a x))) = Y.2 a (inc (t (p x)))
      rw [hp, ht, hinc]
    have hz0 : z ≠ 0 := by
      intro he
      apply ht0
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := hsur y
      apply hinj
      change z x = inc 0
      rw [he, map_zero]
      rfl
    have hle : z.range ≤ g.range := by
      rintro _ ⟨x, rfl⟩
      exact (e.symm (t (p x))).property
    have heq : g.range ≤ z.range := le_of_eq (eq_of_le_of_not_lt hle
      (hmin _ ⟨z, hz, hz0, rfl⟩)).symm
    have hs : Function.Surjective t := by
      intro y
      obtain ⟨x, hx⟩ := show inc y ∈ z.range from heq (e.symm y).property
      exact ⟨p x, hinj hx⟩
    exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  have hti : q i ∈ tag B := by
    refine ⟨p, hp, ?_⟩
    intro he
    apply hg0
    apply LinearMap.ext
    intro x
    rw [← hcomp, he, LinearMap.zero_apply, map_zero]
    rfl
  let s : T := ⟨tag B, B, hb, hr, rfl⟩
  have htj : q j ∈ tag B := by
    change s ∈ color (q j)
    rw [hq j, ← hq i]
    exact hti
  obtain ⟨l, hl, hl0⟩ := htj
  have hend : Intertwines Y Y (inc.comp l) := by
    intro a x
    change inc (l (Y.2 a x)) = Y.2 a (inc (l x))
    rw [hl, hinc]
  have hno : inc.comp l ≠ 0 := by
    intro he
    apply hl0
    apply LinearMap.ext
    intro x
    apply hinj
    change inc.comp l x = inc 0
    rw [he, map_zero]
    rfl
  have hs := ((hM (q j)).1.2 _ hend hno).2
  apply hproper
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact (e.symm (l x)).property

theorem OMA.solution : OMA.R_arxiv_2604_04505_R1.H1 := arxiv_2604_04505_R1_H1_proof

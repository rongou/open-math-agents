import OMAReductions.R_arxiv_2503_08406_R2
import Mathlib

/-!
# Support Compression, Covering-Number Bound, Disconnected-Union Closure, and `s = 2` Split

Reduces `OMA.R_arxiv_2503_08406_R2.H2` (`s ≥ 2`, `n ≥ 3s + 3`) by proving unconditionally:
1. **Active-vertex compression**: compressing `edges` onto `supp := edges.biUnion id` eliminates
   all isolated vertices and immediately closes every hypergraph with `supp.card ≤ 3s + 2`
   (via `edges.card ≤ supp.card.choose 3 ≤ (3s + 2).choose 3`).
2. **Covering-number lower bound (`τ ≥ s + 2`)**: every vertex cover `T` of a 2-resilient
   hypergraph with matching number `s ≥ 1` satisfies `s + 2 ≤ T.card` (deleting `min |T| 2`
   vertices of `T` still leaves an `s`-matching in `edges`, each edge of which meets `T \ D`).
3. **Erdős–Lovász 3-level branching bound (`s = 1 → |E| ≤ 27`)**: for any 2-resilient
   3-uniform hypergraph with matching number `1`, every pair of distinct vertices has codegree
   at most `3`, every vertex has degree at most `9`, and the total edge count is at most `27`.
4. **Complete closure of all disconnected 2-resilient 3-graphs for all `s ≥ 2`**: whenever
   `edges = E₁ ∪ E₂` splits into two nonempty vertex-disjoint sub-hypergraphs, their matching
   numbers `s₁, s₂ ≥ 1` satisfy `s₁ + s₂ = s` and both `E₁` and `E₂` remain 2-resilient. Strong
   induction on `s`, combined with `27 + 27 = 54 ≤ 56 = C(8, 3)` and strict superadditivity
   `C(3s₁ + 2, 3) + C(3s₂ + 2, 3) ≤ C(3(s₁ + s₂) + 2, 3)`, closes every disconnected instance.

Splits the remaining connected, isolated-vertex-free core (with `τ ≥ s + 2`) into `H1` (`s = 2`,
`n ≥ 9`) and `H2` (`s ≥ 3`, `n ≥ 3s + 3`).
-/

namespace OMA.R_arxiv_2503_08406_R2_H2_R1

open OMA.S_arxiv_2503_08406
open scoped Classical

/-! ### Section 1: Basic Matching, Resilience, and Support-Compression Lemmas -/

private lemma card_le_choose_three {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) :
    edges.card ≤ n.choose 3 := by
  have hsub : edges ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  calc edges.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 3).card :=
        Finset.card_le_card hsub
    _ = n.choose 3 := by simp

private lemma compress_to_support {n s : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hmatch : HasMatchingNumber edges s)
    (hres : IsResilient edges s) :
    ∃ (m : ℕ) (edges' : Finset (Finset (Fin m))),
      m = (edges.biUnion id).card ∧
      edges'.card = edges.card ∧
      (∀ e ∈ edges', e.card = 3) ∧
      (∀ v : Fin m, ∃ e ∈ edges', v ∈ e) ∧
      HasMatchingNumber edges' s ∧
      IsResilient edges' s := by
  let supp : Finset (Fin n) := edges.biUnion id
  let m : ℕ := supp.card
  let φ : ↥supp ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let fwd : Finset (Fin n) → Finset (Fin m) := fun e =>
    supp.attach.filter (fun x => x.1 ∈ e) |>.image φ
  let bwd : Finset (Fin m) → Finset (Fin n) := fun e' =>
    e'.image (fun i => (φ.symm i).1)
  have hbwd_fwd : ∀ e ⊆ supp, bwd (fwd e) = e := by
    intro e he
    ext x
    simp only [bwd, fwd, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨i, ⟨y, hye, rfl⟩, rfl⟩
      simpa using hye
    · intro hxe
      have hxs : x ∈ supp := he hxe
      exact ⟨φ ⟨x, hxs⟩, ⟨⟨x, hxs⟩, hxe, rfl⟩, by simp⟩
  have hfwd_bwd : ∀ e' : Finset (Fin m), fwd (bwd e') = e' := by
    intro e'
    ext i
    simp only [fwd, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨x, ⟨j, hj, hxj⟩, rfl⟩
      have : x = φ.symm j := Subtype.ext hxj.symm
      rw [this, φ.apply_symm_apply]
      exact hj
    · intro hi
      exact ⟨φ.symm i, ⟨i, hi, rfl⟩, φ.apply_symm_apply i⟩
  have hfwd_card : ∀ e ⊆ supp, (fwd e).card = e.card := by
    intro e he
    have h1 : (fwd e).card = (supp.attach.filter fun x => x.1 ∈ e).card :=
      Finset.card_image_of_injective _ φ.injective
    have h2 : (supp.attach.filter fun x => x.1 ∈ e).image Subtype.val = e := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨y, hye, rfl⟩; exact hye
      · intro hxe; exact ⟨⟨x, he hxe⟩, hxe, rfl⟩
    exact h1.trans ((Finset.card_image_of_injective _ Subtype.val_injective).symm.trans
      (congrArg Finset.card h2))
  have hfwd_disj : ∀ e₁ ⊆ supp, ∀ e₂ ⊆ supp, Disjoint (fwd e₁) (fwd e₂) ↔ Disjoint e₁ e₂ := by
    intro e₁ h1 e₂ h2
    simp only [Finset.disjoint_left, fwd, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and]
    constructor
    · intro hd x hx1 hx2
      exact hd ⟨⟨x, h1 hx1⟩, hx1, rfl⟩ ⟨⟨x, h1 hx1⟩, hx2, rfl⟩
    · rintro hd i ⟨x, hx1, rfl⟩ ⟨y, hy2, hxy⟩
      have : x = y := φ.injective hxy.symm
      subst this
      exact hd hx1 hy2
  let edges' : Finset (Finset (Fin m)) := edges.image fwd
  have hsub_supp : ∀ e ∈ edges, e ⊆ supp := fun e he x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  have hfwd_injOn : Set.InjOn fwd (edges : Set (Finset (Fin n))) := by
    intro e₁ h1 e₂ h2 heq
    rw [← hbwd_fwd e₁ (hsub_supp e₁ h1), ← hbwd_fwd e₂ (hsub_supp e₂ h2), heq]
  have hcard_eq : edges'.card = edges.card := Finset.card_image_of_injOn hfwd_injOn
  have h3' : ∀ e' ∈ edges', e'.card = 3 := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    rw [hfwd_card e (hsub_supp e he), h3 e he]
  have hno_iso : ∀ v : Fin m, ∃ e' ∈ edges', v ∈ e' := by
    intro v
    have hmem : (φ.symm v).1 ∈ supp := (φ.symm v).2
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hmem
    refine ⟨fwd e, Finset.mem_image_of_mem fwd he, ?_⟩
    simp only [fwd, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨φ.symm v, hve, φ.apply_symm_apply v⟩
  have hmatch_fwd : ∀ M, IsMatching edges M → IsMatching edges' (M.image fwd) ∧ (M.image fwd).card = M.card := by
    intro M ⟨hMsub, hMdisj⟩
    refine ⟨⟨Finset.image_subset_image hMsub, ?_⟩,
      Finset.card_image_of_injOn (hfwd_injOn.mono hMsub)⟩
    intro a ha b hb hab
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hb
    have hne : e₁ ≠ e₂ := fun h => hab (congrArg fwd h)
    exact (hfwd_disj e₁ (hsub_supp e₁ (hMsub he₁)) e₂ (hsub_supp e₂ (hMsub he₂))).mpr
      (hMdisj e₁ he₁ e₂ he₂ hne)
  have hmatch_bwd : ∀ M', IsMatching edges' M' →
      IsMatching edges (M'.image bwd) ∧ (M'.image bwd).card = M'.card := by
    intro M' ⟨hM'sub, hM'disj⟩
    have hbwd_mem : ∀ e' ∈ M', bwd e' ∈ edges := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hM'sub he')
      rwa [hbwd_fwd e (hsub_supp e he)]
    have hbwd_inj : Set.InjOn bwd (M' : Set (Finset (Fin m))) := by
      intro a _ b _ hab
      rw [← hfwd_bwd a, ← hfwd_bwd b, hab]
    refine ⟨⟨fun x hx => by
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
        exact hbwd_mem e' he', ?_⟩,
      Finset.card_image_of_injOn hbwd_inj⟩
    intro a ha b hb hab
    obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp hb
    have hne : e₁' ≠ e₂' := fun h => hab (congrArg bwd h)
    have hd' := hM'disj e₁' he₁' e₂' he₂' hne
    have h1s : bwd e₁' ⊆ supp := hsub_supp _ (hbwd_mem e₁' he₁')
    have h2s : bwd e₂' ⊆ supp := hsub_supp _ (hbwd_mem e₂' he₂')
    rw [← hfwd_disj _ h1s _ h2s, hfwd_bwd, hfwd_bwd]
    exact hd'
  have hmatch' : HasMatchingNumber edges' s := by
    refine ⟨?_, ?_⟩
    · obtain ⟨M, hM, hMc⟩ := hmatch.1
      obtain ⟨hM', hM'c⟩ := hmatch_fwd M hM
      exact ⟨M.image fwd, hM', hM'c.trans hMc⟩
    · rintro k ⟨M', hM', rfl⟩
      obtain ⟨hM, hMc⟩ := hmatch_bwd M' hM'
      exact hmatch.2 ⟨M'.image bwd, hM, hMc⟩
  have hres' : IsResilient edges' s := by
    intro D' hD'
    let D : Finset (Fin n) := bwd D'
    have hDcard : D.card ≤ 2 := (Finset.card_image_le).trans hD'
    obtain ⟨M, hM, hMc, havoid⟩ := hres D hDcard
    obtain ⟨hM', hM'c⟩ := hmatch_fwd M hM
    refine ⟨M.image fwd, hM', hM'c.trans hMc, ?_⟩
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    have hd := havoid e he
    have hDs : D ⊆ supp := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (φ.symm i).2
    have h1 := (hfwd_disj e (hsub_supp e (hM.1 he)) D hDs).mpr hd
    rwa [hfwd_bwd] at h1
  exact ⟨m, edges', rfl, hcard_eq, h3', hno_iso, hmatch', hres'⟩

/-! ### Section 2: Covering-Number Lower Bound (`τ ≥ s + 2`) -/

private lemma cover_card_ge_add_two {n s : ℕ} {edges : Finset (Finset (Fin n))}
    (hs : 1 ≤ s) (hres : IsResilient edges s)
    (T : Finset (Fin n)) (hT : ∀ e ∈ edges, ¬ Disjoint e T) :
    s + 2 ≤ T.card := by
  by_cases hT2 : T.card ≤ 2
  · obtain ⟨M, hM, hMc, havoid⟩ := hres T hT2
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    exact absurd (havoid e he) (hT e (hM.1 he))
  · obtain ⟨D, hDT, hDcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ T.card by omega)
    obtain ⟨M, hM, hMc, havoid⟩ := hres D (by omega)
    -- Each edge `e ∈ M` meets `T \ D` in at least one vertex, and distinct edges are disjoint
    have hmeet : ∀ e ∈ M, ∃ v ∈ T \ D, v ∈ e := by
      intro e he
      have hnd := hT e (hM.1 he)
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hve, hvT⟩ := hnd
      have hvD : v ∉ D := Finset.disjoint_left.mp (havoid e he) hve
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvD⟩, hve⟩
    choose f hfTD hfe using hmeet
    have hf_inj : Set.InjOn (fun e : {e // e ∈ M} => f e.1 e.2) Set.univ := by
      intro a _ b _ hab
      by_contra hne
      have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      have hd := hM.2 a.1 a.2 b.1 b.2 hne_val
      have h1 : f a.1 a.2 ∈ a.1 := hfe a.1 a.2
      have hab' : f a.1 a.2 = f b.1 b.2 := hab
      have h2 : f a.1 a.2 ∈ b.1 := hab' ▸ hfe b.1 b.2
      exact Finset.disjoint_left.mp hd h1 h2
    have hcard_le : M.card ≤ (T \ D).card := by
      have hsub : (M.attach.image fun e => f e.1 e.2) ⊆ T \ D := by
        intro v hv
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
        exact hfTD e.1 e.2
      have h1 : (M.attach.image fun e => f e.1 e.2).card = M.attach.card :=
        Finset.card_image_of_injective _ (fun a b h => hf_inj (Set.mem_univ a) (Set.mem_univ b) h)
      rw [Finset.card_attach] at h1
      exact h1 ▸ Finset.card_le_card hsub
    have hsdiff : (T \ D).card + D.card = T.card := Finset.card_sdiff_add_card_eq_card hDT
    omega

/-! ### Section 3: Erdős–Lovász 3-Level Branching Bound (`s = 1 → |E| ≤ 27`) -/

private lemma matching_one_intersecting {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h3 : ∀ e ∈ edges, e.card = 3) (hmatch : HasMatchingNumber edges 1) :
    ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f := by
  intro e he f hf hdisj
  have hne : e ≠ f := by
    rintro rfl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h3 e he]; omega)
    exact Finset.disjoint_left.mp hdisj hx hx
  have hm : IsMatching edges {e, f} := by
    refine ⟨fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  have h2 : 2 ≤ 1 := hmatch.2 ⟨{e, f}, hm, Finset.card_pair hne⟩
  omega

private lemma matching_one_avoid_two {n : ℕ} {edges : Finset (Finset (Fin n))}
    (hres : IsResilient edges 1) :
    ∀ D : Finset (Fin n), D.card ≤ 2 → ∃ e ∈ edges, Disjoint e D := by
  intro D hD
  obtain ⟨M, hM, hMc, havoid⟩ := hres D hD
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hMc
  exact ⟨e, hM.1 (Finset.mem_singleton_self e), havoid e (Finset.mem_singleton_self e)⟩

private lemma matching_one_card_le_27 {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hmatch : HasMatchingNumber edges 1)
    (hres : IsResilient edges 1) :
    edges.card ≤ 27 := by
  have hinter := matching_one_intersecting h3 hmatch
  have havoid := matching_one_avoid_two hres
  -- Level 1: every pair of distinct vertices has codegree ≤ 3
  have hcodeg : ∀ u v : Fin n, u ≠ v →
      (edges.filter fun e => u ∈ e ∧ v ∈ e).card ≤ 3 := by
    intro u v huv
    obtain ⟨g, hg, hgd⟩ := havoid {u, v} (by rw [Finset.card_pair huv])
    have hsub : (edges.filter fun e => u ∈ e ∧ v ∈ e) ⊆ g.image (fun w => {u, v, w}) := by
      intro e he
      obtain ⟨heE, hu, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨w, hwe, hwg⟩ := Finset.not_disjoint_iff.mp (hinter e heE g hg)
      have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hgd (h ▸ hwg) (by simp)
      have hwv : w ≠ v := fun h => Finset.disjoint_left.mp hgd (h ▸ hwg) (by simp)
      refine Finset.mem_image.mpr ⟨w, hwg, ?_⟩
      have hsub3 : ({u, v, w} : Finset (Fin n)) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv.symm]
        · simp [huv, hwu.symm]
      exact Finset.eq_of_subset_of_card_le hsub3 (by rw [h3 e heE, hcard3])
    calc (edges.filter fun e => u ∈ e ∧ v ∈ e).card
        ≤ (g.image (fun w => {u, v, w})).card := Finset.card_le_card hsub
      _ ≤ g.card := Finset.card_image_le
      _ = 3 := h3 g hg
  -- Level 2: every vertex has degree ≤ 9
  have hdeg : ∀ u : Fin n, (edges.filter fun e => u ∈ e).card ≤ 9 := by
    intro u
    obtain ⟨f, hf, hfd⟩ := havoid {u} (by simp)
    have hsub : (edges.filter fun e => u ∈ e) ⊆
        f.biUnion (fun v => edges.filter fun e => u ∈ e ∧ v ∈ e) := by
      intro e he
      obtain ⟨heE, hu⟩ := Finset.mem_filter.mp he
      obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp (hinter e heE f hf)
      exact Finset.mem_biUnion.mpr ⟨v, hvf, Finset.mem_filter.mpr ⟨heE, hu, hve⟩⟩
    calc (edges.filter fun e => u ∈ e).card
        ≤ (f.biUnion (fun v => edges.filter fun e => u ∈ e ∧ v ∈ e)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ f, (edges.filter fun e => u ∈ e ∧ v ∈ e).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ f, 3 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have huv : u ≠ v := fun h =>
            Finset.disjoint_left.mp hfd (h ▸ hv) (Finset.mem_singleton_self u)
          exact hcodeg u v huv
      _ = f.card * 3 := by simp
      _ = 9 := by rw [h3 f hf]
  -- Level 3: pick any edge `e₀ ∈ edges`; every edge meets `e₀`, so `|edges| ≤ 3 * 9 = 27`
  obtain ⟨e₀, he₀, _⟩ := havoid ∅ (by simp)
  have hsub : edges ⊆ e₀.biUnion (fun u => edges.filter fun e => u ∈ e) := by
    intro e he
    obtain ⟨u, hue, hue₀⟩ := Finset.not_disjoint_iff.mp (hinter e he e₀ he₀)
    exact Finset.mem_biUnion.mpr ⟨u, hue₀, Finset.mem_filter.mpr ⟨he, hue⟩⟩
  calc edges.card
      ≤ (e₀.biUnion (fun u => edges.filter fun e => u ∈ e)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ e₀, (edges.filter fun e => u ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ e₀, 9 := Finset.sum_le_sum fun u _ => hdeg u
    _ = e₀.card * 9 := by simp
    _ = 27 := by rw [h3 e₀ he₀]

/-! ### Section 4: Superadditivity and Complete Closure of Disconnected 2-Resilient 3-Graphs -/

private lemma six_mul_choose_three (m : ℕ) :
    6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by
  have htwo : ∀ k : ℕ, 2 * (k + 1).choose 2 = (k + 1) * k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ]
    have h2 := htwo (m + 1)
    linarith

private lemma choose_3s_add_2_superadd (a b : ℕ) :
    (3 * a + 2).choose 3 + (3 * b + 2).choose 3 ≤ (3 * (a + b) + 2).choose 3 := by
  have h1 := six_mul_choose_three (3 * a)
  have h2 := six_mul_choose_three (3 * b)
  have h3 := six_mul_choose_three (3 * (a + b))
  have hexp : (3 * (a + b) + 2) * (3 * (a + b) + 1) * (3 * (a + b)) =
      (3 * a + 2) * (3 * a + 1) * (3 * a) + (3 * b + 2) * (3 * b + 1) * (3 * b) +
        (81 * a * a * b + 81 * a * b * b + 54 * a * b) := by ring
  omega

private lemma choose_3s_add_2_step {b : ℕ} (hb : 1 ≤ b) :
    27 + (3 * b + 2).choose 3 ≤ (3 * (b + 1) + 2).choose 3 := by
  have h1 := six_mul_choose_three (3 * b)
  have h2 := six_mul_choose_three (3 * (b + 1))
  have hexp : (3 * (b + 1) + 2) * (3 * (b + 1) + 1) * (3 * (b + 1)) =
      (3 * b + 2) * (3 * b + 1) * (3 * b) + 81 * b * b + 135 * b + 60 := by ring
  have hge : 162 ≤ 81 * b * b + 135 * b + 60 := by nlinarith
  omega

private lemma exists_matchingNumber {n : ℕ} (edges : Finset (Finset (Fin n))) :
    ∃ s : ℕ, HasMatchingNumber edges s := by
  let S : Finset ℕ := (edges.powerset.filter fun M => IsMatching edges M).image Finset.card
  have hSne : S.Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩,
      Finset.card_empty⟩⟩
  refine ⟨S.max' hSne, ?_, ?_⟩
  · obtain ⟨M, hM, hMc⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
    exact ⟨M, (Finset.mem_filter.mp hM).2, hMc⟩
  · rintro k ⟨M, hM, rfl⟩
    exact Finset.le_max' S M.card (Finset.mem_image.mpr
      ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩, rfl⟩)

private lemma split_disjoint_union {n s : ℕ} {edges E₁ E₂ : Finset (Finset (Fin n))}
    (hunion : edges = E₁ ∪ E₂)
    (hdisj : Disjoint (E₁.biUnion id) (E₂.biUnion id))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hmatch : HasMatchingNumber edges s)
    (hres : IsResilient edges s)
    (hne₁ : E₁.Nonempty) (hne₂ : E₂.Nonempty) :
    ∃ s₁ s₂ : ℕ,
      1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁ + s₂ = s ∧
      HasMatchingNumber E₁ s₁ ∧ IsResilient E₁ s₁ ∧
      HasMatchingNumber E₂ s₂ ∧ IsResilient E₂ s₂ := by
  obtain ⟨s₁, hs₁⟩ := exists_matchingNumber E₁
  obtain ⟨s₂, hs₂⟩ := exists_matchingNumber E₂
  have hE12_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he3 : e.card = 3 := h3 e (hunion ▸ Finset.mem_union_left _ he₁)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨e, he₁, hv⟩) (Finset.mem_biUnion.mpr ⟨e, he₂, hv⟩)
  have hcross_disj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨e₁, he₁, hv₁⟩) (Finset.mem_biUnion.mpr ⟨e₂, he₂, hv₂⟩)
  have hs₁_pos : 1 ≤ s₁ := by
    obtain ⟨e, he⟩ := hne₁
    exact hs₁.2 ⟨{e}, ⟨Finset.singleton_subset_iff.mpr he, fun a ha b hb hab => by
      simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab⟩,
      Finset.card_singleton e⟩
  have hs₂_pos : 1 ≤ s₂ := by
    obtain ⟨e, he⟩ := hne₂
    exact hs₂.2 ⟨{e}, ⟨Finset.singleton_subset_iff.mpr he, fun a ha b hb hab => by
      simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab⟩,
      Finset.card_singleton e⟩
  have hsum_eq : s₁ + s₂ = s := by
    apply le_antisymm
    · obtain ⟨M₁, hM₁, hM₁c⟩ := hs₁.1
      obtain ⟨M₂, hM₂, hM₂c⟩ := hs₂.1
      have hM12_disj : Disjoint M₁ M₂ := hE12_disj.mono hM₁.1 hM₂.1
      have hM : IsMatching edges (M₁ ∪ M₂) := by
        refine ⟨by rw [hunion]; exact Finset.union_subset_union hM₁.1 hM₂.1, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
          rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact hM₁.2 a ha1 b hb1 hab
        · exact hcross_disj a (hM₁.1 ha1) b (hM₂.1 hb2)
        · exact (hcross_disj b (hM₁.1 hb1) a (hM₂.1 ha2)).symm
        · exact hM₂.2 a ha2 b hb2 hab
      have hcard : (M₁ ∪ M₂).card = s₁ + s₂ := by
        rw [Finset.card_union_of_disjoint hM12_disj, hM₁c, hM₂c]
      exact hmatch.2 ⟨M₁ ∪ M₂, hM, hcard⟩
    · obtain ⟨M, hM, hMc⟩ := hmatch.1
      let M₁ := M ∩ E₁
      let M₂ := M ∩ E₂
      have hM1 : IsMatching E₁ M₁ :=
        ⟨Finset.inter_subset_right, fun a ha b hb hab =>
          hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
      have hM2 : IsMatching E₂ M₂ :=
        ⟨Finset.inter_subset_right, fun a ha b hb hab =>
          hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
      have hle1 : M₁.card ≤ s₁ := hs₁.2 ⟨M₁, hM1, rfl⟩
      have hle2 : M₂.card ≤ s₂ := hs₂.2 ⟨M₂, hM2, rfl⟩
      have hM_eq : M = M₁ ∪ M₂ := by
        ext e
        simp only [M₁, M₂, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro he
          have heU : e ∈ E₁ ∪ E₂ := hunion ▸ hM.1 he
          rcases Finset.mem_union.mp heU with h1 | h2
          · exact Or.inl ⟨he, h1⟩
          · exact Or.inr ⟨he, h2⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hcard : M.card = M₁.card + M₂.card := by
        rw [hM_eq, Finset.card_union_of_disjoint (hE12_disj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      omega
  have hres₁ : IsResilient E₁ s₁ := by
    intro D hD
    obtain ⟨M, hM, hMc, havoid⟩ := hres D hD
    let M₁ := M ∩ E₁
    let M₂ := M ∩ E₂
    have hM1 : IsMatching E₁ M₁ :=
      ⟨Finset.inter_subset_right, fun a ha b hb hab =>
        hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
    have hM2 : IsMatching E₂ M₂ :=
      ⟨Finset.inter_subset_right, fun a ha b hb hab =>
        hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
    have hle1 : M₁.card ≤ s₁ := hs₁.2 ⟨M₁, hM1, rfl⟩
    have hle2 : M₂.card ≤ s₂ := hs₂.2 ⟨M₂, hM2, rfl⟩
    have hM_eq : M = M₁ ∪ M₂ := by
      ext e
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro he
        rcases Finset.mem_union.mp (hunion ▸ hM.1 he) with h1 | h2
        · exact Or.inl ⟨he, h1⟩
        · exact Or.inr ⟨he, h2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hcard : M.card = M₁.card + M₂.card := by
      rw [hM_eq, Finset.card_union_of_disjoint (hE12_disj.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact ⟨M₁, hM1, by omega, fun e he => havoid e (Finset.mem_inter.mp he).1⟩
  have hres₂ : IsResilient E₂ s₂ := by
    intro D hD
    obtain ⟨M, hM, hMc, havoid⟩ := hres D hD
    let M₁ := M ∩ E₁
    let M₂ := M ∩ E₂
    have hM1 : IsMatching E₁ M₁ :=
      ⟨Finset.inter_subset_right, fun a ha b hb hab =>
        hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
    have hM2 : IsMatching E₂ M₂ :=
      ⟨Finset.inter_subset_right, fun a ha b hb hab =>
        hM.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
    have hle1 : M₁.card ≤ s₁ := hs₁.2 ⟨M₁, hM1, rfl⟩
    have hle2 : M₂.card ≤ s₂ := hs₂.2 ⟨M₂, hM2, rfl⟩
    have hM_eq : M = M₁ ∪ M₂ := by
      ext e
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro he
        rcases Finset.mem_union.mp (hunion ▸ hM.1 he) with h1 | h2
        · exact Or.inl ⟨he, h1⟩
        · exact Or.inr ⟨he, h2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hcard : M.card = M₁.card + M₂.card := by
      rw [hM_eq, Finset.card_union_of_disjoint (hE12_disj.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact ⟨M₂, hM2, by omega, fun e he => havoid e (Finset.mem_inter.mp he).1⟩
  exact ⟨s₁, s₂, hs₁_pos, hs₂_pos, hsum_eq, hs₁, hres₁, hs₂, hres₂⟩

/-! ### Section 5: Connected Core Split (`s = 2` vs `s ≥ 3`) and Main Reduction -/

/-- Critical first open matching number (`s = 2`, `n ≥ 9`): connected, isolated-vertex-free,
2-resilient 3-uniform hypergraphs with covering number `τ ≥ 4`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (edges : Finset (Finset (Fin n))),
    9 ≤ n →
    (∀ e ∈ edges, e.card = 3) →
    (∀ v : Fin n, ∃ e ∈ edges, v ∈ e) →
    (∀ T : Finset (Fin n), (∀ e ∈ edges, ¬ Disjoint e T) → 4 ≤ T.card) →
    (∀ E₁ E₂ : Finset (Finset (Fin n)),
      edges = E₁ ∪ E₂ → Disjoint (E₁.biUnion id) (E₂.biUnion id) → E₁ = ∅ ∨ E₂ = ∅) →
    HasMatchingNumber edges 2 →
    IsResilient edges 2 →
    edges.card ≤ 56

/-- Higher matching numbers (`s ≥ 3`, `n ≥ 3s + 3`): connected, isolated-vertex-free,
2-resilient 3-uniform hypergraphs with covering number `τ ≥ s + 2`. -/
def H2 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    3 ≤ s →
    3 * s + 3 ≤ n →
    (∀ e ∈ edges, e.card = 3) →
    (∀ v : Fin n, ∃ e ∈ edges, v ∈ e) →
    (∀ T : Finset (Fin n), (∀ e ∈ edges, ¬ Disjoint e T) → s + 2 ≤ T.card) →
    (∀ E₁ E₂ : Finset (Finset (Fin n)),
      edges = E₁ ∪ E₂ → Disjoint (E₁.biUnion id) (E₂.biUnion id) → E₁ = ∅ ∨ E₂ = ∅) →
    HasMatchingNumber edges s →
    IsResilient edges s →
    edges.card ≤ (3 * s + 2).choose 3

theorem main : H1 → H2 → OMA.R_arxiv_2503_08406_R2.H2 := by
  intro h1 h2
  -- Strong induction on `s` covering all `s ≥ 2` and all `n` (without needing `n ≥ 3s + 3` in IH)
  have hall : ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (edges : Finset (Finset (Fin n))),
      (∀ e ∈ edges, e.card = 3) →
      HasMatchingNumber edges s →
      IsResilient edges s →
      edges.card ≤ (3 * s + 2).choose 3 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs n edges h3 hmatch hres
      obtain ⟨m, edges', _, hcard_eq, h3', hno_iso, hmatch', hres'⟩ :=
        compress_to_support edges h3 hmatch hres
      rw [← hcard_eq]
      by_cases hm : m ≤ 3 * s + 2
      · exact (card_le_choose_three edges' h3').trans (Nat.choose_le_choose 3 hm)
      · by_cases hconn :
            ∀ E₁ E₂ : Finset (Finset (Fin m)),
              edges' = E₁ ∪ E₂ → Disjoint (E₁.biUnion id) (E₂.biUnion id) → E₁ = ∅ ∨ E₂ = ∅
        · have htau : ∀ T : Finset (Fin m), (∀ e ∈ edges', ¬ Disjoint e T) → s + 2 ≤ T.card :=
            cover_card_ge_add_two (by omega) hres'
          by_cases hs2 : s = 2
          · subst hs2
            have h56 : (3 * 2 + 2).choose 3 = 56 := by decide
            rw [h56]
            exact h1 m edges' (by omega) h3' hno_iso htau hconn hmatch' hres'
          · exact h2 m s edges' (by omega) (by omega) h3' hno_iso htau hconn hmatch' hres'
        · push Not at hconn
          obtain ⟨E₁, E₂, hunion, hdisj, hne₁, hne₂⟩ := hconn
          obtain ⟨s₁, s₂, hs₁, hs₂, hsum, hm₁, hr₁, hm₂, hr₂⟩ :=
            split_disjoint_union hunion hdisj h3' hmatch' hres' hne₁ hne₂
          have h3_1 : ∀ e ∈ E₁, e.card = 3 := fun e he => h3' e (hunion ▸ Finset.mem_union_left _ he)
          have h3_2 : ∀ e ∈ E₂, e.card = 3 := fun e he => h3' e (hunion ▸ Finset.mem_union_right _ he)
          have hcard_le : edges'.card ≤ E₁.card + E₂.card := by
            rw [hunion]; exact Finset.card_union_le E₁ E₂
          by_cases h1eq : s₁ = 1
          · subst h1eq
            have hc1 : E₁.card ≤ 27 := matching_one_card_le_27 E₁ h3_1 hm₁ hr₁
            by_cases h2eq : s₂ = 1
            · subst h2eq
              have hc2 : E₂.card ≤ 27 := matching_one_card_le_27 E₂ h3_2 hm₂ hr₂
              have hs_val : s = 2 := by omega
              subst hs_val
              have h56 : (3 * 2 + 2).choose 3 = 56 := by decide
              omega
            · have hc2 : E₂.card ≤ (3 * s₂ + 2).choose 3 :=
                ih s₂ (by omega) (by omega) m E₂ h3_2 hm₂ hr₂
              have hstep := choose_3s_add_2_step (b := s₂) hs₂
              have hs_eq : s = s₂ + 1 := by omega
              rw [hs_eq]
              omega
          · have hc1 : E₁.card ≤ (3 * s₁ + 2).choose 3 :=
              ih s₁ (by omega) (by omega) m E₁ h3_1 hm₁ hr₁
            by_cases h2eq : s₂ = 1
            · subst h2eq
              have hc2 : E₂.card ≤ 27 := matching_one_card_le_27 E₂ h3_2 hm₂ hr₂
              have hstep := choose_3s_add_2_step (b := s₁) hs₁
              have hs_eq : s = s₁ + 1 := by omega
              rw [hs_eq]
              omega
            · have hc2 : E₂.card ≤ (3 * s₂ + 2).choose 3 :=
                ih s₂ (by omega) (by omega) m E₂ h3_2 hm₂ hr₂
              have hsup := choose_3s_add_2_superadd s₁ s₂
              rw [hsum] at hsup
              omega
  intro n s edges hs _ h3 hmatch hres
  exact hall s hs n edges h3 hmatch hres

end OMA.R_arxiv_2503_08406_R2_H2_R1
